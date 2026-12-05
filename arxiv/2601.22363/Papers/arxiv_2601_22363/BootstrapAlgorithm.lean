module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng-Yuan Li, "Quantum bootstrap product
   codes", arXiv:2601.22363 (v1), https://arxiv.org/abs/2601.22363. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2601_22363.BootstrapFork

/-!
# General Algorithm for Solving Bootstrap Equations

Formalizes Supplementary Material §S3 (`QBP20260129.tex:1321-1368`) of *Quantum bootstrap product
codes* (`arXiv:2601.22363v1`):

1. **Restricted polynomial subspace and multiplication matrix (§S3.1)**:
   `polySubspace I d = supportSubalg I ⊓ polyGrade p d`, basis `polySubspaceBasis I d` of
   dimension `Nat.choose I.card d`, restricted polynomial `tauPoly p q w I`, left multiplication
   `mulTauMap`, matrix `mulTauMatrix`, and solution space `solSpace p q w I` (`ker M_τ`).
2. **Embeddings, `V_red`, and primitive quotient `V_prim` (§S3.2)**:
   `embedMap J I` (`ξ * monomial (I \ J)`), injectivity on `supportSubalg J`, functoriality,
   restriction identity `elemSym_mul_monomial_sdiff`, `redSpace ≤ solSpace`, quotient
   `primSpace`, primitive complement existence, and inductive completeness on `C_q^{TP}`.
3. **Greedy weight optimization algorithm (§S3.3)**:
   `greedyReplace`, `totalPolyWeight`, well-founded `greedyOptimize` preserving linear span,
   linear independence, and submodules while terminating at a local weight minimum.

## Source correspondence

* `QBP20260129.tex:1321-1368` (SM §S3): matrix `M_τ`, null space `V_sol(I_t)`, redundant
  subspace `V_red(I_t)`, primitive quotient `V_prim(I_t)`, and greedy weight optimization.
-/

public section

namespace Papers.arxiv_2601_22363

open Finset Matrix Module

/-! ### 1. Restricted Polynomial Subspace and Multiplication Matrix (SM §S3.1) -/

section SubspaceAndMatrix

/-- Subspace of homogeneous degree-`d` polynomials supported on `I : Finset (Fin p)`. -/
noncomputable def polySubspace {p : ℕ} (I : Finset (Fin p)) (d : ℕ) :
    Submodule (ZMod 2) (PolyAlg p) :=
  supportSubalg I ⊓ polyGrade p d

/-- Definitional unfolding of `polySubspace`. -/
theorem polySubspace_def {p : ℕ} (I : Finset (Fin p)) (d : ℕ) :
    polySubspace I d = supportSubalg I ⊓ polyGrade p d := (rfl)

/-- Membership in `polySubspace I d`. -/
theorem mem_polySubspace_iff {p : ℕ} (I : Finset (Fin p)) (d : ℕ) (ξ : PolyAlg p) :
    ξ ∈ polySubspace I d ↔ ξ ∈ supportSubalg I ∧ ξ ∈ polyGrade p d := Iff.rfl

/-- `monomial S ∈ polySubspace I d` iff `S ⊆ I` and `S.card = d`. -/
theorem monomial_mem_polySubspace_iff {p : ℕ} (I : Finset (Fin p)) (d : ℕ)
    (S : Finset (Fin p)) :
    monomial S ∈ polySubspace I d ↔ S ⊆ I ∧ S.card = d := by
  rw [mem_polySubspace_iff, monomial_mem_supportSubalg_iff]
  refine ⟨fun ⟨hSI, hd⟩ ↦ ⟨hSI, (mem_polyGrade_iff d (monomial S)).mp hd S (by simp)⟩,
    fun ⟨hSI, hcard⟩ ↦ ⟨hSI, hcard ▸ monomial_mem_polyGrade S⟩⟩

private lemma polySubspace_eq_span {p : ℕ} (I : Finset (Fin p)) (d : ℕ) :
    polySubspace I d = Submodule.span (ZMod 2)
      (Set.range fun S : I.powersetCard d ↦ polyBasis p S.1) := by
  apply le_antisymm
  · intro ξ hξ
    rw [poly_eq_sum_polySupp ξ]
    exact Submodule.sum_mem _ fun S hS ↦ Submodule.subset_span ⟨⟨S, Finset.mem_powersetCard.mpr
      ⟨(mem_supportSubalg_iff I ξ).mp hξ.1 S hS, (mem_polyGrade_iff d ξ).mp hξ.2 S hS⟩⟩,
      (monomial_def S).symm⟩
  · rw [Submodule.span_le]
    rintro _ ⟨⟨S, hS⟩, rfl⟩
    dsimp only
    rw [← monomial_def]
    exact (monomial_mem_polySubspace_iff I d S).mpr (Finset.mem_powersetCard.mp hS)

/-- Canonical monomial basis of `polySubspace I d` indexed by `I.powersetCard d`. -/
noncomputable def polySubspaceBasis {p : ℕ} (I : Finset (Fin p)) (d : ℕ) :
    Basis (I.powersetCard d) (ZMod 2) (polySubspace I d) :=
  (Basis.span ((polyBasis p).linearIndependent.comp Subtype.val
    Subtype.val_injective)).map (LinearEquiv.ofEq _ _ (polySubspace_eq_span I d).symm)

/-- Value of `polySubspaceBasis I d` in `PolyAlg p` is `monomial S.1`. -/
@[simp]
theorem coe_polySubspaceBasis_apply {p : ℕ} (I : Finset (Fin p)) (d : ℕ)
    (S : I.powersetCard d) :
    (polySubspaceBasis I d S : PolyAlg p) = monomial S.1 := by
  simp [polySubspaceBasis, monomial_def]

/-- Dimension of `polySubspace I d` is `Nat.choose I.card d` (SM §S3.1). -/
theorem finrank_polySubspace {p : ℕ} (I : Finset (Fin p)) (d : ℕ) :
    Module.finrank (ZMod 2) (polySubspace I d) = Nat.choose I.card d := by
  rw [Module.finrank_eq_card_basis (polySubspaceBasis I d), Fintype.card_coe,
    Finset.card_powersetCard]

/-- Restricted boundary polynomial `τ = R_I[∂_1^{(p,q,w)}]` on support `I` (SM Eq. (S12)). -/
noncomputable def tauPoly (p q w : ℕ) (I : Finset (Fin p)) : PolyAlg p :=
  restrictPoly I (qbpBoundary1Poly p q w)

/-- Definitional unfolding of `tauPoly`. -/
theorem tauPoly_def (p q w : ℕ) (I : Finset (Fin p)) :
    tauPoly p q w I = restrictPoly I (qbpBoundary1Poly p q w) := (rfl)

/-- `tauPoly p q w I` equals the elementary symmetric polynomial `elemSym I (q - w)`. -/
theorem tauPoly_eq_elemSym (p q w : ℕ) (I : Finset (Fin p)) :
    tauPoly p q w I = elemSym I (q - w) :=
  restrictPoly_qbpBoundary1Poly p q w I

/-- `tauPoly p q w I` belongs to `polySubspace I (q - w)`. -/
theorem tauPoly_mem_polySubspace (p q w : ℕ) (I : Finset (Fin p)) :
    tauPoly p q w I ∈ polySubspace I (q - w) := by
  rw [mem_polySubspace_iff, tauPoly_eq_elemSym]
  exact ⟨elemSym_mem_supportSubalg I (q - w), elemSym_mem_polyGrade I (q - w)⟩

/-- Left multiplication by `τ = tauPoly p q w I` from degree-`(I.card - q)` polynomials on `I`
to degree-`((I.card - q) + (q - w))` polynomials on `I` (SM §S3.1). -/
noncomputable def mulTauMap (p q w : ℕ) (I : Finset (Fin p)) :
    polySubspace I (I.card - q) →ₗ[ZMod 2] polySubspace I ((I.card - q) + (q - w)) where
  toFun ξ := ⟨tauPoly p q w I * (ξ : PolyAlg p), by
    have hτ := tauPoly_mem_polySubspace p q w I
    refine ⟨mul_mem_supportSubalg hτ.1 ξ.2.1, ?_⟩
    rw [polyAlg_mul_comm]
    exact mul_mem_polyGrade ξ.2.2 hτ.2⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' r _ := Subtype.ext (mul_smul_comm r _ _)

/-- Evaluation of `mulTauMap` in `PolyAlg p`. -/
@[simp, grind =]
theorem coe_mulTauMap_apply (p q w : ℕ) (I : Finset (Fin p))
    (ξ : polySubspace I (I.card - q)) :
    (mulTauMap p q w I ξ : PolyAlg p) = tauPoly p q w I * (ξ : PolyAlg p) := (rfl)

/-- Vanishing of `mulTauMap p q w I ξ` iff `tauPoly p q w I * ξ = 0`. -/
@[simp]
theorem mulTauMap_eq_zero_iff (p q w : ℕ) (I : Finset (Fin p))
    (ξ : polySubspace I (I.card - q)) :
    mulTauMap p q w I ξ = 0 ↔ tauPoly p q w I * (ξ : PolyAlg p) = 0 := by
  rw [← Subtype.coe_inj, coe_mulTauMap_apply, Submodule.coe_zero]

/-- Matrix representation `M_τ` of `mulTauMap p q w I` in `polySubspaceBasis` (SM Eq. (S13)). -/
noncomputable def mulTauMatrix (p q w : ℕ) (I : Finset (Fin p)) :
    Matrix (I.powersetCard ((I.card - q) + (q - w))) (I.powersetCard (I.card - q)) (ZMod 2) :=
  LinearMap.toMatrix (polySubspaceBasis I (I.card - q))
    (polySubspaceBasis I ((I.card - q) + (q - w))) (mulTauMap p q w I)

/-- Definitional unfolding of `mulTauMatrix`. -/
theorem mulTauMatrix_def (p q w : ℕ) (I : Finset (Fin p)) :
    mulTauMatrix p q w I = LinearMap.toMatrix (polySubspaceBasis I (I.card - q))
      (polySubspaceBasis I ((I.card - q) + (q - w))) (mulTauMap p q w I) := (rfl)

/-- Matrix-vector multiplication by `mulTauMatrix` computes `mulTauMap` in `polySubspaceBasis`
coordinates. -/
theorem mulTauMatrix_mulVec (p q w : ℕ) (I : Finset (Fin p))
    (ξ : polySubspace I (I.card - q)) :
    mulTauMatrix p q w I *ᵥ (polySubspaceBasis I (I.card - q)).equivFun ξ =
      (polySubspaceBasis I ((I.card - q) + (q - w))).equivFun (mulTauMap p q w I ξ) :=
  LinearMap.toMatrix_mulVec_repr (polySubspaceBasis I (I.card - q))
    (polySubspaceBasis I ((I.card - q) + (q - w))) (mulTauMap p q w I) ξ

/-- Bootstrap solution space `V_sol(I) = ker M_τ` inside `PolyAlg p` (SM §S3.1). -/
noncomputable def solSpace (p q w : ℕ) (I : Finset (Fin p)) :
    Submodule (ZMod 2) (PolyAlg p) :=
  (LinearMap.ker (mulTauMap p q w I)).map (polySubspace I (I.card - q)).subtype

/-- Definitional unfolding of `solSpace`. -/
theorem solSpace_def (p q w : ℕ) (I : Finset (Fin p)) :
    solSpace p q w I =
      (LinearMap.ker (mulTauMap p q w I)).map (polySubspace I (I.card - q)).subtype := (rfl)

/-- `solSpace p q w I` is contained in `polySubspace I (I.card - q)`. -/
theorem solSpace_le_polySubspace (p q w : ℕ) (I : Finset (Fin p)) :
    solSpace p q w I ≤ polySubspace I (I.card - q) := by
  rintro _ ⟨η, _, rfl⟩; exact η.2

/-- Membership characterization for `solSpace p q w I`. -/
theorem mem_solSpace_iff (p q w : ℕ) (I : Finset (Fin p)) (ξ : PolyAlg p) :
    ξ ∈ solSpace p q w I ↔ ξ ∈ polySubspace I (I.card - q) ∧ tauPoly p q w I * ξ = 0 := by
  rw [solSpace_def, Submodule.mem_map]
  refine ⟨fun ⟨η, hη, heq⟩ ↦ heq ▸ ⟨η.2, by simpa using hη⟩,
    fun ⟨hsub, hmul⟩ ↦ ⟨⟨ξ, hsub⟩, by simpa using hmul, rfl⟩⟩

/-- Matrix null-space characterization: `ξ ∈ solSpace p q w I` iff `M_τ ξ = 0` (SM Eq. (S13)). -/
theorem mem_solSpace_iff_mulVec_eq_zero (p q w : ℕ) (I : Finset (Fin p))
    (ξ : polySubspace I (I.card - q)) :
    (ξ : PolyAlg p) ∈ solSpace p q w I ↔
      mulTauMatrix p q w I *ᵥ (polySubspaceBasis I (I.card - q)).equivFun ξ = 0 := by
  rw [mem_solSpace_iff, and_iff_right ξ.2, ← mulTauMap_eq_zero_iff,
    ← (polySubspaceBasis I ((I.card - q) + (q - w))).equivFun.map_eq_zero_iff,
    ← mulTauMatrix_mulVec]

/-- Equivalence between `solSpace p q w I` and `IsBootstrapSolution p q w I` for `q < I.card`. -/
theorem mem_solSpace_iff_isBootstrapSolution {p q w : ℕ} {I : Finset (Fin p)}
    (hI : q < I.card) (ξ : PolyAlg p) :
    ξ ∈ solSpace p q w I ↔ IsBootstrapSolution p q w I ξ := by
  rw [mem_solSpace_iff, mem_polySubspace_iff, isBootstrapSolution_def, tauPoly_def]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨hI, h1, h2, h3⟩, fun ⟨_, h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

end SubspaceAndMatrix

/-! ### 2. Embeddings, Redundant Subspace `V_red`, and Primitive Quotient `V_prim` (SM §S3.2) -/

section EmbeddingsAndPrimitives

/-- Extension linear map multiplying on the right by `monomial (I \ J)` (SM §S3.2). -/
noncomputable def embedMap {p : ℕ} (J I : Finset (Fin p)) : PolyAlg p →ₗ[ZMod 2] PolyAlg p :=
  LinearMap.mulRight (ZMod 2) (monomial (I \ J))

/-- Definitional unfolding of `embedMap`. -/
theorem embedMap_def {p : ℕ} (J I : Finset (Fin p)) :
    embedMap J I = LinearMap.mulRight (ZMod 2) (monomial (I \ J)) := (rfl)

/-- Pointwise evaluation of `embedMap`. -/
@[simp, grind =]
theorem embedMap_apply {p : ℕ} (J I : Finset (Fin p)) (ξ : PolyAlg p) :
    embedMap J I ξ = ξ * monomial (I \ J) := (rfl)

/-- Embedding `I` into itself is the identity map. -/
@[simp]
theorem embedMap_self {p : ℕ} (I : Finset (Fin p)) :
    embedMap I I = LinearMap.id := by
  ext ξ; simp

private lemma union_sdiff_inter_eq {p : ℕ} {S J I : Finset (Fin p)} (hSJ : S ⊆ J) :
    (S ∪ (I \ J)) ∩ J = S := by
  ext x
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  exact ⟨fun ⟨hx, hxJ⟩ ↦ hx.elim id fun h ↦ absurd hxJ h.2, fun hx ↦ ⟨Or.inl hx, hSJ hx⟩⟩

/-- Coefficient of `S ∪ (I \ J)` in `embedMap J I ξ` equals `polyCoeff ξ S` for
`ξ ∈ supportSubalg J` and `S ⊆ J`. -/
theorem polyCoeff_embedMap_union {p : ℕ} {J I : Finset (Fin p)} {ξ : PolyAlg p}
    (hξ : ξ ∈ supportSubalg J) {S : Finset (Fin p)} (hSJ : S ⊆ J) :
    polyCoeff (embedMap J I ξ) (S ∪ (I \ J)) = polyCoeff ξ S := by
  classical
  conv_lhs => rw [embedMap_apply, poly_eq_sum_polySupp ξ, Finset.sum_mul]
  have hterm : ∀ T ∈ polySupp ξ,
      monomial T * monomial (I \ J) = monomial (T ∪ (I \ J)) := fun T hT ↦ by
    have hdisj : Disjoint T (I \ J) := Finset.disjoint_left.mpr fun x hxT hxIJ ↦
      (Finset.mem_sdiff.mp hxIJ).2 ((mem_supportSubalg_iff J ξ).mp hξ T hT hxT)
    rw [monomial_mul, ite_eq_left_iff.mpr fun h ↦ absurd hdisj h]
  rw [Finset.sum_congr rfl hterm, polyCoeff_def, ← Module.Basis.coord_apply, map_sum]
  have hsingle : ∀ T ∈ polySupp ξ,
      (polyBasis p).coord (S ∪ (I \ J)) (monomial (T ∪ (I \ J))) =
        if T = S then (1 : ZMod 2) else 0 := fun T hT ↦ by
    rw [Module.Basis.coord_apply, ← polyCoeff_def, polyCoeff_monomial]
    have hiff : T ∪ (I \ J) = S ∪ (I \ J) ↔ T = S := ⟨fun heq ↦ by
      have hTJ : T ⊆ J := (mem_supportSubalg_iff J ξ).mp hξ T hT
      calc T = (T ∪ (I \ J)) ∩ J := (union_sdiff_inter_eq hTJ).symm
        _ = (S ∪ (I \ J)) ∩ J := by rw [heq]
        _ = S := union_sdiff_inter_eq hSJ, fun h ↦ h ▸ rfl⟩
    simp [hiff]
  rw [Finset.sum_congr rfl hsingle, Finset.sum_ite_eq']
  by_cases hS : S ∈ polySupp ξ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h]
    exact ((mem_polySupp_iff_eq_one ξ S).mp hS).symm
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS]
    exact (not_not.mp ((mem_polySupp_iff ξ S).not.mp hS)).symm

/-- `embedMap J I` maps `supportSubalg J` into `supportSubalg I` when `J ⊆ I`. -/
theorem embedMap_mem_supportSubalg {p : ℕ} {J I : Finset (Fin p)} (hJI : J ⊆ I)
    {ξ : PolyAlg p} (hξ : ξ ∈ supportSubalg J) :
    embedMap J I ξ ∈ supportSubalg I := by
  rw [embedMap_apply]
  refine mul_mem_supportSubalg ?_ ((monomial_mem_supportSubalg_iff I (I \ J)).mpr sdiff_subset)
  exact (mem_supportSubalg_iff I ξ).mpr
    fun S hS ↦ ((mem_supportSubalg_iff J ξ).mp hξ S hS).trans hJI

/-- `embedMap J I` maps `polySubspace J (J.card - q)` into `polySubspace I (I.card - q)` when
`J ⊆ I` and `q < J.card`. -/
theorem embedMap_mem_polySubspace {p q : ℕ} {J I : Finset (Fin p)} (hJI : J ⊆ I)
    (hJ : q < J.card) {ξ : PolyAlg p} (hξ : ξ ∈ polySubspace J (J.card - q)) :
    embedMap J I ξ ∈ polySubspace I (I.card - q) := by
  have hdeg : (J.card - q) + (I \ J).card = I.card - q := by
    rw [Finset.card_sdiff_of_subset hJI]
    have hle : J.card ≤ I.card := Finset.card_le_card hJI
    omega
  rw [mem_polySubspace_iff, ← hdeg]
  exact ⟨embedMap_mem_supportSubalg hJI hξ.1,
    embedMap_apply J I ξ ▸ mul_mem_polyGrade hξ.2 (monomial_mem_polyGrade (I \ J))⟩

/-- `embedMap J I` is injective on `supportSubalg J`. -/
theorem embedMap_injOn_supportSubalg {p : ℕ} (J I : Finset (Fin p)) :
    Set.InjOn (embedMap J I) (supportSubalg J) := by
  intro ξ hξ η hη heq
  have hsub : ξ - η ∈ supportSubalg J := (supportSubalg J).sub_mem hξ hη
  have hzero : embedMap J I (ξ - η) = 0 := by rw [map_sub, heq, sub_self]
  rw [← sub_eq_zero]
  refine poly_ext fun S ↦ ?_
  rw [polyCoeff_zero]
  by_cases hSJ : S ⊆ J
  · rw [← polyCoeff_embedMap_union hsub hSJ, hzero, polyCoeff_zero]
  · exact not_not.mp ((mem_polySupp_iff (ξ - η) S).not.mp
      fun hS ↦ hSJ ((mem_supportSubalg_iff J (ξ - η)).mp hsub S hS))

/-- Functoriality of embeddings along `K ⊆ J ⊆ I`. -/
theorem embedMap_comp {p : ℕ} {K J I : Finset (Fin p)} (hKJ : K ⊆ J) (hJI : J ⊆ I)
    (ξ : PolyAlg p) :
    embedMap J I (embedMap K J ξ) = embedMap K I ξ := by
  rw [embedMap_apply, embedMap_apply, embedMap_apply, mul_assoc, monomial_mul]
  have hdisj : Disjoint (J \ K) (I \ J) := Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
  have hunion : (J \ K) ∪ (I \ J) = I \ K := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    refine ⟨fun h ↦ h.elim (fun h1 ↦ ⟨hJI h1.1, h1.2⟩)
      (fun h2 ↦ ⟨h2.1, fun hxK ↦ h2.2 (hKJ hxK)⟩), fun ⟨hxI, hxK⟩ ↦ ?_⟩
    exact by_cases (fun hxJ : x ∈ J ↦ Or.inl ⟨hxJ, hxK⟩) fun hxJ ↦ Or.inr ⟨hxI, hxJ⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hdisj h, hunion]

/-- Restricting `elemSym I k` under right multiplication by `monomial (I \ J)` reduces to
`elemSym J k * monomial (I \ J)` for `J ⊆ I`. -/
theorem elemSym_mul_monomial_sdiff {p : ℕ} {J I : Finset (Fin p)} (hJI : J ⊆ I) (k : ℕ) :
    elemSym I k * monomial (I \ J) = elemSym J k * monomial (I \ J) := by
  rw [elemSym_def, Finset.sum_mul, elemSym_def, Finset.sum_mul]
  symm
  refine Finset.sum_subset (Finset.powersetCard_mono hJI) fun S hSI hSJ ↦ ?_
  obtain ⟨hSub, hCard⟩ := Finset.mem_powersetCard.mp hSI
  obtain ⟨x, hxS, hxJ⟩ := Finset.not_subset.mp fun h ↦ hSJ (Finset.mem_powersetCard.mpr ⟨h, hCard⟩)
  have hndisj : ¬ Disjoint S (I \ J) :=
    Finset.not_disjoint_iff.mpr ⟨x, hxS, Finset.mem_sdiff.mpr ⟨hSub hxS, hxJ⟩⟩
  rw [monomial_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hndisj]

/-- `embedMap J I` maps `solSpace p q w J` into `solSpace p q w I` when `J ⊆ I` and `q < J.card`. -/
theorem embedMap_mapsTo_solSpace {p q w : ℕ} {J I : Finset (Fin p)} (hJI : J ⊆ I)
    (hJ : q < J.card) {ξ : PolyAlg p} (hξ : ξ ∈ solSpace p q w J) :
    embedMap J I ξ ∈ solSpace p q w I := by
  rw [mem_solSpace_iff] at hξ ⊢
  refine ⟨embedMap_mem_polySubspace hJI hJ hξ.1, ?_⟩
  rw [embedMap_apply, tauPoly_eq_elemSym, polyAlg_mul_comm (elemSym I (q - w)), mul_assoc,
    polyAlg_mul_comm (monomial (I \ J)) (elemSym I (q - w)), elemSym_mul_monomial_sdiff hJI,
    ← tauPoly_eq_elemSym, ← mul_assoc, polyAlg_mul_comm ξ (tauPoly p q w J), hξ.2, zero_mul]

/-- Subspace of redundant solutions on support `I` spanned by embedded solutions from proper
subsets `J ⊂ I` with `q < J.card` (SM Eq. (S14)). -/
noncomputable def redSpace (p q w : ℕ) (I : Finset (Fin p)) :
    Submodule (ZMod 2) (PolyAlg p) :=
  ⨆ J : {J : Finset (Fin p) // J ⊂ I ∧ q < J.card}, (solSpace p q w J.1).map (embedMap J.1 I)

/-- Definitional unfolding of `redSpace`. -/
theorem redSpace_def (p q w : ℕ) (I : Finset (Fin p)) :
    redSpace p q w I =
      ⨆ J : {J : Finset (Fin p) // J ⊂ I ∧ q < J.card},
        (solSpace p q w J.1).map (embedMap J.1 I) := (rfl)

/-- Every redundant solution is a valid solution on `I`: `redSpace p q w I ≤ solSpace p q w I`. -/
theorem redSpace_le_solSpace (p q w : ℕ) (I : Finset (Fin p)) :
    redSpace p q w I ≤ solSpace p q w I :=
  iSup_le fun ⟨_, hJI, hJ⟩ _ ⟨_, hξ, hEq⟩ ↦ hEq ▸ embedMap_mapsTo_solSpace hJI.subset hJ hξ

/-- Quotient space of primitive generators `V_prim(I) = V_sol(I) / V_red(I)` (SM Eq. (S15)). -/
noncomputable abbrev primSpace (p q w : ℕ) (I : Finset (Fin p)) : Type _ :=
  solSpace p q w I ⧸ (redSpace p q w I).comap (solSpace p q w I).subtype

/-- Package a solution `ξ ∈ solSpace p q w I` (`q < I.card`) as a `BootstrapBranch p q w`. -/
noncomputable def branchOfSol {p q w : ℕ} {I : Finset (Fin p)} (hI : q < I.card)
    {ξ : PolyAlg p} (hξ : ξ ∈ solSpace p q w I) : BootstrapBranch p q w where
  support := I
  poly := ξ
  support_card_gt := hI
  mem_supportSubalg := ((mem_solSpace_iff p q w I ξ).mp hξ).1.1
  mem_polyGrade := ((mem_solSpace_iff p q w I ξ).mp hξ).1.2
  bootstrap_eq := ((mem_solSpace_iff p q w I ξ).mp hξ).2

/-- Support of `branchOfSol hI hξ` is `I`. -/
@[simp]
theorem branchOfSol_support {p q w : ℕ} {I : Finset (Fin p)} (hI : q < I.card)
    {ξ : PolyAlg p} (hξ : ξ ∈ solSpace p q w I) :
    (branchOfSol hI hξ).support = I := (rfl)

/-- Polynomial of `branchOfSol hI hξ` is `ξ`. -/
@[simp]
theorem branchOfSol_poly {p q w : ℕ} {I : Finset (Fin p)} (hI : q < I.card)
    {ξ : PolyAlg p} (hξ : ξ ∈ solSpace p q w I) :
    (branchOfSol hI hξ).poly = ξ := (rfl)

/-- Existence of a complementary primitive subspace `P J` inside `solSpace p q w J` for every
subset `J : Finset (Fin p)`. -/
theorem exists_primitive_complement (p q w : ℕ) :
    ∃ P : Finset (Fin p) → Submodule (ZMod 2) (PolyAlg p),
      ∀ J : Finset (Fin p),
        P J ≤ solSpace p q w J ∧
        Disjoint (redSpace p q w J) (P J) ∧
        solSpace p q w J = redSpace p q w J ⊔ P J := by
  classical
  have hsingle : ∀ J : Finset (Fin p), ∃ P : Submodule (ZMod 2) (PolyAlg p),
      P ≤ solSpace p q w J ∧ Disjoint (redSpace p q w J) P ∧
        solSpace p q w J = redSpace p q w J ⊔ P := fun J ↦ by
    let V := (redSpace p q w J).comap (solSpace p q w J).subtype
    obtain ⟨P', hP'⟩ := Submodule.exists_isCompl V
    refine ⟨P'.map (solSpace p q w J).subtype, fun _ ⟨x, _, hx⟩ ↦ hx ▸ x.2, ?_, le_antisymm
      (fun x hx ↦ ?_) (sup_le (redSpace_le_solSpace p q w J) fun _ ⟨y, _, hy⟩ ↦ hy ▸ y.2)⟩
    · rw [Submodule.disjoint_def]
      rintro _ hxR ⟨y, hyP, rfl⟩
      simp [(Submodule.disjoint_def.mp hP'.disjoint) y hxR hyP]
    · obtain ⟨u, huV, v, hvP, huv⟩ := Submodule.mem_sup.mp
        ((hP'.sup_eq_top ▸ Submodule.mem_top) : (⟨x, hx⟩ : solSpace p q w J) ∈ V ⊔ P')
      have hsum : (u : PolyAlg p) + (v : PolyAlg p) = x := congrArg Subtype.val huv
      rw [← hsum]
      exact Submodule.add_mem _ (Submodule.mem_sup_left huV)
        (Submodule.mem_sup_right ⟨v, hvP, rfl⟩)
  choose P hP using hsingle
  exact ⟨P, hP⟩

/-- Any primitive complement `P I` satisfying `Disjoint (redSpace p q w I) (P I)` and
`solSpace p q w I = redSpace p q w I ⊔ P I` is linearly isomorphic to `primSpace p q w I`. -/
noncomputable def primitiveComplementEquivPrimSpace {p q w : ℕ} {I : Finset (Fin p)}
    {P : Submodule (ZMod 2) (PolyAlg p)} (hdisj : Disjoint (redSpace p q w I) P)
    (hsup : solSpace p q w I = redSpace p q w I ⊔ P) :
    P ≃ₗ[ZMod 2] primSpace p q w I := by
  let V := (redSpace p q w I).comap (solSpace p q w I).subtype
  have hPle : P ≤ solSpace p q w I := hsup ▸ le_sup_right
  let f : P →ₗ[ZMod 2] primSpace p q w I :=
    { toFun := fun x ↦ V.mkQ ⟨x.1, hPle x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearEquiv.ofBijective f ⟨fun x y hxy ↦ ?_, fun q' ↦ ?_⟩
  · have hdiff : (⟨x.1 - y.1, hPle (P.sub_mem x.2 y.2)⟩ : solSpace p q w I) ∈ V := by
      rw [← Submodule.Quotient.mk_eq_zero, ← V.mkQ_apply (⟨x.1 - y.1, _⟩ : solSpace p q w I)]
      change f (x - y) = 0
      rw [map_sub, hxy, sub_self]
    exact Subtype.ext (sub_eq_zero.mp
      ((Submodule.disjoint_def.mp hdisj) _ hdiff (P.sub_mem x.2 y.2)))
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective V q'
    obtain ⟨r, hr, p', hp', rfl⟩ := Submodule.mem_sup.mp (hsup ▸ hx)
    refine ⟨⟨p', hp'⟩, Eq.symm ?_⟩
    change Submodule.Quotient.mk (p := V) ⟨r + p', hx⟩ =
      Submodule.Quotient.mk (p := V) ⟨p', hPle hp'⟩
    rw [Submodule.Quotient.eq]
    change r + p' - p' ∈ redSpace p q w I
    simpa using hr

private lemma redSpace_and_solSpace_eq_iSup_primitive_aux {p q w : ℕ}
    (P : Finset (Fin p) → Submodule (ZMod 2) (PolyAlg p))
    (hP : ∀ J : Finset (Fin p), q < J.card → solSpace p q w J = redSpace p q w J ⊔ P J)
    (n : ℕ) :
    ∀ I : Finset (Fin p), I.card = n →
      (redSpace p q w I =
        ⨆ J : {J : Finset (Fin p) // J ⊂ I ∧ q < J.card}, (P J.1).map (embedMap J.1 I)) ∧
      (q < I.card → solSpace p q w I =
        ⨆ J : {J : Finset (Fin p) // J ⊆ I ∧ q < J.card}, (P J.1).map (embedMap J.1 I)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I hcard
    have hPle : ∀ J : Finset (Fin p), q < J.card → P J ≤ solSpace p q w J :=
      fun J hJ ↦ (hP J hJ).symm ▸ le_sup_right
    have hred : redSpace p q w I =
        ⨆ J : {J : Finset (Fin p) // J ⊂ I ∧ q < J.card}, (P J.1).map (embedMap J.1 I) := by
      apply le_antisymm
      · refine iSup_le fun ⟨J, hJI, hJ⟩ ↦ ?_
        rw [(ih J.card (hcard ▸ Finset.card_lt_card hJI) J rfl).2 hJ, Submodule.map_iSup]
        refine iSup_le fun ⟨K, hKJ, hK⟩ ↦ ?_
        rw [← Submodule.map_comp,
          show (embedMap J I).comp (embedMap K J) = embedMap K I from
            LinearMap.ext fun ξ ↦ embedMap_comp hKJ hJI.subset ξ]
        exact le_iSup (fun L : {L : Finset (Fin p) // L ⊂ I ∧ q < L.card} ↦
          (P L.1).map (embedMap L.1 I)) ⟨K, Finset.ssubset_of_subset_of_ssubset hKJ hJI, hK⟩
      · exact iSup_le fun ⟨J, hJI, hJ⟩ ↦ le_trans (Submodule.map_mono (hPle J hJ))
          (le_iSup (fun L : {L : Finset (Fin p) // L ⊂ I ∧ q < L.card} ↦
            (solSpace p q w L.1).map (embedMap L.1 I)) ⟨J, hJI, hJ⟩)
    refine ⟨hred, fun hI ↦ le_antisymm ?_ ?_⟩
    · rw [hP I hI, hred]
      refine sup_le (iSup_le fun ⟨J, hJI, hJ⟩ ↦ le_iSup (fun L : {L : Finset (Fin p) //
          L ⊆ I ∧ q < L.card} ↦ (P L.1).map (embedMap L.1 I)) ⟨J, hJI.subset, hJ⟩) ?_
      rw [← show (P I).map (embedMap I I) = P I by rw [embedMap_self, Submodule.map_id]]
      exact le_iSup (fun L : {L : Finset (Fin p) // L ⊆ I ∧ q < L.card} ↦
        (P L.1).map (embedMap L.1 I)) ⟨I, Subset.rfl, hI⟩
    · exact iSup_le fun ⟨J, hJI, hJ⟩ _ ⟨η, hη, hEq⟩ ↦
        hEq ▸ embedMap_mapsTo_solSpace hJI hJ (hPle J hJ hη)

/-- **Inductive primitive span of `redSpace` (SM §S3.2)**:
for any primitive complement family `P`, `redSpace p q w I` equals the supremum of embedded
primitive subspaces `(P J).map (embedMap J I)` over `J ⊂ I` with `q < J.card`. -/
theorem redSpace_eq_iSup_primitive {p q w : ℕ}
    (P : Finset (Fin p) → Submodule (ZMod 2) (PolyAlg p))
    (hP : ∀ J : Finset (Fin p), q < J.card → solSpace p q w J = redSpace p q w J ⊔ P J)
    (I : Finset (Fin p)) :
    redSpace p q w I =
      ⨆ J : {J : Finset (Fin p) // J ⊂ I ∧ q < J.card}, (P J.1).map (embedMap J.1 I) :=
  (redSpace_and_solSpace_eq_iSup_primitive_aux P hP I.card I rfl).1

/-- **Inductive primitive span of `solSpace` (SM §S3.2)**:
for `q < I.card`, `solSpace p q w I` equals the supremum of embedded primitive subspaces
`(P J).map (embedMap J I)` over `J ⊆ I` with `q < J.card`. -/
theorem solSpace_eq_iSup_primitive {p q w : ℕ}
    (P : Finset (Fin p) → Submodule (ZMod 2) (PolyAlg p))
    (hP : ∀ J : Finset (Fin p), q < J.card → solSpace p q w J = redSpace p q w J ⊔ P J)
    {I : Finset (Fin p)} (hI : q < I.card) :
    solSpace p q w I =
      ⨆ J : {J : Finset (Fin p) // J ⊆ I ∧ q < J.card}, (P J.1).map (embedMap J.1 I) :=
  (redSpace_and_solSpace_eq_iSup_primitive_aux P hP I.card I rfl).2 hI

/-- **Primitive generator completeness on `C_q^{TP}` (SM §S3.2)**:
for any code family `C` and any solution `ξ ∈ solSpace p q w I` (`q < I.card`), the branch image
`range ((branchOfSol hI hξ).branchMap C)` is contained in the supremum of images of primitive
branches `b` with `b.support ⊆ I` and `b.poly ∈ P b.support`. -/
theorem solSpace_image_le_primitive {p q w : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    (P : Finset (Fin p) → Submodule (ZMod 2) (PolyAlg p))
    (hP : ∀ J : Finset (Fin p), q < J.card → solSpace p q w J = redSpace p q w J ⊔ P J)
    {I : Finset (Fin p)} (hI : q < I.card) {ξ : PolyAlg p} (hξ : ξ ∈ solSpace p q w I) :
    LinearMap.range ((branchOfSol hI hξ).branchMap C) ≤
      ⨆ (b : BootstrapBranch p q w) (_ : b.support ⊆ I) (_ : b.poly ∈ P b.support),
        LinearMap.range (b.branchMap C) := by
  let Target : Submodule (ZMod 2) (qbpQubitSpace Bit Check q) :=
    ⨆ (b : BootstrapBranch p q w) (_ : b.support ⊆ I) (_ : b.poly ∈ P b.support),
      LinearMap.range (b.branchMap C)
  let Good : Submodule (ZMod 2) (PolyAlg p) :=
    { carrier := {η | ∃ hη : η ∈ solSpace p q w I,
        LinearMap.range ((branchOfSol hI hη).branchMap C) ≤ Target}
      zero_mem' := ⟨(solSpace p q w I).zero_mem, by
        rintro _ ⟨v, rfl⟩
        have hv0 : (branchOfSol hI (solSpace p q w I).zero_mem).branchMap C v = 0 :=
          Subtype.ext (by simp)
        exact hv0 ▸ Target.zero_mem⟩
      add_mem' := by
        rintro η₁ η₂ ⟨h₁, hr₁⟩ ⟨h₂, hr₂⟩
        have h₁₂ := (solSpace p q w I).add_mem h₁ h₂
        let br := fun l : Bool ↦ cond l (branchOfSol hI h₁) (branchOfSol hI h₂)
        have hred := qbp_branch_redundant_same_support C br (branchOfSol hI h₁₂)
          (Submodule.add_mem _ (Submodule.subset_span ⟨true, rfl, rfl⟩)
            (Submodule.subset_span ⟨false, rfl, rfl⟩))
        exact ⟨h₁₂, le_trans hred (iSup_le fun l ↦ Bool.rec hr₂ hr₁ l)⟩
      smul_mem' := by
        rintro r η ⟨hη, hr⟩
        have hrη := (solSpace p q w I).smul_mem r hη
        let br := fun _ : Unit ↦ branchOfSol hI hη
        have hred := qbp_branch_redundant_same_support C br (branchOfSol hI hrη)
          (Submodule.smul_mem _ r (Submodule.subset_span ⟨(), rfl, rfl⟩))
        exact ⟨hrη, le_trans hred (iSup_le fun _ ↦ hr)⟩ }
  have hsol_le : solSpace p q w I ≤ Good := by
    rw [solSpace_eq_iSup_primitive P hP hI]
    refine iSup_le fun ⟨J, hJI, hJ⟩ _ ⟨η, hηP, hEq⟩ ↦ hEq ▸ ?_
    have hη_sol : η ∈ solSpace p q w J := ((hP J hJ).symm ▸ le_sup_right) hηP
    have hmem := embedMap_mapsTo_solSpace hJI hJ hη_sol
    have hred := qbp_branch_redundant_extension C (b := branchOfSol hI hmem)
      (b' := branchOfSol hJ hη_sol) hJI (by simp)
    exact ⟨hmem, le_trans hred (le_iSup_of_le (branchOfSol hJ hη_sol)
      (le_iSup_of_le hJI (le_iSup_of_le hηP le_rfl)))⟩
  exact (hsol_le hξ).2

end EmbeddingsAndPrimitives

/-! ### 3. Greedy Weight Optimization Algorithm and Termination (SM §S3.3) -/

section GreedyOptimization

/-- Single greedy replacement step updating entry `i` to `G i + G j` for `i ≠ j` (SM §S3.3). -/
noncomputable def greedyReplace {p m : ℕ} (G : Fin m → PolyAlg p) (i j : Fin m)
    (_ : i ≠ j) : Fin m → PolyAlg p :=
  Function.update G i (G i + G j)

/-- Definitional unfolding of `greedyReplace`. -/
theorem greedyReplace_def {p m : ℕ} (G : Fin m → PolyAlg p) (i j : Fin m) (hij : i ≠ j) :
    greedyReplace G i j hij = Function.update G i (G i + G j) := (rfl)

/-- Value of `greedyReplace G i j hij` at index `i`. -/
@[simp]
theorem greedyReplace_self {p m : ℕ} (G : Fin m → PolyAlg p) (i j : Fin m) (hij : i ≠ j) :
    greedyReplace G i j hij i = G i + G j := by
  rw [greedyReplace_def, Function.update_self]

/-- Value of `greedyReplace G i j hij` at index `k ≠ i`. -/
@[simp]
theorem greedyReplace_of_ne {p m : ℕ} (G : Fin m → PolyAlg p) {i j k : Fin m} (hij : i ≠ j)
    (hki : k ≠ i) :
    greedyReplace G i j hij k = G k := by
  rw [greedyReplace_def, Function.update_of_ne hki]

/-- Total Hamming weight `∑ i, polyWeight (G i)` of a generator tuple `G` (SM §S3.3). -/
noncomputable def totalPolyWeight {p m : ℕ} (G : Fin m → PolyAlg p) : ℕ :=
  ∑ i : Fin m, polyWeight (G i)

/-- Definitional unfolding of `totalPolyWeight`. -/
theorem totalPolyWeight_def {p m : ℕ} (G : Fin m → PolyAlg p) :
    totalPolyWeight G = ∑ i : Fin m, polyWeight (G i) := (rfl)

/-- `greedyReplace` preserves membership in any submodule `S`. -/
theorem greedyReplace_mem_submodule {p m : ℕ} {S : Submodule (ZMod 2) (PolyAlg p)}
    {G : Fin m → PolyAlg p} {i j : Fin m} (hij : i ≠ j) (hG : ∀ k, G k ∈ S) :
    ∀ k, greedyReplace G i j hij k ∈ S := fun k ↦ by
  by_cases hki : k = i
  · subst hki; rw [greedyReplace_self]; exact S.add_mem (hG k) (hG j)
  · rw [greedyReplace_of_ne G hij hki]; exact hG k

/-- `greedyReplace` preserves the `ZMod 2`-linear span of `G`. -/
theorem span_greedyReplace {p m : ℕ} (G : Fin m → PolyAlg p) (i j : Fin m) (hij : i ≠ j) :
    Submodule.span (ZMod 2) (Set.range (greedyReplace G i j hij)) =
      Submodule.span (ZMod 2) (Set.range G) := by
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨k, rfl⟩ <;> by_cases hki : k = i
  · subst hki; rw [greedyReplace_self]
    exact Submodule.add_mem _ (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
  · rw [greedyReplace_of_ne G hij hki]; exact Submodule.subset_span ⟨k, rfl⟩
  · subst hki
    have hdiff : greedyReplace G k j hij k - greedyReplace G k j hij j = G k := by
      rw [greedyReplace_self, greedyReplace_of_ne G hij hij.symm, add_sub_cancel_right]
    rw [← hdiff]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
  · rw [← greedyReplace_of_ne G hij hki]; exact Submodule.subset_span ⟨k, rfl⟩

/-- `greedyReplace` preserves linear independence over `ZMod 2`. -/
theorem linearIndependent_greedyReplace {p m : ℕ} {G : Fin m → PolyAlg p} {i j : Fin m}
    (hij : i ≠ j) (hG : LinearIndependent (ZMod 2) G) :
    LinearIndependent (ZMod 2) (greedyReplace G i j hij) := by
  rw [Fintype.linearIndependent_iff] at hG ⊢
  intro c hc
  have hsum : ∑ k : Fin m, (c k + if k = j then c i else 0) • G k = 0 := by
    have hsplit : ∀ k : Fin m,
        c k • greedyReplace G i j hij k = c k • G k + (if k = i then c i • G j else 0) := fun k ↦ by
      by_cases hki : k = i
      · subst hki; rw [greedyReplace_self, smul_add, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · rw [greedyReplace_of_ne G hij hki, ite_eq_right_iff.mpr fun h ↦ absurd h hki, add_zero]
    have hrhs : ∀ k : Fin m,
        (c k + if k = j then c i else 0) • G k =
          c k • G k + (if k = j then c i • G j else 0) := fun k ↦ by
      rw [add_smul]; by_cases hkj : k = j <;> simp [hkj]
    simp only [hrhs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simpa only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] using hc
  have hcoeff := hG (fun k ↦ c k + if k = j then c i else 0) hsum
  have hci : c i = 0 := by simpa [hij] using hcoeff i
  exact fun k ↦ by simpa [hci] using hcoeff k

/-- When `polyWeight (G i + G j) < polyWeight (G i)`, `greedyReplace G i j hij` strictly reduces
`totalPolyWeight`. -/
theorem totalPolyWeight_greedyReplace_lt {p m : ℕ} {G : Fin m → PolyAlg p} {i j : Fin m}
    (hij : i ≠ j) (hlt : polyWeight (G i + G j) < polyWeight (G i)) :
    totalPolyWeight (greedyReplace G i j hij) < totalPolyWeight G := by
  rw [totalPolyWeight_def, totalPolyWeight_def,
    ← Finset.add_sum_erase Finset.univ (fun k ↦ polyWeight (greedyReplace G i j hij k))
      (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun k ↦ polyWeight (G k)) (Finset.mem_univ i)]
  have hrest : ∑ k ∈ Finset.univ.erase i, polyWeight (greedyReplace G i j hij k) =
      ∑ k ∈ Finset.univ.erase i, polyWeight (G k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [greedyReplace_of_ne G hij (Finset.ne_of_mem_erase hk)]
  rw [greedyReplace_self, hrest]
  exact Nat.add_lt_add_right hlt _

private noncomputable def improvingPair {p m : ℕ} (G : Fin m → PolyAlg p) :
    Option (Fin m × Fin m) :=
  ((List.finRange m).flatMap fun i ↦ (List.finRange m).map (i, ·)).find?
    fun x ↦ decide (x.1 ≠ x.2 ∧ polyWeight (G x.1 + G x.2) < polyWeight (G x.1))

private lemma improvingPair_some {p m : ℕ} {G : Fin m → PolyAlg p} {x : Fin m × Fin m}
    (hx : improvingPair G = some x) :
    x.1 ≠ x.2 ∧ polyWeight (G x.1 + G x.2) < polyWeight (G x.1) := by
  simpa using List.find?_some hx

private lemma improvingPair_none {p m : ℕ} {G : Fin m → PolyAlg p}
    (hnone : improvingPair G = none) (i j : Fin m) (hij : i ≠ j) :
    polyWeight (G i) ≤ polyWeight (G i + G j) := by
  have hmem : (i, j) ∈ (List.finRange m).flatMap fun a ↦ (List.finRange m).map (a, ·) :=
    List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  have hfalse := List.find?_eq_none.mp hnone (i, j) hmem
  simp only [decide_eq_true_eq, not_and, not_lt] at hfalse
  exact hfalse hij

/-- Greedy weight-optimization algorithm (SM §S3.3): iteratively replaces `G i` by `G i + G j`
(`i ≠ j`) whenever `polyWeight (G i + G j) < polyWeight (G i)` until reaching a local minimum. -/
noncomputable def greedyOptimize {p m : ℕ} (G : Fin m → PolyAlg p) : Fin m → PolyAlg p :=
  match h : improvingPair G with
  | none => G
  | some x =>
    have hx := improvingPair_some h
    greedyOptimize (greedyReplace G x.1 x.2 hx.1)
termination_by totalPolyWeight G
decreasing_by
  exact totalPolyWeight_greedyReplace_lt hx.1 hx.2

private lemma greedyOptimize_none {p m : ℕ} {G : Fin m → PolyAlg p}
    (hnone : improvingPair G = none) : greedyOptimize G = G := by
  conv_lhs => rw [greedyOptimize]
  split <;> rename_i h
  · rfl
  · exact absurd (hnone.symm.trans h) (by simp)

private lemma greedyOptimize_some {p m : ℕ} {G : Fin m → PolyAlg p} {x : Fin m × Fin m}
    (hx : improvingPair G = some x) :
    greedyOptimize G = greedyOptimize (greedyReplace G x.1 x.2 (improvingPair_some hx).1) := by
  conv_lhs => rw [greedyOptimize]
  split <;> rename_i h
  · exact absurd (hx.symm.trans h) (by simp)
  · obtain rfl := Option.some.inj (hx.symm.trans h); rfl

private theorem greedyOptimize_rec {p m : ℕ}
    (P : (Fin m → PolyAlg p) → (Fin m → PolyAlg p) → Prop)
    (hbase : ∀ G, improvingPair G = none → P G G)
    (hstep : ∀ G x (hx : improvingPair G = some x),
      P (greedyReplace G x.1 x.2 (improvingPair_some hx).1)
        (greedyOptimize (greedyReplace G x.1 x.2 (improvingPair_some hx).1)) →
      P G (greedyOptimize (greedyReplace G x.1 x.2 (improvingPair_some hx).1)))
    (G : Fin m → PolyAlg p) :
    P G (greedyOptimize G) := by
  suffices h : ∀ n : ℕ, ∀ H : Fin m → PolyAlg p, totalPolyWeight H = n →
      P H (greedyOptimize H) from h (totalPolyWeight G) G rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hwn
    cases hpair : improvingPair H with
    | none => rw [greedyOptimize_none hpair]; exact hbase H hpair
    | some x =>
      have hx := improvingPair_some hpair
      have hlt := hwn ▸ totalPolyWeight_greedyReplace_lt hx.1 hx.2
      rw [greedyOptimize_some hpair]
      exact hstep H x hpair (ih _ hlt (greedyReplace H x.1 x.2 hx.1) rfl)

/-- `greedyOptimize` preserves the `ZMod 2`-linear span of `G`. -/
theorem span_greedyOptimize {p m : ℕ} (G : Fin m → PolyAlg p) :
    Submodule.span (ZMod 2) (Set.range (greedyOptimize G)) =
      Submodule.span (ZMod 2) (Set.range G) :=
  greedyOptimize_rec
    (fun H H' ↦ Submodule.span (ZMod 2) (Set.range H') = Submodule.span (ZMod 2) (Set.range H))
    (fun _ _ ↦ rfl) (fun H x hx ih ↦ ih.trans (span_greedyReplace H x.1 x.2
      (improvingPair_some hx).1)) G

/-- `greedyOptimize` preserves linear independence over `ZMod 2`. -/
theorem linearIndependent_greedyOptimize {p m : ℕ} {G : Fin m → PolyAlg p}
    (hG : LinearIndependent (ZMod 2) G) :
    LinearIndependent (ZMod 2) (greedyOptimize G) :=
  greedyOptimize_rec (fun H H' ↦ LinearIndependent (ZMod 2) H → LinearIndependent (ZMod 2) H')
    (fun _ _ ↦ id)
    (fun _ _ hx ih hH ↦ ih (linearIndependent_greedyReplace (improvingPair_some hx).1 hH)) G hG

/-- `greedyOptimize` preserves membership in any submodule `S`. -/
theorem greedyOptimize_mem_submodule {p m : ℕ} {S : Submodule (ZMod 2) (PolyAlg p)}
    {G : Fin m → PolyAlg p} (hG : ∀ k, G k ∈ S) :
    ∀ k, greedyOptimize G k ∈ S :=
  greedyOptimize_rec (fun H H' ↦ (∀ k, H k ∈ S) → (∀ k, H' k ∈ S)) (fun _ _ ↦ id)
    (fun _ _ hx ih hH ↦ ih (greedyReplace_mem_submodule (improvingPair_some hx).1 hH)) G hG

/-- `greedyOptimize` does not increase `totalPolyWeight`. -/
theorem totalPolyWeight_greedyOptimize_le {p m : ℕ} (G : Fin m → PolyAlg p) :
    totalPolyWeight (greedyOptimize G) ≤ totalPolyWeight G :=
  greedyOptimize_rec (fun H H' ↦ totalPolyWeight H' ≤ totalPolyWeight H) (fun _ _ ↦ le_rfl)
    (fun _ _ hx ih ↦ le_trans ih (totalPolyWeight_greedyReplace_lt (improvingPair_some hx).1
      (improvingPair_some hx).2).le) G

/-- Output of `greedyOptimize` is a local weight minimum: no pairwise sum `G' i + G' j` (`i ≠ j`)
has strictly smaller Hamming weight than `G' i` (SM Eq. (S16)). -/
theorem greedyOptimize_isLocalMin {p m : ℕ} (G : Fin m → PolyAlg p) :
    ∀ i j : Fin m, i ≠ j →
      polyWeight (greedyOptimize G i) ≤ polyWeight (greedyOptimize G i + greedyOptimize G j) :=
  greedyOptimize_rec
    (fun _ H' ↦ ∀ i j : Fin m, i ≠ j → polyWeight (H' i) ≤ polyWeight (H' i + H' j))
    (fun _ hnone ↦ improvingPair_none hnone) (fun _ _ _ ih ↦ ih) G

private lemma branch_iSup_le_of_span {p q w m : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {I : Finset (Fin p)} (hI : q < I.card) {G H : Fin m → PolyAlg p}
    (hG : ∀ k, G k ∈ solSpace p q w I) (hH : ∀ k, H k ∈ solSpace p q w I)
    (hspan : Submodule.span (ZMod 2) (Set.range G) ≤
      Submodule.span (ZMod 2) (Set.range H)) :
    (⨆ k : Fin m, LinearMap.range ((branchOfSol hI (hG k)).branchMap C)) ≤
      ⨆ k : Fin m, LinearMap.range ((branchOfSol hI (hH k)).branchMap C) := by
  refine iSup_le fun k ↦ qbp_branch_redundant_same_support C (fun l ↦ branchOfSol hI (hH l))
    (branchOfSol hI (hG k)) ?_
  have hset : Set.range H ⊆ {ξ : PolyAlg p | ∃ l : Fin m,
      (branchOfSol hI (hH l)).support = (branchOfSol hI (hG k)).support ∧
        (branchOfSol hI (hH l)).poly = ξ} := by
    rintro _ ⟨l, rfl⟩
    exact ⟨l, rfl, rfl⟩
  exact Submodule.span_mono hset (hspan (Submodule.subset_span ⟨k, rfl⟩))

/-- Replacing a solution tuple `G` in `solSpace p q w I` (`q < I.card`) with `greedyOptimize G`
produces branches covering the exact same stabilizer image in `qbpQubitSpace Bit Check q`. -/
theorem greedyOptimize_branch_iSup_range {p q w m : ℕ} {Bit Check : Fin p → Type*}
    [∀ i, Finite (Bit i)] [∀ i, Finite (Check i)]
    (C : Π i : Fin p, ClassicalCode (Bit i) (Check i))
    {I : Finset (Fin p)} (hI : q < I.card) {G : Fin m → PolyAlg p}
    (hG : ∀ k, G k ∈ solSpace p q w I) :
    (⨆ k : Fin m,
      LinearMap.range ((branchOfSol hI (greedyOptimize_mem_submodule hG k)).branchMap C)) =
      ⨆ k : Fin m, LinearMap.range ((branchOfSol hI (hG k)).branchMap C) :=
  le_antisymm
    (branch_iSup_le_of_span C hI (greedyOptimize_mem_submodule hG) hG (span_greedyOptimize G).le)
    (branch_iSup_le_of_span C hI hG (greedyOptimize_mem_submodule hG) (span_greedyOptimize G).ge)

end GreedyOptimization

end Papers.arxiv_2601_22363
