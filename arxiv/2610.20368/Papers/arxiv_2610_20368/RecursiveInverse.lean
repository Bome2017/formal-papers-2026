module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjaye Ramgoolam, Michał Studziński,
   "Degeneracy graph determinants and higher-dimensional Young diagrams", arXiv:2610.20368 (v1),
   https://arxiv.org/abs/2610.20368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2610_20368.DeterminantFormula
public import TauCeti.LinearAlgebra.Matrix.Triangular

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum

/-!
# Explicit and Recursive Inversion of Graph Evaluation Matrices

Formalizes Section 4.3 (`sec:inverse-evaluation`, excluding the worked $D = (2, 3)$ example) of
`arXiv:2610.20368v1` under standard Lean axioms:
1. Inverse factorization $\mathcal{M}^{-1} = U \mathcal{N}^{-1}$
   (`eq:inverse-evaluation-factorisation`).
2. Unitriangular change-of-basis inverse $U^{-1} = \sum_{r=0}^{D_L-1} (-K_U)^r$
   (`eq:inverse-unitriangular-change`).
3. Initial-segment triangular inversion $\mathcal{N}^{-1} = \mathcal{N}_{\mathrm{diag}}^{-1}
   \sum_{r=0}^{D_L-1} (-K_{\mathcal{N}})^r$ (`eq:inverse-monomial-evaluation`) and monotone-chain
   expansion of powers of strictly lower-triangular matrices.
4. General recursive inversion over a field (`eq:Einverse-general`, $L = 1$ closed form, Steps 1–3
   with `step1DivDiff`, `newtonBlockReducedMatrix`, block back-substitution
   `eq:block-back-substitution`, `recursiveNewtonInvApply`, `recursiveNewtonInv`), and the
   adjugate denominator identity.

## Source correspondence
`arXiv:2610.20368v1` (`Proof-Geom-ExtendedV6.tex`), Section `sec:inverse-evaluation`, lines
2273–2394 (`eq:inverse-evaluation-factorisation`, `eq:inverse-unitriangular-change`,
`eq:inverse-monomial-evaluation`, `eq:Einverse-general`, `eq:block-back-substitution`).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2610_20368

open scoped Matrix

namespace DegeneracyGraph

private theorem injOn_excisedEigenvalues {L : ℕ} (Γ : DegeneracyGraph L) {R : Type*}
    (hL2 : 2 ≤ L) (d : ℕ+) (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (x : Γ.Eigenvalues R)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u))
    (j : Fin (L - 1)) (u : (Γ.excisedGraph hL2 d hd).Node j.castSucc) :
    Set.InjOn (Γ.excisedEigenvalues hL2 d hd x j) ((Γ.excisedGraph hL2 d hd).children j u) := by
  intro v₁ hv₁ v₂ hv₂ hEq
  rw [excisedEigenvalues_apply, excisedEigenvalues_apply] at hEq
  have hm (v) (hv : v ∈ (Γ.excisedGraph hL2 d hd).children j u) := Γ.mem_children_iff.mpr
    ((Γ.excisedNodeEmb_parent hL2 d hd j v).symm.trans (congrArg (Γ.excisedNodeEmb hL2 d hd
      j.castSucc) ((Γ.excisedGraph hL2 d hd).mem_children_iff.mp hv)))
  exact (Γ.excisedNodeEmb hL2 d hd j.succ).injective (hx _ _ (hm v₁ hv₁) (hm v₂ hv₂) hEq)

private theorem inv_one_add_of_pow_eq_zero {R : Type*} [Ring R] {K : R} {m : ℕ}
    (hm : K ^ m = 0) :
    (∑ r ∈ Finset.range m, (-K) ^ r) * (1 + K) = 1 ∧
      (1 + K) * (∑ r ∈ Finset.range m, (-K) ^ r) = 1 := by
  have hpow : (-K) ^ m = 0 := by
    rw [neg_eq_neg_one_mul, (Commute.neg_one_left K).mul_pow, hm, mul_zero]
  have hleft := geom_sum_mul (-K) m
  have hright := mul_geom_sum (-K) m
  rw [hpow, zero_sub] at hleft hright
  have hneg1 : -(-K - 1) = 1 + K := by rw [neg_sub, sub_neg_eq_add, add_comm]
  refine ⟨?_, ?_⟩
  · calc (∑ r ∈ Finset.range m, (-K) ^ r) * (1 + K)
        = -((∑ r ∈ Finset.range m, (-K) ^ r) * (-K - 1)) := by rw [← hneg1, mul_neg]
      _ = -(-1) := by rw [hleft]
      _ = 1 := neg_neg 1
  · calc (1 + K) * (∑ r ∈ Finset.range m, (-K) ^ r)
        = -((-K - 1) * ∑ r ∈ Finset.range m, (-K) ^ r) := by rw [← hneg1, neg_mul]
      _ = -(-1) := by rw [hright]
      _ = 1 := neg_neg 1

/-! ### 1. Factorization of inverses (`eq:inverse-evaluation-factorisation`) -/

section InverseFactorization

variable {L : ℕ} (Γ : DegeneracyGraph L) {R : Type*} [CommRing R]

/-- The change-of-basis matrix $U$ is always a unit over any commutative ring. -/
theorem isUnit_newtonChangeMatrix (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    IsUnit (Γ.newtonChangeMatrix x hL) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [Γ.det_newtonChangeMatrix x hL]; exact isUnit_one)

/-- When $\det \mathcal{M}$ is a unit, $\det \mathcal{N}$ is a unit. -/
theorem isUnit_det_newtonEvalMatrix_of_det {x : Γ.Eigenvalues R} {hL : 1 ≤ L}
    (hDet : IsUnit (Γ.monomialEvalMatrix x hL).det) :
    IsUnit (Γ.newtonEvalMatrix x hL).det := by
  rwa [← Γ.det_monomialEvalMatrix_eq_det_newtonEvalMatrix x hL]

/-- When $\det \mathcal{M}$ is a unit, $\mathcal{N}$ is invertible. -/
theorem isUnit_newtonEvalMatrix_of_det {x : Γ.Eigenvalues R} {hL : 1 ≤ L}
    (hDet : IsUnit (Γ.monomialEvalMatrix x hL).det) :
    IsUnit (Γ.newtonEvalMatrix x hL) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Γ.isUnit_det_newtonEvalMatrix_of_det hDet)

/-- **Inverse evaluation factorization** (`eq:inverse-evaluation-factorisation`):
$\mathcal{M}^{-1} = U \mathcal{N}^{-1}$ whenever $\det \mathcal{M}$ is a unit. -/
theorem inv_monomialEvalMatrix_eq_newtonChangeMatrix_mul_inv (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hDet : IsUnit (Γ.monomialEvalMatrix x hL).det) :
    (Γ.monomialEvalMatrix x hL)⁻¹ =
      Γ.newtonChangeMatrix x hL * (Γ.newtonEvalMatrix x hL)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.mul_assoc, ← Γ.newtonEvalMatrix_eq_monomialEvalMatrix_mul x hL]
  exact Matrix.mul_nonsing_inv _ (Γ.isUnit_det_newtonEvalMatrix_of_det hDet)

/-- Specialization of $\mathcal{M}^{-1} = U \mathcal{N}^{-1}$ under unit sibling differences. -/
theorem inv_monomialEvalMatrix_eq_newtonChangeMatrix_mul_inv_of_unitDiff (x : Γ.Eigenvalues R)
    (hL : 1 ≤ L)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc) ⦃p q : Γ.Node i.succ⦄,
      p ∈ Γ.children i u → q ∈ Γ.children i u → p < q → IsUnit (x i q - x i p)) :
    (Γ.monomialEvalMatrix x hL)⁻¹ =
      Γ.newtonChangeMatrix x hL * (Γ.newtonEvalMatrix x hL)⁻¹ :=
  Γ.inv_monomialEvalMatrix_eq_newtonChangeMatrix_mul_inv x hL
    (Γ.isUnit_det_monomialEvalMatrix x hL hx)

end InverseFactorization

/-! ### 2. Unitriangular change-of-basis inverse (`eq:inverse-unitriangular-change`) -/

section UnitriangularChange

variable {L : ℕ} (Γ : DegeneracyGraph L) {R : Type*} [CommRing R]

/-- Reindexed by total degree $\deg(T) = \sum_i \mathrm{expVec}(T)_i$, the change-of-basis matrix
$U$ is upper unitriangular (`eq:Umatrix`, `eq:inverse-unitriangular-change`). -/
theorem isUpperUnitriangular_reindex_newtonChangeMatrix (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    let deg : Γ.FinalNode → ℕ := fun T ↦ ∑ i : Fin L, (Γ.rankDataOfNode hL T).expVec i
    let σ := Tuple.sort deg
    (Matrix.reindex σ.symm σ.symm (Γ.newtonChangeMatrix x hL)).IsUpperUnitriangular := by
  intro deg σ
  refine (Matrix.isUpperUnitriangular_def _).mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · change Γ.newtonChangeMatrix x hL (σ i) (σ j) = 0
    by_contra hU
    have hne : σ i ≠ σ j := σ.injective.ne (ne_of_gt hij)
    have hdeg_lt : deg (σ i) < deg (σ j) :=
      Γ.sum_expVec_lt_of_newtonChangeMatrix_ne_zero x hL hne hU
    exact not_lt_of_ge (Tuple.monotone_sort deg hij.le) hdeg_lt
  · exact Γ.newtonChangeMatrix_diag x hL (σ i)

/-- $(U - 1)^{D_L} = 0$ (`eq:inverse-unitriangular-change`). -/
theorem pow_card_newtonChangeMatrix_sub_one (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (Γ.newtonChangeMatrix x hL - 1) ^ Γ.layerCard (Fin.last L) = 0 := by
  let deg : Γ.FinalNode → ℕ := fun T ↦ ∑ i : Fin L, (Γ.rankDataOfNode hL T).expVec i
  let σ := Tuple.sort deg
  let φ := Matrix.reindexRingEquiv R σ.symm
  have hU : (φ (Γ.newtonChangeMatrix x hL)).IsUpperUnitriangular :=
    Γ.isUpperUnitriangular_reindex_newtonChangeMatrix x hL
  have hpow : (φ (Γ.newtonChangeMatrix x hL - 1)) ^ Fintype.card Γ.FinalNode = 0 := by
    rw [map_sub, map_one]
    exact Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero
      hU.isUpperTriangular_sub_one hU.sub_one_apply_diag
  rw [← map_pow, ← map_zero φ] at hpow
  simpa only [Fintype.card_fin] using φ.injective hpow

/-- $U - 1$ is nilpotent (`eq:inverse-unitriangular-change`). -/
theorem isNilpotent_newtonChangeMatrix_sub_one (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    IsNilpotent (Γ.newtonChangeMatrix x hL - 1) :=
  ⟨Γ.layerCard (Fin.last L), Γ.pow_card_newtonChangeMatrix_sub_one x hL⟩

/-- **Unitriangular change-of-basis inverse** (`eq:inverse-unitriangular-change`):
$U^{-1} = \sum_{r=0}^{D_L - 1} (-(U - 1))^r$. -/
theorem inv_newtonChangeMatrix_eq_geom_sum (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    (Γ.newtonChangeMatrix x hL)⁻¹ =
      ∑ r ∈ Finset.range (Γ.layerCard (Fin.last L)),
        (-(Γ.newtonChangeMatrix x hL - 1)) ^ r := by
  refine Matrix.inv_eq_left_inv ?_
  have h := (inv_one_add_of_pow_eq_zero (Γ.pow_card_newtonChangeMatrix_sub_one x hL)).1
  rwa [add_sub_cancel] at h

end UnitriangularChange

/-! ### 3. Initial-segment triangular inversion and monotone chains
(`eq:inverse-monomial-evaluation`) -/

section TriangularInversion

variable {L : ℕ} (Γ : DegeneracyGraph L) {R : Type*} [CommRing R]

/-- Diagonal part $\mathcal{N}_{\mathrm{diag}}$ of the Newton evaluation matrix. -/
noncomputable def newtonDiagMatrix (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    Matrix Γ.FinalNode Γ.FinalNode R :=
  Matrix.diagonal (fun T ↦ Γ.newtonEvalMatrix x hL T T)

theorem newtonDiagMatrix_def (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    Γ.newtonDiagMatrix x hL = Matrix.diagonal (fun T ↦ Γ.newtonEvalMatrix x hL T T) := by
  rfl

@[simp]
theorem newtonDiagMatrix_apply (x : Γ.Eigenvalues R) (hL : 1 ≤ L) (T' T : Γ.FinalNode) :
    Γ.newtonDiagMatrix x hL T' T =
      if T' = T then Γ.newtonEvalMatrix x hL T T else 0 := by
  rw [newtonDiagMatrix_def, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Pointwise inverse diagonal matrix $\mathrm{diag}((\mathcal{N}_{T,T})^{-1})$. -/
noncomputable def newtonDiagInvMatrix (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    Matrix Γ.FinalNode Γ.FinalNode R :=
  Matrix.diagonal (fun T ↦ Ring.inverse (Γ.newtonEvalMatrix x hL T T))

theorem newtonDiagInvMatrix_def (x : Γ.Eigenvalues R) (hL : 1 ≤ L) :
    Γ.newtonDiagInvMatrix x hL =
      Matrix.diagonal (fun T ↦ Ring.inverse (Γ.newtonEvalMatrix x hL T T)) := by
  rfl

@[simp]
theorem newtonDiagInvMatrix_apply (x : Γ.Eigenvalues R) (hL : 1 ≤ L) (T' T : Γ.FinalNode) :
    Γ.newtonDiagInvMatrix x hL T' T =
      if T' = T then Ring.inverse (Γ.newtonEvalMatrix x hL T T) else 0 := by
  rw [newtonDiagInvMatrix_def, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- When sibling differences are units, every diagonal entry $\mathcal{N}_{T, T}$ is a unit. -/
theorem isUnit_newtonEvalMatrix_diag (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc) ⦃p q : Γ.Node i.succ⦄,
      p ∈ Γ.children i u → q ∈ Γ.children i u → p < q → IsUnit (x i q - x i p))
    (T : Γ.FinalNode) :
    IsUnit (Γ.newtonEvalMatrix x hL T T) := by
  rw [Γ.newtonEvalMatrix_diag x hL T]
  refine Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun j _ ↦ ?_
  refine Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun w hw ↦ ?_
  rw [mem_earlierAdmissible_iff] at hw
  exact hx j (Γ.ancestor T j.castSucc) (Γ.admissibleChildren_subset_children _ _ _ hw.1)
    (Γ.ancestor_succ_mem_children T j) hw.2

theorem newtonDiagMatrix_mul_newtonDiagInvMatrix {x : Γ.Eigenvalues R} {hL : 1 ≤ L}
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T)) :
    Γ.newtonDiagMatrix x hL * Γ.newtonDiagInvMatrix x hL = 1 := by
  rw [newtonDiagMatrix_def, newtonDiagInvMatrix_def, Matrix.diagonal_mul_diagonal]
  ext T' T
  by_cases h : T' = T
  · subst h
    simp only [Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte,
      Ring.mul_inverse_cancel _ (hDiag T')]
  · simp only [Matrix.diagonal_apply, Matrix.one_apply, h, ↓reduceIte]

theorem newtonDiagInvMatrix_mul_newtonDiagMatrix {x : Γ.Eigenvalues R} {hL : 1 ≤ L}
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T)) :
    Γ.newtonDiagInvMatrix x hL * Γ.newtonDiagMatrix x hL = 1 := by
  rw [newtonDiagMatrix_def, newtonDiagInvMatrix_def, Matrix.diagonal_mul_diagonal]
  ext T' T
  by_cases h : T' = T
  · subst h
    simp only [Matrix.diagonal_apply, Matrix.one_apply, ↓reduceIte,
      Ring.inverse_mul_cancel _ (hDiag T')]
  · simp only [Matrix.diagonal_apply, Matrix.one_apply, h, ↓reduceIte]

/-- Under invertible diagonal entries, `newtonDiagMatrix⁻¹ = newtonDiagInvMatrix`. -/
theorem inv_newtonDiagMatrix {x : Γ.Eigenvalues R} {hL : 1 ≤ L}
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T)) :
    (Γ.newtonDiagMatrix x hL)⁻¹ = Γ.newtonDiagInvMatrix x hL :=
  Matrix.inv_eq_right_inv (Γ.newtonDiagMatrix_mul_newtonDiagInvMatrix hDiag)

/-- Under invertible diagonal entries, $\mathcal{N}_{\mathrm{diag}}$ is a unit. -/
theorem isUnit_newtonDiagMatrix {x : Γ.Eigenvalues R} {hL : 1 ≤ L}
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T)) :
    IsUnit (Γ.newtonDiagMatrix x hL) := by
  rw [newtonDiagMatrix_def, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr hDiag

/-- When admissible sets are initial segments (`rem:nontri`),
$K_{\mathcal{N}} = \mathcal{N} \mathcal{N}_{\mathrm{diag}}^{-1} - 1$ is lower triangular. -/
theorem isLowerTriangular_newtonStrictLower (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v))
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T)) :
    let K_N := Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1
    K_N.IsLowerTriangular := by
  intro K_N T' T hlt
  have hlt' : T' < T := hlt
  dsimp only [K_N]
  rw [Matrix.sub_apply, Γ.inv_newtonDiagMatrix hDiag, newtonDiagInvMatrix_def,
    Matrix.mul_diagonal, Matrix.one_apply_ne hlt'.ne, sub_zero,
    Γ.newtonEvalMatrix_eq_zero_of_lt_of_initialSegment x hL hInit hlt', zero_mul]

/-- Every diagonal entry of $K_{\mathcal{N}} = \mathcal{N} \mathcal{N}_{\mathrm{diag}}^{-1} - 1$
vanishes. -/
theorem diag_newtonStrictLower (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T)) (T : Γ.FinalNode) :
    (Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1) T T = 0 := by
  rw [Matrix.sub_apply, Γ.inv_newtonDiagMatrix hDiag, newtonDiagInvMatrix_def,
    Matrix.mul_diagonal, Matrix.one_apply_eq, Ring.mul_inverse_cancel _ (hDiag T), sub_self]

/-- Multiplicative splitting $\mathcal{N} = (1 + K_{\mathcal{N}}) \mathcal{N}_{\mathrm{diag}}$. -/
theorem newtonEvalMatrix_eq_one_add_mul_newtonDiagMatrix (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T)) :
    let K_N := Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1
    Γ.newtonEvalMatrix x hL = (1 + K_N) * Γ.newtonDiagMatrix x hL := by
  intro K_N
  dsimp only [K_N]
  rw [add_sub_cancel, Matrix.mul_assoc, Γ.inv_newtonDiagMatrix hDiag,
    Γ.newtonDiagInvMatrix_mul_newtonDiagMatrix hDiag, Matrix.mul_one]

/-- In the initial-segment triangular case, $K_{\mathcal{N}}^{D_L} = 0$. -/
theorem pow_card_newtonStrictLower (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v))
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T)) :
    let K_N := Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1
    K_N ^ Γ.layerCard (Fin.last L) = 0 := by
  intro K_N
  have htriT : K_Nᵀ.IsUpperTriangular := fun i j hij ↦
    Γ.isLowerTriangular_newtonStrictLower x hL hInit hDiag hij
  have hdiagT : ∀ T, K_Nᵀ T T = 0 := fun T ↦ Γ.diag_newtonStrictLower x hL hDiag T
  have hpowT : K_Nᵀ ^ Fintype.card Γ.FinalNode = 0 :=
    Matrix.pow_card_eq_zero_of_isUpperTriangular_of_diag_eq_zero htriT hdiagT
  rw [← Matrix.transpose_pow] at hpowT
  have hpow : K_N ^ Fintype.card Γ.FinalNode = 0 := by
    simpa only [Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hpowT
  simpa only [Fintype.card_fin] using hpow

/-- In the initial-segment triangular case, $K_{\mathcal{N}}$ is nilpotent. -/
theorem isNilpotent_newtonStrictLower (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v))
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T)) :
    IsNilpotent (Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1) :=
  ⟨Γ.layerCard (Fin.last L), Γ.pow_card_newtonStrictLower x hL hInit hDiag⟩

/-- **Triangular Newton inverse** (`eq:inverse-monomial-evaluation`):
$\mathcal{N}^{-1} = \mathcal{N}_{\mathrm{diag}}^{-1} \sum_{r=0}^{D_L - 1} (-K_{\mathcal{N}})^r$. -/
theorem inv_newtonEvalMatrix_eq_inv_diag_mul_geom_sum (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v))
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T)) :
    let K_N := Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1
    (Γ.newtonEvalMatrix x hL)⁻¹ = (Γ.newtonDiagMatrix x hL)⁻¹ *
      ∑ r ∈ Finset.range (Γ.layerCard (Fin.last L)), (-K_N) ^ r := by
  intro K_N
  have hgeom := inv_one_add_of_pow_eq_zero (Γ.pow_card_newtonStrictLower x hL hInit hDiag)
  have h1K : (1 + K_N)⁻¹ = ∑ r ∈ Finset.range (Γ.layerCard (Fin.last L)), (-K_N) ^ r :=
    Matrix.inv_eq_left_inv hgeom.1
  calc (Γ.newtonEvalMatrix x hL)⁻¹
      = ((1 + K_N) * Γ.newtonDiagMatrix x hL)⁻¹ := by
          rw [Γ.newtonEvalMatrix_eq_one_add_mul_newtonDiagMatrix x hL hDiag]
    _ = (Γ.newtonDiagMatrix x hL)⁻¹ * (1 + K_N)⁻¹ := Matrix.mul_inv_rev _ _
    _ = (Γ.newtonDiagMatrix x hL)⁻¹ *
          ∑ r ∈ Finset.range (Γ.layerCard (Fin.last L)), (-K_N) ^ r := by rw [h1K]

/-- **Triangular monomial inverse** (`eq:inverse-monomial-evaluation`):
$\mathcal{M}^{-1} = U \mathcal{N}_{\mathrm{diag}}^{-1}
\sum_{r=0}^{D_L - 1} (-K_{\mathcal{N}})^r$. -/
theorem inv_monomialEvalMatrix_eq_newtonChangeMatrix_mul_inv_diag_mul_geom_sum
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v))
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T)) :
    let K_N := Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1
    (Γ.monomialEvalMatrix x hL)⁻¹ =
      Γ.newtonChangeMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ *
        ∑ r ∈ Finset.range (Γ.layerCard (Fin.last L)), (-K_N) ^ r := by
  intro K_N
  have hNDet : IsUnit (Γ.newtonEvalMatrix x hL).det := by
    rw [Γ.det_newtonEvalMatrix x hL]
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun T _ ↦ hDiag T
  have hMDet : IsUnit (Γ.monomialEvalMatrix x hL).det := by
    rwa [Γ.det_monomialEvalMatrix_eq_det_newtonEvalMatrix x hL]
  rw [Γ.inv_monomialEvalMatrix_eq_newtonChangeMatrix_mul_inv x hL hMDet,
    Γ.inv_newtonEvalMatrix_eq_inv_diag_mul_geom_sum x hL hInit hDiag, Matrix.mul_assoc]

/-- Specialization of the triangular Newton inverse to unit sibling differences. -/
theorem inv_newtonEvalMatrix_eq_inv_diag_mul_geom_sum_of_unitDiff (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v))
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc) ⦃p q : Γ.Node i.succ⦄,
      p ∈ Γ.children i u → q ∈ Γ.children i u → p < q → IsUnit (x i q - x i p)) :
    let K_N := Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1
    (Γ.newtonEvalMatrix x hL)⁻¹ = (Γ.newtonDiagMatrix x hL)⁻¹ *
      ∑ r ∈ Finset.range (Γ.layerCard (Fin.last L)), (-K_N) ^ r :=
  Γ.inv_newtonEvalMatrix_eq_inv_diag_mul_geom_sum x hL hInit
    (Γ.isUnit_newtonEvalMatrix_diag x hL hx)

/-- Specialization of the triangular monomial inverse to unit sibling differences. -/
theorem inv_monomialEvalMatrix_eq_newtonChangeMatrix_mul_inv_diag_mul_geom_sum_of_unitDiff
    (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v))
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc) ⦃p q : Γ.Node i.succ⦄,
      p ∈ Γ.children i u → q ∈ Γ.children i u → p < q → IsUnit (x i q - x i p)) :
    let K_N := Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1
    (Γ.monomialEvalMatrix x hL)⁻¹ =
      Γ.newtonChangeMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ *
        ∑ r ∈ Finset.range (Γ.layerCard (Fin.last L)), (-K_N) ^ r :=
  Γ.inv_monomialEvalMatrix_eq_newtonChangeMatrix_mul_inv_diag_mul_geom_sum x hL hInit
    (Γ.isUnit_newtonEvalMatrix_diag x hL hx)

private theorem strictAnti_snoc {ι : Type*} [Preorder ι] {r : ℕ} {c : Fin (r + 1) → ι}
    (hc : StrictAnti c) {b : ι} (hb : b < c (Fin.last r)) :
    StrictAnti (Fin.snoc (α := fun _ ↦ ι) c b) := by
  intro i j hij
  have hcast : ∀ {a : Fin (r + 2)} (ha : a ≠ Fin.last (r + 1)),
      Fin.snoc (α := fun _ ↦ ι) c b a =
        c ⟨a.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (Fin.val_ne_of_ne ha)⟩ :=
    fun {a} ha ↦ by
      have hlt : a.1 < r + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) (Fin.val_ne_of_ne ha)
      exact Fin.snoc_castSucc (α := fun _ ↦ ι) b c ⟨a.1, hlt⟩
  have hi_ne : i ≠ Fin.last (r + 1) := ne_of_lt (hij.trans_le (Fin.le_last j))
  rw [hcast hi_ne]
  by_cases hj : j = Fin.last (r + 1)
  · subst hj; rw [Fin.snoc_last]; exact hb.trans_le (hc.antitone (Fin.le_last _))
  · rw [hcast hj]; exact hc hij

/-- Entrywise expansion of powers of any strictly lower-triangular matrix over strictly decreasing
chains (`c_0 > c_1 > ... > c_r`). -/
theorem pow_apply_eq_sum_strictAnti_of_isLowerTriangular {ι S : Type*} [Fintype ι] [LinearOrder ι]
    [CommSemiring S] {M : Matrix ι ι S} (hlow : M.IsLowerTriangular) (hdiag : ∀ i, M i i = 0) :
    ∀ (r : ℕ) (a b : ι), (M ^ r) a b =
      ∑ c : {c : Fin (r + 1) → ι // StrictAnti c ∧ c 0 = a ∧ c (Fin.last r) = b},
        ∏ k : Fin r, M (c.1 k.castSucc) (c.1 k.succ)
  | 0, a, b => by
    rw [pow_zero]
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq]
      let c₀ : {c : Fin 1 → ι // StrictAnti c ∧ c 0 = a ∧ c (Fin.last 0) = a} :=
        ⟨fun _ ↦ a, ⟨fun i j h ↦ absurd h (by simp [Subsingleton.elim i j]), rfl, rfl⟩⟩
      rw [Finset.sum_eq_single c₀ (fun c _ hc ↦ False.elim (hc (Subtype.ext (funext fun i ↦ by
        rw [Subsingleton.elim i 0, c.2.2.1])))) (fun h ↦ absurd (Finset.mem_univ _) h)]
      exact (Finset.prod_empty).symm
    · rw [Matrix.one_apply_ne hab]
      refine Eq.symm (Finset.sum_eq_zero fun c _ ↦ ?_)
      exact False.elim (hab (c.2.2.1.symm.trans c.2.2.2))
  | r + 1, a, b => by
    classical
    rw [pow_succ, Matrix.mul_apply]
    have hvanish : ∀ s : ι, s ≤ b → M s b = 0 := fun s hs ↦ by
      rcases lt_or_eq_of_le hs with hlt | rfl
      · exact hlow hlt
      · exact hdiag s
    have hsplit : (∑ s : ι, (M ^ r) a s * M s b) =
        ∑ s : {s : ι // b < s}, (M ^ r) a s.1 * M s.1 b := by
      rw [← Finset.sum_subtype (Finset.univ.filter (b < ·)) (fun _ ↦ by simp)
        (fun s ↦ (M ^ r) a s * M s b)]
      refine (Finset.sum_subset (Finset.subset_univ _) fun s _ hs ↦ ?_).symm
      rw [hvanish s (not_lt.mp (by simpa using hs)), mul_zero]
    rw [hsplit]
    simp_rw [pow_apply_eq_sum_strictAnti_of_isLowerTriangular hlow hdiag r a _, Finset.sum_mul,
      ← Fintype.sum_sigma']
    let e : (Σ s : {s : ι // b < s},
        {c : Fin (r + 1) → ι // StrictAnti c ∧ c 0 = a ∧ c (Fin.last r) = s.1}) ≃
        {c : Fin (r + 2) → ι // StrictAnti c ∧ c 0 = a ∧ c (Fin.last (r + 1)) = b} :=
      { toFun := fun ⟨⟨s, hs⟩, ⟨c, hc, hc0, hclast⟩⟩ ↦
          ⟨Fin.snoc (α := fun _ ↦ ι) c b,
            strictAnti_snoc hc (hclast.symm ▸ hs),
            by rw [← Fin.castSucc_zero, Fin.snoc_castSucc (α := fun _ ↦ ι), hc0],
            Fin.snoc_last (α := fun _ ↦ ι) b c⟩
        invFun := fun ⟨c, hc, hc0, hclast⟩ ↦
          ⟨⟨c (Fin.last r).castSucc, hclast ▸ hc (Fin.last r).castSucc_lt_succ⟩,
            ⟨fun k ↦ c k.castSucc, fun i j hij ↦ hc (Fin.castSucc_lt_castSucc_iff.mpr hij),
              hc0, rfl⟩⟩
        left_inv := fun ⟨⟨s, hs⟩, ⟨c, hc, hc0, hclast⟩⟩ ↦ by
          have hs_eq : Fin.snoc (α := fun _ ↦ ι) c b (Fin.last r).castSucc = s := by
            rw [Fin.snoc_castSucc (α := fun _ ↦ ι) b c (Fin.last r), hclast]
          refine Sigma.ext (Subtype.ext hs_eq) ?_
          refine (Subtype.heq_iff_coe_eq fun x ↦ by dsimp only; rw [hs_eq]).mpr ?_
          ext k
          exact Fin.snoc_castSucc (α := fun _ ↦ ι) b c k
        right_inv := fun ⟨c, hc, hc0, hclast⟩ ↦ Subtype.ext (funext fun i ↦ by
          dsimp only
          refine Fin.lastCases ?_ (fun k ↦ ?_) i
          · rw [Fin.snoc_last, hclast]
          · rw [Fin.snoc_castSucc]) }
    refine Fintype.sum_equiv e _ _ fun ⟨⟨s, hs⟩, ⟨c, hc, hc0, hclast⟩⟩ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [Fin.snoc_castSucc, show k.castSucc.succ = k.succ.castSucc from rfl, Fin.snoc_castSucc]
    · rw [Fin.snoc_castSucc, show (Fin.last r).succ = Fin.last (r + 1) from rfl, Fin.snoc_last,
        hclast]

/-- Entrywise monotone-chain expansion of $(K_{\mathcal{N}}^r)_{T', T}$ over strictly decreasing
chains $T' = c_0 > c_1 > \dots > c_r = T$ (`sec:inverse-evaluation`). -/
theorem pow_newtonStrictLower_apply_eq_sum_strictAnti (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v))
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T))
    (r : ℕ) (T' T : Γ.FinalNode) :
    let K_N := Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1
    (K_N ^ r) T' T =
      ∑ c : {c : Fin (r + 1) → Γ.FinalNode // StrictAnti c ∧ c 0 = T' ∧ c (Fin.last r) = T},
        ∏ k : Fin r, K_N (c.1 k.castSucc) (c.1 k.succ) :=
  pow_apply_eq_sum_strictAnti_of_isLowerTriangular
    (Γ.isLowerTriangular_newtonStrictLower x hL hInit hDiag)
    (Γ.diag_newtonStrictLower x hL hDiag) r T' T

/-- Entrywise alternating chain sum for $(\mathcal{N}^{-1})_{T', T}$ in the triangular case
(`eq:inverse-monomial-evaluation`). -/
theorem inv_newtonEvalMatrix_apply_eq_sum_strictAnti (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v))
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T))
    (T' T : Γ.FinalNode) :
    let K_N := Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1
    (Γ.newtonEvalMatrix x hL)⁻¹ T' T =
      Ring.inverse (Γ.newtonEvalMatrix x hL T' T') *
        ∑ r ∈ Finset.range (Γ.layerCard (Fin.last L)), (-1 : R) ^ r *
          ∑ c : {c : Fin (r + 1) → Γ.FinalNode // StrictAnti c ∧ c 0 = T' ∧ c (Fin.last r) = T},
            ∏ k : Fin r, K_N (c.1 k.castSucc) (c.1 k.succ) := by
  intro K_N
  have hinv : (Γ.newtonDiagMatrix x hL)⁻¹ =
      Matrix.diagonal (fun T ↦ Ring.inverse (Γ.newtonEvalMatrix x hL T T)) :=
    Γ.inv_newtonDiagMatrix hDiag
  rw [Γ.inv_newtonEvalMatrix_eq_inv_diag_mul_geom_sum x hL hInit hDiag]
  nth_rw 1 [hinv]
  rw [Matrix.diagonal_mul, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [neg_eq_neg_one_mul, (Commute.neg_one_left K_N).mul_pow,
    ← neg_one_smul R (1 : Matrix Γ.FinalNode Γ.FinalNode R), smul_pow, smul_mul_assoc, one_pow,
    one_mul, Matrix.smul_apply, smul_eq_mul,
    Γ.pow_newtonStrictLower_apply_eq_sum_strictAnti x hL hInit hDiag r T' T]

/-- Entrywise alternating chain sum for $(\mathcal{M}^{-1})_{S, T}$ in the triangular case
(`eq:inverse-monomial-evaluation`). -/
theorem inv_monomialEvalMatrix_apply_eq_sum_strictAnti (x : Γ.Eigenvalues R) (hL : 1 ≤ L)
    (hInit : ∀ (j : Fin L) (v : Γ.Node j.castSucc) (d : Fin (L - j.succ.1) → ℕ+),
      IsInitialSegment (Γ.admissibleChildren j v d) (Γ.children j v))
    (hDiag : ∀ T : Γ.FinalNode, IsUnit (Γ.newtonEvalMatrix x hL T T))
    (S T : Γ.FinalNode) :
    let K_N := Γ.newtonEvalMatrix x hL * (Γ.newtonDiagMatrix x hL)⁻¹ - 1
    (Γ.monomialEvalMatrix x hL)⁻¹ S T =
      ∑ T' : Γ.FinalNode, Γ.newtonChangeMatrix x hL S T' * Ring.inverse (Γ.newtonEvalMatrix x hL
        T' T') * ∑ r ∈ Finset.range (Γ.layerCard (Fin.last L)), (-1 : R) ^ r *
          ∑ c : {c : Fin (r + 1) → Γ.FinalNode // StrictAnti c ∧ c 0 = T' ∧ c (Fin.last r) = T},
            ∏ k : Fin r, K_N (c.1 k.castSucc) (c.1 k.succ) := by
  have hNDet : IsUnit (Γ.newtonEvalMatrix x hL).det := by
    rw [Γ.det_newtonEvalMatrix x hL]
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun T' _ ↦ hDiag T'
  have hMDet : IsUnit (Γ.monomialEvalMatrix x hL).det := by
    rwa [Γ.det_monomialEvalMatrix_eq_det_newtonEvalMatrix x hL]
  rw [Γ.inv_monomialEvalMatrix_eq_newtonChangeMatrix_mul_inv x hL hMDet, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun T' _ ↦ ?_
  rw [Γ.inv_newtonEvalMatrix_apply_eq_sum_strictAnti x hL hInit hDiag T' T, mul_assoc]

end TriangularInversion

/-! ### 4. General recursive inversion over a field (`L2312–2393`) -/

section GeneralRecursiveInversion

variable {F : Type*} [Field F]

section

variable {L : ℕ} (Γ : DegeneracyGraph L)

/-- Block-diagonal divided-difference matrix $Q = \mathrm{diag}_{q \in V_{L-1}} Q_q$ on $V_L$
(`eq:Einverse-general`). -/
noncomputable def blockDividedDiffMatrix (hL : 1 ≤ L) (x : Γ.Eigenvalues F) :
    Matrix Γ.FinalNode Γ.FinalNode F :=
  Matrix.reindex (Γ.finalNodeEquivSigmaSibling hL).symm (Γ.finalNodeEquivSigmaSibling hL).symm
    (Matrix.blockDiagonal' fun q ↦ Γ.siblingDividedDiffMatrix hL x q)

theorem blockDividedDiffMatrix_def (hL : 1 ≤ L) (x : Γ.Eigenvalues F) :
    Γ.blockDividedDiffMatrix hL x =
      Matrix.reindex (Γ.finalNodeEquivSigmaSibling hL).symm (Γ.finalNodeEquivSigmaSibling hL).symm
        (Matrix.blockDiagonal' fun q ↦ Γ.siblingDividedDiffMatrix hL x q) := by
  rfl

@[simp]
theorem blockDividedDiffMatrix_apply (hL : 1 ≤ L) (x : Γ.Eigenvalues F) (T₁ T₂ : Γ.FinalNode) :
    Γ.blockDividedDiffMatrix hL x T₁ T₂ =
      Matrix.blockDiagonal' (fun q ↦ Γ.siblingDividedDiffMatrix hL x q)
        (Γ.finalNodeEquivSigmaSibling hL T₁) (Γ.finalNodeEquivSigmaSibling hL T₂) := by
  rfl

/-- Left-inverse identity $Q W = I$ (`eq:Einverse-general`). -/
theorem blockDividedDiffMatrix_mul_blockSiblingNewtonMatrix (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    Γ.blockDividedDiffMatrix hL x * Γ.blockSiblingNewtonMatrix hL x = 1 := by
  rw [blockDividedDiffMatrix_def, blockSiblingNewtonMatrix_def]
  change Matrix.reindexRingEquiv F (Γ.finalNodeEquivSigmaSibling hL).symm _ *
    Matrix.reindexRingEquiv F (Γ.finalNodeEquivSigmaSibling hL).symm _ = 1
  rw [← map_mul, ← Matrix.blockDiagonal'_mul]
  have hdiag : (Matrix.blockDiagonal' fun q ↦
      Γ.siblingDividedDiffMatrix hL x q * Γ.siblingNewtonMatrix hL x q) = 1 := by
    rw [← Matrix.blockDiagonal'_one]
    simp_rw [siblingDividedDiffMatrix_def, siblingNewtonMatrix_def]
    exact congrArg Matrix.blockDiagonal' (funext fun q ↦
      dividedDiffMatrix_mul_newtonVandermondeMatrix
        (Γ.injective_siblingEigenvalues hL x q (hx (lastLayerIdx hL) q)))
  rw [hdiag, map_one]

/-- Right-inverse identity $W Q = I$ (`eq:Einverse-general`). -/
theorem blockSiblingNewtonMatrix_mul_blockDividedDiffMatrix (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    Γ.blockSiblingNewtonMatrix hL x * Γ.blockDividedDiffMatrix hL x = 1 := by
  rw [blockSiblingNewtonMatrix_def, blockDividedDiffMatrix_def]
  change Matrix.reindexRingEquiv F (Γ.finalNodeEquivSigmaSibling hL).symm _ *
    Matrix.reindexRingEquiv F (Γ.finalNodeEquivSigmaSibling hL).symm _ = 1
  rw [← map_mul, ← Matrix.blockDiagonal'_mul]
  have hdiag : (Matrix.blockDiagonal' fun q ↦
      Γ.siblingNewtonMatrix hL x q * Γ.siblingDividedDiffMatrix hL x q) = 1 := by
    rw [← Matrix.blockDiagonal'_one]
    simp_rw [siblingNewtonMatrix_def, siblingDividedDiffMatrix_def]
    exact congrArg Matrix.blockDiagonal' (funext fun q ↦
      newtonVandermondeMatrix_mul_dividedDiffMatrix
        (Γ.injective_siblingEigenvalues hL x q (hx (lastLayerIdx hL) q)))
  rw [hdiag, map_one]

/-- Matrix inverse identity $W^{-1} = Q$ (`eq:Einverse-general`). -/
theorem inv_blockSiblingNewtonMatrix (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    (Γ.blockSiblingNewtonMatrix hL x)⁻¹ = Γ.blockDividedDiffMatrix hL x :=
  Matrix.inv_eq_left_inv (Γ.blockDividedDiffMatrix_mul_blockSiblingNewtonMatrix hL x hx)

/-- **Block inverse factorization** (`eq:Einverse-general`):
$\mathcal{N}^{-1} = (\mathcal{N}')^{-1} Q$. -/
theorem inv_newtonEvalMatrix_eq_inv_blockReduced_mul (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    (Γ.newtonEvalMatrix x hL)⁻¹ =
      (Γ.newtonBlockReducedMatrix hL x (Γ.isUnit_sub_siblingEigenvalues_of_injOn hL x hx))⁻¹ *
        Γ.blockDividedDiffMatrix hL x := by
  rw [Γ.newtonEvalMatrix_eq_blockSiblingNewtonMatrix_mul hL x
      (Γ.isUnit_sub_siblingEigenvalues_of_injOn hL x hx),
    Matrix.mul_inv_rev, Γ.inv_blockSiblingNewtonMatrix hL x hx]

/-! ##### One-layer ($L = 1$) closed form (`L2321–2325`) -/

private theorem earlierAdmissible_one_layer (Γ : DegeneracyGraph 1) (d : Γ.FinalNode) :
    Γ.earlierAdmissible le_rfl d 0 = Finset.Iio d := by
  ext w
  have hancD : Γ.ancestor d (0 : Fin 1).succ = d := Γ.ancestor_last d
  rw [DegeneracyGraph.mem_earlierAdmissible_iff, DegeneracyGraph.mem_admissibleChildren_iff,
    DegeneracyGraph.mem_children_iff, hancD, Finset.mem_Iio]
  have hsurv : w ∈ Γ.survivingSet (0 : Fin 1).succ ((Γ.rankDataOfNode le_rfl d).tailFrom 0) := by
    change w ∈ Γ.survivingSet (Fin.last 1) _; rw [Γ.survivingSet_last]; exact Finset.mem_univ w
  exact ⟨fun h ↦ h.2, fun hw ↦ ⟨⟨Subsingleton.elim (α := Γ.Node 0) _ _, hsurv⟩, hw⟩⟩

private theorem val_orderEmbOfFin_children_one_layer (Γ : DegeneracyGraph 1)
    (q : Γ.Node (lastLayerIdx le_rfl).castSucc) (k : Fin (Γ.siblingCard le_rfl q)) :
    ((Γ.children (lastLayerIdx le_rfl) q).orderEmbOfFin rfl k).1 = k.1 := by
  have h0 : lastLayerIdx le_rfl = 0 := Fin.ext (val_lastLayerIdx le_rfl)
  have hch : Γ.children (lastLayerIdx le_rfl) q = Finset.univ := by
    ext v
    rw [mem_children_iff]
    have hcard : Γ.layerCard (lastLayerIdx le_rfl).castSucc = 1 :=
      (congrArg Γ.layerCard (congrArg Fin.castSucc h0)).trans Γ.layerCard_zero
    have hv1 : (Γ.parent (lastLayerIdx le_rfl) v).1 < 1 :=
      lt_of_lt_of_eq (Γ.parent (lastLayerIdx le_rfl) v).isLt hcard
    have hq1 : q.1 < 1 := lt_of_lt_of_eq q.isLt hcard
    simp only [Finset.mem_univ, iff_true]; apply Fin.ext; omega
  let s := Γ.children (lastLayerIdx le_rfl) q
  let v := s.orderEmbOfFin rfl k
  have hv_filter : s.filter (· < v) = Finset.Iio v := by
    ext w
    simp [s, hch]
  have hord := ordRank_orderEmbOfFin s k
  rw [ordRank_def, hv_filter, Fin.card_Iio] at hord
  exact hord

/-- For any one-layer degeneracy graph, $\mathcal{N} = W_0$ coincides with
`newtonVandermondeMatrix (x 0)`. -/
theorem newtonEvalMatrix_one_layer_eq_newtonVandermondeMatrix {R : Type*} [CommRing R]
    (Γ : DegeneracyGraph 1) (x : Γ.Eigenvalues R) :
    Γ.newtonEvalMatrix x le_rfl = newtonVandermondeMatrix (x 0) := by
  refine Matrix.ext fun (k : Γ.Node (0 : Fin 1).succ) (d : Γ.Node (0 : Fin 1).succ) ↦ ?_
  have hanc : Γ.ancestor k (0 : Fin 1).succ = k := Γ.ancestor_last k
  have headm : Γ.earlierAdmissible le_rfl d 0 = Finset.Iio d := earlierAdmissible_one_layer Γ d
  rw [newtonEvalMatrix_apply, evalAtNode_graphNewtonPoly, Fin.prod_univ_one, headm, hanc,
    newtonVandermondeMatrix_apply, eval_newtonBasisPoly]

/-- For $L = 1$, $W$ coincides with $\mathcal{N}$. -/
theorem blockSiblingNewtonMatrix_one_layer_eq_newtonEvalMatrix {R : Type*} [CommRing R]
    (Γ : DegeneracyGraph 1) (x : Γ.Eigenvalues R) :
    Γ.blockSiblingNewtonMatrix le_rfl x = Γ.newtonEvalMatrix x le_rfl := by
  refine Matrix.ext fun (T₁ : Γ.Node (0 : Fin 1).succ) (T₂ : Γ.Node (0 : Fin 1).succ) ↦ ?_
  rw [blockSiblingNewtonMatrix_apply]
  rcases h1 : Γ.finalNodeEquivSigmaSibling le_rfl T₁ with ⟨q₁, k₁⟩
  rcases h2 : Γ.finalNodeEquivSigmaSibling le_rfl T₂ with ⟨q₂, k₂⟩
  have h0 : lastLayerIdx le_rfl = 0 := Fin.ext (val_lastLayerIdx le_rfl)
  have hcard0 : Γ.layerCard (lastLayerIdx le_rfl).castSucc = 1 :=
    (congrArg Γ.layerCard (congrArg Fin.castSucc h0)).trans Γ.layerCard_zero
  have hq : q₁ = q₂ := Fin.ext (by have := q₁.isLt; have := q₂.isLt; omega)
  subst hq
  rw [Matrix.blockDiagonal'_apply_eq, siblingNewtonMatrix_apply, eval_newtonBasisPoly,
    newtonEvalMatrix_one_layer_eq_newtonVandermondeMatrix, newtonVandermondeMatrix_apply,
    eval_newtonBasisPoly]
  have hanc_eq : ∀ {i₁ i₂ : Fin 2} (h : i₁ = i₂) (T : Γ.FinalNode),
      (Γ.ancestor T i₁).1 = (Γ.ancestor T i₂).1 := fun h _ ↦ h ▸ rfl
  have hval : ∀ {q : Γ.Node (lastLayerIdx le_rfl).castSucc} {T : Γ.FinalNode}
      {k : Fin (Γ.siblingCard le_rfl q)},
      Γ.finalNodeEquivSigmaSibling le_rfl T = ⟨q, k⟩ → k.1 = T.1 := fun {q T k} hT ↦ by
    have hsym : Γ.siblingNodes le_rfl q k = T := by
      rw [← finalNodeEquivSigmaSibling_symm_apply, ← hT, Equiv.symm_apply_apply]
    have hanc := congrArg (fun S ↦ (Γ.ancestor S (lastLayerIdx le_rfl).succ).1) hsym
    rw [ancestor_siblingNodes_succ] at hanc
    rw [← val_orderEmbOfFin_children_one_layer Γ q k, hanc, hanc_eq (lastLayerIdx_succ le_rfl) T,
      Γ.ancestor_last]
  have hk₁ : k₁.1 = T₁.1 := hval h1
  have hk₂ : k₂.1 = T₂.1 := hval h2
  have hcard1 : Γ.layerCard (lastLayerIdx le_rfl).succ = Γ.layerCard (0 : Fin 1).succ :=
    congrArg (fun j : Fin 1 ↦ Γ.layerCard j.succ) h0
  have hx_eq : ∀ (j : Fin 1), j = 0 → ∀ (v : Γ.Node j.succ) (w : Γ.Node (0 : Fin 1).succ),
      v.1 = w.1 → x j v = x 0 w := fun j hj v w hvw ↦ by
    subst hj; exact congrArg (x 0) (Fin.ext hvw)
  have heig : ∀ k : Fin (Γ.siblingCard le_rfl q₁),
      Γ.siblingEigenvalues le_rfl x q₁ k = x 0 ⟨k.1, by
        have hv := ((Γ.children (lastLayerIdx le_rfl) q₁).orderEmbOfFin rfl k).isLt
        rw [val_orderEmbOfFin_children_one_layer, hcard1] at hv; exact hv⟩ := fun k ↦ by
    rw [siblingEigenvalues_apply]
    exact hx_eq (lastLayerIdx le_rfl) h0 _ _ (val_orderEmbOfFin_children_one_layer Γ q₁ k)
  refine Finset.prod_bij (fun m hm ↦ ⟨m.1, by
      have hmlt := Fin.lt_def.mp (Finset.mem_Iio.mp hm)
      exact hmlt.trans_le (Nat.le_of_eq hk₂) |>.trans T₂.isLt⟩)
    (fun m hm ↦ Finset.mem_Iio.mpr (Fin.lt_def.mpr (by
      have hmlt := Fin.lt_def.mp (Finset.mem_Iio.mp hm)
      dsimp only
      omega)))
    (fun m₁ _ m₂ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
    (fun w hw ↦ ⟨⟨w.1, by
      have hwlt := Fin.lt_def.mp (Finset.mem_Iio.mp hw)
      have hk₂_lt := k₂.isLt
      omega⟩,
      Finset.mem_Iio.mpr (Fin.lt_def.mpr (by
        have hwlt := Fin.lt_def.mp (Finset.mem_Iio.mp hw)
        dsimp only
        omega)), rfl⟩)
    (fun m _ ↦ by
      rw [heig k₁, heig m]
      congr 1
      exact congrArg (x 0) (Fin.ext hk₁))

/-- **One-layer closed form** (`eq:divdiff`):
$(\mathcal{N}^{-1})_{k, j} = \prod_{m \le k,\, m \ne j} (x^{(1)}_j - x^{(1)}_m)^{-1}$ for
$j \le k$ and $0$ otherwise. -/
theorem inv_newtonEvalMatrix_one_layer_apply (Γ : DegeneracyGraph 1) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin 1) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u))
    (k j : Γ.FinalNode) :
    (Γ.newtonEvalMatrix x le_rfl)⁻¹ k j =
      if j ≤ k then (∏ m ∈ (Finset.Iic k).erase j, (x 0 j - x 0 m))⁻¹ else 0 := by
  have hinj : Function.Injective (x 0) := fun u v h ↦
    hx 0 Γ.root (Γ.mem_children_iff.mpr (Γ.eq_root _)) (Γ.mem_children_iff.mpr (Γ.eq_root _)) h
  rw [newtonEvalMatrix_one_layer_eq_newtonVandermondeMatrix, inv_newtonVandermondeMatrix hinj,
    dividedDiffMatrix_apply]
  rfl

/-! ##### Step 1: Divided differences among siblings (`sec:inverse-evaluation`) -/

/-- Step 1 closed-form divided difference vector $g = Q e_T$ (`sec:inverse-evaluation`). -/
noncomputable def step1DivDiff (hL : 1 ≤ L) (x : Γ.Eigenvalues F) (T : Γ.FinalNode)
    (q : Γ.Node (lastLayerIdx hL).castSucc) (d : Fin (Γ.siblingCard hL q)) : F :=
  let p := Γ.finalNodeEquivSigmaSibling hL T
  if hq : q = p.1 then
    let d₀ : Fin (Γ.siblingCard hL p.1) := Fin.cast (congrArg (Γ.siblingCard hL) hq) d
    if p.2 ≤ d₀ then
      (∏ m ∈ (Finset.Iic d₀).erase p.2,
        (Γ.siblingEigenvalues hL x p.1 p.2 - Γ.siblingEigenvalues hL x p.1 m))⁻¹
    else 0
  else 0

theorem step1DivDiff_def (hL : 1 ≤ L) (x : Γ.Eigenvalues F) (T : Γ.FinalNode)
    (q : Γ.Node (lastLayerIdx hL).castSucc) (d : Fin (Γ.siblingCard hL q)) :
    Γ.step1DivDiff hL x T q d =
      let p := Γ.finalNodeEquivSigmaSibling hL T
      if hq : q = p.1 then
        let d₀ : Fin (Γ.siblingCard hL p.1) := Fin.cast (congrArg (Γ.siblingCard hL) hq) d
        if p.2 ≤ d₀ then
          (∏ m ∈ (Finset.Iic d₀).erase p.2,
            (Γ.siblingEigenvalues hL x p.1 p.2 - Γ.siblingEigenvalues hL x p.1 m))⁻¹
        else 0
      else 0 := by
  rfl

/-- Closed formula for Step 1 on the parent $q_0$ of $T = \mathrm{child}_k(q_0)$
(`sec:inverse-evaluation`). -/
theorem step1DivDiff_siblingNodes_same (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (q₀ : Γ.Node (lastLayerIdx hL).castSucc) (k d : Fin (Γ.siblingCard hL q₀)) :
    Γ.step1DivDiff hL x (Γ.siblingNodes hL q₀ k) q₀ d =
      if k ≤ d then
        (∏ m ∈ (Finset.Iic d).erase k,
          (Γ.siblingEigenvalues hL x q₀ k - Γ.siblingEigenvalues hL x q₀ m))⁻¹
      else 0 := by
  have hp : Γ.finalNodeEquivSigmaSibling hL (Γ.siblingNodes hL q₀ k) = ⟨q₀, k⟩ := by
    rw [← finalNodeEquivSigmaSibling_symm_apply, Equiv.apply_symm_apply]
  rw [step1DivDiff_def, hp]
  simp

/-- Step 1 vanishes for all $q \ne v_{L-1}(T)$. -/
theorem step1DivDiff_siblingNodes_ne (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    {q₀ q : Γ.Node (lastLayerIdx hL).castSucc} (hq : q ≠ q₀)
    (k : Fin (Γ.siblingCard hL q₀)) (d : Fin (Γ.siblingCard hL q)) :
    Γ.step1DivDiff hL x (Γ.siblingNodes hL q₀ k) q d = 0 := by
  have hp : Γ.finalNodeEquivSigmaSibling hL (Γ.siblingNodes hL q₀ k) = ⟨q₀, k⟩ := by
    rw [← finalNodeEquivSigmaSibling_symm_apply, Equiv.apply_symm_apply]
  rw [step1DivDiff_def, hp, dite_eq_right hq]

/-- Step 1 equals $(Q e_T)_{(q, d)}$ (`eq:Einverse-general`). -/
theorem step1DivDiff_eq_blockDividedDiffMatrix_mulVec (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (T : Γ.FinalNode) (q : Γ.Node (lastLayerIdx hL).castSucc)
    (d : Fin (Γ.siblingCard hL q)) :
    Γ.step1DivDiff hL x T q d =
      (Γ.blockDividedDiffMatrix hL x *ᵥ Pi.single T 1) (Γ.siblingNodes hL q d) := by
  rw [Matrix.mulVec_single_one, Matrix.col_apply, blockDividedDiffMatrix_apply,
    show Γ.finalNodeEquivSigmaSibling hL (Γ.siblingNodes hL q d) = ⟨q, d⟩ by
      rw [← finalNodeEquivSigmaSibling_symm_apply, Equiv.apply_symm_apply],
    step1DivDiff_def]
  rcases hT : Γ.finalNodeEquivSigmaSibling hL T with ⟨q₀, k⟩
  dsimp only
  by_cases hq : q = q₀
  · subst hq
    rw [dite_eq_left rfl, Matrix.blockDiagonal'_apply_eq, siblingDividedDiffMatrix_apply,
      dividedDiffMatrix_apply]
    rfl
  · rw [dite_eq_right hq, Matrix.blockDiagonal'_apply_ne _ _ _ hq]

/-- Step 1 equals $\Delta_{q, d}(e_T)$. -/
theorem step1DivDiff_eq_siblingNewtonCoeff (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u))
    (T : Γ.FinalNode) (q : Γ.Node (lastLayerIdx hL).castSucc)
    (d : Fin (Γ.siblingCard hL q)) :
    Γ.step1DivDiff hL x T q d =
      Γ.siblingNewtonCoeff hL x q
        (isUnit_sub_of_injective (Γ.injective_siblingEigenvalues hL x q (hx (lastLayerIdx hL) q)))
        (Pi.single T 1) d := by
  rcases hT : Γ.finalNodeEquivSigmaSibling hL T with ⟨q₀, k⟩
  have hTeq : T = Γ.siblingNodes hL q₀ k := by
    rw [← finalNodeEquivSigmaSibling_symm_apply, ← hT, Equiv.symm_apply_apply]
  subst hTeq
  by_cases hq : q = q₀
  · subst hq
    rw [step1DivDiff_siblingNodes_same,
      Γ.siblingNewtonCoeff_single_siblingNodes hL x q (hx (lastLayerIdx hL) q) k d,
      siblingDividedDiffMatrix_apply, dividedDiffMatrix_apply]
  · rw [Γ.step1DivDiff_siblingNodes_ne hL x hq,
      Γ.siblingNewtonCoeff_single_of_ancestor_ne hL x q _
        (by rw [Γ.ancestor_siblingNodes_castSucc]; exact Ne.symm hq) d]

/-! ##### Step 2: Entries of $\mathcal{N}'$ (`sec:inverse-evaluation`) -/

/-- Row $(q, d)$ of $\mathcal{N}'$ holds the sibling Newton coefficient $\Delta_{q, d} N_{T'}$
(`eq:NPfactor`). -/
theorem newtonBlockReducedMatrix_siblingNodes_apply {R : Type*} [CommRing R] (hL : 1 ≤ L)
    (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx hL).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard hL q)⦄,
      k < m → IsUnit (Γ.siblingEigenvalues hL x q m - Γ.siblingEigenvalues hL x q k))
    (q : Γ.Node (lastLayerIdx hL).castSucc) (d : Fin (Γ.siblingCard hL q)) (T' : Γ.FinalNode) :
    Γ.newtonBlockReducedMatrix hL x hξ (Γ.siblingNodes hL q d) T' =
      Γ.siblingNewtonCoeff hL x q (hξ q) (fun S ↦ Γ.newtonEvalMatrix x hL S T') d := by
  rw [newtonBlockReducedMatrix_apply]
  have hA : Γ.finalNodeEquivSigmaSibling hL (Γ.siblingNodes hL q d) = ⟨q, d⟩ := by
    rw [← Γ.finalNodeEquivSigmaSibling_symm_apply hL q d, Equiv.apply_symm_apply]
  have hEq : Γ.siblingNewtonCoeff hL x (Γ.finalNodeEquivSigmaSibling hL
      (Γ.siblingNodes hL q d)).1 (hξ _) (fun S ↦ Γ.newtonEvalMatrix x hL S T')
      (Γ.finalNodeEquivSigmaSibling hL (Γ.siblingNodes hL q d)).2 =
      Γ.siblingNewtonCoeff hL x q (hξ q) (fun S ↦ Γ.newtonEvalMatrix x hL S T') d := by
    rw [hA]
  exact hEq

/-- Entries of $\mathcal{N}'$ strictly below the diagonal blocks ($d' < d$) vanish. -/
theorem newtonBlockReducedMatrix_finalNodeOfExcised_eq_zero_of_lt {R : Type*} [CommRing R]
    (hL2 : 2 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard
      (by omega) q)⦄, k < m → IsUnit (Γ.siblingEigenvalues (by omega) x q m -
        Γ.siblingEigenvalues (by omega) x q k))
    {d d' : ℕ+} (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (hd' : (d' : ℕ) ≤ Γ.maxPenultimateChildren (by omega)) (hdd' : (d' : ℕ) < (d : ℕ))
    (q : (Γ.excisedGraph hL2 d hd).FinalNode) (q' : (Γ.excisedGraph hL2 d' hd').FinalNode) :
    Γ.newtonBlockReducedMatrix (by omega) x hξ (Γ.finalNodeOfExcised hL2 d hd q)
      (Γ.finalNodeOfExcised hL2 d' hd' q') = 0 := by
  have hZ := Γ.newtonBlockReducedMatrix_reindex_eq_zero_of_lt hL2 x hξ
    (p₁ := ⟨⟨d, hd⟩, q⟩) (p₂ := ⟨⟨d', hd'⟩, q'⟩) hdd'
  simpa only [Matrix.reindex_apply, Matrix.submatrix_apply,
    finalNodeEquivExcisedSigma_symm_apply] using hZ

/-- Diagonal block $d = d'$ of $\mathcal{N}'$ coincides with $\mathcal{N}(\Gamma_{[d]})$
(`eq:detNblocks`). -/
theorem newtonBlockReducedMatrix_finalNodeOfExcised_eq_excised {R : Type*} [CommRing R]
    (hL2 : 2 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard
      (by omega) q)⦄, k < m → IsUnit (Γ.siblingEigenvalues (by omega) x q m -
        Γ.siblingEigenvalues (by omega) x q k))
    (d : ℕ+) (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (q q' : (Γ.excisedGraph hL2 d hd).FinalNode) :
    Γ.newtonBlockReducedMatrix (by omega) x hξ (Γ.finalNodeOfExcised hL2 d hd q)
        (Γ.finalNodeOfExcised hL2 d hd q') =
      (Γ.excisedGraph hL2 d hd).newtonEvalMatrix (Γ.excisedEigenvalues hL2 d hd x) (by omega)
        q q' := by
  have hEq := congrFun (congrFun
    (Γ.newtonBlockReducedMatrix_reindex_toSquareBlock hL2 x hξ ⟨d, hd⟩) q) q'
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
    Matrix.of_apply] at hEq
  have hsub : ∀ r, ((Γ.excisedBlockEquiv hL2 ⟨d, hd⟩).symm r).1 = ⟨⟨d, hd⟩, r⟩ :=
    fun r ↦ congrArg Subtype.val (Γ.excisedBlockEquiv_symm_apply hL2 ⟨d, hd⟩ r)
  rw [hsub q, hsub q', finalNodeEquivExcisedSigma_symm_apply,
    finalNodeEquivExcisedSigma_symm_apply] at hEq
  exact hEq

/-- Step 2 entry characterization: $\mathcal{N}'_{(q, d), T'} = \Delta_{q, d} N_{T'}$
(`sec:inverse-evaluation`, in particular for $T'$ labelled $(q', d')$ with $d < d'$). -/
theorem newtonBlockReducedMatrix_finalNodeOfExcised_eq_siblingNewtonCoeff {R : Type*} [CommRing R]
    (hL2 : 2 ≤ L) (x : Γ.Eigenvalues R)
    (hξ : ∀ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard
      (by omega) q)⦄, k < m → IsUnit (Γ.siblingEigenvalues (by omega) x q m -
        Γ.siblingEigenvalues (by omega) x q k))
    (d : ℕ+) (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
    (q : (Γ.excisedGraph hL2 d hd).FinalNode) (T' : Γ.FinalNode) :
    let q₀ : Γ.Node (lastLayerIdx (by omega)).castSucc :=
      Γ.castNode (show (⟨(Fin.last (L - 1)).1, by omega⟩ : Fin (L + 1)) =
        (lastLayerIdx (by omega)).castSucc from Fin.ext (by simp [val_lastLayerIdx]))
        (Γ.excisedNodeEmb hL2 d hd (Fin.last (L - 1)) q)
    ∃ d₀ : Fin (Γ.siblingCard (by omega) q₀), d₀.1 = (d : ℕ) - 1 ∧
      Γ.newtonBlockReducedMatrix (by omega) x hξ (Γ.finalNodeOfExcised hL2 d hd q) T' =
        Γ.siblingNewtonCoeff (by omega) x q₀ (hξ q₀)
          (fun S ↦ Γ.evalAtNode x S (Γ.graphNewtonPoly x (by omega) T')) d₀ := by
  intro q₀
  let σ₁ := Γ.finalNodeEquivSigmaSibling (by omega : 1 ≤ L)
  let T_row := Γ.finalNodeOfExcised hL2 d hd q
  rcases hrow : σ₁ T_row with ⟨q₁, d₁⟩
  have hTrow : T_row = Γ.siblingNodes (by omega) q₁ d₁ :=
    (σ₁.symm_apply_apply T_row).symm.trans
      ((congrArg σ₁.symm hrow).trans (Γ.finalNodeEquivSigmaSibling_symm_apply (by omega) q₁ d₁))
  have hlast : (lastLayerIdx (by omega : 1 ≤ L)).castSucc =
      (⟨L - 1, by omega⟩ : Fin L).castSucc :=
    Fin.ext (by simp [val_lastLayerIdx])
  have hanc_eq : ∀ {i₁ i₂ : Fin (L + 1)} (h : i₁ = i₂) (T : Γ.FinalNode),
      Γ.ancestor T i₁ = Γ.castNode h.symm (Γ.ancestor T i₂) := by
    rintro _ _ rfl _; rfl
  have hq : q₁ = q₀ := by
    rw [← Γ.ancestor_siblingNodes_castSucc (by omega) q₁ d₁, ← hTrow, hanc_eq hlast T_row,
      Γ.ancestor_penultimate_castSucc_finalNodeOfExcised]
  have hd_val : d₁.1 = (d : ℕ) - 1 := by
    have hv := congrArg ((↑) : ℕ+ → ℕ) (Γ.penultimateRank_finalNodeOfExcised hL2 d hd q)
    have hord_congr : ∀ {i₁ i₂ : Fin L} (h : i₁ = i₂) (T : Γ.FinalNode),
        ordRank (Γ.children i₁ (Γ.ancestor T i₁.castSucc)) (Γ.ancestor T i₁.succ) =
          ordRank (Γ.children i₂ (Γ.ancestor T i₂.castSucc)) (Γ.ancestor T i₂.succ) := by
      rintro _ _ rfl _; rfl
    have hlast_fin : lastLayerIdx (by omega : 1 ≤ L) = ⟨L - 1, by omega⟩ :=
      Fin.ext (val_lastLayerIdx (by omega))
    have h2 := hord_congr hlast_fin T_row
    nth_rw 1 2 [hTrow] at h2
    rw [Γ.ancestor_siblingNodes_castSucc, Γ.ancestor_siblingNodes_succ, ordRank_orderEmbOfFin] at h2
    dsimp only [T_row] at h2
    rw [penultimateRank_def, Nat.succPNat_coe] at hv
    omega
  subst hq
  refine ⟨d₁, hd_val, ?_⟩
  have hTrow' : Γ.finalNodeOfExcised hL2 d hd q = Γ.siblingNodes (by omega) q₀ d₁ := hTrow
  rw [hTrow', Γ.newtonBlockReducedMatrix_siblingNodes_apply (by omega) x hξ q₀ d₁ T']
  simp_rw [newtonEvalMatrix_apply]

/-! ##### Step 3: Block back-substitution and recursive inverse (`L2362–2382`) -/

private noncomputable def backSubSolve (hL2 : 2 ≤ L) (x : Γ.Eigenvalues F)
    (hξ : ∀ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard
      (by omega) q)⦄, k < m → IsUnit (Γ.siblingEigenvalues (by omega) x q m -
        Γ.siblingEigenvalues (by omega) x q k))
    (g : Γ.FinalNode → F)
    (recInv : ∀ (d : ℕ+) (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)),
      ((Γ.excisedGraph hL2 d hd).FinalNode → F) → ((Γ.excisedGraph hL2 d hd).FinalNode → F))
    (d : ℕ+) (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)) :
    (Γ.excisedGraph hL2 d hd).FinalNode → F :=
  let h_d : (Γ.excisedGraph hL2 d hd).FinalNode → F := fun q ↦
    g (Γ.finalNodeOfExcised hL2 d hd q) -
      ∑ d' ∈ (Finset.Ioc d ⟨Γ.maxPenultimateChildren (by omega),
          Γ.one_le_maxPenultimateChildren (by omega)⟩).attach,
        let hd' : (d'.1 : ℕ) ≤ Γ.maxPenultimateChildren (by omega) :=
          Subtype.coe_le_coe.mpr (Finset.mem_Ioc.mp d'.2).2
        ∑ q' : (Γ.excisedGraph hL2 d'.1 hd').FinalNode,
          Γ.newtonBlockReducedMatrix (by omega) x hξ (Γ.finalNodeOfExcised hL2 d hd q)
            (Γ.finalNodeOfExcised hL2 d'.1 hd' q') *
            backSubSolve hL2 x hξ g recInv d'.1 hd' q'
  recInv d hd h_d
termination_by Γ.maxPenultimateChildren (by omega) - (d : ℕ)
decreasing_by
  have hlt : (d : ℕ) < (d'.1 : ℕ) := (Finset.mem_Ioc.mp d'.2).1
  omega

private theorem backSubSolve_eq (hL2 : 2 ≤ L) (x : Γ.Eigenvalues F)
    (hξ : ∀ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard
      (by omega) q)⦄, k < m → IsUnit (Γ.siblingEigenvalues (by omega) x q m -
        Γ.siblingEigenvalues (by omega) x q k))
    (g : Γ.FinalNode → F)
    (recInv : ∀ (d : ℕ+) (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)),
      ((Γ.excisedGraph hL2 d hd).FinalNode → F) → ((Γ.excisedGraph hL2 d hd).FinalNode → F))
    (d : ℕ+) (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)) :
    backSubSolve Γ hL2 x hξ g recInv d hd =
      recInv d hd fun q ↦ g (Γ.finalNodeOfExcised hL2 d hd q) -
        ∑ d' ∈ (Finset.Ioc d ⟨Γ.maxPenultimateChildren (by omega),
            Γ.one_le_maxPenultimateChildren (by omega)⟩).attach,
          let hd' : (d'.1 : ℕ) ≤ Γ.maxPenultimateChildren (by omega) :=
            Subtype.coe_le_coe.mpr (Finset.mem_Ioc.mp d'.2).2
          ∑ q' : (Γ.excisedGraph hL2 d'.1 hd').FinalNode,
            Γ.newtonBlockReducedMatrix (by omega) x hξ (Γ.finalNodeOfExcised hL2 d hd q)
              (Γ.finalNodeOfExcised hL2 d'.1 hd' q') *
              backSubSolve Γ hL2 x hξ g recInv d'.1 hd' q' := by
  rw [backSubSolve]

private theorem newtonBlockReducedMatrix_mulVec_backSubSolve (hL2 : 2 ≤ L) (x : Γ.Eigenvalues F)
    (hξ : ∀ q : Γ.Node (lastLayerIdx (by omega)).castSucc, ∀ ⦃k m : Fin (Γ.siblingCard
      (by omega) q)⦄, k < m → IsUnit (Γ.siblingEigenvalues (by omega) x q m -
        Γ.siblingEigenvalues (by omega) x q k))
    (g : Γ.FinalNode → F)
    (recInv : ∀ (d : ℕ+) (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega)),
      ((Γ.excisedGraph hL2 d hd).FinalNode → F) → ((Γ.excisedGraph hL2 d hd).FinalNode → F))
    (hrec : ∀ (d : ℕ+) (hd : (d : ℕ) ≤ Γ.maxPenultimateChildren (by omega))
      (rhs : (Γ.excisedGraph hL2 d hd).FinalNode → F),
      (Γ.excisedGraph hL2 d hd).newtonEvalMatrix (Γ.excisedEigenvalues hL2 d hd x) (by omega) *ᵥ
        recInv d hd rhs = rhs) :
    Γ.newtonBlockReducedMatrix (by omega) x hξ *ᵥ
        (fun T ↦ let p := Γ.finalNodeEquivExcisedSigma hL2 T
          backSubSolve Γ hL2 x hξ g recInv p.1.1 p.1.2 p.2) = g := by
  classical
  ext T
  let σ₂ := Γ.finalNodeEquivExcisedSigma hL2
  rcases hT : σ₂ T with ⟨⟨d, hd⟩, q⟩
  have hTeq : T = Γ.finalNodeOfExcised hL2 d hd q := by
    have hinv := congrArg σ₂.symm hT
    rw [σ₂.symm_apply_apply, finalNodeEquivExcisedSigma_symm_apply] at hinv
    exact hinv
  subst hTeq
  rw [Matrix.mulVec, dotProduct]
  let I : Finset ℕ+ := Finset.Icc 1 ⟨Γ.maxPenultimateChildren (by omega),
    Γ.one_le_maxPenultimateChildren (by omega)⟩
  let term : (d' : ℕ+) → ((d' : ℕ) ≤ Γ.maxPenultimateChildren (by omega)) → F :=
    fun d' hd' ↦ ∑ q' : (Γ.excisedGraph hL2 d' hd').FinalNode,
      Γ.newtonBlockReducedMatrix (by omega) x hξ (Γ.finalNodeOfExcised hL2 d hd q)
        (Γ.finalNodeOfExcised hL2 d' hd' q') *
        backSubSolve Γ hL2 x hξ g recInv d' hd' q'
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := I)
      (g := Γ.penultimateRank (by omega)) (fun S _ ↦ Finset.mem_Icc.mpr ⟨one_le,
        Subtype.coe_le_coe.mp (Γ.penultimateRank_le_maxPenultimateChildren _ S)⟩),
    ← Finset.sum_attach I]
  have hcast : ∀ {d₁ d₂ : ℕ+} {hd₁ : (d₁ : ℕ) ≤ Γ.maxPenultimateChildren (by omega)}
      {hd₂ : (d₂ : ℕ) ≤ Γ.maxPenultimateChildren (by omega)}, d₁ = d₂ →
      ∀ q₁ : (Γ.excisedGraph hL2 d₁ hd₁).FinalNode,
      ∃ q₂ : (Γ.excisedGraph hL2 d₂ hd₂).FinalNode,
        Γ.finalNodeOfExcised hL2 d₂ hd₂ q₂ = Γ.finalNodeOfExcised hL2 d₁ hd₁ q₁ := by
    rintro _ _ _ _ rfl q₁; exact ⟨q₁, rfl⟩
  have hfiber : ∀ u ∈ I.attach,
      (∑ S ∈ Finset.univ.filter (Γ.penultimateRank (by omega) · = u.1),
        Γ.newtonBlockReducedMatrix (by omega) x hξ (Γ.finalNodeOfExcised hL2 d hd q) S *
          let p := σ₂ S
          backSubSolve Γ hL2 x hξ g recInv p.1.1 p.1.2 p.2) =
        term u.1 (Subtype.coe_le_coe.mpr (Finset.mem_Icc.mp u.2).2) := by
    intro u _
    have hu : (u.1 : ℕ) ≤ Γ.maxPenultimateChildren (by omega) :=
      Subtype.coe_le_coe.mpr (Finset.mem_Icc.mp u.2).2
    symm
    refine Finset.sum_bij (fun q' _ ↦ Γ.finalNodeOfExcised hL2 u.1 hu q')
      (fun q' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Γ.penultimateRank_finalNodeOfExcised hL2 u.1 hu q'⟩)
      (fun q₁ _ q₂ _ hEq ↦ by
        rw [← Γ.finalNodeEquivExcisedSigma_symm_apply hL2 ⟨u.1, hu⟩ q₁,
          ← Γ.finalNodeEquivExcisedSigma_symm_apply hL2 ⟨u.1, hu⟩ q₂] at hEq
        exact eq_of_heq (Sigma.ext_iff.mp (σ₂.symm.injective hEq)).2)
      (fun S hS ↦ by
        obtain ⟨q', hq'⟩ := hcast (Finset.mem_filter.mp hS).2 (Γ.excisedFinalOfNode hL2 S)
        exact ⟨q', Finset.mem_univ _, hq'.trans (Γ.finalNodeOfExcised_excisedFinalOfNode hL2 S)⟩)
      fun q' _ ↦ ?_
    have hσ : σ₂ (Γ.finalNodeOfExcised hL2 u.1 hu q') = ⟨⟨u.1, hu⟩, q'⟩ := by
      rw [← Γ.finalNodeEquivExcisedSigma_symm_apply hL2 ⟨u.1, hu⟩ q', σ₂.apply_symm_apply]
    have hback : ∀ p : Σ v : {v : ℕ+ // (v : ℕ) ≤ Γ.maxPenultimateChildren (by omega)},
        (Γ.excisedGraph hL2 v.1 v.2).FinalNode,
        p = ⟨⟨u.1, hu⟩, q'⟩ →
          backSubSolve Γ hL2 x hξ g recInv p.1.1 p.1.2 p.2 =
            backSubSolve Γ hL2 x hξ g recInv u.1 hu q' := by
      rintro _ rfl; rfl
    dsimp only
    rw [hback _ hσ]
  rw [Finset.sum_congr rfl hfiber]
  let u₀ : {u : ℕ+ // u ∈ I} :=
    ⟨d, Finset.mem_Icc.mpr ⟨one_le, Subtype.coe_le_coe.mp hd⟩⟩
  rw [← Finset.add_sum_erase I.attach _ (Finset.mem_attach I u₀)]
  have hdiag_term : term u₀.1 (Subtype.coe_le_coe.mpr (Finset.mem_Icc.mp u₀.2).2) =
      ((Γ.excisedGraph hL2 d hd).newtonEvalMatrix (Γ.excisedEigenvalues hL2 d hd x) (by omega) *ᵥ
        backSubSolve Γ hL2 x hξ g recInv d hd) q := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [Γ.newtonBlockReducedMatrix_finalNodeOfExcised_eq_excised hL2 x hξ d hd q q']
  rw [hdiag_term, backSubSolve_eq, hrec d hd]
  have hgt_sum : (∑ u ∈ I.attach.erase u₀,
        term u.1 (Subtype.coe_le_coe.mpr (Finset.mem_Icc.mp u.2).2)) =
      ∑ d' ∈ (Finset.Ioc d ⟨Γ.maxPenultimateChildren (by omega),
          Γ.one_le_maxPenultimateChildren (by omega)⟩).attach,
        let hd' : (d'.1 : ℕ) ≤ Γ.maxPenultimateChildren (by omega) :=
          Subtype.coe_le_coe.mpr (Finset.mem_Ioc.mp d'.2).2
        ∑ q' : (Γ.excisedGraph hL2 d'.1 hd').FinalNode,
          Γ.newtonBlockReducedMatrix (by omega) x hξ (Γ.finalNodeOfExcised hL2 d hd q)
            (Γ.finalNodeOfExcised hL2 d'.1 hd' q') *
            backSubSolve Γ hL2 x hξ g recInv d'.1 hd' q' := by
    rw [← Finset.sum_subset (Finset.filter_subset (fun u ↦ d < u.1) (I.attach.erase u₀))]
    · refine Finset.sum_bij (fun u hu ↦ ⟨u.1, Finset.mem_Ioc.mpr
          ⟨(Finset.mem_filter.mp hu).2, (Finset.mem_Icc.mp u.2).2⟩⟩)
        (fun _ _ ↦ Finset.mem_attach _ _)
        (fun u₁ _ u₂ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq))
        (fun d' _ ↦ ⟨⟨d'.1, Finset.mem_Icc.mpr ⟨one_le, (Finset.mem_Ioc.mp d'.2).2⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
            ⟨fun hEq ↦ ne_of_gt (Finset.mem_Ioc.mp d'.2).1 (congrArg Subtype.val hEq),
              Finset.mem_attach _ _⟩, (Finset.mem_Ioc.mp d'.2).1⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    · intro u hu hnot
      have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
      have hle : u.1 ≤ d := not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨hu, hlt⟩)
      have hlt : (u.1 : ℕ) < (d : ℕ) :=
        lt_of_le_of_ne hle (fun hEq ↦ hne (Subtype.ext (PNat.coe_injective hEq)))
      refine Finset.sum_eq_zero fun q' _ ↦ ?_
      rw [Γ.newtonBlockReducedMatrix_finalNodeOfExcised_eq_zero_of_lt hL2 x hξ hd
        (Subtype.coe_le_coe.mpr (Finset.mem_Icc.mp u.2).2) hlt q q', zero_mul]
  rw [hgt_sum, sub_add_cancel]

end

/-- **Step 3 recursive solver** (`sec:inverse-evaluation`): computes $c = \mathcal{N}^{-1}
\mathrm{rhs}$ by block back-substitution over excised graphs $\Gamma_{[d]}$ down to $L = 1$. -/
noncomputable def recursiveNewtonInvApply :
    ∀ (m : ℕ) {L : ℕ} (Γ : DegeneracyGraph L), L = m + 1 → ∀ (x : Γ.Eigenvalues F),
      (∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) →
      (Γ.FinalNode → F) → (Γ.FinalNode → F)
  | 0, _, Γ, hL, x, _, rhs =>
      Γ.blockDividedDiffMatrix (by omega) x *ᵥ rhs
  | m + 1, _, Γ, hL, x, hx, rhs =>
      let hL1 : 1 ≤ _ := by omega
      let hL2 : 2 ≤ _ := by omega
      let g := Γ.blockDividedDiffMatrix hL1 x *ᵥ rhs
      let hξ := Γ.isUnit_sub_siblingEigenvalues_of_injOn hL1 x hx
      fun T ↦
        let p := Γ.finalNodeEquivExcisedSigma hL2 T
        backSubSolve Γ hL2 x hξ g
          (fun d hd h_d ↦
            recursiveNewtonInvApply m (Γ.excisedGraph hL2 d hd) (by omega)
              (Γ.excisedEigenvalues hL2 d hd x) (Γ.injOn_excisedEigenvalues hL2 d hd x hx) h_d)
          p.1.1 p.1.2 p.2

/-- Correctness of the recursive solver:
$\mathcal{N} \, (\mathrm{recursiveNewtonInvApply}\,\mathrm{rhs}) = \mathrm{rhs}$
(`eq:block-back-substitution`). -/
theorem newtonEvalMatrix_mulVec_recursiveNewtonInvApply :
    ∀ (m : ℕ) {L : ℕ} (Γ : DegeneracyGraph L) (hL : L = m + 1) (x : Γ.Eigenvalues F)
      (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u))
      (rhs : Γ.FinalNode → F),
      Γ.newtonEvalMatrix x (by omega) *ᵥ recursiveNewtonInvApply m Γ hL x hx rhs = rhs
  | 0, L, Γ, hL, x, hx, rhs => by
      cases hL
      rw [recursiveNewtonInvApply, ← Γ.blockSiblingNewtonMatrix_one_layer_eq_newtonEvalMatrix x,
        Matrix.mulVec_mulVec, Γ.blockSiblingNewtonMatrix_mul_blockDividedDiffMatrix le_rfl x hx,
        Matrix.one_mulVec]
  | m + 1, L, Γ, hL, x, hx, rhs => by
      have hL1 : 1 ≤ L := by omega
      have hL2 : 2 ≤ L := by omega
      let hξ := Γ.isUnit_sub_siblingEigenvalues_of_injOn hL1 x hx
      rw [recursiveNewtonInvApply, Γ.newtonEvalMatrix_eq_blockSiblingNewtonMatrix_mul hL1 x hξ,
        ← Matrix.mulVec_mulVec,
        Γ.newtonBlockReducedMatrix_mulVec_backSubSolve hL2 x hξ
          (Γ.blockDividedDiffMatrix hL1 x *ᵥ rhs) _ (fun d hd h_d ↦
            newtonEvalMatrix_mulVec_recursiveNewtonInvApply m (Γ.excisedGraph hL2 d hd)
              (by omega) (Γ.excisedEigenvalues hL2 d hd x)
              (Γ.injOn_excisedEigenvalues hL2 d hd x hx) h_d),
        Matrix.mulVec_mulVec, Γ.blockSiblingNewtonMatrix_mul_blockDividedDiffMatrix hL1 x hx,
        Matrix.one_mulVec]

section

variable {L : ℕ} (Γ : DegeneracyGraph L)

/-- Explicit matrix $\mathcal{N}^{-1}$ assembled column-by-column from `recursiveNewtonInvApply`
on unit vectors $e_T$ (`sec:inverse-evaluation`). -/
noncomputable def recursiveNewtonInv (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    Matrix Γ.FinalNode Γ.FinalNode F :=
  fun S T ↦
    recursiveNewtonInvApply (L - 1) Γ (Nat.sub_add_cancel hL).symm x hx (Pi.single T 1) S

theorem recursiveNewtonInv_def (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    Γ.recursiveNewtonInv hL x hx = fun S T ↦
      recursiveNewtonInvApply (L - 1) Γ (Nat.sub_add_cancel hL).symm x hx (Pi.single T 1) S := by
  rfl

@[simp]
theorem recursiveNewtonInv_apply (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u))
    (S T : Γ.FinalNode) :
    Γ.recursiveNewtonInv hL x hx S T =
      recursiveNewtonInvApply (L - 1) Γ (Nat.sub_add_cancel hL).symm x hx (Pi.single T 1) S := by
  rfl

/-- Right-inverse identity $\mathcal{N} \cdot \mathrm{recursiveNewtonInv} = I$. -/
theorem newtonEvalMatrix_mul_recursiveNewtonInv (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    Γ.newtonEvalMatrix x hL * Γ.recursiveNewtonInv hL x hx = 1 := by
  ext S T
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hmv := congrFun (newtonEvalMatrix_mulVec_recursiveNewtonInvApply (L - 1) Γ
    (Nat.sub_add_cancel hL).symm x hx (Pi.single T 1)) S
  rw [Matrix.mulVec, dotProduct] at hmv
  simpa only [recursiveNewtonInv_apply, Pi.single_apply, eq_comm] using hmv

/-- **Main correctness theorem**: `recursiveNewtonInv` equals $\mathcal{N}^{-1}$
(`eq:Einverse-general`). -/
theorem recursiveNewtonInv_eq_inv (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    Γ.recursiveNewtonInv hL x hx = (Γ.newtonEvalMatrix x hL)⁻¹ :=
  (Matrix.inv_eq_right_inv (Γ.newtonEvalMatrix_mul_recursiveNewtonInv hL x hx)).symm

/-- **Main monomial-inverse theorem**: $U \cdot \mathrm{recursiveNewtonInv} = \mathcal{M}^{-1}$
(`eq:inverse-evaluation-factorisation`). -/
theorem newtonChangeMatrix_mul_recursiveNewtonInv_eq_inv (hL : 1 ≤ L) (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    Γ.newtonChangeMatrix x hL * Γ.recursiveNewtonInv hL x hx = (Γ.monomialEvalMatrix x hL)⁻¹ := by
  have hDet : IsUnit (Γ.monomialEvalMatrix x hL).det :=
    (Γ.det_monomialEvalMatrix_ne_zero x hL hx).isUnit
  rw [Γ.recursiveNewtonInv_eq_inv hL x hx,
    ← Γ.inv_monomialEvalMatrix_eq_newtonChangeMatrix_mul_inv x hL hDet]

/-- Denominator structure via `Matrix.adjugate` (`sec:inverse-evaluation`): $\mathcal{M}^{-1} =
(\det \mathcal{M})^{-1} \, \mathrm{adj}(\mathcal{M})$ with $\det \mathcal{M}$ expanded into
powers of sibling eigenvalue differences (`eq:KRdetY`). -/
theorem inv_monomialEvalMatrix_eq_inv_prod_overlap_smul_adjugate (hL : 1 ≤ L)
    (x : Γ.Eigenvalues F)
    (hx : ∀ (i : Fin L) (u : Γ.Node i.castSucc), Set.InjOn (x i) (Γ.children i u)) :
    (Γ.monomialEvalMatrix x hL)⁻¹ =
      (∏ i : Fin L, ∏ u : Γ.Node i.castSucc,
        ∏ p ∈ Γ.children i u, ∏ q ∈ (Γ.children i u).filter (p < ·),
          (x i q - x i p) ^
            ((Γ.nodeYoungDiagram i.succ p).cells ∩
              (Γ.nodeYoungDiagram i.succ q).cells).card)⁻¹ •
        (Γ.monomialEvalMatrix x hL).adjugate := by
  have hDet : IsUnit (Γ.monomialEvalMatrix x hL).det :=
    (Γ.det_monomialEvalMatrix_ne_zero x hL hx).isUnit
  rw [Matrix.nonsing_inv_apply _ hDet, Units.val_inv_eq_inv_val, hDet.unit_spec,
    Γ.det_monomialEvalMatrix_eq_prod_overlap x hL]

end

end GeneralRecursiveInversion

end DegeneracyGraph

end Papers.arxiv_2610_20368
