module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliana Coelho, "Type of homomorphisms of
   complex tori", arXiv:2608.28655, https://arxiv.org/abs/2608.28655. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.ComplexTorusHom
public import Mathlib.GroupTheory.Exponent
public import Papers.arxiv_2608_28655.DeterminantalDivisors

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.Module.ZLattice.Rank
import TauCeti.Topology.Algebra.Group.Connected

/-!
# Type and Smith Normal Form of Homomorphisms of Complex Tori

Formalization of the foundational homomorphism invariants, isomorphism invariance, and Smith normal
form basis theorem in Section 3 ("Homomorphisms") of Juliana Coelho's preprint *"Type of
homomorphisms of complex tori"* (`arXiv:2608.28655`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_28655.finrank_int_lattice_eq_two_mul_finrank_complex`,
  `Papers.arxiv_2608_28655.canonicalLatticeBasis`: $\mathrm{rank}_{\mathbb{Z}} L =
  2 \dim_{\mathbb{C}} V$ and canonical $\mathbb{Z}$-basis of a full lattice $L \le V$.
* `Papers.arxiv_2608_28655.kerZeroComponent`, `Papers.arxiv_2608_28655.homDegree`,
  `Papers.arxiv_2608_28655.homExponent`, `Papers.arxiv_2608_28655.IsIsogeny`: $(\ker f)_0$,
  $\deg(f)$, $e(f)$, and the isogeny predicate.
* `Papers.arxiv_2608_28655.areEquivalent_toMatrix_rationalRep`,
  `Papers.arxiv_2608_28655.homDetDivisor`, `Papers.arxiv_2608_28655.homRank`,
  `Papers.arxiv_2608_28655.homInvariantFactor`, `Papers.arxiv_2608_28655.homType`:
  basis-independence of $[\rho_r(f)]$ up to $\mathrm{GL}$-equivalence and the resulting
  determinantal divisors $\delta_k(f)$, rank $r$, invariant factors $d_k(f)$, and type of $f$.
* `Papers.arxiv_2608_28655.homType_eq_of_isomorphism_comp`,
  `Papers.arxiv_2608_28655.exists_smithNormalForm_bases`,
  `Papers.arxiv_2608_28655.exists_smithNormalForm_bases_with_hurwitz`: isomorphism invariance of
  type and existence of Smith normal form $\mathbb{Z}$-bases with transformed period matrices.

## Source correspondence

* Section 1 & Subsection 3.1 (definitions of $(\ker f)_0$, $\deg(f)$, $e(f)$, and isogenies):
  `kerZeroComponent`, `homDegree`, `homExponent`, `IsIsogeny`.
* Section 3 (, basis-independent invariants):
  `areEquivalent_toMatrix_rationalRep`, `homDetDivisor`, `homRank`, `homInvariantFactor`,
  `homType`, `homDetDivisor_eq_prod_homInvariantFactors`.
* Proposition 4: `homType_eq_of_isomorphism_comp`,
  `homDetDivisor_eq_of_isomorphism_comp`.
* Proposition 5:
  `exists_smithNormalForm_bases`, `exists_smithNormalForm_bases_with_hurwitz`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_28655

open Function Matrix Set Submodule
open scoped Matrix

section LatticeRankAndBasis

/-- The real dimension of a finite-dimensional complex vector space is twice its complex
dimension. -/
theorem finrank_real_eq_two_mul_finrank_complex (V : Type*) [AddCommGroup V] [Module ℝ V]
    [Module ℂ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] :
    Module.finrank ℝ V = 2 * Module.finrank ℂ V := by
  have : FiniteDimensional ℂ V := .of_restrictScalars_finite ℝ ℂ V
  rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V]

/-- The $\mathbb{Z}$-rank of a full lattice $L$ in a finite-dimensional complex vector space $V$
equals $2 \dim_{\mathbb{C}} V$. -/
theorem finrank_int_lattice_eq_two_mul_finrank_complex (L : Submodule ℤ V) [DiscreteTopology L]
    [IsZLattice ℝ L] : Module.finrank ℤ L = 2 * Module.finrank ℂ V := by
  rw [ZLattice.rank ℝ L, finrank_real_eq_two_mul_finrank_complex]

/-- Every finite $\mathbb{Z}$-basis of a full lattice $L \le V$ has cardinality
$2 \dim_{\mathbb{C}} V$. -/
theorem card_basis_int_lattice_eq_two_mul_finrank_complex {L : Submodule ℤ V}
    [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ L) :
    Fintype.card ι = 2 * Module.finrank ℂ V := by
  rw [← Module.finrank_eq_card_basis b, finrank_int_lattice_eq_two_mul_finrank_complex]

/-- Every `Fin n`-indexed $\mathbb{Z}$-basis of a full lattice $L \le V$ satisfies
$n = 2 \dim_{\mathbb{C}} V$. -/
theorem fin_basis_int_lattice_eq {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {n : ℕ} (b : Module.Basis (Fin n) ℤ L) : n = 2 * Module.finrank ℂ V := by
  simpa using card_basis_int_lattice_eq_two_mul_finrank_complex b

/-- Canonical `Fin (2 * Module.finrank ℂ V)`-indexed $\mathbb{Z}$-basis of a full lattice $L$ in a
finite-dimensional complex vector space $V$. -/
noncomputable def canonicalLatticeBasis (L : Submodule ℤ V) [DiscreteTopology L]
    [IsZLattice ℝ L] : Module.Basis (Fin (2 * Module.finrank ℂ V)) ℤ L := by
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  exact (Module.Free.chooseBasis ℤ L).reindex <| Fintype.equivOfCardEq <| by
    rw [← Module.finrank_eq_card_chooseBasisIndex,
      finrank_int_lattice_eq_two_mul_finrank_complex, Fintype.card_fin]

end LatticeRankAndBasis

section SharedKernelInvariants

variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [LocallyCompactSpace V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [LocallyCompactSpace V₂]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂}
  [DiscreteTopology L₁] [DiscreteTopology L₂]

/-- The connected component $(\ker f)_0$ of zero inside $\ker f$, as an additive subgroup of
`f.toAddMonoidHom.ker`. -/
def kerZeroComponent (f : Complex.ComplexTorusHom L₁ L₂) : AddSubgroup f.toAddMonoidHom.ker :=
  AddSubgroup.connectedComponentOfZero f.toAddMonoidHom.ker

theorem kerZeroComponent_def (f : Complex.ComplexTorusHom L₁ L₂) :
    kerZeroComponent f = AddSubgroup.connectedComponentOfZero f.toAddMonoidHom.ker := by rfl

@[simp, grind =]
theorem mem_kerZeroComponent_iff {f : Complex.ComplexTorusHom L₁ L₂} {x : f.toAddMonoidHom.ker} :
    x ∈ kerZeroComponent f ↔ x ∈ connectedComponent (0 : f.toAddMonoidHom.ker) := by rfl

@[simp]
theorem coe_kerZeroComponent (f : Complex.ComplexTorusHom L₁ L₂) :
    (kerZeroComponent f : Set f.toAddMonoidHom.ker) =
      connectedComponent (0 : f.toAddMonoidHom.ker) := by rfl

/-- The identity component $(\ker f)_0$ is a closed subset of $\ker f$. -/
theorem isClosed_kerZeroComponent (f : Complex.ComplexTorusHom L₁ L₂) :
    IsClosed (kerZeroComponent f : Set f.toAddMonoidHom.ker) := by
  rw [coe_kerZeroComponent]; exact isClosed_connectedComponent

/-- The identity component $(\ker f)_0$ is connected. -/
theorem isConnected_kerZeroComponent (f : Complex.ComplexTorusHom L₁ L₂) :
    IsConnected (kerZeroComponent f : Set f.toAddMonoidHom.ker) := by
  rw [coe_kerZeroComponent]; exact isConnected_connectedComponent

/-- The **degree** $\deg(f)$ of a homomorphism $f : V_1 / L_1 \to V_2 / L_2$ of complex tori,
equal to $|\ker f|$ when $\ker f$ is finite and $0$ when $\ker f$ is infinite. -/
noncomputable def homDegree (f : Complex.ComplexTorusHom L₁ L₂) : ℕ :=
  Nat.card f.toAddMonoidHom.ker

theorem homDegree_def (f : Complex.ComplexTorusHom L₁ L₂) :
    homDegree f = Nat.card f.toAddMonoidHom.ker := by rfl

theorem homDegree_of_finite (f : Complex.ComplexTorusHom L₁ L₂) [Fintype f.toAddMonoidHom.ker] :
    homDegree f = Fintype.card f.toAddMonoidHom.ker := Nat.card_eq_fintype_card

theorem homDegree_pos_of_finite (f : Complex.ComplexTorusHom L₁ L₂)
    (hf : Finite f.toAddMonoidHom.ker) : 0 < homDegree f := by
  rw [homDegree_def]; exact Nat.card_pos

theorem homDegree_eq_zero_of_infinite (f : Complex.ComplexTorusHom L₁ L₂)
    (hf : Infinite f.toAddMonoidHom.ker) : homDegree f = 0 := by
  rw [homDegree_def]; exact @Nat.card_eq_zero_of_infinite _ hf

theorem homDegree_eq_zero_iff_infinite (f : Complex.ComplexTorusHom L₁ L₂) :
    homDegree f = 0 ↔ Infinite f.toAddMonoidHom.ker := by
  rw [homDegree_def, Nat.card_eq_zero]; exact or_iff_right (not_isEmpty_of_nonempty _)

/-- The **exponent** $e(f)$ of a homomorphism $f : V_1 / L_1 \to V_2 / L_2$ of complex tori,
defined as the group exponent of $\ker f$. -/
noncomputable def homExponent (f : Complex.ComplexTorusHom L₁ L₂) : ℕ :=
  AddMonoid.exponent f.toAddMonoidHom.ker

theorem homExponent_def (f : Complex.ComplexTorusHom L₁ L₂) :
    homExponent f = AddMonoid.exponent f.toAddMonoidHom.ker := by rfl

/-- A homomorphism $f : V_1 / L_1 \to V_2 / L_2$ of complex tori is an **isogeny** if it is
surjective and has finite kernel. -/
abbrev IsIsogeny (f : Complex.ComplexTorusHom L₁ L₂) : Prop :=
  TauCeti.IsTorusIsogeny f.toAddMonoidHom

theorem isIsogeny_def (f : Complex.ComplexTorusHom L₁ L₂) :
    IsIsogeny f = (Surjective f ∧ Finite f.toAddMonoidHom.ker) := by rfl

@[grind =]
theorem isIsogeny_iff {f : Complex.ComplexTorusHom L₁ L₂} :
    IsIsogeny f ↔ Surjective f ∧ Finite f.toAddMonoidHom.ker := by rfl

end SharedKernelInvariants

section MatrixHelpers

private theorem toMatrix_change_basis {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    {n₁ n₂ : ℕ} (b₁ b₁' : Module.Basis (Fin n₁) ℤ M₁) (b₂ b₂' : Module.Basis (Fin n₂) ℤ M₂)
    (φ : M₁ →ₗ[ℤ] M₂) :
    LinearMap.toMatrix b₁' b₂' φ =
      b₂'.toMatrix b₂ * LinearMap.toMatrix b₁ b₂ φ * b₁.toMatrix b₁' := by
  rw [← LinearMap.toMatrix_id_eq_basis_toMatrix b₂ b₂',
    ← LinearMap.toMatrix_id_eq_basis_toMatrix b₁' b₁,
    ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
  rfl

private noncomputable def basisChangeGL {M : Type*} [AddCommGroup M] {n : ℕ}
    (b b' : Module.Basis (Fin n) ℤ M) : GL (Fin n) ℤ where
  val := b'.toMatrix b
  inv := b.toMatrix b'
  val_inv := b'.toMatrix_mul_toMatrix_flip b
  inv_val := b.toMatrix_mul_toMatrix_flip b'

private noncomputable def linearEquivToGL {M₁ M₂ : Type*} [AddCommGroup M₁] [AddCommGroup M₂]
    {n : ℕ} (b₁ : Module.Basis (Fin n) ℤ M₁) (b₂ : Module.Basis (Fin n) ℤ M₂)
    (e : M₁ ≃ₗ[ℤ] M₂) : GL (Fin n) ℤ where
  val := LinearMap.toMatrix b₁ b₂ e.toLinearMap
  inv := LinearMap.toMatrix b₂ b₁ e.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext e.apply_symm_apply, LinearMap.toMatrix_id]
  inv_val := by
    rw [← LinearMap.toMatrix_comp, show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
      LinearMap.ext e.symm_apply_apply, LinearMap.toMatrix_id]

private noncomputable def basisOfGL {M : Type*} [AddCommGroup M] {n : ℕ}
    (lam : Module.Basis (Fin n) ℤ M) (U : GL (Fin n) ℤ) : Module.Basis (Fin n) ℤ M :=
  lam.map <| LinearEquiv.ofLinearMap
    (Matrix.toLin lam lam (U : Matrix (Fin n) (Fin n) ℤ))
    (Matrix.toLin lam lam (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ))
    (by rw [← Matrix.toLin_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.toLin_one])

private theorem toMatrix_basisOfGL {M : Type*} [AddCommGroup M] {n : ℕ}
    (lam : Module.Basis (Fin n) ℤ M) (U : GL (Fin n) ℤ) :
    lam.toMatrix (basisOfGL lam U) = (U : Matrix (Fin n) (Fin n) ℤ) := by
  ext i j
  rw [Module.Basis.toMatrix_apply, basisOfGL, Module.Basis.map_apply, LinearEquiv.coe_ofLinearMap]
  have h := LinearMap.toMatrix_toLin lam lam (U : Matrix (Fin n) (Fin n) ℤ)
  simpa [LinearMap.toMatrix_apply] using congrFun (congrFun h i) j

private theorem basisOfGL_toMatrix {M : Type*} [AddCommGroup M] {n : ℕ}
    (lam : Module.Basis (Fin n) ℤ M) (U : GL (Fin n) ℤ) :
    (basisOfGL lam U).toMatrix lam = (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ) := by
  have hmul := (basisOfGL lam U).toMatrix_mul_toMatrix_flip lam
  rw [toMatrix_basisOfGL] at hmul
  simpa [Matrix.mul_assoc, ← Units.val_mul] using
    congrArg (· * (↑U⁻¹ : Matrix (Fin n) (Fin n) ℤ)) hmul

private theorem periodMatrix_basisOfGL {V : Type*} [AddCommGroup V] [Module ℂ V]
    {L : Submodule ℤ V} {ι : Type*} {n : ℕ} (e : Module.Basis ι ℂ V)
    (lam : Module.Basis (Fin n) ℤ L) (U : GL (Fin n) ℤ) :
    Complex.periodMatrix e (basisOfGL lam U) =
      Complex.periodMatrix e lam * (U : Matrix (Fin n) (Fin n) ℤ).map (Int.castRingHom ℂ) := by
  ext i j
  rw [Complex.periodMatrix_apply, Matrix.mul_apply]
  have hsum : basisOfGL lam U j = ∑ k : Fin n, (U : Matrix (Fin n) (Fin n) ℤ) k j • lam k := by
    rw [← toMatrix_basisOfGL lam U]
    simp_rw [Module.Basis.toMatrix_apply]
    exact (lam.sum_repr (basisOfGL lam U j)).symm
  have hcoe : (basisOfGL lam U j : V) =
      ∑ k : Fin n, (((U : Matrix (Fin n) (Fin n) ℤ) k j : ℤ) : ℂ) • (lam k : V) := by
    rw [hsum]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ← Int.cast_smul_eq_zsmul ℂ]
  rw [hcoe, map_sum]
  change Finsupp.lapply (R := ℕ) i _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finsupp.lapply_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm,
    Complex.periodMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]

end MatrixHelpers

section HomomorphismInvariants

variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedSpace ℂ V₁]
  [IsScalarTower ℝ ℂ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [NormedSpace ℂ V₂]
  [IsScalarTower ℝ ℂ V₂] [FiniteDimensional ℝ V₂]
  {L₁ : Submodule ℤ V₁} {L₂ : Submodule ℤ V₂}
  [DiscreteTopology L₁] [DiscreteTopology L₂]

/-- Matrices of the rational representation $\rho_r(f)$ of a complex torus homomorphism with
respect to any two pairs of $\mathbb{Z}$-bases of $L_1$ and $L_2$ are $\mathrm{GL}$-equivalent. -/
theorem areEquivalent_toMatrix_rationalRep {n₁ n₂ : ℕ} (f : Complex.ComplexTorusHom L₁ L₂)
    (b₁ b₁' : Module.Basis (Fin n₁) ℤ L₁) (b₂ b₂' : Module.Basis (Fin n₂) ℤ L₂) :
    AreEquivalent (LinearMap.toMatrix b₁ b₂ f.rationalRep)
      (LinearMap.toMatrix b₁' b₂' f.rationalRep) := by
  rw [areEquivalent_iff]
  exact ⟨basisChangeGL b₂ b₂', basisChangeGL b₁' b₁,
    toMatrix_change_basis b₁ b₁' b₂ b₂' f.rationalRep⟩

/-- The $k$-th **determinantal divisor** $\delta_k(f)$ of a homomorphism $f : V_1 / L_1 \to
V_2 / L_2$ of complex tori. -/
noncomputable def homDetDivisor [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (k : ℕ) : ℤ :=
  detDivisor
    (LinearMap.toMatrix (canonicalLatticeBasis L₁) (canonicalLatticeBasis L₂) f.rationalRep) k

theorem homDetDivisor_def [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (k : ℕ) :
    homDetDivisor f k =
      detDivisor (LinearMap.toMatrix (canonicalLatticeBasis L₁) (canonicalLatticeBasis L₂)
        f.rationalRep) k := by rfl

/-- The **rank** $r$ of the rational representation of a homomorphism $f : V_1 / L_1 \to
V_2 / L_2$ of complex tori. -/
noncomputable def homRank [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) : ℕ :=
  matrixRank
    (LinearMap.toMatrix (canonicalLatticeBasis L₁) (canonicalLatticeBasis L₂) f.rationalRep)

theorem homRank_def [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] (f : Complex.ComplexTorusHom L₁ L₂) :
    homRank f =
      matrixRank (LinearMap.toMatrix (canonicalLatticeBasis L₁) (canonicalLatticeBasis L₂)
        f.rationalRep) := by rfl

/-- The $k$-th **invariant factor** $d_k(f)$ of a homomorphism $f : V_1 / L_1 \to V_2 / L_2$ of
complex tori ($1 \le k \le r$, and $0$ for $k = 0$ or $k > r$). -/
noncomputable def homInvariantFactor [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (k : ℕ) : ℤ :=
  invariantFactor
    (LinearMap.toMatrix (canonicalLatticeBasis L₁) (canonicalLatticeBasis L₂) f.rationalRep) k

theorem homInvariantFactor_def [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (k : ℕ) :
    homInvariantFactor f k =
      invariantFactor (LinearMap.toMatrix (canonicalLatticeBasis L₁) (canonicalLatticeBasis L₂)
        f.rationalRep) k := by rfl

/-- The **type** $(d_1(f), \ldots, d_r(f))$ of a homomorphism $f : V_1 / L_1 \to V_2 / L_2$ of
complex tori, represented as the list of its $r$ positive invariant factors. -/
noncomputable def homType [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) : List ℤ :=
  matrixType
    (LinearMap.toMatrix (canonicalLatticeBasis L₁) (canonicalLatticeBasis L₂) f.rationalRep)

theorem homType_def [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] (f : Complex.ComplexTorusHom L₁ L₂) :
    homType f =
      matrixType (LinearMap.toMatrix (canonicalLatticeBasis L₁) (canonicalLatticeBasis L₂)
        f.rationalRep) := by rfl

/-- Basis-independence of $\delta_k(f)$ across arbitrary $\mathbb{Z}$-bases of $L_1$ and $L_2$. -/
theorem homDetDivisor_eq_detDivisor_toMatrix [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] {n₁ n₂ : ℕ}
    (f : Complex.ComplexTorusHom L₁ L₂)
    (b₁ : Module.Basis (Fin n₁) ℤ L₁) (b₂ : Module.Basis (Fin n₂) ℤ L₂) (k : ℕ) :
    homDetDivisor f k = detDivisor (LinearMap.toMatrix b₁ b₂ f.rationalRep) k := by
  obtain rfl := fin_basis_int_lattice_eq b₁
  obtain rfl := fin_basis_int_lattice_eq b₂
  rw [homDetDivisor_def]
  have heq := areEquivalent_toMatrix_rationalRep f
    (canonicalLatticeBasis L₁) b₁ (canonicalLatticeBasis L₂) b₂
  have hdiv : ∀ j, detDivisor
      (LinearMap.toMatrix (canonicalLatticeBasis L₁) (canonicalLatticeBasis L₂) f.rationalRep) j =
      detDivisor (LinearMap.toMatrix b₁ b₂ f.rationalRep) j :=
    ((areEquivalent_iff_detDivisor_eq_and_type_eq _ _).out 1 2).mp heq
  exact hdiv k

/-- Basis-independence of the type of $f$ across arbitrary $\mathbb{Z}$-bases of $L_1$ and
$L_2$. -/
theorem homType_eq_matrixType_toMatrix [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] {n₁ n₂ : ℕ}
    (f : Complex.ComplexTorusHom L₁ L₂)
    (b₁ : Module.Basis (Fin n₁) ℤ L₁) (b₂ : Module.Basis (Fin n₂) ℤ L₂) :
    homType f = matrixType (LinearMap.toMatrix b₁ b₂ f.rationalRep) := by
  obtain rfl := fin_basis_int_lattice_eq b₁
  obtain rfl := fin_basis_int_lattice_eq b₂
  rw [homType_def]
  have heq := areEquivalent_toMatrix_rationalRep f
    (canonicalLatticeBasis L₁) b₁ (canonicalLatticeBasis L₂) b₂
  exact ((areEquivalent_iff_detDivisor_eq_and_type_eq _ _).out 1 3).mp heq

/-- Basis-independence of the rank of $f$ across arbitrary $\mathbb{Z}$-bases of $L_1$ and
$L_2$. -/
theorem homRank_eq_matrixRank_toMatrix [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] {n₁ n₂ : ℕ}
    (f : Complex.ComplexTorusHom L₁ L₂)
    (b₁ : Module.Basis (Fin n₁) ℤ L₁) (b₂ : Module.Basis (Fin n₂) ℤ L₂) :
    homRank f = matrixRank (LinearMap.toMatrix b₁ b₂ f.rationalRep) := by
  have h := congrArg List.length (homType_eq_matrixType_toMatrix f b₁ b₂)
  rwa [homType_def, matrixType_length, matrixType_length, ← homRank_def] at h

/-- Basis-independence of $d_k(f)$ across arbitrary $\mathbb{Z}$-bases of $L_1$ and $L_2$. -/
theorem homInvariantFactor_eq_invariantFactor_toMatrix [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {n₁ n₂ : ℕ} (f : Complex.ComplexTorusHom L₁ L₂)
    (b₁ : Module.Basis (Fin n₁) ℤ L₁) (b₂ : Module.Basis (Fin n₂) ℤ L₂) (k : ℕ) :
    homInvariantFactor f k = invariantFactor (LinearMap.toMatrix b₁ b₂ f.rationalRep) k := by
  rw [homInvariantFactor_def, invariantFactor_def, invariantFactor_def, ← homRank_def,
    homRank_eq_matrixRank_toMatrix f b₁ b₂, ← homDetDivisor_def, ← homDetDivisor_def,
    homDetDivisor_eq_detDivisor_toMatrix f b₁ b₂ k,
    homDetDivisor_eq_detDivisor_toMatrix f b₁ b₂ (k - 1)]

@[simp]
theorem homDetDivisor_zero [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) : homDetDivisor f 0 = 1 := by
  rw [homDetDivisor_def]; exact Matrix.detDivisor_zero _

theorem homDetDivisor_nonneg [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (k : ℕ) : 0 ≤ homDetDivisor f k := by
  rw [homDetDivisor_def]; exact Matrix.detDivisor_nonneg _ k

theorem homDetDivisor_dvd_succ [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (k : ℕ) :
    homDetDivisor f k ∣ homDetDivisor f (k + 1) := by
  rw [homDetDivisor_def, homDetDivisor_def]; exact lemma_determinantal_divisors_a _ k

@[simp]
theorem homType_length [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) : (homType f).length = homRank f := by
  rw [homType_def, homRank_def, matrixType_length]

@[simp]
theorem homType_getElem [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (k : ℕ) (hk : k < (homType f).length) :
    (homType f)[k] = homInvariantFactor f (k + 1) := by
  have hk' : k < (matrixType (LinearMap.toMatrix (canonicalLatticeBasis L₁)
      (canonicalLatticeBasis L₂) f.rationalRep)).length := by rwa [← homType_def]
  simp only [homType_def, homInvariantFactor_def]
  exact matrixType_getElem _ k hk'

@[simp]
theorem homInvariantFactor_zero [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) : homInvariantFactor f 0 = 0 := by
  rw [homInvariantFactor_def, invariantFactor_zero]

theorem homInvariantFactor_eq_zero_of_homRank_lt [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) {k : ℕ} (hk : homRank f < k) :
    homInvariantFactor f k = 0 := by
  rw [homInvariantFactor_def]; exact invariantFactor_eq_zero_of_rank_lt _ (by rwa [← homRank_def])

theorem homInvariantFactor_pos [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ homRank f) :
    0 < homInvariantFactor f k := by
  rw [homInvariantFactor_def]; exact invariantFactor_pos _ hk1 (by rwa [← homRank_def])

theorem homInvariantFactor_natAbs_pos [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (i : Fin (homRank f)) :
    0 < (homInvariantFactor f (i.1 + 1)).natAbs :=
  Int.natAbs_pos.mpr (homInvariantFactor_pos f (by omega) (by omega)).ne'

theorem homInvariantFactor_natCast_natAbs [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (i : Fin (homRank f)) :
    ((homInvariantFactor f (i.1 + 1)).natAbs : ℤ) = homInvariantFactor f (i.1 + 1) :=
  Int.natAbs_of_nonneg (homInvariantFactor_pos f (by omega) (by omega)).le

theorem homInvariantFactor_dvd_succ [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k + 1 ≤ homRank f) :
    homInvariantFactor f k ∣ homInvariantFactor f (k + 1) := by
  rw [homInvariantFactor_def, homInvariantFactor_def]
  exact invariantFactor_dvd_succ _ hk1 (by rwa [← homRank_def])

theorem homInvariantFactor_dvd_of_le [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i ≤ j)
    (hjr : j ≤ homRank f) : homInvariantFactor f i ∣ homInvariantFactor f j := by
  rw [homInvariantFactor_def, homInvariantFactor_def]
  exact invariantFactor_dvd_of_le _ hi1 hij (by rwa [← homRank_def])

/-- For every $k \in \mathbb{N}$, $\delta_k(f) = \prod_{i=1}^k d_i(f)$. -/
theorem homDetDivisor_eq_prod_homInvariantFactors [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (k : ℕ) :
    homDetDivisor f k = ∏ i : Fin k, homInvariantFactor f (i.1 + 1) := by
  simp_rw [homDetDivisor_def, homInvariantFactor_def]
  exact detDivisor_eq_prod_invariantFactors _ k

theorem homDetDivisor_pos_of_le_homRank [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) {k : ℕ} (hk : k ≤ homRank f) :
    0 < homDetDivisor f k := by
  rw [homDetDivisor_eq_prod_homInvariantFactors]
  exact Finset.prod_pos fun i _ ↦ homInvariantFactor_pos f (by omega) (by have := i.isLt; omega)

theorem homDetDivisor_eq_zero_of_homRank_lt [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) {k : ℕ} (hk : homRank f < k) :
    homDetDivisor f k = 0 := by
  rw [homDetDivisor_def]; exact detDivisor_eq_zero_of_rank_lt _ (by rwa [← homRank_def])

theorem homInvariantFactor_eq_ediv [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) {k : ℕ} (hk1 : 1 ≤ k) (hkr : k ≤ homRank f) :
    homInvariantFactor f k = homDetDivisor f k / homDetDivisor f (k - 1) := by
  rw [homInvariantFactor_def, homDetDivisor_def, homDetDivisor_def]
  exact invariantFactor_eq_ediv _ hk1 (by rwa [← homRank_def])

theorem homRank_le_two_mul_finrank_domain [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) : homRank f ≤ 2 * Module.finrank ℂ V₁ := by
  rw [homRank_def]; exact matrixRank_le_right _

theorem homRank_le_two_mul_finrank_codomain [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) : homRank f ≤ 2 * Module.finrank ℂ V₂ := by
  rw [homRank_def]; exact matrixRank_le_left _

theorem homRank_eq_iff [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) (r : ℕ) :
    homRank f = r ↔ (r = 0 ∨ homDetDivisor f r ≠ 0) ∧ homDetDivisor f (r + 1) = 0 := by
  rw [homRank_def, homDetDivisor_def, homDetDivisor_def, matrixRank_eq_rank_iff]

theorem homType_eq_ofFn [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    homType f = List.ofFn fun i : Fin (homRank f) ↦ homInvariantFactor f (i.1 + 1) := by
  rw [homType_def, matrixType_def]; rfl

/-- If $f = h_2 \circ h \circ h_1$ where $h_1 : T_1 \to T_1'$ and $h_2 : T_2' \to T_2$ are
bijective homomorphisms of complex tori, then $\delta_k(f) = \delta_k(h)$ for every $k$. -/
theorem homDetDivisor_eq_of_isomorphism_comp {V₁' V₂' : Type*}
    [NormedAddCommGroup V₁'] [NormedSpace ℝ V₁'] [NormedSpace ℂ V₁']
    [IsScalarTower ℝ ℂ V₁'] [FiniteDimensional ℝ V₁']
    [NormedAddCommGroup V₂'] [NormedSpace ℝ V₂'] [NormedSpace ℂ V₂']
    [IsScalarTower ℝ ℂ V₂'] [FiniteDimensional ℝ V₂']
    {L₁' : Submodule ℤ V₁'} {L₂' : Submodule ℤ V₂'}
    [DiscreteTopology L₁'] [DiscreteTopology L₂']
    [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] [IsZLattice ℝ L₁'] [IsZLattice ℝ L₂']
    {f : Complex.ComplexTorusHom L₁ L₂} {h : Complex.ComplexTorusHom L₁' L₂'}
    {h₁ : Complex.ComplexTorusHom L₁ L₁'} {h₂ : Complex.ComplexTorusHom L₂' L₂}
    (hh₁ : Bijective h₁) (hh₂ : Bijective h₂) (hcomp : f = h₂.comp (h.comp h₁)) (k : ℕ) :
    homDetDivisor f k = homDetDivisor h k := by
  obtain ⟨hbij₁, hdim₁⟩ := ((Complex.ComplexTorusHom.bijective_iff h₁).out 1 3).mp hh₁
  obtain ⟨hbij₂, hdim₂⟩ := ((Complex.ComplexTorusHom.bijective_iff h₂).out 1 3).mp hh₂
  let b₁ := canonicalLatticeBasis L₁
  let b₂ := canonicalLatticeBasis L₂
  let b₁' : Module.Basis (Fin (2 * Module.finrank ℂ V₁)) ℤ L₁' :=
    (canonicalLatticeBasis L₁').reindex (finCongr (by rw [hdim₁]))
  let b₂' : Module.Basis (Fin (2 * Module.finrank ℂ V₂)) ℤ L₂' :=
    (canonicalLatticeBasis L₂').reindex (finCongr (by rw [hdim₂]))
  let B₁ := linearEquivToGL b₁ b₁' (LinearEquiv.ofBijective h₁.rationalRep hbij₁)
  let B₂ := linearEquivToGL b₂' b₂ (LinearEquiv.ofBijective h₂.rationalRep hbij₂)
  have heqv : AreEquivalent (LinearMap.toMatrix b₁' b₂' h.rationalRep)
      (LinearMap.toMatrix b₁ b₂ f.rationalRep) := by
    rw [areEquivalent_iff]
    refine ⟨B₂, B₁, ?_⟩
    rw [hcomp, Complex.ComplexTorusHom.rationalRep_comp, Complex.ComplexTorusHom.rationalRep_comp,
      LinearMap.toMatrix_comp b₁ b₂' b₂, LinearMap.toMatrix_comp b₁ b₁' b₂', Matrix.mul_assoc]
    rfl
  rw [homDetDivisor_eq_detDivisor_toMatrix f b₁ b₂,
    homDetDivisor_eq_detDivisor_toMatrix h b₁' b₂']
  have hdiv : ∀ j, detDivisor (LinearMap.toMatrix b₁' b₂' h.rationalRep) j =
      detDivisor (LinearMap.toMatrix b₁ b₂ f.rationalRep) j :=
    ((areEquivalent_iff_detDivisor_eq_and_type_eq _ _).out 1 2).mp heqv
  exact (hdiv k).symm

/-- If $f = h_2 \circ h \circ h_1$ where $h_1 : T_1 \to T_1'$ and $h_2 : T_2' \to T_2$ are
bijective homomorphisms of complex tori, then $f$ and $h$ have the same type. -/
theorem homType_eq_of_isomorphism_comp {V₁' V₂' : Type*}
    [NormedAddCommGroup V₁'] [NormedSpace ℝ V₁'] [NormedSpace ℂ V₁']
    [IsScalarTower ℝ ℂ V₁'] [FiniteDimensional ℝ V₁']
    [NormedAddCommGroup V₂'] [NormedSpace ℝ V₂'] [NormedSpace ℂ V₂']
    [IsScalarTower ℝ ℂ V₂'] [FiniteDimensional ℝ V₂']
    {L₁' : Submodule ℤ V₁'} {L₂' : Submodule ℤ V₂'}
    [DiscreteTopology L₁'] [DiscreteTopology L₂']
    [IsZLattice ℝ L₁] [IsZLattice ℝ L₂] [IsZLattice ℝ L₁'] [IsZLattice ℝ L₂']
    {f : Complex.ComplexTorusHom L₁ L₂} {h : Complex.ComplexTorusHom L₁' L₂'}
    {h₁ : Complex.ComplexTorusHom L₁ L₁'} {h₂ : Complex.ComplexTorusHom L₂' L₂}
    (hh₁ : Bijective h₁) (hh₂ : Bijective h₂) (hcomp : f = h₂.comp (h.comp h₁)) :
    homType f = homType h := by
  have hdiv := homDetDivisor_eq_of_isomorphism_comp hh₁ hh₂ hcomp
  have hr : homRank f = homRank h := by
    have h1 := (homRank_eq_iff f (homRank f)).mp rfl
    rw [hdiv, hdiv] at h1
    exact ((homRank_eq_iff h (homRank f)).mpr h1).symm
  refine List.ext_getElem (by simp [hr]) fun k hk₁ hk₂ ↦ ?_
  simp only [homType_getElem]
  have hlt1 : k + 1 ≤ homRank f := by simp only [homType_length] at hk₁; omega
  rw [homInvariantFactor_eq_ediv f (by omega) hlt1,
    homInvariantFactor_eq_ediv h (by omega) (hr ▸ hlt1), hdiv, hdiv]

/-- Starting from any reference $\mathbb{C}$-bases $e_1, e_2$ of $V_1, V_2$ and $\mathbb{Z}$-bases
$\lambda_1, \lambda_2$ of $L_1, L_2$, there exist $B \in \mathrm{GL}_{2g_1}(\mathbb{Z})$,
$B' \in \mathrm{GL}_{2g_2}(\mathbb{Z})$, and transformed $\mathbb{Z}$-bases $b_1, b_2$ with period
matrices $\Pi_1' = \Pi_1 B^{-1}$ and $\Pi_2' = \Pi_2 B'$ in which $[\rho_r(f)]_{b_1, b_2}$ is the
Smith normal form block matrix of $(d_1(f), \ldots, d_r(f))$ and $A \Pi_1' = \Pi_2' R'$. -/
theorem exists_smithNormalForm_bases_with_hurwitz [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Finite ι₂]
    (e₁ : Module.Basis ι₁ ℂ V₁) (e₂ : Module.Basis ι₂ ℂ V₂)
    (lam₁ : Module.Basis (Fin (2 * Module.finrank ℂ V₁)) ℤ L₁)
    (lam₂ : Module.Basis (Fin (2 * Module.finrank ℂ V₂)) ℤ L₂)
    (f : Complex.ComplexTorusHom L₁ L₂) :
    let R' : Matrix (Fin (2 * Module.finrank ℂ V₂)) (Fin (2 * Module.finrank ℂ V₁)) ℤ :=
      smithBlock (fun i : Fin (homRank f) ↦ homInvariantFactor f (i.1 + 1))
    ∃ (B : GL (Fin (2 * Module.finrank ℂ V₁)) ℤ)
      (B' : GL (Fin (2 * Module.finrank ℂ V₂)) ℤ)
      (b₁ : Module.Basis (Fin (2 * Module.finrank ℂ V₁)) ℤ L₁)
      (b₂ : Module.Basis (Fin (2 * Module.finrank ℂ V₂)) ℤ L₂),
      LinearMap.toMatrix lam₁ lam₂ f.rationalRep =
        (B' : Matrix _ _ ℤ) * R' * (B : Matrix _ _ ℤ) ∧
      Complex.periodMatrix e₁ b₁ =
        Complex.periodMatrix e₁ lam₁ * (↑B⁻¹ : Matrix _ _ ℤ).map (Int.castRingHom ℂ) ∧
      Complex.periodMatrix e₂ b₂ =
        Complex.periodMatrix e₂ lam₂ * (B' : Matrix _ _ ℤ).map (Int.castRingHom ℂ) ∧
      LinearMap.toMatrix b₁ b₂ f.rationalRep = R' ∧
      LinearMap.toMatrix e₁ e₂ f.analyticRep * Complex.periodMatrix e₁ b₁ =
        Complex.periodMatrix e₂ b₂ * R'.map (Int.castRingHom ℂ) := by
  intro R'
  have hdiv : ∀ k : ℕ, detDivisor (LinearMap.toMatrix lam₁ lam₂ f.rationalRep) k =
      detDivisor R' k := fun k ↦ by
    rw [← homDetDivisor_eq_detDivisor_toMatrix f lam₁ lam₂ k]
    have hd_pos : ∀ i : Fin (homRank f), 0 < homInvariantFactor f (i.1 + 1) :=
      fun i ↦ homInvariantFactor_pos f (by omega) (by omega)
    have hd_dvd : ∀ i j : Fin (homRank f), i ≤ j →
        homInvariantFactor f (i.1 + 1) ∣ homInvariantFactor f (j.1 + 1) :=
      fun i j hij ↦ homInvariantFactor_dvd_of_le f (by omega)
        (by rw [Fin.le_def] at hij; omega) (by omega)
    by_cases hk : k ≤ homRank f
    · rw [homDetDivisor_eq_prod_homInvariantFactors f k]
      exact (Matrix.detDivisor_rectDiagonal_of_le (homRank_le_two_mul_finrank_codomain f)
        (homRank_le_two_mul_finrank_domain f) hd_pos hd_dvd hk).symm
    · have hlt : homRank f < k := Nat.lt_of_not_le hk
      rw [homDetDivisor_eq_zero_of_homRank_lt f hlt]
      exact (Matrix.detDivisor_rectDiagonal_of_lt hlt _).symm
  have heqv : AreEquivalent (LinearMap.toMatrix lam₁ lam₂ f.rationalRep) R' :=
    ((areEquivalent_iff_detDivisor_eq_and_type_eq
      (LinearMap.toMatrix lam₁ lam₂ f.rationalRep) R').out 2 1).mp hdiv
  rw [areEquivalent_iff] at heqv
  obtain ⟨U₂, U₁, hU⟩ := heqv
  let B : GL (Fin (2 * Module.finrank ℂ V₁)) ℤ := U₁⁻¹
  let B' : GL (Fin (2 * Module.finrank ℂ V₂)) ℤ := U₂⁻¹
  let b₁ := basisOfGL lam₁ U₁
  let b₂ := basisOfGL lam₂ B'
  have hR_eq : LinearMap.toMatrix lam₁ lam₂ f.rationalRep =
      (B' : Matrix _ _ ℤ) * R' * (B : Matrix _ _ ℤ) := by
    rw [hU]
    simp only [B, B', Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.mul_one]
    simp [← Matrix.mul_assoc]
  have hb_mat : LinearMap.toMatrix b₁ b₂ f.rationalRep = R' := by
    rw [toMatrix_change_basis lam₁ b₁ lam₂ b₂ f.rationalRep, basisOfGL_toMatrix,
      toMatrix_basisOfGL]
    simpa [B'] using hU.symm
  refine ⟨B, B', b₁, b₂, hR_eq, periodMatrix_basisOfGL e₁ lam₁ U₁,
    periodMatrix_basisOfGL e₂ lam₂ B', hb_mat, ?_⟩
  simpa [hb_mat] using f.hurwitz_equation e₁ e₂ b₁ b₂

/-- For any homomorphism $f : V_1 / L_1 \to V_2 / L_2$ of complex tori, there exist
$\mathbb{Z}$-bases $b_1$ of $L_1$ and $b_2$ of $L_2$ with respect to which $[\rho_r(f)]$ is in
Smith normal form with diagonal entries $(d_1(f), \ldots, d_r(f))$. -/
theorem exists_smithNormalForm_bases [IsZLattice ℝ L₁] [IsZLattice ℝ L₂]
    (f : Complex.ComplexTorusHom L₁ L₂) :
    ∃ (b₁ : Module.Basis (Fin (2 * Module.finrank ℂ V₁)) ℤ L₁)
      (b₂ : Module.Basis (Fin (2 * Module.finrank ℂ V₂)) ℤ L₂),
      LinearMap.toMatrix b₁ b₂ f.rationalRep =
        smithBlock (fun i : Fin (homRank f) ↦ homInvariantFactor f (i.1 + 1)) := by
  have : FiniteDimensional ℂ V₁ := .of_restrictScalars_finite ℝ ℂ V₁
  have : FiniteDimensional ℂ V₂ := .of_restrictScalars_finite ℝ ℂ V₂
  obtain ⟨_, _, b₁, b₂, -, -, -, hmat, -⟩ :=
    exists_smithNormalForm_bases_with_hurwitz (Module.finBasis ℂ V₁) (Module.finBasis ℂ V₂)
      (canonicalLatticeBasis L₁) (canonicalLatticeBasis L₂) f
  exact ⟨b₁, b₂, hmat⟩

end HomomorphismInvariants

end Papers.arxiv_2608_28655
