module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oksana Bezushchak, "Lie and Jordan
   Isomorphisms of Algebras of Triangular Matrices over Associative Rings", arXiv:2607.06418,
   https://arxiv.org/abs/2607.06418v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06418.StandardMaps

/-!
# Examples of Isomorphisms and Converse Constructions (`arXiv:2607.06418`, §2)

Formalizes the four families of standard transformations of $T(R)$ in Section 2 of
`arXiv:2607.06418` (Examples 1–4), constructs the combined Lie isomorphism
$\widehat{g}_1 \widehat{g}_2 (\widetilde{\psi}_1 - \widetilde{\psi}_2)$ on
$T(R)^{(-)} / (\Phi \cdot I_R)$ and Jordan isomorphism
$\widehat{g}_1 \widehat{g}_2 (\widetilde{\psi}_1 + \widetilde{\psi}_2)$ on $T(R)$ establishing the
converse directions of Theorems 1 and 2, and instantiates all hypotheses jointly on a nontrivial
noncommutative matrix ring with proper central idempotent.

## Main declarations

- `Papers.arxiv_2607_06418.liftAlgEquiv`: Example 1 isomorphism
  $\widetilde{\psi} : T(R) \simeqₐ[\Phi] T(S)$ induced by $\psi : R \simeqₐ[\Phi] S$.
- `Papers.arxiv_2607_06418.antiTranspose_mul_eq`,
  `Papers.arxiv_2607_06418.antiLiftLieEquiv`,
  `Papers.arxiv_2607_06418.antiLiftJordanHom`: Example 2 anti-isomorphism properties and the
  induced Lie and Jordan isomorphisms from an anti-isomorphism
  $\psi : R \simeqₐ[\Phi] S^{\mathrm{op}}$.
- `Papers.arxiv_2607_06418.example3_unitriangular_aut`,
  `Papers.arxiv_2607_06418.example4_diag_aut`: Examples 3 and 4 inner conjugation automorphisms
  by $UT(n, S)$ and $\mathrm{Diag}(S^\times)$.
- `Papers.arxiv_2607_06418.lieEquivOfStandardData`,
  `Papers.arxiv_2607_06418.jordanEquivOfStandardData`: combined converse constructions for
  Theorems 1 and 2.
- `Papers.arxiv_2607_06418.nonvacuity_witness_nontrivial`: joint instantiation of all hypotheses
  with nontrivial idempotent $h = (1, 0) \in \mathbb{Z} \times \mathbb{Z}$ and noncommutative
  corner algebras.

## Source correspondence

Corresponds to `Lie_and_Jordan_triang_matrices.tex`
(`arXiv:2607.06418`), Section 2 (Examples 1–4, lines 165–254) and the converse constructions
of Theorems 1 and 2 (lines 258–293).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_06418

open Matrix TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

section Examples

variable {Φ : Type*} [CommRing Φ] {n : ℕ} {R : Type*} [Ring R] [Algebra Φ R]
  {S : Type*} [Ring S] [Algebra Φ S]

/-! ### Example 1: Induced Algebra Isomorphisms -/

/-- Example 1: A $\Phi$-algebra isomorphism $\psi : R \simeqₐ[\Phi] S$ induces entrywise a
$\Phi$-algebra isomorphism $\widetilde{\psi} : T(R) \simeqₐ[\Phi] T(S)$. -/
def liftAlgEquiv (ψ : R ≃ₐ[Φ] S) :
    upperTriangularAlg Φ n R ≃ₐ[Φ] upperTriangularAlg Φ n S where
  toFun := liftAlgHom ψ.toAlgHom
  invFun := liftAlgHom ψ.symm.toAlgHom
  left_inv M := by ext i j; simp
  right_inv N := by ext i j; simp
  map_mul' A B := map_mul (liftAlgHom ψ.toAlgHom) A B
  map_add' A B := map_add (liftAlgHom ψ.toAlgHom) A B
  commutes' c := AlgHom.commutes (liftAlgHom ψ.toAlgHom) c

@[simp]
theorem liftAlgEquiv_apply (ψ : R ≃ₐ[Φ] S) (M : upperTriangularAlg Φ n R) (i j : Fin n) :
    ((liftAlgEquiv ψ M : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i j =
      ψ ((M : Matrix (Fin n) (Fin n) R) i j) := by
  rw [liftAlgEquiv]; rfl

@[simp]
theorem liftAlgEquiv_symm_apply (ψ : R ≃ₐ[Φ] S) (N : upperTriangularAlg Φ n S) (i j : Fin n) :
    (((liftAlgEquiv ψ).symm N : upperTriangularAlg Φ n R) : Matrix (Fin n) (Fin n) R) i j =
      ψ.symm ((N : Matrix (Fin n) (Fin n) S) i j) := by
  rw [liftAlgEquiv]; rfl

/-! ### Example 2: Anti-Isomorphisms and Induced Lie / Jordan Isomorphisms -/

/-- Example 2: `antiTranspose Φ n S` is an anti-isomorphism of $\Phi$-algebras, reversing
multiplication after unwrapping `MulOpposite`. -/
theorem antiTranspose_mul_eq (A B : upperTriangularAlg Φ n S) :
    MulOpposite.unop (antiTranspose Φ n S (A * B)) =
      MulOpposite.unop (antiTranspose Φ n S B) * MulOpposite.unop (antiTranspose Φ n S A) := by
  rw [map_mul, MulOpposite.unop_mul]

/-- Inverse of an anti-isomorphism $\psi : R \simeqₐ[\Phi] S^{\mathrm{op}}$ as an
anti-isomorphism $S \simeqₐ[\Phi] R^{\mathrm{op}}$. -/
def antiAlgEquivSymm (ψ : R ≃ₐ[Φ] Sᵐᵒᵖ) : S ≃ₐ[Φ] Rᵐᵒᵖ where
  toFun s := MulOpposite.op (ψ.symm (MulOpposite.op s))
  invFun r := MulOpposite.unop (ψ (MulOpposite.unop r))
  left_inv s := by simp
  right_inv r := MulOpposite.unop_injective (by simp)
  map_mul' a b := MulOpposite.unop_injective (by simp)
  map_add' a b := MulOpposite.unop_injective (by simp)
  commutes' c := MulOpposite.unop_injective (by
    rw [MulOpposite.unop_op, ← MulOpposite.algebraMap_apply, AlgEquiv.commutes,
      MulOpposite.algebraMap_apply, MulOpposite.unop_op])

@[simp]
theorem antiAlgEquivSymm_apply (ψ : R ≃ₐ[Φ] Sᵐᵒᵖ) (s : S) :
    antiAlgEquivSymm ψ s = MulOpposite.op (ψ.symm (MulOpposite.op s)) := by
  rw [antiAlgEquivSymm]; rfl

/-- View an anti-isomorphism $\psi : R \simeqₐ[\Phi] S^{\mathrm{op}}$ on the unit corner
$1 \cdot R \simeqₐ[\Phi] (1 \cdot S)^{\mathrm{op}}$. -/
def cornerOneAntiEquiv (ψ : R ≃ₐ[Φ] Sᵐᵒᵖ) :
    IdempotentCorner Φ R 1 IsIdempotentElem.one ≃ₐ[Φ]
      (IdempotentCorner Φ S 1 IsIdempotentElem.one)ᵐᵒᵖ where
  toFun x := MulOpposite.op (IdempotentCorner.mk (MulOpposite.unop (ψ x.val)) (by simp))
  invFun y := IdempotentCorner.mk (ψ.symm (MulOpposite.op (MulOpposite.unop y).val)) (by simp)
  left_inv x := by ext; simp
  right_inv y := MulOpposite.unop_injective (by ext; simp)
  map_mul' x y := MulOpposite.unop_injective (by ext; simp)
  map_add' x y := MulOpposite.unop_injective (by ext; simp)
  commutes' c := MulOpposite.unop_injective (by
    ext
    simp only [MulOpposite.unop_op, IdempotentCorner.val_mk, IdempotentCorner.val_algebraMap,
      MulOpposite.algebraMap_apply, Algebra.smul_def, map_one, mul_one]
    rw [AlgEquiv.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op])

@[simp]
theorem cornerOneAntiEquiv_apply (ψ : R ≃ₐ[Φ] Sᵐᵒᵖ)
    (x : IdempotentCorner Φ R 1 IsIdempotentElem.one) :
    (MulOpposite.unop (cornerOneAntiEquiv ψ x)).val = MulOpposite.unop (ψ x.val) := by
  rw [cornerOneAntiEquiv]; rfl

private theorem liftAntiCornerAlgHom_one_inv (ψ : R ≃ₐ[Φ] Sᵐᵒᵖ)
    (M : upperTriangularAlg Φ n R) :
    liftAntiCornerAlgHom (cornerOneAntiEquiv (antiAlgEquivSymm ψ)).toAlgHom
        (liftAntiCornerAlgHom (cornerOneAntiEquiv ψ).toAlgHom M) = M := by
  ext i j
  simp [IdempotentCorner.val_proj]

/-- Example 2 (Lie isomorphism): An anti-isomorphism $\psi : R \simeqₐ[\Phi] S^{\mathrm{op}}$
induces via $-\widetilde{\psi}$ (for $h = 1$) a $\Phi$-Lie algebra isomorphism
$T(R)^{(-)} \simeqₗ⁅\Phi⁆ T(S)^{(-)}$. -/
def antiLiftLieEquiv (ψ : R ≃ₐ[Φ] Sᵐᵒᵖ) :
    upperTriangularAlg Φ n R ≃ₗ⁅Φ⁆ upperTriangularAlg Φ n S where
  toFun M := -liftAntiCornerAlgHom (cornerOneAntiEquiv ψ).toAlgHom M
  invFun N := -liftAntiCornerAlgHom (cornerOneAntiEquiv (antiAlgEquivSymm ψ)).toAlgHom N
  left_inv M := by
    dsimp only
    rw [map_neg, neg_neg, liftAntiCornerAlgHom_one_inv]
  right_inv N := by
    dsimp only
    have h := liftAntiCornerAlgHom_one_inv (n := n) (antiAlgEquivSymm ψ) N
    have hsymm : antiAlgEquivSymm (antiAlgEquivSymm ψ) = ψ := by ext r; rfl
    rw [hsymm] at h
    rw [map_neg, neg_neg, h]
  map_add' A B := by simp [add_comm]
  map_smul' c M := by simp
  map_lie' {A B} := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, liftAntiCornerAlgHom_mul,
      liftAntiCornerAlgHom_mul]
    simp only [neg_sub, neg_mul, mul_neg, neg_neg]

@[simp]
theorem antiLiftLieEquiv_apply (ψ : R ≃ₐ[Φ] Sᵐᵒᵖ) (M : upperTriangularAlg Φ n R) :
    antiLiftLieEquiv (Φ := Φ) (n := n) ψ M =
      -liftAntiCornerAlgHom (cornerOneAntiEquiv ψ).toAlgHom M := by
  rw [antiLiftLieEquiv]; rfl

/-- Example 2 (underlying equivalence): An anti-isomorphism
$\psi : R \simeqₐ[\Phi] S^{\mathrm{op}}$ induces a bijection $T(R) \simeq T(S)$ via
$\widetilde{\psi}$ (at $h = 1$). -/
def antiLiftEquiv (ψ : R ≃ₐ[Φ] Sᵐᵒᵖ) :
    upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S where
  toFun := liftAntiCornerAlgHom (cornerOneAntiEquiv ψ).toAlgHom
  invFun := liftAntiCornerAlgHom (cornerOneAntiEquiv (antiAlgEquivSymm ψ)).toAlgHom
  left_inv := liftAntiCornerAlgHom_one_inv ψ
  right_inv N := by
    have h := liftAntiCornerAlgHom_one_inv (n := n) (antiAlgEquivSymm ψ) N
    have hsymm : antiAlgEquivSymm (antiAlgEquivSymm ψ) = ψ := by ext r; rfl
    rwa [hsymm] at h

@[simp]
theorem antiLiftEquiv_apply (ψ : R ≃ₐ[Φ] Sᵐᵒᵖ) (M : upperTriangularAlg Φ n R) :
    antiLiftEquiv (Φ := Φ) (n := n) ψ M =
      liftAntiCornerAlgHom (cornerOneAntiEquiv ψ).toAlgHom M := by
  rw [antiLiftEquiv]; rfl

/-- Example 2 (Jordan homomorphism): The induced map $\widetilde{\psi}$ of an anti-isomorphism
$\psi : R \simeqₐ[\Phi] S^{\mathrm{op}}$ is a Jordan isomorphism of $T(R)$ onto $T(S)$. -/
theorem antiLiftJordanHom (ψ : R ≃ₐ[Φ] Sᵐᵒᵖ) :
    IsJordanHom Φ (antiLiftEquiv (Φ := Φ) (n := n) ψ) := by
  have h : (antiLiftEquiv (Φ := Φ) (n := n) ψ :
      upperTriangularAlg Φ n R → upperTriangularAlg Φ n S) =
      ⇑(liftAntiCornerAlgHom (cornerOneAntiEquiv ψ).toAlgHom) := by
    ext M
    rw [antiLiftEquiv_apply]
  rw [h]
  exact IsJordanHom.ofAntiLinear
    (f := liftAntiCornerAlgHom (cornerOneAntiEquiv ψ).toAlgHom) (liftAntiCornerAlgHom_mul _)

/-! ### Examples 3 & 4: Inner Conjugation Automorphisms -/

/-- Example 3: Conjugation by an upper unitriangular matrix $g \in UT(n, S)$ defines a
$\Phi$-algebra automorphism $\widehat{g} : T(S) \simeqₐ[\Phi] T(S)$. -/
def example3_unitriangular_aut (g : TauCeti.upperUnitriangularGroup (Fin n) S) :
    upperTriangularAlg Φ n S ≃ₐ[Φ] upperTriangularAlg Φ n S :=
  conjUnitriangular g

@[simp]
theorem example3_unitriangular_aut_apply (g : TauCeti.upperUnitriangularGroup (Fin n) S)
    (M : upperTriangularAlg Φ n S) :
    (example3_unitriangular_aut (Φ := Φ) g M : Matrix (Fin n) (Fin n) S) =
      ((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) * (M : Matrix (Fin n) (Fin n) S) *
        (((g⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) S) : GL (Fin n) S) :
          Matrix (Fin n) (Fin n) S) := by
  rw [example3_unitriangular_aut]; rfl

/-- Example 4: Conjugation by an invertible diagonal matrix
$g = \mathrm{diag}(u_1, \dots, u_n) \in \mathrm{Diag}(S^\times)$ defines a
$\Phi$-algebra automorphism $\widehat{g} : T(S) \simeqₐ[\Phi] T(S)$. -/
def example4_diag_aut (u : Fin n → Sˣ) :
    upperTriangularAlg Φ n S ≃ₐ[Φ] upperTriangularAlg Φ n S :=
  conjDiagUnits u

@[simp]
theorem example4_diag_aut_apply (u : Fin n → Sˣ) (M : upperTriangularAlg Φ n S) :
    (example4_diag_aut (Φ := Φ) u M : Matrix (Fin n) (Fin n) S) =
      ((TauCeti.diagGL u : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
        (M : Matrix (Fin n) (Fin n) S) *
        (((TauCeti.diagGL u)⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) := by
  rw [example4_diag_aut]; rfl

/-! ### Combined Converse Constructions for Theorems 1 and 2 -/

private theorem liftCornerAlgHom_entry_h {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh →ₐ[Φ] IdempotentCorner Φ S h hh)
    (M : upperTriangularAlg Φ n R) (i j : Fin n) :
    algebraMap Φ S h *
        ((liftCornerAlgHom ψ₁ M : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i j =
      ((liftCornerAlgHom ψ₁ M : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i j :=
  (ψ₁ (IdempotentCorner.proj (hh := hh) ((M : Matrix (Fin n) (Fin n) R) i j))).mul_val

private theorem liftAntiCornerAlgHom_entry_one_sub {h : Φ} {hh : IsIdempotentElem h}
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub →ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (M : upperTriangularAlg Φ n R) (i j : Fin n) :
    algebraMap Φ S (1 - h) *
        ((liftAntiCornerAlgHom ψ₂ M : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i j =
      ((liftAntiCornerAlgHom ψ₂ M : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i j :=
  (MulOpposite.unop (ψ₂ (IdempotentCorner.proj (hh := hh.one_sub)
    ((M : Matrix (Fin n) (Fin n) R) j.rev i.rev)))).mul_val

private theorem liftCornerAlgHom_mul_liftAntiCornerAlgHom {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh →ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub →ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (A B : upperTriangularAlg Φ n R) :
    liftCornerAlgHom ψ₁ A * liftAntiCornerAlgHom ψ₂ B = 0 := by
  have horth : algebraMap Φ S h * algebraMap Φ S (1 - h) = 0 := by
    rw [← map_mul, mul_sub, mul_one, hh.eq, sub_self, map_zero]
  ext i j
  rw [Subalgebra.coe_mul, Matrix.mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← liftCornerAlgHom_entry_h (hh := hh) ψ₁ A i k,
    ← liftAntiCornerAlgHom_entry_one_sub (hh := hh) ψ₂ B k j]
  set a := ((liftCornerAlgHom ψ₁ A : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i k
  set b := ((liftAntiCornerAlgHom ψ₂ B : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) k j
  calc
    algebraMap Φ S h * a * (algebraMap Φ S (1 - h) * b)
        = algebraMap Φ S h * (a * algebraMap Φ S (1 - h)) * b := by simp only [mul_assoc]
    _ = algebraMap Φ S h * (algebraMap Φ S (1 - h) * a) * b := by rw [Algebra.commutes (1 - h) a]
    _ = (algebraMap Φ S h * algebraMap Φ S (1 - h)) * (a * b) := by simp only [mul_assoc]
    _ = 0 := by rw [horth, zero_mul]

private theorem liftAntiCornerAlgHom_mul_liftCornerAlgHom {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh →ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub →ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (A B : upperTriangularAlg Φ n R) :
    liftAntiCornerAlgHom ψ₂ A * liftCornerAlgHom ψ₁ B = 0 := by
  have horth : algebraMap Φ S (1 - h) * algebraMap Φ S h = 0 := by
    rw [← map_mul, sub_mul, one_mul, hh.eq, sub_self, map_zero]
  ext i j
  rw [Subalgebra.coe_mul, Matrix.mul_apply, ZeroMemClass.coe_zero, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [← liftAntiCornerAlgHom_entry_one_sub (hh := hh) ψ₂ A i k,
    ← liftCornerAlgHom_entry_h (hh := hh) ψ₁ B k j]
  set a := ((liftAntiCornerAlgHom ψ₂ A : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i k
  set b := ((liftCornerAlgHom ψ₁ B : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) k j
  calc
    algebraMap Φ S (1 - h) * a * (algebraMap Φ S h * b)
        = algebraMap Φ S (1 - h) * (a * algebraMap Φ S h) * b := by simp only [mul_assoc]
    _ = algebraMap Φ S (1 - h) * (algebraMap Φ S h * a) * b := by rw [Algebra.commutes h a]
    _ = (algebraMap Φ S (1 - h) * algebraMap Φ S h) * (a * b) := by simp only [mul_assoc]
    _ = 0 := by rw [horth, zero_mul]

private theorem corner_peirce_cross_one {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (x : upperTriangularAlg Φ n R) :
    liftCornerAlgHom ψ₁.symm.toAlgHom (liftAntiCornerAlgHom ψ₂.toAlgHom x) = 0 := by
  have horth : algebraMap Φ S h * algebraMap Φ S (1 - h) = 0 := by
    rw [← map_mul, mul_sub, mul_one, hh.eq, sub_self, map_zero]
  ext i j
  have hproj : IdempotentCorner.proj (hh := hh)
      (((liftAntiCornerAlgHom ψ₂.toAlgHom x : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) i j) = 0 := by
    ext
    rw [IdempotentCorner.val_proj,
      ← liftAntiCornerAlgHom_entry_one_sub (hh := hh) ψ₂.toAlgHom x i j,
      ← mul_assoc, horth, zero_mul, IdempotentCorner.val_zero]
  rw [liftCornerAlgHom_apply, hproj, map_zero, IdempotentCorner.val_zero,
    ZeroMemClass.coe_zero, Matrix.zero_apply]

private theorem corner_peirce_cross_two {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (x : upperTriangularAlg Φ n R) :
    liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom (liftCornerAlgHom ψ₁.toAlgHom x) = 0 := by
  have horth : algebraMap Φ S (1 - h) * algebraMap Φ S h = 0 := by
    rw [← map_mul, sub_mul, one_mul, hh.eq, sub_self, map_zero]
  ext i j
  have hproj : IdempotentCorner.proj (hh := hh.one_sub)
      (((liftCornerAlgHom ψ₁.toAlgHom x : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) j.rev i.rev) = 0 := by
    ext
    rw [IdempotentCorner.val_proj, ← liftCornerAlgHom_entry_h (hh := hh) ψ₁.toAlgHom x j.rev i.rev,
      ← mul_assoc, horth, zero_mul, IdempotentCorner.val_zero]
  rw [liftAntiCornerAlgHom_apply, hproj, map_zero, MulOpposite.unop_zero,
    IdempotentCorner.val_zero, ZeroMemClass.coe_zero, Matrix.zero_apply]

private theorem corner_peirce_reconstruct {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (x : upperTriangularAlg Φ n R) :
    liftCornerAlgHom ψ₁.symm.toAlgHom (liftCornerAlgHom ψ₁.toAlgHom x) +
      liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom
        (liftAntiCornerAlgHom ψ₂.toAlgHom x) = x := by
  ext i j
  rw [Subalgebra.coe_add, Matrix.add_apply, liftCornerAlgHom_apply, liftAntiCornerAlgHom_apply]
  have h1 : ψ₁.symm.toAlgHom (IdempotentCorner.proj (hh := hh)
      (((liftCornerAlgHom ψ₁.toAlgHom x : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) i j)) =
      IdempotentCorner.proj (hh := hh) ((x : Matrix (Fin n) (Fin n) R) i j) := by
    rw [liftCornerAlgHom_apply, IdempotentCorner.proj_val]
    exact ψ₁.symm_apply_apply _
  have h2 : (antiAlgEquivSymm ψ₂).toAlgHom (IdempotentCorner.proj (hh := hh.one_sub)
      (((liftAntiCornerAlgHom ψ₂.toAlgHom x : upperTriangularAlg Φ n S) :
        Matrix (Fin n) (Fin n) S) j.rev i.rev)) =
      MulOpposite.op (IdempotentCorner.proj (hh := hh.one_sub)
        ((x : Matrix (Fin n) (Fin n) R) i j)) := by
    rw [liftAntiCornerAlgHom_apply, IdempotentCorner.proj_val]
    simp [antiAlgEquivSymm_apply]
  rw [h1, h2, MulOpposite.unop_op]
  exact IdempotentCorner.peirce_decomp ((x : Matrix (Fin n) (Fin n) R) i j)

private theorem corner_combo_lie {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh →ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub →ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (x y : upperTriangularAlg Φ n R) :
    liftCornerAlgHom ψ₁ ⁅x, y⁆ - liftAntiCornerAlgHom ψ₂ ⁅x, y⁆ =
      ⁅liftCornerAlgHom ψ₁ x - liftAntiCornerAlgHom ψ₂ x,
        liftCornerAlgHom ψ₁ y - liftAntiCornerAlgHom ψ₂ y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul, map_sub, liftAntiCornerAlgHom_mul,
    liftAntiCornerAlgHom_mul, sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub,
    liftCornerAlgHom_mul_liftAntiCornerAlgHom (hh := hh),
    liftAntiCornerAlgHom_mul_liftCornerAlgHom (hh := hh),
    liftCornerAlgHom_mul_liftAntiCornerAlgHom (hh := hh),
    liftAntiCornerAlgHom_mul_liftCornerAlgHom (hh := hh),
    sub_zero, zero_sub, sub_zero, zero_sub, sub_neg_eq_add, sub_neg_eq_add]
  simp only [sub_eq_add_neg]
  abel

private theorem corner_combo_mem_scalarCenter {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh →ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub →ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    {x : upperTriangularAlg Φ n R} (hx : x ∈ scalarCenterIdeal Φ n R) :
    liftCornerAlgHom ψ₁ x - liftAntiCornerAlgHom ψ₂ x ∈ scalarCenterIdeal Φ n S := by
  rcases hx with ⟨c, rfl⟩
  refine ⟨(2 * h - 1) * c, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have hproj1 : IdempotentCorner.proj (hh := hh)
        (((algebraMap Φ (upperTriangularAlg Φ n R) c : upperTriangularAlg Φ n R) :
          Matrix (Fin n) (Fin n) R) i i) =
        algebraMap Φ (IdempotentCorner Φ R h hh) c := by
      ext; simp [IdempotentCorner.val_proj, Algebra.algebraMap_eq_smul_one]
    have hproj2 : IdempotentCorner.proj (hh := hh.one_sub)
        (((algebraMap Φ (upperTriangularAlg Φ n R) c : upperTriangularAlg Φ n R) :
          Matrix (Fin n) (Fin n) R) i.rev i.rev) =
        algebraMap Φ (IdempotentCorner Φ R (1 - h) hh.one_sub) c := by
      ext; simp [IdempotentCorner.val_proj, Algebra.algebraMap_eq_smul_one]
    simp only [Subalgebra.coe_sub, Matrix.sub_apply, liftCornerAlgHom_apply,
      liftAntiCornerAlgHom_apply, hproj1, hproj2, AlgHom.commutes]
    have h1 : (algebraMap Φ (IdempotentCorner Φ S h hh) c).val = algebraMap Φ S (h * c) := by
      rw [IdempotentCorner.val_algebraMap, Algebra.smul_def, ← map_mul, mul_comm]
    have h2 : (MulOpposite.unop
        (algebraMap Φ (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ c)).val =
        algebraMap Φ S ((1 - h) * c) := by
      rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op, IdempotentCorner.val_algebraMap,
        Algebra.smul_def, ← map_mul, mul_comm]
    rw [h1, h2, ← map_sub]
    have hsc : h * c - (1 - h) * c = (2 * h - 1) * c := by ring
    rw [hsc]
    simp [Algebra.algebraMap_eq_smul_one]
  · have hrev : j.rev ≠ i.rev := fun h ↦ hij (Fin.rev_injective h).symm
    have h0a : IdempotentCorner.proj (hh := hh) (0 : R) = 0 := by ext; simp
    have h0b : IdempotentCorner.proj (hh := hh.one_sub) (0 : R) = 0 := by ext; simp
    simp [Algebra.algebraMap_eq_smul_one, hij, hrev, h0a, h0b]

private def forwardLieLift {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh →ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub →ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ) :
    upperTriangularAlg Φ n R →ₗ⁅Φ⁆ upperTriangularAlg Φ n S where
  toFun x := conjUnitriangular g₁ (conjDiagUnits g₂
    (liftCornerAlgHom ψ₁ x - liftAntiCornerAlgHom ψ₂ x))
  map_add' x y := by
    rw [← map_add (conjUnitriangular g₁), ← map_add (conjDiagUnits g₂)]
    simp only [map_add, sub_add_sub_comm]
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul (conjUnitriangular g₁), ← map_smul (conjDiagUnits g₂)]
    simp only [map_smul, smul_sub]
  map_lie' {x y} := by
    rw [corner_combo_lie (hh := hh), Ring.lie_def, Ring.lie_def]
    simp only [map_sub, map_mul]

private def backwardLieLift {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ) :
    upperTriangularAlg Φ n S →ₗ⁅Φ⁆ upperTriangularAlg Φ n R where
  toFun y :=
    let y' := (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm y)
    liftCornerAlgHom ψ₁.symm.toAlgHom y' -
      liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom y'
  map_add' x y := by
    dsimp only
    simp only [map_add]
    rw [sub_add_sub_comm]
  map_smul' c x := by
    dsimp only
    simp only [map_smul]
    rw [smul_sub]
    simp only [RingHom.id_apply]
  map_lie' {x y} := by
    dsimp only
    have hconj : (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm ⁅x, y⁆) =
        ⁅(conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm x),
          (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm y)⁆ := by
      rw [Ring.lie_def, Ring.lie_def]
      simp only [map_sub, map_mul]
    rw [hconj, corner_combo_lie (hh := hh)]

private theorem forwardLieLift_mem_scalarCenter {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh →ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub →ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ)
    {x : upperTriangularAlg Φ n R} (hx : x ∈ scalarCenterIdeal Φ n R) :
    forwardLieLift ψ₁ ψ₂ g₁ g₂ x ∈ scalarCenterIdeal Φ n S := by
  rcases corner_combo_mem_scalarCenter (hh := hh) ψ₁ ψ₂ hx with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  change algebraMap Φ (upperTriangularAlg Φ n S) d =
    conjUnitriangular g₁ (conjDiagUnits g₂
      (liftCornerAlgHom ψ₁ x - liftAntiCornerAlgHom ψ₂ x))
  rw [← hd, AlgEquiv.commutes, AlgEquiv.commutes]

private theorem backwardLieLift_mem_scalarCenter {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ)
    {y : upperTriangularAlg Φ n S} (hy : y ∈ scalarCenterIdeal Φ n S) :
    backwardLieLift ψ₁ ψ₂ g₁ g₂ y ∈ scalarCenterIdeal Φ n R := by
  rcases hy with ⟨c, rfl⟩
  have hconj : (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm
      (algebraMap Φ (upperTriangularAlg Φ n S) c)) =
      algebraMap Φ (upperTriangularAlg Φ n S) c := by
    rw [AlgEquiv.commutes, AlgEquiv.commutes]
  rcases corner_combo_mem_scalarCenter (hh := hh) ψ₁.symm.toAlgHom
    (antiAlgEquivSymm ψ₂).toAlgHom ⟨c, rfl⟩ with ⟨d, hd⟩
  refine ⟨d, ?_⟩
  change algebraMap Φ (upperTriangularAlg Φ n R) d =
    liftCornerAlgHom ψ₁.symm.toAlgHom ((conjDiagUnits g₂).symm
        ((conjUnitriangular g₁).symm (algebraMap Φ (upperTriangularAlg Φ n S) c))) -
      liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom ((conjDiagUnits g₂).symm
        ((conjUnitriangular g₁).symm (algebraMap Φ (upperTriangularAlg Φ n S) c)))
  rw [hconj, hd]

private theorem backwardLieLift_forwardLieLift {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ)
    (a : upperTriangularAlg Φ n R) :
    backwardLieLift ψ₁ ψ₂ g₁ g₂ (forwardLieLift ψ₁.toAlgHom ψ₂.toAlgHom g₁ g₂ a) = a := by
  have h1 : (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm
      (conjUnitriangular g₁ (conjDiagUnits g₂
        (liftCornerAlgHom ψ₁.toAlgHom a - liftAntiCornerAlgHom ψ₂.toAlgHom a)))) =
      liftCornerAlgHom ψ₁.toAlgHom a - liftAntiCornerAlgHom ψ₂.toAlgHom a := by
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  change liftCornerAlgHom ψ₁.symm.toAlgHom
      ((conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm
        (conjUnitriangular g₁ (conjDiagUnits g₂
          (liftCornerAlgHom ψ₁.toAlgHom a - liftAntiCornerAlgHom ψ₂.toAlgHom a))))) -
    liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom
      ((conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm
        (conjUnitriangular g₁ (conjDiagUnits g₂
          (liftCornerAlgHom ψ₁.toAlgHom a - liftAntiCornerAlgHom ψ₂.toAlgHom a))))) = a
  rw [h1, map_sub, map_sub, corner_peirce_cross_one, corner_peirce_cross_two,
    sub_zero, zero_sub, sub_neg_eq_add]
  exact corner_peirce_reconstruct ψ₁ ψ₂ a

private theorem forwardLieLift_backwardLieLift {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ)
    (b : upperTriangularAlg Φ n S) :
    forwardLieLift ψ₁.toAlgHom ψ₂.toAlgHom g₁ g₂ (backwardLieLift ψ₁ ψ₂ g₁ g₂ b) = b := by
  have hsymm : antiAlgEquivSymm (antiAlgEquivSymm ψ₂) = ψ₂ := by ext r; rfl
  let b' := (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm b)
  have hrec := corner_peirce_reconstruct ψ₁.symm (antiAlgEquivSymm ψ₂) b'
  rw [hsymm, AlgEquiv.symm_symm] at hrec
  have hcross1 := corner_peirce_cross_one ψ₁.symm (antiAlgEquivSymm ψ₂) b'
  have hcross2 := corner_peirce_cross_two ψ₁.symm (antiAlgEquivSymm ψ₂) b'
  rw [AlgEquiv.symm_symm] at hcross1
  rw [hsymm] at hcross2
  have hlin : liftCornerAlgHom ψ₁.toAlgHom
        (liftCornerAlgHom ψ₁.symm.toAlgHom b' -
          liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom b') -
      liftAntiCornerAlgHom ψ₂.toAlgHom
        (liftCornerAlgHom ψ₁.symm.toAlgHom b' -
          liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom b') = b' := by
    rw [map_sub, map_sub, hcross1, hcross2, sub_zero, zero_sub, sub_neg_eq_add, hrec]
  change conjUnitriangular g₁ (conjDiagUnits g₂
    (liftCornerAlgHom ψ₁.toAlgHom
        (liftCornerAlgHom ψ₁.symm.toAlgHom b' -
          liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom b') -
      liftAntiCornerAlgHom ψ₂.toAlgHom
        (liftCornerAlgHom ψ₁.symm.toAlgHom b' -
          liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom b'))) = b
  rw [hlin, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- Converse to Theorem 1: Standard data `(h, ψ₁, ψ₂, g₁, g₂)` determines a $\Phi$-Lie algebra
isomorphism $T(R)^{(-)} / (\Phi \cdot I_R) \simeqₗ⁅\Phi⁆ T(S)^{(-)} / (\Phi \cdot I_S)$ lifting
to $\widehat{g}_1 \widehat{g}_2 (\widetilde{\psi}_1 - \widetilde{\psi}_2)$. -/
def lieEquivOfStandardData {h : Φ} (hh : IsIdempotentElem h)
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ) :
    LieQuotient Φ n R ≃ₗ⁅Φ⁆ LieQuotient Φ n S where
  toFun :=
    Submodule.mapQ (scalarCenterIdeal Φ n R).toSubmodule (scalarCenterIdeal Φ n S).toSubmodule
      (forwardLieLift ψ₁.toAlgHom ψ₂.toAlgHom g₁ g₂).toLinearMap
      (fun _ hx ↦ forwardLieLift_mem_scalarCenter (hh := hh) ψ₁.toAlgHom ψ₂.toAlgHom g₁ g₂ hx)
  invFun :=
    Submodule.mapQ (scalarCenterIdeal Φ n S).toSubmodule (scalarCenterIdeal Φ n R).toSubmodule
      (backwardLieLift ψ₁ ψ₂ g₁ g₂).toLinearMap
      (fun _ hy ↦ backwardLieLift_mem_scalarCenter (hh := hh) ψ₁ ψ₂ g₁ g₂ hy)
  map_add' x y :=
    Quotient.inductionOn₂' x y fun a b ↦
      congrArg LieSubmodule.Quotient.mk
        ((forwardLieLift ψ₁.toAlgHom ψ₂.toAlgHom g₁ g₂).map_add a b)
  map_smul' c x :=
    Quotient.inductionOn' x fun a ↦
      congrArg LieSubmodule.Quotient.mk
        ((forwardLieLift ψ₁.toAlgHom ψ₂.toAlgHom g₁ g₂).map_smul c a)
  left_inv x :=
    Quotient.inductionOn' x fun a ↦
      congrArg LieSubmodule.Quotient.mk
        (backwardLieLift_forwardLieLift (Φ := Φ) (n := n) (hh := hh) ψ₁ ψ₂ g₁ g₂ a)
  right_inv y :=
    Quotient.inductionOn' y fun b ↦
      congrArg LieSubmodule.Quotient.mk
        (forwardLieLift_backwardLieLift (Φ := Φ) (n := n) (hh := hh) ψ₁ ψ₂ g₁ g₂ b)
  map_lie' {x y} :=
    Quotient.inductionOn₂' x y fun a b ↦
      congrArg LieSubmodule.Quotient.mk
        ((forwardLieLift ψ₁.toAlgHom ψ₂.toAlgHom g₁ g₂).map_lie a b)

/-- `lieEquivOfStandardData` lifts to
$x \mapsto \widehat{g}_1(\widehat{g}_2(\widetilde{\psi}_1(x) - \widetilde{\psi}_2(x)))$. -/
theorem lieEquivOfStandardData_mkLie {h : Φ} (hh : IsIdempotentElem h)
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ)
    (x : upperTriangularAlg Φ n R) :
    lieEquivOfStandardData hh ψ₁ ψ₂ g₁ g₂ (mkLie x) =
      mkLie (conjUnitriangular g₁ (conjDiagUnits g₂
        (liftCornerAlgHom ψ₁.toAlgHom x - liftAntiCornerAlgHom ψ₂.toAlgHom x))) := by
  rw [lieEquivOfStandardData]; rfl

private theorem jordanEquiv_left_inv {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ)
    (x : upperTriangularAlg Φ n R) :
    (let y := conjUnitriangular g₁ (conjDiagUnits g₂
        (liftCornerAlgHom ψ₁.toAlgHom x + liftAntiCornerAlgHom ψ₂.toAlgHom x))
      let y' := (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm y)
      liftCornerAlgHom ψ₁.symm.toAlgHom y' +
        liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom y') = x := by
  have h1 : (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm
      (conjUnitriangular g₁ (conjDiagUnits g₂
        (liftCornerAlgHom ψ₁.toAlgHom x + liftAntiCornerAlgHom ψ₂.toAlgHom x)))) =
      liftCornerAlgHom ψ₁.toAlgHom x + liftAntiCornerAlgHom ψ₂.toAlgHom x := by
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply]
  dsimp only
  rw [h1, map_add, map_add, corner_peirce_cross_one, corner_peirce_cross_two,
    add_zero, zero_add]
  exact corner_peirce_reconstruct ψ₁ ψ₂ x

private theorem jordanEquiv_right_inv {h : Φ} {hh : IsIdempotentElem h}
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ)
    (y : upperTriangularAlg Φ n S) :
    conjUnitriangular g₁ (conjDiagUnits g₂
      (liftCornerAlgHom ψ₁.toAlgHom
          (let y' := (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm y)
           liftCornerAlgHom ψ₁.symm.toAlgHom y' +
             liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom y') +
        liftAntiCornerAlgHom ψ₂.toAlgHom
          (let y' := (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm y)
           liftCornerAlgHom ψ₁.symm.toAlgHom y' +
             liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom y'))) = y := by
  have hsymm : antiAlgEquivSymm (antiAlgEquivSymm ψ₂) = ψ₂ := by ext r; rfl
  let y' := (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm y)
  have hrec := corner_peirce_reconstruct ψ₁.symm (antiAlgEquivSymm ψ₂) y'
  rw [hsymm, AlgEquiv.symm_symm] at hrec
  have hcross1 := corner_peirce_cross_one ψ₁.symm (antiAlgEquivSymm ψ₂) y'
  have hcross2 := corner_peirce_cross_two ψ₁.symm (antiAlgEquivSymm ψ₂) y'
  rw [AlgEquiv.symm_symm] at hcross1
  rw [hsymm] at hcross2
  have hlin : liftCornerAlgHom ψ₁.toAlgHom
        (liftCornerAlgHom ψ₁.symm.toAlgHom y' +
          liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom y') +
      liftAntiCornerAlgHom ψ₂.toAlgHom
        (liftCornerAlgHom ψ₁.symm.toAlgHom y' +
          liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom y') = y' := by
    rw [map_add, map_add, hcross1, hcross2, add_zero, zero_add, hrec]
  dsimp only
  rw [hlin, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- Converse to Theorem 2 (bijective underlying equivalence): Standard data `(h, ψ₁, ψ₂, g₁, g₂)`
determines a bijection $T(R) \simeq T(S)$ given by
$x \mapsto \widehat{g}_1(\widehat{g}_2(\widetilde{\psi}_1(x) + \widetilde{\psi}_2(x)))$. -/
def jordanEquivOfStandardData {h : Φ} (hh : IsIdempotentElem h)
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ) :
    upperTriangularAlg Φ n R ≃ upperTriangularAlg Φ n S where
  toFun x := conjUnitriangular g₁ (conjDiagUnits g₂
    (liftCornerAlgHom ψ₁.toAlgHom x + liftAntiCornerAlgHom ψ₂.toAlgHom x))
  invFun y :=
    let y' := (conjDiagUnits g₂).symm ((conjUnitriangular g₁).symm y)
    liftCornerAlgHom ψ₁.symm.toAlgHom y' +
      liftAntiCornerAlgHom (antiAlgEquivSymm ψ₂).toAlgHom y'
  left_inv := jordanEquiv_left_inv (Φ := Φ) (n := n) ψ₁ ψ₂ g₁ g₂
  right_inv := jordanEquiv_right_inv (Φ := Φ) (n := n) ψ₁ ψ₂ g₁ g₂

@[simp]
theorem jordanEquivOfStandardData_apply {h : Φ} (hh : IsIdempotentElem h)
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ)
    (x : upperTriangularAlg Φ n R) :
    jordanEquivOfStandardData hh ψ₁ ψ₂ g₁ g₂ x =
      conjUnitriangular g₁ (conjDiagUnits g₂
        (liftCornerAlgHom ψ₁.toAlgHom x + liftAntiCornerAlgHom ψ₂.toAlgHom x)) := by
  rw [jordanEquivOfStandardData]; rfl

/-- Converse to Theorem 2: The map `jordanEquivOfStandardData hh ψ₁ ψ₂ g₁ g₂` is a Jordan
isomorphism of $T(R)$ onto $T(S)$. -/
theorem jordanEquivOfStandardData_isJordanHom {h : Φ} (hh : IsIdempotentElem h)
    (ψ₁ : IdempotentCorner Φ R h hh ≃ₐ[Φ] IdempotentCorner Φ S h hh)
    (ψ₂ : IdempotentCorner Φ R (1 - h) hh.one_sub ≃ₐ[Φ]
      (IdempotentCorner Φ S (1 - h) hh.one_sub)ᵐᵒᵖ)
    (g₁ : TauCeti.upperUnitriangularGroup (Fin n) S) (g₂ : Fin n → Sˣ) :
    IsJordanHom Φ (jordanEquivOfStandardData hh ψ₁ ψ₂ g₁ g₂) := by
  have hsum : IsJordanHom Φ
      (fun x : upperTriangularAlg Φ n R ↦
        liftCornerAlgHom ψ₁.toAlgHom x + liftAntiCornerAlgHom ψ₂.toAlgHom x) :=
    { linear :=
        { map_add := fun x y ↦ by simp only [map_add, add_add_add_comm]
          map_smul := fun c x ↦ by simp only [map_smul, smul_add] }
      map_sq := fun x ↦ by
        simp only [add_mul, mul_add, map_mul, liftAntiCornerAlgHom_mul,
          liftCornerAlgHom_mul_liftAntiCornerAlgHom (hh := hh),
          liftAntiCornerAlgHom_mul_liftCornerAlgHom (hh := hh), add_zero, zero_add]
      map_triple := fun x y ↦ by
        simp only [add_mul, mul_add, map_mul, liftAntiCornerAlgHom_mul,
          liftCornerAlgHom_mul_liftAntiCornerAlgHom (hh := hh),
          liftAntiCornerAlgHom_mul_liftCornerAlgHom (hh := hh), add_zero, zero_add, mul_zero,
          mul_assoc] }
  have heq : (⇑(jordanEquivOfStandardData hh ψ₁ ψ₂ g₁ g₂)) =
      (conjUnitriangular g₁).toAlgHom ∘ ((conjDiagUnits g₂).toAlgHom ∘
        (fun x : upperTriangularAlg Φ n R ↦
          liftCornerAlgHom ψ₁.toAlgHom x + liftAntiCornerAlgHom ψ₂.toAlgHom x)) := by
    ext x
    rw [jordanEquivOfStandardData_apply]
    rfl
  rw [heq]
  exact (IsJordanHom.ofAlgHom (conjUnitriangular g₁).toAlgHom).comp
    ((IsJordanHom.ofAlgHom (conjDiagUnits g₂).toAlgHom).comp hsum)

/-! ### Non-Vacuity Instantiation -/

private def witnessAntiCornerEquiv
    (hh : IsIdempotentElem ((1 : ℤ), (0 : ℤ))) :
    IdempotentCorner (ℤ × ℤ) (Matrix (Fin 2) (Fin 2) (ℤ × ℤ))
      (1 - ((1 : ℤ), (0 : ℤ))) hh.one_sub ≃ₐ[ℤ × ℤ]
    (IdempotentCorner (ℤ × ℤ) (Matrix (Fin 2) (Fin 2) (ℤ × ℤ))
      (1 - ((1 : ℤ), (0 : ℤ))) hh.one_sub)ᵐᵒᵖ where
  toFun x :=
    MulOpposite.op
      (IdempotentCorner.mk x.val.transpose (by
        apply Matrix.ext; intro i j
        have h := congrFun (congrFun x.mul_val j) i
        simpa [Algebra.algebraMap_eq_smul_one] using h))
  invFun y :=
    IdempotentCorner.mk (MulOpposite.unop y).val.transpose (by
      apply Matrix.ext; intro i j
      have h := congrFun (congrFun (MulOpposite.unop y).mul_val j) i
      simpa [Algebra.algebraMap_eq_smul_one] using h)
  left_inv x := by apply IdempotentCorner.ext; apply Matrix.ext; intro i j; simp
  right_inv y := MulOpposite.unop_injective (by
    apply IdempotentCorner.ext; apply Matrix.ext; intro i j; simp)
  map_mul' x y := MulOpposite.unop_injective (by
    apply IdempotentCorner.ext; apply Matrix.ext; intro i j; simp [Matrix.transpose_mul])
  map_add' x y := MulOpposite.unop_injective (by
    apply IdempotentCorner.ext; apply Matrix.ext; intro i j; simp)
  commutes' c := MulOpposite.unop_injective (by
    apply IdempotentCorner.ext; apply Matrix.ext; intro i j
    by_cases hij : i = j
    · simp [Algebra.algebraMap_eq_smul_one, hij]
    · simp [Algebra.algebraMap_eq_smul_one, hij])

/-- Non-vacuity witness: All standing and theorem hypotheses hold jointly for
$\Phi = \mathbb{Z} \times \mathbb{Z}$, $n = 3 \ge 3$, the noncommutative matrix algebra
$R = S = M_2(\mathbb{Z} \times \mathbb{Z})$, nontrivial central idempotent $h = (1, 0)$
($h \ne 0$, $h \ne 1$) with nontrivial noncommutative corners $hR \cong M_2(\mathbb{Z})$ and
$(1 - h)R \cong M_2(\mathbb{Z})$, and nontrivial transformations $g_1 \ne 1$, $g_2 \ne 1$,
producing explicit Lie and Jordan isomorphisms. -/
theorem nonvacuity_witness_nontrivial :
    let Φ := ℤ × ℤ
    let R := Matrix (Fin 2) (Fin 2) (ℤ × ℤ)
    let h : Φ := (1, 0)
    have hh : IsIdempotentElem h := by ext <;> decide
    FaithfulSMul Φ R ∧ 3 ≤ (3 : ℕ) ∧ h ≠ 0 ∧ h ≠ 1 ∧
      Nontrivial (IdempotentCorner Φ R h hh) ∧
      Nontrivial (IdempotentCorner Φ R (1 - h) hh.one_sub) ∧
      ∃ (g₁ : TauCeti.upperUnitriangularGroup (Fin 3) R) (g₂ : Fin 3 → Rˣ)
        (φLie : LieQuotient Φ 3 R ≃ₗ⁅Φ⁆ LieQuotient Φ 3 R)
        (φJordan : upperTriangularAlg Φ 3 R ≃ upperTriangularAlg Φ 3 R),
        g₁ ≠ 1 ∧ g₂ ≠ 1 ∧ φLie (mkLie 0) = 0 ∧ IsJordanHom Φ φJordan := by
  dsimp only
  have hh : IsIdempotentElem ((1 : ℤ), (0 : ℤ)) := by ext <;> decide
  refine ⟨⟨fun {a b} hab ↦ ?_⟩, le_rfl, by decide, by decide, ?_, ?_, ?_⟩
  · have h0 := congrFun (congrFun (hab (1 : Matrix (Fin 2) (Fin 2) (ℤ × ℤ))) 0) 0
    simp only [Algebra.smul_def, mul_one] at h0
    exact h0
  · refine ⟨⟨1, 0, fun h01 ↦ ?_⟩⟩
    have hval := congrArg IdempotentCorner.val h01
    have h00 := congrFun (congrFun hval 0) 0
    simp [Algebra.algebraMap_eq_smul_one] at h00
  · refine ⟨⟨1, 0, fun h01 ↦ ?_⟩⟩
    have hval := congrArg IdempotentCorner.val h01
    have h00 := congrFun (congrFun hval 0) 0
    simp only [IdempotentCorner.val_one, IdempotentCorner.val_zero, Matrix.zero_apply,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one] at h00
    exact absurd (congrArg Prod.snd h00) (by decide)
  · let g₁ : TauCeti.upperUnitriangularGroup (Fin 3) (Matrix (Fin 2) (Fin 2) (ℤ × ℤ)) :=
      transvectionUT 0 1 (by decide) 1
    let g₂ : Fin 3 → (Matrix (Fin 2) (Fin 2) (ℤ × ℤ))ˣ :=
      fun i ↦ if i = 0 then (-1 : (Matrix (Fin 2) (Fin 2) (ℤ × ℤ))ˣ) else 1
    let φLie := lieEquivOfStandardData hh AlgEquiv.refl (witnessAntiCornerEquiv hh) g₁ g₂
    refine ⟨g₁, g₂, φLie,
      jordanEquivOfStandardData hh AlgEquiv.refl (witnessAntiCornerEquiv hh) g₁ g₂,
      ?_, ?_, by rw [map_zero, map_zero],
      jordanEquivOfStandardData_isJordanHom hh AlgEquiv.refl (witnessAntiCornerEquiv hh) g₁ g₂⟩
    · intro hg1
      have h01 := congrFun (congrFun (congrArg
        (fun x : TauCeti.upperUnitriangularGroup (Fin 3) (Matrix (Fin 2) (Fin 2) (ℤ × ℤ)) ↦
          ((x : GL (Fin 3) (Matrix (Fin 2) (Fin 2) (ℤ × ℤ))) :
            Matrix (Fin 3) (Fin 3) (Matrix (Fin 2) (Fin 2) (ℤ × ℤ)))) hg1) 0) 1
      simp [g₁] at h01
    · intro hg2
      have h0 := congrArg Units.val (congrFun hg2 0)
      have h00 := congrFun (congrFun h0 0) 0
      simp only [g₂, ↓reduceIte, Units.val_neg, Units.val_one, Matrix.neg_apply,
        Matrix.one_apply_eq] at h00
      exact absurd (congrArg Prod.fst h00) (by decide)

end Examples

end Papers.arxiv_2607_06418
