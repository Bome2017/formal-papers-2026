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

public import Papers.arxiv_2607_06418.IdempotentCorner
public import Papers.arxiv_2607_06418.TriangularAlgebra

import Mathlib.Tactic.NoncommRing

/-!
# Standard Isomorphisms, Anti-Isomorphisms, Conjugations, and Jordan Maps
(`arXiv:2607.06418`, §§1–2)

Formalizes the four families of standard transformations of $T(R)$ in Section 2 of
`arXiv:2607.06418` — induced algebra homomorphisms $\widetilde{\psi}_1$, the opposite-transpose
anti-isomorphism $\tau_S : T(S) \simeqₐ[\Phi] T(S^{\mathrm{op}})^{\mathrm{op}}$ and corner
anti-homomorphisms $\widetilde{\psi}_2$, upper-unitriangular conjugations $\widehat{g}_1$, and
invertible diagonal conjugations $\widehat{g}_2$ — together with Jordan homomorphisms and the
Jacobson–Rickart orthogonal idempotent lemma.

## Main declarations

- `Papers.arxiv_2607_06418.liftAlgHom`, `Papers.arxiv_2607_06418.liftCornerAlgHom`: induced
  algebra homomorphisms $\widetilde{\psi}$ on $T(R)$ and corner subalgebras $hT(R)$.
- `Papers.arxiv_2607_06418.antiTranspose`, `Papers.arxiv_2607_06418.liftAntiCornerAlgHom`:
  the anti-isomorphism $\tau_S$ and induced corner anti-homomorphisms $\widetilde{\psi}_2$.
- `Papers.arxiv_2607_06418.conjUpperGL`, `Papers.arxiv_2607_06418.conjUnitriangular`,
  `Papers.arxiv_2607_06418.conjDiagUnits`, `Papers.arxiv_2607_06418.transvectionUT`:
  inner conjugation automorphisms by $UT(n, S)$ and $\mathrm{Diag}(S^\times)$.
- `Papers.arxiv_2607_06418.IsJordanHom`: Jordan homomorphisms and preservation of orthogonal
  idempotents.

## Source correspondence

Corresponds to `Lie_and_Jordan_triang_matrices.tex`
(`arXiv:2607.06418`), Section 1 (lines 53–78) and Section 2 (Examples 1–4, lines 165–254).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_06418

open Matrix TauCeti

section StandardMaps

variable {Φ : Type*} [CommRing Φ] {n : ℕ} {R : Type*} [Ring R] [Algebra Φ R]
  {S : Type*} [Ring S] [Algebra Φ S]

private theorem op_finset_sum {ι α : Type*} [AddCommMonoid α] (F : Finset ι) (f : ι → α) :
    MulOpposite.op (∑ k ∈ F, f k) = ∑ k ∈ F, MulOpposite.op (f k) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih => simp [Finset.sum_insert ha, ih]

private theorem unop_finset_sum {ι α : Type*} [AddCommMonoid α] (F : Finset ι) (f : ι → αᵐᵒᵖ) :
    MulOpposite.unop (∑ k ∈ F, f k) = ∑ k ∈ F, MulOpposite.unop (f k) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih => simp [Finset.sum_insert ha, ih]

/-- Example 1: An algebra homomorphism $\psi : R \toₐ[\Phi] S$ induces entrywise an algebra
homomorphism $\widetilde{\psi} : T(R) \toₐ[\Phi] T(S)$. -/
def liftAlgHom (ψ : R →ₐ[Φ] S) :
    upperTriangularAlg Φ n R →ₐ[Φ] upperTriangularAlg Φ n S where
  toFun M :=
    ⟨(M : Matrix (Fin n) (Fin n) R).map ψ, by
      refine ⟨fun i j hij ↦ by simp [isUpperTriangular_of_mem M hij], fun i ↦ ?_⟩
      rcases diag_mem_range M i with ⟨c, hc⟩
      exact ⟨c, by simp [← hc]⟩⟩
  map_one' := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  map_zero' := by ext i j; simp
  map_add' A B := by ext i j; simp
  commutes' c := by
    ext i j
    by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one]

@[simp]
theorem liftAlgHom_apply (ψ : R →ₐ[Φ] S) (M : upperTriangularAlg Φ n R) (i j : Fin n) :
    ((liftAlgHom ψ M : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i j =
      ψ ((M : Matrix (Fin n) (Fin n) R) i j) :=
  rfl

/-- Example 1 (corner form): A $\Phi$-algebra homomorphism $\psi : hR \toₐ[\Phi] hS$ induces
the non-unital $\Phi$-algebra homomorphism $\widetilde{\psi} : T(R) \toₙₐ[\Phi] T(S)$ acting on
$hT(R)$ entrywise via $\psi$ and vanishing on $(1 - h)T(R)$. -/
def liftCornerAlgHom {h : Φ} {hh : IsIdempotentElem h}
    (ψ : IdempotentCorner Φ R h hh →ₐ[Φ] IdempotentCorner Φ S h hh) :
    upperTriangularAlg Φ n R →ₙₐ[Φ] upperTriangularAlg Φ n S where
  toFun M :=
    ⟨(M : Matrix (Fin n) (Fin n) R).map fun r ↦ (ψ (IdempotentCorner.proj (hh := hh) r)).val, by
      have h0 : IdempotentCorner.proj (hh := hh) (0 : R) = 0 := by ext; simp
      refine ⟨fun i j hij ↦ by simp [isUpperTriangular_of_mem M hij, h0], fun i ↦ ?_⟩
      rcases diag_mem_range M i with ⟨c, hc⟩
      refine ⟨h * c, ?_⟩
      simp only [Matrix.map_apply, ← hc]
      have hproj : IdempotentCorner.proj (hh := hh) (algebraMap Φ R c) =
          algebraMap Φ (IdempotentCorner Φ R h hh) c := by
        ext
        simp [IdempotentCorner.val_proj, Algebra.algebraMap_eq_smul_one]
      rw [hproj, AlgHom.commutes, IdempotentCorner.val_algebraMap,
        Algebra.smul_def, ← map_mul, mul_comm c h]⟩
  map_zero' := by
    ext i j
    have h0 : IdempotentCorner.proj (hh := hh) (0 : R) = 0 := by ext; simp
    simp [h0]
  map_add' A B := by
    ext i j
    have hadd (x y : R) : IdempotentCorner.proj (hh := hh) (x + y) =
        IdempotentCorner.proj (hh := hh) x + IdempotentCorner.proj (hh := hh) y := by
      ext; simp [mul_add]
    simp [hadd]
  map_smul' c M := by
    ext i j
    have hsmul (x : R) : IdempotentCorner.proj (hh := hh) (c • x) =
        c • IdempotentCorner.proj (hh := hh) x := by
      ext; simp
    simp [hsmul]
  map_mul' A B := by
    ext i j
    simp only [Subalgebra.coe_mul, Matrix.map_apply, Matrix.mul_apply]
    have hmul_sum (f : Fin n → R) :
        IdempotentCorner.proj (hh := hh) (∑ k : Fin n, f k) =
          ∑ k : Fin n, IdempotentCorner.proj (hh := hh) (f k) := by
      ext; simp [IdempotentCorner.val_sum, Finset.mul_sum]
    have hmul_prod (x y : R) :
        IdempotentCorner.proj (hh := hh) (x * y) =
          IdempotentCorner.proj (hh := hh) x * IdempotentCorner.proj (hh := hh) y := by
      ext
      simp only [IdempotentCorner.val_proj, IdempotentCorner.val_mul]
      calc
        algebraMap Φ R h * (x * y) = (algebraMap Φ R h * algebraMap Φ R h) * (x * y) := by
          rw [← map_mul, hh.eq]
        _ = algebraMap Φ R h * (algebraMap Φ R h * x) * y := by simp only [mul_assoc]
        _ = algebraMap Φ R h * (x * algebraMap Φ R h) * y := by rw [Algebra.commutes h x]
        _ = (algebraMap Φ R h * x) * (algebraMap Φ R h * y) := by simp only [mul_assoc]
    rw [hmul_sum, map_sum]
    simp [IdempotentCorner.val_sum, hmul_prod]

@[simp]
theorem liftCornerAlgHom_apply {h : Φ} {hh : IsIdempotentElem h}
    (ψ : IdempotentCorner Φ R h hh →ₐ[Φ] IdempotentCorner Φ S h hh)
    (M : upperTriangularAlg Φ n R) (i j : Fin n) :
    ((liftCornerAlgHom ψ M : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i j =
      (ψ (IdempotentCorner.proj (hh := hh) ((M : Matrix (Fin n) (Fin n) R) i j))).val :=
  rfl

end StandardMaps

section AntiTranspose

/-- Example 2: The canonical anti-isomorphism
$\tau_S : T(S) \simeqₐ[\Phi] T(S^{\mathrm{op}})^{\mathrm{op}}$ sending
$e_{ij}(a) \mapsto e_{n+1-j, n+1-i}(a^{\mathrm{op}})$. -/
def antiTranspose (Φ : Type*) [CommRing Φ] (n : ℕ) (S : Type*) [Ring S] [Algebra Φ S] :
    upperTriangularAlg Φ n S ≃ₐ[Φ] (upperTriangularAlg Φ n Sᵐᵒᵖ)ᵐᵒᵖ where
  toFun M :=
    MulOpposite.op
      ⟨Matrix.of fun i j ↦ MulOpposite.op ((M : Matrix (Fin n) (Fin n) S) j.rev i.rev), by
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · simp only [Matrix.of_apply, MulOpposite.op_eq_zero_iff]
          exact isUpperTriangular_of_mem M (Fin.rev_lt_rev.mpr (show (j : Fin n) < i from hij))
        · rcases diag_mem_range M i.rev with ⟨c, hc⟩
          exact ⟨c, by simp [← hc]⟩⟩
  invFun N :=
    ⟨Matrix.of fun i j ↦
        MulOpposite.unop (((MulOpposite.unop N : upperTriangularAlg Φ n Sᵐᵒᵖ) :
          Matrix (Fin n) (Fin n) Sᵐᵒᵖ) j.rev i.rev), by
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · simp only [Matrix.of_apply, MulOpposite.unop_eq_zero_iff]
        exact isUpperTriangular_of_mem (MulOpposite.unop N)
          (Fin.rev_lt_rev.mpr (show (j : Fin n) < i from hij))
      · rcases diag_mem_range (MulOpposite.unop N) i.rev with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        have hc' := congrArg MulOpposite.unop hc
        simpa using hc'⟩
  left_inv M := by
    ext i j
    simp
  right_inv N := by
    apply MulOpposite.unop_injective
    ext i j
    simp
  map_mul' A B := by
    apply MulOpposite.unop_injective
    ext i j
    simp only [MulOpposite.unop_op, MulOpposite.unop_mul, Subalgebra.coe_mul, Matrix.of_apply,
      Matrix.mul_apply, op_finset_sum, MulOpposite.op_mul]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
    simp
  map_add' A B := by
    apply MulOpposite.unop_injective
    ext i j
    simp
  commutes' c := by
    apply MulOpposite.unop_injective
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Algebra.algebraMap_eq_smul_one]
    · have hrev : j.rev ≠ i.rev := fun h ↦ hij (Fin.rev_injective h).symm
      simp [Algebra.algebraMap_eq_smul_one, hij, hrev]

end AntiTranspose

section StandardMapsCont

variable {Φ : Type*} [CommRing Φ] {n : ℕ} {R : Type*} [Ring R] [Algebra Φ R]
  {S : Type*} [Ring S] [Algebra Φ S]

@[simp]
theorem antiTranspose_apply (M : upperTriangularAlg Φ n S) (i j : Fin n) :
    ((MulOpposite.unop (antiTranspose Φ n S M) : upperTriangularAlg Φ n Sᵐᵒᵖ) :
      Matrix (Fin n) (Fin n) Sᵐᵒᵖ) i j =
      MulOpposite.op ((M : Matrix (Fin n) (Fin n) S) j.rev i.rev) :=
  rfl

@[simp]
theorem antiTranspose_symm_apply (N : (upperTriangularAlg Φ n Sᵐᵒᵖ)ᵐᵒᵖ) (i j : Fin n) :
    (((antiTranspose Φ n S).symm N : upperTriangularAlg Φ n S) :
      Matrix (Fin n) (Fin n) S) i j =
      MulOpposite.unop (((MulOpposite.unop N : upperTriangularAlg Φ n Sᵐᵒᵖ) :
        Matrix (Fin n) (Fin n) Sᵐᵒᵖ) j.rev i.rev) :=
  rfl

/-- `antiTranspose` sends `diagUnit i c` to `op (diagUnit i.rev c)`. -/
@[simp]
theorem antiTranspose_diagUnit (i : Fin n) (c : Φ) :
    antiTranspose Φ n S (diagUnit i c) = MulOpposite.op (diagUnit i.rev c) := by
  apply MulOpposite.unop_injective
  ext r s
  simp only [antiTranspose_apply, coe_diagUnit]
  by_cases hr : i = r.rev <;> by_cases hs : i = s.rev <;>
    simp [Matrix.single_apply, hr, hs, Fin.rev_eq_iff] <;> split_ifs <;> simp

/-- `antiTranspose` sends `strictUnit i j hij a` to
`op (strictUnit j.rev i.rev (Fin.rev_lt_rev.mpr hij) (MulOpposite.op a))`. -/
@[simp]
theorem antiTranspose_strictUnit (i j : Fin n) (hij : i < j) (a : S) :
    antiTranspose Φ n S (strictUnit i j hij a) =
      MulOpposite.op (strictUnit j.rev i.rev (Fin.rev_lt_rev.mpr hij) (MulOpposite.op a)) := by
  apply MulOpposite.unop_injective
  ext r s
  simp only [antiTranspose_apply, coe_strictUnit]
  by_cases hr : j = r.rev <;> by_cases hs : i = s.rev <;>
    simp [hr, hs, Fin.rev_eq_iff]

/-- Example 2 (corner anti-homomorphism): Given an anti-homomorphism
$\psi : hR \toₐ[\Phi] (hS)^{\mathrm{op}}$, the induced $\Phi$-linear map
$\widetilde{\psi} : T(R) \toₗ[\Phi] T(S)$ sending
$e_{ij}(a) \mapsto e_{n+1-j, n+1-i}(\psi(ha)^{\mathrm{op}})$ is an anti-homomorphism of
$\Phi$-algebras. -/
def liftAntiCornerAlgHom {h : Φ} {hh : IsIdempotentElem h}
    (ψ : IdempotentCorner Φ R h hh →ₐ[Φ] (IdempotentCorner Φ S h hh)ᵐᵒᵖ) :
    upperTriangularAlg Φ n R →ₗ[Φ] upperTriangularAlg Φ n S where
  toFun M :=
    ⟨Matrix.of fun i j ↦
        (MulOpposite.unop (ψ (IdempotentCorner.proj (hh := hh)
          ((M : Matrix (Fin n) (Fin n) R) j.rev i.rev)))).val, by
      refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
      · simp only [Matrix.of_apply]
        have hzero : (M : Matrix (Fin n) (Fin n) R) j.rev i.rev = 0 :=
          isUpperTriangular_of_mem M (Fin.rev_lt_rev.mpr (show (j : Fin n) < i from hij))
        rw [hzero]
        have h0 : IdempotentCorner.proj (hh := hh) (0 : R) = 0 := by ext; simp
        simp [h0]
      · rcases diag_mem_range M i.rev with ⟨c, hc⟩
        refine ⟨h * c, ?_⟩
        simp only [Matrix.of_apply, ← hc]
        have hproj : IdempotentCorner.proj (hh := hh) (algebraMap Φ R c) =
            algebraMap Φ (IdempotentCorner Φ R h hh) c := by
          ext
          simp [IdempotentCorner.val_proj, Algebra.algebraMap_eq_smul_one]
        rw [hproj, AlgHom.commutes]
        change (algebraMap Φ S) (h * c) =
          (MulOpposite.unop (algebraMap Φ (IdempotentCorner Φ S h hh)ᵐᵒᵖ c)).val
        rw [MulOpposite.algebraMap_apply, MulOpposite.unop_op, IdempotentCorner.val_algebraMap,
          Algebra.smul_def, ← map_mul, mul_comm c h]⟩
  map_add' A B := by
    ext i j
    have hadd (x y : R) : IdempotentCorner.proj (hh := hh) (x + y) =
        IdempotentCorner.proj (hh := hh) x + IdempotentCorner.proj (hh := hh) y := by
      ext; simp [mul_add]
    simp [hadd]
  map_smul' c M := by
    ext i j
    have hsmul (x : R) : IdempotentCorner.proj (hh := hh) (c • x) =
        c • IdempotentCorner.proj (hh := hh) x := by
      ext; simp
    simp [hsmul]

@[simp]
theorem liftAntiCornerAlgHom_apply {h : Φ} {hh : IsIdempotentElem h}
    (ψ : IdempotentCorner Φ R h hh →ₐ[Φ] (IdempotentCorner Φ S h hh)ᵐᵒᵖ)
    (M : upperTriangularAlg Φ n R) (i j : Fin n) :
    ((liftAntiCornerAlgHom ψ M : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i j =
      (MulOpposite.unop (ψ (IdempotentCorner.proj (hh := hh)
        ((M : Matrix (Fin n) (Fin n) R) j.rev i.rev)))).val :=
  rfl

/-- `liftAntiCornerAlgHom ψ` reverses multiplication:
`liftAntiCornerAlgHom ψ (A * B) = liftAntiCornerAlgHom ψ B * liftAntiCornerAlgHom ψ A`. -/
theorem liftAntiCornerAlgHom_mul {h : Φ} {hh : IsIdempotentElem h}
    (ψ : IdempotentCorner Φ R h hh →ₐ[Φ] (IdempotentCorner Φ S h hh)ᵐᵒᵖ)
    (A B : upperTriangularAlg Φ n R) :
    liftAntiCornerAlgHom ψ (A * B) = liftAntiCornerAlgHom ψ B * liftAntiCornerAlgHom ψ A := by
  ext i j
  simp only [liftAntiCornerAlgHom_apply, Subalgebra.coe_mul, Matrix.mul_apply]
  have hmul_sum (f : Fin n → R) :
      IdempotentCorner.proj (hh := hh) (∑ k : Fin n, f k) =
        ∑ k : Fin n, IdempotentCorner.proj (hh := hh) (f k) := by
    ext; simp [IdempotentCorner.val_sum, Finset.mul_sum]
  have hmul_prod (x y : R) :
      IdempotentCorner.proj (hh := hh) (x * y) =
        IdempotentCorner.proj (hh := hh) x * IdempotentCorner.proj (hh := hh) y := by
    ext
    simp only [IdempotentCorner.val_proj, IdempotentCorner.val_mul]
    calc
      algebraMap Φ R h * (x * y) = (algebraMap Φ R h * algebraMap Φ R h) * (x * y) := by
        rw [← map_mul, hh.eq]
      _ = algebraMap Φ R h * (algebraMap Φ R h * x) * y := by simp only [mul_assoc]
      _ = algebraMap Φ R h * (x * algebraMap Φ R h) * y := by rw [Algebra.commutes h x]
      _ = (algebraMap Φ R h * x) * (algebraMap Φ R h * y) := by simp only [mul_assoc]
  rw [hmul_sum, map_sum, unop_finset_sum, IdempotentCorner.val_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  simp [hmul_prod, map_mul, MulOpposite.unop_mul]

/-- Auxiliary lemma: conjugating `M : upperTriangularAlg Φ n S` by any invertible upper-triangular
matrix `g : GL (Fin n) S` lands in `upperTriangularAlg Φ n S`. -/
theorem conj_mem_upperTriangularAlg {g : GL (Fin n) S}
    (hg : (g : Matrix (Fin n) (Fin n) S).IsUpperTriangular)
    (hginv : ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S).IsUpperTriangular)
    (M : upperTriangularAlg Φ n S) :
    (g : Matrix (Fin n) (Fin n) S) * (M : Matrix (Fin n) (Fin n) S) *
      ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) ∈ upperTriangularAlg Φ n S := by
  refine ⟨(hg.mul (isUpperTriangular_of_mem M)).mul hginv, fun i ↦ ?_⟩
  rw [Matrix.mul_apply_diag_of_isUpperTriangular (hg.mul (isUpperTriangular_of_mem M)) hginv,
    Matrix.mul_apply_diag_of_isUpperTriangular hg (isUpperTriangular_of_mem M)]
  rcases diag_mem_range M i with ⟨c, hc⟩
  refine ⟨c, Eq.symm ?_⟩
  have hgg : (g : Matrix (Fin n) (Fin n) S) i i *
      ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i i = 1 := by
    have h1 : ((g * g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i i = 1 := by simp
    rwa [Units.val_mul, Matrix.mul_apply_diag_of_isUpperTriangular hg hginv] at h1
  calc
    (g : Matrix (Fin n) (Fin n) S) i i * (M : Matrix (Fin n) (Fin n) S) i i *
        ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i i
        = (g : Matrix (Fin n) (Fin n) S) i i * algebraMap Φ S c *
            ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i i := by rw [hc]
    _ = algebraMap Φ S c * ((g : Matrix (Fin n) (Fin n) S) i i *
          ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) i i) := by
          rw [← Algebra.commutes c ((g : Matrix (Fin n) (Fin n) S) i i), mul_assoc]
    _ = algebraMap Φ S c := by rw [hgg, mul_one]

/-- Conjugation automorphism of $T(S)$ induced by an invertible upper-triangular matrix
`g : GL (Fin n) S`. -/
def conjUpperGL (g : GL (Fin n) S)
    (hg : (g : Matrix (Fin n) (Fin n) S).IsUpperTriangular)
    (hginv : ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S).IsUpperTriangular) :
    upperTriangularAlg Φ n S ≃ₐ[Φ] upperTriangularAlg Φ n S where
  toFun M := ⟨(g : Matrix (Fin n) (Fin n) S) * (M : Matrix (Fin n) (Fin n) S) *
      ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S),
    conj_mem_upperTriangularAlg hg hginv M⟩
  invFun M := ⟨((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
      (M : Matrix (Fin n) (Fin n) S) * (g : Matrix (Fin n) (Fin n) S),
    conj_mem_upperTriangularAlg (by simpa using hginv) (by simpa using hg) M⟩
  left_inv M := by
    ext i j
    have h1 : ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
        (g : Matrix (Fin n) (Fin n) S) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hprod : ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
        ((g : Matrix (Fin n) (Fin n) S) * (M : Matrix (Fin n) (Fin n) S) *
          ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) *
        (g : Matrix (Fin n) (Fin n) S) = (M : Matrix (Fin n) (Fin n) S) := by
      calc
        ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
            ((g : Matrix (Fin n) (Fin n) S) * (M : Matrix (Fin n) (Fin n) S) *
              ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) *
            (g : Matrix (Fin n) (Fin n) S)
            = (((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
                (g : Matrix (Fin n) (Fin n) S)) * (M : Matrix (Fin n) (Fin n) S) *
                (((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
                  (g : Matrix (Fin n) (Fin n) S)) := by
              simp only [mul_assoc]
        _ = (M : Matrix (Fin n) (Fin n) S) := by rw [h1, one_mul, mul_one]
    exact congrFun (congrFun hprod i) j
  right_inv M := by
    ext i j
    have h2 : (g : Matrix (Fin n) (Fin n) S) *
        ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hprod : (g : Matrix (Fin n) (Fin n) S) *
        (((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
          (M : Matrix (Fin n) (Fin n) S) * (g : Matrix (Fin n) (Fin n) S)) *
        ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = (M : Matrix (Fin n) (Fin n) S) := by
      calc
        (g : Matrix (Fin n) (Fin n) S) *
            (((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
              (M : Matrix (Fin n) (Fin n) S) * (g : Matrix (Fin n) (Fin n) S)) *
            ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)
            = ((g : Matrix (Fin n) (Fin n) S) *
                ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) *
                (M : Matrix (Fin n) (Fin n) S) *
                ((g : Matrix (Fin n) (Fin n) S) *
                  ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) := by
              simp only [mul_assoc]
        _ = (M : Matrix (Fin n) (Fin n) S) := by rw [h2, one_mul, mul_one]
    exact congrFun (congrFun hprod i) j
  map_mul' A B := by
    ext i j
    have h1 : ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
        (g : Matrix (Fin n) (Fin n) S) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hprod : (g : Matrix (Fin n) (Fin n) S) *
        ((A : Matrix (Fin n) (Fin n) S) * (B : Matrix (Fin n) (Fin n) S)) *
        ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) =
        ((g : Matrix (Fin n) (Fin n) S) * (A : Matrix (Fin n) (Fin n) S) *
          ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) *
          ((g : Matrix (Fin n) (Fin n) S) * (B : Matrix (Fin n) (Fin n) S) *
            ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) := by
      calc
        (g : Matrix (Fin n) (Fin n) S) *
            ((A : Matrix (Fin n) (Fin n) S) * (B : Matrix (Fin n) (Fin n) S)) *
            ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)
            = (g : Matrix (Fin n) (Fin n) S) * (A : Matrix (Fin n) (Fin n) S) *
                (((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) *
                  (g : Matrix (Fin n) (Fin n) S)) * (B : Matrix (Fin n) (Fin n) S) *
                ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) := by
              rw [h1, mul_one]; simp only [mul_assoc]
        _ = ((g : Matrix (Fin n) (Fin n) S) * (A : Matrix (Fin n) (Fin n) S) *
              ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) *
              ((g : Matrix (Fin n) (Fin n) S) * (B : Matrix (Fin n) (Fin n) S) *
                ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S)) := by
              simp only [mul_assoc]
    exact congrFun (congrFun hprod i) j
  map_add' A B := by
    ext i j
    simp [mul_add, add_mul]
  commutes' c := by
    ext i j
    have h2 : (g : Matrix (Fin n) (Fin n) S) *
        ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hprod : (g : Matrix (Fin n) (Fin n) S) *
        (algebraMap Φ (Matrix (Fin n) (Fin n) S) c) *
        ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) =
        algebraMap Φ (Matrix (Fin n) (Fin n) S) c := by
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, h2]
    exact congrFun (congrFun hprod i) j

/-- Example 3: Conjugation automorphism $\widehat{g}_1 : T(S) \simeqₐ[\Phi] T(S)$ by an upper
unitriangular matrix $g_1 \in UT(n, S)$. -/
def conjUnitriangular (g : TauCeti.upperUnitriangularGroup (Fin n) S) :
    upperTriangularAlg Φ n S ≃ₐ[Φ] upperTriangularAlg Φ n S :=
  conjUpperGL g.1 (UpperUnitriangularGroup.isUpperTriangular g)
    (UpperUnitriangularGroup.isUpperTriangular g⁻¹)

/-- Example 4: Conjugation automorphism $\widehat{g}_2 : T(S) \simeqₐ[\Phi] T(S)$ by an invertible
diagonal matrix $g_2 = \mathrm{diag}(u_1, \dots, u_n) \in \mathrm{Diag}(S^\times)$. -/
def conjDiagUnits (u : Fin n → Sˣ) :
    upperTriangularAlg Φ n S ≃ₐ[Φ] upperTriangularAlg Φ n S :=
  conjUpperGL (TauCeti.diagGL u)
    (by rw [TauCeti.diagGL_coe]; exact Matrix.blockTriangular_diagonal _)
    (by rw [← map_inv, TauCeti.diagGL_coe]; exact Matrix.blockTriangular_diagonal _)

@[simp]
theorem conjUpperGL_apply (g : GL (Fin n) S)
    (hg : (g : Matrix (Fin n) (Fin n) S).IsUpperTriangular)
    (hginv : ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S).IsUpperTriangular)
    (M : upperTriangularAlg Φ n S) :
    (conjUpperGL g hg hginv M : Matrix (Fin n) (Fin n) S) =
      (g : Matrix (Fin n) (Fin n) S) * (M : Matrix (Fin n) (Fin n) S) *
        ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) :=
  rfl

@[simp]
theorem conjUnitriangular_apply (g : TauCeti.upperUnitriangularGroup (Fin n) S)
    (M : upperTriangularAlg Φ n S) :
    (conjUnitriangular g M : Matrix (Fin n) (Fin n) S) =
      ((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) * (M : Matrix (Fin n) (Fin n) S) *
        (((g⁻¹ : TauCeti.upperUnitriangularGroup (Fin n) S) : GL (Fin n) S) :
          Matrix (Fin n) (Fin n) S) :=
  rfl

@[simp]
theorem conjDiagUnits_apply (u : Fin n → Sˣ) (M : upperTriangularAlg Φ n S) (i j : Fin n) :
    ((conjDiagUnits u M : upperTriangularAlg Φ n S) : Matrix (Fin n) (Fin n) S) i j =
      (u i : S) * (M : Matrix (Fin n) (Fin n) S) i j * (((u j)⁻¹ : Sˣ) : S) := by
  rw [conjDiagUnits, conjUpperGL_apply, TauCeti.diagGL_coe, ← map_inv, TauCeti.diagGL_coe,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [mul_assoc]

/-- Elementary upper-unitriangular transvection $I_S + e_{ij}(s) \in UT(n, S)$ for $i < j$. -/
noncomputable def transvectionUT (i j : Fin n) (hij : i < j) (s : S) :
    TauCeti.upperUnitriangularGroup (Fin n) S :=
  have hunit : Matrix.IsUpperUnitriangular ((1 : Matrix (Fin n) (Fin n) S) + Matrix.single i j s) :=
    (Matrix.isUpperUnitriangular_def _).mpr
      ⟨Matrix.blockTriangular_one.add (Matrix.blockTriangular_single (le_of_lt hij) s),
        fun k ↦ by
          simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.single_apply]
          rw [ite_eq_right (fun h ↦ absurd (h.1.trans h.2.symm) hij.ne), add_zero]⟩
  ⟨hunit.toGL, UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hunit⟩

@[simp]
theorem coe_transvectionUT (i j : Fin n) (hij : i < j) (s : S) :
    ((transvectionUT i j hij s : TauCeti.upperUnitriangularGroup (Fin n) S) : GL (Fin n) S) =
      (1 : Matrix (Fin n) (Fin n) S) + Matrix.single i j s :=
  Matrix.IsUpperUnitriangular.coe_toGL _

/-- Explicit inverse of `transvectionUT i j hij s` is `transvectionUT i j hij (-s)`. -/
theorem transvectionUT_inv (i j : Fin n) (hij : i < j) (s : S) :
    (transvectionUT i j hij s)⁻¹ = transvectionUT i j hij (-s) := by
  apply Subtype.ext
  rw [Subgroup.coe_inv]
  apply inv_eq_of_mul_eq_one_right
  apply Units.ext
  simp only [Units.val_mul, coe_transvectionUT, Units.val_one, add_mul, mul_add, one_mul, mul_one]
  have hsq : Matrix.single i j s * Matrix.single i j (-s) = (0 : Matrix (Fin n) (Fin n) S) := by
    ext r m
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp only [Matrix.single_apply]
    split_ifs with h1 h2
    · exact absurd (h1.2.trans h2.1.symm) hij.ne'
    · simp
    · simp
    · simp
  have hneg : Matrix.single i j (-s) = -Matrix.single i j s := by
    ext r m
    simp only [Matrix.single_apply, Matrix.neg_apply]
    split_ifs <;> simp
  rw [hsq, add_zero, hneg, add_assoc, add_neg_cancel, add_zero]

theorem conjUnitriangular_one :
    conjUnitriangular (Φ := Φ) (1 : TauCeti.upperUnitriangularGroup (Fin n) S) = AlgEquiv.refl := by
  ext M i j
  simp

theorem conjUnitriangular_mul (g₁ g₂ : TauCeti.upperUnitriangularGroup (Fin n) S) :
    conjUnitriangular (Φ := Φ) (g₁ * g₂) =
      (conjUnitriangular g₂).trans (conjUnitriangular g₁) := by
  ext M i j
  simp only [AlgEquiv.trans_apply, conjUnitriangular_apply, Subgroup.coe_mul, Units.val_mul,
    _root_.mul_inv_rev, mul_assoc]

theorem conjDiagUnits_one :
    conjDiagUnits (Φ := Φ) (1 : Fin n → Sˣ) = AlgEquiv.refl := by
  ext M i j
  simp

theorem conjDiagUnits_mul (u v : Fin n → Sˣ) :
    conjDiagUnits (Φ := Φ) (u * v) = (conjDiagUnits v).trans (conjDiagUnits u) := by
  ext M i j
  simp only [AlgEquiv.trans_apply, conjDiagUnits_apply, Pi.mul_apply, Units.val_mul,
    _root_.mul_inv_rev, mul_assoc]

/-! ### Jordan Homomorphisms -/

variable (Φ)

/-- A $\Phi$-linear map $\varphi : A \to B$ between associative $\Phi$-algebras is a
**Jordan homomorphism** if $\varphi(x^2) = \varphi(x)^2$ and
$\varphi(x y x) = \varphi(x) \varphi(y) \varphi(x)$ for all $x, y \in A$
(Section 1, conditions `(I)` and `(II)`). -/
structure IsJordanHom {A B : Type*} [Ring A] [Algebra Φ A] [Ring B] [Algebra Φ B]
    (φ : A → B) : Prop where
  /-- $\Phi$-linearity of $\varphi$. -/
  linear : IsLinearMap Φ φ
  /-- Condition `(I)`: $\varphi(x^2) = \varphi(x)^2$. -/
  map_sq : ∀ x : A, φ (x * x) = φ x * φ x
  /-- Condition `(II)`: $\varphi(x y x) = \varphi(x) \varphi(y) \varphi(x)$. -/
  map_triple : ∀ x y : A, φ (x * y * x) = φ x * φ y * φ x

variable {Φ}

namespace IsJordanHom

variable {A B C : Type*} [Ring A] [Algebra Φ A] [Ring B] [Algebra Φ B] [Ring C] [Algebra Φ C]

theorem map_add {φ : A → B} (hφ : IsJordanHom Φ φ) (x y : A) :
    φ (x + y) = φ x + φ y :=
  hφ.linear.map_add x y

theorem map_smul {φ : A → B} (hφ : IsJordanHom Φ φ) (c : Φ) (x : A) :
    φ (c • x) = c • φ x :=
  hφ.linear.map_smul c x

theorem map_zero {φ : A → B} (hφ : IsJordanHom Φ φ) :
    φ 0 = 0 := by
  have h := hφ.map_smul 0 0
  simpa using h

theorem map_neg {φ : A → B} (hφ : IsJordanHom Φ φ) (x : A) :
    φ (-x) = -φ x := by
  have h := hφ.map_smul (-1 : Φ) x
  simpa using h

theorem map_sub {φ : A → B} (hφ : IsJordanHom Φ φ) (x y : A) :
    φ (x - y) = φ x - φ y := by
  rw [sub_eq_add_neg, hφ.map_add, hφ.map_neg, ← sub_eq_add_neg]

/-- Polarized condition `(I)`:
$\varphi(xy + yx) = \varphi(x)\varphi(y) + \varphi(y)\varphi(x)$. -/
theorem map_antiComm {φ : A → B} (hφ : IsJordanHom Φ φ) (x y : A) :
    φ (x * y + y * x) = φ x * φ y + φ y * φ x := by
  have h := hφ.map_sq (x + y)
  rw [hφ.map_add] at h
  have hlhs : (x + y) * (x + y) = x * x + (x * y + y * x) + y * y := by noncomm_ring
  have hrhs : (φ x + φ y) * (φ x + φ y) = φ x * φ x + (φ x * φ y + φ y * φ x) + φ y * φ y := by
    noncomm_ring
  rw [hlhs, hrhs, hφ.map_add, hφ.map_add, hφ.map_sq x, hφ.map_sq y] at h
  exact add_left_cancel (add_right_cancel h)

/-- Polarized condition `(II)`:
$\varphi(xyz + zyx) = \varphi(x)\varphi(y)\varphi(z) + \varphi(z)\varphi(y)\varphi(x)$. -/
theorem map_triple_symm {φ : A → B} (hφ : IsJordanHom Φ φ) (x y z : A) :
    φ (x * y * z + z * y * x) = φ x * φ y * φ z + φ z * φ y * φ x := by
  have h := hφ.map_triple (x + z) y
  have hlhs : (x + z) * y * (x + z) = x * y * x + (x * y * z + z * y * x) + z * y * z := by
    noncomm_ring
  have hrhs : (φ x + φ z) * φ y * (φ x + φ z) =
      φ x * φ y * φ x + (φ x * φ y * φ z + φ z * φ y * φ x) + φ z * φ y * φ z := by
    noncomm_ring
  rw [hφ.map_add, hlhs, hrhs, hφ.map_add, hφ.map_add, hφ.map_triple x y, hφ.map_triple z y] at h
  exact add_left_cancel (add_right_cancel h)

/-- Jacobson–Rickart (1950): Jordan homomorphisms map pairwise orthogonal idempotents to
pairwise orthogonal idempotents (valid over any ring, including characteristic $2$). -/
theorem map_orthogonal_idempotents {φ : A → B} (hφ : IsJordanHom Φ φ) {e₁ e₂ : A}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (horth₁ : e₁ * e₂ = 0) (horth₂ : e₂ * e₁ = 0) :
    IsIdempotentElem (φ e₁) ∧ IsIdempotentElem (φ e₂) ∧
      φ e₁ * φ e₂ = 0 ∧ φ e₂ * φ e₁ = 0 := by
  have hfe₁ : φ e₁ * φ e₁ = φ e₁ := by rw [← hφ.map_sq, he₁.eq]
  have hfe₂ : φ e₂ * φ e₂ = φ e₂ := by rw [← hφ.map_sq, he₂.eq]
  have htriple : φ e₁ * φ e₂ * φ e₁ = 0 := by
    rw [← hφ.map_triple, horth₁, zero_mul, hφ.map_zero]
  have hanti : φ e₁ * φ e₂ + φ e₂ * φ e₁ = 0 := by
    have h := hφ.map_antiComm e₁ e₂
    rw [horth₁, horth₂, add_zero, hφ.map_zero] at h
    exact h.symm
  have h12 : φ e₁ * φ e₂ = 0 := by
    have h := congrArg (φ e₁ * ·) hanti
    rw [mul_add, mul_zero, ← mul_assoc, hfe₁, ← mul_assoc, htriple, add_zero] at h
    exact h
  have h21 : φ e₂ * φ e₁ = 0 := by
    rw [h12, zero_add] at hanti
    exact hanti
  exact ⟨hfe₁, hfe₂, h12, h21⟩

/-- Composition of Jordan homomorphisms is a Jordan homomorphism. -/
theorem comp {ψ : B → C} {φ : A → B} (hψ : IsJordanHom Φ ψ) (hφ : IsJordanHom Φ φ) :
    IsJordanHom Φ (ψ ∘ φ) where
  linear :=
    { map_add := fun x y ↦ by simp [hφ.map_add, hψ.map_add]
      map_smul := fun c x ↦ by simp [hφ.map_smul, hψ.map_smul] }
  map_sq x := by simp [hφ.map_sq, hψ.map_sq]
  map_triple x y := by simp [hφ.map_triple, hψ.map_triple]

/-- Every $\Phi$-algebra homomorphism is a Jordan homomorphism. -/
theorem ofAlgHom (f : A →ₐ[Φ] B) : IsJordanHom Φ f where
  linear := ⟨_root_.map_add f, fun c x ↦ _root_.map_smul f c x⟩
  map_sq x := map_mul f x x
  map_triple x y := by simp [mul_assoc]

/-- Every $\Phi$-linear anti-homomorphism is a Jordan homomorphism. -/
theorem ofAntiLinear {f : A →ₗ[Φ] B} (hmul : ∀ x y : A, f (x * y) = f y * f x) :
    IsJordanHom Φ f where
  linear := ⟨_root_.map_add f, fun c x ↦ _root_.map_smul f c x⟩
  map_sq x := hmul x x
  map_triple x y := by rw [hmul, hmul, mul_assoc]

end IsJordanHom

end StandardMapsCont

end Papers.arxiv_2607_06418
