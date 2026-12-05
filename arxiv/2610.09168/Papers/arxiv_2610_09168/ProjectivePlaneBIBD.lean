module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiahua Chen,
"Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality",
arXiv:2610.09168 (v1), https://arxiv.org/abs/2610.09168v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.BlockDesign.DifferenceSet
public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import PaperLib.Combinatorics.DifferenceSet.HyperplaneConstruction
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Projectivization.Subspace

/-!
# Projective-Plane BIBD, Cyclic Singer Representation, and Incidence Matrix Algebra

This module formalizes Section 3 and the projective-plane incidence matrix
algebra and prescribed centered sample-total inversion of Subsection 4.1 of Jiahua Chen,
"Low-Order Inclusion Probabilities Do Not Determine Asymptotic Normality", arXiv:2610.09168v1.

Working over any finite field `F` of cardinality `q = Fintype.card F` (together with prime-power
specializations on `GaloisField p m` for prime `p` and `1 ≤ m`), we realize the finite projective
plane $PG(2, F)$ directly on `Projectivization F (Fin 3 → F)`:

1. **Finite fields and projective plane $PG(2, F)$ points, lines, and cardinalities**:
   - Prime-power finite-field order characterization (`exists_prime_pow_card`, `card_galoisField`,
     `finrank_zmod_galoisField`, `nonempty_ringEquiv_of_card_eq`,
     `isPrimePow_iff_exists_finiteField`).
   - `instFintypeProjectivization`: canonical `Fintype` instance on `Projectivization K V` for
     finite `K`-modules `V`.
   - `pg2Dot`, `pg2DualEquiv`, and `pg2LineSubspace`: the 2-dimensional line subspace
     $L_{\mathbf{x}} = \{\mathbf{y} \in F^3 : x_0 y_0 + x_1 y_1 + x_2 y_2 = 0\}$ indexed by a
     projective ray `L : Projectivization F (Fin 3 → F)`, with dimension `2`
     (`finrank_pg2LineSubspace`), injectivity (`pg2LineSubspace_injective`), and surjectivity /
     uniqueness onto all 2-dimensional subspaces of `Fin 3 → F` (`exists_pg2LineSubspace_eq`,
     `existsUnique_pg2LineSubspace_eq`).
   - `card_pg2`: `Fintype.card (Projectivization F (Fin 3 → F)) = Fintype.card F ^ 2 +
     Fintype.card F + 1`.
   - `pg2LineBlock`: the finite block of projective points incident to `pg2LineSubspace L`
     (constructed without requiring `[DecidableEq F]` in signatures), with coordinate incidence
     (`mem_pg2LineBlock_mk_iff`), polarity symmetry (`mem_pg2LineBlock_comm`), uniform block size
     `q + 1` (`card_pg2LineBlock`), injectivity (`pg2LineBlock_injective`), unique line through
     any two distinct points (`existsUnique_pg2Line_through_pair`), and unique intersection point
     of any two distinct lines (`existsUnique_mem_pg2LineBlock_pair`).
2. **The projective-plane symmetric BIBD**:
   - `pg2Blocks F`: the block family `{pg2LineBlock L | L ∈ PG(2, F)}` of cardinality
     `q ^ 2 + q + 1` (`card_pg2Blocks`).
   - `isBIBD_pg2Blocks` and `isSymmetricBIBD_pg2Blocks`: `pg2Blocks F` is a symmetric
     `(q ^ 2 + q + 1, q + 1, 1)`-BIBD with point replication `q + 1`
     (`card_filter_mem_pg2Blocks`), distinct-line intersection `1` (`card_inter_pg2LineBlock`),
     and prime-power specialization `isSymmetricBIBD_pg2Blocks_galoisField`.
3. **Cyclic Singer representation**:
   - `exists_cyclic_singer_pg2Blocks` and `exists_cyclic_singer_pg2Blocks_galoisField`: for every
     finite field `F` with `q := Fintype.card F` and `N := q ^ 2 + q + 1`, there exist a point
     labeling `e : ZMod N ≃ Projectivization F (Fin 3 → F)` induced by a primitive element of the
     cubic extension field of order `q ^ 3` and a cyclic `(N, q + 1, 1)` Singer difference set
     `D : Finset (ZMod N)` whose cyclic development transports onto `pg2Blocks F`.
4. **Incidence matrix algebra and prescribed centered sample totals**:
   - `pg2IncidenceMatrix F`: the `N × N` `{0, 1}` block-by-point incidence matrix `A` on
     `Projectivization F (Fin 3 → F)`, satisfying `Aᵀ = A` (`pg2IncidenceMatrix_transpose_eq_self`),
     row and column sums `q + 1` (`row_sum_pg2IncidenceMatrix`, `col_sum_pg2IncidenceMatrix`),
     sample-total evaluation `(A *ᵥ y) L = ∑ P ∈ pg2LineBlock L, y P`
     (`mulVec_pg2IncidenceMatrix_apply`), and `A * Aᵀ = Aᵀ * A = q • 1 + J`
     (`pg2IncidenceMatrix_mul_transpose`, `pg2IncidenceMatrix_transpose_mul`).
   - `pg2PrescribedPop w`: the inverse population vector `y = q⁻¹ • (Aᵀ *ᵥ w)` (and permuted block
     assignments `w ∘ τ`), satisfying `A *ᵥ y = w`, `∑ P, y P = 0`, and
     `∑ P, (y P) ^ 2 = q⁻¹ * ∑ L, (w L) ^ 2` whenever `∑ L, w L = 0`.

## Main declarations

- `Projectivization.instFintypeProjectivization`
- `Projectivization.exists_prime_pow_card`, `Projectivization.card_galoisField`,
  `Projectivization.finrank_zmod_galoisField`, `Projectivization.nonempty_ringEquiv_of_card_eq`,
  `Projectivization.isPrimePow_iff_exists_finiteField`
- `Projectivization.pg2Dot`, `Projectivization.pg2DualEquiv`, `Projectivization.pg2LineSubspace`,
  `Projectivization.pg2LineSubspace_def`, `Projectivization.pg2LineSubspace_mk`,
  `Projectivization.mem_pg2LineSubspace_mk_iff`, `Projectivization.finrank_pg2LineSubspace`,
  `Projectivization.pg2LineSubspace_injective`, `Projectivization.exists_pg2LineSubspace_eq`,
  `Projectivization.existsUnique_pg2LineSubspace_eq`, `Projectivization.card_pg2`
- `Projectivization.pg2LineBlock`, `Projectivization.pg2LineBlock_def`,
  `Projectivization.mem_pg2LineBlock_iff`, `Projectivization.mem_pg2LineBlock_mk_iff`,
  `Projectivization.mem_pg2LineBlock_comm`, `Projectivization.card_pg2LineBlock`,
  `Projectivization.pg2LineBlock_injective`, `Projectivization.existsUnique_pg2Line_through_pair`,
  `Projectivization.existsUnique_mem_pg2LineBlock_pair`
- `Projectivization.pg2Blocks`, `Projectivization.pg2Blocks_def`,
  `Projectivization.mem_pg2Blocks_iff`, `Projectivization.pg2LineBlock_mem_pg2Blocks`,
  `Projectivization.card_pg2Blocks`, `Projectivization.isBIBD_pg2Blocks`,
  `Projectivization.isSymmetricBIBD_pg2Blocks`, `Projectivization.card_filter_mem_pg2Blocks`,
  `Projectivization.card_inter_pg2LineBlock`,
  `Projectivization.isSymmetricBIBD_pg2Blocks_galoisField`
- `Projectivization.exists_cyclic_singer_pg2Blocks`,
  `Projectivization.exists_cyclic_singer_pg2Blocks_galoisField`
- `Projectivization.pg2IncidenceMatrix`, `Projectivization.pg2IncidenceMatrix_def`,
  `Projectivization.pg2IncidenceMatrix_apply`, `Projectivization.pg2IncidenceMatrix_apply_of_mem`,
  `Projectivization.pg2IncidenceMatrix_apply_of_notMem`,
  `Projectivization.pg2IncidenceMatrix_transpose_eq_self`,
  `Projectivization.mulVec_pg2IncidenceMatrix_apply`,
  `Projectivization.mulVec_transpose_pg2IncidenceMatrix_apply`,
  `Projectivization.row_sum_pg2IncidenceMatrix`, `Projectivization.col_sum_pg2IncidenceMatrix`,
  `Projectivization.pg2IncidenceMatrix_mul_transpose`,
  `Projectivization.pg2IncidenceMatrix_transpose_mul`
- `Projectivization.pg2PrescribedPop`, `Projectivization.pg2PrescribedPop_def`,
  `Projectivization.pg2PrescribedPop_apply`,
  `Projectivization.pg2PrescribedPop_apply_pg2LineBlock`,
  `Projectivization.pg2IncidenceMatrix_mulVec_pg2PrescribedPop`,
  `Projectivization.sum_pg2LineBlock_pg2PrescribedPop`,
  `Projectivization.sum_pg2PrescribedPop`, `Projectivization.sum_sq_pg2PrescribedPop`,
  `Projectivization.pg2IncidenceMatrix_mulVec_pg2PrescribedPop_comp_equiv`,
  `Projectivization.sum_pg2PrescribedPop_comp_equiv`,
  `Projectivization.sum_sq_pg2PrescribedPop_comp_equiv`

## Source correspondence

- `main_2026Oct6.tex` (`arXiv:2610.09168v1`):
  - Section 3, Finite fields & $PG(2, q)$:
    `exists_prime_pow_card`, `card_galoisField`, `finrank_zmod_galoisField`,
    `nonempty_ringEquiv_of_card_eq`, `isPrimePow_iff_exists_finiteField`,
    `instFintypeProjectivization`, `pg2LineSubspace`, `finrank_pg2LineSubspace`,
    `pg2LineSubspace_injective`, `exists_pg2LineSubspace_eq`, `card_pg2`, `pg2LineBlock`,
    `card_pg2LineBlock`, `pg2LineBlock_injective`, `existsUnique_pg2Line_through_pair`,
    `existsUnique_mem_pg2LineBlock_pair`.
  - Subsection `\label{subsec:BIBD}`:
    `pg2Blocks`, `card_pg2Blocks`, `isBIBD_pg2Blocks`, `isSymmetricBIBD_pg2Blocks`,
    `card_filter_mem_pg2Blocks`, `card_inter_pg2LineBlock`,
    `isSymmetricBIBD_pg2Blocks_galoisField`.
  - Subsection `\label{subsec:cyclic}`:
    `exists_cyclic_singer_pg2Blocks`, `exists_cyclic_singer_pg2Blocks_galoisField`.
  - Section 4, Prescribing the BIBD sample totals:
    `pg2IncidenceMatrix`, `pg2IncidenceMatrix_transpose_eq_self`,
    `mulVec_pg2IncidenceMatrix_apply`, `row_sum_pg2IncidenceMatrix`,
    `col_sum_pg2IncidenceMatrix`, `pg2IncidenceMatrix_mul_transpose`,
    `pg2IncidenceMatrix_transpose_mul`, `pg2PrescribedPop`, `pg2PrescribedPop_apply`,
    `pg2PrescribedPop_apply_pg2LineBlock`, `pg2IncidenceMatrix_mulVec_pg2PrescribedPop`,
    `sum_pg2LineBlock_pg2PrescribedPop`, `sum_pg2PrescribedPop`, `sum_sq_pg2PrescribedPop`,
    `pg2IncidenceMatrix_mulVec_pg2PrescribedPop_comp_equiv`,
    `sum_pg2PrescribedPop_comp_equiv`, `sum_sq_pg2PrescribedPop_comp_equiv`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2610_09168

open Projectivization

/-! ### 1. Finite Fields and Projective Plane $PG(2, F)$ Points, Lines, and Cardinalities -/

section FintypeInstance

/-- Canonical `Fintype` instance on the projectivization `Projectivization K V` of a finite
module `V` over a division ring `K`. -/
noncomputable scoped instance instFintypeProjectivization {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] [Finite V] : Fintype (Projectivization K V) :=
  Fintype.ofFinite _

end FintypeInstance

section FiniteFields

/-- Every finite field `F` has prime-power cardinality `Fintype.card F = p ^ m` for a prime `p`
and positive integer `m ≥ 1`. -/
theorem exists_prime_pow_card (F : Type*) [Field F] [Fintype F] :
    ∃ p m : ℕ, p.Prime ∧ 1 ≤ m ∧ Fintype.card F = p ^ m := by
  obtain ⟨p, _⟩ := CharP.exists F
  obtain ⟨m, hp, hcard⟩ := FiniteField.card F p
  exact ⟨p, m, hp, m.pos, hcard⟩

/-- For any prime `p` and `1 ≤ m`, `GaloisField p m` has cardinality `p ^ m`. -/
theorem card_galoisField (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Nat.card (GaloisField p m) = p ^ m :=
  GaloisField.card p m (by omega)

/-- For any prime `p` and `1 ≤ m`, `GaloisField p m` has `ZMod p`-vector space dimension `m`. -/
theorem finrank_zmod_galoisField (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    Module.finrank (ZMod p) (GaloisField p m) = m :=
  GaloisField.finrank p (by omega)

/-- Any two finite fields of the same cardinality are isomorphic as rings. -/
theorem nonempty_ringEquiv_of_card_eq {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Field F₂]
    [Fintype F₂] (hcard : Fintype.card F₁ = Fintype.card F₂) : Nonempty (F₁ ≃+* F₂) :=
  ⟨FiniteField.ringEquivOfCardEq hcard⟩

/-- A natural number `q` is the cardinality of some finite field if and only if `IsPrimePow q`. -/
theorem isPrimePow_iff_exists_finiteField {q : ℕ} :
    IsPrimePow q ↔ ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = q := by
  refine ⟨fun hq ↦ ?_, ?_⟩
  · obtain ⟨p, m, hp, hm, rfl⟩ := (isPrimePow_nat_iff q).mp hq
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
    refine ⟨GaloisField p m, inferInstance, inferInstance, ?_⟩
    rw [Fintype.card_eq_nat_card, GaloisField.card p m hm.ne']
  · rintro ⟨F, hField, hFin, rfl⟩
    obtain ⟨p, m, hp, hm, hcard⟩ := @exists_prime_pow_card F hField hFin
    exact hcard ▸ hp.isPrimePow.pow (by omega)

end FiniteFields

section PG2Geometry

variable {F : Type*} [Field F]

/-- Standard symmetric bilinear dot product `x 0 * y 0 + x 1 * y 1 + x 2 * y 2` on `Fin 3 → F`,
realizing `(Fin 3 → F) →ₗ[F] Module.Dual F (Fin 3 → F)`. -/
def pg2Dot : (Fin 3 → F) →ₗ[F] Module.Dual F (Fin 3 → F) where
  toFun x :=
    { toFun := fun y ↦ x 0 * y 0 + x 1 * y 1 + x 2 * y 2
      map_add' := fun y z ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c y ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' x y := LinearMap.ext fun z ↦ by
    change (x + y) 0 * z 0 + (x + y) 1 * z 1 + (x + y) 2 * z 2 =
      (x 0 * z 0 + x 1 * z 1 + x 2 * z 2) + (y 0 * z 0 + y 1 * z 1 + y 2 * z 2)
    simp only [Pi.add_apply]; ring
  map_smul' c x := LinearMap.ext fun z ↦ by
    change (c • x) 0 * z 0 + (c • x) 1 * z 1 + (c • x) 2 * z 2 =
      c * (x 0 * z 0 + x 1 * z 1 + x 2 * z 2)
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Definitional evaluation of `Projectivization.pg2Dot`. -/
@[simp, grind =]
lemma pg2Dot_apply (x y : Fin 3 → F) :
    pg2Dot x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := rfl

/-- Symmetry of the dot product `pg2Dot x y = pg2Dot y x`. -/
lemma pg2Dot_comm (x y : Fin 3 → F) : pg2Dot x y = pg2Dot y x := by
  simp only [pg2Dot_apply]; ring

/-- `pg2Dot` is injective on `Fin 3 → F`. -/
lemma pg2Dot_injective : Function.Injective (pg2Dot (F := F)) := by
  intro x y hxy
  ext i
  fin_cases i
  · simpa [pg2Dot_apply] using LinearMap.congr_fun hxy ![1, 0, 0]
  · simpa [pg2Dot_apply] using LinearMap.congr_fun hxy ![0, 1, 0]
  · simpa [pg2Dot_apply] using LinearMap.congr_fun hxy ![0, 0, 1]

/-- Explicit linear equivalence `(Fin 3 → F) ≃ₗ[F] Module.Dual F (Fin 3 → F)` induced by
`pg2Dot`, with inverse `f ↦ ![f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1]]`. -/
def pg2DualEquiv : (Fin 3 → F) ≃ₗ[F] Module.Dual F (Fin 3 → F) :=
  LinearEquiv.ofLinearMap pg2Dot
    { toFun := fun f ↦ ![f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1]]
      map_add' := fun f g ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c f ↦ by ext i; fin_cases i <;> simp }
    (LinearMap.ext fun f ↦ LinearMap.ext fun y ↦ by
      have hy : y = y 0 • ![1, 0, 0] + y 1 • ![0, 1, 0] + y 2 • ![0, 0, 1] := by
        ext i; fin_cases i <;> simp
      have hfy : f y = y 0 * f ![1, 0, 0] + y 1 * f ![0, 1, 0] + y 2 * f ![0, 0, 1] := by
        conv_lhs => rw [hy]
        simp only [map_add, map_smul, smul_eq_mul]
      change ![f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1]] 0 * y 0 +
          ![f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1]] 1 * y 1 +
          ![f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1]] 2 * y 2 = f y
      rw [hfy, show ![f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1]] 0 = f ![1, 0, 0] from rfl,
        show ![f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1]] 1 = f ![0, 1, 0] from rfl,
        show ![f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1]] 2 = f ![0, 0, 1] from rfl]
      ring)
    (LinearMap.ext fun x ↦ by
      ext i; fin_cases i <;> simp [pg2Dot_apply])

/-- The 2-dimensional line subspace
`L_x = {y ∈ (Fin 3 → F) | x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0}` associated to a projective
ray `L : Projectivization F (Fin 3 → F)`. -/
def pg2LineSubspace (L : Projectivization F (Fin 3 → F)) : Submodule F (Fin 3 → F) :=
  Projectivization.lift (fun x ↦ LinearMap.ker (pg2Dot x.1)) (by
    rintro ⟨x, hx⟩ ⟨z, _⟩ c (hxz : x = c • z)
    have hc : c ≠ 0 := by rintro rfl; exact hx (by simpa using hxz)
    ext y
    change pg2Dot x y = 0 ↔ pg2Dot z y = 0
    rw [hxz, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc]) L

/-- Definitional unfolding of `Projectivization.pg2LineSubspace`. -/
lemma pg2LineSubspace_def (L : Projectivization F (Fin 3 → F)) :
    pg2LineSubspace L =
      Projectivization.lift (fun x ↦ LinearMap.ker (pg2Dot x.1)) (by
        rintro ⟨x, hx⟩ ⟨z, _⟩ c (hxz : x = c • z)
        have hc : c ≠ 0 := by rintro rfl; exact hx (by simpa using hxz)
        ext y
        change pg2Dot x y = 0 ↔ pg2Dot z y = 0
        rw [hxz, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc]) L :=
  rfl

/-- Evaluation of `pg2LineSubspace` on a homogeneous representative `Projectivization.mk F x hx`. -/
@[simp, grind =]
theorem pg2LineSubspace_mk (x : Fin 3 → F) (hx : x ≠ 0) :
    pg2LineSubspace (Projectivization.mk F x hx) = LinearMap.ker (pg2Dot x) := rfl

/-- Coordinate characterization of membership in `pg2LineSubspace (Projectivization.mk F x hx)`. -/
@[grind =]
theorem mem_pg2LineSubspace_mk_iff {x : Fin 3 → F} (hx : x ≠ 0) {y : Fin 3 → F} :
    y ∈ pg2LineSubspace (Projectivization.mk F x hx) ↔ x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0 :=
  Iff.rfl

private lemma pg2LineSubspace_eq_hyperplaneOfDualRay (L : Projectivization F (Fin 3 → F)) :
    pg2LineSubspace L =
      Finset.hyperplaneOfDualRay (Projectivization.map pg2Dot pg2Dot_injective L) := by
  induction L using Projectivization.ind with | h x hx => rfl

/-- Every line subspace `pg2LineSubspace L` in `Fin 3 → F` has dimension `2`. -/
theorem finrank_pg2LineSubspace (L : Projectivization F (Fin 3 → F)) :
    Module.finrank F (pg2LineSubspace L) = 2 := by
  induction L using Projectivization.ind with | h x hx =>
  rw [pg2LineSubspace_mk]
  have hne : pg2Dot x ≠ 0 := fun h0 ↦ hx (pg2Dot_injective (h0.trans pg2Dot.map_zero.symm))
  have hsurj : Function.Surjective (pg2Dot x) := by
    have hex : ∃ v : Fin 3 → F, pg2Dot x v ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
    rcases hex with ⟨v₀, hv₀⟩
    intro c
    refine ⟨(c * (pg2Dot x v₀)⁻¹) • v₀, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
  have hnull := LinearMap.finrank_range_add_finrank_ker (pg2Dot x)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fin_fun] at hnull
  omega

/-- `pg2LineSubspace` is injective on `Projectivization F (Fin 3 → F)`. -/
theorem pg2LineSubspace_injective :
    Function.Injective (pg2LineSubspace (F := F)) := by
  intro L₁ L₂ h
  rw [pg2LineSubspace_eq_hyperplaneOfDualRay, pg2LineSubspace_eq_hyperplaneOfDualRay] at h
  exact Projectivization.map_injective pg2Dot pg2Dot_injective
    (Finset.hyperplaneOfDualRay_injective h)

/-- Every 2-dimensional subspace `W` of `Fin 3 → F` equals `pg2LineSubspace L` for some
projective ray `L : Projectivization F (Fin 3 → F)`. -/
theorem exists_pg2LineSubspace_eq {W : Submodule F (Fin 3 → F)}
    (hW : Module.finrank F W = 2) :
    ∃ L : Projectivization F (Fin 3 → F), pg2LineSubspace L = W := by
  obtain ⟨p, hp⟩ := Finset.exists_hyperplaneOfDualRay_eq (s := 2)
    (Module.finrank_fin_fun F) hW
  induction p using Projectivization.ind with | h f hf =>
  let x : Fin 3 → F := pg2DualEquiv.symm f
  have hx : x ≠ 0 := by simpa [x] using hf
  have hfx : pg2Dot x = f := pg2DualEquiv.apply_symm_apply f
  refine ⟨Projectivization.mk F x hx, ?_⟩
  rw [pg2LineSubspace_mk, hfx]
  simpa using hp

/-- Every 2-dimensional subspace `W` of `Fin 3 → F` equals `pg2LineSubspace L` for a unique
projective ray `L : Projectivization F (Fin 3 → F)`. -/
theorem existsUnique_pg2LineSubspace_eq {W : Submodule F (Fin 3 → F)}
    (hW : Module.finrank F W = 2) :
    ∃! L : Projectivization F (Fin 3 → F), pg2LineSubspace L = W := by
  obtain ⟨L, hL⟩ := exists_pg2LineSubspace_eq hW
  exact ⟨L, hL, fun L' hL' ↦ pg2LineSubspace_injective (hL'.trans hL.symm)⟩

end PG2Geometry

section PG2FiniteGeometry

variable {F : Type*} [Field F] [Fintype F]

/-- The projective plane `Projectivization F (Fin 3 → F)` over a finite field `F` of cardinality
`q = Fintype.card F` has `q ^ 2 + q + 1` projective points. -/
theorem card_pg2 :
    Fintype.card (Projectivization F (Fin 3 → F)) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  have hc := Projectivization.card_of_finrank F (Fin 3 → F) (Module.finrank_fin_fun F)
  simp only [Nat.card_eq_fintype_card, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton, pow_zero, pow_one] at hc
  linarith

/-- The finite block of projective points incident to the projective line `L`, consisting of all
`P : Projectivization F (Fin 3 → F)` with `P.submodule ≤ pg2LineSubspace L`. -/
noncomputable def pg2LineBlock (L : Projectivization F (Fin 3 → F)) :
    Finset (Projectivization F (Fin 3 → F)) :=
  let _ := Classical.decPred fun P : Projectivization F (Fin 3 → F) ↦
    P.submodule ≤ pg2LineSubspace L
  Finset.univ.filter fun P ↦ P.submodule ≤ pg2LineSubspace L

/-- Definitional unfolding of `Projectivization.pg2LineBlock`. -/
lemma pg2LineBlock_def (L : Projectivization F (Fin 3 → F)) :
    pg2LineBlock L =
      (let _ := Classical.decPred fun P : Projectivization F (Fin 3 → F) ↦
        P.submodule ≤ pg2LineSubspace L
      Finset.univ.filter fun P ↦ P.submodule ≤ pg2LineSubspace L) := rfl

/-- Point-line incidence characterization: `P ∈ pg2LineBlock L ↔ P.submodule ≤ pg2LineSubspace L`.
-/
@[simp, grind =]
theorem mem_pg2LineBlock_iff {P L : Projectivization F (Fin 3 → F)} :
    P ∈ pg2LineBlock L ↔ P.submodule ≤ pg2LineSubspace L := by
  let _ := Classical.decPred fun Q : Projectivization F (Fin 3 → F) ↦
    Q.submodule ≤ pg2LineSubspace L
  change P ∈ Finset.univ.filter (fun Q ↦ Q.submodule ≤ pg2LineSubspace L) ↔ _
  simp

/-- Homogeneous coordinate characterization of point-line incidence in $PG(2, F)$:
`[y] ∈ pg2LineBlock [x] ↔ x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0`. -/
@[grind =]
theorem mem_pg2LineBlock_mk_iff {x y : Fin 3 → F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Projectivization.mk F y hy ∈ pg2LineBlock (Projectivization.mk F x hx) ↔
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 = 0 := by
  rw [mem_pg2LineBlock_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem,
    mem_pg2LineSubspace_mk_iff]

/-- Polarity symmetry of point-line incidence in $PG(2, F)$:
`P ∈ pg2LineBlock L ↔ L ∈ pg2LineBlock P`. -/
theorem mem_pg2LineBlock_comm {P L : Projectivization F (Fin 3 → F)} :
    P ∈ pg2LineBlock L ↔ L ∈ pg2LineBlock P := by
  induction P using Projectivization.ind with | h y hy =>
  induction L using Projectivization.ind with | h x hx =>
  rw [mem_pg2LineBlock_mk_iff, mem_pg2LineBlock_mk_iff]
  constructor <;> (intro h; linear_combination h)

/-- Every projective line block `pg2LineBlock L` in $PG(2, F)$ contains `Fintype.card F + 1`
projective points. -/
@[simp, grind =]
theorem card_pg2LineBlock (L : Projectivization F (Fin 3 → F)) :
    #(pg2LineBlock L) = Fintype.card F + 1 := by
  let W := pg2LineSubspace L
  have hcardW : Fintype.card (Projectivization F W) = Fintype.card F + 1 := by
    have hc := Projectivization.card_of_finrank_two F W (finrank_pg2LineSubspace L)
    simpa only [Nat.card_eq_fintype_card] using hc
  rw [← hcardW, ← Finset.card_univ (α := Projectivization F W)]
  let inc : Projectivization F W → Projectivization F (Fin 3 → F) :=
    Projectivization.map W.subtype Subtype.val_injective
  have hinc_inj : Function.Injective inc :=
    Projectivization.map_injective W.subtype Subtype.val_injective
  symm
  refine Finset.card_bij (fun p _ ↦ inc p) ?_ (fun _ _ _ _ h ↦ hinc_inj h) ?_
  · intro p _
    induction p using Projectivization.ind with | h w hw =>
    rw [mem_pg2LineBlock_iff]
    change (Projectivization.mk F w.1 (by simpa using hw)).submodule ≤ W
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact w.2
  · intro P hP
    rw [mem_pg2LineBlock_iff] at hP
    induction P using Projectivization.ind with | h v hv =>
    rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hP
    have hvW : (⟨v, hP⟩ : W) ≠ 0 := fun h0 ↦ hv (congrArg Subtype.val h0)
    exact ⟨Projectivization.mk F ⟨v, hP⟩ hvW, Finset.mem_univ _, rfl⟩

/-- `pg2LineBlock` is injective on `Projectivization F (Fin 3 → F)`. -/
theorem pg2LineBlock_injective :
    Function.Injective (pg2LineBlock (F := F)) := by
  intro L₁ L₂ h
  apply pg2LineSubspace_injective
  ext v
  by_cases hv : v = 0
  · subst hv; simp
  · have hmem := Finset.ext_iff.mp h (Projectivization.mk F v hv)
    simpa [mem_pg2LineBlock_iff, Submodule.span_singleton_le_iff_mem] using hmem

/-- Every pair of distinct projective points `P₁ ≠ P₂` in $PG(2, F)$ lies on a unique projective
line `L`. -/
theorem existsUnique_pg2Line_through_pair {P₁ P₂ : Projectivization F (Fin 3 → F)}
    (hne : P₁ ≠ P₂) :
    ∃! L : Projectivization F (Fin 3 → F), P₁ ∈ pg2LineBlock L ∧ P₂ ∈ pg2LineBlock L := by
  let W : Submodule F (Fin 3 → F) := P₁.submodule ⊔ P₂.submodule
  have hlt : P₁.submodule < W := by
    refine lt_of_le_of_ne le_sup_left fun heq ↦ hne ?_
    have hle : P₂.submodule ≤ P₁.submodule := heq ▸ le_sup_right
    exact (Projectivization.submodule_injective (Submodule.eq_of_le_of_finrank_eq hle
      ((P₂.finrank_submodule).trans (P₁.finrank_submodule).symm))).symm
  have hdim_gt : 1 < Module.finrank F W :=
    P₁.finrank_submodule ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hgrass : Module.finrank F W +
      Module.finrank F (P₁.submodule ⊓ P₂.submodule : Submodule F (Fin 3 → F)) = 1 + 1 := by
    simpa only [W, P₁.finrank_submodule, P₂.finrank_submodule] using
      Submodule.finrank_sup_add_finrank_inf_eq P₁.submodule P₂.submodule
  have hdimW : Module.finrank F W = 2 := by omega
  obtain ⟨L, hL, hL_uniq⟩ := existsUnique_pg2LineSubspace_eq hdimW
  refine ⟨L, ?_, fun L' ⟨h₁, h₂⟩ ↦ hL_uniq L' ?_⟩
  · dsimp only
    rw [mem_pg2LineBlock_iff, mem_pg2LineBlock_iff, hL]
    exact ⟨le_sup_left, le_sup_right⟩
  · rw [mem_pg2LineBlock_iff] at h₁ h₂
    exact (Submodule.eq_of_le_of_finrank_eq (sup_le h₁ h₂)
      (hdimW.trans (finrank_pg2LineSubspace L').symm)).symm

/-- Dual statement: any two distinct projective lines `L₁ ≠ L₂` in $PG(2, F)$ meet in a unique
projective point `P`. -/
theorem existsUnique_mem_pg2LineBlock_pair {L₁ L₂ : Projectivization F (Fin 3 → F)}
    (hne : L₁ ≠ L₂) :
    ∃! P : Projectivization F (Fin 3 → F), P ∈ pg2LineBlock L₁ ∧ P ∈ pg2LineBlock L₂ := by
  simpa only [mem_pg2LineBlock_comm (L := L₁), mem_pg2LineBlock_comm (L := L₂)] using
    existsUnique_pg2Line_through_pair hne

end PG2FiniteGeometry

/-! ### 2. The Projective-Plane Symmetric BIBD -/

section PG2SymmetricBIBD

variable {F : Type*} [Field F] [Fintype F]

variable (F) in
/-- The family of all `q ^ 2 + q + 1` projective line blocks in $PG(2, F)$, defined via
`Finset.univ.map ⟨pg2LineBlock, pg2LineBlock_injective⟩` without requiring `[DecidableEq F]`. -/
noncomputable def pg2Blocks : Finset (Finset (Projectivization F (Fin 3 → F))) :=
  Finset.univ.map ⟨pg2LineBlock, pg2LineBlock_injective⟩

variable (F) in
/-- Definitional unfolding of `Projectivization.pg2Blocks`. -/
lemma pg2Blocks_def :
    pg2Blocks F = Finset.univ.map ⟨pg2LineBlock, pg2LineBlock_injective⟩ := rfl

/-- Membership characterization for `Projectivization.pg2Blocks F`. -/
@[simp, grind =]
theorem mem_pg2Blocks_iff {β : Finset (Projectivization F (Fin 3 → F))} :
    β ∈ pg2Blocks F ↔ ∃ L : Projectivization F (Fin 3 → F), pg2LineBlock L = β := by
  simp [pg2Blocks]

/-- Every projective line block `pg2LineBlock L` belongs to `pg2Blocks F`. -/
theorem pg2LineBlock_mem_pg2Blocks (L : Projectivization F (Fin 3 → F)) :
    pg2LineBlock L ∈ pg2Blocks F :=
  mem_pg2Blocks_iff.mpr ⟨L, rfl⟩

/-- The block family `pg2Blocks F` contains `Fintype.card F ^ 2 + Fintype.card F + 1` blocks. -/
@[simp, grind =]
theorem card_pg2Blocks :
    #(pg2Blocks F) = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [pg2Blocks, Finset.card_map, Finset.card_univ, card_pg2]

/-- The projective line blocks `pg2Blocks F` form a `(q ^ 2 + q + 1, q + 1, 1)`-BIBD on
`Projectivization F (Fin 3 → F)`. -/
theorem isBIBD_pg2Blocks :
    (pg2Blocks F).IsBIBD (Fintype.card F ^ 2 + Fintype.card F + 1) (Fintype.card F + 1) 1 := by
  classical
  rw [Finset.isBIBD_iff]
  refine ⟨card_pg2, Nat.one_pos, fun β hβ ↦ ?_, fun T hT ↦ ?_⟩
  · rcases mem_pg2Blocks_iff.mp hβ with ⟨L, rfl⟩
    exact card_pg2LineBlock L
  · obtain ⟨P₁, P₂, hne, rfl⟩ := Finset.card_eq_two.mp hT
    obtain ⟨L, ⟨h₁, h₂⟩, huniq⟩ := existsUnique_pg2Line_through_pair hne
    rw [Finset.card_eq_one]
    refine ⟨pg2LineBlock L, ?_⟩
    ext β
    simp only [Finset.mem_filter, mem_pg2Blocks_iff, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨L', rfl⟩, h₁', h₂'⟩
      exact congrArg pg2LineBlock (huniq L' ⟨h₁', h₂'⟩)
    · rintro rfl
      exact ⟨⟨L, rfl⟩, h₁, h₂⟩

/-- The projective line blocks `pg2Blocks F` form a symmetric `(q ^ 2 + q + 1, q + 1, 1)`-BIBD on
`Projectivization F (Fin 3 → F)`. -/
theorem isSymmetricBIBD_pg2Blocks :
    (pg2Blocks F).IsSymmetricBIBD
      (Fintype.card F ^ 2 + Fintype.card F + 1) (Fintype.card F + 1) 1 :=
  ⟨isBIBD_pg2Blocks, card_pg2Blocks⟩

/-- Every projective point `P` in $PG(2, F)$ appears in `Fintype.card F + 1` blocks of
`pg2Blocks F` (replication parameter `R = q + 1`). -/
theorem card_filter_mem_pg2Blocks [DecidableEq (Projectivization F (Fin 3 → F))]
    (P : Projectivization F (Fin 3 → F)) :
    #((pg2Blocks F).filter (P ∈ ·)) = Fintype.card F + 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact isSymmetricBIBD_pg2Blocks.card_filter_mem_eq (by nlinarith) P

/-- Any two distinct projective line blocks `pg2LineBlock L₁` and `pg2LineBlock L₂` (`L₁ ≠ L₂`)
intersect in a single projective point. -/
theorem card_inter_pg2LineBlock [DecidableEq (Projectivization F (Fin 3 → F))]
    {L₁ L₂ : Projectivization F (Fin 3 → F)} (hne : L₁ ≠ L₂) :
    #(pg2LineBlock L₁ ∩ pg2LineBlock L₂) = 1 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact isSymmetricBIBD_pg2Blocks.card_inter_eq (by nlinarith)
    (pg2LineBlock_mem_pg2Blocks L₁) (pg2LineBlock_mem_pg2Blocks L₂)
    (pg2LineBlock_injective.ne hne)

/-- Prime-power specialization of `isSymmetricBIBD_pg2Blocks` on `GaloisField p m` for prime `p`
and `1 ≤ m`: `pg2Blocks (GaloisField p m)` is a symmetric
`((p ^ m) ^ 2 + p ^ m + 1, p ^ m + 1, 1)`-BIBD. -/
theorem isSymmetricBIBD_pg2Blocks_galoisField (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
    (pg2Blocks (GaloisField p m)).IsSymmetricBIBD
      ((p ^ m) ^ 2 + p ^ m + 1) (p ^ m + 1) 1 := by
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p m (by omega)]
  simpa only [hcard] using isSymmetricBIBD_pg2Blocks (F := GaloisField p m)

end PG2SymmetricBIBD

/-! ### 3. Cyclic Singer Representation of $PG(2, F)$ -/

section CyclicSingerRepresentation

private lemma exists_irreducible_cubic (F : Type*) [Field F] [Finite F] :
    ∃ P : Polynomial F, P.Monic ∧ P.natDegree = 3 ∧ Irreducible P := by
  open Polynomial in
  let Φ : F × F × F → F × F × F := fun ⟨r, b₁, b₀⟩ ↦ (-r + b₁, -r * b₁ + b₀, -r * b₀)
  have hnot_inj : ¬ Function.Injective Φ := by
    intro hinj
    let p₁ : F × F × F := (0, -1, 0)
    let p₂ : F × F × F := (1, 0, 0)
    have hEq : Φ p₁ = Φ p₂ := by simp [Φ, p₁, p₂]
    exact zero_ne_one (congrArg Prod.fst (@hinj p₁ p₂ hEq))
  obtain ⟨⟨c₂, c₁, c₀⟩, hc⟩ := not_forall.mp (mt Finite.injective_iff_surjective.mpr hnot_inj)
  let P : Polynomial F := C 1 * X ^ 3 + C c₂ * X ^ 2 + C c₁ * X + C c₀
  have hmon : P.Monic := by rw [Monic, leadingCoeff_cubic one_ne_zero]
  have hdeg : P.natDegree = 3 := natDegree_cubic one_ne_zero
  have hno_root : ∀ r : F, ¬ P.IsRoot r := by
    intro r hr
    rw [IsRoot.def] at hr
    simp only [P, eval_add, eval_mul, eval_pow, eval_C, eval_X, one_mul] at hr
    refine hc ⟨(r, c₂ + r, c₁ + r * (c₂ + r)), ?_⟩
    ext
    · dsimp [Φ]; ring
    · dsimp [Φ]; ring
    · dsimp [Φ]; linear_combination -hr
  exact ⟨P, hmon, hdeg, irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide)
    hno_root⟩

private lemma pow_mem_range_algebraMap_iff_dvd {F E : Type*} [Field F] [Fintype F] [Field E]
    [Fintype E] [Algebra F E] (hcardE : Fintype.card E = Fintype.card F ^ 3)
    {θ : Eˣ} (hθ : Subgroup.zpowers θ = ⊤) (r : ℤ) :
    ((θ ^ r : Eˣ) : E) ∈ Set.range (algebraMap F E) ↔
      ((Fintype.card F ^ 2 + Fintype.card F + 1 : ℕ) : ℤ) ∣ r := by
  classical
  open Polynomial in
  let q := Fintype.card F
  let N := q ^ 2 + q + 1
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq3_sub : q ^ 3 - 1 = N * (q - 1) := by
    have hq1 : 1 ≤ q := by omega
    have hq3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q hq1
    dsimp [N]; zify [hq1, hq3]; ring
  have hord : orderOf θ = N * (q - 1) := by
    rw [orderOf_eq_card_of_zpowers_eq_top hθ, Nat.card_eq_fintype_card, Fintype.card_units, hcardE,
      hq3_sub]
  have hmem_iff : ∀ {z : E}, z ≠ 0 → (z ∈ Set.range (algebraMap F E) ↔ z ^ (q - 1) = 1) := by
    intro z hz
    refine ⟨?_, fun hpow ↦ ?_⟩
    · rintro ⟨c, rfl⟩
      have hc : c ≠ 0 := fun h ↦ hz (by simp [h])
      rw [← map_pow, FiniteField.pow_card_sub_one_eq_one c hc, map_one]
    · let Q : Polynomial E := X ^ (q - 1) - C 1
      have hQ0 : Q ≠ 0 := X_pow_sub_C_ne_zero (by omega) 1
      let S : Finset E := (Finset.univ.erase (0 : F)).image (algebraMap F E)
      have hS_sub : S.val ⊆ Q.roots := by
        intro y hy
        rw [Finset.mem_val, Finset.mem_image] at hy
        rcases hy with ⟨c, hc, rfl⟩
        rw [mem_roots hQ0, IsRoot.def]
        simp only [Q, eval_sub, eval_pow, eval_X, eval_C]
        rw [← map_pow, FiniteField.pow_card_sub_one_eq_one c (Finset.mem_erase.mp hc).1,
          map_one, sub_self]
      have hcardS : Multiset.card S.val = q - 1 := by
        change #S = q - 1
        rw [Finset.card_image_of_injective _ (algebraMap F E).injective,
          Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
      have hEq : S.val = Q.roots := Multiset.eq_of_le_of_card_le
        ((Multiset.le_iff_subset S.nodup).mpr hS_sub)
        (((card_roots' Q).trans_eq (natDegree_X_pow_sub_C 1)).trans_eq hcardS.symm)
      have hz_root : z ∈ Q.roots := by
        rw [mem_roots hQ0, IsRoot.def]
        simp only [Q, eval_sub, eval_pow, eval_X, eval_C, hpow, sub_self]
      rw [← hEq, Finset.mem_val, Finset.mem_image] at hz_root
      rcases hz_root with ⟨c, -, rfl⟩
      exact ⟨c, rfl⟩
  rw [hmem_iff (Units.ne_zero (θ ^ r))]
  have hpow : (((θ ^ r : Eˣ) : E) ^ (q - 1) = 1) ↔ θ ^ (r * (q - 1 : ℕ)) = 1 := by
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one, ← zpow_natCast (θ ^ r), ← zpow_mul]
  rw [hpow, ← orderOf_dvd_iff_zpow_eq_one, hord, Nat.cast_mul]
  exact mul_dvd_mul_iff_right (by omega : ((q - 1 : ℕ) : ℤ) ≠ 0)

/-- **Cyclic Singer Representation of $PG(2, F)$**: for every finite field `F` of cardinality
`q = Fintype.card F` with `N = q ^ 2 + q + 1`, there exist a cyclic point labeling
`e : ZMod N ≃ Projectivization F (Fin 3 → F)` and a Singer `(N, q + 1, 1)`-difference set
`D : Finset (ZMod N)` whose cyclic development `{D + j | j ∈ ZMod N}` maps onto `pg2Blocks F`
under `e`. -/
theorem exists_cyclic_singer_pg2Blocks (F : Type*) [Field F] [Fintype F] :
    let q := Fintype.card F
    let N := q ^ 2 + q + 1
    ∃ (e : ZMod N ≃ Projectivization F (Fin 3 → F)) (D : Finset (ZMod N)),
      D.IsDifferenceSet N (q + 1) 1 ∧
      D.differenceSetDevelopment.map (Finset.mapEmbedding e.toEmbedding).toEmbedding =
        pg2Blocks F := by
  classical
  intro q N
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let _ : NeZero N := ⟨by dsimp [N]; positivity⟩
  obtain ⟨P, hmon, hdeg, hirr⟩ := exists_irreducible_cubic F
  let _ : Fact (Irreducible P) := ⟨hirr⟩
  let E := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis hmon.ne_zero
  let _ : Fintype E := Fintype.ofEquiv (Fin P.natDegree → F) pb.basis.equivFun.symm.toEquiv
  have _ : Module.Free F E := .of_basis pb.basis
  have _ : Module.Finite F E := .of_basis pb.basis
  have hdimE : Module.finrank F E = 3 :=
    (PowerBasis.finrank pb).trans ((AdjoinRoot.powerBasis_dim hmon.ne_zero).trans hdeg)
  have hcardE : Fintype.card E = q ^ 3 := by
    rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin,
      AdjoinRoot.powerBasis_dim hmon.ne_zero, hdeg]
  let φ : E ≃ₗ[F] (Fin 3 → F) :=
    LinearEquiv.ofFinrankEq E (Fin 3 → F) (hdimE.trans (Module.finrank_fin_fun F).symm)
  obtain ⟨θ, hθ⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Eˣ)
  have hθN_mem : ((θ ^ N : Eˣ) : E) ∈ Set.range (algebraMap F E) := by
    have h := (pow_mem_range_algebraMap_iff_dvd hcardE hθ (N : ℤ)).mpr (dvd_refl _)
    rwa [zpow_natCast] at h
  obtain ⟨cN, hcN⟩ := hθN_mem
  let pt : ℕ → Projectivization F (Fin 3 → F) := fun r ↦
    Projectivization.mk F (φ ((θ : E) ^ r))
      (fun h0 ↦ pow_ne_zero r θ.ne_zero (φ.map_eq_zero_iff.mp h0))
  have hpt_add_N : ∀ r : ℕ, pt (r + N) = pt r := fun r ↦ by
    dsimp [pt]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨cN, ?_⟩
    rw [← LinearEquiv.map_smul]
    congr 1
    rw [Algebra.smul_def, hcN, Units.val_pow_eq_pow_val, ← pow_add, add_comm N r]
  have hpt_mod : ∀ r : ℕ, pt r = pt (r % N) := fun r ↦ by
    have hmul : ∀ m t : ℕ, pt (m + N * t) = pt m := fun m t ↦ by
      induction t with
      | zero => simp
      | succ t ih => rw [Nat.mul_succ, ← add_assoc, hpt_add_N, ih]
    conv_lhs => rw [(Nat.mod_add_div r N).symm]
    exact hmul (r % N) (r / N)
  let f : ZMod N → Projectivization F (Fin 3 → F) := fun j ↦ pt j.val
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ heq
    dsimp [f, pt] at heq
    rw [Projectivization.mk_eq_mk_iff'] at heq
    rcases heq with ⟨a, ha⟩
    rw [← LinearEquiv.map_smul] at ha
    have haE := φ.injective ha
    have hz : ((θ ^ ((j₁.val : ℤ) - (j₂.val : ℤ)) : Eˣ) : E) ∈
        Set.range (algebraMap F E) := by
      refine ⟨a, ?_⟩
      rw [zpow_sub, zpow_natCast, zpow_natCast, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      have hθ2 : (θ : E) ^ j₂.val ≠ 0 := pow_ne_zero j₂.val θ.ne_zero
      have haE' : algebraMap F E a * (θ : E) ^ j₂.val = (θ : E) ^ j₁.val := by
        simpa only [Algebra.smul_def] using haE
      rw [← haE', mul_inv_cancel_right₀ hθ2]
    have hdvd := (pow_mem_range_algebraMap_iff_dvd hcardE hθ _).mp hz
    have hj1 : j₁.val < N := j₁.val_lt
    have hj2 : j₂.val < N := j₂.val_lt
    have hdiff0 : (j₁.val : ℤ) - (j₂.val : ℤ) = 0 := by
      rcases hdvd with ⟨t, ht⟩
      have ht0 : t = 0 := by dsimp [N] at ht hj1 hj2; nlinarith
      rw [ht0, mul_zero] at ht
      exact ht
    exact ZMod.val_injective N (by omega)
  have hcard_eq : Fintype.card (ZMod N) = Fintype.card (Projectivization F (Fin 3 → F)) := by
    rw [ZMod.card, card_pg2]
  let e : ZMod N ≃ Projectivization F (Fin 3 → F) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩)
  have he_apply : ∀ j : ZMod N, e j = pt j.val := fun _ ↦ rfl
  let mulE : ℕ → E ≃ₗ[F] E := fun r ↦
    LinearEquiv.ofLinearMap
      (LinearMap.mulLeft F ((θ : E) ^ r))
      (LinearMap.mulLeft F (((θ : E) ^ r)⁻¹))
      (LinearMap.ext fun y ↦ mul_inv_cancel_left₀ (pow_ne_zero r θ.ne_zero) y)
      (LinearMap.ext fun y ↦ inv_mul_cancel_left₀ (pow_ne_zero r θ.ne_zero) y)
  let mulθ : ℕ → (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) := fun r ↦
    φ.symm.trans ((mulE r).trans φ)
  have hpt_shift : ∀ d j : ZMod N,
      e (d + j) = Projectivization.map (mulθ j.val).toLinearMap (mulθ j.val).injective (e d) := by
    intro d j
    rw [he_apply (d + j), he_apply d]
    dsimp [pt]
    rw [Projectivization.map_mk]
    have hval : (mulθ j.val).toLinearMap (φ ((θ : E) ^ d.val)) =
        φ ((θ : E) ^ (j.val + d.val)) := by
      change φ ((θ : E) ^ j.val * φ.symm (φ ((θ : E) ^ d.val))) = φ ((θ : E) ^ (j.val + d.val))
      rw [φ.symm_apply_apply, ← pow_add]
    have hmk : Projectivization.mk F ((mulθ j.val).toLinearMap (φ ((θ : E) ^ d.val)))
        (map_zero (mulθ j.val).toLinearMap ▸
          (mulθ j.val).injective.ne
            (fun h0 ↦ pow_ne_zero d.val θ.ne_zero (φ.map_eq_zero_iff.mp h0))) =
        pt (j.val + d.val) := by
      dsimp [pt]
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨1, by rw [one_smul]; exact hval.symm⟩
    exact (congrArg pt (ZMod.val_add d j)).trans (hpt_mod (d.val + j.val)).symm |>.trans
      (by rw [add_comm d.val j.val, ← hmk])
  obtain ⟨L₀⟩ : Nonempty (Projectivization F (Fin 3 → F)) := inferInstance
  let D : Finset (ZMod N) := (pg2LineBlock L₀).map e.symm.toEmbedding
  have hD_card : #D = q + 1 := by
    rw [Finset.card_map, card_pg2LineBlock]
  have htranslate_mem : ∀ j : ZMod N,
      (D.image (· + j)).map e.toEmbedding ∈ pg2Blocks F := by
    intro j
    let Wj : Submodule F (Fin 3 → F) := (pg2LineSubspace L₀).map (mulθ j.val).toLinearMap
    have hdimWj : Module.finrank F Wj = 2 :=
      ((mulθ j.val).finrank_map_eq (pg2LineSubspace L₀)).trans (finrank_pg2LineSubspace L₀)
    obtain ⟨Lj, hLj⟩ := exists_pg2LineSubspace_eq hdimWj
    rw [mem_pg2Blocks_iff]
    refine ⟨Lj, ?_⟩
    ext P
    obtain ⟨m, rfl⟩ := e.surjective P
    simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk, e.injective.eq_iff,
      exists_eq_right]
    rw [mem_pg2LineBlock_iff, hLj]
    constructor
    · intro hmL
      let d := m - j
      have hmd : d + j = m := sub_add_cancel m j
      have he_m : e m =
          Projectivization.map (mulθ j.val).toLinearMap (mulθ j.val).injective (e d) := by
        rw [← hmd, hpt_shift d j]
      rw [he_m] at hmL
      have hsub_le : (e d).submodule ≤ pg2LineSubspace L₀ := by
        intro v hv
        have hv_map : (mulθ j.val) v ∈ Wj := by
          apply hmL
          induction hd : e d using Projectivization.ind with | h u hu =>
          rw [hd, Projectivization.submodule_mk] at hv
          rw [Projectivization.map_mk, Projectivization.submodule_mk]
          rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
          exact Submodule.mem_span_singleton.mpr ⟨c, ((mulθ j.val).map_smul c u).symm⟩
        rcases Submodule.mem_map.mp hv_map with ⟨u, hu, huv⟩
        exact ((mulθ j.val).injective huv) ▸ hu
      refine ⟨d, ?_, hmd⟩
      simpa only [D, Finset.mem_map, Equiv.coe_toEmbedding, mem_pg2LineBlock_iff] using
        ⟨e d, hsub_le, e.symm_apply_apply d⟩
    · rintro ⟨d, hdD, rfl⟩
      rw [hpt_shift d j]
      have hd_le : (e d).submodule ≤ pg2LineSubspace L₀ := by
        rcases Finset.mem_map.mp hdD with ⟨Q, hQ, hdQ⟩
        have hQd : Q = e d := by simpa using congrArg e hdQ
        exact mem_pg2LineBlock_iff.mp (hQd ▸ hQ)
      induction hd : e d using Projectivization.ind with | h u hu =>
      rw [hd, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hd_le
      rw [Projectivization.map_mk, Projectivization.submodule_mk,
        Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_map_of_mem hd_le
  have hcop : Nat.Coprime (q + 1) N := by
    refine Nat.coprime_of_dvd' fun k hk hk1 hkN ↦ ?_
    have hk_mul : k ∣ (q + 1) * q := dvd_mul_of_dvd_left hk1 q
    have hN_eq : N = (q + 1) * q + 1 := by dsimp [N]; ring
    rw [hN_eq] at hkN
    exact (Nat.dvd_add_right hk_mul).mp hkN
  have htranslate_inj : Function.Injective (fun j : ZMod N ↦ D.image (· + j)) := by
    intro j₁ j₂ heq
    dsimp at heq
    let h := j₁ - j₂
    have himg : D.image (· + h) = D := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨d, hd, rfl⟩
        have h1 : d + j₁ ∈ D.image (· + j₁) := Finset.mem_image_of_mem _ hd
        rw [heq, Finset.mem_image] at h1
        rcases h1 with ⟨d', hd', hd'_eq⟩
        have hx : d + h = d' := by dsimp [h]; linear_combination -hd'_eq
        exact hx ▸ hd'
      · intro hx
        have h2 : x + j₂ ∈ D.image (· + j₂) := Finset.mem_image_of_mem _ hx
        rw [← heq, Finset.mem_image] at h2
        rcases h2 with ⟨d, hd, hd_eq⟩
        exact ⟨d, hd, by dsimp [h]; linear_combination hd_eq⟩
    have hsum : ∑ x ∈ D.image (· + h), x = ∑ x ∈ D, x := congrArg (fun S ↦ ∑ x ∈ S, x) himg
    rw [Finset.sum_image (fun _ _ _ _ h' ↦ add_right_cancel h'), Finset.sum_add_distrib,
      Finset.sum_const, hD_card, nsmul_eq_mul] at hsum
    have hmul0 : ((q + 1 : ℕ) : ZMod N) * h = 0 := by linear_combination hsum
    have hunit : IsUnit ((q + 1 : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime (q + 1) N).mpr hcop
    have hh0 : h = 0 := hunit.mul_right_eq_zero.mp hmul0
    exact sub_eq_zero.mp hh0
  have hdev_card : #D.differenceSetDevelopment = N := by
    rw [Finset.differenceSetDevelopment_def, Finset.card_image_of_injective _ htranslate_inj,
      Finset.card_univ, ZMod.card]
  let mapE := (Finset.mapEmbedding e.toEmbedding).toEmbedding
  have hdev_eq : D.differenceSetDevelopment.map mapE = pg2Blocks F := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro β hβ
      rcases Finset.mem_map.mp hβ with ⟨γ, hγ, rfl⟩
      rcases Finset.mem_differenceSetDevelopment_iff.mp hγ with ⟨j, rfl⟩
      exact htranslate_mem j
    · rw [Finset.card_map, hdev_card, card_pg2Blocks]
  have hBIBD_dev : D.differenceSetDevelopment.IsBIBD N (q + 1) 1 := by
    rw [← e.isBIBD_map_iff, hdev_eq]
    exact isBIBD_pg2Blocks
  have hDiff : D.IsDifferenceSet N (q + 1) 1 := by
    rw [Finset.isDifferenceSet_iff]
    refine ⟨ZMod.card N, hD_card, fun d hd ↦ ?_⟩
    have hpair := hBIBD_dev.card_filter_subset_eq (T := {d, 0}) (Finset.card_pair hd)
    rw [Finset.differenceSetDevelopment_def, Finset.filter_image,
      Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ htranslate_inj h)] at hpair
    rw [← hpair]
    refine Finset.card_bij (fun p _ ↦ -p.2) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      refine ⟨Finset.mem_image.mpr ⟨a, hp.1.1, ?_⟩, Finset.mem_image.mpr ⟨b, hp.1.2, by abel⟩⟩
      dsimp at hp ⊢
      rw [← hp.2]; abel
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hneg
      rw [Finset.mem_filter] at hp₁ hp₂
      have hb : b₁ = b₂ := neg_inj.mp hneg
      subst hb
      have ha : a₁ = a₂ := sub_left_inj.mp (hp₁.2.trans hp₂.2.symm)
      exact Prod.ext ha rfl
    · intro j hj
      rw [Finset.mem_filter, Finset.insert_subset_iff, Finset.singleton_subset_iff] at hj
      rcases Finset.mem_image.mp hj.2.1 with ⟨a, ha, haj⟩
      rcases Finset.mem_image.mp hj.2.2 with ⟨b, hb, hbj⟩
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩, ?_⟩
      · dsimp; linear_combination haj - hbj
      · dsimp; linear_combination -hbj
  exact ⟨e, D, hDiff, hdev_eq⟩

/-- Prime-power specialization of `exists_cyclic_singer_pg2Blocks` on `GaloisField p m` for prime
`p` and `1 ≤ m`. -/
theorem exists_cyclic_singer_pg2Blocks_galoisField (p m : ℕ) [Fact p.Prime] (hm : 1 ≤ m) :
    let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
    let q := p ^ m
    let N := q ^ 2 + q + 1
    ∃ (e : ZMod N ≃ Projectivization (GaloisField p m) (Fin 3 → GaloisField p m))
      (D : Finset (ZMod N)),
      D.IsDifferenceSet N (q + 1) 1 ∧
      D.differenceSetDevelopment.map (Finset.mapEmbedding e.toEmbedding).toEmbedding =
        pg2Blocks (GaloisField p m) := by
  let _ : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  have hcard : Fintype.card (GaloisField p m) = p ^ m := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p m (by omega)]
  have hex := exists_cyclic_singer_pg2Blocks (GaloisField p m)
  dsimp only at hex ⊢
  rwa [hcard] at hex

end CyclicSingerRepresentation

/-! ### 4. Incidence Matrix Algebra and Prescribed Centered Sample Totals (Subsection 4.1) -/

section IncidenceMatrixAndInversion

variable {F : Type*} [Field F] [Fintype F]

variable (F) in
/-- The `N × N` `{0, 1}` block-by-point incidence matrix `A` of the projective-plane BIBD on
`Projectivization F (Fin 3 → F)`, with entry `A L P = 1` if `P ∈ pg2LineBlock L` and `0`
otherwise. -/
noncomputable def pg2IncidenceMatrix :
    Matrix (Projectivization F (Fin 3 → F)) (Projectivization F (Fin 3 → F)) ℝ :=
  let _ := fun (L P : Projectivization F (Fin 3 → F)) ↦ Classical.propDecidable (P ∈ pg2LineBlock L)
  Matrix.of fun L P ↦ if P ∈ pg2LineBlock L then 1 else 0

variable (F) in
/-- Definitional unfolding of `Projectivization.pg2IncidenceMatrix`. -/
lemma pg2IncidenceMatrix_def :
    pg2IncidenceMatrix F =
      (let _ := fun (L P : Projectivization F (Fin 3 → F)) ↦
        Classical.propDecidable (P ∈ pg2LineBlock L)
      Matrix.of fun L P ↦ if P ∈ pg2LineBlock L then (1 : ℝ) else 0) := rfl

/-- Entry evaluation of `pg2IncidenceMatrix F` using classical decidability of incidence. -/
theorem pg2IncidenceMatrix_apply (L P : Projectivization F (Fin 3 → F)) :
    pg2IncidenceMatrix F L P =
      (let _ := Classical.propDecidable (P ∈ pg2LineBlock L)
      if P ∈ pg2LineBlock L then (1 : ℝ) else 0) := by
  rw [pg2IncidenceMatrix_def]
  rfl

/-- Entry `pg2IncidenceMatrix F L P` equals `1` when `P ∈ pg2LineBlock L`. -/
@[simp, grind =]
theorem pg2IncidenceMatrix_apply_of_mem {L P : Projectivization F (Fin 3 → F)}
    (h : P ∈ pg2LineBlock L) :
    pg2IncidenceMatrix F L P = 1 := by
  rw [pg2IncidenceMatrix_apply]
  simp [h]

/-- Entry `pg2IncidenceMatrix F L P` equals `0` when `P ∉ pg2LineBlock L`. -/
@[simp, grind =]
theorem pg2IncidenceMatrix_apply_of_notMem {L P : Projectivization F (Fin 3 → F)}
    (h : P ∉ pg2LineBlock L) :
    pg2IncidenceMatrix F L P = 0 := by
  rw [pg2IncidenceMatrix_apply]
  simp [h]

/-- Symmetry of the projective-plane incidence matrix under coordinate polarity:
`(pg2IncidenceMatrix F)ᵀ = pg2IncidenceMatrix F`. -/
@[simp, grind =]
theorem pg2IncidenceMatrix_transpose_eq_self :
    (pg2IncidenceMatrix F)ᵀ = pg2IncidenceMatrix F := by
  ext L P
  rw [Matrix.transpose_apply]
  by_cases h : L ∈ pg2LineBlock P
  · have h' : P ∈ pg2LineBlock L := mem_pg2LineBlock_comm.mpr h
    rw [pg2IncidenceMatrix_apply_of_mem h, pg2IncidenceMatrix_apply_of_mem h']
  · have h' : P ∉ pg2LineBlock L := mt mem_pg2LineBlock_comm.mp h
    rw [pg2IncidenceMatrix_apply_of_notMem h, pg2IncidenceMatrix_apply_of_notMem h']

/-- Matrix-vector product `(pg2IncidenceMatrix F *ᵥ y) L` computes the sample total
`∑ P ∈ pg2LineBlock L, y P` on block `L`. -/
@[simp, grind =]
theorem mulVec_pg2IncidenceMatrix_apply (y : Projectivization F (Fin 3 → F) → ℝ)
    (L : Projectivization F (Fin 3 → F)) :
    (pg2IncidenceMatrix F *ᵥ y) L = ∑ P ∈ pg2LineBlock L, y P := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ P : Projectivization F (Fin 3 → F),
      pg2IncidenceMatrix F L P * y P = if P ∈ pg2LineBlock L then y P else 0 := fun P ↦ by
    by_cases h : P ∈ pg2LineBlock L
    · simp [h]
    · simp [h]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Transpose matrix-vector product `((pg2IncidenceMatrix F)ᵀ *ᵥ w) P` equals
`∑ L ∈ pg2LineBlock P, w L`. -/
theorem mulVec_transpose_pg2IncidenceMatrix_apply (w : Projectivization F (Fin 3 → F) → ℝ)
    (P : Projectivization F (Fin 3 → F)) :
    ((pg2IncidenceMatrix F)ᵀ *ᵥ w) P = ∑ L ∈ pg2LineBlock P, w L := by
  rw [pg2IncidenceMatrix_transpose_eq_self, mulVec_pg2IncidenceMatrix_apply]

/-- Every row of `pg2IncidenceMatrix F` sums to `Fintype.card F + 1`. -/
@[simp]
theorem row_sum_pg2IncidenceMatrix (L : Projectivization F (Fin 3 → F)) :
    ∑ P : Projectivization F (Fin 3 → F), pg2IncidenceMatrix F L P =
      (Fintype.card F : ℝ) + 1 := by
  have h1 := mulVec_pg2IncidenceMatrix_apply (F := F) (fun _ ↦ (1 : ℝ)) L
  simp only [Matrix.mulVec, dotProduct, mul_one, Finset.sum_const, card_pg2LineBlock, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h1
  exact h1

/-- Every column of `pg2IncidenceMatrix F` sums to `Fintype.card F + 1`. -/
@[simp]
theorem col_sum_pg2IncidenceMatrix (P : Projectivization F (Fin 3 → F)) :
    ∑ L : Projectivization F (Fin 3 → F), pg2IncidenceMatrix F L P =
      (Fintype.card F : ℝ) + 1 := by
  have h1 : ∑ L : Projectivization F (Fin 3 → F), pg2IncidenceMatrix F L P =
      ∑ L : Projectivization F (Fin 3 → F), (pg2IncidenceMatrix F)ᵀ P L := by
    rfl
  rw [h1, pg2IncidenceMatrix_transpose_eq_self, row_sum_pg2IncidenceMatrix]

/-- Block Gram identity `A * Aᵀ = q • 1 + J` for the projective-plane incidence matrix `A`. -/
theorem pg2IncidenceMatrix_mul_transpose [DecidableEq (Projectivization F (Fin 3 → F))] :
    pg2IncidenceMatrix F * (pg2IncidenceMatrix F)ᵀ =
      (Fintype.card F : ℝ) • (1 : Matrix (Projectivization F (Fin 3 → F))
        (Projectivization F (Fin 3 → F)) ℝ) +
        Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext L₁ L₂
  rw [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hterm : ∀ P : Projectivization F (Fin 3 → F),
      pg2IncidenceMatrix F L₁ P * (pg2IncidenceMatrix F)ᵀ P L₂ =
        if P ∈ pg2LineBlock L₁ ∩ pg2LineBlock L₂ then 1 else 0 := fun P ↦ by
    rw [Matrix.transpose_apply]
    by_cases h1 : P ∈ pg2LineBlock L₁ <;> by_cases h2 : P ∈ pg2LineBlock L₂ <;>
      simp [Finset.mem_inter, h1, h2]
  simp_rw [hterm]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  by_cases h : L₁ = L₂
  · subst h
    rw [Finset.inter_self, card_pg2LineBlock, Matrix.one_apply_eq, mul_one, Nat.cast_add,
      Nat.cast_one]
  · rw [card_inter_pg2LineBlock h, Matrix.one_apply_ne h, mul_zero, zero_add, Nat.cast_one]

/-- Dual column Gram identity `Aᵀ * A = q • 1 + J` for the projective-plane incidence matrix `A`.
-/
theorem pg2IncidenceMatrix_transpose_mul [DecidableEq (Projectivization F (Fin 3 → F))] :
    (pg2IncidenceMatrix F)ᵀ * pg2IncidenceMatrix F =
      (Fintype.card F : ℝ) • (1 : Matrix (Projectivization F (Fin 3 → F))
        (Projectivization F (Fin 3 → F)) ℝ) +
        Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  rw [pg2IncidenceMatrix_transpose_eq_self, ← pg2IncidenceMatrix_transpose_eq_self,
    pg2IncidenceMatrix_transpose_eq_self]
  conv_lhs => rw [← pg2IncidenceMatrix_transpose_eq_self (F := F)]
  rw [pg2IncidenceMatrix_transpose_eq_self]
  convert pg2IncidenceMatrix_mul_transpose (F := F) using 2
  exact pg2IncidenceMatrix_transpose_eq_self.symm

/-- Finite-population response vector `y = q⁻¹ • (Aᵀ *ᵥ w)` recovering prescribed BIBD sample
totals `w : Projectivization F (Fin 3 → F) → ℝ`. -/
noncomputable def pg2PrescribedPop (w : Projectivization F (Fin 3 → F) → ℝ) :
    Projectivization F (Fin 3 → F) → ℝ :=
  (Fintype.card F : ℝ)⁻¹ • ((pg2IncidenceMatrix F)ᵀ *ᵥ w)

/-- Definitional unfolding of `Projectivization.pg2PrescribedPop`. -/
lemma pg2PrescribedPop_def (w : Projectivization F (Fin 3 → F) → ℝ) :
    pg2PrescribedPop w = (Fintype.card F : ℝ)⁻¹ • ((pg2IncidenceMatrix F)ᵀ *ᵥ w) := rfl

/-- Coordinate formula for `pg2PrescribedPop w P` as `q⁻¹` times the sum of `w L` over all blocks
`L` containing unit `P`. -/
theorem pg2PrescribedPop_apply (w : Projectivization F (Fin 3 → F) → ℝ)
    (P : Projectivization F (Fin 3 → F)) :
    pg2PrescribedPop w P =
      (Fintype.card F : ℝ)⁻¹ *
        ∑ L ∈ (by classical exact Finset.univ.filter (fun L ↦ P ∈ pg2LineBlock L)), w L := by
  classical
  rw [pg2PrescribedPop_def, Pi.smul_apply, smul_eq_mul, mulVec_transpose_pg2IncidenceMatrix_apply]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact mem_pg2LineBlock_comm.symm

/-- Incidence-symmetric coordinate formula for `pg2PrescribedPop w P`: by polarity symmetry
`P ∈ pg2LineBlock L ↔ L ∈ pg2LineBlock P`, the blocks containing `P` are `pg2LineBlock P`. -/
@[simp, grind =]
theorem pg2PrescribedPop_apply_pg2LineBlock (w : Projectivization F (Fin 3 → F) → ℝ)
    (P : Projectivization F (Fin 3 → F)) :
    pg2PrescribedPop w P = (Fintype.card F : ℝ)⁻¹ * ∑ L ∈ pg2LineBlock P, w L := by
  rw [pg2PrescribedPop_def, Pi.smul_apply, smul_eq_mul, mulVec_transpose_pg2IncidenceMatrix_apply]

/-- **Centered sample-total inversion (`A *ᵥ y = w`)**: for any centered vector `w`
(`∑ L, w L = 0`), the population `y = pg2PrescribedPop w` has exact BIBD sample-total vector `w`.
-/
theorem pg2IncidenceMatrix_mulVec_pg2PrescribedPop {w : Projectivization F (Fin 3 → F) → ℝ}
    (hw : ∑ L : Projectivization F (Fin 3 → F), w L = 0) :
    pg2IncidenceMatrix F *ᵥ pg2PrescribedPop w = w := by
  classical
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [pg2PrescribedPop_def, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    pg2IncidenceMatrix_mul_transpose, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  ext L
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.of_apply,
    one_mul, hw, add_zero]
  exact inv_mul_cancel_left₀ hq0 (w L)

/-- Blockwise sample-total identity: for centered `w` (`∑ L, w L = 0`), the sum of
`pg2PrescribedPop w` over `pg2LineBlock L` equals `w L`. -/
theorem sum_pg2LineBlock_pg2PrescribedPop {w : Projectivization F (Fin 3 → F) → ℝ}
    (hw : ∑ L : Projectivization F (Fin 3 → F), w L = 0)
    (L : Projectivization F (Fin 3 → F)) :
    ∑ P ∈ pg2LineBlock L, pg2PrescribedPop w P = w L := by
  rw [← mulVec_pg2IncidenceMatrix_apply, pg2IncidenceMatrix_mulVec_pg2PrescribedPop hw]

/-- Centering of the prescribed population: whenever `∑ L, w L = 0`, one also has
`∑ P, pg2PrescribedPop w P = 0`. -/
theorem sum_pg2PrescribedPop {w : Projectivization F (Fin 3 → F) → ℝ}
    (hw : ∑ L : Projectivization F (Fin 3 → F), w L = 0) :
    ∑ P : Projectivization F (Fin 3 → F), pg2PrescribedPop w P = 0 := by
  simp_rw [pg2PrescribedPop_apply_pg2LineBlock, ← Finset.mul_sum]
  have hsum : ∑ P : Projectivization F (Fin 3 → F), ∑ L ∈ pg2LineBlock P, w L =
      ((Fintype.card F : ℝ) + 1) * ∑ L : Projectivization F (Fin 3 → F), w L := by
    calc
      ∑ P : Projectivization F (Fin 3 → F), ∑ L ∈ pg2LineBlock P, w L
        = ∑ P : Projectivization F (Fin 3 → F),
            ∑ L : Projectivization F (Fin 3 → F), pg2IncidenceMatrix F P L * w L := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [← mulVec_pg2IncidenceMatrix_apply, Matrix.mulVec, dotProduct]
      _ = ∑ L : Projectivization F (Fin 3 → F),
            (∑ P : Projectivization F (Fin 3 → F), pg2IncidenceMatrix F P L) * w L := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ L : Projectivization F (Fin 3 → F), ((Fintype.card F : ℝ) + 1) * w L := by
          refine Finset.sum_congr rfl fun L _ ↦ by rw [col_sum_pg2IncidenceMatrix]
      _ = ((Fintype.card F : ℝ) + 1) * ∑ L : Projectivization F (Fin 3 → F), w L :=
          (Finset.mul_sum _ _ _).symm
  rw [hsum, hw, mul_zero, mul_zero]

/-- Squared Euclidean norm identity for centered prescribed totals: whenever `∑ L, w L = 0`,
`∑ P, (pg2PrescribedPop w P) ^ 2 = q⁻¹ * ∑ L, (w L) ^ 2`. -/
theorem sum_sq_pg2PrescribedPop {w : Projectivization F (Fin 3 → F) → ℝ}
    (hw : ∑ L : Projectivization F (Fin 3 → F), w L = 0) :
    ∑ P : Projectivization F (Fin 3 → F), (pg2PrescribedPop w P) ^ 2 =
      (Fintype.card F : ℝ)⁻¹ * ∑ L : Projectivization F (Fin 3 → F), (w L) ^ 2 := by
  have hdot : ∑ P : Projectivization F (Fin 3 → F), (pg2PrescribedPop w P) ^ 2 =
      pg2PrescribedPop w ⬝ᵥ ((Fintype.card F : ℝ)⁻¹ • ((pg2IncidenceMatrix F)ᵀ *ᵥ w)) := by
    rw [← pg2PrescribedPop_def, dotProduct]
    refine Finset.sum_congr rfl fun P _ ↦ sq (pg2PrescribedPop w P)
  rw [hdot, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    pg2IncidenceMatrix_mulVec_pg2PrescribedPop hw, dotProduct]
  congr 1
  exact Finset.sum_congr rfl fun L _ ↦ (sq (w L)).symm

/-- Permuting a centered prescribed block-total vector `w` by `τ : Equiv.Perm _` preserves the
exact sample-total recovery `A *ᵥ pg2PrescribedPop (w ∘ τ) = w ∘ τ`. -/
theorem pg2IncidenceMatrix_mulVec_pg2PrescribedPop_comp_equiv
    {w : Projectivization F (Fin 3 → F) → ℝ}
    (hw : ∑ L : Projectivization F (Fin 3 → F), w L = 0)
    (τ : Projectivization F (Fin 3 → F) ≃ Projectivization F (Fin 3 → F)) :
    pg2IncidenceMatrix F *ᵥ pg2PrescribedPop (w ∘ τ) = w ∘ τ :=
  pg2IncidenceMatrix_mulVec_pg2PrescribedPop (by simpa [Function.comp_def] using τ.sum_comp w ▸ hw)

/-- Permuting a centered prescribed block-total vector `w` by `τ` keeps `pg2PrescribedPop (w ∘ τ)`
centered. -/
theorem sum_pg2PrescribedPop_comp_equiv
    {w : Projectivization F (Fin 3 → F) → ℝ}
    (hw : ∑ L : Projectivization F (Fin 3 → F), w L = 0)
    (τ : Projectivization F (Fin 3 → F) ≃ Projectivization F (Fin 3 → F)) :
    ∑ P : Projectivization F (Fin 3 → F), pg2PrescribedPop (w ∘ τ) P = 0 :=
  sum_pg2PrescribedPop (by simpa [Function.comp_def] using τ.sum_comp w ▸ hw)

/-- Permuting a centered prescribed block-total vector `w` by `τ` leaves the population sum of
squares `∑ P, (pg2PrescribedPop (w ∘ τ) P) ^ 2 = q⁻¹ * ∑ L, (w L) ^ 2` invariant. -/
theorem sum_sq_pg2PrescribedPop_comp_equiv
    {w : Projectivization F (Fin 3 → F) → ℝ}
    (hw : ∑ L : Projectivization F (Fin 3 → F), w L = 0)
    (τ : Projectivization F (Fin 3 → F) ≃ Projectivization F (Fin 3 → F)) :
    ∑ P : Projectivization F (Fin 3 → F), (pg2PrescribedPop (w ∘ τ) P) ^ 2 =
      (Fintype.card F : ℝ)⁻¹ * ∑ L : Projectivization F (Fin 3 → F), (w L) ^ 2 := by
  have hwτ : ∑ L : Projectivization F (Fin 3 → F), (w ∘ τ) L = 0 := by
    simpa [Function.comp_def] using τ.sum_comp w ▸ hw
  rw [sum_sq_pg2PrescribedPop hwτ]
  congr 1
  exact τ.sum_comp (fun L ↦ (w L) ^ 2)

end IncidenceMatrixAndInversion

end Papers.arxiv_2610_09168
