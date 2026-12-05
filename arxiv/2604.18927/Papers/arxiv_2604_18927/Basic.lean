module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofiane Bouarroudj, Jiefeng Liu, Liwen
   Zhang, "Hyper relative differential operators on Lie algebras", arXiv:2604.18927,
   https://arxiv.org/abs/2604.18927v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Killing
public import Papers.arxiv_2604_18927.Defs

import PaperLib.Geometry.Lie.SymplecticLieAlgebra
import TauCeti.Algebra.Lie.Killing.Basic
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Whitehead

/-!
# Hyper Relative Differential Operators on Lie Algebras: Foundations

Formalization of Section 2 of Sofiane Bouarroudj, Jiefeng Liu, and Liwen Zhang,
*Hyper relative differential operators on Lie algebras*, `arXiv:2604.18927v1`:

1. **Relative differential operators and $\mathcal{O}$-operators**: algebraic closure of
   `IsRelativeDiffOp`, identification with `LieDerivation`, inner relative differential operators,
   Whitehead first-cohomology triviality and nonexistence of invertible relative differential
   operators on characteristic-zero semisimple Lie algebras, and the equivalence with Kupershmidt
   $\mathcal{O}$-operators.
2. **Symplectic structures**: bridge from `IsSymplecticStructure` to
   `LinearMap.IsSymplecticLieAlgebra`, coadjoint relative differential operator characterization,
   and coadjoint $\mathcal{O}$-operator equivalence.
3. **Hessian structures**: coregular relative differential operator characterization and coregular
   $\mathcal{O}$-operator equivalence.
4. **Nijenhuis operators and deformed brackets**: Lie-algebra structure on `deformedBracket`,
   Lie morphism property, complex and para-complex bridges.
5. **$\varepsilon$-hyper relative differential operators**: Nijenhuis integrability of $N_i$,
   fundamental metric identities relating $h^\flat$, $d_i$, $N_i$, and $S_i$, and all six cyclic
   operator identities for $i \neq j$ in $\mathbb{Z}_3$.

## Main declarations

- `Papers.arxiv_2604_18927.IsRelativeDiffOp.toLieDerivation`,
  `isRelativeDiffOp_iff_exists_inner_of_isKilling`,
  `not_isRelativeDiffOp_of_linearEquiv_of_isKilling`,
  `isRelativeDiffOp_iff_isKupershmidtOOperator_symm`
- `Papers.arxiv_2604_18927.isSymplecticStructure_iff_isSymplecticLieAlgebra`,
  `isSymplecticStructure_iff_isRelativeDiffOp`,
  `isSymplecticStructure_iff_isKupershmidtOOperator_toDual`
- `Papers.arxiv_2604_18927.isHessianStructure_iff_isRelativeDiffOp`,
  `isHessianStructure_iff_isKupershmidtOOperator_toDual`
- `Papers.arxiv_2604_18927.IsNijenhuisOp.deformedLieRing`,
  `IsNijenhuisOp.deformedLieAlgebra`, `IsNijenhuisOp.toDeformedLieHom`,
  `IsNijenhuisOp.neg`
- `Papers.arxiv_2604_18927.IsHyperRDO.isNijenhuisOp_nijOp`, `IsHyperRDO.hFlat_eq`,
  `IsHyperRDO.hFlatEquiv`, `IsHyperRDO.hFlatInv_eq`, `IsHyperRDO.inv_comp_dualNijOp_eq`,
  `IsHyperRDO.comp_nijOp_eq`, `IsHyperRDO.hFlat_comp_nijOp_eq`,
  `IsHyperRDO.inv_comp_dualNijOp_of_ne`, `IsHyperRDO.comp_nijOp_of_ne`,
  `IsHyperRDO.nijOp_comp_nijOp_of_ne`, `IsHyperRDO.dualNijOp_comp_dualNijOp_of_ne`,
  `IsHyperRDO.inv_comp_eq`, `IsHyperRDO.comp_inv_eq`

## Source correspondence

Formalizes Section 2 (`sec:prel`) of
`Hyper-differential-operators0120-2.tex` (`arXiv:2604.18927v1`) in
Lean under standard Lean axioms (compiled examples are proved in `HessianExamples.lean` and
`HyperExamples.lean`):
- Relative differential operators, inner remark, and invertible RDO vs $\mathcal{O}$-operator
- Symplectic structures and the coadjoint relative differential operator characterization
- Pre-Lie algebras, coregular representation, and the Hessian characterization
- Nijenhuis operators, deformed Lie bracket, integrability of $N_i$ (`pro:Nij`),
  properties of $h^\flat$ (`pro:important property`), and all six cyclic identities (`pro:pro2.8`).

## Formalization Notes

Proposition 2.10(iv) (`pro:pro2.8`, lines 558–559) writes $\varepsilon_i \varepsilon_{i+1}\,
S_{i-1}$ ($j = i + 1$) and $\varepsilon_{i+1}\, S_{i+1}$ ($j = i - 1$) — using $\varepsilon_{i+1}$
in place of $\varepsilon_{i-1}$ in both branches, which differs by $-1$ when
$\varepsilon_1 \varepsilon_2 \varepsilon_3 = -1$; this file proves the sharp repaired formula
($\varepsilon_{i-1} S_{i-1}$ and $\varepsilon_i \varepsilon_{i-1} S_{i+1}$).
-/

@[expose] public section

namespace Papers.arxiv_2604_18927

open PaperLib

/-! ### 1. Relative Differential Operators and Kupershmidt $\mathcal{O}$-Operators -/

section RelativeDiffOp

variable {R L V : Type*} [CommRing R] [LieRing L] [Module R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- The zero linear map $0 : L \to V$ is a relative differential operator. -/
theorem isRelativeDiffOp_zero : IsRelativeDiffOp (0 : L →ₗ[R] V) := by
  intro x y; simp

/-- The sum of two relative differential operators is a relative differential operator. -/
theorem IsRelativeDiffOp.add {d₁ d₂ : L →ₗ[R] V} (h₁ : IsRelativeDiffOp d₁)
    (h₂ : IsRelativeDiffOp d₂) : IsRelativeDiffOp (d₁ + d₂) := by
  intro x y
  simp only [LinearMap.add_apply, lie_add, isRelativeDiffOp_iff.mp h₁ x y,
    isRelativeDiffOp_iff.mp h₂ x y]
  abel

/-- Negation preserves relative differential operators. -/
theorem IsRelativeDiffOp.neg {d : L →ₗ[R] V} (hd : IsRelativeDiffOp d) :
    IsRelativeDiffOp (-d) := by
  intro x y
  simp only [LinearMap.neg_apply, lie_neg, isRelativeDiffOp_iff.mp hd x y]
  abel

/-- Difference of two relative differential operators is a relative differential operator. -/
theorem IsRelativeDiffOp.sub {d₁ d₂ : L →ₗ[R] V} (h₁ : IsRelativeDiffOp d₁)
    (h₂ : IsRelativeDiffOp d₂) : IsRelativeDiffOp (d₁ - d₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- **Invertible RDO vs $\mathcal{O}$-operator**: a linear equivalence $d : L \simeq_R V$ is a
relative differential operator if and only if $d^{-1} : V \to L$ is a Kupershmidt
$\mathcal{O}$-operator. -/
theorem isRelativeDiffOp_iff_isKupershmidtOOperator_symm (d : L ≃ₗ[R] V) :
    IsRelativeDiffOp d.toLinearMap ↔ LieModule.IsKupershmidtOOperator d.symm.toLinearMap := by
  rw [isRelativeDiffOp_iff, LieModule.isKupershmidtOOperator_iff]
  constructor
  · intro hd u v
    apply d.injective
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] using
      hd (d.symm u) (d.symm v)
  · intro hT x y
    have h := congrArg d (hT (d x) (d y))
    simpa only [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply] using h

end RelativeDiffOp

section RelativeDiffOpAlgebra

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- Scalar multiplication preserves relative differential operators. -/
theorem IsRelativeDiffOp.smul (c : R) {d : L →ₗ[R] V} (hd : IsRelativeDiffOp d) :
    IsRelativeDiffOp (c • d) := by
  intro x y
  simp only [LinearMap.smul_apply, lie_smul, isRelativeDiffOp_iff.mp hd x y, smul_sub]

/-- Package a relative differential operator as a Mathlib `LieDerivation R L V`. -/
def IsRelativeDiffOp.toLieDerivation {d : L →ₗ[R] V} (hd : IsRelativeDiffOp d) :
    LieDerivation R L V where
  toLinearMap := d
  leibniz' := isRelativeDiffOp_iff.mp hd

/-- Pointwise evaluation of `IsRelativeDiffOp.toLieDerivation`. -/
@[simp, grind =]
theorem IsRelativeDiffOp.toLieDerivation_apply {d : L →ₗ[R] V} (hd : IsRelativeDiffOp d)
    (x : L) : hd.toLieDerivation x = d x := rfl

/-- Underlying linear map of `IsRelativeDiffOp.toLieDerivation`. -/
@[simp, grind =]
theorem IsRelativeDiffOp.toLinearMap_toLieDerivation {d : L →ₗ[R] V} (hd : IsRelativeDiffOp d) :
    hd.toLieDerivation.toLinearMap = d := rfl

/-- Every `LieDerivation R L V` is a relative differential operator. -/
theorem ofLieDerivation_isRelativeDiffOp (D : LieDerivation R L V) :
    IsRelativeDiffOp D.toLinearMap := D.leibniz'

/-- A linear map $d : L \to V$ is a relative differential operator if and only if it is the
underlying linear map of a `LieDerivation R L V`. -/
theorem isRelativeDiffOp_iff_exists_lieDerivation (d : L →ₗ[R] V) :
    IsRelativeDiffOp d ↔ ∃ D : LieDerivation R L V, D.toLinearMap = d :=
  ⟨fun hd ↦ ⟨hd.toLieDerivation, rfl⟩, fun ⟨D, hD⟩ ↦ hD ▸ D.leibniz'⟩

/-- In the adjoint representation $V = L$, a relative differential operator is an ordinary Lie
derivation on $L$. -/
theorem isRelativeDiffOp_adjoint_iff_lieDerivation (d : L →ₗ[R] L) :
    IsRelativeDiffOp d ↔ ∃ D : LieDerivation R L L, D.toLinearMap = d :=
  isRelativeDiffOp_iff_exists_lieDerivation d

/-- In the adjoint representation $V = L$, `IsRelativeDiffOp d` is equivalent to the ordinary Lie
derivation Leibniz rule $d[x, y] = [d(x), y] + [x, d(y)]$. -/
theorem isRelativeDiffOp_adjoint_iff_leibniz (d : L →ₗ[R] L) :
    IsRelativeDiffOp d ↔ ∀ x y : L, d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆ := by
  rw [isRelativeDiffOp_iff]
  refine forall₂_congr fun x y ↦ ?_
  rw [← lie_skew (d x) y, sub_eq_neg_add, add_comm (-⁅y, d x⁆) ⁅x, d y⁆, ← sub_eq_add_neg]

/-- Every inner map $x \mapsto x \cdot u$ is a relative differential operator. -/
theorem isRelativeDiffOp_inner (u : V) :
    IsRelativeDiffOp (innerRelativeDiffOp (R := R) (L := L) u) :=
  (LieDerivation.inner R L V u).leibniz'

end RelativeDiffOpAlgebra

section SemisimpleRemark

variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]

/-- Over a field of characteristic zero, on a Lie algebra with nondegenerate Killing form, every
relative differential operator into a finite-dimensional module is inner ($x \mapsto x \cdot u$). -/
theorem isRelativeDiffOp_iff_exists_inner_of_isKilling [LieAlgebra.IsKilling K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] (d : L →ₗ[K] V) :
    IsRelativeDiffOp d ↔ ∃ u : V, d = innerRelativeDiffOp (R := K) (L := L) u := by
  refine ⟨fun hd ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ isRelativeDiffOp_inner u⟩
  obtain ⟨u, hu⟩ := LieDerivation.IsKilling.exists_eq_inner hd.toLieDerivation
  exact ⟨u, LinearMap.ext fun x ↦ by
    simpa [innerRelativeDiffOp_apply] using (congrArg (fun D : LieDerivation K L V ↦ D x) hu).symm⟩

/-- Over a field of characteristic zero, on a finite-dimensional semisimple Lie algebra, every
relative differential operator into a finite-dimensional module is inner. -/
theorem isRelativeDiffOp_iff_exists_inner_of_isSemisimple [FiniteDimensional K L]
    [LieAlgebra.IsSemisimple K L] [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] (d : L →ₗ[K] V) :
    IsRelativeDiffOp d ↔ ∃ u : V, d = innerRelativeDiffOp (R := K) (L := L) u :=
  isRelativeDiffOp_iff_exists_inner_of_isKilling d

/-- A nontrivial Lie algebra with nondegenerate Killing form over a field of characteristic zero
admits no invertible relative differential operator into any module. -/
theorem not_isRelativeDiffOp_of_linearEquiv_of_isKilling [LieAlgebra.IsKilling K L] [Nontrivial L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V] (d : L ≃ₗ[K] V) :
    ¬ IsRelativeDiffOp d.toLinearMap := by
  have hfin : FiniteDimensional K L := TauCeti.finite_of_isKilling (R := K) (L := L)
  intro hd
  have hd' := isRelativeDiffOp_iff.mp hd
  simp only [LinearEquiv.coe_toLinearMap] at hd'
  let mul : L →ₗ[K] L →ₗ[K] L :=
    LinearMap.mk₂ K (fun x y ↦ d.symm ⁅x, d y⁆)
      (fun _ _ _ ↦ by simp [add_lie])
      (fun _ _ _ ↦ by simp [smul_lie])
      (fun _ _ _ ↦ by simp [lie_add])
      (fun _ _ _ ↦ by simp [lie_smul])
  have hcomm : LinearMap.commBracket mul = LieAlgebra.lieBracket K L := by
    ext x y
    change d.symm ⁅x, d y⁆ - d.symm ⁅y, d x⁆ = ⁅x, y⁆
    rw [← map_sub, ← hd' x y, d.symm_apply_apply]
  have hls : LinearMap.IsLeftSymmetric mul := by
    intro x y z
    simp only [LinearMap.mulAssociator_apply, mul, LinearMap.mk₂_apply]
    apply d.injective
    simp only [map_sub, d.apply_symm_apply]
    apply sub_eq_zero.mp
    have hdiff : d.symm ⁅x, d y⁆ - d.symm ⁅y, d x⁆ = ⁅x, y⁆ := by
      rw [← map_sub, ← hd' x y, d.symm_apply_apply]
    calc (⁅d.symm ⁅x, d y⁆, d z⁆ - ⁅x, ⁅y, d z⁆⁆) -
          (⁅d.symm ⁅y, d x⁆, d z⁆ - ⁅y, ⁅x, d z⁆⁆)
        = (⁅d.symm ⁅x, d y⁆, d z⁆ - ⁅d.symm ⁅y, d x⁆, d z⁆) -
            (⁅x, ⁅y, d z⁆⁆ - ⁅y, ⁅x, d z⁆⁆) := by abel
      _ = ⁅d.symm ⁅x, d y⁆ - d.symm ⁅y, d x⁆, d z⁆ - ⁅⁅x, y⁆, d z⁆ := by
          rw [← sub_lie, lie_lie]
      _ = 0 := by rw [hdiff, sub_self]
  have hne := LinearMap.IsLeftSymmetric.derivedIdeal_ne_top_of_isLeftSymmetric hls hcomm
  have htop : ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ = ⊤ :=
    TauCeti.derivedSeries_one_eq_top_of_isKilling K L
  exact hne htop

/-- A nontrivial finite-dimensional semisimple Lie algebra over a field of characteristic zero
admits no invertible relative differential operator into any module. -/
theorem not_isRelativeDiffOp_of_linearEquiv_of_isSemisimple [FiniteDimensional K L]
    [LieAlgebra.IsSemisimple K L] [Nontrivial L] [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] (d : L ≃ₗ[K] V) :
    ¬ IsRelativeDiffOp d.toLinearMap :=
  not_isRelativeDiffOp_of_linearEquiv_of_isKilling d

end SemisimpleRemark

/-! ### 2. Symplectic Structures on Lie Algebras -/

section Symplectic

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Bridge between `IsSymplecticStructure` and `LinearMap.IsSymplecticLieAlgebra`. -/
theorem isSymplecticStructure_iff_isSymplecticLieAlgebra (ω : LinearMap.BilinForm R L) :
    IsSymplecticStructure ω ↔ LinearMap.IsSymplecticLieAlgebra (LieAlgebra.lieBracket R L) ω := by
  rw [isSymplecticStructure_iff, LinearMap.isSymplecticLieAlgebra_lieBracket_iff]

/-- An alternating bilinear form $\omega$ is a Lie $2$-cocycle if and only if $\omega^\natural$ is
a relative differential operator with respect to the coadjoint representation. -/
theorem isRelativeDiffOp_sympFlat_iff_isLieTwoCocycle {ω : LinearMap.BilinForm R L}
    (halt : ω.IsAlt) : IsRelativeDiffOp (sympFlat ω) ↔ ω.IsLieTwoCocycle := by
  rw [isRelativeDiffOp_iff, LinearMap.BilinForm.isLieTwoCocycle_iff]
  constructor
  · intro h x y z
    have hxyz := congrArg (fun f : Module.Dual R L ↦ f z) (h x y)
    simp only [sympFlat_apply_apply, LinearMap.sub_apply, Module.Dual.lie_apply] at hxyz
    have h1 : ω ⁅y, z⁆ x = -ω x ⁅y, z⁆ := (halt.neg_eq x ⁅y, z⁆).symm
    have h2 : ω ⁅z, x⁆ y = ω y ⁅x, z⁆ := by
      rw [← lie_skew z x, map_neg, LinearMap.neg_apply, halt.neg_eq]
    rw [hxyz, h1, h2]
    abel
  · intro h x y
    ext z
    simp only [sympFlat_apply_apply, LinearMap.sub_apply, Module.Dual.lie_apply]
    have hxyz := h x y z
    have h1 : ω ⁅y, z⁆ x = -ω x ⁅y, z⁆ := (halt.neg_eq x ⁅y, z⁆).symm
    have h2 : ω ⁅z, x⁆ y = ω y ⁅x, z⁆ := by
      rw [← lie_skew z x, map_neg, LinearMap.neg_apply, halt.neg_eq]
    rw [h1, h2] at hxyz
    exact eq_of_sub_eq_zero (by rw [← hxyz]; abel)

/-- A nondegenerate alternating bilinear form $\omega$ is a symplectic structure if and only if
$\omega^\natural : L \to L^*$ is a relative differential operator with respect to the coadjoint
representation. -/
theorem isSymplecticStructure_iff_isRelativeDiffOp {ω : LinearMap.BilinForm R L}
    (halt : ω.IsAlt) (hnd : ω.Nondegenerate) :
    IsSymplecticStructure ω ↔ IsRelativeDiffOp (sympFlat ω) := by
  rw [isSymplecticStructure_iff, isRelativeDiffOp_sympFlat_iff_isLieTwoCocycle halt]
  exact ⟨fun h ↦ h.2.2, fun hc ↦ ⟨halt, hnd, hc⟩⟩

/-- When $\omega^\natural$ is represented by a linear equivalence $e : L \simeq_R L^*$, $\omega$ is
a symplectic structure if and only if $e^{-1}$ is a Kupershmidt $\mathcal{O}$-operator with respect
to the coadjoint representation. -/
theorem isSymplecticStructure_iff_isKupershmidtOOperator {ω : LinearMap.BilinForm R L}
    (halt : ω.IsAlt) (hnd : ω.Nondegenerate) (e : L ≃ₗ[R] Module.Dual R L)
    (he : ∀ x y : L, e x y = ω x y) :
    IsSymplecticStructure ω ↔ LieModule.IsKupershmidtOOperator e.symm.toLinearMap := by
  have hflat : e.toLinearMap = sympFlat ω := LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ he x y
  rw [isSymplecticStructure_iff_isRelativeDiffOp halt hnd, ← hflat]
  exact isRelativeDiffOp_iff_isKupershmidtOOperator_symm e

end Symplectic

section SymplecticFiniteDim

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Finite-dimensional characterization: a nondegenerate alternating bilinear form $\omega$ is a
symplectic structure if and only if $(\omega.\mathrm{toDual})^{-1}$ is a Kupershmidt
$\mathcal{O}$-operator with respect to the coadjoint representation. -/
theorem isSymplecticStructure_iff_isKupershmidtOOperator_toDual {ω : LinearMap.BilinForm K L}
    (halt : ω.IsAlt) (hnd : ω.Nondegenerate) :
    IsSymplecticStructure ω ↔ LieModule.IsKupershmidtOOperator (ω.toDual hnd).symm.toLinearMap :=
  isSymplecticStructure_iff_isKupershmidtOOperator halt hnd (ω.toDual hnd) (fun _ _ ↦ rfl)

end SymplecticFiniteDim

/-! ### 3. Pre-Lie Algebras and Hessian Structures -/

section HessianEquivalence

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- A bilinear form $\mathscr{B}$ on $A$ satisfies the Hessian identity if and only if
$\mathscr{B}^\natural$ is a relative differential operator on the sub-adjacent Lie algebra $A^c$
with respect to the coregular representation. -/
theorem isRelativeDiffOp_hessFlat_iff (B : LinearMap.BilinForm R A) :
    IsRelativeDiffOp (hessFlat B) ↔
      ∀ x y z : A, B (x * y) z - B x (y * z) = B (y * x) z - B y (x * z) := by
  rw [isRelativeDiffOp_iff]
  constructor
  · intro h x y z
    have hxyz := congrArg (fun ξ : CoregularDual R A ↦ ξ.toDual z) (h x y)
    simp only [hessFlat_apply_toDual_apply, CoregularDual.toDual_sub, LinearMap.sub_apply,
      CoregularDual.lie_toDual_apply] at hxyz
    have hbr : ⁅x, y⁆ = x * y - y * x := rfl
    rw [hbr, map_sub, LinearMap.sub_apply] at hxyz
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr hxyz]; abel)
  · intro h x y
    ext z
    simp only [hessFlat_apply_toDual_apply, CoregularDual.toDual_sub, LinearMap.sub_apply,
      CoregularDual.lie_toDual_apply]
    have hbr : ⁅x, y⁆ = x * y - y * x := rfl
    rw [hbr, map_sub, LinearMap.sub_apply]
    exact eq_of_sub_eq_zero (by rw [← sub_eq_zero.mpr (h x y z)]; abel)

/-- A symmetric nondegenerate bilinear form $\mathscr{B}$ on $A$ is a Hessian structure if and only
if $\mathscr{B}^\natural$ is a relative differential operator on $A^c$ with respect to the
coregular representation. -/
theorem isHessianStructure_iff_isRelativeDiffOp {B : LinearMap.BilinForm R A}
    (hsymm : B.IsSymm) (hnd : B.Nondegenerate) :
    IsHessianStructure B ↔ IsRelativeDiffOp (hessFlat B) := by
  rw [isHessianStructure_iff, isRelativeDiffOp_hessFlat_iff]
  exact ⟨fun h ↦ h.2.2, fun hc ↦ ⟨hsymm, hnd, hc⟩⟩

/-- When $\mathscr{B}^\natural$ is represented by a linear equivalence $e : A \simeq_R A^*$,
$\mathscr{B}$ is a Hessian structure if and only if $e^{-1}$ is a Kupershmidt
$\mathcal{O}$-operator with respect to the coregular representation. -/
theorem isHessianStructure_iff_isKupershmidtOOperator {B : LinearMap.BilinForm R A}
    (hsymm : B.IsSymm) (hnd : B.Nondegenerate) (e : A ≃ₗ[R] CoregularDual R A)
    (he : ∀ x y : A, (e x).toDual y = B x y) :
    IsHessianStructure B ↔ LieModule.IsKupershmidtOOperator e.symm.toLinearMap := by
  have hflat : e.toLinearMap = hessFlat B := by
    ext x y
    simpa only [LinearEquiv.coe_toLinearMap, hessFlat_apply_toDual_apply] using he x y
  rw [isHessianStructure_iff_isRelativeDiffOp hsymm hnd, ← hflat]
  exact isRelativeDiffOp_iff_isKupershmidtOOperator_symm e

end HessianEquivalence

section HessianFiniteDim

variable {K A : Type*} [Field K] [LeftPreLieRing A] [LeftPreLieAlgebra K A]
  [FiniteDimensional K A]

/-- Finite-dimensional characterization: a symmetric nondegenerate bilinear form $\mathscr{B}$ on a
left pre-Lie algebra $A$ is a Hessian structure if and only if $(\mathscr{B}^\natural)^{-1}$ is a
Kupershmidt $\mathcal{O}$-operator on $A^c$ with respect to the coregular representation. -/
theorem isHessianStructure_iff_isKupershmidtOOperator_toDual {B : LinearMap.BilinForm K A}
    (hsymm : B.IsSymm) (hnd : B.Nondegenerate) :
    IsHessianStructure B ↔ LieModule.IsKupershmidtOOperator (hessToDual B hnd).symm.toLinearMap :=
  isHessianStructure_iff_isKupershmidtOOperator hsymm hnd (hessToDual B hnd) (fun _ _ ↦ rfl)

end HessianFiniteDim

/-! ### 4. Nijenhuis Operators and Deformed Lie Brackets -/

section Nijenhuis

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Alternating property $[x, x]_N = 0$ of the deformed bracket for any endomorphism $N$. -/
theorem deformedBracket_self (N : Module.End R L) (x : L) :
    deformedBracket N x x = 0 := by
  simp only [deformedBracket_apply, lie_self, map_zero, sub_zero]
  rw [← lie_skew x (N x), add_neg_cancel]

/-- Skew-symmetry $[y, x]_N = -[x, y]_N$ of the deformed bracket for any endomorphism $N$. -/
theorem deformedBracket_skew (N : Module.End R L) (x y : L) :
    deformedBracket N y x = -deformedBracket N x y := by
  simp only [deformedBracket_apply]
  rw [← lie_skew x (N y), ← lie_skew (N x) y, ← lie_skew x y, map_neg]
  abel

/-- Negation preserves Nijenhuis operators. -/
theorem IsNijenhuisOp.neg {N : Module.End R L} (hN : IsNijenhuisOp N) : IsNijenhuisOp (-N) := by
  rw [isNijenhuisOp_iff] at hN ⊢
  intro x y
  simp only [LinearMap.neg_apply, neg_lie, lie_neg, neg_neg, hN x y]
  rw [← map_neg]
  congr 1
  abel

/-- Negating a para-complex structure yields a para-complex structure. -/
theorem IsParaComplexOp.neg {N : Module.End R L} (hN : IsParaComplexOp N) :
    IsParaComplexOp (-N) := by
  rw [isParaComplexOp_iff] at hN ⊢
  exact ⟨by simpa [LinearMap.neg_comp, LinearMap.comp_neg] using hN.1, hN.2.neg⟩

/-- Negating a complex structure yields a complex structure. -/
theorem IsComplexOp.neg {N : Module.End R L} (hN : IsComplexOp N) : IsComplexOp (-N) := by
  rw [isComplexOp_iff] at hN ⊢
  exact ⟨by simpa [LinearMap.neg_comp, LinearMap.comp_neg] using hN.1, hN.2.neg⟩

/-- For a Nijenhuis operator $N$, $N([x, y]_N) = [N(x), N(y)]$. -/
theorem IsNijenhuisOp.map_deformedBracket {N : Module.End R L} (hN : IsNijenhuisOp N) (x y : L) :
    N (deformedBracket N x y) = ⁅N x, N y⁆ :=
  (isNijenhuisOp_iff.mp hN x y).symm

/-- For a Nijenhuis operator $N$, `deformedBracket N` satisfies the cyclic Jacobi identity. -/
theorem IsNijenhuisOp.deformedBracket_jacobi {N : Module.End R L} (hN : IsNijenhuisOp N)
    (x y z : L) :
    deformedBracket N x (deformedBracket N y z) +
        deformedBracket N y (deformedBracket N z x) +
        deformedBracket N z (deformedBracket N x y) = 0 := by
  have hNxy (a b : L) : N (deformedBracket N a b) = ⁅N a, N b⁆ := hN.map_deformedBracket a b
  have hNt (a b : L) :
      ⁅N a, N b⁆ = N (⁅N a, b⁆ + ⁅a, N b⁆ - N ⁅a, b⁆) := isNijenhuisOp_iff.mp hN a b
  have hexp (a b c : L) :
      deformedBracket N a (deformedBracket N b c) =
        ⁅N a, ⁅N b, c⁆⁆ + ⁅N a, ⁅b, N c⁆⁆ + ⁅a, ⁅N b, N c⁆⁆ -
          N (⁅N a, ⁅b, c⁆⁆ + ⁅a, ⁅N b, c⁆⁆ + ⁅a, ⁅b, N c⁆⁆ - N ⁅a, ⁅b, c⁆⁆) := by
    rw [deformedBracket_apply, hNxy b c, deformedBracket_apply]
    simp only [lie_sub, lie_add, map_sub, map_add, hNt a ⁅b, c⁆]
    abel
  rw [hexp x y z, hexp y z x, hexp z x y]
  have hj1 : ⁅N x, ⁅N y, z⁆⁆ + ⁅N y, ⁅z, N x⁆⁆ + ⁅z, ⁅N x, N y⁆⁆ = 0 := by
    simpa [LieAlgebra.lieBracket_apply] using LieAlgebra.lieBracket_jacobi R L (N x) (N y) z
  have hj2 : ⁅N y, ⁅N z, x⁆⁆ + ⁅N z, ⁅x, N y⁆⁆ + ⁅x, ⁅N y, N z⁆⁆ = 0 := by
    simpa [LieAlgebra.lieBracket_apply] using LieAlgebra.lieBracket_jacobi R L (N y) (N z) x
  have hj3 : ⁅N z, ⁅N x, y⁆⁆ + ⁅N x, ⁅y, N z⁆⁆ + ⁅y, ⁅N z, N x⁆⁆ = 0 := by
    simpa [LieAlgebra.lieBracket_apply] using LieAlgebra.lieBracket_jacobi R L (N z) (N x) y
  have hk1 : ⁅N x, ⁅y, z⁆⁆ + ⁅y, ⁅z, N x⁆⁆ + ⁅z, ⁅N x, y⁆⁆ = 0 := by
    simpa [LieAlgebra.lieBracket_apply] using LieAlgebra.lieBracket_jacobi R L (N x) y z
  have hk2 : ⁅N y, ⁅z, x⁆⁆ + ⁅z, ⁅x, N y⁆⁆ + ⁅x, ⁅N y, z⁆⁆ = 0 := by
    simpa [LieAlgebra.lieBracket_apply] using LieAlgebra.lieBracket_jacobi R L (N y) z x
  have hk3 : ⁅N z, ⁅x, y⁆⁆ + ⁅x, ⁅y, N z⁆⁆ + ⁅y, ⁅N z, x⁆⁆ = 0 := by
    simpa [LieAlgebra.lieBracket_apply] using LieAlgebra.lieBracket_jacobi R L (N z) x y
  have h0 : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
    simpa [LieAlgebra.lieBracket_apply] using LieAlgebra.lieBracket_jacobi R L x y z
  have houter :
      (⁅N x, ⁅N y, z⁆⁆ + ⁅N x, ⁅y, N z⁆⁆ + ⁅x, ⁅N y, N z⁆⁆) +
        (⁅N y, ⁅N z, x⁆⁆ + ⁅N y, ⁅z, N x⁆⁆ + ⁅y, ⁅N z, N x⁆⁆) +
        (⁅N z, ⁅N x, y⁆⁆ + ⁅N z, ⁅x, N y⁆⁆ + ⁅z, ⁅N x, N y⁆⁆) = 0 := by
    calc _ = (⁅N x, ⁅N y, z⁆⁆ + ⁅N y, ⁅z, N x⁆⁆ + ⁅z, ⁅N x, N y⁆⁆) +
            (⁅N y, ⁅N z, x⁆⁆ + ⁅N z, ⁅x, N y⁆⁆ + ⁅x, ⁅N y, N z⁆⁆) +
            (⁅N z, ⁅N x, y⁆⁆ + ⁅N x, ⁅y, N z⁆⁆ + ⁅y, ⁅N z, N x⁆⁆) := by abel
      _ = 0 := by rw [hj1, hj2, hj3, add_zero, add_zero]
  have hinner :
      (⁅N x, ⁅y, z⁆⁆ + ⁅x, ⁅N y, z⁆⁆ + ⁅x, ⁅y, N z⁆⁆ - N ⁅x, ⁅y, z⁆⁆) +
        (⁅N y, ⁅z, x⁆⁆ + ⁅y, ⁅N z, x⁆⁆ + ⁅y, ⁅z, N x⁆⁆ - N ⁅y, ⁅z, x⁆⁆) +
        (⁅N z, ⁅x, y⁆⁆ + ⁅z, ⁅N x, y⁆⁆ + ⁅z, ⁅x, N y⁆⁆ - N ⁅z, ⁅x, y⁆⁆) = 0 := by
    calc _ = (⁅N x, ⁅y, z⁆⁆ + ⁅y, ⁅z, N x⁆⁆ + ⁅z, ⁅N x, y⁆⁆) +
            (⁅N y, ⁅z, x⁆⁆ + ⁅z, ⁅x, N y⁆⁆ + ⁅x, ⁅N y, z⁆⁆) +
            (⁅N z, ⁅x, y⁆⁆ + ⁅x, ⁅y, N z⁆⁆ + ⁅y, ⁅N z, x⁆⁆) -
            N (⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by
              simp only [map_add]; abel
      _ = 0 := by rw [hk1, hk2, hk3, h0, map_zero]; abel
  calc _ = ((⁅N x, ⁅N y, z⁆⁆ + ⁅N x, ⁅y, N z⁆⁆ + ⁅x, ⁅N y, N z⁆⁆) +
            (⁅N y, ⁅N z, x⁆⁆ + ⁅N y, ⁅z, N x⁆⁆ + ⁅y, ⁅N z, N x⁆⁆) +
            (⁅N z, ⁅N x, y⁆⁆ + ⁅N z, ⁅x, N y⁆⁆ + ⁅z, ⁅N x, N y⁆⁆)) -
            N ((⁅N x, ⁅y, z⁆⁆ + ⁅x, ⁅N y, z⁆⁆ + ⁅x, ⁅y, N z⁆⁆ - N ⁅x, ⁅y, z⁆⁆) +
              (⁅N y, ⁅z, x⁆⁆ + ⁅y, ⁅N z, x⁆⁆ + ⁅y, ⁅z, N x⁆⁆ - N ⁅y, ⁅z, x⁆⁆) +
              (⁅N z, ⁅x, y⁆⁆ + ⁅z, ⁅N x, y⁆⁆ + ⁅z, ⁅x, N y⁆⁆ - N ⁅z, ⁅x, y⁆⁆)) := by
              simp only [map_add]; abel
    _ = 0 := by rw [houter, hinner, map_zero, sub_self]

/-- For a Nijenhuis operator $N$, `deformedBracket N` is a Lie bracket on $L$. -/
theorem IsNijenhuisOp.isLieBracket_deformedBracket {N : Module.End R L} (hN : IsNijenhuisOp N) :
    LinearMap.IsLieBracket (deformedBracket N) :=
  ⟨deformedBracket_self N, hN.deformedBracket_jacobi⟩

/-- `LieRing` instance on `LinearMap.BilinLie (deformedBracket N)` for a Nijenhuis operator $N$. -/
@[instance_reducible]
def IsNijenhuisOp.deformedLieRing {N : Module.End R L} (hN : IsNijenhuisOp N) :
    LieRing (LinearMap.BilinLie (deformedBracket N)) :=
  LinearMap.BilinLie.lieRing (deformedBracket_self N) hN.deformedBracket_jacobi

/-- `LieAlgebra` instance on `LinearMap.BilinLie (deformedBracket N)` for a Nijenhuis operator
$N$. -/
@[instance_reducible]
def IsNijenhuisOp.deformedLieAlgebra {N : Module.End R L} (hN : IsNijenhuisOp N) :
    @LieAlgebra R (LinearMap.BilinLie (deformedBracket N)) _ hN.deformedLieRing :=
  LinearMap.BilinLie.lieAlgebra (deformedBracket_self N) hN.deformedBracket_jacobi

/-- Fact-keyed `LieRing` instance on `LinearMap.BilinLie (deformedBracket N)`. -/
instance instLieRingBilinLieDeformedBracket (N : Module.End R L) [hN : Fact (IsNijenhuisOp N)] :
    LieRing (LinearMap.BilinLie (deformedBracket N)) :=
  hN.out.deformedLieRing

/-- Fact-keyed `LieAlgebra` instance on `LinearMap.BilinLie (deformedBracket N)`. -/
instance instLieAlgebraBilinLieDeformedBracket (N : Module.End R L)
    [hN : Fact (IsNijenhuisOp N)] :
    LieAlgebra R (LinearMap.BilinLie (deformedBracket N)) :=
  hN.out.deformedLieAlgebra

/-- A Nijenhuis operator $N$ defines a Lie algebra morphism $(L, [\cdot, \cdot]_N) \to (L,
[\cdot, \cdot])$. -/
def IsNijenhuisOp.toDeformedLieHom {N : Module.End R L} (hN : IsNijenhuisOp N) :
    @LieHom R (LinearMap.BilinLie (deformedBracket N)) L _
      hN.deformedLieRing hN.deformedLieAlgebra _ _ :=
  @LieHom.mk R (LinearMap.BilinLie (deformedBracket N)) L _
    hN.deformedLieRing hN.deformedLieAlgebra _ _
    { toFun := fun x ↦ N x.val
      map_add' := fun x y ↦ map_add N x.val y.val
      map_smul' := fun r x ↦ map_smul N r x.val }
    (fun {x y} ↦ hN.map_deformedBracket x.val y.val)

/-- Pointwise evaluation of `IsNijenhuisOp.toDeformedLieHom`. -/
@[simp, grind =]
theorem IsNijenhuisOp.toDeformedLieHom_apply {N : Module.End R L} (hN : IsNijenhuisOp N)
    (x : LinearMap.BilinLie (deformedBracket N)) :
    @DFunLike.coe
      (@LieHom R (LinearMap.BilinLie (deformedBracket N)) L _
        hN.deformedLieRing hN.deformedLieAlgebra _ _)
      _ _ _ hN.toDeformedLieHom x = N x.val := rfl

/-- Fact-keyed Lie algebra morphism $(L, [\cdot, \cdot]_N) \to (L, [\cdot, \cdot])$ induced by a
Nijenhuis operator $N$. -/
def IsNijenhuisOp.deformedLieHom (N : Module.End R L) [hN : Fact (IsNijenhuisOp N)] :
    LinearMap.BilinLie (deformedBracket N) →ₗ⁅R⁆ L where
  toFun x := N x.val
  map_add' x y := map_add N x.val y.val
  map_smul' r x := map_smul N r x.val
  map_lie' {x y} := hN.out.map_deformedBracket x.val y.val

/-- Pointwise evaluation of `IsNijenhuisOp.deformedLieHom`. -/
@[simp, grind =]
theorem IsNijenhuisOp.deformedLieHom_apply (N : Module.End R L) [Fact (IsNijenhuisOp N)]
    (x : LinearMap.BilinLie (deformedBracket N)) :
    IsNijenhuisOp.deformedLieHom N x = N x.val := rfl

/-- Bridge from `IsComplexOp` to `LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket R L)`. -/
theorem isComplexOp_iff_isComplexLieStructure (N : Module.End R L) :
    IsComplexOp N ↔ LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket R L) N := by
  rw [isComplexOp_iff, LinearMap.isComplexLieStructure_iff, isNijenhuisOp_def]

/-- When a para-complex Nijenhuis operator $K$ anticommutes with a complex structure $J$
($K \circ J = -J \circ K$), its $+1$ and $-1$ eigenspaces are isomorphic via $J$, so it satisfies
`LinearMap.IsParaComplexLieStructure`. -/
theorem isParaComplexLieStructure_of_anticomm {J K : Module.End R L}
    (hJ : J ∘ₗ J = -LinearMap.id) (hK : IsParaComplexOp K) (hKJ : K ∘ₗ J = -(J ∘ₗ K)) :
    LinearMap.IsParaComplexLieStructure (LieAlgebra.lieBracket R L) K := by
  have hK' := isParaComplexOp_iff.mp hK
  refine ⟨hK'.1, ?_, ⟨(LinearMap.eigenspaceEquivOfAnticomm hJ hKJ).symm⟩⟩
  rw [← isNijenhuisOp_def K]
  exact hK'.2

end Nijenhuis

/-! ### 5. Properties of $\varepsilon$-Hyper Relative Differential Operators -/

section ZMod3Helpers

private lemma eps_sq_eq_one {R : Type*} [CommRing R] {ε : ZMod 3 → R}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (i : ZMod 3) : ε i * ε i = 1 := by
  rcases hε i with hi | hi <;> simp [hi]

private lemma eps_prod_eq {R : Type*} [CommRing R] (ε : ZMod 3 → R) (i : ZMod 3) :
    ε 1 * ε 2 * ε 3 = ε (i - 1) * ε i * ε (i + 1) := by
  fin_cases i
  · change ε 1 * ε 2 * ε 0 = ε 2 * ε 0 * ε 1; ring
  · change ε 1 * ε 2 * ε 0 = ε 0 * ε 1 * ε 2; ring
  · change ε 1 * ε 2 * ε 0 = ε 1 * ε 2 * ε 0; ring

private lemma zmod3_sub_add_one (i : ZMod 3) : i - 1 + 1 = i := by ring
private lemma zmod3_sub_sub_one (i : ZMod 3) : i - 1 - 1 = i + 1 := by fin_cases i <;> decide
private lemma zmod3_add_add_one (i : ZMod 3) : i + 1 + 1 = i - 1 := by fin_cases i <;> decide
private lemma zmod3_add_sub_one (i : ZMod 3) : i + 1 - 1 = i := by ring

private lemma zmod3_ne_cases {i j : ZMod 3} (hij : i ≠ j) : j = i + 1 ∨ j = i - 1 := by
  have h : ∀ a b : ZMod 3, a ≠ b → b = a + 1 ∨ b = a - 1 := by decide
  exact h i j hij

private lemma zmod3_cases (k i : ZMod 3) : k = i ∨ k = i + 1 ∨ k = i - 1 := by
  have h : ∀ a b : ZMod 3, a = b ∨ a = b + 1 ∨ a = b - 1 := by decide
  exact h k i

private lemma zmod3_add_one_ne_self (i : ZMod 3) : i + 1 ≠ i := by
  have h : ∀ a : ZMod 3, a + 1 ≠ a := by decide
  exact h i

private lemma zmod3_sub_one_ne_self (i : ZMod 3) : i - 1 ≠ i := by
  have h : ∀ a : ZMod 3, a - 1 ≠ a := by decide
  exact h i

private lemma zmod3_sub_one_ne_add_one (i : ZMod 3) : i - 1 ≠ i + 1 := by
  have h : ∀ a : ZMod 3, a - 1 ≠ a + 1 := by decide
  exact h i

end ZMod3Helpers

section LinearTripleProps

variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup V] [Module R V]

/-- For any triple of linear equivalences $d : \mathbb{Z}_3 \to (L \simeq_R V)$,
$T_i \circ S_{i-1} = N_{i-1} \circ T_i = T_{i+1}$. -/
theorem inv_comp_dualNijOp_sub_one (d : ZMod 3 → L ≃ₗ[R] V) (i : ZMod 3) :
    (d i).symm.toLinearMap ∘ₗ dualNijOp d (i - 1) = nijOp d (i - 1) ∘ₗ (d i).symm.toLinearMap ∧
      nijOp d (i - 1) ∘ₗ (d i).symm.toLinearMap = (d (i + 1)).symm.toLinearMap := by
  have h1 : (d i).symm.toLinearMap ∘ₗ dualNijOp d (i - 1) = (d (i + 1)).symm.toLinearMap := by
    rw [dualNijOp_def, zmod3_sub_add_one, zmod3_sub_sub_one]
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have h2 : nijOp d (i - 1) ∘ₗ (d i).symm.toLinearMap = (d (i + 1)).symm.toLinearMap := by
    rw [nijOp_def, zmod3_sub_sub_one, zmod3_sub_add_one]
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  exact ⟨h1.trans h2.symm, h2⟩

/-- For any triple of linear equivalences $d : \mathbb{Z}_3 \to (L \simeq_R V)$,
$d_i \circ N_{i+1} = S_{i+1} \circ d_i = d_{i-1}$. -/
theorem comp_nijOp_add_one (d : ZMod 3 → L ≃ₗ[R] V) (i : ZMod 3) :
    (d i).toLinearMap ∘ₗ nijOp d (i + 1) = dualNijOp d (i + 1) ∘ₗ (d i).toLinearMap ∧
      dualNijOp d (i + 1) ∘ₗ (d i).toLinearMap = (d (i - 1)).toLinearMap := by
  have h1 : (d i).toLinearMap ∘ₗ nijOp d (i + 1) = (d (i - 1)).toLinearMap := by
    rw [nijOp_def, zmod3_add_sub_one, zmod3_add_add_one]
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  have h2 : dualNijOp d (i + 1) ∘ₗ (d i).toLinearMap = (d (i - 1)).toLinearMap := by
    rw [dualNijOp_def, zmod3_add_sub_one, zmod3_add_add_one]
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  exact ⟨h1.trans h2.symm, h2⟩

end LinearTripleProps

namespace IsHyperRDO

section AlgebraicProps

variable {R L V : Type*} [CommRing R] [LieRing L] [Module R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]
variable {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}

/-- Every sign parameter satisfies $\varepsilon_i = 1$ or $\varepsilon_i = -1$. -/
theorem eps_cases (h : IsHyperRDO ε d) (i : ZMod 3) : ε i = 1 ∨ ε i = -1 :=
  (isHyperRDO_iff.mp h).1 i

/-- Squaring any sign parameter gives $\varepsilon_i^2 = 1$. -/
theorem eps_mul_self (h : IsHyperRDO ε d) (i : ZMod 3) : ε i * ε i = 1 :=
  eps_sq_eq_one h.eps_cases i

/-- Every component $d_i$ of an $\varepsilon$-hyper RDO is a relative differential operator. -/
theorem isRelativeDiffOp (h : IsHyperRDO ε d) (i : ZMod 3) :
    IsRelativeDiffOp (d i).toLinearMap :=
  (isHyperRDO_iff.mp h).2.1 i

/-- Every inverse $T_i = d_i^{-1}$ of an $\varepsilon$-hyper RDO is a Kupershmidt
$\mathcal{O}$-operator. -/
theorem isKupershmidtOOperator (h : IsHyperRDO ε d) (i : ZMod 3) :
    LieModule.IsKupershmidtOOperator (d i).symm.toLinearMap :=
  (isRelativeDiffOp_iff_isKupershmidtOOperator_symm (d i)).mp (h.isRelativeDiffOp i)

/-- Quadratic identity $N_i^2 = \varepsilon_i \mathrm{id}_L$ for an $\varepsilon$-hyper RDO. -/
theorem nijOp_comp_self (h : IsHyperRDO ε d) (i : ZMod 3) :
    nijOp d i ∘ₗ nijOp d i = ε i • LinearMap.id :=
  (isHyperRDO_iff.mp h).2.2 i

/-- Pointwise quadratic identity $N_i(N_i(x)) = \varepsilon_i \cdot x$. -/
theorem nijOp_apply_apply (h : IsHyperRDO ε d) (i : ZMod 3) (x : L) :
    nijOp d i (nijOp d i x) = ε i • x := by
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
    LinearMap.congr_fun (h.nijOp_comp_self i) x

/-- Identity $d_{i+1} \circ T_{i-1} \circ d_{i+1} = \varepsilon_i \, d_{i-1}$. -/
theorem comp_symm_comp_eq (h : IsHyperRDO ε d) (i : ZMod 3) :
    (d (i + 1)).toLinearMap ∘ₗ (d (i - 1)).symm.toLinearMap ∘ₗ (d (i + 1)).toLinearMap =
      ε i • (d (i - 1)).toLinearMap := by
  ext x
  have hnn := congrArg (d (i - 1)) (h.nijOp_apply_apply i x)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, nijOp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.smul_apply, map_smul] using hnn

/-- Identity $d_{i+1} \circ T_{i-1} = \varepsilon_i \, d_{i-1} \circ T_{i+1}$. -/
theorem comp_symm_eq (h : IsHyperRDO ε d) (i : ZMod 3) :
    (d (i + 1)).toLinearMap ∘ₗ (d (i - 1)).symm.toLinearMap =
      ε i • ((d (i - 1)).toLinearMap ∘ₗ (d (i + 1)).symm.toLinearMap) := by
  ext v
  have h1 := congrArg (fun f : L →ₗ[R] V ↦ f ((d (i + 1)).symm v)) (h.comp_symm_comp_eq i)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.smul_apply] using h1

/-- Identity $T_{i+1} \circ d_{i-1} = \varepsilon_i \, T_{i-1} \circ d_{i+1} = \varepsilon_i N_i$.
-/
theorem symm_comp_eq (h : IsHyperRDO ε d) (i : ZMod 3) :
    (d (i + 1)).symm.toLinearMap ∘ₗ (d (i - 1)).toLinearMap = ε i • nijOp d i := by
  ext x
  have h1 := congrArg (d (i + 1)).symm (LinearMap.congr_fun (h.comp_symm_eq i) ((d (i + 1)) x))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    LinearMap.smul_apply, map_smul] at h1
  have h2 := congrArg (ε i • ·) h1.symm
  rw [smul_smul, h.eps_mul_self i, one_smul] at h2
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply,
    nijOp_apply] using h2

/-- Every $S_i = d_{i+1} \circ d_{i-1}^{-1}$ satisfies $S_i^2 = \varepsilon_i \mathrm{id}_V$. -/
theorem dualNijOp_comp_self (h : IsHyperRDO ε d) (i : ZMod 3) :
    dualNijOp d i ∘ₗ dualNijOp d i = ε i • LinearMap.id := by
  ext v
  have hnn := h.nijOp_apply_apply i ((d (i - 1)).symm v)
  have h2 := congrArg (d (i - 1)) hnn
  simpa only [nijOp_apply, dualNijOp_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, LinearEquiv.apply_symm_apply] using h2

/-- Cyclic metric identity
$h^\flat = \varepsilon_{i-1} \varepsilon_{i+1} \, d_{i-1} \circ d_i^{-1} \circ d_{i+1}$
for every $i \in \mathbb{Z}_3$. -/
theorem hFlat_eq (h : IsHyperRDO ε d) (i : ZMod 3) :
    hFlat ε d =
      (ε (i - 1) * ε (i + 1)) •
        ((d (i - 1)).toLinearMap ∘ₗ (d i).symm.toLinearMap ∘ₗ (d (i + 1)).toLinearMap) := by
  have h1 : hFlat ε d =
      (ε 0 * ε 2) • ((d 0).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap) := by
    rw [hFlat_def]; rfl
  have h12 : (ε 0 * ε 2) • ((d 0).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap) =
      (ε 1 * ε 0) • ((d 1).toLinearMap ∘ₗ (d 2).symm.toLinearMap ∘ₗ (d 0).toLinearMap) := by
    have hc2 := h.comp_symm_eq 2
    have hs1 := h.symm_comp_eq 1
    rw [show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) - 1 = 1 by decide] at hc2
    rw [show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
      nijOp_def, show (1 : ZMod 3) - 1 = 0 by decide, show (1 : ZMod 3) + 1 = 2 by decide] at hs1
    ext x
    have hstep1 := congrArg (fun f : V →ₗ[R] V ↦ f (d 2 x)) hc2
    have hstep2 := congrArg (d 1) (LinearMap.congr_fun hs1 x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply]
      at hstep1 ⊢
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply, map_smul]
      at hstep2
    rw [hstep1, smul_smul, mul_assoc, h.eps_mul_self 2, mul_one]
    have h2' := congrArg (ε 1 • ·) hstep2.symm
    rw [smul_smul, h.eps_mul_self 1, one_smul] at h2'
    rw [h2', smul_smul, mul_comm (ε 0) (ε 1)]
  have h20 : (ε 1 * ε 0) • ((d 1).toLinearMap ∘ₗ (d 2).symm.toLinearMap ∘ₗ (d 0).toLinearMap) =
      (ε 2 * ε 1) • ((d 2).toLinearMap ∘ₗ (d 0).symm.toLinearMap ∘ₗ (d 1).toLinearMap) := by
    have hc0 := h.comp_symm_eq 0
    have hs2 := h.symm_comp_eq 2
    rw [show (0 : ZMod 3) + 1 = 1 by decide, show (0 : ZMod 3) - 1 = 2 by decide] at hc0
    rw [show (2 : ZMod 3) + 1 = 0 by decide, show (2 : ZMod 3) - 1 = 1 by decide,
      nijOp_def, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 0 by decide] at hs2
    ext x
    have hstep1 := congrArg (fun f : V →ₗ[R] V ↦ f (d 0 x)) hc0
    have hstep2 := congrArg (d 2) (LinearMap.congr_fun hs2 x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply]
      at hstep1 ⊢
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply, map_smul]
      at hstep2
    rw [hstep1, smul_smul, mul_assoc, h.eps_mul_self 0, mul_one]
    have h2' := congrArg (ε 2 • ·) hstep2.symm
    rw [smul_smul, h.eps_mul_self 2, one_smul] at h2'
    rw [h2', smul_smul, mul_comm (ε 1) (ε 2)]
  fin_cases i
  · exact h1.trans (h12.trans h20)
  · exact h1
  · exact h1.trans h12

/-- The linear equivalence $h^\flat : L \simeq_R V$ associated to an $\varepsilon$-hyper RDO. -/
def hFlatEquiv (h : IsHyperRDO ε d) : L ≃ₗ[R] V where
  toLinearMap := hFlat ε d
  invFun := hFlatInv ε d
  left_inv x := by
    have he1 : (ε 3 * ε 2) * (ε 3 * ε 2) = 1 := by
      calc (ε 3 * ε 2) * (ε 3 * ε 2) = (ε 3 * ε 3) * (ε 2 * ε 2) := by ring
        _ = 1 := by rw [h.eps_mul_self 3, h.eps_mul_self 2, mul_one]
    change hFlatInv ε d (hFlat ε d x) = x
    simp only [hFlatInv_apply, hFlat_apply, map_smul, LinearEquiv.symm_apply_apply,
      LinearEquiv.apply_symm_apply, smul_smul, he1, one_smul]
  right_inv v := by
    have he1 : (ε 3 * ε 2) * (ε 3 * ε 2) = 1 := by
      calc (ε 3 * ε 2) * (ε 3 * ε 2) = (ε 3 * ε 3) * (ε 2 * ε 2) := by ring
        _ = 1 := by rw [h.eps_mul_self 3, h.eps_mul_self 2, mul_one]
    change hFlat ε d (hFlatInv ε d v) = v
    simp only [hFlat_apply, hFlatInv_apply, map_smul, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply, smul_smul, he1, one_smul]

/-- Underlying forward linear map of `hFlatEquiv` is `hFlat ε d`. -/
@[simp, grind =]
theorem toLinearMap_hFlatEquiv (h : IsHyperRDO ε d) :
    h.hFlatEquiv.toLinearMap = hFlat ε d := rfl

/-- Underlying inverse linear map of `hFlatEquiv` is `hFlatInv ε d`. -/
@[simp, grind =]
theorem symm_toLinearMap_hFlatEquiv (h : IsHyperRDO ε d) :
    h.hFlatEquiv.symm.toLinearMap = hFlatInv ε d := rfl

/-- Left inverse identity `hFlatInv ε d ∘ₗ hFlat ε d = LinearMap.id`. -/
theorem hFlatInv_comp_hFlat (h : IsHyperRDO ε d) :
    hFlatInv ε d ∘ₗ hFlat ε d = LinearMap.id :=
  LinearMap.ext fun x ↦ h.hFlatEquiv.left_inv x

/-- Right inverse identity `hFlat ε d ∘ₗ hFlatInv ε d = LinearMap.id`. -/
theorem hFlat_comp_hFlatInv (h : IsHyperRDO ε d) :
    hFlat ε d ∘ₗ hFlatInv ε d = LinearMap.id :=
  LinearMap.ext fun v ↦ h.hFlatEquiv.right_inv v

/-- Formula for `hFlatInv ε d` at any $i \in \mathbb{Z}_3$:
$(h^\flat)^{-1} = \varepsilon_{i-1} \varepsilon_{i+1} \, d_{i+1}^{-1} \circ d_i \circ d_{i-1}^{-1}$.
-/
theorem hFlatInv_eq (h : IsHyperRDO ε d) (i : ZMod 3) :
    hFlatInv ε d =
      (ε (i - 1) * ε (i + 1)) •
        ((d (i + 1)).symm.toLinearMap ∘ₗ (d i).toLinearMap ∘ₗ (d (i - 1)).symm.toLinearMap) := by
  have he : (ε (i - 1) * ε (i + 1)) * (ε (i - 1) * ε (i + 1)) = 1 := by
    calc (ε (i - 1) * ε (i + 1)) * (ε (i - 1) * ε (i + 1))
        = (ε (i - 1) * ε (i - 1)) * (ε (i + 1) * ε (i + 1)) := by ring
      _ = 1 := by rw [h.eps_mul_self (i - 1), h.eps_mul_self (i + 1), mul_one]
  ext v
  apply h.hFlatEquiv.injective
  have hrf : h.hFlatEquiv (hFlatInv ε d v) = v := h.hFlatEquiv.right_inv v
  rw [hrf]
  change v = hFlat ε d _
  rw [h.hFlat_eq i]
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_smul,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, smul_smul, he, one_smul]

/-- Fundamental identity $T_i \circ S_i = \varepsilon_1 \varepsilon_2 \varepsilon_3 \, N_i \circ
T_i = \varepsilon_{i+1} (h^\flat)^{-1}$. -/
theorem inv_comp_dualNijOp_eq (h : IsHyperRDO ε d) (i : ZMod 3) :
    (d i).symm.toLinearMap ∘ₗ dualNijOp d i =
        (ε 1 * ε 2 * ε 3) • (nijOp d i ∘ₗ (d i).symm.toLinearMap) ∧
      (ε 1 * ε 2 * ε 3) • (nijOp d i ∘ₗ (d i).symm.toLinearMap) =
        ε (i + 1) • hFlatInv ε d := by
  have hright : (ε 1 * ε 2 * ε 3) • (nijOp d i ∘ₗ (d i).symm.toLinearMap) =
      ε (i + 1) • hFlatInv ε d := by
    rw [h.hFlatInv_eq (i + 1), zmod3_add_sub_one, zmod3_add_add_one, eps_prod_eq ε i,
      smul_smul, nijOp_def]
    congr 1
    ring
  have hleft : (d i).symm.toLinearMap ∘ₗ dualNijOp d i = ε (i + 1) • hFlatInv ε d := by
    rw [h.hFlatInv_eq (i - 1), zmod3_sub_sub_one, zmod3_sub_add_one, dualNijOp_def, smul_smul]
    ext v
    have hcomp := LinearMap.congr_fun (h.comp_symm_eq i) v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply]
      at hcomp ⊢
    rw [hcomp, map_smul, ← mul_assoc (ε (i + 1)) (ε (i + 1)) (ε i), h.eps_mul_self (i + 1),
      one_mul]
  exact ⟨hleft.trans hright.symm, hright⟩

/-- Fundamental identity $d_i \circ N_i = \varepsilon_1 \varepsilon_2 \varepsilon_3 \, S_i \circ
d_i = \varepsilon_{i-1} \, h^\flat$. -/
theorem comp_nijOp_eq (h : IsHyperRDO ε d) (i : ZMod 3) :
    (d i).toLinearMap ∘ₗ nijOp d i =
        (ε 1 * ε 2 * ε 3) • (dualNijOp d i ∘ₗ (d i).toLinearMap) ∧
      (ε 1 * ε 2 * ε 3) • (dualNijOp d i ∘ₗ (d i).toLinearMap) =
        ε (i - 1) • hFlat ε d := by
  have hright : (ε 1 * ε 2 * ε 3) • (dualNijOp d i ∘ₗ (d i).toLinearMap) =
      ε (i - 1) • hFlat ε d := by
    rw [h.hFlat_eq (i - 1), zmod3_sub_sub_one, zmod3_sub_add_one, eps_prod_eq ε i,
      smul_smul, dualNijOp_def]
    congr 1
    ring
  have hleft : (d i).toLinearMap ∘ₗ nijOp d i = ε (i - 1) • hFlat ε d := by
    rw [h.hFlat_eq (i + 1), zmod3_add_sub_one, zmod3_add_add_one, nijOp_def, smul_smul]
    ext x
    have hsym := LinearMap.congr_fun (h.symm_comp_eq i) x
    simp only [nijOp_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.smul_apply] at hsym ⊢
    rw [hsym, map_smul, smul_smul,
      show ε (i - 1) * (ε i * ε (i - 1)) * ε i = (ε (i - 1) * ε (i - 1)) * (ε i * ε i) by ring,
      h.eps_mul_self (i - 1), h.eps_mul_self i, mul_one, one_smul]
  exact ⟨hleft.trans hright.symm, hright⟩

/-- Fundamental identity $h^\flat \circ N_i = \varepsilon_1 \varepsilon_2 \varepsilon_3 \, S_i
\circ h^\flat = \varepsilon_i \varepsilon_{i-1} \, d_i$. -/
theorem hFlat_comp_nijOp_eq (h : IsHyperRDO ε d) (i : ZMod 3) :
    hFlat ε d ∘ₗ nijOp d i =
        (ε 1 * ε 2 * ε 3) • (dualNijOp d i ∘ₗ hFlat ε d) ∧
      (ε 1 * ε 2 * ε 3) • (dualNijOp d i ∘ₗ hFlat ε d) =
        (ε i * ε (i - 1)) • (d i).toLinearMap := by
  have h1 := (h.comp_nijOp_eq i).1.trans (h.comp_nijOp_eq i).2
  have h2 := (h.comp_nijOp_eq i).2
  have hh1 : hFlat ε d = ε (i - 1) • ((d i).toLinearMap ∘ₗ nijOp d i) := by
    rw [h1, smul_smul, h.eps_mul_self (i - 1), one_smul]
  have hh2 : hFlat ε d = (ε (i + 1) * ε i) • (dualNijOp d i ∘ₗ (d i).toLinearMap) := by
    have htmp := congrArg (fun f : L →ₗ[R] V ↦ (ε (i - 1) * ε (i + 1) * ε i) • f) h2
    simp only [smul_smul] at htmp
    rw [eps_prod_eq ε i] at htmp
    have hs1 : (ε (i - 1) * ε (i + 1) * ε i) * (ε (i - 1) * ε i * ε (i + 1)) = 1 := by
      calc (ε (i - 1) * ε (i + 1) * ε i) * (ε (i - 1) * ε i * ε (i + 1))
          = (ε (i - 1) * ε (i - 1)) * (ε i * ε i) * (ε (i + 1) * ε (i + 1)) := by ring
        _ = 1 := by
            rw [h.eps_mul_self (i - 1), h.eps_mul_self i, h.eps_mul_self (i + 1), mul_one, mul_one]
    have hs2 : (ε (i - 1) * ε (i + 1) * ε i) * ε (i - 1) = ε (i + 1) * ε i := by
      calc (ε (i - 1) * ε (i + 1) * ε i) * ε (i - 1)
          = (ε (i - 1) * ε (i - 1)) * (ε (i + 1) * ε i) := by ring
        _ = ε (i + 1) * ε i := by rw [h.eps_mul_self (i - 1), one_mul]
    rw [hs1, hs2, one_smul] at htmp
    have htmp2 := congrArg ((ε (i + 1) * ε i) • ·) htmp.symm
    rw [smul_smul, show (ε (i + 1) * ε i) * (ε (i + 1) * ε i) =
        (ε (i + 1) * ε (i + 1)) * (ε i * ε i) by ring,
      h.eps_mul_self (i + 1), h.eps_mul_self i, mul_one, one_smul] at htmp2
    exact htmp2
  have hleft : hFlat ε d ∘ₗ nijOp d i = (ε i * ε (i - 1)) • (d i).toLinearMap := by
    rw [hh1, LinearMap.smul_comp, LinearMap.comp_assoc, h.nijOp_comp_self i, LinearMap.comp_smul,
      LinearMap.comp_id, smul_smul, mul_comm (ε (i - 1)) (ε i)]
  have hright : (ε 1 * ε 2 * ε 3) • (dualNijOp d i ∘ₗ hFlat ε d) =
      (ε i * ε (i - 1)) • (d i).toLinearMap := by
    rw [hh2, LinearMap.comp_smul, ← LinearMap.comp_assoc, h.dualNijOp_comp_self i,
      LinearMap.smul_comp, LinearMap.id_comp, smul_smul, smul_smul, eps_prod_eq ε i]
    congr 1
    calc (ε (i - 1) * ε i * ε (i + 1)) * (ε (i + 1) * ε i) * ε i
        = (ε i * ε i) * (ε (i + 1) * ε (i + 1)) * (ε i * ε (i - 1)) := by ring
      _ = ε i * ε (i - 1) := by rw [h.eps_mul_self i, h.eps_mul_self (i + 1), mul_one, one_mul]
  exact ⟨hleft.trans hright.symm, hright⟩

/-- Cyclic relation $T_i \circ S_{i+1} = N_{i+1} \circ T_i = \varepsilon_{i+1} \, T_{i-1}$. -/
theorem inv_comp_dualNijOp_add_one (h : IsHyperRDO ε d) (i : ZMod 3) :
    (d i).symm.toLinearMap ∘ₗ dualNijOp d (i + 1) = nijOp d (i + 1) ∘ₗ (d i).symm.toLinearMap ∧
      nijOp d (i + 1) ∘ₗ (d i).symm.toLinearMap = ε (i + 1) • (d (i - 1)).symm.toLinearMap := by
  have h1 : (d i).symm.toLinearMap ∘ₗ dualNijOp d (i + 1) =
      nijOp d (i + 1) ∘ₗ (d i).symm.toLinearMap := by
    rw [dualNijOp_def, nijOp_def, zmod3_add_sub_one, zmod3_add_add_one, LinearMap.comp_assoc]
  have h2 : (d i).symm.toLinearMap ∘ₗ dualNijOp d (i + 1) =
      ε (i + 1) • (d (i - 1)).symm.toLinearMap := by
    rw [dualNijOp_def, zmod3_add_sub_one, zmod3_add_add_one]
    have hc := h.comp_symm_eq (i + 1)
    rw [zmod3_add_add_one, zmod3_add_sub_one] at hc
    rw [hc, LinearMap.comp_smul, ← LinearMap.comp_assoc]
    ext v
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
  exact ⟨h1, h1.symm.trans h2⟩

/-- Piecewise characterization of $T_i \circ S_j = N_j \circ T_i$ for $i \neq j$. -/
theorem inv_comp_dualNijOp_of_ne (h : IsHyperRDO ε d) {i j : ZMod 3} (hij : i ≠ j) :
    (d i).symm.toLinearMap ∘ₗ dualNijOp d j = nijOp d j ∘ₗ (d i).symm.toLinearMap ∧
      (d i).symm.toLinearMap ∘ₗ dualNijOp d j =
        if j = i + 1 then ε (i + 1) • (d (i - 1)).symm.toLinearMap
        else (d (i + 1)).symm.toLinearMap := by
  rcases zmod3_ne_cases hij with rfl | rfl
  · refine ⟨(h.inv_comp_dualNijOp_add_one i).1, ?_⟩
    simp only [↓reduceIte]
    exact (h.inv_comp_dualNijOp_add_one i).1.trans (h.inv_comp_dualNijOp_add_one i).2
  · have hne : i - 1 ≠ i + 1 := zmod3_sub_one_ne_add_one i
    refine ⟨(inv_comp_dualNijOp_sub_one d i).1, ?_⟩
    simp only [hne, ↓reduceIte]
    exact (inv_comp_dualNijOp_sub_one d i).1.trans (inv_comp_dualNijOp_sub_one d i).2

/-- Cyclic relation $d_i \circ N_{i-1} = S_{i-1} \circ d_i = \varepsilon_{i-1} \, d_{i+1}$. -/
theorem comp_nijOp_sub_one (h : IsHyperRDO ε d) (i : ZMod 3) :
    (d i).toLinearMap ∘ₗ nijOp d (i - 1) = dualNijOp d (i - 1) ∘ₗ (d i).toLinearMap ∧
      dualNijOp d (i - 1) ∘ₗ (d i).toLinearMap = ε (i - 1) • (d (i + 1)).toLinearMap := by
  have h1 : (d i).toLinearMap ∘ₗ nijOp d (i - 1) = dualNijOp d (i - 1) ∘ₗ (d i).toLinearMap := by
    rw [nijOp_def, dualNijOp_def, zmod3_sub_add_one, zmod3_sub_sub_one, LinearMap.comp_assoc]
  have h2 : dualNijOp d (i - 1) ∘ₗ (d i).toLinearMap = ε (i - 1) • (d (i + 1)).toLinearMap := by
    rw [dualNijOp_def, zmod3_sub_add_one, zmod3_sub_sub_one]
    have hc := h.comp_symm_eq (i - 1)
    rw [zmod3_sub_add_one, zmod3_sub_sub_one] at hc
    rw [hc, LinearMap.smul_comp, LinearMap.comp_assoc]
    ext x
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
  exact ⟨h1, h2⟩

/-- Piecewise characterization of $d_i \circ N_j = S_j \circ d_i$ for $i \neq j$. -/
theorem comp_nijOp_of_ne (h : IsHyperRDO ε d) {i j : ZMod 3} (hij : i ≠ j) :
    (d i).toLinearMap ∘ₗ nijOp d j = dualNijOp d j ∘ₗ (d i).toLinearMap ∧
      (d i).toLinearMap ∘ₗ nijOp d j =
        if j = i + 1 then (d (i - 1)).toLinearMap
        else ε (i - 1) • (d (i + 1)).toLinearMap := by
  rcases zmod3_ne_cases hij with rfl | rfl
  · refine ⟨(comp_nijOp_add_one d i).1, ?_⟩
    simp only [↓reduceIte]
    exact (comp_nijOp_add_one d i).1.trans (comp_nijOp_add_one d i).2
  · have hne : i - 1 ≠ i + 1 := zmod3_sub_one_ne_add_one i
    refine ⟨(h.comp_nijOp_sub_one i).1, ?_⟩
    simp only [hne, ↓reduceIte]
    exact (h.comp_nijOp_sub_one i).1.trans (h.comp_nijOp_sub_one i).2

/-- Cyclic relation $N_i \circ N_{i+1} = \varepsilon_1 \varepsilon_2 \varepsilon_3 \,
N_{i+1} \circ N_i = \varepsilon_i \varepsilon_{i+1} \, N_{i-1}$. -/
theorem nijOp_comp_nijOp_add_one (h : IsHyperRDO ε d) (i : ZMod 3) :
    nijOp d i ∘ₗ nijOp d (i + 1) =
        (ε 1 * ε 2 * ε 3) • (nijOp d (i + 1) ∘ₗ nijOp d i) ∧
      (ε 1 * ε 2 * ε 3) • (nijOp d (i + 1) ∘ₗ nijOp d i) =
        (ε i * ε (i + 1)) • nijOp d (i - 1) := by
  have hL : nijOp d i ∘ₗ nijOp d (i + 1) = (ε i * ε (i + 1)) • nijOp d (i - 1) := by
    calc nijOp d i ∘ₗ nijOp d (i + 1)
        = ((d (i - 1)).symm.toLinearMap ∘ₗ (d (i + 1)).toLinearMap) ∘ₗ
            ((d i).symm.toLinearMap ∘ₗ (d (i - 1)).toLinearMap) := by
          rw [nijOp_def, nijOp_def, zmod3_add_sub_one, zmod3_add_add_one]
      _ = (ε i • ((d (i + 1)).symm.toLinearMap ∘ₗ (d (i - 1)).toLinearMap)) ∘ₗ
            ((d i).symm.toLinearMap ∘ₗ (d (i - 1)).toLinearMap) := by
          have hs := h.symm_comp_eq i
          have hs' := congrArg (ε i • ·) hs.symm
          rw [smul_smul, h.eps_mul_self i, one_smul] at hs'
          rw [← nijOp_def d i, hs']
      _ = ε i • ((d (i + 1)).symm.toLinearMap ∘ₗ
            ((d (i - 1)).toLinearMap ∘ₗ (d i).symm.toLinearMap) ∘ₗ (d (i - 1)).toLinearMap) := by
          simp only [LinearMap.smul_comp, LinearMap.comp_assoc]
      _ = (ε i * ε (i + 1)) • nijOp d (i - 1) := by
          have hc := h.comp_symm_eq (i + 1)
          rw [zmod3_add_add_one, zmod3_add_sub_one] at hc
          rw [hc, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
          congr 1
          rw [nijOp_def, zmod3_sub_sub_one, zmod3_sub_add_one]
          ext x
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.symm_apply_apply]
  have hR : (ε 1 * ε 2 * ε 3) • (nijOp d (i + 1) ∘ₗ nijOp d i) =
      (ε i * ε (i + 1)) • nijOp d (i - 1) := by
    have hcomp : nijOp d (i + 1) ∘ₗ nijOp d i = ε (i - 1) • nijOp d (i - 1) := by
      calc nijOp d (i + 1) ∘ₗ nijOp d i
          = ((d i).symm.toLinearMap ∘ₗ (d (i - 1)).toLinearMap) ∘ₗ
              ((d (i - 1)).symm.toLinearMap ∘ₗ (d (i + 1)).toLinearMap) := by
            rw [nijOp_def, zmod3_add_sub_one, zmod3_add_add_one, nijOp_def]
        _ = (d i).symm.toLinearMap ∘ₗ (d (i + 1)).toLinearMap := by
            ext x
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
              LinearEquiv.apply_symm_apply]
        _ = ε (i - 1) • nijOp d (i - 1) := by
            have hs := h.symm_comp_eq (i - 1)
            rwa [zmod3_sub_add_one, zmod3_sub_sub_one] at hs
    rw [hcomp, smul_smul, eps_prod_eq ε i]
    congr 1
    calc (ε (i - 1) * ε i * ε (i + 1)) * ε (i - 1)
        = (ε (i - 1) * ε (i - 1)) * (ε i * ε (i + 1)) := by ring
      _ = ε i * ε (i + 1) := by rw [h.eps_mul_self (i - 1), one_mul]
  exact ⟨hL.trans hR.symm, hR⟩

/-- Cyclic relation $N_i \circ N_{i-1} = \varepsilon_1 \varepsilon_2 \varepsilon_3 \,
N_{i-1} \circ N_i = \varepsilon_{i+1} \, N_{i+1}$. -/
theorem nijOp_comp_nijOp_sub_one (h : IsHyperRDO ε d) (i : ZMod 3) :
    nijOp d i ∘ₗ nijOp d (i - 1) =
        (ε 1 * ε 2 * ε 3) • (nijOp d (i - 1) ∘ₗ nijOp d i) ∧
      (ε 1 * ε 2 * ε 3) • (nijOp d (i - 1) ∘ₗ nijOp d i) = ε (i + 1) • nijOp d (i + 1) := by
  have hprev := h.nijOp_comp_nijOp_add_one (i - 1)
  rw [zmod3_sub_add_one, zmod3_sub_sub_one] at hprev
  have hp : (ε 1 * ε 2 * ε 3) * (ε 1 * ε 2 * ε 3) = 1 := by
    calc (ε 1 * ε 2 * ε 3) * (ε 1 * ε 2 * ε 3)
        = (ε 1 * ε 1) * (ε 2 * ε 2) * (ε 3 * ε 3) := by ring
      _ = 1 := by rw [h.eps_mul_self 1, h.eps_mul_self 2, h.eps_mul_self 3, mul_one, mul_one]
  have htmp := congrArg ((ε 1 * ε 2 * ε 3) • ·) hprev.1
  rw [smul_smul, hp, one_smul] at htmp
  have h2 : (ε 1 * ε 2 * ε 3) • (nijOp d (i - 1) ∘ₗ nijOp d i) =
      ε (i + 1) • nijOp d (i + 1) := by
    rw [hprev.1, hprev.2, smul_smul, eps_prod_eq ε i]
    congr 1
    calc (ε (i - 1) * ε i * ε (i + 1)) * (ε (i - 1) * ε i)
        = (ε (i - 1) * ε (i - 1)) * (ε i * ε i) * ε (i + 1) := by ring
      _ = ε (i + 1) := by rw [h.eps_mul_self (i - 1), h.eps_mul_self i, one_mul, one_mul]
  exact ⟨htmp.symm, h2⟩

/-- Piecewise characterization of $N_i \circ N_j = \varepsilon_1 \varepsilon_2 \varepsilon_3 \,
N_j \circ N_i$ for $i \neq j$. -/
theorem nijOp_comp_nijOp_of_ne (h : IsHyperRDO ε d) {i j : ZMod 3} (hij : i ≠ j) :
    nijOp d i ∘ₗ nijOp d j = (ε 1 * ε 2 * ε 3) • (nijOp d j ∘ₗ nijOp d i) ∧
      nijOp d i ∘ₗ nijOp d j =
        if j = i + 1 then (ε i * ε (i + 1)) • nijOp d (i - 1)
        else ε (i + 1) • nijOp d (i + 1) := by
  rcases zmod3_ne_cases hij with rfl | rfl
  · refine ⟨(h.nijOp_comp_nijOp_add_one i).1, ?_⟩
    simp only [↓reduceIte]
    exact (h.nijOp_comp_nijOp_add_one i).1.trans (h.nijOp_comp_nijOp_add_one i).2
  · have hne : i - 1 ≠ i + 1 := zmod3_sub_one_ne_add_one i
    refine ⟨(h.nijOp_comp_nijOp_sub_one i).1, ?_⟩
    simp only [hne, ↓reduceIte]
    exact (h.nijOp_comp_nijOp_sub_one i).1.trans (h.nijOp_comp_nijOp_sub_one i).2

/-- Cyclic relation $S_i \circ S_{i+1} = \varepsilon_1 \varepsilon_2 \varepsilon_3 \,
S_{i+1} \circ S_i = \varepsilon_{i-1} \, S_{i-1}$. -/
theorem dualNijOp_comp_dualNijOp_add_one (h : IsHyperRDO ε d) (i : ZMod 3) :
    dualNijOp d i ∘ₗ dualNijOp d (i + 1) =
        (ε 1 * ε 2 * ε 3) • (dualNijOp d (i + 1) ∘ₗ dualNijOp d i) ∧
      (ε 1 * ε 2 * ε 3) • (dualNijOp d (i + 1) ∘ₗ dualNijOp d i) =
        ε (i - 1) • dualNijOp d (i - 1) := by
  have hL : dualNijOp d i ∘ₗ dualNijOp d (i + 1) = ε (i - 1) • dualNijOp d (i - 1) := by
    calc dualNijOp d i ∘ₗ dualNijOp d (i + 1)
        = ((d (i + 1)).toLinearMap ∘ₗ (d (i - 1)).symm.toLinearMap) ∘ₗ
            ((d (i - 1)).toLinearMap ∘ₗ (d i).symm.toLinearMap) := by
          rw [dualNijOp_def, dualNijOp_def, zmod3_add_sub_one, zmod3_add_add_one]
      _ = (d (i + 1)).toLinearMap ∘ₗ (d i).symm.toLinearMap := by
          ext v
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            LinearEquiv.symm_apply_apply]
      _ = ε (i - 1) • dualNijOp d (i - 1) := by
          have hc := congrArg (ε (i - 1) • ·) (h.comp_symm_eq (i - 1)).symm
          rw [zmod3_sub_add_one, zmod3_sub_sub_one, smul_smul, h.eps_mul_self (i - 1),
            one_smul] at hc
          rwa [dualNijOp_def, zmod3_sub_add_one, zmod3_sub_sub_one]
  have hR : (ε 1 * ε 2 * ε 3) • (dualNijOp d (i + 1) ∘ₗ dualNijOp d i) =
      ε (i - 1) • dualNijOp d (i - 1) := by
    have hcomp := congrArg (· ∘ₗ (d (i - 1)).symm.toLinearMap) (h.comp_nijOp_eq (i - 1)).2
    rw [zmod3_sub_sub_one, LinearMap.smul_comp, LinearMap.comp_assoc,
      h.hFlat_eq i, LinearMap.smul_comp] at hcomp
    have hcomp' : (ε 1 * ε 2 * ε 3) • dualNijOp d (i - 1) =
        (ε (i + 1) * (ε (i - 1) * ε (i + 1))) • (dualNijOp d (i + 1) ∘ₗ dualNijOp d i) := by
      have hl : dualNijOp d (i - 1) ∘ₗ ((d (i - 1)).toLinearMap ∘ₗ (d (i - 1)).symm.toLinearMap) =
          dualNijOp d (i - 1) := by
        ext v
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          LinearEquiv.apply_symm_apply]
      have hr : ((d (i - 1)).toLinearMap ∘ₗ (d i).symm.toLinearMap ∘ₗ (d (i + 1)).toLinearMap) ∘ₗ
            (d (i - 1)).symm.toLinearMap = dualNijOp d (i + 1) ∘ₗ dualNijOp d i := by
        rw [dualNijOp_def, zmod3_add_add_one, zmod3_add_sub_one, dualNijOp_def]
        simp only [LinearMap.comp_assoc]
      rw [hl, LinearMap.smul_comp, smul_smul, hr] at hcomp
      exact hcomp
    have hcoef : ε (i + 1) * (ε (i - 1) * ε (i + 1)) = ε (i - 1) := by
      calc ε (i + 1) * (ε (i - 1) * ε (i + 1)) = (ε (i + 1) * ε (i + 1)) * ε (i - 1) := by ring
        _ = ε (i - 1) := by rw [h.eps_mul_self (i + 1), one_mul]
    rw [hcoef] at hcomp'
    have hfin := congrArg (fun f : Module.End R V ↦ (ε 1 * ε 2 * ε 3) • ε (i - 1) • f) hcomp'.symm
    simp only [smul_smul] at hfin
    rw [show ε 1 * ε 2 * ε 3 * (ε (i - 1) * ε (i - 1)) = ε 1 * ε 2 * ε 3 by
        rw [h.eps_mul_self (i - 1), mul_one],
      show ε 1 * ε 2 * ε 3 * (ε (i - 1) * (ε 1 * ε 2 * ε 3)) = ε (i - 1) by
        rw [eps_prod_eq ε i]
        calc (ε (i - 1) * ε i * ε (i + 1)) * (ε (i - 1) * (ε (i - 1) * ε i * ε (i + 1)))
            = (ε (i - 1) * ε (i - 1)) * (ε i * ε i) * (ε (i + 1) * ε (i + 1)) * ε (i - 1) := by
              ring
          _ = ε (i - 1) := by
              rw [h.eps_mul_self (i - 1), h.eps_mul_self i, h.eps_mul_self (i + 1),
                mul_one, mul_one, one_mul]] at hfin
    exact hfin
  exact ⟨hL.trans hR.symm, hR⟩

/-- Cyclic relation $S_i \circ S_{i-1} = \varepsilon_1 \varepsilon_2 \varepsilon_3 \,
S_{i-1} \circ S_i = \varepsilon_i \varepsilon_{i-1} \, S_{i+1}$. -/
theorem dualNijOp_comp_dualNijOp_sub_one (h : IsHyperRDO ε d) (i : ZMod 3) :
    dualNijOp d i ∘ₗ dualNijOp d (i - 1) =
        (ε 1 * ε 2 * ε 3) • (dualNijOp d (i - 1) ∘ₗ dualNijOp d i) ∧
      (ε 1 * ε 2 * ε 3) • (dualNijOp d (i - 1) ∘ₗ dualNijOp d i) =
        (ε i * ε (i - 1)) • dualNijOp d (i + 1) := by
  have hprev := h.dualNijOp_comp_dualNijOp_add_one (i - 1)
  rw [zmod3_sub_add_one, zmod3_sub_sub_one] at hprev
  have hp : (ε 1 * ε 2 * ε 3) * (ε 1 * ε 2 * ε 3) = 1 := by
    calc (ε 1 * ε 2 * ε 3) * (ε 1 * ε 2 * ε 3)
        = (ε 1 * ε 1) * (ε 2 * ε 2) * (ε 3 * ε 3) := by ring
      _ = 1 := by rw [h.eps_mul_self 1, h.eps_mul_self 2, h.eps_mul_self 3, mul_one, mul_one]
  have h2 : (ε 1 * ε 2 * ε 3) • (dualNijOp d (i - 1) ∘ₗ dualNijOp d i) =
      (ε i * ε (i - 1)) • dualNijOp d (i + 1) := by
    rw [hprev.1.trans hprev.2, smul_smul, eps_prod_eq ε i]
    congr 1
    calc (ε (i - 1) * ε i * ε (i + 1)) * ε (i + 1)
        = (ε i * ε (i - 1)) * (ε (i + 1) * ε (i + 1)) := by ring
      _ = ε i * ε (i - 1) := by rw [h.eps_mul_self (i + 1), mul_one]
  have h1 : dualNijOp d i ∘ₗ dualNijOp d (i - 1) =
      (ε 1 * ε 2 * ε 3) • (dualNijOp d (i - 1) ∘ₗ dualNijOp d i) := by
    have htmp := congrArg ((ε 1 * ε 2 * ε 3) • ·) hprev.1
    rw [smul_smul, hp, one_smul] at htmp
    exact htmp.symm
  exact ⟨h1, h2⟩

/-- Piecewise characterization of $S_i \circ S_j = \varepsilon_1 \varepsilon_2 \varepsilon_3 \,
S_j \circ S_i$ for $i \neq j$. -/
theorem dualNijOp_comp_dualNijOp_of_ne (h : IsHyperRDO ε d) {i j : ZMod 3} (hij : i ≠ j) :
    dualNijOp d i ∘ₗ dualNijOp d j = (ε 1 * ε 2 * ε 3) • (dualNijOp d j ∘ₗ dualNijOp d i) ∧
      dualNijOp d i ∘ₗ dualNijOp d j =
        if j = i + 1 then ε (i - 1) • dualNijOp d (i - 1)
        else (ε i * ε (i - 1)) • dualNijOp d (i + 1) := by
  rcases zmod3_ne_cases hij with rfl | rfl
  · refine ⟨(h.dualNijOp_comp_dualNijOp_add_one i).1, ?_⟩
    simp only [↓reduceIte]
    exact (h.dualNijOp_comp_dualNijOp_add_one i).1.trans
      (h.dualNijOp_comp_dualNijOp_add_one i).2
  · have hne : i - 1 ≠ i + 1 := zmod3_sub_one_ne_add_one i
    refine ⟨(h.dualNijOp_comp_dualNijOp_sub_one i).1, ?_⟩
    simp only [hne, ↓reduceIte]
    exact (h.dualNijOp_comp_dualNijOp_sub_one i).1.trans
      (h.dualNijOp_comp_dualNijOp_sub_one i).2

/-- Piecewise formula for $T_k \circ d_i$. -/
theorem inv_comp_eq (h : IsHyperRDO ε d) (k i : ZMod 3) :
    (d k).symm.toLinearMap ∘ₗ (d i).toLinearMap =
      if k = i then LinearMap.id
      else if k = i + 1 then nijOp d (i - 1)
      else ε (i + 1) • nijOp d (i + 1) := by
  rcases zmod3_cases k i with rfl | rfl | rfl
  · simp only [↓reduceIte]
    ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.id_apply]
  · have hne : i + 1 ≠ i := zmod3_add_one_ne_self i
    simp only [hne, ↓reduceIte, nijOp_def, zmod3_sub_sub_one, zmod3_sub_add_one]
  · have hne1 : i - 1 ≠ i := zmod3_sub_one_ne_self i
    have hne2 : i - 1 ≠ i + 1 := zmod3_sub_one_ne_add_one i
    simp only [hne1, hne2, ↓reduceIte]
    have hs := h.symm_comp_eq (i + 1)
    rwa [zmod3_add_add_one, zmod3_add_sub_one] at hs

/-- Piecewise formula for $d_i \circ T_k$. -/
theorem comp_inv_eq (h : IsHyperRDO ε d) (i k : ZMod 3) :
    (d i).toLinearMap ∘ₗ (d k).symm.toLinearMap =
      if k = i then LinearMap.id
      else if k = i + 1 then dualNijOp d (i - 1)
      else ε (i + 1) • dualNijOp d (i + 1) := by
  rcases zmod3_cases k i with rfl | rfl | rfl
  · simp only [↓reduceIte]
    ext v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      LinearMap.id_apply]
  · have hne : i + 1 ≠ i := zmod3_add_one_ne_self i
    simp only [hne, ↓reduceIte, dualNijOp_def, zmod3_sub_add_one, zmod3_sub_sub_one]
  · have hne1 : i - 1 ≠ i := zmod3_sub_one_ne_self i
    have hne2 : i - 1 ≠ i + 1 := zmod3_sub_one_ne_add_one i
    simp only [hne1, hne2, ↓reduceIte]
    have hc := congrArg (ε (i + 1) • ·) (h.comp_symm_eq (i + 1)).symm
    rw [zmod3_add_add_one, zmod3_add_sub_one, smul_smul, h.eps_mul_self (i + 1), one_smul] at hc
    rwa [dualNijOp_def, zmod3_add_add_one, zmod3_add_sub_one]

end AlgebraicProps

section LieAlgebraProps

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
variable {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V}

/-- For every $i \in \mathbb{Z}_3$, $N_i = d_{i-1}^{-1} \circ d_{i+1}$ is a Nijenhuis operator
on $L$. -/
theorem isNijenhuisOp_nijOp (h : IsHyperRDO ε d) (i : ZMod 3) :
    IsNijenhuisOp (nijOp d i) := by
  rw [isNijenhuisOp_iff]
  intro x y
  have hT := LieModule.isKupershmidtOOperator_iff.mp (h.isKupershmidtOOperator (i - 1))
  have hd1 (a b : L) : d (i + 1) ⁅a, b⁆ = ⁅a, d (i + 1) b⁆ - ⁅b, d (i + 1) a⁆ := by
    simpa only [LinearEquiv.coe_toLinearMap] using
      isRelativeDiffOp_iff.mp (h.isRelativeDiffOp (i + 1)) a b
  have hd0 (a b : L) : d (i - 1) ⁅a, b⁆ = ⁅a, d (i - 1) b⁆ - ⁅b, d (i - 1) a⁆ := by
    simpa only [LinearEquiv.coe_toLinearMap] using
      isRelativeDiffOp_iff.mp (h.isRelativeDiffOp (i - 1)) a b
  have hcomp : ∀ z : L,
      d (i + 1) ((d (i - 1)).symm (d (i + 1) z)) = ε i • d (i - 1) z := by
    intro z
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.smul_apply] using
      LinearMap.congr_fun (h.comp_symm_comp_eq i) z
  have hLHS : ⁅nijOp d i x, nijOp d i y⁆ =
      (d (i - 1)).symm
        (⁅(d (i - 1)).symm (d (i + 1) x), d (i + 1) y⁆ -
          ⁅(d (i - 1)).symm (d (i + 1) y), d (i + 1) x⁆) :=
    hT (d (i + 1) x) (d (i + 1) y)
  have h1 : nijOp d i ⁅nijOp d i x, y⁆ =
      (d (i - 1)).symm
        (⁅(d (i - 1)).symm (d (i + 1) x), d (i + 1) y⁆ -
          ε i • ⁅y, d (i - 1) x⁆) := by
    rw [nijOp_apply, hd1 (nijOp d i x) y, nijOp_apply, hcomp x, lie_smul]
  have h2 : nijOp d i ⁅x, nijOp d i y⁆ =
      (d (i - 1)).symm
        (ε i • ⁅x, d (i - 1) y⁆ -
          ⁅(d (i - 1)).symm (d (i + 1) y), d (i + 1) x⁆) := by
    rw [nijOp_apply, hd1 x (nijOp d i y), nijOp_apply, hcomp y, lie_smul]
  have h3 : nijOp d i (nijOp d i ⁅x, y⁆) = ε i • ⁅x, y⁆ :=
    h.nijOp_apply_apply i ⁅x, y⁆
  have h4 : (d (i - 1)).symm (ε i • (⁅x, d (i - 1) y⁆ - ⁅y, d (i - 1) x⁆)) = ε i • ⁅x, y⁆ := by
    rw [← hd0 x y, map_smul, LinearEquiv.symm_apply_apply]
  rw [map_sub, map_add, hLHS, h1, h2, h3, ← h4]
  simp only [← map_add, ← map_sub, smul_sub]
  congr 1
  abel

/-- If $\varepsilon_i = -1$, then $N_i$ is a complex structure on $L$ (in the Nijenhuis sense). -/
theorem isComplexOp_nijOp (h : IsHyperRDO ε d) {i : ZMod 3} (hi : ε i = -1) :
    IsComplexOp (nijOp d i) :=
  isComplexOp_iff.mpr ⟨by rw [h.nijOp_comp_self i, hi, neg_one_smul], h.isNijenhuisOp_nijOp i⟩

/-- If $\varepsilon_i = 1$, then $N_i$ is a para-complex structure on $L$ (in the Nijenhuis
sense). -/
theorem isParaComplexOp_nijOp (h : IsHyperRDO ε d) {i : ZMod 3} (hi : ε i = 1) :
    IsParaComplexOp (nijOp d i) :=
  isParaComplexOp_iff.mpr ⟨by rw [h.nijOp_comp_self i, hi, one_smul], h.isNijenhuisOp_nijOp i⟩

end LieAlgebraProps

end IsHyperRDO

end Papers.arxiv_2604_18927
