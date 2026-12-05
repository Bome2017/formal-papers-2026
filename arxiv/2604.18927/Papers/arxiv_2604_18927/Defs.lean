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

public import Mathlib.Data.ZMod.Basic
public import PaperLib.Algebra.Lie.KupershmidtOperator.SemidirectProduct
public import PaperLib.Geometry.Lie.CoregularDual.Basic

/-!
# Hyper Relative Differential Operators on Lie Algebras: Core Definitions

Core definitions and `@[simp, grind =]` APIs for Section 2 and Section 5 of Sofiane Bouarroudj,
Jiefeng Liu, and Liwen Zhang, *Hyper relative differential operators on Lie algebras*,
`arXiv:2604.18927v1`, built on the general Lie / pre-Lie foundations in
`PaperLib.Geometry.Lie.CoregularDual.Basic`:

1. **Relative differential operators**: `IsRelativeDiffOp`, `innerRelativeDiffOp` (reusing
   `LieModule.IsRelativeDiffOp` and `LieModule.innerRelativeDiffOp`).
2. **Symplectic structures**: `IsSymplecticStructure`, `sympFlat` (reusing
   `LieAlgebra.IsSymplecticStructure` and `LieAlgebra.sympFlat`).
3. **Regular and coregular representations and Hessian structures**: `CoregularDual`,
   `RegularModule`, `IsHessianStructure`, `hessFlat`, `hessToDual` (reusing
   `LeftPreLieAlgebra.CoregularDual`, `LeftPreLieAlgebra.RegularModule`,
   `LeftPreLieAlgebra.IsHessianStructure`, `LeftPreLieAlgebra.hessFlat`, and
   `LeftPreLieAlgebra.hessToDual`).
4. **Nijenhuis operators and $\varepsilon$-hyper relative differential operators**: `IsNijenhuisOp`,
   `deformedBracket`, `IsComplexOp`, `IsParaComplexOp` (reusing `LieAlgebra.*`), together with
   the paper-specific $\varepsilon$-hyper relative differential operator family `nijOp`,
   `dualNijOp`, `hFlat`, `hFlatInv`, `IsHyperRDO`.

## Main declarations

- `Papers.arxiv_2604_18927.IsRelativeDiffOp`, `innerRelativeDiffOp`
- `Papers.arxiv_2604_18927.IsSymplecticStructure`, `sympFlat`
- `Papers.arxiv_2604_18927.CoregularDual`, `RegularModule`, `IsHessianStructure`, `hessFlat`,
  `hessToDual`
- `Papers.arxiv_2604_18927.IsNijenhuisOp`, `deformedBracket`, `IsComplexOp`, `IsParaComplexOp`
- `Papers.arxiv_2604_18927.nijOp`, `dualNijOp`, `hFlat`, `hFlatInv`, `IsHyperRDO`

## Source correspondence

Definitions from Section 2 (`sec:prel`) and Section 5.2 of
`Hyper-differential-operators0120-2.tex` (`arXiv:2604.18927v1`).

## Formalization Notes

None for the core definitions.
-/

@[expose] public section

namespace Papers.arxiv_2604_18927

/-! ### 1. Relative Differential Operators -/

section RelativeDiffOp

variable {R L V : Type*} [CommRing R] [LieRing L] [Module R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- A linear map $d : L \to V$ into an $L$-module $V$ is a *relative differential operator* if
$d[x, y] = x \cdot d(y) - y \cdot d(x)$ for all $x, y \in L$. -/
abbrev IsRelativeDiffOp (d : L →ₗ[R] V) : Prop :=
  LieModule.IsRelativeDiffOp d

/-- Definitional unfolding of `IsRelativeDiffOp`. -/
theorem isRelativeDiffOp_def (d : L →ₗ[R] V) :
    IsRelativeDiffOp d = ∀ x y : L, d ⁅x, y⁆ = ⁅x, d y⁆ - ⁅y, d x⁆ :=
  LieModule.isRelativeDiffOp_def d

/-- Pointwise characterization of `IsRelativeDiffOp`. -/
theorem isRelativeDiffOp_iff {d : L →ₗ[R] V} :
    IsRelativeDiffOp d ↔ ∀ x y : L, d ⁅x, y⁆ = ⁅x, d y⁆ - ⁅y, d x⁆ :=
  LieModule.isRelativeDiffOp_iff

end RelativeDiffOp

section InnerRelativeDiffOp

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- The inner relative differential operator $x \mapsto x \cdot u$ determined by $u \in V$. -/
abbrev innerRelativeDiffOp (u : V) : L →ₗ[R] V :=
  LieModule.innerRelativeDiffOp (R := R) (L := L) u

/-- Definitional unfolding of `innerRelativeDiffOp`. -/
theorem innerRelativeDiffOp_def (u : V) :
    innerRelativeDiffOp (R := R) (L := L) u = (LieDerivation.inner R L V u).toLinearMap :=
  LieModule.innerRelativeDiffOp_def u

/-- Pointwise evaluation of `innerRelativeDiffOp`. -/
theorem innerRelativeDiffOp_apply (u : V) (x : L) :
    innerRelativeDiffOp (R := R) (L := L) u x = ⁅x, u⁆ :=
  LieModule.innerRelativeDiffOp_apply u x

end InnerRelativeDiffOp

/-! ### 2. Symplectic Structures on Lie Algebras -/

section Symplectic

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A *symplectic structure* on a Lie algebra $L$ is a nondegenerate alternating bilinear
$2$-cocycle $\omega : L \times L \to R$. -/
abbrev IsSymplecticStructure (ω : LinearMap.BilinForm R L) : Prop :=
  LieAlgebra.IsSymplecticStructure ω

/-- Definitional unfolding of `IsSymplecticStructure`. -/
theorem isSymplecticStructure_def (ω : LinearMap.BilinForm R L) :
    IsSymplecticStructure ω = (ω.IsAlt ∧ ω.Nondegenerate ∧ ω.IsLieTwoCocycle) :=
  LieAlgebra.isSymplecticStructure_def ω

/-- Pointwise characterization of `IsSymplecticStructure`. -/
theorem isSymplecticStructure_iff {ω : LinearMap.BilinForm R L} :
    IsSymplecticStructure ω ↔ ω.IsAlt ∧ ω.Nondegenerate ∧ ω.IsLieTwoCocycle :=
  LieAlgebra.isSymplecticStructure_iff

/-- The musical flat map $\omega^\natural : L \to L^*$ defined by
$\langle \omega^\natural(x), y \rangle = \omega(x, y)$. -/
abbrev sympFlat (ω : LinearMap.BilinForm R L) : L →ₗ[R] Module.Dual R L :=
  LieAlgebra.sympFlat ω

/-- Definitional unfolding of `sympFlat`. -/
theorem sympFlat_def (ω : LinearMap.BilinForm R L) : sympFlat ω = ω :=
  LieAlgebra.sympFlat_def ω

/-- Pointwise evaluation of `sympFlat`. -/
theorem sympFlat_apply_apply (ω : LinearMap.BilinForm R L) (x y : L) :
    sympFlat ω x y = ω x y :=
  LieAlgebra.sympFlat_apply_apply ω x y

end Symplectic

/-! ### 3. Coregular and Regular Pre-Lie Modules and Hessian Structures -/

/-- The dual space of a left pre-Lie algebra $A$ equipped with the coregular representation
$\langle L^*_x \xi, y \rangle = -\langle \xi, x \cdot y \rangle$ of the sub-adjacent Lie algebra.
-/
abbrev CoregularDual (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :=
  LeftPreLieAlgebra.CoregularDual R A

namespace CoregularDual

section Basic

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Underlying linear functional of zero in `CoregularDual`. -/
theorem toDual_zero : (0 : CoregularDual R A).toDual = 0 :=
  LeftPreLieAlgebra.CoregularDual.toDual_zero

/-- Underlying linear functional of a sum in `CoregularDual`. -/
theorem toDual_add (ξ η : CoregularDual R A) :
    (ξ + η).toDual = ξ.toDual + η.toDual :=
  LeftPreLieAlgebra.CoregularDual.toDual_add ξ η

/-- Underlying linear functional of a negation in `CoregularDual`. -/
theorem toDual_neg (ξ : CoregularDual R A) :
    (-ξ).toDual = -ξ.toDual :=
  LeftPreLieAlgebra.CoregularDual.toDual_neg ξ

/-- Underlying linear functional of a difference in `CoregularDual`. -/
theorem toDual_sub (ξ η : CoregularDual R A) :
    (ξ - η).toDual = ξ.toDual - η.toDual :=
  LeftPreLieAlgebra.CoregularDual.toDual_sub ξ η

/-- Underlying linear functional of a scalar multiple in `CoregularDual`. -/
theorem toDual_smul (r : R) (ξ : CoregularDual R A) :
    (r • ξ).toDual = r • ξ.toDual :=
  LeftPreLieAlgebra.CoregularDual.toDual_smul r ξ

variable (R A) in
/-- Canonical $R$-linear equivalence `CoregularDual R A ≃ₗ[R] Module.Dual R A`. -/
abbrev equivDual : CoregularDual R A ≃ₗ[R] Module.Dual R A :=
  LeftPreLieAlgebra.CoregularDual.equivDual R A

/-- Pointwise evaluation of `CoregularDual.equivDual`. -/
theorem equivDual_apply (ξ : CoregularDual R A) : equivDual R A ξ = ξ.toDual :=
  LeftPreLieAlgebra.CoregularDual.equivDual_apply ξ

/-- Pointwise evaluation of `(CoregularDual.equivDual R A).symm`. -/
theorem equivDual_symm_apply (f : Module.Dual R A) :
    (equivDual R A).symm f = ⟨f⟩ :=
  LeftPreLieAlgebra.CoregularDual.equivDual_symm_apply f

end Basic

section CoregularModule

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- Evaluation of the coregular Lie bracket $\langle L^*_x \xi, y \rangle = -\xi(x \cdot y)$. -/
theorem lie_toDual_apply (x y : A) (ξ : CoregularDual R A) :
    ⁅x, ξ⁆.toDual y = -ξ.toDual (x * y) :=
  LeftPreLieAlgebra.CoregularDual.lie_toDual_apply x y ξ

end CoregularModule

end CoregularDual

/-- A left pre-Lie algebra $A$ equipped with its regular representation $L_x y = x \cdot y$
of the sub-adjacent Lie algebra $A^c$. -/
abbrev RegularModule (A : Type*) :=
  LeftPreLieAlgebra.RegularModule A

namespace RegularModule

section Basic

variable {R A : Type*}

/-- Underlying element of zero in `RegularModule`. -/
theorem toPreLie_zero [Zero A] : (0 : RegularModule A).toPreLie = 0 :=
  LeftPreLieAlgebra.RegularModule.toPreLie_zero

/-- Underlying element of a sum in `RegularModule`. -/
theorem toPreLie_add [Add A] (x y : RegularModule A) :
    (x + y).toPreLie = x.toPreLie + y.toPreLie :=
  LeftPreLieAlgebra.RegularModule.toPreLie_add x y

/-- Underlying element of a negation in `RegularModule`. -/
theorem toPreLie_neg [Neg A] (x : RegularModule A) :
    (-x).toPreLie = -x.toPreLie :=
  LeftPreLieAlgebra.RegularModule.toPreLie_neg x

/-- Underlying element of a difference in `RegularModule`. -/
theorem toPreLie_sub [Sub A] (x y : RegularModule A) :
    (x - y).toPreLie = x.toPreLie - y.toPreLie :=
  LeftPreLieAlgebra.RegularModule.toPreLie_sub x y

/-- Underlying element of a scalar multiple in `RegularModule`. -/
theorem toPreLie_smul [SMul R A] (r : R) (x : RegularModule A) :
    (r • x).toPreLie = r • x.toPreLie :=
  LeftPreLieAlgebra.RegularModule.toPreLie_smul r x

variable (R A) in
/-- Canonical $R$-linear equivalence `RegularModule A ≃ₗ[R] A`. -/
abbrev equiv [CommRing R] [AddCommGroup A] [Module R A] : RegularModule A ≃ₗ[R] A :=
  LeftPreLieAlgebra.RegularModule.equiv R A

/-- Pointwise evaluation of `RegularModule.equiv`. -/
theorem equiv_apply [CommRing R] [AddCommGroup A] [Module R A] (x : RegularModule A) :
    equiv R A x = x.toPreLie :=
  LeftPreLieAlgebra.RegularModule.equiv_apply x

/-- Pointwise evaluation of `(RegularModule.equiv R A).symm`. -/
theorem equiv_symm_apply [CommRing R] [AddCommGroup A] [Module R A] (a : A) :
    (equiv R A).symm a = ⟨a⟩ :=
  LeftPreLieAlgebra.RegularModule.equiv_symm_apply a

end Basic

section RegModule

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- Evaluation of the regular Lie action $L_x y = x \cdot y$. -/
theorem lie_toPreLie (x : A) (y : RegularModule A) :
    ⁅x, y⁆.toPreLie = x * y.toPreLie :=
  LeftPreLieAlgebra.RegularModule.lie_toPreLie x y

end RegModule

end RegularModule

section HessianDefs

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- A *Hessian structure* on a left pre-Lie algebra $A$ is a symmetric nondegenerate bilinear form
$\mathscr{B} : A \times A \to R$ satisfying the Hessian cocycle identity
$\mathscr{B}(x \cdot y, z) - \mathscr{B}(x, y \cdot z) =
\mathscr{B}(y \cdot x, z) - \mathscr{B}(y, x \cdot z)$. -/
abbrev IsHessianStructure (B : LinearMap.BilinForm R A) : Prop :=
  LeftPreLieAlgebra.IsHessianStructure B

/-- Definitional unfolding of `IsHessianStructure`. -/
theorem isHessianStructure_def (B : LinearMap.BilinForm R A) :
    IsHessianStructure B =
      (B.IsSymm ∧ B.Nondegenerate ∧
        ∀ x y z : A, B (x * y) z - B x (y * z) = B (y * x) z - B y (x * z)) :=
  LeftPreLieAlgebra.isHessianStructure_def B

/-- Pointwise characterization of `IsHessianStructure`. -/
theorem isHessianStructure_iff {B : LinearMap.BilinForm R A} :
    IsHessianStructure B ↔
      B.IsSymm ∧ B.Nondegenerate ∧
        ∀ x y z : A, B (x * y) z - B x (y * z) = B (y * x) z - B y (x * z) :=
  LeftPreLieAlgebra.isHessianStructure_iff

/-- The musical flat map $\mathscr{B}^\natural : A \to A^*$ valued in `CoregularDual R A`. -/
abbrev hessFlat (B : LinearMap.BilinForm R A) : A →ₗ[R] CoregularDual R A :=
  LeftPreLieAlgebra.hessFlat B

/-- Definitional unfolding of `hessFlat`. -/
theorem hessFlat_def (B : LinearMap.BilinForm R A) :
    hessFlat B = (CoregularDual.equivDual R A).symm.toLinearMap.comp B :=
  LeftPreLieAlgebra.hessFlat_def B

/-- Pointwise evaluation of `hessFlat`. -/
theorem hessFlat_apply_toDual_apply (B : LinearMap.BilinForm R A) (x y : A) :
    (hessFlat B x).toDual y = B x y :=
  LeftPreLieAlgebra.hessFlat_apply_toDual_apply B x y

end HessianDefs

section HessianFiniteDimDefs

variable {K A : Type*} [Field K] [LeftPreLieRing A] [LeftPreLieAlgebra K A]
  [FiniteDimensional K A]

/-- Coregular dual equivalence $A \simeq_K \mathrm{CoregularDual}\,K\,A$ induced by a
nondegenerate bilinear form $B$. -/
noncomputable abbrev hessToDual (B : LinearMap.BilinForm K A) (hnd : B.Nondegenerate) :
    A ≃ₗ[K] CoregularDual K A :=
  LeftPreLieAlgebra.hessToDual B hnd

/-- Pointwise evaluation of `hessToDual`. -/
theorem hessToDual_apply_toDual_apply (B : LinearMap.BilinForm K A) (hnd : B.Nondegenerate)
    (x y : A) : (hessToDual B hnd x).toDual y = B x y :=
  LeftPreLieAlgebra.hessToDual_apply_toDual_apply B hnd x y

end HessianFiniteDimDefs

/-! ### 4. Nijenhuis Operators and $\varepsilon$-Hyper Relative Differential Operators -/

section NijenhuisDefs

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A linear endomorphism $N : L \to L$ is a *Nijenhuis operator* on the Lie algebra $L$ if its
Nijenhuis torsion vanishes: $[N(x), N(y)] = N([N(x), y] + [x, N(y)] - N[x, y])$. -/
abbrev IsNijenhuisOp (N : Module.End R L) : Prop :=
  LieAlgebra.IsNijenhuisOp N

/-- Definitional unfolding of `IsNijenhuisOp`. -/
theorem isNijenhuisOp_def (N : Module.End R L) :
    IsNijenhuisOp N = (LinearMap.nijenhuisTorsion (LieAlgebra.lieBracket R L) N = 0) :=
  LieAlgebra.isNijenhuisOp_def N

/-- Pointwise characterization of `IsNijenhuisOp`. -/
theorem isNijenhuisOp_iff {N : Module.End R L} :
    IsNijenhuisOp N ↔ ∀ x y : L, ⁅N x, N y⁆ = N (⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆) :=
  LieAlgebra.isNijenhuisOp_iff

/-- The deformed bracket $[x, y]_N = [N(x), y] + [x, N(y)] - N[x, y]$ induced by a linear
endomorphism $N : L \to L$. -/
abbrev deformedBracket (N : Module.End R L) : L →ₗ[R] L →ₗ[R] L :=
  LieAlgebra.deformedBracket N

/-- Definitional unfolding of `deformedBracket`. -/
theorem deformedBracket_def (N : Module.End R L) (x y : L) :
    deformedBracket N x y = ⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆ :=
  LieAlgebra.deformedBracket_def N x y

/-- Pointwise evaluation of `deformedBracket`. -/
theorem deformedBracket_apply (N : Module.End R L) (x y : L) :
    deformedBracket N x y = ⁅N x, y⁆ + ⁅x, N y⁆ - N ⁅x, y⁆ :=
  LieAlgebra.deformedBracket_apply N x y

/-- A *complex structure* (in the Nijenhuis sense) on $L$ is a Nijenhuis operator $N$ satisfying
$N^2 = -\mathrm{id}_L$. -/
abbrev IsComplexOp (N : Module.End R L) : Prop :=
  LieAlgebra.IsComplexOp N

/-- Definitional unfolding of `IsComplexOp`. -/
theorem isComplexOp_def (N : Module.End R L) :
    IsComplexOp N = (N ∘ₗ N = -LinearMap.id ∧ IsNijenhuisOp N) :=
  LieAlgebra.isComplexOp_def N

/-- Pointwise characterization of `IsComplexOp`. -/
theorem isComplexOp_iff {N : Module.End R L} :
    IsComplexOp N ↔ N ∘ₗ N = -LinearMap.id ∧ IsNijenhuisOp N :=
  LieAlgebra.isComplexOp_iff

/-- A *para-complex structure* (in the Nijenhuis sense) on $L$ is a Nijenhuis operator $N$
satisfying $N^2 = \mathrm{id}_L$. -/
abbrev IsParaComplexOp (N : Module.End R L) : Prop :=
  LieAlgebra.IsParaComplexOp N

/-- Definitional unfolding of `IsParaComplexOp`. -/
theorem isParaComplexOp_def (N : Module.End R L) :
    IsParaComplexOp N = (N ∘ₗ N = LinearMap.id ∧ IsNijenhuisOp N) :=
  LieAlgebra.isParaComplexOp_def N

/-- Pointwise characterization of `IsParaComplexOp`. -/
theorem isParaComplexOp_iff {N : Module.End R L} :
    IsParaComplexOp N ↔ N ∘ₗ N = LinearMap.id ∧ IsNijenhuisOp N :=
  LieAlgebra.isParaComplexOp_iff

end NijenhuisDefs

section HyperRDOOperators

variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  [AddCommGroup V] [Module R V]

/-- The Nijenhuis-type endomorphism $N_i = d_{i-1}^{-1} \circ d_{i+1}$ on $L$ associated to a
triple of invertible linear maps $d : \mathbb{Z}_3 \to (L \simeq_R V)$. -/
def nijOp (d : ZMod 3 → L ≃ₗ[R] V) (i : ZMod 3) : Module.End R L :=
  (d (i - 1)).symm.toLinearMap ∘ₗ (d (i + 1)).toLinearMap

/-- Definitional unfolding of `nijOp`. -/
theorem nijOp_def (d : ZMod 3 → L ≃ₗ[R] V) (i : ZMod 3) :
    nijOp d i = (d (i - 1)).symm.toLinearMap ∘ₗ (d (i + 1)).toLinearMap := rfl

/-- Pointwise evaluation of `nijOp`. -/
@[simp, grind =]
theorem nijOp_apply (d : ZMod 3 → L ≃ₗ[R] V) (i : ZMod 3) (x : L) :
    nijOp d i x = (d (i - 1)).symm (d (i + 1) x) := rfl

/-- The dual-side endomorphism $S_i = d_{i+1} \circ d_{i-1}^{-1}$ on $V$ associated to a triple
of invertible linear maps $d : \mathbb{Z}_3 \to (L \simeq_R V)$. -/
def dualNijOp (d : ZMod 3 → L ≃ₗ[R] V) (i : ZMod 3) : Module.End R V :=
  (d (i + 1)).toLinearMap ∘ₗ (d (i - 1)).symm.toLinearMap

/-- Definitional unfolding of `dualNijOp`. -/
theorem dualNijOp_def (d : ZMod 3 → L ≃ₗ[R] V) (i : ZMod 3) :
    dualNijOp d i = (d (i + 1)).toLinearMap ∘ₗ (d (i - 1)).symm.toLinearMap := rfl

/-- Pointwise evaluation of `dualNijOp`. -/
@[simp, grind =]
theorem dualNijOp_apply (d : ZMod 3 → L ≃ₗ[R] V) (i : ZMod 3) (v : V) :
    dualNijOp d i v = d (i + 1) ((d (i - 1)).symm v) := rfl

/-- The canonical flat map $h^\flat = \varepsilon_3 \varepsilon_2 \, d_3 \circ d_1^{-1} \circ d_2 :
L \to V$ associated to $(\varepsilon, d)$, with $3$ represented by $(0 : \mathbb{Z}_3) = 3$. -/
def hFlat (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) : L →ₗ[R] V :=
  (ε 3 * ε 2) • ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)

/-- Definitional unfolding of `hFlat`. -/
theorem hFlat_def (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) :
    hFlat ε d =
      (ε 3 * ε 2) • ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap) := rfl

/-- Pointwise evaluation of `hFlat`. -/
@[simp, grind =]
theorem hFlat_apply (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) (x : L) :
    hFlat ε d x = (ε 3 * ε 2) • d 3 ((d 1).symm (d 2 x)) := rfl

/-- The inverse map $(h^\flat)^{-1} = \varepsilon_3 \varepsilon_2 \, d_2^{-1} \circ d_1 \circ
d_3^{-1} : V \to L$. -/
def hFlatInv (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) : V →ₗ[R] L :=
  (ε 3 * ε 2) • ((d 2).symm.toLinearMap ∘ₗ (d 1).toLinearMap ∘ₗ (d 3).symm.toLinearMap)

/-- Definitional unfolding of `hFlatInv`. -/
theorem hFlatInv_def (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) :
    hFlatInv ε d =
      (ε 3 * ε 2) • ((d 2).symm.toLinearMap ∘ₗ (d 1).toLinearMap ∘ₗ (d 3).symm.toLinearMap) := rfl

/-- Pointwise evaluation of `hFlatInv`. -/
@[simp, grind =]
theorem hFlatInv_apply (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) (v : V) :
    hFlatInv ε d v = (ε 3 * ε 2) • (d 2).symm (d 1 ((d 3).symm v)) := rfl

end HyperRDOOperators

section HyperRDODef

variable {R L V : Type*} [CommRing R] [LieRing L] [Module R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V]

/-- A triple $(d_1, d_2, d_3)$ of invertible relative differential operators is an
*$\varepsilon$-hyper relative differential operator* with signs $\varepsilon_i \in \{1, -1\}$ if
$N_i^2 = \varepsilon_i \mathrm{id}_L$ for all $i \in \mathbb{Z}_3$, where
$N_i = d_{i-1}^{-1} \circ d_{i+1}$. -/
def IsHyperRDO (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) : Prop :=
  (∀ i : ZMod 3, ε i = 1 ∨ ε i = -1) ∧
    (∀ i : ZMod 3, IsRelativeDiffOp (d i).toLinearMap) ∧
    (∀ i : ZMod 3, nijOp d i ∘ₗ nijOp d i = ε i • LinearMap.id)

/-- Definitional unfolding of `IsHyperRDO`. -/
theorem isHyperRDO_def (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] V) :
    IsHyperRDO ε d =
      ((∀ i : ZMod 3, ε i = 1 ∨ ε i = -1) ∧
        (∀ i : ZMod 3, IsRelativeDiffOp (d i).toLinearMap) ∧
        (∀ i : ZMod 3, nijOp d i ∘ₗ nijOp d i = ε i • LinearMap.id)) := rfl

/-- Pointwise characterization of `IsHyperRDO`. -/
@[simp, grind =]
theorem isHyperRDO_iff {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] V} :
    IsHyperRDO ε d ↔
      (∀ i : ZMod 3, ε i = 1 ∨ ε i = -1) ∧
        (∀ i : ZMod 3, IsRelativeDiffOp (d i).toLinearMap) ∧
        (∀ i : ZMod 3, nijOp d i ∘ₗ nijOp d i = ε i • LinearMap.id) := Iff.rfl

end HyperRDODef

end Papers.arxiv_2604_18927
