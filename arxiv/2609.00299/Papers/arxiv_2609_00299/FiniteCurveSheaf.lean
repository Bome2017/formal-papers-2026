module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2609_00299.PrimeSpectrumZ
public import Papers.arxiv_2609_00299.P1F12Line
public import PaperLib.AlgebraicTopology.SegalGammaSet.SheafLimits
public import PaperLib.AlgebraicTopology.SegalGammaSet.SphericalAlgebra
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Topology.Category.TopCat.OpenNhds

import Mathlib.CategoryTheory.Category.ULift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Finite Absolute Curve $\mathscr{C}_{\mathrm{fin}}$

Structure sheaf $\mathcal{O}_{\mathrm{fin}}$ of the finite absolute curve
$\mathscr{C}_{\mathrm{fin}} = (\mathrm{Spec}\,\mathbf{Z})_{\mathbf{F}_{1^2}}$ on
`PrimeSpectrum ℤ` (`CC.tex`, Sections 1 & 7), realized as the sheaf of finitely-supported
compatible families with generic stalk $\mathbf{F}_{1^2}$ and prime stalks
$\mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$, together with odd Frobenius rigidity.

## Main declarations

- `FinPrimeMonoid`, `finPrimeStalkAlg`, `instCommMonoidF12Points_paper_monoids_synthesizes`,
  `finPrimeStalkAug`, `finPrimeStalk_structure_comp_aug`, `finPrimeStalkFrob_comp_aug`: prime
  stalk monoids and algebras $\mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$, augmentation
  $T^0 \mapsto 1$, $T^q \mapsto 0$ ($q > 0$), and odd Frobenius compatibility.
- `FinCurveSection`, `finCurveOpenAlg`, `finCurveOpenRes`, `finCurveOpenToF12`,
  `finCurveOpenEvalPrime`, `finCurveOpenSinglePrime`: $\mathbf{F}_{1^2}$-algebras of
  finitely-supported compatible families over subsets of `PrimeSpectrum ℤ`.
- `finCurveObj`, `finCurveMap`, `finCurvePresheaf`, `isSheaf_finCurvePresheaf`, `finCurveSheaf`,
  `finCurveToF12`, `finCurveEvalPrime`: structure sheaf $\mathcal{O}_{\mathrm{fin}}$ on
  `TopCat.of (PrimeSpectrum ℤ)`, generic specialization, and prime evaluation morphisms.
- `finCurveGenericStalkCocone`, `isColimitFinCurveGenericStalkCocone`,
  `finCurveGenericStalkIsoF12`, `finCurvePrimeStalkCocone`, `isColimitFinCurvePrimeStalkCocone`,
  `finCurvePrimeStalkIso`: filtered-colimit stalk isomorphisms at $\eta_{\mathrm{fin}}$
  ($\cong \mathbf{F}_{1^2}$) and at $(p)$ ($\cong \mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$).
- `finCurveFrobenius`, `finCurveFrobeniusHom`, `spmRatNonnegFixedIsoF12`,
  `finPrimeStalkFrobFixedIsoF12`, `finCurveOpenFrobFixedIsoF12`, `finCurveTopFrobFixedIsoF12`:
  odd Frobenius sheaf action and fixed-point rigidity.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`, Sections 1 & 7):
- `CC.tex:160-216`, `CC.tex:1058`, Definition 7.1 (`CC.tex:1064-1078`):
  `FinPrimeMonoid`, `finPrimeStalkAlg`, `finPrimeStalkAug`, `FinCurveSection`,
  `finCurveOpenAlg`, `finCurveSheaf`, `finCurveToF12`, `finCurveEvalPrime`,
  `finCurveGenericStalkIsoF12`, `finCurvePrimeStalkIso`.
- Definition 7.2 (`CC.tex:1102-1111`), Proposition 7.3 (`CC.tex:1121-1145`):
  `finCurveFrobenius`,
  `finCurveFrobeniusHom`, `spmRatNonnegFixedIsoF12`, `finPrimeStalkFrobFixedIsoF12`,
  `finCurveOpenFrobFixedIsoF12`, `finCurveTopFrobFixedIsoF12`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory Set TopologicalSpace SegalGammaSet

universe u

/-! ### 1. Prime stalk monoids, algebras, and canonical augmentation -/

/-- Prime stalk coordinate monoid with zero $T^{\mathbb{Z}[1/p]_{\ge 0}} \cup \{0\}$,
lifted to universe `u`. -/
abbrev FinPrimeMonoid (p : ℕ) : Type u :=
  ULift.{u} (WithZero (Multiplicative (zInvPNonneg p)))

/-- Prime stalk spherical $\mathbf{F}_{1^2}$-algebra
$\mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$. -/
abbrev finPrimeStalkAlg (p : ℕ) : CommSAlgebraOver spmSAlgebraU.{u} :=
  spmSphericalOver (FinPrimeMonoid.{u} p)

/-- Synthesis witness confirming that `instCommMonoidF12Points` synthesizes for
`ZGe0Mon`, `ZLe0Mon`, and `FinPrimeMonoid p` over any `A : CommSAlgebraOver spmSAlgebraU`. -/
theorem instCommMonoidF12Points_paper_monoids_synthesizes (p : ℕ)
    (A : CommSAlgebraOver spmSAlgebraU.{u}) :
    Nonempty (CommMonoid (f12Points ZGe0Mon.{u} A)) ∧
      Nonempty (CommMonoid (f12Points ZLe0Mon.{u} A)) ∧
      Nonempty (CommMonoid (f12Points (FinPrimeMonoid.{u} p) A)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- Every element of `FinPrimeMonoid p` is either `0` or `ULift.up (WithZero.exp q)`. -/
theorem finPrimeMonoid_eq_zero_or_exists_exp {p : ℕ} (x : FinPrimeMonoid.{u} p) :
    x = 0 ∨ ∃ q : zInvPNonneg p, x = ULift.up (WithZero.exp q) := by
  rcases x with ⟨x⟩; cases x with
  | zero => exact Or.inl rfl
  | coe a => exact Or.inr ⟨Multiplicative.toAdd a, ULift.ext (by
      rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd])⟩

/-- Evaluation-at-zero homomorphism `FinPrimeMonoid p →*₀ SignType` sending `0 ↦ 0`,
`T^0 ↦ 1`, and `T^q ↦ 0` for $q > 0$ in $\mathbb{Z}[1/p]_{\ge 0}$. -/
def finPrimeMonoidEvalZero (p : ℕ) : FinPrimeMonoid.{u} p →*₀ SignType where
  toFun x := by
    classical
    exact match x.down with
    | 0 => 0
    | (a : Multiplicative (zInvPNonneg p)) =>
      if (Multiplicative.toAdd a).1 = 0 then 1 else 0
  map_zero' := rfl
  map_one' := by
    classical
    change (if ((0 : zInvPNonneg p) : ℚ) = 0 then (1 : SignType) else 0) = 1
    exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  map_mul' x y := by
    classical
    rcases x with ⟨x⟩; rcases y with ⟨y⟩
    cases x with
    | zero => rfl
    | coe a =>
      cases y with
      | zero => change (0 : SignType) = _ * 0; rw [mul_zero]
      | coe b =>
        have ha_nn := nonneg_of_mem_zInvPNonneg (Multiplicative.toAdd a).2
        have hb_nn := nonneg_of_mem_zInvPNonneg (Multiplicative.toAdd b).2
        have hiff : (Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1 = 0 ↔
            (Multiplicative.toAdd a).1 = 0 ∧ (Multiplicative.toAdd b).1 = 0 :=
          ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, add_zero]⟩
        change (if (Multiplicative.toAdd a).1 + (Multiplicative.toAdd b).1 = 0
            then (1 : SignType) else 0) =
          (if (Multiplicative.toAdd a).1 = 0 then (1 : SignType) else 0) *
            (if (Multiplicative.toAdd b).1 = 0 then (1 : SignType) else 0)
        by_cases ha0 : (Multiplicative.toAdd a).1 = 0 <;>
          by_cases hb0 : (Multiplicative.toAdd b).1 = 0 <;>
          simp [ha0, hb0, hiff]

@[simp, grind =]
theorem finPrimeMonoidEvalZero_exp (p : ℕ) (q : zInvPNonneg p) :
    finPrimeMonoidEvalZero.{u} p (ULift.up (WithZero.exp q)) =
      if q.1 = 0 then (1 : SignType) else 0 := by
  classical rfl

theorem finPrimeMonoidEvalZero_exp_of_pos (p : ℕ) {q : zInvPNonneg p} (hq : 0 < q.1) :
    finPrimeMonoidEvalZero.{u} p (ULift.up (WithZero.exp q)) = 0 := by
  rw [finPrimeMonoidEvalZero_exp, ite_eq_right_iff.mpr fun h ↦ absurd h hq.ne']

/-- Canonical augmentation `finPrimeStalkAlg p ⟶ f12Base` sending $T^0 \mapsto 1$ and
$T^q \mapsto 0$ for $q > 0$ in $\mathbb{Z}[1/p]_{\ge 0}$. -/
def finPrimeStalkAug (p : ℕ) : finPrimeStalkAlg.{u} p ⟶ f12Base.{u} :=
  (spmSphericalHomEquiv (FinPrimeMonoid.{u} p) f12Base.{u}).symm
    ((spmSignHom f12Base.{u}).comp (finPrimeMonoidEvalZero.{u} p))

theorem finPrimeStalkAug_homEquiv_one (p : ℕ) :
    spmSphericalHomEquiv (FinPrimeMonoid.{u} p) f12Base.{u} (finPrimeStalkAug.{u} p) 1 = 1 :=
  map_one _

theorem finPrimeStalkAug_homEquiv_exp_of_pos (p : ℕ) {q : zInvPNonneg p} (hq : 0 < q.1) :
    spmSphericalHomEquiv (FinPrimeMonoid.{u} p) f12Base.{u} (finPrimeStalkAug.{u} p)
        (ULift.up (WithZero.exp q)) = 0 := by
  dsimp only [finPrimeStalkAug]
  rw [Equiv.apply_symm_apply, MonoidWithZeroHom.comp_apply,
    finPrimeMonoidEvalZero_exp_of_pos p hq, map_zero]

/-- The $\mathbf{F}_{1^2}$-structure morphism followed by `finPrimeStalkAug` is the identity on
`f12Base`. -/
@[simp, grind =]
theorem finPrimeStalk_structure_comp_aug (p : ℕ) :
    spmBaseOverInitialHom (finPrimeStalkAlg.{u} p) ≫ finPrimeStalkAug.{u} p = 𝟙 f12Base.{u} :=
  (spmBaseOver_hom_eq_initialHom f12Base.{u} _).trans
    (spmBaseOver_hom_eq_initialHom f12Base.{u} _).symm

@[simp, grind =]
theorem finPrimeStalkAug_structureHom_app (p : ℕ) (k : ℕ) (w : spmSAlgebraU.{u}.obj k) :
    (finPrimeStalkAug.{u} p).toHom.toHom.app k
        ((finPrimeStalkAlg.{u} p).structureHom.toHom.app k w) = w :=
  congrArg (fun ψ : spmBaseOver.{u} ⟶ f12Base.{u} ↦ ψ.toHom.toHom.app k w)
    (finPrimeStalk_structure_comp_aug.{u} p)

/-- Odd Frobenius commutes with the canonical prime-stalk augmentation `finPrimeStalkAug`. -/
@[simp, grind =]
theorem finPrimeStalkFrob_comp_aug (p : ℕ) (n : ℕ) (hn : Odd n) :
    spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn ≫ finPrimeStalkAug.{u} p =
      finPrimeStalkAug.{u} p := by
  apply (spmSphericalHomEquiv (FinPrimeMonoid.{u} p) f12Base.{u}).injective
  have hn0 : n ≠ 0 := hn.pos.ne'
  ext x; rcases finPrimeMonoid_eq_zero_or_exists_exp x with rfl | ⟨q, rfl⟩
  · simp
  · change (spmSphericalHomEquiv (FinPrimeMonoid.{u} p) f12Base.{u}
        (spmSphericalMap (powMonoidWithZeroHom hn0) ≫ finPrimeStalkAug.{u} p)
        (ULift.up (WithZero.exp q))).val = _
    rw [spmSphericalHomEquiv_comp_left]
    dsimp only [finPrimeStalkAug]
    rw [Equiv.apply_symm_apply, MonoidWithZeroHom.comp_apply,
      MonoidWithZeroHom.comp_apply, MonoidWithZeroHom.comp_apply, powMonoidWithZeroHom_apply]
    have hpow : (ULift.up (WithZero.exp q) : FinPrimeMonoid.{u} p) ^ n =
        ULift.up (WithZero.exp (n • q)) :=
      ULift.ext (by change (WithZero.exp q) ^ n = WithZero.exp (n • q); rw [← WithZero.exp_nsmul])
    have hiff : (n • q).1 = 0 ↔ q.1 = 0 := by
      change (n : ℕ) • q.1 = 0 ↔ q.1 = 0
      rw [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, or_iff_right hn0]
    rw [hpow, finPrimeMonoidEvalZero_exp, finPrimeMonoidEvalZero_exp]
    simp only [hiff]

/-! ### 2. Finitely-supported compatible sections on `PrimeSpectrum ℤ` -/

/-- Level-$k$ section of $\mathcal{O}_{\mathrm{fin}}$ on $U \subseteq \mathrm{Spec}\,\mathbf{Z}$:
a generic germ $s_\eta \in \mathbf{F}_{1^2}(k_+)$ together with compatible prime germs
$s_p \in \mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}](k_+)$ for $(p) \in U$ agreeing with
$s_\eta$ under augmentation and differing from the $\mathbf{F}_{1^2}$-image of $s_\eta$ at only
finitely many primes. -/
structure FinCurveSection (U : Set (PrimeSpectrum ℤ)) (k : ℕ) : Type u where
  /-- Generic germ in $\mathbf{F}_{1^2}(k_+)$. -/
  generic : spmSAlgebraU.{u}.obj k
  /-- Local germ at each prime $(p) \in U$. -/
  atPrime : ∀ (p : ℕ) (hp : p.Prime), primePoint p hp ∈ U →
    (finPrimeStalkAlg.{u} p).toSAlgebra.obj k
  /-- Compatibility of each prime germ with the generic germ via `finPrimeStalkAug`. -/
  compat : ∀ (p : ℕ) (hp : p.Prime) (hU : primePoint p hp ∈ U),
    (finPrimeStalkAug.{u} p).toHom.toHom.app k (atPrime p hp hU) = generic
  /-- Finiteness of the set of primes where `atPrime` differs from the base image of `generic`. -/
  finite_support :
    {p : ℕ | ∃ (hp : p.Prime) (hU : primePoint p hp ∈ U),
      atPrime p hp hU ≠ (finPrimeStalkAlg.{u} p).structureHom.toHom.app k generic}.Finite

/-- Extensionality for `FinCurveSection`: equality of `generic` and all `atPrime` components. -/
@[ext]
theorem FinCurveSection.ext {U : Set (PrimeSpectrum ℤ)} {k : ℕ}
    {s t : FinCurveSection.{u} U k} (hgen : s.generic = t.generic)
    (hprime : ∀ (p : ℕ) (hp : p.Prime) (hU : primePoint p hp ∈ U),
      s.atPrime p hp hU = t.atPrime p hp hU) : s = t := by
  cases s; cases t; simp only [FinCurveSection.mk.injEq]
  refine ⟨hgen, ?_⟩; funext p hp hU; exact hprime p hp hU

/-- The commutative $\mathbf{F}_{1^2}$-algebra of finitely-supported compatible sections over
$U \subseteq \mathrm{Spec}\,\mathbf{Z}$. -/
@[expose] def finCurveOpenAlg (U : Set (PrimeSpectrum ℤ)) :
    CommSAlgebraOver spmSAlgebraU.{u} where
  toSAlgebra :=
    { obj := fun k ↦ FinCurveSection.{u} U k
      zero := fun k ↦
        { generic := spmSAlgebraU.{u}.zero k
          atPrime := fun p _ _ ↦ (finPrimeStalkAlg.{u} p).toSAlgebra.zero k
          compat := fun p _ _ ↦ SModule.app_zero (finPrimeStalkAug.{u} p).toHom.toHom k
          finite_support := Set.finite_empty.subset fun p ⟨_, _, hne⟩ ↦
            hne (SModule.app_zero (finPrimeStalkAlg.{u} p).structureHom.toHom k).symm }
      subsingleton_zero := ⟨fun _ _ ↦ FinCurveSection.ext
        (spmSAlgebraU.{u}.subsingleton_zero.elim _ _)
        fun p _ _ ↦ (finPrimeStalkAlg.{u} p).toSAlgebra.subsingleton_zero.elim _ _⟩
      map := fun f s ↦
        { generic := spmSAlgebraU.{u}.map f s.generic
          atPrime := fun p hp hU ↦ (finPrimeStalkAlg.{u} p).toSAlgebra.map f (s.atPrime p hp hU)
          compat := fun p hp hU ↦
            (SModule.naturality (finPrimeStalkAug.{u} p).toHom.toHom f
              (s.atPrime p hp hU)).trans
              (congrArg (f12Base.{u}.toSAlgebra.map f) (s.compat p hp hU))
          finite_support := s.finite_support.subset fun p ⟨hp, hU, hne⟩ ↦ ⟨hp, hU, fun heq ↦
            hne (by rw [heq, SModule.naturality (finPrimeStalkAlg.{u} p).structureHom.toHom])⟩ }
      map_zero := fun f ↦ FinCurveSection.ext (spmSAlgebraU.{u}.map_zero f)
        fun p _ _ ↦ (finPrimeStalkAlg.{u} p).toSAlgebra.map_zero f
      map_id := fun k s ↦ FinCurveSection.ext (spmSAlgebraU.{u}.map_id k s.generic)
        fun p hp hU ↦ (finPrimeStalkAlg.{u} p).toSAlgebra.map_id k (s.atPrime p hp hU)
      map_comp := fun f g s ↦ FinCurveSection.ext (spmSAlgebraU.{u}.map_comp f g s.generic)
        fun p hp hU ↦ (finPrimeStalkAlg.{u} p).toSAlgebra.map_comp f g (s.atPrime p hp hU)
      one :=
        { generic := spmSAlgebraU.{u}.one
          atPrime := fun p _ _ ↦ (finPrimeStalkAlg.{u} p).toSAlgebra.one
          compat := fun p _ _ ↦ (finPrimeStalkAug.{u} p).toHom.map_one
          finite_support := Set.finite_empty.subset fun p ⟨_, _, hne⟩ ↦
            hne (finPrimeStalkAlg.{u} p).structureHom.map_one.symm }
      mul := fun {k ℓ} s t ↦
        { generic := spmSAlgebraU.{u}.mul s.generic t.generic
          atPrime := fun p hp hU ↦
            (finPrimeStalkAlg.{u} p).toSAlgebra.mul (s.atPrime p hp hU) (t.atPrime p hp hU)
          compat := fun p hp hU ↦ by
            rw [(finPrimeStalkAug.{u} p).toHom.map_mul, s.compat, t.compat]; rfl
          finite_support := (s.finite_support.union t.finite_support).subset fun p ⟨hp, hU, hne⟩ ↦
            by_contra fun hnot ↦ hne (by
              have hs : s.atPrime p hp hU =
                  (finPrimeStalkAlg.{u} p).structureHom.toHom.app k s.generic :=
                by_contra fun h ↦ hnot (Or.inl ⟨hp, hU, h⟩)
              have ht : t.atPrime p hp hU =
                  (finPrimeStalkAlg.{u} p).structureHom.toHom.app ℓ t.generic :=
                by_contra fun h ↦ hnot (Or.inr ⟨hp, hU, h⟩)
              rw [hs, ht, (finPrimeStalkAlg.{u} p).structureHom.map_mul]) }
      mul_zero_left := fun s ↦ FinCurveSection.ext (spmSAlgebraU.{u}.mul_zero_left s.generic)
        fun p hp hU ↦ (finPrimeStalkAlg.{u} p).toSAlgebra.mul_zero_left (s.atPrime p hp hU)
      mul_zero_right := fun s ↦ FinCurveSection.ext (spmSAlgebraU.{u}.mul_zero_right s.generic)
        fun p hp hU ↦ (finPrimeStalkAlg.{u} p).toSAlgebra.mul_zero_right (s.atPrime p hp hU)
      mul_naturality := fun f g s t ↦ FinCurveSection.ext
        (spmSAlgebraU.{u}.mul_naturality f g s.generic t.generic) fun p hp hU ↦
        (finPrimeStalkAlg.{u} p).toSAlgebra.mul_naturality f g (s.atPrime p hp hU)
          (t.atPrime p hp hU)
      one_mul := fun s ↦ FinCurveSection.ext (spmSAlgebraU.{u}.one_mul s.generic)
        fun p hp hU ↦ (finPrimeStalkAlg.{u} p).toSAlgebra.one_mul (s.atPrime p hp hU)
      mul_one := fun s ↦ FinCurveSection.ext (spmSAlgebraU.{u}.mul_one s.generic)
        fun p hp hU ↦ (finPrimeStalkAlg.{u} p).toSAlgebra.mul_one (s.atPrime p hp hU)
      mul_assoc := fun s t r ↦ FinCurveSection.ext
        (spmSAlgebraU.{u}.mul_assoc s.generic t.generic r.generic) fun p hp hU ↦
        (finPrimeStalkAlg.{u} p).toSAlgebra.mul_assoc (s.atPrime p hp hU) (t.atPrime p hp hU)
          (r.atPrime p hp hU) }
  isComm := fun s t ↦ FinCurveSection.ext (isCommSAlgebra_spmSAlgebraU.{u} s.generic t.generic)
    fun p hp hU ↦ (finPrimeStalkAlg.{u} p).isComm (s.atPrime p hp hU) (t.atPrime p hp hU)
  structureHom :=
    { toHom := SModule.homMk
        (fun k w ↦
          { generic := w
            atPrime := fun p _ _ ↦ (finPrimeStalkAlg.{u} p).structureHom.toHom.app k w
            compat := fun p _ _ ↦ finPrimeStalkAug_structureHom_app p k w
            finite_support := Set.finite_empty.subset fun _ ⟨_, _, hne⟩ ↦ hne rfl })
        (fun k ↦ FinCurveSection.ext rfl fun p _ _ ↦
          SModule.app_zero (finPrimeStalkAlg.{u} p).structureHom.toHom k)
        (fun f w ↦ FinCurveSection.ext rfl fun p _ _ ↦
          SModule.naturality (finPrimeStalkAlg.{u} p).structureHom.toHom f w)
      map_one := FinCurveSection.ext rfl fun p _ _ ↦ (finPrimeStalkAlg.{u} p).structureHom.map_one
      map_mul := fun w₁ w₂ ↦ FinCurveSection.ext rfl fun p _ _ ↦
        (finPrimeStalkAlg.{u} p).structureHom.map_mul w₁ w₂ }

/-- Public equivalence identifying `(finCurveOpenAlg U).toSAlgebra.obj k` with
`FinCurveSection U k`. -/
@[expose] def finCurveOpenSectionEquiv (U : Set (PrimeSpectrum ℤ)) (k : ℕ) :
    (finCurveOpenAlg.{u} U).toSAlgebra.obj k ≃ FinCurveSection.{u} U k := Equiv.refl _

@[simp, grind =] theorem finCurveOpenAlg_obj_eq (U : Set (PrimeSpectrum ℤ)) (k : ℕ) :
    (finCurveOpenAlg.{u} U).toSAlgebra.obj k = FinCurveSection.{u} U k := by rfl

@[simp, grind =] theorem finCurveOpenAlg_structureHom_generic (U : Set (PrimeSpectrum ℤ)) {k : ℕ}
    (w : spmSAlgebraU.{u}.obj k) :
    (finCurveOpenSectionEquiv.{u} U k
      ((finCurveOpenAlg.{u} U).structureHom.toHom.app k w)).generic = w := by rfl

@[simp, grind =] theorem finCurveOpenAlg_structureHom_atPrime (U : Set (PrimeSpectrum ℤ)) {k : ℕ}
    (w : spmSAlgebraU.{u}.obj k) (p : ℕ) (hp : p.Prime) (hU : primePoint p hp ∈ U) :
    (finCurveOpenSectionEquiv.{u} U k
      ((finCurveOpenAlg.{u} U).structureHom.toHom.app k w)).atPrime p hp hU =
      (finPrimeStalkAlg.{u} p).structureHom.toHom.app k w := by rfl

/-- Restriction morphism `finCurveOpenAlg U ⟶ finCurveOpenAlg V` for $V \subseteq U$. -/
def finCurveOpenRes {V U : Set (PrimeSpectrum ℤ)} (hVU : V ⊆ U) :
    finCurveOpenAlg.{u} U ⟶ finCurveOpenAlg.{u} V :=
  CommSAlgebraOver.homMk
    { toHom := SModule.homMk
        (fun _ s ↦
          { generic := s.generic
            atPrime := fun p hp hV ↦ s.atPrime p hp (hVU hV)
            compat := fun p hp hV ↦ s.compat p hp (hVU hV)
            finite_support := s.finite_support.subset fun _ ⟨hp, hV, hne⟩ ↦ ⟨hp, hVU hV, hne⟩ })
        (fun _ ↦ FinCurveSection.ext rfl fun _ _ _ ↦ rfl)
        (fun _ _ ↦ FinCurveSection.ext rfl fun _ _ _ ↦ rfl)
      map_one := FinCurveSection.ext rfl fun _ _ _ ↦ rfl
      map_mul := fun _ _ ↦ FinCurveSection.ext rfl fun _ _ _ ↦ rfl }
    (SAlgebra.hom_ext fun _ _ ↦ FinCurveSection.ext rfl fun _ _ _ ↦ rfl)

@[simp, grind =] theorem finCurveOpenRes_generic {V U : Set (PrimeSpectrum ℤ)} (hVU : V ⊆ U)
    {k : ℕ} (s : (finCurveOpenAlg.{u} U).toSAlgebra.obj k) :
    (finCurveOpenSectionEquiv.{u} V k ((finCurveOpenRes.{u} hVU).toHom.toHom.app k s)).generic =
      (finCurveOpenSectionEquiv.{u} U k s).generic := by rfl

@[simp, grind =] theorem finCurveOpenRes_atPrime {V U : Set (PrimeSpectrum ℤ)} (hVU : V ⊆ U)
    {k : ℕ} (s : (finCurveOpenAlg.{u} U).toSAlgebra.obj k) (p : ℕ) (hp : p.Prime)
    (hV : primePoint p hp ∈ V) :
    (finCurveOpenSectionEquiv.{u} V k ((finCurveOpenRes.{u} hVU).toHom.toHom.app k s)).atPrime
        p hp hV = (finCurveOpenSectionEquiv.{u} U k s).atPrime p hp (hVU hV) := by rfl

@[simp, grind =] theorem finCurveOpenRes_id (U : Set (PrimeSpectrum ℤ)) :
    finCurveOpenRes.{u} (Subset.refl U) = 𝟙 (finCurveOpenAlg.{u} U) :=
  CommSAlgebraOver.hom_ext fun _ _ ↦ FinCurveSection.ext rfl fun _ _ _ ↦ rfl

theorem finCurveOpenRes_comp {W V U : Set (PrimeSpectrum ℤ)} (hWV : W ⊆ V) (hVU : V ⊆ U) :
    finCurveOpenRes.{u} (hWV.trans hVU) = finCurveOpenRes.{u} hVU ≫ finCurveOpenRes.{u} hWV :=
  CommSAlgebraOver.hom_ext fun _ _ ↦ FinCurveSection.ext rfl fun _ _ _ ↦ rfl

/-- Generic-germ projection `finCurveOpenAlg U ⟶ f12Base` sending $s \mapsto s_\eta$. -/
def finCurveOpenToF12 (U : Set (PrimeSpectrum ℤ)) : finCurveOpenAlg.{u} U ⟶ f12Base.{u} :=
  CommSAlgebraOver.homMk
    { toHom := SModule.homMk (fun _ s ↦ s.generic) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      map_one := rfl, map_mul := fun _ _ ↦ rfl }
    (SAlgebra.hom_ext fun _ _ ↦ rfl)

@[simp, grind =] theorem finCurveOpenToF12_app (U : Set (PrimeSpectrum ℤ)) {k : ℕ}
    (s : (finCurveOpenAlg.{u} U).toSAlgebra.obj k) :
    (finCurveOpenToF12.{u} U).toHom.toHom.app k s =
      (finCurveOpenSectionEquiv.{u} U k s).generic := by rfl

@[simp, grind =] theorem finCurveOpenRes_comp_toF12 {V U : Set (PrimeSpectrum ℤ)} (hVU : V ⊆ U) :
    finCurveOpenRes.{u} hVU ≫ finCurveOpenToF12.{u} V = finCurveOpenToF12.{u} U :=
  CommSAlgebraOver.hom_ext fun _ _ ↦ rfl

/-- Prime evaluation morphism `finCurveOpenAlg U ⟶ finPrimeStalkAlg p` for $(p) \in U$,
sending $s \mapsto s_p$. -/
def finCurveOpenEvalPrime {U : Set (PrimeSpectrum ℤ)} (p : ℕ) (hp : p.Prime)
    (hU : primePoint p hp ∈ U) : finCurveOpenAlg.{u} U ⟶ finPrimeStalkAlg.{u} p :=
  CommSAlgebraOver.homMk
    { toHom := SModule.homMk (fun _ s ↦ s.atPrime p hp hU) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      map_one := rfl, map_mul := fun _ _ ↦ rfl }
    (SAlgebra.hom_ext fun _ _ ↦ rfl)

@[simp, grind =] theorem finCurveOpenEvalPrime_app {U : Set (PrimeSpectrum ℤ)} (p : ℕ)
    (hp : p.Prime) (hU : primePoint p hp ∈ U) {k : ℕ}
    (s : (finCurveOpenAlg.{u} U).toSAlgebra.obj k) :
    (finCurveOpenEvalPrime.{u} p hp hU).toHom.toHom.app k s =
      (finCurveOpenSectionEquiv.{u} U k s).atPrime p hp hU := by rfl

@[simp, grind =] theorem finCurveOpenRes_comp_evalPrime {V U : Set (PrimeSpectrum ℤ)}
    (hVU : V ⊆ U) (p : ℕ) (hp : p.Prime) (hV : primePoint p hp ∈ V) :
    finCurveOpenRes.{u} hVU ≫ finCurveOpenEvalPrime.{u} p hp hV =
      finCurveOpenEvalPrime.{u} p hp (hVU hV) :=
  CommSAlgebraOver.hom_ext fun _ _ ↦ rfl

@[simp, grind =] theorem finCurveOpenEvalPrime_comp_aug {U : Set (PrimeSpectrum ℤ)} (p : ℕ)
    (hp : p.Prime) (hU : primePoint p hp ∈ U) :
    finCurveOpenEvalPrime.{u} p hp hU ≫ finPrimeStalkAug.{u} p = finCurveOpenToF12.{u} U :=
  CommSAlgebraOver.hom_ext fun _ s ↦ s.compat p hp hU

/-- Single-prime finitely-supported section supported at `p`, taking value `a` at `p`,
`aug_p(a)` as generic germ, and `ι_q(aug_p(a))` at every prime $q \neq p$. -/
def finCurveOpenSinglePrime (U : Set (PrimeSpectrum ℤ)) (p : ℕ) (hp : p.Prime) {k : ℕ}
    (a : (finPrimeStalkAlg.{u} p).toSAlgebra.obj k) : FinCurveSection.{u} U k where
  generic := (finPrimeStalkAug.{u} p).toHom.toHom.app k a
  atPrime q _ _ := by
    classical
    exact if hqp : q = p then hqp ▸ a else
      (finPrimeStalkAlg.{u} q).structureHom.toHom.app k
        ((finPrimeStalkAug.{u} p).toHom.toHom.app k a)
  compat q hq hU := by
    classical
    by_cases hqp : q = p
    · subst hqp; rw [dite_eq_left rfl]
    · rw [dite_eq_right hqp]; exact finPrimeStalkAug_structureHom_app q k _
  finite_support := by
    classical
    refine (Set.finite_singleton p).subset fun q ⟨_, _, hne⟩ ↦
      by_contra fun h ↦ hne (dite_eq_right h)

@[simp, grind =]
theorem finCurveOpenSinglePrime_generic (U : Set (PrimeSpectrum ℤ)) (p : ℕ) (hp : p.Prime)
    {k : ℕ} (a : (finPrimeStalkAlg.{u} p).toSAlgebra.obj k) :
    (finCurveOpenSinglePrime.{u} U p hp a).generic =
      (finPrimeStalkAug.{u} p).toHom.toHom.app k a := by rfl

@[simp, grind =]
theorem finCurveOpenSinglePrime_atPrime_self (U : Set (PrimeSpectrum ℤ)) (p : ℕ) (hp : p.Prime)
    (hU : primePoint p hp ∈ U) {k : ℕ} (a : (finPrimeStalkAlg.{u} p).toSAlgebra.obj k) :
    (finCurveOpenSinglePrime.{u} U p hp a).atPrime p hp hU = a := by
  classical exact dite_eq_left rfl

@[simp, grind =]
theorem finCurveOpenSinglePrime_atPrime_of_ne (U : Set (PrimeSpectrum ℤ)) (p : ℕ) (hp : p.Prime)
    {q : ℕ} (hq : q.Prime) (hqU : primePoint q hq ∈ U) (hne : q ≠ p) {k : ℕ}
    (a : (finPrimeStalkAlg.{u} p).toSAlgebra.obj k) :
    (finCurveOpenSinglePrime.{u} U p hp a).atPrime q hq hqU =
      (finPrimeStalkAlg.{u} q).structureHom.toHom.app k
        ((finPrimeStalkAug.{u} p).toHom.toHom.app k a) := by
  classical exact dite_eq_right hne

/-! ### 3. Structure presheaf and sheaf $\mathcal{O}_{\mathrm{fin}}$ on `PrimeSpectrum ℤ` -/

/-- Section algebra on Zariski opens of `PrimeSpectrum ℤ`: `finCurveOpenAlg U` for nonempty $U$,
and `f12TerminalAlg` for $\varnothing$. -/
def finCurveObj (U : Opens (TopCat.of (PrimeSpectrum ℤ))) :
    CommSAlgebraOver spmSAlgebraU.{u} := by
  classical
  exact if (U : Set (PrimeSpectrum ℤ)).Nonempty then finCurveOpenAlg.{u} U else f12TerminalAlg.{u}

theorem finCurveObj_of_nonempty {U : Opens (TopCat.of (PrimeSpectrum ℤ))}
    (hU : (U : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveObj.{u} U = finCurveOpenAlg.{u} U := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hU h

theorem finCurveObj_of_empty {U : Opens (TopCat.of (PrimeSpectrum ℤ))}
    (hU : ¬ (U : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveObj.{u} U = f12TerminalAlg.{u} := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hU

@[simp] theorem finCurveObj_bot : finCurveObj.{u} ⊥ = f12TerminalAlg.{u} :=
  finCurveObj_of_empty (by simp)

@[simp] theorem finCurveObj_top : finCurveObj.{u} ⊤ = finCurveOpenAlg.{u} Set.univ :=
  finCurveObj_of_nonempty ⟨botPoint, trivial⟩

private lemma eq_of_target_empty {A : CommSAlgebraOver spmSAlgebraU.{u}}
    {V : Opens (TopCat.of (PrimeSpectrum ℤ))} (hV : ¬ (V : Set (PrimeSpectrum ℤ)).Nonempty)
    (φ ψ : A ⟶ finCurveObj.{u} V) : φ = ψ := by
  have hsub := congrArg (· ≫ eqToHom (finCurveObj_of_empty hV).symm)
    ((eq_f12TerminalHom (φ ≫ eqToHom (finCurveObj_of_empty hV))).trans
      (eq_f12TerminalHom (ψ ≫ eqToHom (finCurveObj_of_empty hV))).symm)
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hsub

private lemma eqToHom_conj_comp {A B C A' B' C' : CommSAlgebraOver spmSAlgebraU.{u}}
    (hA : A' = A) (hB' : B = B') (hB : B' = B) (hC' : C = C') (f : A ⟶ B) (g : B ⟶ C) :
    (eqToHom hA ≫ f ≫ eqToHom hB') ≫ (eqToHom hB ≫ g ≫ eqToHom hC') =
      eqToHom hA ≫ (f ≫ g) ≫ eqToHom hC' := by subst hA hB hC'; simp

private lemma eqToHom_conj_left {A B A' B' C : CommSAlgebraOver spmSAlgebraU.{u}}
    (hA : A' = A) (hB' : B = B') (hB : B' = B) (f : A ⟶ B) (g : B ⟶ C) :
    (eqToHom hA ≫ f ≫ eqToHom hB') ≫ (eqToHom hB ≫ g) = eqToHom hA ≫ (f ≫ g) := by
  subst hA hB; simp

/-- Restriction morphism `finCurveObj U ⟶ finCurveObj V` for $V \le U$. -/
def finCurveMap {V U : Opens (TopCat.of (PrimeSpectrum ℤ))} (hVU : V ≤ U) :
    finCurveObj.{u} U ⟶ finCurveObj.{u} V := by
  classical
  exact if hV : (V : Set (PrimeSpectrum ℤ)).Nonempty then
    eqToHom (finCurveObj_of_nonempty (hV.mono (SetLike.coe_subset_coe.2 hVU))) ≫
      finCurveOpenRes.{u} (SetLike.coe_subset_coe.2 hVU) ≫
      eqToHom (finCurveObj_of_nonempty hV).symm
  else f12TerminalHom (finCurveObj.{u} U) ≫ eqToHom (finCurveObj_of_empty hV).symm

theorem finCurveMap_of_nonempty {V U : Opens (TopCat.of (PrimeSpectrum ℤ))} (hVU : V ≤ U)
    (hV : (V : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveMap.{u} hVU =
      eqToHom (finCurveObj_of_nonempty (hV.mono (SetLike.coe_subset_coe.2 hVU))) ≫
        finCurveOpenRes.{u} (SetLike.coe_subset_coe.2 hVU) ≫
        eqToHom (finCurveObj_of_nonempty hV).symm := by classical exact dite_eq_left hV

theorem finCurveMap_of_empty {V U : Opens (TopCat.of (PrimeSpectrum ℤ))} (hVU : V ≤ U)
    (hV : ¬ (V : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveMap.{u} hVU =
      f12TerminalHom (finCurveObj.{u} U) ≫ eqToHom (finCurveObj_of_empty hV).symm := by
  classical exact dite_eq_right hV

private theorem finCurveMap_id (U : Opens (TopCat.of (PrimeSpectrum ℤ))) :
    finCurveMap.{u} (le_refl U) = 𝟙 (finCurveObj.{u} U) := by
  by_cases hU : (U : Set (PrimeSpectrum ℤ)).Nonempty
  · rw [finCurveMap_of_nonempty (le_refl U) hU, finCurveOpenRes_id,
      Category.id_comp, eqToHom_trans, eqToHom_refl]
  · exact eq_of_target_empty hU _ _

private theorem finCurveMap_comp {W V U : Opens (TopCat.of (PrimeSpectrum ℤ))}
    (hWV : W ≤ V) (hVU : V ≤ U) :
    finCurveMap.{u} (hWV.trans hVU) = finCurveMap.{u} hVU ≫ finCurveMap.{u} hWV := by
  by_cases hW : (W : Set (PrimeSpectrum ℤ)).Nonempty
  · rw [finCurveMap_of_nonempty (hWV.trans hVU) hW,
      finCurveMap_of_nonempty hVU (hW.mono (SetLike.coe_subset_coe.2 hWV)),
      finCurveMap_of_nonempty hWV hW, eqToHom_conj_comp, ← finCurveOpenRes_comp]
  · exact eq_of_target_empty hW _ _

/-- Structure presheaf $\mathcal{O}_{\mathrm{fin}}$ of the finite absolute curve
$\mathscr{C}_{\mathrm{fin}} = (\mathrm{Spec}\,\mathbf{Z})_{\mathbf{F}_{1^2}}$ on
`PrimeSpectrum ℤ`. -/
def finCurvePresheaf :
    TopCat.Presheaf (CommSAlgebraOver spmSAlgebraU.{u}) (TopCat.of (PrimeSpectrum ℤ)) where
  obj U := finCurveObj.{u} U.unop
  map f := finCurveMap.{u} (leOfHom f.unop)
  map_id U := finCurveMap_id U.unop
  map_comp f g := finCurveMap_comp (leOfHom g.unop) (leOfHom f.unop)

@[simp] theorem finCurvePresheaf_obj_of_nonempty {U : Opens (TopCat.of (PrimeSpectrum ℤ))}
    (hU : (U : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurvePresheaf.{u}.obj (Opposite.op U) = finCurveOpenAlg.{u} U := finCurveObj_of_nonempty hU

@[simp] theorem finCurvePresheaf_obj_bot :
    finCurvePresheaf.{u}.obj (Opposite.op ⊥) = f12TerminalAlg.{u} := finCurveObj_bot

@[simp] theorem finCurvePresheaf_obj_top :
    finCurvePresheaf.{u}.obj (Opposite.op ⊤) = finCurveOpenAlg.{u} Set.univ := finCurveObj_top

theorem finCurvePresheaf_map_of_nonempty {V U : Opens (TopCat.of (PrimeSpectrum ℤ))} (f : V ⟶ U)
    (hV : (V : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurvePresheaf.{u}.map f.op =
      eqToHom (finCurvePresheaf_obj_of_nonempty
          (hV.mono (SetLike.coe_subset_coe.2 (leOfHom f)))) ≫
        finCurveOpenRes.{u} (SetLike.coe_subset_coe.2 (leOfHom f)) ≫
        eqToHom (finCurvePresheaf_obj_of_nonempty hV).symm :=
  finCurveMap_of_nonempty (leOfHom f) hV

private lemma botPoint_mem_of_nonempty {U : Opens (TopCat.of (PrimeSpectrum ℤ))}
    (hU : (U : Set (PrimeSpectrum ℤ)).Nonempty) : botPoint ∈ U :=
  ((isOpen_iff_empty_or_bot_and_finite_compl (U : Set (PrimeSpectrum ℤ))).1 U.isOpen).elim
    (fun h0 ↦ False.elim (Set.Nonempty.ne_empty hU h0)) And.left

private lemma finite_compl_of_nonempty {U : Opens (TopCat.of (PrimeSpectrum ℤ))}
    (hU : (U : Set (PrimeSpectrum ℤ)).Nonempty) : (Uᶜ : Set (PrimeSpectrum ℤ)).Finite :=
  ((isOpen_iff_empty_or_bot_and_finite_compl (U : Set (PrimeSpectrum ℤ))).1 U.isOpen).elim
    (fun h0 ↦ False.elim (Set.Nonempty.ne_empty hU h0)) And.right

private lemma finCurve_subsingleton_of_empty {U : Opens (TopCat.of (PrimeSpectrum ℤ))}
    (hU : ¬ (U : Set (PrimeSpectrum ℤ)).Nonempty) (k : ℕ) :
    Subsingleton ((finCurvePresheaf.{u}.obj (Opposite.op U)).toSAlgebra.obj k) := by
  have hsub : Subsingleton (f12TerminalAlg.{u}.toSAlgebra.obj k) := ⟨fun ⟨⟩ ⟨⟩ ↦ rfl⟩
  exact (congrArg (fun A : CommSAlgebraOver spmSAlgebraU.{u} ↦
    Subsingleton (A.toSAlgebra.obj k)) (finCurveObj_of_empty hU)).mpr hsub

private lemma app_eqToHom_cancel_fin {A B : CommSAlgebraOver spmSAlgebraU.{u}} (h : A = B)
    {k : ℕ} (a : A.toSAlgebra.obj k) :
    (eqToHom h.symm).toHom.toHom.app k ((eqToHom h).toHom.toHom.app k a) = a := by subst h; rfl

private lemma app_conj_eqToHom_fin {A B A' B' : CommSAlgebraOver spmSAlgebraU.{u}}
    (hA : A' = A) (hB : B' = B) (f : A ⟶ B) {k : ℕ} (x : A'.toSAlgebra.obj k) :
    (eqToHom hB).toHom.toHom.app k ((eqToHom hA ≫ f ≫ eqToHom hB.symm).toHom.toHom.app k x) =
      f.toHom.toHom.app k ((eqToHom hA).toHom.toHom.app k x) := by subst hA hB; rfl

/-- The structure presheaf `finCurvePresheaf` on `TopCat.of (PrimeSpectrum ℤ)` is a sheaf. -/
theorem isSheaf_finCurvePresheaf : TopCat.Presheaf.IsSheaf finCurvePresheaf.{u} := by
  refine CommSAlgebraOver.isSheaf_of_forall_isSheaf_type finCurvePresheaf.{u} fun k ↦ ?_
  intro U S hS x hx; rw [Opens.mem_grothendieckTopology] at hS
  by_cases hU : (U : Set (PrimeSpectrum ℤ)).Nonempty
  · obtain ⟨V₀, f₀, hf₀, hbotV₀⟩ := hS botPoint (botPoint_mem_of_nonempty hU)
    have hV₀ : (V₀ : Set (PrimeSpectrum ℤ)).Nonempty := ⟨botPoint, hbotV₀⟩
    let elemAt : ∀ {V : Opens (TopCat.of (PrimeSpectrum ℤ))}
        (_ : (V : Set (PrimeSpectrum ℤ)).Nonempty) (f : V ⟶ U),
        S f → FinCurveSection.{u} V k :=
      fun hV f hf ↦ (eqToHom (finCurvePresheaf_obj_of_nonempty hV)).toHom.toHom.app k (x f hf)
    have hcompat : ∀ {V₁ V₂ : Opens (TopCat.of (PrimeSpectrum ℤ))}
        (hV₁ : (V₁ : Set (PrimeSpectrum ℤ)).Nonempty)
        (hV₂ : (V₂ : Set (PrimeSpectrum ℤ)).Nonempty)
        (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) (hf₁ : S f₁) (hf₂ : S f₂),
        (finCurveOpenRes.{u} (SetLike.coe_subset_coe.2
            (inf_le_left : V₁ ⊓ V₂ ≤ V₁))).toHom.toHom.app k (elemAt hV₁ f₁ hf₁) =
          (finCurveOpenRes.{u} (SetLike.coe_subset_coe.2
            (inf_le_right : V₁ ⊓ V₂ ≤ V₂))).toHom.toHom.app k (elemAt hV₂ f₂ hf₂) := by
      intro V₁ V₂ hV₁ hV₂ f₁ f₂ hf₁ hf₂
      have hW : ((V₁ ⊓ V₂ : Opens _) : Set (PrimeSpectrum ℤ)).Nonempty :=
        ⟨botPoint, botPoint_mem_of_nonempty hV₁, botPoint_mem_of_nonempty hV₂⟩
      have hcomp := hx (homOfLE inf_le_left) (homOfLE inf_le_right) hf₁ hf₂ (Subsingleton.elim _ _)
      have happ₁ : (eqToHom (finCurvePresheaf_obj_of_nonempty hW)).toHom.toHom.app k
          ((finCurvePresheaf.{u}.map (homOfLE inf_le_left).op).toHom.toHom.app k (x f₁ hf₁)) =
          (finCurveOpenRes.{u} (SetLike.coe_subset_coe.2 (inf_le_left : V₁ ⊓ V₂ ≤
            V₁))).toHom.toHom.app
            k (elemAt hV₁ f₁ hf₁) := by
        rw [finCurvePresheaf_map_of_nonempty (homOfLE inf_le_left) hW]
        exact app_conj_eqToHom_fin (finCurvePresheaf_obj_of_nonempty hV₁)
          (finCurvePresheaf_obj_of_nonempty hW) _ (x f₁ hf₁)
      have happ₂ : (eqToHom (finCurvePresheaf_obj_of_nonempty hW)).toHom.toHom.app k
          ((finCurvePresheaf.{u}.map (homOfLE inf_le_right).op).toHom.toHom.app k (x f₂ hf₂)) =
          (finCurveOpenRes.{u} (SetLike.coe_subset_coe.2 (inf_le_right : V₁ ⊓ V₂ ≤
            V₂))).toHom.toHom.app
            k (elemAt hV₂ f₂ hf₂) := by
        rw [finCurvePresheaf_map_of_nonempty (homOfLE inf_le_right) hW]
        exact app_conj_eqToHom_fin (finCurvePresheaf_obj_of_nonempty hV₂)
          (finCurvePresheaf_obj_of_nonempty hW) _ (x f₂ hf₂)
      exact happ₁.symm.trans ((congrArg
        (fun z ↦ (eqToHom (finCurvePresheaf_obj_of_nonempty hW)).toHom.toHom.app k z)
        hcomp).trans happ₂)
    let Vp (p : ℕ) (hp : p.Prime) (hpU : primePoint p hp ∈ U) :=
      (hS (primePoint p hp) hpU).choose
    let fp {p : ℕ} {hp : p.Prime} (hpU : primePoint p hp ∈ U) : Vp p hp hpU ⟶ U :=
      (hS (primePoint p hp) hpU).choose_spec.choose
    let hfp {p : ℕ} {hp : p.Prime} (hpU : primePoint p hp ∈ U) : S (fp hpU) :=
      (hS (primePoint p hp) hpU).choose_spec.choose_spec.1
    let hpVp {p : ℕ} {hp : p.Prime} (hpU : primePoint p hp ∈ U) :
        primePoint p hp ∈ Vp p hp hpU := (hS (primePoint p hp) hpU).choose_spec.choose_spec.2
    let hV_ne {p : ℕ} {hp : p.Prime} (hpU : primePoint p hp ∈ U) :
        ((Vp p hp hpU : Opens _) : Set (PrimeSpectrum ℤ)).Nonempty := ⟨primePoint p hp, hpVp hpU⟩
    let s₀ : FinCurveSection.{u} V₀ k := elemAt hV₀ f₀ hf₀
    have hfin_compl : {p : ℕ | ∃ hp : p.Prime, primePoint p hp ∉ (V₀ : Set _)}.Finite := by
      let fP : {p : ℕ // p.Prime} ↪ PrimeSpectrum ℤ :=
        ⟨fun p ↦ primePoint p.1 p.2, fun p q h ↦ Subtype.ext ((primePoint_inj p.2 q.2).1 h)⟩
      exact (((finite_compl_of_nonempty hV₀).preimage_embedding fP).image Subtype.val).subset
        fun p ⟨hp, hp_not⟩ ↦ ⟨⟨p, hp⟩, hp_not, rfl⟩
    let tCore : FinCurveSection.{u} U k :=
      { generic := s₀.generic
        atPrime := fun p hp hpU ↦ (elemAt (hV_ne hpU) (fp hpU) (hfp hpU)).atPrime p hp (hpVp hpU)
        compat := fun p hp hpU ↦
          ((elemAt (hV_ne hpU) (fp hpU) (hfp hpU)).compat p hp (hpVp hpU)).trans
            (congrArg FinCurveSection.generic (hcompat (hV_ne hpU) hV₀ (fp hpU) f₀ _ _))
        finite_support := (hfin_compl.union s₀.finite_support).subset fun p ⟨hp, hpU, hne⟩ ↦ by
          by_cases hpV₀ : primePoint p hp ∈ V₀
          · right; refine ⟨hp, hpV₀, ?_⟩
            have heq := congrArg
              (fun z : FinCurveSection.{u} (↑(Vp p hp hpU ⊓ V₀)) k ↦
                z.atPrime p hp ⟨hpVp hpU, hpV₀⟩)
              (hcompat (hV_ne hpU) hV₀ (fp hpU) f₀ (hfp hpU) hf₀)
            change (elemAt (hV_ne hpU) (fp hpU) (hfp hpU)).atPrime p hp (hpVp hpU) =
              s₀.atPrime p hp hpV₀ at heq
            rwa [← heq]
          · exact Or.inl ⟨hp, hpV₀⟩ }
    let t : (finCurvePresheaf.{u}.obj (Opposite.op U)).toSAlgebra.obj k :=
      (eqToHom (finCurvePresheaf_obj_of_nonempty hU).symm).toHom.toHom.app k tCore
    have ht_cancel :
        (eqToHom (finCurvePresheaf_obj_of_nonempty hU)).toHom.toHom.app k t = tCore :=
      app_eqToHom_cancel_fin (finCurvePresheaf_obj_of_nonempty hU).symm tCore
    have hres_app : ∀ {V : Opens (TopCat.of (PrimeSpectrum ℤ))}
        (hV : (V : Set (PrimeSpectrum ℤ)).Nonempty) (f : V ⟶ U)
        (u : (finCurvePresheaf.{u}.obj (Opposite.op U)).toSAlgebra.obj k),
        (eqToHom (finCurvePresheaf_obj_of_nonempty hV)).toHom.toHom.app k
          ((finCurvePresheaf.{u}.map f.op).toHom.toHom.app k u) =
          (finCurveOpenRes.{u} (SetLike.coe_subset_coe.2 (leOfHom f))).toHom.toHom.app k
            ((eqToHom (finCurvePresheaf_obj_of_nonempty hU)).toHom.toHom.app k u) := by
      intro V hV f u; rw [finCurvePresheaf_map_of_nonempty f hV]
      exact app_conj_eqToHom_fin (finCurvePresheaf_obj_of_nonempty hU)
        (finCurvePresheaf_obj_of_nonempty hV) _ u
    have hamalg : ∀ {V : Opens (TopCat.of (PrimeSpectrum ℤ))} (f : V ⟶ U) (hf : S f),
        (finCurvePresheaf.{u}.map f.op).toHom.toHom.app k t = x f hf := by
      intro V f hf
      by_cases hV : (V : Set (PrimeSpectrum ℤ)).Nonempty
      · have hstep :
            (eqToHom (finCurvePresheaf_obj_of_nonempty hV)).toHom.toHom.app k
              ((finCurvePresheaf.{u}.map f.op).toHom.toHom.app k t) = elemAt hV f hf := by
          rw [hres_app hV f t, ht_cancel]
          refine FinCurveSection.ext ?_ fun p hp hpV ↦ ?_
          · have hg := congrArg FinCurveSection.generic (hcompat hV₀ hV f₀ f hf₀ hf)
            exact hg
          · have hp' := congrArg
              (fun z : FinCurveSection.{u} (↑(Vp p hp (leOfHom f hpV) ⊓ V)) k ↦
                z.atPrime p hp ⟨hpVp (leOfHom f hpV), hpV⟩)
              (hcompat (hV_ne (leOfHom f hpV)) hV (fp (leOfHom f hpV)) f
                (hfp (leOfHom f hpV)) hf)
            exact hp'
        have hstep' := congrArg
          (fun z ↦ (eqToHom (finCurvePresheaf_obj_of_nonempty hV).symm).toHom.toHom.app k z) hstep
        exact (app_eqToHom_cancel_fin (finCurvePresheaf_obj_of_nonempty hV) _).symm.trans
          (hstep'.trans (app_eqToHom_cancel_fin (finCurvePresheaf_obj_of_nonempty hV) (x f hf)))
      · exact (finCurve_subsingleton_of_empty hV k).elim _ _
    refine ⟨t, fun _ f hf ↦ hamalg f hf, fun s hs ↦ ?_⟩
    have hs_core : (eqToHom (finCurvePresheaf_obj_of_nonempty hU)).toHom.toHom.app k s = tCore := by
      refine FinCurveSection.ext ?_ fun p hp hpU ↦ ?_
      · have h0 := congrArg
          (fun z ↦ ((eqToHom (finCurvePresheaf_obj_of_nonempty hV₀)).toHom.toHom.app k z).generic)
          (hs f₀ hf₀)
        change ((eqToHom (finCurvePresheaf_obj_of_nonempty hV₀)).toHom.toHom.app k
            ((finCurvePresheaf.{u}.map f₀.op).toHom.toHom.app k s)).generic =
          (elemAt hV₀ f₀ hf₀).generic at h0
        rwa [hres_app hV₀ f₀ s] at h0
      · have hp_eq := congrArg
          (fun z ↦ ((eqToHom (finCurvePresheaf_obj_of_nonempty (hV_ne hpU))).toHom.toHom.app k
            z).atPrime p hp (hpVp hpU)) (hs (fp hpU) (hfp hpU))
        change ((eqToHom (finCurvePresheaf_obj_of_nonempty (hV_ne hpU))).toHom.toHom.app k
            ((finCurvePresheaf.{u}.map (fp hpU).op).toHom.toHom.app k s)).atPrime p hp
            (hpVp hpU) =
          (elemAt (hV_ne hpU) (fp hpU) (hfp hpU)).atPrime p hp (hpVp hpU) at hp_eq
        rwa [hres_app (hV_ne hpU) (fp hpU) s] at hp_eq
    have hback := congrArg
      (fun z ↦ (eqToHom (finCurvePresheaf_obj_of_nonempty hU).symm).toHom.toHom.app k z) hs_core
    exact (app_eqToHom_cancel_fin (finCurvePresheaf_obj_of_nonempty hU) s).symm.trans hback
  · refine ⟨(eqToHom (finCurveObj_of_empty hU).symm).toHom.toHom.app k PUnit.unit,
      fun V f _ ↦ ?_, fun _ _ ↦ (finCurve_subsingleton_of_empty hU k).elim _ _⟩
    exact (finCurve_subsingleton_of_empty
      (fun hVne ↦ hU (hVne.mono (SetLike.coe_subset_coe.2 (leOfHom f)))) k).elim _ _

/-- The finite absolute curve structure sheaf $\mathcal{O}_{\mathrm{fin}}$ on
`TopCat.of (PrimeSpectrum ℤ)` in `CommSAlgebraOver spmSAlgebraU`. -/
def finCurveSheaf :
    TopCat.Sheaf (CommSAlgebraOver spmSAlgebraU.{u}) (TopCat.of (PrimeSpectrum ℤ)) :=
  ⟨finCurvePresheaf.{u}, isSheaf_finCurvePresheaf.{u}⟩

@[simp] theorem finCurveSheaf_obj_of_nonempty {U : Opens (TopCat.of (PrimeSpectrum ℤ))}
    (hU : (U : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveSheaf.{u}.obj.obj (Opposite.op U) = finCurveOpenAlg.{u} U := finCurveObj_of_nonempty hU

@[simp] theorem finCurveSheaf_obj_bot :
    finCurveSheaf.{u}.obj.obj (Opposite.op ⊥) = f12TerminalAlg.{u} := finCurveObj_bot

@[simp] theorem finCurveSheaf_obj_top :
    finCurveSheaf.{u}.obj.obj (Opposite.op ⊤) = finCurveOpenAlg.{u} Set.univ := finCurveObj_top

theorem finCurveSheaf_map_of_nonempty {V U : Opens (TopCat.of (PrimeSpectrum ℤ))} (f : V ⟶ U)
    (hV : (V : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveSheaf.{u}.obj.map f.op =
      eqToHom (finCurveSheaf_obj_of_nonempty
          (hV.mono (SetLike.coe_subset_coe.2 (leOfHom f)))) ≫
        finCurveOpenRes.{u} (SetLike.coe_subset_coe.2 (leOfHom f)) ≫
        eqToHom (finCurveSheaf_obj_of_nonempty hV).symm :=
  finCurvePresheaf_map_of_nonempty f hV

/-- Generic-point specialization $\mathcal{O}_{\mathrm{fin}}(U) \longrightarrow \mathbf{F}_{1^2}$
on every nonempty Zariski open $U \subseteq \mathrm{Spec}\,\mathbf{Z}$ ($s \mapsto s_\eta$). -/
def finCurveToF12 (U : Opens (TopCat.of (PrimeSpectrum ℤ)))
    (hU : (U : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveSheaf.{u}.obj.obj (Opposite.op U) ⟶ f12Base.{u} :=
  eqToHom (finCurveSheaf_obj_of_nonempty hU) ≫ finCurveOpenToF12.{u} U

@[simp, grind =] theorem finCurveSheaf_map_comp_finCurveToF12
    {V U : Opens (TopCat.of (PrimeSpectrum ℤ))} (f : V ⟶ U)
    (hV : (V : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveSheaf.{u}.obj.map f.op ≫ finCurveToF12.{u} V hV =
      finCurveToF12.{u} U (hV.mono (SetLike.coe_subset_coe.2 (leOfHom f))) := by
  dsimp only [finCurveToF12]
  change finCurveMap.{u} (leOfHom f) ≫
      (eqToHom (finCurveObj_of_nonempty hV) ≫ finCurveOpenToF12.{u} V) =
    eqToHom (finCurveObj_of_nonempty (hV.mono (SetLike.coe_subset_coe.2 (leOfHom f)))) ≫
      finCurveOpenToF12.{u} U
  rw [finCurveMap_of_nonempty (leOfHom f) hV, eqToHom_conj_left, finCurveOpenRes_comp_toF12]

/-- Prime stalk evaluation $\mathcal{O}_{\mathrm{fin}}(U) \longrightarrow
\mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$ for $(p) \in U$. -/
def finCurveEvalPrime (U : Opens (TopCat.of (PrimeSpectrum ℤ))) (p : ℕ) (hp : p.Prime)
    (hU : primePoint p hp ∈ U) :
    finCurveSheaf.{u}.obj.obj (Opposite.op U) ⟶ finPrimeStalkAlg.{u} p :=
  eqToHom (finCurveSheaf_obj_of_nonempty ⟨primePoint p hp, hU⟩) ≫ finCurveOpenEvalPrime.{u} p hp hU

@[simp, grind =] theorem finCurveSheaf_map_comp_evalPrime
    {V U : Opens (TopCat.of (PrimeSpectrum ℤ))} (f : V ⟶ U) (p : ℕ) (hp : p.Prime)
    (hV : primePoint p hp ∈ V) :
    finCurveSheaf.{u}.obj.map f.op ≫ finCurveEvalPrime.{u} V p hp hV =
      finCurveEvalPrime.{u} U p hp (leOfHom f hV) := by
  dsimp only [finCurveEvalPrime]
  have hVne : (V : Set (PrimeSpectrum ℤ)).Nonempty := ⟨primePoint p hp, hV⟩
  change finCurveMap.{u} (leOfHom f) ≫
      (eqToHom (finCurveObj_of_nonempty hVne) ≫ finCurveOpenEvalPrime.{u} p hp hV) =
    eqToHom (finCurveObj_of_nonempty ⟨primePoint p hp, leOfHom f hV⟩) ≫
      finCurveOpenEvalPrime.{u} p hp (leOfHom f hV)
  rw [finCurveMap_of_nonempty (leOfHom f) hVne, eqToHom_conj_left, finCurveOpenRes_comp_evalPrime]

@[simp, grind =] theorem finCurveEvalPrime_comp_aug (U : Opens (TopCat.of (PrimeSpectrum ℤ)))
    (p : ℕ) (hp : p.Prime) (hU : primePoint p hp ∈ U) :
    finCurveEvalPrime.{u} U p hp hU ≫ finPrimeStalkAug.{u} p =
      finCurveToF12.{u} U ⟨primePoint p hp, hU⟩ := by
  dsimp only [finCurveEvalPrime, finCurveToF12]
  rw [Category.assoc, finCurveOpenEvalPrime_comp_aug]

/-! ### 4. Explicit filtered-colimit stalk isomorphisms at $\eta_{\mathrm{fin}}$ and $(p)$ -/

private lemma isFiltered_op_openNhds {X : TopCat.{0}} (x : X) :
    IsFiltered (OpenNhds x)ᵒᵖ where
  cocone_objs U V :=
    ⟨Opposite.op (U.unop ⊓ V.unop), (OpenNhds.infLELeft U.unop V.unop).op,
      (OpenNhds.infLERight U.unop V.unop).op, trivial⟩
  cocone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := ⟨Opposite.op ⊤⟩

private noncomputable def isColimit_of_forall_type_small
    {J : Type 0} [Category.{0} J] [IsFiltered J]
    (D : J ⥤ CommSAlgebraOver spmSAlgebraU.{u}) (c : Limits.Cocone D)
    (hc : ∀ k : ℕ,
      Limits.IsColimit ((CommSAlgebraOver.levelFunctor spmSAlgebraU.{u} k).mapCocone c)) :
    Limits.IsColimit c := by
  let e : J ≌ AsSmall.{u} J := AsSmall.equiv
  have : IsFiltered (AsSmall.{u} J) := IsFiltered.of_equivalence e
  refine Limits.IsColimit.ofWhiskerEquivalence e.symm ?_
  exact CommSAlgebraOver.isColimitOfIsFilteredForallType (e.symm.functor ⋙ D)
    (c.whisker e.symm.functor) fun k ↦ (hc k).whiskerEquivalence e.symm

private lemma finCurve_eq_on_shrink {x₀ : PrimeSpectrum ℤ}
    (U : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀) {k : ℕ}
    (x y : (finCurveSheaf.{u}.obj.obj (Opposite.op U.1)).toSAlgebra.obj k)
    (hgen : ((eqToHom (finCurveSheaf_obj_of_nonempty ⟨x₀, U.2⟩)).toHom.toHom.app k x).generic =
      ((eqToHom (finCurveSheaf_obj_of_nonempty ⟨x₀, U.2⟩)).toHom.toHom.app k y).generic)
    (hx₀ : ∀ (p : ℕ) (hp : p.Prime) (hx₀p : x₀ = primePoint p hp),
      ((eqToHom (finCurveSheaf_obj_of_nonempty ⟨x₀, U.2⟩)).toHom.toHom.app k x).atPrime p hp
          (hx₀p ▸ U.2) =
        ((eqToHom (finCurveSheaf_obj_of_nonempty ⟨x₀, U.2⟩)).toHom.toHom.app k y).atPrime p hp
          (hx₀p ▸ U.2)) :
    ∃ (V : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀)
      (f : (Opposite.op U : (OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀)ᵒᵖ) ⟶
        Opposite.op V),
      (finCurveSheaf.{u}.obj.map
        ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) x₀).op.map f)).toHom.toHom.app
          k x =
        (finCurveSheaf.{u}.obj.map
          ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) x₀).op.map f)).toHom.toHom.app
            k y := by
  have hU_ne : (U.1 : Set (PrimeSpectrum ℤ)).Nonempty := ⟨x₀, U.2⟩
  let x' := (eqToHom (finCurveSheaf_obj_of_nonempty hU_ne)).toHom.toHom.app k x
  let y' := (eqToHom (finCurveSheaf_obj_of_nonempty hU_ne)).toHom.toHom.app k y
  let S : Set ℕ :=
    {p | ∃ (hp : p.Prime) (hU : primePoint p hp ∈ U.1),
      x'.atPrime p hp hU ≠ (finPrimeStalkAlg.{u} p).structureHom.toHom.app k x'.generic} ∪
    {p | ∃ (hp : p.Prime) (hU : primePoint p hp ∈ U.1),
      y'.atPrime p hp hU ≠ (finPrimeStalkAlg.{u} p).structureHom.toHom.app k y'.generic}
  have hS_fin : S.Finite := x'.finite_support.union y'.finite_support
  let B : Set (PrimeSpectrum ℤ) :=
    Set.range fun q : {q : ℕ // ∃ hq : q.Prime, q ∈ S ∧ primePoint q hq ≠ x₀} ↦
      primePoint q.1 q.2.choose
  have hB_open : IsOpen (Bᶜ : Set (PrimeSpectrum ℤ)) := by
    have : Finite S := hS_fin.to_subtype
    have : Finite {q : ℕ // ∃ hq : q.Prime, q ∈ S ∧ primePoint q hq ≠ x₀} :=
      Finite.of_injective (fun q ↦ (⟨q.1, q.2.choose_spec.1⟩ : S)) fun _ _ h ↦
        Subtype.ext (congrArg (fun z : S ↦ z.1) h)
    rw [isOpen_iff_empty_or_bot_and_finite_compl]; right
    refine ⟨fun ⟨q, hq⟩ ↦ primePoint_ne_bot q.1 q.2.choose hq, ?_⟩
    rw [compl_compl]; exact Set.finite_range _
  have hx₀B : x₀ ∈ (Bᶜ : Set (PrimeSpectrum ℤ)) := fun ⟨q, hq⟩ ↦ q.2.choose_spec.2 hq
  let V : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) x₀ := ⟨U.1 ⊓ ⟨Bᶜ, hB_open⟩, ⟨U.2, hx₀B⟩⟩
  have hVU : V ≤ U := (inf_le_left : U.1 ⊓ ⟨Bᶜ, hB_open⟩ ≤ U.1)
  refine ⟨V, (homOfLE hVU).op, ?_⟩
  have hV_ne : (V.1 : Set (PrimeSpectrum ℤ)).Nonempty := ⟨x₀, V.2⟩
  let fVU : V.1 ⟶ U.1 :=
    (OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) x₀).map (homOfLE hVU)
  have hstep : (eqToHom (finCurveSheaf_obj_of_nonempty hV_ne)).toHom.toHom.app k
      ((finCurveSheaf.{u}.obj.map ((OpenNhds.inclusion
        (X := TopCat.of (PrimeSpectrum ℤ)) x₀).op.map (homOfLE hVU).op)).toHom.toHom.app k x) =
      (eqToHom (finCurveSheaf_obj_of_nonempty hV_ne)).toHom.toHom.app k
        ((finCurveSheaf.{u}.obj.map ((OpenNhds.inclusion
          (X := TopCat.of (PrimeSpectrum ℤ)) x₀).op.map (homOfLE hVU).op)).toHom.toHom.app k y)
            := by
    change (eqToHom (finCurveSheaf_obj_of_nonempty hV_ne)).toHom.toHom.app k
        ((finCurveSheaf.{u}.obj.map fVU.op).toHom.toHom.app k x) =
      (eqToHom (finCurveSheaf_obj_of_nonempty hV_ne)).toHom.toHom.app k
        ((finCurveSheaf.{u}.obj.map fVU.op).toHom.toHom.app k y)
    rw [finCurveSheaf_map_of_nonempty fVU hV_ne,
      app_conj_eqToHom_fin (finCurveSheaf_obj_of_nonempty hU_ne)
        (finCurveSheaf_obj_of_nonempty hV_ne),
      app_conj_eqToHom_fin (finCurveSheaf_obj_of_nonempty hU_ne)
        (finCurveSheaf_obj_of_nonempty hV_ne)]
    refine FinCurveSection.ext hgen fun p hp hpV ↦ ?_
    by_cases hpx₀ : x₀ = primePoint p hp
    · exact hx₀ p hp hpx₀
    · have hp_notB : primePoint p hp ∉ B := hpV.2
      have hne0 : primePoint p hp ≠ x₀ := Ne.symm hpx₀
      have hpx : x'.atPrime p hp (hVU hpV) =
          (finPrimeStalkAlg.{u} p).structureHom.toHom.app k x'.generic := by
        by_contra hne; exact hp_notB ⟨⟨p, hp, Or.inl ⟨hp, hVU hpV, hne⟩, hne0⟩, rfl⟩
      have hpy : y'.atPrime p hp (hVU hpV) =
          (finPrimeStalkAlg.{u} p).structureHom.toHom.app k y'.generic := by
        by_contra hne; exact hp_notB ⟨⟨p, hp, Or.inr ⟨hp, hVU hpV, hne⟩, hne0⟩, rfl⟩
      exact hpx.trans (by rw [hgen, ← hpy]; rfl)
  have hback := congrArg
    (fun z ↦ (eqToHom (finCurveSheaf_obj_of_nonempty hV_ne).symm).toHom.toHom.app k z) hstep
  exact (app_eqToHom_cancel_fin (finCurveSheaf_obj_of_nonempty hV_ne) _).symm.trans
    (hback.trans (app_eqToHom_cancel_fin (finCurveSheaf_obj_of_nonempty hV_ne) _))

/-- Generic stalk cocone over `(OpenNhds botPoint).op ⋙ finCurveSheaf.obj` with apex
`f12Base`. -/
@[expose] def finCurveGenericStalkCocone :
    Limits.Cocone
      ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) botPoint).op ⋙
        finCurveSheaf.{u}.obj) where
  pt := f12Base.{u}
  ι :=
    { app := fun U ↦ finCurveToF12.{u} U.unop.1 ⟨botPoint, U.unop.2⟩
      naturality := fun _ V f ↦
        (finCurveSheaf_map_comp_finCurveToF12
          ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) botPoint).map f.unop)
          ⟨botPoint, V.unop.2⟩).trans (Category.comp_id _).symm }

@[simp] theorem finCurveGenericStalkCocone_pt :
    finCurveGenericStalkCocone.{u}.pt = f12Base.{u} := by rfl

@[simp, grind =] theorem finCurveGenericStalkCocone_ι_app
    (U : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) botPoint) :
    finCurveGenericStalkCocone.{u}.ι.app (Opposite.op U) =
      finCurveToF12.{u} U.1 ⟨botPoint, U.2⟩ := by rfl

/-- `finCurveGenericStalkCocone` is a colimit cocone, showing the generic stalk of
`finCurveSheaf` at `botPoint` is canonically `f12Base` (`CC.tex:1058`). -/
def isColimitFinCurveGenericStalkCocone : Limits.IsColimit finCurveGenericStalkCocone.{u} := by
  have : IsFiltered (OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) botPoint)ᵒᵖ :=
    isFiltered_op_openNhds (X := TopCat.of (PrimeSpectrum ℤ)) botPoint
  refine isColimit_of_forall_type_small _ finCurveGenericStalkCocone.{u} fun k ↦ ?_
  refine Limits.Types.FilteredColimit.isColimitOf' _
    ((CommSAlgebraOver.levelFunctor spmSAlgebraU.{u} k).mapCocone finCurveGenericStalkCocone.{u})
    ?_ ?_
  · intro w
    refine ⟨Opposite.op ⊤,
      (finCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).structureHom.toHom.app k w, ?_⟩
    exact congrArg (fun ψ : spmSAlgebraU.{u} ⟶ f12Base.{u}.toSAlgebra ↦ ψ.toHom.app k w)
      (finCurveToF12.{u} ⊤ ⟨botPoint, trivial⟩).map_structure.symm
  · intro U x y hxy
    obtain ⟨V, f, hf⟩ := finCurve_eq_on_shrink U.unop x y hxy
      fun p hp hbot ↦ False.elim ((primePoint_ne_bot p hp) hbot.symm)
    exact ⟨Opposite.op V, f, hf⟩

/-- Scoped `HasColimit` instance for the generic stalk diagram at `botPoint`. -/
scoped instance instHasColimitFinCurveGenericStalk :
    Limits.HasColimit ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) botPoint).op ⋙
      finCurveSheaf.{u}.obj) :=
  ⟨⟨finCurveGenericStalkCocone.{u}, isColimitFinCurveGenericStalkCocone.{u}⟩⟩

/-- Canonical isomorphism identifying the filtered-colimit stalk of `finCurveSheaf` at
`botPoint` ($\eta_{\mathrm{fin}}$) with `f12Base` ($\mathbf{F}_{1^2}$, `CC.tex:1058`). -/
def finCurveGenericStalkIsoF12 :
    Limits.colimit ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) botPoint).op ⋙
      finCurveSheaf.{u}.obj) ≅ f12Base.{u} :=
  (Limits.colimit.isColimit _).coconePointUniqueUpToIso isColimitFinCurveGenericStalkCocone.{u}

@[simp, grind =] theorem finCurveGenericStalkIsoF12_ι_hom
    (U : Opens (TopCat.of (PrimeSpectrum ℤ))) (hU : botPoint ∈ U) :
    Limits.colimit.ι ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) botPoint).op ⋙
        finCurveSheaf.{u}.obj) (Opposite.op ⟨U, hU⟩) ≫ finCurveGenericStalkIsoF12.{u}.hom =
      finCurveToF12.{u} U ⟨botPoint, hU⟩ :=
  (Limits.colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
    isColimitFinCurveGenericStalkCocone.{u} (Opposite.op ⟨U, hU⟩)

/-- Prime stalk cocone over `(OpenNhds (primePoint p hp)).op ⋙ finCurveSheaf.obj` with apex
`finPrimeStalkAlg p`. -/
@[expose] def finCurvePrimeStalkCocone (p : ℕ) (hp : p.Prime) :
    Limits.Cocone
      ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)).op ⋙
        finCurveSheaf.{u}.obj) where
  pt := finPrimeStalkAlg.{u} p
  ι :=
    { app := fun U ↦ finCurveEvalPrime.{u} U.unop.1 p hp U.unop.2
      naturality := fun _ V f ↦
        (finCurveSheaf_map_comp_evalPrime
          ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)).map f.unop)
          p hp V.unop.2).trans (Category.comp_id _).symm }

@[simp] theorem finCurvePrimeStalkCocone_pt (p : ℕ) (hp : p.Prime) :
    (finCurvePrimeStalkCocone.{u} p hp).pt = finPrimeStalkAlg.{u} p := by rfl

@[simp, grind =] theorem finCurvePrimeStalkCocone_ι_app (p : ℕ) (hp : p.Prime)
    (U : OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)) :
    (finCurvePrimeStalkCocone.{u} p hp).ι.app (Opposite.op U) =
      finCurveEvalPrime.{u} U.1 p hp U.2 := by rfl

/-- `finCurvePrimeStalkCocone p hp` is a colimit cocone, showing the stalk of `finCurveSheaf` at
$(p)$ is canonically $\mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$ (`CC.tex:160-216`). -/
def isColimitFinCurvePrimeStalkCocone (p : ℕ) (hp : p.Prime) :
    Limits.IsColimit (finCurvePrimeStalkCocone.{u} p hp) := by
  have : IsFiltered (OpenNhds (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp))ᵒᵖ :=
    isFiltered_op_openNhds (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)
  refine isColimit_of_forall_type_small _ (finCurvePrimeStalkCocone.{u} p hp) fun k ↦ ?_
  refine Limits.Types.FilteredColimit.isColimitOf' _
    ((CommSAlgebraOver.levelFunctor spmSAlgebraU.{u} k).mapCocone
      (finCurvePrimeStalkCocone.{u} p hp)) ?_ ?_
  · intro a
    let sTop : (finCurveSheaf.{u}.obj.obj (Opposite.op ⊤)).toSAlgebra.obj k :=
      (eqToHom (finCurveSheaf_obj_top.{u}).symm).toHom.toHom.app k
        (finCurveOpenSinglePrime.{u} Set.univ p hp a)
    refine ⟨Opposite.op ⊤, sTop, ?_⟩; symm
    have hsTop :
        (eqToHom finCurveSheaf_obj_top.{u}).toHom.toHom.app k sTop =
          finCurveOpenSinglePrime.{u} Set.univ p hp a :=
      app_eqToHom_cancel_fin finCurveSheaf_obj_top.{u}.symm
        (finCurveOpenSinglePrime.{u} Set.univ p hp a)
    change (finCurveOpenEvalPrime.{u} p hp (Set.mem_univ _)).toHom.toHom.app k
        ((eqToHom finCurveSheaf_obj_top.{u}).toHom.toHom.app k sTop) = a
    rw [hsTop]
    exact finCurveOpenSinglePrime_atPrime_self Set.univ p hp (Set.mem_univ _) a
  · intro U x y hxy
    let x' := (eqToHom (finCurveSheaf_obj_of_nonempty ⟨primePoint p hp, U.unop.2⟩)).toHom.toHom.app
      k x
    let y' := (eqToHom (finCurveSheaf_obj_of_nonempty ⟨primePoint p hp, U.unop.2⟩)).toHom.toHom.app
      k y
    have hprime : x'.atPrime p hp U.unop.2 = y'.atPrime p hp U.unop.2 := hxy
    have hgen : x'.generic = y'.generic :=
      (x'.compat p hp U.unop.2).symm.trans
        ((congrArg ((finPrimeStalkAug.{u} p).toHom.toHom.app k) hprime).trans
          (y'.compat p hp U.unop.2))
    obtain ⟨V, f, hf⟩ := finCurve_eq_on_shrink U.unop x y hgen fun q hq hqp ↦ by
      have hqp_nat : q = p := ((primePoint_inj hp hq).1 hqp).symm
      subst hqp_nat; exact hprime
    exact ⟨Opposite.op V, f, hf⟩

/-- Scoped `HasColimit` instance for the prime stalk diagram at `primePoint p hp`. -/
scoped instance instHasColimitFinCurvePrimeStalk (p : ℕ) (hp : p.Prime) :
    Limits.HasColimit
      ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)).op ⋙
        finCurveSheaf.{u}.obj) :=
  ⟨⟨finCurvePrimeStalkCocone.{u} p hp, isColimitFinCurvePrimeStalkCocone.{u} p hp⟩⟩

/-- Canonical isomorphism identifying the filtered-colimit stalk of `finCurveSheaf` at
`primePoint p hp` with `finPrimeStalkAlg p`
($\mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$, `CC.tex:160-216`). -/
def finCurvePrimeStalkIso (p : ℕ) (hp : p.Prime) :
    Limits.colimit ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)).op ⋙
      finCurveSheaf.{u}.obj) ≅ finPrimeStalkAlg.{u} p :=
  (Limits.colimit.isColimit _).coconePointUniqueUpToIso
    (isColimitFinCurvePrimeStalkCocone.{u} p hp)

@[simp, grind =] theorem finCurvePrimeStalkIso_ι_hom (p : ℕ) (hp : p.Prime)
    (U : Opens (TopCat.of (PrimeSpectrum ℤ))) (hU : primePoint p hp ∈ U) :
    Limits.colimit.ι
        ((OpenNhds.inclusion (X := TopCat.of (PrimeSpectrum ℤ)) (primePoint p hp)).op ⋙
          finCurveSheaf.{u}.obj) (Opposite.op ⟨U, hU⟩) ≫ (finCurvePrimeStalkIso.{u} p hp).hom =
      finCurveEvalPrime.{u} U p hp hU :=
  (Limits.colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
    (isColimitFinCurvePrimeStalkCocone.{u} p hp) (Opposite.op ⟨U, hU⟩)

/-! ### 5. Odd Frobenius sheaf endomorphisms and fixed-point rigidity -/

/-- Odd Frobenius endomorphism on `finCurveOpenAlg U` for odd $n$. -/
def finCurveOpenFrob (U : Set (PrimeSpectrum ℤ)) (n : ℕ) (hn : Odd n) :
    finCurveOpenAlg.{u} U ⟶ finCurveOpenAlg.{u} U :=
  CommSAlgebraOver.homMk
    { toHom := SModule.homMk
        (fun k s ↦
          { generic := s.generic
            atPrime := fun p hp hpU ↦
              (spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn).toHom.toHom.app k
                (s.atPrime p hp hpU)
            compat := fun p hp hpU ↦
              (congrArg (fun ψ : finPrimeStalkAlg.{u} p ⟶ f12Base.{u} ↦
                ψ.toHom.toHom.app k (s.atPrime p hp hpU))
                (finPrimeStalkFrob_comp_aug p n hn)).trans (s.compat p hp hpU)
            finite_support := s.finite_support.subset fun p ⟨hp, hpU, hne⟩ ↦ ⟨hp, hpU, fun heq ↦
              hne (by
                have hst := congrArg (fun ψ : spmSAlgebraU.{u} ⟶
                    (finPrimeStalkAlg.{u} p).toSAlgebra ↦ ψ.toHom.app k s.generic)
                  (spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn).map_structure
                rw [heq]; exact hst)⟩ })
        (fun k ↦ FinCurveSection.ext rfl fun p _ _ ↦
          SModule.app_zero (spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn).toHom.toHom k)
        (fun f s ↦ FinCurveSection.ext rfl fun p hp hpU ↦ SModule.naturality
          (spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn).toHom.toHom f (s.atPrime p hp hpU))
      map_one := FinCurveSection.ext rfl fun p _ _ ↦
        (spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn).toHom.map_one
      map_mul := fun s t ↦ FinCurveSection.ext rfl fun p hp hpU ↦
        (spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn).toHom.map_mul
          (s.atPrime p hp hpU) (t.atPrime p hp hpU) }
    (SAlgebra.hom_ext fun k w ↦ FinCurveSection.ext rfl fun p _ _ ↦ congrArg
      (fun ψ : spmSAlgebraU.{u} ⟶ (finPrimeStalkAlg.{u} p).toSAlgebra ↦ ψ.toHom.app k w)
      (spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn).map_structure)

private lemma finCurveOpenFrob_one (U : Set (PrimeSpectrum ℤ)) :
    finCurveOpenFrob.{u} U 1 odd_one = 𝟙 (finCurveOpenAlg.{u} U) :=
  CommSAlgebraOver.hom_ext fun k s ↦ FinCurveSection.ext rfl fun p hp hpU ↦ by
    change (spmSphericalFrobenius (FinPrimeMonoid.{u} p) 1 odd_one).toHom.toHom.app k
        (s.atPrime p hp hpU) = s.atPrime p hp hpU
    rw [spmSphericalFrobenius_one]; rfl

private lemma finCurveOpenFrob_mul (U : Set (PrimeSpectrum ℤ)) {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    finCurveOpenFrob.{u} U (m * n) (hm.mul hn) =
      finCurveOpenFrob.{u} U m hm ≫ finCurveOpenFrob.{u} U n hn :=
  CommSAlgebraOver.hom_ext fun k s ↦ FinCurveSection.ext rfl fun p hp hpU ↦ by
    change (spmSphericalFrobenius (FinPrimeMonoid.{u} p) (m * n) (hm.mul hn)).toHom.toHom.app k
        (s.atPrime p hp hpU) =
      (spmSphericalFrobenius (FinPrimeMonoid.{u} p) m hm ≫
        spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn).toHom.toHom.app k (s.atPrime p hp hpU)
    rw [spmSphericalFrobenius_mul]

private lemma finCurveOpenFrob_naturality {V U : Set (PrimeSpectrum ℤ)} (hVU : V ⊆ U) (n : ℕ)
    (hn : Odd n) : finCurveOpenFrob.{u} U n hn ≫ finCurveOpenRes.{u} hVU =
      finCurveOpenRes.{u} hVU ≫ finCurveOpenFrob.{u} V n hn :=
  CommSAlgebraOver.hom_ext fun _ _ ↦ FinCurveSection.ext rfl fun _ _ _ ↦ rfl

private lemma finCurveOpenFrob_comp_toF12 (U : Set (PrimeSpectrum ℤ)) (n : ℕ) (hn : Odd n) :
    finCurveOpenFrob.{u} U n hn ≫ finCurveOpenToF12.{u} U = finCurveOpenToF12.{u} U :=
  CommSAlgebraOver.hom_ext fun _ _ ↦ rfl

private lemma finCurveOpenFrob_comp_evalPrime {U : Set (PrimeSpectrum ℤ)} (p : ℕ) (hp : p.Prime)
    (hU : primePoint p hp ∈ U) (n : ℕ) (hn : Odd n) :
    finCurveOpenFrob.{u} U n hn ≫ finCurveOpenEvalPrime.{u} p hp hU =
      finCurveOpenEvalPrime.{u} p hp hU ≫ spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn :=
  CommSAlgebraOver.hom_ext fun _ _ ↦ rfl

/-- Odd Frobenius endomorphism on sections of `finCurveSheaf` over $U$ for odd $n$. -/
def finCurveFrobenius (n : ℕ) (hn : Odd n) (U : Opens (TopCat.of (PrimeSpectrum ℤ))) :
    finCurveSheaf.{u}.obj.obj (Opposite.op U) ⟶ finCurveSheaf.{u}.obj.obj (Opposite.op U) := by
  classical
  exact if hU : (U : Set (PrimeSpectrum ℤ)).Nonempty then
    eqToHom (finCurveSheaf_obj_of_nonempty hU) ≫ finCurveOpenFrob.{u} U n hn ≫
      eqToHom (finCurveSheaf_obj_of_nonempty hU).symm
  else 𝟙 (finCurveSheaf.{u}.obj.obj (Opposite.op U))

theorem finCurveFrobenius_of_nonempty (n : ℕ) (hn : Odd n)
    {U : Opens (TopCat.of (PrimeSpectrum ℤ))} (hU : (U : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveFrobenius.{u} n hn U =
      eqToHom (finCurveSheaf_obj_of_nonempty hU) ≫ finCurveOpenFrob.{u} U n hn ≫
        eqToHom (finCurveSheaf_obj_of_nonempty hU).symm := by
  classical exact dite_eq_left hU

theorem finCurveFrobenius_of_empty (n : ℕ) (hn : Odd n)
    {U : Opens (TopCat.of (PrimeSpectrum ℤ))} (hU : ¬ (U : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveFrobenius.{u} n hn U = 𝟙 (finCurveSheaf.{u}.obj.obj (Opposite.op U)) := by
  classical exact dite_eq_right hU

@[simp, grind =]
theorem finCurveFrobenius_one (U : Opens (TopCat.of (PrimeSpectrum ℤ))) :
    finCurveFrobenius.{u} 1 odd_one U = 𝟙 (finCurveSheaf.{u}.obj.obj (Opposite.op U)) := by
  by_cases hU : (U : Set (PrimeSpectrum ℤ)).Nonempty
  · rw [finCurveFrobenius_of_nonempty 1 odd_one hU, finCurveOpenFrob_one,
      Category.id_comp, eqToHom_trans, eqToHom_refl]
  · exact finCurveFrobenius_of_empty 1 odd_one hU

@[simp, grind =]
theorem finCurveFrobenius_mul {m n : ℕ} (hm : Odd m) (hn : Odd n)
    (U : Opens (TopCat.of (PrimeSpectrum ℤ))) :
    finCurveFrobenius.{u} (m * n) (hm.mul hn) U =
      finCurveFrobenius.{u} m hm U ≫ finCurveFrobenius.{u} n hn U := by
  by_cases hU : (U : Set (PrimeSpectrum ℤ)).Nonempty
  · rw [finCurveFrobenius_of_nonempty (m * n) (hm.mul hn) hU,
      finCurveFrobenius_of_nonempty m hm hU, finCurveFrobenius_of_nonempty n hn hU,
      eqToHom_conj_comp, ← finCurveOpenFrob_mul]
  · rw [finCurveFrobenius_of_empty (m * n) (hm.mul hn) hU,
      finCurveFrobenius_of_empty m hm hU, finCurveFrobenius_of_empty n hn hU, Category.id_comp]

theorem finCurveFrobenius_naturality (n : ℕ) (hn : Odd n)
    {V U : Opens (TopCat.of (PrimeSpectrum ℤ))} (f : V ⟶ U) :
    finCurveFrobenius.{u} n hn U ≫ finCurveSheaf.{u}.obj.map f.op =
      finCurveSheaf.{u}.obj.map f.op ≫ finCurveFrobenius.{u} n hn V := by
  by_cases hV : (V : Set (PrimeSpectrum ℤ)).Nonempty
  · have hU : (U : Set (PrimeSpectrum ℤ)).Nonempty :=
      hV.mono (SetLike.coe_subset_coe.2 (leOfHom f))
    rw [finCurveFrobenius_of_nonempty n hn hU, finCurveFrobenius_of_nonempty n hn hV,
      finCurveSheaf_map_of_nonempty f hV, eqToHom_conj_comp, eqToHom_conj_comp,
      finCurveOpenFrob_naturality]
  · exact eq_of_target_empty hV _ _

/-- Odd Frobenius endomorphism on `finCurveSheaf` as a sheaf morphism. -/
def finCurveFrobeniusHom (n : ℕ) (hn : Odd n) : finCurveSheaf.{u} ⟶ finCurveSheaf.{u} :=
  ⟨{ app := fun U ↦ finCurveFrobenius.{u} n hn U.unop
     naturality := fun _ _ f ↦ (finCurveFrobenius_naturality n hn f.unop).symm }⟩

@[simp]
theorem finCurveFrobeniusHom_hom_app (n : ℕ) (hn : Odd n)
    (U : Opens (TopCat.of (PrimeSpectrum ℤ))) :
    (finCurveFrobeniusHom.{u} n hn).hom.app (Opposite.op U) = finCurveFrobenius.{u} n hn U := by
  rfl

@[simp, grind =]
theorem finCurveFrobenius_comp_finCurveToF12 (n : ℕ) (hn : Odd n)
    (U : Opens (TopCat.of (PrimeSpectrum ℤ))) (hU : (U : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveFrobenius.{u} n hn U ≫ finCurveToF12.{u} U hU = finCurveToF12.{u} U hU := by
  dsimp only [finCurveToF12]
  rw [finCurveFrobenius_of_nonempty n hn hU, eqToHom_conj_left, finCurveOpenFrob_comp_toF12]

/-- Alias for `finCurveFrobenius_comp_finCurveToF12`. -/
theorem finCurveFrobenius_comp_toF12 (n : ℕ) (hn : Odd n)
    (U : Opens (TopCat.of (PrimeSpectrum ℤ))) (hU : (U : Set (PrimeSpectrum ℤ)).Nonempty) :
    finCurveFrobenius.{u} n hn U ≫ finCurveToF12.{u} U hU = finCurveToF12.{u} U hU :=
  finCurveFrobenius_comp_finCurveToF12 n hn U hU

@[simp, grind =]
theorem finCurveFrobenius_comp_evalPrime (n : ℕ) (hn : Odd n)
    (U : Opens (TopCat.of (PrimeSpectrum ℤ))) (p : ℕ) (hp : p.Prime)
    (hU : primePoint p hp ∈ U) :
    finCurveFrobenius.{u} n hn U ≫ finCurveEvalPrime.{u} U p hp hU =
      finCurveEvalPrime.{u} U p hp hU ≫ spmSphericalFrobenius (FinPrimeMonoid.{u} p) n hn := by
  dsimp only [finCurveEvalPrime]
  rw [finCurveFrobenius_of_nonempty n hn ⟨primePoint p hp, hU⟩, eqToHom_conj_left,
    finCurveOpenFrob_comp_evalPrime, Category.assoc]

private lemma spherical_eq_zero_iff {M : Type u} [Zero M] {k : ℕ}
    {c : SignType} {m : M} {i : Fin (k + 1)} :
    SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i =
      SphericalElem.zero (MonoidWithZeroSmash SignType M) k ↔ c = 0 ∨ m = 0 ∨ i = 0 := by
  rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff, or_assoc]

private lemma exp_ne_zero {S : AddSubmonoid ℚ} (q : S) :
    (ULift.up (WithZero.exp q) : ULift.{u} (WithZero (Multiplicative S))) ≠ 0 :=
  fun h ↦ WithZero.coe_ne_zero (congrArg ULift.down h)

private lemma smashMk_ne_zero {M : Type u} [Zero M] {c : SignType} {m : M}
    (hc : c ≠ 0) (hm : m ≠ 0) : MonoidWithZeroSmash.smashMk c m ≠ 0 := fun h ↦
  ((MonoidWithZeroSmash.smashMk_eq_zero_iff).1 h).elim hc hm

private lemma spmSphericalRat_cases {S : AddSubmonoid ℚ} {k : ℕ}
    (x : (spmSphericalOver (ULift.{u} (WithZero (Multiplicative S)))).toSAlgebra.obj k) :
    x = SphericalElem.zero _ k ∨
      ∃ (c : SignType) (j : Fin k) (q : S), c ≠ 0 ∧
        x = SphericalElem.mk (MonoidWithZeroSmash.smashMk c (ULift.up (WithZero.exp q)))
          j.succ := by
  obtain ⟨w, i, rfl⟩ := SphericalElem.exists_mk x
  obtain ⟨c, m, rfl⟩ := MonoidWithZeroSmash.exists_smashMk w
  by_cases h0 : c = 0 ∨ m = 0 ∨ i = 0
  · exact Or.inl (spherical_eq_zero_iff.2 h0)
  · push Not at h0; rcases h0 with ⟨hc, hm, hi⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    rcases m with ⟨m⟩; cases m with
    | zero => exact False.elim (hm rfl)
    | coe a =>
      refine Or.inr ⟨c, j, Multiplicative.toAdd a, hc, ?_⟩
      have heq : (ULift.up (WithZero.exp (Multiplicative.toAdd a)) :
          ULift.{u} (WithZero (Multiplicative S))) = ULift.up (a : WithZero (Multiplicative S)) :=
        ULift.ext (by rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd])
      rw [heq]

private lemma spmSphericalStructureHom_inj {M : Type u} [CommMonoidWithZero M] [Nontrivial M]
    {k : ℕ} : Function.Injective ((spmSphericalStructureHom M).toHom.app k) := by
  intro w₁ w₂ hw; rcases w₁ with ⟨w₁⟩; rcases w₂ with ⟨w₂⟩
  obtain ⟨c₁, i₁, rfl⟩ := SpmElem.exists_mkSign w₁; obtain ⟨c₂, i₂, rfl⟩ := SpmElem.exists_mkSign w₂
  rw [spmSphericalStructureHom_mkSign, spmSphericalStructureHom_mkSign] at hw; apply ULift.ext
  by_cases h1 : c₁ = 0 ∨ i₁ = 0
  · have hz1 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ (1 : M)) i₁ =
        SphericalElem.zero _ k := spherical_eq_zero_iff.2 (h1.imp id Or.inr)
    have h2 : c₂ = 0 ∨ i₂ = 0 := (spherical_eq_zero_iff.1 (hz1.symm.trans hw).symm).imp id
      (fun h ↦ h.elim (fun h10 ↦ absurd h10 one_ne_zero) id)
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      first | rw [SpmElem.mkSign_zero_left, SpmElem.mkSign_zero_left] |
        rw [SpmElem.mkSign_zero_left, SpmElem.mkSign_zero_right] |
        rw [SpmElem.mkSign_zero_right, SpmElem.mkSign_zero_left] |
        rw [SpmElem.mkSign_zero_right, SpmElem.mkSign_zero_right]
  · push Not at h1; rcases h1 with ⟨hc₁, hi₁⟩
    obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr hi₁
    have hsm1 := smashMk_ne_zero hc₁ (one_ne_zero (α := M))
    have hi₂ : i₂ ≠ 0 := fun hi20 ↦ by
      subst hi20; rw [SphericalElem.mk_zero_right] at hw
      exact (spherical_eq_zero_iff.1 hw).elim hc₁ (fun h ↦ h.elim one_ne_zero (Fin.succ_ne_zero j₁))
    obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr hi₂
    obtain ⟨hsm_eq, hj_eq⟩ := SphericalElem.mk_inj hsm1 hw; subst hj_eq
    obtain ⟨hc_eq, _⟩ := MonoidWithZeroSmash.smashMk_inj hc₁ one_ne_zero hsm_eq
    subst hc_eq; rfl

private lemma spmSphericalRat_fixed_three_in_range {S : AddSubmonoid ℚ} {k : ℕ}
    (x : (spmSphericalOver (ULift.{u} (WithZero (Multiplicative S)))).toSAlgebra.obj k)
    (h3 : (spmSphericalFrobenius (ULift.{u} (WithZero (Multiplicative S))) 3
        (by decide)).toHom.toHom.app k x = x) :
    ∃ w : spmSAlgebraU.{u}.obj k,
      (spmSphericalOver (ULift.{u} (WithZero (Multiplicative S)))).structureHom.toHom.app k w =
        x := by
  let M := ULift.{u} (WithZero (Multiplicative S))
  rcases spmSphericalRat_cases x with rfl | ⟨c, j, q, hc, rfl⟩
  · refine ⟨spmSAlgebraU.{u}.zero k, ?_⟩
    change (spmSphericalStructureHom M).toHom.app k (spmSAlgebraU.{u}.zero k) = _
    rw [SModule.app_zero]; rfl
  · rw [spmSphericalFrobenius_app_mk] at h3
    have hpow3 : (ULift.up (WithZero.exp q) : M) ^ 3 = ULift.up (WithZero.exp (3 • q)) :=
      ULift.ext (by change (WithZero.exp q) ^ 3 = WithZero.exp (3 • q); rw [← WithZero.exp_nsmul])
    rw [hpow3] at h3
    obtain ⟨hsm_eq, _⟩ := SphericalElem.mk_inj (smashMk_ne_zero hc (exp_ne_zero (3 • q))) h3
    obtain ⟨_, hm_eq⟩ := MonoidWithZeroSmash.smashMk_inj hc (exp_ne_zero (3 • q)) hsm_eq
    have hdown := congrArg ULift.down hm_eq
    rw [WithZero.exp_eq_coe_ofAdd, WithZero.exp_eq_coe_ofAdd] at hdown
    have hq3_rat : (3 : ℚ) * q.1 = q.1 := by
      have h := congrArg Subtype.val (Multiplicative.ofAdd.injective (WithZero.coe_inj.mp hdown))
      change (3 : ℕ) • q.1 = q.1 at h; rw [nsmul_eq_mul] at h; norm_num at h; exact h
    have hq_sub0 : q = 0 := Subtype.ext (by
      have h2 : (2 : ℚ) * q.1 = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num))
    subst hq_sub0
    have hexp0 : (ULift.up (WithZero.exp (0 : S)) : M) = 1 :=
      ULift.ext (by change WithZero.exp (0 : S) = 1; exact WithZero.exp_zero)
    refine ⟨ULift.up (SpmElem.mkSign c j.succ), ?_⟩
    change (spmSphericalStructureHom M).toHom.app k (ULift.up (SpmElem.mkSign c j.succ)) = _
    rw [spmSphericalStructureHom_mkSign, hexp0]

private def isoF12OfStructureHomBijective (A : CommSAlgebraOver spmSAlgebraU.{u})
    (hbij : ∀ k : ℕ, Function.Bijective (A.structureHom.toHom.app k)) : A ≅ f12Base.{u} := by
  let e : ∀ k : ℕ, spmSAlgebraU.{u}.obj k ≃ A.toSAlgebra.obj k :=
    fun k ↦ Equiv.ofBijective (A.structureHom.toHom.app k) (hbij k)
  have hinj : ∀ k : ℕ, Function.Injective (A.structureHom.toHom.app k) := fun k ↦ (hbij k).1
  have heL : ∀ k w, (e k).symm (A.structureHom.toHom.app k w) = w := fun k w ↦ (e k).left_inv w
  have heR : ∀ k p, A.structureHom.toHom.app k ((e k).symm p) = p := fun k p ↦ (e k).right_inv p
  have hzero : ∀ k, (e k).symm (A.toSAlgebra.zero k) = spmSAlgebraU.{u}.zero k :=
    fun k ↦ hinj k (by rw [heR, SModule.app_zero])
  have hmap : ∀ {k ℓ : ℕ} (f : SegalGammaOp.mk k ⟶ SegalGammaOp.mk ℓ) (p : A.toSAlgebra.obj k),
      (e ℓ).symm (A.toSAlgebra.map f p) = spmSAlgebraU.{u}.map f ((e k).symm p) :=
    fun f p ↦ hinj _ (by rw [heR, SModule.naturality, heR])
  have hone : (e 1).symm A.toSAlgebra.one = spmSAlgebraU.{u}.one :=
    hinj 1 (by rw [heR, A.structureHom.map_one])
  have hmul : ∀ {k ℓ : ℕ} (x : A.toSAlgebra.obj k) (y : A.toSAlgebra.obj ℓ),
      (e (k * ℓ)).symm (A.toSAlgebra.mul x y) =
        spmSAlgebraU.{u}.mul ((e k).symm x) ((e ℓ).symm y) :=
    fun x y ↦ hinj _ (by rw [heR, A.structureHom.map_mul, heR, heR])
  exact
    { hom := CommSAlgebraOver.homMk
        { toHom := SModule.homMk (fun k p ↦ f12Base.{u}.structureHom.toHom.app k ((e k).symm p))
            (fun k ↦ by rw [hzero, SModule.app_zero]) (fun f p ↦ by rw [hmap, SModule.naturality])
          map_one := by
            change f12Base.{u}.structureHom.toHom.app 1 ((e 1).symm A.toSAlgebra.one) = _
            rw [hone, f12Base.{u}.structureHom.map_one]
          map_mul := fun x y ↦ by
            change f12Base.{u}.structureHom.toHom.app _ ((e _).symm (A.toSAlgebra.mul x y)) =
              f12Base.{u}.toSAlgebra.mul (f12Base.{u}.structureHom.toHom.app _ ((e _).symm x))
                (f12Base.{u}.structureHom.toHom.app _ ((e _).symm y))
            rw [hmul, f12Base.{u}.structureHom.map_mul] }
        (SAlgebra.hom_ext fun k w ↦ by
          change f12Base.{u}.structureHom.toHom.app k
              ((e k).symm (A.structureHom.toHom.app k w)) = _
          rw [heL k w])
      inv := spmBaseOverInitialHom A
      hom_inv_id := CommSAlgebraOver.hom_ext fun k p ↦ by
        change (spmBaseOverInitialHom A).toHom.toHom.app k
            (f12Base.{u}.structureHom.toHom.app k ((e k).symm p)) = p
        exact (congrArg (fun ψ : spmSAlgebraU.{u} ⟶ A.toSAlgebra ↦ ψ.toHom.app k ((e k).symm p))
          (spmBaseOverInitialHom A).map_structure).trans (heR k p)
      inv_hom_id := (spmBaseOver_hom_eq_initialHom f12Base.{u} _).trans
        (spmBaseOver_hom_eq_initialHom f12Base.{u} _).symm }

/-- Odd Frobenius fixed-point rigidity for an arbitrary additive submonoid `S : AddSubmonoid ℚ`:
the simultaneous fixed-point subalgebra of $\mathbf{F}_{1^2}[T^S]$ under all odd Frobenius
endomorphisms reduces canonically to $\mathbf{F}_{1^2}$. -/
def spmRatNonnegFixedIsoF12 (S : AddSubmonoid ℚ) :
    CommSAlgebraOver.fixedSubalgebra
        (spmSphericalOver (ULift.{u} (WithZero (Multiplicative S))))
        (Set.range fun n : {n : ℕ // Odd n} ↦
          spmSphericalFrobenius (ULift.{u} (WithZero (Multiplicative S))) n.1 n.2) ≅
      f12Base.{u} := by
  let M := ULift.{u} (WithZero (Multiplicative S))
  let FSet : Set (spmSphericalOver M ⟶ spmSphericalOver M) :=
    Set.range fun n : {n : ℕ // Odd n} ↦ spmSphericalFrobenius M n.1 n.2
  refine isoF12OfStructureHomBijective (CommSAlgebraOver.fixedSubalgebra (spmSphericalOver M) FSet)
    fun k ↦ ⟨fun _ _ hw ↦ spmSphericalStructureHom_inj (congrArg Subtype.val hw), ?_⟩
  rintro ⟨x, hx⟩
  obtain ⟨w, hw⟩ := spmSphericalRat_fixed_three_in_range x
    (hx (spmSphericalFrobenius M 3 (by decide)) ⟨⟨3, by decide⟩, rfl⟩)
  exact ⟨w, Subtype.ext hw⟩

/-- Finite-prime Frobenius fixed-point rigidity:
the simultaneous odd Frobenius fixed points of $\mathbf{F}_{1^2}[T^{\mathbb{Z}[1/p]_{\ge 0}}]$
equal $\mathbf{F}_{1^2}$. -/
def finPrimeStalkFrobFixedIsoF12 (p : ℕ) :
    CommSAlgebraOver.fixedSubalgebra
        (finPrimeStalkAlg.{u} p)
        (Set.range fun n : {n : ℕ // Odd n} ↦
          spmSphericalFrobenius (FinPrimeMonoid.{u} p) n.1 n.2) ≅
      f12Base.{u} :=
  spmRatNonnegFixedIsoF12 (zInvPNonneg p)

private lemma eq_of_comp_fixedSubalgebraι {A : CommSAlgebraOver spmSAlgebraU.{u}}
    {S : Set (A ⟶ A)} {D : CommSAlgebraOver spmSAlgebraU.{u}}
    {f g : D ⟶ CommSAlgebraOver.fixedSubalgebra A S}
    (h : f ≫ CommSAlgebraOver.fixedSubalgebraι A S =
      g ≫ CommSAlgebraOver.fixedSubalgebraι A S) : f = g :=
  CommSAlgebraOver.hom_ext fun k x ↦ Subtype.ext
    (congrArg (fun ψ : D ⟶ A ↦ ψ.toHom.toHom.app k x) h)

private def fixedSubalgebraIsoOfIso {A B : CommSAlgebraOver spmSAlgebraU.{u}} (e : A ≅ B)
    {ι : Type*} (F : ι → (A ⟶ A)) (G : ι → (B ⟶ B))
    (hFG : ∀ i, F i ≫ e.hom = e.hom ≫ G i) :
    CommSAlgebraOver.fixedSubalgebra A (Set.range F) ≅
      CommSAlgebraOver.fixedSubalgebra B (Set.range G) where
  hom := CommSAlgebraOver.fixedSubalgebraLift B (Set.range G)
    (CommSAlgebraOver.fixedSubalgebraι A (Set.range F) ≫ e.hom) (by
      rintro _ ⟨i, rfl⟩; rw [Category.assoc, ← hFG i, ← Category.assoc,
        CommSAlgebraOver.fixedSubalgebraι_comp_eq A (Set.range F) ⟨i, rfl⟩])
  inv := CommSAlgebraOver.fixedSubalgebraLift A (Set.range F)
    (CommSAlgebraOver.fixedSubalgebraι B (Set.range G) ≫ e.inv) (by
      rintro _ ⟨i, rfl⟩
      have hinv : e.inv ≫ F i = G i ≫ e.inv := (e.inv_comp_eq).2 (by
        rw [← Category.assoc, ← hFG i, Category.assoc, e.hom_inv_id, Category.comp_id])
      rw [Category.assoc, hinv, ← Category.assoc,
        CommSAlgebraOver.fixedSubalgebraι_comp_eq B (Set.range G) ⟨i, rfl⟩])
  hom_inv_id := eq_of_comp_fixedSubalgebraι (by
    simp only [Category.assoc, CommSAlgebraOver.fixedSubalgebraLift_comp_ι]
    rw [← Category.assoc, CommSAlgebraOver.fixedSubalgebraLift_comp_ι, Category.assoc,
      e.hom_inv_id, Category.comp_id, Category.id_comp])
  inv_hom_id := eq_of_comp_fixedSubalgebraι (by
    simp only [Category.assoc, CommSAlgebraOver.fixedSubalgebraLift_comp_ι]
    rw [← Category.assoc, CommSAlgebraOver.fixedSubalgebraLift_comp_ι, Category.assoc,
      e.inv_hom_id, Category.comp_id, Category.id_comp])

private def finCurveOpenAlgFrobFixedIsoF12 (U : Set (PrimeSpectrum ℤ)) :
    CommSAlgebraOver.fixedSubalgebra (finCurveOpenAlg.{u} U)
      (Set.range fun n : {n : ℕ // Odd n} ↦ finCurveOpenFrob.{u} U n.1 n.2) ≅ f12Base.{u} := by
  refine isoF12OfStructureHomBijective _ fun k ↦
    ⟨fun _ _ hw ↦ congrArg (fun x ↦ x.1.generic) hw, fun ⟨s, hs⟩ ↦
      ⟨s.generic, Subtype.ext (FinCurveSection.ext rfl fun p hp hpU ↦ ?_)⟩⟩
  have h3 : (spmSphericalFrobenius (FinPrimeMonoid.{u} p) 3 (by decide)).toHom.toHom.app k
      (s.atPrime p hp hpU) = s.atPrime p hp hpU :=
    congrArg (fun z : FinCurveSection.{u} U k ↦ z.atPrime p hp hpU)
      (hs (finCurveOpenFrob.{u} U 3 (by decide)) ⟨⟨3, by decide⟩, rfl⟩)
  obtain ⟨wp, hwp⟩ := spmSphericalRat_fixed_three_in_range (s.atPrime p hp hpU) h3
  have haug : wp = s.generic := by
    have h := congrArg ((finPrimeStalkAug.{u} p).toHom.toHom.app k) hwp
    rw [finPrimeStalkAug_structureHom_app, s.compat p hp hpU] at h; exact h
  change (finPrimeStalkAlg.{u} p).structureHom.toHom.app k s.generic = s.atPrime p hp hpU
  rw [← haug, hwp]

/-- Odd Frobenius fixed-point rigidity on sections of `finCurveSheaf` over any nonempty open
$U \subseteq \mathrm{Spec}\,\mathbf{Z}$. -/
def finCurveOpenFrobFixedIsoF12 (U : Opens (TopCat.of (PrimeSpectrum ℤ)))
    (hU : (U : Set (PrimeSpectrum ℤ)).Nonempty) :
    CommSAlgebraOver.fixedSubalgebra
        (finCurveSheaf.{u}.obj.obj (Opposite.op U))
        (Set.range fun n : {n : ℕ // Odd n} ↦ finCurveFrobenius.{u} n.1 n.2 U) ≅
      f12Base.{u} :=
  (fixedSubalgebraIsoOfIso (eqToIso (finCurveSheaf_obj_of_nonempty hU))
    (fun n : {n : ℕ // Odd n} ↦ finCurveFrobenius.{u} n.1 n.2 U)
    (fun n : {n : ℕ // Odd n} ↦ finCurveOpenFrob.{u} U n.1 n.2) (fun n ↦ by
      rw [finCurveFrobenius_of_nonempty n.1 n.2 hU, eqToIso.hom, Category.assoc, Category.assoc,
        eqToHom_trans, eqToHom_refl, Category.comp_id])).trans
    (finCurveOpenAlgFrobFixedIsoF12.{u} U)

/-- Odd Frobenius fixed-point rigidity directly on `finCurveSheaf.obj.obj (Opposite.op ⊤)`. -/
def finCurveTopFrobFixedIsoF12 :
    CommSAlgebraOver.fixedSubalgebra
        (finCurveSheaf.{u}.obj.obj (Opposite.op ⊤))
        (Set.range fun n : {n : ℕ // Odd n} ↦ finCurveFrobenius.{u} n.1 n.2 ⊤) ≅
      f12Base.{u} :=
  finCurveOpenFrobFixedIsoF12 ⊤ ⟨botPoint, trivial⟩

end Papers.arxiv_2609_00299

end
