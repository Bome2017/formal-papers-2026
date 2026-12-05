module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangqiuyu Jiang, Chuangchuang Kang,
   Jiafeng Lü, "Universal Enveloping Algebras of Hom-Lie Algebras with α-Derivations",
   arXiv:2609.23522, https://arxiv.org/abs/2609.23522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_23522.Preliminaries
public import Papers.arxiv_2609_23522.NonUnitalPBW

import Mathlib.Tactic.Abel

/-!
# Untwisting Regular Hom-Algebras with α-Derivations

Untwisting constructions for regular Hom-Lie and regular Hom-associative algebras with
$\alpha$-derivations over a commutative ring `R`, functoriality of untwisting, PBW filtration
preservation on $\mathcal{U}^+(M)$ under lifted automorphisms and derivations, and the Yau-twisted
classical nonunital enveloping algebra $\mathcal{U}^+(\mathfrak{g}_0)^\alpha$.

## Main declarations

- `UntwistedLie`, `toUntwistedLie`, `ofUntwistedLie`, `untwistedLieDeriv`,
  `untwistedLieTwistEquiv`, `toTwistOfUntwistedLieEquiv`: untwisted Lie algebra $\mathfrak{g}_0$,
  untwisted derivation $\delta = \alpha^{-1} \circ d$, Lie automorphism $\alpha$, and round-trip.
- `UntwistedAssoc`, `toUntwistedAssoc`, `ofUntwistedAssoc`, `untwistedAssocDeriv`,
  `untwistedAssocTwistEquiv`, `toTwistOfUntwistedAssocEquiv`, `untwistedAssocHom`,
  `untwistedAssocEquiv`: untwisted nonunital associative algebra $(A, \alpha^{-1} \circ \mu)$,
  untwisted derivation $\Delta = \alpha^{-1} \circ D$, round-trip, and functoriality.
- `mapPos_mem_filtrationPosSubmodule`, `mapPosEquiv_mem_filtrationPosSubmodule_iff`,
  `envelopingDerivPos_mem_filtrationPosSubmodule`: PBW filtration preservation on $\mathcal{U}^+$.
- `classicalUntwistedAut`, `classicalUntwistedDeriv`, `twistedClassicalEnveloping`,
  `isRegular_twistedClassicalEnveloping`, `ιTwistedClassical`, `untwistedTwistedClassicalEquiv`:
  Yau-twisted classical enveloping algebra $\mathcal{U}^+(\mathfrak{g}_0)^\alpha$ and $\iota_0$.

## Source correspondence

- `UEHom.tex`: Section 4.1 (`\label{prop:reg-lie}`, lines 1502–1637), Section 4.2
  (`\label{prop:classical-yau-twist}`, lines 1692–1825), and Section 4.3 (lines 2033–2037).

## Formalization Notes

None.
-/

open scoped NonUnitalAlgEquiv

@[expose] public section

namespace Papers.arxiv_2609_23522

universe u v w

/-! ### 1. Untwisting Regular Hom-Lie Algebras with α-Derivations -/

section UntwistedLie
variable {R : Type u} {g : Type v} [CommRing R] [AddCommGroup g] [Module R g]

/-- Linear equivalence $\alpha : \mathfrak{g} \simeq_R \mathfrak{g}$ of a regular Hom-Lie
algebra. -/
noncomputable def HomLieAlgebra.twistEquiv (L : HomLieAlgebra R g) (hα : L.IsRegular) :
    g ≃ₗ[R] g := LinearEquiv.ofBijective L.twist hα
@[simp, grind =] theorem HomLieAlgebra.twistEquiv_apply (L : HomLieAlgebra R g)
    (hα : L.IsRegular) (x : g) : L.twistEquiv hα x = L.twist x := rfl
@[simp, grind =] theorem HomLieAlgebra.twist_twistEquiv_symm (L : HomLieAlgebra R g)
    (hα : L.IsRegular) (x : g) : L.twist ((L.twistEquiv hα).symm x) = x :=
  (L.twistEquiv hα).apply_symm_apply x
@[simp, grind =] theorem HomLieAlgebra.twistEquiv_symm_twist (L : HomLieAlgebra R g)
    (hα : L.IsRegular) (x : g) : (L.twistEquiv hα).symm (L.twist x) = x :=
  (L.twistEquiv hα).symm_apply_apply x

/-- Right untwisting identity $[x, \alpha^{-1}(u)] = \alpha^{-1}([\alpha(x), u])$. -/
theorem HomLieAlgebra.bracket_twistEquiv_symm_right (L : HomLieAlgebra R g) (hα : L.IsRegular)
    (x u : g) : L.bracket x ((L.twistEquiv hα).symm u) =
      (L.twistEquiv hα).symm (L.bracket (L.twist x) u) := by
  apply (L.twistEquiv hα).injective; simp

/-- Left untwisting identity $[\alpha^{-1}(u), y] = \alpha^{-1}([u, \alpha(y)])$. -/
theorem HomLieAlgebra.bracket_twistEquiv_symm_left (L : HomLieAlgebra R g) (hα : L.IsRegular)
    (u y : g) : L.bracket ((L.twistEquiv hα).symm u) y =
      (L.twistEquiv hα).symm (L.bracket u (L.twist y)) := by
  apply (L.twistEquiv hα).injective; simp

/-- Projection of regularity from `HomLieDerAlgebra` to its underlying `HomLieAlgebra`. -/
theorem HomLieDerAlgebra.IsRegular.toHomLie {L : HomLieDerAlgebra R g} (hα : L.IsRegular) :
    L.toHomLieAlgebra.IsRegular := hα
@[grind =] theorem HomLieDerAlgebra.isRegular_toHomLieAlgebra_iff
    (L : HomLieDerAlgebra R g) : L.toHomLieAlgebra.IsRegular ↔ L.IsRegular := Iff.rfl

/-- Commutation $d(\alpha^{-1}(x)) = \alpha^{-1}(d(x))$ in a regular `HomLieDerAlgebra`. -/
theorem HomLieDerAlgebra.deriv_twistEquiv_symm (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : g) : L.deriv ((L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm x) =
      (L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm (L.deriv x) := by
  apply (L.toHomLieAlgebra.twistEquiv hα.toHomLie).injective
  change L.twist (L.deriv ((L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm x)) =
    L.toHomLieAlgebra.twist ((L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm (L.deriv x))
  rw [← L.deriv_twist, L.toHomLieAlgebra.twist_twistEquiv_symm,
    L.toHomLieAlgebra.twist_twistEquiv_symm]

/-- Carrier wrapper for $\mathfrak{g}_0 = (\mathfrak{g}, \alpha^{-1} \circ [\cdot, \cdot])$. -/
@[ext] structure UntwistedLie (L : HomLieAlgebra R g) (hα : L.IsRegular) where
  /-- Underlying element of `g`. -/
  val : g

namespace UntwistedLie
variable {L : HomLieAlgebra R g} {hα : L.IsRegular}
instance : Zero (UntwistedLie L hα) := ⟨⟨0⟩⟩
instance : Add (UntwistedLie L hα) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (UntwistedLie L hα) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (UntwistedLie L hα) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (UntwistedLie L hα) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (UntwistedLie L hα) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul R (UntwistedLie L hα) := ⟨fun r x ↦ ⟨r • x.val⟩⟩
@[simp, grind =] theorem val_zero : (0 : UntwistedLie L hα).val = 0 := rfl
@[simp, grind =] theorem val_add (x y : UntwistedLie L hα) : (x + y).val = x.val + y.val := rfl
@[simp, grind =] theorem val_neg (x : UntwistedLie L hα) : (-x).val = -x.val := rfl
@[simp, grind =] theorem val_sub (x y : UntwistedLie L hα) : (x - y).val = x.val - y.val := rfl
@[simp, grind =] theorem val_nsmul (n : ℕ) (x : UntwistedLie L hα) : (n • x).val = n • x.val := rfl
@[simp, grind =] theorem val_zsmul (n : ℤ) (x : UntwistedLie L hα) : (n • x).val = n • x.val := rfl
@[simp, grind =] theorem val_smul (r : R) (x : UntwistedLie L hα) : (r • x).val = r • x.val := rfl
instance : AddCommGroup (UntwistedLie L hα) :=
  { add_assoc := fun _ _ _ ↦ by ext; exact add_assoc _ _ _
    zero_add := fun _ ↦ by ext; exact zero_add _, add_zero := fun _ ↦ by ext; exact add_zero _
    nsmul := fun n x ↦ n • x, nsmul_zero := fun _ ↦ by ext; exact zero_smul ℕ _
    nsmul_succ := fun n _ ↦ by ext; exact succ_nsmul _ n
    zsmul := fun n x ↦ n • x, zsmul_zero' := fun _ ↦ by ext; exact zero_smul ℤ _
    zsmul_succ' := fun n _ ↦ by ext; exact SubNegMonoid.zsmul_succ' n _
    zsmul_neg' := fun n _ ↦ by ext; exact SubNegMonoid.zsmul_neg' n _
    neg_add_cancel := fun _ ↦ by ext; exact neg_add_cancel _
    add_comm := fun _ _ ↦ by ext; exact add_comm _ _
    sub_eq_add_neg := fun _ _ ↦ by ext; exact sub_eq_add_neg _ _ }
instance : Module R (UntwistedLie L hα) :=
  { one_smul := fun _ ↦ by ext; exact one_smul R _
    mul_smul := fun _ _ _ ↦ by ext; exact mul_smul _ _ _
    smul_zero := fun _ ↦ by ext; exact smul_zero _
    smul_add := fun _ _ _ ↦ by ext; exact smul_add _ _ _
    add_smul := fun _ _ _ ↦ by ext; exact add_smul _ _ _
    zero_smul := fun _ ↦ by ext; exact zero_smul R _ }
end UntwistedLie

/-- Canonical `R`-linear identification `g ≃ₗ[R] UntwistedLie L hα`. -/
def toUntwistedLie (L : HomLieAlgebra R g) (hα : L.IsRegular) : g ≃ₗ[R] UntwistedLie L hα :=
  { toFun := fun x ↦ ⟨x⟩, invFun := fun x ↦ x.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Inverse `R`-linear identification `UntwistedLie L hα ≃ₗ[R] g`. -/
def ofUntwistedLie (L : HomLieAlgebra R g) (hα : L.IsRegular) : UntwistedLie L hα ≃ₗ[R] g :=
  (toUntwistedLie L hα).symm
@[simp, grind =] theorem val_toUntwistedLie (L : HomLieAlgebra R g) (hα : L.IsRegular) (x : g) :
    (toUntwistedLie L hα x).val = x := rfl
@[simp, grind =] theorem ofUntwistedLie_apply (L : HomLieAlgebra R g) (hα : L.IsRegular)
    (x : UntwistedLie L hα) : ofUntwistedLie L hα x = x.val := rfl
@[simp, grind =] theorem toUntwistedLie_symm (L : HomLieAlgebra R g) (hα : L.IsRegular) :
    (toUntwistedLie L hα).symm = ofUntwistedLie L hα := rfl
@[simp, grind =] theorem ofUntwistedLie_symm (L : HomLieAlgebra R g) (hα : L.IsRegular) :
    (ofUntwistedLie L hα).symm = toUntwistedLie L hα := rfl
@[simp, grind =] theorem ofUntwistedLie_toUntwistedLie (L : HomLieAlgebra R g) (hα : L.IsRegular)
    (x : g) : ofUntwistedLie L hα (toUntwistedLie L hα x) = x := rfl
@[grind =] theorem toUntwistedLie_ofUntwistedLie (L : HomLieAlgebra R g) (hα : L.IsRegular)
    (x : UntwistedLie L hα) : toUntwistedLie L hα (ofUntwistedLie L hα x) = x := rfl

namespace UntwistedLie
variable {L : HomLieAlgebra R g} {hα : L.IsRegular}
noncomputable instance : Bracket (UntwistedLie L hα) (UntwistedLie L hα) where
  bracket x y := ⟨(L.twistEquiv hα).symm (L.bracket x.val y.val)⟩
@[simp, grind =] theorem val_lie (x y : UntwistedLie L hα) :
    ⁅x, y⁆.val = (L.twistEquiv hα).symm (L.bracket x.val y.val) := rfl
private theorem untwisted_skew (x y : UntwistedLie L hα) : ⁅x, y⁆ = -⁅y, x⁆ := by
  ext; simp [L.bracket_skew x.val y.val]
private theorem untwisted_jacobi_sum (x y z : UntwistedLie L hα) :
    ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
  ext; simp only [val_add, val_lie, val_zero, L.bracket_twistEquiv_symm_right hα]
  rw [← map_add, ← map_add, ← map_add, ← map_add, L.hom_jacobi, map_zero, map_zero]
noncomputable instance : LieRing (UntwistedLie L hα) where
  add_lie x y z := by ext; simp [map_add, LinearMap.add_apply]
  lie_add x y z := by ext; simp [map_add]
  lie_self x := by ext; simp
  leibniz_lie x y z := by
    have hj := untwisted_jacobi_sum x y z; rw [untwisted_skew z x] at hj
    have hy : ⁅y, -⁅x, z⁆⁆ = -⁅y, ⁅x, z⁆⁆ := by ext; simp
    rw [hy, untwisted_skew z ⁅x, y⁆] at hj
    exact eq_of_sub_eq_zero (by
      trans ⁅x, ⁅y, z⁆⁆ + -⁅y, ⁅x, z⁆⁆ + -⁅⁅x, y⁆, z⁆
      · abel
      · exact hj)
noncomputable instance : LieAlgebra R (UntwistedLie L hα) where
  lie_smul r x y := by ext; simp [map_smul]
end UntwistedLie

@[simp, grind =] theorem toUntwistedLie_lie_apply (L : HomLieAlgebra R g) (hα : L.IsRegular)
    (x y : g) : ⁅toUntwistedLie L hα x, toUntwistedLie L hα y⁆ =
      toUntwistedLie L hα ((L.twistEquiv hα).symm (L.bracket x y)) := rfl
/-- Cyclic Jacobi identity in `UntwistedLie L hα`. -/
theorem untwistedLie_jacobi (L : HomLieAlgebra R g) (hα : L.IsRegular)
    (x y z : UntwistedLie L hα) : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := lie_jacobi x y z
/-- Recovery of the Hom-Lie bracket from the untwisted Lie bracket: $[x, y] = \alpha([x, y]_0)$. -/
theorem bracket_eq_twist_ofUntwistedLie_lie (L : HomLieAlgebra R g) (hα : L.IsRegular)
    (x y : g) : L.bracket x y =
      L.twist (ofUntwistedLie L hα ⁅toUntwistedLie L hα x, toUntwistedLie L hα y⁆) := by simp

/-- Untwisted Lie derivation $\delta := \alpha^{-1} \circ d$ on $\mathfrak{g}_0$. -/
noncomputable def untwistedLieDeriv (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    LieDerivation R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)
      (UntwistedLie L.toHomLieAlgebra hα.toHomLie) where
  toFun x := ⟨(L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm (L.deriv x.val)⟩
  map_add' x y := by ext; simp [map_add]
  map_smul' r x := by ext; simp [map_smul]
  leibniz' x y := by
    ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, UntwistedLie.val_lie, UntwistedLie.val_sub]
    rw [L.deriv_twistEquiv_symm hα, L.deriv_bracket, map_add, map_add,
      ← L.toHomLieAlgebra.bracket_twistEquiv_symm_left hα.toHomLie,
      ← L.toHomLieAlgebra.bracket_twistEquiv_symm_right hα.toHomLie,
      L.toHomLieAlgebra.bracket_skew y.val, map_neg, sub_neg_eq_add, add_comm]
@[simp, grind =] theorem val_untwistedLieDeriv (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    (untwistedLieDeriv L hα x).val =
      (L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm (L.deriv x.val) := rfl
@[simp, grind =] theorem untwistedLieDeriv_toUntwistedLie (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : g) :
    untwistedLieDeriv L hα (toUntwistedLie L.toHomLieAlgebra hα.toHomLie x) =
      toUntwistedLie L.toHomLieAlgebra hα.toHomLie
        ((L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm (L.deriv x)) := rfl
/-- Symmetric Leibniz form $\delta([x, y]_0) = [\delta(x), y]_0 + [x, \delta(y)]_0$. -/
theorem untwistedLieDeriv_lie (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x y : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    untwistedLieDeriv L hα ⁅x, y⁆ =
      ⁅untwistedLieDeriv L hα x, y⁆ + ⁅x, untwistedLieDeriv L hα y⁆ := by
  rw [(untwistedLieDeriv L hα).apply_lie_eq_add x y, add_comm]

/-- The twisting endomorphism $\alpha$ viewed as a Lie algebra automorphism of $\mathfrak{g}_0$. -/
noncomputable def untwistedLieTwistEquiv (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    UntwistedLie L.toHomLieAlgebra hα.toHomLie ≃ₗ⁅R⁆
      UntwistedLie L.toHomLieAlgebra hα.toHomLie where
  toFun x := ⟨L.twist x.val⟩
  invFun x := ⟨(L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm x.val⟩
  left_inv x := by ext; exact L.toHomLieAlgebra.twistEquiv_symm_twist hα.toHomLie x.val
  right_inv x := by ext; exact L.toHomLieAlgebra.twist_twistEquiv_symm hα.toHomLie x.val
  map_add' x y := by ext; exact map_add L.twist x.val y.val
  map_smul' r x := by ext; exact map_smul L.twist r x.val
  map_lie' {x y} := by
    ext
    change L.toHomLieAlgebra.twist
        ((L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm (L.bracket x.val y.val)) =
      (L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm
        (L.toHomLieAlgebra.bracket (L.toHomLieAlgebra.twist x.val)
          (L.toHomLieAlgebra.twist y.val))
    rw [L.toHomLieAlgebra.twist_twistEquiv_symm, ← L.toHomLieAlgebra.map_bracket,
      L.toHomLieAlgebra.twistEquiv_symm_twist]
@[simp, grind =] theorem val_untwistedLieTwistEquiv (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    (untwistedLieTwistEquiv L hα x).val = L.twist x.val := rfl
@[simp, grind =] theorem val_untwistedLieTwistEquiv_symm (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    ((untwistedLieTwistEquiv L hα).symm x).val =
      (L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm x.val := rfl
@[simp, grind =] theorem untwistedLieTwistEquiv_toUntwistedLie (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : g) :
    untwistedLieTwistEquiv L hα (toUntwistedLie L.toHomLieAlgebra hα.toHomLie x) =
      toUntwistedLie L.toHomLieAlgebra hα.toHomLie (L.twist x) := rfl

/-- Commutation $\alpha(\delta(x)) = \delta(\alpha(x))$ on $\mathfrak{g}_0$. -/
theorem untwistedLieTwistEquiv_untwistedLieDeriv (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    untwistedLieTwistEquiv L hα (untwistedLieDeriv L hα x) =
      untwistedLieDeriv L hα (untwistedLieTwistEquiv L hα x) := by
  ext
  change L.toHomLieAlgebra.twist
      ((L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm (L.deriv x.val)) =
    (L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm (L.deriv (L.twist x.val))
  rw [L.toHomLieAlgebra.twist_twistEquiv_symm, L.deriv_twist]
  exact (L.toHomLieAlgebra.twistEquiv_symm_twist hα.toHomLie (L.deriv x.val)).symm
/-- Round-trip recovery $[x, y] = \alpha([x, y]_0)$ transported to `UntwistedLie`. -/
theorem toUntwistedLie_bracket (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (x y : g) :
    toUntwistedLie L.toHomLieAlgebra hα.toHomLie (L.bracket x y) =
      untwistedLieTwistEquiv L hα
        ⁅toUntwistedLie L.toHomLieAlgebra hα.toHomLie x,
          toUntwistedLie L.toHomLieAlgebra hα.toHomLie y⁆ := by
  ext; exact (L.toHomLieAlgebra.twist_twistEquiv_symm hα.toHomLie (L.bracket x y)).symm
/-- Round-trip recovery $d(x) = \alpha(\delta(x))$ on `g`. -/
theorem deriv_eq_twist_ofUntwistedLie_deriv (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : g) : L.deriv x = L.twist (ofUntwistedLie L.toHomLieAlgebra hα.toHomLie
      (untwistedLieDeriv L hα (toUntwistedLie L.toHomLieAlgebra hα.toHomLie x))) :=
  (L.toHomLieAlgebra.twist_twistEquiv_symm hα.toHomLie (L.deriv x)).symm
/-- Round-trip recovery $d(x) = \alpha(\delta(x))$ transported to `UntwistedLie`. -/
theorem toUntwistedLie_deriv (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (x : g) :
    toUntwistedLie L.toHomLieAlgebra hα.toHomLie (L.deriv x) =
      untwistedLieTwistEquiv L hα
        (untwistedLieDeriv L hα (toUntwistedLie L.toHomLieAlgebra hα.toHomLie x)) := by
  ext; exact (L.toHomLieAlgebra.twist_twistEquiv_symm hα.toHomLie (L.deriv x)).symm

/-- Every regular `HomLieDerAlgebra` `L` is canonically isomorphic via `toUntwistedLie` to the
Yau twist of $(\mathfrak{g}_0, \delta)$ along `untwistedLieTwistEquiv L hα`. -/
noncomputable def toTwistOfUntwistedLieEquiv (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    HomLieDerEquiv L
      (twistHomLieDerOfLie (untwistedLieDeriv L hα) (untwistedLieTwistEquiv L hα).toLieHom
        (untwistedLieTwistEquiv_untwistedLieDeriv L hα)) where
  toLinearEquiv := toUntwistedLie L.toHomLieAlgebra hα.toHomLie
  map_twist' _ := rfl
  map_bracket' x y := by exact toUntwistedLie_bracket L hα x y
  map_deriv' x := by exact toUntwistedLie_deriv L hα x
@[simp, grind =] theorem toTwistOfUntwistedLieEquiv_apply (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : g) :
    toTwistOfUntwistedLieEquiv L hα x = toUntwistedLie L.toHomLieAlgebra hα.toHomLie x := rfl

end UntwistedLie

/-! ### 2. Untwisting Regular Hom-Associative Algebras with α-Derivations -/

section UntwistedAssoc
variable {R : Type u} [CommRing R] {A : Type v} [AddCommGroup A] [Module R A]

/-- Linear equivalence $\alpha : A \simeq_R A$ of a regular `HomAssocDerAlgebra`. -/
noncomputable def HomAssocDerAlgebra.twistEquiv (H : HomAssocDerAlgebra R A) (hα : H.IsRegular) :
    A ≃ₗ[R] A := LinearEquiv.ofBijective H.twist hα
@[simp, grind =] theorem HomAssocDerAlgebra.twistEquiv_apply (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a : A) : H.twistEquiv hα a = H.twist a := rfl
@[simp, grind =] theorem HomAssocDerAlgebra.twist_twistEquiv_symm (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a : A) : H.twist ((H.twistEquiv hα).symm a) = a :=
  (H.twistEquiv hα).apply_symm_apply a
@[simp, grind =] theorem HomAssocDerAlgebra.twistEquiv_symm_twist (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a : A) : (H.twistEquiv hα).symm (H.twist a) = a :=
  (H.twistEquiv hα).symm_apply_apply a

/-- Right untwisting identity $a \, \alpha^{-1}(u) = \alpha^{-1}(\alpha(a) u)$. -/
theorem HomAssocDerAlgebra.mul_twistEquiv_symm_right (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a u : A) : H.mul a ((H.twistEquiv hα).symm u) =
      (H.twistEquiv hα).symm (H.mul (H.twist a) u) := by
  apply (H.twistEquiv hα).injective
  change H.twist (H.mul a ((H.twistEquiv hα).symm u)) =
    H.twist ((H.twistEquiv hα).symm (H.mul (H.twist a) u))
  rw [H.map_mul, H.twist_twistEquiv_symm, H.twist_twistEquiv_symm]

/-- Left untwisting identity $\alpha^{-1}(u) \, b = \alpha^{-1}(u \, \alpha(b))$. -/
theorem HomAssocDerAlgebra.mul_twistEquiv_symm_left (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (u b : A) : H.mul ((H.twistEquiv hα).symm u) b =
      (H.twistEquiv hα).symm (H.mul u (H.twist b)) := by
  apply (H.twistEquiv hα).injective
  change H.twist (H.mul ((H.twistEquiv hα).symm u) b) =
    H.twist ((H.twistEquiv hα).symm (H.mul u (H.twist b)))
  rw [H.map_mul, H.twist_twistEquiv_symm, H.twist_twistEquiv_symm]

/-- Commutation $D(\alpha^{-1}(a)) = \alpha^{-1}(D(a))$ in a regular `HomAssocDerAlgebra`. -/
theorem HomAssocDerAlgebra.deriv_twistEquiv_symm (H : HomAssocDerAlgebra R A) (hα : H.IsRegular)
    (a : A) : H.deriv ((H.twistEquiv hα).symm a) = (H.twistEquiv hα).symm (H.deriv a) := by
  apply (H.twistEquiv hα).injective
  change H.twist (H.deriv ((H.twistEquiv hα).symm a)) =
    H.twist ((H.twistEquiv hα).symm (H.deriv a))
  rw [← H.deriv_twist, H.twist_twistEquiv_symm, H.twist_twistEquiv_symm]

/-- Carrier wrapper for $(A, \ast) = (A, \alpha^{-1} \circ \mu)$. -/
@[ext] structure UntwistedAssoc (H : HomAssocDerAlgebra R A) (hα : H.IsRegular) where
  /-- Underlying element of `A`. -/
  val : A

namespace UntwistedAssoc
variable {H : HomAssocDerAlgebra R A} {hα : H.IsRegular}
instance : Zero (UntwistedAssoc H hα) := ⟨⟨0⟩⟩
instance : Add (UntwistedAssoc H hα) := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩
instance : Neg (UntwistedAssoc H hα) := ⟨fun a ↦ ⟨-a.val⟩⟩
instance : Sub (UntwistedAssoc H hα) := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩
instance : SMul ℕ (UntwistedAssoc H hα) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
instance : SMul ℤ (UntwistedAssoc H hα) := ⟨fun n a ↦ ⟨n • a.val⟩⟩
instance : SMul R (UntwistedAssoc H hα) := ⟨fun r a ↦ ⟨r • a.val⟩⟩
@[simp, grind =] theorem val_zero : (0 : UntwistedAssoc H hα).val = 0 := rfl
@[simp, grind =] theorem val_add (a b : UntwistedAssoc H hα) : (a + b).val = a.val + b.val := rfl
@[simp, grind =] theorem val_neg (a : UntwistedAssoc H hα) : (-a).val = -a.val := rfl
@[simp, grind =] theorem val_sub (a b : UntwistedAssoc H hα) : (a - b).val = a.val - b.val := rfl
@[simp, grind =]
theorem val_nsmul (n : ℕ) (a : UntwistedAssoc H hα) : (n • a).val = n • a.val := rfl
@[simp, grind =]
theorem val_zsmul (n : ℤ) (a : UntwistedAssoc H hα) : (n • a).val = n • a.val := rfl
@[simp, grind =]
theorem val_smul (r : R) (a : UntwistedAssoc H hα) : (r • a).val = r • a.val := rfl
instance : AddCommGroup (UntwistedAssoc H hα) :=
  { add_assoc := fun _ _ _ ↦ by ext; exact add_assoc _ _ _
    zero_add := fun _ ↦ by ext; exact zero_add _, add_zero := fun _ ↦ by ext; exact add_zero _
    nsmul := fun n a ↦ n • a, nsmul_zero := fun _ ↦ by ext; exact zero_smul ℕ _
    nsmul_succ := fun n _ ↦ by ext; exact succ_nsmul _ n
    zsmul := fun n a ↦ n • a, zsmul_zero' := fun _ ↦ by ext; exact zero_smul ℤ _
    zsmul_succ' := fun n _ ↦ by ext; exact SubNegMonoid.zsmul_succ' n _
    zsmul_neg' := fun n _ ↦ by ext; exact SubNegMonoid.zsmul_neg' n _
    neg_add_cancel := fun _ ↦ by ext; exact neg_add_cancel _
    add_comm := fun _ _ ↦ by ext; exact add_comm _ _
    sub_eq_add_neg := fun _ _ ↦ by ext; exact sub_eq_add_neg _ _ }
instance : Module R (UntwistedAssoc H hα) :=
  { one_smul := fun _ ↦ by ext; exact one_smul R _
    mul_smul := fun _ _ _ ↦ by ext; exact mul_smul _ _ _
    smul_zero := fun _ ↦ by ext; exact smul_zero _
    smul_add := fun _ _ _ ↦ by ext; exact smul_add _ _ _
    add_smul := fun _ _ _ ↦ by ext; exact add_smul _ _ _
    zero_smul := fun _ ↦ by ext; exact zero_smul R _ }
end UntwistedAssoc

/-- Canonical `R`-linear identification `A ≃ₗ[R] UntwistedAssoc H hα`. -/
def toUntwistedAssoc (H : HomAssocDerAlgebra R A) (hα : H.IsRegular) :
    A ≃ₗ[R] UntwistedAssoc H hα :=
  { toFun := fun a ↦ ⟨a⟩, invFun := fun a ↦ a.val, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
/-- Inverse `R`-linear identification `UntwistedAssoc H hα ≃ₗ[R] A`. -/
def ofUntwistedAssoc (H : HomAssocDerAlgebra R A) (hα : H.IsRegular) :
    UntwistedAssoc H hα ≃ₗ[R] A := (toUntwistedAssoc H hα).symm
@[simp, grind =] theorem val_toUntwistedAssoc (H : HomAssocDerAlgebra R A) (hα : H.IsRegular)
    (a : A) : (toUntwistedAssoc H hα a).val = a := rfl
@[simp, grind =] theorem ofUntwistedAssoc_apply (H : HomAssocDerAlgebra R A) (hα : H.IsRegular)
    (a : UntwistedAssoc H hα) : ofUntwistedAssoc H hα a = a.val := rfl
@[simp, grind =] theorem toUntwistedAssoc_symm (H : HomAssocDerAlgebra R A) (hα : H.IsRegular) :
    (toUntwistedAssoc H hα).symm = ofUntwistedAssoc H hα := rfl
@[simp, grind =] theorem ofUntwistedAssoc_symm (H : HomAssocDerAlgebra R A) (hα : H.IsRegular) :
    (ofUntwistedAssoc H hα).symm = toUntwistedAssoc H hα := rfl
@[simp, grind =] theorem ofUntwistedAssoc_toUntwistedAssoc (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a : A) : ofUntwistedAssoc H hα (toUntwistedAssoc H hα a) = a := rfl
@[grind =] theorem toUntwistedAssoc_ofUntwistedAssoc (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a : UntwistedAssoc H hα) :
    toUntwistedAssoc H hα (ofUntwistedAssoc H hα a) = a := rfl

namespace UntwistedAssoc
variable {H : HomAssocDerAlgebra R A} {hα : H.IsRegular}
noncomputable instance : Mul (UntwistedAssoc H hα) :=
  ⟨fun a b ↦ ⟨(H.twistEquiv hα).symm (H.mul a.val b.val)⟩⟩
@[simp, grind =] theorem val_mul (a b : UntwistedAssoc H hα) :
    (a * b).val = (H.twistEquiv hα).symm (H.mul a.val b.val) := rfl
noncomputable instance : NonUnitalRing (UntwistedAssoc H hα) where
  __ := (inferInstance : AddCommGroup (UntwistedAssoc H hα))
  left_distrib a b c := by ext; simp [map_add]
  right_distrib a b c := by ext; simp [map_add, LinearMap.add_apply]
  zero_mul a := by ext; simp
  mul_zero a := by ext; simp
  mul_assoc a b c := by
    ext; apply hα.injective; apply hα.injective
    simp only [val_mul, H.twist_twistEquiv_symm, H.map_mul]
    exact (H.mul_twist_assoc a.val b.val c.val).symm
instance : IsScalarTower R (UntwistedAssoc H hα) (UntwistedAssoc H hα) where
  smul_assoc r a b := by ext; simp [map_smul, LinearMap.smul_apply]
instance : SMulCommClass R (UntwistedAssoc H hα) (UntwistedAssoc H hα) where
  smul_comm r a b := by ext; simp [map_smul]
end UntwistedAssoc

@[simp, grind =] theorem toUntwistedAssoc_mul_apply (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a b : A) : toUntwistedAssoc H hα a * toUntwistedAssoc H hα b =
      toUntwistedAssoc H hα ((H.twistEquiv hα).symm (H.mul a b)) := rfl
/-- Recovery of the Hom-associative product from the untwisted product: $a b = \alpha(a \ast b)$. -/
theorem mul_eq_twist_ofUntwistedAssoc_mul (H : HomAssocDerAlgebra R A) (hα : H.IsRegular)
    (a b : A) : H.mul a b =
      H.twist (ofUntwistedAssoc H hα (toUntwistedAssoc H hα a * toUntwistedAssoc H hα b)) := by simp

/-- Untwisted associative derivation $\Delta := \alpha^{-1} \circ D$. -/
noncomputable def untwistedAssocDeriv (H : HomAssocDerAlgebra R A) (hα : H.IsRegular) :
    TauCeti.derivationLieAlgebra R (UntwistedAssoc H hα) :=
  ⟨{ toFun := fun a ↦ ⟨(H.twistEquiv hα).symm (H.deriv a.val)⟩
     map_add' := fun a b ↦ by ext; simp [map_add]
     map_smul' := fun r a ↦ by ext; simp [map_smul] },
   TauCeti.mem_derivationLieAlgebra.mpr fun a b ↦ by
     ext
     simp only [LinearMap.coe_mk, AddHom.coe_mk, UntwistedAssoc.val_mul, UntwistedAssoc.val_add]
     rw [H.deriv_twistEquiv_symm hα, H.deriv_mul, map_add, map_add,
       ← H.mul_twistEquiv_symm_left hα, ← H.mul_twistEquiv_symm_right hα]⟩
@[simp, grind =] theorem val_untwistedAssocDeriv (H : HomAssocDerAlgebra R A) (hα : H.IsRegular)
    (a : UntwistedAssoc H hα) : ((untwistedAssocDeriv H hα : Module.End R _) a).val =
      (H.twistEquiv hα).symm (H.deriv a.val) := rfl
@[simp, grind =] theorem untwistedAssocDeriv_toUntwistedAssoc (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a : A) :
    (untwistedAssocDeriv H hα : Module.End R _) (toUntwistedAssoc H hα a) =
      toUntwistedAssoc H hα ((H.twistEquiv hα).symm (H.deriv a)) := rfl
/-- Leibniz rule $\Delta(a \ast b) = \Delta(a) \ast b + a \ast \Delta(b)$. -/
theorem untwistedAssocDeriv_mul (H : HomAssocDerAlgebra R A) (hα : H.IsRegular)
    (a b : UntwistedAssoc H hα) :
    (untwistedAssocDeriv H hα : Module.End R _) (a * b) =
      (untwistedAssocDeriv H hα : Module.End R _) a * b +
        a * (untwistedAssocDeriv H hα : Module.End R _) b :=
  TauCeti.derivationLieAlgebra.leibniz (untwistedAssocDeriv H hα) a b

/-- The twisting endomorphism $\alpha$ viewed as a nonunital `R`-algebra automorphism of
`UntwistedAssoc H hα`. -/
noncomputable def untwistedAssocTwistEquiv (H : HomAssocDerAlgebra R A) (hα : H.IsRegular) :
    UntwistedAssoc H hα ≃ₙₐ[R] UntwistedAssoc H hα where
  toFun a := ⟨H.twist a.val⟩
  invFun a := ⟨(H.twistEquiv hα).symm a.val⟩
  left_inv a := by ext; exact H.twistEquiv_symm_twist hα a.val
  right_inv a := by ext; exact H.twist_twistEquiv_symm hα a.val
  map_mul' a b := by
    ext
    change H.twist ((H.twistEquiv hα).symm (H.mul a.val b.val)) =
      (H.twistEquiv hα).symm (H.mul (H.twist a.val) (H.twist b.val))
    rw [H.twist_twistEquiv_symm, ← H.map_mul, H.twistEquiv_symm_twist]
  map_add' a b := by ext; exact map_add H.twist a.val b.val
  map_smul' r a := by ext; exact map_smul H.twist r a.val
@[simp, grind =] theorem val_untwistedAssocTwistEquiv (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a : UntwistedAssoc H hα) :
    (untwistedAssocTwistEquiv H hα a).val = H.twist a.val := rfl
@[simp, grind =] theorem val_untwistedAssocTwistEquiv_symm (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a : UntwistedAssoc H hα) :
    ((untwistedAssocTwistEquiv H hα).symm a).val = (H.twistEquiv hα).symm a.val := rfl
@[simp, grind =] theorem untwistedAssocTwistEquiv_toUntwistedAssoc (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a : A) : untwistedAssocTwistEquiv H hα (toUntwistedAssoc H hα a) =
      toUntwistedAssoc H hα (H.twist a) := rfl

/-- Commutation $\alpha(\Delta(a)) = \Delta(\alpha(a))$ on `UntwistedAssoc H hα`. -/
theorem untwistedAssocTwistEquiv_untwistedAssocDeriv (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a : UntwistedAssoc H hα) :
    untwistedAssocTwistEquiv H hα ((untwistedAssocDeriv H hα : Module.End R _) a) =
      (untwistedAssocDeriv H hα : Module.End R _) (untwistedAssocTwistEquiv H hα a) := by
  ext
  change H.twist ((H.twistEquiv hα).symm (H.deriv a.val)) =
    (H.twistEquiv hα).symm (H.deriv (H.twist a.val))
  rw [H.twist_twistEquiv_symm, H.deriv_twist, H.twistEquiv_symm_twist]
/-- Round-trip recovery $a b = \alpha(a \ast b)$ transported to `UntwistedAssoc`. -/
theorem toUntwistedAssoc_mul (H : HomAssocDerAlgebra R A) (hα : H.IsRegular) (a b : A) :
    toUntwistedAssoc H hα (H.mul a b) =
      untwistedAssocTwistEquiv H hα (toUntwistedAssoc H hα a * toUntwistedAssoc H hα b) := by
  ext; exact (H.twist_twistEquiv_symm hα (H.mul a b)).symm
/-- Round-trip recovery $D(a) = \alpha(\Delta(a))$ on `A`. -/
theorem deriv_eq_twist_ofUntwistedAssoc_deriv (H : HomAssocDerAlgebra R A) (hα : H.IsRegular)
    (a : A) : H.deriv a = H.twist (ofUntwistedAssoc H hα
      ((untwistedAssocDeriv H hα : Module.End R _) (toUntwistedAssoc H hα a))) :=
  (H.twist_twistEquiv_symm hα (H.deriv a)).symm
/-- Round-trip recovery $D(a) = \alpha(\Delta(a))$ transported to `UntwistedAssoc`. -/
theorem toUntwistedAssoc_deriv (H : HomAssocDerAlgebra R A) (hα : H.IsRegular) (a : A) :
    toUntwistedAssoc H hα (H.deriv a) =
      untwistedAssocTwistEquiv H hα
        ((untwistedAssocDeriv H hα : Module.End R _) (toUntwistedAssoc H hα a)) := by
  ext; exact (H.twist_twistEquiv_symm hα (H.deriv a)).symm

/-- Every regular `HomAssocDerAlgebra` `H` is canonically isomorphic via `toUntwistedAssoc` to
the Yau twist of `(UntwistedAssoc H hα, untwistedAssocDeriv H hα)`. -/
noncomputable def toTwistOfUntwistedAssocEquiv (H : HomAssocDerAlgebra R A) (hα : H.IsRegular) :
    HomAssocDerEquiv H
      (twistHomAssocDerOfNonUnitalAlg (untwistedAssocDeriv H hα)
        (untwistedAssocTwistEquiv H hα).toNonUnitalAlgHom
        (untwistedAssocTwistEquiv_untwistedAssocDeriv H hα)) where
  toLinearEquiv := toUntwistedAssoc H hα
  map_twist' _ := rfl
  map_mul' a b := by exact toUntwistedAssoc_mul H hα a b
  map_deriv' a := by exact toUntwistedAssoc_deriv H hα a
@[simp, grind =] theorem toTwistOfUntwistedAssocEquiv_apply (H : HomAssocDerAlgebra R A)
    (hα : H.IsRegular) (a : A) :
    toTwistOfUntwistedAssocEquiv H hα a = toUntwistedAssoc H hα a := rfl
end UntwistedAssoc

/-! ### 3. Functoriality of Untwisting on Morphisms and Equivalences -/

section UntwistingFunctoriality
variable {R : Type u} [CommRing R] {A₁ : Type v} [AddCommGroup A₁] [Module R A₁]
variable {A₂ : Type w} [AddCommGroup A₂] [Module R A₂]
variable {H₁ : HomAssocDerAlgebra R A₁} {H₂ : HomAssocDerAlgebra R A₂}

/-- Morphisms between regular algebras intertwine $\alpha_1^{-1}$ and $\alpha_2^{-1}$. -/
theorem HomAssocDerHom.map_twistEquiv_symm (F : HomAssocDerHom H₁ H₂) (h₁ : H₁.IsRegular)
    (h₂ : H₂.IsRegular) (a : A₁) :
    F ((H₁.twistEquiv h₁).symm a) = (H₂.twistEquiv h₂).symm (F a) := by
  apply (H₂.twistEquiv h₂).injective
  change H₂.twist (F ((H₁.twistEquiv h₁).symm a)) = H₂.twist ((H₂.twistEquiv h₂).symm (F a))
  rw [← F.map_twist, H₁.twist_twistEquiv_symm, H₂.twist_twistEquiv_symm]

/-- Nonunital `R`-algebra homomorphism induced by `F : HomAssocDerHom H₁ H₂`. -/
noncomputable def untwistedAssocHom (F : HomAssocDerHom H₁ H₂) (h₁ : H₁.IsRegular)
    (h₂ : H₂.IsRegular) : UntwistedAssoc H₁ h₁ →ₙₐ[R] UntwistedAssoc H₂ h₂ where
  toFun a := ⟨F a.val⟩
  map_smul' r a := by ext; exact map_smul F r a.val
  map_zero' := by ext; exact map_zero F
  map_add' a b := by ext; exact map_add F a.val b.val
  map_mul' a b := by
    ext
    change F ((H₁.twistEquiv h₁).symm (H₁.mul a.val b.val)) =
      (H₂.twistEquiv h₂).symm (H₂.mul (F a.val) (F b.val))
    rw [F.map_twistEquiv_symm h₁ h₂, F.map_mul]
@[simp, grind =] theorem val_untwistedAssocHom (F : HomAssocDerHom H₁ H₂) (h₁ : H₁.IsRegular)
    (h₂ : H₂.IsRegular) (a : UntwistedAssoc H₁ h₁) :
    (untwistedAssocHom F h₁ h₂ a).val = F a.val := rfl
@[simp, grind =] theorem untwistedAssocHom_toUntwistedAssoc (F : HomAssocDerHom H₁ H₂)
    (h₁ : H₁.IsRegular) (h₂ : H₂.IsRegular) (a : A₁) :
    untwistedAssocHom F h₁ h₂ (toUntwistedAssoc H₁ h₁ a) = toUntwistedAssoc H₂ h₂ (F a) := rfl
@[simp] theorem untwistedAssocHom_id (h₁ : H₁.IsRegular) :
    untwistedAssocHom (HomAssocDerHom.id H₁) h₁ h₁ =
      NonUnitalAlgHom.id R (UntwistedAssoc H₁ h₁) := by ext; rfl
theorem untwistedAssocHom_comp {A₃ : Type*} [AddCommGroup A₃] [Module R A₃]
    {H₃ : HomAssocDerAlgebra R A₃} (G : HomAssocDerHom H₂ H₃) (F : HomAssocDerHom H₁ H₂)
    (h₁ : H₁.IsRegular) (h₂ : H₂.IsRegular) (h₃ : H₃.IsRegular) :
    untwistedAssocHom (G.comp F) h₁ h₃ =
      (untwistedAssocHom G h₂ h₃).comp (untwistedAssocHom F h₁ h₂) := by ext; rfl

/-- `untwistedAssocHom F h₁ h₂` intertwines `untwistedAssocDeriv H₁ h₁` and
`untwistedAssocDeriv H₂ h₂`. -/
theorem untwistedAssocHom_untwistedAssocDeriv (F : HomAssocDerHom H₁ H₂) (h₁ : H₁.IsRegular)
    (h₂ : H₂.IsRegular) (a : UntwistedAssoc H₁ h₁) :
    untwistedAssocHom F h₁ h₂ ((untwistedAssocDeriv H₁ h₁ : Module.End R _) a) =
      (untwistedAssocDeriv H₂ h₂ : Module.End R _) (untwistedAssocHom F h₁ h₂ a) := by
  ext
  change F ((H₁.twistEquiv h₁).symm (H₁.deriv a.val)) =
    (H₂.twistEquiv h₂).symm (H₂.deriv (F a.val))
  rw [F.map_twistEquiv_symm h₁ h₂, F.map_deriv]
/-- `untwistedAssocHom F h₁ h₂` intertwines `untwistedAssocTwistEquiv H₁ h₁` and
`untwistedAssocTwistEquiv H₂ h₂`. -/
theorem untwistedAssocHom_untwistedAssocTwistEquiv (F : HomAssocDerHom H₁ H₂)
    (h₁ : H₁.IsRegular) (h₂ : H₂.IsRegular) (a : UntwistedAssoc H₁ h₁) :
    untwistedAssocHom F h₁ h₂ (untwistedAssocTwistEquiv H₁ h₁ a) =
      untwistedAssocTwistEquiv H₂ h₂ (untwistedAssocHom F h₁ h₂ a) := by
  ext; exact F.map_twist a.val

/-- Nonunital `R`-algebra equivalence induced by `E : HomAssocDerEquiv H₁ H₂`. -/
noncomputable def untwistedAssocEquiv (E : HomAssocDerEquiv H₁ H₂) (h₁ : H₁.IsRegular)
    (h₂ : H₂.IsRegular) : UntwistedAssoc H₁ h₁ ≃ₙₐ[R] UntwistedAssoc H₂ h₂ :=
  nonUnitalAlgEquivOfHom
    (untwistedAssocHom E.toHomAssocDerHom h₁ h₂) (untwistedAssocHom E.symm.toHomAssocDerHom h₂ h₁)
    (by rw [← untwistedAssocHom_comp]
        have hid : E.toHomAssocDerHom.comp E.symm.toHomAssocDerHom = HomAssocDerHom.id H₂ :=
          HomAssocDerHom.ext (LinearMap.ext fun b ↦ E.apply_symm_apply b)
        rw [hid, untwistedAssocHom_id])
    (by rw [← untwistedAssocHom_comp]
        have hid : E.symm.toHomAssocDerHom.comp E.toHomAssocDerHom = HomAssocDerHom.id H₁ :=
          HomAssocDerHom.ext (LinearMap.ext fun a ↦ E.symm_apply_apply a)
        rw [hid, untwistedAssocHom_id])
@[simp, grind =] theorem untwistedAssocEquiv_apply (E : HomAssocDerEquiv H₁ H₂)
    (h₁ : H₁.IsRegular) (h₂ : H₂.IsRegular) (a : UntwistedAssoc H₁ h₁) :
    untwistedAssocEquiv E h₁ h₂ a = untwistedAssocHom E.toHomAssocDerHom h₁ h₂ a := rfl
@[simp, grind =] theorem val_untwistedAssocEquiv (E : HomAssocDerEquiv H₁ H₂)
    (h₁ : H₁.IsRegular) (h₂ : H₂.IsRegular) (a : UntwistedAssoc H₁ h₁) :
    (untwistedAssocEquiv E h₁ h₂ a).val = E a.val := rfl
@[simp, grind =] theorem untwistedAssocEquiv_symm (E : HomAssocDerEquiv H₁ H₂)
    (h₁ : H₁.IsRegular) (h₂ : H₂.IsRegular) :
    (untwistedAssocEquiv E h₁ h₂).symm = untwistedAssocEquiv E.symm h₂ h₁ := rfl
@[simp, grind =] theorem untwistedAssocEquiv_toUntwistedAssoc (E : HomAssocDerEquiv H₁ H₂)
    (h₁ : H₁.IsRegular) (h₂ : H₂.IsRegular) (a : A₁) :
    untwistedAssocEquiv E h₁ h₂ (toUntwistedAssoc H₁ h₁ a) = toUntwistedAssoc H₂ h₂ (E a) := rfl

/-- `untwistedAssocEquiv E h₁ h₂` intertwines `untwistedAssocDeriv H₁ h₁` and
`untwistedAssocDeriv H₂ h₂`. -/
theorem untwistedAssocEquiv_untwistedAssocDeriv (E : HomAssocDerEquiv H₁ H₂) (h₁ : H₁.IsRegular)
    (h₂ : H₂.IsRegular) (a : UntwistedAssoc H₁ h₁) :
    untwistedAssocEquiv E h₁ h₂ ((untwistedAssocDeriv H₁ h₁ : Module.End R _) a) =
      (untwistedAssocDeriv H₂ h₂ : Module.End R _) (untwistedAssocEquiv E h₁ h₂ a) :=
  untwistedAssocHom_untwistedAssocDeriv E.toHomAssocDerHom h₁ h₂ a

/-- `untwistedAssocEquiv E h₁ h₂` intertwines `untwistedAssocTwistEquiv H₁ h₁` and
`untwistedAssocTwistEquiv H₂ h₂`. -/
theorem untwistedAssocEquiv_untwistedAssocTwistEquiv (E : HomAssocDerEquiv H₁ H₂)
    (h₁ : H₁.IsRegular) (h₂ : H₂.IsRegular) (a : UntwistedAssoc H₁ h₁) :
    untwistedAssocEquiv E h₁ h₂ (untwistedAssocTwistEquiv H₁ h₁ a) =
      untwistedAssocTwistEquiv H₂ h₂ (untwistedAssocEquiv E h₁ h₂ a) :=
  untwistedAssocHom_untwistedAssocTwistEquiv E.toHomAssocDerHom h₁ h₂ a

end UntwistingFunctoriality

/-! ### 4. Filtration Preservation on $\mathcal{U}^+(M)$ -/

section FiltrationPreservation
variable {R : Type u} [CommRing R]
variable {M₁ : Type v} [LieRing M₁] [LieAlgebra R M₁] {M₂ : Type w} [LieRing M₂] [LieAlgebra R M₂]

/-- Every lifted Lie algebra homomorphism `mapPos f : U⁺(M₁) →ₙₐ[R] U⁺(M₂)` preserves the PBW
filtration submodules `filtrationPosSubmodule`. -/
theorem mapPos_mem_filtrationPosSubmodule (f : M₁ →ₗ⁅R⁆ M₂) {p : ℕ}
    {u : NonUnitalUniversalEnveloping R M₁} (hu : u ∈ filtrationPosSubmodule R M₁ p) :
    mapPos f u ∈ filtrationPosSubmodule R M₂ p := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hu
  rintro _ ⟨l, hne, hlen, rfl⟩
  have hcongr : ∀ {xs ys : List (NonUnitalUniversalEnveloping R M₂)} (hxy : xs = ys)
      (hx : xs ≠ []) (hy : ys ≠ []),
      nonEmptyProd xs hx = nonEmptyProd ys hy := by rintro xs _ rfl _ _; rfl
  have hmap := NonUnitalAlgHom.map_nonEmptyProd (mapPos f)
    (l.map (ιPosLinear R M₁)) (by simpa using hne)
  have hlist : (l.map (ιPosLinear R M₁)).map (mapPos f) = (l.map f).map (ιPosLinear R M₂) := by
    simp only [List.map_map, Function.comp_def, mapPos_ιPosLinear]
  have hne' : l.map f ≠ [] := by simpa using hne
  rw [hmap, hcongr hlist _ (by simpa using hne')]
  exact nonEmptyProd_ιPosLinear_mem_filtrationPosSubmodule R M₂ (l.map f) hne'
    (by simpa using hlen)

/-- Every lifted Lie algebra equivalence `mapPosEquiv e : U⁺(M₁) ≃ₙₐ[R] U⁺(M₂)` preserves and
reflects membership in `filtrationPosSubmodule`. -/
@[grind =] theorem mapPosEquiv_mem_filtrationPosSubmodule_iff (e : M₁ ≃ₗ⁅R⁆ M₂) {p : ℕ}
    (u : NonUnitalUniversalEnveloping R M₁) :
    mapPosEquiv e u ∈ filtrationPosSubmodule R M₂ p ↔ u ∈ filtrationPosSubmodule R M₁ p := by
  refine ⟨fun h ↦ ?_, fun h ↦ mapPos_mem_filtrationPosSubmodule (e : M₁ →ₗ⁅R⁆ M₂) h⟩
  have hsymm := mapPos_mem_filtrationPosSubmodule (e.symm : M₂ →ₗ⁅R⁆ M₁) h
  change (mapPosEquiv e).symm (mapPosEquiv e u) ∈ filtrationPosSubmodule R M₁ p at hsymm
  rwa [(mapPosEquiv e).symm_apply_apply] at hsymm

/-- Submodule image equality `(F_p U⁺(M₁)).map (mapPosEquiv e) = F_p U⁺(M₂)`. -/
theorem map_filtrationPosSubmodule_mapPosEquiv (e : M₁ ≃ₗ⁅R⁆ M₂) (p : ℕ) :
    (filtrationPosSubmodule R M₁ p).map
        (nonUnitalAlgEquivToLinearEquiv (mapPosEquiv e)).toLinearMap =
      filtrationPosSubmodule R M₂ p := by
  ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe, nonUnitalAlgEquivToLinearEquiv_apply]
  refine ⟨by rintro ⟨u, hu, rfl⟩; exact (mapPosEquiv_mem_filtrationPosSubmodule_iff e u).mpr hu,
    fun hv ↦ ⟨(mapPosEquiv e).symm v, ?_, (mapPosEquiv e).apply_symm_apply v⟩⟩
  rw [← mapPosEquiv_mem_filtrationPosSubmodule_iff e ((mapPosEquiv e).symm v),
    (mapPosEquiv e).apply_symm_apply]; exact hv

private theorem envelopingDerivPos_nonEmptyProd_mem {M : Type v} [LieRing M] [LieAlgebra R M]
    (δ : LieDerivation R M M) (l : List M) (hne : l ≠ []) :
    (envelopingDerivPos δ : Module.End R (NonUnitalUniversalEnveloping R M))
        (nonEmptyProd (l.map (ιPosLinear R M)) (by simpa using hne)) ∈
      filtrationPosSubmodule R M l.length := by
  induction l with
  | nil => exact absurd rfl hne
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.map_cons, List.map_nil, nonEmptyProd_singleton, List.length_singleton,
        envelopingDerivPos_ιPosLinear]
      exact ιPosLinear_mem_filtrationPosSubmodule_one R M (δ x)
    | cons y ys =>
      have htail : y :: ys ≠ [] := List.cons_ne_nil y ys
      simp only [List.map_cons, nonEmptyProd_cons_cons]
      rw [TauCeti.derivationLieAlgebra.leibniz (envelopingDerivPos δ),
        envelopingDerivPos_ιPosLinear]
      have h1 := filtrationPosSubmodule_mul_mem R M
        (ιPosLinear_mem_filtrationPosSubmodule_one R M (δ x))
        (nonEmptyProd_ιPosLinear_mem_filtrationPosSubmodule R M (y :: ys) htail le_rfl)
      have h2 := filtrationPosSubmodule_mul_mem R M
        (ιPosLinear_mem_filtrationPosSubmodule_one R M x) (ih htail)
      have hlen_eq : (x :: y :: ys).length = 1 + (y :: ys).length := by simp [Nat.add_comm]
      rw [hlen_eq]; exact add_mem h1 h2

/-- Every lifted Lie derivation `envelopingDerivPos δ ∈ Der_R(U⁺(M))` preserves the PBW
filtration submodules `filtrationPosSubmodule R M p`. -/
theorem envelopingDerivPos_mem_filtrationPosSubmodule {M : Type v} [LieRing M] [LieAlgebra R M]
    (δ : LieDerivation R M M) {p : ℕ} {u : NonUnitalUniversalEnveloping R M}
    (hu : u ∈ filtrationPosSubmodule R M p) :
    (envelopingDerivPos δ : Module.End R (NonUnitalUniversalEnveloping R M)) u ∈
      filtrationPosSubmodule R M p := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hu
  rintro _ ⟨l, hne, hlen, rfl⟩
  exact filtrationPosSubmodule_mono R M hlen (envelopingDerivPos_nonEmptyProd_mem δ l hne)

end FiltrationPreservation

/-! ### 5. Classical Yau Twist $\mathcal{U}^+(\mathfrak{g}_0)^\alpha$ and Canonical Morphism -/

section ClassicalYauTwist
variable {R : Type u} {g : Type v} [CommRing R] [AddCommGroup g] [Module R g]

/-- Lifted nonunital `R`-algebra automorphism
$\widetilde{\alpha} : \mathcal{U}^+(\mathfrak{g}_0) \simeq \mathcal{U}^+(\mathfrak{g}_0)$. -/
noncomputable def classicalUntwistedAut (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) ≃ₙₐ[R]
      NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) :=
  mapPosEquiv (untwistedLieTwistEquiv L hα)
@[grind =] theorem classicalUntwistedAut_ιPosLinear (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    classicalUntwistedAut L hα (ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) x) =
      ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) (untwistedLieTwistEquiv L hα x) :=
  mapPosEquiv_ιPosLinear (untwistedLieTwistEquiv L hα) x

/-- Lifted `R`-derivation $\widetilde{\delta} \in \mathrm{Der}_R(\mathcal{U}^+(\mathfrak{g}_0))$. -/
noncomputable def classicalUntwistedDeriv (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    TauCeti.derivationLieAlgebra R
      (NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :=
  envelopingDerivPos (untwistedLieDeriv L hα)
@[grind =] theorem classicalUntwistedDeriv_ιPosLinear (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    (classicalUntwistedDeriv L hα : Module.End R _)
        (ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) x) =
      ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) (untwistedLieDeriv L hα x) :=
  envelopingDerivPos_ιPosLinear (untwistedLieDeriv L hα) x

/-- Commutation $\widetilde{\alpha}(\widetilde{\delta}(u)) =
\widetilde{\delta}(\widetilde{\alpha}(u))$ on $\mathcal{U}^+(\mathfrak{g}_0)$. -/
theorem classicalUntwistedAut_classicalUntwistedDeriv (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular)
    (u : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    classicalUntwistedAut L hα ((classicalUntwistedDeriv L hα : Module.End R _) u) =
      (classicalUntwistedDeriv L hα : Module.End R _) (classicalUntwistedAut L hα u) :=
  mapPosEquiv_envelopingDerivPos (untwistedLieTwistEquiv L hα) (untwistedLieDeriv L hα)
    (untwistedLieTwistEquiv_untwistedLieDeriv L hα) u

/-- Yau-twisted classical nonunital universal enveloping algebra
$\mathcal{U}^+(\mathfrak{g}_0)^\alpha = (\mathcal{U}^+(\mathfrak{g}_0), \cdot_\alpha,
\widetilde{\alpha}, \widetilde{d})$. -/
noncomputable def twistedClassicalEnveloping (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    HomAssocDerAlgebra R
      (NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :=
  twistHomAssocDerOfNonUnitalAlg (classicalUntwistedDeriv L hα)
    (classicalUntwistedAut L hα).toNonUnitalAlgHom
    (classicalUntwistedAut_classicalUntwistedDeriv L hα)
@[simp, grind =] theorem twistedClassicalEnveloping_twist_apply (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular)
    (u : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    (twistedClassicalEnveloping L hα).twist u = classicalUntwistedAut L hα u := rfl
@[simp, grind =] theorem twistedClassicalEnveloping_mul_apply (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular)
    (u v : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    (twistedClassicalEnveloping L hα).mul u v = classicalUntwistedAut L hα (u * v) := rfl
@[simp, grind =] theorem twistedClassicalEnveloping_deriv_apply (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular)
    (u : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    (twistedClassicalEnveloping L hα).deriv u =
      classicalUntwistedAut L hα ((classicalUntwistedDeriv L hα : Module.End R _) u) := rfl

/-- Regularity of $\mathcal{U}^+(\mathfrak{g}_0)^\alpha$: $\widetilde{\alpha}$ is bijective. -/
theorem isRegular_twistedClassicalEnveloping (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    (twistedClassicalEnveloping L hα).IsRegular :=
  EquivLike.bijective (classicalUntwistedAut L hα)

/-- Preservation of `filtrationPosSubmodule` under
$\widetilde{d} = \widetilde{\alpha} \circ \widetilde{\delta}$. -/
theorem twistedClassicalEnveloping_deriv_mem_filtrationPosSubmodule (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) {p : ℕ}
    {u : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)}
    (hu : u ∈ filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p) :
    (twistedClassicalEnveloping L hα).deriv u ∈
      filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p := by
  rw [twistedClassicalEnveloping_deriv_apply, classicalUntwistedAut,
    mapPosEquiv_mem_filtrationPosSubmodule_iff]
  exact envelopingDerivPos_mem_filtrationPosSubmodule (untwistedLieDeriv L hα) hu

/-- Canonical morphism $\iota_0 : (\mathfrak{g}, [\cdot, \cdot], \alpha, d) \to
HLie_{\mathrm{Der}_\alpha}(\mathcal{U}^+(\mathfrak{g}_0)^\alpha)$ in
$\mathbf{HomLieDer}_\alpha$. -/
noncomputable def ιTwistedClassical (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    HomLieDerHom L (commutatorHomLieDer (twistedClassicalEnveloping L hα)) where
  toLinearMap :=
    (ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)).comp
      (toUntwistedLie L.toHomLieAlgebra hα.toHomLie).toLinearMap
  map_twist' x := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, commutatorHomLieDer_twist_apply,
      twistedClassicalEnveloping_twist_apply, classicalUntwistedAut_ιPosLinear,
      untwistedLieTwistEquiv_toUntwistedLie]
  map_bracket' x y := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, commutatorHomLieDer_bracket_apply,
      twistedClassicalEnveloping_mul_apply]
    rw [← map_sub, ιPosLinear_mul_sub_mul, classicalUntwistedAut_ιPosLinear,
      ← toUntwistedLie_bracket]
  map_deriv' x := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, commutatorHomLieDer_deriv_apply,
      twistedClassicalEnveloping_deriv_apply, classicalUntwistedDeriv_ιPosLinear,
      classicalUntwistedAut_ιPosLinear, ← toUntwistedLie_deriv]
@[simp, grind =] theorem ιTwistedClassical_apply (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : g) :
    ιTwistedClassical L hα x =
      ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)
        (toUntwistedLie L.toHomLieAlgebra hα.toHomLie x) := rfl
private theorem twistEquiv_symm_twistedClassicalEnveloping (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular)
    (u : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    ((twistedClassicalEnveloping L hα).twistEquiv
        (isRegular_twistedClassicalEnveloping L hα)).symm (classicalUntwistedAut L hα u) = u :=
  (twistedClassicalEnveloping L hα).twistEquiv_symm_twist
    (isRegular_twistedClassicalEnveloping L hα) u

/-- Untwisting $\mathcal{U}^+(\mathfrak{g}_0)^\alpha$ recovers $\mathcal{U}^+(\mathfrak{g}_0)$
via the identity map on underlying elements. -/
noncomputable def untwistedTwistedClassicalEquiv (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    UntwistedAssoc (twistedClassicalEnveloping L hα)
        (isRegular_twistedClassicalEnveloping L hα) ≃ₙₐ[R]
      NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) :=
  { toFun := fun u ↦ u.val, invFun := fun v ↦ ⟨v⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_mul' := fun u v ↦ by exact twistEquiv_symm_twistedClassicalEnveloping L hα (u.val * v.val)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem untwistedTwistedClassicalEquiv_apply (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular)
    (u : UntwistedAssoc (twistedClassicalEnveloping L hα)
      (isRegular_twistedClassicalEnveloping L hα)) :
    untwistedTwistedClassicalEquiv L hα u = u.val := rfl
@[simp, grind =] theorem val_untwistedTwistedClassicalEquiv_symm (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular)
    (v : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    ((untwistedTwistedClassicalEquiv L hα).symm v).val = v := rfl
@[simp, grind =] theorem untwistedTwistedClassicalEquiv_toUntwistedAssoc
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (v : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    untwistedTwistedClassicalEquiv L hα
        (toUntwistedAssoc (twistedClassicalEnveloping L hα)
          (isRegular_twistedClassicalEnveloping L hα) v) = v := rfl

/-- `untwistedTwistedClassicalEquiv L hα` intertwines `untwistedAssocDeriv` on
$\mathcal{U}^+(\mathfrak{g}_0)^\alpha$ with `classicalUntwistedDeriv L hα`. -/
theorem untwistedTwistedClassicalEquiv_untwistedAssocDeriv (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular)
    (u : UntwistedAssoc (twistedClassicalEnveloping L hα)
      (isRegular_twistedClassicalEnveloping L hα)) :
    untwistedTwistedClassicalEquiv L hα
        ((untwistedAssocDeriv (twistedClassicalEnveloping L hα)
          (isRegular_twistedClassicalEnveloping L hα) : Module.End R _) u) =
      (classicalUntwistedDeriv L hα : Module.End R _)
        (untwistedTwistedClassicalEquiv L hα u) :=
  twistEquiv_symm_twistedClassicalEnveloping L hα
    ((classicalUntwistedDeriv L hα : Module.End R _) u.val)

/-- `untwistedTwistedClassicalEquiv L hα` intertwines `untwistedAssocTwistEquiv` on
$\mathcal{U}^+(\mathfrak{g}_0)^\alpha$ with `classicalUntwistedAut L hα`. -/
theorem untwistedTwistedClassicalEquiv_untwistedAssocTwistEquiv (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular)
    (u : UntwistedAssoc (twistedClassicalEnveloping L hα)
      (isRegular_twistedClassicalEnveloping L hα)) :
    untwistedTwistedClassicalEquiv L hα
        (untwistedAssocTwistEquiv (twistedClassicalEnveloping L hα)
          (isRegular_twistedClassicalEnveloping L hα) u) =
      classicalUntwistedAut L hα (untwistedTwistedClassicalEquiv L hα u) := rfl

end ClassicalYauTwist

/-! ### 6. Benchmark Verification on the 3-Dimensional Heisenberg Hom-Lie Algebra -/

section HeisenbergVerification
variable (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜]

/-- Untwisting the regular 3-dimensional Heisenberg `HomLieDerAlgebra` produces a non-abelian Lie
algebra ($[x, y]_0 \ne 0$). -/
theorem heisenberg_untwistedLie_bracket_x_y_ne_zero :
    ⁅toUntwistedLie (heisenbergHomLieDer 𝕜).toHomLieAlgebra
        (heisenbergHomLieDer_isRegular 𝕜).toHomLie heisenbergX,
      toUntwistedLie (heisenbergHomLieDer 𝕜).toHomLieAlgebra
        (heisenbergHomLieDer_isRegular 𝕜).toHomLie heisenbergY⁆ ≠ 0 := by
  intro h0
  have hb := bracket_eq_twist_ofUntwistedLie_lie (heisenbergHomLieDer 𝕜).toHomLieAlgebra
    (heisenbergHomLieDer_isRegular 𝕜).toHomLie heisenbergX heisenbergY
  change (heisenbergHomLieDer 𝕜).bracket heisenbergX heisenbergY = _ at hb
  rw [h0, map_zero, map_zero, heisenbergHomLieDer_bracket_x_y, ← heisenbergBasis_two (𝕜 := 𝕜),
    smul_eq_zero] at hb
  exact hb.elim (by norm_num) ((heisenbergBasis 𝕜).ne_zero 2)

/-- Non-triviality witness for `twistedClassicalEnveloping` and `ιTwistedClassical` on the
3-dimensional Heisenberg Hom-Lie algebra: $[\iota_0(x), \iota_0(y)] \ne 0$. -/
theorem heisenberg_ιTwistedClassical_bracket_ne_zero :
    (commutatorHomLieDer
        (twistedClassicalEnveloping (heisenbergHomLieDer 𝕜)
          (heisenbergHomLieDer_isRegular 𝕜))).bracket
        (ιTwistedClassical (heisenbergHomLieDer 𝕜) (heisenbergHomLieDer_isRegular 𝕜) heisenbergX)
        (ιTwistedClassical (heisenbergHomLieDer 𝕜) (heisenbergHomLieDer_isRegular 𝕜)
          heisenbergY) ≠ 0 := by
  rw [← (ιTwistedClassical (heisenbergHomLieDer 𝕜) (heisenbergHomLieDer_isRegular 𝕜)).map_bracket,
    heisenbergHomLieDer_bracket_x_y]
  intro hzero
  have hι_inj := ιPosLinear_injective 𝕜
    (UntwistedLie (heisenbergHomLieDer 𝕜).toHomLieAlgebra
      (heisenbergHomLieDer_isRegular 𝕜).toHomLie)
  have h0 :
      toUntwistedLie (heisenbergHomLieDer 𝕜).toHomLieAlgebra
        (heisenbergHomLieDer_isRegular 𝕜).toHomLie
        ((6 : 𝕜) • (heisenbergZ : HeisenbergLie 𝕜)) = 0 :=
    hι_inj ((ιTwistedClassical_apply _ _ _).symm.trans (hzero.trans (map_zero _).symm))
  have hz : (6 : 𝕜) • (heisenbergZ : HeisenbergLie 𝕜) = 0 := by
    simpa using congrArg (ofUntwistedLie (heisenbergHomLieDer 𝕜).toHomLieAlgebra
      (heisenbergHomLieDer_isRegular 𝕜).toHomLie) h0
  rw [← heisenbergBasis_two (𝕜 := 𝕜), smul_eq_zero] at hz
  exact hz.elim (by norm_num) ((heisenbergBasis 𝕜).ne_zero 2)

end HeisenbergVerification

end Papers.arxiv_2609_23522
