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

public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Papers.arxiv_2609_23522.EnvelopingAlgebra
public import Papers.arxiv_2609_23522.Untwisting

import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Regular Comparison Isomorphism and the PBW Theorem

Comparison isomorphism in $\mathbf{HomAsDer}_\alpha$ between the universal enveloping algebra
$(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U)$ of a regular Hom-Lie algebra with
an $\alpha$-derivation and the Yau-twisted classical nonunital universal enveloping algebra
$\mathcal{U}^+(\mathfrak{g}_0)^\alpha$, untwisted comparison isomorphism
$(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *, \Delta_U) \cong
(\mathcal{U}^+(\mathfrak{g}_0), \cdot, \widetilde{\delta})$, commutativity of the regular
enveloping-and-untwisting framework, transported Poincaré–Birkhoff–Witt filtration and associated
graded isomorphism $\mathrm{gr}(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *) \cong
S^+(\mathfrak{g}_0)$, ordered $*$-monomial PBW bases under standard Lean axioms, involutive
specialization, and benchmark verification on the 3-dimensional twisted Heisenberg Hom-Lie algebra.

## Main declarations

- `UntwistedEnveloping`, `untwistedEnvelopingDeriv`, `untwistedCarrierDeriv`: untwisted associative
  enveloping algebra $(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *)$ with $u * v = \alpha_U^{-1}(uv)$
  and untwisted derivation $\Delta_U = \alpha_U^{-1} \circ D_U$.
- `regularComparisonHom`, `regularInverseUntwistedHom`, `regularComparisonInvHom`,
  `regularComparisonEquiv`, `existsUnique_regularComparisonHom`, `regularComparisonEquiv_unique`:
  unique canonical isomorphism $\Phi : (\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U,
  D_U) \xrightarrow{\sim} \mathcal{U}^+(\mathfrak{g}_0)^\alpha$ in $\mathbf{HomAsDer}_\alpha$ with
  $\Phi \circ \iota_U = \iota_0$.
- `regularUntwistedComparisonEquiv`, `regularUntwistedComparisonEquiv_untwistedEnvelopingDeriv`,
  `regularUntwistedComparisonEquiv_untwistedAssocTwistEquiv`, `regularFramework_top_comm`,
  `regularFramework_bottom_comm`: untwisted isomorphism $\Phi^\sharp :
  (\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *, \Delta_U) \xrightarrow{\sim}
  (\mathcal{U}^+(\mathfrak{g}_0), \cdot, \widetilde{\delta})$ and commutativity of all squares of
  the regular enveloping-and-untwisting diagram.
- `regularPBWFiltrationSubmodule`, `regularUntwistedFiltration`,
  `regularUntwistedFiltration_step_eq_span`, `twist_mem_regularPBWFiltrationSubmodule`,
  `untwistedDeriv_mem_regularUntwistedFiltration`,
  `untwistedCarrierDeriv_mem_regularPBWFiltrationSubmodule`,
  `deriv_mem_regularPBWFiltrationSubmodule`: transported PBW filtration
  $F_p \mathcal{U}_{\mathrm{m}}(\mathfrak{g}) = \Phi^{-1}(F_p \mathcal{U}^+(\mathfrak{g}_0))$, its
  intrinsic $*$-word span characterization, and preservation under $\alpha_U$, $\Delta_U$, and
  $D_U$.
- `ιEnveloping_injective`, `regularPBWGradedEquiv`, `regularPBWGradedPieceEquiv`,
  `OrderedPosWord`, `orderedPosWordEquivFinsupp`, `regularUntwistedStarMonomial`,
  `regularStarMonomial`, `regularPBWWordBasis`, `regularFinPBWBasis`, `regularFinrankPBWBasis`:
  injectivity of $\iota_U$, graded algebra isomorphism
  $\mathrm{gr}(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *) \cong S^+(\mathfrak{g}_0)$, degreewise
  identification $F_p / F_{p - 1} \cong S^p(\mathfrak{g}_0)$, and ordered $*$-monomial PBW bases.
- `HomLieDerAlgebra.isRegular_of_involutive`, `involutiveComparisonEquiv`,
  `involutivePBWGradedEquiv`, `involutiveFinPBWBasis`: specialization to involutive Hom-Lie
  algebras ($\alpha^2 = \mathrm{id}$).
- `heisenberg_ιEnveloping_injective`, `heisenberg_ιEnveloping_x_ne_zero`,
  `heisenberg_untwisted_star_mul_ne_comm`, `heisenberg_enveloping_mul_ne_comm`,
  `heisenbergEnvelopingPBWBasis`: concrete intended-domain verification on the 3-dimensional
  twisted Heisenberg Hom-Lie algebra.

## Source correspondence

- `UEHom.tex`, Section 1, Figure 1 (`\label{fig:regular-framework}`,
  lines 220–295): `regularComparisonEquiv`, `regularUntwistedComparisonEquiv`,
  `regularFramework_top_comm`, `regularFramework_bottom_comm`,
  `regularUntwistedComparisonEquiv_untwistedEnvelopingDeriv`,
  `regularUntwistedComparisonEquiv_untwistedAssocTwistEquiv`.
- `UEHom.tex`, Section 4.2 (`\label{thm:regular-comparison}`,
  lines 1826–1929): `UntwistedEnveloping`, `untwistedEnvelopingDeriv`, `regularComparisonHom`,
  `regularInverseUntwistedHom`, `regularComparisonInvHom`, `regularComparisonEquiv`,
  `existsUnique_regularComparisonHom`, `regularComparisonEquiv_unique`,
  `regularUntwistedComparisonEquiv`.
- `UEHom.tex`, Section 4.3 (`\label{cor:regular-pbw}`,
  lines 1967–2041): `regularPBWFiltrationSubmodule`, `regularUntwistedFiltration`,
  `regularUntwistedFiltration_step_eq_span`, `twist_mem_regularPBWFiltrationSubmodule`,
  `untwistedDeriv_mem_regularUntwistedFiltration`, `deriv_mem_regularPBWFiltrationSubmodule`,
  `ιEnveloping_injective`, `regularPBWGradedEquiv`, `regularPBWGradedPieceEquiv`,
  `OrderedPosWord`, `regularStarMonomial`, `regularPBWWordBasis`, `regularFinPBWBasis`.
- `UEHom.tex`, Section 4.3 (`\label{rem:pbw-comparison}`,
  lines 2043–2050): `HomLieAlgebra.isRegular_of_involutive`,
  `HomLieDerAlgebra.isRegular_of_involutive`, `involutiveComparisonEquiv`,
  `involutivePBWGradedEquiv`, `involutiveFinPBWBasis`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped DirectSum NonUnitalAlgEquiv

namespace Papers.arxiv_2609_23522

universe u v w

/-! ### 1. Regular Comparison Isomorphism and Untwisting Framework -/

section RegularComparison
variable {R : Type u} [CommRing R] {g : Type v} [AddCommGroup g] [Module R g]

/-- Untwisted universal enveloping algebra $(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *)$ of a
regular `HomLieDerAlgebra` `L`, with associative product $u * v = \alpha_U^{-1}(uv)$. -/
abbrev UntwistedEnveloping (L : HomLieDerAlgebra R g) (hα : L.IsRegular) : Type (max u v) :=
  UntwistedAssoc (universalEnvelopingHomAlg L) (isRegular_universalEnvelopingHomAlg hα)

/-- Untwisted associative derivation $\Delta_U := \alpha_U^{-1} \circ D_U$ on
`UntwistedEnveloping L hα`. -/
noncomputable def untwistedEnvelopingDeriv (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    TauCeti.derivationLieAlgebra R (UntwistedEnveloping L hα) :=
  untwistedAssocDeriv (universalEnvelopingHomAlg L) (isRegular_universalEnvelopingHomAlg hα)
theorem untwistedEnvelopingDeriv_def (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    untwistedEnvelopingDeriv L hα =
      untwistedAssocDeriv (universalEnvelopingHomAlg L)
        (isRegular_universalEnvelopingHomAlg hα) := rfl

/-- Untwisted derivation $\Delta_U := \alpha_U^{-1} \circ D_U$ viewed as an `R`-linear
endomorphism of `UniversalEnvelopingHomCarrier L`. -/
noncomputable def untwistedCarrierDeriv (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    Module.End R (UniversalEnvelopingHomCarrier L) :=
  ((universalEnvelopingHomAlg L).twistEquiv
    (isRegular_universalEnvelopingHomAlg hα)).symm.toLinearMap.comp
      (universalEnvelopingHomAlg L).deriv
theorem untwistedCarrierDeriv_def (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    untwistedCarrierDeriv L hα =
      ((universalEnvelopingHomAlg L).twistEquiv
        (isRegular_universalEnvelopingHomAlg hα)).symm.toLinearMap.comp
          (universalEnvelopingHomAlg L).deriv := rfl
@[simp, grind =] theorem untwistedCarrierDeriv_apply (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (u : UniversalEnvelopingHomCarrier L) :
    untwistedCarrierDeriv L hα u =
      ((universalEnvelopingHomAlg L).twistEquiv (isRegular_universalEnvelopingHomAlg hα)).symm
        ((universalEnvelopingHomAlg L).deriv u) := rfl
theorem toUntwistedAssoc_untwistedCarrierDeriv (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (u : UniversalEnvelopingHomCarrier L) :
    toUntwistedAssoc (universalEnvelopingHomAlg L) (isRegular_universalEnvelopingHomAlg hα)
        (untwistedCarrierDeriv L hα u) =
      (untwistedEnvelopingDeriv L hα : Module.End R _)
        (toUntwistedAssoc (universalEnvelopingHomAlg L)
          (isRegular_universalEnvelopingHomAlg hα) u) := rfl

/-- Recovery $D_U(u) = \alpha_U(\Delta_U(u))$ on `UniversalEnvelopingHomCarrier L`. -/
theorem enveloping_deriv_eq_twist_untwistedCarrierDeriv (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (u : UniversalEnvelopingHomCarrier L) :
    (universalEnvelopingHomAlg L).deriv u =
      (universalEnvelopingHomAlg L).twist (untwistedCarrierDeriv L hα u) :=
  ((universalEnvelopingHomAlg L).twist_twistEquiv_symm
    (isRegular_universalEnvelopingHomAlg hα) ((universalEnvelopingHomAlg L).deriv u)).symm

/-- Canonical comparison morphism $\Phi : (\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U,
D_U) \to \mathcal{U}^+(\mathfrak{g}_0)^\alpha$ in $\mathbf{HomAsDer}_\alpha$ lifting $\iota_0$. -/
noncomputable def regularComparisonHom (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    HomAssocDerHom (universalEnvelopingHomAlg L) (twistedClassicalEnveloping L hα) :=
  liftEnveloping (ιTwistedClassical L hα)
theorem regularComparisonHom_def (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    regularComparisonHom L hα = liftEnveloping (ιTwistedClassical L hα) := rfl
@[simp, grind =] theorem regularComparisonHom_ιEnveloping (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : g) :
    regularComparisonHom L hα (ιEnveloping L x) = ιTwistedClassical L hα x :=
  liftEnveloping_ι (ιTwistedClassical L hα) x

/-- Intertwining $\iota_U(\alpha^{-1}(x)) = \alpha_U^{-1}(\iota_U(x))$. -/
theorem ιEnveloping_twistEquiv_symm (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (x : g) :
    ιEnveloping L ((L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm x) =
      ((universalEnvelopingHomAlg L).twistEquiv
        (isRegular_universalEnvelopingHomAlg hα)).symm (ιEnveloping L x) := by
  let hU := isRegular_universalEnvelopingHomAlg hα
  apply ((universalEnvelopingHomAlg L).twistEquiv hU).injective
  change (universalEnvelopingHomAlg L).twist
      (ιEnveloping L ((L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm x)) =
    (universalEnvelopingHomAlg L).twist
      (((universalEnvelopingHomAlg L).twistEquiv hU).symm (ιEnveloping L x))
  rw [← ιEnveloping_map_twist, L.toHomLieAlgebra.twist_twistEquiv_symm,
    (universalEnvelopingHomAlg L).twist_twistEquiv_symm]

/-- Canonical Lie algebra homomorphism $\iota_U^\sharp : \mathfrak{g}_0 \to
(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *)^-$ into the commutator Lie algebra of the untwisted
universal enveloping algebra. -/
noncomputable def ιUntwistedEnveloping (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    UntwistedLie L.toHomLieAlgebra hα.toHomLie →ₗ⁅R⁆
      CommutatorRing (UntwistedEnveloping L hα) where
  toFun x := toCommutatorRing (toUntwistedAssoc (universalEnvelopingHomAlg L)
    (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L x.val))
  map_add' x y := by
    let hU := isRegular_universalEnvelopingHomAlg hα
    change toUntwistedAssoc (universalEnvelopingHomAlg L) hU (ιEnveloping L (x + y).val) =
      toUntwistedAssoc (universalEnvelopingHomAlg L) hU (ιEnveloping L x.val) +
        toUntwistedAssoc (universalEnvelopingHomAlg L) hU (ιEnveloping L y.val)
    rw [UntwistedLie.val_add, map_add, map_add]
  map_smul' r x := by
    let hU := isRegular_universalEnvelopingHomAlg hα
    change toUntwistedAssoc (universalEnvelopingHomAlg L) hU (ιEnveloping L (r • x).val) =
      r • toUntwistedAssoc (universalEnvelopingHomAlg L) hU (ιEnveloping L x.val)
    rw [UntwistedLie.val_smul, map_smul, map_smul]
  map_lie' {x y} := by
    rw [toCommutatorRing_lie]; apply congrArg toCommutatorRing; ext
    simp only [val_toUntwistedAssoc, UntwistedLie.val_lie, UntwistedAssoc.val_sub,
      UntwistedAssoc.val_mul]
    rw [ιEnveloping_twistEquiv_symm L hα, ιEnveloping_map_bracket, map_sub]
@[simp, grind =] theorem ofCommutatorRing_ιUntwistedEnveloping (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    ofCommutatorRing (ιUntwistedEnveloping L hα x) =
      toUntwistedAssoc (universalEnvelopingHomAlg L)
        (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L x.val) := rfl

/-- Derivation compatibility $\Delta_U(\iota_U(x)) = \iota_U(\delta(x))$ on
`UntwistedEnveloping L hα`. -/
theorem untwistedEnvelopingDeriv_ι (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    (untwistedEnvelopingDeriv L hα : Module.End R _)
        (toUntwistedAssoc (universalEnvelopingHomAlg L)
          (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L x.val)) =
      toUntwistedAssoc (universalEnvelopingHomAlg L)
        (isRegular_universalEnvelopingHomAlg hα)
        (ιEnveloping L (untwistedLieDeriv L hα x).val) := by
  ext
  change ((universalEnvelopingHomAlg L).twistEquiv (isRegular_universalEnvelopingHomAlg hα)).symm
      ((universalEnvelopingHomAlg L).deriv (ιEnveloping L x.val)) =
    ιEnveloping L ((L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm (L.deriv x.val))
  rw [← ιEnveloping_map_deriv, ιEnveloping_twistEquiv_symm L hα]

/-- Untwisted inverse nonunital algebra morphism $\Psi_0 : \mathcal{U}^+(\mathfrak{g}_0) \to
(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *)$ extending $\iota_U^\sharp$. -/
noncomputable def regularInverseUntwistedHom (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) →ₙₐ[R]
      UntwistedEnveloping L hα :=
  liftPos R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) (ιUntwistedEnveloping L hα)
theorem regularInverseUntwistedHom_def (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    regularInverseUntwistedHom L hα =
      liftPos R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) (ιUntwistedEnveloping L hα) := rfl
theorem regularInverseUntwistedHom_ιPosLinear (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    regularInverseUntwistedHom L hα
        (ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) x) =
      toUntwistedAssoc (universalEnvelopingHomAlg L)
        (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L x.val) :=
  liftPos_ιPos R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) (ιUntwistedEnveloping L hα) x

/-- $\Psi_0$ intertwines $\widetilde{\delta}$ and $\Delta_U$:
$\Psi_0 \circ \widetilde{\delta} = \Delta_U \circ \Psi_0$. -/
theorem regularInverseUntwistedHom_deriv (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (u : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    regularInverseUntwistedHom L hα ((classicalUntwistedDeriv L hα : Module.End R _) u) =
      (untwistedEnvelopingDeriv L hα : Module.End R _) (regularInverseUntwistedHom L hα u) := by
  let g₀ := UntwistedLie L.toHomLieAlgebra hα.toHomLie
  let ΨLin : NonUnitalUniversalEnveloping R g₀ →ₗ[R] UntwistedEnveloping L hα :=
    LinearMap.ofClass (regularInverseUntwistedHom L hα)
  let δU : Module.End R (NonUnitalUniversalEnveloping R g₀) := (classicalUntwistedDeriv L hα).1
  let ΔU : Module.End R (UntwistedEnveloping L hα) := (untwistedEnvelopingDeriv L hα).1
  let actL := (LinearMap.mul R (UntwistedEnveloping L hα)).comp ΨLin
  let actR : UntwistedEnveloping L hα →ₗ[R]
      NonUnitalUniversalEnveloping R g₀ →ₗ[R] UntwistedEnveloping L hα :=
    { toFun := fun m ↦ (LinearMap.mul R (UntwistedEnveloping L hα) m).comp ΨLin
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  have heq : ΨLin.comp δU = ΔU.comp ΨLin :=
    bimodule_derivPos_ext actL actR
      (fun a b ↦ by
        change regularInverseUntwistedHom L hα (δU (a * b)) =
          regularInverseUntwistedHom L hα (δU a) * regularInverseUntwistedHom L hα b +
            regularInverseUntwistedHom L hα a * regularInverseUntwistedHom L hα (δU b)
        rw [TauCeti.derivationLieAlgebra.leibniz (classicalUntwistedDeriv L hα) a b,
          map_add, map_mul, map_mul])
      (fun a b ↦ by
        change ΔU (regularInverseUntwistedHom L hα (a * b)) =
          ΔU (regularInverseUntwistedHom L hα a) * regularInverseUntwistedHom L hα b +
            regularInverseUntwistedHom L hα a * ΔU (regularInverseUntwistedHom L hα b)
        rw [map_mul, TauCeti.derivationLieAlgebra.leibniz (untwistedEnvelopingDeriv L hα)])
      (fun x ↦ by
        change regularInverseUntwistedHom L hα (δU (ιPosLinear R g₀ x)) =
          ΔU (regularInverseUntwistedHom L hα (ιPosLinear R g₀ x))
        rw [classicalUntwistedDeriv_ιPosLinear, regularInverseUntwistedHom_ιPosLinear,
          regularInverseUntwistedHom_ιPosLinear, untwistedEnvelopingDeriv_ι])
  exact LinearMap.congr_fun heq u

/-- $\Psi_0$ intertwines $\widetilde{\alpha}$ and $\alpha_U$:
$\Psi_0 \circ \widetilde{\alpha} = \alpha_U \circ \Psi_0$. -/
theorem regularInverseUntwistedHom_aut (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (u : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    regularInverseUntwistedHom L hα (classicalUntwistedAut L hα u) =
      untwistedAssocTwistEquiv (universalEnvelopingHomAlg L)
        (isRegular_universalEnvelopingHomAlg hα) (regularInverseUntwistedHom L hα u) := by
  let g₀ := UntwistedLie L.toHomLieAlgebra hα.toHomLie
  let hU := isRegular_universalEnvelopingHomAlg hα
  have hhom :
      (regularInverseUntwistedHom L hα).comp (classicalUntwistedAut L hα).toNonUnitalAlgHom =
        (untwistedAssocTwistEquiv (universalEnvelopingHomAlg L) hU).toNonUnitalAlgHom.comp
          (regularInverseUntwistedHom L hα) := by
    rw [hom_ext_pos R g₀]; intro x
    change regularInverseUntwistedHom L hα (classicalUntwistedAut L hα (ιPosLinear R g₀ x)) =
      untwistedAssocTwistEquiv (universalEnvelopingHomAlg L) hU
        (regularInverseUntwistedHom L hα (ιPosLinear R g₀ x))
    rw [classicalUntwistedAut_ιPosLinear, regularInverseUntwistedHom_ιPosLinear,
      regularInverseUntwistedHom_ιPosLinear, untwistedAssocTwistEquiv_toUntwistedAssoc,
      val_untwistedLieTwistEquiv, ιEnveloping_map_twist]
  exact NonUnitalAlgHom.congr_fun hhom u

/-- Inverse morphism $\Psi : \mathcal{U}^+(\mathfrak{g}_0)^\alpha \to
(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U)$ in $\mathbf{HomAsDer}_\alpha$
induced by $\Psi_0$. -/
noncomputable def regularComparisonInvHom (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    HomAssocDerHom (twistedClassicalEnveloping L hα) (universalEnvelopingHomAlg L) where
  toLinearMap :=
    (ofUntwistedAssoc (universalEnvelopingHomAlg L)
      (isRegular_universalEnvelopingHomAlg hα)).toLinearMap.comp
      (LinearMap.ofClass (regularInverseUntwistedHom L hα))
  map_twist' u := by
    change (regularInverseUntwistedHom L hα (classicalUntwistedAut L hα u)).val =
      (universalEnvelopingHomAlg L).twist (regularInverseUntwistedHom L hα u).val
    rw [regularInverseUntwistedHom_aut, val_untwistedAssocTwistEquiv]
  map_mul' u v := by
    change (regularInverseUntwistedHom L hα (classicalUntwistedAut L hα (u * v))).val =
      (universalEnvelopingHomAlg L).mul (regularInverseUntwistedHom L hα u).val
        (regularInverseUntwistedHom L hα v).val
    rw [regularInverseUntwistedHom_aut, map_mul, val_untwistedAssocTwistEquiv,
      UntwistedAssoc.val_mul, (universalEnvelopingHomAlg L).twist_twistEquiv_symm]
  map_deriv' u := by
    change (regularInverseUntwistedHom L hα
        (classicalUntwistedAut L hα ((classicalUntwistedDeriv L hα : Module.End R _) u))).val =
      (universalEnvelopingHomAlg L).deriv (regularInverseUntwistedHom L hα u).val
    rw [regularInverseUntwistedHom_aut, regularInverseUntwistedHom_deriv,
      untwistedEnvelopingDeriv_def, val_untwistedAssocTwistEquiv, val_untwistedAssocDeriv,
      (universalEnvelopingHomAlg L).twist_twistEquiv_symm]
theorem regularComparisonInvHom_apply (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (u : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    regularComparisonInvHom L hα u =
      ofUntwistedAssoc (universalEnvelopingHomAlg L)
        (isRegular_universalEnvelopingHomAlg hα) (regularInverseUntwistedHom L hα u) := rfl
theorem regularComparisonInvHom_ιPosLinear (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    regularComparisonInvHom L hα
        (ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) x) =
      ιEnveloping L x.val := by
  rw [regularComparisonInvHom_apply, regularInverseUntwistedHom_ιPosLinear,
    ofUntwistedAssoc_toUntwistedAssoc]
theorem regularComparisonInvHom_comp_hom (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    (regularComparisonInvHom L hα).comp (regularComparisonHom L hα) =
      HomAssocDerHom.id (universalEnvelopingHomAlg L) :=
  enveloping_hom_ext fun x ↦ by
    rw [HomAssocDerHom.comp_apply, regularComparisonHom_ιEnveloping, ιTwistedClassical_apply,
      regularComparisonInvHom_ιPosLinear, val_toUntwistedLie, HomAssocDerHom.id_apply]
theorem regularComparisonHom_comp_invHom (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    (regularComparisonHom L hα).comp (regularComparisonInvHom L hα) =
      HomAssocDerHom.id (twistedClassicalEnveloping L hα) := by
  let g₀ := UntwistedLie L.toHomLieAlgebra hα.toHomLie
  let ΦSharp : UntwistedEnveloping L hα →ₙₐ[R] NonUnitalUniversalEnveloping R g₀ :=
    (untwistedTwistedClassicalEquiv L hα).toNonUnitalAlgHom.comp
      (untwistedAssocHom (regularComparisonHom L hα)
        (isRegular_universalEnvelopingHomAlg hα) (isRegular_twistedClassicalEnveloping L hα))
  have hcomp : ΦSharp.comp (regularInverseUntwistedHom L hα) =
      NonUnitalAlgHom.id R (NonUnitalUniversalEnveloping R g₀) := by
    rw [hom_ext_pos R g₀]; intro x
    change regularComparisonHom L hα
        (regularInverseUntwistedHom L hα (ιPosLinear R g₀ x)).val = ιPosLinear R g₀ x
    rw [regularInverseUntwistedHom_ιPosLinear, val_toUntwistedAssoc,
      regularComparisonHom_ιEnveloping, ιTwistedClassical_apply]
    have hx : toUntwistedLie L.toHomLieAlgebra hα.toHomLie x.val = x := by ext; rfl
    rw [hx]
  exact DFunLike.coe_injective (funext fun u ↦ NonUnitalAlgHom.congr_fun hcomp u)

/-- Canonical comparison isomorphism
$\Phi : (\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U) \xrightarrow{\sim}
\mathcal{U}^+(\mathfrak{g}_0)^\alpha$ in $\mathbf{HomAsDer}_\alpha$ for a regular Hom-Lie algebra
with an $\alpha$-derivation. -/
noncomputable def regularComparisonEquiv (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    HomAssocDerEquiv (universalEnvelopingHomAlg L) (twistedClassicalEnveloping L hα) :=
  HomAssocDerEquiv.ofHomInv (regularComparisonHom L hα) (regularComparisonInvHom L hα)
    (regularComparisonInvHom_comp_hom L hα) (regularComparisonHom_comp_invHom L hα)
theorem regularComparisonEquiv_apply (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (u : UniversalEnvelopingHomCarrier L) :
    regularComparisonEquiv L hα u = regularComparisonHom L hα u := rfl
theorem regularComparisonEquiv_symm_apply (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (v : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    (regularComparisonEquiv L hα).symm v = regularComparisonInvHom L hα v := rfl
@[simp, grind =] theorem regularComparisonEquiv_ιEnveloping (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : g) :
    regularComparisonEquiv L hα (ιEnveloping L x) =
      ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)
        (toUntwistedLie L.toHomLieAlgebra hα.toHomLie x) :=
  regularComparisonHom_ιEnveloping L hα x
theorem regularComparisonEquiv_ιEnveloping_eq_ιTwistedClassical
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (x : g) :
    regularComparisonEquiv L hα (ιEnveloping L x) = ιTwistedClassical L hα x :=
  regularComparisonHom_ιEnveloping L hα x
theorem regularComparisonEquiv_symm_ιPosLinear (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    (regularComparisonEquiv L hα).symm
        (ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) x) =
      ιEnveloping L x.val :=
  regularComparisonInvHom_ιPosLinear L hα x
theorem regularComparisonEquiv_symm_ιTwistedClassical
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (x : g) :
    (regularComparisonEquiv L hα).symm (ιTwistedClassical L hα x) = ιEnveloping L x := by
  rw [ιTwistedClassical_apply, regularComparisonEquiv_symm_ιPosLinear, val_toUntwistedLie]

/-- Existence and uniqueness of the comparison morphism
$(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U) \to
\mathcal{U}^+(\mathfrak{g}_0)^\alpha$ in $\mathbf{HomAsDer}_\alpha$ extending $\iota_0$. -/
theorem existsUnique_regularComparisonHom (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    ∃! Φ : HomAssocDerHom (universalEnvelopingHomAlg L) (twistedClassicalEnveloping L hα),
      Φ.toCommutatorHomLieDerHom.comp (ιEnveloping L) = ιTwistedClassical L hα :=
  ⟨regularComparisonHom L hα, liftEnveloping_comp_ι (ιTwistedClassical L hα),
    fun Φ hΦ ↦ (liftEnveloping_unique (ιTwistedClassical L hα) Φ).mp hΦ⟩

/-- Uniqueness of `regularComparisonEquiv L hα` among all isomorphisms in
$\mathbf{HomAsDer}_\alpha$ satisfying $\Phi \circ \iota_U = \iota_0$. -/
theorem regularComparisonEquiv_unique (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (Φ : HomAssocDerEquiv (universalEnvelopingHomAlg L) (twistedClassicalEnveloping L hα)) :
    (∀ x : g, Φ (ιEnveloping L x) = ιTwistedClassical L hα x) ↔
      Φ = regularComparisonEquiv L hα := by
  refine ⟨fun hΦ ↦ ?_, fun h x ↦ by
    rw [h, regularComparisonEquiv_ιEnveloping_eq_ιTwistedClassical]⟩
  have hhom : Φ.toHomAssocDerHom = regularComparisonHom L hα :=
    (liftEnveloping_unique_apply (ιTwistedClassical L hα) Φ.toHomAssocDerHom).mp hΦ
  exact DFunLike.coe_injective (funext fun u ↦ DFunLike.congr_fun hhom u)

/-- Existence and uniqueness of the isomorphism
$\Phi : (\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U) \xrightarrow{\sim}
\mathcal{U}^+(\mathfrak{g}_0)^\alpha$ in $\mathbf{HomAsDer}_\alpha$ with $\Phi \circ \iota_U =
\iota_0$. -/
theorem existsUnique_regularComparisonEquiv (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    ∃! Φ : HomAssocDerEquiv (universalEnvelopingHomAlg L) (twistedClassicalEnveloping L hα),
      ∀ x : g, Φ (ιEnveloping L x) = ιTwistedClassical L hα x :=
  ⟨regularComparisonEquiv L hα, regularComparisonEquiv_ιEnveloping_eq_ιTwistedClassical L hα,
    fun Φ hΦ ↦ (regularComparisonEquiv_unique L hα Φ).mp hΦ⟩

/-- Untwisted nonunital `R`-algebra isomorphism
$\Phi^\sharp : (\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *) \xrightarrow{\sim}
(\mathcal{U}^+(\mathfrak{g}_0), \cdot)$ obtained by untwisting `regularComparisonEquiv L hα`. -/
noncomputable def regularUntwistedComparisonEquiv (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    UntwistedEnveloping L hα ≃ₙₐ[R]
      NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) :=
  (untwistedAssocEquiv (regularComparisonEquiv L hα)
      (isRegular_universalEnvelopingHomAlg hα)
      (isRegular_twistedClassicalEnveloping L hα)).trans
    (untwistedTwistedClassicalEquiv L hα)
theorem regularUntwistedComparisonEquiv_def (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    regularUntwistedComparisonEquiv L hα =
      (untwistedAssocEquiv (regularComparisonEquiv L hα)
          (isRegular_universalEnvelopingHomAlg hα)
          (isRegular_twistedClassicalEnveloping L hα)).trans
        (untwistedTwistedClassicalEquiv L hα) := rfl
@[simp, grind =] theorem regularUntwistedComparisonEquiv_apply
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (u : UntwistedEnveloping L hα) :
    regularUntwistedComparisonEquiv L hα u = regularComparisonEquiv L hα u.val := rfl
theorem regularUntwistedComparisonEquiv_toUntwistedAssoc
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (u : UniversalEnvelopingHomCarrier L) :
    regularUntwistedComparisonEquiv L hα
        (toUntwistedAssoc (universalEnvelopingHomAlg L)
          (isRegular_universalEnvelopingHomAlg hα) u) =
      regularComparisonEquiv L hα u := rfl
@[simp, grind =] theorem regularUntwistedComparisonEquiv_symm_apply
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (v : NonUnitalUniversalEnveloping R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) :
    (regularUntwistedComparisonEquiv L hα).symm v = regularInverseUntwistedHom L hα v := by
  ext; rfl

/-- Generator compatibility $\Phi^\sharp(\iota_U(x)) = \iota_0(x)$. -/
theorem regularUntwistedComparisonEquiv_ιEnveloping
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (x : g) :
    regularUntwistedComparisonEquiv L hα
        (toUntwistedAssoc (universalEnvelopingHomAlg L)
          (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L x)) =
      ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)
        (toUntwistedLie L.toHomLieAlgebra hα.toHomLie x) :=
  regularComparisonEquiv_ιEnveloping L hα x
theorem regularUntwistedComparisonEquiv_symm_ιPosLinear
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : UntwistedLie L.toHomLieAlgebra hα.toHomLie) :
    (regularUntwistedComparisonEquiv L hα).symm
        (ιPosLinear R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) x) =
      toUntwistedAssoc (universalEnvelopingHomAlg L)
        (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L x.val) := by
  rw [regularUntwistedComparisonEquiv_symm_apply, regularInverseUntwistedHom_ιPosLinear]

/-- Derivation compatibility of $\Phi^\sharp$: intertwining $\Delta_U$ with $\widetilde{\delta}$. -/
theorem regularUntwistedComparisonEquiv_untwistedEnvelopingDeriv
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (u : UntwistedEnveloping L hα) :
    regularUntwistedComparisonEquiv L hα ((untwistedEnvelopingDeriv L hα : Module.End R _) u) =
      (classicalUntwistedDeriv L hα : Module.End R _)
        (regularUntwistedComparisonEquiv L hα u) := by
  rw [regularUntwistedComparisonEquiv_def, NonUnitalAlgEquiv.trans_apply,
    untwistedEnvelopingDeriv_def, untwistedAssocEquiv_untwistedAssocDeriv,
    untwistedTwistedClassicalEquiv_untwistedAssocDeriv, NonUnitalAlgEquiv.trans_apply]

/-- Twisting automorphism compatibility of $\Phi^\sharp$: intertwining $\alpha_U$ with
$\widetilde{\alpha}$. -/
theorem regularUntwistedComparisonEquiv_untwistedAssocTwistEquiv
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (u : UntwistedEnveloping L hα) :
    regularUntwistedComparisonEquiv L hα
        (untwistedAssocTwistEquiv (universalEnvelopingHomAlg L)
          (isRegular_universalEnvelopingHomAlg hα) u) =
      classicalUntwistedAut L hα (regularUntwistedComparisonEquiv L hα u) := by
  rw [regularUntwistedComparisonEquiv_def, NonUnitalAlgEquiv.trans_apply,
    untwistedAssocEquiv_untwistedAssocTwistEquiv,
    untwistedTwistedClassicalEquiv_untwistedAssocTwistEquiv, NonUnitalAlgEquiv.trans_apply]

/-- Top square of the regular enveloping-and-untwisting framework: $\Phi \circ \iota_U =
\iota_0$. -/
theorem regularFramework_top_comm (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    (regularComparisonEquiv L hα).toHomAssocDerHom.toCommutatorHomLieDerHom.comp
        (ιEnveloping L) =
      ιTwistedClassical L hα :=
  liftEnveloping_comp_ι (ιTwistedClassical L hα)

/-- Bottom square of the regular enveloping-and-untwisting framework: untwisting and applying
$\Phi^\sharp$ commutes with applying $\Phi$ and untwisting $\mathcal{U}^+(\mathfrak{g}_0)^\alpha$.
-/
theorem regularFramework_bottom_comm (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (u : UniversalEnvelopingHomCarrier L) :
    regularUntwistedComparisonEquiv L hα
        (toUntwistedAssoc (universalEnvelopingHomAlg L)
          (isRegular_universalEnvelopingHomAlg hα) u) =
      untwistedTwistedClassicalEquiv L hα
        (toUntwistedAssoc (twistedClassicalEnveloping L hα)
          (isRegular_twistedClassicalEnveloping L hα) (regularComparisonEquiv L hα u)) := rfl

end RegularComparison

/-! ### 2. Transported PBW Filtration and Preservation under Twists and Derivations -/

section RegularPBWFiltration
variable {R : Type u} [CommRing R] {g : Type v} [AddCommGroup g] [Module R g]

/-- Transported PBW filtration submodule
$F_p \mathcal{U}_{\mathrm{m}}(\mathfrak{g}) := \Phi^{-1}(F_p \mathcal{U}^+(\mathfrak{g}_0))$ on
`UniversalEnvelopingHomCarrier L`. -/
noncomputable def regularPBWFiltrationSubmodule (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (p : ℕ) : Submodule R (UniversalEnvelopingHomCarrier L) :=
  (filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p).comap
    (regularComparisonEquiv L hα).toLinearEquiv.toLinearMap
theorem regularPBWFiltrationSubmodule_def (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (p : ℕ) :
    regularPBWFiltrationSubmodule L hα p =
      (filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p).comap
        (regularComparisonEquiv L hα).toLinearEquiv.toLinearMap := rfl
@[simp, grind =] theorem mem_regularPBWFiltrationSubmodule_iff
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) {p : ℕ} (u : UniversalEnvelopingHomCarrier L) :
    u ∈ regularPBWFiltrationSubmodule L hα p ↔
      regularComparisonEquiv L hα u ∈
        filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p := Iff.rfl
@[simp, grind =] theorem regularPBWFiltrationSubmodule_zero
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    regularPBWFiltrationSubmodule L hα 0 = ⊥ := by
  rw [eq_bot_iff]; intro u hu
  rw [mem_regularPBWFiltrationSubmodule_iff, filtrationPosSubmodule_zero, Submodule.mem_bot] at hu
  exact (regularComparisonEquiv L hα).toLinearEquiv.injective (hu.trans (map_zero _).symm)
theorem regularPBWFiltrationSubmodule_mono (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    Monotone (regularPBWFiltrationSubmodule L hα) :=
  fun _ _ hpq _ hu ↦
    filtrationPosSubmodule_mono R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) hpq hu
theorem iSup_regularPBWFiltrationSubmodule_eq_top (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    ⨆ p : ℕ, regularPBWFiltrationSubmodule L hα p = ⊤ := by
  rw [eq_top_iff]; rintro u -
  have htop : regularComparisonEquiv L hα u ∈
      ⨆ p : ℕ, filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p := by
    rw [iSup_filtrationPosSubmodule_eq_top]; exact Submodule.mem_top
  rcases (Submodule.mem_iSup_of_directed _
      (filtrationPosSubmodule_mono R _).directed_le).mp htop with ⟨p, hp⟩
  exact Submodule.mem_iSup_of_mem p hp
theorem ιEnveloping_mem_regularPBWFiltrationSubmodule_one
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (x : g) :
    ιEnveloping L x ∈ regularPBWFiltrationSubmodule L hα 1 := by
  rw [mem_regularPBWFiltrationSubmodule_iff, regularComparisonEquiv_ιEnveloping]
  exact ιPosLinear_mem_filtrationPosSubmodule_one R
    (UntwistedLie L.toHomLieAlgebra hα.toHomLie)
    (toUntwistedLie L.toHomLieAlgebra hα.toHomLie x)

/-- Transported PBW filtration packaged as a `NonUnitalAlgebraFiltration` on
`UntwistedEnveloping L hα`. -/
noncomputable def regularUntwistedFiltration (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    NonUnitalAlgebraFiltration R (UntwistedEnveloping L hα) where
  step p :=
    (filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p).comap
      (nonUnitalAlgEquivToLinearEquiv (regularUntwistedComparisonEquiv L hα)).toLinearMap
  step_zero := by
    rw [eq_bot_iff]; intro u hu
    change regularUntwistedComparisonEquiv L hα u ∈
      filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) 0 at hu
    rw [filtrationPosSubmodule_zero, Submodule.mem_bot] at hu
    exact (EquivLike.injective (regularUntwistedComparisonEquiv L hα))
      (hu.trans (map_zero _).symm)
  mono _ _ hpq _ hu :=
    filtrationPosSubmodule_mono R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) hpq hu
  exhaustive := by
    rw [eq_top_iff]; rintro u -
    have htop : regularUntwistedComparisonEquiv L hα u ∈
        ⨆ p : ℕ, filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p := by
      rw [iSup_filtrationPosSubmodule_eq_top]; exact Submodule.mem_top
    rcases (Submodule.mem_iSup_of_directed _
        (filtrationPosSubmodule_mono R _).directed_le).mp htop with ⟨p, hp⟩
    exact Submodule.mem_iSup_of_mem p hp
  mul_mem {_ _ u v} hu hv := by
    change regularUntwistedComparisonEquiv L hα (u * v) ∈
      filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) _
    rw [map_mul]
    exact filtrationPosSubmodule_mul_mem R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) hu hv
theorem mem_regularUntwistedFiltration_step_iff (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    {p : ℕ} (u : UntwistedEnveloping L hα) :
    u ∈ (regularUntwistedFiltration L hα).step p ↔
      u.val ∈ regularPBWFiltrationSubmodule L hα p := Iff.rfl
theorem toUntwistedAssoc_mem_regularUntwistedFiltration_iff
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    {p : ℕ} (u : UniversalEnvelopingHomCarrier L) :
    toUntwistedAssoc (universalEnvelopingHomAlg L)
        (isRegular_universalEnvelopingHomAlg hα) u ∈
      (regularUntwistedFiltration L hα).step p ↔
      u ∈ regularPBWFiltrationSubmodule L hα p := Iff.rfl

/-- `regularUntwistedComparisonEquiv L hα` maps `(regularUntwistedFiltration L hα).step p` onto
`(filtrationPos R g_0).step p`. -/
theorem map_regularUntwistedFiltration_step (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (p : ℕ) :
    ((regularUntwistedFiltration L hα).step p).map
        (nonUnitalAlgEquivToLinearEquiv (regularUntwistedComparisonEquiv L hα)).toLinearMap =
      (filtrationPos R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)).step p := by
  ext v
  simp only [Submodule.mem_map, LinearEquiv.coe_coe, nonUnitalAlgEquivToLinearEquiv_apply,
    filtrationPos_step]
  refine ⟨by rintro ⟨u, hu, rfl⟩; exact hu,
    fun hv ↦ ⟨(regularUntwistedComparisonEquiv L hα).symm v, ?_,
      (regularUntwistedComparisonEquiv L hα).apply_symm_apply v⟩⟩
  change regularUntwistedComparisonEquiv L hα ((regularUntwistedComparisonEquiv L hα).symm v) ∈
    filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p
  rwa [(regularUntwistedComparisonEquiv L hα).apply_symm_apply]

/-- Generating set of nonempty $*$-products $\iota_U(x_1) * \cdots * \iota_U(x_r)$ ($1 \le r \le
p$) in `UntwistedEnveloping L hα`. -/
def regularUntwistedFiltrationWords (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (p : ℕ) :
    Set (UntwistedEnveloping L hα) :=
  { u | ∃ (l : List g) (hne : l ≠ []), l.length ≤ p ∧
    nonEmptyProd (l.map fun x ↦ toUntwistedAssoc (universalEnvelopingHomAlg L)
      (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L x)) (by simpa using hne) = u }
private theorem nonEmptyProd_congr {A : Type*} [Mul A] {xs ys : List A} (hxy : xs = ys)
    (hx : xs ≠ []) (hy : ys ≠ []) :
    nonEmptyProd xs hx = nonEmptyProd ys hy := by subst hxy; rfl

/-- Intrinsic $*$-word characterization: `(regularUntwistedFiltration L hα).step p` equals the
`R`-span of nonempty $*$-products of length $1 \le r \le p$ in $\iota_U(\mathfrak{g})$. -/
theorem regularUntwistedFiltration_step_eq_span (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (p : ℕ) :
    (regularUntwistedFiltration L hα).step p =
      Submodule.span R (regularUntwistedFiltrationWords L hα p) := by
  let g₀ := UntwistedLie L.toHomLieAlgebra hα.toHomLie
  let hU := isRegular_universalEnvelopingHomAlg hα
  let e := regularUntwistedComparisonEquiv L hα
  apply le_antisymm
  · intro u hu
    have hv : e u ∈ filtrationPosSubmodule R g₀ p := hu
    suffices hspan : e.symm (e u) ∈ Submodule.span R (regularUntwistedFiltrationWords L hα p) by
      rwa [e.symm_apply_apply] at hspan
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
      (fun a b _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
      (fun r a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hv
    rintro _ ⟨l₀, hne₀, hlen₀, rfl⟩
    let l : List g := l₀.map (ofUntwistedLie L.toHomLieAlgebra hα.toHomLie)
    have hne : l ≠ [] := by simpa [l] using hne₀
    rw [NonUnitalAlgEquiv.map_nonEmptyProd]
    have hlist : (l₀.map (ιPosLinear R g₀)).map e.symm =
        l.map fun x ↦ toUntwistedAssoc (universalEnvelopingHomAlg L) hU (ιEnveloping L x) := by
      simp only [l, List.map_map, Function.comp_def, ofUntwistedLie_apply]
      congr 1; funext x; exact regularUntwistedComparisonEquiv_symm_ιPosLinear L hα x
    rw [nonEmptyProd_congr hlist _ (by simpa using hne)]
    exact Submodule.subset_span ⟨l, hne, by simpa [l] using hlen₀, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨l, hne, hlen, rfl⟩
    change e (nonEmptyProd _ _) ∈ filtrationPosSubmodule R g₀ p
    rw [NonUnitalAlgEquiv.map_nonEmptyProd]
    have hne₀ : l.map (toUntwistedLie L.toHomLieAlgebra hα.toHomLie) ≠ [] := by simpa using hne
    have hlist :
        (l.map fun x ↦ toUntwistedAssoc (universalEnvelopingHomAlg L) hU
            (ιEnveloping L x)).map e =
          (l.map (toUntwistedLie L.toHomLieAlgebra hα.toHomLie)).map (ιPosLinear R g₀) := by
      simp only [List.map_map, Function.comp_def]
      congr 1; funext x; exact regularUntwistedComparisonEquiv_ιEnveloping L hα x
    rw [nonEmptyProd_congr hlist _ (by simpa using hne₀)]
    exact nonEmptyProd_ιPosLinear_mem_filtrationPosSubmodule R g₀ _ hne₀ (by simpa using hlen)

/-- Equivalence form of filtration preservation under $\alpha_U$. -/
theorem twist_mem_regularPBWFiltrationSubmodule_iff
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) {p : ℕ} (u : UniversalEnvelopingHomCarrier L) :
    (universalEnvelopingHomAlg L).twist u ∈ regularPBWFiltrationSubmodule L hα p ↔
      u ∈ regularPBWFiltrationSubmodule L hα p := by
  rw [mem_regularPBWFiltrationSubmodule_iff, mem_regularPBWFiltrationSubmodule_iff,
    HomAssocDerEquiv.map_twist, twistedClassicalEnveloping_twist_apply]
  exact mapPosEquiv_mem_filtrationPosSubmodule_iff (untwistedLieTwistEquiv L hα) _

/-- The twisting map $\alpha_U$ preserves the PBW filtration
$\{F_p \mathcal{U}_{\mathrm{m}}(\mathfrak{g})\}_{p \ge 0}$. -/
theorem twist_mem_regularPBWFiltrationSubmodule (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    {p : ℕ} {u : UniversalEnvelopingHomCarrier L}
    (hu : u ∈ regularPBWFiltrationSubmodule L hα p) :
    (universalEnvelopingHomAlg L).twist u ∈ regularPBWFiltrationSubmodule L hα p :=
  (twist_mem_regularPBWFiltrationSubmodule_iff L hα u).mpr hu

/-- The inverse twisting map $\alpha_U^{-1}$ preserves and reflects the PBW filtration. -/
theorem twistEquiv_symm_mem_regularPBWFiltrationSubmodule_iff
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) {p : ℕ} (u : UniversalEnvelopingHomCarrier L) :
    ((universalEnvelopingHomAlg L).twistEquiv (isRegular_universalEnvelopingHomAlg hα)).symm u ∈
        regularPBWFiltrationSubmodule L hα p ↔
      u ∈ regularPBWFiltrationSubmodule L hα p := by
  rw [← twist_mem_regularPBWFiltrationSubmodule_iff L hα,
    (universalEnvelopingHomAlg L).twist_twistEquiv_symm]

/-- On `UntwistedEnveloping L hα`, $\alpha_U$ preserves `regularUntwistedFiltration L hα`. -/
theorem untwistedTwist_mem_regularUntwistedFiltration (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    {p : ℕ} {u : UntwistedEnveloping L hα}
    (hu : u ∈ (regularUntwistedFiltration L hα).step p) :
    untwistedAssocTwistEquiv (universalEnvelopingHomAlg L)
        (isRegular_universalEnvelopingHomAlg hα) u ∈
      (regularUntwistedFiltration L hα).step p :=
  twist_mem_regularPBWFiltrationSubmodule L hα hu

/-- The untwisted derivation $\Delta_U = \alpha_U^{-1} \circ D_U$ preserves
`regularUntwistedFiltration L hα`. -/
theorem untwistedDeriv_mem_regularUntwistedFiltration (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    {p : ℕ} {u : UntwistedEnveloping L hα}
    (hu : u ∈ (regularUntwistedFiltration L hα).step p) :
    (untwistedEnvelopingDeriv L hα : Module.End R _) u ∈
      (regularUntwistedFiltration L hα).step p := by
  change regularUntwistedComparisonEquiv L hα
      ((untwistedEnvelopingDeriv L hα : Module.End R _) u) ∈
    filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p
  rw [regularUntwistedComparisonEquiv_untwistedEnvelopingDeriv]
  exact envelopingDerivPos_mem_filtrationPosSubmodule (untwistedLieDeriv L hα) hu

/-- The untwisted derivation $\Delta_U = \alpha_U^{-1} \circ D_U$ on
`UniversalEnvelopingHomCarrier L` preserves `regularPBWFiltrationSubmodule L hα p`. -/
theorem untwistedCarrierDeriv_mem_regularPBWFiltrationSubmodule
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    {p : ℕ} {u : UniversalEnvelopingHomCarrier L}
    (hu : u ∈ regularPBWFiltrationSubmodule L hα p) :
    untwistedCarrierDeriv L hα u ∈ regularPBWFiltrationSubmodule L hα p :=
  untwistedDeriv_mem_regularUntwistedFiltration L hα
    (u := toUntwistedAssoc (universalEnvelopingHomAlg L)
      (isRegular_universalEnvelopingHomAlg hα) u) hu

/-- The $\alpha_U$-derivation $D_U$ preserves the PBW filtration
$\{F_p \mathcal{U}_{\mathrm{m}}(\mathfrak{g})\}_{p \ge 0}$. -/
theorem deriv_mem_regularPBWFiltrationSubmodule (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    {p : ℕ} {u : UniversalEnvelopingHomCarrier L}
    (hu : u ∈ regularPBWFiltrationSubmodule L hα p) :
    (universalEnvelopingHomAlg L).deriv u ∈ regularPBWFiltrationSubmodule L hα p := by
  rw [enveloping_deriv_eq_twist_untwistedCarrierDeriv L hα]
  exact twist_mem_regularPBWFiltrationSubmodule L hα
    (untwistedCarrierDeriv_mem_regularPBWFiltrationSubmodule L hα hu)

end RegularPBWFiltration

/-! ### 3. Graded Algebra Isomorphism $\mathrm{gr}(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *) \cong
S^+(\mathfrak{g}_0)$ and Injectivity of $\iota_U$ -/

section RegularPBWGraded

section OverFreeModule
variable {R : Type u} [CommRing R] {g : Type v} [AddCommGroup g] [Module R g]

instance instModuleFreeUntwistedLie [Module.Free R g] (L : HomLieAlgebra R g) (hα : L.IsRegular) :
    Module.Free R (UntwistedLie L hα) :=
  Module.Free.of_equiv (toUntwistedLie L hα)

/-- Injectivity of $\iota_U : \mathfrak{g} \to \mathcal{U}_{\mathrm{m}}(\mathfrak{g})$ for a
regular `HomLieDerAlgebra` whose underlying `R`-module is free. -/
theorem ιEnveloping_injective_of_free [Module.Free R g]
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    Function.Injective (ιEnveloping L) := by
  intro x y hxy
  have hι := congrArg (regularComparisonEquiv L hα) hxy
  rw [regularComparisonEquiv_ιEnveloping, regularComparisonEquiv_ιEnveloping] at hι
  exact (toUntwistedLie L.toHomLieAlgebra hα.toHomLie).injective
    (ιPosLinear_injective R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) hι)

/-- Degreewise PBW `R`-linear isomorphism $S^p(M) \simeq F_p \mathcal{U}^+(M) / F_{p - 1}
\mathcal{U}^+(M)$ ($p \ge 1$) for a Lie algebra `M` free over `R`. -/
noncomputable def pbwGradedPosPieceEquiv {M : Type v} [LieRing M] [LieAlgebra R M]
    [Module.Free R M] (p : {n : ℕ // 1 ≤ n}) :
    ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p.1) ≃ₗ[R]
      NonUnitalGradedPiece (filtrationPos R M) p :=
  LinearEquiv.ofBijective (pbwGradedPosPiece R M p)
    ⟨(gradedPiecePosEquivUnital R M p).symm.injective.comp
      (TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap_injective R M p.1),
     fun q ↦ by
       obtain ⟨x, hx⟩ :=
         TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap_surjective
           R M p.1 (gradedPiecePosEquivUnital R M p q)
       refine ⟨x, ?_⟩
       change (gradedPiecePosEquivUnital R M p).symm
         (TauCeti.UniversalEnvelopingAlgebra.pbwHomogeneousComponentMap R M p.1 x) = q
       rw [hx, LinearEquiv.symm_apply_apply]⟩
@[simp, grind =] theorem pbwGradedPosPieceEquiv_apply {M : Type v} [LieRing M] [LieAlgebra R M]
    [Module.Free R M] (p : {n : ℕ // 1 ≤ n})
    (x : ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R M p.1)) :
    pbwGradedPosPieceEquiv p x = pbwGradedPosPiece R M p x := rfl
theorem pbwGradedPosEquiv_symm_lof {M : Type v} [LieRing M] [LieAlgebra R M]
    [Module.Free R M] (p : {n : ℕ // 1 ≤ n}) (q : NonUnitalGradedPiece (filtrationPos R M) p) :
    (pbwGradedPosEquiv R M).symm (DirectSum.lof R _ _ p q) =
      symmetricAlgebraPosGradedEquiv R M
        (DirectSum.lof R _ _ p ((pbwGradedPosPieceEquiv p).symm q)) := by
  apply EquivLike.injective (pbwGradedPosEquiv R M)
  rw [(pbwGradedPosEquiv R M).apply_symm_apply]
  change DirectSum.lof R _ _ p q =
    pbwGradedPosMap R M
      (symmetricAlgebraPosGradedEquiv R M
        (DirectSum.lof R _ _ p ((pbwGradedPosPieceEquiv p).symm q)))
  rw [pbwGradedPosMap_lof, ← pbwGradedPosPieceEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Degreewise `R`-linear isomorphism induced by `regularUntwistedComparisonEquiv L hα` on the
$p$-th graded piece ($p \ge 1$). -/
noncomputable def regularUntwistedGradedPieceEquiv (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (p : {n : ℕ // 1 ≤ n}) :
    NonUnitalGradedPiece (regularUntwistedFiltration L hα) p ≃ₗ[R]
      NonUnitalGradedPiece
        (filtrationPos R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) p :=
  let F₁ := regularUntwistedFiltration L hα
  let F₂ := filtrationPos R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)
  let e := regularUntwistedComparisonEquiv L hα
  LinearEquiv.ofLinearMap
    (Submodule.mapQ (F₁.prevSub p.1) (F₂.prevSub p.1)
      { toFun := fun x ↦ ⟨e x.1, x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1) }
      (by
        rintro ⟨x, _⟩ hprev
        rcases p with ⟨_ | k, hk⟩
        · omega
        · exact hprev))
    (Submodule.mapQ (F₂.prevSub p.1) (F₁.prevSub p.1)
      { toFun := fun y ↦ ⟨e.symm y.1, by
          change e (e.symm y.1) ∈
            filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p.1
          rw [e.apply_symm_apply]; exact y.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add e.symm x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (map_smul e.symm r x.1) }
      (by
        rintro ⟨y, _⟩ hprev
        rcases p with ⟨_ | k, hk⟩
        · omega
        · change e (e.symm y) ∈
            filtrationPosSubmodule R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) k
          rw [e.apply_symm_apply]; exact hprev))
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | _ y =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mapQ_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (e.apply_symm_apply y.1)))
    (LinearMap.ext fun q ↦ by
      induction q using Submodule.Quotient.induction_on with | _ x =>
      simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mapQ_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (e.symm_apply_apply x.1)))
@[simp, grind =] theorem regularUntwistedGradedPieceEquiv_mk
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (p : {n : ℕ // 1 ≤ n}) (x : ↥((regularUntwistedFiltration L hα).step p.1)) :
    regularUntwistedGradedPieceEquiv L hα p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨regularUntwistedComparisonEquiv L hα x.1, x.2⟩ := by
  simp only [regularUntwistedGradedPieceEquiv, LinearEquiv.ofLinearMap, LinearEquiv.coe_mk,
    Submodule.mapQ_apply]; rfl

/-- Associated graded nonunital `R`-algebra isomorphism
$\mathrm{gr}(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *) \xrightarrow{\sim} S^+(\mathfrak{g}_0)$
for a regular `HomLieDerAlgebra` whose underlying `R`-module is free. -/
noncomputable def regularPBWGradedEquivOfFree [Module.Free R g]
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) :
    AssociatedGradedNonUnital (regularUntwistedFiltration L hα) ≃ₙₐ[R]
      SymmetricAlgebraPos R (UntwistedLie L.toHomLieAlgebra hα.toHomLie) :=
  (associatedGradedNonUnitalCongr (regularUntwistedComparisonEquiv L hα)
      (map_regularUntwistedFiltration_step L hα)).trans
    (pbwGradedPosEquiv R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)).symm

/-- Degreewise `R`-linear isomorphism $F_p \mathcal{U}_{\mathrm{m}}(\mathfrak{g}) / F_{p - 1}
\mathcal{U}_{\mathrm{m}}(\mathfrak{g}) \xrightarrow{\sim} S^p(\mathfrak{g}_0)$ ($p \ge 1$) for a
regular `HomLieDerAlgebra` free over `R`. -/
noncomputable def regularPBWGradedPieceEquivOfFree [Module.Free R g]
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (p : {n : ℕ // 1 ≤ n}) :
    NonUnitalGradedPiece (regularUntwistedFiltration L hα) p ≃ₗ[R]
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule R
        (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p.1) :=
  (regularUntwistedGradedPieceEquiv L hα p).trans (pbwGradedPosPieceEquiv p).symm

/-- `regularPBWGradedEquivOfFree` restricts on each homogeneous summand $p \ge 1$ to
`regularPBWGradedPieceEquivOfFree L hα p`. -/
theorem regularPBWGradedEquivOfFree_lof [Module.Free R g]
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (p : {n : ℕ // 1 ≤ n})
    (x : NonUnitalGradedPiece (regularUntwistedFiltration L hα) p) :
    regularPBWGradedEquivOfFree L hα (DirectSum.lof R _ _ p x) =
      symmetricAlgebraPosGradedEquiv R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)
        (DirectSum.lof R _ _ p (regularPBWGradedPieceEquivOfFree L hα p x)) := by
  induction x using Submodule.Quotient.induction_on with | _ a =>
  change (pbwGradedPosEquiv R (UntwistedLie L.toHomLieAlgebra hα.toHomLie)).symm
      (associatedGradedNonUnitalCongr (regularUntwistedComparisonEquiv L hα)
        (map_regularUntwistedFiltration_step L hα)
        (DirectSum.lof R _ _ p (Submodule.Quotient.mk a))) = _
  rw [associatedGradedNonUnitalCongr_lof_mk, pbwGradedPosEquiv_symm_lof,
    regularPBWGradedPieceEquivOfFree, LinearEquiv.trans_apply, regularUntwistedGradedPieceEquiv_mk]

end OverFreeModule

section OverField
variable {𝕜 : Type u} [Field 𝕜] {g : Type v} [AddCommGroup g] [Module 𝕜 g]

/-- For a regular Hom-Lie algebra with an $\alpha$-derivation over a field `𝕜`, the canonical
morphism $\iota_U : \mathfrak{g} \to \mathcal{U}_{\mathrm{m}}(\mathfrak{g})$ is injective. -/
theorem ιEnveloping_injective (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular) :
    Function.Injective (ιEnveloping L) :=
  ιEnveloping_injective_of_free L hα

/-- Graded associative nonunital `𝕜`-algebra isomorphism
$\mathrm{gr}(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *) \xrightarrow{\sim} S^+(\mathfrak{g}_0)$ for
a regular Hom-Lie algebra with an $\alpha$-derivation over a field `𝕜`. -/
noncomputable def regularPBWGradedEquiv (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular) :
    AssociatedGradedNonUnital (regularUntwistedFiltration L hα) ≃ₙₐ[𝕜]
      SymmetricAlgebraPos 𝕜 (UntwistedLie L.toHomLieAlgebra hα.toHomLie) :=
  regularPBWGradedEquivOfFree L hα
theorem regularPBWGradedEquiv_def (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular) :
    regularPBWGradedEquiv L hα = regularPBWGradedEquivOfFree L hα := rfl

/-- Degreewise `𝕜`-linear isomorphism
$F_p \mathcal{U}_{\mathrm{m}}(\mathfrak{g}) / F_{p - 1} \mathcal{U}_{\mathrm{m}}(\mathfrak{g})
\xrightarrow{\sim} S^p(\mathfrak{g}_0)$ ($p \ge 1$) over a field `𝕜`. -/
noncomputable def regularPBWGradedPieceEquiv (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular)
    (p : {n : ℕ // 1 ≤ n}) :
    NonUnitalGradedPiece (regularUntwistedFiltration L hα) p ≃ₗ[𝕜]
      ↥(TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜
        (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p.1) :=
  regularPBWGradedPieceEquivOfFree L hα p

/-- Degreewise compatibility of `regularPBWGradedEquiv L hα` with `regularPBWGradedPieceEquiv`. -/
theorem regularPBWGradedEquiv_lof (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular)
    (p : {n : ℕ // 1 ≤ n}) (x : NonUnitalGradedPiece (regularUntwistedFiltration L hα) p) :
    regularPBWGradedEquiv L hα (DirectSum.lof 𝕜 _ _ p x) =
      symmetricAlgebraPosGradedEquiv 𝕜 (UntwistedLie L.toHomLieAlgebra hα.toHomLie)
        (DirectSum.lof 𝕜 _ _ p (regularPBWGradedPieceEquiv L hα p x)) :=
  regularPBWGradedEquivOfFree_lof L hα p x

/-- Ambient `SymmetricAlgebra` form of degreewise compatibility ($p \ge 1$). -/
theorem coe_regularPBWGradedEquiv_lof (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular)
    (p : {n : ℕ // 1 ≤ n}) (x : NonUnitalGradedPiece (regularUntwistedFiltration L hα) p) :
    (regularPBWGradedEquiv L hα (DirectSum.lof 𝕜 _ _ p x) :
        SymmetricAlgebra 𝕜 (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) =
      (regularPBWGradedPieceEquiv L hα p x :
        SymmetricAlgebra 𝕜 (UntwistedLie L.toHomLieAlgebra hα.toHomLie)) := by
  rw [regularPBWGradedEquiv_lof, coe_symmetricAlgebraPosGradedEquiv_lof]

/-- Submodule-image form of degreewise graded compatibility: `regularPBWGradedEquiv L hα` maps the
$p$-th summand $F_p / F_{p - 1} \subseteq \mathrm{gr}(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *)$
onto the $p$-th symmetric power $S^p(\mathfrak{g}_0) \subseteq S(\mathfrak{g}_0)$. -/
theorem map_regularPBWGradedEquiv_piece_eq_homogeneousSubmodule
    (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular) (p : {n : ℕ // 1 ≤ n}) :
    (LinearMap.range
        (DirectSum.lof 𝕜 {n : ℕ // 1 ≤ n}
          (NonUnitalGradedPiece (regularUntwistedFiltration L hα)) p)).map
      ((SymmetricAlgebraPos 𝕜
          (UntwistedLie L.toHomLieAlgebra hα.toHomLie)).toSubmodule.subtype.comp
        (nonUnitalAlgEquivToLinearEquiv (regularPBWGradedEquiv L hα)).toLinearMap) =
      TauCeti.SymmetricAlgebra.homogeneousSubmodule 𝕜
        (UntwistedLie L.toHomLieAlgebra hα.toHomLie) p.1 := by
  ext s
  simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.comp_apply,
    Submodule.coe_subtype, LinearEquiv.coe_coe, nonUnitalAlgEquivToLinearEquiv_apply]
  refine ⟨by rintro ⟨_, ⟨x, rfl⟩, rfl⟩; rw [coe_regularPBWGradedEquiv_lof]
             exact (regularPBWGradedPieceEquiv L hα p x).2,
    fun hs ↦ ⟨DirectSum.lof 𝕜 _ _ p ((regularPBWGradedPieceEquiv L hα p).symm ⟨s, hs⟩), ⟨_, rfl⟩,
      by rw [coe_regularPBWGradedEquiv_lof, LinearEquiv.apply_symm_apply]⟩⟩

end OverField

end RegularPBWGraded

/-! ### 4. Ordered $*$-Monomial PBW Bases -/

section OrderedMonomialBasis

/-- Nonempty non-decreasing words $(i_1, \dots, i_r)$ ($r \ge 1$, $i_1 \le \cdots \le i_r$) in a
linearly ordered index type `ι`. -/
def OrderedPosWord (ι : Type w) [LinearOrder ι] : Type w :=
  { w : List ι // w ≠ [] ∧ w.Pairwise (· ≤ ·) }

section WordEquiv
variable {ι : Type w} [LinearOrder ι]

/-- Bijection between nonempty non-decreasing words `OrderedPosWord ι` and nonzero finitely
supported exponent vectors `{n : ι →₀ ℕ // n ≠ 0}` via multiset sorting. -/
noncomputable def orderedPosWordEquivFinsupp :
    OrderedPosWord ι ≃ {n : ι →₀ ℕ // n ≠ 0} where
  toFun ω :=
    ⟨Multiset.toFinsupp (↑ω.1 : Multiset ι), fun h0 ↦ by
      have hm : (↑ω.1 : Multiset ι) = 0 :=
        Multiset.toFinsupp.injective (h0.trans (map_zero _).symm)
      exact ω.2.1 (by simpa using congrArg Multiset.card hm)⟩
  invFun n :=
    ⟨n.1.toMultiset.sort (· ≤ ·),
      ⟨fun hnil ↦ by
        have hlen : (n.1.toMultiset.sort (· ≤ ·)).length = 0 := by rw [hnil]; rfl
        rw [Multiset.length_sort, Finsupp.card_toMultiset_eq_degree,
          Finsupp.degree_eq_zero_iff] at hlen
        exact n.2 hlen,
       Multiset.pairwise_sort n.1.toMultiset (· ≤ ·)⟩⟩
  left_inv ω := by
    apply Subtype.ext
    change (Multiset.toFinsupp (↑ω.1 : Multiset ι)).toMultiset.sort (· ≤ ·) = ω.1
    rw [Multiset.toFinsupp_toMultiset]
    have hperm : ((↑ω.1 : Multiset ι).sort (· ≤ ·)).Perm ω.1 :=
      Multiset.coe_eq_coe.mp (Multiset.sort_eq (↑ω.1 : Multiset ι) (· ≤ ·))
    exact hperm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm)
      (Multiset.pairwise_sort (↑ω.1 : Multiset ι) (· ≤ ·)) ω.2.2
  right_inv n := by
    apply Subtype.ext
    change Multiset.toFinsupp (↑(n.1.toMultiset.sort (· ≤ ·)) : Multiset ι) = n.1
    rw [Multiset.sort_eq, Finsupp.toMultiset_toFinsupp]
@[simp, grind =] theorem val_orderedPosWordEquivFinsupp (ω : OrderedPosWord ι) :
    (orderedPosWordEquivFinsupp ω).1 = Multiset.toFinsupp (↑ω.1 : Multiset ι) := rfl
@[simp, grind =] theorem val_orderedPosWordEquivFinsupp_symm (n : {n : ι →₀ ℕ // n ≠ 0}) :
    (orderedPosWordEquivFinsupp.symm n).1 = n.1.toMultiset.sort (· ≤ ·) := rfl
theorem sort_orderedPosWordEquivFinsupp (ω : OrderedPosWord ι) :
    (orderedPosWordEquivFinsupp ω).1.toMultiset.sort (· ≤ ·) = ω.1 :=
  congrArg Subtype.val (orderedPosWordEquivFinsupp.symm_apply_apply ω)
theorem degree_orderedPosWordEquivFinsupp (ω : OrderedPosWord ι) :
    (orderedPosWordEquivFinsupp ω).1.degree = ω.1.length := by
  rw [← Finsupp.card_toMultiset_eq_degree, ← Multiset.length_sort (r := (· ≤ ·)),
    sort_orderedPosWordEquivFinsupp]

end WordEquiv

section GeneralBasis
variable {R : Type u} [CommRing R] {g : Type v} [AddCommGroup g] [Module R g] {ι : Type w}

/-- Right-associated $*$-monomial $\iota_U(x_{i_1}) * \cdots * \iota_U(x_{i_r})$ in
`UntwistedEnveloping L hα` attached to a nonempty word `w : List ι`. -/
noncomputable def regularUntwistedStarMonomial (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : ι → g) (w : List ι) (hw : w ≠ []) : UntwistedEnveloping L hα :=
  nonEmptyProd (w.map fun i ↦ toUntwistedAssoc (universalEnvelopingHomAlg L)
    (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L (x i))) (by simpa using hw)
theorem regularUntwistedStarMonomial_def (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : ι → g) (w : List ι) (hw : w ≠ []) :
    regularUntwistedStarMonomial L hα x w hw =
      nonEmptyProd (w.map fun i ↦ toUntwistedAssoc (universalEnvelopingHomAlg L)
        (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L (x i))) (by simpa using hw) := rfl
@[simp, grind =] theorem regularUntwistedStarMonomial_singleton
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (x : ι → g) (i : ι) :
    regularUntwistedStarMonomial L hα x [i] (List.cons_ne_nil i []) =
      toUntwistedAssoc (universalEnvelopingHomAlg L)
        (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L (x i)) := rfl
@[simp, grind =] theorem regularUntwistedStarMonomial_cons_cons
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : ι → g) (i j : ι) (js : List ι) (hw : i :: j :: js ≠ [] := List.cons_ne_nil _ _) :
    regularUntwistedStarMonomial L hα x (i :: j :: js) hw =
      toUntwistedAssoc (universalEnvelopingHomAlg L)
          (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L (x i)) *
        regularUntwistedStarMonomial L hα x (j :: js) (List.cons_ne_nil j js) := rfl

/-- Right-associated $*$-monomial $\iota_U(x_{i_1}) * \cdots * \iota_U(x_{i_r})$ viewed directly
in `UniversalEnvelopingHomCarrier L`. -/
noncomputable def regularStarMonomial (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : ι → g) (w : List ι) (hw : w ≠ []) : UniversalEnvelopingHomCarrier L :=
  ofUntwistedAssoc (universalEnvelopingHomAlg L) (isRegular_universalEnvelopingHomAlg hα)
    (regularUntwistedStarMonomial L hα x w hw)
theorem regularStarMonomial_def (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : ι → g) (w : List ι) (hw : w ≠ []) :
    regularStarMonomial L hα x w hw =
      ofUntwistedAssoc (universalEnvelopingHomAlg L) (isRegular_universalEnvelopingHomAlg hα)
        (nonEmptyProd (w.map fun i ↦ toUntwistedAssoc (universalEnvelopingHomAlg L)
          (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L (x i)))
          (by simpa using hw)) := rfl
@[simp, grind =] theorem regularStarMonomial_singleton
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular) (x : ι → g) (i : ι) :
    regularStarMonomial L hα x [i] (List.cons_ne_nil i []) = ιEnveloping L (x i) := rfl
@[simp, grind =] theorem regularStarMonomial_cons_cons
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (x : ι → g) (i j : ι) (js : List ι) (hw : i :: j :: js ≠ [] := List.cons_ne_nil _ _) :
    regularStarMonomial L hα x (i :: j :: js) hw =
      ((universalEnvelopingHomAlg L).twistEquiv (isRegular_universalEnvelopingHomAlg hα)).symm
        ((universalEnvelopingHomAlg L).mul (ιEnveloping L (x i))
          (regularStarMonomial L hα x (j :: js) (List.cons_ne_nil j js))) := rfl

variable [LinearOrder ι]

/-- Ordered $*$-monomial PBW `R`-basis of `UntwistedEnveloping L hα` associated to any linearly
ordered `R`-basis `b : Module.Basis ι R g`. -/
noncomputable def regularUntwistedPBWWordBasis (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (b : Module.Basis ι R g) :
    Module.Basis (OrderedPosWord ι) R (UntwistedEnveloping L hα) :=
  ((pbwBasisPos (b.map (toUntwistedLie L.toHomLieAlgebra hα.toHomLie))).reindex
      orderedPosWordEquivFinsupp.symm).map
    (nonUnitalAlgEquivToLinearEquiv (regularUntwistedComparisonEquiv L hα)).symm
@[simp, grind =] theorem regularUntwistedPBWWordBasis_apply
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (b : Module.Basis ι R g) (ω : OrderedPosWord ι) :
    regularUntwistedPBWWordBasis L hα b ω =
      regularUntwistedStarMonomial L hα b ω.1 ω.2.1 := by
  let g₀ := UntwistedLie L.toHomLieAlgebra hα.toHomLie
  let b₀ := b.map (toUntwistedLie L.toHomLieAlgebra hα.toHomLie)
  let n := orderedPosWordEquivFinsupp ω
  rw [regularUntwistedPBWWordBasis, Module.Basis.map_apply, Module.Basis.reindex_apply,
    Equiv.symm_symm, nonUnitalAlgEquivToLinearEquiv_symm_apply, pbwBasisPos_apply]
  change (regularUntwistedComparisonEquiv L hα).symm
      (nonEmptyProd (((n.1.toMultiset.sort (· ≤ ·)).map b₀).map (ιPosLinear R g₀))
        (by simpa using pbwPosWord_ne_nil b₀ n)) = _
  rw [NonUnitalAlgEquiv.map_nonEmptyProd]
  refine nonEmptyProd_congr ?_ _ _
  have hsort : n.1.toMultiset.sort (· ≤ ·) = ω.1 := sort_orderedPosWordEquivFinsupp ω
  calc
    (((n.1.toMultiset.sort (· ≤ ·)).map b₀).map (ιPosLinear R g₀)).map
        (regularUntwistedComparisonEquiv L hα).symm =
      ((ω.1.map b₀).map (ιPosLinear R g₀)).map
        (regularUntwistedComparisonEquiv L hα).symm := by rw [hsort]
    _ = ω.1.map fun i ↦ toUntwistedAssoc (universalEnvelopingHomAlg L)
          (isRegular_universalEnvelopingHomAlg hα) (ιEnveloping L (b i)) := by
        simp only [List.map_map, Function.comp_def, b₀, Module.Basis.map_apply,
          regularUntwistedComparisonEquiv_symm_apply]
        congr 1; funext i
        exact regularInverseUntwistedHom_ιPosLinear L hα
          (toUntwistedLie L.toHomLieAlgebra hα.toHomLie (b i))

/-- Ordered $*$-monomial PBW `R`-basis of `UniversalEnvelopingHomCarrier L` associated to any
linearly ordered `R`-basis `b : Module.Basis ι R g`. -/
noncomputable def regularPBWWordBasis (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (b : Module.Basis ι R g) :
    Module.Basis (OrderedPosWord ι) R (UniversalEnvelopingHomCarrier L) :=
  (regularUntwistedPBWWordBasis L hα b).map
    (ofUntwistedAssoc (universalEnvelopingHomAlg L) (isRegular_universalEnvelopingHomAlg hα))
@[simp, grind =] theorem regularPBWWordBasis_apply (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (b : Module.Basis ι R g) (ω : OrderedPosWord ι) :
    regularPBWWordBasis L hα b ω = regularStarMonomial L hα b ω.1 ω.2.1 := by
  rw [regularPBWWordBasis, Module.Basis.map_apply, regularUntwistedPBWWordBasis_apply]; rfl
private theorem regularComparisonEquiv_regularPBWWordBasis
    (L : HomLieDerAlgebra R g) (hα : L.IsRegular)
    (b : Module.Basis ι R g) (ω : OrderedPosWord ι) :
    regularComparisonEquiv L hα (regularPBWWordBasis L hα b ω) =
      pbwBasisPos (b.map (toUntwistedLie L.toHomLieAlgebra hα.toHomLie))
        (orderedPosWordEquivFinsupp ω) := by
  rw [regularPBWWordBasis, Module.Basis.map_apply, ofUntwistedAssoc_apply,
    ← regularUntwistedComparisonEquiv_apply, regularUntwistedPBWWordBasis,
    Module.Basis.map_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
    nonUnitalAlgEquivToLinearEquiv_symm_apply,
    (regularUntwistedComparisonEquiv L hα).apply_symm_apply]

/-- Adaptation of `regularPBWWordBasis L hα b` to the PBW filtration: for every $p \ge 0$,
`regularPBWFiltrationSubmodule L hα p` is spanned by the ordered $*$-monomial basis vectors of
word length at most `p`. -/
theorem span_image_regularPBWWordBasis_eq_filtration (L : HomLieDerAlgebra R g)
    (hα : L.IsRegular) (b : Module.Basis ι R g) (p : ℕ) :
    Submodule.span R (regularPBWWordBasis L hα b '' {ω : OrderedPosWord ι | ω.1.length ≤ p}) =
      regularPBWFiltrationSubmodule L hα p := by
  let g₀ := UntwistedLie L.toHomLieAlgebra hα.toHomLie
  let b₀ := b.map (toUntwistedLie L.toHomLieAlgebra hα.toHomLie)
  apply Submodule.map_injective_of_injective (regularComparisonEquiv L hα).toLinearEquiv.injective
  have hmap_filt :
      (regularPBWFiltrationSubmodule L hα p).map
          (regularComparisonEquiv L hα).toLinearEquiv.toLinearMap =
        filtrationPosSubmodule R g₀ p := by
    ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    refine ⟨by rintro ⟨u, hu, rfl⟩; exact hu,
      fun hv ↦ ⟨(regularComparisonEquiv L hα).symm v, ?_,
        HomAssocDerEquiv.apply_symm_apply _ v⟩⟩
    change regularComparisonEquiv L hα ((regularComparisonEquiv L hα).symm v) ∈
      filtrationPosSubmodule R g₀ p
    rwa [HomAssocDerEquiv.apply_symm_apply]
  rw [hmap_filt, Submodule.map_span, ← Set.image_comp]
  have himg :
      ((regularComparisonEquiv L hα).toLinearEquiv.toLinearMap ∘ regularPBWWordBasis L hα b) ''
          {ω : OrderedPosWord ι | ω.1.length ≤ p} =
        pbwBasisPos b₀ '' {n : {n : ι →₀ ℕ // n ≠ 0} | n.1.degree ≤ p} := by
    ext v
    simp only [Set.mem_image, Function.comp_apply, Set.mem_ofPred_eq, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨ω, hlen, rfl⟩
      refine ⟨orderedPosWordEquivFinsupp ω, by rwa [degree_orderedPosWordEquivFinsupp], ?_⟩
      exact (regularComparisonEquiv_regularPBWWordBasis L hα b ω).symm
    · rintro ⟨n, hdeg, rfl⟩
      let ω := orderedPosWordEquivFinsupp.symm n
      have hn : orderedPosWordEquivFinsupp ω = n := orderedPosWordEquivFinsupp.apply_symm_apply n
      refine ⟨ω, by rw [← degree_orderedPosWordEquivFinsupp, hn]; exact hdeg, ?_⟩
      change regularComparisonEquiv L hα (regularPBWWordBasis L hα b ω) = pbwBasisPos b₀ n
      rw [regularComparisonEquiv_regularPBWWordBasis, hn]
  rw [himg, span_image_pbwBasisPos_eq_filtrationPos]

end GeneralBasis

section FiniteDimensionalOverField
variable {𝕜 : Type u} [Field 𝕜] {g : Type v} [AddCommGroup g] [Module 𝕜 g]

/-- Finite-dimensional ordered $*$-monomial PBW `𝕜`-basis of `UntwistedEnveloping L hα` attached
to an ordered basis `b : Module.Basis (Fin n) 𝕜 g` ($x_1 < \cdots < x_n$). -/
noncomputable def regularUntwistedFinPBWBasis {n : ℕ}
    (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular) (b : Module.Basis (Fin n) 𝕜 g) :
    Module.Basis (OrderedPosWord (Fin n)) 𝕜 (UntwistedEnveloping L hα) :=
  regularUntwistedPBWWordBasis L hα b
@[simp, grind =] theorem regularUntwistedFinPBWBasis_apply {n : ℕ}
    (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular) (b : Module.Basis (Fin n) 𝕜 g)
    (ω : OrderedPosWord (Fin n)) :
    regularUntwistedFinPBWBasis L hα b ω =
      regularUntwistedStarMonomial L hα b ω.1 ω.2.1 :=
  regularUntwistedPBWWordBasis_apply L hα b ω

/-- Finite-dimensional ordered $*$-monomial PBW `𝕜`-basis of `UniversalEnvelopingHomCarrier L`
attached to an ordered basis `b : Module.Basis (Fin n) 𝕜 g` ($x_1 < \cdots < x_n$), with basis
elements $\iota_U(x_{i_1}) * \cdots * \iota_U(x_{i_r})$ for $r \ge 1$ and
$i_1 \le \cdots \le i_r$. -/
noncomputable def regularFinPBWBasis {n : ℕ}
    (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular) (b : Module.Basis (Fin n) 𝕜 g) :
    Module.Basis (OrderedPosWord (Fin n)) 𝕜 (UniversalEnvelopingHomCarrier L) :=
  regularPBWWordBasis L hα b
theorem regularFinPBWBasis_def {n : ℕ}
    (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular) (b : Module.Basis (Fin n) 𝕜 g) :
    regularFinPBWBasis L hα b = regularPBWWordBasis L hα b := rfl
@[simp, grind =] theorem regularFinPBWBasis_apply {n : ℕ}
    (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular) (b : Module.Basis (Fin n) 𝕜 g)
    (ω : OrderedPosWord (Fin n)) :
    regularFinPBWBasis L hα b ω = regularStarMonomial L hα b ω.1 ω.2.1 :=
  regularPBWWordBasis_apply L hα b ω

/-- Canonical ordered $*$-monomial PBW `𝕜`-basis of `UniversalEnvelopingHomCarrier L` for any
finite-dimensional regular `HomLieDerAlgebra` over `𝕜`, indexed by ordered positive words in
`Fin (Module.finrank 𝕜 g)`. -/
noncomputable def regularFinrankPBWBasis [FiniteDimensional 𝕜 g]
    (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular) :
    Module.Basis (OrderedPosWord (Fin (Module.finrank 𝕜 g))) 𝕜
      (UniversalEnvelopingHomCarrier L) :=
  regularFinPBWBasis L hα (Module.finBasis 𝕜 g)
theorem regularFinrankPBWBasis_apply [FiniteDimensional 𝕜 g]
    (L : HomLieDerAlgebra 𝕜 g) (hα : L.IsRegular)
    (ω : OrderedPosWord (Fin (Module.finrank 𝕜 g))) :
    regularFinrankPBWBasis L hα ω =
      regularStarMonomial L hα (Module.finBasis 𝕜 g) ω.1 ω.2.1 :=
  regularFinPBWBasis_apply L hα (Module.finBasis 𝕜 g) ω

end FiniteDimensionalOverField

end OrderedMonomialBasis

/-! ### 5. Involutive Specialization ($\alpha^2 = \mathrm{id}$) -/

section InvolutiveCommRing
variable {R : Type u} [CommRing R] {g : Type v} [AddCommGroup g] [Module R g]

/-- Every involutive Hom-Lie algebra ($\alpha(\alpha(x)) = x$ for all $x$) is regular. -/
theorem HomLieAlgebra.isRegular_of_involutive (L : HomLieAlgebra R g)
    (hinv : ∀ x : g, L.twist (L.twist x) = x) : L.IsRegular :=
  Function.Involutive.bijective hinv

/-- Every involutive Hom-Lie algebra with an $\alpha$-derivation ($\alpha(\alpha(x)) = x$ for all
$x$) is regular. -/
theorem HomLieDerAlgebra.isRegular_of_involutive (L : HomLieDerAlgebra R g)
    (hinv : ∀ x : g, L.twist (L.twist x) = x) : L.IsRegular :=
  Function.Involutive.bijective hinv

/-- Comparison isomorphism in $\mathbf{HomAsDer}_\alpha$ specialized to an involutive
`HomLieDerAlgebra`. -/
noncomputable def involutiveComparisonEquiv (L : HomLieDerAlgebra R g)
    (hinv : ∀ x : g, L.twist (L.twist x) = x) :
    HomAssocDerEquiv (universalEnvelopingHomAlg L)
      (twistedClassicalEnveloping L (L.isRegular_of_involutive hinv)) :=
  regularComparisonEquiv L (L.isRegular_of_involutive hinv)

end InvolutiveCommRing

section InvolutiveField
variable {𝕜 : Type u} [Field 𝕜] {g : Type v} [AddCommGroup g] [Module 𝕜 g]

/-- Graded PBW isomorphism
$\mathrm{gr}(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), *) \xrightarrow{\sim} S^+(\mathfrak{g}_0)$
specialized to an involutive `HomLieDerAlgebra` over a field `𝕜`. -/
noncomputable def involutivePBWGradedEquiv (L : HomLieDerAlgebra 𝕜 g)
    (hinv : ∀ x : g, L.twist (L.twist x) = x) :
    AssociatedGradedNonUnital
        (regularUntwistedFiltration L (L.isRegular_of_involutive hinv)) ≃ₙₐ[𝕜]
      SymmetricAlgebraPos 𝕜
        (UntwistedLie L.toHomLieAlgebra (L.isRegular_of_involutive hinv).toHomLie) :=
  regularPBWGradedEquiv L (L.isRegular_of_involutive hinv)

/-- Finite-dimensional ordered $*$-monomial PBW basis specialized to an involutive
`HomLieDerAlgebra` over a field `𝕜`. -/
noncomputable def involutiveFinPBWBasis {n : ℕ} (L : HomLieDerAlgebra 𝕜 g)
    (hinv : ∀ x : g, L.twist (L.twist x) = x) (b : Module.Basis (Fin n) 𝕜 g) :
    Module.Basis (OrderedPosWord (Fin n)) 𝕜 (UniversalEnvelopingHomCarrier L) :=
  regularFinPBWBasis L (L.isRegular_of_involutive hinv) b

end InvolutiveField

/-! ### 6. Intended-Domain Verification on the 3-Dimensional Twisted Heisenberg Hom-Lie Algebra -/

section HeisenbergVerification
variable (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜]

/-- Injectivity of the canonical map
$\iota_U : \mathfrak{h} \to \mathcal{U}_{\mathrm{m}}(\mathfrak{h})$ for the 3-dimensional twisted
Heisenberg Hom-Lie algebra with $\alpha$-derivation. -/
theorem heisenberg_ιEnveloping_injective :
    Function.Injective (ιEnveloping (heisenbergHomLieDer 𝕜)) :=
  ιEnveloping_injective (heisenbergHomLieDer 𝕜) (heisenbergHomLieDer_isRegular 𝕜)

/-- Non-vanishing of the generator $\iota_U(x)$ in $\mathcal{U}_{\mathrm{m}}(\mathfrak{h})$. -/
theorem heisenberg_ιEnveloping_x_ne_zero :
    ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergX ≠ 0 := by
  intro hx
  have h0 : (heisenbergX : HeisenbergLie 𝕜) = 0 :=
    heisenberg_ιEnveloping_injective 𝕜 (hx.trans (map_zero _).symm)
  rw [← heisenbergBasis_zero (𝕜 := 𝕜)] at h0
  exact (heisenbergBasis 𝕜).ne_zero 0 h0

/-- Non-vanishing of the central generator $\iota_U(z)$ in
$\mathcal{U}_{\mathrm{m}}(\mathfrak{h})$. -/
theorem heisenberg_ιEnveloping_z_ne_zero :
    ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergZ ≠ 0 := by
  intro hz
  have h0 : (heisenbergZ : HeisenbergLie 𝕜) = 0 :=
    heisenberg_ιEnveloping_injective 𝕜 (hz.trans (map_zero _).symm)
  rw [← heisenbergBasis_two (𝕜 := 𝕜)] at h0
  exact (heisenbergBasis 𝕜).ne_zero 2 h0

/-- Exact commutator identity $\iota_U(x) * \iota_U(y) - \iota_U(y) * \iota_U(x) = \iota_U(z)$ for
the untwisted product $*$ on $\mathcal{U}_{\mathrm{m}}(\mathfrak{h})$. -/
theorem heisenberg_untwisted_star_commutator_x_y :
    toUntwistedAssoc (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜))
        (isRegular_universalEnvelopingHomAlg (heisenbergHomLieDer_isRegular 𝕜))
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergX) *
      toUntwistedAssoc (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜))
        (isRegular_universalEnvelopingHomAlg (heisenbergHomLieDer_isRegular 𝕜))
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergY) -
      toUntwistedAssoc (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜))
        (isRegular_universalEnvelopingHomAlg (heisenbergHomLieDer_isRegular 𝕜))
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergY) *
      toUntwistedAssoc (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜))
        (isRegular_universalEnvelopingHomAlg (heisenbergHomLieDer_isRegular 𝕜))
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergX) =
      toUntwistedAssoc (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜))
        (isRegular_universalEnvelopingHomAlg (heisenbergHomLieDer_isRegular 𝕜))
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergZ) := by
  let L := heisenbergHomLieDer 𝕜
  let hα := heisenbergHomLieDer_isRegular 𝕜
  have hlie := (ιUntwistedEnveloping L hα).map_lie
    (x := toUntwistedLie L.toHomLieAlgebra hα.toHomLie heisenbergX)
    (y := toUntwistedLie L.toHomLieAlgebra hα.toHomLie heisenbergY)
  have hval := (congrArg ofCommutatorRing hlie).symm
  simp only [commutatorRing_lie_def, ofCommutatorRing_ιUntwistedEnveloping,
    val_toUntwistedLie, UntwistedLie.val_lie] at hval
  have hbr : (L.toHomLieAlgebra.twistEquiv hα.toHomLie).symm
      (L.bracket heisenbergX heisenbergY) = heisenbergZ := by
    apply (L.toHomLieAlgebra.twistEquiv hα.toHomLie).injective
    rw [LinearEquiv.apply_symm_apply, HomLieAlgebra.twistEquiv_apply]
    change heisenbergAlpha 𝕜 ⁅(heisenbergX : HeisenbergLie 𝕜), heisenbergY⁆ =
      heisenbergAlpha 𝕜 heisenbergZ
    rw [heisenberg_lie_x_y]
  rwa [hbr] at hval

/-- Non-commutativity of the untwisted product $*$ on $\mathcal{U}_{\mathrm{m}}(\mathfrak{h})$:
$\iota_U(x) * \iota_U(y) \ne \iota_U(y) * \iota_U(x)$. -/
theorem heisenberg_untwisted_star_mul_ne_comm :
    toUntwistedAssoc (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜))
        (isRegular_universalEnvelopingHomAlg (heisenbergHomLieDer_isRegular 𝕜))
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergX) *
      toUntwistedAssoc (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜))
        (isRegular_universalEnvelopingHomAlg (heisenbergHomLieDer_isRegular 𝕜))
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergY) ≠
      toUntwistedAssoc (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜))
        (isRegular_universalEnvelopingHomAlg (heisenbergHomLieDer_isRegular 𝕜))
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergY) *
      toUntwistedAssoc (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜))
        (isRegular_universalEnvelopingHomAlg (heisenbergHomLieDer_isRegular 𝕜))
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergX) := by
  intro heq
  have hsub :
      toUntwistedAssoc (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜))
          (isRegular_universalEnvelopingHomAlg (heisenbergHomLieDer_isRegular 𝕜))
          (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergZ) = 0 := by
    rw [← heisenberg_untwisted_star_commutator_x_y 𝕜, heq, sub_self]
  exact heisenberg_ιEnveloping_z_ne_zero 𝕜 (congrArg UntwistedAssoc.val hsub)

/-- Non-commutativity of the Hom-associative product $\mu_U$ on
$\mathcal{U}_{\mathrm{m}}(\mathfrak{h})$: $\iota_U(x)\iota_U(y) \ne \iota_U(y)\iota_U(x)$. -/
theorem heisenberg_enveloping_mul_ne_comm :
    (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜)).mul
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergX)
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergY) ≠
      (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜)).mul
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergY)
        (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergX) := by
  intro heq
  have hbr := ιEnveloping_map_bracket (heisenbergHomLieDer 𝕜) heisenbergX heisenbergY
  rw [heq, sub_self, heisenbergHomLieDer_bracket_x_y, map_smul, smul_eq_zero] at hbr
  exact hbr.elim (by norm_num) (heisenberg_ιEnveloping_z_ne_zero 𝕜)

/-- Non-vanishing of the $\alpha_U$-derivation $D_U$ on $\iota_U(x)$ in
$\mathcal{U}_{\mathrm{m}}(\mathfrak{h})$. -/
theorem heisenberg_enveloping_deriv_x_ne_zero :
    (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜)).deriv
      (ιEnveloping (heisenbergHomLieDer 𝕜) heisenbergX) ≠ 0 := by
  rw [← ιEnveloping_map_deriv, heisenbergHomLieDer_deriv_x, map_smul]
  exact smul_ne_zero (by norm_num) (heisenberg_ιEnveloping_x_ne_zero 𝕜)

/-- Explicit ordered $*$-monomial PBW `𝕜`-basis of $\mathcal{U}_{\mathrm{m}}(\mathfrak{h})$ for
the 3-dimensional twisted Heisenberg Hom-Lie algebra with $\alpha$-derivation. -/
noncomputable def heisenbergEnvelopingPBWBasis :
    Module.Basis (OrderedPosWord (Fin 3)) 𝕜
      (UniversalEnvelopingHomCarrier (heisenbergHomLieDer 𝕜)) :=
  regularFinPBWBasis (heisenbergHomLieDer 𝕜) (heisenbergHomLieDer_isRegular 𝕜)
    (heisenbergBasis 𝕜)
@[simp, grind =] theorem heisenbergEnvelopingPBWBasis_apply (ω : OrderedPosWord (Fin 3)) :
    heisenbergEnvelopingPBWBasis 𝕜 ω =
      regularStarMonomial (heisenbergHomLieDer 𝕜) (heisenbergHomLieDer_isRegular 𝕜)
        (heisenbergBasis 𝕜) ω.1 ω.2.1 :=
  regularFinPBWBasis_apply (heisenbergHomLieDer 𝕜) (heisenbergHomLieDer_isRegular 𝕜)
    (heisenbergBasis 𝕜) ω

end HeisenbergVerification

end Papers.arxiv_2609_23522
