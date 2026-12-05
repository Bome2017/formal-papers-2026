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

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Papers.arxiv_2609_23522.FreeHomAlgebra

/-!
# Universal Enveloping Algebras of Hom-Lie Algebras with α-Derivations

Construction and universal property of the universal enveloping Hom-associative algebra
$(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U)$ of a Hom-Lie algebra with an
$\alpha$-derivation $(\mathfrak{g}, [\cdot, \cdot], \alpha, d)$ over a commutative ring `R`, its
uniqueness up to unique isomorphism, the left-adjoint enveloping functor
$\mathcal{U}_{\mathrm{m}, \mathrm{Der}_\alpha} : \mathbf{HomLieDer}_\alpha \to
\mathbf{HomAsDer}_\alpha$, and preservation of regularity.

## Main declarations

- `homAssocRelElem`, `homAssocRelSet`, `bracketRelElem`, `bracketRelSet`, `envelopingIdeal`:
  Hom-associativity generators $\mathrm{As}(u, v, w)$, bracket-commutator generators $R(x, y)$,
  and the two-sided defining ideal $I = \langle S_{\mathrm{as}} \cup S_{\mathrm{br}} \rangle$ in
  $\mathcal{F}_{\mathrm{m}}(\mathfrak{g})$.
- `freeDerivExt_homAssocRelElem`, `twist_homAssocRelElem`, `freeDerivExt_bracketRelElem`,
  `twist_bracketRelElem`, `deriv_mem_envelopingIdeal`, `twist_mem_envelopingIdeal`,
  `isHomIdeal_envelopingIdeal`, `envelopingIdeal_stable`: stability of $I$ under
  $\alpha_{\mathrm{m}}$ and $\widehat{d}$.
- `UniversalEnvelopingHomCarrier`, `mkEnveloping`, `mkEnvelopingHomAlgebraHom`,
  `universalEnvelopingHomAlg`, `ιEnveloping`: quotient carrier
  $\mathcal{U}_{\mathrm{m}}(\mathfrak{g}) = \mathcal{F}_{\mathrm{m}}(\mathfrak{g}) / I$, induced
  `HomAssocDerAlgebra` structure $(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U)$,
  and canonical morphism $\iota_U = \pi_I \circ j$.
- `IsUniversalEnveloping`, `liftEnveloping`, `liftEnveloping_ι`, `liftEnveloping_comp_ι`,
  `enveloping_hom_ext`, `liftEnveloping_unique`, `isUniversalEnveloping_universalEnvelopingHomAlg`,
  `universalEnvelopingEquiv`, `universalEnvelopingEquiv_unique`: universal property of
  $\mathcal{U}_{\mathrm{m}}(\mathfrak{g})$ and uniqueness up to unique isomorphism in Lean with
  standard axioms.
- `mapEnveloping`, `mapEnvelopingEquiv`, `envelopingFunctor`, `envelopingAdjunction`:
  functoriality of $\mathcal{U}_{\mathrm{m}}(\mathfrak{g})$ and the adjunction
  $\mathcal{U}_{\mathrm{m}, \mathrm{Der}_\alpha} \dashv HLie_{\mathrm{Der}_\alpha}$.
- `twistHomLieDerHom`, `twistInvHomLieDerHom`, `twistHomAssocDerHom`, `envelopingTwistEquiv`,
  `isRegular_universalEnvelopingHomAlg`, `isRegular_universalEnveloping_heisenberg`: preservation
  of regularity (bijectivity of $\alpha_U$ whenever $\alpha$ is bijective).

## Source correspondence

- `UEHom.tex`, Section 3.3 (lines 1134–1270):
  - Defining generators and `\label{lem:defining-ideal-stable}` (lines 1134–1198):
    `homAssocRelElem`, `homAssocRelSet`, `bracketRelElem`, `bracketRelSet`, `envelopingIdeal`,
    `freeDerivExt_homAssocRelElem`, `twist_homAssocRelElem`, `freeDerivExt_bracketRelElem`,
    `twist_bracketRelElem`, `deriv_mem_envelopingIdeal`, `twist_mem_envelopingIdeal`,
    `isHomIdeal_envelopingIdeal`, `envelopingIdeal_stable`.
  - `\label{prop:Um-HomAsDer}` (lines 1200–1248): `UniversalEnvelopingHomCarrier`, `mkEnveloping`,
    `universalEnvelopingHomAlg`.
  - `\label{prop:iota-der}` (lines 1250–1269): `ιEnveloping`.
- `UEHom.tex`, Section 3.4 (lines 1271–1500):
  - Definition of universal enveloping algebra (lines 1273–1308): `IsUniversalEnveloping`.
  - `\label{thm:main}` (lines 1310–1454): `liftEnveloping`, `enveloping_hom_ext`,
    `liftEnveloping_unique`, `isUniversalEnveloping_universalEnvelopingHomAlg`,
    `universalEnvelopingEquiv`, `universalEnvelopingEquiv_unique`.
  - `\label{cor:functor-adjunction}` (lines 1460–1499): `mapEnveloping`, `mapEnvelopingEquiv`,
    `envelopingFunctor`, `envelopingAdjunction`.
- `UEHom.tex`, Section 4.2, `\label{lem:regularity-envelope}`
  (lines 1641–1690): `twistHomLieDerHom`, `twistInvHomLieDerHom`, `twistHomAssocDerHom`,
  `envelopingTwistEquiv`, `isRegular_universalEnvelopingHomAlg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_23522

open CategoryTheory

universe u v w z

/-! ### 1. Defining Ideal, Generator Identities, and Quotient Enveloping Algebra -/

noncomputable section DefiningIdealAndQuotient

variable {R : Type u} [CommRing R] {g : Type v} [AddCommGroup g] [Module R g]

/-- Hom-associativity relation element
$\mathrm{As}(u, v, w) := \alpha_{\mathrm{m}}(u)(vw) - (uv)\alpha_{\mathrm{m}}(w)$ in
$\mathcal{F}_{\mathrm{m}}(\mathfrak{g})$. -/
def homAssocRelElem (L : HomLieDerAlgebra R g)
    (u v w : FreeHomNonAssocAlgebra L.toHomModule) : FreeHomNonAssocAlgebra L.toHomModule :=
  (freeHomAlgebra L.toHomModule).mul ((freeHomAlgebra L.toHomModule).twist u)
      ((freeHomAlgebra L.toHomModule).mul v w) -
    (freeHomAlgebra L.toHomModule).mul ((freeHomAlgebra L.toHomModule).mul u v)
      ((freeHomAlgebra L.toHomModule).twist w)

theorem homAssocRelElem_def (L : HomLieDerAlgebra R g)
    (u v w : FreeHomNonAssocAlgebra L.toHomModule) :
    homAssocRelElem L u v w =
      (freeHomAlgebra L.toHomModule).mul ((freeHomAlgebra L.toHomModule).twist u)
          ((freeHomAlgebra L.toHomModule).mul v w) -
        (freeHomAlgebra L.toHomModule).mul ((freeHomAlgebra L.toHomModule).mul u v)
          ((freeHomAlgebra L.toHomModule).twist w) := rfl

/-- Identification $\mathrm{As}(u, v, w) = -\mathrm{as}_{\mathcal{F}_{\mathrm{m}}(\mathfrak{g})}
(u, v, w)$ with the negated Hom-associator. -/
theorem homAssocRelElem_eq_neg_homAssociator (L : HomLieDerAlgebra R g)
    (u v w : FreeHomNonAssocAlgebra L.toHomModule) :
    homAssocRelElem L u v w = -(freeHomAlgebra L.toHomModule).homAssociator u v w :=
  (neg_sub _ _).symm

/-- Generating set $S_{\mathrm{as}}$ of Hom-associativity relations in
$\mathcal{F}_{\mathrm{m}}(\mathfrak{g})$. -/
def homAssocRelSet (L : HomLieDerAlgebra R g) : Set (FreeHomNonAssocAlgebra L.toHomModule) :=
  { z | ∃ u v w : FreeHomNonAssocAlgebra L.toHomModule, z = homAssocRelElem L u v w }

theorem homAssocRelSet_def (L : HomLieDerAlgebra R g) :
    homAssocRelSet L =
      { z | ∃ u v w : FreeHomNonAssocAlgebra L.toHomModule, z = homAssocRelElem L u v w } := rfl

@[simp, grind =] theorem mem_homAssocRelSet_iff (L : HomLieDerAlgebra R g)
    (z : FreeHomNonAssocAlgebra L.toHomModule) :
    z ∈ homAssocRelSet L ↔
      ∃ u v w : FreeHomNonAssocAlgebra L.toHomModule, z = homAssocRelElem L u v w := Iff.rfl

theorem homAssocRelElem_mem_homAssocRelSet (L : HomLieDerAlgebra R g)
    (u v w : FreeHomNonAssocAlgebra L.toHomModule) :
    homAssocRelElem L u v w ∈ homAssocRelSet L := ⟨u, v, w, rfl⟩

/-- Bracket-commutator relation element $R(x, y) := j([x, y]) - (j(x)j(y) - j(y)j(x))$ in
$\mathcal{F}_{\mathrm{m}}(\mathfrak{g})$. -/
def bracketRelElem (L : HomLieDerAlgebra R g) (x y : g) : FreeHomNonAssocAlgebra L.toHomModule :=
  ιFreeHom L.toHomModule (L.bracket x y) -
    ((freeHomAlgebra L.toHomModule).mul (ιFreeHom L.toHomModule x) (ιFreeHom L.toHomModule y) -
      (freeHomAlgebra L.toHomModule).mul (ιFreeHom L.toHomModule y) (ιFreeHom L.toHomModule x))

theorem bracketRelElem_def (L : HomLieDerAlgebra R g) (x y : g) :
    bracketRelElem L x y =
      ιFreeHom L.toHomModule (L.bracket x y) -
        ((freeHomAlgebra L.toHomModule).mul (ιFreeHom L.toHomModule x) (ιFreeHom L.toHomModule y) -
          (freeHomAlgebra L.toHomModule).mul
            (ιFreeHom L.toHomModule y) (ιFreeHom L.toHomModule x)) := rfl

/-- Generating set $S_{\mathrm{br}}$ of bracket-commutator relations in
$\mathcal{F}_{\mathrm{m}}(\mathfrak{g})$. -/
def bracketRelSet (L : HomLieDerAlgebra R g) : Set (FreeHomNonAssocAlgebra L.toHomModule) :=
  { z | ∃ x y : g, z = bracketRelElem L x y }

theorem bracketRelSet_def (L : HomLieDerAlgebra R g) :
    bracketRelSet L = { z | ∃ x y : g, z = bracketRelElem L x y } := rfl

@[simp, grind =] theorem mem_bracketRelSet_iff (L : HomLieDerAlgebra R g)
    (z : FreeHomNonAssocAlgebra L.toHomModule) :
    z ∈ bracketRelSet L ↔ ∃ x y : g, z = bracketRelElem L x y := Iff.rfl

theorem bracketRelElem_mem_bracketRelSet (L : HomLieDerAlgebra R g) (x y : g) :
    bracketRelElem L x y ∈ bracketRelSet L := ⟨x, y, rfl⟩

/-- Two-sided defining ideal $I := \langle S_{\mathrm{as}} \cup S_{\mathrm{br}} \rangle$ of
$\mathcal{F}_{\mathrm{m}}(\mathfrak{g})$. -/
def envelopingIdeal (L : HomLieDerAlgebra R g) :
    Submodule R (FreeHomNonAssocAlgebra L.toHomModule) :=
  twoSidedIdealSpan (freeHomAlgebra L.toHomModule).mul (homAssocRelSet L ∪ bracketRelSet L)

theorem envelopingIdeal_def (L : HomLieDerAlgebra R g) :
    envelopingIdeal L =
      twoSidedIdealSpan (freeHomAlgebra L.toHomModule).mul
        (homAssocRelSet L ∪ bracketRelSet L) := rfl

/-- `envelopingIdeal L` is a two-sided multiplicative ideal of
$(\mathcal{F}_{\mathrm{m}}(\mathfrak{g}), \mu_{\mathrm{m}})$. -/
theorem isTwoSidedMulIdeal_envelopingIdeal (L : HomLieDerAlgebra R g) :
    IsTwoSidedMulIdeal (freeHomAlgebra L.toHomModule).mul (envelopingIdeal L) :=
  isTwoSidedMulIdeal_twoSidedIdealSpan _ _

/-- Every Hom-associativity generator $\mathrm{As}(u, v, w)$ belongs to `envelopingIdeal L`. -/
theorem homAssocRelElem_mem_envelopingIdeal (L : HomLieDerAlgebra R g)
    (u v w : FreeHomNonAssocAlgebra L.toHomModule) :
    homAssocRelElem L u v w ∈ envelopingIdeal L :=
  subset_twoSidedIdealSpan _ _ (Or.inl (homAssocRelElem_mem_homAssocRelSet L u v w))

/-- Every Hom-associator of $\mathcal{F}_{\mathrm{m}}(\mathfrak{g})$ belongs to
`envelopingIdeal L`. -/
theorem homAssociator_mem_envelopingIdeal (L : HomLieDerAlgebra R g)
    (u v w : FreeHomNonAssocAlgebra L.toHomModule) :
    (freeHomAlgebra L.toHomModule).homAssociator u v w ∈ envelopingIdeal L := by
  have h := (envelopingIdeal L).neg_mem (homAssocRelElem_mem_envelopingIdeal L u v w)
  rwa [homAssocRelElem_eq_neg_homAssociator, neg_neg] at h

/-- Every bracket-commutator generator $R(x, y)$ belongs to `envelopingIdeal L`. -/
theorem bracketRelElem_mem_envelopingIdeal (L : HomLieDerAlgebra R g) (x y : g) :
    bracketRelElem L x y ∈ envelopingIdeal L :=
  subset_twoSidedIdealSpan _ _ (Or.inr (bracketRelElem_mem_bracketRelSet L x y))

/-- Three-term expansion of $\widehat{d}$ on Hom-associativity generators:
$\widehat{d}(\mathrm{As}(u, v, w)) = \mathrm{As}(\widehat{d}(u), \alpha_{\mathrm{m}}(v),
\alpha_{\mathrm{m}}(w)) + \mathrm{As}(\alpha_{\mathrm{m}}(u), \widehat{d}(v),
\alpha_{\mathrm{m}}(w)) + \mathrm{As}(\alpha_{\mathrm{m}}(u), \alpha_{\mathrm{m}}(v),
\widehat{d}(w))$. -/
theorem freeDerivExt_homAssocRelElem (L : HomLieDerAlgebra R g)
    (u v w : FreeHomNonAssocAlgebra L.toHomModule) :
    freeDerivExt L (homAssocRelElem L u v w) =
      homAssocRelElem L (freeDerivExt L u)
          ((freeHomAlgebra L.toHomModule).twist v) ((freeHomAlgebra L.toHomModule).twist w) +
        homAssocRelElem L ((freeHomAlgebra L.toHomModule).twist u)
          (freeDerivExt L v) ((freeHomAlgebra L.toHomModule).twist w) +
        homAssocRelElem L ((freeHomAlgebra L.toHomModule).twist u)
          ((freeHomAlgebra L.toHomModule).twist v) (freeDerivExt L w) := by
  have hd := (freeHomNonAssocDerAlgebra L).deriv_homAssociator u v w
  simp only [freeHomNonAssocDerAlgebra_deriv, freeHomNonAssocDerAlgebra_toHomAlgebra] at hd
  simp only [homAssocRelElem_eq_neg_homAssociator, map_neg, hd]
  abel

/-- Action of $\alpha_{\mathrm{m}}$ on Hom-associativity generators:
$\alpha_{\mathrm{m}}(\mathrm{As}(u, v, w)) = \mathrm{As}(\alpha_{\mathrm{m}}(u),
\alpha_{\mathrm{m}}(v), \alpha_{\mathrm{m}}(w))$. -/
@[simp, grind =]
theorem twist_homAssocRelElem (L : HomLieDerAlgebra R g)
    (u v w : FreeHomNonAssocAlgebra L.toHomModule) :
    (freeHomAlgebra L.toHomModule).twist (homAssocRelElem L u v w) =
      homAssocRelElem L ((freeHomAlgebra L.toHomModule).twist u)
        ((freeHomAlgebra L.toHomModule).twist v) ((freeHomAlgebra L.toHomModule).twist w) := by
  simp only [homAssocRelElem_eq_neg_homAssociator, map_neg, HomAlgebra.map_twist_homAssociator]

/-- Action of $\widehat{d}$ on bracket-commutator generators:
$\widehat{d}(R(x, y)) = R(d(x), \alpha(y)) + R(\alpha(x), d(y))$. -/
theorem freeDerivExt_bracketRelElem (L : HomLieDerAlgebra R g) (x y : g) :
    freeDerivExt L (bracketRelElem L x y) =
      bracketRelElem L (L.deriv x) (L.twist y) + bracketRelElem L (L.twist x) (L.deriv y) := by
  have htx : (freeHomAlgebra L.toHomModule).twist (ιFreeHom L.toHomModule x) =
      ιFreeHom L.toHomModule (L.twist x) := ((ιFreeHom L.toHomModule).map_twist x).symm
  have hty : (freeHomAlgebra L.toHomModule).twist (ιFreeHom L.toHomModule y) =
      ιFreeHom L.toHomModule (L.twist y) := ((ιFreeHom L.toHomModule).map_twist y).symm
  simp only [bracketRelElem_def, map_sub, freeDerivExt_ι, L.deriv_bracket,
    HomModuleHom.map_add, freeDerivExt_mul, htx, hty]
  abel

/-- Action of $\alpha_{\mathrm{m}}$ on bracket-commutator generators:
$\alpha_{\mathrm{m}}(R(x, y)) = R(\alpha(x), \alpha(y))$. -/
@[simp, grind =]
theorem twist_bracketRelElem (L : HomLieDerAlgebra R g) (x y : g) :
    (freeHomAlgebra L.toHomModule).twist (bracketRelElem L x y) =
      bracketRelElem L (L.twist x) (L.twist y) := by
  have htx : (freeHomAlgebra L.toHomModule).twist (ιFreeHom L.toHomModule x) =
      ιFreeHom L.toHomModule (L.twist x) := ((ιFreeHom L.toHomModule).map_twist x).symm
  have hty : (freeHomAlgebra L.toHomModule).twist (ιFreeHom L.toHomModule y) =
      ιFreeHom L.toHomModule (L.twist y) := ((ιFreeHom L.toHomModule).map_twist y).symm
  have htb : (freeHomAlgebra L.toHomModule).twist (ιFreeHom L.toHomModule (L.bracket x y)) =
      ιFreeHom L.toHomModule (L.twist (L.bracket x y)) :=
    ((ιFreeHom L.toHomModule).map_twist (L.bracket x y)).symm
  simp only [bracketRelElem_def, map_sub, (freeHomAlgebra L.toHomModule).map_mul,
    htb, L.map_bracket, htx, hty]

private theorem deriv_mem_envelopingIdeal_of_gen (L : HomLieDerAlgebra R g)
    {z : FreeHomNonAssocAlgebra L.toHomModule}
    (hz : z ∈ homAssocRelSet L ∪ bracketRelSet L) :
    freeDerivExt L z ∈ envelopingIdeal L := by
  rcases hz with ⟨u, v, w, rfl⟩ | ⟨x, y, rfl⟩
  · rw [freeDerivExt_homAssocRelElem]
    exact (envelopingIdeal L).add_mem
      ((envelopingIdeal L).add_mem (homAssocRelElem_mem_envelopingIdeal L _ _ _)
        (homAssocRelElem_mem_envelopingIdeal L _ _ _))
      (homAssocRelElem_mem_envelopingIdeal L _ _ _)
  · rw [freeDerivExt_bracketRelElem]
    exact (envelopingIdeal L).add_mem (bracketRelElem_mem_envelopingIdeal L _ _)
      (bracketRelElem_mem_envelopingIdeal L _ _)

private theorem twist_mem_envelopingIdeal_of_gen (L : HomLieDerAlgebra R g)
    {z : FreeHomNonAssocAlgebra L.toHomModule}
    (hz : z ∈ homAssocRelSet L ∪ bracketRelSet L) :
    (freeHomAlgebra L.toHomModule).twist z ∈ envelopingIdeal L := by
  rcases hz with ⟨u, v, w, rfl⟩ | ⟨x, y, rfl⟩
  · rw [twist_homAssocRelElem]
    exact homAssocRelElem_mem_envelopingIdeal L _ _ _
  · rw [twist_bracketRelElem]
    exact bracketRelElem_mem_envelopingIdeal L _ _

/-- Stability of `envelopingIdeal L` under $\widehat{d}$: if $x \in I$, then
$\widehat{d}(x) \in I$. -/
theorem deriv_mem_envelopingIdeal (L : HomLieDerAlgebra R g)
    {x : FreeHomNonAssocAlgebra L.toHomModule} (hx : x ∈ envelopingIdeal L) :
    freeDerivExt L x ∈ envelopingIdeal L :=
  (mem_twoSidedIdealSpan_deriv_and_twist L (isTwoSidedMulIdeal_envelopingIdeal L)
    (fun _ hy ↦ deriv_mem_envelopingIdeal_of_gen L hy)
    (fun _ hy ↦ twist_mem_envelopingIdeal_of_gen L hy) hx).1

/-- Stability of `envelopingIdeal L` under $\alpha_{\mathrm{m}}$: if $x \in I$, then
$\alpha_{\mathrm{m}}(x) \in I$. -/
theorem twist_mem_envelopingIdeal (L : HomLieDerAlgebra R g)
    {x : FreeHomNonAssocAlgebra L.toHomModule} (hx : x ∈ envelopingIdeal L) :
    (freeHomAlgebra L.toHomModule).twist x ∈ envelopingIdeal L :=
  (mem_twoSidedIdealSpan_deriv_and_twist L (isTwoSidedMulIdeal_envelopingIdeal L)
    (fun _ hy ↦ deriv_mem_envelopingIdeal_of_gen L hy)
    (fun _ hy ↦ twist_mem_envelopingIdeal_of_gen L hy) hx).2

/-- `envelopingIdeal L` is a Hom-ideal of $\mathcal{F}_{\mathrm{m}}(\mathfrak{g})$. -/
theorem isHomIdeal_envelopingIdeal (L : HomLieDerAlgebra R g) :
    IsHomIdeal (freeHomAlgebra L.toHomModule) (envelopingIdeal L) :=
  ⟨isTwoSidedMulIdeal_envelopingIdeal L, fun _ hx ↦ twist_mem_envelopingIdeal L hx⟩

/-- Set-inclusion form of defining-ideal stability: $\alpha_{\mathrm{m}}(I) \subseteq I$ and
$\widehat{d}(I) \subseteq I$. -/
theorem envelopingIdeal_stable (L : HomLieDerAlgebra R g) :
    (freeHomAlgebra L.toHomModule).twist ''
        (envelopingIdeal L : Set (FreeHomNonAssocAlgebra L.toHomModule)) ⊆
      (envelopingIdeal L : Set (FreeHomNonAssocAlgebra L.toHomModule)) ∧
    freeDerivExt L ''
        (envelopingIdeal L : Set (FreeHomNonAssocAlgebra L.toHomModule)) ⊆
      (envelopingIdeal L : Set (FreeHomNonAssocAlgebra L.toHomModule)) := by
  have hcl := ideal_closure_deriv_and_twist L (homAssocRelSet L ∪ bracketRelSet L)
    (envelopingIdeal L) (isTwoSidedMulIdeal_envelopingIdeal L)
    (fun _ ⟨z, hz, h⟩ ↦ h ▸ deriv_mem_envelopingIdeal_of_gen L hz)
    (fun _ ⟨z, hz, h⟩ ↦ h ▸ twist_mem_envelopingIdeal_of_gen L hz)
  exact ⟨hcl.2, hcl.1⟩

/-- Carrier $\mathcal{U}_{\mathrm{m}}(\mathfrak{g}) := \mathcal{F}_{\mathrm{m}}(\mathfrak{g}) / I$
of the universal enveloping Hom-associative algebra of `L`. -/
abbrev UniversalEnvelopingHomCarrier (L : HomLieDerAlgebra R g) : Type (max u v) :=
  FreeHomNonAssocAlgebra L.toHomModule ⧸ envelopingIdeal L

/-- Canonical `R`-linear quotient projection
$\pi_I : \mathcal{F}_{\mathrm{m}}(\mathfrak{g}) \to_R \mathcal{U}_{\mathrm{m}}(\mathfrak{g})$. -/
def mkEnveloping (L : HomLieDerAlgebra R g) :
    FreeHomNonAssocAlgebra L.toHomModule →ₗ[R] UniversalEnvelopingHomCarrier L :=
  (envelopingIdeal L).mkQ

theorem mkEnveloping_def (L : HomLieDerAlgebra R g) :
    mkEnveloping L = (envelopingIdeal L).mkQ := rfl

theorem mkEnveloping_eq_quotientMk (L : HomLieDerAlgebra R g)
    (u : FreeHomNonAssocAlgebra L.toHomModule) :
    mkEnveloping L u = Submodule.Quotient.mk u := rfl

/-- The quotient projection $\pi_I : \mathcal{F}_{\mathrm{m}}(\mathfrak{g}) \to
\mathcal{U}_{\mathrm{m}}(\mathfrak{g})$ is surjective. -/
theorem mkEnveloping_surjective (L : HomLieDerAlgebra R g) :
    Function.Surjective (mkEnveloping L) :=
  Submodule.Quotient.mk_surjective (envelopingIdeal L)

/-- Kernel characterization $\pi_I(u) = 0 \leftrightarrow u \in I$. -/
@[simp, grind =] theorem mkEnveloping_eq_zero_iff (L : HomLieDerAlgebra R g)
    (u : FreeHomNonAssocAlgebra L.toHomModule) :
    mkEnveloping L u = 0 ↔ u ∈ envelopingIdeal L :=
  Submodule.Quotient.mk_eq_zero (envelopingIdeal L)

/-- Universal enveloping Hom-associative algebra $(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U,
\alpha_U, D_U)$ equipped with its induced product, twisting map, and $\alpha_U$-derivation. -/
def universalEnvelopingHomAlg (L : HomLieDerAlgebra R g) :
    HomAssocDerAlgebra R (UniversalEnvelopingHomCarrier L) :=
  quotientHomAssocDerAlgebra (freeHomNonAssocDerAlgebra L) (envelopingIdeal L)
    (isHomIdeal_envelopingIdeal L) (fun _ hx ↦ deriv_mem_envelopingIdeal L hx)
    (homAssociator_mem_envelopingIdeal L)

theorem universalEnvelopingHomAlg_def (L : HomLieDerAlgebra R g) :
    universalEnvelopingHomAlg L =
      quotientHomAssocDerAlgebra (freeHomNonAssocDerAlgebra L) (envelopingIdeal L)
        (isHomIdeal_envelopingIdeal L) (fun _ hx ↦ deriv_mem_envelopingIdeal L hx)
        (homAssociator_mem_envelopingIdeal L) := rfl

@[simp, grind =] theorem universalEnvelopingHomAlg_mul_mk (L : HomLieDerAlgebra R g)
    (u v : FreeHomNonAssocAlgebra L.toHomModule) :
    (universalEnvelopingHomAlg L).mul (mkEnveloping L u) (mkEnveloping L v) =
      mkEnveloping L ((freeHomAlgebra L.toHomModule).mul u v) := rfl

@[simp, grind =] theorem universalEnvelopingHomAlg_twist_mk (L : HomLieDerAlgebra R g)
    (u : FreeHomNonAssocAlgebra L.toHomModule) :
    (universalEnvelopingHomAlg L).twist (mkEnveloping L u) =
      mkEnveloping L ((freeHomAlgebra L.toHomModule).twist u) := rfl

@[simp, grind =] theorem universalEnvelopingHomAlg_deriv_mk (L : HomLieDerAlgebra R g)
    (u : FreeHomNonAssocAlgebra L.toHomModule) :
    (universalEnvelopingHomAlg L).deriv (mkEnveloping L u) =
      mkEnveloping L (freeDerivExt L u) := rfl

/-- Bundled Hom-nonassociative algebra morphism
$\pi_I : \mathcal{F}_{\mathrm{m}}(\mathfrak{g}) \to \mathcal{U}_{\mathrm{m}}(\mathfrak{g})$. -/
def mkEnvelopingHomAlgebraHom (L : HomLieDerAlgebra R g) :
    HomAlgebraHom (freeHomAlgebra L.toHomModule) (universalEnvelopingHomAlg L).toHomAlgebra where
  toLinearMap := mkEnveloping L
  map_twist' _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem mkEnvelopingHomAlgebraHom_apply (L : HomLieDerAlgebra R g)
    (u : FreeHomNonAssocAlgebra L.toHomModule) :
    mkEnvelopingHomAlgebraHom L u = mkEnveloping L u := rfl

/-- Canonical morphism $\iota_U := \pi_I \circ j : (\mathfrak{g}, [\cdot, \cdot], \alpha, d) \to
HLie_{\mathrm{Der}_\alpha}(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U)$ in
$\mathbf{HomLieDer}_\alpha$. -/
def ιEnveloping (L : HomLieDerAlgebra R g) :
    HomLieDerHom L (commutatorHomLieDer (universalEnvelopingHomAlg L)) where
  toLinearMap := (mkEnveloping L).comp (ιFreeHom L.toHomModule).toLinearMap
  map_twist' x := by
    change mkEnveloping L (ιFreeHom L.toHomModule (L.twist x)) =
      (universalEnvelopingHomAlg L).twist (mkEnveloping L (ιFreeHom L.toHomModule x))
    rw [(ιFreeHom L.toHomModule).map_twist, universalEnvelopingHomAlg_twist_mk]
  map_bracket' x y := by
    change mkEnveloping L (ιFreeHom L.toHomModule (L.bracket x y)) =
      mkEnveloping L ((freeHomAlgebra L.toHomModule).mul
          (ιFreeHom L.toHomModule x) (ιFreeHom L.toHomModule y)) -
        mkEnveloping L ((freeHomAlgebra L.toHomModule).mul
          (ιFreeHom L.toHomModule y) (ιFreeHom L.toHomModule x))
    rw [← map_sub, ← sub_eq_zero, ← map_sub, mkEnveloping_eq_zero_iff]
    exact bracketRelElem_mem_envelopingIdeal L x y
  map_deriv' x := by
    change mkEnveloping L (ιFreeHom L.toHomModule (L.deriv x)) =
      mkEnveloping L (freeDerivExt L (ιFreeHom L.toHomModule x))
    rw [freeDerivExt_ι]

/-- Explicit unfolding $\iota_U(x) = \pi_I(j(x))$ for $x \in \mathfrak{g}$. -/
theorem ιEnveloping_apply (L : HomLieDerAlgebra R g) (x : g) :
    ιEnveloping L x = mkEnveloping L (ιFreeHom L.toHomModule x) := rfl

/-- Bracket compatibility $\iota_U([x, y]) = \iota_U(x)\iota_U(y) - \iota_U(y)\iota_U(x)$. -/
theorem ιEnveloping_map_bracket (L : HomLieDerAlgebra R g) (x y : g) :
    ιEnveloping L (L.bracket x y) =
      (universalEnvelopingHomAlg L).mul (ιEnveloping L x) (ιEnveloping L y) -
        (universalEnvelopingHomAlg L).mul (ιEnveloping L y) (ιEnveloping L x) :=
  (ιEnveloping L).map_bracket x y

/-- Twisting compatibility $\iota_U(\alpha(x)) = \alpha_U(\iota_U(x))$. -/
theorem ιEnveloping_map_twist (L : HomLieDerAlgebra R g) (x : g) :
    ιEnveloping L (L.twist x) = (universalEnvelopingHomAlg L).twist (ιEnveloping L x) :=
  (ιEnveloping L).map_twist x

/-- Derivation compatibility $\iota_U(d(x)) = D_U(\iota_U(x))$. -/
theorem ιEnveloping_map_deriv (L : HomLieDerAlgebra R g) (x : g) :
    ιEnveloping L (L.deriv x) = (universalEnvelopingHomAlg L).deriv (ιEnveloping L x) :=
  (ιEnveloping L).map_deriv x

end DefiningIdealAndQuotient

/-! ### 2. Universal Property and Uniqueness up to Unique Isomorphism -/

section UniversalPropertyDef

variable {R : Type u} [CommRing R] {g : Type v} [AddCommGroup g] [Module R g]
variable {U : Type w} [AddCommGroup U] [Module R U]

/-- Universal property characterizing a universal enveloping algebra `(E, ι)` of a Hom-Lie algebra
with $\alpha$-derivation `L` with respect to target algebras in `Type z`: every morphism
`f : L → commutatorHomLieDer A` in $\mathbf{HomLieDer}_\alpha$ factors through `ι` via a unique
morphism `h : E → A` in $\mathbf{HomAsDer}_\alpha$. -/
def IsUniversalEnveloping (L : HomLieDerAlgebra R g) (E : HomAssocDerAlgebra R U)
    (ι : HomLieDerHom L (commutatorHomLieDer E)) : Prop :=
  ∀ ⦃B : Type z⦄ [AddCommGroup B] [Module R B] (A : HomAssocDerAlgebra R B)
    (f : HomLieDerHom L (commutatorHomLieDer A)),
    ∃! h : HomAssocDerHom E A, h.toCommutatorHomLieDerHom.comp ι = f

theorem isUniversalEnveloping_def (L : HomLieDerAlgebra R g) (E : HomAssocDerAlgebra R U)
    (ι : HomLieDerHom L (commutatorHomLieDer E)) :
    IsUniversalEnveloping.{u, v, w, z} L E ι =
      ∀ ⦃B : Type z⦄ [AddCommGroup B] [Module R B] (A : HomAssocDerAlgebra R B)
        (f : HomLieDerHom L (commutatorHomLieDer A)),
        ∃! h : HomAssocDerHom E A, h.toCommutatorHomLieDerHom.comp ι = f := rfl

@[simp, grind =] theorem isUniversalEnveloping_iff (L : HomLieDerAlgebra R g)
    (E : HomAssocDerAlgebra R U) (ι : HomLieDerHom L (commutatorHomLieDer E)) :
    IsUniversalEnveloping.{u, v, w, z} L E ι ↔
      ∀ ⦃B : Type z⦄ [AddCommGroup B] [Module R B] (A : HomAssocDerAlgebra R B)
        (f : HomLieDerHom L (commutatorHomLieDer A)),
        ∃! h : HomAssocDerHom E A, h.toCommutatorHomLieDerHom.comp ι = f := Iff.rfl

end UniversalPropertyDef

noncomputable section MainTheoremAndUniqueness

variable {R : Type u} [CommRing R]
variable {g : Type v} [AddCommGroup g] [Module R g]
variable {B : Type w} [AddCommGroup B] [Module R B]

private theorem liftFreeHom_vanishes_envelopingIdeal {L : HomLieDerAlgebra R g}
    {A : HomAssocDerAlgebra R B} (f : HomLieDerHom L (commutatorHomLieDer A))
    {u : FreeHomNonAssocAlgebra L.toHomModule} (hu : u ∈ envelopingIdeal L) :
    liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom u = 0 := by
  let G := liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom
  refine twoSidedIdealSpan_induction hu ?_ G.map_zero
    (fun y z hy hz ↦ by rw [G.map_add, hy, hz, add_zero])
    (fun r y hy ↦ by rw [G.map_smul, hy, smul_zero])
    (fun a y hy ↦ by rw [G.map_mul, hy, map_zero])
    (fun y a hy ↦ by rw [G.map_mul, hy, map_zero, LinearMap.zero_apply])
  rintro z (⟨u₁, u₂, u₃, rfl⟩ | ⟨x, y, rfl⟩)
  · change G (homAssocRelElem L u₁ u₂ u₃) = 0
    rw [homAssocRelElem_def, G.map_sub, G.map_mul, G.map_twist, G.map_mul, G.map_mul, G.map_mul,
      G.map_twist, A.mul_twist_assoc, sub_self]
  · change G (bracketRelElem L x y) = 0
    have hxy : G (ιFreeHom L.toHomModule (L.bracket x y)) = f (L.bracket x y) :=
      liftFreeHom_ι (H := A.toHomAlgebra) f.toHomModuleHom (L.bracket x y)
    have hx : G (ιFreeHom L.toHomModule x) = f x :=
      liftFreeHom_ι (H := A.toHomAlgebra) f.toHomModuleHom x
    have hy : G (ιFreeHom L.toHomModule y) = f y :=
      liftFreeHom_ι (H := A.toHomAlgebra) f.toHomModuleHom y
    rw [bracketRelElem_def, G.map_sub, G.map_sub, G.map_mul, G.map_mul, hxy, hx, hy,
      f.map_bracket, commutatorHomLieDer_bracket_apply, sub_self]

/-- First graph morphism $\Theta_1 : \mathcal{F}_{\mathrm{m}}(\mathfrak{g}) \to A \oplus A$,
$u \mapsto (G(u), G(\widehat{d}(u)))$. -/
private def thetaOneHom {L : HomLieDerAlgebra R g} {A : HomAssocDerAlgebra R B}
    (f : HomLieDerHom L (commutatorHomLieDer A)) :
    HomAlgebraHom (freeHomAlgebra L.toHomModule) (semidirectHomAlgebra A.toHomAlgebra) where
  toLinearMap :=
    LinearMap.prod (liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom).toLinearMap
      ((liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom).toLinearMap.comp (freeDerivExt L))
  map_twist' u := by
    let G := liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom
    refine Prod.ext (G.map_twist u) ?_
    change G (freeDerivExt L ((freeHomAlgebra L.toHomModule).twist u)) =
      A.twist (G (freeDerivExt L u))
    rw [freeDerivExt_twist, G.map_twist]
  map_mul' u v := by
    let G := liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom
    refine Prod.ext (G.map_mul u v) ?_
    change G (freeDerivExt L ((freeHomAlgebra L.toHomModule).mul u v)) =
      A.mul (G (freeDerivExt L u)) (A.twist (G v)) + A.mul (A.twist (G u)) (G (freeDerivExt L v))
    rw [freeDerivExt_mul, G.map_add, G.map_mul, G.map_mul, G.map_twist, G.map_twist]

/-- Second graph morphism $\Theta_2 : \mathcal{F}_{\mathrm{m}}(\mathfrak{g}) \to A \oplus A$,
$u \mapsto (G(u), D_A(G(u)))$. -/
private def thetaTwoHom {L : HomLieDerAlgebra R g} {A : HomAssocDerAlgebra R B}
    (f : HomLieDerHom L (commutatorHomLieDer A)) :
    HomAlgebraHom (freeHomAlgebra L.toHomModule) (semidirectHomAlgebra A.toHomAlgebra) where
  toLinearMap :=
    LinearMap.prod (liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom).toLinearMap
      (A.deriv.comp (liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom).toLinearMap)
  map_twist' u := by
    let G := liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom
    refine Prod.ext (G.map_twist u) ?_
    change A.deriv (G ((freeHomAlgebra L.toHomModule).twist u)) = A.twist (A.deriv (G u))
    rw [G.map_twist, A.deriv_twist]
  map_mul' u v := by
    let G := liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom
    refine Prod.ext (G.map_mul u v) ?_
    change A.deriv (G ((freeHomAlgebra L.toHomModule).mul u v)) =
      A.mul (A.deriv (G u)) (A.twist (G v)) + A.mul (A.twist (G u)) (A.deriv (G v))
    rw [G.map_mul, A.deriv_mul]

private theorem liftFreeHom_map_deriv {L : HomLieDerAlgebra R g}
    {A : HomAssocDerAlgebra R B} (f : HomLieDerHom L (commutatorHomLieDer A))
    (u : FreeHomNonAssocAlgebra L.toHomModule) :
    liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom (freeDerivExt L u) =
      A.deriv (liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom u) := by
  have hθ : thetaOneHom f = thetaTwoHom f := by
    refine freeHomAlgebra_hom_ext fun x ↦ Prod.ext rfl ?_
    change liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom
        (freeDerivExt L (ιFreeHom L.toHomModule x)) =
      A.deriv (liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom (ιFreeHom L.toHomModule x))
    rw [freeDerivExt_ι]
    have hdx : liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom
        (ιFreeHom L.toHomModule (L.deriv x)) = f (L.deriv x) :=
      liftFreeHom_ι (H := A.toHomAlgebra) f.toHomModuleHom (L.deriv x)
    have hx : liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom
        (ιFreeHom L.toHomModule x) = f x :=
      liftFreeHom_ι (H := A.toHomAlgebra) f.toHomModuleHom x
    rw [hdx, hx]
    exact f.map_deriv x
  exact congrArg Prod.snd (DFunLike.congr_fun hθ u)

/-- Unique morphism $h : (\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U) \to
(A, \mu_A, \alpha_A, D_A)$ in $\mathbf{HomAsDer}_\alpha$ extending $f : \mathfrak{g} \to
HLie_{\mathrm{Der}_\alpha}(A)$ along $\iota_U$. -/
def liftEnveloping {L : HomLieDerAlgebra R g} {A : HomAssocDerAlgebra R B}
    (f : HomLieDerHom L (commutatorHomLieDer A)) :
    HomAssocDerHom (universalEnvelopingHomAlg L) A where
  toHomAlgebraHom :=
    quotientLiftHomAlgebraHom (envelopingIdeal L) (isHomIdeal_envelopingIdeal L)
      (liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom)
      (by intro _ hu; exact liftFreeHom_vanishes_envelopingIdeal f hu)
  map_deriv' := by rintro ⟨u⟩; exact liftFreeHom_map_deriv f u

@[simp, grind =] theorem liftEnveloping_mk {L : HomLieDerAlgebra R g} {A : HomAssocDerAlgebra R B}
    (f : HomLieDerHom L (commutatorHomLieDer A)) (u : FreeHomNonAssocAlgebra L.toHomModule) :
    liftEnveloping f (mkEnveloping L u) =
      liftFreeHom (H := A.toHomAlgebra) f.toHomModuleHom u := rfl

@[simp, grind =] theorem liftEnveloping_ι {L : HomLieDerAlgebra R g} {A : HomAssocDerAlgebra R B}
    (f : HomLieDerHom L (commutatorHomLieDer A)) (x : g) :
    liftEnveloping f (ιEnveloping L x) = f x :=
  liftFreeHom_ι (H := A.toHomAlgebra) f.toHomModuleHom x

@[simp, grind =]
theorem liftEnveloping_comp_ι {L : HomLieDerAlgebra R g} {A : HomAssocDerAlgebra R B}
    (f : HomLieDerHom L (commutatorHomLieDer A)) :
    (liftEnveloping f).toCommutatorHomLieDerHom.comp (ιEnveloping L) = f :=
  HomLieDerHom.ext (LinearMap.ext fun x ↦ liftEnveloping_ι f x)

/-- Morphisms in $\mathbf{HomAsDer}_\alpha$ out of $\mathcal{U}_{\mathrm{m}}(\mathfrak{g})$ are
uniquely determined by their values on the canonical image $\iota_U(\mathfrak{g})$. -/
theorem enveloping_hom_ext {L : HomLieDerAlgebra R g} {A : HomAssocDerAlgebra R B}
    {h₁ h₂ : HomAssocDerHom (universalEnvelopingHomAlg L) A}
    (h : ∀ x : g, h₁ (ιEnveloping L x) = h₂ (ιEnveloping L x)) : h₁ = h₂ := by
  have hfree :
      h₁.toHomAlgebraHom.comp (mkEnvelopingHomAlgebraHom L) =
        h₂.toHomAlgebraHom.comp (mkEnvelopingHomAlgebraHom L) :=
    freeHomAlgebra_hom_ext h
  refine DFunLike.coe_injective (funext ?_)
  rintro ⟨u⟩; exact DFunLike.congr_fun hfree u

/-- Uniqueness characterization of `liftEnveloping f` in terms of composition with $\iota_U$. -/
theorem liftEnveloping_unique {L : HomLieDerAlgebra R g} {A : HomAssocDerAlgebra R B}
    (f : HomLieDerHom L (commutatorHomLieDer A))
    (h : HomAssocDerHom (universalEnvelopingHomAlg L) A) :
    h.toCommutatorHomLieDerHom.comp (ιEnveloping L) = f ↔ h = liftEnveloping f :=
  ⟨fun hh ↦ enveloping_hom_ext fun x ↦ by
      have hx := DFunLike.congr_fun hh x
      change h (ιEnveloping L x) = f x at hx
      rw [hx, liftEnveloping_ι],
    fun hh ↦ hh ▸ liftEnveloping_comp_ι f⟩

/-- Elementwise uniqueness characterization of `liftEnveloping f`. -/
theorem liftEnveloping_unique_apply {L : HomLieDerAlgebra R g} {A : HomAssocDerAlgebra R B}
    (f : HomLieDerHom L (commutatorHomLieDer A))
    (h : HomAssocDerHom (universalEnvelopingHomAlg L) A) :
    (∀ x : g, h (ιEnveloping L x) = f x) ↔ h = liftEnveloping f :=
  ⟨fun hh ↦ enveloping_hom_ext fun x ↦ by rw [hh x, liftEnveloping_ι],
    fun hh x ↦ by rw [hh, liftEnveloping_ι]⟩

@[simp, grind =] theorem liftEnveloping_ιEnveloping (L : HomLieDerAlgebra R g) :
    liftEnveloping (ιEnveloping L) = HomAssocDerHom.id (universalEnvelopingHomAlg L) :=
  ((liftEnveloping_unique (ιEnveloping L)
    (HomAssocDerHom.id (universalEnvelopingHomAlg L))).mp
      (HomLieDerHom.ext (LinearMap.ext fun _ ↦ rfl))).symm

/-- $(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U)$ together with $\iota_U$ is a
universal enveloping algebra of $(\mathfrak{g}, [\cdot, \cdot], \alpha, d)$ with respect to target
algebras in any universe `z`. -/
theorem isUniversalEnveloping_universalEnvelopingHomAlg (L : HomLieDerAlgebra R g) :
    IsUniversalEnveloping.{u, v, max u v, z} L (universalEnvelopingHomAlg L) (ιEnveloping L) :=
  fun _ _ _ _ f ↦ ⟨liftEnveloping f, liftEnveloping_comp_ι f,
    fun h hh ↦ (liftEnveloping_unique f h).mp hh⟩

private def uliftHomAssocDerAlgebra (A : HomAssocDerAlgebra R B) :
    HomAssocDerAlgebra R (ULift.{z} B) where
  twist := (ULift.moduleEquiv : ULift.{z} B ≃ₗ[R] B).symm.toLinearMap.comp
    (A.twist.comp (ULift.moduleEquiv : ULift.{z} B ≃ₗ[R] B).toLinearMap)
  mul := LinearMap.compr₂
    (A.mul.compl₁₂ (ULift.moduleEquiv : ULift.{z} B ≃ₗ[R] B).toLinearMap
      (ULift.moduleEquiv : ULift.{z} B ≃ₗ[R] B).toLinearMap)
    (ULift.moduleEquiv : ULift.{z} B ≃ₗ[R] B).symm.toLinearMap
  map_mul' _ _ := ULift.ext (A.map_mul _ _)
  deriv := (ULift.moduleEquiv : ULift.{z} B ≃ₗ[R] B).symm.toLinearMap.comp
    (A.deriv.comp (ULift.moduleEquiv : ULift.{z} B ≃ₗ[R] B).toLinearMap)
  deriv_twist' _ := ULift.ext (A.deriv_twist _)
  deriv_mul' _ _ := ULift.ext (A.deriv_mul _ _)
  homAssociator_eq_zero' _ _ _ := ULift.ext (A.homAssociator_eq_zero _ _ _)

private def uliftHomAssocDerEquiv (A : HomAssocDerAlgebra R B) :
    HomAssocDerEquiv (uliftHomAssocDerAlgebra.{u, w, z} A) A where
  toLinearEquiv := ULift.moduleEquiv
  map_twist' _ := rfl
  map_mul' _ _ := rfl
  map_deriv' _ := rfl

/-- Universe-lowering transfer for `IsUniversalEnveloping`: universality against `Type (max z₁ z₂)`
implies universality against `Type z₁`. -/
theorem isUniversalEnveloping_of_max.{z₁, z₂} {U : Type w} [AddCommGroup U] [Module R U]
    {L : HomLieDerAlgebra R g} {E : HomAssocDerAlgebra R U}
    {ι : HomLieDerHom L (commutatorHomLieDer E)}
    (hE : IsUniversalEnveloping.{u, v, w, max z₁ z₂} L E ι) :
    IsUniversalEnveloping.{u, v, w, z₁} L E ι := by
  intro C _ _ A f
  let A' := uliftHomAssocDerAlgebra.{u, z₁, z₂} A
  let e := uliftHomAssocDerEquiv.{u, z₁, z₂} A
  let f' : HomLieDerHom L (commutatorHomLieDer A') :=
    e.symm.toHomAssocDerHom.toCommutatorHomLieDerHom.comp f
  obtain ⟨h', hh', huniq'⟩ := hE A' f'
  refine ⟨e.toHomAssocDerHom.comp h', ?_, fun h hh ↦ ?_⟩
  · exact HomLieDerHom.ext (LinearMap.ext fun x ↦ congrArg e (DFunLike.congr_fun hh' x))
  · have hhLift : (e.symm.toHomAssocDerHom.comp h).toCommutatorHomLieDerHom.comp ι = f' :=
      HomLieDerHom.ext (LinearMap.ext fun x ↦ congrArg e.symm (DFunLike.congr_fun hh x))
    have heq := huniq' (e.symm.toHomAssocDerHom.comp h) hhLift
    refine HomAssocDerHom.ext (LinearMap.ext fun u ↦ ?_)
    simpa using congrArg e (DFunLike.congr_fun heq u)

/-- Any universal enveloping algebra `(E', ι')` of `L` is canonically isomorphic in
$\mathbf{HomAsDer}_\alpha$ to `universalEnvelopingHomAlg L`. -/
def universalEnvelopingEquiv {U' : Type w} [AddCommGroup U'] [Module R U']
    {L : HomLieDerAlgebra R g} {E' : HomAssocDerAlgebra R U'}
    {ι' : HomLieDerHom L (commutatorHomLieDer E')}
    (hE' : IsUniversalEnveloping.{u, v, w, max (max u v) w} L E' ι') :
    HomAssocDerEquiv E' (universalEnvelopingHomAlg L) :=
  HomAssocDerEquiv.ofHomInv
    ((isUniversalEnveloping_of_max.{u, v, w, max u v, w} hE')
      (universalEnvelopingHomAlg L) (ιEnveloping L)).choose
    (liftEnveloping ι')
    (by
      let hE_to_U := isUniversalEnveloping_of_max.{u, v, w, max u v, w} hE'
      have hswap : IsUniversalEnveloping.{u, v, w, max w (max u v)} L E' ι' := hE'
      have hE_self := isUniversalEnveloping_of_max.{u, v, w, w, max u v} hswap
      let Ψ := (hE_to_U (universalEnvelopingHomAlg L) (ιEnveloping L)).choose
      have hΨ := (hE_to_U (universalEnvelopingHomAlg L) (ιEnveloping L)).choose_spec.1
      have huniq := (hE_self E' ι').choose_spec.2
      have hcomp : ((liftEnveloping ι').comp Ψ).toCommutatorHomLieDerHom.comp ι' = ι' := by
        refine HomLieDerHom.ext (LinearMap.ext fun x ↦ ?_)
        change liftEnveloping ι' (Ψ (ι' x)) = ι' x
        have hx : Ψ (ι' x) = ιEnveloping L x := DFunLike.congr_fun hΨ x
        rw [hx, liftEnveloping_ι]
      have hid : (HomAssocDerHom.id E').toCommutatorHomLieDerHom.comp ι' = ι' :=
        HomLieDerHom.ext (LinearMap.ext fun _ ↦ rfl)
      exact (huniq ((liftEnveloping ι').comp Ψ) hcomp).trans
        (huniq (HomAssocDerHom.id E') hid).symm)
    (by
      let hE_to_U := isUniversalEnveloping_of_max.{u, v, w, max u v, w} hE'
      have hΨ := (hE_to_U (universalEnvelopingHomAlg L) (ιEnveloping L)).choose_spec.1
      refine enveloping_hom_ext fun x ↦ ?_
      change (hE_to_U (universalEnvelopingHomAlg L) (ιEnveloping L)).choose
          (liftEnveloping ι' (ιEnveloping L x)) = ιEnveloping L x
      rw [liftEnveloping_ι]
      exact DFunLike.congr_fun hΨ x)

/-- `universalEnvelopingEquiv hE'` maps `ι' x` to `ιEnveloping L x`. -/
@[simp, grind =]
theorem universalEnvelopingEquiv_ι {U' : Type w} [AddCommGroup U'] [Module R U']
    {L : HomLieDerAlgebra R g} {E' : HomAssocDerAlgebra R U'}
    {ι' : HomLieDerHom L (commutatorHomLieDer E')}
    (hE' : IsUniversalEnveloping.{u, v, w, max (max u v) w} L E' ι') (x : g) :
    universalEnvelopingEquiv hE' (ι' x) = ιEnveloping L x :=
  DFunLike.congr_fun
    ((isUniversalEnveloping_of_max.{u, v, w, max u v, w} hE')
      (universalEnvelopingHomAlg L) (ιEnveloping L)).choose_spec.1 x

/-- The inverse of `universalEnvelopingEquiv hE'` agrees with `liftEnveloping ι'`. -/
@[simp, grind =]
theorem universalEnvelopingEquiv_symm_apply {U' : Type w} [AddCommGroup U'] [Module R U']
    {L : HomLieDerAlgebra R g} {E' : HomAssocDerAlgebra R U'}
    {ι' : HomLieDerHom L (commutatorHomLieDer E')}
    (hE' : IsUniversalEnveloping.{u, v, w, max (max u v) w} L E' ι')
    (u : UniversalEnvelopingHomCarrier L) :
    (universalEnvelopingEquiv hE').symm u = liftEnveloping ι' u := rfl

/-- Uniqueness of the canonical isomorphism from any universal enveloping algebra `(E', ι')` to
`universalEnvelopingHomAlg L`. -/
theorem universalEnvelopingEquiv_unique {U' : Type w} [AddCommGroup U'] [Module R U']
    {L : HomLieDerAlgebra R g} {E' : HomAssocDerAlgebra R U'}
    {ι' : HomLieDerHom L (commutatorHomLieDer E')}
    (hE' : IsUniversalEnveloping.{u, v, w, max (max u v) w} L E' ι')
    (e : HomAssocDerEquiv E' (universalEnvelopingHomAlg L))
    (he : ∀ x : g, e (ι' x) = ιEnveloping L x) :
    e = universalEnvelopingEquiv hE' := by
  have huniq := ((isUniversalEnveloping_of_max.{u, v, w, max u v, w} hE')
    (universalEnvelopingHomAlg L) (ιEnveloping L)).choose_spec.2
  have hhom : e.toHomAssocDerHom = (universalEnvelopingEquiv hE').toHomAssocDerHom :=
    (huniq e.toHomAssocDerHom (HomLieDerHom.ext (LinearMap.ext he))).trans
      (huniq (universalEnvelopingEquiv hE').toHomAssocDerHom
        (HomLieDerHom.ext (LinearMap.ext (universalEnvelopingEquiv_ι hE')))).symm
  exact DFunLike.coe_injective (funext fun u ↦ DFunLike.congr_fun hhom u)

end MainTheoremAndUniqueness

/-! ### 3. Enveloping Functor and Left Adjunction with the Commutator Functor -/

noncomputable section FunctorAndAdjunction

variable {R : Type u} [CommRing R]

/-- Functorial action $\mathcal{U}_{\mathrm{m}, \mathrm{Der}_\alpha}(f) :
\mathcal{U}_{\mathrm{m}}(\mathfrak{g}_1) \to \mathcal{U}_{\mathrm{m}}(\mathfrak{g}_2)$ of the
universal enveloping construction on a morphism $f$ in $\mathbf{HomLieDer}_\alpha$. -/
def mapEnveloping {g₁ : Type v} {g₂ : Type w}
    [AddCommGroup g₁] [Module R g₁] [AddCommGroup g₂] [Module R g₂]
    {L₁ : HomLieDerAlgebra R g₁} {L₂ : HomLieDerAlgebra R g₂} (f : HomLieDerHom L₁ L₂) :
    HomAssocDerHom (universalEnvelopingHomAlg L₁) (universalEnvelopingHomAlg L₂) :=
  liftEnveloping ((ιEnveloping L₂).comp f)

theorem mapEnveloping_def {g₁ : Type v} {g₂ : Type w}
    [AddCommGroup g₁] [Module R g₁] [AddCommGroup g₂] [Module R g₂]
    {L₁ : HomLieDerAlgebra R g₁} {L₂ : HomLieDerAlgebra R g₂} (f : HomLieDerHom L₁ L₂) :
    mapEnveloping f = liftEnveloping ((ιEnveloping L₂).comp f) := rfl

@[simp, grind =]
theorem mapEnveloping_ι {g₁ : Type v} {g₂ : Type w}
    [AddCommGroup g₁] [Module R g₁] [AddCommGroup g₂] [Module R g₂]
    {L₁ : HomLieDerAlgebra R g₁} {L₂ : HomLieDerAlgebra R g₂} (f : HomLieDerHom L₁ L₂) (x : g₁) :
    mapEnveloping f (ιEnveloping L₁ x) = ιEnveloping L₂ (f x) :=
  liftEnveloping_ι ((ιEnveloping L₂).comp f) x

theorem mapEnveloping_comp_ι {g₁ : Type v} {g₂ : Type w}
    [AddCommGroup g₁] [Module R g₁] [AddCommGroup g₂] [Module R g₂]
    {L₁ : HomLieDerAlgebra R g₁} {L₂ : HomLieDerAlgebra R g₂} (f : HomLieDerHom L₁ L₂) :
    (mapEnveloping f).toCommutatorHomLieDerHom.comp (ιEnveloping L₁) =
      (ιEnveloping L₂).comp f :=
  liftEnveloping_comp_ι ((ιEnveloping L₂).comp f)

@[simp, grind =] theorem mapEnveloping_id {g : Type v} [AddCommGroup g] [Module R g]
    (L : HomLieDerAlgebra R g) :
    mapEnveloping (HomLieDerHom.id L) = HomAssocDerHom.id (universalEnvelopingHomAlg L) :=
  enveloping_hom_ext fun x ↦ by rw [mapEnveloping_ι, HomLieDerHom.id_apply, HomAssocDerHom.id_apply]

@[simp, grind =] theorem mapEnveloping_comp {g₁ : Type v} {g₂ : Type w} {g₃ : Type z}
    [AddCommGroup g₁] [Module R g₁] [AddCommGroup g₂] [Module R g₂] [AddCommGroup g₃] [Module R g₃]
    {L₁ : HomLieDerAlgebra R g₁} {L₂ : HomLieDerAlgebra R g₂} {L₃ : HomLieDerAlgebra R g₃}
    (g : HomLieDerHom L₂ L₃) (f : HomLieDerHom L₁ L₂) :
    mapEnveloping (g.comp f) = (mapEnveloping g).comp (mapEnveloping f) :=
  enveloping_hom_ext fun x ↦ by
    rw [mapEnveloping_ι, HomLieDerHom.comp_apply, HomAssocDerHom.comp_apply,
      mapEnveloping_ι, mapEnveloping_ι]

/-- Functorial action of `universalEnvelopingHomAlg` on isomorphisms `HomLieDerEquiv`. -/
def mapEnvelopingEquiv {g₁ : Type v} {g₂ : Type w}
    [AddCommGroup g₁] [Module R g₁] [AddCommGroup g₂] [Module R g₂]
    {L₁ : HomLieDerAlgebra R g₁} {L₂ : HomLieDerAlgebra R g₂} (e : HomLieDerEquiv L₁ L₂) :
    HomAssocDerEquiv (universalEnvelopingHomAlg L₁) (universalEnvelopingHomAlg L₂) :=
  HomAssocDerEquiv.ofHomInv (mapEnveloping e.toHomLieDerHom) (mapEnveloping e.symm.toHomLieDerHom)
    (by exact enveloping_hom_ext fun x ↦ by simp)
    (by exact enveloping_hom_ext fun y ↦ by simp)

@[simp, grind =] theorem mapEnvelopingEquiv_apply {g₁ : Type v} {g₂ : Type w}
    [AddCommGroup g₁] [Module R g₁] [AddCommGroup g₂] [Module R g₂]
    {L₁ : HomLieDerAlgebra R g₁} {L₂ : HomLieDerAlgebra R g₂}
    (e : HomLieDerEquiv L₁ L₂) (u : UniversalEnvelopingHomCarrier L₁) :
    mapEnvelopingEquiv e u = mapEnveloping e.toHomLieDerHom u := rfl

@[simp, grind =] theorem mapEnvelopingEquiv_symm_apply {g₁ : Type v} {g₂ : Type w}
    [AddCommGroup g₁] [Module R g₁] [AddCommGroup g₂] [Module R g₂]
    {L₁ : HomLieDerAlgebra R g₁} {L₂ : HomLieDerAlgebra R g₂}
    (e : HomLieDerEquiv L₁ L₂) (u : UniversalEnvelopingHomCarrier L₂) :
    (mapEnvelopingEquiv e).symm u = mapEnveloping e.symm.toHomLieDerHom u := rfl

variable (R) in
/-- Universal enveloping algebra functor
$\mathcal{U}_{\mathrm{m}, \mathrm{Der}_\alpha} : \mathbf{HomLieDer}_\alpha \to
\mathbf{HomAsDer}_\alpha$. -/
def envelopingFunctor : HomLieDerCat.{u, v} R ⥤ HomAsDerCat.{u, v} R where
  obj X := HomAsDerCat.of (universalEnvelopingHomAlg X.str)
  map f := mapEnveloping f
  map_id X := mapEnveloping_id X.str
  map_comp f g := mapEnveloping_comp g f

@[simp] theorem envelopingFunctor_obj (X : HomLieDerCat.{u, v} R) :
    (envelopingFunctor R).obj X = HomAsDerCat.of (universalEnvelopingHomAlg X.str) := rfl

@[simp] theorem envelopingFunctor_map {X Y : HomLieDerCat.{u, v} R} (f : X ⟶ Y) :
    (envelopingFunctor R).map f = mapEnveloping f := rfl

/-- Natural hom-set bijection
$\mathrm{Hom}_{\mathbf{HomAsDer}_\alpha}(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), A) \simeq
\mathrm{Hom}_{\mathbf{HomLieDer}_\alpha}(\mathfrak{g}, HLie_{\mathrm{Der}_\alpha}(A))$. -/
def envelopingHomEquiv (X : HomLieDerCat.{u, v} R) (Y : HomAsDerCat.{u, v} R) :
    ((envelopingFunctor R).obj X ⟶ Y) ≃ (X ⟶ (homLieDerFunctor R).obj Y) where
  toFun h := h.toCommutatorHomLieDerHom.comp (ιEnveloping X.str)
  invFun f := liftEnveloping f
  left_inv h := ((liftEnveloping_unique _ h).mp rfl).symm
  right_inv f := liftEnveloping_comp_ι f

@[grind =] theorem envelopingHomEquiv_apply (X : HomLieDerCat.{u, v} R)
    (Y : HomAsDerCat.{u, v} R) (h : (envelopingFunctor R).obj X ⟶ Y) :
    envelopingHomEquiv X Y h = h.toCommutatorHomLieDerHom.comp (ιEnveloping X.str) := rfl

@[grind =] theorem envelopingHomEquiv_symm_apply (X : HomLieDerCat.{u, v} R)
    (Y : HomAsDerCat.{u, v} R) (f : X ⟶ (homLieDerFunctor R).obj Y) :
    (envelopingHomEquiv X Y).symm f = liftEnveloping f := rfl

variable (R) in
/-- Core hom-set equivalence data for `envelopingAdjunction R`. -/
def envelopingCoreHomEquiv :
    Adjunction.CoreHomEquiv (envelopingFunctor.{u, v} R) (homLieDerFunctor.{u, v} R) where
  homEquiv := envelopingHomEquiv
  homEquiv_naturality_left_symm := fun {X' X Y} f g ↦ by
    let f' : HomLieDerHom X'.str X.str := f
    let g' : HomLieDerHom X.str (commutatorHomLieDer Y.str) := g
    let gf : HomLieDerHom X'.str (commutatorHomLieDer Y.str) := g'.comp f'
    change liftEnveloping gf = (liftEnveloping g').comp (mapEnveloping f')
    refine enveloping_hom_ext fun x ↦ ?_
    have h₁ : liftEnveloping gf (ιEnveloping X'.str x) = g' (f' x) := liftEnveloping_ι gf x
    have h₂ : ((liftEnveloping g').comp (mapEnveloping f')) (ιEnveloping X'.str x) = g' (f' x) :=
      (congrArg (liftEnveloping g') (mapEnveloping_ι f' x)).trans (liftEnveloping_ι g' (f' x))
    exact h₁.trans h₂.symm
  homEquiv_naturality_right := fun {_ _ _} _ _ ↦ rfl

variable (R) in
/-- Left adjunction
$\mathcal{U}_{\mathrm{m}, \mathrm{Der}_\alpha} \dashv HLie_{\mathrm{Der}_\alpha}$ between
`envelopingFunctor R` and `homLieDerFunctor R`. -/
def envelopingAdjunction : envelopingFunctor.{u, v} R ⊣ homLieDerFunctor.{u, v} R :=
  Adjunction.mkOfHomEquiv (envelopingCoreHomEquiv R)

theorem envelopingAdjunction_homEquiv_apply (X : HomLieDerCat.{u, v} R)
    (Y : HomAsDerCat.{u, v} R) (h : (envelopingFunctor R).obj X ⟶ Y) :
    (envelopingAdjunction R).homEquiv X Y h =
      h.toCommutatorHomLieDerHom.comp (ιEnveloping X.str) := by
  have heq : (envelopingAdjunction R).homEquiv X Y = envelopingHomEquiv X Y :=
    congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv (envelopingCoreHomEquiv R)) X) Y
  rw [heq]; rfl

theorem envelopingAdjunction_homEquiv_symm_apply (X : HomLieDerCat.{u, v} R)
    (Y : HomAsDerCat.{u, v} R) (f : X ⟶ (homLieDerFunctor R).obj Y) :
    ((envelopingAdjunction R).homEquiv X Y).symm f = liftEnveloping f := by
  have heq : (envelopingAdjunction R).homEquiv X Y = envelopingHomEquiv X Y :=
    congrFun (congrFun (Adjunction.mkOfHomEquiv_homEquiv (envelopingCoreHomEquiv R)) X) Y
  rw [heq]; rfl

/-- The unit component of `envelopingAdjunction R` at `X` is `ιEnveloping X.str`. -/
@[simp] theorem envelopingAdjunction_unit_app (X : HomLieDerCat.{u, v} R) :
    (envelopingAdjunction R).unit.app X = ιEnveloping X.str :=
  HomLieDerCat.hom_ext fun _ ↦ rfl

end FunctorAndAdjunction

/-! ### 4. Regularity Preservation of the Universal Enveloping Algebra -/

noncomputable section RegularityPreservation

variable {R : Type u} [CommRing R] {g : Type v} [AddCommGroup g] [Module R g]
variable {B : Type w} [AddCommGroup B] [Module R B]

/-- The twisting map $\alpha : \mathfrak{g} \to \mathfrak{g}$ of a `HomLieDerAlgebra` is an
endomorphism in $\mathbf{HomLieDer}_\alpha$. -/
def twistHomLieDerHom (L : HomLieDerAlgebra R g) : HomLieDerHom L L where
  toLinearMap := L.twist
  map_twist' _ := rfl
  map_bracket' := L.map_bracket
  map_deriv' x := (L.deriv_twist x).symm

@[simp, grind =] theorem twistHomLieDerHom_apply (L : HomLieDerAlgebra R g) (x : g) :
    twistHomLieDerHom L x = L.twist x := rfl

/-- When `L` is regular, $\alpha^{-1} : \mathfrak{g} \to \mathfrak{g}$ is an endomorphism in
$\mathbf{HomLieDer}_\alpha$. -/
def twistInvHomLieDerHom {L : HomLieDerAlgebra R g} (hreg : L.IsRegular) : HomLieDerHom L L :=
  (HomLieDerEquiv.ofBijective (twistHomLieDerHom L) hreg).symm.toHomLieDerHom

@[simp, grind =]
theorem twist_twistInvHomLieDerHom_apply {L : HomLieDerAlgebra R g} (hreg : L.IsRegular) (x : g) :
    L.twist (twistInvHomLieDerHom hreg x) = x :=
  (HomLieDerEquiv.ofBijective (twistHomLieDerHom L) hreg).apply_symm_apply x

@[grind =]
theorem twistInvHomLieDerHom_twist_apply {L : HomLieDerAlgebra R g} (hreg : L.IsRegular) (x : g) :
    twistInvHomLieDerHom hreg (L.twist x) = x :=
  (HomLieDerEquiv.ofBijective (twistHomLieDerHom L) hreg).symm_apply_apply x

/-- The twisting map $\alpha_A : A \to A$ of a `HomAssocDerAlgebra` is an endomorphism in
$\mathbf{HomAsDer}_\alpha$. -/
def twistHomAssocDerHom (A : HomAssocDerAlgebra R B) : HomAssocDerHom A A where
  toLinearMap := A.twist
  map_twist' _ := rfl
  map_mul' := A.map_mul
  map_deriv' a := (A.deriv_twist a).symm

@[simp, grind =] theorem twistHomAssocDerHom_apply (A : HomAssocDerAlgebra R B) (a : B) :
    twistHomAssocDerHom A a = A.twist a := rfl

/-- Self-isomorphism $\alpha_U : \mathcal{U}_{\mathrm{m}}(\mathfrak{g}) \simeq
\mathcal{U}_{\mathrm{m}}(\mathfrak{g})$ in $\mathbf{HomAsDer}_\alpha$ induced by regularity of
`L`, with inverse given by the universal lift $T$ of $\iota_U \circ \alpha^{-1}$. -/
def envelopingTwistEquiv {L : HomLieDerAlgebra R g} (hreg : L.IsRegular) :
    HomAssocDerEquiv (universalEnvelopingHomAlg L) (universalEnvelopingHomAlg L) :=
  HomAssocDerEquiv.ofHomInv (twistHomAssocDerHom (universalEnvelopingHomAlg L))
    (liftEnveloping ((ιEnveloping L).comp (twistInvHomLieDerHom hreg)))
    (by
      refine enveloping_hom_ext fun x ↦ ?_
      change liftEnveloping ((ιEnveloping L).comp (twistInvHomLieDerHom hreg))
          ((universalEnvelopingHomAlg L).twist (ιEnveloping L x)) = ιEnveloping L x
      rw [← commutatorHomLieDer_twist_apply, ← (ιEnveloping L).map_twist,
        liftEnveloping_ι, HomLieDerHom.comp_apply, twistInvHomLieDerHom_twist_apply])
    (by
      refine enveloping_hom_ext fun x ↦ ?_
      change (universalEnvelopingHomAlg L).twist
          (liftEnveloping ((ιEnveloping L).comp (twistInvHomLieDerHom hreg)) (ιEnveloping L x)) =
        ιEnveloping L x
      rw [liftEnveloping_ι, HomLieDerHom.comp_apply, ← commutatorHomLieDer_twist_apply,
        ← (ιEnveloping L).map_twist, twist_twistInvHomLieDerHom_apply])

@[simp, grind =] theorem envelopingTwistEquiv_apply {L : HomLieDerAlgebra R g} (hreg : L.IsRegular)
    (u : UniversalEnvelopingHomCarrier L) :
    envelopingTwistEquiv hreg u = (universalEnvelopingHomAlg L).twist u := rfl

@[simp, grind =]
theorem envelopingTwistEquiv_symm_apply {L : HomLieDerAlgebra R g} (hreg : L.IsRegular)
    (u : UniversalEnvelopingHomCarrier L) :
    (envelopingTwistEquiv hreg).symm u =
      liftEnveloping ((ιEnveloping L).comp (twistInvHomLieDerHom hreg)) u := rfl

/-- If $(\mathfrak{g}, [\cdot, \cdot], \alpha, d)$ is regular, then the twisting map $\alpha_U$ of
its universal enveloping algebra $(\mathcal{U}_{\mathrm{m}}(\mathfrak{g}), \mu_U, \alpha_U, D_U)$
is bijective. -/
theorem isRegular_universalEnvelopingHomAlg {L : HomLieDerAlgebra R g} (hreg : L.IsRegular) :
    (universalEnvelopingHomAlg L).IsRegular :=
  (envelopingTwistEquiv hreg).toLinearEquiv.bijective

/-- Intended-domain instantiation: over any field of characteristic zero, the universal enveloping
algebra of the 3-dimensional twisted Heisenberg Hom-Lie algebra with $\alpha$-derivation is
regular. -/
theorem isRegular_universalEnveloping_heisenberg (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜] :
    (universalEnvelopingHomAlg (heisenbergHomLieDer 𝕜)).IsRegular :=
  isRegular_universalEnvelopingHomAlg (heisenbergHomLieDer_isRegular 𝕜)

end RegularityPreservation

end Papers.arxiv_2609_23522
