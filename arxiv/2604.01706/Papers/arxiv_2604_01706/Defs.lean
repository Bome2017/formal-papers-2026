module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskii, "Semiring
   identities in the semigroup $B_2$", arXiv:2604.01706, https://arxiv.org/abs/2604.01706.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Semiring.Flat
public import PaperLib.GroupTheory.Semigroup.Brandt
public import PaperLib.GroupTheory.InverseSemigroup.SymmetricInverse.Monoid
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Naturally Semilattice-Ordered Inverse Semigroups, Rook Monoids, $B_2$, and the System $\Sigma$

Foundational algebraic structures, matrix representations, concrete semirings, and equational axiom
system from Section 1 and the beginning of Section 2 of Vyacheslav Yu. Shaprynskii,
*"Semiring identities in the semigroup $B_2$"* (`arXiv:2604.01706`):

1. **Naturally semilattice-ordered inverse semigroups and Schein's distributivity**:
   `naturalLE_iff_mul_star_mul_eq` ($x \le y \iff x x^{-1} y = x$), `NaturallySemilatticeOrdered`,
   Schein's left and right distributivity (`mul_glb`, `glb_mul`), and induced `AddIdempSemiring`
   (`toAddIdempSemiring`) with order reversal (`natLE_toAddIdempSemiring_iff`).
2. **Rook monoids $\mathcal{R}_n$, `{0, 1}`-matrix representation, and Garvackii's identity**:
   `RookMonoid n`, `IsRookMatrix`, `RookMatrix n`, the isomorphism `rookMatrixEquiv` sending
   composition to matrix multiplication, inversion to transposition, `NaturalLE` to entrywise `≤`,
   and `glb` to Hadamard multiplication, and Garvackii's inequality
   $x_2 z_2 \le x_1 z_1 + x_1 z_2 + x_2 z_1$ in $\mathcal{R}_n$ for every $n \in \mathbb{N}$.
3. **The 5-element Brandt semiring $B_2$, 6-element Brandt monoid $B_2^1$, and 4-element $B_0$**:
   `B2Semiring` on `Semigroup.BrandtSemigroup PUnit (Fin 2)` with matrix units `e11, e12, e21, e22`,
   guarded accessors `b2Row` / `b2Col`, addition and multiplication formulas, combinatoriality,
   semigroup identities $x^2 \approx x^3$, $x y x y x \approx x y x$, $x^2 y^2 \approx y^2 x^2$,
   embedding `b2ToRook2`, `B2Monoid` ($B_2^1$), and `B0Semiring` ($B_0$).
4. **The equational system $\Sigma$ and soundness in $B_2$**:
   `rookFinEquations`, `crossingFinEquations`, `sigmaAxioms`, `b2BasisAxioms`, `DerivesSigma`,
   `DerivesSigmaLE`, soundness of $\Sigma$ in `B2Semiring` (`satisfies_sigmaAxioms_b2`), and
   refutation of the crossing identity in `B2Monoid` and `RookMonoid 2`.

## Main declarations

- `Papers.arxiv_2604_01706.naturalLE_iff_mul_star_mul_eq`,
  `Papers.arxiv_2604_01706.NaturallySemilatticeOrdered`,
  `Papers.arxiv_2604_01706.NaturallySemilatticeOrdered.mul_glb`,
  `Papers.arxiv_2604_01706.NaturallySemilatticeOrdered.glb_mul`,
  `Papers.arxiv_2604_01706.NaturallySemilatticeOrdered.toAddIdempSemiring`,
  `Papers.arxiv_2604_01706.NaturallySemilatticeOrdered.natLE_toAddIdempSemiring_iff`.
- `Papers.arxiv_2604_01706.RookMonoid`, `Papers.arxiv_2604_01706.IsRookMatrix`,
  `Papers.arxiv_2604_01706.RookMatrix`, `Papers.arxiv_2604_01706.rookToMatrix`,
  `Papers.arxiv_2604_01706.rookMatrixEquiv`, `Papers.arxiv_2604_01706.rookMonoid_rook_natLE`.
- `Papers.arxiv_2604_01706.B2Semiring`, `Papers.arxiv_2604_01706.b2Unit`,
  `Papers.arxiv_2604_01706.e11`, `Papers.arxiv_2604_01706.e12`,
  `Papers.arxiv_2604_01706.e21`, `Papers.arxiv_2604_01706.e22`,
  `Papers.arxiv_2604_01706.b2Row`, `Papers.arxiv_2604_01706.b2Col`,
  `Papers.arxiv_2604_01706.b2_add_eq`, `Papers.arxiv_2604_01706.b2_mul_eq`,
  `Papers.arxiv_2604_01706.b2ToRook2`, `Papers.arxiv_2604_01706.B2Monoid`,
  `Papers.arxiv_2604_01706.B0Semiring`.
- `Papers.arxiv_2604_01706.ValidRookFlags`, `Papers.arxiv_2604_01706.rookFinEq`,
  `Papers.arxiv_2604_01706.rookFinEquations`, `Papers.arxiv_2604_01706.crossingFinEq`,
  `Papers.arxiv_2604_01706.crossingFinEquations`, `Papers.arxiv_2604_01706.sigmaAxioms`,
  `Papers.arxiv_2604_01706.b2BasisAxioms`, `Papers.arxiv_2604_01706.DerivesSigma`,
  `Papers.arxiv_2604_01706.DerivesSigmaLE`, `Papers.arxiv_2604_01706.satisfies_sigmaAxioms_b2`,
  `Papers.arxiv_2604_01706.not_satisfies_sigmaAxioms_b2Monoid`.

## Source correspondence

- Source file: `B2-id.tex` (`arXiv:2604.01706`).
- Section 1, lines 43–47: `naturalLE_iff_mul_star_mul_eq`, `NaturallySemilatticeOrdered`.
- Section 1, lines 49–57: `RookMonoid`, `IsRookMatrix`, `RookMatrix`, `rookToMatrix`,
  `rookToMatrix_mul`, `rookToMatrix_star`, `naturalLE_iff_rookToMatrix_le`, `rookToMatrix_add`,
  `rookMatrixEquiv`.
- Section 1, line 86 and Footnote 1 on line 118: `NaturallySemilatticeOrdered.mul_glb`,
  `NaturallySemilatticeOrdered.glb_mul`, `NaturallySemilatticeOrdered.toAddIdempSemiring`,
  `NaturallySemilatticeOrdered.natLE_toAddIdempSemiring_iff`.
- Section 1, lines 59–116 and Section 2, lines 156–185: `B2Semiring`,
  `b2_mul_sq_eq_cube`, `b2_shortening`, `b2_sq_comm`, `b2_add_eq`, `b2_mul_eq`, `b2ToRook2`,
  `B2Monoid`, `B0Semiring`.
- Section 1, lines 120–133 and Section 2, lines 187–202
  (Lemma `\label{sigma}`) and lines 250–286 (`\label{adding inequalities}`, `≤_Σ`, `≈_Σ`):
  `rookFinEquations`, `crossingFinEquations`, `sigmaAxioms`, `DerivesSigma`, `DerivesSigmaLE`,
  `DerivesSigmaLE.add_lub`, `derivesSigmaLE_rook`, `derivesSigmaLE_crossing`,
  `satisfies_rookFinEquations_rookMonoid`, `satisfies_sigmaAxioms_b2`.

## Formalization Notes

None in the statements formalized in this module (minor typographical slips inside the prose proof
of `\label{sigma}` — writing `x_1 y z_1 + x_2 y \le x_1 y` before `x_1 y z_1 + x_2 y = x_1 y` under
the nonzero-RHS reduction in Case 2, and repeating the Case 2 header in Case 3 — do not affect the
validity of Lemma `\label{sigma}`).
-/

@[expose] public section

namespace Papers.arxiv_2604_01706

open FirstOrder FirstOrder.Language PaperLib
open scoped Matrix

/-! ### 1. Naturally Semilattice-Ordered Inverse Semigroups and Schein's Distributivity -/

section NaturallySemilatticeOrdered

/-- Left-idempotent form of the natural partial order: $x \le y \iff x x^* y = x$. -/
theorem naturalLE_iff_mul_star_mul_eq {S : Type*} [InverseSemigroup S] (x y : S) :
    InverseSemigroup.NaturalLE x y ↔ x * star x * y = x := by
  rw [InverseSemigroup.naturalLE_iff, ← InverseSemigroup.exists_idempotent_mul_iff]
  refine ⟨?_, fun h ↦ ⟨x * star x, InverseSemigroup.mul_star_self_mem_idempotents x, h.symm⟩⟩
  rintro ⟨e, he, rfl⟩
  calc (e * y) * star (e * y) * y
      = e * (y * star y * e) * y := by
        simp only [star_mul, InverseSemigroup.star_eq_self_of_mem_idempotents he, mul_assoc]
    _ = (e * e) * (y * star y * y) := by
        rw [InverseSemigroup.comm_of_idempotent
          (InverseSemigroup.mul_star_self_mem_idempotents y) he]
        simp only [mul_assoc]
    _ = e * y := by
        rw [InverseSemigroup.mem_idempotents_iff.mp he, InverseSemigroup.mul_star_mul_self y]

/-- An inverse semigroup is *naturally semilattice-ordered* if any two elements admit a greatest
lower bound `glb a b` with respect to `InverseSemigroup.NaturalLE`. -/
class NaturallySemilatticeOrdered (S : Type*) [InverseSemigroup S] where
  /-- Greatest lower bound (meet) with respect to `InverseSemigroup.NaturalLE`. -/
  glb : S → S → S
  /-- `glb a b` lies below `a` in `InverseSemigroup.NaturalLE`. -/
  glb_le_left (a b : S) : InverseSemigroup.NaturalLE (glb a b) a
  /-- `glb a b` lies below `b` in `InverseSemigroup.NaturalLE`. -/
  glb_le_right (a b : S) : InverseSemigroup.NaturalLE (glb a b) b
  /-- `glb a b` is above every common lower bound of `a` and `b`. -/
  le_glb {c a b : S} :
    InverseSemigroup.NaturalLE c a → InverseSemigroup.NaturalLE c b →
      InverseSemigroup.NaturalLE c (glb a b)

namespace NaturallySemilatticeOrdered
section GeneralTheory
variable {S : Type*} [InverseSemigroup S] [NaturallySemilatticeOrdered S]

/-- Universal property of `glb` under `InverseSemigroup.NaturalLE`. -/
@[grind =] theorem le_glb_iff {c a b : S} :
    InverseSemigroup.NaturalLE c (glb a b) ↔
      InverseSemigroup.NaturalLE c a ∧ InverseSemigroup.NaturalLE c b :=
  ⟨fun h ↦ ⟨h.trans (glb_le_left a b), h.trans (glb_le_right a b)⟩, fun ⟨ha, hb⟩ ↦ le_glb ha hb⟩

/-- Idempotency of `glb`: $a \wedge a = a$. -/
@[simp, grind =] theorem glb_idem (a : S) : glb a a = a :=
  InverseSemigroup.NaturalLE.antisymm (glb_le_left a a) (le_glb (.refl a) (.refl a))

/-- Commutativity of `glb`: $a \wedge b = b \wedge a$. -/
theorem glb_comm (a b : S) : glb a b = glb b a :=
  InverseSemigroup.NaturalLE.antisymm
    (le_glb (glb_le_right a b) (glb_le_left a b)) (le_glb (glb_le_right b a) (glb_le_left b a))

/-- Associativity of `glb`: $(a \wedge b) \wedge c = a \wedge (b \wedge c)$. -/
theorem glb_assoc (a b c : S) : glb (glb a b) c = glb a (glb b c) :=
  InverseSemigroup.NaturalLE.antisymm
    (le_glb ((glb_le_left _ c).trans (glb_le_left a b))
      (le_glb ((glb_le_left _ c).trans (glb_le_right a b)) (glb_le_right _ c)))
    (le_glb (le_glb (glb_le_left a _) ((glb_le_right a _).trans (glb_le_left b c)))
      ((glb_le_right a _).trans (glb_le_right b c)))

/-- `glb` is monotone in both arguments under `InverseSemigroup.NaturalLE`. -/
theorem glb_mono {a₁ a₂ b₁ b₂ : S}
    (ha : InverseSemigroup.NaturalLE a₁ a₂) (hb : InverseSemigroup.NaturalLE b₁ b₂) :
    InverseSemigroup.NaturalLE (glb a₁ b₁) (glb a₂ b₂) :=
  le_glb ((glb_le_left a₁ b₁).trans ha) ((glb_le_right a₁ b₁).trans hb)

/-- Left absorption characterization: `glb a b = a` iff `NaturalLE a b`. -/
@[simp] theorem glb_eq_left_iff {a b : S} : glb a b = a ↔ InverseSemigroup.NaturalLE a b :=
  ⟨fun h ↦ h ▸ glb_le_right a b,
   fun h ↦ InverseSemigroup.NaturalLE.antisymm (glb_le_left a b) (le_glb (.refl a) h)⟩

/-- Right absorption characterization: `glb a b = b` iff `NaturalLE b a`. -/
@[simp] theorem glb_eq_right_iff {a b : S} : glb a b = b ↔ InverseSemigroup.NaturalLE b a := by
  rw [glb_comm, glb_eq_left_iff]

/-- Involution preserves greatest lower bounds: $(a \wedge b)^* = a^* \wedge b^*$. -/
@[simp, grind =] theorem star_glb (a b : S) : star (glb a b) = glb (star a) (star b) := by
  have hle (u v : S) : InverseSemigroup.NaturalLE (star (glb u v)) (glb (star u) (star v)) :=
    le_glb (glb_le_left u v).star_mono (glb_le_right u v).star_mono
  exact InverseSemigroup.NaturalLE.antisymm (hle a b)
    (by simpa only [star_star] using (hle (star a) (star b)).star_mono)

private lemma mul_star_mul_eq_of_naturalLE_mul {T : Type*} [InverseSemigroup T]
    {z c a : T} (hz : InverseSemigroup.NaturalLE z (c * a)) : c * star c * z = z := by
  obtain ⟨e, he, rfl⟩ := (InverseSemigroup.exists_idempotent_mul_iff z (c * a)).mpr
    (InverseSemigroup.naturalLE_iff.mp hz)
  calc c * star c * (e * (c * a)) = ((c * star c) * e) * c * a := by simp only [mul_assoc]
    _ = (e * (c * star c)) * c * a := by
      rw [InverseSemigroup.comm_of_idempotent (InverseSemigroup.mul_star_self_mem_idempotents c) he]
    _ = e * (c * star c * c) * a := by simp only [mul_assoc]
    _ = e * (c * a) := by rw [InverseSemigroup.mul_star_mul_self c, mul_assoc]

private lemma naturalLE_star_mul_of_naturalLE_mul {T : Type*} [InverseSemigroup T]
    {z c a : T} (hz : InverseSemigroup.NaturalLE z (c * a)) :
    InverseSemigroup.NaturalLE (star c * z) a := by
  refine (InverseSemigroup.NaturalLE.mul_mono (.refl (star c)) hz).trans ?_
  rw [← mul_assoc]
  exact InverseSemigroup.naturalLE_iff.mpr
    ((InverseSemigroup.exists_idempotent_mul_iff (star c * c * a) a).mp
      ⟨star c * c, InverseSemigroup.star_mul_self_mem_idempotents c, rfl⟩)

/-- **Schein's left distributivity**: left multiplication distributes over `glb`. -/
theorem mul_glb (c a b : S) : c * glb a b = glb (c * a) (c * b) := by
  refine InverseSemigroup.NaturalLE.antisymm
    (le_glb (.mul_mono (.refl c) (glb_le_left a b)) (.mul_mono (.refl c) (glb_le_right a b))) ?_
  let z := glb (c * a) (c * b)
  have hz_a : InverseSemigroup.NaturalLE z (c * a) := glb_le_left (c * a) (c * b)
  have hz_b : InverseSemigroup.NaturalLE z (c * b) := glb_le_right (c * a) (c * b)
  have hsc : InverseSemigroup.NaturalLE (star c * z) (glb a b) :=
    le_glb (naturalLE_star_mul_of_naturalLE_mul hz_a) (naturalLE_star_mul_of_naturalLE_mul hz_b)
  have hmul := InverseSemigroup.NaturalLE.mul_mono (.refl c) hsc
  rwa [← mul_assoc, mul_star_mul_eq_of_naturalLE_mul hz_a] at hmul

/-- **Schein's right distributivity**: right multiplication distributes over `glb`. -/
theorem glb_mul (a b c : S) : glb a b * c = glb (a * c) (b * c) := by
  calc glb a b * c = star (star (glb a b * c)) := (star_star _).symm
    _ = star (star c * glb (star a) (star b)) := by rw [star_mul, star_glb]
    _ = glb (a * c) (b * c) := by rw [mul_glb]; simp only [star_glb, star_mul, star_star]

variable (S) in
/-- Induced `AddIdempSemiring` structure with `glb` as addition and `*` as multiplication. -/
@[instance_reducible] def toAddIdempSemiring : AddIdempSemiring S where
  add := glb
  add_assoc := glb_assoc
  add_comm := glb_comm
  add_self := glb_idem
  left_distrib := mul_glb
  right_distrib := glb_mul

/-- Addition in `toAddIdempSemiring S` is `NaturallySemilatticeOrdered.glb`. -/
theorem toAddIdempSemiring_add (a b : S) :
    @HAdd.hAdd S S S (@instHAdd S (toAddIdempSemiring S).toAdd) a b = glb a b := rfl

/-- Order duality: `AddIdempSemiring.natLE a b` in `toAddIdempSemiring S` iff `NaturalLE b a`. -/
theorem natLE_toAddIdempSemiring_iff (a b : S) :
    @AddIdempSemiring.natLE S (toAddIdempSemiring S) a b ↔ InverseSemigroup.NaturalLE b a := by
  let _ : AddIdempSemiring S := toAddIdempSemiring S
  rw [AddIdempSemiring.natLE_iff]; exact glb_eq_right_iff

end GeneralTheory
end NaturallySemilatticeOrdered
end NaturallySemilatticeOrdered

/-! ### 2. Rook Monoids $\mathcal{R}_n$, Matrix Representation, and Garvackii's Rook Identity -/

section RookMonoid

/-- The rook monoid $\mathcal{R}_n$ of all injective partial transformations on `Fin n`, modeled
on `SymmetricInverseMonoid n` under left-to-right composition and intersection of partial
bijections. -/
abbrev RookMonoid (n : ℕ) : Type := SymmetricInverseMonoid n
/-- Empty partial transformation $0 \in \mathcal{R}_n$. -/
instance instZeroRookMonoid (n : ℕ) : Zero (RookMonoid n) := ⟨⟨⊥⟩⟩
/-- Underlying `PEquiv` of `0 : RookMonoid n` is `⊥`. -/
@[simp, grind =] theorem toPEquiv_zero_rookMonoid (n : ℕ) : (0 : RookMonoid n).toPEquiv = ⊥ := rfl
/-- `MonoidWithZero` structure on `RookMonoid n`. -/
instance instMonoidWithZeroRookMonoid (n : ℕ) : MonoidWithZero (RookMonoid n) where
  zero_mul _ := SymmetricInverseMonoid.ext (PEquiv.bot_trans _)
  mul_zero _ := SymmetricInverseMonoid.ext (PEquiv.trans_bot _)

/-- On `RookMonoid n`, `InverseSemigroup.NaturalLE φ ψ` coincides with inclusion of partial
transformations (`φ.toPEquiv ≤ ψ.toPEquiv`). -/
theorem naturalLE_rookMonoid_iff {n : ℕ} {φ ψ : RookMonoid n} :
    InverseSemigroup.NaturalLE φ ψ ↔ φ.toPEquiv ≤ ψ.toPEquiv := by
  rw [naturalLE_iff_mul_star_mul_eq, SymmetricInverseMonoid.mul_star_self_eq_partialId_dom]
  constructor
  · intro h i j hj
    have hmem : j ∈ (SymmetricInverseMonoid.partialId φ.dom * ψ).toPEquiv i := h.symm ▸ hj
    rcases SymmetricInverseMonoid.mem_toPEquiv_mul_iff.mp hmem with ⟨k, hk, hkj⟩
    rcases SymmetricInverseMonoid.mem_toPEquiv_partialId_iff.mp hk with ⟨_, rfl⟩
    exact hkj
  · intro hle
    refine SymmetricInverseMonoid.ext_mem_iff fun i j ↦ ?_
    rw [SymmetricInverseMonoid.mem_toPEquiv_mul_iff]
    refine ⟨?_, fun hj ↦ ⟨i, SymmetricInverseMonoid.mem_toPEquiv_partialId_iff.mpr
      ⟨SymmetricInverseMonoid.mem_dom_iff.mpr ⟨j, hj⟩, rfl⟩, hle i j hj⟩⟩
    rintro ⟨k, hk, hkj⟩
    rcases SymmetricInverseMonoid.mem_toPEquiv_partialId_iff.mp hk with ⟨hdom, rfl⟩
    obtain ⟨j', hj'⟩ := SymmetricInverseMonoid.mem_dom_iff.mp hdom
    exact (Option.some.inj (hkj.symm.trans (hle i j' hj'))) ▸ hj'

/-- Naturally semilattice-ordered inverse semigroup structure on `RookMonoid n` via `⊓`. -/
instance instNaturallySemilatticeOrderedRookMonoid (n : ℕ) :
    NaturallySemilatticeOrdered (RookMonoid n) where
  glb φ ψ := ⟨φ.toPEquiv ⊓ ψ.toPEquiv⟩
  glb_le_left _ _ := naturalLE_rookMonoid_iff.mpr inf_le_left
  glb_le_right _ _ := naturalLE_rookMonoid_iff.mpr inf_le_right
  le_glb h₁ h₂ := naturalLE_rookMonoid_iff.mpr
    (le_inf (naturalLE_rookMonoid_iff.mp h₁) (naturalLE_rookMonoid_iff.mp h₂))
/-- Induced additively idempotent semiring structure on `RookMonoid n`. -/
instance instAddIdempSemiringRookMonoid (n : ℕ) : AddIdempSemiring (RookMonoid n) :=
  NaturallySemilatticeOrdered.toAddIdempSemiring (RookMonoid n)
/-- Underlying `PEquiv` of `φ + ψ` in `RookMonoid n` is `φ.toPEquiv ⊓ ψ.toPEquiv`. -/
@[simp, grind =] theorem toPEquiv_add_rookMonoid {n : ℕ} (φ ψ : RookMonoid n) :
    (φ + ψ).toPEquiv = φ.toPEquiv ⊓ ψ.toPEquiv := rfl
/-- Graph membership in `φ + ψ` in `RookMonoid n` is intersection of graphs. -/
@[grind =] theorem mem_toPEquiv_add_rookMonoid_iff {n : ℕ} {φ ψ : RookMonoid n}
    {i j : Fin n} : j ∈ (φ + ψ).toPEquiv i ↔ j ∈ φ.toPEquiv i ∧ j ∈ ψ.toPEquiv i := by
  change (if φ.toPEquiv i = ψ.toPEquiv i then φ.toPEquiv i else none) = some j ↔
    φ.toPEquiv i = some j ∧ ψ.toPEquiv i = some j
  split_ifs with h
  · simp [h]
  · exact ⟨fun hnone ↦ (by cases hnone), fun ⟨h1, h2⟩ ↦ False.elim (h (h1.trans h2.symm))⟩
/-- In `RookMonoid n`, `AddIdempSemiring.natLE φ ψ` holds iff `ψ.toPEquiv ≤ φ.toPEquiv`. -/
theorem natLE_rookMonoid_iff {n : ℕ} {φ ψ : RookMonoid n} :
    AddIdempSemiring.natLE φ ψ ↔ ∀ i j : Fin n, j ∈ ψ.toPEquiv i → j ∈ φ.toPEquiv i :=
  (NaturallySemilatticeOrdered.natLE_toAddIdempSemiring_iff φ ψ).trans naturalLE_rookMonoid_iff

/-- **Garvackii's rook identity**: every `RookMonoid n` satisfies
$x_2 z_2 \le x_1 z_1 + x_1 z_2 + x_2 z_1$ under `AddIdempSemiring.natLE`. -/
theorem rookMonoid_rook_natLE {n : ℕ} (x₁ x₂ z₁ z₂ : RookMonoid n) :
    AddIdempSemiring.natLE (x₂ * z₂) (x₁ * z₁ + x₁ * z₂ + x₂ * z₁) := by
  rw [natLE_rookMonoid_iff]; intro i j hj
  rw [mem_toPEquiv_add_rookMonoid_iff, mem_toPEquiv_add_rookMonoid_iff] at hj
  rcases hj with ⟨⟨h11, h12⟩, h21⟩
  obtain ⟨k₁, hk₁, hz₁⟩ := SymmetricInverseMonoid.mem_toPEquiv_mul_iff.mp h11
  obtain ⟨k₂, hk₂, hz₂⟩ := SymmetricInverseMonoid.mem_toPEquiv_mul_iff.mp h12
  obtain ⟨k₃, hk₃, hz₃⟩ := SymmetricInverseMonoid.mem_toPEquiv_mul_iff.mp h21
  have hk12 : k₁ = k₂ := Option.some.inj (hk₁.symm.trans hk₂)
  have hk13 : k₁ = k₃ := z₁.toPEquiv.inj hz₁ hz₃
  exact SymmetricInverseMonoid.mem_toPEquiv_mul_iff.mpr ⟨k₂, hk12 ▸ hk13 ▸ hk₃, hz₂⟩

/-- An $n \times n$ matrix over $\mathbb{N}$ is a *rook matrix* if every row sum and every column
sum is at most $1$ (at most one unit in each row and column). -/
def IsRookMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∀ i : Fin n, ∑ j : Fin n, A i j ≤ 1) ∧ (∀ j : Fin n, ∑ i : Fin n, A i j ≤ 1)
/-- Definitional unfolding of `IsRookMatrix`. -/
theorem isRookMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsRookMatrix A =
      ((∀ i : Fin n, ∑ j : Fin n, A i j ≤ 1) ∧ (∀ j : Fin n, ∑ i : Fin n, A i j ≤ 1)) := rfl
/-- Every entry of a rook matrix is at most `1`. -/
theorem IsRookMatrix.entry_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsRookMatrix A) (i j : Fin n) : A i j ≤ 1 :=
  (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (A i k)) (Finset.mem_univ j)).trans (hA.1 i)
/-- Every entry of a rook matrix is `0` or `1`. -/
theorem IsRookMatrix.entry_eq_zero_or_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsRookMatrix A) (i j : Fin n) : A i j = 0 ∨ A i j = 1 := by
  have h := hA.entry_le_one i j; omega
/-- At most one column in row `i` of a rook matrix can equal `1`. -/
theorem IsRookMatrix.col_unique {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsRookMatrix A) {i j₁ j₂ : Fin n} (h₁ : A i j₁ = 1) (h₂ : A i j₂ = 1) : j₁ = j₂ := by
  by_contra hne
  have hp : ∑ j ∈ ({j₁, j₂} : Finset (Fin n)), A i j ≤ ∑ j : Fin n, A i j :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hne, h₁, h₂] at hp; have hrow := hA.1 i; omega
/-- At most one row in column `j` of a rook matrix can equal `1`. -/
theorem IsRookMatrix.row_unique {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsRookMatrix A) {i₁ i₂ j : Fin n} (h₁ : A i₁ j = 1) (h₂ : A i₂ j = 1) : i₁ = i₂ := by
  by_contra hne
  have hp : ∑ i ∈ ({i₁, i₂} : Finset (Fin n)), A i j ≤ ∑ i : Fin n, A i j :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hne, h₁, h₂] at hp; have hcol := hA.2 j; omega

/-- The $n \times n$ `{0, 1}`-matrix representation of $\varphi \in \mathcal{R}_n$. -/
def rookToMatrix {n : ℕ} (φ : RookMonoid n) : Matrix (Fin n) (Fin n) ℕ := φ.toPEquiv.toMatrix
/-- Definitional unfolding of `rookToMatrix`. -/
theorem rookToMatrix_def {n : ℕ} (φ : RookMonoid n) : rookToMatrix φ = φ.toPEquiv.toMatrix := rfl
/-- Entry formula: `(rookToMatrix φ) i j = if j ∈ φ.toPEquiv i then 1 else 0`. -/
@[simp, grind =] theorem rookToMatrix_apply {n : ℕ} (φ : RookMonoid n) (i j : Fin n) :
    rookToMatrix φ i j = if j ∈ φ.toPEquiv i then 1 else 0 := rfl
/-- `rookToMatrix` is injective. -/
theorem rookToMatrix_injective (n : ℕ) : Function.Injective (@rookToMatrix n) :=
  fun _ _ h ↦ SymmetricInverseMonoid.ext (PEquiv.toMatrix_injective h)
/-- Matrix representation of `0 : RookMonoid n` is `0`. -/
@[simp, grind =] theorem rookToMatrix_zero (n : ℕ) : rookToMatrix (0 : RookMonoid n) = 0 :=
  PEquiv.toMatrix_bot
/-- Matrix representation of `1 : RookMonoid n` is the identity matrix `1`. -/
@[simp, grind =] theorem rookToMatrix_one (n : ℕ) : rookToMatrix (1 : RookMonoid n) = 1 :=
  PEquiv.toMatrix_refl
/-- Composition in `RookMonoid n` corresponds to matrix multiplication. -/
@[simp, grind =] theorem rookToMatrix_mul {n : ℕ} (φ ψ : RookMonoid n) :
    rookToMatrix (φ * ψ) = rookToMatrix φ * rookToMatrix ψ :=
  PEquiv.toMatrix_trans φ.toPEquiv ψ.toPEquiv
/-- Inversion in `RookMonoid n` corresponds to matrix transposition. -/
@[simp, grind =] theorem rookToMatrix_star {n : ℕ} (φ : RookMonoid n) :
    rookToMatrix (star φ) = (rookToMatrix φ)ᵀ := PEquiv.toMatrix_symm φ.toPEquiv
/-- `InverseSemigroup.NaturalLE` on `RookMonoid n` corresponds to entrywise matrix comparison. -/
theorem naturalLE_iff_rookToMatrix_le {n : ℕ} {φ ψ : RookMonoid n} :
    InverseSemigroup.NaturalLE φ ψ ↔ ∀ i j : Fin n, rookToMatrix φ i j ≤ rookToMatrix ψ i j := by
  rw [naturalLE_rookMonoid_iff]
  refine ⟨fun h i j ↦ ?_, fun h i j hφ ↦ ?_⟩
  · rw [rookToMatrix_apply, rookToMatrix_apply]
    split_ifs with hφ hψ <;> [exact le_rfl; exact False.elim (hψ (h i j hφ)); exact Nat.zero_le _;
      exact le_rfl]
  · have hij := h i j
    rw [rookToMatrix_apply, rookToMatrix_apply, ite_eq_left hφ] at hij
    by_contra hψ; rw [ite_eq_right hψ] at hij; omega
/-- Intersection (`+` / `glb`) in `RookMonoid n` corresponds to Hadamard matrix multiplication. -/
@[simp, grind =] theorem rookToMatrix_add {n : ℕ} (φ ψ : RookMonoid n) :
    rookToMatrix (φ + ψ) = Matrix.hadamard (rookToMatrix φ) (rookToMatrix ψ) := by
  ext i j; simp only [rookToMatrix_apply, Matrix.hadamard_apply, mem_toPEquiv_add_rookMonoid_iff]
  by_cases h1 : j ∈ φ.toPEquiv i <;> by_cases h2 : j ∈ ψ.toPEquiv i <;> simp [h1, h2]

/-- Every `rookToMatrix φ` is a rook matrix. -/
theorem isRookMatrix_rookToMatrix {n : ℕ} (φ : RookMonoid n) : IsRookMatrix (rookToMatrix φ) := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases h : φ.toPEquiv i with _ | j₀
    · simp [rookToMatrix_apply, Option.mem_def, h]
    · have hsum : (∑ j : Fin n, if j ∈ φ.toPEquiv i then (1 : ℕ) else 0) =
          ∑ j : Fin n, if j = j₀ then 1 else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by simp [Option.mem_def, h, eq_comm]
      rw [rookToMatrix_def]
      simpa only [PEquiv.toMatrix_apply, hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        using le_rfl
  · rcases h : φ.toPEquiv.symm j with _ | i₀
    · have h0 : ∀ i : Fin n, j ∉ φ.toPEquiv i := fun i hj ↦ by
        rw [← φ.toPEquiv.mem_iff_mem, Option.mem_def, h] at hj; cases hj
      simp [rookToMatrix_apply, h0]
    · have hsum : (∑ i : Fin n, if j ∈ φ.toPEquiv i then (1 : ℕ) else 0) =
          ∑ i : Fin n, if i = i₀ then 1 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by
          have hiff : (j ∈ φ.toPEquiv i) ↔ (i = i₀) := by
            rw [← φ.toPEquiv.mem_iff_mem, Option.mem_def, h, Option.some.injEq, eq_comm]
          simp [hiff]
      rw [rookToMatrix_def]
      simpa only [PEquiv.toMatrix_apply, hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        using le_rfl

private lemma findRangeOne_eq_some_iff {n : ℕ} {f : Fin n → ℕ}
    (huniq : ∀ k₁ k₂ : Fin n, f k₁ = 1 → f k₂ = 1 → k₁ = k₂) (k : Fin n) :
    (List.finRange n).find? (fun x ↦ decide (f x = 1)) = some k ↔ f k = 1 := by
  refine ⟨fun h ↦ of_decide_eq_true (List.find?_eq_some_iff_append.mp h).1, fun hfk ↦ ?_⟩
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp
    ((List.find?_isSome (p := fun x ↦ decide (f x = 1))).mpr
      ⟨k, List.mem_finRange k, decide_eq_true hfk⟩)
  rw [hm, Option.some.injEq]
  exact huniq m k (of_decide_eq_true (List.find?_eq_some_iff_append.mp hm).1) hfk
/-- Reconstruct a partial bijection in `RookMonoid n` from a rook matrix. -/
def rookOfMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (hA : IsRookMatrix A) : RookMonoid n :=
  ⟨{ toFun := fun i ↦ (List.finRange n).find? (fun j ↦ decide (A i j = 1))
     invFun := fun j ↦ (List.finRange n).find? (fun i ↦ decide (A i j = 1))
     inv := by
       intro i j
       exact (findRangeOne_eq_some_iff (f := fun r ↦ A r j) (fun _ _ ↦ hA.row_unique) i).trans
         (findRangeOne_eq_some_iff (f := A i) (fun _ _ ↦ hA.col_unique) j).symm }⟩
/-- Graph membership for `rookOfMatrix A hA`. -/
@[grind =] theorem mem_toPEquiv_rookOfMatrix_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsRookMatrix A) {i j : Fin n} : j ∈ (rookOfMatrix A hA).toPEquiv i ↔ A i j = 1 := by
  exact findRangeOne_eq_some_iff (f := A i) (fun _ _ ↦ hA.col_unique) j
/-- `rookToMatrix` of `rookOfMatrix A hA` recovers `A`. -/
@[simp, grind =] theorem rookToMatrix_rookOfMatrix {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsRookMatrix A) : rookToMatrix (rookOfMatrix A hA) = A := by
  ext i j; simp only [rookToMatrix_apply, mem_toPEquiv_rookOfMatrix_iff]
  rcases hA.entry_eq_zero_or_one i j with h0 | h1
  · simp [h0]
  · simp [h1]
/-- `rookOfMatrix` of `rookToMatrix φ` recovers `φ`. -/
@[simp, grind =] theorem rookOfMatrix_rookToMatrix {n : ℕ} (φ : RookMonoid n) :
    rookOfMatrix (rookToMatrix φ) (isRookMatrix_rookToMatrix φ) = φ :=
  rookToMatrix_injective n (rookToMatrix_rookOfMatrix (isRookMatrix_rookToMatrix φ))
/-- `A` represents an element of `RookMonoid n` if and only if `IsRookMatrix A` holds. -/
theorem exists_rookToMatrix_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ} :
    (∃ φ : RookMonoid n, rookToMatrix φ = A) ↔ IsRookMatrix A :=
  ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ isRookMatrix_rookToMatrix φ,
   fun hA ↦ ⟨rookOfMatrix A hA, rookToMatrix_rookOfMatrix hA⟩⟩

/-- Subtype of $n \times n$ rook matrices over $\mathbb{N}$. -/
abbrev RookMatrix (n : ℕ) : Type := {A : Matrix (Fin n) (Fin n) ℕ // IsRookMatrix A}
/-- Hadamard product preserves `IsRookMatrix`. -/
theorem IsRookMatrix.hadamard {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsRookMatrix A) (hB : IsRookMatrix B) : IsRookMatrix (Matrix.hadamard A B) := by
  rw [← rookToMatrix_rookOfMatrix hA, ← rookToMatrix_rookOfMatrix hB, ← rookToMatrix_add]
  exact isRookMatrix_rookToMatrix _
/-- Matrix multiplication preserves `IsRookMatrix`. -/
theorem IsRookMatrix.mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsRookMatrix A) (hB : IsRookMatrix B) : IsRookMatrix (A * B) := by
  rw [← rookToMatrix_rookOfMatrix hA, ← rookToMatrix_rookOfMatrix hB, ← rookToMatrix_mul]
  exact isRookMatrix_rookToMatrix _
/-- Transposition preserves `IsRookMatrix`. -/
theorem IsRookMatrix.transpose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
    (hA : IsRookMatrix A) : IsRookMatrix Aᵀ := by
  rw [← rookToMatrix_rookOfMatrix hA, ← rookToMatrix_star]; exact isRookMatrix_rookToMatrix _

/-- `AddIdempSemiring` structure on `RookMatrix n` via Hadamard and matrix multiplication. -/
instance instAddIdempSemiringRookMatrix (n : ℕ) : AddIdempSemiring (RookMatrix n) where
  add A B := ⟨Matrix.hadamard A.1 B.1, A.2.hadamard B.2⟩
  add_assoc A B C := Subtype.ext (Matrix.hadamard_assoc A.1 B.1 C.1)
  add_comm A B := Subtype.ext (Matrix.hadamard_comm A.1 B.1)
  add_self A := Subtype.ext <| Matrix.ext fun i j ↦ by
    change Matrix.hadamard A.1 A.1 i j = A.1 i j
    rcases A.2.entry_eq_zero_or_one i j with h | h <;> simp [h]
  mul A B := ⟨A.1 * B.1, A.2.mul B.2⟩
  mul_assoc A B C := Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)
  left_distrib A B C := Subtype.ext <| by
    change A.1 * Matrix.hadamard B.1 C.1 = Matrix.hadamard (A.1 * B.1) (A.1 * C.1)
    rw [← rookToMatrix_rookOfMatrix A.2, ← rookToMatrix_rookOfMatrix B.2,
      ← rookToMatrix_rookOfMatrix C.2, ← rookToMatrix_add, ← rookToMatrix_mul,
      left_distrib, rookToMatrix_add, rookToMatrix_mul, rookToMatrix_mul]
  right_distrib A B C := Subtype.ext <| by
    change Matrix.hadamard A.1 B.1 * C.1 = Matrix.hadamard (A.1 * C.1) (B.1 * C.1)
    rw [← rookToMatrix_rookOfMatrix A.2, ← rookToMatrix_rookOfMatrix B.2,
      ← rookToMatrix_rookOfMatrix C.2, ← rookToMatrix_add, ← rookToMatrix_mul,
      right_distrib, rookToMatrix_add, rookToMatrix_mul, rookToMatrix_mul]
/-- Canonical `addIdempSemiring`-isomorphism between `RookMonoid n` and `RookMatrix n`. -/
def rookMatrixEquiv (n : ℕ) : RookMonoid n ≃[addIdempSemiring] RookMatrix n where
  toFun φ := ⟨rookToMatrix φ, isRookMatrix_rookToMatrix φ⟩
  invFun A := rookOfMatrix A.1 A.2
  left_inv := rookOfMatrix_rookToMatrix
  right_inv A := Subtype.ext (rookToMatrix_rookOfMatrix A.2)
  map_fun' f x := by
    cases f <;> [exact Subtype.ext (rookToMatrix_add _ _); exact Subtype.ext (rookToMatrix_mul _ _)]
  map_rel' r _ := r.elim
/-- Underlying matrix of `rookMatrixEquiv n φ` is `rookToMatrix φ`. -/
@[simp, grind =] theorem coe_rookMatrixEquiv_apply {n : ℕ} (φ : RookMonoid n) :
    (rookMatrixEquiv n φ).1 = rookToMatrix φ := rfl

end RookMonoid

/-! ### 3. The Brandt Semiring $B_2$, Brandt Monoid $B_2^1$, and Subsemiring $B_0$ -/

section BrandtAndB2
section GeneralBrandtSemiring
variable {G I : Type*}

/-- Explicit equivalence `Semigroup.BrandtSemigroup G I ≃ Option (I × G × I)`. -/
def brandtEquivOption (G I : Type*) : Semigroup.BrandtSemigroup G I ≃ Option (I × G × I) where
  toFun | .zero => none | .mk i g j => some (i, g, j)
  invFun | none => .zero | some (i, g, j) => .mk i g j
  left_inv x := by cases x <;> rfl
  right_inv y := by rcases y with _ | ⟨_, _, _⟩ <;> rfl

/-- `Fintype` instance on `Semigroup.BrandtSemigroup G I` for finite `G` and `I`. -/
instance instFintypeBrandt [Fintype G] [Fintype I] : Fintype (Semigroup.BrandtSemigroup G I) :=
  Fintype.ofEquiv (Option (I × G × I)) (brandtEquivOption G I).symm

/-- Exact cardinality formula `|B^0(G, I)| = |I| * |G| * |I| + 1`. -/
theorem card_brandt [Fintype G] [Fintype I] :
    Fintype.card (Semigroup.BrandtSemigroup G I) =
      Fintype.card I * Fintype.card G * Fintype.card I + 1 := by
  rw [Fintype.card_congr (brandtEquivOption G I), Fintype.card_option, Fintype.card_prod,
    Fintype.card_prod, Nat.mul_assoc]

/-- Over a subsingleton group `G`, `Semigroup.BrandtSemigroup G I` is combinatorial. -/
theorem isCombinatorial_brandt [Group G] [Subsingleton G] (I : Type*) :
    Semigroup.IsCombinatorial (Semigroup.BrandtSemigroup G I) := by
  rw [Semigroup.isCombinatorial_iff]; intro a b hab
  cases a with
  | zero => exact (Semigroup.BrandtSemigroup.greenH_zero_iff.mp hab.symm).symm
  | mk i g j =>
    cases b with
    | zero => exact Semigroup.BrandtSemigroup.greenH_zero_iff.mp hab
    | mk i' g' j' =>
      obtain ⟨rfl, rfl⟩ := Semigroup.BrandtSemigroup.greenH_mk_iff.mp hab
      exact congrArg (fun u ↦ Semigroup.BrandtSemigroup.mk i u j) (Subsingleton.elim g g')

/-- In any Brandt semigroup over a group `G`, `NaturalLE x y ↔ x = 0 ∨ x = y`. -/
theorem naturalLE_brandt_iff [Group G] {x y : Semigroup.BrandtSemigroup G I} :
    InverseSemigroup.NaturalLE x y ↔ x = 0 ∨ x = y := by
  rw [naturalLE_iff_mul_star_mul_eq]
  cases x with
  | zero =>
    rw [← Semigroup.BrandtSemigroup.zero_def]
    simp only [Semigroup.BrandtSemigroup.star_zero, MulZeroClass.zero_mul, true_or]
  | mk i g j =>
    rw [Semigroup.BrandtSemigroup.mul_star_self]
    simp only [Semigroup.BrandtSemigroup.mk_ne_zero, false_or]
    cases y with
    | zero =>
      rw [← Semigroup.BrandtSemigroup.zero_def, MulZeroClass.mul_zero]
      simp only [Semigroup.BrandtSemigroup.zero_ne_mk, Semigroup.BrandtSemigroup.mk_ne_zero]
    | mk i' g' j' =>
      rw [Semigroup.BrandtSemigroup.idem_def]
      by_cases hij : i = i'
      · subst hij; rw [Semigroup.BrandtSemigroup.mk_mul_mk_same, one_mul]; exact eq_comm
      · rw [Semigroup.BrandtSemigroup.mk_mul_mk_of_ne hij]
        exact ⟨fun h ↦ False.elim (Semigroup.BrandtSemigroup.zero_ne_mk i g j h),
          fun h ↦ False.elim (hij ((Semigroup.BrandtSemigroup.mk.injEq _ _ _ _ _ _).mp h).1)⟩

/-- Flat naturally semilattice-ordered inverse semigroup structure on `BrandtSemigroup G I`. -/
instance instNaturallySemilatticeOrderedBrandt [Group G] [DecidableEq G] [DecidableEq I] :
    NaturallySemilatticeOrdered (Semigroup.BrandtSemigroup G I) where
  glb x y := if x = y then x else 0
  glb_le_left x y := by
    rw [naturalLE_brandt_iff]; split_ifs with h <;> [exact Or.inr rfl; exact Or.inl rfl]
  glb_le_right x y := by
    rw [naturalLE_brandt_iff]; split_ifs with h <;> [exact Or.inr h; exact Or.inl rfl]
  le_glb hcx hcy := by
    rw [naturalLE_brandt_iff] at hcx hcy ⊢
    rcases hcx with rfl | rfl; · exact Or.inl rfl
    rcases hcy with rfl | rfl <;> simp

/-- Induced additively idempotent semiring structure on `Semigroup.BrandtSemigroup G I`. -/
noncomputable instance instAddIdempSemiringBrandt [Group G] [DecidableEq G] [DecidableEq I] :
    AddIdempSemiring (Semigroup.BrandtSemigroup G I) :=
  NaturallySemilatticeOrdered.toAddIdempSemiring (Semigroup.BrandtSemigroup G I)

/-- Addition in `Semigroup.BrandtSemigroup G I` is flat: `x + y = if x = y then x else 0`. -/
theorem brandt_add_eq [Group G] [DecidableEq G] [DecidableEq I]
    (x y : Semigroup.BrandtSemigroup G I) : x + y = if x = y then x else 0 := rfl

/-- When `I` is nonempty, `Semigroup.BrandtSemigroup G I` is a flat semiring. -/
instance instIsFlatSemiringBrandt [Group G] [DecidableEq G] [DecidableEq I] [Nonempty I] :
    IsFlatSemiring (Semigroup.BrandtSemigroup G I) where
  nontrivial := inferInstance
  exists_zero := ⟨0, fun a ↦ ⟨zero_mul a, mul_zero a⟩, fun a b hab ↦ by
    rw [brandt_add_eq, ite_eq_right hab]⟩

/-- The `AddIdempSemiring.flatZero` of `Semigroup.BrandtSemigroup G I` is `0`. -/
@[simp, grind =] theorem flatZero_brandt [Group G] [DecidableEq G] [DecidableEq I] [Nonempty I] :
    AddIdempSemiring.flatZero (Semigroup.BrandtSemigroup G I) = 0 :=
  (AddIdempSemiring.eq_flatZero_of_mul_absorbing (z := (0 : Semigroup.BrandtSemigroup G I))
    zero_mul).symm

end GeneralBrandtSemiring

/-- The 5-element Brandt semiring $B_2 = \mathcal{B}^0(\{1\}, \{0, 1\})$ on `PUnit` and `Fin 2`. -/
abbrev B2Semiring : Type := Semigroup.BrandtSemigroup PUnit (Fin 2)
/-- `B2Semiring` has exactly `5` elements. -/
theorem card_b2Semiring : Fintype.card B2Semiring = 5 := by rw [card_brandt]; decide
/-- `B2Semiring` is a combinatorial semigroup. -/
theorem isCombinatorial_b2Semiring : Semigroup.IsCombinatorial B2Semiring :=
  isCombinatorial_brandt (Fin 2)
/-- `B2Semiring` has no left multiplicative identity element. -/
theorem not_exists_left_id_b2Semiring : ¬ ∃ e : B2Semiring, ∀ x : B2Semiring, e * x = x :=
  Semigroup.BrandtSemigroup.not_exists_left_id
/-- Matrix unit $e_{i, j} \in B_2$ for indices $i, j \in \mathrm{Fin}\,2$. -/
def b2Unit (i j : Fin 2) : B2Semiring := .mk i () j
theorem b2Unit_def (i j : Fin 2) : b2Unit i j = .mk i () j := rfl
/-- The matrix unit $e_{11} \in B_2$ (indexed at `(0, 0)`). -/
def e11 : B2Semiring := b2Unit 0 0
/-- The matrix unit $e_{12} \in B_2$ (indexed at `(0, 1)`). -/
def e12 : B2Semiring := b2Unit 0 1
/-- The matrix unit $e_{21} \in B_2$ (indexed at `(1, 0)`). -/
def e21 : B2Semiring := b2Unit 1 0
/-- The matrix unit $e_{22} \in B_2$ (indexed at `(1, 1)`). -/
def e22 : B2Semiring := b2Unit 1 1
@[simp] theorem b2Unit_ne_zero (i j : Fin 2) : b2Unit i j ≠ 0 :=
  Semigroup.BrandtSemigroup.mk_ne_zero i () j
@[simp] theorem zero_ne_b2Unit (i j : Fin 2) : (0 : B2Semiring) ≠ b2Unit i j :=
  Semigroup.BrandtSemigroup.zero_ne_mk i () j
@[simp, grind =] theorem b2Unit_inj {i₁ j₁ i₂ j₂ : Fin 2} :
    b2Unit i₁ j₁ = b2Unit i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ := by simp [b2Unit_def]
/-- Every element of `B2Semiring` is either `0` or `b2Unit i j`. -/
theorem eq_zero_or_exists_b2Unit (x : B2Semiring) : x = 0 ∨ ∃ i j : Fin 2, x = b2Unit i j := by
  cases x with | zero => exact Or.inl rfl | mk i u j => cases u; exact Or.inr ⟨i, j, rfl⟩
/-- Explicit 5-element enumeration `(Finset.univ : Finset B2Semiring) = {0, e11, e12, e21, e22}`. -/
theorem univ_b2Semiring : (Finset.univ : Finset B2Semiring) = {0, e11, e12, e21, e22} := by
  ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  rcases eq_zero_or_exists_b2Unit x with rfl | ⟨i, j, rfl⟩
  · exact Or.inl rfl
  · fin_cases i <;> fin_cases j <;> simp [e11, e12, e21, e22]

/-- Guarded row-index accessor $a[1] \in \mathrm{Fin}\,2$ for a nonzero element $a \in B_2$. -/
def b2Row (a : B2Semiring) (ha : a ≠ 0) : Fin 2 :=
  match a with | .zero => False.elim (ha rfl) | .mk i _ _ => i
/-- Guarded column-index accessor $a[2] \in \mathrm{Fin}\,2$ for a nonzero element $a \in B_2$. -/
def b2Col (a : B2Semiring) (ha : a ≠ 0) : Fin 2 :=
  match a with | .zero => False.elim (ha rfl) | .mk _ _ j => j
@[simp, grind =] theorem b2Row_b2Unit (i j : Fin 2) (h : b2Unit i j ≠ 0 := b2Unit_ne_zero i j) :
    b2Row (b2Unit i j) h = i := rfl
@[simp, grind =] theorem b2Col_b2Unit (i j : Fin 2) (h : b2Unit i j ≠ 0 := b2Unit_ne_zero i j) :
    b2Col (b2Unit i j) h = j := rfl
/-- Every nonzero element $a \in B_2$ equals $e_{a[1], a[2]}$. -/
@[simp, grind =] theorem b2Unit_b2Row_b2Col {a : B2Semiring} (ha : a ≠ 0) :
    b2Unit (b2Row a ha) (b2Col a ha) = a := by
  cases a with | zero => exact False.elim (ha rfl) | mk i u j => cases u; rfl
/-- Two nonzero elements of `B2Semiring` are equal iff their row and column indices match. -/
theorem eq_of_b2Row_eq_of_b2Col_eq {a b : B2Semiring} (ha : a ≠ 0) (hb : b ≠ 0)
    (hrow : b2Row a ha = b2Row b hb) (hcol : b2Col a ha = b2Col b hb) : a = b := by
  rw [← b2Unit_b2Row_b2Col ha, ← b2Unit_b2Row_b2Col hb, hrow, hcol]
/-- Addition rule in $B_2$: $x + y = x$ if $x = y$, and $0$ otherwise. -/
theorem b2_add_eq (x y : B2Semiring) : x + y = if x = y then x else 0 := rfl
@[simp, grind =] theorem b2_zero_add (x : B2Semiring) : (0 : B2Semiring) + x = 0 := by
  simpa only [flatZero_brandt] using AddIdempSemiring.flatZero_add x
@[simp, grind =] theorem b2_add_zero (x : B2Semiring) : x + (0 : B2Semiring) = 0 := by
  simpa only [flatZero_brandt] using AddIdempSemiring.add_flatZero x
/-- Product of two matrix units in $B_2$: $e_{i j} e_{k \ell} = e_{i \ell}$ if $j = k$, else $0$. -/
theorem b2Unit_mul_b2Unit (i j k l : Fin 2) :
    b2Unit i j * b2Unit k l = if j = k then b2Unit i l else 0 := by
  rw [b2Unit_def, b2Unit_def, Semigroup.BrandtSemigroup.mk_mul_mk]; split_ifs <;> rfl
@[simp, grind =] theorem b2Unit_mul_b2Unit_same (i j l : Fin 2) :
    b2Unit i j * b2Unit j l = b2Unit i l := Semigroup.BrandtSemigroup.mk_mul_mk_same i j l () ()
@[simp] theorem b2Unit_mul_b2Unit_of_ne {i j k l : Fin 2} (hjk : j ≠ k) :
    b2Unit i j * b2Unit k l = 0 := Semigroup.BrandtSemigroup.mk_mul_mk_of_ne hjk

/-- Multiplication rule in $B_2$ in terms of $x[1], x[2], y[1], y[2]$. -/
theorem b2_mul_eq (x y : B2Semiring) :
    x * y = if hx : x ≠ 0 then if hy : y ≠ 0 then
      if b2Col x hx = b2Row y hy then b2Unit (b2Row x hx) (b2Col y hy) else 0 else 0 else 0 := by
  split_ifs with hx hy hcr
  · conv_lhs => rw [← b2Unit_b2Row_b2Col hx, ← b2Unit_b2Row_b2Col hy]
    rw [hcr, b2Unit_mul_b2Unit_same]
  · conv_lhs => rw [← b2Unit_b2Row_b2Col hx, ← b2Unit_b2Row_b2Col hy]
    exact b2Unit_mul_b2Unit_of_ne hcr
  · push Not at hy; rw [hy, mul_zero]
  · push Not at hx; rw [hx, zero_mul]

/-- `x * y ≠ 0` in `B2Semiring` iff `x ≠ 0`, `y ≠ 0`, and `b2Col x = b2Row y`. -/
theorem b2_mul_ne_zero_iff {x y : B2Semiring} :
    x * y ≠ 0 ↔ ∃ (hx : x ≠ 0) (hy : y ≠ 0), b2Col x hx = b2Row y hy := by
  cases x with
  | zero => simp [← Semigroup.BrandtSemigroup.zero_def]
  | mk i u j =>
    cases u; cases y with
    | zero => simp [← Semigroup.BrandtSemigroup.zero_def]
    | mk k v l =>
      cases v; rw [Semigroup.BrandtSemigroup.mk_mul_mk_ne_zero_iff]
      exact ⟨fun h ↦ ⟨Semigroup.BrandtSemigroup.mk_ne_zero _ _ _,
        Semigroup.BrandtSemigroup.mk_ne_zero _ _ _, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
private lemma b2Row_congr {a b : B2Semiring} (ha : a ≠ 0) (hb : b ≠ 0) (h : a = b) :
    b2Row a ha = b2Row b hb := by subst h; rfl
private lemma b2Col_congr {a b : B2Semiring} (ha : a ≠ 0) (hb : b ≠ 0) (h : a = b) :
    b2Col a ha = b2Col b hb := by subst h; rfl
private lemma b2_mul_eq_b2Unit_of_ne_zero {x y : B2Semiring} (hxy : x * y ≠ 0) :
    x * y = b2Unit (b2Row x (b2_mul_ne_zero_iff.mp hxy).1)
      (b2Col y (b2_mul_ne_zero_iff.mp hxy).2.1) := by
  obtain ⟨hx, hy, hcol⟩ := b2_mul_ne_zero_iff.mp hxy
  rw [b2_mul_eq]; simp [hx, hy, hcol]
/-- Row index of a nonzero product in `B2Semiring`. -/
theorem b2Row_mul {x y : B2Semiring} (hxy : x * y ≠ 0) :
    b2Row (x * y) hxy = b2Row x (b2_mul_ne_zero_iff.mp hxy).1 := by
  exact (b2Row_congr hxy (b2Unit_ne_zero _ _) (b2_mul_eq_b2Unit_of_ne_zero hxy)).trans
    (b2Row_b2Unit _ _)
/-- Column index of a nonzero product in `B2Semiring`. -/
theorem b2Col_mul {x y : B2Semiring} (hxy : x * y ≠ 0) :
    b2Col (x * y) hxy = b2Col y (b2_mul_ne_zero_iff.mp hxy).2.1 := by
  exact (b2Col_congr hxy (b2Unit_ne_zero _ _) (b2_mul_eq_b2Unit_of_ne_zero hxy)).trans
    (b2Col_b2Unit _ _)

/-- Periodicity semigroup identity $x^2 = x^3$ in $B_2$. -/
theorem b2_mul_sq_eq_cube (x : B2Semiring) : x * x = x * x * x := by
  rcases eq_zero_or_exists_b2Unit x with rfl | ⟨i, j, rfl⟩; · simp
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij]
/-- Shortening semigroup identity $x y x y x = x y x$ in $B_2$. -/
theorem b2_shortening (x y : B2Semiring) : x * y * x * y * x = x * y * x := by
  rcases eq_zero_or_exists_b2Unit x with rfl | ⟨i, j, rfl⟩; · simp
  rcases eq_zero_or_exists_b2Unit y with rfl | ⟨k, l, rfl⟩; · simp
  by_cases hjk : j = k <;> by_cases hli : l = i
  · subst hjk hli; simp
  · subst hjk; simp [hli]
  · simp [hjk]
  · simp [hjk]
/-- Commutativity of squares $x^2 y^2 = y^2 x^2$ in $B_2$. -/
theorem b2_sq_comm (x y : B2Semiring) : (x * x) * (y * y) = (y * y) * (x * x) := by
  have hsq (z : B2Semiring) : IsIdempotentElem (z * z) := by
    rcases eq_zero_or_exists_b2Unit z with rfl | ⟨i, j, rfl⟩; · exact zero_mul 0
    by_cases hij : j = i
    · subst hij; simp [IsIdempotentElem]
    · simp [hij, IsIdempotentElem]
  exact InverseSemigroup.comm_of_idempotent (hsq x) (hsq y)

/-- Embedding map `B2Semiring → RookMonoid 2`: `0 ↦ 0` and `mk i () j ↦ ⟨PEquiv.single i j⟩`. -/
def b2ToRook2Fun : B2Semiring → RookMonoid 2
  | .zero => 0 | .mk i _ j => ⟨PEquiv.single i j⟩
@[simp, grind =] theorem b2ToRook2Fun_zero : b2ToRook2Fun 0 = 0 := rfl
@[simp, grind =] theorem b2ToRook2Fun_b2Unit (i j : Fin 2) :
    b2ToRook2Fun (b2Unit i j) = ⟨PEquiv.single i j⟩ := rfl

/-- `b2ToRook2Fun` is injective. -/
theorem b2ToRook2Fun_injective : Function.Injective b2ToRook2Fun := by
  intro a b hab
  rcases eq_zero_or_exists_b2Unit a with rfl | ⟨i₁, j₁, rfl⟩ <;>
    rcases eq_zero_or_exists_b2Unit b with rfl | ⟨i₂, j₂, rfl⟩
  · rfl
  · have h := congrArg (fun φ : RookMonoid 2 ↦ φ.toPEquiv i₂) hab; simp at h
  · have h := congrArg (fun φ : RookMonoid 2 ↦ φ.toPEquiv i₁) hab; simp at h
  · have h1 := congrArg (fun φ : RookMonoid 2 ↦ φ.toPEquiv i₁) hab
    simp only [b2ToRook2Fun_b2Unit, PEquiv.single_apply] at h1
    by_cases hi : i₁ = i₂
    · subst hi; rw [PEquiv.single_apply, Option.some.injEq] at h1; subst h1; rfl
    · rw [PEquiv.single_apply_of_ne (Ne.symm hi)] at h1; cases h1

@[simp, grind =] theorem b2ToRook2Fun_star (x : B2Semiring) :
    b2ToRook2Fun (star x) = star (b2ToRook2Fun x) := by
  rcases eq_zero_or_exists_b2Unit x with rfl | ⟨i, j, rfl⟩
  · exact SymmetricInverseMonoid.ext rfl
  · exact SymmetricInverseMonoid.ext (PEquiv.symm_single i j).symm

@[simp, grind =] theorem b2ToRook2Fun_mul (x y : B2Semiring) :
    b2ToRook2Fun (x * y) = b2ToRook2Fun x * b2ToRook2Fun y := by
  rcases eq_zero_or_exists_b2Unit x with rfl | ⟨i, j, rfl⟩; · simp
  rcases eq_zero_or_exists_b2Unit y with rfl | ⟨k, l, rfl⟩; · simp
  by_cases hjk : j = k
  · subst hjk; rw [b2Unit_mul_b2Unit_same]
    exact SymmetricInverseMonoid.ext (PEquiv.single_trans_single i j l).symm
  · rw [b2Unit_mul_b2Unit_of_ne hjk, b2ToRook2Fun_zero]
    exact SymmetricInverseMonoid.ext (PEquiv.single_trans_single_of_ne hjk i l).symm

@[simp, grind =] theorem b2ToRook2Fun_add (x y : B2Semiring) :
    b2ToRook2Fun (x + y) = b2ToRook2Fun x + b2ToRook2Fun y := by
  by_cases hxy : x = y
  · subst hxy; rw [AddIdempSemiring.add_self, AddIdempSemiring.add_self]
  · rw [b2_add_eq, ite_eq_right hxy, b2ToRook2Fun_zero]
    refine (SymmetricInverseMonoid.ext_mem_iff fun i j ↦ ?_).symm
    rw [mem_toPEquiv_add_rookMonoid_iff, toPEquiv_zero_rookMonoid, PEquiv.bot_apply]
    rcases eq_zero_or_exists_b2Unit x with rfl | ⟨i₁, j₁, rfl⟩
    · simp
    · rcases eq_zero_or_exists_b2Unit y with rfl | ⟨i₂, j₂, rfl⟩
      · simp
      · simp only [b2ToRook2Fun_b2Unit, PEquiv.mem_single_iff]
        exact ⟨fun ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ ↦ False.elim (hxy rfl), fun h ↦ by cases h⟩

/-- Canonical `addIdempSemiring`-embedding of `B2Semiring` into `RookMonoid 2`. -/
def b2ToRook2 : B2Semiring ↪[addIdempSemiring] RookMonoid 2 where
  toFun := b2ToRook2Fun
  inj' := b2ToRook2Fun_injective
  map_fun' f _ := by cases f <;> [exact b2ToRook2Fun_add _ _; exact b2ToRook2Fun_mul _ _]
  map_rel' r _ := r.elim
@[simp, grind =] theorem b2ToRook2_apply (x : B2Semiring) : b2ToRook2 x = b2ToRook2Fun x := rfl

/-- `φ : RookMonoid 2` lies in `Set.range b2ToRook2` iff `φ.dom.Subsingleton`. -/
theorem mem_range_b2ToRook2_iff {φ : RookMonoid 2} :
    φ ∈ Set.range b2ToRook2 ↔ φ.dom.Subsingleton := by
  constructor
  · rintro ⟨x, rfl⟩ i₁ hi₁ i₂ hi₂
    rcases eq_zero_or_exists_b2Unit x with rfl | ⟨i, j, rfl⟩
    · obtain ⟨_, hy⟩ := SymmetricInverseMonoid.mem_dom_iff.mp hi₁; cases hy
    · obtain ⟨y₁, hy₁⟩ := SymmetricInverseMonoid.mem_dom_iff.mp hi₁
      obtain ⟨y₂, hy₂⟩ := SymmetricInverseMonoid.mem_dom_iff.mp hi₂
      rw [b2ToRook2_apply, b2ToRook2Fun_b2Unit, PEquiv.mem_single_iff] at hy₁ hy₂
      exact hy₁.1.trans hy₂.1.symm
  · intro hsub
    by_cases hne : ∃ i : Fin 2, i ∈ φ.dom
    · obtain ⟨i, hi⟩ := hne; obtain ⟨j, hj⟩ := SymmetricInverseMonoid.mem_dom_iff.mp hi
      refine ⟨b2Unit i j, SymmetricInverseMonoid.ext_mem_iff fun r c ↦ ?_⟩
      rw [b2ToRook2_apply, b2ToRook2Fun_b2Unit, PEquiv.mem_single_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ hj, fun hrc ↦ ?_⟩
      have hri : r = i := hsub (SymmetricInverseMonoid.mem_dom_iff.mpr ⟨c, hrc⟩) hi
      subst hri; exact ⟨rfl, Option.some.inj (hrc.symm.trans hj)⟩
    · push Not at hne
      refine ⟨0, SymmetricInverseMonoid.ext_mem_iff fun r c ↦ ?_⟩
      rw [b2ToRook2_apply, b2ToRook2Fun_zero, toPEquiv_zero_rookMonoid, PEquiv.bot_apply]
      exact ⟨fun h ↦ (by cases h),
        fun hrc ↦ False.elim (hne r (SymmetricInverseMonoid.mem_dom_iff.mpr ⟨c, hrc⟩))⟩

/-- Membership predicate for $B_2^1 = B_2 \cup \{I_2\}$ inside `RookMonoid 2`. -/
def IsInB2Monoid (φ : RookMonoid 2) : Prop := φ = 1 ∨ φ.dom.Subsingleton
/-- The 6-element Brandt monoid $B_2^1 = B_2 \cup \{I_2\}$ inside `RookMonoid 2`. -/
abbrev B2Monoid : Type := {φ : RookMonoid 2 // IsInB2Monoid φ}
private lemma not_subsingleton_dom_one : ¬ ((1 : RookMonoid 2).dom).Subsingleton := fun h ↦
  Fin.zero_ne_one (h (by rw [SymmetricInverseMonoid.dom_one]; trivial)
    (by rw [SymmetricInverseMonoid.dom_one]; trivial))
private lemma b2ToRook2_ne_one (x : B2Semiring) : b2ToRook2 x ≠ 1 := fun h ↦
  not_subsingleton_dom_one (h ▸ mem_range_b2ToRook2_iff.mp ⟨x, rfl⟩)
/-- Explicit equivalence `B2Monoid ≃ Option B2Semiring` (`none` = $I_2$, `some` = `b2ToRook2`). -/
noncomputable def b2MonoidEquivOption : B2Monoid ≃ Option B2Semiring :=
  (Equiv.ofBijective
    (fun | none => (⟨1, Or.inl rfl⟩ : B2Monoid)
         | some x => ⟨b2ToRook2 x, Or.inr (mem_range_b2ToRook2_iff.mp ⟨x, rfl⟩)⟩)
    ⟨by rintro (_ | x) (_ | y) h
        · rfl
        · exact False.elim (b2ToRook2_ne_one y (congrArg Subtype.val h).symm)
        · exact False.elim (b2ToRook2_ne_one x (congrArg Subtype.val h))
        · exact congrArg some (b2ToRook2Fun_injective (congrArg Subtype.val h)),
     fun ⟨φ, hφ⟩ ↦ by
      rcases hφ with rfl | hsub
      · exact ⟨none, rfl⟩
      · obtain ⟨x, hx⟩ := mem_range_b2ToRook2_iff.mpr hsub; exact ⟨some x, Subtype.ext hx⟩⟩).symm
noncomputable instance instFintypeB2Monoid : Fintype B2Monoid :=
  Fintype.ofEquiv (Option B2Semiring) b2MonoidEquivOption.symm
/-- `B2Monoid` has exactly `6` elements. -/
theorem card_b2Monoid : Fintype.card B2Monoid = 6 := by
  rw [Fintype.card_congr b2MonoidEquivOption, Fintype.card_option, card_b2Semiring]

private lemma eq_one_or_swap_or_subsingleton_dom (φ : RookMonoid 2) :
    φ = SymmetricInverseMonoid.ofPerm (Equiv.swap 0 1) ∨ IsInB2Monoid φ := by
  by_cases hdom : φ.dom = Set.univ
  · obtain ⟨σ, rfl⟩ := SymmetricInverseMonoid.isUnit_iff_exists_ofPerm.mp
      (SymmetricInverseMonoid.isUnit_iff_dom_eq_univ.mpr hdom)
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    by_cases h0 : σ 0 = 0
    · right; left
      suffices hσ : σ = 1 by rw [hσ, SymmetricInverseMonoid.ofPerm_one]
      ext i; fin_cases i
      · exact congrArg Fin.val h0
      · have hne : (σ 1 : ℕ) ≠ 0 := fun hv ↦ (h0 ▸ σ.injective.ne h10) (Fin.ext hv)
        have hlt := (σ 1).isLt; change (σ 1 : ℕ) = 1; omega
    · left; congr 1
      have h01 : σ 0 = 1 := Fin.ext (by
        have hlt := (σ 0).isLt; have hne : (σ 0 : ℕ) ≠ 0 := fun hv ↦ h0 (Fin.ext hv); omega)
      ext i; fin_cases i
      · exact congrArg Fin.val h01
      · have hne : (σ 1 : ℕ) ≠ 1 := fun hv ↦ (h01 ▸ σ.injective.ne h10) (Fin.ext hv)
        have hlt := (σ 1).isLt; change (σ 1 : ℕ) = 0; omega
  · refine Or.inr (Or.inr fun i₁ hi₁ i₂ hi₂ ↦ ?_)
    by_contra hne; apply hdom; ext k; simp only [Set.mem_univ, iff_true]
    fin_cases i₁ <;> fin_cases i₂ <;>
      first | exact False.elim (hne rfl) | (fin_cases k <;> assumption)
private lemma swap_not_isInB2Monoid :
    ¬ IsInB2Monoid (SymmetricInverseMonoid.ofPerm (Equiv.swap (0 : Fin 2) 1)) := by
  rintro (h1 | hsub)
  · have h := congrArg (fun φ : RookMonoid 2 ↦ φ.toPEquiv 0) h1
    simp [SymmetricInverseMonoid.toPEquiv_ofPerm] at h
  · rw [SymmetricInverseMonoid.dom_ofPerm] at hsub; exact Fin.zero_ne_one (hsub trivial trivial)
/-- `RookMonoid 2` has `7` elements ($B_2^1$ together with `ofPerm (Equiv.swap 0 1)`). -/
theorem card_rookMonoid_two : Fintype.card (RookMonoid 2) = 7 := by
  let f : Option B2Monoid → RookMonoid 2
    | none => SymmetricInverseMonoid.ofPerm (Equiv.swap 0 1) | some a => a.1
  let e : Option B2Monoid ≃ RookMonoid 2 := Equiv.ofBijective f
    ⟨by rintro (_ | a) (_ | b) h
        · rfl
        · change SymmetricInverseMonoid.ofPerm (Equiv.swap 0 1) = b.1 at h
          exact False.elim (swap_not_isInB2Monoid (h.symm ▸ b.2))
        · change a.1 = SymmetricInverseMonoid.ofPerm (Equiv.swap 0 1) at h
          exact False.elim (swap_not_isInB2Monoid (h ▸ a.2))
        · exact congrArg some (Subtype.ext h),
     fun φ ↦ (eq_one_or_swap_or_subsingleton_dom φ).elim (fun h ↦ ⟨none, h.symm⟩)
      (fun hB ↦ ⟨some ⟨φ, hB⟩, rfl⟩)⟩
  rw [← Fintype.card_congr e, Fintype.card_option, card_b2Monoid]
/-- `RookMonoid 2` is not combinatorial ($1$ and `ofPerm (Equiv.swap 0 1)` are $\mathcal{H}$-related
distinct units). -/
theorem not_isCombinatorial_rookMonoid_two : ¬ Semigroup.IsCombinatorial (RookMonoid 2) := by
  rw [Semigroup.isCombinatorial_iff]; intro h
  let τ : RookMonoid 2 := SymmetricInverseMonoid.ofPerm (Equiv.swap 0 1)
  have hstar1 : star (1 : RookMonoid 2) = 1 := SymmetricInverseMonoid.ext rfl
  have hR : Semigroup.GreenR τ 1 := by
    rw [InverseSemigroup.greenR_iff_mul_star_eq,
      SymmetricInverseMonoid.mul_star_self_eq_partialId_dom,
      SymmetricInverseMonoid.mul_star_self_eq_partialId_dom,
      SymmetricInverseMonoid.dom_ofPerm, SymmetricInverseMonoid.dom_one]
  have hL : Semigroup.GreenL τ 1 := by
    rw [InverseSemigroup.greenL_iff_star_mul_eq,
      SymmetricInverseMonoid.star_mul_self_eq_partialId_ran,
      SymmetricInverseMonoid.star_mul_self_eq_partialId_ran,
      ← SymmetricInverseMonoid.dom_star, ← SymmetricInverseMonoid.dom_star,
      ← SymmetricInverseMonoid.ofPerm_inv, SymmetricInverseMonoid.dom_ofPerm,
      hstar1, SymmetricInverseMonoid.dom_one]
  exact swap_not_isInB2Monoid (Or.inl (h (Semigroup.greenH_iff.mpr ⟨hL, hR⟩)))

private lemma isInB2Monoid_mul {φ ψ : RookMonoid 2}
    (hφ : IsInB2Monoid φ) (_ : IsInB2Monoid ψ) : IsInB2Monoid (φ * ψ) := by
  rcases hφ with rfl | hφs; · rwa [one_mul]
  exact Or.inr (hφs.anti (SymmetricInverseMonoid.dom_mul_subset φ ψ))
private lemma isInB2Monoid_add {φ ψ : RookMonoid 2}
    (hφ : IsInB2Monoid φ) (hψ : IsInB2Monoid ψ) : IsInB2Monoid (φ + ψ) := by
  have hsub1 : (φ + ψ).dom ⊆ φ.dom := fun i hi ↦ by
    obtain ⟨j, hj⟩ := SymmetricInverseMonoid.mem_dom_iff.mp hi
    exact SymmetricInverseMonoid.mem_dom_iff.mpr ⟨j, (mem_toPEquiv_add_rookMonoid_iff.mp hj).1⟩
  rcases hφ with rfl | hφs
  · rcases hψ with rfl | hψs
    · rw [AddIdempSemiring.add_self]; exact Or.inl rfl
    · refine Or.inr (hψs.anti fun i hi ↦ ?_)
      obtain ⟨j, hj⟩ := SymmetricInverseMonoid.mem_dom_iff.mp hi
      exact SymmetricInverseMonoid.mem_dom_iff.mpr ⟨j, (mem_toPEquiv_add_rookMonoid_iff.mp hj).2⟩
  · exact Or.inr (hφs.anti hsub1)
private lemma isInB2Monoid_star {φ : RookMonoid 2} (hφ : IsInB2Monoid φ) :
    IsInB2Monoid (star φ) := by
  rcases hφ with rfl | hφs; · exact Or.inl (SymmetricInverseMonoid.ext rfl)
  refine Or.inr fun y₁ hy₁ y₂ hy₂ ↦ ?_
  rw [SymmetricInverseMonoid.dom_star] at hy₁ hy₂
  obtain ⟨x₁, hx₁⟩ := SymmetricInverseMonoid.mem_ran_iff.mp hy₁
  obtain ⟨x₂, hx₂⟩ := SymmetricInverseMonoid.mem_ran_iff.mp hy₂
  have hx : x₁ = x₂ := hφs (SymmetricInverseMonoid.mem_dom_iff.mpr ⟨y₁, hx₁⟩)
    (SymmetricInverseMonoid.mem_dom_iff.mpr ⟨y₂, hx₂⟩)
  subst hx; exact Option.some.inj (hx₁.symm.trans hx₂)
instance instInverseSemigroupB2Monoid : InverseSemigroup B2Monoid where
  mul a b := ⟨a.1 * b.1, by exact isInB2Monoid_mul a.2 b.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  star a := ⟨star a.1, by exact isInB2Monoid_star a.2⟩
  star_involutive a := Subtype.ext (star_star a.1)
  star_mul a b := Subtype.ext (star_mul a.1 b.1)
  mul_star_mul_self a := Subtype.ext (InverseSemigroup.mul_star_mul_self a.1)
  comm_of_idempotent he hf := Subtype.ext
    (InverseSemigroup.comm_of_idempotent (congrArg Subtype.val he) (congrArg Subtype.val hf))
instance instMonoidWithZeroB2Monoid : MonoidWithZero B2Monoid where
  __ := instInverseSemigroupB2Monoid.toSemigroup
  one := ⟨1, Or.inl rfl⟩
  zero := ⟨0, by
    refine Or.inr fun _ hx ↦ ?_
    obtain ⟨_, hy⟩ := SymmetricInverseMonoid.mem_dom_iff.mp hx; cases hy⟩
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  zero_mul a := Subtype.ext (zero_mul a.1)
  mul_zero a := Subtype.ext (mul_zero a.1)
instance instNaturallySemilatticeOrderedB2Monoid : NaturallySemilatticeOrdered B2Monoid where
  glb a b := ⟨a.1 + b.1, by exact isInB2Monoid_add a.2 b.2⟩
  glb_le_left a b := InverseSemigroup.naturalLE_iff.mpr <| Subtype.ext
    (InverseSemigroup.naturalLE_iff.mp (NaturallySemilatticeOrdered.glb_le_left a.1 b.1))
  glb_le_right a b := InverseSemigroup.naturalLE_iff.mpr <| Subtype.ext
    (InverseSemigroup.naturalLE_iff.mp (NaturallySemilatticeOrdered.glb_le_right a.1 b.1))
  le_glb hca hcb := InverseSemigroup.naturalLE_iff.mpr <| Subtype.ext <|
    InverseSemigroup.naturalLE_iff.mp (NaturallySemilatticeOrdered.le_glb
      (InverseSemigroup.naturalLE_iff.mpr (congrArg Subtype.val hca))
      (InverseSemigroup.naturalLE_iff.mpr (congrArg Subtype.val hcb)))

instance instAddIdempSemiringB2Monoid : AddIdempSemiring B2Monoid :=
  NaturallySemilatticeOrdered.toAddIdempSemiring B2Monoid

/-- Subsemiring embedding of `B2Monoid` into `RookMonoid 2`. -/
def b2MonoidToRook2 : B2Monoid ↪[addIdempSemiring] RookMonoid 2 where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_fun' f _ := by cases f <;> rfl
  map_rel' r _ := r.elim

/-- `B2Monoid` ($B_2^1$) is combinatorial (every $\mathcal{H}$-class is a singleton). -/
theorem isCombinatorial_b2Monoid : Semigroup.IsCombinatorial B2Monoid := by
  rw [Semigroup.isCombinatorial_iff]; intro a b hab
  have hR : a.1 * star a.1 = b.1 * star b.1 :=
    congrArg Subtype.val (InverseSemigroup.greenR_iff_mul_star_eq.mp hab.2)
  have hL : star a.1 * a.1 = star b.1 * b.1 :=
    congrArg Subtype.val (InverseSemigroup.greenL_iff_star_mul_eq.mp hab.1)
  have hdom : a.1.dom = b.1.dom := by
    rw [SymmetricInverseMonoid.mul_star_self_eq_partialId_dom,
      SymmetricInverseMonoid.mul_star_self_eq_partialId_dom] at hR
    simpa only [SymmetricInverseMonoid.dom_partialId] using congrArg SymmetricInverseMonoid.dom hR
  rcases a.2 with ha1 | hasub
  · rcases b.2 with hb1 | hbsub
    · exact Subtype.ext (ha1.trans hb1.symm)
    · exact False.elim (not_subsingleton_dom_one (ha1 ▸ hdom ▸ hbsub))
  · obtain ⟨x, hx⟩ := mem_range_b2ToRook2_iff.mpr hasub
    obtain ⟨y, hy⟩ := mem_range_b2ToRook2_iff.mpr (hdom ▸ hasub)
    have hxy : x = y := isCombinatorial_b2Semiring <| Semigroup.greenH_iff.mpr
      ⟨InverseSemigroup.greenL_iff_star_mul_eq.mpr <| b2ToRook2Fun_injective <| by
          rw [b2ToRook2Fun_mul, b2ToRook2Fun_star, b2ToRook2Fun_mul, b2ToRook2Fun_star]
          simpa only [← hx, ← hy, b2ToRook2_apply] using hL,
       InverseSemigroup.greenR_iff_mul_star_eq.mpr <| b2ToRook2Fun_injective <| by
          rw [b2ToRook2Fun_mul, b2ToRook2Fun_star, b2ToRook2Fun_mul, b2ToRook2Fun_star]
          simpa only [← hx, ← hy, b2ToRook2_apply] using hR⟩
    exact Subtype.ext (hx.symm.trans (hxy ▸ hy))

/-- The 4-element subsemiring $B_0 = B_2 \setminus \{e_{21}\}$ inside `B2Semiring`. -/
abbrev B0Semiring : Type := {x : B2Semiring // x ≠ e21}

private lemma b0_add_mem {x y : B2Semiring} (hx : x ≠ e21) (_ : y ≠ e21) : x + y ≠ e21 := by
  rw [b2_add_eq]; split_ifs with h <;> [exact hx; exact zero_ne_b2Unit 1 0]
private lemma b0_mul_mem {x y : B2Semiring} (hx : x ≠ e21) (hy : y ≠ e21) : x * y ≠ e21 := by
  rcases eq_zero_or_exists_b2Unit x with rfl | ⟨i, j, rfl⟩; · simp [e21]
  rcases eq_zero_or_exists_b2Unit y with rfl | ⟨k, l, rfl⟩; · simp [e21]
  by_cases hjk : j = k
  · subst hjk; rw [b2Unit_mul_b2Unit_same, e21, ne_eq, b2Unit_inj]
    rintro ⟨rfl, rfl⟩; fin_cases j <;> [exact hx rfl; exact hy rfl]
  · rw [b2Unit_mul_b2Unit_of_ne hjk]; exact zero_ne_b2Unit 1 0

noncomputable instance instAddIdempSemiringB0Semiring : AddIdempSemiring B0Semiring where
  add a b := ⟨a.1 + b.1, by exact b0_add_mem a.2 b.2⟩
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  add_comm a b := Subtype.ext (add_comm a.1 b.1)
  add_self a := Subtype.ext (AddIdempSemiring.add_self a.1)
  mul a b := ⟨a.1 * b.1, by exact b0_mul_mem a.2 b.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  left_distrib a b c := Subtype.ext (Distrib.left_distrib a.1 b.1 c.1)
  right_distrib a b c := Subtype.ext (Distrib.right_distrib a.1 b.1 c.1)

/-- Canonical `addIdempSemiring`-embedding of `B0Semiring` into `B2Semiring`. -/
noncomputable def b0ToB2 : B0Semiring ↪[addIdempSemiring] B2Semiring where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_fun' f _ := by cases f <;> rfl
  map_rel' r _ := r.elim
/-- `B0Semiring` has exactly `4` elements. -/
theorem card_b0Semiring : Fintype.card B0Semiring = 4 := by
  rw [Fintype.card_subtype_compl, card_b2Semiring, Fintype.card_unique]

end BrandtAndB2

/-! ### 4. The Equational System $\Sigma$, Relative Derivability, and Soundness in $B_2$ -/

section EquationalSystemSigma

/-- Optional left multiplication of an `addIdempSemiring`-term by `ox`. -/
def optMulLeft {α : Type*} :
    Option (addIdempSemiring.Term α) → addIdempSemiring.Term α → addIdempSemiring.Term α
  | none, t => t | some u, t => AddIdempSemiring.mulTerm u t

/-- Optional right multiplication of an `addIdempSemiring`-term by `oz`. -/
def optMulRight {α : Type*} (t : addIdempSemiring.Term α) :
    Option (addIdempSemiring.Term α) → addIdempSemiring.Term α
  | none => t | some v => AddIdempSemiring.mulTerm t v

/-- Optional two-sided context `ox * y * oz` around a present center term `y`. -/
def optSandwich {α : Type*} (ox : Option (addIdempSemiring.Term α))
    (y : addIdempSemiring.Term α) (oz : Option (addIdempSemiring.Term α)) :
    addIdempSemiring.Term α := optMulRight (optMulLeft ox y) oz

/-- Optional variable term `if b then some (.var a) else none`. -/
def boolVar {α : Type*} (b : Bool) (a : α) : Option (addIdempSemiring.Term α) :=
  if b then some (.var a) else none

@[simp, grind =] theorem optSandwich_none_none {α : Type*} (y : addIdempSemiring.Term α) :
    optSandwich none y none = y := rfl
@[simp, grind =] theorem optSandwich_some_none {α : Type*} (u y : addIdempSemiring.Term α) :
    optSandwich (some u) y none = AddIdempSemiring.mulTerm u y := rfl
@[simp, grind =] theorem optSandwich_none_some {α : Type*} (y v : addIdempSemiring.Term α) :
    optSandwich none y (some v) = AddIdempSemiring.mulTerm y v := rfl
@[simp, grind =] theorem optSandwich_some_some {α : Type*} (u y v : addIdempSemiring.Term α) :
    optSandwich (some u) y (some v) =
      AddIdempSemiring.mulTerm (AddIdempSemiring.mulTerm u y) v := rfl
@[simp, grind =] theorem subst_optSandwich {α β : Type*} (ox : Option (addIdempSemiring.Term α))
    (y : addIdempSemiring.Term α) (oz : Option (addIdempSemiring.Term α))
    (σ : α → addIdempSemiring.Term β) :
    (optSandwich ox y oz).subst σ =
      optSandwich (ox.map (·.subst σ)) (y.subst σ) (oz.map (·.subst σ)) := by
  cases ox <;> cases oz <;> simp

/-- Validity condition on optional flags `(bx1, bx2, bz1, bz2)` in the rook identity ensuring all
four products are nonempty constant-free terms. -/
def ValidRookFlags (bx1 bx2 bz1 bz2 : Bool) : Prop :=
  (bx1 = true ∧ bx2 = true) ∨ (bz1 = true ∧ bz2 = true)

instance instDecidableValidRookFlags (bx1 bx2 bz1 bz2 : Bool) :
    Decidable (ValidRookFlags bx1 bx2 bz1 bz2) :=
  inferInstanceAs (Decidable ((bx1 = true ∧ bx2 = true) ∨ (bz1 = true ∧ bz2 = true)))

/-- `ValidRookFlags` holds iff each of the four rook products has at least one present factor. -/
theorem validRookFlags_iff_four_nonempty {bx1 bx2 bz1 bz2 : Bool} :
    ValidRookFlags bx1 bx2 bz1 bz2 ↔
      (bx2 = true ∨ bz2 = true) ∧ (bx1 = true ∨ bz1 = true) ∧
      (bx1 = true ∨ bz2 = true) ∧ (bx2 = true ∨ bz1 = true) := by
  cases bx1 <;> cases bx2 <;> cases bz1 <;> cases bz2 <;> decide

/-- Concatenate two optional terms when at least one is `some`. -/
def optConcat {α : Type*} (ox oz : Option (addIdempSemiring.Term α))
    (h : ox.isSome = true ∨ oz.isSome = true) : addIdempSemiring.Term α :=
  match ox, oz, h with
  | some u, some v, _ => AddIdempSemiring.mulTerm u v
  | some u, none, _ => u | none, some v, _ => v
  | none, none, h => False.elim (by simp at h)

@[simp, grind =] theorem optConcat_some_some {α : Type*} (u v : addIdempSemiring.Term α)
    (h : (some u).isSome = true ∨ (some v).isSome = true := Or.inl rfl) :
    optConcat (some u) (some v) h = AddIdempSemiring.mulTerm u v := rfl
@[simp, grind =] theorem optConcat_some_none {α : Type*} (u : addIdempSemiring.Term α)
    (h : (some u).isSome = true ∨ (none : Option (addIdempSemiring.Term α)).isSome = true :=
      Or.inl rfl) : optConcat (some u) none h = u := rfl
@[simp, grind =] theorem optConcat_none_some {α : Type*} (v : addIdempSemiring.Term α)
    (h : (none : Option (addIdempSemiring.Term α)).isSome = true ∨ (some v).isSome = true :=
      Or.inr rfl) : optConcat none (some v) h = v := rfl
@[simp, grind =] theorem subst_optConcat {α β : Type*} (ox oz : Option (addIdempSemiring.Term α))
    (h : ox.isSome = true ∨ oz.isSome = true) (σ : α → addIdempSemiring.Term β) :
    (optConcat ox oz h).subst σ =
      optConcat (ox.map (·.subst σ)) (oz.map (·.subst σ)) (by simpa using h) := by
  rcases ox with _ | u <;> rcases oz with _ | v <;>
    [simp at h; rfl; rfl; exact AddIdempSemiring.subst_mulTerm u v σ]

private lemma isSome_boolVar {α : Type*} (b : Bool) (a : α) : (boolVar b a).isSome = b := by
  cases b <;> rfl

/-- Finitary rook equation $x_2 z_2 \le x_1 z_1 + x_1 z_2 + x_2 z_1$ over `Fin 4`. -/
def rookFinEq (bx1 bx2 bz1 bz2 : Bool) (h : ValidRookFlags bx1 bx2 bz1 bz2) :
    addIdempSemiring.FinEquation :=
  let h4 := validRookFlags_iff_four_nonempty.mp h
  let w22 := optConcat (boolVar bx2 1) (boolVar bz2 3) (by simpa [isSome_boolVar] using h4.1)
  let w11 := optConcat (boolVar bx1 0) (boolVar bz1 2) (by simpa [isSome_boolVar] using h4.2.1)
  let w12 := optConcat (boolVar bx1 0) (boolVar bz2 3) (by simpa [isSome_boolVar] using h4.2.2.1)
  let w21 := optConcat (boolVar bx2 1) (boolVar bz1 2) (by simpa [isSome_boolVar] using h4.2.2.2)
  ⟨4, AddIdempSemiring.absorbEq w22
    (AddIdempSemiring.addTerm (AddIdempSemiring.addTerm w11 w12) w21)⟩

/-- Finite set of all 7 well-formed finitary specializations of the rook identity. -/
def rookFinEquations : Finset addIdempSemiring.FinEquation :=
  (Finset.univ : Finset {p : Bool × Bool × Bool × Bool //
    ValidRookFlags p.1 p.2.1 p.2.2.1 p.2.2.2}).image
    fun p ↦ rookFinEq p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2

theorem rookFinEq_mem_rookFinEquations (bx1 bx2 bz1 bz2 : Bool)
    (h : ValidRookFlags bx1 bx2 bz1 bz2) : rookFinEq bx1 bx2 bz1 bz2 h ∈ rookFinEquations :=
  Finset.mem_image.mpr ⟨⟨(bx1, bx2, bz1, bz2), h⟩, Finset.mem_univ _, rfl⟩

/-- Finitary crossing equation $x_1 y z_2 \le x_1 y z_1 + x_2 y z_2$ over `Fin 5`. -/
def crossingFinEq (bx1 bx2 bz1 bz2 : Bool) : addIdempSemiring.FinEquation :=
  let lhs := optSandwich (boolVar bx1 0) (.var 2) (boolVar bz2 4)
  let r1  := optSandwich (boolVar bx1 0) (.var 2) (boolVar bz1 3)
  let r2  := optSandwich (boolVar bx2 1) (.var 2) (boolVar bz2 4)
  ⟨5, AddIdempSemiring.absorbEq lhs (AddIdempSemiring.addTerm r1 r2)⟩

/-- Finite set of all 16 finitary specializations of the crossing identity. -/
def crossingFinEquations : Finset addIdempSemiring.FinEquation :=
  (Finset.univ : Finset (Bool × Bool × Bool × Bool)).image
    fun p ↦ crossingFinEq p.1 p.2.1 p.2.2.1 p.2.2.2

theorem crossingFinEq_mem_crossingFinEquations (bx1 bx2 bz1 bz2 : Bool) :
    crossingFinEq bx1 bx2 bz1 bz2 ∈ crossingFinEquations :=
  Finset.mem_image.mpr ⟨(bx1, bx2, bz1, bz2), Finset.mem_univ _, rfl⟩

/-- The finite equational system $\Sigma$ consisting of the rook and crossing identities. -/
def sigmaAxioms : Finset addIdempSemiring.FinEquation := rookFinEquations ∪ crossingFinEquations
theorem sigmaAxioms_def : sigmaAxioms = rookFinEquations ∪ crossingFinEquations := rfl

/-- Full finite equational basis candidate `aiAxioms ∪ sigmaAxioms` in `addIdempSemiring`. -/
def b2BasisAxioms : Finset addIdempSemiring.FinEquation := AddIdempSemiring.aiAxioms ∪ sigmaAxioms
theorem b2BasisAxioms_def : b2BasisAxioms = AddIdempSemiring.aiAxioms ∪ sigmaAxioms := rfl

/-- Syntactic equational derivability $\mathbf{p} \approx_{\Sigma} \mathbf{q}$ from $\Sigma$
within the variety of additively idempotent semirings (`aiAxioms ∪ sigmaAxioms`). -/
def DerivesSigma {α : Type*} (p q : addIdempSemiring.Term α) : Prop :=
  Derives (b2BasisAxioms : Set addIdempSemiring.FinEquation) p q
theorem derivesSigma_def {α : Type*} (p q : addIdempSemiring.Term α) :
    DerivesSigma p q = Derives (b2BasisAxioms : Set addIdempSemiring.FinEquation) p q := rfl

/-- Syntactic inequality $\mathbf{p} \le_{\Sigma} \mathbf{q}$, defined as
$\mathbf{p} + \mathbf{q} \approx_{\Sigma} \mathbf{q}$. -/
def DerivesSigmaLE {α : Type*} (p q : addIdempSemiring.Term α) : Prop :=
  DerivesSigma (AddIdempSemiring.addTerm p q) q
theorem derivesSigmaLE_def {α : Type*} (p q : addIdempSemiring.Term α) :
    DerivesSigmaLE p q = DerivesSigma (AddIdempSemiring.addTerm p q) q := rfl

namespace DerivesSigma
variable {α : Type*}
@[refl] theorem refl (p : addIdempSemiring.Term α) : DerivesSigma p p := Derives.refl p
@[symm] theorem symm {p q : addIdempSemiring.Term α} (h : DerivesSigma p q) :
    DerivesSigma q p := Derives.symm h
theorem trans {p q r : addIdempSemiring.Term α} (h₁ : DerivesSigma p q)
    (h₂ : DerivesSigma q r) : DerivesSigma p r := Derives.trans h₁ h₂
theorem add {p₁ p₂ q₁ q₂ : addIdempSemiring.Term α}
    (h₁ : DerivesSigma p₁ q₁) (h₂ : DerivesSigma p₂ q₂) :
    DerivesSigma (AddIdempSemiring.addTerm p₁ p₂) (AddIdempSemiring.addTerm q₁ q₂) :=
  AddIdempSemiring.derives_addTerm h₁ h₂
theorem mul {p₁ p₂ q₁ q₂ : addIdempSemiring.Term α}
    (h₁ : DerivesSigma p₁ q₁) (h₂ : DerivesSigma p₂ q₂) :
    DerivesSigma (AddIdempSemiring.mulTerm p₁ p₂) (AddIdempSemiring.mulTerm q₁ q₂) :=
  AddIdempSemiring.derives_mulTerm h₁ h₂
theorem of_aiAxioms {p q : addIdempSemiring.Term α}
    (h : Derives (AddIdempSemiring.aiAxioms : Set addIdempSemiring.FinEquation) p q) :
    DerivesSigma p q :=
  h.mono (by rw [b2BasisAxioms_def, Finset.coe_union]; exact Set.subset_union_left)
theorem of_mem_sigmaAxioms {n : ℕ} {s t : addIdempSemiring.Term (Fin n)}
    (he : (⟨n, s, t⟩ : addIdempSemiring.FinEquation) ∈ sigmaAxioms)
    (σ : Fin n → addIdempSemiring.Term α) : DerivesSigma (s.subst σ) (t.subst σ) :=
  Derives.of_mem (Finset.mem_coe.mpr (Finset.mem_union_right _ he)) σ
theorem of_wordSupport_eq [DecidableEq α] {p q : addIdempSemiring.Term α}
    (h : p.wordSupport = q.wordSupport) : DerivesSigma p q :=
  of_aiAxioms (AddIdempSemiring.derives_aiAxioms_of_wordSupport_eq h)
theorem add_comm (p q : addIdempSemiring.Term α) :
    DerivesSigma (AddIdempSemiring.addTerm p q) (AddIdempSemiring.addTerm q p) := by
  simpa using of_aiAxioms (Derives.of_mem
    (Finset.mem_coe.mpr (AddIdempSemiring.mem_aiAxioms_of_axiom .addComm)) ![p, q])
theorem add_assoc (p q r : addIdempSemiring.Term α) :
    DerivesSigma (AddIdempSemiring.addTerm (AddIdempSemiring.addTerm p q) r)
      (AddIdempSemiring.addTerm p (AddIdempSemiring.addTerm q r)) := by
  simpa using of_aiAxioms (Derives.of_mem
    (Finset.mem_coe.mpr (AddIdempSemiring.mem_aiAxioms_of_axiom .addAssoc)) ![p, q, r])
theorem add_idem (p : addIdempSemiring.Term α) :
    DerivesSigma (AddIdempSemiring.addTerm p p) p := by
  simpa using of_aiAxioms (Derives.of_mem
    (Finset.mem_coe.mpr (AddIdempSemiring.mem_aiAxioms_of_axiom .addIdemp)) ![p])
end DerivesSigma

namespace DerivesSigmaLE
variable {α : Type*}
@[refl] theorem refl (p : addIdempSemiring.Term α) : DerivesSigmaLE p p := DerivesSigma.add_idem p
theorem of_derivesSigma {p q : addIdempSemiring.Term α} (h : DerivesSigma p q) :
    DerivesSigmaLE p q := (DerivesSigma.add h (.refl q)).trans (DerivesSigma.add_idem q)
theorem trans {p q r : addIdempSemiring.Term α}
    (hpq : DerivesSigmaLE p q) (hqr : DerivesSigmaLE q r) : DerivesSigmaLE p r :=
  ((DerivesSigma.add (.refl p) hqr.symm).trans (DerivesSigma.add_assoc p q r).symm).trans
    ((DerivesSigma.add hpq (.refl r)).trans hqr)
theorem antisymm {p q : addIdempSemiring.Term α}
    (hpq : DerivesSigmaLE p q) (hqp : DerivesSigmaLE q p) : DerivesSigma p q :=
  hqp.symm.trans ((DerivesSigma.add_comm q p).trans hpq)
theorem add_left (p q : addIdempSemiring.Term α) :
    DerivesSigmaLE p (AddIdempSemiring.addTerm p q) :=
  (DerivesSigma.add_assoc p p q).symm.trans (DerivesSigma.add (DerivesSigma.add_idem p) (.refl q))
theorem add_right (p q : addIdempSemiring.Term α) :
    DerivesSigmaLE q (AddIdempSemiring.addTerm p q) :=
  (DerivesSigma.add_comm q (AddIdempSemiring.addTerm p q)).trans <|
    (DerivesSigma.add_assoc p q q).trans (DerivesSigma.add (.refl p) (DerivesSigma.add_idem q))
/-- Combining inequalities under $\Sigma$: $p \le_{\Sigma} r \land q \le_{\Sigma} r \implies
p + q \le_{\Sigma} r$. -/
theorem add_lub {p q r : addIdempSemiring.Term α}
    (hp : DerivesSigmaLE p r) (hq : DerivesSigmaLE q r) :
    DerivesSigmaLE (AddIdempSemiring.addTerm p q) r :=
  (DerivesSigma.add_assoc p q r).trans ((DerivesSigma.add (.refl p) hq).trans hp)
theorem add_mono {p₁ p₂ q₁ q₂ : addIdempSemiring.Term α}
    (h₁ : DerivesSigmaLE p₁ q₁) (h₂ : DerivesSigmaLE p₂ q₂) :
    DerivesSigmaLE (AddIdempSemiring.addTerm p₁ p₂) (AddIdempSemiring.addTerm q₁ q₂) :=
  add_lub (h₁.trans (add_left q₁ q₂)) (h₂.trans (add_right q₁ q₂))
theorem mul_left (c : addIdempSemiring.Term α) {p q : addIdempSemiring.Term α}
    (h : DerivesSigmaLE p q) :
    DerivesSigmaLE (AddIdempSemiring.mulTerm c p) (AddIdempSemiring.mulTerm c q) := by
  have hd : DerivesSigma (AddIdempSemiring.mulTerm c (AddIdempSemiring.addTerm p q))
      (AddIdempSemiring.addTerm (AddIdempSemiring.mulTerm c p) (AddIdempSemiring.mulTerm c q)) := by
    simpa using DerivesSigma.of_aiAxioms (Derives.of_mem
      (Finset.mem_coe.mpr (AddIdempSemiring.mem_aiAxioms_of_axiom .leftDistrib)) ![c, p, q])
  exact hd.symm.trans (DerivesSigma.mul (.refl c) h)
theorem mul_right {p q : addIdempSemiring.Term α} (h : DerivesSigmaLE p q)
    (c : addIdempSemiring.Term α) :
    DerivesSigmaLE (AddIdempSemiring.mulTerm p c) (AddIdempSemiring.mulTerm q c) := by
  have hd : DerivesSigma (AddIdempSemiring.mulTerm (AddIdempSemiring.addTerm p q) c)
      (AddIdempSemiring.addTerm (AddIdempSemiring.mulTerm p c) (AddIdempSemiring.mulTerm q c)) := by
    simpa using DerivesSigma.of_aiAxioms (Derives.of_mem
      (Finset.mem_coe.mpr (AddIdempSemiring.mem_aiAxioms_of_axiom .rightDistrib)) ![p, q, c])
  exact hd.symm.trans (DerivesSigma.mul h (.refl c))
/-- Every word `w ∈ p.wordSupport` satisfies `w.toTerm ≤_Σ p`. -/
theorem of_mem_wordSupport [DecidableEq α] {w : FreeSemigroup α}
    {p : addIdempSemiring.Term α} (hw : w ∈ p.wordSupport) : DerivesSigmaLE w.toTerm p :=
  DerivesSigma.of_wordSupport_eq <| by
    rw [Term.wordSupport_addTerm, Term.wordSupport_toTerm, Finset.singleton_union,
      Finset.insert_eq_of_mem hw]
end DerivesSigmaLE

/-- Wordwise criterion for `DerivesSigma p q` from mutual `wordSupport` inequalities. -/
theorem DerivesSigma.of_forall_wordSupport {α : Type*} [DecidableEq α]
    {p q : addIdempSemiring.Term α}
    (hpq : ∀ w ∈ p.wordSupport, DerivesSigmaLE w.toTerm q)
    (hqp : ∀ w ∈ q.wordSupport, DerivesSigmaLE w.toTerm p) : DerivesSigma p q := by
  have hfin : ∀ (F : Finset (FreeSemigroup α)) (hF : F.Nonempty) (t : addIdempSemiring.Term α),
      (∀ w ∈ F, DerivesSigmaLE w.toTerm t) →
        ∃ u : addIdempSemiring.Term α, u.wordSupport = F ∧ DerivesSigmaLE u t := by
    intro F; induction F using Finset.induction_on with
    | empty => intro hF; exact False.elim (Finset.not_nonempty_empty hF)
    | @insert a G _ ih =>
      intro _ t hFG; have ha_le := hFG a (Finset.mem_insert_self a G)
      by_cases hG : G.Nonempty
      · obtain ⟨u, hu_s, hu_le⟩ := ih hG t fun w hw ↦ hFG w (Finset.mem_insert_of_mem hw)
        refine ⟨AddIdempSemiring.addTerm a.toTerm u, ?_, DerivesSigmaLE.add_lub ha_le hu_le⟩
        rw [Term.wordSupport_addTerm, Term.wordSupport_toTerm, hu_s, Finset.singleton_union]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hG, Finset.insert_empty]
        exact ⟨a.toTerm, Term.wordSupport_toTerm a, ha_le⟩
  obtain ⟨u₁, hu₁, hle₁⟩ := hfin p.wordSupport p.wordSupport_nonempty q hpq
  obtain ⟨u₂, hu₂, hle₂⟩ := hfin q.wordSupport q.wordSupport_nonempty p hqp
  exact DerivesSigmaLE.antisymm
    ((DerivesSigmaLE.of_derivesSigma (of_wordSupport_eq hu₁.symm)).trans hle₁)
    ((DerivesSigmaLE.of_derivesSigma (of_wordSupport_eq hu₂.symm)).trans hle₂)

private lemma boolVar_map_subst {α β : Type*} (o : Option (addIdempSemiring.Term β))
    (a : α) (σ : α → addIdempSemiring.Term β) (hσ : ∀ u, o = some u → σ a = u) :
    (boolVar o.isSome a).map (·.subst σ) = o := by
  rcases o with _ | u
  · rfl
  · simp [boolVar, hσ u rfl]

/-- Syntactic crossing derivation rule: $x_1 y z_2 \le_{\Sigma} x_1 y z_1 + x_2 y z_2$. -/
theorem derivesSigmaLE_crossing {α : Type*}
    (ox1 ox2 : Option (addIdempSemiring.Term α)) (y : addIdempSemiring.Term α)
    (oz1 oz2 : Option (addIdempSemiring.Term α)) :
    DerivesSigmaLE (optSandwich ox1 y oz2)
      (AddIdempSemiring.addTerm (optSandwich ox1 y oz1) (optSandwich ox2 y oz2)) := by
  rw [derivesSigmaLE_def]
  let σ : Fin 5 → addIdempSemiring.Term α := ![ox1.getD y, ox2.getD y, y, oz1.getD y, oz2.getD y]
  have hsub := DerivesSigma.of_mem_sigmaAxioms (Finset.mem_union_right _
    (crossingFinEq_mem_crossingFinEquations ox1.isSome ox2.isSome oz1.isSome oz2.isSome)) σ
  have hm (o : Option (addIdempSemiring.Term α)) (i : Fin 5) (hi : σ i = o.getD y) :
      (boolVar o.isSome i).map (·.subst σ) = o :=
    boolVar_map_subst o i σ fun u hu ↦ by subst hu; exact hi
  have hy : (Term.var (2 : Fin 5)).subst σ = y := rfl
  simpa only [crossingFinEq, AddIdempSemiring.absorbEq_def, AddIdempSemiring.subst_addTerm,
    subst_optSandwich, hm ox1 0 rfl, hm ox2 1 rfl, hm oz1 3 rfl, hm oz2 4 rfl, hy] using hsub

/-- Syntactic rook derivation rule under $\Sigma$:
$x_2 z_2 \le_{\Sigma} x_1 z_1 + x_1 z_2 + x_2 z_1$ under `ValidRookFlags`. -/
theorem derivesSigmaLE_rook {α : Type*}
    (ox1 ox2 oz1 oz2 : Option (addIdempSemiring.Term α))
    (h : ValidRookFlags ox1.isSome ox2.isSome oz1.isSome oz2.isSome) :
    let h4 := validRookFlags_iff_four_nonempty.mp h
    DerivesSigmaLE (optConcat ox2 oz2 h4.1)
      (AddIdempSemiring.addTerm
        (AddIdempSemiring.addTerm (optConcat ox1 oz1 h4.2.1) (optConcat ox1 oz2 h4.2.2.1))
        (optConcat ox2 oz1 h4.2.2.2)) := by
  intro h4; rw [derivesSigmaLE_def]
  obtain ⟨d, -⟩ : ∃ d : addIdempSemiring.Term α, True := by
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      { obtain ⟨d, _⟩ := Option.isSome_iff_exists.mp h1; exact ⟨d, trivial⟩ }
  let σ : Fin 4 → addIdempSemiring.Term α := ![ox1.getD d, ox2.getD d, oz1.getD d, oz2.getD d]
  have hsub := DerivesSigma.of_mem_sigmaAxioms (Finset.mem_union_left _
    (rookFinEq_mem_rookFinEquations ox1.isSome ox2.isSome oz1.isSome oz2.isSome h)) σ
  have hm (o : Option (addIdempSemiring.Term α)) (i : Fin 4) (hi : σ i = o.getD d) :
      (boolVar o.isSome i).map (·.subst σ) = o :=
    boolVar_map_subst o i σ fun u hu ↦ by subst hu; exact hi
  simpa only [rookFinEq, AddIdempSemiring.absorbEq_def, AddIdempSemiring.subst_addTerm,
    subst_optConcat, hm ox1 0 rfl, hm ox2 1 rfl, hm oz1 2 rfl, hm oz2 3 rfl] using hsub

private lemma realize_optConcat_boolVar {n : ℕ} (bx bz : Bool) (ix iz : Fin 4)
    (h : (boolVar bx ix).isSome = true ∨ (boolVar bz iz).isSome = true)
    (v : Fin 4 → RookMonoid n) :
    (optConcat (boolVar bx ix) (boolVar bz iz) h).realize v =
      (if bx then v ix else 1) * (if bz then v iz else 1) := by
  cases bx <;> cases bz <;> simp [boolVar] at h ⊢

/-- **Garvackii's Theorem (equational form)**: `RookMonoid n` satisfies `rookFinEquations`. -/
theorem satisfies_rookFinEquations_rookMonoid (n : ℕ) :
    ∀ e ∈ rookFinEquations, SatisfiesEquation (RookMonoid n) e.2.1 e.2.2 := by
  intro e he; rcases Finset.mem_image.mp he with ⟨⟨⟨bx1, bx2, bz1, bz2⟩, h⟩, _, rfl⟩
  dsimp only [rookFinEq]; rw [AddIdempSemiring.satisfiesEquation_absorbEq_iff]; intro v
  simpa only [AddIdempSemiring.realize_addTerm, realize_optConcat_boolVar] using
    rookMonoid_rook_natLE (if bx1 then v 0 else 1) (if bx2 then v 1 else 1)
      (if bz1 then v 2 else 1) (if bz2 then v 3 else 1)

/-- `B2Semiring` satisfies all finitary rook equations in `rookFinEquations`. -/
theorem satisfies_rookFinEquations_b2 :
    ∀ e ∈ rookFinEquations, SatisfiesEquation B2Semiring e.2.1 e.2.2 :=
  fun e he ↦ b2ToRook2.satisfiesEquation (satisfies_rookFinEquations_rookMonoid 2 e he)

private noncomputable def evalOptLeftB2 (b : Bool) (x a : B2Semiring) : B2Semiring :=
  if b then x * a else a
private noncomputable def evalOptRightB2 (a : B2Semiring) (b : Bool) (z : B2Semiring) :
    B2Semiring := if b then a * z else a

private lemma realize_optSandwich_b2 (bx bz : Bool) (ix iz : Fin 5) (v : Fin 5 → B2Semiring) :
    (optSandwich (boolVar bx ix) (.var 2) (boolVar bz iz)).realize v =
      evalOptRightB2 (evalOptLeftB2 bx (v ix) (v 2)) bz (v iz) := by
  cases bx <;> cases bz <;> simp [boolVar, evalOptLeftB2, evalOptRightB2]

private lemma evalOptLeftB2_ne_zero {b : Bool} {x y : B2Semiring} (h : evalOptLeftB2 b x y ≠ 0) :
    ∃ hy : y ≠ 0, b2Col (evalOptLeftB2 b x y) h = b2Col y hy := by
  cases b; · exact ⟨h, rfl⟩
  change x * y ≠ 0 at h; exact ⟨(b2_mul_ne_zero_iff.mp h).2.1, b2Col_mul h⟩

private lemma evalOptRightB2_ne_zero {a : B2Semiring} {b : Bool} {z : B2Semiring}
    (h : evalOptRightB2 a b z ≠ 0) : ∃ ha : a ≠ 0, b2Row (evalOptRightB2 a b z) h = b2Row a ha := by
  cases b; · exact ⟨h, rfl⟩
  change a * z ≠ 0 at h; exact ⟨(b2_mul_ne_zero_iff.mp h).1, b2Row_mul h⟩

/-- `B2Semiring` satisfies all 16 finitary crossing equations in `crossingFinEquations`. -/
theorem satisfies_crossingFinEquations_b2 :
    ∀ e ∈ crossingFinEquations, SatisfiesEquation B2Semiring e.2.1 e.2.2 := by
  intro e he; rcases Finset.mem_image.mp he with ⟨⟨bx1, bx2, bz1, bz2⟩, _, rfl⟩
  dsimp only [crossingFinEq]; rw [AddIdempSemiring.satisfiesEquation_absorbEq_iff]; intro v
  rw [AddIdempSemiring.realize_addTerm, realize_optSandwich_b2, realize_optSandwich_b2,
    realize_optSandwich_b2, AddIdempSemiring.natLE_iff]
  let u₁ := evalOptLeftB2 bx1 (v 0) (v 2); let u₂ := evalOptLeftB2 bx2 (v 1) (v 2)
  let r₁ := evalOptRightB2 u₁ bz1 (v 3); let r₂ := evalOptRightB2 u₂ bz2 (v 4)
  let lhs := evalOptRightB2 u₁ bz2 (v 4)
  change lhs + (r₁ + r₂) = r₁ + r₂
  by_cases hrhs : r₁ + r₂ = 0; · rw [hrhs, b2_add_zero]
  have hr12 : r₁ = r₂ := AddIdempSemiring.eq_of_add_ne_flatZero (by rwa [flatZero_brandt])
  have hr1_ne : r₁ ≠ 0 := fun h0 ↦ hrhs (by rw [← hr12, h0, AddIdempSemiring.add_self])
  have hr2_ne : r₂ ≠ 0 := hr12 ▸ hr1_ne
  obtain ⟨hu1, hrow_r1⟩ := evalOptRightB2_ne_zero hr1_ne
  obtain ⟨hu2, _⟩ := evalOptRightB2_ne_zero hr2_ne
  obtain ⟨_, hcol_u1⟩ := evalOptLeftB2_ne_zero hu1
  obtain ⟨_, hcol_u2⟩ := evalOptLeftB2_ne_zero hu2
  have hrow_r12 : b2Row r₁ hr1_ne = b2Row r₂ hr2_ne := b2Row_congr hr1_ne hr2_ne hr12
  have hlhs_eq_r2 : lhs = r₂ := by
    cases bz2
    · exact eq_of_b2Row_eq_of_b2Col_eq hu1 hu2
        (hrow_r1.symm.trans hrow_r12) (hcol_u1.trans hcol_u2.symm)
    · change u₂ * v 4 ≠ 0 at hr2_ne
      obtain ⟨_, hz2, hmatch2⟩ := b2_mul_ne_zero_iff.mp hr2_ne
      have hlhs_ne : u₁ * v 4 ≠ 0 :=
        b2_mul_ne_zero_iff.mpr ⟨hu1, hz2, hcol_u1.trans (hcol_u2.symm.trans hmatch2)⟩
      exact eq_of_b2Row_eq_of_b2Col_eq hlhs_ne hr2_ne
        ((b2Row_mul hlhs_ne).trans (hrow_r1.symm.trans hrow_r12))
        ((b2Col_mul hlhs_ne).trans (b2Col_mul hr2_ne).symm)
  rw [hr12, AddIdempSemiring.add_self, hlhs_eq_r2, AddIdempSemiring.add_self]

/-- **Soundness of $\Sigma$ in $B_2$**: every identity in `sigmaAxioms` holds in `B2Semiring`. -/
theorem satisfies_sigmaAxioms_b2 :
    ∀ e ∈ sigmaAxioms, SatisfiesEquation B2Semiring e.2.1 e.2.2 := fun e he ↦
  (Finset.mem_union.mp he).elim (satisfies_rookFinEquations_b2 e)
    (satisfies_crossingFinEquations_b2 e)

/-- Every identity in `b2BasisAxioms` (`aiAxioms ∪ sigmaAxioms`) holds in `B2Semiring`. -/
theorem satisfies_b2BasisAxioms_b2 :
    ∀ e ∈ b2BasisAxioms, SatisfiesEquation B2Semiring e.2.1 e.2.2 := fun e he ↦
  (Finset.mem_union.mp he).elim (AddIdempSemiring.satisfies_aiAxioms e)
    (satisfies_sigmaAxioms_b2 e)
/-- `sigmaAxioms` is contained in `finEqTheory addIdempSemiring B2Semiring`. -/
theorem sigmaAxioms_subset_finEqTheory_b2 :
    (sigmaAxioms : Set addIdempSemiring.FinEquation) ⊆ finEqTheory addIdempSemiring B2Semiring :=
  fun e he ↦ mem_finEqTheory_iff.mpr (satisfies_sigmaAxioms_b2 e (Finset.mem_coe.mp he))
/-- `B0Semiring` also satisfies all of `sigmaAxioms`. -/
theorem satisfies_sigmaAxioms_b0 :
    ∀ e ∈ sigmaAxioms, SatisfiesEquation B0Semiring e.2.1 e.2.2 :=
  fun e he ↦ b0ToB2.satisfiesEquation (satisfies_sigmaAxioms_b2 e he)
/-- `B2Monoid` satisfies `rookFinEquations` while refuting `crossingFinEq true true true true`
and `sigmaAxioms`. -/
theorem not_satisfies_sigmaAxioms_b2Monoid :
    (∀ e ∈ rookFinEquations, SatisfiesEquation B2Monoid e.2.1 e.2.2) ∧
      ¬ SatisfiesEquation B2Monoid (crossingFinEq true true true true).2.1
        (crossingFinEq true true true true).2.2 ∧
      ¬ ∀ e ∈ sigmaAxioms, SatisfiesEquation B2Monoid e.2.1 e.2.2 := by
  have hnc : ¬ SatisfiesEquation B2Monoid (crossingFinEq true true true true).2.1
      (crossingFinEq true true true true).2.2 := fun hsat ↦ by
    let a12 : B2Monoid := ⟨b2ToRook2 e12, Or.inr (mem_range_b2ToRook2_iff.mp ⟨e12, rfl⟩)⟩
    let a21 : B2Monoid := ⟨b2ToRook2 e21, Or.inr (mem_range_b2ToRook2_iff.mp ⟨e21, rfl⟩)⟩
    let a11 : B2Monoid := ⟨b2ToRook2 e11, Or.inr (mem_range_b2ToRook2_iff.mp ⟨e11, rfl⟩)⟩
    have hv := (AddIdempSemiring.satisfiesEquation_absorbEq_iff _ _).mp hsat
      ![a12, a11, 1, a21, a11]
    change AddIdempSemiring.natLE (a12 * 1 * a11) (a12 * 1 * a21 + a11 * 1 * a11) at hv
    rw [AddIdempSemiring.natLE_iff, mul_one, mul_one] at hv
    have hval := congrArg Subtype.val hv
    change b2ToRook2Fun e12 * b2ToRook2Fun e11 +
        (b2ToRook2Fun e12 * b2ToRook2Fun e21 + b2ToRook2Fun e11 * b2ToRook2Fun e11) =
      b2ToRook2Fun e12 * b2ToRook2Fun e21 + b2ToRook2Fun e11 * b2ToRook2Fun e11 at hval
    rw [← b2ToRook2Fun_mul, ← b2ToRook2Fun_mul, ← b2ToRook2Fun_mul,
      ← b2ToRook2Fun_add, ← b2ToRook2Fun_add] at hval
    have hb2 := b2ToRook2Fun_injective hval
    dsimp only [e12, e11, e21] at hb2
    rw [b2Unit_mul_b2Unit_of_ne (by decide : (1 : Fin 2) ≠ 0), b2Unit_mul_b2Unit_same 0 1 0,
      b2Unit_mul_b2Unit_same 0 0 0, AddIdempSemiring.add_self, b2_zero_add] at hb2
    exact zero_ne_b2Unit 0 0 hb2
  exact ⟨fun e he ↦ b2MonoidToRook2.satisfiesEquation
      (satisfies_rookFinEquations_rookMonoid 2 e he),
    hnc, fun hall ↦ hnc (hall _ (Finset.mem_union_right _
      (crossingFinEq_mem_crossingFinEquations true true true true)))⟩
/-- `RookMonoid 2` likewise refutes `sigmaAxioms` (independence of crossing from rook). -/
theorem not_satisfies_sigmaAxioms_rookMonoid_two :
    ¬ ∀ e ∈ sigmaAxioms, SatisfiesEquation (RookMonoid 2) e.2.1 e.2.2 := fun hall ↦
  not_satisfies_sigmaAxioms_b2Monoid.2.2 fun e he ↦ b2MonoidToRook2.satisfiesEquation (hall e he)
end EquationalSystemSigma
end Papers.arxiv_2604_01706
