module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alain Connes and Caterina Consani, "The Absolute Twistor Line and the Geometry of
\overline{\mathrm{Spec}\,\mathbf{Z}}", arXiv:2609.00299 (2026-08-31),
https://arxiv.org/abs/2609.00299. Original paper copyright (c) 2026 Alain Connes and Caterina
Consani, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2609_00299.UnfoldedPoints
public import Papers.arxiv_2609_00299.RiemannSphereTwistor
public import Papers.arxiv_2609_00299.PrimeSpectrumZ

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The Archimedean Equivariant Topos $\mathscr{C}_\infty$: Sheaf Symmetry and Quotient Sheaf

This module formalizes the topological involution $\alpha$, the sheaf symmetry $\alpha^*$, the
uniqueness of the affine chart extensions $\alpha^*_\pm$ and of $\alpha^*(J) = \epsilon J =
J^{-1}$, the generic and global fixed-subalgebra collapse to $\mathbf{F}_{1^2}$, and the quotient
structure sheaf $\mathcal{O}_\infty$ on Sierpiński space `TopCat.of Prop` from Sections 1 and 4
of Alain
Connes and Caterina Consani, *The Absolute Twistor Line and the Geometry of
$\overline{\mathrm{Spec}\,\mathbf{Z}}$*. (Field-valued points $\mathscr{C}_\infty(K)$,
Theorem 5.1, and Section 6 Hopf/Frobenius equivariance are formalized in
`Papers.arxiv_2609_00299.TwistorEquivariance`.)

## Main declarations

- `Papers.arxiv_2609_00299.alphaP1Point`, `Papers.arxiv_2609_00299.alphaOrbitSetoid`,
  `Papers.arxiv_2609_00299.p1ToSierpinski`,
  `Papers.arxiv_2609_00299.p1AlphaQuotientHomeomorphSierpinski`,
  `Papers.arxiv_2609_00299.natCard_alphaOrbitQuotient`,
  `Papers.arxiv_2609_00299.stabilizer_alphaZMod2_plus`,
  `Papers.arxiv_2609_00299.stabilizer_alphaZMod2_minus`,
  `Papers.arxiv_2609_00299.stabilizer_alphaZMod2_eta`,
  `Papers.arxiv_2609_00299.natCard_stabilizer_alphaZMod2_eta`: the topological involution
  $\alpha$ on $\mathbb{P}^1_{\mathbf{F}_{1^2}}$, Sierpiński quotient `Prop`, free action on
  `{+, -}`, and $\mathbb{Z}/2\mathbb{Z}$-isotropy at $\eta$.
- `Papers.arxiv_2609_00299.alphaPlusHom`, `Papers.arxiv_2609_00299.alphaMinusHom`,
  `Papers.arxiv_2609_00299.alphaPlusIso`, `Papers.arxiv_2609_00299.alphaGenericEndo`,
  `Papers.arxiv_2609_00299.xRhoMinus_injective`,
  `Papers.arxiv_2609_00299.alphaPlusHom_unique`,
  `Papers.arxiv_2609_00299.alphaMinusHom_unique`,
  `Papers.arxiv_2609_00299.alphaGeneric_genJ_unique_of_plus_compat`,
  `Papers.arxiv_2609_00299.alphaGeneric_genJ_unique_of_minus_compat`,
  `Papers.arxiv_2609_00299.not_genJ_in_f12_image_of_fixes_genJ`,
  `Papers.arxiv_2609_00299.exists_fixed_not_in_f12_of_fixes_genJ`,
  `Papers.arxiv_2609_00299.alphaTopEndo`, `Papers.arxiv_2609_00299.alphaGenericFixedIsoF12`,
  `Papers.arxiv_2609_00299.alphaTopFixedIsoF12`: sheaf symmetry $\alpha^*$, uniqueness of
  chart extensions and $\alpha^*(J) = \epsilon J$, and fixed subalgebra collapse to
  $\mathbf{F}_{1^2}$.
- `Papers.arxiv_2609_00299.cInftyPresheaf`, `Papers.arxiv_2609_00299.cInftySheaf`,
  `Papers.arxiv_2609_00299.cInftyGenericStalkIsoF12`,
  `Papers.arxiv_2609_00299.cInftyTopIsoF12`: $\alpha$-invariant structure sheaf on
  `TopCat.of Prop`.

## Source correspondence

Citing `CC.tex` (`arXiv:2609.00299`):
- Section 1 and Section 4: `alphaP1Point`, `p1AlphaQuotientHomeomorphSierpinski`,
  `natCard_alphaOrbitQuotient`, `stabilizer_alphaZMod2_plus`, `stabilizer_alphaZMod2_minus`,
  `stabilizer_alphaZMod2_eta`, `natCard_stabilizer_alphaZMod2_eta`, `alphaPlusIso`,
  `xRhoMinus_injective`, `alphaPlusHom_unique`, `alphaMinusHom_unique`, `alphaGenericEndo`,
  `alphaGeneric_genJ_unique_of_plus_compat`, `alphaGeneric_genJ_unique_of_minus_compat`,
  `not_genJ_in_f12_image_of_fixes_genJ`, `exists_fixed_not_in_f12_of_fixes_genJ`, `alphaTopEndo`,
  `alphaGenericFixedIsoF12`, `alphaTopFixedIsoF12`, `cInftySheaf`, `cInftyGenericStalkIsoF12`,
  `cInftyTopIsoF12`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_00299

open CategoryTheory TopologicalSpace SegalGammaSet
open scoped Papers.arxiv_2609_00299

universe u

/-! ### 1. Topological involution $\alpha$ on `P1Point` and Sierpiński quotient `Prop` -/

private def alphaP1PointFun : P1Point → P1Point
  | P1Point.plus => P1Point.minus
  | P1Point.minus => P1Point.plus
  | P1Point.eta => P1Point.eta

private lemma continuous_alphaP1PointFun : Continuous alphaP1PointFun := by
  rw [continuous_def]; intro U hU
  rw [isOpen_p1Point_iff] at hU ⊢
  rcases hU with rfl | hη
  · exact Or.inl rfl
  · exact Or.inr hη

/-- Topological involution $\alpha : \mathbb{P}^1_{\mathbf{F}_{1^2}} \to
\mathbb{P}^1_{\mathbf{F}_{1^2}}$ interchanging `+ ↔ -` and fixing `η`. -/
def alphaP1Point : P1Point ≃ₜ P1Point where
  toFun := alphaP1PointFun
  invFun := alphaP1PointFun
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  continuous_toFun := continuous_alphaP1PointFun
  continuous_invFun := continuous_alphaP1PointFun

@[simp, grind =] theorem alphaP1Point_plus : alphaP1Point P1Point.plus = P1Point.minus := by rfl
@[simp, grind =] theorem alphaP1Point_minus : alphaP1Point P1Point.minus = P1Point.plus := by rfl
@[simp, grind =] theorem alphaP1Point_eta : alphaP1Point P1Point.eta = P1Point.eta := by rfl
@[simp, grind =] theorem alphaP1Point_symm : alphaP1Point.symm = alphaP1Point := by rfl

@[simp, grind =] theorem alphaP1Point_alphaP1Point (x : P1Point) :
    alphaP1Point (alphaP1Point x) = x := by cases x <;> rfl

/-- `alphaP1Point` is a topological involution on `P1Point`. -/
theorem alphaP1Point_involutive : Function.Involutive alphaP1Point := alphaP1Point_alphaP1Point

private def alphaOrbitRel (a b : P1Point) : Prop := a = b ∨ b = alphaP1Point a

/-- Orbit equivalence relation on `P1Point` under $\langle \alpha \rangle$, identifying `+` with
`-` and fixing `η`. -/
def alphaOrbitSetoid : Setoid P1Point where
  r := alphaOrbitRel
  iseqv :=
    { refl _ := Or.inl rfl
      symm := by
        rintro a b (rfl | rfl)
        exacts [Or.inl rfl, Or.inr (alphaP1Point_alphaP1Point a).symm]
      trans := by
        rintro a b c (rfl | rfl) (rfl | rfl)
        exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (alphaP1Point_alphaP1Point a).symm] }

/-- Membership criterion for `alphaOrbitSetoid`: `a ≈ b ↔ a = b ∨ b = alphaP1Point a`. -/
theorem alphaOrbitSetoid_iff (a b : P1Point) :
    alphaOrbitSetoid.r a b ↔ a = b ∨ b = alphaP1Point a := Iff.rfl

/-- Quotient projection $\pi : \mathbb{P}^1_{\mathbf{F}_{1^2}} \to \mathrm{Prop}$ sending `+`, `-`
to `False` and `η` to `True`. -/
def p1ToSierpinski : P1Point → Prop
  | P1Point.plus => False
  | P1Point.minus => False
  | P1Point.eta => True

@[simp, grind =] theorem p1ToSierpinski_plus : p1ToSierpinski P1Point.plus = False := by rfl
@[simp, grind =] theorem p1ToSierpinski_minus : p1ToSierpinski P1Point.minus = False := by rfl
@[simp, grind =] theorem p1ToSierpinski_eta : p1ToSierpinski P1Point.eta = True := by rfl

/-- The quotient projection `p1ToSierpinski : P1Point → Prop` is continuous. -/
@[fun_prop] theorem continuous_p1ToSierpinski : Continuous p1ToSierpinski := by
  rw [continuous_def]; intro U hU
  rcases (isOpen_sierpinski_iff U).1 hU with rfl | rfl | rfl
  · exact isOpen_empty
  · rw [isOpen_p1Point_iff]; exact Or.inr rfl
  · exact isOpen_univ

/-- Invariance of `p1ToSierpinski` under the involution `alphaP1Point`. -/
@[simp, grind =] theorem p1ToSierpinski_alphaP1Point (x : P1Point) :
    p1ToSierpinski (alphaP1Point x) = p1ToSierpinski x := by cases x <;> rfl

/-- Canonical homeomorphism between the orbit space `Quotient alphaOrbitSetoid` of
$\mathbb{P}^1_{\mathbf{F}_{1^2}}$ under $\langle \alpha \rangle$ and Sierpiński space `Prop`. -/
def p1AlphaQuotientHomeomorphSierpinski : Quotient alphaOrbitSetoid ≃ₜ Prop where
  toFun := Quotient.lift p1ToSierpinski fun a b hab ↦ by
    rcases hab with rfl | rfl; exacts [rfl, (p1ToSierpinski_alphaP1Point a).symm]
  invFun p := by
    classical
    exact if p then Quotient.mk alphaOrbitSetoid P1Point.eta else
      Quotient.mk alphaOrbitSetoid P1Point.plus
  left_inv q := by
    classical
    refine Quotient.inductionOn q fun x ↦ ?_
    cases x
    · simp
    · change (if p1ToSierpinski P1Point.minus then Quotient.mk alphaOrbitSetoid P1Point.eta else
          Quotient.mk alphaOrbitSetoid P1Point.plus) = Quotient.mk alphaOrbitSetoid P1Point.minus
      simp only [p1ToSierpinski_minus, ↓reduceIte]
      exact Quotient.sound ((alphaOrbitSetoid_iff P1Point.plus P1Point.minus).mpr (Or.inr rfl))
    · simp
  right_inv p := by
    classical
    by_cases hp : p <;> simp [hp]
  continuous_toFun := Continuous.quotient_lift continuous_p1ToSierpinski _
  continuous_invFun := by
    classical
    rw [continuous_def]; intro V hV
    have hV' : IsOpen (Quotient.mk alphaOrbitSetoid ⁻¹' V) := isOpen_coinduced.mp hV
    rw [isOpen_p1Point_iff] at hV'
    rcases hV' with hEmpty | hEta
    · have hpre : (fun p : Prop ↦ if p then Quotient.mk alphaOrbitSetoid P1Point.eta else
          Quotient.mk alphaOrbitSetoid P1Point.plus) ⁻¹' V = ∅ := by
        ext p; by_cases hp : p <;> simp only [Set.mem_preimage, hp, ↓reduceIte,
          Set.mem_empty_iff_false, iff_false] <;> intro hmem
        · have h' : P1Point.eta ∈ Quotient.mk alphaOrbitSetoid ⁻¹' V := hmem
          rw [hEmpty] at h'; exact h'
        · have h' : P1Point.plus ∈ Quotient.mk alphaOrbitSetoid ⁻¹' V := hmem
          rw [hEmpty] at h'; exact h'
      rw [hpre]; exact isOpen_empty
    · have hEtaV : Quotient.mk alphaOrbitSetoid P1Point.eta ∈ V := hEta
      by_cases hPlus : Quotient.mk alphaOrbitSetoid P1Point.plus ∈ V
      · rw [show (fun p : Prop ↦ if p then Quotient.mk alphaOrbitSetoid P1Point.eta else
            Quotient.mk alphaOrbitSetoid P1Point.plus) ⁻¹' V = Set.univ from by
          ext p; by_cases hp : p <;> simp [hp, hEtaV, hPlus]]; exact isOpen_univ
      · rw [show (fun p : Prop ↦ if p then Quotient.mk alphaOrbitSetoid P1Point.eta else
            Quotient.mk alphaOrbitSetoid P1Point.plus) ⁻¹' V = {True} from by
          ext p; by_cases hp : p <;> simp [hp, hEtaV, hPlus]]; exact isOpen_singleton_true

@[simp, grind =] theorem p1AlphaQuotientHomeomorphSierpinski_mk (x : P1Point) :
    p1AlphaQuotientHomeomorphSierpinski (Quotient.mk alphaOrbitSetoid x) = p1ToSierpinski x := by
  rfl

/-- `alphaP1Point` acts without fixed points on `{P1Point.plus, P1Point.minus}`. -/
theorem alphaP1Point_ne_self_of_closed {x : P1Point}
    (hx : x = P1Point.plus ∨ x = P1Point.minus) : alphaP1Point x ≠ x := by
  rcases hx with rfl | rfl <;> decide

/-- Characterization of fixed points of `alphaP1Point`: only `P1Point.eta` is fixed
(`CC.tex:895-899`). -/
theorem alphaP1Point_eq_self_iff (x : P1Point) :
    alphaP1Point x = x ↔ x = P1Point.eta := by
  cases x <;> simp

/-- `P1Point.plus` and `P1Point.minus` lie in the same $\langle \alpha \rangle$-orbit
(`CC.tex:895-896`). -/
theorem alphaOrbitSetoid_plus_minus : alphaOrbitSetoid.r P1Point.plus P1Point.minus :=
  Or.inr rfl

/-- Generic-point fiber characterization: $x$ lies over $\eta_\infty$ (`True`) iff $x = \eta$. -/
@[grind =] theorem p1ToSierpinski_iff (x : P1Point) :
    p1ToSierpinski x ↔ x = P1Point.eta := by
  cases x <;> simp

/-- Closed-point fiber characterization: $x$ lies over $\gamma$ (`False`) iff $x \in \{+, -\}$. -/
theorem not_p1ToSierpinski_iff (x : P1Point) :
    ¬ p1ToSierpinski x ↔ x = P1Point.plus ∨ x = P1Point.minus := by
  cases x <;> simp

/-- Two-point orbit space equivalence `Quotient alphaOrbitSetoid ≃ Bool` (`CC.tex:891-892`). -/
def alphaOrbitQuotientEquivBool : Quotient alphaOrbitSetoid ≃ Bool where
  toFun q := by
    classical
    exact decide (p1AlphaQuotientHomeomorphSierpinski q)
  invFun b :=
    if b then Quotient.mk alphaOrbitSetoid P1Point.eta
    else Quotient.mk alphaOrbitSetoid P1Point.plus
  left_inv q := by
    classical
    refine Quotient.inductionOn q fun x ↦ ?_
    cases x with
    | plus => simp [p1AlphaQuotientHomeomorphSierpinski_mk]
    | minus =>
      simp only [p1AlphaQuotientHomeomorphSierpinski_mk, p1ToSierpinski_minus, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      exact Quotient.sound alphaOrbitSetoid_plus_minus
    | eta => simp [p1AlphaQuotientHomeomorphSierpinski_mk]
  right_inv b := by
    classical
    cases b <;> simp [p1AlphaQuotientHomeomorphSierpinski_mk]

/-- The underlying topological space `Quotient alphaOrbitSetoid` of $\mathscr{C}_\infty$ consists
of exactly two points (`CC.tex:891-892`). -/
theorem natCard_alphaOrbitQuotient : Nat.card (Quotient alphaOrbitSetoid) = 2 := by
  rw [Nat.card_congr alphaOrbitQuotientEquivBool, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma zmod2_mult_cases (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (Multiplicative.toAdd g) with h0 | h1
  exacts [Or.inl (Multiplicative.toAdd.injective h0), Or.inr (Multiplicative.toAdd.injective h1)]

private lemma zmod2_mult_one_ne :
    Multiplicative.ofAdd (1 : ZMod 2) ≠ (1 : Multiplicative (ZMod 2)) := fun h ↦
  (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h)

/-- Group homomorphism $\mathbb{Z}/2\mathbb{Z} \to \mathrm{Perm}(\mathbb{P}^1_{\mathbf{F}_{1^2}})$
sending the nontrivial element to $\alpha$. -/
def alphaZMod2Perm : Multiplicative (ZMod 2) →* Equiv.Perm P1Point where
  toFun g := by
    classical
    exact if g = 1 then 1 else alphaP1Point.toEquiv
  map_one' := by classical simp
  map_mul' g h := by
    classical
    rcases zmod2_mult_cases g with rfl | rfl <;> rcases zmod2_mult_cases h with rfl | rfl
    · simp
    · simp
    · simp
    · have h2 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
        apply Multiplicative.toAdd.injective; change (1 : ZMod 2) + 1 = 0; decide
      rw [h2]
      simp only [↓reduceIte, zmod2_mult_one_ne]
      ext x; cases x <;> rfl

/-- Scoped group action of $\mathbb{Z}/2\mathbb{Z} = \langle \alpha \rangle$ on `P1Point`. -/
scoped instance instMulActionZMod2P1Point : MulAction (Multiplicative (ZMod 2)) P1Point :=
  MulAction.compHom P1Point alphaZMod2Perm

@[simp] theorem zmod2_smul_p1Point_def (g : Multiplicative (ZMod 2)) (x : P1Point) :
    g • x = alphaZMod2Perm g x := by rfl

/-- The $\mathbb{Z}/2\mathbb{Z}$-action on `P1Point` has trivial stabilizer at `+`, i.e., acts
freely on closed points (`CC.tex:895-896`). -/
theorem stabilizer_alphaZMod2_plus :
    MulAction.stabilizer (Multiplicative (ZMod 2)) P1Point.plus = ⊥ := by
  classical
  ext g; rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot, zmod2_smul_p1Point_def]
  change (if g = 1 then (1 : Equiv.Perm P1Point) else alphaP1Point.toEquiv) P1Point.plus =
    P1Point.plus ↔ g = 1
  rcases zmod2_mult_cases g with rfl | rfl <;> simp

/-- The $\mathbb{Z}/2\mathbb{Z}$-action has trivial stabilizer at `-`, i.e., acts freely on closed
points (`CC.tex:895-896`). -/
theorem stabilizer_alphaZMod2_minus :
    MulAction.stabilizer (Multiplicative (ZMod 2)) P1Point.minus = ⊥ := by
  classical
  ext g; rw [MulAction.mem_stabilizer_iff, Subgroup.mem_bot, zmod2_smul_p1Point_def]
  change (if g = 1 then (1 : Equiv.Perm P1Point) else alphaP1Point.toEquiv) P1Point.minus =
    P1Point.minus ↔ g = 1
  rcases zmod2_mult_cases g with rfl | rfl <;> simp

/-- The generic point `η` is fixed by $\langle \alpha \rangle$ and acquires full isotropy group
$\mathbb{Z}/2\mathbb{Z}$ (`CC.tex:897-898`). -/
theorem stabilizer_alphaZMod2_eta :
    MulAction.stabilizer (Multiplicative (ZMod 2)) P1Point.eta = ⊤ := by
  classical
  ext g; simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_top, iff_true,
    zmod2_smul_p1Point_def]
  change (if g = 1 then (1 : Equiv.Perm P1Point) else alphaP1Point.toEquiv) P1Point.eta =
    P1Point.eta
  rcases zmod2_mult_cases g with rfl | rfl <;> simp

/-- The isotropy group of `P1Point.eta` under $\langle \alpha \rangle$ has cardinality $2$
($\cong \mathbb{Z}/2\mathbb{Z}$, `CC.tex:897-898`). -/
theorem natCard_stabilizer_alphaZMod2_eta :
    Nat.card (MulAction.stabilizer (Multiplicative (ZMod 2)) P1Point.eta) = 2 := by
  rw [stabilizer_alphaZMod2_eta, Subgroup.card_top, Nat.card_eq_fintype_card,
    Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-! ### 2. Sheaf symmetry $\alpha^*$ and fixed subalgebras -/

private def bombelliObj1Mk {M : Type u} [CommMonoidWithZero M]
    (c : BombelliMu4.{u}) (m : M) : (bombelliAlg M).toSAlgebra.Obj1 :=
  ⟨SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) (0 : Fin 1).succ⟩

private lemma bombelliObj1Mk_one_one {M : Type u} [CommMonoidWithZero M] :
    bombelliObj1Mk (1 : BombelliMu4.{u}) (1 : M) = 1 :=
  SAlgebra.Obj1.ext (congrArg (SphericalElem.mk · (0 : Fin 1).succ)
    MonoidWithZeroSmash.smashMk_one_one)

private lemma bombelliObj1Mk_mul {M : Type u} [CommMonoidWithZero M]
    (c₁ c₂ : BombelliMu4.{u}) (m₁ m₂ : M) :
    bombelliObj1Mk c₁ m₁ * bombelliObj1Mk c₂ m₂ = bombelliObj1Mk (c₁ * c₂) (m₁ * m₂) := by
  apply SAlgebra.Obj1.ext
  change SphericalElem.mul (SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ m₁) (0 : Fin 1).succ)
      (SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ m₂) (0 : Fin 1).succ) = _
  rw [SphericalElem.mul_mk]
  exact congrArg₂ SphericalElem.mk (MonoidWithZeroSmash.smashMk_mul_smashMk c₁ c₂ m₁ m₂) rfl

private lemma bombelliObj1Mk_pow {M : Type u} [CommMonoidWithZero M]
    (c : BombelliMu4.{u}) (m : M) (n : ℕ) :
    bombelliObj1Mk c m ^ n = bombelliObj1Mk (c ^ n) (m ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, bombelliObj1Mk_one_one]
  | succ n ih => rw [pow_succ, pow_succ, pow_succ, ih, bombelliObj1Mk_mul]

private lemma bombelliGenJ_eq_obj1Mk (M : Type u) [CommMonoidWithZero M] :
    bombelliGenJ M = bombelliObj1Mk mu4J.{u} (1 : M) := SAlgebra.Obj1.ext (bombelliGenJ_val M)

private lemma bombelliGenM_eq_obj1Mk {M : Type u} [CommMonoidWithZero M] (m : M) :
    bombelliGenM m = bombelliObj1Mk (1 : BombelliMu4.{u}) m :=
  SAlgebra.Obj1.ext (bombelliGenM_val m)

private lemma f12AlgEps_eq_obj1Mk (M : Type u) [CommMonoidWithZero M] :
    f12AlgEps (bombelliAlg M) = bombelliObj1Mk mu4Eps.{u} (1 : M) := by
  apply SAlgebra.Obj1.ext; rw [f12AlgEps_val]
  change (bombelliAlg M).structureHom.toHom.app 1 (ULift.up (SpmElem.mkSign (-1) 1)) = _
  rw [bombelliAlg_structureHom_mkSign, signToBombelliMu4_neg_one]; rfl

private lemma bombelliGenM_one {M : Type u} [CommMonoidWithZero M] :
    bombelliGenM (1 : M) = (1 : (bombelliAlg M).toSAlgebra.Obj1) := by
  rw [bombelliGenM_eq_obj1Mk, bombelliObj1Mk_one_one]

private lemma bombelliGenM_mul {M : Type u} [CommMonoidWithZero M] (m₁ m₂ : M) :
    bombelliGenM (m₁ * m₂) = bombelliGenM m₁ * bombelliGenM m₂ := by
  rw [bombelliGenM_eq_obj1Mk, bombelliGenM_eq_obj1Mk, bombelliGenM_eq_obj1Mk, bombelliObj1Mk_mul,
    one_mul]

private lemma sphericalSmash_mk_inj {M N : Type u} [Zero M] [Zero N] {k : ℕ}
    {c₁ c₂ : M} {m₁ m₂ : N} {i₁ i₂ : Fin (k + 1)}
    (hc₁ : c₁ ≠ 0) (hm₁ : m₁ ≠ 0) (hi₁ : i₁ ≠ 0)
    (h : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ m₁) i₁ =
      SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ m₂) i₂) :
    c₁ = c₂ ∧ m₁ = m₂ ∧ i₁ = i₂ := by
  obtain ⟨j₁, rfl⟩ := Fin.exists_succ_eq.mpr hi₁
  have hsm₁ : MonoidWithZeroSmash.smashMk c₁ m₁ ≠ 0 := fun h0 ↦ by
    rw [MonoidWithZeroSmash.smashMk_eq_zero_iff] at h0; rcases h0 with h0 | h0 <;> contradiction
  have hi₂ : i₂ ≠ 0 := fun hi20 ↦ by
    subst hi20; rw [SphericalElem.mk_zero_right, SphericalElem.mk_eq_zero_iff] at h
    rcases h with h | h
    · exact hsm₁ h
    · exact Fin.succ_ne_zero j₁ h
  obtain ⟨j₂, rfl⟩ := Fin.exists_succ_eq.mpr hi₂
  obtain ⟨hsm_eq, hj_eq⟩ := SphericalElem.mk_inj hsm₁ h; subst hj_eq
  obtain ⟨hc_eq, hm_eq⟩ := MonoidWithZeroSmash.smashMk_inj hc₁ hm₁ hsm_eq
  exact ⟨hc_eq, hm_eq, rfl⟩

private lemma signToBombelliMu4_eq_zero_iff (c : SignType) :
    signToBombelliMu4.{u} c = 0 ↔ c = 0 := by
  cases c with
  | zero => exact iff_of_true (map_zero _) rfl
  | pos =>
    change (1 : BombelliMu4.{u}) = 0 ↔ _
    exact iff_of_false (fun h ↦ WithZero.coe_ne_zero (congrArg ULift.down h)) (by decide)
  | neg => exact iff_of_false mu4Eps_ne_zero (by decide)

private lemma signToBombelliMu4_inj : Function.Injective (signToBombelliMu4.{u}) := by
  intro c₁ c₂ h; have hd := congrArg ULift.down h
  cases c₁ <;> cases c₂ <;>
    first | rfl | exact False.elim (by revert hd; change _ = _ → False; decide)

private lemma bombelliAlg_structureHom_inj {M : Type u} [CommMonoidWithZero M] [Nontrivial M]
    (k : ℕ) : Function.Injective ((bombelliAlg M).structureHom.toHom.app k) := by
  intro w₁ w₂ hw; rcases w₁ with ⟨w₁⟩; rcases w₂ with ⟨w₂⟩
  obtain ⟨c₁, i₁, rfl⟩ := SpmElem.exists_mkSign w₁; obtain ⟨c₂, i₂, rfl⟩ := SpmElem.exists_mkSign w₂
  rw [bombelliAlg_structureHom_mkSign, bombelliAlg_structureHom_mkSign] at hw; apply ULift.ext
  by_cases h1 : c₁ = 0 ∨ i₁ = 0
  · have hz1 : SphericalElem.mk
        (MonoidWithZeroSmash.smashMk (signToBombelliMu4.{u} c₁) (1 : M)) i₁ =
        SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} M) k := by
      rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff]
      rcases h1 with rfl | rfl
      · exact Or.inl (Or.inl (map_zero _))
      · exact Or.inr rfl
    have hw' : SphericalElem.mk
        (MonoidWithZeroSmash.smashMk (signToBombelliMu4.{u} c₂) (1 : M)) i₂ =
        SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} M) k := hw.symm.trans hz1
    rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff,
      signToBombelliMu4_eq_zero_iff] at hw'
    have h2 : c₂ = 0 ∨ i₂ = 0 := by
      rcases hw' with (hc | hm) | hi
      · exact Or.inl hc
      · exact False.elim (one_ne_zero hm)
      · exact Or.inr hi
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
      simp [SpmElem.mkSign_zero_left, SpmElem.mkSign_zero_right] <;> rfl
  · push Not at h1
    obtain ⟨hc_eq, _, hi_eq⟩ := sphericalSmash_mk_inj
      (mt (signToBombelliMu4_eq_zero_iff c₁).mp h1.1) one_ne_zero h1.2 hw
    rw [signToBombelliMu4_inj hc_eq, hi_eq]

/-- Local sheaf symmetry isomorphism $\alpha_+^* : \mathcal{O}(\Omega_-) \to \mathcal{O}(\Omega_+)$
sending $S \mapsto \epsilon T$ and $J_- \mapsto J_+$. -/
def alphaPlusHom : xAlgMinus.{u} ⟶ xAlgPlus.{u} :=
  let _ : CommMonoidWithZero xAlgPlus.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgPlus.{u}.toSAlgebra xAlgPlus.{u}.isComm
  (bombelliHomEquiv ZLe0Mon.{u} xAlgPlus.{u}).symm
    ((zGe0HomEquiv xAlgPlus.{u}.toSAlgebra.Obj1).symm
      (f12AlgEps xAlgPlus.{u} * bombelliGenM coordTPlus.{u}),
     ⟨bombelliGenJ ZGe0Mon.{u}, bombelliGenJ_sq ZGe0Mon.{u}⟩)

/-- Local sheaf symmetry isomorphism $\alpha_-^* : \mathcal{O}(\Omega_+) \to \mathcal{O}(\Omega_-)$
sending $T \mapsto \epsilon S$ and $J_+ \mapsto J_-$. -/
def alphaMinusHom : xAlgPlus.{u} ⟶ xAlgMinus.{u} :=
  let _ : CommMonoidWithZero xAlgMinus.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgMinus.{u}.toSAlgebra xAlgMinus.{u}.isComm
  (bombelliHomEquiv ZGe0Mon.{u} xAlgMinus.{u}).symm
    ((zGe0HomEquiv xAlgMinus.{u}.toSAlgebra.Obj1).symm
      (f12AlgEps xAlgMinus.{u} * bombelliGenM coordTMinus.{u}),
     ⟨bombelliGenJ ZLe0Mon.{u}, bombelliGenJ_sq ZLe0Mon.{u}⟩)

@[simp, grind =] theorem alphaPlusHom_coordTMinus :
    (bombelliHomEquiv ZLe0Mon.{u} xAlgPlus.{u} alphaPlusHom.{u}).1 coordTMinus.{u} =
      f12AlgEps xAlgPlus.{u} * bombelliGenM coordTPlus.{u} := by
  let _ : CommMonoidWithZero xAlgPlus.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgPlus.{u}.toSAlgebra xAlgPlus.{u}.isComm
  change ((bombelliHomEquiv ZLe0Mon.{u} xAlgPlus.{u}
    ((bombelliHomEquiv ZLe0Mon.{u} xAlgPlus.{u}).symm _)).1) coordTMinus.{u} = _
  rw [Equiv.apply_symm_apply]; exact zGe0HomEquiv_symm_coordTPlus _

@[simp, grind =] theorem alphaPlusHom_genJ :
    alphaPlusHom.{u}.toHom.toObj1Hom (bombelliGenJ ZLe0Mon.{u}) = bombelliGenJ ZGe0Mon.{u} := by
  rw [← bombelliHomEquiv_apply_snd]
  change (bombelliHomEquiv ZLe0Mon.{u} xAlgPlus.{u}
    ((bombelliHomEquiv ZLe0Mon.{u} xAlgPlus.{u}).symm _)).2.1 = _
  rw [Equiv.apply_symm_apply]

@[simp, grind =] theorem alphaMinusHom_coordTPlus :
    (bombelliHomEquiv ZGe0Mon.{u} xAlgMinus.{u} alphaMinusHom.{u}).1 coordTPlus.{u} =
      f12AlgEps xAlgMinus.{u} * bombelliGenM coordTMinus.{u} := by
  let _ : CommMonoidWithZero xAlgMinus.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgMinus.{u}.toSAlgebra xAlgMinus.{u}.isComm
  change ((bombelliHomEquiv ZGe0Mon.{u} xAlgMinus.{u}
    ((bombelliHomEquiv ZGe0Mon.{u} xAlgMinus.{u}).symm _)).1) coordTPlus.{u} = _
  rw [Equiv.apply_symm_apply]; exact zGe0HomEquiv_symm_coordTPlus _

@[simp, grind =] theorem alphaMinusHom_genJ :
    alphaMinusHom.{u}.toHom.toObj1Hom (bombelliGenJ ZGe0Mon.{u}) = bombelliGenJ ZLe0Mon.{u} := by
  rw [← bombelliHomEquiv_apply_snd]
  change (bombelliHomEquiv ZGe0Mon.{u} xAlgMinus.{u}
    ((bombelliHomEquiv ZGe0Mon.{u} xAlgMinus.{u}).symm _)).2.1 = _
  rw [Equiv.apply_symm_apply]

/-- Composition $\alpha_+^* \circ \alpha_-^* = \mathrm{id}$ on $\mathcal{O}(\Omega_-)$. -/
@[simp, grind =] theorem alphaPlusHom_comp_alphaMinusHom :
    alphaPlusHom.{u} ≫ alphaMinusHom.{u} = 𝟙 xAlgMinus.{u} := by
  let _ : CommMonoidWithZero xAlgMinus.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgMinus.{u}.toSAlgebra xAlgMinus.{u}.isComm
  apply (bombelliHomEquiv ZLe0Mon.{u} xAlgMinus.{u}).injective
  rw [bombelliHomEquiv_comp_right]; apply Prod.ext
  · apply (zGe0HomEquiv xAlgMinus.{u}.toSAlgebra.Obj1).injective; dsimp only
    rw [zGe0HomEquiv_apply, zGe0HomEquiv_apply, MonoidWithZeroHom.comp_apply,
      show coordTPlus.{u} = coordTMinus.{u} from rfl, alphaPlusHom_coordTMinus, map_mul,
      f12AlgEps_map]
    have hm : alphaMinusHom.{u}.toHom.toObj1Hom (bombelliGenM coordTPlus.{u}) =
        (bombelliHomEquiv ZGe0Mon.{u} xAlgMinus.{u} alphaMinusHom.{u}).1 coordTPlus.{u} :=
      SAlgebra.Obj1.ext (by
        rw [bombelliHomEquiv_apply_fst, SAlgebra.Hom.toObj1Hom_apply, bombelliGenM_val])
    rw [hm, alphaMinusHom_coordTPlus, ← mul_assoc, ← sq, f12AlgEps_sq, one_mul]
    exact SAlgebra.Obj1.ext (by rw [bombelliHomEquiv_apply_fst, bombelliGenM_val]; rfl)
  · apply Subtype.ext; dsimp only; rw [bombelliHomEquiv_apply_snd, bombelliHomEquiv_apply_snd]
    change alphaMinusHom.{u}.toHom.toObj1Hom
        (alphaPlusHom.{u}.toHom.toObj1Hom (bombelliGenJ ZLe0Mon.{u})) =
      (𝟙 xAlgMinus.{u} : xAlgMinus.{u} ⟶ xAlgMinus.{u}).toHom.toObj1Hom (bombelliGenJ ZLe0Mon.{u})
    rw [alphaPlusHom_genJ, alphaMinusHom_genJ]; rfl

/-- Composition $\alpha_-^* \circ \alpha_+^* = \mathrm{id}$ on $\mathcal{O}(\Omega_+)$. -/
@[simp, grind =] theorem alphaMinusHom_comp_alphaPlusHom :
    alphaMinusHom.{u} ≫ alphaPlusHom.{u} = 𝟙 xAlgPlus.{u} := by
  let _ : CommMonoidWithZero xAlgPlus.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgPlus.{u}.toSAlgebra xAlgPlus.{u}.isComm
  apply (bombelliHomEquiv ZGe0Mon.{u} xAlgPlus.{u}).injective
  rw [bombelliHomEquiv_comp_right]; apply Prod.ext
  · apply (zGe0HomEquiv xAlgPlus.{u}.toSAlgebra.Obj1).injective; dsimp only
    rw [zGe0HomEquiv_apply, zGe0HomEquiv_apply, MonoidWithZeroHom.comp_apply,
      alphaMinusHom_coordTPlus, map_mul, f12AlgEps_map]
    have hm : alphaPlusHom.{u}.toHom.toObj1Hom (bombelliGenM coordTMinus.{u}) =
        (bombelliHomEquiv ZLe0Mon.{u} xAlgPlus.{u} alphaPlusHom.{u}).1 coordTMinus.{u} :=
      SAlgebra.Obj1.ext (by
        rw [bombelliHomEquiv_apply_fst, SAlgebra.Hom.toObj1Hom_apply, bombelliGenM_val])
    rw [hm, alphaPlusHom_coordTMinus, ← mul_assoc, ← sq, f12AlgEps_sq, one_mul]
    exact SAlgebra.Obj1.ext (by rw [bombelliHomEquiv_apply_fst, bombelliGenM_val]; rfl)
  · apply Subtype.ext; dsimp only; rw [bombelliHomEquiv_apply_snd, bombelliHomEquiv_apply_snd]
    change alphaPlusHom.{u}.toHom.toObj1Hom
        (alphaMinusHom.{u}.toHom.toObj1Hom (bombelliGenJ ZGe0Mon.{u})) =
      (𝟙 xAlgPlus.{u} : xAlgPlus.{u} ⟶ xAlgPlus.{u}).toHom.toObj1Hom (bombelliGenJ ZGe0Mon.{u})
    rw [alphaMinusHom_genJ, alphaPlusHom_genJ]; rfl

/-- Canonical isomorphism $\alpha_+^* : \mathcal{O}(\Omega_-) \cong \mathcal{O}(\Omega_+)$ with
inverse $\alpha_-^*$. -/
def alphaPlusIso : xAlgMinus.{u} ≅ xAlgPlus.{u} where
  hom := alphaPlusHom.{u}
  inv := alphaMinusHom.{u}
  hom_inv_id := alphaPlusHom_comp_alphaMinusHom
  inv_hom_id := alphaMinusHom_comp_alphaPlusHom

/-- Verification of $J \cdot (\epsilon J) = 1$, i.e. $J^{-1} = \epsilon J$ in
$\mathcal{O}(\Omega)$ (`CC.tex:802-806`). -/
@[simp, grind =] theorem bombelliGenJ_mul_eps_mul_genJ :
    bombelliGenJ ZIntMon.{u} * (f12AlgEps xAlgGeneric.{u} * bombelliGenJ ZIntMon.{u}) = 1 := by
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  calc bombelliGenJ ZIntMon.{u} * (f12AlgEps xAlgGeneric.{u} * bombelliGenJ ZIntMon.{u})
      = f12AlgEps xAlgGeneric.{u} * (bombelliGenJ ZIntMon.{u} ^ 2) := by rw [sq, mul_left_comm]
    _ = f12AlgEps xAlgGeneric.{u} ^ 2 := by rw [bombelliGenJ_sq, sq]
    _ = 1 := f12AlgEps_sq xAlgGeneric.{u}

private def alphaGenericCoordUnit :
    let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
    (xAlgGeneric.{u}.toSAlgebra.Obj1)ˣ :=
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  { val := f12AlgEps xAlgGeneric.{u} * bombelliGenM (coordTGen.{u}⁻¹)
    inv := f12AlgEps xAlgGeneric.{u} * bombelliGenM coordTGen.{u}
    val_inv := by
      calc (f12AlgEps xAlgGeneric.{u} * bombelliGenM (coordTGen.{u}⁻¹)) *
            (f12AlgEps xAlgGeneric.{u} * bombelliGenM coordTGen.{u})
          = (f12AlgEps xAlgGeneric.{u} ^ 2) * bombelliGenM (coordTGen.{u}⁻¹ * coordTGen.{u}) := by
            rw [bombelliGenM_mul, sq]; ac_rfl
        _ = 1 := by rw [f12AlgEps_sq, one_mul, inv_mul_cancel₀ coordTGen_ne_zero, bombelliGenM_one]
    inv_val := by
      calc (f12AlgEps xAlgGeneric.{u} * bombelliGenM coordTGen.{u}) *
            (f12AlgEps xAlgGeneric.{u} * bombelliGenM (coordTGen.{u}⁻¹))
          = (f12AlgEps xAlgGeneric.{u} ^ 2) * bombelliGenM (coordTGen.{u} * coordTGen.{u}⁻¹) := by
            rw [bombelliGenM_mul, sq]; ac_rfl
        _ = 1 := by
          rw [f12AlgEps_sq, one_mul, mul_inv_cancel₀ coordTGen_ne_zero, bombelliGenM_one] }

/-- Generic involution $\alpha^* : \mathcal{O}(\Omega) \to \mathcal{O}(\Omega)$ sending
$T \mapsto \epsilon T^{-1}$ and $J \mapsto \epsilon J$. -/
def alphaGenericEndo : xAlgGeneric.{u} ⟶ xAlgGeneric.{u} :=
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  (bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u}).symm
    ((zIntHomEquiv xAlgGeneric.{u}.toSAlgebra.Obj1).symm alphaGenericCoordUnit.{u},
     ⟨f12AlgEps xAlgGeneric.{u} * bombelliGenJ ZIntMon.{u}, by
       rw [mul_pow, f12AlgEps_sq, bombelliGenJ_sq, one_mul]⟩)

@[simp, grind =] theorem alphaGenericEndo_coordTGen :
    (bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u} alphaGenericEndo.{u}).1 coordTGen.{u} =
      f12AlgEps xAlgGeneric.{u} * bombelliGenM (coordTGen.{u}⁻¹) := by
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  change ((bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u}
    ((bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u}).symm _)).1) coordTGen.{u} = _
  rw [Equiv.apply_symm_apply]; exact zIntHomEquiv_symm_coordTGen alphaGenericCoordUnit.{u}

@[simp, grind =] theorem alphaGenericEndo_genJ :
    alphaGenericEndo.{u}.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u}) =
      f12AlgEps xAlgGeneric.{u} * bombelliGenJ ZIntMon.{u} := by
  rw [← bombelliHomEquiv_apply_snd]
  change (bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u}
    ((bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u}).symm _)).2.1 = _
  rw [Equiv.apply_symm_apply]

private lemma alphaGenericEndo_coordTGen_inv :
    (bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u} alphaGenericEndo.{u}).1 (coordTGen.{u}⁻¹) =
      f12AlgEps xAlgGeneric.{u} * bombelliGenM coordTGen.{u} := by
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  have h1 : (bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u} alphaGenericEndo.{u}).1
        (coordTGen.{u}⁻¹) *
      (bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u} alphaGenericEndo.{u}).1 coordTGen.{u} = 1 := by
    rw [← map_mul, inv_mul_cancel₀ coordTGen_ne_zero, map_one]
  rw [alphaGenericEndo_coordTGen] at h1
  calc (bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u} alphaGenericEndo.{u}).1 (coordTGen.{u}⁻¹)
      = (bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u} alphaGenericEndo.{u}).1 (coordTGen.{u}⁻¹) *
          ((f12AlgEps xAlgGeneric.{u} * bombelliGenM (coordTGen.{u}⁻¹)) *
            (f12AlgEps xAlgGeneric.{u} * bombelliGenM coordTGen.{u})) := by
        rw [show (f12AlgEps xAlgGeneric.{u} * bombelliGenM (coordTGen.{u}⁻¹)) *
            (f12AlgEps xAlgGeneric.{u} * bombelliGenM coordTGen.{u}) = 1 from
          alphaGenericCoordUnit.val_inv, mul_one]
    _ = _ * (f12AlgEps xAlgGeneric.{u} * bombelliGenM coordTGen.{u}) := by rw [← mul_assoc, h1]
    _ = f12AlgEps xAlgGeneric.{u} * bombelliGenM coordTGen.{u} := one_mul _

private lemma alphaGenericCoordUnit_zpow (n : ℤ) :
    let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
      SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
    ((alphaGenericCoordUnit.{u} ^ n : (xAlgGeneric.{u}.toSAlgebra.Obj1)ˣ) :
        xAlgGeneric.{u}.toSAlgebra.Obj1) =
      bombelliObj1Mk (ULift.up (WithZero.exp (2 * (n : ZMod 4))))
        (ULift.up (WithZero.exp (-n))) := by
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  have hval : (alphaGenericCoordUnit.{u} : xAlgGeneric.{u}.toSAlgebra.Obj1) =
      bombelliObj1Mk (ULift.up (WithZero.exp (2 : ZMod 4))) (ULift.up (WithZero.exp (-1 : ℤ))) := by
    change f12AlgEps (bombelliAlg ZIntMon.{u}) * bombelliGenM (coordTGen.{u}⁻¹) = _
    rw [f12AlgEps_eq_obj1Mk, bombelliGenM_eq_obj1Mk, bombelliObj1Mk_mul, mul_one, one_mul]; congr 1
  have hinv : ((alphaGenericCoordUnit.{u}⁻¹ : _) : xAlgGeneric.{u}.toSAlgebra.Obj1) =
      bombelliObj1Mk (ULift.up (WithZero.exp (2 : ZMod 4))) (ULift.up (WithZero.exp (1 : ℤ))) := by
    change f12AlgEps (bombelliAlg ZIntMon.{u}) * bombelliGenM coordTGen.{u} = _
    rw [f12AlgEps_eq_obj1Mk, bombelliGenM_eq_obj1Mk, bombelliObj1Mk_mul, mul_one, one_mul]; rfl
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, ← bombelliObj1Mk_one_one (M := ZIntMon.{u})]
    simp [WithZero.exp_zero]; rfl
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, hval, bombelliObj1Mk_mul]
    congr 1 <;> apply ULift.ext
    · change WithZero.exp (2 * ((k : ℤ) : ZMod 4)) * WithZero.exp (2 : ZMod 4) = _
      rw [← WithZero.exp_add]; congr 1; push_cast; ring
    · change WithZero.exp (-(k : ℤ)) * WithZero.exp (-1 : ℤ) = _
      rw [← WithZero.exp_add]; congr 1; ring
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, hinv, bombelliObj1Mk_mul]
    have h2 : -(2 : ZMod 4) = 2 := by decide
    congr 1 <;> apply ULift.ext
    · change WithZero.exp (2 * ((-k : ℤ) : ZMod 4)) * WithZero.exp (2 : ZMod 4) = _
      rw [← WithZero.exp_add]; congr 1
      calc 2 * ((-k : ℤ) : ZMod 4) + 2 = 2 * ((-k : ℤ) : ZMod 4) - 2 := by
            rw [sub_eq_add_neg, h2]
        _ = 2 * (((-k : ℤ) - 1 : ℤ) : ZMod 4) := by push_cast; ring
    · change WithZero.exp (-(-k : ℤ)) * WithZero.exp (1 : ℤ) = _
      rw [← WithZero.exp_add]; congr 1; ring

/-- Explicit level-$k$ formula for `alphaGenericEndo` on nonzero basis elements:
`(a, n) ↦ (-a + 2n mod 4, -n)`. -/
@[simp, grind =] theorem alphaGenericEndo_app_mk {k : ℕ} (a : ZMod 4) (n : ℤ)
    (i : Fin (k + 1)) :
    alphaGenericEndo.{u}.toHom.toHom.app k
        (SphericalElem.mk
          (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp a)) (ULift.up (WithZero.exp n)))
          i) =
      SphericalElem.mk
        (MonoidWithZeroSmash.smashMk
          (ULift.up (WithZero.exp (-a + 2 * (n : ZMod 4)))) (ULift.up (WithZero.exp (-n))))
        i := by
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  dsimp only [alphaGenericEndo]; rw [bombelliHomEquiv_symm_app_mk, zIntHomEquiv_symm_exp]
  have hej : f12AlgEps xAlgGeneric.{u} * bombelliGenJ ZIntMon.{u} =
      bombelliObj1Mk (ULift.up (WithZero.exp (3 : ZMod 4))) (1 : ZIntMon.{u}) := by
    rw [f12AlgEps_eq_obj1Mk, bombelliGenJ_eq_obj1Mk, bombelliObj1Mk_mul, mul_one]; congr 1
  have hpow : (f12AlgEps xAlgGeneric.{u} * bombelliGenJ ZIntMon.{u}) ^ a.val =
      bombelliObj1Mk (ULift.up (WithZero.exp (-a))) (1 : ZIntMon.{u}) := by
    rw [hej, bombelliObj1Mk_pow, one_pow]; congr 1; apply ULift.ext
    have h3 : (3 : ZMod 4) = -1 := by decide
    change (WithZero.exp (3 : ZMod 4)) ^ a.val = WithZero.exp (-a)
    rw [← WithZero.exp_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val, h3]; ring_nf
  rw [hpow, alphaGenericCoordUnit_zpow, bombelliObj1Mk_mul, one_mul]
  change xAlgGeneric.{u}.toSAlgebra.map (SegalGammaOp.elemMap i)
      (SphericalElem.mk (MonoidWithZeroSmash.smashMk _ _) (0 : Fin 1).succ) = _
  rw [show xAlgGeneric.{u}.toSAlgebra.map =
      (sphericalSAlgebra (MonoidWithZeroSmash BombelliMu4.{u} ZIntMon.{u})).map from rfl,
    sphericalSAlgebra_map, SphericalElem.map_mk]
  have hmap : SegalGammaOp.elemMap i (0 : Fin 1).succ = i := rfl
  rw [hmap]; congr 2

/-- Involutivity of `alphaGenericEndo`: $\alpha^* \circ \alpha^* = \mathrm{id}$ on
$\mathcal{O}(\Omega)$. -/
@[simp, grind =] theorem alphaGenericEndo_comp_self :
    alphaGenericEndo.{u} ≫ alphaGenericEndo.{u} = 𝟙 xAlgGeneric.{u} := by
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  apply (bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u}).injective
  rw [bombelliHomEquiv_comp_right]; apply Prod.ext
  · apply (zIntHomEquiv xAlgGeneric.{u}.toSAlgebra.Obj1).injective; apply Units.ext; dsimp only
    rw [zIntHomEquiv_apply_val, zIntHomEquiv_apply_val, MonoidWithZeroHom.comp_apply,
      alphaGenericEndo_coordTGen, map_mul, f12AlgEps_map]
    have hinv : alphaGenericEndo.{u}.toHom.toObj1Hom (bombelliGenM (coordTGen.{u}⁻¹)) =
        (bombelliHomEquiv ZIntMon.{u} xAlgGeneric.{u} alphaGenericEndo.{u}).1
          (coordTGen.{u}⁻¹) :=
      SAlgebra.Obj1.ext (by
        rw [bombelliHomEquiv_apply_fst, SAlgebra.Hom.toObj1Hom_apply, bombelliGenM_val])
    rw [hinv, alphaGenericEndo_coordTGen_inv, ← mul_assoc, ← sq, f12AlgEps_sq, one_mul]
    exact SAlgebra.Obj1.ext (by rw [bombelliHomEquiv_apply_fst, bombelliGenM_val]; rfl)
  · apply Subtype.ext; dsimp only; rw [bombelliHomEquiv_apply_snd, bombelliHomEquiv_apply_snd]
    change alphaGenericEndo.{u}.toHom.toObj1Hom
        (alphaGenericEndo.{u}.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u})) =
      (𝟙 xAlgGeneric.{u} : xAlgGeneric.{u} ⟶ xAlgGeneric.{u}).toHom.toObj1Hom
        (bombelliGenJ ZIntMon.{u})
    rw [alphaGenericEndo_genJ, map_mul, f12AlgEps_map, alphaGenericEndo_genJ, ← mul_assoc, ← sq,
      f12AlgEps_sq, one_mul]; rfl

/-- Restriction compatibility on $\Omega_-$: $\rho_+ \circ \alpha_+^* = \alpha^* \circ \rho_-$. -/
@[simp, grind =] theorem alphaPlusHom_comp_xRhoPlus :
    alphaPlusHom.{u} ≫ xRhoPlus.{u} = xRhoMinus.{u} ≫ alphaGenericEndo.{u} := by
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  apply (bombelliHomEquiv ZLe0Mon.{u} xAlgGeneric.{u}).injective
  rw [bombelliHomEquiv_comp_right, xRhoMinus_def, bombelliHomEquiv_comp_bombelliMap_true]
  apply Prod.ext
  · apply (zGe0HomEquiv xAlgGeneric.{u}.toSAlgebra.Obj1).injective; dsimp only
    rw [zGe0HomEquiv_apply, zGe0HomEquiv_apply, MonoidWithZeroHom.comp_apply,
      MonoidWithZeroHom.comp_apply, show coordTPlus.{u} = coordTMinus.{u} from rfl,
      alphaPlusHom_coordTMinus, map_mul, f12AlgEps_map, zLe0ToZ_coordTMinus,
      alphaGenericEndo_coordTGen_inv]
    congr 1; apply SAlgebra.Obj1.ext
    rw [SAlgebra.Hom.toObj1Hom_apply, bombelliGenM_val, bombelliGenM_val, xRhoPlus_def]
    change (bombelliMap zGe0ToZ.{u} false).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp (0 : ZMod 4)))
          coordTPlus.{u}) (0 : Fin 1).succ) = _
    rw [bombelliMap_app_mk_false, zGe0ToZ_coordTPlus]; rfl
  · apply Subtype.ext; dsimp only; rw [bombelliHomEquiv_apply_snd, bombelliHomEquiv_apply_snd]
    change xRhoPlus.{u}.toHom.toObj1Hom
        (alphaPlusHom.{u}.toHom.toObj1Hom (bombelliGenJ ZLe0Mon.{u})) =
      f12AlgEps xAlgGeneric.{u} * alphaGenericEndo.{u}.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u})
    rw [alphaPlusHom_genJ, xRhoPlus_genJ, alphaGenericEndo_genJ, ← mul_assoc, ← sq, f12AlgEps_sq,
      one_mul]

/-- Restriction compatibility on $\Omega_+$: $\rho_- \circ \alpha_-^* = \alpha^* \circ \rho_+$. -/
@[simp, grind =] theorem alphaMinusHom_comp_xRhoMinus :
    alphaMinusHom.{u} ≫ xRhoMinus.{u} = xRhoPlus.{u} ≫ alphaGenericEndo.{u} := by
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  apply (bombelliHomEquiv ZGe0Mon.{u} xAlgGeneric.{u}).injective
  rw [bombelliHomEquiv_comp_right, xRhoPlus_def, bombelliHomEquiv_comp_bombelliMap_false]
  apply Prod.ext
  · apply (zGe0HomEquiv xAlgGeneric.{u}.toSAlgebra.Obj1).injective; dsimp only
    rw [zGe0HomEquiv_apply, zGe0HomEquiv_apply, MonoidWithZeroHom.comp_apply,
      MonoidWithZeroHom.comp_apply, alphaMinusHom_coordTPlus, map_mul, f12AlgEps_map,
      zGe0ToZ_coordTPlus, alphaGenericEndo_coordTGen]
    congr 1; apply SAlgebra.Obj1.ext
    rw [SAlgebra.Hom.toObj1Hom_apply, bombelliGenM_val, bombelliGenM_val, xRhoMinus_def]
    change (bombelliMap zLe0ToZ.{u} true).toHom.toHom.app 1
        (SphericalElem.mk (MonoidWithZeroSmash.smashMk (ULift.up (WithZero.exp (0 : ZMod 4)))
          coordTMinus.{u}) (0 : Fin 1).succ) = _
    rw [bombelliMap_app_mk_true, neg_zero, zLe0ToZ_coordTMinus]; rfl
  · apply Subtype.ext; dsimp only; rw [bombelliHomEquiv_apply_snd, bombelliHomEquiv_apply_snd]
    change xRhoMinus.{u}.toHom.toObj1Hom
        (alphaMinusHom.{u}.toHom.toObj1Hom (bombelliGenJ ZGe0Mon.{u})) =
      alphaGenericEndo.{u}.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u})
    rw [alphaMinusHom_genJ, xRhoMinus_genJ, alphaGenericEndo_genJ]

/-- Global section involution $\alpha^* : \mathcal{O}(\mathcal{X}) \to \mathcal{O}(\mathcal{X})$
exchanging the two chart coordinates via $\alpha_+^*$ and $\alpha_-^*$. -/
def alphaTopEndo : xAlgTop.{u} ⟶ xAlgTop.{u} :=
  CommSAlgebraOver.pullbackLift xRhoPlus.{u} xRhoMinus.{u}
    (CommSAlgebraOver.pullbackSnd xRhoPlus.{u} xRhoMinus.{u} ≫ alphaPlusHom.{u})
    (CommSAlgebraOver.pullbackFst xRhoPlus.{u} xRhoMinus.{u} ≫ alphaMinusHom.{u})
    (by
      rw [Category.assoc, alphaPlusHom_comp_xRhoPlus, Category.assoc, alphaMinusHom_comp_xRhoMinus,
        ← Category.assoc, ← Category.assoc,
        CommSAlgebraOver.pullbackFst_comp_eq_pullbackSnd_comp])

@[simp, grind =] theorem alphaTopEndo_comp_fst :
    alphaTopEndo.{u} ≫ CommSAlgebraOver.pullbackFst xRhoPlus.{u} xRhoMinus.{u} =
      CommSAlgebraOver.pullbackSnd xRhoPlus.{u} xRhoMinus.{u} ≫ alphaPlusHom.{u} :=
  CommSAlgebraOver.pullbackLift_comp_fst _ _ _ _ _

@[simp, grind =] theorem alphaTopEndo_comp_snd :
    alphaTopEndo.{u} ≫ CommSAlgebraOver.pullbackSnd xRhoPlus.{u} xRhoMinus.{u} =
      CommSAlgebraOver.pullbackFst xRhoPlus.{u} xRhoMinus.{u} ≫ alphaMinusHom.{u} :=
  CommSAlgebraOver.pullbackLift_comp_snd _ _ _ _ _

/-- Involutivity of `alphaTopEndo`: $\alpha^* \circ \alpha^* = \mathrm{id}$ on
$\mathcal{O}(\mathcal{X})$. -/
@[simp, grind =] theorem alphaTopEndo_comp_self :
    alphaTopEndo.{u} ≫ alphaTopEndo.{u} = 𝟙 xAlgTop.{u} := by
  apply CommSAlgebraOver.hom_ext; intro k p; apply Subtype.ext; apply Prod.ext
  · change (alphaTopEndo.{u} ≫ alphaTopEndo.{u} ≫
        CommSAlgebraOver.pullbackFst xRhoPlus.{u} xRhoMinus.{u}).toHom.toHom.app k p = p.1.1
    rw [alphaTopEndo_comp_fst, ← Category.assoc, alphaTopEndo_comp_snd, Category.assoc,
      alphaMinusHom_comp_alphaPlusHom, Category.comp_id]; rfl
  · change (alphaTopEndo.{u} ≫ alphaTopEndo.{u} ≫
        CommSAlgebraOver.pullbackSnd xRhoPlus.{u} xRhoMinus.{u}).toHom.toHom.app k p = p.1.2
    rw [alphaTopEndo_comp_snd, ← Category.assoc, alphaTopEndo_comp_fst, Category.assoc,
      alphaPlusHom_comp_alphaMinusHom, Category.comp_id]; rfl

private def isoF12BaseOfBijective (A : CommSAlgebraOver spmSAlgebraU.{u})
    (hinj : ∀ k : ℕ, Function.Injective (A.structureHom.toHom.app k))
    (hsurj : ∀ k : ℕ, Function.Surjective (A.structureHom.toHom.app k)) :
    A ≅ f12Base.{u} := by
  let e : ∀ k : ℕ, spmSAlgebraU.{u}.obj k ≃ A.toSAlgebra.obj k :=
    fun k ↦ Equiv.ofBijective (A.structureHom.toHom.app k) ⟨hinj k, hsurj k⟩
  have hsymm : ∀ (k : ℕ) (w : spmSAlgebraU.{u}.obj k),
      (e k).symm (A.structureHom.toHom.app k w) = w := fun k w ↦ (e k).left_inv w
  have happ : ∀ (k : ℕ) (p : A.toSAlgebra.obj k),
      A.structureHom.toHom.app k ((e k).symm p) = p := fun k p ↦ (e k).right_inv p
  let invHom : A ⟶ f12Base.{u} :=
    CommSAlgebraOver.homMk
      { toHom := SModule.homMk (fun k p ↦ f12Base.{u}.structureHom.toHom.app k ((e k).symm p))
          (fun k ↦ by
            rw [show (e k).symm (A.toSAlgebra.zero k) = spmSAlgebraU.{u}.zero k from
              hinj k (by rw [happ, SModule.app_zero]), SModule.app_zero])
          (fun f p ↦ by
            rw [show (e _).symm (A.toSAlgebra.map f p) = spmSAlgebraU.{u}.map f ((e _).symm p)
              from hinj _ (by rw [happ, SModule.naturality, happ]), SModule.naturality])
        map_one := by
          change f12Base.{u}.structureHom.toHom.app 1 ((e 1).symm A.toSAlgebra.one) = _
          rw [show (e 1).symm A.toSAlgebra.one = spmSAlgebraU.{u}.one from
            hinj 1 (by rw [happ, A.structureHom.map_one]), f12Base.{u}.structureHom.map_one]
        map_mul := fun x y ↦ by
          change f12Base.{u}.structureHom.toHom.app _ ((e _).symm (A.toSAlgebra.mul x y)) =
            f12Base.{u}.toSAlgebra.mul (f12Base.{u}.structureHom.toHom.app _ ((e _).symm x))
              (f12Base.{u}.structureHom.toHom.app _ ((e _).symm y))
          rw [show (e _).symm (A.toSAlgebra.mul x y) =
              spmSAlgebraU.{u}.mul ((e _).symm x) ((e _).symm y) from
            hinj _ (by rw [happ, A.structureHom.map_mul, happ, happ]),
            f12Base.{u}.structureHom.map_mul] }
      (SAlgebra.hom_ext fun k w ↦ by
        change f12Base.{u}.structureHom.toHom.app k ((e k).symm (A.structureHom.toHom.app k w)) = _
        rw [hsymm k w])
  exact
    { hom := invHom, inv := spmBaseOverInitialHom A
      hom_inv_id := CommSAlgebraOver.hom_ext fun k p ↦ by
        change (spmBaseOverInitialHom A).toHom.toHom.app k
            (f12Base.{u}.structureHom.toHom.app k ((e k).symm p)) = p
        have hst := congrArg (fun ψ : spmSAlgebraU.{u} ⟶ A.toSAlgebra ↦
            ψ.toHom.app k ((e k).symm p)) (spmBaseOverInitialHom A).map_structure
        exact hst.trans (happ k p)
      inv_hom_id := by
        rw [spmBaseOver_hom_eq_initialHom f12Base.{u} (_ ≫ _)]
        exact (spmBaseOver_hom_eq_initialHom f12Base.{u} (𝟙 f12Base.{u})).symm }

private lemma xAlgGeneric_fixed_surj {k : ℕ} (x : xAlgGeneric.{u}.toSAlgebra.obj k)
    (hx : alphaGenericEndo.{u}.toHom.toHom.app k x = x) :
    ∃ w : spmSAlgebraU.{u}.obj k, xAlgGeneric.{u}.structureHom.toHom.app k w = x := by
  obtain ⟨s, i, rfl⟩ := SphericalElem.exists_mk x
  obtain ⟨c, m, rfl⟩ := MonoidWithZeroSmash.exists_smashMk s
  by_cases h0 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i =
      SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} ZIntMon.{u}) k
  · refine ⟨spmSAlgebraU.{u}.zero k, ?_⟩; rw [SModule.app_zero, h0]; rfl
  · rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff] at h0
    push Not at h0; rcases h0 with ⟨⟨hc, hm⟩, hi⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
    rcases c with ⟨c⟩; cases c with
    | zero => exact False.elim (hc rfl)
    | coe a =>
      have ha : (ULift.up (a : WithZero (Multiplicative (ZMod 4))) : BombelliMu4.{u}) =
          ULift.up (WithZero.exp (Multiplicative.toAdd a)) :=
        ULift.ext (by rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd])
      rcases m with ⟨m⟩; cases m with
      | zero => exact False.elim (hm rfl)
      | coe n =>
        have hn : (ULift.up (n : WithZero (Multiplicative ℤ)) : ZIntMon.{u}) =
            ULift.up (WithZero.exp (Multiplicative.toAdd n)) :=
          ULift.ext (by rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd])
        rw [ha, hn] at hx ⊢; rw [alphaGenericEndo_app_mk] at hx
        obtain ⟨hc_eq, hm_eq, _⟩ := sphericalSmash_mk_inj
          (fun h ↦ WithZero.exp_ne_zero (congrArg ULift.down h))
          (fun h ↦ WithZero.exp_ne_zero (congrArg ULift.down h)) (Fin.succ_ne_zero j) hx
        have hn0 : Multiplicative.toAdd n = 0 := by
          have := WithZero.exp_injective (congrArg ULift.down hm_eq); omega
        have haz : -Multiplicative.toAdd a + 2 * ((Multiplicative.toAdd n : ℤ) : ZMod 4) =
            Multiplicative.toAdd a := WithZero.exp_injective (congrArg ULift.down hc_eq)
        rw [hn0, Int.cast_zero, mul_zero, add_zero] at haz
        rcases (by decide : ∀ z : ZMod 4, -z = z → z = 0 ∨ z = 2)
            (Multiplicative.toAdd a) haz with ha0 | ha2
        · refine ⟨ULift.up (SpmElem.mkSign 1 j.succ), ?_⟩
          change (bombelliAlg ZIntMon.{u}).structureHom.toHom.app k _ = _
          rw [bombelliAlg_structureHom_mkSign, hn0, ha0]; rfl
        · refine ⟨ULift.up (SpmElem.mkSign (-1) j.succ), ?_⟩
          change (bombelliAlg ZIntMon.{u}).structureHom.toHom.app k _ = _
          rw [bombelliAlg_structureHom_mkSign, signToBombelliMu4_neg_one, hn0, ha2]; rfl

/-- Generic stalk collapse (`CC.tex:881-884`): the $\alpha$-fixed subalgebra of
$\mathcal{O}(\Omega)$ is canonically isomorphic to $\mathbf{F}_{1^2}$. -/
def alphaGenericFixedIsoF12 :
    CommSAlgebraOver.fixedSubalgebra xAlgGeneric.{u} {alphaGenericEndo.{u}} ≅ f12Base.{u} :=
  isoF12BaseOfBijective (CommSAlgebraOver.fixedSubalgebra xAlgGeneric.{u} {alphaGenericEndo.{u}})
    (fun k _ _ hw ↦ bombelliAlg_structureHom_inj (M := ZIntMon.{u}) k (congrArg Subtype.val hw))
    (fun k p ↦ by
      obtain ⟨w, hw⟩ := xAlgGeneric_fixed_surj p.1 (p.2 alphaGenericEndo.{u} rfl)
      exact ⟨w, Subtype.ext hw⟩)

@[simp] theorem alphaGenericFixedIsoF12_inv :
    alphaGenericFixedIsoF12.{u}.inv =
      spmBaseOverInitialHom
        (CommSAlgebraOver.fixedSubalgebra xAlgGeneric.{u} {alphaGenericEndo.{u}}) := by rfl

private lemma zGe0ToZ_injective : Function.Injective (zGe0ToZ.{u} : ZGe0Mon.{u} → ZIntMon.{u}) := by
  intro u₁ u₂ hu; rcases u₁ with ⟨u₁⟩; rcases u₂ with ⟨u₂⟩; apply ULift.ext
  cases u₁ with
  | zero => cases u₂ with
    | zero => rfl
    | coe b₂ =>
      exfalso; change zGe0ToZ.{u} 0 = _ at hu; rw [map_zero, zGe0ToZ_apply_coe] at hu
      exact WithZero.coe_ne_zero (congrArg ULift.down hu).symm
  | coe b₁ => cases u₂ with
    | zero =>
      exfalso; change _ = zGe0ToZ.{u} 0 at hu; rw [map_zero, zGe0ToZ_apply_coe] at hu
      exact WithZero.coe_ne_zero (congrArg ULift.down hu)
    | coe b₂ =>
      rw [zGe0ToZ_apply_coe, zGe0ToZ_apply_coe] at hu
      have hadd := Multiplicative.ofAdd.injective (WithZero.coe_inj.mp (congrArg ULift.down hu))
      have hnat : Multiplicative.toAdd b₁ = Multiplicative.toAdd b₂ := by omega
      exact congrArg (WithZero.coe : Multiplicative ℕ → _) (Multiplicative.toAdd.injective hnat)

private lemma xRhoPlus_injective (k : ℕ) :
    Function.Injective (xRhoPlus.{u}.toHom.toHom.app k) := by
  intro x₁ x₂ hx
  obtain ⟨s₁, i₁, rfl⟩ := SphericalElem.exists_mk x₁
  obtain ⟨s₂, i₂, rfl⟩ := SphericalElem.exists_mk x₂
  obtain ⟨c₁, m₁, rfl⟩ := MonoidWithZeroSmash.exists_smashMk s₁
  obtain ⟨c₂, m₂, rfl⟩ := MonoidWithZeroSmash.exists_smashMk s₂
  have happ : ∀ (c : BombelliMu4.{u}) (m : ZGe0Mon.{u}) (i : Fin (k + 1)),
      xRhoPlus.{u}.toHom.toHom.app k (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i) =
        SphericalElem.mk (MonoidWithZeroSmash.smashMk c (zGe0ToZ.{u} m)) i := by
    intro c m i; rcases c with ⟨c⟩; cases c with
    | zero =>
      rw [show (ULift.up (0 : WithZero (Multiplicative (ZMod 4))) : BombelliMu4.{u}) = 0 from rfl,
        MonoidWithZeroSmash.smashMk_zero_left, SphericalElem.mk_zero_left,
        MonoidWithZeroSmash.smashMk_zero_left, SphericalElem.mk_zero_left]
      change xRhoPlus.{u}.toHom.toHom.app k ((bombelliAlg ZGe0Mon.{u}).toSAlgebra.zero k) =
        (bombelliAlg ZIntMon.{u}).toSAlgebra.zero k
      exact SModule.app_zero xRhoPlus.{u}.toHom.toHom k
    | coe a =>
      have ha : (ULift.up (a : WithZero (Multiplicative (ZMod 4))) : BombelliMu4.{u}) =
          ULift.up (WithZero.exp (Multiplicative.toAdd a)) :=
        ULift.ext (by rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd])
      rw [ha, xRhoPlus_def, bombelliMap_app_mk_false]
  rw [happ, happ] at hx
  have hz0 : ∀ m : ZGe0Mon.{u}, zGe0ToZ.{u} m = 0 ↔ m = 0 := fun m ↦
    ⟨fun h ↦ zGe0ToZ_injective (h.trans (map_zero zGe0ToZ.{u}).symm), fun h ↦ h ▸ map_zero _⟩
  by_cases h0 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ m₁) i₁ =
      SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} ZGe0Mon.{u}) k
  · rw [h0]; symm
    have hx0 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ (zGe0ToZ.{u} m₁)) i₁ =
        SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} ZIntMon.{u}) k := by
      rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff] at h0 ⊢
      rcases h0 with (hc | hm) | hi
      exacts [Or.inl (Or.inl hc), Or.inl (Or.inr (by rw [hm, map_zero])), Or.inr hi]
    have hx' : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ (zGe0ToZ.{u} m₂)) i₂ =
        SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} ZIntMon.{u}) k :=
      hx.symm.trans (by change _ = (bombelliAlg ZIntMon.{u}).toSAlgebra.zero k; exact hx0)
    rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff, hz0] at hx'
    change SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ m₂) i₂ =
      SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} ZGe0Mon.{u}) k
    rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff]; exact hx'
  · rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff] at h0; push Not at h0
    obtain ⟨hc_eq, hm_eq, hi_eq⟩ := sphericalSmash_mk_inj h0.1.1 (mt (hz0 m₁).mp h0.1.2) h0.2 hx
    subst hc_eq; rw [zGe0ToZ_injective hm_eq, hi_eq]

private lemma zLe0ToZ_injective : Function.Injective (zLe0ToZ.{u} : ZLe0Mon.{u} → ZIntMon.{u}) := by
  intro u₁ u₂ hu; rcases u₁ with ⟨u₁⟩; rcases u₂ with ⟨u₂⟩; apply ULift.ext
  cases u₁ with
  | zero => cases u₂ with
    | zero => rfl
    | coe b₂ =>
      exfalso; change zLe0ToZ.{u} 0 = _ at hu; rw [map_zero, zLe0ToZ_apply_coe] at hu
      exact WithZero.coe_ne_zero (congrArg ULift.down hu).symm
  | coe b₁ => cases u₂ with
    | zero =>
      exfalso; change _ = zLe0ToZ.{u} 0 at hu; rw [map_zero, zLe0ToZ_apply_coe] at hu
      exact WithZero.coe_ne_zero (congrArg ULift.down hu)
    | coe b₂ =>
      rw [zLe0ToZ_apply_coe, zLe0ToZ_apply_coe] at hu
      have hadd := Multiplicative.ofAdd.injective (WithZero.coe_inj.mp (congrArg ULift.down hu))
      have hnat : Multiplicative.toAdd b₁ = Multiplicative.toAdd b₂ := by omega
      exact congrArg (WithZero.coe : Multiplicative ℕ → _) (Multiplicative.toAdd.injective hnat)

/-- Level-wise injectivity of the restriction morphism
$\rho_- : \mathcal{O}(\Omega_-) \to \mathcal{O}(\Omega)$. -/
theorem xRhoMinus_injective (k : ℕ) :
    Function.Injective (xRhoMinus.{u}.toHom.toHom.app k) := by
  intro x₁ x₂ hx
  obtain ⟨s₁, i₁, rfl⟩ := SphericalElem.exists_mk x₁
  obtain ⟨s₂, i₂, rfl⟩ := SphericalElem.exists_mk x₂
  obtain ⟨c₁, m₁, rfl⟩ := MonoidWithZeroSmash.exists_smashMk s₁
  obtain ⟨c₂, m₂, rfl⟩ := MonoidWithZeroSmash.exists_smashMk s₂
  let negMu4 : BombelliMu4.{u} → BombelliMu4.{u} := fun c ↦
    match c.down with
    | 0 => 0
    | (a : Multiplicative (ZMod 4)) => ULift.up (WithZero.exp (-Multiplicative.toAdd a))
  have hneg_zero : ∀ c : BombelliMu4.{u}, negMu4 c = 0 ↔ c = 0 := by
    intro c; rcases c with ⟨c⟩; cases c with
    | zero => exact iff_of_true rfl rfl
    | coe a =>
      exact iff_of_false (fun h ↦ WithZero.exp_ne_zero (congrArg ULift.down h))
        (fun h ↦ WithZero.coe_ne_zero (congrArg ULift.down h))
  have hneg_inj : Function.Injective negMu4 := by
    intro c₁ c₂ hc; rcases c₁ with ⟨c₁⟩; rcases c₂ with ⟨c₂⟩; apply ULift.ext
    cases c₁ with
    | zero => cases c₂ with
      | zero => rfl
      | coe a₂ => exact False.elim (WithZero.exp_ne_zero (congrArg ULift.down hc).symm)
    | coe a₁ => cases c₂ with
      | zero => exact False.elim (WithZero.exp_ne_zero (congrArg ULift.down hc))
      | coe a₂ =>
        have ha : -Multiplicative.toAdd a₁ = -Multiplicative.toAdd a₂ :=
          WithZero.exp_injective (congrArg ULift.down hc)
        exact congrArg (WithZero.coe : Multiplicative (ZMod 4) → _)
          (Multiplicative.toAdd.injective (neg_inj.mp ha))
  have happ : ∀ (c : BombelliMu4.{u}) (m : ZLe0Mon.{u}) (i : Fin (k + 1)),
      xRhoMinus.{u}.toHom.toHom.app k (SphericalElem.mk (MonoidWithZeroSmash.smashMk c m) i) =
        SphericalElem.mk (MonoidWithZeroSmash.smashMk (negMu4 c) (zLe0ToZ.{u} m)) i := by
    intro c m i; rcases c with ⟨c⟩; cases c with
    | zero =>
      rw [show (ULift.up (0 : WithZero (Multiplicative (ZMod 4))) : BombelliMu4.{u}) = 0 from rfl,
        show negMu4 0 = 0 from rfl,
        MonoidWithZeroSmash.smashMk_zero_left, SphericalElem.mk_zero_left,
        MonoidWithZeroSmash.smashMk_zero_left, SphericalElem.mk_zero_left]
      change xRhoMinus.{u}.toHom.toHom.app k ((bombelliAlg ZLe0Mon.{u}).toSAlgebra.zero k) =
        (bombelliAlg ZIntMon.{u}).toSAlgebra.zero k
      exact SModule.app_zero xRhoMinus.{u}.toHom.toHom k
    | coe a =>
      have ha : (ULift.up (a : WithZero (Multiplicative (ZMod 4))) : BombelliMu4.{u}) =
          ULift.up (WithZero.exp (Multiplicative.toAdd a)) :=
        ULift.ext (by rw [WithZero.exp_eq_coe_ofAdd, ofAdd_toAdd])
      rw [ha, xRhoMinus_def, bombelliMap_app_mk_true]; rfl
  rw [happ, happ] at hx
  have hz0 : ∀ m : ZLe0Mon.{u}, zLe0ToZ.{u} m = 0 ↔ m = 0 := fun m ↦
    ⟨fun h ↦ zLe0ToZ_injective (h.trans (map_zero zLe0ToZ.{u}).symm), fun h ↦ h ▸ map_zero _⟩
  by_cases h0 : SphericalElem.mk (MonoidWithZeroSmash.smashMk c₁ m₁) i₁ =
      SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} ZLe0Mon.{u}) k
  · rw [h0]; symm
    have hx0 : SphericalElem.mk (MonoidWithZeroSmash.smashMk (negMu4 c₁) (zLe0ToZ.{u} m₁)) i₁ =
        SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} ZIntMon.{u}) k := by
      rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff] at h0 ⊢
      rcases h0 with (hc | hm) | hi
      exacts [Or.inl (Or.inl ((hneg_zero c₁).mpr hc)),
        Or.inl (Or.inr (by rw [hm, map_zero])), Or.inr hi]
    have hx' : SphericalElem.mk (MonoidWithZeroSmash.smashMk (negMu4 c₂) (zLe0ToZ.{u} m₂)) i₂ =
        SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} ZIntMon.{u}) k :=
      hx.symm.trans (by change _ = (bombelliAlg ZIntMon.{u}).toSAlgebra.zero k; exact hx0)
    rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff, hneg_zero,
      hz0] at hx'
    change SphericalElem.mk (MonoidWithZeroSmash.smashMk c₂ m₂) i₂ =
      SphericalElem.zero (MonoidWithZeroSmash BombelliMu4.{u} ZLe0Mon.{u}) k
    rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff]; exact hx'
  · rw [SphericalElem.mk_eq_zero_iff, MonoidWithZeroSmash.smashMk_eq_zero_iff] at h0; push Not at h0
    obtain ⟨hc_eq, hm_eq, hi_eq⟩ := sphericalSmash_mk_inj
      (mt (hneg_zero c₁).mp h0.1.1) (mt (hz0 m₁).mp h0.1.2) h0.2 hx
    rw [hneg_inj hc_eq, zLe0ToZ_injective hm_eq, hi_eq]

/-- Uniqueness of the affine chart extension $\alpha_+^* : \mathcal{O}(\Omega_-) \to
\mathcal{O}(\Omega_+)$ compatible with $\alpha^*$ on $\Omega$ (Definition 4.1,
`CC.tex:808-817`). -/
theorem alphaPlusHom_unique (f : xAlgMinus.{u} ⟶ xAlgPlus.{u})
    (hf : f ≫ xRhoPlus.{u} = xRhoMinus.{u} ≫ alphaGenericEndo.{u}) :
    f = alphaPlusHom.{u} := by
  have heq : f ≫ xRhoPlus.{u} = alphaPlusHom.{u} ≫ xRhoPlus.{u} :=
    hf.trans alphaPlusHom_comp_xRhoPlus.symm
  refine CommSAlgebraOver.hom_ext fun k x ↦ xRhoPlus_injective k ?_
  exact congrArg (fun ψ : xAlgMinus.{u} ⟶ xAlgGeneric.{u} ↦ ψ.toHom.toHom.app k x) heq

/-- Uniqueness of the affine chart extension $\alpha_-^* : \mathcal{O}(\Omega_+) \to
\mathcal{O}(\Omega_-)$ compatible with $\alpha^*$ on $\Omega$ (Definition 4.1,
`CC.tex:808-817`). -/
theorem alphaMinusHom_unique (g : xAlgPlus.{u} ⟶ xAlgMinus.{u})
    (hg : g ≫ xRhoMinus.{u} = xRhoPlus.{u} ≫ alphaGenericEndo.{u}) :
    g = alphaMinusHom.{u} := by
  have heq : g ≫ xRhoMinus.{u} = alphaMinusHom.{u} ≫ xRhoMinus.{u} :=
    hg.trans alphaMinusHom_comp_xRhoMinus.symm
  refine CommSAlgebraOver.hom_ext fun k x ↦ xRhoMinus_injective k ?_
  exact congrArg (fun ψ : xAlgPlus.{u} ⟶ xAlgGeneric.{u} ↦ ψ.toHom.toHom.app k x) heq

/-- Uniqueness of $\alpha^*(J) = \epsilon J = J^{-1}$ from compatibility with $\alpha_+^*$
(Eq. (12), `CC.tex:849-853`). -/
theorem alphaGeneric_genJ_unique_of_plus_compat (Φ : xAlgGeneric.{u} ⟶ xAlgGeneric.{u})
    (hΦ : alphaPlusHom.{u} ≫ xRhoPlus.{u} = xRhoMinus.{u} ≫ Φ) :
    Φ.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u}) =
      f12AlgEps xAlgGeneric.{u} * bombelliGenJ ZIntMon.{u} := by
  let _ : CommMonoidWithZero xAlgGeneric.{u}.toSAlgebra.Obj1 :=
    SAlgebra.commMonoidWithZeroObj1 xAlgGeneric.{u}.toSAlgebra xAlgGeneric.{u}.isComm
  have hJ := congrArg
    (fun ψ : xAlgMinus.{u} ⟶ xAlgGeneric.{u} ↦ ψ.toHom.toObj1Hom (bombelliGenJ ZLe0Mon.{u})) hΦ
  change xRhoPlus.{u}.toHom.toObj1Hom
      (alphaPlusHom.{u}.toHom.toObj1Hom (bombelliGenJ ZLe0Mon.{u})) =
    Φ.toHom.toObj1Hom (xRhoMinus.{u}.toHom.toObj1Hom (bombelliGenJ ZLe0Mon.{u})) at hJ
  rw [alphaPlusHom_genJ, xRhoPlus_genJ, xRhoMinus_genJ, map_mul, f12AlgEps_map] at hJ
  calc Φ.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u})
      = (f12AlgEps xAlgGeneric.{u} ^ 2) * Φ.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u}) := by
        rw [f12AlgEps_sq, one_mul]
    _ = f12AlgEps xAlgGeneric.{u} *
          (f12AlgEps xAlgGeneric.{u} * Φ.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u})) := by
        rw [sq, mul_assoc]
    _ = f12AlgEps xAlgGeneric.{u} * bombelliGenJ ZIntMon.{u} := by rw [← hJ]

/-- Uniqueness of $\alpha^*(J) = \epsilon J = J^{-1}$ from compatibility with $\alpha_-^*$
(Eq. (12), `CC.tex:849-853`). -/
theorem alphaGeneric_genJ_unique_of_minus_compat (Φ : xAlgGeneric.{u} ⟶ xAlgGeneric.{u})
    (hΦ : alphaMinusHom.{u} ≫ xRhoMinus.{u} = xRhoPlus.{u} ≫ Φ) :
    Φ.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u}) =
      f12AlgEps xAlgGeneric.{u} * bombelliGenJ ZIntMon.{u} := by
  have hJ := congrArg
    (fun ψ : xAlgPlus.{u} ⟶ xAlgGeneric.{u} ↦ ψ.toHom.toObj1Hom (bombelliGenJ ZGe0Mon.{u})) hΦ
  change xRhoMinus.{u}.toHom.toObj1Hom
      (alphaMinusHom.{u}.toHom.toObj1Hom (bombelliGenJ ZGe0Mon.{u})) =
    Φ.toHom.toObj1Hom (xRhoPlus.{u}.toHom.toObj1Hom (bombelliGenJ ZGe0Mon.{u})) at hJ
  rw [alphaMinusHom_genJ, xRhoMinus_genJ, xRhoPlus_genJ] at hJ
  exact hJ.symm

private lemma not_bombelliGenJ_in_structureHom_range :
    ¬ ∃ w : spmSAlgebraU.{u}.obj 1,
      xAlgGeneric.{u}.structureHom.toHom.app 1 w = (bombelliGenJ ZIntMon.{u}).val := by
  rintro ⟨⟨w⟩, hw⟩
  obtain ⟨c, i, rfl⟩ := SpmElem.exists_mkSign w
  rw [bombelliAlg_structureHom_mkSign, bombelliGenJ_val] at hw
  have h1ne : (1 : ZIntMon.{u}) ≠ 0 := fun h ↦ WithZero.coe_ne_zero (congrArg ULift.down h)
  obtain ⟨hc, _, _⟩ := sphericalSmash_mk_inj mu4J_ne_zero h1ne (Fin.succ_ne_zero 0) hw.symm
  cases c with
  | zero => exact mu4J_ne_zero (hc.trans (map_zero _))
  | pos =>
    have hcontra : (1 : ZMod 4) = 0 :=
      WithZero.exp_injective (congrArg ULift.down hc)
    exact (by decide : (1 : ZMod 4) ≠ 0) hcontra
  | neg =>
    have hcontra : (1 : ZMod 4) = 2 := by
      change mu4J = signToBombelliMu4 (-1) at hc
      rw [signToBombelliMu4_neg_one] at hc
      exact WithZero.exp_injective (congrArg ULift.down hc)
    exact (by decide : (1 : ZMod 4) ≠ 2) hcontra

/-- Arithmetic obstruction (`CC.tex:881-884`): if an endomorphism $\Phi$ of
$\mathcal{O}(\Omega)$ fixes $J$ (instead of sending $J \mapsto \epsilon J$), then the fixed
element $J$ does not lie in the image of the $\mathbf{F}_{1^2}$-structure map on the fixed
subalgebra. -/
theorem not_genJ_in_f12_image_of_fixes_genJ (Φ : xAlgGeneric.{u} ⟶ xAlgGeneric.{u})
    (hfix : Φ.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u}) = bombelliGenJ ZIntMon.{u}) :
    ¬ ∃ w : spmSAlgebraU.{u}.obj 1,
      (CommSAlgebraOver.fixedSubalgebra xAlgGeneric.{u} {Φ}).structureHom.toHom.app 1 w =
        ⟨(bombelliGenJ ZIntMon.{u}).val, fun φ hφ ↦ by
          obtain rfl : φ = Φ := hφ
          exact congrArg SAlgebra.Obj1.val hfix⟩ := by
  rintro ⟨w, hw⟩
  exact not_bombelliGenJ_in_structureHom_range ⟨w, congrArg Subtype.val hw⟩

/-- If an endomorphism $\Phi$ of $\mathcal{O}(\Omega)$ fixes $J$, then the fixed subalgebra
$\mathcal{O}(\Omega)^{\langle \Phi \rangle}$ contains a level-$1$ element outside the image of
$\mathbf{F}_{1^2}$, so the invariant generic stalk fails to collapse to $\mathbf{F}_{1^2}$
(`CC.tex:881-884`). -/
theorem exists_fixed_not_in_f12_of_fixes_genJ (Φ : xAlgGeneric.{u} ⟶ xAlgGeneric.{u})
    (hfix : Φ.toHom.toObj1Hom (bombelliGenJ ZIntMon.{u}) = bombelliGenJ ZIntMon.{u}) :
    ∃ x : (CommSAlgebraOver.fixedSubalgebra xAlgGeneric.{u} {Φ}).toSAlgebra.obj 1,
      x ∉ Set.range
        ((CommSAlgebraOver.fixedSubalgebra xAlgGeneric.{u} {Φ}).structureHom.toHom.app 1) :=
  ⟨⟨(bombelliGenJ ZIntMon.{u}).val, fun φ hφ ↦ by
      obtain rfl : φ = Φ := hφ
      exact congrArg SAlgebra.Obj1.val hfix⟩,
    not_genJ_in_f12_image_of_fixes_genJ Φ hfix⟩

/-- Global $\alpha$-fixed subalgebra of $\mathcal{O}(\mathcal{X})$ is canonically isomorphic to
$\mathbf{F}_{1^2}$. -/
def alphaTopFixedIsoF12 :
    CommSAlgebraOver.fixedSubalgebra xAlgTop.{u} {alphaTopEndo.{u}} ≅ f12Base.{u} :=
  isoF12BaseOfBijective (CommSAlgebraOver.fixedSubalgebra xAlgTop.{u} {alphaTopEndo.{u}})
    (fun k _ _ hw ↦ bombelliAlg_structureHom_inj (M := ZGe0Mon.{u}) k
      (congrArg (fun p ↦ p.1.1.1) hw))
    (fun k p ↦ by
      obtain ⟨⟨⟨xPlus, xMinus⟩, hcompat⟩, hfix⟩ := p
      have hsnd_fix : alphaMinusHom.{u}.toHom.toHom.app k xPlus = xMinus :=
        congrArg (fun q ↦ q.1.2) (hfix alphaTopEndo.{u} rfl)
      have hgen_fix : alphaGenericEndo.{u}.toHom.toHom.app k
          (xRhoPlus.{u}.toHom.toHom.app k xPlus) = xRhoPlus.{u}.toHom.toHom.app k xPlus := by
        have hcomp := congrArg (fun ψ : xAlgPlus.{u} ⟶ xAlgGeneric.{u} ↦ ψ.toHom.toHom.app k xPlus)
          alphaMinusHom_comp_xRhoMinus.{u}
        change xRhoMinus.{u}.toHom.toHom.app k (alphaMinusHom.{u}.toHom.toHom.app k xPlus) =
          alphaGenericEndo.{u}.toHom.toHom.app k (xRhoPlus.{u}.toHom.toHom.app k xPlus) at hcomp
        rw [← hcomp, hsnd_fix, ← hcompat]
      obtain ⟨w, hw⟩ := xAlgGeneric_fixed_surj (xRhoPlus.{u}.toHom.toHom.app k xPlus) hgen_fix
      have hst_plus : xRhoPlus.{u}.toHom.toHom.app k (xAlgPlus.{u}.structureHom.toHom.app k w) =
          xAlgGeneric.{u}.structureHom.toHom.app k w :=
        congrArg (fun ψ : spmSAlgebraU.{u} ⟶ xAlgGeneric.{u}.toSAlgebra ↦ ψ.toHom.app k w)
          xRhoPlus.{u}.map_structure
      have hxPlus : xPlus = xAlgPlus.{u}.structureHom.toHom.app k w :=
        xRhoPlus_injective k (hw.symm.trans hst_plus.symm)
      have hxMinus : xMinus = xAlgMinus.{u}.structureHom.toHom.app k w := by
        rw [← hsnd_fix, hxPlus]
        exact congrArg (fun ψ : spmSAlgebraU.{u} ⟶ xAlgMinus.{u}.toSAlgebra ↦ ψ.toHom.app k w)
          alphaMinusHom.{u}.map_structure
      exact ⟨w, Subtype.ext (Subtype.ext (Prod.ext hxPlus.symm hxMinus.symm))⟩)

@[simp] theorem alphaTopFixedIsoF12_inv :
    alphaTopFixedIsoF12.{u}.inv =
      spmBaseOverInitialHom
        (CommSAlgebraOver.fixedSubalgebra xAlgTop.{u} {alphaTopEndo.{u}}) := by rfl

/-! ### 3. Quotient sheaf $\mathcal{O}_\infty$ on Sierpiński space `Prop` -/

private inductive SierpinskiOpen : Type | bot | truePt | top deriving DecidableEq

private def sierpinskiOpenLe : SierpinskiOpen → SierpinskiOpen → Bool
  | SierpinskiOpen.bot, _ => true | _, SierpinskiOpen.top => true
  | SierpinskiOpen.truePt, SierpinskiOpen.truePt => true | _, _ => false

private def classifySierpinskiOpen (U : Opens (TopCat.of Prop)) : SierpinskiOpen := by
  classical
  exact if (True : Prop) ∈ U then
    if (False : Prop) ∈ U then SierpinskiOpen.top else SierpinskiOpen.truePt
  else SierpinskiOpen.bot

@[simp] private lemma classifySierpinskiOpen_bot :
    classifySierpinskiOpen ⊥ = SierpinskiOpen.bot := by
  dsimp only [classifySierpinskiOpen]
  classical
  simp

@[simp] private lemma classifySierpinskiOpen_true :
    classifySierpinskiOpen ⟨{True}, isOpen_singleton_true⟩ = SierpinskiOpen.truePt := by
  dsimp only [classifySierpinskiOpen]
  classical
  have ht : (True : Prop) ∈ ({True} : Set Prop) := rfl
  have hf : (False : Prop) ∉ ({True} : Set Prop) := fun h ↦ by
    change False = True at h; simp at h
  simp [ht, hf]

@[simp] private lemma classifySierpinskiOpen_top :
    classifySierpinskiOpen ⊤ = SierpinskiOpen.top := by
  dsimp only [classifySierpinskiOpen]
  classical
  simp

private lemma classifySierpinskiOpen_mono {V U : Opens (TopCat.of Prop)} (hVU : V ≤ U) :
    sierpinskiOpenLe (classifySierpinskiOpen V) (classifySierpinskiOpen U) = true := by
  dsimp only [classifySierpinskiOpen]
  classical
  have ht : (True : Prop) ∈ V → (True : Prop) ∈ U := fun h ↦ hVU h
  have hf : (False : Prop) ∈ V → (False : Prop) ∈ U := fun h ↦ hVU h
  have hFT : (False : Prop) ∈ V → (True : Prop) ∈ V := by
    intro hFV
    rcases (isOpen_sierpinski_iff V.1).1 V.isOpen with h0 | h1 | hU'
    · have hmem : False ∈ (∅ : Set Prop) := by rw [← h0]; exact hFV
      exact False.elim hmem
    · have hmem : False ∈ ({True} : Set Prop) := by rw [← h1]; exact hFV
      change False = True at hmem; simp at hmem
    · change True ∈ V.1; rw [hU']; trivial
  split_ifs <;> simp_all [sierpinskiOpenLe]

private def cInftyTopToTrue :
    CommSAlgebraOver.fixedSubalgebra xAlgTop.{u} {alphaTopEndo.{u}} ⟶
      CommSAlgebraOver.fixedSubalgebra xAlgGeneric.{u} {alphaGenericEndo.{u}} :=
  CommSAlgebraOver.fixedSubalgebraLift xAlgGeneric.{u} {alphaGenericEndo.{u}}
    (CommSAlgebraOver.fixedSubalgebraι xAlgTop.{u} {alphaTopEndo.{u}} ≫
      CommSAlgebraOver.pullbackFst xRhoPlus.{u} xRhoMinus.{u} ≫ xRhoPlus.{u})
    (fun φ hφ ↦ by
      obtain rfl : φ = alphaGenericEndo.{u} := hφ
      have htop : CommSAlgebraOver.fixedSubalgebraι xAlgTop.{u} {alphaTopEndo.{u}} ≫
          alphaTopEndo.{u} = CommSAlgebraOver.fixedSubalgebraι xAlgTop.{u} {alphaTopEndo.{u}} :=
        CommSAlgebraOver.fixedSubalgebraι_comp_eq xAlgTop.{u} {alphaTopEndo.{u}} rfl
      calc (CommSAlgebraOver.fixedSubalgebraι xAlgTop.{u} {alphaTopEndo.{u}} ≫
              CommSAlgebraOver.pullbackFst xRhoPlus.{u} xRhoMinus.{u} ≫ xRhoPlus.{u}) ≫
            alphaGenericEndo.{u}
          = CommSAlgebraOver.fixedSubalgebraι xAlgTop.{u} {alphaTopEndo.{u}} ≫
              CommSAlgebraOver.pullbackFst xRhoPlus.{u} xRhoMinus.{u} ≫
              (xRhoPlus.{u} ≫ alphaGenericEndo.{u}) := by simp only [Category.assoc]
        _ = CommSAlgebraOver.fixedSubalgebraι xAlgTop.{u} {alphaTopEndo.{u}} ≫
              (CommSAlgebraOver.pullbackFst xRhoPlus.{u} xRhoMinus.{u} ≫ alphaMinusHom.{u}) ≫
              xRhoMinus.{u} := by rw [← alphaMinusHom_comp_xRhoMinus, Category.assoc]
        _ = (CommSAlgebraOver.fixedSubalgebraι xAlgTop.{u} {alphaTopEndo.{u}} ≫ alphaTopEndo.{u}) ≫
              CommSAlgebraOver.pullbackSnd xRhoPlus.{u} xRhoMinus.{u} ≫ xRhoMinus.{u} := by
            rw [← alphaTopEndo_comp_snd]; simp only [Category.assoc]
        _ = CommSAlgebraOver.fixedSubalgebraι xAlgTop.{u} {alphaTopEndo.{u}} ≫
              CommSAlgebraOver.pullbackSnd xRhoPlus.{u} xRhoMinus.{u} ≫ xRhoMinus.{u} := by
            rw [htop]
        _ = CommSAlgebraOver.fixedSubalgebraι xAlgTop.{u} {alphaTopEndo.{u}} ≫
              CommSAlgebraOver.pullbackFst xRhoPlus.{u} xRhoMinus.{u} ≫ xRhoPlus.{u} := by
            rw [CommSAlgebraOver.pullbackFst_comp_eq_pullbackSnd_comp])

private def cInftyObjCore : SierpinskiOpen → CommSAlgebraOver spmSAlgebraU.{u}
  | SierpinskiOpen.bot => f12TerminalAlg.{u}
  | SierpinskiOpen.truePt =>
      CommSAlgebraOver.fixedSubalgebra xAlgGeneric.{u} {alphaGenericEndo.{u}}
  | SierpinskiOpen.top => CommSAlgebraOver.fixedSubalgebra xAlgTop.{u} {alphaTopEndo.{u}}

private def cInftyMapCore (kU kV : SierpinskiOpen) (hle : sierpinskiOpenLe kV kU = true) :
    cInftyObjCore.{u} kU ⟶ cInftyObjCore.{u} kV :=
  match kU, kV, hle with
  | SierpinskiOpen.bot, SierpinskiOpen.bot, _ => 𝟙 _
  | SierpinskiOpen.truePt, SierpinskiOpen.bot, _ => f12TerminalHom _
  | SierpinskiOpen.truePt, SierpinskiOpen.truePt, _ => 𝟙 _
  | SierpinskiOpen.top, SierpinskiOpen.bot, _ => f12TerminalHom _
  | SierpinskiOpen.top, SierpinskiOpen.truePt, _ => cInftyTopToTrue.{u}
  | SierpinskiOpen.top, SierpinskiOpen.top, _ => 𝟙 _
  | SierpinskiOpen.bot, SierpinskiOpen.truePt, h | SierpinskiOpen.bot, SierpinskiOpen.top, h |
    SierpinskiOpen.truePt, SierpinskiOpen.top, h => False.elim (Bool.noConfusion h)

private lemma cInftyMapCore_id (k : SierpinskiOpen) (h : sierpinskiOpenLe k k = true) :
    cInftyMapCore.{u} k k h = 𝟙 (cInftyObjCore.{u} k) := by cases k <;> rfl

private lemma cInftyMapCore_comp (kU kV kW : SierpinskiOpen)
    (h1 : sierpinskiOpenLe kV kU = true) (h2 : sierpinskiOpenLe kW kV = true)
    (h3 : sierpinskiOpenLe kW kU = true) :
    cInftyMapCore.{u} kU kW h3 = cInftyMapCore.{u} kU kV h1 ≫ cInftyMapCore.{u} kV kW h2 := by
  cases kU <;> cases kV <;> cases kW <;>
    first
    | exact absurd h1 (by decide)
    | exact absurd h2 (by decide)
    | exact eq_f12TerminalHom _
    | (dsimp only [cInftyMapCore, cInftyObjCore]; simp only [Category.id_comp, Category.comp_id])

/-- Quotient presheaf $\mathcal{O}_\infty$ on Sierpiński space `TopCat.of Prop` with sections
`*` on $\emptyset$, $\mathcal{O}(\Omega)^{\langle \alpha \rangle}$ on $\{\eta_\infty\}$, and
$\mathcal{O}(\mathcal{X})^{\langle \alpha \rangle}$ on $\top$. -/
def cInftyPresheaf :
    TopCat.Presheaf (CommSAlgebraOver spmSAlgebraU.{u}) (TopCat.of Prop) where
  obj U := cInftyObjCore.{u} (classifySierpinskiOpen U.unop)
  map f := cInftyMapCore.{u} (classifySierpinskiOpen _) (classifySierpinskiOpen _)
    (classifySierpinskiOpen_mono (leOfHom f.unop))
  map_id _ := cInftyMapCore_id _ _
  map_comp _ _ := cInftyMapCore_comp _ _ _ _ _ _

@[simp] theorem cInftyPresheaf_obj_bot :
    cInftyPresheaf.{u}.obj (Opposite.op ⊥) = f12TerminalAlg.{u} := by
  change cInftyObjCore.{u} (classifySierpinskiOpen ⊥) = _; rw [classifySierpinskiOpen_bot]; rfl

@[simp] theorem cInftyPresheaf_obj_true :
    cInftyPresheaf.{u}.obj (Opposite.op ⟨{True}, isOpen_singleton_true⟩) =
      CommSAlgebraOver.fixedSubalgebra xAlgGeneric.{u} {alphaGenericEndo.{u}} := by
  change cInftyObjCore.{u} (classifySierpinskiOpen ⟨{True}, isOpen_singleton_true⟩) = _
  rw [classifySierpinskiOpen_true]; rfl

@[simp] theorem cInftyPresheaf_obj_top :
    cInftyPresheaf.{u}.obj (Opposite.op ⊤) =
      CommSAlgebraOver.fixedSubalgebra xAlgTop.{u} {alphaTopEndo.{u}} := by
  change cInftyObjCore.{u} (classifySierpinskiOpen ⊤) = _; rw [classifySierpinskiOpen_top]; rfl

private lemma cInfty_bot_subsingleton (k : ℕ)
    (a b : (cInftyPresheaf.{u}.obj (Opposite.op ⊥)).toSAlgebra.obj k) : a = b := by
  have hsub : Subsingleton (f12TerminalAlg.{u}.toSAlgebra.obj k) := ⟨fun ⟨⟩ ⟨⟩ ↦ rfl⟩
  exact ((congrArg (fun A : CommSAlgebraOver spmSAlgebraU.{u} ↦ Subsingleton (A.toSAlgebra.obj k))
    cInftyPresheaf_obj_bot.{u}).mpr hsub).elim a b

/-- The quotient presheaf `cInftyPresheaf` on `TopCat.of Prop` satisfies the sheaf condition. -/
theorem isSheaf_cInftyPresheaf : TopCat.Presheaf.IsSheaf cInftyPresheaf.{u} := by
  refine CommSAlgebraOver.isSheaf_of_forall_isSheaf_type cInftyPresheaf.{u} fun k ↦ ?_
  intro U S hS x hx; rw [Opens.mem_grothendieckTopology] at hS
  have hcover_self : ∀ {W : Opens (TopCat.of Prop)} (f : W ⟶ U), S f → W = U →
      ∃! t, Presieve.FamilyOfElements.IsAmalgamation x t := by
    intro W f hf hWU; subst hWU
    have hf_id : f = 𝟙 W := Subsingleton.elim f (𝟙 W); subst hf_id
    refine ⟨x (𝟙 W) hf, fun V g hg ↦ ?_, fun t ht ↦ ?_⟩
    · have hcomp := hx g (𝟙 V) hf hg (Subsingleton.elim _ _)
      change (cInftyPresheaf.{u}.map g.op).toHom.toHom.app k (x (𝟙 W) hf) =
        (cInftyPresheaf.{u}.map (𝟙 V).op).toHom.toHom.app k (x g hg) at hcomp
      rw [op_id, cInftyPresheaf.{u}.map_id] at hcomp; exact hcomp
    · have ht0 := ht (𝟙 W) hf
      change (cInftyPresheaf.{u}.map (𝟙 W).op).toHom.toHom.app k t = x (𝟙 W) hf at ht0
      rw [op_id, cInftyPresheaf.{u}.map_id] at ht0; exact ht0
  have hUcases : U = ⊥ ∨ U = ⟨{True}, isOpen_singleton_true⟩ ∨ U = ⊤ := by
    rcases (isOpen_sierpinski_iff U.1).1 U.isOpen with h0 | h1 | h2
    exacts [Or.inl (Opens.ext h0), Or.inr (Or.inl (Opens.ext h1)), Or.inr (Or.inr (Opens.ext h2))]
  rcases hUcases with rfl | rfl | rfl
  · refine ⟨(eqToHom cInftyPresheaf_obj_bot.{u}.symm).toHom.toHom.app k PUnit.unit,
        fun V f _ ↦ ?_, fun _ _ ↦ cInfty_bot_subsingleton k _ _⟩
    have hV : V = ⊥ := le_bot_iff.mp (leOfHom f); subst hV; exact cInfty_bot_subsingleton k _ _
  · obtain ⟨V, f, hf, htV⟩ := hS True (rfl : (True : Prop) ∈ ({True} : Set Prop))
    have hV : V = ⟨{True}, isOpen_singleton_true⟩ := by
      apply le_antisymm (leOfHom f)
      intro p hp; have hpT : p = True := hp; subst hpT; exact htV
    exact hcover_self f hf hV
  · obtain ⟨V, f, hf, hfV⟩ := hS False trivial
    have hV : V = ⊤ := by
      rcases (isOpen_sierpinski_iff V.1).1 V.isOpen with h0 | h1 | h2
      · have hmem : False ∈ (∅ : Set Prop) := by rw [← h0]; exact hfV
        exact False.elim hmem
      · have hmem : False ∈ ({True} : Set Prop) := by rw [← h1]; exact hfV
        change False = True at hmem; exfalso; simp at hmem
      · exact Opens.ext h2
    exact hcover_self f hf hV

/-- Structure sheaf $\mathcal{O}_\infty$ of the archimedean equivariant topos
$\mathscr{C}_\infty = [\mathcal{X} / \langle \alpha \rangle]$ on Sierpiński space
`TopCat.of Prop`. -/
def cInftySheaf : TopCat.Sheaf (CommSAlgebraOver spmSAlgebraU.{u}) (TopCat.of Prop) :=
  ⟨cInftyPresheaf.{u}, isSheaf_cInftyPresheaf⟩

@[simp] theorem cInftySheaf_obj_bot :
    cInftySheaf.{u}.obj.obj (Opposite.op ⊥) = f12TerminalAlg.{u} := cInftyPresheaf_obj_bot

@[simp] theorem cInftySheaf_obj_true :
    cInftySheaf.{u}.obj.obj (Opposite.op ⟨{True}, isOpen_singleton_true⟩) =
      CommSAlgebraOver.fixedSubalgebra xAlgGeneric.{u} {alphaGenericEndo.{u}} :=
  cInftyPresheaf_obj_true

@[simp] theorem cInftySheaf_obj_top :
    cInftySheaf.{u}.obj.obj (Opposite.op ⊤) =
      CommSAlgebraOver.fixedSubalgebra xAlgTop.{u} {alphaTopEndo.{u}} := cInftyPresheaf_obj_top

/-- Generic stalk collapse for $\mathscr{C}_\infty$:
$\mathcal{O}_\infty(\{\eta_\infty\}) \cong \mathbf{F}_{1^2}$ (`CC.tex:881-884`). -/
def cInftyGenericStalkIsoF12 :
    cInftySheaf.{u}.obj.obj (Opposite.op ⟨{True}, isOpen_singleton_true⟩) ≅ f12Base.{u} :=
  (eqToIso cInftySheaf_obj_true).trans alphaGenericFixedIsoF12.{u}

/-- Global sections collapse for $\mathscr{C}_\infty$:
$\mathcal{O}_\infty(\mathscr{C}_\infty) \cong \mathbf{F}_{1^2}$. -/
def cInftyTopIsoF12 :
    cInftySheaf.{u}.obj.obj (Opposite.op ⊤) ≅ f12Base.{u} :=
  (eqToIso cInftySheaf_obj_top).trans alphaTopFixedIsoF12.{u}

end Papers.arxiv_2609_00299

end
