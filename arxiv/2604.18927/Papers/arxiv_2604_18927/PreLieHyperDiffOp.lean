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

public import Papers.arxiv_2604_18927.HyperHessian

/-!
# Pre-Lie Derivations and $\varepsilon$-Hyper Differential Operators on Pre-Lie Algebras

Formalization of the second half of Section 5.2 of Sofiane Bouarroudj, Jiefeng Liu, and Liwen
Zhang, *Hyper relative differential operators on Lie algebras*, `arXiv:2604.18927v1`, proved under
standard Lean axioms:

1. **Pre-Lie derivations and $\varepsilon$-hyper differential operators**: `IsPreLieDerivation`
   and its automatic Lie derivation property on the sub-adjacent Lie algebra, the literal
   regular-representation predicate `IsLiteralPreLieHyperDiffOp`, and the repaired
   adjoint-representation predicates `IsPreLieHyperDiffOp` and `IsPreLieHyperDiffOpEnd`.
2. **Invariant skew-symmetric forms and symmetric endomorphisms**: `IsInvariantSkewPreLieForm`,
   its equivalence with `LinearMap.IsChuProduct`, the coadjoint and coregular intertwining
   identities, and `IsSymmEnd`.
3. **Characterization via $\varepsilon$-hyper Hessian and (para-)hyper anti-Kähler structures**:
   equivalence between $\varepsilon$-hyper differential operators of symmetric endomorphisms on
   $(A, \omega)$ and $\varepsilon$-hyper Hessian structures, together with `inducedAntiKahlerForm`
   and the equivalence for $\varepsilon = (-1, -1, -1)$ and $\varepsilon = (1, 1, -1)$ with hyper
   and para-hyper anti-Kähler structures.

## Main declarations

- `Papers.arxiv_2604_18927.IsPreLieDerivation`, `IsLiteralPreLieHyperDiffOp`,
  `IsPreLieHyperDiffOp`, `IsPreLieHyperDiffOpEnd`, `isPreLieHyperDiffOp_iff_nijOp`
- `Papers.arxiv_2604_18927.IsInvariantSkewPreLieForm`, `invariant_iff_coadjoint_sympFlat`,
  `invariant_iff_coregular_hessFlat`, `IsSymmEnd`
- `Papers.arxiv_2604_18927.isPreLieHyperDiffOp_iff_isHyperHessianWith`,
  `isPreLieHyperDiffOp_iff_isHyperHessian`, `isPreLieHyperDiffOpEnd_iff_isHyperHessian`
- `Papers.arxiv_2604_18927.inducedAntiKahlerForm`,
  `isPreLieHyperDiffOp_neg_one_iff_isHyperAntiKahlerStructure`,
  `isPreLieHyperDiffOp_stdParaEps_iff_isParaHyperAntiKahlerStructure`,
  `isPreLieHyperDiffOp_neg_one_iff_isHyperAntiKahlerStructure_field`,
  `isPreLieHyperDiffOp_stdParaEps_iff_isParaHyperAntiKahlerStructure_field`

## Source correspondence

Formalizes Section 5.2 (lines 1128–1184: Definition 5.14, Equation (24) `\label{eq:Linv}`,
Theorem 5.15 `\label{thm:sym}`, and Corollary 5.16) of
`Hyper-differential-operators0120-2.tex` (`arXiv:2604.18927v1`)
under standard Lean axioms.

## Formalization Notes

In `arXiv:2604.18927v1`, Definition 5.14 (lines 1130–1133) requires invertible pre-Lie
derivations $(d_1, d_2, d_3)$ to form an $\varepsilon$-hyper relative differential operator with
respect to the regular representation $(\mathfrak{g}; L)$ (`IsLiteralPreLieHyperDiffOp`), whereas
pre-Lie derivations are relative differential operators on the sub-adjacent Lie algebra
$\mathfrak{g}^c$ with respect to the adjoint representation $(\mathfrak{g}^c; \mathrm{ad})$. Under
the literal regular-representation condition, the converse direction of Theorem 5.15
(`\label{thm:sym}`, lines 1150–1173) fails (`chuNilpotentPreLie6_counterexample` in
`Papers.arxiv_2604_18927.HyperExamples`); replacing $(\mathfrak{g}; L)$ by
$(\mathfrak{g}^c; \mathrm{ad})$ (`IsPreLieHyperDiffOp`, `IsPreLieHyperDiffOpEnd`) makes
Theorem 5.15 and Corollary 5.16 hold in both directions and matches the proof of Theorem 5.15 in
the source.
-/

public section

namespace Papers.arxiv_2604_18927

private lemma zmod3_cases_pl (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  exact h i

/-! ### 1. Pre-Lie Derivations, Invariant Skew Forms, and $\varepsilon$-Hyper Differential
Operators -/

section PreLieDerivationsAndForms

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

private lemma isAlt_of_swap_neg_pl {M : Type*} [AddCommGroup M] [Module R M]
    {ω : LinearMap.BilinForm R M} (h2 : IsSMulRegular R (2 : ℕ))
    (hskew : ∀ x y : M, ω x y = -ω y x) : ω.IsAlt := by
  intro x
  have hdouble : (2 : ℕ) • ω x x = (2 : ℕ) • (0 : R) := by
    rw [two_nsmul, two_nsmul, add_zero]
    conv_lhs => rhs; rw [hskew x x]
    exact add_neg_cancel _
  exact h2 hdouble

private lemma nondegenerate_antiKahlerForm_of_symm_of_inv_pl {M : Type*} [AddCommGroup M]
    [Module R M] {ω : LinearMap.BilinForm R M} {I J : Module.End R M} (hnd : ω.Nondegenerate)
    (hsymm : (antiKahlerForm ω I).IsSymm) (hJI : J ∘ₗ I = LinearMap.id) :
    (antiKahlerForm ω I).Nondegenerate := by
  have hleft : (antiKahlerForm ω I).SeparatingLeft := fun x hx ↦ by
    have hIx : I x = 0 := hnd.1 (I x) fun y ↦ by simpa only [antiKahlerForm_apply] using hx y
    have hJ : J (I x) = x := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hJI x
    rw [← hJ, hIx, map_zero]
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ (hsymm.eq y x).trans (hy x)⟩

private lemma comp_sq_neg_id_of_sq_pl {M : Type*} [AddCommGroup M] [Module R M] {s : R}
    (hs : s * s = 1) {I₁ I₂ : Module.End R M}
    (h1 : I₁ ∘ₗ I₁ = s • LinearMap.id) (h2 : I₂ ∘ₗ I₂ = s • LinearMap.id)
    (hanti : I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁)) : (I₁ ∘ₗ I₂) ∘ₗ (I₁ ∘ₗ I₂) = -LinearMap.id := by
  ext x
  have h1x : ∀ y, I₁ (I₁ y) = s • y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun h1 y
  have h2x : ∀ y, I₂ (I₂ y) = s • y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun h2 y
  have ha : ∀ y, I₁ (I₂ y) = -I₂ (I₁ y) := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using LinearMap.congr_fun hanti y
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
  rw [ha (I₁ (I₂ x)), h1x (I₂ x), map_smul, h2x x, smul_smul, hs, one_smul]

/-- A linear endomorphism $d : A \to A$ is a *derivation* on the left pre-Lie algebra $A$ if
$d(x \cdot y) = d(x) \cdot y + x \cdot d(y)$ for all $x, y \in A$. -/
def IsPreLieDerivation (d : Module.End R A) : Prop :=
  ∀ x y : A, d (x * y) = d x * y + x * d y

/-- Definitional unfolding of `IsPreLieDerivation`. -/
theorem isPreLieDerivation_def (d : Module.End R A) :
    IsPreLieDerivation d = ∀ x y : A, d (x * y) = d x * y + x * d y := by rfl

/-- Pointwise characterization of `IsPreLieDerivation`. -/
@[simp, grind =]
theorem isPreLieDerivation_iff {d : Module.End R A} :
    IsPreLieDerivation d ↔ ∀ x y : A, d (x * y) = d x * y + x * d y := by rfl

/-- Every pre-Lie derivation preserves the sub-adjacent Lie bracket via the Leibniz rule
$d[x, y] = [d(x), y] + [x, d(y)]$. -/
theorem IsPreLieDerivation.map_lie {d : Module.End R A} (hd : IsPreLieDerivation d) (x y : A) :
    d ⁅x, y⁆ = ⁅d x, y⁆ + ⁅x, d y⁆ := by
  have hxy : ⁅x, y⁆ = x * y - y * x := rfl
  have hdx : ⁅d x, y⁆ = d x * y - y * d x := rfl
  have hdy : ⁅x, d y⁆ = x * d y - d y * x := rfl
  rw [hxy, map_sub, isPreLieDerivation_iff.mp hd x y, isPreLieDerivation_iff.mp hd y x, hdx, hdy]
  abel

/-- Every pre-Lie derivation on $A$ is a relative differential operator on the sub-adjacent Lie
algebra $A^c$ with respect to the adjoint representation. -/
theorem IsPreLieDerivation.isRelativeDiffOp_adjoint {d : Module.End R A}
    (hd : IsPreLieDerivation d) : IsRelativeDiffOp d :=
  (isRelativeDiffOp_adjoint_iff_leibniz d).mpr hd.map_lie

/-- Literal transcription of the regular-representation predicate: invertible pre-Lie derivations
$(d_1, d_2, d_3)$ forming an $\varepsilon$-hyper relative differential operator with respect to
the regular representation `RegularModule A` of $A^c$. -/
def IsLiteralPreLieHyperDiffOp (ε : ZMod 3 → R) (d : ZMod 3 → A ≃ₗ[R] A) : Prop :=
  (∀ i : ZMod 3, IsPreLieDerivation (d i).toLinearMap) ∧
    IsHyperRDO ε (fun i ↦ (d i).trans (RegularModule.equiv R A).symm)

/-- Definitional unfolding of `IsLiteralPreLieHyperDiffOp`. -/
theorem isLiteralPreLieHyperDiffOp_def (ε : ZMod 3 → R) (d : ZMod 3 → A ≃ₗ[R] A) :
    IsLiteralPreLieHyperDiffOp ε d =
      ((∀ i : ZMod 3, IsPreLieDerivation (d i).toLinearMap) ∧
        IsHyperRDO ε (fun i ↦ (d i).trans (RegularModule.equiv R A).symm)) := by rfl

/-- Pointwise characterization of `IsLiteralPreLieHyperDiffOp`. -/
@[simp, grind =]
theorem isLiteralPreLieHyperDiffOp_iff {ε : ZMod 3 → R} {d : ZMod 3 → A ≃ₗ[R] A} :
    IsLiteralPreLieHyperDiffOp ε d ↔
      (∀ i : ZMod 3, IsPreLieDerivation (d i).toLinearMap) ∧
        IsHyperRDO ε (fun i ↦ (d i).trans (RegularModule.equiv R A).symm) := by rfl

/-- An *$\varepsilon$-hyper differential operator* on a left pre-Lie algebra $A$ (with the
representation repaired from the regular representation to the adjoint representation of $A^c$)
is a triple $(d_1, d_2, d_3)$ of invertible pre-Lie derivations forming an $\varepsilon$-hyper
relative differential operator on $A^c$ in the adjoint representation. -/
def IsPreLieHyperDiffOp (ε : ZMod 3 → R) (d : ZMod 3 → A ≃ₗ[R] A) : Prop :=
  (∀ i : ZMod 3, IsPreLieDerivation (d i).toLinearMap) ∧ IsHyperRDO ε d

/-- Definitional unfolding of `IsPreLieHyperDiffOp`. -/
theorem isPreLieHyperDiffOp_def (ε : ZMod 3 → R) (d : ZMod 3 → A ≃ₗ[R] A) :
    IsPreLieHyperDiffOp ε d =
      ((∀ i : ZMod 3, IsPreLieDerivation (d i).toLinearMap) ∧ IsHyperRDO ε d) := by rfl

/-- Pointwise characterization of `IsPreLieHyperDiffOp`. -/
@[simp, grind =]
theorem isPreLieHyperDiffOp_iff {ε : ZMod 3 → R} {d : ZMod 3 → A ≃ₗ[R] A} :
    IsPreLieHyperDiffOp ε d ↔
      (∀ i : ZMod 3, IsPreLieDerivation (d i).toLinearMap) ∧ IsHyperRDO ε d := by rfl

/-- Since every pre-Lie derivation is automatically an adjoint relative differential operator on
$A^c$, `IsPreLieHyperDiffOp ε d` reduces to the sign conditions, pre-Lie derivation conditions,
and quadratic Nijenhuis identities $N_i^2 = \varepsilon_i \mathrm{id}_A$. -/
theorem isPreLieHyperDiffOp_iff_nijOp {ε : ZMod 3 → R} {d : ZMod 3 → A ≃ₗ[R] A} :
    IsPreLieHyperDiffOp ε d ↔
      (∀ i : ZMod 3, ε i = 1 ∨ ε i = -1) ∧
        (∀ i : ZMod 3, IsPreLieDerivation (d i).toLinearMap) ∧
        (∀ i : ZMod 3, nijOp d i ∘ₗ nijOp d i = ε i • LinearMap.id) := by
  rw [isPreLieHyperDiffOp_iff, isHyperRDO_iff]
  exact ⟨fun ⟨hd, hε, _, hN⟩ ↦ ⟨hε, hd, hN⟩,
    fun ⟨hε, hd, hN⟩ ↦ ⟨hd, hε, fun i ↦ (hd i).isRelativeDiffOp_adjoint, hN⟩⟩

/-- Endomorphism-level predicate stating that a triple $d : \mathbb{Z}_3 \to \mathrm{End}_R(A)$
of linear endomorphisms consists of invertible maps forming an $\varepsilon$-hyper differential
operator on $A$. -/
def IsPreLieHyperDiffOpEnd (ε : ZMod 3 → R) (d : ZMod 3 → Module.End R A) : Prop :=
  ∃ e : ZMod 3 → A ≃ₗ[R] A,
    (∀ i : ZMod 3, (e i).toLinearMap = d i) ∧ IsPreLieHyperDiffOp ε e

/-- Definitional unfolding of `IsPreLieHyperDiffOpEnd`. -/
theorem isPreLieHyperDiffOpEnd_def (ε : ZMod 3 → R) (d : ZMod 3 → Module.End R A) :
    IsPreLieHyperDiffOpEnd ε d =
      ∃ e : ZMod 3 → A ≃ₗ[R] A,
        (∀ i : ZMod 3, (e i).toLinearMap = d i) ∧ IsPreLieHyperDiffOp ε e := by rfl

/-- Pointwise characterization of `IsPreLieHyperDiffOpEnd`. -/
@[simp, grind =]
theorem isPreLieHyperDiffOpEnd_iff {ε : ZMod 3 → R} {d : ZMod 3 → Module.End R A} :
    IsPreLieHyperDiffOpEnd ε d ↔
      ∃ e : ZMod 3 → A ≃ₗ[R] A,
        (∀ i : ZMod 3, (e i).toLinearMap = d i) ∧ IsPreLieHyperDiffOp ε e := by rfl

/-- Agreement of `IsPreLieHyperDiffOpEnd` and `IsPreLieHyperDiffOp` on linear equivalences. -/
theorem isPreLieHyperDiffOpEnd_toLinearMap {ε : ZMod 3 → R} (d : ZMod 3 → A ≃ₗ[R] A) :
    IsPreLieHyperDiffOpEnd ε (fun i ↦ (d i).toLinearMap) ↔ IsPreLieHyperDiffOp ε d := by
  rw [isPreLieHyperDiffOpEnd_iff]
  refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun h ↦ ⟨d, fun _ ↦ rfl, h⟩⟩
  have hed : e = d := by
    funext i; ext x
    exact LinearMap.congr_fun (he i) x
  rwa [← hed]

/-- A nondegenerate alternating bilinear form $\omega$ on a left pre-Lie algebra $A$ is
*invariant* if $\omega(x \cdot y, z) + \omega(y, [x, z]) = 0$ for all $x, y, z \in A$. -/
def IsInvariantSkewPreLieForm (ω : LinearMap.BilinForm R A) : Prop :=
  ω.IsAlt ∧ ω.Nondegenerate ∧ ∀ x y z : A, ω (x * y) z + ω y ⁅x, z⁆ = 0

/-- Definitional unfolding of `IsInvariantSkewPreLieForm`. -/
theorem isInvariantSkewPreLieForm_def (ω : LinearMap.BilinForm R A) :
    IsInvariantSkewPreLieForm ω =
      (ω.IsAlt ∧ ω.Nondegenerate ∧ ∀ x y z : A, ω (x * y) z + ω y ⁅x, z⁆ = 0) := by rfl

/-- Pointwise characterization of `IsInvariantSkewPreLieForm`. -/
@[simp, grind =]
theorem isInvariantSkewPreLieForm_iff {ω : LinearMap.BilinForm R A} :
    IsInvariantSkewPreLieForm ω ↔
      ω.IsAlt ∧ ω.Nondegenerate ∧ ∀ x y z : A, ω (x * y) z + ω y ⁅x, z⁆ = 0 := by rfl

/-- Bridge between `IsInvariantSkewPreLieForm` and `LinearMap.IsChuProduct` for the left pre-Lie
multiplication on $A$. -/
theorem isInvariantSkewPreLieForm_iff_isChuProduct (ω : LinearMap.BilinForm R A) :
    IsInvariantSkewPreLieForm ω ↔
      ω.IsAlt ∧ ω.Nondegenerate ∧
        LinearMap.IsChuProduct (LieAlgebra.lieBracket R A) ω (LinearMap.mul R A) := by
  rw [isInvariantSkewPreLieForm_iff, LinearMap.isChuProduct_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₃_congr fun x y z ↦ ?_
  simp only [LinearMap.mul_apply', LieAlgebra.lieBracket_apply]
  exact ⟨fun h ↦ eq_neg_of_add_eq_zero_left h, fun h ↦ add_eq_zero_iff_eq_neg.mpr h⟩

/-- Coadjoint intertwining characterization: $\omega(x \cdot y, z) + \omega(y, [x, z]) = 0$ holds
for all $x, y, z$ if and only if $\mathrm{ad}^*_x \omega^\natural(y) = \omega^\natural(x \cdot y)$
for all $x, y$. -/
theorem invariant_iff_coadjoint_sympFlat (ω : LinearMap.BilinForm R A) :
    (∀ x y z : A, ω (x * y) z + ω y ⁅x, z⁆ = 0) ↔
      ∀ x y : A, ⁅x, sympFlat ω y⁆ = sympFlat ω (x * y) := by
  constructor
  · intro h x y
    ext z
    simp only [Module.Dual.lie_apply, sympFlat_apply_apply]
    exact (eq_neg_of_add_eq_zero_left (h x y z)).symm
  · intro h x y z
    have hz := congrArg (fun f : Module.Dual R A ↦ f z) (h x y)
    simp only [Module.Dual.lie_apply, sympFlat_apply_apply] at hz
    exact add_eq_zero_iff_eq_neg.mpr hz.symm

/-- Coregular intertwining characterization: for an alternating form $\omega$,
$\omega(x \cdot y, z) + \omega(y, [x, z]) = 0$ holds for all $x, y, z$ if and only if
$L^*_x \omega^\natural(y) = \omega^\natural([x, y])$ for all $x, y$. -/
theorem invariant_iff_coregular_hessFlat {ω : LinearMap.BilinForm R A} (halt : ω.IsAlt) :
    (∀ x y z : A, ω (x * y) z + ω y ⁅x, z⁆ = 0) ↔
      ∀ x y : A, ⁅x, hessFlat ω y⁆ = hessFlat ω ⁅x, y⁆ := by
  constructor
  · intro h x y
    ext z
    simp only [CoregularDual.lie_toDual_apply, hessFlat_apply_toDual_apply]
    have hxz := eq_neg_of_add_eq_zero_left (h x z y)
    calc -ω y (x * z)
        = ω (x * z) y := halt.neg_eq y (x * z)
      _ = -ω z ⁅x, y⁆ := hxz
      _ = ω ⁅x, y⁆ z := halt.neg_eq z ⁅x, y⁆
  · intro h x y z
    have hxz := congrArg (fun ξ : CoregularDual R A ↦ ξ.toDual y) (h x z)
    simp only [CoregularDual.lie_toDual_apply, hessFlat_apply_toDual_apply] at hxz
    have h1 : -ω z (x * y) = ω (x * y) z := halt.neg_eq z (x * y)
    have h2 : ω ⁅x, z⁆ y = -ω y ⁅x, z⁆ := (halt.neg_eq y ⁅x, z⁆).symm
    rw [h1, h2] at hxz
    exact add_eq_zero_iff_eq_neg.mpr hxz

/-- Coadjoint intertwining $\mathrm{ad}^*_x \omega^\natural(y) = \omega^\natural(x \cdot y)$ for
an invariant skew-symmetric pre-Lie form. -/
theorem IsInvariantSkewPreLieForm.coadjoint_sympFlat_eq {ω : LinearMap.BilinForm R A}
    (hω : IsInvariantSkewPreLieForm ω) (x y : A) :
    ⁅x, sympFlat ω y⁆ = sympFlat ω (x * y) := by
  exact (invariant_iff_coadjoint_sympFlat ω).mp (isInvariantSkewPreLieForm_iff.mp hω).2.2 x y

/-- Coregular intertwining $L^*_x \omega^\natural(y) = \omega^\natural([x, y])$ for an invariant
skew-symmetric pre-Lie form. -/
theorem IsInvariantSkewPreLieForm.coregular_hessFlat_eq {ω : LinearMap.BilinForm R A}
    (hω : IsInvariantSkewPreLieForm ω) (x y : A) :
    ⁅x, hessFlat ω y⁆ = hessFlat ω ⁅x, y⁆ := by
  have hω' := isInvariantSkewPreLieForm_iff.mp hω
  exact (invariant_iff_coregular_hessFlat hω'.1).mp hω'.2.2 x y

/-- A linear endomorphism $\varphi : A \to A$ is a *symmetric endomorphism of $(A, \omega)$* if
$\omega(\varphi(x), y) = \omega(\varphi(y), x)$ for all $x, y \in A$. -/
def IsSymmEnd (ω : LinearMap.BilinForm R A) (φ : Module.End R A) : Prop :=
  ∀ x y : A, ω (φ x) y = ω (φ y) x

/-- Definitional unfolding of `IsSymmEnd`. -/
theorem isSymmEnd_def (ω : LinearMap.BilinForm R A) (φ : Module.End R A) :
    IsSymmEnd ω φ = ∀ x y : A, ω (φ x) y = ω (φ y) x := by rfl

/-- Pointwise characterization of `IsSymmEnd`. -/
@[simp, grind =]
theorem isSymmEnd_iff {ω : LinearMap.BilinForm R A} {φ : Module.End R A} :
    IsSymmEnd ω φ ↔ ∀ x y : A, ω (φ x) y = ω (φ y) x := by rfl

/-- `IsSymmEnd ω φ` holds if and only if `antiKahlerForm ω φ` is a symmetric bilinear form. -/
theorem isSymmEnd_iff_isSymm_antiKahlerForm (ω : LinearMap.BilinForm R A) (φ : Module.End R A) :
    IsSymmEnd ω φ ↔ (antiKahlerForm ω φ).IsSymm := by
  rw [isSymmEnd_iff]
  exact ⟨fun h ↦ ⟨fun x y ↦ by simpa only [antiKahlerForm_apply] using h x y⟩,
    fun h x y ↦ by simpa only [antiKahlerForm_apply] using h.eq x y⟩

/-! ### 2. Characterization of $\varepsilon$-Hyper Differential Operators -/

private lemma nijOp_trans_right {L V W : Type*} [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (d : ZMod 3 → L ≃ₗ[R] V) (f : V ≃ₗ[R] W) (i : ZMod 3) :
    nijOp (fun j ↦ (d j).trans f) i = nijOp d i := by
  ext x
  simp only [nijOp_apply, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_apply_apply]

/-- For an invariant skew-symmetric form $\omega$ and any endomorphism $\varphi : A \to A$,
$\mathscr{B}(x, y) = \omega(\varphi(x), y)$ satisfies the Hessian cocycle identity if and only if
$\varphi$ is a Lie derivation of the sub-adjacent Lie algebra $A^c$. -/
theorem IsInvariantSkewPreLieForm.hessianCocycle_antiKahlerForm_iff_isRelativeDiffOp
    {ω : LinearMap.BilinForm R A} (hω : IsInvariantSkewPreLieForm ω) (φ : Module.End R A) :
    (∀ x y z : A,
        antiKahlerForm ω φ (x * y) z - antiKahlerForm ω φ x (y * z) =
          antiKahlerForm ω φ (y * x) z - antiKahlerForm ω φ y (x * z)) ↔
      IsRelativeDiffOp φ := by
  rw [isRelativeDiffOp_adjoint_iff_leibniz]
  have hω' := isInvariantSkewPreLieForm_iff.mp hω
  have hident : ∀ x y z : A,
      (antiKahlerForm ω φ (x * y) z - antiKahlerForm ω φ x (y * z)) -
          (antiKahlerForm ω φ (y * x) z - antiKahlerForm ω φ y (x * z)) =
        ω (φ ⁅x, y⁆ - ⁅φ x, y⁆ - ⁅x, φ y⁆) z := by
    intro x y z
    have hbr : ⁅x, y⁆ = x * y - y * x := rfl
    have hc1 := congrArg (fun ξ : CoregularDual R A ↦ ξ.toDual z) (hω.coregular_hessFlat_eq y (φ x))
    have hc2 := congrArg (fun ξ : CoregularDual R A ↦ ξ.toDual z) (hω.coregular_hessFlat_eq x (φ y))
    simp only [CoregularDual.lie_toDual_apply, hessFlat_apply_toDual_apply] at hc1 hc2
    have hskew : ω ⁅y, φ x⁆ z = -ω ⁅φ x, y⁆ z := by
      rw [← lie_skew y (φ x), map_neg, LinearMap.neg_apply]
    simp only [antiKahlerForm_apply, hbr, map_sub, LinearMap.sub_apply]
    calc (ω (φ (x * y)) z - ω (φ x) (y * z)) - (ω (φ (y * x)) z - ω (φ y) (x * z))
        = ω (φ (x * y)) z - ω (φ (y * x)) z + (-ω (φ x) (y * z)) - (-ω (φ y) (x * z)) := by abel
      _ = ω (φ (x * y)) z - ω (φ (y * x)) z - ω ⁅φ x, y⁆ z - ω ⁅x, φ y⁆ z := by
          rw [hc1, hc2, hskew]; abel
  constructor
  · intro hc x y
    have h0 : φ ⁅x, y⁆ - ⁅φ x, y⁆ - ⁅x, φ y⁆ = 0 :=
      hω'.2.1.1 _ fun z ↦ by rw [← hident x y z, sub_eq_zero.mpr (hc x y z)]
    exact eq_of_sub_eq_zero (by rw [← h0]; abel)
  · intro hd x y z
    apply sub_eq_zero.mp
    have hzero : φ ⁅x, y⁆ - ⁅φ x, y⁆ - ⁅x, φ y⁆ = 0 := by rw [hd x y]; abel
    rw [hident x y z, hzero, map_zero, LinearMap.zero_apply]

/-- For an invariant skew-symmetric form $\omega$ and an $\omega$-symmetric endomorphism
$\varphi : A \to A$, $\varphi$ is a pre-Lie derivation on $A$ if and only if $\varphi$ is a Lie
derivation on $A^c$. -/
theorem IsInvariantSkewPreLieForm.isPreLieDerivation_iff_isRelativeDiffOp_of_isSymmEnd
    {ω : LinearMap.BilinForm R A} (hω : IsInvariantSkewPreLieForm ω)
    {φ : Module.End R A} (hφ : IsSymmEnd ω φ) :
    IsPreLieDerivation φ ↔ IsRelativeDiffOp φ := by
  refine ⟨IsPreLieDerivation.isRelativeDiffOp_adjoint, fun hdrdo ↦ ?_⟩
  have hleib := (isRelativeDiffOp_adjoint_iff_leibniz φ).mp hdrdo
  have hω' := isInvariantSkewPreLieForm_iff.mp hω
  have hφ' := isSymmEnd_iff.mp hφ
  rw [isPreLieDerivation_iff]
  intro x y
  suffices h0 : φ (x * y) - φ x * y - x * φ y = 0 by
    exact eq_of_sub_eq_zero (by rw [← h0]; abel)
  refine hω'.2.1.1 _ fun z ↦ ?_
  have ht1 : ω (φ (x * y)) z = -ω ⁅x, φ z⁆ y := by
    calc ω (φ (x * y)) z
        = ω (φ z) (x * y) := hφ' (x * y) z
      _ = -ω (x * y) (φ z) := (hω'.1.neg_eq (x * y) (φ z)).symm
      _ = ω y ⁅x, φ z⁆ := by
          rw [eq_neg_of_add_eq_zero_left (hω'.2.2 x y (φ z)), neg_neg]
      _ = -ω ⁅x, φ z⁆ y := (hω'.1.neg_eq ⁅x, φ z⁆ y).symm
  have ht2 : ω (φ x * y) z = ω ⁅φ x, z⁆ y := by
    calc ω (φ x * y) z
        = -ω y ⁅φ x, z⁆ := eq_neg_of_add_eq_zero_left (hω'.2.2 (φ x) y z)
      _ = ω ⁅φ x, z⁆ y := hω'.1.neg_eq y ⁅φ x, z⁆
  have ht3 : ω (x * φ y) z = -ω (φ ⁅x, z⁆) y := by
    calc ω (x * φ y) z
        = -ω (φ y) ⁅x, z⁆ := eq_neg_of_add_eq_zero_left (hω'.2.2 x (φ y) z)
      _ = -ω (φ ⁅x, z⁆) y := by rw [hφ' y ⁅x, z⁆]
  simp only [map_sub, LinearMap.sub_apply, ht1, ht2, ht3]
  have hsum : -ω ⁅x, φ z⁆ y - ω ⁅φ x, z⁆ y - -ω (φ ⁅x, z⁆) y =
      ω (φ ⁅x, z⁆ - (⁅φ x, z⁆ + ⁅x, φ z⁆)) y := by
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]; abel
  rw [hsum, hleib x z, sub_self, map_zero, LinearMap.zero_apply]

/-- For an invariant skew-symmetric form $\omega$ and an $\omega$-symmetric endomorphism
$\varphi : A \to A$, $\varphi$ is a pre-Lie derivation if and only if
$\mathscr{B}(x, y) = \omega(\varphi(x), y)$ satisfies the Hessian cocycle identity. -/
theorem IsInvariantSkewPreLieForm.isPreLieDerivation_iff_hessianCocycle_of_isSymmEnd
    {ω : LinearMap.BilinForm R A} (hω : IsInvariantSkewPreLieForm ω)
    {φ : Module.End R A} (hφ : IsSymmEnd ω φ) :
    IsPreLieDerivation φ ↔
      ∀ x y z : A,
        antiKahlerForm ω φ (x * y) z - antiKahlerForm ω φ x (y * z) =
          antiKahlerForm ω φ (y * x) z - antiKahlerForm ω φ y (x * z) :=
  (hω.isPreLieDerivation_iff_isRelativeDiffOp_of_isSymmEnd hφ).trans
    (hω.hessianCocycle_antiKahlerForm_iff_isRelativeDiffOp φ).symm

/-- For an invariant skew-symmetric form $\omega$ and an invertible $\omega$-symmetric
endomorphism $d : A \simeq_R A$, $d$ is a pre-Lie derivation if and only if
`antiKahlerForm ω d.toLinearMap` is a Hessian structure on $A$. -/
theorem IsInvariantSkewPreLieForm.isPreLieDerivation_iff_isHessianStructure_of_isSymmEnd
    {ω : LinearMap.BilinForm R A} (hω : IsInvariantSkewPreLieForm ω)
    {d : A ≃ₗ[R] A} (hd : IsSymmEnd ω d.toLinearMap) :
    IsPreLieDerivation d.toLinearMap ↔
      IsHessianStructure (antiKahlerForm ω d.toLinearMap) := by
  have hsymm : (antiKahlerForm ω d.toLinearMap).IsSymm :=
    (isSymmEnd_iff_isSymm_antiKahlerForm ω d.toLinearMap).mp hd
  have hnd : (antiKahlerForm ω d.toLinearMap).Nondegenerate :=
    nondegenerate_antiKahlerForm_of_symm_of_inv_pl (J := d.symm.toLinearMap)
      (isInvariantSkewPreLieForm_iff.mp hω).2.1 hsymm
      (LinearMap.ext fun x ↦ d.symm_apply_apply x)
  rw [isHessianStructure_iff, hω.isPreLieDerivation_iff_hessianCocycle_of_isSymmEnd hd]
  exact ⟨fun hc ↦ ⟨hsymm, hnd, hc⟩, fun h ↦ h.2.2⟩

/-- Over any commutative ring, when $\omega$ is an invariant skew-symmetric form represented by
$e_\omega : A \simeq_R A^*$ and each $d_i : A \simeq_R A$ is $\omega$-symmetric,
$(d_1, d_2, d_3)$ is an $\varepsilon$-hyper differential operator on $A$ if and only if
$(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ with $\mathscr{B}_i(x, y) = \omega(d_i(x), y)$ is
an $\varepsilon$-hyper Hessian structure. -/
theorem isPreLieHyperDiffOp_iff_isHyperHessianWith
    {ω : LinearMap.BilinForm R A} (hω : IsInvariantSkewPreLieForm ω)
    (eω : A ≃ₗ[R] CoregularDual R A) (heω : ∀ x y : A, (eω x).toDual y = ω x y)
    {ε : ZMod 3 → R} {d : ZMod 3 → A ≃ₗ[R] A}
    (hd : ∀ i : ZMod 3, IsSymmEnd ω (d i).toLinearMap) :
    IsPreLieHyperDiffOp ε d ↔
      IsHyperHessianWith ε (fun i ↦ antiKahlerForm ω (d i).toLinearMap)
        (fun i ↦ (d i).trans eω) := by
  rw [isPreLieHyperDiffOp_iff_nijOp, isHyperHessianWith_iff, isHyperRDO_iff]
  have he : ∀ (i : ZMod 3) (x y : A),
      (((d i).trans eω) x).toDual y = antiKahlerForm ω (d i).toLinearMap x y :=
    fun i x y ↦ by
      simp only [LinearEquiv.trans_apply, antiKahlerForm_apply, LinearEquiv.coe_toLinearMap]
      exact heω (d i x) y
  have hnij : ∀ i : ZMod 3, nijOp (fun j ↦ (d j).trans eω) i = nijOp d i :=
    nijOp_trans_right d eω
  constructor
  · rintro ⟨hε, hder, hN⟩
    have hB : ∀ i : ZMod 3, IsHessianStructure (antiKahlerForm ω (d i).toLinearMap) :=
      fun i ↦ (hω.isPreLieDerivation_iff_isHessianStructure_of_isSymmEnd (hd i)).mp (hder i)
    refine ⟨hB, he, hε, fun i ↦ ?_, fun i ↦ by rw [hnij i, hN i]⟩
    have hflat : ((d i).trans eω).toLinearMap = hessFlat (antiKahlerForm ω (d i).toLinearMap) := by
      ext x y
      simpa only [LinearEquiv.coe_toLinearMap, hessFlat_apply_toDual_apply] using he i x y
    rw [hflat]
    exact (isHessianStructure_iff_isRelativeDiffOp (hB i).1 (hB i).2.1).mp (hB i)
  · rintro ⟨hB, _, hε, _, hN⟩
    refine ⟨hε,
      fun i ↦ (hω.isPreLieDerivation_iff_isHessianStructure_of_isSymmEnd (hd i)).mpr (hB i),
      fun i ↦ ?_⟩
    have hNi := hN i
    rwa [hnij i] at hNi

/-! ### 3. Equivalence with Hyper and Para-Hyper Anti-Kähler Structures on $(A, \omega)$ -/

/-- The bilinear form $\tilde\omega(x, y) = \omega(\omega^\sharp(x), y)$ induced by $\omega$ and
an operator $\omega^\sharp : A \to A$. -/
def inducedAntiKahlerForm (ω : LinearMap.BilinForm R A) (ωSharp : Module.End R A) :
    LinearMap.BilinForm R A :=
  ω.compl₁₂ ωSharp LinearMap.id

/-- Definitional unfolding of `inducedAntiKahlerForm`. -/
theorem inducedAntiKahlerForm_def (ω : LinearMap.BilinForm R A) (ωSharp : Module.End R A) :
    inducedAntiKahlerForm ω ωSharp = ω.compl₁₂ ωSharp LinearMap.id := by rfl

/-- Pointwise evaluation of `inducedAntiKahlerForm`. -/
@[simp, grind =]
theorem inducedAntiKahlerForm_apply (ω : LinearMap.BilinForm R A) (ωSharp : Module.End R A)
    (x y : A) : inducedAntiKahlerForm ω ωSharp x y = ω (ωSharp x) y := by rfl

private lemma hFlat_end_swap {ω : LinearMap.BilinForm R A} {ε : ZMod 3 → R}
    {d : ZMod 3 → A ≃ₗ[R] A} (hrdo : IsHyperRDO ε d)
    (hd : ∀ i : ZMod 3, IsSymmEnd ω (d i).toLinearMap) (x y : A) :
    inducedAntiKahlerForm ω (hFlat ε d) x y =
      (ε 1 * ε 2 * ε 3) * inducedAntiKahlerForm ω (hFlat ε d) y x := by
  let u : A := (d 1).symm (d 2 x)
  let v : A := (d 1).symm (d 3 y)
  have hcore : ω (d 3 u) y = ω (d 2 v) x := by
    calc ω (d 3 u) y
        = ω (d 3 y) u := isSymmEnd_iff.mp (hd 3) u y
      _ = ω (d 1 v) u := by simp only [v, LinearEquiv.apply_symm_apply]
      _ = ω (d 1 u) v := isSymmEnd_iff.mp (hd 1) v u
      _ = ω (d 2 x) v := by simp only [u, LinearEquiv.apply_symm_apply]
      _ = ω (d 2 v) x := isSymmEnd_iff.mp (hd 2) x v
  have hnij2 : d 2 v = ε 1 • hFlat ε d y := by
    have hc := (hrdo.comp_nijOp_eq 2).1.trans (hrdo.comp_nijOp_eq 2).2
    have hcy := LinearMap.congr_fun hc y
    rw [show (2 : ZMod 3) - 1 = 1 by decide] at hcy
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, nijOp_apply,
      show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide,
      LinearMap.smul_apply, v] using hcy
  rw [inducedAntiKahlerForm_apply, inducedAntiKahlerForm_apply, hFlat_apply ε d x,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  change (ε 3 * ε 2) * ω (d 3 u) y = (ε 1 * ε 2 * ε 3) * ω (hFlat ε d y) x
  rw [hcore, hnij2, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma sharp_comp_nijOp {s : R} (hs : s * s = 1) (d : ZMod 3 → A ≃ₗ[R] A)
    (h1 : nijOp d 1 ∘ₗ nijOp d 1 = s • LinearMap.id)
    (h2 : nijOp d 2 ∘ₗ nijOp d 2 = s • LinearMap.id)
    (h3 : nijOp d 3 = nijOp d 1 ∘ₗ nijOp d 2)
    (hanti : nijOp d 1 ∘ₗ nijOp d 2 = -(nijOp d 2 ∘ₗ nijOp d 1)) :
    ((-s) • ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) ∘ₗ nijOp d 1 =
        (-s) • (d 1).toLinearMap ∧
      ((-s) • ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) ∘ₗ nijOp d 2 =
        (d 2).toLinearMap ∧
      ((-s) • ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) ∘ₗ nijOp d 3 =
        (-s) • (d 3).toLinearMap := by
  have hc1 : ∀ x, d 2 ((d 3).symm (d 2 x)) = s • d 3 x := fun x ↦ by
    have hx := congrArg (d 3) (LinearMap.congr_fun h1 x)
    simpa only [LinearMap.comp_apply, nijOp_apply, show (1 : ZMod 3) - 1 = 3 by decide,
      show (1 : ZMod 3) + 1 = 2 by decide, LinearEquiv.apply_symm_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul] using hx
  have hc2 : ∀ x, d 3 ((d 1).symm (d 3 x)) = s • d 1 x := fun x ↦ by
    have hx := congrArg (d 1) (LinearMap.congr_fun h2 x)
    simpa only [LinearMap.comp_apply, nijOp_apply, show (2 : ZMod 3) - 1 = 1 by decide,
      show (2 : ZMod 3) + 1 = 3 by decide, LinearEquiv.apply_symm_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul] using hx
  have hc1' : ∀ y, d 3 ((d 2).symm (d 3 y)) = s • d 2 y := fun y ↦ by
    have hy := congrArg (d 2).symm (hc1 ((d 2).symm (d 3 y)))
    simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, map_smul] at hy
    have hy2 := congrArg (fun z ↦ s • d 2 z) hy.symm
    simpa only [map_smul, LinearEquiv.apply_symm_apply, smul_smul, hs, one_smul] using hy2
  have h12swap : ∀ x, (d 1).symm (d 2 x) = -(d 2).symm (d 1 x) := fun x ↦ by
    have hx := LinearMap.congr_fun (h3.trans hanti) x
    simp only [nijOp_apply, show (3 : ZMod 3) - 1 = 2 by decide,
      show (3 : ZMod 3) + 1 = 1 by decide, LinearMap.neg_apply, LinearMap.comp_apply,
      show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide,
      show (1 : ZMod 3) - 1 = 3 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      LinearEquiv.apply_symm_apply] at hx
    exact neg_eq_iff_eq_neg.mp hx.symm
  have eq1 : ((-s) • ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) ∘ₗ
      nijOp d 1 = (-s) • (d 1).toLinearMap := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, nijOp_apply,
      show (1 : ZMod 3) - 1 = 3 by decide, show (1 : ZMod 3) + 1 = 2 by decide, hc1 x,
      map_smul, hc2 x, smul_smul]
    rw [show -s * (s * s) = -s by rw [hs, mul_one]]
  have eq2 : ((-s) • ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) ∘ₗ
      nijOp d 2 = (d 2).toLinearMap := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, nijOp_apply,
      show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide,
      h12swap ((d 1).symm (d 3 x)), LinearEquiv.apply_symm_apply, map_neg, hc1' x,
      smul_neg, smul_smul, neg_mul, hs, neg_one_smul, neg_neg]
  have eq3 : ((-s) • ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) ∘ₗ
      nijOp d 3 = (-s) • (d 3).toLinearMap := by
    rw [h3, ← LinearMap.comp_assoc, eq1]
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, nijOp_apply,
      show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide,
      LinearEquiv.apply_symm_apply]
  exact ⟨eq1, eq2, eq3⟩

/-- Let $\omega$ be an invariant skew-symmetric form on $A$ over a $2$-torsion-free ring $R$, and
let $d_1, d_2, d_3 : A \simeq_R A$ be $\omega$-symmetric equivalences. Then $(d_1, d_2, d_3)$ is
a $(-1, -1, -1)$-hyper differential operator on $A$ if and only if
`(\tilde\omega, N₁, N₂, N₃)` is a hyper anti-Kähler structure on $A$, where
$\omega^\sharp = d_3 \circ d_1^{-1} \circ d_2$ and $N_i = d_{i-1}^{-1} \circ d_{i+1}$. -/
theorem isPreLieHyperDiffOp_neg_one_iff_isHyperAntiKahlerStructure
    {ω : LinearMap.BilinForm R A} (hω : IsInvariantSkewPreLieForm ω)
    (h2 : IsSMulRegular R (2 : ℕ))
    {d : ZMod 3 → A ≃ₗ[R] A} (hd : ∀ i : ZMod 3, IsSymmEnd ω (d i).toLinearMap) :
    IsPreLieHyperDiffOp (fun _ : ZMod 3 ↦ (-1 : R)) d ↔
      IsHyperAntiKahlerStructure
        (inducedAntiKahlerForm ω
          ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) := by
  have hFlat_eq : hFlat (fun _ : ZMod 3 ↦ (-1 : R)) d =
      (d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap := by
    simp only [hFlat_def, neg_mul, one_mul, neg_neg, one_smul]
  constructor
  · intro hpre
    obtain ⟨hder, hrdo⟩ := isPreLieHyperDiffOp_iff.mp hpre
    have hprod : (-1 : R) * -1 * -1 = -1 := by ring
    have hskew : ∀ x y : A,
        inducedAntiKahlerForm ω
          ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap) x y =
        -inducedAntiKahlerForm ω
          ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap) y x := fun x y ↦ by
      have hsw := hFlat_end_swap hrdo hd x y
      rwa [hFlat_eq, hprod, neg_one_mul] at hsw
    have halt := isAlt_of_swap_neg_pl h2 hskew
    have hleft : (inducedAntiKahlerForm ω
        ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)).SeparatingLeft :=
      fun x hx ↦ (map_eq_zero_iff hrdo.hFlatEquiv hrdo.hFlatEquiv.injective).mp <| by
        have hfx : hrdo.hFlatEquiv x =
            ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap) x :=
          (LinearMap.congr_fun hrdo.toLinearMap_hFlatEquiv x).trans
            (LinearMap.congr_fun hFlat_eq x)
        rw [hfx]
        exact (isInvariantSkewPreLieForm_iff.mp hω).2.1.1 _ hx
    have hnd : (inducedAntiKahlerForm ω
        ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)).Nondegenerate :=
      ⟨hleft, fun y hy ↦ hleft y fun x ↦ (hskew y x).trans (neg_eq_zero.mpr (hy x))⟩
    have hBi : ∀ i : ZMod 3,
        antiKahlerForm (inducedAntiKahlerForm ω
          ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) (nijOp d i) =
        antiKahlerForm ω (d i).toLinearMap := fun i ↦ by
      have hc := (hrdo.hFlat_comp_nijOp_eq i).1.trans (hrdo.hFlat_comp_nijOp_eq i).2
      simp only [neg_mul, one_mul, neg_neg, one_smul, hFlat_eq] at hc
      ext x y
      simpa only [antiKahlerForm_apply, inducedAntiKahlerForm_apply, LinearMap.comp_apply] using
        congrArg (fun z : A ↦ ω z y) (LinearMap.congr_fun hc x)
    have hhess : ∀ i : ZMod 3, IsHessianStructure
        (antiKahlerForm (inducedAntiKahlerForm ω
          ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) (nijOp d i)) :=
      fun i ↦ by
        rw [hBi i]
        exact (hω.isPreLieDerivation_iff_isHessianStructure_of_isSymmEnd (hd i)).mp (hder i)
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have h12 := (hrdo.nijOp_comp_nijOp_of_ne h21.symm).1
    have h12' := (hrdo.nijOp_comp_nijOp_of_ne h21.symm).2
    simp only [neg_mul, one_mul, neg_neg, neg_one_smul] at h12
    rw [show (1 : ZMod 3) + 1 = 2 by decide] at h12'
    simp only [↓reduceIte, neg_mul, one_mul, neg_neg, one_smul,
      show (1 : ZMod 3) - 1 = 3 by decide] at h12'
    exact isHyperAntiKahlerStructure_of_isHessianStructure halt hnd
      (hrdo.isComplexOp_nijOp rfl) (hrdo.isComplexOp_nijOp rfl) h12'.symm h12
      (hhess 1) (hhess 2) (hhess 3)
  · intro hhak
    obtain ⟨hI1, hI2, hI3, hanti, hB1, hB2, hB3⟩ := isHyperAntiKahlerStructure_iff.mp hhak
    have h1sq := (isComplexOp_iff.mp (isAntiHermitianLieStructure_iff.mp hI1).2.2.1).1
    have h2sq := (isComplexOp_iff.mp (isAntiHermitianLieStructure_iff.mp hI2).2.2.1).1
    have h3sq : nijOp d 3 ∘ₗ nijOp d 3 = -LinearMap.id := by
      rw [hI3]
      exact comp_sq_neg_id_of_sq_pl (s := (-1 : R)) (by ring)
        (I₁ := nijOp d 1) (I₂ := nijOp d 2)
        (by rw [neg_one_smul]; exact h1sq) (by rw [neg_one_smul]; exact h2sq) hanti
    obtain ⟨eq1, eq2, eq3⟩ := sharp_comp_nijOp (s := (-1 : R)) (by ring) d
      (by rw [neg_one_smul]; exact h1sq) (by rw [neg_one_smul]; exact h2sq) hI3 hanti
    simp only [neg_neg, one_smul] at eq1 eq2 eq3
    have hf1 : antiKahlerForm (inducedAntiKahlerForm ω
        ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) (nijOp d 1) =
        antiKahlerForm ω (d 1).toLinearMap := by
      ext x y
      simpa only [antiKahlerForm_apply, inducedAntiKahlerForm_apply, LinearMap.comp_apply] using
        congrArg (fun z ↦ ω z y) (LinearMap.congr_fun eq1 x)
    have hf2 : antiKahlerForm (inducedAntiKahlerForm ω
        ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) (nijOp d 2) =
        antiKahlerForm ω (d 2).toLinearMap := by
      ext x y
      simpa only [antiKahlerForm_apply, inducedAntiKahlerForm_apply, LinearMap.comp_apply] using
        congrArg (fun z ↦ ω z y) (LinearMap.congr_fun eq2 x)
    have hf3 : antiKahlerForm (inducedAntiKahlerForm ω
        ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) (nijOp d 3) =
        antiKahlerForm ω (d 3).toLinearMap := by
      ext x y
      simpa only [antiKahlerForm_apply, inducedAntiKahlerForm_apply, LinearMap.comp_apply] using
        congrArg (fun z ↦ ω z y) (LinearMap.congr_fun eq3 x)
    rw [hf1] at hB1; rw [hf2] at hB2; rw [hf3] at hB3
    rw [isPreLieHyperDiffOp_iff_nijOp]
    refine ⟨fun _ ↦ Or.inr rfl, fun i ↦ ?_, fun i ↦ ?_⟩
    · refine (hω.isPreLieDerivation_iff_isHessianStructure_of_isSymmEnd (hd i)).mpr ?_
      rcases zmod3_cases_pl i with rfl | rfl | rfl
      · exact hB3
      · exact hB1
      · exact hB2
    · rcases zmod3_cases_pl i with rfl | rfl | rfl
      · change nijOp d 3 ∘ₗ nijOp d 3 = (-1 : R) • LinearMap.id
        rw [h3sq, neg_one_smul]
      · rw [h1sq, neg_one_smul]
      · rw [h2sq, neg_one_smul]

/-- Let $\omega$ be an invariant skew-symmetric form on $A$ over a $2$-torsion-free ring $R$, and
let $d_1, d_2, d_3 : A \simeq_R A$ be $\omega$-symmetric equivalences. Then $(d_1, d_2, d_3)$ is
a $(1, 1, -1)$-hyper differential operator on $A$ if and only if
`(\tilde\omega, N₁, N₂, N₃)` is a para-hyper anti-Kähler structure on $A$, where
$\omega^\sharp = -d_3 \circ d_1^{-1} \circ d_2$ and $N_i = d_{i-1}^{-1} \circ d_{i+1}$. -/
theorem isPreLieHyperDiffOp_stdParaEps_iff_isParaHyperAntiKahlerStructure
    {ω : LinearMap.BilinForm R A} (hω : IsInvariantSkewPreLieForm ω)
    (h2 : IsSMulRegular R (2 : ℕ))
    {d : ZMod 3 → A ≃ₗ[R] A} (hd : ∀ i : ZMod 3, IsSymmEnd ω (d i).toLinearMap) :
    IsPreLieHyperDiffOp (stdParaEps R) d ↔
      IsParaHyperAntiKahlerStructure
        (inducedAntiKahlerForm ω
          (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) := by
  have hFlat_eq : hFlat (stdParaEps R) d =
      -((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap) := by
    simp only [hFlat_def, stdParaEps_three, stdParaEps_two, neg_one_mul, neg_one_smul]
  constructor
  · intro hpre
    obtain ⟨hder, hrdo⟩ := isPreLieHyperDiffOp_iff.mp hpre
    have hprod : stdParaEps R 1 * stdParaEps R 2 * stdParaEps R 3 = -1 := by
      rw [stdParaEps_one, stdParaEps_two, stdParaEps_three]; ring
    have hskew : ∀ x y : A,
        inducedAntiKahlerForm ω
          (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) x y =
        -inducedAntiKahlerForm ω
          (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) y x :=
      fun x y ↦ by
        have hsw := hFlat_end_swap hrdo hd x y
        rwa [hFlat_eq, hprod, neg_one_mul] at hsw
    have halt := isAlt_of_swap_neg_pl h2 hskew
    have hleft : (inducedAntiKahlerForm ω
        (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))).SeparatingLeft :=
      fun x hx ↦ (map_eq_zero_iff hrdo.hFlatEquiv hrdo.hFlatEquiv.injective).mp <| by
        have hfx : hrdo.hFlatEquiv x =
            (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) x :=
          (LinearMap.congr_fun hrdo.toLinearMap_hFlatEquiv x).trans
            (LinearMap.congr_fun hFlat_eq x)
        rw [hfx]
        exact (isInvariantSkewPreLieForm_iff.mp hω).2.1.1 _ hx
    have hnd : (inducedAntiKahlerForm ω
        (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))).Nondegenerate :=
      ⟨hleft, fun y hy ↦ hleft y fun x ↦ (hskew y x).trans (neg_eq_zero.mpr (hy x))⟩
    have hB1 : antiKahlerForm (inducedAntiKahlerForm ω
        (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))) (nijOp d 1) =
        -antiKahlerForm ω (d 1).toLinearMap := by
      have hc := (hrdo.hFlat_comp_nijOp_eq 1).1.trans (hrdo.hFlat_comp_nijOp_eq 1).2
      rw [show (1 : ZMod 3) - 1 = 3 by decide, stdParaEps_one, stdParaEps_three,
        mul_neg_one, neg_one_smul, hFlat_eq] at hc
      ext x y
      simpa only [antiKahlerForm_apply, inducedAntiKahlerForm_apply, LinearMap.comp_apply,
        LinearMap.neg_apply, map_neg] using congrArg (fun z : A ↦ ω z y) (LinearMap.congr_fun hc x)
    have hB2 : antiKahlerForm (inducedAntiKahlerForm ω
        (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))) (nijOp d 2) =
        antiKahlerForm ω (d 2).toLinearMap := by
      have hc := (hrdo.hFlat_comp_nijOp_eq 2).1.trans (hrdo.hFlat_comp_nijOp_eq 2).2
      rw [show (2 : ZMod 3) - 1 = 1 by decide, stdParaEps_two, stdParaEps_one,
        mul_one, one_smul, hFlat_eq] at hc
      ext x y
      simpa only [antiKahlerForm_apply, inducedAntiKahlerForm_apply, LinearMap.comp_apply] using
        congrArg (fun z : A ↦ ω z y) (LinearMap.congr_fun hc x)
    have hB3 : antiKahlerForm (inducedAntiKahlerForm ω
        (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))) (nijOp d 3) =
        -antiKahlerForm ω (d 3).toLinearMap := by
      have hc := (hrdo.hFlat_comp_nijOp_eq 3).1.trans (hrdo.hFlat_comp_nijOp_eq 3).2
      rw [show (3 : ZMod 3) - 1 = 2 by decide, stdParaEps_three, stdParaEps_two,
        neg_one_mul, neg_one_smul, hFlat_eq] at hc
      ext x y
      simpa only [antiKahlerForm_apply, inducedAntiKahlerForm_apply, LinearMap.comp_apply,
        LinearMap.neg_apply, map_neg] using congrArg (fun z : A ↦ ω z y) (LinearMap.congr_fun hc x)
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have h12 := (hrdo.nijOp_comp_nijOp_of_ne h21.symm).1
    have h12' := (hrdo.nijOp_comp_nijOp_of_ne h21.symm).2
    rw [hprod, neg_one_smul] at h12
    rw [show (1 : ZMod 3) + 1 = 2 by decide] at h12'
    simp only [↓reduceIte, stdParaEps_one, stdParaEps_two, mul_one, one_smul,
      show (1 : ZMod 3) - 1 = 3 by decide] at h12'
    exact isParaHyperAntiKahlerStructure_of_isHessianStructure halt hnd
      (hrdo.isParaComplexOp_nijOp stdParaEps_one)
      (hrdo.isParaComplexOp_nijOp stdParaEps_two) h12'.symm h12
      (by rw [hB1, isHessianStructure_neg_iff]
          exact (hω.isPreLieDerivation_iff_isHessianStructure_of_isSymmEnd (hd 1)).mp (hder 1))
      (by rw [hB2]
          exact (hω.isPreLieDerivation_iff_isHessianStructure_of_isSymmEnd (hd 2)).mp (hder 2))
      (by rw [hB3, isHessianStructure_neg_iff]
          exact (hω.isPreLieDerivation_iff_isHessianStructure_of_isSymmEnd (hd 3)).mp (hder 3))
  · intro hphak
    obtain ⟨hI1, hI2, hI3, hanti, hB1, hB2, hB3⟩ := isParaHyperAntiKahlerStructure_iff.mp hphak
    have h1sq := (isParaComplexOp_iff.mp (isParaAntiHermitianLieStructure_iff.mp hI1).2.2.1).1
    have h2sq := (isParaComplexOp_iff.mp (isParaAntiHermitianLieStructure_iff.mp hI2).2.2.1).1
    have h3sq : nijOp d 3 ∘ₗ nijOp d 3 = -LinearMap.id := by
      rw [hI3]
      exact comp_sq_neg_id_of_sq_pl (s := (1 : R)) (by ring)
        (I₁ := nijOp d 1) (I₂ := nijOp d 2)
        (by rw [one_smul]; exact h1sq) (by rw [one_smul]; exact h2sq) hanti
    obtain ⟨eq1, eq2, eq3⟩ := sharp_comp_nijOp (s := (1 : R)) (by ring) d
      (by rw [one_smul]; exact h1sq) (by rw [one_smul]; exact h2sq) hI3 hanti
    simp only [neg_one_smul] at eq1 eq2 eq3
    have hf1 : antiKahlerForm (inducedAntiKahlerForm ω
        (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))) (nijOp d 1) =
        -antiKahlerForm ω (d 1).toLinearMap := by
      ext x y
      have hxeq := congrArg (fun z ↦ ω z y) (LinearMap.congr_fun eq1 x)
      simpa only [antiKahlerForm_apply, inducedAntiKahlerForm_apply, LinearMap.comp_apply,
        LinearMap.neg_apply, map_neg] using hxeq
    have hf2 : antiKahlerForm (inducedAntiKahlerForm ω
        (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))) (nijOp d 2) =
        antiKahlerForm ω (d 2).toLinearMap := by
      ext x y
      simpa only [antiKahlerForm_apply, inducedAntiKahlerForm_apply, LinearMap.comp_apply] using
        congrArg (fun z ↦ ω z y) (LinearMap.congr_fun eq2 x)
    have hf3 : antiKahlerForm (inducedAntiKahlerForm ω
        (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))) (nijOp d 3) =
        -antiKahlerForm ω (d 3).toLinearMap := by
      ext x y
      have hxeq := congrArg (fun z ↦ ω z y) (LinearMap.congr_fun eq3 x)
      simpa only [antiKahlerForm_apply, inducedAntiKahlerForm_apply, LinearMap.comp_apply,
        LinearMap.neg_apply, map_neg] using hxeq
    rw [hf1, isHessianStructure_neg_iff] at hB1
    rw [hf2] at hB2
    rw [hf3, isHessianStructure_neg_iff] at hB3
    rw [isPreLieHyperDiffOp_iff_nijOp]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases zmod3_cases_pl i with rfl | rfl | rfl
      · right; exact stdParaEps_three
      · left; exact stdParaEps_one
      · left; exact stdParaEps_two
    · refine (hω.isPreLieDerivation_iff_isHessianStructure_of_isSymmEnd (hd i)).mpr ?_
      rcases zmod3_cases_pl i with rfl | rfl | rfl
      · exact hB3
      · exact hB1
      · exact hB2
    · rcases zmod3_cases_pl i with rfl | rfl | rfl
      · change nijOp d 3 ∘ₗ nijOp d 3 = stdParaEps R 3 • LinearMap.id
        rw [h3sq, stdParaEps_three, neg_one_smul]
      · rw [h1sq, stdParaEps_one, one_smul]
      · rw [h2sq, stdParaEps_two, one_smul]

end PreLieDerivationsAndForms

private lemma isSMulRegular_two_of_ne_zero_pl {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsSMulRegular K (2 : ℕ) := by
  intro a b hab
  have hab' : (2 : K) * a = (2 : K) * b := by
    simpa only [← Nat.cast_smul_eq_nsmul K 2, smul_eq_mul, Nat.cast_ofNat] using hab
  exact mul_left_cancel₀ h2 hab'

section PreLieHyperDiffOpFieldGeneral

variable {K A : Type*} [Field K] [LeftPreLieRing A] [LeftPreLieAlgebra K A]

/-- Over a field $K$ of characteristic not $2$, $(d_1, d_2, d_3)$ is a $(-1, -1, -1)$-hyper
differential operator on $(A, \omega)$ if and only if `(\tilde\omega, N₁, N₂, N₃)` is a hyper
anti-Kähler structure on $A$. -/
theorem isPreLieHyperDiffOp_neg_one_iff_isHyperAntiKahlerStructure_field
    {ω : LinearMap.BilinForm K A} (hω : IsInvariantSkewPreLieForm ω) (h2 : (2 : K) ≠ 0)
    {d : ZMod 3 → A ≃ₗ[K] A} (hd : ∀ i : ZMod 3, IsSymmEnd ω (d i).toLinearMap) :
    IsPreLieHyperDiffOp (fun _ : ZMod 3 ↦ (-1 : K)) d ↔
      IsHyperAntiKahlerStructure
        (inducedAntiKahlerForm ω
          ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) :=
  isPreLieHyperDiffOp_neg_one_iff_isHyperAntiKahlerStructure hω
    (isSMulRegular_two_of_ne_zero_pl h2) hd

/-- Over a field $K$ of characteristic not $2$, $(d_1, d_2, d_3)$ is a $(1, 1, -1)$-hyper
differential operator on $(A, \omega)$ if and only if `(\tilde\omega, N₁, N₂, N₃)` is a
para-hyper anti-Kähler structure on $A$. -/
theorem isPreLieHyperDiffOp_stdParaEps_iff_isParaHyperAntiKahlerStructure_field
    {ω : LinearMap.BilinForm K A} (hω : IsInvariantSkewPreLieForm ω) (h2 : (2 : K) ≠ 0)
    {d : ZMod 3 → A ≃ₗ[K] A} (hd : ∀ i : ZMod 3, IsSymmEnd ω (d i).toLinearMap) :
    IsPreLieHyperDiffOp (stdParaEps K) d ↔
      IsParaHyperAntiKahlerStructure
        (inducedAntiKahlerForm ω
          (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) :=
  isPreLieHyperDiffOp_stdParaEps_iff_isParaHyperAntiKahlerStructure hω
    (isSMulRegular_two_of_ne_zero_pl h2) hd

end PreLieHyperDiffOpFieldGeneral

section PreLieHyperDiffOpFieldFiniteDim

variable {K A : Type*} [Field K] [LeftPreLieRing A] [LeftPreLieAlgebra K A]
  [FiniteDimensional K A]

/-- Finite-dimensional characterization for invertible $\omega$-symmetric endomorphisms
$d_i : A \simeq_K A$: $(d_1, d_2, d_3)$ is an $\varepsilon$-hyper differential operator on $A$
if and only if $(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ with
$\mathscr{B}_i(x, y) = \omega(d_i(x), y)$ is an $\varepsilon$-hyper Hessian structure. -/
theorem isPreLieHyperDiffOp_iff_isHyperHessian
    {ω : LinearMap.BilinForm K A} (hω : IsInvariantSkewPreLieForm ω)
    {ε : ZMod 3 → K} {d : ZMod 3 → A ≃ₗ[K] A}
    (hd : ∀ i : ZMod 3, IsSymmEnd ω (d i).toLinearMap) :
    IsPreLieHyperDiffOp ε d ↔
      IsHyperHessian ε (fun i ↦ antiKahlerForm ω (d i).toLinearMap) := by
  have hωnd := (isInvariantSkewPreLieForm_iff.mp hω).2.1
  rw [isPreLieHyperDiffOp_iff_isHyperHessianWith hω (hessToDual ω hωnd)
      (hessToDual_apply_toDual_apply ω hωnd) hd,
    isHyperHessian_iff_exists_isHyperHessianWith]
  refine ⟨fun h ↦ ⟨fun i ↦ (d i).trans (hessToDual ω hωnd), h⟩, fun ⟨e, h⟩ ↦ ?_⟩
  have heq : e = fun i ↦ (d i).trans (hessToDual ω hωnd) := by
    funext i; ext x y
    simpa only [LinearEquiv.trans_apply, hessToDual_apply_toDual_apply, antiKahlerForm_apply,
      LinearEquiv.coe_toLinearMap] using h.toDual_apply i x y
  rwa [← heq]

/-- Finite-dimensional characterization for $\omega$-symmetric endomorphisms
$d_i \in \mathrm{End}_K(A)$ (not assumed invertible upfront): $(d_1, d_2, d_3)$ consists of
invertible pre-Lie derivations forming an $\varepsilon$-hyper differential operator on $A$ if and
only if $(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ with
$\mathscr{B}_i(x, y) = \omega(d_i(x), y)$ is an $\varepsilon$-hyper Hessian structure. -/
theorem isPreLieHyperDiffOpEnd_iff_isHyperHessian
    {ω : LinearMap.BilinForm K A} (hω : IsInvariantSkewPreLieForm ω)
    {ε : ZMod 3 → K} {d : ZMod 3 → Module.End K A}
    (hd : ∀ i : ZMod 3, IsSymmEnd ω (d i)) :
    IsPreLieHyperDiffOpEnd ε d ↔
      IsHyperHessian ε (fun i ↦ antiKahlerForm ω (d i)) := by
  constructor
  · rintro ⟨e, he, hpre⟩
    have hd_eq : d = fun i ↦ (e i).toLinearMap := funext fun i ↦ (he i).symm
    subst hd_eq
    exact (isPreLieHyperDiffOp_iff_isHyperHessian hω hd).mp hpre
  · intro hhess
    have hinj : ∀ i : ZMod 3, Function.Injective (d i) := fun i x y hxy ↦ by
      have h0 : x - y = 0 := (hhess.isHessianStructure i).2.1.1 (x - y) fun z ↦ by
        rw [antiKahlerForm_apply, map_sub, hxy, sub_self, map_zero, LinearMap.zero_apply]
      exact sub_eq_zero.mp h0
    let e : ZMod 3 → A ≃ₗ[K] A := fun i ↦
      LinearEquiv.ofBijective (d i) ⟨hinj i, LinearMap.injective_iff_surjective.mp (hinj i)⟩
    have he : ∀ i : ZMod 3, (e i).toLinearMap = d i := fun i ↦ LinearMap.ext fun _ ↦ rfl
    have hd_e : ∀ i : ZMod 3, IsSymmEnd ω (e i).toLinearMap := fun i ↦ by rw [he i]; exact hd i
    have hhess_e : IsHyperHessian ε (fun i ↦ antiKahlerForm ω (e i).toLinearMap) := by
      simpa only [he] using hhess
    exact ⟨e, he, (isPreLieHyperDiffOp_iff_isHyperHessian hω hd_e).mpr hhess_e⟩

end PreLieHyperDiffOpFieldFiniteDim

end Papers.arxiv_2604_18927
