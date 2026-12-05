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

public import Papers.arxiv_2604_18927.Cases

/-!
# $\varepsilon$-Hyper Hessian and (Para-)Hyper Anti-Kähler Structures on Pre-Lie Algebras

Formalization of the first half of Section 5.2 of Sofiane Bouarroudj, Jiefeng Liu, and Liwen
Zhang, *Hyper relative differential operators on Lie algebras*, `arXiv:2604.18927v1`, proved under
standard Lean axioms:

1. **$\varepsilon$-hyper Hessian structures**: `IsHyperHessianWith` over arbitrary commutative
   rings, `IsHyperHessian` over finite-dimensional vector spaces via `hessToDual`, their
   equivalence, and properties of the induced metric form `hFlatBilinForm`.
2. **Anti-Hermitian and para-anti-Hermitian structures**: `IsAntiHermitianLieStructure`,
   `IsParaAntiHermitianLieStructure`, and `antiKahlerForm`, together with automatic symmetry and
   nondegeneracy over arbitrary commutative rings.
3. **Hyper and para-hyper anti-Kähler structures**: `IsHyperAntiKahlerStructure`,
   `IsParaHyperAntiKahlerStructure`, `antiKahlerTriple`, and both the fixed-quadruple and
   constructive/existential characterizations in terms of $(-1, -1, -1)$- and
   $(1, 1, -1)$-hyper Hessian structures.

For pre-Lie derivations, invariant skew-symmetric pre-Lie forms, and $\varepsilon$-hyper
differential operators on pre-Lie algebras (the second half of Section 5.2), see
`Papers.arxiv_2604_18927.PreLieHyperDiffOp`.

## Main declarations

- `Papers.arxiv_2604_18927.IsHyperHessianWith`, `IsHyperHessian`, `hFlatBilinForm`
- `Papers.arxiv_2604_18927.antiKahlerForm`, `isHessianStructure_neg_iff`,
  `IsAntiHermitianLieStructure`, `IsParaAntiHermitianLieStructure`
- `Papers.arxiv_2604_18927.IsHyperAntiKahlerStructure`, `IsParaHyperAntiKahlerStructure`,
  `antiKahlerTriple`, `isHyperAntiKahlerStructure_of_isHessianStructure`,
  `isParaHyperAntiKahlerStructure_of_isHessianStructure`
- `Papers.arxiv_2604_18927.isHyperAntiKahlerStructure_iff_isHyperHessianWith`,
  `isParaHyperAntiKahlerStructure_iff_isHyperHessianWith`,
  `isHyperAntiKahlerStructure_iff_isHyperHessian`,
  `isParaHyperAntiKahlerStructure_iff_isHyperHessian`,
  `isHyperHessian_neg_one_iff_exists_isHyperAntiKahlerStructure`,
  `isHyperHessian_stdParaEps_iff_exists_isParaHyperAntiKahlerStructure`

## Source correspondence

Formalizes Section 5.2 (lines 1052–1127: Definitions 5.8, 5.10, and 5.12 and Proposition 5.13
`\label{pro:hyper-hes}`) of `Hyper-differential-operators0120-2.tex`
(`arXiv:2604.18927v1`) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_18927

private lemma zmod3_cases_hh (i : ZMod 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have h : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  exact h i

/-! ### 1. $\varepsilon$-Hyper Hessian Structures -/

section HyperHessianRing

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- A triple $(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ of Hessian structures on a left
pre-Lie algebra $A$, witnessed by coregular dual equivalences $e_i : A \simeq_R A^*$ representing
$\mathscr{B}_i^\natural$, is an *$\varepsilon$-hyper Hessian structure* if $(e_1, e_2, e_3)$ is an
$\varepsilon$-hyper relative differential operator on $A^c$ with respect to the coregular
representation. -/
def IsHyperHessianWith (ε : ZMod 3 → R) (B : ZMod 3 → LinearMap.BilinForm R A)
    (e : ZMod 3 → A ≃ₗ[R] CoregularDual R A) : Prop :=
  (∀ i : ZMod 3, IsHessianStructure (B i)) ∧
    (∀ (i : ZMod 3) (x y : A), (e i x).toDual y = B i x y) ∧
    IsHyperRDO ε e

/-- Definitional unfolding of `IsHyperHessianWith`. -/
theorem isHyperHessianWith_def (ε : ZMod 3 → R) (B : ZMod 3 → LinearMap.BilinForm R A)
    (e : ZMod 3 → A ≃ₗ[R] CoregularDual R A) :
    IsHyperHessianWith ε B e =
      ((∀ i : ZMod 3, IsHessianStructure (B i)) ∧
        (∀ (i : ZMod 3) (x y : A), (e i x).toDual y = B i x y) ∧
        IsHyperRDO ε e) := by rfl

/-- Pointwise characterization of `IsHyperHessianWith`. -/
@[simp, grind =]
theorem isHyperHessianWith_iff {ε : ZMod 3 → R} {B : ZMod 3 → LinearMap.BilinForm R A}
    {e : ZMod 3 → A ≃ₗ[R] CoregularDual R A} :
    IsHyperHessianWith ε B e ↔
      (∀ i : ZMod 3, IsHessianStructure (B i)) ∧
        (∀ (i : ZMod 3) (x y : A), (e i x).toDual y = B i x y) ∧
        IsHyperRDO ε e := by rfl

/-- Every component $\mathscr{B}_i$ of an $\varepsilon$-hyper Hessian structure is a Hessian
structure. -/
theorem IsHyperHessianWith.isHessianStructure {ε : ZMod 3 → R}
    {B : ZMod 3 → LinearMap.BilinForm R A} {e : ZMod 3 → A ≃ₗ[R] CoregularDual R A}
    (h : IsHyperHessianWith ε B e) (i : ZMod 3) : IsHessianStructure (B i) := by
  exact h.1 i

/-- Evaluation identity $\langle e_i(x), y \rangle = \mathscr{B}_i(x, y)$ for
`IsHyperHessianWith`. -/
theorem IsHyperHessianWith.toDual_apply {ε : ZMod 3 → R}
    {B : ZMod 3 → LinearMap.BilinForm R A} {e : ZMod 3 → A ≃ₗ[R] CoregularDual R A}
    (h : IsHyperHessianWith ε B e) (i : ZMod 3) (x y : A) :
    (e i x).toDual y = B i x y := by
  exact h.2.1 i x y

/-- Projection from `IsHyperHessianWith` to `IsHyperRDO`. -/
theorem IsHyperHessianWith.isHyperRDO {ε : ZMod 3 → R}
    {B : ZMod 3 → LinearMap.BilinForm R A} {e : ZMod 3 → A ≃ₗ[R] CoregularDual R A}
    (h : IsHyperHessianWith ε B e) : IsHyperRDO ε e := by
  exact h.2.2

/-- Underlying linear map `(e i).toLinearMap` agrees with `hessFlat (B i)`. -/
theorem IsHyperHessianWith.toLinearMap_eq_hessFlat {ε : ZMod 3 → R}
    {B : ZMod 3 → LinearMap.BilinForm R A} {e : ZMod 3 → A ≃ₗ[R] CoregularDual R A}
    (h : IsHyperHessianWith ε B e) (i : ZMod 3) :
    (e i).toLinearMap = hessFlat (B i) := by
  ext x y
  simpa only [LinearEquiv.coe_toLinearMap, hessFlat_apply_toDual_apply] using h.toDual_apply i x y

private lemma nondegenerate_of_isSymm_of_equiv {B : LinearMap.BilinForm R A} (hsymm : B.IsSymm)
    (e : A ≃ₗ[R] CoregularDual R A) (he : ∀ x y : A, (e x).toDual y = B x y) :
    B.Nondegenerate := by
  have hleft : B.SeparatingLeft := fun x hx ↦ (map_eq_zero_iff e e.injective).mp <| by
    ext y
    simpa only [CoregularDual.toDual_zero, LinearMap.zero_apply, he] using hx y
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ (hsymm.eq y x).trans (hy x)⟩

/-- If each $\mathscr{B}_i$ is symmetric and represented by $e_i : A \simeq_R A^*$ with
`IsHyperRDO ε e`, then $(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ is automatically an
$\varepsilon$-hyper Hessian structure. -/
theorem isHyperHessianWith_of_isSymm {ε : ZMod 3 → R}
    {B : ZMod 3 → LinearMap.BilinForm R A} {e : ZMod 3 → A ≃ₗ[R] CoregularDual R A}
    (hsymm : ∀ i : ZMod 3, (B i).IsSymm)
    (he : ∀ (i : ZMod 3) (x y : A), (e i x).toDual y = B i x y)
    (hrdo : IsHyperRDO ε e) : IsHyperHessianWith ε B e := by
  refine ⟨fun i ↦ ?_, he, hrdo⟩
  have hnd := nondegenerate_of_isSymm_of_equiv (hsymm i) (e i) (he i)
  have hflat : (e i).toLinearMap = hessFlat (B i) := by
    ext x y
    simpa only [LinearEquiv.coe_toLinearMap, hessFlat_apply_toDual_apply] using he i x y
  rw [isHessianStructure_iff_isRelativeDiffOp (hsymm i) hnd, ← hflat]
  exact hrdo.isRelativeDiffOp i

/-- The bilinear form $\langle h^\flat(x), y \rangle$ on $A$ induced by `hFlat ε e`. -/
def hFlatBilinForm (ε : ZMod 3 → R) (e : ZMod 3 → A ≃ₗ[R] CoregularDual R A) :
    LinearMap.BilinForm R A :=
  (CoregularDual.equivDual R A).toLinearMap.comp (hFlat ε e)

/-- Definitional unfolding of `hFlatBilinForm`. -/
theorem hFlatBilinForm_def (ε : ZMod 3 → R) (e : ZMod 3 → A ≃ₗ[R] CoregularDual R A) :
    hFlatBilinForm ε e = (CoregularDual.equivDual R A).toLinearMap.comp (hFlat ε e) := by rfl

/-- Pointwise evaluation of `hFlatBilinForm`. -/
@[simp, grind =]
theorem hFlatBilinForm_apply (ε : ZMod 3 → R) (e : ZMod 3 → A ≃ₗ[R] CoregularDual R A)
    (x y : A) : hFlatBilinForm ε e x y = (hFlat ε e x).toDual y := by rfl

/-- For any $\varepsilon$-hyper Hessian structure, `hFlatBilinForm` satisfies the signed symmetry
relation $\omega(x, y) = (\varepsilon_1 \varepsilon_2 \varepsilon_3) \, \omega(y, x)$. -/
theorem IsHyperHessianWith.hFlatBilinForm_swap {ε : ZMod 3 → R}
    {B : ZMod 3 → LinearMap.BilinForm R A} {e : ZMod 3 → A ≃ₗ[R] CoregularDual R A}
    (h : IsHyperHessianWith ε B e) (x y : A) :
    hFlatBilinForm ε e x y = (ε 1 * ε 2 * ε 3) * hFlatBilinForm ε e y x := by
  let u : A := (e 1).symm (e 2 x)
  let v : A := (e 1).symm (e 3 y)
  have hcore : (e 3 u).toDual y = (e 2 v).toDual x := by
    calc (e 3 u).toDual y
        = B 3 u y := h.toDual_apply 3 u y
      _ = B 3 y u := (h.isHessianStructure 3).1.eq u y
      _ = (e 3 y).toDual u := (h.toDual_apply 3 y u).symm
      _ = (e 1 v).toDual u := by simp only [v, LinearEquiv.apply_symm_apply]
      _ = B 1 v u := h.toDual_apply 1 v u
      _ = B 1 u v := (h.isHessianStructure 1).1.eq v u
      _ = (e 1 u).toDual v := (h.toDual_apply 1 u v).symm
      _ = (e 2 x).toDual v := by simp only [u, LinearEquiv.apply_symm_apply]
      _ = B 2 x v := h.toDual_apply 2 x v
      _ = B 2 v x := (h.isHessianStructure 2).1.eq x v
      _ = (e 2 v).toDual x := (h.toDual_apply 2 v x).symm
  have hnij2 : e 2 v = ε 1 • hFlat ε e y := by
    have hc := (h.isHyperRDO.comp_nijOp_eq 2).1.trans (h.isHyperRDO.comp_nijOp_eq 2).2
    have hcy := LinearMap.congr_fun hc y
    rw [show (2 : ZMod 3) - 1 = 1 by decide] at hcy
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, nijOp_apply,
      show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide,
      LinearMap.smul_apply, v] using hcy
  rw [hFlatBilinForm_apply, hFlatBilinForm_apply, hFlat_apply ε e x, CoregularDual.toDual_smul,
    LinearMap.smul_apply, smul_eq_mul]
  change (ε 3 * ε 2) * (e 3 u).toDual y = (ε 1 * ε 2 * ε 3) * (hFlat ε e y).toDual x
  rw [hcore, hnij2, CoregularDual.toDual_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- For any $\varepsilon$-hyper Hessian structure, `hFlatBilinForm ε e` is nondegenerate. -/
theorem IsHyperHessianWith.nondegenerate_hFlatBilinForm {ε : ZMod 3 → R}
    {B : ZMod 3 → LinearMap.BilinForm R A} {e : ZMod 3 → A ≃ₗ[R] CoregularDual R A}
    (h : IsHyperHessianWith ε B e) : (hFlatBilinForm ε e).Nondegenerate := by
  have hleft : (hFlatBilinForm ε e).SeparatingLeft := fun x hx ↦
    (map_eq_zero_iff h.isHyperRDO.hFlatEquiv h.isHyperRDO.hFlatEquiv.injective).mp <| by
      have hfx : h.isHyperRDO.hFlatEquiv x = hFlat ε e x :=
        LinearMap.congr_fun h.isHyperRDO.toLinearMap_hFlatEquiv x
      rw [hfx]
      ext y
      simpa only [CoregularDual.toDual_zero, LinearMap.zero_apply, hFlatBilinForm_apply] using hx y
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ by rw [h.hFlatBilinForm_swap y x, hy x, mul_zero]⟩

private lemma isAlt_of_swap_neg {M : Type*} [AddCommGroup M] [Module R M]
    {ω : LinearMap.BilinForm R M} (h2 : IsSMulRegular R (2 : ℕ))
    (hskew : ∀ x y : M, ω x y = -ω y x) : ω.IsAlt := by
  intro x
  have hdouble : (2 : ℕ) • ω x x = (2 : ℕ) • (0 : R) := by
    rw [two_nsmul, two_nsmul, add_zero]
    conv_lhs => rhs; rw [hskew x x]
    exact add_neg_cancel _
  exact h2 hdouble

/-- When $\varepsilon_1 \varepsilon_2 \varepsilon_3 = -1$ and $R$ has no $2$-torsion,
`hFlatBilinForm ε e` is alternating. -/
theorem IsHyperHessianWith.isAlt_hFlatBilinForm_of_prod_eq_neg_one {ε : ZMod 3 → R}
    {B : ZMod 3 → LinearMap.BilinForm R A} {e : ZMod 3 → A ≃ₗ[R] CoregularDual R A}
    (h : IsHyperHessianWith ε B e) (hprod : ε 1 * ε 2 * ε 3 = -1)
    (h2 : IsSMulRegular R (2 : ℕ)) : (hFlatBilinForm ε e).IsAlt :=
  isAlt_of_swap_neg h2 fun x y ↦ by rw [h.hFlatBilinForm_swap x y, hprod, neg_one_mul]

end HyperHessianRing

section HyperHessianField

variable {K A : Type*} [Field K] [LeftPreLieRing A] [LeftPreLieAlgebra K A]
  [FiniteDimensional K A]

/-- Finite-dimensional $\varepsilon$-hyper Hessian structure: a triple of Hessian structures
$(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ on $A$ whose musical maps `hessToDual` form an
$\varepsilon$-hyper relative differential operator on $A^c$ with respect to the coregular
representation. -/
def IsHyperHessian (ε : ZMod 3 → K) (B : ZMod 3 → LinearMap.BilinForm K A) : Prop :=
  ∃ hB : ∀ i : ZMod 3, IsHessianStructure (B i),
    IsHyperRDO ε (fun i ↦ hessToDual (B i) (hB i).2.1)

/-- Definitional unfolding of `IsHyperHessian`. -/
theorem isHyperHessian_def (ε : ZMod 3 → K) (B : ZMod 3 → LinearMap.BilinForm K A) :
    IsHyperHessian ε B =
      ∃ hB : ∀ i : ZMod 3, IsHessianStructure (B i),
        IsHyperRDO ε (fun i ↦ hessToDual (B i) (hB i).2.1) := by rfl

/-- Pointwise characterization of `IsHyperHessian`. -/
@[simp, grind =]
theorem isHyperHessian_iff {ε : ZMod 3 → K} {B : ZMod 3 → LinearMap.BilinForm K A} :
    IsHyperHessian ε B ↔
      ∃ hB : ∀ i : ZMod 3, IsHessianStructure (B i),
        IsHyperRDO ε (fun i ↦ hessToDual (B i) (hB i).2.1) := by rfl

/-- Every component of `IsHyperHessian` is a Hessian structure. -/
theorem IsHyperHessian.isHessianStructure {ε : ZMod 3 → K}
    {B : ZMod 3 → LinearMap.BilinForm K A} (h : IsHyperHessian ε B) (i : ZMod 3) :
    IsHessianStructure (B i) := by
  obtain ⟨hB, _⟩ := h
  exact hB i

/-- Equivalence between `IsHyperHessian` and `IsHyperHessianWith` via `hessToDual` when each
$\mathscr{B}_i$ is a Hessian structure. -/
theorem isHyperHessian_iff_isHyperHessianWith_hessToDual {ε : ZMod 3 → K}
    {B : ZMod 3 → LinearMap.BilinForm K A} (hB : ∀ i : ZMod 3, IsHessianStructure (B i)) :
    IsHyperHessian ε B ↔
      IsHyperHessianWith ε B (fun i ↦ hessToDual (B i) (hB i).2.1) := by
  rw [isHyperHessian_iff, isHyperHessianWith_iff]
  exact ⟨fun ⟨_, hrdo⟩ ↦ ⟨hB, fun _ _ _ ↦ rfl, hrdo⟩, fun ⟨_, _, hrdo⟩ ↦ ⟨hB, hrdo⟩⟩

/-- `IsHyperHessian ε B` holds if and only if there exists a family of coregular dual
equivalences `e` satisfying `IsHyperHessianWith ε B e`. -/
theorem isHyperHessian_iff_exists_isHyperHessianWith {ε : ZMod 3 → K}
    {B : ZMod 3 → LinearMap.BilinForm K A} :
    IsHyperHessian ε B ↔
      ∃ e : ZMod 3 → A ≃ₗ[K] CoregularDual K A, IsHyperHessianWith ε B e := by
  rw [isHyperHessian_iff]
  constructor
  · rintro ⟨hB, hrdo⟩
    exact ⟨fun i ↦ hessToDual (B i) (hB i).2.1,
      isHyperHessianWith_iff.mpr ⟨hB, fun _ _ _ ↦ rfl, hrdo⟩⟩
  · rintro ⟨e, h⟩
    obtain ⟨hB, he, hrdo⟩ := isHyperHessianWith_iff.mp h
    refine ⟨hB, ?_⟩
    have heq : e = fun i ↦ hessToDual (B i) (hB i).2.1 := by
      funext i; ext x y; exact he i x y
    rwa [← heq]

end HyperHessianField

/-! ### 2. Anti-Hermitian and Para-Anti-Hermitian Structures -/

section AntiKahlerFormBasic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The bilinear form $\mathscr{B}(x, y) = \omega(I(x), y)$ associated to a bilinear form $\omega$
and a linear endomorphism $I$. -/
def antiKahlerForm (ω : LinearMap.BilinForm R M) (I : Module.End R M) :
    LinearMap.BilinForm R M :=
  ω.compl₁₂ I LinearMap.id

/-- Definitional unfolding of `antiKahlerForm`. -/
theorem antiKahlerForm_def (ω : LinearMap.BilinForm R M) (I : Module.End R M) :
    antiKahlerForm ω I = ω.compl₁₂ I LinearMap.id := by rfl

/-- Pointwise evaluation of `antiKahlerForm`. -/
@[simp, grind =]
theorem antiKahlerForm_apply (ω : LinearMap.BilinForm R M) (I : Module.End R M) (x y : M) :
    antiKahlerForm ω I x y = ω (I x) y := by rfl

/-- Negating the endomorphism negates `antiKahlerForm`. -/
@[simp, grind =]
theorem antiKahlerForm_neg_right (ω : LinearMap.BilinForm R M) (I : Module.End R M) :
    antiKahlerForm ω (-I) = -antiKahlerForm ω I := by
  ext x y
  simp only [antiKahlerForm_apply, LinearMap.neg_apply, map_neg]

end AntiKahlerFormBasic

section HessianNeg

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- Negating a bilinear form preserves `IsHessianStructure`. -/
theorem isHessianStructure_neg_iff {B : LinearMap.BilinForm R A} :
    IsHessianStructure (-B) ↔ IsHessianStructure B := by
  have haux : ∀ C : LinearMap.BilinForm R A, IsHessianStructure C → IsHessianStructure (-C) := by
    intro C ⟨hs, ⟨hl, hr⟩, hc⟩
    refine ⟨⟨fun x y ↦ ?_⟩, ⟨fun x hx ↦ hl x fun y ↦ ?_, fun y hy ↦ hr y fun x ↦ ?_⟩,
      fun x y z ↦ ?_⟩
    · simp only [LinearMap.neg_apply, hs.eq x y]
    · simpa only [LinearMap.neg_apply, neg_eq_zero] using hx y
    · simpa only [LinearMap.neg_apply, neg_eq_zero] using hy x
    · simp only [LinearMap.neg_apply]
      calc -C (x * y) z - -C x (y * z)
          = -(C (x * y) z - C x (y * z)) := by abel
        _ = -(C (y * x) z - C y (x * z)) := by rw [hc x y z]
        _ = -C (y * x) z - -C y (x * z) := by abel
  exact ⟨fun h ↦ neg_neg B ▸ haux (-B) h, haux B⟩

end HessianNeg

section AntiHermitian

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An *anti-Hermitian structure* on a Lie algebra $L$ is a nondegenerate alternating bilinear form
$\omega$ paired with a complex structure $I$ satisfying $\omega(I(x), I(y)) = \omega(x, y)$. -/
def IsAntiHermitianLieStructure (ω : LinearMap.BilinForm R L) (I : Module.End R L) : Prop :=
  ω.IsAlt ∧ ω.Nondegenerate ∧ IsComplexOp I ∧ ∀ x y : L, ω (I x) (I y) = ω x y

/-- Definitional unfolding of `IsAntiHermitianLieStructure`. -/
theorem isAntiHermitianLieStructure_def (ω : LinearMap.BilinForm R L) (I : Module.End R L) :
    IsAntiHermitianLieStructure ω I =
      (ω.IsAlt ∧ ω.Nondegenerate ∧ IsComplexOp I ∧ ∀ x y : L, ω (I x) (I y) = ω x y) := by rfl

/-- Pointwise characterization of `IsAntiHermitianLieStructure`. -/
@[simp, grind =]
theorem isAntiHermitianLieStructure_iff {ω : LinearMap.BilinForm R L} {I : Module.End R L} :
    IsAntiHermitianLieStructure ω I ↔
      ω.IsAlt ∧ ω.Nondegenerate ∧ IsComplexOp I ∧ ∀ x y : L, ω (I x) (I y) = ω x y := by rfl

/-- A *para-anti-Hermitian structure* on a Lie algebra $L$ is a nondegenerate alternating bilinear
form $\omega$ paired with a para-complex structure $I$ satisfying
$\omega(I(x), I(y)) = -\omega(x, y)$. -/
def IsParaAntiHermitianLieStructure (ω : LinearMap.BilinForm R L) (I : Module.End R L) : Prop :=
  ω.IsAlt ∧ ω.Nondegenerate ∧ IsParaComplexOp I ∧ ∀ x y : L, ω (I x) (I y) = -ω x y

/-- Definitional unfolding of `IsParaAntiHermitianLieStructure`. -/
theorem isParaAntiHermitianLieStructure_def (ω : LinearMap.BilinForm R L) (I : Module.End R L) :
    IsParaAntiHermitianLieStructure ω I =
      (ω.IsAlt ∧ ω.Nondegenerate ∧ IsParaComplexOp I ∧ ∀ x y : L, ω (I x) (I y) = -ω x y) := by
  rfl

/-- Pointwise characterization of `IsParaAntiHermitianLieStructure`. -/
@[simp, grind =]
theorem isParaAntiHermitianLieStructure_iff {ω : LinearMap.BilinForm R L} {I : Module.End R L} :
    IsParaAntiHermitianLieStructure ω I ↔
      ω.IsAlt ∧ ω.Nondegenerate ∧ IsParaComplexOp I ∧ ∀ x y : L, ω (I x) (I y) = -ω x y := by rfl

/-- Skew-adjointness $\omega(I(x), y) = -\omega(x, I(y))$ of an anti-Hermitian structure. -/
theorem IsAntiHermitianLieStructure.apply_left_eq_neg_apply_right
    {ω : LinearMap.BilinForm R L} {I : Module.End R L}
    (h : IsAntiHermitianLieStructure ω I) (x y : L) :
    ω (I x) y = -ω x (I y) := by
  have hsq : I (I y) = -y := by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (isComplexOp_iff.mp h.2.2.1).1 y
  have hinv := h.2.2.2 x (I y)
  rw [hsq, map_neg] at hinv
  exact neg_eq_iff_eq_neg.mp hinv

/-- Skew-adjointness $\omega(I(x), y) = -\omega(x, I(y))$ of a para-anti-Hermitian structure. -/
theorem IsParaAntiHermitianLieStructure.apply_left_eq_neg_apply_right
    {ω : LinearMap.BilinForm R L} {I : Module.End R L}
    (h : IsParaAntiHermitianLieStructure ω I) (x y : L) :
    ω (I x) y = -ω x (I y) := by
  have hsq : I (I y) = y := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (isParaComplexOp_iff.mp h.2.2.1).1 y
  have hinv := h.2.2.2 x (I y)
  rwa [hsq] at hinv

private lemma nondegenerate_antiKahlerForm_of_symm_of_inv {M : Type*} [AddCommGroup M] [Module R M]
    {ω : LinearMap.BilinForm R M} {I J : Module.End R M} (hnd : ω.Nondegenerate)
    (hsymm : (antiKahlerForm ω I).IsSymm) (hJI : J ∘ₗ I = LinearMap.id) :
    (antiKahlerForm ω I).Nondegenerate := by
  have hleft : (antiKahlerForm ω I).SeparatingLeft := fun x hx ↦ by
    have hIx : I x = 0 := hnd.1 (I x) hx
    have hJ : J (I x) = x := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hJI x
    rw [← hJ, hIx, map_zero]
  exact ⟨hleft, fun y hy ↦ hleft y fun x ↦ (hsymm.eq y x).trans (hy x)⟩

/-- For any anti-Hermitian structure $(\omega, I)$, `antiKahlerForm ω I` is symmetric over any
commutative ring. -/
theorem IsAntiHermitianLieStructure.isSymm_antiKahlerForm
    {ω : LinearMap.BilinForm R L} {I : Module.End R L}
    (h : IsAntiHermitianLieStructure ω I) : (antiKahlerForm ω I).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [antiKahlerForm_apply]
  rw [h.apply_left_eq_neg_apply_right x y, h.1.neg_eq x (I y)]

/-- For any anti-Hermitian structure $(\omega, I)$, `antiKahlerForm ω I` is nondegenerate. -/
theorem IsAntiHermitianLieStructure.nondegenerate_antiKahlerForm
    {ω : LinearMap.BilinForm R L} {I : Module.End R L}
    (h : IsAntiHermitianLieStructure ω I) : (antiKahlerForm ω I).Nondegenerate := by
  exact nondegenerate_antiKahlerForm_of_symm_of_inv (J := -I) h.2.1 h.isSymm_antiKahlerForm
    (by rw [LinearMap.neg_comp, (isComplexOp_iff.mp h.2.2.1).1, neg_neg])

/-- For any para-anti-Hermitian structure $(\omega, I)$, `antiKahlerForm ω I` is symmetric over
any commutative ring. -/
theorem IsParaAntiHermitianLieStructure.isSymm_antiKahlerForm
    {ω : LinearMap.BilinForm R L} {I : Module.End R L}
    (h : IsParaAntiHermitianLieStructure ω I) : (antiKahlerForm ω I).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [antiKahlerForm_apply]
  rw [h.apply_left_eq_neg_apply_right x y, h.1.neg_eq x (I y)]

/-- For any para-anti-Hermitian structure $(\omega, I)$, `antiKahlerForm ω I` is nondegenerate. -/
theorem IsParaAntiHermitianLieStructure.nondegenerate_antiKahlerForm
    {ω : LinearMap.BilinForm R L} {I : Module.End R L}
    (h : IsParaAntiHermitianLieStructure ω I) : (antiKahlerForm ω I).Nondegenerate := by
  exact nondegenerate_antiKahlerForm_of_symm_of_inv h.2.1 h.isSymm_antiKahlerForm
    (isParaComplexOp_iff.mp h.2.2.1).1

end AntiHermitian

/-! ### 3. Hyper and Para-Hyper Anti-Kähler Structures -/

section AntiKahlerStructures

variable {R A : Type*} [CommRing R] [LeftPreLieRing A] [LeftPreLieAlgebra R A]

/-- A quadruple $(\omega, I_1, I_2, I_3)$ on a left pre-Lie algebra $A$ is a *hyper anti-Kähler
structure* if $(\omega, I_1)$ and $(\omega, I_2)$ are anti-Hermitian structures on $A^c$,
$I_3 = I_1 \circ I_2$, $I_1 \circ I_2 = -I_2 \circ I_1$, and the forms
$\mathscr{B}_i(x, y) = \omega(I_i(x), y)$ are Hessian structures on $A$ for $i = 1, 2, 3$. -/
def IsHyperAntiKahlerStructure (ω : LinearMap.BilinForm R A)
    (I₁ I₂ I₃ : Module.End R A) : Prop :=
  IsAntiHermitianLieStructure ω I₁ ∧
    IsAntiHermitianLieStructure ω I₂ ∧
    I₃ = I₁ ∘ₗ I₂ ∧
    I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
    IsHessianStructure (antiKahlerForm ω I₁) ∧
    IsHessianStructure (antiKahlerForm ω I₂) ∧
    IsHessianStructure (antiKahlerForm ω I₃)

/-- Definitional unfolding of `IsHyperAntiKahlerStructure`. -/
theorem isHyperAntiKahlerStructure_def (ω : LinearMap.BilinForm R A)
    (I₁ I₂ I₃ : Module.End R A) :
    IsHyperAntiKahlerStructure ω I₁ I₂ I₃ =
      (IsAntiHermitianLieStructure ω I₁ ∧
        IsAntiHermitianLieStructure ω I₂ ∧
        I₃ = I₁ ∘ₗ I₂ ∧
        I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
        IsHessianStructure (antiKahlerForm ω I₁) ∧
        IsHessianStructure (antiKahlerForm ω I₂) ∧
        IsHessianStructure (antiKahlerForm ω I₃)) := by rfl

/-- Pointwise characterization of `IsHyperAntiKahlerStructure`. -/
@[simp, grind =]
theorem isHyperAntiKahlerStructure_iff {ω : LinearMap.BilinForm R A}
    {I₁ I₂ I₃ : Module.End R A} :
    IsHyperAntiKahlerStructure ω I₁ I₂ I₃ ↔
      IsAntiHermitianLieStructure ω I₁ ∧
        IsAntiHermitianLieStructure ω I₂ ∧
        I₃ = I₁ ∘ₗ I₂ ∧
        I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
        IsHessianStructure (antiKahlerForm ω I₁) ∧
        IsHessianStructure (antiKahlerForm ω I₂) ∧
        IsHessianStructure (antiKahlerForm ω I₃) := by rfl

/-- A quadruple $(\omega, I_1, I_2, I_3)$ on a left pre-Lie algebra $A$ is a *para-hyper
anti-Kähler structure* if $(\omega, I_1)$ and $(\omega, I_2)$ are para-anti-Hermitian structures
on $A^c$, $I_3 = I_1 \circ I_2$, $I_1 \circ I_2 = -I_2 \circ I_1$, and the forms
$\mathscr{B}_i(x, y) = \omega(I_i(x), y)$ are Hessian structures on $A$ for $i = 1, 2, 3$. -/
def IsParaHyperAntiKahlerStructure (ω : LinearMap.BilinForm R A)
    (I₁ I₂ I₃ : Module.End R A) : Prop :=
  IsParaAntiHermitianLieStructure ω I₁ ∧
    IsParaAntiHermitianLieStructure ω I₂ ∧
    I₃ = I₁ ∘ₗ I₂ ∧
    I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
    IsHessianStructure (antiKahlerForm ω I₁) ∧
    IsHessianStructure (antiKahlerForm ω I₂) ∧
    IsHessianStructure (antiKahlerForm ω I₃)

/-- Definitional unfolding of `IsParaHyperAntiKahlerStructure`. -/
theorem isParaHyperAntiKahlerStructure_def (ω : LinearMap.BilinForm R A)
    (I₁ I₂ I₃ : Module.End R A) :
    IsParaHyperAntiKahlerStructure ω I₁ I₂ I₃ =
      (IsParaAntiHermitianLieStructure ω I₁ ∧
        IsParaAntiHermitianLieStructure ω I₂ ∧
        I₃ = I₁ ∘ₗ I₂ ∧
        I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
        IsHessianStructure (antiKahlerForm ω I₁) ∧
        IsHessianStructure (antiKahlerForm ω I₂) ∧
        IsHessianStructure (antiKahlerForm ω I₃)) := by rfl

/-- Pointwise characterization of `IsParaHyperAntiKahlerStructure`. -/
@[simp, grind =]
theorem isParaHyperAntiKahlerStructure_iff {ω : LinearMap.BilinForm R A}
    {I₁ I₂ I₃ : Module.End R A} :
    IsParaHyperAntiKahlerStructure ω I₁ I₂ I₃ ↔
      IsParaAntiHermitianLieStructure ω I₁ ∧
        IsParaAntiHermitianLieStructure ω I₂ ∧
        I₃ = I₁ ∘ₗ I₂ ∧
        I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
        IsHessianStructure (antiKahlerForm ω I₁) ∧
        IsHessianStructure (antiKahlerForm ω I₂) ∧
        IsHessianStructure (antiKahlerForm ω I₃) := by rfl

private lemma isSymm_antiKahlerForm_comp_of_skew {M : Type*} [AddCommGroup M] [Module R M]
    {ω : LinearMap.BilinForm R M} {I₁ I₂ : Module.End R M} (halt : ω.IsAlt)
    (h1 : ∀ x y : M, ω (I₁ x) y = -ω x (I₁ y))
    (h2 : ∀ x y : M, ω (I₂ x) y = -ω x (I₂ y))
    (hanti : I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁)) :
    (antiKahlerForm ω (I₁ ∘ₗ I₂)).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  have hay : I₂ (I₁ y) = -I₁ (I₂ y) := by
    have h' := LinearMap.congr_fun hanti y
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h'
    exact neg_eq_iff_eq_neg.mp h'.symm
  simp only [antiKahlerForm_apply, LinearMap.comp_apply]
  rw [h1 (I₂ x) y, h2 x (I₁ y), neg_neg, hay, map_neg, halt.neg_eq x (I₁ (I₂ y))]

private lemma comp_sq_neg_id_of_sq {M : Type*} [AddCommGroup M] [Module R M] {s : R}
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

/-- Automatic symmetry of $\mathscr{B}_3 = \omega(I_1 I_2(\cdot), \cdot)$ for anticommuting
anti-Hermitian structures. -/
theorem isSymm_antiKahlerForm_comp_of_antiHermitian
    {ω : LinearMap.BilinForm R A} {I₁ I₂ : Module.End R A}
    (h1 : IsAntiHermitianLieStructure ω I₁) (h2 : IsAntiHermitianLieStructure ω I₂)
    (hanti : I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁)) :
    (antiKahlerForm ω (I₁ ∘ₗ I₂)).IsSymm := by
  exact isSymm_antiKahlerForm_comp_of_skew h1.1 h1.apply_left_eq_neg_apply_right
    h2.apply_left_eq_neg_apply_right hanti

/-- Automatic nondegeneracy of $\mathscr{B}_3 = \omega(I_1 I_2(\cdot), \cdot)$ for anticommuting
anti-Hermitian structures. -/
theorem nondegenerate_antiKahlerForm_comp_of_antiHermitian
    {ω : LinearMap.BilinForm R A} {I₁ I₂ : Module.End R A}
    (h1 : IsAntiHermitianLieStructure ω I₁) (h2 : IsAntiHermitianLieStructure ω I₂)
    (hanti : I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁)) :
    (antiKahlerForm ω (I₁ ∘ₗ I₂)).Nondegenerate := by
  have hsq := comp_sq_neg_id_of_sq (s := (-1 : R)) (by ring)
    (I₁ := I₁) (I₂ := I₂)
    (by rw [neg_one_smul]; exact (isComplexOp_iff.mp h1.2.2.1).1)
    (by rw [neg_one_smul]; exact (isComplexOp_iff.mp h2.2.2.1).1) hanti
  exact nondegenerate_antiKahlerForm_of_symm_of_inv (J := -(I₁ ∘ₗ I₂)) h1.2.1
    (isSymm_antiKahlerForm_comp_of_antiHermitian h1 h2 hanti)
    (by rw [LinearMap.neg_comp, hsq, neg_neg])

/-- Automatic symmetry of $\mathscr{B}_3 = \omega(I_1 I_2(\cdot), \cdot)$ for anticommuting
para-anti-Hermitian structures. -/
theorem isSymm_antiKahlerForm_comp_of_paraAntiHermitian
    {ω : LinearMap.BilinForm R A} {I₁ I₂ : Module.End R A}
    (h1 : IsParaAntiHermitianLieStructure ω I₁) (h2 : IsParaAntiHermitianLieStructure ω I₂)
    (hanti : I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁)) :
    (antiKahlerForm ω (I₁ ∘ₗ I₂)).IsSymm := by
  exact isSymm_antiKahlerForm_comp_of_skew h1.1 h1.apply_left_eq_neg_apply_right
    h2.apply_left_eq_neg_apply_right hanti

/-- Automatic nondegeneracy of $\mathscr{B}_3 = \omega(I_1 I_2(\cdot), \cdot)$ for anticommuting
para-anti-Hermitian structures. -/
theorem nondegenerate_antiKahlerForm_comp_of_paraAntiHermitian
    {ω : LinearMap.BilinForm R A} {I₁ I₂ : Module.End R A}
    (h1 : IsParaAntiHermitianLieStructure ω I₁) (h2 : IsParaAntiHermitianLieStructure ω I₂)
    (hanti : I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁)) :
    (antiKahlerForm ω (I₁ ∘ₗ I₂)).Nondegenerate := by
  have hsq := comp_sq_neg_id_of_sq (s := (1 : R)) (by ring)
    (I₁ := I₁) (I₂ := I₂)
    (by rw [one_smul]; exact (isParaComplexOp_iff.mp h1.2.2.1).1)
    (by rw [one_smul]; exact (isParaComplexOp_iff.mp h2.2.2.1).1) hanti
  exact nondegenerate_antiKahlerForm_of_symm_of_inv (J := -(I₁ ∘ₗ I₂)) h1.2.1
    (isSymm_antiKahlerForm_comp_of_paraAntiHermitian h1 h2 hanti)
    (by rw [LinearMap.neg_comp, hsq, neg_neg])

/-- Criterion for `IsHyperAntiKahlerStructure` from alternating nondegeneracy of $\omega$,
anticommuting complex structures $I_1, I_2$ on $A^c$ with $I_3 = I_1 \circ I_2$, and the Hessian
conditions on `antiKahlerForm ω Iᵢ` (which automatically imply $\omega(I_i x, I_i y) = \omega(x,y)$
for $i = 1, 2$). -/
theorem isHyperAntiKahlerStructure_of_isHessianStructure
    {ω : LinearMap.BilinForm R A} {I₁ I₂ I₃ : Module.End R A}
    (halt : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hI1 : IsComplexOp I₁) (hI2 : IsComplexOp I₂)
    (hI3 : I₃ = I₁ ∘ₗ I₂) (hanti : I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁))
    (hB1 : IsHessianStructure (antiKahlerForm ω I₁))
    (hB2 : IsHessianStructure (antiKahlerForm ω I₂))
    (hB3 : IsHessianStructure (antiKahlerForm ω I₃)) :
    IsHyperAntiKahlerStructure ω I₁ I₂ I₃ := by
  have hinv : ∀ I : Module.End R A, IsComplexOp I → IsHessianStructure (antiKahlerForm ω I) →
      ∀ x y : A, ω (I x) (I y) = ω x y := fun I hI hB x y ↦ by
    have hIy : I (I y) = -y := by
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
        LinearMap.congr_fun (isComplexOp_iff.mp hI).1 y
    calc ω (I x) (I y)
        = antiKahlerForm ω I x (I y) := by rfl
      _ = antiKahlerForm ω I (I y) x := hB.1.eq x (I y)
      _ = ω (I (I y)) x := by rfl
      _ = -ω y x := by rw [hIy, map_neg, LinearMap.neg_apply]
      _ = ω x y := halt.neg_eq y x
  exact ⟨⟨halt, hnd, hI1, hinv I₁ hI1 hB1⟩, ⟨halt, hnd, hI2, hinv I₂ hI2 hB2⟩,
    hI3, hanti, hB1, hB2, hB3⟩

/-- Criterion for `IsParaHyperAntiKahlerStructure` from alternating nondegeneracy of $\omega$,
anticommuting para-complex structures $I_1, I_2$ on $A^c$ with $I_3 = I_1 \circ I_2$, and the
Hessian conditions on `antiKahlerForm ω Iᵢ` (which automatically imply
$\omega(I_i x, I_i y) = -\omega(x, y)$ for $i = 1, 2$). -/
theorem isParaHyperAntiKahlerStructure_of_isHessianStructure
    {ω : LinearMap.BilinForm R A} {I₁ I₂ I₃ : Module.End R A}
    (halt : ω.IsAlt) (hnd : ω.Nondegenerate)
    (hI1 : IsParaComplexOp I₁) (hI2 : IsParaComplexOp I₂)
    (hI3 : I₃ = I₁ ∘ₗ I₂) (hanti : I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁))
    (hB1 : IsHessianStructure (antiKahlerForm ω I₁))
    (hB2 : IsHessianStructure (antiKahlerForm ω I₂))
    (hB3 : IsHessianStructure (antiKahlerForm ω I₃)) :
    IsParaHyperAntiKahlerStructure ω I₁ I₂ I₃ := by
  have hinv : ∀ I : Module.End R A, IsParaComplexOp I → IsHessianStructure (antiKahlerForm ω I) →
      ∀ x y : A, ω (I x) (I y) = -ω x y := fun I hI hB x y ↦ by
    have hIy : I (I y) = y := by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
        LinearMap.congr_fun (isParaComplexOp_iff.mp hI).1 y
    calc ω (I x) (I y)
        = antiKahlerForm ω I x (I y) := by rfl
      _ = antiKahlerForm ω I (I y) x := hB.1.eq x (I y)
      _ = ω (I (I y)) x := by rfl
      _ = ω y x := by rw [hIy]
      _ = -ω x y := (halt.neg_eq x y).symm
  exact ⟨⟨halt, hnd, hI1, hinv I₁ hI1 hB1⟩, ⟨halt, hnd, hI2, hinv I₂ hI2 hB2⟩,
    hI3, hanti, hB1, hB2, hB3⟩

/-- Indexed triple $(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ on $\mathbb{Z}_3$ with
$\mathscr{B}_i(x, y) = \omega(I_i(x), y)$ (where $3 = (0 : \mathbb{Z}_3)$). -/
def antiKahlerTriple (ω : LinearMap.BilinForm R A) (I₁ I₂ I₃ : Module.End R A) :
    ZMod 3 → LinearMap.BilinForm R A :=
  fun i ↦
    if i = 1 then antiKahlerForm ω I₁
    else if i = 2 then antiKahlerForm ω I₂
    else antiKahlerForm ω I₃

/-- Definitional unfolding of `antiKahlerTriple`. -/
theorem antiKahlerTriple_def (ω : LinearMap.BilinForm R A) (I₁ I₂ I₃ : Module.End R A)
    (i : ZMod 3) :
    antiKahlerTriple ω I₁ I₂ I₃ i =
      if i = 1 then antiKahlerForm ω I₁
      else if i = 2 then antiKahlerForm ω I₂
      else antiKahlerForm ω I₃ := by rfl

/-- First component `antiKahlerTriple ω I₁ I₂ I₃ 1 = antiKahlerForm ω I₁`. -/
@[simp, grind =]
theorem antiKahlerTriple_one (ω : LinearMap.BilinForm R A) (I₁ I₂ I₃ : Module.End R A) :
    antiKahlerTriple ω I₁ I₂ I₃ 1 = antiKahlerForm ω I₁ := by rfl

/-- Second component `antiKahlerTriple ω I₁ I₂ I₃ 2 = antiKahlerForm ω I₂`. -/
@[simp, grind =]
theorem antiKahlerTriple_two (ω : LinearMap.BilinForm R A) (I₁ I₂ I₃ : Module.End R A) :
    antiKahlerTriple ω I₁ I₂ I₃ 2 = antiKahlerForm ω I₂ := by
  rw [antiKahlerTriple_def]
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [h21]

/-- Zero-index component `antiKahlerTriple ω I₁ I₂ I₃ 0 = antiKahlerForm ω I₃`. -/
@[simp, grind =]
theorem antiKahlerTriple_zero (ω : LinearMap.BilinForm R A) (I₁ I₂ I₃ : Module.End R A) :
    antiKahlerTriple ω I₁ I₂ I₃ 0 = antiKahlerForm ω I₃ := by
  rw [antiKahlerTriple_def]
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  simp [h01, h02]

/-- Third component `antiKahlerTriple ω I₁ I₂ I₃ 3 = antiKahlerForm ω I₃`. -/
theorem antiKahlerTriple_three (ω : LinearMap.BilinForm R A) (I₁ I₂ I₃ : Module.End R A) :
    antiKahlerTriple ω I₁ I₂ I₃ 3 = antiKahlerForm ω I₃ :=
  antiKahlerTriple_zero ω I₁ I₂ I₃

/-! ### 4. Equivalence with $(-1,-1,-1)$- and $(1,1,-1)$-Hyper Hessian Structures -/

private def equivOfSqNegId {M : Type*} [AddCommGroup M] [Module R M] {I : Module.End R M}
    (hI : I ∘ₗ I = -LinearMap.id) : M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap I (-I)
    (by rw [LinearMap.comp_neg, hI, neg_neg])
    (by rw [LinearMap.neg_comp, hI, neg_neg])

private def equivOfSqId {M : Type*} [AddCommGroup M] [Module R M] {I : Module.End R M}
    (hI : I ∘ₗ I = LinearMap.id) : M ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap I I hI hI

private lemma anticomm_of_sq_nijOp_three {M : Type*} [AddCommGroup M] [Module R M] {s : R}
    (hs : s * s = 1) {I₁ I₂ : Module.End R M}
    (h1 : I₁ ∘ₗ I₁ = s • LinearMap.id) (h2 : I₂ ∘ₗ I₂ = s • LinearMap.id)
    (hN3 : ((s • I₂) ∘ₗ I₁) ∘ₗ ((s • I₂) ∘ₗ I₁) = -LinearMap.id) :
    I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) := by
  have h1x : ∀ y, I₁ (I₁ y) = s • y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun h1 y
  have h2x : ∀ y, I₂ (I₂ y) = s • y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun h2 y
  ext x
  have hx := congrArg (fun z ↦ s • I₂ z) (LinearMap.congr_fun hN3 (I₁ x))
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.id_apply,
    map_smul, map_neg, h1x x, h2x, smul_smul, smul_neg] at hx
  have hs4 : s * (s * s * s * s) = s := by
    calc s * (s * s * s * s)
        = s * ((s * s) * (s * s)) := by ring
      _ = s := by rw [hs]; ring
  rw [hs4] at hx
  have hx' := congrArg (s • ·) hx
  simpa only [LinearMap.comp_apply, LinearMap.neg_apply, smul_smul, hs, one_smul, smul_neg]
    using hx'

/-- Under the standing setup where $(\omega, I_1)$ and $(\omega, I_2)$ are anti-Hermitian
structures on $A^c$, $I_3 = I_1 \circ I_2$, and $e_\omega : A \simeq_R A^*$ represents $\omega$,
$(\omega, I_1, I_2, I_3)$ is a hyper anti-Kähler structure if and only if
$(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ is a $(-1, -1, -1)$-hyper Hessian structure. -/
theorem isHyperAntiKahlerStructure_iff_isHyperHessianWith
    {ω : LinearMap.BilinForm R A} (eω : A ≃ₗ[R] CoregularDual R A)
    (heω : ∀ x y : A, (eω x).toDual y = ω x y)
    {I₁ I₂ I₃ : Module.End R A}
    (hI1 : IsAntiHermitianLieStructure ω I₁) (hI2 : IsAntiHermitianLieStructure ω I₂)
    (hI3 : I₃ = I₁ ∘ₗ I₂) :
    IsHyperAntiKahlerStructure ω I₁ I₂ I₃ ↔
      ∃ e : ZMod 3 → A ≃ₗ[R] CoregularDual R A,
        IsHyperHessianWith (fun _ : ZMod 3 ↦ (-1 : R)) (antiKahlerTriple ω I₁ I₂ I₃) e := by
  have h1sq : I₁ ∘ₗ I₁ = -LinearMap.id := (isComplexOp_iff.mp hI1.2.2.1).1
  have h2sq : I₂ ∘ₗ I₂ = -LinearMap.id := (isComplexOp_iff.mp hI2.2.2.1).1
  constructor
  · intro ⟨_, _, _, hanti, hB1, hB2, hB3⟩
    subst hI3
    have h3sq := comp_sq_neg_id_of_sq (s := (-1 : R)) (by ring)
      (I₁ := I₁) (I₂ := I₂)
      (by rw [neg_one_smul]; exact h1sq) (by rw [neg_one_smul]; exact h2sq) hanti
    let e : ZMod 3 → A ≃ₗ[R] CoregularDual R A := fun i ↦
      if i = 1 then (equivOfSqNegId h1sq).trans eω
      else if i = 2 then (equivOfSqNegId h2sq).trans eω
      else (equivOfSqNegId h3sq).trans eω
    have he : ∀ (i : ZMod 3) (x y : A),
        (e i x).toDual y = antiKahlerTriple ω I₁ I₂ (I₁ ∘ₗ I₂) i x y := by
      intro i x y
      rcases zmod3_cases_hh i with rfl | rfl | rfl
      · have h01 : (0 : ZMod 3) ≠ 1 := by decide
        have h02 : (0 : ZMod 3) ≠ 2 := by decide
        simp only [e, h01, h02, ↓reduceIte, antiKahlerTriple_zero, antiKahlerForm_apply]
        exact heω ((I₁ ∘ₗ I₂) x) y
      · simp only [e, ↓reduceIte, antiKahlerTriple_one, antiKahlerForm_apply]
        exact heω (I₁ x) y
      · have h21 : (2 : ZMod 3) ≠ 1 := by decide
        simp only [e, h21, ↓reduceIte, antiKahlerTriple_two, antiKahlerForm_apply]
        exact heω (I₂ x) y
    have hB : ∀ i : ZMod 3, IsHessianStructure (antiKahlerTriple ω I₁ I₂ (I₁ ∘ₗ I₂) i) := by
      intro i; rcases zmod3_cases_hh i with rfl | rfl | rfl
      · rwa [antiKahlerTriple_zero]
      · rwa [antiKahlerTriple_one]
      · rwa [antiKahlerTriple_two]
    have hdrdo : ∀ i : ZMod 3, IsRelativeDiffOp (e i).toLinearMap := fun i ↦ by
      have hflat : (e i).toLinearMap = hessFlat (antiKahlerTriple ω I₁ I₂ (I₁ ∘ₗ I₂) i) := by
        ext x y; exact he i x y
      rw [hflat]
      exact (isHessianStructure_iff_isRelativeDiffOp (hB i).1 (hB i).2.1).mp (hB i)
    have hstrict : IsStrictHyperRDO (fun _ : ZMod 3 ↦ (-1 : R)) e := by
      rw [isStrictHyperRDO_iff_exists_complex]
      refine ⟨eω, I₁, I₂, hI1.2.2.1, hI2.2.2.1, hanti, ?_, ?_, ?_, hdrdo⟩
      · ext x; rfl
      · have h21 : (2 : ZMod 3) ≠ 1 := by decide
        ext x; simp [e, h21]; rfl
      · have h31 : (3 : ZMod 3) ≠ 1 := by decide
        have h32 : (3 : ZMod 3) ≠ 2 := by decide
        ext x; simp [e, h31, h32]; rfl
    exact ⟨e, hB, he, hstrict.1⟩
  · rintro ⟨e, hB, he, hrdo⟩
    subst hI3
    have he1 : e 1 = (equivOfSqNegId h1sq).trans eω := by
      ext x y
      change (e 1 x).toDual y = (eω (I₁ x)).toDual y
      rw [heω, he 1 x y, antiKahlerTriple_one, antiKahlerForm_apply]
    have he2 : e 2 = (equivOfSqNegId h2sq).trans eω := by
      ext x y
      change (e 2 x).toDual y = (eω (I₂ x)).toDual y
      rw [heω, he 2 x y, antiKahlerTriple_two, antiKahlerForm_apply]
    have hN3 : nijOp e 3 = ((-1 : R) • I₂) ∘ₗ I₁ := by
      rw [nijOp_def, show (3 : ZMod 3) - 1 = 2 by decide, show (3 : ZMod 3) + 1 = 1 by decide,
        he1, he2, neg_one_smul]
      ext x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
      rfl
    have hN3sq := hrdo.nijOp_comp_self 3
    rw [neg_one_smul, hN3] at hN3sq
    have hanti := anticomm_of_sq_nijOp_three (s := (-1 : R)) (by ring)
      (I₁ := I₁) (I₂ := I₂)
      (by rw [neg_one_smul]; exact h1sq) (by rw [neg_one_smul]; exact h2sq) hN3sq
    exact ⟨hI1, hI2, rfl, hanti,
      by simpa only [antiKahlerTriple_one] using hB 1,
      by simpa only [antiKahlerTriple_two] using hB 2,
      by simpa only [antiKahlerTriple_three] using hB 3⟩

/-- Under the standing setup where $(\omega, I_1)$ and $(\omega, I_2)$ are para-anti-Hermitian
structures on $A^c$, $I_3 = I_1 \circ I_2$, and $e_\omega : A \simeq_R A^*$ represents $\omega$,
$(\omega, I_1, I_2, I_3)$ is a para-hyper anti-Kähler structure if and only if
$(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ is a $(1, 1, -1)$-hyper Hessian structure. -/
theorem isParaHyperAntiKahlerStructure_iff_isHyperHessianWith
    {ω : LinearMap.BilinForm R A} (eω : A ≃ₗ[R] CoregularDual R A)
    (heω : ∀ x y : A, (eω x).toDual y = ω x y)
    {I₁ I₂ I₃ : Module.End R A}
    (hI1 : IsParaAntiHermitianLieStructure ω I₁) (hI2 : IsParaAntiHermitianLieStructure ω I₂)
    (hI3 : I₃ = I₁ ∘ₗ I₂) :
    IsParaHyperAntiKahlerStructure ω I₁ I₂ I₃ ↔
      ∃ e : ZMod 3 → A ≃ₗ[R] CoregularDual R A,
        IsHyperHessianWith (stdParaEps R) (antiKahlerTriple ω I₁ I₂ I₃) e := by
  have h1sq : I₁ ∘ₗ I₁ = LinearMap.id := (isParaComplexOp_iff.mp hI1.2.2.1).1
  have h2sq : I₂ ∘ₗ I₂ = LinearMap.id := (isParaComplexOp_iff.mp hI2.2.2.1).1
  constructor
  · intro ⟨_, _, _, hanti, hB1, hB2, hB3⟩
    subst hI3
    have h3sq := comp_sq_neg_id_of_sq (s := (1 : R)) (by ring)
      (I₁ := I₁) (I₂ := I₂)
      (by rw [one_smul]; exact h1sq) (by rw [one_smul]; exact h2sq) hanti
    let e : ZMod 3 → A ≃ₗ[R] CoregularDual R A := fun i ↦
      if i = 1 then (equivOfSqId h1sq).trans eω
      else if i = 2 then (equivOfSqId h2sq).trans eω
      else (equivOfSqNegId h3sq).trans eω
    have he : ∀ (i : ZMod 3) (x y : A),
        (e i x).toDual y = antiKahlerTriple ω I₁ I₂ (I₁ ∘ₗ I₂) i x y := by
      intro i x y
      rcases zmod3_cases_hh i with rfl | rfl | rfl
      · have h01 : (0 : ZMod 3) ≠ 1 := by decide
        have h02 : (0 : ZMod 3) ≠ 2 := by decide
        simp only [e, h01, h02, ↓reduceIte, antiKahlerTriple_zero, antiKahlerForm_apply]
        exact heω ((I₁ ∘ₗ I₂) x) y
      · simp only [e, ↓reduceIte, antiKahlerTriple_one, antiKahlerForm_apply]
        exact heω (I₁ x) y
      · have h21 : (2 : ZMod 3) ≠ 1 := by decide
        simp only [e, h21, ↓reduceIte, antiKahlerTriple_two, antiKahlerForm_apply]
        exact heω (I₂ x) y
    have hB : ∀ i : ZMod 3, IsHessianStructure (antiKahlerTriple ω I₁ I₂ (I₁ ∘ₗ I₂) i) := by
      intro i; rcases zmod3_cases_hh i with rfl | rfl | rfl
      · rwa [antiKahlerTriple_zero]
      · rwa [antiKahlerTriple_one]
      · rwa [antiKahlerTriple_two]
    have hdrdo : ∀ i : ZMod 3, IsRelativeDiffOp (e i).toLinearMap := fun i ↦ by
      have hflat : (e i).toLinearMap = hessFlat (antiKahlerTriple ω I₁ I₂ (I₁ ∘ₗ I₂) i) := by
        ext x y; exact he i x y
      rw [hflat]
      exact (isHessianStructure_iff_isRelativeDiffOp (hB i).1 (hB i).2.1).mp (hB i)
    have h31 : (3 : ZMod 3) ≠ 1 := by decide
    have h32 : (3 : ZMod 3) ≠ 2 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have hN1 : nijOp e 1 = -I₁ := by
      rw [nijOp_def, show (1 : ZMod 3) - 1 = 3 by decide, show (1 : ZMod 3) + 1 = 2 by decide]
      ext x
      simp only [e, h31, h32, h21, ↓reduceIte, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
      change -((I₁ ∘ₗ I₂) (I₂ x)) = -I₁ x
      simpa only [LinearMap.comp_apply, neg_inj, LinearMap.id_apply] using
        congrArg I₁ (LinearMap.congr_fun h2sq x)
    have hN2 : nijOp e 2 = I₂ := by
      rw [nijOp_def, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide]
      ext x
      simp only [e, h31, h32, ↓reduceIte, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
      change I₁ (I₁ (I₂ x)) = I₂ x
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun h1sq (I₂ x)
    have hN3 : nijOp e 3 = -(I₁ ∘ₗ I₂) := by
      rw [nijOp_def, show (3 : ZMod 3) - 1 = 2 by decide, show (3 : ZMod 3) + 1 = 1 by decide]
      ext x
      simp only [e, h21, ↓reduceIte, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
      change I₂ (I₁ x) = -((I₁ ∘ₗ I₂) x)
      have ha := LinearMap.congr_fun hanti x
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at ha
      exact neg_eq_iff_eq_neg.mp ha.symm
    refine ⟨e, hB, he, fun i ↦ ?_, hdrdo, fun i ↦ ?_⟩
    · rcases zmod3_cases_hh i with rfl | rfl | rfl
      · right; exact stdParaEps_three
      · left; exact stdParaEps_one
      · left; exact stdParaEps_two
    · rcases zmod3_cases_hh i with rfl | rfl | rfl
      · change nijOp e 3 ∘ₗ nijOp e 3 = stdParaEps R 3 • LinearMap.id
        rw [hN3, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, h3sq, stdParaEps_three,
          neg_one_smul]
      · rw [hN1, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, h1sq, stdParaEps_one, one_smul]
      · rw [hN2, h2sq, stdParaEps_two, one_smul]
  · rintro ⟨e, hB, he, hrdo⟩
    subst hI3
    have he1 : e 1 = (equivOfSqId h1sq).trans eω := by
      ext x y
      change (e 1 x).toDual y = (eω (I₁ x)).toDual y
      rw [heω, he 1 x y, antiKahlerTriple_one, antiKahlerForm_apply]
    have he2 : e 2 = (equivOfSqId h2sq).trans eω := by
      ext x y
      change (e 2 x).toDual y = (eω (I₂ x)).toDual y
      rw [heω, he 2 x y, antiKahlerTriple_two, antiKahlerForm_apply]
    have hN3 : nijOp e 3 = ((1 : R) • I₂) ∘ₗ I₁ := by
      rw [nijOp_def, show (3 : ZMod 3) - 1 = 2 by decide, show (3 : ZMod 3) + 1 = 1 by decide,
        he1, he2, one_smul]
      ext x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        LinearEquiv.symm_trans_apply, LinearEquiv.symm_apply_apply]
      rfl
    have hN3sq := hrdo.nijOp_comp_self 3
    rw [hN3, stdParaEps_three, neg_one_smul] at hN3sq
    have hanti := anticomm_of_sq_nijOp_three (s := (1 : R)) (by ring)
      (I₁ := I₁) (I₂ := I₂)
      (by rw [one_smul]; exact h1sq) (by rw [one_smul]; exact h2sq) hN3sq
    exact ⟨hI1, hI2, rfl, hanti,
      by simpa only [antiKahlerTriple_one] using hB 1,
      by simpa only [antiKahlerTriple_two] using hB 2,
      by simpa only [antiKahlerTriple_three] using hB 3⟩

/-- Constructive converse for $\varepsilon = (-1, -1, -1)$: any $(-1, -1, -1)$-hyper Hessian
structure over a $2$-torsion-free ring induces a canonical hyper anti-Kähler structure
`(hFlatBilinForm, N₁, N₂, N₃)` recovering $(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$. -/
theorem IsHyperHessianWith.isHyperAntiKahlerStructure
    {B : ZMod 3 → LinearMap.BilinForm R A} {e : ZMod 3 → A ≃ₗ[R] CoregularDual R A}
    (h : IsHyperHessianWith (fun _ : ZMod 3 ↦ (-1 : R)) B e)
    (h2 : IsSMulRegular R (2 : ℕ)) :
    IsHyperAntiKahlerStructure (hFlatBilinForm (fun _ : ZMod 3 ↦ (-1 : R)) e)
        (nijOp e 1) (nijOp e 2) (nijOp e 3) ∧
      B = antiKahlerTriple (hFlatBilinForm (fun _ : ZMod 3 ↦ (-1 : R)) e)
        (nijOp e 1) (nijOp e 2) (nijOp e 3) := by
  have hprod : (-1 : R) * -1 * -1 = -1 := by ring
  have halt := h.isAlt_hFlatBilinForm_of_prod_eq_neg_one hprod h2
  have hnd := h.nondegenerate_hFlatBilinForm
  have hBi : ∀ i : ZMod 3,
      antiKahlerForm (hFlatBilinForm (fun _ : ZMod 3 ↦ (-1 : R)) e) (nijOp e i) = B i := by
    intro i
    have hc := (h.isHyperRDO.hFlat_comp_nijOp_eq i).1.trans (h.isHyperRDO.hFlat_comp_nijOp_eq i).2
    simp only [neg_mul, one_mul, neg_neg, one_smul] at hc
    ext x y
    have hcx := congrArg (fun ξ : CoregularDual R A ↦ ξ.toDual y) (LinearMap.congr_fun hc x)
    simpa only [antiKahlerForm_apply, hFlatBilinForm_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, h.toDual_apply i x y] using hcx
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have h12 := (h.isHyperRDO.nijOp_comp_nijOp_of_ne h21.symm).1
  have h12' := (h.isHyperRDO.nijOp_comp_nijOp_of_ne h21.symm).2
  simp only [neg_mul, one_mul, neg_neg, neg_one_smul] at h12
  rw [show (1 : ZMod 3) + 1 = 2 by decide] at h12'
  simp only [↓reduceIte, neg_mul, one_mul, neg_neg, one_smul,
    show (1 : ZMod 3) - 1 = 3 by decide] at h12'
  refine ⟨isHyperAntiKahlerStructure_of_isHessianStructure halt hnd
    (h.isHyperRDO.isComplexOp_nijOp rfl) (h.isHyperRDO.isComplexOp_nijOp rfl) h12'.symm h12
    (by rw [hBi 1]; exact h.isHessianStructure 1)
    (by rw [hBi 2]; exact h.isHessianStructure 2)
    (by rw [hBi 3]; exact h.isHessianStructure 3), ?_⟩
  funext i; rcases zmod3_cases_hh i with rfl | rfl | rfl
  · rw [antiKahlerTriple_zero, hBi 3]; rfl
  · rw [antiKahlerTriple_one, hBi 1]
  · rw [antiKahlerTriple_two, hBi 2]

/-- Constructive converse for $\varepsilon = (1, 1, -1)$: any $(1, 1, -1)$-hyper Hessian
structure over a $2$-torsion-free ring induces a canonical para-hyper anti-Kähler structure
`(hFlatBilinForm, -N₁, N₂, -N₃)` recovering $(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$. -/
theorem IsHyperHessianWith.isParaHyperAntiKahlerStructure
    {B : ZMod 3 → LinearMap.BilinForm R A} {e : ZMod 3 → A ≃ₗ[R] CoregularDual R A}
    (h : IsHyperHessianWith (stdParaEps R) B e)
    (h2 : IsSMulRegular R (2 : ℕ)) :
    IsParaHyperAntiKahlerStructure (hFlatBilinForm (stdParaEps R) e)
        (-nijOp e 1) (nijOp e 2) (-nijOp e 3) ∧
      B = antiKahlerTriple (hFlatBilinForm (stdParaEps R) e)
        (-nijOp e 1) (nijOp e 2) (-nijOp e 3) := by
  have hprod : stdParaEps R 1 * stdParaEps R 2 * stdParaEps R 3 = -1 := by
    rw [stdParaEps_one, stdParaEps_two, stdParaEps_three]; ring
  have halt := h.isAlt_hFlatBilinForm_of_prod_eq_neg_one hprod h2
  have hnd := h.nondegenerate_hFlatBilinForm
  have hB1 : antiKahlerForm (hFlatBilinForm (stdParaEps R) e) (-nijOp e 1) = B 1 := by
    have hc := (h.isHyperRDO.hFlat_comp_nijOp_eq 1).1.trans (h.isHyperRDO.hFlat_comp_nijOp_eq 1).2
    rw [show (1 : ZMod 3) - 1 = 3 by decide, stdParaEps_one, stdParaEps_three,
      mul_neg_one, neg_one_smul] at hc
    ext x y
    have hcx := congrArg (fun ξ : CoregularDual R A ↦ -ξ.toDual y) (LinearMap.congr_fun hc x)
    simpa only [antiKahlerForm_apply, hFlatBilinForm_apply, LinearMap.neg_apply, map_neg,
      CoregularDual.toDual_neg, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, neg_neg,
      h.toDual_apply 1 x y] using hcx
  have hB2 : antiKahlerForm (hFlatBilinForm (stdParaEps R) e) (nijOp e 2) = B 2 := by
    have hc := (h.isHyperRDO.hFlat_comp_nijOp_eq 2).1.trans (h.isHyperRDO.hFlat_comp_nijOp_eq 2).2
    rw [show (2 : ZMod 3) - 1 = 1 by decide, stdParaEps_two, stdParaEps_one,
      mul_one, one_smul] at hc
    ext x y
    have hcx := congrArg (fun ξ : CoregularDual R A ↦ ξ.toDual y) (LinearMap.congr_fun hc x)
    simpa only [antiKahlerForm_apply, hFlatBilinForm_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, h.toDual_apply 2 x y] using hcx
  have hB3 : antiKahlerForm (hFlatBilinForm (stdParaEps R) e) (-nijOp e 3) = B 3 := by
    have hc := (h.isHyperRDO.hFlat_comp_nijOp_eq 3).1.trans (h.isHyperRDO.hFlat_comp_nijOp_eq 3).2
    rw [show (3 : ZMod 3) - 1 = 2 by decide, stdParaEps_three, stdParaEps_two,
      neg_one_mul, neg_one_smul] at hc
    ext x y
    have hcx := congrArg (fun ξ : CoregularDual R A ↦ -ξ.toDual y) (LinearMap.congr_fun hc x)
    simpa only [antiKahlerForm_apply, hFlatBilinForm_apply, LinearMap.neg_apply, map_neg,
      CoregularDual.toDual_neg, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, neg_neg,
      h.toDual_apply 3 x y] using hcx
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have h12 := (h.isHyperRDO.nijOp_comp_nijOp_of_ne h21.symm).1
  have h12' := (h.isHyperRDO.nijOp_comp_nijOp_of_ne h21.symm).2
  rw [hprod, neg_one_smul] at h12
  rw [show (1 : ZMod 3) + 1 = 2 by decide] at h12'
  simp only [↓reduceIte, stdParaEps_one, stdParaEps_two, mul_one, one_smul,
    show (1 : ZMod 3) - 1 = 3 by decide] at h12'
  refine ⟨isParaHyperAntiKahlerStructure_of_isHessianStructure halt hnd
    (h.isHyperRDO.isParaComplexOp_nijOp stdParaEps_one).neg
    (h.isHyperRDO.isParaComplexOp_nijOp stdParaEps_two)
    (by rw [LinearMap.neg_comp, h12'])
    (by rw [LinearMap.neg_comp, h12, LinearMap.comp_neg, neg_neg])
    (by rw [hB1]; exact h.isHessianStructure 1)
    (by rw [hB2]; exact h.isHessianStructure 2)
    (by rw [hB3]; exact h.isHessianStructure 3), ?_⟩
  funext i; rcases zmod3_cases_hh i with rfl | rfl | rfl
  · rw [antiKahlerTriple_zero, hB3]; rfl
  · rw [antiKahlerTriple_one, hB1]
  · rw [antiKahlerTriple_two, hB2]

/-- Existential equivalence over a $2$-torsion-free ring between $(-1, -1, -1)$-hyper Hessian
structures and hyper anti-Kähler structures. -/
theorem isHyperHessianWith_neg_one_iff_exists_isHyperAntiKahlerStructure
    (h2 : IsSMulRegular R (2 : ℕ)) (B : ZMod 3 → LinearMap.BilinForm R A) :
    (∃ e : ZMod 3 → A ≃ₗ[R] CoregularDual R A,
        IsHyperHessianWith (fun _ : ZMod 3 ↦ (-1 : R)) B e) ↔
      ∃ (ω : LinearMap.BilinForm R A) (eω : A ≃ₗ[R] CoregularDual R A)
        (I₁ I₂ I₃ : Module.End R A),
        (∀ x y : A, (eω x).toDual y = ω x y) ∧
          IsHyperAntiKahlerStructure ω I₁ I₂ I₃ ∧
          B = antiKahlerTriple ω I₁ I₂ I₃ := by
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨hhak, rfl⟩ := h.isHyperAntiKahlerStructure h2
    exact ⟨hFlatBilinForm (fun _ ↦ -1) e, h.isHyperRDO.hFlatEquiv,
      nijOp e 1, nijOp e 2, nijOp e 3, fun _ _ ↦ rfl, hhak, rfl⟩
  · rintro ⟨ω, eω, I₁, I₂, I₃, heω, hhak, rfl⟩
    exact (isHyperAntiKahlerStructure_iff_isHyperHessianWith eω heω
      hhak.1 hhak.2.1 hhak.2.2.1).mp hhak

/-- Existential equivalence over a $2$-torsion-free ring between $(1, 1, -1)$-hyper Hessian
structures and para-hyper anti-Kähler structures. -/
theorem isHyperHessianWith_stdParaEps_iff_exists_isParaHyperAntiKahlerStructure
    (h2 : IsSMulRegular R (2 : ℕ)) (B : ZMod 3 → LinearMap.BilinForm R A) :
    (∃ e : ZMod 3 → A ≃ₗ[R] CoregularDual R A,
        IsHyperHessianWith (stdParaEps R) B e) ↔
      ∃ (ω : LinearMap.BilinForm R A) (eω : A ≃ₗ[R] CoregularDual R A)
        (I₁ I₂ I₃ : Module.End R A),
        (∀ x y : A, (eω x).toDual y = ω x y) ∧
          IsParaHyperAntiKahlerStructure ω I₁ I₂ I₃ ∧
          B = antiKahlerTriple ω I₁ I₂ I₃ := by
  constructor
  · rintro ⟨e, h⟩
    obtain ⟨hphak, rfl⟩ := h.isParaHyperAntiKahlerStructure h2
    exact ⟨hFlatBilinForm (stdParaEps R) e, h.isHyperRDO.hFlatEquiv,
      -nijOp e 1, nijOp e 2, -nijOp e 3, fun _ _ ↦ rfl, hphak, rfl⟩
  · rintro ⟨ω, eω, I₁, I₂, I₃, heω, hphak, rfl⟩
    exact (isParaHyperAntiKahlerStructure_iff_isHyperHessianWith eω heω
      hphak.1 hphak.2.1 hphak.2.2.1).mp hphak

end AntiKahlerStructures

private lemma isSMulRegular_two_of_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsSMulRegular K (2 : ℕ) := by
  intro a b hab
  have hab' : (2 : K) * a = (2 : K) * b := by
    simpa only [← Nat.cast_smul_eq_nsmul K 2, smul_eq_mul, Nat.cast_ofNat] using hab
  exact mul_left_cancel₀ h2 hab'

section AntiKahlerField

variable {K A : Type*} [Field K] [LeftPreLieRing A] [LeftPreLieAlgebra K A]
  [FiniteDimensional K A]

/-- Finite-dimensional equivalence: under the standing setup where $(\omega, I_1)$ and
$(\omega, I_2)$ are anti-Hermitian structures on $A^c$ and $I_3 = I_1 \circ I_2$,
$(\omega, I_1, I_2, I_3)$ is a hyper anti-Kähler structure if and only if
$(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ is a $(-1, -1, -1)$-hyper Hessian structure. -/
theorem isHyperAntiKahlerStructure_iff_isHyperHessian
    {ω : LinearMap.BilinForm K A} {I₁ I₂ I₃ : Module.End K A}
    (hI1 : IsAntiHermitianLieStructure ω I₁) (hI2 : IsAntiHermitianLieStructure ω I₂)
    (hI3 : I₃ = I₁ ∘ₗ I₂) :
    IsHyperAntiKahlerStructure ω I₁ I₂ I₃ ↔
      IsHyperHessian (fun _ : ZMod 3 ↦ (-1 : K)) (antiKahlerTriple ω I₁ I₂ I₃) := by
  rw [isHyperHessian_iff_exists_isHyperHessianWith]
  exact isHyperAntiKahlerStructure_iff_isHyperHessianWith (hessToDual ω hI1.2.1)
    (fun _ _ ↦ rfl) hI1 hI2 hI3

/-- Finite-dimensional equivalence: under the standing setup where $(\omega, I_1)$ and
$(\omega, I_2)$ are para-anti-Hermitian structures on $A^c$ and $I_3 = I_1 \circ I_2$,
$(\omega, I_1, I_2, I_3)$ is a para-hyper anti-Kähler structure if and only if
$(\mathscr{B}_1, \mathscr{B}_2, \mathscr{B}_3)$ is a $(1, 1, -1)$-hyper Hessian structure. -/
theorem isParaHyperAntiKahlerStructure_iff_isHyperHessian
    {ω : LinearMap.BilinForm K A} {I₁ I₂ I₃ : Module.End K A}
    (hI1 : IsParaAntiHermitianLieStructure ω I₁) (hI2 : IsParaAntiHermitianLieStructure ω I₂)
    (hI3 : I₃ = I₁ ∘ₗ I₂) :
    IsParaHyperAntiKahlerStructure ω I₁ I₂ I₃ ↔
      IsHyperHessian (stdParaEps K) (antiKahlerTriple ω I₁ I₂ I₃) := by
  rw [isHyperHessian_iff_exists_isHyperHessianWith]
  exact isParaHyperAntiKahlerStructure_iff_isHyperHessianWith (hessToDual ω hI1.2.1)
    (fun _ _ ↦ rfl) hI1 hI2 hI3

/-- Over a field of characteristic not $2$, a triple $B$ on a finite-dimensional pre-Lie algebra
$A$ is a $(-1, -1, -1)$-hyper Hessian structure if and only if it arises from a hyper anti-Kähler
structure $(\omega, I_1, I_2, I_3)$. -/
theorem isHyperHessian_neg_one_iff_exists_isHyperAntiKahlerStructure
    (h2 : (2 : K) ≠ 0) (B : ZMod 3 → LinearMap.BilinForm K A) :
    IsHyperHessian (fun _ : ZMod 3 ↦ (-1 : K)) B ↔
      ∃ (ω : LinearMap.BilinForm K A) (I₁ I₂ I₃ : Module.End K A),
        IsHyperAntiKahlerStructure ω I₁ I₂ I₃ ∧ B = antiKahlerTriple ω I₁ I₂ I₃ := by
  rw [isHyperHessian_iff_exists_isHyperHessianWith,
    isHyperHessianWith_neg_one_iff_exists_isHyperAntiKahlerStructure
      (isSMulRegular_two_of_ne_zero h2)]
  exact ⟨fun ⟨ω, _, I₁, I₂, I₃, _, hhak, hB⟩ ↦ ⟨ω, I₁, I₂, I₃, hhak, hB⟩,
    fun ⟨ω, I₁, I₂, I₃, hhak, hB⟩ ↦
      ⟨ω, hessToDual ω hhak.1.2.1, I₁, I₂, I₃, fun _ _ ↦ rfl, hhak, hB⟩⟩

/-- Over a field of characteristic not $2$, a triple $B$ on a finite-dimensional pre-Lie algebra
$A$ is a $(1, 1, -1)$-hyper Hessian structure if and only if it arises from a para-hyper
anti-Kähler structure $(\omega, I_1, I_2, I_3)$. -/
theorem isHyperHessian_stdParaEps_iff_exists_isParaHyperAntiKahlerStructure
    (h2 : (2 : K) ≠ 0) (B : ZMod 3 → LinearMap.BilinForm K A) :
    IsHyperHessian (stdParaEps K) B ↔
      ∃ (ω : LinearMap.BilinForm K A) (I₁ I₂ I₃ : Module.End K A),
        IsParaHyperAntiKahlerStructure ω I₁ I₂ I₃ ∧ B = antiKahlerTriple ω I₁ I₂ I₃ := by
  rw [isHyperHessian_iff_exists_isHyperHessianWith,
    isHyperHessianWith_stdParaEps_iff_exists_isParaHyperAntiKahlerStructure
      (isSMulRegular_two_of_ne_zero h2)]
  exact ⟨fun ⟨ω, _, I₁, I₂, I₃, _, hphak, hB⟩ ↦ ⟨ω, I₁, I₂, I₃, hphak, hB⟩,
    fun ⟨ω, I₁, I₂, I₃, hphak, hB⟩ ↦
      ⟨ω, hessToDual ω hphak.1.2.1, I₁, I₂, I₃, fun _ _ ↦ rfl, hphak, hB⟩⟩

end AntiKahlerField

end Papers.arxiv_2604_18927
