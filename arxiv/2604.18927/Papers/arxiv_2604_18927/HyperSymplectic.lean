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

public import Mathlib.Algebra.Lie.InvariantForm
public import Papers.arxiv_2604_18927.Cases

/-!
# $\varepsilon$-Hyper Symplectic Structures on Lie Algebras

Formalization of Section 5.1 of Sofiane Bouarroudj, Jiefeng Liu, and Liwen Zhang,
*Hyper relative differential operators on Lie algebras*, `arXiv:2604.18927v1`, using standard
Lean axioms:

1. **$\varepsilon$-hyper symplectic structures**: `IsHyperSymplecticWith` (over arbitrary
   commutative rings with explicit musical flat equivalences) and `IsHyperSymplectic` (canonical
   form-only predicate on finite-dimensional Lie algebras over fields via `toDual`).
2. **Hermitian, para-Hermitian, hyper-Kähler, and para-hyper-Kähler structures**:
   `IsHermitianLieStructure`, `IsParaHermitianLieStructure`, `kahlerOmega`, `kahlerOmegaTriple`,
   `IsHyperKahlerLieStructure`, and `IsParaHyperKahlerLieStructure` (noting that the literature
   notion of hyper-symplectic structure on a Lie algebra in Andrada–Dotti corresponds to
   `IsParaHyperKahlerLieStructure` here).
3. **Equivalence between (para-)hyper-Kähler and $\varepsilon$-hyper symplectic structures**:
   both fixed-quadruple characterizations and explicit metric/operator reconstructions via
   `sympMetric` for $\varepsilon = (-1, -1, -1)$ and $\varepsilon = (1, 1, -1)$
   (see `HyperDiffOp.lean` for $\varepsilon$-hyper differential operators on quadratic Lie
   algebras).

## Main declarations

- `Papers.arxiv_2604_18927.IsHyperSymplecticWith`, `IsHyperSymplectic`
- `Papers.arxiv_2604_18927.IsHermitianLieStructure`, `IsParaHermitianLieStructure`,
  `kahlerOmega`, `kahlerOmegaTriple`, `IsHyperKahlerLieStructure`, `IsParaHyperKahlerLieStructure`
- `Papers.arxiv_2604_18927.sympMetric`,
  `IsHyperSymplecticWith.isHyperKahlerLieStructure`,
  `IsHyperSymplecticWith.isParaHyperKahlerLieStructure`,
  `isHyperKahlerLieStructure_iff_isHyperSymplectic`,
  `isParaHyperKahlerLieStructure_iff_isHyperSymplectic`,
  `isHyperSymplectic_strict_iff_exists_hyperKahler`,
  `isHyperSymplectic_stdPara_iff_exists_paraHyperKahler`

## Source correspondence

Formalizes the first half of Section 5.1 (`sec:hyper2`, lines 942–997) of
`Hyper-differential-operators0120-2.tex` (`arXiv:2604.18927v1`):
- Definition 5.1 (`IsHyperSymplecticWith`, `IsHyperSymplectic`)
- Equations (16)–(18), Definition 5.2, and Remark 5.3 (`IsHermitianLieStructure`,
  `IsParaHermitianLieStructure`, `kahlerOmega`, `IsHyperKahlerLieStructure`,
  `IsParaHyperKahlerLieStructure`)
- Proposition 5.4 (`pro:hyper-kahler`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_18927

/-! ### Private Helpers -/

section PrivateHelpers

private lemma zmod3_cases_all (i : ZMod 3) : i = 1 ∨ i = 2 ∨ i = 3 := by
  have h : ∀ a : ZMod 3, a = 1 ∨ a = 2 ∨ a = 3 := by decide
  exact h i

private lemma nondegenerate_of_equiv_symm {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {B : LinearMap.BilinForm R L} (e : L ≃ₗ[R] Module.Dual R L)
    (he : ∀ x y : L, e x y = B x y) (hs : B.IsSymm) : B.Nondegenerate := by
  refine ⟨fun x hx ↦ e.injective ?_, fun y hy ↦ e.injective ?_⟩
  · ext y
    simp only [he, hx, LinearMap.zero_apply, map_zero]
  · ext x
    rw [he, hs.eq y x, hy x, map_zero, LinearMap.zero_apply]

private lemma nondegenerate_of_equiv_skew {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {B : LinearMap.BilinForm R L} (e : L ≃ₗ[R] Module.Dual R L)
    (he : ∀ x y : L, e x y = B x y) (hskew : ∀ x y : L, B x y = -B y x) :
    B.Nondegenerate := by
  refine ⟨fun x hx ↦ e.injective ?_, fun y hy ↦ e.injective ?_⟩
  · ext y
    simp only [he, hx, LinearMap.zero_apply, map_zero]
  · ext x
    rw [he, hskew y x, hy x, neg_zero, map_zero, LinearMap.zero_apply]

private lemma nondegenerate_compl_left_equiv {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {B : LinearMap.BilinForm R L} (hB : B.Nondegenerate) (I : L ≃ₗ[R] L) :
    (B.compl₁₂ I.toLinearMap LinearMap.id).Nondegenerate := by
  refine ⟨fun x hx ↦ I.injective (by rw [map_zero]; exact hB.1 (I x) fun y ↦ hx y),
    fun y hy ↦ hB.2 y fun z ↦ ?_⟩
  simpa only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
    LinearEquiv.apply_symm_apply] using hy (I.symm z)

private lemma isAlt_of_skew_two_regular {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {ω : LinearMap.BilinForm R L} (h2 : IsSMulRegular R (2 : ℕ))
    (hskew : ∀ x y : L, ω x y = -ω y x) : ω.IsAlt := by
  intro x
  have hxx : (2 : ℕ) • ω x x = (2 : ℕ) • (0 : R) := by
    rw [two_nsmul, two_nsmul, add_zero]
    conv_lhs => rhs; rw [hskew x x]
    exact add_neg_cancel (ω x x)
  exact h2 hxx

private lemma two_regular_of_two_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsSMulRegular K (2 : ℕ) := by
  intro a b hab
  have hab' : (2 : K) * a = (2 : K) * b := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hab
  exact mul_left_cancel₀ h2 hab'

private def equivOfSqEqId {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (I : Module.End R L) (hI : I ∘ₗ I = LinearMap.id) : L ≃ₗ[R] L :=
  LinearEquiv.ofLinearMap I I hI hI

private lemma equivOfSqEqId_apply {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (I : Module.End R L) (hI : I ∘ₗ I = LinearMap.id) (x : L) :
    equivOfSqEqId I hI x = I x := rfl

private lemma equivOfSqEqId_toLinearMap {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (I : Module.End R L) (hI : I ∘ₗ I = LinearMap.id) :
    (equivOfSqEqId I hI).toLinearMap = I := rfl

private def equivOfSqEqNegId {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (I : Module.End R L) (hI : I ∘ₗ I = -LinearMap.id) : L ≃ₗ[R] L :=
  LinearEquiv.ofLinearMap I (-I)
    (by rw [LinearMap.comp_neg, hI, neg_neg])
    (by rw [LinearMap.neg_comp, hI, neg_neg])

private lemma equivOfSqEqNegId_apply {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (I : Module.End R L) (hI : I ∘ₗ I = -LinearMap.id) (x : L) :
    equivOfSqEqNegId I hI x = I x := rfl

private lemma equivOfSqEqNegId_toLinearMap {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] (I : Module.End R L) (hI : I ∘ₗ I = -LinearMap.id) :
    (equivOfSqEqNegId I hI).toLinearMap = I := rfl

private lemma linearEquiv_symm_comp_of_comp {R L V : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]
    {hEquiv : L ≃ₗ[R] V} {A B : Module.End R L} (d₀ : L ≃ₗ[R] V)
    (hd : d₀.toLinearMap = hEquiv.toLinearMap ∘ₗ A) (hAB : A ∘ₗ B = LinearMap.id) :
    d₀.symm.toLinearMap ∘ₗ hEquiv.toLinearMap = B := by
  ext x
  have hABx : A (B x) = x := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hAB x
  have hx := congrArg d₀.symm (LinearMap.congr_fun hd (B x))
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    hABx] using hx.symm

private lemma anticomm_of_complex_comp_sq {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {I₁ I₂ : Module.End R L} (hI1 : I₁ ∘ₗ I₁ = -LinearMap.id)
    (hI2 : I₂ ∘ₗ I₂ = -LinearMap.id) (h21 : (I₂ ∘ₗ I₁) ∘ₗ (I₂ ∘ₗ I₁) = -LinearMap.id) :
    I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) := by
  ext x
  have h1 : ∀ y, I₁ (I₁ y) = -y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hI1 y
  have h2 : ∀ y, I₂ (I₂ y) = -y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
      LinearMap.congr_fun hI2 y
  have step4 := LinearMap.congr_fun h21 (I₁ x)
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, h1 x, map_neg]
    at step4
  have step5 := congrArg I₂ step4
  simp only [map_neg, h2, neg_neg] at step5
  simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using step5

private lemma anticomm_of_paraComplex_comp_sq {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {I₁ I₂ : Module.End R L} (hI1 : I₁ ∘ₗ I₁ = LinearMap.id)
    (hI2 : I₂ ∘ₗ I₂ = LinearMap.id) (h21 : (I₂ ∘ₗ I₁) ∘ₗ (I₂ ∘ₗ I₁) = -LinearMap.id) :
    I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) := by
  ext x
  have h1 : ∀ y, I₁ (I₁ y) = y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hI1 y
  have h2 : ∀ y, I₂ (I₂ y) = y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hI2 y
  have step4 := LinearMap.congr_fun h21 (I₁ x)
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, h1 x] at step4
  have step5 := congrArg I₂ step4
  simp only [map_neg, h2] at step5
  simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using step5

end PrivateHelpers

/-! ### 1. $\varepsilon$-Hyper Symplectic Structures -/

section HyperSymplecticRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- For any symplectic structure $\omega$ on $L$, its musical flat map $\omega^\natural$ is a
relative differential operator with respect to the coadjoint representation. -/
theorem IsSymplecticStructure.isRelativeDiffOp_sympFlat {ω : LinearMap.BilinForm R L}
    (hω : IsSymplecticStructure ω) : IsRelativeDiffOp (sympFlat ω) := by
  have h := isSymplecticStructure_iff.mp hω
  exact (isSymplecticStructure_iff_isRelativeDiffOp h.1 h.2.1).mp hω

/-- Negating a symplectic structure yields a symplectic structure. -/
theorem IsSymplecticStructure.neg {ω : LinearMap.BilinForm R L}
    (hω : IsSymplecticStructure ω) : IsSymplecticStructure (-ω) := by
  rw [isSymplecticStructure_iff] at hω ⊢
  refine ⟨fun x ↦ by simp [hω.1 x], ⟨fun x hx ↦ hω.2.1.1 x fun y ↦ ?_,
    fun y hy ↦ hω.2.1.2 y fun x ↦ ?_⟩, ?_⟩
  · exact neg_eq_zero.mp (hx y)
  · exact neg_eq_zero.mp (hy x)
  · rw [LinearMap.BilinForm.isLieTwoCocycle_iff] at hω ⊢
    intro x y z
    simp only [LinearMap.neg_apply]
    have hxyz := hω.2.2 x y z
    calc -ω ⁅x, y⁆ z + -ω ⁅y, z⁆ x + -ω ⁅z, x⁆ y
        = -(ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y) := by abel
      _ = 0 := by rw [hxyz, neg_zero]

/-- A bilinear form $-\omega$ is a symplectic structure if and only if $\omega$ is. -/
@[grind =]
theorem isSymplecticStructure_neg_iff {ω : LinearMap.BilinForm R L} :
    IsSymplecticStructure (-ω) ↔ IsSymplecticStructure ω :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- A triple $(\omega_1, \omega_2, \omega_3)$ of symplectic structures on $L$, with musical flat
maps represented by linear equivalences $e_i : L \simeq_R L^*$, is an *$\varepsilon$-hyper
symplectic structure* if $(e_1, e_2, e_3)$ is an $\varepsilon$-hyper relative differential
operator with respect to the coadjoint representation. -/
def IsHyperSymplecticWith (ε : ZMod 3 → R) (ω : ZMod 3 → LinearMap.BilinForm R L)
    (e : ZMod 3 → L ≃ₗ[R] Module.Dual R L) : Prop :=
  (∀ i : ZMod 3, IsSymplecticStructure (ω i)) ∧
    (∀ (i : ZMod 3) (x y : L), e i x y = ω i x y) ∧
    IsHyperRDO ε e

/-- Definitional unfolding of `IsHyperSymplecticWith`. -/
theorem isHyperSymplecticWith_def (ε : ZMod 3 → R) (ω : ZMod 3 → LinearMap.BilinForm R L)
    (e : ZMod 3 → L ≃ₗ[R] Module.Dual R L) :
    IsHyperSymplecticWith ε ω e =
      ((∀ i : ZMod 3, IsSymplecticStructure (ω i)) ∧
        (∀ (i : ZMod 3) (x y : L), e i x y = ω i x y) ∧
        IsHyperRDO ε e) := by rfl

/-- Pointwise characterization of `IsHyperSymplecticWith`. -/
@[simp, grind =]
theorem isHyperSymplecticWith_iff {ε : ZMod 3 → R} {ω : ZMod 3 → LinearMap.BilinForm R L}
    {e : ZMod 3 → L ≃ₗ[R] Module.Dual R L} :
    IsHyperSymplecticWith ε ω e ↔
      (∀ i : ZMod 3, IsSymplecticStructure (ω i)) ∧
        (∀ (i : ZMod 3) (x y : L), e i x y = ω i x y) ∧
        IsHyperRDO ε e := by rfl

/-- Component symplectic structure of an $\varepsilon$-hyper symplectic structure. -/
theorem IsHyperSymplecticWith.isSymplecticStructure {ε : ZMod 3 → R}
    {ω : ZMod 3 → LinearMap.BilinForm R L} {e : ZMod 3 → L ≃ₗ[R] Module.Dual R L}
    (h : IsHyperSymplecticWith ε ω e) (i : ZMod 3) : IsSymplecticStructure (ω i) :=
  (isHyperSymplecticWith_iff.mp h).1 i

/-- Evaluation of the musical equivalence witness of `IsHyperSymplecticWith`. -/
theorem IsHyperSymplecticWith.equiv_apply {ε : ZMod 3 → R}
    {ω : ZMod 3 → LinearMap.BilinForm R L} {e : ZMod 3 → L ≃ₗ[R] Module.Dual R L}
    (h : IsHyperSymplecticWith ε ω e) (i : ZMod 3) (x y : L) : e i x y = ω i x y :=
  (isHyperSymplecticWith_iff.mp h).2.1 i x y

/-- Underlying coadjoint $\varepsilon$-hyper relative differential operator of an
$\varepsilon$-hyper symplectic structure. -/
theorem IsHyperSymplecticWith.isHyperRDO {ε : ZMod 3 → R}
    {ω : ZMod 3 → LinearMap.BilinForm R L} {e : ZMod 3 → L ≃ₗ[R] Module.Dual R L}
    (h : IsHyperSymplecticWith ε ω e) : IsHyperRDO ε e :=
  (isHyperSymplecticWith_iff.mp h).2.2

/-- Underlying linear map of `e i` equals `sympFlat (ω i)`. -/
theorem IsHyperSymplecticWith.toLinearMap_equiv_eq_sympFlat {ε : ZMod 3 → R}
    {ω : ZMod 3 → LinearMap.BilinForm R L} {e : ZMod 3 → L ≃ₗ[R] Module.Dual R L}
    (h : IsHyperSymplecticWith ε ω e) (i : ZMod 3) :
    (e i).toLinearMap = sympFlat (ω i) :=
  LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ h.equiv_apply i x y

/-- Given musical equivalences $e_i$ representing $\omega_i$, `IsHyperSymplecticWith ε ω e` holds
if and only if every $\omega_i$ is alternating and $e$ is an $\varepsilon$-hyper RDO. -/
theorem isHyperSymplecticWith_iff_isAlt_and_isHyperRDO {ε : ZMod 3 → R}
    {ω : ZMod 3 → LinearMap.BilinForm R L} {e : ZMod 3 → L ≃ₗ[R] Module.Dual R L}
    (he : ∀ (i : ZMod 3) (x y : L), e i x y = ω i x y) :
    IsHyperSymplecticWith ε ω e ↔
      (∀ i : ZMod 3, (ω i).IsAlt) ∧ IsHyperRDO ε e := by
  rw [isHyperSymplecticWith_iff]
  refine ⟨fun ⟨hω, _, hrdo⟩ ↦ ⟨fun i ↦ (isSymplecticStructure_iff.mp (hω i)).1, hrdo⟩,
    fun ⟨halt, hrdo⟩ ↦ ⟨fun i ↦ ?_, he, hrdo⟩⟩
  have hnd : (ω i).Nondegenerate :=
    nondegenerate_of_equiv_skew (e i) (he i) fun x y ↦ ((halt i).neg_eq y x).symm
  have hflat : (e i).toLinearMap = sympFlat (ω i) :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ he i x y
  rw [isSymplecticStructure_iff_isRelativeDiffOp (halt i) hnd, ← hflat]
  exact hrdo.isRelativeDiffOp i

end HyperSymplecticRing

section HyperSymplecticFiniteDim

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- On a finite-dimensional Lie algebra $L$ over a field $K$, a triple $(\omega_1, \omega_2,
\omega_3)$ of bilinear forms is an *$\varepsilon$-hyper symplectic structure* if each $\omega_i$ is
a symplectic structure on $L$ and the canonical musical equivalences
$(\omega_1^\natural, \omega_2^\natural, \omega_3^\natural)$ form an $\varepsilon$-hyper relative
differential operator with respect to the coadjoint representation. -/
def IsHyperSymplectic (ε : ZMod 3 → K) (ω : ZMod 3 → LinearMap.BilinForm K L) : Prop :=
  ∃ hω : ∀ i : ZMod 3, IsSymplecticStructure (ω i),
    IsHyperRDO ε (fun i ↦ (ω i).toDual (isSymplecticStructure_iff.mp (hω i)).2.1)

/-- Definitional unfolding of `IsHyperSymplectic`. -/
theorem isHyperSymplectic_def (ε : ZMod 3 → K) (ω : ZMod 3 → LinearMap.BilinForm K L) :
    IsHyperSymplectic ε ω =
      (∃ hω : ∀ i : ZMod 3, IsSymplecticStructure (ω i),
        IsHyperRDO ε (fun i ↦ (ω i).toDual (isSymplecticStructure_iff.mp (hω i)).2.1)) := by rfl

/-- Pointwise characterization of `IsHyperSymplectic`. -/
@[simp, grind =]
theorem isHyperSymplectic_iff {ε : ZMod 3 → K} {ω : ZMod 3 → LinearMap.BilinForm K L} :
    IsHyperSymplectic ε ω ↔
      ∃ hω : ∀ i : ZMod 3, IsSymplecticStructure (ω i),
        IsHyperRDO ε (fun i ↦ (ω i).toDual (isSymplecticStructure_iff.mp (hω i)).2.1) := by rfl

/-- Component symplectic structure of `IsHyperSymplectic`. -/
theorem IsHyperSymplectic.isSymplecticStructure {ε : ZMod 3 → K}
    {ω : ZMod 3 → LinearMap.BilinForm K L} (h : IsHyperSymplectic ε ω) (i : ZMod 3) :
    IsSymplecticStructure (ω i) := by
  obtain ⟨hω, _⟩ := isHyperSymplectic_iff.mp h
  exact hω i

/-- Equivalence between `IsHyperSymplectic` and existence of a musical-equivalence witness for
`IsHyperSymplecticWith`. -/
theorem isHyperSymplectic_iff_exists_with {ε : ZMod 3 → K}
    {ω : ZMod 3 → LinearMap.BilinForm K L} :
    IsHyperSymplectic ε ω ↔
      ∃ e : ZMod 3 → L ≃ₗ[K] Module.Dual K L, IsHyperSymplecticWith ε ω e := by
  rw [isHyperSymplectic_iff]
  constructor
  · rintro ⟨hω, hrdo⟩
    exact ⟨fun i ↦ (ω i).toDual (isSymplecticStructure_iff.mp (hω i)).2.1,
      isHyperSymplecticWith_iff.mpr ⟨hω, fun _ _ _ ↦ rfl, hrdo⟩⟩
  · rintro ⟨e, h⟩
    rw [isHyperSymplecticWith_iff] at h
    rcases h with ⟨hω, he, hrdo⟩
    refine ⟨hω, ?_⟩
    have heq : (fun i ↦ (ω i).toDual (isSymplecticStructure_iff.mp (hω i)).2.1) = e := by
      funext i
      ext x y
      exact (he i x y).symm
    rwa [heq]

/-- Equivalence between `IsHyperSymplectic` and `IsHyperSymplecticWith` for any given musical
equivalence triple representing $\omega$. -/
theorem isHyperSymplectic_iff_with {ε : ZMod 3 → K} {ω : ZMod 3 → LinearMap.BilinForm K L}
    (e : ZMod 3 → L ≃ₗ[K] Module.Dual K L)
    (he : ∀ (i : ZMod 3) (x y : L), e i x y = ω i x y) :
    IsHyperSymplectic ε ω ↔ IsHyperSymplecticWith ε ω e := by
  rw [isHyperSymplectic_iff_exists_with]
  refine ⟨?_, fun h ↦ ⟨e, h⟩⟩
  rintro ⟨e', h'⟩
  rw [isHyperSymplecticWith_iff] at h' ⊢
  rcases h' with ⟨hω, he', hrdo⟩
  have heq : e = e' := by
    funext i
    ext x y
    exact (he i x y).trans (he' i x y).symm
  exact ⟨hω, he, heq ▸ hrdo⟩

end HyperSymplecticFiniteDim

/-! ### 2. Hermitian, Para-Hermitian, and (Para-)Hyper Kähler Structures -/

section HermitianAndHyperKahler

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- A *Hermitian structure* on a Lie algebra $L$ is a pair $(h, I)$ consisting of a symmetric
nondegenerate bilinear form $h$ and an integrable complex structure $I$ satisfying
$h(I(x), I(y)) = h(x, y)$ for all $x, y \in L$. -/
def IsHermitianLieStructure (h : LinearMap.BilinForm R L) (I : Module.End R L) : Prop :=
  h.IsSymm ∧ h.Nondegenerate ∧ IsComplexOp I ∧ ∀ x y : L, h (I x) (I y) = h x y

/-- Definitional unfolding of `IsHermitianLieStructure`. -/
theorem isHermitianLieStructure_def (h : LinearMap.BilinForm R L) (I : Module.End R L) :
    IsHermitianLieStructure h I =
      (h.IsSymm ∧ h.Nondegenerate ∧ IsComplexOp I ∧ ∀ x y : L, h (I x) (I y) = h x y) := by rfl

/-- Pointwise characterization of `IsHermitianLieStructure`. -/
@[simp, grind =]
theorem isHermitianLieStructure_iff {h : LinearMap.BilinForm R L} {I : Module.End R L} :
    IsHermitianLieStructure h I ↔
      h.IsSymm ∧ h.Nondegenerate ∧ IsComplexOp I ∧ ∀ x y : L, h (I x) (I y) = h x y := by rfl

/-- Bridge from `IsHermitianLieStructure` to `LinearMap.IsPseudoRiemannianLieAlgebra`. -/
theorem IsHermitianLieStructure.isPseudoRiemannianLieAlgebra {h : LinearMap.BilinForm R L}
    {I : Module.End R L} (hh : IsHermitianLieStructure h I) :
    LinearMap.IsPseudoRiemannianLieAlgebra (LieAlgebra.lieBracket R L) h :=
  have hh' := isHermitianLieStructure_iff.mp hh
  (LinearMap.isPseudoRiemannianLieAlgebra_lieBracket_iff h).mpr ⟨hh'.1, hh'.2.1⟩

/-- Bridge from `IsHermitianLieStructure` to `LinearMap.IsComplexLieStructure`. -/
theorem IsHermitianLieStructure.isComplexLieStructure {h : LinearMap.BilinForm R L}
    {I : Module.End R L} (hh : IsHermitianLieStructure h I) :
    LinearMap.IsComplexLieStructure (LieAlgebra.lieBracket R L) I :=
  (isComplexOp_iff_isComplexLieStructure I).mp (isHermitianLieStructure_iff.mp hh).2.2.1

/-- Negating the complex operator preserves `IsHermitianLieStructure`. -/
theorem IsHermitianLieStructure.neg_right {h : LinearMap.BilinForm R L} {I : Module.End R L}
    (hh : IsHermitianLieStructure h I) : IsHermitianLieStructure h (-I) := by
  have hh' := isHermitianLieStructure_iff.mp hh
  exact isHermitianLieStructure_iff.mpr
    ⟨hh'.1, hh'.2.1, hh'.2.2.1.neg, fun x y ↦ by simp [hh'.2.2.2 x y]⟩

/-- Skew-adjointness $h(I(x), y) = -h(x, I(y))$ for a Hermitian structure $(h, I)$. -/
theorem IsHermitianLieStructure.apply_map_left {h : LinearMap.BilinForm R L}
    {I : Module.End R L} (hh : IsHermitianLieStructure h I) (x y : L) :
    h (I x) y = -h x (I y) := by
  have hh' := isHermitianLieStructure_iff.mp hh
  have hI2 : I (I x) = -x := by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (isComplexOp_iff.mp hh'.2.2.1).1 x
  have hinv := hh'.2.2.2 (I x) y
  rw [hI2, map_neg, LinearMap.neg_apply] at hinv
  exact hinv.symm

/-- A *para-Hermitian structure* on a Lie algebra $L$ is a pair $(h, I)$ consisting of a symmetric
nondegenerate bilinear form $h$ and an integrable para-complex structure $I$ satisfying
$h(I(x), I(y)) = -h(x, y)$ for all $x, y \in L$. -/
def IsParaHermitianLieStructure (h : LinearMap.BilinForm R L) (I : Module.End R L) : Prop :=
  h.IsSymm ∧ h.Nondegenerate ∧ IsParaComplexOp I ∧ ∀ x y : L, h (I x) (I y) = -h x y

/-- Definitional unfolding of `IsParaHermitianLieStructure`. -/
theorem isParaHermitianLieStructure_def (h : LinearMap.BilinForm R L) (I : Module.End R L) :
    IsParaHermitianLieStructure h I =
      (h.IsSymm ∧ h.Nondegenerate ∧ IsParaComplexOp I ∧
        ∀ x y : L, h (I x) (I y) = -h x y) := by rfl

/-- Pointwise characterization of `IsParaHermitianLieStructure`. -/
@[simp, grind =]
theorem isParaHermitianLieStructure_iff {h : LinearMap.BilinForm R L} {I : Module.End R L} :
    IsParaHermitianLieStructure h I ↔
      h.IsSymm ∧ h.Nondegenerate ∧ IsParaComplexOp I ∧
        ∀ x y : L, h (I x) (I y) = -h x y := by rfl

/-- Bridge from `IsParaHermitianLieStructure` to `LinearMap.IsPseudoRiemannianLieAlgebra`. -/
theorem IsParaHermitianLieStructure.isPseudoRiemannianLieAlgebra {h : LinearMap.BilinForm R L}
    {I : Module.End R L} (hh : IsParaHermitianLieStructure h I) :
    LinearMap.IsPseudoRiemannianLieAlgebra (LieAlgebra.lieBracket R L) h :=
  have hh' := isParaHermitianLieStructure_iff.mp hh
  (LinearMap.isPseudoRiemannianLieAlgebra_lieBracket_iff h).mpr ⟨hh'.1, hh'.2.1⟩

/-- Negating the para-complex operator preserves `IsParaHermitianLieStructure`. -/
theorem IsParaHermitianLieStructure.neg_right {h : LinearMap.BilinForm R L}
    {I : Module.End R L} (hh : IsParaHermitianLieStructure h I) :
    IsParaHermitianLieStructure h (-I) := by
  have hh' := isParaHermitianLieStructure_iff.mp hh
  exact isParaHermitianLieStructure_iff.mpr
    ⟨hh'.1, hh'.2.1, hh'.2.2.1.neg, fun x y ↦ by simp [hh'.2.2.2 x y]⟩

/-- Skew-adjointness $h(I(x), y) = -h(x, I(y))$ for a para-Hermitian structure $(h, I)$. -/
theorem IsParaHermitianLieStructure.apply_map_left {h : LinearMap.BilinForm R L}
    {I : Module.End R L} (hh : IsParaHermitianLieStructure h I) (x y : L) :
    h (I x) y = -h x (I y) := by
  have hh' := isParaHermitianLieStructure_iff.mp hh
  have hI2 : I (I x) = x := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
      LinearMap.congr_fun (isParaComplexOp_iff.mp hh'.2.2.1).1 x
  have hinv := hh'.2.2.2 (I x) y
  rw [hI2] at hinv
  exact neg_eq_iff_eq_neg.mp hinv.symm

/-- The fundamental bilinear form $\omega(x, y) = h(I(x), y)$ associated to a bilinear form $h$
and endomorphism $I : L \to L$. -/
def kahlerOmega (h : LinearMap.BilinForm R L) (I : Module.End R L) : LinearMap.BilinForm R L :=
  h.compl₁₂ I LinearMap.id

/-- Definitional unfolding of `kahlerOmega`. -/
theorem kahlerOmega_def (h : LinearMap.BilinForm R L) (I : Module.End R L) :
    kahlerOmega h I = h.compl₁₂ I LinearMap.id := by rfl

/-- Pointwise evaluation of `kahlerOmega`. -/
@[simp, grind =]
theorem kahlerOmega_apply (h : LinearMap.BilinForm R L) (I : Module.End R L) (x y : L) :
    kahlerOmega h I x y = h (I x) y := by rfl

/-- Negating the endomorphism negates `kahlerOmega`. -/
@[simp, grind =]
theorem kahlerOmega_neg (h : LinearMap.BilinForm R L) (I : Module.End R L) :
    kahlerOmega h (-I) = -kahlerOmega h I := by
  ext x y
  simp [kahlerOmega_apply]

/-- Musical flat map factorization $\omega^\natural = h^\natural \circ I$ for `kahlerOmega`. -/
theorem sympFlat_kahlerOmega (h : LinearMap.BilinForm R L) (I : Module.End R L) :
    sympFlat (kahlerOmega h I) = sympFlat h ∘ₗ I := by
  ext x y
  simp [kahlerOmega_apply]

/-- Skew-symmetry $\omega(x, y) = -\omega(y, x)$ of `kahlerOmega h I` for a Hermitian structure. -/
theorem IsHermitianLieStructure.kahlerOmega_skew {h : LinearMap.BilinForm R L}
    {I : Module.End R L} (hh : IsHermitianLieStructure h I) (x y : L) :
    kahlerOmega h I x y = -kahlerOmega h I y x := by
  have hsym := (isHermitianLieStructure_iff.mp hh).1
  rw [kahlerOmega_apply, hh.apply_map_left, hsym.eq x (I y), ← kahlerOmega_apply]

/-- Nondegeneracy of `kahlerOmega h I` for a Hermitian structure. -/
theorem IsHermitianLieStructure.nondegenerate_kahlerOmega {h : LinearMap.BilinForm R L}
    {I : Module.End R L} (hh : IsHermitianLieStructure h I) :
    (kahlerOmega h I).Nondegenerate := by
  have hh' := isHermitianLieStructure_iff.mp hh
  rw [kahlerOmega_def]
  exact nondegenerate_compl_left_equiv hh'.2.1 (equivOfSqEqNegId I (isComplexOp_iff.mp hh'.2.2.1).1)

/-- Skew-symmetry $\omega(x, y) = -\omega(y, x)$ of `kahlerOmega h I` for a para-Hermitian
structure. -/
theorem IsParaHermitianLieStructure.kahlerOmega_skew {h : LinearMap.BilinForm R L}
    {I : Module.End R L} (hh : IsParaHermitianLieStructure h I) (x y : L) :
    kahlerOmega h I x y = -kahlerOmega h I y x := by
  have hsym := (isParaHermitianLieStructure_iff.mp hh).1
  rw [kahlerOmega_apply, hh.apply_map_left, hsym.eq x (I y), ← kahlerOmega_apply]

/-- Nondegeneracy of `kahlerOmega h I` for a para-Hermitian structure. -/
theorem IsParaHermitianLieStructure.nondegenerate_kahlerOmega {h : LinearMap.BilinForm R L}
    {I : Module.End R L} (hh : IsParaHermitianLieStructure h I) :
    (kahlerOmega h I).Nondegenerate := by
  have hh' := isParaHermitianLieStructure_iff.mp hh
  rw [kahlerOmega_def]
  exact nondegenerate_compl_left_equiv hh'.2.1
    (equivOfSqEqId I (isParaComplexOp_iff.mp hh'.2.2.1).1)

/-- The $\mathbb{Z}_3$-indexed triple $(\omega_1, \omega_2, \omega_3)$ of fundamental forms
$\omega_i(x, y) = h(I_i(x), y)$ associated to $(h, I_1, I_2, I_3)$. -/
def kahlerOmegaTriple (h : LinearMap.BilinForm R L)
    (I₁ I₂ I₃ : Module.End R L) : ZMod 3 → LinearMap.BilinForm R L :=
  fun i ↦ if i = 1 then kahlerOmega h I₁ else if i = 2 then kahlerOmega h I₂ else kahlerOmega h I₃

/-- Definitional unfolding of `kahlerOmegaTriple`. -/
theorem kahlerOmegaTriple_def (h : LinearMap.BilinForm R L) (I₁ I₂ I₃ : Module.End R L)
    (i : ZMod 3) :
    kahlerOmegaTriple h I₁ I₂ I₃ i =
      if i = 1 then kahlerOmega h I₁
      else if i = 2 then kahlerOmega h I₂
      else kahlerOmega h I₃ := by rfl

/-- Evaluation of `kahlerOmegaTriple` at $1 \in \mathbb{Z}_3$. -/
@[simp, grind =]
theorem kahlerOmegaTriple_one (h : LinearMap.BilinForm R L) (I₁ I₂ I₃ : Module.End R L) :
    kahlerOmegaTriple h I₁ I₂ I₃ 1 = kahlerOmega h I₁ := by
  rw [kahlerOmegaTriple_def, ite_eq_left_iff.mpr (fun h1 ↦ absurd rfl h1)]

/-- Evaluation of `kahlerOmegaTriple` at $2 \in \mathbb{Z}_3$. -/
@[simp, grind =]
theorem kahlerOmegaTriple_two (h : LinearMap.BilinForm R L) (I₁ I₂ I₃ : Module.End R L) :
    kahlerOmegaTriple h I₁ I₂ I₃ 2 = kahlerOmega h I₂ := by
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  rw [kahlerOmegaTriple_def, ite_eq_right_iff.mpr (fun h2 ↦ absurd h2 h21),
    ite_eq_left_iff.mpr (fun h2 ↦ absurd rfl h2)]

/-- Evaluation of `kahlerOmegaTriple` at $3 \in \mathbb{Z}_3$. -/
@[simp, grind =]
theorem kahlerOmegaTriple_three (h : LinearMap.BilinForm R L) (I₁ I₂ I₃ : Module.End R L) :
    kahlerOmegaTriple h I₁ I₂ I₃ 3 = kahlerOmega h I₃ := by
  have h31 : (3 : ZMod 3) ≠ 1 := by decide
  have h32 : (3 : ZMod 3) ≠ 2 := by decide
  rw [kahlerOmegaTriple_def, ite_eq_right_iff.mpr (fun hc ↦ absurd hc h31),
    ite_eq_right_iff.mpr (fun hc ↦ absurd hc h32)]

/-- Evaluation of `kahlerOmegaTriple` at $0 \in \mathbb{Z}_3$. -/
@[simp, grind =]
theorem kahlerOmegaTriple_zero (h : LinearMap.BilinForm R L) (I₁ I₂ I₃ : Module.End R L) :
    kahlerOmegaTriple h I₁ I₂ I₃ 0 = kahlerOmega h I₃ :=
  kahlerOmegaTriple_three h I₁ I₂ I₃

/-- A quadruple $(h, I_1, I_2, I_3)$ is a *hyper-Kähler structure* on the Lie algebra $L$ if
$(h, I_1)$ and $(h, I_2)$ are Hermitian structures on $L$, $I_3 = I_1 \circ I_2$,
$I_1 \circ I_2 = -I_2 \circ I_1$, and $\omega_i(x, y) = h(I_i(x), y)$ are symplectic structures on
$L$ for $i = 1, 2, 3$. -/
def IsHyperKahlerLieStructure (h : LinearMap.BilinForm R L)
    (I₁ I₂ I₃ : Module.End R L) : Prop :=
  IsHermitianLieStructure h I₁ ∧ IsHermitianLieStructure h I₂ ∧
    I₃ = I₁ ∘ₗ I₂ ∧ I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
    IsSymplecticStructure (kahlerOmega h I₁) ∧
    IsSymplecticStructure (kahlerOmega h I₂) ∧
    IsSymplecticStructure (kahlerOmega h I₃)

/-- Definitional unfolding of `IsHyperKahlerLieStructure`. -/
theorem isHyperKahlerLieStructure_def (h : LinearMap.BilinForm R L)
    (I₁ I₂ I₃ : Module.End R L) :
    IsHyperKahlerLieStructure h I₁ I₂ I₃ =
      (IsHermitianLieStructure h I₁ ∧ IsHermitianLieStructure h I₂ ∧
        I₃ = I₁ ∘ₗ I₂ ∧ I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
        IsSymplecticStructure (kahlerOmega h I₁) ∧
        IsSymplecticStructure (kahlerOmega h I₂) ∧
        IsSymplecticStructure (kahlerOmega h I₃)) := by rfl

/-- Pointwise characterization of `IsHyperKahlerLieStructure`. -/
@[simp, grind =]
theorem isHyperKahlerLieStructure_iff {h : LinearMap.BilinForm R L}
    {I₁ I₂ I₃ : Module.End R L} :
    IsHyperKahlerLieStructure h I₁ I₂ I₃ ↔
      IsHermitianLieStructure h I₁ ∧ IsHermitianLieStructure h I₂ ∧
        I₃ = I₁ ∘ₗ I₂ ∧ I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
        IsSymplecticStructure (kahlerOmega h I₁) ∧
        IsSymplecticStructure (kahlerOmega h I₂) ∧
        IsSymplecticStructure (kahlerOmega h I₃) := by rfl

/-- When $(2 : \mathbb{N})$ is regular on $R$, the symplectic conditions in
`IsHyperKahlerLieStructure` reduce to the Lie $2$-cocycle conditions on $\omega_1, \omega_2,
\omega_3$. -/
theorem isHyperKahlerLieStructure_iff_cocycles_of_two_regular (h2 : IsSMulRegular R (2 : ℕ))
    {h : LinearMap.BilinForm R L} {I₁ I₂ I₃ : Module.End R L} :
    IsHyperKahlerLieStructure h I₁ I₂ I₃ ↔
      IsHermitianLieStructure h I₁ ∧ IsHermitianLieStructure h I₂ ∧
        I₃ = I₁ ∘ₗ I₂ ∧ I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
        (kahlerOmega h I₁).IsLieTwoCocycle ∧
        (kahlerOmega h I₂).IsLieTwoCocycle ∧
        (kahlerOmega h I₃).IsLieTwoCocycle := by
  rw [isHyperKahlerLieStructure_iff]
  refine ⟨fun ⟨h1, h2', h3, ha, s1, s2, s3⟩ ↦ ⟨h1, h2', h3, ha,
    (isSymplecticStructure_iff.mp s1).2.2, (isSymplecticStructure_iff.mp s2).2.2,
    (isSymplecticStructure_iff.mp s3).2.2⟩, ?_⟩
  rintro ⟨hh1, hh2, rfl, hanti, c1, c2, c3⟩
  have hh1' := isHermitianLieStructure_iff.mp hh1
  have hh2' := isHermitianLieStructure_iff.mp hh2
  have hI1sq := (isComplexOp_iff.mp hh1'.2.2.1).1
  have hI2sq := (isComplexOp_iff.mp hh2'.2.2.1).1
  have hI3sq : (I₁ ∘ₗ I₂) ∘ₗ (I₁ ∘ₗ I₂) = -LinearMap.id := by
    ext x
    have ha : ∀ y, I₁ (I₂ y) = -(I₂ (I₁ y)) := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using LinearMap.congr_fun hanti y
    have hs1 : ∀ y, I₁ (I₁ y) = -y := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hI1sq y
    have hs2 : ∀ y, I₂ (I₂ y) = -y := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hI2sq y
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
    rw [ha (I₁ (I₂ x)), hs1 (I₂ x), map_neg, hs2 x, neg_neg]
  have hskew3 : ∀ x y : L, kahlerOmega h (I₁ ∘ₗ I₂) x y = -kahlerOmega h (I₁ ∘ₗ I₂) y x := by
    intro x y
    have ha : I₁ (I₂ y) = -(I₂ (I₁ y)) := by
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using LinearMap.congr_fun hanti y
    calc kahlerOmega h (I₁ ∘ₗ I₂) x y
        = h (I₁ (I₂ x)) y := by simp [kahlerOmega_apply]
      _ = -h (I₂ x) (I₁ y) := hh1.apply_map_left (I₂ x) y
      _ = h x (I₂ (I₁ y)) := by rw [hh2.apply_map_left x (I₁ y), neg_neg]
      _ = h (I₂ (I₁ y)) x := hh1'.1.eq x (I₂ (I₁ y))
      _ = -kahlerOmega h (I₁ ∘ₗ I₂) y x := by
          rw [kahlerOmega_apply, LinearMap.comp_apply, ha, map_neg, LinearMap.neg_apply, neg_neg]
  have hnd3 : (kahlerOmega h (I₁ ∘ₗ I₂)).Nondegenerate := by
    rw [kahlerOmega_def]
    exact nondegenerate_compl_left_equiv hh1'.2.1 (equivOfSqEqNegId (I₁ ∘ₗ I₂) hI3sq)
  refine ⟨hh1, hh2, rfl, hanti,
    isSymplecticStructure_iff.mpr ⟨isAlt_of_skew_two_regular h2 hh1.kahlerOmega_skew,
      hh1.nondegenerate_kahlerOmega, c1⟩,
    isSymplecticStructure_iff.mpr ⟨isAlt_of_skew_two_regular h2 hh2.kahlerOmega_skew,
      hh2.nondegenerate_kahlerOmega, c2⟩,
    isSymplecticStructure_iff.mpr ⟨isAlt_of_skew_two_regular h2 hskew3, hnd3, c3⟩⟩

/-- A quadruple $(h, I_1, I_2, I_3)$ is a *para-hyper-Kähler structure* on the Lie algebra $L$ if
$(h, I_1)$ and $(h, I_2)$ are para-Hermitian structures on $L$, $I_3 = I_1 \circ I_2$,
$I_1 \circ I_2 = -I_2 \circ I_1$, and $\omega_i(x, y) = h(I_i(x), y)$ are symplectic structures on
$L$ for $i = 1, 2, 3$. -/
def IsParaHyperKahlerLieStructure (h : LinearMap.BilinForm R L)
    (I₁ I₂ I₃ : Module.End R L) : Prop :=
  IsParaHermitianLieStructure h I₁ ∧ IsParaHermitianLieStructure h I₂ ∧
    I₃ = I₁ ∘ₗ I₂ ∧ I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
    IsSymplecticStructure (kahlerOmega h I₁) ∧
    IsSymplecticStructure (kahlerOmega h I₂) ∧
    IsSymplecticStructure (kahlerOmega h I₃)

/-- Definitional unfolding of `IsParaHyperKahlerLieStructure`. -/
theorem isParaHyperKahlerLieStructure_def (h : LinearMap.BilinForm R L)
    (I₁ I₂ I₃ : Module.End R L) :
    IsParaHyperKahlerLieStructure h I₁ I₂ I₃ =
      (IsParaHermitianLieStructure h I₁ ∧ IsParaHermitianLieStructure h I₂ ∧
        I₃ = I₁ ∘ₗ I₂ ∧ I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
        IsSymplecticStructure (kahlerOmega h I₁) ∧
        IsSymplecticStructure (kahlerOmega h I₂) ∧
        IsSymplecticStructure (kahlerOmega h I₃)) := by rfl

/-- Pointwise characterization of `IsParaHyperKahlerLieStructure`. -/
@[simp, grind =]
theorem isParaHyperKahlerLieStructure_iff {h : LinearMap.BilinForm R L}
    {I₁ I₂ I₃ : Module.End R L} :
    IsParaHyperKahlerLieStructure h I₁ I₂ I₃ ↔
      IsParaHermitianLieStructure h I₁ ∧ IsParaHermitianLieStructure h I₂ ∧
        I₃ = I₁ ∘ₗ I₂ ∧ I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
        IsSymplecticStructure (kahlerOmega h I₁) ∧
        IsSymplecticStructure (kahlerOmega h I₂) ∧
        IsSymplecticStructure (kahlerOmega h I₃) := by rfl

/-- When $(2 : \mathbb{N})$ is regular on $R$, the symplectic conditions in
`IsParaHyperKahlerLieStructure` reduce to the Lie $2$-cocycle conditions on $\omega_1, \omega_2,
\omega_3$. -/
theorem isParaHyperKahlerLieStructure_iff_cocycles_of_two_regular
    (h2 : IsSMulRegular R (2 : ℕ)) {h : LinearMap.BilinForm R L}
    {I₁ I₂ I₃ : Module.End R L} :
    IsParaHyperKahlerLieStructure h I₁ I₂ I₃ ↔
      IsParaHermitianLieStructure h I₁ ∧ IsParaHermitianLieStructure h I₂ ∧
        I₃ = I₁ ∘ₗ I₂ ∧ I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁) ∧
        (kahlerOmega h I₁).IsLieTwoCocycle ∧
        (kahlerOmega h I₂).IsLieTwoCocycle ∧
        (kahlerOmega h I₃).IsLieTwoCocycle := by
  rw [isParaHyperKahlerLieStructure_iff]
  refine ⟨fun ⟨h1, h2', h3, ha, s1, s2, s3⟩ ↦ ⟨h1, h2', h3, ha,
    (isSymplecticStructure_iff.mp s1).2.2, (isSymplecticStructure_iff.mp s2).2.2,
    (isSymplecticStructure_iff.mp s3).2.2⟩, ?_⟩
  rintro ⟨hh1, hh2, rfl, hanti, c1, c2, c3⟩
  have hh1' := isParaHermitianLieStructure_iff.mp hh1
  have hh2' := isParaHermitianLieStructure_iff.mp hh2
  have hI1sq := (isParaComplexOp_iff.mp hh1'.2.2.1).1
  have hI2sq := (isParaComplexOp_iff.mp hh2'.2.2.1).1
  have hI3sq : (I₁ ∘ₗ I₂) ∘ₗ (I₁ ∘ₗ I₂) = -LinearMap.id := by
    ext x
    have ha : ∀ y, I₁ (I₂ y) = -(I₂ (I₁ y)) := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using LinearMap.congr_fun hanti y
    have hs1 : ∀ y, I₁ (I₁ y) = y := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hI1sq y
    have hs2 : ∀ y, I₂ (I₂ y) = y := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hI2sq y
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
    rw [ha (I₁ (I₂ x)), hs1 (I₂ x), hs2 x]
  have hskew3 : ∀ x y : L, kahlerOmega h (I₁ ∘ₗ I₂) x y = -kahlerOmega h (I₁ ∘ₗ I₂) y x := by
    intro x y
    have ha : I₁ (I₂ y) = -(I₂ (I₁ y)) := by
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using LinearMap.congr_fun hanti y
    calc kahlerOmega h (I₁ ∘ₗ I₂) x y
        = h (I₁ (I₂ x)) y := by simp [kahlerOmega_apply]
      _ = -h (I₂ x) (I₁ y) := hh1.apply_map_left (I₂ x) y
      _ = h x (I₂ (I₁ y)) := by rw [hh2.apply_map_left x (I₁ y), neg_neg]
      _ = h (I₂ (I₁ y)) x := hh1'.1.eq x (I₂ (I₁ y))
      _ = -kahlerOmega h (I₁ ∘ₗ I₂) y x := by
          rw [kahlerOmega_apply, LinearMap.comp_apply, ha, map_neg, LinearMap.neg_apply, neg_neg]
  have hnd3 : (kahlerOmega h (I₁ ∘ₗ I₂)).Nondegenerate := by
    rw [kahlerOmega_def]
    exact nondegenerate_compl_left_equiv hh1'.2.1 (equivOfSqEqNegId (I₁ ∘ₗ I₂) hI3sq)
  refine ⟨hh1, hh2, rfl, hanti,
    isSymplecticStructure_iff.mpr ⟨isAlt_of_skew_two_regular h2 hh1.kahlerOmega_skew,
      hh1.nondegenerate_kahlerOmega, c1⟩,
    isSymplecticStructure_iff.mpr ⟨isAlt_of_skew_two_regular h2 hh2.kahlerOmega_skew,
      hh2.nondegenerate_kahlerOmega, c2⟩,
    isSymplecticStructure_iff.mpr ⟨isAlt_of_skew_two_regular h2 hskew3, hnd3, c3⟩⟩

end HermitianAndHyperKahler

/-! ### 3. Equivalence with $\varepsilon$-Hyper Symplectic Structures -/

section HyperKahlerEquivalence

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The bilinear form $h(x, y) = \langle h^\flat(x), y \rangle$ induced by a sign tuple
$\varepsilon$ and a triple of linear equivalences $e : \mathbb{Z}_3 \to (L \simeq_R L^*)$. -/
def sympMetric (ε : ZMod 3 → R) (e : ZMod 3 → L ≃ₗ[R] Module.Dual R L) :
    LinearMap.BilinForm R L :=
  hFlat ε e

/-- Definitional unfolding of `sympMetric`. -/
theorem sympMetric_def (ε : ZMod 3 → R) (e : ZMod 3 → L ≃ₗ[R] Module.Dual R L) :
    sympMetric ε e = hFlat ε e := by rfl

/-- Pointwise evaluation of `sympMetric`. -/
@[simp, grind =]
theorem sympMetric_apply (ε : ZMod 3 → R) (e : ZMod 3 → L ≃ₗ[R] Module.Dual R L) (x y : L) :
    sympMetric ε e x y = hFlat ε e x y := by rfl

/-- Whenever $\varepsilon_1 \varepsilon_2 \varepsilon_3 = -1$, the bilinear form `sympMetric ε e`
induced by an $\varepsilon$-hyper symplectic structure is symmetric and nondegenerate. -/
theorem IsHyperSymplecticWith.isSymm_and_nondegenerate_sympMetric {ε : ZMod 3 → R}
    {ω : ZMod 3 → LinearMap.BilinForm R L} {e : ZMod 3 → L ≃ₗ[R] Module.Dual R L}
    (hsymp : IsHyperSymplecticWith ε ω e) (hprod : ε 1 * ε 2 * ε 3 = -1) :
    (sympMetric ε e).IsSymm ∧ (sympMetric ε e).Nondegenerate := by
  have hrdo := hsymp.isHyperRDO
  have hskew : ∀ (i : ZMod 3) (a b : L), e i a b = -e i b a := fun i a b ↦ by
    rw [hsymp.equiv_apply, hsymp.equiv_apply]
    exact ((isSymplecticStructure_iff.mp (hsymp.isSymplecticStructure i)).1.neg_eq b a).symm
  have hrel : (e 3).toLinearMap ∘ₗ ((e 1).symm.toLinearMap ∘ₗ (e 2).toLinearMap) =
      -((e 2).toLinearMap ∘ₗ ((e 1).symm.toLinearMap ∘ₗ (e 3).toLinearMap)) := by
    have hc2 := (hrdo.comp_nijOp_eq 2).1.trans (hrdo.comp_nijOp_eq 2).2
    rw [nijOp_def, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide] at hc2
    have hmul : (ε 3 * ε 2) * ε 1 = -1 := by
      calc (ε 3 * ε 2) * ε 1 = ε 1 * ε 2 * ε 3 := by ring
        _ = -1 := hprod
    have h1 := congrArg ((ε 3 * ε 2) • ·) hc2
    rw [smul_smul, hmul, neg_one_smul, hFlat_def] at h1
    have hsq : (ε 3 * ε 2) * (ε 3 * ε 2) = 1 := by
      calc (ε 3 * ε 2) * (ε 3 * ε 2) = (ε 3 * ε 3) * (ε 2 * ε 2) := by ring
        _ = 1 := by rw [hrdo.eps_mul_self 3, hrdo.eps_mul_self 2, mul_one]
    have h2 := congrArg ((ε 3 * ε 2) • ·) h1
    rw [smul_smul, hsq, one_smul, smul_neg, smul_smul, hsq, one_smul] at h2
    exact neg_eq_iff_eq_neg.mp h2.symm
  have htriple : ∀ x y : L,
      e 3 ((e 1).symm (e 2 x)) y = -(e 2 ((e 1).symm (e 3 y)) x) := by
    intro x y
    set u := (e 1).symm (e 2 x)
    set v := (e 1).symm (e 3 y)
    have hu : e 1 u = e 2 x := (e 1).apply_symm_apply (e 2 x)
    have hv : e 1 v = e 3 y := (e 1).apply_symm_apply (e 3 y)
    calc e 3 u y = -e 3 y u := hskew 3 u y
      _ = -e 1 v u := by rw [hv]
      _ = e 1 u v := by rw [hskew 1 v u, neg_neg]
      _ = e 2 x v := by rw [hu]
      _ = -e 2 v x := hskew 2 x v
  have hsymm : (sympMetric ε e).IsSymm := ⟨fun x y ↦ by
    rw [sympMetric_apply, sympMetric_apply, hFlat_apply, hFlat_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, htriple x y]
    have hy := LinearMap.congr_fun hrel y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.neg_apply] at hy
    rw [hy, LinearMap.neg_apply]⟩
  refine ⟨hsymm, nondegenerate_of_equiv_symm hrdo.hFlatEquiv (fun x y ↦ ?_) hsymm⟩
  rw [sympMetric_apply, ← hrdo.toLinearMap_hFlatEquiv]
  rfl

/-- Every $\varepsilon$-hyper symplectic structure with $\varepsilon = (-1, -1, -1)$ reconstructs
an explicit hyper-Kähler structure `(sympMetric (-1, -1, -1) e, N₁, N₂, N₃)` recovering
$(\omega_1, \omega_2, \omega_3)$ and making `(sympMetric (-1, -1, -1) e, N₃)` Hermitian as well. -/
theorem IsHyperSymplecticWith.isHyperKahlerLieStructure
    {ω : ZMod 3 → LinearMap.BilinForm R L} {e : ZMod 3 → L ≃ₗ[R] Module.Dual R L}
    (hsymp : IsHyperSymplecticWith (fun _ : ZMod 3 ↦ (-1 : R)) ω e) :
    let h := sympMetric (fun _ : ZMod 3 ↦ (-1 : R)) e
    IsHyperKahlerLieStructure h (nijOp e 1) (nijOp e 2) (nijOp e 3) ∧
      IsHermitianLieStructure h (nijOp e 3) ∧
      ω = kahlerOmegaTriple h (nijOp e 1) (nijOp e 2) (nijOp e 3) := by
  intro h
  have hrdo := hsymp.isHyperRDO
  have hprod : (-1 : R) * (-1 : R) * (-1 : R) = -1 := by ring
  obtain ⟨hsymm, hnd⟩ := hsymp.isSymm_and_nondegenerate_sympMetric hprod
  have hflat_nij : ∀ i : ZMod 3, kahlerOmega h (nijOp e i) = ω i := by
    intro i
    have hc := (hrdo.hFlat_comp_nijOp_eq i).1.trans (hrdo.hFlat_comp_nijOp_eq i).2
    simp only [neg_mul, one_mul, neg_neg, one_smul] at hc
    ext x y
    have hxy := congrArg (fun f : Module.Dual R L ↦ f y) (LinearMap.congr_fun hc x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymp.equiv_apply] at hxy
    simpa only [kahlerOmega_apply, h, sympMetric_apply] using hxy
  have hinv : ∀ i : ZMod 3, IsHermitianLieStructure h (nijOp e i) := by
    intro i
    have hc := hrdo.isComplexOp_nijOp (i := i) rfl
    refine isHermitianLieStructure_iff.mpr ⟨hsymm, hnd, hc, fun x y ↦ ?_⟩
    have hωx : h (nijOp e i x) (nijOp e i y) = ω i x (nijOp e i y) := by
      rw [← hflat_nij i, kahlerOmega_apply]
    have halt := (isSymplecticStructure_iff.mp (hsymp.isSymplecticStructure i)).1
    have hN2 : nijOp e i (nijOp e i y) = -y := by
      simpa only [neg_one_smul] using hrdo.nijOp_apply_apply i y
    rw [hωx, (halt.neg_eq (nijOp e i y) x).symm, ← hflat_nij i, kahlerOmega_apply, hN2, map_neg,
      LinearMap.neg_apply, neg_neg, hsymm.eq y x]
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have hanti : nijOp e 1 ∘ₗ nijOp e 2 = -(nijOp e 2 ∘ₗ nijOp e 1) := by
    have h12 := (hrdo.nijOp_comp_nijOp_of_ne h21.symm).1
    simpa only [neg_mul, one_mul, neg_neg, neg_one_smul] using h12
  have hN3 : nijOp e 3 = nijOp e 1 ∘ₗ nijOp e 2 := by
    have h12 := (hrdo.nijOp_comp_nijOp_of_ne h21.symm).2
    rw [show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) - 1 = 3 by decide] at h12
    simpa only [↓reduceIte, neg_mul, one_mul, neg_neg, one_smul] using h12.symm
  have htriple : ω = kahlerOmegaTriple h (nijOp e 1) (nijOp e 2) (nijOp e 3) := by
    funext i
    rcases zmod3_cases_all i with rfl | rfl | rfl
    · rw [kahlerOmegaTriple_one, hflat_nij 1]
    · rw [kahlerOmegaTriple_two, hflat_nij 2]
    · rw [kahlerOmegaTriple_three, hflat_nij 3]
  refine ⟨isHyperKahlerLieStructure_iff.mpr ⟨hinv 1, hinv 2, hN3, hanti, ?_, ?_, ?_⟩,
    hinv 3, htriple⟩
  · rw [hflat_nij 1]; exact hsymp.isSymplecticStructure 1
  · rw [hflat_nij 2]; exact hsymp.isSymplecticStructure 2
  · rw [hflat_nij 3]; exact hsymp.isSymplecticStructure 3

/-- Every $\varepsilon$-hyper symplectic structure with $\varepsilon = (1, 1, -1)$ reconstructs
both the para-hyper-Kähler structure `(sympMetric (1, 1, -1) e, -N₁, N₂, -N₃)` recovering
$(\omega_1, \omega_2, \omega_3)$ and the unnegated para-hyper-Kähler structure
`(sympMetric (1, 1, -1) e, N₁, N₂, N₃)`. -/
theorem IsHyperSymplecticWith.isParaHyperKahlerLieStructure
    {ω : ZMod 3 → LinearMap.BilinForm R L} {e : ZMod 3 → L ≃ₗ[R] Module.Dual R L}
    (hsymp : IsHyperSymplecticWith (stdParaEps R) ω e) :
    let h := sympMetric (stdParaEps R) e
    (IsParaHyperKahlerLieStructure h (-nijOp e 1) (nijOp e 2) (-nijOp e 3) ∧
      ω = kahlerOmegaTriple h (-nijOp e 1) (nijOp e 2) (-nijOp e 3)) ∧
    IsParaHyperKahlerLieStructure h (nijOp e 1) (nijOp e 2) (nijOp e 3) := by
  intro h
  have hrdo := hsymp.isHyperRDO
  have hprod : stdParaEps R 1 * stdParaEps R 2 * stdParaEps R 3 = -1 := by
    rw [stdParaEps_one, stdParaEps_two, stdParaEps_three]; ring
  obtain ⟨hsymm, hnd⟩ := hsymp.isSymm_and_nondegenerate_sympMetric hprod
  have hk1 : kahlerOmega h (-nijOp e 1) = ω 1 := by
    have hc := (hrdo.hFlat_comp_nijOp_eq 1).1.trans (hrdo.hFlat_comp_nijOp_eq 1).2
    rw [show (1 : ZMod 3) - 1 = 3 by decide, stdParaEps_one, stdParaEps_three,
      mul_neg_one, neg_one_smul] at hc
    ext x y
    have hxy := congrArg (fun f : Module.Dual R L ↦ f y) (LinearMap.congr_fun hc x)
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearEquiv.coe_toLinearMap,
      hsymp.equiv_apply] at hxy
    simp only [kahlerOmega_apply, LinearMap.neg_apply, map_neg, LinearMap.neg_apply, h,
      sympMetric_apply]
    exact neg_eq_iff_eq_neg.mpr hxy
  have hk2 : kahlerOmega h (nijOp e 2) = ω 2 := by
    have hc := (hrdo.hFlat_comp_nijOp_eq 2).1.trans (hrdo.hFlat_comp_nijOp_eq 2).2
    rw [show (2 : ZMod 3) - 1 = 1 by decide, stdParaEps_two, stdParaEps_one, mul_one,
      one_smul] at hc
    ext x y
    have hxy := congrArg (fun f : Module.Dual R L ↦ f y) (LinearMap.congr_fun hc x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymp.equiv_apply] at hxy
    simpa only [kahlerOmega_apply, h, sympMetric_apply] using hxy
  have hk3 : kahlerOmega h (-nijOp e 3) = ω 3 := by
    have hc := (hrdo.hFlat_comp_nijOp_eq 3).1.trans (hrdo.hFlat_comp_nijOp_eq 3).2
    rw [show (3 : ZMod 3) - 1 = 2 by decide, stdParaEps_three, stdParaEps_two,
      neg_one_mul, neg_one_smul] at hc
    ext x y
    have hxy := congrArg (fun f : Module.Dual R L ↦ f y) (LinearMap.congr_fun hc x)
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearEquiv.coe_toLinearMap,
      hsymp.equiv_apply] at hxy
    simp only [kahlerOmega_apply, LinearMap.neg_apply, map_neg, h, sympMetric_apply]
    exact neg_eq_iff_eq_neg.mpr hxy
  have hp1 : IsParaHermitianLieStructure h (-nijOp e 1) := by
    refine isParaHermitianLieStructure_iff.mpr
      ⟨hsymm, hnd, (hrdo.isParaComplexOp_nijOp stdParaEps_one).neg, fun x y ↦ ?_⟩
    have hωx : h ((-nijOp e 1) x) ((-nijOp e 1) y) = ω 1 x ((-nijOp e 1) y) := by
      rw [← hk1, kahlerOmega_apply]
    have halt := (isSymplecticStructure_iff.mp (hsymp.isSymplecticStructure 1)).1
    have hN2 : (-nijOp e 1) ((-nijOp e 1) y) = y := by
      simp only [LinearMap.neg_apply, map_neg, neg_neg]
      simpa only [stdParaEps_one, one_smul] using hrdo.nijOp_apply_apply 1 y
    rw [hωx, (halt.neg_eq ((-nijOp e 1) y) x).symm, ← hk1, kahlerOmega_apply, hN2, hsymm.eq y x]
  have hp2 : IsParaHermitianLieStructure h (nijOp e 2) := by
    refine isParaHermitianLieStructure_iff.mpr
      ⟨hsymm, hnd, hrdo.isParaComplexOp_nijOp stdParaEps_two, fun x y ↦ ?_⟩
    have hωx : h (nijOp e 2 x) (nijOp e 2 y) = ω 2 x (nijOp e 2 y) := by
      rw [← hk2, kahlerOmega_apply]
    have halt := (isSymplecticStructure_iff.mp (hsymp.isSymplecticStructure 2)).1
    have hN2 : nijOp e 2 (nijOp e 2 y) = y := by
      simpa only [stdParaEps_two, one_smul] using hrdo.nijOp_apply_apply 2 y
    rw [hωx, (halt.neg_eq (nijOp e 2 y) x).symm, ← hk2, kahlerOmega_apply, hN2, hsymm.eq y x]
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have hanti_raw : nijOp e 1 ∘ₗ nijOp e 2 = -(nijOp e 2 ∘ₗ nijOp e 1) := by
    have h12 := (hrdo.nijOp_comp_nijOp_of_ne h21.symm).1
    rwa [hprod, neg_one_smul] at h12
  have hN3_raw : nijOp e 3 = nijOp e 1 ∘ₗ nijOp e 2 := by
    have h12 := (hrdo.nijOp_comp_nijOp_of_ne h21.symm).2
    rw [show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) - 1 = 3 by decide] at h12
    simpa only [↓reduceIte, stdParaEps_one, stdParaEps_two, mul_one, one_smul] using h12.symm
  have hanti_neg : (-nijOp e 1) ∘ₗ nijOp e 2 = -(nijOp e 2 ∘ₗ (-nijOp e 1)) := by
    rw [LinearMap.neg_comp, hanti_raw, LinearMap.comp_neg, neg_neg]
  have hN3_neg : -nijOp e 3 = (-nijOp e 1) ∘ₗ nijOp e 2 := by
    rw [LinearMap.neg_comp, hN3_raw]
  have htriple : ω = kahlerOmegaTriple h (-nijOp e 1) (nijOp e 2) (-nijOp e 3) := by
    funext i
    rcases zmod3_cases_all i with rfl | rfl | rfl
    · rw [kahlerOmegaTriple_one, hk1]
    · rw [kahlerOmegaTriple_two, hk2]
    · rw [kahlerOmegaTriple_three, hk3]
  have hpk_neg : IsParaHyperKahlerLieStructure h (-nijOp e 1) (nijOp e 2) (-nijOp e 3) :=
    isParaHyperKahlerLieStructure_iff.mpr ⟨hp1, hp2, hN3_neg, hanti_neg,
      by rw [hk1]; exact hsymp.isSymplecticStructure 1,
      by rw [hk2]; exact hsymp.isSymplecticStructure 2,
      by rw [hk3]; exact hsymp.isSymplecticStructure 3⟩
  have hp1_pos : IsParaHermitianLieStructure h (nijOp e 1) := by
    simpa only [neg_neg] using hp1.neg_right
  have hk1_pos : kahlerOmega h (nijOp e 1) = -ω 1 := by
    rw [← neg_neg (nijOp e 1), kahlerOmega_neg, hk1]
  have hk3_pos : kahlerOmega h (nijOp e 3) = -ω 3 := by
    rw [← neg_neg (nijOp e 3), kahlerOmega_neg, hk3]
  have hpk_pos : IsParaHyperKahlerLieStructure h (nijOp e 1) (nijOp e 2) (nijOp e 3) :=
    isParaHyperKahlerLieStructure_iff.mpr ⟨hp1_pos, hp2, hN3_raw, hanti_raw,
      by rw [hk1_pos]; exact (hsymp.isSymplecticStructure 1).neg,
      by rw [hk2]; exact hsymp.isSymplecticStructure 2,
      by rw [hk3_pos]; exact (hsymp.isSymplecticStructure 3).neg⟩
  exact ⟨⟨hpk_neg, htriple⟩, hpk_pos⟩

/-- Forward construction: given a hyper-Kähler structure $(h, I_1, I_2, I_3)$ whose metric $h$ has
musical equivalence `hEquiv`, the fundamental forms `kahlerOmegaTriple h I₁ I₂ I₃` form a
$(-1, -1, -1)$-hyper symplectic structure. -/
theorem IsHyperKahlerLieStructure.exists_isHyperSymplecticWith
    {h : LinearMap.BilinForm R L} {I₁ I₂ I₃ : Module.End R L}
    (hhk : IsHyperKahlerLieStructure h I₁ I₂ I₃) (hEquiv : L ≃ₗ[R] Module.Dual R L)
    (hhEquiv : ∀ x y : L, hEquiv x y = h x y) :
    ∃ e : ZMod 3 → L ≃ₗ[R] Module.Dual R L,
      IsHyperSymplecticWith (fun _ : ZMod 3 ↦ (-1 : R)) (kahlerOmegaTriple h I₁ I₂ I₃) e := by
  rcases isHyperKahlerLieStructure_iff.mp hhk with ⟨hh1, hh2, rfl, hanti, hs1, hs2, hs3⟩
  have hh1' := isHermitianLieStructure_iff.mp hh1
  have hh2' := isHermitianLieStructure_iff.mp hh2
  have hI1sq := (isComplexOp_iff.mp hh1'.2.2.1).1
  have hI2sq := (isComplexOp_iff.mp hh2'.2.2.1).1
  have hI3sq : (I₁ ∘ₗ I₂) ∘ₗ (I₁ ∘ₗ I₂) = -LinearMap.id := by
    ext x
    have ha : ∀ y, I₁ (I₂ y) = -(I₂ (I₁ y)) := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using LinearMap.congr_fun hanti y
    have h1 : ∀ y, I₁ (I₁ y) = -y := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hI1sq y
    have h2 : ∀ y, I₂ (I₂ y) = -y := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] using
        LinearMap.congr_fun hI2sq y
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
    rw [ha (I₁ (I₂ x)), h1 (I₂ x), map_neg, h2 x, neg_neg]
  let e : ZMod 3 → L ≃ₗ[R] Module.Dual R L := fun i ↦
    if i = 1 then (equivOfSqEqNegId I₁ hI1sq).trans hEquiv
    else if i = 2 then (equivOfSqEqNegId I₂ hI2sq).trans hEquiv
    else (equivOfSqEqNegId (I₁ ∘ₗ I₂) hI3sq).trans hEquiv
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have h31 : (3 : ZMod 3) ≠ 1 := by decide
  have h32 : (3 : ZMod 3) ≠ 2 := by decide
  have he1 : e 1 = (equivOfSqEqNegId I₁ hI1sq).trans hEquiv :=
    ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc
  have he2 : e 2 = (equivOfSqEqNegId I₂ hI2sq).trans hEquiv := by
    dsimp [e]
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h21
  have he3 : e 3 = (equivOfSqEqNegId (I₁ ∘ₗ I₂) hI3sq).trans hEquiv := by
    dsimp [e]
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h31,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h32]
  have he : ∀ (i : ZMod 3) (x y : L), e i x y = kahlerOmegaTriple h I₁ I₂ (I₁ ∘ₗ I₂) i x y := by
    intro i x y
    rcases zmod3_cases_all i with rfl | rfl | rfl
    · rw [he1, LinearEquiv.trans_apply, equivOfSqEqNegId_apply, hhEquiv, kahlerOmegaTriple_one,
        kahlerOmega_apply]
    · rw [he2, LinearEquiv.trans_apply, equivOfSqEqNegId_apply, hhEquiv, kahlerOmegaTriple_two,
        kahlerOmega_apply]
    · rw [he3, LinearEquiv.trans_apply, equivOfSqEqNegId_apply, hhEquiv, kahlerOmegaTriple_three,
        kahlerOmega_apply]
  have hω : ∀ i : ZMod 3, IsSymplecticStructure (kahlerOmegaTriple h I₁ I₂ (I₁ ∘ₗ I₂) i) := by
    intro i
    rcases zmod3_cases_all i with rfl | rfl | rfl
    · rwa [kahlerOmegaTriple_one]
    · rwa [kahlerOmegaTriple_two]
    · rwa [kahlerOmegaTriple_three]
  have hdrdo : ∀ i : ZMod 3, IsRelativeDiffOp (e i).toLinearMap := by
    intro i
    have hfl : (e i).toLinearMap = sympFlat (kahlerOmegaTriple h I₁ I₂ (I₁ ∘ₗ I₂) i) :=
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ he i x y
    rw [hfl]
    exact (hω i).isRelativeDiffOp_sympFlat
  have hstrict : IsStrictHyperRDO (fun _ : ZMod 3 ↦ (-1 : R)) e := by
    rw [isStrictHyperRDO_iff_exists_complex]
    refine ⟨hEquiv, I₁, I₂, hh1'.2.2.1, hh2'.2.2.1, hanti, ?_, ?_, ?_, hdrdo⟩
    · rw [he1]; rfl
    · rw [he2]; rfl
    · rw [he3]; rfl
  exact ⟨e, isHyperSymplecticWith_iff.mpr ⟨hω, he, hstrict.isHyperRDO⟩⟩

/-- Forward construction: given a para-hyper-Kähler structure $(h, I_1, I_2, I_3)$ whose metric
$h$ has musical equivalence `hEquiv`, the fundamental forms `kahlerOmegaTriple h I₁ I₂ I₃` form a
$(1, 1, -1)$-hyper symplectic structure. -/
theorem IsParaHyperKahlerLieStructure.exists_isHyperSymplecticWith
    {h : LinearMap.BilinForm R L} {I₁ I₂ I₃ : Module.End R L}
    (hhk : IsParaHyperKahlerLieStructure h I₁ I₂ I₃) (hEquiv : L ≃ₗ[R] Module.Dual R L)
    (hhEquiv : ∀ x y : L, hEquiv x y = h x y) :
    ∃ e : ZMod 3 → L ≃ₗ[R] Module.Dual R L,
      IsHyperSymplecticWith (stdParaEps R) (kahlerOmegaTriple h I₁ I₂ I₃) e := by
  rcases isParaHyperKahlerLieStructure_iff.mp hhk with ⟨hh1, hh2, rfl, hanti, hs1, hs2, hs3⟩
  have hh1' := isParaHermitianLieStructure_iff.mp hh1
  have hh2' := isParaHermitianLieStructure_iff.mp hh2
  have hI1sq := (isParaComplexOp_iff.mp hh1'.2.2.1).1
  have hI2sq := (isParaComplexOp_iff.mp hh2'.2.2.1).1
  have hI3sq : (I₁ ∘ₗ I₂) ∘ₗ (I₁ ∘ₗ I₂) = -LinearMap.id := by
    ext x
    have ha : ∀ y, I₁ (I₂ y) = -(I₂ (I₁ y)) := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using LinearMap.congr_fun hanti y
    have h1 : ∀ y, I₁ (I₁ y) = y := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hI1sq y
    have h2 : ∀ y, I₂ (I₂ y) = y := fun y ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hI2sq y
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
    rw [ha (I₁ (I₂ x)), h1 (I₂ x), h2 x]
  let e : ZMod 3 → L ≃ₗ[R] Module.Dual R L := fun i ↦
    if i = 1 then (equivOfSqEqId I₁ hI1sq).trans hEquiv
    else if i = 2 then (equivOfSqEqId I₂ hI2sq).trans hEquiv
    else (equivOfSqEqNegId (I₁ ∘ₗ I₂) hI3sq).trans hEquiv
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  have h31 : (3 : ZMod 3) ≠ 1 := by decide
  have h32 : (3 : ZMod 3) ≠ 2 := by decide
  have he1 : e 1 = (equivOfSqEqId I₁ hI1sq).trans hEquiv :=
    ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc
  have he2 : e 2 = (equivOfSqEqId I₂ hI2sq).trans hEquiv := by
    dsimp [e]
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h21
  have he3 : e 3 = (equivOfSqEqNegId (I₁ ∘ₗ I₂) hI3sq).trans hEquiv := by
    dsimp [e]
    rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h31,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h32]
  have he : ∀ (i : ZMod 3) (x y : L), e i x y = kahlerOmegaTriple h I₁ I₂ (I₁ ∘ₗ I₂) i x y := by
    intro i x y
    rcases zmod3_cases_all i with rfl | rfl | rfl
    · rw [he1, LinearEquiv.trans_apply, equivOfSqEqId_apply, hhEquiv, kahlerOmegaTriple_one,
        kahlerOmega_apply]
    · rw [he2, LinearEquiv.trans_apply, equivOfSqEqId_apply, hhEquiv, kahlerOmegaTriple_two,
        kahlerOmega_apply]
    · rw [he3, LinearEquiv.trans_apply, equivOfSqEqNegId_apply, hhEquiv, kahlerOmegaTriple_three,
        kahlerOmega_apply]
  have hω : ∀ i : ZMod 3, IsSymplecticStructure (kahlerOmegaTriple h I₁ I₂ (I₁ ∘ₗ I₂) i) := by
    intro i
    rcases zmod3_cases_all i with rfl | rfl | rfl
    · rwa [kahlerOmegaTriple_one]
    · rwa [kahlerOmegaTriple_two]
    · rwa [kahlerOmegaTriple_three]
  have hdrdo : ∀ i : ZMod 3, IsRelativeDiffOp (e i).toLinearMap := by
    intro i
    have hfl : (e i).toLinearMap = sympFlat (kahlerOmegaTriple h I₁ I₂ (I₁ ∘ₗ I₂) i) :=
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ he i x y
    rw [hfl]
    exact (hω i).isRelativeDiffOp_sympFlat
  have hd1 : (e 1).toLinearMap = hEquiv.toLinearMap ∘ₗ I₁ := by rw [he1]; rfl
  have hd2 : (e 2).toLinearMap = hEquiv.toLinearMap ∘ₗ I₂ := by rw [he2]; rfl
  have hd3 : (e 3).toLinearMap = hEquiv.toLinearMap ∘ₗ (I₁ ∘ₗ I₂) := by rw [he3]; rfl
  have hs1' : (e 1).symm.toLinearMap ∘ₗ hEquiv.toLinearMap = I₁ :=
    linearEquiv_symm_comp_of_comp (e 1) hd1 hI1sq
  have hs2' : (e 2).symm.toLinearMap ∘ₗ hEquiv.toLinearMap = I₂ :=
    linearEquiv_symm_comp_of_comp (e 2) hd2 hI2sq
  have hs3' : (e 3).symm.toLinearMap ∘ₗ hEquiv.toLinearMap = -(I₁ ∘ₗ I₂) :=
    linearEquiv_symm_comp_of_comp (e 3) hd3 (by simp [hI3sq])
  have hN1 : nijOp e 1 = -I₁ := by
    rw [nijOp_def, show (1 : ZMod 3) - 1 = 3 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      hd2, ← LinearMap.comp_assoc, hs3', LinearMap.neg_comp, LinearMap.comp_assoc, hI2sq,
      LinearMap.comp_id]
  have hN2 : nijOp e 2 = I₂ := by
    rw [nijOp_def, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide,
      hd3, ← LinearMap.comp_assoc, hs1', ← LinearMap.comp_assoc, hI1sq, LinearMap.id_comp]
  have hN3 : nijOp e 3 = -(I₁ ∘ₗ I₂) := by
    rw [nijOp_def, show (3 : ZMod 3) - 1 = 2 by decide, show (3 : ZMod 3) + 1 = 1 by decide,
      hd1, ← LinearMap.comp_assoc, hs2', ← neg_eq_iff_eq_neg.mpr hanti]
  refine ⟨e, isHyperSymplecticWith_iff.mpr
    ⟨hω, he, isHyperRDO_iff.mpr ⟨fun i ↦ ?_, hdrdo, fun i ↦ ?_⟩⟩⟩
  · rcases zmod3_cases_all i with rfl | rfl | rfl
    · left; exact stdParaEps_one
    · left; exact stdParaEps_two
    · right; exact stdParaEps_three
  · rcases zmod3_cases_all i with rfl | rfl | rfl
    · rw [hN1, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, hI1sq, stdParaEps_one, one_smul]
    · rw [hN2, hI2sq, stdParaEps_two, one_smul]
    · rw [hN3, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, hI3sq, stdParaEps_three,
        neg_one_smul]

/-- Fixed-quadruple equivalence over a commutative ring: given Hermitian structures $(h, I_1)$ and
$(h, I_2)$ with $I_3 = I_1 \circ I_2$ and musical equivalence `hEquiv` representing $h$,
$(h, I_1, I_2, I_3)$ is a hyper-Kähler structure if and only if $(\omega_1, \omega_2, \omega_3)$ is
a $(-1, -1, -1)$-hyper symplectic structure. -/
theorem isHyperKahlerLieStructure_iff_exists_isHyperSymplecticWith
    {h : LinearMap.BilinForm R L} {I₁ I₂ I₃ : Module.End R L}
    (hh1 : IsHermitianLieStructure h I₁) (hh2 : IsHermitianLieStructure h I₂)
    (hI3 : I₃ = I₁ ∘ₗ I₂) (hEquiv : L ≃ₗ[R] Module.Dual R L)
    (hhEquiv : ∀ x y : L, hEquiv x y = h x y) :
    IsHyperKahlerLieStructure h I₁ I₂ I₃ ↔
      ∃ e : ZMod 3 → L ≃ₗ[R] Module.Dual R L,
        IsHyperSymplecticWith (fun _ : ZMod 3 ↦ (-1 : R)) (kahlerOmegaTriple h I₁ I₂ I₃) e := by
  refine ⟨fun hhk ↦ hhk.exists_isHyperSymplecticWith hEquiv hhEquiv, ?_⟩
  rintro ⟨e, hsymp⟩
  subst hI3
  have hh1' := isHermitianLieStructure_iff.mp hh1
  have hh2' := isHermitianLieStructure_iff.mp hh2
  have hI1sq := (isComplexOp_iff.mp hh1'.2.2.1).1
  have hI2sq := (isComplexOp_iff.mp hh2'.2.2.1).1
  have he1 : (e 1).toLinearMap = hEquiv.toLinearMap ∘ₗ I₁ := by
    ext x y
    simpa [hhEquiv] using hsymp.equiv_apply 1 x y
  have he2 : (e 2).toLinearMap = hEquiv.toLinearMap ∘ₗ I₂ := by
    ext x y
    simpa [hhEquiv] using hsymp.equiv_apply 2 x y
  have hs2 : (e 2).symm.toLinearMap ∘ₗ hEquiv.toLinearMap = -I₂ :=
    linearEquiv_symm_comp_of_comp (e 2) he2 (by simp [hI2sq])
  have hN3 : nijOp e 3 = -(I₂ ∘ₗ I₁) := by
    rw [nijOp_def, show (3 : ZMod 3) - 1 = 2 by decide, show (3 : ZMod 3) + 1 = 1 by decide,
      he1, ← LinearMap.comp_assoc, hs2, LinearMap.neg_comp]
  have hsq3 : (I₂ ∘ₗ I₁) ∘ₗ (I₂ ∘ₗ I₁) = -LinearMap.id := by
    have hn := hsymp.isHyperRDO.nijOp_comp_self 3
    simpa only [hN3, LinearMap.neg_comp, LinearMap.comp_neg, neg_neg, neg_one_smul] using hn
  refine isHyperKahlerLieStructure_iff.mpr
    ⟨hh1, hh2, rfl, anticomm_of_complex_comp_sq hI1sq hI2sq hsq3, ?_, ?_, ?_⟩
  · simpa only [kahlerOmegaTriple_one] using hsymp.isSymplecticStructure 1
  · simpa only [kahlerOmegaTriple_two] using hsymp.isSymplecticStructure 2
  · simpa only [kahlerOmegaTriple_three] using hsymp.isSymplecticStructure 3

/-- Fixed-quadruple equivalence over a commutative ring: given para-Hermitian structures $(h, I_1)$
and $(h, I_2)$ with $I_3 = I_1 \circ I_2$ and musical equivalence `hEquiv` representing $h$,
$(h, I_1, I_2, I_3)$ is a para-hyper-Kähler structure if and only if $(\omega_1, \omega_2,
\omega_3)$ is a $(1, 1, -1)$-hyper symplectic structure. -/
theorem isParaHyperKahlerLieStructure_iff_exists_isHyperSymplecticWith
    {h : LinearMap.BilinForm R L} {I₁ I₂ I₃ : Module.End R L}
    (hh1 : IsParaHermitianLieStructure h I₁) (hh2 : IsParaHermitianLieStructure h I₂)
    (hI3 : I₃ = I₁ ∘ₗ I₂) (hEquiv : L ≃ₗ[R] Module.Dual R L)
    (hhEquiv : ∀ x y : L, hEquiv x y = h x y) :
    IsParaHyperKahlerLieStructure h I₁ I₂ I₃ ↔
      ∃ e : ZMod 3 → L ≃ₗ[R] Module.Dual R L,
        IsHyperSymplecticWith (stdParaEps R) (kahlerOmegaTriple h I₁ I₂ I₃) e := by
  refine ⟨fun hhk ↦ hhk.exists_isHyperSymplecticWith hEquiv hhEquiv, ?_⟩
  rintro ⟨e, hsymp⟩
  subst hI3
  have hh1' := isParaHermitianLieStructure_iff.mp hh1
  have hh2' := isParaHermitianLieStructure_iff.mp hh2
  have hI1sq := (isParaComplexOp_iff.mp hh1'.2.2.1).1
  have hI2sq := (isParaComplexOp_iff.mp hh2'.2.2.1).1
  have he1 : (e 1).toLinearMap = hEquiv.toLinearMap ∘ₗ I₁ := by
    ext x y
    simpa [hhEquiv] using hsymp.equiv_apply 1 x y
  have he2 : (e 2).toLinearMap = hEquiv.toLinearMap ∘ₗ I₂ := by
    ext x y
    simpa [hhEquiv] using hsymp.equiv_apply 2 x y
  have hs2 : (e 2).symm.toLinearMap ∘ₗ hEquiv.toLinearMap = I₂ :=
    linearEquiv_symm_comp_of_comp (e 2) he2 hI2sq
  have hN3 : nijOp e 3 = I₂ ∘ₗ I₁ := by
    rw [nijOp_def, show (3 : ZMod 3) - 1 = 2 by decide, show (3 : ZMod 3) + 1 = 1 by decide,
      he1, ← LinearMap.comp_assoc, hs2]
  have hsq3 : (I₂ ∘ₗ I₁) ∘ₗ (I₂ ∘ₗ I₁) = -LinearMap.id := by
    have hn := hsymp.isHyperRDO.nijOp_comp_self 3
    simpa only [hN3, stdParaEps_three, neg_one_smul] using hn
  refine isParaHyperKahlerLieStructure_iff.mpr
    ⟨hh1, hh2, rfl, anticomm_of_paraComplex_comp_sq hI1sq hI2sq hsq3, ?_, ?_, ?_⟩
  · simpa only [kahlerOmegaTriple_one] using hsymp.isSymplecticStructure 1
  · simpa only [kahlerOmegaTriple_two] using hsymp.isSymplecticStructure 2
  · simpa only [kahlerOmegaTriple_three] using hsymp.isSymplecticStructure 3

end HyperKahlerEquivalence

section HyperKahlerFiniteDim

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- On a finite-dimensional Lie algebra over a field, given Hermitian structures $(h, I_1)$ and
$(h, I_2)$ with $I_3 = I_1 \circ I_2$, the quadruple $(h, I_1, I_2, I_3)$ is a hyper-Kähler
structure if and only if $(\omega_1, \omega_2, \omega_3)$ given by $\omega_i(x, y) = h(I_i(x), y)$
is a $(-1, -1, -1)$-hyper symplectic structure. -/
theorem isHyperKahlerLieStructure_iff_isHyperSymplectic
    {h : LinearMap.BilinForm K L} {I₁ I₂ I₃ : Module.End K L}
    (hh1 : IsHermitianLieStructure h I₁) (hh2 : IsHermitianLieStructure h I₂)
    (hI3 : I₃ = I₁ ∘ₗ I₂) :
    IsHyperKahlerLieStructure h I₁ I₂ I₃ ↔
      IsHyperSymplectic (fun _ : ZMod 3 ↦ (-1 : K)) (kahlerOmegaTriple h I₁ I₂ I₃) := by
  have hnd := (isHermitianLieStructure_iff.mp hh1).2.1
  rw [isHyperSymplectic_iff_exists_with]
  exact isHyperKahlerLieStructure_iff_exists_isHyperSymplecticWith hh1 hh2 hI3
    (h.toDual hnd) (fun _ _ ↦ rfl)

/-- On a finite-dimensional Lie algebra over a field, given para-Hermitian structures $(h, I_1)$
and $(h, I_2)$ with $I_3 = I_1 \circ I_2$, the quadruple $(h, I_1, I_2, I_3)$ is a
para-hyper-Kähler structure if and only if $(\omega_1, \omega_2, \omega_3)$ given by
$\omega_i(x, y) = h(I_i(x), y)$ is a $(1, 1, -1)$-hyper symplectic structure. -/
theorem isParaHyperKahlerLieStructure_iff_isHyperSymplectic
    {h : LinearMap.BilinForm K L} {I₁ I₂ I₃ : Module.End K L}
    (hh1 : IsParaHermitianLieStructure h I₁) (hh2 : IsParaHermitianLieStructure h I₂)
    (hI3 : I₃ = I₁ ∘ₗ I₂) :
    IsParaHyperKahlerLieStructure h I₁ I₂ I₃ ↔
      IsHyperSymplectic (stdParaEps K) (kahlerOmegaTriple h I₁ I₂ I₃) := by
  have hnd := (isParaHermitianLieStructure_iff.mp hh1).2.1
  rw [isParaHyperKahlerLieStructure_iff_exists_isHyperSymplecticWith hh1 hh2 hI3
    (h.toDual hnd) (fun _ _ ↦ rfl), isHyperSymplectic_iff_exists_with]

/-- Existential equivalence on a finite-dimensional Lie algebra: $(\omega_1, \omega_2, \omega_3)$
is a $(-1, -1, -1)$-hyper symplectic structure if and only if there exists a hyper-Kähler
structure $(h, I_1, I_2, I_3)$ on $L$ with $\omega_i(x, y) = h(I_i(x), y)$ for $i = 1, 2, 3$. -/
theorem isHyperSymplectic_strict_iff_exists_hyperKahler
    (ω : ZMod 3 → LinearMap.BilinForm K L) :
    IsHyperSymplectic (fun _ : ZMod 3 ↦ (-1 : K)) ω ↔
      ∃ (h : LinearMap.BilinForm K L) (I₁ I₂ I₃ : Module.End K L),
        IsHyperKahlerLieStructure h I₁ I₂ I₃ ∧
          ω = kahlerOmegaTriple h I₁ I₂ I₃ := by
  rw [isHyperSymplectic_iff_exists_with]
  constructor
  · rintro ⟨e, hsymp⟩
    obtain ⟨hhk, _, hω⟩ := hsymp.isHyperKahlerLieStructure
    exact ⟨sympMetric (fun _ ↦ (-1 : K)) e, nijOp e 1, nijOp e 2, nijOp e 3, hhk, hω⟩
  · rintro ⟨h, I₁, I₂, I₃, hhk, rfl⟩
    have hnd := (isHermitianLieStructure_iff.mp (isHyperKahlerLieStructure_iff.mp hhk).1).2.1
    exact hhk.exists_isHyperSymplecticWith (h.toDual hnd) (fun _ _ ↦ rfl)

/-- Existential equivalence on a finite-dimensional Lie algebra: $(\omega_1, \omega_2, \omega_3)$
is a $(1, 1, -1)$-hyper symplectic structure if and only if there exists a para-hyper-Kähler
structure $(h, I_1, I_2, I_3)$ on $L$ with $\omega_i(x, y) = h(I_i(x), y)$ for $i = 1, 2, 3$. -/
theorem isHyperSymplectic_stdPara_iff_exists_paraHyperKahler
    (ω : ZMod 3 → LinearMap.BilinForm K L) :
    IsHyperSymplectic (stdParaEps K) ω ↔
      ∃ (h : LinearMap.BilinForm K L) (I₁ I₂ I₃ : Module.End K L),
        IsParaHyperKahlerLieStructure h I₁ I₂ I₃ ∧
          ω = kahlerOmegaTriple h I₁ I₂ I₃ := by
  rw [isHyperSymplectic_iff_exists_with]
  constructor
  · rintro ⟨e, hsymp⟩
    obtain ⟨⟨hpk, hω⟩, _⟩ := hsymp.isParaHyperKahlerLieStructure
    exact ⟨sympMetric (stdParaEps K) e, -nijOp e 1, nijOp e 2, -nijOp e 3, hpk, hω⟩
  · rintro ⟨h, I₁, I₂, I₃, hpk, rfl⟩
    have hnd := (isParaHermitianLieStructure_iff.mp
      (isParaHyperKahlerLieStructure_iff.mp hpk).1).2.1
    exact hpk.exists_isHyperSymplecticWith (h.toDual hnd) (fun _ _ ↦ rfl)

end HyperKahlerFiniteDim

end Papers.arxiv_2604_18927
