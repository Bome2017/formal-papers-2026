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

public import Papers.arxiv_2604_18927.HyperSymplectic

/-!
# $\varepsilon$-Hyper Differential Operators on Quadratic Lie Algebras

Formalization of the second half of Section 5.1 of Sofiane Bouarroudj, Jiefeng Liu, and Liwen
Zhang, *Hyper relative differential operators on Lie algebras*, `arXiv:2604.18927v1`, using
standard Lean axioms:

1. **$\varepsilon$-hyper differential operators**: `IsHyperDiffOp` (triples of invertible Lie
   derivations forming an $\varepsilon$-hyper relative differential operator in the adjoint
   representation) and `IsHyperDiffOpEnd` (endomorphism-level predicate), with Leibniz and
   `LieDerivation` characterizations.
2. **Adjoint invariance and skew-symmetric endomorphisms**: coadjoint intertwining equivalence
   `lieInvariant_iff_coadjoint_sympFlat` and `sympFlat_lie_eq_of_lieInvariant`, skew-symmetric
   endomorphisms `IsSkewSymmEnd` (and the symmetric-form bridge to `LinearMap.IsSkewAdjoint`), and
   the induced bilinear form `quadOmega`.
3. **Equivalence with $\varepsilon$-hyper symplectic structures**: cyclic cocycle calculation
   `lieCocycleSum_quadOmega_eq`, ring-level equivalence `isHyperDiffOp_iff_isHyperSymplecticWith`,
   and finite-dimensional field equivalences `isHyperDiffOp_iff_isHyperSymplectic` and
   `isHyperDiffOpEnd_iff_isHyperSymplectic` (deducing invertibility of $d_i$ in the reverse
   direction from nondegeneracy of $\omega_i$).
4. **Equivalence with hyper-Kähler and para-hyper-Kähler structures**:
   `isHyperDiffOp_strict_iff_isHyperKahlerLieStructure` for $\varepsilon = (-1, -1, -1)$ and
   `isHyperDiffOp_stdPara_iff_isParaHyperKahlerLieStructure` for $\varepsilon = (1, 1, -1)$ over
   commutative rings and fields of characteristic not $2$.

## Main declarations

- `Papers.arxiv_2604_18927.IsHyperDiffOp`, `isHyperDiffOp_iff_leibniz`,
  `isHyperDiffOp_iff_exists_lieDerivation`, `IsHyperDiffOpEnd`
- `Papers.arxiv_2604_18927.lieInvariant_iff_coadjoint_sympFlat`,
  `sympFlat_lie_eq_of_lieInvariant`, `IsSkewSymmEnd`, `isSkewSymmEnd_iff_isSkewAdjoint`,
  `quadOmega`
- `Papers.arxiv_2604_18927.lieCocycleSum_quadOmega_eq`,
  `isLieTwoCocycle_quadOmega_iff_isRelativeDiffOp`,
  `isHyperDiffOp_iff_isHyperSymplecticWith`, `isHyperDiffOp_iff_isHyperSymplectic`,
  `isHyperDiffOpEnd_iff_isHyperSymplectic`
- `Papers.arxiv_2604_18927.isHyperDiffOp_strict_iff_isHyperKahlerLieStructure`,
  `isHyperDiffOp_stdPara_iff_isParaHyperKahlerLieStructure`

## Source correspondence

Formalizes the second half of Section 5.1 (`sec:hyper2`, lines 999–1048) of
`Hyper-differential-operators0120-2.tex` (`arXiv:2604.18927v1`):
- Definition 5.5 (`IsHyperDiffOp`, `IsHyperDiffOpEnd`)
- Equation (19) `\label{eq:adinv}` and skew-symmetric endomorphisms
  (`lieInvariant_iff_coadjoint_sympFlat`, `sympFlat_lie_eq_of_lieInvariant`, `IsSkewSymmEnd`,
  `quadOmega`)
- Theorem 5.6 `\label{thm:rmatrix-RBN}` (`isHyperDiffOp_iff_isHyperSymplecticWith`,
  `isHyperDiffOp_iff_isHyperSymplectic`, `isHyperDiffOpEnd_iff_isHyperSymplectic`)
- Corollary 5.7(i)–(ii) (`isHyperDiffOp_strict_iff_isHyperKahlerLieStructure`,
  `isHyperDiffOp_stdPara_iff_isParaHyperKahlerLieStructure`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_18927

/-! ### Private Helpers -/

section PrivateHelpers

private lemma zmod3_cases_diff (i : ZMod 3) : i = 1 ∨ i = 2 ∨ i = 3 := by
  have h : ∀ a : ZMod 3, a = 1 ∨ a = 2 ∨ a = 3 := by decide
  exact h i

private lemma two_regular_of_ne_zero {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    IsSMulRegular K (2 : ℕ) := by
  intro a b hab
  have hab' : (2 : K) * a = (2 : K) * b := by
    simpa only [nsmul_eq_mul, Nat.cast_ofNat] using hab
  exact mul_left_cancel₀ h2 hab'

private lemma isAlt_of_skew_two_reg {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ω : LinearMap.BilinForm R L} (h2 : IsSMulRegular R (2 : ℕ))
    (hskew : ∀ x y : L, ω x y = -ω y x) : ω.IsAlt := by
  intro x
  have hxx : (2 : ℕ) • ω x x = (2 : ℕ) • (0 : R) := by
    rw [two_nsmul, two_nsmul, add_zero]
    conv_lhs => rhs; rw [hskew x x]
    exact add_neg_cancel (ω x x)
  exact h2 hxx

private lemma nondegenerate_of_equiv_skew_bilin {R L : Type*} [CommRing R] [AddCommGroup L]
    [Module R L] {ω : LinearMap.BilinForm R L} (e : L ≃ₗ[R] Module.Dual R L)
    (he : ∀ x y : L, e x y = ω x y) (hskew : ∀ x y : L, ω x y = -ω y x) :
    ω.Nondegenerate := by
  refine ⟨fun x hx ↦ e.injective ?_, fun y hy ↦ e.injective ?_⟩
  · ext y
    simp only [he, hx, LinearMap.zero_apply, map_zero]
  · ext x
    rw [he, hskew y x, hy x, neg_zero, map_zero, LinearMap.zero_apply]

private lemma nondegenerate_compl_equiv {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {B : LinearMap.BilinForm R L} (hB : B.Nondegenerate) (d : L ≃ₗ[R] L) :
    (B.compl₁₂ d.toLinearMap LinearMap.id).Nondegenerate := by
  refine ⟨fun x hx ↦ d.injective (by rw [map_zero]; exact hB.1 (d x) fun y ↦ hx y),
    fun y hy ↦ hB.2 y fun z ↦ ?_⟩
  simpa only [LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply,
    LinearEquiv.apply_symm_apply] using hy (d.symm z)

private lemma nijOp_trans_equiv {R L V W : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (d : ZMod 3 → L ≃ₗ[R] V) (f : V ≃ₗ[R] W) (i : ZMod 3) :
    nijOp (fun j ↦ (d j).trans f) i = nijOp d i := by
  ext x
  simp only [nijOp_apply, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_apply_apply]

private lemma comp_sq_neg_id {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {s : R} (hs : s * s = 1) {I₁ I₂ : Module.End R L}
    (h1 : I₁ ∘ₗ I₁ = s • LinearMap.id) (h2 : I₂ ∘ₗ I₂ = s • LinearMap.id)
    (hanti : I₁ ∘ₗ I₂ = -(I₂ ∘ₗ I₁)) :
    (I₁ ∘ₗ I₂) ∘ₗ (I₁ ∘ₗ I₂) = -LinearMap.id := by
  ext x
  have ha : ∀ y, I₁ (I₂ y) = -(I₂ (I₁ y)) := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.neg_apply] using LinearMap.congr_fun hanti y
  have hs1 : ∀ y, I₁ (I₁ y) = s • y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun h1 y
  have hs2 : ∀ y, I₂ (I₂ y) = s • y := fun y ↦ by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using
      LinearMap.congr_fun h2 y
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply]
  rw [ha (I₁ (I₂ x)), hs1 (I₂ x), map_smul, hs2 x, smul_smul, hs, one_smul]

private lemma sharp_comp_nijOp_diff {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {s : R} (hs : s * s = 1) (d : ZMod 3 → L ≃ₗ[R] L)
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
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      nijOp_apply, show (1 : ZMod 3) - 1 = 3 by decide, show (1 : ZMod 3) + 1 = 2 by decide,
      hc1 x, map_smul, hc2 x, smul_smul]
    rw [show -s * (s * s) = -s by rw [hs, mul_one]]
  have eq2 : ((-s) • ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) ∘ₗ
      nijOp d 2 = (d 2).toLinearMap := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      nijOp_apply, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide,
      h12swap ((d 1).symm (d 3 x)), LinearEquiv.apply_symm_apply, map_neg, hc1' x, smul_neg,
      smul_smul, neg_mul, hs, neg_one_smul, neg_neg]
  have eq3 : ((-s) • ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)) ∘ₗ
      nijOp d 3 = (-s) • (d 3).toLinearMap := by
    rw [h3, ← LinearMap.comp_assoc, eq1]
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
      nijOp_apply, show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide,
      LinearEquiv.apply_symm_apply]
  exact ⟨eq1, eq2, eq3⟩

end PrivateHelpers

/-! ### 1. $\varepsilon$-Hyper Differential Operators on Lie Algebras -/

section HyperDiffOpDefs

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- An *$\varepsilon$-hyper differential operator* on a Lie algebra $L$ is a triple
$(d_1, d_2, d_3)$ of invertible linear maps $L \simeq_R L$ forming an $\varepsilon$-hyper
relative differential operator with respect to the adjoint representation $(L; \mathrm{ad})$. -/
def IsHyperDiffOp (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] L) : Prop :=
  IsHyperRDO ε d

/-- Definitional unfolding of `IsHyperDiffOp`. -/
theorem isHyperDiffOp_def (ε : ZMod 3 → R) (d : ZMod 3 → L ≃ₗ[R] L) :
    IsHyperDiffOp ε d = IsHyperRDO ε d := by rfl

/-- Characterization of `IsHyperDiffOp` as an adjoint `IsHyperRDO`. -/
@[simp, grind =]
theorem isHyperDiffOp_iff {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] L} :
    IsHyperDiffOp ε d ↔ IsHyperRDO ε d := by rfl

/-- Underlying adjoint $\varepsilon$-hyper relative differential operator of `IsHyperDiffOp`. -/
theorem IsHyperDiffOp.isHyperRDO {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] L}
    (h : IsHyperDiffOp ε d) : IsHyperRDO ε d := h

/-- Explicit characterization of `IsHyperDiffOp` in terms of the sign conditions
$\varepsilon_i \in \{1, -1\}$, the Lie derivation Leibniz rule
$d_i[x, y] = [d_i(x), y] + [x, d_i(y)]$, and the quadratic Nijenhuis identities
$N_i^2 = \varepsilon_i \mathrm{id}_L$. -/
theorem isHyperDiffOp_iff_leibniz {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] L} :
    IsHyperDiffOp ε d ↔
      (∀ i : ZMod 3, ε i = 1 ∨ ε i = -1) ∧
        (∀ (i : ZMod 3) (x y : L), d i ⁅x, y⁆ = ⁅d i x, y⁆ + ⁅x, d i y⁆) ∧
        (∀ i : ZMod 3, nijOp d i ∘ₗ nijOp d i = ε i • LinearMap.id) := by
  rw [isHyperDiffOp_iff, isHyperRDO_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  exact isRelativeDiffOp_adjoint_iff_leibniz (d i).toLinearMap

/-- Each component of an $\varepsilon$-hyper differential operator satisfies the Lie derivation
Leibniz rule $d_i[x, y] = [d_i(x), y] + [x, d_i(y)]$. -/
theorem IsHyperDiffOp.map_lie {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] L}
    (h : IsHyperDiffOp ε d) (i : ZMod 3) (x y : L) :
    d i ⁅x, y⁆ = ⁅d i x, y⁆ + ⁅x, d i y⁆ :=
  (isHyperDiffOp_iff_leibniz.mp h).2.1 i x y

/-- Package the $i$-th component of an $\varepsilon$-hyper differential operator as a
`LieDerivation R L L`. -/
def IsHyperDiffOp.toLieDerivation {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] L}
    (h : IsHyperDiffOp ε d) (i : ZMod 3) : LieDerivation R L L :=
  (h.isHyperRDO.isRelativeDiffOp i).toLieDerivation

/-- Pointwise evaluation of `IsHyperDiffOp.toLieDerivation`. -/
@[simp, grind =]
theorem IsHyperDiffOp.toLieDerivation_apply {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] L}
    (h : IsHyperDiffOp ε d) (i : ZMod 3) (x : L) :
    h.toLieDerivation i x = d i x := by rfl

/-- Underlying linear map of `IsHyperDiffOp.toLieDerivation`. -/
@[simp, grind =]
theorem IsHyperDiffOp.toLinearMap_toLieDerivation {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] L}
    (h : IsHyperDiffOp ε d) (i : ZMod 3) :
    (h.toLieDerivation i).toLinearMap = (d i).toLinearMap := by rfl

/-- Characterization of `IsHyperDiffOp` via `LieDerivation R L L` witnesses on each component. -/
theorem isHyperDiffOp_iff_exists_lieDerivation {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] L} :
    IsHyperDiffOp ε d ↔
      (∀ i : ZMod 3, ε i = 1 ∨ ε i = -1) ∧
        (∀ i : ZMod 3, ∃ D : LieDerivation R L L, D.toLinearMap = (d i).toLinearMap) ∧
        (∀ i : ZMod 3, nijOp d i ∘ₗ nijOp d i = ε i • LinearMap.id) := by
  rw [isHyperDiffOp_iff, isHyperRDO_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
  exact isRelativeDiffOp_adjoint_iff_lieDerivation (d i).toLinearMap

/-- Endomorphism-level predicate stating that a triple $d : \mathbb{Z}_3 \to \mathrm{End}_R(L)$
of linear endomorphisms consists of invertible Lie derivations forming an $\varepsilon$-hyper
differential operator on $L$. -/
def IsHyperDiffOpEnd (ε : ZMod 3 → R) (d : ZMod 3 → Module.End R L) : Prop :=
  ∃ e : ZMod 3 → L ≃ₗ[R] L,
    (∀ i : ZMod 3, (e i).toLinearMap = d i) ∧ IsHyperDiffOp ε e

/-- Definitional unfolding of `IsHyperDiffOpEnd`. -/
theorem isHyperDiffOpEnd_def (ε : ZMod 3 → R) (d : ZMod 3 → Module.End R L) :
    IsHyperDiffOpEnd ε d =
      ∃ e : ZMod 3 → L ≃ₗ[R] L,
        (∀ i : ZMod 3, (e i).toLinearMap = d i) ∧ IsHyperDiffOp ε e := by rfl

/-- Pointwise characterization of `IsHyperDiffOpEnd`. -/
@[simp, grind =]
theorem isHyperDiffOpEnd_iff {ε : ZMod 3 → R} {d : ZMod 3 → Module.End R L} :
    IsHyperDiffOpEnd ε d ↔
      ∃ e : ZMod 3 → L ≃ₗ[R] L,
        (∀ i : ZMod 3, (e i).toLinearMap = d i) ∧ IsHyperDiffOp ε e := by rfl

/-- Agreement of `IsHyperDiffOpEnd` and `IsHyperDiffOp` on linear equivalences. -/
theorem isHyperDiffOpEnd_toLinearMap {ε : ZMod 3 → R} (d : ZMod 3 → L ≃ₗ[R] L) :
    IsHyperDiffOpEnd ε (fun i ↦ (d i).toLinearMap) ↔ IsHyperDiffOp ε d := by
  rw [isHyperDiffOpEnd_iff]
  refine ⟨fun ⟨e, he, h⟩ ↦ ?_, fun h ↦ ⟨d, fun _ ↦ rfl, h⟩⟩
  have hed : e = d := by
    funext i; ext x
    exact LinearMap.congr_fun (he i) x
  rwa [← hed]

end HyperDiffOpDefs

/-! ### 2. Quadratic Lie Algebras, Adjoint Invariance, and Skew-Symmetric Endomorphisms -/

section QuadraticLieForms

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Coadjoint intertwining characterization of $\mathrm{ad}$-invariance: a bilinear form $B$ on
$L$ is $\mathrm{ad}$-invariant ($B([x, y], z) = -B(y, [x, z])$) if and only if
$\mathrm{ad}^*_x B^\sharp(y) = B^\sharp([x, y])$ for all $x, y \in L$. -/
theorem lieInvariant_iff_coadjoint_sympFlat (B : LinearMap.BilinForm R L) :
    B.lieInvariant L ↔ ∀ x y : L, ⁅x, sympFlat B y⁆ = sympFlat B ⁅x, y⁆ := by
  constructor
  · intro hB x y
    ext z
    simp only [Module.Dual.lie_apply, sympFlat_apply_apply]
    exact (hB x y z).symm
  · intro h x y z
    have hz := congrArg (fun f : Module.Dual R L ↦ f z) (h x y)
    simp only [Module.Dual.lie_apply, sympFlat_apply_apply] at hz
    exact hz.symm

/-- For an $\mathrm{ad}$-invariant bilinear form $B$ on $L$, the musical flat map $B^\sharp$
intertwines the adjoint and coadjoint actions: $\mathrm{ad}^*_x B^\sharp(y) = B^\sharp([x, y])$. -/
theorem sympFlat_lie_eq_of_lieInvariant {B : LinearMap.BilinForm R L} (hB : B.lieInvariant L)
    (x y : L) : ⁅x, sympFlat B y⁆ = sympFlat B ⁅x, y⁆ :=
  (lieInvariant_iff_coadjoint_sympFlat B).mp hB x y

/-- A linear endomorphism $\varphi : L \to L$ is a *skew-symmetric endomorphism of $(L, B)$* if
$B^\sharp \circ \varphi : L \to L^*$ is skew-symmetric:
$\langle B^\sharp(\varphi(x)), y \rangle = -\langle B^\sharp(\varphi(y)), x \rangle$ for all
$x, y \in L$. -/
def IsSkewSymmEnd (B : LinearMap.BilinForm R L) (φ : Module.End R L) : Prop :=
  ∀ x y : L, B (φ x) y = -B (φ y) x

/-- Definitional unfolding of `IsSkewSymmEnd`. -/
theorem isSkewSymmEnd_def (B : LinearMap.BilinForm R L) (φ : Module.End R L) :
    IsSkewSymmEnd B φ = ∀ x y : L, B (φ x) y = -B (φ y) x := by rfl

/-- Pointwise characterization of `IsSkewSymmEnd`. -/
@[simp, grind =]
theorem isSkewSymmEnd_iff {B : LinearMap.BilinForm R L} {φ : Module.End R L} :
    IsSkewSymmEnd B φ ↔ ∀ x y : L, B (φ x) y = -B (φ y) x := by rfl

/-- Negating a skew-symmetric endomorphism of $(L, B)$ yields a skew-symmetric endomorphism. -/
theorem IsSkewSymmEnd.neg {B : LinearMap.BilinForm R L} {φ : Module.End R L}
    (hφ : IsSkewSymmEnd B φ) : IsSkewSymmEnd B (-φ) := by
  rw [isSkewSymmEnd_iff] at hφ ⊢
  intro x y
  simp only [LinearMap.neg_apply, map_neg, hφ x y, neg_neg]

/-- When $B$ is a symmetric bilinear form, `IsSkewSymmEnd B φ` coincides with canonical
$B$-skew-adjointness `B.IsSkewAdjoint φ` ($B(\varphi(x), y) = -B(x, \varphi(y))$). -/
theorem isSkewSymmEnd_iff_isSkewAdjoint {B : LinearMap.BilinForm R L} (hBsymm : B.IsSymm)
    (φ : Module.End R L) : IsSkewSymmEnd B φ ↔ B.IsSkewAdjoint φ := by
  rw [isSkewSymmEnd_iff]
  change (∀ x y : L, B (φ x) y = -B (φ y) x) ↔ ∀ x y : L, B (φ x) y = B x ((-φ) y)
  refine forall₂_congr fun x y ↦ ?_
  rw [LinearMap.neg_apply, map_neg, hBsymm.eq (φ y) x]

/-- The bilinear form $\omega(x, y) = B(\varphi(x), y)$ induced by a bilinear form $B$ and an
endomorphism $\varphi : L \to L$. -/
def quadOmega (B : LinearMap.BilinForm R L) (φ : Module.End R L) : LinearMap.BilinForm R L :=
  B.compl₁₂ φ LinearMap.id

/-- Definitional unfolding of `quadOmega`. -/
theorem quadOmega_def (B : LinearMap.BilinForm R L) (φ : Module.End R L) :
    quadOmega B φ = B.compl₁₂ φ LinearMap.id := by rfl

/-- Pointwise evaluation of `quadOmega`. -/
@[simp, grind =]
theorem quadOmega_apply (B : LinearMap.BilinForm R L) (φ : Module.End R L) (x y : L) :
    quadOmega B φ x y = B (φ x) y := by rfl

/-- Negating the endomorphism negates `quadOmega`. -/
@[simp, grind =]
theorem quadOmega_neg (B : LinearMap.BilinForm R L) (φ : Module.End R L) :
    quadOmega B (-φ) = -quadOmega B φ := by
  ext x y
  simp [quadOmega_apply]

/-- Scaling the endomorphism scales `quadOmega`. -/
@[simp, grind =]
theorem quadOmega_smul (B : LinearMap.BilinForm R L) (c : R) (φ : Module.End R L) :
    quadOmega B (c • φ) = c • quadOmega B φ := by
  ext x y
  simp [quadOmega_apply]

/-- Musical flat map factorization $\omega^\natural = B^\sharp \circ \varphi$ for `quadOmega`. -/
theorem sympFlat_quadOmega (B : LinearMap.BilinForm R L) (φ : Module.End R L) :
    sympFlat (quadOmega B φ) = sympFlat B ∘ₗ φ := by
  ext x y
  simp [quadOmega_apply]

/-- Agreement of `quadOmega` and `kahlerOmega` as left-composed bilinear forms. -/
theorem quadOmega_eq_kahlerOmega (B : LinearMap.BilinForm R L) (φ : Module.End R L) :
    quadOmega B φ = kahlerOmega B φ := by
  ext x y
  rw [quadOmega_apply, kahlerOmega_apply]

/-- Composition law `kahlerOmega (quadOmega B ψ) φ = quadOmega B (ψ ∘ₗ φ)`. -/
@[simp, grind =]
theorem kahlerOmega_quadOmega (B : LinearMap.BilinForm R L) (ψ φ : Module.End R L) :
    kahlerOmega (quadOmega B ψ) φ = quadOmega B (ψ ∘ₗ φ) := by
  ext x y
  simp [kahlerOmega_apply, quadOmega_apply]

private lemma hFlat_quadOmega_swap {B : LinearMap.BilinForm R L} {ε : ZMod 3 → R}
    {d : ZMod 3 → L ≃ₗ[R] L} (hrdo : IsHyperRDO ε d)
    (hd : ∀ i : ZMod 3, IsSkewSymmEnd B (d i).toLinearMap) (x y : L) :
    quadOmega B (hFlat ε d) x y = -(ε 1 * ε 2 * ε 3) * quadOmega B (hFlat ε d) y x := by
  let u : L := (d 1).symm (d 2 x)
  let v : L := (d 1).symm (d 3 y)
  have hd1 : B (d 1 v) u = -B (d 1 u) v := isSkewSymmEnd_iff.mp (hd 1) v u
  have hcore : B (d 3 u) y = -B (d 2 v) x := by
    calc B (d 3 u) y
        = -B (d 3 y) u := isSkewSymmEnd_iff.mp (hd 3) u y
      _ = -B (d 1 v) u := by simp only [v, LinearEquiv.apply_symm_apply]
      _ = B (d 1 u) v := by rw [hd1, neg_neg]
      _ = B (d 2 x) v := by simp only [u, LinearEquiv.apply_symm_apply]
      _ = -B (d 2 v) x := isSkewSymmEnd_iff.mp (hd 2) x v
  have hnij2 : d 2 v = ε 1 • hFlat ε d y := by
    have hc := (hrdo.comp_nijOp_eq 2).1.trans (hrdo.comp_nijOp_eq 2).2
    have hcy := LinearMap.congr_fun hc y
    rw [show (2 : ZMod 3) - 1 = 1 by decide] at hcy
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, nijOp_apply,
      show (2 : ZMod 3) - 1 = 1 by decide, show (2 : ZMod 3) + 1 = 3 by decide,
      LinearMap.smul_apply, v] using hcy
  rw [quadOmega_apply, quadOmega_apply, hFlat_apply ε d x, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  change (ε 3 * ε 2) * B (d 3 u) y = -(ε 1 * ε 2 * ε 3) * B (hFlat ε d y) x
  rw [hcore, hnij2, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end QuadraticLieForms

/-! ### 3. Equivalence with $\varepsilon$-Hyper Symplectic Structures -/

section HyperSymplecticEquivalenceRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Every alternating `quadOmega B φ` comes from a skew-symmetric endomorphism of $(L, B)$. -/
theorem isSkewSymmEnd_of_isAlt_quadOmega {B : LinearMap.BilinForm R L} {φ : Module.End R L}
    (halt : (quadOmega B φ).IsAlt) : IsSkewSymmEnd B φ :=
  isSkewSymmEnd_iff.mpr fun x y ↦ (halt.neg_eq y x).symm

/-- When $(2 : \mathbb{N})$ is regular on $R$, $\varphi$ is a skew-symmetric endomorphism of
$(L, B)$ if and only if `quadOmega B φ` is alternating. -/
theorem isSkewSymmEnd_iff_isAlt_quadOmega (h2 : IsSMulRegular R (2 : ℕ))
    {B : LinearMap.BilinForm R L} {φ : Module.End R L} :
    IsSkewSymmEnd B φ ↔ (quadOmega B φ).IsAlt :=
  ⟨fun hφ ↦ isAlt_of_skew_two_reg h2 fun x y ↦ isSkewSymmEnd_iff.mp hφ x y,
    isSkewSymmEnd_of_isAlt_quadOmega⟩

/-- Cyclic Lie $2$-cocycle identity for $\omega(x, y) = B(\varphi(x), y)$: when $B$ is
$\mathrm{ad}$-invariant and $\varphi$ is a skew-symmetric endomorphism of $(L, B)$,
$\omega([x, y], z) + \omega([y, z], x) + \omega([z, x], y) =
B(\varphi[x, y] - [\varphi(x), y] - [x, \varphi(y)], z)$. -/
theorem lieCocycleSum_quadOmega_eq {B : LinearMap.BilinForm R L} (hBinv : B.lieInvariant L)
    {φ : Module.End R L} (hφ : IsSkewSymmEnd B φ) (x y z : L) :
    quadOmega B φ ⁅x, y⁆ z + quadOmega B φ ⁅y, z⁆ x + quadOmega B φ ⁅z, x⁆ y =
      B (φ ⁅x, y⁆ - ⁅φ x, y⁆ - ⁅x, φ y⁆) z := by
  have hφ' := isSkewSymmEnd_iff.mp hφ
  have had_x := congrArg (fun f : Module.Dual R L ↦ f z)
    (sympFlat_lie_eq_of_lieInvariant hBinv x (φ y))
  have had_y := congrArg (fun f : Module.Dual R L ↦ f z)
    (sympFlat_lie_eq_of_lieInvariant hBinv y (φ x))
  simp only [Module.Dual.lie_apply, sympFlat_apply_apply] at had_x had_y
  have ht2 : B (φ ⁅y, z⁆) x = -B ⁅φ x, y⁆ z := by
    calc B (φ ⁅y, z⁆) x
        = -B (φ x) ⁅y, z⁆ := hφ' ⁅y, z⁆ x
      _ = B ⁅y, φ x⁆ z := had_y
      _ = -B ⁅φ x, y⁆ z := by rw [← lie_skew y (φ x), map_neg, LinearMap.neg_apply]
  have ht3 : B (φ ⁅z, x⁆) y = -B ⁅x, φ y⁆ z := by
    calc B (φ ⁅z, x⁆) y
        = -B (φ y) ⁅z, x⁆ := hφ' ⁅z, x⁆ y
      _ = B (φ y) ⁅x, z⁆ := by rw [← lie_skew z x, map_neg, neg_neg]
      _ = -B ⁅x, φ y⁆ z := neg_eq_iff_eq_neg.mp had_x
  simp only [quadOmega_apply, ht2, ht3, map_sub, LinearMap.sub_apply]
  abel

private lemma isLieTwoCocycle_quadOmega_iff_of_sep {B : LinearMap.BilinForm R L}
    (hBsep : B.SeparatingLeft) (hBinv : B.lieInvariant L) {φ : Module.End R L}
    (hφ : IsSkewSymmEnd B φ) :
    (quadOmega B φ).IsLieTwoCocycle ↔ IsRelativeDiffOp φ := by
  rw [LinearMap.BilinForm.isLieTwoCocycle_iff, isRelativeDiffOp_adjoint_iff_leibniz]
  constructor
  · intro hc x y
    have h0 : φ ⁅x, y⁆ - ⁅φ x, y⁆ - ⁅x, φ y⁆ = 0 :=
      hBsep _ fun z ↦ by rw [← lieCocycleSum_quadOmega_eq hBinv hφ x y z, hc x y z]
    exact eq_of_sub_eq_zero (by rw [← h0]; abel)
  · intro hd x y z
    have hzero : φ ⁅x, y⁆ - ⁅φ x, y⁆ - ⁅x, φ y⁆ = 0 := by rw [hd x y]; abel
    rw [lieCocycleSum_quadOmega_eq hBinv hφ x y z, hzero, map_zero, LinearMap.zero_apply]

/-- For a nondegenerate $\mathrm{ad}$-invariant bilinear form $B$ and a skew-symmetric
endomorphism $\varphi$ of $(L, B)$, `quadOmega B φ` is a Lie $2$-cocycle if and only if $\varphi$
is a Lie derivation (relative differential operator in the adjoint representation). -/
theorem isLieTwoCocycle_quadOmega_iff_isRelativeDiffOp {B : LinearMap.BilinForm R L}
    (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L) {φ : Module.End R L}
    (hφ : IsSkewSymmEnd B φ) :
    (quadOmega B φ).IsLieTwoCocycle ↔ IsRelativeDiffOp φ :=
  isLieTwoCocycle_quadOmega_iff_of_sep hBnd.1 hBinv hφ

/-- When $(2 : \mathbb{N})$ is regular on $R$, $B$ is nondegenerate and $\mathrm{ad}$-invariant,
and $d : L \simeq_R L$ is a skew-symmetric endomorphism of $(L, B)$, `quadOmega B d.toLinearMap`
is a symplectic structure on $L$ if and only if $d$ is a Lie derivation. -/
theorem isSymplecticStructure_quadOmega_iff_isRelativeDiffOp (h2 : IsSMulRegular R (2 : ℕ))
    {B : LinearMap.BilinForm R L} (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    {d : L ≃ₗ[R] L} (hd : IsSkewSymmEnd B d.toLinearMap) :
    IsSymplecticStructure (quadOmega B d.toLinearMap) ↔ IsRelativeDiffOp d.toLinearMap := by
  have halt : (quadOmega B d.toLinearMap).IsAlt :=
    (isSkewSymmEnd_iff_isAlt_quadOmega h2).mp hd
  have hnd : (quadOmega B d.toLinearMap).Nondegenerate := nondegenerate_compl_equiv hBnd d
  rw [isSymplecticStructure_iff, isLieTwoCocycle_quadOmega_iff_isRelativeDiffOp hBnd hBinv hd]
  exact ⟨fun h ↦ h.2.2, fun hc ↦ ⟨halt, hnd, hc⟩⟩

/-- Ring-level equivalence: when $(2 : \mathbb{N})$ is regular on $R$, $B$ is an
$\mathrm{ad}$-invariant bilinear form represented by a musical equivalence
$e_B : L \simeq_R L^*$, and each $d_i : L \simeq_R L$ is a skew-symmetric endomorphism of
$(L, B)$, $(d_1, d_2, d_3)$ is an $\varepsilon$-hyper differential operator on $L$ if and only if
$(\omega_1, \omega_2, \omega_3)$ with $\omega_i(x, y) = B(d_i(x), y)$ is an $\varepsilon$-hyper
symplectic structure. -/
theorem isHyperDiffOp_iff_isHyperSymplecticWith (h2 : IsSMulRegular R (2 : ℕ))
    {B : LinearMap.BilinForm R L} (hBinv : B.lieInvariant L)
    (eB : L ≃ₗ[R] Module.Dual R L) (heB : ∀ x y : L, eB x y = B x y)
    {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] L}
    (hd : ∀ i : ZMod 3, IsSkewSymmEnd B (d i).toLinearMap) :
    IsHyperDiffOp ε d ↔
      IsHyperSymplecticWith ε (fun i ↦ quadOmega B (d i).toLinearMap)
        (fun i ↦ (d i).trans eB) := by
  have hBsep : B.SeparatingLeft := fun x hx ↦ eB.injective <| LinearMap.ext fun y ↦ by
    rw [heB x y, hx y, map_zero, LinearMap.zero_apply]
  have he : ∀ (i : ZMod 3) (x y : L),
      ((d i).trans eB) x y = quadOmega B (d i).toLinearMap x y :=
    fun i x y ↦ heB (d i x) y
  have halt : ∀ i : ZMod 3, (quadOmega B (d i).toLinearMap).IsAlt :=
    fun i ↦ (isSkewSymmEnd_iff_isAlt_quadOmega h2).mp (hd i)
  have hnd : ∀ i : ZMod 3, (quadOmega B (d i).toLinearMap).Nondegenerate :=
    fun i ↦ nondegenerate_of_equiv_skew_bilin ((d i).trans eB) (he i)
      fun x y ↦ isSkewSymmEnd_iff.mp (hd i) x y
  have hnij : ∀ i : ZMod 3, nijOp (fun j ↦ (d j).trans eB) i = nijOp d i :=
    nijOp_trans_equiv d eB
  rw [isHyperDiffOp_iff, isHyperRDO_iff, isHyperSymplecticWith_iff, isHyperRDO_iff]
  constructor
  · rintro ⟨hε, hdrdo, hN⟩
    have hsymp : ∀ i : ZMod 3, IsSymplecticStructure (quadOmega B (d i).toLinearMap) := fun i ↦
      isSymplecticStructure_iff.mpr
        ⟨halt i, hnd i,
          (isLieTwoCocycle_quadOmega_iff_of_sep hBsep hBinv (hd i)).mpr (hdrdo i)⟩
    refine ⟨hsymp, he, hε, fun i ↦ ?_, fun i ↦ by rw [hnij i, hN i]⟩
    have hflat : ((d i).trans eB).toLinearMap = sympFlat (quadOmega B (d i).toLinearMap) :=
      LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ he i x y
    rw [hflat]
    exact (hsymp i).isRelativeDiffOp_sympFlat
  · rintro ⟨hsymp, _, hε, _, hN⟩
    refine ⟨hε, fun i ↦ (isLieTwoCocycle_quadOmega_iff_of_sep hBsep hBinv (hd i)).mp
      (isSymplecticStructure_iff.mp (hsymp i)).2.2, fun i ↦ ?_⟩
    have hNi := hN i
    rwa [hnij i] at hNi

/-- Ring-level equivalence for $B$-skew-adjoint equivalences on a symmetric $\mathrm{ad}$-invariant
form $(L, B)$. -/
theorem isHyperDiffOp_iff_isHyperSymplecticWith_of_isSkewAdjoint
    (h2 : IsSMulRegular R (2 : ℕ)) {B : LinearMap.BilinForm R L}
    (hBsymm : B.IsSymm) (hBinv : B.lieInvariant L)
    (eB : L ≃ₗ[R] Module.Dual R L) (heB : ∀ x y : L, eB x y = B x y)
    {ε : ZMod 3 → R} {d : ZMod 3 → L ≃ₗ[R] L}
    (hd : ∀ i : ZMod 3, B.IsSkewAdjoint (d i).toLinearMap) :
    IsHyperDiffOp ε d ↔
      IsHyperSymplecticWith ε (fun i ↦ quadOmega B (d i).toLinearMap)
        (fun i ↦ (d i).trans eB) :=
  isHyperDiffOp_iff_isHyperSymplecticWith h2 hBinv eB heB
    fun i ↦ (isSkewSymmEnd_iff_isSkewAdjoint hBsymm (d i).toLinearMap).mpr (hd i)

end HyperSymplecticEquivalenceRing

section HyperSymplecticEquivalenceFiniteDim

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Finite-dimensional characterization for invertible skew-symmetric endomorphisms
$d_i : L \simeq_K L$ of $(L, B)$ over a field of characteristic not $2$: $(d_1, d_2, d_3)$ is an
$\varepsilon$-hyper differential operator on $L$ if and only if $(\omega_1, \omega_2, \omega_3)$
with $\omega_i(x, y) = B(d_i(x), y)$ is an $\varepsilon$-hyper symplectic structure. -/
theorem isHyperDiffOp_iff_isHyperSymplectic (h2 : (2 : K) ≠ 0)
    {B : LinearMap.BilinForm K L} (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    {ε : ZMod 3 → K} {d : ZMod 3 → L ≃ₗ[K] L}
    (hd : ∀ i : ZMod 3, IsSkewSymmEnd B (d i).toLinearMap) :
    IsHyperDiffOp ε d ↔
      IsHyperSymplectic ε (fun i ↦ quadOmega B (d i).toLinearMap) :=
  (isHyperDiffOp_iff_isHyperSymplecticWith (two_regular_of_ne_zero h2) hBinv
    (B.toDual hBnd) (fun _ _ ↦ rfl) hd).trans
    (isHyperSymplectic_iff_with (fun i ↦ (d i).trans (B.toDual hBnd)) (fun _ _ _ ↦ rfl)).symm

/-- Finite-dimensional characterization for skew-symmetric endomorphisms $d_i \in \mathrm{End}_K(L)$
of $(L, B)$ (not assumed invertible upfront) over a field of characteristic not $2$:
$(d_1, d_2, d_3)$ is an $\varepsilon$-hyper differential operator on $L$ if and only if
$(\omega_1, \omega_2, \omega_3)$ with $\omega_i(x, y) = B(d_i(x), y)$ is an $\varepsilon$-hyper
symplectic structure. -/
theorem isHyperDiffOpEnd_iff_isHyperSymplectic (h2 : (2 : K) ≠ 0)
    {B : LinearMap.BilinForm K L} (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    {ε : ZMod 3 → K} {d : ZMod 3 → Module.End K L}
    (hd : ∀ i : ZMod 3, IsSkewSymmEnd B (d i)) :
    IsHyperDiffOpEnd ε d ↔
      IsHyperSymplectic ε (fun i ↦ quadOmega B (d i)) := by
  constructor
  · rintro ⟨e, he, hdiff⟩
    have hd_eq : d = fun i ↦ (e i).toLinearMap := funext fun i ↦ (he i).symm
    subst hd_eq
    exact (isHyperDiffOp_iff_isHyperSymplectic h2 hBnd hBinv hd).mp hdiff
  · intro hsymp
    have hinj : ∀ i : ZMod 3, Function.Injective (d i) := fun i x y hxy ↦ by
      have hnd := (isSymplecticStructure_iff.mp (hsymp.isSymplecticStructure i)).2.1
      have h0 : x - y = 0 := hnd.1 (x - y) fun z ↦ by
        rw [quadOmega_apply, map_sub, hxy, sub_self, map_zero, LinearMap.zero_apply]
      exact sub_eq_zero.mp h0
    let e : ZMod 3 → L ≃ₗ[K] L := fun i ↦
      LinearEquiv.ofBijective (d i) ⟨hinj i, LinearMap.injective_iff_surjective.mp (hinj i)⟩
    have he : ∀ i : ZMod 3, (e i).toLinearMap = d i := fun _ ↦ LinearMap.ext fun _ ↦ rfl
    have hd_e : ∀ i : ZMod 3, IsSkewSymmEnd B (e i).toLinearMap := fun i ↦ by
      rw [he i]; exact hd i
    have hsymp_e : IsHyperSymplectic ε (fun i ↦ quadOmega B (e i).toLinearMap) := by
      simpa only [he] using hsymp
    exact ⟨e, he, (isHyperDiffOp_iff_isHyperSymplectic h2 hBnd hBinv hd_e).mpr hsymp_e⟩

/-- Finite-dimensional characterization for invertible $B$-skew-adjoint endomorphisms on a
quadratic Lie algebra $(L, B)$ over a field of characteristic not $2$. -/
theorem isHyperDiffOp_iff_isHyperSymplectic_of_isSkewAdjoint (h2 : (2 : K) ≠ 0)
    {B : LinearMap.BilinForm K L} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (hBinv : B.lieInvariant L) {ε : ZMod 3 → K} {d : ZMod 3 → L ≃ₗ[K] L}
    (hd : ∀ i : ZMod 3, B.IsSkewAdjoint (d i).toLinearMap) :
    IsHyperDiffOp ε d ↔
      IsHyperSymplectic ε (fun i ↦ quadOmega B (d i).toLinearMap) :=
  isHyperDiffOp_iff_isHyperSymplectic h2 hBnd hBinv
    fun i ↦ (isSkewSymmEnd_iff_isSkewAdjoint hBsymm (d i).toLinearMap).mpr (hd i)

/-- Finite-dimensional characterization for $B$-skew-adjoint endomorphisms
$d_i \in \mathrm{End}_K(L)$ on a quadratic Lie algebra $(L, B)$ over a field of characteristic
not $2$. -/
theorem isHyperDiffOpEnd_iff_isHyperSymplectic_of_isSkewAdjoint (h2 : (2 : K) ≠ 0)
    {B : LinearMap.BilinForm K L} (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate)
    (hBinv : B.lieInvariant L) {ε : ZMod 3 → K} {d : ZMod 3 → Module.End K L}
    (hd : ∀ i : ZMod 3, B.IsSkewAdjoint (d i)) :
    IsHyperDiffOpEnd ε d ↔
      IsHyperSymplectic ε (fun i ↦ quadOmega B (d i)) :=
  isHyperDiffOpEnd_iff_isHyperSymplectic h2 hBnd hBinv
    fun i ↦ (isSkewSymmEnd_iff_isSkewAdjoint hBsymm (d i)).mpr (hd i)

end HyperSymplecticEquivalenceFiniteDim

/-! ### 4. Equivalence with Hyper-Kähler and Para-Hyper-Kähler Structures -/

section HyperKahlerCorollariesRing

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Let $(2 : \mathbb{N})$ be regular on $R$, $B$ be a nondegenerate $\mathrm{ad}$-invariant
bilinear form on $L$, and $d_1, d_2, d_3 : L \simeq_R L$ be skew-symmetric endomorphisms of
$(L, B)$. Then $(d_1, d_2, d_3)$ is a $(-1, -1, -1)$-hyper differential operator on $L$ if and
only if $(h, I_1, I_2, I_3)$ is a hyper-Kähler structure on $L$, where
$h(x, y) = B((d_3 \circ d_1^{-1} \circ d_2)(x), y)$ and $I_i = d_{i-1}^{-1} \circ d_{i+1}$. -/
theorem isHyperDiffOp_strict_iff_isHyperKahlerLieStructure (h2 : IsSMulRegular R (2 : ℕ))
    {B : LinearMap.BilinForm R L} (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    {d : ZMod 3 → L ≃ₗ[R] L} (hd : ∀ i : ZMod 3, IsSkewSymmEnd B (d i).toLinearMap) :
    IsHyperDiffOp (fun _ : ZMod 3 ↦ (-1 : R)) d ↔
      IsHyperKahlerLieStructure
        (quadOmega B ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) := by
  set hOp : Module.End R L := (d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap
  have hFlat_eq : hFlat (fun _ : ZMod 3 ↦ (-1 : R)) d = hOp := by
    simp only [hFlat_def, neg_mul, one_mul, neg_neg, one_smul, hOp]
  constructor
  · intro hdiff
    have hrdo := hdiff.isHyperRDO
    have hprod : (-1 : R) * -1 * -1 = -1 := by ring
    have hsymm : (quadOmega B hOp).IsSymm := ⟨fun x y ↦ by
      have hsw := hFlat_quadOmega_swap hrdo hd x y
      rwa [hFlat_eq, hprod, neg_neg, one_mul] at hsw⟩
    have hnd : (quadOmega B hOp).Nondegenerate := by
      have heq : hrdo.hFlatEquiv.toLinearMap = hOp := hrdo.toLinearMap_hFlatEquiv.trans hFlat_eq
      rw [quadOmega_def, ← heq]
      exact nondegenerate_compl_equiv hBnd hrdo.hFlatEquiv
    have hωi : ∀ i : ZMod 3, kahlerOmega (quadOmega B hOp) (nijOp d i) =
        quadOmega B (d i).toLinearMap := fun i ↦ by
      have hc := (hrdo.hFlat_comp_nijOp_eq i).1.trans (hrdo.hFlat_comp_nijOp_eq i).2
      simp only [neg_mul, one_mul, neg_neg, one_smul, hFlat_eq] at hc
      rw [kahlerOmega_quadOmega, hc]
    have hsymp : ∀ i : ZMod 3, IsSymplecticStructure (quadOmega B (d i).toLinearMap) := fun i ↦
      (isSymplecticStructure_quadOmega_iff_isRelativeDiffOp h2 hBnd hBinv (hd i)).mpr
        (hrdo.isRelativeDiffOp i)
    have hherm : ∀ i : ZMod 3, IsHermitianLieStructure (quadOmega B hOp) (nijOp d i) := fun i ↦ by
      refine isHermitianLieStructure_iff.mpr ⟨hsymm, hnd, hrdo.isComplexOp_nijOp rfl, fun x y ↦ ?_⟩
      have h1 : quadOmega B hOp (nijOp d i x) (nijOp d i y) =
          quadOmega B (d i).toLinearMap x (nijOp d i y) := by
        rw [← hωi i, kahlerOmega_apply]
      have hN2 : nijOp d i (nijOp d i y) = -y := by
        simpa only [neg_one_smul] using hrdo.nijOp_apply_apply i y
      have hskew := isSkewSymmEnd_iff.mp (hd i) x (nijOp d i y)
      rw [h1, quadOmega_apply, hskew, ← quadOmega_apply, ← hωi i, kahlerOmega_apply, hN2, map_neg,
        LinearMap.neg_apply, neg_neg, hsymm.eq y x]
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have hanti : nijOp d 1 ∘ₗ nijOp d 2 = -(nijOp d 2 ∘ₗ nijOp d 1) := by
      simpa only [neg_mul, one_mul, neg_neg, neg_one_smul] using
        (hrdo.nijOp_comp_nijOp_of_ne h21.symm).1
    have hN3 : nijOp d 3 = nijOp d 1 ∘ₗ nijOp d 2 := by
      have h12 := (hrdo.nijOp_comp_nijOp_of_ne h21.symm).2
      rw [show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) - 1 = 3 by decide] at h12
      simpa only [↓reduceIte, neg_mul, one_mul, neg_neg, one_smul] using h12.symm
    refine isHyperKahlerLieStructure_iff.mpr ⟨hherm 1, hherm 2, hN3, hanti, ?_, ?_, ?_⟩
    · rw [hωi 1]; exact hsymp 1
    · rw [hωi 2]; exact hsymp 2
    · rw [hωi 3]; exact hsymp 3
  · intro hhk
    obtain ⟨hh1, hh2, hI3, hanti, hs1, hs2, hs3⟩ := isHyperKahlerLieStructure_iff.mp hhk
    have h1sq := (isComplexOp_iff.mp (isHermitianLieStructure_iff.mp hh1).2.2.1).1
    have h2sq := (isComplexOp_iff.mp (isHermitianLieStructure_iff.mp hh2).2.2.1).1
    have h3sq : nijOp d 3 ∘ₗ nijOp d 3 = -LinearMap.id := by
      rw [hI3]
      exact comp_sq_neg_id (s := (-1 : R)) (by ring)
        (by simpa [neg_one_smul] using h1sq) (by simpa [neg_one_smul] using h2sq) hanti
    obtain ⟨eq1, eq2, eq3⟩ := sharp_comp_nijOp_diff (s := (-1 : R)) (by ring) d
      (by simpa [neg_one_smul] using h1sq) (by simpa [neg_one_smul] using h2sq) hI3 hanti
    simp only [neg_neg, one_smul] at eq1 eq2 eq3
    rw [kahlerOmega_quadOmega, eq1] at hs1
    rw [kahlerOmega_quadOmega, eq2] at hs2
    rw [kahlerOmega_quadOmega, eq3] at hs3
    rw [isHyperDiffOp_iff, isHyperRDO_iff]
    refine ⟨fun _ ↦ Or.inr rfl, fun i ↦ ?_, fun i ↦ ?_⟩
    · refine (isSymplecticStructure_quadOmega_iff_isRelativeDiffOp h2 hBnd hBinv (hd i)).mp ?_
      rcases zmod3_cases_diff i with rfl | rfl | rfl
      · exact hs1
      · exact hs2
      · exact hs3
    · rcases zmod3_cases_diff i with rfl | rfl | rfl
      · rw [h1sq, neg_one_smul]
      · rw [h2sq, neg_one_smul]
      · rw [h3sq, neg_one_smul]

/-- Let $(2 : \mathbb{N})$ be regular on $R$, $B$ be a nondegenerate $\mathrm{ad}$-invariant
bilinear form on $L$, and $d_1, d_2, d_3 : L \simeq_R L$ be skew-symmetric endomorphisms of
$(L, B)$. Then $(d_1, d_2, d_3)$ is a $(1, 1, -1)$-hyper differential operator on $L$ if and only
if $(h, I_1, I_2, I_3)$ is a para-hyper-Kähler structure on $L$, where
$h(x, y) = B(-(d_3 \circ d_1^{-1} \circ d_2)(x), y)$ and $I_i = d_{i-1}^{-1} \circ d_{i+1}$. -/
theorem isHyperDiffOp_stdPara_iff_isParaHyperKahlerLieStructure (h2 : IsSMulRegular R (2 : ℕ))
    {B : LinearMap.BilinForm R L} (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    {d : ZMod 3 → L ≃ₗ[R] L} (hd : ∀ i : ZMod 3, IsSkewSymmEnd B (d i).toLinearMap) :
    IsHyperDiffOp (stdParaEps R) d ↔
      IsParaHyperKahlerLieStructure
        (quadOmega B (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) := by
  set hOp : Module.End R L :=
    -((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)
  have hFlat_eq : hFlat (stdParaEps R) d = hOp := by
    simp only [hFlat_def, stdParaEps_three, stdParaEps_two, neg_one_mul, neg_one_smul, hOp]
  constructor
  · intro hdiff
    have hrdo := hdiff.isHyperRDO
    have hprod : stdParaEps R 1 * stdParaEps R 2 * stdParaEps R 3 = -1 := by
      rw [stdParaEps_one, stdParaEps_two, stdParaEps_three]; ring
    have hsymm : (quadOmega B hOp).IsSymm := ⟨fun x y ↦ by
      have hsw := hFlat_quadOmega_swap hrdo hd x y
      rwa [hFlat_eq, hprod, neg_neg, one_mul] at hsw⟩
    have hnd : (quadOmega B hOp).Nondegenerate := by
      have heq : hrdo.hFlatEquiv.toLinearMap = hOp := hrdo.toLinearMap_hFlatEquiv.trans hFlat_eq
      rw [quadOmega_def, ← heq]
      exact nondegenerate_compl_equiv hBnd hrdo.hFlatEquiv
    have hk1 : kahlerOmega (quadOmega B hOp) (nijOp d 1) = -quadOmega B (d 1).toLinearMap := by
      have hc := (hrdo.hFlat_comp_nijOp_eq 1).1.trans (hrdo.hFlat_comp_nijOp_eq 1).2
      rw [show (1 : ZMod 3) - 1 = 3 by decide, stdParaEps_one, stdParaEps_three, mul_neg_one,
        neg_one_smul, hFlat_eq] at hc
      rw [kahlerOmega_quadOmega, hc, quadOmega_neg]
    have hk2 : kahlerOmega (quadOmega B hOp) (nijOp d 2) = quadOmega B (d 2).toLinearMap := by
      have hc := (hrdo.hFlat_comp_nijOp_eq 2).1.trans (hrdo.hFlat_comp_nijOp_eq 2).2
      rw [show (2 : ZMod 3) - 1 = 1 by decide, stdParaEps_two, stdParaEps_one, mul_one, one_smul,
        hFlat_eq] at hc
      rw [kahlerOmega_quadOmega, hc]
    have hk3 : kahlerOmega (quadOmega B hOp) (nijOp d 3) = -quadOmega B (d 3).toLinearMap := by
      have hc := (hrdo.hFlat_comp_nijOp_eq 3).1.trans (hrdo.hFlat_comp_nijOp_eq 3).2
      rw [show (3 : ZMod 3) - 1 = 2 by decide, stdParaEps_three, stdParaEps_two, neg_one_mul,
        neg_one_smul, hFlat_eq] at hc
      rw [kahlerOmega_quadOmega, hc, quadOmega_neg]
    have hsymp : ∀ i : ZMod 3, IsSymplecticStructure (quadOmega B (d i).toLinearMap) := fun i ↦
      (isSymplecticStructure_quadOmega_iff_isRelativeDiffOp h2 hBnd hBinv (hd i)).mpr
        (hrdo.isRelativeDiffOp i)
    have hp1 : IsParaHermitianLieStructure (quadOmega B hOp) (nijOp d 1) := by
      refine isParaHermitianLieStructure_iff.mpr
        ⟨hsymm, hnd, hrdo.isParaComplexOp_nijOp stdParaEps_one, fun x y ↦ ?_⟩
      have h1 : quadOmega B hOp (nijOp d 1 x) (nijOp d 1 y) =
          -quadOmega B (d 1).toLinearMap x (nijOp d 1 y) := by
        rw [← LinearMap.neg_apply, ← LinearMap.neg_apply, ← hk1, kahlerOmega_apply]
      have hN2 : nijOp d 1 (nijOp d 1 y) = y := by
        simpa only [stdParaEps_one, one_smul] using hrdo.nijOp_apply_apply 1 y
      have hskew := isSkewSymmEnd_iff.mp (hd 1) x (nijOp d 1 y)
      have hback : quadOmega B (d 1).toLinearMap (nijOp d 1 y) x =
          -quadOmega B hOp (nijOp d 1 (nijOp d 1 y)) x := by
        have hkx := congrArg (fun f : Module.Dual R L ↦ f x)
          (congrArg (fun ω : LinearMap.BilinForm R L ↦ ω (nijOp d 1 y)) hk1)
        simp only [kahlerOmega_apply, LinearMap.neg_apply] at hkx
        exact neg_eq_iff_eq_neg.mp hkx.symm
      rw [h1, quadOmega_apply, hskew, neg_neg, ← quadOmega_apply, hback, hN2, hsymm.eq y x]
    have hp2 : IsParaHermitianLieStructure (quadOmega B hOp) (nijOp d 2) := by
      refine isParaHermitianLieStructure_iff.mpr
        ⟨hsymm, hnd, hrdo.isParaComplexOp_nijOp stdParaEps_two, fun x y ↦ ?_⟩
      have h1 : quadOmega B hOp (nijOp d 2 x) (nijOp d 2 y) =
          quadOmega B (d 2).toLinearMap x (nijOp d 2 y) := by
        rw [← hk2, kahlerOmega_apply]
      have hN2 : nijOp d 2 (nijOp d 2 y) = y := by
        simpa only [stdParaEps_two, one_smul] using hrdo.nijOp_apply_apply 2 y
      have hskew := isSkewSymmEnd_iff.mp (hd 2) x (nijOp d 2 y)
      rw [h1, quadOmega_apply, hskew, ← quadOmega_apply, ← hk2, kahlerOmega_apply, hN2,
        hsymm.eq y x]
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    have hanti : nijOp d 1 ∘ₗ nijOp d 2 = -(nijOp d 2 ∘ₗ nijOp d 1) := by
      have h12 := (hrdo.nijOp_comp_nijOp_of_ne h21.symm).1
      rwa [hprod, neg_one_smul] at h12
    have hN3 : nijOp d 3 = nijOp d 1 ∘ₗ nijOp d 2 := by
      have h12 := (hrdo.nijOp_comp_nijOp_of_ne h21.symm).2
      rw [show (1 : ZMod 3) + 1 = 2 by decide, show (1 : ZMod 3) - 1 = 3 by decide] at h12
      simpa only [↓reduceIte, stdParaEps_one, stdParaEps_two, mul_one, one_smul] using h12.symm
    refine isParaHyperKahlerLieStructure_iff.mpr ⟨hp1, hp2, hN3, hanti, ?_, ?_, ?_⟩
    · rw [hk1]; exact (hsymp 1).neg
    · rw [hk2]; exact hsymp 2
    · rw [hk3]; exact (hsymp 3).neg
  · intro hphk
    obtain ⟨hp1, hp2, hI3, hanti, hs1, hs2, hs3⟩ := isParaHyperKahlerLieStructure_iff.mp hphk
    have h1sq := (isParaComplexOp_iff.mp (isParaHermitianLieStructure_iff.mp hp1).2.2.1).1
    have h2sq := (isParaComplexOp_iff.mp (isParaHermitianLieStructure_iff.mp hp2).2.2.1).1
    have h3sq : nijOp d 3 ∘ₗ nijOp d 3 = -LinearMap.id := by
      rw [hI3]
      exact comp_sq_neg_id (s := (1 : R)) (by ring)
        (by simpa [one_smul] using h1sq) (by simpa [one_smul] using h2sq) hanti
    obtain ⟨eq1, eq2, eq3⟩ := sharp_comp_nijOp_diff (s := (1 : R)) (by ring) d
      (by simpa [one_smul] using h1sq) (by simpa [one_smul] using h2sq) hI3 hanti
    simp only [neg_one_smul] at eq1 eq2 eq3
    rw [kahlerOmega_quadOmega, eq1, quadOmega_neg, isSymplecticStructure_neg_iff] at hs1
    rw [kahlerOmega_quadOmega, eq2] at hs2
    rw [kahlerOmega_quadOmega, eq3, quadOmega_neg, isSymplecticStructure_neg_iff] at hs3
    rw [isHyperDiffOp_iff, isHyperRDO_iff]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · rcases zmod3_cases_diff i with rfl | rfl | rfl
      · left; exact stdParaEps_one
      · left; exact stdParaEps_two
      · right; exact stdParaEps_three
    · refine (isSymplecticStructure_quadOmega_iff_isRelativeDiffOp h2 hBnd hBinv (hd i)).mp ?_
      rcases zmod3_cases_diff i with rfl | rfl | rfl
      · exact hs1
      · exact hs2
      · exact hs3
    · rcases zmod3_cases_diff i with rfl | rfl | rfl
      · rw [h1sq, stdParaEps_one, one_smul]
      · rw [h2sq, stdParaEps_two, one_smul]
      · rw [h3sq, stdParaEps_three, neg_one_smul]

/-- Hyper-Kähler characterization for $B$-skew-adjoint equivalences on a quadratic Lie algebra
$(L, B)$ over a commutative ring with $(2 : \mathbb{N})$ regular. -/
theorem isHyperDiffOp_strict_iff_isHyperKahlerLieStructure_of_isSkewAdjoint
    (h2 : IsSMulRegular R (2 : ℕ)) {B : LinearMap.BilinForm R L}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    {d : ZMod 3 → L ≃ₗ[R] L} (hd : ∀ i : ZMod 3, B.IsSkewAdjoint (d i).toLinearMap) :
    IsHyperDiffOp (fun _ : ZMod 3 ↦ (-1 : R)) d ↔
      IsHyperKahlerLieStructure
        (quadOmega B ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) :=
  isHyperDiffOp_strict_iff_isHyperKahlerLieStructure h2 hBnd hBinv
    fun i ↦ (isSkewSymmEnd_iff_isSkewAdjoint hBsymm (d i).toLinearMap).mpr (hd i)

/-- Para-hyper-Kähler characterization for $B$-skew-adjoint equivalences on a quadratic Lie
algebra $(L, B)$ over a commutative ring with $(2 : \mathbb{N})$ regular. -/
theorem isHyperDiffOp_stdPara_iff_isParaHyperKahlerLieStructure_of_isSkewAdjoint
    (h2 : IsSMulRegular R (2 : ℕ)) {B : LinearMap.BilinForm R L}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    {d : ZMod 3 → L ≃ₗ[R] L} (hd : ∀ i : ZMod 3, B.IsSkewAdjoint (d i).toLinearMap) :
    IsHyperDiffOp (stdParaEps R) d ↔
      IsParaHyperKahlerLieStructure
        (quadOmega B (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) :=
  isHyperDiffOp_stdPara_iff_isParaHyperKahlerLieStructure h2 hBnd hBinv
    fun i ↦ (isSkewSymmEnd_iff_isSkewAdjoint hBsymm (d i).toLinearMap).mpr (hd i)

end HyperKahlerCorollariesRing

section HyperKahlerCorollariesField

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Over a field $K$ of characteristic not $2$, $(d_1, d_2, d_3)$ is a $(-1, -1, -1)$-hyper
differential operator of skew-symmetric endomorphisms on $(L, B)$ if and only if
$(h, N_1, N_2, N_3)$ with $h(x, y) = B((d_3 \circ d_1^{-1} \circ d_2)(x), y)$ is a hyper-Kähler
structure on $L$. -/
theorem isHyperDiffOp_strict_iff_isHyperKahlerLieStructure_field (h2 : (2 : K) ≠ 0)
    {B : LinearMap.BilinForm K L} (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    {d : ZMod 3 → L ≃ₗ[K] L} (hd : ∀ i : ZMod 3, IsSkewSymmEnd B (d i).toLinearMap) :
    IsHyperDiffOp (fun _ : ZMod 3 ↦ (-1 : K)) d ↔
      IsHyperKahlerLieStructure
        (quadOmega B ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) :=
  isHyperDiffOp_strict_iff_isHyperKahlerLieStructure (two_regular_of_ne_zero h2) hBnd hBinv hd

/-- Over a field $K$ of characteristic not $2$, $(d_1, d_2, d_3)$ is a $(1, 1, -1)$-hyper
differential operator of skew-symmetric endomorphisms on $(L, B)$ if and only if
$(h, N_1, N_2, N_3)$ with $h(x, y) = B(-(d_3 \circ d_1^{-1} \circ d_2)(x), y)$ is a
para-hyper-Kähler structure on $L$. -/
theorem isHyperDiffOp_stdPara_iff_isParaHyperKahlerLieStructure_field (h2 : (2 : K) ≠ 0)
    {B : LinearMap.BilinForm K L} (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    {d : ZMod 3 → L ≃ₗ[K] L} (hd : ∀ i : ZMod 3, IsSkewSymmEnd B (d i).toLinearMap) :
    IsHyperDiffOp (stdParaEps K) d ↔
      IsParaHyperKahlerLieStructure
        (quadOmega B (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) :=
  isHyperDiffOp_stdPara_iff_isParaHyperKahlerLieStructure (two_regular_of_ne_zero h2) hBnd hBinv hd

/-- Over a field $K$ of characteristic not $2$, $(d_1, d_2, d_3)$ is a $(-1, -1, -1)$-hyper
differential operator of $B$-skew-adjoint equivalences on a quadratic Lie algebra $(L, B)$ if and
only if $(h, N_1, N_2, N_3)$ is a hyper-Kähler structure on $L$. -/
theorem isHyperDiffOp_strict_iff_isHyperKahlerLieStructure_of_isSkewAdjoint_field
    (h2 : (2 : K) ≠ 0) {B : LinearMap.BilinForm K L}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    {d : ZMod 3 → L ≃ₗ[K] L} (hd : ∀ i : ZMod 3, B.IsSkewAdjoint (d i).toLinearMap) :
    IsHyperDiffOp (fun _ : ZMod 3 ↦ (-1 : K)) d ↔
      IsHyperKahlerLieStructure
        (quadOmega B ((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) :=
  isHyperDiffOp_strict_iff_isHyperKahlerLieStructure_of_isSkewAdjoint
    (two_regular_of_ne_zero h2) hBsymm hBnd hBinv hd

/-- Over a field $K$ of characteristic not $2$, $(d_1, d_2, d_3)$ is a $(1, 1, -1)$-hyper
differential operator of $B$-skew-adjoint equivalences on a quadratic Lie algebra $(L, B)$ if and
only if $(h, N_1, N_2, N_3)$ is a para-hyper-Kähler structure on $L$. -/
theorem isHyperDiffOp_stdPara_iff_isParaHyperKahlerLieStructure_of_isSkewAdjoint_field
    (h2 : (2 : K) ≠ 0) {B : LinearMap.BilinForm K L}
    (hBsymm : B.IsSymm) (hBnd : B.Nondegenerate) (hBinv : B.lieInvariant L)
    {d : ZMod 3 → L ≃ₗ[K] L} (hd : ∀ i : ZMod 3, B.IsSkewAdjoint (d i).toLinearMap) :
    IsHyperDiffOp (stdParaEps K) d ↔
      IsParaHyperKahlerLieStructure
        (quadOmega B (-((d 3).toLinearMap ∘ₗ (d 1).symm.toLinearMap ∘ₗ (d 2).toLinearMap)))
        (nijOp d 1) (nijOp d 2) (nijOp d 3) :=
  isHyperDiffOp_stdPara_iff_isParaHyperKahlerLieStructure_of_isSkewAdjoint
    (two_regular_of_ne_zero h2) hBsymm hBnd hBinv hd

end HyperKahlerCorollariesField

end Papers.arxiv_2604_18927
