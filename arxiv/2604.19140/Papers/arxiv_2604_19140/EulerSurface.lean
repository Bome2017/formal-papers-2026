module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alen Andrašek, Matija Kazalicki, Domagoj
   Vlah, "Quartic Rational Diophantine Quadruples and the Euler Surface", arXiv:2604.19140v1,
   https://arxiv.org/abs/2604.19140v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_19140.Defs

/-!
# Special Quartic Locus and the Rational Map from the Euler Surface

Specialization of the quartic Diophantine compatibility equations to the special locus $v = 0$,
$r u = t w$ (Propositions 2.1 and 2.2), projective coordinate specialization and equivalence with
the Euler surface $\mathcal{E} : X^4 + Y^4 = Z^4 + W^4$ (Proposition 2.3), and the projective
rational map from $\mathcal{E}(\mathbb{Q})$ to quartic rational Diophantine quadruples with its
exact Zariski-open nondegeneracy criterion (Proposition 1.3).

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- **Special locus $v = 0$, $r u = t w$ (Propositions 2.1 and 2.2)**:
  - `DiophantineTuple.quarticReduction_third_field_iff`,
    `DiophantineTuple.quarticReduction_third_iff`,
    `DiophantineTuple.quarticReduction_second_sub_ring`,
    `DiophantineTuple.quarticReduction_second_sub`,
    `DiophantineTuple.quarticReduction_second_eq_zero_iff`,
    `DiophantineTuple.quarticReduction_second_field_iff_of_ne_diagonal`,
    `DiophantineTuple.quarticReduction_second_iff_of_ne_diagonal`.
  - `DiophantineTuple.quarticAutoSquare_special_field`,
    `DiophantineTuple.quarticAutoSquare_special`.
- **Euler surface specialization and compatibility equivalence (Proposition 2.3)**:
  - `DiophantineTuple.eulerSpecKappa`, `DiophantineTuple.eulerSpecU`,
    `DiophantineTuple.eulerSpecW`, `DiophantineTuple.eulerSpecR`,
    `DiophantineTuple.eulerSpecS`, `DiophantineTuple.eulerSpecT`.
  - `DiophantineTuple.mem_eulerSurface_iff_specialQuartic`,
    `DiophantineTuple.eulerSpec_relations`,
    `DiophantineTuple.eulerSpec_compatibility_of_mem`,
    `DiophantineTuple.eulerSpec_compatibility_iff`,
    `DiophantineTuple.mem_eulerSurface_iff_eulerSpec_compatibility`.
- **Rational map from the Euler surface to quartic Diophantine quadruples (Proposition 1.3)**:
  - `DiophantineTuple.eulerMapA`, `DiophantineTuple.eulerMapB`,
    `DiophantineTuple.eulerMapC`, `DiophantineTuple.eulerMapD`,
    `DiophantineTuple.eulerMapQuadruple`.
  - `DiophantineTuple.eulerMapCoord_pairwise_identities`,
    `DiophantineTuple.eulerMapCoord_pairwise_distinct_nonzero_iff`,
    `DiophantineTuple.isPowerDiophantineTuple_eulerMapCoord`.
  - `DiophantineTuple.eulerMap_ab_add_one`, `DiophantineTuple.eulerMap_ac_add_one`,
    `DiophantineTuple.eulerMap_ad_add_one`, `DiophantineTuple.eulerMap_bc_add_one`,
    `DiophantineTuple.eulerMap_bd_add_one`, `DiophantineTuple.eulerMap_cd_add_one`,
    `DiophantineTuple.eulerMap_pairwise_identities`,
    `DiophantineTuple.eulerMap_pairwise_distinct_nonzero_iff`,
    `DiophantineTuple.isPowerDiophantineTuple_eulerMapQuadruple_iff`,
    `DiophantineTuple.isPowerDiophantineTuple_eulerMapQuadruple`.
  - `DiophantineTuple.eulerClassicalPoint`,
    `DiophantineTuple.isPowerDiophantineTuple_eulerClassicalPoint`.

## Source correspondence

- Andrašek, Kazalicki, and Vlah, *Quartic Rational Diophantine Quadruples and the Euler Surface*
  (`arXiv:2604.19140v1`, `main.tex`):
  - Section 1, Proposition 1.3 (`\label{prop:euler-to-quadruple}`, `\label{eq:euler-map}`,
    `\label{eq:nondeg-euler}`, lines 104–132 and proof lines 416–456):
    `eulerMapA`, `eulerMapB`, `eulerMapC`, `eulerMapD`, `eulerMapQuadruple`,
    `eulerMapCoord_pairwise_identities`, `eulerMapCoord_pairwise_distinct_nonzero_iff`,
    `isPowerDiophantineTuple_eulerMapCoord`, `eulerMap_pairwise_identities`,
    `eulerMap_pairwise_distinct_nonzero_iff`, `isPowerDiophantineTuple_eulerMapQuadruple_iff`,
    `isPowerDiophantineTuple_eulerMapQuadruple`, `eulerClassicalPoint`,
    `isPowerDiophantineTuple_eulerClassicalPoint`.
  - Section 2, Propositions 2.1, 2.2, and 2.3 (`\label{prop:quartic-reduction}`,
    `\label{eq:special-quartic}`, `\label{eq:diagonal-or-quartic}`,
    `\label{prop:auto-square-special}`, `\label{prop:euler-specialization}`,
    `\label{eq:k-u-w-from-euler}`, lines 295–413):
    `quarticReduction_third_iff`, `quarticReduction_second_sub`,
    `quarticReduction_second_eq_zero_iff`, `quarticReduction_second_iff_of_ne_diagonal`,
    `quarticAutoSquare_special`, `eulerSpecKappa`, `eulerSpecU`, `eulerSpecW`, `eulerSpecR`,
    `eulerSpecS`, `eulerSpecT`, `mem_eulerSurface_iff_specialQuartic`, `eulerSpec_relations`,
    `eulerSpec_compatibility_of_mem`, `eulerSpec_compatibility_iff`,
    `mem_eulerSurface_iff_eulerSpec_compatibility`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2604_19140.DiophantineTuple

/-! ### Part 1: Special locus $v = 0$, $r u = t w$ and Euler surface specialization -/

section SpecialQuarticLocus

private lemma specialQuartic_factor_eq_zero_iff {K : Type*} [Field K] {κ : K} (hκ : κ ≠ 0)
    (u w : K) :
    κ ^ 4 * (u ^ 4 + w ^ 4) - (κ ^ 4 + 1) = 0 ↔ u ^ 4 + w ^ 4 = 1 + 1 / κ ^ 4 := by
  have hκ4 : κ ^ 4 ≠ 0 := pow_ne_zero 4 hκ
  rw [sub_eq_zero, one_add_div hκ4, eq_div_iff hκ4]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

private lemma quarticReduction_third_sub_ring {R : Type*} [CommRing R] (κ u w : R) :
    ((κ * w) ^ 4 - 1) * (w ^ 4 - 1) - ((κ * u * w) ^ 4 - 1) * ((0 : R) ^ 4 - 1) =
      w ^ 4 * (κ ^ 4 * (u ^ 4 + w ^ 4) - (κ ^ 4 + 1)) := by
  ring

/-- Over any field `K`, for `κ ≠ 0` and `w ≠ 0`, setting `r = κ w`, `s = κ u w`, and `v = 0` makes
the third quartic compatibility equation `(r^4 - 1)(w^4 - 1) = (s^4 - 1)(v^4 - 1)` equivalent to
`u^4 + w^4 = 1 + 1 / κ^4`. -/
theorem quarticReduction_third_field_iff {K : Type*} [Field K] {κ w : K} (hκ : κ ≠ 0) (hw : w ≠ 0)
    (u : K) :
    ((κ * w) ^ 4 - 1) * (w ^ 4 - 1) = ((κ * u * w) ^ 4 - 1) * ((0 : K) ^ 4 - 1) ↔
      u ^ 4 + w ^ 4 = 1 + 1 / κ ^ 4 := by
  rw [← sub_eq_zero, quarticReduction_third_sub_ring, mul_eq_zero,
    or_iff_right (pow_ne_zero 4 hw), specialQuartic_factor_eq_zero_iff hκ]

/-- Over any commutative ring `R`, substituting `r = κ w` and `t = κ u` into the difference of the
two sides of the second quartic compatibility equation yields the factorization
`(w^4 - u^4) (κ^4 (u^4 + w^4) - (κ^4 + 1))`. -/
theorem quarticReduction_second_sub_ring {R : Type*} [CommRing R] (κ u w : R) :
    ((κ * w) ^ 4 - 1) * (w ^ 4 - 1) - ((κ * u) ^ 4 - 1) * (u ^ 4 - 1) =
      (w ^ 4 - u ^ 4) * (κ ^ 4 * (u ^ 4 + w ^ 4) - (κ ^ 4 + 1)) := by
  ring

/-- Over any field `K`, for `κ ≠ 0` and `u^4 ≠ w^4`, substituting `r = κ w` and `t = κ u` makes the
second quartic compatibility equation `(r^4 - 1)(w^4 - 1) = (t^4 - 1)(u^4 - 1)` equivalent to
`u^4 + w^4 = 1 + 1 / κ^4`. -/
theorem quarticReduction_second_field_iff_of_ne_diagonal {K : Type*} [Field K] {κ u w : K}
    (hκ : κ ≠ 0) (hdiag : u ^ 4 ≠ w ^ 4) :
    ((κ * w) ^ 4 - 1) * (w ^ 4 - 1) = ((κ * u) ^ 4 - 1) * (u ^ 4 - 1) ↔
      u ^ 4 + w ^ 4 = 1 + 1 / κ ^ 4 := by
  have hw_ne : w ^ 4 - u ^ 4 ≠ 0 := sub_ne_zero.mpr hdiag.symm
  rw [← sub_eq_zero, quarticReduction_second_sub_ring, mul_eq_zero, or_iff_right hw_ne,
    specialQuartic_factor_eq_zero_iff hκ]

/-- For `κ, u, w ∈ ℚˣ` with `r = κ w`, `s = κ u w`, and `v = 0`, the third quartic compatibility
condition `(r^4 - 1)(w^4 - 1) = (s^4 - 1)(v^4 - 1)` is equivalent to `u^4 + w^4 = 1 + 1 / κ^4`. -/
theorem quarticReduction_third_iff (κ u w : ℚˣ) :
    (((κ * w : ℚ) ^ 4 - 1) * ((w : ℚ) ^ 4 - 1) =
        ((κ * u * w : ℚ) ^ 4 - 1) * ((0 : ℚ) ^ 4 - 1)) ↔
      (u : ℚ) ^ 4 + (w : ℚ) ^ 4 = 1 + 1 / (κ : ℚ) ^ 4 :=
  quarticReduction_third_field_iff κ.ne_zero w.ne_zero (u : ℚ)

/-- For `κ, u, w ∈ ℚˣ` with `r = κ w` and `t = κ u`, the difference between the left- and right-hand
sides of the second quartic compatibility condition factors as
`(w^4 - u^4) (κ^4 (u^4 + w^4) - (κ^4 + 1))`. -/
theorem quarticReduction_second_sub (κ u w : ℚˣ) :
    (((κ * w : ℚ) ^ 4 - 1) * ((w : ℚ) ^ 4 - 1) -
        (((κ * u : ℚ) ^ 4 - 1) * ((u : ℚ) ^ 4 - 1))) =
      ((w : ℚ) ^ 4 - (u : ℚ) ^ 4) *
        ((κ : ℚ) ^ 4 * ((u : ℚ) ^ 4 + (w : ℚ) ^ 4) - ((κ : ℚ) ^ 4 + 1)) :=
  quarticReduction_second_sub_ring (κ : ℚ) (u : ℚ) (w : ℚ)

/-- For `κ, u, w ∈ ℚˣ` with `r = κ w` and `t = κ u`, the second quartic compatibility equation holds
if and only if `(w^4 - u^4) (κ^4 (u^4 + w^4) - (κ^4 + 1)) = 0`. -/
theorem quarticReduction_second_eq_zero_iff (κ u w : ℚˣ) :
    (((κ * w : ℚ) ^ 4 - 1) * ((w : ℚ) ^ 4 - 1) =
        ((κ * u : ℚ) ^ 4 - 1) * ((u : ℚ) ^ 4 - 1)) ↔
      ((w : ℚ) ^ 4 - (u : ℚ) ^ 4) *
        ((κ : ℚ) ^ 4 * ((u : ℚ) ^ 4 + (w : ℚ) ^ 4) - ((κ : ℚ) ^ 4 + 1)) = 0 := by
  rw [← sub_eq_zero, quarticReduction_second_sub]

/-- Away from the diagonal locus `u^4 = w^4`, for `κ, u, w ∈ ℚˣ` with `r = κ w` and `t = κ u`, the
second quartic compatibility condition is equivalent to `u^4 + w^4 = 1 + 1 / κ^4`. -/
theorem quarticReduction_second_iff_of_ne_diagonal (κ u w : ℚˣ)
    (hdiag : (u : ℚ) ^ 4 ≠ (w : ℚ) ^ 4) :
    (((κ * w : ℚ) ^ 4 - 1) * ((w : ℚ) ^ 4 - 1) =
        ((κ * u : ℚ) ^ 4 - 1) * ((u : ℚ) ^ 4 - 1)) ↔
      (u : ℚ) ^ 4 + (w : ℚ) ^ 4 = 1 + 1 / (κ : ℚ) ^ 4 :=
  quarticReduction_second_field_iff_of_ne_diagonal κ.ne_zero hdiag

/-- Over any field `K`, if `κ ≠ 0` and `u^4 + w^4 = 1 + 1 / κ^4`, then for `r = κ w` and `v = 0` one
has `(r^4 - 1)(u^4 - 1)(v^4 - 1) = ((r^4 - 1) / κ^2)^2`. -/
theorem quarticAutoSquare_special_field {K : Type*} [Field K] {κ u w : K} (hκ : κ ≠ 0)
    (h : u ^ 4 + w ^ 4 = 1 + 1 / κ ^ 4) :
    ((κ * w) ^ 4 - 1) * (u ^ 4 - 1) * ((0 : K) ^ 4 - 1) = (((κ * w) ^ 4 - 1) / κ ^ 2) ^ 2 := by
  have hfac : κ ^ 4 * (u ^ 4 + w ^ 4) - (κ ^ 4 + 1) = 0 :=
    (specialQuartic_factor_eq_zero_iff hκ u w).mpr h
  have hu : κ ^ 4 * (u ^ 4 - 1) = -((κ * w) ^ 4 - 1) := by
    linear_combination hfac
  have hκ4 : κ ^ 4 ≠ 0 := pow_ne_zero 4 hκ
  rw [div_pow, show (κ ^ 2) ^ 2 = κ ^ 4 by ring, eq_div_iff hκ4]
  linear_combination -(((κ * w) ^ 4 - 1) * hu)

/-- Automatic square identity on the special quartic locus: for `κ, u, w ∈ ℚˣ` satisfying
`u^4 + w^4 = 1 + 1 / κ^4`, setting `r = κ w` and `v = 0` yields
`(r^4 - 1)(u^4 - 1)(v^4 - 1) = ((r^4 - 1) / κ^2)^2`. -/
theorem quarticAutoSquare_special (κ u w : ℚˣ)
    (h : (u : ℚ) ^ 4 + (w : ℚ) ^ 4 = 1 + 1 / (κ : ℚ) ^ 4) :
    (((κ * w : ℚ) ^ 4 - 1) * ((u : ℚ) ^ 4 - 1) * ((0 : ℚ) ^ 4 - 1)) =
      (((κ * w : ℚ) ^ 4 - 1) / (κ : ℚ) ^ 2) ^ 2 :=
  quarticAutoSquare_special_field κ.ne_zero h

end SpecialQuarticLocus

section EulerSpecialization

variable {K : Type*} [Field K]

/-- Coordinate ratio `κ = W / Z` associated to a point `p ∈ ℙ K (Fin 4 → K)`. -/
noncomputable def eulerSpecKappa (p : ℙ K (Fin 4 → K)) : K :=
  projRatio 3 2 p

/-- Definitional unfolding of `DiophantineTuple.eulerSpecKappa`. -/
theorem eulerSpecKappa_def (p : ℙ K (Fin 4 → K)) :
    eulerSpecKappa p = projRatio 3 2 p := by rfl

@[simp, grind =]
theorem eulerSpecKappa_mk (v : Fin 4 → K) (hv : v ≠ 0) :
    eulerSpecKappa (Projectivization.mk K v hv) = v 3 / v 2 :=
  projRatio_mk 3 2 v hv

/-- Coordinate ratio `u = X / W` associated to a point `p ∈ ℙ K (Fin 4 → K)`. -/
noncomputable def eulerSpecU (p : ℙ K (Fin 4 → K)) : K :=
  projRatio 0 3 p

/-- Definitional unfolding of `DiophantineTuple.eulerSpecU`. -/
theorem eulerSpecU_def (p : ℙ K (Fin 4 → K)) : eulerSpecU p = projRatio 0 3 p := by rfl

@[simp, grind =]
theorem eulerSpecU_mk (v : Fin 4 → K) (hv : v ≠ 0) :
    eulerSpecU (Projectivization.mk K v hv) = v 0 / v 3 :=
  projRatio_mk 0 3 v hv

/-- Coordinate ratio `w = Y / W` associated to a point `p ∈ ℙ K (Fin 4 → K)`. -/
noncomputable def eulerSpecW (p : ℙ K (Fin 4 → K)) : K :=
  projRatio 1 3 p

/-- Definitional unfolding of `DiophantineTuple.eulerSpecW`. -/
theorem eulerSpecW_def (p : ℙ K (Fin 4 → K)) : eulerSpecW p = projRatio 1 3 p := by rfl

@[simp, grind =]
theorem eulerSpecW_mk (v : Fin 4 → K) (hv : v ≠ 0) :
    eulerSpecW (Projectivization.mk K v hv) = v 1 / v 3 :=
  projRatio_mk 1 3 v hv

/-- Coordinate ratio `r = Y / Z` associated to a point `p ∈ ℙ K (Fin 4 → K)`. -/
noncomputable def eulerSpecR (p : ℙ K (Fin 4 → K)) : K :=
  projRatio 1 2 p

/-- Definitional unfolding of `DiophantineTuple.eulerSpecR`. -/
theorem eulerSpecR_def (p : ℙ K (Fin 4 → K)) : eulerSpecR p = projRatio 1 2 p := by rfl

@[simp, grind =]
theorem eulerSpecR_mk (v : Fin 4 → K) (hv : v ≠ 0) :
    eulerSpecR (Projectivization.mk K v hv) = v 1 / v 2 :=
  projRatio_mk 1 2 v hv

/-- Degree-zero rational invariant `s = (X / W) * (Y / Z) = (X Y) / (Z W)` associated to a point
`p ∈ ℙ K (Fin 4 → K)`. -/
noncomputable def eulerSpecS (p : ℙ K (Fin 4 → K)) : K :=
  projRatio 0 3 p * projRatio 1 2 p

/-- Definitional unfolding of `DiophantineTuple.eulerSpecS`. -/
theorem eulerSpecS_def (p : ℙ K (Fin 4 → K)) :
    eulerSpecS p = projRatio 0 3 p * projRatio 1 2 p := by rfl

@[simp, grind =]
theorem eulerSpecS_mk (v : Fin 4 → K) (hv : v ≠ 0) :
    eulerSpecS (Projectivization.mk K v hv) = (v 0 * v 1) / (v 2 * v 3) := by
  rw [eulerSpecS_def, projRatio_mk, projRatio_mk, div_mul_div_comm, mul_comm (v 3) (v 2)]

/-- Coordinate ratio `t = X / Z` associated to a point `p ∈ ℙ K (Fin 4 → K)`. -/
noncomputable def eulerSpecT (p : ℙ K (Fin 4 → K)) : K :=
  projRatio 0 2 p

/-- Definitional unfolding of `DiophantineTuple.eulerSpecT`. -/
theorem eulerSpecT_def (p : ℙ K (Fin 4 → K)) : eulerSpecT p = projRatio 0 2 p := by rfl

@[simp, grind =]
theorem eulerSpecT_mk (v : Fin 4 → K) (hv : v ≠ 0) :
    eulerSpecT (Projectivization.mk K v hv) = v 0 / v 2 :=
  projRatio_mk 0 2 v hv

/-- On the Zariski-open locus `IsZWNonzero p` (`Z * W ≠ 0`), a projective point `p` lies on the
Euler surface `X^4 + Y^4 = Z^4 + W^4` if and only if `(κ, u, w) = (W/Z, X/W, Y/W)` satisfies the
special quartic relation `u^4 + w^4 = 1 + 1 / κ^4`. -/
theorem mem_eulerSurface_iff_specialQuartic {p : ℙ K (Fin 4 → K)} (hZW : IsZWNonzero p) :
    p ∈ eulerSurface K ↔
      eulerSpecU p ^ 4 + eulerSpecW p ^ 4 = 1 + 1 / eulerSpecKappa p ^ 4 := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [isZWNonzero_mk_iff] at hZW
    have hZ : v 2 ≠ 0 := left_ne_zero_of_mul hZW
    have hW : v 3 ≠ 0 := right_ne_zero_of_mul hZW
    have hW4 : v 3 ^ 4 ≠ 0 := pow_ne_zero 4 hW
    rw [mem_eulerSurface_mk_iff, eulerSpecU_mk, eulerSpecW_mk, eulerSpecKappa_mk,
      div_pow, div_pow, div_pow, one_div_div, ← add_div, one_add_div hW4, div_eq_div_iff hW4 hW4]
    exact ⟨fun h ↦ by linear_combination v 3 ^ 4 * h,
      fun h ↦ mul_right_cancel₀ hW4 (by linear_combination h)⟩

/-- On the open locus `IsZWNonzero p`, the coordinate invariants `(r, s, t)` satisfy `r = κ w`,
`s = κ u w`, and `t = κ u` with `(κ, u, w) = (eulerSpecKappa p, eulerSpecU p, eulerSpecW p)`. -/
theorem eulerSpec_relations {p : ℙ K (Fin 4 → K)} (hZW : IsZWNonzero p) :
    eulerSpecR p = eulerSpecKappa p * eulerSpecW p ∧
      eulerSpecS p = eulerSpecKappa p * eulerSpecU p * eulerSpecW p ∧
      eulerSpecT p = eulerSpecKappa p * eulerSpecU p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [isZWNonzero_mk_iff] at hZW
    have hW : v 3 ≠ 0 := right_ne_zero_of_mul hZW
    rw [eulerSpecR_mk, eulerSpecS_mk, eulerSpecT_mk, eulerSpecKappa_mk, eulerSpecU_mk,
      eulerSpecW_mk]
    refine ⟨?_, ?_, ?_⟩
    · rw [div_mul_div_cancel₀' hW]
    · rw [div_mul_div_cancel₀' hW, div_mul_div_comm]
    · rw [div_mul_div_cancel₀' hW]

/-- Every point `p ∈ eulerSurface K` with `IsZWNonzero p` satisfies both quartic compatibility
equations with `(r, s, t, u, v, w) = (eulerSpecR p, eulerSpecS p, eulerSpecT p, eulerSpecU p, 0,
eulerSpecW p)`. -/
theorem eulerSpec_compatibility_of_mem {p : ℙ K (Fin 4 → K)} (hp : p ∈ eulerSurface K)
    (hZW : IsZWNonzero p) :
    (eulerSpecR p ^ 4 - 1) * (eulerSpecW p ^ 4 - 1) =
        (eulerSpecT p ^ 4 - 1) * (eulerSpecU p ^ 4 - 1) ∧
      (eulerSpecR p ^ 4 - 1) * (eulerSpecW p ^ 4 - 1) =
        (eulerSpecS p ^ 4 - 1) * ((0 : K) ^ 4 - 1) := by
  have hspec : eulerSpecU p ^ 4 + eulerSpecW p ^ 4 = 1 + 1 / eulerSpecKappa p ^ 4 :=
    (mem_eulerSurface_iff_specialQuartic hZW).mp hp
  have hκ : eulerSpecKappa p ≠ 0 := hZW.projRatio_three_two_ne_zero
  have hfac0 :
      eulerSpecKappa p ^ 4 * (eulerSpecU p ^ 4 + eulerSpecW p ^ 4) -
        (eulerSpecKappa p ^ 4 + 1) = 0 :=
    (specialQuartic_factor_eq_zero_iff hκ (eulerSpecU p) (eulerSpecW p)).mpr hspec
  obtain ⟨hr, hs, ht⟩ := eulerSpec_relations hZW
  rw [hr, hs, ht]
  exact ⟨by rw [← sub_eq_zero, quarticReduction_second_sub_ring, hfac0, mul_zero],
    by rw [← sub_eq_zero, quarticReduction_third_sub_ring, hfac0, mul_zero]⟩

/-- Full equivalence for the specialized quartic compatibility system on the Zariski-open locus
`IsZWNonzero p` (`Z * W ≠ 0`): both compatibility equations hold for
`(r, s, t, u, v, w) = (eulerSpecR p, eulerSpecS p, eulerSpecT p, eulerSpecU p, 0, eulerSpecW p)`
if and only if either `p ∈ eulerSurface K` or `eulerSpecU p = 0 ∧ eulerSpecW p = 0` (the trivial
coordinate line `X = Y = 0`). -/
theorem eulerSpec_compatibility_iff {p : ℙ K (Fin 4 → K)} (hZW : IsZWNonzero p) :
    ((eulerSpecR p ^ 4 - 1) * (eulerSpecW p ^ 4 - 1) =
        (eulerSpecT p ^ 4 - 1) * (eulerSpecU p ^ 4 - 1) ∧
      (eulerSpecR p ^ 4 - 1) * (eulerSpecW p ^ 4 - 1) =
        (eulerSpecS p ^ 4 - 1) * ((0 : K) ^ 4 - 1)) ↔
      p ∈ eulerSurface K ∨ (eulerSpecU p = 0 ∧ eulerSpecW p = 0) := by
  have hκ : eulerSpecKappa p ≠ 0 := hZW.projRatio_three_two_ne_zero
  obtain ⟨hr, hs, ht⟩ := eulerSpec_relations hZW
  constructor
  · rintro ⟨hcomp2, hcomp3⟩
    rw [hr, ht, ← sub_eq_zero, quarticReduction_second_sub_ring, mul_eq_zero] at hcomp2
    rw [hr, hs, ← sub_eq_zero, quarticReduction_third_sub_ring, mul_eq_zero] at hcomp3
    rcases hcomp3 with hw4 | hfac
    · have hw : eulerSpecW p = 0 := eq_zero_of_pow_eq_zero hw4
      rcases hcomp2 with hdiag | hfac
      · right
        have hu4 : eulerSpecU p ^ 4 = 0 := by rw [hw] at hdiag; linear_combination -hdiag
        exact ⟨eq_zero_of_pow_eq_zero hu4, hw⟩
      · exact Or.inl ((mem_eulerSurface_iff_specialQuartic hZW).mpr
          ((specialQuartic_factor_eq_zero_iff hκ _ _).mp hfac))
    · exact Or.inl ((mem_eulerSurface_iff_specialQuartic hZW).mpr
        ((specialQuartic_factor_eq_zero_iff hκ _ _).mp hfac))
  · rintro (hp | ⟨hu, hw⟩)
    · exact eulerSpec_compatibility_of_mem hp hZW
    · rw [hr, hs, ht, hu, hw]
      exact ⟨by ring, by ring⟩

/-- Away from the trivial coordinate line `X = Y = 0` (`eulerSpecU p ≠ 0 ∨ eulerSpecW p ≠ 0`), a
point `p` with `IsZWNonzero p` lies on `eulerSurface K` if and only if both specialized quartic
compatibility conditions hold. -/
theorem mem_eulerSurface_iff_eulerSpec_compatibility {p : ℙ K (Fin 4 → K)}
    (hZW : IsZWNonzero p) (hUW : eulerSpecU p ≠ 0 ∨ eulerSpecW p ≠ 0) :
    p ∈ eulerSurface K ↔
      ((eulerSpecR p ^ 4 - 1) * (eulerSpecW p ^ 4 - 1) =
          (eulerSpecT p ^ 4 - 1) * (eulerSpecU p ^ 4 - 1) ∧
        (eulerSpecR p ^ 4 - 1) * (eulerSpecW p ^ 4 - 1) =
          (eulerSpecS p ^ 4 - 1) * ((0 : K) ^ 4 - 1)) := by
  rw [eulerSpec_compatibility_iff hZW]
  refine ⟨Or.inl, fun h ↦ h.resolve_right ?_⟩
  rintro ⟨hu, hw⟩
  exact hUW.elim (fun hne ↦ hne hu) (fun hne ↦ hne hw)

end EulerSpecialization

/-! ### Part 2: Rational map from the Euler surface to quartic Diophantine quadruples -/

section EulerMapDefs

variable {K : Type*} [Field K]

private lemma exists_unit_mk_rep (v : Fin 4 → K) (hv : v ≠ 0) :
    ∃ c : Kˣ, ∀ idx : Fin 4, (Projectivization.mk K v hv).rep idx = (c : K) * v idx := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K v hv
  exact ⟨c, fun idx ↦ by simpa [Units.smul_def] using (congrFun hc idx).symm⟩

private lemma scale_pow_four_div_sq_mul_sq (c : Kˣ) (x z w : K) :
    (((c : K) * x) ^ 4 - ((c : K) * w) ^ 4) / (((c : K) * z) ^ 2 * ((c : K) * w) ^ 2) =
      (x ^ 4 - w ^ 4) / (z ^ 2 * w ^ 2) := by
  rw [show ((c : K) * x) ^ 4 - ((c : K) * w) ^ 4 = (c : K) ^ 4 * (x ^ 4 - w ^ 4) by ring,
    show ((c : K) * z) ^ 2 * ((c : K) * w) ^ 2 = (c : K) ^ 4 * (z ^ 2 * w ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 4 c.ne_zero)]

private lemma scale_sq_div_sq (c : Kˣ) (x y : K) :
    ((c : K) * x) ^ 2 / ((c : K) * y) ^ 2 = x ^ 2 / y ^ 2 := by
  rw [mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 c.ne_zero)]

/-- First component `a = (X^4 - W^4) / (Z^2 W^2)` of the projective rational map from the Euler
surface. -/
noncomputable def eulerMapA (p : ℙ K (Fin 4 → K)) : K :=
  (p.rep 0 ^ 4 - p.rep 3 ^ 4) / (p.rep 2 ^ 2 * p.rep 3 ^ 2)

/-- Definitional unfolding of `DiophantineTuple.eulerMapA`. -/
theorem eulerMapA_def (p : ℙ K (Fin 4 → K)) :
    eulerMapA p = (p.rep 0 ^ 4 - p.rep 3 ^ 4) / (p.rep 2 ^ 2 * p.rep 3 ^ 2) := by
  rfl

@[simp, grind =]
theorem eulerMapA_mk (v : Fin 4 → K) (hv : v ≠ 0) :
    eulerMapA (Projectivization.mk K v hv) = (v 0 ^ 4 - v 3 ^ 4) / (v 2 ^ 2 * v 3 ^ 2) := by
  rw [eulerMapA_def]
  obtain ⟨c, hc⟩ := exists_unit_mk_rep v hv
  rw [hc 0, hc 2, hc 3, scale_pow_four_div_sq_mul_sq]

/-- Second component `b = -W^2 / Z^2` of the projective rational map from the Euler surface. -/
noncomputable def eulerMapB (p : ℙ K (Fin 4 → K)) : K :=
  -(p.rep 3 ^ 2 / p.rep 2 ^ 2)

/-- Definitional unfolding of `DiophantineTuple.eulerMapB`. -/
theorem eulerMapB_def (p : ℙ K (Fin 4 → K)) :
    eulerMapB p = -(p.rep 3 ^ 2 / p.rep 2 ^ 2) := by
  rfl

@[simp, grind =]
theorem eulerMapB_mk (v : Fin 4 → K) (hv : v ≠ 0) :
    eulerMapB (Projectivization.mk K v hv) = -(v 3 ^ 2 / v 2 ^ 2) := by
  rw [eulerMapB_def]
  obtain ⟨c, hc⟩ := exists_unit_mk_rep v hv
  rw [hc 2, hc 3, scale_sq_div_sq]

/-- Third component `c = (Y^4 - W^4) / (Z^2 W^2)` of the projective rational map from the Euler
surface. -/
noncomputable def eulerMapC (p : ℙ K (Fin 4 → K)) : K :=
  (p.rep 1 ^ 4 - p.rep 3 ^ 4) / (p.rep 2 ^ 2 * p.rep 3 ^ 2)

/-- Definitional unfolding of `DiophantineTuple.eulerMapC`. -/
theorem eulerMapC_def (p : ℙ K (Fin 4 → K)) :
    eulerMapC p = (p.rep 1 ^ 4 - p.rep 3 ^ 4) / (p.rep 2 ^ 2 * p.rep 3 ^ 2) := by
  rfl

@[simp, grind =]
theorem eulerMapC_mk (v : Fin 4 → K) (hv : v ≠ 0) :
    eulerMapC (Projectivization.mk K v hv) = (v 1 ^ 4 - v 3 ^ 4) / (v 2 ^ 2 * v 3 ^ 2) := by
  rw [eulerMapC_def]
  obtain ⟨c, hc⟩ := exists_unit_mk_rep v hv
  rw [hc 1, hc 2, hc 3, scale_pow_four_div_sq_mul_sq]

/-- Fourth component `d = Z^2 / W^2` of the projective rational map from the Euler surface. -/
noncomputable def eulerMapD (p : ℙ K (Fin 4 → K)) : K :=
  p.rep 2 ^ 2 / p.rep 3 ^ 2

/-- Definitional unfolding of `DiophantineTuple.eulerMapD`. -/
theorem eulerMapD_def (p : ℙ K (Fin 4 → K)) :
    eulerMapD p = p.rep 2 ^ 2 / p.rep 3 ^ 2 := by
  rfl

@[simp, grind =]
theorem eulerMapD_mk (v : Fin 4 → K) (hv : v ≠ 0) :
    eulerMapD (Projectivization.mk K v hv) = v 2 ^ 2 / v 3 ^ 2 := by
  rw [eulerMapD_def]
  obtain ⟨c, hc⟩ := exists_unit_mk_rep v hv
  rw [hc 2, hc 3, scale_sq_div_sq]

end EulerMapDefs

section EulerMapQuadruple

/-- Finite subset `{a, b, c, d} ⊆ ℚ` attached to a projective point `p ∈ ℙ ℚ (Fin 4 → ℚ)` by the
Euler-surface rational map. -/
noncomputable def eulerMapQuadruple (p : ℙ ℚ (Fin 4 → ℚ)) : Finset ℚ :=
  {eulerMapA p, eulerMapB p, eulerMapC p, eulerMapD p}

/-- Definitional unfolding of `DiophantineTuple.eulerMapQuadruple`. -/
theorem eulerMapQuadruple_def (p : ℙ ℚ (Fin 4 → ℚ)) :
    eulerMapQuadruple p = {eulerMapA p, eulerMapB p, eulerMapC p, eulerMapD p} := by
  rfl

@[simp, grind =]
theorem eulerMapQuadruple_mk (v : Fin 4 → ℚ) (hv : v ≠ 0) :
    eulerMapQuadruple (Projectivization.mk ℚ v hv) =
      {(v 0 ^ 4 - v 3 ^ 4) / (v 2 ^ 2 * v 3 ^ 2),
        -(v 3 ^ 2 / v 2 ^ 2),
        (v 1 ^ 4 - v 3 ^ 4) / (v 2 ^ 2 * v 3 ^ 2),
        v 2 ^ 2 / v 3 ^ 2} := by
  simp [eulerMapQuadruple_def]

/-! #### Homogeneous-coordinate identities and nondegeneracy criterion -/

/-- Homogeneous-coordinate shifted-product identities: for `X, Y, Z, W` in a field `K` satisfying
`X^4 + Y^4 = Z^4 + W^4` and `Z * W ≠ 0`, the four expressions
`a = (X^4 - W^4)/(Z^2 W^2)`, `b = -W^2/Z^2`, `c = (Y^4 - W^4)/(Z^2 W^2)`, `d = Z^2/W^2` satisfy
`a b + 1 = (Y/Z)^4`, `a c + 1 = (X Y / (Z W))^4`, `a d + 1 = (X/W)^4`, `b c + 1 = (X/Z)^4`,
`b d + 1 = 0`, and `c d + 1 = (Y/W)^4`. -/
theorem eulerMapCoord_pairwise_identities {K : Type*} [Field K] {X Y Z W : K}
    (hE : X ^ 4 + Y ^ 4 = Z ^ 4 + W ^ 4) (hZW : Z * W ≠ 0) :
    let a := (X ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2)
    let b := -(W ^ 2 / Z ^ 2)
    let c := (Y ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2)
    let d := Z ^ 2 / W ^ 2
    a * b + 1 = (Y / Z) ^ 4 ∧
      a * c + 1 = ((X * Y) / (Z * W)) ^ 4 ∧
      a * d + 1 = (X / W) ^ 4 ∧
      b * c + 1 = (X / Z) ^ 4 ∧
      b * d + 1 = 0 ∧
      c * d + 1 = (Y / W) ^ 4 := by
  dsimp only
  have hZ : Z ≠ 0 := left_ne_zero_of_mul hZW
  have hW : W ≠ 0 := right_ne_zero_of_mul hZW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
    linear_combination -hE
  · field_simp
    linear_combination -W ^ 4 * hE
  · field_simp
    ring
  · field_simp
    linear_combination -hE
  · field_simp
    ring
  · field_simp
    ring

private lemma rat_sub_pow_four_ne_zero_iff (x y : ℚ) :
    x ^ 4 - y ^ 4 ≠ 0 ↔ x ^ 2 - y ^ 2 ≠ 0 := by
  rw [show x ^ 4 - y ^ 4 = (x ^ 2 - y ^ 2) * (x ^ 2 + y ^ 2) by ring, ne_eq, mul_eq_zero, not_or]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, fun hsum ↦ hne ?_⟩⟩
  have hx0 : x ^ 2 = 0 :=
    le_antisymm (le_trans (le_add_of_nonneg_right (sq_nonneg y)) hsum.le) (sq_nonneg x)
  have hy0 : y ^ 2 = 0 := by linear_combination hsum - hx0
  rw [hx0, hy0, sub_self]

/-- Homogeneous-coordinate nondegeneracy equivalence over `ℚ`: for `(X, Y, Z, W)` satisfying
`X^4 + Y^4 = Z^4 + W^4` and `Z * W ≠ 0`, the four numbers
`a = (X^4 - W^4)/(Z^2 W^2)`, `b = -W^2/Z^2`, `c = (Y^4 - W^4)/(Z^2 W^2)`, `d = Z^2/W^2` are
pairwise distinct and nonzero if and only if
`X * Y * Z * W * (X^2 - Y^2) * (X^2 - W^2) * (Y^2 - W^2) ≠ 0`. -/
theorem eulerMapCoord_pairwise_distinct_nonzero_iff {X Y Z W : ℚ}
    (hE : X ^ 4 + Y ^ 4 = Z ^ 4 + W ^ 4) (hZW : Z * W ≠ 0) :
    (let a := (X ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2)
      let b := -(W ^ 2 / Z ^ 2)
      let c := (Y ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2)
      let d := Z ^ 2 / W ^ 2
      a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ↔
      X * Y * Z * W * (X ^ 2 - Y ^ 2) * (X ^ 2 - W ^ 2) * (Y ^ 2 - W ^ 2) ≠ 0 := by
  dsimp only
  have hZ : Z ≠ 0 := left_ne_zero_of_mul hZW
  have hW : W ≠ 0 := right_ne_zero_of_mul hZW
  have hZ2 : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
  have hW2 : W ^ 2 ≠ 0 := pow_ne_zero 2 hW
  have hZW2 : Z ^ 2 * W ^ 2 ≠ 0 := mul_ne_zero hZ2 hW2
  have ha_iff : (X ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2) ≠ 0 ↔ X ^ 2 - W ^ 2 ≠ 0 := by
    rw [div_ne_zero_iff, and_iff_left hZW2, rat_sub_pow_four_ne_zero_iff]
  have hc_iff : (Y ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2) ≠ 0 ↔ Y ^ 2 - W ^ 2 ≠ 0 := by
    rw [div_ne_zero_iff, and_iff_left hZW2, rat_sub_pow_four_ne_zero_iff]
  have hab_eq :
      (X ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2) - -(W ^ 2 / Z ^ 2) = X ^ 4 / (Z ^ 2 * W ^ 2) := by
    field_simp
    ring
  have hac_eq :
      (X ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2) - (Y ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2) =
        (X ^ 4 - Y ^ 4) / (Z ^ 2 * W ^ 2) := by
    ring
  have had_eq :
      (X ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2) - Z ^ 2 / W ^ 2 = -(Y ^ 4) / (Z ^ 2 * W ^ 2) := by
    field_simp
    linear_combination hE
  have hbc_eq :
      -(W ^ 2 / Z ^ 2) - (Y ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2) = -(Y ^ 4) / (Z ^ 2 * W ^ 2) := by
    field_simp
    ring
  have hcd_eq :
      (Y ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2) - Z ^ 2 / W ^ 2 = -(X ^ 4) / (Z ^ 2 * W ^ 2) := by
    field_simp
    linear_combination hE
  constructor
  · rintro ⟨ha, -, hc, -, hab, hac, -, hbc, -, -⟩
    have hXW : X ^ 2 - W ^ 2 ≠ 0 := ha_iff.mp ha
    have hYW : Y ^ 2 - W ^ 2 ≠ 0 := hc_iff.mp hc
    have hX4 : X ^ 4 ≠ 0 := (div_ne_zero_iff.mp (hab_eq ▸ sub_ne_zero.mpr hab)).1
    have hX : X ≠ 0 := fun h0 ↦ hX4 (by simp [h0])
    have hY4 : -(Y ^ 4) ≠ 0 := (div_ne_zero_iff.mp (hbc_eq ▸ sub_ne_zero.mpr hbc)).1
    have hY : Y ≠ 0 := fun h0 ↦ hY4 (by simp [h0])
    have hXY : X ^ 2 - Y ^ 2 ≠ 0 :=
      (rat_sub_pow_four_ne_zero_iff X Y).mp (div_ne_zero_iff.mp (hac_eq ▸ sub_ne_zero.mpr hac)).1
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero hX hY) hZ) hW)
          hXY)
        hXW)
      hYW
  · intro hnd
    have hYW : Y ^ 2 - W ^ 2 ≠ 0 := right_ne_zero_of_mul hnd
    have h6 := left_ne_zero_of_mul hnd
    have hXW : X ^ 2 - W ^ 2 ≠ 0 := right_ne_zero_of_mul h6
    have h5 := left_ne_zero_of_mul h6
    have hXY : X ^ 2 - Y ^ 2 ≠ 0 := right_ne_zero_of_mul h5
    have h4 := left_ne_zero_of_mul h5
    have h2 := left_ne_zero_of_mul (left_ne_zero_of_mul h4)
    have hY : Y ≠ 0 := right_ne_zero_of_mul h2
    have hX : X ≠ 0 := left_ne_zero_of_mul h2
    refine ⟨ha_iff.mpr hXW, neg_ne_zero.mpr (div_ne_zero hW2 hZ2), hc_iff.mpr hYW,
      div_ne_zero hZ2 hW2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sub_ne_zero.mp (hab_eq.symm ▸ div_ne_zero (pow_ne_zero 4 hX) hZW2)
    · exact sub_ne_zero.mp
        (hac_eq.symm ▸ div_ne_zero ((rat_sub_pow_four_ne_zero_iff X Y).mpr hXY) hZW2)
    · exact sub_ne_zero.mp (had_eq.symm ▸ div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hY)) hZW2)
    · exact sub_ne_zero.mp (hbc_eq.symm ▸ div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hY)) hZW2)
    · intro hbd
      have hpos : 0 < W ^ 2 / Z ^ 2 + Z ^ 2 / W ^ 2 :=
        add_pos (div_pos (sq_pos_of_ne_zero hW) (sq_pos_of_ne_zero hZ))
          (div_pos (sq_pos_of_ne_zero hZ) (sq_pos_of_ne_zero hW))
      have hzero : W ^ 2 / Z ^ 2 + Z ^ 2 / W ^ 2 = 0 := by linear_combination -hbd
      exact hpos.ne' hzero
    · exact sub_ne_zero.mp (hcd_eq.symm ▸ div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 hX)) hZW2)

/-- Homogeneous-coordinate quartic quadruple theorem: if `X, Y, Z, W : ℚ` satisfy
`X^4 + Y^4 = Z^4 + W^4` and `X * Y * Z * W * (X^2 - Y^2) * (X^2 - W^2) * (Y^2 - W^2) ≠ 0`, then
`{(X^4 - W^4)/(Z^2 W^2), -W^2/Z^2, (Y^4 - W^4)/(Z^2 W^2), Z^2/W^2}` is a quartic rational
Diophantine quadruple (`IsPowerDiophantineTuple 4 4`). -/
theorem isPowerDiophantineTuple_eulerMapCoord {X Y Z W : ℚ}
    (hE : X ^ 4 + Y ^ 4 = Z ^ 4 + W ^ 4)
    (hnd : X * Y * Z * W * (X ^ 2 - Y ^ 2) * (X ^ 2 - W ^ 2) * (Y ^ 2 - W ^ 2) ≠ 0) :
    IsPowerDiophantineTuple 4 4
      ({(X ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2),
        -(W ^ 2 / Z ^ 2),
        (Y ^ 4 - W ^ 4) / (Z ^ 2 * W ^ 2),
        Z ^ 2 / W ^ 2} : Finset ℚ) := by
  have h4 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hnd))
  have hZW : Z * W ≠ 0 :=
    mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul h4)) (right_ne_zero_of_mul h4)
  obtain ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
    (eulerMapCoord_pairwise_distinct_nonzero_iff hE hZW).mpr hnd
  obtain ⟨hr, hs, hu, ht, hv, hw⟩ := eulerMapCoord_pairwise_identities hE hZW
  exact isPowerDiophantineTuple_four_of_pow (v := 0) ha hb hc hd hab hac had hbc hbd hcd
    hr hs ht hu (by simpa using hv) hw

/-! #### Projective Euler-surface map identities and nondegeneracy equivalence -/

/-- On `p ∈ eulerSurface K` with `IsZWNonzero p`, `eulerMapA p * eulerMapB p + 1 = (Y / Z)^4`. -/
theorem eulerMap_ab_add_one {K : Type*} [Field K] {p : ℙ K (Fin 4 → K)}
    (hp : p ∈ eulerSurface K) (hZW : IsZWNonzero p) :
    eulerMapA p * eulerMapB p + 1 = projRatio 1 2 p ^ 4 := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [eulerMapA_mk, eulerMapB_mk, projRatio_mk]
    exact (eulerMapCoord_pairwise_identities
      ((mem_eulerSurface_mk_iff v hv).mp hp) ((isZWNonzero_mk_iff v hv).mp hZW)).1

/-- On `p ∈ eulerSurface K` with `IsZWNonzero p`,
`eulerMapA p * eulerMapC p + 1 = ((X / Z) * (Y / W))^4`. -/
theorem eulerMap_ac_add_one {K : Type*} [Field K] {p : ℙ K (Fin 4 → K)}
    (hp : p ∈ eulerSurface K) (hZW : IsZWNonzero p) :
    eulerMapA p * eulerMapC p + 1 = (projRatio 0 2 p * projRatio 1 3 p) ^ 4 := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [eulerMapA_mk, eulerMapC_mk, projRatio_mk, projRatio_mk,
      show v 0 / v 2 * (v 1 / v 3) = v 0 * v 1 / (v 2 * v 3) from div_mul_div_comm _ _ _ _]
    exact (eulerMapCoord_pairwise_identities
      ((mem_eulerSurface_mk_iff v hv).mp hp) ((isZWNonzero_mk_iff v hv).mp hZW)).2.1

/-- On the open locus `IsZWNonzero p`, `eulerMapA p * eulerMapD p + 1 = (X / W)^4`. -/
theorem eulerMap_ad_add_one {K : Type*} [Field K] {p : ℙ K (Fin 4 → K)} (hZW : IsZWNonzero p) :
    eulerMapA p * eulerMapD p + 1 = projRatio 0 3 p ^ 4 := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [isZWNonzero_mk_iff] at hZW
    have hZ : v 2 ≠ 0 := left_ne_zero_of_mul hZW
    have hW : v 3 ≠ 0 := right_ne_zero_of_mul hZW
    rw [eulerMapA_mk, eulerMapD_mk, projRatio_mk]
    field_simp
    ring

/-- On `p ∈ eulerSurface K` with `IsZWNonzero p`, `eulerMapB p * eulerMapC p + 1 = (X / Z)^4`. -/
theorem eulerMap_bc_add_one {K : Type*} [Field K] {p : ℙ K (Fin 4 → K)}
    (hp : p ∈ eulerSurface K) (hZW : IsZWNonzero p) :
    eulerMapB p * eulerMapC p + 1 = projRatio 0 2 p ^ 4 := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [eulerMapB_mk, eulerMapC_mk, projRatio_mk]
    exact (eulerMapCoord_pairwise_identities
      ((mem_eulerSurface_mk_iff v hv).mp hp) ((isZWNonzero_mk_iff v hv).mp hZW)).2.2.2.1

/-- On the open locus `IsZWNonzero p`, `eulerMapB p * eulerMapD p + 1 = 0`. -/
theorem eulerMap_bd_add_one {K : Type*} [Field K] {p : ℙ K (Fin 4 → K)} (hZW : IsZWNonzero p) :
    eulerMapB p * eulerMapD p + 1 = 0 := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [isZWNonzero_mk_iff] at hZW
    have hZ : v 2 ≠ 0 := left_ne_zero_of_mul hZW
    have hW : v 3 ≠ 0 := right_ne_zero_of_mul hZW
    rw [eulerMapB_mk, eulerMapD_mk]
    field_simp
    ring

/-- On the open locus `IsZWNonzero p`, `eulerMapC p * eulerMapD p + 1 = (Y / W)^4`. -/
theorem eulerMap_cd_add_one {K : Type*} [Field K] {p : ℙ K (Fin 4 → K)} (hZW : IsZWNonzero p) :
    eulerMapC p * eulerMapD p + 1 = projRatio 1 3 p ^ 4 := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [isZWNonzero_mk_iff] at hZW
    have hZ : v 2 ≠ 0 := left_ne_zero_of_mul hZW
    have hW : v 3 ≠ 0 := right_ne_zero_of_mul hZW
    rw [eulerMapC_mk, eulerMapD_mk, projRatio_mk]
    field_simp
    ring

/-- Bundled shifted-product identities for `(eulerMapA p, eulerMapB p, eulerMapC p, eulerMapD p)` on
any point `p ∈ eulerSurface K` with `IsZWNonzero p`. -/
theorem eulerMap_pairwise_identities {K : Type*} [Field K] {p : ℙ K (Fin 4 → K)}
    (hp : p ∈ eulerSurface K) (hZW : IsZWNonzero p) :
    eulerMapA p * eulerMapB p + 1 = projRatio 1 2 p ^ 4 ∧
      eulerMapA p * eulerMapC p + 1 = (projRatio 0 2 p * projRatio 1 3 p) ^ 4 ∧
      eulerMapA p * eulerMapD p + 1 = projRatio 0 3 p ^ 4 ∧
      eulerMapB p * eulerMapC p + 1 = projRatio 0 2 p ^ 4 ∧
      eulerMapB p * eulerMapD p + 1 = 0 ∧
      eulerMapC p * eulerMapD p + 1 = projRatio 1 3 p ^ 4 :=
  ⟨eulerMap_ab_add_one hp hZW, eulerMap_ac_add_one hp hZW, eulerMap_ad_add_one hZW,
    eulerMap_bc_add_one hp hZW, eulerMap_bd_add_one hZW, eulerMap_cd_add_one hZW⟩

/-- For `p ∈ eulerSurface ℚ` satisfying `IsZWNonzero p`, the four components `eulerMapA p`,
`eulerMapB p`, `eulerMapC p`, and `eulerMapD p` are pairwise distinct and nonzero if and only if
`IsEulerNondeg p` holds. -/
theorem eulerMap_pairwise_distinct_nonzero_iff {p : ℙ ℚ (Fin 4 → ℚ)}
    (hp : p ∈ eulerSurface ℚ) (hZW : IsZWNonzero p) :
    (eulerMapA p ≠ 0 ∧ eulerMapB p ≠ 0 ∧ eulerMapC p ≠ 0 ∧ eulerMapD p ≠ 0 ∧
        eulerMapA p ≠ eulerMapB p ∧ eulerMapA p ≠ eulerMapC p ∧ eulerMapA p ≠ eulerMapD p ∧
        eulerMapB p ≠ eulerMapC p ∧ eulerMapB p ≠ eulerMapD p ∧ eulerMapC p ≠ eulerMapD p) ↔
      IsEulerNondeg p := by
  induction p using Projectivization.ind with
  | h v hv =>
    rw [eulerMapA_mk, eulerMapB_mk, eulerMapC_mk, eulerMapD_mk, isEulerNondeg_mk_iff]
    exact eulerMapCoord_pairwise_distinct_nonzero_iff
      ((mem_eulerSurface_mk_iff v hv).mp hp) ((isZWNonzero_mk_iff v hv).mp hZW)

/-- Exact characterization of when `eulerMapQuadruple p` is a quartic rational Diophantine quadruple
on the open locus `IsZWNonzero p` of `eulerSurface ℚ`. -/
theorem isPowerDiophantineTuple_eulerMapQuadruple_iff {p : ℙ ℚ (Fin 4 → ℚ)}
    (hp : p ∈ eulerSurface ℚ) (hZW : IsZWNonzero p) :
    IsPowerDiophantineTuple 4 4 (eulerMapQuadruple p) ↔ IsEulerNondeg p := by
  rw [eulerMapQuadruple_def, isPowerDiophantineTuple_four_iff]
  constructor
  · rintro ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, -⟩
    exact (eulerMap_pairwise_distinct_nonzero_iff hp hZW).mp
      ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩
  · intro hnd
    obtain ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
      (eulerMap_pairwise_distinct_nonzero_iff hp hZW).mpr hnd
    obtain ⟨hr, hs, hu, ht, hv, hw⟩ := eulerMap_pairwise_identities hp hZW
    exact ⟨ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd,
      ⟨_, hr⟩, ⟨_, hs⟩, ⟨_, ht⟩, ⟨_, hu⟩, ⟨0, by simpa using hv⟩, ⟨_, hw⟩⟩

/-- Every rational point `p ∈ eulerSurface ℚ` satisfying the Zariski-open nondegeneracy condition
`IsEulerNondeg p` maps via `eulerMapQuadruple` to a quartic rational Diophantine quadruple. -/
theorem isPowerDiophantineTuple_eulerMapQuadruple {p : ℙ ℚ (Fin 4 → ℚ)}
    (hp : p ∈ eulerSurface ℚ) (hnd : IsEulerNondeg p) :
    IsPowerDiophantineTuple 4 4 (eulerMapQuadruple p) :=
  (isPowerDiophantineTuple_eulerMapQuadruple_iff hp hnd.isZWNonzero).mpr hnd

/-! #### Intended-domain non-vacuity witness -/

/-- Euler's classical rational point `[158 : 59 : 134 : 133]` in `ℙ ℚ (Fin 4 → ℚ)`
(`158^4 + 59^4 = 134^4 + 133^4`). -/
def eulerClassicalPoint : ℙ ℚ (Fin 4 → ℚ) :=
  Projectivization.mk ℚ ![158, 59, 134, 133]
    (fun h ↦ by have h0 : (158 : ℚ) = 0 := congrFun h 0; norm_num at h0)

/-- Definitional unfolding of `DiophantineTuple.eulerClassicalPoint`. -/
theorem eulerClassicalPoint_def :
    eulerClassicalPoint =
      Projectivization.mk ℚ ![158, 59, 134, 133]
        (fun h ↦ by have h0 : (158 : ℚ) = 0 := congrFun h 0; norm_num at h0) := by
  rfl

/-- Intended-domain non-vacuity check: `eulerClassicalPoint` lies on `eulerSurface ℚ`, satisfies
`IsEulerNondeg` (hence `IsZWNonzero`) and `eulerSpecU ≠ 0`, and maps under `eulerMapQuadruple`
to a quartic rational Diophantine quadruple. -/
theorem isPowerDiophantineTuple_eulerClassicalPoint :
    eulerClassicalPoint ∈ eulerSurface ℚ ∧
      IsEulerNondeg eulerClassicalPoint ∧
      eulerSpecU eulerClassicalPoint ≠ 0 ∧
      IsPowerDiophantineTuple 4 4 (eulerMapQuadruple eulerClassicalPoint) := by
  have hp : eulerClassicalPoint ∈ eulerSurface ℚ := by
    rw [eulerClassicalPoint_def, mem_eulerSurface_mk_iff]
    norm_num
  have hnd : IsEulerNondeg eulerClassicalPoint := by
    rw [eulerClassicalPoint_def, isEulerNondeg_mk_iff]
    norm_num
  have hu : eulerSpecU eulerClassicalPoint ≠ 0 := by
    rw [eulerClassicalPoint_def, eulerSpecU_mk]
    norm_num
  exact ⟨hp, hnd, hu, isPowerDiophantineTuple_eulerMapQuadruple hp hnd⟩

end EulerMapQuadruple

end Papers.arxiv_2604_19140.DiophantineTuple
