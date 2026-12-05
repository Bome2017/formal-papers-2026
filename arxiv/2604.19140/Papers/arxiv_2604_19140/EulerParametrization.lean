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

public import Papers.arxiv_2604_19140.EulerSurface

/-!
# Euler's Classical Parametrization and Infinitely Many Quartic Diophantine Quadruples

Euler's homogeneous degree-$7$ rational curve on the Euler surface $X^4 + Y^4 = Z^4 + W^4$, its
affine specialization $(\alpha, \beta) = (1, t)$ and explicit factored quadruple formulas away from
the pole $t = 0$, the exact exceptional parameter set $\{-1, 0, 1\}$, and the proof that there
exist infinitely many quartic rational Diophantine quadruples.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- **Euler's classical degree-$7$ homogeneous parametrization**:
  - `DiophantineTuple.eulerParamX`, `DiophantineTuple.eulerParamY`,
    `DiophantineTuple.eulerParamZ`, `DiophantineTuple.eulerParamW`,
    `DiophantineTuple.eulerParam_quartic_identity`.
  - `DiophantineTuple.eulerParamZ_one_ne_zero`, `DiophantineTuple.eulerParamVec_ne_zero`,
    `DiophantineTuple.eulerProjCurve`, `DiophantineTuple.eulerProjCurve_mk`,
    `DiophantineTuple.eulerProjCurve_mem_eulerSurface`.
- **Affine specialization $(\alpha, \beta) = (1, t)$ and factored quadruple formulas**:
  - `DiophantineTuple.eulerCurveVec`, `DiophantineTuple.eulerCurveVec_eq_eulerParam`,
    `DiophantineTuple.eulerCurveVec_ne_zero`, `DiophantineTuple.eulerCurvePoint`,
    `DiophantineTuple.eulerCurvePoint_eq_eulerProjCurve`,
    `DiophantineTuple.eulerCurvePoint_mem_eulerSurface`.
  - `DiophantineTuple.eulerCurveFactoredA`, `DiophantineTuple.eulerCurveFactoredB`,
    `DiophantineTuple.eulerCurveFactoredC`, `DiophantineTuple.eulerCurveFactoredD`,
    `DiophantineTuple.eulerCurveQuadruple`,
    `DiophantineTuple.eulerMapA_eulerCurvePoint`, `DiophantineTuple.eulerMapB_eulerCurvePoint`,
    `DiophantineTuple.eulerMapC_eulerCurvePoint`, `DiophantineTuple.eulerMapD_eulerCurvePoint`,
    `DiophantineTuple.eulerCurveQuadruple_eq_factored`.
- **Exact exceptional locus and infinitude of quartic rational Diophantine quadruples**:
  - `DiophantineTuple.isEulerNondeg_eulerCurvePoint_iff`,
    `DiophantineTuple.isPowerDiophantineTuple_eulerCurveQuadruple_iff`,
    `DiophantineTuple.isPowerDiophantineTuple_eulerCurveQuadruple`,
    `DiophantineTuple.exists_finite_exceptional_eulerCurveQuadruple`,
    `DiophantineTuple.infinite_quartic_rational_diophantine_quadruples`.

## Source correspondence

- Andrašek, Kazalicki, and Vlah, *Quartic Rational Diophantine Quadruples and the Euler Surface*
  (`arXiv:2604.19140v1`, `main.tex`):
  - Section 1, Euler's degree-$7$ rational curve on $\mathcal{E}$ (`main.tex`, lines 134–142):
    `eulerParamX`, `eulerParamY`, `eulerParamZ`, `eulerParamW`, `eulerParam_quartic_identity`,
    `eulerProjCurve`, `eulerProjCurve_mem_eulerSurface`.
  - Section 1, specialization $(\alpha, \beta) = (1, t)$ and explicit factored formulas
    (`main.tex`, lines 144–171): `eulerCurveVec`, `eulerCurvePoint`, `eulerCurveFactoredA`,
    `eulerCurveFactoredB`, `eulerCurveFactoredC`, `eulerCurveFactoredD`, `eulerCurveQuadruple`,
    `eulerMapA_eulerCurvePoint`, `eulerMapB_eulerCurvePoint`, `eulerMapC_eulerCurvePoint`,
    `eulerMapD_eulerCurvePoint`, `eulerCurveQuadruple_eq_factored`,
    `isEulerNondeg_eulerCurvePoint_iff`, `isPowerDiophantineTuple_eulerCurveQuadruple_iff`,
    `exists_finite_exceptional_eulerCurveQuadruple`.
  - Section 1, main infinitude theorem (`\label{thm:main-intro}`, lines 94–96 and 174):
    `infinite_quartic_rational_diophantine_quadruples`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2604_19140.DiophantineTuple

/-! ### Part 1: Euler's classical degree-$7$ homogeneous parametrization -/

section HomogeneousParametrization

variable {R : Type*} [CommRing R]

/-- First coordinate $\alpha^7 + \alpha^5 \beta^2 - 2 \alpha^3 \beta^4 + 3 \alpha^2 \beta^5 +
\alpha \beta^6$ of Euler's classical degree-$7$ parametrization of $X^4 + Y^4 = Z^4 + W^4$. -/
def eulerParamX (α β : R) : R :=
  α ^ 7 + α ^ 5 * β ^ 2 - 2 * α ^ 3 * β ^ 4 + 3 * α ^ 2 * β ^ 5 + α * β ^ 6

/-- Definitional unfolding of `DiophantineTuple.eulerParamX`. -/
theorem eulerParamX_def (α β : R) :
    eulerParamX α β =
      α ^ 7 + α ^ 5 * β ^ 2 - 2 * α ^ 3 * β ^ 4 + 3 * α ^ 2 * β ^ 5 + α * β ^ 6 := by
  rfl

/-- Second coordinate $\alpha^6 \beta - 3 \alpha^5 \beta^2 - 2 \alpha^4 \beta^3 + \alpha^2 \beta^5 +
\beta^7$ of Euler's classical degree-$7$ parametrization of $X^4 + Y^4 = Z^4 + W^4$. -/
def eulerParamY (α β : R) : R :=
  α ^ 6 * β - 3 * α ^ 5 * β ^ 2 - 2 * α ^ 4 * β ^ 3 + α ^ 2 * β ^ 5 + β ^ 7

/-- Definitional unfolding of `DiophantineTuple.eulerParamY`. -/
theorem eulerParamY_def (α β : R) :
    eulerParamY α β =
      α ^ 6 * β - 3 * α ^ 5 * β ^ 2 - 2 * α ^ 4 * β ^ 3 + α ^ 2 * β ^ 5 + β ^ 7 := by
  rfl

/-- Third coordinate $\alpha^7 + \alpha^5 \beta^2 - 2 \alpha^3 \beta^4 - 3 \alpha^2 \beta^5 +
\alpha \beta^6$ of Euler's classical degree-$7$ parametrization of $X^4 + Y^4 = Z^4 + W^4$. -/
def eulerParamZ (α β : R) : R :=
  α ^ 7 + α ^ 5 * β ^ 2 - 2 * α ^ 3 * β ^ 4 - 3 * α ^ 2 * β ^ 5 + α * β ^ 6

/-- Definitional unfolding of `DiophantineTuple.eulerParamZ`. -/
theorem eulerParamZ_def (α β : R) :
    eulerParamZ α β =
      α ^ 7 + α ^ 5 * β ^ 2 - 2 * α ^ 3 * β ^ 4 - 3 * α ^ 2 * β ^ 5 + α * β ^ 6 := by
  rfl

/-- Fourth coordinate $\alpha^6 \beta + 3 \alpha^5 \beta^2 - 2 \alpha^4 \beta^3 + \alpha^2 \beta^5 +
\beta^7$ of Euler's classical degree-$7$ parametrization of $X^4 + Y^4 = Z^4 + W^4$. -/
def eulerParamW (α β : R) : R :=
  α ^ 6 * β + 3 * α ^ 5 * β ^ 2 - 2 * α ^ 4 * β ^ 3 + α ^ 2 * β ^ 5 + β ^ 7

/-- Definitional unfolding of `DiophantineTuple.eulerParamW`. -/
theorem eulerParamW_def (α β : R) :
    eulerParamW α β =
      α ^ 6 * β + 3 * α ^ 5 * β ^ 2 - 2 * α ^ 4 * β ^ 3 + α ^ 2 * β ^ 5 + β ^ 7 := by
  rfl

/-- `eulerParamX` is homogeneous of degree `7`. -/
theorem eulerParamX_mul (c α β : R) :
    eulerParamX (c * α) (c * β) = c ^ 7 * eulerParamX α β := by
  rw [eulerParamX_def, eulerParamX_def]
  ring

/-- `eulerParamY` is homogeneous of degree `7`. -/
theorem eulerParamY_mul (c α β : R) :
    eulerParamY (c * α) (c * β) = c ^ 7 * eulerParamY α β := by
  rw [eulerParamY_def, eulerParamY_def]
  ring

/-- `eulerParamZ` is homogeneous of degree `7`. -/
theorem eulerParamZ_mul (c α β : R) :
    eulerParamZ (c * α) (c * β) = c ^ 7 * eulerParamZ α β := by
  rw [eulerParamZ_def, eulerParamZ_def]
  ring

/-- `eulerParamW` is homogeneous of degree `7`. -/
theorem eulerParamW_mul (c α β : R) :
    eulerParamW (c * α) (c * β) = c ^ 7 * eulerParamW α β := by
  rw [eulerParamW_def, eulerParamW_def]
  ring

/-- Euler's classical quartic identity: for all `α, β` in any commutative ring `R`,
`eulerParamX α β ^ 4 + eulerParamY α β ^ 4 = eulerParamZ α β ^ 4 + eulerParamW α β ^ 4`. -/
theorem eulerParam_quartic_identity (α β : R) :
    eulerParamX α β ^ 4 + eulerParamY α β ^ 4 =
      eulerParamZ α β ^ 4 + eulerParamW α β ^ 4 := by
  rw [eulerParamX_def, eulerParamY_def, eulerParamZ_def, eulerParamW_def]
  ring

end HomogeneousParametrization

/-! ### Part 2: Rational root criterion and projective curve morphism -/

section ProjectiveCurve

private lemma aeval_rat_ne_zero_of_unit_ends {p : Polynomial ℤ}
    (hlc : (p.coeff p.natDegree).natAbs = 1) (hc0 : (p.coeff 0).natAbs = 1)
    (h1 : Polynomial.eval 1 p ≠ 0) (hm1 : Polynomial.eval (-1) p ≠ 0) (t : ℚ) :
    Polynomial.aeval t p ≠ 0 := by
  intro hroot
  have hnum_dvd : IsFractionRing.num ℤ t ∣ p.coeff 0 := num_dvd_of_is_root hroot
  have hden_dvd : (IsFractionRing.den ℤ t : ℤ) ∣ p.coeff p.natDegree := by
    rw [← Polynomial.leadingCoeff]
    exact den_dvd_of_is_root hroot
  have hnum_abs : (IsFractionRing.num ℤ t).natAbs = 1 :=
    Nat.dvd_one.mp (hc0 ▸ Int.natAbs_dvd_natAbs.mpr hnum_dvd)
  have hden_abs : (IsFractionRing.den ℤ t : ℤ).natAbs = 1 :=
    Nat.dvd_one.mp (hlc ▸ Int.natAbs_dvd_natAbs.mpr hden_dvd)
  have ht_div :
      (algebraMap ℤ ℚ (IsFractionRing.num ℤ t)) /
        (algebraMap ℤ ℚ (IsFractionRing.den ℤ t : ℤ)) = t :=
    IsFractionRing.mk'_num_den' ℤ t
  have ht_pm : t = 1 ∨ t = -1 := by
    rcases Int.natAbs_eq_iff.mp hnum_abs with hnum | hnum <;>
      rcases Int.natAbs_eq_iff.mp hden_abs with hden | hden
    · left; rw [← ht_div, hnum, hden]; norm_num
    · right; rw [← ht_div, hnum, hden]; norm_num
    · right; rw [← ht_div, hnum, hden]; norm_num
    · left; rw [← ht_div, hnum, hden]; norm_num
  rcases ht_pm with rfl | rfl
  · apply h1
    have hev : (algebraMap ℤ ℚ) (Polynomial.eval 1 p) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval₂_at_one] using hroot
    exact Int.cast_eq_zero.mp hev
  · apply hm1
    have hev : (algebraMap ℤ ℚ) (Polynomial.eval (-1) p) = 0 := by
      have hmap : Polynomial.aeval (-1 : ℚ) p = algebraMap ℤ ℚ (Polynomial.eval (-1) p) := by
        simpa using Polynomial.aeval_algebraMap_apply ℚ (-1 : ℤ) p
      exact hmap.symm.trans hroot
    exact Int.cast_eq_zero.mp hev

private lemma aeval_rat_ne_zero_of_monic {p : Polynomial ℤ}
    (hp : p.Monic) (hc0 : (p.coeff 0).natAbs = 1)
    (h1 : Polynomial.eval 1 p ≠ 0) (hm1 : Polynomial.eval (-1) p ≠ 0) (t : ℚ) :
    Polynomial.aeval t p ≠ 0 := by
  refine aeval_rat_ne_zero_of_unit_ends ?_ hc0 h1 hm1 t
  rw [← Polynomial.leadingCoeff, hp.leadingCoeff]
  rfl

/-- For every rational parameter `t : ℚ`, the specialized coordinate
`eulerParamZ 1 t = t^6 - 3 t^5 - 2 t^4 + t^2 + 1` is nonzero. -/
theorem eulerParamZ_one_ne_zero (t : ℚ) : eulerParamZ 1 t ≠ 0 := by
  have h0 := aeval_rat_ne_zero_of_monic
    (p := Polynomial.X ^ 6 - 3 * Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1)
    (by monicity!) (by simp) (by norm_num) (by norm_num) t
  have h : t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1 ≠ 0 := by
    simpa [map_ofNat] using h0
  rw [eulerParamZ_def]
  exact fun hz ↦ h (by linear_combination hz)

/-- Euler's degree-$7$ parametrization has no nontrivial rational basepoint: for every nonzero
vector `v : Fin 2 → ℚ`, the homogeneous quadruple
`![eulerParamX (v 0) (v 1), eulerParamY (v 0) (v 1), eulerParamZ (v 0) (v 1),
eulerParamW (v 0) (v 1)]` is nonzero. -/
theorem eulerParamVec_ne_zero {v : Fin 2 → ℚ} (hv : v ≠ 0) :
    (![eulerParamX (v 0) (v 1), eulerParamY (v 0) (v 1),
      eulerParamZ (v 0) (v 1), eulerParamW (v 0) (v 1)] : Fin 4 → ℚ) ≠ 0 := by
  by_cases hv0 : v 0 = 0
  · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv <| funext fun i ↦ by fin_cases i <;> assumption
    intro h0
    have hy0 : eulerParamY (v 0) (v 1) = 0 := congrFun h0 1
    rw [hv0, eulerParamY_def] at hy0
    norm_num at hy0
    exact hv1 hy0
  · intro h0
    have hz0 : eulerParamZ (v 0) (v 1) = 0 := congrFun h0 2
    have hscale : eulerParamZ (v 0) (v 1) = v 0 ^ 7 * eulerParamZ 1 (v 1 / v 0) := by
      have h1 : v 0 = v 0 * 1 := (mul_one _).symm
      have h2 : v 1 = v 0 * (v 1 / v 0) := (mul_div_cancel₀ _ hv0).symm
      conv_lhs => rw [h1, h2]
      exact eulerParamZ_mul (v 0) 1 (v 1 / v 0)
    rw [hscale] at hz0
    exact mul_ne_zero (pow_ne_zero 7 hv0) (eulerParamZ_one_ne_zero (v 1 / v 0)) hz0

private lemma eulerParamVec_smul (c : ℚ) (v : Fin 2 → ℚ) :
    (![eulerParamX ((c • v) 0) ((c • v) 1), eulerParamY ((c • v) 0) ((c • v) 1),
      eulerParamZ ((c • v) 0) ((c • v) 1), eulerParamW ((c • v) 0) ((c • v) 1)] : Fin 4 → ℚ) =
      c ^ 7 • ![eulerParamX (v 0) (v 1), eulerParamY (v 0) (v 1),
        eulerParamZ (v 0) (v 1), eulerParamW (v 0) (v 1)] := by
  ext i
  fin_cases i
  · exact eulerParamX_mul c (v 0) (v 1)
  · exact eulerParamY_mul c (v 0) (v 1)
  · exact eulerParamZ_mul c (v 0) (v 1)
  · exact eulerParamW_mul c (v 0) (v 1)

private lemma eulerProjCurve_lift_eq (a b : { v : Fin 2 → ℚ // v ≠ 0 }) (c : ℚ)
    (hc : (a : Fin 2 → ℚ) = c • (b : Fin 2 → ℚ)) :
    Projectivization.mk ℚ
        ![eulerParamX (a.1 0) (a.1 1), eulerParamY (a.1 0) (a.1 1),
          eulerParamZ (a.1 0) (a.1 1), eulerParamW (a.1 0) (a.1 1)]
        (eulerParamVec_ne_zero a.2) =
      Projectivization.mk ℚ
        ![eulerParamX (b.1 0) (b.1 1), eulerParamY (b.1 0) (b.1 1),
          eulerParamZ (b.1 0) (b.1 1), eulerParamW (b.1 0) (b.1 1)]
        (eulerParamVec_ne_zero b.2) := by
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨c ^ 7, by simpa [hc] using (eulerParamVec_smul c b.1).symm⟩

/-- Euler's projective rational curve morphism `ℙ¹(ℚ) → ℙ³(ℚ)` induced by the homogeneous
degree-$7$ forms `(eulerParamX, eulerParamY, eulerParamZ, eulerParamW)`. -/
def eulerProjCurve : ℙ ℚ (Fin 2 → ℚ) → ℙ ℚ (Fin 4 → ℚ) :=
  Projectivization.lift
    (fun v ↦ Projectivization.mk ℚ
      ![eulerParamX (v.1 0) (v.1 1), eulerParamY (v.1 0) (v.1 1),
        eulerParamZ (v.1 0) (v.1 1), eulerParamW (v.1 0) (v.1 1)]
      (eulerParamVec_ne_zero v.2))
    eulerProjCurve_lift_eq

/-- Definitional characterization of `DiophantineTuple.eulerProjCurve` via `Projectivization.lift`
on homogeneous representatives. -/
theorem eulerProjCurve_def (q : ℙ ℚ (Fin 2 → ℚ)) :
    eulerProjCurve q =
      Projectivization.mk ℚ
        ![eulerParamX (q.rep 0) (q.rep 1), eulerParamY (q.rep 0) (q.rep 1),
          eulerParamZ (q.rep 0) (q.rep 1), eulerParamW (q.rep 0) (q.rep 1)]
        (eulerParamVec_ne_zero q.rep_ne_zero) := by
  conv_lhs => rw [← q.mk_rep]
  rfl

/-- Evaluation of `eulerProjCurve` on homogeneous coordinates `Projectivization.mk ℚ v hv`. -/
@[simp, grind =]
theorem eulerProjCurve_mk (v : Fin 2 → ℚ) (hv : v ≠ 0) :
    eulerProjCurve (Projectivization.mk ℚ v hv) =
      Projectivization.mk ℚ
        ![eulerParamX (v 0) (v 1), eulerParamY (v 0) (v 1),
          eulerParamZ (v 0) (v 1), eulerParamW (v 0) (v 1)]
        (eulerParamVec_ne_zero hv) := by
  rfl

/-- Every point on `eulerProjCurve` lies on the quartic Euler surface `eulerSurface ℚ`. -/
theorem eulerProjCurve_mem_eulerSurface (q : ℙ ℚ (Fin 2 → ℚ)) :
    eulerProjCurve q ∈ eulerSurface ℚ := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [eulerProjCurve_mk, mem_eulerSurface_mk_iff]
    exact eulerParam_quartic_identity (v 0) (v 1)

end ProjectiveCurve

/-! ### Part 3: Specialization $(\alpha, \beta) = (1, t)$ and explicit factored formulas -/

section AffineSpecialization

/-- Coordinate vector of Euler's rational curve specialized at `(α, β) = (1, t)`:
`![t^6 + 3 t^5 - 2 t^4 + t^2 + 1, t (t^6 + t^4 - 2 t^2 - 3 t + 1),
t^6 - 3 t^5 - 2 t^4 + t^2 + 1, t (t^6 + t^4 - 2 t^2 + 3 t + 1)]`. -/
def eulerCurveVec (t : ℚ) : Fin 4 → ℚ :=
  ![t ^ 6 + 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1,
    t * (t ^ 6 + t ^ 4 - 2 * t ^ 2 - 3 * t + 1),
    t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1,
    t * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1)]

/-- Definitional unfolding of `DiophantineTuple.eulerCurveVec`. -/
theorem eulerCurveVec_def (t : ℚ) :
    eulerCurveVec t =
      ![t ^ 6 + 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1,
        t * (t ^ 6 + t ^ 4 - 2 * t ^ 2 - 3 * t + 1),
        t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1,
        t * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1)] := by
  rfl

/-- `eulerCurveVec t` coincides with `![eulerParamX 1 t, eulerParamY 1 t, eulerParamZ 1 t,
eulerParamW 1 t]`. -/
theorem eulerCurveVec_eq_eulerParam (t : ℚ) :
    eulerCurveVec t =
      ![eulerParamX 1 t, eulerParamY 1 t, eulerParamZ 1 t, eulerParamW 1 t] := by
  rw [eulerCurveVec_def, eulerParamX_def, eulerParamY_def, eulerParamZ_def, eulerParamW_def]
  ext i
  fin_cases i <;> dsimp <;> ring

/-- For every `t : ℚ`, the specialized coordinate vector `eulerCurveVec t` is nonzero. -/
theorem eulerCurveVec_ne_zero (t : ℚ) : eulerCurveVec t ≠ 0 := by
  rw [eulerCurveVec_eq_eulerParam]
  exact eulerParamVec_ne_zero (v := ![1, t]) (fun h ↦ one_ne_zero (congrFun h 0))

/-- Projective point `[X(t) : Y(t) : Z(t) : W(t)] ∈ ℙ ℚ (Fin 4 → ℚ)` obtained by specializing
Euler's classical parametrization at `(α, β) = (1, t)`. -/
def eulerCurvePoint (t : ℚ) : ℙ ℚ (Fin 4 → ℚ) :=
  Projectivization.mk ℚ (eulerCurveVec t) (eulerCurveVec_ne_zero t)

/-- Definitional unfolding of `DiophantineTuple.eulerCurvePoint`. -/
theorem eulerCurvePoint_def (t : ℚ) :
    eulerCurvePoint t = Projectivization.mk ℚ (eulerCurveVec t) (eulerCurveVec_ne_zero t) := by
  rfl

/-- `eulerCurvePoint t` is the image of `[1 : t] ∈ ℙ ℚ (Fin 2 → ℚ)` under `eulerProjCurve`. -/
theorem eulerCurvePoint_eq_eulerProjCurve (t : ℚ) :
    eulerCurvePoint t =
      eulerProjCurve (Projectivization.mk ℚ ![1, t] (fun h ↦ one_ne_zero (congrFun h 0))) := by
  rw [eulerCurvePoint_def, eulerProjCurve_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by simp [eulerCurveVec_eq_eulerParam]⟩

/-- For every `t : ℚ`, `eulerCurvePoint t` lies on the Euler surface `eulerSurface ℚ`. -/
theorem eulerCurvePoint_mem_eulerSurface (t : ℚ) :
    eulerCurvePoint t ∈ eulerSurface ℚ := by
  rw [eulerCurvePoint_eq_eulerProjCurve]
  exact eulerProjCurve_mem_eulerSurface _

/-- Explicit factored rational formula `a(t)` for the first element of Euler's parametric quartic
quadruple family (regular for all `t ≠ 0`). -/
def eulerCurveFactoredA (t : ℚ) : ℚ :=
  -((t - 1) * (t + 1) * (t ^ 2 + 1) * (t ^ 4 + 1) * (t ^ 2 - t - 1) * (t ^ 2 + t - 1) *
      (t ^ 4 - t ^ 2 + 1) * (t ^ 6 + 4 * t ^ 4 - 6 * t ^ 3 + 4 * t ^ 2 + 1) *
      (t ^ 6 + 4 * t ^ 4 + 6 * t ^ 3 + 4 * t ^ 2 + 1) /
    (t ^ 2 * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1) ^ 2 *
      (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2))

/-- Definitional unfolding of `DiophantineTuple.eulerCurveFactoredA`. -/
theorem eulerCurveFactoredA_def (t : ℚ) :
    eulerCurveFactoredA t =
      -((t - 1) * (t + 1) * (t ^ 2 + 1) * (t ^ 4 + 1) * (t ^ 2 - t - 1) * (t ^ 2 + t - 1) *
          (t ^ 4 - t ^ 2 + 1) * (t ^ 6 + 4 * t ^ 4 - 6 * t ^ 3 + 4 * t ^ 2 + 1) *
          (t ^ 6 + 4 * t ^ 4 + 6 * t ^ 3 + 4 * t ^ 2 + 1) /
        (t ^ 2 * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1) ^ 2 *
          (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2)) := by
  rfl

/-- Explicit factored rational formula `b(t)` for the second element of Euler's parametric quartic
quadruple family (regular for all `t : ℚ`). -/
def eulerCurveFactoredB (t : ℚ) : ℚ :=
  -(t ^ 2 * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1) ^ 2 /
    (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2)

/-- Definitional unfolding of `DiophantineTuple.eulerCurveFactoredB`. -/
theorem eulerCurveFactoredB_def (t : ℚ) :
    eulerCurveFactoredB t =
      -(t ^ 2 * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1) ^ 2 /
        (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2) := by
  rfl

/-- Explicit factored rational formula `c(t)` for the third element of Euler's parametric quartic
quadruple family (matching `eulerMapC (eulerCurvePoint t)` for all `t ≠ 0`). -/
def eulerCurveFactoredC (t : ℚ) : ℚ :=
  -(24 * t ^ 3 * (t ^ 2 + 1) * (t ^ 4 + 3 * t ^ 2 + 1) * (t ^ 6 - 2 * t ^ 4 + t ^ 2 + 1) *
      (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 1) /
    ((t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1) ^ 2 *
      (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2))

/-- Definitional unfolding of `DiophantineTuple.eulerCurveFactoredC`. -/
theorem eulerCurveFactoredC_def (t : ℚ) :
    eulerCurveFactoredC t =
      -(24 * t ^ 3 * (t ^ 2 + 1) * (t ^ 4 + 3 * t ^ 2 + 1) * (t ^ 6 - 2 * t ^ 4 + t ^ 2 + 1) *
          (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 1) /
        ((t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1) ^ 2 *
          (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2)) := by
  rfl

/-- Explicit factored rational formula `d(t)` for the fourth element of Euler's parametric quartic
quadruple family (regular for all `t ≠ 0`). -/
def eulerCurveFactoredD (t : ℚ) : ℚ :=
  (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2 /
    (t ^ 2 * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1) ^ 2)

/-- Definitional unfolding of `DiophantineTuple.eulerCurveFactoredD`. -/
theorem eulerCurveFactoredD_def (t : ℚ) :
    eulerCurveFactoredD t =
      (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2 /
        (t ^ 2 * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1) ^ 2) := by
  rfl

/-- Parametric family of finite subsets `{a(t), b(t), c(t), d(t)} ⊆ ℚ` obtained by composing
`eulerCurvePoint` with `eulerMapQuadruple` (regular on the locus `t ≠ 0` where `W(t) ≠ 0`). -/
noncomputable def eulerCurveQuadruple (t : ℚ) : Finset ℚ :=
  eulerMapQuadruple (eulerCurvePoint t)

/-- Definitional unfolding of `DiophantineTuple.eulerCurveQuadruple`. -/
theorem eulerCurveQuadruple_def (t : ℚ) :
    eulerCurveQuadruple t = eulerMapQuadruple (eulerCurvePoint t) := by
  rfl

/-! #### Nonvanishing of polynomial factors along Euler's rational curve -/

private lemma eulerCurve_polyX_ne_zero (t : ℚ) :
    t ^ 6 + 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1 ≠ 0 := by
  have h := aeval_rat_ne_zero_of_monic
    (p := Polynomial.X ^ 6 + 3 * Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1)
    (by monicity!) (by simp) (by norm_num) (by norm_num) t
  simpa [map_ofNat] using h

private lemma eulerCurve_polyYf_ne_zero (t : ℚ) :
    t ^ 6 + t ^ 4 - 2 * t ^ 2 - 3 * t + 1 ≠ 0 := by
  have h := aeval_rat_ne_zero_of_monic
    (p := Polynomial.X ^ 6 + Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 - 3 * Polynomial.X + 1)
    (by monicity!) (by simp) (by norm_num) (by norm_num) t
  simpa [map_ofNat] using h

private lemma eulerCurve_polyZ_ne_zero (t : ℚ) :
    t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1 ≠ 0 := by
  have h := aeval_rat_ne_zero_of_monic
    (p := Polynomial.X ^ 6 - 3 * Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1)
    (by monicity!) (by simp) (by norm_num) (by norm_num) t
  simpa [map_ofNat] using h

private lemma eulerCurve_polyWf_ne_zero (t : ℚ) :
    t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1 ≠ 0 := by
  have h := aeval_rat_ne_zero_of_monic
    (p := Polynomial.X ^ 6 + Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1)
    (by monicity!) (by simp) (by norm_num) (by norm_num) t
  simpa [map_ofNat] using h

private lemma eulerCurve_polyXYSub_ne_zero (t : ℚ) :
    t ^ 7 - t ^ 6 - 2 * t ^ 5 + 2 * t ^ 4 - 2 * t ^ 3 - 4 * t ^ 2 + t - 1 ≠ 0 := by
  have h := aeval_rat_ne_zero_of_monic
    (p := Polynomial.X ^ 7 - Polynomial.X ^ 6 - 2 * Polynomial.X ^ 5 + 2 * Polynomial.X ^ 4 -
      2 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 2 + Polynomial.X - 1)
    (by monicity!) (by simp) (by norm_num) (by norm_num) t
  simpa [map_ofNat] using h

private lemma eulerCurve_polyXYAdd_ne_zero (t : ℚ) :
    t ^ 7 + t ^ 6 + 4 * t ^ 5 - 2 * t ^ 4 - 2 * t ^ 3 - 2 * t ^ 2 + t + 1 ≠ 0 := by
  have h := aeval_rat_ne_zero_of_monic
    (p := Polynomial.X ^ 7 + Polynomial.X ^ 6 + 4 * Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 -
      2 * Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + Polynomial.X + 1)
    (by monicity!) (by simp) (by norm_num) (by norm_num) t
  simpa [map_ofNat] using h

private lemma eulerCurve_polyXWSubQuot_ne_zero (t : ℚ) :
    t ^ 6 - 2 * t ^ 4 - 2 * t ^ 2 + 1 ≠ 0 := by
  have h := aeval_rat_ne_zero_of_monic
    (p := Polynomial.X ^ 6 - 2 * Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + 1)
    (by monicity!) (by simp) (by norm_num) (by norm_num) t
  simpa [map_ofNat] using h

private lemma eulerCurve_polyXWAddQuot_ne_zero (t : ℚ) :
    t ^ 6 + 4 * t ^ 4 - 6 * t ^ 3 + 4 * t ^ 2 + 1 ≠ 0 := by
  have h := aeval_rat_ne_zero_of_monic
    (p := Polynomial.X ^ 6 + 4 * Polynomial.X ^ 4 - 6 * Polynomial.X ^ 3 + 4 * Polynomial.X ^ 2 + 1)
    (by monicity!) (by simp) (by norm_num) (by norm_num) t
  simpa [map_ofNat] using h

private lemma eulerCurve_polyYWAddQuot_ne_zero (t : ℚ) :
    t ^ 6 + t ^ 4 - 2 * t ^ 2 + 1 ≠ 0 := by
  have h := aeval_rat_ne_zero_of_monic
    (p := Polynomial.X ^ 6 + Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + 1)
    (by monicity!) (by simp) (by norm_num) (by norm_num) t
  simpa [map_ofNat] using h

/-! #### Agreement of the projective Euler-surface map with the factored formulas -/

/-- Away from the pole `t = 0` (`W(0) = 0`), `eulerMapA` evaluated at `eulerCurvePoint t` equals
the factored formula `eulerCurveFactoredA t`. -/
theorem eulerMapA_eulerCurvePoint {t : ℚ} (ht : t ≠ 0) :
    eulerMapA (eulerCurvePoint t) = eulerCurveFactoredA t := by
  rw [eulerCurvePoint_def, eulerMapA_mk, eulerCurveVec_def, eulerCurveFactoredA_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val]
  have hz : t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1 ≠ 0 := eulerCurve_polyZ_ne_zero t
  have hwf : t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1 ≠ 0 := eulerCurve_polyWf_ne_zero t
  rw [← neg_div,
    div_eq_div_iff
      (mul_ne_zero (pow_ne_zero 2 hz) (pow_ne_zero 2 (mul_ne_zero ht hwf)))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 2 hwf)) (pow_ne_zero 2 hz))]
  ring

/-- `eulerMapB` evaluated at `eulerCurvePoint t` equals the factored formula
`eulerCurveFactoredB t` for every `t : ℚ` (the denominator `Z(t)^2` never vanishes on `ℚ`). -/
@[simp, grind =]
theorem eulerMapB_eulerCurvePoint (t : ℚ) :
    eulerMapB (eulerCurvePoint t) = eulerCurveFactoredB t := by
  rw [eulerCurvePoint_def, eulerMapB_mk, eulerCurveVec_def, eulerCurveFactoredB_def]
  simp only [Matrix.cons_val]
  rw [mul_pow]

/-- Away from the pole `t = 0` (`W(0) = 0`), `eulerMapC` evaluated at `eulerCurvePoint t` equals
the factored formula `eulerCurveFactoredC t`. -/
theorem eulerMapC_eulerCurvePoint {t : ℚ} (ht : t ≠ 0) :
    eulerMapC (eulerCurvePoint t) = eulerCurveFactoredC t := by
  rw [eulerCurvePoint_def, eulerMapC_mk, eulerCurveVec_def, eulerCurveFactoredC_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val]
  have hz : t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1 ≠ 0 := eulerCurve_polyZ_ne_zero t
  have hwf : t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1 ≠ 0 := eulerCurve_polyWf_ne_zero t
  rw [← neg_div,
    div_eq_div_iff
      (mul_ne_zero (pow_ne_zero 2 hz) (pow_ne_zero 2 (mul_ne_zero ht hwf)))
      (mul_ne_zero (pow_ne_zero 2 hwf) (pow_ne_zero 2 hz))]
  ring

/-- Away from the pole `t = 0` (`W(0) = 0`), `eulerMapD` evaluated at `eulerCurvePoint t` equals
the factored formula `eulerCurveFactoredD t`. -/
theorem eulerMapD_eulerCurvePoint {t : ℚ} (ht : t ≠ 0) :
    eulerMapD (eulerCurvePoint t) = eulerCurveFactoredD t := by
  rw [eulerCurvePoint_def, eulerMapD_mk, eulerCurveVec_def, eulerCurveFactoredD_def]
  simp only [Matrix.cons_val]
  have hwf : t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1 ≠ 0 := eulerCurve_polyWf_ne_zero t
  rw [div_eq_div_iff
    (pow_ne_zero 2 (mul_ne_zero ht hwf))
    (mul_ne_zero (pow_ne_zero 2 ht) (pow_ne_zero 2 hwf))]
  ring

/-- Away from the pole `t = 0` (`W(0) = 0`), `eulerCurveQuadruple t` equals the four-element
expression `{eulerCurveFactoredA t, eulerCurveFactoredB t, eulerCurveFactoredC t,
eulerCurveFactoredD t}`. -/
theorem eulerCurveQuadruple_eq_factored {t : ℚ} (ht : t ≠ 0) :
    eulerCurveQuadruple t =
      {eulerCurveFactoredA t, eulerCurveFactoredB t,
        eulerCurveFactoredC t, eulerCurveFactoredD t} := by
  rw [← eulerMapA_eulerCurvePoint ht, ← eulerMapB_eulerCurvePoint,
    ← eulerMapC_eulerCurvePoint ht, ← eulerMapD_eulerCurvePoint ht,
    eulerCurveQuadruple_def, eulerCurvePoint_def, eulerMapQuadruple_mk,
    eulerMapA_mk, eulerMapB_mk, eulerMapC_mk, eulerMapD_mk]

end AffineSpecialization

/-! ### Part 4: Exact exceptional set and infinitude of quartic rational Diophantine quadruples -/

section ExceptionalSetAndInfinitude

private lemma isZWNonzero_eulerCurvePoint_of_ne_zero {t : ℚ} (ht : t ≠ 0) :
    IsZWNonzero (eulerCurvePoint t) := by
  rw [eulerCurvePoint_def, isZWNonzero_mk_iff, eulerCurveVec_def]
  simp only [Matrix.cons_val]
  exact mul_ne_zero (eulerCurve_polyZ_ne_zero t)
    (mul_ne_zero ht (eulerCurve_polyWf_ne_zero t))

/-- Exact determination of the Zariski-open nondegeneracy condition along Euler's rational curve:
`IsEulerNondeg (eulerCurvePoint t)` holds if and only if `t ∉ {-1, 0, 1}`. -/
@[simp, grind =]
theorem isEulerNondeg_eulerCurvePoint_iff (t : ℚ) :
    IsEulerNondeg (eulerCurvePoint t) ↔ t ≠ -1 ∧ t ≠ 0 ∧ t ≠ 1 := by
  rw [eulerCurvePoint_def, isEulerNondeg_mk_iff, eulerCurveVec_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hXY :
      (t ^ 6 + 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2 -
          (t * (t ^ 6 + t ^ 4 - 2 * t ^ 2 - 3 * t + 1)) ^ 2 =
        -(t ^ 7 - t ^ 6 - 2 * t ^ 5 + 2 * t ^ 4 - 2 * t ^ 3 - 4 * t ^ 2 + t - 1) *
          (t ^ 7 + t ^ 6 + 4 * t ^ 5 - 2 * t ^ 4 - 2 * t ^ 3 - 2 * t ^ 2 + t + 1) := by
    ring
  have hXW :
      (t ^ 6 + 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2 -
          (t * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1)) ^ 2 =
        -(t - 1) * (t ^ 6 - 2 * t ^ 4 - 2 * t ^ 2 + 1) *
          (t + 1) * (t ^ 6 + 4 * t ^ 4 - 6 * t ^ 3 + 4 * t ^ 2 + 1) := by
    ring
  have hYW :
      (t * (t ^ 6 + t ^ 4 - 2 * t ^ 2 - 3 * t + 1)) ^ 2 -
          (t * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1)) ^ 2 =
        -12 * t ^ 3 * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 1) := by
    ring
  rw [hXY, hXW, hYW]
  have hXY_ne :
      -(t ^ 7 - t ^ 6 - 2 * t ^ 5 + 2 * t ^ 4 - 2 * t ^ 3 - 4 * t ^ 2 + t - 1) *
        (t ^ 7 + t ^ 6 + 4 * t ^ 5 - 2 * t ^ 4 - 2 * t ^ 3 - 2 * t ^ 2 + t + 1) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (eulerCurve_polyXYSub_ne_zero t)) (eulerCurve_polyXYAdd_ne_zero t)
  constructor
  · intro hnd
    refine ⟨?_, ?_, ?_⟩
    · intro htm1
      have hadd : t + 1 = 0 := by linear_combination htm1
      exact hnd (by simp [hadd])
    · rintro rfl
      exact hnd (by norm_num)
    · intro ht1
      have hsub : t - 1 = 0 := by linear_combination ht1
      exact hnd (by simp [hsub])
  · rintro ⟨htm1, ht0, ht1⟩
    have hsub : -(t - 1) ≠ 0 := neg_ne_zero.mpr (sub_ne_zero.mpr ht1)
    have hadd : t + 1 ≠ 0 := add_eq_zero_iff_eq_neg.not.mpr htm1
    have hXW_ne :
        -(t - 1) * (t ^ 6 - 2 * t ^ 4 - 2 * t ^ 2 + 1) *
          (t + 1) * (t ^ 6 + 4 * t ^ 4 - 6 * t ^ 3 + 4 * t ^ 2 + 1) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (mul_ne_zero hsub (eulerCurve_polyXWSubQuot_ne_zero t)) hadd)
        (eulerCurve_polyXWAddQuot_ne_zero t)
    have hYW_ne : -12 * t ^ 3 * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ht0))
        (eulerCurve_polyYWAddQuot_ne_zero t)
    have h4_ne :
        (t ^ 6 + 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) *
          (t * (t ^ 6 + t ^ 4 - 2 * t ^ 2 - 3 * t + 1)) *
          (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) *
          (t * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1)) ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (eulerCurve_polyX_ne_zero t)
            (mul_ne_zero ht0 (eulerCurve_polyYf_ne_zero t)))
          (eulerCurve_polyZ_ne_zero t))
        (mul_ne_zero ht0 (eulerCurve_polyWf_ne_zero t))
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h4_ne hXY_ne) hXW_ne) hYW_ne

/-- Away from the pole `t = 0` (`W(0) = 0`), `eulerCurveQuadruple t` is a quartic rational
Diophantine quadruple if and only if `t ≠ -1 ∧ t ≠ 1`. -/
theorem isPowerDiophantineTuple_eulerCurveQuadruple_iff {t : ℚ} (ht : t ≠ 0) :
    IsPowerDiophantineTuple 4 4 (eulerCurveQuadruple t) ↔ t ≠ -1 ∧ t ≠ 1 := by
  rw [eulerCurveQuadruple_def,
    isPowerDiophantineTuple_eulerMapQuadruple_iff
      (eulerCurvePoint_mem_eulerSurface t) (isZWNonzero_eulerCurvePoint_of_ne_zero ht),
    isEulerNondeg_eulerCurvePoint_iff, and_iff_right ht]

/-- Every rational parameter `t ∉ {-1, 0, 1}` produces a quartic rational Diophantine quadruple
`eulerCurveQuadruple t`. -/
theorem isPowerDiophantineTuple_eulerCurveQuadruple {t : ℚ}
    (ht_neg : t ≠ -1) (ht_zero : t ≠ 0) (ht_one : t ≠ 1) :
    IsPowerDiophantineTuple 4 4 (eulerCurveQuadruple t) :=
  (isPowerDiophantineTuple_eulerCurveQuadruple_iff ht_zero).mpr ⟨ht_neg, ht_one⟩

/-- Outside a finite exceptional subset `E ⊆ ℚ` (concretely `E = {-1, 0, 1}`), every rational
parameter `t ∉ E` yields a quartic rational Diophantine quadruple `eulerCurveQuadruple t`. -/
theorem exists_finite_exceptional_eulerCurveQuadruple :
    ∃ E : Set ℚ, E.Finite ∧ ∀ t : ℚ, t ∉ E →
      IsPowerDiophantineTuple 4 4 (eulerCurveQuadruple t) := by
  refine ⟨({-1, 0, 1} : Set ℚ), by simp, fun t ht ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  exact isPowerDiophantineTuple_eulerCurveQuadruple ht.1 ht.2.1 ht.2.2

private noncomputable def eulerCurveFiberPoly (y : ℚ) : Polynomial ℚ :=
  (Polynomial.X *
      (Polynomial.X ^ 6 + Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 + 3 * Polynomial.X + 1)) ^ 2 +
    Polynomial.C y *
      (Polynomial.X ^ 6 - 3 * Polynomial.X ^ 5 - 2 * Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1) ^ 2

private lemma eulerCurveFiberPoly_ne_zero (y : ℚ) : eulerCurveFiberPoly y ≠ 0 := by
  have hcoeff : (eulerCurveFiberPoly y).coeff 14 = 1 := by
    rw [eulerCurveFiberPoly]
    compute_degree!
  intro h0
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff.symm

private lemma finite_fiber_eulerMapB_eulerCurvePoint (y : ℚ) :
    {t : ℚ | eulerMapB (eulerCurvePoint t) = y}.Finite := by
  refine (eulerCurveFiberPoly y).roots.toFinset.finite_toSet.subset fun t ht ↦ ?_
  simp only [Set.mem_ofPred_eq, eulerMapB_eulerCurvePoint, eulerCurveFactoredB_def] at ht
  have hz2 : (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (eulerCurve_polyZ_ne_zero t)
  have hrel :
      (t * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1)) ^ 2 +
        y * (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2 = 0 := by
    have hdiv :
        t ^ 2 * (t ^ 6 + t ^ 4 - 2 * t ^ 2 + 3 * t + 1) ^ 2 /
          (t ^ 6 - 3 * t ^ 5 - 2 * t ^ 4 + t ^ 2 + 1) ^ 2 = -y := by
      linear_combination -ht
    rw [div_eq_iff hz2] at hdiv
    linear_combination hdiv
  have hroot : Polynomial.IsRoot (eulerCurveFiberPoly y) t := by
    simpa [Polynomial.IsRoot, eulerCurveFiberPoly] using hrel
  simpa [Polynomial.mem_roots (eulerCurveFiberPoly_ne_zero y)] using hroot

private lemma finite_fiber_eulerCurveQuadruple (S : Finset ℚ) :
    {t : ℚ | t ≠ 0 ∧ eulerCurveQuadruple t = S}.Finite := by
  refine (S.finite_toSet.biUnion fun y _ ↦ finite_fiber_eulerMapB_eulerCurvePoint y).subset ?_
  rintro t ⟨ht0, rfl⟩
  simp only [Set.mem_iUnion, Finset.mem_coe, Set.mem_ofPred_eq]
  refine ⟨eulerMapB (eulerCurvePoint t), ?_, rfl⟩
  rw [eulerCurveQuadruple_eq_factored ht0, eulerMapB_eulerCurvePoint]
  simp

/-- There exist infinitely many quartic rational Diophantine quadruples. -/
theorem infinite_quartic_rational_diophantine_quadruples :
    {S : Finset ℚ | IsPowerDiophantineTuple 4 4 S}.Infinite := by
  intro hfin
  let T : Set ℚ := Set.range fun n : ℕ ↦ (n : ℚ) + 2
  have hT_inf : T.Infinite :=
    Set.infinite_range_of_injective fun m n hmn ↦ Nat.cast_injective (add_right_cancel hmn)
  have hT_sub :
      T ⊆ ⋃ S ∈ {S : Finset ℚ | IsPowerDiophantineTuple 4 4 S},
        {t : ℚ | t ≠ 0 ∧ eulerCurveQuadruple t = S} := by
    rintro t ⟨n, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    have hn : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    refine ⟨eulerCurveQuadruple ((n : ℚ) + 2), ?_, by linarith, rfl⟩
    exact isPowerDiophantineTuple_eulerCurveQuadruple
      (by linarith) (by linarith) (by linarith)
  exact hT_inf ((hfin.biUnion fun S _ ↦ finite_fiber_eulerCurveQuadruple S).subset hT_sub)

end ExceptionalSetAndInfinitude

end Papers.arxiv_2604_19140.DiophantineTuple
