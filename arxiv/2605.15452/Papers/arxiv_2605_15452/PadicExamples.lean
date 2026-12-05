module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Müller, "Explicitly combing hedgehogs
   over fields of Stufe 4", arXiv:2605.15452 (2026-05-14), https://arxiv.org/abs/2605.15452.
   Original paper copyright (c) 2026 Peter Müller, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Papers.arxiv_2605_15452.StufeFourMatrix

import Mathlib.NumberTheory.Padics.Hensel
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo

/-!
# Explicit Sphere Row Completions and Stufe over `p`-Adic Fields and `2`-Adic Integers

This module formalizes the arithmetic applications and explicit quadratic-integer construction
for completing the unimodular sphere coordinate row $(x, y, z)$ to $\mathrm{SL}_3$ over $p$-adic
fields $\mathbb{Q}_p$ and the $2$-adic integers $\mathbb{Z}_2$:

1. **Odd-$p$-adic Stufe dichotomy and Zannier's completion**: for every odd prime $p$,
   `Ring.stufe ℚ_[p] ≤ 2` (`= 1` when $p \equiv 1 \pmod{4}$ and `= 2` when $p \equiv 3 \pmod{4}$,
   witnessed at $p = 5$ and $p = 3$), yielding an explicit $\mathrm{SL}_3(\mathbb{Q}_p[x, y, z])$
   completion of $(x, y, z)$.
2. **Explicit determinant-$5$ matrix over $\mathbb{Z}[\sqrt{-7}]$**: over `ℤ√(-7)` ($\omega =
   \sqrt{-7}$), `muellerSevenPolyMatrix` satisfies $\det(M) - 5 = (\omega X_0 - \omega X_1 +
   3 X_2 + 5)(X_0^2 + X_1^2 + X_2^2 - 1)$, so its quotient `muellerSevenMatrix` over
   `SphereCoordRing (ℤ√(-7))` has first row $(x, y, z)$ and determinant $5$.
3. **$2$-adic integer completion and Stufe $4$ of $\mathbb{Z}_2$ and $\mathbb{Q}_2$**: Hensel's
   lemma constructs $\omega \in \mathbb{Z}_2$ with $\omega^2 = -7$ and $\mathbb{Z}[\sqrt{-7}]
   \hookrightarrow \mathbb{Z}_2$; dividing row $1$ by $5 \in \mathbb{Z}_2^\times$ gives explicit
   $\mathrm{SL}_3$ completions over $\mathbb{Z}_2$ and $\mathbb{Q}_2$, and $(\omega/7, 1,
   3\omega/7, 2\omega/7)$ with $(-1, -1)_2 = -1$ proves `Ring.stufe ℚ_[2] = Ring.stufe ℤ_[2] = 4`.

## Main declarations

- `neg_one_mem_sumSqBounded_two_padic_of_ne_two`, `stufe_padic_le_two_of_ne_two`,
  `isSquare_neg_one_padic_iff_mod_four_eq_one`, `stufe_padic_eq_one_of_mod_four_eq_one`,
  `stufe_padic_eq_two_of_mod_four_eq_three`, `stufe_padic_three`, `stufe_padic_five`,
  `stufe_padic_five_ne_two`, `exists_sl3_sphereCoordRow_padic_of_ne_two`,
  `isCompletableRow_sphereCoordRow_padic_of_ne_two`: odd-$p$-adic Stufe dichotomy, concrete prime
  witnesses, and Zannier's odd-$p$-adic $\mathrm{SL}_3$ completion.
- `muellerSevenPolyMatrix`, `det_muellerSevenPolyMatrix_sub_five`,
  `spherePoly_dvd_det_muellerSevenPolyMatrix_sub_five`, `muellerSevenMatrix`,
  `muellerSevenMatrix_row_zero`, `map_sphereQuotMk_muellerSevenPolyMatrix`,
  `det_muellerSevenMatrix`, `det_muellerSevenMatrix_eq_algebraMap`: explicit matrices over
  `ℤ√(-7)` and the determinant-$5$ identity.
- `exists_sq_eq_neg_seven_padicInt_two`, `padicIntTwoSqrtNegSeven`, `sq_padicIntTwoSqrtNegSeven`,
  `zsqrtdNegSevenToPadicIntTwo`, `zsqrtdNegSevenToPadicIntTwo_injective`,
  `isUnit_five_padicInt_two`, `isUnit_seven_padicInt_two`, `padicIntTwoMuellerMatrix`,
  `det_padicIntTwoMuellerMatrix`, `padicIntTwoSL3`, `padicIntTwoSL3_row_zero`,
  `exists_sl3_sphereCoordRow_padicInt_two`, `isCompletableRow_sphereCoordRow_padicInt_two`,
  `padicTwoSL3`, `padicTwoSL3_row_zero`, `exists_sl3_sphereCoordRow_padic_two`,
  `isCompletableRow_sphereCoordRow_padic_two`: $2$-adic Hensel root $\sqrt{-7} \in \mathbb{Z}_2$,
  embedding $\mathbb{Z}[\sqrt{-7}] \hookrightarrow \mathbb{Z}_2$, and explicit $\mathrm{SL}_3$
  completions over $\mathbb{Z}_2$ and $\mathbb{Q}_2$.
- `padicIntTwoFourSqTuple`, `sum_sq_padicIntTwoFourSqTuple`,
  `neg_one_mem_sumSqBounded_four_padicInt_two`, `stufe_padicInt_two_le_four`,
  `stufe_padic_two_le_four`, `not_neg_one_mem_sumSqBounded_two_padic_two`,
  `not_stufe_padic_two_le_two`, `stufe_padic_two`, `stufe_padicInt_two`: exact Stufe $4$ of
  $\mathbb{Q}_2$ and $\mathbb{Z}_2$.
- `padicTwoSqrtNegSeven`, `sq_padicTwoSqrtNegSeven`, `sum_four_sq_padicTwoSqrtNegSeven`,
  `muellerDetScalar_padicTwoSqrtNegSeven`, `det_muellerMatrix_padicTwoSqrtNegSeven`,
  `det_muellerMatrix_padic_two_ne_printed`, `scaleRowsOneTwo`,
  `scaleRowsOneTwo_muellerMatrix_padicTwoSqrtNegSeven`,
  `exists_isNowhereVanishingAlgVecField_algClosure_padic_two`: specialization of `muellerMatrix` at
  $(\omega / 7, 1, 3\omega / 7, 2\omega / 7) \in \mathbb{Q}_2^4$, Stufe-$4$ sign comparison, row
  rescaling to `padicIntTwoMuellerMatrix`, and nowhere-vanishing tangent vector field on
  $S(\overline{\mathbb{Q}_2})$.

## Source correspondence

- `combing.tex` (`arXiv:2605.15452`), Abstract (lines 69–72) and
  Section 1.1 (lines 95–97, 107–116): odd-$p$-adic Stufe and Zannier's $\mathrm{SL}_3$ completion
  (`stufe_padic_le_two_of_ne_two`, `stufe_padic_eq_one_of_mod_four_eq_one`,
  `stufe_padic_eq_two_of_mod_four_eq_three`, `exists_sl3_sphereCoordRow_padic_of_ne_two`).
- `combing.tex` (`arXiv:2605.15452`), Theorem 1.3 (`\label{theo7}`,
  lines 177–190) and Section 2 (`\label{proof}`, lines 275–286): determinant-$5$ matrix over
  $\mathbb{Z}[\sqrt{-7}][x, y, z]$ (`muellerSevenPolyMatrix`, `det_muellerSevenPolyMatrix_sub_five`,
  `spherePoly_dvd_det_muellerSevenPolyMatrix_sub_five`, `muellerSevenMatrix`,
  `det_muellerSevenMatrix`).
- `combing.tex` (`arXiv:2605.15452`), Section 1.1 (lines 118–119,
  170–176, 191–195) and Section 1.2 (lines 197–220): $\mathbb{Z}[1/5, \sqrt{-7}] \subset
  \mathbb{Z}_2$, specialization $(\omega / 7, 1, 3\omega / 7, 2\omega / 7)$ of Theorem
  `\label{theo}` into Theorem `\label{theo7}`, explicit completion in
  $\mathrm{SL}_3(\mathbb{Z}_2[x, y, z])$, Stufe $4$ of $\mathbb{Q}_2$ and $\mathbb{Z}_2$, and
  combing $S(\overline{\mathbb{Q}_2})$ (`padicIntTwoSqrtNegSeven`, `zsqrtdNegSevenToPadicIntTwo`,
  `padicIntTwoSL3`, `exists_sl3_sphereCoordRow_padicInt_two`, `stufe_padic_two`,
  `stufe_padicInt_two`, `scaleRowsOneTwo_muellerMatrix_padicTwoSqrtNegSeven`,
  `exists_isNowhereVanishingAlgVecField_algClosure_padic_two`).

## Formalization Notes

- **Odd-$p$-adic Stufe phrasing (`combing.tex`, Section 1.1, line 107)**: Line 107 states that
  $\mathbb{Q}_p$ has Stufe $2$ for odd $p$. For $p \equiv 1 \pmod{4}$, $-1$ is a square in
  $\mathbb{Q}_p$ so `Ring.stufe ℚ_[p] = 1` (`stufe_padic_eq_one_of_mod_four_eq_one`,
  `stufe_padic_five`, `stufe_padic_five_ne_two`), while `Ring.stufe ℚ_[p] = 2` holds for
  $p \equiv 3 \pmod{4}$ (`stufe_padic_eq_two_of_mod_four_eq_three`, `stufe_padic_three`); the upper
  bound `Ring.stufe ℚ_[p] ≤ 2` (`stufe_padic_le_two_of_ne_two`) holds for all odd primes $p$.
- **Stufe-$4$ sign comparison for Theorem `\label{theo}` (`combing.tex`, line 153)**: Over
  $\mathbb{Q}_2$ (`Ring.stufe ℚ_[2] = 4`) at $(\omega / 7, 1, 3\omega / 7, 2\omega / 7)$,
  `muellerMatrix` has determinant $-20 / 343$ rather than $+20 / 343$
  (`det_muellerMatrix_padicTwoSqrtNegSeven`, `det_muellerMatrix_padic_two_ne_printed`).
-/

public section

namespace Papers.arxiv_2605_15452

/-! ### 1. Odd-`p`-adic Stufe dichotomy and Zannier's completion -/

section OddPadic

/-- Primality of $5$ packaged as a scoped `Fact` instance so `ℚ_[5]` can be written inside
`Papers.arxiv_2605_15452`. -/
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private lemma not_intCast_dvd_neg_one_of_prime (p : ℕ) [Fact p.Prime] : ¬ (p : ℤ) ∣ (-1 : ℤ) := by
  rw [dvd_neg]
  exact_mod_cast (Fact.out : p.Prime).not_dvd_one

/-- For every odd prime $p$, $-1$ is a sum of two squares in $\mathbb{Q}_p$. -/
theorem neg_one_mem_sumSqBounded_two_padic_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (-1 : ℚ_[p]) ∈ Ring.sumSqBounded ℚ_[p] 2 := by
  have hm : ¬ (p : ℤ) ∣ (-1 : ℤ) := not_intCast_dvd_neg_one_of_prime p
  have hhilb := TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one (p := p) hp hm hm
  obtain ⟨a, b, hab⟩ := (TauCeti.hilbertSymbol_eq_one_iff _ _).mp hhilb
  simp only [Units.val_mk0, Int.cast_neg, Int.cast_one] at hab
  exact Ring.mem_sumSqBounded_two_iff.mpr ⟨a, b, by linear_combination hab⟩

/-- Every odd-$p$-adic field $\mathbb{Q}_p$ ($p \neq 2$) has Stufe at most $2$. -/
theorem stufe_padic_le_two_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Ring.stufe ℚ_[p] ≤ 2 :=
  (Ring.stufe_le_nat_iff (R := ℚ_[p]) (m := 2) (by decide)).mpr
    (neg_one_mem_sumSqBounded_two_padic_of_ne_two hp)

/-- For an odd prime $p$, $-1$ is a square in $\mathbb{Q}_p$ if and only if
$p \equiv 1 \pmod{4}$. -/
theorem isSquare_neg_one_padic_iff_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    IsSquare (-1 : ℚ_[p]) ↔ p % 4 = 1 := by
  have hm : ¬ (p : ℤ) ∣ (-1 : ℤ) := not_intCast_dvd_neg_one_of_prime p
  have hleg := TauCeti.Padic.isSquare_intCast_iff_legendreSym_eq_one (p := p) hp hm
  simp only [Int.cast_neg, Int.cast_one] at hleg
  have hne : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_neg, Int.cast_one, neg_ne_zero]
    exact one_ne_zero
  rw [hleg, legendreSym.eq_one_iff p hne, Int.cast_neg, Int.cast_one,
    ZMod.exists_sq_eq_neg_one_iff]
  have hodd : p % 2 = 1 := ((Fact.out : p.Prime).eq_two_or_odd).resolve_left hp
  omega

/-- If $p$ is a prime with $p \equiv 1 \pmod{4}$, then $\mathbb{Q}_p$ has Stufe $1$. -/
theorem stufe_padic_eq_one_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    Ring.stufe ℚ_[p] = 1 := by
  have hp2 : p ≠ 2 := by omega
  exact Ring.stufe_eq_one_iff_isSquare_neg_one.mpr
    ((isSquare_neg_one_padic_iff_mod_four_eq_one hp2).mpr hp)

/-- If $p$ is a prime with $p \equiv 3 \pmod{4}$, then $\mathbb{Q}_p$ has Stufe $2$. -/
theorem stufe_padic_eq_two_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    Ring.stufe ℚ_[p] = 2 := by
  have hp2 : p ≠ 2 := by omega
  refine (Ring.stufe_eq_nat_iff (R := ℚ_[p]) (n := 2)).mpr
    ⟨by decide, neg_one_mem_sumSqBounded_two_padic_of_ne_two hp2, ?_⟩
  intro k hk1 hk2
  obtain rfl : k = 1 := by omega
  rw [Ring.mem_sumSqBounded_one_iff, isSquare_neg_one_padic_iff_mod_four_eq_one hp2]
  omega

/-- Concrete prime witness $p = 3$: the $3$-adic field $\mathbb{Q}_3$ has Stufe $2$. -/
theorem stufe_padic_three : Ring.stufe ℚ_[3] = 2 :=
  stufe_padic_eq_two_of_mod_four_eq_three (p := 3) (by decide)

/-- Concrete prime witness $p = 5$: the $5$-adic field $\mathbb{Q}_5$ has Stufe $1$. -/
theorem stufe_padic_five : Ring.stufe ℚ_[5] = 1 :=
  stufe_padic_eq_one_of_mod_four_eq_one (p := 5) (by decide)

/-- Counterexample witness at $p = 5$: the $5$-adic field $\mathbb{Q}_5$ does not have Stufe
$2$. -/
theorem stufe_padic_five_ne_two : Ring.stufe ℚ_[5] ≠ 2 := by
  rw [stufe_padic_five]
  decide

/-- Zannier's odd-$p$-adic completion: for every odd prime $p$, the tautological sphere coordinate
row $(x, y, z)$ over $\mathbb{Q}_p[x, y, z]$ extends to a matrix in
$\mathrm{SL}_3(\mathbb{Q}_p[x, y, z])$. -/
theorem exists_sl3_sphereCoordRow_padic_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing ℚ_[p]),
      (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing ℚ_[p])) 0 = sphereCoordRow ℚ_[p] :=
  exists_sl3_sphereCoordRow_of_stufe_le_two (stufe_padic_le_two_of_ne_two hp)

/-- For every odd prime $p$, `sphereCoordRow ℚ_[p]` is completable to an invertible $3 \times 3$
matrix over $\mathbb{Q}_p[x, y, z]$. -/
theorem isCompletableRow_sphereCoordRow_padic_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    Matrix.IsCompletableRow (sphereCoordRow ℚ_[p]) :=
  isCompletableRow_sphereCoordRow_of_stufe_le_two (stufe_padic_le_two_of_ne_two hp)

end OddPadic

/-! ### 2. Explicit determinant-`5` matrix over `ℤ[√(-7)]` -/

section MuellerSevenMatrix

private lemma sq_sqrtd_neg_seven : (Zsqrtd.sqrtd : ℤ√(-7)) ^ 2 = -7 := by
  ext <;> decide

/-- Müller's explicit $3 \times 3$ polynomial matrix over $\mathbb{Z}[\sqrt{-7}][X_0, X_1, X_2]$
with first row $(X_0, X_1, X_2)$ whose determinant reduces to $5$ modulo
$X_0^2 + X_1^2 + X_2^2 - 1$. -/
noncomputable def muellerSevenPolyMatrix :
    Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 3) (ℤ√(-7))) :=
  let ω : ℤ√(-7) := Zsqrtd.sqrtd
  let X := MvPolynomial.X (R := ℤ√(-7)) (σ := Fin 3)
  let C := MvPolynomial.C (R := ℤ√(-7)) (σ := Fin 3)
  Matrix.of ![
    ![X 0, X 1, X 2],
    ![C ω * X 1 - 5 * X 2, C (2 * ω) * X 0 - C ω * X 1 + 8 * X 2 + 3,
      -5 * X 0 + 5 * X 1 + C (4 * ω) * X 2 + C ω],
    ![-6 * X 2 + 1, C (3 * ω) * X 0 + C ω * X 1 + 9 * X 2 + 1,
      -7 * X 0 + X 1 + C (5 * ω) * X 2]
  ]

/-- Definitional unfolding of `muellerSevenPolyMatrix`. -/
theorem muellerSevenPolyMatrix_def :
    muellerSevenPolyMatrix =
      let ω : ℤ√(-7) := Zsqrtd.sqrtd
      let X := MvPolynomial.X (R := ℤ√(-7)) (σ := Fin 3)
      let C := MvPolynomial.C (R := ℤ√(-7)) (σ := Fin 3)
      Matrix.of ![
        ![X 0, X 1, X 2],
        ![C ω * X 1 - 5 * X 2, C (2 * ω) * X 0 - C ω * X 1 + 8 * X 2 + 3,
          -5 * X 0 + 5 * X 1 + C (4 * ω) * X 2 + C ω],
        ![-6 * X 2 + 1, C (3 * ω) * X 0 + C ω * X 1 + 9 * X 2 + 1,
          -7 * X 0 + X 1 + C (5 * ω) * X 2]
      ] := by rfl

/-- Row $0$ of `muellerSevenPolyMatrix` is $(X_0, X_1, X_2)$. -/
@[simp]
theorem muellerSevenPolyMatrix_row_zero :
    muellerSevenPolyMatrix 0 = fun j ↦ MvPolynomial.X j := by
  ext j : 1
  fin_cases j <;> rfl

private lemma forall_fin_three {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private lemma vec3_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl
private lemma mat3_zero {α : Type*} (r0 r1 r2 : Fin 3 → α) (j : Fin 3) :
    ![r0, r1, r2] 0 j = r0 j := rfl
private lemma mat3_one {α : Type*} (r0 r1 r2 : Fin 3 → α) (j : Fin 3) :
    ![r0, r1, r2] 1 j = r1 j := rfl
private lemma mat3_two {α : Type*} (r0 r1 r2 : Fin 3 → α) (j : Fin 3) :
    ![r0, r1, r2] 2 j = r2 j := rfl

/-- Exact polynomial cofactor identity over $\mathbb{Z}[\sqrt{-7}][X_0, X_1, X_2]$:
$\det(M) - 5 = (\omega X_0 - \omega X_1 + 3 X_2 + 5)(X_0^2 + X_1^2 + X_2^2 - 1)$. -/
theorem det_muellerSevenPolyMatrix_sub_five :
    muellerSevenPolyMatrix.det - 5 =
      (MvPolynomial.C (Zsqrtd.sqrtd : ℤ√(-7)) * MvPolynomial.X 0 -
        MvPolynomial.C (Zsqrtd.sqrtd : ℤ√(-7)) * MvPolynomial.X 1 +
        3 * MvPolynomial.X 2 + 5) * spherePoly (ℤ√(-7)) := by
  have hCω : (MvPolynomial.C (Zsqrtd.sqrtd : ℤ√(-7)) : MvPolynomial (Fin 3) (ℤ√(-7))) ^ 2 = -7 := by
    rw [← map_pow, sq_sqrtd_neg_seven, map_neg, map_ofNat]
  rw [muellerSevenPolyMatrix_def, spherePoly_eq, Matrix.det_fin_three]
  simp only [Matrix.of_apply, mat3_zero, mat3_one, mat3_two, vec3_zero, vec3_one, vec3_two,
    map_mul, map_ofNat]
  linear_combination
    (-2 * (MvPolynomial.X 0 : MvPolynomial (Fin 3) (ℤ√(-7))) ^ 2 * MvPolynomial.X 2 -
      3 * MvPolynomial.X 0 ^ 2 -
      6 * MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 -
      MvPolynomial.X 0 * MvPolynomial.X 1 -
      4 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2) * hCω

/-- The sphere polynomial $X_0^2 + X_1^2 + X_2^2 - 1$ divides
`muellerSevenPolyMatrix.det - 5` in $\mathbb{Z}[\sqrt{-7}][X_0, X_1, X_2]$. -/
theorem spherePoly_dvd_det_muellerSevenPolyMatrix_sub_five :
    spherePoly (ℤ√(-7)) ∣ muellerSevenPolyMatrix.det - 5 :=
  ⟨MvPolynomial.C (Zsqrtd.sqrtd : ℤ√(-7)) * MvPolynomial.X 0 -
      MvPolynomial.C (Zsqrtd.sqrtd : ℤ√(-7)) * MvPolynomial.X 1 +
      3 * MvPolynomial.X 2 + 5,
    by rw [det_muellerSevenPolyMatrix_sub_five, mul_comm]⟩

/-- Müller's explicit $3 \times 3$ matrix over the sphere coordinate ring
$\mathbb{Z}[\sqrt{-7}][x, y, z]$ with first row $(x, y, z)$ and determinant $5$. -/
noncomputable def muellerSevenMatrix : Matrix (Fin 3) (Fin 3) (SphereCoordRing (ℤ√(-7))) :=
  let x := sphereCoordRow (ℤ√(-7)) 0
  let y := sphereCoordRow (ℤ√(-7)) 1
  let z := sphereCoordRow (ℤ√(-7)) 2
  let ω := algebraMap (ℤ√(-7)) (SphereCoordRing (ℤ√(-7))) Zsqrtd.sqrtd
  Matrix.of ![
    ![x, y, z],
    ![ω * y - 5 * z, 2 * ω * x - ω * y + 8 * z + 3, -5 * x + 5 * y + 4 * ω * z + ω],
    ![-6 * z + 1, 3 * ω * x + ω * y + 9 * z + 1, -7 * x + y + 5 * ω * z]
  ]

/-- Definitional unfolding of `muellerSevenMatrix`. -/
theorem muellerSevenMatrix_def :
    muellerSevenMatrix =
      let x := sphereCoordRow (ℤ√(-7)) 0
      let y := sphereCoordRow (ℤ√(-7)) 1
      let z := sphereCoordRow (ℤ√(-7)) 2
      let ω := algebraMap (ℤ√(-7)) (SphereCoordRing (ℤ√(-7))) Zsqrtd.sqrtd
      Matrix.of ![
        ![x, y, z],
        ![ω * y - 5 * z, 2 * ω * x - ω * y + 8 * z + 3, -5 * x + 5 * y + 4 * ω * z + ω],
        ![-6 * z + 1, 3 * ω * x + ω * y + 9 * z + 1, -7 * x + y + 5 * ω * z]
      ] := by rfl

/-- Row $0$ of `muellerSevenMatrix` equals `sphereCoordRow (ℤ√(-7))`. -/
@[simp]
theorem muellerSevenMatrix_row_zero : muellerSevenMatrix 0 = sphereCoordRow (ℤ√(-7)) := by
  ext j
  fin_cases j <;> rfl

/-- Applying the sphere quotient map entrywise to `muellerSevenPolyMatrix` yields
`muellerSevenMatrix`. -/
@[simp]
theorem map_sphereQuotMk_muellerSevenPolyMatrix :
    muellerSevenPolyMatrix.map (sphereQuotMk (ℤ√(-7))) = muellerSevenMatrix := by
  refine Matrix.ext (forall_fin_three ?_ ?_ ?_) <;> refine forall_fin_three ?_ ?_ ?_ <;>
    simp only [muellerSevenPolyMatrix_def, muellerSevenMatrix_def, Matrix.map_apply,
      Matrix.of_apply, mat3_zero, mat3_one, mat3_two, vec3_zero, vec3_one, vec3_two, map_add,
      map_sub, map_neg, map_mul, map_one, map_ofNat, sphereQuotMk_C, sphereQuotMk_X]

/-- Over the sphere coordinate ring $\mathbb{Z}[\sqrt{-7}][x, y, z]$, the explicit matrix
`muellerSevenMatrix` has determinant $5$. -/
@[simp]
theorem det_muellerSevenMatrix : muellerSevenMatrix.det = 5 := by
  have hmap :
      (sphereQuotMk (ℤ√(-7))).toRingHom.mapMatrix muellerSevenPolyMatrix = muellerSevenMatrix :=
    map_sphereQuotMk_muellerSevenPolyMatrix
  rw [← hmap, ← RingHom.map_det]
  change sphereQuotMk (ℤ√(-7)) muellerSevenPolyMatrix.det = 5
  have h5 : sphereQuotMk (ℤ√(-7)) muellerSevenPolyMatrix.det = sphereQuotMk (ℤ√(-7)) 5 :=
    (sphereQuotMk_eq_iff_sub_dvd (R := ℤ√(-7))).mpr
      spherePoly_dvd_det_muellerSevenPolyMatrix_sub_five
  rw [h5, map_ofNat]

/-- Scalar-map form of `det_muellerSevenMatrix`. -/
theorem det_muellerSevenMatrix_eq_algebraMap :
    muellerSevenMatrix.det = algebraMap (ℤ√(-7)) (SphereCoordRing (ℤ√(-7))) 5 := by
  rw [det_muellerSevenMatrix, map_ofNat]

end MuellerSevenMatrix

/-! ### 3. `2`-adic Hensel root of `-7`, `ℤ₂` completion, and Stufe `4` of `ℤ₂` and `ℚ₂` -/

section PadicTwoCompletionAndStufe

/-- By Hensel's lemma applied to $X^2 + 7$ at $a = 1 \in \mathbb{Z}_2$, the integer $-7$ admits a
square root in the $2$-adic integers $\mathbb{Z}_2$. -/
theorem exists_sq_eq_neg_seven_padicInt_two : ∃ ω : ℤ_[2], ω ^ 2 = -7 := by
  let F : Polynomial ℤ_[2] := Polynomial.X ^ 2 + 7
  have haeval : Polynomial.aeval (1 : ℤ_[2]) F = ((2 : ℕ) : ℤ_[2]) ^ 3 := by
    simp only [F, map_add, map_pow, Polynomial.aeval_X, map_ofNat, Nat.cast_ofNat]
    norm_num
  have hderiv : Polynomial.aeval (1 : ℤ_[2]) F.derivative = ((2 : ℕ) : ℤ_[2]) := by
    simp only [F, Polynomial.derivative_add, Polynomial.derivative_X_pow,
      Polynomial.derivative_ofNat, add_zero, map_mul, Polynomial.aeval_C, map_pow,
      Polynomial.aeval_X, Nat.cast_ofNat]
    norm_num
  have hnorm :
      ‖Polynomial.aeval (1 : ℤ_[2]) F‖ < ‖Polynomial.aeval (1 : ℤ_[2]) F.derivative‖ ^ 2 := by
    rw [haeval, hderiv, PadicInt.norm_p_pow (p := 2) 3, PadicInt.norm_p (p := 2)]
    norm_num
  obtain ⟨ω, hω, -, -, -⟩ := hensels_lemma hnorm
  simp only [F, map_add, map_pow, Polynomial.aeval_X, map_ofNat] at hω
  exact ⟨ω, by linear_combination hω⟩

/-- Chosen $2$-adic integer $\omega \in \mathbb{Z}_2$ satisfying $\omega^2 = -7$. -/
noncomputable def padicIntTwoSqrtNegSeven : ℤ_[2] :=
  exists_sq_eq_neg_seven_padicInt_two.choose

/-- Defining square relation $\omega^2 = -7$ in $\mathbb{Z}_2$ for `padicIntTwoSqrtNegSeven`. -/
@[simp]
theorem sq_padicIntTwoSqrtNegSeven : padicIntTwoSqrtNegSeven ^ 2 = -7 :=
  exists_sq_eq_neg_seven_padicInt_two.choose_spec

/-- Product form $\omega \cdot \omega = -7$ in $\mathbb{Z}_2$ for `padicIntTwoSqrtNegSeven`. -/
@[simp]
theorem mul_self_padicIntTwoSqrtNegSeven :
    padicIntTwoSqrtNegSeven * padicIntTwoSqrtNegSeven = -7 := by
  simpa [sq] using sq_padicIntTwoSqrtNegSeven

/-- Canonical ring homomorphism $\mathbb{Z}[\sqrt{-7}] \to \mathbb{Z}_2$ sending $\sqrt{-7}$ to
`padicIntTwoSqrtNegSeven`. -/
noncomputable def zsqrtdNegSevenToPadicIntTwo : (ℤ√(-7)) →+* ℤ_[2] :=
  Zsqrtd.lift ⟨padicIntTwoSqrtNegSeven, by simp⟩

/-- Definitional unfolding of `zsqrtdNegSevenToPadicIntTwo`. -/
theorem zsqrtdNegSevenToPadicIntTwo_def :
    zsqrtdNegSevenToPadicIntTwo = Zsqrtd.lift ⟨padicIntTwoSqrtNegSeven, by simp⟩ := by rfl

/-- `zsqrtdNegSevenToPadicIntTwo` maps `Zsqrtd.sqrtd` to `padicIntTwoSqrtNegSeven`. -/
@[simp]
theorem zsqrtdNegSevenToPadicIntTwo_sqrtd :
    zsqrtdNegSevenToPadicIntTwo Zsqrtd.sqrtd = padicIntTwoSqrtNegSeven := by
  simp [zsqrtdNegSevenToPadicIntTwo_def]

/-- The ring homomorphism $\mathbb{Z}[\sqrt{-7}] \to \mathbb{Z}_2$ is injective. -/
theorem zsqrtdNegSevenToPadicIntTwo_injective :
    Function.Injective zsqrtdNegSevenToPadicIntTwo :=
  Zsqrtd.lift_injective ⟨padicIntTwoSqrtNegSeven, by simp⟩ fun n hn ↦ by nlinarith

/-- The integer $5$ is a unit in $\mathbb{Z}_2$. -/
theorem isUnit_five_padicInt_two : IsUnit (5 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  simpa using (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 5)).mpr (by decide)

/-- The integer $7$ is a unit in $\mathbb{Z}_2$. -/
theorem isUnit_seven_padicInt_two : IsUnit (7 : ℤ_[2]) := by
  rw [PadicInt.isUnit_iff]
  simpa using (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 7)).mpr (by decide)

/-- The scalar $5$ is a unit in the $2$-adic integer sphere coordinate ring
$\mathbb{Z}_2[x, y, z]$. -/
theorem isUnit_five_sphereCoordRing_padicInt_two : IsUnit (5 : SphereCoordRing ℤ_[2]) := by
  have h := isUnit_five_padicInt_two.map (algebraMap ℤ_[2] (SphereCoordRing ℤ_[2]))
  rwa [map_ofNat] at h

/-- Image of `muellerSevenMatrix` in $M_3(\mathbb{Z}_2[x, y, z])$ under `sphereCoordMap
zsqrtdNegSevenToPadicIntTwo`, prior to dividing row $1$ by $5$. -/
noncomputable def padicIntTwoMuellerMatrix : Matrix (Fin 3) (Fin 3) (SphereCoordRing ℤ_[2]) :=
  (sphereCoordMap zsqrtdNegSevenToPadicIntTwo).mapMatrix muellerSevenMatrix

/-- Definitional unfolding of `padicIntTwoMuellerMatrix`. -/
theorem padicIntTwoMuellerMatrix_def :
    padicIntTwoMuellerMatrix =
      (sphereCoordMap zsqrtdNegSevenToPadicIntTwo).mapMatrix muellerSevenMatrix := by rfl

/-- Entry formula for `padicIntTwoMuellerMatrix`. -/
@[simp]
theorem padicIntTwoMuellerMatrix_apply (i j : Fin 3) :
    padicIntTwoMuellerMatrix i j =
      sphereCoordMap zsqrtdNegSevenToPadicIntTwo (muellerSevenMatrix i j) := by rfl

/-- Row $0$ of `padicIntTwoMuellerMatrix` equals `sphereCoordRow ℤ_[2]`. -/
@[simp]
theorem padicIntTwoMuellerMatrix_row_zero : padicIntTwoMuellerMatrix 0 = sphereCoordRow ℤ_[2] := by
  ext j
  simp

/-- The pushed-forward matrix `padicIntTwoMuellerMatrix` over $\mathbb{Z}_2[x, y, z]$ has
determinant $5$. -/
@[simp]
theorem det_padicIntTwoMuellerMatrix : padicIntTwoMuellerMatrix.det = 5 := by
  rw [padicIntTwoMuellerMatrix_def, ← RingHom.map_det, det_muellerSevenMatrix, map_ofNat]

/-- Explicit matrix in $\mathrm{SL}_3(\mathbb{Z}_2[x, y, z])$ with first row $(x, y, z)$,
obtained from `padicIntTwoMuellerMatrix` by scaling row $1$ by $5^{-1} \in \mathbb{Z}_2^\times$. -/
noncomputable def padicIntTwoSL3 : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing ℤ_[2]) :=
  sl3OfUnitDet padicIntTwoMuellerMatrix isUnit_five_sphereCoordRing_padicInt_two.unit (by simp)

/-- Definitional unfolding of `padicIntTwoSL3`. -/
theorem padicIntTwoSL3_def :
    padicIntTwoSL3 =
      sl3OfUnitDet padicIntTwoMuellerMatrix isUnit_five_sphereCoordRing_padicInt_two.unit
        (by simp) := by rfl

/-- Underlying $3 \times 3$ matrix of `padicIntTwoSL3`. -/
@[simp]
theorem coe_padicIntTwoSL3 :
    (padicIntTwoSL3 : Matrix (Fin 3) (Fin 3) (SphereCoordRing ℤ_[2])) =
      scaleRowOne (↑isUnit_five_sphereCoordRing_padicInt_two.unit⁻¹ : SphereCoordRing ℤ_[2])
        padicIntTwoMuellerMatrix := by
  rw [padicIntTwoSL3_def, coe_sl3OfUnitDet]

/-- Row $0$ of `padicIntTwoSL3` equals `sphereCoordRow ℤ_[2]`. -/
@[simp]
theorem padicIntTwoSL3_row_zero :
    (padicIntTwoSL3 : Matrix (Fin 3) (Fin 3) (SphereCoordRing ℤ_[2])) 0 =
      sphereCoordRow ℤ_[2] := by
  simp

/-- Answer to Zannier's sharpened question over $\mathbb{Z}_2$: there exists a matrix in
$\mathrm{SL}_3(\mathbb{Z}_2[x, y, z])$ with first row $(x, y, z)$. -/
theorem exists_sl3_sphereCoordRow_padicInt_two :
    ∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing ℤ_[2]),
      (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing ℤ_[2])) 0 = sphereCoordRow ℤ_[2] :=
  ⟨padicIntTwoSL3, padicIntTwoSL3_row_zero⟩

/-- Over $\mathbb{Z}_2[x, y, z]$, the tautological coordinate row `sphereCoordRow ℤ_[2]` is
completable to an invertible $3 \times 3$ matrix. -/
theorem isCompletableRow_sphereCoordRow_padicInt_two :
    Matrix.IsCompletableRow (sphereCoordRow ℤ_[2]) :=
  (isCompletableRow_sphereCoordRow_iff_exists_sl ℤ_[2]).mpr
    exists_sl3_sphereCoordRow_padicInt_two

/-- Explicit matrix in $\mathrm{SL}_3(\mathbb{Q}_2[x, y, z])$ with first row $(x, y, z)$,
obtained by pushing `padicIntTwoSL3` forward along $\mathbb{Z}_2 \hookrightarrow \mathbb{Q}_2$. -/
noncomputable def padicTwoSL3 : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing ℚ_[2]) :=
  Matrix.SpecialLinearGroup.map (sphereCoordMap (algebraMap ℤ_[2] ℚ_[2])) padicIntTwoSL3

/-- Definitional unfolding of `padicTwoSL3`. -/
theorem padicTwoSL3_def :
    padicTwoSL3 =
      Matrix.SpecialLinearGroup.map (sphereCoordMap (algebraMap ℤ_[2] ℚ_[2])) padicIntTwoSL3 := by
  rfl

/-- Row $0$ of `padicTwoSL3` equals `sphereCoordRow ℚ_[2]`. -/
@[simp]
theorem padicTwoSL3_row_zero :
    (padicTwoSL3 : Matrix (Fin 3) (Fin 3) (SphereCoordRing ℚ_[2])) 0 = sphereCoordRow ℚ_[2] := by
  ext j
  change sphereCoordMap (algebraMap ℤ_[2] ℚ_[2])
      ((padicIntTwoSL3 : Matrix (Fin 3) (Fin 3) (SphereCoordRing ℤ_[2])) 0 j) =
    sphereCoordRow ℚ_[2] j
  rw [padicIntTwoSL3_row_zero, sphereCoordMap_sphereCoordRow]

/-- Answer to Zannier's question over $\mathbb{Q}_2$: there exists a matrix in
$\mathrm{SL}_3(\mathbb{Q}_2[x, y, z])$ with first row $(x, y, z)$. -/
theorem exists_sl3_sphereCoordRow_padic_two :
    ∃ M : Matrix.SpecialLinearGroup (Fin 3) (SphereCoordRing ℚ_[2]),
      (M : Matrix (Fin 3) (Fin 3) (SphereCoordRing ℚ_[2])) 0 = sphereCoordRow ℚ_[2] :=
  ⟨padicTwoSL3, padicTwoSL3_row_zero⟩

/-- Over $\mathbb{Q}_2[x, y, z]$, the tautological coordinate row `sphereCoordRow ℚ_[2]` is
completable to an invertible $3 \times 3$ matrix. -/
theorem isCompletableRow_sphereCoordRow_padic_two :
    Matrix.IsCompletableRow (sphereCoordRow ℚ_[2]) :=
  (isCompletableRow_sphereCoordRow_iff_exists_sl ℚ_[2]).mpr
    exists_sl3_sphereCoordRow_padic_two

/-- The explicit $2$-adic integer quadruple $(\omega / 7, 1, 3\omega / 7, 2\omega / 7) \in
\mathbb{Z}_2^4$ whose squares sum to $-1$. -/
noncomputable def padicIntTwoFourSqTuple : Fin 4 → ℤ_[2] :=
  let v : ℤ_[2] := ↑isUnit_seven_padicInt_two.unit⁻¹
  ![padicIntTwoSqrtNegSeven * v, 1, 3 * padicIntTwoSqrtNegSeven * v,
    2 * padicIntTwoSqrtNegSeven * v]

/-- Definitional unfolding of `padicIntTwoFourSqTuple`. -/
theorem padicIntTwoFourSqTuple_def :
    padicIntTwoFourSqTuple =
      let v : ℤ_[2] := ↑isUnit_seven_padicInt_two.unit⁻¹
      ![padicIntTwoSqrtNegSeven * v, 1, 3 * padicIntTwoSqrtNegSeven * v,
        2 * padicIntTwoSqrtNegSeven * v] := by rfl

/-- The sum of the squares of `padicIntTwoFourSqTuple` equals $-1$ in $\mathbb{Z}_2$. -/
@[simp]
theorem sum_sq_padicIntTwoFourSqTuple : ∑ i : Fin 4, padicIntTwoFourSqTuple i ^ 2 = -1 := by
  let u₇ : ℤ_[2]ˣ := isUnit_seven_padicInt_two.unit
  have hv : (7 : ℤ_[2]) * ↑u₇⁻¹ = 1 := by
    change (u₇ : ℤ_[2]) * ↑u₇⁻¹ = 1
    exact u₇.mul_inv
  have hω : padicIntTwoSqrtNegSeven ^ 2 = -7 := sq_padicIntTwoSqrtNegSeven
  rw [Fin.sum_univ_four, padicIntTwoFourSqTuple_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change (padicIntTwoSqrtNegSeven * ↑u₇⁻¹) ^ 2 + 1 ^ 2 +
    (3 * padicIntTwoSqrtNegSeven * ↑u₇⁻¹) ^ 2 +
    (2 * padicIntTwoSqrtNegSeven * ↑u₇⁻¹) ^ 2 = -1
  linear_combination 14 * (↑u₇⁻¹ : ℤ_[2]) ^ 2 * hω - 2 * (7 * (↑u₇⁻¹ : ℤ_[2]) + 1) * hv

/-- In $\mathbb{Z}_2$, $-1$ is a sum of four squares. -/
theorem neg_one_mem_sumSqBounded_four_padicInt_two :
    (-1 : ℤ_[2]) ∈ Ring.sumSqBounded ℤ_[2] 4 :=
  Ring.mem_sumSqBounded_iff.mpr ⟨padicIntTwoFourSqTuple, sum_sq_padicIntTwoFourSqTuple.symm⟩

/-- The ring $\mathbb{Z}_2$ of $2$-adic integers has Stufe at most $4$. -/
theorem stufe_padicInt_two_le_four : Ring.stufe ℤ_[2] ≤ 4 :=
  (Ring.stufe_le_nat_iff (R := ℤ_[2]) (m := 4) (by decide)).mpr
    neg_one_mem_sumSqBounded_four_padicInt_two

/-- The field $\mathbb{Q}_2$ of $2$-adic numbers has Stufe at most $4$. -/
theorem stufe_padic_two_le_four : Ring.stufe ℚ_[2] ≤ 4 :=
  (Ring.stufe_le_of_ringHom (algebraMap ℤ_[2] ℚ_[2])).trans stufe_padicInt_two_le_four

/-- In $\mathbb{Q}_2$, $-1$ is not a sum of two squares. -/
theorem not_neg_one_mem_sumSqBounded_two_padic_two :
    (-1 : ℚ_[2]) ∉ Ring.sumSqBounded ℚ_[2] 2 := by
  intro hmem
  obtain ⟨a, b, hab⟩ := Ring.mem_sumSqBounded_two_iff.mp hmem
  have hhilb : TauCeti.hilbertSymbol (-1 : ℚ_[2]ˣ) (-1) = 1 := by
    refine (TauCeti.hilbertSymbol_eq_one_iff (-1 : ℚ_[2]ˣ) (-1)).mpr ⟨a, b, ?_⟩
    simp only [Units.val_neg, Units.val_one]
    linear_combination hab
  rw [TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo] at hhilb
  exact absurd (congrArg Units.val hhilb) (by decide)

/-- The Stufe of $\mathbb{Q}_2$ is strictly greater than $2$. -/
theorem not_stufe_padic_two_le_two : ¬ Ring.stufe ℚ_[2] ≤ 2 :=
  mt (Ring.stufe_le_nat_iff (R := ℚ_[2]) (m := 2) (by decide)).mp
    not_neg_one_mem_sumSqBounded_two_padic_two

/-- The field $\mathbb{Q}_2$ of $2$-adic numbers has Stufe equal to $4$. -/
@[simp]
theorem stufe_padic_two : Ring.stufe ℚ_[2] = 4 := by
  have hle4 : Ring.stufe ℚ_[2] ≤ ((4 : ℕ) : ℕ∞) := stufe_padic_two_le_four
  have hnle2 : ¬ Ring.stufe ℚ_[2] ≤ ((2 : ℕ) : ℕ∞) := not_stufe_padic_two_le_two
  rcases Field.stufe_eq_top_or_exists_two_pow ℚ_[2] with htop | ⟨k, hk⟩
  · exact absurd (top_unique (htop ▸ hle4)) (ENat.natCast_ne_top 4)
  · have hk' : Ring.stufe ℚ_[2] = ((2 ^ k : ℕ) : ℕ∞) := by simpa using hk
    match k with
    | 0 =>
      exact absurd (hk' ▸ (Nat.cast_le.mpr (by decide) : ((2 ^ 0 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞))) hnle2
    | 1 =>
      exact absurd (hk' ▸ (Nat.cast_le.mpr (by decide) : ((2 ^ 1 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞))) hnle2
    | 2 => simpa using hk'
    | k + 3 =>
      rw [hk', Nat.cast_le] at hle4
      exact absurd hle4 (not_le_of_gt (lt_of_lt_of_le (by decide : 4 < 2 ^ 3)
        (Nat.pow_le_pow_right (by decide) (by omega))))

/-- The ring $\mathbb{Z}_2$ of $2$-adic integers has Stufe equal to $4$. -/
@[simp]
theorem stufe_padicInt_two : Ring.stufe ℤ_[2] = 4 :=
  le_antisymm stufe_padicInt_two_le_four
    (stufe_padic_two ▸ Ring.stufe_le_of_ringHom (algebraMap ℤ_[2] ℚ_[2]))

end PadicTwoCompletionAndStufe

/-! ### 4. Specialization of `muellerMatrix` at `(ω/7, 1, 3ω/7, 2ω/7)` over `ℚ₂` -/

section PadicTwoSpecialization

/-- Image of `padicIntTwoSqrtNegSeven` in $\mathbb{Q}_2$, satisfying $\omega^2 = -7$. -/
noncomputable def padicTwoSqrtNegSeven : ℚ_[2] :=
  algebraMap ℤ_[2] ℚ_[2] padicIntTwoSqrtNegSeven

/-- Defining square relation $\omega^2 = -7$ in $\mathbb{Q}_2$ for `padicTwoSqrtNegSeven`. -/
@[simp]
theorem sq_padicTwoSqrtNegSeven : padicTwoSqrtNegSeven ^ 2 = -7 := by
  change (algebraMap ℤ_[2] ℚ_[2] padicIntTwoSqrtNegSeven) ^ 2 = -7
  rw [← map_pow, sq_padicIntTwoSqrtNegSeven, map_neg, map_ofNat]

/-- Over $\mathbb{Q}_2$, the quadruple $(\omega / 7, 1, 3\omega / 7, 2\omega / 7)$ satisfies
$a^2 + b^2 + c^2 + d^2 = -1$. -/
theorem sum_four_sq_padicTwoSqrtNegSeven :
    (padicTwoSqrtNegSeven / 7) ^ 2 + 1 ^ 2 + (3 * padicTwoSqrtNegSeven / 7) ^ 2 +
      (2 * padicTwoSqrtNegSeven / 7) ^ 2 = -1 := by
  have hω : padicTwoSqrtNegSeven ^ 2 = -7 := sq_padicTwoSqrtNegSeven
  field_simp [show (7 : ℚ_[2]) ≠ 0 by norm_num]
  linear_combination 14 * hω

/-- Evaluating `muellerDetScalar` at $(\omega / 7, 1, 3\omega / 7, 2\omega / 7) \in \mathbb{Q}_2^4$
yields $-20 / 343$. -/
theorem muellerDetScalar_padicTwoSqrtNegSeven :
    muellerDetScalar (padicTwoSqrtNegSeven / 7) 1 (3 * padicTwoSqrtNegSeven / 7)
      (2 * padicTwoSqrtNegSeven / 7) = -20 / 343 := by
  have h1 : (padicTwoSqrtNegSeven / 7) ^ 2 = -1 / 7 := by
    rw [div_pow, sq_padicTwoSqrtNegSeven]; norm_num
  have h2 : (2 * padicTwoSqrtNegSeven / 7) ^ 2 = -4 / 7 := by
    rw [div_pow, mul_pow, sq_padicTwoSqrtNegSeven]; norm_num
  have h3 : 2 * (padicTwoSqrtNegSeven / 7) * 1 * (3 * padicTwoSqrtNegSeven / 7) = -6 / 7 := by
    linear_combination (6 / 49 : ℚ_[2]) * sq_padicTwoSqrtNegSeven
  rw [muellerDetScalar_def, h1, h2, h3]
  norm_num

/-- At $(\omega / 7, 1, 3\omega / 7, 2\omega / 7) \in \mathbb{Q}_2^4$, the determinant of
`muellerMatrix` in $\mathbb{Q}_2[x, y, z]$ equals $-20 / 343$. -/
theorem det_muellerMatrix_padicTwoSqrtNegSeven :
    (muellerMatrix (padicTwoSqrtNegSeven / 7) 1 (3 * padicTwoSqrtNegSeven / 7)
      (2 * padicTwoSqrtNegSeven / 7)).det =
        algebraMap ℚ_[2] (SphereCoordRing ℚ_[2]) (-20 / 343) := by
  rw [det_muellerMatrix sum_four_sq_padicTwoSqrtNegSeven, muellerDetScalar_padicTwoSqrtNegSeven]

/-- Stufe-$4$ sign-comparison witness over $\mathbb{Q}_2$ (`Ring.stufe ℚ_[2] = 4`): at
$(a, b, c, d) = (\omega / 7, 1, 3\omega / 7, 2\omega / 7)$, $a^2 + b^2 + c^2 + d^2 = -1$ holds
while `(muellerMatrix a b c d).det` differs from $2 a^2 (a^2 + d^2) (2 a b c - a^2 + b^2)$. -/
theorem det_muellerMatrix_padic_two_ne_printed :
    (muellerMatrix (padicTwoSqrtNegSeven / 7) 1 (3 * padicTwoSqrtNegSeven / 7)
      (2 * padicTwoSqrtNegSeven / 7)).det ≠
      algebraMap ℚ_[2] (SphereCoordRing ℚ_[2])
        (2 * (padicTwoSqrtNegSeven / 7) ^ 2 *
          ((padicTwoSqrtNegSeven / 7) ^ 2 + (2 * padicTwoSqrtNegSeven / 7) ^ 2) *
          (2 * (padicTwoSqrtNegSeven / 7) * 1 * (3 * padicTwoSqrtNegSeven / 7) -
            (padicTwoSqrtNegSeven / 7) ^ 2 + 1 ^ 2)) := by
  refine det_muellerMatrix_ne_printed_of_ne_zero sum_four_sq_padicTwoSqrtNegSeven ?_
  rw [muellerDetScalar_padicTwoSqrtNegSeven]
  norm_num

/-- Scale rows $1$ and $2$ of a $3 \times 3$ matrix by $c_1$ and $c_2$, leaving row $0$ fixed. -/
def scaleRowsOneTwo {S : Type*} [CommRing S] (c₁ c₂ : S) (M : Matrix (Fin 3) (Fin 3) S) :
    Matrix (Fin 3) (Fin 3) S :=
  Matrix.of ![M 0, fun j ↦ c₁ * M 1 j, fun j ↦ c₂ * M 2 j]

/-- Row $0$ of `scaleRowsOneTwo c₁ c₂ M` equals `M 0`. -/
@[simp]
theorem scaleRowsOneTwo_row_zero {S : Type*} [CommRing S] (c₁ c₂ : S)
    (M : Matrix (Fin 3) (Fin 3) S) (j : Fin 3) :
    scaleRowsOneTwo c₁ c₂ M 0 j = M 0 j := by rfl

/-- Row $1$ of `scaleRowsOneTwo c₁ c₂ M` scales `M 1` by `c₁`. -/
@[simp]
theorem scaleRowsOneTwo_row_one {S : Type*} [CommRing S] (c₁ c₂ : S)
    (M : Matrix (Fin 3) (Fin 3) S) (j : Fin 3) :
    scaleRowsOneTwo c₁ c₂ M 1 j = c₁ * M 1 j := by rfl

/-- Row $2$ of `scaleRowsOneTwo c₁ c₂ M` scales `M 2` by `c₂`. -/
@[simp]
theorem scaleRowsOneTwo_row_two {S : Type*} [CommRing S] (c₁ c₂ : S)
    (M : Matrix (Fin 3) (Fin 3) S) (j : Fin 3) :
    scaleRowsOneTwo c₁ c₂ M 2 j = c₂ * M 2 j := by rfl

/-- Rescaling rows $1$ and $2$ of `muellerMatrix (ω/7) 1 (3ω/7) (2ω/7)` over
$\mathbb{Q}_2[x, y, z]$ by $-7\omega / 2$ recovers the pushforward of `padicIntTwoMuellerMatrix`
(and hence of `muellerSevenMatrix`). -/
theorem scaleRowsOneTwo_muellerMatrix_padicTwoSqrtNegSeven :
    scaleRowsOneTwo
        (algebraMap ℚ_[2] (SphereCoordRing ℚ_[2]) (-7 * padicTwoSqrtNegSeven / 2))
        (algebraMap ℚ_[2] (SphereCoordRing ℚ_[2]) (-7 * padicTwoSqrtNegSeven / 2))
        (muellerMatrix (padicTwoSqrtNegSeven / 7) 1 (3 * padicTwoSqrtNegSeven / 7)
          (2 * padicTwoSqrtNegSeven / 7)) =
      (sphereCoordMap (algebraMap ℤ_[2] ℚ_[2])).mapMatrix padicIntTwoMuellerMatrix := by
  let ω : ℚ_[2] := padicTwoSqrtNegSeven
  let s : ℚ_[2] := -7 * ω / 2
  let a : ℚ_[2] := ω / 7
  let c : ℚ_[2] := 3 * ω / 7
  let d : ℚ_[2] := 2 * ω / 7
  have hω : ω ^ 2 = -7 := sq_padicTwoSqrtNegSeven
  have hω3 : ω ^ 3 = -7 * ω := by linear_combination ω * hω
  have hω4 : ω ^ 4 = 49 := by linear_combination (ω ^ 2 - 7) * hω
  have hrhs (i j : Fin 3) :
      ((sphereCoordMap (algebraMap ℤ_[2] ℚ_[2])).mapMatrix padicIntTwoMuellerMatrix) i j =
        sphereCoordMap (algebraMap ℤ_[2] ℚ_[2])
          (sphereCoordMap zsqrtdNegSevenToPadicIntTwo (muellerSevenMatrix i j)) := rfl
  have hφω :
      sphereCoordMap (algebraMap ℤ_[2] ℚ_[2])
        (sphereCoordMap zsqrtdNegSevenToPadicIntTwo
          (algebraMap (ℤ√(-7)) (SphereCoordRing (ℤ√(-7))) Zsqrtd.sqrtd)) =
        algebraMap ℚ_[2] (SphereCoordRing ℚ_[2]) ω := by
    rw [sphereCoordMap_algebraMap, zsqrtdNegSevenToPadicIntTwo_sqrtd, sphereCoordMap_algebraMap]
    rfl
  refine Matrix.ext (forall_fin_three (fun j ↦ ?_) (forall_fin_three ?_ ?_ ?_)
    (forall_fin_three ?_ ?_ ?_))
  · rw [scaleRowsOneTwo_row_zero, muellerMatrix_row_zero, hrhs, muellerSevenMatrix_row_zero,
      sphereCoordMap_sphereCoordRow, sphereCoordMap_sphereCoordRow]
  · rw [scaleRowsOneTwo_row_one, muellerMatrix_def, Matrix.of_apply, mat3_one, vec3_zero,
      muellerEntry1_def, hrhs, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    have c1 : s * (-2 * a * 1 * c + a ^ 2 - 1 ^ 2) = ω := by
      linear_combination (5 / 14 : ℚ_[2]) * hω3
    have c2 : s * (a ^ 2 * c - 1 ^ 2 * c + 2 * a * 1) = -5 := by
      linear_combination (-3 / 98 : ℚ_[2]) * hω4 + (1 / 2 : ℚ_[2]) * hω
    rw [c1, c2, muellerSevenMatrix_def]
    simp only [Matrix.of_apply, mat3_one, vec3_zero, map_sub, map_mul, map_neg, map_ofNat,
      sphereCoordMap_sphereCoordRow, hφω]
    ring
  · rw [scaleRowsOneTwo_row_one, muellerMatrix_def, Matrix.of_apply, mat3_one, vec3_one,
      muellerEntry2_def, hrhs, mul_sub, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    have c1 : s * (a * 1 * c - a ^ 2 + c ^ 2 + 1) = 2 * ω := by
      linear_combination (-11 / 14 : ℚ_[2]) * hω3
    have c2 : s * (1 * c ^ 2 + a * c + 2 * 1) = -ω := by linear_combination (-6 / 7 : ℚ_[2]) * hω3
    have c3 : s * (-a * c ^ 2 + 1 * c - 2 * a) = 8 := by
      linear_combination (9 / 98 : ℚ_[2]) * hω4 - (1 / 2 : ℚ_[2]) * hω
    have c4 : s * (a * c * d) = -3 := by linear_combination (-3 / 49 : ℚ_[2]) * hω4
    rw [c1, c2, c3, c4, muellerSevenMatrix_def]
    simp only [Matrix.of_apply, mat3_one, vec3_one, map_add, map_sub, map_mul, map_neg, map_ofNat,
      sphereCoordMap_sphereCoordRow, hφω]
    ring
  · rw [scaleRowsOneTwo_row_one, muellerMatrix_def, Matrix.of_apply, mat3_one, vec3_two,
      muellerEntry3_def, hrhs, mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    have c1 : s * (-a ^ 2 * c + c ^ 3 - a * 1 + c) = -5 := by
      linear_combination (-12 / 49 : ℚ_[2]) * hω4 - (1 : ℚ_[2]) * hω
    have c2 : s * (2 * a * c ^ 2 + 1 * c + a) = 5 := by
      linear_combination (-9 / 49 : ℚ_[2]) * hω4 - (2 : ℚ_[2]) * hω
    have c3 : s * (2 * 1 * c ^ 2 - a * c + 1) = 4 * ω := by
      linear_combination (-15 / 14 : ℚ_[2]) * hω3
    have c4 : s * (a * d) = ω := by linear_combination (-1 / 7 : ℚ_[2]) * hω3
    rw [c1, c2, c3, c4, muellerSevenMatrix_def]
    simp only [Matrix.of_apply, mat3_one, vec3_two, map_add, map_neg, map_mul, map_ofNat,
      sphereCoordMap_sphereCoordRow, hφω]
  · rw [scaleRowsOneTwo_row_two, muellerMatrix_def, Matrix.of_apply, mat3_two, vec3_zero,
      muellerEntry4_def, hrhs, mul_add, ← mul_assoc, ← map_mul, ← map_mul]
    have c1 : s * (-a ^ 2 * 1 * d - 1 ^ 3 * d) = -6 := by
      linear_combination (1 / 49 : ℚ_[2]) * hω4 + (1 : ℚ_[2]) * hω
    have c2 : s * (2 * a ^ 2 * 1 * c - a ^ 3 + a * 1 ^ 2) = 1 := by
      linear_combination (-5 / 98 : ℚ_[2]) * hω4 - (1 / 2 : ℚ_[2]) * hω
    rw [c1, c2, muellerSevenMatrix_def]
    simp only [Matrix.of_apply, mat3_two, vec3_zero, map_add, map_neg, map_mul, map_one, map_ofNat,
      sphereCoordMap_sphereCoordRow]
  · rw [scaleRowsOneTwo_row_two, muellerMatrix_def, Matrix.of_apply, mat3_two, vec3_one,
      muellerEntry5_def, hrhs, mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    have c1 : s * (a * 1 ^ 2 * d + 1 * c * d - a * d) = 3 * ω := by
      linear_combination (-3 / 7 : ℚ_[2]) * hω3
    have c2 : s * (1 ^ 2 * c * d - 2 * a * 1 * d) = ω := by
      linear_combination (-1 / 7 : ℚ_[2]) * hω3
    have c3 : s * (-a * 1 * c * d + a ^ 2 * d + 1 ^ 2 * d) = 9 := by
      linear_combination (2 / 49 : ℚ_[2]) * hω4 - (1 : ℚ_[2]) * hω
    have c4 : s * (-a ^ 3 * 1 + a * 1 ^ 3 + a * 1 * c ^ 2 - a ^ 2 * c) = 1 := by
      linear_combination (-5 / 98 : ℚ_[2]) * hω4 - (1 / 2 : ℚ_[2]) * hω
    rw [c1, c2, c3, c4, muellerSevenMatrix_def]
    simp only [Matrix.of_apply, mat3_two, vec3_one, map_add, map_mul, map_one, map_ofNat,
      sphereCoordMap_sphereCoordRow, hφω]
  · rw [scaleRowsOneTwo_row_two, muellerMatrix_def, Matrix.of_apply, mat3_two, vec3_two,
      muellerEntry6_def, hrhs, mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    have c1 : s * (a ^ 2 * 1 * d + 1 * c ^ 2 * d - a * c * d) = -7 := by
      linear_combination (-1 / 7 : ℚ_[2]) * hω4
    have c2 : s * (-a ^ 2 * d) = 1 := by linear_combination (1 / 49 : ℚ_[2]) * hω4
    have c3 : s * (2 * 1 ^ 2 * c * d - a * 1 * d) = 5 * ω := by
      linear_combination (-5 / 7 : ℚ_[2]) * hω3
    have c4 : s * (2 * a ^ 2 * 1 ^ 2 - a * 1 * c + a ^ 2) = 0 := by ring
    rw [c1, c2, c3, c4, muellerSevenMatrix_def]
    simp only [Matrix.of_apply, mat3_two, vec3_two, map_add, map_neg, map_zero, map_one, map_mul,
      map_ofNat, sphereCoordMap_sphereCoordRow, hφω]
    ring

/-- Explicit sphere combing over $\mathbb{Q}_2$: the algebraic $2$-sphere
$S(\overline{\mathbb{Q}_2})$ admits a nowhere-vanishing algebraic tangent vector field defined over
$\mathbb{Q}_2[x, y, z]$ (in contrast with `rationalSphereVecField ℚ_[2]`, which vanishes on
$S(\overline{\mathbb{Q}_2})$). -/
theorem exists_isNowhereVanishingAlgVecField_algClosure_padic_two :
    ∃ v : Fin 3 → SphereCoordRing ℚ_[2],
      IsNowhereVanishingAlgVecField (AlgebraicClosure ℚ_[2]) v :=
  exists_isNowhereVanishingAlgVecField_algClosure_of_stufe_le_four stufe_padic_two_le_four

end PadicTwoSpecialization

end Papers.arxiv_2605_15452
