module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daewoong Cheong, Hunseok Kang, Jinbeom Kim,
   "The Mattila-Sjölin problem for the k-distance over a finite field", arXiv:2601.00529,
   https://arxiv.org/abs/2601.00529. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00529.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import PaperLib.NumberTheory.GaussSum.QuadraticFiniteField
import PaperLib.NumberTheory.Kloosterman.DiscriminantSum
import PaperLib.NumberTheory.Kloosterman.WeilBound.SharpBound
import Mathlib.RingTheory.IntegralDomain
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Preliminaries on Characters, Gauss Sums, Kloosterman Bounds, and Fourier Transforms

This module formalizes Section 2 of Cheong–Kang–Kim, *"The Mattila-Sjölin problem
for the $k$-distance over a finite field"* (`arXiv:2601.00529v1`), bridging to canonical results in
`Mathlib`, `TauCeti`, and `PaperLib`:

1. Character orthogonality on finite abelian groups.
2. Explicit quadratic Gauss sum evaluations, squared modulus identities, and 1D /
$d$-dimensional quadratic exponential sums.
3. Kloosterman and Salié sum reductions and Weil square-root bounds.
4. Discrete Fourier inversion, Plancherel identity, zero-frequency evaluation, and pointwise
$L^\infty$ bound on `Fin d → F`.

## Main declarations

- `Papers.arxiv_2601_00529.orthogonality_mul_character`,
  `Papers.arxiv_2601_00529.orthogonality_add_character`: finite abelian character orthogonality.
- `Papers.arxiv_2601_00529.gaussSumQuad_stdChar_mod_four_eq_one`,
  `Papers.arxiv_2601_00529.gaussSumQuad_stdChar_mod_four_eq_three`,
  `Papers.arxiv_2601_00529.gaussSumQuad_stdChar_eval`,
  `Papers.arxiv_2601_00529.gaussSumQuad_sq`,
  `Papers.arxiv_2601_00529.norm_gaussSumQuad`: explicit evaluation and norm of quadratic Gauss
  sums.
- `Papers.arxiv_2601_00529.sum_addChar_mul_sq`,
  `Papers.arxiv_2601_00529.sum_addChar_mul_sq_add_mul`,
  `Papers.arxiv_2601_00529.sum_addChar_mul_quadNormSq_add_dotProduct`: quadratic character sum
  formulas in one and $d$ variables.
- `Papers.arxiv_2601_00529.kloostermanSum_eq_sum_erase`,
  `Papers.arxiv_2601_00529.salieSum_eq_sum_erase`,
  `Papers.arxiv_2601_00529.norm_kloostermanSum_le`,
  `Papers.arxiv_2601_00529.norm_salieSum_le`,
  `Papers.arxiv_2601_00529.norm_twistedQuadKloostermanSum_le`: Weil bounds for Kloosterman and
  Salié sums.
- `Papers.arxiv_2601_00529.fourier_inversion`, `Papers.arxiv_2601_00529.plancherel_identity`,
  `Papers.arxiv_2601_00529.plancherel_finsetIndicator`,
  `Papers.arxiv_2601_00529.vecFourier_finsetIndicator_zero_eval`,
  `Papers.arxiv_2601_00529.norm_vecFourier_finsetIndicator_le`: discrete Fourier transform
  bridges.

## Source correspondence

- `20260101_MS_k-distance_Arxiv.tex` (`arXiv:2601.00529v1`):
  - : `orthogonality_mul_character`, `orthogonality_add_character`.
  - : `gaussSumQuad_stdChar_mod_four_eq_one`,
    `gaussSumQuad_stdChar_mod_four_eq_three`, `gaussSumQuad_stdChar_eval`.
  - : `gaussSumQuad_sq`, `norm_gaussSumQuad`, `norm_gaussSumQuad_sq`.
  - :
    `sum_addChar_mul_sq`, `sum_addChar_mul_sq_add_mul`,
    `sum_addChar_mul_quadNormSq_add_dotProduct`.
  - , : `kloostermanSum_eq_sum_erase`, `salieSum_eq_sum_erase`,
    `norm_kloostermanSum_le`, `norm_salieSum_le`, `norm_twistedQuadKloostermanSum_le`.
  - , , : `fourier_inversion`, `plancherel_identity`,
    `plancherel_finsetIndicator`, `vecFourier_finsetIndicator_zero_eval`,
    `norm_vecFourier_finsetIndicator_le`.

## Formalization Notes

None (uses `quadraticChar` directly, avoiding the prose typo on non-square values of $\eta$).
-/

public section

namespace Papers.arxiv_2601_00529

open PaperLib.FiniteFieldDistance Finset

/-! ### Character orthogonality on finite abelian groups -/

section CharacterOrthogonality

/-- **Orthogonality of characters** (multiplicative form, ): for a finite
abelian group $G$ and a character $\phi : G \to^* \mathbb{C}$, $\sum_{g \in G} \phi(g)$ equals
$|G|$ if $\phi = 1$ and $0$ otherwise. -/
theorem orthogonality_mul_character {G : Type*} [CommGroup G] [Fintype G]
    (φ : G →* ℂ) [Decidable (φ = 1)] :
    ∑ g : G, φ g = if φ = 1 then (Fintype.card G : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp
  · exact sum_hom_units_eq_zero φ h

/-- **Orthogonality of characters** (additive form, ): for a finite
additive abelian group $G$ and an additive character $\psi : \mathrm{AddChar}\,G\,\mathbb{C}$,
$\sum_{g \in G} \psi(g)$ equals $|G|$ if $\psi = 1$ and $0$ otherwise. -/
theorem orthogonality_add_character {G : Type*} [AddCommGroup G] [Fintype G]
    (ψ : AddChar G ℂ) [Decidable (ψ = 1)] :
    ∑ g : G, ψ g = if ψ = 1 then (Fintype.card G : ℂ) else 0 := by
  split_ifs with h
  · exact AddChar.sum_eq_card_of_eq_one h
  · exact AddChar.sum_eq_zero_of_ne_one h

/-- **Orthogonality for shifted field characters**: for a primitive additive character `e` on a
finite field `F` and `a : F`, `∑ s : F, e (a * s)` equals `|F|` if `a = 0` and `0` otherwise. -/
theorem sum_addChar_mul_eq_ite {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {e : AddChar F ℂ} (he : e.IsPrimitive) (a : F) :
    ∑ s : F, e (a * s) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  have h := AddChar.sum_mulShift a he
  simpa only [AddChar.mulShift_apply, mul_comm a, apply_ite Nat.cast, Nat.cast_zero] using h

end CharacterOrthogonality

/-! ### Explicit evaluation and norm of quadratic Gauss sums -/

section GaussSumEval

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Explicit evaluation of $\mathcal{G}_1 = \mathcal{G}(\eta, \chi_1)$ when $p \equiv 1 \pmod 4$. -/
theorem gaussSumQuad_stdChar_mod_four_eq_one {p s : ℕ} [Fact p.Prime] [CharP F p]
    (hp : p % 4 = 1) (hcard : Fintype.card F = p ^ s) :
    gaussSumQuad F (stdChar F) = (-1 : ℂ) ^ (s - 1) * (Real.sqrt (Fintype.card F) : ℂ) := by
  rw [gaussSumQuad_def]
  exact FiniteField.gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_one hp hcard

/-- Explicit evaluation of $\mathcal{G}_1 = \mathcal{G}(\eta, \chi_1)$ when $p \equiv 3 \pmod 4$. -/
theorem gaussSumQuad_stdChar_mod_four_eq_three {p s : ℕ} [Fact p.Prime] [CharP F p]
    (hp : p % 4 = 3) (hcard : Fintype.card F = p ^ s) :
    gaussSumQuad F (stdChar F) =
      (-1 : ℂ) ^ (s - 1) * Complex.I ^ s * (Real.sqrt (Fintype.card F) : ℂ) := by
  rw [gaussSumQuad_def]
  exact FiniteField.gaussSum_quadraticChar_stdAddChar_of_mod_four_eq_three hp hcard

/-- Unified explicit evaluation of $\mathcal{G}_1 = \mathcal{G}(\eta, \chi_1)$
over any finite field $F$ of odd characteristic $p = \mathrm{ringChar}\,F$ and order $q = p^s$. -/
theorem gaussSumQuad_stdChar_eval (hF : ringChar F ≠ 2) :
    ∃ s : ℕ, Fintype.card F = ringChar F ^ s ∧
      gaussSumQuad F (stdChar F) =
        if ringChar F % 4 = 1 then
          (-1 : ℂ) ^ (s - 1) * (Real.sqrt (Fintype.card F) : ℂ)
        else
          (-1 : ℂ) ^ (s - 1) * Complex.I ^ s * (Real.sqrt (Fintype.card F) : ℂ) := by
  have hp_prime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have _ : Fact (ringChar F).Prime := ⟨hp_prime⟩
  obtain ⟨s, _, hs⟩ := FiniteField.card F (ringChar F)
  have hcard : Fintype.card F = ringChar F ^ (s : ℕ) := by simpa [Nat.card_eq_fintype_card] using hs
  refine ⟨s, hcard, ?_⟩
  have hodd : ringChar F % 2 = 1 := Nat.odd_iff.mp (hp_prime.odd_of_ne_two hF)
  split_ifs with h1
  · exact gaussSumQuad_stdChar_mod_four_eq_one h1 hcard
  · have h3 : ringChar F % 4 = 3 := by omega
    exact gaussSumQuad_stdChar_mod_four_eq_three h3 hcard

/-- Squared quadratic Gauss sum identity $\mathcal{G}(\eta, e)^2 = \eta(-1) q$.
-/
theorem gaussSumQuad_sq (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    gaussSumQuad F e ^ 2 = (quadraticChar F (-1) : ℂ) * (Fintype.card F : ℂ) := by
  rw [gaussSumQuad_def]
  exact FiniteField.gaussSum_quadraticChar_sq hF he

/-- Modulus of the quadratic Gauss sum: $\|\mathcal{G}(\eta, e)\| = \sqrt{q}$. -/
theorem norm_gaussSumQuad (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    ‖gaussSumQuad F e‖ = Real.sqrt (Fintype.card F) := by
  rw [gaussSumQuad_def]
  have hχ : (quadraticChar F).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)
  exact TauCeti.norm_gaussSum hχ he

/-- Squared modulus $\|\mathcal{G}(\eta, e)\|^2 = q$. -/
theorem norm_gaussSumQuad_sq (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive) :
    ‖gaussSumQuad F e‖ ^ 2 = (Fintype.card F : ℝ) := by
  rw [norm_gaussSumQuad hF he, Real.sq_sqrt (Nat.cast_nonneg _)]

end GaussSumEval

/-! ### One- and multi-dimensional quadratic exponential sums -/

section QuadraticSums

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Pure quadratic exponential sum: for `a ≠ 0` and primitive `e` in odd
characteristic, `∑ s : F, e (a * s ^ 2) = η(a) * G(η, e)`. -/
theorem sum_addChar_mul_sq (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {a : F} (ha : a ≠ 0) :
    ∑ s : F, e (a * s ^ 2) = (quadraticChar F a : ℂ) * gaussSumQuad F e := by
  have h := FiniteField.sum_addChar_quadratic_of_odd hF he ha 0 0
  simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_self, AddChar.map_zero_eq_one, one_mul] at h
  rwa [← gaussSumQuad_def] at h

/-- Completed-square quadratic exponential sum: for `a ≠ 0`, any `b : F`, and
primitive `e` in odd characteristic,
`∑ s : F, e (a * s ^ 2 + b * s) = η(a) * G(η, e) * e (-(b ^ 2 / (4 * a)))`. -/
theorem sum_addChar_mul_sq_add_mul (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {a : F} (ha : a ≠ 0) (b : F) :
    ∑ s : F, e (a * s ^ 2 + b * s) =
      (quadraticChar F a : ℂ) * gaussSumQuad F e * e (-(b ^ 2 / (4 * a))) := by
  have h := FiniteField.sum_addChar_quadratic_of_odd hF he ha b 0
  simp only [add_zero, zero_sub, ← div_eq_mul_inv, ← gaussSumQuad_def] at h
  rw [h]
  ring

/-- Multi-dimensional quadratic exponential sum: for `a ≠ 0`, `v : Fin d → F`,
and primitive `e` in odd characteristic,
`∑ u : Fin d → F, e (a * quadNormSq u + v ⬝ᵥ u) =`
`(η(a)) ^ d * G(η, e) ^ d * e (quadNormSq v / (-(4 * a)))`. -/
theorem sum_addChar_mul_quadNormSq_add_dotProduct (hF : ringChar F ≠ 2) {e : AddChar F ℂ}
    (he : e.IsPrimitive) {a : F} (ha : a ≠ 0) :
    ∀ {d : ℕ} (v : Fin d → F),
      ∑ u : Fin d → F, e (a * quadNormSq u + v ⬝ᵥ u) =
        (quadraticChar F a : ℂ) ^ d * gaussSumQuad F e ^ d *
          e (quadNormSq v / (-(4 * a)))
  | 0, v => by
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    simp
  | d + 1, v => by
    have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
    have h4a : 4 * a ≠ 0 := by
      have h4 : (4 : F) ≠ 0 := by
        rw [show (4 : F) = 2 * 2 by norm_num]
        exact mul_ne_zero h2 h2
      exact mul_ne_zero h4 ha
    have hfac :
        ∑ u : Fin (d + 1) → F, e (a * quadNormSq u + v ⬝ᵥ u) =
          (∑ s : F, e (a * s ^ 2 + v 0 * s)) *
            ∑ w : Fin d → F, e (a * quadNormSq w + Fin.tail v ⬝ᵥ w) := by
      rw [← (Fin.consEquiv (fun _ ↦ F)).sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      have hdot : (Fin.cons s w : Fin (d + 1) → F) ⬝ᵥ v = s * v 0 + w ⬝ᵥ Fin.tail v := by
        simp [dotProduct, Fin.sum_univ_succ, Fin.tail]
      rw [Fin.consEquiv_apply]
      dsimp only
      rw [quadNormSq_cons, dotProduct_comm v (Fin.cons s w), hdot,
        dotProduct_comm w (Fin.tail v), ← e.map_add_eq_mul]
      congr 1
      ring
    rw [hfac, sum_addChar_mul_sq_add_mul hF he ha (v 0),
      sum_addChar_mul_quadNormSq_add_dotProduct hF he ha (Fin.tail v)]
    have hphase :
        e (-(v 0 ^ 2 / (4 * a))) * e (quadNormSq (Fin.tail v) / (-(4 * a))) =
          e (quadNormSq v / (-(4 * a))) := by
      rw [← e.map_add_eq_mul, quadNormSq_succ v]
      congr 1
      field_simp [h4a]
      ring
    calc ((quadraticChar F a : ℂ) * gaussSumQuad F e * e (-(v 0 ^ 2 / (4 * a)))) *
          ((quadraticChar F a : ℂ) ^ d * gaussSumQuad F e ^ d *
            e (quadNormSq (Fin.tail v) / (-(4 * a))))
        = (quadraticChar F a : ℂ) ^ (d + 1) * gaussSumQuad F e ^ (d + 1) *
            (e (-(v 0 ^ 2 / (4 * a))) * e (quadNormSq (Fin.tail v) / (-(4 * a)))) := by
          rw [pow_succ', pow_succ']
          ring
      _ = (quadraticChar F a : ℂ) ^ (d + 1) * gaussSumQuad F e ^ (d + 1) *
            e (quadNormSq v / (-(4 * a))) := by
          rw [hphase]

end QuadraticSums

/-! ### Kloosterman and Salié sum bridges and Weil bounds -/

section KloostermanAndSalie

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Express `AddChar.kloostermanSum e a b` as a sum over `Finset.univ.erase (0 : F)`. -/
theorem kloostermanSum_eq_sum_erase (e : AddChar F ℂ) (a b : F) :
    AddChar.kloostermanSum e a b =
      ∑ s ∈ Finset.univ.erase (0 : F), e (a * s + b * s⁻¹) := by
  rw [AddChar.kloostermanSum_def]
  have hsub :
      ∑ s ∈ Finset.univ.erase (0 : F), e (a * s + b * s⁻¹) =
        ∑ s : {x : F // x ≠ 0}, e (a * (s : F) + b * (s : F)⁻¹) :=
    Finset.sum_subtype (Finset.univ.erase (0 : F)) (p := (· ≠ 0)) (fun x ↦ by simp)
      (fun s ↦ e (a * s + b * s⁻¹))
  rw [hsub]
  refine Fintype.sum_equiv unitsEquivNeZero _ _ fun u ↦ ?_
  simp [Units.val_inv_eq_inv_val]

/-- Express `AddChar.salieSum e a b` as a sum over `Finset.univ.erase (0 : F)`. -/
theorem salieSum_eq_sum_erase (e : AddChar F ℂ) (a b : F) :
    AddChar.salieSum e a b =
      ∑ s ∈ Finset.univ.erase (0 : F), (quadraticChar F s : ℂ) * e (a * s + b * s⁻¹) := by
  rw [AddChar.salieSum_eq_sum]
  have hsub :
      ∑ s ∈ Finset.univ.erase (0 : F), (quadraticChar F s : ℂ) * e (a * s + b * s⁻¹) =
        ∑ s : {x : F // x ≠ 0},
          (quadraticChar F (s : F) : ℂ) * e (a * (s : F) + b * (s : F)⁻¹) :=
    Finset.sum_subtype (Finset.univ.erase (0 : F)) (p := (· ≠ 0)) (fun x ↦ by simp)
      (fun s ↦ (quadraticChar F s : ℂ) * e (a * s + b * s⁻¹))
  rw [hsub]
  refine Fintype.sum_equiv unitsEquivNeZero _ _ fun u ↦ ?_
  simp [Units.val_inv_eq_inv_val]

/-- Weil's Kloosterman bound ( / ): for `e ≠ 1` and `(a, b) ≠ (0, 0)`,
`‖AddChar.kloostermanSum e a b‖ ≤ 2 * √|F|`. -/
theorem norm_kloostermanSum_le {e : AddChar F ℂ} (he : e ≠ 1) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖AddChar.kloostermanSum e a b‖ ≤ 2 * Real.sqrt (Fintype.card F) :=
  AddChar.norm_kloostermanSum_le_two_mul_sqrt_card he hab

omit [DecidableEq F] in
/-- Salié's bound in odd characteristic: for `e ≠ 1` and all `a, b : F`,
`‖AddChar.salieSum e a b‖ ≤ 2 * √|F|`. -/
theorem norm_salieSum_le (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e ≠ 1) (a b : F) :
    ‖AddChar.salieSum e a b‖ ≤ 2 * Real.sqrt (Fintype.card F) :=
  AddChar.norm_salieSum_le_two_mul_sqrt_card hF he a b

/-- Unified bound for the quadratically twisted Kloosterman sums `∑ s ≠ 0, η(s)^n * e (a*s + b/s)`
appearing in the $k$-sphere Fourier bound: bounded by `2 * √|F|` for any `n : ℕ` whenever
`e ≠ 1` and `a ≠ 0 ∨ b ≠ 0`. -/
theorem norm_twistedQuadKloostermanSum_le (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e ≠ 1)
    (n : ℕ) {a b : F} (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖∑ s ∈ Finset.univ.erase (0 : F),
        (quadraticChar F s : ℂ) ^ n * e (a * s + b * s⁻¹)‖ ≤
      2 * Real.sqrt (Fintype.card F) := by
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hsum :
        ∑ s ∈ Finset.univ.erase (0 : F),
            (quadraticChar F s : ℂ) ^ (r + r) * e (a * s + b * s⁻¹) =
          AddChar.kloostermanSum e a b := by
      rw [kloostermanSum_eq_sum_erase]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      have hsq : (quadraticChar F s : ℂ) ^ 2 = 1 := by
        exact_mod_cast quadraticChar_sq_one hs0
      rw [← two_mul, pow_mul, hsq, one_pow, one_mul]
    rw [hsum]
    exact norm_kloostermanSum_le he hab
  · have hsum :
        ∑ s ∈ Finset.univ.erase (0 : F),
            (quadraticChar F s : ℂ) ^ (2 * r + 1) * e (a * s + b * s⁻¹) =
          AddChar.salieSum e a b := by
      rw [salieSum_eq_sum_erase]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
      have hsq : (quadraticChar F s : ℂ) ^ 2 = 1 := by
        exact_mod_cast quadraticChar_sq_one hs0
      rw [pow_add, pow_mul, hsq, one_pow, pow_one, one_mul]
    rw [hsum]
    exact norm_salieSum_le hF he a b

end KloostermanAndSalie

/-! ### Discrete Fourier transform bridges on `Fin d → F` -/

section DiscreteFourier

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

omit [DecidableEq F] in
/-- Discrete Fourier inversion on `Fin d → F`:
`∑ m : Fin d → F, e (m ⬝ᵥ x) * vecFourier e f m = f x`. -/
theorem fourier_inversion {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f : (Fin d → F) → ℂ) (x : Fin d → F) :
    ∑ m : Fin d → F, e (m ⬝ᵥ x) * vecFourier e f m = f x :=
  vecFourier_inversion he f x

omit [DecidableEq F] in
/-- Discrete Plancherel identity on `Fin d → F`:
`∑ m, ‖vecFourier e f m‖ ^ 2 = (|F| ^ d)⁻¹ * ∑ x, ‖f x‖ ^ 2`. -/
theorem plancherel_identity {e : AddChar F ℂ} (he : e.IsPrimitive) (f : (Fin d → F) → ℂ) :
    ∑ m : Fin d → F, ‖vecFourier e f m‖ ^ 2 =
      ((Fintype.card F : ℝ) ^ d)⁻¹ * ∑ x : Fin d → F, ‖f x‖ ^ 2 :=
  sum_norm_vecFourier_sq he f

/-- Plancherel identity for subset indicators:
`∑ m, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 = |E| / |F| ^ d`. -/
theorem plancherel_finsetIndicator {e : AddChar F ℂ} (he : e.IsPrimitive)
    (E : Finset (Fin d → F)) :
    ∑ m : Fin d → F, ‖vecFourier e (finsetIndicator E) m‖ ^ 2 =
      (E.card : ℝ) / (Fintype.card F : ℝ) ^ d :=
  sum_norm_vecFourier_finsetIndicator_sq he E

/-- Zero-frequency Fourier coefficient of a subset indicator:
`vecFourier e (finsetIndicator E) 0 = |E| / |F| ^ d`. -/
theorem vecFourier_finsetIndicator_zero_eval (e : AddChar F ℂ) (E : Finset (Fin d → F)) :
    vecFourier e (finsetIndicator E) 0 = (E.card : ℂ) / (Fintype.card F : ℂ) ^ d :=
  vecFourier_finsetIndicator_zero e E

/-- Pointwise upper bound `‖vecFourier e (finsetIndicator E) m‖ ≤ |E| / |F| ^ d` for all
frequencies `m : Fin d → F`. -/
theorem norm_vecFourier_finsetIndicator_le (e : AddChar F ℂ) (E : Finset (Fin d → F))
    (m : Fin d → F) :
    ‖vecFourier e (finsetIndicator E) m‖ ≤ (E.card : ℝ) / (Fintype.card F : ℝ) ^ d := by
  rw [vecFourier_def, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum :
      ∑ x : Fin d → F, finsetIndicator E x * e (-(x ⬝ᵥ m)) =
        ∑ x ∈ E, e (-(x ⬝ᵥ m)) := by
    rw [← Finset.sum_subset (Finset.subset_univ E)
      (fun x _ hx ↦ by simp [finsetIndicator_apply, hx])]
    exact Finset.sum_congr rfl fun x hx ↦ by simp [finsetIndicator_apply, hx]
  rw [hsum]
  calc ‖∑ x ∈ E, e (-(x ⬝ᵥ m))‖
      ≤ ∑ x ∈ E, ‖e (-(x ⬝ᵥ m))‖ := norm_sum_le _ _
    _ = ∑ _x ∈ E, (1 : ℝ) := Finset.sum_congr rfl fun x _ ↦ e.norm_apply _
    _ = (E.card : ℝ) := by simp

end DiscreteFourier

end Papers.arxiv_2601_00529

end
