module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daksh Pandey, "Cryptanalysis of the
   Legendre Pseudorandom Function over Extension Fields", arXiv:2604.04833 (v3),
   https://arxiv.org/abs/2604.04833. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04833.ActiveAttack

import Papers.arxiv_2604_04833.ActiveComplexity
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Cryptographic Boundaries and Higher-Degree Legendre PRFs

This module formalizes Section 5 (Subsections 5.1–5.2) of Daksh Pandey's *Cryptanalysis of the
Legendre Pseudorandom Function over Extension Fields* (`arXiv:2604.04833v3`,
`main.tex`), defining the higher-degree monic polynomial Legendre
PRF family ($d \ge 2$), proving the mathematical impossibility of universal multiplicative
geometric factoring for the quadratic ($d = 2$) variant over every finite field of odd
characteristic (both at the generalized Legendre symbol level and at the binary PRF output level),
and establishing completing-the-square / Tschirnhaus coefficient-elimination reductions together
with full $p^{dr}$ and reduced $\lfloor d/2 \rfloor$-degree parameter-space cardinalities over
$\mathbb{F}_{p^r}$ under standard Lean axioms.

## Main declarations

- **Higher-degree polynomial and PRF construction (Subsection 5.1)**:
  `higherDegreePoly`, `higherDegreePoly_def`, `higherDegreePoly_coeff`, `higherDegreePoly_eval`,
  `higherDegreePoly_monic`, `higherDegreePoly_natDegree`, `higherDegreePoly_deg_one`,
  `higherDegreePoly_deg_two`, `higherDegreePRF`, `higherDegreePRF_def`, `higherDegreePRF_apply`,
  `higherDegreePRF_deg_one`, `quadraticPRF`, `quadraticPRF_def`,
  `quadraticPRF_eq_higherDegreePRF`, `quadraticPRF_geomQuery`.
- **Impossibility of universal multiplicative factoring for $d = 2$ (Subsection 5.1)**:
  `not_exists_universal_quadratic_factoring_symbol`,
  `not_exists_universal_quadratic_factoring_symbol_extField`,
  `not_exists_universal_quadratic_factoring_prfBit`,
  `not_exists_universal_quadratic_factoring_prfBit_extField`.
- **Completing the square, Tschirnhaus reduction & key-space bounds (Subsection 5.2)**:
  `completeSquareEquiv`, `completeSquareEquiv_apply`, `completeSquareEquiv_symm_apply`,
  `quadratic_complete_square`, `quadraticPRF_complete_square`, `quadraticPRF_depressed_shift`,
  `higherDegreePoly_tschirnhaus`, `higherDegreePRF_tschirnhaus_shift`,
  `card_higherDegreeKeySpace`, `card_mitmReducedKeySpace`, `higherDegreeKeySpace_mitmEquiv`,
  `card_higherDegreeKeySpace_mitm_split`, `card_mitmReducedKeySpace_deg_two`,
  `card_mitmReducedKeySpace_ge_pow_two_mul`.
- **Non-degenerate $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ witness**:
  `higherDegree_F9_witness`.

## Source correspondence

- `main.tex` (Section 5, `arXiv:2604.04833v3`):
  - Subsection 5.1 ("The Higher-Degree Variant ($d \ge 2$)"): `higherDegreePoly`,
    `higherDegreePRF`, `quadraticPRF`, `quadraticPRF_geomQuery`,
    `not_exists_universal_quadratic_factoring_symbol`,
    `not_exists_universal_quadratic_factoring_prfBit`.
  - Subsection 5.2 ("Future Cryptanalysis and Security Bounds"): `completeSquareEquiv`,
    `quadratic_complete_square`, `quadraticPRF_complete_square`,
    `higherDegreePoly_tschirnhaus`, `higherDegreePRF_tschirnhaus_shift`,
    `card_higherDegreeKeySpace`, `card_mitmReducedKeySpace`,
    `higherDegreeKeySpace_mitmEquiv`, `card_mitmReducedKeySpace_deg_two`,
    `card_mitmReducedKeySpace_ge_pow_two_mul`.
-/

public section

open Polynomial

namespace Papers.arxiv_2604_04833

open scoped Papers.arxiv_2604_04833

/-! ### 1. Higher-Degree Polynomial and Legendre PRF Construction -/

section HigherDegreeDef

private theorem coeff_sum_fin {F : Type*} [Semiring F] {d : ℕ} (S : Fin d → F[X]) (n : ℕ) :
    (∑ j : Fin d, S j).coeff n = ∑ j : Fin d, (S j).coeff n :=
  map_sum (lcoeff F n) S Finset.univ

private theorem eval_sum_fin {F : Type*} [CommSemiring F] {d : ℕ} (S : Fin d → F[X]) (x : F) :
    (∑ j : Fin d, S j).eval x = ∑ j : Fin d, (S j).eval x :=
  map_sum (evalRingHom x) S Finset.univ

/-- Monic degree-$d$ key polynomial $P_{d, K}(X) = X^d + \sum_{j < d} K_j X^j$ over a commutative
semiring $F$, parameterized by key tuple $K : \mathrm{Fin}\,d \to F$. -/
noncomputable def higherDegreePoly {F : Type*} [CommSemiring F] (d : ℕ) (K : Fin d → F) : F[X] :=
  X ^ d + ∑ j : Fin d, C (K j) * X ^ (j : ℕ)

/-- Unfolding lemma for `higherDegreePoly`. -/
theorem higherDegreePoly_def {F : Type*} [CommSemiring F] (d : ℕ) (K : Fin d → F) :
    higherDegreePoly d K = X ^ d + ∑ j : Fin d, C (K j) * X ^ (j : ℕ) := by
  rfl

/-- Explicit coefficient formula for `higherDegreePoly d K`: equals $K_n$ for $n < d$, $1$ at
$n = d$, and $0$ for $n > d$. -/
theorem higherDegreePoly_coeff {F : Type*} [CommSemiring F] (d : ℕ) (K : Fin d → F) (n : ℕ) :
    (higherDegreePoly d K).coeff n =
      if h : n < d then K ⟨n, h⟩ else if n = d then 1 else 0 := by
  rw [higherDegreePoly_def, coeff_add, coeff_X_pow, coeff_sum_fin]
  have hsum : (∑ j : Fin d, (C (K j) * X ^ (j : ℕ)).coeff n) =
      if h : n < d then K ⟨n, h⟩ else 0 := by
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨n, h⟩]
      · simp
      · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun hjn ↦ absurd (Fin.ext hjn.symm) hj
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hjn ↦ absurd (hjn ▸ j.isLt) h
  rw [hsum]
  split_ifs with h1 h2
  · omega
  · simp
  · simp
  · simp

/-- Evaluating `higherDegreePoly d K` at $x \in F$ gives $x^d + \sum_{j < d} K_j x^j$. -/
@[simp]
theorem higherDegreePoly_eval {F : Type*} [CommSemiring F] (d : ℕ) (K : Fin d → F) (x : F) :
    (higherDegreePoly d K).eval x = x ^ d + ∑ j : Fin d, K j * x ^ (j : ℕ) := by
  rw [higherDegreePoly_def, eval_add, eval_pow, eval_X, eval_sum_fin]
  simp only [eval_mul, eval_C, eval_pow, eval_X]

/-- Every key polynomial `higherDegreePoly d K` is monic. -/
theorem higherDegreePoly_monic {F : Type*} [CommSemiring F] (d : ℕ) (K : Fin d → F) :
    (higherDegreePoly d K).Monic := by
  rw [higherDegreePoly_def]
  exact monic_X_pow_add (degree_sum_fin_lt K)

/-- Over any nontrivial commutative semiring $F$, `higherDegreePoly d K` has `natDegree` equal to
$d$. -/
theorem higherDegreePoly_natDegree {F : Type*} [CommSemiring F] [Nontrivial F]
    (d : ℕ) (K : Fin d → F) :
    (higherDegreePoly d K).natDegree = d := by
  apply natDegree_eq_of_degree_eq_some
  rw [higherDegreePoly_def, degree_add_eq_left_of_degree_lt]
  · exact degree_X_pow d
  · rw [degree_X_pow]; exact degree_sum_fin_lt K

/-- Degree-$1$ specialization of `higherDegreePoly`: $P_{1, K}(X) = X + K_0$. -/
theorem higherDegreePoly_deg_one {F : Type*} [CommSemiring F] (K : Fin 1 → F) :
    higherDegreePoly 1 K = X + C (K 0) := by
  rw [higherDegreePoly_def, pow_one, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one]

/-- Degree-$2$ specialization of `higherDegreePoly` on key vector `![K₀, K₁]`:
$P_{2, (K_0, K_1)}(X) = X^2 + K_1 X + K_0$. -/
theorem higherDegreePoly_deg_two {F : Type*} [CommRing F] (K₀ K₁ : F) :
    higherDegreePoly 2 ![K₀, K₁] = X ^ 2 + C K₁ * X + C K₀ := by
  rw [higherDegreePoly_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The degree-$d$ Legendre PRF over a finite field $F$, mapping input $x \in F$ and secret key
tuple $K : \mathrm{Fin}\,d \to F$ to $\mathrm{PRF}(x^d + \sum_{j < d} K_j x^j) \in
\mathrm{Fin}\,2$. -/
noncomputable def higherDegreePRF (F : Type*) [Field F] [Fintype F] (d : ℕ) (K : Fin d → F)
    (x : F) : Fin 2 :=
  prfBit F ((higherDegreePoly d K).eval x)

/-- Unfolding lemma for `higherDegreePRF`. -/
theorem higherDegreePRF_def (F : Type*) [Field F] [Fintype F] (d : ℕ) (K : Fin d → F) :
    higherDegreePRF F d K = fun x ↦ prfBit F ((higherDegreePoly d K).eval x) := by
  rfl

@[simp]
theorem higherDegreePRF_apply (F : Type*) [Field F] [Fintype F] (d : ℕ) (K : Fin d → F) (x : F) :
    higherDegreePRF F d K x = prfBit F ((higherDegreePoly d K).eval x) := by
  rfl

/-- At degree $d = 1$, `higherDegreePRF` coincides with the single-degree `legendrePRF`. -/
theorem higherDegreePRF_deg_one (F : Type*) [Field F] [Fintype F] (K : Fin 1 → F) (x : F) :
    higherDegreePRF F 1 K x = legendrePRF F (K 0) x := by
  rw [higherDegreePRF_apply, higherDegreePoly_deg_one, eval_add, eval_X, eval_C, legendrePRF_def]

/-- The degree-$2$ (quadratic) Legendre PRF over a finite field $F$ with secret key pair
$(K_1, K_0) \in F \times F$: $\mathrm{PRF}_{K_1, K_0}(x) = \mathrm{PRF}(x^2 + K_1 x + K_0)$. -/
noncomputable def quadraticPRF (F : Type*) [Field F] [Fintype F] (K₁ K₀ x : F) : Fin 2 :=
  prfBit F (x ^ 2 + K₁ * x + K₀)

/-- Unfolding lemma for `quadraticPRF`. -/
theorem quadraticPRF_def (F : Type*) [Field F] [Fintype F] (K₁ K₀ x : F) :
    quadraticPRF F K₁ K₀ x = prfBit F (x ^ 2 + K₁ * x + K₀) := by
  rfl

/-- Equivalence between `quadraticPRF` and the $d = 2$ specialization of `higherDegreePRF` with
key tuple `![K₀, K₁]`. -/
theorem quadraticPRF_eq_higherDegreePRF (F : Type*) [Field F] [Fintype F] (K₁ K₀ x : F) :
    quadraticPRF F K₁ K₀ x = higherDegreePRF F 2 ![K₀, K₁] x := by
  rw [higherDegreePRF_apply, higherDegreePoly_deg_two, eval_add, eval_add, eval_pow, eval_X,
    eval_mul, eval_C, eval_X, eval_C, quadraticPRF_def]

/-- Evaluation of `quadraticPRF` along a geometric query sequence $X_i = g^i$:
$\mathrm{PRF}((g^i)^2 + K_1 g^i + K_0)$. -/
theorem quadraticPRF_geomQuery (F : Type*) [Field F] [Fintype F] (K₁ K₀ g : F) (i : ℕ) :
    quadraticPRF F K₁ K₀ (geomQuery F g i) = prfBit F ((g ^ i) ^ 2 + K₁ * g ^ i + K₀) := by
  rw [geomQuery_def, quadraticPRF_def]

end HigherDegreeDef

/-! ### 2. Impossibility of Universal Multiplicative Factoring for $d = 2$ -/

section ImpossibilityOfFactoring

private theorem two_le_card_sub_one_of_char_ne_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) :
    2 ≤ Fintype.card F - 1 := by
  have hmod : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hchar
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  omega

private theorem sum_quadraticChar_mul_add_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) :
    (∑ u : F, quadraticChar F (u * (u + 1))) = -1 := by
  have hsub := TauCeti.sum_quadraticChar_mul_sub hchar (-1 : F)
  have hneg1_ne : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg1_ne] at hsub
  have hterm : ∀ u : F,
      quadraticChar F (u * (-1 - u)) = quadraticChar F (-1) * quadraticChar F (u * (u + 1)) :=
    fun u ↦ by rw [show u * (-1 - u) = (-1) * (u * (u + 1)) by ring, map_mul]
  simp_rw [hterm, ← Finset.mul_sum] at hsub
  have hsq : quadraticChar F (-1) * quadraticChar F (-1) = 1 := by
    rw [← map_mul, neg_one_mul, neg_neg, map_one]
  calc
    (∑ u : F, quadraticChar F (u * (u + 1)))
        = quadraticChar F (-1) * (quadraticChar F (-1) *
            ∑ u : F, quadraticChar F (u * (u + 1))) := by rw [← mul_assoc, hsq, one_mul]
    _ = -(quadraticChar F (-1) * quadraticChar F (-1)) := by rw [hsub]; ring
    _ = -1 := by rw [hsq]

/-- **Symbol-Level Impossibility of Universal Multiplicative Factoring for $d = 2$**: over every
finite field $F$ of odd characteristic and primitive generator $g$ of $F^\times$, there exists no
universal reference sequence $R : \mathbb{N} \to \mathbb{Z}$ such that for every non-trivial
quadratic key $(K_1, K_0) \neq (0, 0)$, the geometric generalized Legendre sequence
$L((g^i)^2 + K_1 g^i + K_0)$ factors as $c \cdot R(i + j)$ for some key-dependent constant
$c \in \mathbb{Z}$ and shift $j \in \mathbb{N}$. -/
theorem not_exists_universal_quadratic_factoring_symbol (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {g : F} (hg : IsPrimitiveRoot g (Fintype.card F - 1)) :
    ¬ ∃ R : ℕ → ℤ, ∀ K₁ K₀ : F, (K₁ ≠ 0 ∨ K₀ ≠ 0) →
      ∃ (c : ℤ) (j : ℕ), ∀ i : ℕ,
        genLegendre F ((g ^ i) ^ 2 + K₁ * g ^ i + K₀) = c * R (i + j) := by
  rintro ⟨R, hR⟩
  set N := Fintype.card F - 1
  have hN2 : 2 ≤ N := two_le_card_sub_one_of_char_ne_two hchar
  have hg_ne_zero : g ≠ 0 := hg.ne_zero (by omega)
  have hg_ne_one : g ≠ 1 := fun hg1 ↦ by
    have := Nat.le_of_dvd (by omega) (hg.dvd_of_pow_eq_one 1 (by rw [pow_one, hg1]))
    omega
  obtain ⟨c₁, j₁, hA⟩ := hR (-2) 1 (Or.inr one_ne_zero)
  have hc₁_ne : c₁ ≠ 0 := by
    have h1 := hA 1
    rw [pow_one, show g ^ 2 + (-2 : F) * g + 1 = (g - 1) ^ 2 by ring] at h1
    have hL1 : genLegendre F ((g - 1) ^ 2) = 1 :=
      (genLegendre_eq_one_iff F _).mpr ⟨pow_ne_zero 2 (sub_ne_zero.mpr hg_ne_one),
        ⟨g - 1, sq (g - 1)⟩⟩
    intro hc0; rw [hL1, hc0, zero_mul] at h1; omega
  have hR_zero : ∀ k : ℕ, R (k * N + j₁) = 0 := by
    intro k
    have hk := hA (k * N)
    have hgpow : g ^ (k * N) = 1 := by rw [mul_comm, pow_mul, hg.pow_eq_one, one_pow]
    rw [hgpow, show (1 : F) ^ 2 + (-2 : F) * 1 + 1 = 0 by ring, genLegendre_zero] at hk
    exact (mul_eq_zero.mp hk.symm).resolve_left hc₁_ne
  obtain ⟨c₂, j₂, hB⟩ := hR 0 (-g) (Or.inr (neg_ne_zero.mpr hg_ne_zero))
  have hnot_sq_g : ¬ IsSquare g :=
    (genLegendre_eq_neg_one_iff F g).mp (genLegendre_primitiveRoot_eq_neg_one hchar hg)
  have hR_nonzero : ∀ i : ℕ, R (i + j₂) ≠ 0 := by
    intro i hR0
    have hi := hB i
    rw [hR0, mul_zero] at hi
    have hzero : (g ^ i) ^ 2 + 0 * g ^ i + -g = 0 := (genLegendre_eq_zero_iff F _).mp hi
    exact hnot_sq_g ⟨g ^ i, by linear_combination -hzero⟩
  have hm_ge : j₂ ≤ j₂ * N + j₁ := by
    have := Nat.mul_le_mul_left j₂ (by omega : 1 ≤ N); omega
  exact hR_nonzero (j₂ * N + j₁ - j₂) (by rw [Nat.sub_add_cancel hm_ge]; exact hR_zero j₂)

/-- Extension-field specialization of `not_exists_universal_quadratic_factoring_symbol` over
$\mathbb{F}_{p^r}$ for any odd prime $p \neq 2$. -/
theorem not_exists_universal_quadratic_factoring_symbol_extField {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {I : (ZMod p)[X]} [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1)) :
    ¬ ∃ R : ℕ → ℤ, ∀ K₁ K₀ : ExtField p I, (K₁ ≠ 0 ∨ K₀ ≠ 0) →
      ∃ (c : ℤ) (j : ℕ), ∀ i : ℕ,
        genLegendre (ExtField p I) ((g ^ i) ^ 2 + K₁ * g ^ i + K₀) = c * R (i + j) := by
  have hchar : ringChar (ExtField p I) ≠ 2 := by rw [ringChar.eq (ExtField p I) p]; exact hp2
  have hg' : IsPrimitiveRoot g (Fintype.card (ExtField p I) - 1) := by
    rwa [card_extField (Fact.out : Irreducible I) hr]
  exact not_exists_universal_quadratic_factoring_symbol (ExtField p I) hchar hg'

/-- **Binary PRF-Bit Impossibility of Universal Multiplicative Factoring for $d = 2$**: over every
finite field $F$ of odd characteristic and primitive generator $g$ of $F^\times$, there exists no
universal binary reference sequence $R_0 : \mathbb{N} \to \mathrm{Fin}\,2$ such that for every
non-trivial quadratic key $(K_1, K_0) \neq (0, 0)$, the geometric PRF output stream
$\mathrm{quadraticPRF}(K_1, K_0, g^i)$ agrees globally with either $R_0(i + j)$ or its bitwise
complement $1 - R_0(i + j)$ for some shift $j \in \mathbb{N}$. -/
theorem not_exists_universal_quadratic_factoring_prfBit (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) {g : F} (hg : IsPrimitiveRoot g (Fintype.card F - 1)) :
    ¬ ∃ R₀ : ℕ → Fin 2, ∀ K₁ K₀ : F, (K₁ ≠ 0 ∨ K₀ ≠ 0) →
      ∃ j : ℕ,
        (∀ i : ℕ, quadraticPRF F K₁ K₀ (g ^ i) = R₀ (i + j)) ∨
        (∀ i : ℕ, quadraticPRF F K₁ K₀ (g ^ i) = 1 - R₀ (i + j)) := by
  classical
  rintro ⟨R₀, hR₀⟩
  set N := Fintype.card F - 1
  have hN2 : 2 ≤ N := two_le_card_sub_one_of_char_ne_two hchar
  have hsq_zero : ∀ i : ℕ, quadraticPRF F (-2) 1 (g ^ i) = 0 := by
    intro i
    rw [quadraticPRF_def, show (g ^ i) ^ 2 + (-2 : F) * g ^ i + 1 = (g ^ i - 1) ^ 2 by ring]
    have hnot1 : prfBit F ((g ^ i - 1) ^ 2) ≠ 1 := fun h1 ↦
      ((genLegendre_eq_neg_one_iff F _).mp ((prfBit_eq_one_iff F _).mp h1))
        ⟨g ^ i - 1, sq (g ^ i - 1)⟩
    omega
  obtain ⟨j₁, hA⟩ := hR₀ (-2) 1 (Or.inr one_ne_zero)
  have hconst : ∃ b₀ : Fin 2, ∀ m : ℕ, j₁ ≤ m → R₀ m = b₀ := by
    rcases hA with hpos | hneg
    · refine ⟨0, fun m hm ↦ ?_⟩
      have h := hpos (m - j₁); rwa [Nat.sub_add_cancel hm, hsq_zero, eq_comm] at h
    · refine ⟨1, fun m hm ↦ ?_⟩
      have h := hneg (m - j₁); rw [Nat.sub_add_cancel hm, hsq_zero] at h; omega
  rcases hconst with ⟨b₀, hb₀⟩
  obtain ⟨i₀, ⟨_, hi₀_eq⟩, _⟩ :=
    existsUnique_discreteLog hg (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
  have hval0 : ∀ k : ℕ, quadraticPRF F 1 0 (g ^ (i₀ + k * N)) = 0 := fun k ↦ by
    rw [pow_add, mul_comm k N, pow_mul, hg.pow_eq_one, one_pow, mul_one, hi₀_eq,
      quadraticPRF_def, show (-1 : F) ^ 2 + 1 * (-1 : F) + 0 = 0 by ring, prfBit_zero]
  have hex_neg : ∃ u₁ : F, genLegendre F (u₁ * (u₁ + 1)) = -1 := by
    by_contra hall; push Not at hall
    have hnonneg : ∀ u : F, 0 ≤ quadraticChar F (u * (u + 1)) := fun u ↦ by
      have hu := hall u; rw [← genLegendre_def]
      rcases genLegendre_values F (u * (u + 1)) with h0 | h1 | hm1 <;> omega
    have hsum_nonneg : (0 : ℤ) ≤ ∑ u : F, quadraticChar F (u * (u + 1)) :=
      Finset.sum_nonneg fun u _ ↦ hnonneg u
    rw [sum_quadraticChar_mul_add_one hchar] at hsum_nonneg; omega
  rcases hex_neg with ⟨u₁, hu₁_sym⟩
  have hu₁_ne : u₁ ≠ 0 := by rintro rfl; rw [zero_mul, genLegendre_zero] at hu₁_sym; omega
  obtain ⟨i₁, ⟨_, hi₁_eq⟩, _⟩ := existsUnique_discreteLog hg hu₁_ne
  have hval1 : ∀ k : ℕ, quadraticPRF F 1 0 (g ^ (i₁ + k * N)) = 1 := fun k ↦ by
    rw [pow_add, mul_comm k N, pow_mul, hg.pow_eq_one, one_pow, mul_one, hi₁_eq,
      quadraticPRF_def, show u₁ ^ 2 + 1 * u₁ + 0 = u₁ * (u₁ + 1) by ring, prfBit_eq_one_iff]
    exact hu₁_sym
  obtain ⟨j₂, hB⟩ := hR₀ 1 0 (Or.inl one_ne_zero)
  have hge0 : j₁ ≤ (i₀ + j₁ * N) + j₂ := by
    have := Nat.mul_le_mul_left j₁ (by omega : 1 ≤ N); omega
  have hge1 : j₁ ≤ (i₁ + j₁ * N) + j₂ := by
    have := Nat.mul_le_mul_left j₁ (by omega : 1 ≤ N); omega
  rcases hB with hBpos | hBneg
  · have e0 := hBpos (i₀ + j₁ * N); have e1 := hBpos (i₁ + j₁ * N)
    rw [hval0 j₁, hb₀ _ hge0] at e0; rw [hval1 j₁, hb₀ _ hge1] at e1; omega
  · have e0 := hBneg (i₀ + j₁ * N); have e1 := hBneg (i₁ + j₁ * N)
    rw [hval0 j₁, hb₀ _ hge0] at e0; rw [hval1 j₁, hb₀ _ hge1] at e1; omega

/-- Extension-field specialization of `not_exists_universal_quadratic_factoring_prfBit` over
$\mathbb{F}_{p^r}$ for any odd prime $p \neq 2$. -/
theorem not_exists_universal_quadratic_factoring_prfBit_extField {p : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) {I : (ZMod p)[X]} [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1)) :
    ¬ ∃ R₀ : ℕ → Fin 2, ∀ K₁ K₀ : ExtField p I, (K₁ ≠ 0 ∨ K₀ ≠ 0) →
      ∃ j : ℕ,
        (∀ i : ℕ, quadraticPRF (ExtField p I) K₁ K₀ (g ^ i) = R₀ (i + j)) ∨
        (∀ i : ℕ, quadraticPRF (ExtField p I) K₁ K₀ (g ^ i) = 1 - R₀ (i + j)) := by
  have hchar : ringChar (ExtField p I) ≠ 2 := by rw [ringChar.eq (ExtField p I) p]; exact hp2
  have hg' : IsPrimitiveRoot g (Fintype.card (ExtField p I) - 1) := by
    rwa [card_extField (Fact.out : Irreducible I) hr]
  exact not_exists_universal_quadratic_factoring_prfBit (ExtField p I) hchar hg'

end ImpossibilityOfFactoring

/-! ### 3. Completing the Square, Tschirnhaus Reduction, and Key-Space Security Bounds -/

section AlgebraicReductionsAndSecurityBounds

/-- Completing-the-square bijection on quadratic key pairs $(K_1, K_0) \in F \times F$ when
$2 \neq 0$ in $F$, sending $(K_1, K_0) \mapsto (2^{-1} K_1,\, K_0 - (2^{-1} K_1)^2)$ with inverse
$(s, \Delta) \mapsto (2 s,\, \Delta + s^2)$. -/
noncomputable def completeSquareEquiv {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    F × F ≃ F × F where
  toFun p := (2⁻¹ * p.1, p.2 - (2⁻¹ * p.1) ^ 2)
  invFun q := (2 * q.1, q.2 + q.1 ^ 2)
  left_inv p := by
    have h : (2 : F) * (2⁻¹ * p.1) = p.1 := by rw [← mul_assoc, mul_inv_cancel₀ h2, one_mul]
    ext <;> dsimp
    · exact h
    · ring
  right_inv q := by
    have h : (2 : F)⁻¹ * (2 * q.1) = q.1 := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
    ext <;> dsimp
    · exact h
    · rw [h]; ring

@[simp]
theorem completeSquareEquiv_apply {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (K₁ K₀ : F) :
    completeSquareEquiv h2 (K₁, K₀) = (2⁻¹ * K₁, K₀ - (2⁻¹ * K₁) ^ 2) := by
  rfl

@[simp]
theorem completeSquareEquiv_symm_apply {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (s Δ : F) :
    (completeSquareEquiv h2).symm (s, Δ) = (2 * s, Δ + s ^ 2) := by
  rfl

/-- Algebraic completing-the-square identity over any field $F$ with $2 \neq 0$:
$x^2 + K_1 x + K_0 = (x + 2^{-1} K_1)^2 + (K_0 - (2^{-1} K_1)^2)$. -/
theorem quadratic_complete_square {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (K₁ K₀ x : F) :
    x ^ 2 + K₁ * x + K₀ = (x + 2⁻¹ * K₁) ^ 2 + (K₀ - (2⁻¹ * K₁) ^ 2) := by
  calc
    x ^ 2 + K₁ * x + K₀ = x ^ 2 + ((2 : F) * 2⁻¹) * K₁ * x + K₀ := by
      rw [mul_inv_cancel₀ h2, one_mul]
    _ = (x + 2⁻¹ * K₁) ^ 2 + (K₀ - (2⁻¹ * K₁) ^ 2) := by ring

/-- Reduction of `quadraticPRF` via `completeSquareEquiv`: with $(s, \Delta) =
\mathrm{completeSquareEquiv}(K_1, K_0)$, $\mathrm{quadraticPRF}(K_1, K_0, x) =
\mathrm{PRF}((x + s)^2 + \Delta)$. -/
theorem quadraticPRF_complete_square {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (K₁ K₀ x : F) :
    quadraticPRF F K₁ K₀ x =
      prfBit F ((x + (completeSquareEquiv h2 (K₁, K₀)).1) ^ 2 +
        (completeSquareEquiv h2 (K₁, K₀)).2) := by
  rw [completeSquareEquiv_apply, quadraticPRF_def, quadratic_complete_square h2 K₁ K₀ x]

/-- Depressed-quadratic input shift for `quadraticPRF`: evaluating at $y - 2^{-1} K_1$ eliminates
the linear coefficient $K_1$, yielding $\mathrm{PRF}(y^2 + (K_0 - (2^{-1} K_1)^2))$. -/
theorem quadraticPRF_depressed_shift {F : Type*} [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (K₁ K₀ y : F) :
    quadraticPRF F K₁ K₀ (y - 2⁻¹ * K₁) = prfBit F (y ^ 2 + (K₀ - (2⁻¹ * K₁) ^ 2)) := by
  rw [quadraticPRF_complete_square h2, completeSquareEquiv_apply, sub_add_cancel]

/-- **Tschirnhaus Degree-$(d - 1)$ Coefficient Elimination**: for $d \geq 1$ over any field $F$
with $(d : F) \neq 0$, composing `higherDegreePoly d K` with the linear shift
$X - (d^{-1} K_{d-1})$ yields a monic polynomial of degree $d$ whose $(d - 1)$-th coefficient
vanishes identically. -/
theorem higherDegreePoly_tschirnhaus {F : Type*} [Field F] {d : ℕ} (hd1 : 1 ≤ d)
    (hd : (d : F) ≠ 0) (K : Fin d → F) :
    let Q := (higherDegreePoly d K).comp (X - C ((d : F)⁻¹ * K ⟨d - 1, by omega⟩))
    Q.Monic ∧ Q.natDegree = d ∧ Q.coeff (d - 1) = 0 := by
  intro Q
  set s : F := (d : F)⁻¹ * K ⟨d - 1, by omega⟩
  have hds : (d : F) * s = K ⟨d - 1, by omega⟩ := by
    dsimp [s]; rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
  have hlin_deg : (X - C s).natDegree = 1 := natDegree_X_sub_C s
  have hmonic : Q.Monic :=
    (higherDegreePoly_monic d K).comp (monic_X_sub_C s) (by rw [hlin_deg]; exact one_ne_zero)
  have hdeg : Q.natDegree = d := by
    dsimp [Q]; rw [natDegree_comp, higherDegreePoly_natDegree d K, hlin_deg, mul_one]
  refine ⟨hmonic, hdeg, ?_⟩
  have hQ_eq : Q = (X + C (-s)) ^ d + ∑ j : Fin d, C (K j) * (X + C (-s)) ^ (j : ℕ) := by
    dsimp [Q]
    rw [show X - C s = X + C (-s) by rw [map_neg, sub_eq_add_neg], higherDegreePoly_def,
      add_comp, pow_comp, X_comp, sum_comp]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comp, C_comp, pow_comp, X_comp]
  rw [hQ_eq, coeff_add, coeff_X_add_C_pow, coeff_sum_fin]
  have hchoose_d : d.choose (d - 1) = d := by
    rw [← Nat.choose_symm (by omega : d - 1 ≤ d), show d - (d - 1) = 1 by omega,
      Nat.choose_one_right]
  have hfirst : (-s) ^ (d - (d - 1)) * (d.choose (d - 1) : F) = -K ⟨d - 1, by omega⟩ := by
    rw [show d - (d - 1) = 1 by omega, pow_one, hchoose_d, ← hds]; ring
  have hsum : (∑ j : Fin d, (C (K j) * (X + C (-s)) ^ (j : ℕ)).coeff (d - 1)) =
      K ⟨d - 1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨d - 1, by omega⟩]
    · simp only [coeff_C_mul, coeff_X_add_C_pow, Nat.sub_self, pow_zero, Nat.choose_self,
        Nat.cast_one, mul_one]
    · intro j _ hj
      have hj_lt : (j : ℕ) < d - 1 := by
        have hne : (j : ℕ) ≠ d - 1 := fun heq ↦ hj (Fin.ext heq)
        have := j.isLt; omega
      rw [coeff_C_mul, coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hj_lt, Nat.cast_zero,
        mul_zero, mul_zero]
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  rw [hfirst, hsum, neg_add_cancel]

/-- Evaluation of `higherDegreePRF` under the Tschirnhaus shift $y - d^{-1} K_{d-1}$ coincides
with `prfBit` applied to the depressed degree-$d$ polynomial when $(d : F) \neq 0$. -/
theorem higherDegreePRF_tschirnhaus_shift {F : Type*} [Field F] [Fintype F] {d : ℕ}
    (hd1 : 1 ≤ d) (hd : (d : F) ≠ 0) (K : Fin d → F) (y : F) :
    let Q := (higherDegreePoly d K).comp (X - C ((d : F)⁻¹ * K ⟨d - 1, by omega⟩))
    Q.Monic ∧ Q.natDegree = d ∧ Q.coeff (d - 1) = 0 ∧
      higherDegreePRF F d K (y - (d : F)⁻¹ * K ⟨d - 1, by omega⟩) =
        prfBit F (Q.eval y) := by
  intro Q
  rcases higherDegreePoly_tschirnhaus hd1 hd K with ⟨hmon, hdeg, hcoeff⟩
  exact ⟨hmon, hdeg, hcoeff,
    by rw [higherDegreePRF_apply, eval_comp, eval_sub, eval_X, eval_C]⟩

/-- The full key space $\mathrm{Fin}\,d \to \mathbb{F}_{p^r}$ of the degree-$d$ Legendre PRF over
`ExtField p I` (with $\deg(I) = r$) has cardinality $p^{d r}$. -/
theorem card_higherDegreeKeySpace {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r) (d : ℕ) :
    Fintype.card (Fin d → ExtField p I) = p ^ (d * r) := by
  rw [Fintype.card_fun, card_extField (Fact.out : Irreducible I) hr, Fintype.card_fin,
    ← pow_mul, mul_comm]

/-- The Meet-in-the-Middle half-degree parameter space
$\mathrm{Fin}\,\lfloor d / 2 \rfloor \to \mathbb{F}_{p^r}$ over `ExtField p I` has cardinality
$p^{\lfloor d / 2 \rfloor r}$. -/
theorem card_mitmReducedKeySpace {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r) (d : ℕ) :
    Fintype.card (Fin (d / 2) → ExtField p I) = p ^ ((d / 2) * r) :=
  card_higherDegreeKeySpace I hr (d / 2)

/-- Canonical Meet-in-the-Middle key-space decomposition splitting a degree-$d$ key tuple
`Fin d → F` into lower and upper half-tuples `(Fin (d / 2) → F) × (Fin (d - d / 2) → F)`. -/
def higherDegreeKeySpace_mitmEquiv (F : Type*) (d : ℕ) :
    (Fin d → F) ≃ (Fin (d / 2) → F) × (Fin (d - d / 2) → F) :=
  (Equiv.arrowCongr (finCongr (Nat.add_sub_of_le (Nat.div_le_self d 2)).symm)
    (Equiv.refl F)).trans
    ((Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl F)).trans
      (Equiv.sumArrowEquivProdArrow (Fin (d / 2)) (Fin (d - d / 2)) F))

/-- Multiplicative key-space factorization across the Meet-in-the-Middle split:
$|\mathrm{Fin}\,d \to \mathbb{F}_{p^r}| = p^{\lfloor d/2 \rfloor r} \cdot
p^{(d - \lfloor d/2 \rfloor) r} = p^{d r}$. -/
theorem card_higherDegreeKeySpace_mitm_split {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r) (d : ℕ) :
    Fintype.card (Fin (d / 2) → ExtField p I) *
        Fintype.card (Fin (d - d / 2) → ExtField p I) =
      p ^ (d * r) := by
  rw [← Fintype.card_prod, ← Fintype.card_congr (higherDegreeKeySpace_mitmEquiv (ExtField p I) d),
    card_higherDegreeKeySpace I hr d]

/-- At degree $d = 2$, the Meet-in-the-Middle half-degree parameter space has cardinality $p^r$,
matching the single-degree key space size. -/
theorem card_mitmReducedKeySpace_deg_two {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r) :
    Fintype.card (Fin (2 / 2) → ExtField p I) = p ^ r := by
  rw [card_mitmReducedKeySpace I hr 2, show 2 / 2 = 1 by decide, one_mul]

/-- For degrees $d \geq 4$, the Meet-in-the-Middle half-degree parameter space has cardinality at
least $p^{2 r}$, strictly exceeding $p^r$ for every positive extension degree $r \geq 1$. -/
theorem card_mitmReducedKeySpace_ge_pow_two_mul {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r) {d : ℕ} (hd : 4 ≤ d) :
    p ^ (2 * r) ≤ Fintype.card (Fin (d / 2) → ExtField p I) ∧
      p ^ r < Fintype.card (Fin (d / 2) → ExtField p I) := by
  rw [card_mitmReducedKeySpace I hr d]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hr_pos : 0 < r := hr ▸ (Fact.out : Irreducible I).natDegree_pos
  have hle : 2 * r ≤ (d / 2) * r := Nat.mul_le_mul_right r (by omega)
  exact ⟨Nat.pow_le_pow_right (by omega) hle,
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega : r < 2 * r))
      (Nat.pow_le_pow_right (by omega) hle)⟩

end AlgebraicReductionsAndSecurityBounds

/-! ### 4. Non-Degenerate Witness over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ -/

section WitnessF9

/-- Concrete Section 5 witness over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ with primitive
generator $g = x + 1$:
1. Universal multiplicative geometric factoring fails for `quadraticPRF` over $\mathbb{F}_9$ at
   both symbol and binary PRF-bit levels;
2. Completing the square reduces the non-prime-subfield quadratic key $(K_1, K_0) = (2x, 1)$ to
   the depressed form $\mathrm{PRF}((y + x)^2 + 2)$;
3. Tschirnhaus shifting eliminates the cubic ($X^3$) coefficient of any degree-$4$ key polynomial
   over $\mathbb{F}_9$, while the MITM half-degree space grows from $9$ at $d = 2$ to $81 > 9$ at
   $d = 4$. -/
theorem higherDegree_F9_witness :
    let g : ExtField 3 (X ^ 2 + 1) := extGen 3 + 1
    (¬ ∃ R : ℕ → ℤ, ∀ K₁ K₀ : ExtField 3 (X ^ 2 + 1), (K₁ ≠ 0 ∨ K₀ ≠ 0) →
      ∃ (c : ℤ) (j : ℕ), ∀ i : ℕ,
        genLegendre (ExtField 3 (X ^ 2 + 1)) ((g ^ i) ^ 2 + K₁ * g ^ i + K₀) = c * R (i + j)) ∧
    (¬ ∃ R₀ : ℕ → Fin 2, ∀ K₁ K₀ : ExtField 3 (X ^ 2 + 1), (K₁ ≠ 0 ∨ K₀ ≠ 0) →
      ∃ j : ℕ,
        (∀ i : ℕ, quadraticPRF (ExtField 3 (X ^ 2 + 1)) K₁ K₀ (g ^ i) = R₀ (i + j)) ∨
        (∀ i : ℕ, quadraticPRF (ExtField 3 (X ^ 2 + 1)) K₁ K₀ (g ^ i) = 1 - R₀ (i + j))) ∧
    (∀ y : ExtField 3 (X ^ 2 + 1),
      quadraticPRF (ExtField 3 (X ^ 2 + 1)) (2 * extGen 3) 1 y =
        prfBit (ExtField 3 (X ^ 2 + 1)) ((y + extGen 3) ^ 2 + 2)) ∧
    (∀ K : Fin 4 → ExtField 3 (X ^ 2 + 1),
      ((higherDegreePoly 4 K).comp
        (X - C ((4 : ExtField 3 (X ^ 2 + 1))⁻¹ * K ⟨3, by decide⟩))).coeff 3 = 0) ∧
    Fintype.card (Fin (2 / 2) → ExtField 3 (X ^ 2 + 1)) = 9 ∧
    Fintype.card (Fin (4 / 2) → ExtField 3 (X ^ 2 + 1)) = 81 := by
  intro g
  have hg := isPrimitiveRoot_extGen_add_one_F9
  have h3 : (3 : ExtField 3 (X ^ 2 + 1)) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (ExtField 3 (X ^ 2 + 1)) 3
  have hx2 : (extGen 3 : ExtField 3 (X ^ 2 + 1)) ^ 2 = -1 := by
    have h := extGen_aeval_eq_zero 3 (X ^ 2 + 1 : (ZMod 3)[X])
    simp only [map_add, map_pow, aeval_X, map_one] at h
    exact eq_neg_of_add_eq_zero_left h
  have h2_ne : (2 : ExtField 3 (X ^ 2 + 1)) ≠ 0 := fun h20 ↦
    one_ne_zero (by
      calc (1 : ExtField 3 (X ^ 2 + 1)) = (3 : ExtField 3 (X ^ 2 + 1)) - 2 := by ring
        _ = 0 := by rw [h3, h20, sub_zero])
  have h4_ne : ((4 : ℕ) : ExtField 3 (X ^ 2 + 1)) ≠ 0 := by
    have h41 : ((4 : ℕ) : ExtField 3 (X ^ 2 + 1)) = 1 := by
      calc ((4 : ℕ) : ExtField 3 (X ^ 2 + 1)) = (3 : ExtField 3 (X ^ 2 + 1)) + 1 := by norm_num
        _ = 1 := by rw [h3, zero_add]
    rw [h41]; exact one_ne_zero
  refine ⟨not_exists_universal_quadratic_factoring_symbol_extField (by decide)
      natDegree_X_sq_add_one_zmod3 hg,
    not_exists_universal_quadratic_factoring_prfBit_extField (by decide)
      natDegree_X_sq_add_one_zmod3 hg,
    ?_, fun K ↦ (higherDegreePoly_tschirnhaus (d := 4) (by decide) h4_ne K).2.2,
    by simpa using card_mitmReducedKeySpace_deg_two (X ^ 2 + 1) natDegree_X_sq_add_one_zmod3,
    by simpa using card_mitmReducedKeySpace (X ^ 2 + 1) natDegree_X_sq_add_one_zmod3 4⟩
  intro y
  rw [quadraticPRF_complete_square h2_ne, completeSquareEquiv_apply]
  have hs : (2 : ExtField 3 (X ^ 2 + 1))⁻¹ * (2 * extGen 3) = extGen 3 := by
    rw [← mul_assoc, inv_mul_cancel₀ h2_ne, one_mul]
  rw [hs, hx2]; congr 1; ring

end WitnessF9

end Papers.arxiv_2604_04833
