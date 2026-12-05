module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Gyanendra K. Verma,
   "Quasi-twisted codes and their connection with additive constacyclic codes over finite
   fields", arXiv:2603.06309 (v2), https://arxiv.org/abs/2603.06309. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2603_06309.HermitianInner
public import Papers.arxiv_2603_06309.Structure

import TauCeti.FieldTheory.Finite.Four

/-!
# Explicit Polynomial Generators for Hermitian Duals of Quasi-Twisted Codes

Formalization of Theorems 6.4 and 6.5 and Example 6.6 from Section 6 of Abdukhalikov and Verma,
*Quasi-twisted codes and their connection with additive constacyclic codes over finite fields*
(`arXiv:2603.06309v2`), in Lean under standard Lean axioms.

## Main declarations

* `conjReciprocal_mul`: multiplicativity of `conjReciprocal σ` over a field.
* `hermitianDualQT2_codeOfGenPair` (Theorem 6.4): explicit lower-triangular polynomial generators
  for the Hermitian dual of an index-`2` canonical generator pair code.
* `hermitianDualQT2_codeOfGenPair_iterateFrobenius`: finite-field Frobenius specialization over
  `𝔽_{q^2}` (`q = p ^ n`).
* `hermitianDualQT2_codeOfSingleGen` (Theorem 6.5): explicit two-generator Hermitian dual of a
  one-generator index-`2` quasi-twisted code (generalized without the unused `gcd(m, q) = 1`
  assumption).
* `example_6_6_X_pow_eleven_sub`, `example_6_6_isCanonicalGenPair`,
  `example_6_6_hermitianDualQT2`, `example_6_6_hermitianDualQT2_cast`,
  `example_6_6_finrank`, `example_6_6_galoisField` (Example 6.6 over fields of characteristic `2`
  containing a cube root of unity, instantiated on `GaloisField 2 2`).

## Source correspondence

* Section 6: Theorem 6.4, Theorem 6.5, Example 6.6.
-/

public section

open Finset Polynomial TauCeti

namespace Papers.arxiv_2603_06309

local notation "CQuot" => ConstacyclicQuot
local notation "toCQuot" => toConstacyclicQuot
local notation "QTCode2" => QuasiTwistedCode2

/-- `conjReciprocal σ` is multiplicative over a field `E`. -/
theorem conjReciprocal_mul {E : Type*} [Field E] (σ : E →+* E) (a b : E[X]) :
    conjReciprocal σ (a * b) = conjReciprocal σ a * conjReciprocal σ b := by
  rw [conjReciprocal_eq_map_reverse, reverse_mul_of_domain, Polynomial.map_mul,
    conjReciprocal_eq_map_reverse, conjReciprocal_eq_map_reverse]

private lemma conjReciprocal_mul_dvd_X_pow_sub_C_inv_mul {E : Type*} [Field E] (σ : E →+* E)
    {m : ℕ} {lam : E} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : E[X]}
    (hdvd : g₁₁ * g₂₂ ∣ (X ^ m - C lam) * g₁₂) :
    conjReciprocal σ g₁₁ * conjReciprocal σ g₂₂ ∣
      (X ^ m - C (σ lam)⁻¹) * conjReciprocal σ g₁₂ := by
  rw [conjReciprocal_eq_map_reverse, conjReciprocal_eq_map_reverse,
    conjReciprocal_eq_map_reverse, ← map_inv₀ σ]
  have hd := Polynomial.map_dvd σ (reverse_mul_dvd_X_pow_sub_C_inv_mul_reverse hlam hdvd)
  simpa only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C] using hd

private lemma hermitianInnerQuot_add_left {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) [NeZero m] (lam : E) (a₁ a₂ : CQuot E m lam)
    (b : CQuot E m (σ lam)⁻¹) :
    hermitianInnerQuot σ m lam (a₁ + a₂) b =
      hermitianInnerQuot σ m lam a₁ b + hermitianInnerQuot σ m lam a₂ b := by
  simp only [hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ, euclideanInnerQuot_add_left]

private lemma hermitianInnerQuot_add_right {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) [NeZero m] (lam : E) (a : CQuot E m lam)
    (b₁ b₂ : CQuot E m (σ lam)⁻¹) :
    hermitianInnerQuot σ m lam a (b₁ + b₂) =
      hermitianInnerQuot σ m lam a b₁ + hermitianInnerQuot σ m lam a b₂ := by
  simp only [hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ, map_add,
    euclideanInnerQuot_add_right]

private lemma hermitianInnerQuot_zero_right {E : Type*} [Field E] (σ : E →+* E)
    (hσ : Function.Involutive σ) (m : ℕ) [NeZero m] (lam : E) (a : CQuot E m lam) :
    hermitianInnerQuot σ m lam a 0 = 0 := by
  simp only [hermitianInnerQuot_eq_euclideanInnerQuot_conj σ hσ, map_zero,
    euclideanInnerQuot_zero_right]

private lemma C_mul_X_pow_sub_C_inv_eq {E : Type*} [Field E] {a : E} (ha : a ≠ 0) (m : ℕ) :
    -C a * C a * X ^ m + C a = -C a * C a * (X ^ m - C a⁻¹) := by
  calc
    -C a * C a * X ^ m + C a = -C a * C a * X ^ m + C a * C a * C a⁻¹ := by
      rw [← C_mul, ← C_mul, mul_assoc a a a⁻¹, mul_inv_cancel₀ ha, mul_one]
    _ = -C a * C a * (X ^ m - C a⁻¹) := by ring

private lemma castQTCode2_codeOfLowerGenPair {E : Type*} [CommRing E] (m : ℕ) {lam₁ lam₂ : E}
    (h : lam₁ = lam₂) (f₁₁ f₂₁ f₂₂ : E[X]) :
    castQTCode2 m h (codeOfLowerGenPair m lam₁ f₁₁ f₂₁ f₂₂) =
      codeOfLowerGenPair m lam₂ f₁₁ f₂₁ f₂₂ := by
  subst h
  ext ⟨a, b⟩
  rw [mem_castQTCode2_iff]
  have hid : ∀ z : CQuot E m lam₁, castCQuot m (rfl : lam₁ = lam₁) z = z := fun z ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact castCQuot_toConstacyclicQuot m rfl f
  rw [hid a, hid b]

private lemma codeOfLowerGenPair_add_mul {E : Type*} [CommRing E] (m : ℕ) (lam : E)
    (f₁₁ q f₂₁ f₂₂ : E[X]) :
    codeOfLowerGenPair m lam f₁₁ (f₁₁ * q + f₂₁) f₂₂ = codeOfLowerGenPair m lam f₁₁ f₂₁ f₂₂ := by
  ext ⟨a, b⟩
  simp only [mem_codeOfLowerGenPair_iff]
  refine ⟨fun ⟨u, v, h1, h2⟩ ↦ ⟨u + v * toCQuot m lam q, v, ?_, h2⟩,
    fun ⟨u, v, h1, h2⟩ ↦ ⟨u - v * toCQuot m lam q, v, ?_, h2⟩⟩
  · rw [← h1, map_add, map_mul]; ring
  · rw [← h1, map_add, map_mul]; ring

/-! #### Theorem 6.4: Hermitian dual of canonical two-generator codes -/

/-- Explicit polynomial generators for the Hermitian dual of an index-`2` `lam`-quasi-twisted code
`codeOfGenPair m lam g₁₁ g₁₂ g₂₂` satisfying `IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂`. -/
theorem hermitianDualQT2_codeOfGenPair {E : Type*} [Field E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0)
    {g₁₁ g₁₂ g₂₂ : E[X]} (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    let f₁₁ : E[X] := (X ^ m - C (σ lam)⁻¹) / conjReciprocal σ g₁₁
    let f₂₂ : E[X] := (X ^ m - C (σ lam)⁻¹) / conjReciprocal σ g₂₂
    let f₂₁ : E[X] :=
      (-C (σ lam) * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) *
        (X ^ m - C (σ lam)⁻¹) * conjReciprocal σ g₁₂) /
        (conjReciprocal σ g₁₁ * conjReciprocal σ g₂₂)
    hermitianDualQT2 σ m lam (codeOfGenPair m lam g₁₁ g₁₂ g₂₂) =
      codeOfLowerGenPair m (σ lam)⁻¹ f₁₁ f₂₁ f₂₂ := by
  dsimp only
  obtain ⟨hg₁₁_dvd, hg₂₂_dvd, _, hcan_dvd⟩ := isCanonicalGenPair_iff.mp h
  let P' : E[X] := X ^ m - C (σ lam)⁻¹
  let cg₁₁ := conjReciprocal σ g₁₁
  let cg₁₂ := conjReciprocal σ g₁₂
  let cg₂₂ := conjReciprocal σ g₂₂
  let f₁₁ := P' / cg₁₁
  let f₂₂ := P' / cg₂₂
  let f₂₁ := (-C (σ lam) * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * P' * cg₁₂) /
    (cg₁₁ * cg₂₂)
  let code := codeOfGenPair m lam g₁₁ g₁₂ g₂₂
  let D := codeOfLowerGenPair m (σ lam)⁻¹ f₁₁ f₂₁ f₂₂
  have hσlam : σ lam ≠ 0 := (map_ne_zero σ).mpr hlam
  have hcg₁₁_dvd : cg₁₁ ∣ P' := conjReciprocal_dvd_X_pow_sub_C σ hlam hg₁₁_dvd
  have hcg₂₂_dvd : cg₂₂ ∣ P' := conjReciprocal_dvd_X_pow_sub_C σ hlam hg₂₂_dvd
  have hcg₁₁_ne : cg₁₁ ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hcg₁₁_dvd
  have hcg₂₂_ne : cg₂₂ ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hcg₂₂_dvd
  have hcg_dvd : cg₁₁ * cg₂₂ ∣ P' * cg₁₂ :=
    conjReciprocal_mul_dvd_X_pow_sub_C_inv_mul σ hlam hcan_dvd
  have hf₁₁_mul : cg₁₁ * f₁₁ = P' := EuclideanDomain.mul_div_cancel' hcg₁₁_ne hcg₁₁_dvd
  have hf₂₂_mul : cg₂₂ * f₂₂ = P' := EuclideanDomain.mul_div_cancel' hcg₂₂_ne hcg₂₂_dvd
  have hf₁₁_dvd : f₁₁ ∣ P' := ⟨cg₁₁, by rw [mul_comm, hf₁₁_mul]⟩
  have hf₂₂_dvd : f₂₂ ∣ P' := ⟨cg₂₂, by rw [mul_comm, hf₂₂_mul]⟩
  have hnum_dvd : cg₁₁ * cg₂₂ ∣
      -C (σ lam) * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * P' * cg₁₂ := by
    rw [mul_assoc (-C (σ lam) * X ^ (m + g₁₁.natDegree - g₁₂.natDegree)) P' cg₁₂]
    exact dvd_mul_of_dvd_right hcg_dvd _
  have hf₂₁_mul : (cg₁₁ * cg₂₂) * f₂₁ =
      -C (σ lam) * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * P' * cg₁₂ :=
    EuclideanDomain.mul_div_cancel' (mul_ne_zero hcg₁₁_ne hcg₂₂_ne) hnum_dvd
  have hf₁₁f₂₂_dvd : f₁₁ * f₂₂ ∣ P' * f₂₁ := by
    refine ⟨-C (σ lam) * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * cg₁₂, ?_⟩
    apply mul_left_cancel₀ (mul_ne_zero hcg₁₁_ne hcg₂₂_ne)
    calc
      (cg₁₁ * cg₂₂) * (P' * f₂₁) = P' * ((cg₁₁ * cg₂₂) * f₂₁) := by ring
      _ = P' * (-C (σ lam) * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * P' * cg₁₂) := by
        rw [hf₂₁_mul]
      _ = (cg₁₁ * f₁₁) * (cg₂₂ * f₂₂) *
          (-C (σ lam) * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * cg₁₂) := by
        rw [hf₁₁_mul, hf₂₂_mul]; ring
      _ = (cg₁₁ * cg₂₂) *
          (f₁₁ * f₂₂ * (-C (σ lam) * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * cg₁₂)) := by
        ring
  have hP'_ne : P' ≠ 0 := ne_zero_of_dvd_X_pow_sub_C dvd_rfl
  have hf₁₁_ne : f₁₁ ≠ 0 := right_ne_zero_of_mul (hf₁₁_mul.symm ▸ hP'_ne)
  have hf₂₂_ne : f₂₂ ≠ 0 := right_ne_zero_of_mul (hf₂₂_mul.symm ▸ hP'_ne)
  have hdeg_cg₁₁ : cg₁₁.natDegree = g₁₁.natDegree :=
    natDegree_conjReciprocal_of_dvd_X_pow_sub_C σ hlam hg₁₁_dvd
  have hdeg_cg₂₂ : cg₂₂.natDegree = g₂₂.natDegree :=
    natDegree_conjReciprocal_of_dvd_X_pow_sub_C σ hlam hg₂₂_dvd
  have hdeg_P' : P'.natDegree = m := by dsimp [P']; exact natDegree_X_pow_sub_C (σ lam)⁻¹
  have hdeg_f₁₁ : f₁₁.natDegree = m - g₁₁.natDegree := by
    have hsum := natDegree_mul hcg₁₁_ne hf₁₁_ne
    rw [hf₁₁_mul, hdeg_P', hdeg_cg₁₁] at hsum; omega
  have hdeg_f₂₂ : f₂₂.natDegree = m - g₂₂.natDegree := by
    have hsum := natDegree_mul hcg₂₂_ne hf₂₂_ne
    rw [hf₂₂_mul, hdeg_P', hdeg_cg₂₂] at hsum; omega
  have hg₁₁_le := h.natDegree_g₁₁_le
  have hg₂₂_le := h.natDegree_g₂₂_le
  have hg₁₂_le := h.natDegree_g₁₂_le
  have hdim_D : Module.finrank E D = g₁₁.natDegree + g₂₂.natDegree := by
    rw [finrank_codeOfLowerGenPair hf₁₁_dvd hf₂₂_dvd hf₁₁f₂₂_dvd, hdeg_f₁₁, hdeg_f₂₂]; omega
  have hdim_C : Module.finrank E code = 2 * m - g₁₁.natDegree - g₂₂.natDegree :=
    finrank_codeOfGenPair hg₁₁_dvd hg₂₂_dvd hcan_dvd
  have hdim_dual : Module.finrank E (hermitianDualQT2 σ m lam code) =
      g₁₁.natDegree + g₂₂.natDegree := by
    have hadd := finrank_add_finrank_hermitianDualQT2 hσ hlam code
    rw [hdim_C] at hadd; omega
  let q' := toCQuot m (σ lam)⁻¹
  have hf₁ : (q' f₁₁, (0 : CQuot E m (σ lam)⁻¹)) ∈ hermitianDualQT2 σ m lam code := by
    rw [mem_hermitianDualQT2_iff hσ hlam]
    rintro ⟨c₁, c₂⟩ hc
    obtain ⟨u, v, hc₁, hc₂⟩ := mem_codeOfGenPair_iff.mp hc
    dsimp only at hc₁ hc₂; subst hc₁ hc₂
    rw [hermitianInnerQT2_apply, hermitianInnerQuot_zero_right σ hσ, add_zero,
      hermitianInnerQuot_mul_map_polyCirc σ hσ hlam hg₁₁_le,
      map_polyCirc_eq_C_mul_X_pow_mul_conjReciprocal σ lam hg₁₁_le]
    have hzero : q' f₁₁ * q' (C (σ lam) * X ^ (m - g₁₁.natDegree) * cg₁₁) = 0 := by
      rw [← map_mul, show f₁₁ * (C (σ lam) * X ^ (m - g₁₁.natDegree) * cg₁₁) =
        C (σ lam) * X ^ (m - g₁₁.natDegree) * (cg₁₁ * f₁₁) by ring, hf₁₁_mul, map_mul,
        toConstacyclicQuot_X_pow_sub_C, mul_zero]
    rw [hzero]
    exact hermitianInnerQuot_zero_right σ hσ m lam _
  have hf₂ : (q' f₂₁, q' f₂₂) ∈ hermitianDualQT2 σ m lam code := by
    rw [mem_hermitianDualQT2_iff hσ hlam]
    rintro ⟨c₁, c₂⟩ hc
    obtain ⟨u, v, hc₁, hc₂⟩ := mem_codeOfGenPair_iff.mp hc
    dsimp only at hc₁ hc₂; subst hc₁ hc₂
    rw [hermitianInnerQT2_apply, hermitianInnerQuot_add_left σ hσ,
      hermitianInnerQuot_mul_map_polyCirc σ hσ hlam hg₁₁_le,
      hermitianInnerQuot_mul_map_polyCirc σ hσ hlam hg₁₂_le,
      hermitianInnerQuot_mul_map_polyCirc σ hσ hlam hg₂₂_le]
    have h₂ : q' f₂₂ * q' ((polyCirc m lam g₂₂).map σ) = 0 := by
      rw [map_polyCirc_eq_C_mul_X_pow_mul_conjReciprocal σ lam hg₂₂_le, ← map_mul,
        show f₂₂ * (C (σ lam) * X ^ (m - g₂₂.natDegree) * cg₂₂) =
          C (σ lam) * X ^ (m - g₂₂.natDegree) * (cg₂₂ * f₂₂) by ring,
        hf₂₂_mul, map_mul, toConstacyclicQuot_X_pow_sub_C, mul_zero]
    have h₁ : q' f₂₁ * q' ((polyCirc m lam g₁₁).map σ) +
        q' f₂₂ * q' ((polyCirc m lam g₁₂).map σ) = 0 := by
      rw [map_polyCirc_eq_C_mul_X_pow_mul_conjReciprocal σ lam hg₁₁_le,
        map_polyCirc_eq_C_mul_X_pow_mul_conjReciprocal σ lam hg₁₂_le,
        ← map_mul, ← map_mul, ← map_add, toConstacyclicQuot_eq_zero_iff]
      obtain ⟨k₂, hk₂⟩ := hcg₂₂_dvd
      have hexp : (m + g₁₁.natDegree - g₁₂.natDegree) + (m - g₁₁.natDegree) =
          m + (m - g₁₂.natDegree) := by omega
      refine ⟨k₂ * cg₁₂ * X ^ (m - g₁₂.natDegree) * (-C (σ lam) * C (σ lam)), ?_⟩
      apply mul_left_cancel₀ hcg₂₂_ne
      calc
        cg₂₂ * (f₂₁ * (C (σ lam) * X ^ (m - g₁₁.natDegree) * cg₁₁) +
            f₂₂ * (C (σ lam) * X ^ (m - g₁₂.natDegree) * cg₁₂))
            = ((cg₁₁ * cg₂₂) * f₂₁) * (C (σ lam) * X ^ (m - g₁₁.natDegree)) +
              (cg₂₂ * f₂₂) * (C (σ lam) * X ^ (m - g₁₂.natDegree) * cg₁₂) := by ring
        _ = (-C (σ lam) * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * P' * cg₁₂) *
              (C (σ lam) * X ^ (m - g₁₁.natDegree)) +
              P' * (C (σ lam) * X ^ (m - g₁₂.natDegree) * cg₁₂) := by rw [hf₂₁_mul, hf₂₂_mul]
        _ = P' * cg₁₂ * (X ^ (m + g₁₁.natDegree - g₁₂.natDegree) * X ^ (m - g₁₁.natDegree)) *
              (-C (σ lam) * C (σ lam)) +
              P' * cg₁₂ * X ^ (m - g₁₂.natDegree) * C (σ lam) := by ring
        _ = P' * cg₁₂ * X ^ (m - g₁₂.natDegree) *
              (-C (σ lam) * C (σ lam) * X ^ m + C (σ lam)) := by
          rw [← pow_add, hexp, pow_add]; ring
        _ = P' * cg₁₂ * X ^ (m - g₁₂.natDegree) * (-C (σ lam) * C (σ lam) * P') := by
          rw [C_mul_X_pow_sub_C_inv_eq hσlam m]
        _ = cg₂₂ * (P' * (k₂ * cg₁₂ * X ^ (m - g₁₂.natDegree) *
              (-C (σ lam) * C (σ lam)))) := by
          rw [hk₂]; ring
    rw [← add_assoc, ← hermitianInnerQuot_add_right σ hσ, h₁, h₂,
      hermitianInnerQuot_zero_right σ hσ, hermitianInnerQuot_zero_right σ hσ, add_zero]
  have hle : D ≤ hermitianDualQT2 σ m lam code := by
    rintro ⟨d₁, d₂⟩ hd
    obtain ⟨u, v, hd₁, hd₂⟩ := mem_codeOfLowerGenPair_iff.mp hd
    dsimp only at hd₁ hd₂
    have hdec : (d₁, d₂) = u • (q' f₁₁, (0 : CQuot E m (σ lam)⁻¹)) + v • (q' f₂₁, q' f₂₂) := by
      ext
      · change d₁ = u * q' f₁₁ + v * q' f₂₁; exact hd₁.symm
      · change d₂ = u * 0 + v * q' f₂₂; rw [mul_zero, zero_add]; exact hd₂.symm
    rw [hdec]
    exact Submodule.add_mem _ (Submodule.smul_mem _ u hf₁) (Submodule.smul_mem _ v hf₂)
  have heq_res : D.restrictScalars E = (hermitianDualQT2 σ m lam code).restrictScalars E :=
    Submodule.eq_of_le_of_finrank_eq hle (hdim_D.trans hdim_dual.symm)
  have hmem : ∀ x, x ∈ D ↔ x ∈ hermitianDualQT2 σ m lam code := fun x ↦
    Set.ext_iff.mp (congrArg SetLike.coe heq_res) x
  exact (Submodule.ext hmem).symm

/-- Finite-field Frobenius specialization over `𝔽_{q^2}` (`q = p ^ n`), where conjugation is
`σ := iterateFrobenius E p n` (`x ↦ x ^ (p ^ n)`) and `(σ lam)⁻¹ = (lam ^ q)⁻¹`. -/
theorem hermitianDualQT2_codeOfGenPair_iterateFrobenius {E : Type*} [Field E] [Finite E]
    {p : ℕ} (n : ℕ) [Fact p.Prime] [CharP E p] (hcard : Nat.card E = (p ^ n) ^ 2)
    {m : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0) {g₁₁ g₁₂ g₂₂ : E[X]}
    (h : IsCanonicalGenPair m lam g₁₁ g₁₂ g₂₂) :
    let σ : E →+* E := iterateFrobenius E p n
    let f₁₁ : E[X] := (X ^ m - C (σ lam)⁻¹) / conjReciprocal σ g₁₁
    let f₂₂ : E[X] := (X ^ m - C (σ lam)⁻¹) / conjReciprocal σ g₂₂
    let f₂₁ : E[X] :=
      (-C (σ lam) * X ^ (m + g₁₁.natDegree - g₁₂.natDegree) *
        (X ^ m - C (σ lam)⁻¹) * conjReciprocal σ g₁₂) /
        (conjReciprocal σ g₁₁ * conjReciprocal σ g₂₂)
    (∀ x : E, σ x = x ^ (p ^ n)) ∧
      (σ lam)⁻¹ = (lam ^ (p ^ n))⁻¹ ∧
      hermitianDualQT2 σ m lam (codeOfGenPair m lam g₁₁ g₁₂ g₂₂) =
        codeOfLowerGenPair m (σ lam)⁻¹ f₁₁ f₂₁ f₂₂ := by
  let _ := Fintype.ofFinite E
  let σ : E →+* E := iterateFrobenius E p n
  have hpow : ∀ x : E, σ x = x ^ (p ^ n) := fun x ↦ by rw [iterateFrobenius_def]
  have hσ : Function.Involutive σ := fun x ↦ by
    rw [hpow, hpow, ← pow_mul, ← sq, ← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card]
  exact ⟨hpow, congrArg Inv.inv (hpow lam), hermitianDualQT2_codeOfGenPair hσ hlam h⟩

/-! #### Theorem 6.5: Hermitian dual of one-generator codes -/

/-- Explicit two-generator form for the Hermitian dual of a one-generator index-`2`
`lam`-quasi-twisted code `codeOfSingleGen m lam g₁₁ g₁₂` with `g₁₁ ∣ X ^ m - C lam` and
`g₁₂.natDegree ≤ m` (without requiring `(m : E) ≠ 0`). -/
theorem hermitianDualQT2_codeOfSingleGen {E : Type*} [Field E] [DecidableEq E] {σ : E →+* E}
    (hσ : Function.Involutive σ) {m : ℕ} [NeZero m] {lam : E} (hlam : lam ≠ 0)
    {g₁₁ g₁₂ : E[X]} (hg₁₁ : g₁₁ ∣ X ^ m - C lam) (hg₁₂ : g₁₂.natDegree ≤ m) :
    let g := EuclideanDomain.gcd g₁₁ g₁₂
    let g₁₁' := g₁₁ / g
    let g₁₂' := g₁₂ / g
    hermitianDualQT2 σ m lam (codeOfSingleGen m lam g₁₁ g₁₂) =
      codeOfLowerGenPair m (σ lam)⁻¹
        ((X ^ m - C (σ lam)⁻¹) / conjReciprocal σ g₁₁)
        (-C (σ lam) * X ^ (m + g₁₁'.natDegree - g₁₂'.natDegree) * conjReciprocal σ g₁₂')
        (conjReciprocal σ g₁₁') := by
  dsimp only
  let g := EuclideanDomain.gcd g₁₁ g₁₂
  let g₁₁' := g₁₁ / g
  let g₁₂' := g₁₂ / g
  let P' : E[X] := X ^ m - C (σ lam)⁻¹
  let f₁₁ := P' / conjReciprocal σ g₁₁
  let f₂₁ := -C (σ lam) * X ^ (m + g₁₁'.natDegree - g₁₂'.natDegree) * conjReciprocal σ g₁₂'
  let f₂₂ := conjReciprocal σ g₁₁'
  let code := codeOfSingleGen m lam g₁₁ g₁₂
  let D := codeOfLowerGenPair m (σ lam)⁻¹ f₁₁ f₂₁ f₂₂
  have hσlam : σ lam ≠ 0 := (map_ne_zero σ).mpr hlam
  have hg_dvd₁ : g ∣ g₁₁ := EuclideanDomain.gcd_dvd_left g₁₁ g₁₂
  have hg_dvd₂ : g ∣ g₁₂ := EuclideanDomain.gcd_dvd_right g₁₁ g₁₂
  have hg_dvd_P : g ∣ X ^ m - C lam := dvd_trans hg_dvd₁ hg₁₁
  have hg_ne : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hg_dvd_P
  have hg₁₁_mul : g * g₁₁' = g₁₁ := EuclideanDomain.mul_div_cancel' hg_ne hg_dvd₁
  have hg₁₂_mul : g * g₁₂' = g₁₂ := EuclideanDomain.mul_div_cancel' hg_ne hg_dvd₂
  have hg₁₁'_dvd : g₁₁' ∣ X ^ m - C lam :=
    dvd_trans ⟨g, by rw [← hg₁₁_mul, mul_comm]⟩ hg₁₁
  have hg₁₁'_ne : g₁₁' ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hg₁₁'_dvd
  have hg₁₁'_deg : g₁₁'.natDegree ≤ m := natDegree_le_of_dvd_X_pow_sub_C hg₁₁'_dvd
  have hg₁₂'_deg : g₁₂'.natDegree ≤ m := by
    by_cases hg₁₂_zero : g₁₂ = 0
    · rw [show g₁₂' = 0 from by simp [g₁₂', hg₁₂_zero], natDegree_zero]; exact Nat.zero_le m
    · have hg₁₂'_ne : g₁₂' ≠ 0 := right_ne_zero_of_mul (hg₁₂_mul.symm ▸ hg₁₂_zero)
      have hdeg := natDegree_mul hg_ne hg₁₂'_ne
      rw [hg₁₂_mul] at hdeg; omega
  have hcg₁₁_dvd : conjReciprocal σ g₁₁ ∣ P' := conjReciprocal_dvd_X_pow_sub_C σ hlam hg₁₁
  have hcg₁₁_ne : conjReciprocal σ g₁₁ ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hcg₁₁_dvd
  have hf₁₁_mul : conjReciprocal σ g₁₁ * f₁₁ = P' :=
    EuclideanDomain.mul_div_cancel' hcg₁₁_ne hcg₁₁_dvd
  have hf₁₁_dvd : f₁₁ ∣ P' := ⟨conjReciprocal σ g₁₁, by rw [mul_comm, hf₁₁_mul]⟩
  have hf₂₂_dvd : f₂₂ ∣ P' := conjReciprocal_dvd_X_pow_sub_C σ hlam hg₁₁'_dvd
  have hcg_mul : conjReciprocal σ g₁₁ = conjReciprocal σ g * f₂₂ := by
    rw [← hg₁₁_mul, conjReciprocal_mul]
  have hf₁₁f₂₂_dvd : f₁₁ * f₂₂ ∣ P' * f₂₁ :=
    dvd_mul_of_dvd_left ⟨conjReciprocal σ g, by rw [← hf₁₁_mul, hcg_mul]; ring⟩ f₂₁
  have hP'_ne : P' ≠ 0 := ne_zero_of_dvd_X_pow_sub_C dvd_rfl
  have hf₁₁_ne : f₁₁ ≠ 0 := right_ne_zero_of_mul (hf₁₁_mul.symm ▸ hP'_ne)
  have hdeg_P' : P'.natDegree = m := by dsimp [P']; exact natDegree_X_pow_sub_C (σ lam)⁻¹
  have hdeg_cg₁₁ : (conjReciprocal σ g₁₁).natDegree = g₁₁.natDegree :=
    natDegree_conjReciprocal_of_dvd_X_pow_sub_C σ hlam hg₁₁
  have hdeg_f₁₁ : f₁₁.natDegree = m - g₁₁.natDegree := by
    have hsum := natDegree_mul hcg₁₁_ne hf₁₁_ne
    rw [hf₁₁_mul, hdeg_P', hdeg_cg₁₁] at hsum; omega
  have hdeg_f₂₂ : f₂₂.natDegree = g₁₁'.natDegree :=
    natDegree_conjReciprocal_of_dvd_X_pow_sub_C σ hlam hg₁₁'_dvd
  have hdeg_g₁₁ : g.natDegree + g₁₁'.natDegree = g₁₁.natDegree := by
    rw [← natDegree_mul hg_ne hg₁₁'_ne, hg₁₁_mul]
  have hdeg_g₁₁_le : g₁₁.natDegree ≤ m := natDegree_le_of_dvd_X_pow_sub_C hg₁₁
  have hdeg_g_le : g.natDegree ≤ m := natDegree_le_of_dvd_X_pow_sub_C hg_dvd_P
  have hdim_D : Module.finrank E D = m + g.natDegree := by
    rw [finrank_codeOfLowerGenPair hf₁₁_dvd hf₂₂_dvd hf₁₁f₂₂_dvd, hdeg_f₁₁, hdeg_f₂₂]; omega
  have hdim_C : Module.finrank E code = m - g.natDegree := finrank_codeOfSingleGen hg₁₁
  have hdim_dual : Module.finrank E (hermitianDualQT2 σ m lam code) = m + g.natDegree := by
    have hadd := finrank_add_finrank_hermitianDualQT2 hσ hlam code
    rw [hdim_C] at hadd; omega
  let q := toCQuot m lam
  let q' := toCQuot m (σ lam)⁻¹
  have hf₁ : (q' f₁₁, (0 : CQuot E m (σ lam)⁻¹)) ∈ hermitianDualQT2 σ m lam code := by
    rw [mem_hermitianDualQT2_iff hσ hlam]
    rintro ⟨c₁, c₂⟩ hc
    obtain ⟨u, hc₁, hc₂⟩ := mem_codeOfSingleGen_iff.mp hc
    dsimp only at hc₁ hc₂; subst hc₁ hc₂
    have hg₁₁_deg : g₁₁.natDegree ≤ m := natDegree_le_of_dvd_X_pow_sub_C hg₁₁
    rw [hermitianInnerQT2_apply, hermitianInnerQuot_zero_right σ hσ, add_zero,
      hermitianInnerQuot_mul_map_polyCirc σ hσ hlam hg₁₁_deg,
      map_polyCirc_eq_C_mul_X_pow_mul_conjReciprocal σ lam hg₁₁_deg]
    have hzero :
        q' f₁₁ * q' (C (σ lam) * X ^ (m - g₁₁.natDegree) * conjReciprocal σ g₁₁) = 0 := by
      rw [← map_mul, show f₁₁ * (C (σ lam) * X ^ (m - g₁₁.natDegree) * conjReciprocal σ g₁₁) =
        C (σ lam) * X ^ (m - g₁₁.natDegree) * (conjReciprocal σ g₁₁ * f₁₁) by ring,
        hf₁₁_mul, map_mul, toConstacyclicQuot_X_pow_sub_C, mul_zero]
    rw [hzero]
    exact hermitianInnerQuot_zero_right σ hσ m lam _
  have hf₂ : (q' f₂₁, q' f₂₂) ∈ hermitianDualQT2 σ m lam code := by
    rw [mem_hermitianDualQT2_iff hσ hlam]
    rintro ⟨c₁, c₂⟩ hc
    obtain ⟨u, hc₁, hc₂⟩ := mem_codeOfSingleGen_iff.mp hc
    dsimp only at hc₁ hc₂; subst hc₁ hc₂
    have hc₁' : u * q g₁₁ = (u * q g) * q g₁₁' := by
      rw [← hg₁₁_mul, map_mul, mul_assoc]
    have hc₂' : u * q g₁₂ = (u * q g) * q g₁₂' := by
      rw [← hg₁₂_mul, map_mul, mul_assoc]
    rw [hermitianInnerQT2_apply, hc₁', hc₂',
      hermitianInnerQuot_mul_map_polyCirc σ hσ hlam hg₁₁'_deg,
      hermitianInnerQuot_mul_map_polyCirc σ hσ hlam hg₁₂'_deg,
      ← hermitianInnerQuot_add_right σ hσ]
    have hzero : q' f₂₁ * q' ((polyCirc m lam g₁₁').map σ) +
        q' f₂₂ * q' ((polyCirc m lam g₁₂').map σ) = 0 := by
      rw [map_polyCirc_eq_C_mul_X_pow_mul_conjReciprocal σ lam hg₁₁'_deg,
        map_polyCirc_eq_C_mul_X_pow_mul_conjReciprocal σ lam hg₁₂'_deg,
        ← map_mul, ← map_mul, ← map_add, toConstacyclicQuot_eq_zero_iff]
      have hexp : (m + g₁₁'.natDegree - g₁₂'.natDegree) + (m - g₁₁'.natDegree) =
          m + (m - g₁₂'.natDegree) := by omega
      refine ⟨f₂₂ * conjReciprocal σ g₁₂' * X ^ (m - g₁₂'.natDegree) *
        (-C (σ lam) * C (σ lam)), ?_⟩
      calc
        f₂₁ * (C (σ lam) * X ^ (m - g₁₁'.natDegree) * conjReciprocal σ g₁₁') +
            f₂₂ * (C (σ lam) * X ^ (m - g₁₂'.natDegree) * conjReciprocal σ g₁₂')
            = f₂₂ * conjReciprocal σ g₁₂' *
                (X ^ (m + g₁₁'.natDegree - g₁₂'.natDegree) * X ^ (m - g₁₁'.natDegree)) *
                (-C (σ lam) * C (σ lam)) +
              f₂₂ * conjReciprocal σ g₁₂' * X ^ (m - g₁₂'.natDegree) * C (σ lam) := by
          dsimp [f₂₁, f₂₂]; ring
        _ = f₂₂ * conjReciprocal σ g₁₂' * X ^ (m - g₁₂'.natDegree) *
              (-C (σ lam) * C (σ lam) * X ^ m + C (σ lam)) := by
          rw [← pow_add, hexp, pow_add]; ring
        _ = P' * (f₂₂ * conjReciprocal σ g₁₂' * X ^ (m - g₁₂'.natDegree) *
              (-C (σ lam) * C (σ lam))) := by
          rw [C_mul_X_pow_sub_C_inv_eq hσlam m]; ring
    rw [hzero]
    exact hermitianInnerQuot_zero_right σ hσ m lam _
  have hle : D ≤ hermitianDualQT2 σ m lam code := by
    rintro ⟨d₁, d₂⟩ hd
    obtain ⟨u, v, hd₁, hd₂⟩ := mem_codeOfLowerGenPair_iff.mp hd
    dsimp only at hd₁ hd₂
    have hdec : (d₁, d₂) = u • (q' f₁₁, (0 : CQuot E m (σ lam)⁻¹)) + v • (q' f₂₁, q' f₂₂) := by
      ext
      · change d₁ = u * q' f₁₁ + v * q' f₂₁; exact hd₁.symm
      · change d₂ = u * 0 + v * q' f₂₂; rw [mul_zero, zero_add]; exact hd₂.symm
    rw [hdec]
    exact Submodule.add_mem _ (Submodule.smul_mem _ u hf₁) (Submodule.smul_mem _ v hf₂)
  have heq_res : D.restrictScalars E = (hermitianDualQT2 σ m lam code).restrictScalars E :=
    Submodule.eq_of_le_of_finrank_eq hle (hdim_D.trans hdim_dual.symm)
  have hmem : ∀ x, x ∈ D ↔ x ∈ hermitianDualQT2 σ m lam code := fun x ↦
    Set.ext_iff.mp (congrArg SetLike.coe heq_res) x
  exact (Submodule.ext hmem).symm

/-! #### Example 6.6: `[22, 16]` Hermitian-dual pair over `𝔽_4` -/

section Example6_6

private lemma example_6_6_poly_char2_root {E : Type*} [Field E] [CharP E 2] {w : E}
    (hw : w ^ 2 + w + 1 = 0) :
    (2 : E[X]) = 0 ∧ (C w : E[X]) ^ 2 + C w + 1 = 0 := by
  have h2 : (2 : E[X]) = 0 := by
    rw [← map_ofNat (C : E →+* E[X]) 2, CharTwo.two_eq_zero, map_zero]
  have hw_poly : (C w : E[X]) ^ 2 + C w + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg C hw
  exact ⟨h2, hw_poly⟩

private lemma example_6_6_w_ne_zero {E : Type*} [Field E] {w : E} (hw : w ^ 2 + w + 1 = 0) :
    w ≠ 0 := by
  rintro rfl
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hw
  exact one_ne_zero hw

/-- In a field `E` with `w ^ 2 + w + 1 = 0` and `σ w = w ^ 2`, `(σ w)⁻¹ = w`. -/
theorem example_6_6_inv_conj_w {E : Type*} [Field E] {σ : E →+* E} {w : E}
    (hw : w ^ 2 + w + 1 = 0) (hσw : σ w = w ^ 2) : (σ w)⁻¹ = w := by
  have hw3 : w ^ 3 = 1 := by
    rw [← sub_eq_zero]
    calc w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
      _ = 0 := by rw [hw, mul_zero]
  rw [hσw]
  exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ, hw3])

private lemma example_6_6_natDegree_g₁₁ {E : Type*} [Field E] (w : E) :
    (X + C (w ^ 2) : E[X]).natDegree = 1 :=
  natDegree_X_add_C (w ^ 2)

private lemma example_6_6_natDegree_g₁₂ {E : Type*} [Field E] (w : E) :
    (X ^ 2 + X + C (w ^ 2) : E[X]).natDegree = 2 := by
  rw [add_assoc]
  have hlt : (X + C (w ^ 2) : E[X]).degree < (X ^ 2 : E[X]).degree := by
    rw [degree_X_add_C, degree_X_pow]; exact by decide
  rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

private lemma example_6_6_natDegree_g₂₂ {E : Type*} [Field E] (w : E) :
    (X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w : E[X]).natDegree = 5 := by
  rw [show X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w =
    X ^ 5 + (C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w) by ring]
  have hlt : (C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w : E[X]).degree <
      (X ^ 5 : E[X]).degree := by
    rw [degree_X_pow]
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_le_of_lt (degree_add_le _ _)
        (max_lt ((degree_C_mul_X_pow_le 4 w).trans_lt (by decide))
          ((degree_C_mul_X_pow_le 3 w).trans_lt (by decide))))
        ((degree_X_pow 2).trans_lt (by decide))))
      (degree_X.trans_lt (by decide)))) (degree_C_le.trans_lt (by decide)))
  rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]

private lemma example_6_6_degree_g₁₂_lt_g₂₂ {E : Type*} [Field E] (w : E) :
    (X ^ 2 + X + C (w ^ 2) : E[X]).degree <
      (X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w : E[X]).degree := by
  have h₁₂ : (X ^ 2 + X + C (w ^ 2) : E[X]) ≠ 0 := by
    intro h0
    have hd := congrArg natDegree h0
    rw [example_6_6_natDegree_g₁₂, natDegree_zero] at hd
    exact Nat.succ_ne_zero 1 hd
  have h₂₂ : (X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w : E[X]) ≠ 0 := by
    intro h0
    have hd := congrArg natDegree h0
    rw [example_6_6_natDegree_g₂₂, natDegree_zero] at hd
    exact Nat.succ_ne_zero 4 hd
  rw [degree_eq_natDegree h₁₂, degree_eq_natDegree h₂₂, example_6_6_natDegree_g₁₂,
    example_6_6_natDegree_g₂₂]
  exact by decide

/-- Over any field `E` of characteristic `2` with `w ^ 2 + w + 1 = 0`, `X ^ 11 - C w` factors into
three explicit polynomials over `E`. -/
theorem example_6_6_X_pow_eleven_sub {E : Type*} [Field E] [CharP E 2] {w : E}
    (hw : w ^ 2 + w + 1 = 0) :
    X ^ 11 - C w =
      (X + C (w ^ 2)) * (X ^ 5 + X ^ 4 + C w * X ^ 3 + X ^ 2 + C w * X + C w) *
        (X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w) := by
  obtain ⟨h2, hw_poly⟩ := example_6_6_poly_char2_root hw
  let t : E[X] := C w
  let A : E[X] := t + X ^ 2 + 2 * t * X ^ 3 + X ^ 5 + t * X ^ 6 + 2 * X ^ 8 + t * X ^ 9
  let B : E[X] := -t + t ^ 2 + t ^ 2 * X - 2 * X ^ 2 + 3 * t * X ^ 2 - t * X ^ 3 +
    2 * t ^ 2 * X ^ 3 + X ^ 4 + 2 * t ^ 2 * X ^ 4 - X ^ 5 + 3 * t * X ^ 5 + t ^ 2 * X ^ 5 +
    X ^ 6 + t * X ^ 6 + t ^ 2 * X ^ 6 + 2 * X ^ 7 + t ^ 2 * X ^ 7 - 2 * X ^ 8 +
    3 * t * X ^ 8 + t * X ^ 9 + X ^ 10
  rw [show (C (w ^ 2) : E[X]) = t ^ 2 from map_pow C w 2]
  calc
    X ^ 11 - t =
        (X + t ^ 2) * (X ^ 5 + X ^ 4 + t * X ^ 3 + X ^ 2 + t * X + t) *
          (X ^ 5 + t * X ^ 4 + t * X ^ 3 + X ^ 2 + X + t) -
          (2 : E[X]) * A - (t ^ 2 + t + 1) * B := by dsimp [t, A, B]; ring
    _ = (X + t ^ 2) * (X ^ 5 + X ^ 4 + t * X ^ 3 + X ^ 2 + t * X + t) *
          (X ^ 5 + t * X ^ 4 + t * X ^ 3 + X ^ 2 + X + t) := by
      rw [h2, hw_poly]; ring

/-- Over any field `E` of characteristic `2` with `w ^ 2 + w + 1 = 0`, the explicit generator pair
`(g₁₁, g₁₂, g₂₂)` satisfies `IsCanonicalGenPair 11 w g₁₁ g₁₂ g₂₂`. -/
theorem example_6_6_isCanonicalGenPair {E : Type*} [Field E] [CharP E 2] {w : E}
    (hw : w ^ 2 + w + 1 = 0) :
    let g₁₁ : E[X] := X + C (w ^ 2)
    let g₁₂ : E[X] := X ^ 2 + X + C (w ^ 2)
    let g₂₂ : E[X] := X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w
    IsCanonicalGenPair 11 w g₁₁ g₁₂ g₂₂ := by
  dsimp only
  set g₁₁ : E[X] := X + C (w ^ 2)
  set g₁₂ : E[X] := X ^ 2 + X + C (w ^ 2)
  set g₂₂ : E[X] := X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w
  set p₂ : E[X] := X ^ 5 + X ^ 4 + C w * X ^ 3 + X ^ 2 + C w * X + C w
  have hfact : X ^ 11 - C w = g₁₁ * p₂ * g₂₂ := example_6_6_X_pow_eleven_sub hw
  rw [isCanonicalGenPair_iff]
  refine ⟨⟨p₂ * g₂₂, by rw [hfact]; ring⟩, ⟨g₁₁ * p₂, by rw [hfact]; ring⟩,
    example_6_6_degree_g₁₂_lt_g₂₂ w, ⟨p₂ * g₁₂, by rw [hfact]; ring⟩⟩

private lemma example_6_6_eq_of_poly_mod {E : Type*} [Field E] [CharP E 2] {w : E}
    (hw : w ^ 2 + w + 1 = 0) {p q A B : E[X]}
    (h : p = q + (2 : E[X]) * A + (C w ^ 2 + C w + 1) * B) : p = q := by
  obtain ⟨h2, hw_poly⟩ := example_6_6_poly_char2_root hw
  rw [h, h2, hw_poly, zero_mul, zero_mul, add_zero, add_zero]

private lemma example_6_6_reflect_X {E : Type*} [Semiring E] (N : ℕ) :
    reflect N (X : E[X]) = X ^ revAt N 1 := by
  simpa using reflect_monomial N 1 (R := E)

/-- Over any field `E` of characteristic `2` with involutive `σ : E →+* E`, `w ^ 2 + w + 1 = 0`,
and `σ w = w ^ 2`, the Hermitian dual of the length-`22`, dimension-`16` `w`-quasi-twisted code has
reduced generators `(f₁₁, 0)` and `(f₂₁_red, f₂₂)`. -/
theorem example_6_6_hermitianDualQT2 {E : Type*} [Field E] [CharP E 2] {σ : E →+* E}
    (hσ : Function.Involutive σ) {w : E} (hw : w ^ 2 + w + 1 = 0) (hσw : σ w = w ^ 2) :
    let g₁₁ : E[X] := X + C (w ^ 2)
    let g₁₂ : E[X] := X ^ 2 + X + C (w ^ 2)
    let g₂₂ : E[X] := X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w
    let f₁₁_exp : E[X] := C (w ^ 2) * X ^ 10 + C w * X ^ 9 + X ^ 8 + C (w ^ 2) * X ^ 7 +
      C w * X ^ 6 + X ^ 5 + C (w ^ 2) * X ^ 4 + C w * X ^ 3 + X ^ 2 + C (w ^ 2) * X + C w
    let f₂₁_red : E[X] := C (w ^ 2) * X ^ 9 + C w * X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
      C w * X ^ 4 + C w * X ^ 3 + C w * X ^ 2 + X + C (w ^ 2)
    let f₂₂_exp : E[X] := C w * X ^ 6 + C (w ^ 2) * X ^ 5 + C w * X ^ 4 + C w * X ^ 2 + X + C w
    hermitianDualQT2 σ 11 w (codeOfGenPair 11 w g₁₁ g₁₂ g₂₂) =
      codeOfLowerGenPair 11 (σ w)⁻¹ f₁₁_exp f₂₁_red f₂₂_exp := by
  dsimp only
  set g₁₁ : E[X] := X + C (w ^ 2)
  set g₁₂ : E[X] := X ^ 2 + X + C (w ^ 2)
  set g₂₂ : E[X] := X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w
  set f₁₁_exp : E[X] := C (w ^ 2) * X ^ 10 + C w * X ^ 9 + X ^ 8 + C (w ^ 2) * X ^ 7 +
    C w * X ^ 6 + X ^ 5 + C (w ^ 2) * X ^ 4 + C w * X ^ 3 + X ^ 2 + C (w ^ 2) * X + C w
  set f₂₁_exp : E[X] := X ^ 17 + C w * X ^ 16 + C w * X ^ 15 + C (w ^ 2) * X ^ 14 + X ^ 10
  set f₂₁_red : E[X] := C (w ^ 2) * X ^ 9 + C w * X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
    C w * X ^ 4 + C w * X ^ 3 + C w * X ^ 2 + X + C (w ^ 2)
  set f₂₂_exp : E[X] := C w * X ^ 6 + C (w ^ 2) * X ^ 5 + C w * X ^ 4 + C w * X ^ 2 + X + C w
  have hw_ne : w ≠ 0 := example_6_6_w_ne_zero hw
  have hinv : (σ w)⁻¹ = w := example_6_6_inv_conj_w hw hσw
  have hσw2 : σ (w ^ 2) = w := by rw [← hσw, hσ w]
  have hcan := example_6_6_isCanonicalGenPair hw
  obtain ⟨hcan₁, hcan₂, _, _⟩ := isCanonicalGenPair_iff.mp hcan
  have hthm := hermitianDualQT2_codeOfGenPair hσ hw_ne hcan
  dsimp only at hthm
  rw [hthm, hinv]
  have hmap₁ : g₁₁.map σ = X + C w := by
    simp only [g₁₁, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, hσw2]
  have hmap₂ : g₁₂.map σ = X ^ 2 + X + C w := by
    simp only [g₁₂, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, hσw2]
  have hmap₃ : g₂₂.map σ =
      X ^ 5 + C (w ^ 2) * X ^ 4 + C (w ^ 2) * X ^ 3 + X ^ 2 + X + C (w ^ 2) := by
    simp only [g₂₂, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, hσw]
  have hcg₁₁ : conjReciprocal σ g₁₁ = C w * X + 1 := by
    rw [conjReciprocal_def, Polynomial.reverse, hmap₁, natDegree_X_add_C, reflect_add,
      reflect_one_X, reflect_C, pow_one]
    ring
  have hcg₁₂ : conjReciprocal σ g₁₂ = C w * X ^ 2 + X + 1 := by
    have hdeg : (g₁₂.map σ).natDegree = 2 := by
      rw [natDegree_map]; exact example_6_6_natDegree_g₁₂ w
    rw [conjReciprocal_def, Polynomial.reverse, hdeg, hmap₂, reflect_add, reflect_add,
      reflect_C]
    simp only [reflect_monomial, example_6_6_reflect_X, revAt_le (by decide : 2 ≤ 2),
      revAt_le (by decide : 1 ≤ 2), Nat.sub_self, pow_zero]
    ring
  have hcg₂₂ : conjReciprocal σ g₂₂ =
      C (w ^ 2) * X ^ 5 + X ^ 4 + X ^ 3 + C (w ^ 2) * X ^ 2 + C (w ^ 2) * X + 1 := by
    have hdeg : (g₂₂.map σ).natDegree = 5 := by
      rw [natDegree_map]; exact example_6_6_natDegree_g₂₂ w
    rw [conjReciprocal_def, Polynomial.reverse, hdeg, hmap₃]
    simp only [reflect_add, reflect_C_mul_X_pow, reflect_monomial, example_6_6_reflect_X,
      reflect_C, revAt_le (by decide : 5 ≤ 5), revAt_le (by decide : 4 ≤ 5),
      revAt_le (by decide : 3 ≤ 5), revAt_le (by decide : 2 ≤ 5),
      revAt_le (by decide : 1 ≤ 5), Nat.sub_self, pow_zero]
    ring
  let t : E[X] := C w
  have hcw2 : (C (w ^ 2) : E[X]) = t ^ 2 := map_pow C w 2
  have hcg₁₁_dvd : conjReciprocal σ g₁₁ ∣ X ^ 11 - C w := by
    simpa only [hinv] using conjReciprocal_dvd_X_pow_sub_C σ hw_ne hcan₁
  have hcg₂₂_dvd : conjReciprocal σ g₂₂ ∣ X ^ 11 - C w := by
    simpa only [hinv] using conjReciprocal_dvd_X_pow_sub_C σ hw_ne hcan₂
  have hcg₁₁_ne : conjReciprocal σ g₁₁ ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hcg₁₁_dvd
  have hcg₂₂_ne : conjReciprocal σ g₂₂ ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hcg₂₂_dvd
  have hf₁₁_mul : f₁₁_exp * conjReciprocal σ g₁₁ = X ^ 11 - C w := by
    let A₂ : E[X] := t - X - t * X + X ^ 2 + t * X ^ 3 - X ^ 4 - t * X ^ 4 + X ^ 5 +
      t * X ^ 6 - X ^ 7 - t * X ^ 7 + X ^ 8 + t * X ^ 9 - X ^ 10 - t * X ^ 10
    let B₂ : E[X] := 2 * X - X ^ 2 + t * X ^ 2 + 2 * X ^ 4 - X ^ 5 + t * X ^ 5 + 2 * X ^ 7 -
      X ^ 8 + t * X ^ 8 + 2 * X ^ 10 - X ^ 11 + t * X ^ 11
    rw [hcg₁₁]; dsimp [f₁₁_exp]; simp only [hcw2]
    exact example_6_6_eq_of_poly_mod hw (A := A₂) (B := B₂) (by dsimp [t, A₂, B₂]; ring)
  have hf₂₂_mul : f₂₂_exp * conjReciprocal σ g₂₂ = X ^ 11 - C w := by
    let A₃ : E[X] := t + X + X ^ 4 + t * X ^ 4 + X ^ 5 + t * X ^ 6 + X ^ 7 +
      t * X ^ 7 + t * X ^ 10
    let B₃ : E[X] := -X + t * X + t * X ^ 2 + t * X ^ 3 - X ^ 4 + t * X ^ 4 - X ^ 5 +
      2 * t * X ^ 5 + t ^ 2 * X ^ 6 - 2 * X ^ 7 + t * X ^ 7 + t ^ 2 * X ^ 7 + t * X ^ 8 +
      t * X ^ 9 - t * X ^ 10 + t ^ 2 * X ^ 10 - X ^ 11 + t * X ^ 11
    rw [hcg₂₂]; dsimp [f₂₂_exp]; simp only [hcw2]
    exact example_6_6_eq_of_poly_mod hw (A := A₃) (B := B₃) (by dsimp [t, A₃, B₃]; ring)
  have hf₂₁_mul : f₂₁_exp * (conjReciprocal σ g₁₁ * conjReciprocal σ g₂₂) =
      -C (σ w) * X ^ (11 + g₁₁.natDegree - g₁₂.natDegree) * (X ^ 11 - C w) *
        conjReciprocal σ g₁₂ := by
    rw [example_6_6_natDegree_g₁₁, example_6_6_natDegree_g₁₂,
      show 11 + 1 - 2 = 10 from rfl, hσw, hcg₁₁, hcg₁₂, hcg₂₂]
    dsimp [f₂₁_exp]; simp only [hcw2]
    let A₄ : E[X] := -X ^ 11 - t * X ^ 12 + X ^ 13 + t * X ^ 15 - t * X ^ 17 + t * X ^ 18 +
      t * X ^ 19 - t * X ^ 20 - X ^ 22 + X ^ 23
    let B₄ : E[X] := X ^ 10 - t * X ^ 10 + 2 * X ^ 11 - t * X ^ 11 + 2 * t * X ^ 12 -
      t ^ 2 * X ^ 12 - X ^ 13 + t * X ^ 13 + X ^ 14 + t ^ 2 * X ^ 15 + t * X ^ 16 +
      t ^ 3 * X ^ 16 + X ^ 17 + t * X ^ 17 + t ^ 3 * X ^ 17 + 2 * t ^ 2 * X ^ 18 +
      2 * t ^ 2 * X ^ 19 + X ^ 20 + 2 * t * X ^ 20 - t ^ 2 * X ^ 20 + t ^ 3 * X ^ 20 +
      X ^ 21 + t ^ 2 * X ^ 21 + 2 * X ^ 22 - t * X ^ 22 + t ^ 2 * X ^ 22 - 2 * X ^ 23 +
      2 * t * X ^ 23
    exact example_6_6_eq_of_poly_mod hw (A := A₄) (B := B₄) (by dsimp [t, A₄, B₄]; ring)
  have hf₁₁_eq : (X ^ 11 - C w) / conjReciprocal σ g₁₁ = f₁₁_exp :=
    (EuclideanDomain.eq_div_of_mul_eq_left hcg₁₁_ne hf₁₁_mul).symm
  have hf₂₂_eq : (X ^ 11 - C w) / conjReciprocal σ g₂₂ = f₂₂_exp :=
    (EuclideanDomain.eq_div_of_mul_eq_left hcg₂₂_ne hf₂₂_mul).symm
  have hf₂₁_eq : (-C (σ w) * X ^ (11 + g₁₁.natDegree - g₁₂.natDegree) * (X ^ 11 - C w) *
      conjReciprocal σ g₁₂) / (conjReciprocal σ g₁₁ * conjReciprocal σ g₂₂) = f₂₁_exp :=
    (EuclideanDomain.eq_div_of_mul_eq_left (mul_ne_zero hcg₁₁_ne hcg₂₂_ne) hf₂₁_mul).symm
  rw [hf₁₁_eq, hf₂₂_eq, hf₂₁_eq]
  let q_red : E[X] :=
    C w * X ^ 7 + C w * X ^ 6 + X ^ 5 + C (w ^ 2) * X ^ 4 + C (w ^ 2) * X ^ 3 + C w
  have hf₂₁_cong : f₂₁_exp = f₁₁_exp * q_red + f₂₁_red := by
    let A₅ : E[X] := 1 + t - X - t * X ^ 2 - X ^ 4 - t * X ^ 4 - t * X ^ 5 + X ^ 6 +
      2 * t * X ^ 6 - 2 * X ^ 7 - 2 * t * X ^ 8 + 2 * X ^ 9 + 2 * t * X ^ 9 - X ^ 10 -
      t * X ^ 11 + X ^ 12 + t * X ^ 12 - X ^ 13 - X ^ 14 - 2 * t * X ^ 14 + X ^ 15 +
      t * X ^ 15 + t * X ^ 16
    let B₅ : E[X] := -2 + X - t * X - t * X ^ 3 + 2 * X ^ 4 - t * X ^ 4 - t ^ 2 * X ^ 4 -
      X ^ 5 + t * X ^ 5 - t ^ 2 * X ^ 5 - 3 * X ^ 6 - t * X ^ 6 + 2 * X ^ 7 - 2 * t * X ^ 7 -
      t ^ 2 * X ^ 7 - t ^ 2 * X ^ 8 - 4 * X ^ 9 - t * X ^ 9 + 2 * X ^ 10 - 2 * t * X ^ 10 -
      t ^ 2 * X ^ 10 - t ^ 2 * X ^ 11 - 2 * X ^ 12 - t * X ^ 12 + X ^ 13 - t * X ^ 13 -
      t ^ 2 * X ^ 13 + 2 * X ^ 14 - t ^ 2 * X ^ 14 - 2 * X ^ 15 - t * X ^ 16 + X ^ 17 -
      t * X ^ 17
    dsimp [f₂₁_exp, f₁₁_exp, q_red, f₂₁_red]; simp only [hcw2]
    exact example_6_6_eq_of_poly_mod hw (A := A₅) (B := B₅) (by dsimp [t, A₅, B₅]; ring)
  rw [hf₂₁_cong, codeOfLowerGenPair_add_mul, ← hinv]

/-- Transporting the length-`22` characteristic-`2` Hermitian dual identity along `(σ w)⁻¹ = w`
so the Hermitian dual lies directly in `QTCode2 E 11 w`. -/
theorem example_6_6_hermitianDualQT2_cast {E : Type*} [Field E] [CharP E 2] {σ : E →+* E}
    (hσ : Function.Involutive σ) {w : E} (hw : w ^ 2 + w + 1 = 0) (hσw : σ w = w ^ 2) :
    let g₁₁ : E[X] := X + C (w ^ 2)
    let g₁₂ : E[X] := X ^ 2 + X + C (w ^ 2)
    let g₂₂ : E[X] := X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w
    let f₁₁_exp : E[X] := C (w ^ 2) * X ^ 10 + C w * X ^ 9 + X ^ 8 + C (w ^ 2) * X ^ 7 +
      C w * X ^ 6 + X ^ 5 + C (w ^ 2) * X ^ 4 + C w * X ^ 3 + X ^ 2 + C (w ^ 2) * X + C w
    let f₂₁_red : E[X] := C (w ^ 2) * X ^ 9 + C w * X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
      C w * X ^ 4 + C w * X ^ 3 + C w * X ^ 2 + X + C (w ^ 2)
    let f₂₂_exp : E[X] := C w * X ^ 6 + C (w ^ 2) * X ^ 5 + C w * X ^ 4 + C w * X ^ 2 + X + C w
    castQTCode2 11 (example_6_6_inv_conj_w hw hσw)
      (hermitianDualQT2 σ 11 w (codeOfGenPair 11 w g₁₁ g₁₂ g₂₂)) =
      codeOfLowerGenPair 11 w f₁₁_exp f₂₁_red f₂₂_exp := by
  dsimp only
  rw [example_6_6_hermitianDualQT2 hσ hw hσw]
  exact castQTCode2_codeOfLowerGenPair 11 (example_6_6_inv_conj_w hw hσw) _ _ _

/-- The length-`22` `w`-quasi-twisted code has dimension `16`, and its Hermitian dual has
dimension `6`. -/
theorem example_6_6_finrank {E : Type*} [Field E] [CharP E 2] {σ : E →+* E}
    (hσ : Function.Involutive σ) {w : E} (hw : w ^ 2 + w + 1 = 0) :
    let g₁₁ : E[X] := X + C (w ^ 2)
    let g₁₂ : E[X] := X ^ 2 + X + C (w ^ 2)
    let g₂₂ : E[X] := X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w
    Module.finrank E (codeOfGenPair 11 w g₁₁ g₁₂ g₂₂) = 16 ∧
      Module.finrank E (hermitianDualQT2 σ 11 w (codeOfGenPair 11 w g₁₁ g₁₂ g₂₂)) = 6 := by
  dsimp only
  have hcan := example_6_6_isCanonicalGenPair hw
  obtain ⟨hcan₁, hcan₂, _, hcan₄⟩ := isCanonicalGenPair_iff.mp hcan
  have hC : Module.finrank E
      (codeOfGenPair 11 w (X + C (w ^ 2)) (X ^ 2 + X + C (w ^ 2))
        (X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w)) = 16 := by
    rw [finrank_codeOfGenPair hcan₁ hcan₂ hcan₄,
      example_6_6_natDegree_g₁₁, example_6_6_natDegree_g₂₂]
  have hadd := finrank_add_finrank_hermitianDualQT2 hσ (example_6_6_w_ne_zero hw)
    (codeOfGenPair 11 w (X + C (w ^ 2)) (X ^ 2 + X + C (w ^ 2))
      (X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w))
  rw [hC] at hadd
  exact ⟨hC, by omega⟩

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Non-vacuity witness over `GaloisField 2 2`: `GaloisField 2 2` admits an involutive Frobenius
ring homomorphism `σ := frobenius (GaloisField 2 2) 2` and a root `w` of `X^2 + X + 1`
satisfying the length-`22` Hermitian dual hypotheses. -/
theorem example_6_6_galoisField :
    ∃ (σ : GaloisField 2 2 →+* GaloisField 2 2) (w : GaloisField 2 2),
      Function.Involutive σ ∧ w ^ 2 + w + 1 = 0 ∧ σ w = w ^ 2 ∧
        let g₁₁ := X + C (w ^ 2)
        let g₁₂ := X ^ 2 + X + C (w ^ 2)
        let g₂₂ := X ^ 5 + C w * X ^ 4 + C w * X ^ 3 + X ^ 2 + X + C w
        let f₁₁_exp := C (w ^ 2) * X ^ 10 + C w * X ^ 9 + X ^ 8 + C (w ^ 2) * X ^ 7 +
          C w * X ^ 6 + X ^ 5 + C (w ^ 2) * X ^ 4 + C w * X ^ 3 + X ^ 2 + C (w ^ 2) * X + C w
        let f₂₁_red := C (w ^ 2) * X ^ 9 + C w * X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 +
          C w * X ^ 4 + C w * X ^ 3 + C w * X ^ 2 + X + C (w ^ 2)
        let f₂₂_exp := C w * X ^ 6 + C (w ^ 2) * X ^ 5 + C w * X ^ 4 + C w * X ^ 2 + X + C w
        IsCanonicalGenPair 11 w g₁₁ g₁₂ g₂₂ ∧
          hermitianDualQT2 σ 11 w (codeOfGenPair 11 w g₁₁ g₁₂ g₂₂) =
            codeOfLowerGenPair 11 (σ w)⁻¹ f₁₁_exp f₂₁_red f₂₂_exp := by
  have hcard : Nat.card (GaloisField 2 2) = 4 := GaloisField.card 2 2 (by decide)
  obtain ⟨w, hw⟩ := exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hcard
  let σ : GaloisField 2 2 →+* GaloisField 2 2 := frobenius (GaloisField 2 2) 2
  have hσ : Function.Involutive σ := fun x ↦ by
    let _ := Fintype.ofFinite (GaloisField 2 2)
    change (x ^ 2) ^ 2 = x
    rw [← pow_mul, show 2 * 2 = Fintype.card (GaloisField 2 2) by
      rw [← Nat.card_eq_fintype_card, hcard], FiniteField.pow_card]
  exact ⟨σ, w, hσ, hw, rfl,
    example_6_6_isCanonicalGenPair hw, example_6_6_hermitianDualQT2 hσ hw rfl⟩

end Example6_6

end Papers.arxiv_2603_06309
