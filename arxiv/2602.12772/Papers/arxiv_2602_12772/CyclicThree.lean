module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyu Guo, Hao Shen, Junqi Liu, Lihong Zhi,
   "Formalizing Gröbner Basis Theory in Lean", arXiv:2602.12772,
   https://arxiv.org/abs/2602.12772. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.MinimalBasis

/-!
# The Cyclic–3 Running Example over `ℚ[x₀, x₁, x₂]`

Complete formalization of the running example on the Cyclic–3 ideal in `MvPolynomial (Fin 3) ℚ`
under the lexicographic monomial order `MonomialOrder.lex` (`x₀ > x₁ > x₂`). We define the
elementary-symmetric generators `{f₁, f₂, f₃}`, the triangular Gröbner basis
`G = {g₁, g₂, g₃}`, and the perturbed basis `G' = {g₁', g₂, g₃}` with `g₁' = g₁ + g₂`, verify
ideal equality, compute leading degrees, monicity, and the S-polynomial reduction of `S(g₁, g₂)`,
and prove that `G` is both minimal and reduced whereas `G'` is minimal yet not reduced, reducing
`g₁'` modulo `{g₂, g₃}` back to `g₁`.

## Main declarations

- `Papers.arxiv_2602_12772.cyclicThreeF₁`, `Papers.arxiv_2602_12772.cyclicThreeF₂`,
  `Papers.arxiv_2602_12772.cyclicThreeF₃`, `Papers.arxiv_2602_12772.cyclicThreeIdeal`: the
  Cyclic–3 generators and ideal in `MvPolynomial (Fin 3) ℚ`.
- `Papers.arxiv_2602_12772.cyclicThreeG₁`, `Papers.arxiv_2602_12772.cyclicThreeG₂`,
  `Papers.arxiv_2602_12772.cyclicThreeG₃`, `Papers.arxiv_2602_12772.cyclicThreeBasis`,
  `Papers.arxiv_2602_12772.cyclicThreeG₁'`,
  `Papers.arxiv_2602_12772.cyclicThreeNonReducedBasis`: the triangular reduced basis `G` and
  perturbed minimal basis `G'`.
- `Papers.arxiv_2602_12772.cyclicThreeIdeal_eq_span_basis`,
  `Papers.arxiv_2602_12772.cyclicThreeG₁'_eq_add`,
  `Papers.arxiv_2602_12772.cyclicThreeG₁'_sub_cyclicThreeG₂`,
  `Papers.arxiv_2602_12772.cyclicThreeIdeal_eq_span_nonReduced`: polynomial identities and
  ideal-span equalities.
- `Papers.arxiv_2602_12772.degree_cyclicThreeG₁`,
  `Papers.arxiv_2602_12772.degree_cyclicThreeG₂`,
  `Papers.arxiv_2602_12772.degree_cyclicThreeG₃`,
  `Papers.arxiv_2602_12772.degree_cyclicThreeG₁'`,
  `Papers.arxiv_2602_12772.monic_cyclicThreeG₁`,
  `Papers.arxiv_2602_12772.monic_cyclicThreeG₂`,
  `Papers.arxiv_2602_12772.monic_cyclicThreeG₃`,
  `Papers.arxiv_2602_12772.monic_cyclicThreeG₁'`: leading degrees and monicity with respect to
  `MonomialOrder.lex`.
- `Papers.arxiv_2602_12772.cyclicThree_sPolynomial_g₁_g₂`,
  `Papers.arxiv_2602_12772.isRemainder_sPolynomial_cyclicThreeG₁_cyclicThreeG₂`,
  `Papers.arxiv_2602_12772.isGroebnerBasis_cyclicThreeBasis`: explicit S-polynomial standard
  representation and Buchberger verification for `G`.
- `Papers.arxiv_2602_12772.isMinimalGroebnerBasis_cyclicThreeBasis`,
  `Papers.arxiv_2602_12772.isReducedGroebnerBasis_cyclicThreeBasis`,
  `Papers.arxiv_2602_12772.isMinimalGroebnerBasis_cyclicThreeNonReducedBasis`,
  `Papers.arxiv_2602_12772.not_isReducedGroebnerBasis_cyclicThreeNonReducedBasis`,
  `Papers.arxiv_2602_12772.isRemainder_cyclicThreeG₁'_sdiff`: minimal and reduced Gröbner basis
  properties of `G` and `G'`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2602.12772`):
- `\label{eg_buchberger}` and `\label{reducedG}` (lines 506–525):
  `Papers.arxiv_2602_12772.cyclicThreeF₁`, `Papers.arxiv_2602_12772.cyclicThreeF₂`,
  `Papers.arxiv_2602_12772.cyclicThreeF₃`, `Papers.arxiv_2602_12772.cyclicThreeIdeal`,
  `Papers.arxiv_2602_12772.cyclicThreeG₁`, `Papers.arxiv_2602_12772.cyclicThreeG₂`,
  `Papers.arxiv_2602_12772.cyclicThreeG₃`, `Papers.arxiv_2602_12772.cyclicThreeBasis`,
  `Papers.arxiv_2602_12772.cyclicThreeIdeal_eq_span_basis`,
  `Papers.arxiv_2602_12772.cyclicThree_sPolynomial_g₁_g₂`,
  `Papers.arxiv_2602_12772.isRemainder_sPolynomial_cyclicThreeG₁_cyclicThreeG₂`,
  `Papers.arxiv_2602_12772.isGroebnerBasis_cyclicThreeBasis`.
- `\label{eg_minimal_gb}` (lines 551–553):
  `Papers.arxiv_2602_12772.isMinimalGroebnerBasis_cyclicThreeBasis`.
- `\label{sec4_reduced_gb}` running example continuation (lines 569–579):
  `Papers.arxiv_2602_12772.cyclicThreeG₁'`,
  `Papers.arxiv_2602_12772.cyclicThreeNonReducedBasis`,
  `Papers.arxiv_2602_12772.cyclicThreeG₁'_eq_add`,
  `Papers.arxiv_2602_12772.cyclicThreeG₁'_sub_cyclicThreeG₂`,
  `Papers.arxiv_2602_12772.cyclicThreeIdeal_eq_span_nonReduced`,
  `Papers.arxiv_2602_12772.isReducedGroebnerBasis_cyclicThreeBasis`,
  `Papers.arxiv_2602_12772.isMinimalGroebnerBasis_cyclicThreeNonReducedBasis`,
  `Papers.arxiv_2602_12772.not_isReducedGroebnerBasis_cyclicThreeNonReducedBasis`,
  `Papers.arxiv_2602_12772.isRemainder_cyclicThreeG₁'_sdiff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_12772

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### 1. Generators, ideals, and candidate Gröbner bases -/

/-- First generator `f₁ = x₀ + x₁ + x₂` of the Cyclic–3 ideal over `ℚ`. -/
noncomputable def cyclicThreeF₁ : MvPolynomial (Fin 3) ℚ :=
  X 0 + X 1 + X 2

/-- Second generator `f₂ = x₀ x₁ + x₁ x₂ + x₂ x₀` of the Cyclic–3 ideal over `ℚ`. -/
noncomputable def cyclicThreeF₂ : MvPolynomial (Fin 3) ℚ :=
  X 0 * X 1 + X 1 * X 2 + X 2 * X 0

/-- Third generator `f₃ = x₀ x₁ x₂ - 1` of the Cyclic–3 ideal over `ℚ`. -/
noncomputable def cyclicThreeF₃ : MvPolynomial (Fin 3) ℚ :=
  X 0 * X 1 * X 2 - 1

/-- The Cyclic–3 ideal `I = ⟨f₁, f₂, f₃⟩` in `ℚ[x₀, x₁, x₂]`. -/
noncomputable def cyclicThreeIdeal : Ideal (MvPolynomial (Fin 3) ℚ) :=
  Ideal.span {cyclicThreeF₁, cyclicThreeF₂, cyclicThreeF₃}

/-- First element `g₁ = x₀ + x₁ + x₂` of the reduced Gröbner basis of Cyclic–3. -/
noncomputable def cyclicThreeG₁ : MvPolynomial (Fin 3) ℚ :=
  X 0 + X 1 + X 2

/-- Second element `g₂ = x₁² + x₁ x₂ + x₂²` of the reduced Gröbner basis of Cyclic–3. -/
noncomputable def cyclicThreeG₂ : MvPolynomial (Fin 3) ℚ :=
  X 1 ^ 2 + X 1 * X 2 + X 2 ^ 2

/-- Third element `g₃ = x₂³ - 1` of the reduced Gröbner basis of Cyclic–3. -/
noncomputable def cyclicThreeG₃ : MvPolynomial (Fin 3) ℚ :=
  X 2 ^ 3 - 1

/-- The reduced Gröbner basis `G = {g₁, g₂, g₃}` of the Cyclic–3 ideal under `lex`. -/
noncomputable def cyclicThreeBasis : Set (MvPolynomial (Fin 3) ℚ) :=
  {cyclicThreeG₁, cyclicThreeG₂, cyclicThreeG₃}

/-- Perturbed first generator `g₁' = x₀ + x₁² + x₁ x₂ + x₁ + x₂² + x₂` of Cyclic–3. -/
noncomputable def cyclicThreeG₁' : MvPolynomial (Fin 3) ℚ :=
  X 0 + X 1 ^ 2 + X 1 * X 2 + X 1 + X 2 ^ 2 + X 2

/-- The minimal but non-reduced Gröbner basis `G' = {g₁', g₂, g₃}` of the Cyclic–3 ideal. -/
noncomputable def cyclicThreeNonReducedBasis : Set (MvPolynomial (Fin 3) ℚ) :=
  {cyclicThreeG₁', cyclicThreeG₂, cyclicThreeG₃}

/-! ### 2. Algebraic identities and ideal-span equalities -/

/-- The Cyclic–3 ideal `⟨f₁, f₂, f₃⟩` coincides with `⟨g₁, g₂, g₃⟩`. -/
theorem cyclicThreeIdeal_eq_span_basis :
    cyclicThreeIdeal = Ideal.span cyclicThreeBasis := by
  have hg₁ : cyclicThreeG₁ ∈ Ideal.span cyclicThreeBasis :=
    Ideal.subset_span (by simp [cyclicThreeBasis])
  have hg₂ : cyclicThreeG₂ ∈ Ideal.span cyclicThreeBasis :=
    Ideal.subset_span (by simp [cyclicThreeBasis])
  have hg₃ : cyclicThreeG₃ ∈ Ideal.span cyclicThreeBasis :=
    Ideal.subset_span (by simp [cyclicThreeBasis])
  have hf₁ : cyclicThreeF₁ ∈ cyclicThreeIdeal :=
    Ideal.subset_span (by simp)
  have hf₂ : cyclicThreeF₂ ∈ cyclicThreeIdeal :=
    Ideal.subset_span (by simp)
  have hf₃ : cyclicThreeF₃ ∈ cyclicThreeIdeal :=
    Ideal.subset_span (by simp)
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro p (rfl | rfl | rfl)
    · exact hg₁
    · have hid : cyclicThreeF₂ = (X 1 + X 2) * cyclicThreeG₁ - cyclicThreeG₂ := by
        simp only [cyclicThreeF₂, cyclicThreeG₁, cyclicThreeG₂]; ring
      rw [SetLike.mem_coe, hid]
      exact sub_mem (Ideal.mul_mem_left _ _ hg₁) hg₂
    · have hid : cyclicThreeF₃ =
          X 1 * X 2 * cyclicThreeG₁ - X 2 * cyclicThreeG₂ + cyclicThreeG₃ := by
        simp only [cyclicThreeF₃, cyclicThreeG₁, cyclicThreeG₂, cyclicThreeG₃]; ring
      rw [SetLike.mem_coe, hid]
      exact add_mem (sub_mem (Ideal.mul_mem_left _ _ hg₁) (Ideal.mul_mem_left _ _ hg₂)) hg₃
  · rintro p (rfl | rfl | rfl)
    · exact hf₁
    · have hid : cyclicThreeG₂ = (X 1 + X 2) * cyclicThreeF₁ - cyclicThreeF₂ := by
        simp only [cyclicThreeG₂, cyclicThreeF₁, cyclicThreeF₂]; ring
      rw [SetLike.mem_coe, hid]
      exact sub_mem (Ideal.mul_mem_left _ _ hf₁) hf₂
    · have hid : cyclicThreeG₃ =
          X 2 ^ 2 * cyclicThreeF₁ - X 2 * cyclicThreeF₂ + cyclicThreeF₃ := by
        simp only [cyclicThreeG₃, cyclicThreeF₁, cyclicThreeF₂, cyclicThreeF₃]; ring
      rw [SetLike.mem_coe, hid]
      exact add_mem (sub_mem (Ideal.mul_mem_left _ _ hf₁) (Ideal.mul_mem_left _ _ hf₂)) hf₃

/-- The perturbed generator `g₁'` decomposes as `g₁ + g₂`. -/
theorem cyclicThreeG₁'_eq_add :
    cyclicThreeG₁' = cyclicThreeG₁ + cyclicThreeG₂ := by
  simp only [cyclicThreeG₁', cyclicThreeG₁, cyclicThreeG₂]; ring

/-- Subtracting `g₂` from `g₁'` recovers `g₁`. -/
theorem cyclicThreeG₁'_sub_cyclicThreeG₂ :
    cyclicThreeG₁' - cyclicThreeG₂ = cyclicThreeG₁ := by
  rw [cyclicThreeG₁'_eq_add, add_sub_cancel_right]

/-- The Cyclic–3 ideal coincides with the span of the perturbed basis `G' = {g₁', g₂, g₃}`. -/
theorem cyclicThreeIdeal_eq_span_nonReduced :
    cyclicThreeIdeal = Ideal.span cyclicThreeNonReducedBasis := by
  rw [cyclicThreeIdeal_eq_span_basis]
  have hg₁' : cyclicThreeG₁' ∈ Ideal.span cyclicThreeNonReducedBasis :=
    Ideal.subset_span (by simp [cyclicThreeNonReducedBasis])
  have hg₂' : cyclicThreeG₂ ∈ Ideal.span cyclicThreeNonReducedBasis :=
    Ideal.subset_span (by simp [cyclicThreeNonReducedBasis])
  have hg₃' : cyclicThreeG₃ ∈ Ideal.span cyclicThreeNonReducedBasis :=
    Ideal.subset_span (by simp [cyclicThreeNonReducedBasis])
  have hg₁ : cyclicThreeG₁ ∈ Ideal.span cyclicThreeBasis :=
    Ideal.subset_span (by simp [cyclicThreeBasis])
  have hg₂ : cyclicThreeG₂ ∈ Ideal.span cyclicThreeBasis :=
    Ideal.subset_span (by simp [cyclicThreeBasis])
  have hg₃ : cyclicThreeG₃ ∈ Ideal.span cyclicThreeBasis :=
    Ideal.subset_span (by simp [cyclicThreeBasis])
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro p (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, ← cyclicThreeG₁'_sub_cyclicThreeG₂]
      exact sub_mem hg₁' hg₂'
    · exact hg₂'
    · exact hg₃'
  · rintro p (rfl | rfl | rfl)
    · rw [SetLike.mem_coe, cyclicThreeG₁'_eq_add]
      exact add_mem hg₁ hg₂
    · exact hg₂
    · exact hg₃

/-! ### 3. Leading degrees and monicity under `MonomialOrder.lex` -/

private lemma lex_lt_of_index {a b : Fin 3 →₀ ℕ} (i : Fin 3)
    (h0 : ∀ j < i, a j = b j) (hi : a i < b i) : a ≺[lex] b :=
  lex_lt_iff.2 ⟨i, h0, hi⟩

private lemma lex_lt_X₂_X₁ :
    lex.degree (X 2 : MvPolynomial (Fin 3) ℚ) ≺[lex]
      lex.degree (X 1 : MvPolynomial (Fin 3) ℚ) := by
  rw [lex.degree_X, lex.degree_X]
  refine lex_lt_of_index 1 (fun j hj ↦ ?_) (by simp)
  have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
  simp [hj0]

private lemma degree_X₁_add_X₂ :
    lex.degree (X 1 + X 2 : MvPolynomial (Fin 3) ℚ) = Finsupp.single 1 1 :=
  (lex.degree_add_of_lt lex_lt_X₂_X₁).trans lex.degree_X

private lemma monic_X₁_add_X₂ :
    lex.Monic (X 1 + X 2 : MvPolynomial (Fin 3) ℚ) :=
  lex.monic_X.add_of_lt lex_lt_X₂_X₁

private lemma lex_lt_tail_G₁ :
    lex.degree (X 1 + X 2 : MvPolynomial (Fin 3) ℚ) ≺[lex]
      lex.degree (X 0 : MvPolynomial (Fin 3) ℚ) := by
  rw [degree_X₁_add_X₂, lex.degree_X]
  exact lex_lt_of_index 0 (by simp) (by simp)

/-- Under `lex`, the leading exponent of `g₁ = x₀ + x₁ + x₂` is `(1, 0, 0)`. -/
@[local simp]
theorem degree_cyclicThreeG₁ :
    lex.degree cyclicThreeG₁ = Finsupp.single 0 1 := by
  simpa [cyclicThreeG₁, add_assoc] using (lex.degree_add_of_lt lex_lt_tail_G₁).trans lex.degree_X

/-- The generator `g₁` is monic under `lex`. -/
theorem monic_cyclicThreeG₁ : lex.Monic cyclicThreeG₁ := by
  rw [cyclicThreeG₁, add_assoc]
  exact lex.monic_X.add_of_lt lex_lt_tail_G₁

private lemma degree_X₁_mul_X₂_add_X₂_sq :
    lex.degree (X 1 * X 2 + X 2 ^ 2 : MvPolynomial (Fin 3) ℚ) =
      Finsupp.single 1 1 + Finsupp.single 2 1 := by
  have hd12 : lex.degree (X 1 * X 2 : MvPolynomial (Fin 3) ℚ) =
      Finsupp.single 1 1 + Finsupp.single 2 1 := by
    rw [lex.degree_mul (X_ne_zero 1) (X_ne_zero 2), lex.degree_X, lex.degree_X]
  have hd22 : lex.degree (X 2 ^ 2 : MvPolynomial (Fin 3) ℚ) = Finsupp.single 2 2 := by
    simp [lex.degree_pow, lex.degree_X]
  have hlt : lex.degree (X 2 ^ 2 : MvPolynomial (Fin 3) ℚ) ≺[lex]
      lex.degree (X 1 * X 2 : MvPolynomial (Fin 3) ℚ) := by
    rw [hd22, hd12]
    refine lex_lt_of_index 1 (fun j hj ↦ ?_) (by simp)
    have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
    simp [hj0]
  exact (lex.degree_add_of_lt hlt).trans hd12

private lemma lex_lt_tail_G₂ :
    lex.degree (X 1 * X 2 + X 2 ^ 2 : MvPolynomial (Fin 3) ℚ) ≺[lex]
      lex.degree (X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) := by
  have hd11 : lex.degree (X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) = Finsupp.single 1 2 := by
    simp [lex.degree_pow, lex.degree_X]
  rw [degree_X₁_mul_X₂_add_X₂_sq, hd11]
  refine lex_lt_of_index 1 (fun j hj ↦ ?_) (by simp)
  have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.1 hj)
  simp [hj0]

/-- Under `lex`, the leading exponent of `g₂ = x₁² + x₁ x₂ + x₂²` is `(0, 2, 0)`. -/
@[local simp]
theorem degree_cyclicThreeG₂ :
    lex.degree cyclicThreeG₂ = Finsupp.single 1 2 := by
  simpa [cyclicThreeG₂, add_assoc, lex.degree_pow, lex.degree_X] using
    lex.degree_add_of_lt lex_lt_tail_G₂

/-- The generator `g₂` is monic under `lex`. -/
theorem monic_cyclicThreeG₂ : lex.Monic cyclicThreeG₂ := by
  rw [cyclicThreeG₂, add_assoc]
  exact (lex.monic_X (R := ℚ) (s := (1 : Fin 3))).pow.add_of_lt lex_lt_tail_G₂

private lemma lex_lt_tail_G₃ :
    lex.degree (-1 : MvPolynomial (Fin 3) ℚ) ≺[lex]
      lex.degree (X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) := by
  have hd23 : lex.degree (X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) = Finsupp.single 2 3 := by
    simp [lex.degree_pow, lex.degree_X]
  rw [lex.degree_neg, lex.degree_one, hd23]
  refine lex_lt_of_index 2 (fun j hj ↦ ?_) (by simp)
  have hj01 : j = 0 ∨ j = 1 := by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact .inl (Fin.ext (Nat.lt_one_iff.1 h))
    · exact .inr (Fin.ext h)
  rcases hj01 with rfl | rfl <;> simp

/-- Under `lex`, the leading exponent of `g₃ = x₂³ - 1` is `(0, 0, 3)`. -/
@[local simp]
theorem degree_cyclicThreeG₃ :
    lex.degree cyclicThreeG₃ = Finsupp.single 2 3 := by
  rw [cyclicThreeG₃, sub_eq_add_neg]
  simpa [lex.degree_pow, lex.degree_X] using lex.degree_add_of_lt lex_lt_tail_G₃

/-- The generator `g₃` is monic under `lex`. -/
theorem monic_cyclicThreeG₃ : lex.Monic cyclicThreeG₃ := by
  rw [cyclicThreeG₃, sub_eq_add_neg]
  exact (lex.monic_X (R := ℚ) (s := (2 : Fin 3))).pow.add_of_lt lex_lt_tail_G₃

private lemma lex_lt_G₂_G₁ :
    lex.degree cyclicThreeG₂ ≺[lex] lex.degree cyclicThreeG₁ := by
  rw [degree_cyclicThreeG₂, degree_cyclicThreeG₁]
  exact lex_lt_of_index 0 (by simp) (by simp)

/-- Under `lex`, the leading exponent of `g₁' = g₁ + g₂` is `(1, 0, 0)`. -/
@[local simp]
theorem degree_cyclicThreeG₁' :
    lex.degree cyclicThreeG₁' = Finsupp.single 0 1 := by
  rw [cyclicThreeG₁'_eq_add]
  exact (lex.degree_add_of_lt lex_lt_G₂_G₁).trans degree_cyclicThreeG₁

/-- The perturbed generator `g₁'` is monic under `lex`. -/
theorem monic_cyclicThreeG₁' : lex.Monic cyclicThreeG₁' := by
  rw [cyclicThreeG₁'_eq_add]
  exact monic_cyclicThreeG₁.add_of_lt lex_lt_G₂_G₁

/-! ### 4. Explicit S-polynomial reduction and Buchberger verification -/

/-- Explicit polynomial decomposition of `S(g₁, g₂)` modulo `{g₁, g₂}`:
`S(g₁, g₂) = (-x₁ x₂ - x₂²) g₁ + (x₁ + x₂) g₂`. -/
theorem cyclicThree_sPolynomial_g₁_g₂ :
    lex.sPolynomial cyclicThreeG₁ cyclicThreeG₂ =
      (-X 1 * X 2 - X 2 ^ 2) * cyclicThreeG₁ + (X 1 + X 2) * cyclicThreeG₂ := by
  have hsup : Finsupp.single (0 : Fin 3) 1 ⊔ Finsupp.single (1 : Fin 3) 2 =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
    ext i; fin_cases i <;> simp
  rw [lex.sPolynomial_def, degree_cyclicThreeG₁, degree_cyclicThreeG₂,
    monic_cyclicThreeG₁.leadingCoeff_eq_one, monic_cyclicThreeG₂.leadingCoeff_eq_one,
    hsup, add_tsub_cancel_left, add_tsub_cancel_right]
  have hm12 : (monomial (Finsupp.single (1 : Fin 3) 2) (1 : ℚ)) = X 1 ^ 2 := by
    simp only [pow_two, X, monomial_mul_monomial, mul_one, ← Finsupp.single_add]
  have hm01 : (monomial (Finsupp.single (0 : Fin 3) 1) (1 : ℚ)) = X 0 := rfl
  rw [hm12, hm01]
  simp only [cyclicThreeG₁, cyclicThreeG₂]; ring

/-- Explicit reduction of `S(g₁, g₂)` to remainder `0` modulo `G = {g₁, g₂, g₃}` via the standard
representation `S(g₁, g₂) = (-x₁ x₂ - x₂²) g₁ + (x₁ + x₂) g₂`. -/
theorem isRemainder_sPolynomial_cyclicThreeG₁_cyclicThreeG₂ :
    lex.IsRemainder (lex.sPolynomial cyclicThreeG₁ cyclicThreeG₂) cyclicThreeBasis 0 := by
  let q₁ : MvPolynomial (Fin 3) ℚ := -X 1 * X 2 - X 2 ^ 2
  let q₂ : MvPolynomial (Fin 3) ℚ := X 1 + X 2
  have hq₁_eq : q₁ = -(X 1 * X 2 + X 2 ^ 2) := by simp only [q₁]; ring
  have hq₁_deg : lex.degree q₁ = Finsupp.single 1 1 + Finsupp.single 2 1 := by
    rw [hq₁_eq, lex.degree_neg, degree_X₁_mul_X₂_add_X₂_sq]
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0
    have hd := congrArg (fun p ↦ (lex.degree p) (1 : Fin 3)) h0
    simp [hq₁_deg] at hd
  have hq₂_ne : q₂ ≠ 0 := monic_X₁_add_X₂.ne_zero
  have hw1 : lex.withBotDegree (q₁ * cyclicThreeG₁) =
      lex.withBotDegree cyclicThreeG₁ + lex.withBotDegree q₁ := by
    rw [lex.withBotDegree_mul, add_comm]
  have hw2 : lex.withBotDegree (q₂ * cyclicThreeG₂) =
      lex.withBotDegree cyclicThreeG₂ + lex.withBotDegree q₂ := by
    rw [lex.withBotDegree_mul, add_comm]
  have hlt_prod : lex.toWithBotSyn (lex.withBotDegree (q₂ * cyclicThreeG₂)) <
      lex.toWithBotSyn (lex.withBotDegree (q₁ * cyclicThreeG₁)) := by
    rw [hw1, hw2,
      (lex.withBotDegree_eq_coe_degree_iff cyclicThreeG₁).2 monic_cyclicThreeG₁.ne_zero,
      (lex.withBotDegree_eq_coe_degree_iff q₁).2 hq₁_ne,
      (lex.withBotDegree_eq_coe_degree_iff cyclicThreeG₂).2 monic_cyclicThreeG₂.ne_zero,
      (lex.withBotDegree_eq_coe_degree_iff q₂).2 hq₂_ne,
      ← WithBot.coe_add, ← WithBot.coe_add,
      lex.toWithBotSyn_apply_coe, lex.toWithBotSyn_apply_coe, WithBot.coe_lt_coe]
    rw [degree_cyclicThreeG₂, degree_X₁_add_X₂, degree_cyclicThreeG₁, hq₁_deg]
    exact lex_lt_of_index 0 (by simp) (by simp)
  have hsum_deg : lex.toWithBotSyn (lex.withBotDegree (q₁ * cyclicThreeG₁ + q₂ * cyclicThreeG₂)) =
      lex.toWithBotSyn (lex.withBotDegree (q₁ * cyclicThreeG₁)) :=
    congrArg lex.toWithBotSyn (lex.withBotDegree_add_of_lt hlt_prod)
  refine IsRemainder.zero_of_eq_finset_sum (Finset.univ : Finset Bool)
    (fun b ↦ if b then q₁ else q₂)
    (fun b ↦ if b then cyclicThreeG₁ else cyclicThreeG₂)
    (fun b _ ↦ by cases b <;> simp [cyclicThreeBasis])
    (by simp [cyclicThree_sPolynomial_g₁_g₂, q₁, q₂, add_comm])
    (fun b _ ↦ ?_)
  rw [cyclicThree_sPolynomial_g₁_g₂]
  change lex.toWithBotSyn _ ≤ lex.toWithBotSyn (lex.withBotDegree (q₁ * cyclicThreeG₁ +
    q₂ * cyclicThreeG₂))
  rw [hsum_deg]
  cases b
  · simpa [← hw2] using hlt_prod.le
  · simp [← hw1]

/-- Buchberger's criterion verifies that `G = {g₁, g₂, g₃}` is a Gröbner basis of the Cyclic–3
ideal under `lex`. -/
theorem isGroebnerBasis_cyclicThreeBasis :
    lex.IsGroebnerBasis cyclicThreeBasis cyclicThreeIdeal := by
  refine (lex.isGroebnerBasis_iff_span_eq_and_isRemainder_sPolynomial_zero
    (fun _ _ hg0 ↦ lex.isUnit_leadingCoeff.2 hg0)).2
    ⟨cyclicThreeIdeal_eq_span_basis.symm, fun p hp q hq ↦ ?_⟩
  have hunit : ∀ f : MvPolynomial (Fin 3) ℚ, f ≠ 0 → IsUnit (lex.leadingCoeff f) :=
    fun _ hf0 ↦ lex.isUnit_leadingCoeff.2 hf0
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
  · simp
  · exact isRemainder_sPolynomial_cyclicThreeG₁_cyclicThreeG₂
  · exact isRemainder_sPolynomial_zero_of_disjoint_support_of_mem
      (by simp [cyclicThreeBasis]) (by simp [cyclicThreeBasis]) (hunit _) (hunit _) (by simp)
  · exact isRemainder_sPolynomial_zero_comm.2 isRemainder_sPolynomial_cyclicThreeG₁_cyclicThreeG₂
  · simp
  · exact isRemainder_sPolynomial_zero_of_disjoint_support_of_mem
      (by simp [cyclicThreeBasis]) (by simp [cyclicThreeBasis]) (hunit _) (hunit _) (by simp)
  · exact isRemainder_sPolynomial_zero_of_disjoint_support_of_mem
      (by simp [cyclicThreeBasis]) (by simp [cyclicThreeBasis]) (hunit _) (hunit _) (by simp)
  · exact isRemainder_sPolynomial_zero_of_disjoint_support_of_mem
      (by simp [cyclicThreeBasis]) (by simp [cyclicThreeBasis]) (hunit _) (hunit _) (by simp)
  · simp

/-! ### 5. Minimal, reduced, and non-reduced Gröbner bases -/

private lemma cyclicThreeG₁_ne_cyclicThreeG₂ : cyclicThreeG₁ ≠ cyclicThreeG₂ := fun h ↦ by
  have hd := congrArg (fun p ↦ (lex.degree p) (0 : Fin 3)) h; simp at hd

private lemma cyclicThreeG₁_ne_cyclicThreeG₃ : cyclicThreeG₁ ≠ cyclicThreeG₃ := fun h ↦ by
  have hd := congrArg (fun p ↦ (lex.degree p) (0 : Fin 3)) h; simp at hd

private lemma cyclicThreeG₁'_ne_cyclicThreeG₂ : cyclicThreeG₁' ≠ cyclicThreeG₂ := fun h ↦ by
  have hd := congrArg (fun p ↦ (lex.degree p) (0 : Fin 3)) h; simp at hd

/-- `G = {g₁, g₂, g₃}` is a minimal Gröbner basis of the Cyclic–3 ideal under `lex`. -/
theorem isMinimalGroebnerBasis_cyclicThreeBasis :
    lex.IsMinimalGroebnerBasis cyclicThreeBasis cyclicThreeIdeal := by
  refine isMinimalGroebnerBasis_iff.2 ⟨isGroebnerBasis_cyclicThreeBasis, ?_, ?_⟩
  · rintro g (rfl | rfl | rfl)
    · exact ⟨monic_cyclicThreeG₁.ne_zero, monic_cyclicThreeG₁.leadingCoeff_eq_one⟩
    · exact ⟨monic_cyclicThreeG₂.ne_zero, monic_cyclicThreeG₂.leadingCoeff_eq_one⟩
    · exact ⟨monic_cyclicThreeG₃.ne_zero, monic_cyclicThreeG₃.leadingCoeff_eq_one⟩
  · rintro g (rfl | rfl | rfl) h (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · simp [Finsupp.single_le_iff]
    · simp [Finsupp.single_le_iff]
    · simp [Finsupp.single_le_iff]
    · exact absurd rfl hne
    · simp [Finsupp.single_le_iff]
    · simp [Finsupp.single_le_iff]
    · simp [Finsupp.single_le_iff]
    · exact absurd rfl hne

private lemma mem_support_cyclicThreeG₁ {c : Fin 3 →₀ ℕ} (hc : c ∈ cyclicThreeG₁.support) :
    c = Finsupp.single 0 1 ∨ c = Finsupp.single 1 1 ∨ c = Finsupp.single 2 1 := by
  rw [cyclicThreeG₁] at hc
  rcases Finset.mem_union.1 (support_add hc) with hc01 | hc2
  · rcases Finset.mem_union.1 (support_add hc01) with hc0 | hc1
    · exact .inl (Finset.mem_singleton.1 (support_monomial_subset hc0))
    · exact .inr (.inl (Finset.mem_singleton.1 (support_monomial_subset hc1)))
  · exact .inr (.inr (Finset.mem_singleton.1 (support_monomial_subset hc2)))

private lemma mem_support_cyclicThreeG₂ {c : Fin 3 →₀ ℕ} (hc : c ∈ cyclicThreeG₂.support) :
    c = Finsupp.single 1 2 ∨ c = Finsupp.single 1 1 + Finsupp.single 2 1 ∨
      c = Finsupp.single 2 2 := by
  have hg₂ : cyclicThreeG₂ = monomial (Finsupp.single 1 2) 1 +
      monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 +
      monomial (Finsupp.single 2 2) 1 := by
    simp only [cyclicThreeG₂, pow_two, X, monomial_mul_monomial, mul_one, ← Finsupp.single_add]
  rw [hg₂] at hc
  rcases Finset.mem_union.1 (support_add hc) with hc12 | hc22
  · rcases Finset.mem_union.1 (support_add hc12) with hc11 | hc12'
    · exact .inl (Finset.mem_singleton.1 (support_monomial_subset hc11))
    · exact .inr (.inl (Finset.mem_singleton.1 (support_monomial_subset hc12')))
  · exact .inr (.inr (Finset.mem_singleton.1 (support_monomial_subset hc22)))

private lemma mem_support_cyclicThreeG₃ {c : Fin 3 →₀ ℕ} (hc : c ∈ cyclicThreeG₃.support) :
    c = Finsupp.single 2 3 ∨ c = 0 := by
  have hg₃ : cyclicThreeG₃ = monomial (Finsupp.single 2 3) 1 - monomial 0 1 := by
    have hpow : (X 2 ^ 3 : MvPolynomial (Fin 3) ℚ) = monomial (Finsupp.single 2 3) 1 := by
      rw [pow_succ, pow_two, X, monomial_mul_monomial, monomial_mul_monomial, mul_one, mul_one,
        ← Finsupp.single_add, ← Finsupp.single_add]
    rw [cyclicThreeG₃, hpow]; rfl
  rw [hg₃] at hc
  rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc23 | hc0
  · exact .inl (Finset.mem_singleton.1 (support_monomial_subset hc23))
  · exact .inr (Finset.mem_singleton.1 (support_monomial_subset hc0))

/-- `G = {g₁, g₂, g₃}` is the reduced Gröbner basis of the Cyclic–3 ideal under `lex`. -/
theorem isReducedGroebnerBasis_cyclicThreeBasis :
    lex.IsReducedGroebnerBasis cyclicThreeBasis cyclicThreeIdeal := by
  refine ⟨isGroebnerBasis_cyclicThreeBasis, ?_, ?_, ?_⟩
  · rintro g (rfl | rfl | rfl)
    · exact monic_cyclicThreeG₁.ne_zero
    · exact monic_cyclicThreeG₂.ne_zero
    · exact monic_cyclicThreeG₃.ne_zero
  · rintro g (rfl | rfl | rfl)
    · exact monic_cyclicThreeG₁
    · exact monic_cyclicThreeG₂
    · exact monic_cyclicThreeG₃
  · rintro g (rfl | rfl | rfl) c hc h (rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · rcases mem_support_cyclicThreeG₁ hc with rfl | rfl | rfl <;> simp [Finsupp.single_le_iff]
    · rcases mem_support_cyclicThreeG₁ hc with rfl | rfl | rfl <;> simp [Finsupp.single_le_iff]
    · rcases mem_support_cyclicThreeG₂ hc with rfl | rfl | rfl <;> simp [Finsupp.single_le_iff]
    · exact absurd rfl hne
    · rcases mem_support_cyclicThreeG₂ hc with rfl | rfl | rfl <;> simp [Finsupp.single_le_iff]
    · rcases mem_support_cyclicThreeG₃ hc with rfl | rfl <;> simp [Finsupp.single_le_iff]
    · rcases mem_support_cyclicThreeG₃ hc with rfl | rfl <;> simp [Finsupp.single_le_iff]
    · exact absurd rfl hne

/-- The perturbed set `G' = {g₁', g₂, g₃}` is also a minimal Gröbner basis of the Cyclic–3 ideal
under `lex`. -/
theorem isMinimalGroebnerBasis_cyclicThreeNonReducedBasis :
    lex.IsMinimalGroebnerBasis cyclicThreeNonReducedBasis cyclicThreeIdeal := by
  have hgbSpan : lex.IsGroebnerBasis cyclicThreeNonReducedBasis
      (Ideal.span cyclicThreeNonReducedBasis) := by
    refine isGroebnerBasis_span_of_pairwise_disjoint_support
      (fun _ _ hg0 ↦ lex.isUnit_leadingCoeff.2 hg0) ?_
    rintro g (rfl | rfl | rfl) h (rfl | rfl | rfl) hne <;>
      first | exact absurd rfl hne | simp
  have hgb : lex.IsGroebnerBasis cyclicThreeNonReducedBasis cyclicThreeIdeal :=
    cyclicThreeIdeal_eq_span_nonReduced.symm ▸ hgbSpan
  refine isMinimalGroebnerBasis_iff.2 ⟨hgb, ?_, ?_⟩
  · rintro g (rfl | rfl | rfl)
    · exact ⟨monic_cyclicThreeG₁'.ne_zero, monic_cyclicThreeG₁'.leadingCoeff_eq_one⟩
    · exact ⟨monic_cyclicThreeG₂.ne_zero, monic_cyclicThreeG₂.leadingCoeff_eq_one⟩
    · exact ⟨monic_cyclicThreeG₃.ne_zero, monic_cyclicThreeG₃.leadingCoeff_eq_one⟩
  · rintro g (rfl | rfl | rfl) h (rfl | rfl | rfl) hne <;>
      first | exact absurd rfl hne | simp [Finsupp.single_le_iff]

/-- The minimal Gröbner basis `G' = {g₁', g₂, g₃}` is not reduced because `g₁'` contains the
monomial `x₁²`, which is divisible by the leading monomial `x₁²` of `g₂`. -/
theorem not_isReducedGroebnerBasis_cyclicThreeNonReducedBasis :
    ¬ lex.IsReducedGroebnerBasis cyclicThreeNonReducedBasis cyclicThreeIdeal := by
  intro hred
  have hcG₁ : cyclicThreeG₁.coeff (Finsupp.single 1 2) = 0 := by
    by_contra hne
    rcases mem_support_cyclicThreeG₁ (mem_support_iff.2 hne) with h | h | h <;>
      · have hd := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 1) h; simp at hd
  have hcG₂ : cyclicThreeG₂.coeff (Finsupp.single 1 2) = 1 := by
    simpa [degree_cyclicThreeG₂] using monic_cyclicThreeG₂.coeff_degree
  have hsupp : Finsupp.single (1 : Fin 3) 2 ∈ cyclicThreeG₁'.support := by
    simp [mem_support_iff, cyclicThreeG₁'_eq_add, hcG₁, hcG₂]
  exact hred.not_degree_le cyclicThreeG₁' (by simp [cyclicThreeNonReducedBasis])
    (Finsupp.single 1 2) hsupp cyclicThreeG₂ (by simp [cyclicThreeNonReducedBasis])
    cyclicThreeG₁'_ne_cyclicThreeG₂.symm (by simp)

/-- Reducing `g₁'` modulo `{g₂, g₃}` removes the reducible term `x₁² + x₁ x₂ + x₂² = g₂` and yields
remainder `g₁`. -/
theorem isRemainder_cyclicThreeG₁'_sdiff :
    lex.IsRemainder cyclicThreeG₁' {cyclicThreeG₂, cyclicThreeG₃} cyclicThreeG₁ := by
  let B : Set (MvPolynomial (Fin 3) ℚ) := {cyclicThreeG₂, cyclicThreeG₃}
  have hg₂B : cyclicThreeG₂ ∈ B := Set.mem_insert _ _
  refine isRemainder_iff.2 ⟨⟨Finsupp.single ⟨cyclicThreeG₂, hg₂B⟩ 1, ?_, fun b ↦ ?_⟩, ?_⟩
  · rw [Finsupp.linearCombination_single, one_smul, cyclicThreeG₁'_eq_add, add_comm]
  · rw [Finsupp.single_apply]
    split_ifs with hb
    · subst hb
      rw [lex.withBotDegree_one, map_zero, add_zero,
        (lex.withBotDegree_eq_coe_degree_iff cyclicThreeG₂).2 monic_cyclicThreeG₂.ne_zero,
        (lex.withBotDegree_eq_coe_degree_iff cyclicThreeG₁').2 monic_cyclicThreeG₁'.ne_zero,
        lex.toWithBotSyn_apply_coe, lex.toWithBotSyn_apply_coe, WithBot.coe_le_coe]
      refine (lex_lt_of_index 0 ?_ ?_).le <;> simp
    · simp
  · rintro c hc b (rfl | rfl) -
    · exact isReducedGroebnerBasis_cyclicThreeBasis.not_degree_le cyclicThreeG₁
        (by simp [cyclicThreeBasis]) c hc cyclicThreeG₂ (by simp [cyclicThreeBasis])
        cyclicThreeG₁_ne_cyclicThreeG₂.symm
    · exact isReducedGroebnerBasis_cyclicThreeBasis.not_degree_le cyclicThreeG₁
        (by simp [cyclicThreeBasis]) c hc cyclicThreeG₃ (by simp [cyclicThreeBasis])
        cyclicThreeG₁_ne_cyclicThreeG₃.symm

end Papers.arxiv_2602_12772
