module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Abelian-normal decimal
   expansions", arXiv:2603.04396 (v2), https://arxiv.org/abs/2603.04396. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_04396.Xi10Defs
public import PaperLib.Combinatorics.Words.Standardization
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Generating-Polynomial Identities and Coefficient Extraction for `Ξ₁₀`

Formalization of the multivariate polynomial generating-function identities and coefficient
extractions from Section 2 (`PureAbelianV446.tex`, lines 217–245, 268–275, and 329–349) of
John M. Campbell, *Abelian-normal decimal expansions* (`arXiv:2603.04396v2`), inside
`namespace Papers.arxiv_2603_04396` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Single-coordinate and pair-block identities**: `polyP1_eq_polyS`, `polyP2_eq_polyS`
   (`\eqref{singlecoordinateidentities}`), and `polyQ_eq_polyS_sq` (`Q = S²`).
2. **Digit-count exponents and monomials**: `wordMonomial_eq_monomial` (`\eqref{defineM}`,
   using canonical `List.abelianVector`), `wordMonomial_eq_prod_pow`, and
   `coeff_wordMonomial_eq_ite_perm`.
3. **Abelian block-count coefficient extraction**: `coeff_sum_wordMonomial_eq_abelianWordCount`
   and `coeff_avg_wordMonomial_eq_abelianWordCount_div`.
4. **Multinomial coefficient of `S^m`**: `coeff_polyS_pow_eq_pureWeight` and
   `coeff_polyS_pow_eq_multinomial` (`\eqref{takecoefficient}`, `\eqref{equivalenceclasssize}`).
-/

public section

namespace Papers.arxiv_2603_04396

open List MvPolynomial

/-! ### 1. Polynomial Identities `P₁ = P₂ = S` and `Q = S²` -/

section PolynomialIdentities

private lemma sum_X_comp_eq_ten_smul (f : Fin 100 → Fin 10)
    (hf : ∀ d : Fin 10, (Finset.univ.filter fun u : Fin 100 ↦ f u = d).card = 10) :
    (∑ u : Fin 100, (MvPolynomial.X (f u) : MvPolynomial (Fin 10) ℝ)) =
      (10 : ℝ) • ∑ d : Fin 10, MvPolynomial.X d := by
  have hfib :
      (∑ u : Fin 100, (MvPolynomial.X (f u) : MvPolynomial (Fin 10) ℝ)) =
        ∑ d : Fin 10,
          ∑ u ∈ Finset.univ.filter fun u : Fin 100 ↦ f u = d,
            (MvPolynomial.X (f u) : MvPolynomial (Fin 10) ℝ) := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (fun u _ ↦ Finset.mem_univ (f u)) _
  rw [hfib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  calc
    (∑ u ∈ Finset.univ.filter fun u : Fin 100 ↦ f u = d,
        (MvPolynomial.X (f u) : MvPolynomial (Fin 10) ℝ))
      = ∑ _u ∈ Finset.univ.filter fun u : Fin 100 ↦ f u = d,
          (MvPolynomial.X d : MvPolynomial (Fin 10) ℝ) :=
        Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
    _ = ((Finset.univ.filter fun u : Fin 100 ↦ f u = d).card : ℕ) •
          (MvPolynomial.X d : MvPolynomial (Fin 10) ℝ) := by
        rw [Finset.sum_const]
    _ = (10 : ℝ) • (MvPolynomial.X d : MvPolynomial (Fin 10) ℝ) := by
        rw [hf d, ← Nat.cast_smul_eq_nsmul ℝ]; norm_num

/-- First-coordinate linear form identity (`\eqref{singlecoordinateidentities}`):
`P₁(z) = S(z)`. -/
theorem polyP1_eq_polyS : polyP1 = polyS := by
  rw [polyP1_def, polyS_def, sum_X_comp_eq_ten_smul phi1 card_filter_phi1_eq_ten, smul_smul]
  norm_num

/-- Second-coordinate linear form identity (`\eqref{singlecoordinateidentities}`):
`P₂(z) = S(z)`. -/
theorem polyP2_eq_polyS : polyP2 = polyS := by
  rw [polyP2_def, polyS_def, sum_X_comp_eq_ten_smul phi2 card_filter_phi2_eq_ten, smul_smul]
  norm_num

private lemma phiPair_eq_or_swap :
    ∀ u : Fin 100,
      (phi1 u = ⟨u.1 / 10, by omega⟩ ∧ phi2 u = ⟨u.1 % 10, by omega⟩) ∨
        (phi1 u = ⟨u.1 % 10, by omega⟩ ∧ phi2 u = ⟨u.1 / 10, by omega⟩) := by
  decide

private lemma X_phi1_mul_X_phi2 (u : Fin 100) :
    (MvPolynomial.X (phi1 u) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 u) =
      MvPolynomial.X ⟨u.1 / 10, by omega⟩ * MvPolynomial.X ⟨u.1 % 10, by omega⟩ := by
  rcases phiPair_eq_or_swap u with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, mul_comm]

private def fin100EquivProd : Fin 100 ≃ Fin 10 × Fin 10 where
  toFun u := (⟨u.1 / 10, by omega⟩, ⟨u.1 % 10, by omega⟩)
  invFun p := ⟨10 * p.1.1 + p.2.1, by omega⟩
  left_inv u := by ext; dsimp; omega
  right_inv p := by rcases p with ⟨a, b⟩; ext <;> dsimp <;> omega

/-- Pair-block quadratic form identity: `Q(z) = S(z)²`. -/
theorem polyQ_eq_polyS_sq : polyQ = polyS ^ 2 := by
  rw [polyQ_def, polyS_def, sq, smul_mul_smul_comm]
  have hcoeff : (1 / 10 : ℝ) * (1 / 10 : ℝ) = 1 / 100 := by norm_num
  rw [hcoeff]
  congr 1
  calc
    (∑ u : Fin 100, (MvPolynomial.X (phi1 u) : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X (phi2 u))
      = ∑ u : Fin 100,
          (MvPolynomial.X (fin100EquivProd u).1 : MvPolynomial (Fin 10) ℝ) *
            MvPolynomial.X (fin100EquivProd u).2 :=
        Finset.sum_congr rfl fun u _ ↦ X_phi1_mul_X_phi2 u
    _ = ∑ p : Fin 10 × Fin 10,
          (MvPolynomial.X p.1 : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X p.2 :=
        Fintype.sum_equiv fin100EquivProd _ _ fun _ ↦ rfl
    _ = ∑ a : Fin 10, ∑ b : Fin 10,
          (MvPolynomial.X a : MvPolynomial (Fin 10) ℝ) * MvPolynomial.X b :=
        Fintype.sum_prod_type _
    _ = (∑ a : Fin 10, (MvPolynomial.X a : MvPolynomial (Fin 10) ℝ)) *
          ∑ b : Fin 10, MvPolynomial.X b := by
        rw [Finset.sum_mul_sum]

end PolynomialIdentities

/-! ### 2. Digit-Count Exponents and Monomial Representation -/

section AbelianVectorAndMonomial

/-- Monomial representation of `wordMonomial w` (`\eqref{defineM}`):
`M(w; z) = monomial w.abelianVector 1`. -/
theorem wordMonomial_eq_monomial (w : List (Fin 10)) :
    wordMonomial w = MvPolynomial.monomial w.abelianVector 1 := by
  induction w with
  | nil => simp [List.abelianVector_nil, MvPolynomial.monomial_zero']
  | cons d w ih =>
    rw [wordMonomial_cons, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
      List.abelianVector_cons]

/-- Explicit product-of-powers representation of `wordMonomial w` (`\eqref{defineM}`):
`M(w; z) = ∏ d : Fin 10, z_d^{ν_d(w)}`. -/
theorem wordMonomial_eq_prod_pow (w : List (Fin 10)) :
    wordMonomial w = ∏ d : Fin 10, (MvPolynomial.X d : MvPolynomial (Fin 10) ℝ) ^ w.count d := by
  rw [wordMonomial_eq_monomial, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  simp [List.abelianVector_apply]

/-- Extracting the `E.abelianVector`-coefficient of `wordMonomial w` yields the indicator of
`w.Perm E`. -/
theorem coeff_wordMonomial_eq_ite_perm (E w : List (Fin 10)) :
    (wordMonomial w).coeff E.abelianVector = if w.Perm E then 1 else 0 := by
  simp only [wordMonomial_eq_monomial, MvPolynomial.coeff_monomial, List.abelianVector_eq_iff_perm]

end AbelianVectorAndMonomial

/-! ### 3. Abelian Block-Count Coefficient Extraction -/

section AbelianCountCoefficient

/-- Extracting the `E.abelianVector`-coefficient from the sum of length-`E.length` word monomials
over the `n`-digit prefix of `x` recovers `abelianWordCount E (List.infPrefix x n)`. -/
theorem coeff_sum_wordMonomial_eq_abelianWordCount {E : List (Fin 10)} (hE : 1 ≤ E.length)
    (x : ℕ → Fin 10) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1 - E.length),
        wordMonomial (List.infSlice x j E.length)).coeff E.abelianVector =
      (abelianWordCount E (List.infPrefix x n) : ℝ) := by
  rw [MvPolynomial.coeff_sum]
  calc
    (∑ j ∈ Finset.range (n + 1 - E.length),
        (wordMonomial (List.infSlice x j E.length)).coeff E.abelianVector)
      = ∑ j ∈ Finset.range (n + 1 - E.length),
          if (List.infSlice x j E.length).Perm E then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl fun j _ ↦ coeff_wordMonomial_eq_ite_perm E _
    _ = (((Finset.range (n + 1 - E.length)).filter
          fun j ↦ (List.infSlice x j E.length).Perm E).card : ℝ) := by
        rw [Finset.sum_boole]
    _ = (abelianWordCount E (List.infPrefix x n) : ℝ) := by
        rw [abelianWordCount_infPrefix_eq_card_filter x n hE]

/-- Scaled coefficient extraction for the `(1 / n)`-averaged length-`E.length` word-monomial sum. -/
theorem coeff_avg_wordMonomial_eq_abelianWordCount_div {E : List (Fin 10)} (hE : 1 ≤ E.length)
    (x : ℕ → Fin 10) (n : ℕ) :
    ((1 / (n : ℝ)) •
        ∑ j ∈ Finset.range (n + 1 - E.length),
          wordMonomial (List.infSlice x j E.length)).coeff E.abelianVector =
      (abelianWordCount E (List.infPrefix x n) : ℝ) / (n : ℝ) := by
  rw [MvPolynomial.coeff_smul, smul_eq_mul, coeff_sum_wordMonomial_eq_abelianWordCount hE x n,
    one_div_mul_eq_div]

end AbelianCountCoefficient

/-! ### 4. Multinomial Coefficient of `polyS ^ E.length` -/

section PolySPowCoefficient

private lemma prod_X_eq_wordMonomial_ofFn {m : ℕ} (f : Fin m → Fin 10) :
    (∏ i : Fin m, (MvPolynomial.X (f i) : MvPolynomial (Fin 10) ℝ)) =
      wordMonomial (List.ofFn f) := by
  rw [wordMonomial_def, List.map_ofFn, List.prod_ofFn]
  rfl

private lemma card_filter_ofFn_perm_eq_pureWeight (E : List (Fin 10)) :
    (Finset.univ.filter fun f : Fin E.length → Fin 10 ↦ (List.ofFn f).Perm E).card =
      pureWeight E := by
  rw [pureWeight_def]
  refine Finset.card_bij (fun f _ ↦ List.ofFn f) ?_ ?_ ?_
  · intro f hf
    exact mem_permFinset.mpr (Finset.mem_filter.mp hf).2
  · intro f₁ _ f₂ _ h
    exact List.ofFn_injective h
  · intro u hu
    have hperm : u.Perm E := mem_permFinset.mp hu
    have hlen : u.length = E.length := hperm.length_eq
    refine ⟨fun k : Fin E.length ↦ u[k.1]'(by omega), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hof : List.ofFn (fun k : Fin E.length ↦ u[k.1]'(by omega)) = u := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi₁ hi₂
          simp
      rwa [hof]
    · apply List.ext_getElem
      · simp [hlen]
      · intro i hi₁ hi₂
        simp

/-- Pure-weight coefficient extraction for `S(z)^m`:
`[z^{ν(E)}] S(z)^{|E|} = |[E]_~| / 10^{|E|}`. -/
theorem coeff_polyS_pow_eq_pureWeight (E : List (Fin 10)) :
    (polyS ^ E.length).coeff E.abelianVector =
      (pureWeight E : ℝ) / (10 : ℝ) ^ E.length := by
  rw [polyS_def, smul_pow, MvPolynomial.coeff_smul, smul_eq_mul, Fintype.sum_pow,
    MvPolynomial.coeff_sum]
  have hsum :
      (∑ f : Fin E.length → Fin 10,
          (∏ i : Fin E.length,
            (MvPolynomial.X (f i) : MvPolynomial (Fin 10) ℝ)).coeff E.abelianVector) =
        (pureWeight E : ℝ) := by
    calc
      (∑ f : Fin E.length → Fin 10,
          (∏ i : Fin E.length,
            (MvPolynomial.X (f i) : MvPolynomial (Fin 10) ℝ)).coeff E.abelianVector)
        = ∑ f : Fin E.length → Fin 10,
            if (List.ofFn f).Perm E then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun f _ ↦ by
            rw [prod_X_eq_wordMonomial_ofFn, coeff_wordMonomial_eq_ite_perm]
      _ = ((Finset.univ.filter fun f : Fin E.length → Fin 10 ↦ (List.ofFn f).Perm E).card : ℝ) :=
          by rw [Finset.sum_boole]
      _ = (pureWeight E : ℝ) := by
          rw [card_filter_ofFn_perm_eq_pureWeight]
  rw [hsum, one_div_pow, one_div_mul_eq_div]

/-- Explicit multinomial coefficient formula (`\eqref{takecoefficient}`,
`\eqref{equivalenceclasssize}`):
`[z^{ν(E)}] S(z)^{|E|} = (|E|! / ∏ d, ν_d(E)!) / 10^{|E|}`. -/
theorem coeff_polyS_pow_eq_multinomial (E : List (Fin 10)) :
    (polyS ^ E.length).coeff E.abelianVector =
      ((E.length.factorial : ℝ) / ∏ d : Fin 10, ((E.count d).factorial : ℝ)) /
        (10 : ℝ) ^ E.length := by
  rw [coeff_polyS_pow_eq_pureWeight E]
  have hprod_ne : (∏ d : Fin 10, ((E.count d).factorial : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun d _ ↦ ?_
    exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmul :
      (∏ d : Fin 10, ((E.count d).factorial : ℝ)) * (pureWeight E : ℝ) =
        (E.length.factorial : ℝ) := by
    exact_mod_cast prod_factorial_count_mul_pureWeight E
  have hpure :
      (pureWeight E : ℝ) =
        (E.length.factorial : ℝ) / ∏ d : Fin 10, ((E.count d).factorial : ℝ) := by
    rw [eq_div_iff hprod_ne, mul_comm, hmul]
  rw [hpure]

end PolySPowCoefficient

end Papers.arxiv_2603_04396
