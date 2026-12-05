module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Isabel, Enric Rodríguez-Carbonell,
   Clara Rodríguez-Núñez, Albert Rubio, "An Effective Orchestral Approach to Satisfiability
   Modulo Prime Fields", arXiv:2604.26709, https://arxiv.org/abs/2604.26709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2604_26709.Defs
public import Papers.arxiv_2604_26709.IntegerLinear

import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Clause Inference Module (`arXiv:2604.26709`, §3.5)

Formalization of the linear clause inference module from Section 3.5 (`main.tex:724-921`):
the three linear-clause deduction rules (factorization, root products, common factor
detection), Example 6, a computable verified Tonelli–Shanks square-root algorithm and
quadratic polynomial factorization over odd prime fields `ZMod p` (`main.tex:810`), the
Extended Non-overflowing Linear Constraints rule (`main.tex:854-921`), and Example 7
(`main.tex:861-902`).

## Main definitions

- `tonelliShanks`: computable Tonelli–Shanks square-root algorithm in `ZMod p` for odd
  primes `p` (`main.tex:810`).
- `factorQuadraticRoots`: computable quadratic-root finder over odd prime fields `ZMod p`.
- `Ex7Var`: variable index type for Example 7 (`main.tex:861-902`).

## Main results

- `factorization_rule_iff`, `factorization_clause_entails`: soundness of `E₁ · E₂ = 0 ⊢
  E₁ = 0 ∨ E₂ = 0` (`main.tex:754-758`).
- `roots_product_rule_iff`, `roots_product_clause_entails`: soundness of
  `(x₁ - α₁) ⋯ (xₙ - αₙ) = 0 ⊢ x₁ - α₁ = 0 ∨ … ∨ xₙ - αₙ = 0` (`main.tex:765-769`).
- `common_factor_rule_iff`, `common_factor_clause_entails`: soundness of
  `x · E₁ + … + x · Eₙ = 0 ⊢ x = 0 ∨ E₁ + … + Eₙ = 0` (`main.tex:776-780`).
- `example6_factor_iff`, `example6_unsat`: verification of Example 6 (`main.tex:738-742`).
- `tonelliShanks_sound`, `tonelliShanks_isSome_iff`: full correctness and completeness of
  computable Tonelli–Shanks over odd prime fields (`main.tex:810`).
- `quadratic_factor_identity`, `quadratic_clause_entails`, `quadratic_unsat_of_nonSquare`:
  quadratic polynomial factorization and implied linear clauses (`main.tex:810`).
- `extended_nonOverflowing_rule_sound`: soundness of the Extended Non-overflowing rule
  `W + E₁ = 0, W + E₂ = 0, NonOverflowing(E₁ - E₂) ⊢ E₁ - E₂ = 0` in `ℤ` (`main.tex:910-914`).
- `example7_individual_overflows`, `example7_difference_nonOverflowing`, `example7_unsat`:
  verification of Example 7 (`main.tex:861-902`).
-/

public section

namespace Papers.arxiv_2604_26709

open MvPolynomial

section DeductionRules

variable {σ : Type*} {p : ℕ} [Fact p.Prime]

/-- Deduction Rule 3.5.1 (Factorization, `main.tex:754-758`):
over `ZMod p`, `E₁ * E₂ = 0 ↔ E₁ = 0 ∨ E₂ = 0`. -/
public theorem factorization_rule_iff (E₁ E₂ : MvPolynomial σ (ZMod p)) (α : σ → ZMod p) :
    MvPolynomial.eval α (E₁ * E₂) = 0 ↔
      MvPolynomial.eval α E₁ = 0 ∨ MvPolynomial.eval α E₂ = 0 := by
  rw [map_mul, mul_eq_zero]

/-- Implied linear clause for Rule 3.5.1 (`main.tex:754-758`). -/
public theorem factorization_clause_entails (E₁ E₂ : MvPolynomial σ (ZMod p)) :
    ConjEntailsClause [eqZeroLit (E₁ * E₂)] [eqZeroLit E₁, eqZeroLit E₂] := by
  rw [conjEntailsClause_iff]
  intro α hα
  rw [satClause_iff]
  have h0 : MvPolynomial.eval α (E₁ * E₂) = 0 :=
    (satLit_eqZeroLit α _).mp ((satConj_iff _ _).mp hα _ (List.mem_cons_self ..))
  rcases (factorization_rule_iff E₁ E₂ α).mp h0 with h1 | h2
  · exact ⟨eqZeroLit E₁, by simp, (satLit_eqZeroLit α E₁).mpr h1⟩
  · exact ⟨eqZeroLit E₂, by simp, (satLit_eqZeroLit α E₂).mpr h2⟩

/-- Deduction Rule 3.5.2 (Roots product, `main.tex:765-769`):
over `ZMod p`, `∏ i, (xᵢ - αᵢ) = 0 ↔ ∃ i, xᵢ - αᵢ = 0`. -/
public theorem roots_product_rule_iff {n : ℕ} (x : Fin n → σ) (a : Fin n → ZMod p)
    (α : σ → ZMod p) :
    MvPolynomial.eval α (∏ i : Fin n, (MvPolynomial.X (x i) - MvPolynomial.C (a i))) = 0 ↔
      ∃ i : Fin n, MvPolynomial.eval α (MvPolynomial.X (x i) - MvPolynomial.C (a i)) = 0 := by
  rw [map_prod, Finset.prod_eq_zero_iff]
  simp

/-- Implied linear clause for Rule 3.5.2 (`main.tex:765-769`). -/
public theorem roots_product_clause_entails {n : ℕ} (x : Fin n → σ) (a : Fin n → ZMod p) :
    ConjEntailsClause
      [eqZeroLit (∏ i : Fin n, (MvPolynomial.X (x i) - MvPolynomial.C (a i)))]
      ((List.finRange n).map fun i ↦ eqZeroLit (MvPolynomial.X (x i) - MvPolynomial.C (a i))) := by
  rw [conjEntailsClause_iff]
  intro α hα
  rw [satClause_iff]
  have h0 := (satLit_eqZeroLit α _).mp ((satConj_iff _ _).mp hα _ (List.mem_cons_self ..))
  rcases (roots_product_rule_iff x a α).mp h0 with ⟨i, hi⟩
  exact ⟨eqZeroLit (MvPolynomial.X (x i) - MvPolynomial.C (a i)),
    List.mem_map_of_mem (List.mem_finRange i), (satLit_eqZeroLit α _).mpr hi⟩

/-- Deduction Rule 3.5.3 (Common Factor Detection, `main.tex:776-780`):
over `ZMod p`, `∑ i, x * Eᵢ = 0 ↔ x = 0 ∨ ∑ i, Eᵢ = 0`. -/
public theorem common_factor_rule_iff {n : ℕ} (x : σ) (E : Fin n → MvPolynomial σ (ZMod p))
    (α : σ → ZMod p) :
    MvPolynomial.eval α (∑ i : Fin n, MvPolynomial.X x * E i) = 0 ↔
      α x = 0 ∨ MvPolynomial.eval α (∑ i : Fin n, E i) = 0 := by
  rw [← Finset.mul_sum, map_mul, MvPolynomial.eval_X, mul_eq_zero]

/-- Implied linear clause for Rule 3.5.3 (`main.tex:776-780`). -/
public theorem common_factor_clause_entails {n : ℕ} (x : σ)
    (E : Fin n → MvPolynomial σ (ZMod p)) :
    ConjEntailsClause
      [eqZeroLit (∑ i : Fin n, MvPolynomial.X x * E i)]
      [eqZeroLit (MvPolynomial.X x), eqZeroLit (∑ i : Fin n, E i)] := by
  rw [conjEntailsClause_iff]
  intro α hα
  rw [satClause_iff]
  have h0 := (satLit_eqZeroLit α _).mp ((satConj_iff _ _).mp hα _ (List.mem_cons_self ..))
  rcases (common_factor_rule_iff x E α).mp h0 with hx | hs
  · exact ⟨eqZeroLit (MvPolynomial.X x), by simp, by simpa using hx⟩
  · exact ⟨eqZeroLit (∑ i : Fin n, E i), by simp, (satLit_eqZeroLit α _).mpr hs⟩

/-- Example 6 (`main.tex:738-742`): `x * y + x = 0 ↔ x = 0 ∨ y + 1 = 0` over `ZMod p`. -/
public theorem example6_factor_iff (α : Fin 2 → ZMod p) :
    MvPolynomial.eval α (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0) = 0 ↔
      α 0 = 0 ∨ α 1 + 1 = 0 := by
  have heq : (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0 :
      MvPolynomial (Fin 2) (ZMod p)) = MvPolynomial.X 0 * (MvPolynomial.X 1 + 1) := by ring
  rw [heq, factorization_rule_iff]
  simp

/-- Example 6 (`main.tex:738-742`): `x * y + x = 0 ∧ x ≠ 0 ∧ y + 1 ≠ 0` is unsatisfiable
over every prime field `ZMod p`. -/
public theorem example6_unsat :
    ¬ ConjSat (σ := Fin 2) (p := p)
      [eqZeroLit (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0),
       neZeroLit (MvPolynomial.X 0),
       neZeroLit (MvPolynomial.X 1 + 1)] := by
  rw [conjSat_iff]
  rintro ⟨α, hα⟩
  rw [satConj_iff] at hα
  have h1 := (satLit_eqZeroLit α _).mp
    (hα (eqZeroLit (MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 0)) (by simp))
  have h2 : α 0 ≠ 0 := by
    have h := (satLit_neZeroLit α _).mp (hα (neZeroLit (MvPolynomial.X 0)) (by simp))
    simpa [MvPolynomial.eval_X] using h
  have h3 : α 1 + 1 ≠ 0 := by
    have h := (satLit_neZeroLit α _).mp (hα (neZeroLit (MvPolynomial.X 1 + 1)) (by simp))
    simpa [map_add, map_one, MvPolynomial.eval_X] using h
  rcases (example6_factor_iff (p := p) α).mp h1 with hx | hy
  · exact h2 hx
  · exact h3 hy

end DeductionRules

section TonelliShanksAndQuadratic

/-- Factor out powers of `2` from a positive natural number: `factorTwoPow n = (s, q)`
satisfies `2 ^ s * q = n` and (for `n > 0`) `q % 2 = 1`. -/
private def factorTwoPowAux : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n =>
    if n % 2 = 0 then
      let (s, q) := factorTwoPowAux fuel (n / 2)
      (s + 1, q)
    else
      (0, n)

private lemma factorTwoPowAux_spec : ∀ fuel n : ℕ, 0 < n → n ≤ fuel →
    let res := factorTwoPowAux fuel n
    2 ^ res.1 * res.2 = n ∧ res.2 % 2 = 1
  | 0, n, hpos, hle => by omega
  | fuel + 1, n, hpos, hle => by
    unfold factorTwoPowAux
    split_ifs with heven
    · have hdiv_pos : 0 < n / 2 := by omega
      have hdiv_le : n / 2 ≤ fuel := by omega
      have ih := factorTwoPowAux_spec fuel (n / 2) hdiv_pos hdiv_le
      refine ⟨?_, ih.2⟩
      have h2 : 2 ^ ((factorTwoPowAux fuel (n / 2)).1 + 1) * (factorTwoPowAux fuel (n / 2)).2 =
          2 * (2 ^ (factorTwoPowAux fuel (n / 2)).1 * (factorTwoPowAux fuel (n / 2)).2) := by ring
      rw [h2, ih.1]
      omega
    · refine ⟨by simp, by omega⟩

/-- Search for a quadratic non-residue `z ∈ ZMod p` (`z ^ (p / 2) = -1`) by scanning `k < p`. -/
private def findNonResidueAux (p : ℕ) : ℕ → ZMod p
  | 0 => 0
  | k + 1 =>
    let z : ZMod p := (k + 1 : ℕ)
    if z ^ (p / 2) = -1 then z else findNonResidueAux p k

private lemma exists_nonResidue {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    ∃ z : ZMod p, z ^ (p / 2) = -1 := by
  -- Use `legendreSym`: if every nonzero element were a square, `x ↦ x^2` on `(ZMod p)ˣ`
  -- would be surjective, contradicting that `1` and `-1` are distinct with equal squares.
  have hp_gt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm
  have h1ne : (1 : ZMod p) ≠ -1 := by
    intro h
    have h2 : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by
        calc (1 : ZMod p) + 1 = (-1) + 1 := by rw [← h]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hnot_inj : ¬ Function.Injective (fun x : ZMod p ↦ x ^ 2) := by
    intro hinj
    have hsq : (1 : ZMod p) ^ 2 = (-1 : ZMod p) ^ 2 := by ring
    exact h1ne (hinj hsq)
  have hnot_surj : ¬ Function.Surjective (fun x : ZMod p ↦ x ^ 2) := fun hsurj ↦
    hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  simp only [Function.Surjective, not_forall, not_exists] at hnot_surj
  rcases hnot_surj with ⟨z, hz⟩
  have hnsq : ¬ IsSquare z := by
    rintro ⟨r, hr⟩
    exact hz r (by rw [sq, ← hr])
  have hz0 : z ≠ 0 := by
    intro h0
    subst h0
    exact hnsq ⟨0, by ring⟩
  rcases ZMod.pow_div_two_eq_neg_one_or_one (p := p) hz0 with h1 | hm1
  · exact absurd ((ZMod.euler_criterion (p := p) hz0).mpr h1) hnsq
  · exact ⟨z, hm1⟩

private lemma findNonResidueAux_spec {p : ℕ} [Fact p.Prime] (n : ℕ)
    (hex : ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ ((k : ZMod p) ^ (p / 2)) = -1) :
    (findNonResidueAux p n) ^ (p / 2) = -1 := by
  induction n with
  | zero =>
    rcases hex with ⟨k, h1, h0, _⟩
    omega
  | succ m ih =>
    unfold findNonResidueAux
    dsimp only
    split_ifs with hhit
    · exact hhit
    · apply ih
      rcases hex with ⟨k, h1, hle, hk⟩
      by_cases hkm : k = m + 1
      · subst hkm
        exact absurd hk hhit
      · exact ⟨k, h1, by omega, hk⟩

private lemma findNonResidue_spec {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (findNonResidueAux p (p - 1)) ^ (p / 2) = -1 := by
  apply findNonResidueAux_spec
  rcases exists_nonResidue (p := p) hp with ⟨z, hz⟩
  have hz0 : z ≠ 0 := by
    intro h0
    subst h0
    have hdiv_pos : 0 < p / 2 := by
      have hp_gt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm
      omega
    rw [zero_pow (ne_of_gt hdiv_pos)] at hz
    exact zero_ne_one (neg_eq_zero.mp hz.symm).symm
  have hval_pos : 1 ≤ z.val := by
    by_contra hlt
    have hv0 : z.val = 0 := by omega
    exact hz0 (by rw [← ZMod.natCast_zmod_val z, hv0, Nat.cast_zero])
  have hval_lt : z.val < p := ZMod.val_lt z
  refine ⟨z.val, hval_pos, by omega, ?_⟩
  rwa [ZMod.natCast_zmod_val]

/-- Find the least `i ≥ 1` with `i < M` such that `t ^ (2 ^ i) = 1`, scanning from `i = 1`. -/
private def findLeastPowAux {p : ℕ} (t : ZMod p) (i M : ℕ) : ℕ :=
  if h : i < M then
    if t ^ (2 ^ i) = 1 then i else findLeastPowAux t (i + 1) M
  else M
termination_by M - i

private lemma findLeastPowAux_spec {p : ℕ} (t : ZMod p) (i M : ℕ)
    (hi : 1 ≤ i) (hex : ∃ j, i ≤ j ∧ j < M ∧ t ^ (2 ^ j) = 1)
    (hprev : ∀ j, 1 ≤ j → j < i → t ^ (2 ^ j) ≠ 1) :
    let r := findLeastPowAux t i M
    1 ≤ r ∧ r < M ∧ t ^ (2 ^ r) = 1 ∧ (∀ j, 1 ≤ j → j < r → t ^ (2 ^ j) ≠ 1) := by
  unfold findLeastPowAux
  rcases hex with ⟨j₀, hj₀_ge, hj₀_lt, hj₀_eq⟩
  have hiM : i < M := lt_of_le_of_lt hj₀_ge hj₀_lt
  simp only [hiM, ↓reduceDIte]
  split_ifs with hhit
  · exact ⟨hi, hiM, hhit, hprev⟩
  · have hj₀_gt : i + 1 ≤ j₀ := by
      by_contra hlt
      have heq : j₀ = i := by omega
      subst heq
      exact hhit hj₀_eq
    exact findLeastPowAux_spec t (i + 1) M (by omega) ⟨j₀, hj₀_gt, hj₀_lt, hj₀_eq⟩ fun j hj1 hjlt ↦
      if hji : j = i then hji ▸ hhit else hprev j hj1 (by omega)
termination_by M - i

/-- Inner loop of Tonelli–Shanks (`main.tex:810`), terminating strictly on `M`. -/
private def tonelliLoop {p : ℕ} (a : ZMod p) (M : ℕ) (c t R : ZMod p) : ZMod p :=
  if t = 1 then R
  else
    let i := findLeastPowAux t 1 M
    if _ : i < M then
      let b := c ^ (2 ^ (M - i - 1))
      tonelliLoop a i (b ^ 2) (t * b ^ 2) (R * b)
    else R
termination_by M

private lemma tonelliLoop_spec {p : ℕ} [Fact p.Prime] (a : ZMod p) (M : ℕ) (c t R : ZMod p)
    (hM : 1 ≤ M) (hc : c ^ (2 ^ (M - 1)) = -1) (ht : t ^ (2 ^ (M - 1)) = 1)
    (hR : R ^ 2 = a * t) :
    (tonelliLoop a M c t R) ^ 2 = a := by
  unfold tonelliLoop
  dsimp only
  split_ifs with ht1 hiM
  · rw [hR, ht1, mul_one]
  · have hex : ∃ j, 1 ≤ j ∧ j < M ∧ t ^ (2 ^ j) = 1 := by
      by_cases hM1 : M = 1
      · subst hM1
        simp only [Nat.sub_self, pow_zero, pow_one] at ht
        exact absurd ht ht1
      · exact ⟨M - 1, by omega, by omega, ht⟩
    have hspec := findLeastPowAux_spec t 1 M le_rfl hex (fun _ h1 hlt ↦ by omega)
    set i := findLeastPowAux t 1 M
    have hi1 : 1 ≤ i := hspec.1
    have hti : t ^ (2 ^ i) = 1 := hspec.2.2.1
    have hprev : ∀ j, 1 ≤ j → j < i → t ^ (2 ^ j) ≠ 1 := hspec.2.2.2
    -- Prove `t ^ (2 ^ (i - 1)) = -1`.
    have hti_prev_ne : t ^ (2 ^ (i - 1)) ≠ 1 := by
      by_cases hi_eq : i = 1
      · rw [hi_eq]; simpa using ht1
      · exact hprev (i - 1) (by omega) (by omega)
    have hti_prev_sq : (t ^ (2 ^ (i - 1))) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hi1]
      exact hti
    have hti_prev : t ^ (2 ^ (i - 1)) = -1 := by
      have hfac : (t ^ (2 ^ (i - 1)) - 1) * (t ^ (2 ^ (i - 1)) + 1) = 0 := by
        calc (t ^ (2 ^ (i - 1)) - 1) * (t ^ (2 ^ (i - 1)) + 1)
            = (t ^ (2 ^ (i - 1))) ^ 2 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hti_prev_sq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact absurd (sub_eq_zero.mp h1) hti_prev_ne
      · exact eq_neg_of_add_eq_zero_left h2
    -- Check the 3 loop invariants for `(i, b^2, t * b^2, R * b)`.
    set b := c ^ (2 ^ (M - i - 1))
    have hexp_b2 : 2 ^ (M - i - 1) * (2 * 2 ^ (i - 1)) = 2 ^ (M - 1) := by
      have h1 : 2 * 2 ^ (i - 1) = 2 ^ i := by
        rw [← pow_succ', Nat.sub_add_cancel hi1]
      rw [h1, ← pow_add]; congr 1; omega
    have hb2_pow : (b ^ 2) ^ (2 ^ (i - 1)) = -1 := by
      simp only [b]
      rw [← pow_mul, ← pow_mul, hexp_b2]
      exact hc
    have ht'_pow : (t * b ^ 2) ^ (2 ^ (i - 1)) = 1 := by
      rw [mul_pow, hti_prev, hb2_pow]
      ring
    have hR' : (R * b) ^ 2 = a * (t * b ^ 2) := by
      calc (R * b) ^ 2 = R ^ 2 * b ^ 2 := by ring
        _ = a * t * b ^ 2 := by rw [hR]
        _ = a * (t * b ^ 2) := by ring
    exact tonelliLoop_spec a i (b ^ 2) (t * b ^ 2) (R * b) hi1 hb2_pow ht'_pow hR'
  · exfalso
    by_cases hM1 : M = 1
    · subst hM1
      simp only [Nat.sub_self, pow_zero, pow_one] at ht
      exact ht1 ht
    · have hex : ∃ j, 1 ≤ j ∧ j < M ∧ t ^ (2 ^ j) = 1 := ⟨M - 1, by omega, by omega, ht⟩
      have hspec := findLeastPowAux_spec t 1 M le_rfl hex (fun _ h1 hlt ↦ by omega)
      exact hiM hspec.2.1
termination_by M

/-- Computable Tonelli–Shanks square-root algorithm in `ZMod p` for odd primes `p`
(`main.tex:810`, citing Shanks 1973). Returns `some r` with `r ^ 2 = a` iff `a` is a square
in `ZMod p`, and `none` otherwise. -/
public def tonelliShanks (p : ℕ) [Fact p.Prime] (_hp : p ≠ 2) (a : ZMod p) : Option (ZMod p) :=
  if a = 0 then some 0
  else if a ^ (p / 2) = 1 then
    let (s, q) := factorTwoPowAux (p - 1) (p - 1)
    let z := findNonResidueAux p (p - 1)
    some (tonelliLoop a s (z ^ q) (a ^ q) (a ^ ((q + 1) / 2)))
  else none

/-- Soundness of computable Tonelli–Shanks (`main.tex:810`):
if `tonelliShanks p hp a = some r`, then `r ^ 2 = a`. -/
public theorem tonelliShanks_sound {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {a r : ZMod p}
    (h : tonelliShanks p hp a = some r) : r ^ 2 = a := by
  have hp_gt : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm
  have hp_odd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h2 | hodd
    · exact absurd h2 hp
    · exact hodd
  unfold tonelliShanks at h
  split_ifs at h with ha0 ha_sq
  · injection h with hr; subst hr; simp [ha0]
  · injection h with hr; subst hr
    have hfac := factorTwoPowAux_spec (p - 1) (p - 1) (by omega) le_rfl
    set sq := factorTwoPowAux (p - 1) (p - 1)
    set s := sq.1
    set q := sq.2
    have hsq_eq : 2 ^ s * q = p - 1 := hfac.1
    have hq_odd : q % 2 = 1 := hfac.2
    have hs1 : 1 ≤ s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      rw [hs0, pow_zero, one_mul] at hsq_eq
      omega
    have hexp_half : q * 2 ^ (s - 1) = p / 2 := by
      have hpow : 2 * 2 ^ (s - 1) = 2 ^ s := by
        rw [← pow_succ', Nat.sub_add_cancel hs1]
      have h2 : 2 * (q * 2 ^ (s - 1)) = 2 ^ s * q := by
        calc 2 * (q * 2 ^ (s - 1)) = (2 * 2 ^ (s - 1)) * q := by ring
          _ = 2 ^ s * q := by rw [hpow]
      omega
    have hz : (findNonResidueAux p (p - 1)) ^ (p / 2) = -1 := findNonResidue_spec hp
    have hc : ((findNonResidueAux p (p - 1)) ^ q) ^ (2 ^ (s - 1)) = -1 := by
      rw [← pow_mul, hexp_half]
      exact hz
    have ht : (a ^ q) ^ (2 ^ (s - 1)) = 1 := by
      rw [← pow_mul, hexp_half]
      exact ha_sq
    have hR : (a ^ ((q + 1) / 2)) ^ 2 = a * a ^ q := by
      rw [← pow_mul, ← pow_succ']
      congr 1
      omega
    exact tonelliLoop_spec a s _ _ _ hs1 hc ht hR

/-- Completeness of computable Tonelli–Shanks (`main.tex:810`):
`tonelliShanks p hp a` succeeds if and only if `a` is a square in `ZMod p`. -/
public theorem tonelliShanks_isSome_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (a : ZMod p) :
    (tonelliShanks p hp a).isSome ↔ IsSquare a := by
  constructor
  · intro h
    rcases Option.isSome_iff_exists.mp h with ⟨r, hr⟩
    exact ⟨r, by rw [← sq, tonelliShanks_sound hp hr]⟩
  · intro hsq
    unfold tonelliShanks
    split_ifs with ha0 ha_euler
    · rfl
    · rfl
    · exact absurd ((ZMod.euler_criterion (p := p) ha0).mp hsq) ha_euler

/-- Computable quadratic-root pair finder for `a * E^2 + b * E + c` over an odd prime
field `ZMod p` using `tonelliShanks` (`main.tex:810`). -/
public def factorQuadraticRoots {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (a b c : ZMod p) : Option (ZMod p × ZMod p) :=
  (tonelliShanks p hp (b ^ 2 - 4 * a * c)).map fun d ↦
    ((-b + d) * (2 * a)⁻¹, (-b - d) * (2 * a)⁻¹)

/-- `factorQuadraticRoots hp a b c` succeeds iff the discriminant `b ^ 2 - 4 * a * c` is a
square in `ZMod p` (`main.tex:810`). -/
public theorem factorQuadraticRoots_isSome_iff {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (a b c : ZMod p) :
    (factorQuadraticRoots hp a b c).isSome ↔ IsSquare (b ^ 2 - 4 * a * c) := by
  unfold factorQuadraticRoots
  rw [Option.isSome_map, tonelliShanks_isSome_iff]

/-- Exact polynomial factorization identity for `factorQuadraticRoots` (`main.tex:810`):
if `a ≠ 0` and `factorQuadraticRoots hp a b c = some (r₁, r₂)`, then
`a * E^2 + b * E + c = a * (E - r₁) * (E - r₂)` for every polynomial `E`. -/
public theorem quadratic_factor_identity {σ : Type*} {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a b c r₁ r₂ : ZMod p} (ha : a ≠ 0)
    (hfac : factorQuadraticRoots hp a b c = some (r₁, r₂))
    (E : MvPolynomial σ (ZMod p)) :
    MvPolynomial.C a * E ^ 2 + MvPolynomial.C b * E + MvPolynomial.C c =
      MvPolynomial.C a * (E - MvPolynomial.C r₁) * (E - MvPolynomial.C r₂) := by
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hge : 2 ≤ p := (Fact.out : p.Prime).two_le
    exact hp (le_antisymm hle hge)
  have h2a : (2 * a : ZMod p) ≠ 0 := mul_ne_zero h2ne ha
  unfold factorQuadraticRoots at hfac
  rcases hts : tonelliShanks p hp (b ^ 2 - 4 * a * c) with _ | d
  · rw [hts] at hfac; exact nomatch hfac
  · rw [hts] at hfac
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfac
    rcases hfac with ⟨rfl, rfl⟩
    have hd2 : d ^ 2 = b ^ 2 - 4 * a * c := tonelliShanks_sound hp hts
    have hsum : (-b + d) * (2 * a)⁻¹ + (-b - d) * (2 * a)⁻¹ = -(b * a⁻¹) := by
      field_simp [h2ne, ha]
      ring
    have hprod : ((-b + d) * (2 * a)⁻¹) * ((-b - d) * (2 * a)⁻¹) = c * a⁻¹ := by
      field_simp [h2ne, ha]
      linear_combination -hd2
    have hCsum : (MvPolynomial.C a * (MvPolynomial.C ((-b + d) * (2 * a)⁻¹) +
        MvPolynomial.C ((-b - d) * (2 * a)⁻¹)) : MvPolynomial σ (ZMod p)) = -MvPolynomial.C b := by
      rw [← map_add, hsum, ← map_mul, mul_neg, mul_comm b a⁻¹, ← mul_assoc,
        mul_inv_cancel₀ ha, one_mul, map_neg]
    have hCprod : (MvPolynomial.C a * (MvPolynomial.C ((-b + d) * (2 * a)⁻¹) *
        MvPolynomial.C ((-b - d) * (2 * a)⁻¹)) : MvPolynomial σ (ZMod p)) = MvPolynomial.C c := by
      rw [← map_mul, hprod, ← map_mul, mul_comm c a⁻¹, ← mul_assoc,
        mul_inv_cancel₀ ha, one_mul]
    calc MvPolynomial.C a * E ^ 2 + MvPolynomial.C b * E + MvPolynomial.C c
        = MvPolynomial.C a * E ^ 2 -
            (MvPolynomial.C a * (MvPolynomial.C ((-b + d) * (2 * a)⁻¹) +
              MvPolynomial.C ((-b - d) * (2 * a)⁻¹))) * E +
            MvPolynomial.C a * (MvPolynomial.C ((-b + d) * (2 * a)⁻¹) *
              MvPolynomial.C ((-b - d) * (2 * a)⁻¹)) := by
          rw [hCsum, hCprod]; ring
      _ = MvPolynomial.C a * (E - MvPolynomial.C ((-b + d) * (2 * a)⁻¹)) *
            (E - MvPolynomial.C ((-b - d) * (2 * a)⁻¹)) := by ring

/-- Implied linear clause from quadratic factorization (`main.tex:810`). -/
public theorem quadratic_clause_entails {σ : Type*} {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a b c r₁ r₂ : ZMod p} (ha : a ≠ 0)
    (hfac : factorQuadraticRoots hp a b c = some (r₁, r₂))
    (E : MvPolynomial σ (ZMod p)) :
    ConjEntailsClause
      [eqZeroLit (MvPolynomial.C a * E ^ 2 + MvPolynomial.C b * E + MvPolynomial.C c)]
      [eqZeroLit (E - MvPolynomial.C r₁), eqZeroLit (E - MvPolynomial.C r₂)] := by
  rw [conjEntailsClause_iff]
  intro α hα
  rw [satClause_iff]
  have h0 := (satLit_eqZeroLit α _).mp ((satConj_iff _ _).mp hα _ (List.mem_cons_self ..))
  rw [quadratic_factor_identity hp ha hfac E, map_mul, map_mul, MvPolynomial.eval_C] at h0
  rcases mul_eq_zero.mp h0 with h1 | h2
  · rcases mul_eq_zero.mp h1 with ha0 | hr1
    · exact absurd ha0 ha
    · exact ⟨eqZeroLit (E - MvPolynomial.C r₁), by simp, (satLit_eqZeroLit α _).mpr hr1⟩
  · exact ⟨eqZeroLit (E - MvPolynomial.C r₂), by simp, (satLit_eqZeroLit α _).mpr h2⟩

/-- When `factorQuadraticRoots hp a b c = none` (non-square discriminant), the quadratic
equation `a * E^2 + b * E + c = 0` is unsatisfiable over `ZMod p`. -/
public theorem quadratic_unsat_of_nonSquare {σ : Type*} {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {a b c : ZMod p}
    (hnone : factorQuadraticRoots hp a b c = none)
    (E : MvPolynomial σ (ZMod p)) :
    ¬ ConjSat [eqZeroLit (MvPolynomial.C a * E ^ 2 + MvPolynomial.C b * E + MvPolynomial.C c)] := by
  have hts_none : tonelliShanks p hp (b ^ 2 - 4 * a * c) = none := by
    unfold factorQuadraticRoots at hnone
    cases hts : tonelliShanks p hp (b ^ 2 - 4 * a * c) with
    | none => rfl
    | some d => rw [hts] at hnone; exact nomatch hnone
  have hnsq : ¬ IsSquare (b ^ 2 - 4 * a * c) := by
    intro hsq
    have hsome := (tonelliShanks_isSome_iff hp _).mpr hsq
    rw [hts_none] at hsome
    exact nomatch hsome
  rw [conjSat_iff]
  rintro ⟨α, hα⟩
  have h0 := (satLit_eqZeroLit α _).mp ((satConj_iff _ _).mp hα _ (List.mem_cons_self ..))
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C] at h0
  apply hnsq
  refine ⟨2 * a * MvPolynomial.eval α E + b, ?_⟩
  linear_combination -4 * a * h0

end TonelliShanksAndQuadratic

section ExtendedNonOverflowing

variable {σ : Type*}

/-- Extended Non-overflowing Linear Constraints Rule (`main.tex:910-914`):
for ANY polynomial `W` (linear or non-linear, bounded or unbounded) and integer linear
expressions `E₁, E₂` such that `-p + 1 ≤ L(E₁ - E₂)` and `U(E₁ - E₂) ≤ p - 1`,
`W + E₁ = 0` and `W + E₂ = 0` in `ZMod p` imply `(E₁ - E₂)(canonicalLift α) = 0` in `ℤ`. -/
public theorem extended_nonOverflowing_rule_sound {p : ℕ} [NeZero p]
    (W : MvPolynomial σ (ZMod p)) (E₁ E₂ : IntLinExpr σ)
    (B : VarBounds σ) (α : σ → ZMod p)
    (hB : SatisfiesBounds B (canonicalLift α))
    (hno : IsNonOverflowing p B (E₁.sub E₂))
    (h1 : MvPolynomial.eval α (W + E₁.toMvPoly p) = 0)
    (h2 : MvPolynomial.eval α (W + E₂.toMvPoly p) = 0) :
    (E₁.sub E₂).evalInt (canonicalLift α) = 0 := by
  have hdiff_mod : MvPolynomial.eval α ((E₁.sub E₂).toMvPoly p) = 0 := by
    rw [IntLinExpr.toMvPoly_sub, map_sub]
    rw [map_add] at h1 h2
    linear_combination h1 - h2
  exact (evalInt_eq_zero_iff_of_nonOverflowing hno hB).mp hdiff_mod

/-- Variables of Example 7 (`main.tex:861-902`): `Sum.inl 0` is `in₁`, `Sum.inl 1` is `in₂`,
`Sum.inr (Sum.inl j)` is `xⱼ`, and `Sum.inr (Sum.inr j)` is `yⱼ`. -/
public abbrev Ex7Var (n : ℕ) : Type := Fin 2 ⊕ Fin n ⊕ Fin n

/-- Variable bounds in Example 7 (`main.tex:861-902`): `in₁, in₂ ∈ [0, p - 1]` and
`xⱼ, yⱼ ∈ [0, 1]`. -/
public def ex7Bounds (n p : ℕ) : VarBounds (Ex7Var n) :=
  ⟨fun _ ↦ 0,
   fun v ↦ match v with
     | Sum.inl _ => (p : ℤ) - 1
     | Sum.inr (Sum.inl (_ : Fin n)) => 1
     | Sum.inr (Sum.inr (_ : Fin n)) => 1⟩

/-- The linear expression `in₁ + in₂ - ∑ 2^j xⱼ` from Example 7 (`main.tex:888, 896`). -/
public noncomputable def ex7IndividualExpr (n : ℕ) : IntLinExpr (Ex7Var n) :=
  ⟨0, Finsupp.single (Sum.inl 0) 1 + Finsupp.single (Sum.inl 1) 1 -
      ∑ j : Fin n, Finsupp.single (Sum.inr (Sum.inl j)) ((2 : ℤ) ^ j.val)⟩

/-- The difference expression `∑ 2^j xⱼ - ∑ 2^j yⱼ` from Example 7 (`main.tex:898`). -/
public noncomputable def ex7DiffExpr (n : ℕ) : IntLinExpr (Ex7Var n) :=
  ⟨0, (∑ j : Fin n, Finsupp.single (Sum.inr (Sum.inl j)) ((2 : ℤ) ^ j.val)) -
      (∑ j : Fin n, Finsupp.single (Sum.inr (Sum.inr j)) ((2 : ℤ) ^ j.val))⟩

private lemma finsupp_finset_sum_apply {α ι β : Type*} [AddCommMonoid β]
    (s : Finset ι) (g : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi _ => simp [Finset.sum_insert hi]

private lemma sum_two_pow_fin (n : ℕ) :
    ∑ j : Fin n, (2 : ℤ) ^ j.val = (2 : ℤ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, pow_succ', ← Finset.mul_sum]
    rw [ih]
    ring

/-- Example 7 (`main.tex:896`): even when `p > 2 ^ n - 1`, the individual equation
`in₁ + in₂ - ∑ 2^j xⱼ = 0` fails the non-overflowing test because `in₁ + in₂` has upper
bound `2 * (p - 1) > p - 1`. -/
public theorem example7_individual_overflows {n p : ℕ} [Fact p.Prime] :
    ¬ IsNonOverflowing p (ex7Bounds n p) (ex7IndividualExpr n) := by
  rw [isNonOverflowing_iff]
  intro hno
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- Evaluate at `in₁ = in₂ = p - 1` and `xⱼ = 0`, which satisfies `ex7Bounds n p`.
  let β : Ex7Var n → ℤ := fun v ↦
    match v with
    | Sum.inl _ => (p : ℤ) - 1
    | Sum.inr _ => 0
  have hβ : SatisfiesBounds (ex7Bounds n p) β := (satisfiesBounds_iff _ _).mpr fun v ↦ by
    rcases v with k | (j | j)
    · simp only [ex7Bounds, β]; omega
    · simp only [ex7Bounds, β]; omega
    · simp only [ex7Bounds, β]; omega
  have hle : (ex7IndividualExpr n).evalInt β ≤ exprUpper (ex7Bounds n p) (ex7IndividualExpr n) :=
    (evalInt_mem_exprBounds hβ (ex7IndividualExpr n)).2
  have heval : (ex7IndividualExpr n).evalInt β = 2 * ((p : ℤ) - 1) := by
    rw [IntLinExpr.evalInt_eq, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    simp only [ex7IndividualExpr, zero_add, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
      finsupp_finset_sum_apply, Finsupp.single_apply, β]
    simp
    ring
  have := hno.2
  omega

/-- Example 7 (`main.tex:898-900`): the difference `∑ 2^j xⱼ - ∑ 2^j yⱼ` passes the
non-overflowing test whenever `2 ^ n - 1 < p`. -/
public theorem example7_difference_nonOverflowing {n p : ℕ} (hp : 2 ^ n - 1 < p) :
    IsNonOverflowing p (ex7Bounds n p) (ex7DiffExpr n) := by
  rw [isNonOverflowing_iff]
  have h2n_lt : (2 : ℤ) ^ n - 1 < (p : ℤ) := by
    have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hcast : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
    omega
  -- Compute `exprLower` and `exprUpper` via witness assignments matching exact interval endpoints.
  have hcoeffs_apply : ∀ v : Ex7Var n,
      (ex7DiffExpr n).coeffs v =
        match v with
        | Sum.inl _ => 0
        | Sum.inr (Sum.inl j) => (2 : ℤ) ^ j.val
        | Sum.inr (Sum.inr j) => -((2 : ℤ) ^ j.val) := by
    intro v
    simp only [ex7DiffExpr, Finsupp.coe_sub, Pi.sub_apply, finsupp_finset_sum_apply]
    rcases v with k | (j | j)
    · simp
    · simp [Finsupp.single_apply]
    · simp [Finsupp.single_apply]
  have hlo_eq : exprLower (ex7Bounds n p) (ex7DiffExpr n) = -((2 : ℤ) ^ n - 1) := by
    let βlo : Ex7Var n → ℤ := fun v ↦
      match v with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 0
      | Sum.inr (Sum.inr _) => 1
    have heq : exprLower (ex7Bounds n p) (ex7DiffExpr n) = (ex7DiffExpr n).evalInt βlo := by
      rw [exprLower_eq, IntLinExpr.evalInt_eq]
      simp only [Finsupp.sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hcoeffs_apply v]
      rcases v with k | (j | j)
      · simp [ex7Bounds, βlo]
      · have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ j.val := by positivity
        simp [ex7Bounds, βlo, hpos]
      · have hpos : (0 : ℤ) < (2 : ℤ) ^ j.val := by positivity
        have hnot : ¬ (0 : ℤ) ≤ -((2 : ℤ) ^ j.val) := by omega
        simp only [ex7Bounds, βlo, hnot, ↓reduceIte, mul_one]
    rw [heq, IntLinExpr.evalInt_eq, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    simp only [ex7DiffExpr, zero_add]
    have hsum_val :
        ∑ v : Ex7Var n, (ex7DiffExpr n).coeffs v * βlo v = -((2 : ℤ) ^ n - 1) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [hcoeffs_apply, βlo, mul_zero, mul_one, Finset.sum_const_zero, zero_add,
        Finset.sum_neg_distrib, sum_two_pow_fin]
    simpa [ex7DiffExpr] using hsum_val
  have hhi_eq : exprUpper (ex7Bounds n p) (ex7DiffExpr n) = (2 : ℤ) ^ n - 1 := by
    let βhi : Ex7Var n → ℤ := fun v ↦
      match v with
      | Sum.inl _ => 0
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr _) => 0
    have heq : exprUpper (ex7Bounds n p) (ex7DiffExpr n) = (ex7DiffExpr n).evalInt βhi := by
      rw [exprUpper_eq, IntLinExpr.evalInt_eq]
      simp only [Finsupp.sum]
      congr 1
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hcoeffs_apply v]
      rcases v with k | (j | j)
      · simp [ex7Bounds, βhi]
      · have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ j.val := by positivity
        simp [ex7Bounds, βhi, hpos]
      · have hpos : (0 : ℤ) < (2 : ℤ) ^ j.val := by positivity
        have hnot : ¬ (0 : ℤ) ≤ -((2 : ℤ) ^ j.val) := by omega
        simp only [ex7Bounds, βhi, hnot, ↓reduceIte, mul_zero]
    rw [heq, IntLinExpr.evalInt_eq, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
    simp only [ex7DiffExpr, zero_add]
    have hsum_val :
        ∑ v : Ex7Var n, (ex7DiffExpr n).coeffs v * βhi v = (2 : ℤ) ^ n - 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [hcoeffs_apply, βhi, mul_zero, mul_one, Finset.sum_const_zero, zero_add, add_zero,
        sum_two_pow_fin]
    simpa [ex7DiffExpr] using hsum_val
  exact ⟨by omega, by omega⟩

/-- Example 7 (`main.tex:861-902`): the constraint system with `in₁ + in₂ = ∑ 2^j xⱼ`,
`in₁ + in₂ = ∑ 2^j yⱼ`, binary bits `xⱼ, yⱼ ∈ {0, 1}`, and `xᵢ ≠ yᵢ` is unsatisfiable
over `ZMod p` whenever `2 ^ n - 1 < p`. -/
public theorem example7_unsat {n p : ℕ} [Fact p.Prime] (hp : 2 ^ n - 1 < p) (i : Fin n) :
    let vIn1 : Ex7Var n := Sum.inl 0
    let vIn2 : Ex7Var n := Sum.inl 1
    let vX : Fin n → Ex7Var n := fun j ↦ Sum.inr (Sum.inl j)
    let vY : Fin n → Ex7Var n := fun j ↦ Sum.inr (Sum.inr j)
    ¬ ∃ α : Ex7Var n → ZMod p,
        (∀ j : Fin n, α (vX j) * (α (vX j) - 1) = 0) ∧
        (∀ j : Fin n, α (vY j) * (α (vY j) - 1) = 0) ∧
        α vIn1 + α vIn2 = ∑ j : Fin n, ((2 : ZMod p) ^ j.val) * α (vX j) ∧
        α vIn1 + α vIn2 = ∑ j : Fin n, ((2 : ZMod p) ^ j.val) * α (vY j) ∧
        α (vX i) ≠ α (vY i) := by
  intro vIn1 vIn2 vX vY
  rintro ⟨α, hxb, hyb, hsumX, hsumY, hne⟩
  have hx_bound : ∀ j : Fin n, 0 ≤ canonicalLift α (vX j) ∧ canonicalLift α (vX j) ≤ 1 := by
    intro j
    rw [canonicalLift_eq]
    rcases mul_eq_zero.mp (hxb j) with h0 | h1
    · simp [h0]
    · have h1' : α (vX j) = 1 := sub_eq_zero.mp h1
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      simp only [h1', ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1]
      omega
  have hy_bound : ∀ j : Fin n, 0 ≤ canonicalLift α (vY j) ∧ canonicalLift α (vY j) ≤ 1 := by
    intro j
    rw [canonicalLift_eq]
    rcases mul_eq_zero.mp (hyb j) with h0 | h1
    · simp [h0]
    · have h1' : α (vY j) = 1 := sub_eq_zero.mp h1
      have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
      simp only [h1', ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp1]
      omega
  have hbx := binary_sum_bounds hx_bound
  have hby := binary_sum_bounds hy_bound
  have h2n_lt : (2 : ℤ) ^ n - 1 < (p : ℤ) := by
    have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hcast : ((2 ^ n : ℕ) : ℤ) = (2 : ℤ) ^ n := by push_cast; rfl
    omega
  have hdiff_cast :
      ((∑ j : Fin n, (2 : ℤ) ^ j.val * canonicalLift α (vX j) -
        ∑ j : Fin n, (2 : ℤ) ^ j.val * canonicalLift α (vY j) : ℤ) : ZMod p) = 0 := by
    push_cast
    simp only [canonicalLift_eq, Int.cast_natCast, ZMod.natCast_zmod_val, ← hsumX, ← hsumY,
      sub_self]
  have hdiff_int :
      ∑ j : Fin n, (2 : ℤ) ^ j.val * canonicalLift α (vX j) -
      ∑ j : Fin n, (2 : ℤ) ^ j.val * canonicalLift α (vY j) = 0 := by
    refine (nonOverflowing_eq_zero_iff (Fact.out : p.Prime).pos ?_ ?_).mp hdiff_cast
    · linarith
    · linarith
  have heq_bits := binary_representation_unique hx_bound hy_bound (sub_eq_zero.mp hdiff_int)
  have hval_eq : (α (vX i)).val = (α (vY i)).val := by
    have := congrFun heq_bits i
    simp only [canonicalLift_eq] at this
    omega
  exact hne ((ZMod.val_injective p) hval_eq)

end ExtendedNonOverflowing

end Papers.arxiv_2604_26709

end
