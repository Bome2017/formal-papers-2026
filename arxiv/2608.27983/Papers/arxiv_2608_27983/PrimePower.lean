module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel Seress,
"On the number of $2$-dice games with prime power dice-size",
arXiv:2608.27983 (v1), https://arxiv.org/abs/2608.27983.
Original paper copyright (c) 2026 Daniel Seress, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_27983.BinomialBounds
public import Papers.arxiv_2608_27983.GallianRusin

/-!
# Prime-Power $2$-Dice Games: Factorization, Combinatorial Count, and Bounds

This module formalizes the prime-power $2$-dice game classification, exact combinatorial
enumeration, and rational and real upper and lower bounds from Daniel Seress,
*"On the number of $2$-dice games with prime power dice-size"* (`arXiv:2608.27983v1`), proved in
standard Lean axioms.

For a prime power $m = p^k$, the divisors $d > 1$ of $p^k$ are $p, p^2, \dots, p^k$. Combining the
Gallian–Rusin characterization of solution dice (`Combinatorics.exists_isSolution_poly_iff`),
cyclotomic factorization and exponent uniqueness
(`Combinatorics.exists_prod_cyclotomic_of_roots_pow_eq_one`,
`Combinatorics.eq_of_prod_cyclotomic_pow_eq`), and the positivity properties of prime-power
cyclotomic polynomials (`Combinatorics.coeff_cyclotomic_prime_pow_nonneg`,
`Combinatorics.eval_one_cyclotomic_prime_pow_pos`), we construct an explicit bijection between
sum-standard $2$-dice games of dice-size $p^k$ and balanced ternary exponent tuples
$u : \mathrm{Fin}\,k \to \mathrm{Fin}\,3$ satisfying $\sum_{j=0}^{k-1} u(j) = k$. Under this
correspondence, the constant-$1$ tuple corresponds uniquely to the standard $2$-dice game, yielding
the prime-independent count
$$S(2, p^k) = \sum_{l=1}^{\lfloor k/2 \rfloor} \binom{2l}{l} \binom{k}{2l}
  = \sum_{l=1}^{\lfloor k/2 \rfloor} \frac{k!}{l!^2 (k - 2l)!}$$
together with the non-strict bounds for $k \ge 2$ and strict two-sided bounds
$$\frac{3^k + (-1)^k - 2}{2k} < S(2, p^k) < \frac{3^k + (-1)^k - 2}{4}$$
for $k \ge 4$. We also record small-exponent evaluations ($k = 1, 2, 3, 4$), sharpness of the
threshold $k \ge 4$, and verification on the classical $6$-sided Sicherman dice pair.

## Main declarations

* `Combinatorics.divisors_prime_pow_erase_one`: description of
  $(p^k).\mathrm{divisors}.\mathrm{erase}\,1$ as $\{p^1, \dots, p^k\}$.
* `Combinatorics.sumStandardPrimePowTwoGameEquiv`: explicit equivalence between sum-standard
  $2$-dice games of dice-size $p^k$ and balanced ternary exponent tuples
  $\{ u : \mathrm{Fin}\,k \to \mathrm{Fin}\,3 \mid \sum_j u(j) = k \}$.
* `Combinatorics.sumStandardPrimePowTwoGameEquiv_isStandard_iff`,
  `Combinatorics.poly_zero_eq_poly_one_iff_isStandard_of_prime_pow`: characterization of the
  standard game via the constant-$1$ exponent tuple and equality of the two dice polynomials.
* `Combinatorics.nonstandardPrimePowTwoGameEquiv`: restricted equivalence between nonstandard
  sum-standard $2$-dice games of dice-size $p^k$ and non-constant-$1$ balanced ternary tuples.
* `Combinatorics.nonstandardSolutionCount_two_prime_pow`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_eq_sum`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_eq_sum_factorial`: exact combinatorial and
  factorial sum formulas for $S(2, p^k)$.
* `Combinatorics.nonstandardSolutionCount_two_prime_pow_indep`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_bounds_rat`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_bounds_real`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_le_bounds_rat`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_le_bounds_real`: prime-independence and
  sharp two-sided bounds for $S(2, p^k)$.
* `Combinatorics.nonstandardSolutionCount_two_prime`,
  `Combinatorics.nonstandardSolutionCount_two_prime_sq`,
  `Combinatorics.nonstandardSolutionCount_two_prime_cube`,
  `Combinatorics.nonstandardSolutionCount_two_sixteen`,
  `Combinatorics.nonstandardSolutionCount_two_eightyOne`: special-case and concrete prime-power
  evaluations of $S(2, p^k)$.
* `Combinatorics.nonstandardSolutionCount_two_prime_sq_eq_upper_rat`,
  `Combinatorics.nonstandardSolutionCount_two_prime_cube_eq_upper_rat`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_lt_upper_rat_iff`: sharpness of the
  hypothesis $4 \le k$ for the strict upper bound.
* `Combinatorics.sichermanDieOne`, `Combinatorics.sichermanDieTwo`,
  `Combinatorics.isSumStandard_sicherman`: the classical $6$-sided Sicherman dice and verification
  that they form a nonstandard sum-standard $2$-dice game of composite dice-size $6$.

## Source correspondence

* Prime-power cyclotomic factorization and balanced ternary bijection (`arXiv:2608.27983v1`,
  Theorem 0.0.4 proof, lines 89–95): `Combinatorics.divisors_prime_pow_erase_one`,
  `Combinatorics.sumStandardPrimePowTwoGameEquiv`,
  `Combinatorics.shiftedPoly_dice_zero_sumStandardPrimePowTwoGameEquiv_symm`,
  `Combinatorics.shiftedPoly_dice_one_sumStandardPrimePowTwoGameEquiv_symm`,
  `Combinatorics.shiftedPoly_dice_zero_eq_prod_cyclotomic`,
  `Combinatorics.shiftedPoly_dice_one_eq_prod_cyclotomic`,
  `Combinatorics.sumStandardPrimePowTwoGameEquiv_isStandard_iff`,
  `Combinatorics.poly_zero_eq_poly_one_iff_isStandard_of_prime_pow`,
  `Combinatorics.nonstandardPrimePowTwoGameEquiv`.
* Exact non-closed combinatorial formula (`arXiv:2608.27983v1`, line 35 and line 97):
  `Combinatorics.nonstandardSolutionCount_two_prime_pow`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_eq_sum`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_eq_sum_factorial`.
* Theorem 0.0.4, small-exponent values, and non-strict $k \ge 2$ bounds (`arXiv:2608.27983v1`,
  lines 80–87, 114, 125): `Combinatorics.nonstandardSolutionCount_two_prime_pow_indep`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_bounds_rat`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_bounds_real`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_le_bounds_rat`,
  `Combinatorics.nonstandardSolutionCount_two_prime_pow_le_bounds_real`,
  `Combinatorics.nonstandardSolutionCount_two_prime`,
  `Combinatorics.nonstandardSolutionCount_two_prime_sq`,
  `Combinatorics.nonstandardSolutionCount_two_prime_cube`.

## Formalization Notes

None.
-/

public section

namespace Combinatorics

/-! ### Prime-power divisors and cyclotomic product helpers -/

/-- For a prime `p` and exponent `k`, the divisors `d > 1` of `p ^ k` are the prime powers `p ^ j`
for `1 ≤ j ≤ k`. -/
theorem divisors_prime_pow_erase_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).divisors.erase 1 = (Finset.Icc 1 k).image (p ^ ·) := by
  ext d
  rw [Finset.mem_erase, Nat.mem_divisors_prime_pow hp, Finset.mem_image]
  constructor
  · rintro ⟨hd1, j, hjk, rfl⟩
    have hj0 : j ≠ 0 := by rintro rfl; exact hd1 rfl
    exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, hjk⟩, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    exact ⟨(Nat.one_lt_pow (by omega) hp.one_lt).ne', j, hj.2, rfl⟩

private lemma prod_divisors_prime_pow_erase_one {M : Type*} [CommMonoid M] {p : ℕ} (hp : p.Prime)
    (k : ℕ) (f : ℕ → M) :
    ∏ d ∈ (p ^ k).divisors.erase 1, f d = ∏ j : Fin k, f (p ^ ((j : ℕ) + 1)) := by
  symm
  rw [divisors_prime_pow_erase_one hp k,
    Finset.prod_image (Nat.pow_right_injective hp.two_le).injOn]
  refine Finset.prod_bij (fun (j : Fin k) _ ↦ (j : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro j _
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j₁ _ j₂ _ h
    exact Fin.ext (by omega)
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hm.1⟩
  · intro _ _
    rfl

private lemma eq_of_prod_cyclotomic_prime_pow_eq {p k : ℕ} (hp : p.Prime) {e₁ e₂ : Fin k → ℕ}
    (h : ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ e₁ j =
      ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ e₂ j) :
    ∀ j : Fin k, e₁ j = e₂ j := by
  let extendExp : (Fin k → ℕ) → ℕ → ℕ := fun e d ↦
    ∑ i : Fin k, if d = p ^ ((i : ℕ) + 1) then e i else 0
  have hext_at : ∀ (e : Fin k → ℕ) (j : Fin k), extendExp e (p ^ ((j : ℕ) + 1)) = e j := by
    intro e j
    dsimp only [extendExp]
    have hiff : ∀ i : Fin k, (p ^ ((j : ℕ) + 1) = p ^ ((i : ℕ) + 1)) ↔ i = j := fun i ↦ by
      rw [(Nat.pow_right_injective hp.two_le).eq_iff, add_left_inj, Fin.ext_iff, eq_comm]
    simp_rw [hiff]
    simp
  have hprod : ∀ e : Fin k → ℕ,
      ∏ d ∈ (p ^ k).divisors.erase 1, (Polynomial.cyclotomic d ℤ) ^ extendExp e d =
        ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ e j := by
    intro e
    rw [prod_divisors_prime_pow_erase_one hp k]
    refine Finset.prod_congr rfl fun j _ ↦ by rw [hext_at]
  have hs_pos : ∀ d ∈ (p ^ k).divisors.erase 1, 0 < d := fun d hd ↦
    Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd).2
  have heq := eq_of_prod_cyclotomic_pow_eq hs_pos (e₁ := extendExp e₁) (e₂ := extendExp e₂)
    (by rw [hprod, hprod, h])
  intro j
  have hmem : p ^ ((j : ℕ) + 1) ∈ (p ^ k).divisors.erase 1 := by
    rw [divisors_prime_pow_erase_one hp k]
    exact Finset.mem_image.mpr ⟨(j : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hj := heq (p ^ ((j : ℕ) + 1)) hmem
  rwa [hext_at, hext_at] at hj

private lemma coeff_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (hf : ∀ i ∈ s, ∀ m : ℕ, 0 ≤ (f i).coeff m) :
    ∀ m : ℕ, 0 ≤ (∏ i ∈ s, f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro m
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> omega
  | @insert a s ha ih =>
    intro m
    rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (hf a (Finset.mem_insert_self a s) x.1)
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) x.2)

private lemma coeff_pow_nonneg {P : Polynomial ℤ} (hP : ∀ m : ℕ, 0 ≤ P.coeff m) (n : ℕ) :
    ∀ m : ℕ, 0 ≤ (P ^ n).coeff m := by
  have hprod := coeff_prod_nonneg (Finset.range n) (fun _ ↦ P) (fun _ _ ↦ hP)
  simpa using hprod

private lemma eval_one_prod_cyclotomic_prime_pow {p k : ℕ} (hp : p.Prime) (e : Fin k → ℕ) :
    (∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ e j).eval 1 =
      ((p ^ ∑ j : Fin k, e j : ℕ) : ℤ) := by
  rw [Polynomial.eval_prod]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin k)),
      ((Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ e j).eval 1 = (p : ℤ) ^ e j := by
    intro j _
    rw [Polynomial.eval_pow, eval_one_cyclotomic_prime_pow_pos hp (by omega)]
  rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum, Nat.cast_pow]

private noncomputable def dieOfPrimePowExp {p k : ℕ} (hp : p.Prime) (e : Fin k → ℕ) : Die :=
  let R : Polynomial ℤ := ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ e j
  have hR_nonneg : ∀ m : ℕ, 0 ≤ R.coeff m :=
    coeff_prod_nonneg Finset.univ _ fun j _ ↦
      coeff_pow_nonneg (coeff_cyclotomic_prime_pow_nonneg hp (by omega)) (e j)
  Die.ofPoly (Polynomial.X * R)
    (fun m ↦ by
      cases m with
      | zero => simp
      | succ m => simpa using hR_nonneg m)
    (Polynomial.coeff_X_mul_zero R)

private lemma shiftedPoly_dieOfPrimePowExp {p k : ℕ} (hp : p.Prime) (e : Fin k → ℕ) :
    (dieOfPrimePowExp hp e).shiftedPoly =
      ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ e j := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
  rw [Die.X_mul_shiftedPoly, dieOfPrimePowExp, Die.poly_ofPoly]

private lemma size_dieOfPrimePowExp {p k : ℕ} (hp : p.Prime) {e : Fin k → ℕ}
    (he : ∑ j : Fin k, e j = k) :
    (dieOfPrimePowExp hp e).size = p ^ k := by
  rw [dieOfPrimePowExp, Die.size_ofPoly, Polynomial.eval_mul, Polynomial.eval_X, one_mul,
    eval_one_prod_cyclotomic_prime_pow hp e, he, Int.toNat_natCast]

private lemma sum_two_sub_eq_of_sum_eq {k : ℕ} {u : Fin k → Fin 3}
    (hu : ∑ j : Fin k, (u j : ℕ) = k) :
    ∑ j : Fin k, (2 - (u j : ℕ)) = k := by
  have hadd : (∑ j : Fin k, (2 - (u j : ℕ))) + ∑ j : Fin k, (u j : ℕ) = 2 * k := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ j ∈ (Finset.univ : Finset (Fin k)), 2 - (u j : ℕ) + (u j : ℕ) = 2 := by
      intro j _
      have hlt : (u j : ℕ) < 3 := (u j).isLt
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  omega

private noncomputable def primePowTwoGameOfTuple {p : ℕ} (hp : p.Prime) (k : ℕ)
    (u : { u : Fin k → Fin 3 // ∑ j : Fin k, (u j : ℕ) = k }) :
    { G : DiceGame 2 (p ^ k) // G.IsSumStandard } := by
  refine ⟨DiceGame.ofPair
    (dieOfPrimePowExp hp (fun j ↦ (u.1 j : ℕ)))
    (dieOfPrimePowExp hp (fun j ↦ 2 - (u.1 j : ℕ)))
    (size_dieOfPrimePowExp hp u.2)
    (size_dieOfPrimePowExp hp (sum_two_sub_eq_of_sum_eq u.2)), ?_⟩
  rw [DiceGame.isSumStandard_two_iff_mul_shiftedPoly_eq, DiceGame.ofPair_dice_zero,
    DiceGame.ofPair_dice_one, shiftedPoly_dieOfPrimePowExp, shiftedPoly_dieOfPrimePowExp,
    ← Finset.prod_mul_distrib,
    Die.shiftedPoly_standard_eq_prod_cyclotomic (Nat.one_le_pow k p hp.pos),
    prod_divisors_prime_pow_erase_one hp k, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pow_add]
  congr 1
  have hlt : (u.1 j : ℕ) < 3 := (u.1 j).isLt
  omega

private lemma exists_cyclotomic_exp_of_isSumStandard {p k : ℕ} (hp : p.Prime)
    {G : DiceGame 2 (p ^ k)} (hG : G.IsSumStandard) (i : Fin 2) :
    ∃ e : Fin k → ℕ, (G.dice i).shiftedPoly =
      ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ e j := by
  have hm : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
  have hsol : (G.dice i).IsSolution 2 (p ^ k) :=
    (Die.isSolution_def _ 2 (p ^ k)).mpr ⟨G, hG, i, rfl⟩
  obtain ⟨_, hP_mon, hP_eval1, Q, hPQ, hroots⟩ :=
    (exists_isSolution_poly_iff hm (G.dice i).poly).mp ⟨2, G.dice i, hsol, rfl⟩
  have hsh_eq_Q : (G.dice i).shiftedPoly = Q := by
    apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
    rw [Die.X_mul_shiftedPoly, hPQ]
  rw [← hsh_eq_Q] at hPQ hroots
  have hsh_mon : (G.dice i).shiftedPoly.Monic :=
    Polynomial.monic_X.of_mul_monic_left (hPQ ▸ hP_mon)
  have hsh_eval1 : (G.dice i).shiftedPoly.eval 1 ≠ 0 := by
    rw [Die.eval_one_shiftedPoly, G.size_dice]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨e, he⟩ := exists_prod_cyclotomic_of_roots_pow_eq_one hm hsh_mon hsh_eval1 hroots
  refine ⟨fun j ↦ e (p ^ ((j : ℕ) + 1)), ?_⟩
  rw [he, prod_divisors_prime_pow_erase_one hp k]

private lemma primePowTwoGameOfTuple_bijective {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Function.Bijective (primePowTwoGameOfTuple hp k) := by
  constructor
  · intro u₁ u₂ h
    have hd0 : ((primePowTwoGameOfTuple hp k u₁).1.dice 0).shiftedPoly =
        ((primePowTwoGameOfTuple hp k u₂).1.dice 0).shiftedPoly := by
      rw [h]
    dsimp only [primePowTwoGameOfTuple] at hd0
    rw [DiceGame.ofPair_dice_zero, DiceGame.ofPair_dice_zero,
      shiftedPoly_dieOfPrimePowExp, shiftedPoly_dieOfPrimePowExp] at hd0
    have heq := eq_of_prod_cyclotomic_prime_pow_eq hp hd0
    exact Subtype.ext (funext fun j ↦ Fin.ext (heq j))
  · rintro ⟨G, hG⟩
    have hm : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    obtain ⟨a, ha⟩ := exists_cyclotomic_exp_of_isSumStandard hp hG 0
    obtain ⟨b, hb⟩ := exists_cyclotomic_exp_of_isSumStandard hp hG 1
    have hmul : ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ (a j + b j) =
        ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ 2 := by
      have hsq := DiceGame.mul_shiftedPoly_eq_prod_cyclotomic_sq hm hG
      rw [ha, hb, ← Finset.prod_mul_distrib, prod_divisors_prime_pow_erase_one hp k] at hsq
      rw [← hsq]
      exact Finset.prod_congr rfl fun j _ ↦ pow_add _ (a j) (b j)
    have hab : ∀ j : Fin k, a j + b j = 2 := eq_of_prod_cyclotomic_prime_pow_eq hp hmul
    have hsum_a : ∑ j : Fin k, a j = k := by
      have hev := congrArg (Polynomial.eval 1) ha
      rw [Die.eval_one_shiftedPoly, G.size_dice 0, eval_one_prod_cyclotomic_prime_pow hp a,
        Nat.cast_inj] at hev
      exact Nat.pow_right_injective hp.two_le hev.symm
    let u : { u : Fin k → Fin 3 // ∑ j : Fin k, (u j : ℕ) = k } :=
      ⟨fun j ↦ ⟨a j, by have := hab j; omega⟩, hsum_a⟩
    refine ⟨u, Subtype.ext ?_⟩
    refine DiceGame.ext (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
    · apply Die.shiftedPoly_injective
      dsimp only [primePowTwoGameOfTuple, u]
      rw [DiceGame.ofPair_dice_zero, shiftedPoly_dieOfPrimePowExp, ha]
    · apply Die.shiftedPoly_injective
      dsimp only [primePowTwoGameOfTuple, u]
      rw [DiceGame.ofPair_dice_one, shiftedPoly_dieOfPrimePowExp, hb]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj := hab j
      congr 1
      omega

/-! ### Prime-power $2$-dice game bijection and standard-game characterization -/

/-- Explicit equivalence between sum-standard `2`-dice games of prime-power dice-size `p ^ k` and
balanced ternary exponent tuples `u : Fin k → Fin 3` satisfying `∑ j, (u j : ℕ) = k`. -/
noncomputable def sumStandardPrimePowTwoGameEquiv {p : ℕ} (hp : p.Prime) (k : ℕ) :
    { G : DiceGame 2 (p ^ k) // G.IsSumStandard } ≃
      { u : Fin k → Fin 3 // ∑ j : Fin k, (u j : ℕ) = k } :=
  (Equiv.ofBijective (primePowTwoGameOfTuple hp k) (primePowTwoGameOfTuple_bijective hp k)).symm

@[simp]
theorem shiftedPoly_dice_zero_sumStandardPrimePowTwoGameEquiv_symm {p : ℕ} (hp : p.Prime) (k : ℕ)
    (u : { u : Fin k → Fin 3 // ∑ j : Fin k, (u j : ℕ) = k }) :
    (((sumStandardPrimePowTwoGameEquiv hp k).symm u).1.dice 0).shiftedPoly =
      ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ (u.1 j : ℕ) := by
  change ((primePowTwoGameOfTuple hp k u).1.dice 0).shiftedPoly = _
  dsimp only [primePowTwoGameOfTuple]
  rw [DiceGame.ofPair_dice_zero, shiftedPoly_dieOfPrimePowExp]

@[simp]
theorem shiftedPoly_dice_one_sumStandardPrimePowTwoGameEquiv_symm {p : ℕ} (hp : p.Prime) (k : ℕ)
    (u : { u : Fin k → Fin 3 // ∑ j : Fin k, (u j : ℕ) = k }) :
    (((sumStandardPrimePowTwoGameEquiv hp k).symm u).1.dice 1).shiftedPoly =
      ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^ (2 - (u.1 j : ℕ)) := by
  change ((primePowTwoGameOfTuple hp k u).1.dice 1).shiftedPoly = _
  dsimp only [primePowTwoGameOfTuple]
  rw [DiceGame.ofPair_dice_one, shiftedPoly_dieOfPrimePowExp]

/-- In any sum-standard `2`-dice game `G` of prime-power dice-size `p ^ k`, the shifted polynomial
of the first die factors as $\prod_{j=0}^{k-1} \Phi_{p^{j+1}}(X)^{u(j)}$ where `u` is the balanced
ternary tuple assigned to `G` by `sumStandardPrimePowTwoGameEquiv`. -/
theorem shiftedPoly_dice_zero_eq_prod_cyclotomic {p : ℕ} (hp : p.Prime) {k : ℕ}
    (G : { G : DiceGame 2 (p ^ k) // G.IsSumStandard }) :
    (G.1.dice 0).shiftedPoly =
      ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^
        ((sumStandardPrimePowTwoGameEquiv hp k G).1 j : ℕ) := by
  conv_lhs => rw [← (sumStandardPrimePowTwoGameEquiv hp k).symm_apply_apply G]
  exact shiftedPoly_dice_zero_sumStandardPrimePowTwoGameEquiv_symm hp k _

/-- In any sum-standard `2`-dice game `G` of prime-power dice-size `p ^ k`, the shifted polynomial
of the second die factors as $\prod_{j=0}^{k-1} \Phi_{p^{j+1}}(X)^{2 - u(j)}$ where `u` is the
balanced ternary tuple assigned to `G` by `sumStandardPrimePowTwoGameEquiv`. -/
theorem shiftedPoly_dice_one_eq_prod_cyclotomic {p : ℕ} (hp : p.Prime) {k : ℕ}
    (G : { G : DiceGame 2 (p ^ k) // G.IsSumStandard }) :
    (G.1.dice 1).shiftedPoly =
      ∏ j : Fin k, (Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ) ^
        (2 - ((sumStandardPrimePowTwoGameEquiv hp k G).1 j : ℕ)) := by
  conv_lhs => rw [← (sumStandardPrimePowTwoGameEquiv hp k).symm_apply_apply G]
  exact shiftedPoly_dice_one_sumStandardPrimePowTwoGameEquiv_symm hp k _

/-- Under `sumStandardPrimePowTwoGameEquiv`, a sum-standard `2`-dice game of prime-power dice-size
`p ^ k` is the standard game if and only if its balanced ternary exponent tuple is identically `1`.
-/
theorem sumStandardPrimePowTwoGameEquiv_isStandard_iff {p : ℕ} (hp : p.Prime) {k : ℕ}
    (G : { G : DiceGame 2 (p ^ k) // G.IsSumStandard }) :
    G.1.IsStandard ↔ (sumStandardPrimePowTwoGameEquiv hp k G).1 = fun _ ↦ 1 := by
  let uStd : { u : Fin k → Fin 3 // ∑ j : Fin k, (u j : ℕ) = k } := ⟨fun _ ↦ 1, by simp⟩
  have hstd_sh : (Die.standard (p ^ k)).shiftedPoly =
      ∏ j : Fin k, Polynomial.cyclotomic (p ^ ((j : ℕ) + 1)) ℤ := by
    rw [Die.shiftedPoly_standard_eq_prod_cyclotomic (Nat.one_le_pow k p hp.pos),
      prod_divisors_prime_pow_erase_one hp k]
  have hsymm_std : (sumStandardPrimePowTwoGameEquiv hp k).symm uStd =
      ⟨DiceGame.standard 2 (p ^ k), DiceGame.isSumStandard_standard 2 (p ^ k)⟩ := by
    apply Subtype.ext
    refine DiceGame.ext (funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩))
    · apply Die.shiftedPoly_injective
      rw [shiftedPoly_dice_zero_sumStandardPrimePowTwoGameEquiv_symm, DiceGame.dice_standard,
        hstd_sh]
      exact Finset.prod_congr rfl fun _ _ ↦ pow_one _
    · apply Die.shiftedPoly_injective
      rw [shiftedPoly_dice_one_sumStandardPrimePowTwoGameEquiv_symm, DiceGame.dice_standard,
        hstd_sh]
      exact Finset.prod_congr rfl fun _ _ ↦ pow_one _
  rw [DiceGame.isStandard_def]
  constructor
  · intro h
    have hGeq : G = ⟨DiceGame.standard 2 (p ^ k), DiceGame.isSumStandard_standard 2 (p ^ k)⟩ :=
      Subtype.ext h
    rw [hGeq, ← hsymm_std, Equiv.apply_symm_apply]
  · intro h
    have hu : sumStandardPrimePowTwoGameEquiv hp k G = uStd := Subtype.ext h
    have hGeq := congrArg (sumStandardPrimePowTwoGameEquiv hp k).symm hu
    rw [Equiv.symm_apply_apply, hsymm_std] at hGeq
    exact congrArg Subtype.val hGeq

/-- In a sum-standard `2`-dice game `G` of prime-power dice-size `p ^ k`, the generating polynomials
of the two dice coincide if and only if `G` is the standard game. -/
theorem poly_zero_eq_poly_one_iff_isStandard_of_prime_pow {p k : ℕ} (hp : p.Prime)
    {G : DiceGame 2 (p ^ k)} (hG : G.IsSumStandard) :
    (G.dice 0).poly = (G.dice 1).poly ↔ G.IsStandard := by
  refine ⟨fun hpoly ↦ ?_, fun hstd ↦ ?_⟩
  · have hsh : (G.dice 0).shiftedPoly = (G.dice 1).shiftedPoly := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
      rw [Die.X_mul_shiftedPoly, Die.X_mul_shiftedPoly, hpoly]
    rw [shiftedPoly_dice_zero_eq_prod_cyclotomic hp ⟨G, hG⟩,
      shiftedPoly_dice_one_eq_prod_cyclotomic hp ⟨G, hG⟩] at hsh
    have heq := eq_of_prod_cyclotomic_prime_pow_eq hp hsh
    rw [sumStandardPrimePowTwoGameEquiv_isStandard_iff hp ⟨G, hG⟩]
    funext j
    have hj := heq j
    exact Fin.ext (show ((sumStandardPrimePowTwoGameEquiv hp k ⟨G, hG⟩).1 j : ℕ) = 1 by omega)
  · rw [DiceGame.isStandard_def] at hstd
    rw [hstd, DiceGame.dice_standard, DiceGame.dice_standard]

/-- Explicit equivalence between nonstandard sum-standard `2`-dice games of prime-power dice-size
`p ^ k` and balanced ternary exponent tuples `u : Fin k → Fin 3` summing to `k` that are not
identically `1`. -/
noncomputable def nonstandardPrimePowTwoGameEquiv {p : ℕ} (hp : p.Prime) (k : ℕ) :
    { G : DiceGame 2 (p ^ k) // G.IsSumStandard ∧ ¬ G.IsStandard } ≃
      { u : Fin k → Fin 3 // (∑ j : Fin k, (u j : ℕ)) = k ∧ u ≠ fun _ ↦ 1 } where
  toFun G :=
    let u := sumStandardPrimePowTwoGameEquiv hp k ⟨G.1, G.2.1⟩
    ⟨u.1, u.2, mt (sumStandardPrimePowTwoGameEquiv_isStandard_iff hp ⟨G.1, G.2.1⟩).mpr G.2.2⟩
  invFun u :=
    let G := (sumStandardPrimePowTwoGameEquiv hp k).symm ⟨u.1, u.2.1⟩
    ⟨G.1, G.2, fun hstd ↦ u.2.2 <| by
      have h := (sumStandardPrimePowTwoGameEquiv_isStandard_iff hp G).mp hstd
      rwa [Equiv.apply_symm_apply] at h⟩
  left_inv G := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val
      ((sumStandardPrimePowTwoGameEquiv hp k).symm_apply_apply ⟨G.1, G.2.1⟩)
  right_inv u := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val
      ((sumStandardPrimePowTwoGameEquiv hp k).apply_symm_apply ⟨u.1, u.2.1⟩)

@[simp]
theorem coe_nonstandardPrimePowTwoGameEquiv_apply {p : ℕ} (hp : p.Prime) (k : ℕ)
    (G : { G : DiceGame 2 (p ^ k) // G.IsSumStandard ∧ ¬ G.IsStandard }) :
    (nonstandardPrimePowTwoGameEquiv hp k G).1 =
      (sumStandardPrimePowTwoGameEquiv hp k ⟨G.1, G.2.1⟩).1 := by
  rfl

@[simp]
theorem coe_nonstandardPrimePowTwoGameEquiv_symm_apply {p : ℕ} (hp : p.Prime) (k : ℕ)
    (u : { u : Fin k → Fin 3 // (∑ j : Fin k, (u j : ℕ)) = k ∧ u ≠ fun _ ↦ 1 }) :
    ((nonstandardPrimePowTwoGameEquiv hp k).symm u).1 =
      ((sumStandardPrimePowTwoGameEquiv hp k).symm ⟨u.1, u.2.1⟩).1 := by
  rfl

/-! ### Exact combinatorial formulas for $S(2, p^k)$ -/

/-- For any prime `p` and exponent `k`, the number $S(2, p^k)$ of nonstandard solutions to a
`2`-dice game of dice-size `p ^ k` equals `primePowGameFormula k`. -/
theorem nonstandardSolutionCount_two_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    nonstandardSolutionCount 2 (p ^ k) = primePowGameFormula k := by
  rw [nonstandardSolutionCount_two_eq_ncard_games (Nat.one_le_pow k p hp.pos)]
  exact (Nat.card_congr (nonstandardPrimePowTwoGameEquiv hp k)).trans <| by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_nonstandard_balancedTernary]

/-- Combinatorial binomial sum formula
$S(2, p^k) = \sum_{l=1}^{\lfloor k/2 \rfloor} \binom{2l}{l} \binom{k}{2l}$ for prime `p` and
exponent `k`. -/
theorem nonstandardSolutionCount_two_prime_pow_eq_sum {p : ℕ} (hp : p.Prime) (k : ℕ) :
    nonstandardSolutionCount 2 (p ^ k) =
      ∑ l ∈ Finset.Icc 1 (k / 2), (2 * l).choose l * k.choose (2 * l) := by
  rw [nonstandardSolutionCount_two_prime_pow hp k, primePowGameFormula_def]

/-- Factorial sum formula
$S(2, p^k) = \sum_{l=1}^{\lfloor k/2 \rfloor} \frac{k!}{l!^2 (k - 2l)!}$ for prime `p` and
exponent `k`. -/
theorem nonstandardSolutionCount_two_prime_pow_eq_sum_factorial {p : ℕ} (hp : p.Prime) (k : ℕ) :
    nonstandardSolutionCount 2 (p ^ k) =
      ∑ l ∈ Finset.Icc 1 (k / 2), k.factorial / (l.factorial ^ 2 * (k - 2 * l).factorial) := by
  rw [nonstandardSolutionCount_two_prime_pow hp k, primePowGameFormula_eq_sum_factorial_div]

/-! ### Prime-independence, two-sided bounds, and small-exponent values -/

/-- Prime-independence of $S(2, p^k)$: for any primes `p` and `q` and any exponent `k`,
`nonstandardSolutionCount 2 (p ^ k)` equals `nonstandardSolutionCount 2 (q ^ k)`. -/
theorem nonstandardSolutionCount_two_prime_pow_indep {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (k : ℕ) :
    nonstandardSolutionCount 2 (p ^ k) = nonstandardSolutionCount 2 (q ^ k) := by
  rw [nonstandardSolutionCount_two_prime_pow hp k, nonstandardSolutionCount_two_prime_pow hq k]

/-- Strict two-sided rational bounds
$\frac{3^k + (-1)^k - 2}{2k} < S(2, p^k) < \frac{3^k + (-1)^k - 2}{4}$ for prime `p` and exponent
`4 ≤ k`. -/
theorem nonstandardSolutionCount_two_prime_pow_bounds_rat {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k) :
    ((3 : ℚ) ^ k + (-1 : ℚ) ^ k - 2) / (2 * k) < (nonstandardSolutionCount 2 (p ^ k) : ℚ) ∧
      (nonstandardSolutionCount 2 (p ^ k) : ℚ) < ((3 : ℚ) ^ k + (-1 : ℚ) ^ k - 2) / 4 := by
  rw [nonstandardSolutionCount_two_prime_pow hp k]
  exact ⟨lower_lt_primePowGameFormula_rat hk, primePowGameFormula_lt_upper_rat hk⟩

/-- Strict two-sided real bounds
$\frac{3^k + (-1)^k - 2}{2k} < S(2, p^k) < \frac{3^k + (-1)^k - 2}{4}$ for prime `p` and exponent
`4 ≤ k`. -/
theorem nonstandardSolutionCount_two_prime_pow_bounds_real {p k : ℕ} (hp : p.Prime) (hk : 4 ≤ k) :
    ((3 : ℝ) ^ k + (-1 : ℝ) ^ k - 2) / (2 * k) < (nonstandardSolutionCount 2 (p ^ k) : ℝ) ∧
      (nonstandardSolutionCount 2 (p ^ k) : ℝ) < ((3 : ℝ) ^ k + (-1 : ℝ) ^ k - 2) / 4 := by
  rw [nonstandardSolutionCount_two_prime_pow hp k]
  exact ⟨lower_lt_primePowGameFormula_real hk, primePowGameFormula_lt_upper_real hk⟩

/-- Non-strict two-sided rational bounds
$\frac{3^k + (-1)^k - 2}{2k} \le S(2, p^k) \le \frac{3^k + (-1)^k - 2}{4}$ for prime `p` and
exponent `2 ≤ k`. -/
theorem nonstandardSolutionCount_two_prime_pow_le_bounds_rat {p k : ℕ} (hp : p.Prime)
    (hk : 2 ≤ k) :
    ((3 : ℚ) ^ k + (-1 : ℚ) ^ k - 2) / (2 * k) ≤ (nonstandardSolutionCount 2 (p ^ k) : ℚ) ∧
      (nonstandardSolutionCount 2 (p ^ k) : ℚ) ≤ ((3 : ℚ) ^ k + (-1 : ℚ) ^ k - 2) / 4 := by
  rw [nonstandardSolutionCount_two_prime_pow hp k]
  exact ⟨lower_le_primePowGameFormula_rat hk, primePowGameFormula_le_upper_rat hk⟩

/-- Non-strict two-sided real bounds
$\frac{3^k + (-1)^k - 2}{2k} \le S(2, p^k) \le \frac{3^k + (-1)^k - 2}{4}$ for prime `p` and
exponent `2 ≤ k`. -/
theorem nonstandardSolutionCount_two_prime_pow_le_bounds_real {p k : ℕ} (hp : p.Prime)
    (hk : 2 ≤ k) :
    ((3 : ℝ) ^ k + (-1 : ℝ) ^ k - 2) / (2 * k) ≤ (nonstandardSolutionCount 2 (p ^ k) : ℝ) ∧
      (nonstandardSolutionCount 2 (p ^ k) : ℝ) ≤ ((3 : ℝ) ^ k + (-1 : ℝ) ^ k - 2) / 4 := by
  rw [nonstandardSolutionCount_two_prime_pow hp k]
  exact ⟨lower_le_primePowGameFormula_real hk, primePowGameFormula_le_upper_real hk⟩

/-- For any prime `p`, a `2`-dice game with prime dice-size `p` admits no nonstandard solutions:
$S(2, p) = 0$. -/
theorem nonstandardSolutionCount_two_prime {p : ℕ} (hp : p.Prime) :
    nonstandardSolutionCount 2 p = 0 := by
  simpa using nonstandardSolutionCount_two_prime_pow hp 1

/-- For any prime `p`, a `2`-dice game with prime-square dice-size `p ^ 2` admits exactly `2`
nonstandard solutions: $S(2, p^2) = 2$. -/
theorem nonstandardSolutionCount_two_prime_sq {p : ℕ} (hp : p.Prime) :
    nonstandardSolutionCount 2 (p ^ 2) = 2 := by
  rw [nonstandardSolutionCount_two_prime_pow hp 2, primePowGameFormula_two]

/-- For any prime `p`, a `2`-dice game with prime-cube dice-size `p ^ 3` admits exactly `6`
nonstandard solutions: $S(2, p^3) = 6$. -/
theorem nonstandardSolutionCount_two_prime_cube {p : ℕ} (hp : p.Prime) :
    nonstandardSolutionCount 2 (p ^ 3) = 6 := by
  rw [nonstandardSolutionCount_two_prime_pow hp 3, primePowGameFormula_three]

/-! ### Concrete prime-power evaluations, sharpness of $4 \le k$, and classical Sicherman dice -/

/-- Concrete prime-power evaluation at `p = 2, k = 4` (`m = 16`): $S(2, 16) = 18$. -/
theorem nonstandardSolutionCount_two_sixteen : nonstandardSolutionCount 2 16 = 18 := by
  simpa using
    (nonstandardSolutionCount_two_prime_pow Nat.prime_two 4).trans primePowGameFormula_four

/-- Concrete prime-power evaluation at `p = 3, k = 4` (`m = 81`): $S(2, 81) = 18$. -/
theorem nonstandardSolutionCount_two_eightyOne : nonstandardSolutionCount 2 81 = 18 := by
  simpa using
    (nonstandardSolutionCount_two_prime_pow Nat.prime_three 4).trans primePowGameFormula_four

/-- Concrete instantiation of the strict bounds at `p = 2, k = 4` (`m = 16`):
$10 < S(2, 16) < 20$. -/
theorem nonstandardSolutionCount_two_sixteen_bounds_rat :
    (10 : ℚ) < (nonstandardSolutionCount 2 16 : ℚ) ∧
      (nonstandardSolutionCount 2 16 : ℚ) < 20 := by
  have h := nonstandardSolutionCount_two_prime_pow_bounds_rat Nat.prime_two (le_refl 4)
  norm_num at h
  exact_mod_cast h

/-- Concrete instantiation of the strict bounds at `p = 3, k = 4` (`m = 81`):
$10 < S(2, 81) < 20$. -/
theorem nonstandardSolutionCount_two_eightyOne_bounds_rat :
    (10 : ℚ) < (nonstandardSolutionCount 2 81 : ℚ) ∧
      (nonstandardSolutionCount 2 81 : ℚ) < 20 := by
  have h := nonstandardSolutionCount_two_prime_pow_bounds_rat Nat.prime_three (le_refl 4)
  norm_num at h
  exact_mod_cast h

/-- At `k = 2`, $S(2, p^2)$ attains the upper bound $\frac{3^2 + (-1)^2 - 2}{4} = 2$ with equality,
witnessing sharpness of `4 ≤ k` for the strict upper bound. -/
theorem nonstandardSolutionCount_two_prime_sq_eq_upper_rat {p : ℕ} (hp : p.Prime) :
    (nonstandardSolutionCount 2 (p ^ 2) : ℚ) = ((3 : ℚ) ^ 2 + (-1 : ℚ) ^ 2 - 2) / 4 := by
  rw [nonstandardSolutionCount_two_prime_sq hp]
  norm_num

/-- At `k = 2`, $S(2, p^2)$ also attains the lower bound $\frac{3^2 + (-1)^2 - 2}{2 \cdot 2} = 2$
with equality. -/
theorem nonstandardSolutionCount_two_prime_sq_eq_lower_rat {p : ℕ} (hp : p.Prime) :
    (nonstandardSolutionCount 2 (p ^ 2) : ℚ) = ((3 : ℚ) ^ 2 + (-1 : ℚ) ^ 2 - 2) / (2 * 2) := by
  rw [nonstandardSolutionCount_two_prime_sq hp]
  norm_num

/-- At `k = 3`, $S(2, p^3)$ attains the upper bound $\frac{3^3 + (-1)^3 - 2}{4} = 6$ with equality,
witnessing that the strict upper bound fails for `k = 3 < 4`. -/
theorem nonstandardSolutionCount_two_prime_cube_eq_upper_rat {p : ℕ} (hp : p.Prime) :
    (nonstandardSolutionCount 2 (p ^ 3) : ℚ) = ((3 : ℚ) ^ 3 + (-1 : ℚ) ^ 3 - 2) / 4 := by
  rw [nonstandardSolutionCount_two_prime_cube hp]
  norm_num

/-- Sharpness characterization of the strict upper bound: for any prime `p` and exponent `k`,
$S(2, p^k) < \frac{3^k + (-1)^k - 2}{4}$ holds if and only if `4 ≤ k`. -/
theorem nonstandardSolutionCount_two_prime_pow_lt_upper_rat_iff {p k : ℕ} (hp : p.Prime) :
    ((nonstandardSolutionCount 2 (p ^ k) : ℚ) < ((3 : ℚ) ^ k + (-1 : ℚ) ^ k - 2) / 4) ↔
      4 ≤ k := by
  refine ⟨fun hlt ↦ ?_, fun hk ↦ (nonstandardSolutionCount_two_prime_pow_bounds_rat hp hk).2⟩
  by_contra! hk
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · rw [nonstandardSolutionCount_two_prime_pow hp 0, primePowGameFormula_zero] at hlt
    norm_num at hlt
  · rw [pow_one, nonstandardSolutionCount_two_prime hp] at hlt
    norm_num at hlt
  · rw [nonstandardSolutionCount_two_prime_sq_eq_upper_rat hp] at hlt
    exact lt_irrefl _ hlt
  · rw [nonstandardSolutionCount_two_prime_cube_eq_upper_rat hp] at hlt
    exact lt_irrefl _ hlt

/-- First classical $6$-sided Sicherman die, carrying face labels $\{1, 2, 2, 3, 3, 4\}$. -/
def sichermanDieOne : Die where
  labels := ({1, 2, 2, 3, 3, 4} : Multiset ℕ)
  pos_of_mem a ha := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    omega

/-- Definitional unfolding of `sichermanDieOne`. -/
theorem sichermanDieOne_def :
    sichermanDieOne =
      ⟨({1, 2, 2, 3, 3, 4} : Multiset ℕ), fun a ha ↦ by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
        omega⟩ := by
  rfl

@[simp, grind =]
theorem labels_sichermanDieOne :
    sichermanDieOne.labels = ({1, 2, 2, 3, 3, 4} : Multiset ℕ) := by
  rfl

@[simp, grind =]
theorem size_sichermanDieOne : sichermanDieOne.size = 6 := by
  rw [Die.size_def, labels_sichermanDieOne]
  decide

/-- Second classical $6$-sided Sicherman die, carrying face labels $\{1, 3, 4, 5, 6, 8\}$. -/
def sichermanDieTwo : Die where
  labels := ({1, 3, 4, 5, 6, 8} : Multiset ℕ)
  pos_of_mem a ha := by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    omega

/-- Definitional unfolding of `sichermanDieTwo`. -/
theorem sichermanDieTwo_def :
    sichermanDieTwo =
      ⟨({1, 3, 4, 5, 6, 8} : Multiset ℕ), fun a ha ↦ by
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
        omega⟩ := by
  rfl

@[simp, grind =]
theorem labels_sichermanDieTwo :
    sichermanDieTwo.labels = ({1, 3, 4, 5, 6, 8} : Multiset ℕ) := by
  rfl

@[simp, grind =]
theorem size_sichermanDieTwo : sichermanDieTwo.size = 6 := by
  rw [Die.size_def, labels_sichermanDieTwo]
  decide

/-- The classical $6$-sided Sicherman dice `{1, 2, 2, 3, 3, 4}` and `{1, 3, 4, 5, 6, 8}` form a
sum-standard `2`-dice game of composite dice-size `6` in which neither die is standard. -/
theorem isSumStandard_sicherman :
    (DiceGame.ofPair sichermanDieOne sichermanDieTwo size_sichermanDieOne
      size_sichermanDieTwo).IsSumStandard ∧
      ¬ sichermanDieOne.IsStandard ∧ ¬ sichermanDieTwo.IsStandard := by
  refine ⟨?_, ?_, ?_⟩
  · rw [DiceGame.isSumStandard_two_iff_mul_poly_eq, DiceGame.ofPair_dice_zero,
      DiceGame.ofPair_dice_one, Die.poly_def, Die.poly_def, labels_sichermanDieOne,
      labels_sichermanDieTwo, Die.poly_standard]
    have hstd : (∑ i ∈ Finset.Icc 1 6, (Polynomial.X : Polynomial ℤ) ^ i) =
        Polynomial.X ^ 1 + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 +
          Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
      rw [show (6 : ℕ) = 5 + 1 from rfl, Finset.sum_Icc_succ_top (by decide),
        show (5 : ℕ) = 4 + 1 from rfl, Finset.sum_Icc_succ_top (by decide),
        show (4 : ℕ) = 3 + 1 from rfl, Finset.sum_Icc_succ_top (by decide),
        show (3 : ℕ) = 2 + 1 from rfl, Finset.sum_Icc_succ_top (by decide),
        show (2 : ℕ) = 1 + 1 from rfl, Finset.sum_Icc_succ_top (by decide),
        Finset.Icc_self, Finset.sum_singleton]
    rw [hstd]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton]
    ring
  · rw [Die.isStandard_of_size_iff size_sichermanDieOne]
    intro h
    have hc := congrArg (fun D : Die ↦ D.labels.count 2) h
    rw [labels_sichermanDieOne, Die.labels_standard] at hc
    exact absurd hc (by decide)
  · rw [Die.isStandard_of_size_iff size_sichermanDieTwo]
    intro h
    have hc := congrArg (fun D : Die ↦ D.labels.count 2) h
    rw [labels_sichermanDieTwo, Die.labels_standard] at hc
    exact absurd hc (by decide)

end Combinatorics
