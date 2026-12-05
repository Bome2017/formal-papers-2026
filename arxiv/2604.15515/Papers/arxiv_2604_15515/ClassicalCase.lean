module

/- Source paper attribution (adapted work):
   Creator: Nikola Veselinov.
   Title: "Extremal densities for forbidden configurations in S-smooth numbers",
   arXiv:2604.15515 (v1, https://arxiv.org/abs/2604.15515v1).
   Copyright © 2026 Nikola Veselinov.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original author is implied. -/

public import Papers.arxiv_2604_15515.FullInterval
public import Papers.arxiv_2604_15515.ReciprocalTail
public import Papers.arxiv_2604_15515.SimplexCounting

/-!
# The Classical Case $S = \{2, 3\}$

This module formalizes Section 6 ("The classical case", $S = \{2, 3\}$) of Nikola Veselinov,
*"Extremal densities for forbidden configurations in $S$-smooth numbers"* (`arXiv:2604.15515v1`).
All results are proved under standard Lean axioms.

## Main declarations

- `classicalPrimes`, `classicalPrimes_def`, `classicalPrimes_prime`, `classicalPrimes_card`,
  `coprimeDensity_classicalPrimes`: the prime set $S = \{2, 3\}$ and its coprime density
  $c_{\{2,3\}} = 1/3$
- `classicalDensityConst`, `classicalDensityConst_def`, `classicalDensityConst_eq_tsum`,
  `classicalSmoothSeq`, `classicalSmoothSeq_def`, `classicalExtremalSeq`,
  `classicalExtremalSeq_def`, `classicalExtremalDiff`, `classicalExtremalDiff_def`,
  `classicalLowerBound`, `classicalLowerBound_def`, `classicalUpperBound`,
  `classicalUpperBound_def`, `classicalBounds_nested`: specializations of $\alpha_S$,
  $d^{(S)}_k$, $f_S(k)$, $\Delta f_S(k)$, $L_{S,N}$, and $U_{S,N}$ to $S = \{2, 3\}$
- `reciprocalTail_two_three_eq`, `explicit_tail_two_three`, `classicalUpperBound_sub_lowerBound`:
  explicit tail formula and interval width $U_N - L_N$ (Corollary 6.1)
- `classicalSmoothSeq_one_to_five`, `classicalExtremalSeq_one_to_five`,
  `unique_optimal_classical_five`, `no_nested_optimal_family`: initial values, uniqueness of the
  optimal subset at stage $5$, and nonexistence of a nested optimal family (Proposition 6.2)
- `classicalSmoothSeq_eq_two_pow_mul_three_pow`, `local_update_pow_two`,
  `local_update_lower_points_mem`, `local_update_unique_new_triple`,
  `local_update_mul_three_iff`: unique $2^a 3^b$ representation and local update rules for
  $\Delta f(k)$ according to whether $3 \nmid d_k$ or $3 \mid d_k$ (Proposition 6.3)

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.15515v1`, Section 6):
- Section 6 setup (`\alpha`, `d_k`, `f(k)`, `\Delta f(k)`, `L_N`, `U_N`, `c_{\{2,3\}} = 1/3`):
  `classicalPrimes`, `coprimeDensity_classicalPrimes`, `classicalDensityConst`,
  `classicalDensityConst_eq_tsum`, `classicalSmoothSeq`, `classicalExtremalSeq`,
  `classicalExtremalDiff`, `classicalLowerBound`, `classicalUpperBound`, `classicalBounds_nested`
- Corollary 6.1: `reciprocalTail_two_three_eq`,
  `explicit_tail_two_three`, `classicalUpperBound_sub_lowerBound`
- Proposition 6.2: `classicalSmoothSeq_one_to_five`,
  `classicalExtremalSeq_one_to_five`, `unique_optimal_classical_five`, `no_nested_optimal_family`
- Proposition 6.3: `classicalSmoothSeq_eq_two_pow_mul_three_pow`,
  `local_update_pow_two`, `local_update_lower_points_mem`, `local_update_unique_new_triple`,
  `local_update_mul_three_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15515

/-! ### Classical Specializations for $S = \{2, 3\}$ -/

section ClassicalDefs

/-- The classical prime set $S = \{2, 3\}$. -/
def classicalPrimes : Finset ℕ := {2, 3}

/-- Explicit definition of `classicalPrimes`. -/
theorem classicalPrimes_def : classicalPrimes = {2, 3} := by rfl

/-- Every element of `classicalPrimes` is prime. -/
theorem classicalPrimes_prime : ∀ p ∈ classicalPrimes, p.Prime := by
  intro p hp
  rw [classicalPrimes_def, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl
  · exact Nat.prime_two
  · exact Nat.prime_three

/-- The classical prime set `classicalPrimes` has cardinality `2`. -/
theorem classicalPrimes_card : classicalPrimes.card = 2 := by
  rw [classicalPrimes_def]
  decide

private lemma classicalPrimes_nonempty : classicalPrimes.Nonempty :=
  ⟨2, by rw [classicalPrimes_def]; simp⟩

/-- The coprime density for $S = \{2, 3\}$ is $c_{\{2,3\}} = (1 - 1/2)(1 - 1/3) = 1/3$. -/
theorem coprimeDensity_classicalPrimes : coprimeDensity classicalPrimes = 1 / 3 := by
  rw [coprimeDensity_def, classicalPrimes_def, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
  norm_num

/-- The 1-indexed increasing enumeration $d_1 < d_2 < \cdots$ of positive $3$-smooth integers. -/
noncomputable def classicalSmoothSeq (k : ℕ) : ℕ :=
  smoothSeq classicalPrimes k

/-- Explicit definition of `classicalSmoothSeq`. -/
theorem classicalSmoothSeq_def (k : ℕ) :
    classicalSmoothSeq k = smoothSeq classicalPrimes k := by rfl

/-- The classical extremal function $f(k) = f_{\{2,3\}}(k)$ on the first `k` positive $3$-smooth
integers. -/
noncomputable def classicalExtremalSeq (k : ℕ) : ℕ :=
  extremalSmoothSeq classicalPrimes k

/-- Explicit definition of `classicalExtremalSeq`. -/
theorem classicalExtremalSeq_def (k : ℕ) :
    classicalExtremalSeq k = extremalSmoothSeq classicalPrimes k := by rfl

/-- The first difference $\Delta f(k) = f(k) - f(k - 1) \in \{0, 1\}$ in the classical case. -/
noncomputable def classicalExtremalDiff (k : ℕ) : ℕ :=
  extremalSmoothDiff classicalPrimes k

/-- Explicit definition of `classicalExtremalDiff`. -/
theorem classicalExtremalDiff_def (k : ℕ) :
    classicalExtremalDiff k = extremalSmoothDiff classicalPrimes k := by rfl

/-- The classical full-interval asymptotic density constant $\alpha = \alpha_{\{2,3\}}$. -/
noncomputable def classicalDensityConst : ℝ :=
  densityConst classicalPrimes

/-- Explicit definition of `classicalDensityConst`. -/
theorem classicalDensityConst_def :
    classicalDensityConst = densityConst classicalPrimes := by rfl

/-- Series formula $\alpha = \frac{1}{3} \sum_{k \ge 1} \frac{\Delta f(k)}{d_k}$ for the
classical density constant. -/
theorem classicalDensityConst_eq_tsum :
    classicalDensityConst =
      (1 / 3 : ℝ) *
        ∑' k : ℕ, if 1 ≤ k then
          (classicalExtremalDiff k : ℝ) / (classicalSmoothSeq k : ℝ)
        else 0 := by
  rw [classicalDensityConst_def, densityConst_def, coprimeDensity_classicalPrimes]
  rfl

/-- The classical computable lower bound
$L_N = \frac{1}{3} \sum_{k=1}^N \frac{\Delta f(k)}{d_k}$ for $\alpha$. -/
noncomputable def classicalLowerBound (N : ℕ) : ℝ :=
  densityLowerBound classicalPrimes N

/-- Explicit definition of `classicalLowerBound`. -/
theorem classicalLowerBound_def (N : ℕ) :
    classicalLowerBound N = densityLowerBound classicalPrimes N := by rfl

/-- The classical computable upper bound
$U_N = L_N + \frac{1}{3} \sum_{k > N} \frac{1}{d_k}$ for $\alpha$. -/
noncomputable def classicalUpperBound (N : ℕ) : ℝ :=
  densityUpperBound classicalPrimes N

/-- Explicit definition of `classicalUpperBound`. -/
theorem classicalUpperBound_def (N : ℕ) :
    classicalUpperBound N = densityUpperBound classicalPrimes N := by rfl

/-- Nested computable bounds around $\alpha$:
$L_N \le L_{N+1} \le \alpha \le U_{N+1} \le U_N$. -/
theorem classicalBounds_nested (N : ℕ) :
    classicalLowerBound N ≤ classicalLowerBound (N + 1) ∧
      classicalLowerBound (N + 1) ≤ classicalDensityConst ∧
      classicalDensityConst ≤ classicalUpperBound (N + 1) ∧
      classicalUpperBound (N + 1) ≤ classicalUpperBound N :=
  densityBounds_nested classicalPrimes_prime classicalPrimes_nonempty N

end ClassicalDefs

/-! ### Explicit Tail Formula for $S = \{2, 3\}$ (Corollary 6.1) -/

section ExplicitTail

private lemma two_pow_mul_three_pow_mem_factoredNumbers (u v : ℕ) :
    2 ^ u * 3 ^ v ∈ Nat.factoredNumbers classicalPrimes := by
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset, classicalPrimes_def]
  refine ⟨mul_ne_zero (pow_ne_zero u (by decide)) (pow_ne_zero v (by decide)), fun q hq ↦ ?_⟩
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  rcases hq_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with h2 | h3
  · have hq2 : 2 = q := (Nat.prime_two.dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow h2)
    exact Finset.mem_insert.mpr (Or.inl hq2.symm)
  · have hq3 : 3 = q :=
      (Nat.prime_three.dvd_iff_eq hq_prime.ne_one).mp (hq_prime.dvd_of_dvd_pow h3)
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hq3.symm))

private lemma factorization_two_pow_mul_three_pow (u v p : ℕ) :
    (2 ^ u * 3 ^ v).factorization p =
      (if p = 2 then u else 0) + (if p = 3 then v else 0) := by
  rw [Nat.factorization_mul (pow_ne_zero u (by decide)) (pow_ne_zero v (by decide)),
    Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow, Finsupp.coe_smul,
    Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    Nat.prime_two.factorization, Nat.prime_three.factorization, Finsupp.single_apply,
    Finsupp.single_apply]
  split_ifs <;> omega

private lemma two_pow_mul_three_pow_factorization_eq_self {d : ℕ}
    (hd : d ∈ Nat.factoredNumbers classicalPrimes) :
    2 ^ (d.factorization 2) * 3 ^ (d.factorization 3) = d := by
  have hd' := Nat.mem_factoredNumbers_iff_primeFactors_subset.mp hd
  refine Nat.factorization_inj
    (mul_ne_zero (pow_ne_zero _ (by decide)) (pow_ne_zero _ (by decide))) hd'.1 ?_
  ext p
  rw [factorization_two_pow_mul_three_pow]
  by_cases hp2 : p = 2
  · subst hp2; simp
  · by_cases hp3 : p = 3
    · subst hp3; simp
    · simp only [hp2, hp3, ↓reduceIte, add_zero]
      symm
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
      intro hp_mem
      have hsub := hd'.2 hp_mem
      rw [classicalPrimes_def, Finset.mem_insert, Finset.mem_singleton] at hsub
      rcases hsub with h | h
      · exact hp2 h
      · exact hp3 h

/-- Canonical exponent bijection `ℕ × ℕ ≃ Nat.factoredNumbers classicalPrimes` sending `(u, v)` to
`2 ^ u * 3 ^ v`. -/
private noncomputable def natProdEquivFactoredTwoThree :
    ℕ × ℕ ≃ Nat.factoredNumbers classicalPrimes where
  toFun uv := ⟨2 ^ uv.1 * 3 ^ uv.2, two_pow_mul_three_pow_mem_factoredNumbers uv.1 uv.2⟩
  invFun d := (d.1.factorization 2, d.1.factorization 3)
  left_inv uv := Prod.ext
    (by dsimp only; rw [factorization_two_pow_mul_three_pow]; simp)
    (by dsimp only; rw [factorization_two_pow_mul_three_pow]; simp)
  right_inv d := Subtype.ext (two_pow_mul_three_pow_factorization_eq_self d.2)

private lemma two_pow_le_of_le_floor_logb {a : ℕ} {X : ℝ} (hX : 1 ≤ X)
    (ha : a ≤ ⌊Real.logb 2 X⌋₊) :
    (2 : ℝ) ^ a ≤ X := by
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hlog_nn : 0 ≤ Real.logb 2 X := Real.logb_nonneg h12 hX
  have ha_le : (a : ℝ) ≤ Real.logb 2 X := (Nat.cast_le.mpr ha).trans (Nat.floor_le hlog_nn)
  calc
    (2 : ℝ) ^ a = (2 : ℝ) ^ (a : ℝ) := (Real.rpow_natCast 2 a).symm
    _ ≤ (2 : ℝ) ^ (Real.logb 2 X) := Real.rpow_le_rpow_of_exponent_le h12.le ha_le
    _ = X := Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hX)

/-- Explicit formula for the $3$-smooth reciprocal tail `reciprocalTail classicalPrimes X`:
for $X \ge 1$, $A = \lfloor \log_2 X \rfloor$, and $b_a = 1 + \lfloor \log_3(X / 2^a) \rfloor$,
$$T_{\{2,3\}}(X) = \frac{3}{2} \sum_{a=0}^A \frac{1}{2^a 3^{b_a}} + \frac{3}{2^{A+1}}.$$ -/
theorem reciprocalTail_two_three_eq {X : ℝ} (hX : 1 ≤ X) :
    let A : ℕ := ⌊Real.logb 2 X⌋₊
    let b : ℕ → ℕ := fun a ↦ 1 + ⌊Real.logb 3 (X / (2 : ℝ) ^ a)⌋₊
    reciprocalTail classicalPrimes X =
      (3 / 2 : ℝ) * (∑ a ∈ Finset.range (A + 1), ((2 : ℝ) ^ a * (3 : ℝ) ^ (b a))⁻¹) +
        (3 : ℝ) / (2 : ℝ) ^ (A + 1) := by
  intro A b
  have h2_mem : (2 : ℕ) ∈ classicalPrimes := by rw [classicalPrimes_def]; simp
  have herase : classicalPrimes.erase 2 = {3} := by
    rw [classicalPrimes_def]
    decide
  have hrec := reciprocalTail_recursion classicalPrimes_prime h2_mem hX
  dsimp only at hrec
  rw [herase, Nat.cast_ofNat] at hrec
  have hprod3 : smoothReciprocalProd {3} = 3 / 2 := by
    rw [smoothReciprocalProd_def, Finset.prod_singleton]
    norm_num
  have hrem : ((2 : ℝ) ^ (-(A : ℤ)) / ((2 : ℝ) - 1)) * smoothReciprocalProd {3} =
      (3 : ℝ) / (2 : ℝ) ^ (A + 1) := by
    rw [hprod3, zpow_neg, zpow_natCast, pow_succ]
    have h2A : (2 : ℝ) ^ A ≠ 0 := pow_ne_zero A (by norm_num)
    field_simp [h2A]
    ring
  have hsum :
      (∑ a ∈ Finset.range (A + 1), ((2 : ℝ) ^ a)⁻¹ * reciprocalTail {3} (X / (2 : ℝ) ^ a)) =
        (3 / 2 : ℝ) * (∑ a ∈ Finset.range (A + 1), ((2 : ℝ) ^ a * (3 : ℝ) ^ (b a))⁻¹) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ A := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ a := pow_pos (by norm_num) a
    have hY_ge1 : 1 ≤ X / (2 : ℝ) ^ a :=
      (one_le_div hpow_pos).mpr (two_pow_le_of_le_floor_logb hX ha_le)
    rw [reciprocalTail_singleton Nat.prime_three hY_ge1]
    dsimp only [b]
    set m := ⌊Real.logb 3 (X / (2 : ℝ) ^ a)⌋₊
    rw [zpow_neg, zpow_natCast, Nat.cast_ofNat, pow_add, pow_one]
    have h2a_ne : (2 : ℝ) ^ a ≠ 0 := hpow_pos.ne'
    have h3m_ne : (3 : ℝ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    field_simp [h2a_ne, h3m_ne]
    ring
  rw [hrec]
  exact congrArg₂ (· + ·) hsum hrem

/-- Explicit tail formula over exponent pairs `(u, v) : ℕ × ℕ`: for $X \ge 1$,
$$\sum_{\substack{u,v \ge 0 \\ 2^u 3^v > X}} \frac{1}{2^u 3^v}
  = \frac{3}{2} \sum_{a=0}^A \frac{1}{2^a 3^{b_a}} + \frac{3}{2^{A+1}}.$$ -/
theorem explicit_tail_two_three {X : ℝ} (hX : 1 ≤ X) :
    let A : ℕ := ⌊Real.logb 2 X⌋₊
    let b : ℕ → ℕ := fun a ↦ 1 + ⌊Real.logb 3 (X / (2 : ℝ) ^ a)⌋₊
    (∑' uv : ℕ × ℕ,
      if X < (2 : ℝ) ^ uv.1 * (3 : ℝ) ^ uv.2 then
        ((2 : ℝ) ^ uv.1 * (3 : ℝ) ^ uv.2)⁻¹
      else 0) =
      (3 / 2 : ℝ) * (∑ a ∈ Finset.range (A + 1), ((2 : ℝ) ^ a * (3 : ℝ) ^ (b a))⁻¹) +
        (3 : ℝ) / (2 : ℝ) ^ (A + 1) := by
  intro A b
  rw [← reciprocalTail_two_three_eq hX, reciprocalTail_def, ← natProdEquivFactoredTwoThree.tsum_eq]
  refine tsum_congr fun uv ↦ ?_
  simp only [natProdEquivFactoredTwoThree, Equiv.coe_fn_mk, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- Exact width formula for the nested classical intervals $U_N - L_N$:
for $N \ge 1$ and $X = d_N$,
$$U_N - L_N = \frac{1}{3} \left(\frac{3}{2} \sum_{a=0}^A \frac{1}{2^a 3^{b_a}}
  + \frac{3}{2^{A+1}}\right).$$ -/
theorem classicalUpperBound_sub_lowerBound {N : ℕ} (hN : 1 ≤ N) :
    let X : ℝ := (classicalSmoothSeq N : ℝ)
    let A : ℕ := ⌊Real.logb 2 X⌋₊
    let b : ℕ → ℕ := fun a ↦ 1 + ⌊Real.logb 3 (X / (2 : ℝ) ^ a)⌋₊
    classicalUpperBound N - classicalLowerBound N =
      (1 / 3 : ℝ) *
        ((3 / 2 : ℝ) * (∑ a ∈ Finset.range (A + 1), ((2 : ℝ) ^ a * (3 : ℝ) ^ (b a))⁻¹) +
          (3 : ℝ) / (2 : ℝ) ^ (A + 1)) := by
  have hX : (1 : ℝ) ≤ (classicalSmoothSeq N : ℝ) := by
    rw [classicalSmoothSeq_def]
    exact_mod_cast smoothSeq_pos classicalPrimes_prime classicalPrimes_nonempty hN
  rw [classicalUpperBound_def, classicalLowerBound_def,
    densityUpperBound_sub_lowerBound_eq_reciprocalTail classicalPrimes_prime
      classicalPrimes_nonempty N,
    coprimeDensity_classicalPrimes, ← classicalSmoothSeq_def,
    reciprocalTail_two_three_eq hX]

end ExplicitTail

/-! ### Nonexistence of a Nested Optimal Family (Proposition 6.2) -/

section NoNested

private lemma isConfigFree_classicalPrimes_iff {A : Finset ℕ} :
    IsConfigFree classicalPrimes A ↔
      ∀ n : ℕ, 0 < n → n ∈ A → 2 * n ∈ A → 3 * n ∉ A := by
  rw [isConfigFree_iff]
  constructor
  · intro hfree n hn0 hnA h2n h3n
    refine hfree n hn0 hnA fun p hp ↦ ?_
    rw [classicalPrimes_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact h2n
    · exact h3n
  · intro h n hn0 hnA hpn
    exact h n hn0 hnA
      (hpn 2 (by rw [classicalPrimes_def]; simp))
      (hpn 3 (by rw [classicalPrimes_def]; simp))

private lemma mem_factoredNumbers_classicalPrimes_of_le_six {n : ℕ} (hn : n ≤ 6) :
    n ∈ Nat.factoredNumbers classicalPrimes ↔
      n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  have h1 : 1 ∈ Nat.factoredNumbers classicalPrimes := by
    simpa using two_pow_mul_three_pow_mem_factoredNumbers 0 0
  have h2 : 2 ∈ Nat.factoredNumbers classicalPrimes := by
    simpa using two_pow_mul_three_pow_mem_factoredNumbers 1 0
  have h3 : 3 ∈ Nat.factoredNumbers classicalPrimes := by
    simpa using two_pow_mul_three_pow_mem_factoredNumbers 0 1
  have h4 : 4 ∈ Nat.factoredNumbers classicalPrimes := by
    simpa using two_pow_mul_three_pow_mem_factoredNumbers 2 0
  have h6 : 6 ∈ Nat.factoredNumbers classicalPrimes := by
    simpa using two_pow_mul_three_pow_mem_factoredNumbers 1 1
  have h0 : 0 ∉ Nat.factoredNumbers classicalPrimes := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
    exact fun h ↦ h.1 rfl
  have h5 : 5 ∉ Nat.factoredNumbers classicalPrimes := by
    rw [Nat.mem_factoredNumbers_iff_primeFactors_subset, classicalPrimes_def]
    intro h
    have h5_mem : 5 ∈ (5 : ℕ).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, dvd_rfl, by decide⟩
    have := h.2 h5_mem
    simp at this
  interval_cases n <;> simp [h0, h1, h2, h3, h4, h5, h6]

private lemma factoredNumbersIcc_classicalPrimes_eq (m : ℕ) (hm : m ≤ 6) (T : Finset ℕ)
    (hT : ∀ n : ℕ, n ∈ T ↔ 1 ≤ n ∧ n ≤ m ∧ (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6)) :
    Nat.factoredNumbersIcc classicalPrimes m = T := by
  ext n
  rw [Nat.mem_factoredNumbersIcc_iff_mem_factoredNumbers, hT]
  constructor
  · rintro ⟨hn_mem, hnm⟩
    have hn_disj := (mem_factoredNumbers_classicalPrimes_of_le_six (hnm.trans hm)).mp hn_mem
    refine ⟨?_, hnm, hn_disj⟩
    rcases hn_disj with rfl | rfl | rfl | rfl | rfl <;> omega
  · rintro ⟨_, hnm, hn_disj⟩
    exact ⟨(mem_factoredNumbers_classicalPrimes_of_le_six (hnm.trans hm)).mpr hn_disj, hnm⟩

/-- The first five positive $3$-smooth numbers are $d_1 = 1, d_2 = 2, d_3 = 3, d_4 = 4, d_5 = 6$. -/
theorem classicalSmoothSeq_one_to_five :
    classicalSmoothSeq 1 = 1 ∧
      classicalSmoothSeq 2 = 2 ∧
      classicalSmoothSeq 3 = 3 ∧
      classicalSmoothSeq 4 = 4 ∧
      classicalSmoothSeq 5 = 6 := by
  have hd1 : classicalSmoothSeq 1 = 1 := smoothSeq_one classicalPrimes
  have hmono := strictMonoOn_smoothSeq classicalPrimes_prime classicalPrimes_nonempty
  have hle_iff : ∀ {k m : ℕ}, 1 ≤ k → 1 ≤ m →
      (classicalSmoothSeq k ≤ m ↔ k ≤ (Nat.factoredNumbersIcc classicalPrimes m).card) := by
    intro k m hk hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h := smoothSeq_le_iff_le_smoothCount classicalPrimes_prime classicalPrimes_nonempty hk hm1
    rw [Nat.floor_natCast,
      smoothCount_eq_card_factoredNumbersIcc classicalPrimes (Nat.cast_nonneg m),
      Nat.floor_natCast] at h
    exact h
  have hIcc2 : Nat.factoredNumbersIcc classicalPrimes 2 = {1, 2} :=
    factoredNumbersIcc_classicalPrimes_eq 2 (by decide) {1, 2} fun n ↦ by simp; omega
  have hIcc3 : Nat.factoredNumbersIcc classicalPrimes 3 = {1, 2, 3} :=
    factoredNumbersIcc_classicalPrimes_eq 3 (by decide) {1, 2, 3} fun n ↦ by simp; omega
  have hIcc4 : Nat.factoredNumbersIcc classicalPrimes 4 = {1, 2, 3, 4} :=
    factoredNumbersIcc_classicalPrimes_eq 4 (by decide) {1, 2, 3, 4} fun n ↦ by simp; omega
  have hIcc5 : Nat.factoredNumbersIcc classicalPrimes 5 = {1, 2, 3, 4} :=
    factoredNumbersIcc_classicalPrimes_eq 5 (by decide) {1, 2, 3, 4} fun n ↦ by simp; omega
  have hIcc6 : Nat.factoredNumbersIcc classicalPrimes 6 = {1, 2, 3, 4, 6} :=
    factoredNumbersIcc_classicalPrimes_eq 6 (by decide) {1, 2, 3, 4, 6} fun n ↦ by simp; omega
  have hd2_le : classicalSmoothSeq 2 ≤ 2 :=
    (hle_iff (by decide) (by decide)).mpr (by rw [hIcc2]; decide)
  have hd2_gt : 1 < classicalSmoothSeq 2 := hd1 ▸ hmono (by decide) (by decide) (by decide)
  have hd2 : classicalSmoothSeq 2 = 2 := by omega
  have hd3_le : classicalSmoothSeq 3 ≤ 3 :=
    (hle_iff (by decide) (by decide)).mpr (by rw [hIcc3]; decide)
  have hd3_gt : 2 < classicalSmoothSeq 3 := hd2 ▸ hmono (by decide) (by decide) (by decide)
  have hd3 : classicalSmoothSeq 3 = 3 := by omega
  have hd4_le : classicalSmoothSeq 4 ≤ 4 :=
    (hle_iff (by decide) (by decide)).mpr (by rw [hIcc4]; decide)
  have hd4_gt : 3 < classicalSmoothSeq 4 := hd3 ▸ hmono (by decide) (by decide) (by decide)
  have hd4 : classicalSmoothSeq 4 = 4 := by omega
  have hd5_le : classicalSmoothSeq 5 ≤ 6 :=
    (hle_iff (by decide) (by decide)).mpr (by rw [hIcc6]; decide)
  have hd5_nle5 : ¬ classicalSmoothSeq 5 ≤ 5 := by
    rw [hle_iff (by decide) (by decide), hIcc5]
    decide
  have hd5 : classicalSmoothSeq 5 = 6 := by omega
  exact ⟨hd1, hd2, hd3, hd4, hd5⟩

private lemma image_Icc_classicalSmoothSeq_one_to_five :
    (Finset.Icc 1 1).image classicalSmoothSeq = {1} ∧
      (Finset.Icc 1 2).image classicalSmoothSeq = {1, 2} ∧
      (Finset.Icc 1 3).image classicalSmoothSeq = {1, 2, 3} ∧
      (Finset.Icc 1 4).image classicalSmoothSeq = {1, 2, 3, 4} ∧
      (Finset.Icc 1 5).image classicalSmoothSeq = {1, 2, 3, 4, 6} := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := classicalSmoothSeq_one_to_five
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show Finset.Icc 1 1 = {1} by decide]; simp [h1]
  · rw [show Finset.Icc 1 2 = {1, 2} by decide]; simp [h1, h2]
  · rw [show Finset.Icc 1 3 = {1, 2, 3} by decide]; simp [h1, h2, h3]
  · rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide]; simp [h1, h2, h3, h4]
  · rw [show Finset.Icc 1 5 = {1, 2, 3, 4, 5} by decide]; simp [h1, h2, h3, h4, h5]

/-- Uniqueness of the optimal $\{2, 3\}$-configuration-free subset of $\{1, 2, 3, 4, 6\}$:
any configuration-free subset of size `4` equals `{1, 3, 4, 6}`. -/
theorem unique_optimal_classical_five {A : Finset ℕ}
    (hA_sub : A ⊆ {1, 2, 3, 4, 6}) (hA_free : IsConfigFree classicalPrimes A)
    (hA_card : A.card = 4) : A = {1, 3, 4, 6} := by
  have hfree := isConfigFree_classicalPrimes_iff.mp hA_free
  have h2_not : 2 ∉ A := by
    intro h2
    have h13 : 1 ∉ A ∨ 3 ∉ A := by
      by_contra h
      push Not at h
      exact hfree 1 (by decide) h.1 (by simpa using h2) (by simpa using h.2)
    have h46 : 4 ∉ A ∨ 6 ∉ A := by
      by_contra h
      push Not at h
      exact hfree 2 (by decide) h2 (by simpa using h.1) (by simpa using h.2)
    have hcard_le3 : ∀ {x y : ℕ}, x ∈ ({1, 2, 3, 4, 6} : Finset ℕ) →
        y ∈ ({1, 2, 3, 4, 6} : Finset ℕ) → x ≠ y → x ∉ A → y ∉ A → A.card ≤ 3 := by
      intro x y hx hy hxy hxA hyA
      have hsub : A ⊆ (({1, 2, 3, 4, 6} : Finset ℕ).erase x).erase y := fun z hz ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hyA (h ▸ hz),
          Finset.mem_erase.mpr ⟨fun h ↦ hxA (h ▸ hz), hA_sub hz⟩⟩
      have hcard_er : ((({1, 2, 3, 4, 6} : Finset ℕ).erase x).erase y).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩),
          Finset.card_erase_of_mem hx]
        decide
      exact (Finset.card_le_card hsub).trans_eq hcard_er
    have hle : A.card ≤ 3 := by
      rcases h13 with h1 | h3 <;> rcases h46 with h4 | h6
      · exact hcard_le3 (by decide) (by decide) (by decide) h1 h4
      · exact hcard_le3 (by decide) (by decide) (by decide) h1 h6
      · exact hcard_le3 (by decide) (by decide) (by decide) h3 h4
      · exact hcard_le3 (by decide) (by decide) (by decide) h3 h6
    omega
  have hsub' : A ⊆ ({1, 3, 4, 6} : Finset ℕ) := fun x hx ↦ by
    have := hA_sub hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact absurd hx h2_not
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  exact Finset.eq_of_subset_of_card_le hsub' (by rw [hA_card]; decide)

/-- The initial values of the classical extremal sequence:
$f(1) = 1, f(2) = 2, f(3) = 2, f(4) = 3, f(5) = 4$. -/
theorem classicalExtremalSeq_one_to_five :
    classicalExtremalSeq 1 = 1 ∧
      classicalExtremalSeq 2 = 2 ∧
      classicalExtremalSeq 3 = 2 ∧
      classicalExtremalSeq 4 = 3 ∧
      classicalExtremalSeq 5 = 4 := by
  obtain ⟨himg1, himg2, himg3, himg4, himg5⟩ := image_Icc_classicalSmoothSeq_one_to_five
  have hfree1 : IsConfigFree classicalPrimes {1} := by
    rw [isConfigFree_classicalPrimes_iff]
    intro n _ hn h2n; simp only [Finset.mem_singleton] at hn h2n; omega
  have hfree2 : IsConfigFree classicalPrimes {1, 2} := by
    rw [isConfigFree_classicalPrimes_iff]
    intro n _ hn h2n h3n; simp only [Finset.mem_insert, Finset.mem_singleton] at hn h2n h3n; omega
  have hfree13 : IsConfigFree classicalPrimes {1, 3} := by
    rw [isConfigFree_classicalPrimes_iff]
    intro n _ hn h2n; simp only [Finset.mem_insert, Finset.mem_singleton] at hn h2n; omega
  have hfree134 : IsConfigFree classicalPrimes {1, 3, 4} := by
    rw [isConfigFree_classicalPrimes_iff]
    intro n _ hn h2n h3n; simp only [Finset.mem_insert, Finset.mem_singleton] at hn h2n h3n; omega
  have hfree1346 : IsConfigFree classicalPrimes {1, 3, 4, 6} := by
    rw [isConfigFree_classicalPrimes_iff]
    intro n _ hn h2n h3n; simp only [Finset.mem_insert, Finset.mem_singleton] at hn h2n h3n; omega
  have hf1 : classicalExtremalSeq 1 = 1 := by
    have hle : classicalExtremalSeq 1 ≤ 1 := extremalSmoothSeq_le classicalPrimes 1
    have hge : 1 ≤ classicalExtremalSeq 1 := by
      have h := le_extremalSmoothSeq (S := classicalPrimes) (k := 1)
        (himg1.symm ▸ Finset.Subset.rfl) hfree1
      simpa [classicalExtremalSeq_def] using h
    omega
  have hf2 : classicalExtremalSeq 2 = 2 := by
    have hle : classicalExtremalSeq 2 ≤ 2 := extremalSmoothSeq_le classicalPrimes 2
    have hge : 2 ≤ classicalExtremalSeq 2 := by
      have h := le_extremalSmoothSeq (S := classicalPrimes) (k := 2)
        (himg2.symm ▸ Finset.Subset.rfl) hfree2
      simpa [classicalExtremalSeq_def] using h
    omega
  have hf3 : classicalExtremalSeq 3 = 2 := by
    have hge : 2 ≤ classicalExtremalSeq 3 := by
      have hsub : ({1, 3} : Finset ℕ) ⊆ (Finset.Icc 1 3).image classicalSmoothSeq := by
        rw [himg3]; decide
      have h := le_extremalSmoothSeq (S := classicalPrimes) (k := 3) hsub hfree13
      simpa [classicalExtremalSeq_def] using h
    have hle : classicalExtremalSeq 3 ≤ 2 := by
      obtain ⟨A, hA_sub, hA_free, hA_card⟩ :=
        exists_isConfigFree_card_eq_extremalSmoothSeq classicalPrimes 3
      change A ⊆ (Finset.Icc 1 3).image classicalSmoothSeq at hA_sub
      rw [himg3] at hA_sub
      rw [← classicalExtremalSeq_def] at hA_card
      have hne : A ≠ {1, 2, 3} := by
        rintro rfl
        exact (isConfigFree_classicalPrimes_iff.mp hA_free) 1 (by decide) (by decide)
          (by decide) (by decide)
      have hlt : A.card < ({1, 2, 3} : Finset ℕ).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, hne⟩)
      have hcard3 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
      omega
    omega
  have hf4 : classicalExtremalSeq 4 = 3 := by
    have hge : 3 ≤ classicalExtremalSeq 4 := by
      have hsub : ({1, 3, 4} : Finset ℕ) ⊆ (Finset.Icc 1 4).image classicalSmoothSeq := by
        rw [himg4]; decide
      have h := le_extremalSmoothSeq (S := classicalPrimes) (k := 4) hsub hfree134
      simpa [classicalExtremalSeq_def] using h
    have hstep : classicalExtremalSeq 4 ≤ classicalExtremalSeq 3 + 1 :=
      extremalSmoothSeq_step_le_add_one classicalPrimes 4
    omega
  have hf5 : classicalExtremalSeq 5 = 4 := by
    have hge : 4 ≤ classicalExtremalSeq 5 := by
      have hsub : ({1, 3, 4, 6} : Finset ℕ) ⊆ (Finset.Icc 1 5).image classicalSmoothSeq := by
        rw [himg5]; decide
      have h := le_extremalSmoothSeq (S := classicalPrimes) (k := 5) hsub hfree1346
      simpa [classicalExtremalSeq_def] using h
    have hstep : classicalExtremalSeq 5 ≤ classicalExtremalSeq 4 + 1 :=
      extremalSmoothSeq_step_le_add_one classicalPrimes 5
    omega
  exact ⟨hf1, hf2, hf3, hf4, hf5⟩

/-- Nonexistence of a nested optimal family: there is no increasing sequence
$A_1 \subseteq A_2 \subseteq \cdots$ of $\{2, 3\}$-configuration-free subsets
$A_k \subseteq \{d_1, \dots, d_k\}$ with $|A_k| = f(k)$ for all $k \ge 1$. -/
theorem no_nested_optimal_family :
    ¬ ∃ A : ℕ → Finset ℕ,
      (∀ k : ℕ, 1 ≤ k → A k ⊆ A (k + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → A k ⊆ (Finset.Icc 1 k).image classicalSmoothSeq) ∧
      (∀ k : ℕ, 1 ≤ k → (A k).card = classicalExtremalSeq k) ∧
      (∀ k : ℕ, 1 ≤ k → IsConfigFree classicalPrimes (A k)) := by
  rintro ⟨A, hmono, hsub, hcard, hfree⟩
  obtain ⟨_, himg2, _, _, himg5⟩ := image_Icc_classicalSmoothSeq_one_to_five
  obtain ⟨_, hf2, _, _, hf5⟩ := classicalExtremalSeq_one_to_five
  have hA5_sub : A 5 ⊆ {1, 2, 3, 4, 6} := himg5 ▸ hsub 5 (by decide)
  have hA5_card : (A 5).card = 4 := by rw [hcard 5 (by decide), hf5]
  have hA5_eq : A 5 = {1, 3, 4, 6} :=
    unique_optimal_classical_five hA5_sub (hfree 5 (by decide)) hA5_card
  have hA2_sub : A 2 ⊆ {1, 2} := himg2 ▸ hsub 2 (by decide)
  have hA2_card : (A 2).card = 2 := by rw [hcard 2 (by decide), hf2]
  have hA2_eq : A 2 = {1, 2} :=
    Finset.eq_of_subset_of_card_le hA2_sub (by rw [hA2_card]; decide)
  have h25 : A 2 ⊆ A 5 :=
    ((hmono 2 (by decide)).trans (hmono 3 (by decide))).trans (hmono 4 (by decide))
  have h2_mem : 2 ∈ A 5 := h25 (by rw [hA2_eq]; decide)
  rw [hA5_eq] at h2_mem
  simp at h2_mem

end NoNested

/-! ### Local Update Rules for $\Delta f(k)$ (Proposition 6.3) -/

section LocalUpdate

/-- Every positive $3$-smooth number $d_k$ (`1 ≤ k`) has a unique representation $d_k = 2^a 3^b$
with $a, b \in \mathbb{N}$. -/
theorem classicalSmoothSeq_eq_two_pow_mul_three_pow {k : ℕ} (hk : 1 ≤ k) :
    ∃! ab : ℕ × ℕ, classicalSmoothSeq k = 2 ^ ab.1 * 3 ^ ab.2 := by
  have hmem : classicalSmoothSeq k ∈ Nat.factoredNumbers classicalPrimes :=
    smoothSeq_mem_factoredNumbers classicalPrimes_prime classicalPrimes_nonempty hk
  refine ⟨((classicalSmoothSeq k).factorization 2, (classicalSmoothSeq k).factorization 3),
    (two_pow_mul_three_pow_factorization_eq_self hmem).symm, ?_⟩
  rintro ⟨a, b⟩ hab
  apply Prod.ext
  · dsimp only; rw [hab, factorization_two_pow_mul_three_pow]; simp
  · dsimp only; rw [hab, factorization_two_pow_mul_three_pow]; simp

private lemma lt_classicalSmoothSeq_of_mem_prev {k x : ℕ}
    (hx : x ∈ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq) :
    x < classicalSmoothSeq k := by
  rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
  have hj' := Finset.mem_Icc.mp hj
  have hk1 : 1 ≤ k := by omega
  have hjk : j < k := by omega
  exact strictMonoOn_smoothSeq classicalPrimes_prime classicalPrimes_nonempty hj'.1 hk1 hjk

private lemma le_classicalSmoothSeq_of_mem_prefix {k x : ℕ}
    (hx : x ∈ (Finset.Icc 1 k).image classicalSmoothSeq) :
    x ≤ classicalSmoothSeq k := by
  rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
  have hj' := Finset.mem_Icc.mp hj
  have hk1 : 1 ≤ k := by omega
  exact (strictMonoOn_smoothSeq classicalPrimes_prime classicalPrimes_nonempty).monotoneOn
    hj'.1 hk1 hj'.2

private lemma mem_prev_of_mem_factoredNumbers_lt {k m : ℕ}
    (hm : m ∈ Nat.factoredNumbers classicalPrimes) (hlt : m < classicalSmoothSeq k) :
    m ∈ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq := by
  have hm_Icc : m ∈ Nat.factoredNumbersIcc classicalPrimes (classicalSmoothSeq k) :=
    Nat.mem_factoredNumbersIcc_iff_mem_factoredNumbers.mpr ⟨hm, hlt.le⟩
  rw [classicalSmoothSeq_def,
    factoredNumbersIcc_smoothSeq_eq_image classicalPrimes_prime classicalPrimes_nonempty k]
    at hm_Icc
  rcases Finset.mem_image.mp hm_Icc with ⟨j, hj, rfl⟩
  have hj' := Finset.mem_Icc.mp hj
  have hjk : j ≠ k := fun h ↦ by subst h; exact hlt.false
  exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)

private lemma insert_subset_prefix {k : ℕ} (hk : 1 ≤ k) {A : Finset ℕ}
    (hA_sub : A ⊆ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq) :
    insert (classicalSmoothSeq k) A ⊆ (Finset.Icc 1 k).image classicalSmoothSeq := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxA
  · exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
  · exact Finset.image_subset_image (Finset.Icc_subset_Icc_right (Nat.sub_le k 1)) (hA_sub hxA)

private lemma classicalSmoothSeq_notMem_prev {k : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq) :
    classicalSmoothSeq k ∉ A := fun hmem ↦
  (lt_classicalSmoothSeq_of_mem_prev (hA_sub hmem)).false

private lemma two_pow_mul_three_pow_eq_three_mul {a b : ℕ} (hb : 0 < b) :
    2 ^ a * 3 ^ b = 3 * (2 ^ a * 3 ^ (b - 1)) := by
  have h3b : 3 ^ b = 3 * 3 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb]
  rw [h3b]
  ring

private lemma classicalExtremalDiff_eq_one_of_insert_free {k : ℕ} (hk : 1 ≤ k) {A : Finset ℕ}
    (hA_sub : A ⊆ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq)
    (hA_card : A.card = classicalExtremalSeq (k - 1))
    (hins_free : IsConfigFree classicalPrimes (insert (classicalSmoothSeq k) A)) :
    classicalExtremalDiff k = 1 := by
  have hnot : classicalSmoothSeq k ∉ A := classicalSmoothSeq_notMem_prev hA_sub
  have hge : classicalExtremalSeq (k - 1) + 1 ≤ classicalExtremalSeq k := by
    have hcard_ins : (insert (classicalSmoothSeq k) A).card = classicalExtremalSeq (k - 1) + 1 := by
      rw [Finset.card_insert_of_notMem hnot, hA_card]
    rw [← hcard_ins, classicalExtremalSeq_def]
    exact le_extremalSmoothSeq (insert_subset_prefix hk hA_sub) hins_free
  have hle : classicalExtremalSeq k ≤ classicalExtremalSeq (k - 1) + 1 :=
    extremalSmoothSeq_step_le_add_one classicalPrimes k
  rw [classicalExtremalDiff_def, extremalSmoothDiff_def, ite_eq_right_iff.mpr (by omega),
    ← classicalExtremalSeq_def, ← classicalExtremalSeq_def]
  omega

/-- Local update rule when $d_k = 2^a$ ($b = 0$): adding $d_k$ to any configuration-free subset of
$\{d_1, \dots, d_{k-1}\}$ creates no new forbidden triple, and consequently $\Delta f(k) = 1$. -/
theorem local_update_pow_two {k a : ℕ} (hk : 1 ≤ k)
    (hdk : classicalSmoothSeq k = 2 ^ a) :
    (∀ A ⊆ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq,
      IsConfigFree classicalPrimes A →
        IsConfigFree classicalPrimes (insert (classicalSmoothSeq k) A)) ∧
    classicalExtremalDiff k = 1 := by
  have hins : ∀ A ⊆ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq,
      IsConfigFree classicalPrimes A →
        IsConfigFree classicalPrimes (insert (classicalSmoothSeq k) A) := by
    intro A hA_sub hA_free
    rw [isConfigFree_classicalPrimes_iff] at hA_free ⊢
    intro n hn0 hn_ins h2n_ins h3n_ins
    have h3n_le : 3 * n ≤ classicalSmoothSeq k := by
      rcases Finset.mem_insert.mp h3n_ins with h | h
      · exact h.le
      · exact (lt_classicalSmoothSeq_of_mem_prev (hA_sub h)).le
    have hnA : n ∈ A := (Finset.mem_insert.mp hn_ins).resolve_left (by omega)
    have h2nA : 2 * n ∈ A := (Finset.mem_insert.mp h2n_ins).resolve_left (by omega)
    rcases Finset.mem_insert.mp h3n_ins with h3eq | h3nA
    · have h3dvd : 3 ∣ 2 ^ a := ⟨n, by rw [← hdk, h3eq]⟩
      have h3dvd2 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3dvd
      exact absurd h3dvd2 (by decide)
    · exact hA_free n hn0 hnA h2nA h3nA
  refine ⟨hins, ?_⟩
  obtain ⟨A, hA_sub, hA_free, hA_card⟩ :=
    exists_isConfigFree_card_eq_extremalSmoothSeq classicalPrimes (k - 1)
  change A ⊆ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq at hA_sub
  rw [← classicalExtremalSeq_def] at hA_card
  exact classicalExtremalDiff_eq_one_of_insert_free hk hA_sub hA_card (hins A hA_sub hA_free)

/-- When $d_k = 2^a 3^b$ with $b > 0$, both lower points $2^a 3^{b-1}$ and $2^{a+1} 3^{b-1}$
already belong to the previous prefix $\{d_1, \dots, d_{k-1}\}$. -/
theorem local_update_lower_points_mem {k a b : ℕ} (hb : 0 < b)
    (hdk : classicalSmoothSeq k = 2 ^ a * 3 ^ b) :
    2 ^ a * 3 ^ (b - 1) ∈ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq ∧
      2 ^ (a + 1) * 3 ^ (b - 1) ∈ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq := by
  have hpos : 0 < 2 ^ a * 3 ^ (b - 1) := mul_pos (pow_pos (by decide) a) (pow_pos (by decide) _)
  have hdk_eq : classicalSmoothSeq k = 3 * (2 ^ a * 3 ^ (b - 1)) :=
    hdk.trans (two_pow_mul_three_pow_eq_three_mul hb)
  have hlt1 : 2 ^ a * 3 ^ (b - 1) < classicalSmoothSeq k := by omega
  have hlt2 : 2 ^ (a + 1) * 3 ^ (b - 1) < classicalSmoothSeq k := by
    rw [pow_succ']
    have : 2 * 2 ^ a * 3 ^ (b - 1) = 2 * (2 ^ a * 3 ^ (b - 1)) := by ring
    omega
  exact ⟨mem_prev_of_mem_factoredNumbers_lt (two_pow_mul_three_pow_mem_factoredNumbers a (b - 1))
      hlt1,
    mem_prev_of_mem_factoredNumbers_lt (two_pow_mul_three_pow_mem_factoredNumbers (a + 1) (b - 1))
      hlt2⟩

/-- Uniqueness of the new forbidden triple when $d_k = 2^a 3^b$ with $b > 0$: any forbidden
triple $\{n, 2n, 3n\} \subseteq \{d_1, \dots, d_k\}$ containing $d_k$ must be
$\{2^a 3^{b-1}, 2^{a+1} 3^{b-1}, 2^a 3^b\}$. -/
theorem local_update_unique_new_triple {k a b : ℕ} (hb : 0 < b)
    (hdk : classicalSmoothSeq k = 2 ^ a * 3 ^ b) {n : ℕ} (hn : 0 < n)
    (h3n_mem : 3 * n ∈ (Finset.Icc 1 k).image classicalSmoothSeq)
    (hnew : n = classicalSmoothSeq k ∨ 2 * n = classicalSmoothSeq k ∨
      3 * n = classicalSmoothSeq k) :
    n = 2 ^ a * 3 ^ (b - 1) ∧
      2 * n = 2 ^ (a + 1) * 3 ^ (b - 1) ∧
      3 * n = 2 ^ a * 3 ^ b := by
  have h3n_le : 3 * n ≤ classicalSmoothSeq k := le_classicalSmoothSeq_of_mem_prefix h3n_mem
  have h3eq : 3 * n = classicalSmoothSeq k := by
    rcases hnew with h | h | h <;> omega
  have hdk_eq : classicalSmoothSeq k = 3 * (2 ^ a * 3 ^ (b - 1)) :=
    hdk.trans (two_pow_mul_three_pow_eq_three_mul hb)
  have hn_eq : n = 2 ^ a * 3 ^ (b - 1) := by omega
  refine ⟨hn_eq, ?_, h3eq.trans hdk⟩
  rw [hn_eq, pow_succ']
  ring

/-- Local update criterion when $d_k = 2^a 3^b$ with $b > 0$:
$\Delta f(k) = 1$ if and only if there exists an optimal configuration-free subset of
$\{d_1, \dots, d_{k-1}\}$ omitting at least one of $2^a 3^{b-1}$ or $2^{a+1} 3^{b-1}$. -/
theorem local_update_mul_three_iff {k a b : ℕ} (hk : 1 ≤ k) (hb : 0 < b)
    (hdk : classicalSmoothSeq k = 2 ^ a * 3 ^ b) :
    classicalExtremalDiff k = 1 ↔
      ∃ A ⊆ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq,
        IsConfigFree classicalPrimes A ∧ A.card = classicalExtremalSeq (k - 1) ∧
        (2 ^ a * 3 ^ (b - 1) ∉ A ∨ 2 ^ (a + 1) * 3 ^ (b - 1) ∉ A) := by
  have hdk_eq : classicalSmoothSeq k = 3 * (2 ^ a * 3 ^ (b - 1)) :=
    hdk.trans (two_pow_mul_three_pow_eq_three_mul hb)
  constructor
  · intro hdiff
    have hf_eq : classicalExtremalSeq k = classicalExtremalSeq (k - 1) + 1 := by
      have hmono := extremalSmoothSeq_mono_step classicalPrimes k
      rw [classicalExtremalDiff_def, extremalSmoothDiff_def,
        ite_eq_right_iff.mpr (by omega)] at hdiff
      rw [classicalExtremalSeq_def, classicalExtremalSeq_def]
      omega
    obtain ⟨B, hB_sub, hB_free, hB_card⟩ :=
      exists_isConfigFree_card_eq_extremalSmoothSeq classicalPrimes k
    change B ⊆ (Finset.Icc 1 k).image classicalSmoothSeq at hB_sub
    rw [← classicalExtremalSeq_def] at hB_card
    have hdk_mem : classicalSmoothSeq k ∈ B := by
      by_contra hnot
      have hB_prev : B ⊆ (Finset.Icc 1 (k - 1)).image classicalSmoothSeq := by
        intro x hx
        rcases Finset.mem_image.mp (hB_sub hx) with ⟨j, hj, rfl⟩
        have hj' := Finset.mem_Icc.mp hj
        have hjk : j ≠ k := fun h ↦ hnot (h ▸ hx)
        exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
      have hle : B.card ≤ classicalExtremalSeq (k - 1) :=
        le_extremalSmoothSeq hB_prev hB_free
      omega
    refine ⟨B.erase (classicalSmoothSeq k), ?_, hB_free.subset (Finset.erase_subset _ _), ?_, ?_⟩
    · intro x hx
      have hx' := Finset.mem_erase.mp hx
      rcases Finset.mem_image.mp (hB_sub hx'.2) with ⟨j, hj, rfl⟩
      have hj' := Finset.mem_Icc.mp hj
      have hjk : j ≠ k := fun h ↦ hx'.1 (h ▸ rfl)
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
    · have := Finset.card_erase_add_one hdk_mem
      omega
    · by_contra hboth
      push Not at hboth
      have h1B : 2 ^ a * 3 ^ (b - 1) ∈ B := Finset.mem_of_mem_erase hboth.1
      have h2B : 2 ^ (a + 1) * 3 ^ (b - 1) ∈ B := Finset.mem_of_mem_erase hboth.2
      have hpos : 0 < 2 ^ a * 3 ^ (b - 1) :=
        mul_pos (pow_pos (by decide) a) (pow_pos (by decide) _)
      have h2eq : 2 * (2 ^ a * 3 ^ (b - 1)) = 2 ^ (a + 1) * 3 ^ (b - 1) := by
        rw [pow_succ']
        ring
      exact (isConfigFree_classicalPrimes_iff.mp hB_free) (2 ^ a * 3 ^ (b - 1)) hpos h1B
        (h2eq.symm ▸ h2B) (hdk_eq ▸ hdk_mem)
  · rintro ⟨A, hA_sub, hA_free, hA_card, hmiss⟩
    refine classicalExtremalDiff_eq_one_of_insert_free hk hA_sub hA_card ?_
    rw [isConfigFree_classicalPrimes_iff] at hA_free ⊢
    intro n hn0 hn_ins h2n_ins h3n_ins
    have h3n_le : 3 * n ≤ classicalSmoothSeq k := by
      rcases Finset.mem_insert.mp h3n_ins with h | h
      · exact h.le
      · exact (lt_classicalSmoothSeq_of_mem_prev (hA_sub h)).le
    have hnA : n ∈ A := (Finset.mem_insert.mp hn_ins).resolve_left (by omega)
    have h2nA : 2 * n ∈ A := (Finset.mem_insert.mp h2n_ins).resolve_left (by omega)
    rcases Finset.mem_insert.mp h3n_ins with h3eq | h3nA
    · have huniq := local_update_unique_new_triple hb hdk hn0
        (insert_subset_prefix hk hA_sub h3n_ins) (Or.inr (Or.inr h3eq))
      rcases hmiss with h1 | h2
      · exact h1 (huniq.1 ▸ hnA)
      · exact h2 (huniq.2.1 ▸ h2nA)
    · exact hA_free n hn0 hnA h2nA h3nA

end LocalUpdate

end Papers.arxiv_2604_15515
