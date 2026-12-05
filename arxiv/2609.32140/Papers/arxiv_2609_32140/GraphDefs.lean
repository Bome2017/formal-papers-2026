module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "Unit fractions with semiprime
   denominators: an elementary proof of Erdős Problem #306", arXiv:2609.32140,
   https://arxiv.org/abs/2609.32140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.Data.Nat.Squarefree
public import Papers.arxiv_2609_32140.PrimeBounds

/-!
# Bipartite Semiprime Graph Construction and Tuning Lemma

This module formalizes Section 4 (`sec:construction`) of Shisheng Li, *Unit fractions with semiprime
denominators: an elementary proof of Erdős Problem #306* (`arXiv:2609.32140`).

## Main declarations

- `testPrimes`, `smallSide`, `largeSide`, `edgeSet`, `smallRecipSum`, `halfGraphMass`: the vertex
  sets `W`, `V = {2} ∪ B ∪ W`, and `U(Y)`, edge set `A(Y)`, small-side reciprocal sum `H_V`, and
  half graph mass `μ(Y)`, together with definitional `_def` and `@[simp]` membership `mem_*_iff`
  lemmas.
- `two_mem_smallSide`, `prime_of_mem_smallSide`, `prime_of_mem_largeSide`,
  `le_two_mul_sq_of_mem_smallSide`, `lt_of_mem_smallSide_of_mem_largeSide`,
  `disjoint_smallSide_largeSide`, `injOn_mul_smallSide_largeSide`, `sum_edgeSet_eq`,
  `halfGraphMass_eq`: basic primality, scale separation, disjointness, unique semiprime
  factorization of edges, and factorization of `halfGraphMass`.
- `card_testPrimes_le`, `exists_card_testPrimes_ge`, `prod_smallSide_le`,
  `half_le_smallRecipSum`, `smallRecipSum_le`, `exists_sum_inv_largeSide_pow_nine_ge`: the basic
  graph bounds on `|W|`, `∏_{v ∈ V} v`, `H_V`, and `∑_{u ∈ U(y^9)} 1 / u`.
- `exists_tuning_prime`: existence of a prime endpoint `Y ∈ (y^8, y^9]` tuning `μ(Y)` just below
  `a / b`.
- `sum_inv_subset_edgeSet_le_half`, `sum_inv_eq_of_modEq_int`: total subgraph mass bound `≤ 1 / 2`
  and deduction of exact rational equality from congruence modulo `1`.

## Source correspondence

- `testPrimes`, `smallSide`, `largeSide`, `edgeSet`, `smallRecipSum`, and `halfGraphMass`
  formalize `W`, `V`, `U(Y)`, `A(Y)`, `H_V`, and `μ(Y)` from Section 4 (`sec:construction`).
- `exists_card_testPrimes_ge`, `prod_smallSide_le`, `half_le_smallRecipSum`, `smallRecipSum_le`,
  and `exists_sum_inv_largeSide_pow_nine_ge` formalize the basic bounds `\eqref{eq:basic}`.
- `exists_tuning_prime` formalizes Lemma `\ref{lem:tuning}`.
- `sum_inv_subset_edgeSet_le_half` and `sum_inv_eq_of_modEq_int` formalize the mass-below-`1/2`
  congruence-to-equality reduction to Proposition `\ref{prop:core}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32140

open Finset

/-! ### Graph sides, edges, and reciprocal mass -/

/-- The set of test primes in `(y ^ 2, 2 * y ^ 2]`. -/
def testPrimes (y : ℕ) : Finset ℕ := (Finset.Ioc (y ^ 2) (2 * y ^ 2)).filter Nat.Prime

/-- Definitional unfolding lemma for `testPrimes`. -/
theorem testPrimes_def (y : ℕ) :
    testPrimes y = (Finset.Ioc (y ^ 2) (2 * y ^ 2)).filter Nat.Prime := rfl

/-- Membership characterization for `testPrimes`. -/
@[simp] theorem mem_testPrimes_iff {y w : ℕ} :
    w ∈ testPrimes y ↔ y ^ 2 < w ∧ w ≤ 2 * y ^ 2 ∧ w.Prime := by
  rw [testPrimes_def, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- The small side of the complete bipartite graph, consisting of `2`, the prime factors of `b`,
and the test primes in `(y ^ 2, 2 * y ^ 2]`. -/
def smallSide (b y : ℕ) : Finset ℕ := insert 2 (b.primeFactors ∪ testPrimes y)

/-- Definitional unfolding lemma for `smallSide`. -/
theorem smallSide_def (b y : ℕ) :
    smallSide b y = insert 2 (b.primeFactors ∪ testPrimes y) := rfl

/-- Membership characterization for `smallSide`. -/
@[simp] theorem mem_smallSide_iff {b y v : ℕ} :
    v ∈ smallSide b y ↔ v = 2 ∨ v ∈ b.primeFactors ∨ v ∈ testPrimes y := by
  rw [smallSide_def, Finset.mem_insert, Finset.mem_union]

/-- The large side of the complete bipartite graph, consisting of primes in `(y ^ 8, Y]`. -/
def largeSide (y Y : ℕ) : Finset ℕ := (Finset.Ioc (y ^ 8) Y).filter Nat.Prime

/-- Definitional unfolding lemma for `largeSide`. -/
theorem largeSide_def (y Y : ℕ) :
    largeSide y Y = (Finset.Ioc (y ^ 8) Y).filter Nat.Prime := rfl

/-- Membership characterization for `largeSide`. -/
@[simp] theorem mem_largeSide_iff {y Y u : ℕ} :
    u ∈ largeSide y Y ↔ y ^ 8 < u ∧ u ≤ Y ∧ u.Prime := by
  rw [largeSide_def, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩

/-- The edge set of the complete bipartite graph between `smallSide b y` and `largeSide y Y`,
represented by the semiprime products `v * u`. -/
def edgeSet (b y Y : ℕ) : Finset ℕ :=
  (smallSide b y ×ˢ largeSide y Y).image (fun p ↦ p.1 * p.2)

/-- Definitional unfolding lemma for `edgeSet`. -/
theorem edgeSet_def (b y Y : ℕ) :
    edgeSet b y Y = (smallSide b y ×ˢ largeSide y Y).image (fun p ↦ p.1 * p.2) := rfl

/-- Membership characterization for `edgeSet`. -/
@[simp] theorem mem_edgeSet_iff {b y Y n : ℕ} :
    n ∈ edgeSet b y Y ↔ ∃ v ∈ smallSide b y, ∃ u ∈ largeSide y Y, v * u = n := by
  rw [edgeSet_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨v, u⟩, hvu, rfl⟩
    rw [Finset.mem_product] at hvu
    exact ⟨v, hvu.1, u, hvu.2, rfl⟩
  · rintro ⟨v, hv, u, hu, rfl⟩
    exact ⟨(v, u), Finset.mem_product.mpr ⟨hv, hu⟩, rfl⟩

/-- The sum of reciprocals `∑ v ∈ smallSide b y, 1 / v` of vertices on the small side. -/
noncomputable def smallRecipSum (b y : ℕ) : ℝ := ∑ v ∈ smallSide b y, (1 : ℝ) / v

/-- Definitional unfolding lemma for `smallRecipSum`. -/
theorem smallRecipSum_def (b y : ℕ) :
    smallRecipSum b y = ∑ v ∈ smallSide b y, (1 : ℝ) / v := rfl

/-- Half the total reciprocal mass `(1 / 2) * ∑ n ∈ edgeSet b y Y, 1 / n` of the bipartite graph. -/
noncomputable def halfGraphMass (b y Y : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n ∈ edgeSet b y Y, (1 : ℝ) / n

/-- Definitional unfolding lemma for `halfGraphMass`. -/
theorem halfGraphMass_def (b y Y : ℕ) :
    halfGraphMass b y Y = (1 / 2 : ℝ) * ∑ n ∈ edgeSet b y Y, (1 : ℝ) / n := rfl

/-! ### Primality, scale separation, disjointness, and factorization -/

/-- The prime `2` always belongs to `smallSide b y`. -/
theorem two_mem_smallSide (b y : ℕ) : 2 ∈ smallSide b y := by
  rw [mem_smallSide_iff]
  exact Or.inl rfl

/-- Every vertex in `smallSide b y` is prime. -/
theorem prime_of_mem_smallSide {b y v : ℕ} (hv : v ∈ smallSide b y) : v.Prime := by
  rw [mem_smallSide_iff] at hv
  rcases hv with rfl | hv | hv
  · exact Nat.prime_two
  · exact Nat.prime_of_mem_primeFactors hv
  · exact (mem_testPrimes_iff.mp hv).2.2

/-- Every vertex in `largeSide y Y` is prime. -/
theorem prime_of_mem_largeSide {y Y u : ℕ} (hu : u ∈ largeSide y Y) : u.Prime :=
  (mem_largeSide_iff.mp hu).2.2

/-- For `1 ≤ y` and all prime factors of `b` strictly below `y`, every vertex in `smallSide b y`
is at most `2 * y ^ 2`. -/
theorem le_two_mul_sq_of_mem_smallSide {b y v : ℕ} (hy : 1 ≤ y)
    (hb : ∀ r ∈ b.primeFactors, r < y) (hv : v ∈ smallSide b y) : v ≤ 2 * y ^ 2 := by
  rw [mem_smallSide_iff] at hv
  rcases hv with rfl | hv | hv
  · have hy2 : 1 ≤ y ^ 2 := Nat.one_le_pow 2 y hy
    omega
  · have hlt : v < y := hb v hv
    have hy_le : y ≤ y ^ 2 := Nat.le_self_pow (by norm_num) y
    omega
  · exact (mem_testPrimes_iff.mp hv).2.1

/-- For `2 ≤ y` and all prime factors of `b` strictly below `y`, every vertex in `smallSide b y`
is strictly less than every vertex in `largeSide y Y`. -/
theorem lt_of_mem_smallSide_of_mem_largeSide {b y Y v u : ℕ} (hy : 2 ≤ y)
    (hb : ∀ r ∈ b.primeFactors, r < y) (hv : v ∈ smallSide b y) (hu : u ∈ largeSide y Y) :
    v < u := by
  have hv_le : v ≤ 2 * y ^ 2 := le_two_mul_sq_of_mem_smallSide (by omega) hb hv
  have hu_gt : y ^ 8 < u := (mem_largeSide_iff.mp hu).1
  have hpow : 2 * y ^ 2 ≤ y ^ 8 := by
    calc
      2 * y ^ 2 ≤ y * y ^ 2 := Nat.mul_le_mul_right (y ^ 2) hy
      _ = y ^ 3 := by ring
      _ ≤ y ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- For `2 ≤ y` and all prime factors of `b` strictly below `y`, `smallSide b y` and
`largeSide y Y` are disjoint. -/
theorem disjoint_smallSide_largeSide {b y Y : ℕ} (hy : 2 ≤ y)
    (hb : ∀ r ∈ b.primeFactors, r < y) : Disjoint (smallSide b y) (largeSide y Y) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  exact (lt_of_mem_smallSide_of_mem_largeSide hy hb hv1 hv2).false

/-- For `2 ≤ y` and all prime factors of `b` strictly below `y`, multiplication of vertex pairs
is injective on `smallSide b y ×ˢ largeSide y Y`. -/
theorem injOn_mul_smallSide_largeSide {b y Y : ℕ} (hy : 2 ≤ y)
    (hb : ∀ r ∈ b.primeFactors, r < y) :
    Set.InjOn (fun p : ℕ × ℕ ↦ p.1 * p.2) (smallSide b y ×ˢ largeSide y Y : Set (ℕ × ℕ)) := by
  rintro ⟨v₁, u₁⟩ h1 ⟨v₂, u₂⟩ h2 heq
  simp only [Set.mem_prod, Finset.mem_coe] at h1 h2
  have hv₁ : v₁.Prime := prime_of_mem_smallSide h1.1
  have hu₁ : u₁.Prime := prime_of_mem_largeSide h1.2
  have hv₂ : v₂.Prime := prime_of_mem_smallSide h2.1
  have hu₂ : u₂.Prime := prime_of_mem_largeSide h2.2
  have hlt : v₂ < u₁ := lt_of_mem_smallSide_of_mem_largeSide hy hb h2.1 h1.2
  have hdvd : u₁ ∣ v₂ * u₂ := ⟨v₁, by linarith⟩
  have hu₁_eq : u₁ = u₂ := by
    rcases hu₁.dvd_mul.mp hdvd with h | h
    · rcases (Nat.dvd_prime hv₂).mp h with h1' | h1'
      · exact absurd h1' hu₁.ne_one
      · exact absurd h1'.symm hlt.ne
    · exact ((Nat.dvd_prime hu₂).mp h).resolve_left hu₁.ne_one
  subst hu₁_eq
  have hv₁_eq : v₁ = v₂ := Nat.eq_of_mul_eq_mul_right hu₁.pos heq
  subst hv₁_eq
  rfl

/-- Decomposition of a sum over `edgeSet b y Y` as a double sum over `smallSide b y` and
`largeSide y Y`. -/
theorem sum_edgeSet_eq {M : Type*} [AddCommMonoid M] {b y Y : ℕ} (hy : 2 ≤ y)
    (hb : ∀ r ∈ b.primeFactors, r < y) (f : ℕ → M) :
    ∑ n ∈ edgeSet b y Y, f n = ∑ v ∈ smallSide b y, ∑ u ∈ largeSide y Y, f (v * u) := by
  have hinj := injOn_mul_smallSide_largeSide (Y := Y) hy hb
  rw [← Finset.coe_product] at hinj
  rw [edgeSet_def, Finset.sum_image (fun p₁ hp₁ p₂ hp₂ heq ↦ hinj hp₁ hp₂ heq),
    Finset.sum_product]

/-- Factorization of `halfGraphMass b y Y` as `(1 / 2) * smallRecipSum b y` times the reciprocal
sum over `largeSide y Y`. -/
theorem halfGraphMass_eq {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y) :
    halfGraphMass b y Y =
      (1 / 2 : ℝ) * smallRecipSum b y * ∑ u ∈ largeSide y Y, (1 : ℝ) / u := by
  rw [halfGraphMass_def, sum_edgeSet_eq hy hb, smallRecipSum_def]
  have hterm :
      (∑ v ∈ smallSide b y, ∑ u ∈ largeSide y Y, (1 : ℝ) / ((v * u : ℕ) : ℝ)) =
        (∑ v ∈ smallSide b y, (1 : ℝ) / v) * ∑ u ∈ largeSide y Y, (1 : ℝ) / u := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    push_cast
    rw [one_div_mul_one_div]
  rw [hterm, mul_assoc]

/-! ### Basic graph bounds -/

/-- Upper bound on the number of test primes: `(testPrimes y).card ≤ y ^ 2`. -/
theorem card_testPrimes_le (y : ℕ) : (testPrimes y).card ≤ y ^ 2 := by
  rw [testPrimes_def]
  calc
    ((Finset.Ioc (y ^ 2) (2 * y ^ 2)).filter Nat.Prime).card
        ≤ (Finset.Ioc (y ^ 2) (2 * y ^ 2)).card := Finset.card_filter_le _ _
    _ = 2 * y ^ 2 - y ^ 2 := Nat.card_Ioc _ _
    _ = y ^ 2 := by omega

/-- Lower bound on the number of test primes: for all sufficiently large `y` (with threshold at
least `12`), `y ^ 2 / (8 * Real.log y) ≤ (testPrimes y).card`. -/
theorem exists_card_testPrimes_ge :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧
      ∀ y : ℕ, y₀ ≤ y → (y : ℝ) ^ 2 / (8 * Real.log y) ≤ ((testPrimes y).card : ℝ) := by
  obtain ⟨X₀, _, hX₀⟩ := exists_primeCounting_sub_half_ge
  refine ⟨max 12 (Nat.ceil X₀), le_max_left 12 _, fun y hy ↦ ?_⟩
  have hy12 : 12 ≤ y := le_trans (le_max_left 12 _) hy
  have hy_ceil : Nat.ceil X₀ ≤ y := le_trans (le_max_right 12 _) hy
  have hx_ge : X₀ ≤ 2 * (y : ℝ) ^ 2 := by
    have h1 : X₀ ≤ (y : ℝ) := Nat.ceil_le.mp hy_ceil
    have h2 : (y : ℝ) ≤ (y : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
      nlinarith
    linarith
  have hpi := hX₀ (2 * (y : ℝ) ^ 2) hx_ge
  have hfl1 : ⌊2 * (y : ℝ) ^ 2⌋₊ = 2 * y ^ 2 := by
    rw [show (2 : ℝ) * (y : ℝ) ^ 2 = ((2 * y ^ 2 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hfl2 : ⌊(2 * (y : ℝ) ^ 2) / 2⌋₊ = y ^ 2 := by
    rw [show (2 * (y : ℝ) ^ 2) / 2 = ((y ^ 2 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
  have hcard :
      ((testPrimes y).card : ℝ) =
        (((2 * y ^ 2).primeCounting : ℝ) - ((y ^ 2).primeCounting : ℝ)) := by
    have hpi_eq :
        ∀ m : ℕ, m.primeCounting = ((Finset.Ioc 0 m).filter Nat.Prime).card := by
      intro m
      rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Ioc_zero]
    have hle : y ^ 2 ≤ 2 * y ^ 2 := by omega
    have hunion :
        Finset.Ioc 0 (2 * y ^ 2) = Finset.Ioc 0 (y ^ 2) ∪ Finset.Ioc (y ^ 2) (2 * y ^ 2) :=
      (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hle).symm
    have hdisj :
        Disjoint ((Finset.Ioc 0 (y ^ 2)).filter Nat.Prime)
          ((Finset.Ioc (y ^ 2) (2 * y ^ 2)).filter Nat.Prime) :=
      Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)
    have hnat :
        (2 * y ^ 2).primeCounting = (y ^ 2).primeCounting + (testPrimes y).card := by
      rw [hpi_eq (2 * y ^ 2), hpi_eq (y ^ 2), testPrimes_def, hunion, Finset.filter_union,
        Finset.card_union_of_disjoint hdisj]
    have hmono : (y ^ 2).primeCounting ≤ (2 * y ^ 2).primeCounting :=
      Nat.monotone_primeCounting hle
    have hsub : (testPrimes y).card = (2 * y ^ 2).primeCounting - (y ^ 2).primeCounting := by
      omega
    rw [hsub, Nat.cast_sub hmono]
  rw [hfl1, hfl2, ← hcard] at hpi
  have hlog_y_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlog_eq : Real.log (2 * (y : ℝ) ^ 2) = Real.log 2 + 2 * Real.log (y : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    ring
  have h7log2_le : 7 * Real.log 2 ≤ 2 * Real.log (y : ℝ) := by
    have hpow_nat : (2 : ℕ) ^ 7 ≤ y ^ 2 := by
      calc
        (2 : ℕ) ^ 7 = 128 := by norm_num
        _ ≤ 12 ^ 2 := by norm_num
        _ ≤ y ^ 2 := Nat.pow_le_pow_left hy12 2
    have hpow_real : ((2 : ℝ) ^ 7) ≤ (y : ℝ) ^ 2 := by exact_mod_cast hpow_nat
    have hlog_le := Real.log_le_log (by norm_num) hpow_real
    rwa [Real.log_pow, Real.log_pow] at hlog_le
  have hdenom_le : 7 * Real.log (2 * (y : ℝ) ^ 2) ≤ 16 * Real.log (y : ℝ) := by
    rw [hlog_eq]
    linarith
  have hdenom_pos : 0 < 7 * Real.log (2 * (y : ℝ) ^ 2) := by
    have : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [hlog_eq]
    linarith
  have hdiv_le :
      (y : ℝ) ^ 2 / (8 * Real.log (y : ℝ)) ≤
        (2 * (y : ℝ) ^ 2) / (7 * Real.log (2 * (y : ℝ) ^ 2)) := by
    rw [show (y : ℝ) ^ 2 / (8 * Real.log (y : ℝ)) =
        (2 * (y : ℝ) ^ 2) / (16 * Real.log (y : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) hdenom_pos hdenom_le
  exact le_trans hdiv_le hpi

/-- Product bound on the small side: for squarefree `b` and `2 ≤ y`, the product of all primes in
`smallSide b y` is at most `2 * b * 16 ^ (y ^ 2)`. -/
theorem prod_smallSide_le {b y : ℕ} (hb : Squarefree b) (hy : 2 ≤ y) :
    ∏ v ∈ smallSide b y, v ≤ 2 * b * 16 ^ (y ^ 2) := by
  rw [smallSide_def]
  have hins :
      ∏ v ∈ insert 2 (b.primeFactors ∪ testPrimes y), v ≤
        2 * ∏ v ∈ (b.primeFactors ∪ testPrimes y), v := by
    by_cases h2 : 2 ∈ b.primeFactors ∪ testPrimes y
    · rw [Finset.insert_eq_of_mem h2]
      exact Nat.le_mul_of_pos_left _ zero_lt_two
    · rw [Finset.prod_insert h2]
  have hunion :
      ∏ v ∈ (b.primeFactors ∪ testPrimes y), v ≤
        (∏ v ∈ b.primeFactors, v) * (∏ w ∈ testPrimes y, w) := by
    have hinter : 1 ≤ ∏ v ∈ b.primeFactors ∩ testPrimes y, v := by
      refine Finset.one_le_prod fun v hv ↦ ?_
      exact (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hv).1).pos
    calc
      ∏ v ∈ (b.primeFactors ∪ testPrimes y), v
          = (∏ v ∈ (b.primeFactors ∪ testPrimes y), v) * 1 := (mul_one _).symm
      _ ≤ (∏ v ∈ (b.primeFactors ∪ testPrimes y), v) *
            (∏ v ∈ b.primeFactors ∩ testPrimes y, v) :=
          Nat.mul_le_mul_left _ hinter
      _ = (∏ v ∈ b.primeFactors, v) * (∏ w ∈ testPrimes y, w) :=
          Finset.prod_union_inter
  have hprod_b : ∏ v ∈ b.primeFactors, v ≤ b :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hb.ne_zero) (Nat.prod_primeFactors_dvd b)
  have hprod_test : ∏ w ∈ testPrimes y, w ≤ 16 ^ (y ^ 2) := by
    have h4_le : 4 ≤ y ^ 2 := by nlinarith
    have hsub : testPrimes y ⊆ (Finset.range (2 * y ^ 2 + 1)).filter Nat.Prime := by
      intro w hw
      rw [mem_testPrimes_iff] at hw
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hw.2.2⟩
    have hle_prim : ∏ w ∈ testPrimes y, w ≤ primorial (2 * y ^ 2) := by
      rw [primorial]
      refine Finset.prod_le_prod_of_subset_of_one_le hsub fun w hw _ ↦ ?_
      exact (Finset.mem_filter.mp hw).2.pos
    have h4 : primorial (2 * y ^ 2) ≤ 4 ^ (2 * y ^ 2) := primorial_le_four_pow_nat (2 * y ^ 2)
    have h16 : 4 ^ (2 * y ^ 2) = 16 ^ (y ^ 2) := by
      rw [pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num]
    exact le_trans hle_prim (h16 ▸ h4)
  calc
    ∏ v ∈ insert 2 (b.primeFactors ∪ testPrimes y), v
        ≤ 2 * ∏ v ∈ (b.primeFactors ∪ testPrimes y), v := hins
    _ ≤ 2 * ((∏ v ∈ b.primeFactors, v) * (∏ w ∈ testPrimes y, w)) :=
        Nat.mul_le_mul_left 2 hunion
    _ ≤ 2 * (b * 16 ^ (y ^ 2)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul hprod_b hprod_test)
    _ = 2 * b * 16 ^ (y ^ 2) := by ring

/-- Lower bound on the reciprocal sum of the small side: `1 / 2 ≤ smallRecipSum b y`. -/
theorem half_le_smallRecipSum (b y : ℕ) : (1 / 2 : ℝ) ≤ smallRecipSum b y := by
  rw [smallRecipSum_def]
  have h2 : (2 : ℕ) ∈ smallSide b y := two_mem_smallSide b y
  have hsingle : (1 : ℝ) / ((2 : ℕ) : ℝ) ≤ ∑ v ∈ smallSide b y, (1 : ℝ) / v :=
    Finset.single_le_sum (f := fun v : ℕ ↦ (1 : ℝ) / v) (fun _ _ ↦ by positivity) h2
  have hhalf : (1 / 2 : ℝ) = (1 : ℝ) / ((2 : ℕ) : ℝ) := by norm_num
  exact hhalf ▸ hsingle

/-- Upper bound on the reciprocal sum of the small side:
`smallRecipSum b y ≤ 3 / 2 + ∑ r ∈ b.primeFactors, 1 / r`. -/
theorem smallRecipSum_le (b y : ℕ) :
    smallRecipSum b y ≤ 3 / 2 + ∑ r ∈ b.primeFactors, (1 : ℝ) / r := by
  rw [smallRecipSum_def, smallSide_def]
  have hins :
      ∑ v ∈ insert 2 (b.primeFactors ∪ testPrimes y), (1 : ℝ) / v ≤
        (1 : ℝ) / 2 + ∑ v ∈ b.primeFactors ∪ testPrimes y, (1 : ℝ) / v := by
    by_cases h2 : 2 ∈ b.primeFactors ∪ testPrimes y
    · rw [Finset.insert_eq_of_mem h2]
      linarith
    · rw [Finset.sum_insert h2]
      norm_num
  have hunion :
      ∑ v ∈ b.primeFactors ∪ testPrimes y, (1 : ℝ) / v ≤
        (∑ r ∈ b.primeFactors, (1 : ℝ) / r) + ∑ w ∈ testPrimes y, (1 : ℝ) / w := by
    have hinter : 0 ≤ ∑ v ∈ b.primeFactors ∩ testPrimes y, (1 : ℝ) / v :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have hEq :
        (∑ v ∈ b.primeFactors ∪ testPrimes y, (1 : ℝ) / v) +
            ∑ v ∈ b.primeFactors ∩ testPrimes y, (1 : ℝ) / v =
          (∑ r ∈ b.primeFactors, (1 : ℝ) / r) + ∑ w ∈ testPrimes y, (1 : ℝ) / w :=
      Finset.sum_union_inter
    linarith
  have htest : ∑ w ∈ testPrimes y, (1 : ℝ) / w ≤ 1 := by
    by_cases hy : y = 0
    · subst hy
      have hempty : testPrimes 0 = ∅ := by
        ext w
        simp only [mem_testPrimes_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, Finset.notMem_empty, iff_false, not_and]
        omega
      rw [hempty, Finset.sum_empty]
      norm_num
    · have hy_pos : 0 < y := Nat.pos_of_ne_zero hy
      have hy2_pos : (0 : ℝ) < (y : ℝ) ^ 2 := by positivity
      have hterm : ∀ w ∈ testPrimes y, (1 : ℝ) / w ≤ (1 : ℝ) / (y : ℝ) ^ 2 := by
        intro w hw
        have hw_gt : y ^ 2 < w := (mem_testPrimes_iff.mp hw).1
        have hw_le : (y : ℝ) ^ 2 ≤ (w : ℝ) := by exact_mod_cast hw_gt.le
        exact one_div_le_one_div_of_le hy2_pos hw_le
      calc
        ∑ w ∈ testPrimes y, (1 : ℝ) / w
            ≤ ∑ _w ∈ testPrimes y, (1 : ℝ) / (y : ℝ) ^ 2 := Finset.sum_le_sum hterm
        _ = ((testPrimes y).card : ℝ) * ((1 : ℝ) / (y : ℝ) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (y : ℝ) ^ 2 * ((1 : ℝ) / (y : ℝ) ^ 2) := by
            have hcard : ((testPrimes y).card : ℝ) ≤ (y : ℝ) ^ 2 := by
              exact_mod_cast card_testPrimes_le y
            exact mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 1 := by field_simp
  linarith

/-- For all sufficiently large integers `y`, the reciprocal sum over `largeSide y (y ^ 9)` is at
least `cU`. -/
theorem exists_sum_inv_largeSide_pow_nine_ge :
    ∃ y₀ : ℕ, 2 ≤ y₀ ∧
      ∀ y : ℕ, y₀ ≤ y → cU ≤ ∑ u ∈ largeSide y (y ^ 9), (1 : ℝ) / u := by
  obtain ⟨y₀, hy₀, hsum⟩ := exists_sum_primes_Ioc_pow_eight_pow_nine_ge
  refine ⟨y₀, hy₀, fun y hy ↦ ?_⟩
  rw [largeSide_def]
  exact hsum y hy

/-! ### Tuning lemma and congruence-to-equality reduction -/

/-- Tuning lemma: for positive `a` and squarefree `b` with `(a : ℝ) / b ≤ eta`, for every
sufficiently large integer `y`, there exists a prime `Y ∈ (y ^ 8, y ^ 9]` such that
`halfGraphMass b y Y` lies within `smallRecipSum b y / (2 * y ^ 8)` below `(a : ℝ) / b`, is at
least `(a : ℝ) / (2 * b)`, and `largeSide y Y` has cardinality at least
`((a : ℝ) / b) * y ^ 8 / smallRecipSum b y`. -/
theorem exists_tuning_prime {a b : ℕ} (ha : 0 < a) (hb : Squarefree b) (htau : (a : ℝ) / b ≤ eta) :
    ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y →
      ∃ Y : ℕ, Y.Prime ∧ y ^ 8 < Y ∧ Y ≤ y ^ 9 ∧
        0 ≤ (a : ℝ) / b - halfGraphMass b y Y ∧
        (a : ℝ) / b - halfGraphMass b y Y ≤ smallRecipSum b y / (2 * (y : ℝ) ^ 8) ∧
        (a : ℝ) / (2 * b) ≤ halfGraphMass b y Y ∧
        ((a : ℝ) / b) * (y : ℝ) ^ 8 / smallRecipSum b y ≤ ((largeSide y Y).card : ℝ) := by
  obtain ⟨y₁, hy₁, hsum_cU⟩ := exists_sum_inv_largeSide_pow_nine_ge
  let U_b : ℝ := 3 / 2 + ∑ r ∈ b.primeFactors, (1 : ℝ) / r
  refine ⟨max y₁ (max (b + 1) (Nat.ceil ((b : ℝ) * U_b))), fun y hy ↦ ?_⟩
  have hy_y1 : y₁ ≤ y := le_trans (le_max_left _ _) hy
  have hy_b1 : b + 1 ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have hy_ceil : Nat.ceil ((b : ℝ) * U_b) ≤ y :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hy2 : 2 ≤ y := le_trans hy₁ hy_y1
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  have hb_lt : ∀ r ∈ b.primeFactors, r < y := fun r hr ↦
    lt_of_le_of_lt (Nat.le_of_dvd hb_pos (Nat.dvd_of_mem_primeFactors hr)) (by omega)
  have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr (by omega)
  have hU_b_pos : 0 < U_b := by
    have hnonneg : 0 ≤ ∑ r ∈ b.primeFactors, (1 : ℝ) / r :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    dsimp only [U_b]
    linarith
  have hstep_le : smallRecipSum b y / (2 * (y : ℝ) ^ 8) ≤ (a : ℝ) / (2 * b) := by
    have hceil_le : (b : ℝ) * U_b ≤ (y : ℝ) := Nat.ceil_le.mp hy_ceil
    have hy_pow8 : (y : ℝ) ≤ (y : ℝ) ^ 8 := by
      have hy1_r : (1 : ℝ) ≤ y := by exact_mod_cast (by omega : 1 ≤ y)
      calc
        (y : ℝ) = (y : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (y : ℝ) ^ 8 := pow_le_pow_right₀ hy1_r (by norm_num)
    have hsmall_le : smallRecipSum b y ≤ U_b := smallRecipSum_le b y
    have hb_r_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb_pos
    have ha_r_ge1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hprod_le : (b : ℝ) * smallRecipSum b y ≤ (y : ℝ) ^ 8 := by
      calc
        (b : ℝ) * smallRecipSum b y ≤ (b : ℝ) * U_b :=
            mul_le_mul_of_nonneg_left hsmall_le hb_r_pos.le
        _ ≤ (y : ℝ) := hceil_le
        _ ≤ (y : ℝ) ^ 8 := hy_pow8
    calc
      smallRecipSum b y / (2 * (y : ℝ) ^ 8)
          = ((b : ℝ) * smallRecipSum b y) / (2 * (b : ℝ) * (y : ℝ) ^ 8) := by
              field_simp
      _ ≤ (y : ℝ) ^ 8 / (2 * (b : ℝ) * (y : ℝ) ^ 8) :=
          div_le_div_of_nonneg_right hprod_le (by positivity)
      _ = 1 / (2 * (b : ℝ)) := by field_simp
      _ ≤ (a : ℝ) / (2 * b) :=
          div_le_div_of_nonneg_right ha_r_ge1 (by positivity)
  have hU_nonempty : (largeSide y (y ^ 9)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hge := hsum_cU y hy_y1
    rw [hempty, Finset.sum_empty, cU_def] at hge
    norm_num at hge
  set S_good : Finset ℕ :=
    (largeSide y (y ^ 9)).filter (fun Z ↦ halfGraphMass b y Z ≤ (a : ℝ) / b)
  have hS_good_nonempty : S_good.Nonempty := by
    let Y₁ : ℕ := (largeSide y (y ^ 9)).min' hU_nonempty
    have hY₁_mem : Y₁ ∈ largeSide y (y ^ 9) := Finset.min'_mem _ hU_nonempty
    have hY₁_prop := mem_largeSide_iff.mp hY₁_mem
    have hlarge_Y₁ : largeSide y Y₁ = {Y₁} := by
      ext u
      rw [mem_largeSide_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨hu1, hu2, hu3⟩
        have hu_mem : u ∈ largeSide y (y ^ 9) :=
          mem_largeSide_iff.mpr ⟨hu1, le_trans hu2 hY₁_prop.2.1, hu3⟩
        exact le_antisymm hu2 (Finset.min'_le _ u hu_mem)
      · rintro rfl
        exact ⟨hY₁_prop.1, le_rfl, hY₁_prop.2.2⟩
    have hmass_Y₁ : halfGraphMass b y Y₁ ≤ (a : ℝ) / b := by
      rw [halfGraphMass_eq hy2 hb_lt, hlarge_Y₁, Finset.sum_singleton]
      have hY₁_ge : (y : ℝ) ^ 8 ≤ (Y₁ : ℝ) := by exact_mod_cast hY₁_prop.1.le
      have hinv_le : (1 : ℝ) / Y₁ ≤ (1 : ℝ) / (y : ℝ) ^ 8 :=
        one_div_le_one_div_of_le (by positivity) hY₁_ge
      have hsmall_nonneg : 0 ≤ smallRecipSum b y :=
        le_trans (by norm_num) (half_le_smallRecipSum b y)
      have hmass_le_step :
          (1 / 2 : ℝ) * smallRecipSum b y * ((1 : ℝ) / Y₁) ≤
            smallRecipSum b y / (2 * (y : ℝ) ^ 8) := by
        calc
          (1 / 2 : ℝ) * smallRecipSum b y * ((1 : ℝ) / Y₁)
              ≤ (1 / 2 : ℝ) * smallRecipSum b y * ((1 : ℝ) / (y : ℝ) ^ 8) :=
                  mul_le_mul_of_nonneg_left hinv_le (by positivity)
          _ = smallRecipSum b y / (2 * (y : ℝ) ^ 8) := by ring
      have ha_div_le : (a : ℝ) / (2 * b) ≤ (a : ℝ) / b := by
        have h1 : (0 : ℝ) ≤ (a : ℝ) / b := by positivity
        rw [show (a : ℝ) / (2 * b) = ((a : ℝ) / b) / 2 by ring]
        linarith
      exact le_trans hmass_le_step (le_trans hstep_le ha_div_le)
    exact ⟨Y₁, Finset.mem_filter.mpr ⟨hY₁_mem, hmass_Y₁⟩⟩
  set Y : ℕ := S_good.max' hS_good_nonempty
  have hY_mem : Y ∈ S_good := Finset.max'_mem S_good hS_good_nonempty
  have hY_large : Y ∈ largeSide y (y ^ 9) := (Finset.mem_filter.mp hY_mem).1
  have hY_mass : halfGraphMass b y Y ≤ (a : ℝ) / b := (Finset.mem_filter.mp hY_mem).2
  have hY_prop := mem_largeSide_iff.mp hY_large
  set T_gt : Finset ℕ := (largeSide y (y ^ 9)).filter (Y < ·)
  have hT_gt_nonempty : T_gt.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hlarge_eq : largeSide y Y = largeSide y (y ^ 9) := by
      ext u
      rw [mem_largeSide_iff, mem_largeSide_iff]
      constructor
      · rintro ⟨hu1, hu2, hu3⟩
        exact ⟨hu1, le_trans hu2 hY_prop.2.1, hu3⟩
      · rintro ⟨hu1, hu2, hu3⟩
        have hu_mem : u ∈ largeSide y (y ^ 9) := mem_largeSide_iff.mpr ⟨hu1, hu2, hu3⟩
        have hu_not_gt : ¬ (Y < u) := by
          intro hgt
          have hmem_empty : u ∈ (∅ : Finset ℕ) := hempty ▸ Finset.mem_filter.mpr ⟨hu_mem, hgt⟩
          simp at hmem_empty
        exact ⟨hu1, not_lt.mp hu_not_gt, hu3⟩
    have hmass_y9 : cU / 4 ≤ halfGraphMass b y (y ^ 9) := by
      rw [halfGraphMass_eq hy2 hb_lt]
      have h1 : (1 / 2 : ℝ) ≤ smallRecipSum b y := half_le_smallRecipSum b y
      have h2 : cU ≤ ∑ u ∈ largeSide y (y ^ 9), (1 : ℝ) / u := hsum_cU y hy_y1
      have hcU_pos : 0 < cU := by rw [cU_def]; norm_num
      have h1_mul : (1 / 2 : ℝ) * (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) * smallRecipSum b y := by linarith
      calc
        cU / 4 = ((1 / 2 : ℝ) * (1 / 2 : ℝ)) * cU := by ring
        _ ≤ ((1 / 2 : ℝ) * smallRecipSum b y) * cU :=
            mul_le_mul_of_nonneg_right h1_mul hcU_pos.le
        _ ≤ (1 / 2 : ℝ) * smallRecipSum b y * ∑ u ∈ largeSide y (y ^ 9), (1 : ℝ) / u :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    have hmass_eq_y9 : halfGraphMass b y Y = halfGraphMass b y (y ^ 9) := by
      rw [halfGraphMass_eq hy2 hb_lt, halfGraphMass_eq hy2 hb_lt, hlarge_eq]
    have heta_le : eta ≤ (1 / 8 : ℝ) * cU := by
      rw [eta_def]
      exact min_le_right _ _
    have hcU_eq : cU = 1 / 50 := cU_def
    linarith
  let Y' : ℕ := T_gt.min' hT_gt_nonempty
  have hY'_mem : Y' ∈ T_gt := Finset.min'_mem T_gt hT_gt_nonempty
  have hY'_large : Y' ∈ largeSide y (y ^ 9) := (Finset.mem_filter.mp hY'_mem).1
  have hY_lt_Y' : Y < Y' := (Finset.mem_filter.mp hY'_mem).2
  have hY'_prop := mem_largeSide_iff.mp hY'_large
  have hY'_not_mem : Y' ∉ largeSide y Y := by
    intro hmem
    have hle : Y' ≤ Y := (mem_largeSide_iff.mp hmem).2.1
    omega
  have hlarge_Y' : largeSide y Y' = insert Y' (largeSide y Y) := by
    ext u
    rw [Finset.mem_insert, mem_largeSide_iff, mem_largeSide_iff]
    constructor
    · rintro ⟨hu1, hu2, hu3⟩
      rcases le_or_gt u Y with hle | hgt
      · exact Or.inr ⟨hu1, hle, hu3⟩
      · have hu_mem : u ∈ largeSide y (y ^ 9) :=
          mem_largeSide_iff.mpr ⟨hu1, le_trans hu2 hY'_prop.2.1, hu3⟩
        have hu_T : u ∈ T_gt := Finset.mem_filter.mpr ⟨hu_mem, hgt⟩
        exact Or.inl (le_antisymm hu2 (Finset.min'_le T_gt u hu_T))
    · rintro (rfl | ⟨hu1, hu2, hu3⟩)
      · exact ⟨hY'_prop.1, le_rfl, hY'_prop.2.2⟩
      · exact ⟨hu1, le_trans hu2 hY_lt_Y'.le, hu3⟩
  have hY'_gt_tau : (a : ℝ) / b < halfGraphMass b y Y' := by
    by_contra hle
    push Not at hle
    have hY'_good : Y' ∈ S_good := Finset.mem_filter.mpr ⟨hY'_large, hle⟩
    have hY'_le_Y : Y' ≤ Y := Finset.le_max' S_good Y' hY'_good
    omega
  have hmass_Y' :
      halfGraphMass b y Y' =
        halfGraphMass b y Y + (1 / 2 : ℝ) * smallRecipSum b y * ((1 : ℝ) / Y') := by
    rw [halfGraphMass_eq hy2 hb_lt, halfGraphMass_eq hy2 hb_lt, hlarge_Y',
      Finset.sum_insert hY'_not_mem]
    ring
  have hdiff_le : (a : ℝ) / b - halfGraphMass b y Y ≤ smallRecipSum b y / (2 * (y : ℝ) ^ 8) := by
    have hY'_ge : (y : ℝ) ^ 8 ≤ (Y' : ℝ) := by exact_mod_cast hY'_prop.1.le
    have hinv_le : (1 : ℝ) / Y' ≤ (1 : ℝ) / (y : ℝ) ^ 8 :=
      one_div_le_one_div_of_le (by positivity) hY'_ge
    have hsmall_nonneg : 0 ≤ smallRecipSum b y :=
      le_trans (by norm_num) (half_le_smallRecipSum b y)
    have hterm_le :
        (1 / 2 : ℝ) * smallRecipSum b y * ((1 : ℝ) / Y') ≤
          smallRecipSum b y / (2 * (y : ℝ) ^ 8) := by
      calc
        (1 / 2 : ℝ) * smallRecipSum b y * ((1 : ℝ) / Y')
            ≤ (1 / 2 : ℝ) * smallRecipSum b y * ((1 : ℝ) / (y : ℝ) ^ 8) :=
                mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = smallRecipSum b y / (2 * (y : ℝ) ^ 8) := by ring
    linarith
  have hmass_ge : (a : ℝ) / (2 * b) ≤ halfGraphMass b y Y := by
    have h1 : (a : ℝ) / b - halfGraphMass b y Y ≤ (a : ℝ) / (2 * b) :=
      le_trans hdiff_le hstep_le
    have h2 : (a : ℝ) / b - (a : ℝ) / (2 * b) = (a : ℝ) / (2 * b) := by ring
    linarith
  have hcard_ge : ((a : ℝ) / b) * (y : ℝ) ^ 8 / smallRecipSum b y ≤ ((largeSide y Y).card : ℝ) := by
    rw [halfGraphMass_eq hy2 hb_lt] at hmass_ge
    have hsmall_pos : 0 < smallRecipSum b y :=
      lt_of_lt_of_le (by norm_num) (half_le_smallRecipSum b y)
    have hsum_ge : ((a : ℝ) / b) / smallRecipSum b y ≤ ∑ u ∈ largeSide y Y, (1 : ℝ) / u := by
      rw [div_le_iff₀ hsmall_pos, mul_comm]
      rw [show (a : ℝ) / (2 * b) = ((a : ℝ) / b) / 2 by ring] at hmass_ge
      linarith
    have hsum_le : ∑ u ∈ largeSide y Y, (1 : ℝ) / u ≤ ((largeSide y Y).card : ℝ) / (y : ℝ) ^ 8 := by
      have hterm : ∀ u ∈ largeSide y Y, (1 : ℝ) / u ≤ (1 : ℝ) / (y : ℝ) ^ 8 := by
        intro u hu
        have hu_gt : y ^ 8 < u := (mem_largeSide_iff.mp hu).1
        have hu_ge : (y : ℝ) ^ 8 ≤ (u : ℝ) := by exact_mod_cast hu_gt.le
        exact one_div_le_one_div_of_le (by positivity) hu_ge
      calc
        ∑ u ∈ largeSide y Y, (1 : ℝ) / u
            ≤ ∑ _u ∈ largeSide y Y, (1 : ℝ) / (y : ℝ) ^ 8 := Finset.sum_le_sum hterm
        _ = ((largeSide y Y).card : ℝ) * ((1 : ℝ) / (y : ℝ) ^ 8) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((largeSide y Y).card : ℝ) / (y : ℝ) ^ 8 := by ring
    have hdiv_le : ((a : ℝ) / b) / smallRecipSum b y ≤ ((largeSide y Y).card : ℝ) / (y : ℝ) ^ 8 :=
      le_trans hsum_ge hsum_le
    rw [div_le_div_iff₀ hsmall_pos (by positivity)] at hdiv_le
    rw [div_le_iff₀ hsmall_pos]
    exact hdiv_le
  exact ⟨Y, hY_prop.2.2, hY_prop.1, hY_prop.2.1, sub_nonneg.mpr hY_mass, hdiff_le, hmass_ge,
    hcard_ge⟩

/-- For any subset `S ⊆ edgeSet b y Y` when `halfGraphMass b y Y ≤ (a : ℝ) / b` and
`(a : ℝ) / b ≤ eta`, the reciprocal sum `∑ n ∈ S, 1 / n` lies in `[0, 1 / 2]`. -/
theorem sum_inv_subset_edgeSet_le_half {a b y Y : ℕ} (hy : 2 ≤ y)
    (hb : ∀ r ∈ b.primeFactors, r < y) (hmass : halfGraphMass b y Y ≤ (a : ℝ) / b)
    (htau : (a : ℝ) / b ≤ eta) {S : Finset ℕ} (hS : S ⊆ edgeSet b y Y) :
    0 ≤ ∑ n ∈ S, (1 : ℝ) / n ∧ ∑ n ∈ S, (1 : ℝ) / n ≤ 1 / 2 := by
  refine ⟨Finset.sum_nonneg fun _ _ ↦ by positivity, ?_⟩
  have hsub : ∑ n ∈ S, (1 : ℝ) / n ≤ ∑ n ∈ edgeSet b y Y, (1 : ℝ) / n :=
    Finset.sum_le_sum_of_subset_of_nonneg hS fun _ _ _ ↦ by positivity
  have hedge : ∑ n ∈ edgeSet b y Y, (1 : ℝ) / n = 2 * halfGraphMass b y Y := by
    rw [halfGraphMass_eq hy hb, sum_edgeSet_eq hy hb, smallRecipSum_def]
    have hprod :
        (∑ v ∈ smallSide b y, ∑ u ∈ largeSide y Y, (1 : ℝ) / ((v * u : ℕ) : ℝ)) =
          (∑ v ∈ smallSide b y, (1 : ℝ) / v) * ∑ u ∈ largeSide y Y, (1 : ℝ) / u := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      push_cast
      rw [one_div_mul_one_div]
    rw [hprod]
    ring
  have heta : eta = 1 / 400 := eta_eq
  linarith

/-- Congruence-to-equality step: if a subset `S ⊆ edgeSet b y Y` satisfies
`∑ n ∈ S, 1 / n ≡ a / b (mod 1)` under the mass bound `halfGraphMass b y Y ≤ a / b`, positivity
`0 < a / b`, and small-target bound `a / b ≤ eta`, then `∑ n ∈ S, 1 / n = a / b` in `ℚ`. -/
theorem sum_inv_eq_of_modEq_int {a b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (hmass : halfGraphMass b y Y ≤ (a : ℝ) / b) (ha : 0 < (a : ℚ) / b) (htau : (a : ℝ) / b ≤ eta)
    {S : Finset ℕ} (hS : S ⊆ edgeSet b y Y)
    (hmod : ∃ k : ℤ, (∑ n ∈ S, (1 : ℚ) / n) - (a : ℚ) / b = k) :
    (∑ n ∈ S, (1 : ℚ) / n) = (a : ℚ) / b := by
  obtain ⟨k, hk⟩ := hmod
  obtain ⟨hnonneg, hle_half⟩ := sum_inv_subset_edgeSet_le_half hy hb hmass htau hS
  have hk_real : (k : ℝ) = (∑ n ∈ S, (1 : ℝ) / n) - (a : ℝ) / b := by
    have hk' : ((k : ℤ) : ℝ) = (((∑ n ∈ S, (1 : ℚ) / n) - (a : ℚ) / b : ℚ) : ℝ) := by
      exact_mod_cast hk.symm
    push_cast at hk'
    exact hk'
  have ha_real : (0 : ℝ) < (a : ℝ) / b := by
    simpa using (Rat.cast_pos (K := ℝ)).mpr ha
  have heta : eta = 1 / 400 := eta_eq
  have hk_lt : (k : ℝ) < 1 := by linarith
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
  have hk_lt_int : k < 1 := Int.cast_lt.mp (by simpa using hk_lt)
  have hk_gt_int : -1 < k := Int.cast_lt.mp (by simpa using hk_gt)
  have hk_zero : k = 0 := by omega
  rw [hk_zero, Int.cast_zero, sub_eq_zero] at hk
  exact hk

end Papers.arxiv_2609_32140
