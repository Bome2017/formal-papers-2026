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

public import Papers.arxiv_2608_27983.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Cyclotomic Factorization and the Gallian–Rusin Characterization of Solution Dice

This module formalizes the cyclotomic polynomial factorization properties and the Gallian–Rusin
characterization of generating polynomials of solution dice from Daniel Seress,
*"On the number of $2$-dice games with prime power dice-size"* (`arXiv:2608.27983v1`), proved in
standard Lean axioms for all dice-sizes $m \ge 1$.

Specifically, we establish:
1. Nonnegativity of coefficients and evaluation at $X = 1$ for prime-power cyclotomic polynomials
   $\Phi_{p^j}(X) \in \mathbb{Z}[X]$ ($j \ge 1$).
2. Multiplicative independence (exponent uniqueness) of positive cyclotomic polynomials in
   $\mathbb{Z}[X]$, together with cyclotomic product factorization for monic integer polynomials
   $Q(X)$ with $Q(1) \ne 0$ whose complex roots are $m$-th roots of unity.
3. The Gallian–Rusin characterization of generating polynomials $P(X) \in \mathbb{Z}[X]$ of dice
   occurring in sum-standard $n$-dice games of dice-size $m \ge 1$, both in factored form
   $P(X) = X Q(X)$ and in monic-quotient form $P /_{\mathrm{m}} X$.

## Main declarations

* `Combinatorics.coeff_cyclotomic_prime_pow_nonneg`: for prime $p$ and $1 \le j$, every coefficient
  of $\Phi_{p^j}(X) \in \mathbb{Z}[X]$ is nonnegative.
* `Combinatorics.eval_one_cyclotomic_prime_pow_pos`: for prime $p$ and $1 \le j$,
  $\Phi_{p^j}(1) = p$ in $\mathbb{Z}$.
* `Combinatorics.eq_of_prod_cyclotomic_pow_eq`: exponent uniqueness in finite products
  $\prod_{d \in s} \Phi_d(X)^{e(d)}$ over positive indices $d \in s$.
* `Combinatorics.exists_prod_cyclotomic_of_roots_pow_eq_one`: factorization of monic integer
  polynomials $Q(X)$ with $Q(1) \ne 0$ and $m$-th root-of-unity complex zeros into powers of
  $\Phi_d(X)$ for $1 < d \mid m$.
* `Combinatorics.exists_isSolution_poly_iff`: Gallian–Rusin characterization of generating
  polynomials of solution dice for dice-size $1 \le m$.
* `Combinatorics.exists_isSolution_poly_divByMonic_iff`: equivalent monic-division formulation of
  `Combinatorics.exists_isSolution_poly_iff` in terms of $X \mid P$ and $P /_{\mathrm{m}} X$.

## Source correspondence

* Cyclotomic factorization and irreducibility (`arXiv:2608.27983v1`, lines 65–66 and 75–76):
  `Combinatorics.eq_of_prod_cyclotomic_pow_eq`,
  `Combinatorics.exists_prod_cyclotomic_of_roots_pow_eq_one`.
* Theorem 0.0.3 / Theorem 1 of Gallian–Rusin (`arXiv:2608.27983v1`, lines 69–77):
  `Combinatorics.exists_isSolution_poly_iff`,
  `Combinatorics.exists_isSolution_poly_divByMonic_iff`.
* Prime-power cyclotomic properties (`arXiv:2608.27983v1`, line 78):
  `Combinatorics.coeff_cyclotomic_prime_pow_nonneg`,
  `Combinatorics.eval_one_cyclotomic_prime_pow_pos`.

## Formalization Notes

None.
-/

public section

namespace Combinatorics

/-! ### Prime-power cyclotomic polynomial properties -/

/-- For any prime `p` and exponent `1 ≤ j`, every coefficient of the prime-power cyclotomic
polynomial $\Phi_{p^j}(X) \in \mathbb{Z}[X]$ is nonnegative. -/
theorem coeff_cyclotomic_prime_pow_nonneg {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) (i : ℕ) :
    0 ≤ (Polynomial.cyclotomic (p ^ j) ℤ).coeff i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Polynomial.cyclotomic_prime_pow_eq_geom_sum hp, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  rw [← pow_mul, Polynomial.coeff_X_pow]
  split_ifs <;> omega

/-- For any prime `p` and exponent `1 ≤ j`, evaluating the prime-power cyclotomic polynomial
$\Phi_{p^j}(X) \in \mathbb{Z}[X]$ at $X = 1$ yields $p$. -/
theorem eval_one_cyclotomic_prime_pow_pos {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    (Polynomial.cyclotomic (p ^ j) ℤ).eval 1 = (p : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← Nat.sub_add_cancel hj]
  exact Polynomial.eval_one_cyclotomic_prime_pow (j - 1)

/-! ### Cyclotomic factorization and exponent uniqueness -/

private lemma count_exp_roots_prod_cyclotomic {s : Finset ℕ} (hs : ∀ d ∈ s, 0 < d) (e : ℕ → ℕ)
    {d : ℕ} (hd : d ∈ s) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
    Multiset.count ζ ((∏ c ∈ s, (Polynomial.cyclotomic c ℂ) ^ e c).roots) = e d := by
  classical
  intro ζ
  have hd_pos : 0 < d := hs d hd
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd_pos.ne'
  have hmon : (∏ c ∈ s, (Polynomial.cyclotomic c ℂ) ^ e c).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ ↦ (Polynomial.cyclotomic.monic c ℂ).pow (e c)
  rw [Polynomial.roots_prod _ s hmon.ne_zero, Multiset.count_bind]
  change (∑ c ∈ s, Multiset.count ζ (((Polynomial.cyclotomic c ℂ) ^ e c).roots)) = e d
  have hterm : ∀ c ∈ s,
      Multiset.count ζ (((Polynomial.cyclotomic c ℂ) ^ e c).roots) =
        if c = d then e c else 0 := by
    intro c hc
    have hc_pos : 0 < c := hs c hc
    have : NeZero (c : ℂ) := ⟨Nat.cast_ne_zero.mpr hc_pos.ne'⟩
    rw [Polynomial.roots_pow, Multiset.count_nsmul,
      Polynomial.cyclotomic.roots_eq_primitiveRoots_val]
    by_cases hcd : c = d
    · subst hcd
      have hmem : ζ ∈ primitiveRoots c ℂ := (mem_primitiveRoots hc_pos).mpr hζ
      simp only [↓reduceIte,
        Multiset.count_eq_one_of_mem (primitiveRoots c ℂ).nodup hmem, mul_one]
    · have hnot : ζ ∉ (primitiveRoots c ℂ).val := by
        change ζ ∉ primitiveRoots c ℂ
        rw [mem_primitiveRoots hc_pos]
        exact fun hc_prim ↦ hcd (hc_prim.unique hζ)
      simp only [hcd, ↓reduceIte, Multiset.count_eq_zero_of_notMem hnot, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s d]
  simp only [hd, ↓reduceIte]

/-- Distinct positive cyclotomic polynomials are multiplicatively independent in $\mathbb{Z}[X]$:
if two finite products $\prod_{d \in s} \Phi_d(X)^{e_1(d)}$ and
$\prod_{d \in s} \Phi_d(X)^{e_2(d)}$ over positive indices $d \in s$ agree, then $e_1(d) = e_2(d)$
for every $d \in s$. -/
theorem eq_of_prod_cyclotomic_pow_eq {s : Finset ℕ} (hs : ∀ d ∈ s, 0 < d) {e₁ e₂ : ℕ → ℕ}
    (h : ∏ d ∈ s, (Polynomial.cyclotomic d ℤ) ^ e₁ d =
      ∏ d ∈ s, (Polynomial.cyclotomic d ℤ) ^ e₂ d) :
    ∀ d ∈ s, e₁ d = e₂ d := by
  have hℂ := congrArg (Polynomial.map (Int.castRingHom ℂ)) h
  simp only [Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_cyclotomic] at hℂ
  intro d hd
  have h₁ := count_exp_roots_prod_cyclotomic hs e₁ hd
  have h₂ := count_exp_roots_prod_cyclotomic hs e₂ hd
  dsimp only at h₁ h₂
  rw [← h₁, ← h₂, hℂ]

/-- Any monic polynomial $Q(X) \in \mathbb{Z}[X]$ with $Q(1) \ne 0$ whose complex roots all satisfy
$z^m = 1$ (for $1 \le m$) factors as a product of powers of cyclotomic polynomials $\Phi_d(X)$ over
divisors $1 < d \mid m$. -/
theorem exists_prod_cyclotomic_of_roots_pow_eq_one {m : ℕ} (hm : 1 ≤ m) {Q : Polynomial ℤ}
    (hmon : Q.Monic) (h1 : Q.eval 1 ≠ 0)
    (hroots : ∀ z : ℂ, Polynomial.aeval z Q = 0 → z ^ m = 1) :
    ∃ e : ℕ → ℕ, Q = ∏ d ∈ m.divisors.erase 1, (Polynomial.cyclotomic d ℤ) ^ e d := by
  suffices ∀ k : ℕ, ∀ Q : Polynomial ℤ, Q.natDegree = k → Q.Monic → Q.eval 1 ≠ 0 →
      (∀ z : ℂ, Polynomial.aeval z Q = 0 → z ^ m = 1) →
      ∃ e : ℕ → ℕ, Q = ∏ d ∈ m.divisors.erase 1, (Polynomial.cyclotomic d ℤ) ^ e d from
    this Q.natDegree Q rfl hmon h1 hroots
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Q hdeg hmon h1 hroots
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · refine ⟨fun _ ↦ 0, ?_⟩
      rw [Polynomial.eq_one_of_monic_natDegree_zero hmon hdeg]
      simp
    · have hdegℂ : 0 < (Q.map (Int.castRingHom ℂ)).degree := by
        rw [Polynomial.degree_eq_natDegree (hmon.map (Int.castRingHom ℂ)).ne_zero,
          hmon.natDegree_map, hdeg]
        exact Nat.cast_pos.mpr hk_pos
      obtain ⟨z, hz_root⟩ := Complex.exists_root hdegℂ
      have hz : Polynomial.aeval z Q = 0 := by
        rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
          show algebraMap ℤ ℂ = Int.castRingHom ℂ from rfl]
      have hzm : z ^ m = 1 := hroots z hz
      let d : ℕ := orderOf z
      have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hzm⟩
      have hd_pos : 0 < d := hfin.orderOf_pos
      have hd_dvd : d ∣ m := orderOf_dvd_of_pow_eq_one hzm
      have hprim : IsPrimitiveRoot z d := IsPrimitiveRoot.orderOf z
      have hd_ne_one : d ≠ 1 := by
        intro hd1
        have hz1 : z = 1 := orderOf_eq_one_iff.mp hd1
        rw [Polynomial.IsRoot.def, hz1, ← Int.cast_one, Polynomial.eval_intCast_map,
          Int.coe_castRingHom, Int.cast_eq_zero] at hz_root
        exact h1 hz_root
      have hd_mem : d ∈ m.divisors.erase 1 :=
        Finset.mem_erase.mpr ⟨hd_ne_one, Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩⟩
      have hdvd : Polynomial.cyclotomic d ℤ ∣ Q := by
        rw [Polynomial.cyclotomic_eq_minpoly hprim hd_pos]
        exact minpoly.isIntegrallyClosed_dvd (hprim.isIntegral hd_pos) hz
      rcases hdvd with ⟨Q', hQ'⟩
      have hcyclo_mon : (Polynomial.cyclotomic d ℤ).Monic := Polynomial.cyclotomic.monic d ℤ
      have hQ'_mon : Q'.Monic := hcyclo_mon.of_mul_monic_left (hQ' ▸ hmon)
      have hQ'_eval1 : Q'.eval 1 ≠ 0 := by
        have hmul1 : (Polynomial.cyclotomic d ℤ).eval 1 * Q'.eval 1 ≠ 0 := by
          rwa [← Polynomial.eval_mul, ← hQ']
        exact right_ne_zero_of_mul hmul1
      have hQ'_roots : ∀ w : ℂ, Polynomial.aeval w Q' = 0 → w ^ m = 1 := by
        intro w hw
        apply hroots w
        rw [hQ', map_mul, hw, mul_zero]
      have hQ'_deg : Q'.natDegree < k := by
        have hsum : k = (Polynomial.cyclotomic d ℤ).natDegree + Q'.natDegree := by
          rw [← hdeg, hQ', hcyclo_mon.natDegree_mul hQ'_mon]
        have htot_pos : 0 < (Polynomial.cyclotomic d ℤ).natDegree := by
          rw [Polynomial.natDegree_cyclotomic d ℤ]
          exact Nat.totient_pos.mpr hd_pos
        omega
      obtain ⟨e', he'⟩ := ih Q'.natDegree hQ'_deg Q' rfl hQ'_mon hQ'_eval1 hQ'_roots
      refine ⟨fun c ↦ if c = d then e' c + 1 else e' c, ?_⟩
      rw [← Finset.mul_prod_erase (m.divisors.erase 1) _ hd_mem]
      dsimp only
      simp only [↓reduceIte, pow_succ']
      have hrest :
          ∏ c ∈ (m.divisors.erase 1).erase d,
              (Polynomial.cyclotomic c ℤ) ^ (if c = d then e' c + 1 else e' c) =
            ∏ c ∈ (m.divisors.erase 1).erase d, (Polynomial.cyclotomic c ℤ) ^ e' c := by
        refine Finset.prod_congr rfl fun c hc ↦ ?_
        simp only [(Finset.mem_erase.mp hc).1, ↓reduceIte]
      rw [hrest, mul_assoc,
        Finset.mul_prod_erase (m.divisors.erase 1) (fun c ↦ Polynomial.cyclotomic c ℤ ^ e' c)
          hd_mem,
        ← he', hQ']

/-! ### Auxiliary polynomials and dice for the Gallian–Rusin construction -/

private lemma coeff_mul_nonneg {A B : Polynomial ℤ} (hA : ∀ k : ℕ, 0 ≤ A.coeff k)
    (hB : ∀ k : ℕ, 0 ≤ B.coeff k) (k : ℕ) : 0 ≤ (A * B).coeff k := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hA x.1) (hB x.2)

private noncomputable def dieOfShifted (R : Polynomial ℤ)
    (hnonneg : ∀ k : ℕ, 0 ≤ R.coeff k) : Die :=
  Die.ofPoly (Polynomial.X * R)
    (fun k ↦ by
      cases k with
      | zero => simp
      | succ k => simpa using hnonneg k)
    (Polynomial.coeff_X_mul_zero R)

private lemma shiftedPoly_dieOfShifted (R : Polynomial ℤ) (hnonneg : ∀ k : ℕ, 0 ≤ R.coeff k) :
    (dieOfShifted R hnonneg).shiftedPoly = R := by
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
  rw [Die.X_mul_shiftedPoly, dieOfShifted, Die.poly_ofPoly]

private lemma size_dieOfShifted {m : ℕ} (R : Polynomial ℤ)
    (hnonneg : ∀ k : ℕ, 0 ≤ R.coeff k) (heval1 : R.eval 1 = (m : ℤ)) :
    (dieOfShifted R hnonneg).size = m := by
  rw [dieOfShifted, Die.size_ofPoly, Polynomial.eval_mul, Polynomial.eval_X, one_mul, heval1,
    Int.toNat_natCast]

private noncomputable def geomStep (a b : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (b / a), (Polynomial.X : Polynomial ℤ) ^ (j * a)

private lemma coeff_geomStep_nonneg (a b i : ℕ) : 0 ≤ (geomStep a b).coeff i := by
  rw [geomStep, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> omega

private lemma geomStep_mul_X_pow_sub_one {a b : ℕ} (hab : a ∣ b) :
    geomStep a b * ((Polynomial.X : Polynomial ℤ) ^ a - 1) =
      (Polynomial.X : Polynomial ℤ) ^ b - 1 := by
  have hsum :
      geomStep a b = ∑ j ∈ Finset.range (b / a), ((Polynomial.X : Polynomial ℤ) ^ a) ^ j := by
    rw [geomStep]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm]
  rw [hsum, geom_sum_mul, ← pow_mul, Nat.mul_div_cancel' hab]

private lemma geomStep_three_chain {a b m : ℕ} (hab : a ∣ b) (hbm : b ∣ m) :
    geomStep 1 a * geomStep a b * geomStep b m = (Die.standard m).shiftedPoly := by
  have hX1 : ((Polynomial.X : Polynomial ℤ) - 1) ≠ 0 := by
    simpa using Polynomial.X_sub_C_ne_zero (1 : ℤ)
  apply mul_right_cancel₀ hX1
  have h1 := geomStep_mul_X_pow_sub_one (one_dvd a)
  have h2 := geomStep_mul_X_pow_sub_one hab
  have h3 := geomStep_mul_X_pow_sub_one hbm
  rw [pow_one] at h1
  rw [Die.shiftedPoly_standard, geom_sum_mul]
  linear_combination geomStep b m * geomStep a b * h1 + geomStep b m * h2 + h3

private lemma geomStep_prime_pow {p i : ℕ} (hp : p.Prime) (hi : 1 ≤ i) :
    geomStep (p ^ (i - 1)) (p ^ i) = Polynomial.cyclotomic (p ^ i) ℤ := by
  rcases i with _ | k
  · omega
  · rw [Nat.add_sub_cancel, Polynomial.cyclotomic_prime_pow_eq_geom_sum hp, geomStep, pow_succ,
      Nat.mul_div_cancel_left _ (pow_pos hp.pos k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_comm]

private lemma one_lt_of_mem_divisors_erase_one {m c : ℕ} (hc : c ∈ m.divisors.erase 1) :
    1 < c := by
  have := (Finset.mem_erase.mp hc).1
  have := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hc).2
  omega

private lemma eval_one_cyclotomic_of_gt_one {d : ℕ} (hd : 1 < d) :
    (Polynomial.cyclotomic d ℤ).eval 1 =
      if IsPrimePow d then (d.minFac : ℤ) else 1 := by
  by_cases hpp : IsPrimePow d
  · simp only [hpp, ↓reduceIte]
    rcases (isPrimePow_nat_iff d).mp hpp with ⟨p, j, hp, hj, rfl⟩
    rw [hp.pow_minFac hj.ne', eval_one_cyclotomic_prime_pow_pos hp hj]
  · simp only [hpp, ↓reduceIte]
    refine Polynomial.eval_one_cyclotomic_not_prime_pow fun {p} hp k hpk ↦ ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [pow_zero] at hpk
      omega
    · exact hpp ((isPrimePow_nat_iff d).mpr ⟨p, k, hp, hk, hpk⟩)

private lemma prod_cyclotomic_ite_eq {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    (∏ c ∈ s, (Polynomial.cyclotomic c ℤ) ^ (if c = x then 1 else 0)) =
      Polynomial.cyclotomic x ℤ := by
  rw [← Finset.mul_prod_erase s _ hx]
  simp only [↓reduceIte, pow_one]
  have h1 : ∏ c ∈ s.erase x, (Polynomial.cyclotomic c ℤ) ^ (if c = x then 1 else 0) = 1 := by
    refine Finset.prod_eq_one fun c hc ↦ ?_
    simp only [(Finset.mem_erase.mp hc).1, ↓reduceIte, pow_zero]
  rw [h1, mul_one]

private lemma prod_cyclotomic_ite_mem_eq {s u : Finset ℕ} (hu : u ⊆ s) :
    (∏ c ∈ s, (Polynomial.cyclotomic c ℤ) ^ (if c ∈ u then 1 else 0)) =
      ∏ c ∈ u, Polynomial.cyclotomic c ℤ := by
  rw [← Finset.prod_sdiff hu]
  have h1 : ∏ c ∈ s \ u, (Polynomial.cyclotomic c ℤ) ^ (if c ∈ u then 1 else 0) = 1 := by
    refine Finset.prod_eq_one fun c hc ↦ ?_
    simp only [(Finset.mem_sdiff.mp hc).2, ↓reduceIte, pow_zero]
  have h2 : ∏ c ∈ u, (Polynomial.cyclotomic c ℤ) ^ (if c ∈ u then 1 else 0) =
      ∏ c ∈ u, Polynomial.cyclotomic c ℤ := by
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    simp only [hc, ↓reduceIte, pow_one]
  rw [h1, h2, one_mul]

/-! ### Prime-power swap die -/

private def swapExp (m p i j c : ℕ) : ℕ :=
  (if c ∈ m.divisors.erase 1 then 1 else 0) +
    (if c = p ^ j then 1 else 0) - (if c = p ^ i then 1 else 0)

private lemma prime_pow_mem_divisors_erase_one {m p i : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hi1 : 1 ≤ i) (him : i ≤ m.factorization p) : p ^ i ∈ m.divisors.erase 1 := by
  refine Finset.mem_erase.mpr ⟨(Nat.one_lt_pow (by omega) hp.one_lt).ne', ?_⟩
  exact Nat.mem_divisors.mpr ⟨(hp.pow_dvd_iff_le_factorization (by omega)).mpr him, by omega⟩

private noncomputable def swapDie {p : ℕ} (m i j : ℕ) (hp : p.Prime) (hj1 : 1 ≤ j) : Die :=
  dieOfShifted
    (geomStep 1 (p ^ (i - 1)) * geomStep (p ^ i) m * Polynomial.cyclotomic (p ^ j) ℤ)
    (coeff_mul_nonneg (coeff_mul_nonneg (coeff_geomStep_nonneg _ _) (coeff_geomStep_nonneg _ _))
      (coeff_cyclotomic_prime_pow_nonneg hp hj1))

private lemma swapDie_mul_cyclotomic {m p i j : ℕ} (hp : p.Prime)
    (hi1 : 1 ≤ i) (him : i ≤ m.factorization p) (hm_ne : m ≠ 0) (hj1 : 1 ≤ j) :
    (swapDie m i j hp hj1).shiftedPoly * Polynomial.cyclotomic (p ^ i) ℤ =
      (Die.standard m).shiftedPoly * Polynomial.cyclotomic (p ^ j) ℤ := by
  have hchain := geomStep_three_chain (pow_dvd_pow p (Nat.sub_le i 1))
    ((hp.pow_dvd_iff_le_factorization hm_ne).mpr him)
  rw [geomStep_prime_pow hp hi1] at hchain
  rw [swapDie, shiftedPoly_dieOfShifted]
  linear_combination hchain * Polynomial.cyclotomic (p ^ j) ℤ

private lemma size_swapDie {m p i j : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hi1 : 1 ≤ i) (him : i ≤ m.factorization p) (hj1 : 1 ≤ j) :
    (swapDie m i j hp hj1).size = m := by
  refine size_dieOfShifted _ _ ?_
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  apply mul_right_cancel₀ hp_ne
  have hev := congrArg (Polynomial.eval 1)
    (swapDie_mul_cyclotomic hp hi1 him (by omega) hj1)
  rw [swapDie, shiftedPoly_dieOfShifted] at hev
  simpa [Polynomial.eval_mul, eval_one_cyclotomic_prime_pow_pos hp hi1,
    eval_one_cyclotomic_prime_pow_pos hp hj1] using hev

private lemma shiftedPoly_swapDie {m p i j : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hi1 : 1 ≤ i) (him : i ≤ m.factorization p) (hj1 : 1 ≤ j) (hjm : j ≤ m.factorization p) :
    (swapDie m i j hp hj1).shiftedPoly =
      ∏ c ∈ m.divisors.erase 1, (Polynomial.cyclotomic c ℤ) ^ swapExp m p i j c := by
  have hpi_mem : p ^ i ∈ m.divisors.erase 1 := prime_pow_mem_divisors_erase_one hm hp hi1 him
  have hpj_mem : p ^ j ∈ m.divisors.erase 1 := prime_pow_mem_divisors_erase_one hm hp hj1 hjm
  apply mul_right_cancel₀ (Polynomial.cyclotomic_ne_zero (p ^ i) ℤ)
  have hLHS :
      (swapDie m i j hp hj1).shiftedPoly * Polynomial.cyclotomic (p ^ i) ℤ =
        ∏ c ∈ m.divisors.erase 1,
          (Polynomial.cyclotomic c ℤ) ^ (1 + if c = p ^ j then 1 else 0) := by
    rw [swapDie_mul_cyclotomic hp hi1 him (by omega) hj1,
      Die.shiftedPoly_standard_eq_prod_cyclotomic hm, ← prod_cyclotomic_ite_eq hpj_mem,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [pow_add, pow_one]
  have hRHS :
      (∏ c ∈ m.divisors.erase 1, (Polynomial.cyclotomic c ℤ) ^ swapExp m p i j c) *
          Polynomial.cyclotomic (p ^ i) ℤ =
        ∏ c ∈ m.divisors.erase 1,
          (Polynomial.cyclotomic c ℤ) ^ (1 + if c = p ^ j then 1 else 0) := by
    rw [← prod_cyclotomic_ite_eq hpi_mem, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    rw [← pow_add]
    congr 1
    simp only [swapExp, hc, ↓reduceIte]
    split_ifs <;> omega
  rw [hLHS, hRHS]

/-! ### Composite increment and decrement dice -/

private def compSupport (d : ℕ) : Finset ℕ :=
  (d.divisors \ (d / d.minFac).divisors).erase (d.minFac ^ d.factorization d.minFac)

private lemma compSupport_props {m d : ℕ} (hm : 1 ≤ m) (hd : d ∈ m.divisors.erase 1)
    (hnp : ¬ IsPrimePow d) :
    compSupport d ⊆ m.divisors.erase 1 ∧
      d ∈ compSupport d ∧
      (∀ c ∈ compSupport d, ¬ IsPrimePow c) ∧
      (∀ c ∈ compSupport d, c ≤ d) ∧
      geomStep (d / d.minFac) d =
        Polynomial.cyclotomic (d.minFac ^ d.factorization d.minFac) ℤ *
          ∏ c ∈ compSupport d, Polynomial.cyclotomic c ℤ := by
  have hd_ne_one : d ≠ 1 := (Finset.mem_erase.mp hd).1
  have hdm : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
  let p : ℕ := d.minFac
  let a : ℕ := d.factorization p
  have hp : p.Prime := Nat.minFac_prime hd_ne_one
  have hpd : p ∣ d := Nat.minFac_dvd d
  have ha1 : 1 ≤ a := (hp.dvd_iff_one_le_factorization hd_pos.ne').mp hpd
  have hpad : p ^ a ∣ d := Nat.ordProj_dvd d p
  have hdp_pos : 0 < d / p := Nat.div_pos (Nat.le_of_dvd hd_pos hpd) hp.pos
  have hpa_mem_sdiff : p ^ a ∈ d.divisors \ (d / p).divisors := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hpad, hd_pos.ne'⟩, fun hmem ↦ ?_⟩
    have hdvd_dp : p ^ a ∣ d / p := (Nat.mem_divisors.mp hmem).1
    have hdvd_d : p ^ (a + 1) ∣ d := by
      rw [pow_succ]
      exact (Nat.mul_div_cancel' hpd ▸ mul_comm p (d / p) ▸ mul_dvd_mul_right hdvd_dp p)
    have hle : a + 1 ≤ a := (hp.pow_dvd_iff_le_factorization hd_pos.ne').mp hdvd_d
    omega
  have hsub : compSupport d ⊆ m.divisors.erase 1 := by
    intro c hc
    have hcsdiff : c ∈ d.divisors \ (d / p).divisors := Finset.mem_of_mem_erase hc
    have hcd : c ∣ d := (Nat.mem_divisors.mp (Finset.mem_sdiff.mp hcsdiff).1).1
    have hc_not_dp : c ∉ (d / p).divisors := (Finset.mem_sdiff.mp hcsdiff).2
    have hc_ne_one : c ≠ 1 := fun hc1 ↦
      hc_not_dp (hc1 ▸ Nat.one_mem_divisors.mpr hdp_pos.ne')
    exact Finset.mem_erase.mpr ⟨hc_ne_one, Nat.mem_divisors.mpr ⟨hcd.trans hdm, by omega⟩⟩
  have hd_mem : d ∈ compSupport d := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · intro hdeq
      exact hnp ((isPrimePow_nat_iff d).mpr ⟨p, a, hp, ha1, hdeq.symm⟩)
    · exact Nat.mem_divisors_self d hd_pos.ne'
    · intro hmem
      have hle : d ≤ d / p := Nat.divisor_le hmem
      have hlt : d / p < d := Nat.div_lt_self hd_pos hp.one_lt
      omega
  have hnot_pp : ∀ c ∈ compSupport d, ¬ IsPrimePow c := by
    intro c hc hcpp
    have hc_ne_pa : c ≠ p ^ a := (Finset.mem_erase.mp hc).1
    have hcsdiff : c ∈ d.divisors \ (d / p).divisors := (Finset.mem_erase.mp hc).2
    have hcd : c ∣ d := (Nat.mem_divisors.mp (Finset.mem_sdiff.mp hcsdiff).1).1
    have hc_not_dp : c ∉ (d / p).divisors := (Finset.mem_sdiff.mp hcsdiff).2
    rcases (isPrimePow_nat_iff c).mp hcpp with ⟨q, j, hq, hj, rfl⟩
    by_cases hqp : q = p
    · subst hqp
      have hja : j ≤ a := (hp.pow_dvd_iff_le_factorization hd_pos.ne').mp hcd
      have hj_ne_a : j ≠ a := fun hja_eq ↦ hc_ne_pa (congrArg (p ^ ·) hja_eq)
      have hj1_dvd : p ^ j * p ∣ (d / p) * p := by
        rw [Nat.div_mul_cancel hpd, ← pow_succ]
        exact (pow_dvd_pow p (by omega : j + 1 ≤ a)).trans hpad
      exact hc_not_dp
        (Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_right hp.pos hj1_dvd, hdp_pos.ne'⟩)
    · have hcop : (q ^ j).Coprime p :=
        (hq.coprime_iff_not_dvd.mpr fun hqd ↦
          hqp ((hp.dvd_iff_eq hq.ne_one).mp hqd).symm).pow_left j
      have hdvd_mul : q ^ j ∣ p * (d / p) := by rwa [Nat.mul_div_cancel' hpd]
      exact hc_not_dp (Nat.mem_divisors.mpr ⟨hcop.dvd_of_dvd_mul_left hdvd_mul, hdp_pos.ne'⟩)
  have hle_d : ∀ c ∈ compSupport d, c ≤ d := fun c hc ↦
    Nat.divisor_le (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hc)).1
  have hgeom : geomStep (d / p) d =
      Polynomial.cyclotomic (p ^ a) ℤ * ∏ c ∈ compSupport d, Polynomial.cyclotomic c ℤ := by
    have hXdp : ((Polynomial.X : Polynomial ℤ) ^ (d / p) - 1) ≠ 0 := by
      simpa using (Polynomial.monic_X_pow_sub_C (1 : ℤ) hdp_pos.ne').ne_zero
    have heq : geomStep (d / p) d =
        ∏ c ∈ d.divisors \ (d / p).divisors, Polynomial.cyclotomic c ℤ := by
      apply mul_right_cancel₀ hXdp
      rw [geomStep_mul_X_pow_sub_one (Nat.div_dvd_of_dvd hpd), mul_comm,
        Polynomial.X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
          (Nat.div_dvd_of_dvd hpd) hd_pos.ne']
    rw [heq, ← Finset.mul_prod_erase _ _ hpa_mem_sdiff]
    rfl
  exact ⟨hsub, hd_mem, hnot_pp, hle_d, hgeom⟩

private lemma eval_one_prod_compSupport {m d : ℕ} (hm : 1 ≤ m) (hd : d ∈ m.divisors.erase 1)
    (hnp : ¬ IsPrimePow d) :
    (∏ c ∈ compSupport d, (Polynomial.cyclotomic c ℤ).eval 1) = 1 := by
  have hprops := compSupport_props hm hd hnp
  refine Finset.prod_eq_one fun c hc ↦ ?_
  rw [eval_one_cyclotomic_of_gt_one (one_lt_of_mem_divisors_erase_one (hprops.1 hc))]
  simp only [hprops.2.2.1 c hc, ↓reduceIte]

private noncomputable def incDie (m d : ℕ) : Die :=
  dieOfShifted
    (geomStep 1 (d.minFac ^ (d.factorization d.minFac - 1)) *
      geomStep (d.minFac ^ d.factorization d.minFac) m * geomStep (d / d.minFac) d)
    (coeff_mul_nonneg (coeff_mul_nonneg (coeff_geomStep_nonneg _ _) (coeff_geomStep_nonneg _ _))
      (coeff_geomStep_nonneg _ _))

private lemma incDie_shiftedPoly_eq {m d : ℕ} (hm : 1 ≤ m) (hd : d ∈ m.divisors.erase 1)
    (hnp : ¬ IsPrimePow d) :
    (incDie m d).shiftedPoly =
      (Die.standard m).shiftedPoly * ∏ c ∈ compSupport d, Polynomial.cyclotomic c ℤ := by
  have hprops := compSupport_props hm hd hnp
  have hdm : d ∣ m := (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
  have hp : d.minFac.Prime := Nat.minFac_prime (Finset.mem_erase.mp hd).1
  have ha1 : 1 ≤ d.factorization d.minFac :=
    (hp.dvd_iff_one_le_factorization (Nat.pos_of_dvd_of_pos hdm hm).ne').mp (Nat.minFac_dvd d)
  apply mul_right_cancel₀ (Polynomial.cyclotomic_ne_zero (d.minFac ^ d.factorization d.minFac) ℤ)
  have hchain := geomStep_three_chain (pow_dvd_pow d.minFac (Nat.sub_le _ 1))
    ((Nat.ordProj_dvd d d.minFac).trans hdm)
  rw [geomStep_prime_pow hp ha1] at hchain
  rw [incDie, shiftedPoly_dieOfShifted]
  linear_combination
    hchain * geomStep (d / d.minFac) d + (Die.standard m).shiftedPoly * hprops.2.2.2.2

private lemma size_incDie {m d : ℕ} (hm : 1 ≤ m) (hd : d ∈ m.divisors.erase 1)
    (hnp : ¬ IsPrimePow d) : (incDie m d).size = m := by
  refine size_dieOfShifted _ _ ?_
  have heq := incDie_shiftedPoly_eq hm hd hnp
  rw [incDie, shiftedPoly_dieOfShifted] at heq
  rw [heq, Polynomial.eval_mul, Die.eval_one_shiftedPoly, Die.size_standard, Polynomial.eval_prod,
    eval_one_prod_compSupport hm hd hnp, mul_one]

private lemma shiftedPoly_incDie {m d : ℕ} (hm : 1 ≤ m) (hd : d ∈ m.divisors.erase 1)
    (hnp : ¬ IsPrimePow d) :
    (incDie m d).shiftedPoly =
      ∏ c ∈ m.divisors.erase 1,
        (Polynomial.cyclotomic c ℤ) ^ (1 + if c ∈ compSupport d then 1 else 0) := by
  have hprops := compSupport_props hm hd hnp
  rw [incDie_shiftedPoly_eq hm hd hnp, Die.shiftedPoly_standard_eq_prod_cyclotomic hm,
    ← prod_cyclotomic_ite_mem_eq hprops.1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [pow_add, pow_one]

private noncomputable def decDie {m d : ℕ} (hm : 1 ≤ m) (hd : d ∈ m.divisors.erase 1) : Die :=
  let hp : d.minFac.Prime := Nat.minFac_prime (Finset.mem_erase.mp hd).1
  let ha1 : 1 ≤ d.factorization d.minFac :=
    (hp.dvd_iff_one_le_factorization
      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1 hm).ne').mp
      (Nat.minFac_dvd d)
  dieOfShifted
    (geomStep 1 (d / d.minFac) * geomStep d m *
      Polynomial.cyclotomic (d.minFac ^ d.factorization d.minFac) ℤ)
    (coeff_mul_nonneg (coeff_mul_nonneg (coeff_geomStep_nonneg _ _) (coeff_geomStep_nonneg _ _))
      (coeff_cyclotomic_prime_pow_nonneg hp ha1))

private lemma decDie_mul_compSupport {m d : ℕ} (hm : 1 ≤ m) (hd : d ∈ m.divisors.erase 1)
    (hnp : ¬ IsPrimePow d) :
    (decDie hm hd).shiftedPoly * ∏ c ∈ compSupport d, Polynomial.cyclotomic c ℤ =
      (Die.standard m).shiftedPoly := by
  have hprops := compSupport_props hm hd hnp
  have hchain := geomStep_three_chain (Nat.div_dvd_of_dvd (Nat.minFac_dvd d))
    (Nat.mem_divisors.mp (Finset.mem_erase.mp hd).2).1
  rw [decDie, shiftedPoly_dieOfShifted]
  linear_combination hchain - geomStep 1 (d / d.minFac) * geomStep d m * hprops.2.2.2.2

private lemma size_decDie {m d : ℕ} (hm : 1 ≤ m) (hd : d ∈ m.divisors.erase 1)
    (hnp : ¬ IsPrimePow d) : (decDie hm hd).size = m := by
  rw [decDie]
  refine size_dieOfShifted _ _ ?_
  have hev := congrArg (Polynomial.eval 1) (decDie_mul_compSupport hm hd hnp)
  rw [decDie, shiftedPoly_dieOfShifted] at hev
  rw [Polynomial.eval_mul, Die.eval_one_shiftedPoly, Die.size_standard, Polynomial.eval_prod,
    eval_one_prod_compSupport hm hd hnp, mul_one] at hev
  exact hev

private lemma shiftedPoly_decDie {m d : ℕ} (hm : 1 ≤ m) (hd : d ∈ m.divisors.erase 1)
    (hnp : ¬ IsPrimePow d) :
    (decDie hm hd).shiftedPoly =
      ∏ c ∈ m.divisors.erase 1,
        (Polynomial.cyclotomic c ℤ) ^ (1 - if c ∈ compSupport d then 1 else 0) := by
  have hprops := compSupport_props hm hd hnp
  have hprod_ne : (∏ c ∈ compSupport d, Polynomial.cyclotomic c ℤ) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Polynomial.cyclotomic.monic c ℤ).ne_zero
  apply mul_right_cancel₀ hprod_ne
  rw [decDie_mul_compSupport hm hd hnp, Die.shiftedPoly_standard_eq_prod_cyclotomic hm,
    ← prod_cyclotomic_ite_mem_eq hprops.1, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  have hexp : (1 - if c ∈ compSupport d then 1 else 0) +
      (if c ∈ compSupport d then 1 else 0) = 1 := by
    split_ifs <;> omega
  rw [← pow_add, hexp, pow_one]

/-! ### Two-stage exponent equalization -/

private def IsPartialGame (m : ℕ) (D₀ : Die) (L : List Die) (f : ℕ → ℕ) : Prop :=
  D₀ ∈ L ∧ (∀ D ∈ L, D.size = m) ∧
    (L.map Die.shiftedPoly).prod = ∏ c ∈ m.divisors.erase 1, (Polynomial.cyclotomic c ℤ) ^ f c

private lemma isPartialGame_cons {m : ℕ} {D₀ D : Die} {L : List Die} {f g : ℕ → ℕ}
    (hG : IsPartialGame m D₀ L f) (hD_size : D.size = m)
    (hD_poly : D.shiftedPoly = ∏ c ∈ m.divisors.erase 1, (Polynomial.cyclotomic c ℤ) ^ g c) :
    IsPartialGame m D₀ (D :: L) (fun c ↦ f c + g c) := by
  refine ⟨List.mem_cons_of_mem D hG.1, ?_, ?_⟩
  · intro E hE
    rcases List.mem_cons.mp hE with rfl | hEL
    · exact hD_size
    · exact hG.2.1 E hEL
  · rw [List.map_cons, List.prod_cons, hD_poly, hG.2.2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    dsimp only
    rw [add_comm, pow_add]

private lemma isPartialGame_replicate_append {m : ℕ} {D₀ D : Die} {L : List Die} {f g : ℕ → ℕ}
    (t : ℕ) (hG : IsPartialGame m D₀ L f) (hD_size : D.size = m)
    (hD_poly : D.shiftedPoly = ∏ c ∈ m.divisors.erase 1, (Polynomial.cyclotomic c ℤ) ^ g c) :
    IsPartialGame m D₀ (List.replicate t D ++ L) (fun c ↦ f c + t * g c) := by
  induction t with
  | zero =>
    simpa [zero_mul] using hG
  | succ t ih =>
    rw [List.replicate_succ, List.cons_append]
    convert isPartialGame_cons ih hD_size hD_poly using 1
    ext c
    ring

private lemma eval_one_list_shiftedPoly_prod {m : ℕ} :
    ∀ {L : List Die}, (∀ D ∈ L, D.size = m) →
      (L.map Die.shiftedPoly).prod.eval 1 = (m : ℤ) ^ L.length
  | [], _ => by simp
  | D :: L, hL => by
    rw [List.map_cons, List.prod_cons, Polynomial.eval_mul, Die.eval_one_shiftedPoly,
      hL D List.mem_cons_self, eval_one_list_shiftedPoly_prod (fun E hE ↦
        hL E (List.mem_cons_of_mem D hE)), List.length_cons, pow_succ']

private lemma sum_prime_pow_exp_eq {m : ℕ} (hm : 1 ≤ m) {D₀ : Die} {L : List Die} {f : ℕ → ℕ}
    (hG : IsPartialGame m D₀ L f) {p : ℕ} (hp : p.Prime) :
    ∑ j ∈ Finset.Icc 1 (m.factorization p), f (p ^ j) = L.length * m.factorization p := by
  let v : ℕ → ℕ := fun c ↦ ((Polynomial.cyclotomic c ℤ).eval 1).toNat
  have hv_pos : ∀ c ∈ m.divisors.erase 1, 1 ≤ v c ∧ ((v c : ℕ) : ℤ) =
      (Polynomial.cyclotomic c ℤ).eval 1 := by
    intro c hc
    have hc_gt1 : 1 < c := one_lt_of_mem_divisors_erase_one hc
    have hnonneg : 1 ≤ (Polynomial.cyclotomic c ℤ).eval 1 := by
      rw [eval_one_cyclotomic_of_gt_one hc_gt1]
      split_ifs with hpp
      · exact_mod_cast (Nat.minFac_prime (by omega)).one_lt.le
      · rfl
    exact ⟨by dsimp [v]; omega, Int.toNat_of_nonneg (by omega)⟩
  have heval_eq : m ^ L.length = ∏ c ∈ m.divisors.erase 1, v c ^ f c := by
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [← eval_one_list_shiftedPoly_prod hG.2.1, hG.2.2, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    rw [Polynomial.eval_pow, (hv_pos c hc).2]
  have hfac := congrArg (fun x : ℕ ↦ x.factorization p) heval_eq
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    Nat.factorization_prod_apply (fun c hc ↦ pow_ne_zero _ (by have := (hv_pos c hc).1; omega))]
    at hfac
  let S : Finset ℕ := (Finset.Icc 1 (m.factorization p)).image (p ^ ·)
  have hS_sub : S ⊆ m.divisors.erase 1 := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    exact prime_pow_mem_divisors_erase_one hm hp hj.1 hj.2
  have hterm : ∀ c ∈ m.divisors.erase 1,
      (v c ^ f c).factorization p = if c ∈ S then f c else 0 := by
    intro c hc
    rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hcS : c ∈ S
    · rcases Finset.mem_image.mp hcS with ⟨j, hj, rfl⟩
      simp only [hcS, ↓reduceIte]
      have hv_eq : v (p ^ j) = p := by
        dsimp [v]
        rw [eval_one_cyclotomic_prime_pow_pos hp (Finset.mem_Icc.mp hj).1, Int.toNat_natCast]
      rw [hv_eq, hp.factorization_self, mul_one]
    · simp only [hcS, ↓reduceIte]
      have hv_fac : (v c).factorization p = 0 := by
        dsimp [v]
        rw [eval_one_cyclotomic_of_gt_one (one_lt_of_mem_divisors_erase_one hc)]
        split_ifs with hpp
        · rw [Int.toNat_natCast]
          rcases (isPrimePow_nat_iff c).mp hpp with ⟨q, j, hq, hj, rfl⟩
          rw [hq.pow_minFac hj.ne']
          have hqp : q ≠ p := by
            rintro rfl
            have hjm : j ≤ m.factorization q :=
              (hq.pow_dvd_iff_le_factorization (by omega)).mp
                (Nat.mem_divisors.mp (Finset.mem_erase.mp hc).2).1
            exact hcS (Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, hjm⟩, rfl⟩)
          exact Nat.factorization_eq_zero_of_not_dvd fun hpq ↦
            hqp ((hq.dvd_iff_eq hp.ne_one).mp hpq)
        · simp
      rw [hv_fac, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_subset hS_sub
    (fun c _ hcS ↦ by simp only [hcS, ↓reduceIte])] at hfac
  have hS_sum : (∑ c ∈ S, if c ∈ S then f c else 0) =
      ∑ j ∈ Finset.Icc 1 (m.factorization p), f (p ^ j) := by
    rw [Finset.sum_congr rfl (g := f) (fun c hc ↦ by simp only [hc, ↓reduceIte]),
      Finset.sum_image (Nat.pow_right_injective hp.two_le).injOn]
  rwa [hS_sum, eq_comm] at hfac

private def discrepancy (m N : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors,
    ∑ j ∈ Finset.Icc 1 (m.factorization p), ((f (p ^ j) : ℤ) - (N : ℤ)).natAbs

private lemma exists_gt_and_lt_of_sum_eq {k N : ℕ} {g : ℕ → ℕ} {j₀ : ℕ}
    (hj₀ : j₀ ∈ Finset.Icc 1 k) (hne : g j₀ ≠ N) (hsum : ∑ j ∈ Finset.Icc 1 k, g j = N * k) :
    (∃ i ∈ Finset.Icc 1 k, N < g i) ∧ (∃ j ∈ Finset.Icc 1 k, g j < N) := by
  have hcard : (Finset.Icc 1 k).card = k := by
    rw [Nat.card_Icc]
    omega
  constructor
  · by_contra! hle
    have hlt_sum : ∑ j ∈ Finset.Icc 1 k, g j < ∑ _j ∈ Finset.Icc 1 k, N :=
      Finset.sum_lt_sum hle ⟨j₀, hj₀, lt_of_le_of_ne (hle j₀ hj₀) hne⟩
    rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm] at hlt_sum
    omega
  · by_contra! hge
    have hgt_sum : ∑ _j ∈ Finset.Icc 1 k, N < ∑ j ∈ Finset.Icc 1 k, g j :=
      Finset.sum_lt_sum hge ⟨j₀, hj₀, lt_of_le_of_ne (hge j₀ hj₀) hne.symm⟩
    rw [Finset.sum_const, hcard, smul_eq_mul, mul_comm] at hgt_sum
    omega

private lemma stage1_equalize_prime_pows {m : ℕ} (hm : 1 ≤ m) {D₀ : Die} {L : List Die}
    {f : ℕ → ℕ} (hG : IsPartialGame m D₀ L f) :
    ∃ L₁ : List Die, ∃ f₁ : ℕ → ℕ, IsPartialGame m D₀ L₁ f₁ ∧
      ∀ c ∈ m.divisors.erase 1, IsPrimePow c → f₁ c = L₁.length := by
  suffices ∀ D : ℕ, ∀ L : List Die, ∀ f : ℕ → ℕ,
      discrepancy m L.length f = D → IsPartialGame m D₀ L f →
      ∃ L₁ : List Die, ∃ f₁ : ℕ → ℕ, IsPartialGame m D₀ L₁ f₁ ∧
        ∀ c ∈ m.divisors.erase 1, IsPrimePow c → f₁ c = L₁.length from
    this (discrepancy m L.length f) L f rfl hG
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    intro L f hD hG
    rcases Nat.eq_zero_or_pos D with rfl | hD_pos
    · refine ⟨L, f, hG, fun c hc hcpp ↦ ?_⟩
      rcases (isPrimePow_nat_iff c).mp hcpp with ⟨p, j, hp, hj, rfl⟩
      have hcm : p ^ j ∣ m := (Nat.mem_divisors.mp (Finset.mem_erase.mp hc).2).1
      have hp_mem : p ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hj.ne').trans hcm, by omega⟩
      have hj_mem : j ∈ Finset.Icc 1 (m.factorization p) :=
        Finset.mem_Icc.mpr ⟨hj, (hp.pow_dvd_iff_le_factorization (by omega)).mp hcm⟩
      have h0_p : ∑ r ∈ Finset.Icc 1 (m.factorization p),
          ((f (p ^ r) : ℤ) - (L.length : ℤ)).natAbs = 0 :=
        Finset.sum_eq_zero_iff.mp hD p hp_mem
      have h0_j : ((f (p ^ j) : ℤ) - (L.length : ℤ)).natAbs = 0 :=
        Finset.sum_eq_zero_iff.mp h0_p j hj_mem
      omega
    · have hex : ∃ p ∈ m.primeFactors, ∃ j₀ ∈ Finset.Icc 1 (m.factorization p),
          ((f (p ^ j₀) : ℤ) - (L.length : ℤ)).natAbs ≠ 0 := by
        by_contra! hall
        have hzero : discrepancy m L.length f = 0 :=
          Finset.sum_eq_zero fun p hp_mem ↦ Finset.sum_eq_zero fun r hr ↦ hall p hp_mem r hr
        omega
      rcases hex with ⟨p, hp_mem, j₀, hj₀, hne_abs⟩
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hne_val : f (p ^ j₀) ≠ L.length := by
        have := Int.natAbs_ne_zero.mp hne_abs; omega
      obtain ⟨⟨i, hi_mem, hi_gt⟩, ⟨j, hj_mem, hj_lt⟩⟩ :=
        exists_gt_and_lt_of_sum_eq (g := fun r ↦ f (p ^ r)) hj₀ hne_val
          (sum_prime_pow_exp_eq hm hG hp)
      rcases Finset.mem_Icc.mp hi_mem with ⟨hi1, him⟩
      rcases Finset.mem_Icc.mp hj_mem with ⟨hj1, hjm⟩
      have hij : i ≠ j := by rintro rfl; omega
      let L' : List Die := swapDie m i j hp hj1 :: L
      let f' : ℕ → ℕ := fun c ↦ f c + swapExp m p i j c
      have hG' : IsPartialGame m D₀ L' f' :=
        isPartialGame_cons hG (size_swapDie hm hp hi1 him hj1)
          (shiftedPoly_swapDie hm hp hi1 him hj1 hjm)
      have hdisc_lt : discrepancy m L'.length f' < D := by
        have hp_term : ∀ r ∈ Finset.Icc 1 (m.factorization p),
            ((f' (p ^ r) : ℤ) - (L.length + 1 : ℕ)).natAbs ≤
              ((f (p ^ r) : ℤ) - (L.length : ℤ)).natAbs := by
          intro r hr_mem
          rcases Finset.mem_Icc.mp hr_mem with ⟨hr1, hrm⟩
          have hpr_mem := prime_pow_mem_divisors_erase_one hm hp hr1 hrm
          dsimp only [f', swapExp]
          simp only [hpr_mem, ↓reduceIte, (Nat.pow_right_injective hp.two_le).eq_iff]
          split_ifs <;> subst_vars <;> omega
        rw [← hD, discrepancy, discrepancy, List.length_cons]
        refine Finset.sum_lt_sum ?_ ⟨p, hp_mem, ?_⟩
        · intro q hq_mem
          have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
          by_cases hqp : q = p
          · exact hqp ▸ Finset.sum_le_sum hp_term
          · refine le_of_eq (Finset.sum_congr rfl fun r hr_mem ↦ ?_)
            rcases Finset.mem_Icc.mp hr_mem with ⟨hr1, hrm⟩
            have hqr_mem := prime_pow_mem_divisors_erase_one hm hq hr1 hrm
            have hne_pow : ∀ {s : ℕ}, 1 ≤ s → q ^ r ≠ p ^ s := fun hs heq ↦
              hqp ((hq.dvd_iff_eq hp.ne_one).mp
                (hp.dvd_of_dvd_pow (heq.symm ▸ dvd_pow_self p (by omega))))
            dsimp only [f', swapExp]
            simp only [hqr_mem, hne_pow hi1, hne_pow hj1, ↓reduceIte]
            omega
        · refine Finset.sum_lt_sum hp_term ⟨i, hi_mem, ?_⟩
          have hpi_mem := prime_pow_mem_divisors_erase_one hm hp hi1 him
          dsimp only [f', swapExp]
          simp only [hpi_mem, (Nat.pow_right_injective hp.two_le).ne hij, ↓reduceIte]
          omega
      exact ih (discrepancy m L'.length f') hdisc_lt L' f' rfl hG'

private lemma stage2_apply_aux {m B t : ℕ} (hm : 1 ≤ m) (hB_mem : B ∈ m.divisors.erase 1)
    (hB_np : ¬ IsPrimePow B) {D₀ D : Die} {L : List Die} {f g : ℕ → ℕ}
    (hG : IsPartialGame m D₀ L f)
    (hpp : ∀ c ∈ m.divisors.erase 1, IsPrimePow c → f c = L.length)
    (hge : ∀ c ∈ m.divisors.erase 1, B + 1 ≤ c → f c = L.length)
    (hD_size : D.size = m)
    (hD_poly : D.shiftedPoly = ∏ c ∈ m.divisors.erase 1, (Polynomial.cyclotomic c ℤ) ^ g c)
    (hg_out : ∀ c, c ∉ compSupport B → g c = 1)
    (hg_B : f B + t * g B = t + L.length) :
    ∃ L' : List Die, ∃ f' : ℕ → ℕ, IsPartialGame m D₀ L' f' ∧
      (∀ c ∈ m.divisors.erase 1, IsPrimePow c → f' c = L'.length) ∧
      (∀ c ∈ m.divisors.erase 1, B ≤ c → f' c = L'.length) := by
  have hprops := compSupport_props hm hB_mem hB_np
  refine ⟨List.replicate t D ++ L, fun c ↦ f c + t * g c,
    isPartialGame_replicate_append t hG hD_size hD_poly, ?_, ?_⟩
  · intro c hc hcpp
    simp only [List.length_append, List.length_replicate,
      hg_out c (fun hcU ↦ hprops.2.2.1 c hcU hcpp), hpp c hc hcpp]
    omega
  · intro c hc hBc
    simp only [List.length_append, List.length_replicate]
    rcases eq_or_lt_of_le hBc with rfl | hBlt
    · exact hg_B
    · rw [hg_out c (fun hcU ↦ by have := hprops.2.2.2.1 c hcU; omega), hge c hc hBlt]
      omega

private lemma stage2_step {m B : ℕ} (hm : 1 ≤ m) {D₀ : Die} {L : List Die} {f : ℕ → ℕ}
    (hG : IsPartialGame m D₀ L f)
    (hpp : ∀ c ∈ m.divisors.erase 1, IsPrimePow c → f c = L.length)
    (hge : ∀ c ∈ m.divisors.erase 1, B + 1 ≤ c → f c = L.length) :
    ∃ L' : List Die, ∃ f' : ℕ → ℕ, IsPartialGame m D₀ L' f' ∧
      (∀ c ∈ m.divisors.erase 1, IsPrimePow c → f' c = L'.length) ∧
      (∀ c ∈ m.divisors.erase 1, B ≤ c → f' c = L'.length) := by
  by_cases hB : B ∈ m.divisors.erase 1 ∧ ¬ IsPrimePow B
  · rcases hB with ⟨hB_mem, hB_np⟩
    have hB_in : B ∈ compSupport B := (compSupport_props hm hB_mem hB_np).2.1
    rcases lt_trichotomy (f B) L.length with hlt | heq | hgt
    · refine stage2_apply_aux (t := L.length - f B) hm hB_mem hB_np hG hpp hge
        (size_incDie hm hB_mem hB_np) (shiftedPoly_incDie hm hB_mem hB_np)
        (fun c hc ↦ by simp only [hc, ↓reduceIte]) ?_
      simp only [hB_in, ↓reduceIte]
      omega
    · refine ⟨L, f, hG, hpp, fun c hc hBc ↦ ?_⟩
      rcases eq_or_lt_of_le hBc with rfl | hBlt
      · exact heq
      · exact hge c hc hBlt
    · refine stage2_apply_aux (t := f B - L.length) hm hB_mem hB_np hG hpp hge
        (size_decDie hm hB_mem hB_np) (shiftedPoly_decDie hm hB_mem hB_np)
        (fun c hc ↦ by simp only [hc, ↓reduceIte]) ?_
      simp only [hB_in, ↓reduceIte]
      omega
  · refine ⟨L, f, hG, hpp, fun c hc hBc ↦ ?_⟩
    rcases eq_or_lt_of_le hBc with rfl | hBlt
    · by_cases hcpp : IsPrimePow B
      · exact hpp B hc hcpp
      · exact absurd ⟨hc, hcpp⟩ hB
    · exact hge c hc hBlt

private lemma stage2_elim {m : ℕ} (hm : 1 ≤ m) {D₀ : Die} :
    ∀ (B : ℕ) {L : List Die} {f : ℕ → ℕ},
      IsPartialGame m D₀ L f →
      (∀ c ∈ m.divisors.erase 1, IsPrimePow c → f c = L.length) →
      (∀ c ∈ m.divisors.erase 1, B ≤ c → f c = L.length) →
      ∃ L' : List Die, ∃ f' : ℕ → ℕ, IsPartialGame m D₀ L' f' ∧
        ∀ c ∈ m.divisors.erase 1, f' c = L'.length
  | 0, L, f, hG, _, hge => ⟨L, f, hG, fun c hc ↦ hge c hc (Nat.zero_le c)⟩
  | B + 1, L, f, hG, hpp, hge => by
    obtain ⟨L₁, f₁, hG₁, hpp₁, hge₁⟩ := stage2_step hm hG hpp hge
    exact stage2_elim hm B hG₁ hpp₁ hge₁

/-! ### Gallian–Rusin characterization theorem -/

private lemma monic_poly_standard {m : ℕ} (hm : 1 ≤ m) : (Die.standard m).poly.Monic := by
  rw [← (Die.standard m).X_mul_shiftedPoly, Die.shiftedPoly_standard_eq_prod_cyclotomic hm]
  exact Polynomial.monic_X.mul
    (Polynomial.monic_prod_of_monic _ _ fun d _ ↦ Polynomial.cyclotomic.monic d ℤ)

private lemma prod_poly_dice_eq {n m : ℕ} (G : DiceGame n m) :
    ∏ j : Fin n, (G.dice j).poly =
      (Polynomial.X : Polynomial ℤ) ^ n * ∏ j : Fin n, (G.dice j).shiftedPoly := by
  calc
    ∏ j : Fin n, (G.dice j).poly =
        ∏ j : Fin n, (Polynomial.X * (G.dice j).shiftedPoly) := by
      refine Finset.prod_congr rfl fun j _ ↦ (G.dice j).X_mul_shiftedPoly.symm
    _ = (∏ _j : Fin n, (Polynomial.X : Polynomial ℤ)) *
          ∏ j : Fin n, (G.dice j).shiftedPoly :=
      Finset.prod_mul_distrib
    _ = (Polynomial.X : Polynomial ℤ) ^ n * ∏ j : Fin n, (G.dice j).shiftedPoly := by simp

/-- Gallian–Rusin characterization of solution dice: for $1 \le m$, an integer polynomial $P(X)$ is
the generating polynomial of some die occurring in a sum-standard $n$-dice game of dice-size $m$ if
and only if $P$ has nonnegative integer coefficients, $P$ is monic, $P(1) = m$, and $P(X) = X Q(X)$
for an integer polynomial $Q(X)$ all of whose complex roots satisfy $z^m = 1$. -/
theorem exists_isSolution_poly_iff {m : ℕ} (hm : 1 ≤ m) (P : Polynomial ℤ) :
    (∃ n : ℕ, ∃ D : Die, D.IsSolution n m ∧ D.poly = P) ↔
      (∀ i : ℕ, 0 ≤ P.coeff i) ∧ P.Monic ∧ P.eval 1 = (m : ℤ) ∧
        ∃ Q : Polynomial ℤ, P = Polynomial.X * Q ∧
          ∀ z : ℂ, Polynomial.aeval z Q = 0 → z ^ m = 1 := by
  constructor
  · rintro ⟨n, D, hsol, rfl⟩
    rw [Die.isSolution_def] at hsol
    rcases hsol with ⟨G, hG, i, rfl⟩
    have hprod_poly := G.isSumStandard_iff_prod_poly_eq.mp hG
    refine ⟨(G.dice i).coeff_poly_nonneg, ?_, ?_, (G.dice i).shiftedPoly,
      (G.dice i).X_mul_shiftedPoly.symm, ?_⟩
    · have hstd_mon : ((Die.standard m).poly ^ n).Monic := (monic_poly_standard hm).pow n
      have hlc_prod : ∏ j : Fin n, (G.dice j).poly.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_prod, hprod_poly, hstd_mon.leadingCoeff]
      have hdvd1 : (G.dice i).poly.leadingCoeff ∣ (1 : ℤ) :=
        hlc_prod ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hne0 : (G.dice i).poly ≠ 0 :=
        Die.poly_ne_zero (by simpa [G.size_dice i] using hm)
      have hlc_ne0 : (G.dice i).poly.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr hne0
      have hlc_nonneg : 0 ≤ (G.dice i).poly.leadingCoeff :=
        (G.dice i).coeff_poly_nonneg _
      have hunit : (G.dice i).poly.leadingCoeff = 1 ∨ (G.dice i).poly.leadingCoeff = -1 :=
        Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1)
      change (G.dice i).poly.leadingCoeff = 1
      omega
    · rw [Die.eval_one_poly, G.size_dice]
    · intro z hz
      have hXn : (Polynomial.X : Polynomial ℤ) ^ n ≠ 0 := pow_ne_zero n Polynomial.X_ne_zero
      have hprod_sh : ∏ j : Fin n, (G.dice j).shiftedPoly = (Die.standard m).shiftedPoly ^ n := by
        apply mul_left_cancel₀ hXn
        rw [← prod_poly_dice_eq G, hprod_poly, ← (Die.standard m).X_mul_shiftedPoly, mul_pow]
      have hdvd_sh : (G.dice i).shiftedPoly ∣ (Die.standard m).shiftedPoly ^ n :=
        hprod_sh ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rcases hdvd_sh with ⟨S, hS⟩
      have haev_pow : (Polynomial.aeval z (Die.standard m).shiftedPoly) ^ n = 0 := by
        rw [← map_pow, hS, map_mul, hz, zero_mul]
      have haev_std : Polynomial.aeval z (Die.standard m).shiftedPoly = 0 :=
        eq_zero_of_pow_eq_zero haev_pow
      have hgeom : (Die.standard m).shiftedPoly * ((Polynomial.X : Polynomial ℤ) - 1) =
          (Polynomial.X : Polynomial ℤ) ^ m - 1 := by
        rw [Die.shiftedPoly_standard, geom_sum_mul]
      have haev_zm : z ^ m - 1 = 0 := by
        have h := congrArg (Polynomial.aeval z) hgeom
        simpa [haev_std] using h.symm
      exact sub_eq_zero.mp haev_zm
  · rintro ⟨hnonneg, hmon, heval1, Q, hPQ, hroots⟩
    have hP0 : P.coeff 0 = 0 := by rw [hPQ, Polynomial.coeff_X_mul_zero]
    let D₀ : Die := Die.ofPoly P hnonneg hP0
    have hD₀_poly : D₀.poly = P := Die.poly_ofPoly P hnonneg hP0
    have hD₀_size : D₀.size = m := by
      rw [Die.size_ofPoly, heval1, Int.toNat_natCast]
    have hD₀_sh : D₀.shiftedPoly = Q := by
      apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ))
      rw [Die.X_mul_shiftedPoly, hD₀_poly, hPQ]
    have hQ_mon : Q.Monic := Polynomial.monic_X.of_mul_monic_left (hPQ ▸ hmon)
    have hQ_eval1 : Q.eval 1 = (m : ℤ) := by
      simpa [hPQ] using heval1
    obtain ⟨e₀, he₀⟩ :=
      exists_prod_cyclotomic_of_roots_pow_eq_one hm hQ_mon (by omega) hroots
    have hG₀ : IsPartialGame m D₀ [D₀] e₀ := by
      refine ⟨List.mem_cons_self, ?_, ?_⟩
      · intro D hD
        rw [List.mem_singleton.mp hD]
        exact hD₀_size
      · simpa [hD₀_sh] using he₀
    obtain ⟨L₁, f₁, hG₁, hpp₁⟩ := stage1_equalize_prime_pows hm hG₀
    have hge_top : ∀ c ∈ m.divisors.erase 1, m + 1 ≤ c → f₁ c = L₁.length := by
      intro c hc hle
      have hcm : c ≤ m := Nat.divisor_le (Finset.mem_erase.mp hc).2
      omega
    obtain ⟨L₂, f₂, hG₂, hall₂⟩ := stage2_elim hm (m + 1) hG₁ hpp₁ hge_top
    let n : ℕ := L₂.length
    have hsh_prod : (L₂.map Die.shiftedPoly).prod = (Die.standard m).shiftedPoly ^ n := by
      rw [hG₂.2.2, Die.shiftedPoly_standard_eq_prod_cyclotomic hm, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun c hc ↦ by rw [hall₂ c hc]
    let G : DiceGame n m :=
      { dice := fun j ↦ L₂.get j
        size_dice := fun j ↦ hG₂.2.1 (L₂.get j) (List.get_mem L₂ j) }
    have hG_std : G.IsSumStandard := by
      rw [G.isSumStandard_iff_prod_poly_eq, prod_poly_dice_eq G, Fin.prod_univ_def,
        show (fun j : Fin n ↦ (G.dice j).shiftedPoly) = Die.shiftedPoly ∘ L₂.get from rfl,
        ← List.map_map, List.map_get_finRange, hsh_prod, ← mul_pow, Die.X_mul_shiftedPoly]
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hG₂.1
    exact ⟨n, D₀, (D₀.isSolution_def n m).mpr ⟨G, hG_std, i, hi⟩, hD₀_poly⟩

/-- Monic-division formulation of `Combinatorics.exists_isSolution_poly_iff`: for $1 \le m$, an
integer polynomial $P(X)$ is the generating polynomial of a solution die of dice-size $m$ if and
only if $P$ has nonnegative integer coefficients, $P$ is monic, $P(1) = m$, $X \mid P$, and every
complex root of $P /_{\mathrm{m}} X$ satisfies $z^m = 1$. -/
theorem exists_isSolution_poly_divByMonic_iff {m : ℕ} (hm : 1 ≤ m) (P : Polynomial ℤ) :
    (∃ n : ℕ, ∃ D : Die, D.IsSolution n m ∧ D.poly = P) ↔
      (∀ i : ℕ, 0 ≤ P.coeff i) ∧ P.Monic ∧ P.eval 1 = (m : ℤ) ∧
        Polynomial.X ∣ P ∧
        ∀ z : ℂ, Polynomial.aeval z (P /ₘ Polynomial.X) = 0 → z ^ m = 1 := by
  rw [exists_isSolution_poly_iff hm P]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨Q, rfl, hroots⟩
    refine ⟨⟨Q, rfl⟩, ?_⟩
    rw [Polynomial.mul_divByMonic_cancel_left Q Polynomial.monic_X]
    exact hroots
  · rintro ⟨⟨Q, rfl⟩, hroots⟩
    rw [Polynomial.mul_divByMonic_cancel_left Q Polynomial.monic_X] at hroots
    exact ⟨Q, rfl, hroots⟩

end Combinatorics
