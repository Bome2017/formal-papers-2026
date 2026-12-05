module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yichuan Cao, Ruyong Feng, Yunfei Li, and
   Ruichen Qiu, "The Equivalence Problem for Generalized Airy Operators", arXiv:2607.00359 (v1),
   https://arxiv.org/abs/2607.00359. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00359.Operators
public import Papers.arxiv_2607_00359.PuiseuxExtension

import TauCeti.RingTheory.PowerSeries.Hensel

/-!
# Puiseux Series Solutions at Infinity for Generalized Airy Operators

This module formalizes Proposition 2.1 (`\label{PROP:Puiseuxsolutions}`) of `arXiv:2607.00359v1`,
describing all roots in the Puiseux series field $\bigcup_{r \ge 1} k((t^{1/r}))$ at $x = \infty$
($t = 1 / x$) of the characteristic equation $P(Y) + Q(x) = 0$ associated to a generalized Airy
operator $P(\partial) + Q(x)$ of type $(n, m)$ with $n, m > 0$.

## Main declarations

- `existsUnique_puiseuxUnit_of_root`: for each root $c \in k$ of $W^n + b_m = 0$ (where
  $b_m = Q.\mathrm{leadingCoeff}$), there exists a unique unit
  $w \in k\llbracket v \rrbracket^\times$ with $w(0) = c$ such that $\eta = v^{-q} w(v)$
  ($v = t^{1/e}$, $e = n / \gcd(n, m)$, $q = m / \gcd(n, m)$) satisfies $P(\eta) + Q(x) = 0$.
- `addVal_sub_single_ge_of_puiseuxUnit`: leading-term valuation expansion $\mathrm{ord}_t(\eta) =
  -m / n$ and $\mathrm{ord}_t(\eta - c t^{-m/n}) \ge -m / n + 1 / e$ for $\eta = v^{-q} w(v)$.
- `existsUnique_puiseuxUnit_of_isRoot`: uniqueness of the unit
  $w \in k\llbracket v \rrbracket^\times$ representing any root $\xi = v^{-q} w(v)$ of
  $P(Y) + Q(x) = 0$ with $w(0)^n + b_m = 0$.
- `isRoot_airyCharPoly_iff`: equivalence characterization of roots of $P(Y) + Q(x) = 0$ in
  `TauCeti.puiseuxField k` via units $w \in k\llbracket v \rrbracket^\times$ with
  $w(0)^n + b_m = 0$.
- `exists_fin_roots_airyCharPoly`: existence of $n$ pairwise distinct roots $c_1, \dots, c_n \in k$
  of $W^n + b_m = 0$ whose corresponding Puiseux series $\eta_i = v^{-q} w_{c_i}(v)$ lie in
  $k((t^{1/e}))$, are pairwise distinct, and exhaust all roots of $P(Y) + Q(x) = 0$ in
  `TauCeti.puiseuxField k`.
- `exists_fin_roots_of_isGeneralizedAiryOfType`: specialization to
  `Papers.arxiv_2607_00359.IsGeneralizedAiryOfType`.

## Source correspondence

- Proposition 2.1, `\label{PROP:Puiseuxsolutions}`
  (`equivalenceofAiryoperators.tex`, lines 182--261):
  `existsUnique_puiseuxUnit_of_root`, `addVal_sub_single_ge_of_puiseuxUnit`,
  `existsUnique_puiseuxUnit_of_isRoot`, `isRoot_airyCharPoly_iff`,
  `exists_fin_roots_airyCharPoly`, `exists_fin_roots_of_isGeneralizedAiryOfType`.
-/

public section

noncomputable section

open scoped Polynomial LaurentSeries

namespace Papers.arxiv_2607_00359

open RatFunc TauCeti.puiseuxField

/-! ### Arithmetic of $e = n / \gcd(n, m)$ and $q = m / \gcd(n, m)$ -/

section RamificationArithmetic

private theorem gcd_div_left_pos {n m : ℕ} (hn : 0 < n) : 0 < n / Nat.gcd n m :=
  Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) (Nat.gcd_pos_of_pos_left m hn)

private theorem gcd_div_right_pos {n m : ℕ} (hm : 0 < m) : 0 < m / Nat.gcd n m :=
  Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_right n m)) (Nat.gcd_pos_of_pos_right n hm)

private theorem div_gcd_mul_eq_mul_div_gcd (n m : ℕ) :
    (m / Nat.gcd n m) * n = m * (n / Nat.gcd n m) := by
  calc
    (m / Nat.gcd n m) * n = (m / Nat.gcd n m) * ((n / Nat.gcd n m) * Nat.gcd n m) := by
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left n m)]
    _ = ((m / Nat.gcd n m) * Nat.gcd n m) * (n / Nat.gcd n m) := by ring
    _ = m * (n / Nat.gcd n m) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right n m)]

private theorem neg_div_gcd_eq_neg_div {n m : ℕ} (hn : 0 < n) :
    -((m / Nat.gcd n m : ℕ) : ℚ) / ((n / Nat.gcd n m : ℕ) : ℚ) = -(m : ℚ) / (n : ℚ) := by
  have he_ne : ((n / Nat.gcd n m : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (gcd_div_left_pos hn))
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [div_eq_div_iff he_ne hn_ne]
  have hqn : ((m / Nat.gcd n m : ℕ) : ℚ) * (n : ℚ) =
      (m : ℚ) * ((n / Nat.gcd n m : ℕ) : ℚ) := by
    exact_mod_cast div_gcd_mul_eq_mul_div_gcd n m
  linarith

private theorem single_neg_div_eq_levelEmbedding {k : Type*} [Field k] (e : ℕ+) (q : ℕ) :
    single k (-(q : ℚ) / (e : ℚ)) 1 = levelEmbedding k e (HahnSeries.single (-(q : ℤ)) 1) := by
  apply Subtype.ext
  rw [coe_single, coe_levelEmbedding, LaurentSeries.ramifiedEmbedding_single]
  congr 1

end RamificationArithmetic

/-! ### Power-series splitting and leading-term valuation bound -/

section LeadingExpansion

private theorem powerSeries_eq_C_add_X_mul {k : Type*} [Field k] (w : PowerSeries k) :
    ∃ w₁ : PowerSeries k,
      w = PowerSeries.C (PowerSeries.constantCoeff w) + PowerSeries.X * w₁ := by
  refine ⟨PowerSeries.mk fun j ↦ PowerSeries.coeff (j + 1) w, PowerSeries.ext fun d ↦ ?_⟩
  cases d with
  | zero => simp
  | succ d => simp [PowerSeries.coeff_succ_X_mul]

private theorem zero_le_addVal_levelEmbedding_ofPowerSeries {k : Type*} [Field k]
    (e : ℕ+) (w : PowerSeries k) :
    (0 : WithTop ℚ) ≤ addVal k (levelEmbedding k e (HahnSeries.ofPowerSeries ℤ k w)) := by
  have h := (div_le_addVal_levelEmbedding_iff e (HahnSeries.ofPowerSeries ℤ k w) 0).mpr ?_
  · simpa using h
  · set f : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k w
    rcases eq_or_ne f 0 with hf0 | hf0
    · simp [hf0]
    · rw [← HahnSeries.order_eq_orderTop_of_ne_zero hf0, WithTop.coe_le_coe]
      by_contra! hlt
      have hc0 : f.coeff f.order = 0 := by
        change (HahnSeries.ofPowerSeries ℤ k w).coeff f.order = 0
        rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
        rintro ⟨n, hn⟩
        change (n : ℤ) = f.order at hn
        omega
      exact HahnSeries.leadingCoeff_ne_zero.mpr hf0 (by rwa [HahnSeries.leadingCoeff_eq])

variable {k : Type*} [Field k]

/-- Leading-term valuation expansion for a Puiseux series $\eta = v^{-q} w(v)$ where
$e = n / \gcd(n, m)$, $q = m / \gcd(n, m)$, and $w \in k\llbracket v \rrbracket^\times$ has
constant term $c = w(0)$: $\mathrm{ord}_t(\eta) = -m / n$ and
$\mathrm{ord}_t(\eta - c t^{-m/n}) \ge -m / n + 1 / e$. -/
theorem addVal_sub_single_ge_of_puiseuxUnit {n m : ℕ} (hn : 0 < n) (_hm : 0 < m)
    (w : (PowerSeries k)ˣ) :
    let e : ℕ := n / Nat.gcd n m
    let q : ℕ := m / Nat.gcd n m
    have he : 0 < e :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) (Nat.gcd_pos_of_pos_left m hn)
    let η : TauCeti.puiseuxField k :=
      single k (-(q : ℚ) / (e : ℚ)) 1 *
        levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k))
    addVal k η = (-(m : ℚ) / (n : ℚ) : WithTop ℚ) ∧
      ((-(m : ℚ) / (n : ℚ) + 1 / (e : ℚ) : ℚ) : WithTop ℚ) ≤
        addVal k (η - single k (-(m : ℚ) / (n : ℚ))
          (PowerSeries.constantCoeff (w : PowerSeries k))) := by
  intro e q he η
  set ep : ℕ+ := ⟨e, he⟩
  set c : k := PowerSeries.constantCoeff (w : PowerSeries k)
  have hc_ne : c ≠ 0 := (PowerSeries.isUnit_iff_constantCoeff.mp w.isUnit).ne_zero
  have hexp : -(q : ℚ) / (e : ℚ) = -(m : ℚ) / (n : ℚ) := neg_div_gcd_eq_neg_div hn
  obtain ⟨w₁, hw₁⟩ := powerSeries_eq_C_add_X_mul (w : PowerSeries k)
  have hof :
      HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k) =
        HahnSeries.C c + HahnSeries.single 1 1 * HahnSeries.ofPowerSeries ℤ k w₁ := by
    conv_lhs => rw [hw₁]
    rw [map_add, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]
  have hlev :
      levelEmbedding k ep (HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k)) =
        algebraMap k (TauCeti.puiseuxField k) c +
          single k (1 / (e : ℚ)) 1 *
            levelEmbedding k ep (HahnSeries.ofPowerSeries ℤ k w₁) := by
    rw [hof, map_add, map_mul]
    have hc_alg :
        levelEmbedding k ep (HahnSeries.C c) = algebraMap k (TauCeti.puiseuxField k) c := by
      apply Subtype.ext
      simp [coe_levelEmbedding, LaurentSeries.ramifiedEmbedding_single, HahnSeries.C_apply,
        HahnSeries.algebraMap_apply']
    rw [hc_alg]
    congr 2
    apply Subtype.ext
    rw [coe_levelEmbedding, LaurentSeries.ramifiedEmbedding_single, coe_single]
    norm_num [ep]
  have hlead :
      single k (-(q : ℚ) / (e : ℚ)) 1 * algebraMap k (TauCeti.puiseuxField k) c =
        single k (-(m : ℚ) / (n : ℚ)) c := by
    rw [mul_comm, algebraMap_mul_single, mul_one, hexp]
  have hdiff :
      η - single k (-(m : ℚ) / (n : ℚ)) c =
        single k (-(q : ℚ) / (e : ℚ)) 1 *
          (single k (1 / (e : ℚ)) 1 *
            levelEmbedding k ep (HahnSeries.ofPowerSeries ℤ k w₁)) := by
    dsimp only [η]
    rw [hlev, mul_add, hlead, add_sub_cancel_left]
  have hrem :
      ((-(m : ℚ) / (n : ℚ) + 1 / (e : ℚ) : ℚ) : WithTop ℚ) ≤
        addVal k (η - single k (-(m : ℚ) / (n : ℚ)) c) := by
    rw [hdiff, AddValuation.map_mul, AddValuation.map_mul,
      addVal_single _ (one_ne_zero (α := k)), addVal_single _ (one_ne_zero (α := k)), hexp]
    have hw₁_nonneg := zero_le_addVal_levelEmbedding_ofPowerSeries ep w₁
    calc
      ((-(m : ℚ) / (n : ℚ) + 1 / (e : ℚ) : ℚ) : WithTop ℚ) =
          ((-(m : ℚ) / (n : ℚ) : ℚ) : WithTop ℚ) +
            (((1 / (e : ℚ) : ℚ) : WithTop ℚ) + 0) := by
        rw [add_zero, ← WithTop.coe_add]
      _ ≤ ((-(m : ℚ) / (n : ℚ) : ℚ) : WithTop ℚ) +
            (((1 / (e : ℚ) : ℚ) : WithTop ℚ) +
              addVal k (levelEmbedding k ep (HahnSeries.ofPowerSeries ℤ k w₁))) :=
        add_le_add_right (add_le_add_right hw₁_nonneg _) _
  have hlt :
      addVal k (single k (-(m : ℚ) / (n : ℚ)) c) <
        addVal k (η - single k (-(m : ℚ) / (n : ℚ)) c) := by
    rw [addVal_single _ hc_ne]
    have he_pos_rat : (0 : ℚ) < 1 / (e : ℚ) := by positivity
    exact (WithTop.coe_lt_coe.mpr (lt_add_of_pos_right _ he_pos_rat)).trans_le hrem
  have hval : addVal k η = (-(m : ℚ) / (n : ℚ) : WithTop ℚ) := by
    have hsplit : η = single k (-(m : ℚ) / (n : ℚ)) c + (η - single k (-(m : ℚ) / (n : ℚ)) c) := by
      abel
    rw [hsplit, AddValuation.map_add_eq_of_lt_left (addVal k) hlt, addVal_single _ hc_ne]
  exact ⟨hval, hrem⟩

end LeadingExpansion

/-! ### Reciprocal Hensel lifting and Proposition 2.1 -/

section ReciprocalHensel

private def revPoly {k : Type*} [Semiring k] (P : k[X]) (n : ℕ) : k[X] :=
  ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (P.coeff (n - j))

private theorem revPoly_eval_zero {k : Type*} [Semiring k] (P : k[X]) (n : ℕ) :
    (revPoly P n).eval 0 = P.coeff n := by
  rw [revPoly, ← Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.lcoeff_apply, map_sum,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
  · simp
  · intro j _ hj
    simp [Polynomial.coeff_monomial, hj]

private theorem revPoly_natDegree_le {k : Type*} [Semiring k] (P : k[X]) (n : ℕ) :
    (revPoly P n).natDegree ≤ n := by
  refine (Polynomial.natDegree_sum_le _ _).trans ((Finset.fold_max_le n).mpr ⟨Nat.zero_le n, ?_⟩)
  intro j hj
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private theorem ofPowerSeries_aeval_X_pow_mul {k : Type*} [Field k] (P : k[X]) (n q : ℕ)
    (w : PowerSeries k) :
    HahnSeries.ofPowerSeries ℤ k (Polynomial.aeval (PowerSeries.X ^ q * w) (revPoly P n)) =
      ∑ j ∈ Finset.range (n + 1),
        HahnSeries.single ((q * j : ℤ)) (P.coeff (n - j)) *
          (HahnSeries.ofPowerSeries ℤ k w) ^ j := by
  simp only [revPoly, map_sum, Polynomial.aeval_monomial, map_mul, map_pow,
    HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, nsmul_eq_mul, mul_one, one_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C, mul_pow, HahnSeries.single_pow,
    nsmul_eq_mul, one_pow, ← mul_assoc, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add,
    mul_one, mul_comm (j : ℤ) (q : ℤ)]

private theorem aeval_single_mul_ofPowerSeries_eq {k : Type*} [Field k] {P : k[X]} {n : ℕ}
    (hPn : P.natDegree ≤ n) (q : ℕ) (w : (PowerSeries k)ˣ) :
    Polynomial.aeval
        (HahnSeries.single (-(q : ℤ)) 1 *
          HahnSeries.ofPowerSeries ℤ k (↑w⁻¹ : PowerSeries k)) P =
      HahnSeries.single (-(q * n : ℤ)) 1 *
        ((HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k)) ^ n)⁻¹ *
        HahnSeries.ofPowerSeries ℤ k
          (Polynomial.aeval (PowerSeries.X ^ q * (w : PowerSeries k)) (revPoly P n)) := by
  set u : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k)
  have hu_ne : u ≠ 0 :=
    (map_ne_zero_iff _ (HahnSeries.ofPowerSeries_injective)).mpr w.ne_zero
  have hu_inv : HahnSeries.ofPowerSeries ℤ k (↑w⁻¹ : PowerSeries k) = u⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right (a := u) ?_).symm
    rw [← map_mul, Units.mul_inv, map_one]
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hPn), ← Finset.sum_range_reflect,
    ofPowerSeries_aeval_X_pow_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n + 1 - 1 - j = n - j := by omega
  rw [hsub, Algebra.smul_def, mul_pow, HahnSeries.single_pow, nsmul_eq_mul, one_pow, hu_inv,
    HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C,
    ← mul_assoc, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  have hsing :
      HahnSeries.single (-(q * n : ℤ)) (1 : k) *
          HahnSeries.single ((q * j : ℤ)) (P.coeff (n - j)) =
        HahnSeries.single ((n - j : ℕ) * -(q : ℤ)) (P.coeff (n - j)) := by
    rw [HahnSeries.single_mul_single, one_mul]
    congr 2
    have hcast : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := Int.ofNat_sub hjn
    rw [hcast]
    ring
  have hpow : (u⁻¹) ^ (n - j) = (u ^ n)⁻¹ * u ^ j := by
    have hun_ne : u ^ n ≠ 0 := pow_ne_zero n hu_ne
    apply mul_left_cancel₀ hun_ne
    rw [← mul_assoc, mul_inv_cancel₀ hun_ne, one_mul, inv_pow,
      show u ^ n = u ^ (n - j) * u ^ j by rw [← pow_add, Nat.sub_add_cancel hjn],
      mul_assoc, mul_comm (u ^ j), ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hu_ne), one_mul]
  calc
    HahnSeries.single ((n - j : ℕ) * -(q : ℤ)) (P.coeff (n - j)) * (u⁻¹) ^ (n - j) =
        (HahnSeries.single (-(q * n : ℤ)) 1 *
          HahnSeries.single ((q * j : ℤ)) (P.coeff (n - j))) * ((u ^ n)⁻¹ * u ^ j) := by
      rw [hsing, hpow]
    _ = HahnSeries.single (-(q * n : ℤ)) 1 * (u ^ n)⁻¹ *
          (HahnSeries.single ((q * j : ℤ)) (P.coeff (n - j)) * u ^ j) := by
      ring

private theorem expand_toLaurentInf_poly_eq {k : Type*} [Field k] {Q : k[X]} {m : ℕ}
    (hQm : Q.natDegree ≤ m) (e : ℕ+) :
    LaurentSeries.expand k e (toLaurentInf k (algebraMap k[X] (RatFunc k) Q)) =
      HahnSeries.single (-(m * (e : ℕ) : ℤ)) 1 *
        HahnSeries.ofPowerSeries ℤ k
          (Polynomial.aeval (PowerSeries.X ^ (e : ℕ)) (revPoly Q m)) := by
  have hQ_sum : Q = ∑ i ∈ Finset.range (m + 1), Polynomial.monomial i (Q.coeff i) :=
    Q.as_sum_range' (m + 1) (Nat.lt_succ_of_le hQm)
  have htoL :
      toLaurentInf k (algebraMap k[X] (RatFunc k) Q) =
        ∑ i ∈ Finset.range (m + 1), HahnSeries.single (-(i : ℤ)) (Q.coeff i) := by
    conv_lhs => rw [hQ_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact toLaurentInf_algebraMap_monomial k i (Q.coeff i)
  have hexp :
      LaurentSeries.expand k e (toLaurentInf k (algebraMap k[X] (RatFunc k) Q)) =
        ∑ j ∈ Finset.range (m + 1),
          HahnSeries.single ((e : ℤ) * -((m - j : ℕ) : ℤ)) (Q.coeff (m - j)) := by
    rw [htoL, map_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : m + 1 - 1 - j = m - j := by omega
    rw [hsub, LaurentSeries.expand_single]
  have hrev :
      HahnSeries.ofPowerSeries ℤ k
          (Polynomial.aeval (PowerSeries.X ^ (e : ℕ)) (revPoly Q m)) =
        ∑ j ∈ Finset.range (m + 1),
          HahnSeries.single (((e : ℕ) * j : ℤ)) (Q.coeff (m - j)) := by
    have h1 := ofPowerSeries_aeval_X_pow_mul Q m (e : ℕ) 1
    simpa only [mul_one, map_one, one_pow] using h1
  rw [hexp, hrev, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [HahnSeries.single_mul_single, one_mul]
  congr 2
  have hcast : ((m - j : ℕ) : ℤ) = (m : ℤ) - (j : ℤ) := Int.ofNat_sub hjm
  rw [hcast]
  ring

private def airyHenselPoly {k : Type*} [Field k] (P Q : k[X]) (n m : ℕ) : (PowerSeries k)[X] :=
  Polynomial.C (Polynomial.aeval (PowerSeries.X ^ (n / Nat.gcd n m)) (revPoly Q m)) *
      Polynomial.X ^ n +
    ((revPoly P n).map (algebraMap k (PowerSeries k))).comp
      (Polynomial.C (PowerSeries.X ^ (m / Nat.gcd n m)) * Polynomial.X)

private theorem airyHenselPoly_eval {k : Type*} [Field k] (P Q : k[X]) (n m : ℕ)
    (w : PowerSeries k) :
    (airyHenselPoly P Q n m).eval w =
      Polynomial.aeval (PowerSeries.X ^ (n / Nat.gcd n m)) (revPoly Q m) * w ^ n +
        Polynomial.aeval (PowerSeries.X ^ (m / Nat.gcd n m) * w) (revPoly P n) := by
  simp only [airyHenselPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_map_algebraMap]

private theorem airyHenselPoly_eval_eq_zero_iff {k : Type*} [Field k] {P Q : k[X]} {n m : ℕ}
    (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hn : 0 < n) (w : (PowerSeries k)ˣ) :
    (airyHenselPoly P Q n m).eval (↑w⁻¹ : PowerSeries k) = 0 ↔
      let e : ℕ := n / Nat.gcd n m
      let q : ℕ := m / Nat.gcd n m
      have he : 0 < e := gcd_div_left_pos hn
      let η : TauCeti.puiseuxField k :=
        single k (-(q : ℚ) / (e : ℚ)) 1 *
          levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k))
      Polynomial.aeval η P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0 := by
  set e : ℕ := n / Nat.gcd n m
  set q : ℕ := m / Nat.gcd n m
  have he : 0 < e := gcd_div_left_pos hn
  set η : TauCeti.puiseuxField k :=
    single k (-(q : ℚ) / (e : ℚ)) 1 *
      levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k))
  set ep : ℕ+ := ⟨e, he⟩
  set wt : (PowerSeries k)ˣ := w⁻¹
  have hwt_inv : wt⁻¹ = w := inv_inv w
  have hPnat : P.natDegree ≤ n := (Polynomial.natDegree_eq_of_degree_eq_some hPn).le
  have hQnat : Q.natDegree ≤ m := (Polynomial.natDegree_eq_of_degree_eq_some hQm).le
  set u : LaurentSeries k := HahnSeries.ofPowerSeries ℤ k (wt : PowerSeries k)
  have hu_ne : u ≠ 0 :=
    (map_ne_zero_iff _ (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k))).mpr wt.ne_zero
  have hη_eq :
      η =
        levelEmbedding k ep
          (HahnSeries.single (-(q : ℤ)) 1 *
            HahnSeries.ofPowerSeries ℤ k (↑wt⁻¹ : PowerSeries k)) := by
    have hsing_q := single_neg_div_eq_levelEmbedding (k := k) ep q
    change single k (-(q : ℚ) / (e : ℚ)) 1 =
      levelEmbedding k ep (HahnSeries.single (-(q : ℤ)) 1) at hsing_q
    dsimp only [η]
    rw [hsing_q, ← map_mul, hwt_inv]
  have hQ_eq :
      toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) =
        levelEmbedding k ep
          (LaurentSeries.expand k ep (toLaurentInf k (algebraMap k[X] (RatFunc k) Q))) := by
    rw [toPuiseuxInf_def, AlgHom.comp_apply, ← levelEmbedding_expand 1 ep, one_mul]
  have hqn_me : -(q * n : ℤ) = -(m * (ep : ℕ) : ℤ) := by
    have hnat : q * n = m * (ep : ℕ) := div_gcd_mul_eq_mul_div_gcd n m
    have hint : ((q * n : ℕ) : ℤ) = ((m * (ep : ℕ) : ℕ) : ℤ) := congrArg Nat.cast hnat
    simpa only [Nat.cast_mul, neg_inj] using hint
  have hsum_laurent :
      Polynomial.aeval
            (HahnSeries.single (-(q : ℤ)) 1 *
              HahnSeries.ofPowerSeries ℤ k (↑wt⁻¹ : PowerSeries k)) P +
          LaurentSeries.expand k ep (toLaurentInf k (algebraMap k[X] (RatFunc k) Q)) =
        HahnSeries.single (-(q * n : ℤ)) 1 * (u ^ n)⁻¹ *
          HahnSeries.ofPowerSeries ℤ k ((airyHenselPoly P Q n m).eval (wt : PowerSeries k)) := by
    rw [aeval_single_mul_ofPowerSeries_eq hPnat q wt, expand_toLaurentInf_poly_eq hQnat ep,
      airyHenselPoly_eval, map_add, map_mul, map_pow, ← hqn_me]
    have hun_ne : u ^ n ≠ 0 := pow_ne_zero n hu_ne
    have hq_exp : (ep : ℕ) = n / Nat.gcd n m := rfl
    have hq_q : q = m / Nat.gcd n m := rfl
    rw [hq_exp, ← hq_q, mul_add, add_comm]
    congr 1
    calc
      HahnSeries.single (-(q * n : ℤ)) 1 *
            HahnSeries.ofPowerSeries ℤ k
              (Polynomial.aeval (PowerSeries.X ^ (n / Nat.gcd n m)) (revPoly Q m)) =
          HahnSeries.single (-(q * n : ℤ)) 1 * ((u ^ n)⁻¹ * u ^ n) *
            HahnSeries.ofPowerSeries ℤ k
              (Polynomial.aeval (PowerSeries.X ^ (n / Nat.gcd n m)) (revPoly Q m)) := by
        rw [inv_mul_cancel₀ hun_ne, mul_one]
      _ = HahnSeries.single (-(q * n : ℤ)) 1 * (u ^ n)⁻¹ *
            (HahnSeries.ofPowerSeries ℤ k
              (Polynomial.aeval (PowerSeries.X ^ (n / Nat.gcd n m)) (revPoly Q m)) * u ^ n) := by
        ring
  have hpre_ne : HahnSeries.single (-(q * n : ℤ)) (1 : k) * (u ^ n)⁻¹ ≠ 0 :=
    mul_ne_zero (HahnSeries.single_ne_zero one_ne_zero) (inv_ne_zero (pow_ne_zero n hu_ne))
  dsimp only
  have hη_fold :
      single k (-(q : ℚ) / ((n / Nat.gcd n m : ℕ) : ℚ)) 1 *
          levelEmbedding k ⟨n / Nat.gcd n m, gcd_div_left_pos hn⟩
            (HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k)) = η := rfl
  rw [hη_fold, hη_eq, hQ_eq, Polynomial.aeval_algHom_apply (levelEmbedding k ep), ← map_add,
    ← map_zero (levelEmbedding k ep),
    Function.Injective.eq_iff (f := levelEmbedding k ep) (levelEmbedding k ep).injective,
    hsum_laurent, mul_eq_zero, or_iff_right hpre_ne,
    ← map_zero (HahnSeries.ofPowerSeries ℤ k),
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)).eq_iff]

private theorem revPoly_comp_coeff_top {k : Type*} [Field k] (P : k[X]) (n q : ℕ) :
    (((revPoly P n).map (algebraMap k (PowerSeries k))).comp
        (Polynomial.C (PowerSeries.X ^ q) * Polynomial.X)).coeff n =
      PowerSeries.C (P.coeff 0) * PowerSeries.X ^ (q * n) := by
  simp only [revPoly, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.sum_comp,
    Polynomial.monomial_comp]
  rw [← Polynomial.lcoeff_apply, map_sum,
    Finset.sum_eq_single_of_mem n (Finset.self_mem_range_succ n)]
  · rw [Polynomial.lcoeff_apply, Nat.sub_self, mul_pow, ← Polynomial.C_pow, ← mul_assoc,
      ← Polynomial.C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      (ite_eq_left (rfl : n = n)), mul_one, PowerSeries.algebraMap_eq, ← pow_mul, mul_comm q n]
  · intro j hj hjn
    rw [Polynomial.lcoeff_apply]
    have hlt : j < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjn
    have hdeg :
        (Polynomial.C (algebraMap k (PowerSeries k) (P.coeff (n - j))) *
          (Polynomial.C (PowerSeries.X ^ q) * Polynomial.X) ^ j).natDegree < n := by
      have hx1 : (Polynomial.C (PowerSeries.X ^ q) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le (R := PowerSeries k))
      have hpow1 : ((Polynomial.C (PowerSeries.X ^ q) * Polynomial.X) ^ j).natDegree ≤ j :=
        Polynomial.natDegree_pow_le.trans ((Nat.mul_le_mul_left j hx1).trans (by simp))
      have h1 :
          (Polynomial.C (algebraMap k (PowerSeries k) (P.coeff (n - j))) *
            (Polynomial.C (PowerSeries.X ^ q) * Polynomial.X) ^ j).natDegree ≤ j :=
        (Polynomial.natDegree_C_mul_le _ _).trans hpow1
      omega
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg

private theorem airyHenselPoly_natDegree_le {k : Type*} [Field k] (P Q : k[X]) (n m : ℕ) :
    (airyHenselPoly P Q n m).natDegree ≤ n := by
  dsimp only [airyHenselPoly]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  · refine Polynomial.natDegree_comp_le.trans ?_
    have hx1 : (Polynomial.C (PowerSeries.X ^ (m / Nat.gcd n m)) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le (R := PowerSeries k))
    exact (Nat.mul_le_mul_left _ hx1).trans
      (by simpa [Polynomial.natDegree_map] using revPoly_natDegree_le P n)

private theorem airyHenselPoly_coeff_top {k : Type*} [Field k] (P Q : k[X]) (n m : ℕ) :
    (airyHenselPoly P Q n m).coeff n =
      Polynomial.aeval (PowerSeries.X ^ (n / Nat.gcd n m)) (revPoly Q m) +
        PowerSeries.C (P.coeff 0) * PowerSeries.X ^ ((m / Nat.gcd n m) * n) := by
  dsimp only [airyHenselPoly]
  rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    (ite_eq_left (rfl : n = n)), mul_one, revPoly_comp_coeff_top]

private theorem constantCoeff_aeval_revPoly_X_pow {k : Type*} [Field k] (P : k[X]) (n r : ℕ)
    (hr : r ≠ 0) :
    PowerSeries.constantCoeff (Polynomial.aeval (PowerSeries.X ^ r) (revPoly P n)) = P.coeff n := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_pow, PowerSeries.constantCoeff_X,
    zero_pow hr,
    show PowerSeries.constantCoeff.comp (algebraMap k (PowerSeries k)) = RingHom.id k from
      RingHom.ext fun c ↦ PowerSeries.constantCoeff_C c]
  exact revPoly_eval_zero P n

private theorem constantCoeff_airyHenselPoly_coeff_top {k : Type*} [Field k] (P Q : k[X])
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    PowerSeries.constantCoeff ((airyHenselPoly P Q n m).coeff n) = Q.coeff m := by
  have he_ne : n / Nat.gcd n m ≠ 0 := Nat.ne_of_gt (gcd_div_left_pos hn)
  have hqn_ne : (m / Nat.gcd n m) * n ≠ 0 :=
    Nat.ne_of_gt (mul_pos (gcd_div_right_pos hm) hn)
  rw [airyHenselPoly_coeff_top, map_add, constantCoeff_aeval_revPoly_X_pow Q m _ he_ne,
    map_mul, PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X,
    zero_pow hqn_ne, mul_zero, add_zero]

private theorem airyHenselPoly_map_constantCoeff {k : Type*} [Field k] {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hn : 0 < n) (hm : 0 < m) :
    (airyHenselPoly P Q n m).map PowerSeries.constantCoeff =
      Polynomial.C Q.leadingCoeff * Polynomial.X ^ n + 1 := by
  have hPnat : P.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hPn
  have hQnat : Q.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hQm
  have hQ_const :
      PowerSeries.constantCoeff
          (Polynomial.aeval (PowerSeries.X ^ (n / Nat.gcd n m)) (revPoly Q m)) =
        Q.leadingCoeff := by
    rw [constantCoeff_aeval_revPoly_X_pow Q m _ (Nat.ne_of_gt (gcd_div_left_pos hn)), ← hQnat]
    rfl
  have hcomp_map :
      (((revPoly P n).map (algebraMap k (PowerSeries k))).comp
          (Polynomial.C (PowerSeries.X ^ (m / Nat.gcd n m)) * Polynomial.X)).map
          PowerSeries.constantCoeff = 1 := by
    rw [Polynomial.map_comp, Polynomial.map_map,
      show PowerSeries.constantCoeff.comp (algebraMap k (PowerSeries k)) = RingHom.id k from
        RingHom.ext fun c ↦ PowerSeries.constantCoeff_C c,
      Polynomial.map_id, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_pow,
      PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt (gcd_div_right_pos hm)),
      Polynomial.C_0, zero_mul, Polynomial.comp_zero, revPoly_eval_zero, ← hPnat]
    change Polynomial.C P.leadingCoeff = 1
    rw [hP.leadingCoeff, map_one]
  dsimp only [airyHenselPoly]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, hQ_const, hcomp_map]

private theorem isCoprime_X_sub_C_div_of_pow_add_C_eq_zero {k : Type*} [Field k] [CharZero k]
    {n : ℕ} (hn : 0 < n) {b : k} (hb : b ≠ 0) {α : k} (hα : α ^ n + b = 0) :
    ∃ h : k[X],
      Polynomial.X ^ n + Polynomial.C b = (Polynomial.X - Polynomial.C α) * h ∧
        IsCoprime (Polynomial.X - Polynomial.C α) h := by
  have hα_ne : α ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.ne_of_gt hn), zero_add] at hα
    exact hb hα
  have hdvd : Polynomial.X - Polynomial.C α ∣ Polynomial.X ^ n + Polynomial.C b := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, hα]
  obtain ⟨h, hprod⟩ := hdvd
  refine ⟨h, hprod, ?_⟩
  rw [(Polynomial.irreducible_X_sub_C α).coprime_iff_not_dvd]
  intro hdvd2
  obtain ⟨r, rfl⟩ := hdvd2
  have hprod_sq :
      Polynomial.X ^ n + Polynomial.C b = (Polynomial.X - Polynomial.C α) ^ 2 * r := by
    rw [hprod, sq, mul_assoc]
  have hdvd_deriv :
      Polynomial.X - Polynomial.C α ∣
        Polynomial.derivative (Polynomial.X ^ n + Polynomial.C b) := by
    rw [congrArg Polynomial.derivative hprod_sq, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one, Nat.cast_ofNat]
    exact dvd_add
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by simp) _) _)
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.derivative_add,
    Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hdvd_deriv
  have hn_ne : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  exact mul_ne_zero hn_ne (pow_ne_zero _ hα_ne) hdvd_deriv

section CharZeroSolutions

variable {k : Type*} [Field k] [CharZero k]

/-- For each root $c \in k$ of $W^n + b_m = 0$ (where $b_m = Q.\mathrm{leadingCoeff}$), there
exists a unique unit $w \in k\llbracket v \rrbracket^\times$ with $w(0) = c$ such that
$\eta = v^{-q} w(v)$ ($v = t^{1/e}$, $e = n / \gcd(n, m)$, $q = m / \gcd(n, m)$) satisfies
$P(\eta) + Q(x) = 0$. -/
theorem existsUnique_puiseuxUnit_of_root {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hn : 0 < n) (hm : 0 < m) {c : k} (hc : c ^ n + Q.leadingCoeff = 0) :
    ∃! w : (PowerSeries k)ˣ,
      PowerSeries.constantCoeff (w : PowerSeries k) = c ∧
        let e : ℕ := n / Nat.gcd n m
        let q : ℕ := m / Nat.gcd n m
        have he : 0 < e :=
          Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) (Nat.gcd_pos_of_pos_left m hn)
        let η : TauCeti.puiseuxField k :=
          single k (-(q : ℚ) / (e : ℚ)) 1 *
            levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k))
        Polynomial.aeval η P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0 := by
  have hQ_ne : Q ≠ 0 := by
    rintro rfl
    simp at hQm
  have hQnat : Q.natDegree = m := Polynomial.natDegree_eq_of_degree_eq_some hQm
  set bm : k := Q.leadingCoeff
  have hbm_ne : bm ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.ne_of_gt hn), zero_add] at hc
    exact hbm_ne hc
  set α : k := c⁻¹
  have hα_ne : α ≠ 0 := inv_ne_zero hc_ne
  have hα_root : α ^ n + bm⁻¹ = 0 := by
    dsimp only [α]
    rw [inv_pow]
    have hcn_ne : c ^ n ≠ 0 := pow_ne_zero n hc_ne
    field_simp
    linear_combination hc
  set G : (PowerSeries k)[X] := airyHenselPoly P Q n m
  have hG_top_const : PowerSeries.constantCoeff (G.coeff n) = bm := by
    rw [constantCoeff_airyHenselPoly_coeff_top P Q hn hm, ← hQnat]
    rfl
  have hu0_isUnit : IsUnit (G.coeff n) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hG_top_const ▸ hbm_ne.isUnit)
  obtain ⟨u0, hu0⟩ := hu0_isUnit
  have hu0_ne : (u0 : PowerSeries k) ≠ 0 := u0.ne_zero
  have hG_deg : G.natDegree = n :=
    le_antisymm (airyHenselPoly_natDegree_le P Q n m)
      (Polynomial.le_natDegree_of_ne_zero (hu0.symm ▸ hu0_ne))
  set Gtilde : (PowerSeries k)[X] := Polynomial.C (↑u0⁻¹ : PowerSeries k) * G
  have hGtilde_monic : Gtilde.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_C_mul u0⁻¹.ne_zero,
      hG_deg, Polynomial.coeff_C_mul, ← hu0, Units.inv_mul]
  have hGtilde_eval : ∀ s : PowerSeries k, Gtilde.eval s = 0 ↔ G.eval s = 0 := fun s ↦ by
    simp only [Gtilde, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero,
      or_iff_right u0⁻¹.ne_zero]
  have hu0_inv_const : PowerSeries.constantCoeff (↑u0⁻¹ : PowerSeries k) = bm⁻¹ := by
    apply mul_left_cancel₀ hbm_ne
    rw [mul_inv_cancel₀ hbm_ne, ← hG_top_const, ← hu0, ← map_mul, Units.mul_inv, map_one]
  have hGtilde_map :
      Gtilde.map PowerSeries.constantCoeff = Polynomial.X ^ n + Polynomial.C bm⁻¹ := by
    rw [Polynomial.map_mul, Polynomial.map_C, hu0_inv_const,
      airyHenselPoly_map_constantCoeff hP hPn hQm hn hm, mul_add, ← mul_assoc, ← Polynomial.C_mul,
      inv_mul_cancel₀ hbm_ne, map_one, one_mul, mul_one, add_comm]
  obtain ⟨h, hprod, hcop⟩ :=
    isCoprime_X_sub_C_div_of_pow_add_C_eq_zero hn (inv_ne_zero hbm_ne) hα_root
  obtain ⟨G₁, H₁, hG₁_monic, -, hG₁_map, hH₁_map, hG₁H₁⟩ :=
    hGtilde_monic.exists_monic_mul_eq_of_isCoprime (Polynomial.monic_X_sub_C α) hcop
      (hGtilde_map.trans hprod)
  have hG₁_deg : G₁.natDegree = 1 := by
    rw [← hG₁_monic.natDegree_map PowerSeries.constantCoeff, hG₁_map,
      Polynomial.natDegree_X_sub_C]
  set wt0 : PowerSeries k := -G₁.coeff 0
  have hG₁_coeff1 : G₁.coeff 1 = 1 := by
    rw [← hG₁_deg]
    exact hG₁_monic.leadingCoeff
  have hG₁_eq : G₁ = Polynomial.X - Polynomial.C wt0 := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one hG₁_deg.le, hG₁_coeff1, map_one,
      one_mul, sub_eq_add_neg, ← map_neg]
    congr 2
    exact (neg_neg _).symm
  have hwt0_const : PowerSeries.constantCoeff wt0 = α := by
    have h0 := congrArg (fun p : k[X] ↦ p.coeff 0) hG₁_map
    simp only [hG₁_eq, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub,
      neg_inj] at h0
    exact h0
  obtain ⟨wt_unit, hwt_unit⟩ :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (hwt0_const ▸ hα_ne.isUnit)
  have hG₁_eval_wt : G₁.eval (wt_unit : PowerSeries k) = 0 := by
    rw [hG₁_eq, hwt_unit, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self]
  have hG_eval_wt : G.eval (wt_unit : PowerSeries k) = 0 := by
    rw [← hGtilde_eval, ← hG₁H₁, Polynomial.eval_mul, hG₁_eval_wt, zero_mul]
  set w₀ : (PowerSeries k)ˣ := wt_unit⁻¹
  have hw₀_const : PowerSeries.constantCoeff (w₀ : PowerSeries k) = c := by
    have hmul : PowerSeries.constantCoeff (wt_unit : PowerSeries k) * c = 1 := by
      rw [hwt_unit, hwt0_const]
      exact inv_mul_cancel₀ hc_ne
    apply mul_left_cancel₀ hα_ne
    rw [← hwt0_const, ← hwt_unit, ← map_mul, Units.mul_inv, map_one]
    exact hmul.symm
  have hw₀_sol :
      let e : ℕ := n / Nat.gcd n m
      let q : ℕ := m / Nat.gcd n m
      have he : 0 < e := gcd_div_left_pos hn
      let η : TauCeti.puiseuxField k :=
        single k (-(q : ℚ) / (e : ℚ)) 1 *
          levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w₀ : PowerSeries k))
      Polynomial.aeval η P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0 := by
    rw [← airyHenselPoly_eval_eq_zero_iff hPn hQm hn w₀, inv_inv]
    exact hG_eval_wt
  refine ⟨w₀, ⟨hw₀_const, hw₀_sol⟩, ?_⟩
  rintro w' ⟨hw'_const, hw'_sol⟩
  have hG_eval_w' : G.eval (↑w'⁻¹ : PowerSeries k) = 0 :=
    (airyHenselPoly_eval_eq_zero_iff hPn hQm hn w').mpr hw'_sol
  have hGtilde_eval_w' : Gtilde.eval (↑w'⁻¹ : PowerSeries k) = 0 :=
    (hGtilde_eval _).mpr hG_eval_w'
  obtain ⟨H₂, hH₂⟩ :=
    Polynomial.dvd_iff_isRoot.mpr hGtilde_eval_w'
  have hw'_inv_const : PowerSeries.constantCoeff (↑w'⁻¹ : PowerSeries k) = α := by
    have hmul :
        PowerSeries.constantCoeff (w' : PowerSeries k) *
          PowerSeries.constantCoeff (↑w'⁻¹ : PowerSeries k) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    apply mul_left_cancel₀ hc_ne
    rw [hw'_const] at hmul
    rw [hmul]
    dsimp only [α]
    exact (mul_inv_cancel₀ hc_ne).symm
  have hlin_map :
      (Polynomial.X - Polynomial.C (↑w'⁻¹ : PowerSeries k)).map PowerSeries.constantCoeff =
        G₁.map PowerSeries.constantCoeff := by
    rw [hG₁_map, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hw'_inv_const]
  have hcop' :
      IsCoprime (G₁.map PowerSeries.constantCoeff) (H₁.map PowerSeries.constantCoeff) := by
    rw [hG₁_map, hH₁_map]
    exact hcop
  obtain ⟨hG_eq, -⟩ :=
    hG₁_monic.eq_and_eq_of_mul_eq_mul_of_isCoprime
      (Polynomial.monic_X_sub_C (↑w'⁻¹ : PowerSeries k)) hlin_map.symm hcop'
      (hG₁H₁.trans hH₂)
  have hwt_eq : (wt_unit : PowerSeries k) = (↑w'⁻¹ : PowerSeries k) := by
    have hc0 := congrArg (fun p : (PowerSeries k)[X] ↦ -p.coeff 0) hG_eq
    simpa only [hG₁_eq, hwt_unit, Polynomial.coeff_sub, Polynomial.coeff_X_zero,
      Polynomial.coeff_C_zero, zero_sub, neg_neg] using hc0
  exact inv_injective (Units.ext hwt_eq.symm)

end CharZeroSolutions

/-! ### Complete root classification in `TauCeti.puiseuxField k` -/

section AlgClosedClassification

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

private theorem exists_fin_roots_pow_add_C {n : ℕ} (hn : 0 < n) {b : k} (hb : b ≠ 0) :
    ∃ c : Fin n → k, Function.Injective c ∧ ∀ i : Fin n, c i ^ n + b = 0 := by
  set f : k[X] := Polynomial.X ^ n + Polynomial.C b
  have hf_deg : f.natDegree = n := Polynomial.natDegree_X_pow_add_C
  have hf_ne : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hf_deg.symm ▸ hn)
  have hcard : f.roots.card = n := (IsAlgClosed.card_roots_eq_natDegree).trans hf_deg
  have hsep : f.Separable := by
    have hn_ne : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hderiv : f.derivative = Polynomial.C (n : k) * Polynomial.X ^ (n - 1) := by
      simp [f, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C]
    rw [Polynomial.Separable, hderiv]
    refine ⟨Polynomial.C b⁻¹, -Polynomial.C (b⁻¹ * (n : k)⁻¹) * Polynomial.X, ?_⟩
    have hX : Polynomial.X * (Polynomial.X ^ (n - 1) : k[X]) = Polynomial.X ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    calc
      Polynomial.C b⁻¹ * (Polynomial.X ^ n + Polynomial.C b) +
            -Polynomial.C (b⁻¹ * (n : k)⁻¹) * Polynomial.X *
              (Polynomial.C (n : k) * Polynomial.X ^ (n - 1)) =
          Polynomial.C b⁻¹ * Polynomial.X ^ n + Polynomial.C (b⁻¹ * b) -
            Polynomial.C (b⁻¹ * ((n : k)⁻¹ * (n : k))) *
              (Polynomial.X * Polynomial.X ^ (n - 1)) := by
        simp only [mul_add, Polynomial.C_mul, neg_mul, sub_eq_add_neg]
        ring
      _ = 1 := by
        rw [inv_mul_cancel₀ hb, inv_mul_cancel₀ hn_ne, mul_one, map_one, hX, add_sub_cancel_left]
  have hnodup : f.roots.Nodup := Polynomial.nodup_roots hsep
  obtain ⟨l, hl⟩ := Quotient.exists_rep f.roots
  have hcoe : (l : Multiset k) = f.roots := hl
  have hl_nodup : l.Nodup := Multiset.coe_nodup.mp (hcoe.symm ▸ hnodup)
  have hl_len : l.length = n := by
    rw [← Multiset.coe_card, hcoe]
    exact hcard
  refine ⟨fun i ↦ l[i.val]'(by omega), ?_, ?_⟩
  · intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hl_nodup).mp hij)
  · intro i
    have hmem : l[i.val]'(by omega) ∈ f.roots := by
      rw [← hcoe, Multiset.mem_coe]
      exact List.getElem_mem _
    simpa [f] using (Polynomial.mem_roots hf_ne).mp hmem

/-- Complete classification of roots of $P(Y) + Q(x) = 0$ in `TauCeti.puiseuxField k`
(Proposition 2.1, `\label{PROP:Puiseuxsolutions}`): when $P \in k[X]$ is monic of degree $n > 0$
and $Q \in k[X]$ has degree $m > 0$ with leading coefficient $b_m$, there exist $n$ pairwise
distinct roots $c_1, \dots, c_n \in k$ of $W^n + b_m = 0$ and corresponding units
$w_1, \dots, w_n \in k\llbracket v \rrbracket^\times$ with $w_i(0) = c_i$ such that
$\eta_i = v^{-q} w_i(v) \in k((t^{1/e}))$ ($v = t^{1/e}$, $e = n / \gcd(n, m)$,
$q = m / \gcd(n, m)$) are pairwise distinct and exhaust all roots of $P(Y) + Q(x) = 0$ in
`TauCeti.puiseuxField k`. -/
theorem exists_fin_roots_airyCharPoly {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hn : 0 < n) (hm : 0 < m) :
    let e : ℕ := n / Nat.gcd n m
    let q : ℕ := m / Nat.gcd n m
    have he : 0 < e :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) (Nat.gcd_pos_of_pos_left m hn)
    ∃ (c : Fin n → k) (w : Fin n → (PowerSeries k)ˣ),
      Function.Injective c ∧
        (∀ i : Fin n, c i ^ n + Q.leadingCoeff = 0) ∧
        (∀ i : Fin n, PowerSeries.constantCoeff (w i : PowerSeries k) = c i) ∧
        let η : Fin n → TauCeti.puiseuxField k := fun i ↦
          single k (-(q : ℚ) / (e : ℚ)) 1 *
            levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w i : PowerSeries k))
        Function.Injective η ∧
          (∀ i : Fin n, η i ∈ (levelEmbedding k ⟨e, he⟩).range) ∧
          (∀ ξ : TauCeti.puiseuxField k,
            Polynomial.aeval ξ P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0 ↔
              ∃ i : Fin n, ξ = η i) := by
  intro e q he
  have hQ_ne : Q ≠ 0 := by
    rintro rfl
    simp at hQm
  obtain ⟨c, hc_inj, hc_root⟩ :=
    exists_fin_roots_pow_add_C hn (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
  choose w hw hw_uniq using fun i : Fin n ↦
    existsUnique_puiseuxUnit_of_root hP hPn hQm hn hm (hc_root i)
  set ep : ℕ+ := ⟨e, he⟩
  set η : Fin n → TauCeti.puiseuxField k := fun i ↦
    single k (-(q : ℚ) / (e : ℚ)) 1 *
      levelEmbedding k ep (HahnSeries.ofPowerSeries ℤ k (w i : PowerSeries k))
  have hs_ne : single k (-(q : ℚ) / (e : ℚ)) (1 : k) ≠ 0 :=
    mt single_eq_zero_iff.mp one_ne_zero
  have hη_inj : Function.Injective η := by
    intro i j hij
    have hlev_eq := mul_left_cancel₀ hs_ne hij
    have hof_eq := (levelEmbedding k ep).injective hlev_eq
    have hw_eq := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k) hof_eq
    have hc_eq : c i = c j := by
      rw [← (hw i).1, ← (hw j).1, hw_eq]
    exact hc_inj hc_eq
  have hη_range : ∀ i : Fin n, η i ∈ (levelEmbedding k ep).range := by
    intro i
    refine ⟨HahnSeries.single (-(q : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ k (w i : PowerSeries k), ?_⟩
    rw [map_mul]
    change levelEmbedding k ep (HahnSeries.single (-(q : ℤ)) 1) *
      levelEmbedding k ep (HahnSeries.ofPowerSeries ℤ k (w i : PowerSeries k)) = _
    rw [← single_neg_div_eq_levelEmbedding ep q]
    rfl
  set F : (TauCeti.puiseuxField k)[X] :=
    P.map (algebraMap k (TauCeti.puiseuxField k)) +
      Polynomial.C (toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q))
  have hPmap_monic : (P.map (algebraMap k (TauCeti.puiseuxField k))).Monic := hP.map _
  have hPmap_deg : (P.map (algebraMap k (TauCeti.puiseuxField k))).natDegree = n := by
    rw [Polynomial.natDegree_map, Polynomial.natDegree_eq_of_degree_eq_some hPn]
  have hF_deg : F.natDegree = n := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, hPmap_deg]
    rw [hPmap_deg, Polynomial.natDegree_C]
    exact hn
  have hF_ne : F ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (hF_deg.symm ▸ hn)
  have hF_eval :
      ∀ ξ : TauCeti.puiseuxField k,
        F.eval ξ = Polynomial.aeval ξ P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) :=
    fun ξ ↦ by simp [F, Polynomial.eval_map_algebraMap]
  set M : Multiset (TauCeti.puiseuxField k) := Finset.univ.val.map η
  have hM_nodup : M.Nodup :=
    Multiset.Nodup.map hη_inj Finset.univ.nodup
  have hM_le : M ≤ F.roots := by
    rw [Multiset.le_iff_subset hM_nodup]
    intro ξ hξ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hξ
    rw [Polynomial.mem_roots hF_ne, Polynomial.IsRoot, hF_eval]
    exact (hw i).2
  have hM_card : M.card = n := by
    simp [M]
  have hF_card_le : F.roots.card ≤ n := hF_deg ▸ Polynomial.card_roots' F
  have hroots_eq : M = F.roots :=
    Multiset.eq_of_le_of_card_le hM_le (by omega)
  refine ⟨c, w, hc_inj, hc_root, fun i ↦ (hw i).1, hη_inj, hη_range, fun ξ ↦ ?_⟩
  rw [← hF_eval, ← Polynomial.IsRoot, ← Polynomial.mem_roots hF_ne, ← hroots_eq]
  simp only [M, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, eq_comm]
  rfl

/-- Converse and uniqueness characterization for roots of $P(Y) + Q(x) = 0$ in
`TauCeti.puiseuxField k` (Proposition 2.1, `\label{PROP:Puiseuxsolutions}`): any root
$\xi \in \bigcup_{r \ge 1} k((t^{1/r}))$ of $P(Y) + Q(x) = 0$ has the form
$\xi = v^{-q} w(v)$ for a unique unit $w \in k\llbracket v \rrbracket^\times$ whose constant term
$c = w(0)$ satisfies $c^n + b_m = 0$. -/
theorem existsUnique_puiseuxUnit_of_isRoot {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hn : 0 < n) (hm : 0 < m) {ξ : TauCeti.puiseuxField k}
    (hξ : Polynomial.aeval ξ P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0) :
    let e : ℕ := n / Nat.gcd n m
    let q : ℕ := m / Nat.gcd n m
    have he : 0 < e :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) (Nat.gcd_pos_of_pos_left m hn)
    ∃! w : (PowerSeries k)ˣ,
      (PowerSeries.constantCoeff (w : PowerSeries k)) ^ n + Q.leadingCoeff = 0 ∧
        ξ =
          single k (-(q : ℚ) / (e : ℚ)) 1 *
            levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k)) := by
  intro e q he
  set ep : ℕ+ := ⟨e, he⟩
  have hs_ne : single k (-(q : ℚ) / (e : ℚ)) (1 : k) ≠ 0 :=
    mt single_eq_zero_iff.mp one_ne_zero
  obtain ⟨c, w, -, hc_root, hw_const, -, -, hall⟩ :=
    exists_fin_roots_airyCharPoly hP hPn hQm hn hm
  obtain ⟨i, rfl⟩ := (hall ξ).mp hξ
  refine ⟨w i, ⟨by rw [hw_const i]; exact hc_root i, rfl⟩, ?_⟩
  rintro w' ⟨-, hξ_eq⟩
  have hlev_eq := mul_left_cancel₀ hs_ne hξ_eq.symm
  have hof_eq := (levelEmbedding k ep).injective hlev_eq
  exact Units.ext (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k) hof_eq)

/-- Equivalence characterization of roots of $P(Y) + Q(x) = 0$ in `TauCeti.puiseuxField k`
(Proposition 2.1, `\label{PROP:Puiseuxsolutions}`): $\xi \in \bigcup_{r \ge 1} k((t^{1/r}))$
solves $P(\xi) + Q(x) = 0$ if and only if there exists a root $c \in k$ of $W^n + b_m = 0$ such
that $\xi = v^{-q} w_c(v)$ for the unique unit $w_c \in k\llbracket v \rrbracket^\times$ with
$w_c(0) = c$ solving $P(v^{-q} w_c(v)) + Q(x) = 0$. -/
theorem isRoot_airyCharPoly_iff {P Q : k[X]} {n m : ℕ}
    (hP : P.Monic) (hPn : P.degree = (n : WithBot ℕ)) (hQm : Q.degree = (m : WithBot ℕ))
    (hn : 0 < n) (hm : 0 < m) (ξ : TauCeti.puiseuxField k) :
    Polynomial.aeval ξ P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0 ↔
      let e : ℕ := n / Nat.gcd n m
      let q : ℕ := m / Nat.gcd n m
      have he : 0 < e :=
        Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) (Nat.gcd_pos_of_pos_left m hn)
      ∃ (c : k) (w : (PowerSeries k)ˣ),
        c ^ n + Q.leadingCoeff = 0 ∧
          PowerSeries.constantCoeff (w : PowerSeries k) = c ∧
          Polynomial.aeval ξ P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0 ∧
          ξ =
            single k (-(q : ℚ) / (e : ℚ)) 1 *
              levelEmbedding k ⟨e, he⟩ (HahnSeries.ofPowerSeries ℤ k (w : PowerSeries k)) := by
  refine ⟨fun hξ ↦ ?_, ?_⟩
  · obtain ⟨w, ⟨hc_root, hξ_eq⟩, -⟩ :=
      existsUnique_puiseuxUnit_of_isRoot hP hPn hQm hn hm hξ
    exact ⟨PowerSeries.constantCoeff (w : PowerSeries k), w, hc_root, rfl, hξ, hξ_eq⟩
  · rintro ⟨_, _, _, _, hξ, _⟩
    exact hξ

/-- Specialization of `exists_fin_roots_airyCharPoly` to any generalized Airy operator
$L = P(\partial) + Q(x)$ of type $(n, m)$ (`IsGeneralizedAiryOfType`) with $n > 0$
(note $m > 0$ holds automatically since $Q(0) = 0$ and $\deg Q = m$). -/
theorem exists_fin_roots_of_isGeneralizedAiryOfType {L : DiffOp k} {n m : ℕ}
    (hL : IsGeneralizedAiryOfType L n m) (hn : 0 < n) :
    let e : ℕ := n / Nat.gcd n m
    let q : ℕ := m / Nat.gcd n m
    have he : 0 < e :=
      Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n m)) (Nat.gcd_pos_of_pos_left m hn)
    ∃ P Q : k[X],
      P.Monic ∧ P.degree = (n : WithBot ℕ) ∧ Q.degree = (m : WithBot ℕ) ∧
        Q.eval 0 = 0 ∧ L = airyOp P Q ∧
        ∃ (c : Fin n → k) (w : Fin n → (PowerSeries k)ˣ),
          Function.Injective c ∧
            (∀ i : Fin n, c i ^ n + Q.leadingCoeff = 0) ∧
            (∀ i : Fin n, PowerSeries.constantCoeff (w i : PowerSeries k) = c i) ∧
            let η : Fin n → TauCeti.puiseuxField k := fun i ↦
              single k (-(q : ℚ) / (e : ℚ)) 1 *
                levelEmbedding k ⟨e, he⟩
                  (HahnSeries.ofPowerSeries ℤ k (w i : PowerSeries k))
            Function.Injective η ∧
              (∀ i : Fin n, η i ∈ (levelEmbedding k ⟨e, he⟩).range) ∧
              (∀ ξ : TauCeti.puiseuxField k,
                Polynomial.aeval ξ P + toPuiseuxInf k (algebraMap k[X] (RatFunc k) Q) = 0 ↔
                  ∃ i : Fin n, ξ = η i) := by
  intro e q he
  have hm : 0 < m := Nat.pos_of_ne_zero hL.ne_zero_right
  obtain ⟨P, Q, hP, hPn, hQm, hQ0, hLeq⟩ := hL
  obtain ⟨c, w, hc_inj, hc_root, hw_const, hη_inj, hη_range, hall⟩ :=
    exists_fin_roots_airyCharPoly hP hPn hQm hn hm
  exact ⟨P, Q, hP, hPn, hQm, hQ0, hLeq, c, w, hc_inj, hc_root, hw_const, hη_inj, hη_range, hall⟩

end AlgClosedClassification

end ReciprocalHensel

end Papers.arxiv_2607_00359
