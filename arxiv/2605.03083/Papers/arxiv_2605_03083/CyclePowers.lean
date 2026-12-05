module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob A White, "Cyclic Sieving Phenomenon
   for Independent sets of graphs", arXiv:2605.03083 (v1), https://arxiv.org/abs/2605.03083.
   Original paper copyright (c) 2026 Jacob A White, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2605_03083.GeneratingFunctions
public import Papers.arxiv_2605_03083.QuotientGraph

import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Cyclic Sieving Phenomenon for Powers of Cycle Graphs, Benchmark Orbits, and Reflection Action

This module establishes the main cyclic sieving theorems for $k$-independent sets of distance
powers of cycle graphs $C_n^r$, together with the path-power enumerative corollary, the $n = 12$
benchmark orbit and polynomial congruence analysis, and the dihedral reflection counterexample,
proved under standard Lean axioms:

1. **Path-power enumerative corollary**: evaluates the closed generating polynomial for
   $P_n^r$ at $q = 1$ to prove $|\mathcal{I}_k(P_n^r)| = \binom{n - rk + r}{k}$ when $0 < k$ and
   $(r + 1) k \le n$ (as well as the general formula $\binom{n + r - rk}{k}$ for all $0 < k$).
2. **$q$-integer factorizations and root-of-unity evaluations of $i_{k,r,n}(q)$**: proves the
   absorption identity $i_{k,r,n}(X) [k]_X = [n]_X \binom{n - rk - 1}{k - 1}_X$, the cleared
   $q$-integer product identity matching the factorization of $i_{k,r,n}(q)$, positivity and
   nonvanishing of the reduced denominator $n / d - r (k / d)$ whenever $r k < n$, $d \mid n$, and
   $d \mid k$, and the exact evaluation of `cyclePowerCSPPoly n r k` at every primitive $d$-th
   root of unity $\omega \in \mathbb{C}$.
3. **Cyclic sieving theorems for $C_n^r$**: proves that
   $(\mathcal{I}_k(C_n^r), \mathrm{Multiplicative}(\mathbb{Z}/n\mathbb{Z}), i_{k,r,n}(q))$
   exhibits the cyclic sieving phenomenon for $0 < k$ and $(r + 1) k \le n$ (and for $k = 0$ with
   $i_{0,r,n}(q) = 1$), proves unconditionally for all $r, k \in \mathbb{N}$ that the shifted
   vertex-sum generating polynomial $i_k(C_n^r, q)$ is a cyclic sieving polynomial for
   $\mathcal{I}_k(C_n^r)$, and derives the explicit root-of-unity fixed-point formula whenever
   $(k + 1) r \le n$ with positive reduced denominator.
4. **Benchmark orbits and polynomial congruence on $C_{12}^2$ ($k = 3$)**: verifies that
   $\{0, 3, 6\}$, $\{0, 4, 7\}$, $\{0, 5, 8\}$, and $\{0, 4, 8\}$ are $3$-independent sets of
   $C_{12}^2$ with cyclic rotation orbits of sizes $12, 12, 12$, and $4$, proves the exact
   factorization of $i_{3,2,12}(X)$, proves its congruence to
   $3 [12]_X + (1 + X^3 + X^6 + X^9)$ modulo $X^{12} - 1$, and refutes divisibility modulo
   $X^{12}$.
5. **Dihedral reflection non-CSP witness on $C_4^1$**: defines the order-$2$ reflection group
   `DihedralReflTwo` acting on `Fin n` by vertex reversal `Fin.rev` ($v \mapsto n - 1 - v$),
   proves that it is finite cyclic, acts by graph automorphisms on $C_n^r$, and acts freely on
   `Fin n` for every even $n$, and shows that
   $(\mathcal{I}_2(C_4^1), \mathrm{DihedralReflTwo}, i_{2,1,4}(q))$ does not exhibit the cyclic
   sieving phenomenon.

## Main declarations

* **Path-power counting**:
  `Papers.arxiv_2605_03083.card_indepSetFinset_pathGraph_graphPower_of_pos`,
  `Papers.arxiv_2605_03083.card_indepSetFinset_pathGraph_graphPower`,
  `Papers.arxiv_2605_03083.natCard_indepSetSet_pathGraph_graphPower`.
* **Factorization and root-of-unity evaluation of `cyclePowerCSPPoly`**:
  `Papers.arxiv_2605_03083.cyclePowerCSPPoly_zero`,
  `Papers.arxiv_2605_03083.cyclePowerCSPPoly_mul_polyQInt`,
  `Papers.arxiv_2605_03083.cyclePowerCSPPoly_mul_prod_polyQInt`,
  `Papers.arxiv_2605_03083.tendsto_qInt_factor_ratio`,
  `Papers.arxiv_2605_03083.sub_mul_div_pos_of_lt`,
  `Papers.arxiv_2605_03083.cast_div_sub_mul_div`,
  `Papers.arxiv_2605_03083.cast_div_sub_mul_div_ne_zero`,
  `Papers.arxiv_2605_03083.eval_cyclePowerCSPPoly_primitiveRoot_of_lt`,
  `Papers.arxiv_2605_03083.eval_cyclePowerCSPPoly_primitiveRoot`.
* **Cycle-power CSP theorems**:
  `Papers.arxiv_2605_03083.exhibitsCSP_cycleGraph_graphPower_zero`,
  `Papers.arxiv_2605_03083.exhibitsCSP_cycleGraph_graphPower`,
  `Papers.arxiv_2605_03083.exhibitsCSP_cycleGraph_graphPower_of_mul_le`,
  `Papers.arxiv_2605_03083.exhibitsCSP_indepGenPoly_cycleGraph_graphPower`,
  `Papers.arxiv_2605_03083.eval_indepGenPoly_cycleGraph_graphPower_primitiveRoot`.
* **Benchmark analysis for $n = 12, r = 2, k = 3$**:
  `Papers.arxiv_2605_03083.mem_indepSetSet_cycleTwelveSquare_036`,
  `Papers.arxiv_2605_03083.mem_indepSetSet_cycleTwelveSquare_047`,
  `Papers.arxiv_2605_03083.mem_indepSetSet_cycleTwelveSquare_058`,
  `Papers.arxiv_2605_03083.mem_indepSetSet_cycleTwelveSquare_048`,
  `Papers.arxiv_2605_03083.natCard_orbit_cycleTwelveSquare_036`,
  `Papers.arxiv_2605_03083.natCard_orbit_cycleTwelveSquare_047`,
  `Papers.arxiv_2605_03083.natCard_orbit_cycleTwelveSquare_058`,
  `Papers.arxiv_2605_03083.natCard_orbit_cycleTwelveSquare_048`,
  `Papers.arxiv_2605_03083.cyclePowerCSPPoly_twelve_two_three`,
  `Papers.arxiv_2605_03083.cyclePowerCSPPoly_twelve_two_three_sub_eq`,
  `Papers.arxiv_2605_03083.sub_one_dvd_cyclePowerCSPPoly_twelve_two_three`,
  `Papers.arxiv_2605_03083.not_pow_twelve_dvd_cyclePowerCSPPoly_twelve_two_three`.
* **Dihedral reflection non-CSP witness**:
  `Papers.arxiv_2605_03083.DihedralReflTwo`,
  `Papers.arxiv_2605_03083.DihedralReflTwo.refl`,
  `Papers.arxiv_2605_03083.isCancelSMul_dihedralReflTwo_of_even`,
  `Papers.arxiv_2605_03083.instIsCancelSMulDihedralReflTwoFinFour`,
  `Papers.arxiv_2605_03083.instIsIsometricActionDihedralReflTwoCycleGraphPower`,
  `Papers.arxiv_2605_03083.not_exhibitsCSP_cycleGraph_four_dihedralReflTwo`.

## Source correspondence

Corresponds to `arxiv.tex` (`arXiv:2605.03083v1`):

* Abstract, line 70 & Section 2, line 422 (`\label{prop:closed}` part 1 at $q = 1$, closed formula
  for $|\mathcal{I}_k(P_n^r)|$): `card_indepSetFinset_pathGraph_graphPower_of_pos`,
  `card_indepSetFinset_pathGraph_graphPower`, `natCard_indepSetSet_pathGraph_graphPower`.
* Section 1, lines 98–104 (Theorem 1):
  `exhibitsCSP_cycleGraph_graphPower`, `exhibitsCSP_cycleGraph_graphPower_zero`,
  `exhibitsCSP_cycleGraph_graphPower_of_mul_le`.
* Section 1, lines 361–365 (Example 2, $n = 12, r = 2, k = 3$):
  `mem_indepSetSet_cycleTwelveSquare_036`, `mem_indepSetSet_cycleTwelveSquare_047`,
  `mem_indepSetSet_cycleTwelveSquare_058`, `mem_indepSetSet_cycleTwelveSquare_048`,
  `natCard_orbit_cycleTwelveSquare_036`, `natCard_orbit_cycleTwelveSquare_047`,
  `natCard_orbit_cycleTwelveSquare_058`, `natCard_orbit_cycleTwelveSquare_048`,
  `cyclePowerCSPPoly_twelve_two_three`, `cyclePowerCSPPoly_twelve_two_three_sub_eq`,
  `sub_one_dvd_cyclePowerCSPPoly_twelve_two_three`,
  `not_pow_twelve_dvd_cyclePowerCSPPoly_twelve_two_three`.
* Section 2, lines 498–526 (Theorem 7 and factorization `\eqref{eq:factor}`):
  `cyclePowerCSPPoly_mul_polyQInt`, `cyclePowerCSPPoly_mul_prod_polyQInt`,
  `tendsto_qInt_factor_ratio`, `sub_mul_div_pos_of_lt`, `cast_div_sub_mul_div`,
  `cast_div_sub_mul_div_ne_zero`, `eval_cyclePowerCSPPoly_primitiveRoot_of_lt`,
  `eval_cyclePowerCSPPoly_primitiveRoot`, `exhibitsCSP_indepGenPoly_cycleGraph_graphPower`,
  `eval_indepGenPoly_cycleGraph_graphPower_primitiveRoot`.
* Section 5, lines 862–864 (free reflection actions of $\mathbb{Z}/2\mathbb{Z}$ on $C_n^r$ failing
  the CSP with $i_{k,r,n}(q)$): `DihedralReflTwo`, `isCancelSMul_dihedralReflTwo_of_even`,
  `instIsCancelSMulDihedralReflTwoFinFour`, `instIsIsometricActionDihedralReflTwoCycleGraphPower`,
  `not_exhibitsCSP_cycleGraph_four_dihedralReflTwo`.

## Formalization Notes

* In `arxiv.tex` (`arXiv:2605.03083v1`), Section 1, Example 2,
  line 364, the congruence
  $\frac{[12]}{[6]}\binom{6}{3}_q \simeq 3[12] + 1 + q^3 + q^6 + q^9 \pmod{q^{12}}$ prints the
  modulus as $q^{12}$ in place of the standard cyclic-sieving modulus $q^{12} - 1$. In fact,
  $i_{3,2,12}(q) - (3[12]_q + 1 + q^3 + q^6 + q^9) = (q^{12} - 1)(3 + 2q + q^2 + q^3)$, which has
  constant term $-3 \neq 0$ and is therefore divisible by $q^{12} - 1$
  (`sub_one_dvd_cyclePowerCSPPoly_twelve_two_three`) rather than by $q^{12}$
  (`not_pow_twelve_dvd_cyclePowerCSPPoly_twelve_two_three`).
-/

public section

namespace Papers.arxiv_2605_03083

/-! ### 1. Path-Power Enumerative Corollary -/

/-- Closed formula for the number of $k$-independent sets of
`(SimpleGraph.pathGraph n).graphPower r` for any positive `k`:
$|\mathcal{I}_k(P_n^r)| = \binom{n + r - rk}{k}$. -/
theorem card_indepSetFinset_pathGraph_graphPower_of_pos {n r k : ℕ} (hk : 0 < k) :
    (((SimpleGraph.pathGraph n).graphPower r).indepSetFinset k).card =
      Nat.choose (n + r - r * k) k := by
  have h := congrArg (Polynomial.eval (1 : ℂ))
    (indepGenPoly_pathGraph_graphPower_of_pos (n := n) (r := r) hk)
  rw [eval_one_indepGenPoly, QAnalogue.polyQBinom_eval_one] at h
  exact Nat.cast_inj.mp h

/-- Closed formula for the number of $k$-independent sets of
`(SimpleGraph.pathGraph n).graphPower r` when $0 < k$ and $(r + 1) k \le n$:
$|\mathcal{I}_k(P_n^r)| = \binom{n - rk + r}{k}$. -/
theorem card_indepSetFinset_pathGraph_graphPower {n r k : ℕ} (hk : 0 < k)
    (hkn : (r + 1) * k ≤ n) :
    (((SimpleGraph.pathGraph n).graphPower r).indepSetFinset k).card =
      Nat.choose (n - r * k + r) k := by
  have h := congrArg (Polynomial.eval (1 : ℂ)) (indepGenPoly_pathGraph_graphPower hk hkn)
  rw [eval_one_indepGenPoly, QAnalogue.polyQBinom_eval_one] at h
  exact Nat.cast_inj.mp h

/-- `Nat.card` form of the closed formula for $|\mathcal{I}_k(P_n^r)|$ when $0 < k$ and
$(r + 1) k \le n$. -/
theorem natCard_indepSetSet_pathGraph_graphPower {n r k : ℕ} (hk : 0 < k)
    (hkn : (r + 1) * k ≤ n) :
    Nat.card ↥(((SimpleGraph.pathGraph n).graphPower r).indepSetSet k) =
      Nat.choose (n - r * k + r) k := by
  rw [natCard_indepSetSet_eq_card_indepSetFinset]
  exact card_indepSetFinset_pathGraph_graphPower hk hkn

/-! ### 2. Factorization Identities and Root-of-Unity Evaluation of `cyclePowerCSPPoly` -/

/-- At $k = 0$ and `[NeZero n]`, the cycle-power polynomial `cyclePowerCSPPoly n r 0` equals
`1`. -/
@[simp]
theorem cyclePowerCSPPoly_zero (n r : ℕ) [NeZero n] :
    cyclePowerCSPPoly n r 0 = 1 := by
  have hn : 0 < n := NeZero.pos n
  have hne : QAnalogue.polyQInt ℂ n ≠ 0 := (QAnalogue.monic_polyQInt ℂ hn).ne_zero
  have hmul := mul_cyclePowerCSPPoly_eq (n := n) (r := r) (k := 0) (by simpa using hn)
  simp only [mul_zero, Nat.sub_zero, QAnalogue.polyQBinom_zero_right, mul_one] at hmul
  exact mul_left_cancel₀ hne (hmul.trans (mul_one _).symm)

private lemma cyclePowerCSPPoly_eq_zero_of_lt {n r k : ℕ} (hrk : r * k < n)
    (h : n < (r + 1) * k) :
    cyclePowerCSPPoly n r k = 0 := by
  have hm : 0 < n - r * k := Nat.sub_pos_of_lt hrk
  have hne : QAnalogue.polyQInt ℂ (n - r * k) ≠ 0 := (QAnalogue.monic_polyQInt ℂ hm).ne_zero
  have hlt : n - r * k < k := by
    have hmul : (r + 1) * k = r * k + k := by ring
    omega
  have hmul := mul_cyclePowerCSPPoly_eq hrk
  rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_eq_zero_of_lt _ hlt, mul_zero] at hmul
  exact mul_left_cancel₀ hne (hmul.trans (mul_zero _).symm)

/-- Polynomial absorption identity for `cyclePowerCSPPoly`: when $0 < k$ and $(r + 1) k \le n$,
$i_{k,r,n}(X) \cdot [k]_X = [n]_X \binom{n - rk - 1}{k - 1}_X$. -/
theorem cyclePowerCSPPoly_mul_polyQInt {n r k : ℕ} (hk : 0 < k) (hkn : (r + 1) * k ≤ n) :
    cyclePowerCSPPoly n r k * QAnalogue.polyQInt ℂ k =
      QAnalogue.polyQInt ℂ n * QAnalogue.polyQBinom ℂ (n - r * k - 1) (k - 1) := by
  have hrk : r * k < n := by nlinarith
  have hm : 0 < n - r * k := Nat.sub_pos_of_lt hrk
  have hne : QAnalogue.polyQInt ℂ (n - r * k) ≠ 0 := (QAnalogue.monic_polyQInt ℂ hm).ne_zero
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have habs :
      QAnalogue.polyQBinom ℂ (n - r * k) k * QAnalogue.polyQInt ℂ k =
        QAnalogue.polyQInt ℂ (n - r * k) *
          QAnalogue.polyQBinom ℂ (n - r * k - 1) (k - 1) := by
    rw [hd, hk', Nat.succ_sub_one, Nat.succ_sub_one, QAnalogue.polyQBinom_def,
      QAnalogue.polyQInt_def, QAnalogue.polyQInt_def, QAnalogue.polyQBinom_def]
    exact QAnalogue.qBinom_succ_mul_qInt (Polynomial.X : Polynomial ℂ) d k'
  apply mul_left_cancel₀ hne
  calc
    QAnalogue.polyQInt ℂ (n - r * k) * (cyclePowerCSPPoly n r k * QAnalogue.polyQInt ℂ k)
        = (QAnalogue.polyQInt ℂ (n - r * k) * cyclePowerCSPPoly n r k) *
            QAnalogue.polyQInt ℂ k := by ring
    _ = QAnalogue.polyQInt ℂ n *
          (QAnalogue.polyQBinom ℂ (n - r * k) k * QAnalogue.polyQInt ℂ k) := by
        rw [mul_cyclePowerCSPPoly_eq hrk]; ring
    _ = QAnalogue.polyQInt ℂ (n - r * k) *
          (QAnalogue.polyQInt ℂ n * QAnalogue.polyQBinom ℂ (n - r * k - 1) (k - 1)) := by
        rw [habs]; ring

private lemma polyQBinom_mul_prod_Icc {a b : ℕ} (hba : b ≤ a) :
    QAnalogue.polyQBinom ℂ a b * (∏ j ∈ Finset.Icc 1 b, QAnalogue.polyQInt ℂ j) =
      ∏ j ∈ Finset.Icc 1 b, QAnalogue.polyQInt ℂ (a - b + j) := by
  induction b generalizing a with
  | zero =>
    simp
  | succ b ih =>
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    have hb : b ≤ d := by omega
    have hIcc : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : b + 1 ∉ Finset.Icc 1 b := by simp
    have habs :
        QAnalogue.polyQBinom ℂ (d + 1) (b + 1) * QAnalogue.polyQInt ℂ (b + 1) =
          QAnalogue.polyQInt ℂ (d + 1) * QAnalogue.polyQBinom ℂ d b := by
      simp only [QAnalogue.polyQBinom_def, QAnalogue.polyQInt_def]
      exact QAnalogue.qBinom_succ_mul_qInt (Polynomial.X : Polynomial ℂ) d b
    have htop : d + 1 - (b + 1) + (b + 1) = d + 1 := by omega
    have hsub : d + 1 - (b + 1) = d - b := Nat.succ_sub_succ_eq_sub d b
    rw [hIcc, Finset.prod_insert hnot, Finset.prod_insert hnot, htop, hsub]
    calc
      QAnalogue.polyQBinom ℂ (d + 1) (b + 1) *
          (QAnalogue.polyQInt ℂ (b + 1) * ∏ j ∈ Finset.Icc 1 b, QAnalogue.polyQInt ℂ j)
          = (QAnalogue.polyQBinom ℂ (d + 1) (b + 1) * QAnalogue.polyQInt ℂ (b + 1)) *
              ∏ j ∈ Finset.Icc 1 b, QAnalogue.polyQInt ℂ j := by ring
      _ = QAnalogue.polyQInt ℂ (d + 1) *
            (QAnalogue.polyQBinom ℂ d b * ∏ j ∈ Finset.Icc 1 b, QAnalogue.polyQInt ℂ j) := by
          rw [habs]; ring
      _ = QAnalogue.polyQInt ℂ (d + 1) *
            ∏ j ∈ Finset.Icc 1 b, QAnalogue.polyQInt ℂ (d - b + j) := by
          rw [ih hb]

/-- Denominator-cleared $q$-integer product identity for `cyclePowerCSPPoly` when $0 < k$ and
$(r + 1) k \le n$:
$i_{k,r,n}(X) [k]_X \prod_{j = 1}^{k - 1} [j]_X = [n]_X \prod_{j = 1}^{k - 1} [n - rk - k + j]_X$.
-/
theorem cyclePowerCSPPoly_mul_prod_polyQInt {n r k : ℕ} (hk : 0 < k)
    (hkn : (r + 1) * k ≤ n) :
    cyclePowerCSPPoly n r k * QAnalogue.polyQInt ℂ k *
        (∏ j ∈ Finset.Icc 1 (k - 1), QAnalogue.polyQInt ℂ j) =
      QAnalogue.polyQInt ℂ n *
        ∏ j ∈ Finset.Icc 1 (k - 1), QAnalogue.polyQInt ℂ (n - r * k - k + j) := by
  have hk_le : k ≤ n - r * k := by
    have : r * k + k ≤ n := by nlinarith
    omega
  rw [cyclePowerCSPPoly_mul_polyQInt hk hkn, mul_assoc,
    polyQBinom_mul_prod_Icc (Nat.sub_le_sub_right hk_le 1)]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1
  omega

/-- Root-of-unity limit of each $q$-integer ratio $[n - rk - k + j]_q / [j]_q$ ($1 \le j$) when
$0 < d$, $d \mid n$, $d \mid k$, and $(r + 1) k \le n$. -/
theorem tendsto_qInt_factor_ratio {n d r k j : ℕ} {ω : ℂ}
    (hd : 0 < d) (hdn : d ∣ n) (hdk : d ∣ k) (hkn : (r + 1) * k ≤ n) (hj : 1 ≤ j)
    (hω : IsPrimitiveRoot ω d) :
    Filter.Tendsto
      (fun q : ℂ ↦ QAnalogue.qInt q (n - r * k - k + j) / QAnalogue.qInt q j)
      (nhdsWithin ω {ω}ᶜ)
      (nhds
        (if d ∣ j then
          (((n / d - r * (k / d) - k / d + j / d : ℕ) : ℂ) / ((j / d : ℕ) : ℂ))
        else 1)) := by
  obtain ⟨m, rfl⟩ := hdn
  obtain ⟨l, rfl⟩ := hdk
  have hml : (r + 1) * l ≤ m := by
    have hmul : d * ((r + 1) * l) ≤ d * m := by
      calc d * ((r + 1) * l) = (r + 1) * (d * l) := by ring
        _ ≤ d * m := hkn
    exact Nat.le_of_mul_le_mul_left hmul hd
  have hsub : d * m - r * (d * l) - d * l = d * (m - r * l - l) := by
    have h1 : r * (d * l) = d * (r * l) := by ring
    rw [h1, ← Nat.mul_sub, ← Nat.mul_sub]
  have hmod : d * (m - r * l - l) + j ≡ j [MOD d] := by
    rw [Nat.ModEq, Nat.mul_add_mod]
  have ha_pos : 0 < d * (m - r * l - l) + j := by omega
  have htend := tendsto_qInt_div_of_modeq hd dvd_rfl hω ha_pos hj hmod
  rw [hsub, Nat.mul_div_cancel_left m hd, Nat.mul_div_cancel_left l hd]
  have hlim :
      (if d ∣ d * (m - r * l - l) + j then
        (((d * (m - r * l - l) + j) / d : ℕ) : ℂ) / ((j / d : ℕ) : ℂ)
      else 1) =
      (if d ∣ j then
        (((m - r * l - l + j / d : ℕ) : ℂ) / ((j / d : ℕ) : ℂ))
      else 1) := by
    by_cases hdj : d ∣ j
    · have hda : d ∣ d * (m - r * l - l) + j := dvd_add (dvd_mul_right d _) hdj
      have hdiv : (d * (m - r * l - l) + j) / d = m - r * l - l + j / d := by
        obtain ⟨t, rfl⟩ := hdj
        rw [← Nat.mul_add, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hda h,
        ite_eq_left_iff.mpr fun h ↦ absurd hdj h, hdiv]
    · have hda : ¬ d ∣ d * (m - r * l - l) + j := fun h ↦
        hdj ((Nat.dvd_add_right (dvd_mul_right d _)).mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hda,
        ite_eq_right_iff.mpr fun h ↦ absurd h hdj]
  rwa [hlim] at htend

/-- Positivity of the reduced denominator $n / d - r (k / d)$ whenever $r k < n$, $d \mid n$, and
$d \mid k$. -/
theorem sub_mul_div_pos_of_lt {n d r k : ℕ} (hrk : r * k < n) (hdn : d ∣ n) (hdk : d ∣ k) :
    0 < n / d - r * (k / d) := by
  obtain ⟨m, rfl⟩ := hdn
  obtain ⟨l, rfl⟩ := hdk
  have hd : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    omega
  rw [Nat.mul_div_cancel_left m hd, Nat.mul_div_cancel_left l hd]
  have hrl : r * l < m := by
    have hlt : d * (r * l) < d * m := by
      calc d * (r * l) = r * (d * l) := by ring
        _ < d * m := hrk
    exact Nat.lt_of_mul_lt_mul_left hlt
  exact Nat.sub_pos_of_lt hrl

/-- Exact agreement of natural and complex subtraction in the reduced denominator
$n / d - r (k / d)$ whenever $r k < n$, $d \mid n$, and $d \mid k$. -/
theorem cast_div_sub_mul_div {n d r k : ℕ} (hrk : r * k < n) (hdn : d ∣ n) (hdk : d ∣ k) :
    ((n / d - r * (k / d) : ℕ) : ℂ) =
      ((n / d : ℕ) : ℂ) - (r : ℂ) * ((k / d : ℕ) : ℂ) := by
  have hpos := sub_mul_div_pos_of_lt hrk hdn hdk
  have hle : r * (k / d) ≤ n / d := by omega
  rw [Nat.cast_sub hle, Nat.cast_mul]

/-- Nonvanishing in `ℂ` of the reduced denominator $(n / d) - r (k / d)$ whenever $r k < n$,
$d \mid n$, and $d \mid k$. -/
theorem cast_div_sub_mul_div_ne_zero {n d r k : ℕ} (hrk : r * k < n)
    (hdn : d ∣ n) (hdk : d ∣ k) :
    ((n / d : ℕ) : ℂ) - (r : ℂ) * ((k / d : ℕ) : ℂ) ≠ 0 := by
  rw [← cast_div_sub_mul_div hrk hdn hdk]
  exact Nat.cast_ne_zero.mpr (sub_mul_div_pos_of_lt hrk hdn hdk).ne'

/-- Evaluation of `cyclePowerCSPPoly n r k` at a primitive $d$-th root of unity
$\omega \in \mathbb{C}$ whenever $0 < d$, $d \mid n$, and $r k < n$. -/
theorem eval_cyclePowerCSPPoly_primitiveRoot_of_lt {n d r k : ℕ} {ω : ℂ}
    (hd : 0 < d) (hdn : d ∣ n) (hrk : r * k < n) (hω : IsPrimitiveRoot ω d) :
    (cyclePowerCSPPoly n r k).eval ω =
      if d ∣ k then
        ((n / d : ℕ) : ℂ) / ((n / d - r * (k / d) : ℕ) : ℂ) *
          (Nat.choose (n / d - r * (k / d)) (k / d) : ℂ)
      else 0 := by
  by_cases hdk : d ∣ k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdk h]
    obtain ⟨m, rfl⟩ := hdn
    obtain ⟨l, rfl⟩ := hdk
    rw [Nat.mul_div_cancel_left m hd, Nat.mul_div_cancel_left l hd]
    have hrl : r * l < m := by
      have hlt : d * (r * l) < d * m := by
        calc d * (r * l) = r * (d * l) := by ring
          _ < d * m := hrk
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hsub : d * m - r * (d * l) = d * (m - r * l) := by
      have h1 : r * (d * l) = d * (r * l) := by ring
      rw [h1, ← Nat.mul_sub]
    have hmul := mul_cyclePowerCSPPoly_eq hrk
    rw [hsub] at hmul
    have hqd_ne : QAnalogue.polyQInt ℂ d ≠ 0 := (QAnalogue.monic_polyQInt ℂ hd).ne_zero
    have hfac : ∀ a : ℕ, QAnalogue.polyQInt ℂ (d * a) =
        QAnalogue.polyQInt ℂ d * QAnalogue.qInt ((Polynomial.X : Polynomial ℂ) ^ d) a := by
      intro a
      rw [QAnalogue.polyQInt_def, QAnalogue.polyQInt_def]
      exact QAnalogue.qInt_mul (Polynomial.X : Polynomial ℂ) d a
    have hcancel :
        QAnalogue.qInt ((Polynomial.X : Polynomial ℂ) ^ d) (m - r * l) *
            cyclePowerCSPPoly (d * m) r (d * l) =
          QAnalogue.qInt ((Polynomial.X : Polynomial ℂ) ^ d) m *
            QAnalogue.polyQBinom ℂ (d * (m - r * l)) (d * l) := by
      apply mul_left_cancel₀ hqd_ne
      calc
        QAnalogue.polyQInt ℂ d *
            (QAnalogue.qInt ((Polynomial.X : Polynomial ℂ) ^ d) (m - r * l) *
              cyclePowerCSPPoly (d * m) r (d * l))
            = QAnalogue.polyQInt ℂ (d * (m - r * l)) *
                cyclePowerCSPPoly (d * m) r (d * l) := by
              rw [hfac]; ring
        _ = QAnalogue.polyQInt ℂ (d * m) *
              QAnalogue.polyQBinom ℂ (d * (m - r * l)) (d * l) := hmul
        _ = QAnalogue.polyQInt ℂ d *
              (QAnalogue.qInt ((Polynomial.X : Polynomial ℂ) ^ d) m *
                QAnalogue.polyQBinom ℂ (d * (m - r * l)) (d * l)) := by
              rw [hfac]; ring
    have heval_qInt : ∀ a : ℕ,
        (QAnalogue.qInt ((Polynomial.X : Polynomial ℂ) ^ d) a).eval ω = (a : ℂ) := by
      intro a
      have hm_eval :=
        QAnalogue.map_qInt (Polynomial.evalRingHom ω)
          ((Polynomial.X : Polynomial ℂ) ^ d) a
      simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
        hω.pow_eq_one, QAnalogue.qInt_one_left] using hm_eval
    have heval := congrArg (Polynomial.eval ω) hcancel
    rw [Polynomial.eval_mul, Polynomial.eval_mul, heval_qInt, heval_qInt,
      eval_polyQBinom_primitiveRoot (d * l) hd (dvd_mul_right d _) hω,
      ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right d l) h,
      Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd] at heval
    have hden_ne : ((m - r * l : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt hrl).ne'
    rw [div_mul_eq_mul_div, eq_div_iff hden_ne, mul_comm]
    exact heval
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdk]
    have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hdk (hk0 ▸ dvd_zero d)
    by_cases hkn : (r + 1) * k ≤ n
    · have hd1 : 1 < d := by
        by_contra hle
        have hd_eq : d = 1 := by omega
        exact hdk (hd_eq ▸ one_dvd k)
      have hsub_ne : 1 - ω ≠ 0 := sub_ne_zero.mpr (hω.ne_one hd1).symm
      have hqn_zero : QAnalogue.qInt ω n = 0 := by
        have hmul_n := QAnalogue.one_sub_mul_qInt ω n
        rw [(hω.pow_eq_one_iff_dvd n).mpr hdn, sub_self] at hmul_n
        exact (mul_eq_zero.mp hmul_n).resolve_left hsub_ne
      have hqk_ne : QAnalogue.qInt ω k ≠ 0 := by
        intro hqk
        have hmul_k := QAnalogue.one_sub_mul_qInt ω k
        rw [hqk, mul_zero] at hmul_k
        exact hdk ((hω.pow_eq_one_iff_dvd k).mp (sub_eq_zero.mp hmul_k.symm).symm)
      have heval := congrArg (Polynomial.eval ω) (cyclePowerCSPPoly_mul_polyQInt hk hkn)
      rw [Polynomial.eval_mul, Polynomial.eval_mul, QAnalogue.eval_polyQInt,
        QAnalogue.eval_polyQInt, hqn_zero, zero_mul] at heval
      exact (mul_eq_zero.mp heval).resolve_right hqk_ne
    · rw [cyclePowerCSPPoly_eq_zero_of_lt hrk (Nat.lt_of_not_ge hkn), Polynomial.eval_zero]

/-- Evaluation of `cyclePowerCSPPoly n r k` at a primitive $d$-th root of unity
$\omega \in \mathbb{C}$ when $0 < d$, $d \mid n$, $0 < k$, and $(r + 1) k \le n$. -/
theorem eval_cyclePowerCSPPoly_primitiveRoot {n d r k : ℕ} {ω : ℂ}
    (hd : 0 < d) (hdn : d ∣ n) (hk : 0 < k) (hkn : (r + 1) * k ≤ n)
    (hω : IsPrimitiveRoot ω d) :
    (cyclePowerCSPPoly n r k).eval ω =
      if d ∣ k then
        ((n / d : ℕ) : ℂ) / ((n / d - r * (k / d) : ℕ) : ℂ) *
          (Nat.choose (n / d - r * (k / d)) (k / d) : ℂ)
      else 0 :=
  eval_cyclePowerCSPPoly_primitiveRoot_of_lt hd hdn (by nlinarith) hω

/-! ### 3. Cyclic Sieving Phenomenon for Powers of Cycle Graphs -/

private lemma natCard_fixedBy_indepSetSet_eq_zero_of_not_dvd {V Γ : Type*}
    [Group Γ] [MulAction Γ V] [IsCancelSMul Γ V] {G : SimpleGraph V} [G.IsIsometricAction Γ]
    {g : Γ} {k : ℕ} (hndvd : ¬ orderOf g ∣ k) :
    Nat.card (MulAction.fixedBy ↥(G.indepSetSet k) g) = 0 := by
  suffices IsEmpty (MulAction.fixedBy ↥(G.indepSetSet k) g) by simp
  refine ⟨fun ⟨S, hS⟩ ↦ ?_⟩
  let H : Subgroup Γ := Subgroup.zpowers g
  have hstab : H ≤ MulAction.stabilizer Γ S := Subgroup.zpowers_le.mpr hS
  have : IsInvariantPred H (fun v : V ↦ v ∈ S.1) :=
    ⟨fun h {_} hv ↦ by
      have hmem := (smul_mem_smul_indepSetSet_iff (h : Γ) S _).mpr hv
      rwa [hstab h.2] at hmem⟩
  let gH : H := ⟨g, Subgroup.mem_zpowers g⟩
  have hord : orderOf gH = orderOf g := Subgroup.orderOf_mk g (Subgroup.mem_zpowers g)
  have hdvd := orderOf_dvd_card_of_isCancelSMul (X := {v : V // v ∈ S.1}) gH
  rw [hord, Fintype.card_coe, S.2.card_eq] at hdvd
  exact hndvd hdvd

/-- At $k = 0$ and `[NeZero n]`, the empty independent set of
`(SimpleGraph.cycleGraph n).graphPower r` exhibits the cyclic sieving phenomenon with respect to
the constant polynomial `1`. -/
theorem exhibitsCSP_cycleGraph_graphPower_zero (n r : ℕ) [NeZero n] :
    ExhibitsCSP ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet 0)
      (Multiplicative (ZMod n)) 1 := by
  rw [exhibitsCSP_iff]
  intro g ω _
  let emptyIndep : ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet 0) :=
    ⟨∅, ⟨fun _ hx _ _ _ ↦ by simp at hx, Finset.card_empty⟩⟩
  have hunique : Unique (MulAction.fixedBy
      ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet 0) g) :=
    { default := ⟨emptyIndep, by
        apply Subtype.ext
        simp [emptyIndep]⟩
      uniq := fun ⟨S, _⟩ ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact Finset.card_eq_zero.mp S.2.card_eq }
  rw [Nat.card_unique, Nat.cast_one, Polynomial.eval_one]

/-- Main cycle-power cyclic sieving theorem: for a positive integer `n` (`[NeZero n]`),
nonnegative integer `r`, and positive integer `k` with `(r + 1) * k ≤ n`, the action of
`Multiplicative (ZMod n)` by cyclic rotation on the $k$-independent sets of
`(SimpleGraph.cycleGraph n).graphPower r` exhibits the cyclic sieving phenomenon with respect to
`cyclePowerCSPPoly n r k`. -/
theorem exhibitsCSP_cycleGraph_graphPower {n : ℕ} [NeZero n] {r k : ℕ}
    (hk : 0 < k) (hkn : (r + 1) * k ≤ n) :
    ExhibitsCSP ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet k)
      (Multiplicative (ZMod n)) (cyclePowerCSPPoly n r k) := by
  rw [exhibitsCSP_iff]
  intro g ω hω
  set d := orderOf g
  have hd : 0 < d := orderOf_pos g
  have hdn : d ∣ n := by
    simpa [Fintype.card_fin] using orderOf_dvd_card_of_isCancelSMul (X := Fin n) g
  rw [eval_cyclePowerCSPPoly_primitiveRoot hd hdn hk hkn hω]
  by_cases hdk : d ∣ k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdk h]
    have hd_le_k : d ≤ k := Nat.le_of_dvd hk hdk
    have hr_lt : r < n / d := by
      have hmul : (r + 1) * d ≤ n := (Nat.mul_le_mul_left (r + 1) hd_le_k).trans hkn
      have hdiv : r + 1 ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr hmul
      omega
    rw [natCard_fixedBy_cycleGraph_graphPower_eq r k g (fun _ ↦ hr_lt),
      ite_eq_left_iff.mpr fun h ↦ absurd hdk h,
      natCard_indepSetSet_eq_card_indepSetFinset]
    have hkd_pos : 0 < k / d := Nat.div_pos hd_le_k hd
    have hkdn : (r + 1) * (k / d) ≤ n / d := by
      apply (Nat.le_div_iff_mul_le hd).mpr
      calc (r + 1) * (k / d) * d = (r + 1) * (k / d * d) := by ring
        _ = (r + 1) * k := by rw [Nat.div_mul_cancel hdk]
        _ ≤ n := hkn
    have hmul_card := card_indepSetFinset_cycleGraph_graphPower_mul hkd_pos hkdn
    have hsub_pos : 0 < n / d - r * (k / d) :=
      sub_mul_div_pos_of_lt (by nlinarith) hdn hdk
    have hden_ne : ((n / d - r * (k / d) : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hsub_pos.ne'
    rw [div_mul_eq_mul_div, eq_div_iff hden_ne]
    exact_mod_cast hmul_card
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdk,
      natCard_fixedBy_indepSetSet_eq_zero_of_not_dvd hdk, Nat.cast_zero]

/-- Combined cycle-power cyclic sieving theorem for all `k : ℕ` (including $k = 0$) satisfying
`(r + 1) * k ≤ n`. -/
theorem exhibitsCSP_cycleGraph_graphPower_of_mul_le {n : ℕ} [NeZero n] {r k : ℕ}
    (hkn : (r + 1) * k ≤ n) :
    ExhibitsCSP ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet k)
      (Multiplicative (ZMod n)) (cyclePowerCSPPoly n r k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [cyclePowerCSPPoly_zero]
    exact exhibitsCSP_cycleGraph_graphPower_zero n r
  · exact exhibitsCSP_cycleGraph_graphPower (Nat.pos_of_ne_zero hk0) hkn

private lemma indepGenPoly_cycleGraph_graphPower_one_eq (n r : ℕ) :
    indepGenPoly ((SimpleGraph.cycleGraph n).graphPower r) r 1 = QAnalogue.polyQInt ℂ n := by
  rw [indepGenPoly_def, indepGenPolyOfFinset_def, QAnalogue.polyQInt_def, QAnalogue.qInt_def]
  have hset :
      ((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset 1 =
        Finset.univ.image (fun v : Fin n ↦ ({v} : Finset (Fin n))) := by
    ext A
    simp only [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff, Finset.mem_image,
      Finset.mem_univ, true_and, Finset.card_eq_one]
    exact ⟨fun ⟨_, v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨fun x hx y hy hxy ↦ by
      rw [← hv] at hx hy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      exact absurd (hx.trans hy.symm) hxy, ⟨v, hv.symm⟩⟩⟩
  rw [hset, Finset.sum_image (fun _ _ _ _ huv ↦ Finset.singleton_injective huv)]
  have hcongr :
      ∑ v : Fin n, (Polynomial.X : Polynomial ℂ) ^ (shiftedVertexSum r {v}).toNat =
        ∑ v : Fin n, (Polynomial.X : Polynomial ℂ) ^ v.val := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hs : shiftedVertexSum r ({v} : Finset (Fin n)) = (v.val : ℤ) := by
      simp [shiftedVertexSum_def]
    rw [hs, Int.toNat_natCast]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (Polynomial.X : Polynomial ℂ) ^ i) n]

private def botSingletonEquivIndepSetSetOne {V : Type*} (G : SimpleGraph V) :
    ↥((⊥ : SimpleGraph V).indepSetSet 1) ≃ ↥(G.indepSetSet 1) where
  toFun S := ⟨S.1, ⟨fun x hx y hy hxy ↦ by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp S.2.card_eq
    rw [hv] at hx hy
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
    exact absurd (hx.trans hy.symm) hxy, S.2.card_eq⟩⟩
  invFun S := ⟨S.1, ⟨fun _ _ _ _ _ h ↦ h, S.2.card_eq⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Generating-polynomial cyclic sieving theorem for powers of cycles: for every positive integer
`n` (`[NeZero n]`) and all `r, k : ℕ`, the action of `Multiplicative (ZMod n)` by cyclic rotation
on the $k$-independent sets of `(SimpleGraph.cycleGraph n).graphPower r` exhibits the cyclic
sieving phenomenon with respect to `indepGenPoly ((SimpleGraph.cycleGraph n).graphPower r) r k`. -/
theorem exhibitsCSP_indepGenPoly_cycleGraph_graphPower {n : ℕ} [NeZero n] (r k : ℕ) :
    ExhibitsCSP ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet k)
      (Multiplicative (ZMod n))
      (indepGenPoly ((SimpleGraph.cycleGraph n).graphPower r) r k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [indepGenPoly_cycleGraph_graphPower_zero]
    exact exhibitsCSP_cycleGraph_graphPower_zero n r
  rcases eq_or_ne k 1 with rfl | hk1
  · rw [indepGenPoly_cycleGraph_graphPower_one_eq]
    have hbinom : QAnalogue.polyQBinom ℂ n 1 = QAnalogue.polyQInt ℂ n := by
      rw [QAnalogue.polyQBinom_def, QAnalogue.qBinom_one_right, ← QAnalogue.polyQInt_def]
    rw [← hbinom]
    refine (exhibitsCSP_fin_bot n 1).congr
      (botSingletonEquivIndepSetSetOne ((SimpleGraph.cycleGraph n).graphPower r)) ?_
    intro g S
    rfl
  have hk2 : 2 ≤ k := by omega
  by_cases hkn : (r + 1) * k ≤ n
  · rw [indepGenPoly_cycleGraph_graphPower (by omega) hkn]
    exact exhibitsCSP_cycleGraph_graphPower (by omega) hkn
  · have hlt : n < (r + 1) * k := Nat.lt_of_not_ge hkn
    rw [indepGenPoly_cycleGraph_graphPower_eq_zero_of_lt hk2 hlt]
    have hemp_fin : ((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k = ∅ :=
      indepSetFinset_cycleGraph_graphPower_eq_empty_of_lt hk2 hlt
    have : IsEmpty ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet k) :=
      ⟨fun S ↦ by
        have hmem : S.1 ∈ ((SimpleGraph.cycleGraph n).graphPower r).indepSetFinset k :=
          SimpleGraph.mem_indepSetFinset_iff.mpr S.2
        rw [hemp_fin] at hmem
        exact Finset.notMem_empty S.1 hmem⟩
    exact exhibitsCSP_of_isEmpty _ _

/-- Explicit root-of-unity evaluation and fixed-point counting formula for
`indepGenPoly ((SimpleGraph.cycleGraph n).graphPower r) r k` whenever `[NeZero n]` and
`(k + 1) * r ≤ n`, together with positivity of the reduced denominator $n / d - r (k / d)$ when
$d \mid k$. -/
theorem eval_indepGenPoly_cycleGraph_graphPower_primitiveRoot {n : ℕ} [NeZero n] {r k : ℕ}
    (hkr : (k + 1) * r ≤ n) (g : Multiplicative (ZMod n)) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (orderOf g)) :
    (indepGenPoly ((SimpleGraph.cycleGraph n).graphPower r) r k).eval ω =
        (Nat.card (MulAction.fixedBy
          ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet k) g) : ℂ) ∧
      (Nat.card (MulAction.fixedBy
          ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet k) g) : ℂ) =
        (if orderOf g ∣ k then
          ((n / orderOf g : ℕ) : ℂ) /
              ((n / orderOf g - r * (k / orderOf g) : ℕ) : ℂ) *
            (Nat.choose (n / orderOf g - r * (k / orderOf g)) (k / orderOf g) : ℂ)
        else 0) ∧
      (orderOf g ∣ k → 0 < n / orderOf g - r * (k / orderOf g)) := by
  set d := orderOf g
  have hd : 0 < d := orderOf_pos g
  have hn : 0 < n := NeZero.pos n
  have hdn : d ∣ n := by
    simpa [Fintype.card_fin] using orderOf_dvd_card_of_isCancelSMul (X := Fin n) g
  have hcsp := (exhibitsCSP_indepGenPoly_cycleGraph_graphPower (n := n) r k).2.2.2 g ω hω
  have hpos_den : d ∣ k → 0 < n / d - r * (k / d) := by
    intro hdk
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa using Nat.div_pos (Nat.le_of_dvd hn hdn) hd
    · have hrk_lt : r * k < n := by
        have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        nlinarith
      exact sub_mul_div_pos_of_lt hrk_lt hdn hdk
  refine ⟨hcsp.symm, ?_, hpos_den⟩
  by_cases hdk : d ∣ k
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdk h]
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [hcsp, indepGenPoly_cycleGraph_graphPower_zero, Polynomial.eval_one]
      have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hd
      have hnd_ne : ((n / d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hnd_pos.ne'
      simp [div_self hnd_ne]
    rcases eq_or_ne k 1 with rfl | hk1
    · have hd1 : d = 1 := Nat.dvd_one.mp hdk
      rw [hcsp, indepGenPoly_cycleGraph_graphPower_one_eq]
      have hω1 : ω = 1 := by
        rw [hd1] at hω
        simpa using hω.pow_eq_one
      rw [hω1, QAnalogue.eval_polyQInt, QAnalogue.qInt_one_left, hd1, Nat.div_one, Nat.div_one,
        mul_one]
      have hnr_ne : ((n - r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.choose_one_right, div_mul_cancel₀ _ hnr_ne]
    have hk2 : 2 ≤ k := by omega
    by_cases hkn : (r + 1) * k ≤ n
    · rw [hcsp, indepGenPoly_cycleGraph_graphPower (by omega) hkn,
        eval_cyclePowerCSPPoly_primitiveRoot hd hdn (by omega) hkn hω,
        ite_eq_left_iff.mpr fun h ↦ absurd hdk h]
    · have hlt : n < (r + 1) * k := Nat.lt_of_not_ge hkn
      rw [hcsp, indepGenPoly_cycleGraph_graphPower_eq_zero_of_lt hk2 hlt, Polynomial.eval_zero]
      have hchoose_lt : n / d - r * (k / d) < k / d := by
        have hmul_lt : d * (n / d) < d * ((r + 1) * (k / d)) := by
          calc d * (n / d) = n := Nat.mul_div_cancel' hdn
            _ < (r + 1) * k := hlt
            _ = (r + 1) * (d * (k / d)) := by rw [Nat.mul_div_cancel' hdk]
            _ = d * ((r + 1) * (k / d)) := by ring
        have hnd_lt : n / d < (r + 1) * (k / d) := Nat.lt_of_mul_lt_mul_left hmul_lt
        have : (r + 1) * (k / d) = r * (k / d) + k / d := by ring
        omega
      rw [Nat.choose_eq_zero_of_lt hchoose_lt, Nat.cast_zero, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdk,
      natCard_fixedBy_indepSetSet_eq_zero_of_not_dvd hdk, Nat.cast_zero]

/-! ### 4. Benchmark Orbits and Polynomial Congruence on $C_{12}^2$ ($k = 3$) -/

/-- The subset `{0, 3, 6}` is a $3$-independent set of
`(SimpleGraph.cycleGraph 12).graphPower 2`. -/
theorem mem_indepSetSet_cycleTwelveSquare_036 :
    ({0, 3, 6} : Finset (Fin 12)) ∈
      ((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3 :=
  ((SimpleGraph.cycleGraph 12).graphPower 2).mem_indepSetFinset_iff.mp (by decide)

/-- The subset `{0, 4, 7}` is a $3$-independent set of
`(SimpleGraph.cycleGraph 12).graphPower 2`. -/
theorem mem_indepSetSet_cycleTwelveSquare_047 :
    ({0, 4, 7} : Finset (Fin 12)) ∈
      ((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3 :=
  ((SimpleGraph.cycleGraph 12).graphPower 2).mem_indepSetFinset_iff.mp (by decide)

/-- The subset `{0, 5, 8}` is a $3$-independent set of
`(SimpleGraph.cycleGraph 12).graphPower 2`. -/
theorem mem_indepSetSet_cycleTwelveSquare_058 :
    ({0, 5, 8} : Finset (Fin 12)) ∈
      ((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3 :=
  ((SimpleGraph.cycleGraph 12).graphPower 2).mem_indepSetFinset_iff.mp (by decide)

/-- The subset `{0, 4, 8}` is a $3$-independent set of
`(SimpleGraph.cycleGraph 12).graphPower 2`. -/
theorem mem_indepSetSet_cycleTwelveSquare_048 :
    ({0, 4, 8} : Finset (Fin 12)) ∈
      ((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3 :=
  ((SimpleGraph.cycleGraph 12).graphPower 2).mem_indepSetFinset_iff.mp (by decide)

private lemma natCard_orbit_mul_stabilizer_cyclePower {n r k : ℕ} [NeZero n]
    (S : ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet k)) :
    Nat.card (MulAction.orbit (Multiplicative (ZMod n)) S) *
        ((Finset.univ : Finset (Fin n)).filter
          (fun c : Fin n ↦ S.1.map (Equiv.addRight c).toEmbedding = S.1)).card = n := by
  have hprod := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
    (Multiplicative (ZMod n)) S)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Multiplicative (ZMod n)),
    Fintype.card_multiplicative, ZMod.card] at hprod
  let stabFin := (Finset.univ : Finset (Fin n)).filter
    fun c : Fin n ↦ S.1.map (Equiv.addRight c).toEmbedding = S.1
  let e : MulAction.stabilizer (Multiplicative (ZMod n)) S ≃ ↥stabFin :=
    { toFun := fun ⟨g, hg⟩ ↦
        ⟨⟨(Multiplicative.toAdd g).val, ZMod.val_lt (Multiplicative.toAdd g)⟩, by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hg' : (g • S).1 = S.1 := congrArg Subtype.val hg
          rw [val_smul_indepSetSet] at hg'
          let cg : Fin n := ⟨(Multiplicative.toAdd g).val, ZMod.val_lt (Multiplicative.toAdd g)⟩
          have hemb : (Equiv.addRight cg).toEmbedding = (MulAction.toPerm g).toEmbedding :=
            Function.Embedding.ext fun v ↦ (smul_fin_eq_add g v).symm
          rwa [hemb]⟩
      invFun := fun ⟨c, hc⟩ ↦
        ⟨Multiplicative.ofAdd (c.val : ZMod n), by
          rw [Finset.mem_filter] at hc
          have hval : ((c.val : ZMod n).val) = c.val := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt c.isLt]
          have hc_eq : (⟨(c.val : ZMod n).val, ZMod.val_lt _⟩ : Fin n) = c := Fin.ext hval
          apply Subtype.ext
          rw [val_smul_indepSetSet]
          have hemb :
              (MulAction.toPerm (Multiplicative.ofAdd (c.val : ZMod n))).toEmbedding =
              (Equiv.addRight c).toEmbedding :=
            Function.Embedding.ext fun v ↦ by
              change Multiplicative.ofAdd (c.val : ZMod n) • v = v + c
              rw [smul_fin_eq_add]
              change v + (⟨(c.val : ZMod n).val, ZMod.val_lt _⟩ : Fin n) = v + c
              rw [hc_eq]
          rw [hemb]
          exact hc.2⟩
      left_inv := fun ⟨g, _⟩ ↦ by
        apply Subtype.ext
        apply Multiplicative.toAdd.injective
        exact ZMod.natCast_zmod_val (Multiplicative.toAdd g)
      right_inv := fun ⟨c, _⟩ ↦ by
        apply Subtype.ext
        apply Fin.ext
        change (c.val : ZMod n).val = c.val
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt c.isLt] }
  have hstab :
      Nat.card (MulAction.stabilizer (Multiplicative (ZMod n)) S) = stabFin.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rwa [hstab] at hprod

private lemma natCard_orbit_cyclePower_of_card_stab {n r k d s : ℕ} [NeZero n]
    (S : ↥(((SimpleGraph.cycleGraph n).graphPower r).indepSetSet k)) (hs_pos : 0 < s)
    (hstab : ((Finset.univ : Finset (Fin n)).filter
      (fun c : Fin n ↦ S.1.map (Equiv.addRight c).toEmbedding = S.1)).card = s)
    (hprod_eq : d * s = n) :
    Nat.card (MulAction.orbit (Multiplicative (ZMod n)) S) = d := by
  have hmul := natCard_orbit_mul_stabilizer_cyclePower S
  rw [hstab] at hmul
  exact Nat.eq_of_mul_eq_mul_right hs_pos (hmul.trans hprod_eq.symm)

/-- The cyclic rotation orbit of `{0, 3, 6}` in
`↥(((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3)` has cardinality `12`. -/
theorem natCard_orbit_cycleTwelveSquare_036 :
    Nat.card (MulAction.orbit (Multiplicative (ZMod 12))
      (⟨{0, 3, 6}, mem_indepSetSet_cycleTwelveSquare_036⟩ :
        ↥(((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3))) = 12 :=
  natCard_orbit_cyclePower_of_card_stab _ one_pos (by decide) rfl

/-- The cyclic rotation orbit of `{0, 4, 7}` in
`↥(((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3)` has cardinality `12`. -/
theorem natCard_orbit_cycleTwelveSquare_047 :
    Nat.card (MulAction.orbit (Multiplicative (ZMod 12))
      (⟨{0, 4, 7}, mem_indepSetSet_cycleTwelveSquare_047⟩ :
        ↥(((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3))) = 12 :=
  natCard_orbit_cyclePower_of_card_stab _ one_pos (by decide) rfl

/-- The cyclic rotation orbit of `{0, 5, 8}` in
`↥(((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3)` has cardinality `12`. -/
theorem natCard_orbit_cycleTwelveSquare_058 :
    Nat.card (MulAction.orbit (Multiplicative (ZMod 12))
      (⟨{0, 5, 8}, mem_indepSetSet_cycleTwelveSquare_058⟩ :
        ↥(((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3))) = 12 :=
  natCard_orbit_cyclePower_of_card_stab _ one_pos (by decide) rfl

/-- The cyclic rotation orbit of `{0, 4, 8}` in
`↥(((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3)` has cardinality `4`. -/
theorem natCard_orbit_cycleTwelveSquare_048 :
    Nat.card (MulAction.orbit (Multiplicative (ZMod 12))
      (⟨{0, 4, 8}, mem_indepSetSet_cycleTwelveSquare_048⟩ :
        ↥(((SimpleGraph.cycleGraph 12).graphPower 2).indepSetSet 3))) = 4 :=
  natCard_orbit_cyclePower_of_card_stab _ (by decide : 0 < 3) (by decide) rfl

/-- Exact polynomial factorization of `cyclePowerCSPPoly 12 2 3`:
$\frac{[12]_X}{[6]_X} \binom{6}{3}_X =
(1 + X^6)(1 + X + 2X^2 + 3X^3 + 3X^4 + 3X^5 + 3X^6 + 2X^7 + X^8 + X^9)$. -/
theorem cyclePowerCSPPoly_twelve_two_three :
    cyclePowerCSPPoly 12 2 3 =
      (1 + Polynomial.X ^ 6) *
        (1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 3 * Polynomial.X ^ 3 +
          3 * Polynomial.X ^ 4 + 3 * Polynomial.X ^ 5 + 3 * Polynomial.X ^ 6 +
          2 * Polynomial.X ^ 7 + Polynomial.X ^ 8 + Polynomial.X ^ 9) := by
  rw [cyclePowerCSPPoly_eq_add (by decide) (by decide)]
  norm_num [Finset.sum_range_succ, QAnalogue.polyQBinom_def, QAnalogue.qBinom_succ_succ,
    QAnalogue.qBinom_self, QAnalogue.qBinom_one_right, QAnalogue.qBinom_zero_right,
    QAnalogue.qInt_succ, QAnalogue.qInt_zero]
  ring

/-- Exact quotient identity modulo $X^{12} - 1$ for `cyclePowerCSPPoly 12 2 3`:
$i_{3,2,12}(X) - (3 [12]_X + (1 + X^3 + X^6 + X^9)) = (X^{12} - 1)(3 + 2X + X^2 + X^3)$. -/
theorem cyclePowerCSPPoly_twelve_two_three_sub_eq :
    cyclePowerCSPPoly 12 2 3 -
        (3 * QAnalogue.polyQInt ℂ 12 +
          (1 + Polynomial.X ^ 3 + Polynomial.X ^ 6 + Polynomial.X ^ 9)) =
      (Polynomial.X ^ 12 - 1) *
        (3 + 2 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) := by
  rw [cyclePowerCSPPoly_twelve_two_three, QAnalogue.polyQInt_def]
  simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero]
  ring

/-- Polynomial congruence modulo $X^{12} - 1$ for `cyclePowerCSPPoly 12 2 3`:
$X^{12} - 1$ divides $i_{3,2,12}(X) - (3 [12]_X + (1 + X^3 + X^6 + X^9))$. -/
theorem sub_one_dvd_cyclePowerCSPPoly_twelve_two_three :
    Polynomial.X ^ 12 - 1 ∣
      cyclePowerCSPPoly 12 2 3 -
        (3 * QAnalogue.polyQInt ℂ 12 +
          (1 + Polynomial.X ^ 3 + Polynomial.X ^ 6 + Polynomial.X ^ 9)) :=
  ⟨3 + 2 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3,
    cyclePowerCSPPoly_twelve_two_three_sub_eq⟩

/-- Refutation of divisibility modulo $X^{12}$ for `cyclePowerCSPPoly 12 2 3`:
$X^{12}$ does not divide $i_{3,2,12}(X) - (3 [12]_X + (1 + X^3 + X^6 + X^9))$. -/
theorem not_pow_twelve_dvd_cyclePowerCSPPoly_twelve_two_three :
    ¬ (Polynomial.X ^ 12 ∣
        cyclePowerCSPPoly 12 2 3 -
          (3 * QAnalogue.polyQInt ℂ 12 +
            (1 + Polynomial.X ^ 3 + Polynomial.X ^ 6 + Polynomial.X ^ 9))) := by
  rintro ⟨p, hp⟩
  rw [cyclePowerCSPPoly_twelve_two_three_sub_eq] at hp
  have heval := congrArg (Polynomial.eval (0 : ℂ)) hp
  simp at heval

/-! ### 5. Dihedral Reflection Action and Non-CSP Witness on $C_4^1$ -/

/-- Dedicated wrapper group isomorphic to `Multiplicative (ZMod 2)` representing the order-$2$
dihedral reflection subgroup acting on `Fin n` by vertex reversal `Fin.rev`
($v \mapsto n - 1 - v$). -/
@[ext]
structure DihedralReflTwo where
  /-- Underlying group element in `Multiplicative (ZMod 2)`. -/
  toMultiplicative : Multiplicative (ZMod 2)
  deriving DecidableEq

/-- Canonical equivalence between `DihedralReflTwo` and `Multiplicative (ZMod 2)`. -/
def DihedralReflTwo.equivMultiplicativeZModTwo :
    DihedralReflTwo ≃ Multiplicative (ZMod 2) where
  toFun := DihedralReflTwo.toMultiplicative
  invFun := DihedralReflTwo.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `DihedralReflTwo.equivMultiplicativeZModTwo`. -/
@[simp, grind =]
lemma DihedralReflTwo.equivMultiplicativeZModTwo_apply (g : DihedralReflTwo) :
    DihedralReflTwo.equivMultiplicativeZModTwo g = g.toMultiplicative := by
  rfl

/-- Evaluation of `DihedralReflTwo.equivMultiplicativeZModTwo.symm`. -/
@[simp, grind =]
lemma DihedralReflTwo.equivMultiplicativeZModTwo_symm_apply (x : Multiplicative (ZMod 2)) :
    DihedralReflTwo.equivMultiplicativeZModTwo.symm x = ⟨x⟩ := by
  rfl

/-- `Fintype` structure on `DihedralReflTwo` transported from `Multiplicative (ZMod 2)`. -/
instance instFintypeDihedralReflTwo : Fintype DihedralReflTwo :=
  Fintype.ofEquiv (Multiplicative (ZMod 2)) DihedralReflTwo.equivMultiplicativeZModTwo.symm

/-- Group structure on `DihedralReflTwo` isomorphic to `Multiplicative (ZMod 2)`. -/
instance instGroupDihedralReflTwo : Group DihedralReflTwo where
  mul g h := ⟨g.toMultiplicative * h.toMultiplicative⟩
  one := ⟨1⟩
  inv g := ⟨g.toMultiplicative⁻¹⟩
  mul_assoc _ _ _ := DihedralReflTwo.ext (mul_assoc _ _ _)
  one_mul _ := DihedralReflTwo.ext (one_mul _)
  mul_one _ := DihedralReflTwo.ext (mul_one _)
  inv_mul_cancel _ := DihedralReflTwo.ext (inv_mul_cancel _)

/-- Underlying element of `(1 : DihedralReflTwo)`. -/
@[simp, grind =]
lemma DihedralReflTwo.toMultiplicative_one :
    (1 : DihedralReflTwo).toMultiplicative = 1 := by
  rfl

/-- Underlying element of `g * h` in `DihedralReflTwo`. -/
@[simp, grind =]
lemma DihedralReflTwo.toMultiplicative_mul (g h : DihedralReflTwo) :
    (g * h).toMultiplicative = g.toMultiplicative * h.toMultiplicative := by
  rfl

/-- Underlying element of `g⁻¹` in `DihedralReflTwo`. -/
@[simp, grind =]
lemma DihedralReflTwo.toMultiplicative_inv (g : DihedralReflTwo) :
    g⁻¹.toMultiplicative = g.toMultiplicative⁻¹ := by
  rfl

/-- Multiplicative isomorphism between `DihedralReflTwo` and `Multiplicative (ZMod 2)`. -/
def DihedralReflTwo.mulEquivMultiplicativeZModTwo :
    DihedralReflTwo ≃* Multiplicative (ZMod 2) :=
  { DihedralReflTwo.equivMultiplicativeZModTwo with
    map_mul' := fun _ _ ↦ rfl }

/-- `DihedralReflTwo` is a cyclic group. -/
instance instIsCyclicDihedralReflTwo : IsCyclic DihedralReflTwo :=
  DihedralReflTwo.mulEquivMultiplicativeZModTwo.isCyclic.mpr inferInstance

/-- The nontrivial order-$2$ reflection generator of `DihedralReflTwo`. -/
def DihedralReflTwo.refl : DihedralReflTwo :=
  ⟨Multiplicative.ofAdd 1⟩

/-- Definitional unfolding of `DihedralReflTwo.refl`. -/
lemma DihedralReflTwo.refl_def :
    DihedralReflTwo.refl = ⟨Multiplicative.ofAdd 1⟩ := by
  rfl

/-- Underlying element of `DihedralReflTwo.refl`. -/
@[simp, grind =]
lemma DihedralReflTwo.toMultiplicative_refl :
    DihedralReflTwo.refl.toMultiplicative = Multiplicative.ofAdd 1 := by
  rfl

/-- The reflection generator `DihedralReflTwo.refl` has order `2`. -/
theorem DihedralReflTwo.orderOf_refl :
    orderOf DihedralReflTwo.refl = 2 := by
  have hord :
      orderOf (DihedralReflTwo.mulEquivMultiplicativeZModTwo DihedralReflTwo.refl) =
        orderOf DihedralReflTwo.refl :=
    MulEquiv.orderOf_eq DihedralReflTwo.mulEquivMultiplicativeZModTwo DihedralReflTwo.refl
  rw [← hord]
  change orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2
  rw [orderOf_ofAdd_eq_addOrderOf, show (1 : ZMod 2) = ((1 : ℕ) : ZMod 2) by rfl,
    ZMod.addOrderOf_coe 1 (by decide)]
  decide

/-- Reflection scalar multiplication of `DihedralReflTwo` on `Fin n`, sending `v` to `Fin.rev v`
under the nontrivial generator and fixing `v` under `1`. -/
instance instSMulDihedralReflTwoFin (n : ℕ) : SMul DihedralReflTwo (Fin n) where
  smul g v := if Multiplicative.toAdd g.toMultiplicative = 0 then v else Fin.rev v

private lemma zmod_two_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
  decide

/-- Action of `DihedralReflTwo` on `Fin n` by vertex reversal `Fin.rev`. -/
instance instMulActionDihedralReflTwoFin (n : ℕ) : MulAction DihedralReflTwo (Fin n) where
  one_smul v := by
    change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then v else Fin.rev v) = v
    simp
  mul_smul g h v := by
    rcases g with ⟨g⟩
    rcases h with ⟨h⟩
    change (if Multiplicative.toAdd (g * h) = 0 then v else Fin.rev v) =
      if Multiplicative.toAdd g = 0 then
        (if Multiplicative.toAdd h = 0 then v else Fin.rev v)
      else
        Fin.rev (if Multiplicative.toAdd h = 0 then v else Fin.rev v)
    rw [toAdd_mul]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd g) with ha | ha <;>
      rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd h) with hb | hb
    · rw [ha, hb]; simp
    · rw [ha, hb]; simp [h10]
    · rw [ha, hb]; simp [h10]
    · rw [ha, hb, h11]; simp [h10, Fin.rev_rev]

/-- The reflection generator `DihedralReflTwo.refl` acts on `Fin n` as `Fin.rev`. -/
@[simp, grind =]
theorem DihedralReflTwo.refl_smul_fin {n : ℕ} (v : Fin n) :
    DihedralReflTwo.refl • v = Fin.rev v := by
  change (if (1 : ZMod 2) = 0 then v else Fin.rev v) = Fin.rev v
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [h10]

/-- On `Fin 4`, `DihedralReflTwo.refl` acts as the reflection `v ↦ 3 - v`. -/
theorem DihedralReflTwo.refl_smul_fin_four (v : Fin 4) :
    DihedralReflTwo.refl • v = 3 - v := by
  fin_cases v <;> decide

/-- Every element of `DihedralReflTwo` is either `1` or `DihedralReflTwo.refl`. -/
theorem DihedralReflTwo.eq_one_or_refl (g : DihedralReflTwo) :
    g = 1 ∨ g = DihedralReflTwo.refl := by
  rcases g with ⟨g⟩
  have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
  rw [hg]
  rcases zmod_two_eq_zero_or_one (Multiplicative.toAdd g) with ha | ha
  · rw [ha]; exact Or.inl rfl
  · rw [ha]; exact Or.inr rfl

/-- For every even `n`, the reflection action of `DihedralReflTwo` on `Fin n` is free. -/
theorem isCancelSMul_dihedralReflTwo_of_even {n : ℕ} (hn : Even n) :
    IsCancelSMul DihedralReflTwo (Fin n) :=
  isCancelSMul_of_smul_eq_self fun g v hgv ↦ by
    rcases DihedralReflTwo.eq_one_or_refl g with rfl | rfl
    · rfl
    · exfalso
      rw [DihedralReflTwo.refl_smul_fin] at hgv
      have hval := congrArg Fin.val hgv
      rw [Fin.val_rev] at hval
      rcases hn with ⟨m, rfl⟩
      have hv := v.isLt
      omega

/-- Free action instance of `DihedralReflTwo` on `Fin 4`. -/
instance instIsCancelSMulDihedralReflTwoFinFour :
    IsCancelSMul DihedralReflTwo (Fin 4) :=
  isCancelSMul_dihedralReflTwo_of_even ⟨2, rfl⟩

private lemma cycleDist_rev {n : ℕ} (u v : Fin n) :
    SimpleGraph.cycleDist n (Fin.rev u) (Fin.rev v) = SimpleGraph.cycleDist n u v := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Fin.elim0 u
  have : NeZero n := ⟨hn0⟩
  let l : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn0) one_pos⟩
  have hrev_eq : ∀ x : Fin n, Fin.rev x = l - x := by
    intro x
    apply Fin.ext
    have hle : x ≤ l := Fin.le_iff_val_le_val.mpr (Nat.le_pred_of_lt x.isLt)
    rw [Fin.val_rev, Fin.coe_sub_iff_le.mpr hle]
    have hx := x.isLt
    dsimp [l]
    omega
  have h1 : Fin.rev u - Fin.rev v = v - u := by
    rw [hrev_eq u, hrev_eq v]
    abel
  have h2 : Fin.rev v - Fin.rev u = u - v := by
    rw [hrev_eq u, hrev_eq v]
    abel
  rw [SimpleGraph.cycleDist_def, SimpleGraph.cycleDist_def, h1, h2, min_comm]

/-- Vertex reversal by `DihedralReflTwo` preserves adjacency in every distance power
`(SimpleGraph.cycleGraph n).graphPower r`. -/
instance instIsIsometricActionDihedralReflTwoCycleGraphPower (n r : ℕ) :
    ((SimpleGraph.cycleGraph n).graphPower r).IsIsometricAction DihedralReflTwo where
  adj_smul_iff g {u v} := by
    rcases DihedralReflTwo.eq_one_or_refl g with rfl | rfl
    · simp
    · simp only [DihedralReflTwo.refl_smul_fin, SimpleGraph.cycleGraph_graphPower_adj_iff,
        ne_eq, Fin.rev_inj, cycleDist_rev]

/-- Closed form $i_{2,1,4}(X) = 1 + X^2$ for $C_4^1$ at $k = 2$. -/
theorem cyclePowerCSPPoly_four_one_two :
    cyclePowerCSPPoly 4 1 2 = 1 + Polynomial.X ^ 2 := by
  rw [cyclePowerCSPPoly_eq_add (by decide) (by decide)]
  simp only [Finset.sum_range_one, zero_mul, pow_zero, QAnalogue.polyQBinom_def,
    QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self,
    QAnalogue.qBinom_zero_left_succ, one_mul, mul_zero, zero_add]
  ring

/-- No $2$-independent set of $C_4^1$ is fixed by the reflection `DihedralReflTwo.refl`
($v \mapsto 3 - v$), which swaps $\{0, 2\}$ and $\{1, 3\}$. -/
theorem natCard_fixedBy_cycleFour_dihedralReflTwo :
    Nat.card (MulAction.fixedBy
      ↥(((SimpleGraph.cycleGraph 4).graphPower 1).indepSetSet 2) DihedralReflTwo.refl) = 0 := by
  suffices IsEmpty (MulAction.fixedBy
      ↥(((SimpleGraph.cycleGraph 4).graphPower 1).indepSetSet 2) DihedralReflTwo.refl) by
    simp
  refine ⟨fun ⟨S, hS⟩ ↦ ?_⟩
  have hne_emp : S.1.Nonempty := Finset.card_pos.mp (by rw [S.2.card_eq]; decide)
  obtain ⟨v, hv⟩ := hne_emp
  have hσv : DihedralReflTwo.refl • v ∈ S.1 := by
    have hmem := (smul_mem_smul_indepSetSet_iff DihedralReflTwo.refl S v).mpr hv
    rwa [hS] at hmem
  have hne : v ≠ DihedralReflTwo.refl • v := by
    fin_cases v <;> decide
  have hadj : ((SimpleGraph.cycleGraph 4).graphPower 1).Adj v (DihedralReflTwo.refl • v) := by
    fin_cases v <;> decide
  exact S.2.isIndepSet hv hσv hne hadj

/-- Although `DihedralReflTwo` is finite cyclic, acts freely on `Fin 4`, and acts by graph
automorphisms on `(SimpleGraph.cycleGraph 4).graphPower 1` with $(1 + 1) \cdot 2 \le 4$, the
triple $(\mathcal{I}_2(C_4^1), \mathrm{DihedralReflTwo}, i_{2,1,4}(q))$ does not exhibit the
cyclic sieving phenomenon. -/
theorem not_exhibitsCSP_cycleGraph_four_dihedralReflTwo :
    ¬ ExhibitsCSP ↥(((SimpleGraph.cycleGraph 4).graphPower 1).indepSetSet 2)
        DihedralReflTwo (cyclePowerCSPPoly 4 1 2) := by
  intro hcsp
  have hprim2 : IsPrimitiveRoot (-1 : ℂ) 2 :=
    IsPrimitiveRoot.neg_one (0 : ℕ) two_ne_zero.symm
  have hprim : IsPrimitiveRoot (-1 : ℂ) (orderOf DihedralReflTwo.refl) := by
    rwa [DihedralReflTwo.orderOf_refl]
  have hfix := hcsp.2.2.2 DihedralReflTwo.refl (-1 : ℂ) hprim
  have heval := eval_cyclePowerCSPPoly_primitiveRoot
    (n := 4) (d := 2) (r := 1) (k := 2) (by decide) (by decide) (by decide) (by decide) hprim2
  rw [natCard_fixedBy_cycleFour_dihedralReflTwo, Nat.cast_zero, heval] at hfix
  norm_num at hfix

end Papers.arxiv_2605_03083
