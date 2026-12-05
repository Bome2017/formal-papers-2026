module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, Stefano Della Fiore, "New
   bounds for (weak) sequenceability in $\mathbb{Z}_k$", arXiv:2602.19989,
   https://arxiv.org/abs/2602.19989v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SubsetSequencing.Basic
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.ValMinAbs
public import Papers.arxiv_2602_19989.Structure

import PaperLib.Combinatorics.SubsetSequencing.Rectification
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith

/-!
# Formalization Notes for Costa and Della Fiore (arXiv:2602.19989)

Formal counterexamples and structural witnesses in Lean under standard Lean axioms documenting
statement discrepancies in `new.tex` (`arXiv:2602.19989v1`):

1. **Literal strict $t$-weak sequenceability main theorem**: Section 1 defines a $t$-weak
   sequencing by requiring that for every $i \ne j$ with $1 \le |i - j| \le t$, the partial sums
   $p_i$ and $p_j$ are nonzero and distinct (`Finset.IsStrictWeakSequenceable`). For any odd
   prime $p$, the set $A = \mathbb{Z}_p \setminus \{0\}$ has cardinality $p - 1 \ge 2$ and total
   sum $0$, so the final partial sum $p_{|A|}$ vanishes in every ordering of $A$, violating the
   literal condition even for $t = 1$. Choosing $p$ sufficiently large makes
   $1 \le \exp(c (\log p)^{1/4})$ for any $c > 0$. Under the intended proper-prefix convention
   (`Finset.IsWeakSequenceable`), where nonvanishing is imposed only on proper prefixes
   $1 \le i \le |A| - 1$, this obstruction does not arise.
2. **Ordering $P$ and $N$, and negative $\delta$ from the Structure Theorem**:
   - The ordering proposition omits the hypothesis
     $\delta \notin -N$. In $\mathbb{Z}_{100}$ with $P = \{1\}$, $N = \{-2, -3\}$, and
     $\delta = 2$, all stated hypotheses hold (including $P \neq \emptyset$ and
     $\delta \neq -\sum_{n \in N} n = 5$), yet every ordering $\overline{\mathbf{p}}, \delta,
     \mathbf{n}$ either repeats partial sum $1$ or hits proper prefix partial sum $0$.
   - The Structure Theorem only constrains $\delta$ to $(-k/4, k/4)$,
     whereas the ordering proposition requires $\delta > 0$. In $\mathbb{Z}_{100}$ with
     $P = \{1\}$, $N = \{-2\}$, and $\delta = -2$, all conditions of the Structure Theorem hold
     with $\delta \in (-k/4, 0)$, and the reversed-negated ordering $(1, -2, -2)$ is a
     partial-sum sequencing.
3. **Acceptability condition for the terminal block $\mathbf{t}_u$ (and adjacent permissibility)**:
   Section 2.3 defines an ordering $t_1, \dots, t_{|T_u|}$ of the last block $T_u$ to be acceptable
   if its *prefix* sums $t_1 + \dots + t_k$ ($1 \le k \le K$) avoid $-\mathrm{IS}(\mathbf{n}) \cup
   (\delta + \mathrm{IS}(\mathbf{p}))$, whereas $\mathbf{t}_u$ precedes $\mathbf{n}$ in
   $\overline{\mathbf{p}}, \mathbf{t}_1, \dots, \mathbf{t}_u, \mathbf{n}$ and therefore requires
   its *suffix* sums to avoid $-\mathrm{IS}(\mathbf{n}) \cup (\delta + \mathrm{IS}(\mathbf{p}))$
   (just as adjacent permissibility at $(T_{2j}, T_{2j+1})$ requires suffix-plus-prefix avoidance).
   In $\mathbb{Z}_{101}$ with $D_s = \{1, 2, 4, 8\}$, $T_u = \{1, 2\}$, $K = 2$, $\delta = 5$,
   and $\mathbf{n} = (-2, -10)$, the ordering $\mathbf{t}_u = (1, 2)$ satisfies the literal
   prefix condition yet produces boundary sum $2 + (-2) = 0$, whereas $\mathbf{t}'_u = (2, 1)$
   satisfies the suffix condition and has nonzero boundary sums.
4. **Small-prime lower bound in the Structure Theorem**: Section 2.1
   states the Structure Theorem for every nonempty $A \subseteq \mathbb{Z}_k \setminus \{0\}$
   without an explicit lower bound $p \ge p_0$ on the least prime divisor $p$ of $k$. For $k = 3$
   ($p = 3$) and $A = \{1\} \subseteq \mathbb{Z}_3 \setminus \{0\}$, the intervals
   $(0, 3 / (4 |P \cup N|))$ and $(-3 / (4 |P \cup N|), 0)$ contain no nonzero integers whenever
   $P \cup N \neq \emptyset$, so $P = N = \emptyset$, contradicting $P \cup N = \lambda \cdot A$
   when $s = 0$ and $P \cup N \neq \emptyset$ when $s > 0$.
5. **Zero-degree boundary in the symmetric Lovász Local Lemma**: Section 2.3
   states the symmetric Local Lemma hypothesis as $e P D \le 1$ rather than the Erdős–Lovász
   condition $e P (D + 1) \le 1$. For $D = 0$, $m = 1$, $P = 1$, and $E_1 = \Omega$ on a
   two-point uniform probability space, every event is mutually independent of all other events
   and $e P D = 0 \le 1$, whereas $\mathbb{P}(\overline{E_1}) = 0$.
6. **Missing $Y_j^\pm$-avoidance bounds in the One-Shot Lemma**:
   Section 2.3 assumes only that $\overline{\mathbf{p}}, \delta, \mathbf{n}$ is a $t$-weak
   sequencing without imposing the Proposition 2.3 initial-segment avoidance bounds on
   $(\mathbf{p}, \mathbf{n})$ against $Y_j^+$ and $Y_j^-$. In $\mathbb{Z}_{1000003}$ with
   $D_0 = \{1, 2, 4, 8\}$, $D_1 = \{16, 32, 64, 128\}$, $D_2 = \{256, 512, 1024, 2048\}$,
   $\delta = 4095$, $\mathbf{p} = (-1, -10, 9, -2, 100, -104)$, and $\mathbf{n} = (1000)$,
   $D_0 \cup D_2 \cup \{\delta\}$ is dissociated and $\overline{\mathbf{p}}, \delta, \mathbf{n}$
   is a full partial-sum sequencing, yet $-D_0 \subseteq \mathrm{IS}(\mathbf{p})$, so every
   size-$1$ prefix of $D_0$ fails head acceptability and the conditioned head support is empty.

## Main declarations

* `Papers.arxiv_2602_19989.literal_strict_weak_main_theorem_counterexample`: counterexample for
  every $c > 0$ to the literal strict $t$-weak sequenceability main theorem.
* `Papers.arxiv_2602_19989.weak_sequenceable_one_of_not_mem_zero`: $1$-weak sequenceability under
  the proper-prefix convention for any subset avoiding $0$.
* `Papers.arxiv_2602_19989.revConcatMid`: concatenation $\overline{\mathbf{p}}, \delta,
  \mathbf{n}$ of a reversed sequence, a central element, and a second sequence.
* `Papers.arxiv_2602_19989.literal_ordering_proposition_counterexample`,
  `Papers.arxiv_2602_19989.exists_ordering_proposition_counterexample`: counterexamples in
  $\mathbb{Z}_{100}$ to the literal ordering proposition when $\delta \in -N$.
* `Papers.arxiv_2602_19989.structure_negative_delta_witness`: witness in $\mathbb{Z}_{100}$
  with $\delta = -2 \in (-k/4, 0)$ satisfying the Structure Theorem conditions and admitting the
  reversed-negated sequencing $(1, -2, -2)$.
* `Papers.arxiv_2602_19989.initialSegmentSums`: initial segment sums $\mathrm{IS}(\mathbf{b})$
  of a finite sequence.
* `Papers.arxiv_2602_19989.literal_terminal_block_acceptability_counterexample`: counterexample
  in $\mathbb{Z}_{101}$ separating prefix acceptability from suffix acceptability on $\mathbf{t}_u$.
* `Papers.arxiv_2602_19989.literal_structure_small_modulus_counterexample`: counterexample in
  $\mathbb{Z}_3$ showing that the Structure Theorem requires a lower bound $p \ge p_0$.
* `Papers.arxiv_2602_19989.literal_symmetric_lll_zero_degree_counterexample`: counterexample at
  $D = 0, m = 1, P = 1$ to the literal $e P D \le 1$ symmetric Local Lemma condition.
* `Papers.arxiv_2602_19989.literal_oneshot_without_avoidance_counterexample`: counterexample in
  $\mathbb{Z}_{1000003}$ showing `\label{lem:oneshot}` requires $Y_j^\pm$-avoidance bounds on
  $(\mathbf{p}, \mathbf{n})$ for non-empty acceptability conditioning.

## Source correspondence

* Section 1 and `\label{thm:main2}` of `new.tex`
  (`arXiv:2602.19989v1`): `literal_strict_weak_main_theorem_counterexample`,
  `weak_sequenceable_one_of_not_mem_zero`.
* `\label{prop:structure}`, and Section 2.3 (line 320):
  `literal_ordering_proposition_counterexample`, `exists_ordering_proposition_counterexample`,
  `structure_negative_delta_witness`, `literal_structure_small_modulus_counterexample`.
* Section 2.3 (lines 322–323, 343), and `\label{lem:oneshot}` (lines 358–413):
  `literal_terminal_block_acceptability_counterexample`,
  `literal_symmetric_lll_zero_degree_counterexample`,
  `literal_oneshot_without_avoidance_counterexample`.

## Formalization Notes

All six items above are formalized with full proofs under standard Lean axioms in this module.
-/

public section

open scoped Finset Pointwise

namespace Papers.arxiv_2602_19989

open SubsetSequencing

/-! ### 1. Literal Strict t-Weak Sequenceability Main Theorem -/

/-- Counterexample to the literal strict `t`-weak sequenceability main theorem: for every
`c > 0`, there exist a prime `p` (with `2 ≤ p` and `p.minFac = p`), `t : ℕ`, and
`A : Finset (ZMod p)` not containing `0` such that
`(t : ℝ) ≤ Real.exp (c * (Real.log (p : ℝ)) ^ (1 / 4 : ℝ))`, yet `¬ A.IsStrictWeakSequenceable t`.
-/
theorem literal_strict_weak_main_theorem_counterexample (c : ℝ) (hc : 0 < c) :
    ∃ p : ℕ, Nat.Prime p ∧ 2 ≤ p ∧ p.minFac = p ∧
      ∃ t : ℕ, ∃ A : Finset (ZMod p),
        (0 : ZMod p) ∉ A ∧
          (t : ℝ) ≤ Real.exp (c * (Real.log (p : ℝ)) ^ (1 / 4 : ℝ)) ∧
          ¬ A.IsStrictWeakSequenceable t := by
  obtain ⟨p, hpN, hp⟩ :=
    Nat.exists_infinite_primes (max 3 (Nat.ceil (Real.exp ((1 / c) ^ 4)) + 1))
  have hp2 : 2 ≤ p := hp.two_le
  have hmin : p.minFac = p := hp.minFac_eq
  have hodd : Odd p := hp.odd_of_ne_two (by have : 3 ≤ p := le_trans (le_max_left _ _) hpN; omega)
  have : NeZero p := ⟨hp.ne_zero⟩
  let A : Finset (ZMod p) := Finset.univ.erase (0 : ZMod p)
  refine ⟨p, hp, hp2, hmin, 1, A, Finset.notMem_erase (0 : ZMod p) Finset.univ, ?_, ?_⟩
  · have hceil_le : Nat.ceil (Real.exp ((1 / c) ^ 4)) + 1 ≤ p :=
      le_trans (le_max_right _ _) hpN
    have hexp_le : Real.exp ((1 / c) ^ 4) ≤ (p : ℝ) := by
      have h1 : Real.exp ((1 / c) ^ 4) ≤ (Nat.ceil (Real.exp ((1 / c) ^ 4)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp ((1 / c) ^ 4)) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp ((1 / c) ^ 4)) ≤ p)
      exact h1.trans h2
    have hlog_ge : (1 / c) ^ 4 ≤ Real.log (p : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le
    have hinv_nonneg : 0 ≤ 1 / c := one_div_nonneg.mpr hc.le
    have hrpow_ge : 1 / c ≤ (Real.log (p : ℝ)) ^ (1 / 4 : ℝ) := by
      have hpow_le : (1 / c) ^ (4 : ℝ) ≤ Real.log (p : ℝ) := by simpa using hlog_ge
      have h1 : ((1 / c) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) ≤ (Real.log (p : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hpow_le (by norm_num)
      have h2 : ((1 / c) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 1 / c := by
        rw [← Real.rpow_mul hinv_nonneg]
        norm_num
      exact h2 ▸ h1
    have hmul_ge : 1 ≤ c * (Real.log (p : ℝ)) ^ (1 / 4 : ℝ) := by
      calc
        (1 : ℝ) = c * (1 / c) := by field_simp
        _ ≤ c * (Real.log (p : ℝ)) ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hrpow_ge hc.le
    calc
      ((1 : ℕ) : ℝ) = 1 := by norm_num
      _ ≤ Real.exp (c * (Real.log (p : ℝ)) ^ (1 / 4 : ℝ)) := Real.one_le_exp (by linarith)
  · exact ZMod.not_isStrictWeakSequenceable_one_erase_zero p hp hodd

/-- Under the proper-prefix weak sequencing convention (`Finset.IsWeakSequenceable`), every
subset `A : Finset (ZMod k)` avoiding `0` is `1`-weakly sequenceable. -/
theorem weak_sequenceable_one_of_not_mem_zero {k : ℕ} {A : Finset (ZMod k)}
    (h0 : (0 : ZMod k) ∉ A) : A.IsWeakSequenceable 1 :=
  Finset.isWeakSequenceable_of_le_one h0 (le_refl 1)

/-! ### 2. Ordering P and N, and Negative-delta Structural Decomposition -/

/-- Concatenation `rev p, δ, n` of the reversal of `p : Fin m → G`, a central element `δ : G`,
and `n : Fin r → G` into a sequence of length `m + 1 + r`. -/
@[expose] def revConcatMid {G : Type*} {m r : ℕ} (p : Fin m → G) (δ : G) (n : Fin r → G) :
    Fin (m + 1 + r) → G :=
  fun i ↦
    if h1 : i.1 < m then p ⟨m - 1 - i.1, by omega⟩
    else if h2 : i.1 = m then δ
    else n ⟨i.1 - (m + 1), by omega⟩

/-- Definitional unfolding of `revConcatMid`. -/
theorem revConcatMid_def {G : Type*} {m r : ℕ} (p : Fin m → G) (δ : G) (n : Fin r → G) :
    revConcatMid p δ n = fun i ↦
      if h1 : i.1 < m then p ⟨m - 1 - i.1, by omega⟩
      else if h2 : i.1 = m then δ
      else n ⟨i.1 - (m + 1), by omega⟩ :=
  rfl

@[simp, grind =]
theorem revConcatMid_apply {G : Type*} {m r : ℕ} (p : Fin m → G) (δ : G) (n : Fin r → G)
    (i : Fin (m + 1 + r)) :
    revConcatMid p δ n i =
      if h1 : i.1 < m then p ⟨m - 1 - i.1, by omega⟩
      else if h2 : i.1 = m then δ
      else n ⟨i.1 - (m + 1), by omega⟩ :=
  rfl

private lemma partialSum_fin_zero {G : Type*} [AddGroup G] {m : ℕ} (a : Fin m → G)
    (h0 : 0 < m) :
    partialSum a ⟨0, h0⟩ = a ⟨0, h0⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact partialSum_mk_zero a h0

private lemma partialSum_fin_succ {G : Type*} [AddGroup G] {m : ℕ} (a : Fin m → G)
    (k : ℕ) (hk : k + 1 < m) :
    partialSum a ⟨k + 1, hk⟩ = partialSum a ⟨k, by omega⟩ + a ⟨k + 1, hk⟩ := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact partialSum_mk_succ a hk

/-- Counterexample in `ZMod 100` to the literal ordering proposition when `δ ∈ -N`: with
`P = {1}`, `N = {-2, -3}`, and `δ = 2`, all stated hypotheses hold (including `P.Nonempty` and
`δ ≠ -∑ x ∈ N, x`), yet no orderings `p` of `P` and `n` of `N` make `revConcatMid p δ n` a
partial-sum sequencing. -/
theorem literal_ordering_proposition_counterexample :
    let P : Finset (ZMod 100) := {1}
    let N : Finset (ZMod 100) := {-2, -3}
    let δ : ZMod 100 := 2
    (0 : ZMod 100) ∉ P ∧ (0 : ZMod 100) ∉ N ∧
      (∀ x ∈ P, 0 < x.valMinAbs ∧
        (x.valMinAbs : ℝ) < (100 : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
      (∀ x ∈ N, -((100 : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (x.valMinAbs : ℝ) ∧
        x.valMinAbs < 0) ∧
      (0 < δ.valMinAbs ∧ (δ.valMinAbs : ℝ) < (100 : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
      P.Nonempty ∧ δ ≠ -∑ x ∈ N, x ∧
      ¬ ∃ (p : Fin #P → ZMod 100) (n : Fin #N → ZMod 100),
        P.IsOrdering p ∧ N.IsOrdering n ∧
          IsPartialSumSequencing (revConcatMid p δ n) := by
  intro P N δ
  have h0P : (0 : ZMod 100) ∉ P := by decide
  have h0N : (0 : ZMod 100) ∉ N := by decide
  have hcardUN : #(P ∪ N) = 3 := by decide
  have hP_bound : ∀ x ∈ P, 0 < x.valMinAbs ∧
      (x.valMinAbs : ℝ) < (100 : ℝ) / (4 * (#(P ∪ N) : ℝ)) := by
    intro x hx
    have hx1 : x = 1 := Finset.mem_singleton.mp hx
    subst hx1
    have hv : (1 : ZMod 100).valMinAbs = 1 := by decide
    rw [hv, hcardUN]
    norm_num
  have hN_bound : ∀ x ∈ N, -((100 : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (x.valMinAbs : ℝ) ∧
      x.valMinAbs < 0 := by
    intro x hx
    rw [hcardUN]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · have hv : (-2 : ZMod 100).valMinAbs = -2 := by decide
      rw [hv]
      norm_num
    · have hx3 : x = -3 := Finset.mem_singleton.mp hx'
      subst hx3
      have hv : (-3 : ZMod 100).valMinAbs = -3 := by decide
      rw [hv]
      norm_num
  have hδ_bound : 0 < δ.valMinAbs ∧
      (δ.valMinAbs : ℝ) < (100 : ℝ) / (4 * (#(P ∪ N) : ℝ)) := by
    have hv : δ.valMinAbs = 2 := by decide
    rw [hv, hcardUN]
    norm_num
  have hP_ne : P.Nonempty := ⟨1, Finset.mem_singleton_self 1⟩
  have hδ_sum : δ ≠ -∑ x ∈ N, x := by decide
  refine ⟨h0P, h0N, hP_bound, hN_bound, hδ_bound, hP_ne, hδ_sum, ?_⟩
  rintro ⟨p, n, hp_ord, hn_ord, hseq⟩
  have hcardP : #P = 1 := by decide
  have hcardN : #N = 2 := by decide
  let s := revConcatMid p δ n
  have hp0_mem : p ⟨0, by omega⟩ ∈ P := hp_ord.2 ⟨0, by omega⟩
  have hp0_eq : p ⟨0, by omega⟩ = 1 := Finset.mem_singleton.mp hp0_mem
  have hs0 : s ⟨0, by omega⟩ = 1 := by
    simp only [s, revConcatMid_apply]
    split_ifs
    · have hidx : (⟨#P - 1 - 0, by omega⟩ : Fin #P) = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hidx, hp0_eq]
    · omega
    · omega
  have hs1 : s ⟨1, by omega⟩ = 2 := by
    simp only [s, revConcatMid_apply]
    split_ifs
    · omega
    · rfl
    · omega
  have hs2 : s ⟨2, by omega⟩ = n ⟨0, by omega⟩ := by
    simp only [s, revConcatMid_apply]
    split_ifs
    · omega
    · omega
    · congr 1
  have hsum0 : partialSum s ⟨0, by omega⟩ = 1 := by
    rw [partialSum_fin_zero s (by omega), hs0]
  have hsum1 : partialSum s ⟨1, by omega⟩ = 3 := by
    rw [partialSum_fin_succ s 0 (by omega), hsum0, hs1]
    norm_num
  have hsum2 : partialSum s ⟨2, by omega⟩ = 3 + n ⟨0, by omega⟩ := by
    rw [partialSum_fin_succ s 1 (by omega), hsum1, hs2]
  have hn0_mem : n ⟨0, by omega⟩ ∈ N := hn_ord.2 ⟨0, by omega⟩
  rcases Finset.mem_insert.mp hn0_mem with hn0_eq | hn0_mem'
  · have hsum2_eq : partialSum s ⟨2, by omega⟩ = 1 := by
      rw [hsum2, hn0_eq]
      norm_num
    have hinj : (⟨0, by omega⟩ : Fin (#P + 1 + #N)) = ⟨2, by omega⟩ :=
      hseq.1 (hsum0.trans hsum2_eq.symm)
    have hval : (0 : ℕ) = 2 := Fin.ext_iff.mp hinj
    omega
  · have hn0_eq : n ⟨0, by omega⟩ = -3 := Finset.mem_singleton.mp hn0_mem'
    have hsum2_eq : partialSum s ⟨2, by omega⟩ = 0 := by
      rw [hsum2, hn0_eq]
      norm_num
    exact hseq.2 ⟨2, by omega⟩ (by simp [hcardP, hcardN]) hsum2_eq

/-- Existential formulation of `literal_ordering_proposition_counterexample` over cyclic groups
`ZMod k`. -/
theorem exists_ordering_proposition_counterexample :
    ∃ (k : ℕ) (P N : Finset (ZMod k)) (δ : ZMod k),
      (0 : ZMod k) ∉ P ∧ (0 : ZMod k) ∉ N ∧
        (∀ x ∈ P, 0 < x.valMinAbs ∧
          (x.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
        (∀ x ∈ N, -((k : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (x.valMinAbs : ℝ) ∧
          x.valMinAbs < 0) ∧
        (0 < δ.valMinAbs ∧ (δ.valMinAbs : ℝ) < (k : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
        P.Nonempty ∧ δ ≠ -∑ x ∈ N, x ∧
        ¬ ∃ (p : Fin #P → ZMod k) (n : Fin #N → ZMod k),
          P.IsOrdering p ∧ N.IsOrdering n ∧
            IsPartialSumSequencing (revConcatMid p δ n) :=
  ⟨100, {1}, {-2, -3}, 2, literal_ordering_proposition_counterexample⟩

/-- Witness in `ZMod 100` with `P = {1}`, `N = {-2}`, and `δ = -2` satisfying all conditions of
the Structure Theorem with `δ ∈ (-k/4, 0)` (violating the literal `0 < δ` hypothesis of the
ordering proposition), together with the reversed-negated sequencing `(1, -2, -2)`. -/
theorem structure_negative_delta_witness :
    let P : Finset (ZMod 100) := {1}
    let N : Finset (ZMod 100) := {-2}
    let δ : ZMod 100 := -2
    (0 : ZMod 100) ∉ P ∧ (0 : ZMod 100) ∉ N ∧
      (∀ x ∈ P, 0 < x.valMinAbs ∧
        (x.valMinAbs : ℝ) < (100 : ℝ) / (4 * (#(P ∪ N) : ℝ))) ∧
      (∀ x ∈ N, -((100 : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (x.valMinAbs : ℝ) ∧
        x.valMinAbs < 0) ∧
      (-((100 : ℝ) / 4) < (δ.valMinAbs : ℝ) ∧ δ.valMinAbs < 0) ∧
      δ ∉ ({0} : Finset (ZMod 100)) ∪ (-P) ∪ (-N) ∧
      δ ≠ -∑ x ∈ P, x ∧
      δ ≠ -∑ x ∈ N, x ∧
      IsPartialSumSequencing ![(1 : ZMod 100), -2, -2] := by
  intro P N δ
  have h0P : (0 : ZMod 100) ∉ P := by decide
  have h0N : (0 : ZMod 100) ∉ N := by decide
  have hcardUN : #(P ∪ N) = 2 := by decide
  have hP_bound : ∀ x ∈ P, 0 < x.valMinAbs ∧
      (x.valMinAbs : ℝ) < (100 : ℝ) / (4 * (#(P ∪ N) : ℝ)) := by
    intro x hx
    have hx1 : x = 1 := Finset.mem_singleton.mp hx
    subst hx1
    have hv : (1 : ZMod 100).valMinAbs = 1 := by decide
    rw [hv, hcardUN]
    norm_num
  have hN_bound : ∀ x ∈ N, -((100 : ℝ) / (4 * (#(P ∪ N) : ℝ))) < (x.valMinAbs : ℝ) ∧
      x.valMinAbs < 0 := by
    intro x hx
    have hx2 : x = -2 := Finset.mem_singleton.mp hx
    subst hx2
    have hv : (-2 : ZMod 100).valMinAbs = -2 := by decide
    rw [hv, hcardUN]
    norm_num
  have hδ_bound : -((100 : ℝ) / 4) < (δ.valMinAbs : ℝ) ∧ δ.valMinAbs < 0 := by
    have hv : δ.valMinAbs = -2 := by decide
    rw [hv]
    norm_num
  have hδ_not_mem : δ ∉ ({0} : Finset (ZMod 100)) ∪ (-P) ∪ (-N) := by decide
  have hδ_sumP : δ ≠ -∑ x ∈ P, x := by decide
  have hδ_sumN : δ ≠ -∑ x ∈ N, x := by decide
  have hseq : IsPartialSumSequencing ![(1 : ZMod 100), -2, -2] := by
    refine ⟨fun i j hij ↦ ?_, fun i him ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> revert hij <;> decide
    · fin_cases i <;> revert him <;> decide
  exact ⟨h0P, h0N, hP_bound, hN_bound, hδ_bound, hδ_not_mem, hδ_sumP, hδ_sumN, hseq⟩

/-! ### 3. Terminal Block Acceptability Condition -/

/-- The finset of initial segment sums `{0, b 0, b 0 + b 1, ...}` of `b : Fin m → G`. -/
@[expose] def initialSegmentSums {G : Type*} [AddGroup G] [DecidableEq G] {m : ℕ}
    (b : Fin m → G) : Finset G :=
  insert 0 (Finset.univ.image (partialSum b))

/-- Definitional unfolding of `initialSegmentSums`. -/
theorem initialSegmentSums_def {G : Type*} [AddGroup G] [DecidableEq G] {m : ℕ}
    (b : Fin m → G) :
    initialSegmentSums b = insert 0 (Finset.univ.image (partialSum b)) :=
  rfl

@[simp, grind =]
theorem mem_initialSegmentSums_iff {G : Type*} [AddGroup G] [DecidableEq G] {m : ℕ}
    (b : Fin m → G) (x : G) :
    x ∈ initialSegmentSums b ↔ x = 0 ∨ ∃ k : Fin m, partialSum b k = x := by
  simp only [initialSegmentSums, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    eq_comm]

private lemma addDissociated_image_of_bool {G : Type*} [AddCommGroup G] [DecidableEq G]
    {n : ℕ} (v : Fin n → G) (hv : Function.Injective v)
    (h : ∀ f g : Fin n → Bool,
      (∑ i : Fin n, if f i then v i else 0) = (∑ i : Fin n, if g i then v i else 0) → f = g) :
    AddDissociated ((Finset.univ.image v : Finset G) : Set G) := by
  intro t ht u hu hsum
  have hfg : (fun i : Fin n ↦ decide (v i ∈ t)) = (fun i : Fin n ↦ decide (v i ∈ u)) := by
    refine h _ _ ?_
    have hsum_eq : ∀ s : Finset G, s ⊆ Finset.univ.image v →
        (∑ i : Fin n, if decide (v i ∈ s) then v i else 0) = ∑ x ∈ s, x := by
      intro s hs
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ ↦ v i) (fun i hi ↦ by simpa using hi)
        (fun i _ j _ hij ↦ hv hij) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hs hx)
      exact ⟨i, by simpa using hx, rfl⟩
    dsimp only at hsum
    rw [hsum_eq t ht, hsum_eq u hu, hsum]
  ext x
  by_cases hx : x ∈ Finset.univ.image v
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    simpa using congrArg (fun φ : Fin n → Bool ↦ φ i) hfg
  · exact ⟨fun hxt ↦ absurd (ht hxt) hx, fun hxu ↦ absurd (hu hxu) hx⟩

/-- Counterexample in `ZMod 101` separating the literal prefix acceptability condition on the
terminal block `T_u` from the suffix acceptability condition required to avoid zero-sum intervals
across the boundary between `T_u` and `bn`. -/
theorem literal_terminal_block_acceptability_counterexample :
    let D_s : Finset (ZMod 101) := {1, 2, 4, 8}
    let T_u : Finset (ZMod 101) := {1, 2}
    let K : ℕ := 2
    let δ : ZMod 101 := 5
    let bn : Fin 2 → ZMod 101 := ![(-2 : ZMod 101), -10]
    let bt_u : Fin 2 → ZMod 101 := ![1, 2]
    let bt_u' : Fin 2 → ZMod 101 := ![2, 1]
    AddDissociated (D_s : Set (ZMod 101)) ∧
      T_u ⊆ D_s ∧
      -initialSegmentSums bn = ({0, 2, 12} : Finset (ZMod 101)) ∧
      T_u.IsOrdering bt_u ∧
      (∀ k : Fin 2, k.1 + 1 ≤ K →
        partialSum bt_u k ∉ ({0, 2, 12} : Finset (ZMod 101)) ∧
          partialSum bt_u k ∉ ({δ} : Finset (ZMod 101))) ∧
      bt_u 1 + bn 0 = 0 ∧
      T_u.IsOrdering bt_u' ∧
      (∀ k : Fin 2, k.1 + 1 ≤ K →
        partialSum (bt_u' ∘ Fin.rev) k ∉ ({0, 2, 12} : Finset (ZMod 101)) ∧
          partialSum (bt_u' ∘ Fin.rev) k ∉ ({δ} : Finset (ZMod 101))) ∧
      bt_u' 1 + bn 0 ≠ 0 ∧
      bt_u' 0 + bt_u' 1 + bn 0 ≠ 0 := by
  intro D_s T_u K δ bn bt_u bt_u'
  have hdiss : AddDissociated (D_s : Set (ZMod 101)) := by
    let v : Fin 4 → ZMod 101 := ![1, 2, 4, 8]
    have hDs : D_s = Finset.univ.image v := by decide
    rw [hDs]
    exact addDissociated_image_of_bool v (by decide) (by decide)
  have hsub : T_u ⊆ D_s := by decide
  have his : -initialSegmentSums bn = ({0, 2, 12} : Finset (ZMod 101)) := by decide
  have hord : T_u.IsOrdering bt_u := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> revert hij <;> decide
    · fin_cases i <;> decide
  have hpref : ∀ k : Fin 2, k.1 + 1 ≤ K →
      partialSum bt_u k ∉ ({0, 2, 12} : Finset (ZMod 101)) ∧
        partialSum bt_u k ∉ ({δ} : Finset (ZMod 101)) := by
    decide
  have hbad : bt_u 1 + bn 0 = 0 := by decide
  have hord' : T_u.IsOrdering bt_u' := by
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> revert hij <;> decide
    · fin_cases i <;> decide
  have hsuff' : ∀ k : Fin 2, k.1 + 1 ≤ K →
      partialSum (bt_u' ∘ Fin.rev) k ∉ ({0, 2, 12} : Finset (ZMod 101)) ∧
        partialSum (bt_u' ∘ Fin.rev) k ∉ ({δ} : Finset (ZMod 101)) := by
    decide
  have hgood1 : bt_u' 1 + bn 0 ≠ 0 := by decide
  have hgood2 : bt_u' 0 + bt_u' 1 + bn 0 ≠ 0 := by decide
  exact ⟨hdiss, hsub, his, hord, hpref, hbad, hord', hsuff', hgood1, hgood2⟩

/-! ### 4. Small-Prime Lower Bound in the Structure Theorem -/

/-- Counterexample in `ZMod 3` (`3.minFac = 3` prime) showing that the Structure Theorem requires
a lower bound `p₀ ≤ k.minFac`: for `A = {1} ⊆ ZMod 3 \ {0}`, no unit `u : (ZMod 3)ˣ`, partition
sets `P, N`, block count `s`, and dissociated blocks `D` satisfy `StructureDecomposition`. -/
theorem literal_structure_small_modulus_counterexample :
    Nat.Prime 3 ∧ (3 : ℕ).minFac = 3 ∧
      (({1} : Finset (ZMod 3)).Nonempty ∧ (0 : ZMod 3) ∉ ({1} : Finset (ZMod 3))) ∧
      ∀ (R : ℝ) (u : (ZMod 3)ˣ) (P N : Finset (ZMod 3)) (s : ℕ)
        (D : Fin s → Finset (ZMod 3)),
        ¬ StructureDecomposition 3 ({1} : Finset (ZMod 3)) R u P N s D := by
  refine ⟨by decide, (by decide : Nat.Prime 3).minFac_eq, ⟨⟨1, by decide⟩, by decide⟩,
    fun R u P N s D hSD ↦ ?_⟩
  rw [structureDecomposition_iff] at hSD
  rcases hSD with ⟨_, _, _, hunion, hP, hN, _, hs_pos⟩
  have hP_empty : P = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨hx_pos, hx_lt⟩ := hP x hx
    have hPN_ge1 : (1 : ℝ) ≤ (#(P ∪ N) : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨x, Finset.mem_union_left N hx⟩)
    have hdiv : (3 : ℝ) / (4 * (#(P ∪ N) : ℝ)) ≤ 3 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hx_ge1 : (1 : ℝ) ≤ (x.valMinAbs : ℝ) := by exact_mod_cast hx_pos
    linarith
  have hN_empty : N = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
    obtain ⟨hy_gt, hy_neg⟩ := hN y hy
    have hPN_ge1 : (1 : ℝ) ≤ (#(P ∪ N) : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨y, Finset.mem_union_right P hy⟩)
    have hdiv : (3 : ℝ) / (4 * (#(P ∪ N) : ℝ)) ≤ 3 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hy_le : (y.valMinAbs : ℝ) ≤ -1 := by exact_mod_cast (by omega : y.valMinAbs ≤ -1)
    linarith
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · simp only [hP_empty, hN_empty, Finset.empty_union] at hunion
    have hbiU_empty : Finset.univ.biUnion D = ∅ := by simp
    rw [hbiU_empty] at hunion
    have hmem : (u : ZMod 3) * 1 ∈ (∅ : Finset (ZMod 3)) :=
      hunion.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_singleton_self 1)
    exact Finset.notMem_empty _ hmem
  · obtain ⟨hPN_ne, _⟩ := hs_pos hpos
    rw [hP_empty, hN_empty, Finset.empty_union] at hPN_ne
    exact Finset.not_nonempty_empty hPN_ne

/-! ### 5. Zero-Degree Boundary in the Symmetric Lovász Local Lemma -/

/-- Counterexample on the fair-coin space `Fin 1 → Bool` showing that the literal condition
`e * P * D ≤ 1` in the symmetric Lovász Local Lemma fails at `D = 0`: for `m = 1`, `E₀ = univ`,
`P = 1`, and `D = 0`, `(⊤ : Digraph (Fin 1))` is an event dependency digraph with out-degree `0`
and `e * P * D = 0 ≤ 1`, yet `μ.real (⋂ i, (E i)ᶜ) = 0`. -/
theorem literal_symmetric_lll_zero_degree_counterexample :
    let μ := ProbabilityTheory.bernoulliHomMeasure (Fin 1) ⟨1 / 2, by norm_num, by norm_num⟩
    let E : Fin 1 → Set (Fin 1 → Bool) := fun _ ↦ Set.univ
    let G : Digraph (Fin 1) := ⊤
    MeasureTheory.IsProbabilityMeasure μ ∧
      ProbabilityTheory.IsEventDependencyDigraph G E μ ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)), μ.real (E i) ≤ (1 : ℝ)) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin 1)),
        (G.outNeighborFinsetIn Finset.univ i).card ≤ 0) ∧
      Real.exp 1 * (1 : ℝ) * (0 : ℝ) ≤ 1 ∧
      μ.real (⋂ i ∈ (Finset.univ : Finset (Fin 1)), (E i)ᶜ) = 0 := by
  intro μ E G
  refine ⟨inferInstance, ProbabilityTheory.isEventDependencyDigraph_top μ
    (fun _ ↦ MeasurableSet.univ), ?_, ?_, by norm_num, ?_⟩
  · intro i _
    simp [E]
  · intro i _
    have hempty : G.outNeighborFinsetIn Finset.univ i = ∅ := by
      ext j
      simp [Digraph.mem_outNeighborFinsetIn, Subsingleton.elim j i]
    rw [hempty]
    simp
  · simp [E]

/-! ### 6. Missing Y_j^± Avoidance Bounds in the One-Shot Lemma -/

private lemma valMinAbs_neg_of_abs_mul_two_lt_err {k : ℕ} {x : ZMod k}
    (hx : |x.valMinAbs| * 2 < (k : ℤ)) : (-x).valMinAbs = -x.valMinAbs := by
  refine ZMod.valMinAbs_neg_of_ne_half fun h2 ↦ ?_
  have h1 : x.valMinAbs * 2 = (k : ℤ) := (ZMod.valMinAbs_mul_two_eq_iff x).mpr h2
  have h3 : |x.valMinAbs| * 2 = (k : ℤ) := by
    rw [show |x.valMinAbs| * 2 = |x.valMinAbs * 2| by simp [abs_mul], h1]
    exact abs_of_nonneg (Nat.cast_nonneg k)
  omega

private lemma addDissociated_zmod_four_superinc {k : ℕ} {a b c d : ZMod k}
    (ha : 0 < a.valMinAbs) (hb : a.valMinAbs < b.valMinAbs)
    (hc : a.valMinAbs + b.valMinAbs < c.valMinAbs)
    (hd : a.valMinAbs + b.valMinAbs + c.valMinAbs < d.valMinAbs)
    (hk : (a.valMinAbs + b.valMinAbs + c.valMinAbs + d.valMinAbs) * 2 < (k : ℤ)) :
    AddDissociated (({a, b, c, d} : Finset (ZMod k)) : Set (ZMod k)) := by
  have hab : a ≠ b := fun h ↦ by rw [h] at hb; omega
  have hac : a ≠ c := fun h ↦ by rw [h] at hc; omega
  have had : a ≠ d := fun h ↦ by rw [h] at hd; omega
  have hbc : b ≠ c := fun h ↦ by rw [h] at hc; omega
  have hbd : b ≠ d := fun h ↦ by rw [h] at hd; omega
  have hcd : c ≠ d := fun h ↦ by rw [h] at hd; omega
  have hna : a ∉ ({b, c, d} : Finset (ZMod k)) := by simp [hab, hac, had]
  have hnb : b ∉ ({c, d} : Finset (ZMod k)) := by simp [hbc, hbd]
  have hnc : c ∉ ({d} : Finset (ZMod k)) := by simp [hcd]
  let S : Finset (ZMod k) := {a, b, c, d}
  have hS_val : ∑ x ∈ S, |x.valMinAbs| =
      a.valMinAbs + b.valMinAbs + c.valMinAbs + d.valMinAbs := by
    simp only [S, Finset.sum_insert hna, Finset.sum_insert hnb, Finset.sum_insert hnc,
      Finset.sum_singleton]
    rw [abs_of_pos ha, abs_of_pos (by omega), abs_of_pos (by omega), abs_of_pos (by omega)]
    ring
  rw [addDissociated_iff_forall_coeff]
  intro μ hμ hsum
  have hlt : ∑ x ∈ S, |(μ x • x).valMinAbs| < (k : ℤ) := by
    have hle : ∀ x ∈ S, |(μ x • x).valMinAbs| ≤ |x.valMinAbs| := fun x hx ↦ by
      rcases hμ x hx with h | h | h
      · rw [h, neg_one_zsmul]; exact (ZMod.abs_valMinAbs_eq_abs_valMinAbs.mpr (Or.inr rfl)).le
      all_goals simp [h]
    exact (Finset.sum_le_sum hle).trans_lt (by rw [hS_val]; omega)
  have hz_sum : ∑ x ∈ S, (μ x • x).valMinAbs = 0 :=
    (ZMod.sum_eq_zero_iff_sum_valMinAbs_eq_zero S (fun x ↦ μ x • x) hlt).mp hsum
  have hterm : ∀ x ∈ S, (μ x • x).valMinAbs = μ x * x.valMinAbs := fun x hx ↦ by
    have h2 : |x.valMinAbs| * 2 < (k : ℤ) := by
      have hle := Finset.single_le_sum (fun y _ ↦ abs_nonneg y.valMinAbs) hx
      rw [hS_val] at hle
      omega
    rcases hμ x hx with h | h | h
    · rw [h, neg_one_zsmul, valMinAbs_neg_of_abs_mul_two_lt_err h2]; ring
    all_goals simp [h]
  rw [Finset.sum_congr rfl hterm] at hz_sum
  have hlin : μ a * a.valMinAbs + μ b * b.valMinAbs + μ c * c.valMinAbs +
      μ d * d.valMinAbs = 0 := by
    simpa only [S, Finset.sum_insert hna, Finset.sum_insert hnb, Finset.sum_insert hnc,
      Finset.sum_singleton, add_assoc] using hz_sum
  have hbd_μ : ∀ x ∈ S, -1 ≤ μ x ∧ μ x ≤ 1 := fun x hx ↦ by
    rcases hμ x hx with h | h | h <;> rw [h] <;> norm_num
  have hμa := hbd_μ a (by simp [S])
  have hμb := hbd_μ b (by simp [S])
  have hμc := hbd_μ c (by simp [S])
  have hμd := hbd_μ d (by simp [S])
  have hd0 : μ d = 0 := by rcases hμ d (by simp) with h | h | h <;> nlinarith
  have hc0 : μ c = 0 := by rcases hμ c (by simp) with h | h | h <;> nlinarith
  have hb0 : μ b = 0 := by rcases hμ b (by simp) with h | h | h <;> nlinarith
  have ha0 : μ a = 0 := by rcases hμ a (by simp) with h | h | h <;> nlinarith
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

private lemma addDissociated_zmod_1000003_aug :
    AddDissociated (({1, 2, 4, 8, 256, 512, 1024, 2048, 4095} :
      Finset (ZMod 1000003)) : Set (ZMod 1000003)) := by
  rw [addDissociated_iff_forall_coeff]
  intro μ hμ hsum
  let S : Finset (ZMod 1000003) := {1, 2, 4, 8, 256, 512, 1024, 2048, 4095}
  have hS_val : ∑ x ∈ S, |x.valMinAbs| = 7950 := by decide
  have hlt : ∑ x ∈ S, |(μ x • x).valMinAbs| < (1000003 : ℤ) := by
    have hle : ∀ x ∈ S, |(μ x • x).valMinAbs| ≤ |x.valMinAbs| := fun x hx ↦ by
      rcases hμ x hx with h | h | h
      · rw [h, neg_one_zsmul]; exact (ZMod.abs_valMinAbs_eq_abs_valMinAbs.mpr (Or.inr rfl)).le
      all_goals simp [h]
    exact (Finset.sum_le_sum hle).trans_lt (by omega)
  have hz_sum : ∑ x ∈ S, (μ x • x).valMinAbs = 0 :=
    (ZMod.sum_eq_zero_iff_sum_valMinAbs_eq_zero S (fun x ↦ μ x • x) hlt).mp hsum
  have hterm : ∀ x ∈ S, (μ x • x).valMinAbs = μ x * x.valMinAbs := fun x hx ↦ by
    have h2 : |x.valMinAbs| * 2 < (1000003 : ℤ) := by
      have hle := Finset.single_le_sum (fun y _ ↦ abs_nonneg y.valMinAbs) hx
      omega
    rcases hμ x hx with h | h | h
    · rw [h, neg_one_zsmul, valMinAbs_neg_of_abs_mul_two_lt_err h2]; ring
    all_goals simp [h]
  rw [Finset.sum_congr rfl hterm] at hz_sum
  have hv : (1 : ZMod 1000003).valMinAbs = 1 ∧ (2 : ZMod 1000003).valMinAbs = 2 ∧
      (4 : ZMod 1000003).valMinAbs = 4 ∧ (8 : ZMod 1000003).valMinAbs = 8 ∧
      (256 : ZMod 1000003).valMinAbs = 256 ∧ (512 : ZMod 1000003).valMinAbs = 512 ∧
      (1024 : ZMod 1000003).valMinAbs = 1024 ∧ (2048 : ZMod 1000003).valMinAbs = 2048 ∧
      (4095 : ZMod 1000003).valMinAbs = 4095 := by decide
  have hlin : μ 1 + 2 * μ 2 + 4 * μ 4 + 8 * μ 8 + 256 * μ 256 + 512 * μ 512 +
      1024 * μ 1024 + 2048 * μ 2048 + 4095 * μ 4095 = 0 := by
    have hS : S = insert 1 (insert 2 (insert 4 (insert 8 (insert 256
        (insert 512 (insert 1024 (insert 2048 {4095}))))))) := rfl
    rw [hS, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2] at hz_sum
    linarith
  have hb : ∀ x ∈ S, -1 ≤ μ x ∧ μ x ≤ 1 := fun x hx ↦ by
    rcases hμ x hx with h | h | h <;> rw [h] <;> norm_num
  have := hb 1 (by decide); have := hb 2 (by decide); have := hb 4 (by decide)
  have := hb 8 (by decide); have := hb 256 (by decide); have := hb 512 (by decide)
  have := hb 1024 (by decide); have := hb 2048 (by decide); have := hb 4095 (by decide)
  have hc0 : μ 4095 = 0 := by rcases hμ 4095 (by decide) with h | h | h <;> omega
  have h0 : μ 1 = 0 ∧ μ 2 = 0 ∧ μ 4 = 0 ∧ μ 8 = 0 ∧ μ 256 = 0 ∧ μ 512 = 0 ∧
      μ 1024 = 0 ∧ μ 2048 = 0 ∧ μ 4095 = 0 := by omega
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h0]

/-- Counterexample in `ZMod 1000003` showing that `\label{lem:oneshot}` requires the
Proposition 2.3 `Y_j^±`-avoidance bounds on `(p, n)`: even when `D 0, D 1, D 2` are pairwise
disjoint dissociated size-`4` sets, `D 0 ∪ D 2 ∪ {δ}` is dissociated, `p, n` are injective and
disjoint from `D`, and `revConcatMid p δ n` is a full partial-sum sequencing, `-D 0` can lie
entirely inside `initialSegmentSums p`, leaving zero acceptable length-`1` prefixes of `D 0`. -/
theorem literal_oneshot_without_avoidance_counterexample :
    let D : Fin 3 → Finset (ZMod 1000003) :=
      ![{1, 2, 4, 8}, {16, 32, 64, 128}, {256, 512, 1024, 2048}]
    let δ : ZMod 1000003 := ∑ ℓ : Fin 3, ∑ d ∈ D ℓ, d
    let p : Fin 6 → ZMod 1000003 := ![-1, -10, 9, -2, 100, -104]
    let n : Fin 1 → ZMod 1000003 := ![1000]
    (∀ ℓ : Fin 3, #(D ℓ) = 4) ∧
      Pairwise (fun ℓ₁ ℓ₂ : Fin 3 ↦ Disjoint (D ℓ₁) (D ℓ₂)) ∧
      (∀ ℓ : Fin 3, AddDissociated (D ℓ : Set (ZMod 1000003))) ∧
      δ = 4095 ∧
      AddDissociated ((D 0 ∪ D 2 ∪ {δ} : Finset (ZMod 1000003)) : Set (ZMod 1000003)) ∧
      Function.Injective p ∧ Function.Injective n ∧
      Disjoint (Finset.univ.image p) (Finset.univ.image n) ∧
      (∀ ℓ : Fin 3, Disjoint (Finset.univ.image p) (D ℓ) ∧
        Disjoint (Finset.univ.image n) (D ℓ)) ∧
      IsPartialSumSequencing (revConcatMid p δ n) ∧
      (∀ x ∈ D 0, x ∈ (initialSegmentSums p).image (-·)) ∧
      (∀ bt : Fin 1 → ZMod 1000003, (∀ i : Fin 1, bt i ∈ D 0) → ∀ K : ℕ, 1 ≤ K →
        ∃ k : Fin 1, k.1 + 1 ≤ min K 1 ∧
          partialSum bt k ∈
            (initialSegmentSums p).image (-·) ∪ (initialSegmentSums n).image (fun z ↦ δ + z)) := by
  intro D δ p n
  have hcard : ∀ ℓ : Fin 3, #(D ℓ) = 4 := by decide
  have hpair : Pairwise fun ℓ₁ ℓ₂ : Fin 3 ↦ Disjoint (D ℓ₁) (D ℓ₂) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hδ : δ = 4095 := by decide
  have haug :
      AddDissociated ((D 0 ∪ D 2 ∪ {δ} : Finset (ZMod 1000003)) : Set (ZMod 1000003)) := by
    have heq : D 0 ∪ D 2 ∪ {δ} = {1, 2, 4, 8, 256, 512, 1024, 2048, 4095} := by
      rw [hδ]; decide
    rw [heq]
    exact addDissociated_zmod_1000003_aug
  have hdiss : ∀ ℓ : Fin 3, AddDissociated (D ℓ : Set (ZMod 1000003)) := fun ℓ ↦ by
    fin_cases ℓ
    · exact haug.subset (Finset.coe_subset.mpr
        (Finset.subset_union_left.trans Finset.subset_union_left))
    · exact addDissociated_zmod_four_superinc (a := (16 : ZMod 1000003)) (b := 32)
        (c := 64) (d := 128) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact haug.subset (Finset.coe_subset.mpr
        (Finset.subset_union_right.trans Finset.subset_union_left))
  have hpinj : Function.Injective p := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  have hninj : Function.Injective n := fun i j _ ↦ Subsingleton.elim i j
  have hdisj_pn : Disjoint (Finset.univ.image p) (Finset.univ.image n) := by decide
  have hdisj_D : ∀ ℓ : Fin 3, Disjoint (Finset.univ.image p) (D ℓ) ∧
      Disjoint (Finset.univ.image n) (D ℓ) := fun ℓ ↦ by
    fin_cases ℓ <;> decide
  have hseq : IsPartialSumSequencing (revConcatMid p δ n) := by
    rw [hδ]
    let s := revConcatMid p (4095 : ZMod 1000003) n
    let ps : Fin 8 → ZMod 1000003 := ![-104, -4, -6, 3, -7, -8, 4087, 5087]
    have hps0 : partialSum s ⟨0, by decide⟩ = -104 := by
      rw [partialSum_fin_zero]; simp [s, revConcatMid_apply, p]
    have hps1 : partialSum s ⟨1, by decide⟩ = -4 := by
      rw [partialSum_fin_succ s 0 (by decide), hps0]
      simp [s, revConcatMid_apply, p]; ring
    have hps2 : partialSum s ⟨2, by decide⟩ = -6 := by
      rw [partialSum_fin_succ s 1 (by decide), hps1]
      simp [s, revConcatMid_apply, p]; ring
    have hps3 : partialSum s ⟨3, by decide⟩ = 3 := by
      rw [partialSum_fin_succ s 2 (by decide), hps2]
      simp [s, revConcatMid_apply, p]; ring
    have hps4 : partialSum s ⟨4, by decide⟩ = -7 := by
      rw [partialSum_fin_succ s 3 (by decide), hps3]
      simp [s, revConcatMid_apply, p]; ring
    have hps5 : partialSum s ⟨5, by decide⟩ = -8 := by
      rw [partialSum_fin_succ s 4 (by decide), hps4]
      simp [s, revConcatMid_apply, p]; ring
    have hps6 : partialSum s ⟨6, by decide⟩ = 4087 := by
      rw [partialSum_fin_succ s 5 (by decide), hps5]
      simp [s, revConcatMid_apply]; ring
    have hps7 : partialSum s ⟨7, by decide⟩ = 5087 := by
      rw [partialSum_fin_succ s 6 (by decide), hps6]
      simp [s, revConcatMid_apply, n]; ring
    have hps : ∀ i : Fin (6 + 1 + 1), partialSum s i = ps i := by
      intro i
      fin_cases i
      · exact hps0
      · exact hps1
      · exact hps2
      · exact hps3
      · exact hps4
      · exact hps5
      · exact hps6
      · exact hps7
    refine ⟨fun i j hij ↦ ?_, fun i him ↦ ?_⟩
    · rw [hps i, hps j] at hij
      fin_cases i <;> fin_cases j <;> revert hij <;> decide
    · rw [hps i]
      fin_cases i <;> revert him <;> decide
  have hcov : ∀ x ∈ D 0, x ∈ (initialSegmentSums p).image (-·) := by
    have hp0 : partialSum p ⟨0, by decide⟩ = -1 := by
      rw [partialSum_fin_zero]; simp [p]
    have hp1 : partialSum p ⟨1, by decide⟩ = -11 := by
      rw [partialSum_fin_succ p 0 (by decide), hp0]; simp [p]; ring
    have hp2 : partialSum p ⟨2, by decide⟩ = -2 := by
      rw [partialSum_fin_succ p 1 (by decide), hp1]; simp [p]; ring
    have hp3 : partialSum p ⟨3, by decide⟩ = -4 := by
      rw [partialSum_fin_succ p 2 (by decide), hp2]; simp [p]; ring
    have hp4 : partialSum p ⟨4, by decide⟩ = 96 := by
      rw [partialSum_fin_succ p 3 (by decide), hp3]; simp [p]; ring
    have hp5 : partialSum p ⟨5, by decide⟩ = -8 := by
      rw [partialSum_fin_succ p 4 (by decide), hp4]; simp [p]; ring
    intro x hx
    simp only [D, Matrix.cons_val_zero, Finset.mem_insert, Finset.mem_singleton] at hx
    refine Finset.mem_image.mpr ?_
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨-1, (mem_initialSegmentSums_iff p _).mpr (Or.inr ⟨⟨0, by decide⟩, hp0⟩), by ring⟩
    · exact ⟨-2, (mem_initialSegmentSums_iff p _).mpr (Or.inr ⟨⟨2, by decide⟩, hp2⟩), by ring⟩
    · exact ⟨-4, (mem_initialSegmentSums_iff p _).mpr (Or.inr ⟨⟨3, by decide⟩, hp3⟩), by ring⟩
    · exact ⟨-8, (mem_initialSegmentSums_iff p _).mpr (Or.inr ⟨⟨5, by decide⟩, hp5⟩), by ring⟩
  refine ⟨hcard, hpair, hdiss, hδ, haug, hpinj, hninj, hdisj_pn, hdisj_D, hseq, hcov, ?_⟩
  intro bt hbt K hK
  refine ⟨⟨0, by omega⟩, by omega, Finset.mem_union_left _ ?_⟩
  rw [partialSum_fin_zero bt (by omega)]
  exact hcov _ (hbt ⟨0, by omega⟩)

end Papers.arxiv_2602_19989
