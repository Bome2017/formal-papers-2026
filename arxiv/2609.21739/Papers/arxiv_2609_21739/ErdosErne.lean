module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihir Neve, Alexey Pokrovskiy, Andrey
   Shapiro, "Range of Clique Counts in Graphs", arXiv:2609.21739,
   https://arxiv.org/abs/2609.21739. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2609_21739.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős–Erné Upper Bound on the Range of Clique Counts

This module formalizes the Erdős–Erné asymptotic upper bound
$|\Gamma(n)| = o(2^{n - 0.4 \log_2 n})$ on the number of distinct clique counts attainable by
$n$-vertex simple graphs, proved under standard Lean axioms for the formalization of
*Range of Clique Counts in Graphs* by Neve, Pokrovskiy, and Shapiro (`arXiv:2609.21739`).

The proof establishes the structural sparsity of large clique counts (equivalently, large
independent-set counts) described in Section 1:

1. **Binary ones count (`binOnes`)**: subadditivity $\mathrm{binOnes}(a + b) \le
   \mathrm{binOnes}(a) + \mathrm{binOnes}(b)$ and the generating-function upper bound
   $|\{k < 2^n : \mathrm{binOnes}(k) \le K\}| \le 2^K (3/2)^n$.
2. **Maximum-degree branching bound (`binOnes_indepCount_le`)**: by branching on a vertex of
   maximum degree $d \ge 1$, bounding neighborhood-restriction fibers, and optimizing the convex
   exponent $x \mapsto x^{-17/7}$ over the feasible probability-ratio interval, every finite graph
   $H$ satisfies $\mathrm{binOnes}(\mathrm{indepCount}(H)) \le (2^{|V(H)|} /
   \mathrm{indepCount}(H))^{17/7}$.
3. **Enumeration of attainable clique counts (`card_cliqueCountRange_isLittleO`)**: splitting
   $\Gamma(n)$ at $M(n) = 2^{n - 0.405 \log_2 n}$, counts below $M(n)$ contribute at most $M(n) =
   o(2^{n - 0.4 \log_2 n})$, while counts above $M(n)$ have at most $n / 10$ ones in binary and
   hence contribute at most $1 + 2^{n/10} (3/2)^n = o(2^{n - 0.4 \log_2 n})$.

## Main declarations

* `Papers.arxiv_2609_21739.binOnes`: number of $1$-bits in the binary expansion of $k \in
  \mathbb{N}$, together with parity recurrences, subadditivity `binOnes_add_le`, and the $n$-bit
  Hamming-ball bound `card_filter_binOnes_le`.
* `Papers.arxiv_2609_21739.binOnes_indepCount_le`,
  `Papers.arxiv_2609_21739.binOnes_cliqueCount_le`: binary-ones upper bound
  $\mathrm{binOnes}(\gamma(G)) \le (2^{|V|} / \gamma(G))^{17/7}$ for finite simple graphs.
* `Papers.arxiv_2609_21739.card_cliqueCountRange_isLittleO`,
  `Papers.arxiv_2609_21739.ncard_cliqueCountRange_isLittleO`: the Erdős–Erné asymptotic upper
  bound $|\Gamma(n)| = o(2^{n - 0.4 \log_2 n})$.
* `Papers.arxiv_2609_21739.eventually_card_cliqueCountRange_le`,
  `Papers.arxiv_2609_21739.eventually_logb_card_cliqueCountRange_le`: eventual cardinality and
  base-$2$ logarithmic upper bounds on $|\Gamma(n)|$.

## Source correspondence

* Section 1 (Introduction, lines 108–115): Erdős–Erné upper bound $|\Gamma(n)| =
  o(2^{n - 0.4 \log_2 n})$, binary-ones characterization of large clique counts near $2^n$, and
  eventual logarithmic bound $\log_2 |\Gamma(n)| \le n - 0.4 \log_2 n$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21739

open scoped Finset

/-! ### 1. Binary Ones Count and Hamming-Ball Enumeration -/

/-- The number of $1$-bits in the binary expansion of a natural number $k$. -/
def binOnes : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) % 2 + binOnes ((k + 1) / 2)

lemma binOnes_def (k : ℕ) :
    binOnes k = if k = 0 then 0 else k % 2 + binOnes (k / 2) := by
  cases k <;> simp [binOnes]

@[simp, grind =]
theorem binOnes_zero : binOnes 0 = 0 := by simp [binOnes]

/-- Parity-division recurrence for `binOnes`, valid for every $k \in \mathbb{N}$. -/
theorem binOnes_eq_mod_add_div (k : ℕ) : binOnes k = k % 2 + binOnes (k / 2) := by
  cases k with
  | zero => simp
  | succ k => rw [binOnes]

@[simp, grind =]
theorem binOnes_one : binOnes 1 = 1 := by
  rw [binOnes_eq_mod_add_div]
  simp

@[simp, grind =]
theorem binOnes_two_mul (k : ℕ) : binOnes (2 * k) = binOnes k := by
  rw [binOnes_eq_mod_add_div]
  have hmod : 2 * k % 2 = 0 := by omega
  have hdiv : 2 * k / 2 = k := by omega
  rw [hmod, hdiv, zero_add]

@[simp, grind =]
theorem binOnes_two_mul_add_one (k : ℕ) : binOnes (2 * k + 1) = binOnes k + 1 := by
  rw [binOnes_eq_mod_add_div]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv, add_comm]

@[simp, grind =]
theorem binOnes_two_pow (n : ℕ) : binOnes (2 ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', binOnes_two_mul, ih]

/-- Every positive integer has at least one $1$-bit in its binary expansion. -/
theorem binOnes_pos {k : ℕ} (hk : 0 < k) : 0 < binOnes k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [binOnes_eq_mod_add_div]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hk2_pos : 0 < k / 2 := by omega
      have hk2_lt : k / 2 < k := by omega
      have hpos := ih (k / 2) hk2_lt hk2_pos
      omega
    · omega

/-- Incrementing a natural number increases its binary ones count by at most $1$. -/
theorem binOnes_succ_le (k : ℕ) : binOnes (k + 1) ≤ binOnes k + 1 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let k' := k / 2
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · have hk : k = 2 * k' := by omega
      have hk1 : k + 1 = 2 * k' + 1 := by omega
      rw [hk1, binOnes_two_mul_add_one, hk, binOnes_two_mul]
    · have hk : k = 2 * k' + 1 := by omega
      have hk1 : k + 1 = 2 * (k' + 1) := by omega
      have hlt : k' < k := by omega
      have hstep := ih k' hlt
      rw [hk1, binOnes_two_mul, hk, binOnes_two_mul_add_one]
      omega

/-- Binary ones count is subadditive: $\mathrm{binOnes}(a + b) \le \mathrm{binOnes}(a) +
\mathrm{binOnes}(b)$. -/
theorem binOnes_add_le (a b : ℕ) : binOnes (a + b) ≤ binOnes a + binOnes b := by
  suffices ∀ s a b : ℕ, a + b = s → binOnes (a + b) ≤ binOnes a + binOnes b from
    this (a + b) a b rfl
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b hs
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      subst ha; subst hb; simp
    · let a' := a / 2
      let b' := b / 2
      rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
      · have ha : a = 2 * a' := by omega
        have hb : b = 2 * b' := by omega
        have hab : a + b = 2 * (a' + b') := by omega
        have hlt : a' + b' < s := by omega
        have hstep := ih (a' + b') hlt a' b' rfl
        rw [hab, binOnes_two_mul, ha, hb, binOnes_two_mul, binOnes_two_mul]
        exact hstep
      · have ha : a = 2 * a' := by omega
        have hb : b = 2 * b' + 1 := by omega
        have hab : a + b = 2 * (a' + b') + 1 := by omega
        have hlt : a' + b' < s := by omega
        have hstep := ih (a' + b') hlt a' b' rfl
        rw [hab, binOnes_two_mul_add_one, ha, hb, binOnes_two_mul, binOnes_two_mul_add_one]
        omega
      · have ha : a = 2 * a' + 1 := by omega
        have hb : b = 2 * b' := by omega
        have hab : a + b = 2 * (a' + b') + 1 := by omega
        have hlt : a' + b' < s := by omega
        have hstep := ih (a' + b') hlt a' b' rfl
        rw [hab, binOnes_two_mul_add_one, ha, hb, binOnes_two_mul_add_one, binOnes_two_mul]
        omega
      · have ha : a = 2 * a' + 1 := by omega
        have hb : b = 2 * b' + 1 := by omega
        have hab : a + b = 2 * (a' + (b' + 1)) := by omega
        have hlt : a' + (b' + 1) < s := by omega
        have hstep := ih (a' + (b' + 1)) hlt a' (b' + 1) rfl
        have hsucc := binOnes_succ_le b'
        rw [hab, binOnes_two_mul, ha, hb, binOnes_two_mul_add_one, binOnes_two_mul_add_one]
        omega

private def binOnesBall (n K : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ n)).filter fun k ↦ binOnes k ≤ K

private lemma card_binOnesBall_succ_zero (n : ℕ) :
    #(binOnesBall (n + 1) 0) = #(binOnesBall n 0) := by
  have heq : binOnesBall (n + 1) 0 = (binOnesBall n 0).image (fun j ↦ 2 * j) := by
    ext k
    simp only [binOnesBall, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    refine ⟨fun ⟨hk, h0⟩ ↦ ?_, ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · refine ⟨k / 2, ⟨?_, ?_⟩, by omega⟩
        · rw [pow_succ'] at hk; omega
        · have hk_eq : k = 2 * (k / 2) := by omega
          rw [hk_eq, binOnes_two_mul] at h0
          exact h0
      · have hk_eq : k = 2 * (k / 2) + 1 := by omega
        rw [hk_eq, binOnes_two_mul_add_one] at h0
        omega
    · rintro ⟨j, ⟨hj, h0⟩, rfl⟩
      refine ⟨by rw [pow_succ']; omega, ?_⟩
      rwa [binOnes_two_mul]
  rw [heq]
  exact Finset.card_image_of_injective _ fun _ _ h ↦ by omega

private lemma card_binOnesBall_succ_succ (n K : ℕ) :
    #(binOnesBall (n + 1) (K + 1)) = #(binOnesBall n (K + 1)) + #(binOnesBall n K) := by
  let A := (binOnesBall n (K + 1)).image (fun j ↦ 2 * j)
  let B := (binOnesBall n K).image (fun j ↦ 2 * j + 1)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro _ hx hy
    rw [Finset.mem_image] at hx hy
    obtain ⟨j₁, _, rfl⟩ := hx
    obtain ⟨j₂, _, hEq⟩ := hy
    omega
  have hunion : binOnesBall (n + 1) (K + 1) = A ∪ B := by
    ext k
    simp only [binOnesBall, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image]
    refine ⟨fun ⟨hk, hK⟩ ↦ ?_, ?_⟩
    · rw [pow_succ'] at hk
      rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
      · refine Or.inl ⟨k / 2, ⟨by omega, ?_⟩, by omega⟩
        have hk_eq : k = 2 * (k / 2) := by omega
        rwa [hk_eq, binOnes_two_mul] at hK
      · refine Or.inr ⟨k / 2, ⟨by omega, ?_⟩, by omega⟩
        have hk_eq : k = 2 * (k / 2) + 1 := by omega
        rw [hk_eq, binOnes_two_mul_add_one] at hK
        omega
    · rintro (⟨j, ⟨hj, hK⟩, rfl⟩ | ⟨j, ⟨hj, hK⟩, rfl⟩)
      · refine ⟨by rw [pow_succ']; omega, ?_⟩
        rwa [binOnes_two_mul]
      · refine ⟨by rw [pow_succ']; omega, ?_⟩
        rw [binOnes_two_mul_add_one]
        omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]

/-- Clearing denominators in the $n$-bit Hamming-ball bound:
$2^n |\{k < 2^n : \mathrm{binOnes}(k) \le K\}| \le 2^K \cdot 3^n$. -/
theorem two_pow_mul_card_filter_binOnes_le (n K : ℕ) :
    2 ^ n * #((Finset.range (2 ^ n)).filter fun k ↦ binOnes k ≤ K) ≤ 2 ^ K * 3 ^ n := by
  change 2 ^ n * #(binOnesBall n K) ≤ 2 ^ K * 3 ^ n
  induction n generalizing K with
  | zero =>
    have hle : #(binOnesBall 0 K) ≤ 1 := by
      calc
        #(binOnesBall 0 K) ≤ #(Finset.range (2 ^ 0)) := Finset.card_filter_le _ _
        _ = 1 := by simp
    have hpow : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    simpa using hle.trans hpow
  | succ n ih =>
    cases K with
    | zero =>
      rw [card_binOnesBall_succ_zero, pow_succ', mul_assoc]
      have h0 := ih 0
      simp only [pow_zero, one_mul] at h0 ⊢
      calc
        2 * (2 ^ n * #(binOnesBall n 0)) ≤ 2 * 3 ^ n := Nat.mul_le_mul_left 2 h0
        _ ≤ 3 * 3 ^ n := Nat.mul_le_mul_right (3 ^ n) (by decide)
        _ = 3 ^ (n + 1) := by rw [pow_succ']
    | succ K =>
      rw [card_binOnesBall_succ_succ, mul_add, pow_succ' 2 n]
      have h1 := ih (K + 1)
      have h2 := ih K
      calc
        2 * 2 ^ n * #(binOnesBall n (K + 1)) + 2 * 2 ^ n * #(binOnesBall n K)
          = 2 * (2 ^ n * #(binOnesBall n (K + 1))) + 2 * (2 ^ n * #(binOnesBall n K)) := by ring
        _ ≤ 2 * (2 ^ (K + 1) * 3 ^ n) + 2 * (2 ^ K * 3 ^ n) :=
            Nat.add_le_add (Nat.mul_le_mul_left 2 h1) (Nat.mul_le_mul_left 2 h2)
        _ = 2 ^ (K + 1) * 3 ^ (n + 1) := by ring

/-- Upper bound on the number of $n$-bit integers with at most $K$ ones in binary:
$|\{k < 2^n : \mathrm{binOnes}(k) \le K\}| \le 2^K (3/2)^n$. -/
theorem card_filter_binOnes_le (n K : ℕ) :
    (#((Finset.range (2 ^ n)).filter fun k ↦ binOnes k ≤ K) : ℝ) ≤
      (2 : ℝ) ^ K * ((3 : ℝ) / 2) ^ n := by
  have hnat : ((2 ^ n * #((Finset.range (2 ^ n)).filter fun k ↦ binOnes k ≤ K) : ℕ) : ℝ) ≤
      ((2 ^ K * 3 ^ n : ℕ) : ℝ) := by
    exact_mod_cast two_pow_mul_card_filter_binOnes_le n K
  push_cast at hnat
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [← mul_le_mul_iff_right₀ hpos]
  calc
    (2 : ℝ) ^ n * (#((Finset.range (2 ^ n)).filter fun k ↦ binOnes k ≤ K) : ℝ)
      ≤ (2 : ℝ) ^ K * (3 : ℝ) ^ n := hnat
    _ = (2 : ℝ) ^ n * ((2 : ℝ) ^ K * ((3 : ℝ) / 2) ^ n) := by
        rw [div_pow]
        field_simp

/-! ### 2. Independent-Set Enumeration and Restriction-Fiber Inequalities -/

/-- The edgeless graph on a finite vertex type $V$ has $2^{|V|}$ independent sets. -/
@[simp]
theorem indepCount_bot (V : Type*) [Fintype V] :
    indepCount (⊥ : SimpleGraph V) = 2 ^ Fintype.card V := by
  rw [← compl_top, indepCount_compl, cliqueCount_top]

/-- The complete graph on a finite vertex type $V$ has $|V| + 1$ independent sets. -/
@[simp]
theorem indepCount_top (V : Type*) [Fintype V] :
    indepCount (⊤ : SimpleGraph V) = Fintype.card V + 1 := by
  rw [← compl_bot, indepCount_compl, cliqueCount_bot]

/-- Every finite graph $H$ on $V$ has at least $|V| + 1$ independent sets. -/
theorem card_add_one_le_indepCount {V : Type*} [Fintype V] (H : SimpleGraph V) :
    Fintype.card V + 1 ≤ indepCount H := by
  rw [← cliqueCount_compl]
  exact card_add_one_le_cliqueCount Hᶜ

/-- Every finite graph $H$ has a positive number of independent sets. -/
theorem indepCount_pos {V : Type*} [Finite V] (H : SimpleGraph V) :
    0 < indepCount H := by
  have := Fintype.ofFinite V
  exact Nat.lt_of_lt_of_le (Nat.succ_pos _) (card_add_one_le_indepCount H)

/-- Every finite graph $H$ on $V$ has at most $2^{|V|}$ independent sets. -/
theorem indepCount_le_two_pow_card {V : Type*} [Fintype V] (H : SimpleGraph V) :
    indepCount H ≤ 2 ^ Fintype.card V := by
  rw [← cliqueCount_compl]
  exact cliqueCount_le_two_pow_card Hᶜ

/-- A finite graph $H$ has $2^{|V|}$ independent sets if and only if $H$ is edgeless. -/
@[simp]
theorem indepCount_eq_two_pow_card_iff {V : Type*} [Fintype V] (H : SimpleGraph V) :
    indepCount H = 2 ^ Fintype.card V ↔ H = ⊥ := by
  rw [← cliqueCount_compl, cliqueCount_eq_two_pow_card_iff]
  exact ⟨fun h ↦ by simpa using congrArg Compl.compl h, fun h ↦ by simp [h]⟩

private def indepPowerset {V : Type*} [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (U : Finset V) : Finset (Finset V) :=
  U.powerset.filter fun s ↦ H.IsIndepSet (s : Set V)

private lemma indepCount_eq_card_indepPowerset_univ {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    indepCount H = #(indepPowerset H Finset.univ) := by
  rw [indepCount_eq_card_filter, indepPowerset]
  congr 1

private lemma indepCount_induce_eq_card_indepPowerset {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) :
    indepCount (H.induce (U : Set V)) = #(indepPowerset H U) := by
  rw [indepCount_eq_card_filter]
  let emb : ↥(U : Set V) ↪ V := Function.Embedding.subtype (· ∈ (U : Set V))
  have hind : ∀ t : Finset ↥(U : Set V),
      (H.induce (U : Set V)).IsIndepSet (t : Set ↥(U : Set V)) ↔
        H.IsIndepSet ((t.map emb : Finset V) : Set V) := by
    intro t
    rw [SimpleGraph.isIndepSet_iff, SimpleGraph.isIndepSet_iff, Finset.coe_map]
    refine ⟨fun ht x hx y hy hne ↦ ?_, fun ht x hx y hy hne ↦ ?_⟩
    · obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ht hx' hy' (fun h ↦ hne (congrArg emb h))
    · exact ht ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (emb.injective.ne hne)
  refine Finset.card_bij (fun t _ ↦ t.map emb) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter] at ht
    rw [indepPowerset, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, (hind t).mp ht.2⟩
    intro x hx
    obtain ⟨x', _, rfl⟩ := Finset.mem_map.mp hx
    exact Finset.mem_coe.mp x'.2
  · intro t₁ _ t₂ _ hEq
    exact Finset.map_injective emb hEq
  · intro s hs
    rw [indepPowerset, Finset.mem_filter, Finset.mem_powerset] at hs
    let t : Finset ↥(U : Set V) := s.subtype (· ∈ (U : Set V))
    have hmap : t.map emb = s := by
      ext x
      simp only [t, emb, Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
        Subtype.exists, exists_and_left, exists_prop, exists_eq_right_right]
      exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, Finset.mem_coe.mpr (hs.1 hx)⟩⟩
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmap⟩
    rw [hind, hmap]
    exact hs.2

private lemma card_indepPowerset_erase_add {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {U : Finset V} {v : V} (hv : v ∈ U) :
    #(indepPowerset H U) =
      #(indepPowerset H (U.erase v)) +
        #(indepPowerset H ((U.erase v) \ H.neighborFinset v)) := by
  have hsplit := (Finset.card_filter_add_card_filter_not (s := indepPowerset H U)
    (p := fun s : Finset V ↦ v ∈ s)).symm
  rw [hsplit, add_comm]
  congr 1
  · congr 1
    ext s
    simp only [indepPowerset, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun ⟨⟨hsU, hsI⟩, hvn⟩ ↦ ⟨?_, hsI⟩, fun ⟨hsU, hsI⟩ ↦ ⟨⟨?_, hsI⟩, ?_⟩⟩
    · intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxv ↦ hvn (hxv ▸ hx), hsU hx⟩
    · exact hsU.trans (Finset.erase_subset v U)
    · intro hvs
      exact (Finset.mem_erase.mp (hsU hvs)).1 rfl
  · refine Finset.card_bij (fun s _ ↦ s.erase v) ?_ ?_ ?_
    · intro s hs
      simp only [indepPowerset, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
      rcases hs with ⟨⟨hsU, hsI⟩, hvs⟩
      refine ⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩
      · obtain ⟨hxv, hxs⟩ := Finset.mem_erase.mp hx
        rw [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨⟨hxv, hsU hxs⟩, hsI hvs hxs hxv.symm⟩
      · exact hsI (Finset.erase_subset v s hx) (Finset.erase_subset v s hy) hne
    · intro s₁ hs₁ s₂ hs₂ hEq
      simp only [Finset.mem_filter] at hs₁ hs₂
      rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, hEq]
    · intro t ht
      simp only [indepPowerset, Finset.mem_filter, Finset.mem_powerset] at ht ⊢
      rcases ht with ⟨htU, htI⟩
      have hvt : v ∉ t := fun hvt ↦ (Finset.mem_erase.mp (Finset.mem_sdiff.mp (htU hvt)).1).1 rfl
      refine ⟨insert v t, ⟨⟨?_, ?_⟩, Finset.mem_insert_self v t⟩, Finset.erase_insert hvt⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxt
        · exact hv
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (htU hxt)).1).2
      · rw [Finset.coe_insert, SimpleGraph.isIndepSet_iff]
        intro x hx y hy hne
        rcases Set.mem_insert_iff.mp hx with rfl | hxt <;>
          rcases Set.mem_insert_iff.mp hy with rfl | hyt
        · exact False.elim (hne rfl)
        · have hyN := (Finset.mem_sdiff.mp (htU (Finset.mem_coe.mp hyt))).2
          rwa [SimpleGraph.mem_neighborFinset] at hyN
        · have hxN := (Finset.mem_sdiff.mp (htU (Finset.mem_coe.mp hxt))).2
          rw [SimpleGraph.mem_neighborFinset] at hxN
          exact fun hadj ↦ hxN hadj.symm
        · exact htI hxt hyt hne

/-- Deleting a vertex $v$ partitions the independent sets of $H$ into independent sets of
$H - v$ and independent sets of $H - (\{v\} \cup N_H(v))$. -/
theorem indepCount_eq_add_induce_erase {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    indepCount H =
      indepCount (H.induce ((Finset.univ.erase v : Finset V) : Set V)) +
        indepCount
          (H.induce (((Finset.univ.erase v \ H.neighborFinset v : Finset V) : Set V))) := by
  rw [indepCount_eq_card_indepPowerset_univ, indepCount_induce_eq_card_indepPowerset,
    indepCount_induce_eq_card_indepPowerset]
  exact card_indepPowerset_erase_add H (Finset.mem_univ v)

private lemma card_indepPowerset_le_two_pow_inter_mul {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U S : Finset V) :
    #(indepPowerset H U) ≤ 2 ^ #(U ∩ S) * #(indepPowerset H (U \ S)) := by
  let target := indepPowerset H (U \ S) ×ˢ (U ∩ S).powerset
  have hle : #(indepPowerset H U) ≤ #target := by
    refine Finset.card_le_card_of_injOn (fun s ↦ (s \ S, s ∩ S)) ?_ ?_
    · intro s hs
      rw [Finset.mem_coe] at hs ⊢
      simp only [indepPowerset, target, Finset.mem_product, Finset.mem_filter,
        Finset.mem_powerset] at hs ⊢
      refine ⟨⟨fun x hx ↦ ?_, fun x hx y hy hne ↦ ?_⟩, fun x hx ↦ ?_⟩
      · obtain ⟨hxs, hxS⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_sdiff.mpr ⟨hs.1 hxs, hxS⟩
      · exact hs.2 (Finset.sdiff_subset hx) (Finset.sdiff_subset hy) hne
      · obtain ⟨hxs, hxS⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_inter.mpr ⟨hs.1 hxs, hxS⟩
    · intro s₁ _ s₂ _ hEq
      obtain ⟨hdiff, hinter⟩ := Prod.mk.inj hEq
      rw [← Finset.sdiff_union_inter s₁ S, ← Finset.sdiff_union_inter s₂ S, hdiff, hinter]
  calc
    #(indepPowerset H U) ≤ #target := hle
    _ = #(indepPowerset H (U \ S)) * #(U ∩ S).powerset := Finset.card_product _ _
    _ = 2 ^ #(U ∩ S) * #(indepPowerset H (U \ S)) := by
        rw [Finset.card_powerset, mul_comm]

/-- Universal restriction-fiber bound: deleting any vertex subset $S$ reduces `indepCount` by at
most a factor of $2^{|S|}$. -/
theorem indepCount_le_two_pow_mul_induce_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (S : Finset V) :
    indepCount H ≤ 2 ^ #S * indepCount (H.induce (((Finset.univ \ S : Finset V) : Set V))) := by
  classical
  rw [indepCount_eq_card_indepPowerset_univ, indepCount_induce_eq_card_indepPowerset]
  have hinter : Finset.univ ∩ S = S := Finset.univ_inter S
  simpa [hinter] using card_indepPowerset_le_two_pow_inter_mul H Finset.univ S

/-! ### 3. Convex Optimization and the Binary-Ones Branching Bound -/

private lemma rpow_seventeen_div_seven_le_sq {z : ℝ} (hz₀ : 0 < z) (hz₁ : z ≤ 1) :
    z ^ ((17 : ℝ) / 7) ≤ z ^ 2 := by
  have hexp : (17 : ℝ) / 7 = 2 + 3 / 7 := by norm_num
  rw [hexp, Real.rpow_add hz₀, Real.rpow_two]
  have hle : z ^ ((3 : ℝ) / 7) ≤ 1 := by
    calc
      z ^ ((3 : ℝ) / 7) ≤ (1 : ℝ) ^ ((3 : ℝ) / 7) :=
        Real.rpow_le_rpow hz₀.le hz₁ (by positivity)
      _ = 1 := Real.one_rpow _
  nlinarith [sq_nonneg z]

private lemma rpow_neg_seventeen_div_seven_eq_inv {x : ℝ} (hx : 0 < x) :
    x ^ (-(17 : ℝ) / 7) = (x⁻¹) ^ ((17 : ℝ) / 7) := by
  have hneg : -(17 : ℝ) / 7 = -((17 : ℝ) / 7) := by ring
  rw [hneg, Real.rpow_neg hx.le, Real.inv_rpow hx.le]

private lemma rpow_neg_seventeen_div_seven_convex {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) ^ (-(17 : ℝ) / 7) ≤
      a * x ^ (-(17 : ℝ) / 7) + b * y ^ (-(17 : ℝ) / 7) := by
  have hxy : 0 < a * x + b * y := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab
      subst hab
      simpa using hy
    · positivity
  have hlog : a * Real.log x + b * Real.log y ≤ Real.log (a * x + b * y) := by
    simpa [smul_eq_mul] using
      strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have hmul : Real.log (a * x + b * y) * (-(17 : ℝ) / 7) ≤
      a * (Real.log x * (-(17 : ℝ) / 7)) + b * (Real.log y * (-(17 : ℝ) / 7)) := by
    linarith
  have hexp1 : Real.exp (Real.log (a * x + b * y) * (-(17 : ℝ) / 7)) ≤
      Real.exp (a * (Real.log x * (-(17 : ℝ) / 7)) + b * (Real.log y * (-(17 : ℝ) / 7))) :=
    Real.exp_le_exp.mpr hmul
  have hexp2 : Real.exp (a * (Real.log x * (-(17 : ℝ) / 7)) +
        b * (Real.log y * (-(17 : ℝ) / 7))) ≤
      a * Real.exp (Real.log x * (-(17 : ℝ) / 7)) +
        b * Real.exp (Real.log y * (-(17 : ℝ) / 7)) := by
    simpa [smul_eq_mul] using
      convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  rw [Real.rpow_def_of_pos hxy, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy]
  exact hexp1.trans hexp2

private lemma two_mul_three_quarters_rpow_le_one :
    2 * ((3 : ℝ) / 4) ^ ((17 : ℝ) / 7) ≤ 1 := by
  set val : ℝ := 2 * ((3 : ℝ) / 4) ^ ((17 : ℝ) / 7)
  have hval_nonneg : 0 ≤ val := by positivity
  have hpow7 : val ^ 7 ≤ 1 := by
    have hrpow : (((3 : ℝ) / 4) ^ ((17 : ℝ) / 7)) ^ (7 : ℕ) = ((3 : ℝ) / 4) ^ (17 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hexp : (17 : ℝ) / 7 * (7 : ℕ) = (17 : ℕ) := by norm_num
      rw [hexp, Real.rpow_natCast]
    calc
      val ^ 7 = (2 : ℝ) ^ 7 * (((3 : ℝ) / 4) ^ ((17 : ℝ) / 7)) ^ (7 : ℕ) := by
        simp [val, mul_pow]
      _ = (2 : ℝ) ^ 7 * ((3 : ℝ) / 4) ^ (17 : ℕ) := by rw [hrpow]
      _ ≤ 1 := by norm_num
  by_contra hgt
  push Not at hgt
  have hgt7 : 1 < val ^ 7 := one_lt_pow₀ hgt (by decide)
  linarith

private lemma branching_convex_step {d : ℕ} (hd : 1 ≤ d) {u₁ u₂ : ℝ}
    (hsum : (1 / 2 : ℝ) * u₁ + (1 / (2 : ℝ) ^ (d + 1)) * u₂ = 1)
    (hle : u₁ ≤ u₂)
    (hupper : (1 / (2 : ℝ) ^ (d + 1)) * u₂ ≤ (1 / 2 - 1 / (2 : ℝ) ^ (d + 1)) * u₁) :
    u₁ ^ (-(17 : ℝ) / 7) + u₂ ^ (-(17 : ℝ) / 7) ≤ 1 := by
  set ε : ℝ := 1 / (2 : ℝ) ^ (d + 1)
  have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
    have : (2 : ℕ) ^ 2 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast this
  have hε_pos : 0 < ε := by positivity
  have hε_le_quarter : ε ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set L : ℝ := 1 / (1 - ε)
  set R : ℝ := 1 / (1 / 2 + ε)
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hhalfε_pos : 0 < 1 / 2 + ε := by linarith
  have hL_pos : 0 < L := div_pos one_pos h1mε_pos
  have hR_pos : 0 < R := div_pos one_pos hhalfε_pos
  have hL_le_u₁ : L ≤ u₁ := by
    have h1 : 1 ≤ (1 - ε) * u₁ := by linarith
    rwa [div_le_iff₀ h1mε_pos, mul_comm]
  have hu₁_le_R : u₁ ≤ R := by
    have h1 : (1 / 2 + ε) * u₁ ≤ 1 := by nlinarith
    rwa [le_div_iff₀ hhalfε_pos, mul_comm]
  let w : ℝ → ℝ := fun u ↦ (1 - (1 / 2 : ℝ) * u) / ε
  have hu₂_eq : u₂ = w u₁ := by
    dsimp only [w]
    rw [eq_div_iff hε_pos.ne']
    linarith
  have hwR_eq : w R = R := by
    dsimp only [w, R]
    field_simp
    ring
  have hR_bound : R ^ (-(17 : ℝ) / 7) + (w R) ^ (-(17 : ℝ) / 7) ≤ 1 := by
    rw [hwR_eq, ← two_mul, rpow_neg_seventeen_div_seven_eq_inv hR_pos]
    have hRinv : R⁻¹ = 1 / 2 + ε := by dsimp only [R]; rw [one_div, inv_inv]
    rw [hRinv]
    have hle_34 : 1 / 2 + ε ≤ 3 / 4 := by linarith
    have hrpow : (1 / 2 + ε) ^ ((17 : ℝ) / 7) ≤ ((3 : ℝ) / 4) ^ ((17 : ℝ) / 7) :=
      Real.rpow_le_rpow hhalfε_pos.le hle_34 (by positivity)
    linarith [two_mul_three_quarters_rpow_le_one]
  have hwL_pos : 0 < w L := by
    dsimp only [w, L]
    have hnum : 1 - (1 / 2 : ℝ) * (1 / (1 - ε)) = (1 - 2 * ε) / (2 * (1 - ε)) := by
      field_simp
      ring
    rw [hnum]
    have h1m2ε : 0 < 1 - 2 * ε := by linarith
    positivity
  have hL_bound : L ^ (-(17 : ℝ) / 7) + (w L) ^ (-(17 : ℝ) / 7) ≤ 1 := by
    rcases eq_or_lt_of_le hd with rfl | hd2
    · have hε1 : ε = 1 / 4 := by norm_num [ε]
      have hLR : L = R := by simp [L, R, hε1]; norm_num
      rwa [hLR]
    · have hpow8 : (8 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
        have : (2 : ℕ) ^ 3 ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      have hε_le_eighth : ε ≤ 1 / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hLinv : L⁻¹ = 1 - ε := by dsimp only [L]; rw [one_div, inv_inv]
      have hL_term : L ^ (-(17 : ℝ) / 7) ≤ (1 - ε) ^ 2 := by
        rw [rpow_neg_seventeen_div_seven_eq_inv hL_pos, hLinv]
        exact rpow_seventeen_div_seven_le_sq h1mε_pos (by linarith)
      have hwLinv_eq : (w L)⁻¹ = 2 * ε * (1 - ε) / (1 - 2 * ε) := by
        dsimp only [w, L]
        field_simp
        ring
      have h1m2ε_ge : 3 / 4 ≤ 1 - 2 * ε := by linarith
      have hwLinv_pos : 0 < (w L)⁻¹ := inv_pos.mpr hwL_pos
      have hwLinv_le : (w L)⁻¹ ≤ (8 / 3 : ℝ) * ε := by
        rw [hwLinv_eq, div_le_iff₀ (by linarith)]
        nlinarith
      have h83ε_pos : 0 < (8 / 3 : ℝ) * ε := by positivity
      have h83ε_le_one : (8 / 3 : ℝ) * ε ≤ 1 := by linarith
      have hwL_term : (w L) ^ (-(17 : ℝ) / 7) ≤ ((8 / 3 : ℝ) * ε) ^ 2 := by
        rw [rpow_neg_seventeen_div_seven_eq_inv hwL_pos]
        calc
          ((w L)⁻¹) ^ ((17 : ℝ) / 7) ≤ ((8 / 3 : ℝ) * ε) ^ ((17 : ℝ) / 7) :=
            Real.rpow_le_rpow hwLinv_pos.le hwLinv_le (by positivity)
          _ ≤ ((8 / 3 : ℝ) * ε) ^ 2 :=
            rpow_seventeen_div_seven_le_sq h83ε_pos h83ε_le_one
      nlinarith
  rcases eq_or_lt_of_le (hL_le_u₁.trans hu₁_le_R) with hLR | hLR_lt
  · have hu₁L : u₁ = L := le_antisymm (hu₁_le_R.trans_eq hLR.symm) hL_le_u₁
    rw [hu₂_eq, hu₁L]
    exact hL_bound
  · set t : ℝ := (u₁ - L) / (R - L)
    have hRL_pos : 0 < R - L := sub_pos.mpr hLR_lt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hL_le_u₁) hRL_pos.le
    have h1mt0 : 0 ≤ 1 - t := by
      have : 1 - t = (R - u₁) / (R - L) := by
        dsimp only [t]
        field_simp
        ring
      rw [this]
      exact div_nonneg (sub_nonneg.mpr hu₁_le_R) hRL_pos.le
    have hcomb_u₁ : (1 - t) * L + t * R = u₁ := by
      dsimp only [t]
      field_simp
      ring
    have hcomb_w : (1 - t) * w L + t * w R = w u₁ := by
      dsimp only [w]
      rw [← hcomb_u₁]
      field_simp
      ring
    have hwR_pos : 0 < w R := by
      rw [hwR_eq]
      exact hR_pos
    have hc1 := rpow_neg_seventeen_div_seven_convex hL_pos hR_pos h1mt0 ht0 (sub_add_cancel 1 t)
    have hc2 := rpow_neg_seventeen_div_seven_convex hwL_pos hwR_pos h1mt0 ht0
      (sub_add_cancel 1 t)
    rw [hcomb_u₁] at hc1
    rw [hcomb_w, hwR_eq] at hc2
    rw [hwR_eq] at hR_bound
    rw [hu₂_eq]
    nlinarith

/-- **Maximum-Degree Branching Bound on Binary Ones**: for every finite simple graph $H$,
$\mathrm{binOnes}(\mathrm{indepCount}(H)) \le (2^{|V(H)|} / \mathrm{indepCount}(H))^{17/7}$. -/
theorem binOnes_indepCount_le.{u} {V : Type u} [Fintype V] (H : SimpleGraph V) :
    (binOnes (indepCount H) : ℝ) ≤
      ((2 ^ Fintype.card V : ℝ) / (indepCount H : ℝ)) ^ ((17 : ℝ) / 7) := by
  suffices ∀ (n : ℕ) {W : Type u} [Fintype W] (G : SimpleGraph W), Fintype.card W = n →
      (binOnes (indepCount G) : ℝ) ≤
        ((2 ^ n : ℝ) / (indepCount G : ℝ)) ^ ((17 : ℝ) / 7) from
    this (Fintype.card V) H rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G hn
    classical
    by_cases hbot : G = ⊥
    · subst hbot
      rw [indepCount_bot, hn, binOnes_two_pow, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
        div_self (by positivity), Real.one_rpow]
    · have hex_edge : ∃ u₀ w₀ : W, G.Adj u₀ w₀ := by
        by_contra hno
        push Not at hno
        apply hbot
        ext x y
        simp [hno x y]
      obtain ⟨u₀, w₀, hadj₀⟩ := hex_edge
      obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image Finset.univ (fun x : W ↦ G.degree x)
        ⟨u₀, Finset.mem_univ u₀⟩
      set d : ℕ := G.degree v
      have hd_pos : 1 ≤ d := by
        have hw₀_mem : w₀ ∈ G.neighborFinset u₀ := (G.mem_neighborFinset u₀ w₀).mpr hadj₀
        have hdeg_u₀ : 1 ≤ G.degree u₀ := by
          rw [← G.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨w₀, hw₀_mem⟩
        exact hdeg_u₀.trans (hv_max u₀ (Finset.mem_univ u₀))
      let U₁ : Finset W := Finset.univ.erase v
      let U₂ : Finset W := U₁ \ G.neighborFinset v
      have hN_sub_U₁ : G.neighborFinset v ⊆ U₁ := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v x).mp hx).ne', Finset.mem_univ x⟩
      have hcard_U₁ : #U₁ = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hn]
      have hd_le : d ≤ n - 1 := by
        calc
          d = #(G.neighborFinset v) := (G.card_neighborFinset_eq_degree v).symm
          _ ≤ #U₁ := Finset.card_le_card hN_sub_U₁
          _ = n - 1 := hcard_U₁
      have hdn : d + 1 ≤ n := by
        have hn1 : 1 ≤ n := by
          rw [← hn]
          exact Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      have hcard_U₂ : #U₂ = n - 1 - d := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hN_sub_U₁,
          G.card_neighborFinset_eq_degree, hcard_U₁]
      let H₁ : SimpleGraph ↥(U₁ : Set W) := G.induce (U₁ : Set W)
      let H₂ : SimpleGraph ↥(U₂ : Set W) := G.induce (U₂ : Set W)
      have hfcard_U₁ : Fintype.card ↥(U₁ : Set W) = n - 1 := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe),
          Fintype.card_coe, hcard_U₁]
      have hfcard_U₂ : Fintype.card ↥(U₂ : Set W) = n - 1 - d := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe),
          Fintype.card_coe, hcard_U₂]
      have hsum_nat : indepCount G = indepCount H₁ + indepCount H₂ :=
        indepCount_eq_add_induce_erase G v
      have hrel1_nat : indepCount H₁ ≤ 2 ^ d * indepCount H₂ := by
        rw [indepCount_induce_eq_card_indepPowerset, indepCount_induce_eq_card_indepPowerset]
        have hinter : U₁ ∩ G.neighborFinset v = G.neighborFinset v :=
          Finset.inter_eq_right.mpr hN_sub_U₁
        have h := card_indepPowerset_le_two_pow_inter_mul G U₁ (G.neighborFinset v)
        rwa [hinter, G.card_neighborFinset_eq_degree] at h
      have hrel2_nat : 2 ^ d * indepCount H₂ ≤ (2 ^ d - 1) * indepCount H₁ := by
        obtain ⟨w, hwN⟩ := Finset.card_pos.mp
          (by rw [G.card_neighborFinset_eq_degree]; omega : 0 < #(G.neighborFinset v))
        have hw_adj : G.Adj v w := (G.mem_neighborFinset v w).mp hwN
        have hw_U₁ : w ∈ U₁ := hN_sub_U₁ hwN
        let Sw : Finset W := insert w (G.neighborFinset w)
        let U₃ : Finset W := U₁ \ Sw
        have hU₃_eq : U₃ = (U₁.erase w) \ G.neighborFinset w := by
          ext x
          simp only [U₃, Sw, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, h1⟩, h3⟩, fun ⟨⟨h2, h1⟩, h3⟩ ↦ ⟨h1, h2, h3⟩⟩
        let A := indepPowerset G U₂
        let B := (indepPowerset G U₁).filter fun s ↦ w ∈ s
        have hA_sub : A ⊆ indepPowerset G U₁ := by
          intro s hs
          simp only [A, indepPowerset, Finset.mem_filter, Finset.mem_powerset] at hs ⊢
          exact ⟨hs.1.trans Finset.sdiff_subset, hs.2⟩
        have hB_sub : B ⊆ indepPowerset G U₁ := Finset.filter_subset _ _
        have hAB_disj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro s hsA hsB
          simp only [A, B, indepPowerset, Finset.mem_filter, Finset.mem_powerset] at hsA hsB
          have hw_sdiff := hsA.1 hsB.2
          exact (Finset.mem_sdiff.mp hw_sdiff).2 hwN
        have hAB_le : #A + #B ≤ #(indepPowerset G U₁) := by
          rw [← Finset.card_union_of_disjoint hAB_disj]
          exact Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
        have hsplit_w := card_indepPowerset_erase_add G hw_U₁
        have hsplit_filter := (Finset.card_filter_add_card_filter_not (s := indepPowerset G U₁)
          (p := fun s : Finset W ↦ w ∈ s)).symm
        have hnotw : #((indepPowerset G U₁).filter fun s ↦ w ∉ s) =
            #(indepPowerset G (U₁.erase w)) := by
          congr 1
          ext s
          simp only [indepPowerset, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun ⟨⟨hsU, hsI⟩, hwn⟩ ↦ ⟨fun x hx ↦ Finset.mem_erase.mpr
            ⟨fun hxw ↦ hwn (hxw ▸ hx), hsU hx⟩, hsI⟩,
            fun ⟨hsU, hsI⟩ ↦ ⟨⟨hsU.trans (Finset.erase_subset w U₁), hsI⟩,
              fun hws ↦ (Finset.mem_erase.mp (hsU hws)).1 rfl⟩⟩
        have hB_card : #B = #(indepPowerset G U₃) := by
          change #((indepPowerset G U₁).filter fun s ↦ w ∈ s) = #(indepPowerset G U₃)
          rw [hU₃_eq]
          omega
        have hinter_sub : U₁ ∩ Sw ⊆ insert w ((G.neighborFinset w).erase v) := by
          intro x hx
          obtain ⟨hxU₁, hxSw⟩ := Finset.mem_inter.mp hx
          have hxv : x ≠ v := (Finset.mem_erase.mp hxU₁).1
          rcases Finset.mem_insert.mp hxSw with hxw | hxNw
          · subst hxw
            exact Finset.mem_insert_self x _
          · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxv, hxNw⟩)
        have hv_Nw : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hw_adj.symm
        have hcard_inter_le : #(U₁ ∩ Sw) ≤ d := by
          have hdeg_w : G.degree w ≤ d := hv_max w (Finset.mem_univ w)
          have hdeg_w_pos : 1 ≤ G.degree w := by
            rw [← G.card_neighborFinset_eq_degree]
            exact Finset.card_pos.mpr ⟨v, hv_Nw⟩
          calc
            #(U₁ ∩ Sw) ≤ #(insert w ((G.neighborFinset w).erase v)) :=
              Finset.card_le_card hinter_sub
            _ ≤ #((G.neighborFinset w).erase v) + 1 := Finset.card_insert_le _ _
            _ = G.degree w - 1 + 1 := by
                rw [Finset.card_erase_of_mem hv_Nw, G.card_neighborFinset_eq_degree]
            _ ≤ d := by omega
        have hfib_w : #(indepPowerset G U₁) ≤ 2 ^ d * #(indepPowerset G U₃) := by
          calc
            #(indepPowerset G U₁) ≤ 2 ^ #(U₁ ∩ Sw) * #(indepPowerset G U₃) :=
              card_indepPowerset_le_two_pow_inter_mul G U₁ Sw
            _ ≤ 2 ^ d * #(indepPowerset G U₃) :=
              Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hcard_inter_le)
        rw [indepCount_induce_eq_card_indepPowerset, indepCount_induce_eq_card_indepPowerset]
        change 2 ^ d * #A ≤ (2 ^ d - 1) * #(indepPowerset G U₁)
        rw [hB_card] at hAB_le
        have h2d_pos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
        have hmul_AB : 2 ^ d * #A + 2 ^ d * #(indepPowerset G U₃) ≤
            2 ^ d * #(indepPowerset G U₁) := by
          rw [← mul_add]
          exact Nat.mul_le_mul_left (2 ^ d) hAB_le
        have hsub_mul : (2 ^ d - 1) * #(indepPowerset G U₁) + #(indepPowerset G U₁) =
            2 ^ d * #(indepPowerset G U₁) := by
          calc
            (2 ^ d - 1) * #(indepPowerset G U₁) + #(indepPowerset G U₁)
              = ((2 ^ d - 1) + 1) * #(indepPowerset G U₁) := by ring
            _ = 2 ^ d * #(indepPowerset G U₁) := by rw [Nat.sub_add_cancel h2d_pos]
        omega
      have hih₁ := ih (n - 1) (by omega) H₁ hfcard_U₁
      have hih₂ := ih (n - 1 - d) (by omega) H₂ hfcard_U₂
      have hbin_le : (binOnes (indepCount G) : ℝ) ≤
          (binOnes (indepCount H₁) : ℝ) + (binOnes (indepCount H₂) : ℝ) := by
        rw [hsum_nat]
        exact_mod_cast binOnes_add_le (indepCount H₁) (indepCount H₂)
      set I : ℝ := (indepCount G : ℝ)
      set I₁ : ℝ := (indepCount H₁ : ℝ)
      set I₂ : ℝ := (indepCount H₂ : ℝ)
      have hI_pos : 0 < I := Nat.cast_pos.mpr (indepCount_pos G)
      have hI₁_pos : 0 < I₁ := Nat.cast_pos.mpr (indepCount_pos H₁)
      have hI₂_pos : 0 < I₂ := Nat.cast_pos.mpr (indepCount_pos H₂)
      have hI_eq : I = I₁ + I₂ := by
        dsimp only [I, I₁, I₂]
        exact_mod_cast hsum_nat
      have hrel1 : I₁ ≤ (2 : ℝ) ^ d * I₂ := by
        dsimp only [I₁, I₂]
        exact_mod_cast hrel1_nat
      have hrel2 : (2 : ℝ) ^ d * I₂ ≤ ((2 : ℝ) ^ d - 1) * I₁ := by
        dsimp only [I₁, I₂]
        have h2d_ge : (1 : ℕ) ≤ 2 ^ d := Nat.one_le_two_pow
        have hcast : ((2 ^ d - 1 : ℕ) : ℝ) = (2 : ℝ) ^ d - 1 := by
          rw [Nat.cast_sub h2d_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hrel2_nat
      set u₁ : ℝ := 2 * I₁ / I
      set u₂ : ℝ := (2 : ℝ) ^ (d + 1) * I₂ / I
      have hu₁_pos : 0 < u₁ := by positivity
      have hu₂_pos : 0 < u₂ := by positivity
      have hsum_u : (1 / 2 : ℝ) * u₁ + (1 / (2 : ℝ) ^ (d + 1)) * u₂ = 1 := by
        dsimp only [u₁, u₂]
        have h2d1_ne : (2 : ℝ) ^ (d + 1) ≠ 0 := by positivity
        field_simp
        linarith
      have hle_u : u₁ ≤ u₂ := by
        dsimp only [u₁, u₂]
        rw [div_le_div_iff_of_pos_right hI_pos, pow_succ']
        linarith
      have hupper_u : (1 / (2 : ℝ) ^ (d + 1)) * u₂ ≤
          (1 / 2 - 1 / (2 : ℝ) ^ (d + 1)) * u₁ := by
        dsimp only [u₁, u₂]
        have h2d1_pos : (0 : ℝ) < (2 : ℝ) ^ (d + 1) := by positivity
        rw [pow_succ'] at *
        field_simp
        linarith
      have hconv := branching_convex_step hd_pos hsum_u hle_u hupper_u
      have hpow_n1 : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        have hn_eq : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn_eq, pow_succ']
      have hpow_nd : (2 : ℝ) ^ n = (2 : ℝ) ^ (d + 1) * (2 : ℝ) ^ (n - 1 - d) := by
        have hn_eq : n = (d + 1) + (n - 1 - d) := by omega
        conv_lhs => rw [hn_eq, pow_add]
      have hterm₁ : ((2 ^ (n - 1) : ℝ) / I₁) ^ ((17 : ℝ) / 7) =
          ((2 ^ n : ℝ) / I) ^ ((17 : ℝ) / 7) * u₁ ^ (-(17 : ℝ) / 7) := by
        rw [rpow_neg_seventeen_div_seven_eq_inv hu₁_pos,
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        dsimp only [u₁]
        rw [hpow_n1]
        field_simp
      have hterm₂ : ((2 ^ (n - 1 - d) : ℝ) / I₂) ^ ((17 : ℝ) / 7) =
          ((2 ^ n : ℝ) / I) ^ ((17 : ℝ) / 7) * u₂ ^ (-(17 : ℝ) / 7) := by
        rw [rpow_neg_seventeen_div_seven_eq_inv hu₂_pos,
          ← Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        dsimp only [u₂]
        rw [hpow_nd]
        field_simp
      calc
        (binOnes (indepCount G) : ℝ)
          ≤ (binOnes (indepCount H₁) : ℝ) + (binOnes (indepCount H₂) : ℝ) := hbin_le
        _ ≤ ((2 ^ (n - 1) : ℝ) / I₁) ^ ((17 : ℝ) / 7) +
            ((2 ^ (n - 1 - d) : ℝ) / I₂) ^ ((17 : ℝ) / 7) := add_le_add hih₁ hih₂
        _ = ((2 ^ n : ℝ) / I) ^ ((17 : ℝ) / 7) *
            (u₁ ^ (-(17 : ℝ) / 7) + u₂ ^ (-(17 : ℝ) / 7)) := by
            rw [hterm₁, hterm₂, mul_add]
        _ ≤ ((2 ^ n : ℝ) / I) ^ ((17 : ℝ) / 7) * 1 :=
            mul_le_mul_of_nonneg_left hconv (by positivity)
        _ = ((2 ^ n : ℝ) / I) ^ ((17 : ℝ) / 7) := mul_one _

/-- **Complement Dual Binary-Ones Bound**: for every finite simple graph $G$,
$\mathrm{binOnes}(\gamma(G)) \le (2^{|V(G)|} / \gamma(G))^{17/7}$. -/
theorem binOnes_cliqueCount_le.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) :
    (binOnes (cliqueCount G) : ℝ) ≤
      ((2 ^ Fintype.card V : ℝ) / (cliqueCount G : ℝ)) ^ ((17 : ℝ) / 7) := by
  rw [← indepCount_compl]
  exact binOnes_indepCount_le Gᶜ

/-! ### 4. Erdős–Erné Asymptotic Upper Bound on $|\Gamma(n)|$ -/

/-- For every $n$, the set $\Gamma(n)$ of attainable clique counts is nonempty and finite, so
`Nat.card (cliqueCountRange n)` is strictly positive. -/
theorem card_cliqueCountRange_pos (n : ℕ) : 0 < Nat.card (cliqueCountRange n) := by
  have : Finite (cliqueCountRange n) := (cliqueCountRange_finite n).to_subtype
  have : Nonempty (cliqueCountRange n) := ⟨⟨n + 1, add_one_mem_cliqueCountRange n⟩⟩
  exact Nat.card_pos

/-- `Set.ncard` companion to `card_cliqueCountRange_pos`. -/
theorem ncard_cliqueCountRange_pos (n : ℕ) : 0 < (cliqueCountRange n).ncard := by
  rw [Set.ncard_def]
  exact card_cliqueCountRange_pos n

private lemma two_rpow_mul_logb {x : ℝ} (hx : 0 < x) (c : ℝ) :
    (2 : ℝ) ^ (c * Real.logb 2 x) = x ^ c := by
  rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hx]

private lemma three_halves_mul_two_rpow_neg_lt_one :
    (3 / 2 : ℝ) * (2 : ℝ) ^ (-(17 : ℝ) / 20) < 1 := by
  set r : ℝ := (3 / 2 : ℝ) * (2 : ℝ) ^ (-(17 : ℝ) / 20)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr20 : r ^ 20 < 1 := by
    have hrpow : ((2 : ℝ) ^ (-(17 : ℝ) / 20)) ^ (20 : ℕ) = ((2 : ℝ) ^ (17 : ℕ))⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : -(17 : ℝ) / 20 * (20 : ℕ) = -((17 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    calc
      r ^ 20 = (3 / 2 : ℝ) ^ 20 * ((2 : ℝ) ^ (-(17 : ℝ) / 20)) ^ (20 : ℕ) := by
        simp [r, mul_pow]
      _ = (3 / 2 : ℝ) ^ 20 * ((2 : ℝ) ^ (17 : ℕ))⁻¹ := by rw [hrpow]
      _ < 1 := by norm_num
  by_contra hge
  push Not at hge
  have h1le : 1 ≤ r ^ 20 := one_le_pow₀ hge
  linarith

private lemma card_cliqueCountRange_le_split {n : ℕ} (hn_pos : 1 ≤ n)
    (hβ : (n : ℝ) ^ ((0.405 : ℝ) * (17 / 7)) ≤ ((n / 10 : ℕ) : ℝ)) :
    (Nat.card (cliqueCountRange n) : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) - 0.405 * Real.logb 2 (n : ℝ)) + 1 +
        (2 : ℝ) ^ (n / 10 : ℕ) * ((3 : ℝ) / 2) ^ n := by
  let R := (cliqueCountRange_finite n).toFinset
  have hcard_R : Nat.card (cliqueCountRange n) = #R := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ (Set.Finite.mem_toFinset _).symm)
  set M : ℝ := (2 : ℝ) ^ ((n : ℝ) - 0.405 * Real.logb 2 (n : ℝ))
  have hM_pos : 0 < M := by positivity
  let A : Finset ℕ := Finset.Icc 1 ⌊M⌋₊
  let B : Finset ℕ := {2 ^ n}
  let C : Finset ℕ := (Finset.range (2 ^ n)).filter fun k ↦ binOnes k ≤ n / 10
  have hsub : R ⊆ A ∪ B ∪ C := by
    intro k hk
    have hk_mem : k ∈ cliqueCountRange n := (Set.Finite.mem_toFinset _).mp hk
    have hk_Icc := cliqueCountRange_subset_Icc n hk_mem
    simp only [Set.mem_Icc] at hk_Icc
    simp only [Finset.mem_union]
    by_cases hkM : (k : ℝ) ≤ M
    · refine Or.inl (Or.inl ?_)
      simp only [A, Finset.mem_Icc]
      exact ⟨by omega, Nat.le_floor hkM⟩
    · push Not at hkM
      rcases eq_or_lt_of_le hk_Icc.2 with rfl | hk_lt
      · exact Or.inl (Or.inr (Finset.mem_singleton_self _))
      · refine Or.inr ?_
        simp only [C, Finset.mem_filter, Finset.mem_range]
        refine ⟨hk_lt, ?_⟩
        obtain ⟨G, rfl⟩ := mem_cliqueCountRange_iff.mp hk_mem
        have hbin := binOnes_cliqueCount_le G
        rw [Fintype.card_fin] at hbin
        have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have hratio_le : (2 ^ n : ℝ) / (cliqueCount G : ℝ) ≤ (n : ℝ) ^ (0.405 : ℝ) := by
          have hdiv : (2 ^ n : ℝ) / (cliqueCount G : ℝ) ≤ (2 ^ n : ℝ) / M :=
            div_le_div_of_nonneg_left (by positivity) hM_pos hkM.le
          have h2M : (2 ^ n : ℝ) / M = (n : ℝ) ^ (0.405 : ℝ) := by
            dsimp only [M]
            rw [← Real.rpow_natCast (2 : ℝ) n,
              ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
            have hexp : (n : ℝ) - ((n : ℝ) - 0.405 * Real.logb 2 (n : ℝ)) =
                0.405 * Real.logb 2 (n : ℝ) := by ring
            rw [hexp, two_rpow_mul_logb hn_cast_pos]
          exact hdiv.trans_eq h2M
        have hbin_le_n : (binOnes (cliqueCount G) : ℝ) ≤ ((n / 10 : ℕ) : ℝ) := by
          calc
            (binOnes (cliqueCount G) : ℝ)
              ≤ ((2 ^ n : ℝ) / (cliqueCount G : ℝ)) ^ ((17 : ℝ) / 7) := hbin
            _ ≤ ((n : ℝ) ^ (0.405 : ℝ)) ^ ((17 : ℝ) / 7) :=
              Real.rpow_le_rpow (by positivity) hratio_le (by positivity)
            _ = (n : ℝ) ^ ((0.405 : ℝ) * (17 / 7)) := by
              rw [← Real.rpow_mul hn_cast_pos.le]
            _ ≤ ((n / 10 : ℕ) : ℝ) := hβ
        exact_mod_cast hbin_le_n
  have hcard_union : #R ≤ #A + #B + #C := by
    calc
      #R ≤ #(A ∪ B ∪ C) := Finset.card_le_card hsub
      _ ≤ #(A ∪ B) + #C := Finset.card_union_le _ _
      _ ≤ #A + #B + #C := Nat.add_le_add_right (Finset.card_union_le A B) #C
  have hA_le : (#A : ℝ) ≤ M := by
    have hcard_A : #A = ⌊M⌋₊ := by simp [A]
    rw [hcard_A]
    exact Nat.floor_le hM_pos.le
  have hB_le : (#B : ℝ) = 1 := by simp [B]
  have hC_le : (#C : ℝ) ≤ (2 : ℝ) ^ (n / 10 : ℕ) * ((3 : ℝ) / 2) ^ n :=
    card_filter_binOnes_le n (n / 10)
  rw [hcard_R]
  have hcast_union : (#R : ℝ) ≤ (#A : ℝ) + (#B : ℝ) + (#C : ℝ) := by
    exact_mod_cast hcard_union
  linarith

/-- **Erdős–Erné Upper Bound**: the number $|\Gamma(n)|$ of distinct clique counts attainable by
$n$-vertex simple graphs satisfies $|\Gamma(n)| = o(2^{n - 0.4 \log_2 n})$ as $n \to \infty$. -/
theorem card_cliqueCountRange_isLittleO :
    (fun n : ℕ ↦ (Nat.card (cliqueCountRange n) : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) - 0.4 * Real.logb 2 (n : ℝ))) := by
  let T : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ ((n : ℝ) - 0.4 * Real.logb 2 (n : ℝ))
  have hT_pos : ∀ n : ℕ, 0 < T n := fun n ↦ by positivity
  rw [Asymptotics.isLittleO_iff_tendsto'
    (Filter.Eventually.of_forall fun n hn ↦ False.elim ((hT_pos n).ne' hn))]
  set r₁ : ℝ := ((2 : ℝ) ^ ((19 : ℝ) / 20))⁻¹
  set r₂ : ℝ := (3 / 2 : ℝ) * (2 : ℝ) ^ (-(17 : ℝ) / 20)
  let B : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(0.005 : ℝ)) + r₁ ^ n + r₂ ^ n
  have hr₁_nonneg : 0 ≤ r₁ := by positivity
  have hr₁_lt : r₁ < 1 := by
    dsimp only [r₁]
    rw [inv_lt_one_iff₀]
    right
    exact Real.one_lt_rpow (by norm_num) (by positivity)
  have hr₂_nonneg : 0 ≤ r₂ := by positivity
  have hr₂_lt : r₂ < 1 := three_halves_mul_two_rpow_neg_lt_one
  have hB_tendsto : Filter.Tendsto B Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(0.005 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 0.005)).comp tendsto_natCast_atTop_atTop
    have ht2 : Filter.Tendsto (fun n : ℕ ↦ r₁ ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr₁_nonneg hr₁_lt
    have ht3 : Filter.Tendsto (fun n : ℕ ↦ r₂ ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr₂_nonneg hr₂_lt
    simpa [B] using (ht1.add ht2).add ht3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB_tendsto
    (Filter.Eventually.of_forall fun n ↦ div_nonneg (Nat.cast_nonneg _) (hT_pos n).le) ?_
  set β : ℝ := (0.405 : ℝ) * (17 / 7)
  have hβ_sub_neg : 0 < 1 - β := by norm_num [β]
  have ht_beta : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - β))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hβ_sub_neg).comp tendsto_natCast_atTop_atTop
  have hev_beta : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ (-(1 - β)) < (1 : ℝ) / 20 :=
    ht_beta.eventually (gt_mem_nhds (by positivity))
  have hev_log : ∀ᶠ n : ℕ in Filter.atTop,
      ‖Real.logb 2 (n : ℝ)‖ ≤ ((1 : ℝ) / 8) * ‖(n : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually
      ((Real.isLittleO_logb_id_atTop (b := 2)).bound (by positivity : (0 : ℝ) < 1 / 8))
  filter_upwards [Filter.eventually_ge_atTop 20, hev_beta, hev_log] with n hn20 hbeta_lt hlog_le
  have hn_pos : 1 ≤ n := by omega
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hβ_bound : (n : ℝ) ^ β ≤ ((n / 10 : ℕ) : ℝ) := by
    have h1 : (n : ℝ) ^ β = (n : ℝ) * (n : ℝ) ^ (-(1 - β)) := by
      calc
        (n : ℝ) ^ β = (n : ℝ) ^ ((1 : ℝ) + (-(1 - β))) := by congr 1; ring
        _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 - β)) := Real.rpow_add hn_cast_pos _ _
        _ = (n : ℝ) * (n : ℝ) ^ (-(1 - β)) := by rw [Real.rpow_one]
    have h2 : (n : ℝ) / 20 ≤ ((n / 10 : ℕ) : ℝ) := by
      have hdiv : n ≤ 20 * (n / 10) := by omega
      have hcast : (n : ℝ) ≤ 20 * ((n / 10 : ℕ) : ℝ) := by exact_mod_cast hdiv
      linarith
    rw [h1]
    nlinarith
  have hsplit := card_cliqueCountRange_le_split hn_pos hβ_bound
  have hlog_bound : 0.4 * Real.logb 2 (n : ℝ) ≤ (n : ℝ) / 20 := by
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hn_pos)
    rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hn_cast_pos.le] at hlog_le
    linarith
  have hT_lower : ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ n ≤ T n := by
    dsimp only [T]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hterm1 : (2 : ℝ) ^ ((n : ℝ) - 0.405 * Real.logb 2 (n : ℝ)) / T n =
      (n : ℝ) ^ (-(0.005 : ℝ)) := by
    dsimp only [T]
    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    have hexp : ((n : ℝ) - 0.405 * Real.logb 2 (n : ℝ)) -
        ((n : ℝ) - 0.4 * Real.logb 2 (n : ℝ)) = -(0.005 : ℝ) * Real.logb 2 (n : ℝ) := by ring
    rw [hexp, two_rpow_mul_logb hn_cast_pos]
  have hterm2 : 1 / T n ≤ r₁ ^ n := by
    calc
      1 / T n ≤ 1 / ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ n :=
        one_div_le_one_div_of_le (by positivity) hT_lower
      _ = r₁ ^ n := by simp [r₁, inv_pow]
  have hterm3 : (2 : ℝ) ^ (n / 10 : ℕ) * ((3 : ℝ) / 2) ^ n / T n ≤ r₂ ^ n := by
    have h2div : (2 : ℝ) ^ (n / 10 : ℕ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ n := by
      rw [← Real.rpow_natCast (2 : ℝ) (n / 10), ← Real.rpow_natCast (_ ^ _),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hdiv_le : 10 * (n / 10) ≤ n := Nat.mul_div_le n 10
      have hcast : 10 * ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv_le
      linarith
    have hr₂_pow : ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ n * ((3 : ℝ) / 2) ^ n /
        ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ n = r₂ ^ n := by
      rw [← mul_pow, ← div_pow]
      congr 1
      dsimp only [r₂]
      rw [mul_div_right_comm, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      norm_num
      ring
    calc
      (2 : ℝ) ^ (n / 10 : ℕ) * ((3 : ℝ) / 2) ^ n / T n
        ≤ ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ n * ((3 : ℝ) / 2) ^ n / T n := by
          gcongr
      _ ≤ ((2 : ℝ) ^ ((1 : ℝ) / 10)) ^ n * ((3 : ℝ) / 2) ^ n /
          ((2 : ℝ) ^ ((19 : ℝ) / 20)) ^ n :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hT_lower
      _ = r₂ ^ n := hr₂_pow
  calc
    (Nat.card (cliqueCountRange n) : ℝ) / T n
      ≤ ((2 : ℝ) ^ ((n : ℝ) - 0.405 * Real.logb 2 (n : ℝ)) + 1 +
          (2 : ℝ) ^ (n / 10 : ℕ) * ((3 : ℝ) / 2) ^ n) / T n :=
        div_le_div_of_nonneg_right hsplit (hT_pos n).le
    _ = (2 : ℝ) ^ ((n : ℝ) - 0.405 * Real.logb 2 (n : ℝ)) / T n + 1 / T n +
        (2 : ℝ) ^ (n / 10 : ℕ) * ((3 : ℝ) / 2) ^ n / T n := by ring
    _ ≤ (n : ℝ) ^ (-(0.005 : ℝ)) + r₁ ^ n + r₂ ^ n := by linarith

/-- `Set.ncard` companion to `card_cliqueCountRange_isLittleO`. -/
theorem ncard_cliqueCountRange_isLittleO :
    (fun n : ℕ ↦ ((cliqueCountRange n).ncard : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (2 : ℝ) ^ ((n : ℝ) - 0.4 * Real.logb 2 (n : ℝ))) := by
  simpa [Set.ncard_def] using card_cliqueCountRange_isLittleO

/-- For all sufficiently large $n$, $|\Gamma(n)| \le 2^{n - 0.4 \log_2 n}$. -/
theorem eventually_card_cliqueCountRange_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.card (cliqueCountRange n) : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) - 0.4 * Real.logb 2 (n : ℝ)) := by
  filter_upwards [card_cliqueCountRange_isLittleO.bound zero_lt_one] with n hn
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) - 0.4 * Real.logb 2 (n : ℝ)) := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos.le, one_mul] at hn
  exact hn

/-- `Set.ncard` companion to `eventually_card_cliqueCountRange_le`. -/
theorem eventually_ncard_cliqueCountRange_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      ((cliqueCountRange n).ncard : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) - 0.4 * Real.logb 2 (n : ℝ)) := by
  simpa [Set.ncard_def] using eventually_card_cliqueCountRange_le

/-- Base-$2$ logarithmic form of the Erdős–Erné upper bound: for all sufficiently large $n$,
$\log_2 |\Gamma(n)| \le n - 0.4 \log_2 n$. -/
theorem eventually_logb_card_cliqueCountRange_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 (Nat.card (cliqueCountRange n) : ℝ) ≤
        (n : ℝ) - 0.4 * Real.logb 2 (n : ℝ) := by
  filter_upwards [eventually_card_cliqueCountRange_le] with n hn
  have hpos : (0 : ℝ) < (Nat.card (cliqueCountRange n) : ℝ) :=
    Nat.cast_pos.mpr (card_cliqueCountRange_pos n)
  calc
    Real.logb 2 (Nat.card (cliqueCountRange n) : ℝ)
      ≤ Real.logb 2 ((2 : ℝ) ^ ((n : ℝ) - 0.4 * Real.logb 2 (n : ℝ))) :=
        Real.logb_le_logb_of_le (by norm_num) hpos hn
    _ = (n : ℝ) - 0.4 * Real.logb 2 (n : ℝ) :=
        Real.logb_rpow (by norm_num) (by norm_num)

/-- `Set.ncard` companion to `eventually_logb_card_cliqueCountRange_le`. -/
theorem eventually_logb_ncard_cliqueCountRange_le :
    ∀ᶠ n : ℕ in Filter.atTop,
      Real.logb 2 ((cliqueCountRange n).ncard : ℝ) ≤
        (n : ℝ) - 0.4 * Real.logb 2 (n : ℝ) := by
  simpa [Set.ncard_def] using eventually_logb_card_cliqueCountRange_le

end Papers.arxiv_2609_21739
