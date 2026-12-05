module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riley Brown, Istvan Miklos,
   "Fixed-Parameter Tractability of $t$-Uniform Hypergraphicality", arXiv:2606.08523 (v1),
   https://arxiv.org/abs/2606.08523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08523.Spectrum

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases

/-!
# Coefficient Bit-Length Bounds, Exponent-Bound Counterexample, and Realization Witnesses

This module formalizes the binary encoding length bounds on the integer programming coefficients
from the proof of the main FPT theorem, a compiling genuine-carrier counterexample documenting
the exponent typo in the source paper's capacity bound, and explicit mixed-class and overfull
benchmark instances under standard Lean axioms:

1. **Binomial, capacity, and binary bit-length bounds**: proves the sharp unconditional bound
   `choose_le_pow`, the uniformity-controlled coordinate bounds `choose_edgeType_le_pow_of_pos`
   and `choose_edgeType_le_max_one_pow`, capacity upper bounds `typeCapacity_le_prod_pow` and
   `typeCapacity_le_prod_pow_uniformity`, right-hand-side bit-length bounds
   `length_encodeBinaryNat_classDegRhs_le`, `length_encodeBinaryNat_classDegRhs_le_log`, and
   `length_encodeBinaryNat_classDegRhs_le_compressedInputBitSize`, and type-capacity bit-length
   bounds `length_encodeBinaryNat_typeCapacity_le` and
   `length_encodeBinaryNat_typeCapacity_le_compressedInputBitSize`.
2. **Disjoint clique union counterexample (`K_{10}^{(3)} ⊔ K_3^{(3)}`)**: constructs
   `disjointCliqueUnionClasses` and `disjointCliqueUnionHypergraph`, proves its degree sequence and
   hypergraphicality (`degree_disjointCliqueUnionHypergraph`,
   `isHypergraphical_disjointCliqueUnionClasses`), and establishes
   `exists_counterexample_proof_bound_exponent_k`.
3. **Mixed-class realization and capacity-infeasibility witnesses**: constructs
   `mixedBipartiteClasses` (`[(2, 3), (3, 2)]`) with an explicit `3`-uniform realization
   (`isHypergraphical_mixedBipartiteClasses`), and `overfullTripleClasses` (`[(4, 3)]`) satisfying
   handshaking divisibility `3 ∣ ∑ v, prescribedDegree overfullTripleClasses v` while failing
   `3`-hypergraphicality (`not_isHypergraphical_overfullTripleClasses`).

## Main declarations

- `Papers.arxiv_2606_08523.choose_le_pow`, `choose_edgeType_le_pow_of_pos`,
  `choose_edgeType_le_max_one_pow`
- `Papers.arxiv_2606_08523.typeCapacity_le_prod_pow`, `typeCapacity_le_prod_pow_uniformity`
- `Papers.arxiv_2606_08523.length_encodeBinaryNat_classDegRhs_le_compressedInputBitSize`,
  `length_encodeBinaryNat_typeCapacity_le_compressedInputBitSize`
- `Papers.arxiv_2606_08523.disjointCliqueUnionClasses`, `disjointCliqueUnionHypergraph`,
  `exists_counterexample_proof_bound_exponent_k`
- `Papers.arxiv_2606_08523.mixedBipartiteClasses`, `mixedBipartiteHypergraph`,
  `isHypergraphical_mixedBipartiteClasses`
- `Papers.arxiv_2606_08523.overfullTripleClasses`,
  `not_isHypergraphical_overfullTripleClasses`

## Source correspondence

- `sn-article.tex` (`arXiv:2606.08523v1`, Section 3,
  lines 492–508):
  - Binary bit-length bounds on `nᵢ δᵢ` and `M_x = ∏ᵢ nᵢ.choose xᵢ` (`sn-article.tex:503–506`):
    `choose_le_pow`, `choose_edgeType_le_pow_of_pos`, `choose_edgeType_le_max_one_pow`,
    `typeCapacity_le_prod_pow`, `typeCapacity_le_prod_pow_uniformity`,
    `length_encodeBinaryNat_classDegRhs_le`, `length_encodeBinaryNat_classDegRhs_le_log`,
    `length_encodeBinaryNat_classDegRhs_le_compressedInputBitSize`,
    `length_encodeBinaryNat_typeCapacity_le`,
    `length_encodeBinaryNat_typeCapacity_le_compressedInputBitSize`.

## Formalization notes

- Proof of the main theorem (`sn-article.tex`, `arXiv:2606.08523v1`,
  line 503): the text writes *"Since each $x_i \le k$, $k$ is a constant, and for all $n_i$ and
  $x_i$, $\binom{n_i}{x_i} \le n_i^{x_i}$, thus, $\binom{n_i}{x_i} \le n_i^k$ each such
  coefficient has $O(\sum_{i=1}^k \log(n_i))$ digits."* Since hyperedge types satisfy
  $\sum_{i=1}^k x_i = t$ (`sn-article.tex:383`), the coordinate upper bound is the uniformity $t$
  rather than the class count $k$, giving $x_i \le t$ and $\binom{n_i}{x_i} \le n_i^t$ (for
  $n_i \ge 1$, and $\le (\max(1, n_i))^t$ unconditionally), so the binary length of $M_x$ is
  $O(t \sum_{i=1}^k (\log n_i + 1))$, which remains polynomial in the compressed input size for
  fixed $(k, t)$. The `3`-uniform disjoint clique union $K_{10}^{(3)} \sqcup K_3^{(3)}$
  (`disjointCliqueUnionClasses`, `k = 2`, `t = 3`) satisfies all standing conventions yet has an
  active edge type with $x_0 = 3 > 2 = k$ and $\binom{10}{3} = 120 > 100 = 10^2 = 10^k$, while
  $x_0 \le 3 = t$ and $120 \le 1000 = 10^3 = 10^t$ (`exists_counterexample_proof_bound_exponent_k`).
-/

public section

namespace Papers.arxiv_2606_08523

open Finset

/-! ### Binomial, capacity, and binary bit-length bounds -/

/-- Unconditional upper bound `n.choose r ≤ n ^ r` for all `n, r : ℕ` (including `n = 0, r = 0`). -/
theorem choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r := by
  have h1 : n.choose r ≤ n.choose r * r.factorial :=
    Nat.le_mul_of_pos_right (n.choose r) (Nat.factorial_pos r)
  have h2 : n.choose r * r.factorial = n.descFactorial r :=
    (Nat.mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n r).symm
  exact h1.trans (h2 ▸ Nat.descFactorial_le_pow n r)

/-- Uniformity-controlled binomial bound: if `x ∈ edgeTypes k t` and `1 ≤ n`, then
`n.choose (x i) ≤ n ^ t`. -/
theorem choose_edgeType_le_pow_of_pos {k t : ℕ} {x : Fin k →₀ ℕ} (hx : x ∈ edgeTypes k t)
    {n : ℕ} (hn : 1 ≤ n) (i : Fin k) : n.choose (x i) ≤ n ^ t :=
  (choose_le_pow n (x i)).trans (Nat.pow_le_pow_right hn (le_of_mem_edgeTypes hx i))

/-- Unconditional uniformity-controlled binomial bound: for any `x ∈ edgeTypes k t` and `n : ℕ`,
`n.choose (x i) ≤ (max 1 n) ^ t`. -/
theorem choose_edgeType_le_max_one_pow {k t : ℕ} {x : Fin k →₀ ℕ} (hx : x ∈ edgeTypes k t)
    (n : ℕ) (i : Fin k) : n.choose (x i) ≤ (max 1 n) ^ t :=
  (Nat.choose_le_choose (x i) (le_max_right 1 n)).trans
    (choose_edgeType_le_pow_of_pos hx (le_max_left 1 n) i)

/-- Product-of-powers upper bound on the type capacity `typeCapacity classes x`. -/
theorem typeCapacity_le_prod_pow (classes : List (ℕ × ℕ)) (x : Fin classes.length →₀ ℕ) :
    typeCapacity classes x ≤ ∏ i : Fin classes.length, ((classes[i]).2) ^ (x i) := by
  rw [typeCapacity_apply]
  exact prod_le_prod fun i _ ↦ choose_le_pow (classes[i]).2 (x i)

/-- Uniformity-exponent upper bound on `typeCapacity classes x` when all class sizes are positive
and `x ∈ edgeTypes classes.length t`. -/
theorem typeCapacity_le_prod_pow_uniformity {t : ℕ} {classes : List (ℕ × ℕ)}
    (hpos : HasPosCounts classes) {x : Fin classes.length →₀ ℕ}
    (hx : x ∈ edgeTypes classes.length t) :
    typeCapacity classes x ≤ ∏ i : Fin classes.length, ((classes[i]).2) ^ t := by
  rw [typeCapacity_apply]
  refine prod_le_prod fun i _ ↦ ?_
  have hi : 1 ≤ (classes[i]).2 :=
    hasPosCounts_iff.mp hpos classes[i] (List.getElem_mem i.isLt)
  exact choose_edgeType_le_pow_of_pos hx hi i

private lemma encodeBinaryNat_eq_cons_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    Computability.encodeBinaryNat n =
      decide (n % 2 = 1) :: Computability.encodeBinaryNat (n / 2) := by
  rw [Computability.encodeBinaryNat_def, Computability.encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have hk : k ≠ 0 := by omega
    rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k hk]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private lemma lt_two_pow_length_encodeBinaryNat (n : ℕ) :
    n < 2 ^ (Computability.encodeBinaryNat n).length := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [encodeBinaryNat_eq_cons_of_ne_zero hn0, List.length_cons, pow_succ']
      have hdiv : n / 2 < 2 ^ (Computability.encodeBinaryNat (n / 2)).length :=
        ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))
      omega

private lemma length_encodeBinaryNat_le_of_lt_two_pow {m K : ℕ} (hm : m < 2 ^ K) :
    (Computability.encodeBinaryNat m).length ≤ K := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hlog : Nat.log 2 m < K := (Nat.log_lt_iff_lt_pow (by decide) hm0).mpr hm
    exact (Computability.length_encodeBinaryNat_le m).trans hlog

private lemma length_encodeBinaryNat_mul_le (a b : ℕ) :
    (Computability.encodeBinaryNat (a * b)).length ≤
      (Computability.encodeBinaryNat a).length + (Computability.encodeBinaryNat b).length := by
  refine length_encodeBinaryNat_le_of_lt_two_pow ?_
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (lt_two_pow_length_encodeBinaryNat a)
    (lt_two_pow_length_encodeBinaryNat b)

private lemma nat_log_two_le_length_encodeBinaryNat (n : ℕ) :
    Nat.log 2 n ≤ (Computability.encodeBinaryNat n).length := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hpow : 2 ^ Nat.log 2 n < 2 ^ (Computability.encodeBinaryNat n).length :=
      (Nat.pow_log_le_self 2 hn0).trans_lt (lt_two_pow_length_encodeBinaryNat n)
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow).le

/-- Binary bit-length bound for the right-hand side `nᵢ * δᵢ` of a degree constraint. -/
theorem length_encodeBinaryNat_classDegRhs_le (classes : List (ℕ × ℕ)) (i : Fin classes.length) :
    (Computability.encodeBinaryNat ((classes[i]).2 * (classes[i]).1)).length ≤
      (Computability.encodeBinaryNat (classes[i]).2).length +
        (Computability.encodeBinaryNat (classes[i]).1).length :=
  length_encodeBinaryNat_mul_le (classes[i]).2 (classes[i]).1

/-- Logarithmic bit-length bound for the degree-constraint right-hand side `nᵢ * δᵢ`. -/
theorem length_encodeBinaryNat_classDegRhs_le_log (classes : List (ℕ × ℕ))
    (i : Fin classes.length) :
    (Computability.encodeBinaryNat ((classes[i]).2 * (classes[i]).1)).length ≤
      Nat.log 2 (classes[i]).2 + Nat.log 2 (classes[i]).1 + 2 := by
  have h1 := Computability.length_encodeBinaryNat_le (classes[i]).2
  have h2 := Computability.length_encodeBinaryNat_le (classes[i]).1
  have hmul := length_encodeBinaryNat_classDegRhs_le classes i
  omega

/-- Every degree-constraint right-hand side `nᵢ * δᵢ` has binary bit length at most the
compressed input bit size `compressedInputBitSize classes`. -/
theorem length_encodeBinaryNat_classDegRhs_le_compressedInputBitSize (classes : List (ℕ × ℕ))
    (i : Fin classes.length) :
    (Computability.encodeBinaryNat ((classes[i]).2 * (classes[i]).1)).length ≤
      compressedInputBitSize classes := by
  have hsingle :
      2 * (Computability.encodeBinaryNat (classes[i]).1).length +
          2 * (Computability.encodeBinaryNat (classes[i]).2).length + 4 ≤
        compressedInputBitSize classes := by
    rw [compressedInputBitSize_eq_sum_fin]
    exact single_le_sum
      (f := fun j : Fin classes.length ↦
        2 * (Computability.encodeBinaryNat (classes[j]).1).length +
          2 * (Computability.encodeBinaryNat (classes[j]).2).length + 4)
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  have hmul := length_encodeBinaryNat_classDegRhs_le classes i
  omega

/-- Logarithmic bit-length bound `O(t * ∑ᵢ (log nᵢ + 1))` on the type capacity
`typeCapacity classes x` for every hyperedge type `x ∈ edgeTypes classes.length t`. -/
theorem length_encodeBinaryNat_typeCapacity_le {t : ℕ} (classes : List (ℕ × ℕ))
    {x : Fin classes.length →₀ ℕ} (hx : x ∈ edgeTypes classes.length t) :
    (Computability.encodeBinaryNat (typeCapacity classes x)).length ≤
      t * (∑ i : Fin classes.length, (Nat.log 2 (classes[i]).2 + 1)) + 1 := by
  refine length_encodeBinaryNat_le_of_lt_two_pow ?_
  have hcap : typeCapacity classes x ≤
      ∏ i : Fin classes.length, 2 ^ (t * (Nat.log 2 (classes[i]).2 + 1)) := by
    rw [typeCapacity_apply]
    refine prod_le_prod fun i _ ↦ ?_
    have hmax : max 1 (classes[i]).2 ≤ 2 ^ (Nat.log 2 (classes[i]).2 + 1) :=
      max_le (Nat.one_le_pow _ _ (by decide))
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (classes[i]).2).le
    have hpow := Nat.pow_le_pow_left hmax t
    rw [← pow_mul, mul_comm (Nat.log 2 (classes[i]).2 + 1) t] at hpow
    exact (choose_edgeType_le_max_one_pow hx (classes[i]).2 i).trans hpow
  have hprod :
      (∏ i : Fin classes.length, 2 ^ (t * (Nat.log 2 (classes[i]).2 + 1))) =
        2 ^ (t * ∑ i : Fin classes.length, (Nat.log 2 (classes[i]).2 + 1)) := by
    rw [prod_pow_eq_pow_sum, mul_sum]
  rw [hprod] at hcap
  exact hcap.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))

/-- Every type capacity `typeCapacity classes x` for `x ∈ edgeTypes classes.length t` has binary
bit length bounded linearly by `t * compressedInputBitSize classes + 1`. -/
theorem length_encodeBinaryNat_typeCapacity_le_compressedInputBitSize {t : ℕ}
    (classes : List (ℕ × ℕ)) {x : Fin classes.length →₀ ℕ}
    (hx : x ∈ edgeTypes classes.length t) :
    (Computability.encodeBinaryNat (typeCapacity classes x)).length ≤
      t * compressedInputBitSize classes + 1 := by
  have hsum :
      ∑ i : Fin classes.length, (Nat.log 2 (classes[i]).2 + 1) ≤
        compressedInputBitSize classes := by
    rw [compressedInputBitSize_eq_sum_fin]
    refine sum_le_sum fun i _ ↦ ?_
    have hlog := nat_log_two_le_length_encodeBinaryNat (classes[i]).2
    omega
  have hcap := length_encodeBinaryNat_typeCapacity_le classes hx
  exact hcap.trans (Nat.add_le_add_right (Nat.mul_le_mul_left t hsum) 1)

/-! ### Disjoint clique union counterexample (`K_{10}^{(3)} ⊔ K_3^{(3)}`) -/

/-- Compressed degree classes `[(36, 10), (1, 3)]` representing the disjoint union
`K_{10}^{(3)} ⊔ K_3^{(3)}` (`k = 2` classes, uniformity `t = 3`). -/
def disjointCliqueUnionClasses : List (ℕ × ℕ) := [(36, 10), (1, 3)]

/-- Definitional unfolding of `disjointCliqueUnionClasses`. -/
theorem disjointCliqueUnionClasses_def :
    disjointCliqueUnionClasses = [(36, 10), (1, 3)] := by rfl

/-- Explicit `3`-uniform hypergraph on `ClassVertex disjointCliqueUnionClasses` forming the
disjoint union of a `3`-uniform clique on the `10`-vertex class `0` and a `3`-uniform clique on
the `3`-vertex class `1`. -/
def disjointCliqueUnionHypergraph :
    TauCeti.UniformHypergraph 3 (ClassVertex disjointCliqueUnionClasses) where
  edges :=
    (degreeClassFinset disjointCliqueUnionClasses ⟨0, by decide⟩).powersetCard 3 ∪
      (degreeClassFinset disjointCliqueUnionClasses ⟨1, by decide⟩).powersetCard 3
  edge_card e he := by
    rcases mem_union.mp he with he0 | he1
    · exact (mem_powersetCard.mp he0).2
    · exact (mem_powersetCard.mp he1).2

/-- Definitional unfolding of `disjointCliqueUnionHypergraph`. -/
theorem disjointCliqueUnionHypergraph_def :
    disjointCliqueUnionHypergraph =
      ⟨(degreeClassFinset disjointCliqueUnionClasses ⟨0, by decide⟩).powersetCard 3 ∪
        (degreeClassFinset disjointCliqueUnionClasses ⟨1, by decide⟩).powersetCard 3,
        fun e he ↦ by
          rcases mem_union.mp he with he0 | he1
          · exact (mem_powersetCard.mp he0).2
          · exact (mem_powersetCard.mp he1).2⟩ := by rfl

/-- The edge set of `disjointCliqueUnionHypergraph` is the union of the `3`-element subsets
of the two degree classes. -/
theorem edges_disjointCliqueUnionHypergraph :
    disjointCliqueUnionHypergraph.edges =
      (degreeClassFinset disjointCliqueUnionClasses ⟨0, by decide⟩).powersetCard 3 ∪
        (degreeClassFinset disjointCliqueUnionClasses ⟨1, by decide⟩).powersetCard 3 := by rfl

private lemma card_filter_mem_powersetCard {V : Type*} [DecidableEq V]
    {S : Finset V} {v : V} (hv : v ∈ S) {t : ℕ} (ht : 1 ≤ t) :
    #((S.powersetCard t).filter (v ∈ ·)) = (#S - 1).choose (t - 1) := by
  have hbij :
      #((S.powersetCard t).filter (v ∈ ·)) = #((S.erase v).powersetCard (t - 1)) := by
    symm
    refine card_bij (fun f _ ↦ insert v f) (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_)
      (fun e he ↦ ?_)
    · rw [mem_powersetCard] at hf
      have hv_not : v ∉ f := fun hvf ↦ (mem_erase.mp (hf.1 hvf)).1 rfl
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨insert_subset_iff.mpr ⟨hv, hf.1.trans (erase_subset v S)⟩, ?_⟩,
        mem_insert_self v f⟩
      rw [card_insert_of_notMem hv_not, hf.2]
      omega
    · rw [mem_powersetCard] at hf₁ hf₂
      have hv₁ : v ∉ f₁ := fun hvf ↦ (mem_erase.mp (hf₁.1 hvf)).1 rfl
      have hv₂ : v ∉ f₂ := fun hvf ↦ (mem_erase.mp (hf₂.1 hvf)).1 rfl
      have h := congrArg (Finset.erase · v) heq
      simpa [erase_insert hv₁, erase_insert hv₂] using h
    · rw [mem_filter, mem_powersetCard] at he
      rcases he with ⟨⟨heS, het⟩, hve⟩
      refine ⟨e.erase v, mem_powersetCard.mpr ⟨erase_subset_erase v heS, ?_⟩, insert_erase hve⟩
      rw [card_erase_of_mem hve, het]
  rw [hbij, card_powersetCard, card_erase_of_mem hv]

private lemma filter_mem_powersetCard_eq_empty {V : Type*} [DecidableEq V]
    {S : Finset V} {v : V} (hv : v ∉ S) (t : ℕ) :
    (S.powersetCard t).filter (v ∈ ·) = ∅ := by
  ext e
  simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false, not_and]
  intro ⟨heS, _⟩ hve
  exact hv (heS hve)

/-- Every vertex in `disjointCliqueUnionHypergraph` attains its prescribed degree (`36` in class `0`
and `1` in class `1`). -/
theorem degree_disjointCliqueUnionHypergraph (v : ClassVertex disjointCliqueUnionClasses) :
    disjointCliqueUnionHypergraph.degree v = prescribedDegree disjointCliqueUnionClasses v := by
  rw [degree_eq_card_filter_edges, edges_disjointCliqueUnionHypergraph, filter_union]
  rcases v with ⟨i, j⟩
  fin_cases i
  · have hv0 : (⟨⟨0, by decide⟩, j⟩ : ClassVertex disjointCliqueUnionClasses) ∈
        degreeClassFinset disjointCliqueUnionClasses ⟨0, by decide⟩ :=
      mem_degreeClassFinset_iff.mpr rfl
    have hv1 : (⟨⟨0, by decide⟩, j⟩ : ClassVertex disjointCliqueUnionClasses) ∉
        degreeClassFinset disjointCliqueUnionClasses ⟨1, by decide⟩ := by
      rw [mem_degreeClassFinset_iff]
      simp
    rw [filter_mem_powersetCard_eq_empty hv1 3, union_empty,
      card_filter_mem_powersetCard hv0 (by decide : 1 ≤ 3), card_degreeClassFinset,
      prescribedDegree_mk]
    decide
  · have hv0 : (⟨⟨1, by decide⟩, j⟩ : ClassVertex disjointCliqueUnionClasses) ∉
        degreeClassFinset disjointCliqueUnionClasses ⟨0, by decide⟩ := by
      rw [mem_degreeClassFinset_iff]
      simp
    have hv1 : (⟨⟨1, by decide⟩, j⟩ : ClassVertex disjointCliqueUnionClasses) ∈
        degreeClassFinset disjointCliqueUnionClasses ⟨1, by decide⟩ :=
      mem_degreeClassFinset_iff.mpr rfl
    rw [filter_mem_powersetCard_eq_empty hv0 3, empty_union,
      card_filter_mem_powersetCard hv1 (by decide : 1 ≤ 3), card_degreeClassFinset,
      prescribedDegree_mk]
    decide

/-- The compressed degree specification `disjointCliqueUnionClasses` is `3`-hypergraphical. -/
theorem isHypergraphical_disjointCliqueUnionClasses :
    IsHypergraphical 3 (prescribedDegree disjointCliqueUnionClasses) :=
  isHypergraphical_iff.mpr ⟨disjointCliqueUnionHypergraph, degree_disjointCliqueUnionHypergraph⟩

/-- Concrete `3`-uniform hypergraphical counterexample (`K_{10}^{(3)} ⊔ K_3^{(3)}`) satisfying all
standing conventions (`k = 2`, distinct degrees `36 ≠ 1`, positive class sizes `10, 3 > 0`,
`3`-hypergraphical) for which the active type `x = (3, 0)` violates `x₀ ≤ k` and
`n₀.choose x₀ ≤ n₀ ^ k` while satisfying the corrected bounds `x₀ ≤ t` and
`n₀.choose x₀ ≤ n₀ ^ t`. -/
theorem exists_counterexample_proof_bound_exponent_k :
    numDegreeClasses disjointCliqueUnionClasses = 2 ∧
      HasDistinctDegrees disjointCliqueUnionClasses ∧
      HasPosCounts disjointCliqueUnionClasses ∧
      IsHypergraphical 3 (prescribedDegree disjointCliqueUnionClasses) ∧
      ∃ x ∈ edgeTypes disjointCliqueUnionClasses.length 3,
        ∃ i : Fin disjointCliqueUnionClasses.length,
          0 < spectrum disjointCliqueUnionClasses disjointCliqueUnionHypergraph x ∧
          ¬ (x i ≤ numDegreeClasses disjointCliqueUnionClasses) ∧
          ¬ (((disjointCliqueUnionClasses[i]).2).choose (x i) ≤
              ((disjointCliqueUnionClasses[i]).2) ^
                numDegreeClasses disjointCliqueUnionClasses) ∧
          x i ≤ 3 ∧
          ((disjointCliqueUnionClasses[i]).2).choose (x i) ≤
            ((disjointCliqueUnionClasses[i]).2) ^ 3 := by
  let i0 : Fin disjointCliqueUnionClasses.length := ⟨0, by decide⟩
  let i1 : Fin disjointCliqueUnionClasses.length := ⟨1, by decide⟩
  let x : Fin disjointCliqueUnionClasses.length →₀ ℕ := Finsupp.single i0 3
  have hx_mem : x ∈ edgeTypes disjointCliqueUnionClasses.length 3 := by
    rw [mem_edgeTypes_iff]
    dsimp only [x]
    simp [Finsupp.single_apply]
  have hsub :
      (degreeClassFinset disjointCliqueUnionClasses i0).powersetCard 3 ⊆
        (factor disjointCliqueUnionClasses disjointCliqueUnionHypergraph x).edges := by
    intro e he
    rw [mem_factor_edges_iff, edges_disjointCliqueUnionHypergraph, mem_union]
    refine ⟨Or.inl he, ?_⟩
    rw [mem_powersetCard] at he
    ext j
    rw [edgeType_apply]
    fin_cases j
    · change #(e ∩ degreeClassFinset disjointCliqueUnionClasses i0) = x i0
      rw [inter_eq_left.mpr he.1, he.2, Finsupp.single_eq_same]
    · change #(e ∩ degreeClassFinset disjointCliqueUnionClasses i1) = x i1
      have hdisj :
          Disjoint e (degreeClassFinset disjointCliqueUnionClasses i1) :=
        (disjoint_degreeClassFinset (classes := disjointCliqueUnionClasses) (by decide)).mono_left
          he.1
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, card_empty,
        Finsupp.single_eq_of_ne (by decide)]
  have hspec_pos : 0 < spectrum disjointCliqueUnionClasses disjointCliqueUnionHypergraph x := by
    rw [spectrum_apply]
    have hcard :
        #((degreeClassFinset disjointCliqueUnionClasses i0).powersetCard 3) =
          (10 : ℕ).choose 3 := by
      rw [card_powersetCard, card_degreeClassFinset]
      rfl
    have hle := card_le_card hsub
    rw [hcard] at hle
    have h120 : 0 < (10 : ℕ).choose 3 := by decide
    exact h120.trans_le hle
  have hxi0 : x i0 = 3 := Finsupp.single_eq_same
  refine ⟨?_, ?_, ?_, isHypergraphical_disjointCliqueUnionClasses,
    x, hx_mem, i0, hspec_pos, ?_, ?_, ?_, ?_⟩
  · rw [numDegreeClasses_apply]
    rfl
  · rw [hasDistinctDegrees_iff, disjointCliqueUnionClasses_def]
    decide
  · simp [disjointCliqueUnionClasses_def]
  · rw [hxi0, numDegreeClasses_apply]
    decide
  · rw [hxi0, numDegreeClasses_apply]
    decide
  · rw [hxi0]
  · rw [hxi0]
    decide

/-! ### Mixed-class realization and capacity-infeasibility benchmark witnesses -/

/-- Mixed-class compressed degree specification `[(2, 3), (3, 2)]`: three vertices of degree `2`
and two vertices of degree `3` for uniformity `t = 3`. -/
def mixedBipartiteClasses : List (ℕ × ℕ) := [(2, 3), (3, 2)]

/-- Definitional unfolding of `mixedBipartiteClasses`. -/
theorem mixedBipartiteClasses_def : mixedBipartiteClasses = [(2, 3), (3, 2)] := by rfl

/-- Distinctness of degree values in `mixedBipartiteClasses`. -/
theorem hasDistinctDegrees_mixedBipartiteClasses :
    HasDistinctDegrees mixedBipartiteClasses := by
  rw [hasDistinctDegrees_iff, mixedBipartiteClasses_def]
  decide

/-- Positivity of vertex class sizes in `mixedBipartiteClasses`. -/
theorem hasPosCounts_mixedBipartiteClasses : HasPosCounts mixedBipartiteClasses := by
  simp [mixedBipartiteClasses_def]

private def mixedBipartiteEdges : Finset (Finset (ClassVertex mixedBipartiteClasses)) :=
  let v00 : ClassVertex mixedBipartiteClasses := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  let v01 : ClassVertex mixedBipartiteClasses := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
  let v02 : ClassVertex mixedBipartiteClasses := ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩
  let v10 : ClassVertex mixedBipartiteClasses := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
  let v11 : ClassVertex mixedBipartiteClasses := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
  {{v00, v01, v02}, {v00, v10, v11}, {v01, v10, v11}, {v02, v10, v11}}

/-- Explicit `3`-uniform hypergraph realizing `mixedBipartiteClasses`, built from the unique edge
of type `(3, 0)` together with all `3` edges of type `(1, 2)`. -/
def mixedBipartiteHypergraph :
    TauCeti.UniformHypergraph 3 (ClassVertex mixedBipartiteClasses) where
  edges := mixedBipartiteEdges
  edge_card e he := by
    simp only [mixedBipartiteEdges, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide

/-- The hyperedge finset of `mixedBipartiteHypergraph` consists of its four explicit triples. -/
theorem edges_mixedBipartiteHypergraph :
    mixedBipartiteHypergraph.edges =
      let v00 : ClassVertex mixedBipartiteClasses := ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
      let v01 : ClassVertex mixedBipartiteClasses := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
      let v02 : ClassVertex mixedBipartiteClasses := ⟨⟨0, by decide⟩, ⟨2, by decide⟩⟩
      let v10 : ClassVertex mixedBipartiteClasses := ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩
      let v11 : ClassVertex mixedBipartiteClasses := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
      {{v00, v01, v02}, {v00, v10, v11}, {v01, v10, v11}, {v02, v10, v11}} := by rfl

/-- Every vertex in `mixedBipartiteHypergraph` attains its prescribed degree (`2` in class `0` and
`3` in class `1`). -/
theorem degree_mixedBipartiteHypergraph (v : ClassVertex mixedBipartiteClasses) :
    mixedBipartiteHypergraph.degree v = prescribedDegree mixedBipartiteClasses v := by
  rw [degree_eq_card_filter_edges, edges_mixedBipartiteHypergraph, prescribedDegree_apply]
  rcases v with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> decide

/-- `mixedBipartiteClasses` is `3`-hypergraphical. -/
theorem isHypergraphical_mixedBipartiteClasses :
    IsHypergraphical 3 (prescribedDegree mixedBipartiteClasses) :=
  isHypergraphical_iff.mpr ⟨mixedBipartiteHypergraph, degree_mixedBipartiteHypergraph⟩

/-- Overfull single-class instance `[(4, 3)]`: three vertices each of prescribed degree `4` for
uniformity `t = 3`, satisfying handshaking divisibility `3 ∣ 3 * 4` while exceeding the capacity
bound `1 = 3.choose 3`. -/
def overfullTripleClasses : List (ℕ × ℕ) := [(4, 3)]

/-- Definitional unfolding of `overfullTripleClasses`. -/
theorem overfullTripleClasses_def : overfullTripleClasses = [(4, 3)] := by rfl

/-- Distinctness of degree values in `overfullTripleClasses`. -/
theorem hasDistinctDegrees_overfullTripleClasses :
    HasDistinctDegrees overfullTripleClasses := by
  rw [hasDistinctDegrees_iff, overfullTripleClasses_def]
  decide

/-- Positivity of vertex class sizes in `overfullTripleClasses`. -/
theorem hasPosCounts_overfullTripleClasses : HasPosCounts overfullTripleClasses := by
  simp [overfullTripleClasses_def]

private lemma sum_prescribedDegree_overfullTripleClasses :
    ∑ v : ClassVertex overfullTripleClasses, prescribedDegree overfullTripleClasses v = 12 := by
  have hlen : overfullTripleClasses.length = 1 := rfl
  rw [sum_classVertex_eq_sum_degreeClassFinset,
    sum_eq_single ⟨0, by decide⟩
      (fun j _ hj ↦ absurd (Fin.ext (by
        have hlt : j.1 < 1 := hlen ▸ j.isLt
        omega)) hj)
      (fun h ↦ absurd (mem_univ _) h),
    sum_prescribedDegree_degreeClassFinset]
  rfl

/-- `overfullTripleClasses` satisfies the `3`-uniform handshaking divisibility condition. -/
theorem dvd_sum_prescribedDegree_overfullTripleClasses :
    3 ∣ ∑ v : ClassVertex overfullTripleClasses, prescribedDegree overfullTripleClasses v := by
  rw [sum_prescribedDegree_overfullTripleClasses]
  decide

/-- `overfullTripleClasses` is not `3`-hypergraphical, demonstrating that handshaking divisibility
does not suffice without the type-capacity constraints. -/
theorem not_isHypergraphical_overfullTripleClasses :
    ¬ IsHypergraphical 3 (prescribedDegree overfullTripleClasses) := by
  intro h
  rcases isHypergraphical_iff.mp h with ⟨H, hH⟩
  have hsum :
      3 * #H.edges =
        ∑ v : ClassVertex overfullTripleClasses, prescribedDegree overfullTripleClasses v := by
    rw [← H.sum_degree_eq_mul_card_edges]
    exact sum_congr rfl fun v _ ↦ hH v
  rw [sum_prescribedDegree_overfullTripleClasses] at hsum
  have hcard_eq : #H.edges = 4 := by omega
  have htot : totalVertices overfullTripleClasses = 3 := by
    rw [overfullTripleClasses_def, totalVertices_cons, totalVertices_nil]
  have hcap : #H.edges ≤ (Fintype.card (ClassVertex overfullTripleClasses)).choose 3 :=
    H.card_edges_le
  rw [card_classVertex, htot] at hcap
  have hchoose : (3 : ℕ).choose 3 = 1 := by decide
  omega

end Papers.arxiv_2606_08523
