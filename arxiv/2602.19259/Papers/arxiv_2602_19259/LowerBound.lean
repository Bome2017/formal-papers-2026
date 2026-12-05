module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Hashemian, "Quantum Sketches,
   Hashing, and Approximate Nearest Neighbors", arXiv:2602.19259,
   https://arxiv.org/abs/2602.19259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19259.Defs
public import Papers.arxiv_2602_19259.Nayak
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Combinatorics.Hoeffding
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Memory Lower Bound for Quantum ANN Sketches

This module formalizes Section 3 (Lower bound for worst-case sketches) of Sajjad Hashemian,
*Quantum Sketches, Hashing, and Approximate Nearest Neighbors* (`arXiv:2602.19259`).

## Main definitions

* `Papers.arxiv_2602_19259.HammingCube`: the `d`-dimensional Hamming cube
  `Hamming (fun _ : Fin d ↦ Bool)` equipped with Mathlib's `MetricSpace` instance.
* `Papers.arxiv_2602_19259.hardPointU`, `Papers.arxiv_2602_19259.hardPointV`,
  `Papers.arxiv_2602_19259.hardPoint`, `Papers.arxiv_2602_19259.hardDataset`, and
  `Papers.arxiv_2602_19259.hardQuery`: the explicit Hamming-space dataset family
  `{P_x}_{x ∈ {0,1}^n} ⊆ {0,1}^{m+1}` and queries `{q_i}` (`main.tex:284-305`).
* `Papers.arxiv_2602_19259.hardCodeLength` and `Papers.arxiv_2602_19259.hardDim`:
  explicit `Θ(log n)` block length and ambient dimension parameters.
* `Papers.arxiv_2602_19259.swappedPairDataset`: `2n`-point swapped-pair indexed dataset family
  forcing `Ω(n)` qubits even for literal index-outputting sketches.

## Main results

* `Papers.arxiv_2602_19259.exists_well_separated_code`: Lemma 1 (`\label{lem:code}`,
  `main.tex:256-281`), existence of `n` binary codewords in `{0,1}^m` (`m ≥ 64 log₂ n`) with
  pairwise Hamming distance at least `m / 4`.
* `Papers.arxiv_2602_19259.forcing_lemma`: Lemma 2 (`\label{lem:forcing}`, `main.tex:307-330`),
  unique `c`-ANN output characterization on `P_x` for query `q_i`.
* `Papers.arxiv_2602_19259.ann_quantum_sketch_lower_bound` and
  `Papers.arxiv_2602_19259.ann_quantum_sketch_not_log_qubits`: Theorem 2 (`\label{thm:main}`,
  `main.tex:333-351`), proving `m ≥ (1 - h(p)) n` and ruling out `O(log n)`-qubit sketches in
  ambient dimension `d = Θ(log n)` under the point-outputting model of Definition 1.
* `Papers.arxiv_2602_19259.indexOnlySketch_zero_qubits_counterexample`: compiling counterexample
  showing that under the literal index-outputting wording of Definition 2 on the fixed-order
  dataset `P_x = (p_1, ..., p_n)`, a `0`-qubit sketch succeeds with probability `1`.
* `Papers.arxiv_2602_19259.swappedPair_index_quantum_sketch_lower_bound`: sharp repair under the
  literal index-outputting interface of Definition 2 via `swappedPairDataset`.
-/

public section

namespace Papers.arxiv_2602_19259

open Matrix Finset Cslib.Quantum

/-- The `d`-dimensional binary Hamming space `{0, 1}^d` with Mathlib's `MetricSpace`
instance (`dist x y = hammingDist (ofHamming x) (ofHamming y)`). -/
abbrev HammingCube (d : ℕ) : Type := Hamming (fun _ : Fin d ↦ Bool)

/-! ### Lemma 1: Existence of a Well-Separated Code (`lem:code`) -/

section CodeConstruction

private theorem card_filter_true_add_false {m : ℕ} (w : Fin m → Bool) :
    #(Finset.univ.filter fun k : Fin m ↦ w k = true) +
      #(Finset.univ.filter fun k : Fin m ↦ w k = false) = m := by
  have hnot : (Finset.univ.filter fun k : Fin m ↦ w k = false) =
      Finset.univ.filter fun k : Fin m ↦ ¬ w k = true := by
    ext k
    simp
  rw [hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

private theorem card_low_weight_words_le {m : ℕ} (hm : 0 < m) :
    (#(Finset.univ.filter fun w : Fin m → Bool ↦
      (#(Finset.univ.filter fun k : Fin m ↦ w k = true) : ℝ) < (m : ℝ) / 4) : ℝ) ≤
      (2 : ℝ) ^ m * Real.exp (-(m : ℝ) / 8) := by
  have hsub :
      (Finset.univ.filter fun w : Fin m → Bool ↦
        (#(Finset.univ.filter fun k : Fin m ↦ w k = true) : ℝ) < (m : ℝ) / 4) ⊆
      (Finset.univ.filter fun w : Fin m → Bool ↦
        (m : ℝ) / 4 ≤ (#(Finset.univ.filter fun k : Fin m ↦ w k = false) : ℝ) -
          (#(Finset.univ : Finset (Fin m)) : ℝ) / 2) := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    have hsum :
        (#(Finset.univ.filter fun k : Fin m ↦ w k = true) : ℝ) +
          (#(Finset.univ.filter fun k : Fin m ↦ w k = false) : ℝ) = (m : ℝ) := by
      exact_mod_cast card_filter_true_add_false w
    simp only [Finset.card_univ, Fintype.card_fin]
    linarith
  have hcard :
      (#(Finset.univ.filter fun w : Fin m → Bool ↦
        (#(Finset.univ.filter fun k : Fin m ↦ w k = true) : ℝ) < (m : ℝ) / 4) : ℝ) ≤
      (#(Finset.univ.filter fun w : Fin m → Bool ↦
        (m : ℝ) / 4 ≤ (#(Finset.univ.filter fun k : Fin m ↦ w k = false) : ℝ) -
          (#(Finset.univ : Finset (Fin m)) : ℝ) / 2) : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hhoeff :=
    Cslib.BitString.card_filter_le_card_filter_sub_half_le (ι := Fin m)
      (Finset.univ : Finset (Fin m)) false (t := (m : ℝ) / 4) (by positivity)
  have hexp : -(2 * ((m : ℝ) / 4) ^ 2 / (#(Finset.univ : Finset (Fin m)) : ℝ)) = -(m : ℝ) / 8 := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [Finset.card_univ, Fintype.card_fin]
    field_simp [hm0]
    norm_num
  rw [Fintype.card_fin, hexp] at hhoeff
  exact hcard.trans hhoeff

private theorem hammingDist_eq_card_xor {m : ℕ} (u v : Fin m → Bool) :
    hammingDist u v = #(Finset.univ.filter fun k : Fin m ↦ xor (u k) (v k) = true) := by
  simp only [hammingDist, bne_iff_ne]

private theorem card_bad_pair_tables_le {n m : ℕ} (hm : 0 < m) {i j : Fin n} (hij : i ≠ j) :
    (#(Finset.univ.filter fun C : Fin n → (Fin m → Bool) ↦
      (hammingDist (C i) (C j) : ℝ) < (m : ℝ) / 4) : ℝ) ≤
      ((2 : ℝ) ^ m) ^ n * Real.exp (-(m : ℝ) / 8) := by
  let BadWords : Finset (Fin m → Bool) :=
    Finset.univ.filter fun w : Fin m → Bool ↦
      (#(Finset.univ.filter fun k : Fin m ↦ w k = true) : ℝ) < (m : ℝ) / 4
  -- Bijection `(C i, C j) ↦ (C i, C i ⊕ C j)` on code tables.
  let φ : (Fin n → (Fin m → Bool)) ≃ (Fin n → (Fin m → Bool)) :=
    { toFun := fun C k ↦ if k = j then (fun r ↦ xor (C i r) (C j r)) else C k
      invFun := fun C k ↦ if k = j then (fun r ↦ xor (C i r) (C j r)) else C k
      left_inv := fun C ↦ by
        ext k r
        by_cases hk : k = j
        · subst hk
          simp [hij]
        · simp [hk]
      right_inv := fun C ↦ by
        ext k r
        by_cases hk : k = j
        · subst hk
          simp [hij]
        · simp [hk] }
  have hbij :
      #(Finset.univ.filter fun C : Fin n → (Fin m → Bool) ↦
        (hammingDist (C i) (C j) : ℝ) < (m : ℝ) / 4) =
      #(Finset.univ.filter fun D : Fin n → (Fin m → Bool) ↦ D j ∈ BadWords) := by
    refine Finset.card_bij (fun C _ ↦ φ C) ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadWords] at hC ⊢
      simpa only [φ, Equiv.coe_fn_mk, ite_true, ← hammingDist_eq_card_xor] using hC
    · intro C₁ _ C₂ _ hEq
      exact φ.injective hEq
    · intro D hD
      refine ⟨φ.symm D, ?_, φ.apply_symm_apply D⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadWords] at hD ⊢
      have hxor (r : Fin m) : xor ((φ.symm D) i r) ((φ.symm D) j r) = D j r := by
        simp [φ, hij]
      rw [hammingDist_eq_card_xor]
      simp_rw [hxor]
      exact hD
  -- Factor `Fin n → W` at index `j` to count `{D | D j ∈ BadWords}`.
  let ψ := Equiv.piSplitAt j (fun _ : Fin n ↦ (Fin m → Bool))
  have hprod :
      #(Finset.univ.filter fun D : Fin n → (Fin m → Bool) ↦ D j ∈ BadWords) =
        BadWords.card * Fintype.card ({k : Fin n // k ≠ j} → (Fin m → Bool)) := by
    have hcard_eq :
        #(Finset.univ.filter fun D : Fin n → (Fin m → Bool) ↦ D j ∈ BadWords) =
          #(BadWords ×ˢ (Finset.univ : Finset ({k : Fin n // k ≠ j} → (Fin m → Bool)))) := by
      refine Finset.card_bij (fun D _ ↦ ψ D) ?_ ?_ ?_
      · intro D hD
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD
        exact Finset.mem_product.mpr ⟨hD, Finset.mem_univ _⟩
      · intro D₁ _ D₂ _ hEq
        exact ψ.injective hEq
      · intro p hp
        refine ⟨ψ.symm p, ?_, ψ.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : ψ (ψ.symm p) = p := ψ.apply_symm_apply p
        have hj : (ψ.symm p) j = p.1 := congrArg Prod.fst h1
        rw [hj]
        exact (Finset.mem_product.mp hp).1
    rw [hcard_eq, Finset.card_product, Finset.card_univ]
  have hcard_rest :
      Fintype.card ({k : Fin n // k ≠ j} → (Fin m → Bool)) = (2 ^ m) ^ (n - 1) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos i)
  rw [hbij, hprod, hcard_rest, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  calc
    (BadWords.card : ℝ) * ((2 : ℝ) ^ m) ^ (n - 1)
      ≤ ((2 : ℝ) ^ m * Real.exp (-(m : ℝ) / 8)) * ((2 : ℝ) ^ m) ^ (n - 1) :=
        mul_le_mul_of_nonneg_right (card_low_weight_words_le hm) (by positivity)
    _ = ((2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (n - 1)) * Real.exp (-(m : ℝ) / 8) := by ring
    _ = ((2 : ℝ) ^ m) ^ n * Real.exp (-(m : ℝ) / 8) := by
        rw [← pow_succ', Nat.sub_add_cancel hn1]

/-- **Lemma 1 (`\label{lem:code}`, `main.tex:256-281`)**: if `m ≥ 64 log₂ n`, then there exist
`n` binary codewords `C 0, ..., C (n - 1) ∈ {0, 1}^m` such that every pair `i ≠ j` satisfies
`Ham(C i, C j) ≥ m / 4`. -/
theorem exists_well_separated_code {n m : ℕ} (hm : 64 * Real.logb 2 (n : ℝ) ≤ (m : ℝ)) :
    ∃ C : Fin n → (Fin m → Bool),
      ∀ i j : Fin n, i ≠ j → (m : ℝ) / 4 ≤ (hammingDist (C i) (C j) : ℝ) := by
  by_cases hn2 : n < 2
  · refine ⟨fun _ _ ↦ false, fun i j hij ↦ ?_⟩
    exact absurd (Fin.ext (by omega)) hij
  have hn : 2 ≤ n := Nat.le_of_not_lt hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_ge : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by exact_mod_cast hn)
  have hm_pos : 0 < m := by
    have : (64 : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ))
  -- Union bound over all ordered distinct pairs `(i, j)`.
  let Pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  let Bad (p : Fin n × Fin n) : Finset (Fin n → (Fin m → Bool)) :=
    Finset.univ.filter fun C ↦ (hammingDist (C p.1) (C p.2) : ℝ) < (m : ℝ) / 4
  have hunion_le :
      (#(Pairs.biUnion Bad) : ℝ) ≤
        (Pairs.card : ℝ) * (((2 : ℝ) ^ m) ^ n * Real.exp (-(m : ℝ) / 8)) := by
    calc
      (#(Pairs.biUnion Bad) : ℝ)
        ≤ ∑ p ∈ Pairs, (#(Bad p) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Pairs, (((2 : ℝ) ^ m) ^ n * Real.exp (-(m : ℝ) / 8)) :=
          Finset.sum_le_sum fun p hp ↦ card_bad_pair_tables_le hm_pos (Finset.mem_filter.mp hp).2
      _ = (Pairs.card : ℝ) * (((2 : ℝ) ^ m) ^ n * Real.exp (-(m : ℝ) / 8)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hPairs_le : (Pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hle : Pairs.card ≤ Fintype.card (Fin n × Fin n) := Finset.card_le_univ Pairs
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at hle
    exact_mod_cast hle
  -- Bound `n² * exp(-m / 8) < 1` from `m ≥ 64 log₂ n`.
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hm_div_8 : 3 * Real.log (n : ℝ) ≤ (m : ℝ) / 8 := by
    have hlogb_gt : Real.log (n : ℝ) < Real.logb 2 (n : ℝ) := by
      rw [Real.logb, lt_div_iff₀ hlog2_pos]
      nlinarith
    linarith
  have hexp_le : Real.exp (-(m : ℝ) / 8) ≤ ((n : ℝ) ^ 3)⁻¹ := by
    calc
      Real.exp (-(m : ℝ) / 8) ≤ Real.exp (-(3 * Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (3 * Real.log (n : ℝ)))⁻¹ := Real.exp_neg _
      _ = ((n : ℝ) ^ 3)⁻¹ := by
        rw [show (3 : ℝ) * Real.log (n : ℝ) = ((3 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
          ← Real.log_pow, Real.exp_log (pow_pos hn_pos 3)]
  have hprob_lt_one : (Pairs.card : ℝ) * Real.exp (-(m : ℝ) / 8) < 1 := by
    calc
      (Pairs.card : ℝ) * Real.exp (-(m : ℝ) / 8)
        ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 3)⁻¹ :=
          mul_le_mul hPairs_le hexp_le (Real.exp_nonneg _) (by positivity)
      _ = (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']
      _ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n))
  have hstrict : #(Pairs.biUnion Bad) < Fintype.card (Fin n → (Fin m → Bool)) := by
    have htot : (Fintype.card (Fin n → (Fin m → Bool)) : ℝ) = ((2 : ℝ) ^ m) ^ n := by
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_bool]
      push_cast
      rfl
    have hlt : (#(Pairs.biUnion Bad) : ℝ) < (Fintype.card (Fin n → (Fin m → Bool)) : ℝ) := by
      rw [htot]
      calc
        (#(Pairs.biUnion Bad) : ℝ)
          ≤ ((Pairs.card : ℝ) * Real.exp (-(m : ℝ) / 8)) * ((2 : ℝ) ^ m) ^ n := by
            linarith [hunion_le]
        _ < 1 * ((2 : ℝ) ^ m) ^ n := mul_lt_mul_of_pos_right hprob_lt_one (by positivity)
        _ = ((2 : ℝ) ^ m) ^ n := one_mul _
    exact_mod_cast hlt
  have hne : (Finset.univ \ Pairs.biUnion Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin n → (Fin m → Bool))) ⊆ Pairs.biUnion Bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨C, hC⟩ := hne
  refine ⟨C, fun i j hij ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : C ∈ Pairs.biUnion Bad :=
    Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
  exact (Finset.mem_sdiff.mp hC).2 hmem

end CodeConstruction

/-! ### Hard Hamming Dataset Family and Lemma 2 (`lem:forcing`) -/

section HardConstruction

/-- Append a single bit `b` as the last coordinate of `w : Fin m → Bool` (`main.tex:290-294`). -/
def appendBit {m : ℕ} (w : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  Fin.snoc w b

/-- The last coordinate of `appendBit w b` is `b`. -/
@[simp] theorem appendBit_last {m : ℕ} (w : Fin m → Bool) (b : Bool) :
    appendBit w b (Fin.last m) = b := by
  unfold appendBit
  exact Fin.snoc_last (α := fun _ ↦ Bool) b w

/-- Every prefix coordinate `k.castSucc` of `appendBit w b` equals `w k`. -/
@[simp] theorem appendBit_castSucc {m : ℕ} (w : Fin m → Bool) (b : Bool) (k : Fin m) :
    appendBit w b k.castSucc = w k := by
  unfold appendBit
  exact Fin.snoc_castSucc (α := fun _ ↦ Bool) b w k

/-- Exact Hamming distance between two bit-appended words. -/
theorem hammingDist_appendBit {m : ℕ} (w₁ w₂ : Fin m → Bool) (b₁ b₂ : Bool) :
    hammingDist (appendBit w₁ b₁) (appendBit w₂ b₂) =
      hammingDist w₁ w₂ + if b₁ = b₂ then 0 else 1 := by
  simp only [hammingDist, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp only [appendBit_castSucc, appendBit_last]
  congr 1
  by_cases hb : b₁ = b₂ <;> simp [hb]

/-- Point `u_i = C(i) ∘ 0 ∈ {0, 1}^{m+1}` (`main.tex:290`). -/
def hardPointU {n m : ℕ} (C : Fin n → (Fin m → Bool)) (i : Fin n) : HammingCube (m + 1) :=
  Hamming.toHamming (appendBit (C i) false)

/-- Point `v_i = C(i) ∘ 1 ∈ {0, 1}^{m+1}` (`main.tex:292`). -/
def hardPointV {n m : ℕ} (C : Fin n → (Fin m → Bool)) (i : Fin n) : HammingCube (m + 1) :=
  Hamming.toHamming (appendBit (C i) true)

/-- The `i`-th dataset point `p_i` in `P_x`: `u_i` if `x_i = 0`, `v_i` if `x_i = 1`
(`main.tex:296-303`). -/
def hardPoint {n m : ℕ} (C : Fin n → (Fin m → Bool)) (x : Fin n → Bool) (i : Fin n) :
    HammingCube (m + 1) :=
  if x i then hardPointV C i else hardPointU C i

/-- The finite dataset `P_x = {p_1, ..., p_n} ⊆ {0, 1}^{m+1}` (`main.tex:296-303`). -/
def hardDataset {n m : ℕ} (C : Fin n → (Fin m → Bool)) (x : Fin n → Bool) :
    Finset (HammingCube (m + 1)) :=
  Finset.univ.image (hardPoint C x)

/-- Query point `q_i = u_i` (`main.tex:304`). -/
def hardQuery {n m : ℕ} (C : Fin n → (Fin m → Bool)) (i : Fin n) : HammingCube (m + 1) :=
  hardPointU C i

/-- `hardQuery C i` equals `hardPointU C i`. -/
theorem hardQuery_eq_hardPointU {n m : ℕ} (C : Fin n → (Fin m → Bool)) (i : Fin n) :
    hardQuery C i = hardPointU C i := by
  rw [hardQuery]

/-- When `x i = false`, `hardPoint C x i` equals `hardPointU C i`. -/
theorem hardPoint_eq_hardPointU {n m : ℕ} (C : Fin n → (Fin m → Bool)) (x : Fin n → Bool)
    (i : Fin n) (hx : x i = false) :
    hardPoint C x i = hardPointU C i := by
  simp [hardPoint, hx]

/-- When `x i = true`, `hardPoint C x i` equals `hardPointV C i`. -/
theorem hardPoint_eq_hardPointV {n m : ℕ} (C : Fin n → (Fin m → Bool)) (x : Fin n → Bool)
    (i : Fin n) (hx : x i = true) :
    hardPoint C x i = hardPointV C i := by
  simp [hardPoint, hx]

/-- Membership characterization for `hardDataset C x`. -/
theorem mem_hardDataset_iff {n m : ℕ} (C : Fin n → (Fin m → Bool)) (x : Fin n → Bool)
    (p : HammingCube (m + 1)) :
    p ∈ hardDataset C x ↔ ∃ i : Fin n, hardPoint C x i = p := by
  simp [hardDataset]

/-- Every prefix coordinate `k.castSucc` of `hardQuery C i` equals `C i k`. -/
@[simp] theorem hardQuery_castSucc {n m : ℕ} (C : Fin n → (Fin m → Bool)) (i : Fin n)
    (k : Fin m) :
    Hamming.ofHamming (hardQuery C i) k.castSucc = C i k := by
  simp [hardQuery, hardPointU]

/-- The last bit of `hardPoint C x i` is `x i`. -/
@[simp] theorem hardPoint_last {n m : ℕ} (C : Fin n → (Fin m → Bool)) (x : Fin n → Bool)
    (i : Fin n) :
    Hamming.ofHamming (hardPoint C x i) (Fin.last m) = x i := by
  unfold hardPoint hardPointU hardPointV
  cases hx : x i <;> simp

/-- Within each pair `(u_i, v_i)`, the Hamming distance is `1` (Figure 1, `main.tex:236,316`). -/
theorem dist_hardPointU_hardPointV {n m : ℕ} (C : Fin n → (Fin m → Bool)) (i : Fin n) :
    dist (hardPointU C i) (hardPointV C i) = 1 := by
  rw [Hamming.dist_eq_hammingDist, hardPointU, hardPointV, Hamming.ofHamming_toHamming,
    Hamming.ofHamming_toHamming, hammingDist_appendBit, hammingDist_self]
  simp

/-- Distance from query `q_i = u_i` to `u_j` equals `Ham(C i, C j)` (`main.tex:321`). -/
theorem dist_hardPointU_hardPointU {n m : ℕ} (C : Fin n → (Fin m → Bool)) (i j : Fin n) :
    dist (hardPointU C i) (hardPointU C j) = (hammingDist (C i) (C j) : ℝ) := by
  rw [Hamming.dist_eq_hammingDist, hardPointU, hardPointU, Hamming.ofHamming_toHamming,
    Hamming.ofHamming_toHamming, hammingDist_appendBit]
  simp

/-- Distance from query `q_i = u_i` to `v_j` equals `Ham(C i, C j) + 1` (`main.tex:325`). -/
theorem dist_hardPointU_hardPointV_other {n m : ℕ} (C : Fin n → (Fin m → Bool)) (i j : Fin n) :
    dist (hardPointU C i) (hardPointV C j) = (hammingDist (C i) (C j) : ℝ) + 1 := by
  rw [Hamming.dist_eq_hammingDist, hardPointU, hardPointV, Hamming.ofHamming_toHamming,
    Hamming.ofHamming_toHamming, hammingDist_appendBit]
  simp

/-- **Lemma 2 (`\label{lem:forcing}`, `main.tex:307-330`)**: for every `x ∈ {0,1}^n` and
`i ∈ Fin n`, a point `p ∈ {0,1}^{m+1}` is a valid `c`-ANN answer to query `q_i` on dataset `P_x`
if and only if `p = hardPoint C x i` (i.e., `u_i` when `x i = false` and `v_i` when `x i = true`).
-/
theorem forcing_lemma {n m : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (C : Fin n → (Fin m → Bool))
    (hsep : ∀ i j : Fin n, i ≠ j → (m : ℝ) / 4 ≤ (hammingDist (C i) (C j) : ℝ))
    (hmc : c + 1 ≤ (m : ℝ) / 4) (x : Fin n → Bool) (i : Fin n) (p : HammingCube (m + 1)) :
    IsApproxNearestNeighbor c (hardDataset C x) (hardQuery C i) p ↔ p = hardPoint C x i := by
  have hc0 : 0 ≤ c := by linarith
  have hfar : ∀ j : Fin n, j ≠ i → c + 1 ≤ dist (hardQuery C i) (hardPoint C x j) := by
    intro j hji
    have hcij : c + 1 ≤ (hammingDist (C i) (C j) : ℝ) := hmc.trans (hsep i j hji.symm)
    unfold hardQuery hardPoint
    cases x j
    · simp only [Bool.false_eq_true, ↓reduceIte, dist_hardPointU_hardPointU]
      exact hcij
    · simp only [↓reduceIte, dist_hardPointU_hardPointV_other]
      linarith
  have hself : dist (hardQuery C i) (hardPoint C x i) ≤ 1 := by
    unfold hardQuery hardPoint
    cases x i
    · simp
    · simp only [↓reduceIte]
      rw [dist_hardPointU_hardPointV]
  rw [isApproxNearestNeighbor_iff]
  constructor
  · rintro ⟨hpMem, hAnn⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hpMem
    by_contra hne
    have hji : j ≠ i := fun h ↦ hne (congrArg (hardPoint C x) h)
    have h1 : c + 1 ≤ dist (hardQuery C i) (hardPoint C x j) := hfar j hji
    have h2 : dist (hardQuery C i) (hardPoint C x j) ≤
        c * dist (hardQuery C i) (hardPoint C x i) :=
      hAnn (hardPoint C x i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h3 : c * dist (hardQuery C i) (hardPoint C x i) ≤ c * 1 :=
      mul_le_mul_of_nonneg_left hself hc0
    linarith
  · rintro rfl
    refine ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
    intro p' hp'
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp'
    by_cases hji : j = i
    · subst hji
      nlinarith [dist_nonneg (x := hardQuery C j) (y := hardPoint C x j)]
    · have h1 := hfar j hji
      nlinarith

/-- Explicit index-level consequence of Lemma 2: the unique valid `c`-ANN index in `hardPoint C x`
for query `hardQuery C i` is `i` itself (independent of `x`). -/
theorem forcing_lemma_idx {n m : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (C : Fin n → (Fin m → Bool))
    (hsep : ∀ i j : Fin n, i ≠ j → (m : ℝ) / 4 ≤ (hammingDist (C i) (C j) : ℝ))
    (hmc : c + 1 ≤ (m : ℝ) / 4) (x : Fin n → Bool) (i j : Fin n) :
    IsApproxNearestNeighborIdx c (hardPoint C x) (hardQuery C i) j ↔ j = i := by
  rw [isApproxNearestNeighborIdx_iff_point]
  change IsApproxNearestNeighbor c (hardDataset C x) (hardQuery C i) (hardPoint C x j) ↔ j = i
  rw [forcing_lemma hc C hsep hmc x i]
  constructor
  · intro hEq
    by_contra hji
    have hdist : c + 1 ≤ dist (hardPoint C x j) (hardPoint C x i) := by
      have hcij : c + 1 ≤ (hammingDist (C j) (C i) : ℝ) := hmc.trans (hsep j i hji)
      unfold hardPoint hardPointU hardPointV
      cases x j <;> cases x i <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Hamming.dist_eq_hammingDist,
          Hamming.ofHamming_toHamming, hammingDist_appendBit, Nat.cast_add, Nat.cast_zero,
          Nat.cast_one] <;>
        linarith
    rw [hEq, dist_self] at hdist
    linarith
  · rintro rfl
    rfl

end HardConstruction

/-! ### Theorem 2: Worst-Case Quantum Sketch Lower Bound (`thm:main`) -/

section MainLowerBound

private theorem povm_map_densityProb {A B ι : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [Fintype ι] [DecidableEq ι] (M : POVM A ι) (f : A → B) (ρ : Matrix ι ι ℂ) (b : B) :
    (M.map f).densityProb ρ b = ∑ a with f a = b, M.densityProb ρ a := by
  simp only [POVM.densityProb, POVM.map_effect, Finset.sum_mul, trace_sum, Complex.re_sum]

/-- **Theorem 2 (`\label{thm:main}`, `main.tex:333-351`)**: for any `c ≥ 1`, `p ≥ 1 / 2`, and
codewords `C : Fin n → (Fin m_code → Bool)` satisfying Lemma 1 and `m_code / 4 ≥ c + 1`, any
point-outputting `m`-qubit quantum sketch answering `c`-ANN queries `q_i` on datasets `P_x` with
success probability at least `p` satisfies `(1 - h(p)) * n ≤ m`. -/
theorem ann_quantum_sketch_lower_bound {n m_code m : ℕ} {c p : ℝ}
    (hc : 1 ≤ c) (hp : 1 / 2 ≤ p)
    (C : Fin n → (Fin m_code → Bool))
    (hsep : ∀ i j : Fin n, i ≠ j → (m_code : ℝ) / 4 ≤ (hammingDist (C i) (C j) : ℝ))
    (hmc : c + 1 ≤ (m_code : ℝ) / 4)
    (S : QuantumSketch (Fin n → Bool) (HammingCube (m_code + 1)) m)
    (hsucc : ∀ (x : Fin n → Bool) (i : Fin n),
      p ≤ S.annSuccessProb c (hardDataset C) x (hardQuery C i)) :
    (1 - binaryEntropy p) * (n : ℝ) ≤ (m : ℝ) := by
  let extractBit : HammingCube (m_code + 1) → Bool :=
    fun q ↦ Hamming.ofHamming q (Fin.last m_code)
  let Q : QRAC n m p :=
    { encode := S.encode
      isDensityMatrix_encode := S.isDensityMatrix_encode
      decode := fun i ↦ (S.decode (hardQuery C i)).map extractBit
      success_prob := fun x i ↦ by
        have hEq := S.annSuccessProb_eq_of_unique
          (forcing_lemma hc C hsep hmc x i)
        have hle := hsucc x i
        rw [hEq] at hle
        rw [povm_map_densityProb]
        have hmem : hardPoint C x i ∈
            Finset.univ.filter fun q : HammingCube (m_code + 1) ↦ extractBit q = x i := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, extractBit, hardPoint_last]
        exact hle.trans (Finset.single_le_sum
          (fun q _ ↦ (S.decode (hardQuery C i)).densityProb_nonneg
            (S.isDensityMatrix_encode x).posSemidef q) hmem) }
  exact nayak_qrac_lower_bound hp Q

/-- Concrete code length `m = max(⌈64 log₂ n⌉, ⌈4 (c + 1)⌉)` realizing `main.tex:285`. -/
noncomputable def hardCodeLength (c : ℝ) (n : ℕ) : ℕ :=
  max (Nat.ceil (64 * Real.logb 2 (n : ℝ))) (Nat.ceil (4 * (c + 1)))

/-- Ambient Hamming dimension `d = hardCodeLength c n + 1 = Θ(log n)` (`main.tex:286,336`). -/
noncomputable abbrev hardDim (c : ℝ) (n : ℕ) : ℕ :=
  hardCodeLength c n + 1

/-- `hardCodeLength c n` satisfies the Lemma 1 bound `64 log₂ n ≤ m`. -/
theorem sixty_four_logb_le_hardCodeLength (c : ℝ) (n : ℕ) :
    64 * Real.logb 2 (n : ℝ) ≤ (hardCodeLength c n : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)

/-- `hardCodeLength c n` satisfies the Lemma 2 separation bound `c + 1 ≤ m / 4`. -/
theorem add_one_le_hardCodeLength_div_four (c : ℝ) (n : ℕ) :
    c + 1 ≤ (hardCodeLength c n : ℝ) / 4 := by
  have h1 : 4 * (c + 1) ≤ (hardCodeLength c n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  linarith

/-- Explicit logarithmic upper bound on the ambient dimension: for `c ≥ 1` and `n ≥ 1`,
`hardDim c n ≤ 64 log₂ n + 4 c + 6` (`d = Θ(log n)`, `main.tex:336,354`). -/
theorem hardDim_le_logb {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    (hardDim c n : ℝ) ≤ 64 * Real.logb 2 (n : ℝ) + 4 * c + 6 := by
  have hlog0 : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast hn)
  have h1 : (Nat.ceil (64 * Real.logb 2 (n : ℝ)) : ℝ) < 64 * Real.logb 2 (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h2 : (Nat.ceil (4 * (c + 1)) : ℝ) < 4 * (c + 1) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  have hmax : (hardCodeLength c n : ℝ) ≤ 64 * Real.logb 2 (n : ℝ) + 4 * c + 5 := by
    unfold hardCodeLength
    rw [Nat.cast_max]
    exact max_le (by linarith) (by linarith)
  dsimp only [hardDim]
  push_cast
  linarith

/-- **Asymptotic impossibility of `O(log n)`-qubit sketches (`main.tex:340`)**: for every `c ≥ 1`,
constant success probability `p > 1 / 2`, and constant `K : ℝ`, there exists `N : ℕ` such that
for all `n ≥ N` there is an `n`-point hard Hamming instance in `{0, 1}^{hardDim c n}`
(with `hardDim c n = Θ(log n)`) on which every `m`-qubit quantum sketch achieving success
probability at least `p` must satisfy `K * log₂ n < m`. -/
theorem ann_quantum_sketch_not_log_qubits {c p : ℝ} (hc : 1 ≤ c) (hp : 1 / 2 < p) (K : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ C : Fin n → (Fin (hardCodeLength c n) → Bool),
        (∀ i j : Fin n, i ≠ j →
          (hardCodeLength c n : ℝ) / 4 ≤ (hammingDist (C i) (C j) : ℝ)) ∧
        ∀ (m : ℕ) (S : QuantumSketch (Fin n → Bool) (HammingCube (hardDim c n)) m),
          (∀ (x : Fin n → Bool) (i : Fin n),
            p ≤ S.annSuccessProb c (hardDataset C) x (hardQuery C i)) →
          K * Real.logb 2 (n : ℝ) < (m : ℝ) := by
  let α : ℝ := 1 - binaryEntropy p
  have hα : 0 < α := one_sub_binaryEntropy_pos hp
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let K' : ℝ := max K 0
  have hK' : 0 ≤ K' := le_max_right K 0
  let B : ℝ := K' * (2 / Real.log 2) / α + 1
  have hB : 0 < B := by positivity
  refine ⟨Nat.ceil (B ^ 2) + 1, fun n hn ↦ ?_⟩
  obtain ⟨C, hsep⟩ := exists_well_separated_code (sixty_four_logb_le_hardCodeLength c n)
  refine ⟨C, hsep, fun m S hsucc ↦ ?_⟩
  have hlb : α * (n : ℝ) ≤ (m : ℝ) :=
    ann_quantum_sketch_lower_bound hc hp.le C hsep (add_one_le_hardCodeLength_div_four c n) S hsucc
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_le : Real.logb 2 (n : ℝ) ≤ (2 / Real.log 2) * Real.sqrt (n : ℝ) := by
    have hsq : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      rw [Real.log_sqrt hn_pos.le]; ring
    have hlin : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos hsqrt_pos]
    rw [Real.logb, hsq]
    have : 2 * Real.log (Real.sqrt (n : ℝ)) / Real.log 2 =
        (2 / Real.log 2) * Real.log (Real.sqrt (n : ℝ)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hlin (by positivity)
  have hB_lt : B < Real.sqrt (n : ℝ) := by
    have hsq_lt : B ^ 2 < (n : ℝ) := by
      have hceil : B ^ 2 ≤ (Nat.ceil (B ^ 2) : ℝ) := Nat.le_ceil _
      have hnat : (Nat.ceil (B ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have := Real.sqrt_lt_sqrt (by positivity) hsq_lt
    rwa [Real.sqrt_sq hB.le] at this
  have hKlog_lt : K * Real.logb 2 (n : ℝ) < α * (n : ℝ) := by
    have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hn1)
    have h1 : K * Real.logb 2 (n : ℝ) ≤ K' * ((2 / Real.log 2) * Real.sqrt (n : ℝ)) :=
      (mul_le_mul_of_nonneg_right (le_max_left K 0) hlog_nn).trans
        (mul_le_mul_of_nonneg_left hlog_le hK')
    have h2 : K' * (2 / Real.log 2) / α < Real.sqrt (n : ℝ) := by linarith
    have h3 : K' * (2 / Real.log 2) < α * Real.sqrt (n : ℝ) := by
      linarith [(div_lt_iff₀ hα).mp h2]
    have h4 :
        K' * (2 / Real.log 2) * Real.sqrt (n : ℝ) <
          α * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
      nlinarith
    rw [Real.mul_self_sqrt hn_pos.le] at h4
    linarith
  linarith

end MainLowerBound

/-! ### Case-1 Counterexample & Index-Outputting Repair (Definition 2 vs. Theorem 2) -/

section IndexOutputtingAnalysis

/-- **Case-1 counterexample (`main.tex:151-156, 296-303, 333-351`)**: if a quantum sketch
literally outputs only an index `j ∈ Fin n` relative to the fixed-order dataset
`P_x = (p_1, ..., p_n)` (`hardPoint C x`), then for every `n ≥ 1`, `c ≥ 1`, `p ∈ (1/2, 1]`, and
every code `C` satisfying Lemma 1 and `m_code / 4 ≥ c + 1`, there exists a `0`-qubit
`IndexQuantumSketch` achieving `c`-ANN success probability `1 ≥ p` on every `x` and `i`, even
though `(1 - h(p)) * n > 0`. -/
theorem indexOnlySketch_zero_qubits_counterexample {n m_code : ℕ} {c p : ℝ}
    (hn : 1 ≤ n) (hc : 1 ≤ c) (hp : 1 / 2 < p) (hp1 : p ≤ 1)
    (C : Fin n → (Fin m_code → Bool))
    (hsep : ∀ i j : Fin n, i ≠ j → (m_code : ℝ) / 4 ≤ (hammingDist (C i) (C j) : ℝ))
    (hmc : c + 1 ≤ (m_code : ℝ) / 4) :
    ∃ S : IndexQuantumSketch (Fin n → Bool) (HammingCube (m_code + 1)) n 0,
      (∀ (x : Fin n → Bool) (i : Fin n),
        p ≤ S.annSuccessProb c (hardPoint C) x (hardQuery C i)) ∧
      (0 : ℝ) < (1 - binaryEntropy p) * (n : ℝ) := by
  classical
  have h1 : IsDensityMatrix (1 : Matrix (QubitSpace 0) (QubitSpace 0) ℂ) :=
    isDensityMatrix_one_qubitSpace_zero
  have hq_inj : Function.Injective (hardQuery C) := by
    intro i j hEq
    by_contra hij
    have hdist : c + 1 ≤ dist (hardQuery C i) (hardQuery C j) := by
      rw [hardQuery, hardQuery, dist_hardPointU_hardPointU]
      exact hmc.trans (hsep i j hij)
    rw [hEq, dist_self] at hdist
    linarith
  let i₀ : Fin n := ⟨0, by omega⟩
  let decodeIdx (q : HammingCube (m_code + 1)) : Fin n :=
    if h : ∃ i : Fin n, hardQuery C i = q then h.choose else i₀
  have hdecodeIdx (i : Fin n) : decodeIdx (hardQuery C i) = i := by
    have hex : ∃ j : Fin n, hardQuery C j = hardQuery C i := ⟨i, rfl⟩
    simp only [decodeIdx, dite_eq_left, hex]
    exact hq_inj hex.choose_spec
  let S : IndexQuantumSketch (Fin n → Bool) (HammingCube (m_code + 1)) n 0 :=
    { encode := fun _ ↦ (1 : Matrix (QubitSpace 0) (QubitSpace 0) ℂ)
      isDensityMatrix_encode := fun _ ↦ h1
      decode := fun q ↦ POVM.const (decodeIdx q) }
  refine ⟨S, fun x i ↦ ?_, mul_pos (one_sub_binaryEntropy_pos hp) (by positivity)⟩
  rw [S.annSuccessProb_eq_of_unique (forcing_lemma_idx hc C hsep hmc x i)]
  have hconst : (POVM.const (decodeIdx (hardQuery C i)) :
      POVM (Fin n) (QubitSpace 0)).densityProb 1 i = 1 := by
    rw [hdecodeIdx i]
    exact densityProb_const_one_qubitSpace_zero i
  change p ≤ (POVM.const (decodeIdx (hardQuery C i)) :
    POVM (Fin n) (QubitSpace 0)).densityProb 1 i
  linarith

/-- Swapped-pair `2n`-point indexed dataset family: for each bit `i : Fin n`, indices `2i` and
`2i + 1` hold `(u_i, v_i)` when `x i = false` and `(v_i, u_i)` when `x i = true`. -/
def swappedPairDataset {n m : ℕ} (C : Fin n → (Fin m → Bool)) (x : Fin n → Bool)
    (k : Fin (2 * n)) : HammingCube (m + 1) :=
  let i : Fin n := ⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  if (k.val % 2 = 0) ↔ (x i = false) then hardPointU C i else hardPointV C i

/-- Under `swappedPairDataset C x`, the unique valid `c`-ANN index for query `hardQuery C i` is
`2i` when `x i = false` and `2i + 1` when `x i = true`. -/
theorem swappedPair_forcing_idx {n m : ℕ} {c : ℝ} (hc : 1 ≤ c)
    (C : Fin n → (Fin m → Bool))
    (hsep : ∀ i j : Fin n, i ≠ j → (m : ℝ) / 4 ≤ (hammingDist (C i) (C j) : ℝ))
    (hmc : c + 1 ≤ (m : ℝ) / 4) (x : Fin n → Bool) (i : Fin n) (k : Fin (2 * n)) :
    IsApproxNearestNeighborIdx c (swappedPairDataset C x) (hardQuery C i) k ↔
      k = ⟨2 * i.val + if x i then 1 else 0, by split_ifs <;> omega⟩ := by
  let k₀ : Fin (2 * n) := ⟨2 * i.val + if x i then 1 else 0, by split_ifs <;> omega⟩
  have hk₀_pt : swappedPairDataset C x k₀ = hardQuery C i := by
    have hdiv : k₀.val / 2 = i.val := by
      change (2 * i.val + if x i then 1 else 0) / 2 = i.val
      cases x i <;> simp
      omega
    have hmod : (k₀.val % 2 = 0) ↔ (x i = false) := by
      change ((2 * i.val + if x i then 1 else 0) % 2 = 0) ↔ (x i = false)
      cases x i <;> simp
    simp only [swappedPairDataset, hdiv, Fin.eta, hmod, iff_self, ↓reduceIte, hardQuery]
  rw [isApproxNearestNeighborIdx_iff]
  constructor
  · intro hAnn
    have h0 : dist (hardQuery C i) (swappedPairDataset C x k) ≤ 0 := by
      have hle := hAnn k₀
      rw [hk₀_pt, dist_self, mul_zero] at hle
      exact hle
    have heq : swappedPairDataset C x k = hardQuery C i :=
      (dist_eq_zero.mp (le_antisymm h0 dist_nonneg)).symm
    let j : Fin n := ⟨k.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    have hji : j = i := by
      by_contra hne
      have hcij : c + 1 ≤ (hammingDist (C i) (C j) : ℝ) := hmc.trans (hsep i j (Ne.symm hne))
      have hdist : c + 1 ≤ dist (hardQuery C i) (swappedPairDataset C x k) := by
        change c + 1 ≤ dist (hardPointU C i)
          (if (k.val % 2 = 0) ↔ (x j = false) then hardPointU C j else hardPointV C j)
        split_ifs
        · rw [dist_hardPointU_hardPointU]; exact hcij
        · rw [dist_hardPointU_hardPointV_other]; linarith
      rw [heq, dist_self] at hdist
      linarith
    have hcond : (k.val % 2 = 0) ↔ (x j = false) := by
      by_contra hnc
      have hv : swappedPairDataset C x k = hardPointV C j := by
        change (if (k.val % 2 = 0) ↔ (x j = false) then hardPointU C j else hardPointV C j) = _
        simp [hnc]
      rw [hv, hji] at heq
      have h1 := dist_hardPointU_hardPointV C i
      rw [hardQuery] at heq
      rw [← heq, dist_self] at h1
      linarith
    rw [hji] at hcond
    ext
    have hdiv_eq : k.val / 2 = i.val := congrArg Fin.val hji
    change k.val = 2 * i.val + if x i then 1 else 0
    cases hx : x i
    · simp only [hx, iff_true] at hcond
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    · simp only [hx, Bool.true_eq_false, iff_false] at hcond
      simp only [↓reduceIte]
      omega
  · rintro rfl j
    rw [hk₀_pt, dist_self]
    exact mul_nonneg (by linarith) dist_nonneg

/-- **Sharp index-outputting repair of Theorem 2**: even under the literal index-outputting
interface of Definition 2 (`IndexQuantumSketch`), any `m`-qubit quantum sketch answering `c`-ANN
queries `q_i` on the `2n`-point swapped-pair Hamming family `swappedPairDataset C x` with success
probability at least `p ≥ 1 / 2` must satisfy `(1 - h(p)) * n ≤ m`. -/
theorem swappedPair_index_quantum_sketch_lower_bound {n m_code m : ℕ} {c p : ℝ}
    (hc : 1 ≤ c) (hp : 1 / 2 ≤ p)
    (C : Fin n → (Fin m_code → Bool))
    (hsep : ∀ i j : Fin n, i ≠ j → (m_code : ℝ) / 4 ≤ (hammingDist (C i) (C j) : ℝ))
    (hmc : c + 1 ≤ (m_code : ℝ) / 4)
    (S : IndexQuantumSketch (Fin n → Bool) (HammingCube (m_code + 1)) (2 * n) m)
    (hsucc : ∀ (x : Fin n → Bool) (i : Fin n),
      p ≤ S.annSuccessProb c (swappedPairDataset C) x (hardQuery C i)) :
    (1 - binaryEntropy p) * (n : ℝ) ≤ (m : ℝ) := by
  let parity : Fin (2 * n) → Bool := fun k ↦ decide (k.val % 2 = 1)
  let Q : QRAC n m p :=
    { encode := S.encode
      isDensityMatrix_encode := S.isDensityMatrix_encode
      decode := fun i ↦ (S.decode (hardQuery C i)).map parity
      success_prob := fun x i ↦ by
        have hEq := S.annSuccessProb_eq_of_unique
          (swappedPair_forcing_idx hc C hsep hmc x i)
        have hle := hsucc x i
        rw [hEq] at hle
        rw [povm_map_densityProb]
        let k₀ : Fin (2 * n) := ⟨2 * i.val + if x i then 1 else 0, by split_ifs <;> omega⟩
        have hmem : k₀ ∈ Finset.univ.filter fun k : Fin (2 * n) ↦ parity k = x i := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, parity, k₀]
          cases hx : x i <;> simp
        exact hle.trans (Finset.single_le_sum
          (fun k _ ↦ (S.decode (hardQuery C i)).densityProb_nonneg
            (S.isDensityMatrix_encode x).posSemidef k) hmem) }
  exact nayak_qrac_lower_bound hp Q

end IndexOutputtingAnalysis

end Papers.arxiv_2602_19259
