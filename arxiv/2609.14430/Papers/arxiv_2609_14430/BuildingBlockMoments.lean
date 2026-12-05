module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Osekowski, "On the weighted weak-type
   constant for the dyadic square function", arXiv:2609.14430, https://arxiv.org/abs/2609.14430.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14430.BuildingBlock
public import Papers.arxiv_2609_14430.LevyLaw

/-!
# Exit Distribution and Single-Block Energy Bounds for Osękowski's Building Block

This module completes the finite-trajectory analysis of the building block from Section 2.1 of
Adam Osękowski (`arXiv:2609.14430`):

1. Complete classification of terminal states `blockRun N (List.ofFn v)` over all $2^{2N}$ bit
   vectors `v : Fin (2 * N) → Bool`: either `isContinueStage N v n` holds for a unique
   $1 \le n \le N$ and the block terminates at `blockTarget N = (2^N + α⁻¹, α, 2)`, or the block
   terminates in `{blockLeftTop N, blockRightTop N, blockZeroAbs N}` where $u v = 1$.
2. Exact cylinder cardinality formula `card_filter_prefix_eq` and exit probability `\eqref{uv}`:
   $$\mathbb{P}(u_{2N} v_{2N} \neq 1) = \frac{1 - 4^{-N}}{3}.$$
3. Single-block weighted $L^2$ energy bound `\eqref{K0}`:
   $$\mathbb{E}\bigl[\varphi_{2N}^2 u_{2N} \mathbf{1}_{\{u_{2N} v_{2N} = 1\}}\bigr]
     \le \frac{9}{2}.$$

## Source correspondence

* `weak_square_example.tex`, Section 2.1, `\eqref{uv}` (lines 243–248):
  `blockRun_ofFn_of_not_continue`, `singleBlock_continue_prob`.
* `weak_square_example.tex`, Section 2.1, `\eqref{K0}` (lines 263–273):
  `singleBlock_finished_energy_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2609_14430

/-! ### Complete Terminal Classification of $2N$-Bit Trajectories -/

private lemma blockRun_ofFn_of_forall_lt_N {N : ℕ} (hN : 2 ≤ N) {v : Fin (2 * N) → Bool}
    (hall : ∀ i : Fin (2 * N), i.1 < N → v i = true) :
    blockRun N (List.ofFn v) =
      if v ⟨N, by omega⟩ then .absorbed (blockRightTop N) else .absorbed (blockLeftTop N) := by
  have htakeN : (List.ofFn v).take N = List.replicate N true := by
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
    simp only [List.length_take, List.length_ofFn, min_eq_left (show N ≤ 2 * N by omega)] at hi1
    simp only [List.getElem_take, List.getElem_ofFn, List.getElem_replicate]
    exact hall ⟨i, by omega⟩ hi1
  have hrunN : blockRun N ((List.ofFn v).take N) = .phase1Top := by
    rw [blockRun_def, htakeN, foldl_blockNext_replicate_true (by omega) le_rfl]
    simp only [lt_irrefl N, ↓reduceIte]
  have htakeN1 : (List.ofFn v).take (N + 1) =
      (List.ofFn v).take N ++ [v ⟨N, by omega⟩] := by
    rw [List.take_add_one]
    simp only [List.getElem?_ofFn, show N < 2 * N by omega, ↓reduceDIte, Option.toList_some]
  have hfull : List.ofFn v =
      (List.ofFn v).take (N + 1) ++ (List.ofFn v).drop (N + 1) :=
    (List.take_append_drop (N + 1) (List.ofFn v)).symm
  cases hvN : v ⟨N, by omega⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [hfull, blockRun_def, List.foldl_append]
    change ((List.ofFn v).drop (N + 1)).foldl (blockNext N)
      (blockRun N ((List.ofFn v).take (N + 1))) = .absorbed (blockLeftTop N)
    rw [htakeN1, hvN, blockRun_append_singleton, hrunN, blockNext_phase1Top_false,
      foldl_blockNext_absorbed]
  · rw [hfull, blockRun_def, List.foldl_append]
    change ((List.ofFn v).drop (N + 1)).foldl (blockNext N)
      (blockRun N ((List.ofFn v).take (N + 1))) = .absorbed (blockRightTop N)
    rw [htakeN1, hvN, blockRun_append_singleton, hrunN, blockNext_phase1Top_true,
      foldl_blockNext_absorbed]

/-- When `v : Fin (2 * N) → Bool` (`N ≥ 2`) does not satisfy `isContinueStage N v n` for any
`1 ≤ n ≤ N`, `blockRun N (List.ofFn v)` terminates in `.absorbed val` with `val.1 * val.2.1 = 1`.
-/
theorem blockRun_ofFn_of_not_continue {N : ℕ} (hN : 2 ≤ N) {v : Fin (2 * N) → Bool}
    (hnot : ∀ n ∈ Finset.Icc 1 N, ¬ isContinueStage N v n) :
    (∃ (_hN1 : N + 1 ≤ 2 * N),
      (∀ i : Fin (2 * N), i.1 < N → v i = true) ∧
      ((v ⟨N, by omega⟩ = false ∧ blockRun N (List.ofFn v) = .absorbed (blockLeftTop N)) ∨
       (v ⟨N, by omega⟩ = true ∧ blockRun N (List.ofFn v) = .absorbed (blockRightTop N)))) ∨
    blockRun N (List.ofFn v) = .absorbed (blockZeroAbs N) := by
  classical
  by_cases hall : ∀ i : Fin (2 * N), i.1 < N → v i = true
  · left
    refine ⟨by omega, hall, ?_⟩
    have hrun := blockRun_ofFn_of_forall_lt_N hN hall
    cases hvN : v ⟨N, by omega⟩
    · left; refine ⟨rfl, ?_⟩; simpa [hvN] using hrun
    · right; refine ⟨rfl, ?_⟩; simpa [hvN] using hrun
  · right
    push Not at hall
    have hex : ∃ k : ℕ, ∃ hk : k < N, v ⟨k, by omega⟩ = false := by
      obtain ⟨i, hiN, hne⟩ := hall
      refine ⟨i.1, hiN, ?_⟩
      cases hvi : v i <;> simp_all
    let k := Nat.find hex
    have hk_spec : ∃ hk : k < N, v ⟨k, by omega⟩ = false := Nat.find_spec hex
    obtain ⟨hkN, hvk⟩ := hk_spec
    have hk_min : ∀ i < k, ∀ hi : i < 2 * N, v ⟨i, hi⟩ = true := by
      intro i hik hi
      by_contra hne
      have hfalse : v ⟨i, hi⟩ = false := by cases h : v ⟨i, hi⟩ <;> simp_all
      exact Nat.find_min hex hik ⟨by omega, hfalse⟩
    have htake_k : (List.ofFn v).take k = List.replicate k true := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 ↦ ?_
      simp only [List.length_take, List.length_ofFn] at hi1
      simp only [List.getElem_take, List.getElem_ofFn, List.getElem_replicate]
      exact hk_min i (by omega) (by omega)
    have hrunk : blockRun N ((List.ofFn v).take k) = .phase1 k := by
      rw [blockRun_def, htake_k, foldl_blockNext_replicate_true (by omega) hkN.le]
      simp only [hkN, ↓reduceIte]
    have htake_k1 : (List.ofFn v).take (k + 1) = (List.ofFn v).take k ++ [false] := by
      rw [List.take_add_one]
      simp only [List.getElem?_ofFn, show k < 2 * N by omega, ↓reduceDIte, Option.toList_some, hvk]
    have hrunk1 : blockRun N ((List.ofFn v).take (k + 1)) = .phase2 k := by
      rw [htake_k1, blockRun_append_singleton, hrunk, blockNext_phase1_false]
    have hnot_stage := hnot (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [isContinueStage_def] at hnot_stage
    push Not at hnot_stage
    obtain ⟨i₀, hi₀_lt, hi₀_ne⟩ := hnot_stage
    have hi₀_ge : k + 1 ≤ i₀.1 := by
      by_contra hlt
      rcases lt_or_eq_of_le (show i₀.1 ≤ k by omega) with hlt' | heq
      · have h1 := hk_min i₀.1 hlt' i₀.2
        have h2 : decide (i₀.1 ≠ k + 1 - 1) = true := decide_eq_true (by omega)
        exact hi₀_ne (h1.trans h2.symm)
      · have h1 : v i₀ = false := by
          have : i₀ = ⟨k, by omega⟩ := FinSubtype_ext heq
          rw [this]; exact hvk
        have h2 : decide (i₀.1 ≠ k + 1 - 1) = false := decide_eq_false (by omega)
        exact hi₀_ne (h1.trans h2.symm)
    have hi₀_false : v i₀ = false := by
      have h2 : decide (i₀.1 ≠ k + 1 - 1) = true := decide_eq_true (by omega)
      cases hvi : v i₀ <;> simp_all
    have hex2 : ∃ r : ℕ, ∃ hr : k + 1 ≤ r ∧ r < 2 * (k + 1), v ⟨r, by omega⟩ = false :=
      ⟨i₀.1, ⟨hi₀_ge, hi₀_lt⟩, hi₀_false⟩
    let r := Nat.find hex2
    obtain ⟨⟨hr_ge, hr_lt⟩, hvr⟩ := Nat.find_spec hex2
    have hr_min : ∀ j (hj2 : j < r) (hj1 : k + 1 ≤ j), v ⟨j, by omega⟩ = true := by
      intro j hj2 hj1
      by_contra hne
      have hfalse : v ⟨j, by omega⟩ = false := by cases h : v ⟨j, by omega⟩ <;> simp_all
      exact Nat.find_min hex2 hj2 ⟨⟨hj1, by omega⟩, hfalse⟩
    have htake_r : (List.ofFn v).take r =
        (List.ofFn v).take (k + 1) ++ List.replicate (r - (k + 1)) true := by
      have hr_eq : r = (k + 1) + (r - (k + 1)) := by omega
      nth_rw 1 [hr_eq]
      rw [List.take_add]
      congr 1
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ ?_
      simp only [List.length_take, List.length_drop, List.length_ofFn] at hj1
      have hj_lt : j < r - (k + 1) := (lt_min_iff.mp hj1).1
      have hlt_r : (k + 1) + j < r := by dsimp only [r] at hj_lt ⊢; omega
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_replicate]
      exact hr_min ((k + 1) + j) hlt_r (by omega)
    have hrunr : blockRun N ((List.ofFn v).take r) = .phase2 (k - (r - (k + 1))) := by
      rw [htake_r, blockRun_def, List.foldl_append]
      change ((List.replicate (r - (k + 1)) true).foldl (blockNext N)
        (blockRun N ((List.ofFn v).take (k + 1)))) = .phase2 (k - (r - (k + 1)))
      rw [hrunk1, foldl_blockNext_phase2_replicate_true N k (r - (k + 1)) (by omega)]
      simp only [show r - (k + 1) ≤ k by omega, ↓reduceIte]
    have htake_r1 : (List.ofFn v).take (r + 1) = (List.ofFn v).take r ++ [false] := by
      rw [List.take_add_one]
      simp only [List.getElem?_ofFn, show r < 2 * N by omega, ↓reduceDIte, Option.toList_some]
      rw [hvr]
    have hrunr1 : blockRun N ((List.ofFn v).take (r + 1)) = .absorbed (blockZeroAbs N) := by
      rw [htake_r1, blockRun_append_singleton, hrunr]
      cases hdiff : k - (r - (k + 1)) <;>
        simp [blockNext_phase2_zero_false, blockNext_phase2_succ_false]
    have hfull : List.ofFn v = (List.ofFn v).take (r + 1) ++ (List.ofFn v).drop (r + 1) :=
      (List.take_append_drop (r + 1) (List.ofFn v)).symm
    rw [hfull, blockRun_def, List.foldl_append]
    change ((List.ofFn v).drop (r + 1)).foldl (blockNext N)
      (blockRun N ((List.ofFn v).take (r + 1))) = .absorbed (blockZeroAbs N)
    rw [hrunr1, foldl_blockNext_absorbed]
where
  FinSubtype_ext {n : ℕ} {a b : Fin n} (h : a.1 = b.1) : a = b := Fin.ext h

/-- Whether `blockRun N (List.ofFn v)` terminates at `blockTarget N` (`u * v ≠ 1`) is equivalent
to `∃ n ∈ Finset.Icc 1 N, isContinueStage N v n`. -/
theorem blockEval_prod_ne_one_iff {N : ℕ} (hN : 2 ≤ N) (v : Fin (2 * N) → Bool) :
    (let out := blockEval N (blockRun N (List.ofFn v)); out.1 * out.2.1 ≠ 1) ↔
      ∃ n ∈ Finset.Icc 1 N, isContinueStage N v n := by
  dsimp only
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    rcases blockRun_ofFn_of_not_continue hN hnot with ⟨_, _, ⟨_, hL⟩ | ⟨_, hR⟩⟩ | h0
    · rw [hL] at hne
      simp only [blockEval_absorbed, blockLeftTop_def] at hne
      exact hne (one_sub_betaParam_mul_one_add N)
    · rw [hR] at hne
      simp only [blockEval_absorbed, blockRightTop_def] at hne
      exact hne (one_add_betaParam_mul_one_sub N)
    · rw [h0] at hne
      simp only [blockEval_absorbed, blockZeroAbs_def] at hne
      exact hne (inv_mul_cancel₀ (alphaParam_pos N).ne')
  · rintro ⟨n, hn, hv⟩
    simp only [Finset.mem_Icc] at hn
    obtain ⟨_, _, _, hrun⟩ := blockRun_take_of_isContinueStage hN hn.1 hn.2 hv
    rw [hrun]
    simp only [blockEval_absorbed, blockTarget_def]
    have hgt : 1 < ((2 : ℝ) ^ N + (alphaParam N)⁻¹) * alphaParam N := by
      have ha := alphaParam_pos N
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
      calc (1 : ℝ) = (alphaParam N)⁻¹ * alphaParam N := (inv_mul_cancel₀ ha.ne').symm
        _ < ((2 : ℝ) ^ N + (alphaParam N)⁻¹) * alphaParam N := by nlinarith
    exact hgt.ne'

/-! ### Prefix Counting and Exact Exit Probability `\eqref{uv}` -/

/-- Exact number of boolean vectors in `Fin M → Bool` matching a fixed prefix `p : Fin L → Bool`
(`L ≤ M`) is `2 ^ (M - L)`. -/
theorem card_filter_prefix_eq {M L : ℕ} (hLM : L ≤ M) (p : Fin L → Bool) :
    (Finset.univ.filter fun v : Fin M → Bool ↦ ∀ i : Fin L, v ⟨i.1, by omega⟩ = p i).card =
      2 ^ (M - L) := by
  let e : {v : Fin M → Bool // ∀ i : Fin L, v ⟨i.1, by omega⟩ = p i} ≃ (Fin (M - L) → Bool) :=
    { toFun := fun v j ↦ v.1 ⟨L + j.1, by omega⟩
      invFun := fun w ↦
        ⟨fun k ↦ if hk : k.1 < L then p ⟨k.1, hk⟩ else w ⟨k.1 - L, by omega⟩,
          fun i ↦ by simp [i.2]⟩
      left_inv := fun v ↦ by
        ext k
        by_cases hk : k.1 < L
        · simp [hk, v.2 ⟨k.1, hk⟩]
        · simp only [hk, ↓reduceDIte]
          have hfin : (⟨L + (k.1 - L), by omega⟩ : Fin M) = k := Fin.ext (by dsimp only; omega)
          rw [hfin]
      right_inv := fun w ↦ by
        ext j
        have hnot : ¬ (L + j.1 < L) := by omega
        simp only [hnot, ↓reduceDIte]
        have hfin : (⟨L + j.1 - L, by omega⟩ : Fin (M - L)) = j := Fin.ext (by dsimp only; omega)
        rw [hfin] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Cardinality of the `n`-th continuing cylinder `isContinueStage N v n` (`1 ≤ n ≤ N`) is
`2 ^ (2 * N - 2 * n)`. -/
theorem card_isContinueStage {N n : ℕ} (_hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (Finset.univ.filter fun v : Fin (2 * N) → Bool ↦ isContinueStage N v n).card =
      2 ^ (2 * N - 2 * n) := by
  have hL : 2 * n ≤ 2 * N := by omega
  have heq : (Finset.univ.filter fun v : Fin (2 * N) → Bool ↦ isContinueStage N v n) =
      Finset.univ.filter fun v : Fin (2 * N) → Bool ↦
        ∀ i : Fin (2 * n), v ⟨i.1, by omega⟩ = decide (i.1 ≠ n - 1) := by
    congr 1
    ext v
    simp only [isContinueStage_def]
    exact ⟨fun h i ↦ h ⟨i.1, by omega⟩ i.2, fun h i hi ↦ h ⟨i.1, hi⟩⟩
  rw [heq]
  exact card_filter_prefix_eq hL fun i : Fin (2 * n) ↦ decide (i.1 ≠ n - 1)

/-- Display `\eqref{uv}`: the proportion of `2N`-bit trajectories exiting at `u_{2N} v_{2N} ≠ 1`
equals `(1 - 4^{-N}) / 3`. -/
theorem singleBlock_continue_prob {N : ℕ} (hN : 2 ≤ N) :
    ((Finset.univ.filter fun v : Fin (2 * N) → Bool ↦
      let out := blockEval N (blockRun N (List.ofFn v))
      out.1 * out.2.1 ≠ 1).card : ℝ) / (2 : ℝ) ^ (2 * N) = (1 - (4 : ℝ)⁻¹ ^ N) / 3 := by
  have hfilter :
      (Finset.univ.filter fun v : Fin (2 * N) → Bool ↦
        let out := blockEval N (blockRun N (List.ofFn v))
        out.1 * out.2.1 ≠ 1) =
      (Finset.Icc 1 N).biUnion fun n ↦
        Finset.univ.filter fun v : Fin (2 * N) → Bool ↦ isContinueStage N v n := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      blockEval_prod_ne_one_iff hN]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 N) : Set ℕ) fun n ↦
      Finset.univ.filter fun v : Fin (2 * N) → Bool ↦ isContinueStage N v n := by
    intro m hm n hn hmn
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro v hvm hvn
    rw [Finset.mem_filter] at hvm hvn
    exact hmn (isContinueStage_inj (Finset.mem_coe.mp hm) (Finset.mem_coe.mp hn) hvm.2 hvn.2)
  rw [hfilter, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
  have hterm :
      ∑ n ∈ Finset.Icc 1 N,
        ((Finset.univ.filter fun v : Fin (2 * N) → Bool ↦ isContinueStage N v n).card : ℝ) /
          (2 : ℝ) ^ (2 * N) =
      ∑ n ∈ Finset.Icc 1 N, (4 : ℝ)⁻¹ ^ n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    simp only [Finset.mem_Icc] at hn
    rw [card_isContinueStage hn.1 hn.2, Nat.cast_pow, Nat.cast_ofNat]
    have hsplit : 2 * N = (2 * N - 2 * n) + 2 * n := by omega
    nth_rw 2 [hsplit]
    rw [pow_add, div_mul_eq_div_div, div_self (by positivity), one_div, pow_mul, inv_pow]
    norm_num
  rw [hterm, sum_Icc_inv_four_pow_real N]

/-! ### Single-Block Weighted $L^2$ Energy Estimate `\eqref{K0}` -/

/-- Display `\eqref{K0}`: on the event `{u_{2N} v_{2N} = 1}`, the single-block expectation
`𝔼[φ_{2N}^2 u_{2N} 1_{u_{2N} v_{2N} = 1}]` is at most `9 / 2` (hence `≤ 8`). -/
theorem singleBlock_finished_energy_le {N : ℕ} (hN : 2 ≤ N) :
    (1 / (2 : ℝ) ^ (2 * N)) *
      ∑ v : Fin (2 * N) → Bool,
        (let out := blockEval N (blockRun N (List.ofFn v))
         if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0) ≤ 9 / 2 := by
  let pL : Fin (N + 1) → Bool := fun i ↦ decide (i.1 < N)
  let pR : Fin (N + 1) → Bool := fun _ ↦ true
  let SL := Finset.univ.filter fun v : Fin (2 * N) → Bool ↦
    ∀ i : Fin (N + 1), v ⟨i.1, by omega⟩ = pL i
  let SR := Finset.univ.filter fun v : Fin (2 * N) → Bool ↦
    ∀ i : Fin (N + 1), v ⟨i.1, by omega⟩ = pR i
  have hdisjLR : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    rw [Finset.mem_filter] at hvL hvR
    have h1 := hvL.2 ⟨N, by omega⟩
    have h2 := hvR.2 ⟨N, by omega⟩
    simp only [pL, pR, lt_irrefl, decide_false] at h1 h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  have hterm_eq : ∀ v : Fin (2 * N) → Bool,
      (let out := blockEval N (blockRun N (List.ofFn v))
       if out.1 * out.2.1 = 1 then out.2.2 ^ 2 * out.1 else 0) =
      (if v ∈ SL then (seqY N * (1 + betaParam N)) ^ 2 * ((1 - betaParam N) * (alphaParam N)⁻¹)
       else 0) +
      (if v ∈ SR then (seqY N * (1 - betaParam N)) ^ 2 * ((1 + betaParam N) * (alphaParam N)⁻¹)
       else 0) := by
    intro v
    dsimp only
    by_cases hcont : ∃ n ∈ Finset.Icc 1 N, isContinueStage N v n
    · have hne : (blockEval N (blockRun N (List.ofFn v))).1 *
          (blockEval N (blockRun N (List.ofFn v))).2.1 ≠ 1 :=
        (blockEval_prod_ne_one_iff hN v).mpr hcont
      simp only [hne, ↓reduceIte]
      obtain ⟨n, hn, hv⟩ := hcont
      simp only [Finset.mem_Icc] at hn
      have hnotL : v ∉ SL := by
        intro hvL
        have h1 := hv ⟨n - 1, by omega⟩ (by dsimp only; omega)
        have h2 := (Finset.mem_filter.mp hvL).2 ⟨n - 1, by omega⟩
        simp only [ne_eq, not_true_eq_false, decide_false] at h1
        simp only [pL, show n - 1 < N by omega, decide_true] at h2
        rw [h1] at h2
        exact Bool.false_ne_true h2
      have hnotR : v ∉ SR := by
        intro hvR
        have h1 := hv ⟨n - 1, by omega⟩ (by dsimp only; omega)
        have h2 := (Finset.mem_filter.mp hvR).2 ⟨n - 1, by omega⟩
        simp only [ne_eq, not_true_eq_false, decide_false] at h1
        simp only [pR] at h2
        rw [h1] at h2
        exact Bool.false_ne_true h2
      simp [hnotL, hnotR]
    · push Not at hcont
      rcases blockRun_ofFn_of_not_continue hN hcont with ⟨_, hall, ⟨hvN, hL⟩ | ⟨hvN, hR⟩⟩ | h0
      · have hvL : v ∈ SL := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
          by_cases hiN : i.1 < N
          · simp [pL, hiN, hall ⟨i.1, by omega⟩ hiN]
          · have heq : i.1 = N := by omega
            have hfin : (⟨i.1, by omega⟩ : Fin (2 * N)) = ⟨N, by omega⟩ := Fin.ext heq
            simp [pL, hiN, hfin, hvN]
        have hvnotR : v ∉ SR := fun hvR ↦ Finset.disjoint_left.mp hdisjLR hvL hvR
        rw [hL]
        simp only [blockEval_absorbed, blockLeftTop_def, one_sub_betaParam_mul_one_add N,
          ↓reduceIte, hvL, hvnotR, add_zero]
      · have hvR : v ∈ SR := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ ?_⟩
          by_cases hiN : i.1 < N
          · simp [pR, hall ⟨i.1, by omega⟩ hiN]
          · have heq : i.1 = N := by omega
            have hfin : (⟨i.1, by omega⟩ : Fin (2 * N)) = ⟨N, by omega⟩ := Fin.ext heq
            simp [pR, hfin, hvN]
        have hvnotL : v ∉ SL := fun hvL ↦ Finset.disjoint_left.mp hdisjLR hvL hvR
        rw [hR]
        simp only [blockEval_absorbed, blockRightTop_def, one_add_betaParam_mul_one_sub N,
          ↓reduceIte, hvR, hvnotL, zero_add]
      · rw [h0]
        simp only [blockEval_absorbed, blockZeroAbs_def, inv_mul_cancel₀ (alphaParam_pos N).ne',
          ↓reduceIte, sq, zero_mul]
        have hnotL : v ∉ SL := by
          intro hvL
          have h1 := (Finset.mem_filter.mp hvL).2 ⟨N, by omega⟩
          simp only [pL, lt_irrefl, decide_false] at h1
          have hall' : ∀ i : Fin (2 * N), i.1 < N → v i = true := fun i hi ↦ by
            simpa [pL, hi] using (Finset.mem_filter.mp hvL).2 ⟨i.1, by omega⟩
          have hrun := blockRun_ofFn_of_forall_lt_N hN hall'
          simp only [h1, Bool.false_eq_true, ↓reduceIte, h0] at hrun
          simp only [BlockState.absorbed.injEq, blockZeroAbs_def, blockLeftTop_def,
            Prod.mk.injEq] at hrun
          have hy_pos : 0 < seqY N := by rw [seqY_def]; positivity
          have hb_pos : 0 < 1 + betaParam N := by linarith [betaParam_pos N]
          linarith [mul_pos hy_pos hb_pos]
        have hnotR : v ∉ SR := by
          intro hvR
          have h1 : v ⟨N, by omega⟩ = true := by
            simpa [pR] using (Finset.mem_filter.mp hvR).2 ⟨N, by omega⟩
          have hall' : ∀ i : Fin (2 * N), i.1 < N → v i = true := fun i hi ↦ by
            simpa [pR] using (Finset.mem_filter.mp hvR).2 ⟨i.1, by omega⟩
          have hrun := blockRun_ofFn_of_forall_lt_N hN hall'
          simp only [h1, ↓reduceIte, h0] at hrun
          simp only [BlockState.absorbed.injEq, blockZeroAbs_def, blockRightTop_def,
            Prod.mk.injEq] at hrun
          have hy_pos : 0 < seqY N := by rw [seqY_def]; positivity
          have hb_pos : 0 < 1 - betaParam N := sub_pos.mpr (betaParam_lt_one N)
          linarith [mul_pos hy_pos hb_pos]
        simp [hnotL, hnotR]
  simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  have hcardL : (SL.card : ℝ) = (2 : ℝ) ^ (N - 1) := by
    have hc := card_filter_prefix_eq (show N + 1 ≤ 2 * N by omega) pL
    have hsub : 2 * N - (N + 1) = N - 1 := by omega
    rw [hsub] at hc
    exact_mod_cast hc
  have hcardR : (SR.card : ℝ) = (2 : ℝ) ^ (N - 1) := by
    have hc := card_filter_prefix_eq (show N + 1 ≤ 2 * N by omega) pR
    have hsub : 2 * N - (N + 1) = N - 1 := by omega
    rw [hsub] at hc
    exact_mod_cast hc
  rw [hcardL, hcardR]
  have h2split : (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ N * ((2 : ℝ) ^ (N - 1) * 2) := by
    have hN1 : N = (N - 1) + 1 := by omega
    calc (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ (N + N) := by ring_nf
      _ = (2 : ℝ) ^ N * (2 : ℝ) ^ N := pow_add _ _ _
      _ = (2 : ℝ) ^ N * ((2 : ℝ) ^ (N - 1) * 2) := by
          nth_rw 2 [hN1]; rw [pow_succ (2 : ℝ) (N - 1)]
  have h2Nm1_ne : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
  have h2N_ne : (2 : ℝ) ^ N ≠ 0 := by positivity
  have hexact :
      (1 / (2 : ℝ) ^ (2 * N)) *
        ((2 : ℝ) ^ (N - 1) *
            ((seqY N * (1 + betaParam N)) ^ 2 * ((1 - betaParam N) * (alphaParam N)⁻¹)) +
          (2 : ℝ) ^ (N - 1) *
            ((seqY N * (1 - betaParam N)) ^ 2 * ((1 + betaParam N) * (alphaParam N)⁻¹))) =
      (2 : ℝ)⁻¹ ^ N * (seqY N) ^ 2 * (alphaParam N)⁻¹ * (1 - (betaParam N) ^ 2) := by
    rw [h2split, inv_pow]
    field_simp [h2Nm1_ne, h2N_ne]
    ring
  rw [hexact]
  have hy_le := seqY_le_three_halves_two_pow hN
  have hy_nonneg : 0 ≤ seqY N := by rw [seqY_def]; positivity
  have hy_sq : (seqY N) ^ 2 ≤ (9 / 4 : ℝ) * ((2 : ℝ) ^ N) ^ 2 := by
    nlinarith
  have ha_lo : 1 / 2 < alphaParam N := half_lt_alphaParam hN
  have hainv_le : (alphaParam N)⁻¹ ≤ 2 := by
    have h := inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 2) ha_lo
    have hhalf : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
    linarith
  have hb_nonneg : 0 ≤ 1 - (betaParam N) ^ 2 := by
    have hb1 := betaParam_lt_one N
    have hb0 := betaParam_pos N
    nlinarith
  have hb_le := one_sub_betaParam_sq_le hN
  have h2inv_sq : (2 : ℝ)⁻¹ ^ N * ((2 : ℝ) ^ N) ^ 2 * (2 : ℝ)⁻¹ ^ N = 1 := by
    have hmul : (2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
    calc (2 : ℝ)⁻¹ ^ N * ((2 : ℝ) ^ N) ^ 2 * (2 : ℝ)⁻¹ ^ N
        = ((2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N) * ((2 : ℝ)⁻¹ ^ N * (2 : ℝ) ^ N) := by ring
      _ = 1 := by rw [hmul, mul_one]
  calc (2 : ℝ)⁻¹ ^ N * (seqY N) ^ 2 * (alphaParam N)⁻¹ * (1 - (betaParam N) ^ 2)
      ≤ (2 : ℝ)⁻¹ ^ N * ((9 / 4 : ℝ) * ((2 : ℝ) ^ N) ^ 2) * 2 * ((2 : ℝ)⁻¹ ^ N) := by
        gcongr
    _ = (9 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ N * ((2 : ℝ) ^ N) ^ 2 * (2 : ℝ)⁻¹ ^ N) := by ring
    _ = 9 / 2 := by rw [h2inv_sq, mul_one]

end Papers.arxiv_2609_14430
