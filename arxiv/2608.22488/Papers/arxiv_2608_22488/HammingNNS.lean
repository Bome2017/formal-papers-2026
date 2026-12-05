module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Krauthgamer, Asaf Petruschka, Nir
   Petruschka, "Fast Metric Decompositions in High Dimension", arXiv:2608.22488,
   https://arxiv.org/abs/2608.22488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2608_22488.HammingTree

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Approximate Nearest-Neighbor Search in Low-Dimensional Hamming Space (Lemma 3.3)

Unconditional formalization of Lemma 3.3 (`lem:det-NNS`, `main.tex:1250-1278`) under standard Lean
axioms, assembling the exact-match binary trie and dyadic-scale binary search over
compressed-right-spine active-coordinate `ScaleTree`s from `HammingTree`.

## Main definitions

- `scaleBinSearch`: step-counted binary search over dyadic scales `2^0, ..., 2^{L-1}` returning a
  `(2 * cProd)`-approximate nearest neighbor in `prodDist`.
- `hammingDetANN`: deterministic `DetANN` for $n$-point datasets in `HammingCube D`
  ($D \le C \log_2 n$).

## Main results

- `lem_det_NNS`: Lemma 3.3 (`lem:det-NNS`, `main.tex:1250-1278`), establishing approximation
  $O(\epsilon^{-2} \log\log n)$, query time $O(\log n)$, space
  $\tilde{O}(\epsilon^{-1} n^{1+\epsilon})$, and preprocessing time $\mathrm{poly}(n)$.
-/

public section

namespace Papers.arxiv_2608_22488

/-! ### Elementary logarithm bounds -/

/-- For every $y > 0$, $\log_2 y \le y$. -/
theorem logb_two_le_self {y : ℝ} (hy : 0 < y) : Real.logb 2 y ≤ y := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hsub : Real.log (y / 2) ≤ y / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hsplit : Real.log y = Real.log (y / 2) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num), div_mul_cancel₀ y (by norm_num)]
  have hle : Real.log y ≤ y * Real.log 2 := by nlinarith
  rw [Real.logb, div_le_iff₀ hlog2_pos]
  exact hle

/-- Natural-number binary log is bounded by `Real.logb 2`. -/
theorem nat_log_two_le_logb {m : ℕ} (hm : 1 ≤ m) : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by
  have hpow : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
  rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
  rwa [Real.rpow_natCast]

/-! ### Dyadic-scale binary search over `ScaleTree`s -/

/-- Recursive step-counted binary search over dyadic scales `lo ≤ hi < L`. -/
private def scaleBinSearchLoop {D b L : ℕ} (r cProd : ℕ) (trees : Fin L → ScaleTree D b)
    (q : HammingCube D) (lo hi : ℕ) (hhi : hi < L) (best : HammingCube D) :
    Timed (HammingCube D) :=
  if hlt : lo < hi then
    let mid : ℕ := (lo + hi) / 2
    have hmid_lt : mid < L := by omega
    let res := (trees ⟨mid, hmid_lt⟩).query q
    let check : Timed Bool := Timed.tick r (decide (prodDist D b r q res.val ≤ cProd * 2 ^ mid))
    Timed.bind res (fun p =>
      Timed.bind check (fun ok =>
        if ok then
          scaleBinSearchLoop r cProd trees q lo mid hmid_lt p
        else
          scaleBinSearchLoop r cProd trees q (mid + 1) hi hhi best))
  else
    Timed.pure best
termination_by hi - lo

private theorem scaleBinSearchLoop_mem {D b L : ℕ} (r cProd : ℕ) (trees : Fin L → ScaleTree D b)
    {P : Finset (HammingCube D)} (hmem : ∀ k : Fin L, ∀ x, ((trees k).query x).val ∈ P)
    (q : HammingCube D) (lo hi : ℕ) (hhi : hi < L) (best : HammingCube D) (hbest : best ∈ P) :
    (scaleBinSearchLoop r cProd trees q lo hi hhi best).val ∈ P := by
  unfold scaleBinSearchLoop
  split_ifs with hlt
  · simp only [Timed.bind_val]
    split_ifs
    · exact scaleBinSearchLoop_mem r cProd trees hmem q lo ((lo + hi) / 2) _ _ (hmem _ q)
    · exact scaleBinSearchLoop_mem r cProd trees hmem q ((lo + hi) / 2 + 1) hi hhi best hbest
  · simpa using hbest
termination_by hi - lo

private theorem scaleBinSearchLoop_steps_le {D b L : ℕ} (r cProd maxTreeSteps : ℕ)
    (trees : Fin L → ScaleTree D b)
    (htree : ∀ k : Fin L, ∀ x, ((trees k).query x).steps ≤ maxTreeSteps)
    (q : HammingCube D) (lo hi : ℕ) (hhi : hi < L) (best : HammingCube D) :
    (scaleBinSearchLoop r cProd trees q lo hi hhi best).steps ≤
      (if lo < hi then Nat.log 2 (hi - lo) + 1 else 0) * (maxTreeSteps + r) := by
  unfold scaleBinSearchLoop
  split_ifs with hlt
  · simp only [Timed.bind_steps, Timed.tick_steps]
    have hqstep := htree ⟨(lo + hi) / 2, by omega⟩ q
    split_ifs
    · have ih := scaleBinSearchLoop_steps_le r cProd maxTreeSteps trees htree q lo
        ((lo + hi) / 2) (by omega) ((trees ⟨(lo + hi) / 2, by omega⟩).query q).val
      have hsub : (lo + hi) / 2 - lo ≤ (hi - lo) / 2 := by omega
      have hlog : (if lo < (lo + hi) / 2 then Nat.log 2 ((lo + hi) / 2 - lo) + 1 else 0) + 1 ≤
          Nat.log 2 (hi - lo) + 1 := by
        split_ifs with h1
        · have hle := Nat.log_mono_right (b := 2) hsub
          have hdiv : Nat.log 2 ((hi - lo) / 2) + 1 = Nat.log 2 (hi - lo) := by
            have hge2 : 2 ≤ hi - lo := by omega
            have hstep := Nat.log_div_base 2 (hi - lo)
            have hpos : 1 ≤ Nat.log 2 (hi - lo) := Nat.log_pos (by omega) hge2
            omega
          omega
        · omega
      have hmul : ((if lo < (lo + hi) / 2 then Nat.log 2 ((lo + hi) / 2 - lo) + 1 else 0) + 1) *
            (maxTreeSteps + r) ≤ (Nat.log 2 (hi - lo) + 1) * (maxTreeSteps + r) :=
        Nat.mul_le_mul_right _ hlog
      linarith
    · have ih := scaleBinSearchLoop_steps_le r cProd maxTreeSteps trees htree q
        ((lo + hi) / 2 + 1) hi hhi best
      have hsub : hi - ((lo + hi) / 2 + 1) ≤ (hi - lo) / 2 := by omega
      have hlog : (if (lo + hi) / 2 + 1 < hi then
            Nat.log 2 (hi - ((lo + hi) / 2 + 1)) + 1 else 0) + 1 ≤
          Nat.log 2 (hi - lo) + 1 := by
        split_ifs with h1
        · have hle := Nat.log_mono_right (b := 2) hsub
          have hdiv : Nat.log 2 ((hi - lo) / 2) + 1 = Nat.log 2 (hi - lo) := by
            have hge2 : 2 ≤ hi - lo := by omega
            have hstep := Nat.log_div_base 2 (hi - lo)
            have hpos : 1 ≤ Nat.log 2 (hi - lo) := Nat.log_pos (by omega) hge2
            omega
          omega
        · omega
      have hmul : ((if (lo + hi) / 2 + 1 < hi then
            Nat.log 2 (hi - ((lo + hi) / 2 + 1)) + 1 else 0) + 1) * (maxTreeSteps + r) ≤
          (Nat.log 2 (hi - lo) + 1) * (maxTreeSteps + r) :=
        Nat.mul_le_mul_right _ hlog
      linarith
  · simp
termination_by hi - lo

private theorem scaleBinSearchLoop_approx {D b L : ℕ} (r cProd : ℕ)
    (trees : Fin L → ScaleTree D b) {P : Finset (HammingCube D)}
    (hsound : ∀ k : Fin L, ∀ q : HammingCube D, ∀ x ∈ P,
      prodDist D b r q x ≤ 2 ^ k.val → prodDist D b r q ((trees k).query q).val ≤ cProd * 2 ^ k.val)
    (q : HammingCube D) (hq_pos : ∀ x ∈ P, 1 ≤ prodDist D b r q x)
    (lo hi : ℕ) (hlo_le : lo ≤ hi) (hhi : hi < L) (best : HammingCube D)
    (hinv_lo : ∀ k < lo, ∀ x ∈ P, 2 ^ k < prodDist D b r q x)
    (hinv_hi : prodDist D b r q best ≤ cProd * 2 ^ hi) :
    ∀ x ∈ P, prodDist D b r q (scaleBinSearchLoop r cProd trees q lo hi hhi best).val ≤
      2 * cProd * prodDist D b r q x := by
  unfold scaleBinSearchLoop
  split_ifs with hlt
  · simp only [Timed.bind_val]
    set mid := (lo + hi) / 2
    have hmid_lt : mid < L := by omega
    split_ifs with hok
    · rw [Timed.tick_val] at hok
      have hle : prodDist D b r q ((trees ⟨mid, hmid_lt⟩).query q).val ≤ cProd * 2 ^ mid :=
        of_decide_eq_true hok
      exact scaleBinSearchLoop_approx r cProd trees hsound q hq_pos lo mid (by omega) hmid_lt _
        hinv_lo hle
    · rw [Timed.tick_val] at hok
      have hgt : cProd * 2 ^ mid < prodDist D b r q ((trees ⟨mid, hmid_lt⟩).query q).val :=
        Nat.lt_of_not_le (of_decide_eq_false (Bool.eq_false_iff.2 hok))
      have hinv_lo' : ∀ k < mid + 1, ∀ x ∈ P, 2 ^ k < prodDist D b r q x := by
        intro k hk x hx
        by_contra hle_x
        push Not at hle_x
        have hpow : 2 ^ k ≤ 2 ^ mid := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hres := hsound ⟨mid, hmid_lt⟩ q x hx (hle_x.trans hpow)
        dsimp only at hres
        omega
      exact scaleBinSearchLoop_approx r cProd trees hsound q hq_pos (mid + 1) hi (by omega) hhi
        best hinv_lo' hinv_hi
  · intro x hx
    simp only [Timed.pure_val]
    have heq : lo = hi := by omega
    subst heq
    rcases Nat.eq_zero_or_pos lo with rfl | hpos
    · have h1 := hq_pos x hx
      simp only [pow_zero, mul_one] at hinv_hi
      nlinarith
    · have hprev := hinv_lo (lo - 1) (by omega) x hx
      have h2 : 2 ^ lo = 2 * 2 ^ (lo - 1) := by
        conv_lhs => rw [show lo = (lo - 1) + 1 by omega, pow_succ, mul_comm]
      nlinarith
termination_by hi - lo

/-! ### Complete `DetANN` construction and proof of Lemma 3.3 (`main.tex:1250-1278`) -/

/-- Exact-match fallback `DetANN`: checks `q ∈ P` via a binary trie of depth `D` in `≤ D + 1`
steps and otherwise returns a fixed element of `P`. -/
private noncomputable def exactFallbackANN {D : ℕ} (P : Finset (HammingCube D)) (hP : P.Nonempty) :
    DetANN P := by
  classical
  let trie := BitTrie.ofFinset D (P.image Hamming.ofHamming)
  let p0 : HammingCube D := hP.choose
  have hp0 : p0 ∈ P := hP.choose_spec
  refine
    { space := trie.nodes + 1
      prepSteps := trie.nodes + 1
      query := fun q =>
        Timed.bind (trie.lookupTimed (Hamming.ofHamming q)) (fun found =>
          if found then Timed.tick 1 q else Timed.tick 1 p0)
      query_mem := fun q => ?_ }
  simp only [Timed.bind_val]
  split_ifs with hf
  · have hmem := (BitTrie.lookupTimed_ofFinset_iff D (P.image Hamming.ofHamming)
      (Hamming.ofHamming q)).1 hf
    obtain ⟨x, hxP, hxeq⟩ := Finset.mem_image.1 hmem
    have : q = x := by
      rw [← Hamming.toHamming_ofHamming q, ← Hamming.toHamming_ofHamming x, hxeq]
    rwa [this]
  · exact hp0

/-- Deterministic ANN data structure for nonempty datasets `P` in `HammingCube D` with `|P| ≤ n`
($n \ge 16$, $D \le C \log_2 n$, `lem:det-NNS`, `main.tex:1250-1278`). -/
noncomputable def hammingDetANNOfLe {D : ℕ} (n : ℕ) (hn : 16 ≤ n) (P : Finset (HammingCube D))
    (hPne : P.Nonempty) (hPn : P.card ≤ n) {ε : ℝ} (hε0 : 0 < ε) : DetANN P := by
  classical
  let hn4 : 4 ≤ n := by omega
  let δ : ℝ := ε / 3
  have hδ0 : 0 < δ := by positivity
  if hsmall : D = 0 ∨ ε ≤ Real.logb 2 (Real.logb 2 n) / Real.logb 2 n then
    exact exactFallbackANN P hPne
  else
    let trie := BitTrie.ofFinset D (P.image Hamming.ofHamming)
    let p0 : HammingCube D := hPne.choose
    have hp0 : p0 ∈ P := hPne.choose_spec
    let b : ℕ := max 1 (Nat.floor (δ * Real.logb 2 n))
    let r : ℕ := (D + b - 1) / b
    let q : ℕ := max 2 (Nat.floor (Real.logb 2 n))
    let L : ℕ := Nat.log 2 D + 2
    let K : ℕ := splitRadiusBudget n δ
    let cProd : ℕ := 8 * K + 3
    let trees : Fin L → ScaleTree D b := fun k =>
      buildScaleTree D b r (2 ^ k.val) n q δ p0 hn4 hδ0 P hPn 0
    let scaleSpace : ℕ := ∑ k : Fin L, (2 * (trees k).totalNodes + 2 ^ b * (trees k).peelNodes)
    let scalePrep : ℕ := ∑ k : Fin L,
      ((trees k).peelNodes * (2 * K * n ^ 2 * b + 2 ^ b * n * b) + (trees k).totalNodes)
    refine
      { space := trie.nodes + scaleSpace
        prepSteps := trie.nodes + scalePrep
        query := fun x =>
          Timed.bind (trie.lookupTimed (Hamming.ofHamming x)) (fun found =>
            if found then Timed.tick 1 x
            else
              let hi : ℕ := L - 1
              have hhi : hi < L := by omega
              let init := (trees ⟨hi, hhi⟩).query x
              Timed.bind init (fun best0 =>
                scaleBinSearchLoop r cProd trees x 0 hi hhi best0))
        query_mem := fun x => ?_ }
    simp only [Timed.bind_val]
    split_ifs with hf
    · have hmem := (BitTrie.lookupTimed_ofFinset_iff D (P.image Hamming.ofHamming)
        (Hamming.ofHamming x)).1 hf
      obtain ⟨y, hyP, hyeq⟩ := Finset.mem_image.1 hmem
      have : x = y := by
        rw [← Hamming.toHamming_ofHamming x, ← Hamming.toHamming_ofHamming y, hyeq]
      rwa [this]
    · have htree_mem : ∀ k : Fin L, ∀ z, ((trees k).query z).val ∈ P := fun k z =>
        (buildScaleTree_spec D b r (2 ^ k.val) n q δ p0 hn4 (by omega) hδ0 P hPne hPn 0).query_mem
          z
      exact scaleBinSearchLoop_mem r cProd trees htree_mem x 0 (L - 1) (by omega) _
        (htree_mem _ x)

/-- Deterministic ANN data structure for $n$-point datasets in `HammingCube D`
($D \le C \log_2 n$, `lem:det-NNS`, `main.tex:1250-1278`). -/
noncomputable def hammingDetANN {D : ℕ} (P : Finset (HammingCube D)) (hP : 16 ≤ P.card)
    {ε : ℝ} (hε0 : 0 < ε) : DetANN P :=
  hammingDetANNOfLe P.card hP P (Finset.card_pos.1 (by omega)) le_rfl hε0

/-- Space and preprocessing time bounds for Case 2 of `lem_det_NNS_of_le`, abstracted over opaque
`trieNodes` and `trees` so elaboration stays well within heartbeat limits. -/
private theorem lem_det_NNS_case2_space_prep {D n : ℕ} {C : ℝ} (hC : 1 ≤ C) (hn : 16 ≤ n)
    (P : Finset (HammingCube D)) (hPne : P.Nonempty) (hPn : P.card ≤ n)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {b r q L K trieNodes : ℕ}
    (hb_eq_def : b = max 1 (Nat.floor (ε / 3 * Real.logb 2 (n : ℝ))))
    (htrie_bound : (trieNodes : ℝ) + 1 ≤ 4 * C * (P.card : ℝ) * Real.logb 2 (n : ℝ))
    (hεinv_lt : ε⁻¹ < Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))
    (hr_le : (r : ℝ) ≤ 7 * C * ε⁻¹)
    (h2b_le : (2 : ℝ) ^ b ≤ 2 * (n : ℝ) ^ (ε / 3))
    (hK_le : (K : ℝ) ≤ 8 * ε⁻¹ * Real.logb 2 (Real.logb 2 (n : ℝ)))
    (hL_le : (L : ℝ) ≤ (Real.logb 2 C + 2) * Real.logb 2 (Real.logb 2 (n : ℝ)))
    (trees : Fin L → ScaleTree D b)
    (htspec : ∀ k : Fin L, TreeSpec D b r (2 ^ k.val) n q (ε / 3) P 0 (trees k)) :
    let logN := Real.logb 2 (n : ℝ)
    ((trieNodes + ∑ k : Fin L, (2 * (trees k).totalNodes + 2 ^ b * (trees k).peelNodes) : ℕ) : ℝ) ≤
      100 * C * (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε * logN ∧
    ((trieNodes + ∑ k : Fin L, ((trees k).peelNodes * (2 * K * n ^ 2 * b + 2 ^ b * n * b) +
        (trees k).totalNodes) : ℕ) : ℝ) ≤
      400 * C ^ 2 * (1 + Real.logb 2 C) * (n : ℝ) ^ 8 := by
  set logN : ℝ := Real.logb 2 (n : ℝ)
  set logLogN : ℝ := Real.logb 2 logN
  set δ : ℝ := ε / 3
  have hPpos : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hPne
  have hPn_r : (P.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hPn
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hn16]
  have hlogN_ge4 : (4 : ℝ) ≤ logN := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact hn
  have hlogN_pos : 0 < logN := by linarith only [hlogN_ge4]
  have hlogLogN_ge2 : (2 : ℝ) ≤ logLogN := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hlogN_pos]
    norm_num; exact hlogN_ge4
  have hlogLogN_pos : 0 < logLogN := by linarith only [hlogLogN_ge2]
  have hlogLogN_le_logN : logLogN ≤ logN := logb_two_le_self hlogN_pos
  have hlogN_le_n : logN ≤ (n : ℝ) := logb_two_le_self hn_pos
  have hlogC_nn : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC
  have hεinv_gt1 : 1 < ε⁻¹ := one_lt_inv_iff₀.2 ⟨hε0, hε1⟩
  have hεinv_le_logN : ε⁻¹ ≤ logN :=
    hεinv_lt.le.trans (div_le_self hlogN_pos.le (by linarith only [hlogLogN_ge2]))
  have hnrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by linarith only [hn16]) hε0.le
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by simp only [δ]; linarith only [hε1]
  refine ⟨?_, ?_⟩
  · -- 3. Space bound
    have hP_rpow_le : (P.card : ℝ) ^ (1 + δ) ≤ (P.card : ℝ) * (n : ℝ) ^ δ := by
      have h1 : (P.card : ℝ) ^ (1 + δ) = (P.card : ℝ) * (P.card : ℝ) ^ δ := by
        rw [add_comm, Real.rpow_add_one (by positivity : (P.card : ℝ) ≠ 0), mul_comm]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith only [hPpos]) hPn_r hδ0.le)
        (by linarith only [hPpos])
    have hscale_each : ∀ k : Fin L,
        ((2 * (trees k).totalNodes + 2 ^ b * (trees k).peelNodes : ℕ) : ℝ) ≤
          46 * C * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε := by
      intro k
      have ht := (htspec k).totalNodes_le
      have hp := (htspec k).peelNodes_le
      simp only [Nat.sub_zero] at ht hp
      have hnd_le : (n : ℝ) ^ δ ≤ (n : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hn16])
          (by simp only [δ]; linarith only [hε0])
      have hn2d_le : (n : ℝ) ^ δ * (n : ℝ) ^ δ ≤ (n : ℝ) ^ ε := by
        rw [← Real.rpow_add hn_pos]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hn16])
          (by simp only [δ]; linarith only [hε0])
      have htot_le : 2 * ((trees k).totalNodes : ℝ) ≤
          (4 * (r : ℝ) + 2) * ((P.card : ℝ) * (n : ℝ) ^ ε) := by
        have h1 : 2 * ((trees k).totalNodes : ℝ) ≤
            (4 * (r : ℝ) + 2) * (P.card : ℝ) ^ (1 + δ) := by
          push_cast at ht; linarith only [ht]
        calc 2 * ((trees k).totalNodes : ℝ)
            ≤ (4 * (r : ℝ) + 2) * (P.card : ℝ) ^ (1 + δ) := h1
          _ ≤ (4 * (r : ℝ) + 2) * ((P.card : ℝ) * (n : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left hP_rpow_le (by positivity)
          _ ≤ (4 * (r : ℝ) + 2) * ((P.card : ℝ) * (n : ℝ) ^ ε) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hnd_le (by linarith only [hPpos])) (by positivity)
      have hpeel_le : (2 : ℝ) ^ b * ((trees k).peelNodes : ℝ) ≤
          2 * ((r : ℝ) + 1) * ((P.card : ℝ) * (n : ℝ) ^ ε) := by
        have hp1 : ((trees k).peelNodes : ℝ) ≤ ((r : ℝ) + 1) * (P.card : ℝ) ^ (1 + δ) := by
          have h1 : ((r + 1 : ℕ) : ℝ) * ((P.card : ℝ) ^ (1 + δ) - 1) ≤
              ((r : ℝ) + 1) * (P.card : ℝ) ^ (1 + δ) := by
            have hr_nn : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
            push_cast; linarith only [hr_nn]
          exact hp.trans h1
        have hp2 : ((trees k).peelNodes : ℝ) ≤
            ((r : ℝ) + 1) * ((P.card : ℝ) * (n : ℝ) ^ δ) :=
          hp1.trans (mul_le_mul_of_nonneg_left hP_rpow_le (by positivity))
        calc (2 : ℝ) ^ b * ((trees k).peelNodes : ℝ)
            ≤ (2 * (n : ℝ) ^ δ) * (((r : ℝ) + 1) * ((P.card : ℝ) * (n : ℝ) ^ δ)) :=
              mul_le_mul h2b_le hp2 (Nat.cast_nonneg _) (by positivity)
          _ = 2 * ((r : ℝ) + 1) * (P.card : ℝ) * ((n : ℝ) ^ δ * (n : ℝ) ^ δ) := by ring
          _ ≤ 2 * ((r : ℝ) + 1) * (P.card : ℝ) * (n : ℝ) ^ ε :=
              mul_le_mul_of_nonneg_left hn2d_le (by positivity)
          _ = 2 * ((r : ℝ) + 1) * ((P.card : ℝ) * (n : ℝ) ^ ε) := by ring
      have hcoeff : (4 * (r : ℝ) + 2) + 2 * ((r : ℝ) + 1) ≤ 46 * C * ε⁻¹ := by
        have h1 : (1 : ℝ) ≤ C * ε⁻¹ := one_le_mul_of_one_le_of_one_le hC hεinv_gt1.le
        linarith only [hr_le, h1]
      push_cast
      have hsum := add_le_add htot_le hpeel_le
      calc 2 * ((trees k).totalNodes : ℝ) + (2 : ℝ) ^ b * ((trees k).peelNodes : ℝ)
          ≤ ((4 * (r : ℝ) + 2) + 2 * ((r : ℝ) + 1)) * ((P.card : ℝ) * (n : ℝ) ^ ε) := by
            linarith only [hsum]
        _ ≤ (46 * C * ε⁻¹) * ((P.card : ℝ) * (n : ℝ) ^ ε) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
        _ = 46 * C * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε := by ring
    have hscale_sum : ((∑ k : Fin L, (2 * (trees k).totalNodes +
          2 ^ b * (trees k).peelNodes) : ℕ) : ℝ) ≤
        92 * C * (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε * logN := by
      rw [Nat.cast_sum]
      calc ∑ k : Fin L, ((2 * (trees k).totalNodes + 2 ^ b * (trees k).peelNodes : ℕ) : ℝ)
          ≤ ∑ _k : Fin L, (46 * C * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε) :=
            Finset.sum_le_sum (fun k _ => hscale_each k)
        _ = (L : ℝ) * (46 * C * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ((Real.logb 2 C + 2) * logN) * (46 * C * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε) := by
            have hL_logN : (L : ℝ) ≤ (Real.logb 2 C + 2) * logN :=
              hL_le.trans (mul_le_mul_of_nonneg_left hlogLogN_le_logN
                (by linarith only [hlogC_nn]))
            exact mul_le_mul_of_nonneg_right hL_logN (by positivity)
        _ ≤ 92 * C * (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε * logN := by
            have h1 : Real.logb 2 C + 2 ≤ 2 * (1 + Real.logb 2 C) := by linarith only [hlogC_nn]
            have hpos : 0 ≤ C * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε * logN := by positivity
            nlinarith only [h1, hpos]
    have htrie_sp : (trieNodes : ℝ) ≤
        4 * C * (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε * logN := by
      have h1 : (trieNodes : ℝ) ≤ 4 * C * (P.card : ℝ) * logN := by linarith only [htrie_bound]
      have ha : (1 : ℝ) ≤ (1 + Real.logb 2 C) * ε⁻¹ * (n : ℝ) ^ ε :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith only [hlogC_nn]) hεinv_gt1.le) hnrpow_ge1
      have h2 : (P.card : ℝ) ≤ (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε := by
        have := mul_le_mul_of_nonneg_left ha (by linarith only [hPpos] : (0 : ℝ) ≤ P.card)
        linarith only [this]
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * C)
      have h4 := mul_le_mul_of_nonneg_right h3 hlogN_pos.le
      linarith only [h1, h4]
    simp only [Nat.cast_add]
    have h1_le : (1 : ℝ) ≤ C * (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε * logN :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le
              (one_le_mul_of_one_le_of_one_le hC (by linarith only [hlogC_nn])) hεinv_gt1.le)
            hPpos)
          hnrpow_ge1)
        (by linarith only [hlogN_ge4])
    linarith only [hscale_sum, htrie_sp, h1_le]
  · -- 4. Preprocessing time bound
    have hK_n : (K : ℝ) ≤ 8 * (n : ℝ) := by
      have h1 : ε⁻¹ * logLogN ≤ logN := by
        have := mul_le_mul_of_nonneg_right hεinv_lt.le hlogLogN_pos.le
        rwa [div_mul_cancel₀ _ hlogLogN_pos.ne'] at this
      linarith only [hK_le, h1, hlogN_le_n]
    have hb_n : (b : ℝ) ≤ (n : ℝ) := by
      by_cases hfl : 1 ≤ Nat.floor (δ * logN)
      · have hb_eq : b = Nat.floor (δ * logN) := hb_eq_def.trans (Nat.max_eq_right hfl)
        have h1 : (b : ℝ) ≤ δ * logN := by rw [hb_eq]; exact Nat.floor_le (by positivity)
        nlinarith only [h1, hδ1, hlogN_le_n, hlogN_pos]
      · have hfl0 : Nat.floor (δ * logN) = 0 := by omega
        have hb1 : b = 1 := by simp [hb_eq_def, hfl0]
        rw [hb1, Nat.cast_one]; linarith only [hn16]
    have hr_n : (r : ℝ) + 1 ≤ 8 * C * (n : ℝ) := by
      have h1 : (r : ℝ) ≤ 7 * C * (n : ℝ) :=
        hr_le.trans (mul_le_mul_of_nonneg_left (hεinv_le_logN.trans hlogN_le_n) (by positivity))
      have h2 : (1 : ℝ) ≤ C * (n : ℝ) :=
        one_le_mul_of_one_le_of_one_le hC (by linarith only [hn16])
      linarith only [h1, h2]
    have hPnd_n2 : (P.card : ℝ) ^ (1 + δ) ≤ (n : ℝ) ^ 2 := by
      have h0 : (P.card : ℝ) ^ (1 + δ) ≤ (n : ℝ) ^ (1 + δ) :=
        Real.rpow_le_rpow (by linarith only [hPpos]) hPn_r (by linarith only [hδ0])
      have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith only [hn16] : (1 : ℝ) ≤ n)
        (by simp only [δ]; linarith only [hε1] : 1 + δ ≤ (2 : ℝ))
      exact h0.trans (by simpa [Real.rpow_two] using h1)
    have h2b_n : (2 : ℝ) ^ b ≤ 2 * (n : ℝ) := by
      have h1 : (n : ℝ) ^ δ ≤ (n : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by linarith only [hn16] : (1 : ℝ) ≤ n) hδ1
        simpa using h
      linarith only [h2b_le, h1]
    have hprep_each : ∀ k : Fin L,
        (((trees k).peelNodes * (2 * K * n ^ 2 * b + 2 ^ b * n * b) +
          (trees k).totalNodes : ℕ) : ℝ) ≤ 160 * C * (n : ℝ) ^ 7 := by
      intro k
      have hp := (htspec k).peelNodes_le
      have ht := (htspec k).totalNodes_le
      simp only [Nat.sub_zero] at hp ht
      have hp_le : ((trees k).peelNodes : ℝ) ≤ 8 * C * (n : ℝ) ^ 3 := by
        have h1 : ((trees k).peelNodes : ℝ) ≤ ((r : ℝ) + 1) * (P.card : ℝ) ^ (1 + δ) := by
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
          have h := hp; push_cast at h; linarith only [h, hr_nn]
        have h2 := mul_le_mul hr_n hPnd_n2 (by positivity) (by positivity)
        linarith only [h1, h2]
      have hnode_work : (2 * (K : ℝ) * (n : ℝ) ^ 2 * (b : ℝ) +
          (2 : ℝ) ^ b * (n : ℝ) * (b : ℝ)) ≤ 18 * (n : ℝ) ^ 4 := by
        have h1 : 2 * (K : ℝ) * (n : ℝ) ^ 2 * (b : ℝ) ≤ 16 * (n : ℝ) ^ 4 := by
          have ha : 2 * (K : ℝ) * (b : ℝ) ≤ 16 * (n : ℝ) ^ 2 := by
            have := mul_le_mul hK_n hb_n (Nat.cast_nonneg _) (by positivity)
            linarith only [this]
          have hb := mul_le_mul_of_nonneg_right ha (sq_nonneg (n : ℝ))
          linarith only [hb]
        have h2 : (2 : ℝ) ^ b * (n : ℝ) * (b : ℝ) ≤ 2 * (n : ℝ) ^ 4 := by
          have ha : (2 : ℝ) ^ b * (b : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
            have := mul_le_mul h2b_n hb_n (Nat.cast_nonneg _) (by positivity)
            linarith only [this]
          have hb : 2 * (n : ℝ) ^ 2 * (n : ℝ) ≤ 2 * (n : ℝ) ^ 4 := by
            have h3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 :=
              pow_le_pow_right₀ (by linarith only [hn16]) (by omega)
            linarith only [h3]
          have hc := mul_le_mul_of_nonneg_right ha hn_pos.le
          linarith only [hc, hb]
        linarith only [h1, h2]
      have hmul_p : ((trees k).peelNodes : ℝ) *
          (2 * (K : ℝ) * (n : ℝ) ^ 2 * (b : ℝ) + (2 : ℝ) ^ b * (n : ℝ) * (b : ℝ)) ≤
          144 * C * (n : ℝ) ^ 7 := by
        have h := mul_le_mul hp_le hnode_work (by positivity) (by positivity)
        linarith only [h]
      have ht_le : ((trees k).totalNodes : ℝ) ≤ 16 * C * (n : ℝ) ^ 7 := by
        have h1 : ((2 * r + 1 : ℕ) : ℝ) ≤ 16 * C * (n : ℝ) := by
          push_cast; linarith only [hr_n]
        have h2 := mul_le_mul h1 hPnd_n2 (by positivity) (by positivity)
        have h3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 7 :=
          pow_le_pow_right₀ (by linarith only [hn16]) (by omega)
        have h4 : 16 * C * (n : ℝ) * (n : ℝ) ^ 2 ≤ 16 * C * (n : ℝ) ^ 7 := by
          rw [show 16 * C * (n : ℝ) * (n : ℝ) ^ 2 = 16 * C * (n : ℝ) ^ 3 by ring]
          exact mul_le_mul_of_nonneg_left h3 (by positivity)
        exact ht.trans (h2.trans h4)
      push_cast
      linarith only [hmul_p, ht_le]
    have hprep_sum : ((∑ k : Fin L, ((trees k).peelNodes *
          (2 * K * n ^ 2 * b + 2 ^ b * n * b) + (trees k).totalNodes) : ℕ) : ℝ) ≤
        320 * C ^ 2 * (1 + Real.logb 2 C) * (n : ℝ) ^ 8 := by
      rw [Nat.cast_sum]
      have hL_n : (L : ℝ) ≤ 2 * (1 + Real.logb 2 C) * (n : ℝ) := by
        have h1 : (L : ℝ) ≤ (Real.logb 2 C + 2) * (n : ℝ) :=
          hL_le.trans (mul_le_mul_of_nonneg_left (hlogLogN_le_logN.trans hlogN_le_n)
            (by linarith only [hlogC_nn]))
        have h2 : Real.logb 2 C + 2 ≤ 2 * (1 + Real.logb 2 C) := by linarith only [hlogC_nn]
        exact h1.trans (mul_le_mul_of_nonneg_right h2 hn_pos.le)
      calc ∑ k : Fin L, (((trees k).peelNodes * (2 * K * n ^ 2 * b + 2 ^ b * n * b) +
            (trees k).totalNodes : ℕ) : ℝ)
          ≤ ∑ _k : Fin L, (160 * C * (n : ℝ) ^ 7) := Finset.sum_le_sum (fun k _ => hprep_each k)
        _ = (L : ℝ) * (160 * C * (n : ℝ) ^ 7) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (2 * (1 + Real.logb 2 C) * (n : ℝ)) * (160 * C * (n : ℝ) ^ 7) :=
            mul_le_mul_of_nonneg_right hL_n (by positivity)
        _ = 320 * C * (1 + Real.logb 2 C) * (n : ℝ) ^ 8 := by ring
        _ ≤ 320 * C ^ 2 * (1 + Real.logb 2 C) * (n : ℝ) ^ 8 := by
            have hCsq : C ≤ C ^ 2 := by rw [sq]; nlinarith only [hC]
            have hnn : 0 ≤ 320 * (1 + Real.logb 2 C) * (n : ℝ) ^ 8 := by positivity
            nlinarith only [hCsq, hnn]
    have htrie_p : (trieNodes : ℝ) ≤ 4 * C ^ 2 * (1 + Real.logb 2 C) * (n : ℝ) ^ 8 := by
      have h1 : (trieNodes : ℝ) ≤ 4 * C * (n : ℝ) * logN := by
        have hle_n : 4 * C * (P.card : ℝ) * logN ≤ 4 * C * (n : ℝ) * logN :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPn_r (by positivity))
            hlogN_pos.le
        linarith only [htrie_bound, hle_n]
      have hn2_le : (n : ℝ) * logN ≤ (n : ℝ) ^ 8 := by
        have hsq : (n : ℝ) * logN ≤ (n : ℝ) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hlogN_le_n hn_pos.le
        exact hsq.trans (pow_le_pow_right₀ (by linarith only [hn16]) (by omega))
      have hC_le : C ≤ C ^ 2 * (1 + Real.logb 2 C) := by
        have hCsq : C ≤ C ^ 2 := by rw [sq]; nlinarith only [hC]
        exact hCsq.trans (le_mul_of_one_le_right (sq_nonneg C) (by linarith only [hlogC_nn]))
      have hmul := mul_le_mul hC_le hn2_le (by positivity) (by positivity)
      linarith only [h1, hmul]
    simp only [Nat.cast_add]
    have h1_le : (1 : ℝ) ≤ C ^ 2 * (1 + Real.logb 2 C) * (n : ℝ) ^ 8 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC) (by linarith only [hlogC_nn]))
        (one_le_pow₀ (by linarith only [hn16]))
    linarith only [hprep_sum, htrie_p, h1_le]

/-- Generalized Lemma 3.3 for nonempty datasets `P` with `|P| ≤ n` ($n \ge 16$,
$D \le C \log_2 n$): yields space linear in `|P| · n^ε` (so summing over disjoint cells of a
partition of an $n$-point dataset preserves total space $\tilde{O}(\epsilon^{-1} n^{1+\epsilon})$)
and approximation bounded simultaneously by $1000 C \epsilon^{-2} \log_2\log_2 n$ and
$1000 C (\log_2 n)^2$. -/
theorem lem_det_NNS_of_le {D n : ℕ} {C : ℝ} (hC : 1 ≤ C) (hn : 16 ≤ n)
    (P : Finset (HammingCube D)) (hPne : P.Nonempty) (hPn : P.card ≤ n)
    (hD : (D : ℝ) ≤ C * Real.logb 2 n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ds := hammingDetANNOfLe n hn P hPne hPn hε0
    let logN := Real.logb 2 (n : ℝ)
    let logLogN := Real.logb 2 logN
    ds.IsApprox (min (1000 * C * ε⁻¹ ^ 2 * logLogN) (1000 * C * logN ^ 2)) ∧
    (∀ q : HammingCube D, ((ds.query q).steps : ℝ) ≤
      100 * C * (1 + Real.logb 2 C) * logN) ∧
    (ds.space : ℝ) ≤
      100 * C * (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε * logN ∧
    (ds.prepSteps : ℝ) ≤
      400 * C ^ 2 * (1 + Real.logb 2 C) * (n : ℝ) ^ 8 := by
  classical
  set logN : ℝ := Real.logb 2 (n : ℝ)
  set logLogN : ℝ := Real.logb 2 logN
  have hPpos : (1 : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast Finset.Nonempty.card_pos hPne
  have hPn_r : (P.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hPn
  have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogN_ge4 : (4 : ℝ) ≤ logN := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hn_pos]
    norm_num; exact hn
  have hlogN_pos : 0 < logN := by linarith
  have hlogLogN_ge2 : (2 : ℝ) ≤ logLogN := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hlogN_pos]
    norm_num; exact hlogN_ge4
  have hlogLogN_pos : 0 < logLogN := by linarith
  have hlogLogN_le_logN : logLogN ≤ logN := logb_two_le_self hlogN_pos
  have hlogN_le_n : logN ≤ (n : ℝ) := logb_two_le_self hn_pos
  have hlogC_nn : 0 ≤ Real.logb 2 C := Real.logb_nonneg (by norm_num) hC
  have hεinv_gt1 : 1 < ε⁻¹ := one_lt_inv_iff₀.2 ⟨hε0, hε1⟩
  have hnrpow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε := Real.one_le_rpow (by linarith) hε0.le
  have htrie_nodes : ((BitTrie.ofFinset D (P.image Hamming.ofHamming)).nodes : ℝ) ≤
      2 * ((D : ℝ) + 1) * (P.card : ℝ) + 1 := by
    have h1 := BitTrie.nodes_ofFinset_le D (P.image Hamming.ofHamming)
    have h2 : (P.image Hamming.ofHamming).card ≤ P.card := Finset.card_image_le
    have h3 : (BitTrie.ofFinset D (P.image Hamming.ofHamming)).nodes ≤ 2 * (D + 1) * P.card + 1 :=
      h1.trans (by nlinarith)
    exact_mod_cast h3
  have htrie_bound : ((BitTrie.ofFinset D (P.image Hamming.ofHamming)).nodes : ℝ) + 1 ≤
      4 * C * (P.card : ℝ) * logN := by
    have hD1 : (D : ℝ) + 1 ≤ 2 * C * logN - 1 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_right hD1 (by linarith : (0 : ℝ) ≤ P.card)
    nlinarith
  unfold hammingDetANNOfLe
  dsimp only
  split_ifs with hsmall
  · -- Case 1: `D = 0` or `ε ≤ logLogN / logN` (exact-match fallback)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [DetANN.isApprox_iff]
      intro q p hp
      simp only [exactFallbackANN, Timed.bind_val]
      split_ifs with hf
      · simp only [Timed.tick_val, dist_self]
        have hmin_nn : 0 ≤ min (1000 * C * ε⁻¹ ^ 2 * logLogN) (1000 * C * logN ^ 2) :=
          le_min (by positivity) (by positivity)
        exact mul_nonneg hmin_nn dist_nonneg
      · simp only [Timed.tick_val, dist_hamming_eq]
        rcases hsmall with rfl | hε_small
        · have : hammingDist (Hamming.ofHamming q) (Hamming.ofHamming hPne.choose) = 0 := by
            simp [hammingDist]
          rw [this, Nat.cast_zero]
          have hmin_nn : 0 ≤ min (1000 * C * ε⁻¹ ^ 2 * logLogN) (1000 * C * logN ^ 2) :=
            le_min (by positivity) (by positivity)
          exact mul_nonneg hmin_nn (Nat.cast_nonneg _)
        · have hq_notP : q ∉ P := by
            intro hqP
            have hmem : Hamming.ofHamming q ∈ P.image Hamming.ofHamming :=
              Finset.mem_image.2 ⟨q, hqP, rfl⟩
            exact hf ((BitTrie.lookupTimed_ofFinset_iff D _ _).2 hmem)
          have hqp_ne : q ≠ p := fun h => hq_notP (h ▸ hp)
          have hqp_ge1 : (1 : ℝ) ≤
            (hammingDist (Hamming.ofHamming q) (Hamming.ofHamming p) : ℝ) := by
            have hne_of : Hamming.ofHamming q ≠ Hamming.ofHamming p := by
              intro heq; apply hqp_ne
              rw [← Hamming.toHamming_ofHamming q, ← Hamming.toHamming_ofHamming p, heq]
            have hpos : 0 < hammingDist (Hamming.ofHamming q) (Hamming.ofHamming p) :=
              hammingDist_pos.2 hne_of
            exact_mod_cast hpos
          have hleD : (hammingDist (Hamming.ofHamming q) (Hamming.ofHamming hPne.choose) : ℝ) ≤
              (D : ℝ) := by
            have h := hammingDist_le_card_fintype (x := Hamming.ofHamming q)
              (y := Hamming.ofHamming hPne.choose)
            simpa using (show (hammingDist _ _ : ℝ) ≤
              (Fintype.card (Fin D) : ℝ) by exact_mod_cast h)
          have hlogN_le_inv : logN ≤ ε⁻¹ * logLogN := by
            have h1 := (le_div_iff₀ hlogN_pos).1 hε_small
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hε0.le)
            rw [← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul] at h2
            exact h2
          have hD_le_approx1 : (D : ℝ) ≤ 1000 * C * ε⁻¹ ^ 2 * logLogN := by
            have h1 : C * logN ≤ C * (ε⁻¹ * logLogN) :=
              mul_le_mul_of_nonneg_left hlogN_le_inv (by linarith)
            have h2 : ε⁻¹ ≤ ε⁻¹ ^ 2 := by nlinarith
            have h3 : C * (ε⁻¹ * logLogN) ≤ C * (ε⁻¹ ^ 2 * logLogN) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hlogLogN_pos.le)
                (by linarith)
            nlinarith [mul_pos (by linarith : (0 : ℝ) < C)
              (mul_pos (sq_pos_of_pos (inv_pos.2 hε0)) hlogLogN_pos)]
          have hD_le_approx2 : (D : ℝ) ≤ 1000 * C * logN ^ 2 := by
            have hlog_sq : logN ≤ logN ^ 2 := by nlinarith
            nlinarith [mul_pos (by linarith : (0 : ℝ) < C) (sq_pos_of_pos hlogN_pos)]
          have hD_le_min : (D : ℝ) ≤
              min (1000 * C * ε⁻¹ ^ 2 * logLogN) (1000 * C * logN ^ 2) :=
            le_min hD_le_approx1 hD_le_approx2
          calc (hammingDist (Hamming.ofHamming q) (Hamming.ofHamming hPne.choose) : ℝ)
              ≤ (D : ℝ) := hleD
            _ ≤ min (1000 * C * ε⁻¹ ^ 2 * logLogN) (1000 * C * logN ^ 2) := hD_le_min
            _ = min (1000 * C * ε⁻¹ ^ 2 * logLogN) (1000 * C * logN ^ 2) * 1 := (mul_one _).symm
            _ ≤ min (1000 * C * ε⁻¹ ^ 2 * logLogN) (1000 * C * logN ^ 2) *
                  (hammingDist (Hamming.ofHamming q) (Hamming.ofHamming p) : ℝ) :=
                mul_le_mul_of_nonneg_left hqp_ge1 (le_min (by positivity) (by positivity))
    · intro q
      simp only [exactFallbackANN, Timed.bind_steps]
      have hst : ((BitTrie.ofFinset D (P.image Hamming.ofHamming)).lookupTimed
          (Hamming.ofHamming q)).steps ≤ D + 1 :=
        BitTrie.lookupTimed_steps_le _ _
      have htot : ((BitTrie.ofFinset D (P.image Hamming.ofHamming)).lookupTimed
          (Hamming.ofHamming q)).steps +
          (if ((BitTrie.ofFinset D (P.image Hamming.ofHamming)).lookupTimed
            (Hamming.ofHamming q)).val = true then Timed.tick 1 q
            else Timed.tick 1 hPne.choose).steps ≤ D + 2 := by
        split_ifs <;> simp <;> omega
      have htot_r : ((((BitTrie.ofFinset D (P.image Hamming.ofHamming)).lookupTimed
          (Hamming.ofHamming q)).steps +
          (if ((BitTrie.ofFinset D (P.image Hamming.ofHamming)).lookupTimed
            (Hamming.ofHamming q)).val = true then Timed.tick 1 q
            else Timed.tick 1 hPne.choose).steps : ℕ) : ℝ) ≤ (D : ℝ) + 2 := by
        exact_mod_cast htot
      have h1 : (D : ℝ) + 2 ≤ 100 * C * (1 + Real.logb 2 C) * logN := by
        have hC1 : C ≤ C * (1 + Real.logb 2 C) := by nlinarith only [hC, hlogC_nn]
        nlinarith only [hD, hC1, hC, hlogN_ge4]
      exact htot_r.trans h1
    · simp only [exactFallbackANN, Nat.cast_add, Nat.cast_one]
      have h1 : 4 * C * (P.card : ℝ) * logN ≤
          100 * C * (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε * logN := by
        have ha : (1 : ℝ) ≤ (1 + Real.logb 2 C) * ε⁻¹ * (n : ℝ) ^ ε :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le (by linarith only [hlogC_nn]) hεinv_gt1.le) hnrpow_ge1
        have hb : (P.card : ℝ) ≤ (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε := by
          have := mul_le_mul_of_nonneg_left ha (by linarith only [hPpos] : (0 : ℝ) ≤ P.card)
          linarith only [this]
        have hc := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 4 * C)
        have hd := mul_le_mul_of_nonneg_right hc hlogN_pos.le
        have hpos : 0 ≤ C * (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) * (n : ℝ) ^ ε * logN := by
          positivity
        linarith only [hd, hpos]
      exact htrie_bound.trans h1
    · simp only [exactFallbackANN, Nat.cast_add, Nat.cast_one]
      have h1 : 4 * C * (P.card : ℝ) * logN ≤ 400 * C ^ 2 * (1 + Real.logb 2 C) * (n : ℝ) ^ 8 := by
        have hle_n : 4 * C * (P.card : ℝ) * logN ≤ 4 * C * (n : ℝ) * logN :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPn_r (by positivity)) hlogN_pos.le
        have hn2_le : (n : ℝ) * logN ≤ (n : ℝ) ^ 8 := by
          have hsq : (n : ℝ) * logN ≤ (n : ℝ) ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_left hlogN_le_n hn_pos.le
          have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 8 :=
            pow_le_pow_right₀ (by linarith only [hn16]) (by omega)
          exact hsq.trans hpow
        have hC_le : C ≤ C ^ 2 * (1 + Real.logb 2 C) := by
          have hCsq : C ≤ C ^ 2 := by rw [sq]; nlinarith only [hC]
          exact hCsq.trans (le_mul_of_one_le_right (sq_nonneg C) (by linarith only [hlogC_nn]))
        have hmul := mul_le_mul hC_le hn2_le (by positivity) (by positivity)
        nlinarith only [hle_n, hmul, show (0 : ℝ) ≤ C ^ 2 * (1 + Real.logb 2 C) * (n : ℝ) ^ 8 by
          positivity]
      exact htrie_bound.trans h1
  · -- Case 2: `D ≥ 1` and `ε > logLogN / logN` (compressed-right-spine product-metric trees)
    push Not at hsmall
    obtain ⟨hD_ne0, hε_gt⟩ := hsmall
    have hD_pos : 1 ≤ D := Nat.pos_of_ne_zero hD_ne0
    set δ : ℝ := ε / 3
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := by simp only [δ]; linarith only [hε1]
    set b : ℕ := max 1 (Nat.floor (δ * logN))
    have hb_pos : 0 < b := by omega
    set r : ℕ := (D + b - 1) / b
    have hr_pos : 0 < r := Nat.div_pos (by omega) hb_pos
    have hDrb : D ≤ r * b := by
      have h := Nat.div_add_mod (D + b - 1) b
      have hmod : (D + b - 1) % b < b := Nat.mod_lt _ hb_pos
      rw [mul_comm] at h
      change r * b + (D + b - 1) % b = D + b - 1 at h
      omega
    set q : ℕ := max 2 (Nat.floor logN)
    have hq2 : 2 ≤ q := by omega
    set L : ℕ := Nat.log 2 D + 2
    set K : ℕ := splitRadiusBudget n δ
    set cProd : ℕ := 8 * K + 3
    set trie := BitTrie.ofFinset D (P.image Hamming.ofHamming)
    set p0 : HammingCube D := hPne.choose
    set trees : Fin L → ScaleTree D b := fun k =>
      buildScaleTree D b r (2 ^ k.val) n q δ p0 (by omega) hδ0 P hPn 0
    have htspec : ∀ k : Fin L, TreeSpec D b r (2 ^ k.val) n q δ P 0 (trees k) := fun k =>
      buildScaleTree_spec D b r (2 ^ k.val) n q δ p0 (by omega) hq2 hδ0 P hPne hPn 0
    -- Key parameter bounds:
    have hεinv_lt : ε⁻¹ < logN / logLogN := by
      have h1 : logLogN < ε * logN := (div_lt_iff₀ hlogN_pos).1 hε_gt
      have h2 : 1 < ε * (logN / logLogN) := by
        have h := (div_lt_div_iff_of_pos_right hlogLogN_pos).2 h1
        rwa [div_self hlogLogN_pos.ne', mul_div_assoc] at h
      have h3 := mul_lt_mul_of_pos_left h2 (inv_pos.2 hε0)
      rw [mul_one, ← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul] at h3
      exact h3
    have hεinv_le_logN : ε⁻¹ ≤ logN :=
      hεinv_lt.le.trans (div_le_self hlogN_pos.le (by linarith))
    have hr_le : (r : ℝ) ≤ 7 * C * ε⁻¹ := by
      by_cases hfl : 1 ≤ Nat.floor (δ * logN)
      · have hδlog_ge : (1 : ℝ) ≤ δ * logN := by
          have : (1 : ℝ) ≤ (Nat.floor (δ * logN) : ℝ) := by exact_mod_cast hfl
          exact this.trans (Nat.floor_le (by positivity))
        have hb_ge : δ * logN / 2 ≤ (b : ℝ) := by
          have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
          have h1 : (Nat.floor (δ * logN) : ℝ) ≤ (b : ℝ) := by exact_mod_cast le_max_right 1 _
          have h2 : δ * logN - 1 < (Nat.floor (δ * logN) : ℝ) := Nat.sub_one_lt_floor _
          by_cases hlt2 : δ * logN < 2
          · linarith only [hb1, hlt2]
          · linarith only [h1, h2, hlt2]
        have hr_div : (r : ℝ) ≤ (D : ℝ) / (b : ℝ) + 1 := by
          have h1 : (r : ℝ) ≤ ((D + b - 1 : ℕ) : ℝ) / (b : ℝ) := Nat.cast_div_le
          have h2 : ((D + b - 1 : ℕ) : ℝ) ≤ (D : ℝ) + (b : ℝ) := by
            exact_mod_cast Nat.sub_le (D + b) 1
          calc (r : ℝ) ≤ ((D : ℝ) + (b : ℝ)) / (b : ℝ) :=
                h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
            _ = (D : ℝ) / (b : ℝ) + 1 := by rw [add_div, div_self (by positivity)]
        have hDb : (D : ℝ) / (b : ℝ) ≤ 6 * C * ε⁻¹ := by
          have h1 : (D : ℝ) / (b : ℝ) ≤ (C * logN) / (δ * logN / 2) :=
            div_le_div₀ (by positivity) hD (by positivity) hb_ge
          have h2 : (C * logN) / (δ * logN / 2) = 6 * C * ε⁻¹ := by
            simp only [δ]; field_simp [hlogN_pos.ne', hε0.ne']; ring
          linarith only [h1, h2]
        have h1 : (1 : ℝ) ≤ C * ε⁻¹ := one_le_mul_of_one_le_of_one_le hC hεinv_gt1.le
        linarith only [hr_div, hDb, h1]
      · have hfl0 : Nat.floor (δ * logN) = 0 := by omega
        have hb1 : b = 1 := by simp [b, hfl0]
        have hrD : r = D := by simp [r, hb1]
        have hδlog_lt : δ * logN < 1 := (Nat.floor_eq_zero.1 hfl0)
        have hlog_lt : logN < 3 * ε⁻¹ := by
          have h1 : ε * logN < 3 := by simp only [δ] at hδlog_lt; linarith only [hδlog_lt]
          have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.2 hε0)
          rw [← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul] at h2
          linarith only [h2]
        rw [hrD]
        have hC_log : C * logN ≤ 3 * C * ε⁻¹ := by nlinarith only [hC, hlog_lt]
        have hpos : 0 ≤ C * ε⁻¹ := by positivity
        linarith only [hD, hC_log, hpos]
    have h2b_le : (2 : ℝ) ^ b ≤ 2 * (n : ℝ) ^ δ := by
      by_cases hfl : 1 ≤ Nat.floor (δ * logN)
      · have hb_eq : b = Nat.floor (δ * logN) := Nat.max_eq_right hfl
        have hb_le : (b : ℝ) ≤ δ * logN := by rw [hb_eq]; exact Nat.floor_le (by positivity)
        have hpow : (2 : ℝ) ^ (b : ℝ) ≤ (2 : ℝ) ^ (δ * logN) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hb_le
        rw [Real.rpow_natCast, mul_comm δ logN, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) hn_pos] at hpow
        have hnn : (0 : ℝ) ≤ (n : ℝ) ^ δ := by positivity
        linarith only [hpow, hnn]
      · have hfl0 : Nat.floor (δ * logN) = 0 := by omega
        have hb1 : b = 1 := by simp [b, hfl0]
        rw [hb1, pow_one]
        have h1 : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow (by linarith only [hn16]) hδ0.le
        linarith only [h1]
    have hK_le : (K : ℝ) ≤ 8 * ε⁻¹ * logLogN := by
      have hK_ub : (K : ℝ) ≤ 2 * Real.log logN / δ + 3 := splitRadiusBudget_le hn hδ0 hδ1
      have hlog_eq : Real.log logN = logLogN * Real.log 2 := by
        simp only [logLogN, Real.logb]
        exact (div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne').symm
      have hlog2_lt : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
      have hlog_le : Real.log logN ≤ logLogN := by nlinarith only [hlog_eq, hlog2_lt, hlogLogN_pos]
      have hquot : 2 * Real.log logN / δ ≤ 6 * ε⁻¹ * logLogN := by
        have h1 : 2 * Real.log logN / δ ≤ 2 * logLogN / δ :=
          div_le_div_of_nonneg_right (by linarith only [hlog_le]) hδ0.le
        have h2 : 2 * logLogN / δ = 6 * ε⁻¹ * logLogN := by
          simp only [δ]; field_simp [hε0.ne']; ring
        linarith only [h1, h2]
      have h2 : (2 : ℝ) ≤ ε⁻¹ * logLogN := by nlinarith only [hεinv_gt1, hlogLogN_ge2]
      linarith only [hK_ub, hquot, h2]
    have hL_le : (L : ℝ) ≤ (Real.logb 2 C + 2) * logLogN := by
      have hnat : (Nat.log 2 D : ℝ) ≤ Real.logb 2 D := nat_log_two_le_logb hD_pos
      have hDlog : Real.logb 2 D ≤ Real.logb 2 C + logLogN := by
        calc Real.logb 2 D ≤ Real.logb 2 (C * logN) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hD
          _ = Real.logb 2 C + logLogN := Real.logb_mul (by linarith only [hC]) hlogN_pos.ne'
      have hLcast : (L : ℝ) = (Nat.log 2 D : ℝ) + 2 := by simp [L]
      rw [hLcast]
      nlinarith only [hnat, hDlog, hlogLogN_ge2, hlogC_nn]
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- 1. Approximation bound `1000 * C * ε⁻¹ ^ 2 * logLogN`
      rw [DetANN.isApprox_iff]
      intro qPt p hp
      simp only [Timed.bind_val]
      split_ifs with hf
      · simp only [Timed.tick_val, dist_self]
        exact mul_nonneg (le_min (by positivity) (by positivity)) dist_nonneg
      · have hq_notP : qPt ∉ P := by
          intro hqP
          exact hf ((BitTrie.lookupTimed_ofFinset_iff D _ _).2 (Finset.mem_image.2 ⟨qPt, hqP, rfl⟩))
        have hprod_pos : ∀ x ∈ P, 1 ≤ prodDist D b r qPt x := by
          intro x hx
          have hne : qPt ≠ x := fun h => hq_notP (h ▸ hx)
          have hne_of : Hamming.ofHamming qPt ≠ Hamming.ofHamming x := by
            intro heq; apply hne
            rw [← Hamming.toHamming_ofHamming qPt, ← Hamming.toHamming_ofHamming x, heq]
          have hhd_pos : 1 ≤ hammingDist (Hamming.ofHamming qPt) (Hamming.ofHamming x) :=
            hammingDist_pos.2 hne_of
          have hmul := hammingDist_le_mul_prodDist hb_pos hDrb qPt x
          by_contra h0
          have hp0' : prodDist D b r qPt x = 0 := by omega
          rw [hp0', mul_zero] at hmul; omega
        have hsound : ∀ k : Fin L, ∀ xPt : HammingCube D, ∀ y ∈ P,
            prodDist D b r xPt y ≤ 2 ^ k.val →
            prodDist D b r xPt ((trees k).query xPt).val ≤ cProd * 2 ^ k.val := by
          intro k xPt y hy hle
          exact (htspec k).query_approx (fun j hj => absurd hj (Nat.not_lt_zero j)) xPt y hy hle
        have hhi_ok : prodDist D b r qPt ((trees ⟨L - 1, by omega⟩).query qPt).val ≤
            cProd * 2 ^ (L - 1) := by
          have hD_lt : D < 2 ^ (L - 1) := by
            have h1 : L - 1 = Nat.log 2 D + 1 := by omega
            rw [h1]
            exact Nat.lt_pow_succ_log_self (by norm_num) D
          have hp_leD : prodDist D b r qPt p ≤ D := by
            refine (prodDist_le_hammingDist D b r qPt p).trans ?_
            simpa using hammingDist_le_card_fintype (x := Hamming.ofHamming qPt)
              (y := Hamming.ofHamming p)
          exact hsound ⟨L - 1, by omega⟩ qPt p hp (hp_leD.trans hD_lt.le)
        have hprod_res := scaleBinSearchLoop_approx r cProd trees hsound qPt hprod_pos 0 (L - 1)
          (Nat.zero_le _) (by omega) _ (fun k hk => absurd hk (Nat.not_lt_zero k)) hhi_ok p hp
        simp only [dist_hamming_eq]
        have hhd_res : hammingDist (Hamming.ofHamming qPt)
            (Hamming.ofHamming (scaleBinSearchLoop r cProd trees qPt 0 (L - 1) (by omega)
              ((trees ⟨L - 1, by omega⟩).query qPt).val).val) ≤
            (2 * r * cProd) * hammingDist (Hamming.ofHamming qPt) (Hamming.ofHamming p) := by
          calc hammingDist _ _
              ≤ r * prodDist D b r qPt _ := hammingDist_le_mul_prodDist hb_pos hDrb _ _
            _ ≤ r * (2 * cProd * prodDist D b r qPt p) := Nat.mul_le_mul_left r hprod_res
            _ = (2 * r * cProd) * prodDist D b r qPt p := by ring
            _ ≤ (2 * r * cProd) * hammingDist (Hamming.ofHamming qPt) (Hamming.ofHamming p) :=
                Nat.mul_le_mul_left _ (prodDist_le_hammingDist D b r qPt p)
        have hhd_r : (hammingDist (Hamming.ofHamming qPt)
            (Hamming.ofHamming (scaleBinSearchLoop r cProd trees qPt 0 (L - 1) (by omega)
              ((trees ⟨L - 1, by omega⟩).query qPt).val).val) : ℝ) ≤
            (2 * (r : ℝ) * (cProd : ℝ)) *
              (hammingDist (Hamming.ofHamming qPt) (Hamming.ofHamming p) : ℝ) := by
          exact_mod_cast hhd_res
        have hcProd_le : (cProd : ℝ) ≤ 66 * ε⁻¹ * logLogN := by
          have hcast : (cProd : ℝ) = 8 * (K : ℝ) + 3 := by simp [cProd]
          have h2 : (2 : ℝ) ≤ ε⁻¹ * logLogN := by nlinarith only [hεinv_gt1, hlogLogN_ge2]
          rw [hcast]; linarith only [hK_le, h2]
        have hfactor1 : 2 * (r : ℝ) * (cProd : ℝ) ≤ 1000 * C * ε⁻¹ ^ 2 * logLogN := by
          have hmul := mul_le_mul hr_le hcProd_le (by positivity) (by positivity)
          have hpos : 0 ≤ C * ε⁻¹ ^ 2 * logLogN := by positivity
          calc 2 * (r : ℝ) * (cProd : ℝ)
              = 2 * ((r : ℝ) * (cProd : ℝ)) := by ring
            _ ≤ 2 * ((7 * C * ε⁻¹) * (66 * ε⁻¹ * logLogN)) := by linarith only [hmul]
            _ = 924 * C * ε⁻¹ ^ 2 * logLogN := by ring
            _ ≤ 1000 * C * ε⁻¹ ^ 2 * logLogN := by linarith only [hpos]
        have hfactor2 : 1000 * C * ε⁻¹ ^ 2 * logLogN ≤ 1000 * C * logN ^ 2 := by
          have hsq : ε⁻¹ ^ 2 ≤ (logN / logLogN) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hεinv_lt.le 2
          have hmul : ε⁻¹ ^ 2 * logLogN ≤ logN ^ 2 := by
            calc ε⁻¹ ^ 2 * logLogN
                ≤ (logN / logLogN) ^ 2 * logLogN :=
                  mul_le_mul_of_nonneg_right hsq hlogLogN_pos.le
              _ = logN ^ 2 / logLogN := by field_simp [hlogLogN_pos.ne']
              _ ≤ logN ^ 2 := div_le_self (sq_nonneg _) (by linarith only [hlogLogN_ge2])
          have hmulC := mul_le_mul_of_nonneg_left hmul (by positivity : (0 : ℝ) ≤ 1000 * C)
          linarith only [hmulC]
        have hfactor : 2 * (r : ℝ) * (cProd : ℝ) ≤
            min (1000 * C * ε⁻¹ ^ 2 * logLogN) (1000 * C * logN ^ 2) :=
          le_min hfactor1 (hfactor1.trans hfactor2)
        exact hhd_r.trans (mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _))
    · -- 2. Query time bound `100 * C * (1 + log_2 C) * log_2 n`
      intro qPt
      simp only [Timed.bind_steps]
      have htrie_q : (trie.lookupTimed (Hamming.ofHamming qPt)).steps ≤ D + 1 :=
        BitTrie.lookupTimed_steps_le _ _
      split_ifs with hf
      · simp only [Timed.tick_steps, Nat.cast_add, Nat.cast_one]
        have htot : ((trie.lookupTimed (Hamming.ofHamming qPt)).steps : ℝ) + 1 ≤ (D : ℝ) + 2 := by
          have h : (trie.lookupTimed (Hamming.ofHamming qPt)).steps + 1 ≤ D + 2 := by omega
          exact_mod_cast h
        have hC1 : C ≤ C * (1 + Real.logb 2 C) := by nlinarith only [hC, hlogC_nn]
        have hD2 : (D : ℝ) + 2 ≤ 100 * C * (1 + Real.logb 2 C) * logN := by
          nlinarith only [hD, hC1, hC, hlogN_ge4]
        linarith only [htot, hD2]
      · set maxTreeSteps : ℕ := r + Nat.log q n + 2
        have htree_st : ∀ k : Fin L, ∀ z, ((trees k).query z).steps ≤ maxTreeSteps := by
          intro k z
          have h1 := ScaleTree.query_steps_le (trees k) z
          have h2 := (htspec k).depth_le
          have h3 : Nat.log q P.card ≤ Nat.log q n := Nat.log_mono_right hPn
          omega
        have hinit_st := htree_st ⟨L - 1, by omega⟩ qPt
        have hbin_st := scaleBinSearchLoop_steps_le r cProd maxTreeSteps trees htree_st qPt 0
          (L - 1) (by omega) ((trees ⟨L - 1, by omega⟩).query qPt).val
        have hbin_nat : (if 0 < L - 1 then Nat.log 2 (L - 1 - 0) + 1 else 0) ≤ Nat.log 2 L + 1 := by
          split_ifs
          · exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
          · omega
        have hsteps_nat : (trie.lookupTimed (Hamming.ofHamming qPt)).steps +
            (((trees ⟨L - 1, by omega⟩).query qPt).steps +
              (scaleBinSearchLoop r cProd trees qPt 0 (L - 1) (by omega)
                ((trees ⟨L - 1, by omega⟩).query qPt).val).steps) ≤
            (D + 1) + (Nat.log 2 L + 2) * (maxTreeSteps + r) := by
          have h1 : (scaleBinSearchLoop r cProd trees qPt 0 (L - 1) (by omega)
              ((trees ⟨L - 1, by omega⟩).query qPt).val).steps ≤
              (Nat.log 2 L + 1) * (maxTreeSteps + r) :=
            hbin_st.trans (Nat.mul_le_mul_right _ hbin_nat)
          have h2 : maxTreeSteps + (Nat.log 2 L + 1) * (maxTreeSteps + r) ≤
              (Nat.log 2 L + 2) * (maxTreeSteps + r) := by
            nlinarith only
          omega
        have hlogq_le : (Nat.log q n : ℝ) ≤ 2 * logN / logLogN := by
          have hq_ge : logN / 2 ≤ (q : ℝ) := by
            have h1 : (Nat.floor logN : ℝ) ≤ (q : ℝ) := by exact_mod_cast le_max_right 2 _
            have h2 : logN - 1 < (Nat.floor logN : ℝ) := Nat.sub_one_lt_floor _
            linarith only [h1, h2, hlogN_ge4]
          have hlogq_ge : logLogN / 2 ≤ Real.logb 2 (q : ℝ) := by
            have h1 : Real.logb 2 (logN / 2) ≤ Real.logb 2 (q : ℝ) :=
              Real.logb_le_logb_of_le (by norm_num) (by positivity) hq_ge
            rw [Real.logb_div hlogN_pos.ne' (by norm_num),
              Real.logb_self_eq_one (by norm_num)] at h1
            linarith only [h1, hlogLogN_ge2]
          have hpow : (q : ℝ) ^ Nat.log q n ≤ (n : ℝ) := by
            exact_mod_cast Nat.pow_log_le_self q (by omega : n ≠ 0)
          have hlog_pow : (Nat.log q n : ℝ) * Real.logb 2 (q : ℝ) ≤ logN := by
            have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
            rwa [Real.logb_pow] at h1
          have hmul : (Nat.log q n : ℝ) * (logLogN / 2) ≤ logN :=
            (mul_le_mul_of_nonneg_left hlogq_ge (Nat.cast_nonneg _)).trans hlog_pow
          have hdiv := (le_div_iff₀ (by positivity : (0 : ℝ) < logLogN / 2)).2 hmul
          have heq : logN / (logLogN / 2) = 2 * logN / logLogN := by ring
          linarith only [hdiv, heq]
        have hper_scale : ((maxTreeSteps + r : ℕ) : ℝ) ≤ 18 * C * (logN / logLogN) := by
          have hcast : ((maxTreeSteps + r : ℕ) : ℝ) = 2 * (r : ℝ) + (Nat.log q n : ℝ) + 2 := by
            simp only [maxTreeSteps]; push_cast; ring
          have hr_log : (r : ℝ) ≤ 7 * C * (logN / logLogN) :=
            hr_le.trans (mul_le_mul_of_nonneg_left hεinv_lt.le (by positivity))
          have h1_le_ratio : (1 : ℝ) ≤ logN / logLogN :=
            (one_le_div hlogLogN_pos).2 hlogLogN_le_logN
          have h1_C : (1 : ℝ) ≤ C * (logN / logLogN) :=
            one_le_mul_of_one_le_of_one_le hC h1_le_ratio
          have h2_C : 2 * logN / logLogN ≤ 2 * C * (logN / logLogN) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (by linarith only [hC]) (by positivity)
          rw [hcast]
          linarith only [hr_log, hlogq_le, h2_C, h1_C]
        have hlogL_le : ((Nat.log 2 L + 2 : ℕ) : ℝ) ≤ (Real.logb 2 C + 3) * logLogN := by
          have h1 : (Nat.log 2 L : ℝ) ≤ Real.logb 2 L := nat_log_two_le_logb (by omega)
          have h2 : Real.logb 2 L ≤ Real.logb 2 (Real.logb 2 C + 2) + Real.logb 2 logLogN := by
            calc Real.logb 2 L
                ≤ Real.logb 2 ((Real.logb 2 C + 2) * logLogN) :=
                  Real.logb_le_logb_of_le (by norm_num) (by positivity) hL_le
              _ = Real.logb 2 (Real.logb 2 C + 2) + Real.logb 2 logLogN :=
                  Real.logb_mul (by linarith only [hlogC_nn]) hlogLogN_pos.ne'
          have h3 : Real.logb 2 (Real.logb 2 C + 2) ≤ Real.logb 2 C + 2 :=
            logb_two_le_self (by linarith only [hlogC_nn])
          have h4 : Real.logb 2 logLogN ≤ logLogN := logb_two_le_self hlogLogN_pos
          push_cast
          nlinarith only [h1, h2, h3, h4, hlogLogN_ge2, hlogC_nn]
        have hprod_q : ((Nat.log 2 L + 2 : ℕ) : ℝ) * ((maxTreeSteps + r : ℕ) : ℝ) ≤
            54 * C * (1 + Real.logb 2 C) * logN := by
          have hmul := mul_le_mul hlogL_le hper_scale (by positivity) (by positivity)
          have hcancel : (Real.logb 2 C + 3) * logLogN * (18 * C * (logN / logLogN)) =
              18 * C * (Real.logb 2 C + 3) * logN := by
            field_simp [hlogLogN_pos.ne']
          rw [hcancel] at hmul
          have hle54 : 18 * C * (Real.logb 2 C + 3) * logN ≤
              54 * C * (1 + Real.logb 2 C) * logN := by
            have h1 : Real.logb 2 C + 3 ≤ 3 * (1 + Real.logb 2 C) := by linarith only [hlogC_nn]
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 18 * C)
            have h3 := mul_le_mul_of_nonneg_right h2 hlogN_pos.le
            linarith only [h3]
          exact hmul.trans hle54
        have hsteps_r : (((trie.lookupTimed (Hamming.ofHamming qPt)).steps +
            (((trees ⟨L - 1, by omega⟩).query qPt).steps +
              (scaleBinSearchLoop r cProd trees qPt 0 (L - 1) (by omega)
                ((trees ⟨L - 1, by omega⟩).query qPt).val).steps) : ℕ) : ℝ) ≤
            ((D : ℝ) + 1) + ((Nat.log 2 L + 2 : ℕ) : ℝ) * ((maxTreeSteps + r : ℕ) : ℝ) := by
          exact_mod_cast hsteps_nat
        have hD1 : (D : ℝ) + 1 ≤ 2 * C * (1 + Real.logb 2 C) * logN := by
          have hC1 : C ≤ C * (1 + Real.logb 2 C) := by nlinarith only [hC, hlogC_nn]
          nlinarith only [hD, hC1, hC, hlogN_ge4]
        have hfinal : ((D : ℝ) + 1) + ((Nat.log 2 L + 2 : ℕ) : ℝ) *
            ((maxTreeSteps + r : ℕ) : ℝ) ≤ 100 * C * (1 + Real.logb 2 C) * logN := by
          have hpos : 0 ≤ C * (1 + Real.logb 2 C) * logN := by positivity
          linarith only [hD1, hprod_q, hpos]
        exact hsteps_r.trans hfinal
    · -- 3. Space bound `100 * C * (1 + log_2 C) * ε⁻¹ * |P| * n^ε * log_2 n`
      exact (lem_det_NNS_case2_space_prep hC hn P hPne hPn hε0 hε1 rfl htrie_bound hεinv_lt hr_le
        h2b_le hK_le hL_le trees htspec).1
    · -- 4. Preprocessing time bound `400 * C^2 * (1 + log_2 C) * n^8`
      exact (lem_det_NNS_case2_space_prep hC hn P hPne hPn hε0 hε1 rfl htrie_bound hεinv_lt hr_le
        h2b_le hK_le hL_le trees htspec).2

/-- Lemma 3.3 (`lem:det-NNS`, `main.tex:1250-1278`): for every $0 < \epsilon < 1$, `hammingDetANN`
is a deterministic $O(\epsilon^{-2} \log\log n)$-ANN for $n$-point datasets ($n \ge 16$) in
Hamming space $(\{0, 1\}^D, d_{\mathcal{H}})$ with $D \le C \log_2 n$ ($C \ge 1$), achieving:
- approximation factor at most $1000 C \epsilon^{-2} \log_2 \log_2 n$,
- query time at most $100 C (1 + \log_2 C) \log_2 n = O(\log n)$,
- space at most $100 C (1 + \log_2 C) \epsilon^{-1} n^{1+\epsilon} \log_2 n =
  \tilde{O}(\epsilon^{-1} n^{1+\epsilon})$, and
- preprocessing time at most $400 C^2 (1 + \log_2 C) n^8 = \mathrm{poly}(n)$. -/
theorem lem_det_NNS {D : ℕ} {C : ℝ} (hC : 1 ≤ C) (P : Finset (HammingCube D))
    (hP : 16 ≤ P.card) (hD : (D : ℝ) ≤ C * Real.logb 2 P.card)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    let ds := hammingDetANN P hP hε0
    let logN := Real.logb 2 (P.card : ℝ)
    let logLogN := Real.logb 2 logN
    ds.IsApprox (1000 * C * ε⁻¹ ^ 2 * logLogN) ∧
    (∀ q : HammingCube D, ((ds.query q).steps : ℝ) ≤
      100 * C * (1 + Real.logb 2 C) * logN) ∧
    (ds.space : ℝ) ≤
      100 * C * (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) ^ (1 + ε) * logN ∧
    (ds.prepSteps : ℝ) ≤
      400 * C ^ 2 * (1 + Real.logb 2 C) * (P.card : ℝ) ^ 8 := by
  have hPne : P.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨happrox, hquery, hspace, hprep⟩ :=
    lem_det_NNS_of_le hC hP P hPne le_rfl hD hε0 hε1
  refine ⟨?_, hquery, ?_, hprep⟩
  · rw [DetANN.isApprox_iff] at happrox ⊢
    intro q p hp
    exact (happrox q p hp).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg)
  · have hrpow : (P.card : ℝ) * (P.card : ℝ) ^ ε = (P.card : ℝ) ^ (1 + ε) := by
      rw [add_comm, Real.rpow_add_one (by positivity : (P.card : ℝ) ≠ 0), mul_comm]
    calc ((hammingDetANN P hP hε0).space : ℝ)
        ≤ 100 * C * (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) * (P.card : ℝ) ^ ε *
            Real.logb 2 (P.card : ℝ) := hspace
      _ = 100 * C * (1 + Real.logb 2 C) * ε⁻¹ * ((P.card : ℝ) * (P.card : ℝ) ^ ε) *
            Real.logb 2 (P.card : ℝ) := by ring
      _ = 100 * C * (1 + Real.logb 2 C) * ε⁻¹ * (P.card : ℝ) ^ (1 + ε) *
            Real.logb 2 (P.card : ℝ) := by rw [hrpow]

end Papers.arxiv_2608_22488
