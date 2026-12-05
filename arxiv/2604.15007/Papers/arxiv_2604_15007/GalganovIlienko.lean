module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tejas Iyer, "A counter-example to
   persistence in generalised preferential attachment trees", arXiv:2604.15007 (v1),
   https://arxiv.org/abs/2604.15007v1, DOI: https://doi.org/10.1214/26-ecp809. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.CrumpModeJagers.PureBirth

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Analysis.PSeries

/-!
# Galganov–Ilienko Pure Birth Explosion Construction (`arXiv:2604.15007`, Section 2)

Defines the Galganov–Ilienko block-structured pure birth rate sequence `galganovIlienkoRate`
(and the generalized block-lead family `blockSeq`) matching
`main.tex` (Section 2, Proof of Theorem
`\label{thm:counter-example}`), and proves that the associated pure-birth Crump–Mode–Jagers
process is explosive (`IsExplosiveCMJ`).

## Main declarations

- `Papers.arxiv_2604_15007.dBlock`, `Papers.arxiv_2604_15007.alphaBlock`,
  `Papers.arxiv_2604_15007.blockStart`, `Papers.arxiv_2604_15007.blockIdx`
- `Papers.arxiv_2604_15007.blockSeq`, `Papers.arxiv_2604_15007.galganovIlienkoRate`
- `Papers.arxiv_2604_15007.isExplosiveCMJ_pureBirthLaw_galganovIlienkoRate`

## Source correspondence

- `main.tex`, Section 2, Proof of Theorem
  `\label{thm:counter-example}` (block parameters `d_k = 4^{k^2}`, `\alpha_k = 2^{2^{k^3}}`,
  lead-block rate sequences, and explosion of the Galganov–Ilienko pure birth process).
-/

public section
noncomputable section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set TauCeti
  TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_15007

/-! ### 1. Block Parameters and Indexing -/

/-- Block width `d_{m+1} = 4^{(m+1)^2}` (`m : ℕ`) in the Galganov–Ilienko construction. -/
def dBlock (m : ℕ) : ℕ := 4 ^ ((m + 1) ^ 2)

/-- Definitional unfolding of `dBlock`. -/
theorem dBlock_def (m : ℕ) : dBlock m = 4 ^ ((m + 1) ^ 2) := by rfl

/-- Positivity of `dBlock m`. -/
theorem dBlock_pos (m : ℕ) : 0 < dBlock m := by rw [dBlock_def]; positivity

/-- Block rate `α_{m+1} = 2^{2^{(m+1)^3}}` (`m : ℕ`) in the Galganov–Ilienko construction. -/
def alphaBlock (m : ℕ) : ℕ := 2 ^ (2 ^ ((m + 1) ^ 3))

/-- Definitional unfolding of `alphaBlock`. -/
theorem alphaBlock_def (m : ℕ) : alphaBlock m = 2 ^ (2 ^ ((m + 1) ^ 3)) := by rfl

/-- Positivity of `alphaBlock m`. -/
theorem alphaBlock_pos (m : ℕ) : 0 < alphaBlock m := by rw [alphaBlock_def]; positivity

/-- Starting index `blockStart m` of the `(m + 1)`-st block `[blockStart m, blockStart (m + 1))`,
where `blockStart 0 = 0` and each block contains one lead index followed by `dBlock m` copies. -/
def blockStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => blockStart m + (1 + dBlock m)

/-- Base case `blockStart 0 = 0`. -/
@[simp] theorem blockStart_zero : blockStart 0 = 0 := by rfl

/-- Step recurrence `blockStart (m + 1) = blockStart m + (1 + dBlock m)`. -/
theorem blockStart_succ (m : ℕ) : blockStart (m + 1) = blockStart m + (1 + dBlock m) := by rfl

/-- Strict monotonicity of `blockStart`. -/
theorem blockStart_strictMono : StrictMono blockStart :=
  strictMono_nat_of_lt_succ fun m ↦ by rw [blockStart_succ]; omega

/-- Monotone order equivalence for `blockStart`. -/
theorem blockStart_le_iff {m n : ℕ} : blockStart m ≤ blockStart n ↔ m ≤ n :=
  blockStart_strictMono.le_iff_le

/-- `dBlock m` is bounded above by `blockStart (m + 1)`. -/
theorem dBlock_le_blockStart_succ (m : ℕ) : dBlock m ≤ blockStart (m + 1) := by
  rw [blockStart_succ]; omega

/-- Each index `m` is at most `blockStart m`. -/
theorem self_le_blockStart (m : ℕ) : m ≤ blockStart m := by
  induction m with
  | zero => simp
  | succ m ih => rw [blockStart_succ]; have := dBlock_pos m; omega

/-- Partial-sum formula `blockStart m = ∑ j ∈ Finset.range m, (1 + dBlock j)`. -/
theorem blockStart_eq_sum (m : ℕ) :
    blockStart m = ∑ j ∈ Finset.range m, (1 + dBlock j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [blockStart_succ, Finset.sum_range_succ, ih]

/-- Block index `m` containing `n : ℕ`, defined as the greatest `m ≤ n` with `blockStart m ≤ n`.
-/
def blockIdx (n : ℕ) : ℕ := Nat.findGreatest (fun m ↦ blockStart m ≤ n) n

/-- Definitional unfolding of `blockIdx`. -/
theorem blockIdx_def (n : ℕ) : blockIdx n = Nat.findGreatest (fun m ↦ blockStart m ≤ n) n := by
  rfl

/-- Lower bound `blockStart (blockIdx n) ≤ n`. -/
theorem blockStart_blockIdx_le (n : ℕ) : blockStart (blockIdx n) ≤ n := by
  rw [blockIdx_def]
  exact Nat.findGreatest_spec (P := fun m ↦ blockStart m ≤ n) (Nat.zero_le n) (by simp)

/-- Upper bound `n < blockStart (blockIdx n + 1)`. -/
theorem lt_blockStart_blockIdx_succ (n : ℕ) : n < blockStart (blockIdx n + 1) := by
  by_contra hnot
  have hle : blockStart (blockIdx n + 1) ≤ n := not_lt.mp hnot
  have hbound : blockIdx n + 1 ≤ n := (self_le_blockStart (blockIdx n + 1)).trans hle
  exact Nat.findGreatest_is_greatest (P := fun m ↦ blockStart m ≤ n)
    (by rw [← blockIdx_def]; exact Nat.lt_succ_self (blockIdx n)) hbound hle

/-- Characterization `blockIdx n = m ↔ blockStart m ≤ n ∧ n < blockStart (m + 1)`. -/
theorem blockIdx_eq_iff (n m : ℕ) :
    blockIdx n = m ↔ blockStart m ≤ n ∧ n < blockStart (m + 1) := by
  refine ⟨by rintro rfl; exact ⟨blockStart_blockIdx_le n, lt_blockStart_blockIdx_succ n⟩, ?_⟩
  rintro ⟨h1, h2⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (lt_blockStart_blockIdx_succ n).trans_le (blockStart_le_iff.mpr hlt); omega
  · have := h2.trans_le ((blockStart_le_iff.mpr hgt).trans (blockStart_blockIdx_le n)); omega

/-- Evaluating `blockIdx` at a block start recovers the block index. -/
@[simp] theorem blockIdx_blockStart (m : ℕ) : blockIdx (blockStart m) = m :=
  (blockIdx_eq_iff (blockStart m) m).mpr ⟨le_rfl, blockStart_strictMono (Nat.lt_succ_self m)⟩

/-- Monotonicity of `blockIdx`. -/
theorem blockIdx_mono : Monotone blockIdx := fun a b hab ↦ by
  by_contra hlt
  have h1 := lt_blockStart_blockIdx_succ b
  have h2 := blockStart_le_iff.mpr (show blockIdx b + 1 ≤ blockIdx a by omega)
  have h3 := blockStart_blockIdx_le a
  omega

/-- If `n < blockStart m`, then `blockIdx n < m`. -/
theorem blockIdx_lt_succ_of_lt {n m : ℕ} (h : n < blockStart m) : blockIdx n < m := by
  by_contra hge
  have h1 := blockStart_le_iff.mpr (not_lt.mp hge)
  have h2 := blockStart_blockIdx_le n
  omega

/-- Block-structured rate sequence with lead values `lead m` at `blockStart m` and constant value
`alphaBlock m` on the `dBlock m` subsequent positions in block `m`. -/
def blockSeq (lead : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = blockStart (blockIdx n) then lead (blockIdx n) else (alphaBlock (blockIdx n) : ℝ)

/-- Definitional unfolding of `blockSeq`. -/
theorem blockSeq_def (lead : ℕ → ℝ) (n : ℕ) :
    blockSeq lead n =
      if n = blockStart (blockIdx n) then lead (blockIdx n) else (alphaBlock (blockIdx n) : ℝ) := by
  rfl

/-- Evaluating `blockSeq` at a block start `blockStart m` returns `lead m`. -/
@[simp] theorem blockSeq_blockStart (lead : ℕ → ℝ) (m : ℕ) :
    blockSeq lead (blockStart m) = lead m := by
  rw [blockSeq_def, blockIdx_blockStart, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- On interior positions `blockStart m < n < blockStart (m + 1)`, `blockSeq lead n` equals
`alphaBlock m`. -/
theorem blockSeq_of_lt (lead : ℕ → ℝ) {m n : ℕ} (h1 : blockStart m < n)
    (h2 : n < blockStart (m + 1)) : blockSeq lead n = (alphaBlock m : ℝ) := by
  rw [blockSeq_def, (blockIdx_eq_iff n m).mpr ⟨h1.le, h2⟩,
    ite_eq_right_iff.mpr fun h ↦ absurd h h1.ne']

/-- The Galganov–Ilienko benchmark pure birth rate sequence, taking value `1` at each block start
`blockStart m` and `alphaBlock m` on the `dBlock m` interior indices of block `m`. -/
def galganovIlienkoRate : ℕ → ℝ := blockSeq (fun _ ↦ 1)

/-- Definitional unfolding of `galganovIlienkoRate`. -/
theorem galganovIlienkoRate_def (n : ℕ) :
    galganovIlienkoRate n = blockSeq (fun _ ↦ 1) n := by rfl

/-- Evaluating `galganovIlienkoRate` at any block start gives `1`. -/
@[simp] theorem galganovIlienkoRate_blockStart (m : ℕ) :
    galganovIlienkoRate (blockStart m) = 1 := by
  rw [galganovIlienkoRate_def, blockSeq_blockStart]

/-- On interior positions `blockStart m < n < blockStart (m + 1)`, `galganovIlienkoRate n` equals
`alphaBlock m`. -/
theorem galganovIlienkoRate_of_lt {m n : ℕ} (h1 : blockStart m < n)
    (h2 : n < blockStart (m + 1)) : galganovIlienkoRate n = (alphaBlock m : ℝ) := by
  rw [galganovIlienkoRate_def, blockSeq_of_lt _ h1 h2]

/-- Lower bound `1 ≤ galganovIlienkoRate n` for all `n : ℕ`. -/
theorem one_le_galganovIlienkoRate (n : ℕ) : 1 ≤ galganovIlienkoRate n := by
  rw [galganovIlienkoRate_def, blockSeq_def]
  split_ifs
  · exact le_rfl
  · exact_mod_cast Nat.succ_le_of_lt (alphaBlock_pos (blockIdx n))

/-- Strict positivity `0 < galganovIlienkoRate n` for all `n : ℕ`. -/
theorem galganovIlienkoRate_pos (n : ℕ) : 0 < galganovIlienkoRate n :=
  zero_lt_one.trans_le (one_le_galganovIlienkoRate n)

/-! ### 2. Unit-Exponential Representation and Combinatorial Block Estimates -/

private def pureBirthScaleRoot (r : ℕ → ℝ) (e : ℕ → ℝ) : Measure ℝ≥0 :=
  pureBirthPointMap fun j : ℕ ↦ Real.toNNReal ((r j)⁻¹ * e j)

@[fun_prop] private lemma measurable_pureBirthScaleRoot (r : ℕ → ℝ) :
    Measurable (pureBirthScaleRoot r) :=
  measurable_pureBirthPointMap.comp (measurable_pi_iff.mpr fun j ↦
    measurable_real_toNNReal.comp (measurable_const_mul _ |>.comp (measurable_pi_apply j)))

private lemma map_pureBirthScaleRoot {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map (pureBirthScaleRoot r) =
      pureBirthLaw r := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ : ∀ j : ℕ, IsProbabilityMeasure (nnrealExpMeasure (r j)) :=
    fun j ↦ isProbabilityMeasure_nnrealExpMeasure (hr j)
  let P0 := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let g : (ℕ → ℝ) → ℕ → ℝ≥0 := fun e j ↦ Real.toNNReal ((r j)⁻¹ * e j)
  have hm_step : ∀ j : ℕ, Measurable (fun x : ℝ ↦ Real.toNNReal ((r j)⁻¹ * x)) := fun j ↦
    measurable_real_toNNReal.comp (measurable_const_mul _)
  have hm_g : Measurable g := measurable_pi_iff.mpr fun j ↦
    (hm_step j).comp (measurable_pi_apply j)
  have hg_ind : iIndepFun (fun (j : ℕ) (e : ℕ → ℝ) ↦ g e j) P0 :=
    (iIndepFun_eval_infinitePi _).comp (fun (j : ℕ) (x : ℝ) ↦ Real.toNNReal ((r j)⁻¹ * x)) hm_step
  have hg_map : P0.map g = Measure.infinitePi fun j : ℕ ↦ nnrealExpMeasure (r j) := by
    have hprod_map := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun j ↦
      (hm_step j).comp (measurable_pi_apply j))).mp hg_ind
    rw [show P0.map g = Measure.infinitePi fun j : ℕ ↦
        Measure.map (fun e : ℕ → ℝ ↦ Real.toNNReal ((r j)⁻¹ * e j)) P0 from hprod_map]
    refine congrArg Measure.infinitePi (funext fun j ↦ ?_)
    have h1 : P0.map (fun e : ℕ → ℝ ↦ Real.toNNReal ((r j)⁻¹ * e j)) =
        (P0.map (fun e ↦ e j)).map (fun x : ℝ ↦ Real.toNNReal ((r j)⁻¹ * x)) :=
      (Measure.map_map (hm_step j) (measurable_pi_apply j)).symm
    have h2 : (expMeasure 1).map (fun x : ℝ ↦ Real.toNNReal ((r j)⁻¹ * x)) =
        ((expMeasure 1).map (fun x : ℝ ↦ (r j)⁻¹ * x)).map Real.toNNReal :=
      (Measure.map_map measurable_real_toNNReal (measurable_const_mul _)).symm
    change P0.map (fun e ↦ Real.toNNReal ((r j)⁻¹ * e j)) = _
    rw [h1, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) j,
      h2, expMeasure_map_const_mul (inv_pos.mpr (hr j)), one_div, inv_inv (r j),
      nnrealExpMeasure_def]
  change P0.map (pureBirthPointMap ∘ g) = _
  rw [← Measure.map_map measurable_pureBirthPointMap hm_g, hg_map, pureBirthLaw_def]

private lemma ae_pos_infinitePi_expMeasure_one_root :
    ∀ᵐ e : ℕ → ℝ ∂Measure.infinitePi fun _ : ℕ ↦ expMeasure 1, ∀ j : ℕ, 0 < e j := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P0 := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  rw [ae_all_iff]; intro j
  have hae : ∀ᵐ x ∂P0.map (fun e : ℕ → ℝ ↦ e j), 0 < x := by
    rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) j]; exact ae_pos_expMeasure 1
  exact (ae_map_iff (measurable_pi_apply j).aemeasurable measurableSet_Ioi).mp hae

private lemma pureBirthScaleRoot_Iic_gt_of_sum_le {r : ℕ → ℝ} (hr : ∀ j, 0 < r j)
    {e : ℕ → ℝ} (he : ∀ j, 0 < e j) {N : ℕ} {t : ℝ≥0}
    (hsum : ∑ j ∈ Finset.range (N + 1), (r j)⁻¹ * e j ≤ (t : ℝ)) :
    (N : ℝ≥0∞) < pureBirthScaleRoot r e (Iic t) := by
  have hle_sum : ∑ j ∈ Finset.range (N + 1), Real.toNNReal ((r j)⁻¹ * e j) ≤ t := by
    rw [← NNReal.coe_le_coe, NNReal.coe_sum]
    calc ∑ j ∈ Finset.range (N + 1), ((Real.toNNReal ((r j)⁻¹ * e j) : ℝ≥0) : ℝ)
        = ∑ j ∈ Finset.range (N + 1), (r j)⁻¹ * e j := Finset.sum_congr rfl fun j _ ↦
          Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr (hr j).le) (he j).le)
      _ ≤ (t : ℝ) := hsum
  rw [pureBirthScaleRoot, pureBirthPointMap_Iic]
  have hfin : ∑ k ∈ Finset.range (N + 1),
      (if ∑ j ∈ Finset.range (k + 1), Real.toNNReal ((r j)⁻¹ * e j) ≤ t
        then (1 : ℝ≥0∞) else 0) = ((N + 1 : ℕ) : ℝ≥0∞) := by
    have hterm : ∀ k ∈ Finset.range (N + 1),
        (if ∑ j ∈ Finset.range (k + 1), Real.toNNReal ((r j)⁻¹ * e j) ≤ t
          then (1 : ℝ≥0∞) else 0) = (1 : ℝ≥0∞) := fun k hk ↦ by
      have hle_k : ∑ j ∈ Finset.range (k + 1), Real.toNNReal ((r j)⁻¹ * e j) ≤ t :=
        (Finset.sum_le_sum_of_subset (Finset.range_mono (Finset.mem_range.mp hk))).trans hle_sum
      exact ite_eq_left_iff.mpr fun h ↦ absurd hle_k h
    rw [Finset.sum_congr rfl hterm]; simp
  exact (by exact_mod_cast Nat.lt_succ_self N : (N : ℝ≥0∞) < ((N + 1 : ℕ) : ℝ≥0∞)).trans_le
    (hfin.symm.le.trans (sum_le_tsum (Finset.range (N + 1))))

private lemma dBlock_eq_two_pow (m : ℕ) : dBlock m = 2 ^ (2 * (m + 1) ^ 2) := by
  rw [dBlock_def, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

private def S1Finset (i : ℕ) : Finset ℕ :=
  (Finset.range (blockStart (i + 1) + 1)).filter
    fun j ↦ j = blockStart (blockIdx j) ∨ (blockIdx j + 1) ^ 3 ≤ Nat.log 2 i

private lemma card_S1_le {i : ℕ} (hi : 256 ≤ i) : (S1Finset i).card ≤ 4 * i := by
  let N := blockStart (i + 1)
  let L := Nat.log 2 i
  let A := (Finset.range (N + 1)).filter fun j ↦ j = blockStart (blockIdx j)
  let B := (Finset.range (N + 1)).filter
    fun j ↦ j ≠ blockStart (blockIdx j) ∧ (blockIdx j + 1) ^ 3 ≤ L
  have hsub_AB : S1Finset i ⊆ A ∪ B := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjN, h1 | h2⟩
    · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hjN, h1⟩)
    · by_cases hEq : j = blockStart (blockIdx j)
      · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨hjN, hEq⟩)
      · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨hjN, hEq, h2⟩)
  have hA_sub : A ⊆ (Finset.range (i + 2)).image blockStart := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjN, hjEq⟩
    have hj_le : j ≤ blockStart (i + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjN)
    rw [hjEq] at hj_le ⊢
    exact Finset.mem_image.mpr ⟨blockIdx j,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (blockStart_le_iff.mp hj_le)), rfl⟩
  have hA_card : A.card ≤ i + 2 :=
    (Finset.card_le_card hA_sub).trans (Finset.card_image_le.trans (by simp))
  have hL8 : 8 ≤ L := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hi)
  have hpowL : 2 ^ L ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hB_exp : ∀ m : ℕ, (m + 1) ^ 3 ≤ L → 2 * (m + 1) ^ 2 ≤ L := fun m hm ↦ by
    have hc : (2 * (m + 1) ^ 2) ^ 3 ≤ L ^ 3 := calc
      (2 * (m + 1) ^ 2) ^ 3 = 8 * ((m + 1) ^ 3) ^ 2 := by ring
      _ ≤ 8 * L ^ 2 := by gcongr
      _ ≤ L * L ^ 2 := by gcongr
      _ = L ^ 3 := by ring
    by_contra hlt
    have : L ^ 3 < (2 * (m + 1) ^ 2) ^ 3 := Nat.pow_lt_pow_left (not_le.mp hlt) (by norm_num)
    omega
  have hd_half : ∀ m : ℕ, 4 * dBlock m ≤ dBlock (m + 1) := fun m ↦ by
    rw [dBlock_def, dBlock_def]
    have hexp : (m + 1) ^ 2 + 1 ≤ (m + 1 + 1) ^ 2 := by
      have : (m + 1 + 1) ^ 2 = (m + 1) ^ 2 + 2 * m + 3 := by ring
      omega
    calc 4 * 4 ^ ((m + 1) ^ 2) = 4 ^ ((m + 1) ^ 2 + 1) := (pow_succ' 4 ((m + 1) ^ 2)).symm
      _ ≤ 4 ^ ((m + 1 + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) hexp
  have hsum_d_le : ∀ K : ℕ, 3 * (∑ m ∈ Finset.range (K + 1), dBlock m) ≤ 4 * dBlock K := by
    intro K; induction K with
    | zero => simp [dBlock_def]
    | succ K ih => rw [Finset.sum_range_succ]; have := hd_half K; omega
  let S := (Finset.range (L + 1)).filter fun m ↦ (m + 1) ^ 3 ≤ L
  have h0S : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ L), by simp; omega⟩
  let K := S.max' ⟨0, h0S⟩
  have hK_le : (K + 1) ^ 3 ≤ L := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, h0S⟩)).2
  have hK_max : ∀ m : ℕ, (m + 1) ^ 3 ≤ L → m ≤ K := fun m hm ↦ by
    refine Finset.le_max' S m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hm⟩)
    have : m + 1 ≤ (m + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    omega
  have hB_sub : B ⊆ (Finset.range (K + 1)).biUnion
      fun m ↦ Finset.Ioo (blockStart m) (blockStart (m + 1)) := fun j hj ↦ by
    rcases Finset.mem_filter.mp hj with ⟨_, hne, hle⟩
    exact Finset.mem_biUnion.mpr ⟨blockIdx j,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hK_max _ hle)), Finset.mem_Ioo.mpr
        ⟨lt_of_le_of_ne (blockStart_blockIdx_le j) (Ne.symm hne), lt_blockStart_blockIdx_succ j⟩⟩
  have hB_card_sum : B.card ≤ ∑ m ∈ Finset.range (K + 1), dBlock m := by
    refine (Finset.card_le_card hB_sub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Nat.card_Ioo, blockStart_succ]; omega
  have hd_le_2L : dBlock K ≤ 2 ^ L := by
    rw [dBlock_eq_two_pow]; exact Nat.pow_le_pow_right (by norm_num) (hB_exp K hK_le)
  have hB_card : 3 * B.card ≤ 4 * i := calc
    3 * B.card ≤ 3 * ∑ m ∈ Finset.range (K + 1), dBlock m := Nat.mul_le_mul_left 3 hB_card_sum
    _ ≤ 4 * dBlock K := hsum_d_le K
    _ ≤ 4 * 2 ^ L := Nat.mul_le_mul_left 4 hd_le_2L
    _ ≤ 4 * i := Nat.mul_le_mul_left 4 hpowL
  have hfinal := (Finset.card_le_card hsub_AB).trans (Finset.card_union_le A B)
  omega

private lemma block_ratio_le_half_pow {i j : ℕ} (hi : 256 ≤ i)
    (hL_lt : Nat.log 2 i < (blockIdx j + 1) ^ 3) :
    (dBlock (blockIdx j) : ℝ) / (alphaBlock (blockIdx j) : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (i / 2) := by
  let m := blockIdx j
  let k := m + 1
  have hL8 : 8 ≤ Nat.log 2 i := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hi)
  have hL_lt' : Nat.log 2 i < k ^ 3 := hL_lt
  have hk3 : 3 ≤ k := by
    by_contra hk2
    have hpow2 : k ^ 3 ≤ 2 ^ 3 := Nat.pow_le_pow_left (Nat.lt_succ_iff.mp (not_le.mp hk2)) 3
    omega
  have h2k2_le : 2 * k ^ 2 ≤ 2 ^ (k ^ 3 - 1) := by
    have hk_ind : ∀ n ≥ 3, 2 * n ^ 2 ≤ 2 ^ (n ^ 3 - 1) := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have hstep1 : 2 * (n + 1) ^ 2 ≤ 4 * (2 * n ^ 2) := by nlinarith
        have h1_le : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n (by omega)
        have hcube_step : n ^ 3 + 2 ≤ (n + 1) ^ 3 := by nlinarith
        have hexp : (n ^ 3 - 1) + 2 ≤ (n + 1) ^ 3 - 1 := by omega
        calc 2 * (n + 1) ^ 2 ≤ 4 * (2 * n ^ 2) := hstep1
          _ ≤ 2 ^ (n ^ 3 - 1) * 2 ^ 2 := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, mul_comm (2 ^ 2)]
              exact Nat.mul_le_mul_right _ ih
          _ = 2 ^ ((n ^ 3 - 1) + 2) := (pow_add _ _ _).symm
          _ ≤ 2 ^ ((n + 1) ^ 3 - 1) := Nat.pow_le_pow_right (by norm_num) hexp
    exact hk_ind k hk3
  have hi_lt_2k3 : i < 2 ^ (k ^ 3) :=
    (Nat.lt_pow_succ_log_self (by norm_num) i).trans_le
      (Nat.pow_le_pow_right (by norm_num) hL_lt')
  have hexp_sub : i / 2 + 2 * k ^ 2 ≤ 2 ^ (k ^ 3) := by
    have h1_le : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
    have hpow_half : 2 ^ (k ^ 3) = 2 ^ (k ^ 3 - 1) * 2 := by
      conv_lhs => rw [show k ^ 3 = (k ^ 3 - 1) + 1 by omega, pow_succ]
    omega
  have hnat_mul : 2 ^ (i / 2) * dBlock m ≤ alphaBlock m := by
    rw [dBlock_eq_two_pow, alphaBlock_def, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hexp_sub
  have hreal_mul : (dBlock m : ℝ) * (2 : ℝ) ^ (i / 2) ≤ (alphaBlock m : ℝ) := by
    have h1 : (2 : ℝ) ^ (i / 2) * (dBlock m : ℝ) ≤ (alphaBlock m : ℝ) := by exact_mod_cast hnat_mul
    linarith [mul_comm ((2 : ℝ) ^ (i / 2)) (dBlock m : ℝ)]
  rw [inv_pow]
  refine (div_le_iff₀ (by exact_mod_cast alphaBlock_pos m)).mpr ?_
  rwa [inv_mul_eq_div, le_div_iff₀ (by positivity)]

private lemma S1_lower_prob {i : ℕ} (hi : 256 ≤ i) :
    let P0 := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
    let t : ℝ := ((i + 2 : ℝ) ^ 2)⁻¹
    Real.exp (-(t / 2)) * ((t / 2) / (4 * (i : ℝ))) ^ (4 * i) ≤
      P0.real {e : ℕ → ℝ | ∑ j ∈ S1Finset i, (galganovIlienkoRate j)⁻¹ * e j ≤ t / 2} := by
  intro P0 t
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let S1 := S1Finset i
  let d := 4 * i
  have hd1 : 1 ≤ d := by dsimp [d]; omega
  have hS1_le : S1.card ≤ d := card_S1_le hi
  have ht_pos : 0 < t / 2 := by dsimp [t]; positivity
  let k := S1.card
  let emb : Fin k ↪o ℕ := S1.orderEmbOfFin rfl
  let M : ℕ := Finset.univ.sup (fun a : Fin k ↦ emb a) + 1
  let idxMap : ℕ → ℕ := fun n ↦ if hn : n < k then emb ⟨n, hn⟩ else M + (n - k)
  have hidx_inj : Function.Injective idxMap := fun a b hab ↦ by
    by_cases ha : a < k <;> by_cases hb : b < k
    · simp only [idxMap, ha, hb, ↓reduceDIte] at hab; exact congrArg Fin.val (emb.injective hab)
    · simp only [idxMap, ha, hb, ↓reduceDIte] at hab
      have := Nat.lt_succ_of_le
        (Finset.le_sup (f := fun x : Fin k ↦ emb x) (Finset.mem_univ ⟨a, ha⟩))
      omega
    · simp only [idxMap, ha, hb, ↓reduceDIte] at hab
      have := Nat.lt_succ_of_le
        (Finset.le_sup (f := fun x : Fin k ↦ emb x) (Finset.mem_univ ⟨b, hb⟩))
      omega
    · simp only [idxMap, ha, hb, ↓reduceDIte] at hab; omega
  let Y : ℕ → (ℕ → ℝ) → ℝ := fun n e ↦ e (idxMap n)
  have hY_meas : ∀ n : ℕ, Measurable (Y n) := fun n ↦ measurable_pi_apply (idxMap n)
  have hY_ind : iIndepFun Y P0 := (iIndepFun_eval_infinitePi _).precomp hidx_inj
  have hY_law : ∀ n < d, HasLaw (Y n) (expMeasure 1) P0 := fun n _ ↦
    ⟨(hY_meas n).aemeasurable, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) _⟩
  have hsum_law := hasLaw_sum_iid_expMeasure_gammaMeasure hd1 zero_lt_one hY_ind hY_law
  have hsum_meas : Measurable fun e : ℕ → ℝ ↦ ∑ n ∈ Finset.range d, Y n e :=
    Finset.measurable_sum _ fun n _ ↦ hY_meas n
  have hgamma := (measureReal_Iic_gammaMeasure_nat_ge hd1 zero_lt_one ht_pos).1.trans
    (measureReal_Iic_gammaMeasure_nat_ge hd1 zero_lt_one ht_pos).2
  have hgamma_eq : P0.real {e : ℕ → ℝ | ∑ n ∈ Finset.range d, Y n e ≤ t / 2} =
      (gammaMeasure (d : ℝ) 1).real (Iic (t / 2)) := by
    have hpre : {e : ℕ → ℝ | ∑ n ∈ Finset.range d, Y n e ≤ t / 2} =
        (fun e ↦ ∑ n ∈ Finset.range d, Y n e) ⁻¹' Iic (t / 2) := rfl
    rw [hpre, measureReal_def, ← Measure.map_apply hsum_meas measurableSet_Iic,
      hsum_law.map_eq, measureReal_def]
  have hsub_ae : {e : ℕ → ℝ | ∑ n ∈ Finset.range d, Y n e ≤ t / 2} ∩
      {e : ℕ → ℝ | ∀ j : ℕ, 0 < e j} ⊆
      {e : ℕ → ℝ | ∑ j ∈ S1, (galganovIlienkoRate j)⁻¹ * e j ≤ t / 2} := by
    rintro e ⟨he_sum, he_pos⟩
    have hS1_eq_sum : ∑ j ∈ S1, e j = ∑ n ∈ Finset.range k, Y n e := by
      symm
      refine Finset.sum_nbij' (fun n ↦ idxMap n)
        (fun j ↦ if hj : j ∈ S1 then (S1.orderIsoOfFin rfl).symm ⟨j, hj⟩ else 0)
        (fun n hn ↦ by
          have hnk := Finset.mem_range.mp hn
          simp only [idxMap, hnk, ↓reduceDIte]
          exact Finset.orderEmbOfFin_mem S1 rfl ⟨n, hnk⟩)
        (fun j hj ↦ Finset.mem_range.mpr (by
          simp only [hj, ↓reduceDIte]; exact ((S1.orderIsoOfFin rfl).symm ⟨j, hj⟩).2))
        (fun n hn ↦ by
          have hnk := Finset.mem_range.mp hn
          have hmem : idxMap n ∈ S1 := by
            simp only [idxMap, hnk, ↓reduceDIte]; exact Finset.orderEmbOfFin_mem S1 rfl ⟨n, hnk⟩
          simp only [hmem, ↓reduceDIte]
          have heq : (⟨idxMap n, hmem⟩ : S1) = S1.orderIsoOfFin rfl ⟨n, hnk⟩ := by
            ext; simp [idxMap, hnk, emb]
          rw [heq, OrderIso.symm_apply_apply])
        (fun j hj ↦ by
          simp only [hj, ↓reduceDIte]
          set a := (S1.orderIsoOfFin rfl).symm ⟨j, hj⟩
          dsimp only [idxMap]
          split_ifs with h
          · exact congrArg Subtype.val ((S1.orderIsoOfFin rfl).apply_symm_apply ⟨j, hj⟩)
          · exact absurd a.2 h)
        (fun _ _ ↦ rfl)
    have hr_le : ∑ j ∈ S1, (galganovIlienkoRate j)⁻¹ * e j ≤ ∑ j ∈ S1, e j :=
      Finset.sum_le_sum fun j _ ↦ by
        calc (galganovIlienkoRate j)⁻¹ * e j ≤ 1 * e j := mul_le_mul_of_nonneg_right
              (inv_le_one_of_one_le₀ (one_le_galganovIlienkoRate j)) (he_pos j).le
          _ = e j := one_mul _
    have hk_le_sum : ∑ n ∈ Finset.range k, Y n e ≤ ∑ n ∈ Finset.range d, Y n e :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hS1_le)
        fun n _ _ ↦ (he_pos (idxMap n)).le
    exact hr_le.trans (hS1_eq_sum.symm ▸ hk_le_sum.trans he_sum)
  have hae_le : P0.real {e : ℕ → ℝ | ∑ n ∈ Finset.range d, Y n e ≤ t / 2} ≤
      P0.real {e : ℕ → ℝ | ∑ j ∈ S1, (galganovIlienkoRate j)⁻¹ * e j ≤ t / 2} := by
    have hinter : P0 ({e : ℕ → ℝ | ∑ n ∈ Finset.range d, Y n e ≤ t / 2} ∩
          {e : ℕ → ℝ | ∀ j : ℕ, 0 < e j}) =
        P0 {e : ℕ → ℝ | ∑ n ∈ Finset.range d, Y n e ≤ t / 2} := by
      rw [Set.inter_comm]
      exact Measure.measure_inter_eq_of_ae ae_pos_infinitePi_expMeasure_one_root
    rw [measureReal_def, ← hinter, ← measureReal_def]
    exact measureReal_mono hsub_ae
  simpa [d] using hgamma.trans (hgamma_eq.symm.trans_le hae_le)

private lemma S2_upper_prob {i : ℕ} (hi : 256 ≤ i) :
    let P0 := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
    let S2 := Finset.range (blockStart (i + 1) + 1) \ S1Finset i
    let t : ℝ := ((i + 2 : ℝ) ^ 2)⁻¹
    (1 : ℝ) / 2 ≤
      P0.real {e : ℕ → ℝ | ∑ j ∈ S2, (galganovIlienkoRate j)⁻¹ * e j ≤ t / 2} := by
  intro P0 S2 t
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let f : (ℕ → ℝ) → ℝ := fun e ↦ ∑ j ∈ S2, (galganovIlienkoRate j)⁻¹ * e j
  have hf_int_term : ∀ j : ℕ,
      Integrable (fun e : ℕ → ℝ ↦ (galganovIlienkoRate j)⁻¹ * e j) P0 := fun j ↦ by
    have hmap : P0.map (fun e : ℕ → ℝ ↦ e j) = expMeasure 1 :=
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) j
    have hint_ej : Integrable (fun e : ℕ → ℝ ↦ e j) P0 := by
      refine (integrable_map_measure continuous_id'.aestronglyMeasurable
        (measurable_pi_apply j).aemeasurable).mp ?_
      rw [hmap]; simpa using integrable_pow_expMeasure zero_lt_one 1
    exact hint_ej.const_mul (galganovIlienkoRate j)⁻¹
  have hf_int_finset : ∀ s : Finset ℕ,
      Integrable (fun e : ℕ → ℝ ↦ ∑ j ∈ s, (galganovIlienkoRate j)⁻¹ * e j) P0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hf_int_term a).add ih
  have hf_integral_eq : ∫ e : ℕ → ℝ, f e ∂P0 = ∑ j ∈ S2, (galganovIlienkoRate j)⁻¹ := by
    have hint_ej_eq : ∀ j : ℕ, ∫ e : ℕ → ℝ, (galganovIlienkoRate j)⁻¹ * e j ∂P0 =
        (galganovIlienkoRate j)⁻¹ := fun j ↦ by
      rw [integral_const_mul]
      have hcomp := integral_map (μ := P0) (φ := fun e : ℕ → ℝ ↦ e j) (G := ℝ)
        (measurable_pi_apply j).aemeasurable (continuous_id' (X := ℝ)).aestronglyMeasurable
      change ∫ x : ℝ, x ∂(P0.map (fun e ↦ e j)) = ∫ e : ℕ → ℝ, e j ∂P0 at hcomp
      rw [← hcomp, Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ expMeasure 1) j,
        integral_id_expMeasure zero_lt_one, inv_one, mul_one]
    have hsum_eq : ∀ s : Finset ℕ,
        ∫ e : ℕ → ℝ, (∑ j ∈ s, (galganovIlienkoRate j)⁻¹ * e j) ∂P0 =
          ∑ j ∈ s, ∫ e : ℕ → ℝ, (galganovIlienkoRate j)⁻¹ * e j ∂P0 := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add (hf_int_term a) (hf_int_finset s), ih]
    rw [hsum_eq S2]; exact Finset.sum_congr rfl fun j _ ↦ hint_ej_eq j
  have hS2_mem : ∀ j ∈ S2,
      blockStart (blockIdx j) < j ∧ j < blockStart (i + 1) ∧
        Nat.log 2 i < (blockIdx j + 1) ^ 3 := by
    intro j hj
    rcases Finset.mem_sdiff.mp hj with ⟨hjN, hjS1⟩
    have hj_le : j ≤ blockStart (i + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjN)
    have hnot : ¬ (j = blockStart (blockIdx j) ∨ (blockIdx j + 1) ^ 3 ≤ Nat.log 2 i) := fun h ↦
      hjS1 (Finset.mem_filter.mpr ⟨hjN, h⟩)
    push Not at hnot
    have hgt : blockStart (blockIdx j) < j := lt_of_le_of_ne (blockStart_blockIdx_le j) hnot.1.symm
    have hlt : j < blockStart (i + 1) := by
      by_contra hge
      have heq : j = blockStart (i + 1) := le_antisymm hj_le (not_lt.mp hge)
      rw [heq, blockIdx_blockStart] at hgt; exact lt_irrefl _ hgt
    exact ⟨hgt, hlt, hnot.2⟩
  have hS2_sum_le : ∑ j ∈ S2, (galganovIlienkoRate j)⁻¹ ≤ (i + 1 : ℝ) * ((2 : ℝ)⁻¹) ^ (i / 2) := by
    let T : ℕ → Finset ℕ := fun m ↦ S2 ∩ Finset.Ioo (blockStart m) (blockStart (m + 1))
    have hpart : S2 = (Finset.range (i + 1)).biUnion T := by
      ext j; simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_range, T]
      refine ⟨fun hj ↦ ?_, fun ⟨_, _, hj, _⟩ ↦ hj⟩
      obtain ⟨hgt, hlt, _⟩ := hS2_mem j hj
      exact ⟨blockIdx j, blockIdx_lt_succ_of_lt hlt, hj,
        Finset.mem_Ioo.mpr ⟨hgt, lt_blockStart_blockIdx_succ j⟩⟩
    have hdisj : (Finset.range (i + 1) : Set ℕ).PairwiseDisjoint T := fun a _ b _ hab ↦
      Finset.disjoint_left.mpr fun j hja hjb ↦ by
        have haI := Finset.mem_Ioo.mp (Finset.mem_inter.mp hja).2
        have hbI := Finset.mem_Ioo.mp (Finset.mem_inter.mp hjb).2
        exact hab (((blockIdx_eq_iff j a).mpr ⟨haI.1.le, haI.2⟩).symm.trans
          ((blockIdx_eq_iff j b).mpr ⟨hbI.1.le, hbI.2⟩))
    have hterm_m : ∀ m ∈ Finset.range (i + 1),
        ∑ j ∈ T m, (galganovIlienkoRate j)⁻¹ ≤ ((2 : ℝ)⁻¹) ^ (i / 2) := fun m _ ↦ by
      by_cases hne : (T m).Nonempty
      · obtain ⟨j₀, hj₀⟩ := hne
        rcases Finset.mem_inter.mp hj₀ with ⟨hj₀S2, hj₀Ioo⟩
        obtain ⟨_, _, hL₀⟩ := hS2_mem j₀ hj₀S2
        have hidx₀ : blockIdx j₀ = m := (blockIdx_eq_iff j₀ m).mpr
          ⟨(Finset.mem_Ioo.mp hj₀Ioo).1.le, (Finset.mem_Ioo.mp hj₀Ioo).2⟩
        have hterm_j : ∀ j ∈ T m, (galganovIlienkoRate j)⁻¹ = (alphaBlock m : ℝ)⁻¹ := fun j hj ↦ by
          have hI := Finset.mem_Ioo.mp (Finset.mem_inter.mp hj).2
          rw [galganovIlienkoRate_of_lt hI.1 hI.2]
        rw [Finset.sum_congr rfl hterm_j, Finset.sum_const, nsmul_eq_mul]
        have hcard_le : (T m).card ≤ dBlock m :=
          (Finset.card_le_card Finset.inter_subset_right).trans_eq
            (by rw [Nat.card_Ioo, blockStart_succ]; omega)
        have hratio := block_ratio_le_half_pow hi hL₀
        rw [hidx₀] at hratio
        exact (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hcard_le : ((T m).card : ℝ) ≤ (dBlock m : ℝ))
          (by positivity)).trans (by rwa [div_eq_mul_inv] at hratio)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    calc ∑ j ∈ S2, (galganovIlienkoRate j)⁻¹
        = ∑ m ∈ Finset.range (i + 1), ∑ j ∈ T m, (galganovIlienkoRate j)⁻¹ := by
          conv_lhs => rw [hpart]; exact Finset.sum_biUnion hdisj
      _ ≤ ∑ _m ∈ Finset.range (i + 1), ((2 : ℝ)⁻¹) ^ (i / 2) := Finset.sum_le_sum hterm_m
      _ = (i + 1 : ℝ) * ((2 : ℝ)⁻¹) ^ (i / 2) := by simp [nsmul_eq_mul]
  have hf_nonneg : 0 ≤ᵐ[P0] f := by
    filter_upwards [ae_pos_infinitePi_expMeasure_one_root] with e he
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (inv_nonneg.mpr (galganovIlienkoRate_pos j).le) (he j).le
  have ht_pos : 0 < t / 2 := by dsimp [t]; positivity
  have hmeas_ge : P0.real {e : ℕ → ℝ | t / 2 ≤ f e} ≤ (∫ e : ℕ → ℝ, f e ∂P0) / (t / 2) :=
    (le_div_iff₀' ht_pos).mpr
      (mul_meas_ge_le_integral_of_nonneg hf_nonneg (hf_int_finset S2) (t / 2))
  have hbound_half : ((i + 1 : ℝ) * ((2 : ℝ)⁻¹) ^ (i / 2)) / (t / 2) ≤ 1 / 2 := by
    have hdiv_eq : ((i + 1 : ℝ) * ((2 : ℝ)⁻¹) ^ (i / 2)) / (t / 2) =
        2 * (i + 1 : ℝ) * (i + 2 : ℝ) ^ 2 / (2 : ℝ) ^ (i / 2) := by
      dsimp [t]; rw [inv_pow]; field_simp
    rw [hdiv_eq, div_le_iff₀ (by positivity)]
    have hpow_ge : 4 * (i + 1) * (i + 2) ^ 2 ≤ 2 ^ (i / 2) := by
      have hi256 : 128 ≤ i / 2 := by omega
      have hk_ge : ∀ m ≥ 128, 4 * (2 * m + 3) ^ 3 ≤ 2 ^ m := fun m hm ↦ by
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hcube : (2 * (m + 1) + 3) ^ 3 ≤ 2 * (2 * m + 3) ^ 3 := by
            have hdiff : 2 * (2 * (m : ℤ) + 3) ^ 3 - (2 * ((m : ℤ) + 1) + 3) ^ 3 =
                8 * (m : ℤ) ^ 3 + 12 * (m : ℤ) ^ 2 - 42 * (m : ℤ) - 71 := by ring
            have hpos : (0 : ℤ) ≤ 2 * (2 * (m : ℤ) + 3) ^ 3 - (2 * ((m : ℤ) + 1) + 3) ^ 3 := by
              rw [hdiff]; nlinarith
            zify; linarith [hpos]
          calc 4 * (2 * (m + 1) + 3) ^ 3 ≤ 2 * (4 * (2 * m + 3) ^ 3) := by omega
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (m + 1) := by rw [pow_succ']
      have hdiv_i : i + 2 ≤ 2 * (i / 2) + 3 := by omega
      have hcube_i : (i + 2) ^ 3 ≤ (2 * (i / 2) + 3) ^ 3 := Nat.pow_le_pow_left hdiv_i 3
      calc 4 * (i + 1) * (i + 2) ^ 2 ≤ 4 * (i + 2) ^ 3 := by nlinarith
        _ ≤ 4 * (2 * (i / 2) + 3) ^ 3 := Nat.mul_le_mul_left 4 hcube_i
        _ ≤ 2 ^ (i / 2) := hk_ge (i / 2) hi256
    linarith [(by exact_mod_cast hpow_ge : (4 * (i + 1 : ℝ) * (i + 2 : ℝ) ^ 2) ≤ (2 : ℝ) ^ (i / 2))]
  have hge_le_half : P0.real {e : ℕ → ℝ | t / 2 ≤ f e} ≤ 1 / 2 := calc
    P0.real {e : ℕ → ℝ | t / 2 ≤ f e} ≤ (∫ e : ℕ → ℝ, f e ∂P0) / (t / 2) := hmeas_ge
    _ = (∑ j ∈ S2, (galganovIlienkoRate j)⁻¹) / (t / 2) := by rw [hf_integral_eq]
    _ ≤ ((i + 1 : ℝ) * ((2 : ℝ)⁻¹) ^ (i / 2)) / (t / 2) :=
        div_le_div_of_nonneg_right hS2_sum_le ht_pos.le
    _ ≤ 1 / 2 := hbound_half
  have hmeas_lt : MeasurableSet {e : ℕ → ℝ | f e ≤ t / 2} :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul (measurable_pi_apply j)) measurable_const
  have hsub_compl : ({e : ℕ → ℝ | f e ≤ t / 2} : Set (ℕ → ℝ))ᶜ ⊆ {e : ℕ → ℝ | t / 2 ≤ f e} :=
    fun _ he ↦ (not_le.mp (by simpa using he)).le
  have hcompl_eq : P0.real {e : ℕ → ℝ | f e ≤ t / 2}ᶜ = 1 - P0.real {e : ℕ → ℝ | f e ≤ t / 2} := by
    rw [measureReal_compl hmeas_lt]; simp [measureReal_def]
  have hcompl_le : 1 - P0.real {e : ℕ → ℝ | f e ≤ t / 2} ≤ 1 / 2 := by
    rw [← hcompl_eq]; exact (measureReal_mono hsub_compl).trans hge_le_half
  linarith

private lemma indep_finset_weighted_sum (P0 : Measure (ℕ → ℝ))
    (hP0 : iIndepFun (fun (j : ℕ) (e : ℕ → ℝ) ↦ e j) P0)
    (w : ℕ → ℝ) {S1 S2 : Finset ℕ} (hdisj : Disjoint S1 S2) :
    IndepFun (fun e : ℕ → ℝ ↦ ∑ j ∈ S1, w j * e j)
      (fun e : ℕ → ℝ ↦ ∑ j ∈ S2, w j * e j) P0 := by
  have hind_s : IndepFun (fun (e : ℕ → ℝ) (j : S1) ↦ e j.1)
      (fun (e : ℕ → ℝ) (j : S2) ↦ e j.1) P0 :=
    hP0.indepFun_finset S1 S2 hdisj fun j ↦ measurable_pi_apply j
  let g1 : (S1 → ℝ) → ℝ := fun y ↦ ∑ j : S1, w j.1 * y j
  let g2 : (S2 → ℝ) → ℝ := fun y ↦ ∑ j : S2, w j.1 * y j
  have hg1 : Measurable g1 := Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)
  have hg2 : Measurable g2 := Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)
  have hind_g : IndepFun (fun e : ℕ → ℝ ↦ g1 fun j : S1 ↦ e j.1)
      (fun e : ℕ → ℝ ↦ g2 fun j : S2 ↦ e j.1) P0 := hind_s.comp hg1 hg2
  have h1 : (fun e : ℕ → ℝ ↦ g1 fun j : S1 ↦ e j.1) = fun e ↦ ∑ j ∈ S1, w j * e j :=
    funext fun e ↦ Finset.sum_coe_sort S1 fun j ↦ w j * e j
  have h2 : (fun e : ℕ → ℝ ↦ g2 fun j : S2 ↦ e j.1) = fun e ↦ ∑ j ∈ S2, w j * e j :=
    funext fun e ↦ Finset.sum_coe_sort S2 fun j ↦ w j * e j
  rwa [h1, h2] at hind_g

private lemma pureBirthLaw_Iic_gt_lower_bound {i : ℕ} (hi : 256 ≤ i) :
    let t : ℝ≥0 := ((i + 2 : ℝ≥0) ^ 2)⁻¹
    let N := blockStart (i + 1)
    ((1 : ℝ) / 2) * Real.exp (-(t : ℝ) / 2) * ((t : ℝ) / (8 * (i : ℝ))) ^ (4 * i) ≤
      (pureBirthLaw galganovIlienkoRate).real
        {ν : Measure ℝ≥0 | (N : ℝ≥0∞) < ν (Iic t)} := by
  intro t N
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P0 := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let S1 := S1Finset i
  let S2 := Finset.range (N + 1) \ S1
  let X1 : (ℕ → ℝ) → ℝ := fun e ↦ ∑ j ∈ S1, (galganovIlienkoRate j)⁻¹ * e j
  let X2 : (ℕ → ℝ) → ℝ := fun e ↦ ∑ j ∈ S2, (galganovIlienkoRate j)⁻¹ * e j
  have hind_g : IndepFun X1 X2 P0 :=
    indep_finset_weighted_sum P0 (iIndepFun_eval_infinitePi _) (fun j ↦ (galganovIlienkoRate j)⁻¹)
      disjoint_sdiff_self_right
  have hinter_real : P0.real (X1 ⁻¹' Iic ((t : ℝ) / 2) ∩ X2 ⁻¹' Iic ((t : ℝ) / 2)) =
      P0.real (X1 ⁻¹' Iic ((t : ℝ) / 2)) * P0.real (X2 ⁻¹' Iic ((t : ℝ) / 2)) := by
    rw [measureReal_def, (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_g)
      _ _ measurableSet_Iic measurableSet_Iic, ENNReal.toReal_mul, ← measureReal_def,
      ← measureReal_def]
  have ht_coe : (t : ℝ) = ((i + 2 : ℝ) ^ 2)⁻¹ := by dsimp [t]; push_cast; rfl
  have hS1_prob' : Real.exp (-(t : ℝ) / 2) * ((t : ℝ) / (8 * (i : ℝ))) ^ (4 * i) ≤
      P0.real (X1 ⁻¹' Iic ((t : ℝ) / 2)) := by
    have h1 := S1_lower_prob hi
    rw [← ht_coe] at h1
    rwa [← show -((t : ℝ) / 2) = -(t : ℝ) / 2 by ring,
      ← show ((t : ℝ) / 2) / (4 * (i : ℝ)) = (t : ℝ) / (8 * (i : ℝ)) by ring]
  have hS2_prob' : (1 : ℝ) / 2 ≤ P0.real (X2 ⁻¹' Iic ((t : ℝ) / 2)) := by
    have h2 := S2_upper_prob hi; rw [← ht_coe] at h2; exact h2
  have hprod_le : ((1 : ℝ) / 2) * Real.exp (-(t : ℝ) / 2) * ((t : ℝ) / (8 * (i : ℝ))) ^ (4 * i) ≤
      P0.real (X1 ⁻¹' Iic ((t : ℝ) / 2) ∩ X2 ⁻¹' Iic ((t : ℝ) / 2)) := by
    rw [hinter_real, mul_assoc]
    calc ((1 : ℝ) / 2) * (Real.exp (-(t : ℝ) / 2) * ((t : ℝ) / (8 * (i : ℝ))) ^ (4 * i))
        ≤ P0.real (X2 ⁻¹' Iic ((t : ℝ) / 2)) * P0.real (X1 ⁻¹' Iic ((t : ℝ) / 2)) :=
          mul_le_mul hS2_prob' hS1_prob' (by positivity) measureReal_nonneg
      _ = P0.real (X1 ⁻¹' Iic ((t : ℝ) / 2)) * P0.real (X2 ⁻¹' Iic ((t : ℝ) / 2)) := mul_comm _ _
  have hset_sub : (X1 ⁻¹' Iic ((t : ℝ) / 2) ∩ X2 ⁻¹' Iic ((t : ℝ) / 2)) ∩
      {e : ℕ → ℝ | ∀ j : ℕ, 0 < e j} ⊆
      (pureBirthScaleRoot galganovIlienkoRate) ⁻¹' {ν : Measure ℝ≥0 | (N : ℝ≥0∞) < ν (Iic t)} := by
    rintro e ⟨⟨he1, he2⟩, hepos⟩
    have hS1_sub : S1 ⊆ Finset.range (N + 1) := by
      dsimp only [S1, N, S1Finset]; exact Finset.filter_subset _ _
    have hsum_split : ∑ j ∈ Finset.range (N + 1), (galganovIlienkoRate j)⁻¹ * e j =
        X1 e + X2 e := by
      dsimp only [X1, X2, S2]; rw [add_comm (X1 e) (X2 e)]
      exact (Finset.sum_sdiff hS1_sub (f := fun j ↦ (galganovIlienkoRate j)⁻¹ * e j)).symm
    have hle_t : ∑ j ∈ Finset.range (N + 1), (galganovIlienkoRate j)⁻¹ * e j ≤ (t : ℝ) := by
      have h1 : X1 e ≤ (t : ℝ) / 2 := he1
      have h2 : X2 e ≤ (t : ℝ) / 2 := he2
      linarith [hsum_split]
    exact pureBirthScaleRoot_Iic_gt_of_sum_le galganovIlienkoRate_pos hepos hle_t
  have hmeas_ev : MeasurableSet {ν : Measure ℝ≥0 | (N : ℝ≥0∞) < ν (Iic t)} :=
    measurableSet_lt measurable_const (Measure.measurable_coe measurableSet_Iic)
  have hpush_eq : (pureBirthLaw galganovIlienkoRate).real
      {ν : Measure ℝ≥0 | (N : ℝ≥0∞) < ν (Iic t)} =
      P0.real ((pureBirthScaleRoot galganovIlienkoRate) ⁻¹'
        {ν : Measure ℝ≥0 | (N : ℝ≥0∞) < ν (Iic t)}) := by
    rw [measureReal_def, ← map_pureBirthScaleRoot galganovIlienkoRate_pos,
      Measure.map_apply (measurable_pureBirthScaleRoot galganovIlienkoRate) hmeas_ev,
      measureReal_def]
  have hinter_ae : P0 (X1 ⁻¹' Iic ((t : ℝ) / 2) ∩ X2 ⁻¹' Iic ((t : ℝ) / 2)) =
      P0 ({e : ℕ → ℝ | ∀ j : ℕ, 0 < e j} ∩
        (X1 ⁻¹' Iic ((t : ℝ) / 2) ∩ X2 ⁻¹' Iic ((t : ℝ) / 2))) :=
    (Measure.measure_inter_eq_of_ae ae_pos_infinitePi_expMeasure_one_root).symm
  rw [hpush_eq]; refine hprod_le.trans ?_
  rw [measureReal_def, hinter_ae, Set.inter_comm, ← measureReal_def]
  exact measureReal_mono hset_sub

/-! ### 3. Main Explosion Theorem for the Galganov–Ilienko Process -/

/-- **Galganov–Ilienko explosion theorem**: the pure-birth Crump–Mode–Jagers process with rate
sequence `galganovIlienkoRate` is explosive (`IsExplosiveCMJ`). -/
theorem isExplosiveCMJ_pureBirthLaw_galganovIlienkoRate :
    IsExplosiveCMJ (pureBirthLaw galganovIlienkoRate) := by
  have _ : IsProbabilityMeasure (pureBirthLaw galganovIlienkoRate) :=
    isProbabilityMeasure_pureBirthLaw galganovIlienkoRate_pos
  let t : ℕ → ℝ≥0 := fun i ↦ ((i + 2 : ℝ≥0) ^ 2)⁻¹
  let M : ℕ → ℕ := blockStart
  have ht_summable : Summable fun i : ℕ ↦ (t i : ℝ) :=
    ((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr
      fun i ↦ by dsimp [t]; push_cast; rw [one_div]
  refine isExplosiveCMJ_of_tendsto_div_mul
    (ae_occurrenceTime_pureBirthLaw_lt_top galganovIlienkoRate_pos) ht_summable (M := M) ?_
  refine tendsto_atTop_mono' atTop (f₁ := fun i : ℕ ↦ (1 / (2 * Real.exp 1)) * (2 : ℝ) ^ i) ?_
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
      (show (0 : ℝ) < 1 / (2 * Real.exp 1) by positivity))
  rw [EventuallyLE, eventually_atTop]
  refine ⟨256, fun i hi ↦ ?_⟩
  have hprob := pureBirthLaw_Iic_gt_lower_bound hi
  dsimp only at hprob
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have hM_real : (2 : ℝ) ^ (2 * i ^ 2) ≤ (M i : ℝ) := by
    exact_mod_cast (by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ i)
      calc 2 ^ (2 * (m + 1) ^ 2) = dBlock m := (dBlock_eq_two_pow m).symm
        _ ≤ blockStart (m + 1) := dBlock_le_blockStart_succ m : 2 ^ (2 * i ^ 2) ≤ M i)
  have hexp_ge : Real.exp (-1) ≤ Real.exp (-(t i : ℝ) / 2) := by
    refine Real.exp_le_exp_of_le ?_
    have ht_le1 : (t i : ℝ) ≤ 1 := by
      dsimp [t]; push_cast
      exact inv_le_one_of_one_le₀ (by nlinarith : (1 : ℝ) ≤ ((i : ℝ) + 2) ^ 2)
    linarith
  have hbase_le : 8 * (i + 2) ^ 3 ≤ 2 ^ (i / 4) := by
    have hk_ge : ∀ m ≥ 64, 8 * (4 * m + 5) ^ 3 ≤ 2 ^ m := fun m hm ↦ by
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have hcube : (4 * (m + 1) + 5) ^ 3 ≤ 2 * (4 * m + 5) ^ 3 := by
          have hdiff : 2 * (4 * (m : ℤ) + 5) ^ 3 - (4 * ((m : ℤ) + 1) + 5) ^ 3 =
              64 * (m : ℤ) ^ 3 + 48 * (m : ℤ) ^ 2 - 372 * (m : ℤ) - 479 := by ring
          have hpos : (0 : ℤ) ≤ 2 * (4 * (m : ℤ) + 5) ^ 3 - (4 * ((m : ℤ) + 1) + 5) ^ 3 := by
            rw [hdiff]; nlinarith
          zify; linarith [hpos]
        calc 8 * (4 * (m + 1) + 5) ^ 3 ≤ 2 * (8 * (4 * m + 5) ^ 3) := by omega
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (m + 1) := by rw [pow_succ']
    have h4 : i + 2 ≤ 4 * (i / 4) + 5 := by omega
    calc 8 * (i + 2) ^ 3 ≤ 8 * (4 * (i / 4) + 5) ^ 3 := by gcongr
      _ ≤ 2 ^ (i / 4) := hk_ge (i / 4) (by omega)
  have hbase_real : 8 * (i : ℝ) * ((i : ℝ) + 2) ^ 2 ≤ (2 : ℝ) ^ (i / 4) := by
    exact_mod_cast (by nlinarith : 8 * i * (i + 2) ^ 2 ≤ 8 * (i + 2) ^ 3).trans hbase_le
  have hti_inv : ((t i : ℝ) / (8 * (i : ℝ))) = (8 * (i : ℝ) * ((i : ℝ) + 2) ^ 2)⁻¹ := by
    dsimp [t]; push_cast; field_simp
  have hpow_lb : ((2 : ℝ) ^ ((i / 4) * (4 * i)))⁻¹ ≤ ((t i : ℝ) / (8 * (i : ℝ))) ^ (4 * i) := by
    rw [hti_inv, pow_mul, ← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hbase_real) (4 * i)
  have hexp_bound : (i / 4) * (4 * i) + 2 * i ≤ 2 * i ^ 2 := by
    have h1 : (i / 4) * (4 * i) ≤ i ^ 2 := calc
      (i / 4) * (4 * i) = ((i / 4) * 4) * i := by ring
      _ ≤ i * i := Nat.mul_le_mul_right i (Nat.div_mul_le_self i 4)
      _ = i ^ 2 := (sq i).symm
    nlinarith
  have hi_le_2i : (i : ℝ) ≤ (2 : ℝ) ^ i := by exact_mod_cast Nat.lt_two_pow_self.le
  have hratio_ge : (2 : ℝ) ^ i ≤ ((2 : ℝ) ^ (2 * i ^ 2) / (i : ℝ)) *
      ((2 : ℝ) ^ ((i / 4) * (4 * i)))⁻¹ := by
    have heq_rhs : ((2 : ℝ) ^ (2 * i ^ 2) / (i : ℝ)) * ((2 : ℝ) ^ ((i / 4) * (4 * i)))⁻¹ =
        (2 : ℝ) ^ (2 * i ^ 2) / ((i : ℝ) * (2 : ℝ) ^ ((i / 4) * (4 * i))) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    rw [heq_rhs, le_div_iff₀ (by positivity)]
    calc (2 : ℝ) ^ i * ((i : ℝ) * (2 : ℝ) ^ ((i / 4) * (4 * i)))
        ≤ (2 : ℝ) ^ i * ((2 : ℝ) ^ i * (2 : ℝ) ^ ((i / 4) * (4 * i))) := by gcongr
      _ = (2 : ℝ) ^ ((i / 4) * (4 * i) + 2 * i) := by
          rw [← pow_add, ← pow_add, show i + (i + (i / 4) * (4 * i)) = (i / 4) * (4 * i) + 2 * i
            by omega]
      _ ≤ (2 : ℝ) ^ (2 * i ^ 2) := pow_le_pow_right₀ (by norm_num) hexp_bound
  have hfull_lb := mul_le_mul_of_nonneg_left hprob (div_nonneg (Nat.cast_nonneg (M i)) hi_pos.le)
  have hstep1 := mul_le_mul_of_nonneg_left hratio_ge
    (show (0 : ℝ) ≤ 1 / (2 * Real.exp 1) by positivity)
  have h_div_part : (2 : ℝ) ^ (2 * i ^ 2) / (i : ℝ) ≤ (M i : ℝ) / (i : ℝ) :=
    div_le_div_of_nonneg_right hM_real hi_pos.le
  have hstep2 : (1 / (2 * Real.exp 1)) * (((2 : ℝ) ^ (2 * i ^ 2) / (i : ℝ)) *
        ((2 : ℝ) ^ ((i / 4) * (4 * i)))⁻¹) ≤
      ((M i : ℝ) / (i : ℝ)) *
        (((1 : ℝ) / 2) * Real.exp (-(t i : ℝ) / 2) * ((t i : ℝ) / (8 * (i : ℝ))) ^ (4 * i)) := by
    rw [show (1 / (2 * Real.exp 1)) = ((1 : ℝ) / 2) * Real.exp (-1) by
      rw [← (Real.exp_neg 1).symm]; ring]
    calc ((1 : ℝ) / 2) * Real.exp (-1) *
          (((2 : ℝ) ^ (2 * i ^ 2) / (i : ℝ)) * ((2 : ℝ) ^ ((i / 4) * (4 * i)))⁻¹)
        ≤ ((1 : ℝ) / 2) * Real.exp (-1) *
            (((2 : ℝ) ^ (2 * i ^ 2) / (i : ℝ)) * ((t i : ℝ) / (8 * (i : ℝ))) ^ (4 * i)) := by gcongr
      _ ≤ ((1 : ℝ) / 2) * Real.exp (-(t i : ℝ) / 2) *
            (((2 : ℝ) ^ (2 * i ^ 2) / (i : ℝ)) * ((t i : ℝ) / (8 * (i : ℝ))) ^ (4 * i)) := by gcongr
      _ ≤ ((1 : ℝ) / 2) * Real.exp (-(t i : ℝ) / 2) *
            (((M i : ℝ) / (i : ℝ)) * ((t i : ℝ) / (8 * (i : ℝ))) ^ (4 * i)) := by gcongr
      _ = ((M i : ℝ) / (i : ℝ)) *
            (((1 : ℝ) / 2) * Real.exp (-(t i : ℝ) / 2) *
              ((t i : ℝ) / (8 * (i : ℝ))) ^ (4 * i)) := by ring
  exact (hstep1.trans hstep2).trans hfull_lb

end Papers.arxiv_2604_15007

