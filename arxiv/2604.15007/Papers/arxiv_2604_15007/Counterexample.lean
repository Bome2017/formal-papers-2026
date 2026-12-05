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

public import Papers.arxiv_2604_15007.PersistentHub
public import Papers.arxiv_2604_15007.GalganovIlienko
public import PaperLib.Probability.BranchingProcess.CrumpModeJagers.Chronological

import PaperLib.Probability.BranchingProcess.CrumpModeJagers.Explosion
import PaperLib.Probability.BranchingProcess.CrumpModeJagers.Poissonization
import Mathlib.Analysis.PSeries

/-!
# Counter-Example to Persistent Hubs under Square-Reciprocal Summability (`arXiv:2604.15007`)

Defines Iyer's modified Galganov–Ilienko attachment function `counterexampleRate`, verifies
positivity (`counterexampleRate_pos`), divergence of reciprocals
(`not_summable_inv_counterexampleRate`), convergence and exact block decomposition of squared
reciprocals (`summable_inv_sq_counterexampleRate`, `tsum_inv_sq_counterexampleRate`), proves CMJ
rate monotonicity for explosion (`isExplosiveCMJ_pureBirthLaw_mono`), deduces explosion for
`pureBirthLaw counterexampleRate` (`isExplosiveCMJ_pureBirthLaw_counterexampleRate`), and proves
the main theorem (`counterexample_no_persistent_hub`) matching Theorem `\label{thm:counter-example}`
of `main.tex` alongside the CMJ branching corollary
(`ae_not_hasPersistentHub_cmjChronParent_counterexampleRate`).

## Main declarations

- `Papers.arxiv_2604_15007.counterexampleRate`
- `Papers.arxiv_2604_15007.not_summable_inv_counterexampleRate`
- `Papers.arxiv_2604_15007.summable_inv_sq_counterexampleRate`
- `Papers.arxiv_2604_15007.tsum_inv_sq_counterexampleRate`
- `Papers.arxiv_2604_15007.tsum_inv_sq_counterexampleRate_lt_printed`
- `Papers.arxiv_2604_15007.isExplosiveCMJ_pureBirthLaw_mono`
- `Papers.arxiv_2604_15007.isExplosiveCMJ_pureBirthLaw_counterexampleRate`
- `Papers.arxiv_2604_15007.ae_not_hasPersistentHub_counterexampleRate`
- `Papers.arxiv_2604_15007.counterexample_no_persistent_hub`
- `Papers.arxiv_2604_15007.ae_not_hasPersistentHub_cmjChronParent_counterexampleRate`

## Source correspondence

- `main.tex`, Section 1, Theorem `\label{thm:counter-example}`
  and Remark on CMJ branching processes (p. 2), and Section 2, Proof of Theorem
  `\label{thm:counter-example}`, second paragraph.

## Formalization Notes

- In `main.tex` (Proof of Theorem `\label{thm:counter-example}`,
  line 161), the printed display equates `\sum_{j=0}^\infty 1/f(j)^2` with
  `\sum_{k=1}^\infty 1/k^2 + \sum_{k=1}^\infty 4^{k^2}/2^{2^{k^3}}`. Because the `d_k = 4^{k^2}`
  interior terms equal `\alpha_k = 2^{2^{k^3}}`, their squared reciprocals are
  `4^{k^2}/(2^{2^{k^3}})^2`, making the true sum (`tsum_inv_sq_counterexampleRate`) strictly
  smaller than the printed right-hand side (`tsum_inv_sq_counterexampleRate_lt_printed`). Both
  series converge.
-/

public section
noncomputable section

open Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_15007

/-! ### 1. Iyer's Modified Galganov–Ilienko Attachment Function -/

/-- Iyer's modified Galganov–Ilienko attachment rate sequence: block `m` (`k = m + 1`) begins
with `(m : ℝ) + 1` at `blockStart m` followed by `dBlock m = 4^{(m+1)^2}` copies of
`(alphaBlock m : ℝ) = 2^{2^{(m+1)^3}}`. -/
def counterexampleRate (n : ℕ) : ℝ :=
  blockSeq (fun m ↦ (m : ℝ) + 1) n

/-- Definitional unfolding of `counterexampleRate`. -/
theorem counterexampleRate_def (n : ℕ) :
    counterexampleRate n = blockSeq (fun m ↦ (m : ℝ) + 1) n := by
  rfl

/-- Evaluating `counterexampleRate` at block start `blockStart m` returns `(m : ℝ) + 1`. -/
@[simp] theorem counterexampleRate_blockStart (m : ℕ) :
    counterexampleRate (blockStart m) = (m : ℝ) + 1 := by
  rw [counterexampleRate_def, blockSeq_blockStart]

/-- On interior positions `blockStart m < n < blockStart (m + 1)`, `counterexampleRate n` equals
`(alphaBlock m : ℝ)`. -/
theorem counterexampleRate_of_lt {m n : ℕ} (h1 : blockStart m < n)
    (h2 : n < blockStart (m + 1)) : counterexampleRate n = (alphaBlock m : ℝ) := by
  rw [counterexampleRate_def, blockSeq_of_lt _ h1 h2]

/-- Initial values of `counterexampleRate`: `counterexampleRate 0 = 1` and
`counterexampleRate 1 = 4`. -/
theorem counterexampleRate_zero_one :
    counterexampleRate 0 = 1 ∧ counterexampleRate 1 = 4 := by
  have h0 : blockStart 0 = 0 := blockStart_zero
  have h1 : blockStart 1 = 5 := by
    rw [blockStart_succ, blockStart_zero, dBlock_def]; norm_num
  refine ⟨?_, ?_⟩
  · simpa [h0] using counterexampleRate_blockStart 0
  · have hlt1 : blockStart 0 < 1 := by omega
    have hlt2 : 1 < blockStart 1 := by omega
    rw [counterexampleRate_of_lt hlt1 hlt2, alphaBlock_def]
    norm_num

/-- Pointwise dominance: `galganovIlienkoRate n ≤ counterexampleRate n` for all `n : ℕ`. -/
theorem galganovIlienkoRate_le_counterexampleRate (n : ℕ) :
    galganovIlienkoRate n ≤ counterexampleRate n := by
  rw [galganovIlienkoRate_def, counterexampleRate_def, blockSeq_def, blockSeq_def]
  split_ifs
  · linarith
  · exact le_rfl

/-- Lower bound `1 ≤ counterexampleRate n` for all `n : ℕ`. -/
theorem one_le_counterexampleRate (n : ℕ) : 1 ≤ counterexampleRate n :=
  (one_le_galganovIlienkoRate n).trans (galganovIlienkoRate_le_counterexampleRate n)

/-- Strict positivity `0 < counterexampleRate n` for all `n : ℕ`. -/
theorem counterexampleRate_pos (n : ℕ) : 0 < counterexampleRate n :=
  zero_lt_one.trans_le (one_le_counterexampleRate n)

/-! ### 2. Reciprocal Divergence and Square-Reciprocal Convergence -/

/-- Divergence of the reciprocal series: `¬ Summable fun j : ℕ ↦ (counterexampleRate j)⁻¹`. -/
theorem not_summable_inv_counterexampleRate :
    ¬ Summable fun j : ℕ ↦ (counterexampleRate j)⁻¹ := by
  intro hsum
  have hsub : Summable fun m : ℕ ↦ (counterexampleRate (blockStart m))⁻¹ :=
    hsum.comp_injective blockStart_strictMono.injective
  have hshift : Summable fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ :=
    hsub.congr fun m ↦ by rw [counterexampleRate_blockStart]
  have hharm : Summable fun m : ℕ ↦ 1 / (m : ℝ) := by
    rw [← summable_nat_add_iff 1]
    exact hshift.congr fun m ↦ by push_cast; rw [one_div]
  exact Real.not_summable_one_div_natCast hharm

/-- Divergence of `1 / counterexampleRate j`. -/
theorem not_summable_one_div_counterexampleRate :
    ¬ Summable fun j : ℕ ↦ 1 / counterexampleRate j := by
  simpa only [one_div] using not_summable_inv_counterexampleRate

private lemma two_mul_sq_add_le_two_pow_cube (m : ℕ) :
    2 * (m + 1) ^ 2 + m ≤ 2 ^ ((m + 1) ^ 3) := by
  rcases m with _ | m
  · norm_num
  · have hk : ∀ n ≥ 1, 2 * (n + 1) ^ 2 + n ≤ 2 ^ ((n + 1) ^ 3) := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have hstep1 : 2 * (n + 2) ^ 2 + (n + 1) ≤ 4 * (2 * (n + 1) ^ 2 + n) := by nlinarith
        have hexp : (n + 1) ^ 3 + 2 ≤ (n + 2) ^ 3 := by nlinarith
        calc 2 * (n + 2) ^ 2 + (n + 1)
            ≤ 4 * (2 * (n + 1) ^ 2 + n) := hstep1
          _ ≤ 2 ^ ((n + 1) ^ 3) * 2 ^ 2 := by linarith [Nat.mul_le_mul_left 4 ih]
          _ = 2 ^ ((n + 1) ^ 3 + 2) := (pow_add _ _ _).symm
          _ ≤ 2 ^ ((n + 2) ^ 3) := Nat.pow_le_pow_right (by norm_num) hexp
    exact hk (m + 1) (by omega)

private lemma dBlock_div_alphaBlock_le_half_pow (m : ℕ) :
    (dBlock m : ℝ) / (alphaBlock m : ℝ) ≤ ((2 : ℝ)⁻¹) ^ m := by
  have hnat : dBlock m * 2 ^ m ≤ alphaBlock m := by
    rw [dBlock_def, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, alphaBlock_def, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (two_mul_sq_add_le_two_pow_cube m)
  have hreal : (dBlock m : ℝ) * (2 : ℝ) ^ m ≤ (alphaBlock m : ℝ) := by exact_mod_cast hnat
  rw [inv_pow]
  refine (div_le_iff₀ (by exact_mod_cast alphaBlock_pos m)).mpr ?_
  rwa [inv_mul_eq_div, le_div_iff₀ (by positivity)]

private lemma summable_dBlock_div_alphaBlock :
    Summable fun m : ℕ ↦ (dBlock m : ℝ) / (alphaBlock m : ℝ) := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) dBlock_div_alphaBlock_le_half_pow ?_
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma summable_dBlock_div_alphaBlock_sq :
    Summable fun m : ℕ ↦ (dBlock m : ℝ) / (alphaBlock m : ℝ) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    summable_dBlock_div_alphaBlock
  have ha1 : (1 : ℝ) ≤ (alphaBlock m : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (alphaBlock_pos m)
  have ha_pos : (0 : ℝ) < (alphaBlock m : ℝ) := by exact_mod_cast alphaBlock_pos m
  rw [sq]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha_pos
    (le_mul_of_one_le_right ha_pos.le ha1)

private lemma summable_one_div_succ_sq :
    Summable fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2 := by
  refine ((summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr one_lt_two)).congr fun m ↦ ?_
  push_cast; rfl

private lemma sum_Ico_counterexampleRate_block (m : ℕ) :
    ∑ j ∈ Finset.Ico (blockStart m) (blockStart (m + 1)), 1 / (counterexampleRate j) ^ 2 =
      1 / ((m : ℝ) + 1) ^ 2 + (dBlock m : ℝ) / (alphaBlock m : ℝ) ^ 2 := by
  have hlt : blockStart m < blockStart (m + 1) := blockStart_strictMono (Nat.lt_succ_self m)
  rw [Finset.sum_eq_sum_Ico_succ_bot hlt, counterexampleRate_blockStart]
  have hterm : ∀ j ∈ Finset.Ico (blockStart m + 1) (blockStart (m + 1)),
      1 / (counterexampleRate j) ^ 2 = 1 / (alphaBlock m : ℝ) ^ 2 := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
    rw [counterexampleRate_of_lt (Nat.lt_of_succ_le h1) h2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico, blockStart_succ,
    show blockStart m + (1 + dBlock m) - (blockStart m + 1) = dBlock m by omega,
    nsmul_eq_mul, mul_one_div]

private lemma sum_range_blockStart_inv_sq (M : ℕ) :
    ∑ j ∈ Finset.range (blockStart M), 1 / (counterexampleRate j) ^ 2 =
      ∑ m ∈ Finset.range M,
        (1 / ((m : ℝ) + 1) ^ 2 + (dBlock m : ℝ) / (alphaBlock m : ℝ) ^ 2) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hle : blockStart M ≤ blockStart (M + 1) :=
      (blockStart_strictMono (Nat.lt_succ_self M)).le
    rw [← Finset.sum_range_add_sum_Ico _ hle, ih, sum_Ico_counterexampleRate_block,
      Finset.sum_range_succ]

/-- Summability of squared reciprocals: `∑_{j=0}^∞ 1 / f(j)^2 < ∞`. -/
theorem summable_inv_sq_counterexampleRate :
    Summable fun j : ℕ ↦ 1 / (counterexampleRate j) ^ 2 := by
  let S : ℝ :=
    ∑' m : ℕ, (1 / ((m : ℝ) + 1) ^ 2 + (dBlock m : ℝ) / (alphaBlock m : ℝ) ^ 2)
  have hS_sum : Summable fun m : ℕ ↦
      1 / ((m : ℝ) + 1) ^ 2 + (dBlock m : ℝ) / (alphaBlock m : ℝ) ^ 2 :=
    summable_one_div_succ_sq.add summable_dBlock_div_alphaBlock_sq
  refine summable_of_sum_range_le (c := S) (fun j ↦ by positivity) fun n ↦ ?_
  have hmono : ∑ j ∈ Finset.range n, 1 / (counterexampleRate j) ^ 2 ≤
      ∑ j ∈ Finset.range (blockStart n), 1 / (counterexampleRate j) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (self_le_blockStart n))
      fun _ _ _ ↦ by positivity
  rw [sum_range_blockStart_inv_sq] at hmono
  exact hmono.trans (hS_sum.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity)

/-- Summability of `(counterexampleRate j ^ 2)⁻¹`. -/
theorem summable_sq_inv_counterexampleRate :
    Summable fun j : ℕ ↦ ((counterexampleRate j) ^ 2)⁻¹ := by
  simpa only [one_div] using summable_inv_sq_counterexampleRate

/-- Extended-nonnegative finiteness `∑' j, ENNReal.ofReal (1 / f(j)^2) < ∞`. -/
theorem tsum_ennreal_inv_sq_counterexampleRate_lt_top :
    (∑' j : ℕ, ENNReal.ofReal (1 / (counterexampleRate j) ^ 2)) < ∞ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) summable_inv_sq_counterexampleRate]
  exact ENNReal.ofReal_lt_top

/-- Exact block decomposition of `∑' j, 1 / (counterexampleRate j)^2`. -/
theorem tsum_inv_sq_counterexampleRate :
    (∑' j : ℕ, 1 / (counterexampleRate j) ^ 2) =
      (∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 2) +
        ∑' m : ℕ, (dBlock m : ℝ) / (alphaBlock m : ℝ) ^ 2 := by
  have hS_sum : Summable fun m : ℕ ↦
      1 / ((m : ℝ) + 1) ^ 2 + (dBlock m : ℝ) / (alphaBlock m : ℝ) ^ 2 :=
    summable_one_div_succ_sq.add summable_dBlock_div_alphaBlock_sq
  have ht_block : Tendsto blockStart atTop atTop :=
    tendsto_atTop_mono self_le_blockStart tendsto_id
  have ht1 : Tendsto (fun M ↦ ∑ j ∈ Finset.range (blockStart M), 1 / (counterexampleRate j) ^ 2)
      atTop (𝓝 (∑' j : ℕ, 1 / (counterexampleRate j) ^ 2)) :=
    summable_inv_sq_counterexampleRate.hasSum.tendsto_sum_nat.comp ht_block
  have ht2 : Tendsto (fun M ↦ ∑ m ∈ Finset.range M,
      (1 / ((m : ℝ) + 1) ^ 2 + (dBlock m : ℝ) / (alphaBlock m : ℝ) ^ 2))
      atTop (𝓝 (∑' m : ℕ,
        (1 / ((m : ℝ) + 1) ^ 2 + (dBlock m : ℝ) / (alphaBlock m : ℝ) ^ 2))) :=
    hS_sum.hasSum.tendsto_sum_nat
  have ht1' : Tendsto (fun M ↦ ∑ m ∈ Finset.range M,
      (1 / ((m : ℝ) + 1) ^ 2 + (dBlock m : ℝ) / (alphaBlock m : ℝ) ^ 2))
      atTop (𝓝 (∑' j : ℕ, 1 / (counterexampleRate j) ^ 2)) :=
    ht1.congr fun M ↦ sum_range_blockStart_inv_sq M
  rw [tendsto_nhds_unique ht1' ht2]
  exact summable_one_div_succ_sq.tsum_add summable_dBlock_div_alphaBlock_sq

/-- Strict comparison with the un-squared second sum printed in
`main.tex` (line 161), establishing that the literal equality
there is a strict inequality (`<`). -/
theorem tsum_inv_sq_counterexampleRate_lt_printed :
    (∑' j : ℕ, 1 / (counterexampleRate j) ^ 2) <
      (∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 2) +
        ∑' m : ℕ, (dBlock m : ℝ) / (alphaBlock m : ℝ) := by
  rw [tsum_inv_sq_counterexampleRate]
  gcongr
  refine summable_dBlock_div_alphaBlock_sq.tsum_lt_tsum (fun m ↦ ?_) ?_
    summable_dBlock_div_alphaBlock (i := 0)
  · have ha1 : (1 : ℝ) ≤ (alphaBlock m : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (alphaBlock_pos m)
    have ha_pos : (0 : ℝ) < (alphaBlock m : ℝ) := by exact_mod_cast alphaBlock_pos m
    rw [sq]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) ha_pos
      (le_mul_of_one_le_right ha_pos.le ha1)
  · have hd0 : (0 : ℝ) < (dBlock 0 : ℝ) := by exact_mod_cast dBlock_pos 0
    have ha0 : (alphaBlock 0 : ℝ) = 4 := by rw [alphaBlock_def]; norm_num
    rw [ha0]
    linarith

/-! ### 3. Pure-Birth Coupling Monotonicity and Main Counter-Example Theorems -/

/-- **Pure-birth CMJ rate monotonicity for explosion**: if `0 < r k ≤ r' k` for all `k : ℕ` and
`pureBirthLaw r` is CMJ-explosive, then `pureBirthLaw r'` is also CMJ-explosive. -/
theorem isExplosiveCMJ_pureBirthLaw_mono {r r' : ℕ → ℝ}
    (hr : ∀ k, 0 < r k) (hle : ∀ k, r k ≤ r' k)
    (hexp : IsExplosiveCMJ (pureBirthLaw r)) :
    IsExplosiveCMJ (pureBirthLaw r') := by
  have hr' : ∀ k, 0 < r' k := fun k ↦ (hr k).trans_le (hle k)
  have _ : IsProbabilityMeasure (pureBirthLaw r) := isProbabilityMeasure_pureBirthLaw hr
  have _ : IsProbabilityMeasure (pureBirthLaw r') := isProbabilityMeasure_pureBirthLaw hr'
  by_contra hnot'
  have hnon' : IsNonExplosiveCMJ (pureBirthLaw r') :=
    (isNonExplosiveCMJ_iff_not_isExplosiveCMJ (ae_occurrenceTime_pureBirthLaw_lt_top hr')).mpr hnot'
  have hnon : IsNonExplosiveCMJ (pureBirthLaw r) :=
    isNonExplosiveCMJ_pureBirthLaw_of_le hr hle hnon'
  exact not_isExplosiveCMJ_of_isNonExplosiveCMJ hnon hexp

/-- Explosion of the pure-birth CMJ process associated with `counterexampleRate`. -/
theorem isExplosiveCMJ_pureBirthLaw_counterexampleRate :
    IsExplosiveCMJ (pureBirthLaw counterexampleRate) :=
  isExplosiveCMJ_pureBirthLaw_mono galganovIlienkoRate_pos
    galganovIlienkoRate_le_counterexampleRate isExplosiveCMJ_pureBirthLaw_galganovIlienkoRate

/-- Almost surely under `preferentialAttachmentLaw counterexampleRate`, the generalised
preferential attachment tree has no persistent hub. -/
theorem ae_not_hasPersistentHub_counterexampleRate :
    ∀ᵐ ρ ∂preferentialAttachmentLaw counterexampleRate, ¬ HasPersistentHub ρ :=
  ae_not_hasPersistentHub_of_not_summable_inv_of_isExplosiveCMJ
    counterexampleRate_pos not_summable_inv_counterexampleRate
    isExplosiveCMJ_pureBirthLaw_counterexampleRate

/-- Null-probability form: the event `{ρ | HasPersistentHub ρ}` has probability `0` under
`preferentialAttachmentLaw counterexampleRate`. -/
theorem preferentialAttachmentLaw_counterexampleRate_hasPersistentHub_eq_zero :
    preferentialAttachmentLaw counterexampleRate {ρ : RecursiveParentSeq | HasPersistentHub ρ} =
      0 := by
  simpa only [not_not] using ae_iff.mp ae_not_hasPersistentHub_counterexampleRate

/-- **Main counter-example** (`arXiv:2604.15007`, Theorem `\label{thm:counter-example}`): there
exists a positive attachment function `f : ℕ → ℝ` with `∑_{j=0}^∞ 1 / f(j)^2 < ∞` such that
almost surely the associated generalised preferential attachment tree sequence has no persistent
hub. -/
theorem counterexample_no_persistent_hub :
    ∃ f : ℕ → ℝ, (∀ j : ℕ, 0 < f j) ∧ (Summable fun j : ℕ ↦ 1 / (f j) ^ 2) ∧
      ∀ᵐ ρ ∂preferentialAttachmentLaw f, ¬ HasPersistentHub ρ :=
  ⟨counterexampleRate, counterexampleRate_pos, summable_inv_sq_counterexampleRate,
    ae_not_hasPersistentHub_counterexampleRate⟩

/-- **CMJ branching counter-example** (`arXiv:2604.15007`, Section 1, p. 2 remark): under
`cmjLaw (pureBirthLaw counterexampleRate)`, the embedded chronological recursive tree
`cmjChronParent ω` almost surely has no persistent hub while the CMJ process is explosive. -/
theorem ae_not_hasPersistentHub_cmjChronParent_counterexampleRate :
    IsExplosiveCMJ (pureBirthLaw counterexampleRate) ∧
      ∀ᵐ ω ∂cmjLaw (pureBirthLaw counterexampleRate), ¬ HasPersistentHub (cmjChronParent ω) := by
  refine ⟨isExplosiveCMJ_pureBirthLaw_counterexampleRate, ?_⟩
  have hae := ae_not_hasPersistentHub_counterexampleRate
  have hmeas : MeasurableSet {ρ : RecursiveParentSeq | ¬ HasPersistentHub ρ} :=
    measurableSet_hasPersistentHub.compl
  rw [← map_cmjChronParent_pureBirthLaw counterexampleRate_pos] at hae
  exact (ae_map_iff measurable_cmjChronParent.aemeasurable hmeas).mp hae

end Papers.arxiv_2604_15007
