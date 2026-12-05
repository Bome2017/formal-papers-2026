module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily H. Dickey, Noah A. Rosenberg,
   "Maximally probable tree topologies with $r$-furcation", arXiv:2602.07426,
   https://arxiv.org/abs/2602.07426. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2602_07426.Trees
public import Papers.arxiv_2602_07426.LabeledHistories
public import Papers.arxiv_2602_07426.Majorization
public import Papers.arxiv_2602_07426.MergeOperator
public import Papers.arxiv_2602_07426.Huffman
public import Papers.arxiv_2602_07426.HuMajorization
public import Papers.arxiv_2602_07426.Simultaneity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximally Probable $r$-Furcating Tree Topologies (Theorems 1 and 19)

This module formalizes the main theorems of Emily H. Dickey and Noah A. Rosenberg,
*"Maximally probable tree topologies with $r$-furcation"* (`arXiv:2602.07426`), in Lean with
standard axioms:

- **Theorem 19** (`\label{thm:r_furcating_max_shape}`, Section 6): for every `r ≥ 2` and
  `w ≥ 1`, `hTreeShape r (w * (r - 1) + 1)` is the unique $r$-furcating unlabeled topology on
  `n = w * (r - 1) + 1` leaves maximizing the number of labeled histories (`N(U)`), satisfying the
  recursive decomposition `(s - 1) U_{r^{p-1}}* ⊕ U_{r^{p-1} + b}* ⊕ (r - s) U_{r^p}*` with
  `p = ⌊log_r n⌋`, `s = ⌈(r^{p+1} - n) / (r^p - r^{p-1})⌉`, and `b = n - (s r^{p-1} + (r - s) r^p)`.
- **Floor formula erratum** (`thm19_floor_formula_counterexample`, `floor_decomp_lt_s_of_b_pos`):
  formal verification that using `⌊·⌋` instead of `⌈·⌉` produces `s_floor = s - 1` and a negative
  remainder `b_floor < 0` whenever `b > 0` (e.g., `r = 2, n = 5`).
- **Theorem 1** (`\label{thm: hammersley}`, Sections 3 and 6): specialization of Theorem 19 to
  `r = 2` yields the Harding–Hammersley–Grimmett characterization
  `U_n* = U_t* ⊕ U_{n - t}*` with `t = 2^{⌊log_2((n-1)/3)⌋ + 1}` for all `n ≥ 3`, along with
  the `n = 1, 2` base cases and `n = 3..16` values.
- **Section 7 bridge** (`simultaneity_part2_implies_part1`): unconditional proof that Conjecture
  20(ii) implies Conjecture 20(i) for all `r ≥ 2` and `w ≥ 1`.

## Main declarations

- `IsMaxProbableUnlabeled`, `hTreeShape_maximizes_numLabeledHistories`,
  `hTreeShape_maximizes_labeledTopology`.
- `floor_log_div_log_eq_natLog`, `ceil_decomp_s_eq`, `thm_r_furcating_max_shape`.
- `floor_decomp_lt_s_of_b_pos`, `thm19_floor_formula_counterexample`.
- `hammersleySplit`, `thm_hammersley`, `thm_hammersley_labeled`, `hammersley_base_cases`,
  `hammersleySplit_values_3_to_16`.
- `simultaneity_part2_implies_part1`, `table1_printed_totals_erratum`,
  `witness_hTreeShape_max_examples`.

## Source correspondence

- `appendix_paper.tex`:
  - Section 2 (`\label{app:def}`): `IsMaxProbableUnlabeled`.
  - Section 3 (`\label{thm: hammersley}`), Section 6 (`\label{thm:r_furcating_max_shape}`):
    `thm_r_furcating_max_shape`, `thm_hammersley`.
  - Section 7 (`\label{app:withsim}`): `simultaneity_part2_implies_part1`,
    `table1_printed_totals_erratum`.

## Formalization notes

- In Proposition 17 (`appendix_paper.tex:376`), Theorem 19 (`appendix_paper.tex:423`), and the
  remark after Lemma 12 (`appendix_paper.tex:307`), the paper writes
  `s = ⌊(r^{p+1}-n)/(r^p-r^{p-1})⌋` instead of `⌈(r^{p+1}-n)/(r^p-r^{p-1})⌉`.
  `thm19_floor_formula_counterexample` and `floor_decomp_lt_s_of_b_pos` show this discrepancy
  explicitly, and `thm_r_furcating_max_shape` formalizes the repaired ceiling formula.
- In Table 1 (`appendix_paper.tex:505-520`), the printed `Total` row for `n ∈ {19,21,23,25,27,29}`
  disagrees with the printed `z`-row column sums (`table1_printed_totals_erratum`; see also
  `table1_base_values_r3` in `Simultaneity.lean`).
-/

public section

open Finset
open scoped Nat

namespace Papers.arxiv_2602_07426

/-! ### 1. Maximally Probable Unlabeled and Labeled Topologies (Theorem 19 Core) -/

/-- An unlabeled $r$-furcating topology `U` is *maximally probable* on `n` leaves if `U` has `n`
leaves and its number of labeled histories is at least that of every $r$-furcating unlabeled
topology on `n` leaves. -/
def IsMaxProbableUnlabeled (r n : ℕ) (U : UnlabeledTopology r) : Prop :=
  U.leafCount = n ∧ ∀ T : UnlabeledTopology r, T.leafCount = n →
    T.numLabeledHistories ≤ U.numLabeledHistories

theorem isMaxProbableUnlabeled_def (r n : ℕ) (U : UnlabeledTopology r) :
    IsMaxProbableUnlabeled r n U ↔
      U.leafCount = n ∧ ∀ T : UnlabeledTopology r, T.leafCount = n →
        T.numLabeledHistories ≤ U.numLabeledHistories :=
  Iff.rfl

@[simp] theorem isMaxProbableUnlabeled_iff (r n : ℕ) (U : UnlabeledTopology r) :
    IsMaxProbableUnlabeled r n U ↔
      U.leafCount = n ∧ ∀ T : UnlabeledTopology r, T.leafCount = n →
        T.numLabeledHistories ≤ U.numLabeledHistories :=
  Iff.rfl

private theorem not_perm_of_map_cast_not_perm {l₁ l₂ : List ℕ}
    (h : ¬ (l₁.map (Nat.cast : ℕ → ℝ)).Perm (l₂.map Nat.cast)) : ¬ l₁.Perm l₂ :=
  fun hp ↦ h (hp.map Nat.cast)

/-- Uniqueness and maximality of `hTreeShape r (w * (r - 1) + 1)` for `N(U)` across all
$r$-furcating unlabeled topologies with `n = w * (r - 1) + 1` leaves (Theorem 19). -/
theorem hTreeShape_maximizes_numLabeledHistories {r w : ℕ} (hr : 2 ≤ r) :
    IsMaxProbableUnlabeled r (w * (r - 1) + 1) (hTreeShape r (w * (r - 1) + 1)) ∧
      (∀ T : UnlabeledTopology r, T.leafCount = w * (r - 1) + 1 →
        T ≠ hTreeShape r (w * (r - 1) + 1) →
        T.numLabeledHistories < (hTreeShape r (w * (r - 1) + 1)).numLabeledHistories) ∧
      (∀ T : UnlabeledTopology r, T.leafCount = w * (r - 1) + 1 →
        (T.numLabeledHistories = (hTreeShape r (w * (r - 1) + 1)).numLabeledHistories ↔
          T = hTreeShape r (w * (r - 1) + 1))) := by
  set n := w * (r - 1) + 1
  set S := hTreeShape r n
  have hS_lc : S.leafCount = n := leafCount_hTreeShape hr
  have hS_htree : IsHTree r (List.replicate n 1) S := isHTree_hTreeShape hr
  have hmaj_all : ∀ T : UnlabeledTopology r, T.leafCount = n →
      ListWeakSupermajorizedBy T.weightSeq S.weightSeq :=
    (hu_majorization_uniform hr hS_lc).mp hS_htree
  have hstrict : ∀ T : UnlabeledTopology r, T.leafCount = n → T ≠ S →
      T.numLabeledHistories < S.numLabeledHistories := by
    intro T hT_lc hTS
    have hweak : ListWeakSupermajorizedBy T.weightSeq S.weightSeq := hmaj_all T hT_lc
    have hnot_perm_ws : ¬ T.weightSeq.Perm S.weightSeq := by
      intro hp
      have hT_sorted : T.weightSeq.Pairwise (· ≤ ·) :=
        T.toUnitWeighted_weightSeq ▸ T.toUnitWeighted.weightSeq_sorted
      have hS_sorted : S.weightSeq.Pairwise (· ≤ ·) :=
        S.toUnitWeighted_weightSeq ▸ S.toUnitWeighted.weightSeq_sorted
      have hseq_eq : T.weightSeq = S.weightSeq := hp.eq_of_pairwise' hT_sorted hS_sorted
      have hT_htree : IsHTree r (List.replicate n 1) T :=
        (hu_majorization_uniform hr hT_lc).mpr fun U hU ↦ by
          rw [hseq_eq]; exact hmaj_all U hU
      exact hTS (isHTree_uniform_unique hr hT_htree hS_htree)
    let m₁ : List ℕ := T.internalLeafCounts.sort (· ≤ ·)
    let m₂ : List ℕ := S.internalLeafCounts.sort (· ≤ ·)
    have hnot_perm_m : ¬ m₁.Perm m₂ := not_perm_of_map_cast_not_perm (by
      simpa only [m₁, m₂, ← UnlabeledTopology.weightSeq_def] using hnot_perm_ws)
    have hm₁ : ∀ a ∈ m₁, 2 ≤ a := fun a ha ↦ by
      have ha' : a ∈ (m₁ : Multiset ℕ) := Multiset.mem_coe.mpr ha
      rw [Multiset.sort_eq] at ha'
      exact hr.trans (T.mem_internalLeafCounts_ge ha')
    have hm₂ : ∀ a ∈ m₂, 2 ≤ a := fun a ha ↦ by
      have ha' : a ∈ (m₂ : Multiset ℕ) := Multiset.mem_coe.mpr ha
      rw [Multiset.sort_eq] at ha'
      exact hr.trans (S.mem_internalLeafCounts_ge ha')
    have hweak_m : ListWeakSupermajorizedBy (m₁.map (· : ℕ → ℝ)) (m₂.map (· : ℕ → ℝ)) := by
      simpa only [m₁, m₂, ← UnlabeledTopology.weightSeq_def] using hweak
    have hlog_lt := sum_log_sub_one_lt_of_listWeakSupermajorizedBy hm₁ hm₂ hweak_m hnot_perm_m
    have hsum_eq : ∀ U : UnlabeledTopology r,
        ((U.internalLeafCounts.sort (· ≤ ·)).map fun a : ℕ ↦ Real.log ((a : ℝ) - 1)).sum =
          U.sumLogSubOne := fun U ↦ by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq,
        UnlabeledTopology.sumLogSubOne_def]
    have hsum_lt : S.sumLogSubOne < T.sumLogSubOne := by
      rw [← hsum_eq S, ← hsum_eq T]; exact hlog_lt
    exact (UnlabeledTopology.numLabeledHistories_lt_iff_sumLogSubOne_gt hr
      (hT_lc.trans hS_lc.symm)).mpr hsum_lt
  have hle : ∀ T : UnlabeledTopology r, T.leafCount = n →
      T.numLabeledHistories ≤ S.numLabeledHistories := fun T hT ↦ by
    rcases eq_or_ne T S with rfl | hne
    · exact le_rfl
    · exact (hstrict T hT hne).le
  refine ⟨⟨hS_lc, hle⟩, hstrict, fun T hT ↦ ⟨fun heq ↦ ?_, fun hts ↦ by rw [hts]⟩⟩
  by_contra hne
  exact (hstrict T hT hne).ne heq

/-- Labeled-topology formulation of Theorem 19: every leaf-labeled $r$-furcating topology `L`
on `n = w * (r - 1) + 1` leaves has at most as many labeled histories as any labeling of
`hTreeShape r n`, with equality if and only if `L.shape = hTreeShape r n`. -/
theorem hTreeShape_maximizes_labeledTopology {r w : ℕ} {α : Type*} (hr : 2 ≤ r)
    (L : LabeledTopology r α) (hL : L.leafCount = w * (r - 1) + 1) :
    L.numLabeledHistories ≤ (hTreeShape r (w * (r - 1) + 1)).numLabeledHistories ∧
      (∀ {β : Type*} (L₀ : LabeledTopology r β),
        L₀.shape = hTreeShape r (w * (r - 1) + 1) →
        L.numLabeledHistories ≤ L₀.numLabeledHistories) ∧
      (L.numLabeledHistories = (hTreeShape r (w * (r - 1) + 1)).numLabeledHistories ↔
        L.shape = hTreeShape r (w * (r - 1) + 1)) := by
  have hmax := hTreeShape_maximizes_numLabeledHistories (r := r) (w := w) hr
  have hL_shape : L.shape.leafCount = w * (r - 1) + 1 := by simpa using hL
  refine ⟨?_, ?_, ?_⟩
  · rw [L.numLabeledHistories_eq_shape]
    exact hmax.1.2 L.shape hL_shape
  · intro β L₀ hL₀
    rw [L.numLabeledHistories_eq_shape, L₀.numLabeledHistories_eq_shape, hL₀]
    exact hmax.1.2 L.shape hL_shape
  · rw [L.numLabeledHistories_eq_shape]
    exact hmax.2.2 L.shape hL_shape

/-! ### 2. Analytic Closed Forms for `(p, s, b)` and Full Theorem 19 -/

private theorem natLog_eq_of_pow_le_lt {r n p : ℕ} (hr : 2 ≤ r)
    (hlo : r ^ p ≤ n) (hhi : n < r ^ (p + 1)) : p = Nat.log r n := by
  have hr1 : 1 < r := by omega
  have hn0 : n ≠ 0 := by
    have : 1 ≤ r ^ p := Nat.one_le_pow p r (by omega)
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : r ^ (p + 1) ≤ r ^ Nat.log r n := Nat.pow_le_pow_right (by omega) hlt
    have hlog := Nat.pow_log_le_self r hn0
    omega
  · have hpow : r ^ (Nat.log r n + 1) ≤ r ^ p := Nat.pow_le_pow_right (by omega) hgt
    have hlog := Nat.lt_pow_succ_log_self hr1 n
    rw [Nat.add_one] at hpow
    omega

private theorem floor_log_div_log_eq_of_zpow {r : ℕ} {x : ℝ} {k : ℤ} (hr : 2 ≤ r)
    (hx : 0 < x) (hlo : (r : ℝ) ^ k ≤ x) (hhi : x < (r : ℝ) ^ (k + 1)) :
    Int.floor (Real.log x / Real.log (r : ℝ)) = k := by
  have hr1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hr0 : (0 : ℝ) < (r : ℝ) := by positivity
  have hlogr : 0 < Real.log (r : ℝ) := Real.log_pos hr1
  have hpow_lo : Real.exp ((k : ℝ) * Real.log (r : ℝ)) = (r : ℝ) ^ k := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hr0, Real.rpow_intCast]
  have hpow_hi : Real.exp (((k + 1 : ℤ) : ℝ) * Real.log (r : ℝ)) = (r : ℝ) ^ (k + 1) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hr0, Real.rpow_intCast]
  have hk_le : (k : ℝ) ≤ Real.log x / Real.log (r : ℝ) := by
    rw [le_div_iff₀ hlogr]
    exact (Real.le_log_iff_exp_le hx).mpr (hpow_lo.symm ▸ hlo)
  have hlt_k1 : Real.log x / Real.log (r : ℝ) < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hlogr]
    have h1 : Real.log x < ((k + 1 : ℤ) : ℝ) * Real.log (r : ℝ) :=
      (Real.log_lt_iff_lt_exp hx).mpr (hpow_hi.symm ▸ hhi)
    simpa [Int.cast_add, Int.cast_one] using h1
  exact Int.floor_eq_iff.mpr ⟨hk_le, hlt_k1⟩

/-- Analytic logarithm floor identity `⌊log_r n⌋ = Nat.log r n` for `r ≥ 2` and `n ≥ 1`. -/
theorem floor_log_div_log_eq_natLog {r n : ℕ} (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Int.floor (Real.log (n : ℝ) / Real.log (r : ℝ)) = (Nat.log r n : ℤ) := by
  have hr1 : 1 < r := by omega
  have hlo : (r : ℝ) ^ (Nat.log r n : ℤ) ≤ (n : ℝ) := by
    rw [zpow_natCast]
    exact_mod_cast Nat.pow_log_le_self r (by omega)
  have hhi : (n : ℝ) < (r : ℝ) ^ ((Nat.log r n : ℤ) + 1) := by
    have : n < r ^ (Nat.log r n + 1) := Nat.lt_pow_succ_log_self hr1 n
    have hnat : ((Nat.log r n + 1 : ℕ) : ℤ) = (Nat.log r n : ℤ) + 1 := by push_cast; rfl
    rw [← hnat, zpow_natCast]
    exact_mod_cast this
  exact floor_log_div_log_eq_of_zpow hr (by positivity) hlo hhi

private theorem decomp_pow_bounds {r n p s b : ℕ} (hr : 2 ≤ r) (hp : 1 ≤ p)
    (hs1 : 1 ≤ s) (hsr : s ≤ r) (hb : b < r ^ p - r ^ (p - 1))
    (hn : n = s * r ^ (p - 1) + (r - s) * r ^ p + b) :
    r ^ p ≤ n ∧ n < r ^ (p + 1) := by
  have hr1 : 1 ≤ r := by omega
  have hpp : r ^ (p - 1) ≤ r ^ p := Nat.pow_le_pow_right hr1 (by omega)
  have hmul_lo : r * r ^ (p - 1) = r ^ p := by
    conv_rhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  have hlo : r ^ p ≤ n := by
    have h1 : r * r ^ (p - 1) = s * r ^ (p - 1) + (r - s) * r ^ (p - 1) := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' hsr]
    have h2 : (r - s) * r ^ (p - 1) ≤ (r - s) * r ^ p := Nat.mul_le_mul_left _ hpp
    omega
  have hhi : n < r ^ (p + 1) := by
    have h1 : s * r ^ (p - 1) + (r - s) * r ^ p + (r ^ p - r ^ (p - 1)) =
        (s - 1) * r ^ (p - 1) + (r - s + 1) * r ^ p := by
      zify [hs1, hsr, hpp]; ring
    have h2 : (s - 1) * r ^ (p - 1) ≤ (s - 1) * r ^ p := Nat.mul_le_mul_left _ hpp
    have h3 : (s - 1) * r ^ p + (r - s + 1) * r ^ p = r ^ (p + 1) := by
      rw [← Nat.add_mul, pow_succ']; congr 1; omega
    omega
  exact ⟨hlo, hhi⟩

private theorem ratio_decomp_eq {r n p s b : ℕ} (hr : 2 ≤ r) (hp : 1 ≤ p)
    (hsr : s ≤ r) (hn : n = s * r ^ (p - 1) + (r - s) * r ^ p + b) :
    ((r : ℝ) ^ (p + 1) - (n : ℝ)) / ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1)) =
      (s : ℝ) - (b : ℝ) / ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1)) := by
  have hD_pos : (0 : ℝ) < (r : ℝ) ^ p - (r : ℝ) ^ (p - 1) := by
    have hlt : r ^ (p - 1) < r ^ p := Nat.pow_lt_pow_right (by omega) (by omega)
    have hltR : ((r ^ (p - 1) : ℕ) : ℝ) < ((r ^ p : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    push_cast at hltR; linarith
  have hnR : (n : ℝ) = (s : ℝ) * (r : ℝ) ^ (p - 1) + ((r : ℝ) - (s : ℝ)) * (r : ℝ) ^ p +
      (b : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hn
    push_cast [hsr] at h
    exact h
  have hrp1 : (r : ℝ) ^ (p + 1) = (r : ℝ) * (r : ℝ) ^ p := pow_succ' (r : ℝ) p
  have hnum : (r : ℝ) ^ (p + 1) - (n : ℝ) =
      (s : ℝ) * ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1)) - (b : ℝ) := by
    rw [hnR, hrp1]; ring
  rw [hnum, sub_div, mul_div_cancel_right₀ _ hD_pos.ne']

/-- Exact closed-form formulas for `(p, s, b)` in Lemma 12 / Proposition 17 / Theorem 19:
`p = Nat.log r n`, `s = Int.ceil ((r^{p+1} - n) / (r^p - r^{p-1}))`, and
`b = n - (s * r^{p-1} + (r - s) * r^p)`. -/
theorem ceil_decomp_s_eq {r n p s b : ℕ} (hr : 2 ≤ r) (hp : 1 ≤ p)
    (hs1 : 1 ≤ s) (hsr : s ≤ r) (hb : b < r ^ p - r ^ (p - 1))
    (hn : n = s * r ^ (p - 1) + (r - s) * r ^ p + b) :
    p = Nat.log r n ∧
      Int.ceil (((r : ℝ) ^ (p + 1) - (n : ℝ)) / ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1))) = (s : ℤ) ∧
      b = n - (s * r ^ (p - 1) + (r - s) * r ^ p) := by
  obtain ⟨hlo, hhi⟩ := decomp_pow_bounds hr hp hs1 hsr hb hn
  have hp_eq := natLog_eq_of_pow_le_lt hr hlo hhi
  have hD_pos : (0 : ℝ) < (r : ℝ) ^ p - (r : ℝ) ^ (p - 1) := by
    have hlt : r ^ (p - 1) < r ^ p := Nat.pow_lt_pow_right (by omega) (by omega)
    have hltR : ((r ^ (p - 1) : ℕ) : ℝ) < ((r ^ p : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    push_cast at hltR; linarith
  have hb_ltR : (b : ℝ) < (r : ℝ) ^ p - (r : ℝ) ^ (p - 1) := by
    have hbR : (b : ℝ) < ((r ^ p - r ^ (p - 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hb
    have hle : r ^ (p - 1) ≤ r ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    push_cast [hle] at hbR
    exact hbR
  have hfrac_ge : (0 : ℝ) ≤ (b : ℝ) / ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1)) := by positivity
  have hfrac_lt : (b : ℝ) / ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1)) < 1 :=
    (div_lt_one hD_pos).mpr hb_ltR
  have hceil : Int.ceil (((r : ℝ) ^ (p + 1) - (n : ℝ)) /
      ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1))) = (s : ℤ) := by
    rw [ratio_decomp_eq hr hp hsr hn, Int.ceil_eq_iff]
    exact ⟨by simp; linarith, by simp; linarith⟩
  exact ⟨hp_eq, hceil, by omega⟩

private theorem thm19_s_bounds {r w : ℕ} (hr : 2 ≤ r) (hw : 1 ≤ w) :
    let n := w * (r - 1) + 1
    let p := Nat.log r n
    let s := Int.toNat
      (Int.ceil (((r : ℝ) ^ (p + 1) - (n : ℝ)) / ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1))))
    1 ≤ s ∧ s ≤ r := by
  intro n p s
  have hn_ge_r : r ≤ n := by
    have : 1 * (r - 1) + 1 ≤ w * (r - 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) 1
    omega
  obtain ⟨⟨p₀, s₀, b₀⟩, ⟨hp₀, hs₀1, hs₀r, hb₀, hn₀⟩, _⟩ :=
    existsUnique_decomp_base2 hr hn_ge_r
  dsimp only at hp₀ hs₀1 hs₀r hb₀ hn₀
  obtain ⟨hp_eq, hceil_eq, _⟩ := ceil_decomp_s_eq hr hp₀ hs₀1 hs₀r hb₀ hn₀
  have hs_val : s = s₀ := by
    dsimp only [s, p]; rw [← hp_eq, hceil_eq]; exact Int.toNat_natCast s₀
  exact ⟨hs_val ▸ hs₀1, hs_val ▸ hs₀r⟩

/-- **Theorem 19** (`\label{thm:r_furcating_max_shape}`, `appendix_paper.tex:419-426`):
fix `r ≥ 2` and `w ≥ 1`, and set `n = w * (r - 1) + 1`, `p = Nat.log r n` (which equals
`⌊log_r n⌋`), `s = ⌈(r^{p+1} - n) / (r^p - r^{p-1})⌉`, and
`b = n - (s * r^{p-1} + (r - s) * r^p)`. Then `hTreeShape r n` is the unique $r$-furcating
unlabeled topology on `n` leaves maximizing `N(U)`, and satisfies
$$U_n^* = (s - 1) U_{r^{p-1}}^* \oplus U_{r^{p-1} + b}^* \oplus (r - s) U_{r^p}^*.$$ -/
theorem thm_r_furcating_max_shape {r w : ℕ} (hr : 2 ≤ r) (hw : 1 ≤ w) :
    let n := w * (r - 1) + 1
    let p := Nat.log r n
    let s := Int.toNat
      (Int.ceil (((r : ℝ) ^ (p + 1) - (n : ℝ)) / ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1))))
    let b := n - (s * r ^ (p - 1) + (r - s) * r ^ p)
    (p : ℤ) = Int.floor (Real.log (n : ℝ) / Real.log (r : ℝ)) ∧
      1 ≤ p ∧ 1 ≤ s ∧ s ≤ r ∧ b < r ^ p - r ^ (p - 1) ∧
      n = s * r ^ (p - 1) + (r - s) * r ^ p + b ∧
      IsMaxProbableUnlabeled r n (hTreeShape r n) ∧
      (∀ T : UnlabeledTopology r, T.leafCount = n → T ≠ hTreeShape r n →
        T.numLabeledHistories < (hTreeShape r n).numLabeledHistories) ∧
      hTreeShape r n = UnlabeledTopology.ofChildList
        (List.replicate (s - 1) (hTreeShape r (r ^ (p - 1))) ++
          [hTreeShape r (r ^ (p - 1) + b)] ++
          List.replicate (r - s) (hTreeShape r (r ^ p)))
        (by
          have hb := thm19_s_bounds hr hw
          dsimp only at hb
          dsimp only [s, p, n]
          simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
          omega) := by
  intro n p s b
  have hn_ge_r : r ≤ n := by
    have : 1 * (r - 1) + 1 ≤ w * (r - 1) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ hw) 1
    omega
  obtain ⟨⟨p₀, s₀, b₀⟩, ⟨hp₀, hs₀1, hs₀r, hb₀, hn₀⟩, _⟩ :=
    existsUnique_decomp_base2 hr hn_ge_r
  dsimp only at hp₀ hs₀1 hs₀r hb₀ hn₀
  obtain ⟨hp_eq, hceil_eq, hb_eq⟩ := ceil_decomp_s_eq hr hp₀ hs₀1 hs₀r hb₀ hn₀
  have hp_val : p = p₀ := hp_eq.symm
  have hs_val : s = s₀ := by
    dsimp only [s]; rw [hp_val, hceil_eq]; exact Int.toNat_natCast s₀
  have hb_val : b = b₀ := by dsimp only [b]; rw [hp_val, hs_val, ← hb_eq]
  have hp_ge : 1 ≤ p := hp_val ▸ hp₀
  have hs1 : 1 ≤ s := hs_val ▸ hs₀1
  have hsr : s ≤ r := hs_val ▸ hs₀r
  have hb_lt : b < r ^ p - r ^ (p - 1) := hp_val ▸ hb_val ▸ hb₀
  have hdecomp : n = s * r ^ (p - 1) + (r - s) * r ^ p + b := hp_val ▸ hs_val ▸ hb_val ▸ hn₀
  have hmax := hTreeShape_maximizes_numLabeledHistories (r := r) (w := w) hr
  have hrec := hTreeShape_recurrence (r := r) (w := w) (p := p) (s := s) (b := b)
    hr hw hp_ge hs1 hsr hb_lt hdecomp
  refine ⟨(floor_log_div_log_eq_natLog hr (by omega : 1 ≤ n)).symm,
    hp_ge, hs1, hsr, hb_lt, hdecomp, hmax.1, hmax.2.1, ?_⟩
  simpa only [n, hTreeShape_pow hr] using hrec

/-! ### 3. Erratum on the Printed Floor Formula for `s` -/

/-- Whenever `b > 0` in the unique decomposition `n = s r^{p-1} + (r - s) r^p + b`, the paper's
printed floor formula `⌊(r^{p+1} - n) / (r^p - r^{p-1})⌋` equals `s - 1` rather than `s`,
causing the residual term `n - (s_floor r^{p-1} + (r - s_floor) r^p)` to be strictly negative. -/
theorem floor_decomp_lt_s_of_b_pos {r n p s b : ℕ} (hr : 2 ≤ r) (hp : 1 ≤ p)
    (hsr : s ≤ r) (hb0 : 0 < b) (hb : b < r ^ p - r ^ (p - 1))
    (hn : n = s * r ^ (p - 1) + (r - s) * r ^ p + b) :
    let s_floor : ℤ :=
      Int.floor (((r : ℝ) ^ (p + 1) - (n : ℝ)) / ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1)))
    s_floor = (s : ℤ) - 1 ∧
      (n : ℤ) - (s_floor * (r : ℤ) ^ (p - 1) + ((r : ℤ) - s_floor) * (r : ℤ) ^ p) < 0 := by
  intro s_floor
  have hD_pos : (0 : ℝ) < (r : ℝ) ^ p - (r : ℝ) ^ (p - 1) := by
    have hlt : r ^ (p - 1) < r ^ p := Nat.pow_lt_pow_right (by omega) (by omega)
    have hltR : ((r ^ (p - 1) : ℕ) : ℝ) < ((r ^ p : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    push_cast at hltR; linarith
  have hb_posR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb0
  have hb_ltR : (b : ℝ) < (r : ℝ) ^ p - (r : ℝ) ^ (p - 1) := by
    have hbR : (b : ℝ) < ((r ^ p - r ^ (p - 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hb
    have hle : r ^ (p - 1) ≤ r ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    push_cast [hle] at hbR
    exact hbR
  have hfrac_pos : (0 : ℝ) < (b : ℝ) / ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1)) :=
    div_pos hb_posR hD_pos
  have hfrac_lt : (b : ℝ) / ((r : ℝ) ^ p - (r : ℝ) ^ (p - 1)) < 1 :=
    (div_lt_one hD_pos).mpr hb_ltR
  have hs_fl : s_floor = (s : ℤ) - 1 := by
    dsimp only [s_floor]
    rw [ratio_decomp_eq hr hp hsr hn, Int.floor_eq_iff]
    exact ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hnZ : (n : ℤ) = (s : ℤ) * (r : ℤ) ^ (p - 1) + ((r : ℤ) - (s : ℤ)) * (r : ℤ) ^ p +
      (b : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) hn
    push_cast [hsr] at h
    exact h
  have hb_ltZ : (b : ℤ) < (r : ℤ) ^ p - (r : ℤ) ^ (p - 1) := by
    have hle : r ^ (p - 1) ≤ r ^ p := Nat.pow_le_pow_right (by omega) (by omega)
    have hbZ := Int.ofNat_lt.mpr hb
    push_cast [hle] at hbZ
    exact hbZ
  refine ⟨hs_fl, ?_⟩
  rw [hs_fl, hnZ]
  linarith

private theorem hTreeShape_one_eq_leaf {r : ℕ} (hr : 2 ≤ r) :
    hTreeShape r 1 = UnlabeledTopology.leaf := by
  simpa using hTreeShape_pow (r := r) (m := 0) hr

private theorem binU2_eq_fullySymmetricTree : binU2 = fullySymmetricTree 2 1 := by
  rw [binU2_def, binJoin_def, UnlabeledTopology.ofChildList_def, fullySymmetricTree_succ,
    fullySymmetricTree_zero]
  congr 1; ext i; fin_cases i <;> rfl

/-- Explicit counterexample to the printed floor formula in Remark (`appendix_paper.tex:307`),
Proposition 17 (`appendix_paper.tex:376`), and Theorem 19 (`appendix_paper.tex:423`): for `r = 2`,
`w = 4`, `n = 5`, `p = 2`, the floor formula yields `s_floor = 1` and `b_floor = -1`, whereas the
repaired ceiling formula yields `s = 2, b = 1` and `U_5* = U_2* ⊕ U_3*` with `N(U_5*) = 3 > 2 =
N(U_1* ⊕ U_4*)`. -/
theorem thm19_floor_formula_counterexample :
    let n : ℕ := 5
    let p : ℕ := Nat.log 2 n
    let s_floor : ℤ :=
      Int.floor (((2 : ℝ) ^ (p + 1) - (n : ℝ)) / ((2 : ℝ) ^ p - (2 : ℝ) ^ (p - 1)))
    let s_ceil : ℕ := Int.toNat
      (Int.ceil (((2 : ℝ) ^ (p + 1) - (n : ℝ)) / ((2 : ℝ) ^ p - (2 : ℝ) ^ (p - 1))))
    p = 2 ∧
      s_floor = 1 ∧
      (n : ℤ) - (s_floor * (2 : ℤ) ^ (p - 1) + ((2 : ℤ) - s_floor) * (2 : ℤ) ^ p) = -1 ∧
      s_ceil = 2 ∧
      n - (s_ceil * 2 ^ (p - 1) + (2 - s_ceil) * 2 ^ p) = 1 ∧
      hTreeShape 2 5 = binJoin binU2 binU3 ∧
      (binJoin binU1 binU4).numLabeledHistories < (hTreeShape 2 5).numLabeledHistories := by
  have hp : Nat.log 2 5 = 2 := (natLog_eq_of_pow_le_lt (r := 2) (n := 5) (p := 2)
    le_rfl (by norm_num) (by norm_num)).symm
  have hceil := ceil_decomp_s_eq (r := 2) (n := 5) (p := 2) (s := 2) (b := 1)
    le_rfl (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hfl := floor_decomp_lt_s_of_b_pos (r := 2) (n := 5) (p := 2) (s := 2) (b := 1)
    le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hfl_val : Int.floor (((2 : ℝ) ^ (2 + 1) - (5 : ℝ)) /
      ((2 : ℝ) ^ 2 - (2 : ℝ) ^ (2 - 1))) = 1 := by
    simpa using hfl.1
  have hceil_val : Int.ceil (((2 : ℝ) ^ (2 + 1) - (5 : ℝ)) /
      ((2 : ℝ) ^ 2 - (2 : ℝ) ^ (2 - 1))) = (2 : ℤ) := by
    simpa using hceil.2.1
  have h5_rec : hTreeShape 2 5 = binJoin binU2 binU3 := by
    have hrec := hTreeShape_recurrence (r := 2) (w := 4) (p := 2) (s := 2) (b := 1)
      le_rfl (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    have h3_rec : hTreeShape 2 3 = binU3 := by
      have h3 := hTreeShape_recurrence (r := 2) (w := 2) (p := 1) (s := 1) (b := 0)
        le_rfl (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
      have h1 : hTreeShape 2 1 = UnlabeledTopology.leaf := hTreeShape_one_eq_leaf le_rfl
      simpa [binU3_def, binJoin_def, binU1_def, binU2_eq_fullySymmetricTree, h1] using h3
    simpa [binJoin_def, binU2_eq_fullySymmetricTree, binU1_def, h3_rec] using hrec
  have hlt : (binJoin binU1 binU4).numLabeledHistories < (hTreeShape 2 5).numLabeledHistories := by
    rw [h5_rec, witness_r2_U1_join_U4, witness_r2_U2_join_U3]; norm_num
  refine ⟨hp, ?_, ?_, ?_, ?_, h5_rec, hlt⟩
  · rw [hp, show ((5 : ℕ) : ℝ) = 5 by norm_num, hfl_val]
  · rw [hp, show ((5 : ℕ) : ℝ) = 5 by norm_num, hfl_val]; norm_num
  · rw [hp, show ((5 : ℕ) : ℝ) = 5 by norm_num, hceil_val]; rfl
  · rw [hp, show ((5 : ℕ) : ℝ) = 5 by norm_num, hceil_val]; norm_num

/-! ### 4. Specialization to `r = 2`: Theorem 1 (`\label{thm: hammersley}`) -/

/-- Bifurcating Hammersley–Grimmett left subtree size
$t(n) = 2^{\lfloor \log_2((n-1)/3) \rfloor + 1}$ for `n ≥ 3`. -/
noncomputable def hammersleySplit (n : ℕ) : ℕ :=
  2 ^ Int.toNat (Int.floor (Real.log (((n : ℝ) - 1) / 3) / Real.log 2) + 1)

theorem hammersleySplit_def (n : ℕ) :
    hammersleySplit n =
      2 ^ Int.toNat (Int.floor (Real.log (((n : ℝ) - 1) / 3) / Real.log 2) + 1) := by
  rfl

private theorem zpow_two_sub_two_le {n p : ℕ} (hn3 : 3 ≤ n) (hp : 1 ≤ p) (hlo : 2 ^ p ≤ n) :
    (2 : ℝ) ^ ((p : ℤ) - 2) ≤ ((n : ℝ) - 1) / 3 := by
  rcases Nat.eq_or_lt_of_le hp with rfl | hp2
  · have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    rw [show ((1 : ℕ) : ℤ) - 2 = -1 by rfl, zpow_neg_one]
    linarith
  · have hn_ge : 4 * 2 ^ (p - 2) ≤ n := by
      have hp_eq : p = (p - 2) + 2 := by omega
      calc 4 * 2 ^ (p - 2) = 2 ^ ((p - 2) + 2) := by rw [pow_add]; ring
        _ = 2 ^ p := by rw [← hp_eq]
        _ ≤ n := hlo
    have hpow1 : 1 ≤ 2 ^ (p - 2) := Nat.one_le_pow (p - 2) 2 (by omega)
    have hnat : 3 * 2 ^ (p - 2) ≤ n - 1 := by omega
    have hreal : (3 : ℝ) * (2 : ℝ) ^ (p - 2) ≤ (n : ℝ) - 1 := by
      have h := Nat.cast_le (α := ℝ).mpr hnat
      push_cast [show 1 ≤ n by omega] at h
      exact h
    have hzp : (2 : ℝ) ^ ((p : ℤ) - 2) = (2 : ℝ) ^ (p - 2) := by
      have hz : ((p - 2 : ℕ) : ℤ) = (p : ℤ) - 2 := by omega
      rw [← hz, zpow_natCast]
    rw [hzp]; linarith

private theorem hammersleySplit_eq_of_le {n p : ℕ} (hn3 : 3 ≤ n) (hp : 1 ≤ p)
    (hlo : 2 ^ p ≤ n) (hhi : n ≤ 3 * 2 ^ (p - 1)) :
    hammersleySplit n = 2 ^ (p - 1) := by
  have hx_pos : (0 : ℝ) < ((n : ℝ) - 1) / 3 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    linarith
  have hloR := zpow_two_sub_two_le hn3 hp hlo
  have hhiR : ((n : ℝ) - 1) / 3 < (2 : ℝ) ^ (((p : ℤ) - 2) + 1) := by
    have hnat : n - 1 < 3 * 2 ^ (p - 1) := by omega
    have hreal : (n : ℝ) - 1 < (3 : ℝ) * (2 : ℝ) ^ (p - 1) := by
      have h := Nat.cast_lt (α := ℝ).mpr hnat
      push_cast [show 1 ≤ n by omega] at h
      exact h
    have hzp : (2 : ℝ) ^ (((p : ℤ) - 2) + 1) = (2 : ℝ) ^ (p - 1) := by
      have hz : ((p - 1 : ℕ) : ℤ) = ((p : ℤ) - 2) + 1 := by omega
      rw [← hz, zpow_natCast]
    rw [hzp]; linarith
  have hfl := floor_log_div_log_eq_of_zpow (r := 2) le_rfl hx_pos hloR hhiR
  norm_num at hfl
  rw [hammersleySplit_def, hfl]
  have htoNat : Int.toNat (((p : ℤ) - 2) + 1) = p - 1 := by omega
  rw [htoNat]

private theorem hammersleySplit_eq_of_gt {n p : ℕ} (hp : 1 ≤ p)
    (hlo : 3 * 2 ^ (p - 1) < n) (hhi : n < 2 ^ (p + 1)) :
    hammersleySplit n = 2 ^ p := by
  have hpow1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow (p - 1) 2 (by omega)
  have hx_pos : (0 : ℝ) < ((n : ℝ) - 1) / 3 := by
    have hnat : 3 ≤ n := by omega
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
    linarith
  have hloR : (2 : ℝ) ^ ((p : ℤ) - 1) ≤ ((n : ℝ) - 1) / 3 := by
    have hnat : 3 * 2 ^ (p - 1) ≤ n - 1 := by omega
    have hreal : (3 : ℝ) * (2 : ℝ) ^ (p - 1) ≤ (n : ℝ) - 1 := by
      have h := Nat.cast_le (α := ℝ).mpr hnat
      push_cast [show 1 ≤ n by omega] at h
      exact h
    have hzp : (2 : ℝ) ^ ((p : ℤ) - 1) = (2 : ℝ) ^ (p - 1) := by
      have hz : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [← hz, zpow_natCast]
    rw [hzp]; linarith
  have hhiR : ((n : ℝ) - 1) / 3 < (2 : ℝ) ^ (((p : ℤ) - 1) + 1) := by
    have hnat : n - 1 < 3 * 2 ^ p := by
      have : 2 ^ (p + 1) = 2 * 2 ^ p := pow_succ' 2 p
      omega
    have hreal : (n : ℝ) - 1 < (3 : ℝ) * (2 : ℝ) ^ p := by
      have h := Nat.cast_lt (α := ℝ).mpr hnat
      push_cast [show 1 ≤ n by omega] at h
      exact h
    have hzp : (2 : ℝ) ^ (((p : ℤ) - 1) + 1) = (2 : ℝ) ^ p := by
      have hz : ((p : ℕ) : ℤ) = ((p : ℤ) - 1) + 1 := by omega
      rw [← hz, zpow_natCast]
    rw [hzp]; linarith
  have hfl := floor_log_div_log_eq_of_zpow (r := 2) le_rfl hx_pos hloR hhiR
  norm_num at hfl
  rw [hammersleySplit_def, hfl]
  have htoNat : Int.toNat (((p : ℤ) - 1) + 1) = p := by omega
  rw [htoNat]

private theorem binJoin_comm (A B : UnlabeledTopology 2) : binJoin A B = binJoin B A :=
  UnlabeledTopology.ofChildList_perm (List.Perm.swap B A []) rfl rfl

/-- **Theorem 1** (`\label{thm: hammersley}`, `appendix_paper.tex:82-88`), derived from Theorem 19
at `r = 2`: for every `n ≥ 3`, `1 ≤ hammersleySplit n < n`, `hTreeShape 2 n = binJoin
(hTreeShape 2 (hammersleySplit n)) (hTreeShape 2 (n - hammersleySplit n))`, and `hTreeShape 2 n`
is the unique maximally probable bifurcating unlabeled topology on `n` leaves. -/
theorem thm_hammersley {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ hammersleySplit n ∧
      hammersleySplit n < n ∧
      hTreeShape 2 n =
        binJoin (hTreeShape 2 (hammersleySplit n)) (hTreeShape 2 (n - hammersleySplit n)) ∧
      IsMaxProbableUnlabeled 2 n (hTreeShape 2 n) ∧
      (∀ T : UnlabeledTopology 2, T.leafCount = n → T ≠ hTreeShape 2 n →
        T.numLabeledHistories < (hTreeShape 2 n).numLabeledHistories) := by
  have hw_eq : n = (n - 1) * (2 - 1) + 1 := by omega
  have hw_pos : 1 ≤ n - 1 := by omega
  obtain ⟨_, hp_ge, hs1, hs2, hb_lt, hdecomp, hmax, hstrict, hrec₀⟩ :=
    thm_r_furcating_max_shape (r := 2) (w := n - 1) le_rfl hw_pos
  rw [← hw_eq] at hp_ge hs1 hs2 hb_lt hdecomp hmax hstrict
  simp only [Nat.cast_ofNat] at hs1 hs2 hb_lt hdecomp
  set p := Nat.log 2 n
  set s := Int.toNat
    (Int.ceil (((2 : ℝ) ^ (p + 1) - (n : ℝ)) / ((2 : ℝ) ^ p - (2 : ℝ) ^ (p - 1))))
  set b := n - (s * 2 ^ (p - 1) + (2 - s) * 2 ^ p)
  change 1 ≤ s at hs1
  change s ≤ 2 at hs2
  change b < 2 ^ p - 2 ^ (p - 1) at hb_lt
  change n = s * 2 ^ (p - 1) + (2 - s) * 2 ^ p + b at hdecomp
  have hrec : hTreeShape 2 n = UnlabeledTopology.ofChildList
      (List.replicate (s - 1) (hTreeShape 2 (2 ^ (p - 1))) ++
        [hTreeShape 2 (2 ^ (p - 1) + b)] ++
        List.replicate (2 - s) (hTreeShape 2 (2 ^ p)))
      (by simp; omega) := by
    have hof : ∀ {cs₁ cs₂ : List (UnlabeledTopology 2)} {h₁ : cs₁.length = 2}
        {h₂ : cs₂.length = 2}, cs₁ = cs₂ →
        UnlabeledTopology.ofChildList cs₁ h₁ = UnlabeledTopology.ofChildList cs₂ h₂ := by
      rintro cs _ h₁ h₂ rfl; rfl
    refine (congrArg (hTreeShape 2) hw_eq).trans (hrec₀.trans (hof ?_))
    simp only [← hw_eq, Nat.cast_ofNat, p, s, b]
  have hpow_lo : 2 ^ p ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow_hi : n < 2 ^ (p + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have h2p : 2 ^ p = 2 * 2 ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  have hshape_split : hTreeShape 2 n =
      binJoin (hTreeShape 2 (hammersleySplit n)) (hTreeShape 2 (n - hammersleySplit n)) := by
    rcases le_or_gt n (3 * 2 ^ (p - 1)) with hle | hgt
    · have ht_eq : hammersleySplit n = 2 ^ (p - 1) :=
        hammersleySplit_eq_of_le hn hp_ge hpow_lo hle
      rw [ht_eq]
      rcases (by omega : s = 1 ∨ s = 2) with hs_val | hs_val
      · have hb0 : b = 0 := by rw [hs_val] at hdecomp; omega
        have hsub : n - 2 ^ (p - 1) = 2 ^ p := by rw [hs_val, hb0] at hdecomp; omega
        rw [hrec, binJoin_def]
        refine UnlabeledTopology.ofChildList_perm ?_ _ rfl
        simp [hs_val, hb0, hsub]
      · have hsub : n - 2 ^ (p - 1) = 2 ^ (p - 1) + b := by rw [hs_val] at hdecomp; omega
        rw [hrec, binJoin_def]
        refine UnlabeledTopology.ofChildList_perm ?_ _ rfl
        simp [hs_val, hsub]
    · have ht_eq : hammersleySplit n = 2 ^ p :=
        hammersleySplit_eq_of_gt hp_ge hgt hpow_hi
      have hs_val : s = 1 := by
        rcases (by omega : s = 1 ∨ s = 2) with hs_eq | hs_eq
        · exact hs_eq
        · exfalso; rw [hs_eq] at hdecomp
          have : 2 ^ p - 2 ^ (p - 1) = 2 ^ (p - 1) := by omega
          omega
      have hsub : n - 2 ^ p = 2 ^ (p - 1) + b := by rw [hs_val] at hdecomp; omega
      rw [ht_eq, (binJoin_comm _ _).symm, hrec, binJoin_def]
      refine UnlabeledTopology.ofChildList_perm ?_ _ rfl
      simp [hs_val, hsub]
  have ht_pos : 1 ≤ hammersleySplit n := by
    rw [hammersleySplit_def]; exact Nat.one_le_pow _ 2 (by omega)
  have ht_lt : hammersleySplit n < n := by
    rcases le_or_gt n (3 * 2 ^ (p - 1)) with hle | hgt
    · rw [hammersleySplit_eq_of_le hn hp_ge hpow_lo hle]
      have : 2 ^ (p - 1) < 2 ^ p := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    · rw [hammersleySplit_eq_of_gt hp_ge hgt hpow_hi]
      omega
  exact ⟨ht_pos, ht_lt, hshape_split, hmax, hstrict⟩

/-- Labeled-topology formulation of Theorem 1 (`\label{thm: hammersley}`): for every `n ≥ 1`,
every bifurcating labeled topology `L` with `n` leaves has `L.numLabeledHistories ≤
(hTreeShape 2 n).numLabeledHistories`, with equality if and only if `L.shape = hTreeShape 2 n`. -/
theorem thm_hammersley_labeled {n : ℕ} {α : Type*} (hn : 1 ≤ n)
    (L : LabeledTopology 2 α) (hL : L.leafCount = n) :
    L.numLabeledHistories ≤ (hTreeShape 2 n).numLabeledHistories ∧
      (L.numLabeledHistories = (hTreeShape 2 n).numLabeledHistories ↔
        L.shape = hTreeShape 2 n) := by
  have hw : (n - 1) * (2 - 1) + 1 = n := by omega
  have hmax := hTreeShape_maximizes_numLabeledHistories (r := 2) (w := n - 1) le_rfl
  rw [hw] at hmax
  have hL_shape : L.shape.leafCount = n := by simpa using hL
  rw [L.numLabeledHistories_eq_shape]
  exact ⟨hmax.1.2 L.shape hL_shape, hmax.2.2 L.shape hL_shape⟩

/-- Trivial base cases `U_1*` and `U_2*` for Theorem 1 (`appendix_paper.tex:89`). -/
theorem hammersley_base_cases :
    hTreeShape 2 1 = UnlabeledTopology.leaf ∧
      hTreeShape 2 2 = binJoin UnlabeledTopology.leaf UnlabeledTopology.leaf ∧
      (∀ U : UnlabeledTopology 2, U.leafCount = 1 → U = hTreeShape 2 1) ∧
      (∀ U : UnlabeledTopology 2, U.leafCount = 2 → U = hTreeShape 2 2) := by
  have h1 : hTreeShape 2 1 = UnlabeledTopology.leaf := hTreeShape_one_eq_leaf le_rfl
  have h2 : hTreeShape 2 2 = binJoin UnlabeledTopology.leaf UnlabeledTopology.leaf := by
    have hrec := hTreeShape_recurrence (r := 2) (w := 1) (p := 1) (s := 2) (b := 0)
      le_rfl le_rfl le_rfl (by norm_num) le_rfl (by norm_num) (by norm_num)
    simpa [binJoin_def, h1] using hrec
  refine ⟨h1, h2, ?_, ?_⟩
  · intro U hU
    cases U using UnlabeledTopology.ind with
    | leaf => exact h1.symm
    | node cs =>
      exfalso
      have hpos : ∀ i : Fin 2, 1 ≤ (cs i).leafCount := fun i ↦ (cs i).leafCount_pos (by omega)
      have hsum : (UnlabeledTopology.node cs).leafCount = (cs 0).leafCount + (cs 1).leafCount := by
        rw [UnlabeledTopology.leafCount_node, Fin.sum_univ_two]
      have := hpos 0; have := hpos 1; omega
  · intro U hU
    cases U using UnlabeledTopology.ind with
    | leaf => simp at hU
    | node cs =>
      have hpos : ∀ i : Fin 2, 1 ≤ (cs i).leafCount := fun i ↦ (cs i).leafCount_pos (by omega)
      have hsum : (UnlabeledTopology.node cs).leafCount = (cs 0).leafCount + (cs 1).leafCount := by
        rw [UnlabeledTopology.leafCount_node, Fin.sum_univ_two]
      have h0 : (cs 0).leafCount = 1 := by have := hpos 0; have := hpos 1; omega
      have h1' : (cs 1).leafCount = 1 := by have := hpos 0; have := hpos 1; omega
      have hc0 : cs 0 = UnlabeledTopology.leaf := by
        cases hcs0 : cs 0 using UnlabeledTopology.ind with
        | leaf => rfl
        | node ds =>
          exfalso; have hd : ∀ j : Fin 2, 1 ≤ (ds j).leafCount :=
            fun j ↦ (ds j).leafCount_pos (by omega)
          have := hd 0; have := hd 1
          rw [hcs0, UnlabeledTopology.leafCount_node, Fin.sum_univ_two] at h0; omega
      have hc1 : cs 1 = UnlabeledTopology.leaf := by
        cases hcs1 : cs 1 using UnlabeledTopology.ind with
        | leaf => rfl
        | node ds =>
          exfalso; have hd : ∀ j : Fin 2, 1 ≤ (ds j).leafCount :=
            fun j ↦ (ds j).leafCount_pos (by omega)
          have := hd 0; have := hd 1
          rw [hcs1, UnlabeledTopology.leafCount_node, Fin.sum_univ_two] at h1'; omega
      rw [h2, binJoin_def, UnlabeledTopology.ofChildList_def]
      congr 1; ext i; fin_cases i <;> [exact hc0; exact hc1]

/-- Verification of the concrete `(t, n - t)` pairs listed in `appendix_paper.tex:90`
for `n = 3..16`. -/
theorem hammersleySplit_values_3_to_16 :
    [(3 : ℕ), 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16].map
        (fun n ↦ (hammersleySplit n, n - hammersleySplit n)) =
      [(1, 2), (2, 2), (2, 3), (2, 4), (4, 3), (4, 4), (4, 5), (4, 6),
       (4, 7), (4, 8), (8, 5), (8, 6), (8, 7), (8, 8)] := by
  have h3 : hammersleySplit 3 = 1 :=
    hammersleySplit_eq_of_le (n := 3) (p := 1) le_rfl le_rfl (by norm_num) (by norm_num)
  have h4 : hammersleySplit 4 = 2 :=
    hammersleySplit_eq_of_le (n := 4) (p := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h5 : hammersleySplit 5 = 2 :=
    hammersleySplit_eq_of_le (n := 5) (p := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h6 : hammersleySplit 6 = 2 :=
    hammersleySplit_eq_of_le (n := 6) (p := 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h7 : hammersleySplit 7 = 4 :=
    hammersleySplit_eq_of_gt (n := 7) (p := 2) (by norm_num) (by norm_num) (by norm_num)
  have h8 : hammersleySplit 8 = 4 :=
    hammersleySplit_eq_of_le (n := 8) (p := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h9 : hammersleySplit 9 = 4 :=
    hammersleySplit_eq_of_le (n := 9) (p := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h10 : hammersleySplit 10 = 4 :=
    hammersleySplit_eq_of_le (n := 10) (p := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h11 : hammersleySplit 11 = 4 :=
    hammersleySplit_eq_of_le (n := 11) (p := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h12 : hammersleySplit 12 = 4 :=
    hammersleySplit_eq_of_le (n := 12) (p := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have h13 : hammersleySplit 13 = 8 :=
    hammersleySplit_eq_of_gt (n := 13) (p := 3) (by norm_num) (by norm_num) (by norm_num)
  have h14 : hammersleySplit 14 = 8 :=
    hammersleySplit_eq_of_gt (n := 14) (p := 3) (by norm_num) (by norm_num) (by norm_num)
  have h15 : hammersleySplit 15 = 8 :=
    hammersleySplit_eq_of_gt (n := 15) (p := 3) (by norm_num) (by norm_num) (by norm_num)
  have h16 : hammersleySplit 16 = 8 :=
    hammersleySplit_eq_of_le (n := 16) (p := 4) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  simp [h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]

/-! ### 5. Unconditional Section 7 `(ii) → (i)` Implication and Non-Vacuity Witnesses -/

/-- Unconditional Section 7 implication (`appendix_paper.tex:479`): for all `r ≥ 2` and `w ≥ 1`
(in fact for all `w : ℕ`), Conjecture 20(ii) implies Conjecture 20(i), using Theorem 19
(`hTreeShape_maximizes_numLabeledHistories`) at the top non-simultaneous layer `z = w`. -/
theorem simultaneity_part2_implies_part1 {r w : ℕ} (hr : 2 ≤ r)
    (hpart2 : SimultaneityConjecturePart2 r w) : SimultaneityConjecturePart1 r w :=
  simultaneity_part2_implies_part1_of_strictMax hr hpart2
    (hTreeShape_maximizes_numLabeledHistories hr).2.1

/-- Non-vacuity witness instantiating `IsMaxProbableUnlabeled` and `hTreeShape` on concrete
bifurcating (`r = 2, n = 5`) and trifurcating (`r = 3, n = 9`) topologies. -/
theorem witness_hTreeShape_max_examples :
    IsMaxProbableUnlabeled 2 5 (hTreeShape 2 5) ∧
      hTreeShape 2 5 = binJoin binU2 binU3 ∧
      (hTreeShape 2 5).numLabeledHistories = 3 ∧
      IsMaxProbableUnlabeled 3 9 (hTreeShape 3 9) ∧
      hTreeShape 3 9 = fullySymmetricTree 3 2 ∧
      (hTreeShape 3 9).numLabeledHistories = 6 := by
  have h2 := (hTreeShape_maximizes_numLabeledHistories (r := 2) (w := 4) le_rfl).1
  have h3 := (hTreeShape_maximizes_numLabeledHistories (r := 3) (w := 4) (by norm_num)).1
  have h5 : hTreeShape 2 5 = binJoin binU2 binU3 := thm19_floor_formula_counterexample.2.2.2.2.2.1
  have h9 : hTreeShape 3 9 = fullySymmetricTree 3 2 := by
    rw [show (9 : ℕ) = 3 ^ 2 by rfl, hTreeShape_pow (by norm_num)]
  have h9_tri : fullySymmetricTree 3 2 = triJoin triU3 triU3 triU3 := by
    rw [fullySymmetricTree_succ, fullySymmetricTree_succ, fullySymmetricTree_zero,
      triJoin_def, UnlabeledTopology.ofChildList_def]
    congr 1; ext i; fin_cases i <;> rfl
  refine ⟨by simpa using h2, h5, ?_, by simpa using h3, h9, ?_⟩
  · rw [h5]; exact witness_r2_U2_join_U3
  · rw [h9, h9_tri]; exact witness_r3_trees.1

/-- Arithmetic discrepancy in Table 1 (`appendix_paper.tex:505-520`): for each column
`n ∈ {19, 21, 23, 25, 27, 29}`, the sum of the printed `z`-row entries (`1 ≤ z ≤ 14`) equals
`33339, 323093, 2244361, 23773563, 308682013, 2160961243`, whereas the printed `Total` row
lists `37029, 356733, 1738361, 17617292, 210188713, 1545806523`. -/
theorem table1_printed_totals_erratum :
    ([0, 0, 2, 129, 1488, 6250, 11820, 10290, 3360, 0, 0, 0, 0, 0] : List ℕ).sum = 33339 ∧
      (33339 : ℕ) ≠ 37029 ∧
    ([0, 0, 2, 237, 4224, 26490, 76680, 112140, 80640, 22680, 0, 0, 0, 0] : List ℕ).sum = 323093 ∧
      (323093 : ℕ) ≠ 356733 ∧
    ([0, 0, 1, 240, 6810, 63540, 271170, 604800, 730800, 453600, 113400, 0, 0, 0] : List ℕ).sum =
      2244361 ∧ (2244361 : ℕ) ≠ 1738361 ∧
    ([0, 0, 1, 402, 16530, 213320, 1248450, 3886260, 6879600, 6955200, 3742200, 831600, 0, 0] :
      List ℕ).sum = 23773563 ∧ (23773563 : ℕ) ≠ 17617292 ∧
    ([0, 0, 1, 726, 43746, 774000, 6075900, 25424280, 61923960, 90720000, 78813000, 37422000,
      7484400, 0] : List ℕ).sum = 308682013 ∧ (308682013 : ℕ) ≠ 210188713 ∧
    ([0, 0, 0, 324, 38880, 1072360, 12061785, 70014882, 235479636, 485318736, 622588680,
      485155440, 210311640, 38918880] : List ℕ).sum = 2160961243 ∧
      (2160961243 : ℕ) ≠ 1545806523 := by
  simp only [List.sum_cons, List.sum_nil]
  norm_num

end Papers.arxiv_2602_07426
