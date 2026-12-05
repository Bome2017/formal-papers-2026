module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14008.PolyaGenealogy

/-!
# Genealogy Norm Bounds and Almost-Sure Boundedness of the KDE Process

This module formalizes the genealogy path norm bounds and almost-sure boundedness of $(X_n)$ from
Section 3.6 (lines 296–302) of T. Hilbert, *Predictive Inference via Kernel Density Estimates*
(`arXiv:2605.14008v1`). All results are proved under standard Lean axioms.

## Main results

- `Papers.arxiv_2605_14008.kdeBoundProcess_le_ancestorAt_add`: single-horizon genealogy bound
  $U_v(\omega) \le U_{\mathrm{ancestorAt}(M, n, v, \omega)}(\omega) +
  \sum_{u \in S(t, j, \omega)} h_{u - 1} \|Y_{u - 1}(\omega)\|$.
- `Papers.arxiv_2605_14008.kdeBoundProcess_le_ancestorAt_add_maxDescendantCount`: doubling-block
  genealogy bound in terms of $L_n(\omega)$.
- `Papers.arxiv_2605_14008.norm_kdeProcess_le_sum_dyadic`,
  `Papers.arxiv_2605_14008.norm_kdeProcess_le_sum_dyadic_of_antitone`, and
  `Papers.arxiv_2605_14008.norm_kdeProcess_le_tsum_dyadic` (equations 298–300): iterated
  dyadic genealogy bound
  $\|X_n(\omega)\| \le \sum_{m=0}^\infty L_{2^m}(\omega) C (2^m)^{-\delta}
  \max_{k \in J^{\mathrm{step}}_m} \|Y_k(\omega)\| < \infty$.
- `Papers.arxiv_2605_14008.summable_dyadicTailTerm`: summability of the geometric tail majorant.
- `Papers.arxiv_2605_14008.ae_bddAbove_norm_kdeProcess` and
  `Papers.arxiv_2605_14008.prob_bddAbove_norm_kdeProcess_eq_one` (line 302):
  $\mathbb{P}(\sup_{n \in \mathbb{N}} \|X_n\| < \infty) = 1$.

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 3.6 (lines 296–302):
    `kdeBoundProcess_le_ancestorAt_add`, `kdeBoundProcess_le_ancestorAt_add_maxDescendantCount`,
    `norm_kdeProcess_le_sum_dyadic`, `norm_kdeProcess_le_sum_dyadic_of_antitone`,
    `summable_dyadicTailTerm`, `norm_kdeProcess_le_tsum_dyadic`,
    `ae_bddAbove_norm_kdeProcess`, `prob_bddAbove_norm_kdeProcess_eq_one`.

## Formalization Notes

See `Papers/arxiv_2605_14008/README.md` (`## Formalization Notes`, item 3) for the dyadic block
indexing in the genealogy norm bound at `main.tex:298`, sharply repaired here via step-index
dyadic blocks $J^{\mathrm{step}}_m = \{2^m, \ldots, 2^{m+1} - 1\}$ in
`norm_kdeProcess_le_sum_dyadic` and `norm_kdeProcess_le_tsum_dyadic`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2605_14008

variable {Ω E : Type*}

/-! ## Section 1: Genealogy Norm Bounds and Almost-Sure Boundedness of $(X_n)$ -/

section GenealogyNormBounds

variable [NormedAddCommGroup E]

/-- Single-horizon genealogy bound for the scalar majorant $U_v = \mathrm{kdeBoundProcess}$:
for any horizon $n \ge 1$, step count $t \in \mathbb{N}$, and vertex $v \in \{1, \ldots, n + t\}$
with ancestor $j = \mathrm{ancestorAt}(M, n, v, \omega) \in \{1, \ldots, n\}$, if $h_k \ge 0$ for
all $k \in \{n, \ldots, n + t - 1\}$, then
$U_v(\omega) \le U_j(\omega) + \sum_{u \in S(t, j, \omega)} h_{u - 1} \|Y_{u - 1}(\omega)\|$,
where $S(t, j, \omega) = \{u \in \{n + 1, \ldots, n + t\} :
\mathrm{ancestorAt}(M, n, u, \omega) = j\}$. -/
theorem kdeBoundProcess_le_ancestorAt_add
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) (t : ℕ)
    (hh_nonneg : ∀ k ∈ Ico n (n + t), 0 ≤ h k)
    {v : ℕ} (hv : v ∈ Icc 1 (n + t)) (ω : Ω) :
    kdeBoundProcess h Y M v ω ≤
      kdeBoundProcess h Y M (ancestorAt M n v ω) ω +
        ∑ u ∈ (Icc (n + 1) (n + t)).filter (fun u ↦ ancestorAt M n u ω = ancestorAt M n v ω),
          h (u - 1) * ‖Y (u - 1) ω‖ := by
  induction t generalizing v with
  | zero =>
    have hvn : v ≤ n := (mem_Icc.mp hv).2
    rw [ancestorAt_of_le M hvn ω]
    have hempty : Icc (n + 1) (n + 0) = ∅ := Icc_eq_empty (by omega)
    rw [hempty]
    simp
  | succ t ih =>
    have hh_prev : ∀ k ∈ Ico n (n + t), 0 ≤ h k := fun k hk ↦
      hh_nonneg k (mem_Ico.mpr ⟨(mem_Ico.mp hk).1, by have := (mem_Ico.mp hk).2; omega⟩)
    have hv1 : 1 ≤ v := (mem_Icc.mp hv).1
    have hv_le : v ≤ n + t + 1 := (mem_Icc.mp hv).2
    by_cases hv_prev : v ≤ n + t
    · have hsub :
          (Icc (n + 1) (n + t)).filter (fun u ↦ ancestorAt M n u ω = ancestorAt M n v ω) ⊆
          (Icc (n + 1) (n + (t + 1))).filter (fun u ↦ ancestorAt M n u ω = ancestorAt M n v ω) :=
        Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (by omega))
      have hih := ih hh_prev (mem_Icc.mpr ⟨hv1, hv_prev⟩)
      have hsum_le :
          ∑ u ∈ (Icc (n + 1) (n + t)).filter (fun u ↦ ancestorAt M n u ω = ancestorAt M n v ω),
            h (u - 1) * ‖Y (u - 1) ω‖ ≤
          ∑ u ∈ (Icc (n + 1) (n + (t + 1))).filter
            (fun u ↦ ancestorAt M n u ω = ancestorAt M n v ω),
            h (u - 1) * ‖Y (u - 1) ω‖ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun u hu _ ↦ ?_
        have hu_bounds := mem_Icc.mp (mem_of_mem_filter u hu)
        have hu_mem : u - 1 ∈ Ico n (n + (t + 1)) := mem_Ico.mpr ⟨by omega, by omega⟩
        exact mul_nonneg (hh_nonneg (u - 1) hu_mem) (norm_nonneg _)
      linarith
    · have hv_eq : v = (n + t) + 1 := by omega
      subst hv_eq
      set p := parentIdx (n + t) (M (n + t) ω)
      have hnt1 : 1 ≤ n + t := by omega
      have hp_mem : p ∈ Icc 1 (n + t) := parentIdx_mem_Icc hnt1 (M (n + t) ω)
      have hanc_eq : ancestorAt M n (n + t + 1) ω = ancestorAt M n p ω :=
        ancestorAt_succ_of_le M hn (Nat.le_add_right n t) ω
      have hU_step : kdeBoundProcess h Y M (n + t + 1) ω =
          kdeBoundProcess h Y M p ω + h (n + t) * ‖Y (n + t) ω‖ :=
        kdeBoundProcess_succ h Y M hnt1 ω
      have hih_p := ih hh_prev hp_mem
      have hIcc_eq : Icc (n + 1) (n + (t + 1)) = insert (n + t + 1) (Icc (n + 1) (n + t)) := by
        ext u
        simp only [mem_Icc, mem_insert]
        omega
      have hnotMem : n + t + 1 ∉ Icc (n + 1) (n + t) := by
        simp only [mem_Icc]; omega
      have hfilter_eq :
          (Icc (n + 1) (n + (t + 1))).filter
            (fun u ↦ ancestorAt M n u ω = ancestorAt M n (n + t + 1) ω) =
          insert (n + t + 1)
            ((Icc (n + 1) (n + t)).filter (fun u ↦ ancestorAt M n u ω = ancestorAt M n p ω)) := by
        rw [hIcc_eq, Finset.filter_insert, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        simp_rw [hanc_eq]
      have hnotMem_filter :
          n + t + 1 ∉ (Icc (n + 1) (n + t)).filter
            (fun u ↦ ancestorAt M n u ω = ancestorAt M n p ω) :=
        fun hmem ↦ hnotMem (mem_of_mem_filter _ hmem)
      rw [hU_step, hfilter_eq, Finset.sum_insert hnotMem_filter, Nat.add_sub_cancel, hanc_eq]
      linarith

/-- Corollary of `kdeBoundProcess_le_ancestorAt_add` over a doubling block $\{n + 1, \ldots, 2n\}$:
if $0 \le h_k \le B_h$ and $\|Y_k(\omega)\| \le B_Y$ for all $k \in \{n, \ldots, 2n - 1\}$ with
$B_h, B_Y \ge 0$, then for every $v \in \{1, \ldots, 2n\}$,
$U_v(\omega) \le U_{\mathrm{ancestorAt}(M, n, v, \omega)}(\omega) + L_n(\omega) \, B_h \, B_Y$. -/
theorem kdeBoundProcess_le_ancestorAt_add_maxDescendantCount
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) {B_h B_Y : ℝ} (hBh_nonneg : 0 ≤ B_h)
    (hh_nonneg : ∀ k ∈ Ico n (2 * n), 0 ≤ h k)
    (hh_le : ∀ k ∈ Ico n (2 * n), h k ≤ B_h)
    {ω : Ω} (hY_le : ∀ k ∈ Ico n (2 * n), ‖Y k ω‖ ≤ B_Y)
    {v : ℕ} (hv : v ∈ Icc 1 (2 * n)) :
    kdeBoundProcess h Y M v ω ≤
      kdeBoundProcess h Y M (ancestorAt M n v ω) ω +
        (maxDescendantCount M n ω : ℝ) * B_h * B_Y := by
  have h2n : 2 * n = n + n := two_mul n
  rw [h2n] at hh_nonneg hh_le hY_le hv
  have hbase := kdeBoundProcess_le_ancestorAt_add h Y M hn n hh_nonneg hv ω
  set S := (Icc (n + 1) (n + n)).filter (fun u ↦ ancestorAt M n u ω = ancestorAt M n v ω)
  have hterm_le : ∀ u ∈ S, h (u - 1) * ‖Y (u - 1) ω‖ ≤ B_h * B_Y := by
    intro u hu
    have hu_bounds := mem_Icc.mp (mem_of_mem_filter u hu)
    have hu_mem : u - 1 ∈ Ico n (n + n) := mem_Ico.mpr ⟨by omega, by omega⟩
    exact mul_le_mul (hh_le (u - 1) hu_mem) (hY_le (u - 1) hu_mem) (norm_nonneg _) hBh_nonneg
  have hBY_nonneg : 0 ≤ B_Y :=
    (norm_nonneg (Y n ω)).trans (hY_le n (mem_Ico.mpr ⟨le_rfl, by omega⟩))
  have hcard_le : S.card ≤ maxDescendantCount M n ω := by
    have hj_mem : ancestorAt M n v ω ∈ Icc 1 n :=
      ancestorAt_mem_Icc M hn (mem_Icc.mp hv).1 ω
    have hS_eq : S.card = descendantCount M n (ancestorAt M n v ω) ω := by
      rw [descendantCount_def, h2n]
    rw [hS_eq]
    exact descendantCount_le_maxDescendantCount M hj_mem ω
  have hsum_le : ∑ u ∈ S, h (u - 1) * ‖Y (u - 1) ω‖ ≤
      (maxDescendantCount M n ω : ℝ) * B_h * B_Y := by
    calc ∑ u ∈ S, h (u - 1) * ‖Y (u - 1) ω‖
        ≤ ∑ _u ∈ S, (B_h * B_Y) := Finset.sum_le_sum hterm_le
      _ = (S.card : ℝ) * (B_h * B_Y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (maxDescendantCount M n ω : ℝ) * (B_h * B_Y) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (mul_nonneg hBh_nonneg hBY_nonneg)
      _ = (maxDescendantCount M n ω : ℝ) * B_h * B_Y := by ring
  linarith

/-- Dyadic genealogy bound over $K$ dyadic blocks under $0 \le h_k \le C k^{-\delta}$
(Section 3.6, equations 298–300): for every $K \in \mathbb{N}$ and every
$v \in \{1, \ldots, 2^K\}$,
$\|X_v(\omega)\| \le U_v(\omega) \le
\sum_{m = 0}^{K - 1} L_{2^m}(\omega) \, C (2^m)^{-\delta} \,
\mathrm{dyadicStepMaxNorm}(Y, m, \omega)$. -/
theorem norm_kdeProcess_le_sum_dyadic
    [NormedSpace ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hh_nonneg : ∀ k, 1 ≤ k → 0 ≤ h k)
    (hh_le : ∀ k, 1 ≤ k → h k ≤ C * (k : ℝ) ^ (-δ))
    (K : ℕ) {v : ℕ} (hv : v ∈ Icc 1 (2 ^ K)) (ω : Ω) :
    ‖kdeProcess h Y M v ω‖ ≤ kdeBoundProcess h Y M v ω ∧
    kdeBoundProcess h Y M v ω ≤
      ∑ m ∈ range K,
        (maxDescendantCount M (2 ^ m) ω : ℝ) *
          (C * ((2 ^ m : ℕ) : ℝ) ^ (-δ)) *
          dyadicStepMaxNorm Y m ω := by
  refine ⟨norm_kdeProcess_le_kdeBoundProcess hh_nonneg Y M v ω, ?_⟩
  induction K generalizing v with
  | zero =>
    have hv1 : v = 1 := by
      have hbounds := mem_Icc.mp hv
      omega
    subst hv1
    simp
  | succ m ih =>
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hv' : v ∈ Icc 1 (2 * 2 ^ m) := by
      simpa [Nat.pow_succ, mul_comm] using hv
    have hBh_nonneg : 0 ≤ C * ((2 ^ m : ℕ) : ℝ) ^ (-δ) := by positivity
    have hh_block_nonneg : ∀ k ∈ Ico (2 ^ m) (2 * 2 ^ m), 0 ≤ h k := fun k hk ↦
      hh_nonneg k (h2m_pos.trans (mem_Ico.mp hk).1)
    have hh_block_le : ∀ k ∈ Ico (2 ^ m) (2 * 2 ^ m),
        h k ≤ C * ((2 ^ m : ℕ) : ℝ) ^ (-δ) := by
      intro k hk
      have hk_ge : 2 ^ m ≤ k := (mem_Ico.mp hk).1
      have hk1 : 1 ≤ k := h2m_pos.trans hk_ge
      have hrpow : (k : ℝ) ^ (-δ) ≤ ((2 ^ m : ℕ) : ℝ) ^ (-δ) :=
        Real.rpow_le_rpow_of_nonpos (by exact_mod_cast h2m_pos) (by exact_mod_cast hk_ge)
          (neg_nonpos.mpr hδ)
      exact (hh_le k hk1).trans (mul_le_mul_of_nonneg_left hrpow hC)
    have hY_block_le : ∀ k ∈ Ico (2 ^ m) (2 * 2 ^ m),
        ‖Y k ω‖ ≤ dyadicStepMaxNorm Y m ω := by
      intro k hk
      have hk' : k ∈ dyadicStepBlock m := by
        rw [dyadicStepBlock_def, Nat.pow_succ, mul_comm]
        exact hk
      exact norm_le_dyadicStepMaxNorm Y hk' ω
    have hstep :=
      kdeBoundProcess_le_ancestorAt_add_maxDescendantCount h Y M h2m_pos hBh_nonneg
        hh_block_nonneg hh_block_le hY_block_le hv'
    have hanc_mem : ancestorAt M (2 ^ m) v ω ∈ Icc 1 (2 ^ m) :=
      ancestorAt_mem_Icc M h2m_pos (mem_Icc.mp hv).1 ω
    rw [Finset.sum_range_succ]
    linarith [ih hanc_mem]

/-- Version of `norm_kdeProcess_le_sum_dyadic` with $h_{2^m}$ explicitly when $h$ is nonincreasing
on each dyadic block (matching Section 3.6, equation 298 verbatim). -/
theorem norm_kdeProcess_le_sum_dyadic_of_antitone
    [NormedSpace ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (hh_nonneg : ∀ k, 1 ≤ k → 0 ≤ h k)
    (hh_anti : ∀ m, ∀ k ∈ dyadicStepBlock m, h k ≤ h (2 ^ m))
    (K : ℕ) {v : ℕ} (hv : v ∈ Icc 1 (2 ^ K)) (ω : Ω) :
    ‖kdeProcess h Y M v ω‖ ≤
      ∑ m ∈ range K,
        (maxDescendantCount M (2 ^ m) ω : ℝ) * h (2 ^ m) * dyadicStepMaxNorm Y m ω := by
  refine (norm_kdeProcess_le_kdeBoundProcess hh_nonneg Y M v ω).trans ?_
  induction K generalizing v with
  | zero =>
    have hv1 : v = 1 := by
      have hbounds := mem_Icc.mp hv
      omega
    subst hv1
    simp
  | succ m ih =>
    have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hv' : v ∈ Icc 1 (2 * 2 ^ m) := by
      simpa [Nat.pow_succ, mul_comm] using hv
    have hBh_nonneg : 0 ≤ h (2 ^ m) := hh_nonneg (2 ^ m) h2m_pos
    have hh_block_nonneg : ∀ k ∈ Ico (2 ^ m) (2 * 2 ^ m), 0 ≤ h k := fun k hk ↦
      hh_nonneg k (h2m_pos.trans (mem_Ico.mp hk).1)
    have hh_block_le : ∀ k ∈ Ico (2 ^ m) (2 * 2 ^ m), h k ≤ h (2 ^ m) := by
      intro k hk
      have hk' : k ∈ dyadicStepBlock m := by
        rw [dyadicStepBlock_def, Nat.pow_succ, mul_comm]
        exact hk
      exact hh_anti m k hk'
    have hY_block_le : ∀ k ∈ Ico (2 ^ m) (2 * 2 ^ m),
        ‖Y k ω‖ ≤ dyadicStepMaxNorm Y m ω := by
      intro k hk
      have hk' : k ∈ dyadicStepBlock m := by
        rw [dyadicStepBlock_def, Nat.pow_succ, mul_comm]
        exact hk
      exact norm_le_dyadicStepMaxNorm Y hk' ω
    have hstep :=
      kdeBoundProcess_le_ancestorAt_add_maxDescendantCount h Y M h2m_pos hBh_nonneg
        hh_block_nonneg hh_block_le hY_block_le hv'
    have hanc_mem : ancestorAt M (2 ^ m) v ω ∈ Icc 1 (2 ^ m) :=
      ancestorAt_mem_Icc M h2m_pos (mem_Icc.mp hv).1 ω
    rw [Finset.sum_range_succ]
    linarith [ih hanc_mem]

/-- The tail series $\sum_{m=0}^\infty 10 m C (2^m)^{-(\delta - r)}$ from Section 3.6
(equation 300) is summable whenever $r < \delta$. -/
theorem summable_dyadicTailTerm {C δ r : ℝ} (hrδ : r < δ) :
    Summable (fun m : ℕ ↦ (10 : ℝ) * (m : ℝ) * C * ((2 ^ m : ℕ) : ℝ) ^ (-(δ - r))) := by
  set q : ℝ := (2 : ℝ) ^ (-(δ - r))
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt_one : ‖q‖ < 1 := by
    rw [Real.norm_of_nonneg hq_nonneg]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom1 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 1 * q ^ m) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hq_lt_one
  have hgeom : Summable (fun m : ℕ ↦ (m : ℝ) * q ^ m) := by
    simpa only [pow_one] using hgeom1
  have hfun : (fun m : ℕ ↦ (10 : ℝ) * (m : ℝ) * C * ((2 ^ m : ℕ) : ℝ) ^ (-(δ - r))) =
      fun m : ℕ ↦ (10 * C) * ((m : ℝ) * q ^ m) := by
    ext m
    have hpow : ((2 ^ m : ℕ) : ℝ) ^ (-(δ - r)) = q ^ m := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num),
        mul_comm (m : ℝ) (-(δ - r)), Real.rpow_mul (by norm_num), Real.rpow_natCast]
    rw [hpow]
    ring
  rw [hfun]
  exact hgeom.mul_left (10 * C)

/-- Sample-path bound (Section 3.6, equations 298–300): if for all $m \ge N$, neither $A_m$ nor
$B^{\mathrm{step}}_m$ occurs at $\omega$, and $0 \le h_k \le C k^{-\delta}$ with $r < \delta$,
then the series
$\sum_{m=0}^\infty L_{2^m}(\omega) C (2^m)^{-\delta}
\max_{k \in J^{\mathrm{step}}_m} \|Y_k(\omega)\|$
is summable and bounds $\|X_n(\omega)\|$ for all $n \in \mathbb{N}$:
$\|X_n(\omega)\| \le \sum_{m=0}^\infty L_{2^m}(\omega) C (2^m)^{-\delta}
\max_{k \in J^{\mathrm{step}}_m} \|Y_k(\omega)\| \le
\sum_{m=0}^{N-1} L_{2^m}(\omega) C (2^m)^{-\delta}
\max_{k \in J^{\mathrm{step}}_m} \|Y_k(\omega)\| +
\sum_{m=0}^\infty 10 m C (2^m)^{-(\delta - r)} < \infty$. -/
theorem norm_kdeProcess_le_tsum_dyadic
    [NormedSpace ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {C δ r : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hrδ : r < δ)
    (hh_nonneg : ∀ k, 1 ≤ k → 0 ≤ h k)
    (hh_le : ∀ k, 1 ≤ k → h k ≤ C * (k : ℝ) ^ (-δ))
    {ω : Ω} {N : ℕ}
    (hA : ∀ m ≥ N, ω ∉ eventA M m)
    (hB : ∀ m ≥ N, ω ∉ eventBStep Y r m) :
    Summable (fun m : ℕ ↦
      (maxDescendantCount M (2 ^ m) ω : ℝ) *
        (C * ((2 ^ m : ℕ) : ℝ) ^ (-δ)) *
        dyadicStepMaxNorm Y m ω) ∧
    ∀ n : ℕ,
      ‖kdeProcess h Y M n ω‖ ≤
        (∑' m : ℕ,
          (maxDescendantCount M (2 ^ m) ω : ℝ) *
            (C * ((2 ^ m : ℕ) : ℝ) ^ (-δ)) *
            dyadicStepMaxNorm Y m ω) ∧
      (∑' m : ℕ,
        (maxDescendantCount M (2 ^ m) ω : ℝ) *
          (C * ((2 ^ m : ℕ) : ℝ) ^ (-δ)) *
          dyadicStepMaxNorm Y m ω) ≤
        (∑ m ∈ range N,
          (maxDescendantCount M (2 ^ m) ω : ℝ) *
            (C * ((2 ^ m : ℕ) : ℝ) ^ (-δ)) *
            dyadicStepMaxNorm Y m ω) +
        (∑' m : ℕ, (10 : ℝ) * (m : ℝ) * C * ((2 ^ m : ℕ) : ℝ) ^ (-(δ - r))) := by
  set f : ℕ → ℝ := fun m ↦
    (maxDescendantCount M (2 ^ m) ω : ℝ) *
      (C * ((2 ^ m : ℕ) : ℝ) ^ (-δ)) *
      dyadicStepMaxNorm Y m ω
  set g : ℕ → ℝ := fun m ↦
    (10 : ℝ) * (m : ℝ) * C * ((2 ^ m : ℕ) : ℝ) ^ (-(δ - r))
  have hf_nonneg : ∀ m, 0 ≤ f m := fun m ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) (dyadicStepMaxNorm_nonneg Y m ω)
  have hg_nonneg : ∀ m, 0 ≤ g m := fun m ↦ by
    dsimp [g]; positivity
  have hg_sum : Summable g := summable_dyadicTailTerm hrδ
  have htail_le : ∀ m ≥ N, f m ≤ g m := by
    intro m hm
    have hL : (maxDescendantCount M (2 ^ m) ω : ℝ) ≤ 10 * (m : ℝ) := by
      have hnotA := hA m hm
      rw [eventA_def, Set.mem_ofPred_eq, not_le] at hnotA
      exact_mod_cast hnotA.le
    have hY : dyadicStepMaxNorm Y m ω ≤ (2 : ℝ) ^ (r * (m : ℝ)) := by
      have hnotB := hB m hm
      rw [eventBStep_def, Set.mem_ofPred_eq, not_le] at hnotB
      exact hnotB.le
    have hpow_eq : ((2 ^ m : ℕ) : ℝ) ^ (-δ) * (2 : ℝ) ^ (r * (m : ℝ)) =
        ((2 ^ m : ℕ) : ℝ) ^ (-(δ - r)) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 m,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    calc f m
        ≤ (10 * (m : ℝ)) * (C * ((2 ^ m : ℕ) : ℝ) ^ (-δ)) * (2 : ℝ) ^ (r * (m : ℝ)) := by
          dsimp [f]
          refine mul_le_mul (mul_le_mul_of_nonneg_right hL (by positivity)) hY
            (dyadicStepMaxNorm_nonneg Y m ω) (by positivity)
      _ = (10 : ℝ) * (m : ℝ) * C * (((2 ^ m : ℕ) : ℝ) ^ (-δ) * (2 : ℝ) ^ (r * (m : ℝ))) := by
          ring
      _ = g m := by rw [hpow_eq]
  have hf_sum : Summable f := by
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun k ↦ hf_nonneg (k + N))
      (fun k ↦ htail_le (k + N) (Nat.le_add_left N k))
      ((summable_nat_add_iff N).mpr hg_sum)
  have htsum_le :
      (∑' m, f m) ≤ (∑ m ∈ range N, f m) + ∑' m, g m := by
    have hsplit := (Summable.sum_add_tsum_nat_add N hf_sum).symm
    have htail_tsum : (∑' k, f (k + N)) ≤ ∑' m, g m := by
      calc (∑' k, f (k + N))
          ≤ ∑' k, g (k + N) :=
            Summable.tsum_le_tsum (fun k ↦ htail_le (k + N) (Nat.le_add_left N k))
              ((summable_nat_add_iff N).mpr hf_sum)
              ((summable_nat_add_iff N).mpr hg_sum)
        _ ≤ (∑ m ∈ range N, g m) + ∑' k, g (k + N) :=
            le_add_of_nonneg_left (Finset.sum_nonneg fun m _ ↦ hg_nonneg m)
        _ = ∑' m, g m := Summable.sum_add_tsum_nat_add N hg_sum
    linarith
  refine ⟨hf_sum, fun n ↦ ⟨?_, htsum_le⟩⟩
  rcases n with _ | n
  · rw [kdeProcess_zero, norm_zero]
    exact tsum_nonneg hf_nonneg
  · have hn_mem : n + 1 ∈ Icc 1 (2 ^ (n + 1)) := by
      refine mem_Icc.mpr ⟨by omega, ?_⟩
      exact (Nat.lt_two_pow_self).le
    have hstep := (norm_kdeProcess_le_sum_dyadic h Y M hC hδ hh_nonneg hh_le (n + 1) hn_mem ω).2
    have hnorm := (norm_kdeProcess_le_sum_dyadic h Y M hC hδ hh_nonneg hh_le (n + 1) hn_mem ω).1
    exact (hnorm.trans hstep).trans (hf_sum.sum_le_tsum (range (n + 1)) fun m _ ↦ hf_nonneg m)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable [NormedSpace ℝ E] [MeasurableSpace E]

/-- Under the hypotheses of Theorem 1 ($\mathbb{E}[\|Y_1\|^{1/c}] < \infty$ for some
$0 < c < \delta$ and $0 \le h_n \le C n^{-\delta}$), the sequence
$(\|X_n(\omega)\|)_{n \in \mathbb{N}}$ is almost surely bounded above
(Section 3.6, line 302). -/
theorem ae_bddAbove_norm_kdeProcess
    {K : Measure E}
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {C δ c : ℝ} (hC : 0 ≤ C) (hc0 : 0 < c) (hcδ : c < δ)
    (hh_nonneg : ∀ k, 1 ≤ k → 0 ≤ h k)
    (hh_le : ∀ k, 1 ≤ k → h k ≤ C * (k : ℝ) ^ (-δ))
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K) :
    ∀ᵐ ω ∂P, BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h Y M n ω‖)) := by
  set r : ℝ := (c + δ) / 2
  have hcr : c < r := by dsimp [r]; linarith
  have hrδ : r < δ := by dsimp [r]; linarith
  have hδ0 : 0 ≤ δ := (hc0.trans hcδ).le
  filter_upwards [ae_eventually_notMem_eventA hM_meas hM_indep hM_law,
    ae_eventually_notMem_eventBStep hY_law hc0 hcr hK_moment] with ω hA hB
  rw [eventually_atTop] at hA hB
  rcases hA with ⟨N₁, hN₁⟩
  rcases hB with ⟨N₂, hN₂⟩
  set N := max N₁ N₂
  have hbound :=
    norm_kdeProcess_le_tsum_dyadic h Y M hC hδ0 hrδ hh_nonneg hh_le
      (N := N) (fun m hm ↦ hN₁ m ((le_max_left N₁ N₂).trans hm))
      (fun m hm ↦ hN₂ m ((le_max_right N₁ N₂).trans hm))
  refine ⟨∑' m : ℕ,
    (maxDescendantCount M (2 ^ m) ω : ℝ) *
      (C * ((2 ^ m : ℕ) : ℝ) ^ (-δ)) *
      dyadicStepMaxNorm Y m ω, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (hbound.2 n).1

/-- Probability-one form of `ae_bddAbove_norm_kdeProcess`:
$\mathbb{P}(\sup_{n \in \mathbb{N}} \|X_n\| < \infty) = 1$
(Section 2, Theorem 1 `\label{thm-kde-conv}`, line 148, and Section 3.6, line 302). -/
theorem prob_bddAbove_norm_kdeProcess_eq_one
    {K : Measure E}
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {C δ c : ℝ} (hC : 0 ≤ C) (hc0 : 0 < c) (hcδ : c < δ)
    (hh_nonneg : ∀ k, 1 ≤ k → 0 ≤ h k)
    (hh_le : ∀ k, 1 ≤ k → h k ≤ C * (k : ℝ) ^ (-δ))
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K) :
    P {ω : Ω | BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h Y M n ω‖))} = 1 :=
  prob_eq_one_of_ae
    (ae_bddAbove_norm_kdeProcess h Y M hM_meas hM_indep hY_law hM_law hC hc0 hcδ hh_nonneg hh_le
      hK_moment)

end GenealogyNormBounds

end Papers.arxiv_2605_14008
