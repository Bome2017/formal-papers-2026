module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amey Bhangale, Yezhou Zhang, "A
   4.509-Approximation Algorithm for Generalized Min Sum Set Cover", arXiv:2605.10031,
   https://arxiv.org/abs/2605.10031. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10031.Defs
public import Papers.arxiv_2605_10031.TailBound
public import Papers.arxiv_2605_10031.ConvexOpt
public import Papers.arxiv_2605_10031.IntegralBound
public import Papers.arxiv_2605_10031.RoundingExpectation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2.3: GMSSC Kernel Rounding Analysis (Lemmas 2.3, 2.7 and Theorem 1.1)

This module completes the analysis of Algorithm 1 (`kernelAlphaPointRounding`) for Generalized Min
Sum Set Cover with the kernel `K(t, t') = (β / t) · 1[1 ≤ t' ≤ t]` (`gmsscKernel β`) from
Amey Bhangale and Yezhou Zhang, *"A 4.509-Approximation Algorithm for Generalized Min Sum Set
Cover"* (`arXiv:2605.10031`):

## Main results

- `gmsscKernel_row_sum`, `gmssc_kc_step`, `gmsscGamma_le_prefixLt_zE`: kernel row-sum,
  stepwise Knapsack Cover inequalities, and harmonic-to-logarithm lower bound `z_{e,<t} ≥ γ_t`.
- `lemma_E_cov_tau_and_c_z`: **Lemma 2.3**, proving
  `c_z(e) ≤ e^{1/β} (1 + e^{-1} / (β - 1)) c_x(e)` via multi-KC gap accumulation,
  `multiJumpEnv`, `lemma_max_point`, and `multiJumpEnv_integral_le`.
- `lemma_E_cov_sigma_and_E_cov_tau`: **Lemma 2.7**:
  `E[Cov_σ(e)] ≤ β c_z(e)` and `E[Cov_τ(e)] ≤ c_z(e)`.
- `gmssc_approx_of_lp_param`, `gmssc_approx_of_lp`, and `thm_main`:
  **Theorem 1.1**: Algorithm 1 with `β = 2.043` (`betaGMSSC`) achieves a
  `4.509`-approximation for Generalized Min Sum Set Cover relative to both the KC LP relaxation
  and the optimal integral cover time.
-/

public section

namespace Papers.arxiv_2605_10031

open MeasureTheory Set Filter
open scoped BigOperators

/-! ### GMSSC Kernel Identities, KC Inequalities, and Logarithmic Lower Bound -/

/-- Exact row sum `(K 1)_t = ∑_{s=1}^t gmsscKernel β t s = β` for `t ≥ 1` (`main.tex:640`). -/
theorem gmsscKernel_row_sum (β : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ s ∈ Finset.Icc 1 t, gmsscKernel β t s = β := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hterm : ∀ s ∈ Finset.Icc 1 t, gmsscKernel β t s = β / (t : ℝ) := fun s hs ↦ by
    have hmem := Finset.mem_Icc.mp hs
    exact gmsscKernel_of_mem hmem.1 hmem.2
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
    show t + 1 - 1 = t by omega]
  field_simp [ne_of_gt ht_pos]

private lemma kernelApply_gmsscKernel (β : ℝ) (f : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q) :
    kernelApply (gmsscKernel β) f q = (β / (q : ℝ)) * prefixLe f q := by
  rw [kernelApply_of_pos hq, prefixLe_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hmem := Finset.mem_Icc.mp hs
  rw [gmsscKernel_of_mem hmem.1 hmem.2]

private lemma gmssc_kc_step {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {β : ℝ} (hβ : 0 ≤ β) (e : E) (q : ℕ)
    {S : Finset V} (hS : S ⊆ H.edge e) (hcard : S.card < H.req e) :
    ((H.req e - S.card : ℕ) : ℝ) * zE (gmsscKernel β) u e q ≤
      ∑ v ∈ H.edge e \ S, zV (gmsscKernel β) x v q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [zE_eq_kernelApply, zV_eq_kernelApply, kernelApply_zero]
  · simp only [zE_eq_kernelApply, zV_eq_kernelApply, kernelApply_gmsscKernel β _ hq]
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm _ (β / (q : ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (kc_prefixLe hLP e q hS hcard) (by positivity)

private lemma gmssc_kc_Ico {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {β : ℝ} (hβ : 0 ≤ β) (e : E) (a b : ℕ)
    {S : Finset V} (hS : S ⊆ H.edge e) (hcard : S.card < H.req e) :
    ((H.req e - S.card : ℕ) : ℝ) * ∑ q ∈ Finset.Ico a b, zE (gmsscKernel β) u e q ≤
      ∑ v ∈ H.edge e \ S, ∑ q ∈ Finset.Ico a b, zV (gmsscKernel β) x v q := by
  rw [Finset.mul_sum, Finset.sum_comm]
  exact Finset.sum_le_sum fun q _ ↦ gmssc_kc_step hLP hβ e q hS hcard

private lemma gmssc_kc_prefixLt {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {β : ℝ} (hβ : 0 ≤ β) (e : E) (t : ℕ)
    {S : Finset V} (hS : S ⊆ H.edge e) (hcard : S.card < H.req e) :
    ((H.req e - S.card : ℕ) : ℝ) * prefixLt (zE (gmsscKernel β) u e) t ≤
      ∑ v ∈ H.edge e \ S, prefixLt (zV (gmsscKernel β) x v) t :=
  gmssc_kc_Ico hLP hβ e 1 t hS hcard

private lemma gmssc_kc_prefixLe {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {β : ℝ} (hβ : 0 ≤ β) (e : E) (t : ℕ)
    {S : Finset V} (hS : S ⊆ H.edge e) (hcard : S.card < H.req e) :
    ((H.req e - S.card : ℕ) : ℝ) * prefixLe (zE (gmsscKernel β) u e) t ≤
      ∑ v ∈ H.edge e \ S, prefixLe (zV (gmsscKernel β) x v) t := by
  simp only [prefixLe_eq_prefixLt_succ]
  exact gmssc_kc_prefixLt hLP hβ e (t + 1) hS hcard

private lemma log_div_le_harmonic {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) :
    Real.log ((t : ℝ) / (s : ℝ)) ≤ ∑ q ∈ Finset.Ico s t, (1 : ℝ) / (q : ℝ) := by
  induction t, hst using Nat.le_induction with
  | base =>
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    simp [div_self (ne_of_gt hs_pos)]
  | succ k hsk ih =>
    rw [Finset.sum_Ico_succ_top hsk]
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hstep : Real.log (((k + 1 : ℕ) : ℝ) / (s : ℝ)) - Real.log ((k : ℝ) / (s : ℝ)) ≤
        1 / (k : ℝ) := by
      have hdiv : (((k + 1 : ℕ) : ℝ) / (s : ℝ)) = ((k : ℝ) / (s : ℝ)) * (1 + 1 / (k : ℝ)) := by
        push_cast; field_simp [ne_of_gt hs_pos, ne_of_gt hk_pos]
      rw [hdiv, Real.log_mul (ne_of_gt (div_pos hk_pos hs_pos)) (by positivity)]
      have hlog := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (k : ℝ))
      linarith
    linarith

/-- Continuous logarithmic lower bound
`γ(x) = β ∑_{i=0}^{N-1} a_i max(0, ln(x / (i + 1)))` (`main.tex:372`). -/
@[expose]
noncomputable def gmsscGamma (N : ℕ) (β : ℝ) (a : Fin N → ℝ) (x : ℝ) : ℝ :=
  β * ∑ i : Fin N, a i * max 0 (Real.log (x / ((i.val + 1 : ℕ) : ℝ)))

private lemma gmsscGamma_le_prefixLt_zE {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {β : ℝ} (hβ : 0 ≤ β) (e : E) {t : ℕ} (ht : 1 ≤ t) :
    gmsscGamma (Fintype.card V) β (fun i ↦ edgeIncr u e (i.val + 1)) (t : ℝ) ≤
      prefixLt (zE (gmsscKernel β) u e) t := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hswap : prefixLt (zE (gmsscKernel β) u e) t =
      β * ∑ s ∈ Finset.Ico 1 t, edgeIncr u e s * ∑ q ∈ Finset.Ico s t, (1 : ℝ) / (q : ℝ) := by
    rw [prefixLt_eq_sum]
    simp_rw [zE_eq_kernelApply]
    have h1 : ∑ q ∈ Finset.Ico 1 t, kernelApply (gmsscKernel β) (edgeIncr u e) q =
        ∑ q ∈ Finset.Ico 1 t, ∑ s ∈ Finset.Ico 1 t,
          if s ≤ q then (β / (q : ℝ)) * edgeIncr u e s else 0 := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
      have hqt : q < t := (Finset.mem_Ico.mp hq).2
      rw [kernelApply_of_pos hq1, ← Finset.sum_filter]
      have hfilt : (Finset.Ico 1 t).filter (fun s ↦ s ≤ q) = Finset.Icc 1 q := by
        ext s; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]; omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hmem := Finset.mem_Icc.mp hs
      rw [gmsscKernel_of_mem hmem.1 hmem.2]
    rw [h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Ico 1 t).filter (fun q ↦ s ≤ q) = Finset.Ico s t := by
      ext q; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hswap, gmsscGamma]
  refine mul_le_mul_of_nonneg_left ?_ hβ
  -- Convert `∑ i : Fin N` to `∑ s ∈ Icc 1 N`.
  have hfin_eq : ∑ i : Fin (Fintype.card V),
      edgeIncr u e (i.val + 1) * max 0 (Real.log ((t : ℝ) / ((i.val + 1 : ℕ) : ℝ))) =
      ∑ s ∈ Finset.Icc 1 (Fintype.card V),
        edgeIncr u e s * max 0 (Real.log ((t : ℝ) / (s : ℝ))) := by
    refine Finset.sum_bij (fun i _ ↦ i.val + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _; simp only [Finset.mem_Icc]; omega
    · intro i _ j _ h; exact Fin.ext (by omega)
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      exact ⟨⟨s - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  rw [hfin_eq]
  have hfilt_eq : ∑ s ∈ Finset.Icc 1 (Fintype.card V),
        edgeIncr u e s * max 0 (Real.log ((t : ℝ) / (s : ℝ))) =
      ∑ s ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun s ↦ s < t),
        edgeIncr u e s * Real.log ((t : ℝ) / (s : ℝ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    split_ifs with hlt
    · have hge1 : 1 ≤ (t : ℝ) / (s : ℝ) :=
        (one_le_div hs_pos).mpr (by exact_mod_cast (le_of_lt hlt))
      rw [max_eq_right (Real.log_nonneg hge1)]
    · have hle1 : (t : ℝ) / (s : ℝ) ≤ 1 :=
        (div_le_one hs_pos).mpr (by exact_mod_cast (not_lt.mp hlt))
      rw [max_eq_left (Real.log_nonpos (le_of_lt (div_pos ht_pos hs_pos)) hle1), mul_zero]
  rw [hfilt_eq]
  have hsub_eq : ∑ s ∈ (Finset.Icc 1 (Fintype.card V)).filter (fun s ↦ s < t),
        edgeIncr u e s * Real.log ((t : ℝ) / (s : ℝ)) =
      ∑ s ∈ Finset.Ico 1 t, edgeIncr u e s * Real.log ((t : ℝ) / (s : ℝ)) := by
    refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ ↦ rfl)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hs ⊢
      exact ⟨hs.1.1, hs.2⟩
    · intro s hs
      simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_filter, Finset.mem_Icc, not_and] at hs
      have hgt : Fintype.card V < s := by
        by_contra hle; push Not at hle; exact hs.2 ⟨hs.1.1, hle⟩ hs.1.2
      rw [edgeIncr_support hLP.toLPFeasible e hgt, zero_mul]
  rw [hsub_eq]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  have hs1 : 1 ≤ s := (Finset.mem_Ico.mp hs).1
  have hst : s ≤ t := le_of_lt (Finset.mem_Ico.mp hs).2
  exact mul_le_mul_of_nonneg_left (log_div_le_harmonic hs1 hst) (edgeIncr_nonneg hLP e s)

/-! ### Existence of `t*`, Monotonicity of `γ`, and Vertex Saturation Ordering -/

private lemma gmsscGamma_mono {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {a : Fin N → ℝ} (ha0 : ∀ i, 0 ≤ a i) :
    MonotoneOn (gmsscGamma N β a) (Set.Ici 1) := by
  intro x hx y hy hxy
  dsimp [gmsscGamma]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hβ
  have hi_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
  have hlog : Real.log (x / ((i.val + 1 : ℕ) : ℝ)) ≤ Real.log (y / ((i.val + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (div_pos (by linarith [show (1 : ℝ) ≤ x from hx]) hi_pos)
      (div_le_div_of_nonneg_right hxy (le_of_lt hi_pos))
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hlog) (ha0 i)

private lemma gmsscGamma_ge_log_div_card {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 ≤ β)
    {a : Fin N → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = 1) {x : ℝ} (hx : (N : ℝ) ≤ x) :
    β * Real.log (x / (N : ℝ)) ≤ gmsscGamma N β a x := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hx_pos : 0 < x := lt_of_lt_of_le hN_pos hx
  dsimp [gmsscGamma]
  rw [← mul_one (Real.log (x / (N : ℝ))), ← ha_sum, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hβ
  have hi_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
  have hi_le : ((i.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.isLt
  have hlog_le : Real.log (x / (N : ℝ)) ≤ Real.log (x / ((i.val + 1 : ℕ) : ℝ)) :=
    Real.log_le_log (div_pos hx_pos hN_pos)
      (div_le_div_of_nonneg_left (le_of_lt hx_pos) hi_pos hi_le)
  rw [mul_comm (Real.log _)]
  exact mul_le_mul_of_nonneg_left (le_trans hlog_le (le_max_right _ _)) (ha0 i)

private lemma exists_tStar {N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β)
    {a : Fin N → ℝ} (ha0 : ∀ i, 0 ≤ a i) (ha_sum : ∑ i, a i = 1) :
    ∃ tStar : ℝ, 1 ≤ tStar ∧ gmsscGamma N β a tStar = 1 ∧
      β * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ((i.val + 1 : ℕ) : ℝ) ≤ tStar),
        a i * Real.log (tStar / ((i.val + 1 : ℕ) : ℝ)) = 1 ∧
      StrictMonoOn (gmsscGamma N β a) (Set.Ici tStar) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  let B : ℝ := (N : ℝ) * Real.exp (1 / β)
  have hB_geN : (N : ℝ) ≤ B := by
    have h1 : 1 ≤ Real.exp (1 / β) := Real.one_le_exp (by positivity)
    dsimp [B]; nlinarith
  have hB1 : 1 ≤ B := le_trans hN1 hB_geN
  have hcont : ContinuousOn (gmsscGamma N β a) (Set.Icc 1 B) := by
    refine ContinuousOn.mul continuousOn_const ?_
    have hterm : ∀ i : Fin N, ContinuousOn
        (fun x ↦ a i * max 0 (Real.log (x / ((i.val + 1 : ℕ) : ℝ)))) (Set.Icc 1 B) := fun i ↦ by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.sup continuousOn_const ?_)
      have hi_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
      exact ContinuousOn.log (continuousOn_id.div_const _) fun x hx ↦
        ne_of_gt (div_pos (by linarith [hx.1]) hi_pos)
    have hsum : ∀ s : Finset (Fin N), ContinuousOn
        (fun x ↦ ∑ i ∈ s, a i * max 0 (Real.log (x / ((i.val + 1 : ℕ) : ℝ)))) (Set.Icc 1 B) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty =>
        simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 1 B))
      | insert j s hj ih =>
        have hrew :
            (fun x ↦ ∑ i ∈ insert j s, a i * max 0 (Real.log (x / ((i.val + 1 : ℕ) : ℝ)))) =
            fun x ↦ a j * max 0 (Real.log (x / ((j.val + 1 : ℕ) : ℝ))) +
              ∑ i ∈ s, a i * max 0 (Real.log (x / ((i.val + 1 : ℕ) : ℝ))) := by
          ext x; exact Finset.sum_insert hj
        rw [hrew]
        exact (hterm j).add ih
    exact hsum Finset.univ
  have hval1 : gmsscGamma N β a 1 = 0 := by
    dsimp [gmsscGamma]
    have h0 : ∀ i : Fin N, a i * max 0 (Real.log (1 / ((i.val + 1 : ℕ) : ℝ))) = 0 := fun i ↦ by
      have hi1 : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.val
      have hnp : Real.log (1 / ((i.val + 1 : ℕ) : ℝ)) ≤ 0 :=
        Real.log_nonpos (by positivity) ((div_le_one (by linarith)).mpr hi1)
      rw [max_eq_left hnp, mul_zero]
    rw [Finset.sum_eq_zero fun i _ ↦ h0 i, mul_zero]
  have hvalB : 1 ≤ gmsscGamma N β a B := by
    have h := gmsscGamma_ge_log_div_card hN (le_of_lt hβ) ha0 ha_sum hB_geN
    have hdiv : B / (N : ℝ) = Real.exp (1 / β) := by
      dsimp [B]; field_simp [ne_of_gt hN_pos]
    rw [hdiv, Real.log_exp, mul_one_div_cancel (ne_of_gt hβ)] at h
    exact h
  have hmem : (1 : ℝ) ∈ Set.Icc (gmsscGamma N β a 1) (gmsscGamma N β a B) := by
    rw [hval1]; exact ⟨zero_le_one, hvalB⟩
  obtain ⟨tStar, htStar_mem, htStar_eq⟩ := intermediate_value_Icc hB1 hcont hmem
  have htStar1 : 1 ≤ tStar := htStar_mem.1
  have htStar_pos : 0 < tStar := by linarith
  have hfilt_eq : gmsscGamma N β a tStar =
      β * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ((i.val + 1 : ℕ) : ℝ) ≤ tStar),
        a i * Real.log (tStar / ((i.val + 1 : ℕ) : ℝ)) := by
    dsimp [gmsscGamma]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
    split_ifs with hle
    · rw [max_eq_right (Real.log_nonneg ((one_le_div hi_pos).mpr hle))]
    · rw [max_eq_left (Real.log_nonpos (le_of_lt (div_pos htStar_pos hi_pos))
        ((div_le_one hi_pos).mpr (le_of_lt (not_le.mp hle)))), mul_zero]
  -- Extract a witness index `i₀` with `a i₀ > 0` and `i₀ + 1 < tStar` for strict monotonicity.
  have hstrict : StrictMonoOn (gmsscGamma N β a) (Set.Ici tStar) := by
    have hex_pos : ∃ i₀ : Fin N, 0 < a i₀ * max 0 (Real.log (tStar / ((i₀.val + 1 : ℕ) : ℝ))) := by
      by_contra hnone
      push Not at hnone
      have hsum_le : ∑ i : Fin N,
          a i * max 0 (Real.log (tStar / ((i.val + 1 : ℕ) : ℝ))) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hnone i
      have : gmsscGamma N β a tStar ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hβ) hsum_le
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_pos
    have ha_i₀ : 0 < a i₀ := by
      by_contra hle; push Not at hle
      have : a i₀ = 0 := le_antisymm hle (ha0 i₀)
      rw [this, zero_mul] at hi₀; linarith
    have hlog_i₀ : 0 < Real.log (tStar / ((i₀.val + 1 : ℕ) : ℝ)) := by
      by_contra hle; push Not at hle
      rw [max_eq_left hle, mul_zero] at hi₀; linarith
    have hi₀_pos : (0 : ℝ) < ((i₀.val + 1 : ℕ) : ℝ) := by positivity
    have hi₀_lt : ((i₀.val + 1 : ℕ) : ℝ) < tStar := by
      have hgt1 : 1 < tStar / ((i₀.val + 1 : ℕ) : ℝ) :=
        (Real.log_pos_iff (by positivity)).mp hlog_i₀
      exact (one_lt_div hi₀_pos).mp hgt1
    intro x hx y hy hxy
    dsimp [gmsscGamma]
    refine mul_lt_mul_of_pos_left ?_ hβ
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hi_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
      have hlog : Real.log (x / ((i.val + 1 : ℕ) : ℝ)) ≤ Real.log (y / ((i.val + 1 : ℕ) : ℝ)) :=
        Real.log_le_log (div_pos (lt_of_lt_of_le htStar_pos hx) hi_pos)
          (div_le_div_of_nonneg_right (le_of_lt hxy) (le_of_lt hi_pos))
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hlog) (ha0 i)
    · have hlog_lt : Real.log (x / ((i₀.val + 1 : ℕ) : ℝ)) <
          Real.log (y / ((i₀.val + 1 : ℕ) : ℝ)) :=
        Real.log_lt_log (div_pos (lt_of_lt_of_le htStar_pos hx) hi₀_pos)
          (div_lt_div_of_pos_right hxy hi₀_pos)
      have hlog_x : 0 ≤ Real.log (x / ((i₀.val + 1 : ℕ) : ℝ)) :=
        Real.log_nonneg ((one_le_div hi₀_pos).mpr (le_trans (le_of_lt hi₀_lt) hx))
      have hlog_y : 0 ≤ Real.log (y / ((i₀.val + 1 : ℕ) : ℝ)) := le_trans hlog_x (le_of_lt hlog_lt)
      rw [max_eq_right hlog_x, max_eq_right hlog_y]
      exact mul_lt_mul_of_pos_left hlog_lt ha_i₀
  exact ⟨tStar, htStar1, htStar_eq, by rw [← hfilt_eq, htStar_eq], hstrict⟩

/-- Earliest 1-based time `t` at which `prefixLe z t ≥ 1`, or `⊤` if never reached. -/
private noncomputable def satTime (z : ℕ → ℝ) : WithTop ℕ := by
  classical
  exact if h : ∃ t : ℕ, 1 ≤ t ∧ 1 ≤ prefixLe z t then (Nat.find h : ℕ) else ⊤

private lemma satTime_le_coe_iff {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) {t : ℕ} (ht : 1 ≤ t) :
    satTime z ≤ (t : WithTop ℕ) ↔ 1 ≤ prefixLe z t := by
  classical
  simp only [satTime]
  split_ifs with h
  · constructor
    · intro hle
      exact le_trans (Nat.find_spec h).2 (prefixLe_mono hz (WithTop.coe_le_coe.mp hle))
    · intro h1
      exact WithTop.coe_le_coe.mpr (Nat.find_min' h ⟨ht, h1⟩)
  · constructor
    · intro htop; exact absurd htop (not_le_of_gt (WithTop.coe_lt_top _))
    · intro h1; exact absurd ⟨t, ht, h1⟩ h

private lemma satTime_lt_coe_imp_one_le_prefixLt {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) {t : ℕ}
    (hlt : satTime z < (t : WithTop ℕ)) :
    1 ≤ prefixLt z t := by
  classical
  simp only [satTime] at hlt
  split_ifs at hlt with h
  · have hnat : Nat.find h < t := WithTop.coe_lt_coe.mp hlt
    have h1 := (Nat.find_spec h).2
    rw [prefixLe_eq_prefixLt_succ] at h1
    exact le_trans h1 (prefixLt_mono hz (by omega))
  · exact absurd hlt (not_lt_of_ge le_top)

private lemma coe_le_satTime_imp_prefixLt_lt_one {z : ℕ → ℝ} (hz : ∀ t, 0 ≤ z t) {t : ℕ}
    (ht : 1 ≤ t) (hle : (t : WithTop ℕ) ≤ satTime z) :
    prefixLt z t < 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · simp [prefixLt_one]
  · by_contra hge
    push Not at hge
    have hle' : 1 ≤ prefixLe z (t - 1) := by
      rwa [prefixLe_eq_prefixLt_succ, show t - 1 + 1 = t by omega]
    have hsat := (satTime_le_coe_iff hz (by omega : 1 ≤ t - 1)).mpr hle'
    have hlt : ((t - 1 : ℕ) : WithTop ℕ) < (t : WithTop ℕ) :=
      WithTop.coe_lt_coe.mpr (by omega : t - 1 < t)
    exact not_le_of_gt (lt_of_le_of_lt hsat hlt) hle

private lemma satTime_eq_coe_pos {z : ℕ → ℝ} {s : ℕ} (hs : satTime z = (s : WithTop ℕ)) :
    1 ≤ s := by
  classical
  simp only [satTime] at hs
  split_ifs at hs with h
  · have hval : Nat.find h = s := WithTop.coe_eq_coe.mp hs
    rw [← hval]; exact (Nat.find_spec h).1
  · exact absurd hs WithTop.top_ne_coe

private lemma card_pos_of_edge {V E : Type*} [Fintype V] (H : GMSSCInstance V E) (e : E) :
    1 ≤ Fintype.card V := by
  have h1 := H.req_pos e
  have h2 := H.req_le_card e
  have h3 : (H.edge e).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

private lemma sum_fin_edgeIncr_eq_one {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u) (e : E) :
    ∑ i : Fin (Fintype.card V), edgeIncr u e (i.val + 1) = 1 := by
  rw [← sum_edgeIncr_eq_one hLP e]
  refine Finset.sum_bij (fun i _ ↦ i.val + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _; simp only [Finset.mem_Icc]; omega
  · intro i _ j _ heq; exact Fin.ext (by omega)
  · intro s hs
    simp only [Finset.mem_Icc] at hs
    exact ⟨⟨s - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩

/-- Greedy construction of the `k = H.req e` earliest-saturating distinct vertices of `H.edge e`,
all with finite saturation times `1 ≤ T 0 ≤ T 1 ≤ … ≤ T (k - 1)`. -/
private lemma exists_sat_ordering {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {β : ℝ} (hβ : 0 < β) (e : E) :
    ∃ (q : Fin (H.req e) → V) (T : Fin (H.req e) → ℕ),
      (∀ r, q r ∈ H.edge e) ∧
      Function.Injective q ∧
      (∀ r, satTime (zV (gmsscKernel β) x (q r)) = (T r : WithTop ℕ)) ∧
      Monotone T ∧
      (∀ (r : Fin (H.req e)) (v : V), v ∈ H.edge e →
        (∀ r' : Fin (H.req e), r'.val < r.val → v ≠ q r') →
        (T r : WithTop ℕ) ≤ satTime (zV (gmsscKernel β) x v)) := by
  have hzV_nn : ∀ v t, 0 ≤ zV (gmsscKernel β) x v t := fun v t ↦
    kernelApply_nonneg (gmsscKernel_nonneg (le_of_lt hβ)) (hLP.x_nonneg v) t
  have hN_pos : 1 ≤ Fintype.card V := card_pos_of_edge H e
  have ha0 : ∀ i : Fin (Fintype.card V), 0 ≤ edgeIncr u e (i.val + 1) :=
    fun _ ↦ edgeIncr_nonneg hLP e _
  have ha_sum : ∑ i : Fin (Fintype.card V), edgeIncr u e (i.val + 1) = 1 :=
    sum_fin_edgeIncr_eq_one hLP e
  let N := Fintype.card V
  let a : Fin N → ℝ := fun i ↦ edgeIncr u e (i.val + 1)
  -- For any `Q ⊆ H.edge e` with `|Q| < H.req e`, some `v ∈ H.edge e \ Q` has finite `satTime`.
  have hexists_fin : ∀ Q : Finset V, Q ⊆ H.edge e → Q.card < H.req e →
      ∃ v ∈ H.edge e \ Q, satTime (zV (gmsscKernel β) x v) < ⊤ := by
    intro Q hQ hQcard
    let R := H.edge e \ Q
    have hRcard : 0 < R.card := by
      have h1 := Finset.card_sdiff_add_card_eq_card hQ
      have h2 := H.req_le_card e
      dsimp [R]; omega
    have hRne : R.Nonempty := Finset.card_pos.mp hRcard
    -- Choose `t` large enough that `gmsscGamma N β a (t + 1) ≥ R.card`.
    let t : ℕ := max N (Nat.ceil ((N : ℝ) * Real.exp ((R.card : ℝ) / β)))
    have ht1 : 1 ≤ t := le_trans hN_pos (le_max_left _ _)
    have ht_ge : (N : ℝ) * Real.exp ((R.card : ℝ) / β) ≤ ((t + 1 : ℕ) : ℝ) := by
      have h1 : (N : ℝ) * Real.exp ((R.card : ℝ) / β) ≤ (t : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right N _)
      push_cast; linarith
    have hN_le : (N : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ (t : ℝ) := by exact_mod_cast le_max_left N _
      push_cast; linarith
    have hγ_ge : (R.card : ℝ) ≤ gmsscGamma N β a ((t + 1 : ℕ) : ℝ) := by
      have h1 := gmsscGamma_ge_log_div_card hN_pos (le_of_lt hβ) ha0 ha_sum hN_le
      have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hdiv : Real.exp ((R.card : ℝ) / β) ≤ ((t + 1 : ℕ) : ℝ) / (N : ℝ) :=
        (le_div_iff₀ hN_rpos).mpr (by linarith)
      have hlog : (R.card : ℝ) / β ≤ Real.log (((t + 1 : ℕ) : ℝ) / (N : ℝ)) := by
        rw [← Real.log_exp ((R.card : ℝ) / β)]
        exact Real.log_le_log (Real.exp_pos _) hdiv
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hβ)
      rw [mul_div_cancel₀ _ (ne_of_gt hβ)] at hmul
      exact le_trans hmul h1
    have hkc := gmssc_kc_prefixLe hLP (le_of_lt hβ) e t hQ hQcard
    have hcoeff : (1 : ℝ) ≤ ((H.req e - Q.card : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ H.req e - Q.card)
    have hsum_ge : (R.card : ℝ) ≤ ∑ v ∈ R, prefixLe (zV (gmsscKernel β) x v) t := by
      have hzE_ge : gmsscGamma N β a ((t + 1 : ℕ) : ℝ) ≤ prefixLe (zE (gmsscKernel β) u e) t := by
        rw [prefixLe_eq_prefixLt_succ]
        exact gmsscGamma_le_prefixLt_zE hLP (le_of_lt hβ) e (by omega)
      have hγ_nn : 0 ≤ gmsscGamma N β a ((t + 1 : ℕ) : ℝ) :=
        le_trans (Nat.cast_nonneg _) hγ_ge
      calc (R.card : ℝ) ≤ gmsscGamma N β a ((t + 1 : ℕ) : ℝ) := hγ_ge
        _ ≤ prefixLe (zE (gmsscKernel β) u e) t := hzE_ge
        _ = 1 * prefixLe (zE (gmsscKernel β) u e) t := (one_mul _).symm
        _ ≤ ((H.req e - Q.card : ℕ) : ℝ) * prefixLe (zE (gmsscKernel β) u e) t :=
            mul_le_mul_of_nonneg_right hcoeff (le_trans hγ_nn hzE_ge)
        _ ≤ ∑ v ∈ R, prefixLe (zV (gmsscKernel β) x v) t := hkc
    by_contra hall_top
    push Not at hall_top
    have hall_lt1 : ∀ v ∈ R, prefixLe (zV (gmsscKernel β) x v) t < 1 := fun v hv ↦ by
      by_contra hge1
      push Not at hge1
      have hle := (satTime_le_coe_iff (hzV_nn v) ht1).mpr hge1
      exact not_lt_of_ge (hall_top v hv) (lt_of_le_of_lt hle (WithTop.coe_lt_top t))
    have hsum_lt : ∑ v ∈ R, prefixLe (zV (gmsscKernel β) x v) t < (R.card : ℝ) := by
      calc ∑ v ∈ R, prefixLe (zV (gmsscKernel β) x v) t
          < ∑ _v ∈ R, (1 : ℝ) := Finset.sum_lt_sum_of_nonempty hRne hall_lt1
        _ = (R.card : ℝ) := by simp
    linarith
  -- Inductively build prefixes of length `m ≤ H.req e`.
  suffices hbuild : ∀ m : ℕ, m ≤ H.req e →
      ∃ (q : Fin m → V) (T : Fin m → ℕ),
        (∀ r, q r ∈ H.edge e) ∧
        Function.Injective q ∧
        (∀ r, satTime (zV (gmsscKernel β) x (q r)) = (T r : WithTop ℕ)) ∧
        Monotone T ∧
        (∀ (r : Fin m) (v : V), v ∈ H.edge e →
          (∀ r' : Fin m, r'.val < r.val → v ≠ q r') →
          (T r : WithTop ℕ) ≤ satTime (zV (gmsscKernel β) x v)) from
    hbuild (H.req e) le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, Fin.elim0, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r,
      fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  | succ m ih =>
    intro hm
    obtain ⟨q, T, hq_mem, hq_inj, hq_sat, hT_mono, hT_min⟩ := ih (by omega)
    let Q : Finset V := Finset.univ.image q
    have hQ_sub : Q ⊆ H.edge e := by
      intro v hv
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
      exact hq_mem r
    have hQ_card : Q.card = m := by
      rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
    have hRne : (H.edge e \ Q).Nonempty := by
      have h1 := Finset.card_sdiff_add_card_eq_card hQ_sub
      have h2 := H.req_le_card e
      exact Finset.card_pos.mp (by omega)
    obtain ⟨v_min, hv_mem, hv_min⟩ :=
      Finset.exists_min_image (H.edge e \ Q) (fun v ↦ satTime (zV (gmsscKernel β) x v)) hRne
    obtain ⟨w_fin, hw_mem, hw_lt⟩ := hexists_fin Q hQ_sub (by omega)
    have hv_lt : satTime (zV (gmsscKernel β) x v_min) < ⊤ :=
      lt_of_le_of_lt (hv_min w_fin hw_mem) hw_lt
    cases hsat_v : satTime (zV (gmsscKernel β) x v_min) with
    | top => rw [hsat_v] at hv_lt; exact absurd hv_lt (lt_irrefl _)
    | coe t_min =>
      let q' : Fin (m + 1) → V := Fin.snoc q v_min
      let T' : Fin (m + 1) → ℕ := Fin.snoc T t_min
      refine ⟨q', T', ?_, ?_, ?_, ?_, ?_⟩
      · intro r
        refine Fin.lastCases ?_ (fun i ↦ ?_) r
        · simp only [q', Fin.snoc_last]; exact (Finset.mem_sdiff.mp hv_mem).1
        · simp only [q', Fin.snoc_castSucc]; exact hq_mem i
      · intro r₁ r₂ h
        induction r₁ using Fin.lastCases with
        | last =>
          induction r₂ using Fin.lastCases with
          | last => rfl
          | cast i₂ =>
            simp only [q', Fin.snoc_last, Fin.snoc_castSucc] at h
            have hv_not : v_min ∉ Q := (Finset.mem_sdiff.mp hv_mem).2
            exact absurd (h ▸ Finset.mem_image_of_mem q (Finset.mem_univ i₂)) hv_not
        | cast i₁ =>
          induction r₂ using Fin.lastCases with
          | last =>
            simp only [q', Fin.snoc_last, Fin.snoc_castSucc] at h
            have hv_not : v_min ∉ Q := (Finset.mem_sdiff.mp hv_mem).2
            exact absurd (h.symm ▸ Finset.mem_image_of_mem q (Finset.mem_univ i₁)) hv_not
          | cast i₂ =>
            simp only [q', Fin.snoc_castSucc] at h
            exact congrArg Fin.castSucc (hq_inj h)
      · intro r
        induction r using Fin.lastCases with
        | last => simpa [q', T'] using hsat_v
        | cast i => simpa [q', T'] using hq_sat i
      · intro r₁ r₂ hle
        induction r₁ using Fin.lastCases with
        | last =>
          have hr₂ : r₂ = Fin.last m := le_antisymm (Fin.le_last r₂) hle
          subst hr₂; exact le_rfl
        | cast i₁ =>
          induction r₂ using Fin.lastCases with
          | last =>
            simp only [T', Fin.snoc_castSucc, Fin.snoc_last]
            have hcmp := hT_min i₁ v_min (Finset.mem_sdiff.mp hv_mem).1 fun r' _ ↦ by
              intro heq
              exact (Finset.mem_sdiff.mp hv_mem).2
                (heq ▸ Finset.mem_image_of_mem q (Finset.mem_univ r'))
            rw [hsat_v] at hcmp
            exact WithTop.coe_le_coe.mp hcmp
          | cast i₂ =>
            simp only [T', Fin.snoc_castSucc]
            exact hT_mono (Fin.castSucc_le_castSucc_iff.mp hle)
      · intro r v hv hne
        induction r using Fin.lastCases with
        | last =>
          simp only [T', Fin.snoc_last]
          have hv_sdiff : v ∈ H.edge e \ Q := by
            refine Finset.mem_sdiff.mpr ⟨hv, fun hvQ ↦ ?_⟩
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvQ
            exact hne j.castSucc (by simp) (by simp [q'])
          exact le_trans (le_of_eq hsat_v.symm) (hv_min v hv_sdiff)
        | cast i =>
          simp only [T', Fin.snoc_castSucc]
          exact hT_min i v hv fun r' hr' ↦ by
            have := hne r'.castSucc (by simpa using hr')
            simpa [q'] using this

/-! ### Lemma 2.3 -/

/-- **Lemma 2.3**: for any normalized KC LP solution
`(x, u)` and GMSSC kernel parameter `β > 1` satisfying `exp 1 ≤ (2β - 1) / (β - 1)`,
`c_z(e) ≤ e^{1/β} (1 + e^{-1} / (β - 1)) c_x(e)`. -/
theorem lemma_E_cov_tau_and_c_z {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {β : ℝ} (hβ : 1 < β) (hE : Real.exp 1 ≤ (2 * β - 1) / (β - 1)) (e : E) :
    H.roundedEdgeCost (gmsscKernel β) x u e ≤
      Real.exp (1 / β) * (1 + Real.exp (-1) / (β - 1)) * lpEdgeCost (V := V) u e := by
  have hβ_pos : 0 < β := by linarith
  have hβ1_pos : 0 < β - 1 := by linarith
  have hzV_nn : ∀ v t, 0 ≤ zV (gmsscKernel β) x v t := fun v t ↦
    kernelApply_nonneg (gmsscKernel_nonneg (le_of_lt hβ_pos)) (hLP.x_nonneg v) t
  have hN_pos : 1 ≤ Fintype.card V := card_pos_of_edge H e
  let N := Fintype.card V
  let a : Fin N → ℝ := fun i ↦ edgeIncr u e (i.val + 1)
  have ha0 : ∀ i, 0 ≤ a i := fun i ↦ edgeIncr_nonneg hLP e _
  have ha_sum : ∑ i : Fin N, a i = 1 := sum_fin_edgeIncr_eq_one hLP e
  have hcost_eq : ∑ i : Fin N, ((i.val + 1 : ℕ) : ℝ) * a i = lpEdgeCost (V := V) u e := by
    rw [lpEdgeCost_eq_sum_mul_edgeIncr hLP.toLPFeasible e]
    refine Finset.sum_bij (fun i _ ↦ i.val + 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i _; simp only [Finset.mem_Icc]; omega
    · intro i _ j _ heq; exact Fin.ext (by omega)
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      exact ⟨⟨s - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
  have hcost_pos : 0 < lpEdgeCost (V := V) u e := by
    rw [← hcost_eq]
    have hge1 : 1 ≤ ∑ i : Fin N, ((i.val + 1 : ℕ) : ℝ) * a i := by
      rw [← ha_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi1 : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.val
      nlinarith [ha0 i]
    linarith
  -- Step 1: Fractional threshold `t* ≥ 1` with `γ(t*) = 1` and `t_e ≤ ⌊t*⌋`.
  obtain ⟨tStar, htStar1, htStar_γ, htStar_filt, hγ_strict⟩ :=
    exists_tStar hN_pos hβ_pos ha0 ha_sum
  let M : ℕ := Nat.floor tStar
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast htStar1)
  have htStar_lt_M1 : tStar < ((M + 1 : ℕ) : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one tStar
  have hreach_M : 1 ≤ prefixLe (zE (gmsscKernel β) u e) M := by
    rw [prefixLe_eq_prefixLt_succ]
    have h1 : 1 ≤ gmsscGamma N β a ((M + 1 : ℕ) : ℝ) := by
      rw [← htStar_γ]
      exact gmsscGamma_mono (le_of_lt hβ_pos) ha0 htStar1
        (le_trans htStar1 (le_of_lt htStar_lt_M1)) (le_of_lt htStar_lt_M1)
    exact le_trans h1 (gmsscGamma_le_prefixLt_zE hLP (le_of_lt hβ_pos) e (by omega))
  have hte_le_M : thresholdTime (gmsscKernel β) u e ≤ M :=
    thresholdTime_le hM1 hreach_M
  -- Step 2: Greedy saturation ordering of `k = H.req e` vertices of `e`.
  set k : ℕ := H.req e
  have hk1 : 1 ≤ k := H.req_pos e
  obtain ⟨q, T, hq_mem, hq_inj, hq_sat, hT_mono, hT_min⟩ := exists_sat_ordering hLP hβ_pos e
  -- Reindex jump times `T_idx i = T ⟨k - 1 - i, _⟩` and gaps `δ i` for `1 ≤ i < k`.
  let T_idx : ℕ → ℕ := fun i ↦ if h : 1 ≤ i ∧ i < k then T ⟨k - 1 - i, by omega⟩ else 1
  let δ : ℕ → ℝ := fun i ↦ if 1 ≤ i ∧ i < k then max 0 (gmsscGamma N β a (T_idx i : ℝ) - 1) else 0
  have hT_idx_pos : ∀ i, 1 ≤ T_idx i := fun i ↦ by
    dsimp [T_idx]
    split_ifs with h
    · exact satTime_eq_coe_pos (hq_sat ⟨k - 1 - i, by omega⟩)
    · exact le_rfl
  have hδ0 : ∀ j, 0 ≤ δ j := fun j ↦ by
    dsimp [δ]
    split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hδk : δ k = 0 := by simp [δ]
  have hδ_anti : ∀ j, 1 ≤ j → j < k → δ (j + 1) ≤ δ j := fun j hj1 hjk ↦ by
    by_cases hjk1 : j + 1 < k
    · simp only [δ, hj1, hjk, show 1 ≤ j + 1 by omega, hjk1, and_self, ↓reduceIte]
      have hT_le : T_idx (j + 1) ≤ T_idx j := by
        simp only [T_idx, hj1, hjk, show 1 ≤ j + 1 by omega, hjk1, and_self, ↓reduceDIte]
        exact hT_mono (Fin.mk_le_mk.mpr (by omega))
      have hγ_le : gmsscGamma N β a (T_idx (j + 1) : ℝ) ≤ gmsscGamma N β a (T_idx j : ℝ) :=
        gmsscGamma_mono (le_of_lt hβ_pos) ha0
          (show (1 : ℝ) ≤ (T_idx (j + 1) : ℝ) by exact_mod_cast hT_idx_pos (j + 1))
          (show (1 : ℝ) ≤ (T_idx j : ℝ) by exact_mod_cast hT_idx_pos j)
          (by exact_mod_cast hT_le)
      exact max_le_max le_rfl (by linarith)
    · have heq : j + 1 = k := by omega
      rw [heq, hδk]; exact hδ0 j
  -- Define prefix sets `Q i = {q r | r.val < k - i}` (`|Q i| = k - i`) for `1 ≤ i ≤ k`.
  let Q : ℕ → Finset V := fun i ↦
    (Finset.univ.filter fun r : Fin k ↦ r.val < k - i).image q
  have hQ_sub : ∀ i, Q i ⊆ H.edge e := fun i v hv ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
    exact hq_mem r
  have hQ_card : ∀ i, i ≤ k → (Q i).card = k - i := fun i hi ↦ by
    rw [Finset.card_image_of_injective _ hq_inj]
    have hbij : (Finset.univ.filter fun r : Fin k ↦ r.val < k - i).card =
        (Finset.range (k - i)).card := by
      refine Finset.card_bij (fun r _ ↦ r.val) ?_ ?_ ?_
      · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ h; exact Fin.ext h
      · intro n hn
        have hlt : n < k - i := Finset.mem_range.mp hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    rw [hbij, Finset.card_range]
  -- Step 3: Multi-KC gap accumulation (`main.tex:338–359`) by induction on `d = k - i`.
  have hmulti_kc : ∀ d : ℕ, d < k →
      ∀ t : ℕ, 1 ≤ t → (d = 0 ∨ T_idx (k - d) ≤ t) →
        ((k - d : ℕ) : ℝ) * prefixLt (zE (gmsscKernel β) u e) t + gapTailSum k δ (k - d) ≤
          ∑ v ∈ H.edge e \ Q (k - d), prefixLt (zV (gmsscKernel β) x v) t := by
    intro d
    induction d with
    | zero =>
      intro _ t _ _
      simp only [Nat.sub_zero, gapTailSum_self, add_zero]
      have hQ0 : Q k = ∅ := by simp [Q]
      rw [hQ0, Finset.sdiff_empty]
      have h := gmssc_kc_prefixLt hLP (le_of_lt hβ_pos) e t (Finset.empty_subset _)
        (by simp; omega)
      simpa using h
    | succ d ih =>
      intro hd t ht hcond
      have hi_def : 1 ≤ k - (d + 1) ∧ k - (d + 1) < k := by omega
      have hTt : T_idx (k - (d + 1)) ≤ t := hcond.resolve_left (Nat.succ_ne_zero d)
      -- Split on whether `δ (k - (d + 1)) = 0` (direct KC) or `> 0` (inductive gap accumulation).
      by_cases hδ_zero : δ (k - (d + 1)) = 0
      · have hgt_zero : gapTailSum k δ (k - (d + 1)) = 0 :=
          gapTailSum_eq_zero_of_zero hi_def.1 hδ0 hδ_anti hδ_zero
        rw [hgt_zero, add_zero]
        have hkc := gmssc_kc_prefixLt hLP (le_of_lt hβ_pos) e t (hQ_sub (k - (d + 1)))
          (by rw [hQ_card _ (by omega)]; omega)
        rwa [hQ_card _ (by omega), show k - (k - (d + 1)) = d + 1 by omega,
          show k - (d + 1) = k - (d + 1) by rfl] at hkc
      · have hδ_pos : 0 < δ (k - (d + 1)) := lt_of_le_of_ne (hδ0 _) (Ne.symm hδ_zero)
        set i : ℕ := k - (d + 1)
        have hi_succ : i + 1 = k - d := by omega
        have hT_cond_prev : d = 0 ∨ T_idx (k - d) ≤ T_idx i := by
          rcases Nat.eq_zero_or_pos d with rfl | hd_pos
          · exact Or.inl rfl
          · refine Or.inr ?_
            simp only [T_idx, show 1 ≤ k - d by omega, show k - d < k by omega,
              hi_def.1, hi_def.2, and_self, ↓reduceDIte]
            exact hT_mono (Fin.mk_le_mk.mpr (by omega))
        have hIH := ih (by omega) (T_idx i) (hT_idx_pos i) hT_cond_prev
        -- Vertex `q_step = q ⟨d, _⟩` is the exact difference `Q i \ Q (i + 1)`.
        let r_step : Fin k := ⟨d, by omega⟩
        let v_step : V := q r_step
        have hv_mem_e : v_step ∈ H.edge e := hq_mem r_step
        have hv_not_prev : v_step ∉ Q (k - d) := by
          intro hmem
          obtain ⟨r', hr', heq⟩ := Finset.mem_image.mp hmem
          have := hq_inj heq
          have hr'_lt : r'.val < k - (k - d) := (Finset.mem_filter.mp hr').2
          have : r'.val = d := congrArg Fin.val this
          omega
        have hsdiff_split : H.edge e \ Q (k - d) = insert v_step (H.edge e \ Q i) := by
          ext w
          simp only [Finset.mem_sdiff, Finset.mem_insert, Q, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, not_exists, not_and]
          constructor
          · rintro ⟨hwe, hnot⟩
            by_cases hw : w = v_step
            · exact Or.inl hw
            · refine Or.inr ⟨hwe, fun r hr hreq ↦ ?_⟩
              have hr_le : r.val ≤ d := by omega
              rcases lt_or_eq_of_le hr_le with hlt | heqd
              · exact hnot r (by omega) hreq
              · have : r = r_step := Fin.ext heqd
                exact hw (hreq.symm.trans (by rw [this]))
          · rintro (rfl | ⟨hwe, hnot⟩)
            · refine ⟨hv_mem_e, fun r hr hreq ↦ ?_⟩
              have : r = r_step := hq_inj hreq
              have : r.val = d := congrArg Fin.val this
              omega
            · exact ⟨hwe, fun r hr hreq ↦ hnot r (by omega) hreq⟩
        have hv_not_curr : v_step ∉ H.edge e \ Q i := by
          intro hmem
          have hnot := (Finset.mem_sdiff.mp hmem).2
          exact hnot (Finset.mem_image.mpr ⟨r_step, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp [r_step]; omega⟩, rfl⟩)
        rw [hsdiff_split, Finset.sum_insert hv_not_curr] at hIH
        -- At `T_idx i`, `prefixLt (zV v_step) < 1` while `prefixLt (zE e) ≥ 1 + δ i`.
        have hv_sat : satTime (zV (gmsscKernel β) x v_step) = (T_idx i : WithTop ℕ) := by
          have hidx : k - 1 - i = d := by omega
          have hT_eq : T_idx i = T r_step := by
            simp only [T_idx, hi_def.1, hi_def.2, and_self, ↓reduceDIte]
            congr 1; exact Fin.ext hidx
          rw [hT_eq]; exact hq_sat r_step
        have hv_lt1 : prefixLt (zV (gmsscKernel β) x v_step) (T_idx i) < 1 :=
          coe_le_satTime_imp_prefixLt_lt_one (hzV_nn v_step) (hT_idx_pos i) (le_of_eq hv_sat.symm)
        have hδ_eq : δ i = gmsscGamma N β a (T_idx i : ℝ) - 1 := by
          have h1 : δ i = max 0 (gmsscGamma N β a (T_idx i : ℝ) - 1) := by
            simp [δ, hi_def.1, hi_def.2]
          rw [h1] at hδ_pos ⊢
          refine max_eq_right ?_
          by_contra hlt; push Not at hlt
          rw [max_eq_left (le_of_lt hlt)] at hδ_pos; linarith
        have hzE_ge : 1 + δ i ≤ prefixLt (zE (gmsscKernel β) u e) (T_idx i) := by
          have hγ := gmsscGamma_le_prefixLt_zE hLP (le_of_lt hβ_pos) e (hT_idx_pos i)
          linarith
        have hkd_cast : ((k - d : ℕ) : ℝ) = (i : ℝ) + 1 := by
          have : k - d = i + 1 := hi_succ.symm
          rw [this]; push_cast; ring
        rw [hkd_cast] at hIH
        have hat_Ti : (i : ℝ) * prefixLt (zE (gmsscKernel β) u e) (T_idx i) + gapTailSum k δ i ≤
            ∑ v ∈ H.edge e \ Q i, prefixLt (zV (gmsscKernel β) x v) (T_idx i) := by
          have hgt_step : gapTailSum k δ i = δ i + gapTailSum k δ (k - d) := by
            rw [← hi_succ]
            exact gapTailSum_succ k δ hi_def.2
          rw [hgt_step]
          linarith
        -- Add stepwise KC over `[T_idx i, t)`!
        have hstep_kc := gmssc_kc_Ico hLP (le_of_lt hβ_pos) e (T_idx i) t (hQ_sub i)
          (by rw [hQ_card i (by omega)]; omega)
        rw [hQ_card i (by omega), show k - (k - i) = i by omega] at hstep_kc
        have hsplit_E : prefixLt (zE (gmsscKernel β) u e) t =
            prefixLt (zE (gmsscKernel β) u e) (T_idx i) +
              ∑ q ∈ Finset.Ico (T_idx i) t, zE (gmsscKernel β) u e q :=
          prefixLt_eq_add_Ico (hT_idx_pos i) hTt
        have hsplit_V : ∑ v ∈ H.edge e \ Q i, prefixLt (zV (gmsscKernel β) x v) t =
            (∑ v ∈ H.edge e \ Q i, prefixLt (zV (gmsscKernel β) x v) (T_idx i)) +
              ∑ v ∈ H.edge e \ Q i, ∑ q ∈ Finset.Ico (T_idx i) t, zV (gmsscKernel β) x v q := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun v _ ↦ prefixLt_eq_add_Ico (hT_idx_pos i) hTt
        rw [hsplit_E, hsplit_V, mul_add]
        linarith
  -- Step 4: Pointwise upper bound `p_t(e) ≤ multiJumpEnv k δ (γ t)` for all `t > M = ⌊t*⌋`.
  have hp_le_env : ∀ t : ℕ, M < t →
      H.uncoveredProb (zV (gmsscKernel β) x) e t ≤ multiJumpEnv k δ (gmsscGamma N β a (t : ℝ)) := by
    intro t htM
    have ht1 : 1 ≤ t := by omega
    have ht_gt_tStar : tStar < (t : ℝ) := by
      have : ((M + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast htM
      linarith
    have hγ_gt1 : 1 < gmsscGamma N β a (t : ℝ) := by
      rw [← htStar_γ]
      exact hγ_strict le_rfl (le_of_lt ht_gt_tStar) ht_gt_tStar
    rw [multiJumpEnv_of_one_lt hγ_gt1]
    have hgt_k : 1 + δ k < gmsscGamma N β a (t : ℝ) := by rw [hδk, add_zero]; exact hγ_gt1
    obtain ⟨i, hi1, hik, hbranch, hlt_m, hhi_m⟩ := multiJumpTail_active_branch hk1 le_rfl hgt_k
    rw [hbranch]
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
    -- If `i < k`, then `T_idx i < t`, so every `v ∈ Q i` is already saturated before `t`.
    have hTi_lt : i < k → T_idx i < t := fun hik' ↦ by
      have h1 := hlt_m hik'
      have hγ_Ti_le : gmsscGamma N β a (T_idx i : ℝ) ≤ 1 + δ i := by
        simp only [δ, hi1, hik', and_self, ↓reduceIte]
        linarith [le_max_right (0 : ℝ) (gmsscGamma N β a (T_idx i : ℝ) - 1)]
      have hγ_lt : gmsscGamma N β a (T_idx i : ℝ) < gmsscGamma N β a (t : ℝ) :=
        lt_of_le_of_lt hγ_Ti_le h1
      by_contra hle; push Not at hle
      have := gmsscGamma_mono (le_of_lt hβ_pos) ha0
        (show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht1)
        (show (1 : ℝ) ≤ (T_idx i : ℝ) by exact_mod_cast hT_idx_pos i)
        (by exact_mod_cast hle)
      linarith
    have hQsat : ∀ v ∈ Q i, 1 ≤ prefixLt (zV (gmsscKernel β) x v) t := fun v hv ↦ by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
      have hr_lt : r.val < k - i := (Finset.mem_filter.mp hr).2
      have hik' : i < k := by omega
      have hTr_le : T r ≤ T_idx i := by
        simp only [T_idx, hi1, hik', and_self, ↓reduceDIte]
        exact hT_mono (Fin.mk_le_mk.mpr (by omega))
      exact satTime_lt_coe_imp_one_le_prefixLt (hzV_nn (q r))
        (by rw [hq_sat r]; exact WithTop.coe_lt_coe.mpr (lt_of_le_of_lt hTr_le (hTi_lt hik')))
    have hmkc : (i : ℝ) * (gmsscGamma N β a (t : ℝ) + gapTailSum k δ i / (i : ℝ)) ≤
        ∑ v ∈ H.edge e \ Q i, prefixLt (zV (gmsscKernel β) x v) t := by
      have h1 := hmulti_kc (k - i) (by omega) t ht1 (by
        rcases eq_or_lt_of_le hik with rfl | hik'
        · exact Or.inl (Nat.sub_self k)
        · exact Or.inr (by rw [show k - (k - i) = i by omega]; exact le_of_lt (hTi_lt hik')))
      rw [show k - (k - i) = i by omega] at h1
      have h2 := gmsscGamma_le_prefixLt_zE hLP (le_of_lt hβ_pos) e ht1
      have hrew : (i : ℝ) * (gmsscGamma N β a (t : ℝ) + gapTailSum k δ i / (i : ℝ)) =
          (i : ℝ) * gmsscGamma N β a (t : ℝ) + gapTailSum k δ i := by
        field_simp [ne_of_gt hi_pos]
      rw [hrew]
      nlinarith
    have harg_ge1 : 1 ≤ gmsscGamma N β a (t : ℝ) + gapTailSum k δ i / (i : ℝ) := by
      have : 0 ≤ gapTailSum k δ i / (i : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun j _ ↦ hδ0 j) (le_of_lt hi_pos)
      linarith
    -- Either every `v ∈ e \ Q i` has `prefixLt < 1` (`min 1 = id`), or `i = 1` & saturated.
    by_cases hunsat : ∀ v ∈ H.edge e \ Q i, prefixLt (zV (gmsscKernel β) x v) t < 1
    · have hmin_eq : ∑ v ∈ H.edge e \ Q i, min 1 (prefixLt (zV (gmsscKernel β) x v) t) =
          ∑ v ∈ H.edge e \ Q i, prefixLt (zV (gmsscKernel β) x v) t :=
        Finset.sum_congr rfl fun v hv ↦ min_eq_right (le_of_lt (hunsat v hv))
      have hcard_eq : H.req e - (Q i).card = i := by rw [hQ_card i hik]; omega
      have hbd := uncoveredProb_le_tailBoundSmooth H hzV_nn e ht1 (hQ_sub i)
        (by rw [hQ_card i hik]; omega) harg_ge1 hQsat (by rwa [hcard_eq, hmin_eq])
      rwa [hcard_eq] at hbd
    · push Not at hunsat
      obtain ⟨v₀, hv₀_mem, hv₀_ge1⟩ := hunsat
      -- If `1 < i`, this is impossible because `t ≤ T_idx (i - 1) ≤ satTime v₀`!
      rcases eq_or_lt_of_le hi1 with rfl | hi2
      · -- `i = 1`: `insert v₀ (Q 1)` has `k` saturated vertices, so `p_t(e) = 0`.
        have hv₀_notQ : v₀ ∉ Q 1 := (Finset.mem_sdiff.mp hv₀_mem).2
        have hv₀_e : v₀ ∈ H.edge e := (Finset.mem_sdiff.mp hv₀_mem).1
        have hsub_sat : insert v₀ (Q 1) ⊆
            (H.edge e).filter fun v ↦ 1 ≤ prefixLt (zV (gmsscKernel β) x v) t := by
          intro v hv
          simp only [Finset.mem_insert, Finset.mem_filter] at hv ⊢
          rcases hv with rfl | hvQ
          · exact ⟨hv₀_e, hv₀_ge1⟩
          · exact ⟨hQ_sub 1 hvQ, hQsat v hvQ⟩
        have hcard_sat : H.req e ≤
            ((H.edge e).filter fun v ↦ 1 ≤ prefixLt (zV (gmsscKernel β) x v) t).card := by
          have hc := Finset.card_le_card hsub_sat
          rw [Finset.card_insert_of_notMem hv₀_notQ, hQ_card 1 hk1] at hc
          omega
        rw [uncoveredProb_eq_zero_of_card_saturated H hzV_nn e ht1 hcard_sat]
        exact le_of_lt (Real.exp_pos _)
      · -- `1 < i`: derive contradiction from `γ t ≤ 1 + δ (i - 1)`.
        exfalso
        have hγ_le := hhi_m hi2
        have him1_lt : i - 1 < k := by omega
        have him1_1 : 1 ≤ i - 1 := by omega
        have hδ_pos' : 0 < δ (i - 1) := by linarith
        have hδ_eq' : δ (i - 1) = gmsscGamma N β a (T_idx (i - 1) : ℝ) - 1 := by
          have h1 : δ (i - 1) = max 0 (gmsscGamma N β a (T_idx (i - 1) : ℝ) - 1) := by
            simp [δ, him1_1, him1_lt]
          rw [h1] at hδ_pos' ⊢
          refine max_eq_right ?_
          by_contra hlt; push Not at hlt
          rw [max_eq_left (le_of_lt hlt)] at hδ_pos'; linarith
        have hγ_le_T : gmsscGamma N β a (t : ℝ) ≤ gmsscGamma N β a (T_idx (i - 1) : ℝ) := by
          linarith
        have hT_gt_tStar : tStar < (T_idx (i - 1) : ℝ) := by
          by_contra hle; push Not at hle
          have h1 := gmsscGamma_mono (le_of_lt hβ_pos) ha0
            (show (1 : ℝ) ≤ (T_idx (i - 1) : ℝ) by exact_mod_cast hT_idx_pos (i - 1)) htStar1 hle
          linarith
        have ht_le_T : t ≤ T_idx (i - 1) := by
          by_contra hgt; push Not at hgt
          have := hγ_strict (le_of_lt hT_gt_tStar) (le_of_lt ht_gt_tStar) (by exact_mod_cast hgt)
          linarith
        have hT_le_sat : (T_idx (i - 1) : WithTop ℕ) ≤ satTime (zV (gmsscKernel β) x v₀) := by
          simp only [T_idx, him1_1, him1_lt, and_self, ↓reduceDIte]
          refine hT_min ⟨k - 1 - (i - 1), by omega⟩ v₀ (Finset.mem_sdiff.mp hv₀_mem).1
            fun r' hr' ↦ ?_
          intro heq
          have hv₀_notQ : v₀ ∉ Q i := (Finset.mem_sdiff.mp hv₀_mem).2
          dsimp only at hr'
          exact hv₀_notQ (Finset.mem_image.mpr ⟨r', Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by omega⟩, heq.symm⟩)
        have hlt1 := coe_le_satTime_imp_prefixLt_lt_one (hzV_nn v₀) ht1
          (le_trans (WithTop.coe_le_coe.mpr ht_le_T) hT_le_sat)
        linarith
  -- Step 5: Bound `c_z(e)` by `(M : ℝ) + ∑' m, multiJumpEnv k δ (γ (M + 1 + m))`.
  have hP_props := multiJumpEnv_props hk1 hδ0 hδk hδ_anti
  have hP_int := multiJumpEnv_integral_le hk1 hδ0 hδk hδ_anti hβ hE
  -- Summability of `p_t(e)` (vanishes above `T (k - 1)`) and of `multiJumpEnv k δ (γ (M + 1 + m))`.
  have hp_vanish : ∀ t : ℕ, T ⟨k - 1, by omega⟩ < t →
      H.uncoveredProb (zV (gmsscKernel β) x) e t = 0 := fun t ht ↦ by
    refine uncoveredProb_eq_zero_of_card_saturated H hzV_nn e (by omega) ?_
    have hsub : (Finset.univ.image q) ⊆
        (H.edge e).filter fun v ↦ 1 ≤ prefixLt (zV (gmsscKernel β) x v) t := by
      intro v hv
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_filter.mpr ⟨hq_mem r, ?_⟩
      have hle : T r ≤ T ⟨k - 1, by omega⟩ := hT_mono (Fin.mk_le_mk.mpr (by omega))
      exact satTime_lt_coe_imp_one_le_prefixLt (hzV_nn (q r))
        (by rw [hq_sat r]; exact WithTop.coe_lt_coe.mpr (lt_of_le_of_lt hle ht))
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hsum_env : Summable (fun m : ℕ ↦
      multiJumpEnv k δ (gmsscGamma N β a ((M + 1 + m : ℕ) : ℝ))) := by
    -- For large `m`, `γ (M + 1 + m) > 1 + δ 1` and `≥ β * log ((M + 1 + m) / N)`,
    -- so `multiJumpEnv ≤ exp (-γ) ≤ N^β * (M + 1 + m)^(-β)`, summable since `β > 1`!
    let B₀ : ℕ := max N (Nat.ceil ((N : ℝ) * Real.exp ((1 + δ 1) / β)) + 1)
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hmaj : Summable (fun m : ℕ ↦
        (N : ℝ) ^ β * (((M + 1 + m : ℕ) : ℝ) ^ (-β))) := by
      have hs : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-β)) :=
        Real.summable_nat_rpow.mpr (by linarith)
      exact (hs.comp_injective (fun _ _ h ↦ by dsimp only at h; omega :
        Function.Injective fun m : ℕ ↦ M + 1 + m)).mul_left ((N : ℝ) ^ β)
    refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
      (hmaj.add (summable_of_ne_finset_zero (s := Finset.range B₀) (f := fun m : ℕ ↦
        if m < B₀ then 1 else 0) (fun m hm ↦ by simp [Finset.mem_range.not.mp hm])))
    · exact hP_props.2.1 _ (le_of_lt (by
        rw [← htStar_γ]
        exact hγ_strict le_rfl (le_of_lt (by
          have : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
          linarith)) (by
          have : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
          linarith)))
    · by_cases hm : m < B₀
      · simp only [hm, ↓reduceIte]
        have hle1 : multiJumpEnv k δ (gmsscGamma N β a ((M + 1 + m : ℕ) : ℝ)) ≤ 1 :=
          hP_props.2.2 _ (le_of_lt (by
            have hleM : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 + m : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_add_right _ _
            rw [← htStar_γ]
            exact hγ_strict le_rfl (le_of_lt (by linarith)) (by linarith)))
        have hnn : 0 ≤ (N : ℝ) ^ β * ((M + 1 + m : ℕ) : ℝ) ^ (-β) := by positivity
        linarith
      · simp only [hm, ↓reduceIte, add_zero]
        have hm_ge : B₀ ≤ m := not_lt.mp hm
        have hs_ge_N : (N : ℝ) ≤ ((M + 1 + m : ℕ) : ℝ) := by
          have : N ≤ M + 1 + m := le_trans (le_max_left N _) (by omega : B₀ ≤ M + 1 + m)
          exact_mod_cast this
        have hs_pos : (0 : ℝ) < ((M + 1 + m : ℕ) : ℝ) := lt_of_lt_of_le hN_rpos hs_ge_N
        have hγ_ge : β * Real.log (((M + 1 + m : ℕ) : ℝ) / (N : ℝ)) ≤
            gmsscGamma N β a ((M + 1 + m : ℕ) : ℝ) :=
          gmsscGamma_ge_log_div_card hN_pos (le_of_lt hβ_pos) ha0 ha_sum hs_ge_N
        have hγ_gt_d1 : 1 + δ 1 < gmsscGamma N β a ((M + 1 + m : ℕ) : ℝ) := by
          have h1 : (N : ℝ) * Real.exp ((1 + δ 1) / β) < ((M + 1 + m : ℕ) : ℝ) := by
            have hceil : (N : ℝ) * Real.exp ((1 + δ 1) / β) ≤
                (Nat.ceil ((N : ℝ) * Real.exp ((1 + δ 1) / β)) : ℝ) := Nat.le_ceil _
            have hnat : Nat.ceil ((N : ℝ) * Real.exp ((1 + δ 1) / β)) + 1 ≤ M + 1 + m :=
              le_trans (le_max_right N _) (by omega : B₀ ≤ M + 1 + m)
            have hcast : (Nat.ceil ((N : ℝ) * Real.exp ((1 + δ 1) / β)) : ℝ) + 1 ≤
                ((M + 1 + m : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have hdiv : Real.exp ((1 + δ 1) / β) < ((M + 1 + m : ℕ) : ℝ) / (N : ℝ) :=
            (lt_div_iff₀ hN_rpos).mpr (by linarith)
          have hlog : (1 + δ 1) / β < Real.log (((M + 1 + m : ℕ) : ℝ) / (N : ℝ)) := by
            rw [← Real.log_exp ((1 + δ 1) / β)]
            exact Real.log_lt_log (Real.exp_pos _) hdiv
          have hmul := mul_lt_mul_of_pos_left hlog hβ_pos
          rw [mul_div_cancel₀ _ (ne_of_gt hβ_pos)] at hmul
          linarith
        -- Above `1 + δ 1`, `multiJumpEnv k δ y ≤ exp (-y)`.
        calc multiJumpEnv k δ (gmsscGamma N β a ((M + 1 + m : ℕ) : ℝ))
            ≤ Real.exp (-gmsscGamma N β a ((M + 1 + m : ℕ) : ℝ)) :=
              multiJumpEnv_le_exp_neg_of_gt hk1 hδ0 hδ_anti hγ_gt_d1
          _ ≤ Real.exp (-(β * Real.log (((M + 1 + m : ℕ) : ℝ) / (N : ℝ)))) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (N : ℝ) ^ β * ((M + 1 + m : ℕ) : ℝ) ^ (-β) := by
              rw [Real.log_div (ne_of_gt hs_pos) (ne_of_gt hN_rpos),
                Real.rpow_def_of_pos hN_rpos, Real.rpow_def_of_pos hs_pos, ← Real.exp_add]
              congr 1; ring
  have hcz_le : H.roundedEdgeCost (gmsscKernel β) x u e ≤
      (M : ℝ) + ∑' m : ℕ, multiJumpEnv k δ (gmsscGamma N β a ((M + 1 + m : ℕ) : ℝ)) := by
    rw [GMSSCInstance.roundedEdgeCost_eq_add_tsum]
    set te := thresholdTime (gmsscKernel β) u e
    let Tfin := max M (T ⟨k - 1, by omega⟩)
    have htsum_fin : ∑' t : ℕ, (if te < t then H.uncoveredProb (zV (gmsscKernel β) x) e t else 0) =
        ∑ t ∈ Finset.Icc (te + 1) Tfin, H.uncoveredProb (zV (gmsscKernel β) x) e t := by
      rw [tsum_eq_sum (s := Finset.Icc (te + 1) Tfin)]
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hlt : te < t := by have := (Finset.mem_Icc.mp ht).1; omega
        simp [hlt]
      · intro t ht
        simp only [Finset.mem_Icc, not_and, not_le] at ht
        split_ifs with hlt
        · exact hp_vanish t (lt_of_le_of_lt (le_max_right M _) (ht (by omega)))
        · rfl
    rw [htsum_fin]
    have hsplit_sum : ∑ t ∈ Finset.Icc (te + 1) Tfin, H.uncoveredProb (zV (gmsscKernel β) x) e t =
        (∑ t ∈ Finset.Icc (te + 1) M, H.uncoveredProb (zV (gmsscKernel β) x) e t) +
          ∑ t ∈ Finset.Icc (M + 1) Tfin, H.uncoveredProb (zV (gmsscKernel β) x) e t := by
      have hunion : Finset.Icc (te + 1) M ∪ Finset.Icc (M + 1) Tfin = Finset.Icc (te + 1) Tfin := by
        ext t; simp only [Finset.mem_union, Finset.mem_Icc]
        have h1 : te ≤ M := hte_le_M
        have h2 : M ≤ Tfin := le_max_left _ _
        omega
      have hdisj : Disjoint (Finset.Icc (te + 1) M) (Finset.Icc (M + 1) Tfin) := by
        rw [Finset.disjoint_left]; intro t h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [← hunion, Finset.sum_union hdisj]
    rw [hsplit_sum]
    have hhead_le : (te : ℝ) + ∑ t ∈ Finset.Icc (te + 1) M,
        H.uncoveredProb (zV (gmsscKernel β) x) e t ≤ (M : ℝ) := by
      have hsum_le : ∑ t ∈ Finset.Icc (te + 1) M, H.uncoveredProb (zV (gmsscKernel β) x) e t ≤
          ((M - te : ℕ) : ℝ) := by
        calc ∑ t ∈ Finset.Icc (te + 1) M, H.uncoveredProb (zV (gmsscKernel β) x) e t
            ≤ ∑ _t ∈ Finset.Icc (te + 1) M, (1 : ℝ) :=
              Finset.sum_le_sum fun t _ ↦ H.uncoveredProb_le_one _ e t
          _ = ((M + 1 - (te + 1) : ℕ) : ℝ) := by simp [Nat.card_Icc]
          _ = ((M - te : ℕ) : ℝ) := by congr 1; omega
      have hcast : (te : ℝ) + ((M - te : ℕ) : ℝ) = (M : ℝ) := by
        rw [Nat.cast_sub hte_le_M]; ring
      linarith
    have htail_le : ∑ t ∈ Finset.Icc (M + 1) Tfin, H.uncoveredProb (zV (gmsscKernel β) x) e t ≤
        ∑' m : ℕ, multiJumpEnv k δ (gmsscGamma N β a ((M + 1 + m : ℕ) : ℝ)) := by
      have hbij : ∑ t ∈ Finset.Icc (M + 1) Tfin, H.uncoveredProb (zV (gmsscKernel β) x) e t =
          ∑ m ∈ Finset.range (Tfin - M),
            H.uncoveredProb (zV (gmsscKernel β) x) e (M + 1 + m) := by
        refine (Finset.sum_bij (fun m _ ↦ M + 1 + m) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
        · intro m hm
          have : m < Tfin - M := Finset.mem_range.mp hm
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro _ _ _ _ h; omega
        · intro t ht
          simp only [Finset.mem_Icc] at ht
          exact ⟨t - (M + 1), Finset.mem_range.mpr (by omega), by omega⟩
      rw [hbij]
      calc ∑ m ∈ Finset.range (Tfin - M), H.uncoveredProb (zV (gmsscKernel β) x) e (M + 1 + m)
          ≤ ∑ m ∈ Finset.range (Tfin - M),
              multiJumpEnv k δ (gmsscGamma N β a ((M + 1 + m : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun m _ ↦ hp_le_env (M + 1 + m) (by omega)
        _ ≤ ∑' m : ℕ, multiJumpEnv k δ (gmsscGamma N β a ((M + 1 + m : ℕ) : ℝ)) :=
            hsum_env.sum_le_tsum _ fun m _ ↦ hP_props.2.1 _ (le_of_lt (by
              have hleM : ((M + 1 : ℕ) : ℝ) ≤ ((M + 1 + m : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_add_right _ _
              rw [← htStar_γ]
              exact hγ_strict le_rfl (le_of_lt (by linarith)) (by linarith)))
    linarith
  -- Step 6: Apply Lemma 2.6 (`lemma_max_point`) and the recursive integral bound!
  have hmax := lemma_max_point (P := multiJumpEnv k δ) hβ_pos ha0 ha_sum htStar1 htStar_filt
    hP_props.1 hP_props.2.1 hP_props.2.2 hP_int.1
  dsimp only at hmax
  rw [hcost_eq] at hmax
  have hdiv : H.roundedEdgeCost (gmsscKernel β) x u e / lpEdgeCost (V := V) u e ≤
      Real.exp (1 / β) * (1 + Real.exp (-1) / (β - 1)) := by
    have h1 : H.roundedEdgeCost (gmsscKernel β) x u e / lpEdgeCost (V := V) u e ≤
        ((M : ℝ) + ∑' m : ℕ, multiJumpEnv k δ (gmsscGamma N β a ((M + 1 + m : ℕ) : ℝ))) /
          lpEdgeCost (V := V) u e :=
      div_le_div_of_nonneg_right hcz_le (le_of_lt hcost_pos)
    have h2 : Real.exp (1 / β) + (1 / β) *
        ∫ y in Set.Ioi (1 : ℝ), multiJumpEnv k δ y * Real.exp (y / β) ≤
        Real.exp (1 / β) + (1 / β) * ((β / (β - 1)) * Real.exp (1 / β - 1)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hP_int.2 (by positivity))
    have hrew : Real.exp (1 / β) + (1 / β) * ((β / (β - 1)) * Real.exp (1 / β - 1)) =
        Real.exp (1 / β) * (1 + Real.exp (-1) / (β - 1)) := by
      have hexp : Real.exp (1 / β - 1) = Real.exp (1 / β) * Real.exp (-1) := by
        rw [sub_eq_add_neg, Real.exp_add]
      rw [hexp]
      field_simp [ne_of_gt hβ_pos, ne_of_gt hβ1_pos]
    exact le_trans (le_trans h1 hmax) (hrew ▸ h2)
  exact (div_le_iff₀ hcost_pos).mp hdiv

/-! ### Lemma 2.7 and Theorem 1.1 -/

/-- **Lemma 2.7**: for any normalized KC LP solution
`(x, u)` and GMSSC kernel parameter `β > 0`, Algorithm 1 with `gmsscKernel β` satisfies
`E[Cov_σ(e)] ≤ β c_z(e)` and `E[Cov_τ(e)] ≤ c_z(e)`. -/
theorem lemma_E_cov_sigma_and_E_cov_tau {V E : Type*} [Fintype V] [DecidableEq V]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {β : ℝ} (hβ : 0 < β) (e : E) :
    (∫ ω : RoundingSpace V,
        (H.coverTime (kernelAlphaPointRounding (zV (gmsscKernel β) x) ω) e : ℝ)
          ∂(roundingMeasure V) ≤
      β * H.roundedEdgeCost (gmsscKernel β) x u e) ∧
    (∫ α : V → ℝ,
        ((WithTop.untopD (0 : ℕ) (H.tauCoverTime (zV (gmsscKernel β) x) α e) : ℕ) : ℝ)
          ∂(alphaMeasure V) ≤
      H.roundedEdgeCost (gmsscKernel β) x u e) := by
  have hzV_nn : ∀ v t, 0 ≤ zV (gmsscKernel β) x v t := fun v t ↦
    kernelApply_nonneg (gmsscKernel_nonneg (le_of_lt hβ)) (hLP.x_nonneg v) t
  have ha0 : ∀ i : Fin (Fintype.card V), 0 ≤ edgeIncr u e (i.val + 1) :=
    fun _ ↦ edgeIncr_nonneg hLP e _
  obtain ⟨tStar, htStar1, htStar_γ, _, _⟩ :=
    exists_tStar (card_pos_of_edge H e) hβ ha0 (sum_fin_edgeIncr_eq_one hLP e)
  let N := Fintype.card V
  let a : Fin N → ℝ := fun i ↦ edgeIncr u e (i.val + 1)
  let M : ℕ := Nat.floor tStar
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast htStar1)
  have hreach : ∃ t : ℕ, 1 ≤ t ∧ 1 ≤ prefixLe (zE (gmsscKernel β) u e) t := by
    refine ⟨M, hM1, ?_⟩
    rw [prefixLe_eq_prefixLt_succ]
    have htlt : tStar < ((M + 1 : ℕ) : ℝ) := by simpa [M] using Nat.lt_floor_add_one tStar
    have h1 : 1 ≤ gmsscGamma N β a ((M + 1 : ℕ) : ℝ) := by
      rw [← htStar_γ]
      exact gmsscGamma_mono (le_of_lt hβ) ha0 htStar1
        (le_trans htStar1 (le_of_lt htlt)) (le_of_lt htlt)
    exact le_trans h1 (gmsscGamma_le_prefixLt_zE hLP (le_of_lt hβ) e (by omega))
  have h_kc : ∀ t, 1 ≤ t → (H.req e : ℝ) * prefixLe (zE (gmsscKernel β) u e) t ≤
      ∑ v ∈ H.edge e, prefixLe (zV (gmsscKernel β) x v) t := fun t _ ↦ by
    have h := gmssc_kc_prefixLe hLP (le_of_lt hβ) e t (Finset.empty_subset _)
      (by have := H.req_pos e; simp; omega)
    simpa using h
  obtain ⟨q, T, hq_mem, hq_inj, hq_sat, hT_mono, _⟩ := exists_sat_ordering hLP hβ e
  let Tmax : ℕ := max (thresholdTime (gmsscKernel β) u e)
    (T ⟨H.req e - 1, by have := H.req_pos e; omega⟩)
  have hTmax1 : 1 ≤ Tmax := le_trans (one_le_thresholdTime hreach) (le_max_left _ _)
  have h_fin : ∃ T₀ : ℕ, thresholdTime (gmsscKernel β) u e ≤ T₀ ∧
      ∀ α : V → ℝ, (∀ v ∈ H.edge e, α v ∈ Set.Ioc (0 : ℝ) 1) →
        H.tauCoverTime (zV (gmsscKernel β) x) α e ≤ (T₀ : WithTop ℕ) := by
    refine ⟨Tmax, le_max_left _ _, fun α hα ↦ ?_⟩
    rw [H.tauCoverTime_le_coe_iff (zV (gmsscKernel β) x) α e hTmax1]
    have hsub : Finset.univ.image q ⊆ H.edge e := fun v hv ↦ by
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv; exact hq_mem r
    have hall : ∀ v ∈ Finset.univ.image q,
        tauScheduledBy (zV (gmsscKernel β) x v) Tmax (α v) = 1 := by
      intro v hv
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
      have hTr_le : T r ≤ Tmax :=
        le_trans (hT_mono (Fin.mk_le_mk.mpr (by have := H.req_pos e; omega))) (le_max_right _ _)
      have hsat_le : satTime (zV (gmsscKernel β) x (q r)) ≤ (Tmax : WithTop ℕ) := by
        rw [hq_sat r]; exact WithTop.coe_le_coe.mpr hTr_le
      have hpref_ge1 : 1 ≤ prefixLe (zV (gmsscKernel β) x (q r)) Tmax :=
        (satTime_le_coe_iff (hzV_nn (q r)) hTmax1).mp hsat_le
      have hle : tauSlot (zV (gmsscKernel β) x (q r)) (α (q r)) ≤ (Tmax : WithTop ℕ) :=
        (tauSlot_le_coe_iff (hzV_nn (q r)) (α (q r)) hTmax1).mpr
          (le_trans (hα (q r) (hq_mem r)).2 hpref_ge1)
      exact tauScheduledBy_of_le hle
    calc H.req e
        = (Finset.univ.image q).card := by
          rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin]
      _ = ∑ v ∈ Finset.univ.image q, tauScheduledBy (zV (gmsscKernel β) x v) Tmax (α v) := by
          rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ v ∈ H.edge e, tauScheduledBy (zV (gmsscKernel β) x v) Tmax (α v) :=
          Finset.sum_le_sum_of_subset hsub
  exact expect_coverTime_le_mul_roundedEdgeCost H hLP (gmsscKernel_nonneg (le_of_lt hβ))
    (fun t ht ↦ le_of_eq (gmsscKernel_row_sum β ht)) e hreach h_kc h_fin

/-- Parametric GMSSC approximation bound for any normalized KC LP solution `(x, u)` and any
`β > 1` with `exp 1 ≤ (2β - 1) / (β - 1)` (`main.tex:648`). -/
theorem gmssc_approx_of_lp_param {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u)
    {β : ℝ} (hβ : 1 < β) (hE : Real.exp 1 ≤ (2 * β - 1) / (β - 1)) :
    ∫ ω : RoundingSpace V,
        (H.totalCoverTime (kernelAlphaPointRounding (zV (gmsscKernel β) x) ω) : ℝ)
          ∂(roundingMeasure V) ≤
      (β * Real.exp (1 / β) * (1 + Real.exp (-1) / (β - 1))) * lpTotalCost (V := V) u := by
  have hzV_nn : ∀ v t, 0 ≤ zV (gmsscKernel β) x v t := fun v t ↦
    kernelApply_nonneg (gmsscKernel_nonneg (by linarith)) (hLP.x_nonneg v) t
  rw [(integral_totalCoverTime_rounding H hzV_nn).2]
  have hedge : ∀ e : E,
      ∫ ω : RoundingSpace V,
          (H.coverTime (kernelAlphaPointRounding (zV (gmsscKernel β) x) ω) e : ℝ)
            ∂(roundingMeasure V) ≤
        (β * Real.exp (1 / β) * (1 + Real.exp (-1) / (β - 1))) * lpEdgeCost (V := V) u e :=
    fun e ↦ by
      have h1 := (lemma_E_cov_sigma_and_E_cov_tau hLP (by linarith : 0 < β) e).1
      have h2 := lemma_E_cov_tau_and_c_z hLP hβ hE e
      have hmul := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ β)
      have hrew : β * (Real.exp (1 / β) * (1 + Real.exp (-1) / (β - 1)) * lpEdgeCost (V := V) u e) =
          (β * Real.exp (1 / β) * (1 + Real.exp (-1) / (β - 1))) * lpEdgeCost (V := V) u e := by
        ring
      linarith
  calc ∑ e : E, ∫ ω : RoundingSpace V,
        (H.coverTime (kernelAlphaPointRounding (zV (gmsscKernel β) x) ω) e : ℝ)
          ∂(roundingMeasure V)
      ≤ ∑ e : E, (β * Real.exp (1 / β) * (1 + Real.exp (-1) / (β - 1))) *
          lpEdgeCost (V := V) u e := Finset.sum_le_sum fun e _ ↦ hedge e
    _ = (β * Real.exp (1 / β) * (1 + Real.exp (-1) / (β - 1))) * lpTotalCost (V := V) u := by
        rw [← Finset.mul_sum]; rfl

/-- For any normalized KC LP solution `(x, u)`, Algorithm 1 with `β = 2.043` (`betaGMSSC`)
achieves expected total cover time at most `4.509 * lpTotalCost u`. -/
theorem gmssc_approx_of_lp {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {H : GMSSCInstance V E} {x : V → ℕ → ℝ} {u : E → ℕ → ℝ} (hLP : IsNormalizedLP H x u) :
    ∫ ω : RoundingSpace V,
        (H.totalCoverTime (kernelAlphaPointRounding (zV (gmsscKernel betaGMSSC) x) ω) : ℝ)
          ∂(roundingMeasure V) ≤
      (4509 / 1000) * lpTotalCost (V := V) u := by
  have h1 := gmssc_approx_of_lp_param hLP (β := betaGMSSC)
    one_lt_betaGMSSC exp_one_le_ratio_betaGMSSC
  have hcost_nn : 0 ≤ lpTotalCost (V := V) u :=
    Finset.sum_nonneg fun e _ ↦ Finset.sum_nonneg fun t _ ↦ hLP.u_nonneg e t
  exact le_trans h1 (mul_le_mul_of_nonneg_right gmssc_ratio_le_4509 hcost_nn)

/-- **Theorem 1.1**: for any Generalized Min Sum Set Cover instance `H`,
there exists an optimal normalized KC LP solution `(x, u)` such that Algorithm 1 with
`gmsscKernel betaGMSSC` (`β = 2.043`) outputs a random schedule whose expected total cover time
is at most `4.509 * lpTotalCost u ≤ 4.509 * OPT`, and hence there exists an integral schedule
`σ` with `totalCoverTime H σ ≤ 4.509 * OPT`. -/
theorem thm_main {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : GMSSCInstance V E) :
    (∃ x u, IsNormalizedLP H x u ∧
      lpTotalCost (V := V) u ≤ (H.optCoverTime : ℝ) ∧
      ∫ ω : RoundingSpace V,
          (H.totalCoverTime (kernelAlphaPointRounding (zV (gmsscKernel betaGMSSC) x) ω) : ℝ)
            ∂(roundingMeasure V) ≤
        (4509 / 1000) * lpTotalCost (V := V) u ∧
      ∫ ω : RoundingSpace V,
          (H.totalCoverTime (kernelAlphaPointRounding (zV (gmsscKernel betaGMSSC) x) ω) : ℝ)
            ∂(roundingMeasure V) ≤
        (4509 / 1000) * (H.optCoverTime : ℝ)) ∧
    (∃ σ : Schedule V, (H.totalCoverTime σ : ℝ) ≤ (4509 / 1000) * (H.optCoverTime : ℝ)) := by
  obtain ⟨x, u, hLP, _, hopt⟩ := exists_lpOptimal H
  have happrox := gmssc_approx_of_lp hLP
  have hopt_bound : ∫ ω : RoundingSpace V,
      (H.totalCoverTime (kernelAlphaPointRounding (zV (gmsscKernel betaGMSSC) x) ω) : ℝ)
        ∂(roundingMeasure V) ≤
      (4509 / 1000) * (H.optCoverTime : ℝ) := by linarith
  have hzV_nn : ∀ v t, 0 ≤ zV (gmsscKernel betaGMSSC) x v t := fun v t ↦
    kernelApply_nonneg (gmsscKernel_nonneg (le_of_lt betaGMSSC_pos)) (hLP.x_nonneg v) t
  exact ⟨⟨x, u, hLP, hopt, happrox, hopt_bound⟩,
    exists_schedule_totalCoverTime_le_expect H hzV_nn hopt_bound⟩

end Papers.arxiv_2605_10031
