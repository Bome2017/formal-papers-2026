module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Atenas, Minh N. Dao, Matthew K. Tam,
   "Variable Stepsize Distributed Forward-Backward Splitting Methods as Relocated Fixed-Point
   Iterations", arXiv:2601.15531v2, https://arxiv.org/abs/2601.15531. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Perturbation
public import Papers.arxiv_2601_15531.DistributedRelocator

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Stepsize Variation, Iterates, and Auxiliary Skew-Perturbed Operator

Formalization of Remark `\label{r:Lip-const}`, the relocated distributed forward-backward
scheme `\eqref{e:var-FB}`, Proposition `\label{p:aux-1}`, and Lemma `\label{l:aux}` of Atenas,
Dao, and Tam (`arXiv:2601.15531v2`, *Variable Stepsize Distributed Forward-Backward Splitting
Methods as Relocated Fixed-Point Iterations*):

1. **Stepsize variation and Lipschitz series**: any convergent positive
   stepsize sequence $(\gamma_k)$ with summable positive jumps $\sum_k (\gamma_{k+1} - \gamma_k)_+
   < \infty$ has finite total variation $\sum_k |\gamma_{k+1} - \gamma_k| < \infty$ and satisfies
   both $\sum_k (\mathcal{L}_{\gamma_{k+1} \gets \gamma_k} - 1) < \infty$ and
   $\sum_k (\mathcal{L}_{\gamma_{k+1} \gets \gamma_k}^2 - 1) < \infty$.
2. **Relocated fixed-point convergence and zero-mean consensus**: weak
   convergence of $(\mathbf{z}_k)$ and $(\mathbf{w}_k)$ to a common fixed point
   $\bar{\mathbf{z}} \in \mathrm{Fix}(T_{\bar\theta, \bar\gamma})$, strong residual decay
   $\mathbf{z}_k - T_{\theta_k, \gamma_k}(\mathbf{z}_k) \to 0$, and $\sum_i s_i \mathbf{x}_{k,i}
   \to 0$ whenever $\sum_i s_i = 0$.
3. **Auxiliary skew-perturbed operator**: maximal monotonicity of $\mathcal{S}$
   under entrywise nonnegativity $P_{ij} \ge 0$, graph inclusion
   $\mathbf{p}^\gamma(\mathbf{z}) \in \mathcal{S}(\mathbf{q}^\gamma(\mathbf{z}))$, and the
   repaired zero-sum identity with $\mathbf{x}_j$.

## Main declarations

- `summable_abs_sub_of_tendsto_of_summable_posPart`,
  `summable_fbRelocatorLipConst_sub_one`,
  `summable_fbRelocatorLipConst_sq_sub_one`
- `distFBStepW`, `distFBIterZ`,
  `distFBIterX`, `distFBIterW`
- `distFBIter_tendsto_fixedPoint_and_ortho_zero`
- `auxF`, `auxSkewMatrix`, `auxOpS`,
  `auxU`, `auxDelta`, `auxP`,
  `auxQ`, `isMaximalMonotone_auxOpS` (`\label{l:aux}`(i)),
  `auxP_mem_auxOpS_and_sum_eq_zero` (`\label{l:aux}`(ii))

## Source correspondence

- Section 4: `\label{r:Lip-const}`
  (`summable_abs_sub_of_tendsto_of_summable_posPart`,
  `summable_fbRelocatorLipConst_sub_one`, `summable_fbRelocatorLipConst_sq_sub_one`),
  `\eqref{e:var-FB}` (`distFBIterZ`, `distFBIterX`, `distFBIterW`).
- Appendix A: `\label{p:aux-1}`
  (`distFBIter_tendsto_fixedPoint_and_ortho_zero`), `\label{l:aux}`
  (`isMaximalMonotone_auxOpS`, `auxP_mem_auxOpS_and_sum_eq_zero`).

## Formalization notes

- Lemma `\label{l:aux}`(i) omits entrywise nonnegativity $P_{ij} \ge 0$ (required for $F_i$ to be
  monotone when $P$ has negative entries).
- Lemma `\label{l:aux}`(ii) prints $N_{ij} \mathbf{x}_i^\gamma(\mathbf{z})$ instead of
  $N_{ij} \mathbf{x}_j^\gamma(\mathbf{z})$.
-/

public section

open Bornology Filter Set Topology
open scoped InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2601_15531

open MonotoneOperator

/-! ### Internal Convergence Helpers -/

section InternalHelpers

private lemma isBounded_range_of_tendsto {E : Type*} [NormedAddCommGroup E] {x : ℕ → E} {xBar : E}
    (hx : Tendsto x atTop (𝓝 xBar)) : Bornology.IsBounded (Set.range x) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx 1 zero_lt_one
  let M : ℝ := (Finset.range (N + 1)).sup' (by simp) (fun k ↦ ‖x k‖)
  refine isBounded_iff_forall_norm_le.mpr ⟨max M (‖xBar‖ + 1), ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases le_or_gt k N with hk | hk
  · exact le_max_of_le_left
      (Finset.le_sup' (fun j ↦ ‖x j‖) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · have hd : ‖x k - xBar‖ < 1 := dist_eq_norm (x k) xBar ▸ hN k hk.le
    exact le_max_of_le_right (by linarith [norm_le_insert' (x k) xBar])

private lemma tendsto_sum_zero {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa only [add_zero] using
      (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma eventually_ge_of_pos_lt_liminf_ereal {f : ℕ → ℝ}
    (hlim : (0 : EReal) < Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop) :
    ∃ δ > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, δ ≤ f k := by
  by_cases htop : Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop = ⊤
  · refine ⟨1, zero_lt_one, ?_⟩
    have hev : ∀ᶠ k in atTop, ((1 : ℝ) : EReal) < ((f k : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf (by rw [htop]; exact EReal.coe_lt_top 1)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
    exact ⟨k₀, fun k hk ↦ (EReal.coe_lt_coe_iff.mp (hk₀ k hk)).le⟩
  · have hbot : Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop ≠ ⊥ := by
      intro hb; rw [hb] at hlim; exact not_lt_bot hlim
    set L : ℝ := (Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop).toReal
    have hL_eq : (L : EReal) = Filter.liminf (fun k ↦ ((f k : ℝ) : EReal)) atTop :=
      EReal.coe_toReal htop hbot
    have hL_pos : 0 < L := by rw [← EReal.coe_lt_coe_iff, hL_eq]; exact hlim
    have hev : ∀ᶠ k in atTop, (((L / 2 : ℝ) : ℝ) : EReal) < ((f k : ℝ) : EReal) :=
      Filter.eventually_lt_of_lt_liminf (by rw [← hL_eq, EReal.coe_lt_coe_iff]; linarith)
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp hev
    exact ⟨L / 2, half_pos hL_pos, k₀, fun k hk ↦ (EReal.coe_lt_coe_iff.mp (hk₀ k hk)).le⟩

end InternalHelpers

/-! ### Stepsize Total Variation and Relocator Lipschitz Summability (`r:Lip-const`) -/

section LipSummability

/-- **Remark `\label{r:Lip-const}` (total variation equivalence)**: a sequence $(\gamma_k)$ in
$\mathbb{R}$ converging to $\bar{\gamma}$ with $\sum_k \max(\gamma_{k+1} - \gamma_k, 0) < \infty$
has summable absolute differences $\sum_k |\gamma_{k+1} - \gamma_k| < \infty$. -/
theorem summable_abs_sub_of_tendsto_of_summable_posPart {γ : ℕ → ℝ} {γBar : ℝ}
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hpos : Summable (fun k ↦ max (γ (k + 1) - γ k) 0)) :
    Summable (fun k ↦ |γ (k + 1) - γ k|) := by
  let p : ℕ → ℝ := fun k ↦ max (γ (k + 1) - γ k) 0
  let q : ℕ → ℝ := fun k ↦ max (-(γ (k + 1) - γ k)) 0
  have hq_nn : ∀ k, 0 ≤ q k := fun _ ↦ le_max_right _ _
  have hpq_diff : ∀ k, p k - q k = γ (k + 1) - γ k := fun k ↦ by
    dsimp only [p, q]
    rcases le_total 0 (γ (k + 1) - γ k) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
  have hpq_add : ∀ k, |γ (k + 1) - γ k| = p k + q k := fun k ↦ by
    dsimp only [p, q]
    rcases le_total 0 (γ (k + 1) - γ k) with h | h
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto hγ_lim)
  have hγ_le : ∀ k, |γ k| ≤ B := fun k ↦ by
    simpa [Real.norm_eq_abs] using hB (γ k) (Set.mem_range_self k)
  have hq_sum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, q k ≤ (∑' k, p k) + 2 * B := fun N ↦ by
    have htel : ∑ k ∈ Finset.range N, (γ (k + 1) - γ k) = γ N - γ 0 :=
      Finset.sum_range_sub γ N
    have hsub : ∑ k ∈ Finset.range N, p k - ∑ k ∈ Finset.range N, q k = γ N - γ 0 := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.sum_congr rfl fun k _ ↦ hpq_diff k).trans htel
    have hp_le : ∑ k ∈ Finset.range N, p k ≤ ∑' k, p k :=
      hpos.sum_le_tsum (Finset.range N) fun _ _ ↦ le_max_right _ _
    have hN0 : γ 0 - γ N ≤ 2 * B := by
      have h0 := le_abs_self (γ 0)
      have hN := neg_le_abs (γ N)
      linarith [hγ_le 0, hγ_le N]
    linarith
  have hq_sum : Summable q := summable_of_sum_range_le hq_nn hq_sum_le
  simpa only [hpq_add] using hpos.add hq_sum

/-- **Remark `\label{r:Lip-const}`**: if $\gamma_k > 0$ for all $k$,
$\gamma_k \to \bar{\gamma} > 0$, and $\sum_k \max(\gamma_{k+1} - \gamma_k, 0) < \infty$ (with
$d_i > 0$ and $\beta \ge 0$), then $\sum_k (\mathcal{L}_{\gamma_{k+1} \gets \gamma_k} - 1) <
\infty$. -/
theorem summable_fbRelocatorLipConst_sub_one {n p m : ℕ}
    {d : Fin n → ℝ} (hd_pos : ∀ i, 0 < d i)
    (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {γ : ℕ → ℝ} {γBar : ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγBar_pos : 0 < γBar)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hpos : Summable (fun k ↦ max (γ (k + 1) - γ k) 0)) :
    Summable (fun k ↦ fbRelocatorLipConst d M N P R β (γ (k + 1)) (γ k) - 1) := by
  have habs_sum : Summable (fun k ↦ |γ (k + 1) - γ k|) :=
    summable_abs_sub_of_tendsto_of_summable_posPart hγ_lim hpos
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    ((tendsto_order.mp hγ_lim).1 (γBar / 2) (half_lt_self hγBar_pos))
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto hγ_lim)
  let γHigh : ℝ := max 1 B
  have hγ_le_high : ∀ k, γ k ≤ γHigh := fun k ↦ by
    have hb : |γ k| ≤ B := by simpa [Real.norm_eq_abs] using hB (γ k) (Set.mem_range_self k)
    exact (le_abs_self _).trans (hb.trans (le_max_right 1 B))
  let Cbar : ℝ := eMapLipConst d M N P R β γHigh
  let Kconst : ℝ := (1 + ‖kroneckerActCLM (H := ℝ) M.pinv‖ * Cbar) / (γBar / 2)
  have habs_shift : Summable (fun k ↦ Kconst * |γ (k + K₀ + 1) - γ (k + K₀)|) := by
    have hs : Summable (fun k ↦ |γ (k + K₀ + 1) - γ (k + K₀)|) := by
      simpa only [Nat.add_right_comm] using (summable_nat_add_iff K₀).mpr habs_sum
    exact hs.mul_left Kconst
  have htail : Summable (fun k ↦
      fbRelocatorLipConst d M N P R β (γ (k + K₀ + 1)) (γ (k + K₀)) - 1) := by
    refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) habs_shift
    · rw [fbRelocatorLipConst_def]
      exact sub_nonneg.mpr (le_max_left _ _)
    · have hk_ge : K₀ ≤ k + K₀ := Nat.le_add_left K₀ k
      have hlow : γBar / 2 < γ (k + K₀) := hK₀ (k + K₀) hk_ge
      have hgk_pos : 0 < γ (k + K₀) := hγ_pos (k + K₀)
      have he_le : eMapLipConst d M N P R β (γ (k + K₀)) ≤ Cbar :=
        eMapLipConst_mono_gamma hd_pos M N P R hβ hgk_pos.le (hγ_le_high (k + K₀))
      have h1_div : |1 - γ (k + K₀ + 1) / γ (k + K₀)| =
          |γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀) := by
        rw [show (1 : ℝ) - γ (k + K₀ + 1) / γ (k + K₀) =
          -(γ (k + K₀ + 1) - γ (k + K₀)) / γ (k + K₀) by field_simp [hgk_pos.ne']; ring,
          abs_div, abs_neg, abs_of_pos hgk_pos]
      have hdiv_sub : γ (k + K₀ + 1) / γ (k + K₀) - 1 ≤
          |γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀) := by
        have hrew : γ (k + K₀ + 1) / γ (k + K₀) - 1 =
            (γ (k + K₀ + 1) - γ (k + K₀)) / γ (k + K₀) := by field_simp [hgk_pos.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_right (le_abs_self _) hgk_pos.le
      let term : ℝ := (γ (k + K₀ + 1) / γ (k + K₀) - 1) +
        |1 - γ (k + K₀ + 1) / γ (k + K₀)| * ‖kroneckerActCLM (H := ℝ) M.pinv‖ *
          eMapLipConst d M N P R β (γ (k + K₀))
      have hmax_sub : fbRelocatorLipConst d M N P R β (γ (k + K₀ + 1)) (γ (k + K₀)) - 1 ≤
          max 0 term := by
        rw [fbRelocatorLipConst_def]
        refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
        · linarith [le_max_left (0 : ℝ) term]
        · dsimp only [term]; linarith [le_max_right (0 : ℝ) term]
      have hrhs_le : term ≤ Kconst * |γ (k + K₀ + 1) - γ (k + K₀)| := by
        dsimp only [term]
        rw [h1_div]
        have hterm2 : (|γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀)) *
              ‖kroneckerActCLM (H := ℝ) M.pinv‖ * eMapLipConst d M N P R β (γ (k + K₀)) ≤
            (|γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀)) *
              (‖kroneckerActCLM (H := ℝ) M.pinv‖ * Cbar) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left he_le (norm_nonneg _))
            (div_nonneg (abs_nonneg _) hgk_pos.le)
        have hsum_gk : (|γ (k + K₀ + 1) - γ (k + K₀)| / γ (k + K₀)) *
              (1 + ‖kroneckerActCLM (H := ℝ) M.pinv‖ * Cbar) ≤
            (|γ (k + K₀ + 1) - γ (k + K₀)| / (γBar / 2)) *
              (1 + ‖kroneckerActCLM (H := ℝ) M.pinv‖ * Cbar) := by
          refine mul_le_mul_of_nonneg_right ?_
            (add_nonneg zero_le_one (mul_nonneg (norm_nonneg _)
              (eMapLipConst_nonneg _ _ _ _ _ _ _)))
          exact div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hγBar_pos) hlow.le
        have hK_rew : (|γ (k + K₀ + 1) - γ (k + K₀)| / (γBar / 2)) *
              (1 + ‖kroneckerActCLM (H := ℝ) M.pinv‖ * Cbar) =
            Kconst * |γ (k + K₀ + 1) - γ (k + K₀)| := by
          dsimp only [Kconst]; ring
        linarith
      have hK_nn : 0 ≤ Kconst * |γ (k + K₀ + 1) - γ (k + K₀)| := by
        dsimp only [Kconst]
        have hC_nn : 0 ≤ Cbar := eMapLipConst_nonneg _ _ _ _ _ _ _
        positivity
      exact hmax_sub.trans (max_le hK_nn hrhs_le)
  exact (summable_nat_add_iff K₀).mp
    (by simpa only [Nat.add_right_comm] using htail)

/-- If $L_k \ge 1$ and $\sum_k (L_k - 1) < \infty$, then $\sum_k (L_k^2 - 1) < \infty$. -/
theorem summable_sq_sub_one_of_summable_sub_one {L : ℕ → ℝ}
    (hL : ∀ k, 1 ≤ L k) (hsum : Summable (fun k ↦ L k - 1)) :
    Summable (fun k ↦ L k ^ 2 - 1) := by
  have hlim : Tendsto (fun k ↦ L k - 1) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 1 zero_lt_one)
  have htail : Summable (fun k ↦ L (k + K₀) ^ 2 - 1) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ sub_nonneg.mpr (one_le_pow₀ (hL (k + K₀)))) (fun k ↦ ?_)
      (((summable_nat_add_iff K₀).mpr hsum).mul_left 3)
    have hk1 : L (k + K₀) - 1 < 1 := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    have hk_ge : 1 ≤ L (k + K₀) := hL (k + K₀)
    nlinarith
  exact (summable_nat_add_iff K₀).mp htail

/-- Squared-Lipschitz excess summability
$\sum_k (\mathcal{L}_{\gamma_{k+1} \gets \gamma_k}^2 - 1) < \infty$ under
$\gamma_k \to \bar{\gamma} > 0$ and $\sum_k (\gamma_{k+1} - \gamma_k)_+ < \infty$. -/
theorem summable_fbRelocatorLipConst_sq_sub_one {n p m : ℕ}
    {d : Fin n → ℝ} (hd_pos : ∀ i, 0 < d i)
    (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {γ : ℕ → ℝ} {γBar : ℝ}
    (hγ_pos : ∀ k, 0 < γ k) (hγBar_pos : 0 < γBar)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hpos : Summable (fun k ↦ max (γ (k + 1) - γ k) 0)) :
    Summable (fun k ↦ fbRelocatorLipConst d M N P R β (γ (k + 1)) (γ k) ^ 2 - 1) :=
  summable_sq_sub_one_of_summable_sub_one
    (fun k ↦ by rw [fbRelocatorLipConst_def]; exact le_max_left _ _)
    (summable_fbRelocatorLipConst_sub_one hd_pos M N P R hβ hγ_pos hγBar_pos hγ_lim hpos)

end LipSummability

/-! ### Variable-Stepsize Distributed Forward-Backward Iterates and Proposition `p:aux-1` -/

section IteratesAndAux1

variable {n p m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Intermediate relaxed step $\mathbf{w}_k = \mathbf{z}_k -
\lambda_k \theta_k \mathbf{M}^\top \mathbf{x}^{\gamma_k}(\mathbf{z}_k)$ (`\eqref{e:var-FB}`). -/
@[expose] noncomputable def distFBStepW
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X)
    (θ γ lam : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) : PiLp 2 (fun _ : Fin m ↦ X) :=
  z - (lam * θ) • kroneckerActLp Mᵀ (fbResolvent d M N P R A B γ z)

/-- Definitional unfolding of `distFBStepW`. -/
theorem distFBStepW_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X)
    (θ γ lam : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    distFBStepW d M N P R A B θ γ lam z =
      z - (lam * θ) • kroneckerActLp Mᵀ (fbResolvent d M N P R A B γ z) :=
  rfl

/-- Equivalence `(1 - λ) z + λ fbOp ... θ γ z = distFBStepW ... θ γ λ z`. -/
theorem distFBStepW_eq_affine
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X)
    (θ γ lam : ℝ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    distFBStepW d M N P R A B θ γ lam z =
      (1 - lam) • z + lam • fbOp d M N P R A B θ γ z := by
  rw [distFBStepW_def, fbOp_def]
  module

/-- Governing iterate sequence $(\mathbf{z}_k)$ of `\eqref{e:var-FB}` with relocator family `Q`. -/
@[expose] noncomputable def distFBIterZ
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    ℕ → PiLp 2 (fun _ : Fin m ↦ X)
  | 0 => z₀
  | k + 1 =>
    Q (γ (k + 1)) (γ k)
      (distFBStepW d M N P R A B (θ k) (γ k) (lam k)
        (distFBIterZ d M N P R A B Q θ γ lam z₀ k))

/-- Initial value `distFBIterZ ... 0 = z₀`. -/
@[simp, grind =]
theorem distFBIterZ_zero
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) :
    distFBIterZ d M N P R A B Q θ γ lam z₀ 0 = z₀ :=
  rfl

/-- Recursive step `distFBIterZ ... (k + 1)`. -/
@[simp, grind =]
theorem distFBIterZ_succ
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) (k : ℕ) :
    distFBIterZ d M N P R A B Q θ γ lam z₀ (k + 1) =
      Q (γ (k + 1)) (γ k)
        (distFBStepW d M N P R A B (θ k) (γ k) (lam k)
          (distFBIterZ d M N P R A B Q θ γ lam z₀ k)) :=
  rfl

/-- Exact agreement between `distFBIterZ` and Section 3's `relocIter`. -/
theorem distFBIterZ_eq_relocIter
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) (k : ℕ) :
    distFBIterZ d M N P R A B Q θ γ lam z₀ k =
      relocIter (fbOp d M N P R A B) Q θ γ lam z₀ k := by
  induction k with
  | zero => rfl
  | succ r ih =>
    rw [distFBIterZ_succ, relocIter_succ, ih, distFBStepW_eq_affine]

/-- Shadow resolvent sequence $\mathbf{x}_k = \mathbf{x}^{\gamma_k}(\mathbf{z}_k)$
(`\eqref{e:var-FB}`). -/
@[expose] noncomputable def distFBIterX
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) (k : ℕ) :
    PiLp 2 (fun _ : Fin n ↦ X) :=
  fbResolvent d M N P R A B (γ k) (distFBIterZ d M N P R A B Q θ γ lam z₀ k)

/-- Definitional unfolding of `distFBIterX`. -/
theorem distFBIterX_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) (k : ℕ) :
    distFBIterX d M N P R A B Q θ γ lam z₀ k =
      fbResolvent d M N P R A B (γ k) (distFBIterZ d M N P R A B Q θ γ lam z₀ k) :=
  rfl

/-- Intermediate sequence $\mathbf{w}_k = \mathbf{z}_k -
\lambda_k \theta_k \mathbf{M}^\top \mathbf{x}_k$ (`\eqref{e:var-FB}`). -/
@[expose] noncomputable def distFBIterW
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) (k : ℕ) :
    PiLp 2 (fun _ : Fin m ↦ X) :=
  distFBStepW d M N P R A B (θ k) (γ k) (lam k) (distFBIterZ d M N P R A B Q θ γ lam z₀ k)

/-- Definitional unfolding of `distFBIterW`. -/
theorem distFBIterW_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X)
    (Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X))
    (θ γ lam : ℕ → ℝ) (z₀ : PiLp 2 (fun _ : Fin m ↦ X)) (k : ℕ) :
    distFBIterW d M N P R A B Q θ γ lam z₀ k =
      distFBStepW d M N P R A B (θ k) (γ k) (lam k) (distFBIterZ d M N P R A B Q θ γ lam z₀ k) :=
  rfl

/-- **Proposition `\label{p:aux-1}`**: under the assumptions of Theorem
`\label{t:dist-FB-convergence}` (for any relocator family `Q` on `Γ` with summable Lipschitz
excess $\sum_k (L_{\gamma_{k+1} \gets \gamma_k} - 1) < \infty$, including `fbRelocator` when
$\sum_k (\gamma_{k+1} - \gamma_k)_+ < \infty$),
1. $(\mathbf{z}_k)$ converges weakly to a point $\bar{\mathbf{z}} \in
   \mathrm{Fix}(T_{\bar\theta, \bar\gamma})$ for every $\bar{\theta} > 0$, $(\mathbf{w}_k)$
   converges weakly to $\bar{\mathbf{z}}$, and
   $\mathbf{z}_k - T_{\theta_k, \gamma_k}(\mathbf{z}_k) \to 0$ strongly;
2. for every $s \in \mathbb{R}^n$ with $\sum_{i=1}^n s_i = 0$,
   $\sum_{i=1}^n s_i \mathbf{x}_{k,i} \to 0$ strongly. -/
theorem distFBIter_tendsto_fixedPoint_and_ortho_zero [CompleteSpace X]
    (hn : 2 ≤ n)
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    (hStand : IsDistFBStand d M N P R)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β : ℝ}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hβ : 0 < β) (hB : ∀ j, IsCocoercive β⁻¹ (B j))
    (hzer : (zeroSet (opAdd (opSum Finset.univ A) (ofFun fun x ↦ ∑ j : Fin p, B j x))).Nonempty)
    {Γ : Set ℝ} (hΓ_pos : ∀ γ ∈ Γ, 0 < γ)
    (hΓ_upper : ∀ γ ∈ Γ, γ * fbCocoConstant P R M β < 2)
    {Q : ℝ → ℝ → PiLp 2 (fun _ : Fin m ↦ X) → PiLp 2 (fun _ : Fin m ↦ X)}
    {L : ℝ → ℝ → ℝ}
    {θ γ lam : ℕ → ℝ} {γBar : ℝ} (z₀ : PiLp 2 (fun _ : Fin m ↦ X))
    {θMin θMax lamMin : ℝ} (hθMin : 0 < θMin)
    (hθ_bounds : ∀ k, θMin ≤ θ k ∧ θ k ≤ θMax)
    (hlamMin : 0 < lamMin) (hlam_ge : ∀ k, lamMin ≤ lam k)
    (hγ_mem : ∀ k, γ k ∈ Γ) (hγBar_mem : γBar ∈ Γ)
    (hγ_lim : Tendsto γ atTop (𝓝 γBar))
    (hQ : IsFixedPointRelocator Γ (fun δ ↦ fbOp d M N P R A B θMin δ) Q L)
    (hL_sum : Summable (fun k ↦ L (γ (k + 1)) (γ k) - 1))
    (hliminf : (0 : EReal) < Filter.liminf
      (fun k ↦ ((2 - γ k * fbCocoConstant P R M β - 2 * lam k * θ k : ℝ) : EReal)) atTop) :
    ∃ zBar : PiLp 2 (fun _ : Fin m ↦ X),
      (∀ θBar > 0, zBar ∈ Function.fixedPoints (fbOp d M N P R A B θBar γBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
          (distFBIterZ d M N P R A B Q θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
          (distFBIterW d M N P R A B Q θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X)) zBar)) ∧
      Tendsto (fun k ↦ distFBIterZ d M N P R A B Q θ γ lam z₀ k -
          fbOp d M N P R A B (θ k) (γ k) (distFBIterZ d M N P R A B Q θ γ lam z₀ k))
        atTop (𝓝 0) ∧
      (∀ s : Fin n → ℝ, ∑ i : Fin n, s i = 0 →
        Tendsto (fun k ↦ ∑ i : Fin n, s i • distFBIterX d M N P R A B Q θ γ lam z₀ k i)
          atTop (𝓝 0)) := by
  have : NeZero n := ⟨by omega⟩
  set μ : ℝ := fbCocoConstant P R M β
  have hμ_nn : 0 ≤ μ := fbCocoConstant_nonneg P R M hβ.le
  let Θ : Set ℝ := Set.Icc θMin θMax
  let η : ℝ → ℝ → ℝ := fun θ' γ' ↦ 2 * θ' / (2 - γ' * μ)
  have hΘ_closed : IsClosed Θ := isClosed_Icc
  have hθMax_pos : 0 < θMax := hθMin.trans_le (hθ_bounds 0).1 |>.trans_le (hθ_bounds 0).2
  have hT_ca : ∀ θ' ∈ Θ, ∀ γ' ∈ Γ, IsConicallyAveraged (η θ' γ') (fbOp d M N P R A B θ' γ') :=
    fun θ' hθ' γ' hγ' ↦
      fbOp_isConicallyAveraged_of_stand hn hStand hA hβ hB (hθMin.trans_le hθ'.1)
        (hΓ_pos γ' hγ') (hΓ_upper γ' hγ')
  have hfix_indep : ∀ θ₁ > 0, ∀ θ₂ > 0, ∀ γ' : ℝ,
      Function.fixedPoints (fbOp d M N P R A B θ₁ γ') =
        Function.fixedPoints (fbOp d M N P R A B θ₂ γ') := fun θ₁ hθ₁ θ₂ hθ₂ γ' ↦ by
    ext z
    rw [mem_fixedPoints_fbOp_iff_const hStand.ker_transpose d N P R A B hθ₁,
      mem_fixedPoints_fbOp_iff_const hStand.ker_transpose d N P R A B hθ₂]
  have hfix_eq : ∀ θ' ∈ Θ, ∀ γ' ∈ Γ,
      Function.fixedPoints (fbOp d M N P R A B θ' γ') =
        Function.fixedPoints (fbOp d M N P R A B θMin γ') :=
    fun θ' hθ' γ' _ ↦ hfix_indep θ' (hθMin.trans_le hθ'.1) θMin hθMin γ'
  have hfix_ne : ∀ γ' ∈ Γ, (Function.fixedPoints (fbOp d M N P R A B θMin γ')).Nonempty :=
    fun γ' hγ' ↦ (nonempty_fixedPoints_fbOp_iff_nonempty_zeroSet_of_stand hn hStand hA
      hθMin (hΓ_pos γ' hγ')).mpr hzer
  have hB_cont : ∀ j, Continuous (B j) :=
    fun j ↦ ((hB j).lipschitzWith (inv_pos.mpr hβ)).continuous
  have hT_cont : ∀ z : PiLp 2 (fun _ : Fin m ↦ X),
      ContinuousOn (fun q : ℝ × ℝ ↦ fbOp d M N P R A B q.1 q.2 z) (Θ ×ˢ Γ) := fun z ↦
    (fbOp_continuousOn M N P R hA (hStand.pos_diag hn) hB_cont z).mono
      (Set.prod_mono (Set.subset_univ Θ) fun γ' hγ' ↦ hΓ_pos γ' hγ')
  have hθ_bd : Bornology.IsBounded (Set.range θ) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max |θMin| |θMax|, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [Real.norm_eq_abs]
    exact abs_le_max_abs_abs (hθ_bounds k).1 (hθ_bounds k).2
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ hlamMin.trans_le (hlam_ge k)
  obtain ⟨δ₀, hδ₀_pos, k₀, hk₀⟩ := eventually_ge_of_pos_lt_liminf_ereal hliminf
  have hliminf_rate : (0 : EReal) < Filter.liminf
      (fun k ↦ (((η (θ k) (γ k))⁻¹ * lam k *
        (1 - η (θ k) (γ k) * lam k) : ℝ) : EReal)) atTop := by
    let cRate : ℝ := lamMin * δ₀ / (2 * θMax)
    have hcRate_pos : 0 < cRate := by dsimp only [cRate]; positivity
    have hev : ∀ᶠ k in atTop,
        ((cRate : ℝ) : EReal) ≤
          (((η (θ k) (γ k))⁻¹ * lam k * (1 - η (θ k) (γ k) * lam k) : ℝ) : EReal) := by
      refine eventually_atTop.mpr ⟨k₀, fun k hk ↦ EReal.coe_le_coe_iff.mpr ?_⟩
      have hden_pos : 0 < 2 - γ k * μ := sub_pos.mpr (hΓ_upper (γ k) (hγ_mem k))
      have hθk_pos : 0 < θ k := hθMin.trans_le (hθ_bounds k).1
      have hrew : (η (θ k) (γ k))⁻¹ * lam k * (1 - η (θ k) (γ k) * lam k) =
          (lam k * (2 - γ k * μ - 2 * lam k * θ k)) / (2 * θ k) := by
        dsimp only [η]
        field_simp [hθk_pos.ne', hden_pos.ne']
      rw [hrew]
      have hnum : lamMin * δ₀ ≤ lam k * (2 - γ k * μ - 2 * lam k * θ k) :=
        mul_le_mul (hlam_ge k) (hk₀ k hk) hδ₀_pos.le (hlam_pos k).le
      calc cRate = (lamMin * δ₀) / (2 * θMax) := rfl
        _ ≤ (lam k * (2 - γ k * μ - 2 * lam k * θ k)) / (2 * θMax) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ ≤ (lam k * (2 - γ k * μ - 2 * lam k * θ k)) / (2 * θ k) := by
            have hnum_nn : 0 ≤ lam k * (2 - γ k * μ - 2 * lam k * θ k) :=
              (mul_nonneg hlamMin.le hδ₀_pos.le).trans hnum
            exact div_le_div_of_nonneg_left hnum_nn (by positivity)
              (by linarith [(hθ_bounds k).2])
    exact lt_of_lt_of_le (EReal.coe_pos.mpr hcRate_pos) (Filter.le_liminf_of_le ⟨⊤, by simp⟩ hev)
  have hliminf_η : (0 : EReal) < Filter.liminf
      (fun k ↦ ((η (θ k) (γ k) : ℝ) : EReal)) atTop := by
    have hev : ∀ᶠ k in atTop, ((θMin : ℝ) : EReal) ≤ ((η (θ k) (γ k) : ℝ) : EReal) := by
      refine Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr ?_
      have hden_pos : 0 < 2 - γ k * μ := sub_pos.mpr (hΓ_upper (γ k) (hγ_mem k))
      have hden_le : 2 - γ k * μ ≤ 2 := by nlinarith [hμ_nn, hΓ_pos (γ k) (hγ_mem k)]
      calc θMin = 2 * θMin / 2 := by ring
        _ ≤ 2 * θ k / 2 := by gcongr; exact (hθ_bounds k).1
        _ ≤ 2 * θ k / (2 - γ k * μ) :=
            div_le_div_of_nonneg_left (by linarith [(hθ_bounds k).1]) hden_pos hden_le
    exact lt_of_lt_of_le (EReal.coe_pos.mpr hθMin) (Filter.le_liminf_of_le ⟨⊤, by simp⟩ hev)
  obtain ⟨_, _, hres_reloc⟩ := relocIter_isBounded_and_residual_tendsto_zero
    hT_ca hfix_eq hfix_ne hQ z₀ hθ_bounds hγ_mem hγBar_mem hγ_lim hL_sum hlam_pos hliminf_rate
  obtain ⟨zBar, hzBar_mem, hz_weak_reloc, _⟩ := relocIter_tendsto_toWeakSpace
    hΘ_closed hT_ca hfix_eq hfix_ne hQ hT_cont z₀ hθ_bounds hθ_bd hγ_mem hγBar_mem hγ_lim
    hL_sum hlam_pos hliminf_rate hliminf_η
  have hz_weak : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
        (distFBIterZ d M N P R A B Q θ γ lam z₀ k))
      atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X)) zBar)) :=
    hz_weak_reloc.congr fun k ↦ by rw [distFBIterZ_eq_relocIter]
  have hres : Tendsto (fun k ↦ distFBIterZ d M N P R A B Q θ γ lam z₀ k -
        fbOp d M N P R A B (θ k) (γ k) (distFBIterZ d M N P R A B Q θ γ lam z₀ k))
      atTop (𝓝 0) :=
    hres_reloc.congr fun k ↦ by rw [distFBIterZ_eq_relocIter]
  have hMtx_zero : Tendsto
      (fun k ↦ kroneckerActLp Mᵀ (distFBIterX d M N P R A B Q θ γ lam z₀ k)) atTop (𝓝 0) := by
    have hnorm_res : Tendsto (fun k ↦ ‖distFBIterZ d M N P R A B Q θ γ lam z₀ k -
        fbOp d M N P R A B (θ k) (γ k) (distFBIterZ d M N P R A B Q θ γ lam z₀ k)‖)
        atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hres
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa only [mul_zero] using hnorm_res.const_mul θMin⁻¹)
    have hθk_pos : 0 < θ k := hθMin.trans_le (hθ_bounds k).1
    have hid : distFBIterZ d M N P R A B Q θ γ lam z₀ k -
        fbOp d M N P R A B (θ k) (γ k) (distFBIterZ d M N P R A B Q θ γ lam z₀ k) =
        θ k • kroneckerActLp Mᵀ (distFBIterX d M N P R A B Q θ γ lam z₀ k) := by
      rw [fbOp_def, sub_sub_cancel, distFBIterX_def]
    rw [hid, norm_smul, Real.norm_of_nonneg hθk_pos.le, ← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _)
      ((one_le_inv_mul₀ hθMin).mpr (hθ_bounds k).1)
  have hlam_eventually_ub : ∃ lamMax : ℝ, ∀ k ≥ k₀, lam k ≤ lamMax := by
    refine ⟨1 / θMin, fun k hk ↦ ?_⟩
    have h1 : 0 < 2 - γ k * μ - 2 * lam k * θ k := hδ₀_pos.trans_le (hk₀ k hk)
    have hγμ_nn : 0 ≤ γ k * μ := mul_nonneg (hΓ_pos (γ k) (hγ_mem k)).le hμ_nn
    have hprod_le : lam k * θMin ≤ 1 := by
      have hleθ : lam k * θMin ≤ lam k * θ k :=
        mul_le_mul_of_nonneg_left (hθ_bounds k).1 (hlam_pos k).le
      linarith
    exact (le_div_iff₀ hθMin).mpr (by simpa only [one_div] using hprod_le)
  obtain ⟨lamMax, hlam_ub⟩ := hlam_eventually_ub
  have hzw_zero : Tendsto (fun k ↦ distFBIterZ d M N P R A B Q θ γ lam z₀ k -
      distFBIterW d M N P R A B Q θ γ lam z₀ k) atTop (𝓝 0) := by
    have hnorm_res : Tendsto (fun k ↦ ‖distFBIterZ d M N P R A B Q θ γ lam z₀ k -
        fbOp d M N P R A B (θ k) (γ k) (distFBIterZ d M N P R A B Q θ γ lam z₀ k)‖)
        atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp hres
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (eventually_atTop.mpr ⟨k₀, fun k hk ↦ ?_⟩)
        (by simpa only [mul_zero] using hnorm_res.const_mul lamMax)
    have hrew : distFBIterZ d M N P R A B Q θ γ lam z₀ k -
        distFBIterW d M N P R A B Q θ γ lam z₀ k =
        lam k • (distFBIterZ d M N P R A B Q θ γ lam z₀ k -
          fbOp d M N P R A B (θ k) (γ k) (distFBIterZ d M N P R A B Q θ γ lam z₀ k)) := by
      rw [distFBIterW_def, distFBStepW_eq_affine]
      module
    rw [hrew, norm_smul, Real.norm_of_nonneg (hlam_pos k).le]
    exact mul_le_mul_of_nonneg_right (hlam_ub k hk) (norm_nonneg _)
  have hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
        (distFBIterW d M N P R A B Q θ γ lam z₀ k))
      atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X)) zBar)) := by
    have hzw_weak : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
          (distFBIterZ d M N P R A B Q θ γ lam z₀ k -
            distFBIterW d M N P R A B Q θ γ lam z₀ k))
        atTop (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X)) 0)) :=
      ((toWeakSpaceCLM ℝ (PiLp 2 (fun _ : Fin m ↦ X))).continuous.tendsto 0).comp hzw_zero
    have heq : (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
          (distFBIterW d M N P R A B Q θ γ lam z₀ k)) =
        fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
            (distFBIterZ d M N P R A B Q θ γ lam z₀ k) -
          toWeakSpace ℝ (PiLp 2 (fun _ : Fin m ↦ X))
            (distFBIterZ d M N P R A B Q θ γ lam z₀ k -
              distFBIterW d M N P R A B Q θ γ lam z₀ k) := by
      ext k; rw [← map_sub, sub_sub_cancel]
    rw [heq]
    simpa only [map_zero, sub_zero] using hz_weak.sub hzw_weak
  have hortho : ∀ s : Fin n → ℝ, ∑ i : Fin n, s i = 0 →
      Tendsto (fun k ↦ ∑ i : Fin n, s i • distFBIterX d M N P R A B Q θ γ lam z₀ k i)
        atTop (𝓝 0) := by
    intro s hs
    have hs_mem : WithLp.toLp 2 s ∈ Set.range (kroneckerActLp (H := ℝ) M) :=
      (mem_range_kroneckerActLp_iff (X := ℝ) hStand.ker_transpose).mpr hs
    obtain ⟨v, hv⟩ := hs_mem
    have hlin : ∀ k : ℕ, ∑ i : Fin n, s i • distFBIterX d M N P R A B Q θ γ lam z₀ k i =
        ∑ j : Fin m, v j •
          (kroneckerActLp Mᵀ (distFBIterX d M N P R A B Q θ γ lam z₀ k) j) := fun k ↦ by
      have hsi : ∀ i : Fin n, s i = ∑ j : Fin m, M i j * v j := fun i ↦ by
        have hi := congrArg (fun u : PiLp 2 (fun _ : Fin n ↦ ℝ) ↦ u i) hv.symm
        simpa [kroneckerActLp_apply] using hi
      simp_rw [hsi, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [kroneckerActLp_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_apply, smul_comm]
    simp_rw [hlin]
    have hcoord_zero : ∀ j : Fin m, Tendsto
        (fun k ↦ v j • kroneckerActLp Mᵀ (distFBIterX d M N P R A B Q θ γ lam z₀ k) j)
        atTop (𝓝 0) := fun j ↦ by
      have hj : Tendsto
          (fun k ↦ kroneckerActLp Mᵀ (distFBIterX d M N P R A B Q θ γ lam z₀ k) j)
          atTop (𝓝 0) := by
        have hproj : Continuous (fun u : PiLp 2 (fun _ : Fin m ↦ X) ↦ u j) :=
          (continuous_apply j).comp
            (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ X)).continuous
        have hc := (hproj.tendsto 0).comp hMtx_zero
        exact hc
      simpa only [smul_zero] using hj.const_smul (v j)
    exact tendsto_sum_zero Finset.univ fun j _ ↦ hcoord_zero j
  refine ⟨zBar, fun θBar hθBar ↦ ?_, hz_weak, hw_weak, hres, hortho⟩
  rwa [hfix_indep θBar hθBar θMin hθMin γBar]

end IteratesAndAux1

/-! ### Auxiliary Operator `S` and Lemma `l:aux` -/

section AuxLemma

variable {n p m : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Coordinate cocoercive combination $F_i(x) = \sum_{j < i} P_{ij} B_j(x)$ (`\eqref{e:aux-eq}`). -/
@[expose] def auxF (P : Matrix (Fin n) (Fin p) ℝ) (B : Fin p → X → X) (i : Fin n) (x : X) : X :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)), P i j • B j x

/-- Definitional unfolding of `auxF`. -/
theorem auxF_def (P : Matrix (Fin n) (Fin p) ℝ) (B : Fin p → X → X) (i : Fin n) (x : X) :
    auxF P B i x =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)), P i j • B j x :=
  rfl

/-- Skew-symmetric coupling matrix on `Fin n` putting `-1` in the last column (above the
bottom-right entry) and `+1` in the last row (left of the bottom-right entry). -/
@[expose] def auxSkewMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) + 1 < n ∧ (j : ℕ) + 1 = n then -1
    else if (i : ℕ) + 1 = n ∧ (j : ℕ) + 1 < n then 1
    else 0

/-- Skew-symmetry `(auxSkewMatrix n)ᵀ = -auxSkewMatrix n`. -/
theorem transpose_auxSkewMatrix (n : ℕ) : (auxSkewMatrix n)ᵀ = -auxSkewMatrix n := by
  ext i j
  simp only [auxSkewMatrix, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  split_ifs <;> first | omega | norm_num

/-- Auxiliary operator $\mathcal{S} : X^n \rightrightarrows X^n$ from Lemma `\label{l:aux}`(i). -/
@[expose] noncomputable def auxOpS (P : Matrix (Fin n) (Fin p) ℝ) (A : Fin n → X → Set X)
    (B : Fin p → X → X) :
    PiLp 2 (fun _ : Fin n ↦ X) → Set (PiLp 2 (fun _ : Fin n ↦ X)) :=
  opAdd
    (prodOp fun i : Fin n ↦
      if (i : ℕ) + 1 < n then opInv (opAdd (A i) (ofFun (auxF P B i)))
      else opAdd (A i) (ofFun (auxF P B i)))
    (ofFun (kroneckerActCLM (H := X) (auxSkewMatrix n)))

/-- Auxiliary vector $\mathbf{u}^\gamma(\mathbf{z})_i =
\frac{1}{d_i}\bigl((\mathbf{M}\mathbf{z})_i + (\mathbf{N}\mathbf{x}^\gamma(\mathbf{z}))_{< i}\bigr)$
from Lemma `\label{l:aux}`(ii). -/
@[expose] noncomputable def auxU
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) : X :=
  (d i)⁻¹ • (kroneckerActLp M z i +
    ∑ j ∈ Finset.Iio i, N i j • fbResolvent d M N P R A B γ z j)

/-- Definitional unfolding of `auxU`. -/
theorem auxU_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) :
    auxU d M N P R A B γ z i =
      (d i)⁻¹ • (kroneckerActLp M z i +
        ∑ j ∈ Finset.Iio i, N i j • fbResolvent d M N P R A B γ z j) :=
  rfl

/-- Discrepancy $\Delta_i^\gamma(\mathbf{z}) = F_i(\mathbf{x}_i^\gamma(\mathbf{z})) -
(\mathbf{P}\mathbf{B}\mathbf{R}\mathbf{x}^\gamma(\mathbf{z}))_{< i}$ from Lemma
`\label{l:aux}`(ii). -/
@[expose] noncomputable def auxDelta
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) : X :=
  auxF P B i (fbResolvent d M N P R A B γ z i) -
    fbStepP P R B i (WithLp.ofLp (fbResolvent d M N P R A B γ z))

/-- Definitional unfolding of `auxDelta`. -/
theorem auxDelta_def
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) :
    auxDelta d M N P R A B γ z i =
      auxF P B i (fbResolvent d M N P R A B γ z i) -
        fbStepP P R B i (WithLp.ofLp (fbResolvent d M N P R A B γ z)) :=
  rfl

/-- Auxiliary vector $\mathbf{p}^\gamma(\mathbf{z}) \in X^n$ from Lemma `\label{l:aux}`(ii). -/
@[expose] noncomputable def auxP [NeZero n]
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) : PiLp 2 (fun _ : Fin n ↦ X) :=
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  WithLp.toLp 2 fun i : Fin n ↦
    if (i : ℕ) + 1 < n then
      fbResolvent d M N P R A B γ z i - fbResolvent d M N P R A B γ z last
    else
      ∑ k : Fin n, ((d k / γ) • (auxU d M N P R A B γ z k - fbResolvent d M N P R A B γ z k) +
        auxDelta d M N P R A B γ z k)

/-- Coordinatewise evaluation of `auxP`. -/
theorem auxP_apply [NeZero n]
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) :
    auxP d M N P R A B γ z i =
      if (i : ℕ) + 1 < n then
        fbResolvent d M N P R A B γ z i -
          fbResolvent d M N P R A B γ z ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
      else
        ∑ k : Fin n, ((d k / γ) • (auxU d M N P R A B γ z k - fbResolvent d M N P R A B γ z k) +
          auxDelta d M N P R A B γ z k) :=
  rfl

/-- Auxiliary vector $\mathbf{q}^\gamma(\mathbf{z}) \in X^n$ from Lemma `\label{l:aux}`(ii). -/
@[expose] noncomputable def auxQ
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) : PiLp 2 (fun _ : Fin n ↦ X) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if (i : ℕ) + 1 < n then
      (d i / γ) • (auxU d M N P R A B γ z i - fbResolvent d M N P R A B γ z i) +
        auxDelta d M N P R A B γ z i
    else
      fbResolvent d M N P R A B γ z i

/-- Coordinatewise evaluation of `auxQ`. -/
theorem auxQ_apply
    (d : Fin n → ℝ) (M : Matrix (Fin n) (Fin m) ℝ) (N : Matrix (Fin n) (Fin n) ℝ)
    (P : Matrix (Fin n) (Fin p) ℝ) (R : Matrix (Fin p) (Fin n) ℝ)
    (A : Fin n → X → Set X) (B : Fin p → X → X) (γ : ℝ)
    (z : PiLp 2 (fun _ : Fin m ↦ X)) (i : Fin n) :
    auxQ d M N P R A B γ z i =
      if (i : ℕ) + 1 < n then
        (d i / γ) • (auxU d M N P R A B γ z i - fbResolvent d M N P R A B γ z i) +
          auxDelta d M N P R A B γ z i
      else
        fbResolvent d M N P R A B γ z i :=
  rfl

/-- **Lemma `\label{l:aux}`(i) (repaired with $P_{ij} \ge 0$)**: if $A_1, \dots, A_n$ are maximally
monotone, $B_1, \dots, B_p$ are monotone and $\beta$-Lipschitz, and $P_{ij} \ge 0$ for all $i, j$,
then $\mathcal{S}$ (`auxOpS P A B`) is maximally monotone on $X^n$. -/
theorem isMaximalMonotone_auxOpS [CompleteSpace X]
    {P : Matrix (Fin n) (Fin p) ℝ} (hP_nonneg : ∀ i j, 0 ≤ P i j)
    {A : Fin n → X → Set X} {B : Fin p → X → X} {β : ℝ≥0}
    (hA : ∀ i, IsMaximalMonotone (A i))
    (hB_mono : ∀ j, IsMonotoneOperator (B j))
    (hB_lip : ∀ j, LipschitzWith β (B j)) :
    IsMaximalMonotone (auxOpS P A B) := by
  have hAF : ∀ i : Fin n, IsMaximalMonotone (opAdd (A i) (ofFun (auxF P B i))) := fun i ↦ by
    have hF_mono : IsMonotoneOperator (auxF P B i) := fun x y ↦ by
      simp only [auxF_def, ← Finset.sum_sub_distrib, sum_inner]
      refine Finset.sum_nonneg fun j _ ↦ ?_
      rw [← smul_sub, real_inner_smul_left]
      exact mul_nonneg (hP_nonneg i j) (hB_mono j x y)
    let Ki : ℝ≥0 :=
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)),
        ⟨P i j, hP_nonneg i j⟩ * β
    have hF_lip : LipschitzWith Ki (auxF P B i) := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      rw [dist_eq_norm, dist_eq_norm, auxF_def, auxF_def, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hcoe : (Ki : ℝ) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ (j : ℕ) < (i : ℕ)), P i j * (β : ℝ) := by
        dsimp only [Ki]
        push_cast
        rfl
      rw [hcoe, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hP_nonneg i j), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hP_nonneg i j)
      simpa [dist_eq_norm] using (hB_lip j).dist_le_mul x y
    exact (hA i).add_ofFun_of_lipschitzWith hF_mono hF_lip
  have hdiag : IsMaximalMonotone
      (prodOp fun i : Fin n ↦
        if (i : ℕ) + 1 < n then opInv (opAdd (A i) (ofFun (auxF P B i)))
        else opAdd (A i) (ofFun (auxF P B i))) := by
    refine IsMaximalMonotone.prodOp fun i ↦ ?_
    split_ifs
    · exact (hAF i).opInv
    · exact hAF i
  have hskew : ∀ q : PiLp 2 (fun _ : Fin n ↦ X),
      0 ≤ ⟪q, kroneckerActCLM (H := X) (auxSkewMatrix n) q⟫_ℝ := fun q ↦ by
    rw [real_inner_comm, kroneckerActCLM_apply]
    have hq : ⟪kroneckerActLp (auxSkewMatrix n) q, q⟫_ℝ =
        kroneckerQuadForm (auxSkewMatrix n) (WithLp.ofLp q) := by
      rw [PiLp.inner_apply, kroneckerQuadForm_def]; rfl
    rw [hq, kroneckerQuadForm_eq_zero_of_skew (transpose_auxSkewMatrix n)]
  exact hdiag.add_continuousLinearMap hskew

/-- **Lemma `\label{l:aux}`(ii) (with repaired $\mathbf{x}_j$ sum)**: for $\gamma > 0$, $d_i > 0$,
maximally monotone $A_i$, and $\ker(M^\top) = \mathbb{R}\mathbf{1}$,
$\mathbf{p}^\gamma(\mathbf{z}) \in \mathcal{S}(\mathbf{q}^\gamma(\mathbf{z}))$ and
$\frac{1}{\gamma} \sum_{i=1}^n d_i \mathbf{u}_i^\gamma(\mathbf{z}) -
\frac{1}{\gamma} \sum_{i=1}^n \sum_{j < i} N_{ij} \mathbf{x}_j^\gamma(\mathbf{z}) = 0$. -/
theorem auxP_mem_auxOpS_and_sum_eq_zero [NeZero n] [CompleteSpace X]
    {d : Fin n → ℝ} {M : Matrix (Fin n) (Fin m) ℝ} {N : Matrix (Fin n) (Fin n) ℝ}
    {P : Matrix (Fin n) (Fin p) ℝ} {R : Matrix (Fin p) (Fin n) ℝ}
    {A : Fin n → X → Set X} {B : Fin p → X → X}
    (hA : ∀ i, IsMaximalMonotone (A i)) (hd_pos : ∀ i, 0 < d i)
    (hker : LinearMap.ker Mᵀ.mulVecLin = Submodule.span ℝ {fun _ : Fin n ↦ (1 : ℝ)})
    {γ : ℝ} (hγ : 0 < γ) (z : PiLp 2 (fun _ : Fin m ↦ X)) :
    auxP d M N P R A B γ z ∈ auxOpS P A B (auxQ d M N P R A B γ z) ∧
      γ⁻¹ • ∑ i : Fin n, d i • auxU d M N P R A B γ z i -
        γ⁻¹ • ∑ i : Fin n, ∑ j ∈ Finset.Iio i, N i j • fbResolvent d M N P R A B γ z j = 0 := by
  let x := fbResolvent d M N P R A B γ z
  let u := auxU d M N P R A B γ z
  let Δ := auxDelta d M N P R A B γ z
  let v : Fin n → X := fun i ↦ (d i / γ) • (u i - x i) + Δ i
  have hv_mem : ∀ i : Fin n, v i ∈ opAdd (A i) (ofFun (auxF P B i)) (x i) := fun i ↦ by
    have hres := fbResolvent_apply d M N P R A B γ z i
    rw [fbResolventStep_def] at hres
    have harg_eq : (d i)⁻¹ • (kroneckerActLp M z i +
        ∑ j ∈ Finset.Iio i, N i j • x j - γ • fbStepP P R B i (WithLp.ofLp x)) =
        u i - (γ / d i) • fbStepP P R B i (WithLp.ofLp x) := by
      dsimp only [u, auxU, x]
      rw [smul_sub, smul_smul, div_eq_inv_mul]
    have hmemA := (hA i).sub_resolvent_mem (div_pos hγ (hd_pos i))
      ((d i)⁻¹ • (kroneckerActLp M z i +
        ∑ j ∈ Finset.Iio i, N i j • x j - γ • fbStepP P R B i (WithLp.ofLp x)))
    rw [← hres] at hmemA
    change (γ / d i)⁻¹ • (_ - x i) ∈ A i (x i) at hmemA
    rw [harg_eq] at hmemA
    have hrew : (γ / d i)⁻¹ • ((u i - (γ / d i) • fbStepP P R B i (WithLp.ofLp x)) - x i) =
        (d i / γ) • (u i - x i) - fbStepP P R B i (WithLp.ofLp x) := by
      have hinv : (γ / d i)⁻¹ = d i / γ := inv_div γ (d i)
      have hmul : (d i / γ) * (γ / d i) = 1 := by field_simp [hγ.ne', (hd_pos i).ne']
      calc (γ / d i)⁻¹ • ((u i - (γ / d i) • fbStepP P R B i (WithLp.ofLp x)) - x i)
          = (d i / γ) • ((u i - x i) - (γ / d i) • fbStepP P R B i (WithLp.ofLp x)) := by
            rw [hinv]; congr 1; abel
        _ = (d i / γ) • (u i - x i) - fbStepP P R B i (WithLp.ofLp x) := by
            rw [smul_sub, smul_smul, hmul, one_smul]
    rw [hrew] at hmemA
    refine ⟨(d i / γ) • (u i - x i) - fbStepP P R B i (WithLp.ofLp x), hmemA,
      auxF P B i (x i), rfl, ?_⟩
    dsimp only [v, Δ, auxDelta, x]
    abel
  let last : Fin n := ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩
  let wDiag : PiLp 2 (fun _ : Fin n ↦ X) :=
    WithLp.toLp 2 fun i : Fin n ↦ if (i : ℕ) + 1 < n then x i else v i
  have hwDiag : wDiag ∈
      (prodOp fun i : Fin n ↦
        if (i : ℕ) + 1 < n then opInv (opAdd (A i) (ofFun (auxF P B i)))
        else opAdd (A i) (ofFun (auxF P B i)))
      (auxQ d M N P R A B γ z) := by
    intro i
    change (if (i : ℕ) + 1 < n then x i else v i) ∈
      (if (i : ℕ) + 1 < n then opInv (opAdd (A i) (ofFun (auxF P B i)))
        else opAdd (A i) (ofFun (auxF P B i)))
      (if (i : ℕ) + 1 < n then v i else x i)
    by_cases hi : (i : ℕ) + 1 < n
    · simp only [hi, ↓reduceIte, mem_opInv_iff]
      exact hv_mem i
    · simp only [hi, ↓reduceIte]
      exact hv_mem i
  have hp_eq : wDiag + kroneckerActCLM (H := X) (auxSkewMatrix n) (auxQ d M N P R A B γ z) =
      auxP d M N P R A B γ z := by
    ext i
    rw [PiLp.add_apply, kroneckerActCLM_apply, kroneckerActLp_apply]
    dsimp only [wDiag, auxP, auxQ, auxSkewMatrix]
    by_cases hi : (i : ℕ) + 1 < n
    · have hsum_skew : ∑ j : Fin n,
          (Matrix.of fun r c : Fin n ↦
            if (r : ℕ) + 1 < n ∧ (c : ℕ) + 1 = n then (-1 : ℝ)
            else if (r : ℕ) + 1 = n ∧ (c : ℕ) + 1 < n then 1
            else 0) i j •
          (if (j : ℕ) + 1 < n then v j else x j) = -x last := by
        rw [Finset.sum_eq_single last]
        · have hl1 : (last : ℕ) + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
          simp [hi, hl1]
        · intro j _ hjl
          have hj_ne : (j : ℕ) + 1 ≠ n := fun heq ↦ hjl (Fin.ext (by dsimp [last]; omega))
          have hi_ne : (i : ℕ) + 1 ≠ n := by omega
          simp [hi, hj_ne, hi_ne]
        · intro habs; exact absurd (Finset.mem_univ last) habs
      simp only [hi, ↓reduceIte]
      rw [hsum_skew, ← sub_eq_add_neg]
    · have hi_eq : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
      subst hi_eq
      have hl1 : (last : ℕ) + 1 = n := Nat.sub_add_cancel (NeZero.pos n)
      have hl2 : ¬ ((last : ℕ) + 1 < n) := by omega
      simp only [hl2, ↓reduceIte]
      have hsum_skew : ∑ j : Fin n,
          (Matrix.of fun r c : Fin n ↦
            if (r : ℕ) + 1 < n ∧ (c : ℕ) + 1 = n then (-1 : ℝ)
            else if (r : ℕ) + 1 = n ∧ (c : ℕ) + 1 < n then 1
            else 0) last j •
          (if (j : ℕ) + 1 < n then v j else x j) =
          ∑ j ∈ Finset.univ.erase last, v j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
        have hlast0 : (Matrix.of fun r c : Fin n ↦
            if (r : ℕ) + 1 < n ∧ (c : ℕ) + 1 = n then (-1 : ℝ)
            else if (r : ℕ) + 1 = n ∧ (c : ℕ) + 1 < n then 1
            else 0) last last • (if (last : ℕ) + 1 < n then v last else x last) = 0 := by
          simp [hl1]
        rw [hlast0, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_ne : j ≠ last := Finset.ne_of_mem_erase hj
        have hj_lt : (j : ℕ) + 1 < n := by
          have := j.isLt
          have hval : (j : ℕ) ≠ n - 1 := fun h ↦ hj_ne (Fin.ext h)
          omega
        simp [hl1, hj_lt]
      rw [hsum_skew, ← Finset.add_sum_erase _ _ (Finset.mem_univ last)]
  refine ⟨⟨wDiag, hwDiag, _, rfl, hp_eq⟩, ?_⟩
  rw [← smul_sub]
  have hsum_du : ∑ i : Fin n, d i • auxU d M N P R A B γ z i =
      ∑ i : Fin n, (kroneckerActLp M z i + ∑ j ∈ Finset.Iio i, N i j • x j) :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [auxU, x]
      rw [smul_inv_smul₀ (hd_pos i).ne']
  rw [hsum_du, Finset.sum_add_distrib]
  have hM0 : ∑ i : Fin n, kroneckerActLp M z i = 0 :=
    (mem_range_kroneckerActLp_iff hker).mp ⟨z, rfl⟩
  rw [hM0, zero_add]
  dsimp only [x]
  rw [sub_self, smul_zero]

end AuxLemma

end Papers.arxiv_2601_15531
