module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Sweeney, "Optimizer Memory Makes
   Shuffle Order a First-Order Source of Fine-Tuning Noise", arXiv:2606.29554 (v1),
   https://arxiv.org/abs/2606.29554. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Moments.Covariance
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Horizon Accounting: Diffusion versus Drift

Formalization of Section 7 (`eq:finite-horizon`) and Proposition 4 (`prop:finite-horizon`,
Appendix A.11) of John Sweeney,
*Optimizer Memory Makes Shuffle Order a First-Order Source of Fine-Tuning Noise*
(`arXiv:2606.29554v1`).

## Main declarations

- `Papers.arxiv_2606_29554.finiteHorizon_summable_remainder`: Linear-in-`N_w` remainder bound
  `\|\Delta_{\mathrm{end}} - \eta \sum_p G_p \zeta_p\| \le C N_{\mathrm{w}} \eta^2`
  under summable suffix response (`prop:finite-horizon`, `eq:finite-horizon`).
- `Papers.arxiv_2606_29554.finiteHorizon_crossWindow_sum_bound`: Double-sum bound
  `\|\sum_{q < N_w} \sum_{p < q} \mathrm{crossCorr}(p,q)\| \le C_{\mathrm{sum}} B N_w \eta^2`
  from uniform row/column summability `\sum_{q > p} M_{p,q} \le C_{\mathrm{sum}}`
  (`appendix/A_proofs.tex:272, 285`).
- `Papers.arxiv_2606_29554.finiteHorizon_summable_remainder_of_crossMatrix`: Linear-in-`N_w`
  remainder bound deduced from local `O(\eta^2)` remainders and a summable cross-window matrix
  (`appendix/A_proofs.tex:272, 285`).
- `Papers.arxiv_2606_29554.finiteHorizon_geom_decay_sum_le`: Uniform summability
  `\sum_{q > p} M_{p,q} \le C_0 / (1 - r)` under geometric mixing/contraction
  `M_{p,q} \le C_0 r^{q - p - 1}` (`appendix/A_proofs.tex:272`).
- `Papers.arxiv_2606_29554.finiteHorizon_nonexpansive_remainder`: Quadratic-in-`N_w`
  remainder bound `C N_{\mathrm{w}}^2 \eta^2` when suffix maps are merely non-expansive rather
  than summable (`appendix/A_proofs.tex:285`).
- `Papers.arxiv_2606_29554.finiteHorizon_diffusion`: Mean `O(N_{\mathrm{w}} \eta^2)` and
  leading-term variance `O(\eta^2 N_{\mathrm{w}})` scaling under mean-zero increments with
  uniformly summable autocovariances (`prop:finite-horizon` item 1).
- `Papers.arxiv_2606_29554.finiteHorizon_diffusion_fullVar`: Full endpoint variance bound
  `\mathrm{Var}(\Delta_{\mathrm{end}}) \le 2 C' N_w \eta^2 + 2 (C N_w \eta^2)^2`
  including the `O(N_{\mathrm{w}}^2 \eta^4)` remainder variance (`appendix/A_proofs.tex:285`).
- `Papers.arxiv_2606_29554.finiteHorizon_drift`: Linear drift
  `\mathbb{E}[\Delta_{\mathrm{end}}] = \eta N_{\mathrm{w}} \mu + o(\eta N_{\mathrm{w}})`
  under nonzero Cesàro mean (`prop:finite-horizon` item 2).
- `Papers.arxiv_2606_29554.finiteHorizon_matched_clock` and
  `Papers.arxiv_2606_29554.finiteHorizon_matched_clock_fullVar`: Matched-clock scaling gaining one
  additional factor of `\eta` for both diffusion (`O(\eta^{3/2})` at `N_{\mathrm{w}} \sim 1/\eta`,
  with full endpoint variance bound) and drift (`O(\eta)` at `N_{\mathrm{w}} \sim 1/\eta`)
  (`prop:finite-horizon` item 3).
- `Papers.arxiv_2606_29554.finiteHorizon_nonvacuous_witness`: Non-vacuity witness on `Ω = Bool`
  with uniform probability measure showing joint satisfiability of geometric cross-window decay
  (`C_0 = 1, r = 1/2`) and diffusion hypotheses with `\mathrm{Var}(\Delta_{\mathrm{end}}) > 0`.

## Source correspondence

- `sections/08_discussion.tex`: .
- `appendix/A_proofs.tex`: , .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29554

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory

section DeterministicAccounting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Proposition 4 (remainder identity)** (`prop:finite-horizon`, `eq:finite-horizon`):
When a run of `N_w` windows decomposes into per-window local contrast errors `e_loc p`
bounded by `C_loc * \eta^2` and cross-window prefix-shift errors `e_cross p` bounded by
`C_cross * \eta^2` (as follows from uniformly summable suffix response), the total endpoint
remainder satisfies
`\|\Delta_{\mathrm{end}} - \eta \sum_{p < N_w} T_p\| \le (C_loc + C_cross) N_w \eta^2`. -/
theorem finiteHorizon_summable_remainder {N_w : ℕ} {T e_loc e_cross : ℕ → E}
    {Δ_end : E} {η C_loc C_cross : ℝ}
    (hdecomp : Δ_end = η • (∑ p ∈ Finset.range N_w, T p) +
      ∑ p ∈ Finset.range N_w, (e_loc p + e_cross p))
    (hloc : ∀ p < N_w, ‖e_loc p‖ ≤ C_loc * η ^ 2)
    (hcross : ∀ p < N_w, ‖e_cross p‖ ≤ C_cross * η ^ 2) :
    ‖Δ_end - η • (∑ p ∈ Finset.range N_w, T p)‖ ≤ (C_loc + C_cross) * (N_w : ℝ) * η ^ 2 := by
  have hsub : Δ_end - η • (∑ p ∈ Finset.range N_w, T p) =
      ∑ p ∈ Finset.range N_w, (e_loc p + e_cross p) := by
    rw [hdecomp]; abel
  rw [hsub]
  calc ‖∑ p ∈ Finset.range N_w, (e_loc p + e_cross p)‖
      ≤ ∑ p ∈ Finset.range N_w, ‖e_loc p + e_cross p‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.range N_w, (‖e_loc p‖ + ‖e_cross p‖) :=
        Finset.sum_le_sum fun p _ => norm_add_le _ _
    _ ≤ ∑ _p ∈ Finset.range N_w, (C_loc * η ^ 2 + C_cross * η ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := Finset.mem_range.mp hp
        exact add_le_add (hloc p hp') (hcross p hp')
    _ = (C_loc + C_cross) * (N_w : ℝ) * η ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **Non-expansive prefix accumulation bound** (`appendix/A_proofs.tex:285`):
Without contraction or summable memory, window `q` inherits an `O(\eta q)` prefix displacement
shift contributing `C_ne * (q + 1) * \eta^2`, summing to `C_ne * N_w^2 * \eta^2` rather than
`O(N_w \eta^2)`. -/
theorem finiteHorizon_nonexpansive_remainder {N_w : ℕ} {T e_ne : ℕ → E}
    {Δ_end : E} {η C_ne : ℝ} (hC : 0 ≤ C_ne)
    (hdecomp : Δ_end = η • (∑ p ∈ Finset.range N_w, T p) + ∑ p ∈ Finset.range N_w, e_ne p)
    (hne : ∀ q < N_w, ‖e_ne q‖ ≤ C_ne * ((q + 1 : ℕ) : ℝ) * η ^ 2) :
    ‖Δ_end - η • (∑ p ∈ Finset.range N_w, T p)‖ ≤ C_ne * (N_w : ℝ) ^ 2 * η ^ 2 := by
  have hsub : Δ_end - η • (∑ p ∈ Finset.range N_w, T p) = ∑ p ∈ Finset.range N_w, e_ne p := by
    rw [hdecomp]; abel
  have hsum_nat_gen : ∀ m : ℕ, ∑ q ∈ Finset.range m, (q + 1) ≤ m ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      nlinarith [ih]
  have hsum_real : (∑ q ∈ Finset.range N_w, ((q + 1 : ℕ) : ℝ)) ≤ (N_w : ℝ) ^ 2 := by
    exact_mod_cast hsum_nat_gen N_w
  rw [hsub]
  calc ‖∑ p ∈ Finset.range N_w, e_ne p‖
      ≤ ∑ p ∈ Finset.range N_w, ‖e_ne p‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ Finset.range N_w, C_ne * ((q + 1 : ℕ) : ℝ) * η ^ 2 := by
        refine Finset.sum_le_sum fun q hq => hne q (Finset.mem_range.mp hq)
    _ = C_ne * (∑ q ∈ Finset.range N_w, ((q + 1 : ℕ) : ℝ)) * η ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ C_ne * (N_w : ℝ) ^ 2 * η ^ 2 := by
        gcongr

omit [NormedSpace ℝ E] in
/-- **Cross-window matrix sum bound** (`appendix/A_proofs.tex:272, 285`):
Swapping the triangular double sum `∑_{q < N_w} ∑_{p < q}` to `∑_{p < N_w} ∑_{q > p}` converts
uniform row/column sensitivity bounds `\sum_{q = p + 1}^{N_w - 1} M_{p,q} \le C_sum` into
a linear-in-`N_w` bound `C_sum * B * N_w * \eta^2` on the total cross-window interaction. -/
theorem finiteHorizon_crossWindow_sum_bound {N_w : ℕ} {crossCorr : ℕ → ℕ → E}
    {M : ℕ → ℕ → ℝ} {B C_sum η : ℝ} (hB : 0 ≤ B)
    (hcross : ∀ p q, p < q → q < N_w → ‖crossCorr p q‖ ≤ M p q * B * η ^ 2)
    (hM_sum : ∀ p < N_w, ∑ q ∈ Finset.Ico (p + 1) N_w, M p q ≤ C_sum) :
    ‖∑ q ∈ Finset.range N_w, ∑ p ∈ Finset.range q, crossCorr p q‖ ≤
      C_sum * B * (N_w : ℝ) * η ^ 2 := by
  have hswap :
      (∑ q ∈ Finset.range N_w, ∑ p ∈ Finset.range q, crossCorr p q) =
        ∑ p ∈ Finset.range N_w, ∑ q ∈ Finset.Ico (p + 1) N_w, crossCorr p q := by
    calc (∑ q ∈ Finset.range N_w, ∑ p ∈ Finset.range q, crossCorr p q)
        = ∑ q ∈ Finset.range N_w,
            ∑ p ∈ Finset.range N_w, (if p < q then crossCorr p q else 0) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have hqN : q < N_w := Finset.mem_range.mp hq
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext p
          simp only [Finset.mem_range, Finset.mem_filter]
          omega
      _ = ∑ p ∈ Finset.range N_w,
            ∑ q ∈ Finset.range N_w, (if p < q then crossCorr p q else 0) :=
          Finset.sum_comm
      _ = ∑ p ∈ Finset.range N_w, ∑ q ∈ Finset.Ico (p + 1) N_w, crossCorr p q := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext q
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          omega
  rw [hswap]
  have hBη : 0 ≤ B * η ^ 2 := mul_nonneg hB (sq_nonneg η)
  calc ‖∑ p ∈ Finset.range N_w, ∑ q ∈ Finset.Ico (p + 1) N_w, crossCorr p q‖
      ≤ ∑ p ∈ Finset.range N_w, ‖∑ q ∈ Finset.Ico (p + 1) N_w, crossCorr p q‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.range N_w, ∑ q ∈ Finset.Ico (p + 1) N_w, ‖crossCorr p q‖ :=
        Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.range N_w, ∑ q ∈ Finset.Ico (p + 1) N_w, M p q * B * η ^ 2 := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q hq => ?_
        have hq' := Finset.mem_Ico.mp hq
        exact hcross p q (by omega) hq'.2
    _ = ∑ p ∈ Finset.range N_w,
          (∑ q ∈ Finset.Ico (p + 1) N_w, M p q) * (B * η ^ 2) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp_rw [mul_assoc, ← Finset.sum_mul]
    _ ≤ ∑ _p ∈ Finset.range N_w, C_sum * (B * η ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact mul_le_mul_of_nonneg_right (hM_sum p (Finset.mem_range.mp hp)) hBη
    _ = C_sum * B * (N_w : ℝ) * η ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- **Proposition 4 remainder from summable cross-window matrix** (`appendix/A_proofs.tex:272,
285`): Combining per-window local remainder `‖e_loc q‖ \le C_loc \eta^2` with cross-window
corrections `e_cross q = \sum_{p < q} crossCorr p q` bounded by a uniformly summable
sensitivity matrix `M` gives `\|\Delta_{\mathrm{end}} - \eta \sum_{p < N_w} T_p\| \le
(C_loc + C_sum * B) N_w \eta^2`. -/
theorem finiteHorizon_summable_remainder_of_crossMatrix
    {N_w : ℕ} {T e_loc e_cross : ℕ → E} {crossCorr : ℕ → ℕ → E} {M : ℕ → ℕ → ℝ}
    {Δ_end : E} {η C_loc B C_sum : ℝ}
    (hdecomp : Δ_end = η • (∑ p ∈ Finset.range N_w, T p) +
      ∑ q ∈ Finset.range N_w, (e_loc q + e_cross q))
    (hloc : ∀ q < N_w, ‖e_loc q‖ ≤ C_loc * η ^ 2)
    (he_cross : ∀ q < N_w, e_cross q = ∑ p ∈ Finset.range q, crossCorr p q)
    (hB : 0 ≤ B)
    (hcross : ∀ p q, p < q → q < N_w → ‖crossCorr p q‖ ≤ M p q * B * η ^ 2)
    (hM_sum : ∀ p < N_w, ∑ q ∈ Finset.Ico (p + 1) N_w, M p q ≤ C_sum) :
    ‖Δ_end - η • (∑ p ∈ Finset.range N_w, T p)‖ ≤
      (C_loc + C_sum * B) * (N_w : ℝ) * η ^ 2 := by
  have hsub : Δ_end - η • (∑ p ∈ Finset.range N_w, T p) =
      (∑ q ∈ Finset.range N_w, e_loc q) +
        (∑ q ∈ Finset.range N_w, ∑ p ∈ Finset.range q, crossCorr p q) := by
    have hsplit : (∑ q ∈ Finset.range N_w, (e_loc q + e_cross q)) =
        (∑ q ∈ Finset.range N_w, e_loc q) + ∑ q ∈ Finset.range N_w, e_cross q :=
      Finset.sum_add_distrib
    have hc : (∑ q ∈ Finset.range N_w, e_cross q) =
        ∑ q ∈ Finset.range N_w, ∑ p ∈ Finset.range q, crossCorr p q :=
      Finset.sum_congr rfl fun q hq => he_cross q (Finset.mem_range.mp hq)
    rw [hdecomp, hsplit, hc]
    abel
  have hloc_sum : ‖∑ q ∈ Finset.range N_w, e_loc q‖ ≤ C_loc * (N_w : ℝ) * η ^ 2 := by
    calc ‖∑ q ∈ Finset.range N_w, e_loc q‖
        ≤ ∑ q ∈ Finset.range N_w, ‖e_loc q‖ := norm_sum_le _ _
      _ ≤ ∑ _q ∈ Finset.range N_w, C_loc * η ^ 2 :=
          Finset.sum_le_sum fun q hq => hloc q (Finset.mem_range.mp hq)
      _ = C_loc * (N_w : ℝ) * η ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  have hcross_sum := finiteHorizon_crossWindow_sum_bound hB hcross hM_sum
  rw [hsub]
  calc ‖(∑ q ∈ Finset.range N_w, e_loc q) +
        ∑ q ∈ Finset.range N_w, ∑ p ∈ Finset.range q, crossCorr p q‖
      ≤ ‖∑ q ∈ Finset.range N_w, e_loc q‖ +
          ‖∑ q ∈ Finset.range N_w, ∑ p ∈ Finset.range q, crossCorr p q‖ := norm_add_le _ _
    _ ≤ C_loc * (N_w : ℝ) * η ^ 2 + C_sum * B * (N_w : ℝ) * η ^ 2 :=
        add_le_add hloc_sum hcross_sum
    _ = (C_loc + C_sum * B) * (N_w : ℝ) * η ^ 2 := by ring

/-- **Geometric decay specialization** (`appendix/A_proofs.tex:272`):
Under geometric contraction/mixing `M p q \le C_0 r^{q - p - 1}` with `0 \le C_0` and
`0 \le r < 1`, the future-window sensitivity row sums are uniformly bounded by `C_0 / (1 - r)`.
-/
theorem finiteHorizon_geom_decay_sum_le {N_w : ℕ} {M : ℕ → ℕ → ℝ} {C₀ r : ℝ}
    (hC₀ : 0 ≤ C₀) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hdecay : ∀ p q, p < q → q < N_w → M p q ≤ C₀ * r ^ (q - p - 1)) :
    ∀ p < N_w, ∑ q ∈ Finset.Ico (p + 1) N_w, M p q ≤ C₀ / (1 - r) := by
  intro p _
  calc ∑ q ∈ Finset.Ico (p + 1) N_w, M p q
      ≤ ∑ q ∈ Finset.Ico (p + 1) N_w, C₀ * r ^ (q - p - 1) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq' := Finset.mem_Ico.mp hq
        exact hdecay p q (by omega) hq'.2
    _ = ∑ k ∈ Finset.range (N_w - (p + 1)), C₀ * r ^ (p + 1 + k - p - 1) :=
        Finset.sum_Ico_eq_sum_range (fun q => C₀ * r ^ (q - p - 1)) (p + 1) N_w
    _ = C₀ * ∑ k ∈ Finset.range (N_w - (p + 1)), r ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : p + 1 + k - p - 1 = k := by omega
        rw [hk]
    _ ≤ C₀ * (1 / (1 - r)) := by
        refine mul_le_mul_of_nonneg_left ?_ hC₀
        rw [geom_sum_eq (ne_of_lt hr1)]
        have h1mr : 0 < 1 - r := sub_pos.mpr hr1
        have hrpow : 0 ≤ r ^ (N_w - (p + 1)) := pow_nonneg hr0 _
        have heq :
            (r ^ (N_w - (p + 1)) - 1) / (r - 1) = (1 - r ^ (N_w - (p + 1))) / (1 - r) := by
          rw [← neg_sub 1 (r ^ (N_w - (p + 1))), ← neg_sub 1 r, neg_div_neg_eq]
        rw [heq]
        exact div_le_div_of_nonneg_right (sub_le_self 1 hrpow) h1mr.le
    _ = C₀ / (1 - r) := mul_one_div C₀ (1 - r)

end DeterministicAccounting

section ProbabilisticAccounting

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma memLp_finset_sum_aux {μ : Measure Ω} {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω => ∑ i ∈ s, f i ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MemLp.zero']
  | insert a s ha ih =>
    have hfa : MemLp (f a) 2 μ := hf a (Finset.mem_insert_self a s)
    have hfs : MemLp (fun ω => ∑ i ∈ s, f i ω) 2 μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = f a + fun ω => ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [heq]
    exact hfa.add hfs

private lemma integrable_finset_sum_aux {μ : Measure Ω} {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω => ∑ i ∈ s, f i ω) μ :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω => ∑ i ∈ insert a s, f i ω) = f a + fun ω => ∑ i ∈ s, f i ω := by
      ext ω
      simp [Finset.sum_insert ha]
    rw [heq]
    exact hfa.add hfs

private lemma integral_finset_sum_aux {μ : Measure Ω} {ι : Type*} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : Integrable (fun ω => ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_aux s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa hfs, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Proposition 4, item 1 (Diffusion)** (`prop:finite-horizon`):
If the transported window increments `Y_p = G_p \zeta_p` have mean zero and uniformly summable
autocovariances `\sup_p \sum_q |\mathrm{Cov}(Y_p, Y_q)| \le C'`, and
`|\Delta_{\mathrm{end}} - \eta \sum_{p < N_w} Y_p| \le C N_w \eta^2` almost everywhere, then
`|\mathbb{E}[\Delta_{\mathrm{end}}]| \le C N_w \eta^2` and
`\mathrm{Var}(\eta \sum_{p < N_w} Y_p) \le C' N_w \eta^2`. -/
theorem finiteHorizon_diffusion {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N_w : ℕ} {Y : ℕ → Ω → ℝ} {Δ_end : Ω → ℝ} {η C C' : ℝ}
    (hY_mem : ∀ p < N_w, MemLp (Y p) 2 μ)
    (hY_mean : ∀ p < N_w, ∫ ω, Y p ω ∂μ = 0)
    (hY_cov : ∀ p < N_w, ∑ q ∈ Finset.range N_w, |cov[Y p, Y q; μ]| ≤ C')
    (hΔ_int : Integrable Δ_end μ)
    (hrem : ∀ᵐ ω ∂μ, |Δ_end ω - η * ∑ p ∈ Finset.range N_w, Y p ω| ≤ C * (N_w : ℝ) * η ^ 2) :
    |∫ ω, Δ_end ω ∂μ| ≤ C * (N_w : ℝ) * η ^ 2 ∧
      Var[fun ω => η * ∑ p ∈ Finset.range N_w, Y p ω; μ] ≤ C' * (N_w : ℝ) * η ^ 2 := by
  let S : Ω → ℝ := fun ω => ∑ p ∈ Finset.range N_w, Y p ω
  have hS_mem : MemLp S 2 μ := memLp_finset_sum_aux _ fun p hp => hY_mem p (Finset.mem_range.mp hp)
  have hS_int : Integrable S μ := hS_mem.integrable (by norm_num)
  have hS_mean : ∫ ω, S ω ∂μ = 0 := by
    dsimp [S]
    rw [integral_finset_sum_aux _ fun p hp =>
      (hY_mem p (Finset.mem_range.mp hp)).integrable (by norm_num)]
    exact Finset.sum_eq_zero fun p hp => hY_mean p (Finset.mem_range.mp hp)
  refine ⟨?_, ?_⟩
  · have hdiff_int : Integrable (fun ω => Δ_end ω - η * S ω) μ := hΔ_int.sub (hS_int.const_mul η)
    have hmean_eq : ∫ ω, Δ_end ω ∂μ = ∫ ω, (Δ_end ω - η * S ω) ∂μ := by
      have h1 := integral_sub hΔ_int (hS_int.const_mul η)
      rw [integral_const_mul, hS_mean, mul_zero, sub_zero] at h1
      exact h1.symm
    rw [hmean_eq]
    calc |∫ ω, (Δ_end ω - η * S ω) ∂μ|
        ≤ ∫ ω, |Δ_end ω - η * S ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, C * (N_w : ℝ) * η ^ 2 ∂μ :=
          integral_mono_ae hdiff_int.abs (integrable_const _) hrem
      _ = C * (N_w : ℝ) * η ^ 2 := by simp
  · have hvar_scale : Var[fun ω => η * S ω; μ] = η ^ 2 * Var[S; μ] :=
      variance_const_mul η S μ
    have hvar_sum : Var[S; μ] =
        ∑ p ∈ Finset.range N_w, ∑ q ∈ Finset.range N_w, cov[Y p, Y q; μ] := by
      have hS_eq : S = ∑ p ∈ Finset.range N_w, Y p := by
        ext ω
        simp [S]
      rw [hS_eq]
      exact variance_sum' (s := Finset.range N_w) fun p hp => hY_mem p (Finset.mem_range.mp hp)
    have hvar_le : Var[S; μ] ≤ C' * (N_w : ℝ) := by
      rw [hvar_sum]
      calc ∑ p ∈ Finset.range N_w, ∑ q ∈ Finset.range N_w, cov[Y p, Y q; μ]
          ≤ ∑ p ∈ Finset.range N_w, |∑ q ∈ Finset.range N_w, cov[Y p, Y q; μ]| :=
            Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ p ∈ Finset.range N_w, ∑ q ∈ Finset.range N_w, |cov[Y p, Y q; μ]| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ Finset.range N_w, C' :=
            Finset.sum_le_sum fun p hp => hY_cov p (Finset.mem_range.mp hp)
        _ = C' * (N_w : ℝ) := by simp [mul_comm]
    rw [hvar_scale]
    calc η ^ 2 * Var[S; μ]
        ≤ η ^ 2 * (C' * (N_w : ℝ)) := mul_le_mul_of_nonneg_left hvar_le (sq_nonneg η)
      _ = C' * (N_w : ℝ) * η ^ 2 := by ring

/-- **Proposition 4, item 1 (Full-endpoint variance)** (`prop:finite-horizon`,
`appendix/A_proofs.tex:285`): Under `MemLp Δ_end 2 μ`, combining the leading-term variance
bound with the variance of the remainder `rem = \Delta_{\mathrm{end}} - \eta \sum_{p < N_w} Y_p`
yields `|\mathbb{E}[\Delta_{\mathrm{end}}]| \le C N_w \eta^2` and
`\mathrm{Var}(\Delta_{\mathrm{end}}) \le 2 C' N_w \eta^2 + 2 (C N_w \eta^2)^2`. -/
theorem finiteHorizon_diffusion_fullVar {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N_w : ℕ} {Y : ℕ → Ω → ℝ} {Δ_end : Ω → ℝ} {η C C' : ℝ}
    (hY_mem : ∀ p < N_w, MemLp (Y p) 2 μ)
    (hY_mean : ∀ p < N_w, ∫ ω, Y p ω ∂μ = 0)
    (hY_cov : ∀ p < N_w, ∑ q ∈ Finset.range N_w, |cov[Y p, Y q; μ]| ≤ C')
    (hΔ_mem : MemLp Δ_end 2 μ)
    (hrem : ∀ᵐ ω ∂μ,
      |Δ_end ω - η * ∑ p ∈ Finset.range N_w, Y p ω| ≤ C * (N_w : ℝ) * η ^ 2) :
    |∫ ω, Δ_end ω ∂μ| ≤ C * (N_w : ℝ) * η ^ 2 ∧
      Var[Δ_end; μ] ≤ 2 * C' * (N_w : ℝ) * η ^ 2 + 2 * (C * (N_w : ℝ) * η ^ 2) ^ 2 := by
  have hdiff := finiteHorizon_diffusion hY_mem hY_mean hY_cov
    (hΔ_mem.integrable (by norm_num)) hrem
  refine ⟨hdiff.1, ?_⟩
  let S : Ω → ℝ := fun ω => ∑ p ∈ Finset.range N_w, Y p ω
  let L : Ω → ℝ := fun ω => η * S ω
  let rem : Ω → ℝ := fun ω => Δ_end ω - L ω
  have hS_mem : MemLp S 2 μ :=
    memLp_finset_sum_aux _ fun p hp => hY_mem p (Finset.mem_range.mp hp)
  have hL_mem : MemLp L 2 μ := hS_mem.const_mul η
  have hrem_mem : MemLp rem 2 μ := hΔ_mem.sub hL_mem
  have hΔ_eq : Δ_end = L + rem := by
    ext ω
    dsimp [L, rem]
    ring
  have hvar_add : Var[Δ_end; μ] ≤ 2 * Var[L; μ] + 2 * Var[rem; μ] := by
    have h1 := variance_add hL_mem hrem_mem
    have h2 := variance_sub hL_mem hrem_mem
    have h0 : 0 ≤ Var[L - rem; μ] := variance_nonneg _ _
    rw [hΔ_eq]
    linarith
  have hvar_rem : Var[rem; μ] ≤ (C * (N_w : ℝ) * η ^ 2) ^ 2 := by
    have hvar_le : Var[rem; μ] ≤ ∫ ω, rem ω ^ 2 ∂μ := by
      rw [variance_eq_sub hrem_mem]
      exact sub_le_self _ (sq_nonneg _)
    have hrem_sq_ae : ∀ᵐ ω ∂μ, rem ω ^ 2 ≤ (C * (N_w : ℝ) * η ^ 2) ^ 2 := by
      filter_upwards [hrem] with ω hω
      have habs : |rem ω| ≤ |C * (N_w : ℝ) * η ^ 2| := le_trans hω (le_abs_self _)
      exact sq_le_sq.mpr habs
    calc Var[rem; μ]
        ≤ ∫ ω, rem ω ^ 2 ∂μ := hvar_le
      _ ≤ ∫ _ω, (C * (N_w : ℝ) * η ^ 2) ^ 2 ∂μ :=
          integral_mono_ae hrem_mem.integrable_sq (integrable_const _) hrem_sq_ae
      _ = (C * (N_w : ℝ) * η ^ 2) ^ 2 := by simp
  have hvar_L : Var[L; μ] ≤ C' * (N_w : ℝ) * η ^ 2 := hdiff.2
  linarith

/-- **Proposition 4, item 2 (Drift)** (`prop:finite-horizon`):
If the transported window means converge in Cesàro average to `\mu`,
`|\frac{1}{N_w} \sum_{p < N_w} \mathbb{E}[Y_p] - \mu| \le \varepsilon_{N_w}`, and
`|\Delta_{\mathrm{end}} - \eta \sum_{p < N_w} Y_p| \le C N_w \eta^2` a.e. with `\eta \ge 0`, then
`|\mathbb{E}[\Delta_{\mathrm{end}}] - \eta N_w \mu| \le \eta N_w \varepsilon_{N_w} + C N_w \eta^2`.
-/
theorem finiteHorizon_drift {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N_w : ℕ} {Y : ℕ → Ω → ℝ} {Δ_end : Ω → ℝ} {η meanVal ε_N C : ℝ} (hη : 0 ≤ η)
    (hY_int : ∀ p < N_w, Integrable (Y p) μ)
    (hcesaro : |(∑ p ∈ Finset.range N_w, ∫ ω, Y p ω ∂μ) - (N_w : ℝ) * meanVal| ≤
      (N_w : ℝ) * ε_N)
    (hΔ_int : Integrable Δ_end μ)
    (hrem : ∀ᵐ ω ∂μ, |Δ_end ω - η * ∑ p ∈ Finset.range N_w, Y p ω| ≤ C * (N_w : ℝ) * η ^ 2) :
    |(∫ ω, Δ_end ω ∂μ) - η * (N_w : ℝ) * meanVal| ≤
      η * (N_w : ℝ) * ε_N + C * (N_w : ℝ) * η ^ 2 := by
  let S : Ω → ℝ := fun ω => ∑ p ∈ Finset.range N_w, Y p ω
  have hS_int : Integrable S μ :=
    integrable_finset_sum_aux _ fun p hp => hY_int p (Finset.mem_range.mp hp)
  have hdiff_int : Integrable (fun ω => Δ_end ω - η * S ω) μ := hΔ_int.sub (hS_int.const_mul η)
  have h1 : |(∫ ω, Δ_end ω ∂μ) - η * (∫ ω, S ω ∂μ)| ≤ C * (N_w : ℝ) * η ^ 2 := by
    have heq : (∫ ω, Δ_end ω ∂μ) - η * (∫ ω, S ω ∂μ) = ∫ ω, (Δ_end ω - η * S ω) ∂μ := by
      rw [integral_sub hΔ_int (hS_int.const_mul η), integral_const_mul]
    rw [heq]
    calc |∫ ω, (Δ_end ω - η * S ω) ∂μ|
        ≤ ∫ ω, |Δ_end ω - η * S ω| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, C * (N_w : ℝ) * η ^ 2 ∂μ :=
          integral_mono_ae hdiff_int.abs (integrable_const _) hrem
      _ = C * (N_w : ℝ) * η ^ 2 := by simp
  have hS_eq : ∫ ω, S ω ∂μ = ∑ p ∈ Finset.range N_w, ∫ ω, Y p ω ∂μ :=
    integral_finset_sum_aux _ fun p hp => hY_int p (Finset.mem_range.mp hp)
  have h2 : |η * (∫ ω, S ω ∂μ) - η * (N_w : ℝ) * meanVal| ≤ η * (N_w : ℝ) * ε_N := by
    rw [hS_eq]
    have hfac : η * (∑ p ∈ Finset.range N_w, ∫ ω, Y p ω ∂μ) - η * (N_w : ℝ) * meanVal =
        η * ((∑ p ∈ Finset.range N_w, ∫ ω, Y p ω ∂μ) - (N_w : ℝ) * meanVal) := by ring
    rw [hfac, abs_mul, abs_of_nonneg hη]
    calc η * |∑ p ∈ Finset.range N_w, ∫ ω, Y p ω ∂μ - (N_w : ℝ) * meanVal|
        ≤ η * ((N_w : ℝ) * ε_N) := mul_le_mul_of_nonneg_left hcesaro hη
      _ = η * (N_w : ℝ) * ε_N := by ring
  have htri : (∫ ω, Δ_end ω ∂μ) - η * (N_w : ℝ) * meanVal =
      ((∫ ω, Δ_end ω ∂μ) - η * (∫ ω, S ω ∂μ)) +
        (η * (∫ ω, S ω ∂μ) - η * (N_w : ℝ) * meanVal) := by ring
  rw [htri]
  exact le_trans (abs_add_le _ _) (by linarith)

/-- **Proposition 4, item 3 (Matched-clock scaling)** (`prop:finite-horizon`):
When the per-window leading coefficient is `O(\eta^2)` (writing
`\Delta_{\mathrm{end}} = \eta^2 \sum_{p < N_w} Y_p + \mathcal{E}` with
`|\mathcal{E}| \le C N_w \eta^3` for `\eta \ge 0`), both diffusion
(`\mathrm{Var} \le C' N_w \eta^4`) and drift
`|\mathbb{E}[\Delta_{\mathrm{end}}] - \eta^2 N_w \mu| \le \eta^2 N_w \varepsilon_N + C N_w \eta^3`
gain one additional factor of `\eta`. -/
theorem finiteHorizon_matched_clock {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N_w : ℕ} {Y : ℕ → Ω → ℝ} {Δ_end : Ω → ℝ} {η meanVal ε_N C C' : ℝ}
    (_hη : 0 ≤ η)
    (hY_mem : ∀ p < N_w, MemLp (Y p) 2 μ)
    (hY_cov : ∀ p < N_w, ∑ q ∈ Finset.range N_w, |cov[Y p, Y q; μ]| ≤ C')
    (hcesaro : |(∑ p ∈ Finset.range N_w, ∫ ω, Y p ω ∂μ) - (N_w : ℝ) * meanVal| ≤
      (N_w : ℝ) * ε_N)
    (hΔ_int : Integrable Δ_end μ)
    (hrem : ∀ᵐ ω ∂μ,
      |Δ_end ω - η ^ 2 * ∑ p ∈ Finset.range N_w, Y p ω| ≤ C * (N_w : ℝ) * η ^ 3) :
    |(∫ ω, Δ_end ω ∂μ) - η ^ 2 * (N_w : ℝ) * meanVal| ≤
        η ^ 2 * (N_w : ℝ) * ε_N + C * (N_w : ℝ) * η ^ 3 ∧
      Var[fun ω => η ^ 2 * ∑ p ∈ Finset.range N_w, Y p ω; μ] ≤ C' * (N_w : ℝ) * η ^ 4 := by
  let S : Ω → ℝ := fun ω => ∑ p ∈ Finset.range N_w, Y p ω
  have hS_mem : MemLp S 2 μ := memLp_finset_sum_aux _ fun p hp => hY_mem p (Finset.mem_range.mp hp)
  have hS_int : Integrable S μ := hS_mem.integrable (by norm_num)
  have hdiff_int : Integrable (fun ω => Δ_end ω - η ^ 2 * S ω) μ :=
    hΔ_int.sub (hS_int.const_mul (η ^ 2))
  refine ⟨?_, ?_⟩
  · have h1 : |(∫ ω, Δ_end ω ∂μ) - η ^ 2 * (∫ ω, S ω ∂μ)| ≤ C * (N_w : ℝ) * η ^ 3 := by
      have heq : (∫ ω, Δ_end ω ∂μ) - η ^ 2 * (∫ ω, S ω ∂μ) =
          ∫ ω, (Δ_end ω - η ^ 2 * S ω) ∂μ := by
        rw [integral_sub hΔ_int (hS_int.const_mul (η ^ 2)), integral_const_mul]
      rw [heq]
      calc |∫ ω, (Δ_end ω - η ^ 2 * S ω) ∂μ|
          ≤ ∫ ω, |Δ_end ω - η ^ 2 * S ω| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ω, C * (N_w : ℝ) * η ^ 3 ∂μ :=
            integral_mono_ae hdiff_int.abs (integrable_const _) hrem
        _ = C * (N_w : ℝ) * η ^ 3 := by simp
    have hS_eq : ∫ ω, S ω ∂μ = ∑ p ∈ Finset.range N_w, ∫ ω, Y p ω ∂μ :=
      integral_finset_sum_aux _ fun p hp =>
        (hY_mem p (Finset.mem_range.mp hp)).integrable (by norm_num)
    have h2 : |η ^ 2 * (∫ ω, S ω ∂μ) - η ^ 2 * (N_w : ℝ) * meanVal| ≤ η ^ 2 * (N_w : ℝ) * ε_N := by
      rw [hS_eq]
      have hfac : η ^ 2 * (∑ p ∈ Finset.range N_w, ∫ ω, Y p ω ∂μ) - η ^ 2 * (N_w : ℝ) * meanVal =
          η ^ 2 * ((∑ p ∈ Finset.range N_w, ∫ ω, Y p ω ∂μ) - (N_w : ℝ) * meanVal) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (sq_nonneg η)]
      calc η ^ 2 * |∑ p ∈ Finset.range N_w, ∫ ω, Y p ω ∂μ - (N_w : ℝ) * meanVal|
          ≤ η ^ 2 * ((N_w : ℝ) * ε_N) := mul_le_mul_of_nonneg_left hcesaro (sq_nonneg η)
        _ = η ^ 2 * (N_w : ℝ) * ε_N := by ring
    have htri : (∫ ω, Δ_end ω ∂μ) - η ^ 2 * (N_w : ℝ) * meanVal =
        ((∫ ω, Δ_end ω ∂μ) - η ^ 2 * (∫ ω, S ω ∂μ)) +
          (η ^ 2 * (∫ ω, S ω ∂μ) - η ^ 2 * (N_w : ℝ) * meanVal) := by ring
    rw [htri]
    exact le_trans (abs_add_le _ _) (by linarith)
  · have hvar_scale : Var[fun ω => η ^ 2 * S ω; μ] = (η ^ 2) ^ 2 * Var[S; μ] :=
      variance_const_mul (η ^ 2) S μ
    have hvar_sum : Var[S; μ] =
        ∑ p ∈ Finset.range N_w, ∑ q ∈ Finset.range N_w, cov[Y p, Y q; μ] := by
      have hS_eq : S = ∑ p ∈ Finset.range N_w, Y p := by
        ext ω
        simp [S]
      rw [hS_eq]
      exact variance_sum' (s := Finset.range N_w) fun p hp => hY_mem p (Finset.mem_range.mp hp)
    have hvar_le : Var[S; μ] ≤ C' * (N_w : ℝ) := by
      rw [hvar_sum]
      calc ∑ p ∈ Finset.range N_w, ∑ q ∈ Finset.range N_w, cov[Y p, Y q; μ]
          ≤ ∑ p ∈ Finset.range N_w, |∑ q ∈ Finset.range N_w, cov[Y p, Y q; μ]| :=
            Finset.sum_le_sum fun _ _ => le_abs_self _
        _ ≤ ∑ p ∈ Finset.range N_w, ∑ q ∈ Finset.range N_w, |cov[Y p, Y q; μ]| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ Finset.range N_w, C' :=
            Finset.sum_le_sum fun p hp => hY_cov p (Finset.mem_range.mp hp)
        _ = C' * (N_w : ℝ) := by simp [mul_comm]
    rw [hvar_scale]
    calc (η ^ 2) ^ 2 * Var[S; μ]
        ≤ (η ^ 2) ^ 2 * (C' * (N_w : ℝ)) := mul_le_mul_of_nonneg_left hvar_le (sq_nonneg _)
      _ = C' * (N_w : ℝ) * η ^ 4 := by ring

/-- **Proposition 4, item 3 (Full-endpoint matched-clock variance)** (`prop:finite-horizon`,
`appendix/A_proofs.tex:280, 285`): Under `MemLp \Delta_{\mathrm{end}} 2 \mu` and
`0 \le \eta`, combining the `O(N_w \eta^4)` matched-clock leading variance with the
`O(N_w^2 \eta^6)` remainder variance yields
`\mathrm{Var}(\Delta_{\mathrm{end}}) \le 2 C' N_w \eta^4 + 2 (C N_w \eta^3)^2`. -/
theorem finiteHorizon_matched_clock_fullVar {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N_w : ℕ} {Y : ℕ → Ω → ℝ} {Δ_end : Ω → ℝ} {η meanVal ε_N C C' : ℝ}
    (_hη : 0 ≤ η)
    (hY_mem : ∀ p < N_w, MemLp (Y p) 2 μ)
    (hY_cov : ∀ p < N_w, ∑ q ∈ Finset.range N_w, |cov[Y p, Y q; μ]| ≤ C')
    (hcesaro : |(∑ p ∈ Finset.range N_w, ∫ ω, Y p ω ∂μ) - (N_w : ℝ) * meanVal| ≤
      (N_w : ℝ) * ε_N)
    (hΔ_mem : MemLp Δ_end 2 μ)
    (hrem : ∀ᵐ ω ∂μ,
      |Δ_end ω - η ^ 2 * ∑ p ∈ Finset.range N_w, Y p ω| ≤ C * (N_w : ℝ) * η ^ 3) :
    |(∫ ω, Δ_end ω ∂μ) - η ^ 2 * (N_w : ℝ) * meanVal| ≤
        η ^ 2 * (N_w : ℝ) * ε_N + C * (N_w : ℝ) * η ^ 3 ∧
      Var[Δ_end; μ] ≤ 2 * C' * (N_w : ℝ) * η ^ 4 + 2 * (C * (N_w : ℝ) * η ^ 3) ^ 2 := by
  have hmc := finiteHorizon_matched_clock _hη hY_mem hY_cov hcesaro
    (hΔ_mem.integrable (by norm_num)) hrem
  refine ⟨hmc.1, ?_⟩
  let S : Ω → ℝ := fun ω => ∑ p ∈ Finset.range N_w, Y p ω
  let L : Ω → ℝ := fun ω => η ^ 2 * S ω
  let rem : Ω → ℝ := fun ω => Δ_end ω - L ω
  have hS_mem : MemLp S 2 μ :=
    memLp_finset_sum_aux _ fun p hp => hY_mem p (Finset.mem_range.mp hp)
  have hL_mem : MemLp L 2 μ := hS_mem.const_mul (η ^ 2)
  have hrem_mem : MemLp rem 2 μ := hΔ_mem.sub hL_mem
  have hΔ_eq : Δ_end = L + rem := by
    ext ω
    dsimp [L, rem]
    ring
  have hvar_add : Var[Δ_end; μ] ≤ 2 * Var[L; μ] + 2 * Var[rem; μ] := by
    have h1 := variance_add hL_mem hrem_mem
    have h2 := variance_sub hL_mem hrem_mem
    have h0 : 0 ≤ Var[L - rem; μ] := variance_nonneg _ _
    rw [hΔ_eq]
    linarith
  have hvar_rem : Var[rem; μ] ≤ (C * (N_w : ℝ) * η ^ 3) ^ 2 := by
    have hvar_le : Var[rem; μ] ≤ ∫ ω, rem ω ^ 2 ∂μ := by
      rw [variance_eq_sub hrem_mem]
      exact sub_le_self _ (sq_nonneg _)
    have hrem_sq_ae : ∀ᵐ ω ∂μ, rem ω ^ 2 ≤ (C * (N_w : ℝ) * η ^ 3) ^ 2 := by
      filter_upwards [hrem] with ω hω
      have habs : |rem ω| ≤ |C * (N_w : ℝ) * η ^ 3| := le_trans hω (le_abs_self _)
      exact sq_le_sq.mpr habs
    calc Var[rem; μ]
        ≤ ∫ ω, rem ω ^ 2 ∂μ := hvar_le
      _ ≤ ∫ _ω, (C * (N_w : ℝ) * η ^ 3) ^ 2 ∂μ :=
          integral_mono_ae hrem_mem.integrable_sq (integrable_const _) hrem_sq_ae
      _ = (C * (N_w : ℝ) * η ^ 3) ^ 2 := by simp
  have hvar_L : Var[L; μ] ≤ C' * (N_w : ℝ) * η ^ 4 := hmc.2
  linarith

end ProbabilisticAccounting

section NonVacuityWitness

private lemma uniformOn_bool_real_singleton (b : Bool) :
    (uniformOn (Set.univ : Set Bool)).real {b} = 1 / 2 := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_bool]
  rw [ENNReal.toReal_div, ENNReal.toReal_one]
  norm_num

private lemma memLp_bool_uniformOn (f : Bool → ℝ) :
    MemLp f 2 (uniformOn (Set.univ : Set Bool)) := by
  have hμ : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (max |f true| |f false|) ?_
  refine Filter.Eventually.of_forall fun b => ?_
  cases b <;> simp [Real.norm_eq_abs]

private lemma integral_uniformOn_bool (f : Bool → ℝ) :
    ∫ ω, f ω ∂(uniformOn (Set.univ : Set Bool)) = (f true + f false) / 2 := by
  have hμ : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [uniformOn_bool_real_singleton, smul_eq_mul]
  ring

private lemma variance_uniformOn_bool (f : Bool → ℝ) :
    Var[f; uniformOn (Set.univ : Set Bool)] = (f true - f false) ^ 2 / 4 := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable]
  rw [integral_uniformOn_bool]
  simp_rw [integral_uniformOn_bool]
  ring

/-- **Non-vacuity witness** (`prop:finite-horizon`):
On `Ω = Bool` with uniform probability measure, the diffusion hypotheses (zero-mean
increments, uniformly summable autocovariances, nontrivial geometric cross-window decay
with `C_0 = 1` and `r = 1 / 2`, `O(N_w \eta^2)` total remainder, and strictly positive endpoint
variance `\mathrm{Var}(\Delta_{\mathrm{end}}) > 0`) are jointly satisfiable. -/
theorem finiteHorizon_nonvacuous_witness :
    let μ : Measure Bool := uniformOn Set.univ
    ∃ (N_w : ℕ) (Y : ℕ → Bool → ℝ) (Δ_end : Bool → ℝ) (e_loc e_cross : Bool → ℕ → ℝ)
      (crossCorr : Bool → ℕ → ℕ → ℝ) (M : ℕ → ℕ → ℝ)
      (η C₀ r B C_loc C_sum C C' : ℝ),
      IsProbabilityMeasure μ ∧
      2 ≤ N_w ∧ 0 < η ∧ C₀ = 1 ∧ r = 1 / 2 ∧ 0 ≤ B ∧ C_sum = C₀ / (1 - r) ∧
      C = C_loc + C_sum * B ∧
      (∀ p q, p < q → q < N_w → 0 < M p q ∧ M p q ≤ C₀ * r ^ (q - p - 1)) ∧
      (∀ p < N_w, ∑ q ∈ Finset.Ico (p + 1) N_w, M p q ≤ C_sum) ∧
      (∀ ω : Bool,
        Δ_end ω = η * (∑ p ∈ Finset.range N_w, Y p ω) +
          ∑ q ∈ Finset.range N_w, (e_loc ω q + e_cross ω q)) ∧
      (∀ ω : Bool, ∀ q < N_w, |e_loc ω q| ≤ C_loc * η ^ 2) ∧
      (∀ ω : Bool, ∀ q < N_w, e_cross ω q = ∑ p ∈ Finset.range q, crossCorr ω p q) ∧
      (∀ ω : Bool, ∀ p q, p < q → q < N_w → |crossCorr ω p q| ≤ M p q * B * η ^ 2) ∧
      (∀ p < N_w, MemLp (Y p) 2 μ) ∧
      (∀ p < N_w, ∫ ω, Y p ω ∂μ = 0) ∧
      (∀ p < N_w, ∑ q ∈ Finset.range N_w, |cov[Y p, Y q; μ]| ≤ C') ∧
      MemLp Δ_end 2 μ ∧
      (∀ᵐ ω ∂μ, |Δ_end ω - η * ∑ p ∈ Finset.range N_w, Y p ω| ≤
        C * (N_w : ℝ) * η ^ 2) ∧
      0 < Var[Δ_end; μ] ∧
      Var[Δ_end; μ] ≤ 2 * C' * (N_w : ℝ) * η ^ 2 + 2 * (C * (N_w : ℝ) * η ^ 2) ^ 2 := by
  let μ : Measure Bool := uniformOn Set.univ
  have hμ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let N_w : ℕ := 3
  let η : ℝ := 1 / 8
  let C₀ : ℝ := 1
  let r : ℝ := 1 / 2
  let B : ℝ := 1
  let C_loc : ℝ := 1
  let C_sum : ℝ := 2
  let C : ℝ := 3
  let C' : ℝ := 3
  let M : ℕ → ℕ → ℝ := fun p q => C₀ * r ^ (q - p - 1)
  let Y : ℕ → Bool → ℝ := fun _ ω => if ω then 1 else -1
  let e_loc : Bool → ℕ → ℝ := fun _ _ => η ^ 2
  let crossCorr : Bool → ℕ → ℕ → ℝ :=
    fun ω p q => if ω then M p q * η ^ 2 else -(M p q * η ^ 2)
  let e_cross : Bool → ℕ → ℝ := fun ω q => ∑ p ∈ Finset.range q, crossCorr ω p q
  let Δ_end : Bool → ℝ := fun ω =>
    η * (∑ p ∈ Finset.range N_w, Y p ω) + ∑ q ∈ Finset.range N_w, (e_loc ω q + e_cross ω q)
  have hM_sum : ∀ p < N_w, ∑ q ∈ Finset.Ico (p + 1) N_w, M p q ≤ C_sum := by
    have hdec := finiteHorizon_geom_decay_sum_le (N_w := N_w) (M := M) (C₀ := C₀) (r := r)
      (by norm_num) (by norm_num) (by norm_num) (fun p q _ _ => le_rfl)
    intro p hp
    have hp' := hdec p hp
    norm_num [C₀, r, C_sum] at hp' ⊢
    exact hp'
  have hcross_bound :
      ∀ ω : Bool, ∀ p q, p < q → q < N_w → |crossCorr ω p q| ≤ M p q * B * η ^ 2 := by
    intro ω p q _ _
    have hnn : 0 ≤ M p q * η ^ 2 := mul_nonneg (by positivity) (sq_nonneg η)
    cases ω <;> simp [crossCorr, abs_of_nonneg hnn, B]
  have hcov_bound : ∀ p < N_w, ∑ q ∈ Finset.range N_w, |cov[Y p, Y q; μ]| ≤ C' := by
    intro p _
    have hcov : ∀ q, cov[Y p, Y q; μ] = 1 := by
      intro q
      rw [covariance_eq_sub (memLp_bool_uniformOn _) (memLp_bool_uniformOn _)]
      simp only [Pi.mul_apply, integral_uniformOn_bool]
      norm_num [Y]
    have hsum_eq : (∑ q ∈ Finset.range N_w, |cov[Y p, Y q; μ]|) =
        ∑ _q ∈ Finset.range N_w, (1 : ℝ) :=
      Finset.sum_congr rfl fun q _ => by rw [hcov q, abs_one]
    rw [hsum_eq]
    norm_num [N_w, C']
  have hrem_ae : ∀ᵐ ω ∂μ,
      |Δ_end ω - η * ∑ p ∈ Finset.range N_w, Y p ω| ≤ C * (N_w : ℝ) * η ^ 2 := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have hrem_ω := finiteHorizon_summable_remainder_of_crossMatrix (E := ℝ)
      (N_w := N_w) (T := fun p => Y p ω) (e_loc := e_loc ω) (e_cross := e_cross ω)
      (crossCorr := crossCorr ω) (M := M) (Δ_end := Δ_end ω)
      (η := η) (C_loc := C_loc) (B := B) (C_sum := C_sum)
      rfl
      (fun q _ => by norm_num [Real.norm_eq_abs, e_loc, C_loc, η])
      (fun q _ => rfl)
      (by norm_num [B])
      (fun p q hpq hqN => by simpa [Real.norm_eq_abs] using hcross_bound ω p q hpq hqN)
      hM_sum
    have hC_eq : (C_loc + C_sum * B) = C := by norm_num [C, C_loc, C_sum, B]
    rw [hC_eq] at hrem_ω
    simpa [Real.norm_eq_abs, smul_eq_mul] using hrem_ω
  refine ⟨N_w, Y, Δ_end, e_loc, e_cross, crossCorr, M, η, C₀, r, B, C_loc, C_sum, C, C',
    hμ, by norm_num, by norm_num, rfl, rfl, by norm_num, by norm_num [C_sum, C₀, r],
    by norm_num [C, C_loc, C_sum, B], ?_, hM_sum, fun _ => rfl, ?_, fun _ _ _ => rfl,
    hcross_bound, fun _ _ => memLp_bool_uniformOn _, ?_, hcov_bound,
    memLp_bool_uniformOn Δ_end, hrem_ae, ?_, ?_⟩
  · intro p q _ _
    exact ⟨by positivity, le_rfl⟩
  · intro _ _ _
    norm_num [e_loc, C_loc, η]
  · intro p _
    rw [integral_uniformOn_bool]
    norm_num [Y]
  · rw [variance_uniformOn_bool]
    simp [Δ_end, Y, e_loc, e_cross, crossCorr, M, N_w, η, C₀, r, Finset.sum_range_succ]
    norm_num
  · exact (finiteHorizon_diffusion_fullVar (μ := μ)
      (fun _ _ => memLp_bool_uniformOn _)
      (fun p _ => by rw [integral_uniformOn_bool]; norm_num [Y])
      hcov_bound
      (memLp_bool_uniformOn Δ_end)
      hrem_ae).2

end NonVacuityWitness

end Papers.arxiv_2606_29554
