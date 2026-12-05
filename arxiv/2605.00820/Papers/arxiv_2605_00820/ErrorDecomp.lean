module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinpai Zhao, Nishant Panda, Yen Ting Lin,
   Eirik Valseth, Diane Oyen, Clint Dawson, "HyCOP: Hybrid Composition Operators for
   Interpretable Learning of PDEs", arXiv:2605.00820 (v1), https://arxiv.org/abs/2605.00820.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00820.Defs
public import Papers.arxiv_2605_00820.Splitting

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Error Decomposition and Concrete Periodic PDE Witness (`arXiv:2605.00820v1`)

Formalizes the structured error decomposition theorems (`thm:error_decomp`,
`thm:error_decomp_appendix`, `cor:total_error`, and the three-term dictionary-mismatch bound) of
Zhao–Panda–Lin–Valseth–Oyen–Dawson, *HyCOP: Hybrid Composition Operators for Interpretable
Learning of PDEs* (`arXiv:2605.00820v1`), together with a concrete non-commuting advection–
potential periodic PDE witness on `TorusSobolev 1 1`.

## Source correspondence

- `main.tex`: `thm:error_decomp` (`796–805`, `eq:error_decomp`),
  `thm:error_decomp_appendix` (`2035–2116`), `cor:total_error` (`2118–2125`).

## Formalization notes

See `README.md#formalization-notes` and `Errata.lean`: `thm:error_decomp_appendix` requires
`HasL2LipschitzStability` (`L²` Lipschitz stability of exact flows) rather than `(R2)` alone.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00820

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators

private lemma sum_map_finRange {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map,
      Fin.sum_univ_succ, ih]
    rfl

/-! ### 1. Structured Error Decomposition (`thm:error_decomp`, `thm:error_decomp_appendix`) -/

section ErrorDecomposition

/-- Splitting + primitive triangle-inequality error decomposition (`eq:error_decomp`). -/
lemma error_decomp_triangle {d : ℕ} (u_ref u_exact u_hat : TorusL2 d) :
    surrogateLoss u_ref u_hat ≤
      surrogateLoss u_ref u_exact + surrogateLoss u_exact u_hat := by
  simp only [surrogateLoss_def]
  calc
    ‖u_ref - u_hat‖ = ‖(u_ref - u_exact) + (u_exact - u_hat)‖ := by abel_nf
    _ ≤ ‖u_ref - u_exact‖ + ‖u_exact - u_hat‖ := norm_add_le _ _

/-- Under `(S1)` and `(R2)`, any implemented primitive maps `0 ↦ 0` for `h ∈ [0, T]`. -/
lemma primitive_zero_of_accuracy_growth {d : ℕ} {s : ℝ} {hs : 0 ≤ s}
    {Φ Φhat : ℝ → TorusSobolev d s → TorusSobolev d s} {δ q T ω : ℝ}
    (hS1 : HasPrimitiveAccuracy hs Φ Φhat δ q T) (hR2 : HasExactGrowth s Φ T ω)
    {h : ℝ} (hh0 : 0 ≤ h) (hhT : h ≤ T) : Φhat h 0 = 0 := by
  have h0_exact : Φ h 0 = 0 := by
    have hnorm := hR2 h ⟨by linarith, hhT⟩ 0
    simp only [norm_zero, mul_zero] at hnorm
    exact norm_le_zero_iff.1 hnorm
  have h1 := hS1 h ⟨hh0, hhT⟩ 0
  simp only [norm_zero, mul_zero, h0_exact, map_zero, sub_zero, norm_le_zero_iff] at h1
  exact toL2Embed_injective hs (by simpa using h1)

/-- Combining `(S1)`, `(S2)`, and `(R2)` implies `‖Φhat_h(u)‖_{H^s} ≤ exp(ωtilde h) ‖u‖_{H^s}`
for `h ∈ [0, T]`. -/
lemma norm_primitive_le_of_stability {d : ℕ} {s : ℝ} {hs : 0 ≤ s}
    {Φ Φhat : ℝ → TorusSobolev d s → TorusSobolev d s} {δ q T ω ωtilde : ℝ}
    (hS1 : HasPrimitiveAccuracy hs Φ Φhat δ q T)
    (hS2 : HasSobolevLipschitzStability s Φhat T ωtilde)
    (hR2 : HasExactGrowth s Φ T ω)
    {h : ℝ} (hh0 : 0 ≤ h) (hhT : h ≤ T) (u : TorusSobolev d s) :
    ‖Φhat h u‖ ≤ Real.exp (ωtilde * h) * ‖u‖ := by
  have h0 := primitive_zero_of_accuracy_growth hS1 hR2 hh0 hhT
  have hlip := hS2 h ⟨by linarith, hhT⟩ u 0
  rwa [h0, sub_zero, sub_zero, abs_of_nonneg hh0] at hlip

/-- Inductive sub-solver error bound over any list of `FlowStep`s with `duration ∈ [0, T]`. -/
lemma error_decomp_steps_bound {d n : ℕ} {P : Type*} {s : ℝ} (hs : 0 ≤ s)
    (Φ Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s) (μ : P)
    {T ω ωtilde q C_sol : ℝ} (δ : Fin n → ℝ)
    (hω : 0 ≤ ω) (hC_sol : ∀ i : Fin n, δ i ≤ C_sol) (hC_nn : 0 ≤ C_sol)
    (hS1 : ∀ i : Fin n, HasPrimitiveAccuracy hs (Φ i μ) (Φhat i μ) (δ i) q T)
    (hS2 : ∀ i : Fin n, HasSobolevLipschitzStability s (Φhat i μ) T ωtilde)
    (hR2_exact : ∀ i : Fin n, HasExactGrowth s (Φ i μ) T ω)
    (hR2_lip : ∀ i : Fin n, HasL2LipschitzStability hs (Φ i μ) T ω)
    (steps : List (FlowStep n))
    (hdur : ∀ st ∈ steps, st.duration ∈ Set.Icc 0 T) (u₀ : TorusSobolev d s) :
    ‖toL2Embed hs (composeFlow Φ μ steps u₀) - toL2Embed hs (composeFlow Φhat μ steps u₀)‖ ≤
      C_sol * Real.exp (max ω ωtilde * (steps.map FlowStep.duration).sum) *
        (steps.map fun st ↦ st.duration ^ (q + 1)).sum * ‖u₀‖ := by
  let ωbar : ℝ := max ω ωtilde
  have hωbar : 0 ≤ ωbar := hω.trans (le_max_left ω ωtilde)
  induction steps generalizing u₀ with
  | nil => simp
  | cons st rest ih =>
    simp only [composeFlow_cons, List.map_cons, List.sum_cons]
    have hst_mem : st.duration ∈ Set.Icc 0 T := hdur st (List.mem_cons_self ..)
    have hrest_mem : ∀ st' ∈ rest, st'.duration ∈ Set.Icc 0 T :=
      fun st' h ↦ hdur st' (List.mem_cons_of_mem st h)
    have hrest_sum_nn : 0 ≤ (rest.map FlowStep.duration).sum := by
      refine List.sum_nonneg fun x hx ↦ ?_
      obtain ⟨st', hst', rfl⟩ := List.mem_map.1 hx
      exact (hrest_mem st' hst').1
    have hrest_q_nn : 0 ≤ (rest.map fun st' ↦ st'.duration ^ (q + 1)).sum := by
      refine List.sum_nonneg fun x hx ↦ ?_
      obtain ⟨st', hst', rfl⟩ := List.mem_map.1 hx
      exact Real.rpow_nonneg (hrest_mem st' hst').1 _
    have hdecomp :
        toL2Embed hs (composeFlow Φ μ rest (Φ st.opIdx μ st.duration u₀)) -
            toL2Embed hs (composeFlow Φhat μ rest (Φhat st.opIdx μ st.duration u₀)) =
          (toL2Embed hs (composeFlow Φ μ rest (Φ st.opIdx μ st.duration u₀)) -
            toL2Embed hs (composeFlow Φ μ rest (Φhat st.opIdx μ st.duration u₀))) +
          (toL2Embed hs (composeFlow Φ μ rest (Φhat st.opIdx μ st.duration u₀)) -
            toL2Embed hs (composeFlow Φhat μ rest (Φhat st.opIdx μ st.duration u₀))) := by
      abel
    have hterm1 :
        ‖toL2Embed hs (composeFlow Φ μ rest (Φ st.opIdx μ st.duration u₀)) -
            toL2Embed hs (composeFlow Φ μ rest (Φhat st.opIdx μ st.duration u₀))‖ ≤
          C_sol * Real.exp (ωbar * (st.duration + (rest.map FlowStep.duration).sum)) *
            st.duration ^ (q + 1) * ‖u₀‖ := by
      have hlip := l2LipschitzStability_composeFlow hR2_lip rest
        (fun st' h ↦ ⟨by linarith [(hrest_mem st' h).1, (hrest_mem st' h).2], (hrest_mem st' h).2⟩)
        (Φ st.opIdx μ st.duration u₀) (Φhat st.opIdx μ st.duration u₀)
      have hsum_abs : (rest.map fun st' ↦ |st'.duration|).sum =
          (rest.map FlowStep.duration).sum := by
        congr 1
        refine List.map_congr_left fun st' h ↦ abs_of_nonneg (hrest_mem st' h).1
      rw [hsum_abs] at hlip
      have hacc := hS1 st.opIdx st.duration hst_mem u₀
      rw [norm_sub_rev] at hacc
      have hexp_le :
          Real.exp (ω * (rest.map FlowStep.duration).sum) ≤
            Real.exp (ωbar * (st.duration + (rest.map FlowStep.duration).sum)) := by
        apply Real.exp_le_exp.2
        have h1 : ω * (rest.map FlowStep.duration).sum ≤
            ωbar * (rest.map FlowStep.duration).sum :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hrest_sum_nn
        have h2 : 0 ≤ ωbar * st.duration := mul_nonneg hωbar hst_mem.1
        linarith
      calc
        _ ≤ Real.exp (ω * (rest.map FlowStep.duration).sum) *
              (δ st.opIdx * st.duration ^ (q + 1) * ‖u₀‖) :=
            hlip.trans (mul_le_mul_of_nonneg_left hacc (Real.exp_pos _).le)
        _ ≤ Real.exp (ωbar * (st.duration + (rest.map FlowStep.duration).sum)) *
              (C_sol * st.duration ^ (q + 1) * ‖u₀‖) := by
            refine mul_le_mul hexp_le ?_ ((norm_nonneg _).trans hacc) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (hC_sol st.opIdx) (Real.rpow_nonneg hst_mem.1 _))
              (norm_nonneg u₀)
        _ = _ := by ring
    have hterm2 :
        ‖toL2Embed hs (composeFlow Φ μ rest (Φhat st.opIdx μ st.duration u₀)) -
            toL2Embed hs (composeFlow Φhat μ rest (Φhat st.opIdx μ st.duration u₀))‖ ≤
          C_sol * Real.exp (ωbar * (st.duration + (rest.map FlowStep.duration).sum)) *
            (rest.map fun st' ↦ st'.duration ^ (q + 1)).sum * ‖u₀‖ := by
      have hih := ih hrest_mem (Φhat st.opIdx μ st.duration u₀)
      have hgrow := norm_primitive_le_of_stability (hS1 st.opIdx) (hS2 st.opIdx)
        (hR2_exact st.opIdx) hst_mem.1 hst_mem.2 u₀
      have hexp_le :
          Real.exp (ωbar * (rest.map FlowStep.duration).sum) * Real.exp (ωtilde * st.duration) ≤
            Real.exp (ωbar * (st.duration + (rest.map FlowStep.duration).sum)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : ωtilde * st.duration ≤ ωbar * st.duration :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hst_mem.1
        linarith
      calc
        _ ≤ C_sol * Real.exp (ωbar * (rest.map FlowStep.duration).sum) *
              (rest.map fun st' ↦ st'.duration ^ (q + 1)).sum *
              (Real.exp (ωtilde * st.duration) * ‖u₀‖) :=
            hih.trans (mul_le_mul_of_nonneg_left hgrow (by positivity))
        _ = C_sol * (Real.exp (ωbar * (rest.map FlowStep.duration).sum) *
              Real.exp (ωtilde * st.duration)) *
              (rest.map fun st' ↦ st'.duration ^ (q + 1)).sum * ‖u₀‖ := by ring
        _ ≤ C_sol * Real.exp (ωbar * (st.duration + (rest.map FlowStep.duration).sum)) *
              (rest.map fun st' ↦ st'.duration ^ (q + 1)).sum * ‖u₀‖ := by gcongr
    rw [hdecomp]
    refine (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
    ring

/-- **Theorem (`thm:error_decomp_appendix`)**: under `(S1)`, `(S2)`, `(R2)` growth, and repaired
`L²`-Lipschitz stability `HasL2LipschitzStability`, the prediction error of any splitting strategy
`θ` with total time `θ.totalTime ≤ T` decomposes into splitting error plus primitive sub-solver
error bounded by `C_sol * exp(max ω ωtilde * T) * (∑ r, τ_r^{q+1}) * ‖u₀‖`. -/
theorem thm_error_decomp_appendix {d n Kmax : ℕ} {P : Type*} {s : ℝ} (hs : 0 ≤ s)
    (Φ Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s) (μ : P)
    (θ : SplitStrategy n Kmax) (u_ref : TorusL2 d) (u₀ : TorusSobolev d s)
    {T ω ωtilde q C_sol : ℝ} (δ : Fin n → ℝ)
    (hω : 0 ≤ ω) (hC_sol : ∀ i : Fin n, δ i ≤ C_sol) (hC_nn : 0 ≤ C_sol)
    (hS1 : ∀ i : Fin n, HasPrimitiveAccuracy hs (Φ i μ) (Φhat i μ) (δ i) q T)
    (hS2 : ∀ i : Fin n, HasSobolevLipschitzStability s (Φhat i μ) T ωtilde)
    (hR2_exact : ∀ i : Fin n, HasExactGrowth s (Φ i μ) T ω)
    (hR2_lip : ∀ i : Fin n, HasL2LipschitzStability hs (Φ i μ) T ω)
    (htot : θ.totalTime ≤ T) :
    surrogateLoss u_ref (toL2Embed hs (evalHycop Φhat μ θ u₀)) ≤
      surrogateLoss u_ref (toL2Embed hs (evalHycop Φ μ θ u₀)) +
        ‖toL2Embed hs (evalHycop Φ μ θ u₀) - toL2Embed hs (evalHycop Φhat μ θ u₀)‖ ∧
    ‖toL2Embed hs (evalHycop Φ μ θ u₀) - toL2Embed hs (evalHycop Φhat μ θ u₀)‖ ≤
      C_sol * Real.exp (max ω ωtilde * T) *
        (∑ r : Fin θ.len, (θ.taus r) ^ (q + 1)) * ‖u₀‖ := by
  have htri := error_decomp_triangle u_ref (toL2Embed hs (evalHycop Φ μ θ u₀))
    (toL2Embed hs (evalHycop Φhat μ θ u₀))
  rw [surrogateLoss_def] at htri ⊢
  have hsum_dur : (θ.toFlowSteps.map FlowStep.duration).sum = θ.totalTime := by
    rw [SplitStrategy.toFlowSteps_def, List.map_map]
    exact sum_map_finRange θ.taus
  have hsum_q : (θ.toFlowSteps.map fun st ↦ st.duration ^ (q + 1)).sum =
      ∑ r : Fin θ.len, (θ.taus r) ^ (q + 1) := by
    rw [SplitStrategy.toFlowSteps_def, List.map_map]
    exact sum_map_finRange fun r ↦ (θ.taus r) ^ (q + 1)
  have hdur : ∀ st ∈ θ.toFlowSteps, st.duration ∈ Set.Icc 0 T := by
    intro st hst
    rw [SplitStrategy.toFlowSteps_def, List.mem_map] at hst
    obtain ⟨r, _, rfl⟩ := hst
    have hr_pos : 0 < θ.taus r := θ.taus_pos r
    have hr_le_sum : θ.taus r ≤ θ.totalTime :=
      Finset.single_le_sum (fun j _ ↦ (θ.taus_pos j).le) (Finset.mem_univ r)
    exact ⟨hr_pos.le, hr_le_sum.trans htot⟩
  have hsteps := error_decomp_steps_bound hs Φ Φhat μ δ hω hC_sol hC_nn hS1 hS2 hR2_exact
    hR2_lip θ.toFlowSteps hdur u₀
  rw [hsum_dur, hsum_q] at hsteps
  rw [evalHycop_def, evalHycop_def]
  have hωbar : 0 ≤ max ω ωtilde := hω.trans (le_max_left ω ωtilde)
  have hexp : Real.exp (max ω ωtilde * θ.totalTime) ≤ Real.exp (max ω ωtilde * T) := by
    apply Real.exp_le_exp.2; gcongr
  have hbound :
      ‖toL2Embed hs (composeFlow Φ μ θ.toFlowSteps u₀) -
          toL2Embed hs (composeFlow Φhat μ θ.toFlowSteps u₀)‖ ≤
        C_sol * Real.exp (max ω ωtilde * T) *
          (∑ r : Fin θ.len, (θ.taus r) ^ (q + 1)) * ‖u₀‖ := by
    refine hsteps.trans ?_
    have hq_nn : 0 ≤ ∑ r : Fin θ.len, (θ.taus r) ^ (q + 1) :=
      Finset.sum_nonneg fun r _ ↦ Real.rpow_nonneg (θ.taus_pos r).le _
    gcongr
  exact ⟨htri, hbound⟩

private lemma sum_map_flatten_replicate {α : Type*} (N : ℕ) (l : List α) (f : α → ℝ) :
    ((List.replicate N l).flatten.map f).sum = (N : ℝ) * (l.map f).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih]
    push_cast
    ring

private lemma sum_map_rpow_le {α : Type*} (l : List α) (d : α → ℝ) {B q : ℝ}
    (hd0 : ∀ x ∈ l, 0 ≤ d x) (hdB : ∀ x ∈ l, d x ≤ B) (hq : 0 ≤ q) :
    (l.map fun x ↦ d x ^ (q + 1)).sum ≤ B ^ q * (l.map d).sum := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    have hx0 : 0 ≤ d x := hd0 x (List.mem_cons_self ..)
    have hxB : d x ≤ B := hdB x (List.mem_cons_self ..)
    have hrest := ih (fun y hy ↦ hd0 y (List.mem_cons_of_mem x hy))
      (fun y hy ↦ hdB y (List.mem_cons_of_mem x hy))
    have hxpow : d x ^ (q + 1) ≤ B ^ q * d x := by
      rw [Real.rpow_add_one' hx0 (by linarith : q + 1 ≠ 0)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx0 hxB hq) hx0
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add hxpow hrest

/-- **Corollary (`cor:total_error`)**: for any `N`-fold iterated order-`p` splitting scheme
`iteratedStepProg stepProg N (T / N)` with macro-step `h = T / N`, nonnegative substep durations
`≤ c_dur * h` inside `[0, T]`, macro-step total duration `≤ D * h`, global splitting error
`≤ C_split * h^p`, and order-`q` implemented primitives (`0 ≤ q`), the total `L²` error satisfies
`‖u_ref - Φhat_comp(u₀)‖_{L²} ≤ C_split * h^p + C_sol' * h^q` (`main.tex:2118–2125`). -/
theorem cor_total_error {d n : ℕ} {P : Type*} {s : ℝ} (hs : 0 ≤ s)
    (Φ Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s) (μ : P)
    (stepProg : ℝ → List (FlowStep n))
    (u_ref : TorusL2 d) (u₀ : TorusSobolev d s)
    {T ω ωtilde p q C_split C_sol c_dur D : ℝ} {N : ℕ} (δ : Fin n → ℝ)
    (hT : 0 ≤ T) (hN : 0 < N) (hω : 0 ≤ ω) (hq : 0 ≤ q) (hc_dur : 0 ≤ c_dur)
    (hC_sol : ∀ i : Fin n, δ i ≤ C_sol) (hC_nn : 0 ≤ C_sol)
    (hstep_mem : ∀ st ∈ stepProg (T / N), st.duration ∈ Set.Icc 0 T)
    (hstep_dur : ∀ st ∈ stepProg (T / N), st.duration ≤ c_dur * (T / N))
    (hstep_sum : ((stepProg (T / N)).map FlowStep.duration).sum ≤ D * (T / N))
    (hsplit :
      ‖u_ref - toL2Embed hs (composeFlow Φ μ (iteratedStepProg stepProg N (T / N)) u₀)‖ ≤
        C_split * (T / N) ^ p)
    (hS1 : ∀ i : Fin n, HasPrimitiveAccuracy hs (Φ i μ) (Φhat i μ) (δ i) q T)
    (hS2 : ∀ i : Fin n, HasSobolevLipschitzStability s (Φhat i μ) T ωtilde)
    (hR2_exact : ∀ i : Fin n, HasExactGrowth s (Φ i μ) T ω)
    (hR2_lip : ∀ i : Fin n, HasL2LipschitzStability hs (Φ i μ) T ω) :
    let h : ℝ := T / N
    ‖u_ref - toL2Embed hs (composeFlow Φhat μ (iteratedStepProg stepProg N h) u₀)‖ ≤
      C_split * h ^ p +
        D * T * c_dur ^ q * C_sol * Real.exp (D * max ω ωtilde * T) * ‖u₀‖ * h ^ q := by
  let h : ℝ := T / N
  have hh0 : 0 ≤ h := div_nonneg hT (Nat.cast_nonneg N)
  have hNh : (N : ℝ) * h = T := mul_div_cancel₀ T (Nat.cast_ne_zero.2 hN.ne')
  have hdur : ∀ st ∈ iteratedStepProg stepProg N h, st.duration ∈ Set.Icc 0 T := by
    intro st hst
    rw [iteratedStepProg_def, List.mem_flatten] at hst
    obtain ⟨l, hl, hstl⟩ := hst
    rw [(List.mem_replicate.1 hl).2] at hstl
    exact hstep_mem st hstl
  have hsum_dur : ((iteratedStepProg stepProg N h).map FlowStep.duration).sum ≤ D * T := by
    rw [iteratedStepProg_def, sum_map_flatten_replicate]
    calc
      (N : ℝ) * ((stepProg h).map FlowStep.duration).sum ≤ (N : ℝ) * (D * h) := by
        gcongr
      _ = D * ((N : ℝ) * h) := by ring
      _ = D * T := by rw [hNh]
  have hsum_q : ((iteratedStepProg stepProg N h).map fun st ↦ st.duration ^ (q + 1)).sum ≤
      D * T * c_dur ^ q * h ^ q := by
    rw [iteratedStepProg_def, sum_map_flatten_replicate]
    have hstep_q : ((stepProg h).map fun st ↦ st.duration ^ (q + 1)).sum ≤
        (c_dur * h) ^ q * ((stepProg h).map FlowStep.duration).sum :=
      sum_map_rpow_le (stepProg h) FlowStep.duration (fun st hst ↦ (hstep_mem st hst).1)
        hstep_dur hq
    calc
      (N : ℝ) * ((stepProg h).map fun st ↦ st.duration ^ (q + 1)).sum
          ≤ (N : ℝ) * ((c_dur * h) ^ q * (D * h)) := by
            gcongr
            exact hstep_q.trans (mul_le_mul_of_nonneg_left hstep_sum (Real.rpow_nonneg
              (mul_nonneg hc_dur hh0) q))
      _ = D * ((N : ℝ) * h) * (c_dur * h) ^ q := by ring
      _ = D * T * c_dur ^ q * h ^ q := by
            rw [hNh, Real.mul_rpow hc_dur hh0]; ring
  have hsteps := error_decomp_steps_bound hs Φ Φhat μ δ hω hC_sol hC_nn hS1 hS2 hR2_exact
    hR2_lip (iteratedStepProg stepProg N h) hdur u₀
  have hωbar : 0 ≤ max ω ωtilde := hω.trans (le_max_left ω ωtilde)
  have hexp_le : Real.exp (max ω ωtilde * ((iteratedStepProg stepProg N h).map
      FlowStep.duration).sum) ≤ Real.exp (D * max ω ωtilde * T) := by
    apply Real.exp_le_exp.2
    calc
      max ω ωtilde * ((iteratedStepProg stepProg N h).map FlowStep.duration).sum
          ≤ max ω ωtilde * (D * T) := by gcongr
      _ = D * max ω ωtilde * T := by ring
  have hsum_q_nn : 0 ≤ ((iteratedStepProg stepProg N h).map fun st ↦
      st.duration ^ (q + 1)).sum := by
    refine List.sum_nonneg fun x hx ↦ ?_
    obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hx
    exact Real.rpow_nonneg (hdur st hst).1 _
  have hsub_bd :
      ‖toL2Embed hs (composeFlow Φ μ (iteratedStepProg stepProg N h) u₀) -
          toL2Embed hs (composeFlow Φhat μ (iteratedStepProg stepProg N h) u₀)‖ ≤
        D * T * c_dur ^ q * C_sol * Real.exp (D * max ω ωtilde * T) * ‖u₀‖ * h ^ q := by
    refine hsteps.trans ?_
    calc
      C_sol *
          Real.exp (max ω ωtilde * ((iteratedStepProg stepProg N h).map FlowStep.duration).sum) *
          ((iteratedStepProg stepProg N h).map fun st ↦ st.duration ^ (q + 1)).sum * ‖u₀‖
          ≤ C_sol * Real.exp (D * max ω ωtilde * T) * (D * T * c_dur ^ q * h ^ q) * ‖u₀‖ := by
            gcongr
      _ = D * T * c_dur ^ q * C_sol * Real.exp (D * max ω ωtilde * T) * ‖u₀‖ * h ^ q := by ring
  have htri :
      ‖u_ref - toL2Embed hs (composeFlow Φhat μ (iteratedStepProg stepProg N h) u₀)‖ ≤
        ‖u_ref - toL2Embed hs (composeFlow Φ μ (iteratedStepProg stepProg N h) u₀)‖ +
          ‖toL2Embed hs (composeFlow Φ μ (iteratedStepProg stepProg N h) u₀) -
            toL2Embed hs (composeFlow Φhat μ (iteratedStepProg stepProg N h) u₀)‖ := by
    rw [show u_ref - toL2Embed hs (composeFlow Φhat μ (iteratedStepProg stepProg N h) u₀) =
        (u_ref - toL2Embed hs (composeFlow Φ μ (iteratedStepProg stepProg N h) u₀)) +
        (toL2Embed hs (composeFlow Φ μ (iteratedStepProg stepProg N h) u₀) -
          toL2Embed hs (composeFlow Φhat μ (iteratedStepProg stepProg N h) u₀)) by abel]
    exact norm_add_le _ _
  exact htri.trans (add_le_add hsplit hsub_bd)

/-- When `q ≥ p ≥ 0` and step size satisfies `h ≤ 1`, splitting error dominates and the total
error is `O(h^p)` for any `N`-fold iterated order-`p` splitting scheme (`cor:total_error`,
`main.tex:2118–2125`). -/
theorem cor_total_error_dom {d n : ℕ} {P : Type*} {s : ℝ} (hs : 0 ≤ s)
    (Φ Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s) (μ : P)
    (stepProg : ℝ → List (FlowStep n))
    (u_ref : TorusL2 d) (u₀ : TorusSobolev d s)
    {T ω ωtilde p q C_split C_sol c_dur D : ℝ} {N : ℕ} (δ : Fin n → ℝ)
    (hT : 0 ≤ T) (hN : 0 < N) (hω : 0 ≤ ω) (hp : 0 ≤ p) (hpq : p ≤ q)
    (hc_dur : 0 ≤ c_dur) (hh1 : T / N ≤ 1)
    (hC_sol : ∀ i : Fin n, δ i ≤ C_sol) (hC_nn : 0 ≤ C_sol)
    (hstep_mem : ∀ st ∈ stepProg (T / N), st.duration ∈ Set.Icc 0 T)
    (hstep_dur : ∀ st ∈ stepProg (T / N), st.duration ≤ c_dur * (T / N))
    (hstep_sum : ((stepProg (T / N)).map FlowStep.duration).sum ≤ D * (T / N))
    (hsplit :
      ‖u_ref - toL2Embed hs (composeFlow Φ μ (iteratedStepProg stepProg N (T / N)) u₀)‖ ≤
        C_split * (T / N) ^ p)
    (hS1 : ∀ i : Fin n, HasPrimitiveAccuracy hs (Φ i μ) (Φhat i μ) (δ i) q T)
    (hS2 : ∀ i : Fin n, HasSobolevLipschitzStability s (Φhat i μ) T ωtilde)
    (hR2_exact : ∀ i : Fin n, HasExactGrowth s (Φ i μ) T ω)
    (hR2_lip : ∀ i : Fin n, HasL2LipschitzStability hs (Φ i μ) T ω) :
    let h : ℝ := T / N
    ‖u_ref - toL2Embed hs (composeFlow Φhat μ (iteratedStepProg stepProg N h) u₀)‖ ≤
      (C_split + D * T * c_dur ^ q * C_sol * Real.exp (D * max ω ωtilde * T) * ‖u₀‖) * h ^ p := by
  let h : ℝ := T / N
  have hh0 : 0 ≤ h := div_nonneg hT (Nat.cast_nonneg N)
  have hq : 0 ≤ q := hp.trans hpq
  have hbase := cor_total_error hs Φ Φhat μ stepProg u_ref u₀ δ hT hN hω hq hc_dur hC_sol
    hC_nn hstep_mem hstep_dur hstep_sum hsplit hS1 hS2 hR2_exact hR2_lip
  have hpow : h ^ q ≤ h ^ p := Real.rpow_le_rpow_of_exponent_ge' hh0 hh1 hp hpq
  have hDT : 0 ≤ D * T := by
    rcases hT.eq_or_lt with rfl | hTpos
    · simp
    · have hhpos : 0 < T / N := div_pos hTpos (Nat.cast_pos.2 hN)
      have hsum_nn : 0 ≤ ((stepProg (T / N)).map FlowStep.duration).sum := by
        refine List.sum_nonneg fun x hx ↦ ?_
        obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hx
        exact (hstep_mem st hst).1
      have hD_nn : 0 ≤ D := nonneg_of_mul_nonneg_left (hsum_nn.trans hstep_sum) hhpos
      exact mul_nonneg hD_nn hT
  have hcoeff : 0 ≤ D * T * c_dur ^ q * C_sol * Real.exp (D * max ω ωtilde * T) * ‖u₀‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hDT (Real.rpow_nonneg hc_dur q)) hC_nn)
      (Real.exp_pos _).le) (norm_nonneg _)
  calc
    ‖u_ref - toL2Embed hs (composeFlow Φhat μ (iteratedStepProg stepProg N h) u₀)‖
        ≤ C_split * h ^ p +
            (D * T * c_dur ^ q * C_sol * Real.exp (D * max ω ωtilde * T) * ‖u₀‖) * h ^ q :=
          hbase
    _ ≤ C_split * h ^ p +
            (D * T * c_dur ^ q * C_sol * Real.exp (D * max ω ωtilde * T) * ‖u₀‖) * h ^ p := by
          gcongr
    _ = _ := by ring

/-- Concrete two-operator symmetric Strang macro-step `[(0, h / 2), (1, h), (0, h / 2)]` for
`p = 2` specialization of `cor_total_error`. -/
def strangStepProg (h : ℝ) : List (FlowStep 2) :=
  [⟨0, h / 2⟩, ⟨1, h⟩, ⟨0, h / 2⟩]

/-- Specialization of `cor_total_error` to second-order symmetric Strang splitting
(`p = 2`, `c_dur = 1`, `D = 2`). -/
theorem cor_total_error_strang {d : ℕ} {P : Type*} {s : ℝ} (hs : 0 ≤ s)
    (Φ Φhat : Fin 2 → P → ℝ → TorusSobolev d s → TorusSobolev d s) (μ : P)
    (u_ref : TorusL2 d) (u₀ : TorusSobolev d s)
    {T ω ωtilde q C_split C_sol : ℝ} {N : ℕ} (δ : Fin 2 → ℝ)
    (hT : 0 ≤ T) (hN : 0 < N) (hω : 0 ≤ ω) (hq : 0 ≤ q)
    (hC_sol : ∀ i : Fin 2, δ i ≤ C_sol) (hC_nn : 0 ≤ C_sol)
    (hsplit :
      ‖u_ref - toL2Embed hs (composeFlow Φ μ (iteratedStepProg strangStepProg N (T / N)) u₀)‖ ≤
        C_split * (T / N) ^ (2 : ℝ))
    (hS1 : ∀ i : Fin 2, HasPrimitiveAccuracy hs (Φ i μ) (Φhat i μ) (δ i) q T)
    (hS2 : ∀ i : Fin 2, HasSobolevLipschitzStability s (Φhat i μ) T ωtilde)
    (hR2_exact : ∀ i : Fin 2, HasExactGrowth s (Φ i μ) T ω)
    (hR2_lip : ∀ i : Fin 2, HasL2LipschitzStability hs (Φ i μ) T ω) :
    let h : ℝ := T / N
    ‖u_ref - toL2Embed hs (composeFlow Φhat μ (iteratedStepProg strangStepProg N h) u₀)‖ ≤
      C_split * h ^ (2 : ℝ) +
        2 * T * C_sol * Real.exp (2 * max ω ωtilde * T) * ‖u₀‖ * h ^ q := by
  let h : ℝ := T / N
  have hh0 : 0 ≤ h := div_nonneg hT (Nat.cast_nonneg N)
  have hhT : h ≤ T := div_le_self hT (by exact_mod_cast hN)
  have hmem : ∀ st ∈ strangStepProg h, st.duration ∈ Set.Icc 0 T := by
    intro st hst
    simp only [strangStepProg, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  have hdur : ∀ st ∈ strangStepProg h, st.duration ≤ 1 * h := by
    intro st hst
    simp only [strangStepProg, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl | rfl <;> linarith
  have hsum : ((strangStepProg h).map FlowStep.duration).sum ≤ 2 * h := by
    simp only [strangStepProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linarith
  have htot := cor_total_error hs Φ Φhat μ strangStepProg u_ref u₀ δ hT hN hω hq zero_le_one
    hC_sol hC_nn hmem hdur hsum hsplit hS1 hS2 hR2_exact hR2_lip
  simpa only [Real.one_rpow, mul_one] using htot

/-- Three-term mismatch + splitting + primitive error decomposition (`main.tex:804`) when the
dictionary omits a true physical mechanism (`u_true` vs surrogate-dictionary solution `u_dict`). -/
lemma error_decomp_with_mismatch {d : ℕ} (u_true u_dict u_exact u_hat : TorusL2 d) :
    surrogateLoss u_true u_hat ≤
      surrogateLoss u_true u_dict + surrogateLoss u_dict u_exact +
        surrogateLoss u_exact u_hat := by
  calc
    surrogateLoss u_true u_hat
        ≤ surrogateLoss u_true u_dict + surrogateLoss u_dict u_hat :=
          error_decomp_triangle u_true u_dict u_hat
    _ ≤ surrogateLoss u_true u_dict +
          (surrogateLoss u_dict u_exact + surrogateLoss u_exact u_hat) :=
          add_le_add le_rfl (error_decomp_triangle u_dict u_exact u_hat)
    _ = _ := by ring

end ErrorDecomposition

/-! ### 2. Concrete Non-Commuting Periodic PDE Witness (`TorusSobolev 1 s`) -/

section ConcreteNonCommutingPDE

/-- Fundamental unit Fourier wavevector `k = (1)` on the 1D periodic torus. -/
def e1Mode : Fin 1 → ℤ := fun _ ↦ 1

private lemma boxVol_unitLengths_one : PeriodicBox.boxVol (unitLengths 1) = 1 := by
  have hpos : ∀ j : Fin 1, 0 < unitLengths 1 j := fun _ ↦ zero_lt_one
  rw [PeriodicBox.boxVol_eq_prod hpos]
  simp

private lemma normWeight_unitLengths_zero (k : Fin 1 → ℤ) :
    PeriodicBox.normWeight (unitLengths 1) 0 k = 1 := by
  rw [PeriodicBox.normWeight_def, PeriodicBox.sobolevWeight_zero_left, mul_one,
    boxVol_unitLengths_one, Real.sqrt_one]

private lemma normWeight_unitLengths_one (k : Fin 1 → ℤ) :
    PeriodicBox.normWeight (unitLengths 1) 1 k =
      Real.sqrt (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2) := by
  have hpos0 : 0 < unitLengths 1 0 := zero_lt_one
  rw [PeriodicBox.normWeight_def, boxVol_unitLengths_one, Real.sqrt_one, one_mul,
    PeriodicBox.sobolevWeight_def, PeriodicBox.freqSq_def, Fin.sum_univ_one, PeriodicBox.freq_def,
    PeriodicBox.safeLen_of_pos hpos0, unitLengths_apply, div_one, ← Real.sqrt_eq_rpow]

private lemma sobolevEmbed_refl {d : ℕ} {s : ℝ} (u : TorusSobolev d s) :
    sobolevEmbed d le_rfl u = u := by
  ext k; simp

/-- Fourier shift advection unitary flow `(Φ_adv(t) u)_k = e^{-2π i k t} u_k` solving
`∂_t u = -∂_x u` on the 1D periodic torus `TorusSobolev 1 s`. -/
def advectFlow (s : ℝ) (t : ℝ) : TorusSobolev 1 s →L[ℂ] TorusSobolev 1 s :=
  let lm : TorusSobolev 1 s →ₗ[ℂ] TorusSobolev 1 s :=
    { toFun := fun u ↦
        ⟨fun k ↦ Complex.exp (((-(2 * Real.pi * (k 0 : ℝ) * t) : ℝ) : ℂ) * Complex.I) *
            u.coeff k,
          u.memℓp.mono' fun k ↦ by
            simp only [norm_smul, Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _),
              norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl]⟩
      map_add' := fun u v ↦ by ext k; simp [mul_add]
      map_smul' := fun c u ↦ by ext k; simp [mul_left_comm] }
  lm.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    have hsq : ‖lm u‖ ^ 2 = ‖u‖ ^ 2 := by
      refine (PeriodicBox.hasSum_norm_sq _).unique ((PeriodicBox.hasSum_norm_sq u).congr fun k ↦ ?_)
      simp only [lm, LinearMap.coe_mk, AddHom.coe_mk, norm_mul,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq)

@[simp]
lemma advectFlow_coeff (s t : ℝ) (u : TorusSobolev 1 s) (k : Fin 1 → ℤ) :
    (advectFlow s t u).coeff k =
      Complex.exp (((-(2 * Real.pi * (k 0 : ℝ) * t) : ℝ) : ℂ) * Complex.I) * u.coeff k := rfl

@[simp]
lemma advectFlow_zero (s : ℝ) (u : TorusSobolev 1 s) : advectFlow s 0 u = u := by
  ext k; simp

@[simp]
lemma norm_advectFlow (s t : ℝ) (u : TorusSobolev 1 s) : ‖advectFlow s t u‖ = ‖u‖ := by
  have hsq : ‖advectFlow s t u‖ ^ 2 = ‖u‖ ^ 2 := by
    refine (PeriodicBox.hasSum_norm_sq _).unique
      ((PeriodicBox.hasSum_norm_sq u).congr fun k ↦ ?_)
    simp only [advectFlow_coeff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

lemma sobolevEmbed_advectFlow {s s' : ℝ} (h : s' ≤ s) (t : ℝ) (u : TorusSobolev 1 s) :
    sobolevEmbed 1 h (advectFlow s t u) = advectFlow s' t (sobolevEmbed 1 h u) := by
  ext k; simp

lemma advectFlow_exactGrowth (s T : ℝ) :
    HasExactGrowth s (fun t u ↦ advectFlow s t u) T 0 := by
  intro t _ u
  rw [norm_advectFlow, zero_mul, Real.exp_zero, one_mul]

lemma advectFlow_l2Lipschitz {s : ℝ} (hs : 0 ≤ s) (T : ℝ) :
    HasL2LipschitzStability hs (fun t u ↦ advectFlow s t u) T 0 := by
  intro t _ u v
  dsimp only
  rw [← map_sub, ← (advectFlow s t).map_sub, norm_toL2Embed_eq, sobolevEmbed_advectFlow,
    norm_advectFlow, ← norm_toL2Embed_eq, map_sub, zero_mul, Real.exp_zero, one_mul]

/-- First-order advection differential operator `-∂_x : H¹(𝕋¹) →L[ℂ] H⁰(𝕋¹)`. -/
def derivXOp : TorusSobolev 1 1 →L[ℂ] TorusSobolev 1 0 :=
  let lm : TorusSobolev 1 1 →ₗ[ℂ] TorusSobolev 1 0 :=
    { toFun := fun u ↦
        ⟨fun k ↦ (((-(2 * Real.pi * (k 0 : ℝ)) : ℝ) : ℂ) * Complex.I) * u.coeff k, by
          refine u.memℓp.mono' fun k ↦ ?_
          rw [norm_smul, norm_smul, normWeight_unitLengths_zero, norm_one, one_mul,
            normWeight_unitLengths_one, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
            mul_one, Real.norm_eq_abs, abs_neg,
            Real.norm_of_nonneg (Real.sqrt_nonneg (1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2))]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg (u.coeff k))
          have hsq : |2 * Real.pi * (k 0 : ℝ)| = Real.sqrt ((2 * Real.pi * (k 0 : ℝ)) ^ 2) :=
            (Real.sqrt_sq_eq_abs _).symm
          rw [hsq]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)⟩
      map_add' := fun u v ↦ by ext k; simp [mul_add]
      map_smul' := fun c u ↦ by ext k; simp [mul_left_comm] }
  lm.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    have hsq : ‖lm u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      refine hasSum_le (fun k ↦ ?_) (PeriodicBox.hasSum_norm_sq _)
        (PeriodicBox.hasSum_norm_sq u)
      have hpos0 : 0 < unitLengths 1 0 := zero_lt_one
      rw [boxVol_unitLengths_one, one_mul, one_mul, PeriodicBox.freqSq_def, Fin.sum_univ_one,
        PeriodicBox.freq_def, PeriodicBox.safeLen_of_pos hpos0, unitLengths_apply, div_one]
      simp only [lm, LinearMap.coe_mk, AddHom.coe_mk, Real.rpow_zero, one_mul,
        Real.rpow_one, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_neg]
      have hle : (2 * Real.pi * (k 0 : ℝ)) ^ 2 ≤ 1 + (2 * Real.pi * (k 0 : ℝ)) ^ 2 :=
        le_add_of_nonneg_left zero_le_one
      rw [mul_pow, sq_abs]
      gcongr
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg u) two_ne_zero).1 hsq

@[simp]
lemma derivXOp_coeff (u : TorusSobolev 1 1) (k : Fin 1 → ℤ) :
    (derivXOp u).coeff k =
      (((-(2 * Real.pi * (k 0 : ℝ)) : ℝ) : ℂ) * Complex.I) * u.coeff k := rfl

lemma advectFlow_isSubflow (T : ℝ) :
    IsSubflowOf zero_le_one (fun u ↦ toL2Iso 1 (derivXOp u))
      (fun t u ↦ advectFlow 1 t u) T := by
  intro v
  refine ⟨advectFlow_zero 1 v, ?_, ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ advectFlow 1 t v) := by
      rw [continuous_iff_continuousAt]
      intro t₀
      have hbound : Summable (fun k : Fin 1 → ℤ ↦
          (2 * PeriodicBox.normWeight (unitLengths 1) 1 k * ‖v.coeff k‖) ^ 2) := by
        have hsq := (PeriodicBox.hasSum_norm_sq v).summable.mul_left (4 : ℝ)
        refine hsq.congr fun k ↦ ?_
        rw [mul_pow, mul_pow, PeriodicBox.normWeight_sq, boxVol_unitLengths_one, one_mul,
          Real.rpow_one]
        ring
      refine PeriodicBox.tendsto_of_tendsto_coeff hbound (fun k ↦ ?_)
        (Eventually.of_forall fun t k ↦ ?_)
      · simp only [advectFlow_coeff]
        exact Continuous.continuousAt (by fun_prop)
      · simp only [advectFlow_coeff, ← sub_mul, norm_mul]
        have hdiff_le :
            ‖Complex.exp (((-(2 * Real.pi * (k 0 : ℝ) * t) : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((-(2 * Real.pi * (k 0 : ℝ) * t₀) : ℝ) : ℂ) * Complex.I)‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by
            rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num)
        have hnw_nn : 0 ≤ PeriodicBox.normWeight (unitLengths 1) 1 k :=
          PeriodicBox.normWeight_nonneg _ _ _
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        calc
          PeriodicBox.normWeight (unitLengths 1) 1 k *
              (‖Complex.exp (((-(2 * Real.pi * (k 0 : ℝ) * t) : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (((-(2 * Real.pi * (k 0 : ℝ) * t₀) : ℝ) : ℂ) * Complex.I)‖ *
                ‖v.coeff k‖)
              ≤ PeriodicBox.normWeight (unitLengths 1) 1 k * (2 * ‖v.coeff k‖) := by
                gcongr
          _ = 2 * PeriodicBox.normWeight (unitLengths 1) 1 k * ‖v.coeff k‖ := by ring
    exact hcont.continuousOn
  · intro t _
    have hcurve :
        HasDerivAt (fun τ : ℝ ↦ advectFlow 0 τ (sobolevEmbed 1 zero_le_one v))
          (derivXOp (advectFlow 1 t v)) t := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hbound : Summable (fun k : Fin 1 → ℤ ↦
          (2 * PeriodicBox.normWeight (unitLengths 1) 1 k * ‖v.coeff k‖) ^ 2) := by
        have hsq := (PeriodicBox.hasSum_norm_sq v).summable.mul_left (4 : ℝ)
        refine hsq.congr fun k ↦ ?_
        rw [mul_pow, mul_pow, PeriodicBox.normWeight_sq, boxVol_unitLengths_one, one_mul,
          Real.rpow_one]
        ring
      refine PeriodicBox.tendsto_of_tendsto_coeff hbound (fun k ↦ ?_) ?_
      · have hfun_lin : (fun τ : ℝ ↦ -(2 * Real.pi * (k 0 : ℝ)) * τ) =
            fun τ : ℝ ↦ -(2 * Real.pi * (k 0 : ℝ) * τ) := funext fun τ ↦ by ring
        have hlin : HasDerivAt (fun τ : ℝ ↦ -(2 * Real.pi * (k 0 : ℝ) * τ))
            (-(2 * Real.pi * (k 0 : ℝ))) t := by
          rw [← hfun_lin]
          simpa using (hasDerivAt_id t).const_mul (-(2 * Real.pi * (k 0 : ℝ)))
        have hderiv_k :
            HasDerivAt
              (fun τ : ℝ ↦
                Complex.exp (((-(2 * Real.pi * (k 0 : ℝ) * τ) : ℝ) : ℂ) * Complex.I) *
                  v.coeff k)
              ((derivXOp (advectFlow 1 t v)).coeff k) t := by
          have hcexp := ((hlin.ofReal_comp.mul_const Complex.I).cexp).mul_const (v.coeff k)
          refine hcexp.congr_deriv ?_
          simp only [derivXOp_coeff, advectFlow_coeff]
          push_cast; ring
        rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv_k
        refine hderiv_k.congr' (Eventually.of_forall fun h ↦ ?_)
        simp only [PeriodicBox.real_smul_coeff, PeriodicBox.sub_coeff, advectFlow_coeff,
          sobolevEmbed_coeff, Complex.real_smul, mul_sub]
      · filter_upwards [self_mem_nhdsWithin] with h hh
        intro k
        have hh0 : h ≠ 0 := hh
        let ωk : ℝ := -(2 * Real.pi * (k 0 : ℝ))
        let φk : ℝ → ℂ := fun τ ↦
          Complex.exp (((-(2 * Real.pi * (k 0 : ℝ) * τ) : ℝ) : ℂ) * Complex.I)
        have hderiv_φ : ∀ τ ∈ Set.univ,
            HasDerivWithinAt φk ((((ωk : ℝ) : ℂ) * Complex.I) * φk τ) Set.univ τ := by
          intro τ _
          have hfun_lin : (fun r : ℝ ↦ ωk * r) =
              fun r : ℝ ↦ -(2 * Real.pi * (k 0 : ℝ) * r) := funext fun r ↦ by
            dsimp [ωk]; ring
          have hlin : HasDerivAt (fun r : ℝ ↦ -(2 * Real.pi * (k 0 : ℝ) * r)) ωk τ := by
            rw [← hfun_lin]
            simpa using (hasDerivAt_id τ).const_mul ωk
          have h1 := ((hlin.ofReal_comp.mul_const Complex.I).cexp).hasDerivWithinAt (s := Set.univ)
          refine h1.congr_deriv ?_
          dsimp [φk, ωk]; push_cast; ring
        have hbd_φ : ∀ τ ∈ Set.univ, ‖(((ωk : ℝ) : ℂ) * Complex.I) * φk τ‖ ≤ |ωk| := by
          intro τ _
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]
        have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_φ hbd_φ
          (Set.mem_univ t) (Set.mem_univ (t + h))
        rw [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
        have hdiff_coeff :
            ((h⁻¹ • (advectFlow 0 (t + h) (sobolevEmbed 1 zero_le_one v) -
                advectFlow 0 t (sobolevEmbed 1 zero_le_one v))).coeff k -
              (derivXOp (advectFlow 1 t v)).coeff k) =
              ((h⁻¹ : ℂ) * (φk (t + h) - φk t) - ((ωk : ℂ) * Complex.I) * φk t) * v.coeff k := by
          simp only [PeriodicBox.real_smul_coeff, PeriodicBox.sub_coeff, advectFlow_coeff,
            sobolevEmbed_coeff, derivXOp_coeff, φk, ωk]
          push_cast; ring
        have hcoef_norm :
            ‖((h⁻¹ : ℂ) * (φk (t + h) - φk t) - ((ωk : ℂ) * Complex.I) * φk t) *
                v.coeff k‖ ≤ 2 * |ωk| * ‖v.coeff k‖ := by
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          have h1 : ‖(h⁻¹ : ℂ) * (φk (t + h) - φk t)‖ ≤ |ωk| := by
            rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
            calc
              |h|⁻¹ * ‖φk (t + h) - φk t‖ ≤ |h|⁻¹ * (|ωk| * |h|) := by gcongr
              _ = |ωk| := by
                rw [mul_comm |ωk|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hh0), one_mul]
          have h2 : ‖((ωk : ℂ) * Complex.I) * φk t‖ ≤ |ωk| := hbd_φ t (Set.mem_univ t)
          exact (norm_sub_le _ _).trans (by linarith)
        rw [hdiff_coeff]
        have hnw0_nn : 0 ≤ PeriodicBox.normWeight (unitLengths 1) 0 k :=
          PeriodicBox.normWeight_nonneg _ _ _
        refine pow_le_pow_left₀ (mul_nonneg hnw0_nn (norm_nonneg _)) ?_ 2
        have hω_le : |ωk| ≤ PeriodicBox.normWeight (unitLengths 1) 1 k := by
          rw [normWeight_unitLengths_one]
          have hsq : |ωk| = Real.sqrt ((2 * Real.pi * (k 0 : ℝ)) ^ 2) := by
            dsimp [ωk]; rw [abs_neg, Real.sqrt_sq_eq_abs]
          rw [hsq]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one)
        calc
          PeriodicBox.normWeight (unitLengths 1) 0 k *
              ‖((h⁻¹ : ℂ) * (φk (t + h) - φk t) - ((ωk : ℂ) * Complex.I) * φk t) *
                  v.coeff k‖
              ≤ 1 * (2 * |ωk| * ‖v.coeff k‖) := by
                rw [normWeight_unitLengths_zero]
                gcongr
          _ ≤ 2 * PeriodicBox.normWeight (unitLengths 1) 1 k * ‖v.coeff k‖ := by
                nlinarith [norm_nonneg (v.coeff k)]
    let isoR := (toL2Iso 1).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have hL2 := isoR.hasFDerivAt.comp_hasDerivAt t hcurve
    have hfun : (fun τ : ℝ ↦ toL2Embed zero_le_one (advectFlow 1 τ v)) =
        fun τ : ℝ ↦ toL2Iso 1 (advectFlow 0 τ (sobolevEmbed 1 zero_le_one v)) := by
      ext1 τ; rw [toL2Embed_apply, sobolevEmbed_advectFlow]
    rw [hfun]
    exact hL2.hasDerivWithinAt

/-- Frequency-shift operator `(T_δ u)_k = u_{k + δ}` on `TorusSobolev 1 s` (`s ≥ 0`). -/
def fourierShiftOp (s : ℝ) (hs : 0 ≤ s) (δ : Fin 1 → ℤ) :
    TorusSobolev 1 s →L[ℂ] TorusSobolev 1 s :=
  let lm : TorusSobolev 1 s →ₗ[ℂ] TorusSobolev 1 s :=
    { toFun := fun u ↦
        ⟨fun k ↦ u.coeff (k + δ), by
          rw [memℓp_gen_iff (by norm_num)]
          let C : ℝ := (2 : ℝ) ^ (s / 2) * PeriodicBox.sobolevWeight (unitLengths 1) s δ
          have hC : 0 ≤ C := mul_nonneg (by positivity) (PeriodicBox.sobolevWeight_nonneg _ _ _)
          have hsum :
              Summable (fun k : Fin 1 → ℤ ↦
                (C * (PeriodicBox.normWeight (unitLengths 1) s (k + δ) *
                  ‖u.coeff (k + δ)‖)) ^ 2) := by
            have hbase := ((Equiv.addRight δ).summable_iff.2
              (PeriodicBox.hasSum_norm_sq u).summable).mul_left (C ^ 2)
            refine hbase.congr fun k ↦ ?_
            simp only [Function.comp_apply, Equiv.coe_addRight, mul_pow,
              PeriodicBox.normWeight_sq, boxVol_unitLengths_one, one_mul]
          refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul,
            Real.norm_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _)]
          have hnw_nn : 0 ≤ PeriodicBox.normWeight (unitLengths 1) s k :=
            PeriodicBox.normWeight_nonneg _ _ _
          refine pow_le_pow_left₀ (mul_nonneg hnw_nn (norm_nonneg _)) ?_ 2
          have hpeetre : PeriodicBox.sobolevWeight (unitLengths 1) s k ≤
              C * PeriodicBox.sobolevWeight (unitLengths 1) s (k + δ) := by
            have hp := PeriodicBox.sobolevWeight_add_le (unitLengths 1) hs (k + δ) (-δ)
            simp only [add_neg_cancel_right, PeriodicBox.sobolevWeight_neg_right] at hp
            exact hp.trans_eq (by dsimp [C]; ring)
          have hnw : PeriodicBox.normWeight (unitLengths 1) s k ≤
              C * PeriodicBox.normWeight (unitLengths 1) s (k + δ) := by
            rw [PeriodicBox.normWeight_def, PeriodicBox.normWeight_def]
            have hsqrt_nn : 0 ≤ Real.sqrt (PeriodicBox.boxVol (unitLengths 1)) :=
              Real.sqrt_nonneg _
            calc
              _ ≤ Real.sqrt (PeriodicBox.boxVol (unitLengths 1)) *
                    (C * PeriodicBox.sobolevWeight (unitLengths 1) s (k + δ)) := by gcongr
              _ = _ := by ring
          calc
            PeriodicBox.normWeight (unitLengths 1) s k * ‖u.coeff (k + δ)‖
                ≤ (C * PeriodicBox.normWeight (unitLengths 1) s (k + δ)) * ‖u.coeff (k + δ)‖ := by
                  gcongr
            _ = _ := by ring⟩
      map_add' := fun u v ↦ by ext k; simp
      map_smul' := fun c u ↦ by ext k; simp }
  lm.mkContinuous
    ((2 : ℝ) ^ (s / 2) * PeriodicBox.sobolevWeight (unitLengths 1) s δ) fun u ↦ by
      let C : ℝ := (2 : ℝ) ^ (s / 2) * PeriodicBox.sobolevWeight (unitLengths 1) s δ
      have hC : 0 ≤ C := mul_nonneg (by positivity) (PeriodicBox.sobolevWeight_nonneg _ _ _)
      have hsq : ‖lm u‖ ^ 2 ≤ (C * ‖u‖) ^ 2 := by
        rw [mul_pow]
        have htarget : HasSum (fun k : Fin 1 → ℤ ↦
            C ^ 2 * (PeriodicBox.boxVol (unitLengths 1) *
              (1 + PeriodicBox.freqSq (unitLengths 1) (k + δ)) ^ s *
              ‖u.coeff (k + δ)‖ ^ 2)) (C ^ 2 * ‖u‖ ^ 2) :=
          ((Equiv.addRight δ).hasSum_iff.2 (PeriodicBox.hasSum_norm_sq u)).mul_left (C ^ 2)
        refine hasSum_le (fun k ↦ ?_) (PeriodicBox.hasSum_norm_sq _) htarget
        rw [← PeriodicBox.normWeight_sq, ← PeriodicBox.normWeight_sq, ← mul_pow,
          ← mul_assoc, ← mul_pow, ← mul_pow]
        simp only [lm, LinearMap.coe_mk, AddHom.coe_mk]
        have hnw_nn : 0 ≤ PeriodicBox.normWeight (unitLengths 1) s k :=
          PeriodicBox.normWeight_nonneg _ _ _
        refine pow_le_pow_left₀ (mul_nonneg hnw_nn (norm_nonneg (u.coeff (k + δ)))) ?_ 2
        have hp := PeriodicBox.sobolevWeight_add_le (unitLengths 1) hs (k + δ) (-δ)
        simp only [add_neg_cancel_right, PeriodicBox.sobolevWeight_neg_right] at hp
        rw [PeriodicBox.normWeight_def, PeriodicBox.normWeight_def]
        have hsqrt_nn : 0 ≤ Real.sqrt (PeriodicBox.boxVol (unitLengths 1)) :=
          Real.sqrt_nonneg _
        calc
          Real.sqrt (PeriodicBox.boxVol (unitLengths 1)) *
              PeriodicBox.sobolevWeight (unitLengths 1) s k * ‖u.coeff (k + δ)‖
              ≤ Real.sqrt (PeriodicBox.boxVol (unitLengths 1)) *
                  (2 ^ (s / 2) * PeriodicBox.sobolevWeight (unitLengths 1) s (k + δ) *
                    PeriodicBox.sobolevWeight (unitLengths 1) s δ) * ‖u.coeff (k + δ)‖ := by
                gcongr
          _ = C * (Real.sqrt (PeriodicBox.boxVol (unitLengths 1)) *
                PeriodicBox.sobolevWeight (unitLengths 1) s (k + δ)) * ‖u.coeff (k + δ)‖ := by
                dsimp [C]; ring
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg u)) two_ne_zero).1 hsq

lemma norm_fourierShiftOp_le (s : ℝ) (hs : 0 ≤ s) (δ : Fin 1 → ℤ) :
    ‖fourierShiftOp s hs δ‖ ≤
      (2 : ℝ) ^ (s / 2) * PeriodicBox.sobolevWeight (unitLengths 1) s δ := by
  unfold fourierShiftOp
  exact LinearMap.mkContinuous_norm_le _
    (mul_nonneg (by positivity) (PeriodicBox.sobolevWeight_nonneg _ _ _)) _

@[simp]
lemma fourierShiftOp_coeff (s : ℝ) (hs : 0 ≤ s) (δ : Fin 1 → ℤ) (u : TorusSobolev 1 s)
    (k : Fin 1 → ℤ) :
    (fourierShiftOp s hs δ u).coeff k = u.coeff (k + δ) := rfl

/-- Multiplication operator `u ↦ cos(2π x) · u` on `TorusSobolev 1 s` (`s ≥ 0`). -/
def cosMultOp (s : ℝ) (hs : 0 ≤ s) : TorusSobolev 1 s →L[ℂ] TorusSobolev 1 s :=
  (1 / 2 : ℂ) • (fourierShiftOp s hs (-e1Mode) + fourierShiftOp s hs e1Mode)

@[simp]
lemma cosMultOp_coeff {s : ℝ} (hs : 0 ≤ s) (u : TorusSobolev 1 s) (k : Fin 1 → ℤ) :
    (cosMultOp s hs u).coeff k = (1 / 2 : ℂ) * (u.coeff (k - e1Mode) + u.coeff (k + e1Mode)) := by
  simp [cosMultOp, sub_eq_add_neg]; ring

lemma sobolevEmbed_cosMultOp {s s' : ℝ} (hs' : 0 ≤ s') (h : s' ≤ s) (u : TorusSobolev 1 s) :
    sobolevEmbed 1 h (cosMultOp s (hs'.trans h) u) = cosMultOp s' hs' (sobolevEmbed 1 h u) := by
  ext k; simp

lemma norm_cosMultOp_zero_le : ‖(cosMultOp 0 le_rfl).restrictScalars ℝ‖ ≤ 1 := by
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  intro u
  rw [one_mul]
  change ‖cosMultOp 0 le_rfl u‖ ≤ ‖u‖
  have h1 : ‖fourierShiftOp 0 le_rfl (-e1Mode) u‖ ≤ ‖u‖ := by
    have hb := (fourierShiftOp 0 le_rfl (-e1Mode)).le_opNorm u
    have hnorm := norm_fourierShiftOp_le 0 le_rfl (-e1Mode)
    simp only [zero_div, Real.rpow_zero, PeriodicBox.sobolevWeight_zero_left, mul_one] at hnorm
    exact hb.trans (mul_le_of_le_one_left (norm_nonneg u) hnorm)
  have h2 : ‖fourierShiftOp 0 le_rfl e1Mode u‖ ≤ ‖u‖ := by
    have hb := (fourierShiftOp 0 le_rfl e1Mode).le_opNorm u
    have hnorm := norm_fourierShiftOp_le 0 le_rfl e1Mode
    simp only [zero_div, Real.rpow_zero, PeriodicBox.sobolevWeight_zero_left, mul_one] at hnorm
    exact hb.trans (mul_le_of_le_one_left (norm_nonneg u) hnorm)
  calc
    ‖cosMultOp 0 le_rfl u‖
        = ‖(1 / 2 : ℂ)‖ * ‖fourierShiftOp 0 le_rfl (-e1Mode) u +
            fourierShiftOp 0 le_rfl e1Mode u‖ := by
          rw [cosMultOp, smul_apply, add_apply, norm_smul]
    _ ≤ (1 / 2 : ℝ) * (‖u‖ + ‖u‖) := by
          rw [show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
          gcongr
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
    _ = ‖u‖ := by ring

/-- Exact potential flow `Φ_cos(t) = exp(t M_{cos(2πx)})` for `∂_t u = cos(2π x) u` on
`TorusSobolev 1 s` (`s ≥ 0`). -/
def cosMultFlow (s : ℝ) (hs : 0 ≤ s) (t : ℝ) : TorusSobolev 1 s →L[ℝ] TorusSobolev 1 s :=
  NormedSpace.exp (t • (cosMultOp s hs).restrictScalars ℝ)

lemma sobolevEmbed_cosMultFlow {s : ℝ} (hs : 0 ≤ s) (t : ℝ) (u : TorusSobolev 1 s) :
    sobolevEmbed 1 hs (cosMultFlow s hs t u) =
      cosMultFlow 0 le_rfl t (sobolevEmbed 1 hs u) := by
  let L : TorusSobolev 1 s →L[ℝ] TorusSobolev 1 0 := (sobolevEmbed 1 hs).restrictScalars ℝ
  let Bs : TorusSobolev 1 s →L[ℝ] TorusSobolev 1 s := (cosMultOp s hs).restrictScalars ℝ
  let B0 : TorusSobolev 1 0 →L[ℝ] TorusSobolev 1 0 := (cosMultOp 0 le_rfl).restrictScalars ℝ
  have hcomm : ∀ (k : ℕ) (w : TorusSobolev 1 s),
      L (((t • Bs) ^ k) w) = ((t • B0) ^ k) (L w) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
        smul_apply, smul_apply, map_smul,
        show L (Bs (((t • Bs) ^ k) w)) = B0 (L (((t • Bs) ^ k) w)) from
          sobolevEmbed_cosMultOp le_rfl hs _,
        ih w]
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Bs)).mapL
    (ContinuousLinearMap.apply ℝ _ u)).mapL L
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B0)).mapL
    (ContinuousLinearMap.apply ℝ _ (L u))
  simp only [ContinuousLinearMap.apply_apply] at h1 h2
  have heq : (fun k : ℕ ↦ L (((k.factorial : ℝ)⁻¹ • (t • Bs) ^ k) u)) =
      fun k : ℕ ↦ ((k.factorial : ℝ)⁻¹ • (t • B0) ^ k) (L u) := by
    ext1 k
    rw [smul_apply, smul_apply, map_smul, hcomm k u]
  rw [heq] at h1
  exact h1.unique h2

lemma cosMultFlow_exactGrowth {s : ℝ} (hs : 0 ≤ s) (T : ℝ) :
    HasExactGrowth s (fun t u ↦ cosMultFlow s hs t u) T
      ‖(cosMultOp s hs).restrictScalars ℝ‖ := by
  intro t _ u
  have hnorm : ‖cosMultFlow s hs t‖ ≤
      Real.exp (‖(cosMultOp s hs).restrictScalars ℝ‖ * |t|) := by
    simpa only [cosMultFlow, Real.norm_eq_abs] using
      TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le
        ((cosMultOp s hs).restrictScalars ℝ) t
  exact (cosMultFlow s hs t).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

lemma cosMultFlow_l2Lipschitz {s : ℝ} (hs : 0 ≤ s) (T : ℝ) :
    HasL2LipschitzStability hs (fun t u ↦ cosMultFlow s hs t u) T 1 := by
  intro t _ u v
  rw [toL2Embed_apply, toL2Embed_apply, ← map_sub, norm_toL2Iso, ← map_sub, ← map_sub,
    sobolevEmbed_cosMultFlow, ← map_sub]
  have hnorm : ‖cosMultFlow 0 le_rfl t‖ ≤
      Real.exp (‖(cosMultOp 0 le_rfl).restrictScalars ℝ‖ * |t|) := by
    simpa only [cosMultFlow, Real.norm_eq_abs] using
      TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le
        ((cosMultOp 0 le_rfl).restrictScalars ℝ) t
  have hle : ‖cosMultFlow 0 le_rfl t‖ ≤ Real.exp (1 * |t|) :=
    hnorm.trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right norm_cosMultOp_zero_le (abs_nonneg _)))
  calc
    ‖cosMultFlow 0 le_rfl t (sobolevEmbed 1 hs (u - v))‖
        ≤ ‖cosMultFlow 0 le_rfl t‖ * ‖sobolevEmbed 1 hs (u - v)‖ :=
          (cosMultFlow 0 le_rfl t).le_opNorm _
    _ ≤ Real.exp (1 * |t|) * ‖toL2Embed hs (u - v)‖ := by
          rw [← norm_toL2Embed_eq]
          gcongr

/-- Explicit forward Euler primitive `Φhat_cos(t) u = u + t • M_{cos(2π x)} u` for `cosMultFlow`. -/
def cosMultEuler (s : ℝ) (hs : 0 ≤ s) (t : ℝ) (u : TorusSobolev 1 s) : TorusSobolev 1 s :=
  u + t • cosMultOp s hs u

lemma cosMultEuler_S2 {s : ℝ} (hs : 0 ≤ s) (T : ℝ) :
    HasSobolevLipschitzStability s (cosMultEuler s hs) T
      ‖(cosMultOp s hs).restrictScalars ℝ‖ := by
  intro t _ u v
  simp only [cosMultEuler]
  have hsub : (u + t • cosMultOp s hs u) - (v + t • cosMultOp s hs v) =
      (u - v) + t • (cosMultOp s hs).restrictScalars ℝ (u - v) := by
    change (u + t • cosMultOp s hs u) - (v + t • cosMultOp s hs v) =
      (u - v) + t • cosMultOp s hs (u - v)
    rw [map_sub, smul_sub]
    abel
  rw [hsub]
  have h1 : ‖t • (cosMultOp s hs).restrictScalars ℝ (u - v)‖ ≤
      |t| * ‖(cosMultOp s hs).restrictScalars ℝ‖ * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((cosMultOp s hs).restrictScalars ℝ |>.le_opNorm _) (abs_nonneg _)
  calc
    ‖(u - v) + t • (cosMultOp s hs).restrictScalars ℝ (u - v)‖
        ≤ ‖u - v‖ + ‖t • (cosMultOp s hs).restrictScalars ℝ (u - v)‖ := norm_add_le _ _
    _ ≤ (‖(cosMultOp s hs).restrictScalars ℝ‖ * |t| + 1) * ‖u - v‖ := by linarith
    _ ≤ Real.exp (‖(cosMultOp s hs).restrictScalars ℝ‖ * |t|) * ‖u - v‖ := by
          gcongr; exact Real.add_one_le_exp _

lemma cosMultEuler_S1 {s : ℝ} (hs : 0 ≤ s) (T : ℝ) :
    HasPrimitiveAccuracy hs (fun t u ↦ cosMultFlow s hs t u)
      (cosMultEuler s hs) (Real.exp T / 2) 1 T := by
  intro h hh v
  have hh0 : 0 ≤ h := hh.1
  have hhT : h ≤ T := hh.2
  let B0 : TorusSobolev 1 0 →L[ℝ] TorusSobolev 1 0 := (cosMultOp 0 le_rfl).restrictScalars ℝ
  let w0 : TorusSobolev 1 0 := sobolevEmbed 1 hs v
  have hrem_eq :
      sobolevEmbed 1 hs (cosMultEuler s hs h v) - sobolevEmbed 1 hs (cosMultFlow s hs h v) =
        -(NormedSpace.exp (h • B0) w0 - w0 - h • B0 w0) := by
    have hsm : sobolevEmbed 1 hs (h • cosMultOp s hs v) =
        h • sobolevEmbed 1 hs (cosMultOp s hs v) :=
      ((sobolevEmbed 1 hs).restrictScalars ℝ).map_smul h (cosMultOp s hs v)
    have heul : sobolevEmbed 1 hs (cosMultEuler s hs h v) = w0 + h • B0 w0 := by
      rw [cosMultEuler, map_add, hsm, sobolevEmbed_cosMultOp le_rfl hs]
      rfl
    rw [heul, sobolevEmbed_cosMultFlow, show cosMultFlow 0 le_rfl h w0 =
      NormedSpace.exp (h • B0) w0 from rfl]
    abel
  have hint1 := ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral B0 h w0
  have hint2 :
      NormedSpace.exp (h • B0) w0 - w0 - h • B0 w0 =
        ∫ u in (0 : ℝ)..h, (NormedSpace.exp (u • B0) (B0 w0) - B0 w0) := by
    rw [sub_eq_add_neg, hint1, intervalIntegral.integral_sub
      (((differentiable_exp_smul_const ℝ B0).continuous.clm_apply
        continuous_const).intervalIntegrable 0 h)
      (continuous_const.intervalIntegrable 0 h)]
    simp [intervalIntegral.integral_const, ← sub_eq_add_neg]
  have hbd_u : ∀ u ∈ Set.Icc (0 : ℝ) h,
      ‖NormedSpace.exp (u • B0) (B0 w0) - B0 w0‖ ≤ u * Real.exp T * ‖w0‖ := by
    intro u hu
    rw [ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral B0 u (B0 w0)]
    have hconst : ∀ r ∈ Set.Ioc (0 : ℝ) u,
        ‖NormedSpace.exp (r • B0) (B0 (B0 w0))‖ ≤ Real.exp T * ‖w0‖ := by
      intro r hr
      have hnorm : ‖NormedSpace.exp (r • B0)‖ ≤ Real.exp T := by
        have h1 : ‖NormedSpace.exp (r • B0)‖ ≤ Real.exp (‖B0‖ * |r|) := by
          simpa only [Real.norm_eq_abs] using
            TauCeti.norm_exp_smul_le ContinuousLinearMap.norm_id_le B0 r
        refine h1.trans (Real.exp_le_exp.2 ?_)
        rw [abs_of_nonneg hr.1.le]
        calc
          ‖B0‖ * r ≤ 1 * r := mul_le_mul_of_nonneg_right norm_cosMultOp_zero_le hr.1.le
          _ = r := one_mul r
          _ ≤ T := hr.2.trans (hu.2.trans hhT)
      have hB1 : ‖B0 w0‖ ≤ ‖w0‖ :=
        (B0.le_opNorm w0).trans (mul_le_of_le_one_left (norm_nonneg w0) norm_cosMultOp_zero_le)
      have hB2 : ‖B0 (B0 w0)‖ ≤ ‖w0‖ :=
        ((B0.le_opNorm (B0 w0)).trans
          (mul_le_of_le_one_left (norm_nonneg _) norm_cosMultOp_zero_le)).trans hB1
      calc
        ‖NormedSpace.exp (r • B0) (B0 (B0 w0))‖
            ≤ ‖NormedSpace.exp (r • B0)‖ * ‖B0 (B0 w0)‖ :=
              (NormedSpace.exp (r • B0)).le_opNorm _
        _ ≤ Real.exp T * ‖w0‖ := by gcongr
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const
      fun r hr ↦ hconst r (by rwa [Set.uIoc_of_le hu.1] at hr)
    rw [sub_zero, abs_of_nonneg hu.1] at hnorm_int
    calc
      ‖∫ r in (0 : ℝ)..u, NormedSpace.exp (r • B0) (B0 (B0 w0))‖
          ≤ Real.exp T * ‖w0‖ * u := hnorm_int
      _ = u * Real.exp T * ‖w0‖ := by ring
  have houter :
      ‖∫ u in (0 : ℝ)..h, (NormedSpace.exp (u • B0) (B0 w0) - B0 w0)‖ ≤
        (Real.exp T / 2) * h ^ ((1 : ℝ) + 1) * ‖w0‖ := by
    have hint_le :
        ‖∫ u in (0 : ℝ)..h, (NormedSpace.exp (u • B0) (B0 w0) - B0 w0)‖ ≤
          ∫ u in (0 : ℝ)..h, u * (Real.exp T * ‖w0‖) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hh0
        (Eventually.of_forall fun u hu ↦ ?_)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 h)
      simpa [mul_assoc] using hbd_u u (Set.Ioc_subset_Icc_self hu)
    have hlin_int :
        ∫ u in (0 : ℝ)..h, u * (Real.exp T * ‖w0‖) = (Real.exp T / 2) * h ^ 2 * ‖w0‖ := by
      rw [intervalIntegral.integral_mul_const]
      simp only [integral_id, zero_pow two_ne_zero, sub_zero]
      ring
    rw [hlin_int] at hint_le
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hint_le
  rw [toL2Embed_apply, toL2Embed_apply, ← map_sub, norm_toL2Iso, hrem_eq, norm_neg, hint2]
  have hw0_le : ‖w0‖ ≤ ‖v‖ := norm_sobolevEmbed_le hs v
  exact houter.trans (mul_le_mul_of_nonneg_left hw0_le (by positivity))

/-- Non-commutativity witness on `TorusSobolev 1 s`: the advection flow `advectFlow` and
cosine-potential flow `cosMultFlow` do not commute at `(1 / 4, 1 / 10)` on the constant mode
`u₀ = 1`. -/
theorem advect_cosMult_noncommuting {s : ℝ} (hs : 0 ≤ s) :
    advectFlow s (1 / 4) (cosMultFlow s hs (1 / 10) (PeriodicBox.single (unitLengths 1) s 0 1)) ≠
      cosMultFlow s hs (1 / 10)
        (advectFlow s (1 / 4) (PeriodicBox.single (unitLengths 1) s 0 1)) := by
  intro heq
  let u₀ : TorusSobolev 1 s := PeriodicBox.single (unitLengths 1) s 0 1
  have hu₀_embed : ‖sobolevEmbed 1 hs u₀‖ = 1 := by
    rw [show sobolevEmbed 1 hs u₀ = PeriodicBox.single (unitLengths 1) 0 0 1 by
      ext k; simp [u₀], PeriodicBox.norm_single, normWeight_unitLengths_zero, norm_one, mul_one]
  have hadv_u₀ : advectFlow s (1 / 4) u₀ = u₀ := by
    ext k
    simp only [advectFlow_coeff, u₀, PeriodicBox.single_coeff]
    split_ifs with hk
    · subst hk; simp
    · simp
  have hS1_10 : ∀ w : TorusSobolev 1 s,
      ‖sobolevEmbed 1 hs (cosMultEuler s hs (1 / 10) w) -
          sobolevEmbed 1 hs (cosMultFlow s hs (1 / 10) w)‖ ≤
        Real.exp (1 / 10) / 2 * (1 / 10 : ℝ) ^ ((1 : ℝ) + 1) * ‖sobolevEmbed 1 hs w‖ := by
    intro w
    have hs1 := cosMultEuler_S1 (s := 0) le_rfl (1 / 10)
      (1 / 10) ⟨by norm_num, le_rfl⟩ (sobolevEmbed 1 hs w)
    rw [toL2Embed_apply, toL2Embed_apply, ← map_sub, norm_toL2Iso] at hs1
    simpa [sobolevEmbed_refl, sobolevEmbed_cosMultOp le_rfl hs,
      sobolevEmbed_cosMultFlow hs, cosMultEuler] using hs1
  have h1 := hS1_10 u₀
  have h2 := hS1_10 (advectFlow s (1 / 4) u₀)
  rw [hu₀_embed, mul_one] at h1
  rw [hadv_u₀, hu₀_embed, mul_one] at h2
  have hexp_lt : Real.exp (1 / 10 : ℝ) < 3 := by
    have := Real.exp_one_lt_d9
    calc
      Real.exp (1 / 10 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.2 (by norm_num)
      _ < 3 := by linarith
  have hrem_bd : ∀ w : TorusSobolev 1 s,
      ‖sobolevEmbed 1 hs w‖ = 1 →
        ‖sobolevEmbed 1 hs (cosMultEuler s hs (1 / 10) w) -
            sobolevEmbed 1 hs (cosMultFlow s hs (1 / 10) w)‖ ≤ 3 / 200 := by
    intro w hw
    have h0 := hS1_10 w
    rw [hw, mul_one, show (1 / 10 : ℝ) ^ ((1 : ℝ) + 1) = 1 / 100 by norm_num] at h0
    exact h0.trans (by nlinarith)
  have hb1 := hrem_bd u₀ hu₀_embed
  have hb2 := hrem_bd (advectFlow s (1 / 4) u₀) (by rw [hadv_u₀, hu₀_embed])
  have heq0 :
      sobolevEmbed 1 hs (advectFlow s (1 / 4) (cosMultFlow s hs (1 / 10) u₀)) =
        sobolevEmbed 1 hs (cosMultFlow s hs (1 / 10) (advectFlow s (1 / 4) u₀)) :=
    congrArg (sobolevEmbed 1 hs) heq
  have hdiff_euler :
      ‖sobolevEmbed 1 hs (advectFlow s (1 / 4) (cosMultEuler s hs (1 / 10) u₀)) -
          sobolevEmbed 1 hs (cosMultEuler s hs (1 / 10) (advectFlow s (1 / 4) u₀))‖ ≤ 3 / 100 := by
    have heq0' :
        advectFlow 0 (1 / 4) (sobolevEmbed 1 hs (cosMultFlow s hs (1 / 10) u₀)) =
          sobolevEmbed 1 hs (cosMultFlow s hs (1 / 10) (advectFlow s (1 / 4) u₀)) := by
      rw [← sobolevEmbed_advectFlow hs, heq0]
    have hsplit :
        sobolevEmbed 1 hs (advectFlow s (1 / 4) (cosMultEuler s hs (1 / 10) u₀)) -
            sobolevEmbed 1 hs (cosMultEuler s hs (1 / 10) (advectFlow s (1 / 4) u₀)) =
          advectFlow 0 (1 / 4)
              (sobolevEmbed 1 hs (cosMultEuler s hs (1 / 10) u₀) -
                sobolevEmbed 1 hs (cosMultFlow s hs (1 / 10) u₀)) -
            (sobolevEmbed 1 hs (cosMultEuler s hs (1 / 10) (advectFlow s (1 / 4) u₀)) -
              sobolevEmbed 1 hs (cosMultFlow s hs (1 / 10) (advectFlow s (1 / 4) u₀))) := by
      rw [sobolevEmbed_advectFlow, map_sub, heq0']
      abel
    rw [hsplit]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_advectFlow]
    linarith
  have hmode_le :
      ‖((sobolevEmbed 1 hs (advectFlow s (1 / 4) (cosMultEuler s hs (1 / 10) u₀)) -
          sobolevEmbed 1 hs (cosMultEuler s hs (1 / 10) (advectFlow s (1 / 4) u₀))).coeff
            e1Mode)‖ ≤ 3 / 100 := by
    have hc := PeriodicBox.norm_coeff_le
      (sobolevEmbed 1 hs (advectFlow s (1 / 4) (cosMultEuler s hs (1 / 10) u₀)) -
        sobolevEmbed 1 hs (cosMultEuler s hs (1 / 10) (advectFlow s (1 / 4) u₀))) e1Mode
    rw [normWeight_unitLengths_zero, one_mul] at hc
    exact hc.trans hdiff_euler
  have hmode_val :
      ((sobolevEmbed 1 hs (advectFlow s (1 / 4) (cosMultEuler s hs (1 / 10) u₀)) -
          sobolevEmbed 1 hs (cosMultEuler s hs (1 / 10) (advectFlow s (1 / 4) u₀))).coeff
            e1Mode) =
        (((-Complex.I - 1) / 20 : ℂ)) := by
    rw [hadv_u₀, PeriodicBox.sub_coeff, sobolevEmbed_coeff, sobolevEmbed_coeff, advectFlow_coeff]
    simp only [cosMultEuler, PeriodicBox.add_coeff, PeriodicBox.real_smul_coeff,
      cosMultOp_coeff, u₀, PeriodicBox.single_coeff]
    have he1_sub : e1Mode - e1Mode = 0 := sub_self e1Mode
    have he1_add : e1Mode + e1Mode ≠ 0 := fun h ↦ by
      have := congrFun h 0
      simp [e1Mode] at this
    have he1_ne : e1Mode ≠ 0 := fun h ↦ by
      have := congrFun h 0
      simp [e1Mode] at this
    simp only [he1_ne, he1_sub, he1_add, ↓reduceIte]
    have hexp_val :
        Complex.exp (((-(2 * Real.pi * ((e1Mode 0 : ℤ) : ℝ) * (1 / 4)) : ℝ) : ℂ) * Complex.I) =
          -Complex.I := by
      have harg : ((-(2 * Real.pi * ((e1Mode 0 : ℤ) : ℝ) * (1 / 4)) : ℝ) : ℂ) * Complex.I =
          (-Real.pi / 2 : ℂ) * Complex.I := by
        simp only [e1Mode, Int.cast_one, mul_one]; push_cast; ring
      rw [harg, Complex.exp_neg_pi_div_two_mul_I]
    rw [hexp_val]
    push_cast
    ring
  rw [hmode_val] at hmode_le
  have hlow : (1 / 20 : ℝ) ≤ ‖((-Complex.I - 1) / 20 : ℂ)‖ := by
    have hre := Complex.abs_re_le_norm ((-Complex.I - 1) / 20 : ℂ)
    have hre_val : ((-Complex.I - 1) / 20 : ℂ).re = -1 / 20 := by norm_num
    have hre_abs : (1 / 20 : ℝ) ≤ |((-Complex.I - 1) / 20 : ℂ).re| := by
      rw [hre_val]; norm_num
    exact hre_abs.trans hre
  linarith

/-- Concrete instantiation of `thm_error_decomp_appendix` on `TorusSobolev 1 1` for the
non-commuting advection–potential dictionary `(advectFlow 1, cosMultFlow 1)` and approximate
primitives `(advectFlow 1, cosMultEuler 1)`. -/
theorem concrete_advect_cosMult_error_decomp {Kmax : ℕ} (θ : SplitStrategy 2 Kmax)
    (u_ref : TorusL2 1) (u₀ : TorusSobolev 1 1) {T : ℝ} (htot : θ.totalTime ≤ T) :
    let Φ : Fin 2 → Unit → ℝ → TorusSobolev 1 1 → TorusSobolev 1 1 :=
      ![fun _ t u ↦ advectFlow 1 t u, fun _ t u ↦ cosMultFlow 1 zero_le_one t u]
    let Φhat : Fin 2 → Unit → ℝ → TorusSobolev 1 1 → TorusSobolev 1 1 :=
      ![fun _ t u ↦ advectFlow 1 t u, fun _ ↦ cosMultEuler 1 zero_le_one]
    let ωbar : ℝ := max (1 : ℝ) ‖(cosMultOp 1 zero_le_one).restrictScalars ℝ‖
    surrogateLoss u_ref (toL2Embed zero_le_one (evalHycop Φhat () θ u₀)) ≤
      surrogateLoss u_ref (toL2Embed zero_le_one (evalHycop Φ () θ u₀)) +
        ‖toL2Embed zero_le_one (evalHycop Φ () θ u₀) -
          toL2Embed zero_le_one (evalHycop Φhat () θ u₀)‖ ∧
    ‖toL2Embed zero_le_one (evalHycop Φ () θ u₀) -
        toL2Embed zero_le_one (evalHycop Φhat () θ u₀)‖ ≤
      (Real.exp T / 2) * Real.exp (ωbar * T) *
        (∑ r : Fin θ.len, (θ.taus r) ^ (2 : ℝ)) * ‖u₀‖ := by
  intro Φ Φhat ωbar
  have hωbar_nn : 0 ≤ ωbar := le_trans zero_le_one (le_max_left _ _)
  have hres := thm_error_decomp_appendix (hs := zero_le_one) Φ Φhat () θ u_ref u₀
    (δ := ![0, Real.exp T / 2]) (T := T) (ω := ωbar)
    (ωtilde := ‖(cosMultOp 1 zero_le_one).restrictScalars ℝ‖) (q := 1) (C_sol := Real.exp T / 2)
    hωbar_nn
    (fun i ↦ by fin_cases i <;> [exact div_nonneg (Real.exp_pos T).le (by norm_num); exact le_rfl])
    (by positivity)
    (fun i ↦ by
      fin_cases i
      · intro h _ v; simp [Φ, Φhat]
      · exact cosMultEuler_S1 zero_le_one T)
    (fun i ↦ by
      fin_cases i
      · intro t _ u v
        dsimp only [Φhat, Matrix.cons_val_zero]
        calc
          ‖advectFlow 1 t u - advectFlow 1 t v‖ = ‖u - v‖ := by
            rw [← map_sub, norm_advectFlow]
          _ ≤ Real.exp (‖(cosMultOp 1 zero_le_one).restrictScalars ℝ‖ * |t|) * ‖u - v‖ :=
            le_mul_of_one_le_left (norm_nonneg _)
              (Real.one_le_exp_iff.2 (mul_nonneg (norm_nonneg _) (abs_nonneg _)))
      · exact cosMultEuler_S2 zero_le_one T)
    (fun i ↦ by
      fin_cases i
      · intro t _ u
        dsimp only [Φ, Matrix.cons_val_zero]
        simpa [norm_advectFlow] using
          le_mul_of_one_le_left (norm_nonneg u)
            (Real.one_le_exp_iff.2 (mul_nonneg hωbar_nn (abs_nonneg t)))
      · intro t ht u
        dsimp only [Φ, Matrix.cons_val_one, Matrix.head_cons]
        refine (cosMultFlow_exactGrowth zero_le_one T t ht u).trans ?_
        have hle : ‖(cosMultOp 1 zero_le_one).restrictScalars ℝ‖ ≤ ωbar := le_max_right _ _
        gcongr)
    (fun i ↦ by
      fin_cases i
      · intro t ht u v
        dsimp only [Φ, Matrix.cons_val_zero]
        have h1 := advectFlow_l2Lipschitz zero_le_one T t ht u v
        rw [zero_mul, Real.exp_zero, one_mul] at h1
        exact h1.trans (le_mul_of_one_le_left (norm_nonneg _)
          (Real.one_le_exp_iff.2 (mul_nonneg hωbar_nn (abs_nonneg t))))
      · intro t ht u v
        dsimp only [Φ, Matrix.cons_val_one, Matrix.head_cons]
        refine (cosMultFlow_l2Lipschitz zero_le_one T t ht u v).trans ?_
        have hle : (1 : ℝ) ≤ ωbar := le_max_left _ _
        gcongr)
    htot
  rw [max_eq_left (le_max_right (1 : ℝ) ‖(cosMultOp 1 zero_le_one).restrictScalars ℝ‖),
    show (1 : ℝ) + 1 = (2 : ℝ) by norm_num] at hres
  exact hres

end ConcreteNonCommutingPDE

end Papers.arxiv_2605_00820
end
