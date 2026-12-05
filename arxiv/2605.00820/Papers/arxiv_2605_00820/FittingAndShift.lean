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
public import Papers.arxiv_2605_00820.ErrorDecomp
public import Papers.arxiv_2605_00820.Policy
public import Papers.arxiv_2605_00820.Splitting
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Compositional Fitting Universality and Covariate Shift Generalization (`arXiv:2605.00820v1`)

Formalizes Theorems `thm:fitting` (`main.tex:818–821`, `2181–2202`), Lemma `lem:lipschitz_loss`
(`main.tex:2243–2269`), and Theorem `thm:shift_generalization` (`main.tex:2283–2300`) of
Zhao–Panda–Lin–Valseth–Oyen–Dawson, *HyCOP: Hybrid Composition Operators for Interpretable
Learning of PDEs* (`arXiv:2605.00820v1`).

## Main declarations

- `iteratedLieTrotterStrategy`, `emptySplitStrategy`: concrete splitting strategies encoding
  `N`-fold Lie–Trotter schedules and the zero-step schedule into `SplitStrategy`.
- `lieTrotter_global_error_bound`, `lieTrotter_subsolver_error_bound`: uniform `O(t / N)`
  splitting and `O((t / N)^q)` sub-solver error bounds on `iteratedLieTrotterProg`.
- `thm_fitting` and `thm_fitting_of_continuous_epsOptimal`: compositional universal approximation
  via depth-2 `Real.sigmoid`-activated `NeuralNetwork.ANN` policies (`thm:fitting`).
- `lem_lipschitzOn_loss`, `lem_lipschitz_loss`: Lipschitz continuity of the `L²` surrogate loss
  (`lem:lipschitz_loss`).
- `wassersteinEDist_one_ne_top_of_compact`: finiteness of `W₁` for distributions supported a.e.
  on a compact set.
- `thm_shift_generalization` and `thm_shift_generalization_compactSpace`: Kantorovich–Rubinstein
  covariate-shift generalization bound `|J_{ρ'}(θ) - J_ρ(θ)| ≤ (L_S + L_H) W₁(ρ, ρ')`
  (`thm:shift_generalization`).

## Source correspondence

- `main.tex`: `thm:fitting` (`818–821`, `2181–2202`),
  `ass:lipschitz_inputs` (`2226–2235`), `lem:lipschitz_loss` (`2243–2269`),
  `thm:shift_generalization` (`2283–2300`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_00820

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal

/-! ### 1. Compositional Fitting Universality (`thm:fitting`) -/

section CompositionalFitting

/-- Empty zero-step splitting strategy (`len = 0`) inside `SplitStrategy n Kmax`. -/
def emptySplitStrategy (n Kmax : ℕ) : SplitStrategy n Kmax where
  len := 0
  len_le := Nat.zero_le Kmax
  opSeq := Fin.elim0
  taus := Fin.elim0
  taus_pos r := r.elim0

@[simp]
lemma evalHycop_emptySplitStrategy {P X : Type*} {n Kmax : ℕ}
    (Φ : Fin n → P → ℝ → X → X) (μ : P) (u : X) :
    evalHycop Φ μ (emptySplitStrategy n Kmax) u = u :=
  rfl

lemma emptySplitStrategy_mem {n Kmax : ℕ} (τ_min τ_max : ℝ) :
    emptySplitStrategy n Kmax ∈ BoundedSplitStrategySet n Kmax τ_min τ_max :=
  fun r ↦ r.elim0

/-- Splitting strategy realizing the `N`-fold iterated Lie–Trotter schedule
`iteratedLieTrotterProg n N h` with maximum depth `Kmax = N * n`. -/
def iteratedLieTrotterStrategy (n N : ℕ) (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    SplitStrategy n (N * n) where
  len := N * n
  len_le := le_rfl
  opSeq r := ⟨r.1 % n, Nat.mod_lt r.1 hn⟩
  taus _ := h
  taus_pos _ := hh

private lemma getElem_iteratedLieTrotterProg {n : ℕ} (hn : 0 < n) (N : ℕ) (h : ℝ)
    {i : ℕ} (hi : i < (iteratedLieTrotterProg n N h).length) :
    (iteratedLieTrotterProg n N h)[i] = ⟨⟨i % n, Nat.mod_lt i hn⟩, h⟩ := by
  induction N generalizing i with
  | zero => simp at hi
  | succ N ih =>
    have hi_len : i < (N + 1) * n := by simpa using hi
    have hcons : iteratedLieTrotterProg n (N + 1) h =
        lieTrotterStepProg n h ++ iteratedLieTrotterProg n N h := by
      simp [iteratedLieTrotterProg_def, List.replicate_succ]
    simp_rw [hcons] at hi ⊢
    by_cases hin : i < n
    · have hlen_step : i < (lieTrotterStepProg n h).length := by simpa using hin
      rw [List.getElem_append_left hlen_step]
      simp only [lieTrotterStepProg_def, List.getElem_map, List.getElem_finRange]
      ext <;> simp [Nat.mod_eq_of_lt hin]
    · have hle_step : (lieTrotterStepProg n h).length ≤ i := by
        simpa using le_of_not_gt hin
      rw [List.getElem_append_right hle_step]
      have hsub_len : i - (lieTrotterStepProg n h).length <
          (iteratedLieTrotterProg n N h).length := by
        rw [length_lieTrotterStepProg, length_iteratedLieTrotterProg]
        rw [Nat.add_mul, one_mul] at hi_len
        omega
      rw [ih hsub_len, length_lieTrotterStepProg]
      have hmod : (i - n) % n = i % n := by
        have hle_n : n ≤ i := le_of_not_gt hin
        have heq : i - n + n = i := Nat.sub_add_cancel hle_n
        conv_rhs => rw [← heq, Nat.add_mod_right]
      ext <;> simp [hmod]

lemma toFlowSteps_iteratedLieTrotterStrategy (n N : ℕ) (hn : 0 < n) {h : ℝ} (hh : 0 < h) :
    (iteratedLieTrotterStrategy n N hn hh).toFlowSteps = iteratedLieTrotterProg n N h := by
  refine List.ext_getElem (by simp [iteratedLieTrotterStrategy]) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_iteratedLieTrotterProg hn N h hi₂]
  simp [SplitStrategy.toFlowSteps_def, iteratedLieTrotterStrategy]

lemma evalHycop_iteratedLieTrotterStrategy {P X : Type*} {n : ℕ} (N : ℕ) (hn : 0 < n)
    {h : ℝ} (hh : 0 < h) (Φ : Fin n → P → ℝ → X → X) (μ : P) (u : X) :
    evalHycop Φ μ (iteratedLieTrotterStrategy n N hn hh) u =
      composeFlow Φ μ (iteratedLieTrotterProg n N h) u := by
  rw [evalHycop_def, toFlowSteps_iteratedLieTrotterStrategy]

lemma iteratedLieTrotterStrategy_mem {n N : ℕ} (hn : 0 < n) {h τ_min τ_max : ℝ}
    (hh : 0 < h) (hmin : τ_min ≤ h) (hmax : h ≤ τ_max) :
    iteratedLieTrotterStrategy n N hn hh ∈ BoundedSplitStrategySet n (N * n) τ_min τ_max :=
  fun _ ↦ ⟨hmin, hmax⟩

private lemma composeFlow_unit_eq_fs {d n : ℕ} {P : Type*} {s : ℝ}
    (Φ : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s) (x : P)
    (prog : List (FlowStep n)) (v : TorusSobolev d s) :
    composeFlow (fun i (_ : Unit) t w ↦ Φ i x t w) () prog v = composeFlow Φ x prog v := by
  induction prog generalizing v with
  | nil => simp
  | cons st rest ih => simp only [composeFlow_cons]; exact ih _

/-- Explicit `O(t / N)` global splitting bound for the `N`-fold iterated Lie–Trotter
schedule derived internally from `F`, `IsSubflowOf`, and `lieTrotter_local_error_of_subflows`
(`thm:existence` / `thm:fitting`). -/
lemma lieTrotter_global_error_bound {P : Type*} {d n : ℕ} {s s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) (hs₀s : s₀ ≤ s)
    {T : ℝ} (hT : 0 ≤ T) (x : P) (u₀ : P → TorusSobolev d s)
    (F : Fin n → P → TorusSobolev d s → TorusL2 d)
    (Φ : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (Φ_full : P → ℝ → TorusSobolev d s → TorusSobolev d s)
    {ω K B M : ℝ} (hω : 0 ≤ ω) (hK : 0 ≤ K) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hfull : IsSubflowOf (hs₀.trans hs₀s) (fun u ↦ ∑ i : Fin n, F i x u) (Φ_full x) T)
    (hsub : ∀ i : Fin n, IsSubflowOf (hs₀.trans hs₀s) (F i x) (Φ i x) T)
    (hcocycle : ∀ {h' : ℝ} (m : ℕ), 0 ≤ h' → (m : ℝ) * h' ≤ T →
      Φ_full x (((m + 1 : ℕ) : ℝ) * h') = Φ_full x h' ∘ Φ_full x ((m : ℝ) * h'))
    (hFlip : ∀ i u w,
      ‖F i x u - F i x w‖ ≤ K * ‖sobolevEmbed d hs₀s u - sobolevEmbed d hs₀s w‖)
    (hmove_full : ∀ τ ∈ Set.Icc 0 T, ∀ v : TorusSobolev d s,
      ‖sobolevEmbed d hs₀s (Φ_full x τ v - v)‖ ≤ B * τ * ‖v‖)
    (hmove_sub : ∀ i, ∀ τ ∈ Set.Icc 0 T, ∀ w : TorusSobolev d s,
      ‖sobolevEmbed d hs₀s (Φ i x τ w - w)‖ ≤ B * τ * ‖w‖)
    (hR2_exact : ∀ i : Fin n, HasExactGrowth s (Φ i x) T ω)
    (hR2_lip : ∀ i : Fin n, HasL2LipschitzStability (hs₀.trans hs₀s) (Φ i x) T ω)
    (hreg : ∀ τ ∈ Set.Icc 0 T, ‖Φ_full x τ (u₀ x)‖ ≤ M)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {N : ℕ} (hN : 0 < N) :
    let hs := hs₀.trans hs₀s
    let C_loc : ℝ :=
      (n : ℝ) * K * B + (n : ℝ) ^ 2 * K * B * Real.exp ((n : ℝ) * ω * T)
    ‖toL2Embed hs (Φ_full x t (u₀ x)) -
        toL2Embed hs (composeFlow Φ x (iteratedLieTrotterProg n N (t / N)) (u₀ x))‖ ≤
      t * Real.exp ((n : ℝ) * ω * T) * C_loc * (t / N) * M := by
  let hs := hs₀.trans hs₀s
  let C_loc : ℝ :=
    (n : ℝ) * K * B + (n : ℝ) ^ 2 * K * B * Real.exp ((n : ℝ) * ω * T)
  have hC_nn : 0 ≤ C_loc := by positivity
  let h : ℝ := t / N
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hh0 : 0 ≤ h := div_nonneg ht0 hN_real.le
  have hhT : h ≤ T := (div_le_self ht0 (by exact_mod_cast hN)).trans htT
  have hNh : (N : ℝ) * h = t := mul_div_cancel₀ t hN_real.ne'
  rw [composeFlow_iteratedLieTrotterProg]
  have hstep_stab : ∀ a b : TorusSobolev d s,
      ‖toL2Embed hs (composeFlow Φ x (lieTrotterStepProg n h) a) -
        toL2Embed hs (composeFlow Φ x (lieTrotterStepProg n h) b)‖ ≤
        Real.exp (((n : ℝ) * ω) * h) * ‖toL2Embed hs a - toL2Embed hs b‖ := by
    intro a b
    have hdur : ∀ st ∈ lieTrotterStepProg n h, st.duration ∈ Set.Icc (-T) T := by
      intro st hst
      rw [lieTrotterStepProg_def, List.mem_map] at hst
      obtain ⟨_, _, rfl⟩ := hst
      exact ⟨by linarith, hhT⟩
    have hsum : ((lieTrotterStepProg n h).map fun st ↦ |st.duration|).sum = (n : ℝ) * h := by
      rw [lieTrotterStepProg_def, List.map_map]
      simp [Function.comp_def, abs_of_nonneg hh0]
    have hl := l2LipschitzStability_composeFlow hR2_lip (lieTrotterStepProg n h) hdur a b
    rw [hsum] at hl
    simpa [mul_assoc, mul_left_comm, mul_comm] using hl
  have hloc_h : ∀ v : TorusSobolev d s,
      ‖toL2Embed hs (Φ_full x h v) -
          toL2Embed hs (composeFlow Φ x (lieTrotterStepProg n h) v)‖ ≤
        C_loc * h ^ 2 * ‖v‖ := by
    intro v
    rw [← composeFlow_unit_eq_fs Φ x (lieTrotterStepProg n h) v]
    have hloc := lieTrotter_local_error_of_subflows hs₀ hs₀s hT (fun i u ↦ F i x u)
      (fun i τ w ↦ Φ i x τ w) (Φ_full x) hfull hsub hK hB hFlip hmove_full hmove_sub
      hR2_exact hh0 hhT v
    rwa [max_eq_left hω] at hloc
  have hfan := ladyWindermere_fan (p := 1) hs (Φ_full x)
    (composeFlow Φ x (lieTrotterStepProg n h))
    hh0 (mul_nonneg (Nat.cast_nonneg n) hω) hC_nn zero_le_one hM (u₀ x) (hfull (u₀ x)).1
    (fun m hm ↦ hcocycle m hh0 hm)
    hstep_stab
    (fun v ↦ by
      simpa only [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two] using hloc_h v)
    (hNh.le.trans htT)
    (fun m hm ↦ hreg ((m : ℝ) * h) ⟨mul_nonneg (Nat.cast_nonneg m) hh0,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm) hh0).trans (hNh.le.trans htT)⟩)
  rw [hNh, Real.rpow_one] at hfan
  refine hfan.trans ?_
  have hexp_le : Real.exp ((n : ℝ) * ω * t) ≤ Real.exp ((n : ℝ) * ω * T) := by
    apply Real.exp_le_exp.2; gcongr
  have hcm : 0 ≤ C_loc * h * M := by positivity
  calc
    t * Real.exp ((n : ℝ) * ω * t) * C_loc * h * M
        = (C_loc * h * M) * (t * Real.exp ((n : ℝ) * ω * t)) := by ring
    _ ≤ (C_loc * h * M) * (t * Real.exp ((n : ℝ) * ω * T)) := by gcongr
    _ = t * Real.exp ((n : ℝ) * ω * T) * C_loc * (t / N) * M := by dsimp [h]; ring

/-- Explicit `O((t / N)^q)` sub-solver error bound for `iteratedLieTrotterProg n N (t / N)`
derived from `error_decomp_steps_bound` (`thm:error_decomp_appendix` / `thm:fitting`). -/
lemma lieTrotter_subsolver_error_bound {P : Type*} {d n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (Φ Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s) (x : P)
    (u₀ : TorusSobolev d s) {T ω ωtilde q C_sol M : ℝ} (δ : Fin n → ℝ)
    (hω : 0 ≤ ω) (hq : 0 ≤ q) (hC_sol : ∀ i : Fin n, δ i ≤ C_sol) (hC_nn : 0 ≤ C_sol)
    (hS1 : ∀ i : Fin n, HasPrimitiveAccuracy hs (Φ i x) (Φhat i x) (δ i) q T)
    (hS2 : ∀ i : Fin n, HasSobolevLipschitzStability s (Φhat i x) T ωtilde)
    (hR2_exact : ∀ i : Fin n, HasExactGrowth s (Φ i x) T ω)
    (hR2_lip : ∀ i : Fin n, HasL2LipschitzStability hs (Φ i x) T ω)
    (hu_bd : ‖u₀‖ ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) {N : ℕ} (hN : 0 < N) :
    ‖toL2Embed hs (composeFlow Φ x (iteratedLieTrotterProg n N (t / N)) u₀) -
        toL2Embed hs (composeFlow Φhat x (iteratedLieTrotterProg n N (t / N)) u₀)‖ ≤
      C_sol * Real.exp ((n : ℝ) * max ω ωtilde * T) * ((n : ℝ) * t) * M * (t / N) ^ q := by
  let h : ℝ := t / N
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hh0 : 0 ≤ h := div_nonneg ht0 hN_real.le
  have hhT : h ≤ T := (div_le_self ht0 (by exact_mod_cast hN)).trans htT
  have hNh : (N : ℝ) * h = t := mul_div_cancel₀ t hN_real.ne'
  have hdur : ∀ st ∈ iteratedLieTrotterProg n N h, st.duration ∈ Set.Icc 0 T := by
    intro st hst
    rw [iteratedLieTrotterProg_def, List.mem_flatten] at hst
    obtain ⟨l, hl, hstl⟩ := hst
    rw [(List.mem_replicate.1 hl).2, lieTrotterStepProg_def, List.mem_map] at hstl
    obtain ⟨_, _, rfl⟩ := hstl
    exact ⟨hh0, hhT⟩
  have hsum_q : ((iteratedLieTrotterProg n N h).map fun st ↦ st.duration ^ (q + 1)).sum =
      ((N : ℝ) * n) * h ^ (q + 1) := by
    have hconst : ∀ y ∈ (iteratedLieTrotterProg n N h).map fun st ↦ st.duration ^ (q + 1),
        y = h ^ (q + 1) := by
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨st, hst, rfl⟩ := hy
      rw [iteratedLieTrotterProg_def, List.mem_flatten] at hst
      obtain ⟨l, hl, hstl⟩ := hst
      rw [(List.mem_replicate.1 hl).2, lieTrotterStepProg_def, List.mem_map] at hstl
      obtain ⟨_, _, rfl⟩ := hstl
      rfl
    have hsum := List.sum_eq_length_nsmul _ _ hconst
    rw [List.length_map, length_iteratedLieTrotterProg, nsmul_eq_mul] at hsum
    simpa [mul_comm, mul_left_comm, mul_assoc] using hsum
  have hsum_dur : ((iteratedLieTrotterProg n N h).map FlowStep.duration).sum = (n : ℝ) * t := by
    have hconst : ∀ y ∈ (iteratedLieTrotterProg n N h).map FlowStep.duration, y = h := by
      intro y hy
      rw [List.mem_map] at hy
      obtain ⟨st, hst, rfl⟩ := hy
      rw [iteratedLieTrotterProg_def, List.mem_flatten] at hst
      obtain ⟨l, hl, hstl⟩ := hst
      rw [(List.mem_replicate.1 hl).2, lieTrotterStepProg_def, List.mem_map] at hstl
      obtain ⟨_, _, rfl⟩ := hstl
      rfl
    have hsum := List.sum_eq_length_nsmul _ _ hconst
    rw [List.length_map, length_iteratedLieTrotterProg, nsmul_eq_mul] at hsum
    calc
      ((iteratedLieTrotterProg n N h).map FlowStep.duration).sum = ((N * n : ℕ) : ℝ) * h := hsum
      _ = (n : ℝ) * ((N : ℝ) * h) := by push_cast; ring
      _ = (n : ℝ) * t := by rw [hNh]
  have hsteps := error_decomp_steps_bound hs Φ Φhat x δ hω hC_sol hC_nn hS1 hS2 hR2_exact
    hR2_lip (iteratedLieTrotterProg n N h) hdur u₀
  rw [hsum_q, hsum_dur] at hsteps
  have hq1 : h ^ (q + 1) = h ^ q * h := Real.rpow_add_one' hh0 (by linarith : q + 1 ≠ 0)
  have hωbar_nn : 0 ≤ max ω ωtilde := hω.trans (le_max_left ω ωtilde)
  have hexp_le :
      Real.exp (max ω ωtilde * ((n : ℝ) * t)) ≤ Real.exp ((n : ℝ) * max ω ωtilde * T) := by
    apply Real.exp_le_exp.2
    rw [show max ω ωtilde * ((n : ℝ) * t) = (n : ℝ) * max ω ωtilde * t by ring]
    gcongr
  have hmain_eq :
      C_sol * Real.exp (max ω ωtilde * ((n : ℝ) * t)) * ((N : ℝ) * n * h ^ (q + 1)) * ‖u₀‖ =
        C_sol * Real.exp (max ω ωtilde * ((n : ℝ) * t)) * ((n : ℝ) * t) * ‖u₀‖ * h ^ q := by
    rw [hq1]
    calc
      C_sol * Real.exp (max ω ωtilde * ((n : ℝ) * t)) * ((N : ℝ) * n * (h ^ q * h)) * ‖u₀‖
          = C_sol * Real.exp (max ω ωtilde * ((n : ℝ) * t)) *
              ((n : ℝ) * ((N : ℝ) * h)) * ‖u₀‖ * h ^ q := by ring
      _ = C_sol * Real.exp (max ω ωtilde * ((n : ℝ) * t)) * ((n : ℝ) * t) * ‖u₀‖ * h ^ q := by
            rw [hNh]
  rw [hmain_eq] at hsteps
  refine hsteps.trans ?_
  calc
    C_sol * Real.exp (max ω ωtilde * ((n : ℝ) * t)) * ((n : ℝ) * t) * ‖u₀‖ * h ^ q
        ≤ C_sol * Real.exp ((n : ℝ) * max ω ωtilde * T) * ((n : ℝ) * t) * M * h ^ q := by
          gcongr
    _ = C_sol * Real.exp ((n : ℝ) * max ω ωtilde * T) * ((n : ℝ) * t) * M * (t / N) ^ q := rfl

private lemma exists_nat_mul_div_rpow_lt (A t : ℝ) {q ε : ℝ}
    (hq : 0 < q) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ≤ N → A * (t / N) ^ q < ε := by
  have htend_div : Tendsto (fun N : ℕ ↦ t / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := t)).mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have htend_rpow : Tendsto (fun N : ℕ ↦ A * (t / (N : ℝ)) ^ q) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := A)).mul (htend_div.rpow_const_nhds_zero hq)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (htend_rpow.eventually (Iio_mem_nhds hε))
  refine ⟨max N₁ 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _), fun N hN ↦ ?_⟩
  exact hN₁ N ((le_max_left N₁ 1).trans hN)

/-- **Theorem (`thm:fitting` — Universality for compositional surrogates)**: deriving Step 1
internally from the PDE generators `F = ∑ i, F i` and `IsSubflowOf` via
`lieTrotter_local_error_of_subflows` and uniform constants from compactness of `Λ`, for any
`t ∈ [0, T]` and `ε > 0` there exist a policy horizon `(Kmax, τ_min, τ_max)` with
`0 < τ_min ≤ τ_max` and a depth-2 `Real.sigmoid`-activated `NeuralNetwork.ANN` `π` whose decoded
strategies `decodeStrategy (π(x))` belong to `BoundedSplitStrategySet n Kmax τ_min τ_max` and
approximate `u(t; x)` in `L²` uniformly on `Λ` within `ε` (`main.tex:818–821`, `2181–2202`). -/
theorem thm_fitting {d_in d_pde n : ℕ} {s s₀ : ℝ} (hs₀ : 0 ≤ s₀) (hs₀s : s₀ ≤ s)
    {T : ℝ} (hT : 0 < T) (hn : 0 < n)
    (Λ : Set (EuclideanSpace ℝ (Fin d_in))) (hΛ : IsCompact Λ)
    (u₀ : EuclideanSpace ℝ (Fin d_in) → TorusSobolev d_pde s) (hu₀_cont : ContinuousOn u₀ Λ)
    (F : Fin n → EuclideanSpace ℝ (Fin d_in) → TorusSobolev d_pde s → TorusL2 d_pde)
    (Φ Φhat : Fin n → EuclideanSpace ℝ (Fin d_in) → ℝ → TorusSobolev d_pde s →
      TorusSobolev d_pde s)
    (Φ_full : EuclideanSpace ℝ (Fin d_in) → ℝ → TorusSobolev d_pde s → TorusSobolev d_pde s)
    (ω K B ωtilde : EuclideanSpace ℝ (Fin d_in) → ℝ)
    (δ : Fin n → EuclideanSpace ℝ (Fin d_in) → ℝ) {q : ℝ} (hq : 0 < q)
    (hω_cont : ContinuousOn ω Λ) (hK_cont : ContinuousOn K Λ) (hB_cont : ContinuousOn B Λ)
    (hωt_cont : ContinuousOn ωtilde Λ) (hδ_cont : ∀ i : Fin n, ContinuousOn (δ i) Λ)
    (hsol_cont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d_in) × ℝ ↦ Φ_full p.1 p.2 (u₀ p.1))
      (Λ ×ˢ Set.Icc 0 T))
    (hfull : ∀ x ∈ Λ,
      IsSubflowOf (hs₀.trans hs₀s) (fun u ↦ ∑ i : Fin n, F i x u) (Φ_full x) T)
    (hsub : ∀ x ∈ Λ, ∀ i : Fin n, IsSubflowOf (hs₀.trans hs₀s) (F i x) (Φ i x) T)
    (hcocycle : ∀ x ∈ Λ, ∀ {h' : ℝ} (m : ℕ), 0 ≤ h' → (m : ℝ) * h' ≤ T →
      Φ_full x (((m + 1 : ℕ) : ℝ) * h') = Φ_full x h' ∘ Φ_full x ((m : ℝ) * h'))
    (hFlip : ∀ x ∈ Λ, ∀ i u w,
      ‖F i x u - F i x w‖ ≤ K x * ‖sobolevEmbed d_pde hs₀s u - sobolevEmbed d_pde hs₀s w‖)
    (hmove_full : ∀ x ∈ Λ, ∀ τ ∈ Set.Icc 0 T, ∀ v : TorusSobolev d_pde s,
      ‖sobolevEmbed d_pde hs₀s (Φ_full x τ v - v)‖ ≤ B x * τ * ‖v‖)
    (hmove_sub : ∀ x ∈ Λ, ∀ i, ∀ τ ∈ Set.Icc 0 T, ∀ w : TorusSobolev d_pde s,
      ‖sobolevEmbed d_pde hs₀s (Φ i x τ w - w)‖ ≤ B x * τ * ‖w‖)
    (hR2_exact : ∀ x ∈ Λ, ∀ i : Fin n, HasExactGrowth s (Φ i x) T (ω x))
    (hR2_lip : ∀ x ∈ Λ, ∀ i : Fin n, HasL2LipschitzStability (hs₀.trans hs₀s) (Φ i x) T (ω x))
    (hS1 : ∀ x ∈ Λ, ∀ i : Fin n,
      HasPrimitiveAccuracy (hs₀.trans hs₀s) (Φ i x) (Φhat i x) (δ i x) q T)
    (hS2 : ∀ x ∈ Λ, ∀ i : Fin n, HasSobolevLipschitzStability s (Φhat i x) T (ωtilde x))
    (hΦhat_cont : ∀ i : Fin n,
      ContinuousOn
        (fun p : EuclideanSpace ℝ (Fin d_in) × ℝ × TorusSobolev d_pde s ↦
          Φhat i p.1 p.2.1 p.2.2)
        (Λ ×ˢ Set.Ioc 0 T ×ˢ Set.univ))
    {t ε : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hε : 0 < ε) :
    ∃ (Kmax : ℕ) (τ_min τ_max : ℝ) (hτ_min : 0 < τ_min) (_hτ_le : τ_min ≤ τ_max)
      (π : NeuralNetwork.ANN) (hin : π.inDim = d_in)
      (hout : π.outDim = 1 + Kmax * n + Kmax),
      π.length = 2 ∧
      ∀ x ∈ Λ,
        let z_pi := WithLp.toLp 2 (π.realizeAt Real.sigmoid hin hout x.ofLp)
        let θ_pi := decodeStrategy n Kmax τ_min τ_max hn hτ_min z_pi
        θ_pi ∈ BoundedSplitStrategySet n Kmax τ_min τ_max ∧
        ‖toL2Embed (hs₀.trans hs₀s) (Φ_full x t (u₀ x)) -
            toL2Embed (hs₀.trans hs₀s) (evalHycop Φhat x θ_pi (u₀ x))‖ < ε := by
  let hs := hs₀.trans hs₀s
  rcases Λ.eq_empty_or_nonempty with rfl | _
  · let τ_min : ℝ := T / 2
    let τ_max : ℝ := T
    have hτ_min : 0 < τ_min := half_pos hT
    have hτ_le : τ_min ≤ τ_max := half_le_self hT.le
    let θ₀ : SplitStrategy n 2 := emptySplitStrategy n 2
    have hθ₀_cont : ContinuousOn
        (fun _ : EuclideanSpace ℝ (Fin d_in) ↦ strategyRelaxEmbed n 2 θ₀) ∅ :=
      continuousOn_const
    obtain ⟨π, hin, hout, hlen, _⟩ :=
      exists_singleHiddenLayerVec_sigmoid_approx_compact isCompact_empty hθ₀_cont
        (by norm_num : (0 : ℝ) < 1 / 2)
    exact ⟨2, τ_min, τ_max, hτ_min, hτ_le, π, hin, hout, hlen, fun _ hx ↦ False.elim hx⟩
  · by_cases ht_zero : t = 0
    · subst ht_zero
      let τ_min : ℝ := T / 2
      let τ_max : ℝ := T
      have hτ_min : 0 < τ_min := half_pos hT
      have hτ_le : τ_min ≤ τ_max := half_le_self hT.le
      let θ₀ : SplitStrategy n 2 := emptySplitStrategy n 2
      have hθ₀_cont : ContinuousOn
          (fun _ : EuclideanSpace ℝ (Fin d_in) ↦ strategyRelaxEmbed n 2 θ₀) Λ :=
        continuousOn_const
      obtain ⟨π, hin, hout, hlen, happrox⟩ :=
        exists_singleHiddenLayerVec_sigmoid_approx_compact hΛ hθ₀_cont
          (by norm_num : (0 : ℝ) < 1 / 2)
      refine ⟨2, τ_min, τ_max, hτ_min, hτ_le, π, hin, hout, hlen, fun x hx ↦ ?_⟩
      let z_pi := WithLp.toLp 2 (π.realizeAt Real.sigmoid hin hout x.ofLp)
      let θ_pi := decodeStrategy n 2 τ_min τ_max hn hτ_min z_pi
      have hz_dist : dist z_pi (strategyRelaxEmbed n 2 θ₀) < 1 / 2 := by
        simpa [z_pi, dist_eq_norm] using happrox x hx
      have hθ_pi_mem : θ_pi ∈ BoundedSplitStrategySet n 2 τ_min τ_max :=
        decodeStrategy_mem_boundedSplitStrategySet n 2 τ_min τ_max hn hτ_min hτ_le z_pi
      have hlen0 : θ_pi.len = 0 :=
        (decodeStrategy_near hn hτ_min (emptySplitStrategy_mem τ_min τ_max) hz_dist).1
      have hsteps0 : θ_pi.toFlowSteps = [] := by
        rw [← List.length_eq_zero_iff, SplitStrategy.length_toFlowSteps, hlen0]
      have heval0 : evalHycop Φhat x θ_pi (u₀ x) = u₀ x := by
        rw [evalHycop_def, hsteps0, composeFlow_nil]
      refine ⟨hθ_pi_mem, ?_⟩
      rw [(hfull x hx (u₀ x)).1, heval0, sub_self, norm_zero]
      exact hε
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
      obtain ⟨ω_sup, hω_sup⟩ := hΛ.bddAbove_image hω_cont
      obtain ⟨K_sup, hK_sup⟩ := hΛ.bddAbove_image hK_cont
      obtain ⟨B_sup, hB_sup⟩ := hΛ.bddAbove_image hB_cont
      obtain ⟨ωt_sup, hωt_sup⟩ := hΛ.bddAbove_image hωt_cont
      obtain ⟨M_sup, hM_sup⟩ := (hΛ.prod isCompact_Icc).bddAbove_image hsol_cont.norm
      have hδ_bdd : ∀ i : Fin n, BddAbove (δ i '' Λ) := fun i ↦ hΛ.bddAbove_image (hδ_cont i)
      let δ_sup : Fin n → ℝ := fun i ↦ Classical.choose (hδ_bdd i)
      have hδ_sup : ∀ i : Fin n, ∀ x ∈ Λ, δ i x ≤ δ_sup i := fun i x hx ↦
        Classical.choose_spec (hδ_bdd i) ⟨x, hx, rfl⟩
      let ω₀ : ℝ := max ω_sup 0
      let K₀ : ℝ := max K_sup 0
      let B₀ : ℝ := max B_sup 0
      let M₀ : ℝ := max M_sup 0
      let C_sol : ℝ := max (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ δ_sup) 0
      have hω₀ : 0 ≤ ω₀ := le_max_right _ _
      have hK₀ : 0 ≤ K₀ := le_max_right _ _
      have hB₀ : 0 ≤ B₀ := le_max_right _ _
      have hM₀ : 0 ≤ M₀ := le_max_right _ _
      have hC_nn : 0 ≤ C_sol := le_max_right _ _
      have hC_sol_bd : ∀ i : Fin n, δ_sup i ≤ C_sol := fun i ↦
        (Finset.le_sup' δ_sup (Finset.mem_univ i)).trans (le_max_left _ _)
      let C_loc : ℝ :=
        (n : ℝ) * K₀ * B₀ + (n : ℝ) ^ 2 * K₀ * B₀ * Real.exp ((n : ℝ) * ω₀ * T)
      let A₁ : ℝ := t * Real.exp ((n : ℝ) * ω₀ * T) * C_loc * M₀
      obtain ⟨N₁, hN₁_pos, hN₁_lt⟩ :=
        exists_nat_mul_div_rpow_lt A₁ t zero_lt_one (by positivity : 0 < ε / 3)
      let A₂ : ℝ := C_sol * Real.exp ((n : ℝ) * max ω₀ ωt_sup * T) * ((n : ℝ) * t) * M₀
      obtain ⟨N₂, hN₂_pos, hN₂_lt⟩ :=
        exists_nat_mul_div_rpow_lt A₂ t hq (by positivity : 0 < ε / 3)
      let N : ℕ := max N₁ (max N₂ 2)
      have hN_pos : 0 < N := lt_of_lt_of_le hN₁_pos (le_max_left _ _)
      have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
      let h : ℝ := t / N
      have hh_pos : 0 < h := div_pos ht_pos hN_real
      have hh_le_T : h ≤ T := (div_le_self ht0 (by exact_mod_cast hN_pos)).trans htT
      let τ_min : ℝ := h / 2
      let τ_max : ℝ := T
      have hτ_min : 0 < τ_min := half_pos hh_pos
      have hτ_le : τ_min ≤ τ_max := (half_le_self hh_pos.le).trans hh_le_T
      let Kmax : ℕ := N * n
      let θ_star : SplitStrategy n Kmax := iteratedLieTrotterStrategy n N hn hh_pos
      have hθ_star_mem : θ_star ∈ BoundedSplitStrategySet n Kmax τ_min τ_max :=
        iteratedLieTrotterStrategy_mem hn hh_pos (half_le_self hh_pos.le) hh_le_T
      have hΦ_icc : ∀ i : Fin n,
          ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin d_in) × ℝ × TorusSobolev d_pde s ↦
              Φhat i p.1 p.2.1 p.2.2)
            (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ) := by
        intro i
        refine (hΦhat_cont i).mono (Set.prod_mono_right (Set.prod_mono_left fun τ hτ ↦ ?_))
        exact ⟨hτ_min.trans_le hτ.1, hτ.2⟩
      have hmap_cont :
          ContinuousOn
            (fun p : EuclideanSpace ℝ (Fin d_in) × EuclideanSpace ℝ (Fin (1 + Kmax * n + Kmax)) ↦
              toL2Embed hs
                (evalHycop Φhat p.1 (decodeStrategy n Kmax τ_min τ_max hn hτ_min p.2) (u₀ p.1)))
            (Λ ×ˢ strategyRelaxSet n Kmax τ_min τ_max) :=
        (toL2Embed hs).continuous.continuousOn.comp
          (continuousOn_evalHycop_relax n Kmax hn hτ_min hτ_le Λ Φhat u₀ hΦ_icc hu₀_cont)
          (fun _ _ ↦ Set.mem_univ _)
      have hcomp : IsCompact (Λ ×ˢ strategyRelaxSet n Kmax τ_min τ_max) :=
        hΛ.prod (isCompact_strategyRelaxSet n Kmax hτ_min)
      obtain ⟨δ_u, hδ_u_pos, huc⟩ := Metric.uniformContinuousOn_iff.1
        (hcomp.uniformContinuousOn_of_continuous hmap_cont) (ε / 3) (by positivity)
      let δ₀ : ℝ := min δ_u (1 / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min hδ_u_pos (by norm_num)
      have hθ_cont : ContinuousOn
          (fun _ : EuclideanSpace ℝ (Fin d_in) ↦ strategyRelaxEmbed n Kmax θ_star) Λ :=
        continuousOn_const
      obtain ⟨π, hin, hout, hlen, happrox⟩ :=
        exists_singleHiddenLayerVec_sigmoid_approx_compact hΛ hθ_cont hδ₀_pos
      refine ⟨Kmax, τ_min, τ_max, hτ_min, hτ_le, π, hin, hout, hlen, fun x hx ↦ ?_⟩
      let z_pi := WithLp.toLp 2 (π.realizeAt Real.sigmoid hin hout x.ofLp)
      let θ_pi := decodeStrategy n Kmax τ_min τ_max hn hτ_min z_pi
      have hθ_pi_mem : θ_pi ∈ BoundedSplitStrategySet n Kmax τ_min τ_max :=
        decodeStrategy_mem_boundedSplitStrategySet n Kmax τ_min τ_max hn hτ_min hτ_le z_pi
      have hz_dist : dist z_pi (strategyRelaxEmbed n Kmax θ_star) < min δ_u (1 / 2) := by
        simpa [z_pi, dist_eq_norm, δ₀] using happrox x hx
      have hlt_half : dist z_pi (strategyRelaxEmbed n Kmax θ_star) < 1 / 2 :=
        hz_dist.trans_le (min_le_right _ _)
      have hlt_du :
          dist (strategyRelaxEmbed n Kmax θ_pi) (strategyRelaxEmbed n Kmax θ_star) < δ_u :=
        (decodeStrategy_near hn hτ_min hθ_star_mem hlt_half).2.2.2.trans_lt
          (hz_dist.trans_le (min_le_left _ _))
      have hpair_dist :
          dist (x, strategyRelaxEmbed n Kmax θ_pi) (x, strategyRelaxEmbed n Kmax θ_star) < δ_u := by
        rw [Prod.dist_eq, dist_self]
        exact max_lt hδ_u_pos hlt_du
      have huc_pt := huc (x, strategyRelaxEmbed n Kmax θ_pi) ⟨hx, θ_pi, hθ_pi_mem, rfl⟩
        (x, strategyRelaxEmbed n Kmax θ_star) ⟨hx, θ_star, hθ_star_mem, rfl⟩ hpair_dist
      dsimp only at huc_pt
      rw [decodeStrategy_strategyRelaxEmbed hn hτ_min hθ_pi_mem,
        decodeStrategy_strategyRelaxEmbed hn hτ_min hθ_star_mem, dist_eq_norm] at huc_pt
      have hxω : ω x ≤ ω₀ := (hω_sup ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      have hxK : K x ≤ K₀ := (hK_sup ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      have hxB : B x ≤ B₀ := (hB_sup ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      have hxωt : ωtilde x ≤ ωt_sup := hωt_sup ⟨x, hx, rfl⟩
      have hx_R2_exact : ∀ i : Fin n, HasExactGrowth s (Φ i x) T ω₀ := fun i τ hτ u ↦
        (hR2_exact x hx i τ hτ u).trans (by gcongr)
      have hx_R2_lip : ∀ i : Fin n, HasL2LipschitzStability hs (Φ i x) T ω₀ := fun i τ hτ u v ↦
        (hR2_lip x hx i τ hτ u v).trans (by gcongr)
      have hx_S1 : ∀ i : Fin n, HasPrimitiveAccuracy hs (Φ i x) (Φhat i x) (δ_sup i) q T :=
        fun i h' hh' v ↦
          (hS1 x hx i h' hh' v).trans (by
            have := hδ_sup i x hx
            have hpow : 0 ≤ h' ^ (q + 1) := Real.rpow_nonneg hh'.1 _
            gcongr)
      have hx_S2 : ∀ i : Fin n, HasSobolevLipschitzStability s (Φhat i x) T ωt_sup :=
        fun i τ hτ u v ↦ (hS2 x hx i τ hτ u v).trans (by gcongr)
      have hx_reg : ∀ τ ∈ Set.Icc 0 T, ‖Φ_full x τ (u₀ x)‖ ≤ M₀ := fun τ hτ ↦
        (hM_sup ⟨(x, τ), ⟨hx, hτ⟩, rfl⟩).trans (le_max_left _ _)
      have hsplit :
          ‖toL2Embed hs (Φ_full x t (u₀ x)) -
              toL2Embed hs (evalHycop Φ x θ_star (u₀ x))‖ < ε / 3 := by
        rw [evalHycop_iteratedLieTrotterStrategy N hn hh_pos]
        have h1 := lieTrotter_global_error_bound hs₀ hs₀s hT.le x u₀ F Φ Φ_full hω₀ hK₀ hB₀ hM₀
          (hfull x hx) (hsub x hx) (fun m hm ↦ hcocycle x hx m hm)
          (fun i u w ↦ (hFlip x hx i u w).trans
            (mul_le_mul_of_nonneg_right hxK (norm_nonneg _)))
          (fun τ hτ w ↦ (hmove_full x hx τ hτ w).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxB hτ.1) (norm_nonneg _)))
          (fun i τ hτ w ↦ (hmove_sub x hx i τ hτ w).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxB hτ.1) (norm_nonneg _)))
          hx_R2_exact hx_R2_lip hx_reg ht0 htT hN_pos
        have h2 := hN₁_lt N (le_max_left N₁ (max N₂ 2))
        rw [Real.rpow_one] at h2
        rw [show A₁ * (t / ↑N) = t * Real.exp (↑n * ω₀ * T) * C_loc * (t / N) * M₀ by
          dsimp [A₁]; ring] at h2
        exact h1.trans_lt h2
      have hsubsol :
          ‖toL2Embed hs (evalHycop Φ x θ_star (u₀ x)) -
              toL2Embed hs (evalHycop Φhat x θ_star (u₀ x))‖ < ε / 3 := by
        rw [evalHycop_iteratedLieTrotterStrategy N hn hh_pos,
          evalHycop_iteratedLieTrotterStrategy N hn hh_pos]
        have hu_bd : ‖u₀ x‖ ≤ M₀ := by
          rw [← (hfull x hx (u₀ x)).1]
          exact hx_reg 0 ⟨le_rfl, hT.le⟩
        have h1 := lieTrotter_subsolver_error_bound hs Φ Φhat x (u₀ x) δ_sup hω₀ hq.le hC_sol_bd
          hC_nn hx_S1 hx_S2 hx_R2_exact hx_R2_lip hu_bd ht0 htT hN_pos
        exact h1.trans_lt (hN₂_lt N ((le_max_left N₂ 2).trans (le_max_right N₁ _)))
      have htri :
          ‖toL2Embed hs (Φ_full x t (u₀ x)) - toL2Embed hs (evalHycop Φhat x θ_pi (u₀ x))‖ ≤
            ‖toL2Embed hs (Φ_full x t (u₀ x)) - toL2Embed hs (evalHycop Φ x θ_star (u₀ x))‖ +
              ‖toL2Embed hs (evalHycop Φ x θ_star (u₀ x)) -
                toL2Embed hs (evalHycop Φhat x θ_star (u₀ x))‖ +
              ‖toL2Embed hs (evalHycop Φhat x θ_pi (u₀ x)) -
                toL2Embed hs (evalHycop Φhat x θ_star (u₀ x))‖ := by
        have hid :
            toL2Embed hs (Φ_full x t (u₀ x)) - toL2Embed hs (evalHycop Φhat x θ_pi (u₀ x)) =
              (toL2Embed hs (Φ_full x t (u₀ x)) - toL2Embed hs (evalHycop Φ x θ_star (u₀ x))) +
              (toL2Embed hs (evalHycop Φ x θ_star (u₀ x)) -
                toL2Embed hs (evalHycop Φhat x θ_star (u₀ x))) -
              (toL2Embed hs (evalHycop Φhat x θ_pi (u₀ x)) -
                toL2Embed hs (evalHycop Φhat x θ_star (u₀ x))) := by
          abel
        rw [hid]
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      refine ⟨hθ_pi_mem, ?_⟩
      linarith

/-- **Corollary (`thm:fitting` via `thm:optimal_policy` Part 3)**: given a continuous
`ε_pol`-optimal policy `θ_star` over a fixed policy horizon `(Kmax, τ_min, τ_max)` that contains
a schedule with splitting + sub-solver error `< ε_app`, the depth-2 sigmoid `NeuralNetwork.ANN`
from `thm_optimal_policy_neural_of_continuous` satisfies uniform `L²` approximation within
`ε_app + ε_pol + η` (`main.tex:2201`). -/
theorem thm_fitting_of_continuous_epsOptimal {d_in d_pde n Kmax : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {τ_min τ_max : ℝ} (hn : 0 < n) (hτ_min : 0 < τ_min) (hτ_le : τ_min ≤ τ_max)
    (Λ : Set (EuclideanSpace ℝ (Fin d_in))) (hΛ : IsCompact Λ)
    (Φhat : Fin n → EuclideanSpace ℝ (Fin d_in) → ℝ → TorusSobolev d_pde s →
      TorusSobolev d_pde s)
    (u₀ : EuclideanSpace ℝ (Fin d_in) → TorusSobolev d_pde s)
    (u_ref : EuclideanSpace ℝ (Fin d_in) → TorusL2 d_pde)
    (hΦ_cont : ∀ i : Fin n,
      ContinuousOn
        (fun q : EuclideanSpace ℝ (Fin d_in) × ℝ × TorusSobolev d_pde s ↦ Φhat i q.1 q.2.1 q.2.2)
        (Λ ×ˢ Set.Icc τ_min τ_max ×ˢ Set.univ))
    (hu₀_cont : ContinuousOn u₀ Λ) (huref_cont : ContinuousOn u_ref Λ)
    (θ_star : EuclideanSpace ℝ (Fin d_in) → SplitStrategy n Kmax)
    (hθ_mem : ∀ x ∈ Λ, θ_star x ∈ BoundedSplitStrategySet n Kmax τ_min τ_max)
    (hθ_cont : ContinuousOn (strategyRelaxEmbed n Kmax ∘ θ_star) Λ)
    (θ_app : SplitStrategy n Kmax) (hθ_app_mem : θ_app ∈ BoundedSplitStrategySet n Kmax τ_min τ_max)
    {ε_app ε_pol η : ℝ}
    (hθ_app_lt : ∀ x ∈ Λ,
      surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ_app (u₀ x))) < ε_app)
    (hθ_eps : ∀ x ∈ Λ, ∀ θ ∈ BoundedSplitStrategySet n Kmax τ_min τ_max,
      surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x (θ_star x) (u₀ x))) ≤
        surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x))) + ε_pol)
    (hη : 0 < η) :
    ∃ (π : NeuralNetwork.ANN) (hin : π.inDim = d_in) (hout : π.outDim = 1 + Kmax * n + Kmax),
      π.length = 2 ∧
      ∀ x ∈ Λ,
        let z_pi := WithLp.toLp 2 (π.realizeAt Real.sigmoid hin hout x.ofLp)
        let θ_pi := decodeStrategy n Kmax τ_min τ_max hn hτ_min z_pi
        θ_pi ∈ BoundedSplitStrategySet n Kmax τ_min τ_max ∧
        surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ_pi (u₀ x))) <
          ε_app + ε_pol + η := by
  obtain ⟨π, hin, hout, hlen, hpol⟩ := thm_optimal_policy_neural_of_continuous hs hn hτ_min hτ_le Λ
    hΛ Φhat u₀ u_ref hΦ_cont hu₀_cont huref_cont θ_star hθ_mem hθ_cont hθ_eps
    (by norm_num : (0 : ℝ) < 1) hη
  refine ⟨π, hin, hout, hlen, fun x hx ↦ ?_⟩
  obtain ⟨_, hmem_pi, hlt_pi⟩ := hpol x hx
  refine ⟨hmem_pi, ?_⟩
  exact (hlt_pi θ_app hθ_app_mem).trans (by linarith [hθ_app_lt x hx])

end CompositionalFitting

/-! ### 2. Lipschitz Loss and Distributional Shift Generalization (`sec:gen_shift`) -/

section DistributionalShift

/-- **Lemma (`lem:lipschitz_loss`, set form)**: under `ass:lipschitz_inputs` on `Λ`, the `L²`
surrogate loss `x ↦ ‖u_ref x - Φhat_θ(u₀ x)‖_{L²}` is `(L_S + L_H)`-Lipschitz on `Λ`
(`main.tex:2243–2269`). -/
lemma lem_lipschitzOn_loss {P : Type*} [PseudoMetricSpace P] {d n Kmax : ℕ} {s : ℝ}
    (hs : 0 ≤ s) (Λ : Set P)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d) (θ : SplitStrategy n Kmax)
    {L_S L_H : ℝ}
    (hS_lip : ∀ x ∈ Λ, ∀ x' ∈ Λ, ‖u_ref x - u_ref x'‖ ≤ L_S * dist x x')
    (hH_lip : ∀ x ∈ Λ, ∀ x' ∈ Λ,
      ‖toL2Embed hs (evalHycop Φhat x θ (u₀ x)) -
          toL2Embed hs (evalHycop Φhat x' θ (u₀ x'))‖ ≤
        L_H * dist x x') :
    ∀ x ∈ Λ, ∀ x' ∈ Λ,
      |surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x))) -
          surrogateLoss (u_ref x') (toL2Embed hs (evalHycop Φhat x' θ (u₀ x')))| ≤
        (L_S + L_H) * dist x x' := by
  intro x hx x' hx'
  refine (surrogateLoss_sub_le _ _ _ _).trans ?_
  calc
    ‖u_ref x - u_ref x'‖ +
        ‖toL2Embed hs (evalHycop Φhat x θ (u₀ x)) -
          toL2Embed hs (evalHycop Φhat x' θ (u₀ x'))‖
        ≤ L_S * dist x x' + L_H * dist x x' := add_le_add (hS_lip x hx x' hx') (hH_lip x hx x' hx')
    _ = (L_S + L_H) * dist x x' := by ring

/-- **Lemma (`lem:lipschitz_loss`, global form)**: globally `L_S`- and `L_H`-Lipschitz reference
and surrogate maps yield a `(L_S + L_H)`-`LipschitzWith` surrogate loss (`main.tex:2243–2269`). -/
lemma lem_lipschitz_loss {P : Type*} [PseudoMetricSpace P] {d n Kmax : ℕ} {s : ℝ}
    (hs : 0 ≤ s)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d) (θ : SplitStrategy n Kmax)
    {L_S L_H : ℝ}
    (hS_lip : ∀ x x' : P, ‖u_ref x - u_ref x'‖ ≤ L_S * dist x x')
    (hH_lip : ∀ x x' : P,
      ‖toL2Embed hs (evalHycop Φhat x θ (u₀ x)) -
          toL2Embed hs (evalHycop Φhat x' θ (u₀ x'))‖ ≤
        L_H * dist x x') :
    LipschitzWith (Real.toNNReal (L_S + L_H))
      (fun x : P ↦ surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x)))) := by
  refine LipschitzWith.of_dist_le' fun x x' ↦ ?_
  simpa only [Real.dist_eq] using
    lem_lipschitzOn_loss hs Set.univ Φhat u₀ u_ref θ
      (fun a _ b _ ↦ hS_lip a b) (fun a _ b _ ↦ hH_lip a b) x (Set.mem_univ x) x'
      (Set.mem_univ x')

/-- Two probability measures supported a.e. on a compact set `Λ` have finite `W₁` distance. -/
lemma wassersteinEDist_one_ne_top_of_compact {P : Type*} [PseudoMetricSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [SecondCountableTopology P]
    (Λ : Set P) (hΛ : IsCompact Λ) (ρ ρ' : Measure P)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (hρ : ∀ᵐ x ∂ρ, x ∈ Λ) (hρ' : ∀ᵐ x ∂ρ', x ∈ Λ) :
    TauCeti.wassersteinEDist 1 ρ ρ' ≠ ⊤ := by
  have hne : Nonempty P := ρ.nonempty_of_neZero
  let x₀ : P := Classical.arbitrary P
  have hmom_ρ : TauCeti.HasFiniteMoment 1 ρ :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΛ.isBounded hρ
  have hmom_ρ' : TauCeti.HasFiniteMoment 1 ρ' :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΛ.isBounded hρ'
  exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    hmom_ρ).1 hmom_ρ'

/-- **Theorem (`thm:shift_generalization` — Covariate-shift generalization via `W₁`)**:
under `ass:lipschitz_inputs` on compact `Λ`, for any two probability distributions `ρ, ρ'`
supported a.e. on `Λ` and any fixed strategy `θ`, the expected-risk gap satisfies
`|E_{ρ'}[L(·, θ)] - E_ρ[L(·, θ)]| ≤ (L_S + L_H) W₁(ρ, ρ')` (`main.tex:2283–2300`). -/
theorem thm_shift_generalization {P : Type*} [PseudoMetricSpace P] [MeasurableSpace P]
    [OpensMeasurableSpace P] [SecondCountableTopology P] {d n Kmax : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (Λ : Set P) (hΛ : IsCompact Λ)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d) (θ : SplitStrategy n Kmax)
    {L_S L_H : ℝ} (hL_S : 0 ≤ L_S) (hL_H : 0 ≤ L_H)
    (hS_lip : ∀ x ∈ Λ, ∀ x' ∈ Λ, ‖u_ref x - u_ref x'‖ ≤ L_S * dist x x')
    (hH_lip : ∀ x ∈ Λ, ∀ x' ∈ Λ,
      ‖toL2Embed hs (evalHycop Φhat x θ (u₀ x)) -
          toL2Embed hs (evalHycop Φhat x' θ (u₀ x'))‖ ≤
        L_H * dist x x')
    (ρ ρ' : Measure P) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ']
    (hρ : ∀ᵐ x ∂ρ, x ∈ Λ) (hρ' : ∀ᵐ x ∂ρ', x ∈ Λ) :
    |expectedRisk ρ'
          (fun x ↦ surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x)))) -
        expectedRisk ρ
          (fun x ↦ surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x))))| ≤
      (L_S + L_H) * (TauCeti.wassersteinEDist 1 ρ ρ').toReal := by
  let L : P → ℝ := fun x ↦
    surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x)))
  have hL_lipOn : LipschitzOnWith (Real.toNNReal (L_S + L_H)) L Λ :=
    LipschitzOnWith.of_dist_le' fun x hx x' hx' ↦ by
      simpa only [Real.dist_eq] using
        lem_lipschitzOn_loss hs Λ Φhat u₀ u_ref θ hS_lip hH_lip x hx x' hx'
  obtain ⟨g, hg_lip, hg_eq⟩ := hL_lipOn.extend_real
  have hne : Nonempty P := ρ.nonempty_of_neZero
  let x₀ : P := Classical.arbitrary P
  have hmom_ρ : TauCeti.HasFiniteMoment 1 ρ :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΛ.isBounded hρ
  have hmom_ρ' : TauCeti.HasFiniteMoment 1 ρ' :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hΛ.isBounded hρ'
  have hg_int_ρ : Integrable g ρ := hmom_ρ.integrable_of_lipschitzWith hg_lip
  have hg_int_ρ' : Integrable g ρ' := hmom_ρ'.integrable_of_lipschitzWith hg_lip
  have hL_eq_ρ : L =ᵐ[ρ] g := hρ.mono fun x hx ↦ hg_eq hx
  have hL_eq_ρ' : L =ᵐ[ρ'] g := hρ'.mono fun x hx ↦ hg_eq hx
  change |expectedRisk ρ' L - expectedRisk ρ L| ≤ _
  rw [expectedRisk_def, expectedRisk_def, integral_congr_ae hL_eq_ρ',
    integral_congr_ae hL_eq_ρ]
  let Ltot : ℝ := L_S + L_H
  have hLtot_nn : 0 ≤ Ltot := add_nonneg hL_S hL_H
  by_cases hLtot_zero : Ltot = 0
  · have hconst : ∀ x : P, g x = g x₀ := fun x ↦ by
      have hd := hg_lip.dist_le_mul x x₀
      rw [show (Real.toNNReal (L_S + L_H) : ℝ) = 0 by
        rw [Real.coe_toNNReal _ hLtot_nn]; exact hLtot_zero, zero_mul] at hd
      exact dist_eq_zero.1 (le_antisymm hd dist_nonneg)
    have hint_eq : ∫ x, g x ∂ρ' = ∫ x, g x ∂ρ := by
      simp only [hconst, integral_const, probReal_univ, one_smul]
    rw [hint_eq, sub_self, abs_zero]
    exact mul_nonneg hLtot_nn ENNReal.toReal_nonneg
  · have hLtot_pos : 0 < Ltot := lt_of_le_of_ne hLtot_nn (Ne.symm hLtot_zero)
    let f : P → ℝ := fun x ↦ Ltot⁻¹ * g x
    have hf_lip : LipschitzWith 1 f := by
      refine LipschitzWith.mk_one fun x y ↦ ?_
      rw [Real.dist_eq]
      dsimp only [f]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hLtot_pos), ← Real.dist_eq]
      have hd := hg_lip.dist_le_mul x y
      rw [Real.coe_toNNReal _ hLtot_nn] at hd
      calc
        Ltot⁻¹ * dist (g x) (g y) ≤ Ltot⁻¹ * (Ltot * dist x y) :=
          mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hLtot_pos.le)
        _ = dist x y := inv_mul_cancel_left₀ hLtot_pos.ne' _
    have hf_int_ρ : Integrable f ρ := hg_int_ρ.const_mul Ltot⁻¹
    have hf_int_ρ' : Integrable f ρ' := hg_int_ρ'.const_mul Ltot⁻¹
    have hkr_pos := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := ρ') (ν := ρ) hf_lip hf_int_ρ' hf_int_ρ
    have hkr_neg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      (μ := ρ') (ν := ρ) hf_lip.neg hf_int_ρ'.neg hf_int_ρ.neg
    rw [TauCeti.wassersteinEDist_comm measurable_edist] at hkr_pos hkr_neg
    have hkr_abs : ENNReal.ofReal |∫ x, f x ∂ρ' - ∫ x, f x ∂ρ| ≤
        TauCeti.wassersteinEDist 1 ρ ρ' := by
      rcases le_total (∫ x, f x ∂ρ) (∫ x, f x ∂ρ') with hle | hle
      · rwa [abs_of_nonneg (sub_nonneg.2 hle)]
      · have hneg_eq : (∫ x, (-f) x ∂ρ' - ∫ x, (-f) x ∂ρ) = -(∫ x, f x ∂ρ' - ∫ x, f x ∂ρ) := by
          simp only [Pi.neg_apply, integral_neg]
          ring
        rw [hneg_eq] at hkr_neg
        rwa [abs_of_nonpos (sub_nonpos.2 hle)]
    have hne_top : TauCeti.wassersteinEDist 1 ρ ρ' ≠ ⊤ :=
      wassersteinEDist_one_ne_top_of_compact Λ hΛ ρ ρ' hρ hρ'
    have hreal_abs : |∫ x, f x ∂ρ' - ∫ x, f x ∂ρ| ≤ (TauCeti.wassersteinEDist 1 ρ ρ').toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hne_top).1 hkr_abs
    have hf_int_eq_ρ' : ∫ x, f x ∂ρ' = Ltot⁻¹ * ∫ x, g x ∂ρ' := integral_const_mul Ltot⁻¹ g
    have hf_int_eq_ρ : ∫ x, f x ∂ρ = Ltot⁻¹ * ∫ x, g x ∂ρ := integral_const_mul Ltot⁻¹ g
    rw [hf_int_eq_ρ', hf_int_eq_ρ, ← mul_sub, abs_mul] at hreal_abs
    rw [abs_of_pos (inv_pos.2 hLtot_pos)] at hreal_abs
    have hmul := mul_le_mul_of_nonneg_left hreal_abs hLtot_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hLtot_pos.ne', one_mul] at hmul

/-- **Theorem (`thm:shift_generalization`, `CompactSpace` specialization)**: on a compact
pseudometric input space `P` (where `Λ = Set.univ`), `W₁` satisfies Kantorovich–Rubinstein duality
`TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace` and bounds the population risk gap for any
two Borel probability measures `ρ, ρ'`. -/
theorem thm_shift_generalization_compactSpace {P : Type*} [PseudoMetricSpace P] [CompactSpace P]
    [MeasurableSpace P] [OpensMeasurableSpace P] {d n Kmax : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (Φhat : Fin n → P → ℝ → TorusSobolev d s → TorusSobolev d s)
    (u₀ : P → TorusSobolev d s) (u_ref : P → TorusL2 d) (θ : SplitStrategy n Kmax)
    {L_S L_H : ℝ} (hL_S : 0 ≤ L_S) (hL_H : 0 ≤ L_H)
    (hS_lip : ∀ x x' : P, ‖u_ref x - u_ref x'‖ ≤ L_S * dist x x')
    (hH_lip : ∀ x x' : P,
      ‖toL2Embed hs (evalHycop Φhat x θ (u₀ x)) -
          toL2Embed hs (evalHycop Φhat x' θ (u₀ x'))‖ ≤
        L_H * dist x x')
    (ρ ρ' : Measure P) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] :
    |expectedRisk ρ'
          (fun x ↦ surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x)))) -
        expectedRisk ρ
          (fun x ↦ surrogateLoss (u_ref x) (toL2Embed hs (evalHycop Φhat x θ (u₀ x))))| ≤
      (L_S + L_H) * (TauCeti.wassersteinEDist 1 ρ ρ').toReal := by
  exact thm_shift_generalization hs Set.univ isCompact_univ Φhat u₀ u_ref θ hL_S hL_H
    (fun x _ x' _ ↦ hS_lip x x') (fun x _ x' _ ↦ hH_lip x x') ρ ρ'
    (Eventually.of_forall fun _ ↦ Set.mem_univ _)
    (Eventually.of_forall fun _ ↦ Set.mem_univ _)

end DistributionalShift

end Papers.arxiv_2605_00820
end
