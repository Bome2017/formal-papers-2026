module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Ping Tang, Guan-Ju Peng, "Characterizing
   Client-Independent Stationary Bias for SCAFFOLD and FedAvg in Federated Learning",
   arXiv:2608.26765 (v1), https://arxiv.org/abs/2608.26765v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2608_26765.Setting

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact SCAFFOLD Recursions, Pathwise Identities, and Transition Kernel

This module formalizes Section 3 and Appendix B (`appendix/B_exact_recursions.tex`) of
`arXiv:2608.26765v1`: the one-round local, server, and control updates on the zero-sum state
space `ZeroSumState N`, exact control-sum conservation, pathwise linear control cancellation in
the server update, the exact new-control representation without a direct $\xi_c$ term, finite-step
pathwise displacement and synchronous-coupling bounds, the Markov transition kernel
`scaffoldKernel`, and exact stationary mean balance.

## Main declarations

* `localIter`, `nextGlobal`, `nextControlVec`, `nextControlSubspace`, `nextState`: exact one-round
  homogeneous SCAFFOLD local, server, and control updates (`\label{lem:exact-recursion}`,
  `\label{eq:E1}`--`\label{eq:control-sum-conservation}`).
* `avgGrad`, `avgNoise`, `nextGlobal_sub_fst`:
  exact global update and pathwise linear control cancellation.
* `nextControlVec_eq_disagreement`:
  exact representation of $\xi_c^+$ in terms of gradient and fresh-noise client disagreements.
* `abs_localIter_sub_fst_le`, `abs_localIter_sub_localIter_le`, `localIter_coord_update`:
  finite-step pathwise displacement, synchronous state-coupling, and single-noise-coordinate
  perturbation bounds.
* `scaffoldKernel`, `stationary_mean_balance`: Markov transition kernel on `ZeroSumState N` and
  exact
  stationary mean-balance identity.

## Source correspondence

* `sections/03_setting.tex`: Equations
  `\label{eq:local-update-main}`--`\label{eq:stationary-balance-main}`.
* `appendix/B_exact_recursions.tex`: Lemma `\label{lem:exact-recursion}`, Corollary
  `\label{cor:global-exact}`, Corollary `\label{cor:stationary-mean-balance}`, and Lemma
  `\label{lem:control-representation}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2608_26765

attribute [local instance] BoundedNoiseLaw.isProb
section ExactRecursions

/-- Local client iterate $\theta_{c,h}$ after $h$ local steps starting from round-start state
$z = (x, \xi) \in \mathcal{X}_0$ under noise array $\omega$ (Equation `eq:E1`). -/
def localIter (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) : ℕ → ℝ
  | 0 => z.1
  | h + 1 =>
    let prev := localIter obj γ z ω c h
    let ε := if hh : h < H then ω (c, ⟨h, hh⟩) else 0
    prev - γ * (deriv obj.f prev + z.2.1 c + ε)

@[simp]
theorem localIter_zero (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) :
    localIter obj γ z ω c 0 = z.1 := by
  rfl

/-- Exact local recursion step $\theta_{c,h+1} = \theta_{c,h} - \gamma\{f'(\theta_{c,h}) + \xi_c +
\varepsilon_{c,h+1}\}$ for $h < H$ (Equation `eq:E1`). -/
theorem localIter_succ_of_lt (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) {h : ℕ} (hh : h < H) :
    localIter obj γ z ω c (h + 1) =
      localIter obj γ z ω c h -
        γ * (deriv obj.f (localIter obj γ z ω c h) + z.2.1 c + ω (c, ⟨h, hh⟩)) := by
  dsimp only [localIter]
  simp only [hh, ↓reduceDIte]

/-- Server round-end model $x^+ := \frac{1}{N} \sum_{c=1}^N \theta_{c,H}$ (Equation `eq:E2`). -/
def nextGlobal (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : Fin N, localIter obj γ z ω c H

theorem nextGlobal_def (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) :
    nextGlobal obj γ z ω = (N : ℝ)⁻¹ * ∑ c : Fin N, localIter obj γ z ω c H := by
  rfl

/-- Updated control vector $\xi_c^+ := \xi_c + \frac{1}{\gamma H}(\theta_{c,H} - x^+)$
(Equation `eq:E3`). -/
def nextControlVec (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) : ℝ :=
  z.2.1 c + (localIter obj γ z ω c H - nextGlobal obj γ z ω) / (γ * H)

@[simp]
theorem nextControlVec_apply (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) :
    nextControlVec obj γ z ω c =
      z.2.1 c + (localIter obj γ z ω c H - nextGlobal obj γ z ω) / (γ * H) := by
  rfl

/-- Exact control-sum conservation $\sum_{c=1}^N \xi_c^+ = \sum_{c=1}^N \xi_c = 0$
(Lemma `lem:exact-recursion`, Equation `eq:control-sum-conservation`). -/
theorem sum_nextControlVec_eq (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) :
    ∑ c : Fin N, nextControlVec obj γ z ω c = ∑ c : Fin N, z.2.1 c ∧
      ∑ c : Fin N, nextControlVec obj γ z ω c = 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hdiff : ∑ c : Fin N, (localIter obj γ z ω c H - nextGlobal obj γ z ω) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, nextGlobal,
        mul_inv_cancel_left₀ hN0, sub_self]
    have hcons : ∑ c : Fin N, nextControlVec obj γ z ω c = ∑ c : Fin N, z.2.1 c := by
      simp_rw [nextControlVec, Finset.sum_add_distrib, ← Finset.sum_div, hdiff, zero_div, add_zero]
    exact ⟨hcons, hcons.trans (sum_zeroSumSubspace z.2)⟩

/-- Updated control state as an element of `zeroSumSubspace N` (invariance of Assumption
`ass:zerosum`, Lemma `lem:exact-recursion`). -/
def nextControlSubspace (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) : zeroSumSubspace N :=
  ⟨WithLp.toLp 2 (nextControlVec obj γ z ω),
    by simpa using (sum_nextControlVec_eq obj γ z ω).2⟩

@[simp]
theorem nextControlSubspace_coe_apply (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) :
    (nextControlSubspace obj γ z ω).1 c = nextControlVec obj γ z ω c := by
  rfl

/-- One-round SCAFFOLD transition map $(x, \xi) \mapsto (x^+, \xi^+)$ on `ZeroSumState N`. -/
def nextState (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) : ZeroSumState N :=
  (nextGlobal obj γ z ω, nextControlSubspace obj γ z ω)

@[simp]
theorem nextState_fst (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) :
    (nextState obj γ z ω).1 = nextGlobal obj γ z ω := by
  rfl

@[simp]
theorem nextState_snd (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) :
    (nextState obj γ z ω).2 = nextControlSubspace obj γ z ω := by
  rfl

/-- Unrolled local trajectory over $h \le H$ local steps:
$\theta_{c,h} - x = -\gamma \sum_{j < h} f'(\theta_{c,j}) - \gamma h \xi_c -
\gamma \sum_{j < h} \varepsilon_{c,j+1}$. -/
theorem localIter_sub_fst_of_le (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) :
    ∀ {h : ℕ} (hh : h ≤ H),
      localIter obj γ z ω c h - z.1 =
        -γ * (∑ j : Fin h, deriv obj.f (localIter obj γ z ω c j.1)) -
        γ * (h : ℝ) * z.2.1 c -
        γ * (∑ j : Fin h, ω (c, ⟨j.1, j.2.trans_le hh⟩))
  | 0, _ => by simp
  | h + 1, hh => by
    have hh_lt : h < H := Nat.lt_of_succ_le hh
    have ih := localIter_sub_fst_of_le obj γ z ω c hh_lt.le
    rw [localIter_succ_of_lt obj γ z ω c hh_lt,
      Fin.sum_univ_castSucc (n := h), Fin.sum_univ_castSucc (n := h)]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    linarith

/-- Unrolled full-round local endpoint ($h = H$):
$\theta_{c,H} - x = -\gamma \sum_{h=0}^{H-1} f'(\theta_{c,h}) - \gamma H \xi_c -
\gamma \sum_{h=0}^{H-1} \varepsilon_{c,h+1}$. -/
theorem localIter_H_sub_fst (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) :
    localIter obj γ z ω c H - z.1 =
      -γ * (∑ h : Fin H, deriv obj.f (localIter obj γ z ω c h.1)) -
      γ * (H : ℝ) * z.2.1 c -
      γ * (∑ h : Fin H, ω (c, h)) :=
  localIter_sub_fst_of_le obj γ z ω c le_rfl

/-- Client-averaged gradient $\overline{f'(\theta_h)} := \frac{1}{N}\sum_{c=1}^N f'(\theta_{c,h})$
at local step $h$. -/
def avgGrad (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (h : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : Fin N, deriv obj.f (localIter obj γ z ω c h)

theorem avgGrad_def (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) (h : ℕ) :
    avgGrad obj γ z ω h = (N : ℝ)⁻¹ * ∑ c : Fin N, deriv obj.f (localIter obj γ z ω c h) := by
  rfl

/-- Client-averaged fresh noise
$\bar\varepsilon_{h+1} := \frac{1}{N}\sum_{c=1}^N \varepsilon_{c,h+1}$
at local step $h \in \mathrm{Fin}\,H$. -/
def avgNoise {N H : ℕ} (ω : NoiseArray N H) (h : Fin H) : ℝ :=
  (N : ℝ)⁻¹ * ∑ c : Fin N, ω (c, h)

theorem avgNoise_def {N H : ℕ} (ω : NoiseArray N H) (h : Fin H) :
    avgNoise ω h = (N : ℝ)⁻¹ * ∑ c : Fin N, ω (c, h) := by
  rfl

/-- Exact global update and pathwise linear control cancellation
(Corollary `cor:global-exact`, Equation `eq:E5` / `eq:global-cancel-main`):
$x^+ - x = -\gamma \sum_{h=0}^{H-1} \overline{f'(\theta_h)} -
\gamma \sum_{h=0}^{H-1} \bar\varepsilon_{h+1}$. -/
theorem nextGlobal_sub_fst (obj : SmoothObjective) {N H : ℕ} (hN : 0 < N) (γ : ℝ)
    (z : ZeroSumState N) (ω : NoiseArray N H) :
    nextGlobal obj γ z ω - z.1 =
      -γ * (∑ h : Fin H, avgGrad obj γ z ω h.1) -
      γ * (∑ h : Fin H, avgNoise ω h) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_diff :
      (N : ℝ)⁻¹ * ∑ c : Fin N, (localIter obj γ z ω c H - z.1) =
        nextGlobal obj γ z ω - z.1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_sub,
      ← nextGlobal_def, inv_mul_cancel_left₀ hN0]
  rw [← hsum_diff]
  simp_rw [localIter_H_sub_fst obj γ z ω]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  rw [sum_zeroSumSubspace z.2, mul_zero, sub_zero, Finset.sum_comm (f := fun c (h : Fin H) ↦ _),
    Finset.sum_comm (f := fun c (h : Fin H) ↦ ω (c, h))]
  dsimp only [avgGrad, avgNoise]
  simp_rw [← Finset.mul_sum]
  ring

/-- Exact new-control representation without a direct $\xi_c$ term
(Lemma `lem:control-representation`, Equation `eq:C6-1`). -/
theorem nextControlVec_eq_disagreement (obj : SmoothObjective) {N H : ℕ}
    (hN : 0 < N) (hH : 0 < H) {γ : ℝ} (hγ : γ ≠ 0)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) :
    nextControlVec obj γ z ω c =
      -(H : ℝ)⁻¹ * (∑ h : Fin H,
          (deriv obj.f (localIter obj γ z ω c h.1) - avgGrad obj γ z ω h.1)) -
      (H : ℝ)⁻¹ * (∑ h : Fin H, (ω (c, h) - avgNoise ω h)) := by
  have hH0 : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hend :
      localIter obj γ z ω c H - nextGlobal obj γ z ω =
        (localIter obj γ z ω c H - z.1) - (nextGlobal obj γ z ω - z.1) := by ring
  rw [nextControlVec_apply, hend, localIter_H_sub_fst obj γ z ω c,
    nextGlobal_sub_fst obj hN γ z ω]
  simp_rw [Finset.sum_sub_distrib]
  field_simp [hH0, hγ]
  ring

end ExactRecursions

section ContinuityAndPathwiseBounds

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Joint continuity of $(z, \omega) \mapsto \theta_{c,h}$. -/
theorem continuous_localIter (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (c : Fin N) :
    ∀ h : ℕ, Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ localIter obj γ p.1 p.2 c h)
  | 0 => continuous_fst.comp continuous_fst
  | h + 1 => by
    have ih := continuous_localIter obj (H := H) γ c h
    have hξ : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.2.1 c) :=
      (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) c).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    have hε : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦
        if hh : h < H then p.2 (c, ⟨h, hh⟩) else 0) := by
      by_cases hh : h < H
      · simp only [hh, ↓reduceDIte]
        exact (continuous_apply ((c, (⟨h, hh⟩ : Fin H)) : Fin N × Fin H)).comp continuous_snd
      · simp only [hh, ↓reduceDIte]
        exact continuous_const
    dsimp only [localIter]
    exact ih.sub (continuous_const.mul (((obj.continuous_deriv.comp ih).add hξ).add hε))

/-- Joint continuity of $(z, \omega) \mapsto x^+$. -/
theorem continuous_nextGlobal (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ nextGlobal obj γ p.1 p.2) :=
  continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
    continuous_localIter obj (H := H) γ c H)

/-- Joint continuity of $(z, \omega) \mapsto \xi_c^+$. -/
theorem continuous_nextControlVec (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) (c : Fin N) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ nextControlVec obj γ p.1 p.2 c) := by
  have hξ : Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.2.1 c) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) c).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
  exact hξ.add (((continuous_localIter obj γ c H).sub (continuous_nextGlobal obj γ)).div_const _)

/-- Joint continuity of $(z, \omega) \mapsto \xi^+ \in \mathrm{zeroSumSubspace}\,N$. -/
theorem continuous_nextControlSubspace (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ nextControlSubspace obj γ p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ)).comp
    (continuous_pi fun c ↦ continuous_nextControlVec obj γ c)

/-- Joint continuity of the one-round map $(z, \omega) \mapsto (x^+, \xi^+)$. -/
theorem continuous_nextState (obj : SmoothObjective) {N H : ℕ} (γ : ℝ) :
    Continuous (fun p : ZeroSumState N × NoiseArray N H ↦ nextState obj γ p.1 p.2) :=
  (continuous_nextGlobal obj γ).prodMk (continuous_nextControlSubspace obj γ)

/-- Finite-step pathwise displacement bound: for $0 \le \gamma$, $\gamma L \le 1$, and $h \le H$,
$|\theta_{c,h} - x| \le \gamma (h L |x| + h |\xi_c| + \sum_{j < h} |\varepsilon_{c,j+1}|)$. -/
theorem abs_localIter_sub_fst_le (obj : SmoothObjective) {N H : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγL : γ * obj.L ≤ 1)
    (z : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) :
    ∀ {h : ℕ} (hh : h ≤ H),
      |localIter obj γ z ω c h - z.1| ≤
        γ * ((h : ℝ) * obj.L * |z.1| + (h : ℝ) * |z.2.1 c| +
          ∑ j : Fin h, |ω (c, ⟨j.1, j.2.trans_le hh⟩)|)
  | 0, _ => by simp
  | h + 1, hh => by
    have hh_lt : h < H := Nat.lt_of_succ_le hh
    have ih := abs_localIter_sub_fst_le obj hγ0 hγL z ω c hh_lt.le
    rw [localIter_succ_of_lt obj γ z ω c hh_lt]
    set θ := localIter obj γ z ω c h
    have hid :
        θ - γ * (deriv obj.f θ + z.2.1 c + ω (c, ⟨h, hh_lt⟩)) - z.1 =
          ((θ - γ * deriv obj.f θ) - (z.1 - γ * deriv obj.f z.1)) -
            γ * (deriv obj.f z.1 + z.2.1 c + ω (c, ⟨h, hh_lt⟩)) := by
      ring
    rw [hid]
    have hstep :
        |(θ - γ * deriv obj.f θ) - (z.1 - γ * deriv obj.f z.1)| ≤ |θ - z.1| := by
      have h1 := obj.sub_step_contraction hγ0 hγL θ z.1
      have hc1 : 1 - obj.μ * γ ≤ 1 := by
        linarith [mul_nonneg obj.μ_pos.le hγ0]
      exact h1.trans (mul_le_of_le_one_left (abs_nonneg _) hc1)
    have htri1 :
        |((θ - γ * deriv obj.f θ) - (z.1 - γ * deriv obj.f z.1)) -
            γ * (deriv obj.f z.1 + z.2.1 c + ω (c, ⟨h, hh_lt⟩))| ≤
          |θ - z.1| + γ * (obj.L * |z.1| + |z.2.1 c| + |ω (c, ⟨h, hh_lt⟩)|) := by
      calc |((θ - γ * deriv obj.f θ) - (z.1 - γ * deriv obj.f z.1)) -
              γ * (deriv obj.f z.1 + z.2.1 c + ω (c, ⟨h, hh_lt⟩))|
          ≤ |(θ - γ * deriv obj.f θ) - (z.1 - γ * deriv obj.f z.1)| +
              |γ * (deriv obj.f z.1 + z.2.1 c + ω (c, ⟨h, hh_lt⟩))| := abs_sub _ _
        _ ≤ |θ - z.1| + γ * |deriv obj.f z.1 + z.2.1 c + ω (c, ⟨h, hh_lt⟩)| := by
            rw [abs_mul, abs_of_nonneg hγ0]
            linarith
        _ ≤ |θ - z.1| + γ * (|deriv obj.f z.1| + |z.2.1 c| + |ω (c, ⟨h, hh_lt⟩)|) := by
            have h3 : |deriv obj.f z.1 + z.2.1 c + ω (c, ⟨h, hh_lt⟩)| ≤
                |deriv obj.f z.1| + |z.2.1 c| + |ω (c, ⟨h, hh_lt⟩)| :=
              (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
            linarith [mul_le_mul_of_nonneg_left h3 hγ0]
        _ ≤ |θ - z.1| + γ * (obj.L * |z.1| + |z.2.1 c| + |ω (c, ⟨h, hh_lt⟩)|) := by
            linarith [mul_le_mul_of_nonneg_left (obj.abs_deriv_le z.1) hγ0]
    rw [Fin.sum_univ_castSucc (n := h)]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    linarith

/-- Synchronous coupling bound between two round-start states under the same noise array $\omega$:
for $0 \le \gamma$, $\gamma L \le 1$, and $h \le H$,
$|\theta_{c,h}(z, \omega) - \theta_{c,h}(z', \omega)| \le |x - x'| + \gamma h |\xi_c - \xi'_c|$. -/
theorem abs_localIter_sub_localIter_le (obj : SmoothObjective) {N H : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγL : γ * obj.L ≤ 1)
    (z z' : ZeroSumState N) (ω : NoiseArray N H) (c : Fin N) :
    ∀ {h : ℕ}, h ≤ H →
      |localIter obj γ z ω c h - localIter obj γ z' ω c h| ≤
        |z.1 - z'.1| + γ * (h : ℝ) * |z.2.1 c - z'.2.1 c|
  | 0, _ => by simp
  | h + 1, hh => by
    have hh_lt : h < H := Nat.lt_of_succ_le hh
    have ih := abs_localIter_sub_localIter_le obj hγ0 hγL z z' ω c hh_lt.le
    rw [localIter_succ_of_lt obj γ z ω c hh_lt, localIter_succ_of_lt obj γ z' ω c hh_lt]
    set θ := localIter obj γ z ω c h
    set θ' := localIter obj γ z' ω c h
    have hid :
        (θ - γ * (deriv obj.f θ + z.2.1 c + ω (c, ⟨h, hh_lt⟩))) -
            (θ' - γ * (deriv obj.f θ' + z'.2.1 c + ω (c, ⟨h, hh_lt⟩))) =
          ((θ - γ * deriv obj.f θ) - (θ' - γ * deriv obj.f θ')) -
            γ * (z.2.1 c - z'.2.1 c) := by
      ring
    rw [hid]
    have hstep :
        |(θ - γ * deriv obj.f θ) - (θ' - γ * deriv obj.f θ')| ≤ |θ - θ'| := by
      have h1 := obj.sub_step_contraction hγ0 hγL θ θ'
      have hc1 : 1 - obj.μ * γ ≤ 1 := by linarith [mul_nonneg obj.μ_pos.le hγ0]
      exact h1.trans (mul_le_of_le_one_left (abs_nonneg _) hc1)
    have htri :
        |((θ - γ * deriv obj.f θ) - (θ' - γ * deriv obj.f θ')) - γ * (z.2.1 c - z'.2.1 c)| ≤
          |θ - θ'| + γ * |z.2.1 c - z'.2.1 c| := by
      calc |((θ - γ * deriv obj.f θ) - (θ' - γ * deriv obj.f θ')) - γ * (z.2.1 c - z'.2.1 c)|
          ≤ |(θ - γ * deriv obj.f θ) - (θ' - γ * deriv obj.f θ')| +
              |γ * (z.2.1 c - z'.2.1 c)| := abs_sub _ _
        _ ≤ |θ - θ'| + γ * |z.2.1 c - z'.2.1 c| := by
            rw [abs_mul, abs_of_nonneg hγ0]
            linarith
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

/-- Deterministic coordinate-replacement path sensitivity (Step 4 of Lemma `lem:G5b`):
replacing a single noise coordinate $i_0 = (c_0, j_0)$ by $0$ leaves all clients $c \ne c_0$
unchanged, leaves steps $h \le j_0$ unchanged, and perturbs client $c_0$ by at most
$\gamma |\omega_{i_0}|$ for every $h \le H$ when $0 \le \gamma$ and $\gamma L \le 1$. -/
theorem localIter_coord_update (obj : SmoothObjective) {N H : ℕ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγL : γ * obj.L ≤ 1)
    (z : ZeroSumState N) (ω : NoiseArray N H) (i₀ : Fin N × Fin H) :
    (∀ c : Fin N, c ≠ i₀.1 → ∀ h : ℕ, h ≤ H →
      localIter obj γ z (Function.update ω i₀ 0) c h = localIter obj γ z ω c h) ∧
    (∀ h : ℕ, h ≤ H →
      |localIter obj γ z ω i₀.1 h - localIter obj γ z (Function.update ω i₀ 0) i₀.1 h| ≤
        γ * |ω i₀|) := by
  classical
  refine ⟨?_, ?_⟩
  · intro c hc h hh
    induction h with
    | zero => rfl
    | succ h ih =>
      have hh_lt : h < H := Nat.lt_of_succ_le hh
      rw [localIter_succ_of_lt obj γ z _ c hh_lt, localIter_succ_of_lt obj γ z _ c hh_lt,
        ih hh_lt.le]
      have hne : (c, (⟨h, hh_lt⟩ : Fin H)) ≠ i₀ := fun heq ↦ hc (congrArg Prod.fst heq)
      rw [Function.update_of_ne hne]
  · have hbefore_i0 : ∀ m : ℕ, m ≤ i₀.2.1 →
        localIter obj γ z (Function.update ω i₀ 0) i₀.1 m = localIter obj γ z ω i₀.1 m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
        have hm_lt : m < H := lt_of_lt_of_le (Nat.lt_of_succ_le hm) i₀.2.2.le
        rw [localIter_succ_of_lt obj γ z _ i₀.1 hm_lt,
          localIter_succ_of_lt obj γ z _ i₀.1 hm_lt, ihm (Nat.le_of_succ_le hm)]
        have hne : (i₀.1, (⟨m, hm_lt⟩ : Fin H)) ≠ i₀ := by
          intro hp
          have hm_eq : m = i₀.2.1 := congrArg (fun p : Fin N × Fin H ↦ p.2.1) hp
          omega
        rw [Function.update_of_ne hne]
    intro h hh
    induction h with
    | zero =>
      simp only [localIter_zero, sub_self, abs_zero]
      positivity
    | succ h ih =>
      have hh_lt : h < H := Nat.lt_of_succ_le hh
      rw [localIter_succ_of_lt obj γ z ω i₀.1 hh_lt,
        localIter_succ_of_lt obj γ z (Function.update ω i₀ 0) i₀.1 hh_lt]
      by_cases hlt : h < i₀.2.1
      · have hne : (i₀.1, (⟨h, hh_lt⟩ : Fin H)) ≠ i₀ := by
          intro heq
          have hh_eq : h = i₀.2.1 := congrArg (fun p : Fin N × Fin H ↦ p.2.1) heq
          omega
        rw [hbefore_i0 h hlt.le, Function.update_of_ne hne, sub_self, abs_zero]
        positivity
      · by_cases heq : h = i₀.2.1
        · have hi₀_eq : (i₀.1, (⟨h, hh_lt⟩ : Fin H)) = i₀ := by
            ext
            · rfl
            · exact heq
          rw [hbefore_i0 h heq.le, hi₀_eq, Function.update_self]
          have hid :
              (localIter obj γ z ω i₀.1 h -
                  γ * (deriv obj.f (localIter obj γ z ω i₀.1 h) + z.2.1 i₀.1 + ω i₀)) -
                (localIter obj γ z ω i₀.1 h -
                  γ * (deriv obj.f (localIter obj γ z ω i₀.1 h) + z.2.1 i₀.1 + 0)) =
                -(γ * ω i₀) := by ring
          rw [hid, abs_neg, abs_mul, abs_of_nonneg hγ0]
        · have hne : (i₀.1, (⟨h, hh_lt⟩ : Fin H)) ≠ i₀ := by
            intro hp
            have hh_eq : h = i₀.2.1 := congrArg (fun p : Fin N × Fin H ↦ p.2.1) hp
            omega
          rw [Function.update_of_ne hne]
          set θ := localIter obj γ z ω i₀.1 h
          set θ₀ := localIter obj γ z (Function.update ω i₀ 0) i₀.1 h
          have hid :
              (θ - γ * (deriv obj.f θ + z.2.1 i₀.1 + ω (i₀.1, ⟨h, hh_lt⟩))) -
                (θ₀ - γ * (deriv obj.f θ₀ + z.2.1 i₀.1 + ω (i₀.1, ⟨h, hh_lt⟩))) =
                (θ - γ * deriv obj.f θ) - (θ₀ - γ * deriv obj.f θ₀) := by
            ring
          rw [hid]
          have h1 := obj.sub_step_contraction hγ0 hγL θ θ₀
          have hc1 : 1 - obj.μ * γ ≤ 1 := by linarith [mul_nonneg obj.μ_pos.le hγ0]
          exact (h1.trans (mul_le_of_le_one_left (abs_nonneg _) hc1)).trans (ih hh_lt.le)

end ContinuityAndPathwiseBounds

section TransitionKernel

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x : Ω ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Continuity of `ω ↦ nextState obj γ z ω` for fixed round-start state `z`. -/
theorem continuous_nextState_right (obj : SmoothObjective) {N H : ℕ} (γ : ℝ)
    (z : ZeroSumState N) :
    Continuous (nextState obj (H := H) γ z) :=
  (continuous_nextState obj (H := H) γ).comp (continuous_const.prodMk continuous_id)

/-- Homogeneous full-participation SCAFFOLD Markov transition kernel on `ZeroSumState N`,
mapping each round-start state $z \in \mathcal{X}_0$ to the law of `nextState obj γ z ω` under
`ω ~ noiseProductLaw N H noise`. -/
def scaffoldKernel (obj : SmoothObjective) (noise : BoundedNoiseLaw) (N H : ℕ) (γ : ℝ) :
    Kernel (ZeroSumState N) (ZeroSumState N) :=
  Kernel.mk (fun z ↦ (noiseProductLaw N H noise).map (nextState obj (H := H) γ z)) <| by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hmeas_z : ∀ z : ZeroSumState N, Measurable (nextState obj (H := H) γ z) := fun z ↦
      (continuous_nextState_right obj (H := H) γ z).measurable
    have heq :
        (fun z : ZeroSumState N ↦
            ((noiseProductLaw N H noise).map (nextState obj (H := H) γ z)) s) =
          fun z : ZeroSumState N ↦
            ∫⁻ ω : NoiseArray N H, s.indicator 1 (nextState obj (H := H) γ z ω)
              ∂(noiseProductLaw N H noise) := by
      ext z
      rw [Measure.map_apply (hmeas_z z) hs, ← lintegral_indicator_one (hs.preimage (hmeas_z z))]
      rfl
    rw [heq]
    exact ((measurable_const.indicator hs).comp
      (continuous_nextState obj (H := H) γ).measurable).lintegral_prod_right'

@[simp]
theorem scaffoldKernel_apply (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) (z : ZeroSumState N) :
    scaffoldKernel obj noise N H γ z =
      (noiseProductLaw N H noise).map (nextState obj (H := H) γ z) := by
  rw [scaffoldKernel]
  rfl

/-- `scaffoldKernel` is a Markov kernel. -/
instance instIsMarkovKernelScaffoldKernel (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    (N H : ℕ) (γ : ℝ) : IsMarkovKernel (scaffoldKernel obj noise N H γ) :=
  ⟨fun z ↦ by
    rw [scaffoldKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff
      (continuous_nextState_right obj (H := H) γ z).measurable.aemeasurable).2 inferInstance⟩

/-- Pushforward of the joint round measure `π.prod (noiseProductLaw N H noise)` under `nextState`
equals `(scaffoldKernel obj noise N H γ) ∘ₘ π`. -/
theorem map_nextState_prod_eq_comp (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (γ : ℝ) (π : Measure (ZeroSumState N)) :
    (π.prod (noiseProductLaw N H noise)).map
        (fun p : ZeroSumState N × NoiseArray N H ↦ nextState obj γ p.1 p.2) =
      (scaffoldKernel obj noise N H γ) ∘ₘ π := by
  refine Measure.ext fun s hs ↦ ?_
  have hnext_meas : Measurable (fun p : ZeroSumState N × NoiseArray N H ↦
      nextState obj γ p.1 p.2) :=
    (continuous_nextState obj (H := H) γ).measurable
  rw [Measure.map_apply hnext_meas hs,
    Measure.bind_apply hs (scaffoldKernel obj noise N H γ).aemeasurable,
    Measure.prod_apply (hs.preimage hnext_meas)]
  refine lintegral_congr fun z ↦ ?_
  rw [scaffoldKernel_apply,
    Measure.map_apply (continuous_nextState_right obj (H := H) γ z).measurable hs]
  rfl

/-- Expectation invariance identity for any `scaffoldKernel`-invariant measure $\pi$:
$\int \varphi(x^+, \xi^+)\,d(\pi \otimes \mathbb{P}_\varepsilon) = \int \varphi(z)\,d\pi(z)$. -/
theorem integral_nextState_of_invariant (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (γ : ℝ) {π : Measure (ZeroSumState N)}
    (hπ : (scaffoldKernel obj noise N H γ).Invariant π)
    {φ : ZeroSumState N → ℝ} (hφ_int : Integrable φ π) :
    ∫ p : ZeroSumState N × NoiseArray N H, φ (nextState obj γ p.1 p.2)
        ∂(π.prod (noiseProductLaw N H noise)) =
      ∫ z : ZeroSumState N, φ z ∂π := by
  have hpush :
      (π.prod (noiseProductLaw N H noise)).map
          (fun p : ZeroSumState N × NoiseArray N H ↦ nextState obj γ p.1 p.2) = π :=
    (map_nextState_prod_eq_comp obj noise γ π).trans hπ.def
  have hnext_meas : Measurable (fun p : ZeroSumState N × NoiseArray N H ↦
      nextState obj γ p.1 p.2) :=
    (continuous_nextState obj (H := H) γ).measurable
  have hφ_map : Integrable φ
      ((π.prod (noiseProductLaw N H noise)).map
        (fun p : ZeroSumState N × NoiseArray N H ↦ nextState obj γ p.1 p.2)) := by
    rw [hpush]
    exact hφ_int
  calc ∫ p : ZeroSumState N × NoiseArray N H, φ (nextState obj γ p.1 p.2)
          ∂(π.prod (noiseProductLaw N H noise))
      = ∫ z : ZeroSumState N, φ z
          ∂((π.prod (noiseProductLaw N H noise)).map
            (fun p : ZeroSumState N × NoiseArray N H ↦ nextState obj γ p.1 p.2)) :=
        (integral_map hnext_meas.aemeasurable hφ_map.aestronglyMeasurable).symm
    _ = ∫ z : ZeroSumState N, φ z ∂π := by rw [hpush]

/-- Exact stationary mean balance (Corollary `cor:stationary-mean-balance`,
Equation `eq:stationary-mean-balance`): at stationarity,
$0 = \sum_{h=0}^{H-1} \frac{1}{N} \sum_{c=1}^N \mathbb{E}[f'(\theta_{c,h})]$. -/
theorem stationary_mean_balance (obj : SmoothObjective) (noise : BoundedNoiseLaw)
    {N H : ℕ} (hN : 0 < N) {γ : ℝ} (hγ : γ ≠ 0)
    {π : Measure (ZeroSumState N)} [IsProbabilityMeasure π]
    (hπ : (scaffoldKernel obj noise N H γ).Invariant π)
    (hx_int : Integrable Prod.fst π)
    (hgrad_int : ∀ (c : Fin N) (h : Fin H),
      Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
        deriv obj.f (localIter obj γ p.1 p.2 c h.1))
        (π.prod (noiseProductLaw N H noise))) :
    (∑ h : Fin H, (N : ℝ)⁻¹ * ∑ c : Fin N,
        ∫ p : ZeroSumState N × NoiseArray N H,
          deriv obj.f (localIter obj γ p.1 p.2 c h.1)
          ∂(π.prod (noiseProductLaw N H noise))) = 0 := by
  let μ := π.prod (noiseProductLaw N H noise)
  have hxplus_eq :
      ∫ p : ZeroSumState N × NoiseArray N H, nextGlobal obj γ p.1 p.2 ∂μ =
        ∫ z : ZeroSumState N, z.1 ∂π :=
    integral_nextState_of_invariant obj noise γ hπ hx_int
  have hx_prod : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ p.1.1) μ :=
    hx_int.comp_fst (noiseProductLaw N H noise)
  have hx_eq :
      ∫ p : ZeroSumState N × NoiseArray N H, p.1.1 ∂μ = ∫ z : ZeroSumState N, z.1 ∂π := by
    rw [integral_prod _ hx_prod]
    simp
  have hxplus_int : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      nextGlobal obj γ p.1 p.2) μ := by
    have hpush :
        (π.prod (noiseProductLaw N H noise)).map
            (fun p : ZeroSumState N × NoiseArray N H ↦ nextState obj γ p.1 p.2) = π :=
      (map_nextState_prod_eq_comp obj noise γ π).trans hπ.def
    have hint_fst : Integrable Prod.fst
        ((π.prod (noiseProductLaw N H noise)).map
          (fun p : ZeroSumState N × NoiseArray N H ↦ nextState obj γ p.1 p.2)) := by
      rw [hpush]
      exact hx_int
    exact (integrable_map_measure hint_fst.aestronglyMeasurable
      (continuous_nextState obj (H := H) γ).measurable.aemeasurable).mp hint_fst
  have hdiff_zero :
      ∫ p : ZeroSumState N × NoiseArray N H, (nextGlobal obj γ p.1 p.2 - p.1.1) ∂μ = 0 := by
    rw [integral_sub hxplus_int hx_prod, hxplus_eq, hx_eq, sub_self]
  have havgGrad_int : ∀ h : Fin H,
      Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ avgGrad obj γ p.1 p.2 h.1) μ := by
    intro h
    dsimp only [avgGrad]
    exact (integrable_sum_finset Finset.univ fun c _ ↦ hgrad_int c h).const_mul _
  have havgNoise_int : ∀ h : Fin H,
      Integrable (fun p : ZeroSumState N × NoiseArray N H ↦ avgNoise p.2 h) μ := by
    intro h
    have hint_ω : Integrable (fun ω : NoiseArray N H ↦ avgNoise ω h) (noiseProductLaw N H noise) :=
      integrable_noiseProductLaw_of_continuous noise
        (continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
          continuous_apply (c, h)))
    exact hint_ω.comp_snd π
  have hnoise_zero :
      ∫ p : ZeroSumState N × NoiseArray N H, (∑ h : Fin H, avgNoise p.2 h) ∂μ = 0 := by
    have hsum_ω : Integrable (fun ω : NoiseArray N H ↦ ∑ h : Fin H, avgNoise ω h)
        (noiseProductLaw N H noise) :=
      integrable_sum_finset Finset.univ fun h _ ↦
        integrable_noiseProductLaw_of_continuous noise
          (continuous_const.mul (continuous_sum_finset Finset.univ fun c _ ↦
            continuous_apply (c, h)))
    change ∫ p : ZeroSumState N × NoiseArray N H, (fun ω ↦ ∑ h : Fin H, avgNoise ω h) p.2 ∂μ = 0
    rw [integral_prod_symm _ (hsum_ω.comp_snd π)]
    have hlin : (fun ω : NoiseArray N H ↦ ∑ h : Fin H, avgNoise ω h) =
        fun ω ↦ ∑ i : Fin N × Fin H, (N : ℝ)⁻¹ * ω i := by
      ext ω
      dsimp only [avgNoise]
      simp_rw [Finset.mul_sum]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have h0 :
        ∫ ω : NoiseArray N H, (∑ h : Fin H, avgNoise ω h)
          ∂(noiseProductLaw N H noise) = 0 := by
      rw [hlin]
      exact integral_linear_noiseProductLaw noise _
    simp [h0]
  simp_rw [nextGlobal_sub_fst obj hN γ] at hdiff_zero
  have hsub1 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      -γ * ∑ h : Fin H, avgGrad obj γ p.1 p.2 h.1) μ :=
    (integrable_sum_finset Finset.univ fun h _ ↦ havgGrad_int h).const_mul (-γ)
  have hsub2 : Integrable (fun p : ZeroSumState N × NoiseArray N H ↦
      γ * ∑ h : Fin H, avgNoise p.2 h) μ :=
    (integrable_sum_finset Finset.univ fun h _ ↦ havgNoise_int h).const_mul γ
  rw [integral_sub hsub1 hsub2, integral_const_mul, integral_const_mul, hnoise_zero, mul_zero,
    sub_zero, neg_mul, neg_eq_zero, mul_eq_zero] at hdiff_zero
  rcases hdiff_zero with hγ0 | hsum0
  · exact absurd hγ0 hγ
  · rw [integral_finsetSum Finset.univ (fun h _ ↦ havgGrad_int h)] at hsum0
    refine Eq.trans ?_ hsum0
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    dsimp only [avgGrad]
    rw [integral_const_mul, integral_finsetSum Finset.univ (fun c _ ↦ hgrad_int c h)]

end TransitionKernel

end Papers.arxiv_2608_26765
