module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bisection Search Root-Finding Operator

Formalization of Definition 1 and Remark 1 on $\mathrm{BisectionSearch}(f, a, b)$ from Section II
(Preliminaries) of Adeel Mahmood, *"Weighted Unequal Error Protection over a Rayleigh Fading
Channel"* (`arXiv:2602.24225v2`), together with the standard midpoint bisection iteration and its
geometric convergence at rate $(b - a) / 2^{n + 1}$ to the unique root.

## Main declarations

* `Papers.arxiv_2602_24225.bisectionSearch`: the unique root of $f$ on $[a, b]$.
* `Papers.arxiv_2602_24225.bisectionSearch_spec`,
  `bisectionSearch_spec_of_strictMonoOn`, `bisectionSearch_spec_of_strictAntiOn`:
  existence, uniqueness, and exact root characterization under continuity and monotonicity.
* `Papers.arxiv_2602_24225.bisectionInterval`, `bisectionMidpoint`,
  `abs_bisectionMidpoint_sub_le`, `tendsto_bisectionMidpoint`: explicit midpoint bisection
  sequence converging to `bisectionSearch f a b`.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`):
  - Section II (`\label{prelim_section}`, lines 629--634): Definition 1 and Remark 1 on
    $\mathrm{BisectionSearch}(f, a, b)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter Set
open scoped Topology

/-- **Definition 1** and **Remark 1** (`main.tex:629--634`): $\mathrm{BisectionSearch}(f, a, b)$
returns the unique root of $f$ in $[a, b]$ whenever a unique root exists in $[a, b]$. -/
def bisectionSearch (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  @dite _ (∃! x ∈ Set.Icc a b, f x = 0) (Classical.propDecidable _)
    (fun h ↦ h.exists.choose) (fun _ ↦ a)

theorem bisectionSearch_def (f : ℝ → ℝ) (a b : ℝ) :
    bisectionSearch f a b =
      @dite _ (∃! x ∈ Set.Icc a b, f x = 0) (Classical.propDecidable _)
        (fun h ↦ h.exists.choose) (fun _ ↦ a) := by rfl

/-- Exact specification of `bisectionSearch` whenever $f$ has a unique root on $[a, b]$. -/
theorem bisectionSearch_spec {f : ℝ → ℝ} {a b : ℝ} (h : ∃! x ∈ Set.Icc a b, f x = 0) :
    bisectionSearch f a b ∈ Set.Icc a b ∧
      f (bisectionSearch f a b) = 0 ∧
      ∀ y ∈ Set.Icc a b, f y = 0 → y = bisectionSearch f a b := by
  classical
  have heq : bisectionSearch f a b = h.exists.choose := by
    rw [bisectionSearch_def]; exact dite_eq_left_of_eq_true (eq_true h)
  rw [heq]
  obtain ⟨hx_mem, hx_eq⟩ := h.exists.choose_spec
  exact ⟨hx_mem, hx_eq, fun y hy_mem hy_eq ↦
    h.unique ⟨hy_mem, hy_eq⟩ ⟨hx_mem, hx_eq⟩⟩

theorem bisectionSearch_eq_of_mem_Icc_eq_zero {f : ℝ → ℝ} {a b y : ℝ}
    (h : ∃! x ∈ Set.Icc a b, f x = 0) (hy : y ∈ Set.Icc a b) (hfy : f y = 0) :
    bisectionSearch f a b = y :=
  ((bisectionSearch_spec h).2.2 y hy hfy).symm

/-- Specification of `bisectionSearch` for continuous strictly increasing functions on $[a, b]$
with $f(a) \le 0 \le f(b)$. -/
theorem bisectionSearch_spec_of_strictMonoOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hmono : StrictMonoOn f (Set.Icc a b))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) :
    (∃! x ∈ Set.Icc a b, f x = 0) ∧
      bisectionSearch f a b ∈ Set.Icc a b ∧
      f (bisectionSearch f a b) = 0 ∧
      ∀ y ∈ Set.Icc a b, f y = 0 → y = bisectionSearch f a b := by
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hab hcont ⟨ha, hb⟩
  have huniq : ∃! z ∈ Set.Icc a b, f z = 0 :=
    ⟨x, ⟨hx_mem, hx_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦
      hmono.injOn hy_mem hx_mem (hy_eq.trans hx_eq.symm)⟩
  exact ⟨huniq, bisectionSearch_spec huniq⟩

/-- Specification of `bisectionSearch` for continuous strictly decreasing functions on $[a, b]$
with $f(b) \le 0 \le f(a)$. -/
theorem bisectionSearch_spec_of_strictAntiOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b)) (hanti : StrictAntiOn f (Set.Icc a b))
    (ha : 0 ≤ f a) (hb : f b ≤ 0) :
    (∃! x ∈ Set.Icc a b, f x = 0) ∧
      bisectionSearch f a b ∈ Set.Icc a b ∧
      f (bisectionSearch f a b) = 0 ∧
      ∀ y ∈ Set.Icc a b, f y = 0 → y = bisectionSearch f a b := by
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hab hcont ⟨hb, ha⟩
  have huniq : ∃! z ∈ Set.Icc a b, f z = 0 :=
    ⟨x, ⟨hx_mem, hx_eq⟩, fun y ⟨hy_mem, hy_eq⟩ ↦
      hanti.injOn hy_mem hx_mem (hy_eq.trans hx_eq.symm)⟩
  exact ⟨huniq, bisectionSearch_spec huniq⟩

/-- Standard midpoint bisection interval sequence on $[a, b]$. -/
def bisectionInterval (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 =>
    let lr := bisectionInterval f a b n
    let m := (lr.1 + lr.2) / 2
    @ite _ ((f lr.1 ≤ 0 ∧ 0 ≤ f m) ∨ (0 ≤ f lr.1 ∧ f m ≤ 0))
      (Classical.propDecidable _) (lr.1, m) (m, lr.2)

/-- Standard $n$-th midpoint iterate of `bisectionInterval`. -/
def bisectionMidpoint (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) : ℝ :=
  let lr := bisectionInterval f a b n
  (lr.1 + lr.2) / 2

private lemma bisectionInterval_invariant {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsigns : (f a ≤ 0 ∧ 0 ≤ f b) ∨ (0 ≤ f a ∧ f b ≤ 0)) (n : ℕ) :
    let lr := bisectionInterval f a b n
    a ≤ lr.1 ∧ lr.1 ≤ lr.2 ∧ lr.2 ≤ b ∧
      lr.2 - lr.1 = (b - a) / 2 ^ n ∧
      ((f lr.1 ≤ 0 ∧ 0 ≤ f lr.2) ∨ (0 ≤ f lr.1 ∧ f lr.2 ≤ 0)) := by
  induction n with
  | zero =>
    dsimp only [bisectionInterval]
    exact ⟨le_rfl, hab, le_rfl, by simp, hsigns⟩
  | succ n ih =>
    rcases ih with ⟨hal, hlr, hrb, hlen, hopp⟩
    dsimp only [bisectionInterval]
    set lr := bisectionInterval f a b n
    set m := (lr.1 + lr.2) / 2
    have hlm : lr.1 ≤ m := by dsimp [m]; linarith
    have hmr : m ≤ lr.2 := by dsimp [m]; linarith
    split_ifs with hc
    · refine ⟨hal, hlm, hmr.trans hrb, ?_, hc⟩
      rw [pow_succ, ← div_div, ← hlen]; dsimp [m]; linarith
    · refine ⟨hal.trans hlm, hmr, hrb, ?_, ?_⟩
      · rw [pow_succ, ← div_div, ← hlen]; dsimp [m]; linarith
      · rcases hopp with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · have hm : f m < 0 := lt_of_not_ge fun h ↦ hc (Or.inl ⟨hl, h⟩)
          exact Or.inl ⟨hm.le, hr⟩
        · have hm : 0 < f m := lt_of_not_ge fun h ↦ hc (Or.inr ⟨hl, h⟩)
          exact Or.inr ⟨hm.le, hr⟩

/-- At step $n$, the midpoint bisection iterate lies within $(b - a) / 2^{n + 1}$ of
`bisectionSearch f a b`. -/
theorem abs_bisectionMidpoint_sub_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hsigns : (f a ≤ 0 ∧ 0 ≤ f b) ∨ (0 ≤ f a ∧ f b ≤ 0))
    (huniq : ∃! x ∈ Set.Icc a b, f x = 0) (n : ℕ) :
    |bisectionMidpoint f a b n - bisectionSearch f a b| ≤ (b - a) / 2 ^ (n + 1) := by
  obtain ⟨hal, hlr, hrb, hlen, hopp⟩ := bisectionInterval_invariant hab hsigns n
  set lr := bisectionInterval f a b n
  have hsub : Set.Icc lr.1 lr.2 ⊆ Set.Icc a b := fun y hy ↦ ⟨hal.trans hy.1, hy.2.trans hrb⟩
  have hcont' : ContinuousOn f (Set.Icc lr.1 lr.2) := hcont.mono hsub
  obtain ⟨x, hx_mem, hx_eq⟩ : ∃ x ∈ Set.Icc lr.1 lr.2, f x = 0 := by
    rcases hopp with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact intermediate_value_Icc hlr hcont' ⟨hl, hr⟩
    · exact intermediate_value_Icc' hlr hcont' ⟨hr, hl⟩
  have hx_bs : x = bisectionSearch f a b :=
    (bisectionSearch_spec huniq).2.2 x (hsub hx_mem) hx_eq
  rw [← hx_bs, bisectionMidpoint]
  change |(lr.1 + lr.2) / 2 - x| ≤ (b - a) / 2 ^ (n + 1)
  rw [abs_le, pow_succ, ← div_div, ← hlen]
  have hx1 := hx_mem.1
  have hx2 := hx_mem.2
  constructor <;> linarith

/-- Geometric convergence of the standard midpoint bisection iterates to `bisectionSearch f a b`. -/
theorem tendsto_bisectionMidpoint {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hsigns : (f a ≤ 0 ∧ 0 ≤ f b) ∨ (0 ≤ f a ∧ f b ≤ 0))
    (huniq : ∃! x ∈ Set.Icc a b, f x = 0) :
    Tendsto (bisectionMidpoint f a b) atTop (𝓝 (bisectionSearch f a b)) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ ↦ (b - a) / 2 ^ (n + 1)) atTop (𝓝 0) := by
    have hm : Tendsto (fun n : ℕ ↦ ((b - a) / 2) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using hpow.const_mul ((b - a) / 2)
    refine hm.congr fun n ↦ ?_
    rw [pow_succ, one_div_pow]; field_simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (abs_bisectionMidpoint_sub_le hab hcont hsigns huniq n) ?_
  have hNn := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (sub_nonneg.mpr hab) (pow_nonneg zero_le_two _))] at hNn
  exact hNn

end Papers.arxiv_2602_24225

end
