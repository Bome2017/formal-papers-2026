module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramachandran Anantharaman, Renato Vizuete,
   Julien M. Hendrickx and Alexandre Mauroy, "Identification of Nonlinear Acyclic Networks in
   Continuous Time from Nonzero Initial Conditions and Full Excitations", arXiv:2603.03943,
   https://arxiv.org/abs/2603.03943. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Analytic.IntervalIntegral

/-!
# Analytic Function Classes and Shift-Invariance for Nonlinear Network Identification

Formalization of the analytic function classes $\mathcal{F}_Z$ (`IsZeroAnalytic`) and
$\mathcal{F}_{Z,NL}$ (`IsPureNonlinearAnalytic`), analyticity of primitives from `0`, and the
shift-invariance and one-function identifiability lemmas from
`main.tex` (`arXiv:2603.03943`).

## Main declarations

* `Papers.arxiv_2603_03943.IsZeroAnalytic`: predicate for entire real-analytic functions `ℝ → ℝ`
  vanishing at `0`, with accessors (`analyticOnNhd`, `map_zero`, `continuous`, `differentiable`,
  `contDiff`, `deriv`), closure lemmas, and `IsZeroAnalytic.not_const_of_ne_zero`.
* `Papers.arxiv_2603_03943.IsPureNonlinearAnalytic`: predicate for functions in `IsZeroAnalytic`
with
  at least one nonzero Taylor coefficient of order `n > 1`, with characterizations
  `isPureNonlinearAnalytic_iff_not_linear` and `isPureNonlinearAnalytic_iff_not_deriv_const`.
* `Papers.arxiv_2603_03943.analyticOnNhd_primitive_zero`: entire analyticity of `t ↦ ∫ τ in 0..t,
h τ`
  whenever `h` is entire real-analytic.
* `Papers.arxiv_2603_03943.eqOn_of_comp_add_eq`: general shift-invariance dichotomy on a
preconnected
  set for continuous maps agreeing at a basepoint.
* `Papers.arxiv_2603_03943.identification_one_function`: specialization to analytic maps
  `(Fin m → ℝ) → ℝ` vanishing at `0`.
* `Papers.arxiv_2603_03943.eq_of_comp_add_mul_eq_nonneg`: scaled-time shift-invariance dichotomy
for
  continuous families vanishing at `t = 0`.

## Source correspondence

* `main.tex` (`arXiv:2603.03943`):
  - Class $\mathcal{F}_Z$: `Papers.arxiv_2603_03943.IsZeroAnalytic`
  - Class $\mathcal{F}_{Z,NL}$: `Papers.arxiv_2603_03943.IsPureNonlinearAnalytic`
  - Analyticity of primitives: `Papers.arxiv_2603_03943.analyticOnNhd_primitive_zero`
  - `\label{lemma:identification_one_function}`: `Papers.arxiv_2603_03943.eqOn_of_comp_add_eq`,
    `Papers.arxiv_2603_03943.identification_one_function`,
    `Papers.arxiv_2603_03943.eq_of_comp_add_mul_eq_nonneg`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03943

open Set Filter Topology
open scoped Interval

/-! ### 1. Zero-vanishing entire analytic functions -/

/-- A function `f : ℝ → ℝ` belongs to the class of zero-vanishing entire analytic functions if it
is real-analytic on all of `ℝ` and satisfies `f 0 = 0`. -/
def IsZeroAnalytic (f : ℝ → ℝ) : Prop :=
  AnalyticOnNhd ℝ f Set.univ ∧ f 0 = 0

/-- Definitional unfolding of `IsZeroAnalytic`. -/
theorem isZeroAnalytic_def (f : ℝ → ℝ) :
    IsZeroAnalytic f = (AnalyticOnNhd ℝ f Set.univ ∧ f 0 = 0) :=
  rfl

/-- Characterization of `IsZeroAnalytic`. -/
@[simp, grind =]
theorem isZeroAnalytic_iff {f : ℝ → ℝ} :
    IsZeroAnalytic f ↔ AnalyticOnNhd ℝ f Set.univ ∧ f 0 = 0 :=
  Iff.rfl

/-- A function in `IsZeroAnalytic` is real-analytic on all of `ℝ`. -/
theorem IsZeroAnalytic.analyticOnNhd {f : ℝ → ℝ} (hf : IsZeroAnalytic f) :
    AnalyticOnNhd ℝ f Set.univ :=
  hf.1

/-- A function in `IsZeroAnalytic` vanishes at `0`. -/
theorem IsZeroAnalytic.map_zero {f : ℝ → ℝ} (hf : IsZeroAnalytic f) : f 0 = 0 :=
  hf.2

/-- Every function in `IsZeroAnalytic` is continuous on `ℝ`. -/
theorem IsZeroAnalytic.continuous {f : ℝ → ℝ} (hf : IsZeroAnalytic f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x ↦ (hf.analyticOnNhd x (Set.mem_univ x)).continuousAt

/-- Every function in `IsZeroAnalytic` is differentiable on `ℝ`. -/
theorem IsZeroAnalytic.differentiable {f : ℝ → ℝ} (hf : IsZeroAnalytic f) : Differentiable ℝ f :=
  fun x ↦ (hf.analyticOnNhd x (Set.mem_univ x)).differentiableAt

/-- Every function in `IsZeroAnalytic` is smooth (`ContDiff ℝ ⊤`). -/
theorem IsZeroAnalytic.contDiff {f : ℝ → ℝ} (hf : IsZeroAnalytic f) : ContDiff ℝ ⊤ f :=
  hf.analyticOnNhd.contDiff

/-- The derivative of a function in `IsZeroAnalytic` is real-analytic on all of `ℝ`. -/
theorem IsZeroAnalytic.deriv {f : ℝ → ℝ} (hf : IsZeroAnalytic f) :
    AnalyticOnNhd ℝ (deriv f) Set.univ :=
  hf.analyticOnNhd.deriv

/-- The zero function belongs to `IsZeroAnalytic`. -/
theorem isZeroAnalytic_zero : IsZeroAnalytic 0 :=
  ⟨analyticOnNhd_const, rfl⟩

/-- `IsZeroAnalytic` is closed under pointwise addition. -/
theorem IsZeroAnalytic.add {f g : ℝ → ℝ} (hf : IsZeroAnalytic f) (hg : IsZeroAnalytic g) :
    IsZeroAnalytic (f + g) :=
  ⟨hf.analyticOnNhd.add hg.analyticOnNhd, by simp [hf.map_zero, hg.map_zero]⟩

/-- `IsZeroAnalytic` is closed under pointwise negation. -/
theorem IsZeroAnalytic.neg {f : ℝ → ℝ} (hf : IsZeroAnalytic f) : IsZeroAnalytic (-f) :=
  ⟨hf.analyticOnNhd.neg, by simp [hf.map_zero]⟩

/-- `IsZeroAnalytic` is closed under pointwise subtraction. -/
theorem IsZeroAnalytic.sub {f g : ℝ → ℝ} (hf : IsZeroAnalytic f) (hg : IsZeroAnalytic g) :
    IsZeroAnalytic (f - g) :=
  ⟨hf.analyticOnNhd.sub hg.analyticOnNhd, by simp [hf.map_zero, hg.map_zero]⟩

/-- `IsZeroAnalytic` is closed under scalar multiplication. -/
theorem IsZeroAnalytic.smul {f : ℝ → ℝ} (hf : IsZeroAnalytic f) (c : ℝ) :
    IsZeroAnalytic (c • f) :=
  ⟨(analyticOnNhd_const (v := c)).smul hf.analyticOnNhd, by simp [hf.map_zero]⟩

/-- `IsZeroAnalytic` is closed under left multiplication by a constant. -/
theorem IsZeroAnalytic.const_mul {f : ℝ → ℝ} (hf : IsZeroAnalytic f) (c : ℝ) :
    IsZeroAnalytic (fun x ↦ c * f x) :=
  hf.smul c

/-- The identity function belongs to `IsZeroAnalytic`. -/
theorem isZeroAnalytic_id : IsZeroAnalytic id :=
  ⟨analyticOnNhd_id, rfl⟩

/-- Positive-exponent monomials `x ↦ x ^ (n + 1)` belong to `IsZeroAnalytic`. -/
theorem isZeroAnalytic_pow_succ (n : ℕ) : IsZeroAnalytic (fun x ↦ x ^ (n + 1)) :=
  ⟨analyticOnNhd_id.pow (n + 1), zero_pow (Nat.succ_ne_zero n)⟩

/-- `Real.sin` belongs to `IsZeroAnalytic`. -/
theorem isZeroAnalytic_sin : IsZeroAnalytic Real.sin :=
  ⟨Real.analyticOnNhd_sin, Real.sin_zero⟩

/-- `IsZeroAnalytic` is closed under composition. -/
theorem IsZeroAnalytic.comp {f g : ℝ → ℝ} (hf : IsZeroAnalytic f) (hg : IsZeroAnalytic g) :
    IsZeroAnalytic (f ∘ g) :=
  ⟨hf.analyticOnNhd.comp hg.analyticOnNhd (Set.mapsTo_univ g _), by
    simp only [Function.comp_apply, hg.map_zero, hf.map_zero]⟩

/-- Any nonzero function in `IsZeroAnalytic` is nonconstant. -/
theorem IsZeroAnalytic.not_const_of_ne_zero {f : ℝ → ℝ} (hf : IsZeroAnalytic f) (hf0 : f ≠ 0) :
    ¬ ∃ c : ℝ, ∀ x, f x = c := by
  rintro ⟨c, hc⟩
  apply hf0
  ext x
  have hc0 : c = 0 := (hc 0).symm.trans hf.map_zero
  simp [hc x, hc0]

/-! ### 2. Purely nonlinear zero-vanishing analytic functions -/

/-- A function `f : ℝ → ℝ` belongs to the class of purely nonlinear zero-vanishing entire
analytic functions if `IsZeroAnalytic f` holds and its Taylor expansion at `0` has at least one
nonzero coefficient of order `n > 1`. -/
def IsPureNonlinearAnalytic (f : ℝ → ℝ) : Prop :=
  IsZeroAnalytic f ∧ ∃ n : ℕ, 1 < n ∧ iteratedDeriv n f 0 ≠ 0

/-- Definitional unfolding of `IsPureNonlinearAnalytic`. -/
theorem isPureNonlinearAnalytic_def (f : ℝ → ℝ) :
    IsPureNonlinearAnalytic f =
      (IsZeroAnalytic f ∧ ∃ n : ℕ, 1 < n ∧ iteratedDeriv n f 0 ≠ 0) :=
  rfl

/-- Characterization of `IsPureNonlinearAnalytic`. -/
@[simp, grind =]
theorem isPureNonlinearAnalytic_iff {f : ℝ → ℝ} :
    IsPureNonlinearAnalytic f ↔ IsZeroAnalytic f ∧ ∃ n : ℕ, 1 < n ∧ iteratedDeriv n f 0 ≠ 0 :=
  Iff.rfl

/-- Every function in `IsPureNonlinearAnalytic` belongs to `IsZeroAnalytic`. -/
theorem IsPureNonlinearAnalytic.isZeroAnalytic {f : ℝ → ℝ} (hf : IsPureNonlinearAnalytic f) :
    IsZeroAnalytic f :=
  hf.1

/-- Every function in `IsPureNonlinearAnalytic` is real-analytic on all of `ℝ`. -/
theorem IsPureNonlinearAnalytic.analyticOnNhd {f : ℝ → ℝ} (hf : IsPureNonlinearAnalytic f) :
    AnalyticOnNhd ℝ f Set.univ :=
  hf.isZeroAnalytic.analyticOnNhd

/-- Every function in `IsPureNonlinearAnalytic` vanishes at `0`. -/
theorem IsPureNonlinearAnalytic.map_zero {f : ℝ → ℝ} (hf : IsPureNonlinearAnalytic f) : f 0 = 0 :=
  hf.isZeroAnalytic.map_zero

private theorem iteratedDeriv_const_mul_id_eq_zero {c : ℝ} {n : ℕ} (hn : 1 < n) (x : ℝ) :
    iteratedDeriv n (fun z ↦ c * z) x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [iteratedDeriv_succ']
  have hderiv : deriv (fun z : ℝ ↦ c * z) = fun _ ↦ c := by
    ext z
    simp
  simp [hderiv, iteratedDeriv_const]

/-- A function `f` in `IsZeroAnalytic` belongs to `IsPureNonlinearAnalytic` if and only if it is
not linear (`fun x ↦ c * x`). -/
theorem isPureNonlinearAnalytic_iff_not_linear {f : ℝ → ℝ} (hf : IsZeroAnalytic f) :
    IsPureNonlinearAnalytic f ↔ ¬ ∃ c : ℝ, ∀ x, f x = c * x := by
  constructor
  · rintro ⟨_, n, hn, hdn⟩ ⟨c, hc⟩
    have hfun : f = fun z ↦ c * z := funext hc
    rw [hfun] at hdn
    exact hdn (iteratedDeriv_const_mul_id_eq_zero hn 0)
  · intro hnotlin
    refine ⟨hf, ?_⟩
    by_contra hvan
    push Not at hvan
    apply hnotlin
    refine ⟨deriv f 0, fun x ↦ ?_⟩
    set g : ℝ → ℝ := fun z ↦ f z - deriv f 0 * z
    have hg_an : AnalyticOnNhd ℝ g Set.univ :=
      hf.analyticOnNhd.sub (analyticOnNhd_const.mul analyticOnNhd_id)
    have hderiv_all : ∀ k : ℕ, iteratedDeriv k g 0 = 0 := by
      intro k
      have hcd_f : ContDiffAt ℝ k f 0 :=
        (hf.analyticOnNhd 0 (Set.mem_univ 0)).contDiffAt
      have hcd_lin : ContDiffAt ℝ k (fun z : ℝ ↦ deriv f 0 * z) 0 :=
        ((analyticAt_const (v := deriv f 0)).mul analyticAt_id).contDiffAt
      rw [show g = fun z ↦ f z - deriv f 0 * z from rfl, iteratedDeriv_fun_sub hcd_f hcd_lin]
      rcases k with _ | _ | k
      · simp [hf.map_zero]
      · simp
      · have hk1 : 1 < k + 2 := by omega
        rw [hvan (k + 2) hk1, iteratedDeriv_const_mul_id_eq_zero hk1 0, sub_zero]
    have horder : analyticOrderAt g 0 = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg_an 0 (Set.mem_univ 0))]
      intro i _
      exact hderiv_all i
    have hg_zero : g = 0 :=
      (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (0 : ℝ) fun z ↦
        hg_an z (Set.mem_univ z)).mp horder
    exact sub_eq_zero.mp (congrFun hg_zero x)

/-- A function `f` in `IsZeroAnalytic` belongs to `IsPureNonlinearAnalytic` if and only if its
derivative is not constant. -/
theorem isPureNonlinearAnalytic_iff_not_deriv_const {f : ℝ → ℝ} (hf : IsZeroAnalytic f) :
    IsPureNonlinearAnalytic f ↔ ¬ ∃ c : ℝ, ∀ x, deriv f x = c := by
  rw [isPureNonlinearAnalytic_iff_not_linear hf]
  refine not_congr ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun x ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun x ↦ ?_⟩⟩
  · have hfun : f = fun z ↦ c * z := funext hc
    simp [hfun]
  · set g : ℝ → ℝ := fun z ↦ f z - c * z
    have hgd : ∀ z, deriv g z = 0 := fun z ↦ by
      have hfd : DifferentiableAt ℝ f z := hf.differentiable z
      have hld : DifferentiableAt ℝ (fun w : ℝ ↦ c * w) z := differentiableAt_id.const_mul c
      rw [show g = fun w ↦ f w - c * w from rfl, deriv_fun_sub hfd hld]
      simp [hc z]
    have hgc : g x = g 0 := is_const_of_deriv_eq_zero (fun z ↦ by
      exact (hf.differentiable z).sub (differentiableAt_id.const_mul c)) hgd x 0
    have hg0 : g 0 = 0 := by simp [g, hf.map_zero]
    exact sub_eq_zero.mp (hgc.trans hg0)

/-- Every function in `IsPureNonlinearAnalytic` is nonzero. -/
theorem IsPureNonlinearAnalytic.ne_zero {f : ℝ → ℝ} (hf : IsPureNonlinearAnalytic f) : f ≠ 0 := by
  intro h0
  obtain ⟨n, _, hdn⟩ := hf.2
  rw [h0, iteratedDeriv_const_zero] at hdn
  exact hdn rfl

/-- The derivative of a function in `IsPureNonlinearAnalytic` is nonconstant. -/
theorem IsPureNonlinearAnalytic.not_deriv_const {f : ℝ → ℝ} (hf : IsPureNonlinearAnalytic f) :
    ¬ ∃ c : ℝ, ∀ x, deriv f x = c :=
  (isPureNonlinearAnalytic_iff_not_deriv_const hf.isZeroAnalytic).mp hf

/-- Scaling a function in `IsPureNonlinearAnalytic` by a nonzero scalar preserves
`IsPureNonlinearAnalytic`. -/
theorem IsPureNonlinearAnalytic.const_smul {f : ℝ → ℝ} (hf : IsPureNonlinearAnalytic f)
    {c : ℝ} (hc : c ≠ 0) : IsPureNonlinearAnalytic (fun x ↦ c * f x) := by
  refine ⟨hf.isZeroAnalytic.const_mul c, ?_⟩
  obtain ⟨n, hn, hdn⟩ := hf.2
  refine ⟨n, hn, ?_⟩
  rw [iteratedDeriv_const_mul_field]
  exact mul_ne_zero hc hdn

/-- A function in `IsPureNonlinearAnalytic` has nonconstant derivative witnessed by two points. -/
theorem IsPureNonlinearAnalytic.exists_deriv_ne {f : ℝ → ℝ} (hf : IsPureNonlinearAnalytic f) :
    ∃ a b : ℝ, deriv f a ≠ deriv f b := by
  by_contra hconst
  push Not at hconst
  exact hf.not_deriv_const ⟨deriv f 0, fun x ↦ hconst x 0⟩

/-! ### 3. Analyticity of primitives -/

/-- If `h : ℝ → ℝ` is real-analytic on all of `ℝ`, then its zero-based primitive
`t ↦ ∫ τ in (0 : ℝ)..t, h τ` is also real-analytic on all of `ℝ`. -/
theorem analyticOnNhd_primitive_zero {h : ℝ → ℝ} (hh : AnalyticOnNhd ℝ h Set.univ) :
    AnalyticOnNhd ℝ (fun t ↦ ∫ τ in (0 : ℝ)..t, h τ) Set.univ := by
  intro x _
  have hcont : Continuous h :=
    continuous_iff_continuousAt.mpr fun y ↦ (hh y (Set.mem_univ y)).continuousAt
  let L : ℝ → ℝ →L[ℝ] ℝ := fun s ↦ s • ContinuousLinearMap.id ℝ ℝ
  have hL_cont : Continuous L := by fun_prop
  have hL1 : ∀ᵐ s, s ∈ Ι (0 : ℝ) 1 → ‖L s‖ ≤ 1 := .of_forall fun s hs ↦ by
    rw [Set.uIoc_of_le zero_le_one] at hs
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    simp only [L, FunLike.coe_smul, ContinuousLinearMap.id_apply, Pi.smul_apply,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, one_mul]
    exact mul_le_of_le_one_left (abs_nonneg v) (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
  have hint_an : AnalyticAt ℝ (fun z ↦ ∫ s in (0 : ℝ)..1, h (x + L s (z - x))) x :=
    (hh x (Set.mem_univ x)).intervalIntegral_comp hL_cont.aestronglyMeasurable hL1
  have h_an : AnalyticAt ℝ
      (fun z ↦ (∫ τ in (0 : ℝ)..x, h τ) + (z - x) * ∫ s in (0 : ℝ)..1, h (x + L s (z - x)))
      x :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul hint_an)
  refine h_an.congr (.of_forall fun z ↦ ?_)
  have hL_eq : ∀ s : ℝ, h (x + L s (z - x)) = h (x + (z - x) * s) := fun s ↦ by
    simp [L, mul_comm]
  simp_rw [hL_eq]
  rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero, mul_one,
    add_sub_cancel, intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x z)]

/-! ### 4. Shift-invariance and one-function identifiability -/

private theorem const_of_forall_add_mem_Icc {β : Type*} {f : ℝ → β} {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) δ, ∀ z : ℝ, f (z + t) = f z) :
    ∃ c : β, ∀ x : ℝ, f x = c := by
  have hsymm : ∀ t ∈ Set.Icc (-δ) δ, ∀ z : ℝ, f (z + t) = f z := by
    intro t ht z
    rcases le_total 0 t with ht0 | ht0
    · exact hf t ⟨ht0, ht.2⟩ z
    · exact (hf (-t) ⟨neg_nonneg.mpr ht0, neg_le.mpr ht.1⟩ (z + t)).symm.trans (by ring_nf)
  refine ⟨f 0, fun x ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (|x| / δ)
  have hn_pos : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg x) hδ.le) hn
  set t : ℝ := x / n
  have ht_mem : t ∈ Set.Icc (-δ) δ := by
    rw [Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos, mul_comm]
    exact ((div_lt_iff₀ hδ).mp hn).le
  have hstep : ∀ k : ℕ, f (k * t) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, hsymm t ht_mem (k * t), ih]
  have hxn : (n : ℝ) * t = x := mul_div_cancel₀ x hn_pos.ne'
  simpa [hxn] using hstep n

/-- **General shift-invariance dichotomy**: if two continuous maps `g, g' : Y → ℝ` on a
preconnected set `S` agree at some basepoint `y₀ ∈ S`, and `f (x + g y) = f (x + g' y)` for all
`x : ℝ` and `y ∈ S`, then either `g` and `g'` agree on all of `S` or `f` is constant. -/
theorem eqOn_of_comp_add_eq {Y β : Type*} [TopologicalSpace Y] {S : Set Y}
    (hS : IsPreconnected S) {y₀ : Y} (hy₀ : y₀ ∈ S) {f : ℝ → β} {g g' : Y → ℝ}
    (hg : ContinuousOn g S) (hg' : ContinuousOn g' S) (h0 : g y₀ = g' y₀)
    (hcomp : ∀ (x : ℝ), ∀ y ∈ S, f (x + g y) = f (x + g' y)) :
    (∀ y ∈ S, g y = g' y) ∨ ∃ c : β, ∀ x : ℝ, f x = c := by
  by_cases heq : ∀ y ∈ S, g y = g' y
  · exact Or.inl heq
  push Not at heq
  obtain ⟨y₁, hy₁, hne⟩ := heq
  right
  let d : Y → ℝ := fun y ↦ g y - g' y
  have hd_cont : ContinuousOn d S := hg.sub hg'
  have hd_pre : IsPreconnected (d '' S) := hS.image d hd_cont
  have h0_mem : (0 : ℝ) ∈ d '' S := ⟨y₀, hy₀, sub_eq_zero.mpr h0⟩
  have h1_mem : d y₁ ∈ d '' S := ⟨y₁, hy₁, rfl⟩
  have hshift : ∀ t ∈ d '' S, ∀ z : ℝ, f (z + t) = f z := by
    rintro t ⟨y, hy, rfl⟩ z
    have hc := hcomp (z - g' y) y hy
    rwa [show z - g' y + g y = z + (g y - g' y) by ring,
      show z - g' y + g' y = z by ring] at hc
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hne) with hlt | hgt
  · have hsub : Set.Icc (d y₁) 0 ⊆ d '' S := hd_pre.Icc_subset h1_mem h0_mem
    refine const_of_forall_add_mem_Icc (neg_pos.mpr hlt) fun t ht z ↦ ?_
    have hneg : -t ∈ d '' S := hsub ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (hshift (-t) hneg (z + t)).symm.trans (by ring_nf)
  · have hsub : Set.Icc 0 (d y₁) ⊆ d '' S := hd_pre.Icc_subset h0_mem h1_mem
    exact const_of_forall_add_mem_Icc hgt fun t ht z ↦ hshift t (hsub ht) z

/-- **One-function identifiability lemma**: if
`g, g' : (Fin m → ℝ) → ℝ` are entire real-analytic with `g 0 = g' 0 = 0`, and
`f (x + g y) = f (x + g' y)` for all `x : ℝ` and `y : Fin m → ℝ`, then either `g = g'` or `f` is
constant. -/
theorem identification_one_function {m : ℕ} {f : ℝ → ℝ} {g g' : (Fin m → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hg' : AnalyticOnNhd ℝ g' Set.univ)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0)
    (hcomp : ∀ (x : ℝ) (y : Fin m → ℝ), f (x + g y) = f (x + g' y)) :
    g = g' ∨ ∃ c : ℝ, ∀ x : ℝ, f x = c := by
  have h := eqOn_of_comp_add_eq (S := Set.univ) isPreconnected_univ (Set.mem_univ (0 : Fin m → ℝ))
    hg.continuousOn hg'.continuousOn (hg0.trans hg'0.symm) fun x y _ ↦ hcomp x y
  rcases h with heq | hconst
  · exact Or.inl (funext fun y ↦ heq y (Set.mem_univ y))
  · exact Or.inr hconst

/-- **Scaled-time shift-invariance dichotomy**: if `g, g' : Y → ℝ → ℝ` are continuous in time,
agree at `t = 0`, and satisfy `f (g y t + u * t) = f (g' y t + u * t)` for all `u : ℝ`, `y : Y`,
and `0 ≤ t`, then either `g y t = g' y t` for all `y` and `0 ≤ t`, or `f` is constant. -/
theorem eq_of_comp_add_mul_eq_nonneg {Y β : Type*} {f : ℝ → β} {g g' : Y → ℝ → ℝ}
    (hg : ∀ y, Continuous (g y)) (hg' : ∀ y, Continuous (g' y)) (h0 : ∀ y, g y 0 = g' y 0)
    (hcomp : ∀ (u : ℝ) (y : Y) (t : ℝ), 0 ≤ t → f (g y t + u * t) = f (g' y t + u * t)) :
    (∀ y (t : ℝ), 0 ≤ t → g y t = g' y t) ∨ ∃ c : β, ∀ x : ℝ, f x = c := by
  by_cases heq : ∀ y (t : ℝ), 0 ≤ t → g y t = g' y t
  · exact Or.inl heq
  push Not at heq
  obtain ⟨y, t₁, ht₁, hne⟩ := heq
  have hcomp_y : ∀ (x : ℝ), ∀ t ∈ Set.Ici (0 : ℝ), f (x + g y t) = f (x + g' y t) := by
    intro x t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rw [h0 y]
    · have hc := hcomp (x / t) y t ht
      rwa [div_mul_cancel₀ x ht_pos.ne', add_comm (g y t) x, add_comm (g' y t) x] at hc
  have hres := eqOn_of_comp_add_eq (S := Set.Ici (0 : ℝ)) (convex_Ici (0 : ℝ)).isPreconnected
    (Set.mem_Ici.mpr le_rfl) (hg y).continuousOn (hg' y).continuousOn (h0 y) hcomp_y
  rcases hres with hy_eq | hconst
  · exact False.elim (hne (hy_eq t₁ ht₁))
  · exact Or.inr hconst

end Papers.arxiv_2603_03943
