module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ram Massas, Michael Margaliot, "On the gain
   of entrainment in stable linear control systems with a nonlinear output", arXiv:2606.23149,
   https://arxiv.org/abs/2606.23149. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23149.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Matrix.Interlacing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Quadratic Output Functions and Frequency-Domain Analysis (`arXiv:2606.23149`)

This module formalizes Subsection II-C (Corollary 8, Proposition 9, Example 10, Proposition 11,
Remark 12, and Proposition 13) of:
* Ram Massas and Michael Margaliot, *"On the gain of entrainment in stable linear control systems
  with a nonlinear output"*, `arXiv:2606.23149`.

## Main results

* `cor_8_gainOfEntrainment_quadOutput_eq_integral` and
  `cor_8_gainOfEntrainment_quadOutput_eq_trace`: **Corollary 8** (`\label{prop:goe_var}`,
  Eqs. (16)–(17)), expressing $\mathrm{GOE}(v)$ for $h(z) = z^\top Q z$ as the weighted variance
  $\frac{1}{T}\int_0^T (\gamma^v(t) - e^{\bar v})^\top Q (\gamma^v(t) - e^{\bar v})\,dt$ and as
  $\mathrm{tr}(Q \Sigma^v)$.
* `gainOfEntrainment_quadOutput_pos_of_posDef_on_reachableSubmodule` and
  `gainOfEntrainment_quadOutput_neg_of_negDef_on_reachableSubmodule`: sign definiteness of
  $\mathrm{GOE}(v)$ for nonconstant periodic orbits when $Q$ is definite on the controllable
  subspace $\mathcal C = \mathrm{Matrix.reachableSubmodule}\,A\,B$.
* `isPeriodicOrbit_harmonicOrbit`, `orbitCovariance_harmonicControl`, and
  `prop_9_gainOfEntrainment_harmonicControl`: **Proposition 9** (`\label{prop:impulse}`, Eq. (20)),
  the frequency-domain spectral decomposition
  $\mathrm{GOE}(v) = \frac{1}{2}\sum_{k \in \mathbb K} (c^k)^\top
  \mathrm{Re}(G^*(\mathrm{i}k\omega) Q G(\mathrm{i}k\omega)) c^k$ for finite harmonic sums.
* `example_10_gainOfEntrainment_formula` and `example_10_gainOfEntrainment_pos`: **Example 10**,
  showing that a controllable system with an indefinite
  quadratic output $Q = \mathrm{diag}(1, -1)$ still satisfies $\mathrm{GOE}(v) > 0$.
* `prop_11_gainOfEntrainment_nonneg_iff_posSemidef_freqGainMatrix`: **Proposition 11**,
  characterizing $\mathrm{GOE}(v) \ge 0$ for synchronized-phase
  finite multi-harmonic controls (Eq. (19)) by positive semidefiniteness of
  $H(s) = \mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s))$ for all $s > 0$.
* `remark_12_quadOutput_transpose_mul_self` and
  `remark_12_singleHarmonic_gainOfEntrainment_eq_zero_iff`: **Remark 12**, characterizing vanishing
  $\mathrm{GOE}$ for $Q = M^\top M$ at frequency $s$ by $M G(\mathrm{i}s) = 0$.
* `exists_maxEigenpair_freqGainMatrix`, `prop_13_gainOfEntrainment_le_of_energy_constraint`,
  `prop_13_optimal_singleHarmonic_of_pos`, and `prop_13_optimal_const_of_nonpos`:
  **Proposition 13**, solving the energy-constrained $\mathrm{GOE}$
  maximization problem via the maximal frequency-direction eigenpair $(\omega^*, q^*)$ of
  $H(\omega)$.

All results are proved under standard Lean axioms.
-/

public section

open scoped Matrix Real Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2606_23149

variable {ι κ ℓ : Type*}

/-! ### Private Helpers -/

private lemma timeAverage_fun_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {z₁ z₂ : ℝ → E}
    (hz₁ : IntervalIntegrable z₁ volume 0 T) (hz₂ : IntervalIntegrable z₂ volume 0 T) :
    timeAverage T (fun t ↦ z₁ t + z₂ t) = timeAverage T z₁ + timeAverage T z₂ :=
  timeAverage_add hz₁ hz₂

private lemma timeAverage_fun_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {z₁ z₂ : ℝ → E}
    (hz₁ : IntervalIntegrable z₁ volume 0 T) (hz₂ : IntervalIntegrable z₂ volume 0 T) :
    timeAverage T (fun t ↦ z₁ t - z₂ t) = timeAverage T z₁ - timeAverage T z₂ :=
  timeAverage_sub hz₁ hz₂

private lemma timeAverage_fun_mul (T c : ℝ) (z : ℝ → ℝ) :
    timeAverage T (fun t ↦ c * z t) = c * timeAverage T z :=
  timeAverage_smul T c z

private lemma timeAverage_finset_sum {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (s : Finset α) (f : α → ℝ → E)
    (hf : ∀ a ∈ s, IntervalIntegrable (f a) volume 0 T) :
    timeAverage T (fun t ↦ ∑ a ∈ s, f a t) = ∑ a ∈ s, timeAverage T (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact timeAverage_zero (E := E) T
  | @insert a s ha ih =>
    have hfa : IntervalIntegrable (f a) volume 0 T := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, IntervalIntegrable (f b) volume 0 T :=
      fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hsum_int : IntervalIntegrable (fun t ↦ ∑ b ∈ s, f b t) volume 0 T := by
      have h1 := IntervalIntegrable.sum s hfs
      convert h1 using 1
      ext t; simp
    have hrew : (fun t ↦ ∑ b ∈ insert a s, f b t) = fun t ↦ f a t + ∑ b ∈ s, f b t := by
      funext t; exact Finset.sum_insert ha
    rw [hrew, timeAverage_fun_add hfa hsum_int, ih hfs, Finset.sum_insert ha]

private lemma intervalIntegral_sin_int_mul {m : ℤ} (hm : m ≠ 0) {ω : ℝ} (hω : 0 < ω) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.sin ((m : ℝ) * ω * t + φ) = 0 := by
  have hmω : (m : ℝ) * ω ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hm) hω.ne'
  let F : ℝ → ℝ := fun t ↦ -Real.cos ((m : ℝ) * ω * t + φ) / ((m : ℝ) * ω)
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / ω),
      HasDerivAt F (Real.sin ((m : ℝ) * ω * t + φ)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * ω * s + φ) ((m : ℝ) * ω) t := by
      simpa using ((hasDerivAt_id t).const_mul ((m : ℝ) * ω)).add_const φ
    have hcos := (Real.hasDerivAt_cos _).comp t hlin
    have hneg : HasDerivAt (fun s : ℝ ↦ -Real.cos ((m : ℝ) * ω * s + φ))
        (Real.sin ((m : ℝ) * ω * t + φ) * ((m : ℝ) * ω)) t := by
      simpa using hcos.fun_neg
    simpa [F, mul_div_cancel_right₀ _ hmω] using hneg.div_const ((m : ℝ) * ω)
  have hint : IntervalIntegrable (fun t ↦ Real.sin ((m : ℝ) * ω * t + φ)) volume 0
      (2 * Real.pi / ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have harg : (m : ℝ) * ω * (2 * Real.pi / ω) + φ = φ + (m : ℝ) * (2 * Real.pi) := by
    field_simp [hω.ne']; ring
  simp only [F, mul_zero, zero_add, harg, Real.cos_add_int_mul_two_pi, sub_self]

private lemma intervalIntegral_cos_int_mul {m : ℤ} (hm : m ≠ 0) {ω : ℝ} (hω : 0 < ω) (φ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), Real.cos ((m : ℝ) * ω * t + φ) = 0 := by
  have hmω : (m : ℝ) * ω ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hm) hω.ne'
  let F : ℝ → ℝ := fun t ↦ Real.sin ((m : ℝ) * ω * t + φ) / ((m : ℝ) * ω)
  have hF : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi / ω),
      HasDerivAt F (Real.cos ((m : ℝ) * ω * t + φ)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ (m : ℝ) * ω * s + φ) ((m : ℝ) * ω) t := by
      simpa using ((hasDerivAt_id t).const_mul ((m : ℝ) * ω)).add_const φ
    have hsin := (Real.hasDerivAt_sin _).comp t hlin
    simpa [F, mul_div_cancel_right₀ _ hmω] using hsin.div_const ((m : ℝ) * ω)
  have hint : IntervalIntegrable (fun t ↦ Real.cos ((m : ℝ) * ω * t + φ)) volume 0
      (2 * Real.pi / ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
  have harg : (m : ℝ) * ω * (2 * Real.pi / ω) + φ = φ + (m : ℝ) * (2 * Real.pi) := by
    field_simp [hω.ne']; ring
  simp only [F, mul_zero, zero_add, harg, Real.sin_add_int_mul_two_pi, sub_self]

private lemma timeAverage_sin_int_mul {m : ℤ} (hm : m ≠ 0) {ω : ℝ} (hω : 0 < ω) (φ : ℝ) :
    timeAverage (2 * Real.pi / ω) (fun t ↦ Real.sin ((m : ℝ) * ω * t + φ)) = 0 := by
  rw [timeAverage_real_eq, intervalIntegral_sin_int_mul hm hω φ, mul_zero]

private lemma timeAverage_cos_int_mul {m : ℤ} (hm : m ≠ 0) {ω : ℝ} (hω : 0 < ω) (φ : ℝ) :
    timeAverage (2 * Real.pi / ω) (fun t ↦ Real.cos ((m : ℝ) * ω * t + φ)) = 0 := by
  rw [timeAverage_real_eq, intervalIntegral_cos_int_mul hm hω φ, mul_zero]

private lemma timeAverage_trig_comb {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_zero : ∀ {m : ℤ}, m ≠ 0 → ∀ {ω : ℝ}, 0 < ω → ∀ φ : ℝ,
      timeAverage (2 * Real.pi / ω) (fun t ↦ g ((m : ℝ) * ω * t + φ)) = 0)
    {ω : ℝ} (hω : 0 < ω) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (ηk ηl σ : ℝ) :
    timeAverage (2 * Real.pi / ω)
      (fun t ↦ (1 / 2 : ℝ) * g (((k : ℝ) * ω * t + ηk) - ((l : ℝ) * ω * t + ηl)) +
        σ * ((1 / 2 : ℝ) * g (((k : ℝ) * ω * t + ηk) + ((l : ℝ) * ω * t + ηl)))) =
      if k = l then (1 / 2 : ℝ) * g (ηk - ηl) else 0 := by
  have hT : 2 * Real.pi / ω ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω.ne'
  have hadd_ne : ((k : ℤ) + (l : ℤ)) ≠ 0 := by omega
  have hrew : (fun t ↦ (1 / 2 : ℝ) * g (((k : ℝ) * ω * t + ηk) - ((l : ℝ) * ω * t + ηl)) +
        σ * ((1 / 2 : ℝ) * g (((k : ℝ) * ω * t + ηk) + ((l : ℝ) * ω * t + ηl)))) =
      fun t ↦ (1 / 2 : ℝ) * g ((((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * ω * t + (ηk - ηl)) +
        (σ * (1 / 2 : ℝ)) * g ((((k : ℤ) + (l : ℤ) : ℤ) : ℝ) * ω * t + (ηk + ηl)) := by
    funext t
    have h1 : (k : ℝ) * ω * t + ηk - ((l : ℝ) * ω * t + ηl) =
        (((k : ℤ) - (l : ℤ) : ℤ) : ℝ) * ω * t + (ηk - ηl) := by push_cast; ring
    have h2 : (k : ℝ) * ω * t + ηk + ((l : ℝ) * ω * t + ηl) =
        (((k : ℤ) + (l : ℤ) : ℤ) : ℝ) * ω * t + (ηk + ηl) := by push_cast; ring
    rw [h1, h2]; ring
  rw [hrew, timeAverage_fun_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    timeAverage_fun_mul, timeAverage_fun_mul,
    hg_zero hadd_ne hω (ηk + ηl), mul_zero, add_zero]
  split_ifs with hkl
  · subst hkl
    simp only [sub_self, Int.cast_zero, zero_mul, zero_add, timeAverage_const hT]
  · have hsub_ne : ((k : ℤ) - (l : ℤ)) ≠ 0 := by omega
    rw [hg_zero hsub_ne hω (ηk - ηl), mul_zero]

private lemma timeAverage_sin_mul_sin {ω : ℝ} (hω : 0 < ω) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (ηk ηl : ℝ) :
    timeAverage (2 * Real.pi / ω)
      (fun t ↦ Real.sin ((k : ℝ) * ω * t + ηk) * Real.sin ((l : ℝ) * ω * t + ηl)) =
      if k = l then (1 / 2 : ℝ) * Real.cos (ηk - ηl) else 0 := by
  have hfn : (fun t ↦ Real.sin ((k : ℝ) * ω * t + ηk) * Real.sin ((l : ℝ) * ω * t + ηl)) =
      fun t ↦ (1 / 2 : ℝ) * Real.cos (((k : ℝ) * ω * t + ηk) - ((l : ℝ) * ω * t + ηl)) +
        (-1 : ℝ) * ((1 / 2 : ℝ) *
          Real.cos (((k : ℝ) * ω * t + ηk) + ((l : ℝ) * ω * t + ηl))) := by
    funext t
    have h1 := Real.cos_sub ((k : ℝ) * ω * t + ηk) ((l : ℝ) * ω * t + ηl)
    have h2 := Real.cos_add ((k : ℝ) * ω * t + ηk) ((l : ℝ) * ω * t + ηl)
    linarith
  rw [hfn]
  exact timeAverage_trig_comb Real.continuous_cos timeAverage_cos_int_mul hω hk hl ηk ηl (-1)

private lemma timeAverage_cos_mul_cos {ω : ℝ} (hω : 0 < ω) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (ηk ηl : ℝ) :
    timeAverage (2 * Real.pi / ω)
      (fun t ↦ Real.cos ((k : ℝ) * ω * t + ηk) * Real.cos ((l : ℝ) * ω * t + ηl)) =
      if k = l then (1 / 2 : ℝ) * Real.cos (ηk - ηl) else 0 := by
  have hfn : (fun t ↦ Real.cos ((k : ℝ) * ω * t + ηk) * Real.cos ((l : ℝ) * ω * t + ηl)) =
      fun t ↦ (1 / 2 : ℝ) * Real.cos (((k : ℝ) * ω * t + ηk) - ((l : ℝ) * ω * t + ηl)) +
        (1 : ℝ) * ((1 / 2 : ℝ) *
          Real.cos (((k : ℝ) * ω * t + ηk) + ((l : ℝ) * ω * t + ηl))) := by
    funext t
    have h1 := Real.cos_sub ((k : ℝ) * ω * t + ηk) ((l : ℝ) * ω * t + ηl)
    have h2 := Real.cos_add ((k : ℝ) * ω * t + ηk) ((l : ℝ) * ω * t + ηl)
    linarith
  rw [hfn]
  exact timeAverage_trig_comb Real.continuous_cos timeAverage_cos_int_mul hω hk hl ηk ηl 1

private lemma timeAverage_sin_mul_cos {ω : ℝ} (hω : 0 < ω) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (ηk ηl : ℝ) :
    timeAverage (2 * Real.pi / ω)
      (fun t ↦ Real.sin ((k : ℝ) * ω * t + ηk) * Real.cos ((l : ℝ) * ω * t + ηl)) =
      if k = l then (1 / 2 : ℝ) * Real.sin (ηk - ηl) else 0 := by
  have hfn : (fun t ↦ Real.sin ((k : ℝ) * ω * t + ηk) * Real.cos ((l : ℝ) * ω * t + ηl)) =
      fun t ↦ (1 / 2 : ℝ) * Real.sin (((k : ℝ) * ω * t + ηk) - ((l : ℝ) * ω * t + ηl)) +
        (1 : ℝ) * ((1 / 2 : ℝ) *
          Real.sin (((k : ℝ) * ω * t + ηk) + ((l : ℝ) * ω * t + ηl))) := by
    funext t
    have h1 := Real.sin_sub ((k : ℝ) * ω * t + ηk) ((l : ℝ) * ω * t + ηl)
    have h2 := Real.sin_add ((k : ℝ) * ω * t + ηk) ((l : ℝ) * ω * t + ηl)
    linarith
  rw [hfn]
  exact timeAverage_trig_comb Real.continuous_sin timeAverage_sin_int_mul hω hk hl ηk ηl 1

/-! ### Subsection II-C: Quadratic Output Functions & Corollary 8 -/

/-- Expansion of a symmetric quadratic form $h(e + \eta) = (e + \eta)^\top Q (e + \eta)$
(`main.tex`, Subsection II-C). -/
theorem quadOutput_add_sub [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (e η : ι → ℝ) :
    quadOutput Q (e + η) =
      quadOutput Q e + 2 * dotProduct (Q.mulVec e) η + quadOutput Q η := by
  simp only [quadOutput_apply, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  have hsym : dotProduct e (Q.mulVec η) = dotProduct (Q.mulVec e) η := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hQ.eq]
  have hcomm : dotProduct η (Q.mulVec e) = dotProduct (Q.mulVec e) η := dotProduct_comm η _
  rw [hsym, hcomm]
  ring

/-- Difference form of `quadOutput_add_sub`:
$x^\top Q x - e^\top Q e = 2 (Q e)^\top (x - e) + (x - e)^\top Q (x - e)$. -/
theorem quadOutput_sub_quadOutput [Fintype ι] {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (x e : ι → ℝ) :
    quadOutput Q x - quadOutput Q e =
      2 * dotProduct (Q.mulVec e) (x - e) + quadOutput Q (x - e) := by
  have h := quadOutput_add_sub hQ e (x - e)
  rw [add_sub_cancel] at h
  linarith

/-- **Corollary 8, Eq. (16) (`\label{prop:goe_var}`, `main.tex`,
lines 1004–1014)**: for a quadratic output $h(z) = z^\top Q z$ with $Q = Q^\top$,
$$\mathrm{GOE}(v) = \frac{1}{T}\int_0^T (\gamma^v(t) - e^{\bar v})^\top Q
(\gamma^v(t) - e^{\bar v})\,dt.$$ -/
theorem cor_8_gainOfEntrainment_quadOutput_eq_integral [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {T : ℝ} (hT : T ≠ 0)
    {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T) :
    gainOfEntrainment A B (quadOutput Q) T v γ =
      timeAverage T (fun t ↦ quadOutput Q (γ t - avgEquilibrium A B T v)) := by
  set e : ι → ℝ := avgEquilibrium A B T v
  have hcont_sub : Continuous (fun t ↦ γ t - e) := hγ.continuous.sub continuous_const
  have hint_sub : IntervalIntegrable (fun t ↦ γ t - e) volume 0 T :=
    hcont_sub.intervalIntegrable 0 T
  have hcont_lin : Continuous (fun t ↦ 2 * dotProduct (Q.mulVec e) (γ t - e)) := by
    simp only [dotProduct]; fun_prop
  have hcont_quad : Continuous (fun t ↦ quadOutput Q (γ t - e)) := by
    simp only [quadOutput_apply, dotProduct, Matrix.mulVec]; fun_prop
  have hint_lin : IntervalIntegrable _ volume 0 T := hcont_lin.intervalIntegrable 0 T
  have hint_quad : IntervalIntegrable _ volume 0 T := hcont_quad.intervalIntegrable 0 T
  have hrew : (fun t ↦ quadOutput Q (γ t)) =
      (fun t ↦ (quadOutput Q e + 2 * dotProduct (Q.mulVec e) (γ t - e)) +
        quadOutput Q (γ t - e)) := by
    funext t
    have h := quadOutput_add_sub hQ e (γ t - e)
    rw [add_sub_cancel] at h
    exact h
  rw [gainOfEntrainment_def, hrew,
    timeAverage_fun_add (intervalIntegrable_const.add hint_lin) hint_quad,
    timeAverage_fun_add intervalIntegrable_const hint_lin,
    timeAverage_const hT]
  have hlin_zero : timeAverage T (fun t ↦ 2 * dotProduct (Q.mulVec e) (γ t - e)) = 0 := by
    rw [timeAverage_fun_mul, ← dotProduct_timeAverage (Q.mulVec e) T hint_sub,
      timeAverage_fun_sub (hγ.intervalIntegrable 0 T) intervalIntegrable_const,
      timeAverage_const hT, lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium hA hγ hv]
    simp [e]
  rw [hlin_zero, add_zero, add_sub_cancel_left]

/-- **Corollary 8, Eq. (17) (`\label{prop:goe_var}`, `main.tex`,
lines 1015–1021)**: for a quadratic output $h(z) = z^\top Q z$ with $Q = Q^\top$,
$$\mathrm{GOE}(v) = \mathrm{tr}(Q \Sigma^v).$$ -/
theorem cor_8_gainOfEntrainment_quadOutput_eq_trace [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {T : ℝ} (hT : T ≠ 0)
    {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T) :
    gainOfEntrainment A B (quadOutput Q) T v γ = (Q * orbitCovariance A B T v γ).trace := by
  rw [cor_8_gainOfEntrainment_quadOutput_eq_integral hA hQ hT hγ hv]
  set e : ι → ℝ := avgEquilibrium A B T v
  have hcont_sub : Continuous (fun t ↦ γ t - e) := hγ.continuous.sub continuous_const
  have hint_prod : ∀ i j : ι,
      IntervalIntegrable (fun t ↦ Q i j * ((γ t j - e j) * (γ t i - e i))) volume 0 T := by
    intro i j
    have hcont : Continuous (fun t ↦ Q i j * ((γ t j - e j) * (γ t i - e i))) := by
      have hi : Continuous (fun t ↦ γ t i - e i) := (continuous_apply i).comp hcont_sub
      have hj : Continuous (fun t ↦ γ t j - e j) := (continuous_apply j).comp hcont_sub
      exact continuous_const.mul (hj.mul hi)
    exact hcont.intervalIntegrable 0 T
  have hint_row : ∀ i : ι,
      IntervalIntegrable (fun t ↦ ∑ j : ι, Q i j * ((γ t j - e j) * (γ t i - e i))) volume 0 T :=
    fun i ↦ by
      have h1 := IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_prod i j
      convert h1 using 1
      ext t; simp
  have hpoint : (fun t ↦ quadOutput Q (γ t - e)) =
      fun t ↦ ∑ i : ι, ∑ j : ι, Q i j * ((γ t j - e j) * (γ t i - e i)) := by
    funext t
    simp only [quadOutput_apply, dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hpoint, timeAverage_finset_sum T Finset.univ
    (fun i t ↦ ∑ j : ι, Q i j * ((γ t j - e j) * (γ t i - e i))) (fun i _ ↦ hint_row i)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, orbitCovariance_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [timeAverage_finset_sum T Finset.univ
    (fun j t ↦ Q i j * ((γ t j - e j) * (γ t i - e i))) (fun j _ ↦ hint_prod i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact timeAverage_fun_mul T (Q i j) (fun t ↦ (γ t j - e j) * (γ t i - e i))

/-- **Controllable-subspace positivity criterion (`main.tex`, lines 1092–1096)**:
if $Q$ is positive definite on the controllable subspace $\mathcal C$, then $\mathrm{GOE}(v) > 0$
for every nonconstant periodic orbit $\gamma^v$. -/
theorem gainOfEntrainment_quadOutput_pos_of_posDef_on_reachableSubmodule
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {T : ℝ} (hT : 0 < T)
    {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (hpos : ∀ x ∈ Matrix.reachableSubmodule A B, x ≠ 0 → 0 < quadOutput Q x)
    (hnc : ¬ ∃ c : ι → ℝ, ∀ t : ℝ, γ t = c) :
    0 < gainOfEntrainment A B (quadOutput Q) T v γ := by
  rw [cor_8_gainOfEntrainment_quadOutput_eq_integral hA hQ hT.ne' hγ hv]
  set e : ι → ℝ := avgEquilibrium A B T v
  set f : ℝ → ℝ := fun t ↦ quadOutput Q (γ t - e)
  have hf_cont : Continuous f := by
    have hsub : Continuous (fun t ↦ γ t - e) := hγ.continuous.sub continuous_const
    simp only [f, quadOutput_apply, dotProduct, Matrix.mulVec]; fun_prop
  have hf_nonneg : ∀ t : ℝ, 0 ≤ f t := by
    intro t
    by_cases h0 : γ t - e = 0
    · simp [f, h0]
    · have hmem : γ t - e ∈ Matrix.reachableSubmodule A B :=
        Submodule.sub_mem _ (periodicOrbit_mem_reachableSubmodule hA hT hγ t)
          (avgEquilibrium_mem_reachableSubmodule hA B T v)
      exact (hpos (γ t - e) hmem h0).le
  have hex_ne : ∃ t₁ : ℝ, γ t₁ ≠ e := by
    by_contra hall
    push Not at hall
    exact hnc ⟨e, hall⟩
  obtain ⟨t₁, ht₁⟩ := hex_ne
  let t₀ : ℝ := t₁ - ⌊t₁ / T⌋ • T
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) T := by
    refine ⟨?_, ?_⟩
    · dsimp only [t₀]
      rw [zsmul_eq_mul, sub_nonneg]
      exact (le_div_iff₀ hT).1 (Int.floor_le (t₁ / T))
    · dsimp only [t₀]
      rw [zsmul_eq_mul, sub_le_iff_le_add]
      have h1 := (div_lt_iff₀ hT).1 (Int.lt_floor_add_one (t₁ / T))
      linarith
  have hγt₀ : γ t₀ = γ t₁ := by
    simpa [t₀, sub_eq_add_neg, ← neg_zsmul] using hγ.periodic.zsmul (-⌊t₁ / T⌋) t₁
  have hf_pos : 0 < f t₀ := by
    have hne : γ t₀ - e ≠ 0 := sub_ne_zero.2 (hγt₀ ▸ ht₁)
    have hmem : γ t₀ - e ∈ Matrix.reachableSubmodule A B :=
      Submodule.sub_mem _ (periodicOrbit_mem_reachableSubmodule hA hT hγ t₀)
        (avgEquilibrium_mem_reachableSubmodule hA B T v)
    exact hpos (γ t₀ - e) hmem hne
  have hint_pos : 0 < ∫ t in (0 : ℝ)..T, f t :=
    intervalIntegral.integral_pos hT hf_cont.continuousOn (fun t _ ↦ hf_nonneg t)
      ⟨t₀, ht₀_mem, hf_pos⟩
  rw [timeAverage_real_eq]
  exact mul_pos (one_div_pos.2 hT) hint_pos

/-- **Controllable-subspace negativity criterion (`main.tex`, lines 1092–1096)**:
if $Q$ is negative definite on the controllable subspace $\mathcal C$, then $\mathrm{GOE}(v) < 0$
for every nonconstant periodic orbit $\gamma^v$. -/
theorem gainOfEntrainment_quadOutput_neg_of_negDef_on_reachableSubmodule
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) {B : Matrix ι κ ℝ}
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {T : ℝ} (hT : 0 < T)
    {v : ℝ → (κ → ℝ)} {γ : ℝ → (ι → ℝ)}
    (hγ : IsPeriodicOrbit A B T v γ) (hv : IntervalIntegrable v volume 0 T)
    (hneg : ∀ x ∈ Matrix.reachableSubmodule A B, x ≠ 0 → quadOutput Q x < 0)
    (hnc : ¬ ∃ c : ι → ℝ, ∀ t : ℝ, γ t = c) :
    gainOfEntrainment A B (quadOutput Q) T v γ < 0 := by
  have hnegQ : (-Q).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, hQ.eq]
  have hpos : ∀ x ∈ Matrix.reachableSubmodule A B, x ≠ 0 → 0 < quadOutput (-Q) x := by
    intro x hx hne
    have h1 := hneg x hx hne
    simp only [quadOutput_apply, Matrix.neg_mulVec, dotProduct_neg] at h1 ⊢
    linarith
  have hgoe_pos := gainOfEntrainment_quadOutput_pos_of_posDef_on_reachableSubmodule
    hA hnegQ hT hγ hv hpos hnc
  have hgoe_neg :
      gainOfEntrainment A B (quadOutput (-Q)) T v γ =
        -gainOfEntrainment A B (quadOutput Q) T v γ := by
    rw [cor_8_gainOfEntrainment_quadOutput_eq_integral hA hnegQ hT.ne' hγ hv,
      cor_8_gainOfEntrainment_quadOutput_eq_integral hA hQ hT.ne' hγ hv]
    have hfun : (fun t ↦ quadOutput (-Q) (γ t - avgEquilibrium A B T v)) =
        fun t ↦ (-1 : ℝ) * quadOutput Q (γ t - avgEquilibrium A B T v) := by
      funext t
      simp only [quadOutput_apply, Matrix.neg_mulVec, dotProduct_neg, neg_one_mul]
    rw [hfun, timeAverage_fun_mul, neg_one_mul]
  linarith

/-! ### Subsubsection II-C.1: Frequency-Based Approach & Proposition 9 -/

private lemma aeval_charpoly_eq_det_sub [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (s : ℂ) :
    Polynomial.aeval s A.charpoly =
      (s • (1 : Matrix ι ι ℂ) - A.map Complex.ofRealHom).det := by
  rw [Matrix.charpoly]
  change (Polynomial.aeval s).toRingHom A.charmatrix.det = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.charmatrix_apply_eq]
  · simp [h]

/-- When $A$ is Hurwitz and $\mathrm{Re}(s) \ge 0$, the matrix $s I - A$ is invertible over
$\mathbb C$. -/
theorem isUnit_sub_of_isHurwitzStable [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit ((s • (1 : Matrix ι ι ℂ) - A.map Complex.ofRealHom).det) := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  have hroot : Polynomial.aeval s A.charpoly = 0 := by
    rw [aeval_charpoly_eq_det_sub, hdet]
  exact not_lt.2 hs (Matrix.isHurwitzStable_iff.1 hA s hroot)

/-- Transfer-matrix identity $(s I - A) G(s) = B$ for Hurwitz $A$ and $\mathrm{Re}(s) \ge 0$. -/
theorem mul_transferMatrix_of_isHurwitzStable [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ) {s : ℂ} (hs : 0 ≤ s.re) :
    (s • (1 : Matrix ι ι ℂ) - A.map Complex.ofRealHom) * transferMatrix A B s =
      B.map Complex.ofRealHom := by
  rw [transferMatrix_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_sub_of_isHurwitzStable hA hs), Matrix.one_mul]

/-- Real and imaginary parts of $(\mathrm{i}\omega I - A) G(\mathrm{i}\omega) = B$ applied to a
real input amplitude vector $c \in \mathbb R^m$. -/
theorem mul_transferMatrix_imagAxis [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ) (ω : ℝ) (c : κ → ℝ) :
    A.mulVec ((complexMatrixRe (transferMatrix A B (Complex.I * (ω : ℂ)))).mulVec c) +
        B.mulVec c =
      -ω • (complexMatrixIm (transferMatrix A B (Complex.I * (ω : ℂ)))).mulVec c ∧
    A.mulVec ((complexMatrixIm (transferMatrix A B (Complex.I * (ω : ℂ)))).mulVec c) =
      ω • (complexMatrixRe (transferMatrix A B (Complex.I * (ω : ℂ)))).mulVec c := by
  set G : Matrix ι κ ℂ := transferMatrix A B (Complex.I * (ω : ℂ))
  have hs : (0 : ℝ) ≤ (Complex.I * (ω : ℂ)).re := by simp
  have hmul : (Complex.I * (ω : ℂ)) • G - A.map Complex.ofRealHom * G =
      B.map Complex.ofRealHom := by
    have h1 := mul_transferMatrix_of_isHurwitzStable hA B hs
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul] at h1
    exact h1
  have hre_mat : ∀ i j,
      (A * complexMatrixRe G) i j + B i j = -ω * complexMatrixIm G i j := by
    intro i j
    have hent := congrArg Complex.re (congrFun (congrFun hmul i) j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.sub_re, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_sum, complexMatrixRe_apply, complexMatrixIm_apply,
      zero_mul, mul_zero, one_mul, sub_zero] at hent ⊢
    linarith
  have him_mat : ∀ i j,
      (A * complexMatrixIm G) i j = ω * complexMatrixRe G i j := by
    intro i j
    have hent := congrArg Complex.im (congrFun (congrFun hmul i) j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.sub_im, Complex.mul_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.im_sum, complexMatrixRe_apply, complexMatrixIm_apply,
      zero_mul, mul_zero, one_mul, sub_zero, add_zero] at hent ⊢
    linarith
  constructor
  · ext i
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    calc (A * complexMatrixRe G) i j * c j + B i j * c j
        = ((A * complexMatrixRe G) i j + B i j) * c j := by ring
      _ = (-ω * complexMatrixIm G i j) * c j := by rw [hre_mat i j]
      _ = -ω * (complexMatrixIm G i j * c j) := by ring
  · ext i
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [him_mat i j, mul_assoc]

/-- Trigonometric expansion of a single complex harmonic mode
$\mathrm{Im}(e^{\mathrm{i}(k\omega t + \eta_k)} G(\mathrm{i}k\omega)) c^k$. -/
theorem harmonicOrbit_eq_sin_cos [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (ω : ℝ) (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ)
    (k : ℕ) (t : ℝ) :
    (complexMatrixIm
      (Complex.exp (Complex.I * (((k : ℝ) * ω * t + η k : ℝ) : ℂ)) •
        transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (c k) =
      Real.sin ((k : ℝ) * ω * t + η k) •
        (complexMatrixRe (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (c k) +
      Real.cos ((k : ℝ) * ω * t + η k) •
        (complexMatrixIm (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (c k) := by
  set θ : ℝ := (k : ℝ) * ω * t + η k
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    complexMatrixIm_apply, complexMatrixRe_apply, Matrix.smul_apply, hexp,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.I_re, Complex.I_im]
  ring

/-- The multi-harmonic control `harmonicControl` is $T$-periodic with $T = 2\pi/\omega$. -/
theorem periodic_harmonicControl (vBar : κ → ℝ) (K : Finset ℕ) {ω : ℝ} (hω : ω ≠ 0)
    (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) :
    Function.Periodic (harmonicControl vBar K ω c η) (2 * Real.pi / ω) := by
  intro t
  simp only [harmonicControl_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : (k : ℝ) * ω * (t + 2 * Real.pi / ω) + η k =
      ((k : ℝ) * ω * t + η k) + (k : ℝ) * (2 * Real.pi) := by
    field_simp [hω]; ring
  rw [harg, Real.sin_add_nat_mul_two_pi]

/-- The multi-harmonic control `harmonicControl` is continuous. -/
theorem continuous_harmonicControl (vBar : κ → ℝ) (K : Finset ℕ) (ω : ℝ)
    (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) :
    Continuous (harmonicControl vBar K ω c η) := by
  rw [show harmonicControl vBar K ω c η =
      fun t ↦ vBar + ∑ k ∈ K, Real.sin ((k : ℝ) * ω * t + η k) • c k from
      funext (harmonicControl_def vBar K ω c η)]
  fun_prop

/-- The time average of `harmonicControl` over $[0, 2\pi/\omega]$ is $\bar v$. -/
theorem timeAverage_harmonicControl [Fintype κ] (vBar : κ → ℝ) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k) {ω : ℝ} (hω : 0 < ω) (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) :
    timeAverage (2 * Real.pi / ω) (harmonicControl vBar K ω c η) = vBar := by
  have hT : 2 * Real.pi / ω ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω.ne'
  have hrew : harmonicControl vBar K ω c η =
      fun t ↦ vBar + ∑ k ∈ K, Real.sin ((k : ℝ) * ω * t + η k) • c k :=
    funext (harmonicControl_def vBar K ω c η)
  have hint_k : ∀ k ∈ K,
      IntervalIntegrable (fun t ↦ Real.sin ((k : ℝ) * ω * t + η k) • c k) volume 0
        (2 * Real.pi / ω) := fun k _ ↦
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_sum : IntervalIntegrable
      (fun t ↦ ∑ k ∈ K, Real.sin ((k : ℝ) * ω * t + η k) • c k) volume 0 (2 * Real.pi / ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hrew, timeAverage_fun_add intervalIntegrable_const hint_sum,
    timeAverage_const hT, timeAverage_finset_sum _ K _ hint_k]
  have hsum_zero : ∑ k ∈ K,
      timeAverage (2 * Real.pi / ω) (fun t ↦ Real.sin ((k : ℝ) * ω * t + η k) • c k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    ext j
    rw [timeAverage_pi_apply _ (hint_k k hk) j, Pi.zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hmul : (fun t ↦ Real.sin ((k : ℝ) * ω * t + η k) * c k j) =
        fun t ↦ c k j * Real.sin (((k : ℤ) : ℝ) * ω * t + η k) := by
      funext t; simp [mul_comm]
    rw [hmul, timeAverage_fun_mul,
      timeAverage_sin_int_mul (Int.ofNat_ne_zero.2 (hK k hk).ne') hω (η k), mul_zero]
  rw [hsum_zero, add_zero]

/-- The averaged equilibrium of `harmonicControl` equals `equilibrium A B vBar`. -/
theorem avgEquilibrium_harmonicControl [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (vBar : κ → ℝ) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k) {ω : ℝ} (hω : 0 < ω) (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) :
    avgEquilibrium A B (2 * Real.pi / ω) (harmonicControl vBar K ω c η) =
      equilibrium A B vBar := by
  rw [avgEquilibrium_def, timeAverage_harmonicControl vBar K hK hω c η]

/-- **Proof of Proposition 9 (`main.tex`, line 1144)**: `harmonicOrbit` is the entrained
$(2\pi/\omega)$-periodic orbit of $\dot x = A x + B v$ for the multi-harmonic control
`harmonicControl`. -/
theorem isPeriodicOrbit_harmonicOrbit [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    (vBar : κ → ℝ) (K : Finset ℕ) {ω : ℝ} (hω : 0 < ω)
    (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) :
    IsPeriodicOrbit A B (2 * Real.pi / ω)
      (harmonicControl vBar K ω c η) (harmonicOrbit A B vBar K ω c η) := by
  let r : ℕ → (ι → ℝ) := fun k ↦
    (complexMatrixRe (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (c k)
  let imv : ℕ → (ι → ℝ) := fun k ↦
    (complexMatrixIm (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (c k)
  have horb : harmonicOrbit A B vBar K ω c η =
      fun t ↦ equilibrium A B vBar +
        ∑ k ∈ K, (Real.sin ((k : ℝ) * ω * t + η k) • r k +
          Real.cos ((k : ℝ) * ω * t + η k) • imv k) := by
    funext t
    rw [harmonicOrbit_def]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ harmonicOrbit_eq_sin_cos A B ω c η k t
  rw [isPeriodicOrbit_iff, horb]
  refine ⟨?_, ?_⟩
  · intro t
    dsimp only
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have harg : (k : ℝ) * ω * (t + 2 * Real.pi / ω) + η k =
        ((k : ℝ) * ω * t + η k) + (k : ℝ) * (2 * Real.pi) := by
      field_simp [hω.ne']; ring
    rw [harg, Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]
  · intro t
    have hmode : ∀ k ∈ K,
        HasDerivAt
          (fun s ↦ Real.sin ((k : ℝ) * ω * s + η k) • r k +
            Real.cos ((k : ℝ) * ω * s + η k) • imv k)
          (A.mulVec (Real.sin ((k : ℝ) * ω * t + η k) • r k +
            Real.cos ((k : ℝ) * ω * t + η k) • imv k) +
            B.mulVec (Real.sin ((k : ℝ) * ω * t + η k) • c k)) t := by
      intro k _
      have hlin : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * ω * s + η k) ((k : ℝ) * ω) t := by
        simpa using ((hasDerivAt_id t).const_mul ((k : ℝ) * ω)).add_const (η k)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin ((k : ℝ) * ω * s + η k))
          (Real.cos ((k : ℝ) * ω * t + η k) * ((k : ℝ) * ω)) t :=
        (Real.hasDerivAt_sin _).comp t hlin
      have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos ((k : ℝ) * ω * s + η k))
          (-Real.sin ((k : ℝ) * ω * t + η k) * ((k : ℝ) * ω)) t :=
        (Real.hasDerivAt_cos _).comp t hlin
      have hsum : HasDerivAt
          (fun s ↦ Real.sin ((k : ℝ) * ω * s + η k) • r k +
            Real.cos ((k : ℝ) * ω * s + η k) • imv k)
          ((Real.cos ((k : ℝ) * ω * t + η k) * ((k : ℝ) * ω)) • r k +
            (-Real.sin ((k : ℝ) * ω * t + η k) * ((k : ℝ) * ω)) • imv k) t :=
        (hsin.smul_const (r k)).add (hcos.smul_const (imv k))
      have hrel := mul_transferMatrix_imagAxis hA B ((k : ℝ) * ω) (c k)
      have hre : A.mulVec (r k) + B.mulVec (c k) = -((k : ℝ) * ω) • imv k := hrel.1
      have him : A.mulVec (imv k) = ((k : ℝ) * ω) • r k := hrel.2
      convert hsum using 1
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
        him, smul_smul]
      calc Real.sin ((k : ℝ) * ω * t + η k) • A.mulVec (r k) +
            (Real.cos ((k : ℝ) * ω * t + η k) * ((k : ℝ) * ω)) • r k +
            Real.sin ((k : ℝ) * ω * t + η k) • B.mulVec (c k)
          = (Real.cos ((k : ℝ) * ω * t + η k) * ((k : ℝ) * ω)) • r k +
            Real.sin ((k : ℝ) * ω * t + η k) • (A.mulVec (r k) + B.mulVec (c k)) := by
              rw [smul_add]; abel
        _ = (Real.cos ((k : ℝ) * ω * t + η k) * ((k : ℝ) * ω)) • r k +
            (-Real.sin ((k : ℝ) * ω * t + η k) * ((k : ℝ) * ω)) • imv k := by
              rw [hre, smul_smul, mul_neg, neg_mul]
    have hsum_deriv : HasDerivAt
        (fun s ↦ ∑ k ∈ K, (Real.sin ((k : ℝ) * ω * s + η k) • r k +
          Real.cos ((k : ℝ) * ω * s + η k) • imv k))
        (∑ k ∈ K, (A.mulVec (Real.sin ((k : ℝ) * ω * t + η k) • r k +
          Real.cos ((k : ℝ) * ω * t + η k) • imv k) +
          B.mulVec (Real.sin ((k : ℝ) * ω * t + η k) • c k))) t :=
      HasDerivAt.fun_sum hmode
    have htotal := (hasDerivAt_const t (equilibrium A B vBar)).add hsum_deriv
    convert htotal using 1
    have heq0 : A.mulVec (equilibrium A B vBar) + B.mulVec vBar = 0 :=
      mulVec_equilibrium_add_mulVec hA.isUnit_det B vBar
    rw [harmonicControl_def, Matrix.mulVec_add, Matrix.mulVec_add,
      Matrix.mulVec_sum, Matrix.mulVec_sum, zero_add, Finset.sum_add_distrib]
    calc A.mulVec (equilibrium A B vBar) +
          ∑ x ∈ K, A.mulVec (Real.sin ((x : ℝ) * ω * t + η x) • r x +
            Real.cos ((x : ℝ) * ω * t + η x) • imv x) +
          (B.mulVec vBar + ∑ x ∈ K, B.mulVec (Real.sin ((x : ℝ) * ω * t + η x) • c x))
        = (A.mulVec (equilibrium A B vBar) + B.mulVec vBar) +
          ((∑ x ∈ K, A.mulVec (Real.sin ((x : ℝ) * ω * t + η x) • r x +
            Real.cos ((x : ℝ) * ω * t + η x) • imv x)) +
            ∑ x ∈ K, B.mulVec (Real.sin ((x : ℝ) * ω * t + η x) • c x)) := by abel
      _ = (∑ x ∈ K, A.mulVec (Real.sin ((x : ℝ) * ω * t + η x) • r x +
            Real.cos ((x : ℝ) * ω * t + η x) • imv x)) +
            ∑ x ∈ K, B.mulVec (Real.sin ((x : ℝ) * ω * t + η x) • c x) := by
          rw [heq0, zero_add]

/-- Covariance matrix formula for multi-harmonic controls (`main.tex`, lines 1156–1188):
$$\Sigma^v = \frac{1}{2}\sum_{k \in \mathbb K}
\left(\mathrm{Re}(G(\mathrm{i}k\omega)) c^k (c^k)^\top \mathrm{Re}(G(\mathrm{i}k\omega))^\top
+ \mathrm{Im}(G(\mathrm{i}k\omega)) c^k (c^k)^\top
\mathrm{Im}(G(\mathrm{i}k\omega))^\top\right).$$ -/
theorem orbitCovariance_harmonicControl [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (vBar : κ → ℝ) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k) {ω : ℝ} (hω : 0 < ω)
    (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) :
    orbitCovariance A B (2 * Real.pi / ω)
      (harmonicControl vBar K ω c η) (harmonicOrbit A B vBar K ω c η) =
      (1 / 2 : ℝ) • ∑ k ∈ K,
        (complexMatrixRe (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ))) *
          Matrix.vecMulVec (c k) (c k) *
          (complexMatrixRe (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ))))ᵀ +
        complexMatrixIm (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ))) *
          Matrix.vecMulVec (c k) (c k) *
          (complexMatrixIm (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ))))ᵀ) := by
  let r : ℕ → (ι → ℝ) := fun k ↦
    (complexMatrixRe (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (c k)
  let imv : ℕ → (ι → ℝ) := fun k ↦
    (complexMatrixIm (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))).mulVec (c k)
  have hdiff : ∀ t : ℝ, ∀ i : ι,
      harmonicOrbit A B vBar K ω c η t i -
        avgEquilibrium A B (2 * Real.pi / ω) (harmonicControl vBar K ω c η) i =
      ∑ k ∈ K, (Real.sin ((k : ℝ) * ω * t + η k) * r k i +
        Real.cos ((k : ℝ) * ω * t + η k) * imv k i) := by
    intro t i
    rw [avgEquilibrium_harmonicControl A B vBar K hK hω c η, harmonicOrbit_def,
      Pi.add_apply, add_sub_cancel_left, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [harmonicOrbit_eq_sin_cos A B ω c η k t]
    simp [r, imv]
  have houter : ∀ (M : Matrix ι κ ℝ) (u : κ → ℝ) (p q : ι),
      (M * Matrix.vecMulVec u u * Mᵀ) p q = M.mulVec u p * M.mulVec u q := by
    intro M u p q
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  ext p q
  rw [orbitCovariance_apply]
  simp_rw [hdiff]
  have hexpand : (fun t ↦
      (∑ k ∈ K, (Real.sin ((k : ℝ) * ω * t + η k) * r k p +
        Real.cos ((k : ℝ) * ω * t + η k) * imv k p)) *
      (∑ l ∈ K, (Real.sin ((l : ℝ) * ω * t + η l) * r l q +
        Real.cos ((l : ℝ) * ω * t + η l) * imv l q))) =
      fun t ↦ ∑ k ∈ K, ∑ l ∈ K,
        ((r k p * r l q) * (Real.sin ((k : ℝ) * ω * t + η k) * Real.sin ((l : ℝ) * ω * t + η l)) +
         (r k p * imv l q) * (Real.sin ((k : ℝ) * ω * t + η k) * Real.cos ((l : ℝ) * ω * t + η l)) +
         (imv k p * r l q) * (Real.sin ((l : ℝ) * ω * t + η l) * Real.cos ((k : ℝ) * ω * t + η k)) +
         (imv k p * imv l q) *
           (Real.cos ((k : ℝ) * ω * t + η k) * Real.cos ((l : ℝ) * ω * t + η l))) := by
    funext t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hexpand, timeAverage_finset_sum _ K _
    (fun k _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [Matrix.smul_apply, Matrix.sum_apply, Matrix.add_apply, smul_eq_mul, houter,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [timeAverage_finset_sum _ K _
    (fun l _ ↦ (by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hterm : ∀ l ∈ K,
      timeAverage (2 * Real.pi / ω) (fun t ↦
        (r k p * r l q) * (Real.sin ((k : ℝ) * ω * t + η k) * Real.sin ((l : ℝ) * ω * t + η l)) +
        (r k p * imv l q) * (Real.sin ((k : ℝ) * ω * t + η k) * Real.cos ((l : ℝ) * ω * t + η l)) +
        (imv k p * r l q) * (Real.sin ((l : ℝ) * ω * t + η l) * Real.cos ((k : ℝ) * ω * t + η k)) +
        (imv k p * imv l q) *
          (Real.cos ((k : ℝ) * ω * t + η k) * Real.cos ((l : ℝ) * ω * t + η l))) =
      if k = l then (1 / 2 : ℝ) * (r k p * r k q + imv k p * imv k q) else 0 := by
    intro l hl
    rw [timeAverage_fun_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      timeAverage_fun_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      timeAverage_fun_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      timeAverage_fun_mul, timeAverage_fun_mul, timeAverage_fun_mul, timeAverage_fun_mul,
      timeAverage_sin_mul_sin hω (hK k hk) (hK l hl) (η k) (η l),
      timeAverage_sin_mul_cos hω (hK k hk) (hK l hl) (η k) (η l),
      timeAverage_sin_mul_cos hω (hK l hl) (hK k hk) (η l) (η k),
      timeAverage_cos_mul_cos hω (hK k hk) (hK l hl) (η k) (η l)]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, sub_self, Real.cos_zero, Real.sin_zero]
      ring
    · have hlk : l ≠ k := Ne.symm hkl
      simp [hkl, hlk]
  rw [Finset.sum_congr rfl hterm]
  simp [hk, r, imv]

private lemma dotProduct_freqGainMatrix_eq [Fintype ι] [DecidableEq ι] [Fintype κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (Q : Matrix ι ι ℝ) (ω : ℝ) (c : κ → ℝ) :
    dotProduct c ((freqGainMatrix A B Q ω).mulVec c) =
      quadOutput Q
        ((complexMatrixRe (transferMatrix A B (Complex.I * (ω : ℂ)))).mulVec c) +
      quadOutput Q
        ((complexMatrixIm (transferMatrix A B (Complex.I * (ω : ℂ)))).mulVec c) := by
  set G : Matrix ι κ ℂ := transferMatrix A B (Complex.I * (ω : ℂ))
  set r : ι → ℝ := (complexMatrixRe G).mulVec c
  set imv : ι → ℝ := (complexMatrixIm G).mulVec c
  have hGc : ∀ p : ι, ∑ a : κ, G p a * (c a : ℂ) = (r p : ℂ) + Complex.I * (imv p : ℂ) := by
    intro p
    apply Complex.ext <;> simp [r, imv, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]
  have hGc_conj : ∀ p : ι,
      ∑ a : κ, star (G p a) * (c a : ℂ) = (r p : ℂ) - Complex.I * (imv p : ℂ) := by
    intro p
    apply Complex.ext <;> simp [r, imv, Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum]
  have hcomplex :
      (∑ a : κ, ∑ b : κ,
        (c a : ℂ) * ((Gᴴ * Q.map Complex.ofRealHom * G) a b) * (c b : ℂ)) =
      ∑ p : ι, ∑ q : ι,
        (Q p q : ℂ) * ((r p : ℂ) - Complex.I * (imv p : ℂ)) *
          ((r q : ℂ) + Complex.I * (imv q : ℂ)) := by
    calc ∑ a : κ, ∑ b : κ,
          (c a : ℂ) * ((Gᴴ * Q.map Complex.ofRealHom * G) a b) * (c b : ℂ)
        = ∑ a : κ, ∑ b : κ, ∑ p : ι, ∑ q : ι,
            (Q p q : ℂ) * (star (G p a) * (c a : ℂ)) * (G q b * (c b : ℂ)) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
            Complex.ofRealHom_eq_coe, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          ring
      _ = ∑ p : ι, ∑ q : ι,
            (Q p q : ℂ) * (∑ a : κ, star (G p a) * (c a : ℂ)) *
              (∑ b : κ, G q b * (c b : ℂ)) := by
          rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext b
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          conv_lhs =>
            arg 2; ext b
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ p : ι, ∑ q : ι,
            (Q p q : ℂ) * ((r p : ℂ) - Complex.I * (imv p : ℂ)) *
              ((r q : ℂ) + Complex.I * (imv q : ℂ)) := by
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hGc_conj p, hGc q]
  have hre := congrArg Complex.re hcomplex
  have hlhs : (∑ a : κ, ∑ b : κ,
      (c a : ℂ) * ((Gᴴ * Q.map Complex.ofRealHom * G) a b) * (c b : ℂ)).re =
      dotProduct c ((freqGainMatrix A B Q ω).mulVec c) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_zero, dotProduct, Matrix.mulVec, freqGainMatrix_def,
      complexMatrixRe_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have hrhs : (∑ p : ι, ∑ q : ι,
      (Q p q : ℂ) * ((r p : ℂ) - Complex.I * (imv p : ℂ)) *
        ((r q : ℂ) + Complex.I * (imv q : ℂ))).re =
      quadOutput Q r + quadOutput Q imv := by
    simp only [Complex.re_sum, quadOutput_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [← hlhs, hre, hrhs]

/-- **Proposition 9 (`\label{prop:impulse}`, Eq. (20) `\label{eq:goe_exp}`, `main.tex`,
lines 1119–1132)**: for a multi-harmonic control
$v(t) = \bar v + \sum_{k \in \mathbb K} c^k \sin(k\omega t + \eta_k)$,
$$\mathrm{GOE}(v) = \frac{1}{2}\sum_{k \in \mathbb K} (c^k)^\top
\mathrm{Re}\!\left(G^*(\mathrm{i}k\omega) Q G(\mathrm{i}k\omega)\right) c^k.$$ -/
theorem prop_9_gainOfEntrainment_harmonicControl [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (vBar : κ → ℝ) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k) {ω : ℝ} (hω : 0 < ω) (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ) :
    gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
      (harmonicControl vBar K ω c η) (harmonicOrbit A B vBar K ω c η) =
      (1 / 2 : ℝ) * ∑ k ∈ K,
        dotProduct (c k) ((freqGainMatrix A B Q ((k : ℝ) * ω)).mulVec (c k)) := by
  have hT : 2 * Real.pi / ω ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω.ne'
  have horb := isPeriodicOrbit_harmonicOrbit hA B vBar K hω c η
  have hv_int : IntervalIntegrable (harmonicControl vBar K ω c η) volume 0 (2 * Real.pi / ω) :=
    (continuous_harmonicControl vBar K ω c η).intervalIntegrable 0 (2 * Real.pi / ω)
  rw [cor_8_gainOfEntrainment_quadOutput_eq_trace hA hQ hT horb hv_int,
    orbitCovariance_harmonicControl A B vBar K hK hω c η,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dotProduct_freqGainMatrix_eq A B Q ((k : ℝ) * ω) (c k)]
  set Gr : Matrix ι κ ℝ := complexMatrixRe (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))
  set Gi : Matrix ι κ ℝ := complexMatrixIm (transferMatrix A B (Complex.I * ((k : ℝ) * ω : ℝ)))
  have htr : ∀ M : Matrix ι κ ℝ,
      (Q * (M * Matrix.vecMulVec (c k) (c k) * Mᵀ)).trace = quadOutput Q (M.mulVec (c k)) := by
    intro M
    set u : ι → ℝ := M.mulVec (c k)
    have houter : ∀ p q : ι, (M * Matrix.vecMulVec (c k) (c k) * Mᵀ) p q = u p * u q := by
      intro p q
      simp only [u, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, houter, quadOutput_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [Matrix.mul_add, Matrix.trace_add, htr Gr, htr Gi]

/-! ### Example 10 (`\label{eq:exa_posi_non_concvex}`, lines 1195–1219) -/

/-- State matrix $A = \mathrm{diag}(-1, -2)$ in Example 10. -/
def example10A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 0; 0, -2]

theorem example10A_def : example10A = !![-1, 0; 0, -2] := by rfl

/-- Input matrix $B = [1, 1]^\top$ in Example 10. -/
def example10B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 1]

theorem example10B_def : example10B = !![1; 1] := by rfl

/-- Indefinite quadratic weight matrix $Q = \mathrm{diag}(1, -1)$ in Example 10. -/
def example10Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]

theorem example10Q_def : example10Q = Matrix.diagonal ![1, -1] := by rfl

/-- The matrix $A = \mathrm{diag}(-1, -2)$ of Example 10 is Hurwitz stable. -/
theorem isHurwitzStable_example10A : example10A.IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff]
  constructor
  · simp [example10A_def, Matrix.trace]
    norm_num
  · simp [example10A_def, Matrix.det_fin_two]

/-- The pair $(A, B)$ of Example 10 is controllable: $\mathcal C = \mathbb R^2$. -/
theorem isControllable_example10 : example10A.IsControllable example10B := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro x _
  have h1 : example10B.mulVec ![1] ∈ Matrix.reachableSubmodule example10A example10B :=
    Matrix.mulVec_mem_reachableSubmodule example10A example10B ![1]
  have h2 : (example10A ^ 1 * example10B).mulVec ![1] ∈
      Matrix.reachableSubmodule example10A example10B :=
    Matrix.pow_mul_mulVec_mem_reachableSubmodule example10A example10B 1 ![1]
  have hx : x = (2 * x 0 - x 1) • example10B.mulVec ![1] +
      (x 0 - x 1) • (example10A ^ 1 * example10B).mulVec ![1] := by
    ext i
    fin_cases i <;> simp [example10A_def, example10B_def] <;> ring
  rw [hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- The quadratic output $h(x) = x_1^2 - x_2^2$ of Example 10 is not convex on $\mathcal C$. -/
theorem not_convexOn_reachableSubmodule_example10 :
    ¬ ConvexOn ℝ (Matrix.reachableSubmodule example10A example10B : Set (Fin 2 → ℝ))
      (quadOutput example10Q) := by
  intro hconv
  have htop : (Matrix.reachableSubmodule example10A example10B : Set (Fin 2 → ℝ)) = Set.univ := by
    rw [Matrix.isControllable_iff.1 isControllable_example10]
    simp
  have hx : (![0, 1] : Fin 2 → ℝ) ∈
      (Matrix.reachableSubmodule example10A example10B : Set (Fin 2 → ℝ)) := by
    rw [htop]; trivial
  have hy : (![0, -1] : Fin 2 → ℝ) ∈
      (Matrix.reachableSubmodule example10A example10B : Set (Fin 2 → ℝ)) := by
    rw [htop]; trivial
  have hineq := hconv.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (![0, 1] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![0, -1] : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i <;> norm_num
  rw [hmid] at hineq
  have hq : ∀ v : Fin 2 → ℝ, quadOutput example10Q v = v 0 ^ 2 - v 1 ^ 2 := fun v ↦ by
    simp [quadOutput_apply, example10Q_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  simp only [hq, Pi.zero_apply, smul_eq_mul] at hineq
  norm_num at hineq

/-- The quadratic output $h(x) = x_1^2 - x_2^2$ of Example 10 is not concave on $\mathcal C$. -/
theorem not_concaveOn_reachableSubmodule_example10 :
    ¬ ConcaveOn ℝ (Matrix.reachableSubmodule example10A example10B : Set (Fin 2 → ℝ))
      (quadOutput example10Q) := by
  intro hconc
  have htop : (Matrix.reachableSubmodule example10A example10B : Set (Fin 2 → ℝ)) = Set.univ := by
    rw [Matrix.isControllable_iff.1 isControllable_example10]
    simp
  have hx : (![1, 0] : Fin 2 → ℝ) ∈
      (Matrix.reachableSubmodule example10A example10B : Set (Fin 2 → ℝ)) := by
    rw [htop]; trivial
  have hy : (![-1, 0] : Fin 2 → ℝ) ∈
      (Matrix.reachableSubmodule example10A example10B : Set (Fin 2 → ℝ)) := by
    rw [htop]; trivial
  have hineq := hconc.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (![1, 0] : Fin 2 → ℝ) + (1 / 2 : ℝ) • (![-1, 0] : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i <;> norm_num
  rw [hmid] at hineq
  have hq : ∀ v : Fin 2 → ℝ, quadOutput example10Q v = v 0 ^ 2 - v 1 ^ 2 := fun v ↦ by
    simp [quadOutput_apply, example10Q_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  simp only [hq, Pi.zero_apply, smul_eq_mul] at hineq
  norm_num at hineq

/-- Explicit transfer matrix $G(s) = \begin{bmatrix} 1/(s+1) \\ 1/(s+2) \end{bmatrix}$ of
Example 10. -/
theorem transferMatrix_example10 {s : ℂ} (hs1 : s + 1 ≠ 0) (hs2 : s + 2 ≠ 0) :
    transferMatrix example10A example10B s 0 0 = 1 / (s + 1) ∧
    transferMatrix example10A example10B s 1 0 = 1 / (s + 2) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    s • (1 : Matrix (Fin 2) (Fin 2) ℂ) - example10A.map Complex.ofRealHom
  set Minv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(s + 1)⁻¹, (s + 2)⁻¹]
  have hM : M * Minv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Minv, example10A_def, Matrix.mul_apply, Fin.sum_univ_two, hs1, hs2]
  have hinv : M⁻¹ = Minv := Matrix.inv_eq_right_inv hM
  rw [transferMatrix_def]
  change (M⁻¹ * example10B.map Complex.ofRealHom) 0 0 = 1 / (s + 1) ∧
    (M⁻¹ * example10B.map Complex.ofRealHom) 1 0 = 1 / (s + 2)
  rw [hinv]
  constructor <;>
    simp [Minv, example10B_def, Matrix.mul_apply, Fin.sum_univ_two, one_div]

/-- Explicit frequency-gain matrix $H(\omega) = \frac{3}{(1+\omega^2)(4+\omega^2)}$ in
Example 10. -/
theorem freqGainMatrix_example10 (ω : ℝ) :
    freqGainMatrix example10A example10B example10Q ω 0 0 =
      3 / ((1 + ω ^ 2) * (4 + ω ^ 2)) := by
  have hs1 : Complex.I * (ω : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hs2 : Complex.I * (ω : ℂ) + 2 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hG := transferMatrix_example10 hs1 hs2
  have hQ00 : example10Q 0 0 = 1 := by simp [example10Q_def]
  have hQ01 : example10Q 0 1 = 0 := by simp [example10Q_def]
  have hQ10 : example10Q 1 0 = 0 := by simp [example10Q_def]
  have hQ11 : example10Q 1 1 = -1 := by simp [example10Q_def]
  have hnorm : ∀ a : ℝ,
      star (1 / (Complex.I * (ω : ℂ) + (a : ℂ))) * (1 / (Complex.I * (ω : ℂ) + (a : ℂ))) =
        (((a ^ 2 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro a
    rw [Complex.star_def, one_div, map_inv₀, ← mul_inv]
    have hprod :
        (starRingEnd ℂ) (Complex.I * (ω : ℂ) + (a : ℂ)) * (Complex.I * (ω : ℂ) + (a : ℂ)) =
          ((a ^ 2 + ω ^ 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [sq]; ring
    rw [hprod, Complex.ofReal_inv]
  have hnorm1 : star (1 / (Complex.I * (ω : ℂ) + 1)) * (1 / (Complex.I * (ω : ℂ) + 1)) =
      (((1 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by
    simpa using hnorm 1
  have hnorm2 : star (1 / (Complex.I * (ω : ℂ) + 2)) * (1 / (Complex.I * (ω : ℂ) + 2)) =
      (((4 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using hnorm 2
  rw [freqGainMatrix_def, complexMatrixRe_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, Fin.sum_univ_two, hQ00, hQ01, hQ10, hQ11,
    Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_zero, mul_zero, add_zero,
    zero_add, mul_one, mul_neg, neg_mul, hG.1, hG.2, hnorm1, hnorm2,
    Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  have hpos1 : (1 + ω ^ 2 : ℝ) ≠ 0 := by positivity
  have hpos2 : (4 + ω ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp [hpos1, hpos2]
  ring

/-- **Example 10 (`\label{eq:exa_posi_non_concvex}`, `main.tex`, lines 1210–1216)**:
explicit $\mathrm{GOE}$ formula for any multi-harmonic control in Example 10. -/
theorem example_10_gainOfEntrainment_formula (vBar : Fin 1 → ℝ) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k) {ω : ℝ} (hω : 0 < ω) (c : ℕ → (Fin 1 → ℝ)) (η : ℕ → ℝ) :
    gainOfEntrainment example10A example10B (quadOutput example10Q) (2 * Real.pi / ω)
      (harmonicControl vBar K ω c η)
      (harmonicOrbit example10A example10B vBar K ω c η) =
      (1 / 2 : ℝ) * ∑ k ∈ K,
        (3 * (c k 0) ^ 2) / ((1 + ((k : ℝ) * ω) ^ 2) * (4 + ((k : ℝ) * ω) ^ 2)) := by
  have hQ : example10Q.IsSymm := Matrix.isSymm_diagonal _
  rw [prop_9_gainOfEntrainment_harmonicControl isHurwitzStable_example10A example10B
    hQ vBar K hK hω c η]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, freqGainMatrix_example10]
  ring

/-- **Example 10 (`\label{eq:exa_posi_non_concvex}`, `main.tex`, line 1218)**:
despite $h(x) = x_1^2 - x_2^2$ being neither convex nor concave on $\mathcal C = \mathbb R^2$,
$\mathrm{GOE}(v) > 0$ for every nontrivial multi-harmonic control. -/
theorem example_10_gainOfEntrainment_pos (vBar : Fin 1 → ℝ) (K : Finset ℕ)
    (hK : ∀ k ∈ K, 0 < k) {ω : ℝ} (hω : 0 < ω) (c : ℕ → (Fin 1 → ℝ)) (η : ℕ → ℝ)
    (hne : ∃ k ∈ K, c k 0 ≠ 0) :
    0 < gainOfEntrainment example10A example10B (quadOutput example10Q) (2 * Real.pi / ω)
      (harmonicControl vBar K ω c η)
      (harmonicOrbit example10A example10B vBar K ω c η) := by
  rw [example_10_gainOfEntrainment_formula vBar K hK hω c η]
  refine mul_pos (by norm_num) ?_
  refine Finset.sum_pos' (fun k _ ↦ ?_) ?_
  · positivity
  · obtain ⟨k, hk, hck⟩ := hne
    refine ⟨k, hk, ?_⟩
    have hsq : 0 < (c k 0) ^ 2 := sq_pos_of_ne_zero hck
    positivity

/-! ### Proposition 11 (`\label{prop:iff_for_quad}`, lines 1224–1244) -/

/-- When $Q$ is symmetric, the frequency-gain matrix $H(\omega) =
\mathrm{Re}(G^*(\mathrm{i}\omega) Q G(\mathrm{i}\omega))$ is symmetric (`main.tex`, line 1270). -/
theorem isSymm_freqGainMatrix [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (ω : ℝ) :
    (freqGainMatrix A B Q ω).IsSymm := by
  set G : Matrix ι κ ℂ := transferMatrix A B (Complex.I * (ω : ℂ))
  have hQ_herm : (Q.map Complex.ofRealHom).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Complex.star_def, Complex.conj_ofReal]
    exact congrArg (Complex.ofReal : ℝ → ℂ) (congrFun (congrFun hQ.eq i) j)
  have hM_herm : (Gᴴ * Q.map Complex.ofRealHom * G).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hQ_herm.eq, Matrix.mul_assoc]
  ext i j
  rw [Matrix.transpose_apply, freqGainMatrix_def, complexMatrixRe_apply, complexMatrixRe_apply]
  have hij : (Gᴴ * Q.map Complex.ofRealHom * G) j i =
      star ((Gᴴ * Q.map Complex.ofRealHom * G) i j) := by
    have := congrFun (congrFun hM_herm.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  change ((Gᴴ * Q.map Complex.ofRealHom * G) j i).re =
    ((Gᴴ * Q.map Complex.ofRealHom * G) i j).re
  rw [hij]
  simp

/-- When $Q$ is symmetric, `freqGainMatrix A B Q ω` is Hermitian (as a real symmetric matrix). -/
theorem isHermitian_freqGainMatrix [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) (ω : ℝ) :
    (freqGainMatrix A B Q ω).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_freqGainMatrix A B hQ ω

/-- **Proposition 11 (`\label{prop:iff_for_quad}`, `main.tex`, lines 1224–1244)**:
for a Hurwitz system with symmetric quadratic output $h(z) = z^\top Q z$,
$\mathrm{GOE}(v) \ge 0$ for all synchronized-phase finite multi-harmonic controls (Eq. (19))
if and only if $H(s) = \mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s))$ is positive semidefinite
for all $s > 0$. -/
theorem prop_11_gainOfEntrainment_nonneg_iff_posSemidef_freqGainMatrix
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) :
    (∀ (vBar : κ → ℝ) (K : Finset ℕ) (_ : ∀ k ∈ K, 0 < k) (ω : ℝ) (_ : 0 < ω)
      (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ),
      0 ≤ gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
        (harmonicControl vBar K ω c η) (harmonicOrbit A B vBar K ω c η)) ↔
    (∀ s : ℝ, 0 < s → (freqGainMatrix A B Q s).PosSemidef) := by
  constructor
  · intro hgoe s hs
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_freqGainMatrix A B hQ s, fun c ↦ ?_⟩
    have h1 := hgoe 0 {1} (by simp) s hs (fun _ ↦ c) (fun _ ↦ 0)
    rw [prop_9_gainOfEntrainment_harmonicControl hA B hQ 0 {1} (by simp) hs
      (fun _ ↦ c) (fun _ ↦ 0)] at h1
    simp only [Finset.sum_singleton, Nat.cast_one, one_mul] at h1
    simpa [star_trivial] using
      (show 0 ≤ dotProduct c ((freqGainMatrix A B Q s).mulVec c) by linarith)
  · intro hpsd vBar K hK ω hω c η
    rw [prop_9_gainOfEntrainment_harmonicControl hA B hQ vBar K hK hω c η]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k hk ↦ ?_)
    have hkw : 0 < (k : ℝ) * ω := mul_pos (Nat.cast_pos.2 (hK k hk)) hω
    have hdot := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (hpsd ((k : ℝ) * ω) hkw)).2 (c k)
    simpa [star_trivial] using hdot

/-! ### Remark 12 (lines 1247–1256) -/

/-- **Remark 12 (`main.tex`, line 1249)**: for $Q = M^\top M$,
$x^\top Q x = (Mx)^\top (Mx) = \|Mx\|_2^2$. -/
theorem remark_12_quadOutput_transpose_mul_self [Fintype ι] [Fintype ℓ]
    (M : Matrix ℓ ι ℝ) (x : ι → ℝ) :
    quadOutput (Mᵀ * M) x = dotProduct (M.mulVec x) (M.mulVec x) := by
  rw [quadOutput_apply, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- **Remark 12 (`main.tex`, lines 1247–1256)**: for $Q = M^\top M$, the single-harmonic
$\mathrm{GOE}$ at frequency $s > 0$ vanishes for every amplitude vector $c \in \mathbb R^m$ if and
only if $M G(\mathrm{i}s) = 0$. -/
theorem remark_12_singleHarmonic_gainOfEntrainment_eq_zero_iff
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ℓ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ) (M : Matrix ℓ ι ℝ)
    {s : ℝ} (hs : 0 < s) (vBar : κ → ℝ) (η : ℝ) :
    (∀ c : κ → ℝ,
      gainOfEntrainment A B (quadOutput (Mᵀ * M)) (2 * Real.pi / s)
        (harmonicControl vBar {1} s (fun _ ↦ c) (fun _ ↦ η))
        (harmonicOrbit A B vBar {1} s (fun _ ↦ c) (fun _ ↦ η)) = 0) ↔
      M.map Complex.ofRealHom * transferMatrix A B (Complex.I * (s : ℂ)) = 0 := by
  have hQ : (Mᵀ * M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  set G : Matrix ι κ ℂ := transferMatrix A B (Complex.I * (s : ℂ))
  set W : Matrix ℓ κ ℂ := M.map Complex.ofRealHom * G
  have hgoe_eq : ∀ c : κ → ℝ,
      gainOfEntrainment A B (quadOutput (Mᵀ * M)) (2 * Real.pi / s)
        (harmonicControl vBar {1} s (fun _ ↦ c) (fun _ ↦ η))
        (harmonicOrbit A B vBar {1} s (fun _ ↦ c) (fun _ ↦ η)) =
      (1 / 2 : ℝ) * ∑ i : ℓ,
        Complex.normSq (W.mulVec (fun j ↦ (c j : ℂ)) i) := by
    intro c
    rw [prop_9_gainOfEntrainment_harmonicControl hA B hQ vBar {1} (by simp) hs
      (fun _ ↦ c) (fun _ ↦ η)]
    simp only [Finset.sum_singleton, Nat.cast_one, one_mul]
    congr 1
    rw [dotProduct_freqGainMatrix_eq A B (Mᵀ * M) s c,
      remark_12_quadOutput_transpose_mul_self, remark_12_quadOutput_transpose_mul_self]
    have hre : ∀ i : ℓ, (W.mulVec (fun j ↦ (c j : ℂ)) i).re =
        M.mulVec ((complexMatrixRe G).mulVec c) i := by
      intro i
      simp only [W, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, Finset.sum_mul, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero,
        complexMatrixRe_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    have him : ∀ i : ℓ, (W.mulVec (fun j ↦ (c j : ℂ)) i).im =
        M.mulVec ((complexMatrixIm G).mulVec c) i := by
      intro i
      simp only [W, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply,
        Complex.ofRealHom_eq_coe, Finset.sum_mul, Complex.im_sum, Complex.mul_im,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_zero,
        add_zero, zero_add, complexMatrixIm_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    simp only [dotProduct, ← Finset.sum_add_distrib, Complex.normSq_apply, hre, him]
    rfl
  constructor
  · intro hall
    classical
    ext i j
    have h0 := hall (Pi.single j 1)
    rw [hgoe_eq] at h0
    have hsum0 : ∑ r : ℓ,
        Complex.normSq (W.mulVec (fun a ↦ ((Pi.single j (1 : ℝ) : κ → ℝ) a : ℂ)) r) = 0 := by
      linarith
    have hi0 : Complex.normSq (W.mulVec (fun a ↦ ((Pi.single j (1 : ℝ) : κ → ℝ) a : ℂ)) i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ Complex.normSq_nonneg _).1 hsum0 i
        (Finset.mem_univ i)
    have hvec0 : W.mulVec (fun a ↦ ((Pi.single j (1 : ℝ) : κ → ℝ) a : ℂ)) i = 0 :=
      Complex.normSq_eq_zero.1 hi0
    have hsingle : (fun a : κ ↦ ((Pi.single j (1 : ℝ) : κ → ℝ) a : ℂ)) = Pi.single j (1 : ℂ) := by
      ext a
      by_cases haj : a = j
      · subst haj; simp
      · simp [Pi.single_eq_of_ne haj]
    rw [hsingle, Matrix.mulVec_single] at hvec0
    simpa using hvec0
  · intro hW c
    rw [hgoe_eq]
    have hW0 : W = 0 := hW
    simp [hW0]

/-! ### Proposition 13 (`\label{prop:maxi}`, lines 1258–1310) -/

/-- Canonical spectral connection for Proposition 13: when $\omega^* > 0$ maximizes the largest
eigenvalue $\lambda_{\max}(H(\omega))$ of the symmetric frequency-gain matrix
$H(\omega) = \mathrm{Re}(G^*(\mathrm{i}\omega) Q G(\mathrm{i}\omega))$, there exists a unit
eigenvector $q^* \in \mathbb R^m$ with eigenvalue $\lambda^* = \lambda_{\max}(H(\omega^*))$
satisfying the global Rayleigh-quotient upper bound for all $\omega > 0$ and $c \in \mathbb R^m$. -/
theorem exists_maxEigenpair_freqGainMatrix [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {ωStar : ℝ}
    (hmax : ∀ ω : ℝ, 0 < ω →
      (isHermitian_freqGainMatrix A B hQ ω).eigenvalues₀ ⟨0, Fintype.card_pos⟩ ≤
        (isHermitian_freqGainMatrix A B hQ ωStar).eigenvalues₀ ⟨0, Fintype.card_pos⟩) :
    ∃ qStar : κ → ℝ,
      dotProduct qStar qStar = 1 ∧
      (freqGainMatrix A B Q ωStar).mulVec qStar =
        (isHermitian_freqGainMatrix A B hQ ωStar).eigenvalues₀ ⟨0, Fintype.card_pos⟩ • qStar ∧
      ∀ ω : ℝ, 0 < ω → ∀ c : κ → ℝ,
        dotProduct c ((freqGainMatrix A B Q ω).mulVec c) ≤
          (isHermitian_freqGainMatrix A B hQ ωStar).eigenvalues₀ ⟨0, Fintype.card_pos⟩ *
            dotProduct c c := by
  let hHStar := isHermitian_freqGainMatrix A B hQ ωStar
  let hTStar := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHStar
  let b := hTStar.eigenvectorBasis finrank_euclideanSpace
  let i0 : Fin (Fintype.card κ) := ⟨0, Fintype.card_pos⟩
  refine ⟨(b i0).ofLp, ?_, ?_, ?_⟩
  · have hnorm : ‖b i0‖ = 1 := b.orthonormal.1 i0
    have hsq : dotProduct (b i0).ofLp (b i0).ofLp = ‖b i0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
    rw [hsq, hnorm, one_pow]
  · have heig := hTStar.apply_eigenvectorBasis finrank_euclideanSpace i0
    have hmul : (freqGainMatrix A B Q ωStar).mulVec (b i0).ofLp =
        ((freqGainMatrix A B Q ωStar).toEuclideanLin (b i0)).ofLp := rfl
    rw [hmul, heig]
    rfl
  · intro ω hω c
    by_cases hc : c = 0
    · simp [hc]
    · let hH := isHermitian_freqGainMatrix A B hQ ω
      have hray := hH.rayleighQuotient_le_eigenvaluesInc_last hc
      have hlast :
          hH.eigenvaluesInc ⟨Fintype.card κ - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
            hH.eigenvalues₀ i0 := by
        rw [hH.eigenvaluesInc_def]
        congr 1
        ext
        have hpos : 0 < Fintype.card κ := Fintype.card_pos
        simp only [Fin.val_rev, i0]
        omega
      rw [hlast] at hray
      have hle : Matrix.rayleighQuotient (freqGainMatrix A B Q ω) c ≤
          hHStar.eigenvalues₀ i0 := hray.trans (hmax ω hω)
      exact (Matrix.rayleighQuotient_le_iff hc).1 hle

/-- **Proposition 13, energy-constraint upper bound (`\label{prop:maxi}`, `main.tex`,
lines 1277–1309)**: under the energy constraint $\sum_{k \in \mathbb K} (c^k)^\top c^k \le 1$,
every multi-harmonic periodic control satisfies
$$\mathrm{GOE}(v) \le \max\!\left(0, \frac{1}{2}\lambda^*\right).$$ -/
theorem prop_13_gainOfEntrainment_le_of_energy_constraint
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {lamStar : ℝ}
    (hbound : ∀ ω : ℝ, 0 < ω → ∀ c : κ → ℝ,
      dotProduct c ((freqGainMatrix A B Q ω).mulVec c) ≤ lamStar * dotProduct c c)
    (vBar : κ → ℝ) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k)
    {ω : ℝ} (hω : 0 < ω) (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ)
    (henergy : ∑ k ∈ K, dotProduct (c k) (c k) ≤ 1) :
    gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
      (harmonicControl vBar K ω c η) (harmonicOrbit A B vBar K ω c η) ≤
      max 0 ((1 / 2 : ℝ) * lamStar) := by
  rw [prop_9_gainOfEntrainment_harmonicControl hA B hQ vBar K hK hω c η]
  have hsum_le : ∑ k ∈ K,
      dotProduct (c k) ((freqGainMatrix A B Q ((k : ℝ) * ω)).mulVec (c k)) ≤
      lamStar * ∑ k ∈ K, dotProduct (c k) (c k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    exact hbound ((k : ℝ) * ω) (mul_pos (Nat.cast_pos.2 (hK k hk)) hω) (c k)
  have hS_nonneg : 0 ≤ ∑ k ∈ K, dotProduct (c k) (c k) :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (c k j)
  by_cases hlam : 0 ≤ lamStar
  · have h1 : lamStar * ∑ k ∈ K, dotProduct (c k) (c k) ≤ lamStar := by
      simpa using mul_le_mul_of_nonneg_left henergy hlam
    have h2 : (1 / 2 : ℝ) * ∑ k ∈ K,
        dotProduct (c k) ((freqGainMatrix A B Q ((k : ℝ) * ω)).mulVec (c k)) ≤
        (1 / 2 : ℝ) * lamStar := by
      linarith
    exact h2.trans (le_max_right 0 _)
  · push Not at hlam
    have h1 : lamStar * ∑ k ∈ K, dotProduct (c k) (c k) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hlam.le hS_nonneg
    have h2 : (1 / 2 : ℝ) * ∑ k ∈ K,
        dotProduct (c k) ((freqGainMatrix A B Q ((k : ℝ) * ω)).mulVec (c k)) ≤ 0 := by
      linarith
    exact h2.trans (le_max_left 0 _)

/-- **Proposition 13, positive maximal eigenvalue case (`\label{prop:maxi}`, `main.tex`,
lines 1283–1292)**: if $\lambda^* > 0$, then the single-harmonic control
$v^*(t) = \bar v + q^* \sin(\omega^* t)$ satisfies the energy constraint, achieves
$\mathrm{GOE}(v^*) = \frac{1}{2}\lambda^*$, and maximizes $\mathrm{GOE}(v)$ over all
energy-constrained multi-harmonic controls. -/
theorem prop_13_optimal_singleHarmonic_of_pos
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm)
    {ωStar lamStar : ℝ} {qStar : κ → ℝ}
    (hωStar : 0 < ωStar) (hlamStar : 0 < lamStar)
    (hq_norm : dotProduct qStar qStar = 1)
    (hq_eig : (freqGainMatrix A B Q ωStar).mulVec qStar = lamStar • qStar)
    (hbound : ∀ ω : ℝ, 0 < ω → ∀ c : κ → ℝ,
      dotProduct c ((freqGainMatrix A B Q ω).mulVec c) ≤ lamStar * dotProduct c c)
    (vBar : κ → ℝ) :
    (∑ k ∈ ({1} : Finset ℕ), dotProduct ((fun _ : ℕ ↦ qStar) k) ((fun _ : ℕ ↦ qStar) k) ≤ 1) ∧
    gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ωStar)
      (harmonicControl vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0))
      (harmonicOrbit A B vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0)) =
      (1 / 2 : ℝ) * lamStar ∧
    ∀ (K : Finset ℕ) (_ : ∀ k ∈ K, 0 < k) (ω : ℝ) (_ : 0 < ω)
      (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ),
      ∑ k ∈ K, dotProduct (c k) (c k) ≤ 1 →
      gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
        (harmonicControl vBar K ω c η) (harmonicOrbit A B vBar K ω c η) ≤
      gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ωStar)
        (harmonicControl vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0))
        (harmonicOrbit A B vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0)) := by
  have hval :
      gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ωStar)
        (harmonicControl vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0))
        (harmonicOrbit A B vBar {1} ωStar (fun _ ↦ qStar) (fun _ ↦ 0)) =
      (1 / 2 : ℝ) * lamStar := by
    rw [prop_9_gainOfEntrainment_harmonicControl hA B hQ vBar {1} (by simp) hωStar
      (fun _ ↦ qStar) (fun _ ↦ 0)]
    simp only [Finset.sum_singleton, Nat.cast_one, one_mul, hq_eig, dotProduct_smul,
      smul_eq_mul, hq_norm, mul_one]
  refine ⟨by simp [hq_norm], hval, fun K hK ω hω c η henergy ↦ ?_⟩
  rw [hval]
  have hle := prop_13_gainOfEntrainment_le_of_energy_constraint
    hA B hQ hbound vBar K hK hω c η henergy
  have hmax_eq : max (0 : ℝ) ((1 / 2 : ℝ) * lamStar) = (1 / 2 : ℝ) * lamStar :=
    max_eq_right (by linarith)
  rwa [hmax_eq] at hle

/-- **Proposition 13, nonpositive maximal eigenvalue case (`\label{prop:maxi}`, `main.tex`,
line 1293)**: if $\lambda^* \le 0$, then every energy-constrained multi-harmonic control has
$\mathrm{GOE}(v) \le 0 = \mathrm{GOE}(\bar v)$, so the constant control $u(t) \equiv \bar v$ is
optimal. -/
theorem prop_13_optimal_const_of_nonpos
    [Fintype ι] [DecidableEq ι] [Fintype κ]
    {A : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (B : Matrix ι κ ℝ)
    {Q : Matrix ι ι ℝ} (hQ : Q.IsSymm) {lamStar : ℝ} (hlamStar : lamStar ≤ 0)
    (hbound : ∀ ω : ℝ, 0 < ω → ∀ c : κ → ℝ,
      dotProduct c ((freqGainMatrix A B Q ω).mulVec c) ≤ lamStar * dotProduct c c)
    (vBar : κ → ℝ) (K : Finset ℕ) (hK : ∀ k ∈ K, 0 < k)
    {ω : ℝ} (hω : 0 < ω) (c : ℕ → (κ → ℝ)) (η : ℕ → ℝ)
    (henergy : ∑ k ∈ K, dotProduct (c k) (c k) ≤ 1) :
    gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
      (harmonicControl vBar K ω c η) (harmonicOrbit A B vBar K ω c η) ≤
    gainOfEntrainment A B (quadOutput Q) (2 * Real.pi / ω)
      (fun _ ↦ vBar) (fun _ ↦ equilibrium A B vBar) := by
  have hT : 2 * Real.pi / ω ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω.ne'
  rw [gainOfEntrainment_const hT]
  have hle := prop_13_gainOfEntrainment_le_of_energy_constraint
    hA B hQ hbound vBar K hK hω c η henergy
  have hmax_eq : max (0 : ℝ) ((1 / 2 : ℝ) * lamStar) = 0 :=
    max_eq_left (by linarith)
  rwa [hmax_eq] at hle

end Papers.arxiv_2606_23149

end
