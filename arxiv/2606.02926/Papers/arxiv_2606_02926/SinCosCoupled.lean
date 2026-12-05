module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Skvortsov, Yilin Xia, Ojaswa Garg,
   Shawn Bowers, Bertram Ludäscher, "Diamonds Are Forever: Stabilization Semantics for
   Unrestricted Aggregation and Recursion in Logica", arXiv:2606.02926,
   https://arxiv.org/abs/2606.02926. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2606_02926.Interpretations

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Coupled-Predicate Sine/Cosine Euler Program: Repaired `ω`-Limit Theorem

This module proves the repaired coupled-predicate version of Theorem `thm:sincos`
(`main.tex:257-261, 693-705`) of Skvortsov et al., *Diamonds Are Forever: Stabilization Semantics
for Unrestricted Aggregation and Recursion in Logica* (`arXiv:2606.02926`), under standard Lean
axioms.

## Main definitions

- `CoupledSCAtom`, `CoupledSCOutput`, `coupledSCProj`, `coupledSCEmbed`, `coupledSCTarget`,
  `sincosCoupledNMFS`: the coupled single-predicate Euler program updating `(S, C)` jointly as
  `SC(t) = (s, c)`.

## Main results

- `sincos_coupled_omegaLimit`: coupling `(S, C)` into `SC(t) = (s, c)` yields
  `{(t, sin t, cos t) | t ∈ [0, 2π]}` as an `ω`-limit interpretation on the `SC` output projection
  via an elementary uniform variable-step Euler convergence bound in `ℂ`.
-/

public section

namespace Papers.arxiv_2606_02926

/-! ### 2. Coupled-Predicate Sine/Cosine Program: Repaired `ω`-Limit Theorem -/

section SinCosCoupled

/-- Ground atoms for the coupled-predicate sine/cosine Logica program where `(S, C)` is updated
jointly as a single predicate `SC(t) = (s, c)`. -/
inductive CoupledSCAtom where
  /-- Counter `L() = n`. -/
  | counter (n : ℕ)
  /-- Step size `Infinitesimal() = dt`. -/
  | inf (dt : ℝ)
  /-- Coupled state `SC(t) = (s, c)`. -/
  | sc (t s c : ℝ)

/-- Output atoms belonging to the coupled predicate `SC(t) = (s, c)`. -/
@[ext]
structure CoupledSCOutput where
  /-- Time coordinate `t`. -/
  t : ℝ
  /-- Sine approximation `s`. -/
  s : ℝ
  /-- Cosine approximation `c`. -/
  c : ℝ

/-- Projection of a `CoupledSCAtom` state onto the `SC` output predicate. -/
def coupledSCProj (T : Set CoupledSCAtom) : Set CoupledSCOutput :=
  {a | CoupledSCAtom.sc a.t a.s a.c ∈ T}

/-- Euclidean Herbrand embedding `SC(t, s, c) ↦ (0, t, s, c) ∈ ℝ⁴` (`def:hausdorff`). -/
noncomputable def coupledSCEmbed (a : CoupledSCOutput) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![0, a.t, a.s, a.c]

/-- `coupledSCEmbed` is injective. -/
theorem coupledSCEmbed_injective : Function.Injective coupledSCEmbed := by
  intro a₁ a₂ h
  have h1 : (coupledSCEmbed a₁).ofLp 1 = (coupledSCEmbed a₂).ofLp 1 :=
    congrFun (congrArg WithLp.ofLp h) 1
  have h2 : (coupledSCEmbed a₁).ofLp 2 = (coupledSCEmbed a₂).ofLp 2 :=
    congrFun (congrArg WithLp.ofLp h) 2
  have h3 : (coupledSCEmbed a₁).ofLp 3 = (coupledSCEmbed a₂).ofLp 3 :=
    congrFun (congrArg WithLp.ofLp h) 3
  ext
  · simpa [coupledSCEmbed] using h1
  · simpa [coupledSCEmbed] using h2
  · simpa [coupledSCEmbed] using h3

/-- Target compact set `{SC(t, sin t, cos t) | t ∈ [0, 2π]}`. -/
noncomputable def coupledSCTarget : Set CoupledSCOutput :=
  (fun t ↦ (⟨t, Real.sin t, Real.cos t⟩ : CoupledSCOutput)) '' Set.Icc 0 (2 * Real.pi)

/-- `coupledSCTarget` belongs to `CompactStates coupledSCEmbed`. -/
theorem coupledSCTarget_mem_compactStates :
    coupledSCTarget ∈ CompactStates coupledSCEmbed := by
  rw [mem_compactStates_iff]
  have hIcc : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
  have hcont : Continuous fun t : ℝ ↦ coupledSCEmbed ⟨t, Real.sin t, Real.cos t⟩ := by
    have hpi : Continuous fun t : ℝ ↦ (![0, t, Real.sin t, Real.cos t] : Fin 4 → ℝ) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact continuous_const
      · exact continuous_id
      · exact Real.continuous_sin
      · exact Real.continuous_cos
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 ↦ ℝ)).comp hpi
  rw [coupledSCTarget, ← Set.image_comp]
  exact hIcc.image hcont

/-- Rewrite rule `w_L` of the coupled sine/cosine program. -/
noncomputable def coupledRewriteL (T : Set CoupledSCAtom) : Set CoupledSCAtom := by
  classical
  exact {a ∈ T | ∀ n, a ≠ .counter n} ∪
    if ∃ n, CoupledSCAtom.counter n ∈ T then
      {a | ∃ n, CoupledSCAtom.counter n ∈ T ∧ a = .counter (n + 1)}
    else {.counter 1}

/-- Rewrite rule `w_Infinitesimal` of the coupled sine/cosine program. -/
def coupledRewriteInf (T : Set CoupledSCAtom) : Set CoupledSCAtom :=
  {a ∈ T | ∀ dt, a ≠ .inf dt} ∪
    {a | ∃ n : ℕ, CoupledSCAtom.counter n ∈ T ∧ a = .inf (1 / (n : ℝ))}

/-- Rewrite rule `w_SC` of the coupled sine/cosine program (restricted to `t ≤ 2π`). -/
def coupledRewriteSC (T : Set CoupledSCAtom) : Set CoupledSCAtom :=
  {a ∈ T | ∀ t s c, a ≠ .sc t s c} ∪
    {.sc 0 0 1} ∪
    {a | ∃ t s c dt, CoupledSCAtom.sc t s c ∈ T ∧ CoupledSCAtom.inf dt ∈ T ∧
      t + dt ≤ 2 * Real.pi ∧ a = .sc (t + dt) (s + c * dt) (c - s * dt)}

/-- The nonmonotonic formal system of the coupled sine/cosine Euler program. -/
noncomputable def sincosCoupledNMFS : NMFS CoupledSCAtom where
  axioms := ∅
  rules := {coupledRewriteL, coupledRewriteInf, coupledRewriteSC}

/-! #### Elementary Variable-Step Euler Error Bound in `ℂ` -/

private lemma one_sub_cos_le_half_sq {h : ℝ} (hh : 0 ≤ h) : 1 - Real.cos h ≤ h ^ 2 / 2 := by
  have hmono : MonotoneOn (fun x : ℝ ↦ x ^ 2 / 2 - (1 - Real.cos x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      have := ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).div_const 2
      convert this using 1
      · ext y; ring
      · ring
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 - Real.cos y) (Real.sin x) x := by
      have := (hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x)
      convert this using 1
      ring
    rw [(h1.fun_sub h2).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
    linarith [Real.sin_le hx0]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) hh hh
  simp at h0
  linarith

private lemma sub_sin_le_half_sq {h : ℝ} (hh : 0 ≤ h) : h - Real.sin h ≤ h ^ 2 / 2 := by
  have hmono1 : MonotoneOn (fun x : ℝ ↦ x - (1 - Real.cos x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop) fun x _ ↦ ?_
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 - Real.cos y) (Real.sin x) x := by
      have := (hasDerivAt_const x (1 : ℝ)).fun_sub (Real.hasDerivAt_cos x)
      convert this using 1
      ring
    rw [((hasDerivAt_id' x).fun_sub h2).deriv]
    linarith [Real.sin_le_one x]
  have hmono2 : MonotoneOn (fun x : ℝ ↦ x ^ 2 / 2 - (x - Real.sin x)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop) fun x hx ↦ ?_
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
      have := ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).div_const 2
      convert this using 1
      · ext y; ring
      · ring
    have h2 : HasDerivAt (fun y : ℝ ↦ y - Real.sin y) (1 - Real.cos x) x :=
      (hasDerivAt_id' x).fun_sub (Real.hasDerivAt_sin x)
    rw [(h1.fun_sub h2).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa using hx)
    have h0 := hmono1 (Set.mem_Ici.mpr le_rfl) hx0 hx0
    simp at h0
    linarith
  have h0 := hmono2 (Set.mem_Ici.mpr le_rfl) hh hh
  simp at h0
  linarith

private lemma norm_one_add_I_mul_le_exp {h : ℝ} :
    ‖(1 : ℂ) + Complex.I * (h : ℂ)‖ ≤ Real.exp (h ^ 2 / 2) := by
  have hsq : ‖(1 : ℂ) + Complex.I * (h : ℂ)‖ ^ 2 = 1 + h ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  have hle1 : ‖(1 : ℂ) + Complex.I * (h : ℂ)‖ ≤ 1 + h ^ 2 / 2 := by
    have hnonneg : 0 ≤ 1 + h ^ 2 / 2 := by positivity
    nlinarith [sq_nonneg (h ^ 2 / 2), norm_nonneg ((1 : ℂ) + Complex.I * (h : ℂ))]
  exact hle1.trans (by linarith [Real.add_one_le_exp (h ^ 2 / 2)])

private lemma norm_euler_local_err {h : ℝ} (hh : 0 ≤ h) :
    ‖((1 : ℂ) + Complex.I * (h : ℂ)) - Complex.exp ((h : ℂ) * Complex.I)‖ ≤ h ^ 2 := by
  rw [Complex.exp_mul_I]
  have hsplit : ((1 : ℂ) + Complex.I * (h : ℂ)) - (Complex.cos h + Complex.sin h * Complex.I) =
      ((1 - Real.cos h : ℝ) : ℂ) + ((h - Real.sin h : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsplit]
  have h1 : 0 ≤ 1 - Real.cos h := by linarith [Real.cos_le_one h]
  have h2 : 0 ≤ h - Real.sin h := by linarith [Real.sin_le hh]
  calc
    ‖((1 - Real.cos h : ℝ) : ℂ) + ((h - Real.sin h : ℝ) : ℂ) * Complex.I‖
        ≤ ‖((1 - Real.cos h : ℝ) : ℂ)‖ + ‖((h - Real.sin h : ℝ) : ℂ) * Complex.I‖ :=
          norm_add_le _ _
    _ = |1 - Real.cos h| + |h - Real.sin h| := by
          rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs]
    _ = (1 - Real.cos h) + (h - Real.sin h) := by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
    _ ≤ h ^ 2 / 2 + h ^ 2 / 2 := add_le_add (one_sub_cos_le_half_sq hh) (sub_sin_le_half_sq hh)
    _ = h ^ 2 := by ring

/-- Variable-step complex Euler product `∏_{h ∈ hs} (1 + i h)`. -/
noncomputable def eulerComplexProd (hs : List ℝ) : ℂ :=
  (hs.map fun (h : ℝ) ↦ (1 : ℂ) + Complex.I * (h : ℂ)).prod

private lemma eulerComplexProd_nil : eulerComplexProd [] = 1 := rfl

private lemma eulerComplexProd_cons (h : ℝ) (rest : List ℝ) :
    eulerComplexProd (h :: rest) = ((1 : ℂ) + Complex.I * (h : ℂ)) * eulerComplexProd rest := rfl

private lemma eulerComplexProd_err (hmax : ℝ) (hhmax : 0 ≤ hmax) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h ∧ h ≤ hmax) :
    ‖eulerComplexProd hs - Complex.exp ((hs.sum : ℝ) * Complex.I)‖ ≤
      Real.exp (hmax * hs.sum / 2) * (hmax * hs.sum) := by
  induction hs with
  | nil =>
    simp [eulerComplexProd_nil]
  | cons h rest ih =>
    have hh0 : 0 ≤ h := (hhs h List.mem_cons_self).1
    have hhm : h ≤ hmax := (hhs h List.mem_cons_self).2
    have hrest : ∀ x ∈ rest, 0 ≤ x ∧ x ≤ hmax := fun x hx ↦ hhs x (List.mem_cons_of_mem h hx)
    have hrest_sum_nn : 0 ≤ rest.sum := List.sum_nonneg fun x hx ↦ (hrest x hx).1
    have ih' := ih hrest
    have hdecomp : eulerComplexProd (h :: rest) -
        Complex.exp (((h :: rest).sum : ℝ) * Complex.I) =
        ((1 : ℂ) + Complex.I * (h : ℂ)) *
          (eulerComplexProd rest - Complex.exp ((rest.sum : ℝ) * Complex.I)) +
        (((1 : ℂ) + Complex.I * (h : ℂ)) - Complex.exp ((h : ℂ) * Complex.I)) *
          Complex.exp ((rest.sum : ℝ) * Complex.I) := by
      rw [eulerComplexProd_cons, List.sum_cons, Complex.ofReal_add,
        add_mul (h : ℂ) (rest.sum : ℂ) Complex.I, Complex.exp_add]
      ring
    rw [hdecomp]
    have hexp_norm : ‖Complex.exp ((rest.sum : ℝ) * Complex.I)‖ = 1 :=
      Complex.norm_exp_ofReal_mul_I rest.sum
    have h1 : ‖((1 : ℂ) + Complex.I * (h : ℂ)) *
        (eulerComplexProd rest - Complex.exp ((rest.sum : ℝ) * Complex.I))‖ ≤
        Real.exp (hmax * (h + rest.sum) / 2) * (hmax * rest.sum) := by
      rw [norm_mul]
      have hmul1 : ‖(1 : ℂ) + Complex.I * (h : ℂ)‖ *
          ‖eulerComplexProd rest - Complex.exp ((rest.sum : ℝ) * Complex.I)‖ ≤
          Real.exp (h ^ 2 / 2) * (Real.exp (hmax * rest.sum / 2) * (hmax * rest.sum)) :=
        mul_le_mul norm_one_add_I_mul_le_exp ih' (norm_nonneg _) (Real.exp_nonneg _)
      have hsq_le : h ^ 2 / 2 ≤ hmax * h / 2 := by nlinarith
      have hexp_le : Real.exp (h ^ 2 / 2) * Real.exp (hmax * rest.sum / 2) ≤
          Real.exp (hmax * (h + rest.sum) / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        ‖(1 : ℂ) + Complex.I * (h : ℂ)‖ *
            ‖eulerComplexProd rest - Complex.exp ((rest.sum : ℝ) * Complex.I)‖
            ≤ (Real.exp (h ^ 2 / 2) * Real.exp (hmax * rest.sum / 2)) * (hmax * rest.sum) := by
              linarith
        _ ≤ Real.exp (hmax * (h + rest.sum) / 2) * (hmax * rest.sum) :=
              mul_le_mul_of_nonneg_right hexp_le (mul_nonneg hhmax hrest_sum_nn)
    have h2 : ‖(((1 : ℂ) + Complex.I * (h : ℂ)) - Complex.exp ((h : ℂ) * Complex.I)) *
        Complex.exp ((rest.sum : ℝ) * Complex.I)‖ ≤
        Real.exp (hmax * (h + rest.sum) / 2) * (hmax * h) := by
      rw [norm_mul, hexp_norm, mul_one]
      have hge1 : 1 ≤ Real.exp (hmax * (h + rest.sum) / 2) :=
        Real.one_le_exp (by positivity)
      have hsq_le : h ^ 2 ≤ hmax * h := by nlinarith
      calc
        ‖((1 : ℂ) + Complex.I * (h : ℂ)) - Complex.exp ((h : ℂ) * Complex.I)‖
            ≤ h ^ 2 := norm_euler_local_err hh0
        _ ≤ hmax * h := hsq_le
        _ = 1 * (hmax * h) := (one_mul _).symm
        _ ≤ Real.exp (hmax * (h + rest.sum) / 2) * (hmax * h) :=
              mul_le_mul_of_nonneg_right hge1 (mul_nonneg hhmax hh0)
    calc
      ‖((1 : ℂ) + Complex.I * (h : ℂ)) *
          (eulerComplexProd rest - Complex.exp ((rest.sum : ℝ) * Complex.I)) +
        (((1 : ℂ) + Complex.I * (h : ℂ)) - Complex.exp ((h : ℂ) * Complex.I)) *
          Complex.exp ((rest.sum : ℝ) * Complex.I)‖
          ≤ Real.exp (hmax * (h + rest.sum) / 2) * (hmax * rest.sum) +
              Real.exp (hmax * (h + rest.sum) / 2) * (hmax * h) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
      _ = Real.exp (hmax * (h :: rest).sum / 2) * (hmax * (h :: rest).sum) := by
            simp only [List.sum_cons]; ring

private def IsEulerPoint (hmax t s c : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 2 * Real.pi ∧
    ∃ hs : List ℝ, (∀ h ∈ hs, 0 ≤ h ∧ h ≤ hmax) ∧
      hs.sum = t ∧ (c : ℂ) + Complex.I * (s : ℂ) = eulerComplexProd hs

private lemma isEulerPoint_zero {hmax : ℝ} : IsEulerPoint hmax 0 0 1 := by
  refine ⟨le_rfl, by positivity, [], ?_, rfl, ?_⟩
  · intro _ h; exact False.elim (List.not_mem_nil h)
  · simp [eulerComplexProd_nil]

private lemma isEulerPoint_step {hmax t s c dt : ℝ} (hp : IsEulerPoint hmax t s c)
    (hdt0 : 0 ≤ dt) (hdtm : dt ≤ hmax) (hle : t + dt ≤ 2 * Real.pi) :
    IsEulerPoint hmax (t + dt) (s + c * dt) (c - s * dt) := by
  rcases hp with ⟨ht0, _, hs, hhs, hsum, hprod⟩
  refine ⟨by linarith, hle, dt :: hs, ?_, by simp [hsum, add_comm], ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hdt0, hdtm⟩
    · exact hhs x hx'
  · rw [eulerComplexProd_cons, ← hprod]
    push_cast
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -((s : ℂ) * (dt : ℂ)) * hI2

private lemma dist_coupled_of_isEulerPoint {hmax t s c : ℝ} (hhmax : 0 ≤ hmax)
    (hp : IsEulerPoint hmax t s c) :
    dist (coupledSCEmbed ⟨t, s, c⟩) (coupledSCEmbed ⟨t, Real.sin t, Real.cos t⟩) ≤
      Real.exp (Real.pi * hmax) * (2 * Real.pi * hmax) := by
  rcases hp with ⟨ht0, ht2pi, hs, hhs, hsum, hprod⟩
  have herr := eulerComplexProd_err hmax hhmax hs hhs
  rw [hsum, ← hprod] at herr
  have hnorm_eq :
      dist (coupledSCEmbed ⟨t, s, c⟩) (coupledSCEmbed ⟨t, Real.sin t, Real.cos t⟩) =
        ‖((c : ℂ) + Complex.I * (s : ℂ)) - Complex.exp ((t : ℂ) * Complex.I)‖ := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
    simp only [coupledSCEmbed, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      dist_self, zero_pow two_ne_zero, zero_add, Real.dist_eq]
    rw [Complex.exp_mul_I, Complex.norm_def, Complex.normSq_apply]
    congr 1
    have hre : (((c : ℂ) + Complex.I * (s : ℂ)) - (Complex.cos t + Complex.sin t * Complex.I)).re =
        c - Real.cos t := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have him : (((c : ℂ) + Complex.I * (s : ℂ)) - (Complex.cos t + Complex.sin t * Complex.I)).im =
        s - Real.sin t := by
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rw [hre, him, sq_abs, sq_abs]
    ring
  rw [hnorm_eq]
  have hmon1 : Real.exp (hmax * t / 2) ≤ Real.exp (Real.pi * hmax) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hmon2 : hmax * t ≤ 2 * Real.pi * hmax := by nlinarith
  exact herr.trans (mul_le_mul hmon1 hmon2 (mul_nonneg hhmax ht0) (Real.exp_nonneg _))

private lemma dist_coupled_target_lip (x t : ℝ) :
    dist (coupledSCEmbed ⟨x, Real.sin x, Real.cos x⟩)
      (coupledSCEmbed ⟨t, Real.sin t, Real.cos t⟩) ≤ 2 * |x - t| := by
  have hsin : |Real.sin x - Real.sin t| ≤ |x - t| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x t
  have hcos : |Real.cos x - Real.cos t| ≤ |x - t| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul x t
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_four]
  simp only [coupledSCEmbed, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    dist_self, zero_pow two_ne_zero, zero_add, Real.dist_eq, sq_abs]
  have hsq : (x - t) ^ 2 + (Real.sin x - Real.sin t) ^ 2 + (Real.cos x - Real.cos t) ^ 2 ≤
      (2 * |x - t|) ^ 2 := by
    have h1 : (Real.sin x - Real.sin t) ^ 2 ≤ (x - t) ^ 2 := by
      rw [← sq_abs (Real.sin x - Real.sin t), ← sq_abs (x - t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    have h2 : (Real.cos x - Real.cos t) ^ 2 ≤ (x - t) ^ 2 := by
      rw [← sq_abs (Real.cos x - Real.cos t), ← sq_abs (x - t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hcos 2
    have h3 : (2 * |x - t|) ^ 2 = 4 * (x - t) ^ 2 := by
      rw [mul_pow, sq_abs]; ring
    linarith [sq_nonneg (x - t)]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- **Repaired Theorem `thm:sincos` (Coupled-Predicate Version)**: when `S` and `C` are updated
jointly as a single vector-valued predicate `SC(t) = (s, c)`, the Hausdorff topology on the `SC`
output projection has `coupledSCTarget = {(t, sin t, cos t) | t ∈ [0, 2π]}` as an `ω`-limit
interpretation: for every `ε > 0`, the thesis of states whose `SC` projection is compact and
within Hausdorff extended distance `< ENNReal.ofReal ε` of `coupledSCTarget` holds in
`sincosCoupledNMFS`. -/
theorem sincos_coupled_omegaLimit :
    ∀ ε : ℝ, 0 < ε →
      sincosCoupledNMFS.Holds
        {T | coupledSCProj T ∈ CompactStates coupledSCEmbed ∧
          Metric.hausdorffEDist (coupledSCEmbed '' coupledSCProj T)
            (coupledSCEmbed '' coupledSCTarget) < ENNReal.ofReal ε} := by
  classical
  have hwL : coupledRewriteL ∈ sincosCoupledNMFS.rules := Or.inl rfl
  have hwInf : coupledRewriteInf ∈ sincosCoupledNMFS.rules := Or.inr (Or.inl rfl)
  have hwSC : coupledRewriteSC ∈ sincosCoupledNMFS.rules := Or.inr (Or.inr rfl)
  have hbasic : ∀ T, sincosCoupledNMFS.IsState T →
      T.Finite ∧
      ((∀ n, CoupledSCAtom.counter n ∉ T) ∨ ∃ n ≥ 1, ∀ m, CoupledSCAtom.counter m ∈ T ↔ m = n) ∧
      (∀ dt, CoupledSCAtom.inf dt ∈ T → 0 < dt) ∧
      (∀ t s c, CoupledSCAtom.sc t s c ∈ T → 0 ≤ t) := by
    intro T hT
    have hreach := sincosCoupledNMFS.isState_iff_reachable.mp hT
    refine sincosCoupledNMFS.reachable_induction
      (motive := fun U _ ↦ U.Finite ∧
        ((∀ n, CoupledSCAtom.counter n ∉ U) ∨ ∃ n ≥ 1, ∀ m, CoupledSCAtom.counter m ∈ U ↔ m = n) ∧
        (∀ dt, CoupledSCAtom.inf dt ∈ U → 0 < dt) ∧
        (∀ t s c, CoupledSCAtom.sc t s c ∈ U → 0 ≤ t))
      ⟨Set.finite_empty, Or.inl fun _ h ↦ h, fun _ h ↦ False.elim h,
        fun _ _ _ h ↦ False.elim h⟩ ?_ hreach
    intro b c _ hstep ih
    rcases ih with ⟨hfin, hcnt, hinf, hsc⟩
    rcases sincosCoupledNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
    rcases hw with rfl | rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_⟩
      · unfold coupledRewriteL
        refine (hfin.subset (Set.sep_subset b _)).union ?_
        split_ifs
        · rcases hcnt with hnone | ⟨n, _, huniq⟩
          · refine Set.finite_empty.subset ?_; rintro _ ⟨m, hm, _⟩; exact absurd hm (hnone m)
          · refine (Set.finite_singleton (.counter (n + 1))).subset ?_
            rintro _ ⟨m, hm, rfl⟩; rw [(huniq m).mp hm]; rfl
        · exact Set.finite_singleton _
      · rcases hcnt with hnone | ⟨n, hn, huniq⟩
        · refine Or.inr ⟨1, le_rfl, fun m ↦ ?_⟩
          have hnot : ¬ ∃ k, CoupledSCAtom.counter k ∈ b := fun ⟨k, hk⟩ ↦ hnone k hk
          simp [coupledRewriteL, hnot]
        · refine Or.inr ⟨n + 1, by omega, fun m ↦ ?_⟩
          have hex : ∃ k, CoupledSCAtom.counter k ∈ b := ⟨n, (huniq n).mpr rfl⟩
          simp only [coupledRewriteL, Set.mem_union, Set.mem_ofPred_eq,
            CoupledSCAtom.counter.injEq, hex, ite_true]
          constructor
          · rintro (⟨_, hne⟩ | ⟨k, hk, hmk⟩)
            · exact absurd rfl (hne m)
            · rw [(huniq k).mp hk] at hmk; exact hmk
          · intro hm; subst hm; exact Or.inr ⟨n, (huniq n).mpr rfl, rfl⟩
      · intro dt hdt
        rcases hdt with ⟨hb, _⟩ | hbad
        · exact hinf dt hb
        · split_ifs at hbad
          · rcases hbad with ⟨_, _, hEq⟩; cases hEq
          · cases hbad
      · intro t s c htsc
        rcases htsc with ⟨hb, _⟩ | hbad
        · exact hsc t s c hb
        · split_ifs at hbad
          · rcases hbad with ⟨_, _, hEq⟩; cases hEq
          · cases hbad
    · refine ⟨?_, ?_, ?_, ?_⟩
      · unfold coupledRewriteInf
        refine (hfin.subset (Set.sep_subset b _)).union ?_
        rcases hcnt with hnone | ⟨n, _, huniq⟩
        · refine Set.finite_empty.subset ?_; rintro _ ⟨m, hm, _⟩; exact absurd hm (hnone m)
        · refine (Set.finite_singleton (.inf (1 / (n : ℝ)))).subset ?_
          rintro _ ⟨m, hm, rfl⟩; rw [(huniq m).mp hm]; rfl
      · rcases hcnt with hnone | ⟨n, hn, huniq⟩
        · exact Or.inl fun m hm ↦ by
            rcases hm with ⟨hb, _⟩ | ⟨_, _, hEq⟩
            · exact hnone m hb
            · cases hEq
        · refine Or.inr ⟨n, hn, fun m ↦ ?_⟩
          constructor
          · rintro (⟨hb, _⟩ | ⟨_, _, hEq⟩)
            · exact (huniq m).mp hb
            · cases hEq
          · intro hm; exact Or.inl ⟨(huniq m).mpr hm, fun _ h ↦ by cases h⟩
      · intro dt hdt
        rcases hdt with ⟨_, hne⟩ | ⟨n, hn, hEq⟩
        · exact absurd rfl (hne dt)
        · cases hEq
          rcases hcnt with hnone | ⟨k, hk, huniq⟩
          · exact absurd hn (hnone n)
          · rw [(huniq n).mp hn]; positivity
      · intro t s c htsc
        rcases htsc with ⟨hb, _⟩ | ⟨_, _, hEq⟩
        · exact hsc t s c hb
        · cases hEq
    · have hprod_fin : {a | ∃ t s c dt, CoupledSCAtom.sc t s c ∈ b ∧ CoupledSCAtom.inf dt ∈ b ∧
          t + dt ≤ 2 * Real.pi ∧
          a = CoupledSCAtom.sc (t + dt) (s + c * dt) (c - s * dt)}.Finite := by
        let F : CoupledSCAtom × CoupledSCAtom → CoupledSCAtom := fun p ↦
          match p with
          | (.sc t s c, .inf dt) => .sc (t + dt) (s + c * dt) (c - s * dt)
          | _ => .sc 0 0 1
        refine ((hfin.prod hfin).image F).subset ?_
        rintro _ ⟨t, s, c, dt, hSC, hI, _, rfl⟩
        exact ⟨(CoupledSCAtom.sc t s c, CoupledSCAtom.inf dt), ⟨hSC, hI⟩, rfl⟩
      refine ⟨((hfin.subset (Set.sep_subset b _)).union
          (Set.finite_singleton _)).union hprod_fin,
        ?_, ?_, ?_⟩
      · rcases hcnt with hnone | ⟨n, hn, huniq⟩
        · exact Or.inl fun m hm ↦ by
            rcases hm with (⟨hb, _⟩ | h0) | ⟨_, _, _, _, _, _, _, hEq⟩
            · exact hnone m hb
            · cases h0
            · cases hEq
        · refine Or.inr ⟨n, hn, fun m ↦ ?_⟩
          constructor
          · rintro ((⟨hb, _⟩ | h0) | ⟨_, _, _, _, _, _, _, hEq⟩)
            · exact (huniq m).mp hb
            · cases h0
            · cases hEq
          · intro hm; exact Or.inl (Or.inl ⟨(huniq m).mpr hm, fun _ _ _ h ↦ by cases h⟩)
      · intro dt hdt
        rcases hdt with (⟨hb, _⟩ | h0) | ⟨_, _, _, _, _, _, _, hEq⟩
        · exact hinf dt hb
        · cases h0
        · cases hEq
      · intro t s c htsc
        rcases htsc with (⟨_, hne⟩ | h0) | ⟨t', s', c', dt, hSC, hI, _, hEq⟩
        · exact absurd rfl (hne t s c)
        · cases h0; exact le_rfl
        · cases hEq; linarith [hsc t' s' c' hSC, hinf dt hI]
  intro ε hε
  have htend_err : Filter.Tendsto
      (fun L : ℕ ↦ 2 * (1 / (L : ℝ)) +
        Real.exp (Real.pi * (1 / (L : ℝ))) * (2 * Real.pi * (1 / (L : ℝ))))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun L : ℕ ↦ (1 : ℝ) / (L : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h1 := h0.const_mul (2 : ℝ)
    have h2 : Filter.Tendsto (fun L : ℕ ↦ Real.exp (Real.pi * (1 / (L : ℝ))))
        Filter.atTop (nhds (Real.exp (Real.pi * 0))) :=
      (Real.continuous_exp.tendsto _).comp (h0.const_mul Real.pi)
    have h3 := h0.const_mul (2 * Real.pi)
    have hsum := h1.add (h2.mul h3)
    simpa using hsum
  obtain ⟨L₀', hL₀'⟩ := (Metric.tendsto_atTop.mp htend_err) ε hε
  let L₀ : ℕ := max L₀' 1
  have hL₀_ge1 : 1 ≤ L₀ := le_max_right L₀' 1
  let hmax : ℝ := 1 / (L₀ : ℝ)
  have hhmax_pos : 0 < hmax := by positivity
  have herr_lt : 2 * hmax + Real.exp (Real.pi * hmax) * (2 * Real.pi * hmax) < ε := by
    have hd := hL₀' L₀ (le_max_left L₀' 1)
    have hnn : 0 ≤ 2 * hmax + Real.exp (Real.pi * hmax) * (2 * Real.pi * hmax) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
    exact hd
  let Good (U : Set CoupledSCAtom) : Prop :=
    U.Finite ∧
    (∃ n ≥ L₀, ∀ m, CoupledSCAtom.counter m ∈ U ↔ m = n) ∧
    (∃ dt, (0 < dt ∧ dt ≤ hmax) ∧ ∀ d, CoupledSCAtom.inf d ∈ U ↔ d = dt) ∧
    (∀ t s c, CoupledSCAtom.sc t s c ∈ U → IsEulerPoint hmax t s c) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∃ t s c, CoupledSCAtom.sc t s c ∈ U ∧ 0 ≤ x - t ∧ x - t ≤ hmax)
  have hGood_close : ∀ U, Good U →
      coupledSCProj U ∈ CompactStates coupledSCEmbed ∧
      Metric.hausdorffEDist (coupledSCEmbed '' coupledSCProj U)
        (coupledSCEmbed '' coupledSCTarget) < ENNReal.ofReal ε := by
    intro U ⟨hfinU, _, _, hEuler, hDense⟩
    have hproj_fin : (coupledSCProj U).Finite := by
      let f : CoupledSCAtom → CoupledSCOutput := fun a ↦
        match a with | .sc t s c => ⟨t, s, c⟩ | _ => ⟨0, 0, 0⟩
      refine (hfinU.image f).subset ?_
      intro a ha
      exact ⟨.sc a.t a.s a.c, ha, rfl⟩
    refine ⟨finite_mem_compactStates hproj_fin, ?_⟩
    let B : ℝ := 2 * hmax + Real.exp (Real.pi * hmax) * (2 * Real.pi * hmax)
    have hleB : Metric.hausdorffEDist (coupledSCEmbed '' coupledSCProj U)
        (coupledSCEmbed '' coupledSCTarget) ≤ ENNReal.ofReal B := by
      refine Metric.hausdorffEDist_le_of_mem_edist ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩
        have hep := hEuler a.t a.s a.c ha
        refine ⟨coupledSCEmbed ⟨a.t, Real.sin a.t, Real.cos a.t⟩,
          ⟨⟨a.t, Real.sin a.t, Real.cos a.t⟩, ⟨a.t, ⟨hep.1, hep.2.1⟩, rfl⟩, rfl⟩, ?_⟩
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := dist_coupled_of_isEulerPoint hhmax_pos.le hep
        linarith
      · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        obtain ⟨t, s, c, htsc, hlo, hhi⟩ := hDense x hx
        have hep := hEuler t s c htsc
        refine ⟨coupledSCEmbed ⟨t, s, c⟩, ⟨⟨t, s, c⟩, htsc, rfl⟩, ?_⟩
        rw [edist_dist]
        refine ENNReal.ofReal_le_ofReal ?_
        have htri := dist_triangle
          (coupledSCEmbed ⟨x, Real.sin x, Real.cos x⟩)
          (coupledSCEmbed ⟨t, Real.sin t, Real.cos t⟩)
          (coupledSCEmbed ⟨t, s, c⟩)
        have h1 : dist (coupledSCEmbed ⟨x, Real.sin x, Real.cos x⟩)
            (coupledSCEmbed ⟨t, Real.sin t, Real.cos t⟩) ≤ 2 * hmax := by
          have hl := dist_coupled_target_lip x t
          rw [abs_of_nonneg hlo] at hl
          linarith
        have h2 : dist (coupledSCEmbed ⟨t, Real.sin t, Real.cos t⟩)
            (coupledSCEmbed ⟨t, s, c⟩) ≤ Real.exp (Real.pi * hmax) * (2 * Real.pi * hmax) := by
          rw [dist_comm]
          exact dist_coupled_of_isEulerPoint hhmax_pos.le hep
        linarith
    exact hleB.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr herr_lt)
  have hGood_step : ∀ U V, Good U → sincosCoupledNMFS.Step U V → Good V := by
    intro U V ⟨hfinU, ⟨n, hnL, huniqN⟩, ⟨dt, ⟨hdt0, hdtm⟩, huniqD⟩, hEuler, hDense⟩ hstep
    rcases sincosCoupledNMFS.step_iff.mp hstep with ⟨w, hw, rfl⟩
    rcases hw with rfl | rfl | rfl
    · have hex : ∃ k, CoupledSCAtom.counter k ∈ U := ⟨n, (huniqN n).mpr rfl⟩
      have hsc_iff : ∀ t s c, CoupledSCAtom.sc t s c ∈ coupledRewriteL U ↔
          CoupledSCAtom.sc t s c ∈ U := fun t s c ↦ by
        constructor
        · rintro (⟨h, _⟩ | hbad)
          · exact h
          · simp only [hex, ite_true, Set.mem_ofPred_eq] at hbad
            rcases hbad with ⟨_, _, hEq⟩; cases hEq
        · intro h; exact Or.inl ⟨h, fun _ hc ↦ by cases hc⟩
      have hinf_iff : ∀ d, CoupledSCAtom.inf d ∈ coupledRewriteL U ↔
          CoupledSCAtom.inf d ∈ U := fun d ↦ by
        constructor
        · rintro (⟨h, _⟩ | hbad)
          · exact h
          · simp only [hex, ite_true, Set.mem_ofPred_eq] at hbad
            rcases hbad with ⟨_, _, hEq⟩; cases hEq
        · intro h; exact Or.inl ⟨h, fun _ hc ↦ by cases hc⟩
      refine ⟨?_, ⟨n + 1, by omega, fun m ↦ ?_⟩,
        ⟨dt, ⟨hdt0, hdtm⟩, fun d ↦ (hinf_iff d).trans (huniqD d)⟩,
        fun t s c h ↦ hEuler t s c ((hsc_iff t s c).mp h),
        fun x hx ↦ let ⟨t, s, c, h, h1, h2⟩ := hDense x hx
          ⟨t, s, c, (hsc_iff t s c).mpr h, h1, h2⟩⟩
      · unfold coupledRewriteL
        refine (hfinU.subset (Set.sep_subset U _)).union ?_
        simp only [hex, ite_true]
        refine (Set.finite_singleton (.counter (n + 1))).subset ?_
        rintro _ ⟨m, hm, rfl⟩; rw [(huniqN m).mp hm]; rfl
      · simp only [coupledRewriteL, Set.mem_union, Set.mem_ofPred_eq,
          CoupledSCAtom.counter.injEq, hex, ite_true]
        constructor
        · rintro (⟨_, hne⟩ | ⟨k, hk, hmk⟩)
          · exact absurd rfl (hne m)
          · rw [(huniqN k).mp hk] at hmk; exact hmk
        · intro hm; subst hm; exact Or.inr ⟨n, (huniqN n).mpr rfl, rfl⟩
    · have hsc_iff : ∀ t s c, CoupledSCAtom.sc t s c ∈ coupledRewriteInf U ↔
          CoupledSCAtom.sc t s c ∈ U := fun t s c ↦ by
        constructor
        · rintro (⟨h, _⟩ | ⟨_, _, hEq⟩)
          · exact h
          · cases hEq
        · intro h; exact Or.inl ⟨h, fun _ hc ↦ by cases hc⟩
      have hdt'_pos : 0 < 1 / (n : ℝ) := by
        have : 0 < n := by omega
        positivity
      have hdt'_le : 1 / (n : ℝ) ≤ hmax :=
        one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < L₀)) (by exact_mod_cast hnL)
      refine ⟨?_, ⟨n, hnL, fun m ↦ ?_⟩, ⟨1 / (n : ℝ), ⟨hdt'_pos, hdt'_le⟩, fun d ↦ ?_⟩,
        fun t s c h ↦ hEuler t s c ((hsc_iff t s c).mp h),
        fun x hx ↦ let ⟨t, s, c, h, h1, h2⟩ := hDense x hx
          ⟨t, s, c, (hsc_iff t s c).mpr h, h1, h2⟩⟩
      · unfold coupledRewriteInf
        refine (hfinU.subset (Set.sep_subset U _)).union ?_
        refine (Set.finite_singleton (.inf (1 / (n : ℝ)))).subset ?_
        rintro _ ⟨m, hm, rfl⟩; rw [(huniqN m).mp hm]; rfl
      · constructor
        · rintro (⟨h, _⟩ | ⟨_, _, hEq⟩)
          · exact (huniqN m).mp h
          · cases hEq
        · intro hm; exact Or.inl ⟨(huniqN m).mpr hm, fun _ hc ↦ by cases hc⟩
      · constructor
        · rintro (⟨_, hne⟩ | ⟨m, hm, hEq⟩)
          · exact absurd rfl (hne d)
          · cases hEq; rw [(huniqN m).mp hm]
        · intro hd; subst hd; exact Or.inr ⟨n, (huniqN n).mpr rfl, rfl⟩
    · have hprod_fin : {a | ∃ t s c d, CoupledSCAtom.sc t s c ∈ U ∧ CoupledSCAtom.inf d ∈ U ∧
          t + d ≤ 2 * Real.pi ∧ a = CoupledSCAtom.sc (t + d) (s + c * d) (c - s * d)}.Finite := by
        let F : CoupledSCAtom × CoupledSCAtom → CoupledSCAtom := fun p ↦
          match p with
          | (.sc t s c, .inf d) => .sc (t + d) (s + c * d) (c - s * d)
          | _ => .sc 0 0 1
        refine ((hfinU.prod hfinU).image F).subset ?_
        rintro _ ⟨t, s, c, d, hSC, hI, _, rfl⟩
        exact ⟨(CoupledSCAtom.sc t s c, CoupledSCAtom.inf d), ⟨hSC, hI⟩, rfl⟩
      refine ⟨((hfinU.subset (Set.sep_subset U _)).union
          (Set.finite_singleton _)).union hprod_fin,
        ⟨n, hnL, fun m ↦ ?_⟩, ⟨dt, ⟨hdt0, hdtm⟩, fun d ↦ ?_⟩, ?_, ?_⟩
      · constructor
        · rintro ((⟨h, _⟩ | h0) | ⟨_, _, _, _, _, _, _, hEq⟩)
          · exact (huniqN m).mp h
          · cases h0
          · cases hEq
        · intro hm; exact Or.inl (Or.inl ⟨(huniqN m).mpr hm, fun _ _ _ hc ↦ by cases hc⟩)
      · constructor
        · rintro ((⟨h, _⟩ | h0) | ⟨_, _, _, _, _, _, _, hEq⟩)
          · exact (huniqD d).mp h
          · cases h0
          · cases hEq
        · intro hd; exact Or.inl (Or.inl ⟨(huniqD d).mpr hd, fun _ _ _ hc ↦ by cases hc⟩)
      · intro t s c htsc
        rcases htsc with (⟨_, hne⟩ | h0) | ⟨t', s', c', d, hSC, hI, hle, hEq⟩
        · exact absurd rfl (hne t s c)
        · cases h0; exact isEulerPoint_zero
        · cases hEq
          have hd : d = dt := (huniqD d).mp hI
          subst hd
          exact isEulerPoint_step (hEuler t' s' c' hSC) hdt0.le hdtm hle
      · intro x hx
        by_cases hxdt : x ≤ dt
        · exact ⟨0, 0, 1, Or.inl (Or.inr rfl), by linarith [hx.1], by linarith⟩
        · have hx_sub : x - dt ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
            ⟨by linarith, by linarith [hx.2]⟩
          obtain ⟨t, s, c, hSC, hlo, hhi⟩ := hDense (x - dt) hx_sub
          have hle2pi : t + dt ≤ 2 * Real.pi := by linarith [hx.2]
          refine ⟨t + dt, s + c * dt, c - s * dt, ?_, by linarith, by linarith⟩
          exact Or.inr ⟨t, s, c, dt, hSC, (huniqD dt).mpr rfl, hle2pi, rfl⟩
  rw [sincosCoupledNMFS.holds_iff]
  intro Tᵢ hTᵢ
  obtain ⟨_, hcntᵢ, _, _⟩ := hbasic Tᵢ hTᵢ
  have hadvL : ∀ (k : ℕ) (U : Set CoupledSCAtom) (n : ℕ),
      (∀ m, CoupledSCAtom.counter m ∈ U ↔ m = n) →
      ∃ U', sincosCoupledNMFS.Reachable U U' ∧
        ∀ m, CoupledSCAtom.counter m ∈ U' ↔ m = n + k := by
    intro k
    induction k with
    | zero =>
      intro U n huniq
      exact ⟨U, sincosCoupledNMFS.reachable_refl U, by simpa using huniq⟩
    | succ k ih =>
      intro U n huniq
      obtain ⟨U₁, hreach, huniq₁⟩ := ih U n huniq
      refine ⟨coupledRewriteL U₁, sincosCoupledNMFS.reachable_tail hreach
        (sincosCoupledNMFS.step_iff.mpr ⟨coupledRewriteL, hwL, rfl⟩), fun m ↦ ?_⟩
      have hex : ∃ j, CoupledSCAtom.counter j ∈ U₁ := ⟨n + k, (huniq₁ (n + k)).mpr rfl⟩
      simp only [coupledRewriteL, Set.mem_union, Set.mem_ofPred_eq,
        CoupledSCAtom.counter.injEq, hex, ite_true]
      constructor
      · rintro (⟨_, hne⟩ | ⟨j, hj, hmj⟩)
        · exact absurd rfl (hne m)
        · rw [(huniq₁ j).mp hj] at hmj; omega
      · intro hm; exact Or.inr ⟨n + k, (huniq₁ (n + k)).mpr rfl, by omega⟩
  obtain ⟨T₁, hTᵢT₁, M, hML₀, huniqM⟩ :
      ∃ T₁, sincosCoupledNMFS.Reachable Tᵢ T₁ ∧ ∃ M ≥ L₀,
        ∀ m, CoupledSCAtom.counter m ∈ T₁ ↔ m = M := by
    rcases hcntᵢ with hnone | ⟨n, _, huniq⟩
    · have h1 : sincosCoupledNMFS.Reachable Tᵢ (coupledRewriteL Tᵢ) :=
        sincosCoupledNMFS.reachable_rule hwL
      have hnot : ¬ ∃ k, CoupledSCAtom.counter k ∈ Tᵢ := fun ⟨k, hk⟩ ↦ hnone k hk
      have huniq1 : ∀ m, CoupledSCAtom.counter m ∈ coupledRewriteL Tᵢ ↔ m = 1 := fun m ↦ by
        simp [coupledRewriteL, hnot]
      obtain ⟨T₁, h1T₁, huniq₁⟩ := hadvL L₀ (coupledRewriteL Tᵢ) 1 huniq1
      exact ⟨T₁, sincosCoupledNMFS.reachable_trans h1 h1T₁, 1 + L₀, by omega, huniq₁⟩
    · obtain ⟨T₁, hreach, huniq₁⟩ := hadvL L₀ Tᵢ n huniq
      exact ⟨T₁, hreach, n + L₀, by omega, huniq₁⟩
  let dt : ℝ := 1 / (M : ℝ)
  have hdt_pos : 0 < dt := by
    have : 0 < M := by omega
    positivity
  have hdt_le : dt ≤ hmax :=
    one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < L₀)) (by exact_mod_cast hML₀)
  let T₂ := coupledRewriteInf T₁
  have hT₁T₂ : sincosCoupledNMFS.Reachable T₁ T₂ := sincosCoupledNMFS.reachable_rule hwInf
  have hT₂_state : sincosCoupledNMFS.IsState T₂ :=
    sincosCoupledNMFS.isState_of_reachable hTᵢ (sincosCoupledNMFS.reachable_trans hTᵢT₁ hT₁T₂)
  have huniqM₂ : ∀ m, CoupledSCAtom.counter m ∈ T₂ ↔ m = M := fun m ↦ by
    constructor
    · rintro (⟨h, _⟩ | ⟨_, _, hEq⟩)
      · exact (huniqM m).mp h
      · cases hEq
    · intro hm; exact Or.inl ⟨(huniqM m).mpr hm, fun _ hc ↦ by cases hc⟩
  have huniqD₂ : ∀ d, CoupledSCAtom.inf d ∈ T₂ ↔ d = dt := fun d ↦ by
    constructor
    · rintro (⟨_, hne⟩ | ⟨m, hm, hEq⟩)
      · exact absurd rfl (hne d)
      · cases hEq; rw [(huniqM m).mp hm]
    · intro hd; subst hd; exact Or.inr ⟨M, (huniqM M).mpr rfl, rfl⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.pi / dt)
  have hK_gt : 2 * Real.pi < (K : ℝ) * dt := (div_lt_iff₀ hdt_pos).mp hK
  have hiterSC : ∀ j : ℕ,
      let U := coupledRewriteSC^[j] T₂
      sincosCoupledNMFS.Reachable T₂ U ∧
      (∀ m, CoupledSCAtom.counter m ∈ U ↔ m = M) ∧
      (∀ d, CoupledSCAtom.inf d ∈ U ↔ d = dt) ∧
      (∀ t s c, CoupledSCAtom.sc t s c ∈ U →
        IsEulerPoint hmax t s c ∨ (j : ℝ) * dt ≤ t) ∧
      (∀ r : ℕ, r < j → (r : ℝ) * dt ≤ 2 * Real.pi →
        ∃ s c, CoupledSCAtom.sc ((r : ℝ) * dt) s c ∈ U) := by
    intro j
    induction j with
    | zero =>
      refine ⟨sincosCoupledNMFS.reachable_refl T₂, huniqM₂, huniqD₂, ?_, fun _ hr _ ↦ nomatch hr⟩
      intro t s c htsc
      exact Or.inr (by simpa using (hbasic T₂ hT₂_state).2.2.2 t s c htsc)
    | succ j ih =>
      rcases ih with ⟨hreach, hcnt, hinf, hflush, hcov⟩
      let U := coupledRewriteSC^[j] T₂
      have hU' : coupledRewriteSC^[j + 1] T₂ = coupledRewriteSC U :=
        Function.iterate_succ_apply' _ _ _
      rw [hU']
      refine ⟨sincosCoupledNMFS.reachable_tail hreach
          (sincosCoupledNMFS.step_iff.mpr ⟨coupledRewriteSC, hwSC, rfl⟩),
        fun m ↦ ?_, fun d ↦ ?_, ?_, ?_⟩
      · constructor
        · rintro ((⟨h, _⟩ | h0) | ⟨_, _, _, _, _, _, _, hEq⟩)
          · exact (hcnt m).mp h
          · cases h0
          · cases hEq
        · intro hm; exact Or.inl (Or.inl ⟨(hcnt m).mpr hm, fun _ _ _ hc ↦ by cases hc⟩)
      · constructor
        · rintro ((⟨h, _⟩ | h0) | ⟨_, _, _, _, _, _, _, hEq⟩)
          · exact (hinf d).mp h
          · cases h0
          · cases hEq
        · intro hd; exact Or.inl (Or.inl ⟨(hinf d).mpr hd, fun _ _ _ hc ↦ by cases hc⟩)
      · intro t s c htsc
        rcases htsc with (⟨_, hne⟩ | h0) | ⟨t', s', c', d, hSC, hI, hle, hEq⟩
        · exact absurd rfl (hne t s c)
        · cases h0; exact Or.inl isEulerPoint_zero
        · cases hEq
          have hd : d = dt := (hinf d).mp hI
          subst hd
          rcases hflush t' s' c' hSC with hep | hge
          · exact Or.inl (isEulerPoint_step hep hdt_pos.le hdt_le hle)
          · right; push_cast; linarith
      · intro r hr hle
        cases r with
        | zero =>
          refine ⟨0, 1, ?_⟩
          simp only [Nat.cast_zero, zero_mul]
          exact Or.inl (Or.inr rfl)
        | succ r' =>
          have hr'eq : (r' : ℝ) * dt + dt = ((r' + 1 : ℕ) : ℝ) * dt := by push_cast; ring
          have hr'le : (r' : ℝ) * dt ≤ 2 * Real.pi := by linarith
          obtain ⟨s', c', hSC'⟩ := hcov r' (Nat.lt_of_succ_lt_succ hr) hr'le
          refine ⟨s' + c' * dt, c' - s' * dt, Or.inr ⟨(r' : ℝ) * dt, s', c', dt,
            hSC', (hinf dt).mpr rfl, by linarith, ?_⟩⟩
          simp [hr'eq]
  let Tⱼ := coupledRewriteSC^[K] T₂
  obtain ⟨hT₂Tⱼ, hcntⱼ, hinfⱼ, hflushⱼ, hcovⱼ⟩ := hiterSC K
  have hTᵢTⱼ : sincosCoupledNMFS.Reachable Tᵢ Tⱼ :=
    sincosCoupledNMFS.reachable_trans hTᵢT₁ (sincosCoupledNMFS.reachable_trans hT₁T₂ hT₂Tⱼ)
  have hTⱼ_state : sincosCoupledNMFS.IsState Tⱼ :=
    sincosCoupledNMFS.isState_of_reachable hTᵢ hTᵢTⱼ
  have hTⱼ_Good : Good Tⱼ := by
    refine ⟨(hbasic Tⱼ hTⱼ_state).1, ⟨M, hML₀, hcntⱼ⟩, ⟨dt, ⟨hdt_pos, hdt_le⟩, hinfⱼ⟩, ?_, ?_⟩
    · intro t s c htsc
      rcases hflushⱼ t s c htsc with hep | hge
      · exact hep
      · have hKpos : 0 < K := by
          by_contra h0
          have hK0 : K = 0 := Nat.eq_zero_of_not_pos h0
          rw [hK0] at hK_gt
          simp at hK_gt
          linarith [Real.pi_pos]
        obtain ⟨K', hKK'⟩ := Nat.exists_eq_succ_of_ne_zero hKpos.ne'
        have hle2pi : t ≤ 2 * Real.pi := by
          change CoupledSCAtom.sc t s c ∈ coupledRewriteSC^[K] T₂ at htsc
          rw [hKK', Function.iterate_succ_apply'] at htsc
          rcases htsc with (⟨_, hne⟩ | h0) | ⟨_, _, _, _, _, _, hle, hEq⟩
          · exact absurd rfl (hne t s c)
          · cases h0; positivity
          · cases hEq; exact hle
        linarith
    · intro x hx
      let r : ℕ := Nat.floor (x / dt)
      have hxdt_nn : 0 ≤ x / dt := div_nonneg hx.1 hdt_pos.le
      have hr_le : (r : ℝ) * dt ≤ x := (le_div_iff₀ hdt_pos).mp (Nat.floor_le hxdt_nn)
      have hx_lt : x < ((r : ℝ) + 1) * dt :=
        (div_lt_iff₀ hdt_pos).mp (Nat.lt_floor_add_one (x / dt))
      have hr_lt_K : r < K := by
        have h1 : (r : ℝ) * dt < (K : ℝ) * dt := lt_of_le_of_lt (hr_le.trans hx.2) hK_gt
        exact_mod_cast lt_of_mul_lt_mul_right h1 hdt_pos.le
      obtain ⟨s, c, hSC⟩ := hcovⱼ r hr_lt_K (hr_le.trans hx.2)
      exact ⟨(r : ℝ) * dt, s, c, hSC, by linarith, by linarith⟩
  refine ⟨Tⱼ, hTᵢTⱼ, fun Tₖ hjk ↦ ?_⟩
  have hTₖ_Good : Good Tₖ :=
    sincosCoupledNMFS.reachable_induction (motive := fun U _ ↦ Good U) hTⱼ_Good
      (fun {_ _} _ hstep ih ↦ hGood_step _ _ ih hstep) hjk
  exact hGood_close Tₖ hTₖ_Good

end SinCosCoupled

end Papers.arxiv_2606_02926
