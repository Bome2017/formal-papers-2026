module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Dundulis, Ramūnas Garunkštis,
   Antanas Laurinčikas, Raivydas Šimėnas, "Higher derivatives of the Gram function",
   arXiv:2610.17349, https://arxiv.org/abs/2610.17349. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_17349.DeltaDerivatives

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Higher Derivatives of $S(t)$ and $\vartheta(t)$ (Theorem 1 and Corollary 2)

This module formalizes the class of step functions `StepFunction` (`N(t)` locally constant off a
discrete jump set), the Riemann–von Mangoldt representation
$S(t) = \varphi(t) - \frac{1}{\pi}\delta(t) + F(t)$ (`eq:Sfull`), the first-derivative asymptotic
(`eq:sfirstder`), **Theorem 1** (`isBigO_iteratedDeriv_S_sub`), and **Corollary 2**
(`isBigO_iteratedDeriv_theta_sub`) for the higher derivatives of `RiemannSiegel.theta`.

## Main declarations

- `Papers.arxiv_2610_17349.StepFunction`, `Papers.arxiv_2610_17349.StepFunction.floor`.
- `Papers.arxiv_2610_17349.S`, `Papers.arxiv_2610_17349.S_def`.
- `Papers.arxiv_2610_17349.isBigO_deriv_S_sub` (`eq:sfirstder`).
- `Papers.arxiv_2610_17349.isBigO_iteratedDeriv_S_sub` (Theorem 1).
- `Papers.arxiv_2610_17349.contDiffOn_riemannSiegelTheta`,
  `Papers.arxiv_2610_17349.isBigO_iteratedDeriv_theta_sub` (Corollary 2),
  `Papers.arxiv_2610_17349.isBigO_deriv_theta_sub`.

## Source correspondence

Compiled source `gramderivatives.tex` (`arXiv:2610.17349`):
- Section 1 (`eq:thetasrelation`–`Corollary 2`, lines 128–174): definitions of $S(t)$,
  `eq:sfirstder`, Theorem 1 (`theorem:sderivative`), and Corollary 2 (`corollary:thetanderivative`).
- Section 2 (`Proof of Theorem 1`, lines 234–319): derivatives of $\varphi(t)$ and the elementary
  terms of $\delta(t)$.
- Section 4 (`Using AI and Lean`, lines 438–495): `StepFunction`, `S`, `theorem1`, `corollary2`.
-/

open Asymptotics Filter MeasureTheory Set

namespace Papers.arxiv_2610_17349

public section

/-! ### Step functions and $S(t)$ -/

/-- A piecewise constant real function whose discontinuity points form a discrete set `jumpSet`,
generalizing the zero-counting function $N(t)$ in (`eq:Sfull`). -/
structure StepFunction where
  /-- Underlying real-valued function. -/
  toFun : ℝ → ℝ
  /-- Discrete set of discontinuity points. -/
  jumpSet : Set ℝ
  /-- Every point of `jumpSet` is isolated in `jumpSet`. -/
  jumpSet_discrete :
    ∀ x ∈ jumpSet, ∃ ε > 0, ∀ y ∈ jumpSet, |y - x| < ε → y = x
  /-- `toFun` is locally constant off `jumpSet`. -/
  locallyConstant_off :
    ∀ ⦃s : ℝ⦄, s ∉ jumpSet → toFun =ᶠ[nhds s] fun _ ↦ toFun s

instance instCoeFunStepFunction : CoeFun StepFunction (fun _ ↦ ℝ → ℝ) where
  coe := StepFunction.toFun

/-- Non-degenerate jump-function witness `x ↦ (⌊x⌋ : ℝ)` with discrete jump set `ℤ`. -/
noncomputable def StepFunction.floor : StepFunction where
  toFun x := (⌊x⌋ : ℝ)
  jumpSet := Set.range (Int.cast : ℤ → ℝ)
  jumpSet_discrete := by
    rintro _ ⟨n, rfl⟩
    refine ⟨1, zero_lt_one, ?_⟩
    rintro _ ⟨m, rfl⟩ hlt
    have h1 : |(m - n : ℤ)| < (1 : ℝ) := by
      simpa [Int.cast_sub] using hlt
    have h2 : |m - n| < 1 := by exact_mod_cast h1
    have h3 : m = n := sub_eq_zero.mp (Int.abs_lt_one_iff.mp h2)
    rw [h3]
  locallyConstant_off := by
    intro s hs
    have hs_not_int : ∀ n : ℤ, (n : ℝ) ≠ s := fun n hn ↦ hs ⟨n, hn⟩
    have hlt : (⌊s⌋ : ℝ) < s := lt_of_le_of_ne (Int.floor_le s) (hs_not_int ⌊s⌋)
    have hgt : s < (⌊s⌋ : ℝ) + 1 := Int.lt_floor_add_one s
    filter_upwards [Ioo_mem_nhds hlt hgt] with y hy
    have hfl : ⌊y⌋ = ⌊s⌋ := Int.floor_eq_iff.mpr ⟨le_of_lt hy.1, hy.2⟩
    simp [hfl]

/-- Constant step function with empty jump set. -/
def StepFunction.const (c : ℝ) : StepFunction where
  toFun _ := c
  jumpSet := ∅
  jumpSet_discrete _ hx := False.elim hx
  locallyConstant_off _ _ := Filter.EventuallyEq.rfl

/-- The function $S(t)$ associated with a step function $F$ via (`eq:Sfull`). -/
@[expose] noncomputable def S (F : StepFunction) (t : ℝ) : ℝ :=
  phi t - (1 / Real.pi) * delta t + F t

@[simp]
theorem S_def (F : StepFunction) (t : ℝ) :
    S F t = phi t - (1 / Real.pi) * delta t + F t := rfl

private lemma iteratedDeriv_const_of_ne_zero {n : ℕ} (hn : n ≠ 0) (c x : ℝ) :
    iteratedDeriv n (fun _ : ℝ ↦ c) x = 0 := by
  rw [iteratedDeriv_const, ite_eq_right_iff]
  exact fun h ↦ False.elim (hn h)

private lemma iteratedDeriv_stepFunction_eq_zero (F : StepFunction) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : s ∉ F.jumpSet) : iteratedDeriv n F s = 0 := by
  rw [(F.locallyConstant_off hs).iteratedDeriv_eq n,
    iteratedDeriv_const_of_ne_zero (Nat.ne_of_gt hn)]

/-! ### Derivatives of $\varphi(t)$ -/

private lemma hasDerivAt_phi {t : ℝ} (ht : 0 < t) :
    HasDerivAt phi (-(1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))) t := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((2 * Real.pi)⁻¹)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi)))
      ((1 / (2 * Real.pi)) / (t / (2 * Real.pi))) t :=
    hdiv.log (ne_of_gt (div_pos ht hpi))
  have hneg : HasDerivAt (fun x : ℝ ↦ -(x / (2 * Real.pi))) (-(1 / (2 * Real.pi))) t :=
    hdiv.neg
  have hprod := hneg.mul hlog
  have hsum := (hprod.add hdiv).sub_const (7 / 8 : ℝ)
  convert hsum using 1
  · ext x
    simp [phi_def]
  · field_simp [ne_of_gt ht, ne_of_gt hpi]
    ring

private lemma deriv_phi_eq {t : ℝ} (ht : 0 < t) :
    deriv phi t = -(1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi)) :=
  (hasDerivAt_phi ht).deriv

private lemma hasDerivAt_deriv_phi {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ -(1 / (2 * Real.pi)) * Real.log (x / (2 * Real.pi)))
      (-(1 / (2 * Real.pi)) * t⁻¹) t := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((2 * Real.pi)⁻¹)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / (2 * Real.pi)))
      ((1 / (2 * Real.pi)) / (t / (2 * Real.pi))) t :=
    hdiv.log (ne_of_gt (div_pos ht hpi))
  convert hlog.const_mul (-(1 / (2 * Real.pi))) using 1
  field_simp [ne_of_gt ht, ne_of_gt hpi]

/-- Exact formula for the $n$-th derivative of $\varphi(t)$ for $n \ge 2$ and $t > 0$. -/
theorem iteratedDeriv_phi_eq :
    ∀ {n : ℕ}, 2 ≤ n → ∀ {t : ℝ}, 0 < t →
      iteratedDeriv n phi t =
        (-1 : ℝ) ^ (n - 1) * ((n - 2).factorial : ℝ) * (1 / (2 * Real.pi)) *
          t ^ (1 - (n : ℝ))
  | 0, hn, _, _ => by omega
  | 1, hn, _, _ => by omega
  | 2, _, t, ht => by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv phi =ᶠ[nhds t]
        fun x : ℝ ↦ -(1 / (2 * Real.pi)) * Real.log (x / (2 * Real.pi)) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hx ↦ deriv_phi_eq hx
    rw [hev.deriv_eq, (hasDerivAt_deriv_phi ht).deriv]
    have hpow : t ^ (1 - ((2 : ℕ) : ℝ)) = t⁻¹ := by
      have hexp : (1 - ((2 : ℕ) : ℝ)) = (-1 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg_one]
    rw [hpow]
    norm_num
  | m + 3, _, t, ht => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv (m + 2) phi =ᶠ[nhds t]
        fun x : ℝ ↦ (-1 : ℝ) ^ (m + 1) * (m.factorial : ℝ) * (1 / (2 * Real.pi)) *
          x ^ (1 - ((m + 2 : ℕ) : ℝ)) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hx ↦
        iteratedDeriv_phi_eq (by omega) hx
    rw [hev.deriv_eq]
    have hrpow : HasDerivAt (fun x : ℝ ↦ x ^ (1 - ((m + 2 : ℕ) : ℝ)))
        ((1 - ((m + 2 : ℕ) : ℝ)) * t ^ (1 - ((m + 2 : ℕ) : ℝ) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))
    rw [(hrpow.const_mul _).deriv]
    have hpow : t ^ (1 - ((m + 2 : ℕ) : ℝ) - 1) = t ^ (1 - ((m + 3 : ℕ) : ℝ)) := by
      congr 1
      push_cast
      ring
    rw [hpow]
    have hsub1 : m + 3 - 1 = m + 2 := by omega
    have hsub2 : m + 3 - 2 = m + 1 := by omega
    rw [hsub1, hsub2, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    ring

/-- $\varphi$ is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_phi :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi (Ioi 0) := by
  refine contDiffOn_of_differentiableOn_deriv (f := phi) (n := (⊤ : ℕ∞)) fun k _ x hx ↦ ?_
  have hd : DifferentiableAt ℝ (iteratedDeriv k phi) x := by
    rcases k with _ | _ | k
    · rw [iteratedDeriv_zero]
      exact (hasDerivAt_phi hx).differentiableAt
    · rw [iteratedDeriv_one]
      have hev : deriv phi =ᶠ[nhds x]
          fun y : ℝ ↦ -(1 / (2 * Real.pi)) * Real.log (y / (2 * Real.pi)) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ deriv_phi_eq hy
      exact ((hasDerivAt_deriv_phi hx).differentiableAt).congr_of_eventuallyEq hev
    · have hev : iteratedDeriv (k + 2) phi =ᶠ[nhds x]
          fun y : ℝ ↦ (-1 : ℝ) ^ (k + 1) * (k.factorial : ℝ) * (1 / (2 * Real.pi)) *
            y ^ (1 - ((k + 2 : ℕ) : ℝ)) :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun _ hy ↦
          iteratedDeriv_phi_eq (by omega) hy
      have hrpow : DifferentiableAt ℝ (fun y : ℝ ↦ y ^ (1 - ((k + 2 : ℕ) : ℝ))) x :=
        (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).differentiableAt
      exact (hrpow.const_mul _).congr_of_eventuallyEq hev
  exact (hd.differentiableWithinAt (s := Ioi 0)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hx))
      (iteratedDerivWithin_of_isOpen isOpen_Ioi))
    (iteratedDerivWithin_of_isOpen isOpen_Ioi hx)

/-! ### Derivatives of $\delta(t)$ (`eq:deltafirstterms`) -/

private noncomputable def deltaHead (t : ℝ) : ℝ :=
  t / 4 * Real.log (1 + 1 / (4 * t ^ 2)) + 1 / 4 * Real.arctan (1 / (2 * t))

private lemma hasDerivAt_deltaHead {t : ℝ} (ht : 0 < t) :
    HasDerivAt deltaHead ((1 / 4) * Real.log (1 + 1 / (4 * t ^ 2)) - (4 * t ^ 2 + 1)⁻¹) t := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hq : 0 < 4 * t ^ 2 + 1 := by positivity
  have harg : 0 < 1 + 1 / (4 * t ^ 2) := by positivity
  have h4x2 : HasDerivAt (fun x : ℝ ↦ 4 * (id x) ^ 2) (8 * t) t := by
    convert ((hasDerivAt_id t).fun_pow 2).const_mul 4 using 1
    norm_num
    ring
  have hinv2 : HasDerivAt (fun x : ℝ ↦ (4 * x ^ 2)⁻¹) (-(8 * t) / (4 * t ^ 2) ^ 2) t :=
    h4x2.fun_inv (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0))
  have h1p : HasDerivAt (fun x : ℝ ↦ 1 + 1 / (4 * x ^ 2)) (-(8 * t) / (4 * t ^ 2) ^ 2) t := by
    simpa [one_div] using hinv2.const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + 1 / (4 * x ^ 2)))
      ((-(8 * t) / (4 * t ^ 2) ^ 2) / (1 + 1 / (4 * t ^ 2))) t :=
    h1p.log (ne_of_gt harg)
  have ht4 : HasDerivAt (fun x : ℝ ↦ x / 4) (1 / 4 : ℝ) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const ((4 : ℝ)⁻¹)
  have h2t : HasDerivAt (fun x : ℝ ↦ (2 * x)⁻¹) (-2 / (2 * t) ^ 2) t := by
    have h2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    exact h2.fun_inv (by positivity)
  have hatan : HasDerivAt (fun x : ℝ ↦ Real.arctan (1 / (2 * x)))
      ((1 + (1 / (2 * t)) ^ 2)⁻¹ * (-2 / (2 * t) ^ 2)) t := by
    simpa [one_div] using h2t.arctan
  have htot := (ht4.mul hlog).add (hatan.const_mul (1 / 4 : ℝ))
  convert htot using 1
  · ext x
    simp [deltaHead]
  · field_simp [ht0, ne_of_gt hq]
    ring

private lemma deriv_deltaHead_eq {t : ℝ} (ht : 0 < t) :
    deriv deltaHead t = (1 / 4) * Real.log (1 + 1 / (4 * t ^ 2)) - (4 * t ^ 2 + 1)⁻¹ :=
  (hasDerivAt_deltaHead ht).deriv

private lemma hasDerivAt_deriv_deltaHead {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ (1 / 4) * Real.log (1 + 1 / (4 * x ^ 2)) - (4 * x ^ 2 + 1)⁻¹)
      ((12 * t ^ 2 - 1) / (2 * t * (4 * t ^ 2 + 1) ^ 2)) t := by
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hq : 0 < 4 * t ^ 2 + 1 := by positivity
  have harg : 0 < 1 + 1 / (4 * t ^ 2) := by positivity
  have h4x2 : HasDerivAt (fun x : ℝ ↦ 4 * (id x) ^ 2) (8 * t) t := by
    convert ((hasDerivAt_id t).fun_pow 2).const_mul 4 using 1
    norm_num
    ring
  have hinv2 : HasDerivAt (fun x : ℝ ↦ (4 * x ^ 2)⁻¹) (-(8 * t) / (4 * t ^ 2) ^ 2) t :=
    h4x2.fun_inv (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht0))
  have h1p : HasDerivAt (fun x : ℝ ↦ 1 + 1 / (4 * x ^ 2)) (-(8 * t) / (4 * t ^ 2) ^ 2) t := by
    simpa [one_div] using hinv2.const_add (1 : ℝ)
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + 1 / (4 * x ^ 2)))
      ((-(8 * t) / (4 * t ^ 2) ^ 2) / (1 + 1 / (4 * t ^ 2))) t :=
    h1p.log (ne_of_gt harg)
  have hinvq : HasDerivAt (fun x : ℝ ↦ (4 * x ^ 2 + 1)⁻¹) (-(8 * t) / (4 * t ^ 2 + 1) ^ 2) t :=
    (h4x2.add_const 1).fun_inv (ne_of_gt hq)
  convert (hlog.const_mul (1 / 4 : ℝ)).sub hinvq using 1
  field_simp [ht0, ne_of_gt hq]
  ring

private noncomputable def ratNum : ℕ → Polynomial ℝ
  | 0 => Polynomial.C 12 * Polynomial.X ^ 2 - 1
  | k + 1 => Polynomial.derivative (ratNum k) * ratDen k -
      ratNum k * Polynomial.derivative (ratDen k)
where
  ratDen : ℕ → Polynomial ℝ
  | 0 => Polynomial.C 2 * Polynomial.X * (Polynomial.C 4 * Polynomial.X ^ 2 + 1) ^ 2
  | k + 1 => ratDen k ^ 2

private lemma ratDen_pos : ∀ (k : ℕ) {t : ℝ}, 0 < t → 0 < (ratNum.ratDen k).eval t
  | 0, t, ht => by
    simp only [ratNum.ratDen, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one]
    positivity
  | k + 1, t, ht => by
    simp only [ratNum.ratDen, Polynomial.eval_pow]
    exact sq_pos_of_pos (ratDen_pos k ht)

private lemma ratDen_ge : ∀ (k : ℕ) {t : ℝ}, 1 ≤ t →
    (32 : ℝ) ^ (2 ^ k) * t ^ (5 * 2 ^ k) ≤ (ratNum.ratDen k).eval t
  | 0, t, ht => by
    simp only [ratNum.ratDen, pow_zero, pow_one, mul_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one]
    have h4 : 4 * t ^ 2 ≤ 4 * t ^ 2 + 1 := by linarith
    have ht0 : 0 ≤ t := by linarith
    have hsq : (4 * t ^ 2) ^ 2 ≤ (4 * t ^ 2 + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    nlinarith
  | k + 1, t, ht => by
    simp only [ratNum.ratDen, Polynomial.eval_pow]
    have ih := ratDen_ge k ht
    have hpow : 0 ≤ (32 : ℝ) ^ (2 ^ k) * t ^ (5 * 2 ^ k) := by positivity
    calc
      (32 : ℝ) ^ (2 ^ (k + 1)) * t ^ (5 * 2 ^ (k + 1))
          = ((32 : ℝ) ^ (2 ^ k) * t ^ (5 * 2 ^ k)) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul]
            congr 1; ring_nf
      _ ≤ ((ratNum.ratDen k).eval t) ^ 2 := pow_le_pow_left₀ hpow ih 2

private lemma ratDen_natDegree_le : ∀ (k : ℕ), (ratNum.ratDen k).natDegree ≤ 5 * 2 ^ k
  | 0 => by
    simp only [ratNum.ratDen, pow_zero, mul_one]
    compute_degree!
  | k + 1 => by
    simp only [ratNum.ratDen]
    calc
      (ratNum.ratDen k ^ 2).natDegree ≤ 2 * (ratNum.ratDen k).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ 2 * (5 * 2 ^ k) := Nat.mul_le_mul_left 2 (ratDen_natDegree_le k)
      _ = 5 * 2 ^ (k + 1) := by ring

private lemma ratNum_natDegree_add_le : ∀ (k : ℕ), (ratNum k).natDegree + (k + 3) ≤ 5 * 2 ^ k
  | 0 => by
    have hdeg : (ratNum 0).natDegree ≤ 2 := by
      simp only [ratNum]
      compute_degree!
    omega
  | k + 1 => by
    simp only [ratNum]
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    set M := 5 * 2 ^ k
    have hpow : 1 ≤ M := by omega
    have hdenk : (ratNum.ratDen k).natDegree ≤ M := ratDen_natDegree_le k
    have h1 : (Polynomial.derivative (ratNum k) * ratNum.ratDen k).natDegree ≤
        (ratNum k).natDegree + M - 1 := by
      rcases Nat.eq_zero_or_pos (ratNum k).natDegree with hd0 | hdpos
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hd0, Polynomial.derivative_C]
        simp
      · calc
          (Polynomial.derivative (ratNum k) * ratNum.ratDen k).natDegree
              ≤ (Polynomial.derivative (ratNum k)).natDegree + (ratNum.ratDen k).natDegree :=
                Polynomial.natDegree_mul_le
          _ ≤ ((ratNum k).natDegree - 1) + M :=
                Nat.add_le_add (Polynomial.natDegree_derivative_le (ratNum k)) hdenk
          _ ≤ (ratNum k).natDegree + M - 1 := by
                clear_value M
                omega
    have h2 : (ratNum k * Polynomial.derivative (ratNum.ratDen k)).natDegree ≤
        (ratNum k).natDegree + M - 1 := by
      calc
        (ratNum k * Polynomial.derivative (ratNum.ratDen k)).natDegree
            ≤ (ratNum k).natDegree + (Polynomial.derivative (ratNum.ratDen k)).natDegree :=
              Polynomial.natDegree_mul_le
        _ ≤ (ratNum k).natDegree + ((ratNum.ratDen k).natDegree - 1) :=
              Nat.add_le_add_left (Polynomial.natDegree_derivative_le (ratNum.ratDen k))
                (ratNum k).natDegree
        _ ≤ (ratNum k).natDegree + (M - 1) :=
              Nat.add_le_add_left (Nat.sub_le_sub_right hdenk 1) (ratNum k).natDegree
        _ ≤ (ratNum k).natDegree + M - 1 := by omega
    have hsub : (Polynomial.derivative (ratNum k) * ratNum.ratDen k -
        ratNum k * Polynomial.derivative (ratNum.ratDen k)).natDegree ≤
        (ratNum k).natDegree + M - 1 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
    have ih : (ratNum k).natDegree + (k + 3) ≤ M := ratNum_natDegree_add_le k
    have hpow2 : 5 * 2 ^ (k + 1) = M + M := by
      dsimp [M]
      ring
    omega

private lemma iteratedDeriv_rat_eq :
    ∀ (k : ℕ) {t : ℝ}, 0 < t →
      iteratedDeriv k (fun x : ℝ ↦ (12 * x ^ 2 - 1) / (2 * x * (4 * x ^ 2 + 1) ^ 2)) t =
        (ratNum k).eval t / (ratNum.ratDen k).eval t
  | 0, t, _ => by
    simp only [iteratedDeriv_zero, ratNum, ratNum.ratDen, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_add]
  | k + 1, t, ht => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun x : ℝ ↦ (12 * x ^ 2 - 1) / (2 * x * (4 * x ^ 2 + 1) ^ 2))
        =ᶠ[nhds t] fun x : ℝ ↦ (ratNum k).eval x / (ratNum.ratDen k).eval x :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hx ↦ iteratedDeriv_rat_eq k hx
    rw [hev.deriv_eq]
    have hdN := (ratNum k).hasDerivAt t
    have hdD := (ratNum.ratDen k).hasDerivAt t
    have hD0 : (ratNum.ratDen k).eval t ≠ 0 := ne_of_gt (ratDen_pos k ht)
    rw [← Pi.div_def, (hdN.div hdD hD0).deriv]
    simp only [ratNum, ratNum.ratDen, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]

private lemma abs_poly_eval_le (P : Polynomial ℝ) {t : ℝ} (ht : 1 ≤ t) :
    |P.eval t| ≤ (∑ i ∈ P.support, |P.coeff i|) * t ^ P.natDegree := by
  have ht0 : 0 ≤ t := by linarith
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  calc
    |∑ i ∈ P.support, P.coeff i * t ^ i|
        ≤ ∑ i ∈ P.support, |P.coeff i * t ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ P.support, |P.coeff i| * t ^ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 i)]
    _ ≤ ∑ i ∈ P.support, |P.coeff i| * t ^ P.natDegree := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ht (Polynomial.le_natDegree_of_mem_supp i hi)) (abs_nonneg _)
    _ = (∑ i ∈ P.support, |P.coeff i|) * t ^ P.natDegree := (Finset.sum_mul _ _ _).symm

private lemma isBigO_iteratedDeriv_deltaHead {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n deltaHead =O[atTop] (fun t : ℝ ↦ t ^ (-(n : ℝ) - 1)) := by
  rcases n with _ | _ | k
  · omega
  · rw [isBigO_iff]
    refine ⟨5 / 16, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [iteratedDeriv_one, deriv_deltaHead_eq ht0, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have hq_nonneg : 0 ≤ 1 / (4 * t ^ 2) :=
      div_nonneg zero_le_one (mul_nonneg (by norm_num) (sq_nonneg t))
    have hlog_nonneg : 0 ≤ Real.log (1 + 1 / (4 * t ^ 2)) :=
      Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + 1 / (4 * t ^ 2)) ≤ 1 / (4 * t ^ 2) := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 1 / (4 * t ^ 2))
      linarith
    have hinv_le : (4 * t ^ 2 + 1)⁻¹ ≤ 1 / (4 * t ^ 2) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    have hexp : t ^ (-((1 : ℕ) : ℝ) - 1) = (t ^ 2)⁻¹ := by
      have : (-((1 : ℕ) : ℝ) - 1) = (-2 : ℝ) := by norm_num
      rw [this, Real.rpow_neg (le_of_lt ht0), Real.rpow_two]
    rw [hexp]
    calc
      |(1 / 4) * Real.log (1 + 1 / (4 * t ^ 2)) - (4 * t ^ 2 + 1)⁻¹|
          ≤ |(1 / 4) * Real.log (1 + 1 / (4 * t ^ 2))| + |(4 * t ^ 2 + 1)⁻¹| := abs_sub _ _
      _ = (1 / 4) * Real.log (1 + 1 / (4 * t ^ 2)) + (4 * t ^ 2 + 1)⁻¹ := by
          rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      _ ≤ (1 / 4) * (1 / (4 * t ^ 2)) + 1 / (4 * t ^ 2) := by linarith
      _ = 5 / 16 * (t ^ 2)⁻¹ := by ring
  · rw [isBigO_iff]
    let C : ℝ := ∑ i ∈ (ratNum k).support, |(ratNum k).coeff i|
    have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨C / (32 : ℝ) ^ (2 ^ k), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hshift : iteratedDeriv (k + 2) deltaHead t =
        iteratedDeriv k (fun x : ℝ ↦ (12 * x ^ 2 - 1) / (2 * x * (4 * x ^ 2 + 1) ^ 2)) t := by
      rw [iteratedDeriv_succ', iteratedDeriv_succ']
      have hev : deriv (deriv deltaHead) =ᶠ[nhds t]
          fun x : ℝ ↦ (12 * x ^ 2 - 1) / (2 * x * (4 * x ^ 2 + 1) ^ 2) := by
        filter_upwards [Ioi_mem_nhds ht0] with x hx
        have hev1 : deriv deltaHead =ᶠ[nhds x]
            fun y : ℝ ↦ (1 / 4) * Real.log (1 + 1 / (4 * y ^ 2)) - (4 * y ^ 2 + 1)⁻¹ :=
          Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ deriv_deltaHead_eq hy
        rw [hev1.deriv_eq, (hasDerivAt_deriv_deltaHead hx).deriv]
      exact Filter.EventuallyEq.iteratedDeriv_eq k hev
    rw [hshift, iteratedDeriv_rat_eq k ht0, Real.norm_eq_abs, abs_div,
      abs_of_pos (ratDen_pos k ht0), Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have hnum := abs_poly_eval_le (ratNum k) ht
    have hden := ratDen_ge k ht
    have hdeg := ratNum_natDegree_add_le k
    have hpow_le : t ^ (ratNum k).natDegree / t ^ (5 * 2 ^ k) ≤
        t ^ (-((k + 2 : ℕ) : ℝ) - 1) := by
      rw [← Real.rpow_natCast t (ratNum k).natDegree, ← Real.rpow_natCast t (5 * 2 ^ k),
        ← Real.rpow_sub ht0]
      refine Real.rpow_le_rpow_of_exponent_le ht ?_
      have hcast : ((ratNum k).natDegree : ℝ) + ((k : ℝ) + 3) ≤ ((5 * 2 ^ k : ℕ) : ℝ) := by
        exact_mod_cast hdeg
      push_cast at hcast ⊢
      linarith
    calc
      |(ratNum k).eval t| / (ratNum.ratDen k).eval t
          ≤ (C * t ^ (ratNum k).natDegree) / ((32 : ℝ) ^ (2 ^ k) * t ^ (5 * 2 ^ k)) :=
            div_le_div₀ (mul_nonneg hC0 (by positivity)) hnum (by positivity) hden
      _ = (C / (32 : ℝ) ^ (2 ^ k)) * (t ^ (ratNum k).natDegree / t ^ (5 * 2 ^ k)) := by ring
      _ ≤ (C / (32 : ℝ) ^ (2 ^ k)) * t ^ (-((k + 2 : ℕ) : ℝ) - 1) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)

private lemma contDiffOn_deltaHead :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) deltaHead (Ioi 0) := by
  refine contDiffOn_of_differentiableOn_deriv (f := deltaHead) (n := (⊤ : ℕ∞)) fun k _ x hx ↦ ?_
  have hd : DifferentiableAt ℝ (iteratedDeriv k deltaHead) x := by
    rcases k with _ | _ | k
    · rw [iteratedDeriv_zero]
      exact (hasDerivAt_deltaHead hx).differentiableAt
    · rw [iteratedDeriv_one]
      have hev : deriv deltaHead =ᶠ[nhds x]
          fun y : ℝ ↦ (1 / 4) * Real.log (1 + 1 / (4 * y ^ 2)) - (4 * y ^ 2 + 1)⁻¹ :=
        Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun _ hy ↦ deriv_deltaHead_eq hy
      exact ((hasDerivAt_deriv_deltaHead hx).differentiableAt).congr_of_eventuallyEq hev
    · have hev : iteratedDeriv (k + 2) deltaHead =ᶠ[nhds x]
          fun y : ℝ ↦ (ratNum k).eval y / (ratNum.ratDen k).eval y := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        rw [iteratedDeriv_succ', iteratedDeriv_succ']
        have hev1 : deriv (deriv deltaHead) =ᶠ[nhds y]
            fun z : ℝ ↦ (12 * z ^ 2 - 1) / (2 * z * (4 * z ^ 2 + 1) ^ 2) := by
          filter_upwards [Ioi_mem_nhds hy] with z hz
          have hev0 : deriv deltaHead =ᶠ[nhds z]
              fun w : ℝ ↦ (1 / 4) * Real.log (1 + 1 / (4 * w ^ 2)) - (4 * w ^ 2 + 1)⁻¹ :=
            Filter.eventuallyEq_of_mem (Ioi_mem_nhds hz) fun _ hw ↦ deriv_deltaHead_eq hw
          rw [hev0.deriv_eq, (hasDerivAt_deriv_deltaHead hz).deriv]
        rw [Filter.EventuallyEq.iteratedDeriv_eq k hev1, iteratedDeriv_rat_eq k hy]
      exact (((ratNum k).differentiableAt.div (ratNum.ratDen k).differentiableAt
        (ne_of_gt (ratDen_pos k hx)))).congr_of_eventuallyEq hev
  exact (hd.differentiableWithinAt (s := Ioi 0)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hx))
      (iteratedDerivWithin_of_isOpen isOpen_Ioi))
    (iteratedDerivWithin_of_isOpen isOpen_Ioi hx)

private lemma iteratedDeriv_half_mul_deltaIntegral :
    ∀ (n : ℕ) {t : ℝ}, 0 < t →
      iteratedDeriv n (fun x : ℝ ↦ (x / 2) * deltaIntegral x) t =
        (1 / 2) * (t * iteratedDeriv n deltaIntegral t +
          (n : ℝ) * iteratedDeriv (n - 1) deltaIntegral t)
  | 0, t, _ => by
    simp only [iteratedDeriv_zero, zero_tsub, Nat.cast_zero, zero_mul, add_zero]
    ring
  | n + 1, t, ht => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun x : ℝ ↦ (x / 2) * deltaIntegral x) =ᶠ[nhds t]
        fun x : ℝ ↦ (1 / 2) * (id x * iteratedDeriv n deltaIntegral x +
          (n : ℝ) * iteratedDeriv (n - 1) deltaIntegral x) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hx ↦
        iteratedDeriv_half_mul_deltaIntegral n hx
    rw [hev.deriv_eq]
    have hdiff_id : ∀ (k : ℕ), DifferentiableAt ℝ (iteratedDeriv k deltaIntegral) t := fun k ↦ by
      have hdo : DifferentiableOn ℝ (iteratedDerivWithin k deltaIntegral (Ioi 0)) (Ioi 0) :=
        ContDiffOn.differentiableOn_iteratedDerivWithin contDiffOn_deltaIntegral
          (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_top k)) isOpen_Ioi.uniqueDiffOn
      have hdw : DifferentiableAt ℝ (iteratedDerivWithin k deltaIntegral (Ioi 0)) t :=
        (hdo t ht).differentiableAt (Ioi_mem_nhds ht)
      exact hdw.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht)
        (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm)
    have hdn : HasDerivAt (iteratedDeriv n deltaIntegral)
        (iteratedDeriv (n + 1) deltaIntegral t) t := by
      rw [iteratedDeriv_succ]
      exact (hdiff_id n).hasDerivAt
    have hdn1 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * iteratedDeriv (n - 1) deltaIntegral x)
        ((n : ℝ) * iteratedDeriv n deltaIntegral t) t := by
      rcases n with _ | n
      · simpa using hasDerivAt_const t (0 : ℝ)
      · simp only [Nat.succ_sub_one]
        have h1 : HasDerivAt (iteratedDeriv n deltaIntegral)
            (iteratedDeriv (n + 1) deltaIntegral t) t := by
          rw [iteratedDeriv_succ]
          exact (hdiff_id n).hasDerivAt
        exact h1.const_mul ((n + 1 : ℕ) : ℝ)
    have hd := (((hasDerivAt_id t).fun_mul hdn).fun_add hdn1).const_mul (1 / 2 : ℝ)
    rw [hd.deriv]
    simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, id_eq, one_mul]
    ring

/-- Smoothness of $\delta(t)$ on $(0, \infty)$. -/
theorem contDiffOn_delta :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) delta (Ioi 0) := by
  have heq : EqOn delta (fun x : ℝ ↦ deltaHead x - (x / 2) * deltaIntegral x) (Ioi 0) :=
    fun x _ ↦ rfl
  refine (contDiffOn_deltaHead.sub
    ((contDiffOn_id.div_const 2).mul contDiffOn_deltaIntegral)).congr heq

/-- Decay of all derivatives of $\delta(t)$ of order $n \ge 1$: $\delta^{(n)}(t) = O(t^{-n-1})$. -/
theorem isBigO_iteratedDeriv_delta {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n delta =O[atTop] (fun t : ℝ ↦ t ^ (-(n : ℝ) - 1)) := by
  have h1 := isBigO_iteratedDeriv_deltaHead hn
  have h2 : (fun t : ℝ ↦ t * iteratedDeriv n deltaIntegral t) =O[atTop]
      (fun t : ℝ ↦ t ^ (-(n : ℝ) - 1)) := by
    have hmul := (isBigO_refl (fun t : ℝ ↦ t) atTop).mul (isBigO_iteratedDeriv_deltaIntegral n)
    refine hmul.congr' EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hpow : t ^ (1 : ℝ) * t ^ (-(n : ℝ) - 2) = t ^ (-(n : ℝ) - 1) := by
      rw [← Real.rpow_add ht]
      congr 1
      ring
    simpa [Real.rpow_one] using hpow
  have h3 : (fun t : ℝ ↦ (n : ℝ) * iteratedDeriv (n - 1) deltaIntegral t) =O[atTop]
      (fun t : ℝ ↦ t ^ (-(n : ℝ) - 1)) := by
    refine ((isBigO_iteratedDeriv_deltaIntegral (n - 1)).const_mul_left (n : ℝ)).congr'
      EventuallyEq.rfl ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    congr 1
    have hcast : (((n - 1 : ℕ) : ℝ)) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
    rw [hcast]
    ring
  have hterm2 := (h2.add h3).const_mul_left (1 / 2 : ℝ)
  refine (h1.sub hterm2).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hev : delta =ᶠ[nhds t] fun x : ℝ ↦ deltaHead x - (x / 2) * deltaIntegral x :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ _ ↦ rfl
  rw [Filter.EventuallyEq.iteratedDeriv_eq n hev]
  have hsub : iteratedDeriv n (fun x : ℝ ↦ deltaHead x - (x / 2) * deltaIntegral x) t =
      iteratedDeriv n deltaHead t - iteratedDeriv n (fun x : ℝ ↦ (x / 2) * deltaIntegral x) t := by
    have hsm1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) deltaHead t :=
      contDiffOn_deltaHead.contDiffAt (Ioi_mem_nhds ht)
    have hsm2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : ℝ ↦ (x / 2) * deltaIntegral x) t :=
      ((contDiffOn_id.div_const 2).mul contDiffOn_deltaIntegral).contDiffAt (Ioi_mem_nhds ht)
    exact iteratedDeriv_fun_sub (hsm1.of_le (WithTop.coe_le_coe.mpr le_top))
      (hsm2.of_le (WithTop.coe_le_coe.mpr le_top))
  rw [hsub, iteratedDeriv_half_mul_deltaIntegral n ht]

/-! ### Derivatives of $S(t)$ (`eq:sfirstder` and Theorem 1) -/

private lemma iteratedDeriv_S_eq {F : StepFunction} {n : ℕ} (hn : 1 ≤ n)
    {t : ℝ} (ht : 0 < t) (htF : t ∉ F.jumpSet) :
    iteratedDeriv n (S F) t =
      iteratedDeriv n phi t - (1 / Real.pi) * iteratedDeriv n delta t := by
  have hphi0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi t :=
    contDiffOn_phi.contDiffAt (Ioi_mem_nhds ht)
  have hdel0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) delta t :=
    contDiffOn_delta.contDiffAt (Ioi_mem_nhds ht)
  have hphi : ContDiffAt ℝ n phi t := hphi0.of_le (WithTop.coe_le_coe.mpr le_top)
  have hdel : ContDiffAt ℝ n delta t := hdel0.of_le (WithTop.coe_le_coe.mpr le_top)
  have hF : ContDiffAt ℝ n F t :=
    (contDiffAt_const (c := F t)).congr_of_eventuallyEq (F.locallyConstant_off htF)
  have heq : S F = fun x ↦ (phi x - (1 / Real.pi) * delta x) + F x := rfl
  rw [heq, iteratedDeriv_fun_add (hphi.sub (contDiffAt_const.mul hdel)) hF,
    iteratedDeriv_fun_sub hphi (contDiffAt_const.mul hdel), iteratedDeriv_const_mul_field,
    iteratedDeriv_stepFunction_eq_zero F hn htF, add_zero]

/-- **Equation (`eq:sfirstder`)**: Off the jump set of $F$,
$S'(t) = -\frac{1}{2\pi}\log\frac{t}{2\pi} + O(t^{-2})$ as $t \to +\infty$. -/
theorem isBigO_deriv_S_sub (F : StepFunction) :
    (fun t : ℝ ↦ deriv (S F) t - (-(1 / (2 * Real.pi)) * Real.log (t / (2 * Real.pi))))
      =O[atTop ⊓ Filter.principal (F.jumpSetᶜ)] (fun t : ℝ ↦ t ^ (-2 : ℝ)) := by
  have hdel := (isBigO_iteratedDeriv_delta (n := 1) le_rfl).const_mul_left (-(1 / Real.pi))
  refine (hdel.mono inf_le_left).congr' ?_ ?_
  · rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht htF
    rw [← iteratedDeriv_one, iteratedDeriv_S_eq le_rfl ht htF]
    simp only [iteratedDeriv_one, deriv_phi_eq ht]
    ring
  · filter_upwards with t
    congr 1
    norm_num

/-- **Theorem 1** (`theorem:sderivative`): For every step function $F$ and every $n \ge 2$,
$S^{(n)}(t) = (-1)^{n-1}\frac{(n-2)!}{2\pi}t^{1-n} + O(t^{-n-1})$ as $t \to +\infty$
away from `F.jumpSet`. -/
theorem isBigO_iteratedDeriv_S_sub (F : StepFunction) {n : ℕ} (hn : 2 ≤ n) :
    (fun t : ℝ ↦
        iteratedDeriv n (S F) t -
          ((-1 : ℝ) ^ (n - 1) * ((n - 2).factorial : ℝ) * (1 / (2 * Real.pi)) *
            t ^ (1 - (n : ℝ))))
      =O[atTop ⊓ Filter.principal (F.jumpSetᶜ)] (fun t : ℝ ↦ t ^ (-(n : ℝ) - 1)) := by
  have hdel := (isBigO_iteratedDeriv_delta (by omega : 1 ≤ n)).const_mul_left (-(1 / Real.pi))
  refine (hdel.mono inf_le_left).congr' ?_ EventuallyEq.rfl
  rw [Filter.EventuallyEq, Filter.eventually_inf_principal]
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht htF
  rw [iteratedDeriv_S_eq (by omega) ht htF, iteratedDeriv_phi_eq hn ht]
  ring

/-! ### Derivatives of $\vartheta(t)$ (Corollary 2) -/

/-- The Riemann–Siegel theta function $\vartheta(t)$ is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_riemannSiegelTheta :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) RiemannSiegel.theta (Ioi 0) := by
  have hsm : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun t : ℝ ↦ delta t - Real.pi * phi t - Real.pi) (Ioi 0) :=
    (contDiffOn_delta.sub (contDiffOn_const.mul contDiffOn_phi)).sub contDiffOn_const
  exact hsm.congr fun _ hx ↦ riemannSiegelTheta_eq_delta_sub hx

private lemma iteratedDeriv_theta_eq {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n RiemannSiegel.theta t =
      iteratedDeriv n delta t - Real.pi * iteratedDeriv n phi t := by
  have hev : RiemannSiegel.theta =ᶠ[nhds t]
      fun x : ℝ ↦ delta x - Real.pi * phi x - Real.pi :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hx ↦ riemannSiegelTheta_eq_delta_sub hx
  rw [Filter.EventuallyEq.iteratedDeriv_eq n hev]
  have hdel0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) delta t :=
    contDiffOn_delta.contDiffAt (Ioi_mem_nhds ht)
  have hphi0 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi t :=
    contDiffOn_phi.contDiffAt (Ioi_mem_nhds ht)
  have hdel : ContDiffAt ℝ n delta t := hdel0.of_le (WithTop.coe_le_coe.mpr le_top)
  have hphi : ContDiffAt ℝ n phi t := hphi0.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [iteratedDeriv_fun_sub (hdel.sub (contDiffAt_const.mul hphi)) contDiffAt_const,
    iteratedDeriv_const_of_ne_zero (Nat.ne_of_gt hn), sub_zero,
    iteratedDeriv_fun_sub hdel (contDiffAt_const.mul hphi), iteratedDeriv_const_mul_field]

/-- **Corollary 2** (`corollary:thetanderivative`): For every $n \ge 2$,
$\vartheta^{(n)}(t) = (-1)^n \frac{(n-2)!}{2} t^{1-n} + O(t^{-n-1})$ as $t \to +\infty$. -/
theorem isBigO_iteratedDeriv_theta_sub {n : ℕ} (hn : 2 ≤ n) :
    (fun t : ℝ ↦
        iteratedDeriv n RiemannSiegel.theta t -
          ((-1 : ℝ) ^ n * ((n - 2).factorial : ℝ) * (1 / 2) * t ^ (1 - (n : ℝ))))
      =O[atTop] (fun t : ℝ ↦ t ^ (-(n : ℝ) - 1)) := by
  have hdel := isBigO_iteratedDeriv_delta (by omega : 1 ≤ n)
  refine hdel.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [iteratedDeriv_theta_eq (by omega) ht, iteratedDeriv_phi_eq hn ht]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  field_simp [hpi]
  ring

/-- First-derivative asymptotic $\vartheta'(t) = \frac{1}{2}\log\frac{t}{2\pi} + O(t^{-2})$
as $t \to +\infty$. -/
theorem isBigO_deriv_theta_sub :
    (fun t : ℝ ↦ deriv RiemannSiegel.theta t - (1 / 2) * Real.log (t / (2 * Real.pi)))
      =O[atTop] (fun t : ℝ ↦ t ^ (-2 : ℝ)) := by
  have hdel := isBigO_iteratedDeriv_delta (n := 1) le_rfl
  refine hdel.congr' ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [← iteratedDeriv_one, iteratedDeriv_theta_eq le_rfl ht]
    simp only [iteratedDeriv_one, deriv_phi_eq ht]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  · filter_upwards with t
    congr 1
    norm_num

/-- Quantitative first-derivative bound
$|\vartheta'(t) - \frac{1}{2}\log\frac{t}{2\pi}| \le \frac{17}{16 t^2}$ for $t \ge 1$. -/
theorem abs_deriv_theta_sub_log_le {t : ℝ} (ht : 1 ≤ t) :
    |deriv RiemannSiegel.theta t - (1 / 2) * Real.log (t / (2 * Real.pi))| ≤ 17 / (16 * t ^ 2) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : deriv RiemannSiegel.theta t - (1 / 2) * Real.log (t / (2 * Real.pi)) =
      deriv deltaHead t - (1 / 2) * (t * deriv deltaIntegral t + deltaIntegral t) := by
    rw [← iteratedDeriv_one, iteratedDeriv_theta_eq le_rfl ht0]
    simp only [iteratedDeriv_one, deriv_phi_eq ht0]
    have hev : delta =ᶠ[nhds t] fun x : ℝ ↦ deltaHead x - (x / 2) * deltaIntegral x :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht0) fun _ _ ↦ rfl
    have h1 := Filter.EventuallyEq.iteratedDeriv_eq 1 hev
    simp only [iteratedDeriv_one] at h1
    rw [h1]
    have hsm1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) deltaHead t :=
      contDiffOn_deltaHead.contDiffAt (Ioi_mem_nhds ht0)
    have hsm2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : ℝ ↦ (x / 2) * deltaIntegral x) t :=
      ((contDiffOn_id.div_const 2).mul contDiffOn_deltaIntegral).contDiffAt (Ioi_mem_nhds ht0)
    have hsub := iteratedDeriv_fun_sub (hsm1.of_le (WithTop.coe_le_coe.mpr le_top) :
      ContDiffAt ℝ 1 deltaHead t) (hsm2.of_le (WithTop.coe_le_coe.mpr le_top) :
      ContDiffAt ℝ 1 (fun x : ℝ ↦ (x / 2) * deltaIntegral x) t)
    simp only [iteratedDeriv_one] at hsub
    rw [hsub, ← iteratedDeriv_one (f := fun x : ℝ ↦ (x / 2) * deltaIntegral x),
      iteratedDeriv_half_mul_deltaIntegral 1 ht0]
    simp only [iteratedDeriv_one, iteratedDeriv_zero, Nat.sub_self, Nat.cast_one, one_mul]
    field_simp [hpi]
    ring
  rw [h1]
  have hhead : |deriv deltaHead t| ≤ 5 / (16 * t ^ 2) := by
    rw [deriv_deltaHead_eq ht0]
    have hq_nonneg : 0 ≤ 1 / (4 * t ^ 2) :=
      div_nonneg zero_le_one (mul_nonneg (by norm_num) (sq_nonneg t))
    have hlog_nonneg : 0 ≤ Real.log (1 + 1 / (4 * t ^ 2)) :=
      Real.log_nonneg (by linarith)
    have hlog_le : Real.log (1 + 1 / (4 * t ^ 2)) ≤ 1 / (4 * t ^ 2) := by
      have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + 1 / (4 * t ^ 2))
      linarith
    have hinv_le : (4 * t ^ 2 + 1)⁻¹ ≤ 1 / (4 * t ^ 2) := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (by linarith)
    calc
      |(1 / 4) * Real.log (1 + 1 / (4 * t ^ 2)) - (4 * t ^ 2 + 1)⁻¹|
          ≤ |(1 / 4) * Real.log (1 + 1 / (4 * t ^ 2))| + |(4 * t ^ 2 + 1)⁻¹| := abs_sub _ _
      _ = (1 / 4) * Real.log (1 + 1 / (4 * t ^ 2)) + (4 * t ^ 2 + 1)⁻¹ := by
          rw [abs_of_nonneg (by positivity), abs_of_pos (by positivity)]
      _ ≤ (1 / 4) * (1 / (4 * t ^ 2)) + 1 / (4 * t ^ 2) := by linarith
      _ = 5 / (16 * t ^ 2) := by ring
  have hj := abs_deltaIntegral_le ht
  have hdj := abs_deriv_deltaIntegral_le ht
  have hprod : |t * deriv deltaIntegral t + deltaIntegral t| ≤ 3 / (2 * t ^ 2) := by
    calc
      |t * deriv deltaIntegral t + deltaIntegral t|
          ≤ |t * deriv deltaIntegral t| + |deltaIntegral t| := abs_add_le _ _
      _ = t * |deriv deltaIntegral t| + |deltaIntegral t| := by
          rw [abs_mul, abs_of_pos ht0]
      _ ≤ t * (1 / t ^ 3) + 1 / (2 * t ^ 2) := by gcongr
      _ = 3 / (2 * t ^ 2) := by
          field_simp [ht0.ne']
          ring
  calc
    |deriv deltaHead t - (1 / 2) * (t * deriv deltaIntegral t + deltaIntegral t)|
        ≤ |deriv deltaHead t| + |(1 / 2) * (t * deriv deltaIntegral t + deltaIntegral t)| :=
          abs_sub _ _
    _ = |deriv deltaHead t| + (1 / 2) * |t * deriv deltaIntegral t + deltaIntegral t| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ 5 / (16 * t ^ 2) + (1 / 2) * (3 / (2 * t ^ 2)) := by gcongr
    _ = 17 / (16 * t ^ 2) := by ring

end

end Papers.arxiv_2610_17349
