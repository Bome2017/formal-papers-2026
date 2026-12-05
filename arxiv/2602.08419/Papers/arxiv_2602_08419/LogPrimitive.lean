module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gnankan Landry Regis N'guessan, Bum Jun
   Kim, "Radial Müntz-Szász Networks: Neural Architectures with Learnable Power Bases for
   Multidimensional Singularities", arXiv:2602.08419 (v2), https://arxiv.org/abs/2602.08419v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Log-Primitive, Cumulative-Gap Exponents, and RMN-Direct Architecture

Formalization of the RMN-Direct architecture, cumulative-gap exponent parameterization,
limit-stable logarithmic primitive, linear independence of real powers, closed-form radial
derivatives and Laplacians, and exact power/logarithmic representability theorems from
N'guessan and Kim, *Radial Müntz-Szász Networks: Neural Architectures with Learnable Power
Bases for Multidimensional Singularities* (`arXiv:2602.08419v2`).

## Main declarations

* `Papers.arxiv_2602_08419.logPrimitive`: the limit-stable log-primitive
  $\psi_{\log}(r; \mu) = (r^\mu - 1)/\mu$ for $\mu \neq 0$ and $\log r$ for $\mu = 0$, together
  with `logPrimitive_def`, `logPrimitive_zero`, `logPrimitive_of_ne_zero`, `logPrimitive_one`,
  `tendsto_logPrimitive_zero` (pointwise limit as $\mu \to 0$), first and second radial
  derivatives `hasDerivAt_logPrimitive_left` and `hasDerivAt_deriv_logPrimitive_left` valid for
  all $\mu \in \mathbb{R}$, and the quadratic Taylor remainder bound
  `abs_logPrimitive_sub_quadratic_taylor_le`.
* `Papers.arxiv_2602_08419.linearIndependent_rpow_Ioo`,
  `Papers.arxiv_2602_08419.not_exists_finset_sum_rpow_eq_log`,
  `Papers.arxiv_2602_08419.not_exists_finset_sum_rpow_eq_log_Ioi`: linear independence of
  distinct real power functions on $(a, b) \subset (0, \infty)$ and non-representability of
  $\log r$ as any finite linear combination of real powers.
* `Papers.arxiv_2602_08419.cumGapExponents`: cumulative-gap exponent parameterization via
  `Real.softplus`, together with `strictMono_cumGapExponents`, `cumGapExponents_last`,
  `cumGapExponents_mem_Ioc`, `contDiff_cumGapExponents`, and surjectivity
  `exists_cumGapExponents_eq`.
* `Papers.arxiv_2602_08419.RMNDirectParams`,
  `Papers.arxiv_2602_08419.RMNDirectParams.paramCount`,
  `Papers.arxiv_2602_08419.RMNDirectParams.paramCount_twelve`,
  `Papers.arxiv_2602_08419.RMNDirectParams.eval`,
  `Papers.arxiv_2602_08419.RMNDirectParams.gradient_eval`,
  `Papers.arxiv_2602_08419.RMNDirectParams.laplacian_eval`: parameter bundle ($2K + 3$
  parameters, $27$ at $K = 12$), forward evaluation on `EuclideanSpace ℝ (Fin d)`, and exact
  closed-form spatial gradient and Laplacian away from the origin.
* `Papers.arxiv_2602_08419.RMNDirectParams.exists_exact_single_power`,
  `Papers.arxiv_2602_08419.RMNDirectParams.exists_exact_multi_power`,
  `Papers.arxiv_2602_08419.RMNDirectParams.exists_exact_log_norm`: exact representation of
  single radial powers ($K = 2$), finite multi-power sums ($K \ge J + 1$), and $\log \|x\|$
  with ordered cumulative-gap exponents in $(\mu_{\min}, \mu_{\max}]$.

## Source correspondence

* Section 4.1 (`subsec:rmn_definition`, Definition 19, Eqs. (21)–(25)):
  `RMNDirectParams`, `RMNDirectParams.paramCount`, `RMNDirectParams.paramCount_twelve`,
  `RMNDirectParams.eval`, `cumGapExponents`, `strictMono_cumGapExponents`,
  `cumGapExponents_last`, `cumGapExponents_mem_Ioc`, `contDiff_cumGapExponents`,
  `exists_cumGapExponents_eq`.
* Section 4.2 (`subsec:log_treatment`, Proposition 20, Definition 21, Proposition 22,
  Eqs. (26)–(27), and Appendix B.1 Taylor switch):
  `linearIndependent_rpow_Ioo`, `not_exists_finset_sum_rpow_eq_log`,
  `not_exists_finset_sum_rpow_eq_log_Ioi`, `logPrimitive`, `logPrimitive_def`,
  `logPrimitive_zero`, `logPrimitive_of_ne_zero`, `tendsto_logPrimitive_zero`,
  `abs_logPrimitive_sub_quadratic_taylor_le`.
* Section 4.4 (`subsec:derivatives`, Proposition 23, Eqs. (28)–(29)):
  `hasDerivAt_logPrimitive_left`, `hasDerivAt_deriv_logPrimitive_left`,
  `RMNDirectParams.gradient_eval`, `RMNDirectParams.laplacian_eval`.
* Appendix A.3 (`app:moved_statements`, Propositions 29–30):
  `RMNDirectParams.exists_exact_single_power`, `RMNDirectParams.exists_exact_multi_power`,
  `RMNDirectParams.exists_exact_log_norm`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_08419

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### 1. Log-Primitive, Limit at Zero, Radial Derivatives, and Taylor Bound -/

section LogPrimitive

/-- Limit-stable logarithmic primitive $\psi_{\log}(r; \mu)$, defined as $(r^\mu - 1)/\mu$ for
$\mu \neq 0$ and $\log r$ at $\mu = 0$. -/
def logPrimitive (r μ : ℝ) : ℝ :=
  if μ = 0 then Real.log r else (r ^ μ - 1) / μ

/-- Definitional expansion of `logPrimitive`. -/
theorem logPrimitive_def (r μ : ℝ) :
    logPrimitive r μ = if μ = 0 then Real.log r else (r ^ μ - 1) / μ := rfl

/-- At $\mu = 0$, `logPrimitive r 0` equals `Real.log r`. -/
@[simp, grind =]
theorem logPrimitive_zero (r : ℝ) : logPrimitive r 0 = Real.log r := by
  simp [logPrimitive]

/-- For $\mu \neq 0$, `logPrimitive r μ` equals `(r ^ μ - 1) / μ`. -/
theorem logPrimitive_of_ne_zero (r : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    logPrimitive r μ = (r ^ μ - 1) / μ :=
  ite_eq_right hμ

/-- At $r = 1$, `logPrimitive 1 μ` vanishes for every $\mu \in \mathbb{R}$. -/
@[simp, grind =]
theorem logPrimitive_one (μ : ℝ) : logPrimitive 1 μ = 0 := by
  by_cases hμ : μ = 0 <;> simp [logPrimitive, hμ]

/-- Pointwise convergence of the log-primitive: for every $r > 0$, $\psi_{\log}(r; \mu) \to \log r$
as $\mu \to 0$. -/
theorem tendsto_logPrimitive_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun μ ↦ logPrimitive r μ) (nhds 0) (nhds (Real.log r)) := by
  have hd : HasDerivAt (fun μ : ℝ ↦ r ^ μ) (Real.log r) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_rpow hr
  have hsl : Tendsto (fun μ : ℝ ↦ (r ^ μ - 1) / μ) (nhdsWithin 0 {0}ᶜ) (nhds (Real.log r)) := by
    simpa [zero_add, Real.rpow_zero, smul_eq_mul, div_eq_inv_mul] using hd.tendsto_slope_zero
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hsl ε hε
  refine ⟨δ, hδ, fun {μ} hμ ↦ ?_⟩
  by_cases h0 : μ = 0
  · subst h0; simpa using hε
  · rw [logPrimitive_of_ne_zero r h0]
    exact hball h0 hμ

/-- First radial derivative of `logPrimitive s μ` at $r > 0$, valid for all $\mu \in \mathbb{R}$
including $\mu = 0$: $\partial_r \psi_{\log}(r; \mu) = r^{\mu - 1}$. -/
theorem hasDerivAt_logPrimitive_left {r μ : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ logPrimitive s μ) (r ^ (μ - 1)) r := by
  by_cases hμ : μ = 0
  · subst hμ
    have hfun : (fun s ↦ logPrimitive s 0) = Real.log := funext logPrimitive_zero
    rw [hfun, zero_sub, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hr.ne'
  · have hfun : (fun s ↦ logPrimitive s μ) = fun s ↦ (s ^ μ - 1) / μ :=
      funext fun s ↦ logPrimitive_of_ne_zero s hμ
    rw [hfun]
    have hd := ((Real.hasDerivAt_rpow_const (p := μ) (Or.inl hr.ne')).sub_const (1 : ℝ)).div_const μ
    convert hd using 1
    rw [mul_div_cancel_left₀ _ hμ]

/-- Radial derivative value of `logPrimitive` at $r > 0$ for all $\mu \in \mathbb{R}$. -/
theorem deriv_logPrimitive_left {r μ : ℝ} (hr : 0 < r) :
    deriv (fun s ↦ logPrimitive s μ) r = r ^ (μ - 1) :=
  (hasDerivAt_logPrimitive_left hr).deriv

/-- Second radial derivative of `logPrimitive s μ` at $r > 0$, valid for all $\mu \in \mathbb{R}$
including $\mu = 0$: $\partial_r^2 \psi_{\log}(r; \mu) = (\mu - 1) r^{\mu - 2}$. -/
theorem hasDerivAt_deriv_logPrimitive_left {r μ : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ deriv (fun t ↦ logPrimitive t μ) s) ((μ - 1) * r ^ (μ - 2)) r := by
  have heq : (fun s ↦ deriv (fun t ↦ logPrimitive t μ) s) =ᶠ[nhds r]
      fun s ↦ s ^ (μ - 1) := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact deriv_logPrimitive_left hs
  have hd : HasDerivAt (fun s : ℝ ↦ s ^ (μ - 1)) ((μ - 1) * r ^ (μ - 1 - 1)) r :=
    Real.hasDerivAt_rpow_const (p := μ - 1) (Or.inl hr.ne')
  rw [show μ - 1 - 1 = μ - 2 by ring] at hd
  exact hd.congr_of_eventuallyEq heq

/-- Smoothness of `s ↦ logPrimitive s μ` at every $r > 0$ and for every $\mu \in \mathbb{R}$. -/
theorem contDiffAt_logPrimitive_left {r μ : ℝ} (hr : 0 < r) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun s ↦ logPrimitive s μ) r := by
  by_cases hμ : μ = 0
  · subst hμ
    have hfun : (fun s ↦ logPrimitive s 0) = Real.log := funext logPrimitive_zero
    rw [hfun]
    exact Real.contDiffAt_log.2 hr.ne'
  · have hfun : (fun s ↦ logPrimitive s μ) = fun s ↦ (s ^ μ - 1) / μ :=
      funext fun s ↦ logPrimitive_of_ne_zero s hμ
    rw [hfun]
    exact ((Real.contDiffAt_rpow_const_of_ne hr.ne').sub contDiffAt_const).div_const μ

private lemma iteratedDeriv_exp_mul (L : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ ↦ Real.exp (s * L)) t = L ^ k * Real.exp (t * L) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun s : ℝ ↦ Real.exp (s * L)) =
        fun s ↦ L ^ k * Real.exp (s * L) := funext ih
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ ↦ s * L) L t := by
      simpa using (hasDerivAt_id t).mul_const L
    have hd : HasDerivAt (fun s : ℝ ↦ L ^ k * Real.exp (s * L))
        (L ^ k * (Real.exp (t * L) * L)) t :=
      h1.exp.const_mul (L ^ k)
    rw [hd.deriv]
    ring

/-- Quadratic Taylor remainder bound for the log-primitive near $\mu = 0$: for $r > 0$ and
$|\mu| \le 1$,
$$|\psi_{\log}(r; \mu) - (\log r + \tfrac{1}{2}\mu (\log r)^2)|
  \le \frac{|\mu|^2 |\log r|^3 e^{|\log r|}}{6}.$$ -/
theorem abs_logPrimitive_sub_quadratic_taylor_le {r μ : ℝ} (hr : 0 < r) (hμ : |μ| ≤ 1) :
    |logPrimitive r μ - (Real.log r + μ * (Real.log r) ^ 2 / 2)| ≤
      |μ| ^ 2 * |Real.log r| ^ 3 * Real.exp |Real.log r| / 6 := by
  by_cases hμ0 : μ = 0
  · subst hμ0; simp
  set L : ℝ := Real.log r
  let f : ℝ → ℝ := fun t ↦ Real.exp (t * L)
  have hf_smooth : ContDiff ℝ ⊤ f :=
    Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)
  have hf_c3 : ContDiffOn ℝ 3 f (uIcc 0 μ) := (hf_smooth.of_le le_top).contDiffOn
  obtain ⟨t', ht'_mem, ht'_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x₀ := 0) (x := μ) (n := 2)
      (Ne.symm hμ0) hf_c3
  have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) μ) := uniqueDiffOn_uIcc (Ne.symm hμ0)
  have hpoly : taylorWithinEval f 2 (uIcc 0 μ) 0 μ = 1 + μ * L + μ ^ 2 * L ^ 2 / 2 := by
    rw [taylor_within_apply]
    have hcoeff : ∀ k : ℕ, iteratedDerivWithin k f (uIcc 0 μ) 0 = L ^ k := fun k ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf_smooth.of_le le_top).contDiffAt
        left_mem_uIcc, iteratedDeriv_exp_mul L k 0]
      simp
    simp_rw [hcoeff, sub_zero, smul_eq_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial, Nat.cast_one, inv_one, pow_zero, one_mul, pow_one, mul_one]
    ring
  have hfμ : f μ = r ^ μ := by
    dsimp only [f, L]
    rw [Real.rpow_def_of_pos hr, mul_comm]
  have hrem : r ^ μ - (1 + μ * L + μ ^ 2 * L ^ 2 / 2) =
      L ^ 3 * Real.exp (t' * L) * μ ^ 3 / 6 := by
    have h3 : iteratedDeriv 3 f t' = L ^ 3 * Real.exp (t' * L) := iteratedDeriv_exp_mul L 3 t'
    rw [hfμ, hpoly, h3, sub_zero] at ht'_eq
    convert ht'_eq using 1
    norm_num [Nat.factorial]
  have hdiv : logPrimitive r μ - (L + μ * L ^ 2 / 2) =
      L ^ 3 * Real.exp (t' * L) * μ ^ 2 / 6 := by
    rw [logPrimitive_of_ne_zero r hμ0]
    have hmul : (r ^ μ - 1) / μ - (L + μ * L ^ 2 / 2) =
        (r ^ μ - (1 + μ * L + μ ^ 2 * L ^ 2 / 2)) / μ := by
      field_simp [hμ0]
      ring
    rw [hmul, hrem]
    field_simp [hμ0]
  have ht'_abs : |t'| ≤ 1 := by
    rcases le_total 0 μ with h0μ | hμ0'
    · rw [uIoo_of_le h0μ] at ht'_mem
      rw [abs_of_pos ht'_mem.1]
      exact ht'_mem.2.le.trans ((abs_of_nonneg h0μ) ▸ hμ)
    · rw [uIoo_of_ge hμ0'] at ht'_mem
      rw [abs_of_neg ht'_mem.2]
      have hneg : -t' ≤ -μ := neg_le_neg ht'_mem.1.le
      exact hneg.trans ((abs_of_nonpos hμ0') ▸ hμ)
  have hexp_le : Real.exp (t' * L) ≤ Real.exp |L| := by
    refine Real.exp_le_exp.mpr ?_
    calc t' * L ≤ |t' * L| := le_abs_self _
      _ = |t'| * |L| := abs_mul _ _
      _ ≤ 1 * |L| := mul_le_mul_of_nonneg_right ht'_abs (abs_nonneg L)
      _ = |L| := one_mul _
  rw [hdiv, abs_div, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos (Real.exp_pos _),
    abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have hprod : |L| ^ 3 * Real.exp (t' * L) * |μ| ^ 2 =
      |μ| ^ 2 * |L| ^ 3 * Real.exp (t' * L) := by ring
  rw [hprod]
  gcongr

end LogPrimitive

/-! ### 2. Linear Independence of Real Powers and Non-Representability of `log r` -/

section LinearIndependence

private theorem linearIndependent_exp_Ioo :
    ∀ {K : ℕ} {α β : ℝ}, α < β → ∀ {ν : Fin K → ℝ}, Function.Injective ν →
      ∀ {c : Fin K → ℝ}, (∀ t ∈ Ioo α β, ∑ k : Fin K, c k * Real.exp (t * ν k) = 0) →
        ∀ k : Fin K, c k = 0
  | 0, _, _, _, _, _, _, _ => fun k ↦ Fin.elim0 k
  | n + 1, α, β, hαβ, ν, hν, c, hsum => by
    have hshift : ∀ t ∈ Ioo α β,
        c 0 + ∑ j : Fin n, c j.succ * Real.exp (t * (ν j.succ - ν 0)) = 0 := by
      intro t ht
      have h0 := hsum t ht
      have hmul := congrArg (fun z ↦ Real.exp (-(t * ν 0)) * z) h0
      simp only [mul_zero, Finset.mul_sum] at hmul
      have hterm : ∀ k : Fin (n + 1),
          Real.exp (-(t * ν 0)) * (c k * Real.exp (t * ν k)) =
            c k * Real.exp (t * (ν k - ν 0)) := fun k ↦ by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      simp_rw [hterm, Fin.sum_univ_succ] at hmul
      simpa using hmul
    have hderiv_sum : ∀ t ∈ Ioo α β,
        ∑ j : Fin n, (c j.succ * (ν j.succ - ν 0)) * Real.exp (t * (ν j.succ - ν 0)) = 0 := by
      intro t ht
      let g : ℝ → ℝ := fun s ↦ c 0 + ∑ j : Fin n, c j.succ * Real.exp (s * (ν j.succ - ν 0))
      have hg_eq : g =ᶠ[nhds t] fun _ : ℝ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact hshift s hs
      have hterm_deriv : ∀ j : Fin n,
          HasDerivAt (fun s : ℝ ↦ c j.succ * Real.exp (s * (ν j.succ - ν 0)))
            ((c j.succ * (ν j.succ - ν 0)) * Real.exp (t * (ν j.succ - ν 0))) t := fun j ↦ by
        have hlin : HasDerivAt (fun s : ℝ ↦ s * (ν j.succ - ν 0)) (ν j.succ - ν 0) t := by
          simpa using (hasDerivAt_id t).mul_const (ν j.succ - ν 0)
        exact (hlin.exp.const_mul (c j.succ)).congr_deriv (by ring)
      have hg_deriv : HasDerivAt g
          (∑ j : Fin n, (c j.succ * (ν j.succ - ν 0)) * Real.exp (t * (ν j.succ - ν 0))) t := by
        have hsum_d := HasDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) ↦
          hterm_deriv j
        simpa [g] using hsum_d.const_add (c 0)
      have hzero_deriv : HasDerivAt g 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hg_eq
      exact hg_deriv.unique hzero_deriv
    have hν' : Function.Injective (fun j : Fin n ↦ ν j.succ - ν 0) := fun i j hij ↦
      Fin.succ_injective _ (hν (sub_left_inj.mp hij))
    have hc_succ : ∀ j : Fin n, c j.succ = 0 := by
      intro j
      have hprod := linearIndependent_exp_Ioo hαβ hν' hderiv_sum j
      have hne : ν j.succ - ν 0 ≠ 0 :=
        sub_ne_zero.mpr (hν.ne (Fin.succ_ne_zero j))
      exact (mul_eq_zero.mp hprod).resolve_right hne
    have hmid : (α + β) / 2 ∈ Ioo α β := ⟨by linarith, by linarith⟩
    have hc0 : c 0 = 0 := by
      have h := hshift ((α + β) / 2) hmid
      simp only [hc_succ, zero_mul, Finset.sum_const_zero, add_zero] at h
      exact h
    intro k
    exact Fin.cases hc0 hc_succ k

/-- **Linear independence of distinct real powers on $(a, b) \subset (0, \infty)$**:
if $\mu : \mathrm{Fin}\,K \to \mathbb{R}$ is injective and $\sum_{k=1}^K c_k r^{\mu_k} = 0$ on
$(a, b)$, then $c_k = 0$ for every $k$. -/
theorem linearIndependent_rpow_Ioo {K : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {μ : Fin K → ℝ} (hμ : Function.Injective μ) {c : Fin K → ℝ}
    (hsum : ∀ r ∈ Ioo a b, ∑ k : Fin K, c k * r ^ μ k = 0) :
    ∀ k : Fin K, c k = 0 := by
  have hlog : Real.log a < Real.log b := Real.log_lt_log ha hab
  refine linearIndependent_exp_Ioo hlog hμ fun t ht ↦ ?_
  have hexp_mem : Real.exp t ∈ Ioo a b := by
    refine ⟨?_, ?_⟩
    · calc a = Real.exp (Real.log a) := (Real.exp_log ha).symm
        _ < Real.exp t := Real.exp_lt_exp.mpr ht.1
    · calc Real.exp t < Real.exp (Real.log b) := Real.exp_lt_exp.mpr ht.2
        _ = b := Real.exp_log (ha.trans hab)
  have h := hsum (Real.exp t) hexp_mem
  have hpow : ∀ k : Fin K, (Real.exp t) ^ μ k = Real.exp (t * μ k) := fun k ↦
    (Real.exp_mul t (μ k)).symm
  simpa only [hpow] using h

/-- `Finset`-indexed form of linear independence of real powers on $(a, b) \subset (0, \infty)$. -/
theorem linearIndependent_rpow_Ioo_finset {s : Finset ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {c : ℝ → ℝ} (hsum : ∀ r ∈ Ioo a b, ∑ ν ∈ s, c ν * r ^ ν = 0) :
    ∀ ν ∈ s, c ν = 0 := by
  let e : Fin s.card ≃ s := s.equivFin.symm
  have hμ : Function.Injective (fun i : Fin s.card ↦ (e i : ℝ)) :=
    Subtype.val_injective.comp e.injective
  have hfin : ∀ r ∈ Ioo a b, ∑ i : Fin s.card, c (e i) * r ^ (e i : ℝ) = 0 := by
    intro r hr
    rw [← hsum r hr, ← Finset.sum_coe_sort s]
    exact Fintype.sum_equiv e (fun i ↦ c (e i) * r ^ (e i : ℝ))
      (fun x : s ↦ c x * r ^ (x : ℝ)) fun _ ↦ rfl
  intro ν hν
  have h0 := linearIndependent_rpow_Ioo ha hab hμ hfin (e.symm ⟨ν, hν⟩)
  simpa using h0

/-- **Non-representability of $\log r$ by real power sums on $(a, b)$**: for $0 < a < b$, there is
no finite sum $\sum_{k=1}^K c_k r^{\mu_k}$ equal to $\log r$ on $(a, b)$. -/
theorem not_exists_finset_sum_rpow_eq_log {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ¬ ∃ (K : ℕ) (c : Fin K → ℝ) (μ : Fin K → ℝ),
      ∀ r ∈ Ioo a b, ∑ k : Fin K, c k * r ^ μ k = Real.log r := by
  classical
  rintro ⟨K, c, μ, heq⟩
  have hderiv : ∀ r ∈ Ioo a b,
      (∑ k : Fin K, (c k * μ k) * r ^ (μ k - 1)) - 1 * r ^ (-1 : ℝ) = 0 := by
    intro r hr
    have hr0 : 0 < r := ha.trans hr.1
    let g : ℝ → ℝ := fun s ↦ ∑ k : Fin K, c k * s ^ μ k
    have hg_eq : g =ᶠ[nhds r] Real.log := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact heq s hs
    have hterm : ∀ k : Fin K,
        HasDerivAt (fun s : ℝ ↦ c k * s ^ μ k) ((c k * μ k) * r ^ (μ k - 1)) r := fun k ↦ by
      convert (Real.hasDerivAt_rpow_const (p := μ k) (Or.inl hr0.ne')).const_mul (c k) using 1
      ring
    have hg_deriv : HasDerivAt g (∑ k : Fin K, (c k * μ k) * r ^ (μ k - 1)) r := by
      have hsum_d := HasDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (Fin K))) ↦ hterm k
      convert hsum_d using 1
      ext s
      simp [g]
    have hlog_deriv : HasDerivAt g r⁻¹ r :=
      (Real.hasDerivAt_log hr0.ne').congr_of_eventuallyEq hg_eq
    have huniq := hg_deriv.unique hlog_deriv
    rw [Real.rpow_neg_one, one_mul, sub_eq_zero]
    exact huniq
  let s : Finset ℝ := insert (-1) (Finset.univ.image (fun k : Fin K ↦ μ k - 1))
  let d : ℝ → ℝ := fun ν ↦
    (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ μ k - 1 = ν), c k * μ k) -
      if ν = -1 then 1 else 0
  have hsum_s : ∀ r ∈ Ioo a b, ∑ ν ∈ s, d ν * r ^ ν = 0 := by
    intro r hr
    have hfib : ∑ ν ∈ Finset.univ.image (fun k : Fin K ↦ μ k - 1),
        (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ μ k - 1 = ν), c k * μ k) * r ^ ν =
        ∑ k : Fin K, (c k * μ k) * r ^ (μ k - 1) := by
      simp_rw [Finset.sum_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.univ.image (fun k : Fin K ↦ μ k - 1))
        (g := fun k : Fin K ↦ μ k - 1)
        (f := fun k : Fin K ↦ (c k * μ k) * r ^ (μ k - 1))
        (fun k _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ k))]
      refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(Finset.mem_filter.mp hk).2]
    have hsplit : ∑ ν ∈ s, d ν * r ^ ν =
        (∑ ν ∈ s, (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ μ k - 1 = ν), c k * μ k) * r ^ ν) -
          ∑ ν ∈ s, (if ν = -1 then (1 : ℝ) else 0) * r ^ ν := by
      simp only [d, sub_mul, Finset.sum_sub_distrib]
    have hextra : ∑ ν ∈ s,
        (∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ μ k - 1 = ν), c k * μ k) * r ^ ν =
        ∑ k : Fin K, (c k * μ k) * r ^ (μ k - 1) := by
      by_cases hm1 : (-1 : ℝ) ∈ Finset.univ.image (fun k : Fin K ↦ μ k - 1)
      · rw [show s = Finset.univ.image (fun k : Fin K ↦ μ k - 1) from Finset.insert_eq_of_mem hm1]
        exact hfib
      · rw [Finset.sum_insert hm1, hfib]
        have hemp : Finset.univ.filter (fun k : Fin K ↦ μ k - 1 = -1) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro hk
          exact hm1 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
        rw [hemp, Finset.sum_empty, zero_mul, zero_add]
    have hone : ∑ ν ∈ s, (if ν = -1 then (1 : ℝ) else 0) * r ^ ν = 1 * r ^ (-1 : ℝ) := by
      have hm1s : (-1 : ℝ) ∈ s := Finset.mem_insert_self _ _
      rw [Finset.sum_eq_single (-1)]
      · simp
      · intro ν _ hν; simp [hν]
      · intro habs; exact (habs hm1s).elim
    rw [hsplit, hextra, hone]
    exact hderiv r hr
  have hd_neg1 := linearIndependent_rpow_Ioo_finset ha hab hsum_s (-1) (Finset.mem_insert_self _ _)
  have hzero_filter :
      ∑ k ∈ Finset.univ.filter (fun k : Fin K ↦ μ k - 1 = -1), c k * μ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hμ0 : μ k = 0 := by linarith [(Finset.mem_filter.mp hk).2]
    simp [hμ0]
  simp only [d, hzero_filter, ↓reduceIte, zero_sub, neg_eq_zero, one_ne_zero] at hd_neg1

/-- **Non-representability of $\log r$ by real power sums on $(0, \infty)$**. -/
theorem not_exists_finset_sum_rpow_eq_log_Ioi :
    ¬ ∃ (K : ℕ) (c : Fin K → ℝ) (μ : Fin K → ℝ),
      ∀ r : ℝ, 0 < r → ∑ k : Fin K, c k * r ^ μ k = Real.log r := by
  rintro ⟨K, c, μ, heq⟩
  refine not_exists_finset_sum_rpow_eq_log zero_lt_one one_lt_two ⟨K, c, μ, fun r hr ↦ ?_⟩
  exact heq r (zero_lt_one.trans hr.1)

end LinearIndependence

/-! ### 3. Cumulative-Gap Exponent Parameterization -/

section CumGapExponents

/-- Cumulative-gap exponent parameterization mapping raw parameters $s \in \mathbb{R}^K$
into ordered exponents in $(\mu_{\min}, \mu_{\max}]$ via
$\delta_k = \mathrm{softplus}(s_k) + \varepsilon$, $\sigma_k = \sum_{j \le k} \delta_j$,
$u_k = \sigma_k / \sigma_{K-1}$, and $\mu_k = \mu_{\min} + (\mu_{\max} - \mu_{\min}) u_k$. -/
def cumGapExponents (K : ℕ) (μ_min μ_max ε : ℝ) (s : Fin K → ℝ) : Fin K → ℝ :=
  match K with
  | 0 => Fin.elim0
  | m + 1 =>
    let δ : Fin (m + 1) → ℝ := fun k ↦ Real.softplus (s k) + ε
    let σ : Fin (m + 1) → ℝ := fun k ↦ ∑ j ∈ Finset.Iic k, δ j
    fun k ↦ μ_min + (μ_max - μ_min) * (σ k / σ (Fin.last m))

/-- Definitional evaluation of `cumGapExponents` in the nonempty case $K = m + 1$. -/
theorem cumGapExponents_succ_apply (m : ℕ) (μ_min μ_max ε : ℝ)
    (s : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    cumGapExponents (m + 1) μ_min μ_max ε s k =
      μ_min + (μ_max - μ_min) *
        ((∑ j ∈ Finset.Iic k, (Real.softplus (s j) + ε)) /
          (∑ j ∈ Finset.Iic (Fin.last m), (Real.softplus (s j) + ε))) := rfl

private lemma cumGap_delta_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < Real.softplus x + ε :=
  add_pos (Real.softplus_pos x) hε

private lemma cumGap_sigma_pos {m : ℕ} {ε : ℝ} (hε : 0 < ε) (s : Fin (m + 1) → ℝ)
    (k : Fin (m + 1)) : 0 < ∑ j ∈ Finset.Iic k, (Real.softplus (s j) + ε) := by
  calc 0 < Real.softplus (s k) + ε := cumGap_delta_pos hε (s k)
    _ ≤ ∑ j ∈ Finset.Iic k, (Real.softplus (s j) + ε) :=
      Finset.single_le_sum (fun j _ ↦ (cumGap_delta_pos hε (s j)).le)
        (Finset.mem_Iic.mpr le_rfl)

/-- For $\varepsilon > 0$ and $\mu_{\min} < \mu_{\max}$, `cumGapExponents` produces strictly
increasing exponents. -/
theorem strictMono_cumGapExponents {K : ℕ} {μ_min μ_max ε : ℝ}
    (hε : 0 < ε) (hμ : μ_min < μ_max) (s : Fin K → ℝ) :
    StrictMono (cumGapExponents K μ_min μ_max ε s) := by
  cases K with
  | zero => intro k; exact Fin.elim0 k
  | succ m =>
    intro k₁ k₂ hk
    simp only [cumGapExponents_succ_apply]
    have hσ_last : 0 < ∑ j ∈ Finset.Iic (Fin.last m), (Real.softplus (s j) + ε) :=
      cumGap_sigma_pos hε s (Fin.last m)
    have hsub : Finset.Iic k₁ ⊆ Finset.Iic k₂ := Finset.Iic_subset_Iic.mpr hk.le
    have hk₂_mem : k₂ ∈ Finset.Iic k₂ \ Finset.Iic k₁ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_Iic.mpr le_rfl, mt Finset.mem_Iic.mp (not_le.mpr hk)⟩
    have hdiff_pos : 0 < ∑ j ∈ Finset.Iic k₂ \ Finset.Iic k₁, (Real.softplus (s j) + ε) :=
      lt_of_lt_of_le (cumGap_delta_pos hε (s k₂))
        (Finset.single_le_sum (fun j _ ↦ (cumGap_delta_pos hε (s j)).le) hk₂_mem)
    have hσ_lt : (∑ j ∈ Finset.Iic k₁, (Real.softplus (s j) + ε)) <
        ∑ j ∈ Finset.Iic k₂, (Real.softplus (s j) + ε) := by
      rw [← Finset.sum_sdiff hsub]
      linarith
    have hu_lt := div_lt_div_of_pos_right hσ_lt hσ_last
    linarith [mul_lt_mul_of_pos_left hu_lt (sub_pos.mpr hμ)]

/-- For $K = m + 1$ and $\varepsilon > 0$, the last exponent equals $\mu_{\max}$. -/
theorem cumGapExponents_last {m : ℕ} {μ_min μ_max ε : ℝ}
    (hε : 0 < ε) (s : Fin (m + 1) → ℝ) :
    cumGapExponents (m + 1) μ_min μ_max ε s (Fin.last m) = μ_max := by
  simp only [cumGapExponents_succ_apply]
  have hσ_last : (∑ j ∈ Finset.Iic (Fin.last m), (Real.softplus (s j) + ε)) ≠ 0 :=
    (cumGap_sigma_pos hε s (Fin.last m)).ne'
  rw [div_self hσ_last, mul_one, add_sub_cancel]

/-- For $\varepsilon > 0$ and $\mu_{\min} < \mu_{\max}$, every exponent produced by
`cumGapExponents` lies in $(\mu_{\min}, \mu_{\max}]$. -/
theorem cumGapExponents_mem_Ioc {K : ℕ} {μ_min μ_max ε : ℝ}
    (hε : 0 < ε) (hμ : μ_min < μ_max) (s : Fin K → ℝ) (k : Fin K) :
    μ_min < cumGapExponents K μ_min μ_max ε s k ∧
      cumGapExponents K μ_min μ_max ε s k ≤ μ_max := by
  cases K with
  | zero => exact Fin.elim0 k
  | succ m =>
    refine ⟨?_, ?_⟩
    · simp only [cumGapExponents_succ_apply]
      have hσ_k := cumGap_sigma_pos hε s k
      have hσ_last := cumGap_sigma_pos hε s (Fin.last m)
      have hu_pos : 0 < (∑ j ∈ Finset.Iic k, (Real.softplus (s j) + ε)) /
          (∑ j ∈ Finset.Iic (Fin.last m), (Real.softplus (s j) + ε)) :=
        div_pos hσ_k hσ_last
      linarith [mul_pos (sub_pos.mpr hμ) hu_pos]
    · calc cumGapExponents (m + 1) μ_min μ_max ε s k
          ≤ cumGapExponents (m + 1) μ_min μ_max ε s (Fin.last m) :=
            (strictMono_cumGapExponents hε hμ s).monotone (Fin.le_last k)
        _ = μ_max := cumGapExponents_last hε s

private lemma contDiff_softplus_top : ContDiff ℝ ⊤ Real.softplus := by
  have hfun : Real.softplus = fun z : ℝ ↦ Real.log (1 + Real.exp z) :=
    funext Real.softplus_def
  rw [hfun]
  exact ContDiff.log (contDiff_const.add Real.contDiff_exp) fun z ↦ by positivity

/-- Smoothness of the cumulative-gap exponent map $s \mapsto \mu(s)$ for $\varepsilon > 0$. -/
theorem contDiff_cumGapExponents {K : ℕ} {μ_min μ_max ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤ (fun s : Fin K → ℝ ↦ cumGapExponents K μ_min μ_max ε s) := by
  rw [contDiff_pi]
  intro k
  cases K with
  | zero => exact Fin.elim0 k
  | succ m =>
    have hcoord : ∀ a : Fin (m + 1), ContDiff ℝ ⊤ (fun s : Fin (m + 1) → ℝ ↦ s a) := fun a ↦
      contDiff_pi.mp contDiff_id a
    have hsum_cd : ∀ i : Fin (m + 1),
        ContDiff ℝ ⊤ (fun s : Fin (m + 1) → ℝ ↦
          ∑ j ∈ Finset.Iic i, (Real.softplus (s j) + ε)) := fun i ↦ by
      refine Finset.induction_on (Finset.Iic i) (by simpa using contDiff_const) ?_
      intro a S ha ih
      simp_rw [Finset.sum_insert ha]
      exact ((contDiff_softplus_top.comp (hcoord a)).add contDiff_const).add ih
    have hden_ne : ∀ s : Fin (m + 1) → ℝ,
        (∑ j ∈ Finset.Iic (Fin.last m), (Real.softplus (s j) + ε)) ≠ 0 := fun s ↦
      (cumGap_sigma_pos hε s (Fin.last m)).ne'
    have hfun : (fun s : Fin (m + 1) → ℝ ↦ cumGapExponents (m + 1) μ_min μ_max ε s k) =
        fun s ↦ μ_min + (μ_max - μ_min) *
          ((∑ j ∈ Finset.Iic k, (Real.softplus (s j) + ε)) /
            (∑ j ∈ Finset.Iic (Fin.last m), (Real.softplus (s j) + ε))) :=
      funext fun s ↦ cumGapExponents_succ_apply m μ_min μ_max ε s k
    rw [hfun]
    exact contDiff_const.add
      (contDiff_const.mul ((hsum_cd k).div (hsum_cd (Fin.last m)) hden_ne))

/-- **Surjectivity of cumulative-gap exponents**: for any $\varepsilon > 0$ and any strictly
increasing tuple $\mu_0 < \mu_1 < \cdots < \mu_m$ with $\mu_{\min} < \mu_0$ and
$\mu_m = \mu_{\max}$, there exists $s \in \mathbb{R}^{m+1}$ realizing $\mu$. -/
theorem exists_cumGapExponents_eq {m : ℕ} {μ_min μ_max ε : ℝ}
    (hε : 0 < ε) {μ : Fin (m + 1) → ℝ} (hmono : StrictMono μ)
    (h0 : μ_min < μ 0) (hlast : μ (Fin.last m) = μ_max) :
    ∃ s : Fin (m + 1) → ℝ, cumGapExponents (m + 1) μ_min μ_max ε s = μ := by
  let g : Fin (m + 1) → ℝ := Fin.cases (μ 0 - μ_min) (fun i ↦ μ i.succ - μ i.castSucc)
  have hg_pos : ∀ k : Fin (m + 1), 0 < g k := fun k ↦
    Fin.cases (sub_pos.mpr h0) (fun i ↦ sub_pos.mpr (hmono Fin.castSucc_lt_succ)) k
  have hg_sum : ∀ k : Fin (m + 1), ∑ j ∈ Finset.Iic k, g j = μ k - μ_min := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have hIic0 : Finset.Iic (0 : Fin (m + 1)) = {0} := by
        ext j
        simp
      rw [hIic0, Finset.sum_singleton]
      rfl
    | succ i ih =>
      have hIic_succ : Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) := by
        ext j
        simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
          Fin.val_succ, Fin.val_castSucc]
        omega
      have hnotMem : i.succ ∉ Finset.Iic i.castSucc := by
        simp [Fin.le_iff_val_le_val]
      rw [hIic_succ, Finset.sum_insert hnotMem, ih]
      change (μ i.succ - μ i.castSucc) + (μ i.castSucc - μ_min) = μ i.succ - μ_min
      ring
  let gmin : ℝ := Finset.univ.inf' Finset.univ_nonempty g
  have hgmin_pos : 0 < gmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hg_pos k
  let C : ℝ := (ε + 1) / gmin
  have hC_pos : 0 < C := div_pos (by linarith) hgmin_pos
  have hCg_gt : ∀ k : Fin (m + 1), ε < C * g k := fun k ↦ by
    have hle : gmin ≤ g k := Finset.inf'_le g (Finset.mem_univ k)
    have h1 : ε + 1 ≤ C * g k := by
      calc ε + 1 = C * gmin := by simp [C, div_mul_cancel₀ _ hgmin_pos.ne']
        _ ≤ C * g k := mul_le_mul_of_nonneg_left hle hC_pos.le
    linarith
  have hs_ex : ∀ k : Fin (m + 1), ∃ sk : ℝ, Real.softplus sk + ε = C * g k := fun k ↦ by
    have hmem : C * g k - ε ∈ Set.range Real.softplus := by
      rw [Real.range_softplus]
      exact sub_pos.mpr (hCg_gt k)
    obtain ⟨sk, hsk⟩ := hmem
    exact ⟨sk, by linarith⟩
  choose s hs using hs_ex
  have hσ_all : ∀ k : Fin (m + 1),
      ∑ j ∈ Finset.Iic k, (Real.softplus (s j) + ε) = C * (μ k - μ_min) := fun k ↦ by
    simp_rw [hs, ← Finset.mul_sum, hg_sum k]
  refine ⟨s, funext fun k ↦ ?_⟩
  rw [cumGapExponents_succ_apply]
  have hσ_last : ∑ j ∈ Finset.Iic (Fin.last m), (Real.softplus (s j) + ε) =
      C * (μ_max - μ_min) := by
    rw [← hlast]
    exact hσ_all (Fin.last m)
  have hrange_ne : μ_max - μ_min ≠ 0 := by
    have h0le : μ 0 ≤ μ (Fin.last m) := hmono.monotone (Fin.zero_le _)
    linarith
  rw [hσ_all k, hσ_last]
  have hdiv : (C * (μ k - μ_min)) / (C * (μ_max - μ_min)) = (μ k - μ_min) / (μ_max - μ_min) :=
    mul_div_mul_left _ _ hC_pos.ne'
  rw [hdiv, mul_div_cancel₀ _ hrange_ne, add_sub_cancel]

end CumGapExponents

/-! ### 4. RMN-Direct Architecture, Closed-Form Derivatives & Exact Representability -/

section RMNDirect

/-- Learnable parameter tuple for an RMN-Direct network with $K$ radial power terms:
$K$ coefficients $\{a_k\}_{k=1}^K$, $K$ exponents $\{\mu_k\}_{k=1}^K$, log-primitive coefficient
$c_0$, log-primitive exponent $\mu_{\log}$, and scalar bias $b_0$. -/
@[ext]
structure RMNDirectParams (K : ℕ) where
  /-- Linear combination weights $\{a_k\}_{k=1}^K$ for the radial power basis. -/
  coeffs : Fin K → ℝ
  /-- Learnable radial exponents $\{\mu_k\}_{k=1}^K$. -/
  exponents : Fin K → ℝ
  /-- Coefficient $c_0$ multiplying the log-primitive term. -/
  logCoeff : ℝ
  /-- Learnable exponent $\mu_{\log}$ inside the log-primitive term. -/
  logExp : ℝ
  /-- Scalar bias $b_0$. -/
  bias : ℝ

namespace RMNDirectParams

/-- Total scalar parameter count of an RMN-Direct network with $K$ radial power terms:
$K + K + 1 + 1 + 1 = 2K + 3$. -/
def paramCount (K : ℕ) : ℕ := 2 * K + 3

/-- At the default $K = 12$ basis terms, RMN-Direct has $2 \cdot 12 + 3 = 27$ parameters. -/
theorem paramCount_twelve : paramCount 12 = 27 := rfl

/-- Forward evaluation of RMN-Direct on $\mathbb{R}^d$:
$$\phi_{\mathrm{RMN}}(x) = \sum_{k=1}^K a_k \|x\|^{\mu_k}
  + c_0 \psi_{\log}(\|x\|; \mu_{\log}) + b_0.$$ -/
def eval {d K : ℕ} (p : RMNDirectParams K) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ k : Fin K, p.coeffs k * ‖x‖ ^ p.exponents k) +
    p.logCoeff * logPrimitive ‖x‖ p.logExp + p.bias

/-- Definitional expansion of `RMNDirectParams.eval`. -/
theorem eval_def {d K : ℕ} (p : RMNDirectParams K) (x : EuclideanSpace ℝ (Fin d)) :
    p.eval x = (∑ k : Fin K, p.coeffs k * ‖x‖ ^ p.exponents k) +
      p.logCoeff * logPrimitive ‖x‖ p.logExp + p.bias := rfl

private lemma contDiffAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E} {n : WithTop ℕ∞}
    (hf : ∀ i ∈ s, ContDiffAt ℝ n (f i) x) :
    ContDiffAt ℝ n (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma laplacian_finset_sum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) x) :
    Δ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, Δ (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [congrFun (laplacian_const (E := E) (c := (0 : ℝ))) x]
  | insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    have ha_cd := hf a (Finset.mem_insert_self a s)
    have hs_cd := contDiffAt_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [ha_cd.laplacian_add hs_cd, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Smoothness of `p.eval` away from the origin $x \neq 0$. -/
theorem contDiffAt_eval {d K : ℕ} (p : RMNDirectParams K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n p.eval x := by
  have hnorm_cd : ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx
  have hsum : ContDiffAt ℝ n
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin K, p.coeffs k * ‖y‖ ^ p.exponents k) x := by
    refine contDiffAt_finset_sum Finset.univ fun k _ ↦ ?_
    exact contDiffAt_const.mul (hnorm_cd.rpow_const_of_ne (norm_ne_zero_iff.mpr hx))
  have hlog : ContDiffAt ℝ n
      (fun y : EuclideanSpace ℝ (Fin d) ↦ p.logCoeff * logPrimitive ‖y‖ p.logExp) x := by
    exact contDiffAt_const.mul
      ((contDiffAt_logPrimitive_left (norm_pos_iff.mpr hx)).comp x hnorm_cd)
  have hfun : (p.eval (d := d)) = fun y ↦
      ((∑ k : Fin K, p.coeffs k * ‖y‖ ^ p.exponents k) +
        p.logCoeff * logPrimitive ‖y‖ p.logExp) + p.bias :=
    funext (p.eval_def (d := d))
  rw [hfun]
  exact (hsum.add hlog).add contDiffAt_const

private lemma hasGradientAt_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf hg ⊢
  rw [map_add]
  exact hf.add hg

private lemma hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  simpa only [map_smul] using hf.const_mul c

private lemma hasGradientAt_add_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) (c : ℝ) :
    HasGradientAt (fun y ↦ f y + c) f' x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hf ⊢
  exact hf.add_const c

private lemma hasGradientAt_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : E) : HasGradientAt (fun _ : E ↦ (0 : ℝ)) 0 x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa using hasFDerivAt_const (0 : ℝ) x

private lemma hasGradientAt_finset_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ι : Type*} (s : Finset ι)
    {f : ι → E → ℝ} {f' : ι → E} {x : E} (hf : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasGradientAt_zero x
  | insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) =
        fun y ↦ f a y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha]
    exact hasGradientAt_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasGradientAt_norm_rpow_of_ne {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (q : ℝ) {x : E} (hx : x ≠ 0) :
    HasGradientAt (fun y : E ↦ ‖y‖ ^ q) ((q * ‖x‖ ^ (q - 2)) • x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert TauCeti.hasFDerivAt_norm_rpow_of_ne q hx using 1
  ext v
  simp [innerSL_apply_apply]

/-- Exact spatial gradient of `p.eval` at any nonzero point $x \neq 0$ (as a `HasGradientAt`
certificate), valid for all exponents including $\mu_{\log} = 0$. -/
theorem hasGradientAt_eval {d K : ℕ} (p : RMNDirectParams K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    HasGradientAt p.eval
      (((∑ k : Fin K, p.coeffs k * p.exponents k * ‖x‖ ^ (p.exponents k - 2)) +
        p.logCoeff * ‖x‖ ^ (p.logExp - 2)) • x) x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnorm_grad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (‖x‖⁻¹ • x) x := by
    have h1 := hasGradientAt_norm_rpow_of_ne (E := EuclideanSpace ℝ (Fin d)) 1 hx
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (1 : ℝ)) = fun y ↦ ‖y‖ := by
      ext y; simp
    have hval : ((1 : ℝ) * ‖x‖ ^ ((1 : ℝ) - 2)) • x = ‖x‖⁻¹ • x := by
      norm_num [Real.rpow_neg_one]
    rwa [hfun, hval] at h1
  have hsum : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin K, p.coeffs k * ‖y‖ ^ p.exponents k)
      (∑ k : Fin K, (p.coeffs k * p.exponents k * ‖x‖ ^ (p.exponents k - 2)) • x) x := by
    refine hasGradientAt_finset_sum Finset.univ fun k _ ↦ ?_
    convert hasGradientAt_const_mul (p.coeffs k)
      (hasGradientAt_norm_rpow_of_ne (p.exponents k) hx) using 1
    rw [smul_smul, mul_assoc]
  have hlog_comp : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ logPrimitive ‖y‖ p.logExp)
      (‖x‖ ^ (p.logExp - 2) • x) x := by
    have hcomp := (hasDerivAt_logPrimitive_left (μ := p.logExp) hxpos).comp_hasGradientAt
      hnorm_grad
    have hsmul : ‖x‖ ^ (p.logExp - 1) • (‖x‖⁻¹ • x) = ‖x‖ ^ (p.logExp - 2) • x := by
      rw [smul_smul, ← Real.rpow_neg_one, ← Real.rpow_add hxpos]
      congr 2
      ring
    rwa [hsmul] at hcomp
  have hlog : HasGradientAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ p.logCoeff * logPrimitive ‖y‖ p.logExp)
      ((p.logCoeff * ‖x‖ ^ (p.logExp - 2)) • x) x := by
    convert hasGradientAt_const_mul p.logCoeff hlog_comp using 1
    rw [smul_smul]
  have hfun : (p.eval (d := d)) = fun y ↦
      ((∑ k : Fin K, p.coeffs k * ‖y‖ ^ p.exponents k) +
        p.logCoeff * logPrimitive ‖y‖ p.logExp) + p.bias :=
    funext (p.eval_def (d := d))
  rw [hfun]
  convert hasGradientAt_add_const (hasGradientAt_add hsum hlog) p.bias using 1
  rw [← Finset.sum_smul, ← add_smul]

/-- **Closed-form gradient of RMN-Direct** at any nonzero point $x \neq 0$:
$$\nabla \phi_{\mathrm{RMN}}(x) = \left( \sum_{k=1}^K a_k \mu_k \|x\|^{\mu_k - 2} +
  c_0 \|x\|^{\mu_{\log} - 2} \right) x.$$ -/
theorem gradient_eval {d K : ℕ} (p : RMNDirectParams K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ∇ p.eval x =
      ((∑ k : Fin K, p.coeffs k * p.exponents k * ‖x‖ ^ (p.exponents k - 2)) +
        p.logCoeff * ‖x‖ ^ (p.logExp - 2)) • x :=
  (p.hasGradientAt_eval hx).gradient

/-- **Closed-form Laplacian of RMN-Direct** at any nonzero point $x \neq 0$, valid for all
exponents including $\mu_{\log} = 0$:
$$\Delta \phi_{\mathrm{RMN}}(x) = \sum_{k=1}^K a_k \mu_k (\mu_k + d - 2) \|x\|^{\mu_k - 2} +
  c_0 (\mu_{\log} + d - 2) \|x\|^{\mu_{\log} - 2}.$$ -/
theorem laplacian_eval {d K : ℕ} (p : RMNDirectParams K)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    Δ p.eval x =
      (∑ k : Fin K, p.coeffs k * p.exponents k * (p.exponents k + (d : ℝ) - 2) *
        ‖x‖ ^ (p.exponents k - 2)) +
      p.logCoeff * (p.logExp + (d : ℝ) - 2) * ‖x‖ ^ (p.logExp - 2) := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) := by
    rw [finrank_euclideanSpace_fin]
  have hnorm_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x :=
    contDiffAt_norm ℝ hx
  have hterm_cd : ∀ k : Fin K,
      ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ p.coeffs k * ‖y‖ ^ p.exponents k) x :=
    fun k ↦ contDiffAt_const.mul (hnorm_cd.rpow_const_of_ne (norm_ne_zero_iff.mpr hx))
  have hsum_cd : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin K, p.coeffs k * ‖y‖ ^ p.exponents k) x :=
    contDiffAt_finset_sum Finset.univ fun k _ ↦ hterm_cd k
  have hlog_raw_cd : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin d) ↦ logPrimitive ‖y‖ p.logExp) x :=
    (contDiffAt_logPrimitive_left hxpos).comp x hnorm_cd
  have hlog_cd : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin d) ↦ p.logCoeff * logPrimitive ‖y‖ p.logExp) x :=
    contDiffAt_const.mul hlog_raw_cd
  let f₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ ∑ k : Fin K, p.coeffs k * ‖y‖ ^ p.exponents k
  let f₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ p.logCoeff * logPrimitive ‖y‖ p.logExp
  let f₃ : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ p.bias
  have hbias_cd : ContDiffAt ℝ 2 f₃ x := contDiffAt_const
  have hf₁₂ : ContDiffAt ℝ 2 (f₁ + f₂) x := hsum_cd.add hlog_cd
  have hfun : (p.eval (d := d)) = (f₁ + f₂) + f₃ := funext (p.eval_def (d := d))
  rw [hfun, hf₁₂.laplacian_add hbias_cd, hsum_cd.laplacian_add hlog_cd,
    laplacian_finset_sum Finset.univ fun k _ ↦ hterm_cd k,
    congrFun (laplacian_const (E := EuclideanSpace ℝ (Fin d)) (c := p.bias)) x,
    Pi.zero_apply, add_zero]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsmul : (fun y : EuclideanSpace ℝ (Fin d) ↦ p.coeffs k * ‖y‖ ^ p.exponents k) =
        p.coeffs k • fun y ↦ ‖y‖ ^ p.exponents k := rfl
    rw [hsmul, laplacian_smul (p.coeffs k)
      (hnorm_cd.rpow_const_of_ne (norm_ne_zero_iff.mpr hx)),
      TauCeti.laplacian_norm_rpow_of_ne (p.exponents k) hx, hfinrank]
    simp only [smul_eq_mul]
    ring
  · have hsmul : (fun y : EuclideanSpace ℝ (Fin d) ↦ p.logCoeff * logPrimitive ‖y‖ p.logExp) =
        p.logCoeff • fun y ↦ logPrimitive ‖y‖ p.logExp := rfl
    rw [hsmul, laplacian_smul p.logCoeff hlog_raw_cd]
    have hrad := (contDiffAt_logPrimitive_left (μ := p.logExp) hxpos (n := 2)).laplacian_comp_norm
      (E := EuclideanSpace ℝ (Fin d)) hx
    rw [hrad, (hasDerivAt_deriv_logPrimitive_left hxpos).deriv, deriv_logPrimitive_left hxpos,
      hfinrank]
    simp only [smul_eq_mul]
    have hdiv : ‖x‖ ^ (p.logExp - 1) / ‖x‖ = ‖x‖ ^ (p.logExp - 2) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hxpos]
      congr 1
      ring
    rw [mul_div_assoc, hdiv]
    ring

private lemma exists_finset_superset_Ioc_card_eq {μ_min μ_max : ℝ} {S₀ : Finset ℝ}
    (hne : S₀.Nonempty) (hmem : ∀ x ∈ S₀, μ_min < x ∧ x ≤ μ_max)
    {K : ℕ} (hcard : S₀.card ≤ K) :
    ∃ S : Finset ℝ, S₀ ⊆ S ∧ (∀ x ∈ S, μ_min < x ∧ x ≤ μ_max) ∧ S.card = K := by
  classical
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hcard
  subst hn
  induction n with
  | zero => exact ⟨S₀, Finset.Subset.refl _, hmem, by omega⟩
  | succ n ih =>
    obtain ⟨S₁, hsub₁, hmem₁, hcard₁⟩ := ih (Nat.le_add_right S₀.card n)
    have hne₁ : S₁.Nonempty := hne.mono hsub₁
    let m₁ : ℝ := S₁.min' hne₁
    have hm₁_mem : m₁ ∈ S₁ := Finset.min'_mem S₁ hne₁
    have hm₁_gt : μ_min < m₁ := (hmem₁ m₁ hm₁_mem).1
    have hm₁_le : m₁ ≤ μ_max := (hmem₁ m₁ hm₁_mem).2
    let y : ℝ := (μ_min + m₁) / 2
    have hy_gt : μ_min < y := show μ_min < (μ_min + m₁) / 2 by linarith
    have hy_lt : y < m₁ := show (μ_min + m₁) / 2 < m₁ by linarith
    have hy_notMem : y ∉ S₁ := fun hy ↦ not_le.mpr hy_lt (Finset.min'_le S₁ y hy)
    refine ⟨insert y S₁, hsub₁.trans (Finset.subset_insert y S₁), ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx₁
      · exact ⟨hy_gt, hy_lt.le.trans hm₁_le⟩
      · exact hmem₁ x hx₁
    · rw [Finset.card_insert_of_notMem hy_notMem, hcard₁]
      omega

/-- **Exact multi-power representability**: any finite superposition
$\sum_{j=1}^J c_j \|x\|^{\alpha_j}$ with distinct exponents $\alpha_j \in (\mu_{\min}, \mu_{\max}]$
is represented identically on $\mathbb{R}^d$ by an RMN-Direct network with $K \ge J + 1$
(or any $K$ when $J = 0$) and strictly ordered cumulative-gap exponents in
$(\mu_{\min}, \mu_{\max}]$. -/
theorem exists_exact_multi_power {d J K : ℕ} {μ_min μ_max ε : ℝ}
    (hε : 0 < ε) (hμ : μ_min < μ_max) (hJK : J = 0 ∨ J + 1 ≤ K)
    {α : Fin J → ℝ} (hα_inj : Function.Injective α)
    (hα_mem : ∀ j, μ_min < α j ∧ α j ≤ μ_max) (c : Fin J → ℝ) :
    ∃ (p : RMNDirectParams K) (s : Fin K → ℝ),
      p.exponents = cumGapExponents K μ_min μ_max ε s ∧
      StrictMono p.exponents ∧
      (∀ k, μ_min < p.exponents k ∧ p.exponents k ≤ μ_max) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), p.eval x = ∑ j : Fin J, c j * ‖x‖ ^ α j := by
  classical
  rcases hJK with rfl | hJK
  · let s : Fin K → ℝ := fun _ ↦ 0
    refine ⟨⟨fun _ ↦ 0, cumGapExponents K μ_min μ_max ε s, 0, 0, 0⟩, s, rfl,
      strictMono_cumGapExponents hε hμ s, cumGapExponents_mem_Ioc hε hμ s, fun x ↦ ?_⟩
    simp [eval_def]
  · obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
    let S₀ : Finset ℝ := insert μ_max (Finset.univ.image α)
    have hS₀_ne : S₀.Nonempty := ⟨μ_max, Finset.mem_insert_self _ _⟩
    have hS₀_mem : ∀ x ∈ S₀, μ_min < x ∧ x ≤ μ_max := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_img
      · exact ⟨hμ, le_rfl⟩
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx_img
        exact hα_mem j
    have hS₀_card : S₀.card ≤ m + 1 := by
      have himg : (Finset.univ.image α).card = J := by
        rw [Finset.card_image_of_injective _ hα_inj, Finset.card_fin]
      exact (Finset.card_insert_le _ _).trans (by omega)
    obtain ⟨S, hS_sub, hS_mem, hS_card⟩ :=
      exists_finset_superset_Ioc_card_eq hS₀_ne hS₀_mem hS₀_card
    have hS_ne : S.Nonempty := hS₀_ne.mono hS_sub
    let μ : Fin (m + 1) → ℝ := S.orderEmbOfFin hS_card
    have hμ_mono : StrictMono μ := (S.orderEmbOfFin hS_card).strictMono
    have hμ_mem : ∀ k, μ_min < μ k ∧ μ k ≤ μ_max := fun k ↦
      hS_mem _ (S.orderEmbOfFin_mem hS_card k)
    have hμ_last : μ (Fin.last m) = μ_max := by
      have hlast_eq : Fin.last m = ⟨(m + 1) - 1, Nat.sub_lt (Nat.succ_pos m) Nat.zero_lt_one⟩ :=
        rfl
      rw [show μ (Fin.last m) = S.orderEmbOfFin hS_card (Fin.last m) from rfl, hlast_eq,
        Finset.orderEmbOfFin_last hS_card (Nat.succ_pos m)]
      refine le_antisymm (hS_mem _ (S.max'_mem hS_ne)).2 ?_
      exact Finset.le_max' S μ_max (hS_sub (Finset.mem_insert_self _ _))
    obtain ⟨s, hs⟩ := exists_cumGapExponents_eq hε hμ_mono (hμ_mem 0).1 hμ_last
    let b : Fin (m + 1) → ℝ := fun k ↦ ∑ j : Fin J, if α j = μ k then c j else 0
    refine ⟨⟨b, μ, 0, 0, 0⟩, s, hs.symm, hμ_mono, hμ_mem, fun x ↦ ?_⟩
    simp only [eval_def, zero_mul, add_zero]
    have huniq_k : ∀ j : Fin J, ∃ k₀ : Fin (m + 1), μ k₀ = α j := fun j ↦ by
      have hj_mem : α j ∈ Set.range (S.orderEmbOfFin hS_card) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (hS_sub (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem α (Finset.mem_univ j))))
      exact hj_mem
    have hswap : (∑ k : Fin (m + 1), b k * ‖x‖ ^ μ k) =
        ∑ j : Fin J, ∑ k : Fin (m + 1), if α j = μ k then c j * ‖x‖ ^ μ k else 0 := by
      simp_rw [b, Finset.sum_mul, ite_mul, zero_mul]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    obtain ⟨k₀, hk₀⟩ := huniq_k j
    rw [Finset.sum_eq_single k₀]
    · simp [hk₀]
    · intro k _ hk_ne
      rw [ite_eq_right]
      intro heq
      exact hk_ne (hμ_mono.injective (heq.symm.trans hk₀.symm))
    · intro habs
      exact (habs (Finset.mem_univ k₀)).elim

/-- **Exact single-power representability**: for $\alpha \in (\mu_{\min}, \mu_{\max}]$ and
$c \in \mathbb{R}$, RMN-Direct represents $x \mapsto c \|x\|^\alpha$ identically on $\mathbb{R}^d$
with $K = 2$ and strictly ordered cumulative-gap exponents in $(\mu_{\min}, \mu_{\max}]$. -/
theorem exists_exact_single_power {d : ℕ} {μ_min μ_max ε α : ℝ}
    (hε : 0 < ε) (hmin : μ_min < α) (hmax : α ≤ μ_max) (c : ℝ) :
    ∃ (p : RMNDirectParams 2) (s : Fin 2 → ℝ),
      p.exponents = cumGapExponents 2 μ_min μ_max ε s ∧
      StrictMono p.exponents ∧
      (∀ k, μ_min < p.exponents k ∧ p.exponents k ≤ μ_max) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), p.eval x = c * ‖x‖ ^ α := by
  obtain ⟨p, s, hs, hmono, hmem, heval⟩ :=
    exists_exact_multi_power (d := d) (J := 1) (K := 2) hε (lt_of_lt_of_le hmin hmax)
      (Or.inr le_rfl) (α := fun _ : Fin 1 ↦ α) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun _ ↦ ⟨hmin, hmax⟩) (fun _ : Fin 1 ↦ c)
  refine ⟨p, s, hs, hmono, hmem, fun x ↦ ?_⟩
  simpa using heval x

/-- **Exact logarithmic representability**: for $K \ge 1$ and $\mu_{\min} < \mu_{\max}$, RMN-Direct
represents $x \mapsto \log \|x\|$ identically on $\mathbb{R}^d \setminus \{0\}$ with strictly
ordered exponents in $(\mu_{\min}, \mu_{\max}]$ attaining $\mu_{\max}$. -/
theorem exists_exact_log_norm {d K : ℕ} {μ_min μ_max : ℝ}
    (hK : 1 ≤ K) (hμ : μ_min < μ_max) :
    ∃ p : RMNDirectParams K,
      StrictMono p.exponents ∧
      (∀ k, μ_min < p.exponents k ∧ p.exponents k ≤ μ_max) ∧
      (∃ k : Fin K, p.exponents k = μ_max) ∧
      ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → p.eval x = Real.log ‖x‖ := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  let s : Fin (m + 1) → ℝ := fun _ ↦ 0
  refine ⟨⟨fun _ ↦ 0, cumGapExponents (m + 1) μ_min μ_max 1 s, 1, 0, 0⟩,
    strictMono_cumGapExponents zero_lt_one hμ s,
    cumGapExponents_mem_Ioc zero_lt_one hμ s,
    ⟨Fin.last m, cumGapExponents_last zero_lt_one s⟩, fun x _ ↦ ?_⟩
  simp [eval_def]

/-- Default benchmark parameter configuration ($K = 12$, $[\mu_{\min}, \mu_{\max}] = [-2, 4]$,
$\varepsilon = 1/100$) for the 2D planar logarithmic Green's function $-\frac{1}{2\pi}\log\|x\|$,
confirming non-vacuity and exact harmonicity on $\mathbb{R}^2 \setminus \{0\}$. -/
def planarGreenBenchmarkParams : RMNDirectParams 12 where
  coeffs := fun _ ↦ 0
  exponents := cumGapExponents 12 (-2) 4 (1 / 100) (fun _ ↦ 0)
  logCoeff := -(2 * Real.pi)⁻¹
  logExp := 0
  bias := 0

/-- Verification of the default 2D logarithmic Green's function RMN-Direct instance:
27 parameters, ordered exponents in $(-2, 4]$, exact evaluation $-\frac{1}{2\pi}\log\|x\|$,
and vanishing Laplacian $\Delta \phi_{\mathrm{RMN}}(x) = 0$ for all $x \neq 0$ in $\mathbb{R}^2$. -/
theorem planarGreenBenchmarkParams_spec :
    RMNDirectParams.paramCount 12 = 27 ∧
    StrictMono planarGreenBenchmarkParams.exponents ∧
    (∀ k, (-2 : ℝ) < planarGreenBenchmarkParams.exponents k ∧
      planarGreenBenchmarkParams.exponents k ≤ 4) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      planarGreenBenchmarkParams.eval x = -(2 * Real.pi)⁻¹ * Real.log ‖x‖) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → Δ planarGreenBenchmarkParams.eval x = 0) := by
  refine ⟨rfl,
    strictMono_cumGapExponents (by norm_num) (by norm_num) _,
    cumGapExponents_mem_Ioc (by norm_num) (by norm_num) _,
    fun x ↦ by simp [planarGreenBenchmarkParams, eval_def],
    fun x hx ↦ ?_⟩
  rw [planarGreenBenchmarkParams.laplacian_eval hx]
  simp [planarGreenBenchmarkParams]

end RMNDirectParams

end RMNDirect

end Papers.arxiv_2602_08419

end
