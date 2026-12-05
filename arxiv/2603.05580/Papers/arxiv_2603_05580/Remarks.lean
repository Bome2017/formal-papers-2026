module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Irene Sabadini, and
Daniele C. Struppa, "On the approximation of Weierstrass function via superoscillations",
arXiv:2603.05580 (v1), https://arxiv.org/abs/2603.05580.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_05580.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Real Weierstrass Function, Logarithmic Phase Derivative, and Lagrange Superoscillations

Introductory real/complex bridges and Section 5 Concluding Remarks (`Lagrange-type
superoscillations`) for Colombo, Sabadini, and Struppa (arXiv:2603.05580v1), *On the
approximation of Weierstrass function via superoscillations*.

## Main declarations

- `weierstrassCosTerm`, `weierstrassCos`, `summable_weierstrassCosTerm`,
  `continuous_weierstrassCos`, `re_weierstrassFn_eq`:
  the real cosine Weierstrass series $f(x) = \sum_{m=0}^\infty a^m \cos(b^m \pi x)$ and its
  identification with $\mathrm{Re}\, W(x)$ for $0 \le a < 1$.
- `superoscillatingSeq_ne_zero`, `hasDerivAt_superoscillatingSeq`,
  `im_deriv_div_superoscillatingSeq_eq_localWaveNumber`, `localWaveNumber_mul_pi`:
  nonvanishing of $F_n(x; \alpha)$ for $\alpha \ne 0$, the global logarithmic derivative identity
  $\mathrm{Im}(F_n'(x; \alpha) / F_n(x; \alpha)) = k_{\mathrm{loc}}(x)$, and the periodic peaks
  $k_{\mathrm{loc}}(n k \pi) = \alpha$ motivating restriction to the principal branch
  $|x| < n \pi / 2$.
- `lagrangeSuperoscillatingCoeff`, `lagrangeSuperoscillatingSeq`,
  `lagrangeSuperWeierstrassApprox`, `continuous_lagrangeSuperoscillatingSeq`,
  `continuous_lagrangeSuperWeierstrassApprox`, `sum_lagrangeSuperoscillatingCoeff_eq_one`,
  `lagrangeSuperoscillatingSeq_zero_x`, `lagrangeSuperWeierstrassApprox_zero_x`:
  Lagrange-type superoscillating sequence $T_n(x; \alpha)$, its Weierstrass approximant,
  continuity, partition-of-unity property, and exact normalization at $x = 0$.

## Source correspondence

- Section 1 (Eq. (8)): `weierstrassCosTerm`,
  `weierstrassCos`, `summable_weierstrassCosTerm`, `continuous_weierstrassCos`,
  `re_weierstrassFn_eq`.
- Section 1 (Eq. (4) and superoscillation region remark): `superoscillatingSeq_ne_zero`,
  `hasDerivAt_superoscillatingSeq`, `im_deriv_div_superoscillatingSeq_eq_localWaveNumber`,
  `localWaveNumber_mul_pi`.
- Section 5: `lagrangeSuperoscillatingCoeff`,
  `lagrangeSuperoscillatingSeq`, `lagrangeSuperWeierstrassApprox`,
  `continuous_lagrangeSuperoscillatingSeq`, `continuous_lagrangeSuperWeierstrassApprox`,
  `sum_lagrangeSuperoscillatingCoeff_eq_one`, `lagrangeSuperoscillatingSeq_zero_x`,
  `lagrangeSuperWeierstrassApprox_zero_x`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_05580

open Complex Finset

/-! ### 1. Real cosine Weierstrass series -/

/-- $m$-th real cosine term $a^m \cos(b^m \pi x)$ of the classical Weierstrass series. -/
noncomputable def weierstrassCosTerm (a b x : ℝ) (m : ℕ) : ℝ :=
  a ^ m * Real.cos (weierstrassFreq b m * x)

lemma weierstrassCosTerm_def (a b x : ℝ) (m : ℕ) :
    weierstrassCosTerm a b x m = a ^ m * Real.cos (weierstrassFreq b m * x) :=
  rfl

/-- Classical real Weierstrass cosine function $f(x) = \sum_{m=0}^{\infty} a^m \cos(b^m \pi x)$. -/
noncomputable def weierstrassCos (a b x : ℝ) : ℝ :=
  ∑' m : ℕ, weierstrassCosTerm a b x m

lemma weierstrassCos_def (a b x : ℝ) :
    weierstrassCos a b x = ∑' m : ℕ, weierstrassCosTerm a b x m :=
  rfl

private lemma abs_weierstrassCosTerm_le {a : ℝ} (ha0 : 0 ≤ a) (b x : ℝ) (m : ℕ) :
    |weierstrassCosTerm a b x m| ≤ a ^ m := by
  rw [weierstrassCosTerm_def, abs_mul, abs_of_nonneg (pow_nonneg ha0 m)]
  exact mul_le_of_le_one_right (pow_nonneg ha0 m) (Real.abs_cos_le_one _)

/-- Summability of the real Weierstrass cosine series for $0 \le a < 1$. -/
theorem summable_weierstrassCosTerm {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (b x : ℝ) :
    Summable (weierstrassCosTerm a b x) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one ha0 ha1) ?_
  intro m
  simpa only [Real.norm_eq_abs] using abs_weierstrassCosTerm_le ha0 b x m

/-- Continuity of the real Weierstrass cosine function $f(x)$ on $\mathbb{R}$ for $0 \le a < 1$. -/
theorem continuous_weierstrassCos {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (b : ℝ) :
    Continuous (weierstrassCos a b) := by
  unfold weierstrassCos
  refine continuous_tsum (fun m ↦ ?_) (summable_geometric_of_lt_one ha0 ha1) (fun m x ↦ ?_)
  · unfold weierstrassCosTerm
    fun_prop
  · simpa only [Real.norm_eq_abs] using abs_weierstrassCosTerm_le ha0 b x m

/-- For $0 \le a < 1$, the real part of the complex Weierstrass function $W(x)$ coincides with
the classical real cosine Weierstrass series $f(x)$. -/
theorem re_weierstrassFn_eq {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (b x : ℝ) :
    (weierstrassFn a b x).re = weierstrassCos a b x := by
  rw [weierstrassFn_def, weierstrassCos_def]
  rw [re_tsum (summable_weierstrassTerm ha0 ha1 b x)]
  refine tsum_congr fun m ↦ ?_
  rw [weierstrassTerm_def, weierstrassCosTerm_def]
  have hmul : I * (weierstrassFreq b m : ℂ) * (x : ℂ) =
      ((weierstrassFreq b m * x : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [hmul, ← ofReal_pow, re_ofReal_mul, exp_ofReal_mul_I_re]

/-! ### 2. Global logarithmic derivative and periodicity of the local wave number -/

private lemma cos_sq_add_sq_mul_sin_sq_pos {α : ℝ} (hα : α ≠ 0) (u : ℝ) :
    0 < Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2 := by
  have hsq : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hsum := Real.cos_sq_add_sin_sq u
  rcases eq_or_ne (Real.sin u) 0 with hsin | hsin
  · rw [hsin] at hsum ⊢
    nlinarith
  · have hsin_sq : 0 < Real.sin u ^ 2 := sq_pos_of_ne_zero hsin
    nlinarith [sq_nonneg (Real.cos u)]

/-- For $\alpha \ne 0$, the prototypical superoscillating sequence $F_n(x; \alpha)$ is everywhere
nonzero on $\mathbb{R}$. -/
theorem superoscillatingSeq_ne_zero {α : ℝ} (hα : α ≠ 0) (n : ℕ) (x : ℝ) :
    superoscillatingSeq n x α ≠ 0 := by
  rw [superoscillatingSeq_def]
  refine pow_ne_zero n ?_
  intro hzero
  have hre : ((Real.cos (x / n) : ℂ) + I * (α : ℂ) * (Real.sin (x / n) : ℂ)).re = 0 := by
    rw [hzero, zero_re]
  have him : ((Real.cos (x / n) : ℂ) + I * (α : ℂ) * (Real.sin (x / n) : ℂ)).im = 0 := by
    rw [hzero, zero_im]
  simp only [add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
    add_zero, add_im, mul_im, one_mul, zero_add] at hre him
  have hsin : Real.sin (x / n) = 0 := (mul_eq_zero.mp him).resolve_left hα
  have hpos := cos_sq_add_sq_mul_sin_sq_pos hα (x / n)
  rw [hre, hsin] at hpos
  norm_num at hpos

/-- Explicit real derivative of $t \mapsto F_n(t; \alpha)$ at $x \in \mathbb{R}$ for $n > 0$. -/
theorem hasDerivAt_superoscillatingSeq {n : ℕ} (hn : 0 < n) (x α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ superoscillatingSeq n t α)
      ((((Real.cos (x / n) : ℂ) + I * (α : ℂ) * (Real.sin (x / n) : ℂ)) ^ (n - 1)) *
        (-(Real.sin (x / n) : ℂ) + I * (α : ℂ) * (Real.cos (x / n) : ℂ)))
      x := by
  have hfun :
      (fun t : ℝ ↦ superoscillatingSeq n t α) =
        fun t : ℝ ↦
          ((Real.cos (t / n) : ℂ) + I * (α : ℂ) * (Real.sin (t / n) : ℂ)) ^ n :=
    funext fun t ↦ superoscillatingSeq_def n t α
  rw [hfun]
  have hdiv : HasDerivAt (fun t : ℝ ↦ t / (n : ℝ)) (1 / (n : ℝ)) x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const ((n : ℝ)⁻¹)
  have hcos :
      HasDerivAt (fun t : ℝ ↦ (Real.cos (t / (n : ℝ)) : ℂ))
        (((-Real.sin (x / (n : ℝ)) * (1 / (n : ℝ)) : ℝ) : ℂ)) x := by
    simpa [Function.comp_def] using ((Real.hasDerivAt_cos (x / n)).comp x hdiv).ofReal_comp
  have hsin :
      HasDerivAt (fun t : ℝ ↦ (Real.sin (t / (n : ℝ)) : ℂ))
        (((Real.cos (x / (n : ℝ)) * (1 / (n : ℝ)) : ℝ) : ℂ)) x := by
    simpa [Function.comp_def] using ((Real.hasDerivAt_sin (x / n)).comp x hdiv).ofReal_comp
  have hbase :
      HasDerivAt (fun t : ℝ ↦ (Real.cos (t / n) : ℂ) + I * (α : ℂ) * (Real.sin (t / n) : ℂ))
        (((-Real.sin (x / n) * (1 / (n : ℝ)) : ℝ) : ℂ) +
          I * (α : ℂ) * ((Real.cos (x / n) * (1 / (n : ℝ)) : ℝ) : ℂ)) x :=
    hcos.add (hsin.const_mul (I * (α : ℂ)))
  have hpow := hbase.pow n
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  convert hpow using 1
  push_cast
  field_simp [hn_ne]

/-- Global logarithmic phase derivative identity: for $n > 0$, $\alpha \ne 0$, and every
$x \in \mathbb{R}$, the imaginary part of $F_n'(x; \alpha) / F_n(x; \alpha)$ equals Berry's local
wave number $k_{\mathrm{loc}}(x)$. -/
theorem im_deriv_div_superoscillatingSeq_eq_localWaveNumber {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : α ≠ 0) (x : ℝ) :
    ((deriv (fun t : ℝ ↦ superoscillatingSeq n t α) x) / superoscillatingSeq n x α).im =
      localWaveNumber n α x := by
  set u : ℝ := x / n
  set g : ℂ := (Real.cos u : ℂ) + I * (α : ℂ) * (Real.sin u : ℂ)
  set g' : ℂ := -(Real.sin u : ℂ) + I * (α : ℂ) * (Real.cos u : ℂ)
  have hd : HasDerivAt (fun t : ℝ ↦ superoscillatingSeq n t α) (g ^ (n - 1) * g') x :=
    hasDerivAt_superoscillatingSeq hn x α
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hpow0 : superoscillatingSeq n x α = 0 := by
      rw [superoscillatingSeq_def]
      change g ^ n = 0
      rw [hg0, zero_pow hn.ne']
    exact superoscillatingSeq_ne_zero hα n x hpow0
  have hratio : deriv (fun t : ℝ ↦ superoscillatingSeq n t α) x / superoscillatingSeq n x α =
      g' / g := by
    rw [hd.deriv, superoscillatingSeq_def]
    change (g ^ (n - 1) * g') / g ^ n = g' / g
    have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs =>
      rhs
      rw [hn1, pow_succ]
    field_simp [hg_ne, pow_ne_zero (n - 1) hg_ne]
  rw [hratio, div_im, localWaveNumber_def]
  have hg_re : g.re = Real.cos u := by
    dsimp [g]
    simp
  have hg_im : g.im = α * Real.sin u := by
    dsimp [g]
    simp only [ofReal_im, mul_im, I_re, I_im, ofReal_re, one_mul, mul_zero, zero_add]
  have hg'_re : g'.re = -Real.sin u := by
    dsimp [g']
    simp
  have hg'_im : g'.im = α * Real.cos u := by
    dsimp [g']
    simp only [ofReal_im, neg_zero, mul_im, I_re, I_im, ofReal_re, one_mul, mul_zero, zero_add]
  have hnormSq : normSq g = Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2 := by
    rw [normSq_apply, hg_re, hg_im]
    ring
  rw [hg_re, hg_im, hg'_re, hg'_im, hnormSq]
  have hsc : Real.cos u ^ 2 + Real.sin u ^ 2 = 1 := Real.cos_sq_add_sin_sq u
  have hpos : 0 < Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2 :=
    cos_sq_add_sq_mul_sin_sq_pos hα u
  change
    (α * Real.cos u) * Real.cos u / (Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2) -
        (-Real.sin u) * (α * Real.sin u) / (Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2) =
      α / (Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2)
  rw [← sub_div, div_eq_div_iff hpos.ne' hpos.ne']
  calc
    (α * Real.cos u * Real.cos u - -Real.sin u * (α * Real.sin u)) *
          (Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2) =
        α * (Real.cos u ^ 2 + Real.sin u ^ 2) * (Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2) := by
          ring
    _ = α * (Real.cos u ^ 2 + α ^ 2 * Real.sin u ^ 2) := by rw [hsc, mul_one]

/-- Periodicity of the local wave number at integer multiples of $n \pi$: for $n > 0$ and
$k \in \mathbb{Z}$, $k_{\mathrm{loc}}(n k \pi) = \alpha$ (exceeding $1$ when $\alpha > 1$, which
motivates restricting `one_lt_localWaveNumber_iff` to the principal branch $|x| < n \pi / 2$). -/
theorem localWaveNumber_mul_pi {n : ℕ} (hn : 0 < n) (α : ℝ) (k : ℤ) :
    localWaveNumber n α ((n : ℝ) * (k : ℝ) * Real.pi) = α := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [localWaveNumber_def]
  have harg : (n : ℝ) * (k : ℝ) * Real.pi / (n : ℝ) = (k : ℝ) * Real.pi := by
    field_simp [hn_ne]
  rw [harg, Real.sin_int_mul_pi]
  have hcos_sq : Real.cos ((k : ℝ) * Real.pi) ^ 2 = 1 := by
    have hsc := Real.cos_sq_add_sin_sq ((k : ℝ) * Real.pi)
    rw [Real.sin_int_mul_pi] at hsc
    linarith
  rw [show Real.cos ((k : ℝ) * Real.pi) ^ 2 + α ^ 2 * (0 : ℝ) ^ 2 = 1 by
    rw [hcos_sq]; ring, div_one]

/-! ### 3. Lagrange-type superoscillations (Section 5) -/

/-- Lagrange-type superoscillating Fourier coefficient
$\prod_{k=0, k \neq j}^{n} \frac{h_k - \alpha}{h_k - h_j}$ for nodes
$h : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def lagrangeSuperoscillatingCoeff (h : ℕ → ℝ) (n j : ℕ) (α : ℝ) : ℂ :=
  ∏ k ∈ (Finset.range (n + 1)).erase j, (((h k : ℂ) - (α : ℂ)) / ((h k : ℂ) - (h j : ℂ)))

lemma lagrangeSuperoscillatingCoeff_def (h : ℕ → ℝ) (n j : ℕ) (α : ℝ) :
    lagrangeSuperoscillatingCoeff h n j α =
      ∏ k ∈ (Finset.range (n + 1)).erase j, (((h k : ℂ) - (α : ℂ)) / ((h k : ℂ) - (h j : ℂ))) :=
  rfl

/-- Lagrange-type superoscillating sequence
$T_n(x; \alpha) = \sum_{j=0}^{n} \left[\prod_{k=0, k \neq j}^{n}
\frac{h_k - \alpha}{h_k - h_j}\right] e^{i h_j x}$ from Section 5. -/
noncomputable def lagrangeSuperoscillatingSeq (h : ℕ → ℝ) (n : ℕ) (x α : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    lagrangeSuperoscillatingCoeff h n j α * exp (I * (h j : ℂ) * (x : ℂ))

lemma lagrangeSuperoscillatingSeq_def (h : ℕ → ℝ) (n : ℕ) (x α : ℝ) :
    lagrangeSuperoscillatingSeq h n x α =
      ∑ j ∈ Finset.range (n + 1),
        lagrangeSuperoscillatingCoeff h n j α * exp (I * (h j : ℂ) * (x : ℂ)) :=
  rfl

/-- Lagrange-type superoscillating approximant to the truncated Weierstrass function
$\mathcal{W}_{N,n}(x) = \sum_{m=0}^N a^m T_n(x; b^m \pi)$ from Section 5. -/
noncomputable def lagrangeSuperWeierstrassApprox (a b : ℝ) (h : ℕ → ℝ) (N n : ℕ) (x : ℝ) : ℂ :=
  ∑ m ∈ Finset.range (N + 1),
    (a : ℂ) ^ m * lagrangeSuperoscillatingSeq h n x (weierstrassFreq b m)

lemma lagrangeSuperWeierstrassApprox_def (a b : ℝ) (h : ℕ → ℝ) (N n : ℕ) (x : ℝ) :
    lagrangeSuperWeierstrassApprox a b h N n x =
      ∑ m ∈ Finset.range (N + 1),
        (a : ℂ) ^ m * lagrangeSuperoscillatingSeq h n x (weierstrassFreq b m) :=
  rfl

/-- Continuity of $x \mapsto T_n(x; \alpha)$ on $\mathbb{R}$. -/
theorem continuous_lagrangeSuperoscillatingSeq (h : ℕ → ℝ) (n : ℕ) (α : ℝ) :
    Continuous (fun x : ℝ ↦ lagrangeSuperoscillatingSeq h n x α) := by
  unfold lagrangeSuperoscillatingSeq
  fun_prop

/-- Continuity of the Lagrange-type superoscillating Weierstrass approximant on $\mathbb{R}$. -/
theorem continuous_lagrangeSuperWeierstrassApprox (a b : ℝ) (h : ℕ → ℝ) (N n : ℕ) :
    Continuous (lagrangeSuperWeierstrassApprox a b h N n) := by
  unfold lagrangeSuperWeierstrassApprox lagrangeSuperoscillatingSeq
  fun_prop

/-- Partition-of-unity identity for Lagrange superoscillating coefficients: whenever the nodes
$h_0, \dots, h_n$ are distinct on `Finset.range (n + 1)`, the coefficients sum to $1$. -/
theorem sum_lagrangeSuperoscillatingCoeff_eq_one {h : ℕ → ℝ} {n : ℕ}
    (hinj : Set.InjOn h (Finset.range (n + 1))) (α : ℝ) :
    ∑ j ∈ Finset.range (n + 1), lagrangeSuperoscillatingCoeff h n j α = 1 := by
  let v : ℕ → ℂ := fun j ↦ (h j : ℂ)
  have hv_inj : Set.InjOn v (Finset.range (n + 1)) := by
    intro i hi j hj hij
    exact hinj hi hj (ofReal_inj.mp hij)
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have hsum :
      (∑ j ∈ Finset.range (n + 1), Lagrange.basis (Finset.range (n + 1)) v j).eval (α : ℂ) = 1 := by
    rw [Lagrange.sum_basis hv_inj hne, Polynomial.eval_one]
  rw [Polynomial.eval_finsetSum] at hsum
  refine Eq.trans ?_ hsum
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Lagrange.basis, Polynomial.eval_prod, lagrangeSuperoscillatingCoeff_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  simp only [v, div_eq_inv_mul]
  rw [← neg_sub (h k : ℂ) (h j : ℂ), inv_neg, ← neg_sub (h k : ℂ) (α : ℂ)]
  ring

/-- Normalization of $T_n(x; \alpha)$ at $x = 0$ when the nodes $h_0, \dots, h_n$ are distinct. -/
lemma lagrangeSuperoscillatingSeq_zero_x {h : ℕ → ℝ} {n : ℕ}
    (hinj : Set.InjOn h (Finset.range (n + 1))) (α : ℝ) :
    lagrangeSuperoscillatingSeq h n 0 α = 1 := by
  simp [lagrangeSuperoscillatingSeq_def, sum_lagrangeSuperoscillatingCoeff_eq_one hinj]

/-- Normalization of the Lagrange-type Weierstrass approximant at $x = 0$ for distinct nodes. -/
theorem lagrangeSuperWeierstrassApprox_zero_x (a b : ℝ) {h : ℕ → ℝ} (N : ℕ) {n : ℕ}
    (hinj : Set.InjOn h (Finset.range (n + 1))) :
    lagrangeSuperWeierstrassApprox a b h N n 0 = ∑ m ∈ Finset.range (N + 1), (a : ℂ) ^ m := by
  simp [lagrangeSuperWeierstrassApprox_def, lagrangeSuperoscillatingSeq_zero_x hinj]

end Papers.arxiv_2603_05580
