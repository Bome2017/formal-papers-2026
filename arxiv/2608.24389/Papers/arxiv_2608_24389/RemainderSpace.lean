module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, Antoni
   Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1,
   https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krzysztof Bogdan, Bartłomiej Dyda, and Antoni
Szczukiewicz, "Critical fractional Hardy inequalities", arXiv:2608.24389v1 (2026),
https://arxiv.org/abs/2608.24389v1. Original paper copyright (c) 2026 Krzysztof Bogdan, Bartłomiej
Dyda, and Antoni Szczukiewicz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2608.24389/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2608_24389.Preliminaries

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Remainder Kernel, Tent Cutoffs, and the Hilbert Space `ℍ_{α, p}`

Formalization of the Section 4.2 remainder kernel $N_{\alpha, p}$, quadratic remainder form
$\mathcal{R}_{\alpha, p}$, tent cutoff sequence $v_n$, uniform boundedness of
$\mathcal{R}_{\alpha, p}(v_n)$ (Lemma `lemma: ograniczonosc`), and Hilbert space structure of
$\mathbb{H}_{\alpha, p}$ (Lemma `lemma: Hilbert`) from Bogdan, Dyda, and Szczukiewicz
(*Critical fractional Hardy inequalities*, `arXiv:2608.24389`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2608.24389»`:

- **Remainder kernel and form**: `remainderKernel` ($N_{\alpha, p}$) and `remainderForm`
  ($\mathcal{R}_{\alpha, p}$), with measurability, conjugate-exponent swap symmetry, homogeneity,
  and scale invariance `remainderForm_comp_mul`.
- **Tent cutoffs**: `tentCutoff` ($v_n$), boundedness in `[0, 1]`, compact support in `(0, ∞)`
  (`isCompactlySupportedContinuousOn_tentCutoff`), pointwise convergence to `1` on `(0, ∞)`, and
  local Lipschitz bounds with constants `n` and `1 / n`.
- **Boundedness of $\mathcal{R}_{\alpha, p}(v_n)$**: `exists_remainderForm_tentCutoff_le` and
  `remainderForm_tentCutoff_lt_top` via the eight-region decomposition
  $I_1 + I_2 + I_3 + I_3' + I_4 + I_4' + I_5 + I_5'$.
- **Hilbert space $\mathbb{H}_{\alpha, p}$**: `refMeasure` ($\mu$), `remainderMeasure` ($\eta$),
  `ambientProductSpace`, `remainderHilbertSubmodule`, `RemainderHilbertSpace`,
  `isClosed_remainderHilbertSubmodule`, `completeSpace_remainderHilbertSpace`, and constructors and
  norm/inner-product bridges (`mkRemainderHilbert`, `constOneHilbert`, `tentCutoffHilbert`,
  `norm_tentCutoffHilbert_bdd`, `tendsto_fst_tentCutoffHilbert`, `remainderForm_eq_norm_snd_sq`,
  `remainderForm_le_norm_sub_constOneHilbert_sq`, `fst_sum_smul_ae`).

## Source correspondence

- `cHi-3-arXiv.tex` (`arXiv:2608.24389`):
  - Section 4.2 (lines 1017–1034): `remainderKernel`, `remainderForm`, `tentCutoff`.
  - Lemma `\label{lemma: ograniczonosc}` (lines 1084–1123): `exists_remainderForm_tentCutoff_le`,
    `remainderForm_tentCutoff_lt_top`.
  - Lemma `\label{lemma: Hilbert}` (lines 1125–1151): `refMeasure`, `remainderMeasure`,
    `remainderHilbertSubmodule`, `RemainderHilbertSpace`, `isClosed_remainderHilbertSubmodule`,
    `completeSpace_remainderHilbertSpace`.
-/

public section

namespace Papers.arxiv_2608_24389

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Remainder kernel and remainder form -/

private lemma holderConjugate_of_one_lt {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) :=
  Real.holderConjugate_iff.mpr ⟨hp, by
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    field_simp [hp0, hp1]; ring⟩

private lemma div_sub_one_eq_of_holderConjugate {p q : ℝ} (hpq : p.HolderConjugate q) :
    p / (p - 1) = q := by
  rw [div_eq_iff hpq.sub_one_ne_zero]; linarith [hpq.mul_eq_add]

private lemma exp_sum_eq {α p q : ℝ} (hpq : p.HolderConjugate q) :
    (α - 1) / q + (α - 1) / p = α - 1 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, add_comm q⁻¹, hpq.inv_add_inv_eq_one, mul_one]

private lemma lintegral_comp_mul_left {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f (r * x) = ENNReal.ofReal r⁻¹ * ∫⁻ t, f t := by
  have h := (lintegral_map_equiv (μ := volume) f
    (Homeomorph.mulLeft₀ r hr.ne').toMeasurableEquiv).symm
  change ∫⁻ x, f (r * x) = ∫⁻ t, f t ∂(Measure.map (r * ·) volume) at h
  rw [h, Real.map_volume_mul_left hr.ne', lintegral_smul_measure, abs_of_pos (inv_pos.mpr hr)]
  rfl

private lemma lintegral_set_comp_mul_left {r : ℝ} (hr : 0 < r) {s : Set ℝ} (hs : MeasurableSet s)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in (r * ·) ⁻¹' s, f (r * x) = ENNReal.ofReal r⁻¹ * ∫⁻ t in s, f t := by
  rw [← lintegral_indicator (hs.preimage (measurable_const_mul r)), ← lintegral_indicator hs]
  have hcomp : ((r * ·) ⁻¹' s).indicator (fun x ↦ f (r * x)) = fun x ↦ s.indicator f (r * x) := by
    ext x; by_cases hx : r * x ∈ s <;> simp [Set.indicator, hx]
  rw [hcomp, lintegral_comp_mul_left hr]

private lemma lintegral_Ioi_zero_comp_mul_left {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioi (0 : ℝ), f (r * x) = ENNReal.ofReal r⁻¹ * ∫⁻ t in Ioi (0 : ℝ), f t := by
  have hpre : (r * ·) ⁻¹' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext x; simp [mul_pos_iff_of_pos_left hr]
  simpa [hpre] using lintegral_set_comp_mul_left hr (s := Ioi (0 : ℝ)) measurableSet_Ioi f

/-- The weighted singular remainder kernel
`N_{α, p}(x, y) := x^{(α - 1) / q} y^{(α - 1) / p} |x - y|^{-α - 1}` valued in `ℝ≥0∞`, where
`q = p / (p - 1)` is the Hölder conjugate of `p`. -/
@[expose] noncomputable def remainderKernel (α p x y : ℝ) : ℝ≥0∞ :=
  let q := p / (p - 1)
  ENNReal.ofReal (x ^ ((α - 1) / q) * y ^ ((α - 1) / p)) * nuAlpha α x y

/-- Defining formula for `remainderKernel`. -/
theorem remainderKernel_def (α p x y : ℝ) :
    remainderKernel α p x y =
      ENNReal.ofReal (x ^ ((α - 1) / (p / (p - 1))) * y ^ ((α - 1) / p)) * nuAlpha α x y := rfl

/-- Formula for `remainderKernel` in terms of an explicit Hölder conjugate exponent `q`. -/
theorem remainderKernel_eq {α p q : ℝ} (hpq : p.HolderConjugate q) (x y : ℝ) :
    remainderKernel α p x y =
      ENNReal.ofReal (x ^ ((α - 1) / q) * y ^ ((α - 1) / p)) * nuAlpha α x y := by
  rw [remainderKernel_def, div_sub_one_eq_of_holderConjugate hpq]

/-- Joint Borel measurability of `remainderKernel α p`. -/
@[fun_prop] theorem measurable_remainderKernel (α p : ℝ) :
    Measurable (Function.uncurry (remainderKernel α p)) := by
  change Measurable (fun xy : ℝ × ℝ ↦
    ENNReal.ofReal (xy.1 ^ ((α - 1) / (p / (p - 1))) * xy.2 ^ ((α - 1) / p)) *
      nuAlpha α xy.1 xy.2)
  exact (ENNReal.measurable_ofReal.comp
    ((measurable_fst.pow_const _).mul (measurable_snd.pow_const _))).mul (measurable_nuAlpha α)

/-- Swapping arguments in `remainderKernel` interchanges the conjugate exponents `p` and `q`. -/
theorem remainderKernel_swap {α p q : ℝ} (hpq : p.HolderConjugate q) (x y : ℝ) :
    remainderKernel α p x y = remainderKernel α q y x := by
  rw [remainderKernel_eq hpq, remainderKernel_eq hpq.symm, mul_comm (x ^ _), nuAlpha_symm]

/-- Positive homogeneity of degree `-2` for `remainderKernel` on `(0, ∞) × (0, ∞)`. -/
theorem remainderKernel_mul {α p r x y : ℝ} (hp : 1 < p) (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    remainderKernel α p (r * x) (r * y) =
      ENNReal.ofReal (r ^ (-2 : ℝ)) * remainderKernel α p x y := by
  set q := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_of_one_lt hp
  rw [remainderKernel_eq hpq, remainderKernel_eq hpq,
    Real.mul_rpow hr.le hx.le, Real.mul_rpow hr.le hy.le, nuAlpha_homog α hr]
  have hprod : r ^ ((α - 1) / q) * x ^ ((α - 1) / q) * (r ^ ((α - 1) / p) * y ^ ((α - 1) / p)) =
      r ^ (α - 1) * (x ^ ((α - 1) / q) * y ^ ((α - 1) / p)) := by
    rw [mul_mul_mul_comm, ← Real.rpow_add hr, exp_sum_eq hpq]
  rw [hprod, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_assoc,
    mul_left_comm (ENNReal.ofReal (x ^ _ * y ^ _)), ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
    show α - 1 + (-α - 1) = (-2 : ℝ) by ring]

/-- The half-line quadratic remainder form
`\mathcal{R}_{α, p}(u) := ∫_0^∞ ∫_0^∞ (u(x) - u(y))^2 N_{α, p}(x, y) dx dy` in `ℝ≥0∞`. -/
@[expose] noncomputable def remainderForm (α p : ℝ) (u : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
    ENNReal.ofReal ((u x - u y) ^ 2) * remainderKernel α p x y

/-- Defining formula for `remainderForm`. -/
theorem remainderForm_def (α p : ℝ) (u : ℝ → ℝ) :
    remainderForm α p u =
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal ((u x - u y) ^ 2) * remainderKernel α p x y := rfl

/-- Constant functions have vanishing remainder form. -/
@[simp] theorem remainderForm_const (α p c : ℝ) : remainderForm α p (fun _ ↦ c) = 0 := by
  simp [remainderForm_def]

/-- Adding a constant to `u` leaves `remainderForm α p u` unchanged. -/
theorem remainderForm_add_const (α p : ℝ) (u : ℝ → ℝ) (c : ℝ) :
    remainderForm α p (fun x ↦ u x + c) = remainderForm α p u := by
  simp only [remainderForm_def, add_sub_add_right_eq_sub]

/-- For measurable `u`, `remainderForm α p u` is invariant under replacing `p` by its Hölder
conjugate `q`. -/
theorem remainderForm_swap {α p q : ℝ} (hpq : p.HolderConjugate q) {u : ℝ → ℝ} (hu : Measurable u) :
    remainderForm α p u = remainderForm α q u := by
  rw [remainderForm_def, remainderForm_def]
  have hmeas : Measurable (fun xy : ℝ × ℝ ↦
      ENNReal.ofReal ((u xy.1 - u xy.2) ^ 2) * remainderKernel α p xy.1 xy.2) :=
    (ENNReal.measurable_ofReal.comp
      (((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2)).mul
      (measurable_remainderKernel α p)
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ by
    rw [sub_sq_comm, remainderKernel_swap hpq]

/-- Scale invariance of `remainderForm`: for `1 < p` and `0 < r`,
`\mathcal{R}_{α, p}(u(r ·)) = \mathcal{R}_{α, p}(u)`. -/
theorem remainderForm_comp_mul {α p r : ℝ} (hp : 1 < p) (hr : 0 < r) (u : ℝ → ℝ) :
    remainderForm α p (fun x ↦ u (r * x)) = remainderForm α p u := by
  rw [remainderForm_def, remainderForm_def]
  have hr2 : ENNReal.ofReal (r ^ (2 : ℝ)) * ENNReal.ofReal (r ^ (-2 : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr,
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  have hstep :
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
        ENNReal.ofReal ((u (r * x) - u (r * y)) ^ 2) * remainderKernel α p x y =
      ENNReal.ofReal (r ^ (2 : ℝ)) *
        ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ),
          ENNReal.ofReal ((u (r * x) - u (r * y)) ^ 2) *
            remainderKernel α p (r * x) (r * y) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    rw [remainderKernel_mul hp hr hx hy,
      mul_left_comm (ENNReal.ofReal ((u (r * x) - u (r * y)) ^ 2)),
      ← mul_assoc (ENNReal.ofReal (r ^ (2 : ℝ))), hr2, one_mul]
  rw [hstep]
  simp_rw [fun x ↦ lintegral_Ioi_zero_comp_mul_left hr (fun t ↦
    ENNReal.ofReal ((u (r * x) - u t) ^ 2) * remainderKernel α p (r * x) t)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioi_zero_comp_mul_left hr (fun s ↦
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((u s - u t) ^ 2) * remainderKernel α p s t),
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hr.le _) (inv_nonneg.mpr hr.le)),
    Real.rpow_two, show r ^ 2 * r⁻¹ * r⁻¹ = 1 by field_simp [hr.ne'], ENNReal.ofReal_one, one_mul]

/-! ### Tent cutoff sequence `v_n` -/

/-- The piecewise-linear tent cutoff function `v_n` on `(0, ∞)` rising on `[1/n, 2/n)`, equal to
`1` on `[2/n, n)`, descending on `[n, 2n)`, and vanishing elsewhere. -/
@[expose] noncomputable def tentCutoff (n : ℕ) (x : ℝ) : ℝ :=
  if (1 : ℝ) / n ≤ x ∧ x < 2 / n then (n : ℝ) * x - 1
  else if (2 : ℝ) / n ≤ x ∧ x < n then 1
  else if (n : ℝ) ≤ x ∧ x < 2 * n then 2 - x / n
  else 0

/-- Defining formula for `tentCutoff`. -/
theorem tentCutoff_def (n : ℕ) (x : ℝ) :
    tentCutoff n x =
      if (1 : ℝ) / n ≤ x ∧ x < 2 / n then (n : ℝ) * x - 1
      else if (2 : ℝ) / n ≤ x ∧ x < n then 1
      else if (n : ℝ) ≤ x ∧ x < 2 * n then 2 - x / n
      else 0 := rfl

/-- Nonnegativity `0 ≤ tentCutoff n x` for all `n : ℕ` and `x : ℝ`. -/
theorem tentCutoff_nonneg (n : ℕ) (x : ℝ) : 0 ≤ tentCutoff n x := by
  rw [tentCutoff_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, div_zero, zero_mul, sub_zero, mul_zero]; split_ifs <;> linarith
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  split_ifs with h1 h2 h3
  · linarith [(div_le_iff₀ hn').mp h1.1]
  · exact zero_le_one
  · linarith [(div_lt_iff₀ hn').mpr (by linarith [h3.2] : x < 2 * (n : ℝ))]
  · exact le_rfl

/-- Upper bound `tentCutoff n x ≤ 1` for all `n : ℕ` and `x : ℝ`. -/
theorem tentCutoff_le_one (n : ℕ) (x : ℝ) : tentCutoff n x ≤ 1 := by
  rw [tentCutoff_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, div_zero, zero_mul, sub_zero, mul_zero]; split_ifs <;> linarith
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  split_ifs with h1 h2 h3
  · linarith [(lt_div_iff₀ hn').mp h1.2]
  · exact le_rfl
  · linarith [(le_div_iff₀ hn').mpr (by linarith [h3.1] : 1 * (n : ℝ) ≤ x)]
  · exact zero_le_one

/-- On `[2/n, n)`, `tentCutoff n x = 1`. -/
theorem tentCutoff_eq_one_of_mem_Ico {n : ℕ} {x : ℝ} (h1 : (2 : ℝ) / n ≤ x) (h2 : x < n) :
    tentCutoff n x = 1 := by
  simp only [tentCutoff_def, h1, h2, and_self, ↓reduceIte, h1.not_gt, and_false]

/-- For `2 ≤ n` and `x ∈ (1, 2)`, `tentCutoff n x = 1`. -/
theorem tentCutoff_eq_one_of_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) 2) :
    tentCutoff n x = 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact tentCutoff_eq_one_of_mem_Ico
    (((div_le_iff₀ (by linarith : (0 : ℝ) < n)).mpr (by linarith)).trans hx.1.le)
    (hx.2.trans_le hn')

/-- For `x ≤ 1 / n`, `tentCutoff n x = 0`. -/
theorem tentCutoff_eq_zero_of_le {n : ℕ} {x : ℝ} (hx : x ≤ (1 : ℝ) / n) :
    tentCutoff n x = 0 := by
  rw [tentCutoff_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, div_zero, zero_mul, sub_zero, mul_zero]; split_ifs <;> linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn' : (0 : ℝ) < n := by linarith
  have h12 : (1 : ℝ) / n < 2 / n := div_lt_div_of_pos_right one_lt_two hn'
  have h1n : (1 : ℝ) / n ≤ n := (div_le_iff₀ hn').mpr (by nlinarith)
  split_ifs with h1 h2 h3
  · rw [le_antisymm hx h1.1, mul_one_div_cancel hn'.ne', sub_self]
  · linarith [h2.1]
  · exact absurd ⟨by linarith [h3.1], by linarith [h3.1]⟩ h1
  · rfl

/-- For `2 * n ≤ x`, `tentCutoff n x = 0`. -/
theorem tentCutoff_eq_zero_of_ge {n : ℕ} {x : ℝ} (hx : 2 * (n : ℝ) ≤ x) :
    tentCutoff n x = 0 := by
  rw [tentCutoff_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, div_zero, zero_mul, sub_zero, mul_zero]; split_ifs <;> linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h2n : (2 : ℝ) / n ≤ 2 * n := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  split_ifs with h1 h2 h3 <;> first | rfl | linarith [h1.2] | linarith [h2.2] | linarith [h3.2]

private lemma tentCutoff_eq_max_min {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    tentCutoff n x = max 0 (min 1 (min ((n : ℝ) * x - 1) (2 - x / n))) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n := by linarith
  have h2n : (2 : ℝ) / n ≤ n := (div_le_iff₀ hpos).mpr (by nlinarith)
  rw [tentCutoff_def]
  split_ifs with h1 h2 h3
  · have hlo : 0 ≤ (n : ℝ) * x - 1 := by linarith [(div_le_iff₀ hpos).mp h1.1]
    have hhi : (n : ℝ) * x - 1 ≤ 1 := by linarith [(lt_div_iff₀ hpos).mp h1.2]
    have hr : 1 ≤ 2 - x / (n : ℝ) := by
      linarith [(div_le_iff₀ hpos).mpr (by linarith [h1.2.le.trans h2n] : x ≤ 1 * (n : ℝ))]
    rw [min_eq_left (hhi.trans hr), min_eq_right hhi, max_eq_right hlo]
  · have hl : 1 ≤ (n : ℝ) * x - 1 := by linarith [(div_le_iff₀ hpos).mp h2.1]
    have hr : 1 ≤ 2 - x / (n : ℝ) := by
      linarith [(div_le_iff₀ hpos).mpr (by linarith [h2.2] : x ≤ 1 * (n : ℝ))]
    rw [min_eq_left (le_min hl hr), max_eq_right zero_le_one]
  · have hlo : 0 ≤ 2 - x / (n : ℝ) := by
      linarith [(div_le_iff₀ hpos).mpr (by linarith [h3.2] : x ≤ 2 * (n : ℝ))]
    have hhi : 2 - x / (n : ℝ) ≤ 1 := by
      linarith [(le_div_iff₀ hpos).mpr (by linarith [h3.1] : 1 * (n : ℝ) ≤ x)]
    rw [min_eq_right (hhi.trans (by nlinarith [h3.1])), min_eq_right hhi, max_eq_right hlo]
  · symm; rw [max_eq_left_iff]
    by_cases hlt : x < (1 : ℝ) / n
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans
        (by linarith [(lt_div_iff₀ hpos).mp hlt]))
    · have hge2n : 2 * (n : ℝ) ≤ x :=
        not_lt.mp fun h ↦ h3 ⟨not_lt.mp fun h' ↦ h2 ⟨not_lt.mp fun h'' ↦
          h1 ⟨not_lt.mp hlt, h''⟩, h'⟩, h⟩
      exact (min_le_right _ _).trans ((min_le_right _ _).trans
        (by linarith [(le_div_iff₀ hpos).mpr (by linarith : 2 * (n : ℝ) ≤ x)]))

/-- For `2 ≤ n`, the tent cutoff `tentCutoff n` lies in `C_c(0, ∞)`. -/
theorem isCompactlySupportedContinuousOn_tentCutoff {n : ℕ} (hn : 2 ≤ n) :
    IsCompactlySupportedContinuousOn (Ioi (0 : ℝ)) (tentCutoff n) := by
  have hpos : (0 : ℝ) < n := by positivity
  have hcont : Continuous (tentCutoff n) := by
    rw [show tentCutoff n = fun x ↦ max 0 (min 1 (min ((n : ℝ) * x - 1) (2 - x / n))) from
      funext (tentCutoff_eq_max_min hn)]
    fun_prop
  have htsupp : tsupport (tentCutoff n) ⊆ Icc ((1 : ℝ) / n) (2 * n) :=
    closure_minimal (fun x hx ↦ ⟨not_lt.mp fun h ↦ hx (tentCutoff_eq_zero_of_le h.le),
      not_lt.mp fun h ↦ hx (tentCutoff_eq_zero_of_ge h.le)⟩) isClosed_Icc
  exact ⟨hcont, IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _) htsupp,
    htsupp.trans fun _ hx ↦ (div_pos one_pos hpos).trans_le hx.1⟩

/-- Pointwise convergence `tentCutoff n x → 1` as `n → ∞` for every `x > 0`. -/
theorem tendsto_tentCutoff_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ tentCutoff n x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (max (Nat.ceil (2 / x) + 1) (Nat.ceil x + 1))] with n hn
  have hn1 : 2 / x < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast (le_max_left _ _).trans hn)
  have hn2 : x < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast (le_max_right _ _).trans hn)
  have hlo : (2 : ℝ) / n ≤ x :=
    (div_le_iff₀ (hx.trans hn2)).mpr (by linarith [(div_lt_iff₀ hx).mp hn1])
  exact (tentCutoff_eq_one_of_mem_Ico hlo hn2).symm

private lemma abs_clamp_sub_le (a b : ℝ) :
    |max (0 : ℝ) (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  rw [abs_le]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
    have hmono : max (0 : ℝ) (min 1 a) ≤ max 0 (min 1 b) :=
      max_le_max_left 0 (min_le_min_left 1 hab)
    refine ⟨?_, by linarith⟩
    rcases le_total a 0 with ha0 | ha0
    · rw [max_eq_left ((min_le_right 1 a).trans ha0)]
      rcases le_total b 0 with hb0 | hb0
      · rw [max_eq_left ((min_le_right 1 b).trans hb0)]; linarith
      · linarith [show max (0 : ℝ) (min 1 b) ≤ b from max_le hb0 (min_le_right 1 b)]
    · rw [max_eq_right (le_min zero_le_one ha0), max_eq_right (le_min zero_le_one (ha0.trans hab))]
      rcases le_total a 1 with ha1 | ha1
      · rw [min_eq_right ha1]; linarith [min_le_right (1 : ℝ) b]
      · rw [min_eq_left ha1, min_eq_left (ha1.trans hab)]; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    have hmono : max (0 : ℝ) (min 1 b) ≤ max 0 (min 1 a) :=
      max_le_max_left 0 (min_le_min_left 1 hba)
    refine ⟨by linarith, ?_⟩
    rcases le_total b 0 with hb0 | hb0
    · rw [max_eq_left ((min_le_right 1 b).trans hb0)]
      rcases le_total a 0 with ha0 | ha0
      · rw [max_eq_left ((min_le_right 1 a).trans ha0)]; linarith
      · linarith [show max (0 : ℝ) (min 1 a) ≤ a from max_le ha0 (min_le_right 1 a)]
    · rw [max_eq_right (le_min zero_le_one hb0), max_eq_right (le_min zero_le_one (hb0.trans hba))]
      rcases le_total b 1 with hb1 | hb1
      · rw [min_eq_right hb1]; linarith [min_le_right (1 : ℝ) a]
      · rw [min_eq_left hb1, min_eq_left (hb1.trans hba)]; linarith

/-- Lipschitz bound with constant `n` for `tentCutoff n` on `(-∞, n]` (in particular `(0, 3/n]`). -/
theorem abs_tentCutoff_sub_le_mul {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : x ≤ n) (hy : y ≤ n) :
    |tentCutoff n x - tentCutoff n y| ≤ (n : ℝ) * |x - y| := by
  have hpos : (0 : ℝ) < n := by positivity
  have hsimp : ∀ t : ℝ, t ≤ n → tentCutoff n t = max 0 (min 1 ((n : ℝ) * t - 1)) := fun t ht ↦ by
    rw [tentCutoff_eq_max_min hn]
    have h2 : 1 ≤ 2 - t / (n : ℝ) := by
      linarith [(div_le_iff₀ hpos).mpr (by linarith : t ≤ 1 * (n : ℝ))]
    rcases le_total ((n : ℝ) * t - 1) 1 with h | h
    · rw [min_eq_left (h.trans h2)]
    · rw [min_eq_left (le_min h h2), min_eq_left h]
  rw [hsimp x hx, hsimp y hy]
  exact (abs_clamp_sub_le _ _).trans_eq <| by
    rw [show ((n : ℝ) * x - 1) - ((n : ℝ) * y - 1) = (n : ℝ) * (x - y) by ring,
      abs_mul, abs_of_pos hpos]

/-- Lipschitz bound with constant `1 / n` for `tentCutoff n` on `[2/n, ∞)` (in particular
`[n/2, 3n]`). -/
theorem abs_tentCutoff_sub_le_div {n : ℕ} (hn : 2 ≤ n) {x y : ℝ}
    (hx : (2 : ℝ) / n ≤ x) (hy : (2 : ℝ) / n ≤ y) :
    |tentCutoff n x - tentCutoff n y| ≤ |x - y| / n := by
  have hpos : (0 : ℝ) < n := by positivity
  have hsimp : ∀ t : ℝ, (2 : ℝ) / n ≤ t →
      tentCutoff n t = max 0 (min 1 (2 - t / (n : ℝ))) := fun t ht ↦ by
    rw [tentCutoff_eq_max_min hn]
    have h1 : 1 ≤ (n : ℝ) * t - 1 := by linarith [(div_le_iff₀ hpos).mp ht]
    rcases le_total (2 - t / (n : ℝ)) 1 with h | h
    · rw [min_eq_right (h.trans h1)]
    · rw [min_eq_left (le_min h1 h), min_eq_left h]
  rw [hsimp x hx, hsimp y hy]
  exact (abs_clamp_sub_le _ _).trans_eq <| by
    rw [show (2 - x / (n : ℝ)) - (2 - y / (n : ℝ)) = -(x - y) / n by ring,
      abs_div, abs_neg, abs_of_pos hpos]

/-! ### Lemma 4.7 (`lemma: ograniczonosc`): uniform boundedness of `remainderForm` -/

private lemma lintegral_Ioo_rpow {c s : ℝ} (hc : 0 < c) (hs : -1 < s) :
    ∫⁻ t in Ioo (0 : ℝ) c, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (c ^ (s + 1) / (s + 1)) := by
  rw [restrict_Ioo_eq_restrict_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal (intervalIntegral.intervalIntegrable_rpow' hs).1
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ Real.rpow_nonneg ht.1.le s),
    ← intervalIntegral.integral_of_le hc.le, integral_rpow (Or.inl hs),
    Real.zero_rpow (by linarith), sub_zero]

private lemma lintegral_Ioi_rpow {c s : ℝ} (hc : 0 < c) (hs : s < -1) :
    ∫⁻ t in Ioi c, ENNReal.ofReal (t ^ s) = ENNReal.ofReal (c ^ (s + 1) / (-(s + 1))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt hs hc)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        Real.rpow_nonneg (hc.trans ht).le s),
    integral_Ioi_rpow_of_lt hs hc, neg_div, div_neg]

private lemma lintegral_Ioo_abs_sub_rpow_le {u v y s : ℝ} (huv : u < v) (hy : y ∈ Icc u v)
    (hs : -1 < s) :
    ∫⁻ x in Ioo u v, ENNReal.ofReal (|x - y| ^ s) ≤
      ENNReal.ofReal (2 * (v - u) ^ (s + 1) / (s + 1)) := by
  set L : ℝ := v - u
  have hL : 0 < L := sub_pos.mpr huv
  have hshift :
      ∫⁻ x in Ioo u v, ENNReal.ofReal (|x - y| ^ s) ≤
        ∫⁻ t in Ioo (-L) L, ENNReal.ofReal (|t| ^ s) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_add_right_eq_self
        (fun t ↦ (Ioo u v).indicator (fun x ↦ ENNReal.ofReal (|x - y| ^ s)) t) y]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht : t + y ∈ Ioo u v
    · simp [Set.indicator_of_mem ht,
        Set.indicator_of_mem (show t ∈ Ioo (-L) L from ⟨by linarith [ht.1, hy.2],
          by linarith [ht.2, hy.1]⟩)]
    · simp [Set.indicator_of_notMem ht]
  have hneg : ∫⁻ t in Ioo (-L) 0, ENNReal.ofReal (|t| ^ s) =
      ∫⁻ t in Ioo 0 L, ENNReal.ofReal (t ^ s) := by
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo,
      ← lintegral_neg_eq_self
        (fun t ↦ (Ioo (-L) 0).indicator (fun x ↦ ENNReal.ofReal (|x| ^ s)) t)]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioo 0 L
    · simp [Set.indicator_of_mem ht,
        Set.indicator_of_mem (show -t ∈ Ioo (-L) 0 from ⟨by linarith [ht.2], by linarith [ht.1]⟩),
        abs_of_pos ht.1]
    · simp [Set.indicator_of_notMem ht,
        Set.indicator_of_notMem (show -t ∉ Ioo (-L) 0 from fun h ↦
          ht ⟨by linarith [h.2], by linarith [h.1]⟩)]
  have hpos : ∫⁻ t in Ioo 0 L, ENNReal.ofReal (|t| ^ s) =
      ∫⁻ t in Ioo 0 L, ENNReal.ofReal (t ^ s) :=
    setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [abs_of_pos ht.1]
  have hsplit : Ioo (-L) L ⊆ Ioo (-L) 0 ∪ ({0} : Set ℝ) ∪ Ioo 0 L := fun t ht ↦ by
    rcases lt_trichotomy t 0 with h | rfl | h
    · exact Or.inl (Or.inl ⟨ht.1, h⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨h, ht.2⟩
  calc ∫⁻ x in Ioo u v, ENNReal.ofReal (|x - y| ^ s)
      ≤ ∫⁻ t in Ioo (-L) 0 ∪ ({0} : Set ℝ) ∪ Ioo 0 L, ENNReal.ofReal (|t| ^ s) :=
        hshift.trans (lintegral_mono_set hsplit)
    _ ≤ (∫⁻ t in Ioo (-L) 0 ∪ ({0} : Set ℝ), ENNReal.ofReal (|t| ^ s)) +
          (∫⁻ t in Ioo 0 L, ENNReal.ofReal (|t| ^ s)) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ t in Ioo (-L) 0, ENNReal.ofReal (|t| ^ s)) +
          (∫⁻ t in ({0} : Set ℝ), ENNReal.ofReal (|t| ^ s)) +
          (∫⁻ t in Ioo 0 L, ENNReal.ofReal (|t| ^ s)) := by gcongr; exact lintegral_union_le _ _ _
    _ = ENNReal.ofReal (L ^ (s + 1) / (s + 1)) + ENNReal.ofReal (L ^ (s + 1) / (s + 1)) := by
        rw [hneg, hpos, lintegral_Ioo_rpow hL hs,
          show ∫⁻ t in ({0} : Set ℝ), ENNReal.ofReal (|t| ^ s) = 0 by simp, add_zero]
    _ = ENNReal.ofReal (2 * L ^ (s + 1) / (s + 1)) := by
        rw [← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hL.le _) (by linarith))
          (div_nonneg (Real.rpow_nonneg hL.le _) (by linarith))]; congr 1; ring

private lemma integrand_eq_zero_or_ofReal {α p q : ℝ} (hpq : p.HolderConjugate q)
    {u : ℝ → ℝ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x = y ∧ ENNReal.ofReal ((u x - u y) ^ 2) * remainderKernel α p x y = 0 ∨
      x ≠ y ∧ ENNReal.ofReal ((u x - u y) ^ 2) * remainderKernel α p x y =
        ENNReal.ofReal ((u x - u y) ^ 2 * x ^ ((α - 1) / q) * y ^ ((α - 1) / p) *
          |x - y| ^ (-α - 1)) := by
  rcases eq_or_ne x y with rfl | hxy
  · exact Or.inl ⟨rfl, by simp⟩
  · refine Or.inr ⟨hxy, ?_⟩
    rw [remainderKernel_eq hpq, nuAlpha_of_ne α hxy, ← mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul
        (mul_nonneg (sq_nonneg _)
          (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _)))]
    congr 1; ring

private lemma rpow_le_max_mul_rpow {N t s : ℝ} (hN : 0 < N) (hlo : N / 2 ≤ t) (hhi : t ≤ 3 * N) :
    t ^ s ≤ max ((1 / 2 : ℝ) ^ s) (3 ^ s) * N ^ s := by
  have hqlo : 1 / 2 ≤ t / N := (le_div_iff₀ hN).mpr (by linarith)
  have hqhi : t / N ≤ 3 := (div_le_iff₀ hN).mpr (by linarith)
  rw [← div_mul_cancel₀ t hN.ne', Real.mul_rpow (by linarith) hN.le]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN.le s)
  rcases le_total 0 s with hs | hs
  · exact (Real.rpow_le_rpow (by linarith) hqhi hs).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) hqlo hs).trans (le_max_left _ _)

private lemma bound_I1 {α p q : ℝ} (hα₂ : α < 2) (hpq : p.HolderConjugate q) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ n : ℕ, 2 ≤ n →
      ∫⁻ x in Ioo ((n : ℝ) / 2) (3 * n), ∫⁻ y in Ioo ((n : ℝ) / 2) (3 * n),
        ENNReal.ofReal ((tentCutoff n x - tentCutoff n y) ^ 2) * remainderKernel α p x y ≤
          ENNReal.ofReal C₁ := by
  set a := (α - 1) / q; set b := (α - 1) / p
  set M := max ((1 / 2 : ℝ) ^ a) (3 ^ a) * max ((1 / 2 : ℝ) ^ b) (3 ^ b)
  have hM : 0 ≤ M := mul_nonneg ((Real.rpow_nonneg (by norm_num) _).trans (le_max_right _ _))
    ((Real.rpow_nonneg (by norm_num) _).trans (le_max_right _ _))
  set C₁ := M * (2 * (5 / 2 : ℝ) ^ (2 - α) / (2 - α)) * (5 / 2)
  refine ⟨C₁, by positivity, fun n hn ↦ ?_⟩
  set N : ℝ := (n : ℝ)
  have hN2 : 2 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hNpos : 0 < N := by linarith
  have h2N : (2 : ℝ) / n ≤ N / 2 := (div_le_iff₀ hNpos).mpr (by nlinarith)
  have hpt : ∀ x ∈ Ioo (N / 2) (3 * N), ∀ y ∈ Ioo (N / 2) (3 * N),
      ENNReal.ofReal ((tentCutoff n x - tentCutoff n y) ^ 2) * remainderKernel α p x y ≤
        ENNReal.ofReal (M * N ^ (α - 3)) * ENNReal.ofReal (|y - x| ^ (1 - α)) := by
    intro x hx y hy
    rcases integrand_eq_zero_or_ofReal hpq (u := tentCutoff n) (x := x) (y := y)
      (by linarith [hx.1]) (by linarith [hy.1]) with ⟨_, h0⟩ | ⟨hxy, heq⟩
    · rw [h0]; exact bot_le
    · rw [heq, ← ENNReal.ofReal_mul (mul_nonneg hM (Real.rpow_nonneg hNpos.le _))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_sub_comm y x]
      have hsq : (tentCutoff n x - tentCutoff n y) ^ 2 ≤ |x - y| ^ 2 / N ^ 2 := by
        rw [← sq_abs (tentCutoff n x - tentCutoff n y), ← div_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_tentCutoff_sub_le_div hn (h2N.trans hx.1.le) (h2N.trans hy.1.le)) 2
      have hxab : x ^ a * y ^ b ≤ M * N ^ (α - 1) := by
        calc x ^ a * y ^ b
            ≤ (max ((1 / 2 : ℝ) ^ a) (3 ^ a) * N ^ a) *
                (max ((1 / 2 : ℝ) ^ b) (3 ^ b) * N ^ b) :=
              mul_le_mul (rpow_le_max_mul_rpow hNpos hx.1.le hx.2.le)
                (rpow_le_max_mul_rpow hNpos hy.1.le hy.2.le)
                (Real.rpow_nonneg (by linarith [hy.1]) _)
                (mul_nonneg ((Real.rpow_nonneg (by norm_num) _).trans (le_max_right _ _))
                  (Real.rpow_nonneg hNpos.le _))
          _ = M * (N ^ a * N ^ b) := by ring
          _ = M * N ^ (α - 1) := by rw [← Real.rpow_add hNpos, exp_sum_eq hpq]
      have hpow_xy : |x - y| ^ 2 * |x - y| ^ (-α - 1) = |x - y| ^ (1 - α) := by
        rw [← Real.rpow_two |x - y|, ← Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr hxy))]
        congr 1; ring
      have hpow_N : N ^ (α - 1) / N ^ 2 = N ^ (α - 3) := by
        rw [← Real.rpow_two N, ← Real.rpow_sub hNpos]; congr 1; ring
      calc (tentCutoff n x - tentCutoff n y) ^ 2 * x ^ a * y ^ b * |x - y| ^ (-α - 1)
          = (tentCutoff n x - tentCutoff n y) ^ 2 * (x ^ a * y ^ b) * |x - y| ^ (-α - 1) := by ring
        _ ≤ (|x - y| ^ 2 / N ^ 2) * (M * N ^ (α - 1)) * |x - y| ^ (-α - 1) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hsq hxab (mul_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)
                (Real.rpow_nonneg (by linarith [hy.1]) _))
                (div_nonneg (sq_nonneg _) (sq_nonneg _)))
              (Real.rpow_nonneg (abs_nonneg _) _)
        _ = M * (N ^ (α - 1) / N ^ 2) * (|x - y| ^ 2 * |x - y| ^ (-α - 1)) := by ring
        _ = M * N ^ (α - 3) * |x - y| ^ (1 - α) := by rw [hpow_N, hpow_xy]
  have hlen : 3 * N - N / 2 = (5 / 2 : ℝ) * N := by ring
  have h1 :
      ∫⁻ x in Ioo (N / 2) (3 * N), ∫⁻ y in Ioo (N / 2) (3 * N),
        ENNReal.ofReal ((tentCutoff n x - tentCutoff n y) ^ 2) * remainderKernel α p x y ≤
      ∫⁻ _ in Ioo (N / 2) (3 * N),
        ENNReal.ofReal (M * N ^ (α - 3)) *
          ENNReal.ofReal (2 * ((5 / 2 : ℝ) * N) ^ (2 - α) / (2 - α)) :=
    setLIntegral_mono' measurableSet_Ioo fun x hx ↦
      (setLIntegral_mono' measurableSet_Ioo fun y hy ↦ hpt x hx y hy).trans <| by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        simpa [hlen, show (1 - α) + 1 = 2 - α by ring] using
          lintegral_Ioo_abs_sub_rpow_le (u := N / 2) (v := 3 * N) (y := x)
            (by linarith) ⟨hx.1.le, hx.2.le⟩ (by linarith : -1 < 1 - α)
  calc _ ≤ ENNReal.ofReal (M * N ^ (α - 3)) *
          ENNReal.ofReal (2 * ((5 / 2 : ℝ) * N) ^ (2 - α) / (2 - α)) *
          volume (Ioo (N / 2) (3 * N)) := by simpa [setLIntegral_const] using h1
    _ = ENNReal.ofReal C₁ := by
        rw [Real.volume_Ioo, hlen,
          ← ENNReal.ofReal_mul (mul_nonneg hM (Real.rpow_nonneg hNpos.le _)),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow (by norm_num) hNpos.le]
        have hN_cancel : N ^ (α - 3) * N ^ (2 - α) * N = 1 := by
          rw [← Real.rpow_add hNpos, show (α - 3) + (2 - α) = -1 by ring,
            ← Real.rpow_add_one hNpos.ne', show (-1 : ℝ) + 1 = 0 by ring, Real.rpow_zero]
        dsimp [C₁]
        linear_combination M * (2 * (5 / 2 : ℝ) ^ (2 - α) / (2 - α)) * (5 / 2) * hN_cancel

private lemma bound_I2 {α p q : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hpq : p.HolderConjugate q) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ n : ℕ, 2 ≤ n →
      ∫⁻ x in Ioo (0 : ℝ) (3 / n), ∫⁻ y in Ioo (0 : ℝ) (3 / n),
        ENNReal.ofReal ((tentCutoff n x - tentCutoff n y) ^ 2) * remainderKernel α p x y ≤
          ENNReal.ofReal C₂ := by
  set a := (α - 1) / q; set b := (α - 1) / p
  have hq1 : 1 < q := hpq.symm.lt
  have ha1 : -1 < a := by dsimp [a]; rw [lt_div_iff₀ (zero_lt_one.trans hq1)]; linarith
  have hb1 : -1 < b := by dsimp [b]; rw [lt_div_iff₀ (zero_lt_one.trans hpq.lt)]; linarith [hpq.lt]
  have hfin : ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∫⁻ u in Ioo (0 : ℝ) 3, ∫⁻ v in Ioo (0 : ℝ) 3,
        ENNReal.ofReal (|u - v| ^ (1 - α) * u ^ a * v ^ b) ≤ ENNReal.ofReal C₂ := by
    rcases le_total 1 α with hα1 | hα1
    · have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hα1) (zero_lt_one.trans hq1).le
      have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr hα1) (zero_lt_one.trans hpq.lt).le
      refine ⟨3 ^ a * 3 ^ b * (2 * 3 ^ (2 - α) / (2 - α)) * 3, by positivity, ?_⟩
      have h1 :
          ∫⁻ u in Ioo (0 : ℝ) 3, ∫⁻ v in Ioo (0 : ℝ) 3,
            ENNReal.ofReal (|u - v| ^ (1 - α) * u ^ a * v ^ b) ≤
          ∫⁻ _ in Ioo (0 : ℝ) 3,
            ENNReal.ofReal (3 ^ a * 3 ^ b) * ENNReal.ofReal (2 * 3 ^ (2 - α) / (2 - α)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
        calc ∫⁻ v in Ioo (0 : ℝ) 3, ENNReal.ofReal (|u - v| ^ (1 - α) * u ^ a * v ^ b)
            ≤ ∫⁻ v in Ioo (0 : ℝ) 3,
                ENNReal.ofReal (3 ^ a * 3 ^ b) * ENNReal.ofReal (|v - u| ^ (1 - α)) := by
              refine setLIntegral_mono' measurableSet_Ioo fun v hv ↦ ?_
              rw [← ENNReal.ofReal_mul (by positivity), abs_sub_comm]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [mul_assoc, mul_comm (3 ^ a * 3 ^ b)]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul (Real.rpow_le_rpow hu.1.le hu.2.le ha0)
                  (Real.rpow_le_rpow hv.1.le hv.2.le hb0) (Real.rpow_nonneg hv.1.le _)
                  (by positivity))
                (Real.rpow_nonneg (abs_nonneg _) _)
          _ = ENNReal.ofReal (3 ^ a * 3 ^ b) *
                ∫⁻ v in Ioo (0 : ℝ) 3, ENNReal.ofReal (|v - u| ^ (1 - α)) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (3 ^ a * 3 ^ b) * ENNReal.ofReal (2 * 3 ^ (2 - α) / (2 - α)) := by
              gcongr
              simpa [sub_zero, show (1 - α) + 1 = 2 - α by ring] using
                lintegral_Ioo_abs_sub_rpow_le (u := 0) (v := 3) (y := u)
                  (by norm_num) ⟨hu.1.le, hu.2.le⟩ (by linarith : -1 < 1 - α)
      calc _ ≤ ENNReal.ofReal (3 ^ a * 3 ^ b) * ENNReal.ofReal (2 * 3 ^ (2 - α) / (2 - α)) *
              volume (Ioo (0 : ℝ) 3) := by simpa [setLIntegral_const] using h1
        _ = ENNReal.ofReal (3 ^ a * 3 ^ b * (2 * 3 ^ (2 - α) / (2 - α)) * 3) := by
            rw [Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
    · have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
      refine ⟨3 ^ (1 - α) * (3 ^ (a + 1) / (a + 1)) * (3 ^ (b + 1) / (b + 1)),
        mul_nonneg (mul_nonneg (by positivity) (div_nonneg (by positivity) (by linarith)))
          (div_nonneg (by positivity) (by linarith)), ?_⟩
      have hb_eq := lintegral_Ioo_rpow (c := 3) (s := b) (by norm_num) hb1
      have ha_eq := lintegral_Ioo_rpow (c := 3) (s := a) (by norm_num) ha1
      calc ∫⁻ u in Ioo (0 : ℝ) 3, ∫⁻ v in Ioo (0 : ℝ) 3,
              ENNReal.ofReal (|u - v| ^ (1 - α) * u ^ a * v ^ b)
          ≤ ∫⁻ u in Ioo (0 : ℝ) 3, ∫⁻ v in Ioo (0 : ℝ) 3,
              (ENNReal.ofReal (3 ^ (1 - α)) * ENNReal.ofReal (u ^ a)) * ENNReal.ofReal (v ^ b) :=
            setLIntegral_mono' measurableSet_Ioo fun u hu ↦
              setLIntegral_mono' measurableSet_Ioo fun v hv ↦ by
                rw [← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.rpow_nonneg hu.1.le _))]
                refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (Real.rpow_le_rpow (abs_nonneg _)
                      (abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩) h1α)
                    (Real.rpow_nonneg hu.1.le _))
                  (Real.rpow_nonneg hv.1.le _))
        _ = ENNReal.ofReal (3 ^ (1 - α)) *
              (∫⁻ u in Ioo (0 : ℝ) 3, ENNReal.ofReal (u ^ a)) *
              (∫⁻ v in Ioo (0 : ℝ) 3, ENNReal.ofReal (v ^ b)) := by
            simp_rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top)]
            rw [lintegral_mul_const' _ _ (by rw [hb_eq]; exact ENNReal.ofReal_ne_top),
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ = ENNReal.ofReal (3 ^ (1 - α) * (3 ^ (a + 1) / (a + 1)) * (3 ^ (b + 1) / (b + 1))) := by
            rw [ha_eq, hb_eq, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity)
                (div_nonneg (by positivity) (by linarith)))]
  obtain ⟨C₂, hC₂0, hC₂⟩ := hfin
  refine ⟨C₂, hC₂0, fun n hn ↦ ?_⟩
  set N : ℝ := (n : ℝ)
  have hN2 : 2 ≤ N := by dsimp [N]; exact_mod_cast hn
  have hNpos : 0 < N := by linarith
  have h3n : 3 / N ≤ N := (div_le_iff₀ hNpos).mpr (by nlinarith)
  have hpt : ∀ x ∈ Ioo (0 : ℝ) (3 / N), ∀ y ∈ Ioo (0 : ℝ) (3 / N),
      ENNReal.ofReal ((tentCutoff n x - tentCutoff n y) ^ 2) * remainderKernel α p x y ≤
        ENNReal.ofReal (N ^ (2 : ℝ)) *
          ENNReal.ofReal (|(N * x) - (N * y)| ^ (1 - α) * (N * x) ^ a * (N * y) ^ b) := by
    intro x hx y hy
    rcases integrand_eq_zero_or_ofReal hpq (u := tentCutoff n) (x := x) (y := y) hx.1 hy.1 with
      ⟨_, h0⟩ | ⟨hxy, heq⟩
    · rw [h0]; exact bot_le
    · rw [heq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hNpos.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : (tentCutoff n x - tentCutoff n y) ^ 2 ≤ N ^ 2 * |x - y| ^ 2 := by
        rw [← sq_abs (tentCutoff n x - tentCutoff n y), ← mul_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (abs_tentCutoff_sub_le_mul hn (hx.2.le.trans h3n) (hy.2.le.trans h3n)) 2
      have hpow_xy : |x - y| ^ 2 * |x - y| ^ (-α - 1) = |x - y| ^ (1 - α) := by
        rw [← Real.rpow_two |x - y|, ← Real.rpow_add (abs_pos.mpr (sub_ne_zero.mpr hxy))]
        congr 1; ring
      have hscale : |(N * x) - (N * y)| ^ (1 - α) * (N * x) ^ a * (N * y) ^ b =
          |x - y| ^ (1 - α) * x ^ a * y ^ b := by
        rw [← mul_sub, abs_mul, abs_of_pos hNpos,
          Real.mul_rpow hNpos.le (abs_nonneg _), Real.mul_rpow hNpos.le hx.1.le,
          Real.mul_rpow hNpos.le hy.1.le]
        have hN0 : N ^ (1 - α) * N ^ a * N ^ b = 1 := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, add_assoc, exp_sum_eq hpq,
            show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
        linear_combination |x - y| ^ (1 - α) * x ^ a * y ^ b * hN0
      rw [hscale, Real.rpow_two]
      have hxa0 : 0 ≤ x ^ a := Real.rpow_nonneg hx.1.le a
      have hyb0 : 0 ≤ y ^ b := Real.rpow_nonneg hy.1.le b
      calc (tentCutoff n x - tentCutoff n y) ^ 2 * x ^ a * y ^ b * |x - y| ^ (-α - 1)
          ≤ (N ^ 2 * |x - y| ^ 2) * x ^ a * y ^ b * |x - y| ^ (-α - 1) := by gcongr
        _ = N ^ 2 * ((|x - y| ^ 2 * |x - y| ^ (-α - 1)) * x ^ a * y ^ b) := by ring
        _ = N ^ 2 * (|x - y| ^ (1 - α) * x ^ a * y ^ b) := by rw [hpow_xy]
  have hpre : (N * ·) ⁻¹' Ioo (0 : ℝ) 3 = Ioo (0 : ℝ) (3 / N) := by
    ext t; simp [mul_pos_iff_of_pos_left hNpos, lt_div_iff₀' hNpos]
  have hinner : ∀ x : ℝ,
      ∫⁻ y in Ioo (0 : ℝ) (3 / N),
        ENNReal.ofReal (|(N * x) - (N * y)| ^ (1 - α) * (N * x) ^ a * (N * y) ^ b) =
      ENNReal.ofReal N⁻¹ * ∫⁻ v in Ioo (0 : ℝ) 3,
        ENNReal.ofReal (|(N * x) - v| ^ (1 - α) * (N * x) ^ a * v ^ b) := fun x ↦ by
    rw [← hpre]
    exact lintegral_set_comp_mul_left hNpos (s := Ioo (0 : ℝ) 3) measurableSet_Ioo
      (fun v ↦ ENNReal.ofReal (|(N * x) - v| ^ (1 - α) * (N * x) ^ a * v ^ b))
  calc _ ≤ ENNReal.ofReal (N ^ (2 : ℝ)) *
          ∫⁻ x in Ioo (0 : ℝ) (3 / N), ∫⁻ y in Ioo (0 : ℝ) (3 / N),
            ENNReal.ofReal (|(N * x) - (N * y)| ^ (1 - α) * (N * x) ^ a * (N * y) ^ b) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' measurableSet_Ioo fun y hy ↦ hpt x hx y hy
    _ = ∫⁻ u in Ioo (0 : ℝ) 3, ∫⁻ v in Ioo (0 : ℝ) 3,
          ENNReal.ofReal (|u - v| ^ (1 - α) * u ^ a * v ^ b) := by
        simp_rw [hinner]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hpre,
          lintegral_set_comp_mul_left hNpos (s := Ioo (0 : ℝ) 3) measurableSet_Ioo
            (fun u ↦ ∫⁻ v in Ioo (0 : ℝ) 3, ENNReal.ofReal (|u - v| ^ (1 - α) * u ^ a * v ^ b)),
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hNpos.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hNpos.le _) (inv_nonneg.mpr hNpos.le)),
          Real.rpow_two, show N ^ 2 * N⁻¹ * N⁻¹ = 1 by field_simp [hNpos.ne'],
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal C₂ := hC₂

private lemma bound_offDiag_cone {α p q c : ℝ} (hα₀ : 0 < α) (hpq : p.HolderConjugate q)
    (hc : 1 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∫⁻ x in Ioi (c * R), ∫⁻ y in Ioo (0 : ℝ) R, remainderKernel α p x y ≤ ENNReal.ofReal C := by
  set a := (α - 1) / q; set b := (α - 1) / p
  have hab : a + b = α - 1 := exp_sum_eq hpq
  have hb1 : -1 < b := by dsimp [b]; rw [lt_div_iff₀ (zero_lt_one.trans hpq.lt)]; linarith [hpq.lt]
  have haα : a - α < 0 := by linarith
  have hθ : 0 < (c - 1) / c := div_pos (sub_pos.mpr hc) (zero_lt_one.trans hc)
  set C := ((c - 1) / c) ^ (-α - 1) * (c ^ (a - α) / (-(a - α))) * (1 / (b + 1))
  refine ⟨C, mul_nonneg (mul_nonneg (Real.rpow_nonneg hθ.le _)
    (div_nonneg (Real.rpow_nonneg (zero_lt_one.trans hc).le _) (by linarith)))
    (div_nonneg zero_le_one (by linarith)), fun R hR ↦ ?_⟩
  have hcR : 0 < c * R := mul_pos (zero_lt_one.trans hc) hR
  have hb_eq := lintegral_Ioo_rpow (c := R) (s := b) hR hb1
  have hpt : ∀ x ∈ Ioi (c * R), ∀ y ∈ Ioo (0 : ℝ) R,
      remainderKernel α p x y ≤
        (ENNReal.ofReal (((c - 1) / c) ^ (-α - 1)) * ENNReal.ofReal (x ^ (a - α - 1))) *
          ENNReal.ofReal (y ^ b) := by
    intro x hx y hy
    have hxpos : 0 < x := hcR.trans hx
    have hxy_sub : ((c - 1) / c) * x ≤ x - y := by
      have hyc : y ≤ x / c := (le_div_iff₀ (zero_lt_one.trans hc)).mpr (by nlinarith [hx.out, hy.2])
      have hid : ((c - 1) / c) * x = x - x / c := by field_simp [(zero_lt_one.trans hc).ne']
      linarith
    have hxy_pos : 0 < x - y := (mul_pos hθ hxpos).trans_le hxy_sub
    rw [remainderKernel_eq hpq, nuAlpha_of_ne α (sub_ne_zero.mp hxy_pos.ne'),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hxpos.le _) (Real.rpow_nonneg hy.1.le _)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hθ.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hθ.le _) (Real.rpow_nonneg hxpos.le _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnu : |x - y| ^ (-α - 1) ≤ ((c - 1) / c) ^ (-α - 1) * x ^ (-α - 1) := by
      rw [abs_of_pos hxy_pos, ← Real.mul_rpow hθ.le hxpos.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos hθ hxpos) hxy_sub (by linarith)
    calc x ^ a * y ^ b * |x - y| ^ (-α - 1)
        ≤ x ^ a * y ^ b * (((c - 1) / c) ^ (-α - 1) * x ^ (-α - 1)) :=
          mul_le_mul_of_nonneg_left hnu
            (mul_nonneg (Real.rpow_nonneg hxpos.le _) (Real.rpow_nonneg hy.1.le _))
      _ = ((c - 1) / c) ^ (-α - 1) * (x ^ a * x ^ (-α - 1)) * y ^ b := by ring
      _ = ((c - 1) / c) ^ (-α - 1) * x ^ (a - α - 1) * y ^ b := by
          rw [← Real.rpow_add hxpos, show a + (-α - 1) = a - α - 1 by ring]
  calc ∫⁻ x in Ioi (c * R), ∫⁻ y in Ioo (0 : ℝ) R, remainderKernel α p x y
      ≤ ∫⁻ x in Ioi (c * R), ∫⁻ y in Ioo (0 : ℝ) R,
          (ENNReal.ofReal (((c - 1) / c) ^ (-α - 1)) * ENNReal.ofReal (x ^ (a - α - 1))) *
            ENNReal.ofReal (y ^ b) :=
        setLIntegral_mono' measurableSet_Ioi fun x hx ↦
          setLIntegral_mono' measurableSet_Ioo fun y hy ↦ hpt x hx y hy
    _ = ENNReal.ofReal (((c - 1) / c) ^ (-α - 1)) *
          (∫⁻ x in Ioi (c * R), ENNReal.ofReal (x ^ (a - α - 1))) *
          (∫⁻ y in Ioo (0 : ℝ) R, ENNReal.ofReal (y ^ b)) := by
        simp_rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          ENNReal.ofReal_ne_top)]
        rw [lintegral_mul_const' _ _ (by rw [hb_eq]; exact ENNReal.ofReal_ne_top),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal C := by
        rw [lintegral_Ioi_rpow hcR (by linarith), hb_eq, show a - α - 1 + 1 = a - α by ring,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hθ.le _),
          ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hθ.le _)
            (div_nonneg (Real.rpow_nonneg hcR.le _) (by linarith)))]
        congr 1
        rw [Real.mul_rpow (zero_lt_one.trans hc).le hR.le]
        have hR0 : R ^ (a - α) * R ^ (b + 1) = 1 := by
          rw [← Real.rpow_add hR, show (a - α) + (b + 1) = (a + b) - (α - 1) by ring,
            hab, sub_self, Real.rpow_zero]
        dsimp [C]
        linear_combination
          ((c - 1) / c) ^ (-α - 1) * (c ^ (a - α) / (-(a - α))) * (1 / (b + 1)) * hR0

private lemma tentCutoff_diff_sq_le_one {α p : ℝ} (n : ℕ) (x y : ℝ) :
    ENNReal.ofReal ((tentCutoff n x - tentCutoff n y) ^ 2) * remainderKernel α p x y ≤
      remainderKernel α p x y := by
  have h1 : (tentCutoff n x - tentCutoff n y) ^ 2 ≤ 1 := by
    nlinarith [tentCutoff_nonneg n x, tentCutoff_le_one n x,
      tentCutoff_nonneg n y, tentCutoff_le_one n y]
  calc ENNReal.ofReal ((tentCutoff n x - tentCutoff n y) ^ 2) * remainderKernel α p x y
      ≤ ENNReal.ofReal 1 * remainderKernel α p x y := by gcongr
    _ = remainderKernel α p x y := by simp

private lemma remainderForm_tentCutoff_le_eight_regions (α p : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    let N : ℝ := (n : ℝ)
    let f : ℝ → ℝ → ℝ≥0∞ := fun x y ↦
      ENNReal.ofReal ((tentCutoff n x - tentCutoff n y) ^ 2) * remainderKernel α p x y
    remainderForm α p (tentCutoff n) ≤
      (∫⁻ x in Ioo (N / 2) (3 * N), ∫⁻ y in Ioo (N / 2) (3 * N), f x y) +
      (∫⁻ x in Ioo (0 : ℝ) (3 / N), ∫⁻ y in Ioo (0 : ℝ) (3 / N), f x y) +
      (∫⁻ x in Ioi (3 * N), ∫⁻ y in Ioo (0 : ℝ) (2 * N), f x y) +
      (∫⁻ x in Ioo (0 : ℝ) (2 * N), ∫⁻ y in Ioi (3 * N), f x y) +
      (∫⁻ x in Ioo (3 / N) N, ∫⁻ y in Ioo (0 : ℝ) (2 / N), f x y) +
      (∫⁻ x in Ioo (0 : ℝ) (2 / N), ∫⁻ y in Ioo (3 / N) N, f x y) +
      (∫⁻ x in Ioo N (3 * N), ∫⁻ y in Ioo (0 : ℝ) (N / 2), f x y) +
      (∫⁻ x in Ioo (0 : ℝ) (N / 2), ∫⁻ y in Ioo N (3 * N), f x y) := by
  intro N f
  have hN2 : (2 : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hNpos : 0 < N := by linarith
  have h2n_le : 2 / N ≤ N / 2 := (div_le_iff₀ hNpos).mpr (by nlinarith)
  set F : ℝ × ℝ → ℝ≥0∞ := fun xy ↦ f xy.1 xy.2
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.comp
      ((((isCompactlySupportedContinuousOn_tentCutoff hn).measurable.comp measurable_fst).sub
        ((isCompactlySupportedContinuousOn_tentCutoff hn).measurable.comp
          measurable_snd)).pow_const 2)).mul (measurable_remainderKernel α p)
  set R1 := Icc (N / 2) (3 * N) ×ˢ Icc (N / 2) (3 * N)
  set R2 := Ioc (0 : ℝ) (3 / N) ×ˢ Ioc (0 : ℝ) (3 / N)
  set R3 := Ici (3 * N) ×ˢ Ioo (0 : ℝ) (2 * N)
  set R3' := Ioo (0 : ℝ) (2 * N) ×ˢ Ici (3 * N)
  set R4 := Ico (3 / N) N ×ˢ Ioo (0 : ℝ) (2 / N)
  set R4' := Ioo (0 : ℝ) (2 / N) ×ˢ Ico (3 / N) N
  set R5 := Ico N (3 * N) ×ˢ Ioo (0 : ℝ) (N / 2)
  set R5' := Ioo (0 : ℝ) (N / 2) ×ˢ Ico N (3 * N)
  set U := R1 ∪ R2 ∪ R3 ∪ R3' ∪ R4 ∪ R4' ∪ R5 ∪ R5'
  have hU_meas : MeasurableSet U := by
    refine (((((((measurableSet_Icc.prod measurableSet_Icc).union
      (measurableSet_Ioc.prod measurableSet_Ioc)).union
      (measurableSet_Ici.prod measurableSet_Ioo)).union
      (measurableSet_Ioo.prod measurableSet_Ici)).union
      (measurableSet_Ico.prod measurableSet_Ioo)).union
      (measurableSet_Ioo.prod measurableSet_Ico)).union
      (measurableSet_Ico.prod measurableSet_Ioo)).union
      (measurableSet_Ioo.prod measurableSet_Ico)
  have hcase : ∀ {x y : ℝ}, 0 < x → 0 < y → y ≤ x →
      tentCutoff n x = tentCutoff n y ∨ (x, y) ∈ R1 ∨ (x, y) ∈ R2 ∨
        (x, y) ∈ R3 ∨ (x, y) ∈ R4 ∨ (x, y) ∈ R5 := by
    intro x y hx hy hyx
    by_cases hy2 : y < 2 / N
    · by_cases hx3 : x ≤ 3 / N
      · exact Or.inr (Or.inr (Or.inl ⟨⟨hx, hx3⟩, ⟨hy, hy2.le.trans
          (div_le_div_of_nonneg_right (by norm_num) hNpos.le)⟩⟩))
      · by_cases hxn : x < N
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨(not_le.mp hx3).le, hxn⟩, ⟨hy, hy2⟩⟩))))
        · by_cases hx3n : x < 3 * N
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              ⟨⟨not_lt.mp hxn, hx3n⟩, ⟨hy, hy2.trans_le h2n_le⟩⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨not_lt.mp hx3n, ⟨hy, hy2.trans_le (h2n_le.trans (by linarith))⟩⟩)))
    · have hy2' : 2 / N ≤ y := not_lt.mp hy2
      by_cases hyn : y < N
      · by_cases hxn : x < N
        · exact Or.inl (by rw [tentCutoff_eq_one_of_mem_Ico (hy2'.trans hyx) hxn,
            tentCutoff_eq_one_of_mem_Ico hy2' hyn])
        · by_cases hx3n : x < 3 * N
          · by_cases hyhalf : y < N / 2
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                ⟨⟨not_lt.mp hxn, hx3n⟩, ⟨hy, hyhalf⟩⟩))))
            · exact Or.inr (Or.inl ⟨⟨by linarith [not_lt.mp hxn], hx3n.le⟩,
                ⟨not_lt.mp hyhalf, by linarith⟩⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨not_lt.mp hx3n, ⟨hy, by linarith⟩⟩)))
      · by_cases hy2n : y < 2 * N
        · by_cases hx3n : x < 3 * N
          · exact Or.inr (Or.inl ⟨⟨by linarith [not_lt.mp hyn], hx3n.le⟩,
              ⟨by linarith [not_lt.mp hyn], by linarith⟩⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨not_lt.mp hx3n, ⟨hy, hy2n⟩⟩)))
        · exact Or.inl (by rw [tentCutoff_eq_zero_of_ge (by linarith [not_lt.mp hy2n]),
            tentCutoff_eq_zero_of_ge (not_lt.mp hy2n)])
  have hcover : ∀ xy ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), xy ∉ U → F xy = 0 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩ hnotU
    rcases le_total y x with hyx | hxy
    · rcases hcase hx hy hyx with heq | h | h | h | h | h
      · simp [F, f, heq]
      · exact absurd (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))) hnotU
      · exact absurd (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))) hnotU
      · exact absurd (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))) hnotU
      · exact absurd (Or.inl (Or.inl (Or.inl (Or.inr h)))) hnotU
      · exact absurd (Or.inl (Or.inr h)) hnotU
    · rcases hcase hy hx hxy with heq | h | h | h | h | h
      · simp [F, f, heq]
      · exact absurd (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h.2, h.1⟩))))))) hnotU
      · exact absurd (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h.2, h.1⟩))))))) hnotU
      · exact absurd (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨h.2, h.1⟩))))) hnotU
      · exact absurd (Or.inl (Or.inl (Or.inr ⟨h.2, h.1⟩))) hnotU
      · exact absurd (Or.inr ⟨h.2, h.1⟩) hnotU
  have hprod : ∀ s t : Set ℝ, ∫⁻ xy in s ×ˢ t, F xy = ∫⁻ x in s, ∫⁻ y in t, f x y := fun s t ↦ by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, lintegral_prod _ hF_meas.aemeasurable]
  have hsub : ∫⁻ xy in Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ), F xy ≤ ∫⁻ xy in U, F xy := by
    rw [← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi),
      ← lintegral_indicator hU_meas]
    refine lintegral_mono fun xy ↦ ?_
    by_cases h1 : xy ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    · by_cases h2 : xy ∈ U
      · simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · simp [Set.indicator_of_mem h1, hcover xy h1 h2]
    · simp [Set.indicator_of_notMem h1]
  have hsplit : ∫⁻ xy in U, F xy ≤
      (∫⁻ xy in R1, F xy) + (∫⁻ xy in R2, F xy) + (∫⁻ xy in R3, F xy) + (∫⁻ xy in R3', F xy) +
      (∫⁻ xy in R4, F xy) + (∫⁻ xy in R4', F xy) + (∫⁻ xy in R5, F xy) + (∫⁻ xy in R5', F xy) := by
    have step : ∀ {a b : Set (ℝ × ℝ)} {r : ℝ≥0∞},
        ∫⁻ xy in a, F xy ≤ r → ∫⁻ xy in a ∪ b, F xy ≤ r + ∫⁻ xy in b, F xy := fun h ↦
      (lintegral_union_le F _ _).trans (add_le_add h le_rfl)
    exact step (step (step (step (step (step (lintegral_union_le F R1 R2))))))
  rw [remainderForm_def, ← hprod]
  refine (hsub.trans hsplit).trans_eq ?_
  simp only [R1, R2, R3, R3', R4, R4', R5, R5', hprod, ← restrict_Ioo_eq_restrict_Icc,
    ← restrict_Ioo_eq_restrict_Ioc, ← restrict_Ioi_eq_restrict_Ici, ← restrict_Ioo_eq_restrict_Ico]

/-- For `0 < α < 2` and `1 < p`, the sequence `remainderForm α p (tentCutoff n)` (`n ≥ 2`) is
uniformly bounded by a finite nonnegative real constant. -/
theorem exists_remainderForm_tentCutoff_le {α p : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 2 ≤ n → remainderForm α p (tentCutoff n) ≤ ENNReal.ofReal C := by
  set q := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConjugate_of_one_lt hp
  obtain ⟨C₁, hC₁0, hI1⟩ := bound_I1 hα₂ hpq
  obtain ⟨C₂, hC₂0, hI2⟩ := bound_I2 hα₀ hα₂ hpq
  obtain ⟨C₃, hC₃0, hC₃⟩ := bound_offDiag_cone hα₀ hpq (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨C₃', hC₃'0, hC₃'⟩ := bound_offDiag_cone hα₀ hpq.symm (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨C₅, hC₅0, hC₅⟩ := bound_offDiag_cone hα₀ hpq (by norm_num : (1 : ℝ) < 2)
  obtain ⟨C₅', hC₅'0, hC₅'⟩ := bound_offDiag_cone hα₀ hpq.symm (by norm_num : (1 : ℝ) < 2)
  refine ⟨C₁ + C₂ + C₃ + C₃' + C₃ + C₃' + C₅ + C₅', by positivity, fun n hn ↦ ?_⟩
  set N : ℝ := (n : ℝ)
  have hNpos : 0 < N := by positivity
  have hdom : ∀ {s t : Set ℝ} {r : ℝ≥0∞}, MeasurableSet s → MeasurableSet t →
      (∫⁻ x in s, ∫⁻ y in t, remainderKernel α p x y) ≤ r →
      ∫⁻ x in s, ∫⁻ y in t,
        ENNReal.ofReal ((tentCutoff n x - tentCutoff n y) ^ 2) * remainderKernel α p x y ≤ r :=
    fun hs ht h ↦ (setLIntegral_mono' hs fun x _ ↦ setLIntegral_mono' ht fun y _ ↦
      tentCutoff_diff_sq_le_one n x y).trans h
  have hswap : ∀ {s t : Set ℝ} {r : ℝ≥0∞}, MeasurableSet s → MeasurableSet t →
      (∫⁻ y in t, ∫⁻ x in s, remainderKernel α q y x) ≤ r →
      ∫⁻ x in s, ∫⁻ y in t,
        ENNReal.ofReal ((tentCutoff n x - tentCutoff n y) ^ 2) * remainderKernel α p x y ≤ r :=
    fun hs ht h ↦ hdom hs ht <| by
      rw [lintegral_lintegral_swap (measurable_remainderKernel α p).aemeasurable]
      exact (lintegral_congr fun y ↦ lintegral_congr fun x ↦
        remainderKernel_swap hpq x y).trans_le h
  refine (remainderForm_tentCutoff_le_eight_regions α p hn).trans ?_
  calc _ ≤ ENNReal.ofReal C₁ + ENNReal.ofReal C₂ + ENNReal.ofReal C₃ + ENNReal.ofReal C₃' +
            ENNReal.ofReal C₃ + ENNReal.ofReal C₃' + ENNReal.ofReal C₅ + ENNReal.ofReal C₅' := by
          gcongr
          · exact hI1 n hn
          · exact hI2 n hn
          · exact hdom measurableSet_Ioi measurableSet_Ioo <| by
              simpa [show (3 / 2 : ℝ) * (2 * N) = 3 * N by ring] using hC₃ (2 * N) (by positivity)
          · exact hswap measurableSet_Ioo measurableSet_Ioi <| by
              simpa [show (3 / 2 : ℝ) * (2 * N) = 3 * N by ring] using hC₃' (2 * N) (by positivity)
          · exact hdom measurableSet_Ioo measurableSet_Ioo <|
              (lintegral_mono_set Ioo_subset_Ioi_self).trans <| by
                simpa [show (3 / 2 : ℝ) * (2 / N) = 3 / N by ring] using hC₃ (2 / N) (by positivity)
          · exact hswap measurableSet_Ioo measurableSet_Ioo <|
              (lintegral_mono_set Ioo_subset_Ioi_self).trans <| by
                simpa [show (3 / 2 : ℝ) * (2 / N) = 3 / N by ring] using
                  hC₃' (2 / N) (by positivity)
          · exact hdom measurableSet_Ioo measurableSet_Ioo <|
              (lintegral_mono_set Ioo_subset_Ioi_self).trans <| by
                simpa [show (2 : ℝ) * (N / 2) = N by ring] using hC₅ (N / 2) (by positivity)
          · exact hswap measurableSet_Ioo measurableSet_Ioo <|
              (lintegral_mono_set Ioo_subset_Ioi_self).trans <| by
                simpa [show (2 : ℝ) * (N / 2) = N by ring] using hC₅' (N / 2) (by positivity)
    _ = ENNReal.ofReal (C₁ + C₂ + C₃ + C₃' + C₃ + C₃' + C₅ + C₅') := by
          repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Finiteness of `remainderForm α p (tentCutoff n)` for `0 < α < 2`, `1 < p`, and `2 ≤ n`. -/
theorem remainderForm_tentCutoff_lt_top {α p : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p)
    {n : ℕ} (hn : 2 ≤ n) : remainderForm α p (tentCutoff n) < ⊤ := by
  obtain ⟨C, _, hC⟩ := exists_remainderForm_tentCutoff_le hα₀ hα₂ hp
  exact (hC n hn).trans_lt ENNReal.ofReal_lt_top

/-! ### Lemma 4.8 (`lemma: Hilbert`): the Hilbert space `ℍ_{α, p}` -/

/-- The finite reference measure `\mu(dx) := (1 \wedge |x|^{-\alpha - 1})\,dx` on `(0, ∞)`. -/
@[expose] noncomputable def refMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (min 1 (|x| ^ (-α - 1))))

/-- Defining formula for `refMeasure`. -/
theorem refMeasure_def (α : ℝ) :
    refMeasure α = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun x ↦ ENNReal.ofReal (min 1 (|x| ^ (-α - 1)))) := rfl

private lemma measurable_refDensity (α : ℝ) :
    Measurable (fun x : ℝ ↦ ENNReal.ofReal (min 1 (|x| ^ (-α - 1)))) :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.min ((continuous_abs.measurable).pow_const (-α - 1)))

/-- For `0 < α`, `refMeasure α` is a finite measure on `ℝ`. -/
theorem isFiniteMeasure_refMeasure {α : ℝ} (hα₀ : 0 < α) : IsFiniteMeasure (refMeasure α) := by
  constructor
  rw [refMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := fun x hx ↦
    (le_or_gt x 1).elim (fun h ↦ Or.inl ⟨hx, h⟩) Or.inr
  have h1 : ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (min 1 (|x| ^ (-α - 1))) ≤
      ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) :=
    setLIntegral_mono' measurableSet_Ioc fun _ _ ↦ by simp
  have h2 : ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (min 1 (|x| ^ (-α - 1))) ≤
      ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ (-α - 1)) :=
    setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ENNReal.ofReal_le_ofReal <| by
      rw [abs_of_pos (zero_lt_one.trans hx)]; exact min_le_right _ _
  calc ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (min 1 (|x| ^ (-α - 1)))
      ≤ (∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal (min 1 (|x| ^ (-α - 1)))) +
          (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (min 1 (|x| ^ (-α - 1)))) :=
        (lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)
    _ ≤ (∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞)) +
          (∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (x ^ (-α - 1))) := add_le_add h1 h2
    _ < ⊤ := by
        rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
          lintegral_Ioi_rpow one_pos (by linarith)]
        exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩

/-- Almost-everywhere properties for `refMeasure α` coincide with those for Lebesgue measure on
`(0, ∞)`. -/
theorem ae_iff_refMeasure {α : ℝ} {P : ℝ → Prop} :
    (∀ᵐ x ∂(refMeasure α), P x) ↔ ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), P x := by
  rw [refMeasure_def, ae_withDensity_iff (measurable_refDensity α)]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ hx _ ↦ hx⟩
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx hpos
  exact hx (ENNReal.ofReal_pos.mpr
    (lt_min one_pos (Real.rpow_pos_of_pos (abs_pos.mpr hpos.ne') _))).ne'

/-- The weighted product measure `\eta(dx, dy) := N_{α, p}(x, y)\,dx\,dy` on `(0, ∞)^2`. -/
@[expose] noncomputable def remainderMeasure (α p : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))).withDensity
    (Function.uncurry (remainderKernel α p))

/-- Defining formula for `remainderMeasure`. -/
theorem remainderMeasure_def (α p : ℝ) :
    remainderMeasure α p =
      (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))).withDensity
        (Function.uncurry (remainderKernel α p)) := rfl

/-- The `L²` integral of `(u x - u y)^2` against `remainderMeasure α p` equals
`remainderForm α p u`. -/
theorem lintegral_remainderMeasure_sq_eq {α p : ℝ} {u : ℝ → ℝ} (hu : Measurable u) :
    ∫⁻ xy, ENNReal.ofReal ((u xy.1 - u xy.2) ^ 2) ∂(remainderMeasure α p) =
      remainderForm α p u := by
  have hsq : Measurable (fun xy : ℝ × ℝ ↦ ENNReal.ofReal ((u xy.1 - u xy.2) ^ 2)) :=
    ENNReal.measurable_ofReal.comp
      (((hu.comp measurable_fst).sub (hu.comp measurable_snd)).pow_const 2)
  rw [remainderMeasure_def,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_remainderKernel α p) hsq,
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict,
    lintegral_prod _ ((measurable_remainderKernel α p).mul hsq).aemeasurable, remainderForm_def]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦ mul_comm _ _

private lemma ae_remainderMeasure_of_ae_refMeasure {α p : ℝ} {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(refMeasure α), P x) :
    ∀ᵐ xy ∂(remainderMeasure α p), P xy.1 ∧ P xy.2 := by
  have hP' : ∀ᵐ x ∂(volume.restrict (Ioi (0 : ℝ))), P x := ae_iff_refMeasure.mp hP
  have hprod : ∀ᵐ xy ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))), P xy.1 ∧ P xy.2 := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact (Measure.quasiMeasurePreserving_fst.ae hP').and
      (Measure.quasiMeasurePreserving_snd.ae hP')
  rw [remainderMeasure_def, ae_withDensity_iff (measurable_remainderKernel α p)]
  exact hprod.mono fun _ h _ ↦ h

/-- The ambient Hilbert product space `L²((0, ∞), μ) ×₂ L²((0, ∞)², η)`. -/
abbrev ambientProductSpace (α p : ℝ) : Type :=
  WithLp 2 (Lp ℝ 2 (refMeasure α) × Lp ℝ 2 (remainderMeasure α p))

/-- The graph subspace `{(f, F) ∈ L²(μ) ×₂ L²(η) : F(x, y) = f(x) - f(y) η-a.e.}` modeling
`\mathbb{H}_{α, p}` inside `ambientProductSpace α p`. -/
noncomputable def remainderHilbertSubmodule (α p : ℝ) :
    Submodule ℝ (ambientProductSpace α p) where
  carrier := {z | ∀ᵐ xy ∂(remainderMeasure α p),
    (WithLp.ofLp z).2 xy = (WithLp.ofLp z).1 xy.1 - (WithLp.ofLp z).1 xy.2}
  zero_mem' := by
    have h1 := ae_remainderMeasure_of_ae_refMeasure (α := α) (p := p)
      (Lp.coeFn_zero ℝ 2 (refMeasure α))
    have h2 := Lp.coeFn_zero ℝ 2 (remainderMeasure α p)
    filter_upwards [h1, h2] with xy ⟨hx1, hx2⟩ hxy
    change (0 : Lp ℝ 2 (remainderMeasure α p)) xy =
      (0 : Lp ℝ 2 (refMeasure α)) xy.1 - (0 : Lp ℝ 2 (refMeasure α)) xy.2
    rw [hxy, hx1, hx2]; simp
  add_mem' {z₁ z₂} hz₁ hz₂ := by
    have h1 := ae_remainderMeasure_of_ae_refMeasure (α := α) (p := p)
      (Lp.coeFn_add (WithLp.ofLp z₁).1 (WithLp.ofLp z₂).1)
    have h2 := Lp.coeFn_add (WithLp.ofLp z₁).2 (WithLp.ofLp z₂).2
    filter_upwards [hz₁, hz₂, h1, h2] with xy hxy₁ hxy₂ ⟨ha1, ha2⟩ ha
    change ((WithLp.ofLp z₁).2 + (WithLp.ofLp z₂).2) xy =
      ((WithLp.ofLp z₁).1 + (WithLp.ofLp z₂).1) xy.1 -
        ((WithLp.ofLp z₁).1 + (WithLp.ofLp z₂).1) xy.2
    rw [ha, ha1, ha2]; simp only [Pi.add_apply]; linarith
  smul_mem' c {z} hz := by
    have h1 := ae_remainderMeasure_of_ae_refMeasure (α := α) (p := p)
      (Lp.coeFn_smul c (WithLp.ofLp z).1)
    have h2 := Lp.coeFn_smul c (WithLp.ofLp z).2
    filter_upwards [hz, h1, h2] with xy hxy ⟨hs1, hs2⟩ hs
    change (c • (WithLp.ofLp z).2) xy =
      (c • (WithLp.ofLp z).1) xy.1 - (c • (WithLp.ofLp z).1) xy.2
    rw [hs, hs1, hs2]; simp only [Pi.smul_apply, smul_eq_mul, hxy]; ring

/-- Characterization of membership in `remainderHilbertSubmodule α p`. -/
theorem mem_remainderHilbertSubmodule_iff {α p : ℝ} {z : ambientProductSpace α p} :
    z ∈ remainderHilbertSubmodule α p ↔
      ∀ᵐ xy ∂(remainderMeasure α p),
        (WithLp.ofLp z).2 xy = (WithLp.ofLp z).1 xy.1 - (WithLp.ofLp z).1 xy.2 := Iff.rfl

/-- The Hilbert space `\mathbb{H}_{α, p}` realized as the closed subspace
`remainderHilbertSubmodule α p` of `ambientProductSpace α p`. -/
abbrev RemainderHilbertSpace (α p : ℝ) : Type := ↥(remainderHilbertSubmodule α p)

/-- For all `α, p : ℝ`, `remainderHilbertSubmodule α p` is a closed subspace of
`ambientProductSpace α p`. -/
theorem isClosed_remainderHilbertSubmodule (α p : ℝ) :
    IsClosed (remainderHilbertSubmodule α p : Set (ambientProductSpace α p)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro z z₀ hz hlim
  have hlim1 : Tendsto (fun n ↦ (WithLp.ofLp (z n)).1) atTop (𝓝 (WithLp.ofLp z₀).1) :=
    ((WithLp.fstL 2 ℝ (Lp ℝ 2 (refMeasure α)) (Lp ℝ 2 (remainderMeasure α p))).continuous.tendsto
      z₀).comp hlim
  have hlim2 : Tendsto (fun n ↦ (WithLp.ofLp (z n)).2) atTop (𝓝 (WithLp.ofLp z₀).2) :=
    ((WithLp.sndL 2 ℝ (Lp ℝ 2 (refMeasure α)) (Lp ℝ 2 (remainderMeasure α p))).continuous.tendsto
      z₀).comp hlim
  obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim1).exists_seq_tendsto_ae
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hlim2.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
  have hrel : ∀ᵐ xy ∂(remainderMeasure α p),
      ∀ k : ℕ, (WithLp.ofLp (z (φ (ψ k)))).2 xy =
        (WithLp.ofLp (z (φ (ψ k)))).1 xy.1 - (WithLp.ofLp (z (φ (ψ k)))).1 xy.2 :=
    ae_all_iff.mpr fun k ↦ mem_remainderHilbertSubmodule_iff.mp (hz (φ (ψ k)))
  rw [SetLike.mem_coe, mem_remainderHilbertSubmodule_iff]
  filter_upwards [ae_remainderMeasure_of_ae_refMeasure (α := α) (p := p) hφ_ae, hψ_ae, hrel] with
    xy ⟨ht1, ht2⟩ htF hEq
  exact tendsto_nhds_unique htF
    (((ht1.comp hψ_mono.tendsto_atTop).sub (ht2.comp hψ_mono.tendsto_atTop)).congr
      fun k ↦ (hEq k).symm)

/-- For all `α, p : ℝ`, `RemainderHilbertSpace α p` is a complete inner product space
(Hilbert space). -/
theorem completeSpace_remainderHilbertSpace (α p : ℝ) :
    CompleteSpace (RemainderHilbertSpace α p) :=
  (isClosed_remainderHilbertSubmodule α p).completeSpace_coe

private lemma lintegral_ofReal_sq_eq_ofReal_norm_sq {β : Type*} [MeasurableSpace β]
    {μ : Measure β} (F : Lp ℝ 2 μ) :
    ∫⁻ x, ENNReal.ofReal ((F x) ^ 2) ∂μ = ENNReal.ofReal (‖F‖ ^ 2) := by
  have hint : Integrable (fun x ↦ (F x) ^ 2) μ := by
    simpa [RCLike.inner_apply, sq] using L2.integrable_inner (𝕜 := ℝ) F F
  have hnorm : ∫ x, (F x) ^ 2 ∂μ = ‖F‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, sq]
  rw [← hnorm, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]

private lemma memLp_two_of_lintegral_sq_lt_top {β : Type*} [MeasurableSpace β] {μ : Measure β}
    {g : β → ℝ} (hg : Measurable g) (hfin : ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μ < ⊤) :
    MemLp g 2 μ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    hg.aestronglyMeasurable]
  have heq : (fun x ↦ ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal) = fun x ↦ ENNReal.ofReal ((g x) ^ 2) := by
    ext x
    rw [ENNReal.toReal_ofNat, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
  rwa [heq]

/-- Construct an element of `RemainderHilbertSpace α p` from a measurable function `u` in
`L²(refMeasure α)` with finite remainder form `remainderForm α p u < ⊤`. -/
noncomputable def mkRemainderHilbert {α p : ℝ} {u : ℝ → ℝ} (hu : Measurable u)
    (hmem : MemLp u 2 (refMeasure α)) (hfin : remainderForm α p u < ⊤) :
    RemainderHilbertSpace α p := by
  have hmem₂ : MemLp (fun xy : ℝ × ℝ ↦ u xy.1 - u xy.2) 2 (remainderMeasure α p) :=
    memLp_two_of_lintegral_sq_lt_top ((hu.comp measurable_fst).sub (hu.comp measurable_snd))
      (by rwa [lintegral_remainderMeasure_sq_eq hu])
  refine ⟨WithLp.toLp 2 (hmem.toLp u, hmem₂.toLp (fun xy ↦ u xy.1 - u xy.2)), ?_⟩
  rw [mem_remainderHilbertSubmodule_iff]
  filter_upwards [ae_remainderMeasure_of_ae_refMeasure (α := α) (p := p) hmem.coeFn_toLp,
    hmem₂.coeFn_toLp] with xy ⟨hx1, hx2⟩ hxy
  change hmem₂.toLp (fun xy ↦ u xy.1 - u xy.2) xy = hmem.toLp u xy.1 - hmem.toLp u xy.2
  rw [hxy, hx1, hx2]

/-- The first coordinate of `mkRemainderHilbert` agrees `refMeasure α`-a.e. with `u`. -/
theorem mkRemainderHilbert_fst_ae {α p : ℝ} {u : ℝ → ℝ} (hu : Measurable u)
    (hmem : MemLp u 2 (refMeasure α)) (hfin : remainderForm α p u < ⊤) :
    (WithLp.ofLp (mkRemainderHilbert hu hmem hfin : ambientProductSpace α p)).1 =ᵐ[refMeasure α]
      u :=
  hmem.coeFn_toLp

/-- The second coordinate of `mkRemainderHilbert` agrees `remainderMeasure α p`-a.e. with
`(x, y) ↦ u x - u y`. -/
theorem mkRemainderHilbert_snd_ae {α p : ℝ} {u : ℝ → ℝ} (hu : Measurable u)
    (hmem : MemLp u 2 (refMeasure α)) (hfin : remainderForm α p u < ⊤) :
    (WithLp.ofLp (mkRemainderHilbert hu hmem hfin : ambientProductSpace α p)).2
      =ᵐ[remainderMeasure α p] fun xy ↦ u xy.1 - u xy.2 := by
  filter_upwards [mem_remainderHilbertSubmodule_iff.mp (mkRemainderHilbert hu hmem hfin).2,
    ae_remainderMeasure_of_ae_refMeasure (α := α) (p := p)
      (mkRemainderHilbert_fst_ae hu hmem hfin)] with xy hrel ⟨hx1, hx2⟩
  rw [hrel, hx1, hx2]

/-- Norm-squared formula `‖u‖_{α, p}^2 = ∫ u^2 dμ + R_{α, p}(u)` for `mkRemainderHilbert`. -/
theorem norm_sq_mkRemainderHilbert {α p : ℝ} {u : ℝ → ℝ} (hu : Measurable u)
    (hmem : MemLp u 2 (refMeasure α)) (hfin : remainderForm α p u < ⊤) :
    ‖mkRemainderHilbert hu hmem hfin‖ ^ 2 =
      (∫ x, (u x) ^ 2 ∂(refMeasure α)) + (remainderForm α p u).toReal := by
  set z := mkRemainderHilbert hu hmem hfin
  have h1 : ‖(WithLp.ofLp (z : ambientProductSpace α p)).1‖ ^ 2 =
      ∫ x, (u x) ^ 2 ∂(refMeasure α) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae <| (mkRemainderHilbert_fst_ae hu hmem hfin).mono fun x hx ↦ by
      dsimp only [z]; rw [RCLike.inner_apply, conj_trivial, hx, sq]
  have h2 : ‖(WithLp.ofLp (z : ambientProductSpace α p)).2‖ ^ 2 = (remainderForm α p u).toReal := by
    have hlin : ENNReal.ofReal (‖(WithLp.ofLp (z : ambientProductSpace α p)).2‖ ^ 2) =
        remainderForm α p u := by
      rw [← lintegral_ofReal_sq_eq_ofReal_norm_sq, ← lintegral_remainderMeasure_sq_eq hu]
      exact lintegral_congr_ae ((mkRemainderHilbert_snd_ae hu hmem hfin).mono fun _ h ↦ by
        dsimp only [z]; rw [h])
    rw [← hlin, ENNReal.toReal_ofReal (sq_nonneg _)]
  calc ‖z‖ ^ 2 = ‖(WithLp.ofLp (z : ambientProductSpace α p)).1‖ ^ 2 +
        ‖(WithLp.ofLp (z : ambientProductSpace α p)).2‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 _
    _ = (∫ x, (u x) ^ 2 ∂(refMeasure α)) + (remainderForm α p u).toReal := by rw [h1, h2]

/-- Explicit inner product formula on `RemainderHilbertSpace α p` for measurable functions
`u₁, u₂ ∈ L^2(refMeasure α)` with finite remainder form: the sum of their `L^2(refMeasure α)`
inner product and their difference `L^2(remainderMeasure α p)` inner product. -/
theorem inner_mkRemainderHilbert {α p : ℝ} {u₁ u₂ : ℝ → ℝ}
    (hu₁ : Measurable u₁) (hmem₁ : MemLp u₁ 2 (refMeasure α)) (hfin₁ : remainderForm α p u₁ < ⊤)
    (hu₂ : Measurable u₂) (hmem₂ : MemLp u₂ 2 (refMeasure α)) (hfin₂ : remainderForm α p u₂ < ⊤) :
    inner ℝ (mkRemainderHilbert hu₁ hmem₁ hfin₁) (mkRemainderHilbert hu₂ hmem₂ hfin₂) =
      (∫ x, u₁ x * u₂ x ∂(refMeasure α)) +
        ∫ xy, (u₁ xy.1 - u₁ xy.2) * (u₂ xy.1 - u₂ xy.2) ∂(remainderMeasure α p) := by
  change ⟪(mkRemainderHilbert hu₁ hmem₁ hfin₁ : ambientProductSpace α p),
      (mkRemainderHilbert hu₂ hmem₂ hfin₂ : ambientProductSpace α p)⟫_ℝ = _
  rw [WithLp.prod_inner_apply, L2.inner_def, L2.inner_def]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [mkRemainderHilbert_fst_ae hu₁ hmem₁ hfin₁,
      mkRemainderHilbert_fst_ae hu₂ hmem₂ hfin₂] with x hx₁ hx₂
    rw [RCLike.inner_apply, conj_trivial, hx₁, hx₂, mul_comm]
  · refine integral_congr_ae ?_
    filter_upwards [mkRemainderHilbert_snd_ae hu₁ hmem₁ hfin₁,
      mkRemainderHilbert_snd_ae hu₂ hmem₂ hfin₂] with xy hxy₁ hxy₂
    rw [RCLike.inner_apply, conj_trivial, hxy₁, hxy₂, mul_comm]

/-- The constant function `1` as an element of `RemainderHilbertSpace α p` for `0 < α`. -/
noncomputable def constOneHilbert {α p : ℝ} (hα₀ : 0 < α) : RemainderHilbertSpace α p :=
  have : IsFiniteMeasure (refMeasure α) := isFiniteMeasure_refMeasure hα₀
  mkRemainderHilbert measurable_const (memLp_const (1 : ℝ)) (by simp)

/-- The first coordinate of `constOneHilbert` equals `1` `refMeasure α`-a.e. -/
theorem constOneHilbert_fst_ae {α p : ℝ} (hα₀ : 0 < α) :
    (WithLp.ofLp (constOneHilbert (p := p) hα₀ : ambientProductSpace α p)).1
      =ᵐ[refMeasure α] fun _ ↦ (1 : ℝ) :=
  have : IsFiniteMeasure (refMeasure α) := isFiniteMeasure_refMeasure hα₀
  mkRemainderHilbert_fst_ae measurable_const (memLp_const (1 : ℝ)) (by simp)

/-- The second coordinate of `constOneHilbert` is identically `0` in `L²(remainderMeasure α p)`. -/
theorem constOneHilbert_snd {α p : ℝ} (hα₀ : 0 < α) :
    (WithLp.ofLp (constOneHilbert (p := p) hα₀ : ambientProductSpace α p)).2 = 0 := by
  have : IsFiniteMeasure (refMeasure α) := isFiniteMeasure_refMeasure hα₀
  apply Lp.ext
  filter_upwards [mkRemainderHilbert_snd_ae (α := α) (p := p) measurable_const
    (memLp_const (1 : ℝ)) (by simp), Lp.coeFn_zero ℝ 2 (remainderMeasure α p)] with xy h1 h2
  change (WithLp.ofLp (mkRemainderHilbert measurable_const (memLp_const (1 : ℝ))
    (by simp : remainderForm α p (fun _ ↦ 1) < ⊤) : ambientProductSpace α p)).2 xy =
    (0 : Lp ℝ 2 (remainderMeasure α p)) xy
  rw [h1, h2]; simp

/-- The tent cutoff `tentCutoff n` (`2 ≤ n`) as an element of `RemainderHilbertSpace α p`. -/
noncomputable def tentCutoffHilbert {α p : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p)
    {n : ℕ} (hn : 2 ≤ n) : RemainderHilbertSpace α p :=
  have : IsFiniteMeasure (refMeasure α) := isFiniteMeasure_refMeasure hα₀
  mkRemainderHilbert (isCompactlySupportedContinuousOn_tentCutoff hn).measurable
    (MemLp.of_bound (isCompactlySupportedContinuousOn_tentCutoff hn).measurable.aestronglyMeasurable
      1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (tentCutoff_nonneg n x)]
        exact tentCutoff_le_one n x))
    (remainderForm_tentCutoff_lt_top hα₀ hα₂ hp hn)

/-- The first coordinate of `tentCutoffHilbert` agrees `refMeasure α`-a.e. with `tentCutoff n`. -/
theorem tentCutoffHilbert_fst_ae {α p : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p)
    {n : ℕ} (hn : 2 ≤ n) :
    (WithLp.ofLp (tentCutoffHilbert hα₀ hα₂ hp hn : ambientProductSpace α p)).1
      =ᵐ[refMeasure α] tentCutoff n := by
  have : IsFiniteMeasure (refMeasure α) := isFiniteMeasure_refMeasure hα₀
  exact mkRemainderHilbert_fst_ae (isCompactlySupportedContinuousOn_tentCutoff hn).measurable _
    (remainderForm_tentCutoff_lt_top hα₀ hα₂ hp hn)

/-- Uniform norm bound on `tentCutoffHilbert` for `n ≥ 2` in `RemainderHilbertSpace α p`. -/
theorem norm_tentCutoffHilbert_bdd {α p : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (hn : 2 ≤ n), ‖tentCutoffHilbert hα₀ hα₂ hp hn‖ ≤ B := by
  have : IsFiniteMeasure (refMeasure α) := isFiniteMeasure_refMeasure hα₀
  obtain ⟨C, hC0, hC⟩ := exists_remainderForm_tentCutoff_le hα₀ hα₂ hp
  refine ⟨Real.sqrt (((refMeasure α) univ).toReal + C), Real.sqrt_nonneg _, fun n hn ↦ ?_⟩
  rw [Real.le_sqrt (norm_nonneg _) (add_nonneg ENNReal.toReal_nonneg hC0),
    tentCutoffHilbert, norm_sq_mkRemainderHilbert]
  refine add_le_add ?_ ?_
  · calc ∫ x, (tentCutoff n x) ^ 2 ∂(refMeasure α)
        ≤ ∫ _, (1 : ℝ) ∂(refMeasure α) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 1)
            (ae_of_all _ fun x ↦ by nlinarith [tentCutoff_nonneg n x, tentCutoff_le_one n x])
      _ = ((refMeasure α) univ).toReal := by simp [Measure.real]
  · rw [← ENNReal.toReal_ofReal hC0]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hC n hn)

/-- Strong convergence in `L²(refMeasure α)` of `tentCutoffHilbert (n + 2)` to
`constOneHilbert`. -/
theorem tendsto_fst_tentCutoffHilbert {α p : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hp : 1 < p) :
    Tendsto
      (fun n : ℕ ↦
        (WithLp.ofLp (tentCutoffHilbert hα₀ hα₂ hp (Nat.le_add_left 2 n) :
          ambientProductSpace α p)).1)
      atTop (𝓝 (WithLp.ofLp (constOneHilbert (p := p) hα₀ : ambientProductSpace α p)).1) := by
  have : IsFiniteMeasure (refMeasure α) := isFiniteMeasure_refMeasure hα₀
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto
      (fun n : ℕ ↦ ‖(WithLp.ofLp (tentCutoffHilbert hα₀ hα₂ hp (Nat.le_add_left 2 n) :
          ambientProductSpace α p)).1 -
        (WithLp.ofLp (constOneHilbert (p := p) hα₀ : ambientProductSpace α p)).1‖ ^ 2)
      atTop (𝓝 0) := by
    have heq : ∀ n : ℕ,
        ‖(WithLp.ofLp (tentCutoffHilbert hα₀ hα₂ hp (Nat.le_add_left 2 n) :
            ambientProductSpace α p)).1 -
          (WithLp.ofLp (constOneHilbert (p := p) hα₀ : ambientProductSpace α p)).1‖ ^ 2 =
        ∫ x, (tentCutoff (n + 2) x - 1) ^ 2 ∂(refMeasure α) := fun n ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
          (WithLp.ofLp (tentCutoffHilbert hα₀ hα₂ hp (Nat.le_add_left 2 n) :
            ambientProductSpace α p)).1
          (WithLp.ofLp (constOneHilbert (p := p) hα₀ : ambientProductSpace α p)).1,
        tentCutoffHilbert_fst_ae hα₀ hα₂ hp (Nat.le_add_left 2 n),
        constOneHilbert_fst_ae (p := p) hα₀] with x hsub htn h1
      rw [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, htn, h1, sq]
    simp_rw [heq]
    have h0 : (0 : ℝ) = ∫ _, (0 : ℝ) ∂(refMeasure α) := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (((isCompactlySupportedContinuousOn_tentCutoff
        (Nat.le_add_left 2 n)).measurable.sub measurable_const).pow_const 2).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [tentCutoff_nonneg (n + 2) x, tentCutoff_le_one (n + 2) x]) ?_
    rw [ae_iff_refMeasure]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa using (((tendsto_tentCutoff_one hx).comp (tendsto_add_atTop_nat 2)).sub_const 1).pow 2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- For any element `z` of `RemainderHilbertSpace α p` whose first coordinate agrees
`refMeasure α`-a.e. with a measurable function `f`, `remainderForm α p f` equals
`ENNReal.ofReal (‖z.2‖^2)`. -/
theorem remainderForm_eq_ofReal_norm_snd_sq {α p : ℝ} (z : RemainderHilbertSpace α p)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hae : (WithLp.ofLp (z : ambientProductSpace α p)).1 =ᵐ[refMeasure α] f) :
    remainderForm α p f = ENNReal.ofReal (‖(WithLp.ofLp (z : ambientProductSpace α p)).2‖ ^ 2) := by
  rw [← lintegral_remainderMeasure_sq_eq hf, ← lintegral_ofReal_sq_eq_ofReal_norm_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [mem_remainderHilbertSubmodule_iff.mp z.2,
    ae_remainderMeasure_of_ae_refMeasure (p := p) hae] with xy hrel ⟨hx1, hx2⟩
  rw [hrel, hx1, hx2]

/-- Any measurable representative `f` of `z : RemainderHilbertSpace α p` has finite
`remainderForm`. -/
theorem remainderForm_lt_top_of_ae_fst {α p : ℝ} (z : RemainderHilbertSpace α p)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hae : (WithLp.ofLp (z : ambientProductSpace α p)).1 =ᵐ[refMeasure α] f) :
    remainderForm α p f < ⊤ := by
  rw [remainderForm_eq_ofReal_norm_snd_sq z hf hae]; exact ENNReal.ofReal_lt_top

/-- For any measurable representative `f` of `z : RemainderHilbertSpace α p`,
`(remainderForm α p f).toReal = ‖z.2‖^2`. -/
theorem remainderForm_eq_norm_snd_sq {α p : ℝ} (z : RemainderHilbertSpace α p)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hae : (WithLp.ofLp (z : ambientProductSpace α p)).1 =ᵐ[refMeasure α] f) :
    (remainderForm α p f).toReal = ‖(WithLp.ofLp (z : ambientProductSpace α p)).2‖ ^ 2 := by
  rw [remainderForm_eq_ofReal_norm_snd_sq z hf hae, ENNReal.toReal_ofReal (sq_nonneg _)]

/-- Upper bound `(remainderForm α p f).toReal ≤ ‖z - constOneHilbert hα₀‖ ^ 2` for any measurable
representative `f` of `z : RemainderHilbertSpace α p`. -/
theorem remainderForm_le_norm_sub_constOneHilbert_sq {α p : ℝ} (hα₀ : 0 < α)
    (z : RemainderHilbertSpace α p) {f : ℝ → ℝ} (hf : Measurable f)
    (hae : (WithLp.ofLp (z : ambientProductSpace α p)).1 =ᵐ[refMeasure α] f) :
    (remainderForm α p f).toReal ≤ ‖z - constOneHilbert (p := p) hα₀‖ ^ 2 := by
  rw [remainderForm_eq_norm_snd_sq z hf hae]
  have hsnd : (WithLp.ofLp ((z - constOneHilbert (p := p) hα₀ : RemainderHilbertSpace α p) :
      ambientProductSpace α p)).2 = (WithLp.ofLp (z : ambientProductSpace α p)).2 := by
    change (WithLp.ofLp (z : ambientProductSpace α p)).2 -
        (WithLp.ofLp (constOneHilbert (p := p) hα₀ : ambientProductSpace α p)).2 = _
    rw [constOneHilbert_snd hα₀, sub_zero]
  have hprod : ‖z - constOneHilbert (p := p) hα₀‖ ^ 2 =
      ‖(WithLp.ofLp ((z - constOneHilbert (p := p) hα₀ : RemainderHilbertSpace α p) :
        ambientProductSpace α p)).1‖ ^ 2 +
      ‖(WithLp.ofLp ((z - constOneHilbert (p := p) hα₀ : RemainderHilbertSpace α p) :
        ambientProductSpace α p)).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  rw [hprod, hsnd]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Finite linear combinations in `RemainderHilbertSpace α p` agree `refMeasure α`-a.e. on their
first coordinate with the corresponding pointwise linear combination. -/
theorem fst_sum_smul_ae {α p : ℝ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (z : ι → RemainderHilbertSpace α p) (f : ι → ℝ → ℝ)
    (hae : ∀ i ∈ s, (WithLp.ofLp (z i : ambientProductSpace α p)).1 =ᵐ[refMeasure α] f i) :
    (WithLp.ofLp ((∑ i ∈ s, c i • z i : RemainderHilbertSpace α p) :
        ambientProductSpace α p)).1 =ᵐ[refMeasure α] fun x ↦ ∑ i ∈ s, c i * f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 (refMeasure α)] with x hx
    simpa using hx
  | insert a s ha ih =>
    have hprev := ih fun i hi ↦ hae i (Finset.mem_insert_of_mem hi)
    have hsmul := Lp.coeFn_smul (c a) (WithLp.ofLp (z a : ambientProductSpace α p)).1
    have hadd := Lp.coeFn_add (c a • (WithLp.ofLp (z a : ambientProductSpace α p)).1)
      (WithLp.ofLp ((∑ i ∈ s, c i • z i : RemainderHilbertSpace α p) : ambientProductSpace α p)).1
    filter_upwards [hadd, hsmul, hae a (Finset.mem_insert_self a s), hprev] with
      x hxadd hxsmul hxa hxs
    have hcast : (WithLp.ofLp ((∑ i ∈ insert a s, c i • z i : RemainderHilbertSpace α p) :
        ambientProductSpace α p)).1 =
        c a • (WithLp.ofLp (z a : ambientProductSpace α p)).1 +
        (WithLp.ofLp ((∑ i ∈ s, c i • z i : RemainderHilbertSpace α p) :
          ambientProductSpace α p)).1 := by
      rw [Finset.sum_insert ha]; rfl
    rw [hcast, hxadd, Pi.add_apply, hxsmul, Pi.smul_apply, smul_eq_mul, hxa, hxs,
      Finset.sum_insert ha]

end Papers.arxiv_2608_24389
