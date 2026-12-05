module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Sweeney, "Optimizer Memory Makes
   Shuffle Order a First-Order Source of Fine-Tuning Noise", arXiv:2606.29554 (v1),
   https://arxiv.org/abs/2606.29554. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full-$v$ AdamW Tangent Recursion and Replay Expansions

Formalization of the smooth-region lifted-state AdamW replay expansion
(`thm:fixed-clock-singularity`, AdamW paragraph) and the full-$v$ AdamW tangent recursion
(`app:fullv-tangent`) of John Sweeney,
*Optimizer Memory Makes Shuffle Order a First-Order Source of Fine-Tuning Noise*
(`arXiv:2606.29554v1`). The backward-sensitivity costate recursion and frozen-$P$
specialization (`app:costate`, `prop:second-order-transport`) live in
`Papers.arxiv_2606_29554.CostateDuality`.

## Main declarations

- `Papers.arxiv_2606_29554.adamWPrecondCoord` and
  `Papers.arxiv_2606_29554.adamWPrecondDerivCoord`: Coordinatewise AdamW diagonal
  preconditioner `R_t(v)_i` and its derivative `r'_{t,i}(v_i)` (`appendix/A_proofs.tex:211,231`),
  with exact derivative (`adamWPrecond_hasDerivAt`) and smooth-region Taylor remainder bound
  (`adamWPrecondCoord_taylor_bound`).
- `Papers.arxiv_2606_29554.frozenAdamWMom`, `Papers.arxiv_2606_29554.frozenAdamWSecondMom`,
  and `Papers.arxiv_2606_29554.frozenAdamWDisp`: Frozen-gradient full AdamW replay
  `(m_t^0, v_t^0)` and first parameter coefficient `x_t` (`appendix/A_proofs.tex:215-221`).
- `Papers.arxiv_2606_29554.fullVTangentDisp`,
  `Papers.arxiv_2606_29554.adamW_lifted_first_order_expansion`,
  `Papers.arxiv_2606_29554.adamW_lifted_first_order_readout_contrast`, and
  `Papers.arxiv_2606_29554.fullv_second_order_residual_expansion`: Full-$v$ AdamW tangent
  recursion `z_t` (`appendix/A_proofs.tex:224-237`), `O(\eta^2)` lifted AdamW first-order
  replay expansion and readout contrast (`sections/02_setup.tex:49,54,63-75`), and
  `O(\eta^3)` second-order residual expansion
  `\langle g_E, \theta_K^{\mathrm{live}}(w) - \theta_K^{\mathrm{FG}}(w) \rangle =`
  `\eta^2 \langle g_E, z_K(w) \rangle + O(\eta^3)` (`appendix/A_proofs.tex:240`).

## Source correspondence

- `sections/02_setup.tex`: , ,
  , and the AdamW replay paragraph (`lines 63-75`).
- `appendix/A_proofs.tex`:  (`lines 203-242`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29554

open Asymptotics Filter Finset Metric Topology

section HadamardAndPreconditioner

/-- Coordinatewise Hadamard product `x \odot y` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def hadamardProd {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => x i * y i)

@[simp]
theorem hadamardProd_apply {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hadamardProd x y i = x i * y i := by
  simp [hadamardProd]

theorem hadamardProd_comm {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardProd x y = hadamardProd y x := by ext i; simp [mul_comm]

theorem hadamardProd_assoc {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamardProd (hadamardProd x y) z = hadamardProd x (hadamardProd y z) := by
  ext i; simp [mul_assoc]

theorem hadamardProd_add_left {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamardProd (x + y) z = hadamardProd x z + hadamardProd y z := by ext i; simp [add_mul]

theorem hadamardProd_add_right {d : ℕ} (x y z : EuclideanSpace ℝ (Fin d)) :
    hadamardProd x (y + z) = hadamardProd x y + hadamardProd x z := by ext i; simp [mul_add]

theorem hadamardProd_smul_left {d : ℕ} (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardProd (a • x) y = a • hadamardProd x y := by ext i; simp [mul_assoc]

theorem hadamardProd_smul_right {d : ℕ} (a : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    hadamardProd x (a • y) = a • hadamardProd x y := by ext i; simp [mul_left_comm]

@[simp]
theorem hadamardProd_zero_left {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    hadamardProd 0 x = 0 := by ext i; simp

@[simp]
theorem hadamardProd_zero_right {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    hadamardProd x 0 = 0 := by ext i; simp

/-- Self-adjointness of diagonal Hadamard multiplication with respect to the Euclidean inner
product: `\langle a \odot x, y \rangle = \langle x, a \odot y \rangle`. -/
theorem inner_hadamardProd_left {d : ℕ} (a x y : EuclideanSpace ℝ (Fin d)) :
    @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (hadamardProd a x) y =
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x (hadamardProd a y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  change y i * (a i * x i) = (a i * y i) * x i; ring

/-- Submultiplicativity of the Euclidean norm under coordinatewise Hadamard product:
`\|x \odot y\| \le \|x\| \|y\|`. -/
theorem norm_hadamardProd_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hadamardProd x y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg x) (norm_nonneg y)),
    EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin d, (hadamardProd x y i) ^ 2
      = ∑ i : Fin d, (x i) ^ 2 * (y i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by simp [mul_pow]
    _ ≤ ∑ i : Fin d, (∑ j : Fin d, (x j) ^ 2) * (y i) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)) (sq_nonneg _)
    _ = (∑ j : Fin d, (x j) ^ 2) * ∑ i : Fin d, (y i) ^ 2 := by rw [← Finset.mul_sum]

/-- First-moment AdamW bias-correction denominator `b_{t+1} = 1 - \beta_1^{s + t + 1}` at
`0`-indexed step `t` (`appendix/A_proofs.tex:207`). -/
def adamWBeta1Denom (s t : ℕ) (β₁ : ℝ) : ℝ := 1 - β₁ ^ (s + t + 1)

theorem adamWBeta1Denom_def (s t : ℕ) (β₁ : ℝ) :
    adamWBeta1Denom s t β₁ = 1 - β₁ ^ (s + t + 1) := by rfl

/-- Second-moment AdamW bias-correction denominator `c_{t+1} = 1 - \beta_2^{s + t + 1}` at
`0`-indexed step `t` (`appendix/A_proofs.tex:207`). -/
def adamWBeta2Denom (s t : ℕ) (β₂ : ℝ) : ℝ := 1 - β₂ ^ (s + t + 1)

theorem adamWBeta2Denom_def (s t : ℕ) (β₂ : ℝ) :
    adamWBeta2Denom s t β₂ = 1 - β₂ ^ (s + t + 1) := by rfl

theorem adamWBeta1Denom_pos {s t : ℕ} {β₁ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) :
    0 < adamWBeta1Denom s t β₁ := sub_pos.mpr (pow_lt_one₀ hβ₁0 hβ₁1 (by omega))

theorem adamWBeta2Denom_pos {s t : ℕ} {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) :
    0 < adamWBeta2Denom s t β₂ := sub_pos.mpr (pow_lt_one₀ hβ₂0 hβ₂1 (by omega))

/-- Coordinatewise AdamW diagonal preconditioner entry
`R(v) = \frac{1}{b (\sqrt{v / c} + \epsilon)}` (`appendix/A_proofs.tex:211`). -/
noncomputable def adamWPrecondCoord (b c ε v : ℝ) : ℝ := 1 / (b * (Real.sqrt (v / c) + ε))

theorem adamWPrecondCoord_def (b c ε v : ℝ) :
    adamWPrecondCoord b c ε v = 1 / (b * (Real.sqrt (v / c) + ε)) := by rfl

/-- Derivative of the coordinatewise AdamW diagonal preconditioner entry
`r'(v) = -\frac{1}{2 b c \sqrt{v / c} (\sqrt{v / c} + \epsilon)^2}`
(`appendix/A_proofs.tex:231`). -/
noncomputable def adamWPrecondDerivCoord (b c ε v : ℝ) : ℝ :=
  -1 / (2 * b * c * Real.sqrt (v / c) * (Real.sqrt (v / c) + ε) ^ 2)

theorem adamWPrecondDerivCoord_def (b c ε v : ℝ) :
    adamWPrecondDerivCoord b c ε v =
      -1 / (2 * b * c * Real.sqrt (v / c) * (Real.sqrt (v / c) + ε) ^ 2) := by rfl

/-- Exact derivative of `adamWPrecondCoord b c ε` on the positive second-moment region `v > 0`
(`appendix/A_proofs.tex:231`). -/
theorem adamWPrecond_hasDerivAt {b c ε v : ℝ} (hv : 0 < v) (hb : b ≠ 0) (hc : 0 < c)
    (hε : 0 ≤ ε) :
    HasDerivAt (adamWPrecondCoord b c ε) (adamWPrecondDerivCoord b c ε v) v := by
  have hvc : 0 < v / c := div_pos hv hc
  have hs_pos : 0 < Real.sqrt (v / c) + ε := by linarith [Real.sqrt_pos.mpr hvc]
  have hdiv : HasDerivAt (fun x : ℝ => x / c) (1 / c) v := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id v).mul_const (1 / c)
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (x / c))
      (1 / (2 * Real.sqrt (v / c)) * (1 / c)) v :=
    (Real.hasDerivAt_sqrt hvc.ne').comp v hdiv
  have hinv := ((hsqrt.add_const ε).const_mul b).inv (mul_ne_zero hb hs_pos.ne')
  have heq_fn : (fun y : ℝ => b * (Real.sqrt (y / c) + ε))⁻¹ = adamWPrecondCoord b c ε := by
    ext x; simp [adamWPrecondCoord, one_div]
  have heq_deriv : -(b * (1 / (2 * Real.sqrt (v / c)) * (1 / c))) /
      (b * (Real.sqrt (v / c) + ε)) ^ 2 = adamWPrecondDerivCoord b c ε v := by
    unfold adamWPrecondDerivCoord
    have := (Real.sqrt_pos.mpr hvc).ne'; have := hc.ne'; have := hs_pos.ne'; field_simp
  rwa [heq_fn, heq_deriv] at hinv

/-- `deriv` form of `adamWPrecond_hasDerivAt`. -/
theorem adamWPrecond_deriv {b c ε v : ℝ} (hv : 0 < v) (hb : b ≠ 0) (hc : 0 < c)
    (hε : 0 ≤ ε) :
    deriv (adamWPrecondCoord b c ε) v = adamWPrecondDerivCoord b c ε v :=
  (adamWPrecond_hasDerivAt hv hb hc hε).deriv

/-- Uniform quadratic Taylor remainder bound for `adamWPrecondCoord` when `v₀ / c ≥ δ > 0`
and `v₁ / c ≥ δ > 0`. -/
theorem adamWPrecondCoord_taylor_bound {b c ε δ v₀ v₁ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hv₀ : δ ≤ v₀ / c) (hv₁ : δ ≤ v₁ / c) :
    |adamWPrecondCoord b c ε v₁ - adamWPrecondCoord b c ε v₀ -
        adamWPrecondDerivCoord b c ε v₀ * (v₁ - v₀)| ≤
      (3 / (8 * b * c ^ 2 * δ ^ 2 * Real.sqrt δ)) * (v₁ - v₀) ^ 2 := by
  let r₀ := Real.sqrt (v₀ / c)
  let r₁ := Real.sqrt (v₁ / c)
  let s₀ := r₀ + ε
  let s₁ := r₁ + ε
  have hsrt : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
  have hr₀_ge : Real.sqrt δ ≤ r₀ := Real.sqrt_le_sqrt hv₀
  have hr₁_ge : Real.sqrt δ ≤ r₁ := Real.sqrt_le_sqrt hv₁
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hsrt hr₀_ge
  have hs₀_ge : Real.sqrt δ ≤ s₀ := by dsimp [s₀]; linarith
  have hs₁_ge : Real.sqrt δ ≤ s₁ := by dsimp [s₁]; linarith
  have hr_diff_sq : (v₁ - v₀) / c = (r₁ - r₀) * (r₁ + r₀) := by
    rw [sub_div, ← Real.sq_sqrt (le_trans hδ.le hv₁), ← Real.sq_sqrt (le_trans hδ.le hv₀)]; ring
  have hid : adamWPrecondCoord b c ε v₁ - adamWPrecondCoord b c ε v₀ -
      adamWPrecondDerivCoord b c ε v₀ * (v₁ - v₀) =
      (r₁ - r₀) ^ 2 / (2 * b * r₀ * s₀ ^ 2) + (r₁ - r₀) ^ 2 / (b * s₀ ^ 2 * s₁) := by
    unfold adamWPrecondCoord adamWPrecondDerivCoord
    have hb0 := hb.ne'; have hc0 := hc.ne'; have hr0 := hr₀_pos.ne'
    have hv_eq : v₁ - v₀ = c * ((r₁ - r₀) * (r₁ + r₀)) := by rw [← hr_diff_sq]; field_simp
    have hs0' : r₀ + ε ≠ 0 := (lt_of_lt_of_le hsrt hs₀_ge).ne'
    have hs1' : r₁ + ε ≠ 0 := (lt_of_lt_of_le hsrt hs₁_ge).ne'
    rw [hv_eq, show Real.sqrt (v₀ / c) = r₀ from rfl, show Real.sqrt (v₁ / c) = r₁ from rfl]
    change 1 / (b * (r₁ + ε)) - 1 / (b * (r₀ + ε)) -
        -1 / (2 * b * c * r₀ * (r₀ + ε) ^ 2) * (c * ((r₁ - r₀) * (r₁ + r₀))) =
      (r₁ - r₀) ^ 2 / (2 * b * r₀ * (r₀ + ε) ^ 2) +
        (r₁ - r₀) ^ 2 / (b * (r₀ + ε) ^ 2 * (r₁ + ε))
    rw [show r₁ = r₀ + (r₁ - r₀) by ring] at hs1' ⊢
    field_simp; ring
  have hr_sq_le : (r₁ - r₀) ^ 2 ≤ (v₁ - v₀) ^ 2 / (4 * c ^ 2 * δ) := by
    have hsq_ge : 4 * δ ≤ (r₁ + r₀) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) (show 2 * Real.sqrt δ ≤ r₁ + r₀ by linarith) 2
      rw [mul_pow, Real.sq_sqrt hδ.le] at h; linarith
    have hmul : (r₁ - r₀) ^ 2 * (4 * δ) ≤ (v₁ - v₀) ^ 2 / c ^ 2 := by
      have h1 : (r₁ - r₀) ^ 2 * (r₁ + r₀) ^ 2 = (v₁ - v₀) ^ 2 / c ^ 2 := by
        rw [← mul_pow, ← hr_diff_sq, div_pow]
      nlinarith [sq_nonneg (r₁ - r₀)]
    rw [le_div_iff₀ (by positivity)]
    calc (r₁ - r₀) ^ 2 * (4 * c ^ 2 * δ)
        = c ^ 2 * ((r₁ - r₀) ^ 2 * (4 * δ)) := by ring
      _ ≤ c ^ 2 * ((v₁ - v₀) ^ 2 / c ^ 2) := mul_le_mul_of_nonneg_left hmul (sq_nonneg c)
      _ = (v₁ - v₀) ^ 2 := mul_div_cancel₀ _ (pow_ne_zero 2 hc.ne')
  have hδ_s₀ : δ ≤ s₀ ^ 2 := by
    have h := pow_le_pow_left₀ hsrt.le hs₀_ge 2; rwa [Real.sq_sqrt hδ.le] at h
  have hden1 : 2 * b * δ * Real.sqrt δ ≤ 2 * b * r₀ * s₀ ^ 2 := by
    have h1 := mul_le_mul hr₀_ge hδ_s₀ hδ.le (by positivity); nlinarith
  have hden2 : b * δ * Real.sqrt δ ≤ b * s₀ ^ 2 * s₁ := by
    have h2 := mul_le_mul hδ_s₀ hs₁_ge hsrt.le (by positivity); nlinarith
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le hsrt hs₀_ge
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hsrt hs₁_ge
  rw [hid, abs_of_nonneg (by positivity)]
  have ht1 : (r₁ - r₀) ^ 2 / (2 * b * r₀ * s₀ ^ 2) ≤
      ((v₁ - v₀) ^ 2 / (4 * c ^ 2 * δ)) / (2 * b * δ * Real.sqrt δ) :=
    div_le_div₀ (by positivity) hr_sq_le (by positivity) hden1
  have ht2 : (r₁ - r₀) ^ 2 / (b * s₀ ^ 2 * s₁) ≤
      ((v₁ - v₀) ^ 2 / (4 * c ^ 2 * δ)) / (b * δ * Real.sqrt δ) :=
    div_le_div₀ (by positivity) hr_sq_le (by positivity) hden2
  have hb0 := hb.ne'; have hc0 := hc.ne'; have hδ0 := hδ.ne'; have hs0 := hsrt.ne'
  calc (r₁ - r₀) ^ 2 / (2 * b * r₀ * s₀ ^ 2) + (r₁ - r₀) ^ 2 / (b * s₀ ^ 2 * s₁)
      ≤ ((v₁ - v₀) ^ 2 / (4 * c ^ 2 * δ)) / (2 * b * δ * Real.sqrt δ) +
          ((v₁ - v₀) ^ 2 / (4 * c ^ 2 * δ)) / (b * δ * Real.sqrt δ) := add_le_add ht1 ht2
    _ = (3 / (8 * b * c ^ 2 * δ ^ 2 * Real.sqrt δ)) * (v₁ - v₀) ^ 2 := by field_simp; ring

/-- Diagonal AdamW preconditioner vector `R_{t+1}(v)` at `0`-indexed step `t`
(`appendix/A_proofs.tex:211`). -/
noncomputable def adamWPrecondVec {d : ℕ} (s t : ℕ) (β₁ β₂ ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i =>
    adamWPrecondCoord (adamWBeta1Denom s t β₁) (adamWBeta2Denom s t β₂) ε (v i)

/-- Diagonal AdamW preconditioner derivative vector `r'_{t+1}(v)` at `0`-indexed step `t`
(`appendix/A_proofs.tex:231`). -/
noncomputable def adamWPrecondDerivVec {d : ℕ} (s t : ℕ) (β₁ β₂ ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i =>
    adamWPrecondDerivCoord (adamWBeta1Denom s t β₁) (adamWBeta2Denom s t β₂) ε (v i)

@[simp]
theorem adamWPrecondVec_apply {d : ℕ} (s t : ℕ) (β₁ β₂ ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adamWPrecondVec s t β₁ β₂ ε v i =
      adamWPrecondCoord (adamWBeta1Denom s t β₁) (adamWBeta2Denom s t β₂) ε (v i) := by
  simp [adamWPrecondVec]

@[simp]
theorem adamWPrecondDerivVec_apply {d : ℕ} (s t : ℕ) (β₁ β₂ ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adamWPrecondDerivVec s t β₁ β₂ ε v i =
      adamWPrecondDerivCoord (adamWBeta1Denom s t β₁) (adamWBeta2Denom s t β₂) ε (v i) := by
  simp [adamWPrecondDerivVec]

/-- Vector quadratic Taylor bound for `adamWPrecondVec` on the positive de-biased second-moment
region `v / c_{t+1} \ge \delta > 0`. -/
theorem adamWPrecondVec_taylor_bound {d : ℕ} {s t : ℕ} {β₁ β₂ ε δ : ℝ}
    (hb : 0 < adamWBeta1Denom s t β₁) (hc : 0 < adamWBeta2Denom s t β₂)
    (hε : 0 ≤ ε) (hδ : 0 < δ) {v₀ v₁ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ i : Fin d, δ ≤ v₀ i / adamWBeta2Denom s t β₂)
    (hv₁ : ∀ i : Fin d, δ ≤ v₁ i / adamWBeta2Denom s t β₂) :
    ‖adamWPrecondVec s t β₁ β₂ ε v₁ - adamWPrecondVec s t β₁ β₂ ε v₀ -
        hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v₀) (v₁ - v₀)‖ ≤
      (3 / (8 * adamWBeta1Denom s t β₁ * adamWBeta2Denom s t β₂ ^ 2 * δ ^ 2 * Real.sqrt δ)) *
        ‖v₁ - v₀‖ ^ 2 := by
  let C := 3 / (8 * adamWBeta1Denom s t β₁ * adamWBeta2Denom s t β₂ ^ 2 * δ ^ 2 * Real.sqrt δ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (sq_nonneg _)),
    EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin d,
        ((adamWPrecondVec s t β₁ β₂ ε v₁ - adamWPrecondVec s t β₁ β₂ ε v₀ -
          hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v₀) (v₁ - v₀)) i) ^ 2
      ≤ ∑ i : Fin d, (C * (v₁ i - v₀ i) ^ 2) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi := adamWPrecondCoord_taylor_bound hb hc hε hδ (hv₀ i) (hv₁ i)
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [adamWPrecondVec, adamWPrecondDerivVec, hadamardProd, C] using hi) 2
    _ = C ^ 2 * ∑ i : Fin d, ((v₁ i - v₀ i) ^ 2) ^ 2 := by simp_rw [mul_pow, ← Finset.mul_sum]
    _ ≤ C ^ 2 * (∑ i : Fin d, (v₁ i - v₀ i) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => sq_nonneg _)
          (sq_nonneg C)

end HadamardAndPreconditioner

section FullVTangent

variable {Domain : Type*} {d : ℕ}

/-- Frozen-gradient AdamW first-moment buffer `m_t^0` (`appendix/A_proofs.tex:215`). -/
noncomputable def frozenAdamWMom (g : Domain → EuclideanSpace ℝ (Fin d)) (β₁ : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin d)) {K : ℕ} (w : Fin K → Domain) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => m₀
  | t + 1 =>
    if ht : t < K then β₁ • frozenAdamWMom g β₁ m₀ w t + (1 - β₁) • g (w ⟨t, ht⟩)
    else frozenAdamWMom g β₁ m₀ w t

/-- Frozen-gradient AdamW second-moment buffer `v_t^0` (`appendix/A_proofs.tex:216`). -/
noncomputable def frozenAdamWSecondMom (g : Domain → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) {K : ℕ} (w : Fin K → Domain) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => v₀
  | t + 1 =>
    if ht : t < K then
      β₂ • frozenAdamWSecondMom g β₂ v₀ w t +
        (1 - β₂) • hadamardProd (g (w ⟨t, ht⟩)) (g (w ⟨t, ht⟩))
    else frozenAdamWSecondMom g β₂ v₀ w t

/-- Frozen-gradient AdamW first parameter coefficient `x_t` with `x_0 = 0`
(`appendix/A_proofs.tex:220`). -/
noncomputable def frozenAdamWDisp (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    if t < K then
      frozenAdamWDisp g s β₁ β₂ ε lam θ₀ m₀ v₀ w t -
        hadamardProd (adamWPrecondVec s t β₁ β₂ ε (frozenAdamWSecondMom g β₂ v₀ w (t + 1)))
          (frozenAdamWMom g β₁ m₀ w (t + 1)) - lam • θ₀
    else frozenAdamWDisp g s β₁ β₂ ε lam θ₀ m₀ v₀ w t

@[simp]
theorem frozenAdamWMom_zero (g : Domain → EuclideanSpace ℝ (Fin d)) (β₁ : ℝ)
    (m₀ : EuclideanSpace ℝ (Fin d)) {K : ℕ} (w : Fin K → Domain) :
    frozenAdamWMom g β₁ m₀ w 0 = m₀ := by simp [frozenAdamWMom]

@[simp]
theorem frozenAdamWSecondMom_zero (g : Domain → EuclideanSpace ℝ (Fin d)) (β₂ : ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d)) {K : ℕ} (w : Fin K → Domain) :
    frozenAdamWSecondMom g β₂ v₀ w 0 = v₀ := by simp [frozenAdamWSecondMom]

@[simp]
theorem frozenAdamWDisp_zero (g : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    frozenAdamWDisp g s β₁ β₂ ε lam θ₀ m₀ v₀ w 0 = 0 := by simp [frozenAdamWDisp]

theorem frozenAdamWMom_step {g : Domain → EuclideanSpace ℝ (Fin d)} {β₁ : ℝ}
    {m₀ : EuclideanSpace ℝ (Fin d)} {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    frozenAdamWMom g β₁ m₀ w (t + 1) =
      β₁ • frozenAdamWMom g β₁ m₀ w t + (1 - β₁) • g (w ⟨t, ht⟩) := by simp [frozenAdamWMom, ht]

theorem frozenAdamWSecondMom_step {g : Domain → EuclideanSpace ℝ (Fin d)} {β₂ : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin d)} {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    frozenAdamWSecondMom g β₂ v₀ w (t + 1) =
      β₂ • frozenAdamWSecondMom g β₂ v₀ w t +
        (1 - β₂) • hadamardProd (g (w ⟨t, ht⟩)) (g (w ⟨t, ht⟩)) := by
  simp [frozenAdamWSecondMom, ht]

theorem frozenAdamWDisp_step {g : Domain → EuclideanSpace ℝ (Fin d)}
    {s : ℕ} {β₁ β₂ ε lam : ℝ} {θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d)}
    {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    frozenAdamWDisp g s β₁ β₂ ε lam θ₀ m₀ v₀ w (t + 1) =
      frozenAdamWDisp g s β₁ β₂ ε lam θ₀ m₀ v₀ w t -
        hadamardProd (adamWPrecondVec s t β₁ β₂ ε (frozenAdamWSecondMom g β₂ v₀ w (t + 1)))
          (frozenAdamWMom g β₁ m₀ w (t + 1)) - lam • θ₀ := by simp [frozenAdamWDisp, ht]

/-- First-order gradient tangent `\dot{g}_{t+1} = H_{D_{t+1}} x_t` (`appendix/A_proofs.tex:225`). -/
noncomputable def fullVTangentGrad (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (t : Fin K) : EuclideanSpace ℝ (Fin d) :=
  H (w t) (frozenAdamWDisp g s β₁ β₂ ε lam θ₀ m₀ v₀ w t.1)

/-- Full-$v$ AdamW first-moment tangent `\dot{m}_t` with `\dot{m}_0 = 0`
(`appendix/A_proofs.tex:226`). -/
noncomputable def fullVTangentMom (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    if ht : t < K then
      β₁ • fullVTangentMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t +
        (1 - β₁) • fullVTangentGrad g H s β₁ β₂ ε lam θ₀ m₀ v₀ w ⟨t, ht⟩
    else fullVTangentMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t

/-- Full-$v$ AdamW second-moment tangent `\dot{v}_t` with `\dot{v}_0 = 0`
(`appendix/A_proofs.tex:227`). -/
noncomputable def fullVTangentSecondMom (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    if ht : t < K then
      β₂ • fullVTangentSecondMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t +
        (2 * (1 - β₂)) • hadamardProd (g (w ⟨t, ht⟩))
          (fullVTangentGrad g H s β₁ β₂ ε lam θ₀ m₀ v₀ w ⟨t, ht⟩)
    else fullVTangentSecondMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t

/-- Full-$v$ AdamW second-order live residual coefficient `z_t` with `z_0 = 0`
(`appendix/A_proofs.tex:235-236`). -/
noncomputable def fullVTangentDisp (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 =>
    if t < K then
      let vNext := frozenAdamWSecondMom g β₂ v₀ w (t + 1)
      let mNext := frozenAdamWMom g β₁ m₀ w (t + 1)
      let dmNext := fullVTangentMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w (t + 1)
      let dvNext := fullVTangentSecondMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w (t + 1)
      fullVTangentDisp g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t -
        hadamardProd (adamWPrecondVec s t β₁ β₂ ε vNext) dmNext -
        hadamardProd (hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε vNext) dvNext) mNext
    else fullVTangentDisp g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t

@[simp]
theorem fullVTangentMom_zero (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    fullVTangentMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w 0 = 0 := by simp [fullVTangentMom]

@[simp]
theorem fullVTangentSecondMom_zero (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    fullVTangentSecondMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w 0 = 0 := by simp [fullVTangentSecondMom]

@[simp]
theorem fullVTangentDisp_zero (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) :
    fullVTangentDisp g H s β₁ β₂ ε lam θ₀ m₀ v₀ w 0 = 0 := by simp [fullVTangentDisp]

theorem fullVTangentMom_step {g : Domain → EuclideanSpace ℝ (Fin d)}
    {H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {s : ℕ} {β₁ β₂ ε lam : ℝ} {θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d)}
    {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    fullVTangentMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w (t + 1) =
      β₁ • fullVTangentMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t +
        (1 - β₁) • fullVTangentGrad g H s β₁ β₂ ε lam θ₀ m₀ v₀ w ⟨t, ht⟩ := by
  simp [fullVTangentMom, ht]

theorem fullVTangentSecondMom_step {g : Domain → EuclideanSpace ℝ (Fin d)}
    {H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {s : ℕ} {β₁ β₂ ε lam : ℝ} {θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d)}
    {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    fullVTangentSecondMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w (t + 1) =
      β₂ • fullVTangentSecondMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t +
        (2 * (1 - β₂)) • hadamardProd (g (w ⟨t, ht⟩))
          (fullVTangentGrad g H s β₁ β₂ ε lam θ₀ m₀ v₀ w ⟨t, ht⟩) := by
  simp [fullVTangentSecondMom, ht]

theorem fullVTangentDisp_step {g : Domain → EuclideanSpace ℝ (Fin d)}
    {H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    {s : ℕ} {β₁ β₂ ε lam : ℝ} {θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d)}
    {K : ℕ} {w : Fin K → Domain} {t : ℕ} (ht : t < K) :
    fullVTangentDisp g H s β₁ β₂ ε lam θ₀ m₀ v₀ w (t + 1) =
      fullVTangentDisp g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t -
        hadamardProd (adamWPrecondVec s t β₁ β₂ ε (frozenAdamWSecondMom g β₂ v₀ w (t + 1)))
          (fullVTangentMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w (t + 1)) -
        hadamardProd (hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε
            (frozenAdamWSecondMom g β₂ v₀ w (t + 1)))
          (fullVTangentSecondMom g H s β₁ β₂ ε lam θ₀ m₀ v₀ w (t + 1)))
          (frozenAdamWMom g β₁ m₀ w (t + 1)) := by simp [fullVTangentDisp, ht]

@[simp]
theorem fullVTangentGrad_apply (g : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (t : Fin K) :
    fullVTangentGrad g H s β₁ β₂ ε lam θ₀ m₀ v₀ w t =
      H (w t) (frozenAdamWDisp g s β₁ β₂ ε lam θ₀ m₀ v₀ w t.1) := by rfl

/-- Live AdamW state `(m_t^{\mathrm{live}}, v_t^{\mathrm{live}}, \theta_t^{\mathrm{live}})`
along word `w` with step size `\eta` and decoupled weight decay `\lambda`
(`sections/02_setup.tex:66-73`). -/
noncomputable def liveAdamWState
    (gLive : Domain → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s : ℕ)
    (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d)) {K : ℕ}
    (w : Fin K → Domain) (η : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (m₀, v₀, θ₀)
  | t + 1 =>
    if ht : t < K then
      let st := liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η t
      let gt := gLive (w ⟨t, ht⟩) st.2.2
      let mNext := β₁ • st.1 + (1 - β₁) • gt
      let vNext := β₂ • st.2.1 + (1 - β₂) • hadamardProd gt gt
      let θNext := st.2.2 - η • hadamardProd (adamWPrecondVec s t β₁ β₂ ε vNext) mNext -
        (η * lam) • st.2.2
      (mNext, vNext, θNext)
    else liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η t

/-- Full frozen-gradient AdamW parameter replay `\theta_t^{\mathrm{FG}}` evolving `\theta` under
decoupled weight decay with frozen gradients `g_{w_t}(\theta_0)` (`appendix/A_proofs.tex:157`,
`220`). -/
noncomputable def frozenGradAdamWTheta (gFrozen : Domain → EuclideanSpace ℝ (Fin d))
    (s : ℕ) (β₁ β₂ ε lam : ℝ) (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d))
    {K : ℕ} (w : Fin K → Domain) (η : ℝ) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => θ₀
  | t + 1 =>
    if t < K then
      let θPrev := frozenGradAdamWTheta gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w η t
      θPrev - η • hadamardProd (adamWPrecondVec s t β₁ β₂ ε
          (frozenAdamWSecondMom gFrozen β₂ v₀ w (t + 1)))
          (frozenAdamWMom gFrozen β₁ m₀ w (t + 1)) - (η * lam) • θPrev
    else frozenGradAdamWTheta gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w η t

private lemma fullv_step_fg_and_mom_bounds
    {s t : ℕ} {β₁ β₂ ε lam R C_H η₁ A B D : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hR : 0 < R) (hCH : 0 ≤ C_H) (hη₁ : 0 < η₁)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    {θ₀ g₀ : EuclideanSpace ℝ (Fin d)}
    {H_t : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {gL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_tay : ∀ θ, θ ∈ Metric.ball θ₀ R → ‖gL θ - (g₀ + H_t (θ - θ₀))‖ ≤ C_H * ‖θ - θ₀‖ ^ 2)
    {x_t x_next m_t m_next v_next z_t dm_t dm_next : EuclideanSpace ℝ (Fin d)}
    (hx_next : x_next = x_t - hadamardProd (adamWPrecondVec s t β₁ β₂ ε v_next) m_next - lam • θ₀)
    (hm_next : m_next = β₁ • m_t + (1 - β₁) • g₀)
    (hdm_next : dm_next = β₁ • dm_t + (1 - β₁) • H_t x_t)
    {θ_fg θ_live m_live : ℝ → EuclideanSpace ℝ (Fin d)}
    (hind_prev : ∀ η : ℝ, |η| ≤ η₁ →
      ‖θ_fg η - (θ₀ + η • x_t)‖ ≤ A * η ^ 2 ∧ ‖m_live η - (m_t + η • dm_t)‖ ≤ B * η ^ 2 ∧
      ‖(θ_live η - θ_fg η) - η ^ 2 • z_t‖ ≤ D * |η| ^ 3) :
    let L_θ : ℝ := D * η₁ ^ 2 + ‖z_t‖ * η₁ + A * η₁ + ‖x_t‖
    let Q_θ : ℝ := D * η₁ + ‖z_t‖ + A
    let C_g : ℝ := ‖H_t‖ * Q_θ + C_H * L_θ ^ 2
    let L_g : ℝ := C_g * η₁ + ‖H_t x_t‖
    let B' : ℝ := β₁ * B + (1 - β₁) * C_g
    let A' : ℝ := A + |lam| * (A * η₁ + ‖x_t‖)
    0 ≤ L_θ ∧ 0 ≤ C_g ∧ 0 ≤ L_g ∧ 0 ≤ A' ∧ 0 ≤ B' ∧
      ∀ η : ℝ, |η| ≤ min η₁ (R / (2 * (L_θ + 1))) →
        let gt := gL (θ_live η)
        let mL' := β₁ • m_live η + (1 - β₁) • gt
        let θF' := θ_fg η - η • hadamardProd (adamWPrecondVec s t β₁ β₂ ε v_next) m_next -
          (η * lam) • θ_fg η
        ‖gt - (g₀ + η • H_t x_t)‖ ≤ C_g * η ^ 2 ∧ ‖gt - g₀‖ ≤ L_g * |η| ∧
        ‖θF' - (θ₀ + η • x_next)‖ ≤ A' * η ^ 2 ∧ ‖mL' - (m_next + η • dm_next)‖ ≤ B' * η ^ 2 := by
  intro L_θ Q_θ C_g L_g B' A'
  have hL_θ : 0 ≤ L_θ := by dsimp [L_θ]; positivity
  have hQ_θ : 0 ≤ Q_θ := by dsimp [Q_θ]; positivity
  have hC_g : 0 ≤ C_g := by dsimp [C_g]; positivity
  have hL_g : 0 ≤ L_g := by dsimp [L_g]; positivity
  have hA' : 0 ≤ A' := by dsimp [A']; positivity
  have hB' : 0 ≤ B' := add_nonneg (mul_nonneg hβ₁0 hB) (mul_nonneg (sub_nonneg.mpr hβ₁1.le) hC_g)
  refine ⟨hL_θ, hC_g, hL_g, hA', hB', fun η hη => ?_⟩
  have hη1 : |η| ≤ η₁ := le_trans hη (min_le_left _ _)
  have hηR : |η| ≤ R / (2 * (L_θ + 1)) := le_trans hη (min_le_right _ _)
  rcases hind_prev η hη1 with ⟨hfg_t, hm_t, hdiff_t⟩
  have hη2 : η ^ 2 = |η| ^ 2 := (sq_abs η).symm
  have hη3 : |η| * η ^ 2 = |η| ^ 3 := by rw [hη2]; ring
  have hfg_disp : ‖θ_fg η - θ₀‖ ≤ (A * η₁ + ‖x_t‖) * |η| := by
    rw [show θ_fg η - θ₀ = (θ_fg η - (θ₀ + η • x_t)) + η • x_t by abel]
    calc ‖(θ_fg η - (θ₀ + η • x_t)) + η • x_t‖
        ≤ ‖θ_fg η - (θ₀ + η • x_t)‖ + ‖η • x_t‖ := norm_add_le _ _
      _ ≤ A * η ^ 2 + |η| * ‖x_t‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add hfg_t le_rfl
      _ = (A * |η| + ‖x_t‖) * |η| := by rw [hη2]; ring
      _ ≤ (A * η₁ + ‖x_t‖) * |η| := by gcongr
  have hlive_quad : ‖(θ_live η - θ₀) - η • x_t‖ ≤ Q_θ * η ^ 2 := by
    have hz : ‖η ^ 2 • z_t‖ = η ^ 2 * ‖z_t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg η)]
    rw [show (θ_live η - θ₀) - η • x_t =
        ((θ_live η - θ_fg η) - η ^ 2 • z_t) + η ^ 2 • z_t + (θ_fg η - (θ₀ + η • x_t)) by abel]
    calc ‖((θ_live η - θ_fg η) - η ^ 2 • z_t) + η ^ 2 • z_t + (θ_fg η - (θ₀ + η • x_t))‖
        ≤ (‖(θ_live η - θ_fg η) - η ^ 2 • z_t‖ + ‖η ^ 2 • z_t‖) +
            ‖θ_fg η - (θ₀ + η • x_t)‖ :=
          le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (D * |η| ^ 3 + η ^ 2 * ‖z_t‖) + A * η ^ 2 := by rw [hz]; linarith
      _ = (D * |η| + ‖z_t‖ + A) * η ^ 2 := by rw [← hη3]; ring
      _ ≤ Q_θ * η ^ 2 := by dsimp [Q_θ]; gcongr
  have hlive_disp : ‖θ_live η - θ₀‖ ≤ L_θ * |η| := by
    rw [show θ_live η - θ₀ = ((θ_live η - θ₀) - η • x_t) + η • x_t by abel]
    calc ‖((θ_live η - θ₀) - η • x_t) + η • x_t‖
        ≤ ‖(θ_live η - θ₀) - η • x_t‖ + ‖η • x_t‖ := norm_add_le _ _
      _ ≤ Q_θ * η ^ 2 + |η| * ‖x_t‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add hlive_quad le_rfl
      _ = (Q_θ * |η| + ‖x_t‖) * |η| := by rw [hη2]; ring
      _ ≤ (Q_θ * η₁ + ‖x_t‖) * |η| := by gcongr
      _ = L_θ * |η| := by dsimp [L_θ, Q_θ]; ring
  have hball : θ_live η ∈ Metric.ball θ₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : L_θ * |η| ≤ L_θ * (R / (2 * (L_θ + 1))) := mul_le_mul_of_nonneg_left hηR hL_θ
    have h2 : L_θ * (R / (2 * (L_θ + 1))) < R := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    exact lt_of_le_of_lt (le_trans hlive_disp h1) h2
  have hgt_quad : ‖gL (θ_live η) - (g₀ + η • H_t x_t)‖ ≤ C_g * η ^ 2 := by
    have h1 := hg_tay (θ_live η) hball
    have h2 : ‖H_t ((θ_live η - θ₀) - η • x_t)‖ ≤ ‖H_t‖ * (Q_θ * η ^ 2) :=
      le_trans (H_t.le_opNorm _) (mul_le_mul_of_nonneg_left hlive_quad (norm_nonneg _))
    have h3 : C_H * ‖θ_live η - θ₀‖ ^ 2 ≤ C_H * (L_θ * |η|) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlive_disp 2) hCH
    rw [show gL (θ_live η) - (g₀ + η • H_t x_t) = (gL (θ_live η) - (g₀ + H_t (θ_live η - θ₀))) +
        H_t ((θ_live η - θ₀) - η • x_t) by rw [map_sub, map_sub, map_sub, map_smul]; abel]
    calc ‖(gL (θ_live η) - (g₀ + H_t (θ_live η - θ₀))) + H_t ((θ_live η - θ₀) - η • x_t)‖
        ≤ ‖gL (θ_live η) - (g₀ + H_t (θ_live η - θ₀))‖ +
            ‖H_t ((θ_live η - θ₀) - η • x_t)‖ := norm_add_le _ _
      _ ≤ C_H * (L_θ * |η|) ^ 2 + ‖H_t‖ * (Q_θ * η ^ 2) := by linarith
      _ = C_g * η ^ 2 := by dsimp [C_g]; rw [mul_pow, ← hη2]; ring
  have hgt_lin : ‖gL (θ_live η) - g₀‖ ≤ L_g * |η| := by
    rw [show gL (θ_live η) - g₀ = (gL (θ_live η) - (g₀ + η • H_t x_t)) + η • H_t x_t by abel]
    calc ‖(gL (θ_live η) - (g₀ + η • H_t x_t)) + η • H_t x_t‖
        ≤ ‖gL (θ_live η) - (g₀ + η • H_t x_t)‖ + ‖η • H_t x_t‖ := norm_add_le _ _
      _ ≤ C_g * η ^ 2 + |η| * ‖H_t x_t‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add hgt_quad le_rfl
      _ = (C_g * |η| + ‖H_t x_t‖) * |η| := by rw [hη2]; ring
      _ ≤ L_g * |η| := by dsimp [L_g]; gcongr
  have hgoal1 : ‖(θ_fg η - η • hadamardProd (adamWPrecondVec s t β₁ β₂ ε v_next) m_next -
        (η * lam) • θ_fg η) - (θ₀ + η • x_next)‖ ≤ A' * η ^ 2 := by
    rw [hx_next]
    rw [show (θ_fg η - η • hadamardProd (adamWPrecondVec s t β₁ β₂ ε v_next) m_next -
          (η * lam) • θ_fg η) - (θ₀ + η • (x_t -
          hadamardProd (adamWPrecondVec s t β₁ β₂ ε v_next) m_next - lam • θ₀)) =
        (θ_fg η - (θ₀ + η • x_t)) - (η * lam) • (θ_fg η - θ₀) by
      simp only [smul_sub, smul_smul]; abel]
    calc ‖(θ_fg η - (θ₀ + η • x_t)) - (η * lam) • (θ_fg η - θ₀)‖
        ≤ ‖θ_fg η - (θ₀ + η • x_t)‖ + ‖(η * lam) • (θ_fg η - θ₀)‖ := norm_sub_le _ _
      _ ≤ A * η ^ 2 + (|η| * |lam|) * ((A * η₁ + ‖x_t‖) * |η|) := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          exact add_le_add hfg_t (mul_le_mul_of_nonneg_left hfg_disp (by positivity))
      _ = A' * η ^ 2 := by dsimp [A']; rw [hη2]; ring
  have hgoal2 : ‖(β₁ • m_live η + (1 - β₁) • gL (θ_live η)) - (m_next + η • dm_next)‖ ≤
      B' * η ^ 2 := by
    rw [hm_next, hdm_next]
    rw [show (β₁ • m_live η + (1 - β₁) • gL (θ_live η)) -
        ((β₁ • m_t + (1 - β₁) • g₀) + η • (β₁ • dm_t + (1 - β₁) • H_t x_t)) =
        β₁ • (m_live η - (m_t + η • dm_t)) +
          (1 - β₁) • (gL (θ_live η) - (g₀ + η • H_t x_t)) by
      simp only [smul_add, smul_sub, smul_smul, mul_comm η]; abel]
    calc ‖β₁ • (m_live η - (m_t + η • dm_t)) + (1 - β₁) • (gL (θ_live η) - (g₀ + η • H_t x_t))‖
        ≤ ‖β₁ • (m_live η - (m_t + η • dm_t))‖ +
            ‖(1 - β₁) • (gL (θ_live η) - (g₀ + η • H_t x_t))‖ := norm_add_le _ _
      _ ≤ β₁ * (B * η ^ 2) + (1 - β₁) * (C_g * η ^ 2) := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hβ₁0, abs_of_nonneg (sub_nonneg.mpr hβ₁1.le)]
          exact add_le_add (mul_le_mul_of_nonneg_left hm_t hβ₁0)
            (mul_le_mul_of_nonneg_left hgt_quad (sub_nonneg.mpr hβ₁1.le))
      _ = B' * η ^ 2 := by dsimp [B']; ring
  exact ⟨hgt_quad, hgt_lin, hgoal1, hgoal2⟩

private lemma fullv_step_second_mom_bound
    {β₂ C C_g L_g η : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    {g₀ gx v_t v_next dv_t dv_next gL_η : EuclideanSpace ℝ (Fin d)}
    (hv_next : v_next = β₂ • v_t + (1 - β₂) • hadamardProd g₀ g₀)
    (hdv_next : dv_next = β₂ • dv_t + (2 * (1 - β₂)) • hadamardProd g₀ gx)
    {vL_t : EuclideanSpace ℝ (Fin d)} (hv_t : ‖vL_t - (v_t + η • dv_t)‖ ≤ C * η ^ 2)
    (hgt_quad : ‖gL_η - (g₀ + η • gx)‖ ≤ C_g * η ^ 2) (hgt_lin : ‖gL_η - g₀‖ ≤ L_g * |η|) :
    ‖(β₂ • vL_t + (1 - β₂) • hadamardProd gL_η gL_η) - (v_next + η • dv_next)‖ ≤
      (β₂ * C + (1 - β₂) * (2 * ‖g₀‖ * C_g + L_g ^ 2)) * η ^ 2 := by
  have hη2 : η ^ 2 = |η| ^ 2 := (sq_abs η).symm
  have hhad : ‖hadamardProd gL_η gL_η - (hadamardProd g₀ g₀ + (2 * η) • hadamardProd g₀ gx)‖ ≤
      (2 * ‖g₀‖ * C_g + L_g ^ 2) * η ^ 2 := by
    have h1 : ‖(2 : ℝ) • hadamardProd g₀ (gL_η - (g₀ + η • gx))‖ ≤ 2 * ‖g₀‖ * (C_g * η ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
      have hb := le_trans (norm_hadamardProd_le g₀ (gL_η - (g₀ + η • gx)))
        (mul_le_mul_of_nonneg_left hgt_quad (norm_nonneg _))
      linarith
    have h2 : ‖hadamardProd (gL_η - g₀) (gL_η - g₀)‖ ≤ (L_g * |η|) ^ 2 :=
      le_trans (norm_hadamardProd_le _ _)
        (by rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg _) hgt_lin 2)
    rw [show hadamardProd gL_η gL_η - (hadamardProd g₀ g₀ + (2 * η) • hadamardProd g₀ gx) =
        (2 : ℝ) • hadamardProd g₀ (gL_η - (g₀ + η • gx)) +
          hadamardProd (gL_η - g₀) (gL_η - g₀) by ext i; simp [hadamardProd]; ring]
    calc ‖(2 : ℝ) • hadamardProd g₀ (gL_η - (g₀ + η • gx)) + hadamardProd (gL_η - g₀) (gL_η - g₀)‖
        ≤ ‖(2 : ℝ) • hadamardProd g₀ (gL_η - (g₀ + η • gx))‖ +
            ‖hadamardProd (gL_η - g₀) (gL_η - g₀)‖ := norm_add_le _ _
      _ ≤ 2 * ‖g₀‖ * (C_g * η ^ 2) + (L_g * |η|) ^ 2 := add_le_add h1 h2
      _ = (2 * ‖g₀‖ * C_g + L_g ^ 2) * η ^ 2 := by rw [mul_pow, ← hη2]; ring
  rw [hv_next, hdv_next]
  have hd : (β₂ • vL_t + (1 - β₂) • hadamardProd gL_η gL_η) -
      ((β₂ • v_t + (1 - β₂) • hadamardProd g₀ g₀) +
        η • (β₂ • dv_t + (2 * (1 - β₂)) • hadamardProd g₀ gx)) =
      β₂ • (vL_t - (v_t + η • dv_t)) +
        (1 - β₂) •
          (hadamardProd gL_η gL_η - (hadamardProd g₀ g₀ + (2 * η) • hadamardProd g₀ gx)) := by
    simp only [smul_add, smul_sub, smul_smul]; ring_nf; abel
  rw [hd]
  calc ‖β₂ • (vL_t - (v_t + η • dv_t)) + (1 - β₂) •
          (hadamardProd gL_η gL_η - (hadamardProd g₀ g₀ + (2 * η) • hadamardProd g₀ gx))‖
      ≤ ‖β₂ • (vL_t - (v_t + η • dv_t))‖ + ‖(1 - β₂) •
          (hadamardProd gL_η gL_η - (hadamardProd g₀ g₀ + (2 * η) • hadamardProd g₀ gx))‖ :=
        norm_add_le _ _
    _ ≤ β₂ * (C * η ^ 2) + (1 - β₂) * ((2 * ‖g₀‖ * C_g + L_g ^ 2) * η ^ 2) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hβ₂0, abs_of_nonneg (sub_nonneg.mpr hβ₂1.le)]
        exact add_le_add (mul_le_mul_of_nonneg_left hv_t hβ₂0)
          (mul_le_mul_of_nonneg_left hhad (sub_nonneg.mpr hβ₂1.le))
    _ = (β₂ * C + (1 - β₂) * (2 * ‖g₀‖ * C_g + L_g ^ 2)) * η ^ 2 := by ring

private lemma fullv_step_precond_prod_bound
    {s t : ℕ} {β₁ β₂ ε δ η₁ η B' C' : ℝ}
    (hb₁ : 0 < adamWBeta1Denom s t β₁) (hc₂ : 0 < adamWBeta2Denom s t β₂)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hη₁ : 0 ≤ η₁) (hB' : 0 ≤ B') (hC' : 0 ≤ C')
    {m_next v_next dm_next dv_next mL' vL' : EuclideanSpace ℝ (Fin d)}
    (hv_pos : ∀ i : Fin d, δ ≤ v_next i / adamWBeta2Denom s t β₂)
    (hm_quad : ‖mL' - (m_next + η • dm_next)‖ ≤ B' * η ^ 2)
    (hv_quad : ‖vL' - (v_next + η • dv_next)‖ ≤ C' * η ^ 2) (hη1 : |η| ≤ η₁)
    (hηv : |η| ≤ (adamWBeta2Denom s t β₂ * δ) / (2 * (C' * η₁ + ‖dv_next‖ + 1))) :
    let L_m : ℝ := B' * η₁ + ‖dm_next‖
    let L_v : ℝ := C' * η₁ + ‖dv_next‖
    let K_R : ℝ := 3 / (8 * adamWBeta1Denom s t β₁ * adamWBeta2Denom s t β₂ ^ 2 *
      (δ / 2) ^ 2 * Real.sqrt (δ / 2))
    let C_R : ℝ := K_R * L_v ^ 2 + ‖adamWPrecondDerivVec s t β₁ β₂ ε v_next‖ * C'
    let L_R : ℝ := C_R * η₁ + ‖hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) dv_next‖
    let C_prod : ℝ := ‖adamWPrecondVec s t β₁ β₂ ε v_next‖ * B' + C_R * ‖m_next‖ + L_R * L_m
    ‖hadamardProd (adamWPrecondVec s t β₁ β₂ ε vL') mL' -
        hadamardProd (adamWPrecondVec s t β₁ β₂ ε v_next) m_next -
        η • (hadamardProd (adamWPrecondVec s t β₁ β₂ ε v_next) dm_next +
          hadamardProd (hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) dv_next)
            m_next)‖ ≤ C_prod * η ^ 2 := by
  intro L_m L_v K_R C_R L_R C_prod
  have hη2 : η ^ 2 = |η| ^ 2 := (sq_abs η).symm
  have hL_v : 0 ≤ L_v := by dsimp [L_v]; positivity
  have hK_R : 0 ≤ K_R := by dsimp [K_R]; positivity
  have hC_R : 0 ≤ C_R := by dsimp [C_R]; positivity
  have hL_R : 0 ≤ L_R := by dsimp [L_R]; positivity
  have hm_lin : ‖mL' - m_next‖ ≤ L_m * |η| := by
    rw [show mL' - m_next = (mL' - (m_next + η • dm_next)) + η • dm_next by abel]
    calc ‖(mL' - (m_next + η • dm_next)) + η • dm_next‖
        ≤ ‖mL' - (m_next + η • dm_next)‖ + ‖η • dm_next‖ := norm_add_le _ _
      _ ≤ B' * η ^ 2 + |η| * ‖dm_next‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add hm_quad le_rfl
      _ = (B' * |η| + ‖dm_next‖) * |η| := by rw [hη2]; ring
      _ ≤ L_m * |η| := by dsimp [L_m]; gcongr
  have hv_lin : ‖vL' - v_next‖ ≤ L_v * |η| := by
    rw [show vL' - v_next = (vL' - (v_next + η • dv_next)) + η • dv_next by abel]
    calc ‖(vL' - (v_next + η • dv_next)) + η • dv_next‖
        ≤ ‖vL' - (v_next + η • dv_next)‖ + ‖η • dv_next‖ := norm_add_le _ _
      _ ≤ C' * η ^ 2 + |η| * ‖dv_next‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add hv_quad le_rfl
      _ = (C' * |η| + ‖dv_next‖) * |η| := by rw [hη2]; ring
      _ ≤ L_v * |η| := by dsimp [L_v]; gcongr
  have hv_live_pos : ∀ i : Fin d, δ / 2 ≤ vL' i / adamWBeta2Denom s t β₂ := by
    intro i
    have hb : |vL' i - v_next i| ≤ adamWBeta2Denom s t β₂ * δ / 2 := by
      have h1 : L_v * |η| ≤ L_v * ((adamWBeta2Denom s t β₂ * δ) / (2 * (L_v + 1))) :=
        mul_le_mul_of_nonneg_left hηv hL_v
      have h2 : L_v * ((adamWBeta2Denom s t β₂ * δ) / (2 * (L_v + 1))) ≤
          adamWBeta2Denom s t β₂ * δ / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith [mul_pos hc₂ hδ]
      exact le_trans (PiLp.norm_apply_le (vL' - v_next) i) (le_trans hv_lin (le_trans h1 h2))
    have hlow : v_next i - adamWBeta2Denom s t β₂ * δ / 2 ≤ vL' i := by linarith [(abs_le.mp hb).1]
    have hv₀_i : δ * adamWBeta2Denom s t β₂ ≤ v_next i := (le_div_iff₀ hc₂).mp (hv_pos i)
    rw [le_div_iff₀ hc₂]; linarith
  have hR_quad : ‖adamWPrecondVec s t β₁ β₂ ε vL' - adamWPrecondVec s t β₁ β₂ ε v_next -
      η • hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) dv_next‖ ≤ C_R * η ^ 2 := by
    have hv₀_half : ∀ i : Fin d, δ / 2 ≤ v_next i / adamWBeta2Denom s t β₂ := fun i =>
      le_trans (by linarith) (hv_pos i)
    have htay := adamWPrecondVec_taylor_bound hb₁ hc₂ hε (half_pos hδ) hv₀_half hv_live_pos
    have hd : adamWPrecondVec s t β₁ β₂ ε vL' - adamWPrecondVec s t β₁ β₂ ε v_next -
        η • hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) dv_next =
        (adamWPrecondVec s t β₁ β₂ ε vL' - adamWPrecondVec s t β₁ β₂ ε v_next -
          hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) (vL' - v_next)) +
        hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) (vL' - (v_next + η • dv_next)) := by
      ext i; simp [hadamardProd]; ring
    have h1 : K_R * ‖vL' - v_next‖ ^ 2 ≤ K_R * (L_v * |η|) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv_lin 2) hK_R
    have h2 : ‖hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next)
          (vL' - (v_next + η • dv_next))‖ ≤
        ‖adamWPrecondDerivVec s t β₁ β₂ ε v_next‖ * (C' * η ^ 2) :=
      le_trans (norm_hadamardProd_le _ _) (mul_le_mul_of_nonneg_left hv_quad (norm_nonneg _))
    rw [hd]
    calc ‖(adamWPrecondVec s t β₁ β₂ ε vL' - adamWPrecondVec s t β₁ β₂ ε v_next -
            hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) (vL' - v_next)) +
          hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) (vL' - (v_next + η • dv_next))‖
        ≤ ‖adamWPrecondVec s t β₁ β₂ ε vL' - adamWPrecondVec s t β₁ β₂ ε v_next -
            hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) (vL' - v_next)‖ +
          ‖hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next)
            (vL' - (v_next + η • dv_next))‖ := norm_add_le _ _
      _ ≤ K_R * (L_v * |η|) ^ 2 + ‖adamWPrecondDerivVec s t β₁ β₂ ε v_next‖ * (C' * η ^ 2) := by
          dsimp [K_R] at htay h1 ⊢; linarith
      _ = C_R * η ^ 2 := by dsimp [C_R]; rw [mul_pow, ← hη2]; ring
  let R₀ := adamWPrecondVec s t β₁ β₂ ε v_next
  let R₁ := adamWPrecondVec s t β₁ β₂ ε vL'
  let rd := hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) dv_next
  have hR_lin : ‖R₁ - R₀‖ ≤ L_R * |η| := by
    rw [show R₁ - R₀ = (R₁ - R₀ - η • rd) + η • rd by abel]
    calc ‖(R₁ - R₀ - η • rd) + η • rd‖ ≤ ‖R₁ - R₀ - η • rd‖ + ‖η • rd‖ := norm_add_le _ _
      _ ≤ C_R * η ^ 2 + |η| * ‖rd‖ := by
          rw [norm_smul, Real.norm_eq_abs]; exact add_le_add hR_quad le_rfl
      _ = (C_R * |η| + ‖rd‖) * |η| := by rw [hη2]; ring
      _ ≤ L_R * |η| := by dsimp [L_R, rd]; gcongr
  have hd : hadamardProd R₁ mL' - hadamardProd R₀ m_next -
      η • (hadamardProd R₀ dm_next + hadamardProd rd m_next) =
      hadamardProd R₀ (mL' - (m_next + η • dm_next)) +
        hadamardProd (R₁ - R₀ - η • rd) m_next + hadamardProd (R₁ - R₀) (mL' - m_next) := by
    ext i; simp [hadamardProd]; ring
  have h1 : ‖hadamardProd R₀ (mL' - (m_next + η • dm_next))‖ ≤ ‖R₀‖ * (B' * η ^ 2) :=
    le_trans (norm_hadamardProd_le _ _) (mul_le_mul_of_nonneg_left hm_quad (norm_nonneg _))
  have h2 : ‖hadamardProd (R₁ - R₀ - η • rd) m_next‖ ≤ (C_R * η ^ 2) * ‖m_next‖ :=
    le_trans (norm_hadamardProd_le _ _) (mul_le_mul_of_nonneg_right hR_quad (norm_nonneg _))
  have h3 : ‖hadamardProd (R₁ - R₀) (mL' - m_next)‖ ≤ (L_R * |η|) * (L_m * |η|) :=
    le_trans (norm_hadamardProd_le _ _)
      (mul_le_mul hR_lin hm_lin (norm_nonneg _) (mul_nonneg hL_R (abs_nonneg η)))
  rw [hd]
  calc ‖hadamardProd R₀ (mL' - (m_next + η • dm_next)) +
        hadamardProd (R₁ - R₀ - η • rd) m_next + hadamardProd (R₁ - R₀) (mL' - m_next)‖
      ≤ (‖hadamardProd R₀ (mL' - (m_next + η • dm_next))‖ +
          ‖hadamardProd (R₁ - R₀ - η • rd) m_next‖) + ‖hadamardProd (R₁ - R₀) (mL' - m_next)‖ :=
        le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖R₀‖ * (B' * η ^ 2) + (C_R * η ^ 2) * ‖m_next‖ + (L_R * |η|) * (L_m * |η|) := by linarith
    _ = C_prod * η ^ 2 := by dsimp [C_prod, R₀]; rw [hη2]; ring

private lemma fullv_single_step_bounds
    {s t : ℕ} {β₁ β₂ ε lam δ R C_H η₁ A B C D : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 0 < R) (hCH : 0 ≤ C_H)
    (hη₁ : 0 < η₁) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {θ₀ g₀ : EuclideanSpace ℝ (Fin d)}
    {H_t : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {gL : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg_tay : ∀ θ, θ ∈ Metric.ball θ₀ R → ‖gL θ - (g₀ + H_t (θ - θ₀))‖ ≤ C_H * ‖θ - θ₀‖ ^ 2)
    {x_t x_next m_t m_next v_t v_next z_t dm_t dm_next dv_t dv_next : EuclideanSpace ℝ (Fin d)}
    (hx_next : x_next = x_t - hadamardProd (adamWPrecondVec s t β₁ β₂ ε v_next) m_next - lam • θ₀)
    (hm_next : m_next = β₁ • m_t + (1 - β₁) • g₀)
    (hv_next : v_next = β₂ • v_t + (1 - β₂) • hadamardProd g₀ g₀)
    (hdm_next : dm_next = β₁ • dm_t + (1 - β₁) • H_t x_t)
    (hdv_next : dv_next = β₂ • dv_t + (2 * (1 - β₂)) • hadamardProd g₀ (H_t x_t))
    (hv_pos : ∀ i : Fin d, δ ≤ v_next i / adamWBeta2Denom s t β₂)
    {θ_fg θ_live m_live v_live : ℝ → EuclideanSpace ℝ (Fin d)}
    (hind_prev : ∀ η : ℝ, |η| ≤ η₁ →
      ‖θ_fg η - (θ₀ + η • x_t)‖ ≤ A * η ^ 2 ∧ ‖m_live η - (m_t + η • dm_t)‖ ≤ B * η ^ 2 ∧
      ‖v_live η - (v_t + η • dv_t)‖ ≤ C * η ^ 2 ∧
      ‖(θ_live η - θ_fg η) - η ^ 2 • z_t‖ ≤ D * |η| ^ 3) :
    ∃ (η₂ A' B' C' D' : ℝ), 0 < η₂ ∧ 0 ≤ A' ∧ 0 ≤ B' ∧ 0 ≤ C' ∧ 0 ≤ D' ∧
      ∀ η : ℝ, |η| ≤ η₂ →
        let gt := gL (θ_live η)
        let mL' := β₁ • m_live η + (1 - β₁) • gt
        let vL' := β₂ • v_live η + (1 - β₂) • hadamardProd gt gt
        let θL' := θ_live η - η • hadamardProd (adamWPrecondVec s t β₁ β₂ ε vL') mL' -
          (η * lam) • θ_live η
        let θF' := θ_fg η - η • hadamardProd (adamWPrecondVec s t β₁ β₂ ε v_next) m_next -
          (η * lam) • θ_fg η
        let z' := z_t - hadamardProd (adamWPrecondVec s t β₁ β₂ ε v_next) dm_next -
          hadamardProd (hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) dv_next) m_next
        ‖θF' - (θ₀ + η • x_next)‖ ≤ A' * η ^ 2 ∧ ‖mL' - (m_next + η • dm_next)‖ ≤ B' * η ^ 2 ∧
        ‖vL' - (v_next + η • dv_next)‖ ≤ C' * η ^ 2 ∧
        ‖(θL' - θF') - η ^ 2 • z'‖ ≤ D' * |η| ^ 3 := by
  have hb₁ : 0 < adamWBeta1Denom s t β₁ := adamWBeta1Denom_pos hβ₁0 hβ₁1
  have hc₂ : 0 < adamWBeta2Denom s t β₂ := adamWBeta2Denom_pos hβ₂0 hβ₂1
  have h1 := fullv_step_fg_and_mom_bounds hβ₁0 hβ₁1 hR hCH hη₁ hA hB hD hg_tay
    hx_next hm_next hdm_next (fun η hη => let p := hind_prev η hη; ⟨p.1, p.2.1, p.2.2.2⟩)
  rcases h1 with ⟨hL_θ, hC_g, hL_g, hA', hB', hstep1⟩
  let L_θ : ℝ := D * η₁ ^ 2 + ‖z_t‖ * η₁ + A * η₁ + ‖x_t‖
  let Q_θ : ℝ := D * η₁ + ‖z_t‖ + A
  let C_g : ℝ := ‖H_t‖ * Q_θ + C_H * L_θ ^ 2
  let L_g : ℝ := C_g * η₁ + ‖H_t x_t‖
  let B' : ℝ := β₁ * B + (1 - β₁) * C_g
  let A' : ℝ := A + |lam| * (A * η₁ + ‖x_t‖)
  let C' : ℝ := β₂ * C + (1 - β₂) * (2 * ‖g₀‖ * C_g + L_g ^ 2)
  have hC' : 0 ≤ C' :=
    add_nonneg (mul_nonneg hβ₂0 hC) (mul_nonneg (sub_nonneg.mpr hβ₂1.le) (by positivity))
  let L_m : ℝ := B' * η₁ + ‖dm_next‖
  let L_v : ℝ := C' * η₁ + ‖dv_next‖
  let K_R : ℝ := 3 / (8 * adamWBeta1Denom s t β₁ * adamWBeta2Denom s t β₂ ^ 2 *
    (δ / 2) ^ 2 * Real.sqrt (δ / 2))
  let C_R : ℝ := K_R * L_v ^ 2 + ‖adamWPrecondDerivVec s t β₁ β₂ ε v_next‖ * C'
  let L_R : ℝ := C_R * η₁ + ‖hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) dv_next‖
  let C_prod : ℝ := ‖adamWPrecondVec s t β₁ β₂ ε v_next‖ * B' + C_R * ‖m_next‖ + L_R * L_m
  let D' : ℝ := D + C_prod + |lam| * (D * η₁ + ‖z_t‖)
  have hD' : 0 ≤ D' := by dsimp [D', C_prod, C_R, K_R, L_R, L_m, L_v]; positivity
  have hdenR : 0 < 2 * (L_θ + 1) := mul_pos two_pos (add_pos_of_nonneg_of_pos hL_θ zero_lt_one)
  have hdv_nn : 0 ≤ C' * η₁ + ‖dv_next‖ := add_nonneg (mul_nonneg hC' hη₁.le) (norm_nonneg _)
  have hdenv : 0 < 2 * (C' * η₁ + ‖dv_next‖ + 1) :=
    mul_pos two_pos (add_pos_of_nonneg_of_pos hdv_nn zero_lt_one)
  let ηR : ℝ := R / (2 * (L_θ + 1))
  let ηv : ℝ := (adamWBeta2Denom s t β₂ * δ) / (2 * (C' * η₁ + ‖dv_next‖ + 1))
  refine ⟨min (min η₁ ηR) ηv, A', B', C', D',
    lt_min (lt_min hη₁ (div_pos hR hdenR)) (div_pos (mul_pos hc₂ hδ) hdenv),
    hA', hB', hC', hD', fun η hη => ?_⟩
  have hη_leR : |η| ≤ min η₁ ηR := le_trans hη (min_le_left _ _)
  have hη_le1 : |η| ≤ η₁ := le_trans hη_leR (min_le_left _ _)
  have hη_lev : |η| ≤ ηv := le_trans hη (min_le_right _ _)
  rcases hstep1 η hη_leR with ⟨hgt_quad, hgt_lin, hgoal1, hgoal2⟩
  rcases hind_prev η hη_le1 with ⟨_, _, hv_t, hdiff_t⟩
  have hgoal3 := fullv_step_second_mom_bound hβ₂0 hβ₂1 hv_next hdv_next hv_t hgt_quad hgt_lin
  have hprod := fullv_step_precond_prod_bound hb₁ hc₂ hε hδ hη₁.le hB' hC' hv_pos hgoal2
    hgoal3 hη_le1 hη_lev
  have hη_cube : |η| * η ^ 2 = |η| ^ 3 := by rw [← sq_abs η]; ring
  have hdiff_lin : ‖θ_live η - θ_fg η‖ ≤ (D * η₁ + ‖z_t‖) * η ^ 2 := by
    have hz : ‖η ^ 2 • z_t‖ = η ^ 2 * ‖z_t‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg η)]
    rw [show θ_live η - θ_fg η = ((θ_live η - θ_fg η) - η ^ 2 • z_t) + η ^ 2 • z_t by abel]
    calc ‖((θ_live η - θ_fg η) - η ^ 2 • z_t) + η ^ 2 • z_t‖
        ≤ ‖(θ_live η - θ_fg η) - η ^ 2 • z_t‖ + ‖η ^ 2 • z_t‖ := norm_add_le _ _
      _ ≤ D * |η| ^ 3 + η ^ 2 * ‖z_t‖ := by rw [hz]; exact add_le_add hdiff_t le_rfl
      _ = (D * |η| + ‖z_t‖) * η ^ 2 := by rw [← hη_cube]; ring
      _ ≤ (D * η₁ + ‖z_t‖) * η ^ 2 := by gcongr
  refine ⟨hgoal1, hgoal2, hgoal3, ?_⟩
  let R₀ := adamWPrecondVec s t β₁ β₂ ε v_next
  let gt := gL (θ_live η)
  let mL' := β₁ • m_live η + (1 - β₁) • gt
  let vL' := β₂ • v_live η + (1 - β₂) • hadamardProd gt gt
  let R₁ := adamWPrecondVec s t β₁ β₂ ε vL'
  let rd := hadamardProd (adamWPrecondDerivVec s t β₁ β₂ ε v_next) dv_next
  have hfd :
      (θ_live η - η • hadamardProd R₁ mL' - (η * lam) • θ_live η) -
        (θ_fg η - η • hadamardProd R₀ m_next - (η * lam) • θ_fg η) -
        η ^ 2 • (z_t - hadamardProd R₀ dm_next - hadamardProd rd m_next) =
      ((θ_live η - θ_fg η) - η ^ 2 • z_t) -
        η • (hadamardProd R₁ mL' - hadamardProd R₀ m_next -
          η • (hadamardProd R₀ dm_next + hadamardProd rd m_next)) -
        (η * lam) • (θ_live η - θ_fg η) := by ext i; simp [hadamardProd]; ring
  rw [hfd]
  calc ‖((θ_live η - θ_fg η) - η ^ 2 • z_t) -
          η • (hadamardProd R₁ mL' - hadamardProd R₀ m_next -
            η • (hadamardProd R₀ dm_next + hadamardProd rd m_next)) -
          (η * lam) • (θ_live η - θ_fg η)‖
      ≤ (‖(θ_live η - θ_fg η) - η ^ 2 • z_t‖ +
          ‖η • (hadamardProd R₁ mL' - hadamardProd R₀ m_next -
            η • (hadamardProd R₀ dm_next + hadamardProd rd m_next))‖) +
        ‖(η * lam) • (θ_live η - θ_fg η)‖ :=
        le_trans (norm_sub_le _ _) (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ D * |η| ^ 3 + |η| * (C_prod * η ^ 2) + (|η| * |lam|) * ((D * η₁ + ‖z_t‖) * η ^ 2) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact add_le_add (add_le_add hdiff_t (mul_le_mul_of_nonneg_left hprod (abs_nonneg η)))
          (mul_le_mul_of_nonneg_left hdiff_lin (by positivity))
    _ = D' * |η| ^ 3 := by
        have hs1 : (|η| * |lam|) * ((D * η₁ + ‖z_t‖) * η ^ 2) =
            (|lam| * (D * η₁ + ‖z_t‖)) * |η| ^ 3 := by
          calc (|η| * |lam|) * ((D * η₁ + ‖z_t‖) * η ^ 2)
              = (|lam| * (D * η₁ + ‖z_t‖)) * (|η| * η ^ 2) := by ring
            _ = (|lam| * (D * η₁ + ‖z_t‖)) * |η| ^ 3 := by rw [hη_cube]
        have hs2 : |η| * (C_prod * η ^ 2) = C_prod * |η| ^ 3 := by
          rw [mul_comm |η|, mul_assoc C_prod (η ^ 2) |η|, mul_comm (η ^ 2) |η|, hη_cube]
        rw [hs1, hs2, ← add_mul, ← add_mul]

private lemma fullv_induction_bounds
    {gLive : Domain → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gFrozen : Domain → EuclideanSpace ℝ (Fin d)}
    {H : Domain → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {s K : ℕ} {β₁ β₂ ε lam δ R C_H : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 0 < R) (hCH : 0 ≤ C_H)
    {θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d)} {w : Fin K → Domain}
    (hv_pos : ∀ t (_ht : t < K) (i : Fin d),
      δ ≤ (frozenAdamWSecondMom gFrozen β₂ v₀ w (t + 1)) i / adamWBeta2Denom s t β₂)
    (hg_taylor : ∀ D θ, θ ∈ Metric.ball θ₀ R →
      ‖gLive D θ - (gFrozen D + H D (θ - θ₀))‖ ≤ C_H * ‖θ - θ₀‖ ^ 2) :
    ∀ t ≤ K, ∃ (η₀ A B C D : ℝ), 0 < η₀ ∧ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ η : ℝ, |η| ≤ η₀ →
        ‖frozenGradAdamWTheta gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w η t -
            (θ₀ + η • frozenAdamWDisp gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w t)‖ ≤ A * η ^ 2 ∧
        ‖(liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η t).1 -
            (frozenAdamWMom gFrozen β₁ m₀ w t +
              η • fullVTangentMom gFrozen (fun D => (H D).toLinearMap)
                s β₁ β₂ ε lam θ₀ m₀ v₀ w t)‖ ≤ B * η ^ 2 ∧
        ‖(liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η t).2.1 -
            (frozenAdamWSecondMom gFrozen β₂ v₀ w t +
              η • fullVTangentSecondMom gFrozen (fun D => (H D).toLinearMap)
                s β₁ β₂ ε lam θ₀ m₀ v₀ w t)‖ ≤ C * η ^ 2 ∧
        ‖((liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η t).2.2 -
            frozenGradAdamWTheta gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w η t) -
            η ^ 2 • fullVTangentDisp gFrozen (fun D => (H D).toLinearMap)
              s β₁ β₂ ε lam θ₀ m₀ v₀ w t‖ ≤ D * |η| ^ 3 := by
  intro t htK
  induction t with
  | zero =>
    refine ⟨1, 0, 0, 0, 0, zero_lt_one, le_rfl, le_rfl, le_rfl, le_rfl, fun η _ => ?_⟩
    simp [frozenGradAdamWTheta, liveAdamWState]
  | succ t ih =>
    have ht : t < K := Nat.lt_of_succ_le htK
    rcases ih ht.le with ⟨η₁, A, B, C, D, hη₁, hA, hB, hC, hD, hbound⟩
    rcases fullv_single_step_bounds hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hδ hR hCH hη₁ hA hB hC hD
      (hg_taylor (w ⟨t, ht⟩)) (frozenAdamWDisp_step ht) (frozenAdamWMom_step ht)
      (frozenAdamWSecondMom_step ht) (fullVTangentMom_step ht) (fullVTangentSecondMom_step ht)
      (hv_pos t ht) hbound with ⟨η₂, A', B', C', D', hη₂, hA', hB', hC', hD', hstep⟩
    refine ⟨η₂, A', B', C', D', hη₂, hA', hB', hC', hD', fun η hη => ?_⟩
    have hs := hstep η hη
    simp only [liveAdamWState, frozenGradAdamWTheta, fullVTangentDisp, ht, dite_true, ite_true]
    exact hs

/-- **Lifted-state first-order AdamW replay expansion** (`sections/02_setup.tex:49,63-75`,
`thm:fixed-clock-singularity`): Under local quadratic gradient regularity and positive de-biased
frozen second moments `v_t^0 / c_t ≥ δ > 0`, the live AdamW parameter trajectory satisfies
`\theta_K^{\mathrm{live}}(w) = \theta_0 + \eta x_K(w) + O(\eta^2)` as `\eta \to 0`. -/
theorem adamW_lifted_first_order_expansion
    (gLive : Domain → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gFrozen : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {s K : ℕ} {β₁ β₂ ε lam δ R C_H : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 0 < R) (hCH : 0 ≤ C_H)
    (θ₀ m₀ v₀ : EuclideanSpace ℝ (Fin d)) (w : Fin K → Domain)
    (hv_pos : ∀ t (_ht : t < K) (i : Fin d),
      δ ≤ (frozenAdamWSecondMom gFrozen β₂ v₀ w (t + 1)) i / adamWBeta2Denom s t β₂)
    (hg_taylor : ∀ D θ, θ ∈ Metric.ball θ₀ R →
      ‖gLive D θ - (gFrozen D + H D (θ - θ₀))‖ ≤ C_H * ‖θ - θ₀‖ ^ 2) :
    (fun η : ℝ =>
      (liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η K).2.2 -
        (θ₀ + η • frozenAdamWDisp gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w K))
      =O[𝓝 0] fun η : ℝ => η ^ 2 := by
  rcases fullv_induction_bounds hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hδ hR hCH hv_pos hg_taylor K le_rfl
    with ⟨η₀, A, _, _, D, hη₀, _, _, _, _, hK⟩
  let zK := fullVTangentDisp gFrozen (fun D => (H D).toLinearMap) s β₁ β₂ ε lam θ₀ m₀ v₀ w K
  rw [Asymptotics.isBigO_iff]
  refine ⟨D + ‖zK‖ + A,
    Eventually.mono (Metric.ball_mem_nhds 0 (lt_min hη₀ zero_lt_one)) fun η hη => ?_⟩
  change η ∈ Metric.ball 0 (min η₀ 1) at hη
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη
  rcases hK η (le_trans hη.le (min_le_left _ _)) with ⟨hfg, _, _, hres⟩
  have hη1 : |η| ≤ 1 := le_trans hη.le (min_le_right _ _)
  have hcube : |η| ^ 3 ≤ η ^ 2 := by
    calc |η| ^ 3 = |η| * |η| ^ 2 := by ring
      _ ≤ 1 * |η| ^ 2 := mul_le_mul_of_nonneg_right hη1 (sq_nonneg _)
      _ = η ^ 2 := by rw [one_mul, sq_abs]
  have hz : ‖η ^ 2 • zK‖ = ‖zK‖ * η ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg η), mul_comm]
  let θL := (liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η K).2.2
  let θFG := frozenGradAdamWTheta gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w η K
  let xK := frozenAdamWDisp gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w K
  rw [Real.norm_of_nonneg (sq_nonneg η)]
  change ‖θL - (θ₀ + η • xK)‖ ≤ (D + ‖zK‖ + A) * η ^ 2
  rw [show θL - (θ₀ + η • xK) = ((θL - θFG) - η ^ 2 • zK) + η ^ 2 • zK + (θFG - (θ₀ + η • xK))
    by abel]
  calc ‖((θL - θFG) - η ^ 2 • zK) + η ^ 2 • zK + (θFG - (θ₀ + η • xK))‖
      ≤ (‖(θL - θFG) - η ^ 2 • zK‖ + ‖η ^ 2 • zK‖) + ‖θFG - (θ₀ + η • xK)‖ :=
        le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ D * |η| ^ 3 + ‖zK‖ * η ^ 2 + A * η ^ 2 := by
        rw [hz]; exact add_le_add (add_le_add hres le_rfl) hfg
    _ ≤ D * η ^ 2 + ‖zK‖ * η ^ 2 + A * η ^ 2 := by gcongr
    _ = (D + ‖zK‖ + A) * η ^ 2 := by ring

/-- **Lifted-state first-order AdamW readout contrast** (`sections/02_setup.tex:54,63-75`,
`thm:fixed-clock-singularity`, `eq:lifted-contrast`): For two words `w, w'` staying in the smooth
positive second-moment region and an evaluation covector `gE`,
`\langle g_E, \theta_K^{\mathrm{live}}(w) - \theta_K^{\mathrm{live}}(w') \rangle =`
`\eta \langle g_E, x_K(w) - x_K(w') \rangle + O(\eta^2)` as `\eta \to 0`. -/
theorem adamW_lifted_first_order_readout_contrast
    (gLive : Domain → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gFrozen : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {s K : ℕ} {β₁ β₂ ε lam δ R C_H : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 0 < R) (hCH : 0 ≤ C_H)
    (θ₀ m₀ v₀ gE : EuclideanSpace ℝ (Fin d)) (w w' : Fin K → Domain)
    (hv_pos_w : ∀ t (_ht : t < K) (i : Fin d),
      δ ≤ (frozenAdamWSecondMom gFrozen β₂ v₀ w (t + 1)) i / adamWBeta2Denom s t β₂)
    (hv_pos_w' : ∀ t (_ht : t < K) (i : Fin d),
      δ ≤ (frozenAdamWSecondMom gFrozen β₂ v₀ w' (t + 1)) i / adamWBeta2Denom s t β₂)
    (hg_taylor : ∀ D θ, θ ∈ Metric.ball θ₀ R →
      ‖gLive D θ - (gFrozen D + H D (θ - θ₀))‖ ≤ C_H * ‖θ - θ₀‖ ^ 2) :
    (fun η : ℝ =>
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
          ((liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η K).2.2 -
            (liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w' η K).2.2) -
        η * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
          (frozenAdamWDisp gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w K -
            frozenAdamWDisp gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w' K))
      =O[𝓝 0] fun η : ℝ => η ^ 2 := by
  have ew := adamW_lifted_first_order_expansion (lam := lam) gLive gFrozen H hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hδ hR hCH θ₀ m₀ v₀ w hv_pos_w hg_taylor
  have ew' := adamW_lifted_first_order_expansion (lam := lam) gLive gFrozen H hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hδ hR hCH θ₀ m₀ v₀ w' hv_pos_w' hg_taylor
  rcases Asymptotics.isBigO_iff.mp (ew.sub ew') with ⟨C, hC⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖gE‖ * C, Eventually.mono hC fun η hη => ?_⟩
  let r : (Fin K → Domain) → EuclideanSpace ℝ (Fin d) := fun u =>
    (liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ u η K).2.2 -
      (θ₀ + η • frozenAdamWDisp gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ u K)
  have hvec : (liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η K).2.2 -
        (liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w' η K).2.2 -
      η • (frozenAdamWDisp gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w K -
        frozenAdamWDisp gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w' K) = r w - r w' := by
    dsimp [r]; rw [smul_sub]; abel
  have hinner : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
        ((liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η K).2.2 -
          (liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w' η K).2.2) -
      η * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
        (frozenAdamWDisp gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w K -
          frozenAdamWDisp gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w' K) =
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE (r w - r w') := by
    rw [← hvec]; simp only [inner_sub_right, real_inner_smul_right]
  rw [hinner, Real.norm_eq_abs]
  calc |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE (r w - r w')|
      ≤ ‖gE‖ * ‖r w - r w'‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖gE‖ * (C * ‖η ^ 2‖) := mul_le_mul_of_nonneg_left hη (norm_nonneg gE)
    _ = ‖gE‖ * C * ‖η ^ 2‖ := by ring

/-- **Full-$v$ second-order live residual expansion** (`appendix/A_proofs.tex:240`):
Under local quadratic gradient expansion `g_D(\theta) = g_D + H_D(\theta - \theta_0) +`
`O(\|\theta - \theta_0\|^2)` and positive de-biased frozen second moments `v_t^0 / c_t ≥ δ > 0`,
the live-versus-frozen readout residual satisfies
`\langle g_E, \theta_K^{\mathrm{live}}(w) - \theta_K^{\mathrm{FG}}(w) \rangle =`
`\eta^2 \langle g_E, z_K(w) \rangle + O(\eta^3)` as `\eta \to 0`. -/
theorem fullv_second_order_residual_expansion
    (gLive : Domain → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gFrozen : Domain → EuclideanSpace ℝ (Fin d))
    (H : Domain → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    {s K : ℕ} {β₁ β₂ ε lam δ R C_H : ℝ}
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 ≤ ε) (hδ : 0 < δ) (hR : 0 < R) (hCH : 0 ≤ C_H)
    (θ₀ m₀ v₀ gE : EuclideanSpace ℝ (Fin d)) (w : Fin K → Domain)
    (hv_pos : ∀ t (_ht : t < K) (i : Fin d),
      δ ≤ (frozenAdamWSecondMom gFrozen β₂ v₀ w (t + 1)) i / adamWBeta2Denom s t β₂)
    (hg_taylor : ∀ D θ, θ ∈ Metric.ball θ₀ R →
      ‖gLive D θ - (gFrozen D + H D (θ - θ₀))‖ ≤ C_H * ‖θ - θ₀‖ ^ 2) :
    (fun η : ℝ =>
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
          ((liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η K).2.2 -
            frozenGradAdamWTheta gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w η K) -
        η ^ 2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
          (fullVTangentDisp gFrozen (fun D => (H D).toLinearMap) s β₁ β₂ ε lam θ₀ m₀ v₀ w K))
      =O[𝓝 0] fun η : ℝ => η ^ 3 := by
  let Hlin : Domain → EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun D => (H D).toLinearMap
  rcases fullv_induction_bounds hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hδ hR hCH hv_pos hg_taylor K le_rfl
    with ⟨η₀, _, _, _, D, hη₀, _, _, _, _, hK⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖gE‖ * D, Eventually.mono (Metric.ball_mem_nhds 0 hη₀) fun η hη => ?_⟩
  change η ∈ Metric.ball 0 η₀ at hη
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hη
  have hinner_eq : @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
        ((liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η K).2.2 -
          frozenGradAdamWTheta gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w η K) -
      η ^ 2 * @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
        (fullVTangentDisp gFrozen Hlin s β₁ β₂ ε lam θ₀ m₀ v₀ w K) =
      @inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
        (((liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η K).2.2 -
            frozenGradAdamWTheta gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w η K) -
          η ^ 2 • fullVTangentDisp gFrozen Hlin s β₁ β₂ ε lam θ₀ m₀ v₀ w K) := by
    simp only [inner_sub_right, real_inner_smul_right]
  rw [hinner_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  calc |@inner ℝ (EuclideanSpace ℝ (Fin d)) _ gE
          (((liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η K).2.2 -
              frozenGradAdamWTheta gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w η K) -
            η ^ 2 • fullVTangentDisp gFrozen Hlin s β₁ β₂ ε lam θ₀ m₀ v₀ w K)|
      ≤ ‖gE‖ * ‖((liveAdamWState gLive s β₁ β₂ ε lam θ₀ m₀ v₀ w η K).2.2 -
          frozenGradAdamWTheta gFrozen s β₁ β₂ ε lam θ₀ m₀ v₀ w η K) -
        η ^ 2 • fullVTangentDisp gFrozen Hlin s β₁ β₂ ε lam θ₀ m₀ v₀ w K‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ ‖gE‖ * (D * |η| ^ 3) := mul_le_mul_of_nonneg_left (hK η hη.le).2.2.2 (norm_nonneg gE)
    _ = ‖gE‖ * D * |η| ^ 3 := by ring

end FullVTangent

end Papers.arxiv_2606_29554
