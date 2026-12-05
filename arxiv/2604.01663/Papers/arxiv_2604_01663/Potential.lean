module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "One-Parameter
   Family of Elliptic Sine-Gordon Equations", arXiv:2604.01663 (v1),
   https://arxiv.org/abs/2604.01663. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

/-!
# One-Parameter Elliptic Sine-Gordon Potential and Extrema Classification

Formalizes the potential `V(φ, m) = cn(φ, m) / dn²(φ, m)` (`0 ≤ m ≤ 1`), its sine-Gordon (`m = 0`)
and sinh-Gordon (`m = 1` and `m → 1⁻`) limits, its first and second derivatives, and the complete
classification of its extrema and global bounds in the regimes `0 < m ≤ 1/2` and `1/2 < m < 1`
(Section III of Khare and Saxena, `arXiv:2604.01663v1`).

## Main declarations

* `Papers.arxiv_2604_01663.ellipticPotential`: potential `V(φ, m)`.
* `Papers.arxiv_2604_01663.ellipticPotentialDeriv` and
  `Papers.arxiv_2604_01663.ellipticPotentialSecondDeriv`: exact first and second derivatives.
* `Papers.arxiv_2604_01663.IsEllipticSineGordon` and
  `Papers.arxiv_2604_01663.IsStaticEllipticSineGordon`: time-dependent and static field equations.
* `Papers.arxiv_2604_01663.tendsto_ellipticPotential_nhdsLT_one`: limit `V(φ, m) → cosh φ`
  as `m → 1⁻`.
* `Papers.arxiv_2604_01663.hasDerivAt_ellipticPotential` and
  `Papers.arxiv_2604_01663.hasDerivAt_ellipticPotentialDeriv`: derivatives for `0 ≤ m < 1`.
* `Papers.arxiv_2604_01663.ellipticPotentialDeriv_eq_zero_iff_of_le_half` and
  `Papers.arxiv_2604_01663.ellipticPotentialDeriv_eq_zero_iff_of_gt_half`: extrema
  classification for `0 < m ≤ 1/2` and `1/2 < m < 1`.
* `Papers.arxiv_2604_01663.exists_kink_vacuum_of_gt_half`: existence of the symmetric vacuum
  `φ_c ∈ (0, 2 K(m))` satisfying `cn(±φ_c, m) = -√((1 - m) / m)` for `1/2 < m < 1`.

## Source correspondence

* Equations `(\ref{1})`, `(\ref{1.1})`–`(\ref{1.8})` and Cases I–II in
  `sghg4.tex` (`arXiv:2604.01663v1`).

## Formalization Notes

* In Eq. `(\ref{1.7})` (`sghg4.tex:161`), `V'(φ)` is printed with a stray factor `β` inside
  `sn(β φ, m)` and denominator `dn⁴(φ, m)`; the true derivative is
  `sn(φ, m) / dn³(φ, m) * (dn²(φ, m) - 2(1 - m))`, which matches `V''(φ)` on the following line.
-/

public section

namespace Papers.arxiv_2604_01663

open Filter Real Set TauCeti.Real
open scoped Topology

/-- The one-parameter elliptic sine-Gordon potential `V(φ, m) = cn(φ, m) / dn²(φ, m)` for
`0 ≤ m < 1` (with `k = √m` in `TauCeti.Real`), extended continuously to `V(φ, 1) = cosh φ`. -/
noncomputable def ellipticPotential (m φ : ℝ) : ℝ :=
  if m = 1 then cosh φ
  else jacobiCn (√m) φ / jacobiDn (√m) φ ^ 2

/-- The exact first derivative `V'(φ, m) = sn(φ, m) / dn³(φ, m) * (dn²(φ, m) - 2(1 - m))` for
`0 ≤ m < 1`, extended to `sinh φ` at `m = 1`. -/
noncomputable def ellipticPotentialDeriv (m φ : ℝ) : ℝ :=
  if m = 1 then sinh φ
  else jacobiSn (√m) φ / jacobiDn (√m) φ ^ 3 * (jacobiDn (√m) φ ^ 2 - 2 * (1 - m))

/-- The exact second derivative
`V''(φ, m) = (5 - 4m) cn(φ, m) / dn²(φ, m) - 6(1 - m) cn(φ, m) / dn⁴(φ, m)` for `0 ≤ m < 1`,
extended to `cosh φ` at `m = 1`. -/
noncomputable def ellipticPotentialSecondDeriv (m φ : ℝ) : ℝ :=
  if m = 1 then cosh φ
  else (5 - 4 * m) * jacobiCn (√m) φ / jacobiDn (√m) φ ^ 2 -
    6 * (1 - m) * jacobiCn (√m) φ / jacobiDn (√m) φ ^ 4

theorem ellipticPotential_of_ne_one {m : ℝ} (hm : m ≠ 1) (φ : ℝ) :
    ellipticPotential m φ = jacobiCn (√m) φ / jacobiDn (√m) φ ^ 2 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hm

theorem ellipticPotentialDeriv_of_ne_one {m : ℝ} (hm : m ≠ 1) (φ : ℝ) :
    ellipticPotentialDeriv m φ =
      jacobiSn (√m) φ / jacobiDn (√m) φ ^ 3 * (jacobiDn (√m) φ ^ 2 - 2 * (1 - m)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hm

theorem ellipticPotentialSecondDeriv_of_ne_one {m : ℝ} (hm : m ≠ 1) (φ : ℝ) :
    ellipticPotentialSecondDeriv m φ =
      (5 - 4 * m) * jacobiCn (√m) φ / jacobiDn (√m) φ ^ 2 -
        6 * (1 - m) * jacobiCn (√m) φ / jacobiDn (√m) φ ^ 4 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hm

@[simp]
theorem ellipticPotential_zero_modulus (φ : ℝ) : ellipticPotential 0 φ = cos φ := by
  simp [ellipticPotential_of_ne_one]

@[simp]
theorem ellipticPotential_one_modulus (φ : ℝ) : ellipticPotential 1 φ = cosh φ :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem ellipticPotentialDeriv_zero_modulus (φ : ℝ) : ellipticPotentialDeriv 0 φ = -sin φ := by
  rw [ellipticPotentialDeriv_of_ne_one (by norm_num)]
  simp only [sqrt_zero, jacobiSn_zero_modulus, jacobiDn_zero_modulus, Pi.one_apply, one_pow,
    div_one, sub_zero]
  ring

@[simp]
theorem ellipticPotentialDeriv_one_modulus (φ : ℝ) : ellipticPotentialDeriv 1 φ = sinh φ :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem ellipticPotentialSecondDeriv_zero_modulus (φ : ℝ) :
    ellipticPotentialSecondDeriv 0 φ = -cos φ := by
  rw [ellipticPotentialSecondDeriv_of_ne_one (by norm_num)]
  simp only [sqrt_zero, jacobiCn_zero_modulus, jacobiDn_zero_modulus, Pi.one_apply, one_pow,
    div_one, mul_zero, sub_zero, mul_one]
  ring

@[simp]
theorem ellipticPotentialSecondDeriv_one_modulus (φ : ℝ) :
    ellipticPotentialSecondDeriv 1 φ = cosh φ :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Hyperbolic limit (`\ref{1.5a}`): as `m → 1⁻`, `V(φ, m) → cosh φ = V(φ, 1)`. -/
theorem tendsto_ellipticPotential_nhdsLT_one (φ : ℝ) :
    Tendsto (fun m ↦ ellipticPotential m φ) (𝓝[<] 1) (𝓝 (ellipticPotential 1 φ)) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_sqrt.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with m hm
      rw [mem_Iio] at hm ⊢
      exact (sqrt_lt' zero_lt_one).2 (by simpa using hm)
  have hcn : Tendsto (fun m ↦ jacobiCn (√m) φ) (𝓝[<] 1) (𝓝 (1 / cosh φ)) :=
    (tendsto_jacobiCn_nhdsLT_one φ).comp hsqrt
  have hdn : Tendsto (fun m ↦ jacobiDn (√m) φ) (𝓝[<] 1) (𝓝 (1 / cosh φ)) :=
    (tendsto_jacobiDn_nhdsLT_one φ).comp hsqrt
  have hlim : Tendsto (fun m ↦ jacobiCn (√m) φ / jacobiDn (√m) φ ^ 2)
      (𝓝[<] 1) (𝓝 ((1 / cosh φ) / (1 / cosh φ) ^ 2)) :=
    hcn.div (hdn.pow 2) (by positivity)
  have hval : (1 / cosh φ) / (1 / cosh φ) ^ 2 = ellipticPotential 1 φ := by
    rw [ellipticPotential_one_modulus]
    have hc : cosh φ ≠ 0 := (cosh_pos φ).ne'
    field_simp
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m hm
  exact (ellipticPotential_of_ne_one (ne_of_lt hm) φ).symm

/-- A twice-differentiable field `φ(t, x)` solves the `(1 + 1)`-dimensional elliptic sine-Gordon
equation `∂_t^2 φ - ∂_x^2 φ + V'(φ, m) = 0` (`\ref{1.1}`). -/
def IsEllipticSineGordon (m : ℝ) (φ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x, Differentiable ℝ (fun t ↦ φ t x) ∧ Differentiable ℝ (deriv fun t ↦ φ t x)) ∧
  (∀ t, Differentiable ℝ (fun x ↦ φ t x) ∧ Differentiable ℝ (deriv fun x ↦ φ t x)) ∧
  ∀ t x, deriv (deriv fun s ↦ φ s x) t - deriv (deriv fun y ↦ φ t y) x +
    ellipticPotentialDeriv m (φ t x) = 0

/-- A twice-differentiable static profile `φ(x)` solves `φ''(x) = V'(φ(x), m)`. -/
def IsStaticEllipticSineGordon (m : ℝ) (φ : ℝ → ℝ) : Prop :=
  Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
    ∀ x, deriv (deriv φ) x = ellipticPotentialDeriv m (φ x)

theorem isEllipticSineGordon_iff (m : ℝ) (φ : ℝ → ℝ → ℝ) :
    IsEllipticSineGordon m φ ↔
      (∀ x, Differentiable ℝ (fun t ↦ φ t x) ∧ Differentiable ℝ (deriv fun t ↦ φ t x)) ∧
      (∀ t, Differentiable ℝ (fun x ↦ φ t x) ∧ Differentiable ℝ (deriv fun x ↦ φ t x)) ∧
      ∀ t x, deriv (deriv fun s ↦ φ s x) t - deriv (deriv fun y ↦ φ t y) x +
        ellipticPotentialDeriv m (φ t x) = 0 :=
  Iff.rfl

theorem isStaticEllipticSineGordon_iff (m : ℝ) (φ : ℝ → ℝ) :
    IsStaticEllipticSineGordon m φ ↔
      Differentiable ℝ φ ∧ Differentiable ℝ (deriv φ) ∧
        ∀ x, deriv (deriv φ) x = ellipticPotentialDeriv m (φ x) :=
  Iff.rfl

/-- At `m = 0`, `IsEllipticSineGordon 0 φ` reduces to `∂_t^2 φ - ∂_x^2 φ - sin φ = 0` (`\ref{1.4}`),
and after shifting `φ(t, x) = θ(t, x) + π` gives `∂_t^2 θ - ∂_x^2 θ + sin θ = 0` (`\ref{1.5}`). -/
theorem isEllipticSineGordon_zero_iff (φ : ℝ → ℝ → ℝ) :
    IsEllipticSineGordon 0 φ ↔
      (∀ x, Differentiable ℝ (fun t ↦ φ t x) ∧ Differentiable ℝ (deriv fun t ↦ φ t x)) ∧
      (∀ t, Differentiable ℝ (fun x ↦ φ t x) ∧ Differentiable ℝ (deriv fun x ↦ φ t x)) ∧
      ∀ t x, deriv (deriv fun s ↦ φ s x) t - deriv (deriv fun y ↦ φ t y) x -
        sin (φ t x) = 0 := by
  simp only [IsEllipticSineGordon, ellipticPotentialDeriv_zero_modulus, ← sub_eq_add_neg]

/-- Shifting `φ(t, x) = θ(t, x) + π` at `m = 0` flips `-sin φ` to `+sin θ` (`\ref{1.5}`). -/
theorem isEllipticSineGordon_zero_add_pi_iff (θ : ℝ → ℝ → ℝ) :
    IsEllipticSineGordon 0 (fun t x ↦ θ t x + π) ↔
      (∀ x, Differentiable ℝ (fun t ↦ θ t x) ∧ Differentiable ℝ (deriv fun t ↦ θ t x)) ∧
      (∀ t, Differentiable ℝ (fun x ↦ θ t x) ∧ Differentiable ℝ (deriv fun x ↦ θ t x)) ∧
      ∀ t x, deriv (deriv fun s ↦ θ s x) t - deriv (deriv fun y ↦ θ t y) x +
        sin (θ t x) = 0 := by
  rw [isEllipticSineGordon_zero_iff]
  have hd : ∀ (f : ℝ → ℝ), (deriv fun s ↦ f s + π) = deriv f := fun f ↦ by
    ext s; simp
  have hdiff : ∀ (f : ℝ → ℝ), Differentiable ℝ (fun s ↦ f s + π) ↔ Differentiable ℝ f :=
    fun f ↦ differentiable_add_const_iff π
  simp only [hd, hdiff, sin_add_pi, sub_neg_eq_add]

/-- At `m = 1`, `IsEllipticSineGordon 1 φ` reduces to the sinh-Gordon equation
`∂_t^2 φ - ∂_x^2 φ + sinh φ = 0` (`\ref{1.6}`). -/
theorem isEllipticSineGordon_one_iff (φ : ℝ → ℝ → ℝ) :
    IsEllipticSineGordon 1 φ ↔
      (∀ x, Differentiable ℝ (fun t ↦ φ t x) ∧ Differentiable ℝ (deriv fun t ↦ φ t x)) ∧
      (∀ t, Differentiable ℝ (fun x ↦ φ t x) ∧ Differentiable ℝ (deriv fun x ↦ φ t x)) ∧
      ∀ t x, deriv (deriv fun s ↦ φ s x) t - deriv (deriv fun y ↦ φ t y) x +
        sinh (φ t x) = 0 := by
  simp only [IsEllipticSineGordon, ellipticPotentialDeriv_one_modulus]

/-! ### Basic Identities and Derivatives for `0 ≤ m < 1` -/

theorem sqrt_param_sq {m : ℝ} (hm0 : 0 ≤ m) : (√m) ^ 2 = m :=
  sq_sqrt hm0

theorem sqrt_param_sq_lt_one {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) : (√m) ^ 2 < 1 := by
  rwa [sq_sqrt hm0]

theorem jacobiDn_param_pos {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (φ : ℝ) :
    0 < jacobiDn (√m) φ :=
  jacobiDn_pos (sqrt_param_sq_lt_one hm0 hm1) φ

theorem jacobiDn_param_sq {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (φ : ℝ) :
    jacobiDn (√m) φ ^ 2 = 1 - m * jacobiSn (√m) φ ^ 2 := by
  rw [jacobiDn_sq (sqrt_param_sq_lt_one hm0 hm1).le, sq_sqrt hm0]

theorem jacobiDn_param_sq_eq_cn {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (φ : ℝ) :
    jacobiDn (√m) φ ^ 2 = 1 - m + m * jacobiCn (√m) φ ^ 2 := by
  have h1 := jacobiDn_param_sq hm0 hm1 φ
  have h2 := jacobiSn_sq_add_jacobiCn_sq (√m) φ
  linear_combination h1 - m * h2

/-- Lower and upper bounds `√(1 - m) ≤ dn(φ, m) ≤ 1` (`sghg4.tex:170`). -/
theorem sqrt_one_sub_le_jacobiDn {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (φ : ℝ) :
    √(1 - m) ≤ jacobiDn (√m) φ := by
  rw [← sqrt_sq (jacobiDn_param_pos hm0 hm1 φ).le, jacobiDn_param_sq hm0 hm1 φ]
  refine sqrt_le_sqrt ?_
  have hsn : jacobiSn (√m) φ ^ 2 ≤ 1 := by
    nlinarith [jacobiSn_sq_add_jacobiCn_sq (√m) φ, sq_nonneg (jacobiCn (√m) φ)]
  nlinarith

/-- First derivative of the elliptic potential for `0 ≤ m < 1` (repaired Eq. `(\ref{1.7})`). -/
theorem hasDerivAt_ellipticPotential {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (φ : ℝ) :
    HasDerivAt (ellipticPotential m) (ellipticPotentialDeriv m φ) φ := by
  have hk := sqrt_param_sq_lt_one hm0 hm1
  have hdn : jacobiDn (√m) φ ≠ 0 := (jacobiDn_param_pos hm0 hm1 φ).ne'
  have hfun : ellipticPotential m = fun ψ ↦ jacobiCn (√m) ψ / jacobiDn (√m) ψ ^ 2 :=
    funext (ellipticPotential_of_ne_one hm1.ne)
  rw [hfun, ellipticPotentialDeriv_of_ne_one hm1.ne]
  have hnum := hasDerivAt_jacobiCn hk φ
  have hden : HasDerivAt (fun ψ ↦ jacobiDn (√m) ψ ^ 2)
      (2 * jacobiDn (√m) φ * (-(√m) ^ 2 * jacobiSn (√m) φ * jacobiCn (√m) φ)) φ := by
    simpa using (hasDerivAt_jacobiDn hk φ).fun_pow 2
  refine (hnum.fun_div hden (pow_ne_zero 2 hdn)).congr_deriv ?_
  have hdn2 := jacobiDn_param_sq_eq_cn hm0 hm1 φ
  rw [sq_sqrt hm0]
  field_simp
  linear_combination -2 * jacobiSn (√m) φ * hdn2

/-- Second derivative of the elliptic potential for `0 ≤ m < 1` (Eq. `(\ref{1.7})`). -/
theorem hasDerivAt_ellipticPotentialDeriv {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (φ : ℝ) :
    HasDerivAt (ellipticPotentialDeriv m) (ellipticPotentialSecondDeriv m φ) φ := by
  have hk := sqrt_param_sq_lt_one hm0 hm1
  have hdn : jacobiDn (√m) φ ≠ 0 := (jacobiDn_param_pos hm0 hm1 φ).ne'
  have hfun : ellipticPotentialDeriv m = fun ψ ↦
      jacobiSn (√m) ψ / jacobiDn (√m) ψ ^ 3 * (jacobiDn (√m) ψ ^ 2 - 2 * (1 - m)) :=
    funext (ellipticPotentialDeriv_of_ne_one hm1.ne)
  rw [hfun, ellipticPotentialSecondDeriv_of_ne_one hm1.ne]
  have hq : HasDerivAt (fun ψ ↦ jacobiSn (√m) ψ / jacobiDn (√m) ψ ^ 3)
      ((jacobiCn (√m) φ * jacobiDn (√m) φ * jacobiDn (√m) φ ^ 3 -
        jacobiSn (√m) φ * (3 * jacobiDn (√m) φ ^ 2 *
          (-(√m) ^ 2 * jacobiSn (√m) φ * jacobiCn (√m) φ))) /
        (jacobiDn (√m) φ ^ 3) ^ 2) φ := by
    refine (hasDerivAt_jacobiSn hk φ).fun_div ?_ (pow_ne_zero 3 hdn)
    simpa using (hasDerivAt_jacobiDn hk φ).fun_pow 3
  have hf : HasDerivAt (fun ψ ↦ jacobiDn (√m) ψ ^ 2 - 2 * (1 - m))
      (2 * jacobiDn (√m) φ * (-(√m) ^ 2 * jacobiSn (√m) φ * jacobiCn (√m) φ)) φ := by
    simpa using ((hasDerivAt_jacobiDn hk φ).fun_pow 2).sub_const (2 * (1 - m))
  refine (hq.fun_mul hf).congr_deriv ?_
  have hdn2 := jacobiDn_param_sq hm0 hm1 φ
  rw [sq_sqrt hm0]
  field_simp
  rw [hdn2]
  ring

/-! ### Extrema Classification (`\ref{1.8}` and Cases I–II) -/

/-- Critical-point condition `V'(φ, m) = 0 ↔ sn(φ, m) = 0 ∨ dn(φ, m) = √(2(1 - m))`
(`\ref{1.8}`). -/
theorem ellipticPotentialDeriv_eq_zero_iff {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (φ : ℝ) :
    ellipticPotentialDeriv m φ = 0 ↔
      jacobiSn (√m) φ = 0 ∨ jacobiDn (√m) φ = √(2 * (1 - m)) := by
  rw [ellipticPotentialDeriv_of_ne_one hm1.ne]
  have hdn : jacobiDn (√m) φ ≠ 0 := (jacobiDn_param_pos hm0 hm1 φ).ne'
  rw [mul_eq_zero, div_eq_zero_iff, pow_eq_zero_iff (by norm_num), or_iff_left hdn, sub_eq_zero]
  refine or_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← sqrt_sq (jacobiDn_param_pos hm0 hm1 φ).le, h]
  · rw [h, sq_sqrt (by linarith)]

/-- Case I (`0 < m ≤ 1/2`): extrema occur solely when `sn(φ, m) = 0`. -/
theorem ellipticPotentialDeriv_eq_zero_iff_of_le_half {m : ℝ} (hm0 : 0 < m) (hmh : m ≤ 1 / 2)
    (φ : ℝ) :
    ellipticPotentialDeriv m φ = 0 ↔ jacobiSn (√m) φ = 0 := by
  have hm1 : m < 1 := by linarith
  rw [ellipticPotentialDeriv_eq_zero_iff hm0.le hm1 φ, or_iff_left_iff_imp]
  intro hdn
  have hdn2 : jacobiDn (√m) φ ^ 2 = 2 * (1 - m) := by
    rw [hdn, sq_sqrt (by linarith)]
  rw [jacobiDn_param_sq hm0.le hm1 φ] at hdn2
  have hsn_sq : m * jacobiSn (√m) φ ^ 2 = 2 * m - 1 := by linarith
  have hle : m * jacobiSn (√m) φ ^ 2 ≤ 0 := by linarith
  have hge : 0 ≤ m * jacobiSn (√m) φ ^ 2 := mul_nonneg hm0.le (sq_nonneg _)
  have hzero : m * jacobiSn (√m) φ ^ 2 = 0 := le_antisymm hle hge
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hm0.ne')

@[simp]
theorem ellipticPotential_at_zero {m : ℝ} (hm1 : m ≠ 1) : ellipticPotential m 0 = 1 := by
  simp [ellipticPotential_of_ne_one hm1]

theorem ellipticPotentialSecondDeriv_at_zero {m : ℝ} (hm1 : m ≠ 1) :
    ellipticPotentialSecondDeriv m 0 = 2 * m - 1 := by
  rw [ellipticPotentialSecondDeriv_of_ne_one hm1]
  simp only [jacobiCn_zero, jacobiDn_zero, one_pow, mul_one, div_one]
  ring

theorem ellipticPotential_at_two_mul_legendreK {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ellipticPotential m (2 * legendreK (√m)) = -1 := by
  have hk := sqrt_param_sq_lt_one hm0 hm1
  rw [ellipticPotential_of_ne_one hm1.ne]
  have hcn : jacobiCn (√m) (2 * legendreK (√m)) = -1 := by
    simpa using jacobiCn_antiperiodic hk 0
  have hdn : jacobiDn (√m) (2 * legendreK (√m)) = 1 := by
    simpa using jacobiDn_periodic hk 0
  rw [hcn, hdn]
  norm_num

theorem ellipticPotential_at_neg_two_mul_legendreK {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    ellipticPotential m (-(2 * legendreK (√m))) = -1 := by
  have hk := sqrt_param_sq_lt_one hm0 hm1
  rw [ellipticPotential_of_ne_one hm1.ne]
  have hcn : jacobiCn (√m) (-(2 * legendreK (√m))) = -1 := by
    rw [jacobiCn_neg]; simpa using jacobiCn_antiperiodic hk 0
  have hdn : jacobiDn (√m) (-(2 * legendreK (√m))) = 1 := by
    rw [jacobiDn_neg]; simpa using jacobiDn_periodic hk 0
  rw [hcn, hdn]
  norm_num

/-- Global bounds `-1 ≤ V(φ, m) ≤ 1` in Case I (`0 ≤ m ≤ 1/2`). -/
theorem abs_ellipticPotential_le_one_of_le_half {m : ℝ} (hm0 : 0 ≤ m) (hmh : m ≤ 1 / 2)
    (φ : ℝ) : |ellipticPotential m φ| ≤ 1 := by
  have hm1 : m < 1 := by linarith
  rw [ellipticPotential_of_ne_one hm1.ne, abs_div, abs_pow,
    abs_of_pos (jacobiDn_param_pos hm0 hm1 φ),
    div_le_one (pow_pos (jacobiDn_param_pos hm0 hm1 φ) 2)]
  have hdn2 := jacobiDn_param_sq_eq_cn hm0 hm1 φ
  have hcn2 : jacobiCn (√m) φ ^ 2 ≤ 1 := by
    nlinarith [jacobiSn_sq_add_jacobiCn_sq (√m) φ, sq_nonneg (jacobiSn (√m) φ)]
  have hfact : 0 ≤ (1 - jacobiCn (√m) φ ^ 2) * ((1 - m) ^ 2 - m ^ 2 * jacobiCn (√m) φ ^ 2) :=
    mul_nonneg (by linarith) (by nlinarith [sq_nonneg (jacobiCn (√m) φ)])
  have hsq : |jacobiCn (√m) φ| ^ 2 ≤ (jacobiDn (√m) φ ^ 2) ^ 2 := by
    rw [sq_abs, hdn2]
    linarith
  nlinarith [abs_nonneg (jacobiCn (√m) φ), pow_nonneg (jacobiDn_param_pos hm0 hm1 φ).le 2]

/-- Case II (`1/2 < m < 1`): extrema split into `sn(φ, m) = 0` and
`cn(φ, m) = ±√((1 - m) / m)`. -/
theorem ellipticPotentialDeriv_eq_zero_iff_of_gt_half {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1)
    (φ : ℝ) :
    ellipticPotentialDeriv m φ = 0 ↔
      jacobiSn (√m) φ = 0 ∨
        jacobiCn (√m) φ = √((1 - m) / m) ∨ jacobiCn (√m) φ = -√((1 - m) / m) := by
  have hm0 : 0 ≤ m := by linarith
  rw [ellipticPotentialDeriv_eq_zero_iff hm0 hm1 φ]
  refine or_congr Iff.rfl ?_
  have hpos1 : 0 ≤ 2 * (1 - m) := by linarith
  have hpos2 : 0 ≤ (1 - m) / m := div_nonneg (by linarith) hm0
  constructor
  · intro h
    have hdn2 : jacobiDn (√m) φ ^ 2 = 2 * (1 - m) := by rw [h, sq_sqrt hpos1]
    rw [jacobiDn_param_sq_eq_cn hm0 hm1 φ] at hdn2
    have hcn2 : jacobiCn (√m) φ ^ 2 = (1 - m) / m := by
      rw [eq_div_iff (by linarith)]
      linarith
    have habs : |jacobiCn (√m) φ| = √((1 - m) / m) := by
      rw [← sqrt_sq_eq_abs, hcn2]
    rcases abs_cases (jacobiCn (√m) φ) with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl (h1 ▸ habs)
    · exact Or.inr (neg_eq_iff_eq_neg.mp (h1 ▸ habs))
  · rintro (h | h)
    · have hdn2 : jacobiDn (√m) φ ^ 2 = 2 * (1 - m) := by
        rw [jacobiDn_param_sq_eq_cn hm0 hm1 φ, h, sq_sqrt hpos2, mul_div_cancel₀ _ (by linarith)]
        ring
      rw [← sqrt_sq (jacobiDn_param_pos hm0 hm1 φ).le, hdn2]
    · have hdn2 : jacobiDn (√m) φ ^ 2 = 2 * (1 - m) := by
        rw [jacobiDn_param_sq_eq_cn hm0 hm1 φ, h, neg_sq, sq_sqrt hpos2,
          mul_div_cancel₀ _ (by linarith)]
        ring
      rw [← sqrt_sq (jacobiDn_param_pos hm0 hm1 φ).le, hdn2]

/-- Global minimum value `-1 / (2 √(m(1 - m)))` and positive convexity at
`cn(φ, m) = -√((1 - m) / m)` for `1/2 < m < 1`. -/
theorem ellipticPotential_of_jacobiCn_eq_neg_sqrt {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) {φ : ℝ}
    (hcn : jacobiCn (√m) φ = -√((1 - m) / m)) :
    ellipticPotential m φ = -1 / (2 * √(m * (1 - m))) ∧
      0 < ellipticPotentialSecondDeriv m φ := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hdn2 : jacobiDn (√m) φ ^ 2 = 2 * (1 - m) := by
    rw [jacobiDn_param_sq_eq_cn hm0.le hm1 φ, hcn, neg_sq, sq_sqrt (div_nonneg h1m.le hm0.le),
      mul_div_cancel₀ _ hm0.ne']
    ring
  have hsq_rel : √((1 - m) / m) * √(m * (1 - m)) = 1 - m := by
    rw [← sqrt_mul (div_nonneg h1m.le hm0.le), ← mul_assoc, div_mul_cancel₀ _ hm0.ne', ← sq,
      sqrt_sq h1m.le]
  refine ⟨?_, ?_⟩
  · rw [ellipticPotential_of_ne_one hm1.ne, hcn, hdn2]
    have hprod : 2 * √(m * (1 - m)) ≠ 0 := by positivity
    rw [div_eq_div_iff (by positivity) hprod]
    linarith [hsq_rel]
  · rw [ellipticPotentialSecondDeriv_of_ne_one hm1.ne, hcn,
      show jacobiDn (√m) φ ^ 4 = (jacobiDn (√m) φ ^ 2) ^ 2 by ring, hdn2]
    have hval : (5 - 4 * m) * -√((1 - m) / m) / (2 * (1 - m)) -
        6 * (1 - m) * -√((1 - m) / m) / (2 * (1 - m)) ^ 2 =
        (2 * m - 1) / (1 - m) * √((1 - m) / m) := by
      field_simp
      ring
    rw [hval]
    have hpos : 0 < √((1 - m) / m) := sqrt_pos.2 (div_pos h1m hm0)
    exact mul_pos (div_pos (by linarith) h1m) hpos

/-- Global maximum value `+1 / (2 √(m(1 - m)))` and negative concavity at
`cn(φ, m) = +√((1 - m) / m)` for `1/2 < m < 1`. -/
theorem ellipticPotential_of_jacobiCn_eq_pos_sqrt {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) {φ : ℝ}
    (hcn : jacobiCn (√m) φ = √((1 - m) / m)) :
    ellipticPotential m φ = 1 / (2 * √(m * (1 - m))) ∧
      ellipticPotentialSecondDeriv m φ < 0 := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have hdn2 : jacobiDn (√m) φ ^ 2 = 2 * (1 - m) := by
    rw [jacobiDn_param_sq_eq_cn hm0.le hm1 φ, hcn, sq_sqrt (div_nonneg h1m.le hm0.le),
      mul_div_cancel₀ _ hm0.ne']
    ring
  have hsq_rel : √((1 - m) / m) * √(m * (1 - m)) = 1 - m := by
    rw [← sqrt_mul (div_nonneg h1m.le hm0.le), ← mul_assoc, div_mul_cancel₀ _ hm0.ne', ← sq,
      sqrt_sq h1m.le]
  refine ⟨?_, ?_⟩
  · rw [ellipticPotential_of_ne_one hm1.ne, hcn, hdn2]
    have hprod : 2 * √(m * (1 - m)) ≠ 0 := by positivity
    rw [div_eq_div_iff (by positivity) hprod]
    linarith [hsq_rel]
  · rw [ellipticPotentialSecondDeriv_of_ne_one hm1.ne, hcn,
      show jacobiDn (√m) φ ^ 4 = (jacobiDn (√m) φ ^ 2) ^ 2 by ring, hdn2]
    have hval : (5 - 4 * m) * √((1 - m) / m) / (2 * (1 - m)) -
        6 * (1 - m) * √((1 - m) / m) / (2 * (1 - m)) ^ 2 =
        -((2 * m - 1) / (1 - m) * √((1 - m) / m)) := by
      field_simp
      ring
    rw [hval, neg_lt_zero]
    have hpos : 0 < √((1 - m) / m) := sqrt_pos.2 (div_pos h1m hm0)
    exact mul_pos (div_pos (by linarith) h1m) hpos

/-- Global bounds `|V(φ, m)| ≤ 1 / (2 √(m(1 - m)))` in Case II (`1/2 < m < 1`). -/
theorem abs_ellipticPotential_le_of_gt_half {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) (φ : ℝ) :
    |ellipticPotential m φ| ≤ 1 / (2 * √(m * (1 - m))) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  rw [ellipticPotential_of_ne_one hm1.ne, abs_div, abs_pow,
    abs_of_pos (jacobiDn_param_pos hm0.le hm1 φ)]
  have hdn_pos : 0 < jacobiDn (√m) φ := jacobiDn_param_pos hm0.le hm1 φ
  have hprod_pos : 0 < 2 * √(m * (1 - m)) := by positivity
  rw [div_le_div_iff₀ (pow_pos hdn_pos 2) hprod_pos, one_mul, jacobiDn_param_sq_eq_cn hm0.le hm1 φ]
  have hamgm : 0 ≤ (√m * |jacobiCn (√m) φ| - √(1 - m)) ^ 2 := sq_nonneg _
  have hsq1 : (√m) ^ 2 = m := sq_sqrt hm0.le
  have hsq2 : (√(1 - m)) ^ 2 = 1 - m := sq_sqrt h1m.le
  have hsq3 : |jacobiCn (√m) φ| ^ 2 = jacobiCn (√m) φ ^ 2 := sq_abs _
  have hmul : √m * √(1 - m) = √(m * (1 - m)) := (sqrt_mul hm0.le (1 - m)).symm
  have hid : |jacobiCn (√m) φ| * (2 * √(m * (1 - m))) +
      (√m * |jacobiCn (√m) φ| - √(1 - m)) ^ 2 = 1 - m + m * jacobiCn (√m) φ ^ 2 := by
    linear_combination m * hsq3 + |jacobiCn (√m) φ| ^ 2 * hsq1 + hsq2 - 2 * |jacobiCn (√m) φ| * hmul
  linarith

/-- For `1/2 < m < 1`, there exists `φ_c ∈ (0, 2 K(m))` such that
`cn(±φ_c, m) = -√((1 - m) / m)` and `sn(φ_c, m) = √((2m - 1) / m) > 0`. -/
theorem exists_kink_vacuum_of_gt_half {m : ℝ} (hmh : 1 / 2 < m) (hm1 : m < 1) :
    ∃ φc : ℝ, 0 < φc ∧ φc < 2 * legendreK (√m) ∧
      jacobiCn (√m) φc = -√((1 - m) / m) ∧
      jacobiCn (√m) (-φc) = -√((1 - m) / m) ∧
      jacobiSn (√m) φc = √((2 * m - 1) / m) := by
  have hm0 : 0 < m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h2m1 : 0 < 2 * m - 1 := by linarith
  have hk := sqrt_param_sq_lt_one hm0.le hm1
  let target : ℝ := -√((1 - m) / m)
  have ht_ge : -1 ≤ target := by
    dsimp [target]
    rw [neg_le_neg_iff, sqrt_le_one, div_le_one hm0]
    linarith
  have ht_le : target ≤ 1 := by
    dsimp [target]
    have : 0 ≤ √((1 - m) / m) := sqrt_nonneg _
    linarith
  let θ : ℝ := arccos target
  have hθ0 : 0 ≤ θ := arccos_nonneg target
  have hθpi : θ ≤ π := arccos_le_pi target
  have hcos : cos θ = target := cos_arccos ht_ge ht_le
  refine ⟨legendreF θ (√m), ?_, ?_, ?_, ?_, ?_⟩
  · have hθ_pos : 0 < θ := by
      refine lt_of_le_of_ne hθ0 fun h ↦ ?_
      rw [← h, cos_zero] at hcos
      dsimp [target] at hcos
      have : 0 ≤ √((1 - m) / m) := sqrt_nonneg _
      linarith
    simpa [legendreF_zero] using (legendreFOrderIso hk).strictMono hθ_pos
  · have hθ_lt : θ < π := by
      refine lt_of_le_of_ne hθpi fun h ↦ ?_
      rw [h, cos_pi] at hcos
      dsimp [target] at hcos
      have hlt : √((1 - m) / m) < 1 :=
        (sqrt_lt' zero_lt_one).2 (by rw [one_pow, div_lt_one hm0]; linarith)
      linarith
    have h2K : 2 * legendreK (√m) = legendreF π (√m) := by
      have := legendreF_add_int_mul_pi hk 0 1
      simpa [legendreF_zero, legendreK_def] using this.symm
    rw [h2K]
    simpa using (legendreFOrderIso hk).strictMono hθ_lt
  · rw [jacobiCn_def, jacobiAm_legendreF hk, hcos]
  · rw [jacobiCn_neg, jacobiCn_def, jacobiAm_legendreF hk, hcos]
  · rw [jacobiSn_def, jacobiAm_legendreF hk]
    have hsin_nonneg : 0 ≤ sin θ := sin_nonneg_of_mem_Icc ⟨hθ0, hθpi⟩
    have hsin_sq : sin θ ^ 2 = (2 * m - 1) / m := by
      have hsc := sin_sq_add_cos_sq θ
      rw [hcos] at hsc
      dsimp [target] at hsc
      rw [neg_sq, sq_sqrt (div_nonneg h1m.le hm0.le)] at hsc
      field_simp at hsc ⊢
      linarith
    rw [← sqrt_sq hsin_nonneg, hsin_sq]

end Papers.arxiv_2604_01663
