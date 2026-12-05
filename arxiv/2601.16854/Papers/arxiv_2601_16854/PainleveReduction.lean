module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irfan Mahmood, Adeena Iqbal, Sohail Mumtaz,
   "Stochastic Analysis of Fifth-Order KdV Soliton in Damping Regime and Reduction to Painlevé
   Second Equation", arXiv:2601.16854 (v1), https://arxiv.org/abs/2601.16854. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16854.Defs
public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.Analysis.SpecialFunctions.Airy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Section 4: Reduction of Momentum Riccati Dynamics to Painlevé II

Formalization of Section 4 of `arXiv:2601.16854v1` (`main.tex`),
using `Real.signedCbrt` (`PaperLib.Analysis.Real.CardanoCubic`) and `Real.airyBi`
(`PaperLib.Analysis.SpecialFunctions.Airy`) under standard Lean axioms.

## Main declarations

- **Logarithmic derivative & affine forcing**: `deriv_expIntegral_div_eq`,
  `isRiccatiQuadraticOn_of_momentumRiccati`, `isRiccatiQuadraticOn_of_momentumRiccati_div`.
- **$C^2$ regularity & $\tau$-substitution**: `IsRiccatiQuadraticOn.contDiffOn_two`,
  `IsRiccatiQuadraticOn.deriv_deriv_eq_mul`, `IsRiccatiQuadraticOn.second_deriv`,
  `riccatiTauProfile`, `riccatiQuadratic_tau_ode`.
- **Painlevé II reduction**: `painleveScaleA`, `painleveScaleB`, `painleveReducedProfile`,
  `riccatiQuadratic_reduces_to_painleveII`, `deriv_deriv_painleveUnscaled_eq`.
- **Airy Cole–Hopf witnesses & counterexamples**: `airyBiPainleveHalf`,
  `airyBi_coleHopf_isRiccatiQuadraticOn`, `airyBi_coleHopf_isPainleveIIOn`,
  `airyBiPullbackRiccati`, `airyBiPullbackRiccati_isRiccatiQuadraticOn`,
  `airyBiPullbackRiccati_three_negTwo_four_isRiccatiQuadraticOn`,
  `airyBiPullbackRiccati_three_negTwo_four_painleveIIOn`, `not_taylor_linear_approx_exact`,
  `not_taylor_linear_approx_exact_at_zero`, `not_riccatiTauProfile_line280_tau_sq`,
  `not_painleveII_literal_lhs_unscaled`, `not_painleveII_without_scaleA_inv`.

## Source correspondence

- Eq. (17) `\ref{r1}` (`main.tex:250`): `deriv_expIntegral_div_eq`.
- Taylor truncation & affine forcing (`main.tex:252-265`): `not_taylor_linear_approx_exact`,
  `isRiccatiQuadraticOn_of_momentumRiccati`.
- Second-order Riccati & $\tau$-ODE (`main.tex:269-285`): `IsRiccatiQuadraticOn.second_deriv`,
  `riccatiQuadratic_tau_ode`.
- Scaling & Eq. (18) `\ref{r2}` (`main.tex:287-291`): `painleveScaleA`, `painleveScaleB`,
  `painleveReducedProfile`, `riccatiQuadratic_reduces_to_painleveII`.
- Odd half-integer Airy solutions (`main.tex:292`): `airyBi_coleHopf_isPainleveIIOn`,
  `airyBiPullbackRiccati_three_negTwo_four_painleveIIOn`.

## Formalization Notes

See `README.md#formalization-notes` §5 for the Taylor truncation shift, the `τ^2` typo
(`main.tex:280`), and the unscaled scaling/LHS notation in `\ref{r2}` (`main.tex:287-290`).
-/

public section

namespace Papers.arxiv_2601_16854

open Set Real
open scoped ContDiff Topology

private theorem deriv_deriv_affine_mul {f : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) (a b c : ℝ) {x : ℝ} (hx : b * x + c ∈ s) :
    deriv (deriv (fun w ↦ a * f (b * w + c))) x = a * b ^ 2 * deriv (deriv f) (b * x + c) := by
  let ψ : ℝ → ℝ := fun w ↦ b * w + c
  have hf_diff := hf.differentiableOn (by norm_num)
  have hdf_diff := (hf.deriv_of_isOpen (m := 1) hs (by norm_num)).differentiableOn (by norm_num)
  have hψ : ∀ w : ℝ, HasDerivAt ψ b w := fun w ↦ by
    simpa [ψ] using ((hasDerivAt_id w).const_mul b).add_const c
  have hfirst : ∀ w ∈ ψ ⁻¹' s,
      deriv (fun u ↦ a * f (b * u + c)) w = a * (deriv f (ψ w) * b) := fun w hw ↦
    (((hf_diff.differentiableAt (hs.mem_nhds hw)).hasDerivAt.comp w (hψ w)).const_mul a).deriv
  have hs' : IsOpen (ψ ⁻¹' s) := hs.preimage (by fun_prop)
  have hev : deriv (fun u ↦ a * f (b * u + c)) =ᶠ[𝓝 x] fun u ↦ a * (deriv f (ψ u) * b) :=
    Filter.eventually_of_mem (hs'.mem_nhds hx) hfirst
  have hdft : DifferentiableAt ℝ (deriv f) (ψ x) := hdf_diff.differentiableAt (hs.mem_nhds hx)
  have hder2 : HasDerivAt (fun u ↦ a * (deriv f (ψ u) * b))
      (a * ((deriv (deriv f) (ψ x) * b) * b)) x :=
    ((hdft.hasDerivAt.comp x (hψ x)).mul_const b).const_mul a
  rw [hev.deriv_eq, hder2.deriv]; ring

/-! ### 1. Affine-Forcing Specialization and Taylor Truncation Erratum -/

/-- Logarithmic derivative identity: for `k(t) = k₀ * expIntegralFactor α t` with `k₀ ≠ 0` and
continuous `α`, `k'(t) / k(t) = α t`. -/
theorem deriv_expIntegral_div_eq {α : ℝ → ℝ} (hα : Continuous α) {k₀ : ℝ} (hk₀ : k₀ ≠ 0)
    (t : ℝ) :
    deriv (fun τ ↦ k₀ * expIntegralFactor α τ) t / (k₀ * expIntegralFactor α t) = α t := by
  rw [((hasDerivAt_expIntegralFactor hα t).const_mul k₀).deriv]
  have hne : expIntegralFactor α t ≠ 0 := (expIntegralFactor_pos α t).ne'
  field_simp [hk₀, hne]

/-- Under `α t * k t = n + m * t` on `s` and `lam = -(4 / 5) * β`, a momentum Riccati solution
satisfies `k' = n + m * t + lam * k^2`. -/
theorem isRiccatiQuadraticOn_of_momentumRiccati {α : ℝ → ℝ} {β n m lam : ℝ}
    {k : ℝ → ℝ} {s : Set ℝ} (hk : IsMomentumRiccatiSolution α β k s)
    (hlam : lam = -(4 / 5 : ℝ) * β) (hforce : ∀ t ∈ s, α t * k t = n + m * t) :
    IsRiccatiQuadraticOn n m lam k s := by
  rcases isMomentumRiccatiSolution_iff.mp hk with ⟨hs, hdiff, hode⟩
  exact isRiccatiQuadraticOn_iff.mpr ⟨hs, hdiff, fun t ht ↦ by
    rw [hode t ht, hforce t ht, hlam]; ring⟩

/-- Division form of `isRiccatiQuadraticOn_of_momentumRiccati` for `α t = (n + m * t) / k t`. -/
theorem isRiccatiQuadraticOn_of_momentumRiccati_div {α : ℝ → ℝ} {β n m lam : ℝ}
    {k : ℝ → ℝ} {s : Set ℝ} (hk : IsMomentumRiccatiSolution α β k s)
    (hlam : lam = -(4 / 5 : ℝ) * β) (hkne : ∀ t ∈ s, k t ≠ 0)
    (hα : ∀ t ∈ s, α t = (n + m * t) / k t) : IsRiccatiQuadraticOn n m lam k s :=
  isRiccatiQuadraticOn_of_momentumRiccati hk hlam fun t ht ↦ by
    rw [hα t ht, div_mul_cancel₀ _ (hkne t ht)]

/-- Counterexample showing `g t = g t₀ + g'(t₀) * t` fails near `t₀` (`g t = t^2` at `t₀ = 1`). -/
theorem not_taylor_linear_approx_exact :
    ¬ ∀ (g : ℝ → ℝ) (t₀ : ℝ), ContDiff ℝ 2 g →
      ∀ᶠ t in 𝓝 t₀, g t = g t₀ + deriv g t₀ * t := by
  intro h
  have heq := (h (fun t : ℝ ↦ t ^ 2) 1 (contDiff_id.pow 2)).self_of_nhds
  have hd : deriv (fun t : ℝ ↦ t ^ 2) 1 = 2 := by simp
  linarith

/-- Even at `t₀ = 0`, `g t = g 0 + g'(0) * t` fails near `0` when `g'' ≠ 0` (`g t = t^2`). -/
theorem not_taylor_linear_approx_exact_at_zero :
    ¬ ∀ (g : ℝ → ℝ), ContDiff ℝ 2 g → ∀ᶠ t in 𝓝 (0 : ℝ), g t = g 0 + deriv g 0 * t := by
  intro h
  have hd : deriv (fun t : ℝ ↦ t ^ 2) 0 = 0 := by simp
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (h (fun t : ℝ ↦ t ^ 2) (contDiff_id.pow 2))
  have hy : min (ε / 2) 1 ^ 2 = 0 := by
    simpa [hd] using hball (show dist (min (ε / 2) 1) 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hε) one_pos)]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  have hpos : (0 : ℝ) < min (ε / 2) 1 := lt_min (half_pos hε) one_pos
  nlinarith

/-! ### 2. Automatic $C^2$ Regularity and Second-Order ODE -/

/-- Any differentiable solution of `k' = n + m * t + lam * k^2` on an open set `s` is `C^2`. -/
theorem IsRiccatiQuadraticOn.contDiffOn_two {n m lam : ℝ} {k : ℝ → ℝ} {s : Set ℝ}
    (hk : IsRiccatiQuadraticOn n m lam k s) : ContDiffOn ℝ 2 k s := by
  rcases isRiccatiQuadraticOn_iff.mp hk with ⟨hs, hdiff, hode⟩
  let g : ℝ → ℝ := fun t ↦ n + m * t + lam * (k t) ^ 2
  have hg_cont : ContinuousOn g s := ((continuousOn_const.add
    (continuousOn_const.mul continuousOn_id)).add (continuousOn_const.mul
      (hdiff.continuousOn.pow 2)))
  have hk1 : ContDiffOn ℝ 1 k s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨hdiff, fun h ↦ by simp at h, contDiffOn_zero.mpr (hg_cont.congr hode)⟩
  have hg1 : ContDiffOn ℝ 1 g s := ((contDiffOn_const.add
    (contDiffOn_const.mul contDiffOn_id)).add (contDiffOn_const.mul (hk1.pow 2)))
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
  exact ⟨hdiff, fun h ↦ by simp at h, hg1.congr hode⟩

/-- First differentiation of the quadratic Riccati ODE: `k''(t) = m + 2 * lam * k t * k'(t)`. -/
theorem IsRiccatiQuadraticOn.deriv_deriv_eq_mul {n m lam : ℝ} {k : ℝ → ℝ} {s : Set ℝ}
    (hk : IsRiccatiQuadraticOn n m lam k s) :
    ∀ t ∈ s, deriv (deriv k) t = m + 2 * lam * k t * deriv k t := by
  intro t ht
  rcases isRiccatiQuadraticOn_iff.mp hk with ⟨hs, hdiff, hode⟩
  have hev : deriv k =ᶠ[𝓝 t] fun x ↦ n + m * x + lam * (k x) ^ 2 :=
    Filter.eventually_of_mem (hs.mem_nhds ht) hode
  have hlin : HasDerivAt (fun x ↦ n + m * x) m t := by
    simpa using (((hasDerivAt_id t).const_mul m).const_add n)
  have hsq := ((hdiff.differentiableAt (hs.mem_nhds ht)).hasDerivAt.pow 2).const_mul lam
  have hsum : HasDerivAt (fun x ↦ n + m * x + lam * (k x) ^ 2)
      (m + 2 * lam * k t * deriv k t) t := by convert hlin.add hsq using 1; ring
  rw [hev.deriv_eq, hsum.deriv]

/-- Second-order ODE `k''(t) = m + 2 * lam * k(t) * (n + m * t) + 2 * lam^2 * k(t)^3`. -/
theorem IsRiccatiQuadraticOn.second_deriv {n m lam : ℝ} {k : ℝ → ℝ} {s : Set ℝ}
    (hk : IsRiccatiQuadraticOn n m lam k s) :
    ∀ t ∈ s, deriv (deriv k) t =
      m + 2 * lam * k t * (n + m * t) + 2 * lam ^ 2 * (k t) ^ 3 := fun t ht ↦ by
  rcases isRiccatiQuadraticOn_iff.mp hk with ⟨_, _, hode⟩
  rw [hk.deriv_deriv_eq_mul t ht, hode t ht]; ring

/-! ### 3. The Affine Substitution $\tau = n + m t$ -/

/-- Re-parameterized profile `k_τ(τ) = k((τ - n) / m)` under `τ = n + m * t`. -/
noncomputable def riccatiTauProfile (n m : ℝ) (k : ℝ → ℝ) (τ : ℝ) : ℝ := k ((τ - n) / m)

lemma riccatiTauProfile_def (n m : ℝ) (k : ℝ → ℝ) :
    riccatiTauProfile n m k = fun τ ↦ k ((τ - n) / m) := by rfl

@[simp] lemma riccatiTauProfile_apply (n m : ℝ) (k : ℝ → ℝ) (τ : ℝ) :
    riccatiTauProfile n m k τ = k ((τ - n) / m) := by rfl

/-- Regularity and second-order ODE for `riccatiTauProfile n m k` when `m ≠ 0`. -/
theorem riccatiQuadratic_tau_ode {n m lam : ℝ} {k : ℝ → ℝ} {s : Set ℝ}
    (hm : m ≠ 0) (hk : IsRiccatiQuadraticOn n m lam k s) :
    IsOpen ((fun τ ↦ (τ - n) / m) ⁻¹' s) ∧
      ContDiffOn ℝ 2 (riccatiTauProfile n m k) ((fun τ ↦ (τ - n) / m) ⁻¹' s) ∧
      (∀ τ ∈ (fun τ ↦ (τ - n) / m) ⁻¹' s, deriv (deriv (riccatiTauProfile n m k)) τ =
        1 / m + (2 * lam / m ^ 2) * riccatiTauProfile n m k τ * τ +
          (2 * lam ^ 2 / m ^ 2) * (riccatiTauProfile n m k τ) ^ 3) ∧
      (∀ τ ∈ (fun τ ↦ (τ - n) / m) ⁻¹' s, m ^ 2 * deriv (deriv (riccatiTauProfile n m k)) τ =
        m + 2 * lam * riccatiTauProfile n m k τ * τ +
          2 * lam ^ 2 * (riccatiTauProfile n m k τ) ^ 3) := by
  rcases isRiccatiQuadraticOn_iff.mp hk with ⟨hs, _, _⟩
  let sTau : Set ℝ := (fun τ ↦ (τ - n) / m) ⁻¹' s
  have hk2 := hk.contDiffOn_two
  have hτ2 : ContDiffOn ℝ 2 (riccatiTauProfile n m k) sTau := by
    rw [riccatiTauProfile_def]
    exact hk2.comp ((contDiff_id.sub contDiff_const).div_const m).contDiffOn fun _ h ↦ h
  have hode1 : ∀ τ ∈ sTau, deriv (deriv (riccatiTauProfile n m k)) τ =
      1 / m + (2 * lam / m ^ 2) * riccatiTauProfile n m k τ * τ +
        (2 * lam ^ 2 / m ^ 2) * (riccatiTauProfile n m k τ) ^ 3 := by
    intro τ hτ
    have hfun : riccatiTauProfile n m k = fun u ↦ 1 * k (m⁻¹ * u + -(n / m)) := by
      funext u; rw [riccatiTauProfile_apply, one_mul]; congr 1; ring
    have hdd := deriv_deriv_affine_mul hs hk2 1 m⁻¹ (-(n / m))
      (by rw [show m⁻¹ * τ + -(n / m) = (τ - n) / m by ring]; exact hτ)
    rw [← hfun] at hdd
    rw [hdd, show m⁻¹ * τ + -(n / m) = (τ - n) / m by ring, hk.second_deriv ((τ - n) / m) hτ,
      show n + m * ((τ - n) / m) = τ by field_simp [hm]; ring, riccatiTauProfile_apply]
    field_simp [hm]
  exact ⟨hs.preimage (by fun_prop), hτ2, hode1, fun τ hτ ↦ by rw [hode1 τ hτ]; field_simp [hm]⟩

/-- Pointwise failure of the `τ^2` linear-term typo whenever `τ ≠ 0`, `τ ≠ 1`, `lam ≠ 0`, and
`riccatiTauProfile n m k τ ≠ 0`. -/
theorem riccatiTauProfile_ne_line280_tau_sq {n m lam : ℝ} {k : ℝ → ℝ} {s : Set ℝ}
    (hm : m ≠ 0) (hlam : lam ≠ 0) (hk : IsRiccatiQuadraticOn n m lam k s)
    {τ : ℝ} (hτ : τ ∈ (fun τ ↦ (τ - n) / m) ⁻¹' s)
    (hτ0 : τ ≠ 0) (hτ1 : τ ≠ 1) (hkτ : riccatiTauProfile n m k τ ≠ 0) :
    m ^ 2 * deriv (deriv (riccatiTauProfile n m k)) τ ≠
      m + 2 * lam * riccatiTauProfile n m k τ * τ ^ 2 +
        2 * lam ^ 2 * (riccatiTauProfile n m k τ) ^ 3 := by
  have htrue := (riccatiQuadratic_tau_ode hm hk).2.2.2 τ hτ
  intro hbad
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam) hkτ) hτ0)
    (sub_ne_zero.mpr hτ1) (by linarith : 2 * lam * riccatiTauProfile n m k τ * τ * (τ - 1) = 0)

/-! ### 4. Repaired Scaling Reduction to Painlevé II -/

/-- Dependent-variable scale factor `A = (2 * m / lam^2)^(1/3)` via `Real.signedCbrt`. -/
noncomputable def painleveScaleA (m lam : ℝ) : ℝ := Real.signedCbrt (2 * m / lam ^ 2)

lemma painleveScaleA_def (m lam : ℝ) :
    painleveScaleA m lam = Real.signedCbrt (2 * m / lam ^ 2) := by rfl
lemma painleveScaleA_apply (m lam : ℝ) :
    painleveScaleA m lam = Real.signedCbrt (2 * m / lam ^ 2) := by rfl

/-- Independent-variable scale factor `B = (m^2 / (2 * lam))^(1/3)` via `Real.signedCbrt`. -/
noncomputable def painleveScaleB (m lam : ℝ) : ℝ := Real.signedCbrt (m ^ 2 / (2 * lam))

lemma painleveScaleB_def (m lam : ℝ) :
    painleveScaleB m lam = Real.signedCbrt (m ^ 2 / (2 * lam)) := by rfl
lemma painleveScaleB_apply (m lam : ℝ) :
    painleveScaleB m lam = Real.signedCbrt (m ^ 2 / (2 * lam)) := by rfl

/-- Rescaled Painlevé II profile `q(z) = A⁻¹ * k((B * z - n) / m)`. -/
noncomputable def painleveReducedProfile (n m lam : ℝ) (k : ℝ → ℝ) (z : ℝ) : ℝ :=
  (painleveScaleA m lam)⁻¹ * k ((painleveScaleB m lam * z - n) / m)

lemma painleveReducedProfile_def (n m lam : ℝ) (k : ℝ → ℝ) : painleveReducedProfile n m lam k =
    fun z ↦ (painleveScaleA m lam)⁻¹ * k ((painleveScaleB m lam * z - n) / m) := by rfl

@[simp] lemma painleveReducedProfile_apply (n m lam : ℝ) (k : ℝ → ℝ) (z : ℝ) :
    painleveReducedProfile n m lam k z =
      (painleveScaleA m lam)⁻¹ * k ((painleveScaleB m lam * z - n) / m) := by rfl

/-- Nonvanishing of `painleveScaleA m lam` when `m ≠ 0` and `lam ≠ 0`. -/
theorem painleveScaleA_ne_zero {m lam : ℝ} (hm : m ≠ 0) (hlam : lam ≠ 0) :
    painleveScaleA m lam ≠ 0 := by
  rw [painleveScaleA_apply, ne_eq, Real.signedCbrt_eq_zero_iff]
  exact div_ne_zero (mul_ne_zero (by norm_num) hm) (pow_ne_zero 2 hlam)

/-- Nonvanishing of `painleveScaleB m lam` when `m ≠ 0` and `lam ≠ 0`. -/
theorem painleveScaleB_ne_zero {m lam : ℝ} (hm : m ≠ 0) (hlam : lam ≠ 0) :
    painleveScaleB m lam ≠ 0 := by
  rw [painleveScaleB_apply, ne_eq, Real.signedCbrt_eq_zero_iff]
  exact div_ne_zero (pow_ne_zero 2 hm) (mul_ne_zero (by norm_num) hlam)

/-- Product identity `A * B = m / lam` when `lam ≠ 0`. -/
theorem painleveScaleA_mul_painleveScaleB {m lam : ℝ} (hlam : lam ≠ 0) :
    painleveScaleA m lam * painleveScaleB m lam = m / lam := by
  rw [painleveScaleA_apply, painleveScaleB_apply, ← Real.signedCbrt_mul,
    show (2 * m / lam ^ 2) * (m ^ 2 / (2 * lam)) = (m / lam) ^ 3 by field_simp [hlam]]
  exact Real.signedCbrt_cube (m / lam)

/-- Constant-term normalization `B^2 / (A * m) = 1 / 2` for `m ≠ 0` and `lam ≠ 0`. -/
theorem painleveScaleB_sq_div {m lam : ℝ} (hm : m ≠ 0) (hlam : lam ≠ 0) :
    (painleveScaleB m lam) ^ 2 / (painleveScaleA m lam * m) = 1 / 2 := by
  have hA := painleveScaleA_ne_zero hm hlam; have hB := painleveScaleB_ne_zero hm hlam
  have hB3 : (painleveScaleB m lam) ^ 3 = m ^ 2 / (2 * lam) := by
    rw [painleveScaleB_apply, Real.signedCbrt_pow_three]
  have hmul : 2 * (painleveScaleB m lam) ^ 2 * painleveScaleB m lam =
      painleveScaleA m lam * m * painleveScaleB m lam := by
    calc 2 * (painleveScaleB m lam) ^ 2 * painleveScaleB m lam
        = 2 * (painleveScaleB m lam) ^ 3 := by ring
      _ = (painleveScaleA m lam * painleveScaleB m lam) * m := by
          rw [hB3, painleveScaleA_mul_painleveScaleB hlam]; field_simp [hlam]
      _ = painleveScaleA m lam * m * painleveScaleB m lam := by ring
  have heq := mul_right_cancel₀ hB hmul; have hden := mul_ne_zero hA hm
  field_simp [hden]; linarith

/-- Linear-term normalization `2 * lam * B^3 / m^2 = 1` for `m ≠ 0` and `lam ≠ 0`. -/
theorem two_mul_lam_mul_painleveScaleB_cube_div {m lam : ℝ} (hm : m ≠ 0) (hlam : lam ≠ 0) :
    2 * lam * (painleveScaleB m lam) ^ 3 / m ^ 2 = 1 := by
  rw [painleveScaleB_apply, Real.signedCbrt_pow_three]; field_simp [hm, hlam]

/-- Cubic-term normalization `2 * lam^2 * A^2 * B^2 / m^2 = 2` for `m ≠ 0` and `lam ≠ 0`. -/
theorem two_mul_lam_sq_mul_scaleA_sq_scaleB_sq_div {m lam : ℝ} (hm : m ≠ 0) (hlam : lam ≠ 0) :
    2 * lam ^ 2 * (painleveScaleA m lam) ^ 2 * (painleveScaleB m lam) ^ 2 / m ^ 2 = 2 := by
  calc 2 * lam ^ 2 * (painleveScaleA m lam) ^ 2 * (painleveScaleB m lam) ^ 2 / m ^ 2
      = 2 * lam ^ 2 * (painleveScaleA m lam * painleveScaleB m lam) ^ 2 / m ^ 2 := by ring
    _ = 2 := by rw [painleveScaleA_mul_painleveScaleB hlam]; field_simp [hm, hlam]

/-- Repaired Painlevé II reduction: for `m ≠ 0` and `lam ≠ 0`, `painleveReducedProfile n m lam k`
solves Painlevé II with parameter `δ = 1 / 2`. -/
theorem riccatiQuadratic_reduces_to_painleveII {n m lam : ℝ} {k : ℝ → ℝ} {s : Set ℝ}
    (hm : m ≠ 0) (hlam : lam ≠ 0) (hk : IsRiccatiQuadraticOn n m lam k s) :
    IsPainleveIIOn (1 / 2 : ℝ) (painleveReducedProfile n m lam k)
      ((fun z ↦ (painleveScaleB m lam * z - n) / m) ⁻¹' s) := by
  let A := painleveScaleA m lam; let B := painleveScaleB m lam
  let f := riccatiTauProfile n m k; let sTau : Set ℝ := (fun τ ↦ (τ - n) / m) ⁻¹' s
  let sZ : Set ℝ := (fun z ↦ (B * z - n) / m) ⁻¹' s
  obtain ⟨hsTau, hf2, hfODE, _⟩ := riccatiQuadratic_tau_ode hm hk
  have hq_eq : painleveReducedProfile n m lam k = fun z ↦ A⁻¹ * f (B * z + 0) := by
    funext z; simp [painleveReducedProfile_apply, f, riccatiTauProfile_apply, A, B]
  have hq2 : ContDiffOn ℝ 2 (painleveReducedProfile n m lam k) sZ := by
    rw [hq_eq]; exact contDiffOn_const.mul (hf2.comp
      ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn
      fun z hz ↦ by simpa [sTau, sZ] using hz)
  refine isPainleveIIOn_iff.mpr ⟨hsTau.preimage (by fun_prop), hq2, fun z hz ↦ ?_⟩
  have hdd := deriv_deriv_affine_mul hsTau hf2 A⁻¹ B 0 (by simpa [sTau] using hz)
  rw [← hq_eq] at hdd
  have hA : A ≠ 0 := painleveScaleA_ne_zero hm hlam
  have hf_val : riccatiTauProfile n m k (B * z) = A * painleveReducedProfile n m lam k z := by
    simp [A, B, painleveReducedProfile_apply, riccatiTauProfile_apply, hA]
  rw [hdd, add_zero, hfODE (B * z) hz, hf_val]
  calc A⁻¹ * B ^ 2 * (1 / m + 2 * lam / m ^ 2 * (A * painleveReducedProfile n m lam k z) *
        (B * z) + 2 * lam ^ 2 / m ^ 2 * (A * painleveReducedProfile n m lam k z) ^ 3)
      = (B ^ 2 / (A * m)) + (2 * lam * B ^ 3 / m ^ 2) * (z * painleveReducedProfile n m lam k z) +
          (2 * lam ^ 2 * A ^ 2 * B ^ 2 / m ^ 2) * (painleveReducedProfile n m lam k z) ^ 3 := by
        field_simp [hA, hm]
    _ = z * painleveReducedProfile n m lam k z + 2 * (painleveReducedProfile n m lam k z) ^ 3 +
          1 / 2 := by
        rw [painleveScaleB_sq_div hm hlam, two_mul_lam_mul_painleveScaleB_cube_div hm hlam,
          two_mul_lam_sq_mul_scaleA_sq_scaleB_sq_div hm hlam]; ring

/-- Relation between the unscaled second derivative `d²k/dz²` and the rescaled Painlevé II ODE. -/
theorem deriv_deriv_painleveUnscaled_eq {n m lam : ℝ} {k : ℝ → ℝ} {s : Set ℝ}
    (hm : m ≠ 0) (hlam : lam ≠ 0) (hk : IsRiccatiQuadraticOn n m lam k s)
    {z : ℝ} (hz : z ∈ (fun z ↦ (painleveScaleB m lam * z - n) / m) ⁻¹' s) :
    deriv (deriv (fun w ↦ k ((painleveScaleB m lam * w - n) / m))) z =
      painleveScaleA m lam * (z * painleveReducedProfile n m lam k z +
        2 * (painleveReducedProfile n m lam k z) ^ 3 + 1 / 2) := by
  let A := painleveScaleA m lam; let B := painleveScaleB m lam
  let sZ := (fun w ↦ (B * w - n) / m) ⁻¹' s
  rcases isPainleveIIOn_iff.mp (riccatiQuadratic_reduces_to_painleveII hm hlam hk) with
    ⟨hsZ, hq2, hqODE⟩
  have hunscaled : (fun w ↦ k ((B * w - n) / m)) =
      fun w ↦ A * painleveReducedProfile n m lam k (1 * w + 0) := by
    funext w; simp [painleveReducedProfile_apply, A, B, painleveScaleA_ne_zero hm hlam]
  have hdd := deriv_deriv_affine_mul hsZ hq2 A 1 0 (by simpa [sZ] using hz)
  rw [← hunscaled] at hdd; rw [hdd, one_mul, add_zero, one_pow, mul_one, hqODE z hz]

/-! ### 5. Explicit `Real.airyBi` Cole–Hopf Witnesses and Errata Disproofs -/

/-- Explicit Cole–Hopf Airy solution
`q(z) = 2^(-1/3) * Bi'(-2^(-1/3) * z) / Bi(-2^(-1/3) * z)` on `(-∞, 0)`. -/
noncomputable def airyBiPainleveHalf (z : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(1 / 3 : ℝ)) * deriv Real.airyBi (-(2 : ℝ) ^ (-(1 / 3 : ℝ)) * z) /
    Real.airyBi (-(2 : ℝ) ^ (-(1 / 3 : ℝ)) * z)

lemma airyBiPainleveHalf_def : airyBiPainleveHalf = fun z ↦
    (2 : ℝ) ^ (-(1 / 3 : ℝ)) * deriv Real.airyBi (-(2 : ℝ) ^ (-(1 / 3 : ℝ)) * z) /
      Real.airyBi (-(2 : ℝ) ^ (-(1 / 3 : ℝ)) * z) := by rfl

lemma airyBiPainleveHalf_apply (z : ℝ) : airyBiPainleveHalf z =
    (2 : ℝ) ^ (-(1 / 3 : ℝ)) * deriv Real.airyBi (-(2 : ℝ) ^ (-(1 / 3 : ℝ)) * z) /
      Real.airyBi (-(2 : ℝ) ^ (-(1 / 3 : ℝ)) * z) := by rfl

/-- Strict positivity of `airyBiPainleveHalf z` for all `z < 0`. -/
theorem airyBiPainleveHalf_pos {z : ℝ} (hz : z ∈ Set.Iio (0 : ℝ)) : 0 < airyBiPainleveHalf z := by
  have hc : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
  have harg : 0 ≤ -(2 : ℝ) ^ (-(1 / 3 : ℝ)) * z := by have hz0 : z < 0 := hz; nlinarith
  rw [airyBiPainleveHalf_apply]
  exact div_pos (mul_pos hc (Real.deriv_airyBi_pos harg)) (Real.airyBi_pos harg)

/-- The Cole–Hopf Airy quotient solves `q' = (1/2) * z + q^2` on `Set.Iio 0`. -/
theorem airyBi_coleHopf_isRiccatiQuadraticOn :
    IsRiccatiQuadraticOn 0 (1 / 2 : ℝ) 1 airyBiPainleveHalf (Set.Iio (0 : ℝ)) := by
  let c : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hc3 : c ^ 3 = 1 / 2 := by
    dsimp [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hBi := Real.differentiable_airyBi
  have hdBi := (contDiff_infty_iff_deriv.mp Real.contDiff_airyBi).2.differentiable (by simp)
  refine isRiccatiQuadraticOn_iff.mpr ⟨isOpen_Iio, ?_, ?_⟩
  · intro z hz
    have harg : 0 ≤ -c * z := by have hz0 : z < 0 := hz; nlinarith [show 0 < c by positivity]
    have hlin : DifferentiableAt ℝ (fun x ↦ -c * x) z := differentiableAt_id.const_mul (-c)
    exact (((hdBi (-c * z)).comp z hlin).const_mul c |>.div ((hBi (-c * z)).comp z hlin)
      (Real.airyBi_pos harg).ne').differentiableWithinAt
  · intro z hz
    have harg : 0 ≤ -c * z := by have hz0 : z < 0 := hz; nlinarith [show 0 < c by positivity]
    have hden_ne := (Real.airyBi_pos harg).ne'
    have hden_ne' : Real.airyBi (-(c * z)) ≠ 0 := by simpa [neg_mul] using hden_ne
    have hlin : HasDerivAt (fun x : ℝ ↦ -c * x) (-c) z := by
      simpa using (hasDerivAt_id z).const_mul (-c)
    have hdiv : HasDerivAt (fun x ↦ (c * deriv Real.airyBi (-c * x)) / Real.airyBi (-c * x))
        ((c * (deriv (deriv Real.airyBi) (-c * z) * (-c)) * Real.airyBi (-c * z) -
          c * deriv Real.airyBi (-c * z) * (deriv Real.airyBi (-c * z) * (-c))) /
            Real.airyBi (-c * z) ^ 2) z :=
      (((hdBi (-c * z)).hasDerivAt.comp z hlin).const_mul c).div
        ((hBi (-c * z)).hasDerivAt.comp z hlin) hden_ne
    have hfun : airyBiPainleveHalf = fun x ↦ (c * deriv Real.airyBi (-c * x)) /
        Real.airyBi (-c * x) := by funext x; simp [airyBiPainleveHalf_apply, c]
    rw [hfun, hdiv.deriv, Real.deriv_deriv_airyBi (-c * z)]
    have hcalc : (c * ((-c * z) * Real.airyBi (-c * z) * (-c)) * Real.airyBi (-c * z) -
        c * deriv Real.airyBi (-c * z) * (deriv Real.airyBi (-c * z) * (-c))) /
          Real.airyBi (-c * z) ^ 2 =
        c ^ 3 * z + (c * deriv Real.airyBi (-c * z) / Real.airyBi (-c * z)) ^ 2 := by
      field_simp [hden_ne, hden_ne']; ring
    rw [hcalc, hc3]; ring

/-- The Airy Cole–Hopf profile solves Painlevé II with `δ = 1 / 2` on `(-∞, 0)`. -/
theorem airyBi_coleHopf_isPainleveIIOn :
    IsPainleveIIOn (1 / 2 : ℝ) airyBiPainleveHalf (Set.Iio (0 : ℝ)) := by
  have hric := airyBi_coleHopf_isRiccatiQuadraticOn
  exact isPainleveIIOn_iff.mpr ⟨isOpen_Iio, hric.contDiffOn_two, fun z hz ↦ by
    rw [hric.second_deriv z hz]; ring⟩

/-- Scaled pullback producing an explicit `IsRiccatiQuadraticOn n m lam` solution. -/
noncomputable def airyBiPullbackRiccati (n m lam : ℝ) (t : ℝ) : ℝ :=
  painleveScaleA m lam * airyBiPainleveHalf ((n + m * t) / painleveScaleB m lam)

lemma airyBiPullbackRiccati_def (n m lam : ℝ) : airyBiPullbackRiccati n m lam = fun t ↦
    painleveScaleA m lam * airyBiPainleveHalf ((n + m * t) / painleveScaleB m lam) := by rfl

lemma airyBiPullbackRiccati_apply (n m lam t : ℝ) : airyBiPullbackRiccati n m lam t =
    painleveScaleA m lam * airyBiPainleveHalf ((n + m * t) / painleveScaleB m lam) := by rfl

/-- For any `m ≠ 0` and `lam ≠ 0`, `airyBiPullbackRiccati n m lam` solves
`IsRiccatiQuadraticOn n m lam` on `{t | (n + m * t) / B < 0}`. -/
theorem airyBiPullbackRiccati_isRiccatiQuadraticOn {n m lam : ℝ} (hm : m ≠ 0) (hlam : lam ≠ 0) :
    IsRiccatiQuadraticOn n m lam (airyBiPullbackRiccati n m lam)
      ((fun t ↦ (n + m * t) / painleveScaleB m lam) ⁻¹' Set.Iio (0 : ℝ)) := by
  let A := painleveScaleA m lam; let B := painleveScaleB m lam
  let ψ : ℝ → ℝ := fun t ↦ (n + m * t) / B
  have hB := painleveScaleB_ne_zero hm hlam; have hA := painleveScaleA_ne_zero hm hlam
  rcases isRiccatiQuadraticOn_iff.mp airyBi_coleHopf_isRiccatiQuadraticOn with
    ⟨_, hq_diff, hq_ode⟩
  have hψ_der : ∀ t : ℝ, HasDerivAt ψ (m / B) t := fun t ↦ by
    simpa [ψ] using (((hasDerivAt_id t).const_mul m).const_add n).div_const B
  have hcomp : ∀ t ∈ ψ ⁻¹' Set.Iio 0, HasDerivAt (airyBiPullbackRiccati n m lam)
      (A * (deriv airyBiPainleveHalf (ψ t) * (m / B))) t := fun t ht ↦ by
    simpa [airyBiPullbackRiccati_def, ψ, A, B] using
      ((hq_diff.differentiableAt (isOpen_Iio.mem_nhds ht)).hasDerivAt.comp t
        (hψ_der t)).const_mul A
  refine isRiccatiQuadraticOn_iff.mpr ⟨isOpen_Iio.preimage (by fun_prop),
    fun t ht ↦ (hcomp t ht).differentiableAt.differentiableWithinAt, fun t ht ↦ ?_⟩
  rw [(hcomp t ht).deriv, hq_ode (ψ t) ht, airyBiPullbackRiccati_apply]
  have h1 := painleveScaleB_sq_div hm hlam
  have hAm : A * m = 2 * B ^ 2 := by
    have hden := mul_ne_zero hA hm; field_simp [hden] at h1; linarith
  have hmB : m / B = lam * A := by
    dsimp only [A, B]
    calc m / painleveScaleB m lam
        = (lam * (painleveScaleA m lam * painleveScaleB m lam)) / painleveScaleB m lam := by
          rw [painleveScaleA_mul_painleveScaleB hlam]; field_simp [hlam]
      _ = lam * painleveScaleA m lam := by field_simp [hB]
  dsimp only [ψ, A, B] at *
  calc painleveScaleA m lam * ((0 + 1 / 2 * ((n + m * t) / painleveScaleB m lam) +
        1 * airyBiPainleveHalf ((n + m * t) / painleveScaleB m lam) ^ 2) *
        (m / painleveScaleB m lam))
      = (painleveScaleA m lam * m) / (2 * painleveScaleB m lam ^ 2) * (n + m * t) +
          painleveScaleA m lam * airyBiPainleveHalf ((n + m * t) / painleveScaleB m lam) ^ 2 *
            (m / painleveScaleB m lam) := by ring
    _ = n + m * t + lam * (painleveScaleA m lam *
          airyBiPainleveHalf ((n + m * t) / painleveScaleB m lam)) ^ 2 := by
        rw [hAm, hmB]; field_simp [hB]

private theorem airyBiPullback_reduced_eq {n m lam : ℝ} (hm : m ≠ 0) (hlam : lam ≠ 0) :
    painleveReducedProfile n m lam (airyBiPullbackRiccati n m lam) = airyBiPainleveHalf := by
  funext z
  have hA := painleveScaleA_ne_zero hm hlam; have hB := painleveScaleB_ne_zero hm hlam
  simp only [painleveReducedProfile_apply, airyBiPullbackRiccati_apply]
  rw [show (n + m * ((painleveScaleB m lam * z - n) / m)) / painleveScaleB m lam = z by
    field_simp [hm, hB]; ring, inv_mul_cancel_left₀ hA]

/-- Concrete nontrivial witness at `(n, m, lam) = (3, -2, 4)` on `(3 / 2, ∞)`. -/
theorem airyBiPullbackRiccati_three_negTwo_four_isRiccatiQuadraticOn :
    IsRiccatiQuadraticOn 3 (-2) 4 (airyBiPullbackRiccati 3 (-2) 4) (Set.Ioi (3 / 2 : ℝ)) := by
  have h := airyBiPullbackRiccati_isRiccatiQuadraticOn (n := 3) (m := -2) (lam := 4)
    (by norm_num) (by norm_num)
  have hB : 0 < painleveScaleB (-2) 4 := by
    rw [painleveScaleB_apply, Real.signedCbrt_pos_iff]; norm_num
  have hset : ((fun t : ℝ ↦ (3 + (-2) * t) / painleveScaleB (-2) 4) ⁻¹' Set.Iio 0) =
      Set.Ioi (3 / 2 : ℝ) := by
    ext t; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, div_lt_iff₀ hB, zero_mul]
    constructor <;> intro ht <;> linarith
  rwa [hset] at h

/-- Applying `riccatiQuadratic_reduces_to_painleveII` to the `(3, -2, 4)` witness yields a
Painlevé II solution (`δ = 1 / 2`) on `(-∞, 0)`. -/
theorem airyBiPullbackRiccati_three_negTwo_four_painleveIIOn :
    IsPainleveIIOn (1 / 2 : ℝ)
      (painleveReducedProfile 3 (-2) 4 (airyBiPullbackRiccati 3 (-2) 4)) (Set.Iio (0 : ℝ)) := by
  have h := riccatiQuadratic_reduces_to_painleveII (by norm_num : (-2 : ℝ) ≠ 0)
    (by norm_num : (4 : ℝ) ≠ 0) airyBiPullbackRiccati_three_negTwo_four_isRiccatiQuadraticOn
  have hB : 0 < painleveScaleB (-2) 4 := by
    rw [painleveScaleB_apply, Real.signedCbrt_pos_iff]; norm_num
  have hset : ((fun z : ℝ ↦ (painleveScaleB (-2) 4 * z - 3) / (-2)) ⁻¹' Set.Ioi (3 / 2 : ℝ)) =
      Set.Iio (0 : ℝ) := by
    ext z; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
    constructor <;> intro hz
    · exact (mul_neg_iff.mp (by linarith)).elim (fun h ↦ h.2)
        (fun h ↦ False.elim (hB.not_gt h.1))
    · have h1 := mul_neg_of_pos_of_neg hB hz; linarith
  rwa [hset] at h

private theorem scaleA_zero_negHalf_one : painleveScaleA (-1 / 2) 1 = -1 := by
  rw [painleveScaleA_apply, show (2 * (-1 / 2 : ℝ) / 1 ^ 2) = (-1) ^ 3 by norm_num,
    Real.signedCbrt_cube]

private theorem scaleB_zero_negHalf_one : painleveScaleB (-1 / 2) 1 = 1 / 2 := by
  rw [painleveScaleB_apply, show ((-1 / 2 : ℝ) ^ 2 / (2 * 1)) = (1 / 2) ^ 3 by norm_num,
    Real.signedCbrt_cube]

private theorem mem_pullback_zero_negHalf_one {z : ℝ} (hz : z ∈ Set.Iio (0 : ℝ)) :
    z ∈ (fun w : ℝ ↦ (painleveScaleB (-1 / 2) 1 * w - 0) / (-1 / 2)) ⁻¹'
      ((fun t : ℝ ↦ (0 + (-1 / 2) * t) / painleveScaleB (-1 / 2) 1) ⁻¹' Set.Iio 0) := by
  change (0 + (-1 / 2) * ((painleveScaleB (-1 / 2) 1 * z - 0) / (-1 / 2))) /
    painleveScaleB (-1 / 2) 1 < 0
  rw [scaleB_zero_negHalf_one]; have hz0 : z < 0 := hz; linarith

/-- Counterexample showing the `τ^2` linear-term typo in the `τ`-ODE fails universally
(`airyBiPainleveHalf` at `τ = -1`). -/
theorem not_riccatiTauProfile_line280_tau_sq :
    ¬ ∀ (n m lam : ℝ) (k : ℝ → ℝ) (s : Set ℝ), m ≠ 0 →
      IsRiccatiQuadraticOn n m lam k s →
        ∀ τ ∈ (fun τ ↦ (τ - n) / m) ⁻¹' s,
          m ^ 2 * deriv (deriv (riccatiTauProfile n m k)) τ =
            m + 2 * lam * riccatiTauProfile n m k τ * τ ^ 2 +
              2 * lam ^ 2 * (riccatiTauProfile n m k τ) ^ 3 := by
  intro h
  have hmem : (-1 : ℝ) ∈ (fun τ : ℝ ↦ (τ - 0) / (1 / 2)) ⁻¹' Set.Iio 0 := by
    change ((-1 : ℝ) - 0) / (1 / 2) < 0; norm_num
  have hbad := h 0 (1 / 2) 1 airyBiPainleveHalf (Set.Iio 0) (by norm_num)
    airyBi_coleHopf_isRiccatiQuadraticOn (-1) hmem
  have hk_ne : riccatiTauProfile 0 (1 / 2) airyBiPainleveHalf (-1) ≠ 0 := by
    rw [riccatiTauProfile_apply]
    exact (airyBiPainleveHalf_pos (by change ((-1 : ℝ) - 0) / (1 / 2) < 0; norm_num)).ne'
  exact riccatiTauProfile_ne_line280_tau_sq (by norm_num) (by norm_num)
    airyBi_coleHopf_isRiccatiQuadraticOn hmem (by norm_num) (by norm_num) hk_ne hbad

/-- Counterexample showing the unscaled LHS `d²k/dz² = q z + 2 q^3 + 1/2` fails on the
`(0, -1/2, 1)` Airy pullback (`A = -1`). -/
theorem not_painleveII_literal_lhs_unscaled :
    ¬ ∀ (n m lam : ℝ) (k : ℝ → ℝ) (s : Set ℝ), m ≠ 0 → lam ≠ 0 →
      IsRiccatiQuadraticOn n m lam k s →
        ∀ z ∈ (fun z ↦ (painleveScaleB m lam * z - n) / m) ⁻¹' s,
          deriv (deriv (fun w ↦ k ((painleveScaleB m lam * w - n) / m))) z =
            z * painleveReducedProfile n m lam k z +
              2 * (painleveReducedProfile n m lam k z) ^ 3 + 1 / 2 := by
  intro h
  let k := airyBiPullbackRiccati 0 (-1 / 2) 1; let q := painleveReducedProfile 0 (-1 / 2) 1 k
  have hric := airyBiPullbackRiccati_isRiccatiQuadraticOn (n := 0) (m := -1 / 2) (lam := 1)
    (by norm_num) (by norm_num)
  have hq_eq : q = airyBiPainleveHalf :=
    airyBiPullback_reduced_eq (by norm_num : (-1 / 2 : ℝ) ≠ 0) (by norm_num : (1 : ℝ) ≠ 0)
  have hPII := riccatiQuadratic_reduces_to_painleveII (by norm_num : (-1 / 2 : ℝ) ≠ 0)
    (by norm_num : (1 : ℝ) ≠ 0) hric
  have hddq_zero : ∀ z ∈ Set.Iio (0 : ℝ), deriv (deriv q) z = 0 := fun z hz ↦ by
    have hbad := h 0 (-1 / 2) 1 k _ (by norm_num) (by norm_num) hric z
      (mem_pullback_zero_negHalf_one hz)
    rw [deriv_deriv_painleveUnscaled_eq (by norm_num) (by norm_num) hric
      (mem_pullback_zero_negHalf_one hz), scaleA_zero_negHalf_one] at hbad
    have hode := (isPainleveIIOn_iff.mp hPII).2.2 z (mem_pullback_zero_negHalf_one hz)
    dsimp only [q, k] at hbad hode ⊢; linarith
  have hq2 : ContDiffOn ℝ 2 q (Set.Iio (0 : ℝ)) := by
    rw [hq_eq]; exact (isPainleveIIOn_iff.mp airyBi_coleHopf_isPainleveIIOn).2.1
  have hdq_diff :=
    (hq2.deriv_of_isOpen (m := 1) isOpen_Iio (by norm_num)).differentiableOn (by norm_num)
  let c : ℝ := deriv q (-1)
  have hderiv_const : ∀ z ∈ Set.Iio (0 : ℝ), deriv q z = c := fun z hz ↦
    isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio hdq_diff hddq_zero hz (by norm_num)
  have hq_diff := hq2.differentiableOn (by norm_num)
  have hq_sq : ∀ z ∈ Set.Iio (0 : ℝ), (q z) ^ 2 = c - 1 / 2 * z := fun z hz ↦ by
    have h0 : deriv q z = 1 / 2 * z + (q z) ^ 2 := by
      rw [hq_eq]
      linarith [(isRiccatiQuadraticOn_iff.mp airyBi_coleHopf_isRiccatiQuadraticOn).2.2 z hz]
    linarith [hderiv_const z hz]
  have hderiv_sq : ∀ z ∈ Set.Iio (0 : ℝ), 2 * q z * c = -1 / 2 := fun z hz ↦ by
    have hev : (fun w ↦ (q w) ^ 2) =ᶠ[𝓝 z] fun w ↦ c - 1 / 2 * w :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hz) hq_sq
    have hL : HasDerivAt (fun w ↦ (q w) ^ 2) (2 * q z * c) z := by
      convert (hq_diff.differentiableAt (isOpen_Iio.mem_nhds hz)).hasDerivAt.fun_pow 2 using 1
      rw [hderiv_const z hz]; ring
    have hR : HasDerivAt (fun w ↦ c - 1 / 2 * w) (-(1 / 2 * 1)) z :=
      ((hasDerivAt_id z).const_mul (1 / 2 : ℝ)).const_sub c
    have hd := hev.deriv_eq; rw [hL.deriv, hR.deriv] at hd; linarith
  have h1 := hderiv_sq (-1) (by norm_num); have h2 := hderiv_sq (-2) (by norm_num)
  have hc0 : c ≠ 0 := fun hc ↦ by rw [hc] at h1; norm_num at h1
  have hq_eq_pts : q (-1) = q (-2) :=
    mul_left_cancel₀ (mul_ne_zero (by norm_num) hc0)
      (by linarith : (2 * c) * q (-1) = (2 * c) * q (-2))
  have hs1 := hq_sq (-1) (by norm_num); have hs2 := hq_sq (-2) (by norm_num)
  rw [hq_eq_pts] at hs1; linarith

/-- Counterexample showing that omitting `(painleveScaleA m lam)⁻¹` fails to produce a
Painlevé II solution (`δ = 1 / 2`), witnessed at `(0, -1/2, 1)` where `A = -1`. -/
theorem not_painleveII_without_scaleA_inv :
    ¬ ∀ (n m lam : ℝ) (k : ℝ → ℝ) (s : Set ℝ), m ≠ 0 → lam ≠ 0 →
      IsRiccatiQuadraticOn n m lam k s →
        IsPainleveIIOn (1 / 2 : ℝ) (fun z ↦ k ((painleveScaleB m lam * z - n) / m))
          ((fun z ↦ (painleveScaleB m lam * z - n) / m) ⁻¹' s) := by
  intro h
  let k := airyBiPullbackRiccati 0 (-1 / 2) 1; let q := painleveReducedProfile 0 (-1 / 2) 1 k
  have hric := airyBiPullbackRiccati_isRiccatiQuadraticOn (n := 0) (m := -1 / 2) (lam := 1)
    (by norm_num) (by norm_num)
  have hz := mem_pullback_zero_negHalf_one (by norm_num : (-1 : ℝ) ∈ Set.Iio 0)
  have hbad := (isPainleveIIOn_iff.mp
    (h 0 (-1 / 2) 1 k _ (by norm_num) (by norm_num) hric)).2.2 (-1) hz
  have hdd := deriv_deriv_painleveUnscaled_eq (n := 0) (m := -1 / 2) (lam := 1)
    (by norm_num) (by norm_num) hric hz
  have hval : k ((painleveScaleB (-1 / 2) 1 * (-1) - 0) / (-1 / 2)) = -q (-1) := by
    have := painleveReducedProfile_apply 0 (-1 / 2) 1 k (-1)
    rw [scaleA_zero_negHalf_one] at this; dsimp only [q, k] at *; linarith
  rw [hdd, scaleA_zero_negHalf_one, hval] at hbad
  dsimp only [q, k] at hbad; ring_nf at hbad; linarith

end Papers.arxiv_2601_16854
