module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López,
   "Circles-foliated stationary surfaces of the Dirichlet energy", arXiv:2605.11646,
   https://arxiv.org/abs/2605.11646. Original paper copyright © 2026 Rafael López, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2605_11646.AnisotropicCharts
public import Papers.arxiv_2605_11646.TrigPoly

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Euclidean.Angle.Unoriented.CrossProduct

/-!
# Classification of Horizontal-Plane Cyclic CAMC Surfaces of the Dirichlet Energy

Formalization of Section 3 (`\label{s3}`) and Theorem `\ref{T1}` of `arXiv:2605.11646`: Fourier
extraction for `horizCircleParam`/`horizCircleFoliation`, rotationality for `Λ ≠ 0`, ODE system
`\eqref{rie}` and its full integration for `Λ = 0` (rotational logarithmic branch and non-rotational
Types I, II, III), embeddedness and vertical symmetry plane, global reduction for general
horizontal-plane `CyclicFoliation`s, and the reflected Type III witness.

## Source correspondence

Corresponds to `arXiv:2605.11646`, Section 1 (Theorem 1.2, Equations (3)–(5))
and Section 3 (Equations (12)–(18)), under standard Lean axioms.

1. In Section 3 (`\label{s3}`), the cubic sine coefficient `B_3` has typographical `Λ²`; the true
   coefficient is `(1/4) Λ r b' (3 a'² - b'²)`.
2. In Theorem `\ref{T1}`(2), `\eqref{sol2}`–`\eqref{sol3}` give only the `ε = +1` branch
   (`r' < 0`); `typeIIIReflectedFoliation` (`r(s) = -1 / sinh s`, `a(s) = -coth s`, `b(s) = 0` on
   `s < 0`) is a smooth non-rotational `Λ = 0` foliation not congruent by translation in `ℝ³` to
   any `\eqref{sol1}`–`\eqref{sol3}` surface. The sharp classification includes `ε ∈ {1, -1}`.
-/

public section

namespace Papers.arxiv_2605_11646

open Function Matrix ParametricSurface Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma is_const_of_hasDerivAt_zero {I : Set ℝ} {F : ℝ → ℝ} {s₀ : ℝ}
    (hopen : IsOpen I) (hconn : IsPreconnected I) (hs₀ : s₀ ∈ I)
    (hF : ∀ t ∈ I, HasDerivAt F 0 t) : ∀ t ∈ I, F t = F s₀ := fun _ ht ↦
  hopen.is_const_of_deriv_eq_zero hconn
    (fun x hx ↦ (hF x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hF x hx).deriv) ht hs₀

private lemma hasDerivAt_comp_fun {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ f (g t)) (f' * g') x := hf.comp x hg

private lemma hasDerivAt_const_mul_id (c s : ℝ) : HasDerivAt (fun t ↦ c * t) c s := by
  simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c

private lemma contDiffOn2_diff_and_deriv {I : Set ℝ} {f : ℝ → ℝ}
    (hopen : IsOpen I) (hf : ContDiffOn ℝ 2 f I) {s : ℝ} (hs : s ∈ I) :
    DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s :=
  let h := hf.contDiffAt (hopen.mem_nhds hs)
  ⟨h.differentiableAt (by norm_num), (h.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)⟩

private lemma exists_angle_cos_sin {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) :
    ∃ φ : ℝ, Real.cos φ = u ∧ Real.sin φ = v := by
  let φ := Real.arccos u
  have hcos : Real.cos φ = u := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin : Real.sin φ = |v| := by
    rw [Real.sin_arccos, show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hv : 0 ≤ v
  · exact ⟨φ, hcos, by rwa [abs_of_nonneg hv] at hsin⟩
  · exact ⟨-φ, by rw [Real.cos_neg, hcos],
      by rw [Real.sin_neg, hsin, abs_of_neg (lt_of_not_ge hv), neg_neg]⟩

/-! ### 1. Non-Verticality, Fourier Extraction (`\eqref{h3}`), and `\eqref{rie}` -/

/-- For `horizCircleParam a b r` with `a, b, r` differentiable at `s` and `r s > 0`, the unit normal
has nonzero vertical component `ν₃` if and only if `r'(s) + a'(s) cos θ + b'(s) sin θ ≠ 0`. -/
theorem unitNormal_horizCircleParam_two_ne_zero_iff {a b r : ℝ → ℝ} {s : ℝ}
    (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s)
    (hr : DifferentiableAt ℝ r s) (hr_pos : 0 < r s) (θ : ℝ) :
    unitNormal (horizCircleParam a b r) (toLp 2 ![s, θ]) 2 ≠ 0 ↔
      deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ ≠ 0 := by
  have hnc := normalCross_horizCircleParam_ne_zero ha hb hr hr_pos.ne' θ
  have hnorm_inv : ‖normalCross (horizCircleParam a b r) (toLp 2 ![s, θ])‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr hnc)
  rw [unitNormal_def, PiLp.smul_apply, smul_eq_mul, mul_ne_zero_iff, and_iff_right hnorm_inv,
    normalCross_horizCircleParam ha hb hr θ]
  simp [hr_pos.ne']

private lemma horizCircleFoliation_nonvert_iff {I : Set ℝ} {a b r : ℝ → ℝ}
    (hopen : IsOpen I) (ha : ContDiffOn ℝ ⊤ a I) (hb : ContDiffOn ℝ ⊤ b I)
    (hr : ContDiffOn ℝ ⊤ r I) (hr_pos : ∀ s ∈ I, 0 < r s) {s : ℝ} (hs : s ∈ I) (θ : ℝ) :
    unitNormal (horizCircleParam a b r) (toLp 2 ![s, θ]) 2 ≠ 0 ↔
      deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ ≠ 0 :=
  unitNormal_horizCircleParam_two_ne_zero_iff
    ((ha.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp))
    ((hb.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp))
    ((hr.contDiffAt (hopen.mem_nhds hs)).differentiableAt (by simp)) (hr_pos s hs) θ

/-- **Leading cubic Fourier extraction (`Λ ≠ 0`).** If `horizCircleParam a b r` has constant nonzero
Dirichlet anisotropic mean curvature `Λ ≠ 0` on an open set `I`, then `a' = b' = 0` on `I`. -/
theorem horizCircleParam_deriv_eq_zero_of_camc_ne_zero {I : Set ℝ} {a b r : ℝ → ℝ} {Λ : ℝ}
    (hopen : IsOpen I) (ha : ContDiffOn ℝ 2 a I) (hb : ContDiffOn ℝ 2 b I)
    (hr : ContDiffOn ℝ 2 r I) (hr_pos : ∀ s ∈ I, 0 < r s)
    (hnonvert : ∀ s ∈ I, ∃ θ : ℝ, deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ ≠ 0)
    (hcamc : ∀ s ∈ I, ∀ θ : ℝ,
      deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ ≠ 0 →
        dirichletAnisotropicMeanCurvature (horizCircleParam a b r) (toLp 2 ![s, θ]) = Λ)
    (hΛ : Λ ≠ 0) :
    ∀ s ∈ I, deriv a s = 0 ∧ deriv b s = 0 := by
  intro s hs
  have ha_s := ha.contDiffAt (hopen.mem_nhds hs)
  have hb_s := hb.contDiffAt (hopen.mem_nhds hs)
  have hr_s := hr.contDiffAt (hopen.mem_nhds hs)
  let r' := deriv r s; let r'' := deriv (deriv r) s
  let a' := deriv a s; let a'' := deriv (deriv a) s
  let b' := deriv b s; let b'' := deriv (deriv b) s
  let A : ℕ → ℝ := fun
    | 0 => Λ * r s * (r' ^ 3 + (3 / 2) * r' * (a' ^ 2 + b' ^ 2)) -
        2 * (r' ^ 2 + a' ^ 2 + b' ^ 2 - r s * r'')
    | 1 => Λ * r s * (3 * r' ^ 2 * a' + (3 / 4) * (a' ^ 2 + b' ^ 2) * a') -
        4 * r' * a' + 2 * r s * a''
    | 2 => (3 / 2) * Λ * r s * r' * (a' ^ 2 - b' ^ 2)
    | 3 => (1 / 4) * Λ * r s * a' * (a' ^ 2 - 3 * b' ^ 2)
    | _ => 0
  let B : ℕ → ℝ := fun
    | 1 => Λ * r s * (3 * r' ^ 2 * b' + (3 / 4) * (a' ^ 2 + b' ^ 2) * b') -
        4 * r' * b' + 2 * r s * b''
    | 2 => 3 * Λ * r s * r' * a' * b'
    | 3 => (1 / 4) * Λ * r s * b' * (3 * a' ^ 2 - b' ^ 2)
    | _ => 0
  have hg_cont : Continuous (fun θ ↦ r' + a' * Real.cos θ + b' * Real.sin θ) :=
    (continuous_const.add (continuous_const.mul Real.continuous_cos)).add
      (continuous_const.mul Real.continuous_sin)
  have hvan : ∀ θ : ℝ, r' + a' * Real.cos θ + b' * Real.sin θ ≠ 0 → trigPolySum 3 A B θ = 0 :=
    fun θ hq ↦ by
      have hid : trigPolySum 3 A B θ =
          Λ * r s * (r' + a' * Real.cos θ + b' * Real.sin θ) ^ 3 -
            (2 * (r' + a' * Real.cos θ + b' * Real.sin θ) ^ 2 +
              2 * ((a' * Real.sin θ - b' * Real.cos θ) ^ 2 -
                r s * (r'' + a'' * Real.cos θ + b'' * Real.sin θ))) := by
        rw [trigPolySum_def, show Finset.Icc 1 3 = {1, 2, 3} by decide]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
          Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.cast_one,
          one_mul, Nat.cast_ofNat]
        rw [Real.cos_two_mul, Real.sin_two_mul, Real.cos_three_mul, Real.sin_three_mul]
        simp only [A, B]
        linear_combination
          (2 * (a' ^ 2 + b' ^ 2) - 3 * Λ * r s * r' * b' ^ 2 -
            3 * Λ * r s * a' * b' ^ 2 * Real.cos θ -
            3 * Λ * r s * a' ^ 2 * b' * Real.sin θ) * Real.cos_sq_add_sin_sq θ
      rw [hid]
      exact sub_eq_zero.mpr
        ((horizCircleParam_dirichletAnisotropicMeanCurvature_eq_iff ha_s hb_s hr_s
          (hr_pos s hs) hq).mp (hcamc s hs θ hq))
  have h3 := (trigPolySum_eq_zero_of_continuous_ne_zero hg_cont (hnonvert s hs) hvan).2 3 (by simp)
  have hfac : (1 / 4 : ℝ) * Λ * r s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hΛ) (hr_pos s hs).ne'
  exact eq_zero_of_cubic_harmonic_eq_zero
    ((mul_eq_zero.mp (by simpa [A, mul_assoc] using h3.1)).resolve_left hfac)
    ((mul_eq_zero.mp (by simpa [B, mul_assoc] using h3.2)).resolve_left hfac)

/-- **Theorem `\ref{T1}`(1) for `horizCircleFoliation`.** Every horizontal-plane cyclic CAMC
foliation `horizCircleFoliation I a b r ...` with `Λ ≠ 0` is a surface of revolution around a
vertical axis. -/
theorem isSurfaceOfRevolutionAround_horizCircleFoliation_of_camc_ne_zero
    (I : Set ℝ) (a b r : ℝ → ℝ) (hopen : IsOpen I) (hnonempty : I.Nonempty)
    (hconn : IsPreconnected I) (ha : ContDiffOn ℝ ⊤ a I) (hb : ContDiffOn ℝ ⊤ b I)
    (hr : ContDiffOn ℝ ⊤ r I) (hr_pos : ∀ s ∈ I, 0 < r s) {Λ : ℝ}
    (hcamc : (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).IsDirichletCAMC Λ)
    (hΛ : Λ ≠ 0) :
    ∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround
      (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).surface
      p₀ (EuclideanSpace.single 2 1) := by
  rw [exists_isSurfaceOfRevolutionAround_horizCircleFoliation_iff_deriv_eq_zero]
  rw [CyclicFoliation.isDirichletCAMC_iff] at hcamc
  simp only [horizCircleFoliation_domain, horizCircleFoliation_param] at hcamc
  exact horizCircleParam_deriv_eq_zero_of_camc_ne_zero hopen (ha.of_le (by simp))
    (hb.of_le (by simp)) (hr.of_le (by simp)) hr_pos
    (fun s hs ↦ let ⟨θ, hν⟩ := hcamc.1 s hs
      ⟨θ, (horizCircleFoliation_nonvert_iff hopen ha hb hr hr_pos hs θ).mp hν⟩)
    (fun s hs θ hq ↦ hcamc.2 s hs θ
      ((horizCircleFoliation_nonvert_iff hopen ha hb hr hr_pos hs θ).mpr hq)) hΛ

/-- **ODE system `\eqref{rie}` for `Λ = 0`.** If `horizCircleParam a b r` is anisotropic minimal
(`Λ = 0`) on an open set `I`, then `a, b, r` satisfy `\eqref{rie}` at every `s ∈ I`. -/
theorem horizCircleParam_ode_of_camc_zero {I : Set ℝ} {a b r : ℝ → ℝ}
    (hopen : IsOpen I) (ha : ContDiffOn ℝ 2 a I) (hb : ContDiffOn ℝ 2 b I)
    (hr : ContDiffOn ℝ 2 r I) (hr_pos : ∀ s ∈ I, 0 < r s)
    (hnonvert : ∀ s ∈ I, ∃ θ : ℝ, deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ ≠ 0)
    (hcamc : ∀ s ∈ I, ∀ θ : ℝ,
      deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ ≠ 0 →
        dirichletAnisotropicMeanCurvature (horizCircleParam a b r) (toLp 2 ![s, θ]) = 0) :
    ∀ s ∈ I,
      r s * deriv (deriv a) s - 2 * deriv a s * deriv r s = 0 ∧
        r s * deriv (deriv b) s - 2 * deriv b s * deriv r s = 0 ∧
        deriv a s ^ 2 + deriv b s ^ 2 + deriv r s ^ 2 - r s * deriv (deriv r) s = 0 := by
  intro s hs
  have ha_s := ha.contDiffAt (hopen.mem_nhds hs)
  have hb_s := hb.contDiffAt (hopen.mem_nhds hs)
  have hr_s := hr.contDiffAt (hopen.mem_nhds hs)
  let r' := deriv r s; let r'' := deriv (deriv r) s
  let a' := deriv a s; let a'' := deriv (deriv a) s
  let b' := deriv b s; let b'' := deriv (deriv b) s
  let A : ℕ → ℝ := fun
    | 0 => -2 * (a' ^ 2 + b' ^ 2 + r' ^ 2 - r s * r'')
    | 1 => 2 * r s * a'' - 4 * a' * r'
    | _ => 0
  let B : ℕ → ℝ := fun | 1 => 2 * r s * b'' - 4 * b' * r' | _ => 0
  have hg_cont : Continuous (fun θ ↦ r' + a' * Real.cos θ + b' * Real.sin θ) :=
    (continuous_const.add (continuous_const.mul Real.continuous_cos)).add
      (continuous_const.mul Real.continuous_sin)
  have hvan : ∀ θ : ℝ, r' + a' * Real.cos θ + b' * Real.sin θ ≠ 0 → trigPolySum 1 A B θ = 0 :=
    fun θ hq ↦ by
      have hid : trigPolySum 1 A B θ =
          -(2 * (r' + a' * Real.cos θ + b' * Real.sin θ) ^ 2 +
            2 * ((a' * Real.sin θ - b' * Real.cos θ) ^ 2 -
              r s * (r'' + a'' * Real.cos θ + b'' * Real.sin θ))) := by
        rw [trigPolySum_def, show Finset.Icc 1 1 = {1} by decide, Finset.sum_singleton]
        simp only [Nat.cast_one, one_mul, A, B]
        linear_combination 2 * (a' ^ 2 + b' ^ 2) * Real.cos_sq_add_sin_sq θ
      rw [hid]
      have hiff := (horizCircleParam_dirichletAnisotropicMeanCurvature_eq_iff ha_s hb_s hr_s
        (hr_pos s hs) hq).mp (hcamc s hs θ hq)
      simp only [zero_mul] at hiff; linarith
  have hcoeff := trigPolySum_eq_zero_of_continuous_ne_zero hg_cont (hnonvert s hs) hvan
  have h0 := hcoeff.1; have h1 := hcoeff.2 1 (by simp)
  simp only [A, B, r', r'', a', a'', b', b''] at h0 h1
  exact ⟨by linarith [h1.1], by linarith [h1.2], by linarith⟩

/-- **Converse of `\eqref{rie}`.** Any smooth `horizCircleFoliation I a b r ...` satisfying
`\eqref{rie}` and non-verticality on each slice is anisotropic minimal (`IsDirichletCAMC 0`). -/
theorem isDirichletCAMC_zero_horizCircleFoliation_of_ode
    (I : Set ℝ) (a b r : ℝ → ℝ) (hopen : IsOpen I) (hnonempty : I.Nonempty)
    (hconn : IsPreconnected I) (ha : ContDiffOn ℝ ⊤ a I) (hb : ContDiffOn ℝ ⊤ b I)
    (hr : ContDiffOn ℝ ⊤ r I) (hr_pos : ∀ s ∈ I, 0 < r s)
    (hnonvert : ∀ s ∈ I, ∃ θ : ℝ, deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ ≠ 0)
    (hode : ∀ s ∈ I,
      r s * deriv (deriv a) s - 2 * deriv a s * deriv r s = 0 ∧
        r s * deriv (deriv b) s - 2 * deriv b s * deriv r s = 0 ∧
        deriv a s ^ 2 + deriv b s ^ 2 + deriv r s ^ 2 - r s * deriv (deriv r) s = 0) :
    (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).IsDirichletCAMC 0 := by
  rw [CyclicFoliation.isDirichletCAMC_iff]
  simp only [horizCircleFoliation_domain, horizCircleFoliation_param]
  refine ⟨fun s hs ↦ let ⟨θ, hq⟩ := hnonvert s hs
      ⟨θ, (horizCircleFoliation_nonvert_iff hopen ha hb hr hr_pos hs θ).mpr hq⟩,
    fun s hs θ hν ↦ ?_⟩
  have hq := (horizCircleFoliation_nonvert_iff hopen ha hb hr hr_pos hs θ).mp hν
  refine (horizCircleParam_dirichletAnisotropicMeanCurvature_eq_iff (Λ := 0)
    ((ha.contDiffAt (hopen.mem_nhds hs)).of_le (by simp))
    ((hb.contDiffAt (hopen.mem_nhds hs)).of_le (by simp))
    ((hr.contDiffAt (hopen.mem_nhds hs)).of_le (by simp)) (hr_pos s hs) hq).mpr ?_
  rcases hode s hs with ⟨h1, h2, h3⟩
  linear_combination 2 * Real.cos θ * h1 + 2 * Real.sin θ * h2 - 2 * h3 -
    2 * (deriv a s ^ 2 + deriv b s ^ 2) * Real.cos_sq_add_sin_sq θ

private lemma horizCircleFoliation_nonvert_and_ode_of_camc_zero
    {I : Set ℝ} {a b r : ℝ → ℝ} {hopen : IsOpen I} {hnonempty : I.Nonempty}
    {hconn : IsPreconnected I} {ha : ContDiffOn ℝ ⊤ a I} {hb : ContDiffOn ℝ ⊤ b I}
    {hr : ContDiffOn ℝ ⊤ r I} {hr_pos : ∀ s ∈ I, 0 < r s}
    (hcamc :
      (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).IsDirichletCAMC 0) :
    (∀ s ∈ I, ∃ θ : ℝ, deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ ≠ 0) ∧
      ∀ s ∈ I,
        r s * deriv (deriv a) s - 2 * deriv a s * deriv r s = 0 ∧
          r s * deriv (deriv b) s - 2 * deriv b s * deriv r s = 0 ∧
          deriv a s ^ 2 + deriv b s ^ 2 + deriv r s ^ 2 - r s * deriv (deriv r) s = 0 := by
  rw [CyclicFoliation.isDirichletCAMC_iff] at hcamc
  simp only [horizCircleFoliation_domain, horizCircleFoliation_param] at hcamc
  have hnv : ∀ s ∈ I, ∃ θ : ℝ, deriv r s + deriv a s * Real.cos θ + deriv b s * Real.sin θ ≠ 0 :=
    fun s hs ↦ let ⟨θ, hν⟩ := hcamc.1 s hs
      ⟨θ, (horizCircleFoliation_nonvert_iff hopen ha hb hr hr_pos hs θ).mp hν⟩
  exact ⟨hnv, horizCircleParam_ode_of_camc_zero hopen (ha.of_le (by simp)) (hb.of_le (by simp))
    (hr.of_le (by simp)) hr_pos hnv (fun s hs θ hq ↦
      hcamc.2 s hs θ ((horizCircleFoliation_nonvert_iff hopen ha hb hr hr_pos hs θ).mpr hq))⟩

/-! ### 2. Integration of `\eqref{rie}`: Rotational and Non-Rotational Families -/

/-- **Rotational branch of `\eqref{rie}`.** Every positive `C²` solution to `r'² - r r'' = 0` on a
nonempty open preconnected interval `I` has the exponential form `r(s) = c₂ exp(c₁ s)` (`c₂ > 0`).
-/
theorem horizCircleParam_rotational_exp_of_ode {I : Set ℝ} {r : ℝ → ℝ}
    (hopen : IsOpen I) (hnonempty : I.Nonempty) (hconn : IsPreconnected I)
    (hr : ContDiffOn ℝ 2 r I) (hr_pos : ∀ s ∈ I, 0 < r s)
    (hode : ∀ s ∈ I, deriv r s ^ 2 - r s * deriv (deriv r) s = 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₂ ∧ ∀ s ∈ I, r s = c₂ * Real.exp (c₁ * s) := by
  let s₀ := hnonempty.some; have hs₀ : s₀ ∈ I := hnonempty.some_mem
  let c₁ := deriv r s₀ / r s₀
  have hc₁ : ∀ s ∈ I, deriv r s / r s = c₁ := is_const_of_hasDerivAt_zero hopen hconn hs₀ fun s hs ↦
    let ⟨hd, hd'⟩ := contDiffOn2_diff_and_deriv hopen hr hs
    (hd'.hasDerivAt.fun_div hd.hasDerivAt (hr_pos s hs).ne').congr_deriv
      (by have hnum : deriv (deriv r) s * r s - deriv r s * deriv r s = 0 := by linarith [hode s hs]
          rw [hnum, zero_div])
  have hconst : ∀ s ∈ I, r s * Real.exp (-c₁ * s) = r s₀ * Real.exp (-c₁ * s₀) :=
    is_const_of_hasDerivAt_zero hopen hconn hs₀ fun s hs ↦ by
      have hexp := hasDerivAt_comp_fun (Real.hasDerivAt_exp (-c₁ * s))
        (hasDerivAt_const_mul_id (-c₁) s)
      refine ((contDiffOn2_diff_and_deriv hopen hr hs).1.hasDerivAt.fun_mul hexp).congr_deriv ?_
      have hr' : deriv r s = c₁ * r s := (div_eq_iff (hr_pos s hs).ne').mp (hc₁ s hs)
      rw [hr']; ring
  refine ⟨c₁, r s₀ * Real.exp (-c₁ * s₀), mul_pos (hr_pos s₀ hs₀) (Real.exp_pos _), fun s hs ↦ ?_⟩
  calc
    r s = r s * Real.exp (-c₁ * s) * Real.exp (c₁ * s) := by rw [mul_assoc, ← Real.exp_add]; simp
    _ = r s₀ * Real.exp (-c₁ * s₀) * Real.exp (c₁ * s) := by rw [hconst s hs]

/-- **Rotational anisotropic minimal horizontal foliation
(`z = c log √((x - a₀)² + (y - b₀)²) + d`).** If `F = horizCircleFoliation I a b r ...` has
`Λ = 0` and `a' = b' = 0` on `I`, then `F.surface` satisfies the logarithmic profile equation
`z = c log √((x - a₀)² + (y - b₀)²) + d` (`c ≠ 0`). -/
theorem horizCircleFoliation_rotational_log_of_camc_zero
    (I : Set ℝ) (a b r : ℝ → ℝ) (hopen : IsOpen I) (hnonempty : I.Nonempty)
    (hconn : IsPreconnected I) (ha : ContDiffOn ℝ ⊤ a I) (hb : ContDiffOn ℝ ⊤ b I)
    (hr : ContDiffOn ℝ ⊤ r I) (hr_pos : ∀ s ∈ I, 0 < r s)
    (hcamc : (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).IsDirichletCAMC 0)
    (hrot : ∀ s ∈ I, deriv a s = 0 ∧ deriv b s = 0) :
    ∃ c d a₀ b₀ : ℝ, c ≠ 0 ∧
      ∀ x ∈ (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).surface,
        x 2 = c * Real.log (Real.sqrt ((x 0 - a₀) ^ 2 + (x 1 - b₀) ^ 2)) + d := by
  rcases horizCircleFoliation_nonvert_and_ode_of_camc_zero hcamc with ⟨hnonvert, hode⟩
  have hr_ode : ∀ s ∈ I, deriv r s ^ 2 - r s * deriv (deriv r) s = 0 := fun s hs ↦ by
    have h3 := (hode s hs).2.2; rw [(hrot s hs).1, (hrot s hs).2] at h3; linarith
  rcases horizCircleParam_rotational_exp_of_ode hopen hnonempty hconn (hr.of_le (by simp)) hr_pos
    hr_ode with ⟨c₁, c₂, hc₂_pos, hr_eq⟩
  let s₀ := hnonempty.some; have hs₀ : s₀ ∈ I := hnonempty.some_mem
  have ha_const : ∀ s ∈ I, a s = a s₀ := fun s hs ↦
    hopen.is_const_of_deriv_eq_zero hconn (ha.differentiableOn (by simp))
      (fun t ht ↦ (hrot t ht).1) hs hs₀
  have hb_const : ∀ s ∈ I, b s = b s₀ := fun s hs ↦
    hopen.is_const_of_deriv_eq_zero hconn (hb.differentiableOn (by simp))
      (fun t ht ↦ (hrot t ht).2) hs hs₀
  have hc₁_ne : c₁ ≠ 0 := fun hc₁0 ↦ by
    have hr_ev : r =ᶠ[𝓝 s₀] fun _ ↦ c₂ := Filter.eventuallyEq_of_mem (hopen.mem_nhds hs₀)
      fun t ht ↦ by rw [hr_eq t ht, hc₁0, zero_mul, Real.exp_zero, mul_one]
    rcases hnonvert s₀ hs₀ with ⟨θ, hq⟩
    rw [hr_ev.deriv_eq, deriv_const, (hrot s₀ hs₀).1, (hrot s₀ hs₀).2] at hq; simp at hq
  refine ⟨c₁⁻¹, -(c₁⁻¹ * Real.log c₂), a s₀, b s₀, inv_ne_zero hc₁_ne, fun x hx ↦ ?_⟩
  rw [CyclicFoliation.mem_surface_iff, horizCircleFoliation_domain, horizCircleFoliation_param]
    at hx
  rcases hx with ⟨s, hs, θ, rfl⟩
  simp only [horizCircleParam_apply_zero, horizCircleParam_apply_one, horizCircleParam_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, ha_const s hs, hb_const s hs, add_sub_cancel_left]
  have hsq : (r s * Real.cos θ) ^ 2 + (r s * Real.sin θ) ^ 2 = r s ^ 2 := by
    linear_combination r s ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [hsq, Real.sqrt_sq (hr_pos s hs).le, hr_eq s hs,
    Real.log_mul hc₂_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hc₁_ne]; ring

/-- **Type I profile family (`\eqref{sol1}`).** -/
def typeIProfile (lam mu c : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ c * lam * Real.tan (c * s) / (lam ^ 2 + mu ^ 2),
   fun s ↦ c * mu * Real.tan (c * s) / (lam ^ 2 + mu ^ 2),
   fun s ↦ c / (Real.sqrt (lam ^ 2 + mu ^ 2) * Real.cos (c * s)))

/-- Defining formula for `typeIProfile`. -/
theorem typeIProfile_def (lam mu c : ℝ) :
    typeIProfile lam mu c =
      (fun s ↦ c * lam * Real.tan (c * s) / (lam ^ 2 + mu ^ 2),
       fun s ↦ c * mu * Real.tan (c * s) / (lam ^ 2 + mu ^ 2),
       fun s ↦ c / (Real.sqrt (lam ^ 2 + mu ^ 2) * Real.cos (c * s))) := by rfl

@[simp, grind =] theorem typeIProfile_fst_apply (lam mu c s : ℝ) :
    (typeIProfile lam mu c).1 s = c * lam * Real.tan (c * s) / (lam ^ 2 + mu ^ 2) := by rfl
@[simp, grind =] theorem typeIProfile_snd_fst_apply (lam mu c s : ℝ) :
    (typeIProfile lam mu c).2.1 s = c * mu * Real.tan (c * s) / (lam ^ 2 + mu ^ 2) := by rfl
@[simp, grind =] theorem typeIProfile_snd_snd_apply (lam mu c s : ℝ) :
    (typeIProfile lam mu c).2.2 s = c / (Real.sqrt (lam ^ 2 + mu ^ 2) * Real.cos (c * s)) := by rfl

/-- **Type II profile family (`\eqref{sol2}` and its vertical reflection `ε ∈ {1, -1}`).** -/
def typeIIProfile (lam mu c ε : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ -lam / ((lam ^ 2 + mu ^ 2) * s + ε * c * Real.sqrt (lam ^ 2 + mu ^ 2)),
   fun s ↦ -mu / ((lam ^ 2 + mu ^ 2) * s + ε * c * Real.sqrt (lam ^ 2 + mu ^ 2)),
   fun s ↦ 1 / (ε * Real.sqrt (lam ^ 2 + mu ^ 2) * s + c))

/-- Defining formula for `typeIIProfile`. -/
theorem typeIIProfile_def (lam mu c ε : ℝ) :
    typeIIProfile lam mu c ε =
      (fun s ↦ -lam / ((lam ^ 2 + mu ^ 2) * s + ε * c * Real.sqrt (lam ^ 2 + mu ^ 2)),
       fun s ↦ -mu / ((lam ^ 2 + mu ^ 2) * s + ε * c * Real.sqrt (lam ^ 2 + mu ^ 2)),
       fun s ↦ 1 / (ε * Real.sqrt (lam ^ 2 + mu ^ 2) * s + c)) := by rfl

@[simp, grind =] theorem typeIIProfile_fst_apply (lam mu c ε s : ℝ) :
    (typeIIProfile lam mu c ε).1 s =
      -lam / ((lam ^ 2 + mu ^ 2) * s + ε * c * Real.sqrt (lam ^ 2 + mu ^ 2)) := by rfl
@[simp, grind =] theorem typeIIProfile_snd_fst_apply (lam mu c ε s : ℝ) :
    (typeIIProfile lam mu c ε).2.1 s =
      -mu / ((lam ^ 2 + mu ^ 2) * s + ε * c * Real.sqrt (lam ^ 2 + mu ^ 2)) := by rfl
@[simp, grind =] theorem typeIIProfile_snd_snd_apply (lam mu c ε s : ℝ) :
    (typeIIProfile lam mu c ε).2.2 s = 1 / (ε * Real.sqrt (lam ^ 2 + mu ^ 2) * s + c) := by rfl

/-- **Type III profile family (`\eqref{sol3}` and its vertical reflection `ε ∈ {1, -1}`).** -/
def typeIIIProfile (lam mu c ε : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun s ↦ -ε * c * lam * Real.coth (ε * c * s) / (lam ^ 2 + mu ^ 2),
   fun s ↦ -ε * c * mu * Real.coth (ε * c * s) / (lam ^ 2 + mu ^ 2),
   fun s ↦ c / (Real.sqrt (lam ^ 2 + mu ^ 2) * Real.sinh (ε * c * s)))

/-- Defining formula for `typeIIIProfile`. -/
theorem typeIIIProfile_def (lam mu c ε : ℝ) :
    typeIIIProfile lam mu c ε =
      (fun s ↦ -ε * c * lam * Real.coth (ε * c * s) / (lam ^ 2 + mu ^ 2),
       fun s ↦ -ε * c * mu * Real.coth (ε * c * s) / (lam ^ 2 + mu ^ 2),
       fun s ↦ c / (Real.sqrt (lam ^ 2 + mu ^ 2) * Real.sinh (ε * c * s))) := by rfl

@[simp, grind =] theorem typeIIIProfile_fst_apply (lam mu c ε s : ℝ) :
    (typeIIIProfile lam mu c ε).1 s =
      -ε * c * lam * Real.coth (ε * c * s) / (lam ^ 2 + mu ^ 2) := by rfl
@[simp, grind =] theorem typeIIIProfile_snd_fst_apply (lam mu c ε s : ℝ) :
    (typeIIIProfile lam mu c ε).2.1 s =
      -ε * c * mu * Real.coth (ε * c * s) / (lam ^ 2 + mu ^ 2) := by rfl
@[simp, grind =] theorem typeIIIProfile_snd_snd_apply (lam mu c ε s : ℝ) :
    (typeIIIProfile lam mu c ε).2.2 s =
      c / (Real.sqrt (lam ^ 2 + mu ^ 2) * Real.sinh (ε * c * s)) := by rfl

/-- Predicate stating that `(a, b, r)` on `I` agrees up to a translation `(a₀, b₀, s₀)` of `ℝ³`
with one of the three non-rotational minimal families `typeIProfile`, `typeIIProfile`, or
`typeIIIProfile` (`lam² + mu² ≠ 0`, `c > 0`, `ε ∈ {1, -1}`). -/
def IsNonrotationalMinimalProfileOn (I : Set ℝ) (a b r : ℝ → ℝ) : Prop :=
  ∃ lam mu c s₀ a₀ b₀ : ℝ, lam ^ 2 + mu ^ 2 ≠ 0 ∧ 0 < c ∧
    ((∀ s ∈ I, a s = a₀ + (typeIProfile lam mu c).1 (s - s₀) ∧
        b s = b₀ + (typeIProfile lam mu c).2.1 (s - s₀) ∧
        r s = (typeIProfile lam mu c).2.2 (s - s₀)) ∨
      (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ I,
        a s = a₀ + (typeIIProfile lam mu c ε).1 (s - s₀) ∧
          b s = b₀ + (typeIIProfile lam mu c ε).2.1 (s - s₀) ∧
          r s = (typeIIProfile lam mu c ε).2.2 (s - s₀)) ∨
      (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ I,
        a s = a₀ + (typeIIIProfile lam mu c ε).1 (s - s₀) ∧
          b s = b₀ + (typeIIIProfile lam mu c ε).2.1 (s - s₀) ∧
          r s = (typeIIIProfile lam mu c ε).2.2 (s - s₀)))

/-- Defining formula for `IsNonrotationalMinimalProfileOn`. -/
theorem isNonrotationalMinimalProfileOn_def (I : Set ℝ) (a b r : ℝ → ℝ) :
    IsNonrotationalMinimalProfileOn I a b r =
      (∃ lam mu c s₀ a₀ b₀ : ℝ, lam ^ 2 + mu ^ 2 ≠ 0 ∧ 0 < c ∧
        ((∀ s ∈ I, a s = a₀ + (typeIProfile lam mu c).1 (s - s₀) ∧
            b s = b₀ + (typeIProfile lam mu c).2.1 (s - s₀) ∧
            r s = (typeIProfile lam mu c).2.2 (s - s₀)) ∨
          (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ I,
            a s = a₀ + (typeIIProfile lam mu c ε).1 (s - s₀) ∧
              b s = b₀ + (typeIIProfile lam mu c ε).2.1 (s - s₀) ∧
              r s = (typeIIProfile lam mu c ε).2.2 (s - s₀)) ∨
          (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ I,
            a s = a₀ + (typeIIIProfile lam mu c ε).1 (s - s₀) ∧
              b s = b₀ + (typeIIIProfile lam mu c ε).2.1 (s - s₀) ∧
              r s = (typeIIIProfile lam mu c ε).2.2 (s - s₀)))) := by rfl

@[simp, grind =] theorem isNonrotationalMinimalProfileOn_iff (I : Set ℝ) (a b r : ℝ → ℝ) :
    IsNonrotationalMinimalProfileOn I a b r ↔
      ∃ lam mu c s₀ a₀ b₀ : ℝ, lam ^ 2 + mu ^ 2 ≠ 0 ∧ 0 < c ∧
        ((∀ s ∈ I, a s = a₀ + (typeIProfile lam mu c).1 (s - s₀) ∧
            b s = b₀ + (typeIProfile lam mu c).2.1 (s - s₀) ∧
            r s = (typeIProfile lam mu c).2.2 (s - s₀)) ∨
          (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ I,
            a s = a₀ + (typeIIProfile lam mu c ε).1 (s - s₀) ∧
              b s = b₀ + (typeIIProfile lam mu c ε).2.1 (s - s₀) ∧
              r s = (typeIIProfile lam mu c ε).2.2 (s - s₀)) ∨
          (∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s ∈ I,
            a s = a₀ + (typeIIIProfile lam mu c ε).1 (s - s₀) ∧
              b s = b₀ + (typeIIIProfile lam mu c ε).2.1 (s - s₀) ∧
              r s = (typeIIIProfile lam mu c ε).2.2 (s - s₀))) := Iff.rfl

/-- **First integrals of the non-rotational `\eqref{rie}` system.** On a nonempty open preconnected
interval `I`, any non-rotational solution of `\eqref{rie}` admits constants `lam, mu, c₁` with
`lam² + mu² ≠ 0` such that `a' = lam r²`, `b' = mu r²`, and `(r'/r)² - (lam² + mu²) r² = c₁`. -/
theorem horizCircleParam_nonrotational_first_integral {I : Set ℝ} {a b r : ℝ → ℝ}
    (hopen : IsOpen I) (hnonempty : I.Nonempty) (hconn : IsPreconnected I)
    (ha : ContDiffOn ℝ 2 a I) (hb : ContDiffOn ℝ 2 b I) (hr : ContDiffOn ℝ 2 r I)
    (hr_pos : ∀ s ∈ I, 0 < r s)
    (hode : ∀ s ∈ I,
      r s * deriv (deriv a) s - 2 * deriv a s * deriv r s = 0 ∧
        r s * deriv (deriv b) s - 2 * deriv b s * deriv r s = 0 ∧
        deriv a s ^ 2 + deriv b s ^ 2 + deriv r s ^ 2 - r s * deriv (deriv r) s = 0)
    (hnonrot : ∃ s ∈ I, deriv a s ≠ 0 ∨ deriv b s ≠ 0) :
    ∃ lam mu c₁ : ℝ, lam ^ 2 + mu ^ 2 ≠ 0 ∧
      ∀ s ∈ I, deriv a s = lam * r s ^ 2 ∧ deriv b s = mu * r s ^ 2 ∧
        (deriv r s / r s) ^ 2 - (lam ^ 2 + mu ^ 2) * r s ^ 2 = c₁ := by
  have hr2_hd : ∀ s ∈ I, HasDerivAt (fun t ↦ r t ^ 2) (2 * r s * deriv r s) s := fun s hs ↦ by
    simpa [mul_assoc] using (contDiffOn2_diff_and_deriv hopen hr hs).1.hasDerivAt.fun_pow 2
  let s₀ := hnonempty.some; have hs₀ : s₀ ∈ I := hnonempty.some_mem
  have hconst_div : ∀ (g : ℝ → ℝ), ContDiffOn ℝ 2 g I →
      (∀ t ∈ I, r t * deriv (deriv g) t - 2 * deriv g t * deriv r t = 0) →
      ∀ s ∈ I, deriv g s = (deriv g s₀ / r s₀ ^ 2) * r s ^ 2 := fun g hg hg_ode s hs ↦
    (div_eq_iff (pow_ne_zero 2 (hr_pos s hs).ne')).mp
      (is_const_of_hasDerivAt_zero hopen hconn hs₀ (fun t ht ↦
        ((contDiffOn2_diff_and_deriv hopen hg ht).2.hasDerivAt.fun_div (hr2_hd t ht)
          (pow_ne_zero 2 (hr_pos t ht).ne')).congr_deriv (by
            have hnum : deriv (deriv g) t * r t ^ 2 - deriv g t * (2 * r t * deriv r t) = 0 := by
              linear_combination r t * hg_ode t ht
            rw [hnum, zero_div])) s hs)
  let lam := deriv a s₀ / r s₀ ^ 2; let mu := deriv b s₀ / r s₀ ^ 2
  have ha_eq : ∀ s ∈ I, deriv a s = lam * r s ^ 2 := hconst_div a ha fun t ht ↦ (hode t ht).1
  have hb_eq : ∀ s ∈ I, deriv b s = mu * r s ^ 2 := hconst_div b hb fun t ht ↦ (hode t ht).2.1
  have hK2 : lam ^ 2 + mu ^ 2 ≠ 0 := fun h0 ↦ by
    have hlam : lam = 0 := by nlinarith [sq_nonneg lam, sq_nonneg mu]
    have hmu : mu = 0 := by nlinarith [sq_nonneg lam, sq_nonneg mu]
    rcases hnonrot with ⟨s, hs, hne | hne⟩
    · exact hne (by rw [ha_eq s hs, hlam, zero_mul])
    · exact hne (by rw [hb_eq s hs, hmu, zero_mul])
  refine ⟨lam, mu, (deriv r s₀ / r s₀) ^ 2 - (lam ^ 2 + mu ^ 2) * r s₀ ^ 2, hK2,
    fun s hs ↦ ⟨ha_eq s hs, hb_eq s hs, ?_⟩⟩
  exact is_const_of_hasDerivAt_zero hopen hconn hs₀ (fun t ht ↦ by
    rcases contDiffOn2_diff_and_deriv hopen hr ht with ⟨hr_d, hr'_d⟩
    have hq_hd := hr'_d.hasDerivAt.fun_div hr_d.hasDerivAt (hr_pos t ht).ne'
    refine ((hq_hd.fun_pow 2).fun_sub ((hr2_hd t ht).const_mul (lam ^ 2 + mu ^ 2))).congr_deriv ?_
    have h3 := (hode t ht).2.2; rw [ha_eq t ht, hb_eq t ht] at h3
    have hrr : deriv (deriv r) t * r t - deriv r t * deriv r t = (lam ^ 2 + mu ^ 2) * r t ^ 4 := by
      linear_combination -h3
    have hrt := (hr_pos t ht).ne'
    rw [hrr]; field_simp [hrt]
    linear_combination 2 * (lam ^ 2 + mu ^ 2) * r t * deriv r t * mul_inv_cancel₀ hrt) s hs

private lemma inv_radius_linear_ode {I : Set ℝ} {r : ℝ → ℝ} {K2 c₁ : ℝ}
    (hopen : IsOpen I) (hr : ContDiffOn ℝ 2 r I) (hr_pos : ∀ s ∈ I, 0 < r s)
    (hrr : ∀ s ∈ I, K2 * r s ^ 4 + deriv r s ^ 2 - r s * deriv (deriv r) s = 0)
    (hfi : ∀ s ∈ I, (deriv r s / r s) ^ 2 - K2 * r s ^ 2 = c₁) :
    let f : ℝ → ℝ := fun s ↦ (r s)⁻¹
    ∀ s ∈ I, HasDerivAt f (-deriv r s / r s ^ 2) s ∧
      HasDerivAt (deriv f) (c₁ * f s) s ∧ deriv f s ^ 2 - c₁ * f s ^ 2 = K2 := by
  intro f s hs
  rcases contDiffOn2_diff_and_deriv hopen hr hs with ⟨hr_diff, hr'_diff⟩
  have hrs := (hr_pos s hs).ne'
  have hf_hd : ∀ t ∈ I, HasDerivAt f (-deriv r t / r t ^ 2) t := fun t ht ↦
    (contDiffOn2_diff_and_deriv hopen hr ht).1.hasDerivAt.inv (hr_pos t ht).ne'
  have hf_ev : deriv f =ᶠ[𝓝 s] fun t ↦ -deriv r t / r t ^ 2 :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hs) fun t ht ↦ (hf_hd t ht).deriv
  have hf'_hd : HasDerivAt (fun t ↦ -deriv r t / r t ^ 2) (c₁ * f s) s := by
    have hr2_hd : HasDerivAt (fun t ↦ r t ^ 2) (2 * r s * deriv r s) s := by
      simpa [mul_assoc] using hr_diff.hasDerivAt.fun_pow 2
    refine ((hr'_diff.hasDerivAt.fun_neg).fun_div hr2_hd (pow_ne_zero 2 hrs)).congr_deriv ?_
    have h1 := hrr s hs; have h2 := hfi s hs; dsimp only [f]
    field_simp [hrs] at h2 ⊢; linear_combination h1 + h2
  refine ⟨hf_hd s hs, hf'_hd.congr_of_eventuallyEq hf_ev, ?_⟩
  rw [(hf_hd s hs).deriv]; have h2 := hfi s hs; dsimp only [f]; field_simp [hrs] at h2 ⊢; linarith

private lemma integrate_centers_of_antideriv {I : Set ℝ} {a b r φ : ℝ → ℝ} {lam mu : ℝ}
    (hopen : IsOpen I) (hnonempty : I.Nonempty) (hconn : IsPreconnected I)
    (ha : ContDiffOn ℝ 2 a I) (hb : ContDiffOn ℝ 2 b I)
    (ha' : ∀ s ∈ I, deriv a s = lam * r s ^ 2) (hb' : ∀ s ∈ I, deriv b s = mu * r s ^ 2)
    (hφ : ∀ s ∈ I, HasDerivAt φ (r s ^ 2) s) :
    ∃ a₀ b₀ : ℝ, ∀ s ∈ I, a s = a₀ + lam * φ s ∧ b s = b₀ + mu * φ s := by
  let s₁ := hnonempty.some; have hs₁ : s₁ ∈ I := hnonempty.some_mem
  have ha_eq := is_const_of_hasDerivAt_zero hopen hconn hs₁ fun s hs ↦
    ((contDiffOn2_diff_and_deriv hopen ha hs).1.hasDerivAt.fun_sub
      ((hφ s hs).const_mul lam)).congr_deriv (by rw [ha' s hs, sub_self])
  have hb_eq := is_const_of_hasDerivAt_zero hopen hconn hs₁ fun s hs ↦
    ((contDiffOn2_diff_and_deriv hopen hb hs).1.hasDerivAt.fun_sub
      ((hφ s hs).const_mul mu)).congr_deriv (by rw [hb' s hs, sub_self])
  exact ⟨a s₁ - lam * φ s₁, b s₁ - mu * φ s₁,
    fun s hs ↦ ⟨by linarith [ha_eq s hs], by linarith [hb_eq s hs]⟩⟩

/-- **Complete non-rotational classification for `Λ = 0` (`\eqref{sol1}`–`\eqref{sol3}` with
reflection sign `ε ∈ {1, -1}`).** -/
theorem horizCircleParam_nonrotational_classification {I : Set ℝ} {a b r : ℝ → ℝ}
    (hopen : IsOpen I) (hnonempty : I.Nonempty) (hconn : IsPreconnected I)
    (ha : ContDiffOn ℝ 2 a I) (hb : ContDiffOn ℝ 2 b I) (hr : ContDiffOn ℝ 2 r I)
    (hr_pos : ∀ s ∈ I, 0 < r s)
    (hode : ∀ s ∈ I,
      r s * deriv (deriv a) s - 2 * deriv a s * deriv r s = 0 ∧
        r s * deriv (deriv b) s - 2 * deriv b s * deriv r s = 0 ∧
        deriv a s ^ 2 + deriv b s ^ 2 + deriv r s ^ 2 - r s * deriv (deriv r) s = 0)
    (hnonrot : ∃ s ∈ I, deriv a s ≠ 0 ∨ deriv b s ≠ 0) :
    IsNonrotationalMinimalProfileOn I a b r := by
  rcases horizCircleParam_nonrotational_first_integral hopen hnonempty hconn ha hb hr hr_pos hode
    hnonrot with ⟨lam, mu, c₁, hK2, hfi_all⟩
  have hK2_pos : 0 < lam ^ 2 + mu ^ 2 := lt_of_le_of_ne (by positivity) hK2.symm
  let K := Real.sqrt (lam ^ 2 + mu ^ 2)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr hK2_pos
  have hK_sq : K ^ 2 = lam ^ 2 + mu ^ 2 := Real.sq_sqrt hK2_pos.le
  have hrr : ∀ s ∈ I, (lam ^ 2 + mu ^ 2) * r s ^ 4 + deriv r s ^ 2 - r s * deriv (deriv r) s = 0 :=
    fun s hs ↦ by
      have h3 := (hode s hs).2.2; rw [(hfi_all s hs).1, (hfi_all s hs).2.1] at h3
      linear_combination h3
  let f : ℝ → ℝ := fun s ↦ (r s)⁻¹
  have hf_ode := inv_radius_linear_ode hopen hr hr_pos hrr (fun s hs ↦ (hfi_all s hs).2.2)
  let s₁ := hnonempty.some; have hs₁ : s₁ ∈ I := hnonempty.some_mem
  rcases lt_trichotomy c₁ 0 with hc₁_neg | hc₁_zero | hc₁_pos
  · -- Case c₁ < 0: Type I
    let c := Real.sqrt (-c₁)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (neg_pos.mpr hc₁_neg)
    have hc_sq : c ^ 2 = -c₁ := Real.sq_sqrt (neg_pos.mpr hc₁_neg).le
    let A₀ := f s₁ * Real.cos (c * s₁) - (deriv f s₁ / c) * Real.sin (c * s₁)
    let B₀ := f s₁ * Real.sin (c * s₁) + (deriv f s₁ / c) * Real.cos (c * s₁)
    have hA_eq : ∀ s ∈ I, f s * Real.cos (c * s) - (deriv f s / c) * Real.sin (c * s) = A₀ :=
      is_const_of_hasDerivAt_zero hopen hconn hs₁ fun s hs ↦ by
        have hlin := hasDerivAt_const_mul_id c s
        refine (((hf_ode s hs).1.fun_mul (hasDerivAt_comp_fun (Real.hasDerivAt_cos _) hlin)).fun_sub
          (((hf_ode s hs).2.1.div_const c).fun_mul
            (hasDerivAt_comp_fun (Real.hasDerivAt_sin _) hlin))).congr_deriv ?_
        rw [← (hf_ode s hs).1.deriv]; field_simp [hc_pos.ne']
        linear_combination -f s * Real.sin (c * s) * hc_sq
    have hB_eq : ∀ s ∈ I, f s * Real.sin (c * s) + (deriv f s / c) * Real.cos (c * s) = B₀ :=
      is_const_of_hasDerivAt_zero hopen hconn hs₁ fun s hs ↦ by
        have hlin := hasDerivAt_const_mul_id c s
        refine (((hf_ode s hs).1.fun_mul (hasDerivAt_comp_fun (Real.hasDerivAt_sin _) hlin)).fun_add
          (((hf_ode s hs).2.1.div_const c).fun_mul
            (hasDerivAt_comp_fun (Real.hasDerivAt_cos _) hlin))).congr_deriv ?_
        rw [← (hf_ode s hs).1.deriv]; field_simp [hc_pos.ne']
        linear_combination f s * Real.cos (c * s) * hc_sq
    have hf_eq : ∀ s ∈ I, f s = A₀ * Real.cos (c * s) + B₀ * Real.sin (c * s) := fun s hs ↦ by
      linear_combination Real.cos (c * s) * hA_eq s hs + Real.sin (c * s) * hB_eq s hs -
        f s * Real.cos_sq_add_sin_sq (c * s)
    have hAB_sq : c ^ 2 * (A₀ ^ 2 + B₀ ^ 2) = K ^ 2 := by
      have hsum : A₀ ^ 2 + B₀ ^ 2 = f s₁ ^ 2 + (deriv f s₁ / c) ^ 2 := by
        dsimp only [A₀, B₀]
        linear_combination (f s₁ ^ 2 + (deriv f s₁ / c) ^ 2) * Real.cos_sq_add_sin_sq (c * s₁)
      rw [hsum]; field_simp [hc_pos.ne']
      linear_combination (hf_ode s₁ hs₁).2.2 - hK_sq + f s₁ ^ 2 * hc_sq
    rcases exists_angle_cos_sin (show (c * A₀ / K) ^ 2 + (c * B₀ / K) ^ 2 = 1 by
      field_simp [hK_pos.ne']; linarith) with ⟨φ, hcosφ, hsinφ⟩
    let s₀ := φ / c
    have hr_eq : ∀ s ∈ I, r s = (typeIProfile lam mu c).2.2 (s - s₀) := fun s hs ↦ by
      have hf_cos : f s = (K / c) * Real.cos (c * (s - s₀)) := by
        rw [show c * (s - s₀) = c * s - φ by dsimp only [s₀]; field_simp [hc_pos.ne'],
          Real.cos_sub, hcosφ, hsinφ, hf_eq s hs]; field_simp [hc_pos.ne', hK_pos.ne']
      rw [typeIProfile_snd_snd_apply, show r s = (f s)⁻¹ from (inv_inv (r s)).symm, hf_cos]
      field_simp [hc_pos.ne', hK_pos.ne']; rfl
    have hφ_hd : ∀ s ∈ I,
        HasDerivAt (fun t ↦ c * Real.tan (c * (t - s₀)) / (lam ^ 2 + mu ^ 2)) (r s ^ 2) s :=
      fun s hs ↦ by
        have hcos_ne : Real.cos (c * (s - s₀)) ≠ 0 := fun h0 ↦ by
          have h := hr_eq s hs
          simp only [typeIProfile_snd_snd_apply, h0, mul_zero, div_zero] at h
          exact (hr_pos s hs).ne' h
        have hlin : HasDerivAt (fun t ↦ c * (t - s₀)) c s := by
          simpa using ((hasDerivAt_id s).sub_const s₀).const_mul c
        refine (((hasDerivAt_comp_fun (g := fun t ↦ c * (t - s₀))
          (Real.hasDerivAt_tan hcos_ne) hlin).const_mul c).div_const
          (lam ^ 2 + mu ^ 2)).congr_deriv ?_
        rw [hr_eq s hs, typeIProfile_snd_snd_apply, div_pow, mul_pow, hK_sq]
        field_simp [hK2, hcos_ne]
    rcases integrate_centers_of_antideriv hopen hnonempty hconn ha hb
      (fun s hs ↦ (hfi_all s hs).1) (fun s hs ↦ (hfi_all s hs).2.1) hφ_hd with ⟨a₀, b₀, hab⟩
    exact ⟨lam, mu, c, s₀, a₀, b₀, hK2, hc_pos, Or.inl fun s hs ↦
      ⟨by rw [(hab s hs).1, typeIProfile_fst_apply]; ring,
       by rw [(hab s hs).2, typeIProfile_snd_fst_apply]; ring, hr_eq s hs⟩⟩
  · -- Case c₁ = 0: Type II
    have hf'_const : ∀ s ∈ I, deriv f s = deriv f s₁ :=
      is_const_of_hasDerivAt_zero hopen hconn hs₁ fun t ht ↦ by
        have h := (hf_ode t ht).2.1; rwa [hc₁_zero, zero_mul] at h
    let α := deriv f s₁
    have hα_sq : α ^ 2 = K ^ 2 := by
      have he := (hf_ode s₁ hs₁).2.2; rw [hc₁_zero, zero_mul, sub_zero] at he; linarith [hK_sq]
    let ε : ℝ := if α = K then 1 else -1
    have hε : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
    have hε_sq : ε ^ 2 = 1 := by rcases hε with h1 | h1 <;> rw [h1] <;> norm_num
    have hε_ne : ε ≠ 0 := by rcases hε with h1 | h1 <;> rw [h1] <;> norm_num
    have hα : α = ε * K := by
      dsimp only [ε]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hα_sq with h1 | h1 <;> split_ifs <;> linarith
    let β := f s₁ - α * s₁
    have hf_lin : ∀ s ∈ I, f s = ε * K * s + β := fun s hs ↦ by
      have h := is_const_of_hasDerivAt_zero hopen hconn hs₁ (fun t ht ↦
        ((hf_ode t ht).1.fun_sub (hasDerivAt_const_mul_id α t)).congr_deriv
          (by rw [← (hf_ode t ht).1.deriv, hf'_const t ht, sub_self])) s hs
      dsimp only [f, β] at h ⊢; rw [hα] at h ⊢; linarith
    let s₀ := (1 - β) / (ε * K)
    have hr_eq : ∀ s ∈ I, r s = (typeIIProfile lam mu 1 ε).2.2 (s - s₀) := fun s hs ↦ by
      rw [typeIIProfile_snd_snd_apply]; change r s = 1 / (ε * K * (s - s₀) + 1)
      rw [show ε * K * (s - s₀) + 1 = f s by
        rw [hf_lin s hs]; dsimp only [s₀]; field_simp [hε_ne, hK_pos.ne']; ring,
        one_div]; exact (inv_inv (r s)).symm
    have hφ_hd : ∀ s ∈ I,
        HasDerivAt (fun t ↦ -1 / ((lam ^ 2 + mu ^ 2) * (t - s₀) + ε * 1 * K)) (r s ^ 2) s :=
      fun s hs ↦ by
        have hD_eq : (lam ^ 2 + mu ^ 2) * (s - s₀) + ε * 1 * K =
            ε * K * (ε * K * (s - s₀) + 1) := by
          have hsq : (ε * K) ^ 2 = lam ^ 2 + mu ^ 2 := by rw [mul_pow, hε_sq, hK_sq, one_mul]
          linear_combination -(s - s₀) * hsq
        have hu_ne : ε * K * (s - s₀) + 1 ≠ 0 := fun h0 ↦ by
          have h := hr_eq s hs; simp only [typeIIProfile_snd_snd_apply] at h
          change r s = 1 / (ε * K * (s - s₀) + 1) at h
          rw [h0, div_zero] at h; exact (hr_pos s hs).ne' h
        have hD_ne : (lam ^ 2 + mu ^ 2) * (s - s₀) + ε * 1 * K ≠ 0 := by
          rw [hD_eq]; exact mul_ne_zero (mul_ne_zero hε_ne hK_pos.ne') hu_ne
        have hlin : HasDerivAt (fun t ↦ (lam ^ 2 + mu ^ 2) * (t - s₀) + ε * 1 * K)
            (lam ^ 2 + mu ^ 2) s := by
          simpa using
            (((hasDerivAt_id s).sub_const s₀).const_mul (lam ^ 2 + mu ^ 2)).add_const (ε * 1 * K)
        refine ((hasDerivAt_const s (-1 : ℝ)).fun_div hlin hD_ne).congr_deriv ?_
        rw [hr_eq s hs, typeIIProfile_snd_snd_apply]
        change (0 * _ - -1 * (lam ^ 2 + mu ^ 2)) / _ = (1 / (ε * K * (s - s₀) + 1)) ^ 2
        rw [hD_eq]; field_simp [hε_ne, hK_pos.ne', hu_ne]; rw [hε_sq, hK_sq]; ring
    rcases integrate_centers_of_antideriv hopen hnonempty hconn ha hb
      (fun s hs ↦ (hfi_all s hs).1) (fun s hs ↦ (hfi_all s hs).2.1) hφ_hd with ⟨a₀, b₀, hab⟩
    exact ⟨lam, mu, 1, s₀, a₀, b₀, hK2, zero_lt_one, Or.inr <| Or.inl ⟨ε, hε, fun s hs ↦
      ⟨by rw [(hab s hs).1, typeIIProfile_fst_apply]; ring,
       by rw [(hab s hs).2, typeIIProfile_snd_fst_apply]; ring, hr_eq s hs⟩⟩⟩
  · -- Case c₁ > 0: Type III
    let c := Real.sqrt c₁
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hc₁_pos
    have hc_sq : c ^ 2 = c₁ := Real.sq_sqrt hc₁_pos.le
    let A₀ := Real.exp (-c * s₁) * (f s₁ + deriv f s₁ / c)
    let B₀ := Real.exp (c * s₁) * (f s₁ - deriv f s₁ / c)
    have hA_eq : ∀ s ∈ I, Real.exp (-c * s) * (f s + deriv f s / c) = A₀ :=
      is_const_of_hasDerivAt_zero hopen hconn hs₁ fun s hs ↦ by
        have hexp := hasDerivAt_comp_fun (Real.hasDerivAt_exp _) (hasDerivAt_const_mul_id (-c) s)
        refine (hexp.fun_mul ((hf_ode s hs).1.fun_add ((hf_ode s hs).2.1.div_const c))).congr_deriv
          ?_
        rw [← (hf_ode s hs).1.deriv]; field_simp [hc_pos.ne']
        linear_combination -Real.exp (-(c * s)) * f s * hc_sq
    have hB_eq : ∀ s ∈ I, Real.exp (c * s) * (f s - deriv f s / c) = B₀ :=
      is_const_of_hasDerivAt_zero hopen hconn hs₁ fun s hs ↦ by
        have hexp := hasDerivAt_comp_fun (Real.hasDerivAt_exp _) (hasDerivAt_const_mul_id c s)
        refine (hexp.fun_mul ((hf_ode s hs).1.fun_sub ((hf_ode s hs).2.1.div_const c))).congr_deriv
          ?_
        rw [← (hf_ode s hs).1.deriv]; field_simp [hc_pos.ne']
        linear_combination Real.exp (c * s) * f s * hc_sq
    have hf_eq : ∀ s ∈ I, f s = (A₀ * Real.exp (c * s) + B₀ * Real.exp (-c * s)) / 2 :=
      fun s hs ↦ by
        have h1 : f s + deriv f s / c = A₀ * Real.exp (c * s) := by
          rw [← hA_eq s hs, mul_comm (Real.exp (-c * s)), mul_assoc, ← Real.exp_add]; simp
        have h2 : f s - deriv f s / c = B₀ * Real.exp (-c * s) := by
          rw [← hB_eq s hs, mul_comm (Real.exp (c * s)), mul_assoc, ← Real.exp_add]; simp
        linarith
    have hAB_prod : A₀ * B₀ = -(K / c) ^ 2 := by
      have hexp : Real.exp (-c * s₁) * Real.exp (c * s₁) = 1 := by rw [← Real.exp_add]; simp
      have hprod : A₀ * B₀ = f s₁ ^ 2 - (deriv f s₁ / c) ^ 2 := by
        dsimp only [A₀, B₀]
        calc _ = (Real.exp (-c * s₁) * Real.exp (c * s₁)) *
              ((f s₁ + deriv f s₁ / c) * (f s₁ - deriv f s₁ / c)) := by ring
          _ = f s₁ ^ 2 - (deriv f s₁ / c) ^ 2 := by rw [hexp, one_mul]; ring
      rw [hprod]; field_simp [hc_pos.ne']
      linear_combination -(hf_ode s₁ hs₁).2.2 + hK_sq + f s₁ ^ 2 * hc_sq
    have hA₀_ne : A₀ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hAB_prod; linarith [sq_pos_of_pos (div_pos hK_pos hc_pos)]
    let ε : ℝ := if 0 < A₀ then 1 else -1
    have hε : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
    have hε_sq : ε ^ 2 = 1 := by rcases hε with h1 | h1 <;> rw [h1] <;> norm_num
    have hεA_pos : 0 < ε * A₀ := by
      dsimp only [ε]; split_ifs with h
      · simpa using h
      · linarith [lt_of_le_of_ne (le_of_not_gt h) hA₀_ne]
    let s₀ := -Real.log (ε * A₀ * c / K) / c
    have hcs₀ : c * s₀ = -Real.log (ε * A₀ * c / K) := by dsimp only [s₀]; field_simp [hc_pos.ne']
    have hpos_arg : 0 < ε * A₀ * c / K := div_pos (mul_pos hεA_pos hc_pos) hK_pos
    have hA_shift : A₀ * Real.exp (c * s₀) = ε * (K / c) := by
      rw [hcs₀, Real.exp_neg, Real.exp_log hpos_arg, inv_div]
      rcases hε with h1 | h1 <;> (rw [h1]; field_simp [hc_pos.ne', hA₀_ne])
    have hB_shift : B₀ * Real.exp (-c * s₀) = -(ε * (K / c)) := by
      rw [show -c * s₀ = -(c * s₀) by ring, hcs₀, neg_neg, Real.exp_log hpos_arg,
        eq_div_of_mul_eq hA₀_ne (by linarith [hAB_prod] : B₀ * A₀ = -(K / c) ^ 2)]
      field_simp [hc_pos.ne', hK_pos.ne', hA₀_ne]
    have hr_eq : ∀ s ∈ I, r s = (typeIIIProfile lam mu c ε).2.2 (s - s₀) := fun s hs ↦ by
      have hf_sinh : f s = (K / c) * Real.sinh (ε * c * (s - s₀)) := by
        rw [hf_eq s hs, Real.sinh_eq,
          show Real.exp (c * s) = Real.exp (c * s₀) * Real.exp (c * (s - s₀)) by
            rw [← Real.exp_add]; congr 1; ring,
          show Real.exp (-c * s) = Real.exp (-c * s₀) * Real.exp (-c * (s - s₀)) by
            rw [← Real.exp_add]; congr 1; ring,
          ← mul_assoc, ← mul_assoc, hA_shift, hB_shift]
        rcases hε with h1 | h1 <;> rw [h1]
        · rw [show (1 : ℝ) * c * (s - s₀) = c * (s - s₀) by ring,
            show -(c * (s - s₀)) = -c * (s - s₀) by ring]; ring
        · rw [show (-1 : ℝ) * c * (s - s₀) = -c * (s - s₀) by ring,
            show -(-c * (s - s₀)) = c * (s - s₀) by ring]; ring
      rw [typeIIIProfile_snd_snd_apply, show r s = (f s)⁻¹ from (inv_inv (r s)).symm, hf_sinh]
      field_simp [hc_pos.ne', hK_pos.ne']; rfl
    have hφ_hd : ∀ s ∈ I,
        HasDerivAt (fun t ↦ -ε * c * Real.coth (ε * c * (t - s₀)) / (lam ^ 2 + mu ^ 2))
          (r s ^ 2) s := fun s hs ↦ by
      have hsh_ne : Real.sinh (ε * c * (s - s₀)) ≠ 0 := fun h0 ↦ by
        have h := hr_eq s hs
        simp only [typeIIIProfile_snd_snd_apply, h0, mul_zero, div_zero] at h
        exact (hr_pos s hs).ne' h
      have harg_ne : ε * c * (s - s₀) ≠ 0 := fun h0 ↦ hsh_ne (by rw [h0, Real.sinh_zero])
      have hlin : HasDerivAt (fun t ↦ ε * c * (t - s₀)) (ε * c) s := by
        simpa using ((hasDerivAt_id s).sub_const s₀).const_mul (ε * c)
      refine (((hasDerivAt_comp_fun (g := fun t ↦ ε * c * (t - s₀))
        (Real.hasDerivAt_coth harg_ne) hlin).const_mul (-ε * c)).div_const
        (lam ^ 2 + mu ^ 2)).congr_deriv ?_
      rw [hr_eq s hs, typeIIIProfile_snd_snd_apply, div_pow, mul_pow, hK_sq]
      field_simp [hK2, hsh_ne]; rw [hε_sq]
    rcases integrate_centers_of_antideriv hopen hnonempty hconn ha hb
      (fun s hs ↦ (hfi_all s hs).1) (fun s hs ↦ (hfi_all s hs).2.1) hφ_hd with ⟨a₀, b₀, hab⟩
    exact ⟨lam, mu, c, s₀, a₀, b₀, hK2, hc_pos, Or.inr <| Or.inr ⟨ε, hε, fun s hs ↦
      ⟨by rw [(hab s hs).1, typeIIIProfile_fst_apply]; ring,
       by rw [(hab s hs).2, typeIIIProfile_snd_fst_apply]; ring, hr_eq s hs⟩⟩⟩

/-! ### 3. Geometric Properties: Embeddedness and Vertical Plane of Symmetry -/

/-- **Embeddedness of horizontal circle parametrizations.** Whenever `r s > 0` on `I`, the map
`horizCircleParam a b r` is injective on `I × [0, 2π)`. -/
theorem injOn_horizCircleParam {I : Set ℝ} {a b r : ℝ → ℝ} (hr_pos : ∀ s ∈ I, 0 < r s) :
    Set.InjOn (horizCircleParam a b r) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ Set.Ico 0 (2 * Real.pi)} := by
  intro p hp q hq heq
  have h2 : p 0 = q 0 := by
    simpa only [horizCircleParam_apply_two] using congrArg (fun v : ℝ³ ↦ v 2) heq
  have h0 : a (q 0) + r (q 0) * Real.cos (p 1) = a (q 0) + r (q 0) * Real.cos (q 1) := by
    simpa only [horizCircleParam_apply_zero, h2] using congrArg (fun v : ℝ³ ↦ v 0) heq
  have h1 : b (q 0) + r (q 0) * Real.sin (p 1) = b (q 0) + r (q 0) * Real.sin (q 1) := by
    simpa only [horizCircleParam_apply_one, h2] using congrArg (fun v : ℝ³ ↦ v 1) heq
  have hrq := (hr_pos (q 0) hq.1).ne'
  have hcos : Real.cos (p 1) = Real.cos (q 1) := mul_left_cancel₀ hrq (by linarith)
  have hsin : Real.sin (p 1) = Real.sin (q 1) := mul_left_cancel₀ hrq (by linarith)
  have hθ : p 1 = q 1 := injOn_exp_Ico_two_pi hp.2 hq.2 (by
    dsimp only; rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hcos, hsin])
  ext i; fin_cases i
  · exact h2
  · exact hθ

/-- **Orthogonal reflection of `ℝ³`** across the affine plane through `p₀` with unit normal `n`:
`x ↦ x - 2 ⟪x - p₀, n⟫ n`. -/
def reflectAcrossPlane (p₀ n : ℝ³) (x : ℝ³) : ℝ³ := x - (2 * inner ℝ (x - p₀) n) • n

/-- Defining formula for `reflectAcrossPlane`. -/
theorem reflectAcrossPlane_def (p₀ n x : ℝ³) :
    reflectAcrossPlane p₀ n x = x - (2 * inner ℝ (x - p₀) n) • n := by rfl

@[simp, grind =] theorem reflectAcrossPlane_apply (p₀ n x : ℝ³) :
    reflectAcrossPlane p₀ n x = x - (2 * inner ℝ (x - p₀) n) • n := by rfl

/-- **Vertical plane of symmetry for non-rotational horizontal foliations.** If `a' = lam r²` and
`b' = mu r²` on `I` with `lam² + mu² ≠ 0`, then for any `s₀ ∈ I` the curve of centers
`s ↦ (a(s), b(s), s)` lies in the vertical plane through `(a(s₀), b(s₀), 0)` with unit normal
`n = (1 / √(lam² + mu²)) (-mu, lam, 0)`, and reflection across this plane preserves `F.surface`. -/
theorem horizCircleFoliation_center_in_vertical_plane_and_symmetric
    (I : Set ℝ) (a b r : ℝ → ℝ) (hopen : IsOpen I) (hnonempty : I.Nonempty)
    (hconn : IsPreconnected I) (ha : ContDiffOn ℝ ⊤ a I) (hb : ContDiffOn ℝ ⊤ b I)
    (hr : ContDiffOn ℝ ⊤ r I) (hr_pos : ∀ s ∈ I, 0 < r s) {lam mu : ℝ}
    (hK2 : lam ^ 2 + mu ^ 2 ≠ 0)
    (ha' : ∀ s ∈ I, deriv a s = lam * r s ^ 2)
    (hb' : ∀ s ∈ I, deriv b s = mu * r s ^ 2) {s₀ : ℝ} (hs₀ : s₀ ∈ I) :
    let F := horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos
    let p₀ : ℝ³ := toLp 2 ![a s₀, b s₀, 0]
    let n : ℝ³ := (Real.sqrt (lam ^ 2 + mu ^ 2))⁻¹ • toLp 2 ![-mu, lam, 0]
    ‖n‖ = 1 ∧ n 2 = 0 ∧
      (∀ s ∈ I, inner ℝ (toLp 2 ![a s, b s, s] - p₀) n = 0) ∧
      (∀ x ∈ F.surface, reflectAcrossPlane p₀ n x ∈ F.surface) := by
  intro F p₀ n
  have hK2_pos : 0 < lam ^ 2 + mu ^ 2 := lt_of_le_of_ne (by positivity) hK2.symm
  let K := Real.sqrt (lam ^ 2 + mu ^ 2)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr hK2_pos
  have hK_sq : K ^ 2 = lam ^ 2 + mu ^ 2 := Real.sq_sqrt hK2_pos.le
  have hn0 : n 0 = K⁻¹ * (-mu) := by simp [n, K]
  have hn1 : n 1 = K⁻¹ * lam := by simp [n, K]
  have hn2 : n 2 = 0 := by simp [n]
  have hn_norm : ‖n‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hn0, hn1, hn2]
    field_simp [hK_pos.ne']; linear_combination -hK_sq
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have h : ‖n‖ ^ 2 = 1 := by rw [hn_norm, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hn2] at h; linarith
  have hcomb_eq : ∀ s ∈ I, -mu * (a s - a s₀) + lam * (b s - b s₀) = 0 := fun s hs ↦ by
    have h := is_const_of_hasDerivAt_zero hopen hconn hs₀ (fun t ht ↦
      ((((ha.contDiffAt (hopen.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt.const_mul (-mu)
        ).fun_add (((hb.contDiffAt (hopen.mem_nhds ht)).differentiableAt (by simp)).hasDerivAt
          |>.const_mul lam)).congr_deriv (by rw [ha' t ht, hb' t ht]; ring)) s hs
    linarith
  have hcenter : ∀ s ∈ I, inner ℝ (toLp 2 ![a s, b s, s] - p₀) n = 0 := fun s hs ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, p₀, hn0, hn1, hn2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, zero_mul, add_zero]
    linear_combination K⁻¹ * hcomb_eq s hs
  refine ⟨hn_norm, hn2, hcenter, fun x hx ↦ ?_⟩
  rw [CyclicFoliation.mem_surface_iff, horizCircleFoliation_domain, horizCircleFoliation_param]
    at hx ⊢
  rcases hx with ⟨s, hs, θ, rfl⟩
  let d := n 0 * Real.cos θ + n 1 * Real.sin θ
  rcases exists_angle_cos_sin (show (Real.cos θ - 2 * d * n 0) ^ 2 +
      (Real.sin θ - 2 * d * n 1) ^ 2 = 1 by
    dsimp only [d]; linear_combination Real.cos_sq_add_sin_sq θ + 4 * d ^ 2 * hn_sq)
    with ⟨θ', hcos', hsin'⟩
  have hinner : inner ℝ (horizCircleParam a b r (toLp 2 ![s, θ]) - p₀) n = r s * d := by
    have hc := hcenter s hs
    rw [PiLp.inner_apply, Fin.sum_univ_three] at hc ⊢
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, horizCircleParam_apply_zero,
      horizCircleParam_apply_one, horizCircleParam_apply_two, p₀, hn2, zero_mul, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hc ⊢
    dsimp only [d]; linear_combination hc
  let rhs := reflectAcrossPlane p₀ n (horizCircleParam a b r (toLp 2 ![s, θ]))
  refine ⟨s, hs, θ', ?_⟩
  ext k; fin_cases k
  · change horizCircleParam a b r (toLp 2 ![s, θ']) 0 = rhs 0
    simp only [rhs, horizCircleParam_apply_zero, reflectAcrossPlane_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hcos', hinner]; ring
  · change horizCircleParam a b r (toLp 2 ![s, θ']) 1 = rhs 1
    simp only [rhs, horizCircleParam_apply_one, reflectAcrossPlane_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, hsin', hinner]; ring
  · change horizCircleParam a b r (toLp 2 ![s, θ']) 2 = rhs 2
    simp only [rhs, horizCircleParam_apply_two, reflectAcrossPlane_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, hn2, mul_zero, sub_zero]

/-! ### 4. Complete Theorem `\ref{T1}` for Horizontal Foliations -/

/-- **Theorem `\ref{T1}` for `horizCircleFoliation`.** -/
theorem horizCircleFoliation_theorem_T1
    (I : Set ℝ) (a b r : ℝ → ℝ) (hopen : IsOpen I) (hnonempty : I.Nonempty)
    (hconn : IsPreconnected I) (ha : ContDiffOn ℝ ⊤ a I) (hb : ContDiffOn ℝ ⊤ b I)
    (hr : ContDiffOn ℝ ⊤ r I) (hr_pos : ∀ s ∈ I, 0 < r s) {Λ : ℝ}
    (hcamc :
      (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).IsDirichletCAMC Λ) :
    let F := horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos
    (Λ ≠ 0 → ∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround F.surface p₀ (EuclideanSpace.single 2 1)) ∧
    (Λ = 0 →
      ((∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround F.surface p₀ (EuclideanSpace.single 2 1)) ∧
        ∃ c d a₀ b₀ : ℝ, c ≠ 0 ∧ ∀ x ∈ F.surface,
          x 2 = c * Real.log (Real.sqrt ((x 0 - a₀) ^ 2 + (x 1 - b₀) ^ 2)) + d) ∨
      (IsNonrotationalMinimalProfileOn I a b r ∧
        Set.InjOn (horizCircleParam a b r) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ Set.Ico 0 (2 * Real.pi)} ∧
        ∃ p₀ n : ℝ³, ‖n‖ = 1 ∧ n 2 = 0 ∧
          (∀ s ∈ I, inner ℝ (toLp 2 ![a s, b s, s] - p₀) n = 0) ∧
          (∀ x ∈ F.surface, reflectAcrossPlane p₀ n x ∈ F.surface))) := by
  intro F
  refine ⟨fun hΛ ↦ isSurfaceOfRevolutionAround_horizCircleFoliation_of_camc_ne_zero I a b r hopen
      hnonempty hconn ha hb hr hr_pos hcamc hΛ,
    fun hΛ0 ↦ ?_⟩
  subst hΛ0
  by_cases hrot : ∀ s ∈ I, deriv a s = 0 ∧ deriv b s = 0
  · left
    exact ⟨(exists_isSurfaceOfRevolutionAround_horizCircleFoliation_iff_deriv_eq_zero I a b r
        hopen hnonempty hconn ha hb hr hr_pos).mpr hrot,
      horizCircleFoliation_rotational_log_of_camc_zero I a b r hopen hnonempty hconn ha hb hr hr_pos
        hcamc hrot⟩
  · right
    push Not at hrot
    have hnonrot : ∃ s ∈ I, deriv a s ≠ 0 ∨ deriv b s ≠ 0 := by
      rcases hrot with ⟨s, hs, h⟩
      exact if ha0 : deriv a s = 0 then ⟨s, hs, Or.inr (h ha0)⟩ else ⟨s, hs, Or.inl ha0⟩
    have hode := (horizCircleFoliation_nonvert_and_ode_of_camc_zero hcamc).2
    rcases horizCircleParam_nonrotational_first_integral hopen hnonempty hconn (ha.of_le (by simp))
      (hb.of_le (by simp)) (hr.of_le (by simp)) hr_pos hode hnonrot with
      ⟨lam, mu, _, hK2, hfi⟩
    let s₀ := hnonempty.some; have hs₀ : s₀ ∈ I := hnonempty.some_mem
    refine ⟨horizCircleParam_nonrotational_classification hopen hnonempty hconn
        (ha.of_le (by simp)) (hb.of_le (by simp)) (hr.of_le (by simp)) hr_pos hode hnonrot,
      injOn_horizCircleParam hr_pos,
      toLp 2 ![a s₀, b s₀, 0], (Real.sqrt (lam ^ 2 + mu ^ 2))⁻¹ • toLp 2 ![-mu, lam, 0],
      horizCircleFoliation_center_in_vertical_plane_and_symmetric I a b r hopen hnonempty hconn
        ha hb hr hr_pos hK2 (fun s hs ↦ (hfi s hs).1) (fun s hs ↦ (hfi s hs).2.1) hs₀⟩

private lemma deriv_sign_const_on_preconnected {I : Set ℝ} {z : ℝ → ℝ}
    (hconn : IsPreconnected I) (hz_cont : ContinuousOn (deriv z) I)
    (hz_ne : ∀ s ∈ I, deriv z s ≠ 0) :
    (∀ s ∈ I, 0 < deriv z s) ∨ (∀ s ∈ I, deriv z s < 0) := by
  by_contra! h
  rcases h with ⟨⟨s₁, hs₁, hle⟩, ⟨s₂, hs₂, hge⟩⟩
  have hsub : deriv z '' I ⊆ Set.Ioi 0 ∪ Set.Iio 0 := by
    rintro _ ⟨s, hs, rfl⟩; exact (lt_or_gt_of_ne (hz_ne s hs)).symm
  rcases (hconn.image (deriv z) hz_cont) (Set.Ioi 0) (Set.Iio 0) isOpen_Ioi isOpen_Iio hsub
    ⟨deriv z s₂, ⟨s₂, hs₂, rfl⟩, lt_of_le_of_ne hge (hz_ne s₂ hs₂).symm⟩
    ⟨deriv z s₁, ⟨s₁, hs₁, rfl⟩, lt_of_le_of_ne hle (hz_ne s₁ hs₁)⟩ with ⟨_, _, hy₁, hy₂⟩
  exact lt_asymm hy₁ hy₂

private lemma unitNormal_and_camc_congr_of_eventuallyEq {σ₁ σ₂ : ℝ² → ℝ³} {p₀ : ℝ²}
    (hev : σ₁ =ᶠ[𝓝 p₀] σ₂) :
    unitNormal σ₁ p₀ = unitNormal σ₂ p₀ ∧
      dirichletAnisotropicMeanCurvature σ₁ p₀ = dirichletAnisotropicMeanCurvature σ₂ p₀ := by
  have htan : ∀ i, paramTangent σ₁ p₀ i = paramTangent σ₂ p₀ i := fun i ↦ by
    rw [paramTangent_def, paramTangent_def, hev.fderiv_eq]
  have hν : unitNormal σ₁ p₀ = unitNormal σ₂ p₀ := by
    rw [unitNormal_def, unitNormal_def, normalCross_def, normalCross_def, htan 0, htan 1]
  have hsec : ∀ i j, paramSecondDeriv σ₁ p₀ i j = paramSecondDeriv σ₂ p₀ i j := fun i j ↦ by
    have htev : (fun q ↦ paramTangent σ₁ q j) =ᶠ[𝓝 p₀] fun q ↦ paramTangent σ₂ q j := by
      filter_upwards [hev.eventuallyEq_nhds] with q hq
      rw [paramTangent_def, paramTangent_def, hq.fderiv_eq]
    rw [paramSecondDeriv_def, paramSecondDeriv_def, htev.fderiv_eq]
  have hG : firstFundForm σ₁ p₀ = firstFundForm σ₂ p₀ := by
    ext i j; simp [firstFundForm_apply, htan]
  have hII : secondFundFormMat σ₁ p₀ = secondFundFormMat σ₂ p₀ := by
    ext i j; simp [secondFundFormMat_apply, hsec, hν]
  have hH : meanCurvature σ₁ p₀ = meanCurvature σ₂ p₀ := by
    simp [meanCurvature_def, weingartenMatrix_def, hG, hII]
  exact ⟨hν, by simp only [dirichletAnisotropicMeanCurvature_def,
    dirichletAnisotropicMeanCurvatureDir_def, hν, hG, hII, htan, hH]⟩

private lemma smooth_horizontal_reparam_local {F : CyclicFoliation}
    (hhoriz : F.HasHorizontalPlanes) {I : Set ℝ} {g : ℝ → ℝ} (hI_open : IsOpen I)
    (hg_maps : Set.MapsTo g I F.domain) (hg_smooth : ContDiffOn ℝ ⊤ g I)
    (hg_z : ∀ u ∈ I, F.center (g u) 2 = u) (hg_deriv : ∀ u ∈ I, deriv g u ≠ 0)
    {u₀ : ℝ} (hu₀ : u₀ ∈ I) :
    ∃ σ α₀ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ θ₀ : ℝ, ∃ φ : ℝ² → ℝ²,
        φ (toLp 2 ![u₀, θ₀]) = toLp 2 ![g u₀, σ * (θ₀ - α₀)] ∧
        ContDiffAt ℝ 2 φ (toLp 2 ![u₀, θ₀]) ∧
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
          (fderiv ℝ φ (toLp 2 ![u₀, θ₀]))).det ≠ 0 ∧
        (F.param ∘ φ) =ᶠ[𝓝 (toLp 2 ![u₀, θ₀])]
          horizCircleParam (fun u ↦ F.center (g u) 0) (fun u ↦ F.center (g u) 1)
            (fun u ↦ F.radius (g u)) := by
  have hσ_cases : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ s ∈ F.domain, F.planeNormal s = σ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    rcases F.hasHorizontalPlanes_iff.mp hhoriz with hpos | hneg
    · exact ⟨1, Or.inl rfl, fun s hs ↦ by simp [hpos s hs]⟩
    · exact ⟨-1, Or.inr rfl, fun s hs ↦ by simp [hneg s hs]⟩
  rcases hσ_cases with ⟨σ, hσ, hpn⟩
  have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hf1_z : ∀ s ∈ F.domain, F.frame1 s 2 = 0 := fun s hs ↦ by
    have h0 := F.inner_frame1_planeNormal s
    rw [hpn s hs, real_inner_smul_right, EuclideanSpace.inner_single_right] at h0
    simpa only [one_mul, conj_trivial] using (mul_eq_zero.mp h0).resolve_left hσ_ne
  have hf1_sq : ∀ s ∈ F.domain, F.frame1 s 0 ^ 2 + F.frame1 s 1 ^ 2 = 1 := fun s hs ↦ by
    have hsq : ‖F.frame1 s‖ ^ 2 = 1 := by rw [F.norm_frame1 s hs, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hf1_z s hs] at hsq; linarith
  have hf2_eq : ∀ s ∈ F.domain,
      F.frame2 s = toLp 2 ![-σ * F.frame1 s 1, σ * F.frame1 s 0, 0] := fun s hs ↦ by
    have hcr := (cross_orthonormal_ofLp (F.norm_frame1 s hs) (F.norm_frame2 s hs)
      (F.inner_frame1_frame2 s hs)).1
    have h2 : F.frame2 s = toLp 2 (ofLp (F.planeNormal s) ⨯₃ ofLp (F.frame1 s)) := by
      rw [CyclicFoliation.planeNormal_def, ofLp_toLp, hcr, toLp_ofLp]
    rw [h2, hpn s hs]; ext k; fin_cases k <;> simp [cross_apply]
  let c₀ := F.frame1 (g u₀) 0; let sn₀ := F.frame1 (g u₀) 1
  have hc0s0 : c₀ ^ 2 + sn₀ ^ 2 = 1 := hf1_sq (g u₀) (hg_maps hu₀)
  rcases exists_angle_cos_sin hc0s0 with ⟨α₀, hcosα₀, hsinα₀⟩
  let v : ℝ → ℝ := fun u ↦ c₀ * F.frame1 (g u) 0 + sn₀ * F.frame1 (g u) 1
  let w : ℝ → ℝ := fun u ↦ c₀ * F.frame1 (g u) 1 - sn₀ * F.frame1 (g u) 0
  let δ : ℝ → ℝ := fun u ↦ Real.arctan (w u / v u)
  have hfg : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun u ↦ F.frame1 (g u) j) u₀ := fun j ↦
    (((EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn F.smooth_frame1
      ).comp hg_smooth hg_maps).contDiffAt (hI_open.mem_nhds hu₀) |>.of_le (by simp)
  have hv_smooth : ContDiffAt ℝ 2 v u₀ :=
    (contDiffAt_const.mul (hfg 0)).add (contDiffAt_const.mul (hfg 1))
  have hw_smooth : ContDiffAt ℝ 2 w u₀ :=
    (contDiffAt_const.mul (hfg 1)).sub (contDiffAt_const.mul (hfg 0))
  have hv_u0 : v u₀ = 1 := by dsimp only [v, c₀, sn₀]; linear_combination hc0s0
  have hδ_u0 : δ u₀ = 0 := by
    have hw_u0 : w u₀ = 0 := by dsimp only [w, c₀, sn₀]; ring
    simp [δ, hw_u0, hv_u0]
  have hδ_smooth : ContDiffAt ℝ 2 δ u₀ :=
    Real.contDiff_arctan.contDiffAt.comp u₀ (hw_smooth.div hv_smooth (by rw [hv_u0]; norm_num))
  let P₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 0; let P₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj 1
  let φ : ℝ² → ℝ² := fun q ↦ toLp 2 ![g (P₀ q), σ * (P₁ q - α₀ - δ (P₀ q))]
  have hφ_eq : φ = fun q ↦ g (P₀ q) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (σ * (P₁ q - α₀ - δ (P₀ q))) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext q; ext i; fin_cases i <;> simp [φ]
  have hg_at : ContDiffAt ℝ 2 g u₀ := (hg_smooth.contDiffAt (hI_open.mem_nhds hu₀)).of_le (by simp)
  have hv_pos_ev : ∀ᶠ u in 𝓝 u₀, 0 < v u :=
    hv_smooth.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hv_u0]; exact zero_lt_one))
  refine ⟨σ, α₀, hσ, fun θ₀ ↦ ⟨φ, ?_, ?_, ?_, ?_⟩⟩
  · ext i; fin_cases i <;> simp [φ, P₀, P₁, hδ_u0]
  · let p₀ : ℝ² := toLp 2 ![u₀, θ₀]; have hp0 : P₀ p₀ = u₀ := rfl
    rw [hφ_eq]
    have hgP : ContDiffAt ℝ 2 (fun q ↦ g (P₀ q)) p₀ := (hp0 ▸ hg_at).comp p₀ P₀.contDiff.contDiffAt
    have hδP : ContDiffAt ℝ 2 (fun q ↦ δ (P₀ q)) p₀ :=
      (hp0 ▸ hδ_smooth).comp p₀ P₀.contDiff.contDiffAt
    exact (hgP.smul contDiffAt_const).add
      ((contDiffAt_const.mul ((P₁.contDiff.contDiffAt.sub contDiffAt_const).sub hδP)).smul
        contDiffAt_const)
  · let p₀ : ℝ² := toLp 2 ![u₀, θ₀]; have hp0 : P₀ p₀ = u₀ := rfl
    let L : ℝ² →L[ℝ] ℝ² :=
      (deriv g u₀ • P₀).smulRight (EuclideanSpace.single 0 1) +
        (σ • (P₁ - deriv δ u₀ • P₀)).smulRight (EuclideanSpace.single 1 1)
    have hdg : HasFDerivAt (fun q ↦ g (P₀ q)) (deriv g u₀ • P₀) p₀ :=
      ((hp0 ▸ (hg_at.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p₀
        P₀.hasFDerivAt).congr_fderiv (by ext x; simp [hp0, mul_comm])
    have hdδ : HasFDerivAt (fun q ↦ δ (P₀ q)) (deriv δ u₀ • P₀) p₀ :=
      ((hp0 ▸ (hδ_smooth.differentiableAt (by norm_num)).hasDerivAt).hasFDerivAt.comp p₀
        P₀.hasFDerivAt).congr_fderiv (by ext x; simp [hp0, mul_comm])
    have h2 : HasFDerivAt (fun q ↦ σ * (P₁ q - α₀ - δ (P₀ q))) (σ • (P₁ - deriv δ u₀ • P₀)) p₀ :=
      (((P₁.hasFDerivAt.sub (hasFDerivAt_const α₀ p₀)).sub hdδ).const_mul σ).congr_fderiv
        (by ext x; simp)
    have hφ_fd : HasFDerivAt φ L p₀ := by rw [hφ_eq]; exact (hdg.smul_const _).add (h2.smul_const _)
    rw [hφ_fd.fderiv, Matrix.det_fin_two]
    have hM : ∀ i j : Fin 2, LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (L : ℝ² →ₗ[ℝ] ℝ²) i j =
        (L (EuclideanSpace.single j 1)) i := fun i j ↦ by
      simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
    rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0]
    have h00 : L (EuclideanSpace.single 0 1) 0 = deriv g u₀ := by simp [L, P₀, P₁]
    have h01 : L (EuclideanSpace.single 1 1) 0 = 0 := by simp [L, P₀, P₁]
    have h11 : L (EuclideanSpace.single 1 1) 1 = σ := by simp [L, P₀, P₁]
    rw [h00, h01, h11, zero_mul, sub_zero]; exact mul_ne_zero (hg_deriv u₀ hu₀) hσ_ne
  · let p₀ : ℝ² := toLp 2 ![u₀, θ₀]; have hp0 : P₀ p₀ = u₀ := rfl
    filter_upwards [P₀.continuous.continuousAt.eventually (hp0 ▸ hI_open.mem_nhds hu₀),
      P₀.continuous.continuousAt.eventually (hp0 ▸ hv_pos_ev)] with q hqI hqv
    have hq0I : q 0 ∈ I := hqI; have hqv' : 0 < v (q 0) := hqv
    have hu_dom : g (q 0) ∈ F.domain := hg_maps hq0I
    have hvw_sq : v (q 0) ^ 2 + w (q 0) ^ 2 = 1 := by
      dsimp only [v, w]
      linear_combination (F.frame1 (g (q 0)) 0 ^ 2 + F.frame1 (g (q 0)) 1 ^ 2) * hc0s0 +
        hf1_sq (g (q 0)) hu_dom
    have hsqrt : Real.sqrt (1 + (w (q 0) / v (q 0)) ^ 2) = (v (q 0))⁻¹ := by
      rw [show 1 + (w (q 0) / v (q 0)) ^ 2 = (v (q 0))⁻¹ ^ 2 by
          rw [div_pow, inv_pow]; field_simp [hqv'.ne']; linarith [hvw_sq],
        Real.sqrt_sq (inv_nonneg.mpr hqv'.le)]
    have hcosδ : Real.cos (δ (q 0)) = v (q 0) := by rw [Real.cos_arctan, hsqrt, one_div, inv_inv]
    have hsinδ : Real.sin (δ (q 0)) = w (q 0) := by
      rw [Real.sin_arctan, hsqrt, div_inv_eq_mul, div_mul_cancel₀ _ hqv'.ne']
    have hcos_sum : Real.cos (α₀ + δ (q 0)) = F.frame1 (g (q 0)) 0 := by
      rw [Real.cos_add, hcosα₀, hsinα₀, hcosδ, hsinδ]
      dsimp only [v, w]; linear_combination F.frame1 (g (q 0)) 0 * hc0s0
    have hsin_sum : Real.sin (α₀ + δ (q 0)) = F.frame1 (g (q 0)) 1 := by
      rw [Real.sin_add, hcosα₀, hsinα₀, hcosδ, hsinδ]
      dsimp only [v, w]; linear_combination F.frame1 (g (q 0)) 1 * hc0s0
    have hcos_σ : Real.cos (σ * (q 1 - α₀ - δ (q 0))) = Real.cos (q 1 - (α₀ + δ (q 0))) := by
      rcases hσ with rfl | rfl
      · congr 1; ring
      · rw [show -1 * (q 1 - α₀ - δ (q 0)) = -(q 1 - (α₀ + δ (q 0))) by ring, Real.cos_neg]
    have hsin_σ : Real.sin (σ * (q 1 - α₀ - δ (q 0))) = σ * Real.sin (q 1 - (α₀ + δ (q 0))) := by
      rcases hσ with rfl | rfl
      · simp [sub_sub]
      · rw [show -1 * (q 1 - α₀ - δ (q 0)) = -(q 1 - (α₀ + δ (q 0))) by ring, Real.sin_neg]; ring
    have hφ0 : φ q 0 = g (q 0) := rfl; have hφ1 : φ q 1 = σ * (q 1 - α₀ - δ (q 0)) := rfl
    let Hq := horizCircleParam (fun u ↦ F.center (g u) 0) (fun u ↦ F.center (g u) 1)
      (fun u ↦ F.radius (g u)) q
    ext k; fin_cases k
    · change (F.param (φ q)) 0 = Hq 0
      rw [CyclicFoliation.param_apply, show Hq 0 = _ from horizCircleParam_apply_zero _ _ _ _,
        hφ0, hφ1, hcos_σ, hsin_σ, PiLp.add_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hf2_eq (g (q 0)) hu_dom]
      simp only [Matrix.cons_val_zero]; rw [← hcos_sum, ← hsin_sum]
      have hadd := Real.cos_add (q 1 - (α₀ + δ (q 0))) (α₀ + δ (q 0)); rw [sub_add_cancel] at hadd
      rw [hadd]
      linear_combination -F.radius (g (q 0)) * Real.sin (q 1 - (α₀ + δ (q 0))) *
        Real.sin (α₀ + δ (q 0)) * hσ_sq
    · change (F.param (φ q)) 1 = Hq 1
      rw [CyclicFoliation.param_apply, show Hq 1 = _ from horizCircleParam_apply_one _ _ _ _,
        hφ0, hφ1, hcos_σ, hsin_σ, PiLp.add_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply,
        PiLp.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, hf2_eq (g (q 0)) hu_dom]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [← hcos_sum, ← hsin_sum]
      have hadd := Real.sin_add (q 1 - (α₀ + δ (q 0))) (α₀ + δ (q 0)); rw [sub_add_cancel] at hadd
      rw [hadd]
      linear_combination F.radius (g (q 0)) * Real.sin (q 1 - (α₀ + δ (q 0))) *
        Real.cos (α₀ + δ (q 0)) * hσ_sq
    · change (F.param (φ q)) 2 = Hq 2
      rw [CyclicFoliation.param_apply, show Hq 2 = _ from horizCircleParam_apply_two _ _ _ _, hφ0,
        PiLp.add_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, hf1_z (g (q 0)) hu_dom, hf2_eq (g (q 0)) hu_dom]
      simp only [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply,
        Matrix.cons_val_succ, Matrix.cons_val_zero, mul_zero, add_zero]
      exact hg_z (q 0) hq0I

/-- **Global horizontal reparametrization bridge.** Any `F : CyclicFoliation` with
`F.HasHorizontalPlanes` and nonvanishing vertical center velocity `z'(s) ≠ 0` on `F.domain`
reparametrizes globally to a `horizCircleFoliation` with the exact same surface and exact same
`IsDirichletCAMC Λ` property. -/
theorem cyclicFoliation_horizontal_reparam (F : CyclicFoliation) (hhoriz : F.HasHorizontalPlanes)
    (hz : ∀ s ∈ F.domain, deriv (fun t ↦ F.center t 2) s ≠ 0) :
    ∃ (I : Set ℝ) (a b r : ℝ → ℝ) (hopen : IsOpen I) (hnonempty : I.Nonempty)
      (hconn : IsPreconnected I) (ha : ContDiffOn ℝ ⊤ a I) (hb : ContDiffOn ℝ ⊤ b I)
      (hr : ContDiffOn ℝ ⊤ r I) (hr_pos : ∀ s ∈ I, 0 < r s),
      (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).surface = F.surface ∧
      ∀ Λ : ℝ, F.IsDirichletCAMC Λ ↔
        (horizCircleFoliation I a b r hopen hnonempty hconn ha hb hr hr_pos).IsDirichletCAMC Λ := by
  let z : ℝ → ℝ := fun t ↦ F.center t 2
  have hz_smooth : ContDiffOn ℝ ⊤ z F.domain :=
    (EuclideanSpace.proj (2 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn F.smooth_center
  have hz'_cont : ContinuousOn (deriv z) F.domain := fun s hs ↦
    (((hz_smooth.contDiffAt (F.isOpen_domain.mem_nhds hs)).of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)
      ).derivWithin (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  have hz_inj : Set.InjOn z F.domain := by
    rcases deriv_sign_const_on_preconnected F.isPreconnected_domain hz'_cont hz with hpos | hneg
    · exact (strictMonoOn_of_deriv_pos F.isPreconnected_domain.convex hz_smooth.continuousOn
        (fun s hs ↦ hpos s (interior_subset hs))).injOn
    · exact (strictAntiOn_of_deriv_neg F.isPreconnected_domain.convex hz_smooth.continuousOn
        (fun s hs ↦ hneg s (interior_subset hs))).injOn
  let I : Set ℝ := z '' F.domain
  let g : ℝ → ℝ := Function.invFunOn z F.domain
  have hg_maps : Set.MapsTo g I F.domain := fun _ ⟨t, ht, htu⟩ ↦ by
    rw [← htu]; exact Function.invFunOn_mem ⟨t, ht, rfl⟩
  have hg_right : ∀ u ∈ I, z (g u) = u := fun u hu ↦ Function.invFunOn_eq hu
  have hg_left : ∀ s ∈ F.domain, g (z s) = s := fun s hs ↦
    hz_inj (hg_maps ⟨s, hs, rfl⟩) hs (hg_right (z s) ⟨s, hs, rfl⟩)
  have hlocal : ∀ u ∈ I, ∃ U : Set ℝ, IsOpen U ∧ u ∈ U ∧ U ⊆ I ∧ ContDiffAt ℝ ⊤ g u := by
    rintro u ⟨s, hs, rfl⟩
    have hz_at := hz_smooth.contDiffAt (F.isOpen_domain.mem_nhds hs)
    have hzd := hz_at.hasStrictDerivAt (hz_at.differentiableAt (by simp)).hasDerivAt (by simp)
    have hfd := hzd.hasStrictFDerivAt_equiv (hz s hs)
    let e := hfd.toOpenPartialHomeomorph z
    have hsrc : s ∈ e.source := hfd.mem_toOpenPartialHomeomorph_source
    have he_symm_zs : e.symm (z s) = s := e.left_inv hsrc
    let U := e '' (e.source ∩ F.domain)
    have hU_open : IsOpen U := (e.isOpen_image_iff_of_subset_source Set.inter_subset_left).mpr
      (e.open_source.inter F.isOpen_domain)
    have hzsU : z s ∈ U := ⟨s, ⟨hsrc, hs⟩, rfl⟩
    have he_smooth : ContDiffAt ℝ ⊤ e.symm (z s) :=
      e.contDiffAt_symm_deriv (hz s hs) (e.mapsTo hsrc)
        (by rw [he_symm_zs]; exact hzd.hasDerivAt) (by rw [he_symm_zs]; exact hz_at)
    refine ⟨U, hU_open, hzsU, by rintro _ ⟨t, ⟨_, htD⟩, rfl⟩; exact ⟨t, htD, rfl⟩,
      he_smooth.congr_of_eventuallyEq ?_⟩
    filter_upwards [hU_open.mem_nhds hzsU] with v hv
    rcases hv with ⟨t, ⟨htS, htD⟩, rfl⟩; rw [e.left_inv htS]; exact hg_left t htD
  have hI_open : IsOpen I := isOpen_iff_mem_nhds.mpr fun u hu ↦
    let ⟨U, hU, huU, hUI, _⟩ := hlocal u hu; Filter.mem_of_superset (hU.mem_nhds huU) hUI
  have hg_smooth : ContDiffOn ℝ ⊤ g I := fun u hu ↦
    (hlocal u hu).choose_spec.2.2.2.contDiffWithinAt
  have hg_deriv : ∀ u ∈ I, deriv g u ≠ 0 := fun u hu h0 ↦ by
    have hzg_ev : (z ∘ g) =ᶠ[𝓝 u] id := Filter.eventuallyEq_of_mem (hI_open.mem_nhds hu) hg_right
    have hd1 : deriv (z ∘ g) u = 1 := by rw [hzg_ev.deriv_eq, deriv_id]
    rw [deriv_comp u
      ((hz_smooth.contDiffAt (F.isOpen_domain.mem_nhds (hg_maps hu))).differentiableAt (by simp))
      ((hg_smooth.contDiffAt (hI_open.mem_nhds hu)).differentiableAt (by simp)), h0,
        mul_zero] at hd1
    norm_num at hd1
  let a : ℝ → ℝ := fun u ↦ F.center (g u) 0; let b : ℝ → ℝ := fun u ↦ F.center (g u) 1
  let r : ℝ → ℝ := fun u ↦ F.radius (g u)
  have ha : ContDiffOn ℝ ⊤ a I :=
    ((EuclideanSpace.proj (0 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn F.smooth_center).comp
      hg_smooth hg_maps
  have hb : ContDiffOn ℝ ⊤ b I :=
    ((EuclideanSpace.proj (1 : Fin 3) : ℝ³ →L[ℝ] ℝ).contDiff.comp_contDiffOn F.smooth_center).comp
      hg_smooth hg_maps
  have hr : ContDiffOn ℝ ⊤ r I := F.smooth_radius.comp hg_smooth hg_maps
  have hr_pos : ∀ u ∈ I, 0 < r u := fun u hu ↦ F.radius_pos (g u) (hg_maps hu)
  have hhoriz' : ∀ s ∈ F.domain, F.circlePlane s = {x : ℝ³ | x 2 = z s} := fun s hs ↦ by
    rcases (CyclicFoliation.hasHorizontalPlanes_def F).mp hhoriz s hs with ⟨z₀, hz₀⟩
    have hc : F.center s ∈ F.circlePlane s := by rw [CyclicFoliation.mem_circlePlane_iff]
    have hz₀_eq : z s = z₀ := by rwa [hz₀] at hc
    rwa [hz₀_eq]
  refine ⟨I, a, b, r, hI_open, F.nonempty_domain.image z,
    F.isPreconnected_domain.image z hz_smooth.continuousOn, ha, hb, hr, hr_pos, ?_, ?_⟩
  · ext x
    rw [CyclicFoliation.mem_surface_iff, horizCircleFoliation_domain, horizCircleFoliation_param,
      CyclicFoliation.surface_eq_iUnion_circleSlice, Set.mem_iUnion₂]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, θ, rfl⟩
      refine ⟨g u, hg_maps hu, ?_⟩
      rw [F.circleSlice_eq_inter_sphere (hg_maps hu), hhoriz' (g u) (hg_maps hu)]
      have hz_gu : z (g u) = u := hg_right u hu
      refine ⟨by simp [hz_gu], (sq_eq_sq₀ (norm_nonneg _) (hr_pos u hu).le).mp ?_⟩
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [PiLp.sub_apply, horizCircleParam_apply_zero, horizCircleParam_apply_one,
        horizCircleParam_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one, a, b, r,
        add_sub_cancel_left, show F.center (g u) 2 = u from hz_gu, sub_self,
        zero_pow two_ne_zero, add_zero]
      linear_combination F.radius (g u) ^ 2 * Real.cos_sq_add_sin_sq θ
    · rintro ⟨s, hs, hxs⟩
      rw [F.circleSlice_eq_inter_sphere hs, hhoriz' s hs] at hxs
      rcases hxs with ⟨hx2, hx_norm⟩
      have hsq : (x 0 - F.center s 0) ^ 2 + (x 1 - F.center s 1) ^ 2 = F.radius s ^ 2 := by
        have h : ‖x - F.center s‖ ^ 2 = F.radius s ^ 2 := by rw [hx_norm]
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h
        simp only [PiLp.sub_apply, show x 2 = F.center s 2 from hx2, sub_self,
          zero_pow two_ne_zero, add_zero] at h
        exact h
      have hrs_pos := F.radius_pos s hs
      rcases exists_angle_cos_sin (show ((x 0 - F.center s 0) / F.radius s) ^ 2 +
          ((x 1 - F.center s 1) / F.radius s) ^ 2 = 1 by
        rw [div_pow, div_pow]; field_simp [hrs_pos.ne']; exact hsq) with ⟨θ, hcos, hsin⟩
      refine ⟨z s, ⟨s, hs, rfl⟩, θ, ?_⟩
      ext k; fin_cases k
      · change horizCircleParam a b r (toLp 2 ![z s, θ]) 0 = x 0
        simp only [horizCircleParam_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one, a, r,
          hg_left s hs, hcos]; rw [mul_div_cancel₀ _ hrs_pos.ne']; ring
      · change horizCircleParam a b r (toLp 2 ![z s, θ]) 1 = x 1
        simp only [horizCircleParam_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, b, r,
          hg_left s hs, hsin]; rw [mul_div_cancel₀ _ hrs_pos.ne']; ring
      · change horizCircleParam a b r (toLp 2 ![z s, θ]) 2 = x 2
        simpa only [horizCircleParam_apply_two, Matrix.cons_val_zero] using hx2.symm
  · intro Λ
    have htransfer : ∀ u ∈ I, ∃ σ α₀ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ θ : ℝ,
          (unitNormal (horizCircleParam a b r) (toLp 2 ![u, θ]) 2 ≠ 0 ↔
            unitNormal F.param (toLp 2 ![g u, σ * (θ - α₀)]) 2 ≠ 0) ∧
          dirichletAnisotropicMeanCurvature (horizCircleParam a b r) (toLp 2 ![u, θ]) =
            dirichletAnisotropicMeanCurvature F.param (toLp 2 ![g u, σ * (θ - α₀)]) := by
      intro u hu
      rcases smooth_horizontal_reparam_local hhoriz hI_open hg_maps hg_smooth hg_right hg_deriv hu
        with ⟨σ, α₀, hσ, hloc⟩
      refine ⟨σ, α₀, hσ, fun θ ↦ ?_⟩
      rcases hloc θ with ⟨φ, hφ_val, hφ_sm, hdet, hev⟩
      have hF_sm : ContDiffAt ℝ 2 F.param (φ (toLp 2 ![u, θ])) := by
        rw [hφ_val]; exact (F.contDiffAt_param (hg_maps hu) _).of_le (by simp)
      rcases unitNormal_and_camc_congr_of_eventuallyEq hev.symm with ⟨hν_eq, hΛ_eq⟩
      refine ⟨?_, by rw [hΛ_eq, dirichletAnisotropicMeanCurvature_def,
        dirichletAnisotropicMeanCurvature_def,
        dirichletAnisotropicMeanCurvatureDir_comp_reparam hF_sm hφ_sm hdet, hφ_val]⟩
      rw [hν_eq]
      rcases lt_or_gt_of_ne hdet with hneg | hpos
      · rw [unitNormal_comp_of_det_neg (hF_sm.differentiableAt (by norm_num))
          (hφ_sm.differentiableAt (by norm_num)) hneg, hφ_val, PiLp.neg_apply, neg_ne_zero]
      · rw [unitNormal_comp_of_det_pos (hF_sm.differentiableAt (by norm_num))
          (hφ_sm.differentiableAt (by norm_num)) hpos, hφ_val]
    rw [CyclicFoliation.isDirichletCAMC_iff, CyclicFoliation.isDirichletCAMC_iff]
    simp only [horizCircleFoliation_domain, horizCircleFoliation_param]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun u hu ↦ ?_, fun u hu θ hν ↦ ?_⟩
      · rcases htransfer u hu with ⟨σ, α₀, hσ, htr⟩
        have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
        rcases h1 (g u) (hg_maps hu) with ⟨θ₁, hν₁⟩
        refine ⟨σ * θ₁ + α₀, (htr _).1.mpr ?_⟩
        rwa [show σ * (σ * θ₁ + α₀ - α₀) = θ₁ by linear_combination θ₁ * hσ_sq]
      · rcases htransfer u hu with ⟨_, _, _, htr⟩
        rw [(htr θ).2]; exact h2 (g u) (hg_maps hu) _ ((htr θ).1.mp hν)
    · rintro ⟨h1, h2⟩
      refine ⟨fun s hs ↦ ?_, fun s hs θ₁ hν₁ ↦ ?_⟩
      · rcases htransfer (z s) ⟨s, hs, rfl⟩ with ⟨σ, α₀, _, htr⟩
        rcases h1 (z s) ⟨s, hs, rfl⟩ with ⟨θ, hν⟩
        refine ⟨σ * (θ - α₀), ?_⟩
        have h := (htr θ).1.mp hν; rwa [hg_left s hs] at h
      · rcases htransfer (z s) ⟨s, hs, rfl⟩ with ⟨σ, α₀, hσ, htr⟩
        have hσ_sq : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have h := htr (σ * θ₁ + α₀)
        rw [hg_left s hs, show σ * (σ * θ₁ + α₀ - α₀) = θ₁ by linear_combination θ₁ * hσ_sq] at h
        rw [← h.2]; exact h2 (z s) ⟨s, hs, rfl⟩ _ (h.1.mpr hν₁)

/-- **Theorem `\ref{T1}` for general horizontal-plane `CyclicFoliation`s.** -/
theorem cyclicFoliation_horizontal_theorem_T1 (F : CyclicFoliation) (hhoriz : F.HasHorizontalPlanes)
    (hz : ∀ s ∈ F.domain, deriv (fun t ↦ F.center t 2) s ≠ 0) {Λ : ℝ}
    (hcamc : F.IsDirichletCAMC Λ) :
    (Λ ≠ 0 → ∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround F.surface p₀ (EuclideanSpace.single 2 1)) ∧
    (Λ = 0 →
      ((∃ p₀ : ℝ³, IsSurfaceOfRevolutionAround F.surface p₀ (EuclideanSpace.single 2 1)) ∧
        ∃ c d a₀ b₀ : ℝ, c ≠ 0 ∧ ∀ x ∈ F.surface,
          x 2 = c * Real.log (Real.sqrt ((x 0 - a₀) ^ 2 + (x 1 - b₀) ^ 2)) + d) ∨
      ∃ (I : Set ℝ) (a b r : ℝ → ℝ),
        IsOpen I ∧ I.Nonempty ∧ IsPreconnected I ∧ (∀ s ∈ I, 0 < r s) ∧
        F.surface = horizCircleParam a b r '' {p : ℝ² | p 0 ∈ I} ∧
        IsNonrotationalMinimalProfileOn I a b r ∧
        Set.InjOn (horizCircleParam a b r) {p : ℝ² | p 0 ∈ I ∧ p 1 ∈ Set.Ico 0 (2 * Real.pi)} ∧
        ∃ p₀ n : ℝ³, ‖n‖ = 1 ∧ n 2 = 0 ∧
          (∀ s ∈ I, inner ℝ (toLp 2 ![a s, b s, s] - p₀) n = 0) ∧
          (∀ x ∈ F.surface, reflectAcrossPlane p₀ n x ∈ F.surface)) := by
  rcases cyclicFoliation_horizontal_reparam F hhoriz hz with
    ⟨I, a, b, r, hopen, hnonempty, hconn, ha, hb, hr, hr_pos, hsurf, hiff⟩
  have hT1 := horizCircleFoliation_theorem_T1 I a b r hopen hnonempty hconn ha hb hr hr_pos
    ((hiff Λ).mp hcamc)
  refine ⟨fun hΛ ↦ by rw [← hsurf]; exact hT1.1 hΛ, fun hΛ0 ↦ ?_⟩
  rcases hT1.2 hΛ0 with hrot | ⟨hprof, hinj, hsym⟩
  · left; rwa [← hsurf]
  · right
    have hsurf_eq : F.surface = horizCircleParam a b r '' {p : ℝ² | p 0 ∈ I} := by
      rw [← hsurf, CyclicFoliation.surface_def, horizCircleFoliation_param,
        CyclicFoliation.paramDomain_def, horizCircleFoliation_domain]
    exact ⟨I, a, b, r, hopen, hnonempty, hconn, hr_pos, hsurf_eq, hprof, hinj, by rwa [← hsurf]⟩

end

end Papers.arxiv_2605_11646

end
