module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, Gonzalo Ordonez,
   "Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem",
   arXiv:2602.14105 (v1), https://arxiv.org/abs/2602.14105v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_14105.Defs
public import Papers.arxiv_2602_14105.TightBindingScattering

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Probability Conservation and Time-Reversal Symmetry (`arXiv:2602.14105`, Sec. 2.3)

Formalization of Section 2.3 (*Resolving puzzlements about the resonant state*) of Naomichi Hatano
and Gonzalo Ordonez, *Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The
One-Body Problem* (`arXiv:2602.14105v1`).

## Main declarations

* **Question (i) — Hermiticity boundary term**: `boxInner`, `kineticBoxExpectation`,
  `schrodingerBoxExpectation`, `boundaryFluxBracket`,
  `kineticBoxExpectation_eq_boundary_add_normSq`, `schrodingerBoxExpectation_im_eq`,
  `tendsto_schrodingerBoxExpectation_im_zero_of_boundary_tendsto_zero`,
  `siegert_boundaryFluxBracket_eq`, `siegert_boundary_im_eq`, `siegert_boundary_im_ne_zero`,
  `siegert_boundary_norm_tendsto_atTop`, `siegert_boundary_im_abs_tendsto_atTop`,
  `siegert_schrodingerBoxExpectation_im_abs_tendsto_atTop`.
* **Continuity equation and L619 erratum**: `boxProbability`, `momentumFluxTerm`,
  `erratumL619FluxTerm`, `tdse_boxProbability_hasDerivAt_eq_im`, `boundary_im_eq_momentum_flux`,
  `tdse_continuity_equation`, `erratumL619_counterexample`.
* **Question (ii) — Expanding-box probability conservation**: `expandingBoxHalfWidth`,
  `expandingBoxProbability`, `expandingBox_integrand_deriv_eq`,
  `expandingBox_boundary_speed_eq`, `expandingBoxProbability_hasDerivAt_zero`,
  `expandingBoxProbability_const_of_hasDerivAt_zero`, `tripleDelta_boundary_im_balance`,
  `piecewise_eigenfunction_expandingBoxProbability_eq`,
  `piecewise_eigenfunction_expandingBoxProbability_const`,
  `tripleDelta_expandingBoxProbability_const`.
* **Question (iii) — Anti-linear time reversal**: `timeReversal_eigenvector`,
  `timeReversal_eigenvector_clm`, `timeReversalEquiv_eigenvector`,
  `timeReversal_real_eigenvalue_unimodular`, `timeReversal_complex_eigenvalue_independent`,
  `timeReversal_resonant_to_antiresonant`, `totalLatticeTimeReversal`, `seqTimeReversal`,
  `seqTimeReversal_comm_tbDiffOp`, `totalLatticeTimeReversal_comm_tbHamiltonian`,
  `tbHamiltonian_eigenvalue_im_eq_zero`, `tbHamiltonian_timeReversal_eigenvector`,
  `tbHamiltonian_timeReversal_real_eigenvalue`, `tbDiffOp_timeReversal_complex_eigenvalue`,
  `tbDiffOp_timeReversal_complex_eigenvalue_nonvacuous`.

## Source correspondence

* `RMP-Hatano-Ordonez.tex`, Sec. 2.3 (`subsec2-3`, L494--758): Questions `(i)`--`(iii)`,
  `eq160`, `eq180`, `eq190`, `eq200`, `eq210`, `eq240`, `eq250`, continuity equation (L616--621),
  `eq260`, `L(t)` (L633--634), `eq280`, `eq320`, `dP_n/dt = 0`, `eq370`, `eq360`.

## Formalization Notes

* `RMP-Hatano-Ordonez.tex:619` (`arXiv:2602.14105v1`): the continuity equation prints an extra
  factor of `ℏ` on the right-hand side (`-(ℏ/m) Re[Ψ* p̂ Ψ]_{-L}^{+L}` with `p̂ = (ℏ/i) ∂_x`),
  whereas `eq240` and `eq250` yield `-(1/m) Re[Ψ* p̂ Ψ]_{-L}^{+L}`. Witnessed by
  `erratumL619_counterexample` (`m = 1, ℏ = 2, L = 1`) and repaired in `tdse_continuity_equation`.
* `RMP-Hatano-Ordonez.tex:552, 583, 660`: `h` (and `h^2`) appears as a typographical substitute
  for `ℏ` (and `ℏ^2`).
-/

public section

namespace Papers.arxiv_2602_14105

open Complex Filter MeasureTheory Set
open scoped Interval Topology

noncomputable section

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma real_mul_im (r : ℝ) (z : ℂ) : ((r : ℂ) * z).im = r * z.im := by simp

private lemma neg_I_mul_re (z : ℂ) : (-Complex.I * z).re = z.im := by simp

private lemma star_mul_hbar_div_I_re (z w : ℂ) (hbar : ℝ) :
    (star z * ((hbar : ℂ) / Complex.I * w)).re = hbar * (star z * w).im := by
  rw [div_eq_mul_inv, Complex.inv_I]
  simp [Complex.mul_re, Complex.mul_im]
  ring

private lemma norm_sq_add_norm_sq_pos {B C : ℂ} (hBC : B ≠ 0 ∨ C ≠ 0) :
    0 < ‖C‖ ^ 2 + ‖B‖ ^ 2 := by
  rcases hBC with hB | hC
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos (norm_pos_iff.mpr hB) 2)
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hC) 2) (sq_nonneg _)

private lemma norm_sq_cexp_I_mul (K : ℂ) (x : ℝ) :
    ‖Complex.exp (Complex.I * K * (x : ℂ))‖ ^ 2 = Real.exp (-2 * K.im * x) := by
  rw [Complex.norm_exp, ← Real.exp_nat_mul]
  have hre : (Complex.I * K * (x : ℂ)).re = -K.im * x := by simp [Complex.mul_re]
  rw [hre]; congr 1; ring

private lemma siegert_exp_right_norm_sq (K C : ℂ) (x : ℝ) :
    ‖C * Complex.exp (Complex.I * K * (x : ℂ))‖ ^ 2 = ‖C‖ ^ 2 * Real.exp (-2 * K.im * x) := by
  rw [norm_mul, mul_pow, norm_sq_cexp_I_mul]

private lemma siegert_exp_left_norm_sq (K B : ℂ) (x : ℝ) :
    ‖B * Complex.exp (-Complex.I * K * (x : ℂ))‖ ^ 2 = ‖B‖ ^ 2 * Real.exp (2 * K.im * x) := by
  rw [norm_mul, mul_pow, Complex.norm_exp, ← Real.exp_nat_mul]
  have hre : (-Complex.I * K * (x : ℂ)).re = K.im * x := by simp [Complex.mul_re]
  rw [hre]; congr 2; ring

private lemma siegert_outer_bracket_eq (L : ℝ) (K B C : ℂ) :
    star (C * Complex.exp (Complex.I * K * (L : ℂ))) *
        (Complex.I * K * C * Complex.exp (Complex.I * K * (L : ℂ))) -
      star (B * Complex.exp (Complex.I * K * (L : ℂ))) *
        (-Complex.I * K * B * Complex.exp (Complex.I * K * (L : ℂ))) =
      Complex.I * K * ((‖C‖ ^ 2 + ‖B‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-2 * K.im * L) : ℂ) := by
  have hexp :
      star (Complex.exp (Complex.I * K * (L : ℂ))) * Complex.exp (Complex.I * K * (L : ℂ)) =
        (Real.exp (-2 * K.im * L) : ℂ) := by
    rw [star_mul_self_eq_norm_sq, norm_sq_cexp_I_mul]
  have hsub :
      star (C * Complex.exp (Complex.I * K * (L : ℂ))) *
          (Complex.I * K * C * Complex.exp (Complex.I * K * (L : ℂ))) -
        star (B * Complex.exp (Complex.I * K * (L : ℂ))) *
          (-Complex.I * K * B * Complex.exp (Complex.I * K * (L : ℂ))) =
        Complex.I * K * (star C * C + star B * B) *
          (star (Complex.exp (Complex.I * K * (L : ℂ))) *
            Complex.exp (Complex.I * K * (L : ℂ))) := by
    simp only [star_mul]; ring
  rw [hsub, star_mul_self_eq_norm_sq, star_mul_self_eq_norm_sq, hexp]
  push_cast; ring

private lemma siegert_exp_right_hasDerivAt (K C : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ C * Complex.exp (Complex.I * K * (y : ℂ)))
      (Complex.I * K * C * Complex.exp (Complex.I * K * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ Complex.I * K * (y : ℂ)) (Complex.I * K) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * K)
  exact (((Complex.hasDerivAt_exp _).comp x h1).const_mul C).congr_deriv (by ring)

private lemma siegert_exp_left_hasDerivAt (K B : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ B * Complex.exp (-Complex.I * K * (y : ℂ)))
      (-Complex.I * K * B * Complex.exp (-Complex.I * K * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -Complex.I * K * (y : ℂ)) (-Complex.I * K) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-Complex.I * K)
  exact (((Complex.hasDerivAt_exp _).comp x h1).const_mul B).congr_deriv (by ring)

private lemma hasDerivAt_normSq_real {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (star (f t) * f').re) t := by
  have hfun : (fun s ↦ ‖f s‖ ^ 2) = fun s ↦ Complex.reCLM (star (f s) * f s) := by
    ext s; change ‖f s‖ ^ 2 = (star (f s) * f s).re
    rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
  rw [hfun]
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf.star.mul hf)).congr_deriv ?_
  change (star f' * f t + star (f t) * f').re = 2 * (star (f t) * f').re
  simp [Complex.mul_re]; ring

private lemma intervalIntegrable_ofReal {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x ↦ (f x : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hf.1, Complex.ofRealCLM.integrable_comp hf.2⟩

private lemma intervalIntegrable_H_integrand {m hbar L : ℝ} {V : ℝ → ℝ}
    (hV : IntervalIntegrable V volume (-L) L) {ψ ψ'' : ℝ → ℂ}
    (hψ : ContinuousOn ψ [[-L, L]]) (hψ'' : ContinuousOn ψ'' [[-L, L]]) :
    IntervalIntegrable (fun x ↦ star (ψ x) * (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * ψ'' x +
      (V x : ℂ) * ψ x)) volume (-L) L := by
  have h1 : IntervalIntegrable (fun x ↦ -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) *
      (star (ψ x) * ψ'' x)) volume (-L) L :=
    ((continuous_star.comp_continuousOn hψ).mul hψ'').intervalIntegrable.const_mul _
  have h2 : IntervalIntegrable (fun x ↦ (V x : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) volume (-L) L :=
    (intervalIntegrable_ofReal hV).mul_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn ((hψ.norm).pow 2))
  refine (h1.add h2).congr fun x _ ↦ ?_
  rw [mul_add, ← star_mul_self_eq_norm_sq (ψ x)]; ring

private lemma intervalIntegral_normSq_hasDerivAt {M t r' s' : ℝ} {r s : ℝ → ℝ}
    {Ψ Ψ_t : ℝ → ℝ → ℂ} {u : Set ℝ} (hu : u ∈ 𝓝 t)
    (hΨ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Icc (-M) M ×ˢ u))
    (hΨt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ_t p.1 p.2) (Icc (-M) M ×ˢ u))
    (hΨ_deriv_t : ∀ x ∈ Icc (-M) M, ∀ σ ∈ u, HasDerivAt (fun τ ↦ Ψ x τ) (Ψ_t x σ) σ)
    (hr_mem : ∀ᶠ τ in 𝓝 t, r τ ∈ Icc (-M) M) (hs_mem : ∀ᶠ τ in 𝓝 t, s τ ∈ Icc (-M) M)
    (hr : HasDerivAt r r' t) (hs : HasDerivAt s s' t) :
    HasDerivAt (fun τ ↦ ∫ x in (r τ)..(s τ), ‖Ψ x τ‖ ^ 2)
      (‖Ψ (s t) t‖ ^ 2 * s' - ‖Ψ (r t) t‖ ^ 2 * r' +
        ∫ x in (r t)..(s t), 2 * (star (Ψ x t) * Ψ_t x t).re) t := by
  obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.mp hu
  have hσu : ∀ {σ}, σ ∈ Icc (t - δ' / 2) (t + δ' / 2) → σ ∈ u := fun hσ ↦
    hsub (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hσ.1, hσ.2])
  have hI_sub : Icc (-M) M ×ˢ Icc (t - δ' / 2) (t + δ' / 2) ⊆ Icc (-M) M ×ˢ u :=
    Set.prod_mono Subset.rfl fun _ hσ ↦ hσu hσ
  have hF_cont : ContinuousOn (Function.uncurry fun x σ ↦ ‖Ψ x σ‖ ^ 2)
      (Icc (-M) M ×ˢ Icc (t - δ' / 2) (t + δ' / 2)) :=
    (ContinuousOn.norm (hΨ_cont.mono hI_sub)).pow 2
  have hFt_cont : ContinuousOn (Function.uncurry fun x σ ↦ 2 * (star (Ψ x σ) * Ψ_t x σ).re)
      (Icc (-M) M ×ˢ Icc (t - δ' / 2) (t + δ' / 2)) :=
    continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      ((continuous_star.comp_continuousOn (hΨ_cont.mono hI_sub)).mul (hΨt_cont.mono hI_sub)))
  exact intervalIntegral.hasDerivAt_integral_of_continuousOn (half_pos hδ') hF_cont hFt_cont
    (fun x hx σ hσ ↦ hasDerivAt_normSq_real (hΨ_deriv_t x hx σ (hσu hσ)))
    hr_mem hs_mem hr hs

private lemma intervalIntegral_eq_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : Set.EqOn f g (Ioo a b)) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hfg

private lemma intervalIntegrable_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hfg : Set.EqOn f g (Ioo a b)) :
    IntervalIntegrable g volume a b := by
  have h0 : IntervalIntegrable f volume a b := (hf.mono (by rw [uIcc_of_le hab])).intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab] at h0 ⊢
  exact h0.congr_fun hfg measurableSet_Ioo

private lemma intervalIntegral_exp_mul {r a b : ℝ} (hr : r ≠ 0) :
    (∫ x in a..b, Real.exp (r * x)) = (Real.exp (r * b) - Real.exp (r * a)) / r := by
  have hd : ∀ x ∈ [[a, b]], HasDerivAt (fun y ↦ Real.exp (r * y) / r) (Real.exp (r * x)) x :=
    fun x _ ↦ (((Real.hasDerivAt_exp (r * x)).comp x
      ((hasDerivAt_id x).const_mul r)).div_const r).congr_deriv (by field_simp [hr])
  have hc : ContinuousOn (fun x ↦ Real.exp (r * x)) [[a, b]] :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; ring

/-! ### Question (i): Hermiticity Boundary Term (`eq180`--`eq210`) -/

/-- Truncated inner product `⟨φ|ψ⟩_L = ∫_{-L}^L φ(x)* ψ(x) dx` on `[-L, L]`. -/
def boxInner (L : ℝ) (φ ψ : ℝ → ℂ) : ℂ :=
  ∫ x in (-L)..L, star (φ x) * ψ x

/-- Kinetic expectation value on `[-L, L]` (`eq190`). -/
def kineticBoxExpectation (m hbar L : ℝ) (ψ ψ'' : ℝ → ℂ) : ℂ :=
  -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * ∫ x in (-L)..L, star (ψ x) * ψ'' x

/-- Expectation value `⟨ψ|H|ψ⟩_L` of `H = -(ℏ^2/(2m)) d^2/dx^2 + V(x)` on `[-L, L]` (`eq180`). -/
def schrodingerBoxExpectation (m hbar L : ℝ) (V : ℝ → ℝ) (ψ ψ'' : ℝ → ℂ) : ℂ :=
  ∫ x in (-L)..L,
    star (ψ x) * (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * ψ'' x + (V x : ℂ) * ψ x)

/-- Boundary flux difference `[ψ* ψ']_a^b = ψ(b)* ψ'(b) - ψ(a)* ψ'(a)`. -/
def boundaryFluxBracket (ψ ψ' : ℝ → ℂ) (a b : ℝ) : ℂ :=
  star (ψ b) * ψ' b - star (ψ a) * ψ' a

theorem boxInner_def (L : ℝ) (φ ψ : ℝ → ℂ) :
    boxInner L φ ψ = ∫ x in (-L)..L, star (φ x) * ψ x := by rfl

theorem kineticBoxExpectation_def (m hbar L : ℝ) (ψ ψ'' : ℝ → ℂ) :
    kineticBoxExpectation m hbar L ψ ψ'' =
      -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * ∫ x in (-L)..L, star (ψ x) * ψ'' x := by rfl

theorem schrodingerBoxExpectation_def (m hbar L : ℝ) (V : ℝ → ℝ) (ψ ψ'' : ℝ → ℂ) :
    schrodingerBoxExpectation m hbar L V ψ ψ'' =
      ∫ x in (-L)..L,
        star (ψ x) * (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * ψ'' x + (V x : ℂ) * ψ x) := by rfl

theorem boundaryFluxBracket_def (ψ ψ' : ℝ → ℂ) (a b : ℝ) :
    boundaryFluxBracket ψ ψ' a b = star (ψ b) * ψ' b - star (ψ a) * ψ' a := by rfl

@[simp, grind =]
theorem boundaryFluxBracket_apply (ψ ψ' : ℝ → ℂ) (a b : ℝ) :
    boundaryFluxBracket ψ ψ' a b = star (ψ b) * ψ' b - star (ψ a) * ψ' a := by rfl

/-- Integration by parts on `[-L, L]` transforming `eq190` into the boundary term plus real
kinetic energy integral (`eq200`). -/
theorem kineticBoxExpectation_eq_boundary_add_normSq {m hbar L : ℝ} {ψ ψ' ψ'' : ℝ → ℂ}
    (hψ : ∀ x ∈ [[-L, L]], HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ [[-L, L]], HasDerivAt ψ' (ψ'' x) x) (hψ'' : ContinuousOn ψ'' [[-L, L]]) :
    kineticBoxExpectation m hbar L ψ ψ'' =
      -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * boundaryFluxBracket ψ ψ' (-L) L +
        ((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * ∫ x in (-L)..L, ((‖ψ' x‖ ^ 2 : ℝ) : ℂ) := by
  have hcont_ψ' : ContinuousOn ψ' [[-L, L]] :=
    fun x hx ↦ (hψ' x hx).continuousAt.continuousWithinAt
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x hx ↦ (hψ x hx).star) hψ'
    (continuous_star.comp_continuousOn hcont_ψ').intervalIntegrable hψ''.intervalIntegrable
  have hnorm : (∫ x in (-L)..L, star (ψ' x) * ψ' x) = ∫ x in (-L)..L, ((‖ψ' x‖ ^ 2 : ℝ) : ℂ) :=
    intervalIntegral.integral_congr fun x _ ↦ star_mul_self_eq_norm_sq (ψ' x)
  rw [kineticBoxExpectation_def, hibp, hnorm, boundaryFluxBracket_apply]; ring

/-- Imaginary part of `⟨ψ|H|ψ⟩_L` for a real potential `V` equals the imaginary part of the
kinetic boundary term (`eq210`). -/
theorem schrodingerBoxExpectation_im_eq {m hbar L : ℝ}
    {V : ℝ → ℝ} (hV : IntervalIntegrable V volume (-L) L) {ψ ψ' ψ'' : ℝ → ℂ}
    (hψ : ∀ x ∈ [[-L, L]], HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ [[-L, L]], HasDerivAt ψ' (ψ'' x) x) (hψ'' : ContinuousOn ψ'' [[-L, L]]) :
    (schrodingerBoxExpectation m hbar L V ψ ψ'').im =
      (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * boundaryFluxBracket ψ ψ' (-L) L).im := by
  have hcont_ψ : ContinuousOn ψ [[-L, L]] := fun x hx ↦ (hψ x hx).continuousAt.continuousWithinAt
  have hint_kin : IntervalIntegrable
      (fun x ↦ -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * (star (ψ x) * ψ'' x)) volume (-L) L :=
    ((continuous_star.comp_continuousOn hcont_ψ).mul hψ'').intervalIntegrable.const_mul _
  have hint_pot : IntervalIntegrable (fun x ↦ (V x : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) volume (-L) L :=
    (intervalIntegrable_ofReal hV).mul_continuousOn
      (Complex.continuous_ofReal.comp_continuousOn ((hcont_ψ.norm).pow 2))
  have hsplit : schrodingerBoxExpectation m hbar L V ψ ψ'' =
      kineticBoxExpectation m hbar L ψ ψ'' +
        ((∫ x in (-L)..L, V x * ‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [schrodingerBoxExpectation_def, kineticBoxExpectation_def,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal,
      show (fun x ↦ star (ψ x) * (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * ψ'' x + (V x : ℂ) * ψ x)) =
          fun x ↦ -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * (star (ψ x) * ψ'' x) +
            (V x : ℂ) * ((‖ψ x‖ ^ 2 : ℝ) : ℂ) from by
        ext x; rw [mul_add, ← star_mul_self_eq_norm_sq (ψ x)]; ring,
      intervalIntegral.integral_add hint_kin hint_pot]
    congr 1; exact intervalIntegral.integral_congr fun x _ ↦ by push_cast; rfl
  have hkin_real :
      (((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * ∫ x in (-L)..L, ((‖ψ' x‖ ^ 2 : ℝ) : ℂ)).im = 0 := by
    rw [intervalIntegral.integral_ofReal]; norm_cast
  rw [hsplit, kineticBoxExpectation_eq_boundary_add_normSq hψ hψ' hψ'']
  simp only [Complex.add_im, Complex.ofReal_im, add_zero, hkin_real]

/-- If the boundary flux term vanishes as `L → ∞`, then `Im ⟨ψ|H|ψ⟩_L → 0`, recovering
Hermiticity in the `L → ∞` limit (`subsec2-3`, L561--566). -/
theorem tendsto_schrodingerBoxExpectation_im_zero_of_boundary_tendsto_zero {m hbar : ℝ}
    {V : ℝ → ℝ} {ψ ψ' ψ'' : ℝ → ℂ} (hψ : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x) (hψ'' : Continuous ψ'')
    (hV : ∀ L > 0, IntervalIntegrable V volume (-L) L)
    (hbdd : Tendsto (fun L ↦ boundaryFluxBracket ψ ψ' (-L) L) atTop (𝓝 0)) :
    Tendsto (fun L ↦ (schrodingerBoxExpectation m hbar L V ψ ψ'').im) atTop (𝓝 0) := by
  have hmul : Tendsto (fun L ↦
      (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * boundaryFluxBracket ψ ψ' (-L) L).im)
      atTop (𝓝 0) := by
    have h0 : (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * (0 : ℂ)).im = 0 := by simp
    rw [← h0]
    exact Complex.continuous_im.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))))).mul hbdd)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  exact (schrodingerBoxExpectation_im_eq (hV L hL) (fun x _ ↦ hψ x) (fun x _ ↦ hψ' x)
    hψ''.continuousOn).symm

/-- Exact boundary bracket `[ψ* ψ']_{-L}^{+L}` for an outgoing Siegert wave function (`eq160`):
`ψ(x) = C e^{i K x}` for `x > ℓ` and `B e^{-i K x}` for `x < -ℓ`. -/
theorem siegert_boundaryFluxBracket_eq {ℓ L : ℝ} (hL : ℓ < L) {K B C : ℂ}
    {ψ ψ' : ℝ → ℂ} (hright : ∀ x > ℓ, ψ x = C * Complex.exp (Complex.I * K * (x : ℂ)))
    (hleft : ∀ x < -ℓ, ψ x = B * Complex.exp (-Complex.I * K * (x : ℂ)))
    (hderivR : HasDerivAt ψ (ψ' L) L) (hderivL : HasDerivAt ψ (ψ' (-L)) (-L)) :
    boundaryFluxBracket ψ ψ' (-L) L =
      Complex.I * K * ((‖C‖ ^ 2 + ‖B‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-2 * K.im * L) : ℂ) := by
  have hnegL : -L < -ℓ := neg_lt_neg hL
  have hψ'R : ψ' L = Complex.I * K * C * Complex.exp (Complex.I * K * (L : ℂ)) :=
    hderivR.unique ((siegert_exp_right_hasDerivAt K C L).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hL) fun x hx ↦ hright x hx))
  have hψ'L : ψ' (-L) = -Complex.I * K * B * Complex.exp (Complex.I * K * (L : ℂ)) := by
    have hd := hderivL.unique ((siegert_exp_left_hasDerivAt K B (-L)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hnegL) fun x hx ↦ hleft x hx))
    simpa [Complex.ofReal_neg] using hd
  have hψL : ψ (-L) = B * Complex.exp (Complex.I * K * (L : ℂ)) := by
    simpa [Complex.ofReal_neg] using hleft (-L) hnegL
  rw [boundaryFluxBracket_apply, hright L hL, hψL, hψ'R, hψ'L, siegert_outer_bracket_eq]

/-- Exact imaginary part of the scaled Siegert boundary term `-((ℏ^2 / (2m)) [ψ* ψ']_{-L}^{+L})`.
-/
theorem siegert_boundary_im_eq {m hbar ℓ L : ℝ} (hL : ℓ < L) {K B C : ℂ} {ψ ψ' : ℝ → ℂ}
    (hright : ∀ x > ℓ, ψ x = C * Complex.exp (Complex.I * K * (x : ℂ)))
    (hleft : ∀ x < -ℓ, ψ x = B * Complex.exp (-Complex.I * K * (x : ℂ)))
    (hderivR : HasDerivAt ψ (ψ' L) L) (hderivL : HasDerivAt ψ (ψ' (-L)) (-L)) :
    (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * boundaryFluxBracket ψ ψ' (-L) L).im =
      -(hbar ^ 2 / (2 * m)) * K.re * (‖C‖ ^ 2 + ‖B‖ ^ 2) * Real.exp (-2 * K.im * L) := by
  rw [siegert_boundaryFluxBracket_eq hL hright hleft hderivR hderivL,
    show -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) *
        (Complex.I * K * ((‖C‖ ^ 2 + ‖B‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-2 * K.im * L) : ℂ)) =
        ((-(hbar ^ 2 / (2 * m)) * (‖C‖ ^ 2 + ‖B‖ ^ 2) * Real.exp (-2 * K.im * L) : ℝ) : ℂ) *
          (Complex.I * K) by push_cast; ring, real_mul_im]
  simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add]; ring

/-- For an outgoing Siegert wave (`B ≠ 0 ∨ C ≠ 0`) with `K.re ≠ 0`, the imaginary part of the
boundary term is nonzero for every `L > ℓ`. -/
theorem siegert_boundary_im_ne_zero {m hbar ℓ L : ℝ} (hm : 0 < m) (hℏ : 0 < hbar) (hL : ℓ < L)
    {K B C : ℂ} (hKre : K.re ≠ 0) (hBC : B ≠ 0 ∨ C ≠ 0) {ψ ψ' : ℝ → ℂ}
    (hright : ∀ x > ℓ, ψ x = C * Complex.exp (Complex.I * K * (x : ℂ)))
    (hleft : ∀ x < -ℓ, ψ x = B * Complex.exp (-Complex.I * K * (x : ℂ)))
    (hderivR : HasDerivAt ψ (ψ' L) L) (hderivL : HasDerivAt ψ (ψ' (-L)) (-L)) :
    (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * boundaryFluxBracket ψ ψ' (-L) L).im ≠ 0 := by
  rw [siegert_boundary_im_eq hL hright hleft hderivR hderivL]
  have hpref : -(hbar ^ 2 / (2 * m)) ≠ 0 :=
    neg_ne_zero.mpr (div_pos (sq_pos_of_pos hℏ) (by positivity)).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hpref hKre) (norm_sq_add_norm_sq_pos hBC).ne')
    (Real.exp_ne_zero _)

/-- When `K.im < 0`, `K.re ≠ 0`, and `B ≠ 0 ∨ C ≠ 0`, the norm of the Siegert boundary term
diverges exponentially as `L → ∞` (`subsec2-3`, L568--571). -/
theorem siegert_boundary_norm_tendsto_atTop {m hbar ℓ : ℝ} (hm : 0 < m) (hℏ : 0 < hbar)
    {K B C : ℂ} (hKim : K.im < 0) (hKre : K.re ≠ 0) (hBC : B ≠ 0 ∨ C ≠ 0) {ψ ψ' : ℝ → ℂ}
    (hright : ∀ x > ℓ, ψ x = C * Complex.exp (Complex.I * K * (x : ℂ)))
    (hleft : ∀ x < -ℓ, ψ x = B * Complex.exp (-Complex.I * K * (x : ℂ)))
    (hderiv : ∀ x, ℓ < |x| → HasDerivAt ψ (ψ' x) x) :
    Tendsto (fun L ↦ ‖-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * boundaryFluxBracket ψ ψ' (-L) L‖)
      atTop atTop := by
  have hamp := norm_sq_add_norm_sq_pos hBC
  have hK : K ≠ 0 := fun h ↦ hKre (by simp [h])
  have hc_pos : 0 < (hbar ^ 2 / (2 * m)) * ‖K‖ * (‖C‖ ^ 2 + ‖B‖ ^ 2) :=
    mul_pos (mul_pos (div_pos (sq_pos_of_pos hℏ) (by positivity)) (norm_pos_iff.mpr hK)) hamp
  have hexp : Tendsto (fun L : ℝ ↦ Real.exp (-2 * K.im * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
  refine (hexp.const_mul_atTop hc_pos).congr' ?_
  filter_upwards [eventually_gt_atTop (max ℓ 0)] with L hL
  have hLℓ : ℓ < L := (le_max_left ℓ 0).trans_lt hL
  have hL0 : 0 < L := (le_max_right ℓ 0).trans_lt hL
  rw [siegert_boundaryFluxBracket_eq hLℓ hright hleft
    (hderiv L (by rwa [abs_of_pos hL0])) (hderiv (-L) (by rwa [abs_neg, abs_of_pos hL0]))]
  simp only [norm_mul, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, one_mul, Complex.norm_ofNat, abs_of_pos hℏ, abs_of_pos hm, abs_of_pos hamp,
    abs_of_pos (Real.exp_pos _)]
  ring

/-- Absolute imaginary part of the Siegert boundary term diverges exponentially as `L → ∞` when
`K.im < 0`, `K.re ≠ 0`, and `B ≠ 0 ∨ C ≠ 0`. -/
theorem siegert_boundary_im_abs_tendsto_atTop {m hbar ℓ : ℝ} (hm : 0 < m) (hℏ : 0 < hbar)
    {K B C : ℂ} (hKim : K.im < 0) (hKre : K.re ≠ 0) (hBC : B ≠ 0 ∨ C ≠ 0) {ψ ψ' : ℝ → ℂ}
    (hright : ∀ x > ℓ, ψ x = C * Complex.exp (Complex.I * K * (x : ℂ)))
    (hleft : ∀ x < -ℓ, ψ x = B * Complex.exp (-Complex.I * K * (x : ℂ)))
    (hderiv : ∀ x, ℓ < |x| → HasDerivAt ψ (ψ' x) x) :
    Tendsto (fun L ↦ |(-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * boundaryFluxBracket ψ ψ' (-L) L).im|)
      atTop atTop := by
  have hamp := norm_sq_add_norm_sq_pos hBC
  have hc_pos : 0 < (hbar ^ 2 / (2 * m)) * |K.re| * (‖C‖ ^ 2 + ‖B‖ ^ 2) :=
    mul_pos (mul_pos (div_pos (sq_pos_of_pos hℏ) (by positivity)) (abs_pos.mpr hKre)) hamp
  have hexp : Tendsto (fun L : ℝ ↦ Real.exp (-2 * K.im * L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
  refine (hexp.const_mul_atTop hc_pos).congr' ?_
  filter_upwards [eventually_gt_atTop (max ℓ 0)] with L hL
  have hLℓ : ℓ < L := (le_max_left ℓ 0).trans_lt hL
  have hL0 : 0 < L := (le_max_right ℓ 0).trans_lt hL
  rw [siegert_boundary_im_eq hLℓ hright hleft
    (hderiv L (by rwa [abs_of_pos hL0])) (hderiv (-L) (by rwa [abs_neg, abs_of_pos hL0]))]
  simp only [abs_mul, abs_neg, abs_div, abs_pow, abs_of_pos hℏ, abs_of_pos hm,
    abs_of_pos hamp, abs_of_pos (Real.exp_pos _), Nat.abs_ofNat]

/-- For a globally `C^2` wave function with outgoing Siegert asymptotics (`K.im < 0`, `K.re ≠ 0`,
`B ≠ 0 ∨ C ≠ 0`), `|Im ⟨ψ|H|ψ⟩_L| → ∞` exponentially as `L → ∞`. -/
theorem siegert_schrodingerBoxExpectation_im_abs_tendsto_atTop {m hbar ℓ : ℝ} (hm : 0 < m)
    (hℏ : 0 < hbar) {K B C : ℂ} (hKim : K.im < 0) (hKre : K.re ≠ 0) (hBC : B ≠ 0 ∨ C ≠ 0)
    {V : ℝ → ℝ} (hV : ∀ L > 0, IntervalIntegrable V volume (-L) L) {ψ ψ' ψ'' : ℝ → ℂ}
    (hψ : ∀ x, HasDerivAt ψ (ψ' x) x) (hψ' : ∀ x, HasDerivAt ψ' (ψ'' x) x)
    (hψ'' : Continuous ψ'')
    (hright : ∀ x > ℓ, ψ x = C * Complex.exp (Complex.I * K * (x : ℂ)))
    (hleft : ∀ x < -ℓ, ψ x = B * Complex.exp (-Complex.I * K * (x : ℂ))) :
    Tendsto (fun L ↦ |(schrodingerBoxExpectation m hbar L V ψ ψ'').im|) atTop atTop := by
  refine (siegert_boundary_im_abs_tendsto_atTop hm hℏ hKim hKre hBC hright hleft
    (fun x _ ↦ hψ x)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [schrodingerBoxExpectation_im_eq (hV L hL) (fun x _ ↦ hψ x) (fun x _ ↦ hψ' x)
    hψ''.continuousOn]

/-! ### Continuity Equation and L619 Erratum (`eq240`, `eq250`, L616--621) -/

/-- Box probability `⟨Ψ|Ψ⟩_L(t) = ∫_{-L}^L |Ψ(x, t)|^2 dx` on `[-L, L]`. -/
def boxProbability (L : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x in (-L)..L, ‖Ψ x t‖ ^ 2

/-- Repaired probability-flux RHS `-(1 / m) Re[Ψ* p̂ Ψ]_{-L}^{+L}` with `p̂ = (ℏ / i) ∂_x`
(fixing the factor-of-`ℏ` typographical error at `RMP-Hatano-Ordonez.tex:619`). -/
def momentumFluxTerm (m hbar L : ℝ) (Ψ Ψ_x : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  -(1 / m) *
    ((star (Ψ L t) * ((hbar : ℂ) / Complex.I * Ψ_x L t)).re -
      (star (Ψ (-L) t) * ((hbar : ℂ) / Complex.I * Ψ_x (-L) t)).re)

/-- Literal RHS printed at `RMP-Hatano-Ordonez.tex:619`: `-(ℏ / m) Re[Ψ* p̂ Ψ]_{-L}^{+L}`. -/
def erratumL619FluxTerm (m hbar L : ℝ) (Ψ Ψ_x : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  -(hbar / m) *
    ((star (Ψ L t) * ((hbar : ℂ) / Complex.I * Ψ_x L t)).re -
      (star (Ψ (-L) t) * ((hbar : ℂ) / Complex.I * Ψ_x (-L) t)).re)

theorem boxProbability_def (L : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    boxProbability L Ψ t = ∫ x in (-L)..L, ‖Ψ x t‖ ^ 2 := by rfl

theorem momentumFluxTerm_def (m hbar L : ℝ) (Ψ Ψ_x : ℝ → ℝ → ℂ) (t : ℝ) :
    momentumFluxTerm m hbar L Ψ Ψ_x t =
      -(1 / m) *
        ((star (Ψ L t) * ((hbar : ℂ) / Complex.I * Ψ_x L t)).re -
          (star (Ψ (-L) t) * ((hbar : ℂ) / Complex.I * Ψ_x (-L) t)).re) := by rfl

theorem erratumL619FluxTerm_def (m hbar L : ℝ) (Ψ Ψ_x : ℝ → ℝ → ℂ) (t : ℝ) :
    erratumL619FluxTerm m hbar L Ψ Ψ_x t =
      -(hbar / m) *
        ((star (Ψ L t) * ((hbar : ℂ) / Complex.I * Ψ_x L t)).re -
          (star (Ψ (-L) t) * ((hbar : ℂ) / Complex.I * Ψ_x (-L) t)).re) := by rfl

theorem boxInner_self_re_eq_boxProbability (L : ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    (boxInner L (fun x ↦ Ψ x t) (fun x ↦ Ψ x t)).re = boxProbability L Ψ t := by
  have heq : (fun x ↦ star (Ψ x t) * Ψ x t) = fun x ↦ ((‖Ψ x t‖ ^ 2 : ℝ) : ℂ) := by
    ext x; exact star_mul_self_eq_norm_sq (Ψ x t)
  rw [boxInner_def, heq, intervalIntegral.integral_ofReal, Complex.ofReal_re, boxProbability_def]

theorem momentumFluxTerm_eq_im (m hbar L : ℝ) (Ψ Ψ_x : ℝ → ℝ → ℂ) (t : ℝ) :
    momentumFluxTerm m hbar L Ψ Ψ_x t =
      -(hbar / m) * (boundaryFluxBracket (fun x ↦ Ψ x t) (fun x ↦ Ψ_x x t) (-L) L).im := by
  rw [momentumFluxTerm_def, boundaryFluxBracket_apply,
    star_mul_hbar_div_I_re, star_mul_hbar_div_I_re, Complex.sub_im]; ring

theorem erratumL619FluxTerm_eq_hbar_mul (m hbar L : ℝ) (Ψ Ψ_x : ℝ → ℝ → ℂ) (t : ℝ) :
    erratumL619FluxTerm m hbar L Ψ Ψ_x t = hbar * momentumFluxTerm m hbar L Ψ Ψ_x t := by
  rw [erratumL619FluxTerm_def, momentumFluxTerm_def]; ring

private lemma tdse_integrand_re_eq_im {m hbar : ℝ} (hℏ : 0 < hbar) {V : ℝ} {ψ ψ_t ψ_xx : ℂ}
    (htdse : Complex.I * (hbar : ℂ) * ψ_t =
      -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * ψ_xx + (V : ℂ) * ψ) :
    2 * (star ψ * ψ_t).re =
      (2 / hbar) * (star ψ * (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * ψ_xx + (V : ℂ) * ψ)).im := by
  set rhs := -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * ψ_xx + (V : ℂ) * ψ
  have hnz : Complex.I * (hbar : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hℏ.ne')
  have hψt : ψ_t = -Complex.I / (hbar : ℂ) * rhs := by
    calc ψ_t = (Complex.I * (hbar : ℂ))⁻¹ * (Complex.I * (hbar : ℂ) * ψ_t) := by
          rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
      _ = (Complex.I * (hbar : ℂ))⁻¹ * rhs := by rw [htdse]
      _ = -Complex.I / (hbar : ℂ) * rhs := by rw [mul_inv, Complex.inv_I]; ring
  rw [hψt, show star ψ * (-Complex.I / (hbar : ℂ) * rhs) =
      ((1 / hbar : ℝ) : ℂ) * (-Complex.I * (star ψ * rhs)) by push_cast; ring,
    Complex.re_ofReal_mul, neg_I_mul_re]; ring

/-- Time-dependent Schrödinger equation probability identity (`eq240`):
`d/dt ⟨Ψ|Ψ⟩_L = (2 / ℏ) Im ⟨Ψ|H|Ψ⟩_L`, equivalently `i ℏ d/dt ⟨Ψ|Ψ⟩_L = 2 i Im ⟨Ψ|H|Ψ⟩_L`. -/
theorem tdse_boxProbability_hasDerivAt_eq_im {m hbar L t : ℝ} (hL : 0 < L) (hℏ : 0 < hbar)
    {V : ℝ → ℝ} (hV : IntervalIntegrable V volume (-L) L)
    {Ψ Ψ_t Ψ_xx : ℝ → ℝ → ℂ} {u : Set ℝ} (hu : u ∈ 𝓝 t)
    (hΨ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Icc (-L) L ×ˢ u))
    (hΨt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ_t p.1 p.2) (Icc (-L) L ×ˢ u))
    (hΨ_deriv_t : ∀ x ∈ Icc (-L) L, ∀ s ∈ u, HasDerivAt (fun r ↦ Ψ x r) (Ψ_t x s) s)
    (hΨ_xx_cont : ContinuousOn (fun x ↦ Ψ_xx x t) [[-L, L]])
    (htdse : ∀ x ∈ Icc (-L) L, Complex.I * (hbar : ℂ) * Ψ_t x t =
      -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * Ψ_xx x t + (V x : ℂ) * Ψ x t) :
    HasDerivAt (boxProbability L Ψ)
      ((2 / hbar) * (schrodingerBoxExpectation m hbar L V (fun x ↦ Ψ x t) (fun x ↦ Ψ_xx x t)).im)
      t := by
  have hderiv := intervalIntegral_normSq_hasDerivAt hu hΨ_cont hΨt_cont hΨ_deriv_t
    (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, by linarith⟩)
    (Filter.Eventually.of_forall fun _ ↦ ⟨by linarith, le_rfl⟩)
    (hasDerivAt_const t (-L)) (hasDerivAt_const t L)
  have hcont_x : ContinuousOn (fun x ↦ Ψ x t) [[-L, L]] := by
    rw [uIcc_of_le (by linarith)]
    exact hΨ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, mem_of_mem_nhds hu⟩
  have hint_H := intervalIntegrable_H_integrand (m := m) (hbar := hbar) hV hcont_x hΨ_xx_cont
  have him : (∫ x in (-L)..L, (star (Ψ x t) * (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * Ψ_xx x t +
      (V x : ℂ) * Ψ x t)).im) =
      (schrodingerBoxExpectation m hbar L V (fun x ↦ Ψ x t) (fun x ↦ Ψ_xx x t)).im :=
    Complex.imCLM.intervalIntegral_comp_comm hint_H
  refine hderiv.congr_deriv ?_
  rw [mul_zero, mul_zero, sub_self, zero_add, ← him, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le (by linarith)] at hx
  exact tdse_integrand_re_eq_im hℏ (htdse x hx)

/-- Equivalence between `eq210` and `eq250`:
`-(ℏ^2 / (2m)) Im[Ψ* ∂_x Ψ]_{-L}^{+L} = -(ℏ / (2m)) Re[Ψ* p̂ Ψ]_{-L}^{+L}` with `p̂ = (ℏ/i) ∂_x`. -/
theorem boundary_im_eq_momentum_flux (m hbar L : ℝ) (Ψ Ψ_x : ℝ → ℝ → ℂ) (t : ℝ) :
    (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) *
        boundaryFluxBracket (fun x ↦ Ψ x t) (fun x ↦ Ψ_x x t) (-L) L).im =
      -(hbar / (2 * m)) *
        ((star (Ψ L t) * ((hbar : ℂ) / Complex.I * Ψ_x L t)).re -
          (star (Ψ (-L) t) * ((hbar : ℂ) / Complex.I * Ψ_x (-L) t)).re) := by
  rw [show -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) *
        boundaryFluxBracket (fun x ↦ Ψ x t) (fun x ↦ Ψ_x x t) (-L) L =
      ((-(hbar ^ 2 / (2 * m)) : ℝ) : ℂ) *
        boundaryFluxBracket (fun x ↦ Ψ x t) (fun x ↦ Ψ_x x t) (-L) L by push_cast; rfl,
    real_mul_im, boundaryFluxBracket_apply, star_mul_hbar_div_I_re, star_mul_hbar_div_I_re,
    Complex.sub_im]
  ring

/-- Repaired continuity equation (`RMP-Hatano-Ordonez.tex:616--621`):
`d/dt ⟨Ψ|Ψ⟩_L = -(1/m) Re[Ψ* p̂ Ψ]_{-L}^{+L}` (`= -(ℏ/m) Im[Ψ* ∂_x Ψ]_{-L}^{+L}`). -/
theorem tdse_continuity_equation {m hbar L t : ℝ} (hL : 0 < L) (hℏ : 0 < hbar)
    {V : ℝ → ℝ} (hV : IntervalIntegrable V volume (-L) L)
    {Ψ Ψ_t Ψ_x Ψ_xx : ℝ → ℝ → ℂ} {u : Set ℝ} (hu : u ∈ 𝓝 t)
    (hΨ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) (Icc (-L) L ×ˢ u))
    (hΨt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ_t p.1 p.2) (Icc (-L) L ×ˢ u))
    (hΨ_deriv_t : ∀ x ∈ Icc (-L) L, ∀ s ∈ u, HasDerivAt (fun r ↦ Ψ x r) (Ψ_t x s) s)
    (hΨ_x : ∀ x ∈ [[-L, L]], HasDerivAt (fun y ↦ Ψ y t) (Ψ_x x t) x)
    (hΨ_xx : ∀ x ∈ [[-L, L]], HasDerivAt (fun y ↦ Ψ_x y t) (Ψ_xx x t) x)
    (hΨ_xx_cont : ContinuousOn (fun x ↦ Ψ_xx x t) [[-L, L]])
    (htdse : ∀ x ∈ Icc (-L) L, Complex.I * (hbar : ℂ) * Ψ_t x t =
      -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * Ψ_xx x t + (V x : ℂ) * Ψ x t) :
    HasDerivAt (boxProbability L Ψ) (momentumFluxTerm m hbar L Ψ Ψ_x t) t := by
  have h240 := tdse_boxProbability_hasDerivAt_eq_im hL hℏ hV hu hΨ_cont hΨt_cont hΨ_deriv_t
    hΨ_xx_cont htdse
  have h210 := schrodingerBoxExpectation_im_eq (m := m) (hbar := hbar) hV hΨ_x hΨ_xx hΨ_xx_cont
  have hcoeff : -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) = ((-(hbar ^ 2 / (2 * m)) : ℝ) : ℂ) := by
    push_cast; rfl
  refine h240.congr_deriv ?_
  rw [h210, hcoeff, real_mul_im, momentumFluxTerm_eq_im]; field_simp [hℏ.ne']

/-- Concrete counterexample refuting the literal printed prefactor `-(ℏ/m)` at
`RMP-Hatano-Ordonez.tex:619` (`arXiv:2602.14105v1`): with `m = 1, ℏ = 2, L = 1, V ≡ 0` and the
free TDSE plane-wave solution `Ψ(x, t) = exp((1 + i) x - 2 t)`, all hypotheses of
`tdse_continuity_equation` hold, the repaired derivative `momentumFluxTerm 1 2 1 Ψ Ψ_x 0` equals
`-2 (e^2 - e^{-2})`, while `erratumL619FluxTerm 1 2 1 Ψ Ψ_x 0` equals `2` times that value and is
not the time derivative of `boxProbability 1 Ψ` at `t = 0`. -/
theorem erratumL619_counterexample :
    let Ψ : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp ((1 + Complex.I) * (x : ℂ) - 2 * (t : ℂ))
    let Ψ_x : ℝ → ℝ → ℂ := fun x t ↦ (1 + Complex.I) * Ψ x t
    HasDerivAt (boxProbability 1 Ψ) (momentumFluxTerm 1 2 1 Ψ Ψ_x 0) 0 ∧
      momentumFluxTerm 1 2 1 Ψ Ψ_x 0 = -2 * (Real.exp 2 - Real.exp (-2)) ∧
      erratumL619FluxTerm 1 2 1 Ψ Ψ_x 0 = 2 * momentumFluxTerm 1 2 1 Ψ Ψ_x 0 ∧
      erratumL619FluxTerm 1 2 1 Ψ Ψ_x 0 ≠ momentumFluxTerm 1 2 1 Ψ Ψ_x 0 ∧
      ¬ HasDerivAt (boxProbability 1 Ψ) (erratumL619FluxTerm 1 2 1 Ψ Ψ_x 0) 0 := by
  intro Ψ Ψ_x
  let Ψ_t : ℝ → ℝ → ℂ := fun x t ↦ -2 * Ψ x t
  let Ψ_xx : ℝ → ℝ → ℂ := fun x t ↦ 2 * Complex.I * Ψ x t
  have hΨ_cont_all : Continuous (fun p : ℝ × ℝ ↦ Ψ p.1 p.2) :=
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp
      continuous_fst)).sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))
  have hΨ_deriv_t : ∀ x s : ℝ, HasDerivAt (fun r ↦ Ψ x r) (Ψ_t x s) s := fun x s ↦ by
    have hr : HasDerivAt (fun y : ℝ ↦ (2 : ℂ) * (y : ℂ)) 2 s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (2 : ℂ)
    exact ((Complex.hasDerivAt_exp _).comp s
      ((hasDerivAt_const s ((1 + Complex.I) * (x : ℂ))).sub hr)).congr_deriv
      (by dsimp [Ψ_t, Ψ]; ring)
  have hΨ_deriv_x : ∀ y : ℝ, HasDerivAt (fun x ↦ Ψ x 0) (Ψ_x y 0) y := fun y ↦ by
    have hx : HasDerivAt (fun y : ℝ ↦ (1 + Complex.I) * (y : ℂ)) (1 + Complex.I) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (1 + Complex.I)
    exact ((Complex.hasDerivAt_exp _).comp y
      (hx.sub (hasDerivAt_const y (2 * ((0 : ℝ) : ℂ))))).congr_deriv
      (by dsimp [Ψ_x, Ψ]; ring)
  have hΨx_deriv_x : ∀ y : ℝ, HasDerivAt (fun x ↦ Ψ_x x 0) (Ψ_xx y 0) y := fun y ↦
    ((hΨ_deriv_x y).const_mul (1 + Complex.I)).congr_deriv (by
      dsimp [Ψ_xx, Ψ_x]
      calc (1 + Complex.I) * ((1 + Complex.I) * Ψ y 0)
          = (1 + 2 * Complex.I + Complex.I ^ 2) * Ψ y 0 := by ring
        _ = 2 * Complex.I * Ψ y 0 := by rw [Complex.I_sq]; ring)
  have hcont := tdse_continuity_equation (m := 1) (hbar := 2) (L := 1) (t := 0)
    zero_lt_one (by norm_num) (V := fun _ ↦ (0 : ℝ)) (continuousOn_const.intervalIntegrable)
    (Ψ := Ψ) (Ψ_t := Ψ_t) (Ψ_x := Ψ_x) (Ψ_xx := Ψ_xx) (u := univ) Filter.univ_mem
    hΨ_cont_all.continuousOn (continuous_const.mul hΨ_cont_all).continuousOn
    (fun x _ s _ ↦ hΨ_deriv_t x s) (fun x _ ↦ hΨ_deriv_x x) (fun x _ ↦ hΨx_deriv_x x)
    (continuous_const.mul (hΨ_cont_all.comp
      (continuous_id.prodMk continuous_const))).continuousOn
    (fun x _ ↦ by dsimp [Ψ_t, Ψ_xx]; ring)
  have hflux_val : momentumFluxTerm 1 2 1 Ψ Ψ_x 0 = -2 * (Real.exp 2 - Real.exp (-2)) := by
    rw [momentumFluxTerm_eq_im, boundaryFluxBracket_apply]
    have him_at : ∀ x : ℝ, (star (Ψ x 0) * Ψ_x x 0).im = Real.exp (2 * x) := fun x ↦ by
      have hmul : star (Ψ x 0) * Ψ_x x 0 = ((‖Ψ x 0‖ ^ 2 : ℝ) : ℂ) * (1 + Complex.I) := by
        calc star (Ψ x 0) * Ψ_x x 0 = (star (Ψ x 0) * Ψ x 0) * (1 + Complex.I) := by
              dsimp [Ψ_x]; ring
          _ = _ := by rw [star_mul_self_eq_norm_sq]
      rw [hmul, real_mul_im]
      simp only [Ψ, Complex.ofReal_zero, mul_zero, sub_zero, Complex.norm_exp, ← Real.exp_nat_mul,
        Complex.add_im, Complex.one_im, Complex.I_im, zero_add, mul_one]
      have hre : ((1 + Complex.I) * (x : ℂ)).re = x := by simp [Complex.add_re]
      rw [hre]; norm_num
    simp only [Complex.sub_im, him_at]; norm_num
  have herr_val : erratumL619FluxTerm 1 2 1 Ψ Ψ_x 0 = 2 * momentumFluxTerm 1 2 1 Ψ Ψ_x 0 := by
    simpa using erratumL619FluxTerm_eq_hbar_mul 1 2 1 Ψ Ψ_x 0
  have hexp_pos : Real.exp (-2) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  have hne : erratumL619FluxTerm 1 2 1 Ψ Ψ_x 0 ≠ momentumFluxTerm 1 2 1 Ψ Ψ_x 0 := by
    rw [herr_val, hflux_val]; linarith
  exact ⟨hcont, hflux_val, herr_val, hne, fun hd ↦ hne (hd.unique hcont)⟩

/-! ### Question (ii): Expanding-Box Probability Conservation (`eq260`, `L(t)`, `eq280`, `eq320`) -/

/-- Time-dependent expanding-box half-width `L_n(t) = (ℏ Re(K) / m) t + ℓ` (`subsec2-3`,
L633--634). -/
def expandingBoxHalfWidth (m hbar ell : ℝ) (K : ℂ) (t : ℝ) : ℝ :=
  (hbar * K.re / m) * t + ell

/-- Expanding-box probability `P_n(t) = ⟨Ψ_n|Ψ_n⟩_{L_n(t)}` (`eq260`). -/
def expandingBoxProbability (m hbar ell : ℝ) (K : ℂ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  boxProbability (expandingBoxHalfWidth m hbar ell K t) Ψ t

theorem expandingBoxHalfWidth_def (m hbar ell : ℝ) (K : ℂ) (t : ℝ) :
    expandingBoxHalfWidth m hbar ell K t = (hbar * K.re / m) * t + ell := by rfl

@[simp, grind =]
theorem expandingBoxHalfWidth_apply (m hbar ell : ℝ) (K : ℂ) (t : ℝ) :
    expandingBoxHalfWidth m hbar ell K t = (hbar * K.re / m) * t + ell := by rfl

theorem expandingBoxProbability_def (m hbar ell : ℝ) (K : ℂ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    expandingBoxProbability m hbar ell K Ψ t =
      boxProbability (expandingBoxHalfWidth m hbar ell K t) Ψ t := by rfl

@[simp, grind =]
theorem expandingBoxProbability_apply (m hbar ell : ℝ) (K : ℂ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    expandingBoxProbability m hbar ell K Ψ t =
      ∫ x in (-(expandingBoxHalfWidth m hbar ell K t))..(expandingBoxHalfWidth m hbar ell K t),
        ‖Ψ x t‖ ^ 2 := by rfl

theorem hasDerivAt_expandingBoxHalfWidth (m hbar ell : ℝ) (K : ℂ) (t : ℝ) :
    HasDerivAt (expandingBoxHalfWidth m hbar ell K) (hbar * K.re / m) t :=
  (((hasDerivAt_id t).const_mul (hbar * K.re / m)).add_const ell).congr_deriv (by simp)

/-- Integrand time-derivative identity (`eq280`):
`∫_{-L_n(t)}^{L_n(t)} ∂_t |Ψ_n(x, t)|^2 dx = -(ℏ/m) Im[Ψ_n* ∂_x Ψ_n]_{-L_n(t)}^{+L_n(t)}`. -/
theorem expandingBox_integrand_deriv_eq {hbar ell t : ℝ} (m : ℝ) (hℏ : 0 < hbar) (K : ℂ)
    {V : ℝ → ℝ} (hV : IntervalIntegrable V volume
      (-(expandingBoxHalfWidth m hbar ell K t)) (expandingBoxHalfWidth m hbar ell K t))
    {Ψ Ψ_t Ψ_x Ψ_xx : ℝ → ℝ → ℂ}
    (hΨ_x : ∀ x ∈ [[-expandingBoxHalfWidth m hbar ell K t, expandingBoxHalfWidth m hbar ell K t]],
      HasDerivAt (fun y ↦ Ψ y t) (Ψ_x x t) x)
    (hΨ_xx : ∀ x ∈ [[-expandingBoxHalfWidth m hbar ell K t, expandingBoxHalfWidth m hbar ell K t]],
      HasDerivAt (fun y ↦ Ψ_x y t) (Ψ_xx x t) x)
    (hΨ_xx_cont : ContinuousOn (fun x ↦ Ψ_xx x t)
      [[-expandingBoxHalfWidth m hbar ell K t, expandingBoxHalfWidth m hbar ell K t]])
    (htdse : ∀ x ∈ [[-expandingBoxHalfWidth m hbar ell K t, expandingBoxHalfWidth m hbar ell K t]],
      Complex.I * (hbar : ℂ) * Ψ_t x t =
        -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * Ψ_xx x t + (V x : ℂ) * Ψ x t) :
    (∫ x in (-(expandingBoxHalfWidth m hbar ell K t))..(expandingBoxHalfWidth m hbar ell K t),
        2 * (star (Ψ x t) * Ψ_t x t).re) =
      -(hbar / m) *
        (boundaryFluxBracket (fun x ↦ Ψ x t) (fun x ↦ Ψ_x x t)
          (-(expandingBoxHalfWidth m hbar ell K t)) (expandingBoxHalfWidth m hbar ell K t)).im := by
  let L := expandingBoxHalfWidth m hbar ell K t
  have hcont_x : ContinuousOn (fun x ↦ Ψ x t) [[-L, L]] :=
    fun x hx ↦ (hΨ_x x hx).continuousAt.continuousWithinAt
  have hint_H := intervalIntegrable_H_integrand (m := m) (hbar := hbar) hV hcont_x hΨ_xx_cont
  have him : (∫ x in (-L)..L, (star (Ψ x t) * (-((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * Ψ_xx x t +
      (V x : ℂ) * Ψ x t)).im) =
      (schrodingerBoxExpectation m hbar L V (fun x ↦ Ψ x t) (fun x ↦ Ψ_xx x t)).im :=
    Complex.imCLM.intervalIntegral_comp_comm hint_H
  have h210 := schrodingerBoxExpectation_im_eq (m := m) (hbar := hbar) hV hΨ_x hΨ_xx hΨ_xx_cont
  have hcoeff : -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) = ((-(hbar ^ 2 / (2 * m)) : ℝ) : ℂ) := by
    push_cast; rfl
  calc
    (∫ x in (-L)..L, 2 * (star (Ψ x t) * Ψ_t x t).re)
        = (2 / hbar) *
            (schrodingerBoxExpectation m hbar L V (fun x ↦ Ψ x t) (fun x ↦ Ψ_xx x t)).im := by
      rw [← him, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x hx ↦ tdse_integrand_re_eq_im hℏ (htdse x hx)
    _ = (2 / hbar) * (-(hbar ^ 2 / (2 * m)) *
          (boundaryFluxBracket (fun x ↦ Ψ x t) (fun x ↦ Ψ_x x t) (-L) L).im) := by
      rw [h210, hcoeff, real_mul_im]
    _ = -(hbar / m) * (boundaryFluxBracket (fun x ↦ Ψ x t) (fun x ↦ Ψ_x x t) (-L) L).im := by
      field_simp [hℏ.ne']

/-- Expanding-boundary contribution identity (`eq320`):
`(dL_n/dt) (|Ψ_n(L_n(t), t)|^2 + |Ψ_n(-L_n(t), t)|^2) =
 (ℏ/m) Im[Ψ_n* ∂_x Ψ_n]_{-L_n(t)}^{+L_n(t)}`. -/
theorem expandingBox_boundary_speed_eq {m hbar ell t : ℝ} (K : ℂ) (Ψ Ψ_x : ℝ → ℝ → ℂ)
    (hR : Ψ_x (expandingBoxHalfWidth m hbar ell K t) t =
      Complex.I * K * Ψ (expandingBoxHalfWidth m hbar ell K t) t)
    (hL : Ψ_x (-(expandingBoxHalfWidth m hbar ell K t)) t =
      -Complex.I * K * Ψ (-(expandingBoxHalfWidth m hbar ell K t)) t) :
    (hbar * K.re / m) *
        (‖Ψ (expandingBoxHalfWidth m hbar ell K t) t‖ ^ 2 +
          ‖Ψ (-(expandingBoxHalfWidth m hbar ell K t)) t‖ ^ 2) =
      (hbar / m) *
        (boundaryFluxBracket (fun x ↦ Ψ x t) (fun x ↦ Ψ_x x t)
          (-(expandingBoxHalfWidth m hbar ell K t)) (expandingBoxHalfWidth m hbar ell K t)).im := by
  let L := expandingBoxHalfWidth m hbar ell K t
  rw [boundaryFluxBracket_apply, hR, hL,
    show star (Ψ L t) * (Complex.I * K * Ψ L t) = ((‖Ψ L t‖ ^ 2 : ℝ) : ℂ) * (Complex.I * K) by
      rw [← star_mul_self_eq_norm_sq (Ψ L t)]; ring,
    show star (Ψ (-L) t) * (-Complex.I * K * Ψ (-L) t) =
        ((‖Ψ (-L) t‖ ^ 2 : ℝ) : ℂ) * (-Complex.I * K) by
      rw [← star_mul_self_eq_norm_sq (Ψ (-L) t)]; ring,
    Complex.sub_im, real_mul_im, real_mul_im]
  simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add,
    Complex.neg_re, Complex.neg_im, neg_zero]
  ring

/-- Expanding-box probability conservation (`dP_n/dt = 0`, `subsec2-3`, L652--700) for general
smooth compactly supported potentials (`V = 0` for `|x| ≥ ℓ`), combining the Leibniz rule with
exact cancellation of `eq280` and `eq320`. -/
theorem expandingBoxProbability_hasDerivAt_zero {m hbar ell t : ℝ} (hm : 0 < m) (hℏ : 0 < hbar)
    (hℓ : 0 < ell) (ht : 0 < t) {K : ℂ} (hKre : 0 < K.re)
    {V : ℝ → ℝ} (hV_supp : ∀ x, ell ≤ |x| → V x = 0)
    (hV_int : IntervalIntegrable V volume (-ell) ell)
    {Ψ Ψ_t Ψ_x Ψ_xx : ℝ → ℝ → ℂ} {u : Set ℝ} (hu : u ∈ 𝓝 t)
    (hΨ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ p.1 p.2)
      (Icc (-(expandingBoxHalfWidth m hbar ell K t + 1))
        (expandingBoxHalfWidth m hbar ell K t + 1) ×ˢ u))
    (hΨt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Ψ_t p.1 p.2)
      (Icc (-(expandingBoxHalfWidth m hbar ell K t + 1))
        (expandingBoxHalfWidth m hbar ell K t + 1) ×ˢ u))
    (hΨ_deriv_t : ∀ x ∈ Icc (-(expandingBoxHalfWidth m hbar ell K t + 1))
        (expandingBoxHalfWidth m hbar ell K t + 1),
      ∀ s ∈ u, HasDerivAt (fun r ↦ Ψ x r) (Ψ_t x s) s)
    (hΨ_x : ∀ x ∈ [[-expandingBoxHalfWidth m hbar ell K t, expandingBoxHalfWidth m hbar ell K t]],
      HasDerivAt (fun y ↦ Ψ y t) (Ψ_x x t) x)
    (hΨ_xx : ∀ x ∈ [[-expandingBoxHalfWidth m hbar ell K t, expandingBoxHalfWidth m hbar ell K t]],
      HasDerivAt (fun y ↦ Ψ_x y t) (Ψ_xx x t) x)
    (hΨ_xx_cont : ContinuousOn (fun x ↦ Ψ_xx x t)
      [[-expandingBoxHalfWidth m hbar ell K t, expandingBoxHalfWidth m hbar ell K t]])
    (htdse : ∀ x ∈ [[-expandingBoxHalfWidth m hbar ell K t, expandingBoxHalfWidth m hbar ell K t]],
      Complex.I * (hbar : ℂ) * Ψ_t x t =
        -((hbar : ℂ) ^ 2 / (2 * (m : ℂ))) * Ψ_xx x t + (V x : ℂ) * Ψ x t)
    (hout_R : Ψ_x (expandingBoxHalfWidth m hbar ell K t) t =
      Complex.I * K * Ψ (expandingBoxHalfWidth m hbar ell K t) t)
    (hout_L : Ψ_x (-(expandingBoxHalfWidth m hbar ell K t)) t =
      -Complex.I * K * Ψ (-(expandingBoxHalfWidth m hbar ell K t)) t) :
    HasDerivAt (expandingBoxProbability m hbar ell K Ψ) 0 t := by
  let Ln := expandingBoxHalfWidth m hbar ell K
  let M : ℝ := Ln t + 1
  have hLt_ell : ell < Ln t := by
    have hstep : 0 < (hbar * K.re / m) * t := mul_pos (div_pos (mul_pos hℏ hKre) hm) ht
    dsimp [Ln, expandingBoxHalfWidth]; linarith
  have hV_L : IntervalIntegrable V volume (-Ln t) (Ln t) := by
    have hzeroL : IntervalIntegrable V volume (-Ln t) (-ell) :=
      IntervalIntegrable.zero.congr fun x hx ↦ by
        rw [uIoc_of_le (by linarith)] at hx
        exact (hV_supp x (by rw [abs_of_neg (by linarith [hx.2])]; linarith [hx.2])).symm
    have hzeroR : IntervalIntegrable V volume ell (Ln t) :=
      IntervalIntegrable.zero.congr fun x hx ↦ by
        rw [uIoc_of_le hLt_ell.le] at hx
        exact (hV_supp x (by rw [abs_of_pos (by linarith [hx.1])]; linarith [hx.1])).symm
    exact (hzeroL.trans hV_int).trans hzeroR
  have hLn_deriv := hasDerivAt_expandingBoxHalfWidth m hbar ell K t
  have hmemR : ∀ᶠ s in 𝓝 t, Ln s ∈ Icc (-M) M := Filter.Eventually.mono
    (hLn_deriv.continuousAt.tendsto (Ioo_mem_nhds (a := -M) (b := M)
      (by dsimp [M]; linarith [hLt_ell, hℓ]) (by dsimp [M]; linarith)))
    fun _ hs ↦ Ioo_subset_Icc_self hs
  have hmemL : ∀ᶠ s in 𝓝 t, -Ln s ∈ Icc (-M) M := Filter.Eventually.mono
    (hLn_deriv.continuousAt.neg.tendsto (Ioo_mem_nhds (a := -M) (b := M)
      (by dsimp [M]; linarith [hLt_ell, hℓ]) (by dsimp [M]; linarith [hLt_ell, hℓ])))
    fun _ hs ↦ Ioo_subset_Icc_self hs
  have hleib := intervalIntegral_normSq_hasDerivAt hu hΨ_cont hΨt_cont hΨ_deriv_t
    hmemL hmemR hLn_deriv.neg hLn_deriv
  have h280 := expandingBox_integrand_deriv_eq m hℏ K hV_L hΨ_x hΨ_xx hΨ_xx_cont htdse
  have h320 := expandingBox_boundary_speed_eq K Ψ Ψ_x hout_R hout_L
  have hzero :
      (∫ x in (-Ln t)..(Ln t), 2 * (star (Ψ x t) * Ψ_t x t).re) +
        (hbar * K.re / m) * (‖Ψ (Ln t) t‖ ^ 2 + ‖Ψ (-Ln t) t‖ ^ 2) = 0 := by
    rw [show (∫ x in (-Ln t)..(Ln t), 2 * (star (Ψ x t) * Ψ_t x t).re) = _ from h280,
      show (hbar * K.re / m) * (‖Ψ (Ln t) t‖ ^ 2 + ‖Ψ (-Ln t) t‖ ^ 2) = _ from h320]
    ring
  refine hleib.congr_deriv ?_
  rw [← hzero]; ring

/-- If `dP_n/dt = 0` for all `t > 0`, then `P_n(t) = P_n(t')` for all `t, t' > 0`. -/
theorem expandingBoxProbability_const_of_hasDerivAt_zero {m hbar ell : ℝ} {K : ℂ}
    {Ψ : ℝ → ℝ → ℂ}
    (hderiv : ∀ t > 0, HasDerivAt (expandingBoxProbability m hbar ell K Ψ) 0 t)
    {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') :
    expandingBoxProbability m hbar ell K Ψ t = expandingBoxProbability m hbar ell K Ψ t' :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hderiv s hs).deriv) ht ht'

private lemma tripleDelta_ibp_half (p : TripleDeltaPotential) {K : ℂ} {a b : ℝ}
    {ψ u' u'' : ℝ → ℂ}
    (hu : ∀ x ∈ [[a, b]], HasDerivWithinAt ψ (u' x) [[a, b]] x)
    (hu' : ∀ x ∈ [[a, b]], HasDerivWithinAt u' (u'' x) [[a, b]] x)
    (hu'' : ContinuousOn u'' [[a, b]])
    (hode : ∀ x ∈ [[a, b]], -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) * u'' x = p.energy K * ψ x) :
    p.energy K * ∫ x in a..b, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) =
      -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) * (star (ψ b) * u' b - star (ψ a) * u' a) +
        ((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) * ((∫ x in a..b, ‖u' x‖ ^ 2 : ℝ) : ℂ) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun x hx ↦ (hu x hx).star) hu'
    (continuous_star.comp_continuousOn fun x hx ↦ (hu' x hx).continuousWithinAt).intervalIntegrable
    hu''.intervalIntegrable
  have hnorm_u' : (∫ x in a..b, star (u' x) * u' x) = ((∫ x in a..b, ‖u' x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun x _ ↦ star_mul_self_eq_norm_sq (u' x)
  have hode_int : p.energy K * ∫ x in a..b, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) =
      -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) * ∫ x in a..b, star (ψ x) * u'' x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [← star_mul_self_eq_norm_sq (ψ x),
      show p.energy K * (star (ψ x) * ψ x) = star (ψ x) * (p.energy K * ψ x) by ring,
      ← hode x hx]
    ring
  rw [hode_int, hibp, hnorm_u']; ring

/-- Exact boundary-flux balance for any piecewise `C^2` eigenfunction `ψ` of a
`TripleDeltaPotential` satisfying `-((ℏ^2/(2m))) ψ'' = E(K) ψ` on `[-ℓ, 0]` and `[0, ℓ]` and the
real delta jump conditions at `-ℓ, 0, +ℓ` (`eqA20`, `eq100a`--`eq100c`). -/
theorem tripleDelta_boundary_im_balance (p : TripleDeltaPotential) {K B C : ℂ}
    {ψ ψ'_L ψ''_L ψ'_R ψ''_R : ℝ → ℂ}
    (hψL : ∀ x ∈ [[-p.ell, 0]], HasDerivWithinAt ψ (ψ'_L x) [[-p.ell, 0]] x)
    (hψ'L : ∀ x ∈ [[-p.ell, 0]], HasDerivWithinAt ψ'_L (ψ''_L x) [[-p.ell, 0]] x)
    (hψ''L : ContinuousOn ψ''_L [[-p.ell, 0]])
    (hodeL : ∀ x ∈ [[-p.ell, 0]],
      -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) * ψ''_L x = p.energy K * ψ x)
    (hψR : ∀ x ∈ [[0, p.ell]], HasDerivWithinAt ψ (ψ'_R x) [[0, p.ell]] x)
    (hψ'R : ∀ x ∈ [[0, p.ell]], HasDerivWithinAt ψ'_R (ψ''_R x) [[0, p.ell]] x)
    (hψ''R : ContinuousOn ψ''_R [[0, p.ell]])
    (hodeR : ∀ x ∈ [[0, p.ell]],
      -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) * ψ''_R x = p.energy K * ψ x)
    (hmatchL : ψ (-p.ell) = B * Complex.exp (Complex.I * K * (p.ell : ℂ)))
    (hmatchR : ψ p.ell = C * Complex.exp (Complex.I * K * (p.ell : ℂ)))
    (hjumpNeg : -Complex.I * K * B * Complex.exp (Complex.I * K * (p.ell : ℂ)) =
      ψ'_L (-p.ell) - 2 * (p.v₁ : ℂ) * ψ (-p.ell))
    (hjumpZero : ψ'_L 0 = ψ'_R 0 + 2 * (p.v₀ : ℂ) * ψ 0)
    (hjumpPos : ψ'_R p.ell =
      Complex.I * K * C * Complex.exp (Complex.I * K * (p.ell : ℂ)) - 2 * (p.v₁ : ℂ) * ψ p.ell) :
    2 * (p.energy K).im / p.hbar * ∫ x in (-p.ell)..p.ell, ‖ψ x‖ ^ 2 =
      -(p.hbar / p.m) *
        (star (C * Complex.exp (Complex.I * K * (p.ell : ℂ))) *
            (Complex.I * K * C * Complex.exp (Complex.I * K * (p.ell : ℂ))) -
          star (B * Complex.exp (Complex.I * K * (p.ell : ℂ))) *
            (-Complex.I * K * B * Complex.exp (Complex.I * K * (p.ell : ℂ)))).im := by
  have hL_eq := tripleDelta_ibp_half p hψL hψ'L hψ''L hodeL
  have hR_eq := tripleDelta_ibp_half p hψR hψ'R hψ''R hodeR
  have hint_normL : IntervalIntegrable (fun x ↦ ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) volume (-p.ell) 0 :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((ContinuousOn.norm fun x hx ↦ (hψL x hx).continuousWithinAt).pow 2)).intervalIntegrable
  have hint_normR : IntervalIntegrable (fun x ↦ ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) volume 0 p.ell :=
    (Complex.continuous_ofReal.comp_continuousOn
      ((ContinuousOn.norm fun x hx ↦ (hψR x hx).continuousWithinAt).pow 2)).intervalIntegrable
  have hadd_norm : (∫ x in (-p.ell)..p.ell, ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) =
      (∫ x in (-p.ell)..0, ((‖ψ x‖ ^ 2 : ℝ) : ℂ)) +
        ∫ x in 0..p.ell, ((‖ψ x‖ ^ 2 : ℝ) : ℂ) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_normL hint_normR).symm
  have hterm : ∀ z : ℂ, ∀ r : ℝ, star z * (2 * (r : ℂ) * z) = ((2 * r * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z r
    rw [show star z * (2 * (r : ℂ) * z) = 2 * (r : ℂ) * (star z * z) by ring,
      star_mul_self_eq_norm_sq]
    push_cast; rfl
  have hjump_sum :
      (star (ψ 0) * ψ'_L 0 - star (ψ (-p.ell)) * ψ'_L (-p.ell)) +
          (star (ψ p.ell) * ψ'_R p.ell - star (ψ 0) * ψ'_R 0) =
        (star (C * Complex.exp (Complex.I * K * (p.ell : ℂ))) *
            (Complex.I * K * C * Complex.exp (Complex.I * K * (p.ell : ℂ))) -
          star (B * Complex.exp (Complex.I * K * (p.ell : ℂ))) *
            (-Complex.I * K * B * Complex.exp (Complex.I * K * (p.ell : ℂ)))) -
          ((2 * p.v₁ * ‖ψ p.ell‖ ^ 2 + 2 * p.v₁ * ‖ψ (-p.ell)‖ ^ 2 -
            2 * p.v₀ * ‖ψ 0‖ ^ 2 : ℝ) : ℂ) := by
    have hψL_in : ψ'_L (-p.ell) =
        -Complex.I * K * B * Complex.exp (Complex.I * K * (p.ell : ℂ)) +
          2 * (p.v₁ : ℂ) * ψ (-p.ell) := by linear_combination -hjumpNeg
    rw [← hmatchR, ← hmatchL, hjumpPos, hψL_in, hjumpZero]
    calc
      (star (ψ 0) * (ψ'_R 0 + 2 * (p.v₀ : ℂ) * ψ 0) -
          star (ψ (-p.ell)) * (-Complex.I * K * B * Complex.exp (Complex.I * K * (p.ell : ℂ)) +
            2 * (p.v₁ : ℂ) * ψ (-p.ell))) +
          (star (ψ p.ell) * (Complex.I * K * C * Complex.exp (Complex.I * K * (p.ell : ℂ)) -
            2 * (p.v₁ : ℂ) * ψ p.ell) - star (ψ 0) * ψ'_R 0)
          = (star (ψ p.ell) * (Complex.I * K * C * Complex.exp (Complex.I * K * (p.ell : ℂ))) -
              star (ψ (-p.ell)) *
                (-Complex.I * K * B * Complex.exp (Complex.I * K * (p.ell : ℂ)))) -
            (star (ψ p.ell) * (2 * (p.v₁ : ℂ) * ψ p.ell) +
              star (ψ (-p.ell)) * (2 * (p.v₁ : ℂ) * ψ (-p.ell)) -
              star (ψ 0) * (2 * (p.v₀ : ℂ) * ψ 0)) := by ring
      _ = _ := by
        rw [hterm (ψ p.ell) p.v₁, hterm (ψ (-p.ell)) p.v₁, hterm (ψ 0) p.v₀]
        push_cast; ring
  have hsum :
      p.energy K * ((∫ x in (-p.ell)..p.ell, ‖ψ x‖ ^ 2 : ℝ) : ℂ) =
        -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
            (star (C * Complex.exp (Complex.I * K * (p.ell : ℂ))) *
                (Complex.I * K * C * Complex.exp (Complex.I * K * (p.ell : ℂ))) -
              star (B * Complex.exp (Complex.I * K * (p.ell : ℂ))) *
                (-Complex.I * K * B * Complex.exp (Complex.I * K * (p.ell : ℂ)))) +
          ((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
            (((2 * p.v₁ * ‖ψ p.ell‖ ^ 2 + 2 * p.v₁ * ‖ψ (-p.ell)‖ ^ 2 -
                2 * p.v₀ * ‖ψ 0‖ ^ 2 : ℝ) : ℂ) +
              ((∫ x in (-p.ell)..0, ‖ψ'_L x‖ ^ 2 : ℝ) : ℂ) +
              ((∫ x in 0..p.ell, ‖ψ'_R x‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_ofReal, hadd_norm, mul_add, hL_eq, hR_eq]
    have hregroup :
        -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
              (star (ψ 0) * ψ'_L 0 - star (ψ (-p.ell)) * ψ'_L (-p.ell)) +
            ((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) * ((∫ x in (-p.ell)..0, ‖ψ'_L x‖ ^ 2 : ℝ) : ℂ) +
          (-((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
              (star (ψ p.ell) * ψ'_R p.ell - star (ψ 0) * ψ'_R 0) +
            ((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) * ((∫ x in 0..p.ell, ‖ψ'_R x‖ ^ 2 : ℝ) : ℂ)) =
          -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
              ((star (ψ 0) * ψ'_L 0 - star (ψ (-p.ell)) * ψ'_L (-p.ell)) +
                (star (ψ p.ell) * ψ'_R p.ell - star (ψ 0) * ψ'_R 0)) +
            ((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
              (((∫ x in (-p.ell)..0, ‖ψ'_L x‖ ^ 2 : ℝ) : ℂ) +
                ((∫ x in 0..p.ell, ‖ψ'_R x‖ ^ 2 : ℝ) : ℂ)) := by ring
    rw [hregroup, hjump_sum]; ring
  have him := congrArg Complex.im hsum
  have hlhs : (p.energy K * ((∫ x in (-p.ell)..p.ell, ‖ψ x‖ ^ 2 : ℝ) : ℂ)).im =
      (p.energy K).im * ∫ x in (-p.ell)..p.ell, ‖ψ x‖ ^ 2 := by
    rw [mul_comm, real_mul_im]; ring
  have hreal_zero :
      (((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) *
        (((2 * p.v₁ * ‖ψ p.ell‖ ^ 2 + 2 * p.v₁ * ‖ψ (-p.ell)‖ ^ 2 -
            2 * p.v₀ * ‖ψ 0‖ ^ 2 : ℝ) : ℂ) +
          ((∫ x in (-p.ell)..0, ‖ψ'_L x‖ ^ 2 : ℝ) : ℂ) +
          ((∫ x in 0..p.ell, ‖ψ'_R x‖ ^ 2 : ℝ) : ℂ))).im = 0 := by norm_cast
  have hcoeff : -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) = ((-(p.hbar ^ 2 / (2 * p.m)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hlhs, Complex.add_im, hreal_zero, add_zero, hcoeff, real_mul_im] at him
  calc
    2 * (p.energy K).im / p.hbar * ∫ x in (-p.ell)..p.ell, ‖ψ x‖ ^ 2
        = (2 / p.hbar) * ((p.energy K).im * ∫ x in (-p.ell)..p.ell, ‖ψ x‖ ^ 2) := by ring
    _ = (2 / p.hbar) * (-(p.hbar ^ 2 / (2 * p.m)) *
          (star (C * Complex.exp (Complex.I * K * (p.ell : ℂ))) *
              (Complex.I * K * C * Complex.exp (Complex.I * K * (p.ell : ℂ))) -
            star (B * Complex.exp (Complex.I * K * (p.ell : ℂ))) *
              (-Complex.I * K * B * Complex.exp (Complex.I * K * (p.ell : ℂ)))).im) := by rw [him]
    _ = _ := by field_simp [p.hℏ.ne']

/-- Exact constancy `P_n(t) = ∫_{-ℓ}^ℓ |ψ_n|^2` for ANY piecewise eigenfunction `ψ_n` satisfying
the outgoing Siegert form outside `[-ℓ, ℓ]` and the boundary-jump flux balance (`eq260`). -/
theorem piecewise_eigenfunction_expandingBoxProbability_eq {m hbar ell t : ℝ}
    (hm : 0 < m) (hℏ : 0 < hbar) (ht : 0 ≤ t) {K B C : ℂ} (hKre : 0 ≤ K.re)
    {ψ : ℝ → ℂ} (hright : ∀ x > ell, ψ x = C * Complex.exp (Complex.I * K * (x : ℂ)))
    (hleft : ∀ x < -ell, ψ x = B * Complex.exp (-Complex.I * K * (x : ℂ)))
    (hint : IntervalIntegrable (fun x ↦ ‖ψ x‖ ^ 2) volume (-ell) ell)
    (hbal :
      2 * (((hbar : ℂ) * K) ^ 2 / (2 * (m : ℂ))).im / hbar *
          ∫ x in (-ell)..ell, ‖ψ x‖ ^ 2 =
        -(hbar / m) *
          (star (C * Complex.exp (Complex.I * K * (ell : ℂ))) *
              (Complex.I * K * C * Complex.exp (Complex.I * K * (ell : ℂ))) -
            star (B * Complex.exp (Complex.I * K * (ell : ℂ))) *
              (-Complex.I * K * B * Complex.exp (Complex.I * K * (ell : ℂ)))).im) :
    let E : ℂ := ((hbar : ℂ) * K) ^ 2 / (2 * (m : ℂ))
    let Ψ : ℝ → ℝ → ℂ := fun x s ↦ Complex.exp (-Complex.I * E * (s : ℂ) / (hbar : ℂ)) * ψ x
    expandingBoxProbability m hbar ell K Ψ t = ∫ x in (-ell)..ell, ‖ψ x‖ ^ 2 := by
  intro E Ψ
  let Ln := expandingBoxHalfWidth m hbar ell K t
  have hLn_ge : ell ≤ Ln := by
    have hnonneg : 0 ≤ (hbar * K.re / m) * t := by positivity
    dsimp [Ln, expandingBoxHalfWidth]; linarith
  have hEim : E.im = hbar ^ 2 * K.re * K.im / m := by
    rw [show E = (((hbar ^ 2 / (2 * m) : ℝ) : ℂ)) * (K * K) by dsimp [E]; push_cast; ring,
      real_mul_im, Complex.mul_im]; ring
  have htime_norm :
      ‖Complex.exp (-Complex.I * E * (t : ℂ) / (hbar : ℂ))‖ ^ 2 =
        Real.exp (2 * hbar * K.re * K.im / m * t) := by
    rw [Complex.norm_exp, ← Real.exp_nat_mul]
    have hre : (-Complex.I * E * (t : ℂ) / (hbar : ℂ)).re = (E.im * t) / hbar := by
      rw [show -Complex.I * E * (t : ℂ) / (hbar : ℂ) =
          (((t / hbar : ℝ) : ℂ)) * (-Complex.I * E) by push_cast; ring]
      simp [Complex.mul_re]; ring
    rw [hre, hEim]; congr 1; field_simp [hℏ.ne']; ring
  have houter_im :
      (star (C * Complex.exp (Complex.I * K * (ell : ℂ))) *
          (Complex.I * K * C * Complex.exp (Complex.I * K * (ell : ℂ))) -
        star (B * Complex.exp (Complex.I * K * (ell : ℂ))) *
          (-Complex.I * K * B * Complex.exp (Complex.I * K * (ell : ℂ)))).im =
        K.re * (‖C‖ ^ 2 + ‖B‖ ^ 2) * Real.exp (-2 * K.im * ell) := by
    rw [siegert_outer_bracket_eq,
      show Complex.I * K * ((‖C‖ ^ 2 + ‖B‖ ^ 2 : ℝ) : ℂ) * (Real.exp (-2 * K.im * ell) : ℂ) =
          (((‖C‖ ^ 2 + ‖B‖ ^ 2) * Real.exp (-2 * K.im * ell) : ℝ) : ℂ) *
            (Complex.I * K) by push_cast; ring, real_mul_im]
    simp only [Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add]; ring
  have hP_factor :
      expandingBoxProbability m hbar ell K Ψ t =
        Real.exp (2 * hbar * K.re * K.im / m * t) * ∫ x in (-Ln)..Ln, ‖ψ x‖ ^ 2 := by
    rw [expandingBoxProbability_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by dsimp [Ψ]; rw [norm_mul, mul_pow, htime_norm]
  have hint_left : IntervalIntegrable (fun x ↦ ‖ψ x‖ ^ 2) volume (-Ln) (-ell) :=
    intervalIntegrable_of_eqOn_Ioo (by linarith)
      (f := fun x ↦ ‖B‖ ^ 2 * Real.exp (2 * K.im * x))
      (continuousOn_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn)
      fun x hx ↦ by simp only [hleft x hx.2, siegert_exp_left_norm_sq]
  have hint_right : IntervalIntegrable (fun x ↦ ‖ψ x‖ ^ 2) volume ell Ln :=
    intervalIntegrable_of_eqOn_Ioo hLn_ge
      (f := fun x ↦ ‖C‖ ^ 2 * Real.exp (-2 * K.im * x))
      (continuousOn_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn)
      fun x hx ↦ by simp only [hright x hx.1, siegert_exp_right_norm_sq]
  have hsplit : (∫ x in (-Ln)..Ln, ‖ψ x‖ ^ 2) =
      (∫ x in (-Ln)..(-ell), ‖ψ x‖ ^ 2) + (∫ x in (-ell)..ell, ‖ψ x‖ ^ 2) +
        (∫ x in ell..Ln, ‖ψ x‖ ^ 2) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hint_left hint
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_left.trans hint) hint_right
    linarith
  by_cases hKre0 : K.re = 0
  · have hLn_eq : Ln = ell := by dsimp [Ln, expandingBoxHalfWidth]; rw [hKre0]; ring
    rw [hP_factor, hKre0]; simp [hLn_eq]
  · have hKre_pos : 0 < K.re := lt_of_le_of_ne hKre (Ne.symm hKre0)
    by_cases hKim : K.im = 0
    · change 2 * E.im / hbar * _ = _ at hbal
      rw [hEim, houter_im, hKim] at hbal
      simp only [mul_zero, zero_div, zero_mul, Real.exp_zero, mul_one] at hbal
      have hpref : -(hbar / m) * K.re ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (div_pos hℏ hm).ne') hKre_pos.ne'
      have hmul0 : -(hbar / m) * K.re * (‖C‖ ^ 2 + ‖B‖ ^ 2) = 0 := by linarith [hbal]
      have hBC0 : ‖C‖ ^ 2 + ‖B‖ ^ 2 = 0 := (mul_eq_zero.mp hmul0).resolve_left hpref
      have hC0 : ‖C‖ = 0 := by nlinarith [norm_nonneg C, norm_nonneg B]
      have hB0 : ‖B‖ = 0 := by nlinarith [norm_nonneg C, norm_nonneg B]
      have hIL : (∫ x in (-Ln)..(-ell), ‖ψ x‖ ^ 2) = 0 := by
        rw [intervalIntegral_eq_of_eqOn_Ioo (g := fun _ ↦ (0 : ℝ)) (by linarith) fun x hx ↦ by
          simp only [hleft x hx.2, siegert_exp_left_norm_sq, hB0, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_mul] ]
        simp
      have hIR : (∫ x in ell..Ln, ‖ψ x‖ ^ 2) = 0 := by
        rw [intervalIntegral_eq_of_eqOn_Ioo (g := fun _ ↦ (0 : ℝ)) hLn_ge fun x hx ↦ by
          simp only [hright x hx.1, siegert_exp_right_norm_sq, hC0, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, zero_mul] ]
        simp
      rw [hP_factor, hKim, hsplit, hIL, hIR]; simp
    · have hk : 2 * K.im ≠ 0 := mul_ne_zero two_ne_zero hKim
      have hIL : (∫ x in (-Ln)..(-ell), ‖ψ x‖ ^ 2) =
          ‖B‖ ^ 2 * ((Real.exp (-2 * K.im * ell) - Real.exp (-2 * K.im * Ln)) / (2 * K.im)) := by
        rw [intervalIntegral_eq_of_eqOn_Ioo (g := fun x ↦ ‖B‖ ^ 2 * Real.exp (2 * K.im * x))
            (by linarith) fun x hx ↦ by simp only [hleft x hx.2, siegert_exp_left_norm_sq],
          intervalIntegral.integral_const_mul, intervalIntegral_exp_mul hk,
          show 2 * K.im * -ell = -2 * K.im * ell by ring,
          show 2 * K.im * -Ln = -2 * K.im * Ln by ring]
      have hIR : (∫ x in ell..Ln, ‖ψ x‖ ^ 2) =
          ‖C‖ ^ 2 * ((Real.exp (-2 * K.im * ell) - Real.exp (-2 * K.im * Ln)) / (2 * K.im)) := by
        rw [intervalIntegral_eq_of_eqOn_Ioo (g := fun x ↦ ‖C‖ ^ 2 * Real.exp (-2 * K.im * x))
            hLn_ge fun x hx ↦ by simp only [hright x hx.1, siegert_exp_right_norm_sq],
          intervalIntegral.integral_const_mul,
          intervalIntegral_exp_mul (mul_ne_zero (by norm_num) hKim)]
        ring
      have hint_val : (∫ x in (-ell)..ell, ‖ψ x‖ ^ 2) =
          -((‖C‖ ^ 2 + ‖B‖ ^ 2) * Real.exp (-2 * K.im * ell)) / (2 * K.im) := by
        change 2 * E.im / hbar * _ = _ at hbal
        rw [hEim, houter_im] at hbal
        field_simp [hℏ.ne', hm.ne', hKre_pos.ne', hKim] at hbal ⊢; linarith
      have hexp_split : Real.exp (-2 * K.im * Ln) =
          Real.exp (-2 * K.im * ell) * Real.exp (-(2 * hbar * K.re * K.im / m * t)) := by
        rw [← Real.exp_add]; congr 1; dsimp [Ln, expandingBoxHalfWidth]; ring
      have hexp_inv :
          Real.exp (2 * hbar * K.re * K.im / m * t) *
              Real.exp (-(2 * hbar * K.re * K.im / m * t)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [hP_factor, hsplit, hIL, hIR, hint_val, hexp_split]
      calc
        Real.exp (2 * hbar * K.re * K.im / m * t) *
            (‖B‖ ^ 2 * ((Real.exp (-2 * K.im * ell) -
                Real.exp (-2 * K.im * ell) * Real.exp (-(2 * hbar * K.re * K.im / m * t))) /
                (2 * K.im)) +
              -((‖C‖ ^ 2 + ‖B‖ ^ 2) * Real.exp (-2 * K.im * ell)) / (2 * K.im) +
              ‖C‖ ^ 2 * ((Real.exp (-2 * K.im * ell) -
                Real.exp (-2 * K.im * ell) * Real.exp (-(2 * hbar * K.re * K.im / m * t))) /
                (2 * K.im)))
            = -((‖C‖ ^ 2 + ‖B‖ ^ 2) * Real.exp (-2 * K.im * ell)) / (2 * K.im) *
                (Real.exp (2 * hbar * K.re * K.im / m * t) *
                  Real.exp (-(2 * hbar * K.re * K.im / m * t))) := by field_simp [hk]; ring
        _ = -((‖C‖ ^ 2 + ‖B‖ ^ 2) * Real.exp (-2 * K.im * ell)) / (2 * K.im) := by
          rw [hexp_inv, mul_one]

/-- Expanding-box probability `P_n(t)` is literally constant for all `t ≥ 0` for any piecewise
eigenfunction satisfying the outgoing Siegert form and boundary-jump flux balance. -/
theorem piecewise_eigenfunction_expandingBoxProbability_const {m hbar ell : ℝ}
    (hm : 0 < m) (hℏ : 0 < hbar) {K B C : ℂ} (hKre : 0 ≤ K.re)
    {ψ : ℝ → ℂ} (hright : ∀ x > ell, ψ x = C * Complex.exp (Complex.I * K * (x : ℂ)))
    (hleft : ∀ x < -ell, ψ x = B * Complex.exp (-Complex.I * K * (x : ℂ)))
    (hint : IntervalIntegrable (fun x ↦ ‖ψ x‖ ^ 2) volume (-ell) ell)
    (hbal :
      2 * (((hbar : ℂ) * K) ^ 2 / (2 * (m : ℂ))).im / hbar *
          ∫ x in (-ell)..ell, ‖ψ x‖ ^ 2 =
        -(hbar / m) *
          (star (C * Complex.exp (Complex.I * K * (ell : ℂ))) *
              (Complex.I * K * C * Complex.exp (Complex.I * K * (ell : ℂ))) -
            star (B * Complex.exp (Complex.I * K * (ell : ℂ))) *
              (-Complex.I * K * B * Complex.exp (Complex.I * K * (ell : ℂ)))).im)
    {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    let E : ℂ := ((hbar : ℂ) * K) ^ 2 / (2 * (m : ℂ))
    let Ψ : ℝ → ℝ → ℂ := fun x s ↦ Complex.exp (-Complex.I * E * (s : ℂ) / (hbar : ℂ)) * ψ x
    expandingBoxProbability m hbar ell K Ψ t = expandingBoxProbability m hbar ell K Ψ t' := by
  intro E Ψ
  rw [piecewise_eigenfunction_expandingBoxProbability_eq hm hℏ ht hKre hright hleft hint hbal,
    piecewise_eigenfunction_expandingBoxProbability_eq hm hℏ ht' hKre hright hleft hint hbal]

/-- Exact expanding-box probability conservation (`P_n(t) = ∫_{-ℓ}^ℓ |ψ_n|^2 = const` for all
`t ≥ 0`) for any piecewise `C^2` eigenfunction of `TripleDeltaPotential` (`eq50`, `eq260`). -/
theorem tripleDelta_expandingBoxProbability_const (p : TripleDeltaPotential) {K B C : ℂ}
    (hKre : 0 ≤ K.re) {ψ ψ'_L ψ''_L ψ'_R ψ''_R : ℝ → ℂ}
    (hψL : ∀ x ∈ [[-p.ell, 0]], HasDerivWithinAt ψ (ψ'_L x) [[-p.ell, 0]] x)
    (hψ'L : ∀ x ∈ [[-p.ell, 0]], HasDerivWithinAt ψ'_L (ψ''_L x) [[-p.ell, 0]] x)
    (hψ''L : ContinuousOn ψ''_L [[-p.ell, 0]])
    (hodeL : ∀ x ∈ [[-p.ell, 0]],
      -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) * ψ''_L x = p.energy K * ψ x)
    (hψR : ∀ x ∈ [[0, p.ell]], HasDerivWithinAt ψ (ψ'_R x) [[0, p.ell]] x)
    (hψ'R : ∀ x ∈ [[0, p.ell]], HasDerivWithinAt ψ'_R (ψ''_R x) [[0, p.ell]] x)
    (hψ''R : ContinuousOn ψ''_R [[0, p.ell]])
    (hodeR : ∀ x ∈ [[0, p.ell]],
      -((p.hbar : ℂ) ^ 2 / (2 * (p.m : ℂ))) * ψ''_R x = p.energy K * ψ x)
    (hright : ∀ x > p.ell, ψ x = C * Complex.exp (Complex.I * K * (x : ℂ)))
    (hleft : ∀ x < -p.ell, ψ x = B * Complex.exp (-Complex.I * K * (x : ℂ)))
    (hmatchL : ψ (-p.ell) = B * Complex.exp (Complex.I * K * (p.ell : ℂ)))
    (hmatchR : ψ p.ell = C * Complex.exp (Complex.I * K * (p.ell : ℂ)))
    (hjumpNeg : -Complex.I * K * B * Complex.exp (Complex.I * K * (p.ell : ℂ)) =
      ψ'_L (-p.ell) - 2 * (p.v₁ : ℂ) * ψ (-p.ell))
    (hjumpZero : ψ'_L 0 = ψ'_R 0 + 2 * (p.v₀ : ℂ) * ψ 0)
    (hjumpPos : ψ'_R p.ell =
      Complex.I * K * C * Complex.exp (Complex.I * K * (p.ell : ℂ)) - 2 * (p.v₁ : ℂ) * ψ p.ell)
    {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t') :
    let Ψ : ℝ → ℝ → ℂ :=
      fun x s ↦ Complex.exp (-Complex.I * p.energy K * (s : ℂ) / (p.hbar : ℂ)) * ψ x
    expandingBoxProbability p.m p.hbar p.ell K Ψ t =
      expandingBoxProbability p.m p.hbar p.ell K Ψ t' := by
  have hbal := tripleDelta_boundary_im_balance p hψL hψ'L hψ''L hodeL hψR hψ'R hψ''R hodeR
    hmatchL hmatchR hjumpNeg hjumpZero hjumpPos
  rw [TripleDeltaPotential.energy_apply] at hbal
  have hint : IntervalIntegrable (fun x ↦ ‖ψ x‖ ^ 2) volume (-p.ell) p.ell :=
    ((ContinuousOn.norm (fun x hx ↦ (hψL x hx).continuousWithinAt)).pow 2).intervalIntegrable.trans
      ((ContinuousOn.norm (fun x hx ↦ (hψR x hx).continuousWithinAt)).pow 2).intervalIntegrable
  simpa only [TripleDeltaPotential.energy_apply] using
    piecewise_eigenfunction_expandingBoxProbability_const p.hm p.hℏ hKre hright hleft hint hbal
      ht ht'

/-! ### Question (iii): Anti-Linear Time Reversal `T` (`eq370`, `eq360`, L720--758) -/

/-- Time-reversal covariance of eigenstates (`eq360`): if an anti-linear isometry
`T : E →ₛₗᵢ[starRingEnd ℂ] E` commutes with a `ℂ`-linear operator `H` (`[H, T] = 0`, `eq370`) and
`H ψ = Eₙ • ψ`, then `H (T ψ) = star Eₙ • (T ψ)`. -/
theorem timeReversal_eigenvector {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →ₛₗᵢ[starRingEnd ℂ] E) (H : E →ₗ[ℂ] E) {ψ : E} {Eₙ : ℂ}
    (hcomm : ∀ x, H (T x) = T (H x)) (heig : H ψ = Eₙ • ψ) :
    H (T ψ) = star Eₙ • T ψ := by
  rw [hcomm ψ, heig, map_smulₛₗ, starRingEnd_apply]

/-- Bounded-operator specialization of `timeReversal_eigenvector` (`eq360`) for `H : E →L[ℂ] E`. -/
theorem timeReversal_eigenvector_clm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →ₛₗᵢ[starRingEnd ℂ] E) (H : E →L[ℂ] E) {ψ : E} {Eₙ : ℂ}
    (hcomm : ∀ x, H (T x) = T (H x)) (heig : H ψ = Eₙ • ψ) :
    H (T ψ) = star Eₙ • T ψ :=
  timeReversal_eigenvector T H.toLinearMap hcomm heig

/-- Equivalence specialization of `timeReversal_eigenvector` (`eq360`) for
`T : E ≃ₛₗᵢ[starRingEnd ℂ] E`. -/
theorem timeReversalEquiv_eigenvector {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E ≃ₛₗᵢ[starRingEnd ℂ] E) (H : E →ₗ[ℂ] E) {ψ : E} {Eₙ : ℂ}
    (hcomm : ∀ x, H (T x) = T (H x)) (heig : H ψ = Eₙ • ψ) :
    H (T ψ) = star Eₙ • T ψ :=
  timeReversal_eigenvector T.toLinearIsometry H hcomm heig

/-- For a real eigenvalue (`Eₙ.im = 0`) and a non-degenerate 1D eigenspace, time reversal maps an
eigenstate `ψ ≠ 0` to a unimodular scalar multiple `T ψ = c • ψ` with `‖c‖ = 1` (`subsec2-3`,
L746--751). -/
theorem timeReversal_real_eigenvalue_unimodular {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →ₛₗᵢ[starRingEnd ℂ] E) (H : E →ₗ[ℂ] E) {ψ : E} {Eₙ : ℂ}
    (hcomm : ∀ x, H (T x) = T (H x)) (heig : H ψ = Eₙ • ψ) (hψ : ψ ≠ 0)
    (hreal : Eₙ.im = 0) (hnondeg : ∀ φ, H φ = Eₙ • φ → ∃ c : ℂ, φ = c • ψ) :
    ∃ c : ℂ, T ψ = c • ψ ∧ ‖c‖ = 1 := by
  have hTψ : H (T ψ) = Eₙ • T ψ := by
    have h1 := timeReversal_eigenvector T H hcomm heig
    rwa [show star Eₙ = Eₙ from Complex.ext rfl (by simp [hreal])] at h1
  obtain ⟨c, hc⟩ := hnondeg (T ψ) hTψ
  have hnorm : ‖c‖ * ‖ψ‖ = ‖ψ‖ := by rw [← norm_smul, ← hc, T.norm_map]
  exact ⟨c, hc, (mul_eq_right₀ (norm_ne_zero_iff.mpr hψ)).mp hnorm⟩

/-- For a complex eigenvalue (`Eₙ.im ≠ 0`), `T ψ` is a nonzero linearly independent partner
eigenstate with conjugate eigenvalue `star Eₙ ≠ Eₙ` (`subsec2-3`, L753--756). -/
theorem timeReversal_complex_eigenvalue_independent {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →ₛₗᵢ[starRingEnd ℂ] E) (H : E →ₗ[ℂ] E) {ψ : E} {Eₙ : ℂ}
    (hcomm : ∀ x, H (T x) = T (H x)) (heig : H ψ = Eₙ • ψ) (hψ : ψ ≠ 0)
    (him : Eₙ.im ≠ 0) :
    H (T ψ) = star Eₙ • T ψ ∧ star Eₙ ≠ Eₙ ∧ T ψ ≠ 0 ∧ LinearIndependent ℂ ![ψ, T ψ] := by
  have hTψ : H (T ψ) = star Eₙ • T ψ := timeReversal_eigenvector T H hcomm heig
  have hstar_ne : star Eₙ ≠ Eₙ := fun heq ↦ by
    have him_eq := congrArg Complex.im heq
    simp only [Complex.star_def, Complex.conj_im] at him_eq
    exact him (by linarith)
  have hTψ_ne : T ψ ≠ 0 := fun h0 ↦ by
    have hn := T.norm_map ψ
    rw [h0, norm_zero] at hn
    exact hψ (norm_eq_zero.mp hn.symm)
  have hlind : LinearIndependent ℂ ![ψ, T ψ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hlin : g 0 • ψ + g 1 • T ψ = 0 := by simpa [Fin.sum_univ_two] using hg
    have hH : H (g 0 • ψ + g 1 • T ψ) = 0 := by rw [hlin, map_zero]
    rw [map_add, map_smul, map_smul, heig, hTψ] at hH
    have hcomb : (g 1 * (star Eₙ - Eₙ)) • T ψ = 0 := by
      calc (g 1 * (star Eₙ - Eₙ)) • T ψ
          = (g 0 • (Eₙ • ψ) + g 1 • (star Eₙ • T ψ)) - Eₙ • (g 0 • ψ + g 1 • T ψ) := by
            simp only [smul_add, smul_smul]; module
        _ = 0 := by rw [hH, hlin, smul_zero, sub_zero]
    rcases smul_eq_zero.mp hcomb with hg1_mul | h0
    · have hg1 : g 1 = 0 := (mul_eq_zero.mp hg1_mul).resolve_right (sub_ne_zero.mpr hstar_ne)
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hlin
        exact (smul_eq_zero.mp hlin).resolve_right hψ
      intro i; fin_cases i <;> assumption
    · exact False.elim (hTψ_ne h0)
  exact ⟨hTψ, hstar_ne, hTψ_ne, hlind⟩

/-- Time reversal maps resonant eigenvalues (`Im Eₙ < 0`) to anti-resonant eigenvalues
(`Im (star Eₙ) > 0`), and conversely (`subsec2-3`, L753--755). -/
theorem timeReversal_resonant_to_antiresonant (Eₙ : ℂ) :
    (Eₙ.im < 0 → 0 < (star Eₙ).im) ∧ (0 < Eₙ.im → (star Eₙ).im < 0) := by
  simp only [Complex.star_def, Complex.conj_im]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Concrete anti-linear time-reversal operator `T` on `TotalLattice = ℓ²(ℤ, ℂ)`, given by
pointwise complex conjugation. -/
def totalLatticeTimeReversal : TotalLattice ≃ₛₗᵢ[starRingEnd ℂ] TotalLattice :=
  starₗᵢ ℂ

theorem totalLatticeTimeReversal_def :
    totalLatticeTimeReversal = starₗᵢ ℂ := by rfl

@[simp, grind =]
theorem totalLatticeTimeReversal_apply (ψ : TotalLattice) (n : ℤ) :
    totalLatticeTimeReversal ψ n = star (ψ n) := by rfl

@[simp, grind =]
theorem totalLatticeTimeReversal_symm :
    totalLatticeTimeReversal.symm = totalLatticeTimeReversal := by rfl

/-- Anti-linear pointwise time-reversal map on general lattice sequences `ℤ → ℂ` (including
non-normalizable resonant and anti-resonant eigenstates, `subsec2-3`, L723--756). -/
def seqTimeReversal (ψ : ℤ → ℂ) : ℤ → ℂ := fun n ↦ star (ψ n)

theorem seqTimeReversal_def (ψ : ℤ → ℂ) :
    seqTimeReversal ψ = fun n ↦ star (ψ n) := by rfl

@[simp, grind =]
theorem seqTimeReversal_apply (ψ : ℤ → ℂ) (n : ℤ) :
    seqTimeReversal ψ n = star (ψ n) := by rfl

/-- Additivity of the lattice difference operator `tbDiffOp tb` on `ℤ → ℂ`. -/
theorem tbDiffOp_add (tb : TightBindingImpurity) (φ ψ : ℤ → ℂ) :
    tbDiffOp tb (φ + ψ) = tbDiffOp tb φ + tbDiffOp tb ψ := by
  ext n; simp only [Pi.add_apply, tbDiffOp_def]; split_ifs <;> ring

/-- `ℂ`-homogeneity of the lattice difference operator `tbDiffOp tb` on `ℤ → ℂ`. -/
theorem tbDiffOp_smul (tb : TightBindingImpurity) (c : ℂ) (ψ : ℤ → ℂ) :
    tbDiffOp tb (c • ψ) = c • tbDiffOp tb ψ := by
  ext n; simp only [Pi.smul_apply, smul_eq_mul, tbDiffOp_def]; split_ifs <;> ring

/-- Pointwise time reversal `seqTimeReversal` commutes with the real lattice difference operator
`tbDiffOp tb` (`eq370` on `ℤ → ℂ`). -/
theorem seqTimeReversal_comm_tbDiffOp (tb : TightBindingImpurity) (ψ : ℤ → ℂ) :
    tbDiffOp tb (seqTimeReversal ψ) = seqTimeReversal (tbDiffOp tb ψ) := by
  ext n; simp only [seqTimeReversal_apply, tbDiffOp_def]; split_ifs <;> simp

/-- The real tight-binding lattice Hamiltonian `tbHamiltonian tb` commutes with pointwise
complex conjugation `totalLatticeTimeReversal` (`eq370` on `TotalLattice`). -/
theorem totalLatticeTimeReversal_comm_tbHamiltonian (tb : TightBindingImpurity)
    (ψ : TotalLattice) :
    totalLatticeTimeReversal (tbHamiltonian tb ψ) =
      tbHamiltonian tb (totalLatticeTimeReversal ψ) := by
  ext n
  rw [totalLatticeTimeReversal_apply, tbHamiltonian_apply, tbHamiltonian_apply]
  exact (congrFun (seqTimeReversal_comm_tbDiffOp tb ψ) n).symm

/-- Because `tbHamiltonian tb` is bounded self-adjoint on `TotalLattice = ℓ²(ℤ, ℂ)`, every nonzero
`ℓ²`-eigenvector has a real eigenvalue (`Eₙ.im = 0`); complex-energy resonant/anti-resonant states
must therefore lie outside `ℓ²(ℤ, ℂ)` (`subsec2-3`, L723--755). -/
theorem tbHamiltonian_eigenvalue_im_eq_zero (tb : TightBindingImpurity) {ψ : TotalLattice}
    {Eₙ : ℂ} (heig : tbHamiltonian tb ψ = Eₙ • ψ) (hψ : ψ ≠ 0) :
    Eₙ.im = 0 := by
  have hsym : inner ℂ (tbHamiltonian tb ψ) ψ = inner ℂ ψ (tbHamiltonian tb ψ) :=
    (ContinuousLinearMap.eq_adjoint_iff (tbHamiltonian tb) (tbHamiltonian tb)).mp
      (ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_tbHamiltonian tb)).symm ψ ψ
  rw [heig, inner_smul_left, inner_smul_right] at hsym
  have hstar : star Eₙ = Eₙ := mul_right_cancel₀ (inner_self_ne_zero.mpr hψ) (by simpa using hsym)
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Eigenstate covariance (`eq360`) instantiated for `tbHamiltonian tb` and
`totalLatticeTimeReversal`. -/
theorem tbHamiltonian_timeReversal_eigenvector (tb : TightBindingImpurity) {ψ : TotalLattice}
    {Eₙ : ℂ} (heig : tbHamiltonian tb ψ = Eₙ • ψ) :
    tbHamiltonian tb (totalLatticeTimeReversal ψ) = star Eₙ • totalLatticeTimeReversal ψ :=
  timeReversalEquiv_eigenvector totalLatticeTimeReversal (tbHamiltonian tb).toLinearMap
    (fun x ↦ (totalLatticeTimeReversal_comm_tbHamiltonian tb x).symm) heig

/-- Real-eigenvalue unimodular proportionality instantiated for `tbHamiltonian tb`. -/
theorem tbHamiltonian_timeReversal_real_eigenvalue (tb : TightBindingImpurity)
    {ψ : TotalLattice} {Eₙ : ℂ} (heig : tbHamiltonian tb ψ = Eₙ • ψ) (hψ : ψ ≠ 0)
    (hreal : Eₙ.im = 0) (hnondeg : ∀ φ, tbHamiltonian tb φ = Eₙ • φ → ∃ c : ℂ, φ = c • ψ) :
    ∃ c : ℂ, totalLatticeTimeReversal ψ = c • ψ ∧ ‖c‖ = 1 :=
  timeReversal_real_eigenvalue_unimodular totalLatticeTimeReversal.toLinearIsometry
    (tbHamiltonian tb).toLinearMap
    (fun x ↦ (totalLatticeTimeReversal_comm_tbHamiltonian tb x).symm) heig hψ hreal hnondeg

/-- Complex-eigenvalue linear independence for non-normalizable eigenstates of `tbDiffOp tb` on
`ℤ → ℂ` (`subsec2-3`, L723--756): if `tbDiffOp tb ψ = Eₙ • ψ` with `ψ ≠ 0` and `Eₙ.im ≠ 0`, then
`seqTimeReversal ψ` is a nonzero linearly independent partner eigenstate with eigenvalue `star Eₙ`.
-/
theorem tbDiffOp_timeReversal_complex_eigenvalue (tb : TightBindingImpurity) {ψ : ℤ → ℂ}
    {Eₙ : ℂ} (heig : tbDiffOp tb ψ = Eₙ • ψ) (hψ : ψ ≠ 0) (him : Eₙ.im ≠ 0) :
    tbDiffOp tb (seqTimeReversal ψ) = star Eₙ • seqTimeReversal ψ ∧
      star Eₙ ≠ Eₙ ∧ seqTimeReversal ψ ≠ 0 ∧ LinearIndependent ℂ ![ψ, seqTimeReversal ψ] := by
  have hTψ : tbDiffOp tb (seqTimeReversal ψ) = star Eₙ • seqTimeReversal ψ := by
    ext n
    rw [congrFun (seqTimeReversal_comm_tbDiffOp tb ψ) n, seqTimeReversal_apply,
      congrFun heig n, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      seqTimeReversal_apply, star_mul']
  have hstar_ne : star Eₙ ≠ Eₙ := fun heq ↦ by
    have him_eq := congrArg Complex.im heq
    simp only [Complex.star_def, Complex.conj_im] at him_eq
    exact him (by linarith)
  have hTψ_ne : seqTimeReversal ψ ≠ 0 := fun h0 ↦ hψ <| funext fun n ↦ by
    simpa [seqTimeReversal_apply] using congrArg star (congrFun h0 n)
  have hlind : LinearIndependent ℂ ![ψ, seqTimeReversal ψ] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hlin : g 0 • ψ + g 1 • seqTimeReversal ψ = 0 := by simpa [Fin.sum_univ_two] using hg
    have hH : tbDiffOp tb (g 0 • ψ + g 1 • seqTimeReversal ψ) = 0 := by
      rw [hlin]; ext n; simp [tbDiffOp_def]
    rw [tbDiffOp_add, tbDiffOp_smul, tbDiffOp_smul, heig, hTψ] at hH
    have hcomb : (g 1 * (star Eₙ - Eₙ)) • seqTimeReversal ψ = 0 := by
      calc (g 1 * (star Eₙ - Eₙ)) • seqTimeReversal ψ
          = (g 0 • (Eₙ • ψ) + g 1 • (star Eₙ • seqTimeReversal ψ)) -
              Eₙ • (g 0 • ψ + g 1 • seqTimeReversal ψ) := by
            simp only [smul_add, smul_smul]; module
        _ = 0 := by rw [hH, hlin, smul_zero, sub_zero]
    rcases smul_eq_zero.mp hcomb with hg1_mul | h0
    · have hg1 : g 1 = 0 := (mul_eq_zero.mp hg1_mul).resolve_right (sub_ne_zero.mpr hstar_ne)
      have hg0 : g 0 = 0 := by
        rw [hg1, zero_smul, add_zero] at hlin
        exact (smul_eq_zero.mp hlin).resolve_right hψ
      intro i; fin_cases i <;> assumption
    · exact False.elim (hTψ_ne h0)
  exact ⟨hTψ, hstar_ne, hTψ_ne, hlind⟩

/-- Unconditional non-vacuity witness for `tbDiffOp_timeReversal_complex_eigenvalue`: the Table 1
row-1 even-parity resonant Siegert eigenstate on `tableOneConfig` (`lam₁ = tableOneLam₁`,
`E₁ = tableOneEnergy₁` with `E₁.im < 0`) is a genuine nonzero complex-energy eigenstate of
`tbDiffOp tableOneConfig` whose time-reversed partner `seqTimeReversal ψ` is linearly independent
with conjugate anti-resonant eigenvalue `star E₁`. -/
theorem tbDiffOp_timeReversal_complex_eigenvalue_nonvacuous :
    let tb := tableOneConfig
    let lam₁ := tableOneLam₁
    let E₁ := tableOneEnergy₁
    let C : ℂ := (tb.W₁ : ℂ) / ((tb.W : ℂ) * lam₁)
    let B : ℂ := C * lam₁
    let ψ : ℤ → ℂ := siegertAnsatz B 1 1 C lam₁
    tbDiffOp tb ψ = E₁ • ψ ∧ ψ ≠ 0 ∧ E₁.im < 0 ∧
      tbDiffOp tb (seqTimeReversal ψ) = star E₁ • seqTimeReversal ψ ∧
      star E₁ ≠ E₁ ∧ seqTimeReversal ψ ≠ 0 ∧ LinearIndependent ℂ ![ψ, seqTimeReversal ψ] := by
  dsimp only
  set C : ℂ := (tableOneConfig.W₁ : ℂ) / ((tableOneConfig.W : ℂ) * tableOneLam₁)
  set B : ℂ := C * tableOneLam₁
  set ψ : ℤ → ℂ := siegertAnsatz B 1 1 C tableOneLam₁
  obtain ⟨hlam_eq, _, hE_eq, hEff, hnorm, _⟩ := tableOneBenchmark_row1
  have hnorm_gt : 1 < ‖tableOneLam₁‖ := by nlinarith [norm_nonneg tableOneLam₁]
  have hlam_ne : tableOneLam₁ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hlam_im : 0 < tableOneLam₁.im := by
    rw [hlam_eq, resonanceRoot_im, tableOneConfig_v₀, tableOneConfig_w₁, tableOneConfig_theta]
    norm_num
  have hE_im : tableOneEnergy₁.im < 0 := by
    rw [← hE_eq]; exact (energyOfLambda_secondSheet_im tableOneConfig hnorm_gt).1.mpr hlam_im
  have hC : ((tableOneConfig.W₁ : ℂ) / (tableOneConfig.W : ℂ)) * 1 * tableOneLam₁⁻¹ = C := by
    simp only [C, tableOneConfig_W, Complex.ofReal_one, one_mul, mul_one, div_eq_mul_inv, inv_one]
  have hB : ((tableOneConfig.W₁ : ℂ) / (tableOneConfig.W : ℂ)) * 1 = B := by
    simp only [B, C, tableOneConfig_W, Complex.ofReal_one, div_one, one_mul, mul_one,
      div_mul_cancel₀ _ hlam_ne]
  have hconn := effectiveMatrix_imp_siegert_eq550 tableOneConfig 1 1 tableOneLam₁ hlam_ne
    (hE_eq.symm ▸ hEff)
  dsimp only at hconn
  rw [hC, hB] at hconn
  obtain ⟨hm1, h0, h1, h2⟩ := (siegertAnsatz_conn_iff tableOneConfig B 1 1 C tableOneLam₁
    hlam_ne).mpr hconn
  have hψ_eq : ψ = scatteringAnsatz 0 B 1 1 C tableOneLam₁ :=
    funext (siegertAnsatz_def B 1 1 C tableOneLam₁)
  have heig : tbDiffOp tableOneConfig ψ = tableOneEnergy₁ • ψ := by
    ext n
    rw [Pi.smul_apply, smul_eq_mul, ← hE_eq]
    rcases le_or_gt n (-2) with hle | hgt
    · rw [hψ_eq]
      exact scatteringAnsatz_eq_lead_le_neg_two tableOneConfig 0 B 1 1 C tableOneLam₁ hlam_ne hle
    · rcases le_or_gt 3 n with hge | hlt
      · rw [hψ_eq]
        exact scatteringAnsatz_eq_lead_three_le tableOneConfig 0 B 1 1 C tableOneLam₁ hlam_ne hge
      · have hcases : n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases hcases with rfl | rfl | rfl | rfl <;> assumption
  have hψ : ψ ≠ 0 := fun h ↦ (one_ne_zero (α := ℂ)) (by simpa [ψ] using congrFun h 0)
  exact ⟨heig, hψ, hE_im, tbDiffOp_timeReversal_complex_eigenvalue tableOneConfig heig hψ hE_im.ne⟩

/-- Concrete benchmark sanity check: `totalLatticeTimeReversal` commutes with
`tbHamiltonian TightBindingImpurity.tableOneBenchmark` and acts nontrivially on `lp.single 2 0 i`.
-/
theorem totalLatticeTimeReversal_comm_tableOneBenchmark_nonvacuous :
    let tb := TightBindingImpurity.tableOneBenchmark
    let ψ : TotalLattice := lp.single 2 0 Complex.I
    totalLatticeTimeReversal (tbHamiltonian tb ψ) =
      tbHamiltonian tb (totalLatticeTimeReversal ψ) ∧
      totalLatticeTimeReversal ψ = -ψ := by
  intro tb ψ
  refine ⟨totalLatticeTimeReversal_comm_tbHamiltonian tb ψ, ?_⟩
  ext n
  rw [totalLatticeTimeReversal_apply, lp.coeFn_neg, Pi.neg_apply]
  dsimp [ψ]
  rcases eq_or_ne n 0 with rfl | hn <;> simp [*]

end

end Papers.arxiv_2602_14105
