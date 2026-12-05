module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to the characteristic problem for the ultrahyperbolic equation",
   arXiv:2605.05839, https://arxiv.org/abs/2605.05839. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05839.SmoothnessAndId

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2605_05839.CharProblemExistence
import Papers.arxiv_2605_05839.CharProblemUniqueness
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Main Theorem: Smoothness, Well-Posedness, and Characteristic-Ray Asymptotics

This module packages the main results of Maxim N. Demchenko's `arXiv:2605.05839` (*Asymptotic
properties of solutions to the characteristic problem for the ultrahyperbolic equation*):
Theorem 1, its version for arbitrary continuous
representatives outside `{x_0 + y_0 = 0}`, full Section 1–2 well-posedness and $L^2$-norm
conservation bundled with Theorem 1, and a joint non-vacuity and non-vanishing witness for all
dimensions $d, n \ge 1$.

## Main declarations

- `Papers.arxiv_2605_05839.eqOn_multiPartialDeriv_of_eqOn`: agreement of classical multi-index
  partial derivatives on the open domain `(charHyperplane d n)ᶜ`.
- `ultrahyperbolic_char_asymptotics`: Theorem 1 for any solution $v$ with Schwartz initial data
  $v_0$.
- `Papers.arxiv_2605_05839.ultrahyperbolic_char_asymptotics_of_continuousOn`: Theorem 1 applied
  directly to any continuous representative `u'` of `v` on `(charHyperplane d n)ᶜ`.
- `Papers.arxiv_2605_05839.characteristic_problem_well_posed_asymptotics`: existence,
  uniqueness, $L^2$-norm conservation, smoothness, PDE, and ray asymptotics for Schwartz $v_0$.
- `Papers.arxiv_2605_05839.theorem1_nonempty_nonvanishing_witness`: constructive non-vacuity
  and non-vanishing asymptotic profile and ray-tail witness for every $d, n \ge 1$.

## Source correspondence

- `char-asymp-engout.tex` (`arXiv:2605.05839`):
  - Section 1 (`\label{eqn-psi}`, well-posedness and $L^2$ conservation,
    lines 62–106).
  - Section 2 (`\label{uv}`, Theorem 1 `\label{thm}`, lines 144–257).
  - Section 7 (`\label{IJK}`, completion of proof,
    lines 1140–1197).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_05839

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Derivative Agreement Outside `{x_0 + y_0 = 0}` and Characteristic Ray Non-Membership -/

private lemma eqOn_coordPartial_compl {d n : ℕ} {f g : Spacetime d n → ℂ}
    (i : Fin ((d + 1) + (n + 1))) (hfg : EqOn f g (charHyperplane d n)ᶜ) :
    EqOn (coordPartial i f) (coordPartial i g) (charHyperplane d n)ᶜ := fun z hz ↦ by
  have hU := isOpen_compl_charHyperplane d n
  rw [coordPartial_def, coordPartial_def, ← fderivWithin_of_isOpen hU hz,
    ← fderivWithin_of_isOpen hU hz, fderivWithin_congr' hfg hz]

private lemma eqOn_iterate_coordPartial_compl {d n : ℕ} {f g : Spacetime d n → ℂ}
    (i : Fin ((d + 1) + (n + 1))) (k : ℕ) (hfg : EqOn f g (charHyperplane d n)ᶜ) :
    EqOn ((coordPartial i)^[k] f) ((coordPartial i)^[k] g) (charHyperplane d n)ᶜ := by
  induction k with
  | zero => exact hfg
  | succ k ih =>
    intro z hz
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact eqOn_coordPartial_compl i ih hz

/-- Equality of functions on the open set `(charHyperplane d n)ᶜ` implies equality of all
classical multi-index partial derivatives `multiPartialDeriv β` on `(charHyperplane d n)ᶜ`. -/
theorem eqOn_multiPartialDeriv_of_eqOn {d n : ℕ} {f g : Spacetime d n → ℂ}
    (hfg : EqOn f g (charHyperplane d n)ᶜ) (β : MultiIndex ((d + 1) + (n + 1))) :
    EqOn (multiPartialDeriv β f) (multiPartialDeriv β g) (charHyperplane d n)ᶜ := by
  let m : ℕ := (d + 1) + (n + 1)
  have hfold : ∀ (r : ℕ) (emb : Fin r → Fin m),
      EqOn (Fin.foldr r (fun i h ↦ (coordPartial (emb i))^[β (emb i)] h) f)
        (Fin.foldr r (fun i h ↦ (coordPartial (emb i))^[β (emb i)] h) g)
        (charHyperplane d n)ᶜ := by
    intro r
    induction r with
    | zero =>
      intro emb
      simpa [Fin.foldr_zero] using hfg
    | succ r ih =>
      intro emb
      simp only [Fin.foldr_succ]
      exact eqOn_iterate_coordPartial_compl (emb 0) (β (emb 0)) (ih fun x ↦ emb x.succ)
  simpa [multiPartialDeriv_def] using hfold m id

private lemma charRay_mem_compl_charHyperplane {d n : ℕ}
    {X : SpaceX d} {Y : SpaceY n} {θ : SphereX d} {om : SphereY n}
    (hnt : headCoord θ.1 + headCoord om.1 ≠ 0) (hXY : headCoord X + headCoord Y = 0)
    {τ : ℝ} (hτ : 0 < τ) :
    charRay X Y θ om τ ∈ (charHyperplane d n)ᶜ := by
  rw [mem_compl_iff, mem_charHyperplane_iff, fstX_charRay, sndY_charRay, headCoord_add,
    headCoord_add, headCoord_smul, headCoord_smul]
  have hsum : (headCoord X + τ * headCoord θ.1) + (headCoord Y + τ * headCoord om.1) =
      (headCoord X + headCoord Y) + τ * (headCoord θ.1 + headCoord om.1) := by ring
  rw [hsum, hXY, zero_add]
  exact mul_ne_zero hτ.ne' hnt

/-! ### 2. Main Theorem (Theorem 1, Arbitrary Continuous Representative, and Well-Posedness) -/

/-- **Theorem 1** of
`arXiv:2605.05839`: for $d, n \ge 1$, Schwartz initial data
$v_0 \in \mathcal{S}(\mathbb{R}^{N+1}, \mathbb{C})$ ($N = d + n$), and any continuous
$L^2(\mathbb{R}^{N+1})$-valued solution $v$ of the characteristic ultrahyperbolic problem
(1.1)–(1.2) with $v|_{t=0} = v_0$, there exists a representative $u : \mathbb{R}^{N+2} \to
\mathbb{C}$ (unique among functions continuous outside $\{x_0 + y_0 = 0\}$) such that:
1. $u \in C^\infty(\mathbb{R}^{N+2} \setminus \{x_0 + y_0 = 0\})$;
2. $(\Delta_x - \Delta_y) u = 0$ classically everywhere outside $\{x_0 + y_0 = 0\}$;
3. $u(t + s, \overline{x}, t - s, \overline{y}) = v(t)(s, \overline{x}, \overline{y})$ for a.e.
   $(s, \overline{x}, \overline{y}) \in \mathbb{R}^{N+1}$ at every $t \ne 0$;
4. every representative $u'$ continuous on $\{x_0 + y_0 \ne 0\}$ agrees pointwise with $u$ on
   $\{x_0 + y_0 \ne 0\}$;
5. along every characteristic line $(x, y) = (X + \tau\theta, Y + \tau\omega)$ satisfying
   $\theta_0 + \omega_0 \ne 0$, $X_0 + Y_0 = 0$, $|X| + |Y| \le R$, and $\tau \ge \tau_0 > 0$,
   for every multi-index $\beta$,
   $|\partial^\beta u(x, y) - \tau^{-N/2} F^\beta(\theta, \omega, X\cdot\theta - Y\cdot\omega)|
   \le C \tau^{-(N+1)/2}$ with $C \ge 0$ independent of $X, Y, \tau$. -/
theorem ultrahyperbolic_char_asymptotics {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))}
    (hv : IsCharProblemSolution (v₀.toLp 2) v) :
    ∃ u : Spacetime d n → ℂ,
      ContDiffOn ℝ ∞ u (charHyperplane d n)ᶜ ∧
      (∀ z ∈ (charHyperplane d n)ᶜ,
        (∑ a : Fin (d + 1), (coordPartial (Fin.castAdd (n + 1) a))^[2] u z) -
          (∑ b : Fin (n + 1), (coordPartial (Fin.natAdd (d + 1) b))^[2] u z) = 0) ∧
      (∀ t : ℝ, t ≠ 0 → ∀ᵐ w : InitSpace d n ∂volume,
        u (charToSpacetime (mkChar t w)) = v t w) ∧
      (∀ u' : Spacetime d n → ℂ, ContinuousOn u' (charHyperplane d n)ᶜ →
        (∀ t : ℝ, t ≠ 0 → ∀ᵐ w : InitSpace d n ∂volume,
          u' (charToSpacetime (mkChar t w)) = v t w) →
        EqOn u' u (charHyperplane d n)ᶜ) ∧
      (∀ (β : MultiIndex ((d + 1) + (n + 1))) (θ : SphereX d) (om : SphereY n),
        headCoord θ.1 + headCoord om.1 ≠ 0 →
        ∀ (R τ₀ : ℝ), 0 < τ₀ → ∃ C : ℝ, 0 ≤ C ∧
          ∀ (X : SpaceX d) (Y : SpaceY n),
            headCoord X + headCoord Y = 0 → ‖X‖ + ‖Y‖ ≤ R → ∀ {τ : ℝ}, τ₀ ≤ τ →
              ‖multiPartialDeriv β u (charRay X Y θ om τ) -
                ((τ ^ (-((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                  asymptoticProfile (v₀ : InitSpace d n → ℂ) β θ om
                    (⟪X, θ.1⟫_ℝ - ⟪Y, om.1⟫_ℝ)‖ ≤
                C * τ ^ (-(((d + n + 1 : ℝ) / 2)))) := by
  obtain ⟨χTil, hχ⟩ := exists_isDyadicCutoff
  refine ⟨uSmooth (v₀ : InitSpace d n → ℂ) χTil, contDiffOn_uSmooth hd hn v₀ hχ,
    fun z hz ↦ ultrahyperbolic_uSmooth_eq_zero hd hn v₀ hχ hz,
    uSmooth_eq_charProblemSol hd hn v₀ hχ hv,
    fun u' hu'_cont hu'_eq ↦ eq_uSmooth_of_continuousOn hd hn v₀ hχ hv hu'_cont hu'_eq, ?_⟩
  intro β θ om hnt R τ₀ hτ₀
  obtain ⟨C, hC_nn, hC⟩ := dyadicConeIntegral_ray_asymptotic hd hn v₀ hχ β hnt
    (R := max 0 R) (le_max_left 0 R) hτ₀
  refine ⟨C, hC_nn, fun X Y hXY hR {τ} hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := hτ₀.trans_le hτ
  have hray_mem : charRay X Y θ om τ ∈ (charHyperplane d n)ᶜ :=
    charRay_mem_compl_charHyperplane hnt hXY hτ_pos
  have hderiv : multiPartialDeriv β (uSmooth (v₀ : InitSpace d n → ℂ) χTil)
      (charRay X Y θ om τ) =
      dyadicConeSeries (v₀ : InitSpace d n → ℂ) χTil β (charRay X Y θ om τ) :=
    eqOn_multiPartialDeriv_uSmooth hd hn v₀ hχ β hray_mem
  have hpow : ((τ ^ (-((d + n : ℝ) / 2)) : ℝ) : ℂ) =
      ((τ : ℂ) ^ ((-((d + n : ℝ) / 2) : ℝ) : ℂ)) :=
    Complex.ofReal_cpow hτ_pos.le _
  rw [hderiv, dyadicConeSeries_def, hpow]
  exact (hC X Y hXY (hR.trans (le_max_right 0 R)) hτ).2

/-- Theorem 1 applied directly to any function `u'` that is continuous on
`(charHyperplane d n)ᶜ` and represents `v` via $x_0 = t + s$, $y_0 = t - s$. -/
theorem ultrahyperbolic_char_asymptotics_of_continuousOn {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) {v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n))}
    (hv : IsCharProblemSolution (v₀.toLp 2) v) {u' : Spacetime d n → ℂ}
    (hu'_cont : ContinuousOn u' (charHyperplane d n)ᶜ)
    (hu'_eq : ∀ t : ℝ, t ≠ 0 → ∀ᵐ w : InitSpace d n ∂volume,
      u' (charToSpacetime (mkChar t w)) = v t w) :
    ContDiffOn ℝ ∞ u' (charHyperplane d n)ᶜ ∧
    (∀ z ∈ (charHyperplane d n)ᶜ,
      (∑ a : Fin (d + 1), (coordPartial (Fin.castAdd (n + 1) a))^[2] u' z) -
        (∑ b : Fin (n + 1), (coordPartial (Fin.natAdd (d + 1) b))^[2] u' z) = 0) ∧
    (∀ (β : MultiIndex ((d + 1) + (n + 1))) (θ : SphereX d) (om : SphereY n),
      headCoord θ.1 + headCoord om.1 ≠ 0 →
      ∀ (R τ₀ : ℝ), 0 < τ₀ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ (X : SpaceX d) (Y : SpaceY n),
          headCoord X + headCoord Y = 0 → ‖X‖ + ‖Y‖ ≤ R → ∀ {τ : ℝ}, τ₀ ≤ τ →
            ‖multiPartialDeriv β u' (charRay X Y θ om τ) -
              ((τ ^ (-((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                asymptoticProfile (v₀ : InitSpace d n → ℂ) β θ om
                  (⟪X, θ.1⟫_ℝ - ⟪Y, om.1⟫_ℝ)‖ ≤
              C * τ ^ (-(((d + n + 1 : ℝ) / 2)))) := by
  obtain ⟨u, hu_sm, hu_pde, _, hu_uniq, hu_asymp⟩ := ultrahyperbolic_char_asymptotics hd hn v₀ hv
  have hu'_eqOn : EqOn u' u (charHyperplane d n)ᶜ := hu_uniq u' hu'_cont hu'_eq
  refine ⟨hu_sm.congr hu'_eqOn, fun z hz ↦ ?_, ?_⟩
  · have hA : ∑ a : Fin (d + 1), (coordPartial (Fin.castAdd (n + 1) a))^[2] u' z =
        ∑ a : Fin (d + 1), (coordPartial (Fin.castAdd (n + 1) a))^[2] u z :=
      Finset.sum_congr rfl fun a _ ↦ eqOn_iterate_coordPartial_compl _ 2 hu'_eqOn hz
    have hB : ∑ b : Fin (n + 1), (coordPartial (Fin.natAdd (d + 1) b))^[2] u' z =
        ∑ b : Fin (n + 1), (coordPartial (Fin.natAdd (d + 1) b))^[2] u z :=
      Finset.sum_congr rfl fun b _ ↦ eqOn_iterate_coordPartial_compl _ 2 hu'_eqOn hz
    rw [hA, hB]
    exact hu_pde z hz
  · intro β θ om hnt R τ₀ hτ₀
    obtain ⟨C, hC_nn, hC⟩ := hu_asymp β θ om hnt R τ₀ hτ₀
    refine ⟨C, hC_nn, fun X Y hXY hR {τ} hτ ↦ ?_⟩
    have hray_mem : charRay X Y θ om τ ∈ (charHyperplane d n)ᶜ :=
      charRay_mem_compl_charHyperplane hnt hXY (hτ₀.trans_le hτ)
    rw [eqOn_multiPartialDeriv_of_eqOn hu'_eqOn β hray_mem]
    exact hC X Y hXY hR hτ

/-- Complete Section 1–2 well-posedness, $L^2$-norm conservation, classical regularity/PDE, and
Theorem 1 ray asymptotics for Schwartz initial data $v_0 \in \mathcal{S}(\mathbb{R}^{N+1},
\mathbb{C})$ with $d, n \ge 1$. -/
theorem characteristic_problem_well_posed_asymptotics {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (v₀ : 𝓢(InitSpace d n, ℂ)) :
    ∃ v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n)),
      IsCharProblemSolution (v₀.toLp 2) v ∧
      (∀ v' : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n)),
        IsCharProblemSolution (v₀.toLp 2) v' → v' = v) ∧
      (∀ t : ℝ, ‖v t‖ = ‖v₀.toLp 2‖) ∧
      ∃ u : Spacetime d n → ℂ,
        ContDiffOn ℝ ∞ u (charHyperplane d n)ᶜ ∧
        (∀ z ∈ (charHyperplane d n)ᶜ,
          (∑ a : Fin (d + 1), (coordPartial (Fin.castAdd (n + 1) a))^[2] u z) -
            (∑ b : Fin (n + 1), (coordPartial (Fin.natAdd (d + 1) b))^[2] u z) = 0) ∧
        (∀ t : ℝ, t ≠ 0 → ∀ᵐ w : InitSpace d n ∂volume,
          u (charToSpacetime (mkChar t w)) = v t w) ∧
        (∀ u' : Spacetime d n → ℂ, ContinuousOn u' (charHyperplane d n)ᶜ →
          (∀ t : ℝ, t ≠ 0 → ∀ᵐ w : InitSpace d n ∂volume,
            u' (charToSpacetime (mkChar t w)) = v t w) →
          EqOn u' u (charHyperplane d n)ᶜ) ∧
        (∀ (β : MultiIndex ((d + 1) + (n + 1))) (θ : SphereX d) (om : SphereY n),
          headCoord θ.1 + headCoord om.1 ≠ 0 →
          ∀ (R τ₀ : ℝ), 0 < τ₀ → ∃ C : ℝ, 0 ≤ C ∧
            ∀ (X : SpaceX d) (Y : SpaceY n),
              headCoord X + headCoord Y = 0 → ‖X‖ + ‖Y‖ ≤ R → ∀ {τ : ℝ}, τ₀ ≤ τ →
                ‖multiPartialDeriv β u (charRay X Y θ om τ) -
                  ((τ ^ (-((d + n : ℝ) / 2)) : ℝ) : ℂ) *
                    asymptoticProfile (v₀ : InitSpace d n → ℂ) β θ om
                      (⟪X, θ.1⟫_ℝ - ⟪Y, om.1⟫_ℝ)‖ ≤
                  C * τ ^ (-(((d + n + 1 : ℝ) / 2)))) := by
  let v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n)) := charProblemSol (v₀.toLp 2)
  have hv : IsCharProblemSolution (v₀.toLp 2) v :=
    isCharProblemSolution_charProblemSol (v₀.toLp 2)
  exact ⟨v, hv, fun _ hv' ↦ eq_charProblemSol_of_isCharProblemSolution hv',
    fun t ↦ norm_isCharProblemSolution hv t, ultrahyperbolic_char_asymptotics hd hn v₀ hv⟩

/-! ### 3. Joint Non-Vacuity and Non-Vanishing Ray-Tail Witness -/

private lemma dist_mkInit_scalar_eq {d n : ℕ} (s₁ s₂ : ℝ) :
    dist (mkInit s₁ (0 : BarX d) (0 : BarY n)) (mkInit s₂ (0 : BarX d) (0 : BarY n)) =
      |s₁ - s₂| := by
  rw [dist_eq_norm, sub_eq_add_neg, ← neg_one_smul ℝ (mkInit s₂ 0 0), ← mkInit_smul, ← mkInit_add]
  have hsq : ‖mkInit (s₁ + (-1) * s₂) (0 + (-1 : ℝ) • (0 : BarX d))
      (0 + (-1 : ℝ) • (0 : BarY n))‖ ^ 2 = (s₁ - s₂) ^ 2 := by
    rw [norm_sq_initSpace_eq, initS_mkInit, initBarX_mkInit, initBarY_mkInit]
    simp [sub_eq_add_neg]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]

private lemma tailCoords_single_zero {m : ℕ} :
    tailCoords (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) = 0 := by
  ext i
  simp [tailCoords_def]

/-- Constructive joint non-vacuity and non-vanishing asymptotic witness for Theorem 1: for every
$d, n \ge 1$, there exist nonzero Schwartz initial data $v_0 \in \mathcal{S}(\mathbb{R}^{N+1},
\mathbb{C})$, its unique solution $v$, its smooth representative $u$, transversal directions
$(\theta, \omega) \in S^d \times S^n$, and a threshold $\tau_1 \ge 1$ such that
$F^0(\theta, \omega, 0) \ne 0$ and $u(\tau\theta, \tau\omega) \ne 0$ for all $\tau \ge \tau_1$. -/
theorem theorem1_nonempty_nonvanishing_witness {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ (v₀ : 𝓢(InitSpace d n, ℂ)) (v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n)))
      (u : Spacetime d n → ℂ) (θ : SphereX d) (om : SphereY n) (τ₁ : ℝ),
      v₀ ≠ 0 ∧
      IsCharProblemSolution (v₀.toLp 2) v ∧
      ContDiffOn ℝ ∞ u (charHyperplane d n)ᶜ ∧
      (∀ z ∈ (charHyperplane d n)ᶜ,
        (∑ a : Fin (d + 1), (coordPartial (Fin.castAdd (n + 1) a))^[2] u z) -
          (∑ b : Fin (n + 1), (coordPartial (Fin.natAdd (d + 1) b))^[2] u z) = 0) ∧
      (∀ t : ℝ, t ≠ 0 → ∀ᵐ w : InitSpace d n ∂volume,
        u (charToSpacetime (mkChar t w)) = v t w) ∧
      headCoord θ.1 + headCoord om.1 ≠ 0 ∧
      asymptoticProfile (v₀ : InitSpace d n → ℂ) 0 θ om 0 ≠ 0 ∧
      1 ≤ τ₁ ∧
      (∀ {τ : ℝ}, τ₁ ≤ τ → u (charRay 0 0 θ om τ) ≠ 0) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℝ}, 1 ≤ τ →
        ‖u (charRay 0 0 θ om τ) -
          ((τ ^ (-((d + n : ℝ) / 2)) : ℝ) : ℂ) *
            asymptoticProfile (v₀ : InitSpace d n → ℂ) 0 θ om 0‖ ≤
          C * τ ^ (-(((d + n + 1 : ℝ) / 2)))) := by
  let q₀ : InitSpace d n := mkInit 2 (0 : BarX d) (0 : BarY n)
  let b : ContDiffBump q₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let η : 𝓢(InitSpace d n, ℂ) :=
    SchwartzMap.postcompCLM Complex.ofRealCLM (b.hasCompactSupport.toSchwartzMap b.contDiff)
  let v₀ : 𝓢(InitSpace d n, ℂ) :=
    (2⁻¹ : ℂ) • 𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (initFreqEquiv d n).symm η)
  have hη_apply : ∀ q : InitSpace d n, η q = (b q : ℂ) := fun q ↦ by
    simp [η, SchwartzMap.postcompCLM_apply, HasCompactSupport.toSchwartzMap_toFun]
  have hfou_v₀ : ∀ q : InitSpace d n, initFourierSchwartz v₀ q = (b q : ℂ) := fun q ↦ by
    rw [initFourierSchwartz_eq_two_mul_fourier, ← SchwartzMap.fourier_coe]
    dsimp [v₀]
    rw [FourierTransform.fourier_smul, FourierTransform.fourier_fourierInv_eq,
      smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ two_ne_zero, one_mul, hη_apply]
  have hbq₀ : b q₀ = 1 :=
    b.one_of_mem_closedBall (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ b.rIn))
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hval := hfou_v₀ q₀
    rw [h0, initFourierSchwartz_eq_two_mul_fourier] at hval
    have hzero : 𝓕 (⇑(0 : 𝓢(InitSpace d n, ℂ))) (initFreqEquiv d n q₀) = 0 := by
      rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_zero]
      rfl
    rw [hzero, mul_zero, hbq₀, Complex.ofReal_one] at hval
    exact zero_ne_one hval
  let v : ℝ → Lp ℂ 2 (volume : Measure (InitSpace d n)) := charProblemSol (v₀.toLp 2)
  have hv : IsCharProblemSolution (v₀.toLp 2) v :=
    isCharProblemSolution_charProblemSol (v₀.toLp 2)
  obtain ⟨u, hu_sm, hu_pde, hu_eq, _, hu_asymp⟩ := ultrahyperbolic_char_asymptotics hd hn v₀ hv
  let θ : SphereX d := ⟨EuclideanSpace.single 0 (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr (by rw [PiLp.norm_single, norm_one])⟩
  let om : SphereY n := ⟨EuclideanSpace.single 0 (1 : ℝ),
    mem_sphere_zero_iff_norm.mpr (by rw [PiLp.norm_single, norm_one])⟩
  have hθ_head : headCoord θ.1 = 1 := by simp [θ, headCoord_def]
  have hom_head : headCoord om.1 = 1 := by simp [om, headCoord_def]
  have hnt : headCoord θ.1 + headCoord om.1 ≠ 0 := by rw [hθ_head, hom_head]; norm_num
  have hθ_tail : tailCoords θ.1 = 0 := tailCoords_single_zero
  have hom_tail : tailCoords om.1 = 0 := tailCoords_single_zero
  let cPhase : ℂ :=
    Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) /
      ((2 * (2 * Real.pi) ^ (((d + n : ℝ) / 2) + 1) : ℝ) : ℂ)
  have hcPhase_ne : cPhase ≠ 0 := by
    refine div_ne_zero (Complex.exp_ne_zero _) ?_
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * (2 * Real.pi) ^ (((d + n : ℝ) / 2) + 1)).ne'
  let g : ℝ → ℝ := fun r ↦ |r| ^ ((d + n : ℝ) / 2) * b (mkInit (2 * r) 0 0)
  have hb_nonpos : ∀ {r : ℝ}, r ≤ 0 → b (mkInit (2 * r) 0 0) = 0 := fun {r} hr ↦ by
    by_contra hne
    have hmem : mkInit (2 * r) 0 0 ∈ Function.support (b : InitSpace d n → ℝ) := hne
    rw [b.support_eq, mem_ball, dist_mkInit_scalar_eq] at hmem
    change |2 * r - 2| < (1 : ℝ) at hmem
    have hneg : 2 * r - 2 ≤ -2 := by linarith
    have habs : 2 ≤ |2 * r - 2| := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  have hg_cont : Continuous g := by
    have hmap : Continuous (fun r : ℝ ↦ mkInit (2 * r) (0 : BarX d) (0 : BarY n)) := by
      have heq : (fun r : ℝ ↦ mkInit (2 * r) (0 : BarX d) (0 : BarY n)) =
          fun r ↦ (2 * r) • mkInit 1 (0 : BarX d) (0 : BarY n) := by
        ext r; rw [← mkInit_smul]; simp
      rw [heq]
      exact (continuous_const.mul continuous_id).smul continuous_const
    exact (continuous_abs.rpow_const fun _ ↦ Or.inr (by positivity)).mul
      (b.continuous.comp hmap)
  have hg_cpt : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2)) ?_
    intro r hr
    by_contra hnot
    have hnotin_ball : mkInit (2 * r) (0 : BarX d) (0 : BarY n) ∉ Function.support b := by
      rw [b.support_eq, mem_ball, dist_mkInit_scalar_eq]
      change ¬ |2 * r - 2| < (1 : ℝ)
      rw [not_lt]
      rcases lt_or_ge r (-2) with hlt | hge
      · have : 6 ≤ |2 * r - 2| := by rw [abs_of_nonpos (by linarith)]; linarith
        linarith
      · have hgt : 2 < r := by
          by_contra hle; exact hnot ⟨hge, not_lt.mp hle⟩
        have : 2 ≤ |2 * r - 2| := by rw [abs_of_nonneg (by linarith)]; linarith
        linarith
    have h0 : b (mkInit (2 * r) 0 0) = 0 := Function.notMem_support.mp hnotin_ball
    exact hr (by simp [g, h0])
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_cpt
  have hF₀_eq : asymptoticProfile (v₀ : InitSpace d n → ℂ) 0 θ om 0 =
      2 * cPhase * ((∫ r : ℝ, g r : ℝ) : ℂ) := by
    have hcoeff : ((|headCoord θ.1 + headCoord om.1| : ℝ) : ℂ) = 2 := by
      rw [hθ_head, hom_head]; norm_num
    have hint_eq : ∀ r : ℝ,
        Complex.exp (Complex.I * ((r * 0 : ℝ) : ℂ)) * asymptoticKernel d n 0 r *
          initFourier (v₀ : InitSpace d n → ℂ) (r * (headCoord θ.1 + headCoord om.1))
            (r • tailCoords θ.1) (r • tailCoords om.1) =
        cPhase * ((g r : ℝ) : ℂ) := fun r ↦ by
      simp only [hθ_head, hom_head, hθ_tail, hom_tail, smul_zero, mul_zero, Complex.ofReal_zero,
        Complex.exp_zero, one_mul]
      rw [initFourier_eq_initFourierSchwartz, hfou_v₀, show r * (1 + 1) = 2 * r by ring]
      rcases le_or_gt r 0 with hr_le | hr_pos
      · simp [g, hb_nonpos hr_le]
      · have hsgn : (SignType.sign r : ℝ) = 1 := by simp [sign_pos hr_pos]
        rw [asymptoticKernel_def, hsgn]
        simp only [MultiIndex.degree_zero, pow_zero, mul_one, Nat.cast_zero, add_zero, one_mul]
        dsimp [cPhase, g]
        push_cast
        ring
    have hcomm : ∫ r : ℝ, (g r : ℂ) = ((∫ r : ℝ, g r : ℝ) : ℂ) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hg_int
    rw [asymptoticProfile_def, symbolPoly_zero, one_mul, hcoeff,
      integral_congr_ae (Eventually.of_forall hint_eq), integral_const_mul, hcomm]
    ring
  have hg_nn : 0 ≤ g := fun r ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg r) _) b.nonneg
  have hg_one : g 1 ≠ 0 := by
    have h1 : mkInit (2 * (1 : ℝ)) (0 : BarX d) (0 : BarY n) = q₀ := by simp [q₀]
    simp only [g, abs_one, Real.one_rpow, one_mul, h1, hbq₀, ne_eq, one_ne_zero, not_false_eq_true]
  have hg_int_pos : 0 < ∫ r : ℝ, g r :=
    hg_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hg_cpt hg_nn hg_one
  have hF₀_ne : asymptoticProfile (v₀ : InitSpace d n → ℂ) 0 θ om 0 ≠ 0 := by
    rw [hF₀_eq]
    refine mul_ne_zero (mul_ne_zero two_ne_zero hcPhase_ne) ?_
    exact_mod_cast hg_int_pos.ne'
  obtain ⟨C, hC_nn, hC⟩ := hu_asymp 0 θ om hnt 0 1 zero_lt_one
  have hC_ray : ∀ {τ : ℝ}, 1 ≤ τ →
      ‖u (charRay 0 0 θ om τ) -
        ((τ ^ (-((d + n : ℝ) / 2)) : ℝ) : ℂ) *
          asymptoticProfile (v₀ : InitSpace d n → ℂ) 0 θ om 0‖ ≤
        C * τ ^ (-(((d + n + 1 : ℝ) / 2))) := fun {τ} hτ ↦ by
    have h00 := hC 0 0 (by simp) (by simp) hτ
    simpa [multiPartialDeriv_zero] using h00
  let F₀ : ℂ := asymptoticProfile (v₀ : InitSpace d n → ℂ) 0 θ om 0
  have hF₀_norm_pos : 0 < ‖F₀‖ := norm_pos_iff.mpr hF₀_ne
  let τ₁ : ℝ := max 1 ((2 * C / ‖F₀‖) ^ 2 + 1)
  have hτ₁_ge : 1 ≤ τ₁ := le_max_left _ _
  refine ⟨v₀, v, u, θ, om, τ₁, hv₀_ne, hv, hu_sm, hu_pde, hu_eq, hnt, hF₀_ne, hτ₁_ge, ?_,
    C, hC_nn, hC_ray⟩
  intro τ hτ
  have h1τ : 1 ≤ τ := hτ₁_ge.trans hτ
  have hτ_pos : 0 < τ := zero_lt_one.trans_le h1τ
  have hsq_lt : (2 * C / ‖F₀‖) ^ 2 < τ := by
    have h2 : (2 * C / ‖F₀‖) ^ 2 + 1 ≤ τ := (le_max_right _ _).trans hτ
    linarith
  have hsqrt_gt : 2 * C / ‖F₀‖ < τ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.lt_sqrt (by positivity)]
    exact hsq_lt
  have hC_lt : C < (‖F₀‖ / 2) * τ ^ (1 / 2 : ℝ) := by
    have h1 : 2 * C < τ ^ (1 / 2 : ℝ) * ‖F₀‖ := (div_lt_iff₀ hF₀_norm_pos).mp hsqrt_gt
    linarith
  have hE_pos : 0 < τ ^ (-(((d + n + 1 : ℝ) / 2))) := Real.rpow_pos_of_pos hτ_pos _
  have hpow_split : τ ^ (1 / 2 : ℝ) * τ ^ (-(((d + n + 1 : ℝ) / 2))) =
      τ ^ (-((d + n : ℝ) / 2)) := by
    rw [← Real.rpow_add hτ_pos]
    congr 1
    ring
  have hrem_lt : C * τ ^ (-(((d + n + 1 : ℝ) / 2))) <
      (1 / 2) * (τ ^ (-((d + n : ℝ) / 2)) * ‖F₀‖) := by
    calc C * τ ^ (-(((d + n + 1 : ℝ) / 2)))
        < ((‖F₀‖ / 2) * τ ^ (1 / 2 : ℝ)) * τ ^ (-(((d + n + 1 : ℝ) / 2))) :=
          mul_lt_mul_of_pos_right hC_lt hE_pos
      _ = (1 / 2) * ((τ ^ (1 / 2 : ℝ) * τ ^ (-(((d + n + 1 : ℝ) / 2)))) * ‖F₀‖) := by ring
      _ = (1 / 2) * (τ ^ (-((d + n : ℝ) / 2)) * ‖F₀‖) := by rw [hpow_split]
  have hlead_norm : ‖((τ ^ (-((d + n : ℝ) / 2)) : ℝ) : ℂ) * F₀‖ =
      τ ^ (-((d + n : ℝ) / 2)) * ‖F₀‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hτ_pos.le _)]
  have hrev : ‖((τ ^ (-((d + n : ℝ) / 2)) : ℝ) : ℂ) * F₀‖ - ‖u (charRay 0 0 θ om τ)‖ ≤
      ‖u (charRay 0 0 θ om τ) - ((τ ^ (-((d + n : ℝ) / 2)) : ℝ) : ℂ) * F₀‖ := by
    rw [norm_sub_rev]
    exact norm_sub_norm_le _ _
  have hu_pos : 0 < ‖u (charRay 0 0 θ om τ)‖ := by
    have hlead_pos : 0 < τ ^ (-((d + n : ℝ) / 2)) * ‖F₀‖ :=
      mul_pos (Real.rpow_pos_of_pos hτ_pos _) hF₀_norm_pos
    have hbd := hrev.trans (hC_ray h1τ)
    rw [hlead_norm] at hbd
    linarith
  exact norm_pos_iff.mp hu_pos

end Papers.arxiv_2605_05839

end
