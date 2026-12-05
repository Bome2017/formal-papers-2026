module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Berenstein, Upamanyu Moitra, "Analytic Bootstrap Solution for Quantum Mechanics on a Circle",
arXiv:2610.36031 (v1), https://arxiv.org/abs/2610.36031. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2610_36031.CosinePotential

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Joint Complex Analyticity and Perturbation Scaling for the Cosine Potential Bootstrap

Formalization of energy non-resonance criteria, joint complex analyticity in `(\lambda, E)` on
non-resonant polydiscs for the continued-fraction moment `t_1`, all higher bootstrap Fourier
moments `t_k`, and the convergent `(2\pi J)^2` series, together with linear perturbative response
at `\lambda = 0` and `t_n = O(\lambda^n)` perturbation bounds under standard Lean axioms.

## Main declarations

* `CircleSchrodinger.cosineCFDen_ne_zero_iff`, `CircleSchrodinger.nonresonant_of_im_ne_zero`,
  `CircleSchrodinger.nonresonant_of_nonpos_real`: characterization of nonvanishing partial
  denominators by energy non-resonance `n^2 \ne 8 E_0` and sufficient conditions off `(0, \infty)`.
* `CircleSchrodinger.cosineBootstrapMomentOne`, `CircleSchrodinger.cosineBootstrapRatio`,
  `CircleSchrodinger.cosineBootstrapMoment`, `CircleSchrodinger.cosineBootstrapMomentOne_zero_left`,
  `CircleSchrodinger.cosineBootstrapMoment_basic`: complex-plane continued-fraction limit `t_1`,
  asymptotic Miller ratios `r_n`, and minimal even bootstrap moments `t_k`.
* `CircleSchrodinger.exists_polydisc_analytic_cosineBootstrap`,
  `CircleSchrodinger.analyticAt_cosineBootstrapMoment_of_nonresonant`,
  `CircleSchrodinger.hasDerivAt_cosineBootstrapMomentOne_zero`: polydisc uniform convergence, joint
  complex analyticity, linear response `\partial_\lambda t_1(0, E_0) = 4 / (1 - 8 E_0)`, and
  `O(\lambda^n)` scaling.
* `CircleSchrodinger.cosineBootstrapCurrentSq`,
  `CircleSchrodinger.cosineBootstrapCurrentSq_zero_left`,
  `CircleSchrodinger.exists_polydisc_analytic_cosineBootstrapCurrentSq`,
  `CircleSchrodinger.analyticAt_cosineBootstrapCurrentSq_of_nonresonant`: complex `(2\pi J)^2`
  bootstrap series, uniform convergence, and joint complex analyticity on non-resonant polydiscs.

## Source correspondence

- `arXiv:2610.36031v1`, Abstract (lines 60–64), Section 3 (lines 240–252), Outlook (lines 269–271):
  - Lines 62, 243, 251, 270: `cosineCFDen_ne_zero_iff`, `cosineBootstrapMomentOne`,
    `cosineBootstrapRatio`, `cosineBootstrapMoment`, `exists_polydisc_analytic_cosineBootstrap`,
    `analyticAt_cosineBootstrapMoment_of_nonresonant`, `hasDerivAt_cosineBootstrapMomentOne_zero`.
  - Eq. `(248)` and line 250: `cosineBootstrapCurrentSq`,
    `cosineBootstrapCurrentSq_zero_left`, `exists_polydisc_analytic_cosineBootstrapCurrentSq`,
    `analyticAt_cosineBootstrapCurrentSq_of_nonresonant`.

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval Real Topology

namespace Papers.arxiv_2610_36031

namespace CircleSchrodinger

/-! ### 1. Energy Non-Resonance and Complex Bootstrap Moments -/

/-- Characterization of nonvanishing partial denominators `∀ m, cosineCFDen E₀ m ≠ 0` by
energy non-resonance `∀ n ≥ 1, n^2 ≠ 8 * E₀`. -/
theorem cosineCFDen_ne_zero_iff (E₀ : ℂ) :
    (∀ m : ℕ, cosineCFDen E₀ m ≠ 0) ↔ ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * E₀ := by
  constructor
  · intro h n hn heq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    apply h m
    rw [cosineCFDen_apply]
    push_cast at heq ⊢
    linear_combination ((m : ℂ) + 1) * heq
  · intro h m hm0
    have hn : 1 ≤ m + 1 := by omega
    apply h (m + 1) hn
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by
      have hc : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [hc, Complex.ofReal_ne_zero]; positivity
    rw [cosineCFDen_apply] at hm0
    push_cast
    exact mul_left_cancel₀ hm1 (by linear_combination hm0)

/-- Any complex energy `E₀` outside the real axis (`E₀.im ≠ 0`) is non-resonant. -/
theorem nonresonant_of_im_ne_zero {E₀ : ℂ} (hE₀ : E₀.im ≠ 0) :
    ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * E₀ := by
  intro n _ heq
  have him := congrArg Complex.im heq
  have hlhs : ((n : ℂ) ^ 2).im = 0 := by
    have hc : (n : ℂ) ^ 2 = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.ofReal_im]
  have hrhs : (8 * E₀).im = 8 * E₀.im := by simp
  rw [hlhs, hrhs] at him
  exact hE₀ (by linarith)

/-- Any nonpositive real energy `E₀ ≤ 0` is non-resonant. -/
theorem nonresonant_of_nonpos_real {E₀ : ℝ} (hE₀ : E₀ ≤ 0) :
    ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * (E₀ : ℂ) := by
  intro n hn heq
  have hre : (n : ℝ) ^ 2 = 8 * E₀ :=
    Complex.ofReal_injective (by push_cast; exact heq)
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

/-- Continued-fraction limit `t_1(λ, E)` on `ℂ × ℂ`. -/
noncomputable def cosineBootstrapMomentOne (p : ℂ × ℂ) : ℂ :=
  limUnder atTop (cosineContFract p.1 p.2).convs

/-- Definitional unfolding of `CircleSchrodinger.cosineBootstrapMomentOne`. -/
theorem cosineBootstrapMomentOne_def (p : ℂ × ℂ) :
    cosineBootstrapMomentOne p = limUnder atTop (cosineContFract p.1 p.2).convs := by rfl

/-- Pointwise evaluation of `CircleSchrodinger.cosineBootstrapMomentOne`. -/
@[simp, grind =]
theorem cosineBootstrapMomentOne_apply (p : ℂ × ℂ) :
    cosineBootstrapMomentOne p = limUnder atTop (cosineContFract p.1 p.2).convs := by rfl

/-- Asymptotic Miller ratio `r_n(λ, E) = lim_{D → ∞} millerRatio λ E D n` on `ℂ × ℂ`. -/
noncomputable def cosineBootstrapRatio (p : ℂ × ℂ) (n : ℕ) : ℂ :=
  limUnder atTop (fun D ↦ millerRatio p.1 p.2 D n)

/-- Definitional unfolding of `CircleSchrodinger.cosineBootstrapRatio`. -/
theorem cosineBootstrapRatio_def (p : ℂ × ℂ) (n : ℕ) :
    cosineBootstrapRatio p n = limUnder atTop (fun D ↦ millerRatio p.1 p.2 D n) := by rfl

/-- Pointwise evaluation of `CircleSchrodinger.cosineBootstrapRatio`. -/
@[simp, grind =]
theorem cosineBootstrapRatio_apply (p : ℂ × ℂ) (n : ℕ) :
    cosineBootstrapRatio p n = limUnder atTop (fun D ↦ millerRatio p.1 p.2 D n) := by rfl

/-- Minimal even bootstrap moment sequence `t_k(λ, E) = ∏_{j < |k|} r_j(λ, E)` on `ℂ × ℂ`. -/
noncomputable def cosineBootstrapMoment (p : ℂ × ℂ) (k : ℤ) : ℂ :=
  ∏ j ∈ Finset.range k.natAbs, cosineBootstrapRatio p j

/-- Definitional unfolding of `CircleSchrodinger.cosineBootstrapMoment`. -/
theorem cosineBootstrapMoment_def (p : ℂ × ℂ) (k : ℤ) :
    cosineBootstrapMoment p k = ∏ j ∈ Finset.range k.natAbs, cosineBootstrapRatio p j := by rfl

/-- Pointwise evaluation of `CircleSchrodinger.cosineBootstrapMoment`. -/
@[simp, grind =]
theorem cosineBootstrapMoment_apply (p : ℂ × ℂ) (k : ℤ) :
    cosineBootstrapMoment p k = ∏ j ∈ Finset.range k.natAbs, cosineBootstrapRatio p j := by rfl

/-- Vanishing of `cosineBootstrapMomentOne` at `λ = 0` for all `E : ℂ`. -/
theorem cosineBootstrapMomentOne_zero_left (E : ℂ) :
    cosineBootstrapMomentOne (0, E) = 0 := by
  rw [cosineBootstrapMomentOne_apply]
  have hc : (cosineContFract 0 E).convs = fun _ ↦ 0 := funext (cosineContFract_zero_convs E)
  rw [hc]
  exact tendsto_const_nhds.limUnder_eq

/-- Basic symmetry and free-particle values of `cosineBootstrapMoment`. -/
theorem cosineBootstrapMoment_basic (p : ℂ × ℂ) (E : ℂ) (k : ℤ) :
    cosineBootstrapMoment p 0 = 1 ∧
      cosineBootstrapMoment p (-k) = cosineBootstrapMoment p k ∧
      (k ≠ 0 → cosineBootstrapMoment (0, E) k = 0) := by
  refine ⟨by simp, by simp, fun hk ↦ ?_⟩
  rw [cosineBootstrapMoment_apply]
  have hr0 : cosineBootstrapRatio (0, E) 0 = 0 := by
    rw [cosineBootstrapRatio_apply]
    simp only [millerRatio_zero_left]
    exact tendsto_const_nhds.limUnder_eq
  exact Finset.prod_eq_zero (Finset.mem_range.mpr (Int.natAbs_pos.mpr hk)) hr0

/-! ### 2. Polydisc Uniform Convergence, Joint Analyticity, and Perturbation Scaling -/

private lemma exists_uniform_den_lower_bound {E₀ : ℂ}
    (hE₀ : ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * E₀) :
    ∃ η > 0, ∃ ε > 0, ∀ E ∈ Metric.ball E₀ ε, ∀ m : ℕ,
      η * ((m : ℝ) + 1) ≤ ‖cosineCFDen E m‖ := by
  let q : ℂ → ℕ → ℂ := fun E m ↦ ((m : ℂ) + 1) ^ 2 - 8 * E
  have hq0_ne : ∀ m : ℕ, q E₀ m ≠ 0 := by
    intro m hm
    apply hE₀ (m + 1) (by omega)
    push_cast
    linear_combination hm
  set N₀ : ℕ := Nat.ceil (8 * ‖E₀‖ + 2)
  have hne_range : (Finset.range (N₀ + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  set c₀ : ℝ := min 2 ((Finset.range (N₀ + 1)).inf' hne_range fun m ↦ ‖q E₀ m‖)
  have hc₀_pos : 0 < c₀ := by
    refine lt_min (by norm_num) ?_
    exact (Finset.lt_inf'_iff hne_range).mpr fun m _ ↦ norm_pos_iff.mpr (hq0_ne m)
  have hq0_ge : ∀ m : ℕ, c₀ ≤ ‖q E₀ m‖ := by
    intro m
    rcases le_or_gt m N₀ with hm | hm
    · exact (min_le_right _ _).trans
        (Finset.inf'_le (fun k ↦ ‖q E₀ k‖) (Finset.mem_range.mpr (by omega)))
    · have hm_ge : 8 * ‖E₀‖ + 2 ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hm.le)
      set x : ℝ := (m : ℝ) + 1
      have hx1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have htri : ‖(x : ℂ) ^ 2‖ - ‖8 * E₀‖ ≤ ‖(x : ℂ) ^ 2 - 8 * E₀‖ := norm_sub_norm_le _ _
      have hnx : ‖(x : ℂ) ^ 2‖ = x ^ 2 := by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hn8 : ‖8 * E₀‖ = 8 * ‖E₀‖ := by rw [norm_mul, norm_ofNat]
      have hq_eq : q E₀ m = (x : ℂ) ^ 2 - 8 * E₀ := by dsimp [q, x]; push_cast; ring
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have h2 : (2 : ℝ) ≤ ‖q E₀ m‖ := by rw [hq_eq]; linarith
      exact (min_le_left _ _).trans h2
  refine ⟨c₀ / 2, by positivity, c₀ / 16, by positivity, fun E hE m ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hE
  have hdiff : q E₀ m - q E m = 8 * (E - E₀) := by dsimp [q]; ring
  have htri : ‖q E₀ m‖ - ‖8 * (E - E₀)‖ ≤ ‖q E m‖ := by
    have h1 := norm_sub_norm_le (q E₀ m) (8 * (E - E₀))
    have h2 : q E₀ m - 8 * (E - E₀) = q E m := by linear_combination -hdiff
    rwa [h2] at h1
  have hn8 : ‖8 * (E - E₀)‖ = 8 * ‖E - E₀‖ := by rw [norm_mul, norm_ofNat]
  have hqE_ge : c₀ / 2 ≤ ‖q E m‖ := by linarith [hq0_ge m]
  have hfac : cosineCFDen E m = ((m : ℂ) + 1) * q E m := by
    rw [cosineCFDen_apply]; dsimp [q]; ring
  have hnm1 : ‖((m : ℂ) + 1)‖ = (m : ℝ) + 1 := by
    have hc : ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hfac, norm_mul, hnm1, mul_comm ((m : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_right hqE_ge (by positivity)

private lemma millerRatio_polydisc_estimates {E₀ : ℂ} {η ε : ℝ} (hη : 0 < η)
    (hden_lb : ∀ E ∈ Metric.ball E₀ ε, ∀ m : ℕ, η * ((m : ℝ) + 1) ≤ ‖cosineCFDen E m‖) :
    let U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) (η / 32) ×ˢ Metric.ball E₀ ε
    (∀ p ∈ U, ∀ D n : ℕ,
      ‖millerRatio p.1 p.2 D n‖ ≤ (16 / η) * ‖p.1‖ ∧
        ‖millerRatio p.1 p.2 D n‖ ≤ 1 / 2 ∧
        (n < D →
          (η / 2) * ((n : ℝ) + 1) ≤
            ‖cosineCFDen p.2 n - 4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1)‖)) ∧
    (∀ D n : ℕ, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ millerRatio p.1 p.2 D n) U) ∧
    (∀ p ∈ U, ∀ {n D₁ D₂ : ℕ}, n ≤ D₁ → D₁ ≤ D₂ →
      ‖millerRatio p.1 p.2 D₁ n - millerRatio p.1 p.2 D₂ n‖ ≤ (1 / 2 : ℝ) ^ (D₁ - n)) := by
  intro U
  have h1 : ∀ p ∈ U, ∀ D n : ℕ,
      ‖millerRatio p.1 p.2 D n‖ ≤ (16 / η) * ‖p.1‖ ∧
        ‖millerRatio p.1 p.2 D n‖ ≤ 1 / 2 ∧
        (n < D →
          (η / 2) * ((n : ℝ) + 1) ≤
            ‖cosineCFDen p.2 n -
              4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1)‖) := by
    intro p hp D n
    have hp1 : ‖p.1‖ < η / 32 := by simpa [Metric.mem_ball] using hp.1
    have hp2 : p.2 ∈ Metric.ball E₀ ε := hp.2
    rcases le_or_gt D n with hle | hlt
    · rw [millerRatio_of_le p.1 p.2 hle, norm_zero]
      exact ⟨by positivity, by norm_num, fun h ↦ absurd h (not_lt.mpr hle)⟩
    · obtain ⟨k, hk⟩ : ∃ k, D - n = k := ⟨D - n, rfl⟩
      induction k generalizing n with
      | zero => omega
      | succ k ih =>
        have hlt' : n < D := by omega
        have hnext : ‖millerRatio p.1 p.2 D (n + 1)‖ ≤ 1 / 2 := by
          rcases le_or_gt D (n + 1) with hle1 | hlt1
          · rw [millerRatio_of_le p.1 p.2 hle1, norm_zero]; norm_num
          · exact (ih (n + 1) hlt1 (by omega)).2.1
        have h2n3 : ‖4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1)‖ ≤
            (η / 2) * ((n : ℝ) + 1) := by
          rw [norm_mul, norm_mul, norm_mul, norm_ofNat]
          have hc : (2 * (n : ℂ) + 3) = ((2 * (n : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
          rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hlin : 2 * (n : ℝ) + 3 ≤ 3 * ((n : ℝ) + 1) := by linarith
          have hprod : 4 * (2 * (n : ℝ) + 3) * ‖p.1‖ ≤ (3 * η / 8) * ((n : ℝ) + 1) := by
            nlinarith [norm_nonneg p.1]
          calc 4 * (2 * (n : ℝ) + 3) * ‖p.1‖ * ‖millerRatio p.1 p.2 D (n + 1)‖
              ≤ ((3 * η / 8) * ((n : ℝ) + 1)) * (1 / 2) :=
                mul_le_mul hprod hnext (norm_nonneg _) (by positivity)
            _ ≤ (η / 2) * ((n : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hden_ge : (η / 2) * ((n : ℝ) + 1) ≤
            ‖cosineCFDen p.2 n -
              4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1)‖ := by
          have htri := norm_sub_norm_le (cosineCFDen p.2 n)
            (4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1))
          have hlb := hden_lb p.2 hp2 n
          linarith
        have hnum_ub : ‖4 * (2 * (n : ℂ) + 1) * p.1‖ ≤ 8 * ((n : ℝ) + 1) * ‖p.1‖ := by
          rw [norm_mul, norm_mul, norm_ofNat]
          have hc : (2 * (n : ℂ) + 1) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
          rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          nlinarith [norm_nonneg p.1]
        have hden_pos : 0 < (η / 2) * ((n : ℝ) + 1) := by positivity
        have hrat_ub : ‖millerRatio p.1 p.2 D n‖ ≤ (16 / η) * ‖p.1‖ := by
          rw [millerRatio_of_lt p.1 p.2 hlt', norm_div]
          calc ‖4 * (2 * (n : ℂ) + 1) * p.1‖ /
                ‖cosineCFDen p.2 n -
                  4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1)‖
              ≤ (8 * ((n : ℝ) + 1) * ‖p.1‖) / ((η / 2) * ((n : ℝ) + 1)) :=
                div_le_div₀ (by positivity) hnum_ub hden_pos hden_ge
            _ = (16 / η) * ‖p.1‖ := by
                have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
                field_simp [hη.ne', hn1_ne]
                ring
        have hhalf : (16 / η) * ‖p.1‖ ≤ 1 / 2 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hη]
          linarith
        exact ⟨hrat_ub, hrat_ub.trans hhalf, fun _ ↦ hden_ge⟩
  refine ⟨h1, ?_, ?_⟩
  · intro D n
    rcases le_or_gt D n with hle | hlt
    · have hc : (fun p : ℂ × ℂ ↦ millerRatio p.1 p.2 D n) = fun _ ↦ 0 :=
        funext fun p ↦ millerRatio_of_le p.1 p.2 hle
      rw [hc]
      exact differentiableOn_const 0
    · obtain ⟨k, hk⟩ : ∃ k, D - n = k := ⟨D - n, rfl⟩
      induction k generalizing n with
      | zero => omega
      | succ k ih =>
        have hlt' : n < D := by omega
        have hd_next : DifferentiableOn ℂ
            (fun p : ℂ × ℂ ↦ millerRatio p.1 p.2 D (n + 1)) U := by
          rcases le_or_gt D (n + 1) with hle1 | hlt1
          · have hc : (fun p : ℂ × ℂ ↦ millerRatio p.1 p.2 D (n + 1)) = fun _ ↦ 0 :=
              funext fun p ↦ millerRatio_of_le p.1 p.2 hle1
            rw [hc]; exact differentiableOn_const 0
          · exact ih (n + 1) hlt1 (by omega)
        have hfn : (fun p : ℂ × ℂ ↦ millerRatio p.1 p.2 D n) =
            (fun p : ℂ × ℂ ↦ 4 * (2 * (n : ℂ) + 1) * p.1) *
              (fun p : ℂ × ℂ ↦ (((n : ℂ) + 1) ^ 3 - 8 * ((n : ℂ) + 1) * p.2) -
                4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1))⁻¹ := by
          ext p
          change millerRatio p.1 p.2 D n =
            (4 * (2 * (n : ℂ) + 1) * p.1) *
              ((((n : ℂ) + 1) ^ 3 - 8 * ((n : ℂ) + 1) * p.2) -
                4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1))⁻¹
          rw [millerRatio_of_lt p.1 p.2 hlt', cosineCFDen_apply, div_eq_mul_inv]
        rw [hfn]
        have hd_num : DifferentiableOn ℂ
            (fun p : ℂ × ℂ ↦ 4 * (2 * (n : ℂ) + 1) * p.1) U :=
          (differentiableOn_const _).mul differentiable_fst.differentiableOn
        have hd_den : DifferentiableOn ℂ
            (fun p : ℂ × ℂ ↦ (((n : ℂ) + 1) ^ 3 - 8 * ((n : ℂ) + 1) * p.2) -
              4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1)) U :=
          ((differentiableOn_const _).sub
            ((differentiableOn_const _).mul differentiable_snd.differentiableOn)).sub
            (((differentiableOn_const _).mul differentiable_fst.differentiableOn).mul hd_next)
        refine hd_num.mul (hd_den.inv fun p hp ↦ ?_)
        have hlb := (h1 p hp D n).2.2 hlt'
        rw [← cosineCFDen_apply]
        exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlb)
  · intro p hp n D₁ D₂ hn hD
    obtain ⟨k, hk⟩ : ∃ k, D₁ - n = k := ⟨D₁ - n, rfl⟩
    rw [hk]
    induction k generalizing n with
    | zero =>
      have hn_eq : D₁ ≤ n := by omega
      rw [millerRatio_of_le p.1 p.2 hn_eq, zero_sub, norm_neg, pow_zero]
      exact ((h1 p hp D₂ n).2.1).trans (by norm_num)
    | succ k ih =>
      have hlt1 : n < D₁ := by omega
      have hlt2 : n < D₂ := by omega
      have hp1 : ‖p.1‖ < η / 32 := by simpa [Metric.mem_ball] using hp.1
      rw [millerRatio_of_lt p.1 p.2 hlt1, millerRatio_of_lt p.1 p.2 hlt2]
      set N : ℂ := 4 * (2 * (n : ℂ) + 1) * p.1
      set B : ℂ := cosineCFDen p.2 n
      set C : ℂ := 4 * (2 * (n : ℂ) + 3) * p.1
      set w₁ : ℂ := millerRatio p.1 p.2 D₁ (n + 1)
      set w₂ : ℂ := millerRatio p.1 p.2 D₂ (n + 1)
      have hden1_lb : (η / 2) * ((n : ℝ) + 1) ≤ ‖B - C * w₁‖ := (h1 p hp D₁ n).2.2 hlt1
      have hden2_lb : (η / 2) * ((n : ℝ) + 1) ≤ ‖B - C * w₂‖ := (h1 p hp D₂ n).2.2 hlt2
      have hpos_lb : 0 < (η / 2) * ((n : ℝ) + 1) := by positivity
      have hd1_ne : B - C * w₁ ≠ 0 := norm_pos_iff.mp (hpos_lb.trans_le hden1_lb)
      have hd2_ne : B - C * w₂ ≠ 0 := norm_pos_iff.mp (hpos_lb.trans_le hden2_lb)
      have hsub_eq : N / (B - C * w₁) - N / (B - C * w₂) =
          (N * C * (w₁ - w₂)) / ((B - C * w₁) * (B - C * w₂)) := by
        field_simp [hd1_ne, hd2_ne]
        ring
      have hN_ub : ‖N‖ ≤ (η / 4) * ((n : ℝ) + 1) := by
        dsimp [N]
        rw [norm_mul, norm_mul, norm_ofNat]
        have hc : (2 * (n : ℂ) + 1) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hlin : 2 * (n : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
        nlinarith [norm_nonneg p.1]
      have hC_ub : ‖C‖ ≤ (3 * η / 8) * ((n : ℝ) + 1) := by
        dsimp [C]
        rw [norm_mul, norm_mul, norm_ofNat]
        have hc : (2 * (n : ℂ) + 3) = ((2 * (n : ℝ) + 3 : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hlin : 2 * (n : ℝ) + 3 ≤ 3 * ((n : ℝ) + 1) := by linarith
        nlinarith [norm_nonneg p.1]
      have hstep_ih : ‖w₁ - w₂‖ ≤ (1 / 2 : ℝ) ^ k := ih (by omega) (by omega)
      rw [hsub_eq, norm_div, norm_mul (N * C), norm_mul N C, norm_mul (B - C * w₁)]
      have hden_prod : ((η / 2) * ((n : ℝ) + 1)) ^ 2 ≤ ‖B - C * w₁‖ * ‖B - C * w₂‖ := by
        rw [sq]
        exact mul_le_mul hden1_lb hden2_lb hpos_lb.le (by positivity)
      have hnum_prod : ‖N‖ * ‖C‖ ≤ (3 / 32) * η ^ 2 * ((n : ℝ) + 1) ^ 2 := by
        calc ‖N‖ * ‖C‖
            ≤ ((η / 4) * ((n : ℝ) + 1)) * ((3 * η / 8) * ((n : ℝ) + 1)) :=
              mul_le_mul hN_ub hC_ub (norm_nonneg _) (by positivity)
          _ = (3 / 32) * η ^ 2 * ((n : ℝ) + 1) ^ 2 := by ring
      have hlip : (‖N‖ * ‖C‖) / (‖B - C * w₁‖ * ‖B - C * w₂‖) ≤ 1 / 2 := by
        calc (‖N‖ * ‖C‖) / (‖B - C * w₁‖ * ‖B - C * w₂‖)
            ≤ ((3 / 32) * η ^ 2 * ((n : ℝ) + 1) ^ 2) / (((η / 2) * ((n : ℝ) + 1)) ^ 2) :=
              div_le_div₀ (by positivity) hnum_prod (sq_pos_of_pos hpos_lb) hden_prod
          _ = 3 / 8 := by
              have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hη.ne', hn1_ne]
              ring
          _ ≤ 1 / 2 := by norm_num
      calc (‖N‖ * ‖C‖ * ‖w₁ - w₂‖) / (‖B - C * w₁‖ * ‖B - C * w₂‖)
          = ((‖N‖ * ‖C‖) / (‖B - C * w₁‖ * ‖B - C * w₂‖)) * ‖w₁ - w₂‖ := by ring
        _ ≤ (1 / 2) * (1 / 2 : ℝ) ^ k :=
            mul_le_mul hlip hstep_ih (norm_nonneg _) (by norm_num)
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring

private lemma tendstoUniformlyOn_cosineBootstrapRatio {E₀ : ℂ} {η ε : ℝ} (hη : 0 < η)
    (hden_lb : ∀ E ∈ Metric.ball E₀ ε, ∀ m : ℕ, η * ((m : ℝ) + 1) ≤ ‖cosineCFDen E m‖)
    (n : ℕ) :
    let U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) (η / 32) ×ˢ Metric.ball E₀ ε
    TendstoUniformlyOn (fun D (p : ℂ × ℂ) ↦ millerRatio p.1 p.2 D n)
      (fun p ↦ cosineBootstrapRatio p n) atTop U := by
  intro U
  obtain ⟨_, _, hcauchy⟩ := millerRatio_polydisc_estimates hη hden_lb
  have hpt : ∀ p ∈ U, Tendsto (fun D ↦ millerRatio p.1 p.2 D n) atTop
      (𝓝 (cosineBootstrapRatio p n)) := by
    intro p hp
    have hcs : CauchySeq (fun D ↦ millerRatio p.1 p.2 D n) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.1 hgeom).2 δ hδ)
      refine ⟨n + K, fun D₁ hD₁ D₂ hD₂ ↦ ?_⟩
      rcases le_total D₁ D₂ with hle | hle
      · rw [dist_eq_norm]
        exact (hcauchy p hp (by omega) hle).trans_lt (hK (D₁ - n) (by omega))
      · rw [dist_comm, dist_eq_norm]
        exact (hcauchy p hp (by omega) hle).trans_lt (hK (D₂ - n) (by omega))
    exact hcs.tendsto_limUnder
  have htail : ∀ p ∈ U, ∀ D ≥ n,
      ‖millerRatio p.1 p.2 D n - cosineBootstrapRatio p n‖ ≤ (1 / 2 : ℝ) ^ (D - n) := by
    intro p hp D hD
    have ht : Tendsto (fun D₂ ↦ ‖millerRatio p.1 p.2 D n - millerRatio p.1 p.2 D₂ n‖) atTop
        (𝓝 ‖millerRatio p.1 p.2 D n - cosineBootstrapRatio p n‖) :=
      (tendsto_const_nhds.sub (hpt p hp)).norm
    exact le_of_tendsto ht (eventually_atTop.mpr ⟨D, fun D₂ hD₂ ↦ hcauchy p hp hD hD₂⟩)
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hgeom : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((tendsto_order.1 hgeom).2 δ hδ)
  refine eventually_atTop.mpr ⟨n + K, fun D hD p hp ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact (htail p hp D (by omega)).trans_lt (hK (D - n) (by omega))

private lemma differentiableOn_cosineBootstrapMoment {E₀ : ℂ} {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hden_lb : ∀ E ∈ Metric.ball E₀ ε, ∀ m : ℕ, η * ((m : ℝ) + 1) ≤ ‖cosineCFDen E m‖)
    (k : ℤ) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ cosineBootstrapMoment p k)
      (Metric.ball (0 : ℂ) (η / 32) ×ˢ Metric.ball E₀ ε) := by
  set U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) (η / 32) ×ˢ Metric.ball E₀ ε
  have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  obtain ⟨_, hdiff_D, _⟩ := millerRatio_polydisc_estimates hη hden_lb
  have _ := hε
  have hdiff_r : ∀ j : ℕ, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ cosineBootstrapRatio p j) U :=
    fun j ↦ (tendstoUniformlyOn_cosineBootstrapRatio hη hden_lb j).differentiableOn
      (Eventually.of_forall fun D ↦ hdiff_D D j) hU_open
  have hdiff_prod : ∀ m : ℕ, DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ ∏ j ∈ Finset.range m, cosineBootstrapRatio p j) U := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.prod_range_zero]
      exact differentiableOn_const 1
    | succ m ih =>
      have hfn : (fun p : ℂ × ℂ ↦ ∏ j ∈ Finset.range (m + 1), cosineBootstrapRatio p j) =
          fun p ↦ (∏ j ∈ Finset.range m, cosineBootstrapRatio p j) * cosineBootstrapRatio p m :=
        funext fun _ ↦ Finset.prod_range_succ _ m
      rw [hfn]
      exact ih.mul (hdiff_r m)
  have hfn : (fun p : ℂ × ℂ ↦ cosineBootstrapMoment p k) =
      fun p ↦ ∏ j ∈ Finset.range k.natAbs, cosineBootstrapRatio p j :=
    funext fun p ↦ cosineBootstrapMoment_apply p k
  rw [hfn]
  exact hdiff_prod k.natAbs

/-- **Polydisc Uniform Convergence, Joint Analyticity, and Perturbation Scaling `t_n = O(λ^n)`**:
near any non-resonant energy `E₀` (`∀ n ≥ 1, n^2 ≠ 8 * E₀`), there exist `δ > 0`, `ε > 0`, and
`C > 0` such that on `U = B(0, δ) × B(E₀, ε)`:
1. all backward continued-fraction denominators are nonvanishing and `millerRatio = convs`;
2. `(cosineContFract · ·).convs` converges uniformly on `U` to `cosineBootstrapMomentOne`;
3. `cosineBootstrapMomentOne` is jointly complex-analytic at every `p ∈ U`;
4. `cosineBootstrapMoment p` solves `IsCosineMomentRec p.1 p.2` with
   `t_1 = cosineBootstrapMomentOne p`;
5. `‖cosineBootstrapMoment p n‖ ≤ (C * ‖p.1‖)^n` for all `p ∈ U` and `n : ℕ`;
6. for `p ∈ U` with `p.1 ≠ 0`, `cosineBootstrapMoment p` is the unique minimal even normalized
   solution and hence every such solution satisfies `‖t n‖ ≤ (C * ‖p.1‖)^n`. -/
theorem exists_polydisc_analytic_cosineBootstrap {E₀ : ℂ}
    (hE₀ : ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * E₀) :
    ∃ δ > 0, ∃ ε > 0, ∃ C > 0,
      let U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) δ ×ˢ Metric.ball E₀ ε
      (∀ p ∈ U, ∀ D : ℕ,
        (∀ k < D, cosineCFDen p.2 k +
          GenContFract.backwardEval (cosineCFNum p.1) (cosineCFDen p.2) D (k + 1) ≠ 0) ∧
        millerRatio p.1 p.2 D 0 = (cosineContFract p.1 p.2).convs D) ∧
      TendstoUniformlyOn (fun D (p : ℂ × ℂ) ↦ (cosineContFract p.1 p.2).convs D)
        cosineBootstrapMomentOne atTop U ∧
      (∀ p ∈ U, AnalyticAt ℂ cosineBootstrapMomentOne p) ∧
      (∀ p ∈ U, IsCosineMomentRec p.1 p.2 (cosineBootstrapMoment p) ∧
        cosineBootstrapMoment p 1 = cosineBootstrapMomentOne p) ∧
      (∀ p ∈ U, ∀ n : ℕ, ‖cosineBootstrapMoment p (n : ℤ)‖ ≤ (C * ‖p.1‖) ^ n) ∧
      (∀ p ∈ U, p.1 ≠ 0 → ∀ t : ℤ → ℂ, IsCosineMomentRec p.1 p.2 t →
        (∀ m : ℤ, t (-m) = t m) → t 0 = 1 → (∃ B : ℝ, ∀ n : ℕ, ‖t (n : ℤ)‖ ≤ B) →
        t = cosineBootstrapMoment p ∧ ∀ n : ℕ, ‖t (n : ℤ)‖ ≤ (C * ‖p.1‖) ^ n) := by
  obtain ⟨η, hη, ε, hε, hden_lb⟩ := exists_uniform_den_lower_bound hE₀
  obtain ⟨hest, hdiff_D, _⟩ := millerRatio_polydisc_estimates hη hden_lb
  set δ : ℝ := η / 32
  set C : ℝ := 16 / η
  set U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) δ ×ˢ Metric.ball E₀ ε
  have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hden_convs : ∀ p ∈ U, ∀ D : ℕ,
      (∀ k < D, cosineCFDen p.2 k +
        GenContFract.backwardEval (cosineCFNum p.1) (cosineCFDen p.2) D (k + 1) ≠ 0) ∧
      millerRatio p.1 p.2 D 0 = (cosineContFract p.1 p.2).convs D := by
    intro p hp D
    have hd : ∀ k < D, cosineCFDen p.2 k +
        GenContFract.backwardEval (cosineCFNum p.1) (cosineCFDen p.2) D (k + 1) ≠ 0 := by
      intro k hk
      have hbw := millerRatio_mul_eq_backwardEval p.1 p.2 D (m := k + 1) (by omega)
      have hrew : cosineCFDen p.2 k +
          GenContFract.backwardEval (cosineCFNum p.1) (cosineCFDen p.2) D (k + 1) =
          cosineCFDen p.2 k - 4 * (2 * (k : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (k + 1) := by
        rw [← hbw]; push_cast; ring
      rw [hrew]
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) ((hest p hp D k).2.2 hk))
    exact ⟨hd, millerRatio_zero_eq_convs p.1 p.2 D hd⟩
  have hunif_r : ∀ n : ℕ, TendstoUniformlyOn (fun D (p : ℂ × ℂ) ↦ millerRatio p.1 p.2 D n)
      (fun p ↦ cosineBootstrapRatio p n) atTop U :=
    tendstoUniformlyOn_cosineBootstrapRatio hη hden_lb
  have hr0_eq : ∀ p ∈ U, cosineBootstrapRatio p 0 = cosineBootstrapMomentOne p := by
    intro p hp
    have ht_r := (hunif_r 0).tendsto_at hp
    have ht_c : Tendsto (cosineContFract p.1 p.2).convs atTop
        (𝓝 (cosineBootstrapRatio p 0)) :=
      ht_r.congr fun D ↦ (hden_convs p hp D).2
    rw [cosineBootstrapMomentOne_apply, ht_c.limUnder_eq]
  have hunif_convs : TendstoUniformlyOn (fun D (p : ℂ × ℂ) ↦ (cosineContFract p.1 p.2).convs D)
      cosineBootstrapMomentOne atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro r hr
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hunif_r 0) r hr] with D hD p hp
    rw [← hr0_eq p hp, ← (hden_convs p hp D).2]
    exact hD p hp
  have hdiff_c : DifferentiableOn ℂ cosineBootstrapMomentOne U := by
    refine hunif_convs.differentiableOn (Eventually.of_forall fun D ↦ ?_) hU_open
    exact (hdiff_D D 0).congr fun p hp ↦ (hden_convs p hp D).2.symm
  have hana_c : ∀ p ∈ U, AnalyticAt ℂ cosineBootstrapMomentOne p :=
    fun p hp ↦ hdiff_c.analyticAt_of_finiteDimensional (hU_open.mem_nhds hp)
  have hrat_bound : ∀ p ∈ U, ∀ j : ℕ, ‖cosineBootstrapRatio p j‖ ≤ C * ‖p.1‖ ∧
      ‖cosineBootstrapRatio p j‖ ≤ 1 / 2 := by
    intro p hp j
    have ht := ((hunif_r j).tendsto_at hp).norm
    exact ⟨le_of_tendsto ht (Eventually.of_forall fun D ↦ (hest p hp D j).1),
      le_of_tendsto ht (Eventually.of_forall fun D ↦ (hest p hp D j).2.1)⟩
  have hmom_bound : ∀ p ∈ U, ∀ n : ℕ, ‖cosineBootstrapMoment p (n : ℤ)‖ ≤ (C * ‖p.1‖) ^ n := by
    intro p hp n
    rw [cosineBootstrapMoment_apply, Int.natAbs_natCast, norm_prod]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (hrat_bound p hp n).1 (norm_nonneg _) (by positivity)
  have hmom_le_one : ∀ p ∈ U, ∀ n : ℕ, ‖cosineBootstrapMoment p (n : ℤ)‖ ≤ 1 := by
    intro p hp n
    have hp1 : ‖p.1‖ < η / 32 := by simpa [Metric.mem_ball, δ] using hp.1
    have hCp1 : C * ‖p.1‖ ≤ 1 := by
      dsimp [C]
      rw [div_mul_eq_mul_div, div_le_one hη]
      linarith
    exact (hmom_bound p hp n).trans (pow_le_one₀ (by positivity) hCp1)
  have hrat_rel : ∀ p ∈ U, ∀ n : ℕ,
      cosineBootstrapRatio p n *
        (cosineCFDen p.2 n -
          4 * (2 * (n : ℂ) + 3) * p.1 * cosineBootstrapRatio p (n + 1)) =
        4 * (2 * (n : ℂ) + 1) * p.1 := by
    intro p hp n
    have ht1 := (hunif_r n).tendsto_at hp
    have ht2 := (hunif_r (n + 1)).tendsto_at hp
    have htlhs : Tendsto
        (fun D ↦ millerRatio p.1 p.2 D n *
          (cosineCFDen p.2 n - 4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1)))
        atTop
        (𝓝 (cosineBootstrapRatio p n *
          (cosineCFDen p.2 n -
            4 * (2 * (n : ℂ) + 3) * p.1 * cosineBootstrapRatio p (n + 1)))) :=
      ht1.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht2))
    have hev : ∀ᶠ D in atTop, millerRatio p.1 p.2 D n *
        (cosineCFDen p.2 n - 4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1)) =
        4 * (2 * (n : ℂ) + 1) * p.1 := by
      refine eventually_atTop.mpr ⟨n + 1, fun D hD ↦ ?_⟩
      have hlt : n < D := by omega
      have hne : cosineCFDen p.2 n -
          4 * (2 * (n : ℂ) + 3) * p.1 * millerRatio p.1 p.2 D (n + 1) ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by positivity) ((hest p hp D n).2.2 hlt))
      rw [millerRatio_of_lt p.1 p.2 hlt, div_mul_cancel₀ _ hne]
    exact tendsto_nhds_unique htlhs (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hmom_rec : ∀ p ∈ U, IsCosineMomentRec p.1 p.2 (cosineBootstrapMoment p) ∧
      cosineBootstrapMoment p 1 = cosineBootstrapMomentOne p := by
    intro p hp
    have ht1_eq : cosineBootstrapMoment p 1 = cosineBootstrapMomentOne p := by
      rw [cosineBootstrapMoment_apply]
      norm_num
      exact hr0_eq p hp
    refine ⟨isCosineMomentRec_iff.mpr ?_, ht1_eq⟩
    have hpos : ∀ n : ℕ, 1 ≤ n →
        (2 * (n : ℂ) * p.2 - (n : ℂ) ^ 3 / 4) * cosineBootstrapMoment p (n : ℤ) +
          p.1 * (2 * (n : ℂ) + 1) * cosineBootstrapMoment p ((n : ℤ) + 1) +
          p.1 * (2 * (n : ℂ) - 1) * cosineBootstrapMoment p ((n : ℤ) - 1) = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hrel := hrat_rel p hp m
      have hm0 : cosineBootstrapMoment p (m : ℤ) =
          ∏ j ∈ Finset.range m, cosineBootstrapRatio p j := by simp
      have hm1 : cosineBootstrapMoment p (((m + 1 : ℕ) : ℤ)) =
          cosineBootstrapMoment p (m : ℤ) * cosineBootstrapRatio p m := by
        rw [cosineBootstrapMoment_apply, Int.natAbs_natCast, Finset.prod_range_succ, ← hm0]
      have hm2 : cosineBootstrapMoment p (((m + 1 : ℕ) : ℤ) + 1) =
          cosineBootstrapMoment p (m : ℤ) * cosineBootstrapRatio p m *
            cosineBootstrapRatio p (m + 1) := by
        have hc : (((m + 1 : ℕ) : ℤ) + 1).natAbs = m + 2 := by omega
        rw [cosineBootstrapMoment_apply, hc, Finset.prod_range_succ, Finset.prod_range_succ, ← hm0]
      have hcs : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
      rw [hcs, hm1, hm2]
      rw [cosineCFDen_apply] at hrel
      push_cast
      linear_combination -(1 / 4 : ℂ) * cosineBootstrapMoment p (m : ℤ) * hrel
    intro n
    have heven := cosineBootstrapMoment_basic p p.2
    rcases lt_trichotomy n 0 with hneg | rfl | hp_pos
    · obtain ⟨m, hm_pos, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ n = -(m : ℤ) :=
        ⟨(-n).toNat, by omega, by omega⟩
      have hp_m := hpos m hm_pos
      have he0 : cosineBootstrapMoment p (-(m : ℤ)) = cosineBootstrapMoment p (m : ℤ) :=
        (heven (m : ℤ)).2.1
      have he1 : cosineBootstrapMoment p (-(m : ℤ) + 1) =
          cosineBootstrapMoment p ((m : ℤ) - 1) := by
        have hc : -(m : ℤ) + 1 = -((m : ℤ) - 1) := by omega
        rw [hc, (heven ((m : ℤ) - 1)).2.1]
      have he2 : cosineBootstrapMoment p (-(m : ℤ) - 1) =
          cosineBootstrapMoment p ((m : ℤ) + 1) := by
        have hc : -(m : ℤ) - 1 = -((m : ℤ) + 1) := by omega
        rw [hc, (heven ((m : ℤ) + 1)).2.1]
      rw [he0, he1, he2]
      push_cast
      linear_combination -hp_m
    · have hm1 : cosineBootstrapMoment p (-1) = cosineBootstrapMoment p 1 := (heven 1).2.1
      norm_num [hm1]
    · obtain ⟨m, hm_pos, rfl⟩ : ∃ m : ℕ, 1 ≤ m ∧ n = (m : ℤ) :=
        ⟨n.toNat, by omega, by omega⟩
      exact hpos m hm_pos
  refine ⟨δ, by positivity, ε, hε, C, by positivity, hden_convs, hunif_convs, hana_c, hmom_rec,
    hmom_bound, fun p hp hp1 t ht heven ht0 hbdd ↦ ?_⟩
  have heq : t = cosineBootstrapMoment p :=
    unique_even_bdd_cosineMomentRec hp1 ht (hmom_rec p hp).1 heven
      (fun m ↦ (cosineBootstrapMoment_basic p p.2 m).2.1) hbdd ⟨1, hmom_le_one p hp⟩
      (by rw [ht0]; exact one_ne_zero)
      (ht0.trans (cosineBootstrapMoment_basic p p.2 0).1.symm)
  exact ⟨heq, fun n ↦ heq ▸ hmom_bound p hp n⟩

/-- Joint analyticity at `(0, E₀)` of every Fourier moment `p ↦ cosineBootstrapMoment p k` (`k : ℤ`)
and single-variable analyticity of `lam ↦ cosineBootstrapMomentOne (lam, E₀)` at `0` for any
non-resonant energy `E₀`. -/
theorem analyticAt_cosineBootstrapMoment_of_nonresonant {E₀ : ℂ}
    (hE₀ : ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * E₀) :
    AnalyticAt ℂ cosineBootstrapMomentOne (0, E₀) ∧
      AnalyticAt ℂ (fun lam : ℂ ↦ cosineBootstrapMomentOne (lam, E₀)) 0 ∧
      ∀ k : ℤ, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ cosineBootstrapMoment p k) (0, E₀) := by
  obtain ⟨η, hη, ε, hε, hden_lb⟩ := exists_uniform_den_lower_bound hE₀
  set U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) (η / 32) ×ˢ Metric.ball E₀ ε
  have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have h0_mem : ((0 : ℂ), E₀) ∈ U :=
    ⟨Metric.mem_ball_self (by positivity), Metric.mem_ball_self hε⟩
  obtain ⟨δ', hδ', ε', hε', _, _, _, _, hana_one, _, _, _⟩ :=
    exists_polydisc_analytic_cosineBootstrap hE₀
  have h0_mem' : ((0 : ℂ), E₀) ∈ Metric.ball (0 : ℂ) δ' ×ˢ Metric.ball E₀ ε' :=
    ⟨Metric.mem_ball_self hδ', Metric.mem_ball_self hε'⟩
  have hana_0 : AnalyticAt ℂ cosineBootstrapMomentOne (0, E₀) := hana_one (0, E₀) h0_mem'
  have hdiff_1d : DifferentiableOn ℂ (fun lam : ℂ ↦ cosineBootstrapMomentOne (lam, E₀))
      (Metric.ball (0 : ℂ) δ') := by
    have h2d : DifferentiableOn ℂ cosineBootstrapMomentOne
        (Metric.ball (0 : ℂ) δ' ×ˢ Metric.ball E₀ ε') :=
      fun p hp ↦ (hana_one p hp).differentiableWithinAt
    exact h2d.comp (differentiableOn_id.prodMk (differentiableOn_const E₀))
      fun lam hlam ↦ ⟨hlam, Metric.mem_ball_self hε'⟩
  have hana_1d : AnalyticAt ℂ (fun lam : ℂ ↦ cosineBootstrapMomentOne (lam, E₀)) 0 :=
    hdiff_1d.analyticAt_of_finiteDimensional
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ'))
  refine ⟨hana_0, hana_1d, fun k ↦ ?_⟩
  exact (differentiableOn_cosineBootstrapMoment hη hε hden_lb k).analyticAt_of_finiteDimensional
    (hU_open.mem_nhds h0_mem)

/-- Linear perturbative response `∂_λ t_1(0, E₀) = 4 / (1 - 8 E₀)` at any non-resonant energy `E₀`.
-/
theorem hasDerivAt_cosineBootstrapMomentOne_zero {E₀ : ℂ}
    (hE₀ : ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * E₀) :
    HasDerivAt (fun lam : ℂ ↦ cosineBootstrapMomentOne (lam, E₀)) (4 / (1 - 8 * E₀)) 0 := by
  obtain ⟨η, hη, ε, hε, hden_lb⟩ := exists_uniform_den_lower_bound hE₀
  obtain ⟨hest, _, _⟩ := millerRatio_polydisc_estimates hη hden_lb
  set δ : ℝ := η / 32
  have hδ : 0 < δ := by positivity
  set U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) δ ×ˢ Metric.ball E₀ ε
  have hunif_0 := tendstoUniformlyOn_cosineBootstrapRatio hη hden_lb 0
  have hunif_1 := tendstoUniformlyOn_cosineBootstrapRatio hη hden_lb 1
  have hmem_ball : ∀ lam ∈ Metric.ball (0 : ℂ) δ, (lam, E₀) ∈ U :=
    fun lam hlam ↦ ⟨hlam, Metric.mem_ball_self hε⟩
  have hr1_bdd : ∀ lam ∈ Metric.ball (0 : ℂ) δ,
      ‖cosineBootstrapRatio (lam, E₀) 1‖ ≤ 1 / 2 := fun lam hlam ↦
    le_of_tendsto ((hunif_1.tendsto_at (hmem_ball lam hlam)).norm)
      (Eventually.of_forall fun D ↦ (hest (lam, E₀) (hmem_ball lam hlam) D 1).2.1)
  have hrel0 : ∀ lam ∈ Metric.ball (0 : ℂ) δ, lam ≠ 0 →
      lam⁻¹ * (cosineBootstrapMomentOne (lam, E₀) - cosineBootstrapMomentOne (0, E₀)) =
        4 / ((1 - 8 * E₀) - 12 * lam * cosineBootstrapRatio (lam, E₀) 1) := by
    intro lam hlam hlam_ne
    have hp := hmem_ball lam hlam
    have hconvs_eq : ∀ D : ℕ, millerRatio lam E₀ D 0 = (cosineContFract lam E₀).convs D := by
      intro D
      refine millerRatio_zero_eq_convs lam E₀ D fun k hk ↦ ?_
      have hbw := millerRatio_mul_eq_backwardEval lam E₀ D (m := k + 1) (by omega)
      have hrew : cosineCFDen E₀ k +
          GenContFract.backwardEval (cosineCFNum lam) (cosineCFDen E₀) D (k + 1) =
          cosineCFDen E₀ k - 4 * (2 * (k : ℂ) + 3) * lam * millerRatio lam E₀ D (k + 1) := by
        rw [← hbw]; push_cast; ring
      rw [hrew]
      exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) ((hest (lam, E₀) hp D k).2.2 hk))
    have ht_c : Tendsto (cosineContFract lam E₀).convs atTop
        (𝓝 (cosineBootstrapRatio (lam, E₀) 0)) :=
      (hunif_0.tendsto_at hp).congr hconvs_eq
    have hr0_eq : cosineBootstrapMomentOne (lam, E₀) = cosineBootstrapRatio (lam, E₀) 0 := by
      rw [cosineBootstrapMomentOne_apply, ht_c.limUnder_eq]
    have hlim_rel : cosineBootstrapRatio (lam, E₀) 0 *
        ((1 - 8 * E₀) - 12 * lam * cosineBootstrapRatio (lam, E₀) 1) = 4 * lam := by
      have ht0 := hunif_0.tendsto_at hp
      have ht1 := hunif_1.tendsto_at hp
      have htl : Tendsto
          (fun D ↦ millerRatio lam E₀ D 0 *
            ((1 - 8 * E₀) - 12 * lam * millerRatio lam E₀ D 1))
          atTop
          (𝓝 (cosineBootstrapRatio (lam, E₀) 0 *
            ((1 - 8 * E₀) - 12 * lam * cosineBootstrapRatio (lam, E₀) 1))) :=
        ht0.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht1))
      have hev : ∀ᶠ D in atTop, millerRatio lam E₀ D 0 *
          ((1 - 8 * E₀) - 12 * lam * millerRatio lam E₀ D 1) = 4 * lam := by
        refine eventually_atTop.mpr ⟨1, fun D hD ↦ ?_⟩
        have hlt : 0 < D := by omega
        have hm := millerRatio_of_lt lam E₀ hlt
        have hd0 : cosineCFDen E₀ 0 = 1 - 8 * E₀ := by rw [cosineCFDen_apply]; norm_num
        have hc3 : (4 : ℂ) * (2 * ((0 : ℕ) : ℂ) + 3) = 12 := by norm_num
        have hc1 : (4 : ℂ) * (2 * ((0 : ℕ) : ℂ) + 1) = 4 := by norm_num
        have hne : (1 - 8 * E₀) - 12 * lam * millerRatio lam E₀ D 1 ≠ 0 := by
          have hlb := (hest (lam, E₀) hp D 0).2.2 hlt
          rw [hd0, hc3] at hlb
          exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hlb)
        rw [hd0, hc3, hc1] at hm
        rw [hm, div_mul_cancel₀ _ hne]
      exact tendsto_nhds_unique htl (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have hden_ne : (1 - 8 * E₀) - 12 * lam * cosineBootstrapRatio (lam, E₀) 1 ≠ 0 := by
      have hb := hr1_bdd lam hlam
      have hlb0 : η ≤ ‖1 - 8 * E₀‖ := by
        simpa [cosineCFDen_apply] using hden_lb E₀ (Metric.mem_ball_self hε) 0
      have hlam_lt : ‖lam‖ < η / 32 := by simpa [Metric.mem_ball, δ] using hlam
      have hub : ‖12 * lam * cosineBootstrapRatio (lam, E₀) 1‖ ≤ η / 2 := by
        rw [norm_mul, norm_mul, norm_ofNat]
        nlinarith [norm_nonneg lam, norm_nonneg (cosineBootstrapRatio (lam, E₀) 1)]
      have htri := norm_sub_norm_le (1 - 8 * E₀) (12 * lam * cosineBootstrapRatio (lam, E₀) 1)
      exact norm_pos_iff.mp (by linarith)
    rw [cosineBootstrapMomentOne_zero_left, sub_zero, hr0_eq,
      eq_div_of_mul_eq hden_ne hlim_rel]
    field_simp [hlam_ne, hden_ne]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hpert_zero : Tendsto (fun lam : ℂ ↦ 12 * lam * cosineBootstrapRatio (lam, E₀) 1)
      (𝓝 0) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun lam : ℂ ↦ 6 * ‖lam‖) (𝓝 0) (𝓝 0) by
        simpa using (continuous_norm.tendsto (0 : ℂ)).const_mul 6)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with lam hlam
    rw [norm_mul, norm_mul, norm_ofNat]
    nlinarith [hr1_bdd lam hlam, norm_nonneg lam]
  have hd0_ne : (1 - 8 * E₀) ≠ 0 := by
    intro h0
    apply hE₀ 1 le_rfl
    norm_num
    linear_combination h0
  have hlim_rhs : Tendsto
      (fun lam : ℂ ↦ 4 / ((1 - 8 * E₀) - 12 * lam * cosineBootstrapRatio (lam, E₀) 1))
      (𝓝[≠] 0) (𝓝 (4 / (1 - 8 * E₀))) := by
    have hnhds : Tendsto
        (fun lam : ℂ ↦ 4 / ((1 - 8 * E₀) - 12 * lam * cosineBootstrapRatio (lam, E₀) 1))
        (𝓝 0) (𝓝 (4 / (1 - 8 * E₀))) := by
      have hd := (tendsto_const_nhds (x := (4 : ℂ))).div
        ((tendsto_const_nhds (x := 1 - 8 * E₀)).sub hpert_zero)
        (show (1 - 8 * E₀) - (0 : ℂ) ≠ 0 by simpa using hd0_ne)
      rw [sub_zero] at hd
      exact hd.congr fun _ ↦ rfl
    exact hnhds.mono_left nhdsWithin_le_nhds
  refine hlim_rhs.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ),
    self_mem_nhdsWithin] with lam hlam hne
  simp only [zero_add, smul_eq_mul]
  exact (hrel0 lam hlam hne).symm

/-! ### 3. Complex Analyticity of the Bootstrap `(2π J)^2` Series -/

/-- Complex bootstrap current-squared series `(2π J)^2(λ, E)` on `ℂ × ℂ`:
`2 E + ∑_{n=1}^∞ (4 E - (3 / 2) n^2) t_n(λ, E)^2 + 8 λ ∑_{n=0}^∞ t_n(λ, E) t_{n+1}(λ, E)`
with `t_0 = 1` and `t_n = cosineBootstrapMoment (λ, E) n`. -/
noncomputable def cosineBootstrapCurrentSq (p : ℂ × ℂ) : ℂ :=
  2 * p.2 +
    (∑' n : ℕ,
      (4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)) *
        cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) ^ 2) +
    8 * p.1 *
      (∑' n : ℕ,
        cosineBootstrapMoment p (n : ℤ) * cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ))

/-- Definitional unfolding of `CircleSchrodinger.cosineBootstrapCurrentSq`. -/
theorem cosineBootstrapCurrentSq_def (p : ℂ × ℂ) :
    cosineBootstrapCurrentSq p =
      2 * p.2 +
        (∑' n : ℕ,
          (4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)) *
            cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) ^ 2) +
        8 * p.1 *
          (∑' n : ℕ,
            cosineBootstrapMoment p (n : ℤ) * cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ)) := by
  rfl

/-- Pointwise evaluation of `CircleSchrodinger.cosineBootstrapCurrentSq`. -/
@[simp, grind =]
theorem cosineBootstrapCurrentSq_apply (p : ℂ × ℂ) :
    cosineBootstrapCurrentSq p =
      2 * p.2 +
        (∑' n : ℕ,
          (4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)) *
            cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) ^ 2) +
        8 * p.1 *
          (∑' n : ℕ,
            cosineBootstrapMoment p (n : ℤ) * cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ)) := by
  rfl

/-- Free-particle evaluation `cosineBootstrapCurrentSq (0, E) = 2 * E` at `λ = 0`. -/
theorem cosineBootstrapCurrentSq_zero_left (E : ℂ) :
    cosineBootstrapCurrentSq (0, E) = 2 * E := by
  rw [cosineBootstrapCurrentSq_apply]
  have hz1 : (∑' n : ℕ,
      (4 * (0, E).2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)) *
        cosineBootstrapMoment (0, E) ((n + 1 : ℕ) : ℤ) ^ 2) = 0 := by
    have hterm : ∀ n : ℕ,
        (4 * (0, E).2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)) *
          cosineBootstrapMoment (0, E) ((n + 1 : ℕ) : ℤ) ^ 2 = 0 := by
      intro n
      have hm : cosineBootstrapMoment (0, E) ((n + 1 : ℕ) : ℤ) = 0 :=
        (cosineBootstrapMoment_basic (0, E) E ((n + 1 : ℕ) : ℤ)).2.2 (by omega)
      rw [hm, zero_pow two_ne_zero, mul_zero]
    simp only [hterm, tsum_zero]
  rw [hz1]
  dsimp only
  ring

private lemma nat_add_one_sq_le_four_mul_two_pow (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 ≤ 4 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rcases m with _ | _ | k
    · norm_num
    · norm_num
    · set x : ℝ := ((k + 2 : ℕ) : ℝ) + 1
      have hstep : (x + 1) ^ 2 ≤ 2 * x ^ 2 := by
        have hx3 : 3 ≤ x := by
          dsimp [x]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith [sq_nonneg (x - 3)]
      have hcast : (((k + 2 + 1 : ℕ) : ℝ) + 1) = x + 1 := by
        dsimp [x]; push_cast; ring
      calc (((k + 2 + 1 : ℕ) : ℝ) + 1) ^ 2
          = (x + 1) ^ 2 := by rw [hcast]
        _ ≤ 2 * x ^ 2 := hstep
        _ ≤ 2 * (4 * (2 : ℝ) ^ (k + 2)) := by linarith
        _ = 4 * (2 : ℝ) ^ (k + 2 + 1) := by rw [pow_succ]; ring

/-- **Polydisc Uniform Convergence and Joint Complex Analyticity of `(2π J)^2`**:
near any non-resonant energy `E₀` (`∀ n ≥ 1, n^2 ≠ 8 * E₀`), there exist `δ > 0` and `ε > 0`
such that on `U = B(0, δ) × B(E₀, ε)`:
1. both `ℕ`-series in `cosineBootstrapCurrentSq p` are `Summable` for every `p ∈ U`;
2. their partial sums converge uniformly on `U`;
3. `cosineBootstrapCurrentSq` is jointly complex-analytic at every `p ∈ U`. -/
theorem exists_polydisc_analytic_cosineBootstrapCurrentSq {E₀ : ℂ}
    (hE₀ : ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * E₀) :
    ∃ δ > 0, ∃ ε > 0,
      let U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) δ ×ˢ Metric.ball E₀ ε
      (∀ p ∈ U,
        Summable (fun n : ℕ ↦
          (4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)) *
            cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) ^ 2) ∧
        Summable (fun n : ℕ ↦
          cosineBootstrapMoment p (n : ℤ) *
            cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ))) ∧
      TendstoUniformlyOn
        (fun N (p : ℂ × ℂ) ↦ ∑ n ∈ Finset.range N,
          (4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)) *
            cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) ^ 2)
        (fun p ↦ ∑' n : ℕ,
          (4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)) *
            cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) ^ 2)
        atTop U ∧
      TendstoUniformlyOn
        (fun N (p : ℂ × ℂ) ↦ ∑ n ∈ Finset.range N,
          cosineBootstrapMoment p (n : ℤ) *
            cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ))
        (fun p ↦ ∑' n : ℕ,
          cosineBootstrapMoment p (n : ℤ) *
            cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ))
        atTop U ∧
      ∀ p ∈ U, AnalyticAt ℂ cosineBootstrapCurrentSq p := by
  obtain ⟨η, hη, ε, hε, hden_lb⟩ := exists_uniform_den_lower_bound hE₀
  obtain ⟨hest, _, _⟩ := millerRatio_polydisc_estimates hη hden_lb
  set δ : ℝ := η / 32
  set U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) δ ×ˢ Metric.ball E₀ ε
  have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hunif_r : ∀ j : ℕ, TendstoUniformlyOn (fun D (p : ℂ × ℂ) ↦ millerRatio p.1 p.2 D j)
      (fun p ↦ cosineBootstrapRatio p j) atTop U :=
    tendstoUniformlyOn_cosineBootstrapRatio hη hden_lb
  have hrat_half : ∀ p ∈ U, ∀ j : ℕ, ‖cosineBootstrapRatio p j‖ ≤ 1 / 2 := fun p hp j ↦
    le_of_tendsto (((hunif_r j).tendsto_at hp).norm)
      (Eventually.of_forall fun D ↦ (hest p hp D j).2.1)
  have hmom_half : ∀ p ∈ U, ∀ n : ℕ, ‖cosineBootstrapMoment p (n : ℤ)‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro p hp n
    rw [cosineBootstrapMoment_apply, Int.natAbs_natCast, norm_prod]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, pow_succ]
      exact mul_le_mul ih (hrat_half p hp n) (norm_nonneg _) (by norm_num)
  set K₀ : ℝ := 4 * (‖E₀‖ + ε) + 2
  have hK₀_pos : 0 < K₀ := by positivity
  let f₁ : ℕ → ℂ × ℂ → ℂ := fun n p ↦
    (4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)) *
      cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) ^ 2
  let f₂ : ℕ → ℂ × ℂ → ℂ := fun n p ↦
    cosineBootstrapMoment p (n : ℤ) * cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ)
  have hf1_ub : ∀ n : ℕ, ∀ p ∈ U, ‖f₁ n p‖ ≤ K₀ * (1 / 2 : ℝ) ^ n := by
    intro n p hp
    have hp2_ub : ‖p.2‖ ≤ ‖E₀‖ + ε := by
      have h1 : ‖p.2‖ ≤ ‖E₀‖ + ‖p.2 - E₀‖ := by simpa using norm_add_le E₀ (p.2 - E₀)
      have h2 : ‖p.2 - E₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
      linarith
    have hcoef_ub : ‖4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)‖ ≤
        4 * K₀ * (2 : ℝ) ^ n := by
      have htri := norm_sub_le (4 * p.2) ((3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2))
      have hn4 : ‖4 * p.2‖ = 4 * ‖p.2‖ := by rw [norm_mul, norm_ofNat]
      have hn32 : ‖(3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)‖ =
          (3 / 2 : ℝ) * ((n : ℝ) + 1) ^ 2 := by
        have hc : (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2) =
            (((3 / 2 : ℝ) * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      set s : ℝ := ((n : ℝ) + 1) ^ 2
      have hs1 : 1 ≤ s := by
        dsimp [s]
        have h1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      have hs_pow : s ≤ 4 * (2 : ℝ) ^ n := nat_add_one_sq_le_four_mul_two_pow n
      calc ‖4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)‖
          ≤ 4 * ‖p.2‖ + (3 / 2 : ℝ) * s := by rw [← hn4, ← hn32]; exact htri
        _ ≤ 4 * (‖E₀‖ + ε) * s + 2 * s := by nlinarith [norm_nonneg E₀]
        _ = K₀ * s := by dsimp [K₀]; ring
        _ ≤ K₀ * (4 * (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hs_pow hK₀_pos.le
        _ = 4 * K₀ * (2 : ℝ) ^ n := by ring
    have hmom_sq_ub : ‖cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) ^ 2‖ ≤
        (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
      rw [norm_pow]
      have hm := hmom_half p hp (n + 1)
      calc ‖cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ)‖ ^ 2
          ≤ ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hm 2
        _ = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n := by
            rw [← pow_mul, mul_comm, pow_mul]
            norm_num
            rw [pow_succ, mul_comm]
    dsimp only [f₁]
    rw [norm_mul]
    calc ‖4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)‖ *
          ‖cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) ^ 2‖
        ≤ (4 * K₀ * (2 : ℝ) ^ n) * ((1 / 4 : ℝ) * (1 / 4 : ℝ) ^ n) :=
          mul_le_mul hcoef_ub hmom_sq_ub (norm_nonneg _) (by positivity)
      _ = K₀ * ((2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n) := by ring
      _ = K₀ * ((2 : ℝ) * (1 / 4 : ℝ)) ^ n := by rw [← mul_pow]
      _ = K₀ * (1 / 2 : ℝ) ^ n := by norm_num
  have hf2_ub : ∀ n : ℕ, ∀ p ∈ U, ‖f₂ n p‖ ≤ (1 / 2 : ℝ) ^ n := by
    intro n p hp
    dsimp only [f₂]
    rw [norm_mul]
    have hm0 := hmom_half p hp n
    have hm1 : ‖cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ)‖ ≤ 1 :=
      (hmom_half p hp (n + 1)).trans (pow_le_one₀ (by norm_num) (by norm_num))
    calc ‖cosineBootstrapMoment p (n : ℤ)‖ *
          ‖cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ)‖
        ≤ (1 / 2 : ℝ) ^ n * 1 :=
          mul_le_mul hm0 hm1 (norm_nonneg _) (by positivity)
      _ = (1 / 2 : ℝ) ^ n := mul_one _
  have hu1 : Summable (fun n : ℕ ↦ K₀ * (1 / 2 : ℝ) ^ n) :=
    summable_geometric_two.mul_left K₀
  have hu2 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) := summable_geometric_two
  have hsum : ∀ p ∈ U, Summable (fun n : ℕ ↦ f₁ n p) ∧ Summable (fun n : ℕ ↦ f₂ n p) :=
    fun p hp ↦ ⟨Summable.of_norm_bounded hu1 (fun n ↦ hf1_ub n p hp),
      Summable.of_norm_bounded hu2 (fun n ↦ hf2_ub n p hp)⟩
  have hunif1 : TendstoUniformlyOn (fun N (p : ℂ × ℂ) ↦ ∑ n ∈ Finset.range N, f₁ n p)
      (fun p ↦ ∑' n : ℕ, f₁ n p) atTop U :=
    tendstoUniformlyOn_tsum_nat hu1 hf1_ub
  have hunif2 : TendstoUniformlyOn (fun N (p : ℂ × ℂ) ↦ ∑ n ∈ Finset.range N, f₂ n p)
      (fun p ↦ ∑' n : ℕ, f₂ n p) atTop U :=
    tendstoUniformlyOn_tsum_nat hu2 hf2_ub
  have hdiff_mom : ∀ k : ℤ, DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ cosineBootstrapMoment p k) U :=
    differentiableOn_cosineBootstrapMoment hη hε hden_lb
  have hdiff_f1 : ∀ n : ℕ, DifferentiableOn ℂ (f₁ n) U := fun n ↦
    (((differentiableOn_const _).mul differentiable_snd.differentiableOn).sub
      (differentiableOn_const _)).mul ((hdiff_mom ((n + 1 : ℕ) : ℤ)).pow 2)
  have hdiff_f2 : ∀ n : ℕ, DifferentiableOn ℂ (f₂ n) U := fun n ↦
    (hdiff_mom (n : ℤ)).mul (hdiff_mom ((n + 1 : ℕ) : ℤ))
  have hdiff_sum1 : ∀ N : ℕ, DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ ∑ n ∈ Finset.range N, f₁ n p) U := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_zero]
      exact differentiableOn_const 0
    | succ N ih =>
      have hfn : (fun p : ℂ × ℂ ↦ ∑ n ∈ Finset.range (N + 1), f₁ n p) =
          fun p ↦ (∑ n ∈ Finset.range N, f₁ n p) + f₁ N p :=
        funext fun _ ↦ Finset.sum_range_succ _ N
      rw [hfn]
      exact ih.add (hdiff_f1 N)
  have hdiff_sum2 : ∀ N : ℕ, DifferentiableOn ℂ
      (fun p : ℂ × ℂ ↦ ∑ n ∈ Finset.range N, f₂ n p) U := by
    intro N
    induction N with
    | zero =>
      simp only [Finset.sum_range_zero]
      exact differentiableOn_const 0
    | succ N ih =>
      have hfn : (fun p : ℂ × ℂ ↦ ∑ n ∈ Finset.range (N + 1), f₂ n p) =
          fun p ↦ (∑ n ∈ Finset.range N, f₂ n p) + f₂ N p :=
        funext fun _ ↦ Finset.sum_range_succ _ N
      rw [hfn]
      exact ih.add (hdiff_f2 N)
  have hdiff_tsum1 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∑' n : ℕ, f₁ n p) U :=
    hunif1.differentiableOn (Eventually.of_forall hdiff_sum1) hU_open
  have hdiff_tsum2 : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ ∑' n : ℕ, f₂ n p) U :=
    hunif2.differentiableOn (Eventually.of_forall hdiff_sum2) hU_open
  have hdiff_sq : DifferentiableOn ℂ cosineBootstrapCurrentSq U := by
    have hfn : cosineBootstrapCurrentSq = fun p : ℂ × ℂ ↦
        (2 * p.2 + ∑' n : ℕ, f₁ n p) + (8 * p.1) * (∑' n : ℕ, f₂ n p) :=
      funext fun p ↦ cosineBootstrapCurrentSq_apply p
    rw [hfn]
    exact (((differentiableOn_const _).mul differentiable_snd.differentiableOn).add
      hdiff_tsum1).add
      (((differentiableOn_const _).mul differentiable_fst.differentiableOn).mul hdiff_tsum2)
  exact ⟨δ, by positivity, ε, hε, hsum, hunif1, hunif2,
    fun p hp ↦ hdiff_sq.analyticAt_of_finiteDimensional (hU_open.mem_nhds hp)⟩

/-- Joint complex analyticity of `cosineBootstrapCurrentSq` at `(0, E₀)` and single-variable
complex analyticity of `lam ↦ cosineBootstrapCurrentSq (lam, E₀)` at `0` for any non-resonant
energy `E₀`. -/
theorem analyticAt_cosineBootstrapCurrentSq_of_nonresonant {E₀ : ℂ}
    (hE₀ : ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * E₀) :
    AnalyticAt ℂ cosineBootstrapCurrentSq (0, E₀) ∧
      AnalyticAt ℂ (fun lam : ℂ ↦ cosineBootstrapCurrentSq (lam, E₀)) 0 := by
  obtain ⟨δ, hδ, ε, hε, _, _, _, hana_sq⟩ :=
    exists_polydisc_analytic_cosineBootstrapCurrentSq hE₀
  have h0_mem : ((0 : ℂ), E₀) ∈ Metric.ball (0 : ℂ) δ ×ˢ Metric.ball E₀ ε :=
    ⟨Metric.mem_ball_self hδ, Metric.mem_ball_self hε⟩
  have hdiff_1d : DifferentiableOn ℂ (fun lam : ℂ ↦ cosineBootstrapCurrentSq (lam, E₀))
      (Metric.ball (0 : ℂ) δ) := by
    have h2d : DifferentiableOn ℂ cosineBootstrapCurrentSq
        (Metric.ball (0 : ℂ) δ ×ˢ Metric.ball E₀ ε) :=
      fun p hp ↦ (hana_sq p hp).differentiableWithinAt
    exact h2d.comp (differentiableOn_id.prodMk (differentiableOn_const E₀))
      fun lam hlam ↦ ⟨hlam, Metric.mem_ball_self hε⟩
  exact ⟨hana_sq (0, E₀) h0_mem,
    hdiff_1d.analyticAt_of_finiteDimensional
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))⟩

end CircleSchrodinger

end Papers.arxiv_2610_36031
