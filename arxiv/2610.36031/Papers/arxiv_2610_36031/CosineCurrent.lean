module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Berenstein, Upamanyu Moitra, "Analytic Bootstrap Solution for Quantum Mechanics on a Circle",
arXiv:2610.36031 (v1), https://arxiv.org/abs/2610.36031. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2610_36031.CosineAnalyticity
public import Papers.arxiv_2610_36031.FloquetBandAdmissibility
public import Papers.arxiv_2610_36031.FourierMeasureAndPhase

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cosine-Potential Probability Current, Analytic Bootstrap Bridge, and Source Counterexamples

Formalization of the convergent `(2\pi J)^2` Fourier-moment series for the cosine potential
`V(\theta) = -2 \lambda \cos\theta`, the polydisc bridge identifying differential circle
eigenstates with the complex-analytic continued-fraction bootstrap functions, the joint
intended-domain bootstrap solution at `E_0 = 1 / 32`, and genuine-carrier counterexamples to
the two typographical formulas in `arXiv:2610.36031v1`.

All declarations in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `CircleSchrodinger.cosinePotential_current_sq_eq_tsum`,
  `CircleSchrodinger.cosinePotential_normalized_current_sq_eq_tsum`: convergent unilateral series
  `(2\pi J)^2 = 2 E t_0^2 + \sum_{n=1}^\infty (4 E - \frac{3}{2} n^2) t_n^2
  + 8 \lambda \sum_{n=0}^\infty t_n t_{n+1}` for cosine-potential eigenstates and automatic
  evenness and unit normalization away from half-integer holonomy.
* `CircleSchrodinger.exists_polydisc_eigenstate_eq_cosineBootstrap`: non-resonant polydisc bridge
  identifying `fourierMoment \psi k`, `fourierMoment \psi 1`, and `(2\pi J)^2` of every normalized
  Brillouin-zone interior eigenstate with the jointly complex-analytic functions
  `cosineBootstrapMoment`, `cosineBootstrapMomentOne`, and `cosineBootstrapCurrentSq`.
* `CircleSchrodinger.nonresonant_one_div_thirtyTwo`,
  `CircleSchrodinger.exists_joint_cosine_bootstrap_solution`: non-resonance of `E_0 = 1 / 32` and
  joint existence of a normalized Bloch eigenstate simultaneously satisfying Floquet band
  admissibility, continued-fraction convergence, complex analyticity, polar wavefunction
  reconstruction, Fourier density synthesis, and Brillouin-zone holonomy folding.
* `CircleSchrodinger.exists_counterexample_eq_prob_cons`,
  `CircleSchrodinger.exists_counterexample_eq_sinedormula`: genuine-carrier counterexamples on
  normalized cosine-potential eigenstates witnessing the sign slip in compiled Eq. `(135)` and
  the omitted current factor `J` in compiled Eq. `(322)`.

## Source correspondence

- `arXiv:2610.36031v1`, Section 3 (`qmc_draft_v1.tex`, lines 245–252) and Appendix (lines
  287–325):
  - Eq. `(248)`: `cosinePotential_current_sq_eq_tsum`,
    `cosinePotential_normalized_current_sq_eq_tsum`,
    `exists_polydisc_eigenstate_eq_cosineBootstrap`,
    `exists_joint_cosine_bootstrap_solution`.

## Formalization Notes

- **Eq. `(135)`**: the compiled equation writes a minus-sign expectation
  `\langle n\tilde{p}\exp(\mathrm{i} n\theta) - n\exp(\mathrm{i} n\theta)\tilde{p}\rangle = 0`;
  `exists_counterexample_eq_prob_cons` exhibits a normalized cosine-potential eigenstate
  (`\lambda > 0`, `a \in (-1/2, 1/2)`, `2 a \notin \mathbb{Z}`, `J > 0`) for which the `n = 1`
  expectation equals `t_1 \ne 0`.
- **Eq. `(322)`**: the compiled phase expansion omits the factor `J`
  multiplying the sine series `2 \sum_{n=1}^\infty (b_n / n) \sin(n\theta)`;
  `exists_counterexample_eq_sinedormula` exhibits a normalized cosine-potential eigenstate with
  anchored polar phase `W(-\pi) = 0` and global polar form `\psi = R e^{\mathrm{i} W}` where the
  unscaled formula fails at an interior angle `\theta_0 \in (-\pi, \pi)`.
-/

public section

open Complex Filter MeasureTheory Set
open scoped Interval Real Topology

namespace Papers.arxiv_2610_36031

namespace CircleSchrodinger

private lemma ofReal_re_eq_of_conj_of_even {t : ℤ → ℂ}
    (hconj : ∀ k : ℤ, t (-k) = starRingEnd ℂ (t k))
    (heven : ∀ k : ℤ, t (-k) = t k) (k : ℤ) :
    ((t k).re : ℂ) = t k := by
  have hst : starRingEnd ℂ (t k) = t k := (hconj k).symm.trans (heven k)
  have him : (t k).im = 0 := by
    have h := congrArg Complex.im hst
    simp only [Complex.conj_im] at h
    linarith
  exact Complex.ext (by simp) (by simp [him])

private lemma integral_exp_I_two_pi_eq_zero :
    (∫ θ in -Real.pi..Real.pi, Complex.exp (Complex.I * (θ : ℂ))) = 0 := by
  let F : ℝ → ℂ := fun θ ↦ -Complex.I * Complex.exp (Complex.I * (θ : ℂ))
  have hderiv : ∀ θ : ℝ, HasDerivAt F (Complex.exp (Complex.I * (θ : ℂ))) θ := fun θ ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
        (Complex.I * Complex.exp (Complex.I * (θ : ℂ))) θ :=
      (((hasDerivAt_id θ).ofReal_comp.const_mul Complex.I).congr_deriv
        (mul_one _)).cexp.congr_deriv (mul_comm _ _)
    refine (hexp.const_mul (-Complex.I)).congr_deriv ?_
    calc -Complex.I * (Complex.I * Complex.exp (Complex.I * (θ : ℂ)))
        = -(Complex.I ^ 2) * Complex.exp (Complex.I * (θ : ℂ)) := by ring
      _ = Complex.exp (Complex.I * (θ : ℂ)) := by rw [Complex.I_sq]; ring
  have hcont : Continuous (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ hderiv θ)
    (hcont.intervalIntegrable (-Real.pi) Real.pi)]
  have hper : F Real.pi = F (-Real.pi) := by
    dsimp only [F]
    congr 1
    have harg : Complex.I * (Real.pi : ℂ) =
        Complex.I * ((-Real.pi : ℝ) : ℂ) + 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hper, sub_self]

/-! ### 1. Cosine-Potential Squared Probability Current Series -/

/-- Unilateral Fourier-moment series for `(2π J)^2` in the cosine potential
`V(θ) = -2 * lam * cos θ` under moment parity `t_{-n} = t_n`:
`(2π J)^2 = 2 E t_0^2 + ∑_{n=1}^∞ (4 E - (3 / 2) n^2) t_n^2 + 8 lam ∑_{n=0}^∞ t_n t_{n+1}`. -/
theorem cosinePotential_current_sq_eq_tsum {lam a E : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsCircleEigenstate (cosinePotential lam) a E ψ)
    (heven : ∀ n : ℤ, fourierMoment ψ (-n) = fourierMoment ψ n) :
    Summable (fun n : ℕ ↦
      (4 * E - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) * (fourierMoment ψ (n + 1)).re ^ 2) ∧
    Summable (fun n : ℕ ↦
      (fourierMoment ψ n).re * (fourierMoment ψ (n + 1)).re) ∧
    (2 * Real.pi * probCurrent a ψ 0) ^ 2 =
      2 * E * (fourierMoment ψ 0).re ^ 2 +
        (∑' n : ℕ,
          (4 * E - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) *
            (fourierMoment ψ (n + 1)).re ^ 2) +
        8 * lam *
          (∑' n : ℕ, (fourierMoment ψ n).re * (fourierMoment ψ (n + 1)).re) := by
  rw [cosinePotential_def] at hψ
  obtain ⟨hsum_kin, hsum_pot_fin, heq⟩ :=
    trigCosPotential_current_sq_eq_even_tsum ![-lam] hψ heven
  let g : ℤ → ℝ := fun n ↦ (fourierMoment ψ n).re * (fourierMoment ψ (n + 1)).re
  have hg_sum : Summable g := by
    simpa only [g, Fin.val_zero, CharP.cast_eq_zero, zero_add] using hsum_pot_fin 0
  have hg_nat : Summable (fun n : ℕ ↦ g n) := hg_sum.comp_injective Nat.cast_injective
  have hg_neg : Summable (fun n : ℕ ↦ g (-(n : ℤ))) :=
    hg_sum.comp_injective (neg_injective.comp Nat.cast_injective)
  have hg_symm : ∀ m : ℕ, g (-((m + 1 : ℕ) : ℤ)) = g m := fun m ↦ by
    dsimp only [g]
    have h1 : (-((m + 1 : ℕ) : ℤ)) = -((m : ℤ) + 1) := by omega
    have h2 : (-((m + 1 : ℕ) : ℤ)) + 1 = -(m : ℤ) := by omega
    rw [h2, h1, heven ((m : ℤ) + 1), heven (m : ℤ), mul_comm]
  have hbilat_eq : (∑' n : ℤ, g n) = 2 * ∑' n : ℕ, g n := by
    rw [Summable.tsum_of_nat_of_neg hg_nat hg_neg, hg_neg.tsum_eq_zero_add, tsum_congr hg_symm]
    simp only [Nat.cast_zero, neg_zero]
    ring
  refine ⟨hsum_kin, hg_nat, ?_⟩
  rw [heq, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, Fin.val_zero, CharP.cast_eq_zero, zero_add]
  have hpot_eq : (∑' n : ℤ, (fourierMoment ψ n).re * (fourierMoment ψ (n + 1)).re) =
      2 * ∑' n : ℕ, (fourierMoment ψ n).re * (fourierMoment ψ (n + 1)).re := hbilat_eq
  rw [hpot_eq]
  ring

/-- Normalized unilateral `(2π J)^2` series for any normalized circle eigenstate of
`cosinePotential lam` away from half-integer holonomy (`2 * a ∉ ℤ`), automatically deducing
`t_{-n} = t_n` and `t_0 = 1`. -/
theorem cosinePotential_normalized_current_sq_eq_tsum {lam a E : ℝ}
    (ha : ¬ ∃ m : ℤ, (2 : ℝ) * a = m) {ψ : ℝ → ℂ}
    (hψ : IsNormalizedCircleEigenstate (cosinePotential lam) a E ψ) :
    Summable (fun n : ℕ ↦
      (4 * E - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) * (fourierMoment ψ (n + 1)).re ^ 2) ∧
    Summable (fun n : ℕ ↦
      (fourierMoment ψ n).re * (fourierMoment ψ (n + 1)).re) ∧
    (2 * Real.pi * probCurrent a ψ 0) ^ 2 =
      2 * E +
        (∑' n : ℕ,
          (4 * E - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) *
            (fourierMoment ψ (n + 1)).re ^ 2) +
        8 * lam *
          (∑' n : ℕ, (fourierMoment ψ n).re * (fourierMoment ψ (n + 1)).re) := by
  rw [isNormalizedCircleEigenstate_iff] at hψ
  have heven : ∀ n : ℤ, fourierMoment ψ (-n) = fourierMoment ψ n :=
    fourierMoment_neg_eq (continuous_cosinePotential lam) (cosinePotential_even lam) ha hψ.1
  obtain ⟨hsum1, hsum2, heq⟩ := cosinePotential_current_sq_eq_tsum hψ.1 heven
  have ht0 : (fourierMoment ψ 0).re = 1 := by
    rw [fourierMoment_zero_eq_one hψ.2, Complex.one_re]
  rw [ht0, one_pow, mul_one] at heq
  exact ⟨hsum1, hsum2, heq⟩

/-! ### 2. Polydisc Bridge Between Differential Eigenstates and the Analytic Bootstrap -/

/-- **Polydisc Eigenstate–Bootstrap Unification**: around any real non-resonant energy `E₀`
(`∀ n ≥ 1, n^2 ≠ 8 * E₀`), there exist `δ > 0` and `ε > 0` such that on the complex polydisc
`U = B(0, δ) × B(E₀, ε)`, every normalized circle eigenstate `ψ` of `cosinePotential lam` at real
`(lam, E) ∈ U` with `2 * a ∉ ℤ` satisfies:
1. `fourierMoment ψ k = cosineBootstrapMoment (lam, E) k` for all `k : ℤ`;
2. `fourierMoment ψ 1 = cosineBootstrapMomentOne (lam, E)`;
3. `((2π J)^2 : ℂ) = cosineBootstrapCurrentSq (lam, E)`;
4. joint complex analyticity of `cosineBootstrapMomentOne` and `cosineBootstrapCurrentSq` at
   `(lam, E)`. -/
theorem exists_polydisc_eigenstate_eq_cosineBootstrap {E₀ : ℝ}
    (hE₀ : ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * (E₀ : ℂ)) :
    ∃ δ > 0, ∃ ε > 0,
      let U : Set (ℂ × ℂ) := Metric.ball (0 : ℂ) δ ×ˢ Metric.ball (E₀ : ℂ) ε
      ∀ {lam E : ℝ}, ((lam : ℂ), (E : ℂ)) ∈ U →
        ∀ {a : ℝ}, (¬ ∃ m : ℤ, (2 : ℝ) * a = m) →
          ∀ {ψ : ℝ → ℂ}, IsNormalizedCircleEigenstate (cosinePotential lam) a E ψ →
            (∀ k : ℤ, fourierMoment ψ k = cosineBootstrapMoment ((lam : ℂ), (E : ℂ)) k) ∧
            fourierMoment ψ 1 = cosineBootstrapMomentOne ((lam : ℂ), (E : ℂ)) ∧
            (((2 * Real.pi * probCurrent a ψ 0) ^ 2 : ℝ) : ℂ) =
              cosineBootstrapCurrentSq ((lam : ℂ), (E : ℂ)) ∧
            AnalyticAt ℂ cosineBootstrapMomentOne ((lam : ℂ), (E : ℂ)) ∧
            AnalyticAt ℂ cosineBootstrapCurrentSq ((lam : ℂ), (E : ℂ)) := by
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, _, _, hden_convs, _, hana_one, hmom_rec, _, huniq⟩ :=
    exists_polydisc_analytic_cosineBootstrap hE₀
  obtain ⟨δ₂, hδ₂, ε₂, hε₂, _, _, _, hana_sq⟩ :=
    exists_polydisc_analytic_cosineBootstrapCurrentSq hE₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro U lam E hp a ha ψ hψ
  set p : ℂ × ℂ := ((lam : ℂ), (E : ℂ))
  have hp₁ : p ∈ Metric.ball (0 : ℂ) δ₁ ×ˢ Metric.ball (E₀ : ℂ) ε₁ :=
    ⟨Metric.ball_subset_ball (min_le_left _ _) hp.1,
      Metric.ball_subset_ball (min_le_left _ _) hp.2⟩
  have hp₂ : p ∈ Metric.ball (0 : ℂ) δ₂ ×ˢ Metric.ball (E₀ : ℂ) ε₂ :=
    ⟨Metric.ball_subset_ball (min_le_right _ _) hp.1,
      Metric.ball_subset_ball (min_le_right _ _) hp.2⟩
  have hψ_pair := isNormalizedCircleEigenstate_iff.mp hψ
  have heven : ∀ k : ℤ, fourierMoment ψ (-k) = fourierMoment ψ k :=
    fourierMoment_neg_eq (continuous_cosinePotential lam) (cosinePotential_even lam) ha hψ_pair.1
  have ht0 : fourierMoment ψ 0 = 1 := fourierMoment_zero_eq_one hψ_pair.2
  have hmom_eq : ∀ k : ℤ, fourierMoment ψ k = cosineBootstrapMoment p k := by
    rcases ne_or_eq lam 0 with hlam | rfl
    · have hp1_ne : p.1 ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
      have hfn := (huniq p hp₁ hp1_ne (fourierMoment ψ)
        (cosinePotential_moment_recurrence hψ_pair.1) heven ht0
        ⟨1, fun n ↦ norm_fourierMoment_le_one hψ_pair.2 (n : ℤ)⟩).1
      exact fun k ↦ congrFun hfn k
    · have hrec := isCosineMomentRec_iff.mp (cosinePotential_moment_recurrence hψ_pair.1)
      have hden_ne : ∀ m : ℕ, cosineCFDen (E : ℂ) m ≠ 0 := fun m ↦ by
        have hd := (hden_convs ((0 : ℂ), (E : ℂ))
          (by simpa only [p, Complex.ofReal_zero] using hp₁) (m + 1)).1 m (by omega)
        rwa [GenContFract.backwardEval_self, add_zero] at hd
      have hpos_zero : ∀ m : ℕ, fourierMoment ψ ((m + 1 : ℕ) : ℤ) = 0 := fun m ↦ by
        have hm := hrec ((m + 1 : ℕ) : ℤ)
        simp only [Complex.ofReal_zero, zero_mul, add_zero] at hm
        have hcoef : 2 * (((m + 1 : ℕ) : ℤ) : ℂ) * (E : ℂ) -
            (((m + 1 : ℕ) : ℤ) : ℂ) ^ 3 / 4 ≠ 0 := by
          intro hc
          apply hden_ne m
          rw [cosineCFDen_apply]
          push_cast at hc ⊢
          linear_combination -4 * hc
        exact (mul_eq_zero.mp hm).resolve_left hcoef
      intro k
      have hbasic := cosineBootstrapMoment_basic (0, (E : ℂ)) (E : ℂ) k
      have hp0 : p = (0, (E : ℂ)) := by simp [p]
      rw [hp0]
      rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = -((m + 1 : ℕ) : ℤ) :=
          ⟨(-k - 1).toNat, by omega⟩
        rw [heven, hpos_zero m, hbasic.2.2 (by omega)]
      · rw [ht0, hbasic.1]
      · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) :=
          ⟨(k - 1).toNat, by omega⟩
        rw [hpos_zero m, hbasic.2.2 (by omega)]
  have ht1_eq : fourierMoment ψ 1 = cosineBootstrapMomentOne p := by
    rw [hmom_eq 1, (hmom_rec p hp₁).2]
  have ht_real : ∀ k : ℤ, ((fourierMoment ψ k).re : ℂ) = cosineBootstrapMoment p k := fun k ↦
    (ofReal_re_eq_of_conj_of_even (fourierMoment_neg_eq_conj ψ) heven k).trans (hmom_eq k)
  obtain ⟨_, _, hcur_r⟩ := cosinePotential_normalized_current_sq_eq_tsum ha hψ
  have hcur_c : (((2 * Real.pi * probCurrent a ψ 0) ^ 2 : ℝ) : ℂ) =
      cosineBootstrapCurrentSq p := by
    rw [hcur_r, cosineBootstrapCurrentSq_apply, Complex.ofReal_add, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_ofNat, Complex.ofReal_tsum, Complex.ofReal_tsum]
    have hs1 : (∑' n : ℕ,
        (((4 * E - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2) *
          (fourierMoment ψ (n + 1)).re ^ 2 : ℝ) : ℂ)) =
        ∑' n : ℕ, (4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2)) *
          cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) ^ 2 := by
      refine tsum_congr fun n ↦ ?_
      have hn1 : ((fourierMoment ψ (n + 1)).re : ℂ) =
          cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using ht_real ((n : ℤ) + 1)
      have hcoef : ((4 * E - (3 / 2 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) =
          4 * p.2 - (3 / 2 : ℂ) * (((n + 1 : ℕ) : ℂ) ^ 2) := by
        dsimp only [p]; push_cast; ring
      rw [Complex.ofReal_mul, Complex.ofReal_pow, hcoef, hn1]
    have hs2 : (∑' n : ℕ,
        (((fourierMoment ψ n).re * (fourierMoment ψ (n + 1)).re : ℝ) : ℂ)) =
        ∑' n : ℕ, cosineBootstrapMoment p (n : ℤ) *
          cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) := by
      refine tsum_congr fun n ↦ ?_
      have hn0 : ((fourierMoment ψ n).re : ℂ) = cosineBootstrapMoment p (n : ℤ) := ht_real n
      have hn1 : ((fourierMoment ψ (n + 1)).re : ℂ) =
          cosineBootstrapMoment p ((n + 1 : ℕ) : ℤ) := by
        simpa only [Nat.cast_add, Nat.cast_one] using ht_real ((n : ℤ) + 1)
      rw [Complex.ofReal_mul, hn0, hn1]
    rw [hs1, hs2]
  exact ⟨hmom_eq, ht1_eq, hcur_c, hana_one p hp₁, hana_sq p hp₂⟩

/-! ### 3. Joint Intended-Domain Non-Vacuity at `E₀ = 1 / 32` -/

/-- The quarter-zone benchmark energy `E₀ = 1 / 32` is non-resonant:
`n^2 ≠ 8 * (1 / 32)` for every integer `n ≥ 1`. -/
theorem nonresonant_one_div_thirtyTwo :
    ∀ n : ℕ, 1 ≤ n → (n : ℂ) ^ 2 ≠ 8 * ((1 / 32 : ℝ) : ℂ) := by
  intro n hn heq
  have hc : (((n : ℝ) ^ 2 : ℝ) : ℂ) = ((8 * (1 / 32 : ℝ) : ℝ) : ℂ) := by
    push_cast at heq ⊢
    exact heq
  have hre : (n : ℝ) ^ 2 = 8 * (1 / 32 : ℝ) := Complex.ofReal_injective hc
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  nlinarith

private lemma exists_ball_cosineBootstrapMomentOne_ne_zero :
    ∃ δ > 0, ∀ {lam : ℝ}, 0 < lam → lam < δ →
      cosineBootstrapMomentOne ((lam : ℂ), ((1 / 32 : ℝ) : ℂ)) ≠ 0 := by
  set E₀ : ℂ := ((1 / 32 : ℝ) : ℂ)
  have hderiv := hasDerivAt_cosineBootstrapMomentOne_zero nonresonant_one_div_thirtyTwo
  have hval : (4 / (1 - 8 * E₀) : ℂ) = (16 / 3 : ℂ) := by
    dsimp only [E₀]; push_cast; norm_num
  rw [hval, hasDerivAt_iff_tendsto_slope_zero] at hderiv
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.tendsto_nhdsWithin_nhds.mp hderiv 1 zero_lt_one
  refine ⟨δ, hδ, fun {lam} hlam_pos hlam_lt hzero ↦ ?_⟩
  have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam_pos.ne'
  have hdist : dist (lam : ℂ) 0 < δ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    exact hlam_lt
  have hsl := hball hne hdist
  change dist ((lam : ℂ)⁻¹ •
      (cosineBootstrapMomentOne (0 + (lam : ℂ), E₀) - cosineBootstrapMomentOne (0, E₀)))
      (16 / 3 : ℂ) < 1 at hsl
  rw [zero_add, hzero, cosineBootstrapMomentOne_zero_left, sub_self, smul_zero,
    dist_zero_left] at hsl
  have hn : ‖(16 / 3 : ℂ)‖ = (16 / 3 : ℝ) := by norm_num
  linarith

private lemma exists_ball_cosineBootstrapCurrentSq_lt_one :
    ∃ δ > 0, ∀ {lam : ℝ}, 0 < lam → lam < δ →
      ‖cosineBootstrapCurrentSq ((lam : ℂ), ((1 / 32 : ℝ) : ℂ))‖ < 1 := by
  set E₀ : ℂ := ((1 / 32 : ℝ) : ℂ)
  have hcont : ContinuousAt (fun z : ℂ ↦ cosineBootstrapCurrentSq (z, E₀)) 0 :=
    (analyticAt_cosineBootstrapCurrentSq_of_nonresonant
      nonresonant_one_div_thirtyTwo).2.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  refine ⟨δ, hδ, fun {lam} hlam_pos hlam_lt ↦ ?_⟩
  have hdist : dist (lam : ℂ) 0 < δ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    exact hlam_lt
  have hd := hball hdist
  rw [dist_eq_norm, cosineBootstrapCurrentSq_zero_left] at hd
  have h0_norm : ‖2 * E₀‖ = (1 / 16 : ℝ) := by
    dsimp only [E₀]; push_cast; norm_num
  have htri : ‖cosineBootstrapCurrentSq ((lam : ℂ), E₀)‖ ≤
      ‖cosineBootstrapCurrentSq ((lam : ℂ), E₀) - 2 * E₀‖ + ‖2 * E₀‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (cosineBootstrapCurrentSq ((lam : ℂ), E₀) - 2 * E₀) (2 * E₀)
  linarith

/-- **Joint Intended-Domain Cosine Bootstrap Theorem**: there exist a positive coupling `lam > 0`,
a Brillouin-zone interior quasimomentum `a ∈ (-1/2, 1/2)` with `a ≠ 0` and `2 * a ∉ ℤ`, and a
normalized circle eigenstate `ψ` of `cosinePotential lam` at `E = 1 / 32` jointly realizing:
- Floquet band admissibility `|circleHillDiscriminant (cosinePotential lam) (1 / 32)| < 1`;
- non-degenerate current bounds `0 < probCurrent a ψ 0 < 1` and `fourierMoment ψ 1 ≠ 0`;
- continued-fraction convergence `convs → fourierMoment ψ 1` and exact agreement of all moments
  and `(2π J)^2` with the jointly complex-analytic bootstrap functions;
- global nodeless polar decomposition `ψ = R e^{i W}` anchored at `W(-π) = 0`, Fourier density
  series reconstruction, and Brillouin-zone holonomy folding `Int.fract a`. -/
theorem exists_joint_cosine_bootstrap_solution :
    ∃ lam : ℝ, ∃ a : ℝ, ∃ ψ : ℝ → ℂ,
      0 < lam ∧ a ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ a ≠ 0 ∧ (¬ ∃ m : ℤ, (2 : ℝ) * a = m) ∧
      |circleHillDiscriminant (cosinePotential lam) (1 / 32)| < 1 ∧
      IsNormalizedCircleEigenstate (cosinePotential lam) a (1 / 32) ψ ∧
      0 < probCurrent a ψ 0 ∧ probCurrent a ψ 0 < 1 ∧ fourierMoment ψ 1 ≠ 0 ∧
      Tendsto (cosineContFract (lam : ℂ) ((1 / 32 : ℝ) : ℂ)).convs atTop
        (𝓝 (fourierMoment ψ 1)) ∧
      (∀ k : ℤ,
        fourierMoment ψ k = cosineBootstrapMoment ((lam : ℂ), ((1 / 32 : ℝ) : ℂ)) k) ∧
      (((2 * Real.pi * probCurrent a ψ 0) ^ 2 : ℝ) : ℂ) =
        cosineBootstrapCurrentSq ((lam : ℂ), ((1 / 32 : ℝ) : ℂ)) ∧
      AnalyticAt ℂ cosineBootstrapMomentOne ((lam : ℂ), ((1 / 32 : ℝ) : ℂ)) ∧
      AnalyticAt ℂ cosineBootstrapCurrentSq ((lam : ℂ), ((1 / 32 : ℝ) : ℂ)) ∧
      (∀ θ : ℝ,
        ψ θ = (polarAmplitude ψ θ : ℂ) * Complex.exp (Complex.I * (polarPhase a ψ θ : ℂ))) ∧
      polarPhase a ψ (-Real.pi) = 0 ∧
      (∀ θ : ℝ,
        HasSum (fun n : ℤ ↦
          (fourierMoment ψ n / (2 * Real.pi)) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)))
          (probDensity ψ θ : ℂ)) ∧
      Int.fract a =
        Int.fract ((probCurrent a ψ 0 / (2 * Real.pi)) *
          ∫ t in -Real.pi..Real.pi, (probDensity ψ t)⁻¹) := by
  obtain ⟨δ₁, hδ₁, ε₁, hε₁, hbridge⟩ :=
    exists_polydisc_eigenstate_eq_cosineBootstrap nonresonant_one_div_thirtyTwo
  obtain ⟨δ₂, hδ₂, hm1_ne⟩ := exists_ball_cosineBootstrapMomentOne_ne_zero
  obtain ⟨δ₃, hδ₃, hsq_lt⟩ := exists_ball_cosineBootstrapCurrentSq_lt_one
  obtain ⟨lam, a, ψ, hlam_pos, hlam_lt, ha_mem, ha_ne, ha_int, hΔ, hψ_trig, hJ_pos, hpol_all⟩ :=
    exists_cosine_bloch_witness (lt_min hδ₁ (lt_min hδ₂ hδ₃))
  rw [← cosinePotential_def lam] at hΔ hψ_trig
  have hlam_δ₁ : lam < δ₁ := hlam_lt.trans_le (min_le_left _ _)
  have hlam_δ₂ : lam < δ₂ := hlam_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlam_δ₃ : lam < δ₃ := hlam_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hp_mem : ((lam : ℂ), ((1 / 32 : ℝ) : ℂ)) ∈
      Metric.ball (0 : ℂ) δ₁ ×ˢ Metric.ball ((1 / 32 : ℝ) : ℂ) ε₁ := by
    refine ⟨?_, Metric.mem_ball_self hε₁⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    exact hlam_δ₁
  obtain ⟨hmom_eq, ht1_eq, hcur_eq, hana_m1, hana_sq⟩ := hbridge hp_mem ha_int hψ_trig
  have ht1_ne : fourierMoment ψ 1 ≠ 0 := ht1_eq ▸ hm1_ne hlam_pos hlam_δ₂
  have hJ_lt_one : probCurrent a ψ 0 < 1 := by
    have hnorm_lt : ‖(((2 * Real.pi * probCurrent a ψ 0) ^ 2 : ℝ) : ℂ)‖ < 1 :=
      hcur_eq ▸ hsq_lt hlam_pos hlam_δ₃
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hnorm_lt
    have hpi_gt : 3 < Real.pi := Real.pi_gt_three
    have h2piJ_pos : 0 < 2 * Real.pi * probCurrent a ψ 0 := by positivity
    have h2piJ_lt : 2 * Real.pi * probCurrent a ψ 0 < 1 := by nlinarith
    nlinarith
  have hconv := (tendsto_cosineContFract_fourierMoment_one hlam_pos.ne' hψ_trig).1
  have hpolar : ∀ θ : ℝ,
      ψ θ = (polarAmplitude ψ θ : ℂ) * Complex.exp (Complex.I * (polarPhase a ψ θ : ℂ)) :=
    fun θ ↦ (hpol_all θ).2
  have hW_pi : polarPhase a ψ (-Real.pi) = 0 := by simp [polarPhase_apply]
  have hψ_eig := (isNormalizedCircleEigenstate_iff.mp hψ_trig).1
  have heven := fourierMoment_neg_eq (continuous_cosinePotential lam) (cosinePotential_even lam)
    ha_int hψ_eig
  have hhasSum := fun θ : ℝ ↦
    hasSum_fourierMoment_probDensity (continuous_cosinePotential lam) hψ_eig heven θ
  obtain ⟨_, _, _, hR_pos, _, _, hR_diff, _, hW_diff, _, _, _, _⟩ :=
    exists_polar_lift_of_current_ne_zero hψ_eig hJ_pos.ne'
  have hfract := (holonomy_mod_one_eq_integral_inv_probDensity hψ_eig hpolar hR_diff hW_diff
    (fun θ ↦ (hR_pos θ).ne')).2.2
  exact ⟨lam, a, ψ, hlam_pos, ha_mem, ha_ne, ha_int, hΔ, hψ_trig, hJ_pos, hJ_lt_one, ht1_ne,
    hconv, hmom_eq, hcur_eq, hana_m1, hana_sq, hpolar, hW_pi, hhasSum, hfract⟩

/-! ### 4. Genuine-Carrier Counterexamples to Source Equations -/

/-- **Counterexample to the minus-sign kinetic-momentum commutator expectation**: there exist
`lam > 0`, `a ∈ (-1/2, 1/2)` with `2 * a ∉ ℤ`, and a normalized circle eigenstate `ψ` of
`cosinePotential lam` at `E = 1 / 32` with `probCurrent a ψ 0 > 0` such that at `n = 1`,
`∫_{-π}^{π} ψ*(θ) (n p̃(e^{i n θ} ψ)(θ) - n e^{i n θ} p̃(ψ)(θ)) dθ ≠ 0`. -/
theorem exists_counterexample_eq_prob_cons :
    ∃ lam : ℝ, ∃ a : ℝ, ∃ ψ : ℝ → ℂ,
      0 < lam ∧ a ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ (¬ ∃ m : ℤ, (2 : ℝ) * a = m) ∧
      IsNormalizedCircleEigenstate (cosinePotential lam) a (1 / 32) ψ ∧
      0 < probCurrent a ψ 0 ∧
      let n : ℤ := 1
      (∫ θ in -Real.pi..Real.pi,
        starRingEnd ℂ (ψ θ) *
          ((n : ℂ) * kinMomentum a
              (fun t ↦ Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) * ψ t) θ -
            (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ)) *
              kinMomentum a ψ θ)) ≠ 0 := by
  obtain ⟨lam, a, ψ, hlam, ha_mem, _, ha_int, _, hψ, hJ_pos, _, ht1_ne, _⟩ :=
    exists_joint_cosine_bootstrap_solution
  refine ⟨lam, a, ψ, hlam, ha_mem, ha_int, hψ, hJ_pos, ?_⟩
  dsimp only
  have hcomm :=
    kinMomentum_comm_exp_expectation a (isNormalizedCircleEigenstate_iff.mp hψ).1.2.1 1
  have hrew : (fun θ : ℝ ↦ starRingEnd ℂ (ψ θ) *
      (((1 : ℤ) : ℂ) * kinMomentum a
          (fun t ↦ Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ)) * ψ t) θ -
        ((1 : ℤ) : ℂ) * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) *
          kinMomentum a ψ θ)) =
      fun θ : ℝ ↦ ((1 : ℤ) : ℂ) * (starRingEnd ℂ (ψ θ) *
        (kinMomentum a
            (fun t ↦ Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (t : ℂ)) * ψ t) θ -
          Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) * kinMomentum a ψ θ)) := by
    ext θ; ring
  rw [hrew, intervalIntegral.integral_const_mul, hcomm]
  simpa using ht1_ne

/-- **Counterexample to the unscaled sine-series phase formula**: there exist `lam > 0`,
`a ∈ (-1/2, 1/2)` with `2 * a ∉ ℤ`, a normalized circle eigenstate `ψ` of `cosinePotential lam`
at `E = 1 / 32` with `probCurrent a ψ 0 > 0`, anchored polar phase `polarPhase a ψ (-π) = 0`,
and global polar decomposition `ψ = R e^{i W}`, together with an interior angle
`θ₀ ∈ (-π, π)` at which `W(θ₀)` strictly differs from
`(J b_0 - a)(θ₀ + π) + 2 ∑_{n=1}^∞ (b_n / n) sin(n θ₀)`. -/
theorem exists_counterexample_eq_sinedormula :
    ∃ lam : ℝ, ∃ a : ℝ, ∃ ψ : ℝ → ℂ, ∃ θ₀ ∈ Set.Ioo (-Real.pi) Real.pi,
      0 < lam ∧ a ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ (¬ ∃ m : ℤ, (2 : ℝ) * a = m) ∧
      IsNormalizedCircleEigenstate (cosinePotential lam) a (1 / 32) ψ ∧
      0 < probCurrent a ψ 0 ∧
      (∀ θ : ℝ,
        ψ θ = (polarAmplitude ψ θ : ℂ) * Complex.exp (Complex.I * (polarPhase a ψ θ : ℂ))) ∧
      polarPhase a ψ (-Real.pi) = 0 ∧
      polarPhase a ψ θ₀ ≠
        (probCurrent a ψ 0 * (invDensityMoment ψ 0).re - a) * (θ₀ + Real.pi) +
          2 * ∑' n : ℕ,
            ((invDensityMoment ψ (n + 1)).re / ((n + 1 : ℕ) : ℝ)) *
              Real.sin (((n + 1 : ℕ) : ℝ) * θ₀) := by
  obtain ⟨lam, a, ψ, hlam, ha_mem, _, ha_int, _, hψ, hJ_pos, hJ_lt_one, ht1_ne, _, _, _, _, _,
      hpolar, hW_pi, _, _⟩ := exists_joint_cosine_bootstrap_solution
  have hψ_eig := (isNormalizedCircleEigenstate_iff.mp hψ).1
  obtain ⟨_, _, _, hR_pos, hR_sq, _, hR_diff, _, hW_diff, _, _, hdW_rel, _⟩ :=
    exists_polar_lift_of_current_ne_zero hψ_eig hJ_pos.ne'
  set J : ℝ := probCurrent a ψ 0
  set b₀ : ℝ := (invDensityMoment ψ 0).re
  let S : ℝ → ℝ := fun θ ↦ ∑' n : ℕ,
    ((invDensityMoment ψ (n + 1)).re / ((n + 1 : ℕ) : ℝ)) * Real.sin (((n + 1 : ℕ) : ℝ) * θ)
  have hR_even : ∀ θ : ℝ, polarAmplitude ψ (-θ) = polarAmplitude ψ θ := fun θ ↦ by
    simp only [polarAmplitude_apply,
      probDensity_neg_eq (continuous_cosinePotential lam) (cosinePotential_even lam) ha_int
        hψ_eig θ]
  have hex_θ₀ : ∃ θ₀ ∈ Set.Ioo (-Real.pi) Real.pi,
      polarPhase a ψ θ₀ ≠ (J * b₀ - a) * (θ₀ + Real.pi) + 2 * S θ₀ := by
    by_contra! hall
    have hS_zero : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, S θ = 0 := fun θ hθ ↦ by
      have htrue := (phase_sub_eq_sine_tsum (continuous_cosinePotential lam) hψ_eig hpolar
        hR_diff hW_diff (fun t ↦ (hR_pos t).ne') hR_even θ).2
      rw [hW_pi, sub_zero] at htrue
      have hfalse := hall θ hθ
      have hdiff : 2 * (J - 1) * S θ = 0 := by
        dsimp only [J, b₀, S] at htrue hfalse ⊢
        linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (by linarith)
    have hW_aff : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        polarPhase a ψ θ = (J * b₀ - a) * (θ + Real.pi) := fun θ hθ ↦ by
      rw [hall θ hθ, hS_zero θ hθ, mul_zero, add_zero]
    have hμ_const_Ioo : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
        probDensity ψ θ = b₀⁻¹ := fun θ hθ ↦ by
      have hev : polarPhase a ψ =ᶠ[𝓝 θ] fun t : ℝ ↦ (J * b₀ - a) * (t + Real.pi) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Set.Ioo (-Real.pi) Real.pi, isOpen_Ioo.mem_nhds hθ, hW_aff⟩
      have hd_aff : HasDerivAt (fun t : ℝ ↦ (J * b₀ - a) * (t + Real.pi)) (J * b₀ - a) θ :=
        (((hasDerivAt_id θ).add_const Real.pi).const_mul (J * b₀ - a)).congr_deriv (mul_one _)
      have hdW : deriv (polarPhase a ψ) θ = J * b₀ - a := hev.deriv_eq.trans hd_aff.deriv
      have hrel := hdW_rel θ
      rw [hdW, hR_sq θ] at hrel
      have hμ_pos : 0 < probDensity ψ θ := by rw [← hR_sq θ]; exact sq_pos_of_pos (hR_pos θ)
      have hbμ : b₀ * probDensity ψ θ = 1 := by
        have h1 : J * b₀ = J / probDensity ψ θ := by dsimp only [J] at hrel ⊢; linarith
        have h2 : J * (b₀ * probDensity ψ θ) = J := by
          calc J * (b₀ * probDensity ψ θ) = (J * b₀) * probDensity ψ θ := by ring
            _ = (J / probDensity ψ θ) * probDensity ψ θ := by rw [h1]
            _ = J := div_mul_cancel₀ J hμ_pos.ne'
        exact mul_left_cancel₀ hJ_pos.ne' (by linarith)
      exact eq_inv_of_mul_eq_one_right hbμ
    have hμ_cont : Continuous (probDensity ψ) :=
      Complex.continuous_normSq.comp hψ_eig.2.1.continuous
    have hIcc : Set.Icc (-Real.pi) Real.pi ⊆ {θ : ℝ | probDensity ψ θ = b₀⁻¹} := by
      rw [← closure_Ioo (by linarith [Real.pi_pos] : (-Real.pi : ℝ) ≠ Real.pi)]
      exact closure_minimal hμ_const_Ioo (isClosed_eq hμ_cont continuous_const)
    have ht1_zero : fourierMoment ψ 1 = 0 := by
      rw [fourierMoment_apply]
      have hcongr : ∫ θ in -Real.pi..Real.pi,
          Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (θ : ℂ)) * (probDensity ψ θ : ℂ) =
          ∫ θ in -Real.pi..Real.pi,
            (b₀⁻¹ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
        refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
        rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        have hμθ : probDensity ψ θ = b₀⁻¹ := hIcc hθ
        rw [hμθ, Int.cast_one, mul_one, Complex.ofReal_inv, mul_comm]
      rw [hcongr, intervalIntegral.integral_const_mul, integral_exp_I_two_pi_eq_zero, mul_zero]
    exact ht1_ne ht1_zero
  obtain ⟨θ₀, hθ₀_mem, hθ₀_ne⟩ := hex_θ₀
  exact ⟨lam, a, ψ, θ₀, hθ₀_mem, hlam, ha_mem, ha_int, hψ, hJ_pos, hpolar, hW_pi, hθ₀_ne⟩

end CircleSchrodinger

end Papers.arxiv_2610_36031
