module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: İsmail Burak Ateş, Şengül Kuru, Javier
   Negro, Efe Serbest, "Pöschl-Teller type of Jaynes-Cummings Hamiltonians: SUSY
   transformations", arXiv:2610.39401 (v1), https://arxiv.org/abs/2610.39401v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39401.HJCInversion
public import Papers.arxiv_2610_39401.TJCInversion

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

Non-vacuity joint-satisfiability witnesses for the four illustrative parameter regimes and
explicit counterexamples paired with sharp repairs for five source discrepancies in
`arXiv:2610.39401v1`,
under standard Lean axioms:

## Main declarations

* `Papers.arxiv_2610_39401.fig1_tpt_witness`: trigonometric Pöschl–Teller hierarchy witness
  (`ℓ = 3, β = 1, δ = 8, k = 4`), verifying non-zero ground/excited states, bare and dressed
  energies, `k = 4` partner detuning `√104`, partner intertwining, and isospectrality.
* `Papers.arxiv_2610_39401.fig2_tjc_witness`: trigonometric Jaynes–Cummings coherent witness
  (`ℓ = 20, β = 1, δ = 0, z = 20, k ∈ {0, 1, 4}`), verifying unit coherent norm, positive mean
  excitation `n̄`, positive Rabi frequencies and classical/revival times, and the `k = 1`
  collapse plateau numerator `39`.
* `Papers.arxiv_2610_39401.fig3_hpt_witness`: hyperbolic Pöschl–Teller hierarchy witness
  (`ℓ = 6, β = 1, δ ∈ {2, 0}`), verifying `L²(ℝ)` bound-state orthonormality, ground and dressed
  eigenstates, resonant impossibility of `k > 0` partners, and `k = -1` partner existence.
* `Papers.arxiv_2610_39401.fig4_hjc_witness`: hyperbolic Jaynes–Cummings coherent witness
  (`ℓ = 8, β = 1, δ = 0, ξ = 1, k ∈ {-1, -2}`), verifying unit coherent evolution, exact
  expectation identity, and positive partner plateau from `k(k + 2ℓ + 2) = -17` over a negative
  denominator.
* `Papers.arxiv_2610_39401.erratum_free7_counterexample`,
  `Papers.arxiv_2610_39401.erratum_athsol_counterexample`,
  `Papers.arxiv_2610_39401.erratum_line538_counterexample`,
  `Papers.arxiv_2610_39401.erratum_line914_counterexample`,
  `Papers.arxiv_2610_39401.erratum_line999_counterexample`: Case-1 source discrepancies refutations
  paired with their sharp proved repairs.

## Source correspondence

- Compiled source `26_JC_PT_29octubre_arxiv.tex` (`arXiv:2610.39401v1`):
  - Fig. 1 (`lines 347–352`, `fig1a.pdf`, `fig1c.pdf`), Fig. 2 (`lines 598–600`,
    `fig2a–fig2c.pdf`), Fig. 3 (`lines 718–722`, `fig3a–fig3b.pdf`), Fig. 4 (`lines 1012–1016`,
    `fig4a–fig4b.pdf`).
  - Errata: `\ref{free7}` (`lines 389–404`), `\ref{athsol}` (`lines 411–415`), `cos(2 Ω t)`
    (`line 538`), `λ_ℓ = -ℓ²` (`line 914`), and `\ref{wa}` / `W_{ℓ+k}^n(t, δ)` (`lines 973, 987,
    999`).

## Formalization Notes

See the five counterexamples and paired sharp repairs below.
-/

public section

open Complex MeasureTheory
open scoped ComplexConjugate

namespace Papers.arxiv_2610_39401

/-! ### 1. Intended-Domain Joint-Satisfiability Non-Vacuity Witnesses -/

private lemma tptEigenSmooth_ground_zero_at_zero_ne (ℓ : ℕ) : tptEigenSmooth ℓ 0 0 ≠ 0 := by
  rw [tptEigenSmooth_apply ℓ 0 zero_mem_tptInterval, tptEigenFn_apply, Real.cos_zero, one_pow,
    one_mul, tptPoly_zero, Polynomial.eval_C, Complex.ofReal_ne_zero]
  exact (tptGroundNormConst_pos ℓ).ne'

private lemma tptEigenSmooth_ground_zero_ne (ℓ : ℕ) : tptEigenSmooth ℓ 0 ≠ 0 := by
  intro h0
  exact tptEigenSmooth_ground_zero_at_zero_ne ℓ
    (by simpa [SmoothTPT.zero_apply] using congrArg (fun g : SmoothTPT ↦ g 0) h0)

private lemma tptEigenSmooth_two_one_ne : tptEigenSmooth 2 1 (Real.pi / 4) ≠ 0 := by
  have hx : Real.pi / 4 ∈ tptInterval := by
    rw [mem_tptInterval_iff]; constructor <;> linarith [Real.pi_pos]
  rw [tptEigenSmooth_apply 2 1 hx, tptEigenFn_apply, tptPoly_succ, tptPoly_zero]
  simp only [Polynomial.derivative_C, mul_zero, sub_zero, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_ne_zero]
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := cos_ne_zero_of_mem_tptInterval hx
  have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hsq : Real.sqrt (((2 + 0 + 1 : ℕ) : ℝ) ^ 2 - (2 : ℝ) ^ 2) ≠ 0 := by norm_num
  have hgn : tptGroundNormConst 3 ≠ 0 := (tptGroundNormConst_pos 3).ne'
  positivity

private lemma hjcCoherentInversion_zero_at {ℓ : ℕ} {k : ℤ} (hm : 1 ≤ (ℓ : ℤ) + k) (ξ : ℂ)
    (δ β : ℝ) : hjcCoherentInversion ℓ k ξ δ β 0 = 1 := by
  have hm1 : 1 ≤ ((ℓ : ℤ) + k).toNat := by omega
  rw [hjcCoherentInversion_eq_inner, hjcCoherentEvolution_zero, hjcCoherentInitial_apply,
    inner_sigma3Lp, Complex.ofReal_re]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    norm_hptCoherentState hm1 ξ, one_pow]

/-- Joint-satisfiability non-vacuity witness on `tptHierarchy` for the trigonometric
Pöschl–Teller parameter regime `ℓ = 3, β = 1, δ = 8, k = 4`, verifying non-trivial ground and
dressed eigenstates, exact bare/dressed energies, partner detuning `√104`, partner intertwining,
and isospectrality. -/
theorem fig1_tpt_witness :
    tptGroundSmooth 3 ≠ 0 ∧
      tptHierarchy.lam 3 = 9 ∧
      dressedEnergy tptHierarchy 3 8 1 0 (-1) = 1 ∧
      gJCHam tptHierarchy 3 8 1 (0, tptGroundSmooth 3) = (1 : ℂ) • (0, tptGroundSmooth 3) ∧
      incPartnerDetuning tptHierarchy 3 8 1 4 = Real.sqrt 104 ∧
      tptHierarchy.lam (3 + 4) - incPartnerDetuning tptHierarchy 3 8 1 4 = 49 - Real.sqrt 104 ∧
      49 - Real.sqrt 104 = dressedEnergy tptHierarchy 3 8 1 4 (-1) ∧
      dressedEnergy tptHierarchy 3 8 1 1 1 = 16 + Real.sqrt 71 ∧
      dressedEnergy tptHierarchy 3 8 1 1 (-1) = 16 - Real.sqrt 71 ∧
      (∀ (n : ℕ) (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
        gJCHam tptHierarchy 3 8 1 (dressedState tptHierarchy tptGroundSmooth 3 8 1 (n + 1) sgn) =
          (dressedEnergy tptHierarchy 3 8 1 (n + 1) sgn : ℂ) •
            dressedState tptHierarchy tptGroundSmooth 3 8 1 (n + 1) sgn) ∧
      (∀ k : ℕ,
        incPartnerHam tptHierarchy 3 8 1 (k : ℤ) ∘ₗ
            incMatrixAp tptHierarchy (3 + (k : ℤ))
              (incPartnerDetuning tptHierarchy 3 8 1 k) 1 =
          incMatrixAp tptHierarchy (3 + (k : ℤ))
              (incPartnerDetuning tptHierarchy 3 8 1 k) 1 ∘ₗ
            gJCHam tptHierarchy ((3 + (k : ℤ)) + 1)
              (incPartnerDetuning tptHierarchy 3 8 1 ((k : ℤ) + 1)) 1) ∧
      (∀ (n : ℕ) (sgn : ℝ),
        dressedEnergy tptHierarchy (3 + 4) (incPartnerDetuning tptHierarchy 3 8 1 4) 1 n sgn =
          dressedEnergy tptHierarchy 3 8 1 (4 + n) sgn) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, tptGroundSmooth_natCast]
    exact tptEigenSmooth_ground_zero_ne 3
  · simp [tptHierarchy_lam]; norm_num
  · rw [dressedEnergy_def]; simp; norm_num
  · have hg := gJCHam_groundState tptHierarchy (tptAMinusSmooth_tptGroundSmooth 3) 8 1
    rw [tptHierarchy_lam] at hg; convert hg using 2; norm_num
  · rw [incPartnerDetuning_def]; simp; norm_num
  · rw [incPartnerDetuning_def]; simp; norm_num
  · rw [dressedEnergy_def]; simp; norm_num; ring
  · rw [dressedEnergy_def]; simp; norm_num
  · rw [dressedEnergy_def]; simp; norm_num; ring
  · intro n sgn hsgn
    have hpos : 0 < tptHierarchy.lam (3 + ((n + 1 : ℕ) : ℤ)) - tptHierarchy.lam 3 := by
      rw [tptHierarchy_lam, tptHierarchy_lam]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    exact gJCHam_dressedState tptHierarchy tptAMinusSmooth_tptGroundSmooth hpos 8 1 sgn hsgn
  · intro k
    have hk : 0 ≤ (8 : ℝ) ^ 2 + 1 ^ 2 *
        (tptHierarchy.lam (3 + (k : ℤ)) - tptHierarchy.lam 3) := by
      rw [tptHierarchy_lam, tptHierarchy_lam]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hsucc : 0 ≤ (8 : ℝ) ^ 2 + 1 ^ 2 *
        (tptHierarchy.lam (3 + ((k : ℤ) + 1)) - tptHierarchy.lam 3) := by
      rw [tptHierarchy_lam, tptHierarchy_lam]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact incPartnerHam_step_intertwine tptHierarchy 3 8 1 k one_ne_zero hk hsucc
  · intro n sgn
    have hnonneg : 0 ≤ (8 : ℝ) ^ 2 + 1 ^ 2 *
        (tptHierarchy.lam (3 + ((4 : ℕ) : ℤ)) - tptHierarchy.lam 3) := by
      rw [tptHierarchy_lam, tptHierarchy_lam]; norm_num
    exact incPartnerHam_isospectral tptHierarchy 3 8 1 4 n sgn hnonneg

/-- Joint-satisfiability non-vacuity witness for the trigonometric Jaynes–Cummings coherent regime
`ℓ = 20, β = 1, δ = 0, z = 20, k ∈ {0, 1, 4}`, verifying unit coherent norm, strict
positivity of mean excitation, Rabi frequencies, classical and revival times, and the `k = 1`
collapse plateau numerator `39`. -/
theorem fig2_tjc_witness (t : ℝ) :
    ‖tptCoherentState 20 20‖ = 1 ∧
      0 < tptMeanExcitation 20 20 ∧
      0 < tjcClassicalTime 20 0 20 0 1 ∧
      0 < tjcRevivalTime 20 0 20 0 1 ∧
      (∀ k : ℤ, k = 0 ∨ k = 1 ∨ k = 4 →
        ‖tjcCoherentEvolution 20 k 20 0 1 t‖ = 1 ∧
          tjcCoherentInversion 20 k 20 0 1 t =
            (inner ℂ (tjcCoherentEvolution 20 k 20 0 1 t)
              (sigma3Lp _ _ (tjcCoherentEvolution 20 k 20 0 1 t))).re) ∧
      (1 : ℝ) * ((1 : ℝ) + 2 * (20 : ℝ) - 2) = 39 ∧
      (∀ n : ℕ, 0 < tjcRabiFreq 20 n 1 0 1 ∧
        tjcAtomicInversion 20 n 1 0 1 t =
          (((n + 1 : ℕ) : ℝ) * ((n : ℝ) + 41) *
              Real.cos (2 * t * Real.sqrt (((n : ℝ) + 2) * ((n : ℝ) + 40))) + 39) /
            (((n : ℝ) + 2) * ((n : ℝ) + 40))) := by
  have hnbar : 0 < tptMeanExcitation 20 20 := by
    have hnorm : ‖(20 : ℂ)‖ = 20 := by norm_num
    rw [tptMeanExcitation_apply, hnorm]
    simp only [Nat.cast_ofNat]
    have hI1 : 0 < Real.besselI (2 * (20 : ℝ)) (2 * 20) :=
      Real.besselI_pos (by norm_num) (by norm_num)
    have hI2 : 0 < Real.besselI (2 * (20 : ℝ) - 1) (2 * 20) :=
      Real.besselI_pos (by norm_num) (by norm_num)
    positivity
  have hzero : ((20 : ℤ) + 0).toNat = 20 := by decide
  refine ⟨norm_tptCoherentState (by omega) 20, hnbar, ?_, ?_, ?_, by norm_num, ?_⟩
  · rw [tjcClassicalTime_eq]
    have hrad : 0 < (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * ((((0 : ℤ) : ℝ) +
        tptMeanExcitation ((20 : ℤ) + 0).toNat 20 + 1) * (((0 : ℤ) : ℝ) +
        tptMeanExcitation ((20 : ℤ) + 0).toNat 20 + 2 * (20 : ℝ) - 1)) := by
      rw [hzero]; simp only [Int.cast_zero, zero_add]; nlinarith [hnbar]
    exact div_pos Real.pi_pos (Real.sqrt_pos.mpr hrad)
  · rw [tjcRevivalTime_eq]
    have hrad : 0 < (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * ((((0 : ℤ) : ℝ) +
        tptMeanExcitation ((20 : ℤ) + 0).toNat 20 + 1) * (((0 : ℤ) : ℝ) +
        tptMeanExcitation ((20 : ℤ) + 0).toNat 20 + 2 * (20 : ℝ) - 1)) := by
      rw [hzero]; simp only [Int.cast_zero, zero_add]; nlinarith [hnbar]
    have hden : 0 < (1 : ℝ) ^ 2 * ((20 : ℝ) + ((0 : ℤ) : ℝ) +
        tptMeanExcitation ((20 : ℤ) + 0).toNat 20) := by
      rw [hzero]; simp only [Int.cast_zero, add_zero]; linarith
    exact div_pos (mul_pos Real.pi_pos (Real.sqrt_pos.mpr hrad)) hden
  · intro k hk
    have hm : 1 ≤ (20 : ℤ) + k := by rcases hk with rfl | rfl | rfl <;> omega
    exact ⟨norm_tjcCoherentEvolution hm 20 0 1 t, tjcCoherentInversion_eq_inner hm 20 0 1 t⟩
  · intro n
    have hrab : 0 < tjcRabiFreq 20 n 1 0 1 := by
      rw [tjcRabiFreq_apply]
      have hprod : 0 < (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * ((((1 : ℤ) : ℝ) + (n : ℝ) + 1) *
          (((1 : ℤ) : ℝ) + (n : ℝ) + 2 * (20 : ℝ) - 1)) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_pos two_pos (Real.sqrt_pos.mpr hprod)
    refine ⟨hrab, ?_⟩
    have hdet : 0 ≤ (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 *
        (((20 : ℝ) + ((1 : ℤ) : ℝ) - 1) ^ 2 - ((20 : ℝ) - 1) ^ 2) := by norm_num
    have hpos : 0 < (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * ((((1 : ℤ) : ℝ) + (n : ℝ) + 1) *
        (((1 : ℤ) : ℝ) + (n : ℝ) + 2 * (20 : ℝ) - 1)) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have heq := tjcAtomicInversion_eq 20 n (by omega) 0 1 t hdet hpos
    simp only [Nat.cast_ofNat, Int.cast_one] at heq
    have hden2 : (((n : ℝ) + 2) * ((n : ℝ) + 40)) ≠ 0 := by positivity
    have hrad : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (((1 : ℝ) + (n : ℝ) + 1) *
        ((1 : ℝ) + (n : ℝ) + 2 * (20 : ℝ) - 1)) =
        (((n : ℝ) + 2) * ((n : ℝ) + 40)) := by ring
    rw [heq, hrad, div_eq_div_iff hden2 hden2]
    push_cast; ring

/-- Joint-satisfiability non-vacuity witness on `hptHierarchy` for the hyperbolic Pöschl–Teller
parameter regime `ℓ = 6, β = 1, δ ∈ {2, 0}`, verifying `L²(ℝ)` bound-state orthonormality,
ground and dressed eigenstates, resonant impossibility of `k > 0` partners, and `k = -1` partner
existence and intertwining. -/
theorem fig3_hpt_witness :
    Orthonormal ℂ (fun n : Fin 6 ↦ hptBoundLp 6 n) ∧
      (0, hptGroundSmooth 6) ≠ (0 : SmoothHPT × SmoothHPT) ∧
      decGJCHam hptHierarchy 5 2 1 (0, hptGroundSmooth 6) =
        ((-38 : ℝ) : ℂ) • (0, hptGroundSmooth 6) ∧
      decGJCHam hptHierarchy 5 0 1 (0, hptGroundSmooth 6) =
        ((-36 : ℝ) : ℂ) • (0, hptGroundSmooth 6) ∧
      (∀ (n : ℕ) (δ sgn : ℝ), n < 5 → (δ = 2 ∨ δ = 0) → (sgn = 1 ∨ sgn = -1) →
        decGJCHam hptHierarchy 5 δ 1
            (decDressedState hptHierarchy hptGroundSmooth ((5 - n : ℕ) : ℤ) n δ 1 sgn) =
          (decDressedEnergy hptHierarchy 6 ((5 - n : ℕ) : ℤ) δ 1 sgn : ℂ) •
            decDressedState hptHierarchy hptGroundSmooth ((5 - n : ℕ) : ℤ) n δ 1 sgn) ∧
      (∀ k : ℤ, 0 < k →
        (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (hptHierarchy.lam 6 - hptHierarchy.lam (6 + k)) < 0 ∧
          ¬ ∃ d : ℝ, d ^ 2 =
            (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (hptHierarchy.lam 6 - hptHierarchy.lam (6 + k))) ∧
      decPartnerDetuning hptHierarchy 6 2 1 (-1) = Real.sqrt 15 ∧
      decPartnerDetuning hptHierarchy 6 0 1 (-1) = Real.sqrt 11 ∧
      (∀ (δ : ℝ), δ = 2 ∨ δ = 0 →
        decGJCHam hptHierarchy 5 δ 1 ∘ₗ
            decMatrixBp hptHierarchy 4 (decPartnerDetuning hptHierarchy 6 δ 1 (-1)) 1 =
          decMatrixBp hptHierarchy 4 (decPartnerDetuning hptHierarchy 6 δ 1 (-1)) 1 ∘ₗ
            decPartnerHam hptHierarchy 5 δ 1 (-1)) ∧
      (∀ (m : ℤ) (δ sgn : ℝ), δ = 2 ∨ δ = 0 →
        decDressedEnergy hptHierarchy (5 + (-1) + 1) m
            (decPartnerDetuning hptHierarchy 6 δ 1 (-1)) 1 sgn =
          decDressedEnergy hptHierarchy 6 m δ 1 sgn) := by
  refine ⟨orthonormal_hptBoundLp 6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hval := congrArg (fun p : SmoothHPT × SmoothHPT ↦ p.2 0) h0
    have hpos6 : (0 : ℤ) < 6 := by decide
    have hnat6 : (6 : ℤ).natAbs = 6 := by decide
    rw [hptGroundSmooth_apply, ite_eq_left_iff.mpr fun hn ↦ absurd hpos6 hn, hnat6,
      Prod.snd_zero, SmoothHPT.zero_apply] at hval
    simp only [Real.cosh_zero, Real.one_rpow, Complex.ofReal_one, mul_one,
      Complex.ofReal_eq_zero] at hval
    exact (hptGroundNormConst_pos (by omega : 1 ≤ 6)).ne' hval
  · have hann : hptHierarchy.Bm 5 (hptGroundSmooth (5 + 1)) = 0 := by
      simpa using hptBMinusSmooth_hptGroundSmooth 6
    have hg := decGJCHam_groundState hptHierarchy hann 2 1
    rw [hptHierarchy_lam] at hg
    simpa [show (5 : ℤ) + 1 = 6 by norm_num,
      show -((6 : ℝ) ^ 2) - 2 = -38 by norm_num] using hg
  · have hann : hptHierarchy.Bm 5 (hptGroundSmooth (5 + 1)) = 0 := by
      simpa using hptBMinusSmooth_hptGroundSmooth 6
    have hg := decGJCHam_groundState hptHierarchy hann 0 1
    rw [hptHierarchy_lam] at hg
    simpa [show (5 : ℤ) + 1 = 6 by norm_num,
      show -((6 : ℝ) ^ 2) - 0 = -36 by norm_num] using hg
  · intro n δ sgn hn _ hsgn
    have hshift : shiftZ ((5 - n : ℕ) : ℤ) n = 5 := by rw [shiftZ_eq]; omega
    have hpos : 0 < hptHierarchy.lam (shiftZ ((5 - n : ℕ) : ℤ) n + 1) -
        hptHierarchy.lam ((5 - n : ℕ) : ℤ) := by
      rw [hshift, hptHierarchy_lam, hptHierarchy_lam]
      have hlt : ((5 - n : ℕ) : ℝ) < 6 := by exact_mod_cast (by omega : 5 - n < 6)
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (5 - n)]
    have hed := decGJCHam_decDressedState hptHierarchy
      (hptOpSmooth_hptGroundSmooth ((5 - n : ℕ) : ℤ)) hpos δ 1 sgn hsgn
    rwa [hshift] at hed
  · intro k hk
    refine decPartnerDetuning_resonant_impossible hptHierarchy 6 k one_ne_zero ?_
    rw [hptHierarchy_lam, hptHierarchy_lam]
    have hlt : (6 : ℝ) < (6 : ℝ) + (k : ℝ) := by exact_mod_cast (by omega : (6 : ℤ) < 6 + k)
    push_cast; nlinarith
  · rw [decPartnerDetuning_def, hptHierarchy_lam, hptHierarchy_lam]; norm_num
  · rw [decPartnerDetuning_def, hptHierarchy_lam, hptHierarchy_lam]; norm_num
  · intro δ hδ
    have hδ0 : 0 ≤ δ := by rcases hδ with rfl | rfl <;> norm_num
    have hle : hptHierarchy.lam (6 + (-1)) ≤ hptHierarchy.lam 6 := by
      rw [hptHierarchy_lam, hptHierarchy_lam]; norm_num
    have hsq := decPartnerDetuning_sq hptHierarchy 6 δ 1 (-1)
      (decPartnerDetuning_nonneg_of_lam_le hptHierarchy 6 (-1) δ 1 hle)
    have hadd :
        decPartnerDetuning hptHierarchy 5 (decPartnerDetuning hptHierarchy 6 δ 1 (-1)) 1 1 =
          δ := by
      rw [show (5 : ℤ) = 6 + (-1) by norm_num, decPartnerDetuning_add hptHierarchy 6 δ 1 (-1) 1
        (decPartnerDetuning_nonneg_of_lam_le hptHierarchy 6 (-1) δ 1 hle)]
      simpa using decPartnerDetuning_zero_of_nonneg hptHierarchy 6 hδ0 1
    have hnonneg : 0 ≤ (decPartnerDetuning hptHierarchy 6 δ 1 (-1)) ^ 2 +
        (1 : ℝ) ^ 2 * (hptHierarchy.lam (4 + 1) - hptHierarchy.lam (4 + 2)) := by
      rw [hsq, hptHierarchy_lam, hptHierarchy_lam, hptHierarchy_lam, hptHierarchy_lam]
      norm_num; positivity
    have hc := decGJCHam_comp_decMatrixBp hptHierarchy 4
      (δ := decPartnerDetuning hptHierarchy 6 δ 1 (-1)) one_ne_zero hnonneg
    rw [show (4 : ℤ) + 1 = 5 by norm_num, hadd] at hc
    rw [decPartnerHam_def, show (5 : ℤ) + (-1) = 4 by norm_num,
      show (5 : ℤ) + 1 = 6 by norm_num]
    exact hc
  · intro m δ sgn _
    have hle : hptHierarchy.lam (5 + 1 + (-1)) ≤ hptHierarchy.lam (5 + 1) := by
      rw [hptHierarchy_lam, hptHierarchy_lam]; norm_num
    simpa [show (5 : ℤ) + 1 = 6 by norm_num] using
      decDressedEnergy_partner_eq hptHierarchy 5 m δ 1 sgn (-1) (by
        rw [show (5 : ℤ) + (-1) + 1 = 5 + 1 + (-1) by ring]
        exact decPartnerDetuning_nonneg_of_lam_le hptHierarchy (5 + 1) (-1) δ 1 hle)

/-- Joint-satisfiability non-vacuity witness for the hyperbolic Jaynes–Cummings coherent regime
`ℓ = 8, β = 1, δ = 0, ξ = 1, k ∈ {-1, -2}`, verifying unit coherent evolution, exact
expectation formula, initial value `1`, and the positive plateau numerators `17` (`k = -1`) and
`32` (`k = -2`) arising from negative numerators divided by negative denominators. -/
theorem fig4_hjc_witness (t : ℝ) :
    ‖hjcCoherentEvolution 8 (-1) 1 0 1 t‖ = 1 ∧
      ‖hjcCoherentEvolution 8 (-2) 1 0 1 t‖ = 1 ∧
      hjcCoherentInversion 8 (-1) 1 0 1 0 = 1 ∧
      (∀ k : ℤ, k = 0 ∨ k = -1 ∨ k = -2 →
        hjcCoherentInversion 8 k 1 0 1 t =
          (inner ℂ (hjcCoherentEvolution 8 k 1 0 1 t)
            (sigma3Lp _ _ (hjcCoherentEvolution 8 k 1 0 1 t))).re) ∧
      (-1 : ℝ) * ((-1 : ℝ) + 2 * (8 : ℝ) + 2) = -17 ∧
      (∀ n : ℕ, n < 7 →
        (((-1 : ℝ) - (n : ℝ) - 1) * ((-1 : ℝ) - (n : ℝ) + 2 * (8 : ℝ) + 1)) < 0 ∧
          0 < (17 : ℝ) / (((n : ℝ) + 2) * (16 - (n : ℝ))) ∧
          hjcAtomicInversion 8 n (-1) 0 1 t =
            (((n + 1 : ℕ) : ℝ) * (15 - (n : ℝ)) *
                Real.cos (2 * t * Real.sqrt (81 - (7 - (n : ℝ)) ^ 2)) + 17) /
              (((n : ℝ) + 2) * (16 - (n : ℝ)))) ∧
      (∀ n : ℕ, n < 6 →
        0 < (32 : ℝ) / (((n : ℝ) + 3) * (15 - (n : ℝ))) ∧
          hjcAtomicInversion 8 n (-2) 0 1 t =
            (((n + 1 : ℕ) : ℝ) * (13 - (n : ℝ)) *
                Real.cos (2 * t * Real.sqrt (81 - (6 - (n : ℝ)) ^ 2)) + 32) /
              (((n : ℝ) + 3) * (15 - (n : ℝ)))) := by
  refine ⟨norm_hjcCoherentEvolution (by omega) 1 0 1 t,
    norm_hjcCoherentEvolution (by omega) 1 0 1 t,
    hjcCoherentInversion_zero_at (ℓ := 8) (k := -1) (by omega) 1 0 1,
    fun k _ ↦ hjcCoherentInversion_eq_inner 8 k 1 0 1 t,
    by norm_num, ?_, ?_⟩
  · intro n hn
    have hnR : (n : ℝ) < 7 := by exact_mod_cast hn
    have hden_neg : (((-1 : ℝ) - (n : ℝ) - 1) * ((-1 : ℝ) - (n : ℝ) + 2 * (8 : ℝ) + 1)) < 0 := by
      have h1 : (-1 : ℝ) - (n : ℝ) - 1 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 0 < (-1 : ℝ) - (n : ℝ) + 2 * (8 : ℝ) + 1 := by linarith
      exact mul_neg_of_neg_of_pos h1 h2
    have hplat : 0 < (17 : ℝ) / (((n : ℝ) + 2) * (16 - (n : ℝ))) := by
      have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h2 : (0 : ℝ) < 16 - (n : ℝ) := by linarith
      positivity
    refine ⟨hden_neg, hplat, ?_⟩
    have hpos : 0 < (1 : ℝ) ^ 2 * (((8 : ℝ) + 1) ^ 2 -
        (((-1 : ℤ) : ℝ) - (n : ℝ) + (8 : ℝ)) ^ 2) + (0 : ℝ) ^ 2 := by
      push_cast; have hsq : (-1 - (n : ℝ) + 8) ^ 2 ≤ 7 ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have heq := hjcAtomicInversion_eq (ℓ := 8) (n := n) (k := -1) (by omega) (by omega) 0 1 t
      (by norm_num) hpos
    simp only [Nat.cast_ofNat, Int.cast_neg, Int.cast_one] at heq
    have hden_ne : (((n : ℝ) + 2) * (16 - (n : ℝ))) ≠ 0 := by
      have h1 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h2 : (0 : ℝ) < 16 - (n : ℝ) := by linarith
      exact (mul_pos h1 h2).ne'
    have hden_ne' : ((1 : ℝ) ^ 2 * (((-1 : ℝ) - (n : ℝ) - 1) *
        ((-1 : ℝ) - (n : ℝ) + 2 * (8 : ℝ) + 1)) - (0 : ℝ) ^ 2) ≠ 0 := by
      simpa using hden_neg.ne
    have hrad : (1 : ℝ) ^ 2 * (((8 : ℝ) + 1) ^ 2 - ((-1 : ℝ) - (n : ℝ) + (8 : ℝ)) ^ 2) +
        (0 : ℝ) ^ 2 = 81 - (7 - (n : ℝ)) ^ 2 := by ring
    rw [heq, hrad, div_eq_div_iff hden_ne' hden_ne]
    push_cast; ring
  · intro n hn
    have hnR : (n : ℝ) < 6 := by exact_mod_cast hn
    have hplat : 0 < (32 : ℝ) / (((n : ℝ) + 3) * (15 - (n : ℝ))) := by
      have h1 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have h2 : (0 : ℝ) < 15 - (n : ℝ) := by linarith
      positivity
    refine ⟨hplat, ?_⟩
    have hpos : 0 < (1 : ℝ) ^ 2 * (((8 : ℝ) + 1) ^ 2 -
        (((-2 : ℤ) : ℝ) - (n : ℝ) + (8 : ℝ)) ^ 2) + (0 : ℝ) ^ 2 := by
      push_cast; have hsq : (-2 - (n : ℝ) + 8) ^ 2 ≤ 6 ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have heq := hjcAtomicInversion_eq (ℓ := 8) (n := n) (k := -2) (by omega) (by omega) 0 1 t
      (by norm_num) hpos
    simp only [Nat.cast_ofNat, Int.cast_neg, Int.cast_ofNat] at heq
    have hden_ne : (((n : ℝ) + 3) * (15 - (n : ℝ))) ≠ 0 := by
      have h1 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have h2 : (0 : ℝ) < 15 - (n : ℝ) := by linarith
      exact (mul_pos h1 h2).ne'
    have hden_ne' : ((1 : ℝ) ^ 2 * (((-2 : ℝ) - (n : ℝ) - 1) *
        ((-2 : ℝ) - (n : ℝ) + 2 * (8 : ℝ) + 1)) - (0 : ℝ) ^ 2) ≠ 0 := by
      have h1 : (-2 : ℝ) - (n : ℝ) - 1 < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : 0 < (-2 : ℝ) - (n : ℝ) + 2 * (8 : ℝ) + 1 := by linarith
      simpa using (mul_neg_of_neg_of_pos h1 h2).ne
    have hrad : (1 : ℝ) ^ 2 * (((8 : ℝ) + 1) ^ 2 - ((-2 : ℝ) - (n : ℝ) + (8 : ℝ)) ^ 2) +
        (0 : ℝ) ^ 2 = 81 - (6 - (n : ℝ)) ^ 2 := by ring
    rw [heq, hrad, div_eq_div_iff hden_ne' hden_ne]
    push_cast; ring

/-! ### 2. Case-1 Source Discrepancy Counterexamples and Sharp Repairs -/

/-- Counterexample and sharp repair for the missing factorization-energy shift in the diagonal
intertwining products: on `tptHierarchy` at level `1`, `𝒞₁⁺ ∘ 𝒞₁⁻ ≠ 𝒩₁` (since `λ₁ = 1 ≠ 0`),
whereas `𝒞₁⁺ ∘ 𝒞₁⁻ = 𝒩₁ - λ₁ I` and `𝒞₁⁻ ∘ 𝒞₁⁺ = 𝒩₁ᵃ - λ₁ I`. -/
theorem erratum_free7_counterexample :
    excitationNum tptHierarchy 1 (0, tptEigenSmooth 1 0) ≠
        (incDiagIntertwinerP tptHierarchy 1 ∘ₗ incDiagIntertwinerM tptHierarchy 1)
          (0, tptEigenSmooth 1 0) ∧
      antiExcitationNum tptHierarchy 1 (tptEigenSmooth 1 0, 0) ≠
        (incDiagIntertwinerM tptHierarchy 1 ∘ₗ incDiagIntertwinerP tptHierarchy 1)
          (tptEigenSmooth 1 0, 0) ∧
      incDiagIntertwinerP tptHierarchy 1 ∘ₗ incDiagIntertwinerM tptHierarchy 1 =
        excitationNum tptHierarchy 1 - (tptHierarchy.lam 1 : ℂ) • LinearMap.id ∧
      incDiagIntertwinerM tptHierarchy 1 ∘ₗ incDiagIntertwinerP tptHierarchy 1 =
        antiExcitationNum tptHierarchy 1 - (tptHierarchy.lam 1 : ℂ) • LinearMap.id := by
  have hrep1 := incDiagIntertwinerP_comp_incDiagIntertwinerM tptHierarchy 1
  have hrep2 := incDiagIntertwinerM_comp_incDiagIntertwinerP tptHierarchy 1
  have hlam : (tptHierarchy.lam 1 : ℂ) = 1 := by simp [tptHierarchy_lam]
  refine ⟨?_, ?_, hrep1, hrep2⟩
  · intro h
    have hev := (LinearMap.congr_fun hrep1 (0, tptEigenSmooth 1 0)).symm
    simp only [LinearMap.sub_apply, LinearMap.id_apply, hlam, one_smul] at hev
    rw [← h, sub_eq_self] at hev
    exact tptEigenSmooth_ground_zero_ne 1 (congrArg Prod.snd hev)
  · intro h
    have hev := (LinearMap.congr_fun hrep2 (tptEigenSmooth 1 0, 0)).symm
    simp only [LinearMap.sub_apply, LinearMap.id_apply, hlam, one_smul] at hev
    rw [← h, sub_eq_self] at hev
    exact tptEigenSmooth_ground_zero_ne 1 (congrArg Prod.fst hev)

/-- Counterexample and sharp repair for the anti-gJC dressed-state formula on `tptHierarchy` at
`ℓ = 2, n = 1, δ = 1, β = -1, sgn = 1`: including the stray `λ` factor and writing
`√((λ₃ - λ₂) β²)` instead of `β √(λ₃ - λ₂)` fails to produce an eigenvector of `antiGJCHam`
(for `dressedEnergy` or any eigenvalue `μ`), whereas `antiDressedState` is an exact dressed
eigenvector. -/
theorem erratum_athsol_counterexample :
    let R := Real.sqrt (1 ^ 2 + (-1 : ℝ) ^ 2 * (tptHierarchy.lam 3 - tptHierarchy.lam 2))
    let litVec : SmoothTPT × SmoothTPT :=
      (((1 + R : ℝ) : ℂ) • tptEigenSmooth 2 1,
        ((Real.sqrt ((tptHierarchy.lam 3 - tptHierarchy.lam 2) * (-1 : ℝ) ^ 2) *
          tptHierarchy.lam 2 : ℝ) : ℂ) • tptEigenSmooth 3 0)
    antiGJCHam tptHierarchy 2 1 (-1) litVec ≠
        (dressedEnergy tptHierarchy 2 1 (-1) 1 1 : ℂ) • litVec ∧
      (∀ μ : ℂ, antiGJCHam tptHierarchy 2 1 (-1) litVec ≠ μ • litVec) ∧
      antiGJCHam tptHierarchy 2 1 (-1)
          (antiDressedState tptHierarchy tptGroundSmooth 2 1 (-1) 1 1) =
        (dressedEnergy tptHierarchy 2 1 (-1) 1 1 : ℂ) •
          antiDressedState tptHierarchy tptGroundSmooth 2 1 (-1) 1 1 := by
  intro R litVec
  have hpos : 0 < tptHierarchy.lam (((2 : ℕ) : ℤ) + ((0 + 1 : ℕ) : ℤ)) -
      tptHierarchy.lam ((2 : ℕ) : ℤ) := by
    rw [tptHierarchy_lam, tptHierarchy_lam]; norm_num
  have hrep := antiGJCHam_antiDressedState tptHierarchy tptAMinusSmooth_tptGroundSmooth hpos
    1 (-1) 1 (Or.inl rfl)
  have hlam2 : tptHierarchy.lam 2 = 4 := by simp [tptHierarchy_lam]; norm_num
  have hlam3 : tptHierarchy.lam 3 = 9 := by simp [tptHierarchy_lam]; norm_num
  have hReq : R = Real.sqrt 6 := by dsimp only [R]; rw [hlam2, hlam3]; norm_num
  have hE21 : tptHierarchy.H 2 (tptEigenSmooth 2 1) = (9 : ℂ) • tptEigenSmooth 2 1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, tptEigenSmooth_eq_incEigenstate,
      H_incEigenstate tptHierarchy tptAMinusSmooth_tptGroundSmooth, tptHierarchy_lam]
    norm_num
  have hE30 : tptHierarchy.H 3 (tptEigenSmooth 3 0) = (9 : ℂ) • tptEigenSmooth 3 0 := by
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, tptEigenSmooth_eq_incEigenstate,
      H_incEigenstate tptHierarchy tptAMinusSmooth_tptGroundSmooth, tptHierarchy_lam]
    norm_num
  have hAp :
      tptHierarchy.Ap 2 (tptEigenSmooth 3 0) = (Real.sqrt 5 : ℂ) • tptEigenSmooth 2 1 := by
    have h0 := Ap_incEigenstate tptHierarchy tptGroundSmooth hpos
    rw [show ((2 : ℕ) : ℤ) + 1 = ((3 : ℕ) : ℤ) by rfl, ← tptEigenSmooth_eq_incEigenstate,
      ← tptEigenSmooth_eq_incEigenstate, tptHierarchy_lam, tptHierarchy_lam] at h0
    convert h0 using 2; norm_num
  have hAm :
      tptHierarchy.Am 2 (tptEigenSmooth 2 1) = (Real.sqrt 5 : ℂ) • tptEigenSmooth 3 0 := by
    have h0 := Am_incEigenstate tptHierarchy tptAMinusSmooth_tptGroundSmooth hpos
    rw [show ((2 : ℕ) : ℤ) + 1 = ((3 : ℕ) : ℤ) by rfl, ← tptEigenSmooth_eq_incEigenstate,
      ← tptEigenSmooth_eq_incEigenstate, tptHierarchy_lam, tptHierarchy_lam] at h0
    convert h0 using 2; norm_num
  have h5 : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have hfst : (antiGJCHam tptHierarchy 2 1 (-1) litVec).1 =
      ((-10 + 10 * Real.sqrt 6 : ℝ) : ℂ) • tptEigenSmooth 2 1 := by
    apply SmoothTPT.ext; intro x
    dsimp only [litVec]
    rw [antiGJCHam_apply]
    simp only [map_smul, hE21, hAp, SmoothTPT.add_apply, SmoothTPT.smul_apply, hReq, hlam2,
      hlam3]
    push_cast; norm_num; linear_combination -4 * (tptEigenSmooth 2 1 x) * h5
  have hsnd : (antiGJCHam tptHierarchy 2 1 (-1) litVec).2 =
      (((31 - Real.sqrt 6) * Real.sqrt 5 : ℝ) : ℂ) • tptEigenSmooth 3 0 := by
    apply SmoothTPT.ext; intro x
    dsimp only [litVec]
    rw [antiGJCHam_apply]
    simp only [map_smul, show (2 : ℤ) + 1 = 3 by rfl, hE30, hAm, SmoothTPT.add_apply,
      SmoothTPT.sub_apply, SmoothTPT.smul_apply, hReq, hlam2, hlam3]
    push_cast; norm_num; ring
  have hno_eig : ∀ μ : ℂ, antiGJCHam tptHierarchy 2 1 (-1) litVec ≠ μ • litVec := by
    intro μ hμ
    have h1 := congrArg (fun p : SmoothTPT × SmoothTPT ↦ p.1 (Real.pi / 4)) hμ
    rw [hfst] at h1
    simp only [litVec, Prod.smul_fst, SmoothTPT.smul_apply, hReq] at h1
    have h1c : ((-10 + 10 * Real.sqrt 6 : ℝ) : ℂ) = μ * ((1 + Real.sqrt 6 : ℝ) : ℂ) :=
      mul_right_cancel₀ tptEigenSmooth_two_one_ne (by linear_combination h1)
    have h2 := congrArg (fun p : SmoothTPT × SmoothTPT ↦ p.2 0) hμ
    rw [hsnd] at h2
    simp only [litVec, Prod.smul_snd, SmoothTPT.smul_apply, hlam2, hlam3] at h2
    have h2c : (((31 - Real.sqrt 6) * Real.sqrt 5 : ℝ) : ℂ) =
        μ * ((Real.sqrt ((9 - 4) * (-1 : ℝ) ^ 2) * 4 : ℝ) : ℂ) :=
      mul_right_cancel₀ (tptEigenSmooth_ground_zero_at_zero_ne 3) (by linear_combination h2)
    have h4sqrt5 : ((Real.sqrt ((9 - 4) * (-1 : ℝ) ^ 2) * 4 : ℝ) : ℂ) =
        ((4 * Real.sqrt 5 : ℝ) : ℂ) := by congr 1; norm_num; ring
    rw [h4sqrt5] at h2c
    have hsqrt5ne : (Real.sqrt 5 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hμval : (4 : ℂ) * μ = ((31 - Real.sqrt 6 : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hsqrt5ne
      calc (4 : ℂ) * μ * (Real.sqrt 5 : ℂ)
          = μ * ((4 * Real.sqrt 5 : ℝ) : ℂ) := by push_cast; ring
        _ = (((31 - Real.sqrt 6) * Real.sqrt 5 : ℝ) : ℂ) := h2c.symm
        _ = ((31 - Real.sqrt 6 : ℝ) : ℂ) * (Real.sqrt 5 : ℂ) := by push_cast; ring
    have hcross : ((4 : ℝ) * (-10 + 10 * Real.sqrt 6) : ℝ) =
        ((31 - Real.sqrt 6) * (1 + Real.sqrt 6) : ℝ) := by
      exact_mod_cast (calc ((4 : ℂ) * ((-10 + 10 * Real.sqrt 6 : ℝ) : ℂ))
          = (4 : ℂ) * (μ * ((1 + Real.sqrt 6 : ℝ) : ℂ)) := by rw [h1c]
        _ = ((4 : ℂ) * μ) * ((1 + Real.sqrt 6 : ℝ) : ℂ) := by ring
        _ = ((31 - Real.sqrt 6 : ℝ) : ℂ) * ((1 + Real.sqrt 6 : ℝ) : ℂ) := by rw [hμval])
    have h6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have hs6 : 10 * Real.sqrt 6 = 65 := by linarith
    nlinarith
  exact ⟨hno_eig (dressedEnergy tptHierarchy 2 1 (-1) 1 1 : ℂ), hno_eig, hrep⟩

/-- Counterexample and sharp repair for the spurious factor of `2` in the resonant `k = 0, δ = 0`
atomic inversion formula: at `ℓ = 1, n = 0, β = 1, t = π / 4`, `W₁⁰(π/4, 0, 0) = 0 ≠ -1 =
cos (2 Ω t)`, whereas `W_ℓ^n(t, 0, 0) = cos (Ω t)` holds universally for `1 ≤ ℓ` and `β ≠ 0`. -/
theorem erratum_line538_counterexample :
    tjcAtomicInversion 1 0 0 0 1 (Real.pi / 4) = 0 ∧
      Real.cos (2 * tjcRabiFreq 1 0 0 0 1 * (Real.pi / 4)) = -1 ∧
      tjcAtomicInversion 1 0 0 0 1 (Real.pi / 4) ≠
        Real.cos (2 * tjcRabiFreq 1 0 0 0 1 * (Real.pi / 4)) ∧
      (∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (n : ℕ) (β : ℝ), β ≠ 0 → ∀ t : ℝ,
        tjcAtomicInversion ℓ n 0 0 β t = Real.cos (tjcRabiFreq ℓ n 0 0 β * t)) := by
  have hrep : ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ (n : ℕ) (β : ℝ), β ≠ 0 → ∀ t : ℝ,
      tjcAtomicInversion ℓ n 0 0 β t = Real.cos (tjcRabiFreq ℓ n 0 0 β * t) :=
    fun _ hℓ n _ hβ t ↦ tjcAtomicInversion_resonant_zero_eq_rabiFreq hℓ n hβ t
  have hrab : tjcRabiFreq 1 0 0 0 1 = 2 := by rw [tjcRabiFreq_apply]; norm_num
  have hval : tjcAtomicInversion 1 0 0 0 1 (Real.pi / 4) = 0 := by
    rw [hrep 1 le_rfl 0 1 one_ne_zero (Real.pi / 4), hrab,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hwrong : Real.cos (2 * tjcRabiFreq 1 0 0 0 1 * (Real.pi / 4)) = -1 := by
    rw [hrab, show 2 * 2 * (Real.pi / 4) = Real.pi by ring, Real.cos_pi]
  refine ⟨hval, hwrong, ?_, hrep⟩
  rw [hval, hwrong]; norm_num

/-- Counterexample and sharp repair for the sign typo `λ_ℓ = -ℓ²` in the hyperbolic PT section:
at `ℓ = 2, n = 1, δ = 0, β = 1`, `λ_wrong k = -k²` gives negative dressed radicand `-3 < 0` and
wrong ground energy `4 ≠ -4`, whereas `hptHierarchy.lam k = k²` gives positive radicand `3`, real
dressed energies `-1 ± √3`, and exact ground energy `-4`. -/
theorem erratum_line914_counterexample :
    let lamWrong : ℤ → ℝ := fun k ↦ -((k : ℝ) ^ 2)
    (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (lamWrong 2 - lamWrong (2 - 1)) = -3 ∧
      ¬ (∃ d : ℝ, d ^ 2 = (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (lamWrong 2 - lamWrong (2 - 1))) ∧
      -lamWrong 2 = 4 ∧
      -lamWrong 2 ≠ -(((2 - 0 : ℕ) : ℝ) ^ 2) ∧
      hptHierarchy.lam 2 = 4 ∧
      (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (hptHierarchy.lam 2 - hptHierarchy.lam 1) = 3 ∧
      decDressedEnergy hptHierarchy 2 1 0 1 1 = -1 + Real.sqrt 3 ∧
      decDressedEnergy hptHierarchy 2 1 0 1 (-1) = -1 - Real.sqrt 3 ∧
      decGJCHam hptHierarchy 1 0 1 (0, hptGroundSmooth 2) =
        ((-4 : ℝ) : ℂ) • (0, hptGroundSmooth 2) := by
  intro lamWrong
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [lamWrong]; norm_num
  · rintro ⟨d, hd⟩
    have hneg : (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (lamWrong 2 - lamWrong (2 - 1)) = -3 := by
      dsimp only [lamWrong]; norm_num
    linarith [sq_nonneg d]
  · dsimp only [lamWrong]; norm_num
  · dsimp only [lamWrong]; norm_num
  · simp [hptHierarchy_lam]; norm_num
  · simp [hptHierarchy_lam]; norm_num
  · rw [decDressedEnergy_def, hptHierarchy_lam, hptHierarchy_lam]; norm_num
  · rw [decDressedEnergy_def, hptHierarchy_lam, hptHierarchy_lam]; norm_num; ring
  · have hann : hptHierarchy.Bm 1 (hptGroundSmooth (1 + 1)) = 0 := by
      simpa using hptBMinusSmooth_hptGroundSmooth 2
    have hg := decGJCHam_groundState hptHierarchy hann 0 1
    rw [hptHierarchy_lam] at hg
    simpa [show (1 : ℤ) + 1 = 2 by norm_num,
      show -((2 : ℝ) ^ 2) - 0 = -4 by norm_num] using hg

/-- Counterexample and sharp repair for writing `W_{ℓ+k}^n(t, δ)` instead of the `k`-partner
`W_ℓ^n(t, k, δ)` in the hyperbolic coherent inversion formula: at `ℓ = 8, n = 0, k = -1, δ = 0,
β = 1, t = π / (2 √15)`, `W₈⁰(t, -1, 0) > 0` (and coherent `ξ = 0` inversion `> 0`) whereas
`W₇⁰(t, 0, 0) = -1`; repaired by `hjcCoherentInversion_eq_inner` over `Finset.range (ℓ + k)`. -/
theorem erratum_line999_counterexample :
    let t := Real.pi / (2 * Real.sqrt 15)
    0 < hjcAtomicInversion 8 0 (-1) 0 1 t ∧
      hjcAtomicInversion 7 0 0 0 1 t = -1 ∧
      hjcAtomicInversion 8 0 (-1) 0 1 t ≠ hjcAtomicInversion ((8 : ℤ) + (-1)).toNat 0 0 0 1 t ∧
      0 < hjcCoherentInversion 8 (-1) 0 0 1 t ∧
      (∑ n ∈ Finset.range 7,
        ‖hptCoherentCoeff 7 0 n‖ ^ 2 * hjcAtomicInversion 7 n 0 0 1 t) = -1 ∧
      (∀ n : ℕ, 7 ≤ n → hptCoherentCoeff 7 1 n = 0 ∧ hptBoundLp 7 n = 0) ∧
      (∀ (ξ : ℂ) (δ β s : ℝ),
        hjcCoherentInversion 8 (-1) ξ δ β s =
          (inner ℂ (hjcCoherentEvolution 8 (-1) ξ δ β s)
            (sigma3Lp _ _ (hjcCoherentEvolution 8 (-1) ξ δ β s))).re) := by
  intro t
  have hinv8 : hjcAtomicInversion 8 0 (-1) 0 1 t =
      (17 + 15 * Real.cos (2 * t * Real.sqrt 32)) / 32 := by
    have hpos : 0 < (1 : ℝ) ^ 2 * (((8 : ℝ) + 1) ^ 2 -
        (((-1 : ℤ) : ℝ) - ((0 : ℕ) : ℝ) + (8 : ℝ)) ^ 2) + (0 : ℝ) ^ 2 := by norm_num
    have heq := hjcAtomicInversion_eq (ℓ := 8) (n := 0) (k := -1) (by omega) (by omega) 0 1 t
      (by norm_num) hpos
    simp only [Nat.cast_ofNat, Nat.cast_zero, Int.cast_neg, Int.cast_one] at heq
    have hrad :
        (1 : ℝ) ^ 2 * (((8 : ℝ) + 1) ^ 2 - ((-1 : ℝ) - 0 + 8) ^ 2) + (0 : ℝ) ^ 2 = 32 := by
      norm_num
    rw [heq, hrad, div_eq_div_iff (by norm_num) (by norm_num)]
    norm_num; ring
  have h8pos : 0 < hjcAtomicInversion 8 0 (-1) 0 1 t := by
    rw [hinv8]
    have hcos := Real.neg_one_le_cos (2 * t * Real.sqrt 32)
    linarith
  have hinv7 : hjcAtomicInversion 7 0 0 0 1 t = -1 := by
    rw [hjcAtomicInversion_resonant_zero (ℓ := 7) (n := 0) (by omega) one_ne_zero t]
    simp only [Nat.cast_ofNat, Nat.cast_zero]
    have h15 : Real.sqrt ((1 : ℝ) ^ 2 * ((0 + 1 : ℕ) : ℝ) * (2 * 7 - 0 + 1)) =
        Real.sqrt 15 := by congr 1; norm_num
    rw [h15]
    have hs15 : Real.sqrt 15 ≠ 0 := by positivity
    rw [show 2 * (Real.pi / (2 * Real.sqrt 15)) * Real.sqrt 15 = Real.pi by
      field_simp [hs15], Real.cos_pi]
  have hneq : hjcAtomicInversion 8 0 (-1) 0 1 t ≠
      hjcAtomicInversion ((8 : ℤ) + (-1)).toNat 0 0 0 1 t := by
    have hm7 : ((8 : ℤ) + (-1)).toNat = 7 := by decide
    rw [hm7, hinv7]; linarith
  have hcoeff0 : hptCoherentCoeff 7 0 0 = 1 := by
    rw [hptCoherentCoeff_of_lt (by omega : 0 < 7)]
    norm_num
  have hcoeff_succ : ∀ n : ℕ, 0 < n → hptCoherentCoeff 7 0 n = 0 := by
    intro n hn
    by_cases hlt : n < 7
    · rw [hptCoherentCoeff_of_lt hlt, zero_pow (Nat.ne_of_gt hn), mul_zero, zero_mul]
    · exact hptCoherentCoeff_of_le (Nat.le_of_not_lt hlt) 0
  have hcoh_pos : 0 < hjcCoherentInversion 8 (-1) 0 0 1 t := by
    have hm7 : (((8 : ℕ) : ℤ) + (-1 : ℤ)).toNat = 7 := by decide
    rw [hjcCoherentInversion_apply, hm7,
      Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [hcoeff_succ n (Nat.pos_of_ne_zero hn)])
        (fun h0 ↦ absurd (by norm_num) h0), hcoeff0]
    simpa using h8pos
  have hcoh_wrong : (∑ n ∈ Finset.range 7,
      ‖hptCoherentCoeff 7 0 n‖ ^ 2 * hjcAtomicInversion 7 n 0 0 1 t) = -1 := by
    rw [Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [hcoeff_succ n (Nat.pos_of_ne_zero hn)])
        (fun h0 ↦ absurd (by norm_num) h0), hcoeff0]
    simpa using hinv7
  refine ⟨h8pos, hinv7, hneq, hcoh_pos, hcoh_wrong, ?_, ?_⟩
  · intro n hn
    exact ⟨hptCoherentCoeff_of_le hn 1, hptBoundLp_of_le hn⟩
  · intro ξ δ β s
    exact hjcCoherentInversion_eq_inner 8 (-1) ξ δ β s

end Papers.arxiv_2610_39401
