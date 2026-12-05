module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Escudero Gutiérrez, Miquel
   Saucedo, Carlos Palazuelos, "Optimal inequalities for completely bounded polynomials and the
   limitations of quantum query algorithms", arXiv:2609.05201 (v1),
   https://arxiv.org/abs/2609.05201. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05201.PolynomialMethod

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Spectral $\ell_1$ Bounds and Classical Simulation of Non-Adaptive Quantum Query Algorithms

Fourier spectral $\ell_1$ bounds for amplitudes and acceptance probabilities of non-adaptive
quantum query algorithms, finite Hoeffding spectral-sampling simulation for bounded-degree
polynomials, and randomized non-adaptive classical simulation of few-outcome non-adaptive quantum
query algorithms, formalizing Proposition 1.7, Corollary 1.8, and Section 5 (Fact 5.1 and
Claim 5.2) of `arXiv:2609.05201v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_05201.NonAdaptiveQQA.fourierL1Norm_amplitude_le_one`,
  `Papers.arxiv_2609_05201.NonAdaptiveQQA.hasFourierDegreeLE_amplitude`: Proposition 1.7,
  spectral $\ell_1$ bound $\|\widehat{a}\|_{\ell_1} \le 1$ and degree-$t$ bound for amplitudes of
  $t$-query non-adaptive quantum query algorithms.
- `Papers.arxiv_2609_05201.NonAdaptiveQQA.fourierL1Norm_acceptProb_le`,
  `Papers.arxiv_2609_05201.NonAdaptiveQQA.hasFourierDegreeLE_acceptProb`: spectral $\ell_1$
  bound $\|\widehat{p}\|_{\ell_1} \le |\Omega_{\mathrm{acc}}|$ and degree-$2t$ bound for
  computational-basis acceptance probabilities of a `NonAdaptiveQQA`.
- `Papers.arxiv_2609_05201.exists_nonAdaptiveRand_fourierL1`,
  `Papers.arxiv_2609_05201.exists_nonAdaptiveRand_fourierL1_log`: Claim 5.2, randomized
  non-adaptive classical query simulation of degree-$\le t$ polynomials within error
  $\varepsilon\,\|\widehat{p}\|_{\ell_1}$ at every input using $O(t \log(1/\delta) / \varepsilon^2)$
  queries via finite Hoeffding concentration.
- `Papers.arxiv_2609_05201.NonAdaptiveQQA.exists_nonAdaptiveRand_sim`,
  `Papers.arxiv_2609_05201.NonAdaptiveQQA.exists_nonAdaptiveRand_sim_log`: Corollary 1.8,
  randomized non-adaptive classical simulation of $t$-query non-adaptive quantum query algorithms
  accepting on at most $r$ computational-basis outcomes using
  $O(t r^2 \log(1/\delta) / \varepsilon^2)$ queries.

## Source correspondence

- `paper.tex` (`arXiv:2609.05201v1`):
  - Fact 5.1:
    `Papers.arxiv_2609_05201.multilinearCBNorm_fin_one_eq_sum_abs` (imported from
    `Papers.arxiv_2609_05201.PolynomialMethod` and applied in Section 1).
  - Proposition 1.7:
    `Papers.arxiv_2609_05201.NonAdaptiveQQA.fourierL1Norm_amplitude_le_one`,
    `Papers.arxiv_2609_05201.NonAdaptiveQQA.hasFourierDegreeLE_amplitude`.
  - Claim 5.2:
    `Papers.arxiv_2609_05201.exists_nonAdaptiveRand_fourierL1`,
    `Papers.arxiv_2609_05201.exists_nonAdaptiveRand_fourierL1_log`.
  - Corollary 1.8:
    `Papers.arxiv_2609_05201.NonAdaptiveQQA.fourierL1Norm_acceptProb_le`,
    `Papers.arxiv_2609_05201.NonAdaptiveQQA.hasFourierDegreeLE_acceptProb`,
    `Papers.arxiv_2609_05201.NonAdaptiveQQA.exists_nonAdaptiveRand_sim`,
    `Papers.arxiv_2609_05201.NonAdaptiveQQA.exists_nonAdaptiveRand_sim_log`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_05201

open scoped BigOperators

/-! ### Section 1: Proposition 1.7 — Spectral $\ell_1$ Bounds for Non-Adaptive Amplitudes -/

section AmplitudeL1Bounds

private lemma fourierCoeff_of_linear_tensorDiagPow {n t : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ (Fin t → Fin (2 * n)) → ℝ) ℝ)
    {a : (Fin n → Bool) → ℝ}
    (ha : ∀ x : Fin n → Bool, a x = T (fun _ ↦ tensorDiagPow (oracleVec x) t))
    (S : Finset (Fin n)) :
    BooleanFunction.fourierCoeff a S =
      ∑ I ∈ Finset.univ.filter (fun I : Fin t → Fin (2 * n) ↦ oddQuerySet I = S),
        multilinearCoeff T (fun _ ↦ I) := by
  have hexp : a = fun x : Fin n → Bool ↦ ∑ I : (Fin t → Fin (2 * n)),
      multilinearCoeff T (fun _ ↦ I) * BooleanFunction.walshChar (oddQuerySet I) x := by
    funext x; rw [ha x, multilinear_apply_eq_sum]
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin t → Fin (2 * n))).symm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hfn : (Equiv.funUnique (Fin 1) (Fin t → Fin (2 * n))).symm I = fun _ ↦ I := rfl
    rw [hfn, Fin.prod_univ_one, tensorDiagPow_apply, prod_oracleVec_eq_walshChar]
  rw [hexp, BooleanFunction.fourierCoeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [BooleanFunction.fourierCoeff_smul, BooleanFunction.fourierCoeff_walshChar]
  split_ifs <;> ring

private lemma hasFourierDegreeLE_of_linear_tensorDiagPow {n t : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 1 ↦ (Fin t → Fin (2 * n)) → ℝ) ℝ)
    {a : (Fin n → Bool) → ℝ}
    (ha : ∀ x : Fin n → Bool, a x = T (fun _ ↦ tensorDiagPow (oracleVec x) t)) :
    BooleanFunction.HasFourierDegreeLE t a := by
  rw [BooleanFunction.hasFourierDegreeLE_iff]
  intro S hS; rw [fourierCoeff_of_linear_tensorDiagPow T ha S]
  refine Finset.sum_eq_zero fun I hI ↦ ?_
  have heq : oddQuerySet I = S := (Finset.mem_filter.mp hI).2
  have hcard : (oddQuerySet I).card ≤ t := by simpa using card_oddQuerySet_le I
  exfalso; rw [heq] at hcard; omega

/-- Every output amplitude $a_v(x) = \langle v, \psi_f(x) \rangle$ of a $t$-query
`NonAdaptiveQQA` against a sub-unit vector $v$ ($\|v\|_{\ell_2} \le 1$) satisfies
$\|\widehat{a_v}\|_{\ell_1} \le 1$. -/
theorem NonAdaptiveQQA.fourierL1Norm_amplitude_le_one {n t : ℕ} (A : NonAdaptiveQQA n t)
    {v : EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin A.d)} (hv : ‖v‖ ≤ 1) :
    fourierL1Norm (A.amplitude v) ≤ 1 := by
  rcases A.exists_cb_linear hv with ⟨T, hT, hcb⟩
  rw [fourierL1Norm_def]
  calc ∑ S : Finset (Fin n), |BooleanFunction.fourierCoeff (A.amplitude v) S|
      = ∑ S : Finset (Fin n),
          |∑ I ∈ Finset.univ.filter (fun I : Fin t → Fin (2 * n) ↦ oddQuerySet I = S),
            multilinearCoeff T (fun _ ↦ I)| :=
        Finset.sum_congr rfl fun S _ ↦ by rw [fourierCoeff_of_linear_tensorDiagPow T hT S]
    _ ≤ ∑ S : Finset (Fin n),
          ∑ I ∈ Finset.univ.filter (fun I : Fin t → Fin (2 * n) ↦ oddQuerySet I = S),
            |multilinearCoeff T (fun _ ↦ I)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ I : (Fin t → Fin (2 * n)), |multilinearCoeff T (fun _ ↦ I)| :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    _ = multilinearCBNorm T := (multilinearCBNorm_fin_one_eq_sum_abs T).symm
    _ ≤ 1 := hcb

/-- Every amplitude $a_v$ of a $t$-query `NonAdaptiveQQA` has Walsh–Fourier degree at most $t$. -/
theorem NonAdaptiveQQA.hasFourierDegreeLE_amplitude {n t : ℕ} (A : NonAdaptiveQQA n t)
    (v : EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin A.d)) :
    BooleanFunction.HasFourierDegreeLE t (A.amplitude v) := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [show A.amplitude 0 = 0 by ext x; rw [amplitude_apply, inner_zero_left]; rfl]
    exact BooleanFunction.hasFourierDegreeLE_zero t
  · have hnorm_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    let u : EuclideanSpace ℝ ((Fin t → Fin (2 * n)) × Fin A.d) := ‖v‖⁻¹ • v
    have hu : ‖u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_ne]
    rcases A.exists_cb_linear hu with ⟨T, hT, _⟩
    have hv_eq : A.amplitude v = fun x ↦ ‖v‖ * A.amplitude u x := funext fun x ↦ by
      have hvu : v = ‖v‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
      conv_lhs => rw [hvu]
      rw [amplitude_apply, amplitude_apply, real_inner_smul_left]
    rw [hv_eq]
    exact (hasFourierDegreeLE_of_linear_tensorDiagPow T hT).smul ‖v‖

private lemma norm_euclideanSingle_one_le {α : Type*} [Fintype α] [DecidableEq α] (ω : α) :
    ‖(EuclideanSpace.single ω (1 : ℝ))‖ ≤ 1 := by
  have hsq : ‖(EuclideanSpace.single ω (1 : ℝ))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single ω]
    · simp
    · intro b _ hb; simp [hb]
    · intro hm; exact absurd (Finset.mem_univ ω) hm
  nlinarith [norm_nonneg (EuclideanSpace.single ω (1 : ℝ)), hsq]

/-- The acceptance probability of a `NonAdaptiveQQA` accepting on `acceptOutcomes` satisfies
$\|\widehat{p}\|_{\ell_1} \le |\Omega_{\mathrm{acc}}|$. -/
theorem NonAdaptiveQQA.fourierL1Norm_acceptProb_le {n t : ℕ} (A : NonAdaptiveQQA n t)
    (acceptOutcomes : Finset ((Fin t → Fin (2 * n)) × Fin A.d)) :
    fourierL1Norm (A.acceptProb acceptOutcomes) ≤ (acceptOutcomes.card : ℝ) := by
  classical
  rw [A.acceptProb_def]
  refine (fourierL1Norm_sum_le acceptOutcomes _).trans ?_
  calc ∑ ω ∈ acceptOutcomes,
          fourierL1Norm (fun x ↦ (A.amplitude (EuclideanSpace.single ω 1) x) ^ 2)
      ≤ ∑ ω ∈ acceptOutcomes, fourierL1Norm (A.amplitude (EuclideanSpace.single ω 1)) ^ 2 :=
        Finset.sum_le_sum fun _ _ ↦ fourierL1Norm_sq_le _
    _ ≤ ∑ _ ∈ acceptOutcomes, (1 : ℝ) := Finset.sum_le_sum fun ω _ ↦ by
        nlinarith [A.fourierL1Norm_amplitude_le_one (norm_euclideanSingle_one_le ω),
          fourierL1Norm_nonneg (A.amplitude (EuclideanSpace.single ω 1))]
    _ = (acceptOutcomes.card : ℝ) := by simp

private lemma hasFourierDegreeLE_finset_sum {ι α : Type*} [Fintype ι] {d : ℕ} (s : Finset α)
    {f : α → (ι → Bool) → ℝ} (hf : ∀ a ∈ s, BooleanFunction.HasFourierDegreeLE d (f a)) :
    BooleanFunction.HasFourierDegreeLE d (fun x ↦ ∑ a ∈ s, f a x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using BooleanFunction.hasFourierDegreeLE_const (ι := ι) d 0
  | insert a s ha ih =>
    simpa [Finset.sum_insert ha] using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- The acceptance probability of a $t$-query `NonAdaptiveQQA` accepting on `acceptOutcomes` has
Walsh–Fourier degree at most $2t$. -/
theorem NonAdaptiveQQA.hasFourierDegreeLE_acceptProb {n t : ℕ} (A : NonAdaptiveQQA n t)
    (acceptOutcomes : Finset ((Fin t → Fin (2 * n)) × Fin A.d)) :
    BooleanFunction.HasFourierDegreeLE (2 * t) (A.acceptProb acceptOutcomes) := by
  rw [A.acceptProb_def]
  refine hasFourierDegreeLE_finset_sum acceptOutcomes fun ω _ ↦ ?_
  have hdeg := A.hasFourierDegreeLE_amplitude (EuclideanSpace.single ω 1)
  simpa only [sq, two_mul] using hdeg.mul hdeg

end AmplitudeL1Bounds

/-! ### Section 2: Claim 5.2 — Finite Hoeffding MGF Bound and Spectral-Sampling Simulation -/

section SpectralSamplingSimulation

private lemma hoeffding_mgf_single {α : Type*} [Fintype α] {q Y : α → ℝ}
    (hq_nn : ∀ s, 0 ≤ q s) (hq_sum : ∑ s : α, q s = 1) (hY : ∀ s, |Y s| ≤ 1) (lam : ℝ) :
    (∑ s : α, q s * Real.exp (lam * (Y s - ∑ s' : α, q s' * Y s'))) ≤
      Real.exp (2 * lam ^ 2) := by
  let μ : ℝ := ∑ s' : α, q s' * Y s'
  have hstep1 : (∑ s : α, q s * Real.exp (lam * (Y s - μ))) ≤
      ∑ s : α, ∑ s' : α, q s * q s' * Real.exp (lam * (Y s - Y s')) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have harg : lam * (Y s - μ) = ∑ s' : α, q s' • (lam * (Y s - Y s')) := by
      simp only [smul_eq_mul]
      have hlin : ∑ s' : α, q s' * (lam * (Y s - Y s')) =
          lam * ((∑ s' : α, q s') * Y s - μ) := by
        dsimp [μ]
        rw [mul_sub, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hlin, hq_sum, one_mul]
    have hjensen := convexOn_exp.map_sum_le (t := Finset.univ)
      (w := q) (p := fun s' ↦ lam * (Y s - Y s'))
      (fun s' _ ↦ hq_nn s') hq_sum (fun _ _ ↦ Set.mem_univ _)
    rw [← harg] at hjensen
    simpa only [smul_eq_mul, Finset.mul_sum, mul_assoc] using
      mul_le_mul_of_nonneg_left hjensen (hq_nn s)
  let S₁ : ℝ := ∑ s : α, ∑ s' : α, q s * q s' * Real.exp (lam * (Y s - Y s'))
  have hswap : S₁ = ∑ s : α, ∑ s' : α, q s * q s' * Real.exp (-(lam * (Y s - Y s'))) := by
    dsimp [S₁]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [show lam * (Y s' - Y s) = -(lam * (Y s - Y s')) by ring]; ring
  have hcosh : S₁ = ∑ s : α, ∑ s' : α, q s * q s' * Real.cosh (lam * (Y s - Y s')) := by
    conv_lhs => rw [show S₁ = (S₁ + S₁) / 2 by ring]; enter [1, 2]; rw [hswap]
    dsimp [S₁]; rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun s' _ ↦ by rw [Real.cosh_eq]; ring
  refine hstep1.trans (hcosh.trans_le ?_)
  calc ∑ s : α, ∑ s' : α, q s * q s' * Real.cosh (lam * (Y s - Y s'))
      ≤ ∑ s : α, ∑ s' : α, q s * q s' * Real.exp (2 * lam ^ 2) :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left ((Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr (by
            have habs : |Y s - Y s'| ≤ 2 :=
              (abs_sub (Y s) (Y s')).trans (by linarith [hY s, hY s'])
            have hsq4 : (Y s - Y s') ^ 2 ≤ 2 ^ 2 := by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
            nlinarith [sq_nonneg lam]))) (mul_nonneg (hq_nn s) (hq_nn s'))
    _ = ((∑ s : α, q s) * (∑ s' : α, q s')) * Real.exp (2 * lam ^ 2) := by
        simp_rw [← Finset.sum_mul, ← Finset.sum_mul_sum]
    _ = Real.exp (2 * lam ^ 2) := by rw [hq_sum, mul_one, one_mul]

private lemma hoeffding_mgf_prod {α : Type*} [Fintype α] {q Z : α → ℝ}
    (hq_nn : ∀ s, 0 ≤ q s) (hq_sum : ∑ s : α, q s = 1) (hZ : ∀ s, |Z s| ≤ 1)
    (T : ℕ) (lam : ℝ) :
    let μ := ∑ s : α, q s * Z s
    (∑ ω : Fin T → α, (∏ k : Fin T, q (ω k)) * Real.exp (lam * ∑ k : Fin T, (Z (ω k) - μ))) ≤
      Real.exp (2 * (T : ℝ) * lam ^ 2) := by
  intro μ
  have hprod : (∑ ω : Fin T → α,
        (∏ k : Fin T, q (ω k)) * Real.exp (lam * ∑ k : Fin T, (Z (ω k) - μ))) =
      (∑ s : α, q s * Real.exp (lam * (Z s - μ))) ^ T := by
    calc ∑ ω : Fin T → α, (∏ k : Fin T, q (ω k)) * Real.exp (lam * ∑ k : Fin T, (Z (ω k) - μ))
        = ∑ ω : Fin T → α, ∏ k : Fin T, (q (ω k) * Real.exp (lam * (Z (ω k) - μ))) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]
      _ = ∏ _ : Fin T, ∑ s : α, q s * Real.exp (lam * (Z s - μ)) :=
          (Fintype.prod_sum (fun (_ : Fin T) (s : α) ↦ q s * Real.exp (lam * (Z s - μ)))).symm
      _ = (∑ s : α, q s * Real.exp (lam * (Z s - μ))) ^ T := by simp
  rw [hprod]
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hq_nn s) (Real.exp_pos _).le)
    (hoeffding_mgf_single hq_nn hq_sum hZ lam) T).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

private lemma hoeffding_upper_tail {α : Type*} [Fintype α] {q Z : α → ℝ}
    (hq_nn : ∀ s, 0 ≤ q s) (hq_sum : ∑ s : α, q s = 1) (hZ : ∀ s, |Z s| ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    let μ := ∑ s : α, q s * Z s
    (∑ ω : Fin T → α,
      by classical exact if ε < (1 / (T : ℝ)) * (∑ k : Fin T, Z (ω k)) - μ
        then (∏ k : Fin T, q (ω k)) else 0) ≤
      Real.exp (-(T : ℝ) * ε ^ 2 / 8) := by
  classical
  intro μ
  let lam : ℝ := ε / 4
  have hlam : 0 < lam := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  let w : (Fin T → α) → ℝ := fun ω ↦ ∏ k : Fin T, q (ω k)
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦ Finset.prod_nonneg fun k _ ↦ hq_nn (ω k)
  have hpt : ∀ ω : Fin T → α,
      (if ε < (1 / (T : ℝ)) * (∑ k : Fin T, Z (ω k)) - μ then w ω else 0) ≤
        Real.exp (-(T : ℝ) * ε ^ 2 / 4) *
          (w ω * Real.exp (lam * ∑ k : Fin T, (Z (ω k) - μ))) := fun ω ↦ by
    split_ifs with hgt
    · have hmulT : (T : ℝ) * ε < ∑ k : Fin T, (Z (ω k) - μ) := by
        rw [show (∑ k : Fin T, (Z (ω k) - μ)) = (∑ k : Fin T, Z (ω k)) - (T : ℝ) * μ by
          simp [Finset.sum_sub_distrib]]
        have h1 := mul_lt_mul_of_pos_left hgt hT_pos
        have h2 : (T : ℝ) * ((1 / (T : ℝ)) * (∑ k : Fin T, Z (ω k)) - μ) =
            (∑ k : Fin T, Z (ω k)) - (T : ℝ) * μ := by field_simp [hT_pos.ne']
        linarith
      have hexp_ge : 1 ≤ Real.exp (-(T : ℝ) * ε ^ 2 / 4) *
          Real.exp (lam * ∑ k : Fin T, (Z (ω k) - μ)) := by
        rw [← Real.exp_add]; refine Real.one_le_exp ?_
        have hlam_mul := mul_lt_mul_of_pos_left hmulT hlam
        dsimp [lam] at hlam_mul ⊢; linarith
      calc w ω = w ω * 1 := (mul_one _).symm
        _ ≤ w ω * (Real.exp (-(T : ℝ) * ε ^ 2 / 4) *
              Real.exp (lam * ∑ k : Fin T, (Z (ω k) - μ))) :=
            mul_le_mul_of_nonneg_left hexp_ge (hw_nn ω)
        _ = Real.exp (-(T : ℝ) * ε ^ 2 / 4) *
              (w ω * Real.exp (lam * ∑ k : Fin T, (Z (ω k) - μ))) := by ring
    · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (hw_nn ω) (Real.exp_pos _).le)
  calc ∑ ω : Fin T → α, (if ε < (1 / (T : ℝ)) * (∑ k : Fin T, Z (ω k)) - μ then w ω else 0)
      ≤ Real.exp (-(T : ℝ) * ε ^ 2 / 4) *
          ∑ ω : Fin T → α, w ω * Real.exp (lam * ∑ k : Fin T, (Z (ω k) - μ)) :=
        (Finset.sum_le_sum fun ω _ ↦ hpt ω).trans_eq (Finset.mul_sum _ _ _).symm
    _ ≤ Real.exp (-(T : ℝ) * ε ^ 2 / 4) * Real.exp (2 * (T : ℝ) * lam ^ 2) :=
        mul_le_mul_of_nonneg_left (hoeffding_mgf_prod hq_nn hq_sum hZ T lam) (Real.exp_pos _).le
    _ = Real.exp (-(T : ℝ) * ε ^ 2 / 8) := by rw [← Real.exp_add]; congr 1; dsimp [lam]; ring

private lemma hoeffding_abs_tail {α : Type*} [Fintype α] {q Y : α → ℝ}
    (hq_nn : ∀ s, 0 ≤ q s) (hq_sum : ∑ s : α, q s = 1) (hY : ∀ s, |Y s| ≤ 1)
    {T : ℕ} (hT : 1 ≤ T) {ε : ℝ} (hε : 0 < ε) :
    let μ := ∑ s : α, q s * Y s
    (∑ ω : Fin T → α,
      by classical exact if ε < |(1 / (T : ℝ)) * (∑ k : Fin T, Y (ω k)) - μ|
        then (∏ k : Fin T, q (ω k)) else 0) ≤
      2 * Real.exp (-(T : ℝ) * ε ^ 2 / 8) := by
  classical
  intro μ
  have hY_neg : ∀ s, |-Y s| ≤ 1 := fun s ↦ by rw [abs_neg]; exact hY s
  have hup := hoeffding_upper_tail hq_nn hq_sum hY hT hε
  have hlo := hoeffding_upper_tail hq_nn hq_sum hY_neg hT hε
  dsimp only at hup hlo
  rw [show (∑ s : α, q s * (-Y s)) = -μ by simp [μ, mul_neg, Finset.sum_neg_distrib]] at hlo
  have hpt : ∀ ω : Fin T → α,
      (if ε < |(1 / (T : ℝ)) * (∑ k : Fin T, Y (ω k)) - μ| then ∏ k : Fin T, q (ω k) else 0) ≤
        (if ε < (1 / (T : ℝ)) * (∑ k : Fin T, Y (ω k)) - μ then ∏ k : Fin T, q (ω k) else 0) +
          (if ε < (1 / (T : ℝ)) * (∑ k : Fin T, -Y (ω k)) - -μ
            then ∏ k : Fin T, q (ω k) else 0) := fun ω ↦ by
    have hw : 0 ≤ ∏ k : Fin T, q (ω k) := Finset.prod_nonneg fun k _ ↦ hq_nn (ω k)
    rw [show (1 / (T : ℝ)) * (∑ k : Fin T, -Y (ω k)) - -μ =
      -((1 / (T : ℝ)) * (∑ k : Fin T, Y (ω k)) - μ) by rw [Finset.sum_neg_distrib]; ring]
    set u := (1 / (T : ℝ)) * (∑ k : Fin T, Y (ω k)) - μ
    by_cases habs : ε < |u|
    · rcases lt_abs.mp habs with hu | hnu
      · by_cases h2 : ε < -u <;> simp [habs, hu, h2, hw]
      · by_cases h1 : ε < u <;> simp [habs, h1, hnu, hw]
    · by_cases h1 : ε < u <;> by_cases h2 : ε < -u <;> simp [habs, h1, h2, hw]
  refine ((Finset.sum_le_sum fun ω _ ↦ hpt ω).trans_eq (Finset.sum_add_distrib)).trans ?_
  linarith

private def zeroNonAdaptiveRandAlg (ι : Type*) : NonAdaptiveRandQueryAlg ι ℝ where
  numSeeds := 1
  numSeeds_pos := Nat.zero_lt_one
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  sum_weights := by simp
  alg := fun _ ↦ ⟨∅, fun _ ↦ 0⟩

private lemma zeroNonAdaptiveRandAlg_hasQueryBound (ι : Type*) (q : ℕ) :
    (zeroNonAdaptiveRandAlg ι).HasQueryBound q := by
  rw [NonAdaptiveRandQueryAlg.hasQueryBound_iff]; intro _; simp [zeroNonAdaptiveRandAlg]

private lemma zeroNonAdaptiveRandAlg_approxProb_eq_one {ι : Type*} {p : (ι → Bool) → ℝ}
    {η : ℝ} {x : ι → Bool} (hx : |p x| ≤ η) :
    (zeroNonAdaptiveRandAlg ι).approxProb p η x = 1 := by
  rw [NonAdaptiveRandQueryAlg.approxProb_apply]
  have hev : ∀ s : Fin (zeroNonAdaptiveRandAlg ι).numSeeds,
      ((zeroNonAdaptiveRandAlg ι).alg s).eval x = 0 := fun _ ↦
    NonAdaptiveDetQueryAlg.eval_mk ∅ (fun _ ↦ 0) x
  simp_rw [hev, zero_sub, abs_neg]
  simp [hx, (zeroNonAdaptiveRandAlg ι).sum_weights]

private lemma approxProb_mono_eps {ι : Type*} (R : NonAdaptiveRandQueryAlg ι ℝ)
    (p : (ι → Bool) → ℝ) {η₁ η₂ : ℝ} (hη : η₁ ≤ η₂) (x : ι → Bool) :
    R.approxProb p η₁ x ≤ R.approxProb p η₂ x := by
  rw [NonAdaptiveRandQueryAlg.approxProb_apply, NonAdaptiveRandQueryAlg.approxProb_apply]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hw := R.weights_nonneg s
  split_ifs with h₁ h₂ <;> [exact le_rfl; exact absurd (h₁.trans hη) h₂; exact hw; exact le_rfl]

/-- For every polynomial $p : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier
degree at most $t$ and every $\varepsilon, \delta > 0$, there exists a randomized non-adaptive
classical query algorithm making at most $t\,\lceil 8 \log(2 / \delta) / \varepsilon^2 \rceil_+$
queries (and $0$ queries when $\delta \ge 1$ or $\varepsilon \ge 1$) that approximates $p(x)$ within
additive error $\varepsilon\,\|\widehat{p}\|_{\ell_1}$ with probability at least $1 - \delta$ at
every input $x$. -/
theorem exists_nonAdaptiveRand_fourierL1 {n t : ℕ} {p : (Fin n → Bool) → ℝ}
    (hdeg : BooleanFunction.HasFourierDegreeLE t p) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ R : NonAdaptiveRandQueryAlg (Fin n) ℝ,
      R.HasQueryBound (if 1 ≤ δ ∨ 1 ≤ ε then 0 else t * ⌈8 * Real.log (2 / δ) / ε ^ 2⌉₊) ∧
      ∀ x : Fin n → Bool, 1 - δ ≤ R.approxProb p (ε * fourierL1Norm p) x := by
  classical
  by_cases htriv : 1 ≤ δ ∨ 1 ≤ ε
  · refine ⟨zeroNonAdaptiveRandAlg (Fin n), ?_, fun x ↦ ?_⟩
    · simp only [htriv, ↓reduceIte]; exact zeroNonAdaptiveRandAlg_hasQueryBound (Fin n) 0
    · rcases htriv with hδ1 | hε1
      · linarith [(zeroNonAdaptiveRandAlg (Fin n)).approxProb_nonneg p (ε * fourierL1Norm p) x]
      · have habs : |p x| ≤ ε * fourierL1Norm p :=
          (abs_eval_le_fourierL1Norm p x).trans (by nlinarith [fourierL1Norm_nonneg p, hε1])
        rw [zeroNonAdaptiveRandAlg_approxProb_eq_one habs]; linarith
  · simp only [htriv, ↓reduceIte]
    push Not at htriv; obtain ⟨hδ_lt, _⟩ := htriv
    let L : ℝ := fourierL1Norm p
    rcases eq_or_lt_of_le (fourierL1Norm_nonneg p) with hL0 | hL_pos
    · refine ⟨zeroNonAdaptiveRandAlg (Fin n),
        zeroNonAdaptiveRandAlg_hasQueryBound (Fin n) _, fun x ↦ ?_⟩
      have habs : |p x| ≤ ε * fourierL1Norm p := by
        have h1 := abs_eval_le_fourierL1Norm p x
        rw [← hL0, mul_zero] at *; exact h1
      rw [zeroNonAdaptiveRandAlg_approxProb_eq_one habs]; linarith
    · let T : ℕ := ⌈8 * Real.log (2 / δ) / ε ^ 2⌉₊
      have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ).mpr (by linarith))
      have hT_ge1 : 1 ≤ T := Nat.ceil_pos.mpr (by positivity)
      let 𝒜 : Finset (Finset (Fin n)) := Finset.univ.filter (fun S : Finset (Fin n) ↦ S.card ≤ t)
      let α := {S : Finset (Fin n) // S ∈ 𝒜}
      have hα_ne : Nonempty α := ⟨⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le t⟩⟩⟩
      let ΩT := Fin T → α
      let e : Fin (Fintype.card ΩT) ≃ ΩT := (Fintype.equivFin ΩT).symm
      let q : α → ℝ := fun a ↦ |BooleanFunction.fourierCoeff p a.1| / L
      have hq_nn : ∀ a : α, 0 ≤ q a := fun a ↦ div_nonneg (abs_nonneg _) hL_pos.le
      have hsum_𝒜 : ∑ a : α, |BooleanFunction.fourierCoeff p a.1| = L := by
        rw [Finset.univ_eq_attach, Finset.sum_attach 𝒜 (fun S ↦ |BooleanFunction.fourierCoeff p S|)]
        dsimp [L]; rw [fourierL1Norm_def]
        refine Finset.sum_subset (Finset.subset_univ 𝒜) fun S _ hnot ↦ ?_
        have hgt : t < S.card := not_le.mp fun hle ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hle⟩)
        simp [BooleanFunction.hasFourierDegreeLE_iff.mp hdeg S hgt]
      have hq_sum : ∑ a : α, q a = 1 := by
        dsimp [q]; rw [← Finset.sum_div, hsum_𝒜, div_self hL_pos.ne']
      let sgn : α → ℝ := fun a ↦ if 0 ≤ BooleanFunction.fourierCoeff p a.1 then 1 else -1
      have hsgn_abs : ∀ a : α, |sgn a| = 1 := fun a ↦ by dsimp [sgn]; split_ifs <;> norm_num
      have hsgn_mul : ∀ a : α,
          |BooleanFunction.fourierCoeff p a.1| * sgn a = BooleanFunction.fourierCoeff p a.1 := by
        intro a; dsimp [sgn]; split_ifs with hge
        · rw [abs_of_nonneg hge, mul_one]
        · rw [abs_of_neg (not_le.mp hge)]; ring
      let J : ΩT → Finset (Fin n) := fun ω ↦ Finset.univ.biUnion (fun k : Fin T ↦ (ω k).1)
      let est : ΩT → (Fin n → Bool) → ℝ := fun ω x ↦
        L * ((1 / (T : ℝ)) * ∑ k : Fin T, sgn (ω k) * BooleanFunction.walshChar (ω k).1 x)
      have hJ_card : ∀ ω : ΩT, (J ω).card ≤ t * T := fun ω ↦
        Finset.card_biUnion_le.trans
          ((Finset.sum_le_sum fun k _ ↦ (Finset.mem_filter.mp (ω k).2).2).trans_eq
            (by simp [Nat.mul_comm]))
      have hest_dep : ∀ ω : ΩT, BooleanFunction.DependsOnlyOn (J ω) (est ω) := fun ω ↦
        BooleanFunction.dependsOnlyOn_iff.mpr fun _ _ hxy ↦ by
          dsimp [est]; congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1; rw [BooleanFunction.walshChar_def, BooleanFunction.walshChar_def]
          exact Finset.prod_congr rfl fun i hi ↦ by
            rw [hxy i (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hi⟩)]
      let R : NonAdaptiveRandQueryAlg (Fin n) ℝ :=
        { numSeeds := Fintype.card ΩT
          numSeeds_pos := Fintype.card_pos
          weights := fun s ↦ ∏ k : Fin T, q (e s k)
          weights_nonneg := fun s ↦ Finset.prod_nonneg fun k _ ↦ hq_nn (e s k)
          sum_weights := by
            rw [e.sum_comp (fun ω : ΩT ↦ ∏ k : Fin T, q (ω k)),
              ← Fintype.prod_sum (fun (_ : Fin T) (a : α) ↦ q a)]
            simp [hq_sum]
          alg := fun s ↦ NonAdaptiveDetQueryAlg.ofJunta (J (e s)) (est (e s)) }
      refine ⟨R, NonAdaptiveRandQueryAlg.hasQueryBound_iff.mpr fun s ↦ ?_, fun x ↦ ?_⟩
      · dsimp [R]; rw [NonAdaptiveDetQueryAlg.numQueries_ofJunta]; exact hJ_card (e s)
      · let Y : α → ℝ := fun a ↦ sgn a * BooleanFunction.walshChar a.1 x
        have hY_abs : ∀ a : α, |Y a| ≤ 1 := fun a ↦ by
          dsimp [Y]; rw [abs_mul, hsgn_abs a, BooleanFunction.abs_walshChar, one_mul]
        have hμ_eq : ∑ a : α, q a * Y a = p x / L := by
          have hp_𝒜 : p x = ∑ a : α,
              BooleanFunction.fourierCoeff p a.1 * BooleanFunction.walshChar a.1 x := by
            rw [Finset.univ_eq_attach, Finset.sum_attach 𝒜
              (fun S ↦ BooleanFunction.fourierCoeff p S * BooleanFunction.walshChar S x),
              BooleanFunction.fourier_inversion p x]; symm
            refine Finset.sum_subset (Finset.subset_univ 𝒜) fun S _ hnot ↦ ?_
            have hgt : t < S.card := not_le.mp fun hle ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hle⟩)
            simp [BooleanFunction.hasFourierDegreeLE_iff.mp hdeg S hgt]
          rw [hp_𝒜, Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          conv_rhs => rw [← hsgn_mul a]
          dsimp [q, Y]; ring
        have hfail_eq : 1 - R.approxProb p (ε * L) x =
            ∑ ω : ΩT, if ε < |(1 / (T : ℝ)) * (∑ k : Fin T, Y (ω k)) - ∑ a : α, q a * Y a|
              then (∏ k : Fin T, q (ω k)) else 0 := by
          rw [R.one_sub_approxProb_eq p (ε * L) x]; dsimp [R]
          rw [e.sum_comp (fun ω : ΩT ↦
            if ε * L < |(NonAdaptiveDetQueryAlg.ofJunta (J ω) (est ω)).eval x - p x|
              then ∏ k : Fin T, q (ω k) else 0)]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          have heval := NonAdaptiveDetQueryAlg.eval_ofJunta (hest_dep ω) x
          have hdiff : |est ω x - p x| =
              L * |(1 / (T : ℝ)) * (∑ k : Fin T, Y (ω k)) - ∑ a : α, q a * Y a| := by
            rw [hμ_eq]; dsimp [est, Y]
            have hL_ne : L ≠ 0 := hL_pos.ne'
            have hid : L * ((1 / (T : ℝ)) * ∑ k : Fin T,
                  sgn (ω k) * BooleanFunction.walshChar (ω k).1 x) - p x =
                L * ((1 / (T : ℝ)) * (∑ k : Fin T,
                  sgn (ω k) * BooleanFunction.walshChar (ω k).1 x) - p x / L) := by
              rw [mul_sub, mul_div_cancel₀ _ hL_ne]
            rw [hid, abs_mul, abs_of_pos hL_pos]
          have hiff : (ε * L < |est ω x - p x|) ↔
              ε < |(1 / (T : ℝ)) * (∑ k : Fin T, Y (ω k)) - ∑ a : α, q a * Y a| := by
            rw [hdiff, mul_comm ε L]; exact mul_lt_mul_iff_right₀ hL_pos
          simp [heval, hiff]
        have htail := hoeffding_abs_tail hq_nn hq_sum hY_abs hT_ge1 hε
        dsimp only at htail
        have hexp_le : 2 * Real.exp (-(T : ℝ) * ε ^ 2 / 8) ≤ δ := by
          have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (8 * Real.log (2 / δ) / ε ^ 2))
            (by positivity : 0 ≤ ε ^ 2 / 8)
          have h2 : 8 * Real.log (2 / δ) / ε ^ 2 * (ε ^ 2 / 8) = Real.log (2 / δ) := by
            field_simp [hε.ne']
          have hexp1 : Real.exp (-(T : ℝ) * ε ^ 2 / 8) ≤ Real.exp (-Real.log (2 / δ)) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [Real.exp_neg, Real.exp_log (by positivity : 0 < 2 / δ), inv_div] at hexp1
          linarith
        have h1_sub : 1 - R.approxProb p (ε * L) x ≤ δ := by
          rw [hfail_eq]; exact htail.trans hexp_le
        dsimp [L] at h1_sub; linarith

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le]
  exact (Real.log_exp (1 / 2 : ℝ)).symm.trans_le (Real.log_le_log (Real.exp_pos _) hexp_le)

/-- When $\delta \le 1 / 2$, the randomized non-adaptive spectral-sampling algorithm for any
degree-$\le t$ polynomial makes at most $32 t \log(1/\delta) / \varepsilon^2$ queries. -/
theorem exists_nonAdaptiveRand_fourierL1_log {n t : ℕ} {p : (Fin n → Bool) → ℝ}
    (hdeg : BooleanFunction.HasFourierDegreeLE t p)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    ∃ (q : ℕ) (R : NonAdaptiveRandQueryAlg (Fin n) ℝ),
      R.HasQueryBound q ∧
      (q : ℝ) ≤ 32 * (t : ℝ) * Real.log (1 / δ) / ε ^ 2 ∧
      ∀ x : Fin n → Bool, 1 - δ ≤ R.approxProb p (ε * fourierL1Norm p) x := by
  obtain ⟨R, hq, hprob⟩ := exists_nonAdaptiveRand_fourierL1 hdeg hε hδ
  let q : ℕ := if 1 ≤ δ ∨ 1 ≤ ε then 0 else t * ⌈8 * Real.log (2 / δ) / ε ^ 2⌉₊
  refine ⟨q, R, hq, ?_, hprob⟩
  have hlog2_le : Real.log 2 ≤ Real.log (1 / δ) :=
    Real.log_le_log zero_lt_two ((le_div_iff₀ hδ).mpr (by linarith))
  have hhalf_le : (1 / 2 : ℝ) ≤ Real.log (1 / δ) := half_le_log_two.trans hlog2_le
  by_cases htriv : 1 ≤ δ ∨ 1 ≤ ε
  · dsimp [q]; simp only [htriv, ↓reduceIte, Nat.cast_zero]; positivity
  · dsimp [q]; simp only [htriv, ↓reduceIte, Nat.cast_mul]
    push Not at htriv; obtain ⟨_, hε_lt⟩ := htriv
    have hlog2δ : Real.log (2 / δ) ≤ 2 * Real.log (1 / δ) := by
      rw [show 2 / δ = 2 * (1 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
      linarith
    let X : ℝ := 8 * Real.log (2 / δ) / ε ^ 2
    have hX_nn : 0 ≤ X := by
      have : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ).mpr (by linarith))
      positivity
    have hceil_le : (⌈X⌉₊ : ℝ) ≤ X + 1 := (Nat.ceil_lt_add_one hX_nn).le
    have hX_le : X ≤ 16 * Real.log (1 / δ) / ε ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
    have hone_le : 1 ≤ 16 * Real.log (1 / δ) / ε ^ 2 :=
      (one_le_div (sq_pos_of_pos hε)).mpr (by nlinarith)
    have hceil_bound : (⌈X⌉₊ : ℝ) ≤ 32 * Real.log (1 / δ) / ε ^ 2 := by
      linarith [show 16 * Real.log (1 / δ) / ε ^ 2 + 16 * Real.log (1 / δ) / ε ^ 2 =
        32 * Real.log (1 / δ) / ε ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left hceil_bound (Nat.cast_nonneg t)).trans_eq (by ring)

end SpectralSamplingSimulation

/-! ### Section 3: Corollary 1.8 — Classical Simulation of Non-Adaptive Quantum Algorithms -/

section NonAdaptiveQQASimulation

/-- For any $t$-query `NonAdaptiveQQA` accepting on a set `acceptOutcomes` of at most $r$
computational-basis outcomes and any $\varepsilon, \delta > 0$, there exists a randomized
non-adaptive classical query algorithm making at most
$2t\,\lceil 8 r^2 \log(2 / \delta) / \varepsilon^2 \rceil_+$ queries (and $0$ queries when
$\delta \ge 1$, $\varepsilon \ge 1$, or $r = 0$) that $\varepsilon$-approximates
`A.acceptProb acceptOutcomes` with probability at least $1 - \delta$ at every input $x$. -/
theorem NonAdaptiveQQA.exists_nonAdaptiveRand_sim {n t r : ℕ} (A : NonAdaptiveQQA n t)
    (acceptOutcomes : Finset ((Fin t → Fin (2 * n)) × Fin A.d))
    (hout : acceptOutcomes.card ≤ r) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ R : NonAdaptiveRandQueryAlg (Fin n) ℝ,
      R.HasQueryBound
        (if 1 ≤ δ ∨ 1 ≤ ε ∨ r = 0 then 0
         else 2 * t * ⌈8 * (r : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2⌉₊) ∧
      ∀ x : Fin n → Bool, 1 - δ ≤ R.approxProb (A.acceptProb acceptOutcomes) ε x := by
  let p := A.acceptProb acceptOutcomes
  by_cases htriv : 1 ≤ δ ∨ 1 ≤ ε ∨ r = 0
  · refine ⟨zeroNonAdaptiveRandAlg (Fin n), ?_, fun x ↦ ?_⟩
    · simp only [htriv, ↓reduceIte]; exact zeroNonAdaptiveRandAlg_hasQueryBound (Fin n) 0
    · rcases htriv with hδ1 | hε1 | hr0
      · linarith [(zeroNonAdaptiveRandAlg (Fin n)).approxProb_nonneg p ε x]
      · have habs : |p x| ≤ ε := by
          rw [abs_of_nonneg (A.acceptProb_nonneg acceptOutcomes x)]
          exact (A.acceptProb_le_one acceptOutcomes x).trans hε1
        rw [zeroNonAdaptiveRandAlg_approxProb_eq_one habs]; linarith
      · have hemp : acceptOutcomes = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hout.trans_eq hr0))
        have habs : |p x| ≤ ε := by
          dsimp [p]; rw [hemp, A.acceptProb_apply, Finset.sum_empty, abs_zero]; exact hε.le
        rw [zeroNonAdaptiveRandAlg_approxProb_eq_one habs]; linarith
  · simp only [htriv, ↓reduceIte]
    push Not at htriv; obtain ⟨hδ_lt, hε_lt, hr_ne⟩ := htriv
    have hr_pos : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr_ne
    have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr_ne
    let ε' : ℝ := ε / (r : ℝ)
    have hε'_pos : 0 < ε' := div_pos hε hr_pos
    have hε'_lt1 : ε' < 1 := (div_lt_iff₀ hr_pos).mpr (by linarith)
    obtain ⟨R, hq, hprob⟩ := exists_nonAdaptiveRand_fourierL1
      (A.hasFourierDegreeLE_acceptProb acceptOutcomes) hε'_pos hδ
    have hnot_triv' : ¬ (1 ≤ δ ∨ 1 ≤ ε') := by push Not; exact ⟨hδ_lt, hε'_lt1⟩
    simp only [hnot_triv', ↓reduceIte] at hq
    have hceil_eq : ⌈8 * Real.log (2 / δ) / ε' ^ 2⌉₊ =
        ⌈8 * (r : ℝ) ^ 2 * Real.log (2 / δ) / ε ^ 2⌉₊ := by
      congr 1; dsimp [ε']; field_simp [hε.ne', hr_pos.ne']
    rw [hceil_eq] at hq
    refine ⟨R, hq, fun x ↦ (hprob x).trans (approxProb_mono_eps R p ?_ x)⟩
    have hl1_le : fourierL1Norm p ≤ (r : ℝ) :=
      (A.fourierL1Norm_acceptProb_le acceptOutcomes).trans (Nat.cast_le.mpr hout)
    exact (mul_le_mul_of_nonneg_left hl1_le hε'_pos.le).trans_eq (div_mul_cancel₀ ε hr_pos.ne')

/-- When $\delta \le 1 / 2$, a $t$-query `NonAdaptiveQQA` accepting on at most $r$
computational-basis outcomes can be $\varepsilon$-approximated at every input with probability at
least $1 - \delta$ using at most $64 t r^2 \log(1/\delta) / \varepsilon^2$ non-adaptive classical
queries. -/
theorem NonAdaptiveQQA.exists_nonAdaptiveRand_sim_log {n t r : ℕ} (A : NonAdaptiveQQA n t)
    (acceptOutcomes : Finset ((Fin t → Fin (2 * n)) × Fin A.d))
    (hout : acceptOutcomes.card ≤ r)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) :
    ∃ (q : ℕ) (R : NonAdaptiveRandQueryAlg (Fin n) ℝ),
      R.HasQueryBound q ∧
      (q : ℝ) ≤ 64 * (t : ℝ) * (r : ℝ) ^ 2 * Real.log (1 / δ) / ε ^ 2 ∧
      ∀ x : Fin n → Bool, 1 - δ ≤ R.approxProb (A.acceptProb acceptOutcomes) ε x := by
  let p := A.acceptProb acceptOutcomes
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨0, zeroNonAdaptiveRandAlg (Fin n),
      zeroNonAdaptiveRandAlg_hasQueryBound (Fin n) 0, by simp, fun x ↦ ?_⟩
    have hemp : acceptOutcomes = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hout)
    have habs : |p x| ≤ ε := by
      dsimp [p]; rw [hemp, A.acceptProb_apply, Finset.sum_empty, abs_zero]; exact hε.le
    rw [zeroNonAdaptiveRandAlg_approxProb_eq_one habs]; linarith
  · have hr_pos : 0 < (r : ℝ) := by exact_mod_cast hr
    let ε' : ℝ := ε / (r : ℝ)
    have hε'_pos : 0 < ε' := div_pos hε hr_pos
    obtain ⟨q, R, hq, hq_le, hprob⟩ := exists_nonAdaptiveRand_fourierL1_log
      (A.hasFourierDegreeLE_acceptProb acceptOutcomes) hε'_pos hδ hδ_half
    refine ⟨q, R, hq, hq_le.trans_eq ?_, fun x ↦ (hprob x).trans (approxProb_mono_eps R p ?_ x)⟩
    · rw [Nat.cast_mul, Nat.cast_ofNat]; dsimp [ε']; field_simp [hε.ne', hr_pos.ne']; ring
    · have hl1_le : fourierL1Norm p ≤ (r : ℝ) :=
        (A.fourierL1Norm_acceptProb_le acceptOutcomes).trans (Nat.cast_le.mpr hout)
      exact (mul_le_mul_of_nonneg_left hl1_le hε'_pos.le).trans_eq (div_mul_cancel₀ ε hr_pos.ne')

end NonAdaptiveQQASimulation

end Papers.arxiv_2609_05201
