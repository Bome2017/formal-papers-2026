module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gye Jin Lee, Sunghyeon Jo, "Fidelity
   Estimation to a Known Quantum State Is Nearly Quadratic in the Smaller Rank",
   arXiv:2608.01770, https://arxiv.org/abs/2608.01770. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01770.BinomialThinning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Sample Complexity Theorem for Fidelity Estimation (Theorem 1.1)

This module assembles the main sample-complexity lower bound (Theorem 1.1, `thm:main`) and
intended-domain non-vacuity witnesses from *Fidelity Estimation to a Known Quantum State Is Nearly
Quadratic in the Smaller Rank* (`arXiv:2608.01770`, Gye Jin Lee and Sunghyeon Jo), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `QuantumEstimator.map`: classical post-processing of a `QuantumEstimator`.
* `QuantumEstimator.liftPurified`: lifting an `n`-copy mixed-state estimator to purified copies.

## Main results

* `fidelity_estimation_noncommuting_lower_bound`, `fidelity_estimation_sample_complexity`:
  Theorem 1.1 (`thm:main`), proving `S(r, ε) ≥ c r² / (ε² (log r)^C)` for all `r ≥ r₀` and
  `0 < ε ≤ ε₀`, already for the fixed rank-`r` reference `σ = P_T / r` on `ℂ^{2r}` and states
  not commuting with `σ`.
* `embeddedStateFin_noncommuting_witness`, `fidelityEstSucceeds_witness_zero`: non-degenerate
  intended-domain witnesses on `r = 2`, `ℂ^4`.
-/

public section

open Matrix Cslib.Quantum MeasureTheory ProbabilityTheory Filter
open scoped MatrixOrder ComplexOrder Kronecker BigOperators NNReal Topology InnerProductSpace

namespace Papers.arxiv_2608_01770

/-! ### Estimator operations and density-matrix entry bounds -/

section EstimatorHelpers

/-- Classical post-processing of a `QuantumEstimator` by a measurable function `f`. -/
def QuantumEstimator.map {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (E : QuantumEstimator ι n β) (f : β → γ) (hf : Measurable f) :
    QuantumEstimator ι n γ where
  effect S := E.effect (f ⁻¹' S)
  effect_posSemidef S hS := E.effect_posSemidef (f ⁻¹' S) (hf hS)
  effect_univ := by simp [E.effect_univ]
  effect_union S T hS hT hST := E.effect_union _ _ (hf hS) (hf hT) (hST.preimage f)

/-- Post-processing probability pulls back events via preimage. -/
theorem QuantumEstimator.prob_map {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (E : QuantumEstimator ι n β) (f : β → γ) (hf : Measurable f)
    (ρ : Matrix (Fin n → ι) (Fin n → ι) ℂ) (S : Set γ) :
    (E.map f hf).prob ρ S = E.prob ρ (f ⁻¹' S) := by
  rw [QuantumEstimator.prob_eq_re_trace, QuantumEstimator.prob_eq_re_trace]
  unfold QuantumEstimator.map
  rfl

/-- Lifting an `n`-copy estimator on `ι` to `ι × κ` by tensoring each effect with `I_{κ^{⊗n}}`,
which corresponds to tracing out the purifying register `κ` on each copy. -/
def QuantumEstimator.liftPurified {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {β : Type*} [MeasurableSpace β]
    (E : QuantumEstimator ι n β) (κ : Type*) [Fintype κ] [DecidableEq κ] :
    QuantumEstimator (ι × κ) n β where
  effect S := Matrix.of fun f g ↦
    if (fun t ↦ (f t).2) = (fun t ↦ (g t).2) then
      E.effect S (fun t ↦ (f t).1) (fun t ↦ (g t).1)
    else 0
  effect_posSemidef S hS := by
    let A := E.effect S
    have hA : A.PosSemidef := E.effect_posSemidef S hS
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext f g
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      by_cases hfg : (fun t ↦ (f t).2) = (fun t ↦ (g t).2)
      · simp only [hfg, ↓reduceIte]
        exact congrFun (congrFun hA.isHermitian.eq (fun t ↦ (f t).1)) (fun t ↦ (g t).1)
      · have hgf : (fun t ↦ (g t).2) ≠ (fun t ↦ (f t).2) := Ne.symm hfg
        simp [hfg, hgf]
    · let e := piProdEquiv n ι κ
      have hquad :
          star x ⬝ᵥ ((Matrix.of fun f g ↦
            if (fun t ↦ (f t).2) = (fun t ↦ (g t).2) then
              A (fun t ↦ (f t).1) (fun t ↦ (g t).1)
            else 0) *ᵥ x) =
          ∑ b : Fin n → κ,
            star (fun a : Fin n → ι ↦ x (e.symm (a, b))) ⬝ᵥ
              (A *ᵥ fun a : Fin n → ι ↦ x (e.symm (a, b))) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        simp_rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hinner (a' : Fin n → ι) :
            ∑ b' : Fin n → κ,
              star (x (e.symm (a, b))) *
                ((if (fun t ↦ (e.symm (a, b) t).2) = (fun t ↦ (e.symm (a', b') t).2) then
                    A (fun t ↦ (e.symm (a, b) t).1) (fun t ↦ (e.symm (a', b') t).1)
                  else 0) * x (e.symm (a', b'))) =
            star (x (e.symm (a, b))) * (A a a' * x (e.symm (a', b))) := by
          rw [Finset.sum_eq_single b]
          · simp [e, piProdEquiv_symm_apply]
          · intro b' _ hb'
            have hne : (fun t ↦ (e.symm (a, b) t).2) ≠ (fun t ↦ (e.symm (a', b') t).2) := by
              simpa [e, piProdEquiv_symm_apply] using Ne.symm hb'
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hinner]
      rw [hquad]
      exact Finset.sum_nonneg fun b _ ↦ hA.dotProduct_mulVec_nonneg _
  effect_univ := by
    ext f g
    simp only [Matrix.of_apply, E.effect_univ, Matrix.one_apply]
    by_cases h2 : (fun t ↦ (f t).2) = (fun t ↦ (g t).2)
    · by_cases h1 : (fun t ↦ (f t).1) = (fun t ↦ (g t).1)
      · have hfg : f = g := funext fun t ↦ Prod.ext (congrFun h1 t) (congrFun h2 t)
        simp [hfg]
      · have hfg : f ≠ g := fun h ↦ h1 (by subst h; rfl)
        simp [h1, h2, hfg]
    · have hfg : f ≠ g := fun h ↦ h2 (by subst h; rfl)
      simp [h2, hfg]
  effect_union S T hS hT hST := by
    ext f g
    simp only [Matrix.of_apply, Matrix.add_apply, E.effect_union S T hS hT hST]
    split_ifs <;> simp

/-- Lifting an estimator to purified copies reproduces the mixed-state Born probabilities on
`partialTraceRight ρ`. -/
theorem QuantumEstimator.prob_liftPurified {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {n : ℕ} {β : Type*} [MeasurableSpace β]
    (E : QuantumEstimator ι n β) (ρ : Matrix (ι × κ) (ι × κ) ℂ) (S : Set β) :
    (E.liftPurified κ).prob (tensorPowMatrix ρ n) S =
      E.prob (tensorPowMatrix (partialTraceRight ρ) n) S := by
  rw [QuantumEstimator.prob_eq_re_trace, QuantumEstimator.prob_eq_re_trace]
  unfold QuantumEstimator.liftPurified
  congr 1
  let e := piProdEquiv n ι κ
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, tensorPowMatrix_apply,
    partialTraceRight_apply]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc
    ∑ b : Fin n → κ, ∑ a' : Fin n → ι, ∑ b' : Fin n → κ,
        (if (fun t ↦ (e.symm (a, b) t).2) = (fun t ↦ (e.symm (a', b') t).2) then
          E.effect S (fun t ↦ (e.symm (a, b) t).1) (fun t ↦ (e.symm (a', b') t).1)
        else 0) * ∏ t : Fin n, ρ (e.symm (a', b') t) (e.symm (a, b) t)
      = ∑ b : Fin n → κ, ∑ a' : Fin n → ι,
          E.effect S a a' * ∏ t : Fin n, ρ (a' t, b t) (a t, b t) := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [Finset.sum_eq_single b]
          · simp [e, piProdEquiv_symm_apply]
          · intro b' _ hb'
            have hne : (fun t ↦ (e.symm (a, b) t).2) ≠ (fun t ↦ (e.symm (a', b') t).2) := by
              simpa [e, piProdEquiv_symm_apply] using Ne.symm hb'
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ a' : Fin n → ι, ∑ b : Fin n → κ,
          E.effect S a a' * ∏ t : Fin n, ρ (a' t, b t) (a t, b t) := Finset.sum_comm
    _ = ∑ a' : Fin n → ι, E.effect S a a' * ∏ t : Fin n, ∑ x : κ, ρ (a' t, x) (a t, x) := by
          refine Finset.sum_congr rfl fun a' _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          exact (Fintype.prod_sum (fun (t : Fin n) (x : κ) ↦ ρ (a' t, x) (a t, x))).symm

/-- Every entry of a density matrix has modulus at most `1`. -/
theorem norm_apply_le_one_of_isDensityMatrix {ι : Type*} [Fintype ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (i j : ι) :
    ‖ρ i j‖ ≤ 1 := by
  classical
  have hdiag_nn (k : ι) : 0 ≤ (ρ k k).re ∧ (ρ k k).im = 0 := by
    have hq := Complex.nonneg_iff.mp (hρ.1.dotProduct_mulVec_nonneg (Pi.single k (1 : ℂ)))
    have hq' : 0 ≤ (ρ k k).re ∧ 0 = (ρ k k).im := by
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hq
    exact ⟨hq'.1, hq'.2.symm⟩
  have hdiag_le (k : ι) : (ρ k k).re ≤ 1 := by
    have hsum : ∑ l : ι, (ρ l l).re = 1 := by
      have := congrArg Complex.re hρ.2
      simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using this
    rw [← hsum]
    exact Finset.single_le_sum (fun l _ ↦ (hdiag_nn l).1) (Finset.mem_univ k)
  by_cases hij : i = j
  · subst hij
    have hreal : ρ i i = ((ρ i i).re : ℂ) := Complex.ext rfl (hdiag_nn i).2
    rw [hreal, Complex.norm_real, Real.norm_of_nonneg (hdiag_nn i).1]
    exact hdiag_le i
  · by_cases hz : ρ i j = 0
    · simp [hz]
    · let c : ℂ := ρ i j / (‖ρ i j‖ : ℂ)
      have hnorm_pos : 0 < ‖ρ i j‖ := norm_pos_iff.mpr hz
      have hnorm_ne : (‖ρ i j‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_pos)
      have hc_mul : star c * c = 1 := by
        dsimp [c]
        rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, Complex.conj_mul', sq]
        exact div_self (mul_ne_zero hnorm_ne hnorm_ne)
      have hca : star c * ρ i j = (‖ρ i j‖ : ℂ) := by
        dsimp [c]
        rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ hnorm_ne]
      have hji : ρ j i = star (ρ i j) := by
        have h := congrFun (congrFun hρ.1.isHermitian.eq j) i
        simpa [Matrix.conjTranspose_apply] using h.symm
      have hac : ρ j i * c = (‖ρ i j‖ : ℂ) := by
        rw [hji]
        have := congrArg star hca
        simpa [star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm] using this
      let x : ι → ℂ := Pi.single (M := fun _ : ι ↦ ℂ) i c - Pi.single (M := fun _ : ι ↦ ℂ) j 1
      have hq := (Complex.nonneg_iff.mp (hρ.1.dotProduct_mulVec_nonneg x)).1
      have hquad : star x ⬝ᵥ (ρ *ᵥ x) = ρ i i + ρ j j - 2 * (‖ρ i j‖ : ℂ) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, x, Pi.sub_apply]
        have hx_row (k : ι) :
            ∑ l : ι, ρ k l *
              (Pi.single (M := fun _ : ι ↦ ℂ) i c l - Pi.single (M := fun _ : ι ↦ ℂ) j 1 l) =
              ρ k i * c - ρ k j := by
          simp only [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_one]
        simp_rw [hx_row]
        simp only [star_sub, sub_mul, Finset.sum_sub_distrib, Pi.single_apply,
          apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, star_one, one_mul]
        calc
          star c * (ρ i i * c - ρ i j) - (ρ j i * c - ρ j j)
            = (star c * c) * ρ i i - star c * ρ i j - ρ j i * c + ρ j j := by ring
          _ = ρ i i + ρ j j - 2 * (‖ρ i j‖ : ℂ) := by rw [hc_mul, one_mul, hca, hac]; ring
      rw [hquad] at hq
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hq
      linarith [hdiag_le i, hdiag_le j]

/-- Entrywise integrability of `n`-th tensor powers of an a.e. density-matrix family. -/
theorem integrable_tensorPowMatrix_of_ae_dm {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {state : Ω → Matrix ι ι ℂ} {n : ℕ}
    (hmeas : ∀ i j, Measurable (fun ω ↦ state ω i j))
    (hdm : ∀ᵐ ω ∂μ, IsDensityMatrix (state ω))
    (f g : Fin n → ι) :
    Integrable (fun ω ↦ tensorPowMatrix (state ω) n f g) μ := by
  classical
  have hm : Measurable (fun ω ↦ tensorPowMatrix (state ω) n f g) := by
    simp only [tensorPowMatrix_apply]
    exact Finset.measurable_prod _ fun t _ ↦ hmeas (f t) (g t)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards [hdm] with ω hω
  rw [tensorPowMatrix_apply, norm_prod]
  calc
    ∏ t : Fin n, ‖state ω (f t) (g t)‖ ≤ ∏ _t : Fin n, (1 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦
        norm_apply_le_one_of_isDensityMatrix hω (f t) (g t)
    _ = 1 := by simp

/-- Entrywise measurability of `G ↦ |ψ_G⟩⟨ψ_G|`. -/
theorem measurable_pureState_normalizedVec {r : ℕ} (a b : Fin r × Fin r) :
    Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ pureState (normalizedVec G) a b) := by
  simp only [pureState_apply]
  have hcoord (p : Fin r × Fin r) :
      Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (normalizedVec G).ofLp p) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℂ) p).measurable.comp measurable_normalizedVec
  exact (hcoord a).mul (Complex.continuous_conj.measurable.comp (hcoord b))

private lemma measurable_embeddedStateFin {r : ℕ} (q : ℝ) (a b : Fin (2 * r)) :
    Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ embeddedStateFin G q a b) := by
  simp only [embeddedStateFin_eq, embeddedState_eq, Matrix.submatrix_apply, partialTraceRight_apply,
    pureState_apply]
  refine Finset.measurable_sum _ fun e _ ↦ Measurable.mul ?_ ?_
  · have hcoord (x : Fin r ⊕ Fin r) :
        Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (embeddedPureVec G q).ofLp (x, e)) := by
      cases x with
      | inl i =>
        simp only [embeddedPureVec_inl]
        exact measurable_const.mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) (i, e)).measurable.comp measurable_normalizedVec)
      | inr i =>
        simp only [embeddedPureVec_inr]
        exact measurable_const
    exact hcoord (finTwoMulEquivSum r a)
  · refine Complex.continuous_conj.measurable.comp ?_
    have hcoord (x : Fin r ⊕ Fin r) :
        Measurable (fun G : Matrix (Fin r) (Fin r) ℂ ↦ (embeddedPureVec G q).ofLp (x, e)) := by
      cases x with
      | inl i =>
        simp only [embeddedPureVec_inl]
        exact measurable_const.mul
          ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) (i, e)).measurable.comp measurable_normalizedVec)
      | inr i =>
        simp only [embeddedPureVec_inr]
        exact measurable_const
    exact hcoord (finTwoMulEquivSum r b)

private lemma exists_r0_log_rpow_le (C : ℝ) :
    ∃ r₀ : ℕ, 40 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r → (Real.log (r : ℝ)) ^ C ≤ (r : ℝ) := by
  have hlo : (fun x : ℝ ↦ (Real.log x) ^ C) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop C one_pos
  have hev := hlo.bound (by norm_num : (0 : ℝ) < 1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨R, hR⟩ := hev
  refine ⟨max 40 (Nat.ceil (max R 2)), le_max_left _ _, fun r hr ↦ ?_⟩
  have hr40 : 40 ≤ r := le_trans (le_max_left _ _) hr
  have hrR : R ≤ (r : ℝ) := by
    have h1 : max R 2 ≤ (r : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hr)
    exact (le_max_left _ _).trans h1
  have hr_pos : (0 : ℝ) < r := by positivity
  have hlog_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ r))
  have hbd := hR (r : ℝ) hrR
  rw [one_mul, Real.rpow_one, Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn C),
    Real.norm_of_nonneg hr_pos.le] at hbd
  exact hbd

end EstimatorHelpers

/-! ### Theorem 1.1: Sample complexity of fidelity estimation (`thm:main`) -/

section MainFidelityTheorem

/-- **Theorem 1.1 (`thm:main`, fixed noncommuting reference form)**:
there exist universal constants `c, C, ε₀ > 0` and `r₀ ≥ 16` such that, for every `r ≥ r₀` and
`0 < ε ≤ ε₀`, estimating the root Uhlmann fidelity to the fixed rank-`r` reference state
`σ = P_T / r` on `ℂ^{2r}` over states `ρ` not commuting with `σ` to additive error `ε` with
success probability at least `2 / 3` requires at least `c r² / (ε² (log r)^C)` copies. -/
theorem fidelity_estimation_noncommuting_lower_bound :
    ∃ (c C ε₀ : ℝ) (r₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ 16 ≤ r₀ ∧
      ∀ (r : ℕ), r₀ ≤ r → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        ∀ (n : ℕ),
          FidelityEstSucceedsOn (2 * r) (refStateFin r)
            {ρ | ρ * refStateFin r ≠ refStateFin r * ρ} ε n →
          c * (r : ℝ) ^ 2 / (ε ^ 2 * (Real.log r) ^ C) ≤ (n : ℝ) := by
  obtain ⟨γ, α_star, C₂, r₁, hγ_pos, hγ_le1, _, _, hC₂_ge, hr₁_ge, hpkg⟩ :=
    base_separated_priors_package
  obtain ⟨r₂, hr₂_ge, hlog_le⟩ := exists_r0_log_rpow_le C₂
  let Δ : ℝ := 3 * γ / 4
  have hΔ_pos : 0 < Δ := by positivity
  let ε₀ : ℝ := Δ / 8
  have hε₀_pos : 0 < ε₀ := by positivity
  let c : ℝ := Δ ^ 2 / 64
  have hc_pos : 0 < c := by positivity
  let r₀ : ℕ := max r₁ r₂
  have hr₀_16 : 16 ≤ r₀ := le_trans hr₁_ge (le_max_left _ _)
  refine ⟨c, C₂, ε₀, r₀, hc_pos, by linarith only [hC₂_ge], hε₀_pos, hr₀_16,
    fun r hr ε hε_pos hε_le n hsucc ↦ ?_⟩
  have hr₁ : r₁ ≤ r := le_trans (le_max_left _ _) hr
  have hr₂ : r₂ ≤ r := le_trans (le_max_right _ _) hr
  have hr40 : 40 ≤ r := le_trans hr₂_ge hr₂
  have hr_pos : 0 < r := by omega
  obtain ⟨m, μ₀, μ₁, hm1, hm_ge, hprob₀, hprob₁, hnz₀, hnz₁, hph₀, hph₁, hlow₀, hhigh₁, hdt_base⟩ :=
    hpkg r hr₁
  have hlog_r : (Real.log (r : ℝ)) ^ C₂ ≤ (r : ℝ) := hlog_le r hr₂
  clear hpkg hlog_le
  have : IsProbabilityMeasure μ₀ := hprob₀
  have : IsProbabilityMeasure μ₁ := hprob₁
  by_contra hlt
  push Not at hlt
  set q : ℝ := (4 * ε / Δ) ^ 2
  have hq_pos : 0 < q := by positivity
  have hq_le : q ≤ 1 / 4 := by
    have h1 : 4 * ε / Δ ≤ 1 / 2 := by
      rw [div_le_iff₀ hΔ_pos]
      dsimp [ε₀] at hε_le
      linarith only [hε_le]
    have h2 : 0 ≤ 4 * ε / Δ := by positivity
    nlinarith only [h1, h2]
  have hq_lt1 : q < 1 := by linarith only [hq_le]
  have hnq : (n : ℝ) * q ≤ (m : ℝ) / 4 := by
    have hc_eq : c * (r : ℝ) ^ 2 / (ε ^ 2 * (Real.log r) ^ C₂) =
        ((r : ℝ) ^ 2 / (Real.log r) ^ C₂) / (4 * q) := by
      dsimp [c, q]
      have hεne : ε ≠ 0 := ne_of_gt hε_pos
      have hΔne : Δ ≠ 0 := ne_of_gt hΔ_pos
      have hlogne : (Real.log r) ^ C₂ ≠ 0 :=
        ne_of_gt (Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < r))) C₂)
      field_simp [hεne, hΔne, hlogne]
      ring
    have hn_lt : (n : ℝ) < (m : ℝ) / (4 * q) := by
      calc
        (n : ℝ) < c * (r : ℝ) ^ 2 / (ε ^ 2 * (Real.log r) ^ C₂) := hlt
        _ = ((r : ℝ) ^ 2 / (Real.log r) ^ C₂) / (4 * q) := hc_eq
        _ ≤ (m : ℝ) / (4 * q) := div_le_div_of_nonneg_right hm_ge (by positivity)
    have h4q : 0 < 4 * q := by positivity
    have hmul := (lt_div_iff₀ h4q).mp hn_lt
    linarith only [hmul]
  -- Show `6 ≤ m` so `(e / 4)^m + 3 / r < 1 / 3`.
  have hm6 : 6 ≤ m := by
    have hr_le_m : (r : ℝ) ≤ (m : ℝ) := by
      have hlog_pos : 0 < (Real.log (r : ℝ)) ^ C₂ :=
        Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < r))) C₂
      have hdiv : (r : ℝ) ≤ (r : ℝ) ^ 2 / (Real.log (r : ℝ)) ^ C₂ := by
        rw [le_div_iff₀ hlog_pos]
        nlinarith only [hlog_r, show (0 : ℝ) ≤ (r : ℝ) by positivity]
      exact hdiv.trans hm_ge
    have h6m : (6 : ℝ) ≤ (m : ℝ) :=
      by linarith only [hr_le_m, show (40 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr40]
    exact_mod_cast h6m
  have hdt_emb :
      traceDistance (avgEmbeddedMixedStateFin μ₀ q n)
        (avgEmbeddedMixedStateFin μ₁ q n) < 1 / 3 := by
    have h1 := traceDistance_avgEmbeddedMixedStateFin_le hr_pos hq_pos.le hq_lt1.le hnq
      hnz₀ hnz₁ hph₀ hph₁
    have h2 : (Real.exp 1 / 4) ^ m ≤ (7 / 10 : ℝ) ^ 6 := by
      have hexp7 : Real.exp 1 / 4 ≤ 7 / 10 := by linarith only [Real.exp_one_lt_d9]
      calc
        (Real.exp 1 / 4) ^ m ≤ (7 / 10 : ℝ) ^ m :=
          pow_le_pow_left₀ (by positivity) hexp7 m
        _ ≤ (7 / 10 : ℝ) ^ 6 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm6
    have h3 : 3 / (r : ℝ) ≤ 3 / 40 := by
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hr40)
    have h7 : (7 / 10 : ℝ) ^ 6 < 1 / 8 := by norm_num
    linarith only [h1, h2, h3, h7, hdt_base]
  rw [fidelityEstSucceedsOn_iff] at hsucc
  rcases hsucc with ⟨E, hE⟩
  have hstat₀ : ∀ᵐ G ∂μ₀, IsDensityMatrix (embeddedStateFin G q) :=
    hnz₀.mono fun G hG ↦ isDensityMatrix_embeddedStateFin hr_pos hq_pos.le hq_lt1.le hG
  have hstat₁ : ∀ᵐ G ∂μ₁, IsDensityMatrix (embeddedStateFin G q) :=
    hnz₁.mono fun G hG ↦ isDensityMatrix_embeddedStateFin hr_pos hq_pos.le hq_lt1.le hG
  have hint₀ := integrable_tensorPowMatrix_of_ae_dm (n := n) (measurable_embeddedStateFin q) hstat₀
  have hint₁ := integrable_tensorPowMatrix_of_ae_dm (n := n) (measurable_embeddedStateFin q) hstat₁
  have hT₀ : ∀ᵐ G ∂μ₀, rootFidelity (embeddedStateFin G q) (refStateFin r) ≤
      Real.sqrt q * (γ / 4) := by
    filter_upwards [hnz₀, hlow₀] with G hG hlow
    rw [rootFidelity_embeddedStateFin hr_pos hq_pos.le hq_lt1.le hG]
    exact mul_le_mul_of_nonneg_left hlow.2 (Real.sqrt_nonneg q)
  have hT₁ : ∀ᵐ G ∂μ₁, Real.sqrt q * γ ≤
      rootFidelity (embeddedStateFin G q) (refStateFin r) := by
    filter_upwards [hnz₁, hhigh₁] with G hG hhigh
    rw [rootFidelity_embeddedStateFin hr_pos hq_pos.le hq_lt1.le hG]
    exact mul_le_mul_of_nonneg_left hhigh (Real.sqrt_nonneg q)
  have hsqrt_q : Real.sqrt q = 4 * ε / Δ := by
    dsimp [q]; exact Real.sqrt_sq (by positivity)
  have hgap : 2 * ε < Real.sqrt q * γ - Real.sqrt q * (γ / 4) := by
    have hrew : Real.sqrt q * γ - Real.sqrt q * (γ / 4) = Real.sqrt q * Δ := by
      dsimp [Δ]; ring
    rw [hrew, hsqrt_q, div_mul_cancel₀ _ (ne_of_gt hΔ_pos)]
    linarith only [hε_pos]
  have hacc₀ : ∀ᵐ G ∂μ₀, (2 / 3 : ℝ) ≤
      E.prob (tensorPowMatrix (embeddedStateFin G q) n)
        {y : ℝ | |y - rootFidelity (embeddedStateFin G q) (refStateFin r)| ≤ ε} := by
    filter_upwards [hnz₀, hstat₀] with G hG hdm
    exact hE (embeddedStateFin G q)
      (embeddedStateFin_not_commute_refStateFin hr_pos hq_pos hq_lt1 hG) hdm
  have hacc₁ : ∀ᵐ G ∂μ₁, (2 / 3 : ℝ) ≤
      E.prob (tensorPowMatrix (embeddedStateFin G q) n)
        {y : ℝ | |y - rootFidelity (embeddedStateFin G q) (refStateFin r)| ≤ ε} := by
    filter_upwards [hnz₁, hstat₁] with G hG hdm
    exact hE (embeddedStateFin G q)
      (embeddedStateFin_not_commute_refStateFin hr_pos hq_pos hq_lt1 hG) hdm
  rw [avgEmbeddedMixedStateFin_eq, avgEmbeddedMixedStateFin_eq] at hdt_emb
  exact two_prior_lower_bound
    (state₀ := fun G ↦ embeddedStateFin G q) (state₁ := fun G ↦ embeddedStateFin G q)
    (T := fun ρ ↦ rootFidelity ρ (refStateFin r))
    hstat₀ hstat₁ hint₀ hint₁ hT₀ hT₁ hgap hdt_emb E hacc₀ hacc₁

/-- **Theorem 1.1 (`thm:main`, sample complexity `S(r, ε)`)**:
there exist universal constants `c, C, ε₀ > 0` and `r₀ ≥ 16` such that for every `r ≥ r₀` and
`0 < ε ≤ ε₀`, every valid `n`-copy fidelity estimator for rank-`≤ r` known references requires
`c r² / (ε² (log r)^C) ≤ n`, and consequently
`(⌈c r² / (ε² (log r)^C)⌉₊ : ℕ∞) ≤ fidelitySampleComplexity r ε`. -/
theorem fidelity_estimation_sample_complexity :
    ∃ (c C ε₀ : ℝ) (r₀ : ℕ), 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ 16 ≤ r₀ ∧
      ∀ (r : ℕ), r₀ ≤ r → ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
        (∀ n : ℕ, FidelityEstSucceeds r ε n →
          c * (r : ℝ) ^ 2 / (ε ^ 2 * (Real.log r) ^ C) ≤ (n : ℝ)) ∧
        ((Nat.ceil (c * (r : ℝ) ^ 2 / (ε ^ 2 * (Real.log r) ^ C)) : ℕ∞) ≤
          fidelitySampleComplexity r ε) := by
  obtain ⟨c, C, ε₀, r₀, hc, hC, hε₀, hr₀, hmain⟩ := fidelity_estimation_noncommuting_lower_bound
  refine ⟨c, C, ε₀, r₀, hc, hC, hε₀, hr₀, fun r hr ε hε0 hε1 ↦ ?_⟩
  have hlb : ∀ n : ℕ, FidelityEstSucceeds r ε n →
      c * (r : ℝ) ^ 2 / (ε ^ 2 * (Real.log r) ^ C) ≤ (n : ℝ) := by
    intro n hsucc
    have hr_pos : 0 < r := by omega
    rw [fidelityEstSucceeds_iff] at hsucc
    have hon := hsucc (2 * r) (refStateFin r) (isDensityMatrix_refStateFin hr_pos)
      (rank_refStateFin_eq hr_pos).le
    rw [fidelityEstSucceedsOn_iff] at hon
    refine hmain r hr ε hε0 hε1 n ?_
    rw [fidelityEstSucceedsOn_iff]
    rcases hon with ⟨E, hE⟩
    exact ⟨E, fun ρ _ hρ ↦ hE ρ (Set.mem_univ ρ) hρ⟩
  refine ⟨hlb, ?_⟩
  rw [le_fidelitySampleComplexity_iff]
  intro n hn
  exact_mod_cast Nat.ceil_le.mpr (hlb n hn)

end MainFidelityTheorem

/-! ### Non-degenerate intended-domain joint-hypothesis witnesses -/

section Witnesses

/-- Non-degenerate witness on `r = 2`, `G = I_2`, `q = 1 / 2`: `refStateFin 2` is a rank-`2`
density matrix on `ℂ^4`, `embeddedStateFin 1 (1 / 2)` is a density matrix on `ℂ^4` that does not
commute with `refStateFin 2`, and `F(ω_{I_2, 1/2}, σ) = √(1 / 2)`. -/
theorem embeddedStateFin_noncommuting_witness :
    IsDensityMatrix (refStateFin 2) ∧
    (refStateFin 2).rank = 2 ∧
    IsDensityMatrix (embeddedStateFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 2)) ∧
    embeddedStateFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 2) * refStateFin 2 ≠
      refStateFin 2 * embeddedStateFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 2) ∧
    rootFidelity (embeddedStateFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 / 2)) (refStateFin 2) =
      Real.sqrt (1 / 2) := by
  have h1_ne : (1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 0 := one_ne_zero
  refine ⟨isDensityMatrix_refStateFin (by norm_num), rank_refStateFin_eq (by norm_num),
    isDensityMatrix_embeddedStateFin (by norm_num) (by norm_num) (by norm_num) h1_ne,
    embeddedStateFin_not_commute_refStateFin (by norm_num) (by norm_num) (by norm_num) h1_ne, ?_⟩
  rw [rootFidelity_embeddedStateFin (by norm_num) (by norm_num) (by norm_num) h1_ne]
  have hnn : normalizedNuclear (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [normalizedNuclear_eq]
    have htn : (1 : Matrix (Fin 2) (Fin 2) ℂ).traceNorm = 2 := by
      rw [traceNorm_eq_re_trace_of_posSemidef Matrix.PosSemidef.one]
      simp
    have hfn : ‖matrixVec (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = Real.sqrt 2 := by
      have hsq : ‖matrixVec (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 = 2 := by
        rw [norm_matrixVec_sq_eq_trace]
        simp
      have hnn' := norm_nonneg (matrixVec (1 : Matrix (Fin 2) (Fin 2) ℂ))
      have := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq hnn'] at this
    rw [htn, hfn]
    norm_num
  rw [hnn, mul_one]

/-- Non-vacuity witness for `FidelityEstSucceeds` at error `ε = 1` and `n = 0` copies (using the
constant estimator returning `0`, since `0 ≤ F(ρ, σ) ≤ 1`). -/
theorem fidelityEstSucceeds_witness_zero :
    FidelityEstSucceedsOn 4 (refStateFin 2)
      {ρ | ρ * refStateFin 2 ≠ refStateFin 2 * ρ} 1 0 := by
  rw [fidelityEstSucceedsOn_iff]
  let M : POVM Unit (Fin 0 → Fin 4) :=
    { effect := fun _ ↦ 1
      posSemidef := fun _ ↦ Matrix.PosSemidef.one
      sum_effect := by simp }
  refine ⟨QuantumEstimator.ofPOVM M (fun _ ↦ (0 : ℝ)), fun ρ _ hρ ↦ ?_⟩
  rw [QuantumEstimator.prob_ofPOVM]
  have hF_nn : 0 ≤ rootFidelity ρ (refStateFin 2) := by
    unfold rootFidelity
    exact Matrix.traceNorm_nonneg _
  have hF_le1 : rootFidelity ρ (refStateFin 2) ≤ 1 := by
    -- `F(ρ, σ) = ‖√ρ √σ‖₁ ≤ ‖√ρ‖_F ‖√σ‖_F = √(tr ρ) √(tr σ) = 1`.
    rw [rootFidelity_eq_re_trace_cfc_sqrt hρ.1]
    have hσ := isDensityMatrix_refStateFin (r := 2) (by norm_num)
    let A : Matrix (Fin 4) (Fin 4) ℂ := CFC.sqrt ρ
    let B : Matrix (Fin 4) (Fin 4) ℂ := CFC.sqrt (refStateFin 2)
    have hA_psd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
    have hB_psd : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (refStateFin 2))
    have hsq : (B * A) * (B * A)ᴴ = B * ρ * B := by
      rw [Matrix.conjTranspose_mul, hA_psd.isHermitian.eq, hB_psd.isHermitian.eq,
        Matrix.mul_assoc, ← Matrix.mul_assoc A A, CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg,
        Matrix.mul_assoc]
    have hF_eq : (CFC.sqrt (B * ρ * B)).trace.re = (B * A).traceNorm := by
      rw [← hsq, ← Matrix.traceNorm_conjTranspose (B * A)]
      unfold Matrix.traceNorm
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hF_eq]
    obtain ⟨U, hU, hUeq, _⟩ := Matrix.traceNorm_eq_max_re_trace (B * A)
    rw [← hUeq]
    -- Cauchy--Schwarz for Hilbert--Schmidt inner product `Re tr(Uᴴ B A) ≤ ‖B‖_F ‖A‖_F = 1`.
    have htr_re : (Uᴴ * (B * A)).trace.re ≤ ‖matrixVec (Bᴴ * U)‖ * ‖matrixVec A‖ := by
      have h1 : (Uᴴ * (B * A)).trace =
        ∑ p : Fin 4 × Fin 4, star ((Bᴴ * U) p.1 p.2) * A p.1 p.2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
          Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
        calc
          ∑ i : Fin 4, ∑ j : Fin 4, star (U j i) * ∑ k : Fin 4, B j k * A k i
            = ∑ k : Fin 4, ∑ i : Fin 4, (∑ j : Fin 4, star (U j i) * B j k) * A k i := by
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext j
                  rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = ∑ k : Fin 4, ∑ i : Fin 4, (∑ j : Fin 4, star (U j i) * B j k) * A k i := rfl
          _ = _ := by
                refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hinner : (Uᴴ * (B * A)).trace = ⟪matrixVec (Bᴴ * U), matrixVec A⟫_ℂ := by
        rw [h1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rcases p with ⟨i, j⟩
        simp [matrixVec_apply, mul_comm]
      calc
        (Uᴴ * (B * A)).trace.re ≤ ‖(Uᴴ * (B * A)).trace‖ := Complex.re_le_norm _
        _ = ‖⟪matrixVec (Bᴴ * U), matrixVec A⟫_ℂ‖ := by rw [hinner]
        _ ≤ ‖matrixVec (Bᴴ * U)‖ * ‖matrixVec A‖ := norm_inner_le_norm _ _
    have hA_fn : ‖matrixVec A‖ = 1 := by
      have hsqA : ‖matrixVec A‖ ^ 2 = 1 := by
        rw [norm_matrixVec_sq_eq_trace, hA_psd.isHermitian.eq,
          CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg, hρ.2, Complex.one_re]
      nlinarith [norm_nonneg (matrixVec A)]
    have hBU_fn : ‖matrixVec (Bᴴ * U)‖ = 1 := by
      have hU1 : U * Uᴴ = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
      have hsqB : ‖matrixVec (Bᴴ * U)‖ ^ 2 = 1 := by
        rw [norm_matrixVec_sq_eq_trace, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc, ← Matrix.mul_assoc U, hU1, Matrix.one_mul, hB_psd.isHermitian.eq,
          CFC.sqrt_mul_sqrt_self (refStateFin 2) hσ.1.nonneg, hσ.2, Complex.one_re]
      nlinarith [norm_nonneg (matrixVec (Bᴴ * U))]
    rw [hA_fn, hBU_fn, mul_one] at htr_re
    exact htr_re
  have hmem : (0 : ℝ) ∈ {y : ℝ | |y - rootFidelity ρ (refStateFin 2)| ≤ 1} := by
    simp only [Set.mem_ofPred_eq, zero_sub, abs_neg, abs_of_nonneg hF_nn]
    exact hF_le1
  have htr : M.densityProb (tensorPowMatrix ρ 0) () = 1 := by
    unfold POVM.densityProb
    simp [M, Matrix.trace, Matrix.diag, tensorPowMatrix_apply]
  simp [hmem, htr]
  norm_num

end Witnesses

end Papers.arxiv_2608_01770
