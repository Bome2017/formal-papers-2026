module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Qi Zhang, "Revisiting Positive Exponent
   power weighted Stein-Weiss inequalities in $L^1$", arXiv:2610.11048,
   https://arxiv.org/abs/2610.11048. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_11048.Cocanceling
public import Papers.arxiv_2610_11048.KernelApprox
public import Papers.arxiv_2610_11048.Prelims

import PaperLib.Analysis.MvPolynomial.Hobson

/-!
# Linear Independence of Riesz Kernel Derivatives and Moment Necessity

This module formalizes the necessity half of the positive-exponent $L^1$ Stein--Weiss
characterization for Riesz potentials $\mathcal{I}_\lambda$:

1. **Linear independence and even-exponent factorization (`linear_independence`)**:
   characterizes homogeneous combinations `∑_{|α|=ℓ} c_α ∂^α (‖x‖ ^ (λ - n))` vanishing on
   `{0}ᶜ` via Hobson's differentiation theorem (`linear_independence_generic` when `λ` is not
   a positive even integer `≤ ℓ`, and `linear_independence_even` when `λ = 2k ≤ ℓ`).
2. **Necessary moment conditions (`necessity_mean_0`, `necessity_mean_0_scalar`)**:
   shows that any `f ∈ C^∞_c(ℝ^n, E)` satisfying the power-weighted `L^q(|x|^b)` Stein--Weiss
   bound against `L^1(|x|^a)` (`n ≥ 2`, `0 < λ < n`, `a > 0`, `1 ≤ q`, `(n + b) / q = n - λ + a`)
   must satisfy `VanishingMomentCond (Nat.ceil a - 1) f` in the generic case and
   `PolyharmonicMomentCond k₀ (Nat.ceil a - 1) f` together with the `|ξ|^{2k₀}` polynomial
   factorization of `momentPoly` in the exceptional case `λ = 2k₀ ≤ Nat.ceil a - 1`.

## Main declarations

* `Papers.arxiv_2610_11048.linear_independence_generic`,
  `Papers.arxiv_2610_11048.linear_independence_even`,
  `Papers.arxiv_2610_11048.linear_independence`
* `Papers.arxiv_2610_11048.necessity_mean_0_generic`,
  `Papers.arxiv_2610_11048.necessity_mean_0_even`,
  `Papers.arxiv_2610_11048.necessity_mean_0`,
  `Papers.arxiv_2610_11048.necessity_mean_0_scalar`

## Source correspondence

* Source: `Nececessity_paper_v9.2.tex` (`arXiv:2610.11048`, Wen Qi Zhang).
* Lemma `linear_independence`: `Papers.arxiv_2610_11048.linear_independence_generic`,
  `Papers.arxiv_2610_11048.linear_independence_even`,
  `Papers.arxiv_2610_11048.linear_independence`.
* Proposition `necessity_mean_0`: `Papers.arxiv_2610_11048.necessity_mean_0_generic`,
  `Papers.arxiv_2610_11048.necessity_mean_0_even`, `Papers.arxiv_2610_11048.necessity_mean_0`,
  `Papers.arxiv_2610_11048.necessity_mean_0_scalar` (generalized to all `1 ≤ q` without requiring
  `q ≤ n / (n - λ)`).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory MvPolynomial TauCeti
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2610_11048

/-! ### Section 1: Linear Independence of Riesz Kernel Partial Derivatives -/

section LinearIndependence

private lemma isHomogeneous_sum_multiIndexDegEq {n ℓ : ℕ} (c : (Fin n →₀ ℕ) → ℝ) :
    (∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
      c α • MvPolynomial.monomial α (1 : ℝ)).IsHomogeneous ℓ := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α hα ↦ ?_
  have hdeg : α.degree = ℓ := by
    rw [Finsupp.degree_eq_sum]
    exact MvPolynomial.mem_multiIndexDegEqFinset.mp hα
  rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  exact MvPolynomial.isHomogeneous_monomial _ hdeg

private lemma diffFunOp_sum_multiIndexDegEq {n ℓ : ℕ} (c : (Fin n →₀ ℕ) → ℝ)
    (G : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    MvPolynomial.diffFunOp
        (∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
          c α • MvPolynomial.monomial α (1 : ℝ)) G x =
      ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
        c α * MvPolynomial.partialDerivFun α G x := by
  rw [MvPolynomial.diffFunOp_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [MvPolynomial.diffFunOp_smul, MvPolynomial.diffFunOp_monomial, one_smul, smul_eq_mul]

private lemma coeff_eq_zero_of_sum_multiIndexDegEq_eq_zero {n ℓ : ℕ}
    {c : (Fin n →₀ ℕ) → ℝ}
    (hzero : (∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
      c α • MvPolynomial.monomial α (1 : ℝ)) = 0)
    {α : Fin n →₀ ℕ} (hα : ∑ i, α i = ℓ) : c α = 0 := by
  classical
  have hc := congrArg (fun p : MvPolynomial (Fin n) ℝ ↦ p.coeff α) hzero
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hc
  simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul,
    Finsupp.coe_zero, Pi.zero_apply] at hc
  have hmem : α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ :=
    MvPolynomial.mem_multiIndexDegEqFinset.mpr hα
  rw [Finset.sum_eq_single α (fun β _ hβα ↦ by simp [hβα])
    (fun hnot ↦ (hnot hmem).elim)] at hc
  simpa using hc

/-- Generic linear independence of order-`ℓ` partial derivatives of `‖x‖ ^ (λ - n)` away from
the origin: if `0 < λ < n` and either `λ` is not a positive even integer or `ℓ < λ`, any linear
combination `∑_{|α|=ℓ} c_α ∂^α (‖x‖ ^ (λ - n))` vanishing on `{0}ᶜ` has `c_α = 0` for all
`|α| = ℓ`. -/
theorem linear_independence_generic {n ℓ : ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < n)
    (hnot : ¬ ∃ k : ℕ, 1 ≤ k ∧ lam = 2 * (k : ℝ) ∧ 2 * k ≤ ℓ)
    {c : (Fin n →₀ ℕ) → ℝ}
    (hzero : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
        c α * MvPolynomial.partialDerivFun α
          (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (lam - (n : ℝ))) x = 0) :
    ∀ α : Fin n →₀ ℕ, ∑ i, α i = ℓ → c α = 0 := by
  have hn_pos : 0 < n := Nat.cast_pos.mp (lt_trans hlam0 hlam)
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
      c α • MvPolynomial.monomial α (1 : ℝ)
  have hP_hom : P.IsHomogeneous ℓ := isHomogeneous_sum_multiIndexDegEq c
  have hdiff_zero : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      MvPolynomial.diffFunOp P
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (lam - Fintype.card (Fin n))) x = 0 := by
    intro x hx
    dsimp only [P]
    rw [diffFunOp_sum_multiIndexDegEq, Fintype.card_fin]
    exact hzero x hx
  have hP_zero : P = 0 := by
    by_cases heven : ∃ k : ℕ, 1 ≤ k ∧ lam = 2 * (k : ℝ)
    · obtain ⟨k, hk1, hlam_eq⟩ := heven
      have hlt : ℓ < 2 * k := by
        by_contra! hle
        exact hnot ⟨k, hk1, hlam_eq, hle⟩
      have hkn : (2 * k : ℝ) < Fintype.card (Fin n) := by
        rw [Fintype.card_fin, ← hlam_eq]
        exact hlam
      have hdiff_even : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          MvPolynomial.diffFunOp P
            (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ ((2 * k : ℝ) - Fintype.card (Fin n)))
            x = 0 := by
        intro x hx
        rw [← hlam_eq]
        exact hdiff_zero x hx
      exact MvPolynomial.hobson_eq_zero_of_lt_of_diffFunOp_norm_rpow_eq_zero
        hk1 hkn hlt hP_hom hdiff_even
    · have hlam_card : lam < Fintype.card (Fin n) := by
        rw [Fintype.card_fin]
        exact hlam
      have hnot_even : ∀ k : ℕ, 1 ≤ k → lam ≠ 2 * (k : ℝ) := fun k hk h_eq ↦
        heven ⟨k, hk, h_eq⟩
      exact MvPolynomial.hobson_eq_zero_of_diffFunOp_norm_rpow_eq_zero
        hP_hom hlam_card hnot_even hdiff_zero
  intro α hα
  exact coeff_eq_zero_of_sum_multiIndexDegEq_eq_zero hP_zero hα

/-- Even-exponent kernel factorization for order-`ℓ` partial derivatives of `‖x‖ ^ (2k - n)` away
from the origin: if `1 ≤ k`, `2k < n`, and `2k ≤ ℓ`, any linear combination
`∑_{|α|=ℓ} c_α ∂^α (‖x‖ ^ (2k - n))` vanishing on `{0}ᶜ` yields a homogeneous polynomial `W` of
degree `ℓ - 2k` with `∑_{|α|=ℓ} c_α X^α = W * |ξ|^{2k}`. -/
theorem linear_independence_even {n k ℓ : ℕ} (hk : 1 ≤ k) (hkn : (2 * k : ℝ) < n)
    (hℓ : 2 * k ≤ ℓ) {c : (Fin n →₀ ℕ) → ℝ}
    (hzero : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
        c α * MvPolynomial.partialDerivFun α
          (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ ((2 * k : ℝ) - (n : ℝ))) x = 0) :
    ∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k) ∧
      (∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
        c α • MvPolynomial.monomial α (1 : ℝ)) = W * MvPolynomial.normSq (Fin n) ℝ ^ k := by
  have hk0 : (0 : ℝ) < 2 * k := by positivity
  have hn_pos : 0 < n := Nat.cast_pos.mp (lt_trans hk0 hkn)
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
  let P : MvPolynomial (Fin n) ℝ :=
    ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
      c α • MvPolynomial.monomial α (1 : ℝ)
  have hP_hom : P.IsHomogeneous ℓ := isHomogeneous_sum_multiIndexDegEq c
  have hkn_card : (2 * k : ℝ) < Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    exact hkn
  have hdiff_zero : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      MvPolynomial.diffFunOp P
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ ((2 * k : ℝ) - Fintype.card (Fin n))) x = 0 := by
    intro x hx
    dsimp only [P]
    rw [diffFunOp_sum_multiIndexDegEq, Fintype.card_fin]
    exact hzero x hx
  exact MvPolynomial.hobson_exists_mul_normSq_pow_of_diffFunOp_norm_rpow_eq_zero
    hk hkn_card hℓ hP_hom hdiff_zero

/-- Linear independence and even-exponent factorization for order-`ℓ` partial derivatives of the
Riesz kernel `‖x‖ ^ (λ - n)` on `{0}ᶜ`: unless `λ = 2k` is a positive even integer with `2k ≤ ℓ`,
all coefficients `c_α` (`|α| = ℓ`) vanish; when `λ = 2k` (`1 ≤ k`) and `2k ≤ ℓ`, the polynomial
`∑_{|α|=ℓ} c_α X^α` factors as `W * |ξ|^{2k}` for a homogeneous polynomial `W` of degree
`ℓ - 2k`. -/
theorem linear_independence {n ℓ : ℕ} {lam : ℝ} (hlam0 : 0 < lam) (hlam : lam < n)
    {c : (Fin n →₀ ℕ) → ℝ}
    (hzero : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
        c α * MvPolynomial.partialDerivFun α
          (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (lam - (n : ℝ))) x = 0) :
    (¬ (∃ k : ℕ, 1 ≤ k ∧ lam = 2 * (k : ℝ) ∧ 2 * k ≤ ℓ) →
      ∀ α : Fin n →₀ ℕ, ∑ i, α i = ℓ → c α = 0) ∧
    (∀ k : ℕ, 1 ≤ k → lam = 2 * (k : ℝ) → 2 * k ≤ ℓ →
      ∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k) ∧
        (∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
          c α • MvPolynomial.monomial α (1 : ℝ)) = W * MvPolynomial.normSq (Fin n) ℝ ^ k) := by
  refine ⟨fun hnot ↦ linear_independence_generic hlam0 hlam hnot hzero, ?_⟩
  intro k hk hlam_eq hℓ
  have hkn : (2 * k : ℝ) < n := by simpa [hlam_eq] using hlam
  have hzero' : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
        c α * MvPolynomial.partialDerivFun α
          (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ ((2 * k : ℝ) - (n : ℝ))) x = 0 := by
    simpa [hlam_eq] using hzero
  exact linear_independence_even hk hkn hℓ hzero'

end LinearIndependence

/-! ### Section 2: Necessity of Moment Conditions (`Proposition necessity_mean_0`) -/

section NecessityMeanZero

private noncomputable def momentKernelSum {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) : E :=
  ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) j,
    ((MvPolynomial.multiFactorial α : ℝ)⁻¹ *
      MvPolynomial.partialDerivFun α
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x) •
      momentNeg f α

private lemma continuousOn_momentKernelSum {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) (j : ℕ) :
    ContinuousOn (momentKernelSum lam f j) {0}ᶜ := by
  classical
  have hterm : ∀ α : Fin n →₀ ℕ, ContinuousOn
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ *
          MvPolynomial.partialDerivFun α
            (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x) •
          momentNeg f α) {0}ᶜ := by
    intro α
    have hcd : ContDiffOn ℝ 0
        (MvPolynomial.partialDerivFun α
          (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ)))) {0}ᶜ :=
      (MvPolynomial.contDiffOn_norm_rpow_compl_zero (lam - (n : ℝ))).partialDerivFun
        isOpen_compl_singleton α le_top
    exact (continuousOn_const.mul hcd.continuousOn).smul continuousOn_const
  change ContinuousOn
    (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) j,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ *
          MvPolynomial.partialDerivFun α
            (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x) •
          momentNeg f α) {0}ᶜ
  induction MvPolynomial.multiIndexDegEqFinset (Fin n) j using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert α s hα ih =>
    simp_rw [Finset.sum_insert hα]
    exact (hterm α).add ih

private lemma aestronglyMeasurable_momentKernelSum {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) (j : ℕ)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) (hsub : s ⊆ {0}ᶜ) :
    AEStronglyMeasurable (momentKernelSum lam f j) (volume.restrict s) :=
  ((continuousOn_momentKernelSum lam f j).mono hsub).aestronglyMeasurable hs

private lemma momentKernelSum_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) (j : ℕ) :
    ∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      momentKernelSum lam f j (t • x) =
        t ^ (lam - (n : ℝ) - (j : ℝ)) • momentKernelSum lam f j x := by
  intro t ht x hx
  let G : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ‖z‖ ^ (lam - (n : ℝ))
  have hG_cd : ContDiffOn ℝ (j : ℕ∞ω) G {0}ᶜ :=
    (MvPolynomial.contDiffOn_norm_rpow_compl_zero (lam - (n : ℝ))).of_le le_top
  have hG_hom : ∀ s : ℝ, 0 < s → ∀ y ≠ 0, G (s • y) = s ^ (lam - (n : ℝ)) * G y := by
    intro s hs y _
    simp only [G, norm_smul, Real.norm_of_nonneg hs.le, Real.mul_rpow hs.le (norm_nonneg y)]
  rw [momentKernelSum, momentKernelSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hα_sum : ∑ i, α i = j := MvPolynomial.mem_multiIndexDegEqFinset.mp hα
  have hα_cast : (∑ i, (α i : ℝ)) = (j : ℝ) := by exact_mod_cast hα_sum
  have hderiv := partialDerivFun_smul_of_homogeneous hG_cd hG_hom hα_sum.le ht hx
  rw [hα_cast] at hderiv
  change ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G (t • x)) •
      momentNeg f α =
    t ^ (lam - (n : ℝ) - (j : ℝ)) •
      (((MvPolynomial.multiFactorial α : ℝ)⁻¹ * MvPolynomial.partialDerivFun α G x) •
        momentNeg f α)
  rw [hderiv, smul_smul]
  congr 1
  ring

private lemma powerWeightedLpNorm_annulus_one_lt_top {n : ℕ} {q : ℝ} (hq : 0 < q)
    (b d : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin n) → E} (hg : ContinuousOn g {0}ᶜ)
    (hhom : ∀ t : ℝ, 0 < t → ∀ x ≠ 0, g (t • x) = t ^ d • g x) :
    powerWeightedLpNorm q b g (Metric.ball 0 2 \ Metric.ball 0 1) < ⊤ := by
  by_cases hne : ∃ x ≠ 0, g x ≠ 0
  · exact (powerWeightedLpNorm_annulus_one_pos_and_lt_top hq b d hg hhom hne).2
  · push Not at hne
    have hzero : powerWeightedLpNorm q b g (Metric.ball 0 2 \ Metric.ball 0 1) = 0 := by
      refine powerWeightedLpNorm_eq_zero_of_ae_zero hq b ?_
      refine ae_restrict_of_forall_mem (measurableSet_ball.diff measurableSet_ball) fun x hx ↦ ?_
      have hx0 : x ≠ 0 := by
        intro h0
        apply hx.2
        simp [h0]
      exact hne x hx0
    simp [hzero]

private lemma clm_apply_momentKernelSum {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (L : E →L[ℝ] ℝ) (lam : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f) (j : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    L (momentKernelSum lam f j x) =
      MvPolynomial.diffFunOp (momentPoly (fun y ↦ L (f y)) j)
        (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x := by
  rw [momentPoly_def, diffFunOp_sum_multiIndexDegEq, momentKernelSum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [L.map_smul, smul_eq_mul, ContinuousLinearMap.map_momentNeg L hf α]
  ring

private lemma sum_multiIndexDegLE_eq_sum_momentKernelSum {n m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (lam : ℝ) (f : EuclideanSpace ℝ (Fin n) → E) :
    (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) m,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ *
          MvPolynomial.partialDerivFun α
            (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x) •
          (∫ y, (∏ i, (-y i) ^ α i) • f y)) =
      fun x ↦ ∑ j ∈ Finset.range (m + 1), momentKernelSum lam f j x := by
  classical
  ext x
  rw [MvPolynomial.multiIndexDegLEFinset_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [← momentNeg_def]
    rfl
  · intro i _ j _ hij
    exact MvPolynomial.disjoint_multiIndexDegEqFinset hij

private lemma ceil_sub_one_lt {a : ℝ} (ha : 0 < a) : ((Nat.ceil a - 1 : ℕ) : ℝ) < a := by
  have h1 : 1 ≤ Nat.ceil a := Nat.one_le_ceil_iff.mpr ha
  have hsub : ((Nat.ceil a - 1 : ℕ) : ℝ) + 1 = (Nat.ceil a : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel h1
  have hlt := Nat.ceil_lt_add_one ha.le
  linarith

private lemma momentKernelSum_annulus_real_le {n : ℕ} {lam a q b C C₀ R : ℝ}
    (hq1 : 1 ≤ q) (hscaling : (n + b) / q = n - lam + a) (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (hSW_bd : powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖))
    (hLq_bd : ∀ {C : ℝ}, 0 ≤ C → ∀ {f : EuclideanSpace ℝ (Fin n) → E}, IsSmoothCompactSupp f →
      powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
        ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖) →
      ∀ {R : ℝ}, 0 < R → (∀ y ∈ tsupport f, 2 * ‖y‖ < R) →
        powerWeightedLpNorm q b
          (fun x ↦ ∑ α ∈ MvPolynomial.multiIndexDegLEFinset (Fin n) (Nat.ceil a - 1),
            ((MvPolynomial.multiFactorial α : ℝ)⁻¹ *
              MvPolynomial.partialDerivFun α
                (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x) •
              (∫ y, (∏ i, (-y i) ^ α i) • f y))
          (Metric.ball 0 (2 * R) \ Metric.ball 0 R) ≤
          ENNReal.ofReal ((C + C₀) * ∫ y, ‖y‖ ^ a * ‖f y‖))
    {k : ℕ} (hk : k ≤ Nat.ceil a - 1)
    (hprev : ∀ j < k, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → momentKernelSum lam f j x = 0)
    (hR_pos : 0 < R) (hR_supp : ∀ y ∈ tsupport f, 2 * ‖y‖ < R) :
    (powerWeightedLpNorm q b (momentKernelSum lam f k)
        (Metric.ball 0 2 \ Metric.ball 0 1)).toReal ≤
      ((C + C₀) * ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ a * ‖f y‖) * R ^ ((k : ℝ) - a) +
        ∑ j ∈ Finset.Ico (k + 1) (Nat.ceil a - 1 + 1),
          (powerWeightedLpNorm q b (momentKernelSum lam f j)
            (Metric.ball 0 2 \ Metric.ball 0 1)).toReal * R ^ ((k : ℝ) - (j : ℝ)) := by
  let m : ℕ := Nat.ceil a - 1
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 2 \ Metric.ball 0 1
  let A_R : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 (2 * R) \ Metric.ball 0 R
  have hA_R_meas : MeasurableSet A_R := measurableSet_ball.diff measurableSet_ball
  have hA_R_sub : A_R ⊆ {0}ᶜ := by
    intro x hx h0
    have hxR : R ≤ ‖x‖ := by
      simpa [A_R, Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt] using hx.2
    rw [h0, norm_zero] at hxR
    linarith
  let M₀ : ℝ := (C + C₀) * ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ a * ‖f y‖
  have hIf_nonneg : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ a * ‖f y‖ :=
    integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg y) a) (norm_nonneg (f y))
  have hM₀_nonneg : 0 ≤ M₀ := mul_nonneg (add_nonneg hC hC₀) hIf_nonneg
  let C_hi : ℕ → ℝ := fun j ↦ (powerWeightedLpNorm q b (momentKernelSum lam f j) S₁).toReal
  have hC_hi_nonneg : ∀ j, 0 ≤ C_hi j := fun j ↦ ENNReal.toReal_nonneg
  have hC_hi_eq : ∀ j, ENNReal.ofReal (C_hi j) =
      powerWeightedLpNorm q b (momentKernelSum lam f j) S₁ := fun j ↦
    ENNReal.ofReal_toReal (powerWeightedLpNorm_annulus_one_lt_top hq0 b (lam - (n : ℝ) - (j : ℝ))
      (continuousOn_momentKernelSum lam f j) (momentKernelSum_smul lam f j)).ne
  let S_full : EuclideanSpace ℝ (Fin n) → E :=
    fun x ↦ ∑ j ∈ Finset.range (m + 1), momentKernelSum lam f j x
  let S_hi : EuclideanSpace ℝ (Fin n) → E :=
    fun x ↦ ∑ j ∈ Finset.Ico (k + 1) (m + 1), momentKernelSum lam f j x
  have hfull_bd : powerWeightedLpNorm q b S_full A_R ≤ ENNReal.ofReal M₀ := by
    have heq := sum_multiIndexDegLE_eq_sum_momentKernelSum (m := m) lam f
    dsimp only [S_full]
    rw [← heq]
    exact hLq_bd hC hf hSW_bd hR_pos hR_supp
  have hsplit_AR : ∀ x ∈ A_R, momentKernelSum lam f k x = S_full x - S_hi x := by
    intro x hx
    have hlow_zero : ∑ j ∈ Finset.range k, momentKernelSum lam f j x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hprev j (Finset.mem_range.mp hj) x (hA_R_sub hx)
    have hsplit_sum : S_full x =
        ∑ j ∈ Finset.range k, momentKernelSum lam f j x +
          (momentKernelSum lam f k x + S_hi x) := by
      dsimp only [S_full, S_hi]
      rw [← Finset.sum_range_add_sum_Ico _ (Nat.le_succ_of_le hk),
        Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_le_succ hk)]
    rw [hsplit_sum, hlow_zero, zero_add, add_sub_cancel_right]
  have hm_full : AEStronglyMeasurable S_full (volume.restrict A_R) :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      aestronglyMeasurable_momentKernelSum lam f j hA_R_meas hA_R_sub
  have hm_hi : AEStronglyMeasurable S_hi (volume.restrict A_R) :=
    Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
      aestronglyMeasurable_momentKernelSum lam f j hA_R_meas hA_R_sub
  have hnorm_le_AR : powerWeightedLpNorm q b (momentKernelSum lam f k) A_R ≤
      ENNReal.ofReal M₀ +
        ∑ j ∈ Finset.Ico (k + 1) (m + 1),
          powerWeightedLpNorm q b (momentKernelSum lam f j) A_R := by
    have hcongr : powerWeightedLpNorm q b (momentKernelSum lam f k) A_R =
        powerWeightedLpNorm q b (S_full - S_hi) A_R := by
      refine powerWeightedLpNorm_congr_ae q b ?_
      refine ae_restrict_of_forall_mem hA_R_meas fun x hx ↦ ?_
      rw [Pi.sub_apply, hsplit_AR x hx]
    have hsub := hcongr ▸ powerWeightedLpNorm_sub_le (E := E) hq1 b hm_full hm_hi
    have hhi_le : powerWeightedLpNorm q b S_hi A_R ≤
        ∑ j ∈ Finset.Ico (k + 1) (m + 1),
          powerWeightedLpNorm q b (momentKernelSum lam f j) A_R :=
      powerWeightedLpNorm_finset_sum_le (E := E) _ hq1 b fun j _ ↦
        aestronglyMeasurable_momentKernelSum lam f j hA_R_meas hA_R_sub
    exact hsub.trans (add_le_add hfull_bd hhi_le)
  have hscale_exp : ∀ j : ℕ, (n + b) / q + (lam - (n : ℝ) - (j : ℝ)) = a - (j : ℝ) := by
    intro j
    rw [hscaling]
    ring
  have hscale_norm : ∀ j : ℕ,
      powerWeightedLpNorm q b (momentKernelSum lam f j) A_R =
        ENNReal.ofReal (R ^ (a - (j : ℝ))) *
          powerWeightedLpNorm q b (momentKernelSum lam f j) S₁ := fun j ↦ by
    simpa [A_R, S₁, hscale_exp j] using
      powerWeightedLpNorm_annulus_of_homogeneous hq0 b (lam - (n : ℝ) - (j : ℝ))
        (momentKernelSum_smul lam f j) hR_pos
  rw [hscale_norm k, ← hC_hi_eq k] at hnorm_le_AR
  have hhi_rewrite : (∑ j ∈ Finset.Ico (k + 1) (m + 1),
      powerWeightedLpNorm q b (momentKernelSum lam f j) A_R) =
      ∑ j ∈ Finset.Ico (k + 1) (m + 1),
        ENNReal.ofReal (C_hi j * R ^ (a - (j : ℝ))) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hscale_norm j, ← hC_hi_eq j, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _),
      mul_comm]
  rw [hhi_rewrite] at hnorm_le_AR
  have hmul_inv := mul_le_mul_of_nonneg_left hnorm_le_AR
    (zero_le (a := ENNReal.ofReal (R ^ ((k : ℝ) - a))))
  have hlhs_simp : ENNReal.ofReal (R ^ ((k : ℝ) - a)) *
      (ENNReal.ofReal (R ^ (a - (k : ℝ))) * ENNReal.ofReal (C_hi k)) = ENNReal.ofReal (C_hi k) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _),
      ← Real.rpow_add hR_pos, show ((k : ℝ) - a) + (a - (k : ℝ)) = 0 by ring,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hrhs_simp : ENNReal.ofReal (R ^ ((k : ℝ) - a)) *
      (ENNReal.ofReal M₀ + ∑ j ∈ Finset.Ico (k + 1) (m + 1),
        ENNReal.ofReal (C_hi j * R ^ (a - (j : ℝ)))) =
      ENNReal.ofReal (M₀ * R ^ ((k : ℝ) - a) +
        ∑ j ∈ Finset.Ico (k + 1) (m + 1), C_hi j * R ^ ((k : ℝ) - (j : ℝ))) := by
    rw [mul_add, Finset.mul_sum, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _), mul_comm _ M₀]
    have hsum_terms : (∑ j ∈ Finset.Ico (k + 1) (m + 1),
        ENNReal.ofReal (R ^ ((k : ℝ) - a)) * ENNReal.ofReal (C_hi j * R ^ (a - (j : ℝ)))) =
        ENNReal.ofReal (∑ j ∈ Finset.Ico (k + 1) (m + 1),
          C_hi j * R ^ ((k : ℝ) - (j : ℝ))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
        mul_nonneg (hC_hi_nonneg j) (Real.rpow_nonneg hR_pos.le _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le _)]
      congr 1
      rw [mul_left_comm, ← Real.rpow_add hR_pos]
      congr 2
      ring
    rw [hsum_terms, ENNReal.ofReal_add (mul_nonneg hM₀_nonneg (Real.rpow_nonneg hR_pos.le _))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC_hi_nonneg j) (Real.rpow_nonneg hR_pos.le _))]
  rw [hlhs_simp, hrhs_simp] at hmul_inv
  refine (ENNReal.ofReal_le_ofReal_iff ?_).mp hmul_inv
  exact add_nonneg (mul_nonneg hM₀_nonneg (Real.rpow_nonneg hR_pos.le _))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC_hi_nonneg j) (Real.rpow_nonneg hR_pos.le _))

private lemma real_rpow_decay_lt {M₀ δ ε a R : ℝ} {k m : ℕ} {C : ℕ → ℝ}
    (hM₀ : 0 ≤ M₀) (hδ : 0 < δ) (hε : 0 < ε) (hC : ∀ j, 0 ≤ C j)
    (hε_le_a : ε ≤ a - (k : ℝ)) (hε_le_one : ε ≤ 1) (hR_one : 1 ≤ R)
    (hR_large : (2 * ((M₀ + ∑ j ∈ Finset.Ico (k + 1) (m + 1), C j) + 1) / δ) ^ ε⁻¹ ≤ R) :
    M₀ * R ^ ((k : ℝ) - a) +
      ∑ j ∈ Finset.Ico (k + 1) (m + 1), C j * R ^ ((k : ℝ) - (j : ℝ)) < δ := by
  let K : ℝ := M₀ + ∑ j ∈ Finset.Ico (k + 1) (m + 1), C j
  have hK : 0 ≤ K := add_nonneg hM₀ (Finset.sum_nonneg fun j _ ↦ hC j)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_one
  have hpow_k : R ^ ((k : ℝ) - a) ≤ R ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le hR_one (by linarith)
  have hpow_j : ∀ j ∈ Finset.Ico (k + 1) (m + 1), R ^ ((k : ℝ) - (j : ℝ)) ≤ R ^ (-ε) := by
    intro j hj
    have hkj : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have hneg : (k : ℝ) - (j : ℝ) ≤ -1 := by push_cast at hkj; linarith
    exact Real.rpow_le_rpow_of_exponent_le hR_one (hneg.trans (neg_le_neg hε_le_one))
  have hR_eps : R ^ (-ε) ≤ δ / (2 * (K + 1)) := by
    have hpow_le : ((2 * (K + 1) / δ) ^ ε⁻¹) ^ ε ≤ R ^ ε :=
      Real.rpow_le_rpow (by positivity) hR_large hε.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hε.ne', Real.rpow_one] at hpow_le
    rw [Real.rpow_neg hR_pos.le]
    calc (R ^ ε)⁻¹ ≤ (2 * (K + 1) / δ)⁻¹ := inv_anti₀ (by positivity) hpow_le
      _ = δ / (2 * (K + 1)) := by rw [inv_div]
  have hK_lt : K / (2 * (K + 1)) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  calc M₀ * R ^ ((k : ℝ) - a) +
        ∑ j ∈ Finset.Ico (k + 1) (m + 1), C j * R ^ ((k : ℝ) - (j : ℝ))
      ≤ M₀ * R ^ (-ε) + ∑ j ∈ Finset.Ico (k + 1) (m + 1), C j * R ^ (-ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hpow_k hM₀)
          (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hpow_j j hj) (hC j))
    _ = K * R ^ (-ε) := by rw [← Finset.sum_mul, ← add_mul]
    _ ≤ K * (δ / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hR_eps hK
    _ = (K / (2 * (K + 1))) * δ := by ring
    _ < 1 * δ := mul_lt_mul_of_pos_right hK_lt hδ
    _ = δ := one_mul δ

private lemma momentKernelSum_eq_zero_of_lt_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {lam a q b : ℝ} (hlam0 : 0 < lam) (hlam : lam < n) (ha : 0 < a) (hq1 : 1 ≤ q)
    (hscaling : (n + b) / q = n - lam + a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (hSW : ∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖))
    {k : ℕ} (hk : k ≤ Nat.ceil a - 1)
    (hprev : ∀ j < k, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → momentKernelSum lam f j x = 0) :
    ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → momentKernelSum lam f k x = 0 := by
  let m : ℕ := Nat.ceil a - 1
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  let S₁ : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 2 \ Metric.ball 0 1
  have hS₁_lt : powerWeightedLpNorm q b (momentKernelSum lam f k) S₁ < ⊤ :=
    powerWeightedLpNorm_annulus_one_lt_top hq0 b (lam - (n : ℝ) - (k : ℝ))
      (continuousOn_momentKernelSum lam f k) (momentKernelSum_smul lam f k)
  by_contra hne_exists
  push Not at hne_exists
  have hS₁_pos : 0 < powerWeightedLpNorm q b (momentKernelSum lam f k) S₁ :=
    (powerWeightedLpNorm_annulus_one_pos_and_lt_top hq0 b (lam - (n : ℝ) - (k : ℝ))
      (continuousOn_momentKernelSum lam f k) (momentKernelSum_smul lam f k) hne_exists).1
  let δ : ℝ := (powerWeightedLpNorm q b (momentKernelSum lam f k) S₁).toReal
  have hδ_pos : 0 < δ := ENNReal.toReal_pos hS₁_pos.ne' hS₁_lt.ne
  obtain ⟨C, hC, hSW_bd⟩ := hSW
  obtain ⟨C₀, hC₀, hLq_bd⟩ := asymptotic_Lq_bound (E := E) hn hlam0 hlam ha hq1 hscaling
  let M₀ : ℝ := (C + C₀) * ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ a * ‖f y‖
  have hIf_nonneg : 0 ≤ ∫ y : EuclideanSpace ℝ (Fin n), ‖y‖ ^ a * ‖f y‖ :=
    integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg y) a) (norm_nonneg (f y))
  have hM₀_nonneg : 0 ≤ M₀ := mul_nonneg (add_nonneg hC hC₀) hIf_nonneg
  let C_hi : ℕ → ℝ := fun j ↦ (powerWeightedLpNorm q b (momentKernelSum lam f j) S₁).toReal
  have hka : (k : ℝ) < a := lt_of_le_of_lt (by exact_mod_cast hk) (ceil_sub_one_lt ha)
  let ε : ℝ := min (a - (k : ℝ)) 1
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hka) zero_lt_one
  obtain ⟨r, _, hr_sub⟩ := hf.exists_tsupport_subset_ball
  let R : ℝ := max (max (2 * r) 1 + 1)
    ((2 * ((M₀ + ∑ j ∈ Finset.Ico (k + 1) (m + 1), C_hi j) + 1) / δ) ^ ε⁻¹)
  have hR_ge_one : 1 ≤ R :=
    (by linarith [le_max_right (2 * r) 1] : (1 : ℝ) ≤ max (2 * r) 1 + 1).trans (le_max_left _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge_one
  have hR_supp : ∀ y ∈ tsupport f, 2 * ‖y‖ < R := fun y hy ↦ by
    have hyr : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hr_sub hy
    have h2r : 2 * r < R :=
      lt_of_lt_of_le (by linarith [le_max_left (2 * r) 1]) (le_max_left _ _)
    linarith
  have hreal_bd := momentKernelSum_annulus_real_le hq1 hscaling hC hC₀ hf hSW_bd
    hLq_bd hk hprev hR_pos hR_supp
  have hlt_δ := real_rpow_decay_lt hM₀_nonneg hδ_pos hε_pos (fun _ ↦ ENNReal.toReal_nonneg)
    (min_le_left _ _) (min_le_right _ _) hR_ge_one (le_max_right _ _)
  linarith

private lemma forall_le_ceil_sub_one_momentKernelSum_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {lam a q b : ℝ} (hlam0 : 0 < lam) (hlam : lam < n) (ha : 0 < a) (hq1 : 1 ≤ q)
    (hscaling : (n + b) / q = n - lam + a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (hSW : ∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖)) :
    ∀ k ≤ Nat.ceil a - 1, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      momentKernelSum lam f k x = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    exact momentKernelSum_eq_zero_of_lt_eq_zero hn hlam0 hlam ha hq1 hscaling hf hSW hk
      (fun j hj ↦ ih j hj (le_trans hj.le hk))

/-- Generic necessity (non-exceptional case): if `n ≥ 2`, `0 < λ < n`, `a > 0`, `1 ≤ q`,
`(n + b) / q = n - λ + a`, and `f ∈ C^∞_c(ℝ^n, E)` satisfies the weighted `L^q(|x|^b)`
Stein--Weiss inequality against `L^1(|x|^a)`, then unless `λ = 2k₀` is a positive even integer
with `2k₀ ≤ ⌈a⌉ - 1`, all moments of `f` up to order `⌈a⌉ - 1` vanish. -/
theorem necessity_mean_0_generic {n : ℕ} (hn : 2 ≤ n) {lam a q b : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < n) (ha : 0 < a) (hq1 : 1 ≤ q) (hscaling : (n + b) / q = n - lam + a)
    (hnot : ¬ (∃ k₀ : ℕ, 1 ≤ k₀ ∧ lam = 2 * (k₀ : ℝ) ∧ 2 * k₀ ≤ Nat.ceil a - 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (hSW : ∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖)) :
    VanishingMomentCond (Nat.ceil a - 1) f := by
  have hker_zero :=
    forall_le_ceil_sub_one_momentKernelSum_eq_zero hn hlam0 hlam ha hq1 hscaling hf hSW
  rw [vanishingMomentCond_iff_momentNeg]
  intro γ hγ
  rw [SeparatingDual.eq_zero_iff_forall_dual_eq_zero (R := ℝ)]
  intro L
  rw [ContinuousLinearMap.map_momentNeg L hf γ]
  let ℓ : ℕ := ∑ i, γ i
  have hnot_ℓ : ¬ (∃ k₀ : ℕ, 1 ≤ k₀ ∧ lam = 2 * (k₀ : ℝ) ∧ 2 * k₀ ≤ ℓ) := by
    rintro ⟨k₀, hk₀, hlam_eq, hle⟩
    exact hnot ⟨k₀, hk₀, hlam_eq, hle.trans hγ⟩
  have hsum_zero : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
        ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * momentNeg (fun y ↦ L (f y)) α) *
          MvPolynomial.partialDerivFun α
            (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x = 0 := by
    intro x hx
    have hLx := congrArg L (hker_zero ℓ hγ x hx)
    rw [L.map_zero, clm_apply_momentKernelSum L lam hf ℓ x, momentPoly_def,
      diffFunOp_sum_multiIndexDegEq] at hLx
    exact hLx
  have hcoeff := linear_independence_generic hlam0 hlam hnot_ℓ hsum_zero γ rfl
  exact (mul_eq_zero.mp hcoeff).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero γ)))

/-- Even-exponent necessity (exceptional case): if `n ≥ 2`, `λ = 2k₀ < n` (`1 ≤ k₀`), `a > 0`,
`1 ≤ q`, `(n + b) / q = n - λ + a`, and `f ∈ C^∞_c(ℝ^n, E)` satisfies the weighted `L^q(|x|^b)`
Stein--Weiss inequality against `L^1(|x|^a)`, then `f` satisfies
`PolyharmonicMomentCond k₀ (⌈a⌉ - 1) f` and for every `L : E →L[ℝ] ℝ` and `ℓ ≤ ⌈a⌉ - 1`,
`momentPoly (L ∘ f) ℓ` vanishes for `ℓ < 2k₀` and factors through `|ξ|^{2k₀}` for `2k₀ ≤ ℓ`. -/
theorem necessity_mean_0_even {n k₀ : ℕ} (hn : 2 ≤ n) (hk₀ : 1 ≤ k₀) {lam a q b : ℝ}
    (hlam_eq : lam = 2 * (k₀ : ℝ)) (hlam : lam < n) (ha : 0 < a) (hq1 : 1 ≤ q)
    (hscaling : (n + b) / q = n - lam + a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (hSW : ∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖)) :
    PolyharmonicMomentCond k₀ (Nat.ceil a - 1) f ∧
      ∀ L : E →L[ℝ] ℝ, ∀ ℓ ≤ Nat.ceil a - 1,
        (ℓ < 2 * k₀ → momentPoly (fun x ↦ L (f x)) ℓ = 0) ∧
        (2 * k₀ ≤ ℓ → ∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k₀) ∧
          momentPoly (fun x ↦ L (f x)) ℓ = W * MvPolynomial.normSq (Fin n) ℝ ^ k₀) := by
  have hlam0 : 0 < lam := by
    rw [hlam_eq]
    positivity
  have hker_zero :=
    forall_le_ceil_sub_one_momentKernelSum_eq_zero hn hlam0 hlam ha hq1 hscaling hf hSW
  have hdual : ∀ L : E →L[ℝ] ℝ, ∀ ℓ ≤ Nat.ceil a - 1,
      (ℓ < 2 * k₀ → momentPoly (fun x ↦ L (f x)) ℓ = 0) ∧
      (2 * k₀ ≤ ℓ → ∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k₀) ∧
        momentPoly (fun x ↦ L (f x)) ℓ = W * MvPolynomial.normSq (Fin n) ℝ ^ k₀) := by
    intro L ℓ hℓ
    have hsum_zero : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
        ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
          ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * momentNeg (fun y ↦ L (f y)) α) *
            MvPolynomial.partialDerivFun α
              (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ (lam - (n : ℝ))) x = 0 := by
      intro x hx
      have hLx := congrArg L (hker_zero ℓ hℓ x hx)
      rw [L.map_zero, clm_apply_momentKernelSum L lam hf ℓ x, momentPoly_def,
        diffFunOp_sum_multiIndexDegEq] at hLx
      exact hLx
    refine ⟨fun hlt ↦ ?_, fun hge ↦ ?_⟩
    · have hnot_ℓ : ¬ (∃ j : ℕ, 1 ≤ j ∧ lam = 2 * (j : ℝ) ∧ 2 * j ≤ ℓ) := by
        rintro ⟨j, _, hj_eq, hle⟩
        have hjk : j = k₀ := by
          have heq_real : (2 : ℝ) * (j : ℝ) = (2 : ℝ) * (k₀ : ℝ) := hj_eq.symm.trans hlam_eq
          exact Nat.cast_injective (mul_left_cancel₀ (by norm_num) heq_real)
        omega
      rw [momentPoly_eq_zero_iff]
      intro γ hγ
      have hcoeff := linear_independence_generic hlam0 hlam hnot_ℓ hsum_zero γ hγ
      exact (mul_eq_zero.mp hcoeff).resolve_left
        (inv_ne_zero (Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero γ)))
    · have hkn : (2 * k₀ : ℝ) < n := by simpa [hlam_eq] using hlam
      have hsum_even : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
          ∑ α ∈ MvPolynomial.multiIndexDegEqFinset (Fin n) ℓ,
            ((MvPolynomial.multiFactorial α : ℝ)⁻¹ * momentNeg (fun y ↦ L (f y)) α) *
              MvPolynomial.partialDerivFun α
                (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ ((2 * k₀ : ℝ) - (n : ℝ))) x = 0 := by
        simpa [hlam_eq] using hsum_zero
      simpa [← momentPoly_def] using linear_independence_even hk₀ hkn hge hsum_even
  exact ⟨(polyharmonicMomentCond_iff_momentPoly hf).mpr hdual, hdual⟩

/-- Combined necessity theorem (for all `1 ≤ q` without requiring `q ≤ n / (n - λ)`): if
`n ≥ 2`, `0 < λ < n`, `a > 0`, `1 ≤ q`, `(n + b) / q = n - λ + a`, and `f ∈ C^∞_c(ℝ^n, E)`
satisfies the power-weighted `L^q(|x|^b)` Stein--Weiss bound against `L^1(|x|^a)`, then:
- unless `λ = 2k₀` (`1 ≤ k₀`) and `2k₀ ≤ ⌈a⌉ - 1`, `VanishingMomentCond (⌈a⌉ - 1) f` holds;
- in the exceptional case `λ = 2k₀` (`1 ≤ k₀`, `2k₀ ≤ ⌈a⌉ - 1`),
  `PolyharmonicMomentCond k₀ (⌈a⌉ - 1) f` holds and for every `L : E →L[ℝ] ℝ` and
  `ℓ ≤ ⌈a⌉ - 1`, `momentPoly (L ∘ f) ℓ` vanishes for `ℓ < 2k₀` and factors through `|ξ|^{2k₀}`
  for `2k₀ ≤ ℓ`. -/
theorem necessity_mean_0 {n : ℕ} (hn : 2 ≤ n) {lam a q b : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < n) (ha : 0 < a) (hq1 : 1 ≤ q) (hscaling : (n + b) / q = n - lam + a)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : EuclideanSpace ℝ (Fin n) → E} (hf : IsSmoothCompactSupp f)
    (hSW : ∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖)) :
    (¬ (∃ k₀ : ℕ, 1 ≤ k₀ ∧ lam = 2 * (k₀ : ℝ) ∧ 2 * k₀ ≤ Nat.ceil a - 1) →
      VanishingMomentCond (Nat.ceil a - 1) f) ∧
    (∀ k₀ : ℕ, 1 ≤ k₀ → lam = 2 * (k₀ : ℝ) → 2 * k₀ ≤ Nat.ceil a - 1 →
      PolyharmonicMomentCond k₀ (Nat.ceil a - 1) f ∧
        ∀ L : E →L[ℝ] ℝ, ∀ ℓ ≤ Nat.ceil a - 1,
          (ℓ < 2 * k₀ → momentPoly (fun x ↦ L (f x)) ℓ = 0) ∧
          (2 * k₀ ≤ ℓ → ∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k₀) ∧
            momentPoly (fun x ↦ L (f x)) ℓ = W * MvPolynomial.normSq (Fin n) ℝ ^ k₀)) :=
  ⟨fun hnot ↦ necessity_mean_0_generic hn hlam0 hlam ha hq1 hscaling hnot hf hSW,
   fun _ hk₀ hlam_eq _ ↦ necessity_mean_0_even hn hk₀ hlam_eq hlam ha hq1 hscaling hf hSW⟩

/-- Scalar specialization of `necessity_mean_0` for `f : EuclideanSpace ℝ (Fin n) → ℝ`
(generalized to all `1 ≤ q` without requiring `q ≤ n / (n - λ)`). -/
theorem necessity_mean_0_scalar {n : ℕ} (hn : 2 ≤ n) {lam a q b : ℝ} (hlam0 : 0 < lam)
    (hlam : lam < n) (ha : 0 < a) (hq1 : 1 ≤ q) (hscaling : (n + b) / q = n - lam + a)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsSmoothCompactSupp f)
    (hSW : ∃ C ≥ 0, powerWeightedLpNorm q b (rieszPotentialReal n lam f) Set.univ ≤
      ENNReal.ofReal C * ENNReal.ofReal (∫ y, ‖y‖ ^ a * ‖f y‖)) :
    (¬ (∃ k₀ : ℕ, 1 ≤ k₀ ∧ lam = 2 * (k₀ : ℝ) ∧ 2 * k₀ ≤ Nat.ceil a - 1) →
      VanishingMomentCond (Nat.ceil a - 1) f) ∧
    (∀ k₀ : ℕ, 1 ≤ k₀ → lam = 2 * (k₀ : ℝ) → 2 * k₀ ≤ Nat.ceil a - 1 →
      PolyharmonicMomentCond k₀ (Nat.ceil a - 1) f ∧
        (∀ γ : Fin n →₀ ℕ, ∑ i, γ i < 2 * k₀ → ∑ i, γ i ≤ Nat.ceil a - 1 →
          momentPos f γ = 0) ∧
        (∀ ℓ : ℕ, 2 * k₀ ≤ ℓ → ℓ ≤ Nat.ceil a - 1 →
          ∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k₀) ∧
            momentPoly f ℓ = W * MvPolynomial.normSq (Fin n) ℝ ^ k₀) ∧
        (∀ ℓ ≤ Nat.ceil a - 1,
          ∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k₀) ∧
            momentPoly f ℓ = W * MvPolynomial.normSq (Fin n) ℝ ^ k₀)) := by
  have hmain := necessity_mean_0 hn hlam0 hlam ha hq1 hscaling hf hSW
  refine ⟨hmain.1, fun k₀ hk₀ hlam_eq hm ↦ ?_⟩
  obtain ⟨hpoly, hdual⟩ := hmain.2 k₀ hk₀ hlam_eq hm
  have hlow : ∀ γ : Fin n →₀ ℕ, ∑ i, γ i < 2 * k₀ → ∑ i, γ i ≤ Nat.ceil a - 1 →
      momentPos f γ = 0 := fun γ hlt hle ↦
    (momentNeg_eq_zero_iff_momentPos_eq_zero f γ).mp
      (polyharmonicMomentCond_lt_momentNeg_eq_zero hpoly hle hlt)
  have hhigh : ∀ ℓ : ℕ, 2 * k₀ ≤ ℓ → ℓ ≤ Nat.ceil a - 1 →
      ∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k₀) ∧
        momentPoly f ℓ = W * MvPolynomial.normSq (Fin n) ℝ ^ k₀ := fun ℓ hge hle ↦ by
    simpa using (hdual (ContinuousLinearMap.id ℝ ℝ) ℓ hle).2 hge
  have hlit : ∀ ℓ ≤ Nat.ceil a - 1,
      ∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous (ℓ - 2 * k₀) ∧
        momentPoly f ℓ = W * MvPolynomial.normSq (Fin n) ℝ ^ k₀ := by
    intro ℓ hle
    rcases lt_or_ge ℓ (2 * k₀) with hlt | hge
    · refine ⟨0, MvPolynomial.isHomogeneous_zero (Fin n) ℝ (ℓ - 2 * k₀), ?_⟩
      have h0 : momentPoly f ℓ = 0 := by
        simpa using (hdual (ContinuousLinearMap.id ℝ ℝ) ℓ hle).1 hlt
      rw [h0, zero_mul]
    · exact hhigh ℓ hge hle
  exact ⟨hpoly, hlow, hhigh, hlit⟩

end NecessityMeanZero

end Papers.arxiv_2610_11048
