module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fu-Hsuan Ho, "The Ding--Song--Sun
   inequality via a maximum principle", arXiv:2609.10528, https://arxiv.org/abs/2609.10528.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Papers.arxiv_2609_10528.InterpolationPDE
public import Papers.arxiv_2609_10528.TruncationFKG

/-!
# Parabolic Deficit Flow, Strict Barrier, and Positivity Preservation (Lemma 3.1)

This module completes the formalization of Section 3.2 (*Interpolation and positivity
preservation*, lines 331--429) of Fu-Hsuan Ho, *The Ding--Song--Sun inequality via a
maximum principle* (`arXiv:2609.10528`), re-exporting `InterpolationPDE`:

1. **Parabolic deficit flow equation (`\label{eq:deficit-flow}`, lines 356--377)**:
   - `hasDerivAt_magnetizationDeficit_q`, `hasDerivAt_magnetizationDeficit_r`,
     `hasDerivAt_deriv_magnetizationDeficit_q`, `hasDerivAt_magnetizationDeficit_t`, and
     `deriv_magnetizationDeficit_t` (`\label{eq:deficit-flow}`).
2. **Parabolic barrier function and strict differential inequality (`\label{eq:strict-barrier}`,
   lines 393--414)**:
   - `barrierRho q r = 1 + q^2 + r^2`, `barrierRate M S = 2 + 2 M S + M^2 S^2`, and
     `deficitBarrier K w ν k g M δ o t q r = D_o(t, q, r) + δ e^{A t} ρ(q, r)`.
   - `deficitBarrier_strict_ineq` (`\label{eq:strict-barrier}`).
3. **Lemma 3.1 Positivity Preservation (`\label{lem:preservation}`, lines 331--342, 415--429)**:
   - `interpCov_nonneg` and `deficitCoupling_nonneg_of_isFerromagneticCoupling`
     (`\label{eq:cooperative}`): unconditional FKG cooperativity for ferromagnetic `K`.
   - `deficitBarrier_pos_of_boundary`: for every `δ > 0`, `W_o(t, q, r) > 0` on
     `[0, 1] × [0, ∞) × ℝ` via the first-contact maximum principle argument on a compact box.
   - `magnetizationDeficit_nonneg_of_parabolic_boundary` (`\label{lem:preservation}`): letting
     `δ ↓ 0` yields `D_o(t, q, r) ≥ 0` on `V × [0, 1] × [0, ∞) × ℝ`.
-/

public section

namespace Papers.arxiv_2609_10528

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

/-! ### 4. Magnetization Deficit Flow Equation (`\label{eq:deficit-flow}`) -/

private theorem field_plus_eq {V : Type*} (k g w : V → ℝ) (q r : ℝ) :
    k + (q + r) • w + g = (k + r • w + g) + q • w := by
  ext v; simp [add_mul]; ring

private theorem field_minus_eq {V : Type*} (k g w : V → ℝ) (q r : ℝ) :
    k + (q - r) • w - g = (k - r • w - g) + q • w := by
  ext v; simp [sub_mul]; ring

private theorem field_r_plus_eq {V : Type*} (k g w : V → ℝ) (q r : ℝ) :
    k + (q + r) • w + g = (k + q • w + g) + r • w := by
  ext v; simp [add_mul]; ring

private theorem field_r_minus_eq {V : Type*} (k g w : V → ℝ) (q r : ℝ) :
    k + (q - r) • w - g = (k + q • w - g) + (-r) • w := by
  ext v; simp [sub_mul]; ring

/-- First `q`-derivative of `magnetizationDeficit` (Section 3.2, line 373). -/
theorem hasDerivAt_magnetizationDeficit_q {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ) (o : V) (t q r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r)
      (2 * deriv (fun s : ℝ ↦ interpMagnetization K w ν o t (k + s • w)) q -
        deriv (fun s : ℝ ↦ interpMagnetization K w ν o t ((k + r • w + g) + s • w)) q -
        deriv (fun s : ℝ ↦ interpMagnetization K w ν o t ((k - r • w - g) + s • w)) q) q := by
  have hcongr : (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) =
      fun u : ℝ ↦
        2 * interpMagnetization K w ν o t (k + u • w) -
          interpMagnetization K w ν o t ((k + r • w + g) + u • w) -
          interpMagnetization K w ν o t ((k - r • w - g) + u • w) := by
    ext u; rw [magnetizationDeficit_def, field_plus_eq, field_minus_eq]
  rw [hcongr]
  have hd0 := hasDerivAt_interpMagnetization_w K w hν o t k q
  have hdp := hasDerivAt_interpMagnetization_w K w hν o t (k + r • w + g) q
  have hdm := hasDerivAt_interpMagnetization_w K w hν o t (k - r • w - g) q
  rw [← hd0.deriv] at hd0
  rw [← hdp.deriv] at hdp
  rw [← hdm.deriv] at hdm
  exact ((hd0.const_mul 2).sub hdp).sub hdm

/-- First `r`-derivative of `magnetizationDeficit` (Section 3.2, line 374):
`\partial_r D_o = -\partial_w m_o^+ + \partial_w m_o^-`. -/
theorem hasDerivAt_magnetizationDeficit_r {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ) (o : V) (t q r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t q u)
      (-deriv (fun s : ℝ ↦ interpMagnetization K w ν o t ((k + r • w + g) + s • w)) q +
        deriv (fun s : ℝ ↦ interpMagnetization K w ν o t ((k - r • w - g) + s • w)) q) r := by
  have hcongr : (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t q u) =
      fun u : ℝ ↦
        2 * interpMagnetization K w ν o t (k + q • w) -
          interpMagnetization K w ν o t ((k + q • w + g) + u • w) -
          interpMagnetization K w ν o t ((k + q • w - g) + (-u) • w) := by
    ext u; rw [magnetizationDeficit_def, field_r_plus_eq, field_r_minus_eq]
  rw [hcongr]
  have hdp := hasDerivAt_interpMagnetization_w K w hν o t (k + q • w + g) r
  have hdm0 := hasDerivAt_interpMagnetization_w K w hν o t (k + q • w - g) (-r)
  have hdm :
      HasDerivAt (fun u : ℝ ↦ interpMagnetization K w ν o t ((k + q • w - g) + (-u) • w))
        (-(∑ v : V, w v * interpCov K w ν t (k + (q - r) • w - g) o v)) r := by
    have h1 := hdm0.comp r (hasDerivAt_id r).neg
    rw [← field_r_minus_eq k g w q r] at h1
    convert h1 using 1
    · rfl
    · ring
  have hdp_eq :
      deriv (fun s : ℝ ↦ interpMagnetization K w ν o t ((k + r • w + g) + s • w)) q =
        ∑ v : V, w v * interpCov K w ν t (k + (q + r) • w + g) o v := by
    have h1 := (hasDerivAt_interpMagnetization_w K w hν o t (k + r • w + g) q).deriv
    rw [← field_plus_eq k g w q r] at h1; exact h1
  have hdm_eq :
      deriv (fun s : ℝ ↦ interpMagnetization K w ν o t ((k - r • w - g) + s • w)) q =
        ∑ v : V, w v * interpCov K w ν t (k + (q - r) • w - g) o v := by
    have h1 := (hasDerivAt_interpMagnetization_w K w hν o t (k - r • w - g) q).deriv
    rw [← field_minus_eq k g w q r] at h1; exact h1
  rw [← field_r_plus_eq k g w q r] at hdp
  have hcomb := ((hasDerivAt_const r (2 * interpMagnetization K w ν o t (k + q • w))).sub hdp).sub
    hdm
  convert hcomb using 1
  rw [hdp_eq, hdm_eq]; ring

/-- Second `q`-derivative `\partial_q^2 D_o` of `magnetizationDeficit` (Section 3.2, line 375). -/
theorem hasDerivAt_deriv_magnetizationDeficit_q {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ) (o : V) (t q r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) s)
      (2 * deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ interpMagnetization K w ν o t (k + u • w)) s) q -
        deriv (fun s : ℝ ↦
          deriv (fun u : ℝ ↦ interpMagnetization K w ν o t ((k + r • w + g) + u • w)) s) q -
        deriv (fun s : ℝ ↦
          deriv (fun u : ℝ ↦ interpMagnetization K w ν o t ((k - r • w - g) + u • w)) s) q) q := by
  have hfirst_eq :
      (fun s : ℝ ↦ deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) s) =
        fun s : ℝ ↦
          2 * deriv (fun u : ℝ ↦ interpMagnetization K w ν o t (k + u • w)) s -
            deriv (fun u : ℝ ↦ interpMagnetization K w ν o t ((k + r • w + g) + u • w)) s -
            deriv (fun u : ℝ ↦ interpMagnetization K w ν o t ((k - r • w - g) + u • w)) s := by
    ext s; exact (hasDerivAt_magnetizationDeficit_q K w hν k g o t s r).deriv
  rw [hfirst_eq]
  have hd0 := hasDerivAt_deriv_interpMagnetization_w K w hν o t k q
  have hdp := hasDerivAt_deriv_interpMagnetization_w K w hν o t (k + r • w + g) q
  have hdm := hasDerivAt_deriv_interpMagnetization_w K w hν o t (k - r • w - g) q
  rw [← hd0.deriv] at hd0
  rw [← hdp.deriv] at hdp
  rw [← hdm.deriv] at hdm
  exact ((hd0.const_mul 2).sub hdp).sub hdm

/-- Time derivative `\partial_t D_o` of `magnetizationDeficit` (Section 3.2, line 372). -/
theorem hasDerivAt_magnetizationDeficit_t {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ) (o : V) (t q r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ magnetizationDeficit K w ν k g o s q r)
      (2 * deriv (fun s : ℝ ↦ interpMagnetization K w ν o s (k + q • w)) t -
        deriv (fun s : ℝ ↦ interpMagnetization K w ν o s ((k + r • w + g) + q • w)) t -
        deriv (fun s : ℝ ↦ interpMagnetization K w ν o s ((k - r • w - g) + q • w)) t) t := by
  have hcongr : (fun s : ℝ ↦ magnetizationDeficit K w ν k g o s q r) =
      fun s : ℝ ↦
        2 * interpMagnetization K w ν o s (k + q • w) -
          interpMagnetization K w ν o s ((k + r • w + g) + q • w) -
          interpMagnetization K w ν o s ((k - r • w - g) + q • w) := by
    ext s; rw [magnetizationDeficit_def, field_plus_eq, field_minus_eq]
  rw [hcongr]
  have hd0 := hasDerivAt_interpMagnetization_t K w hν o t (k + q • w)
  have hdp := hasDerivAt_interpMagnetization_t K w hν o t ((k + r • w + g) + q • w)
  have hdm := hasDerivAt_interpMagnetization_t K w hν o t ((k - r • w - g) + q • w)
  rw [← hd0.deriv] at hd0
  rw [← hdp.deriv] at hdp
  rw [← hdm.deriv] at hdm
  exact ((hd0.const_mul 2).sub hdp).sub hdm

/-- Cooperative parabolic PDE system `\eqref{eq:deficit-flow}` for the magnetization deficit
`D_o(t, q, r)` (Section 3.2, lines 365--377):
`\partial_t D_o = \frac{1}{2} \partial_q^2 D_o + b_q \partial_q D_o + b_r \partial_r D_o`
`+ c_o (w \cdot D)`. -/
theorem deriv_magnetizationDeficit_t {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ) (o : V) (t q r : ℝ) :
    deriv (fun s : ℝ ↦ magnetizationDeficit K w ν k g o s q r) t =
      (1 / 2 : ℝ) *
        deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) s) q +
      deficitDriftQ K w ν k g t q r *
        deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) q +
      deficitDriftR K w ν k g t q r *
        deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t q u) r +
      deficitCoupling K w ν k o t q *
        ∑ v : V, w v * magnetizationDeficit K w ν k g v t q r := by
  have hsumD :
      (∑ v : V, w v * magnetizationDeficit K w ν k g v t q r) =
        2 * (∑ v : V, w v * interpMagnetization K w ν v t (k + q • w)) -
          (∑ v : V, w v * interpMagnetization K w ν v t ((k + r • w + g) + q • w)) -
          (∑ v : V, w v * interpMagnetization K w ν v t ((k - r • w - g) + q • w)) := by
    simp only [magnetizationDeficit_def, field_plus_eq, field_minus_eq, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsumD,
    (hasDerivAt_magnetizationDeficit_t K w hν k g o t q r).deriv,
    (hasDerivAt_deriv_magnetizationDeficit_q K w hν k g o t q r).deriv,
    (hasDerivAt_magnetizationDeficit_q K w hν k g o t q r).deriv,
    (hasDerivAt_magnetizationDeficit_r K w hν k g o t q r).deriv,
    deriv_interpMagnetization_t_shift K w hν o t k q,
    deriv_interpMagnetization_t_shift K w hν o t (k + r • w + g) q,
    deriv_interpMagnetization_t_shift K w hν o t (k - r • w - g) q,
    ← deriv_interpMagnetization_q K w hν k o t q,
    deficitDriftQ_def, deficitDriftR_def]
  simp only [field_plus_eq, field_minus_eq, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-! ### 5. Strict Barrier Inequality and Lemma 3.1 Positivity Preservation -/

/-- Spatial quadratic growth weight `\rho(q, r) = 1 + q^2 + r^2` for the parabolic maximum
principle on the unbounded half-plane (Section 3.2, line 395). -/
def barrierRho (q r : ℝ) : ℝ :=
  1 + q ^ 2 + r ^ 2

/-- Definitional expansion of `barrierRho`. -/
theorem barrierRho_def (q r : ℝ) :
    barrierRho q r = 1 + q ^ 2 + r ^ 2 := by rfl

theorem one_le_barrierRho (q r : ℝ) : 1 ≤ barrierRho q r := by
  rw [barrierRho_def]
  linarith [sq_nonneg q, sq_nonneg r]

theorem barrierRho_pos (q r : ℝ) : 0 < barrierRho q r :=
  zero_lt_one.trans_le (one_le_barrierRho q r)

/-- Elementary bound `|q| + |r| ≤ \rho(q, r)` used on line 399 of Section 3.2. -/
theorem abs_add_abs_le_barrierRho (q r : ℝ) :
    |q| + |r| ≤ barrierRho q r := by
  rw [barrierRho_def]
  have hq : |q| ^ 2 = q ^ 2 := sq_abs q
  have hr : |r| ^ 2 = r ^ 2 := sq_abs r
  linarith [sq_nonneg (|q| - 1 / 2), sq_nonneg (|r| - 1 / 2)]

/-- Exponential growth rate `A = 2 + 2 M S + M^2 S^2` of the parabolic barrier
(Section 3.2, line 405). -/
def barrierRate (M S : ℝ) : ℝ :=
  2 + 2 * M * S + M ^ 2 * S ^ 2

/-- Definitional expansion of `barrierRate`. -/
theorem barrierRate_def (M S : ℝ) :
    barrierRate M S = 2 + 2 * M * S + M ^ 2 * S ^ 2 := by rfl

theorem barrierRate_pos {M S : ℝ} (hM : 0 ≤ M) (hS : 0 ≤ S) :
    0 < barrierRate M S := by
  rw [barrierRate_def]
  positivity

/-- Perturbed parabolic barrier `W_o(t, q, r) = D_o(t, q, r) + \delta e^{A t} \rho(q, r)`
from Section 3.2, line 410. -/
noncomputable def deficitBarrier {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (k g : V → ℝ)
    (M δ : ℝ) (o : V) (t q r : ℝ) : ℝ :=
  magnetizationDeficit K w ν k g o t q r +
    δ * Real.exp (barrierRate M (∑ v : V, w v) * t) * barrierRho q r

/-- Definitional expansion of `deficitBarrier`. -/
theorem deficitBarrier_def {V : Type*} [Fintype V]
    (K : Matrix V V ℝ) (w : V → ℝ) (ν : V → Measure ℝ) (k g : V → ℝ)
    (M δ : ℝ) (o : V) (t q r : ℝ) :
    deficitBarrier K w ν k g M δ o t q r =
      magnetizationDeficit K w ν k g o t q r +
        δ * Real.exp (barrierRate M (∑ v : V, w v) * t) * barrierRho q r := by rfl

private theorem hasDerivAt_barrierRho_q (q r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ barrierRho u r) (2 * q) q := by
  simpa [barrierRho_def] using ((hasDerivAt_pow 2 q).const_add 1).add_const (r ^ 2)

private theorem hasDerivAt_deriv_barrierRho_q (q r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun u : ℝ ↦ barrierRho u r) s) 2 q := by
  have h : (fun s : ℝ ↦ deriv (fun u : ℝ ↦ barrierRho u r) s) = fun s : ℝ ↦ 2 * s := by
    ext s; exact (hasDerivAt_barrierRho_q s r).deriv
  rw [h]
  simpa using (hasDerivAt_id q).const_mul 2

private theorem hasDerivAt_barrierRho_r (q r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ barrierRho q u) (2 * r) r := by
  simpa [barrierRho_def, add_assoc] using (hasDerivAt_pow 2 r).const_add (1 + q ^ 2)

private theorem hasDerivAt_deficitBarrier_t {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ)
    (δ : ℝ) (o : V) (t q r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deficitBarrier K w ν k g M δ o s q r)
      (deriv (fun s : ℝ ↦ magnetizationDeficit K w ν k g o s q r) t +
        δ * barrierRate M (∑ v : V, w v) *
          Real.exp (barrierRate M (∑ v : V, w v) * t) * barrierRho q r) t := by
  have hD := hasDerivAt_magnetizationDeficit_t K w hν k g o t q r
  rw [← hD.deriv] at hD
  have hexp :
      HasDerivAt (fun s : ℝ ↦ δ * Real.exp (barrierRate M (∑ v : V, w v) * s) * barrierRho q r)
        (δ * barrierRate M (∑ v : V, w v) *
          Real.exp (barrierRate M (∑ v : V, w v) * t) * barrierRho q r) t := by
    have h1 :=
      (((hasDerivAt_id t).const_mul (barrierRate M (∑ v : V, w v))).exp.const_mul δ).mul_const
        (barrierRho q r)
    convert h1 using 1
    · ext s; rfl
    · dsimp only [id]; ring
  exact hD.add hexp

private theorem hasDerivAt_deficitBarrier_q {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ)
    (δ : ℝ) (o : V) (t q r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ deficitBarrier K w ν k g M δ o t u r)
      (deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) q +
        δ * Real.exp (barrierRate M (∑ v : V, w v) * t) * (2 * q)) q := by
  have hD := hasDerivAt_magnetizationDeficit_q K w hν k g o t q r
  rw [← hD.deriv] at hD
  have hrho := (hasDerivAt_barrierRho_q q r).const_mul
    (δ * Real.exp (barrierRate M (∑ v : V, w v) * t))
  exact hD.add hrho

private theorem hasDerivAt_deriv_deficitBarrier_q {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ)
    (δ : ℝ) (o : V) (t q r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun u : ℝ ↦ deficitBarrier K w ν k g M δ o t u r) s)
      (deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) s) q +
        δ * Real.exp (barrierRate M (∑ v : V, w v) * t) * 2) q := by
  have hfirst :
      (fun s : ℝ ↦ deriv (fun u : ℝ ↦ deficitBarrier K w ν k g M δ o t u r) s) =
        fun s : ℝ ↦
          deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) s +
            δ * Real.exp (barrierRate M (∑ v : V, w v) * t) * (2 * s) := by
    ext s; exact (hasDerivAt_deficitBarrier_q K w hν k g δ o t s r).deriv
  rw [hfirst]
  have hD2 := hasDerivAt_deriv_magnetizationDeficit_q K w hν k g o t q r
  rw [← hD2.deriv] at hD2
  have hlin :
      HasDerivAt (fun s : ℝ ↦ δ * Real.exp (barrierRate M (∑ v : V, w v) * t) * (2 * s))
        (δ * Real.exp (barrierRate M (∑ v : V, w v) * t) * 2) q := by
    have h1 := ((hasDerivAt_id q).const_mul 2).const_mul
      (δ * Real.exp (barrierRate M (∑ v : V, w v) * t))
    convert h1 using 1
    · ext s; rfl
    · ring
  exact hD2.add hlin

private theorem hasDerivAt_deficitBarrier_r {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ)
    (δ : ℝ) (o : V) (t q r : ℝ) :
    HasDerivAt (fun u : ℝ ↦ deficitBarrier K w ν k g M δ o t q u)
      (deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t q u) r +
        δ * Real.exp (barrierRate M (∑ v : V, w v) * t) * (2 * r)) r := by
  have hD := hasDerivAt_magnetizationDeficit_r K w hν k g o t q r
  rw [← hD.deriv] at hD
  have hrho := (hasDerivAt_barrierRho_r q r).const_mul
    (δ * Real.exp (barrierRate M (∑ v : V, w v) * t))
  exact hD.add hrho

/-- Strict parabolic barrier inequality `\eqref{eq:strict-barrier}` (Section 3.2, lines 407--413):
`(\partial_t - \mathcal{L}) W_o - c_o \sum_v w_v W_v > 0`. -/
theorem deficitBarrier_strict_ineq {V : Type*} [Fintype V] {M : ℝ} (hM : 0 ≤ M)
    (K : Matrix V V ℝ) {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (o : V) (t q r : ℝ) :
    0 <
      deriv (fun s : ℝ ↦ deficitBarrier K w ν k g M δ o s q r) t -
        ((1 / 2 : ℝ) *
            deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ deficitBarrier K w ν k g M δ o t u r) s) q +
          deficitDriftQ K w ν k g t q r *
            deriv (fun u : ℝ ↦ deficitBarrier K w ν k g M δ o t u r) q +
          deficitDriftR K w ν k g t q r *
            deriv (fun u : ℝ ↦ deficitBarrier K w ν k g M δ o t q u) r) -
        deficitCoupling K w ν k o t q *
          ∑ v : V, w v * deficitBarrier K w ν k g M δ v t q r := by
  let S : ℝ := ∑ v : V, w v
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ ↦ hw v
  rw [(hasDerivAt_deficitBarrier_t K w hν k g δ o t q r).deriv,
    (hasDerivAt_deriv_deficitBarrier_q K w hν k g δ o t q r).deriv,
    (hasDerivAt_deficitBarrier_q K w hν k g δ o t q r).deriv,
    (hasDerivAt_deficitBarrier_r K w hν k g δ o t q r).deriv]
  have hsumW :
      (∑ v : V, w v * deficitBarrier K w ν k g M δ v t q r) =
        (∑ v : V, w v * magnetizationDeficit K w ν k g v t q r) +
          S * (δ * Real.exp (barrierRate M S * t) * barrierRho q r) := by
    simp only [deficitBarrier_def, S, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [hsumW, deriv_magnetizationDeficit_t K w hν k g o t q r]
  have halg :
      ((1 / 2 : ℝ) *
            deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) s) q +
          deficitDriftQ K w ν k g t q r *
            deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) q +
          deficitDriftR K w ν k g t q r *
            deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t q u) r +
          deficitCoupling K w ν k o t q *
            ∑ v : V, w v * magnetizationDeficit K w ν k g v t q r +
          δ * barrierRate M S * Real.exp (barrierRate M S * t) * barrierRho q r) -
        ((1 / 2 : ℝ) *
            (deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) s) q +
              δ * Real.exp (barrierRate M S * t) * 2) +
          deficitDriftQ K w ν k g t q r *
            (deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) q +
              δ * Real.exp (barrierRate M S * t) * (2 * q)) +
          deficitDriftR K w ν k g t q r *
            (deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t q u) r +
              δ * Real.exp (barrierRate M S * t) * (2 * r))) -
        deficitCoupling K w ν k o t q *
          ((∑ v : V, w v * magnetizationDeficit K w ν k g v t q r) +
            S * (δ * Real.exp (barrierRate M S * t) * barrierRho q r)) =
      δ * Real.exp (barrierRate M S * t) *
        (barrierRate M S * barrierRho q r -
          (1 + 2 * deficitDriftQ K w ν k g t q r * q +
            2 * deficitDriftR K w ν k g t q r * r) -
          deficitCoupling K w ν k o t q * S * barrierRho q r) := by ring
  change 0 <
    ((1 / 2 : ℝ) *
          deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) s) q +
        deficitDriftQ K w ν k g t q r *
          deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) q +
        deficitDriftR K w ν k g t q r *
          deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t q u) r +
        deficitCoupling K w ν k o t q *
          ∑ v : V, w v * magnetizationDeficit K w ν k g v t q r +
        δ * barrierRate M S * Real.exp (barrierRate M S * t) * barrierRho q r) -
      ((1 / 2 : ℝ) *
          (deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) s) q +
            δ * Real.exp (barrierRate M S * t) * 2) +
        deficitDriftQ K w ν k g t q r *
          (deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t u r) q +
            δ * Real.exp (barrierRate M S * t) * (2 * q)) +
        deficitDriftR K w ν k g t q r *
          (deriv (fun u : ℝ ↦ magnetizationDeficit K w ν k g o t q u) r +
            δ * Real.exp (barrierRate M S * t) * (2 * r))) -
      deficitCoupling K w ν k o t q *
        ((∑ v : V, w v * magnetizationDeficit K w ν k g v t q r) +
          S * (δ * Real.exp (barrierRate M S * t) * barrierRho q r))
  rw [halg]
  have hbq : deficitDriftQ K w ν k g t q r * q ≤ M * S * |q| := by
    calc
      deficitDriftQ K w ν k g t q r * q ≤ |deficitDriftQ K w ν k g t q r * q| := le_abs_self _
      _ = |deficitDriftQ K w ν k g t q r| * |q| := abs_mul _ _
      _ ≤ (M * S) * |q| :=
        mul_le_mul_of_nonneg_right (abs_deficitDriftQ_le K hw hν k g t q r) (abs_nonneg q)
  have hbr : deficitDriftR K w ν k g t q r * r ≤ M * S * |r| := by
    calc
      deficitDriftR K w ν k g t q r * r ≤ |deficitDriftR K w ν k g t q r * r| := le_abs_self _
      _ = |deficitDriftR K w ν k g t q r| * |r| := abs_mul _ _
      _ ≤ (M * S) * |r| :=
        mul_le_mul_of_nonneg_right (abs_deficitDriftR_le K hw hν k g t q r) (abs_nonneg r)
  have hqr : (M * S) * (|q| + |r|) ≤ (M * S) * barrierRho q r :=
    mul_le_mul_of_nonneg_left (abs_add_abs_le_barrierRho q r) (mul_nonneg hM hS)
  have hcS : deficitCoupling K w ν k o t q * S * barrierRho q r ≤
      M ^ 2 * S ^ 2 * barrierRho q r := by
    have hc := deficitCoupling_le K hw hν k o t q
    have hrho_nn : 0 ≤ barrierRho q r := (barrierRho_pos q r).le
    have hc1 : deficitCoupling K w ν k o t q * S ≤ (M ^ 2 * S) * S :=
      mul_le_mul_of_nonneg_right hc hS
    have hc2 : deficitCoupling K w ν k o t q * S ≤ M ^ 2 * S ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right hc2 hrho_nn
  have hrho1 : 1 ≤ barrierRho q r := one_le_barrierRho q r
  have hbracket :
      barrierRho q r ≤
        barrierRate M S * barrierRho q r -
          (1 + 2 * deficitDriftQ K w ν k g t q r * q +
            2 * deficitDriftR K w ν k g t q r * r) -
          deficitCoupling K w ν k o t q * S * barrierRho q r := by
    rw [barrierRate_def]
    linarith
  have hpos1 : 0 < δ * Real.exp (barrierRate M S * t) :=
    mul_pos hδ (Real.exp_pos _)
  have hpos2 : 0 < barrierRho q r := barrierRho_pos q r
  exact mul_pos hpos1 (hpos2.trans_le hbracket)

private theorem deriv_nonpos_of_isMinOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmin : IsMinOn f (Set.Icc a b) b) : deriv f b ≤ 0 := by
  by_cases hdiff : DifferentiableAt ℝ f b
  · have hseg : segment ℝ b a ⊆ Set.Icc a b :=
      (convex_Icc a b).segment_subset ⟨hab.le, le_rfl⟩ ⟨le_rfl, hab.le⟩
    have hcone : a - b ∈ posTangentConeAt (Set.Icc a b) b :=
      sub_mem_posTangentConeAt_of_segment_subset hseg
    have hnn := hmin.isLocalMinOn.hasFDerivWithinAt_nonneg
      hdiff.hasDerivAt.hasFDerivAt.hasFDerivWithinAt hcone
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hnn
    exact nonpos_of_mul_nonneg_right hnn (sub_neg.mpr hab)
  · rw [deriv_zero_of_not_differentiableAt hdiff]

private theorem second_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin f x₀) (hdiff : ∀ x : ℝ, DifferentiableAt ℝ f x) :
    0 ≤ deriv (deriv f) x₀ := by
  by_cases hdiff2 : DifferentiableAt ℝ (deriv f) x₀
  · have hf'0 : deriv f x₀ = 0 := hmin.deriv_eq_zero
    let s : Set ℝ := {c : ℝ | deriv f x₀ ≤ deriv f c}
    have hmin_s : IsLocalMinOn (deriv f) s x₀ := IsMinOn.isLocalMinOn (fun _ hc ↦ hc)
    have hcone : (1 : ℝ) ∈ posTangentConeAt s x₀ := by
      rw [one_mem_posTangentConeAt_iff_frequently, frequently_nhdsWithin_iff]
      rcases Metric.mem_nhds_iff.mp hmin with ⟨δ, hδ, hball⟩
      intro hU
      rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hεU⟩
      let y : ℝ := x₀ + min δ ε / 2
      have hy_def : y = x₀ + min δ ε / 2 := rfl
      have hxy : x₀ < y := by
        have : 0 < min δ ε := lt_min hδ hε
        linarith
      have hy_δ : y ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
        have : min δ ε ≤ δ := min_le_left δ ε
        linarith
      have hfxy : f x₀ ≤ f y := hball hy_δ
      have hcont : ContinuousOn f (Set.Icc x₀ y) :=
        fun z _ ↦ (hdiff z).continuousAt.continuousWithinAt
      have hd : DifferentiableOn ℝ f (Set.Ioo x₀ y) :=
        fun z _ ↦ (hdiff z).differentiableWithinAt
      obtain ⟨c, ⟨hxc, hcy⟩, hslope⟩ := exists_deriv_eq_slope f hxy hcont hd
      have hc_ball : c ∈ Metric.ball x₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxc)]
        have : min δ ε ≤ ε := min_le_right δ ε
        linarith
      have hc_s : c ∈ s := by
        change deriv f x₀ ≤ deriv f c
        rw [hf'0, hslope]
        exact div_nonneg (sub_nonneg.mpr hfxy) (sub_pos.mpr hxy).le
      exact hεU hc_ball ⟨hc_s, hxc⟩
    have hnn := hmin_s.hasFDerivWithinAt_nonneg
      hdiff2.hasDerivAt.hasFDerivAt.hasFDerivWithinAt hcone
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul] using hnn
  · rw [deriv_zero_of_not_differentiableAt hdiff2]

private theorem continuous_deficitBarrier {V : Type*} [Fintype V] {M : ℝ}
    (K : Matrix V V ℝ) (w : V → ℝ) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ)
    (δ : ℝ) (o : V) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ deficitBarrier K w ν k g M δ o p.1 p.2.1 p.2.2) := by
  have hm := continuous_interpMagnetization K w hν o
  have h0 : Continuous (fun p : ℝ × ℝ × ℝ ↦
      interpMagnetization K w ν o p.1 (k + p.2.1 • w)) :=
    hm.comp (continuous_fst.prodMk (by fun_prop))
  have hp : Continuous (fun p : ℝ × ℝ × ℝ ↦
      interpMagnetization K w ν o p.1 (k + (p.2.1 + p.2.2) • w + g)) :=
    hm.comp (continuous_fst.prodMk (by fun_prop))
  have hminus : Continuous (fun p : ℝ × ℝ × ℝ ↦
      interpMagnetization K w ν o p.1 (k + (p.2.1 - p.2.2) • w - g)) :=
    hm.comp (continuous_fst.prodMk (by fun_prop))
  have hdef :
      (fun p : ℝ × ℝ × ℝ ↦ deficitBarrier K w ν k g M δ o p.1 p.2.1 p.2.2) =
        fun p : ℝ × ℝ × ℝ ↦
          (2 * interpMagnetization K w ν o p.1 (k + p.2.1 • w) -
            interpMagnetization K w ν o p.1 (k + (p.2.1 + p.2.2) • w + g) -
            interpMagnetization K w ν o p.1 (k + (p.2.1 - p.2.2) • w - g)) +
          δ * Real.exp (barrierRate M (∑ v : V, w v) * p.1) *
            (1 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
    ext p
    rw [deficitBarrier_def, magnetizationDeficit_def, barrierRho_def]
  rw [hdef]
  refine (((continuous_const.mul h0).sub hp).sub hminus).add ?_
  fun_prop

private theorem integrable_gibbsWeight_of_isBoundedSupportMeasure
    {V : Type*} [Fintype V] {M : ℝ} {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (J : Matrix V V ℝ) (f : V → ℝ) :
    Integrable (gibbsWeight J f) (Measure.pi ν) := by
  have : ∀ v, IsProbabilityMeasure (ν v) := fun v ↦ (hν v).isProbabilityMeasure
  have hK : IsCompact (Set.univ.pi fun _ : V ↦ Set.Icc (-M) M) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ :=
    hK.exists_bound_of_continuousOn (f := gibbsWeight J f) (continuous_gibbsWeight J f).continuousOn
  have hmem : ∀ᵐ x ∂Measure.pi ν, x ∈ Set.univ.pi fun _ : V ↦ Set.Icc (-M) M := by
    rw [ae_iff]; exact pi_measure_Icc_compl_eq_zero hν
  refine Integrable.of_bound (continuous_gibbsWeight J f).aestronglyMeasurable C ?_
  filter_upwards [hmem] with x hx using hC x hx

/-- For any ferromagnetic coupling matrix `K`, nonnegative weights `w ≥ 0`, bounded-support
single-site measures `ν`, and interpolation time `t ≥ 0`, the interpolated spin-spin covariance
`\Cov_{t, f}(x_o, x_v)` is nonnegative for every external field `f : V → ℝ` and `o, v ∈ V`
(Section 3.2, lines 315--317, 378--382). -/
theorem interpCov_nonneg {V : Type*} [Fintype V] {M : ℝ}
    {K : Matrix V V ℝ} (hK : IsFerromagneticCoupling K)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v))
    {t : ℝ} (ht : 0 ≤ t) (f : V → ℝ) (o v : V) :
    0 ≤ interpCov K w ν t f o v := by
  classical
  have : ∀ u, IsProbabilityMeasure (ν u) := fun u ↦ (hν u).isProbabilityMeasure
  rw [interpCov_eq_spinCov (isFerromagneticCoupling_iff.mp hK).2.2 w ν t f o v
    (fun u ↦ (hν u).quadraticTiltPartition_pos ((1 - t) * w u ^ 2 / 2))]
  have hν' :
      ∀ u : V, IsBoundedSupportMeasure M
        (quadraticTiltMeasure (ν u) ((1 - t) * w u ^ 2 / 2)) :=
    fun u ↦ (hν u).quadraticTiltMeasure ((1 - t) * w u ^ 2 / 2)
  have : ∀ u : V, IsProbabilityMeasure
      (quadraticTiltMeasure (ν u) ((1 - t) * w u ^ 2 / 2)) :=
    fun u ↦ (hν' u).isProbabilityMeasure
  exact spinCov_nonneg_of_forall_integrable
    (isFerromagneticCoupling_interpCoupling hK hw ht)
    (fun u ↦ quadraticTiltMeasure (ν u) ((1 - t) * w u ^ 2 / 2))
    (integrable_gibbsWeight_of_isBoundedSupportMeasure hν' (interpCoupling K w t))
    f o v

/-- Unconditional cooperativity `c_o = \sum_v w_v \Cov_{t, k + q w}(x_o, x_v) ≥ 0`
(`\eqref{eq:cooperative}`, Section 3.2, lines 378--382) from FKG positivity. -/
theorem deficitCoupling_nonneg_of_isFerromagneticCoupling {V : Type*} [Fintype V] {M : ℝ}
    {K : Matrix V V ℝ} (hK : IsFerromagneticCoupling K)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v))
    (k : V → ℝ) (o : V) {t : ℝ} (ht : 0 ≤ t) (q : ℝ) :
    0 ≤ deficitCoupling K w ν k o t q := by
  rw [deficitCoupling_def]
  exact Finset.sum_nonneg fun v _ ↦ mul_nonneg (hw v) (interpCov_nonneg hK hw hν ht (k + q • w) o v)

/-- Under a ferromagnetic coupling matrix `K`, nonnegative weights `w ≥ 0`, bounded-support
single-site measures `ν`, and the parabolic boundary conditions `\eqref{eq:parabolic-boundary}`,
the perturbed barrier `deficitBarrier K w ν k g M δ o t q r` is strictly positive for every
`δ > 0` on `V × [0, 1] × [0, ∞) × ℝ` (Section 3.2, lines 415--428). -/
theorem deficitBarrier_pos_of_boundary {V : Type*} [Fintype V] {M : ℝ} (hM : 0 ≤ M)
    {K : Matrix V V ℝ} (hK : IsFerromagneticCoupling K)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ)
    (hinit : ∀ o : V, ∀ q ≥ (0 : ℝ), ∀ r : ℝ,
      0 ≤ magnetizationDeficit K w ν k g o 0 q r)
    (hbdry : ∀ o : V, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ,
      0 ≤ magnetizationDeficit K w ν k g o t 0 r)
    {δ : ℝ} (hδ : 0 < δ) (o₁ : V) {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    {q₁ : ℝ} (hq₁ : 0 ≤ q₁) (r₁ : ℝ) :
    0 < deficitBarrier K w ν k g M δ o₁ t₁ q₁ r₁ := by
  by_contra hnot_pos
  push Not at hnot_pos
  let S_w : ℝ := ∑ v : V, w v
  have hS_w : 0 ≤ S_w := Finset.sum_nonneg fun v _ ↦ hw v
  have hA_pos : 0 < barrierRate M S_w := barrierRate_pos hM hS_w
  let R : ℝ := max (max 1 (q₁ + 1)) (max (|r₁| + 1) (4 * M / δ + 1))
  have hR_ge_one : 1 ≤ R := (le_max_left 1 (q₁ + 1)).trans (le_max_left _ _)
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge_one
  have hq₁_lt_R : q₁ < R := by
    have : q₁ + 1 ≤ R := (le_max_right 1 (q₁ + 1)).trans (le_max_left _ _)
    linarith
  have hr₁_lt_R : |r₁| < R := by
    have : |r₁| + 1 ≤ R := (le_max_left (|r₁| + 1) _).trans (le_max_right _ _)
    linarith
  have hR_large : 4 * M < δ * R ^ 2 := by
    have h1 : 4 * M / δ + 1 ≤ R := (le_max_right (|r₁| + 1) _).trans (le_max_right _ _)
    have h2 : 4 * M / δ < R := by linarith
    have h3 : 4 * M < δ * R := by
      have := (div_lt_iff₀ hδ).mp h2
      linarith
    have hR_sq : R ≤ R ^ 2 := by nlinarith
    nlinarith
  have hexp_ge_one : ∀ t : ℝ, 0 ≤ t → 1 ≤ Real.exp (barrierRate M S_w * t) := fun t ht ↦
    Real.one_le_exp (mul_nonneg hA_pos.le ht)
  have hW_init_pos : ∀ (o : V) (q : ℝ), 0 ≤ q → ∀ r : ℝ,
      0 < deficitBarrier K w ν k g M δ o 0 q r := fun o q hq r ↦ by
    rw [deficitBarrier_def]
    have hD := hinit o q hq r
    have hrho := barrierRho_pos q r
    have hexp := Real.exp_pos (barrierRate M S_w * 0)
    positivity
  have hW_q0_pos : ∀ (o : V) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → ∀ r : ℝ,
      0 < deficitBarrier K w ν k g M δ o t 0 r := fun o t ht r ↦ by
    rw [deficitBarrier_def]
    have hD := hbdry o t ht r
    have hrho := barrierRho_pos 0 r
    have hexp := Real.exp_pos (barrierRate M S_w * t)
    positivity
  have hW_outer_pos : ∀ (o : V) (t : ℝ), 0 ≤ t → ∀ (q r : ℝ),
      (q = R ∨ r = R ∨ r = -R) → 0 < deficitBarrier K w ν k g M δ o t q r := by
    intro o t ht q r hqr
    rw [deficitBarrier_def]
    have hD : -(4 * M) ≤ magnetizationDeficit K w ν k g o t q r :=
      (abs_le.mp (abs_magnetizationDeficit_le K w hν k g o t q r)).1
    have hexp : 1 ≤ Real.exp (barrierRate M S_w * t) := hexp_ge_one t ht
    have hrho_R : 1 + R ^ 2 ≤ barrierRho q r := by
      rw [barrierRho_def]
      rcases hqr with rfl | rfl | rfl
      · linarith [sq_nonneg r]
      · linarith [sq_nonneg q]
      · linarith [sq_nonneg q]
    have hprod : δ * (1 + R ^ 2) ≤ δ * Real.exp (barrierRate M S_w * t) * barrierRho q r := by
      calc
        δ * (1 + R ^ 2) = δ * 1 * (1 + R ^ 2) := by ring
        _ ≤ δ * Real.exp (barrierRate M S_w * t) * barrierRho q r := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp hδ.le) hrho_R ?_ (by positivity)
          positivity
    linarith
  let box : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) R ×ˢ Set.Icc (-R) R)
  have hbox_compact : IsCompact box :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  let sublevel : Set (ℝ × ℝ × ℝ) :=
    box ∩ ⋃ o : V, {p : ℝ × ℝ × ℝ | deficitBarrier K w ν k g M δ o p.1 p.2.1 p.2.2 ≤ 0}
  have hsub_compact : IsCompact sublevel :=
    hbox_compact.inter_right (isClosed_iUnion_of_finite fun o ↦
      isClosed_le (continuous_deficitBarrier K w hν k g δ o) continuous_const)
  have hp₁_mem : (t₁, q₁, r₁) ∈ sublevel := by
    refine ⟨⟨ht₁, ⟨hq₁, hq₁_lt_R.le⟩, abs_le.mp hr₁_lt_R.le⟩, ?_⟩
    exact Set.mem_iUnion.mpr ⟨o₁, hnot_pos⟩
  obtain ⟨⟨t_star, q_star, r_star⟩, hstar_mem, hstar_min⟩ :=
    hsub_compact.exists_isMinOn ⟨(t₁, q₁, r₁), hp₁_mem⟩ continuous_fst.continuousOn
  rcases hstar_mem with ⟨⟨ht_star, hq_star, hr_star⟩, hstar_iUnion⟩
  rw [Set.mem_iUnion] at hstar_iUnion
  rcases hstar_iUnion with ⟨o_star, hW_star_le⟩
  change t_star ∈ Set.Icc (0 : ℝ) 1 at ht_star
  change q_star ∈ Set.Icc (0 : ℝ) R at hq_star
  change r_star ∈ Set.Icc (-R) R at hr_star
  change deficitBarrier K w ν k g M δ o_star t_star q_star r_star ≤ 0 at hW_star_le
  have ht_star_pos : 0 < t_star := by
    rcases eq_or_lt_of_le ht_star.1 with h0 | hpos
    · exfalso
      have := hW_init_pos o_star q_star hq_star.1 r_star
      rw [← h0] at hW_star_le
      linarith
    · exact hpos
  have hbefore_pos : ∀ (o : V) (t : ℝ), t ∈ Set.Ico (0 : ℝ) t_star →
      ∀ q ∈ Set.Icc (0 : ℝ) R, ∀ r ∈ Set.Icc (-R) R,
        0 < deficitBarrier K w ν k g M δ o t q r := by
    intro o t ht q hq r hr
    by_contra hle
    push Not at hle
    have hmem : (t, q, r) ∈ sublevel :=
      ⟨⟨⟨ht.1, ht.2.le.trans ht_star.2⟩, hq, hr⟩, Set.mem_iUnion.mpr ⟨o, hle⟩⟩
    have hmin : t_star ≤ t := hstar_min hmem
    linarith [ht.2]
  have hat_tstar_nonneg : ∀ (o : V), ∀ q ∈ Set.Icc (0 : ℝ) R, ∀ r ∈ Set.Icc (-R) R,
      0 ≤ deficitBarrier K w ν k g M δ o t_star q r := by
    intro o q hq r hr
    by_contra hlt
    push Not at hlt
    have hcont_t : Continuous (fun s : ℝ ↦ deficitBarrier K w ν k g M δ o s q r) :=
      (continuous_deficitBarrier K w hν k g δ o).comp
        (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    have hev : ∀ᶠ s : ℝ in 𝓝 t_star, deficitBarrier K w ν k g M δ o s q r < 0 :=
      hcont_t.continuousAt.eventually_lt continuousAt_const hlt
    rcases Metric.mem_nhds_iff.mp hev with ⟨ε, hε, hball⟩
    let s : ℝ := t_star - min t_star ε / 2
    have hs_def : s = t_star - min t_star ε / 2 := rfl
    have hs_mem : s ∈ Set.Ico (0 : ℝ) t_star := by
      have hmin_pos : 0 < min t_star ε := lt_min ht_star_pos hε
      have hmin_le : min t_star ε ≤ t_star := min_le_left t_star ε
      constructor <;> linarith
    have hs_ball : s ∈ Metric.ball t_star ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hmin_pos : 0 < min t_star ε := lt_min ht_star_pos hε
      have hmin_le : min t_star ε ≤ ε := min_le_right t_star ε
      rw [abs_of_neg (by linarith)]
      linarith
    have hneg : deficitBarrier K w ν k g M δ o s q r < 0 := hball hs_ball
    have hpos := hbefore_pos o s hs_mem q hq r hr
    linarith
  have hW_star_eq : deficitBarrier K w ν k g M δ o_star t_star q_star r_star = 0 :=
    le_antisymm hW_star_le (hat_tstar_nonneg o_star q_star hq_star r_star hr_star)
  have hq_star_Ioo : q_star ∈ Set.Ioo (0 : ℝ) R := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hq_star.1 with h0 | hpos
      · exfalso
        have := hW_q0_pos o_star t_star ht_star r_star
        rw [← h0] at hW_star_le
        linarith
      · exact hpos
    · rcases eq_or_lt_of_le hq_star.2 with hR | hlt
      · exfalso
        have := hW_outer_pos o_star t_star ht_star.1 q_star r_star (Or.inl hR)
        linarith
      · exact hlt
  have hr_star_Ioo : r_star ∈ Set.Ioo (-R) R := by
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hr_star.1 with hR | hpos
      · exfalso
        have := hW_outer_pos o_star t_star ht_star.1 q_star r_star (Or.inr (Or.inr hR.symm))
        linarith
      · exact hpos
    · rcases eq_or_lt_of_le hr_star.2 with hR | hlt
      · exfalso
        have := hW_outer_pos o_star t_star ht_star.1 q_star r_star (Or.inr (Or.inl hR))
        linarith
      · exact hlt
  have hlocalMin_q :
      IsLocalMin (fun q : ℝ ↦ deficitBarrier K w ν k g M δ o_star t_star q r_star) q_star := by
    filter_upwards [Ioo_mem_nhds hq_star_Ioo.1 hq_star_Ioo.2] with q hq
    rw [hW_star_eq]
    exact hat_tstar_nonneg o_star q ⟨hq.1.le, hq.2.le⟩ r_star hr_star
  have hlocalMin_r :
      IsLocalMin (fun r : ℝ ↦ deficitBarrier K w ν k g M δ o_star t_star q_star r) r_star := by
    filter_upwards [Ioo_mem_nhds hr_star_Ioo.1 hr_star_Ioo.2] with r hr
    rw [hW_star_eq]
    exact hat_tstar_nonneg o_star q_star hq_star r ⟨hr.1.le, hr.2.le⟩
  have hderiv_q_zero :
      deriv (fun u : ℝ ↦ deficitBarrier K w ν k g M δ o_star t_star u r_star) q_star = 0 :=
    hlocalMin_q.deriv_eq_zero
  have hderiv_r_zero :
      deriv (fun u : ℝ ↦ deficitBarrier K w ν k g M δ o_star t_star q_star u) r_star = 0 :=
    hlocalMin_r.deriv_eq_zero
  have hderiv2_q_nonneg :
      0 ≤ deriv (fun s : ℝ ↦
        deriv (fun u : ℝ ↦ deficitBarrier K w ν k g M δ o_star t_star u r_star) s) q_star :=
    second_deriv_nonneg_of_isLocalMin hlocalMin_q fun u ↦
      (hasDerivAt_deficitBarrier_q K w hν k g δ o_star t_star u r_star).differentiableAt
  have hminOn_t :
      IsMinOn (fun s : ℝ ↦ deficitBarrier K w ν k g M δ o_star s q_star r_star)
        (Set.Icc 0 t_star) t_star := by
    intro s hs
    dsimp only
    rw [hW_star_eq]
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact le_of_eq hW_star_eq.symm
    · exact (hbefore_pos o_star s ⟨hs.1, hlt⟩ q_star hq_star r_star hr_star).le
  have hderiv_t_nonpos :
      deriv (fun s : ℝ ↦ deficitBarrier K w ν k g M δ o_star s q_star r_star) t_star ≤ 0 :=
    deriv_nonpos_of_isMinOn_Icc ht_star_pos hminOn_t
  have hc_nonneg : 0 ≤ deficitCoupling K w ν k o_star t_star q_star :=
    deficitCoupling_nonneg_of_isFerromagneticCoupling hK hw hν k o_star ht_star.1 q_star
  have hsum_nonneg :
      0 ≤ deficitCoupling K w ν k o_star t_star q_star *
        ∑ v : V, w v * deficitBarrier K w ν k g M δ v t_star q_star r_star :=
    mul_nonneg hc_nonneg (Finset.sum_nonneg fun v _ ↦
      mul_nonneg (hw v) (hat_tstar_nonneg v q_star hq_star r_star hr_star))
  have hstrict :=
    deficitBarrier_strict_ineq hM K hw hν k g hδ o_star t_star q_star r_star
  rw [hderiv_q_zero, hderiv_r_zero, mul_zero, mul_zero, add_zero, add_zero] at hstrict
  linarith

/-- **Lemma 3.1 (Positivity preservation, `\label{lem:preservation}`)**:
For any ferromagnetic coupling matrix `K`, nonnegative weights `w ≥ 0`, and single-site measures
`ν` supported in `[-M, M]` (`M ≥ 0`), if the magnetization deficit `D_o(t, q, r)` satisfies the
parabolic boundary conditions `D_o(0, q, r) ≥ 0` (`q ≥ 0`, `r ∈ ℝ`) and `D_o(t, 0, r) ≥ 0`
(`0 ≤ t ≤ 1`, `r ∈ ℝ`) for every `o ∈ V`, then `D_o(t, q, r) ≥ 0` for all `o ∈ V`,
`0 ≤ t ≤ 1`, `q ≥ 0`, and `r ∈ ℝ` (Section 3.2, lines 331--342, 419--429). -/
theorem magnetizationDeficit_nonneg_of_parabolic_boundary {V : Type*} [Fintype V] {M : ℝ}
    (hM : 0 ≤ M) {K : Matrix V V ℝ} (hK : IsFerromagneticCoupling K)
    {w : V → ℝ} (hw : ∀ v : V, 0 ≤ w v) {ν : V → Measure ℝ}
    (hν : ∀ v : V, IsBoundedSupportMeasure M (ν v)) (k g : V → ℝ)
    (hinit : ∀ o : V, ∀ q ≥ (0 : ℝ), ∀ r : ℝ,
      0 ≤ magnetizationDeficit K w ν k g o 0 q r)
    (hbdry : ∀ o : V, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ,
      0 ≤ magnetizationDeficit K w ν k g o t 0 r)
    (o : V) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {q : ℝ} (hq : 0 ≤ q) (r : ℝ) :
    0 ≤ magnetizationDeficit K w ν k g o t q r := by
  by_contra hlt
  push Not at hlt
  let factor : ℝ := Real.exp (barrierRate M (∑ v : V, w v) * t) * barrierRho q r
  have hfactor_pos : 0 < factor :=
    mul_pos (Real.exp_pos _) (barrierRho_pos q r)
  let δ : ℝ := (-magnetizationDeficit K w ν k g o t q r) / (2 * factor)
  have hδ_pos : 0 < δ := div_pos (neg_pos.mpr hlt) (by positivity)
  have hW_pos :=
    deficitBarrier_pos_of_boundary hM hK hw hν k g hinit hbdry hδ_pos o ht hq r
  rw [deficitBarrier_def] at hW_pos
  have hcancel :
      δ * Real.exp (barrierRate M (∑ v : V, w v) * t) * barrierRho q r =
        (-magnetizationDeficit K w ν k g o t q r) / 2 := by
    change ((-magnetizationDeficit K w ν k g o t q r) / (2 * factor)) *
        Real.exp (barrierRate M (∑ v : V, w v) * t) * barrierRho q r =
      (-magnetizationDeficit K w ν k g o t q r) / 2
    have hne : factor ≠ 0 := hfactor_pos.ne'
    calc
      ((-magnetizationDeficit K w ν k g o t q r) / (2 * factor)) *
          Real.exp (barrierRate M (∑ v : V, w v) * t) * barrierRho q r =
        ((-magnetizationDeficit K w ν k g o t q r) / (2 * factor)) * factor := by
          dsimp [factor]; ring
      _ = (-magnetizationDeficit K w ν k g o t q r) / 2 := by
          field_simp [hne]
  linarith

end Papers.arxiv_2609_10528

end
