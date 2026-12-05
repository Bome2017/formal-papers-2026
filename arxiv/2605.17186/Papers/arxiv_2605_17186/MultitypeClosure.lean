module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua C Chang, "Solving linear-rate ODE
   hierarchies (like master equations) using closures and operator splitting", arXiv:2605.17186,
   https://arxiv.org/abs/2605.17186. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17186/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Trunc
public import Papers.arxiv_2605_17186.Models
public import TauCeti.Analysis.ODE.ScalarLinear

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multi-Type Linear-Rate Hierarchies and Complexity Bounds

Multivariate master-equation PDE equivalence (`sec:scalar_multitype`, `eq:multitype_pde`),
smooth multivariate composition-multiplier theorem, finite-window closure and truncation invariance
on `[0, N]^K`, Markov verification of `cyclicBDIMultitype`, and multi-type / Kronecker–Strang
complexity and memory bounds (`prop:complexity`, `eq:multitype_complexity_ratio`,
`eq:kronstrang_complexity_ratio`, `app:proof_complexity`) from Joshua C. Chang, *"Solving
linear-rate ODE hierarchies (like master equations) using closures and operator splitting"*
(`arXiv:2605.17186`, `paper2_merged.tex` lines 244–284, 460–469, 806–822, 1120–1149), verified
under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_17186

open Finset Filter MeasureTheory Set Topology
open scoped ContDiff Interval NNReal

/-! ### 1. Multivariate Master-Equation ↔ First-Order PDE (`eq:multitype_pde`) -/

section MultitypePDESection

private lemma finsupp_le_add_single_iff {K : ℕ} {m n : Fin K →₀ ℕ} {i : Fin K} :
    n ≤ m + Finsupp.single i 1 ↔ n - Finsupp.single i 1 ≤ m := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩ <;> have hk := h k <;> by_cases hik : k = i
  · subst hik; simp at hk ⊢; omega
  · simp [hik] at hk ⊢; omega
  · subst hik; simp at hk ⊢; omega
  · simp [hik] at hk ⊢; omega

private lemma finsupp_single_add_tsub {K : ℕ} {m n : Fin K →₀ ℕ} {i : Fin K}
    (h1 : 1 ≤ n i) (h2 : n ≤ m + Finsupp.single i 1) :
    (m + Finsupp.single i 1 - n) + (n - Finsupp.single i 1) = m := by
  ext k; have hk := h2 k; by_cases hik : k = i
  · subst hik; simp at hk ⊢; omega
  · simp [hik] at hk ⊢; omega

private lemma finsupp_add_sub_single_eq_sub {K : ℕ} {m n : Fin K →₀ ℕ} {i : Fin K}
    (h1 : 1 ≤ n i) : m + Finsupp.single i 1 - n = m - (n - Finsupp.single i 1) := by
  ext k; by_cases hik : k = i
  · subst hik; simp; omega
  · simp [hik]

private lemma mem_multitypePredBox_of_le_add_single {K : ℕ} {m n : Fin K →₀ ℕ} (i : Fin K)
    (h : n ≤ m + Finsupp.single i 1) : n ∈ multitypePredBox m :=
  mem_multitypePredBox_iff.mpr fun j ↦ by
    have hj := h j; by_cases hij : j = i
    · subst hij; simp at hj; omega
    · simp [hij] at hj; omega

private lemma sum_predBox_ite {K : ℕ} (m : Fin K →₀ ℕ) (P : (Fin K →₀ ℕ) → Prop)
    [DecidablePred P] (f : (Fin K →₀ ℕ) → ℝ) (g : (Fin K →₀ ℕ) → ℝ) :
    (∑ n ∈ multitypePredBox m, (if P n then f n else 0) * g n) =
      ∑ n ∈ (multitypePredBox m).filter P, f n * g n := by
  rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- Coefficient identity for `(∑_i A_i ∂_{z_i} + B) F`: `[z^m]` equals
`multitypeLinearRateAction G (fun n ↦ MvPowerSeries.coeff n F) m`. -/
theorem coeff_multitypePDE_mvPowerSeries {K : ℕ} (G : MultitypeLinearRate K)
    (F : MvPowerSeries (Fin K) ℝ) (m : Fin K →₀ ℕ) :
    MvPowerSeries.coeff m ((∑ i : Fin K, MvPolynomial.toMvPowerSeries (G.polyA i) *
        MvPowerSeries.pderiv i F) + MvPolynomial.toMvPowerSeries G.polyB * F) =
      multitypeLinearRateAction G (fun n ↦ MvPowerSeries.coeff n F) m := by
  classical
  rw [map_add, map_sum, multitypeLinearRateAction_def]
  simp_rw [multitypeLinearRateOp_def, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPowerSeries.coeff_mul, sum_predBox_ite]
    refine Finset.sum_bij' (fun p _ ↦ p.2 + Finsupp.single i 1)
      (fun n _ ↦ (m + Finsupp.single i 1 - n, n - Finsupp.single i 1))
      (fun p hp ↦ by
        rw [Finset.mem_antidiagonal] at hp
        have hle := add_le_add_left (hp ▸ le_add_self) (Finsupp.single i 1)
        exact Finset.mem_filter.mpr ⟨mem_multitypePredBox_of_le_add_single i hle, by simp, hle⟩)
      (fun n hn ↦ Finset.mem_antidiagonal.mpr
        (finsupp_single_add_tsub (Finset.mem_filter.mp hn).2.1 (Finset.mem_filter.mp hn).2.2))
      (fun p hp ↦ by rw [Finset.mem_antidiagonal] at hp; ext k <;> simp [← hp, add_assoc])
      (fun n hn ↦ tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Finset.mem_filter.mp hn).2.1))
      (fun p hp ↦ by
        rw [Finset.mem_antidiagonal] at hp
        have hsub : m + Finsupp.single i 1 - (p.2 + Finsupp.single i 1) = p.1 := by
          rw [← hp, add_assoc, add_tsub_cancel_right]
        rw [MvPowerSeries.coeff_pderiv, hsub]
        change (G.polyA i).coeff p.1 * (MvPowerSeries.coeff (p.2 + Finsupp.single i 1) F *
          ((p.2 i : ℝ) + 1)) = _
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]; ring)
  · rw [MvPowerSeries.coeff_mul, sum_predBox_ite]
    refine Finset.sum_bij' (fun p _ ↦ p.2) (fun n _ ↦ (m - n, n))
      (fun p hp ↦ by
        rw [Finset.mem_antidiagonal] at hp; have hp2 : p.2 ≤ m := hp ▸ le_add_self
        exact Finset.mem_filter.mpr
          ⟨mem_multitypePredBox_iff.mpr fun j ↦ (hp2 j).trans (Nat.le_succ _), hp2⟩)
      (fun n hn ↦ Finset.mem_antidiagonal.mpr (tsub_add_cancel_of_le (Finset.mem_filter.mp hn).2))
      (fun p hp ↦ by rw [Finset.mem_antidiagonal] at hp; ext k <;> simp [← hp])
      (fun _ _ ↦ rfl) (fun p hp ↦ by
        rw [Finset.mem_antidiagonal] at hp
        change G.polyB.coeff p.1 * MvPowerSeries.coeff p.2 F =
          G.polyB.coeff (m - p.2) * MvPowerSeries.coeff p.2 F
        rw [← hp, add_tsub_cancel_right])

/-- Equivalence between `x'_n = (L x)_n` and `∂_t F = ∑_i A_i ∂_{z_i} F + B F`. -/
theorem hasDerivAt_multitypeODE_iff_coeff_pde {K : ℕ} (G : MultitypeLinearRate K)
    (x : ℝ → MvPowerSeries (Fin K) ℝ) (t : ℝ) :
    (∀ n, HasDerivAt (fun s ↦ MvPowerSeries.coeff n (x s))
      (multitypeLinearRateAction G (fun k ↦ MvPowerSeries.coeff k (x t)) n) t) ↔
      ∀ m, HasDerivAt (fun s ↦ MvPowerSeries.coeff m (x s)) (MvPowerSeries.coeff m
        ((∑ i : Fin K, MvPolynomial.toMvPowerSeries (G.polyA i) * MvPowerSeries.pderiv i (x t)) +
          MvPolynomial.toMvPowerSeries G.polyB * x t)) t := by
  simp only [coeff_multitypePDE_mvPowerSeries]

/-- Multivariate polynomial specialization of `coeff_multitypePDE_mvPowerSeries`. -/
theorem mvPolynomial_pde_coeff_eq_multitypeLinearRateAction {K : ℕ}
    (G : MultitypeLinearRate K) (P : MvPolynomial (Fin K) ℝ) (m : Fin K →₀ ℕ) :
    ((∑ i : Fin K, G.polyA i * MvPolynomial.pderiv i P) + G.polyB * P).coeff m =
      multitypeLinearRateAction G P.coeff m := by
  have h := coeff_multitypePDE_mvPowerSeries G (P : MvPowerSeries (Fin K) ℝ) m
  have hcast : (∑ i : Fin K, MvPolynomial.toMvPowerSeries (G.polyA i) *
        MvPowerSeries.pderiv i (P : MvPowerSeries (Fin K) ℝ)) +
      MvPolynomial.toMvPowerSeries G.polyB * (P : MvPowerSeries (Fin K) ℝ) =
      (((∑ i : Fin K, G.polyA i * MvPolynomial.pderiv i P) +
        G.polyB * P : MvPolynomial (Fin K) ℝ) : MvPowerSeries (Fin K) ℝ) := by
    simp_rw [MvPowerSeries.pderiv_coe]
    simp only [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, ← map_mul, ← map_sum, ← map_add]
  rw [hcast, MvPolynomial.coeff_coe] at h; simpa only [MvPolynomial.coeff_coe] using h

/-- Pointwise evaluation of the multivariate polynomial PDE on `z : Fin K → ℝ`. -/
theorem mvPolynomial_pde_eval_eq_sum_multitypeLinearRateAction {K : ℕ}
    (G : MultitypeLinearRate K) (P : MvPolynomial (Fin K) ℝ) {S : Finset (Fin K →₀ ℕ)}
    (hS : ((∑ i : Fin K, G.polyA i * MvPolynomial.pderiv i P) + G.polyB * P).support ⊆ S)
    (z : Fin K → ℝ) :
    (∑ i : Fin K, (G.polyA i).eval z * (MvPolynomial.pderiv i P).eval z) +
        G.polyB.eval z * P.eval z =
      ∑ m ∈ S, multitypeLinearRateAction G P.coeff m * ∏ i : Fin K, z i ^ m i := by
  let Q := (∑ i : Fin K, G.polyA i * MvPolynomial.pderiv i P) + G.polyB * P
  have hlhs : (∑ i : Fin K, (G.polyA i).eval z * (MvPolynomial.pderiv i P).eval z) +
      G.polyB.eval z * P.eval z = Q.eval z := by
    simp [Q, MvPolynomial.eval_add, MvPolynomial.eval_mul]
  rw [hlhs, MvPolynomial.eval_eq', Finset.sum_subset hS]
  · exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← mvPolynomial_pde_coeff_eq_multitypeLinearRateAction G P m]
  · intro m _ hm; rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]

end MultitypePDESection

/-! ### 2. Multivariate Composition-Multiplier Theorem (`sec:scalar_multitype`) -/

section MultitypeCompositionMultiplier

/-- Scalar immigration multiplier `K_t(z) = exp(∫₀ᵗ B(Φ_u(z)) du)` along flow `Φ`. -/
noncomputable def multitypeCharMultiplier {K : ℕ} (B : MvPolynomial (Fin K) ℝ)
    (Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)) (t : ℝ) (z : Fin K → ℝ) : ℝ :=
  Real.exp (∫ u in (0 : ℝ)..t, B.eval (Φ u z))

/-- Definitional expansion of `multitypeCharMultiplier`. -/
theorem multitypeCharMultiplier_def {K : ℕ} (B : MvPolynomial (Fin K) ℝ)
    (Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)) (t : ℝ) (z : Fin K → ℝ) :
    multitypeCharMultiplier B Φ t z = Real.exp (∫ u in (0 : ℝ)..t, B.eval (Φ u z)) := (rfl)

/-- Initial condition `K_0(z) = 1` for `multitypeCharMultiplier`. -/
@[simp, grind =] theorem multitypeCharMultiplier_zero {K : ℕ} (B : MvPolynomial (Fin K) ℝ)
    (Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)) (z : Fin K → ℝ) :
    multitypeCharMultiplier B Φ 0 z = 1 := by simp [multitypeCharMultiplier_def]

/-- Multivariate composition-multiplier ansatz `F(z, t) = M_t(z) * F₀(Φ_t(z))`. -/
def multitypeCmSolution {K : ℕ} (Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ))
    (M : ℝ → (Fin K → ℝ) → ℝ) (F₀ : (Fin K → ℝ) → ℝ) (t : ℝ) (z : Fin K → ℝ) : ℝ :=
  M t z * F₀ (Φ t z)

/-- Definitional expansion of `multitypeCmSolution`. -/
theorem multitypeCmSolution_def {K : ℕ} (Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ))
    (M : ℝ → (Fin K → ℝ) → ℝ) (F₀ : (Fin K → ℝ) → ℝ) (t : ℝ) (z : Fin K → ℝ) :
    multitypeCmSolution Φ M F₀ t z = M t z * F₀ (Φ t z) := (rfl)

/-- At `t = 0`, if `Φ 0 z = z` and `M 0 z = 1`, `multitypeCmSolution` recovers `F₀ z`. -/
@[simp, grind =] theorem multitypeCmSolution_zero {K : ℕ} {Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)}
    {M : ℝ → (Fin K → ℝ) → ℝ} (F₀ : (Fin K → ℝ) → ℝ) {z : Fin K → ℝ}
    (hΦ : Φ 0 z = z) (hM : M 0 z = 1) : multitypeCmSolution Φ M F₀ 0 z = F₀ z := by
  simp [multitypeCmSolution_def, hΦ, hM]

private lemma mvPolynomial_contDiff_eval {K : ℕ} (p : MvPolynomial (Fin K) ℝ) :
    ContDiff ℝ ∞ (fun w : Fin K → ℝ ↦ p.eval w) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa [MvPolynomial.eval_add] using hp.add hq
  | mul_X p i hp =>
    simpa [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      hp.mul (contDiff_apply ℝ (fun _ : Fin K ↦ ℝ) i)

private lemma fderiv_comp_pi_single_sum {K : ℕ} {f : (Fin K → ℝ) → ℝ} {z : Fin K → ℝ}
    (v : Fin K → ℝ) : fderiv ℝ f z v = ∑ i : Fin K, v i * fderiv ℝ f z (Pi.single i 1) := by
  have hv : v = ∑ i : Fin K, v i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]; simp only [map_sum, map_smul, smul_eq_mul]

/-- Forward uniqueness on `[a, b]` for solutions of `u'(t) = (A_i(u(t)))_i`. -/
theorem mvPolynomial_ode_eqOn_Icc_right {K : ℕ} (G : MultitypeLinearRate K) {a b : ℝ}
    {f g : ℝ → Fin K → ℝ} (hf_cont : ContinuousOn f (Icc a b))
    (hf' : ∀ t ∈ Ico a b, ∀ i : Fin K,
      HasDerivWithinAt (fun s ↦ f s i) ((G.polyA i).eval (f t)) (Ici t) t)
    (hg_cont : ContinuousOn g (Icc a b))
    (hg' : ∀ t ∈ Ico a b, ∀ i : Fin K,
      HasDerivWithinAt (fun s ↦ g s i) ((G.polyA i).eval (g t)) (Ici t) t)
    (ha : f a = g a) : EqOn f g (Icc a b) := by
  rcases le_or_gt b a with hba | hab
  · exact fun t ht ↦ by rw [le_antisymm (ht.2.trans hba) ht.1, ha]
  · let V : (Fin K → ℝ) → (Fin K → ℝ) := fun w i ↦ (G.polyA i).eval w
    have hVcd : ContDiff ℝ 1 V := contDiff_pi.mpr fun i ↦
      (mvPolynomial_contDiff_eval (G.polyA i)).of_le (by simp)
    obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn hf_cont).union
      (isCompact_Icc.image_of_continuousOn hg_cont)).isBounded.subset_closedBall (0 : Fin K → ℝ)
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : Fin K → ℝ) R).exists_isMaxOn
      ⟨f a, hR (Or.inl ⟨a, left_mem_Icc.mpr hab.le, rfl⟩)⟩
      (hVcd.continuous_fderiv one_ne_zero).nnNorm.continuousOn
    have hLip : LipschitzOnWith ‖fderiv ℝ V x₀‖₊ V (Metric.closedBall (0 : Fin K → ℝ) R) :=
      (convex_closedBall (0 : Fin K → ℝ) R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun w _ ↦ (hVcd.differentiable one_ne_zero w).hasFDerivAt.hasFDerivWithinAt)
        fun _ hw ↦ hx₀ hw
    exact ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hLip) hf_cont
      (fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ hf' t ht i)
      (fun t ht ↦ hR (Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)) hg_cont
      (fun t ht ↦ hasDerivWithinAt_pi.mpr fun i ↦ hg' t ht i)
      (fun t ht ↦ hR (Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)) ha

/-- Semigroup law `Φ (u + h) z = Φ u (Φ h z)` on `[0, t]` derived from ODE uniqueness. -/
theorem multitypeCharFlow_add_eq {K : ℕ} (G : MultitypeLinearRate K)
    {Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)} {t h : ℝ} {z : Fin K → ℝ}
    (hh : 0 ≤ h) (h0w : Φ 0 (Φ h z) = Φ h z)
    (hcz : ContinuousOn (fun s ↦ Φ s z) (Icc 0 (t + h)))
    (hdz : ∀ s ∈ Ico 0 (t + h), ∀ i : Fin K,
      HasDerivWithinAt (fun τ ↦ Φ τ z i) ((G.polyA i).eval (Φ s z)) (Ici s) s)
    (hcw : ContinuousOn (fun s ↦ Φ s (Φ h z)) (Icc 0 t))
    (hdw : ∀ s ∈ Ico 0 t, ∀ i : Fin K,
      HasDerivWithinAt (fun τ ↦ Φ τ (Φ h z) i) ((G.polyA i).eval (Φ s (Φ h z))) (Ici s) s) :
    ∀ u ∈ Icc 0 t, Φ (u + h) z = Φ u (Φ h z) :=
  mvPolynomial_ode_eqOn_Icc_right G
    (hcz.comp (continuous_id.add continuous_const).continuousOn
      fun _ hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    (fun u hu i ↦ by
      simpa [Function.comp_def] using ((hdz (u + h) ⟨by linarith [hu.1], by linarith [hu.2]⟩ i).comp
        u ((hasDerivWithinAt_id u (Ici u)).add_const h)
        fun _ hr ↦ add_le_add hr (le_refl h)).congr_deriv (mul_one _))
    hcw hdw (by simp [h0w])

/-- Backward transport identity `A_j(Φ_t(z)) = ∑_i A_i(z) ∂_{z_i} Φ_t(z)_j`. -/
theorem multitypeCharFlow_backward_eq {K : ℕ} (G : MultitypeLinearRate K)
    {Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)} {t : ℝ} {z : Fin K → ℝ} (hΦ0 : Φ 0 z = z)
    (hΦdt : ∀ j : Fin K, HasDerivAt (fun s ↦ Φ s z j) ((G.polyA j).eval (Φ t z)) t)
    (hΦd0 : ∀ i : Fin K, HasDerivAt (fun h ↦ Φ h z i) ((G.polyA i).eval z) 0)
    (hdiff : ∀ j : Fin K, DifferentiableAt ℝ (fun w ↦ Φ t w j) z)
    (hflow : ∀ᶠ h in 𝓝 (0 : ℝ), Φ (t + h) z = Φ t (Φ h z)) (j : Fin K) :
    (G.polyA j).eval (Φ t z) =
      ∑ i : Fin K, (G.polyA i).eval z * fderiv ℝ (fun w ↦ Φ t w j) z (Pi.single i 1) := by
  have hl : HasDerivAt (fun h ↦ Φ (t + h) z j) ((G.polyA j).eval (Φ t z)) 0 := by
    simpa [Function.comp_def] using
      ((hΦdt j).comp_of_eq 0 ((hasDerivAt_id 0).const_add t) (by simp)).congr_deriv (mul_one _)
  have hr : HasDerivAt (fun h ↦ Φ t (Φ h z) j)
      (∑ i : Fin K, (G.polyA i).eval z * fderiv ℝ (fun w ↦ Φ t w j) z (Pi.single i 1)) 0 := by
    have hcomp := (hΦ0.symm ▸ hdiff j).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr hΦd0)
    rw [hΦ0] at hcomp; exact hcomp.congr_deriv (fderiv_comp_pi_single_sum _)
  exact hl.deriv.symm.trans (Filter.EventuallyEq.deriv_eq
    (hflow.mono fun h hh ↦ congrFun hh j) ▸ hr.deriv)

/-- Backward transport PDE form for `Φ`. -/
theorem hasDerivAt_multitypeCharFlow_backward_pde {K : ℕ} (G : MultitypeLinearRate K)
    {Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)} {t : ℝ} {z : Fin K → ℝ} (hΦ0 : Φ 0 z = z)
    (hΦdt : ∀ j : Fin K, HasDerivAt (fun s ↦ Φ s z j) ((G.polyA j).eval (Φ t z)) t)
    (hΦd0 : ∀ i : Fin K, HasDerivAt (fun h ↦ Φ h z i) ((G.polyA i).eval z) 0)
    (hdiff : ∀ j : Fin K, DifferentiableAt ℝ (fun w ↦ Φ t w j) z)
    (hflow : ∀ᶠ h in 𝓝 (0 : ℝ), Φ (t + h) z = Φ t (Φ h z)) (j : Fin K) :
    HasDerivAt (fun s ↦ Φ s z j)
      (∑ i : Fin K, (G.polyA i).eval z * fderiv ℝ (fun w ↦ Φ t w j) z (Pi.single i 1)) t :=
  (hΦdt j).congr_deriv (multitypeCharFlow_backward_eq G hΦ0 hΦdt hΦd0 hdiff hflow j)

/-- Forward ODE `∂_t K_t(z) = B(Φ_t(z)) K_t(z)` for `multitypeCharMultiplier`. -/
theorem hasDerivAt_multitypeCharMultiplier {K : ℕ} (B : MvPolynomial (Fin K) ℝ)
    {Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)} {I : Set ℝ} (hI : IsOpen I) {t : ℝ}
    {z : Fin K → ℝ} (ht : t ∈ I) (h0t : [[0, t]] ⊆ I) (hcont : ContinuousOn (fun u ↦ Φ u z) I) :
    HasDerivAt (fun s ↦ multitypeCharMultiplier B Φ s z)
      (B.eval (Φ t z) * multitypeCharMultiplier B Φ t z) t := by
  have hg : ContinuousOn (fun u ↦ B.eval (Φ u z)) I :=
    (mvPolynomial_contDiff_eval B).continuous.comp_continuousOn hcont
  have hderiv := (intervalIntegral.integral_hasDerivAt_right (hg.mono h0t).intervalIntegrable
    (hg.stronglyMeasurableAtFilter (μ := volume) hI t ht)
    (hg.continuousAt (hI.mem_nhds ht))).exp
  rwa [mul_comm] at hderiv

/-- Cocycle identity `K_{t + h}(z) = K_h(z) * K_t(Φ_h(z))` for `multitypeCharMultiplier`. -/
theorem multitypeCharMultiplier_add {K : ℕ} (B : MvPolynomial (Fin K) ℝ)
    {Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)} {t h : ℝ} {z : Fin K → ℝ}
    (hc0h : ContinuousOn (fun u ↦ Φ u z) [[0, h]])
    (hcht : ContinuousOn (fun u ↦ Φ u z) [[h, t + h]])
    (hflow : ∀ u ∈ [[0, t]], Φ (u + h) z = Φ u (Φ h z)) :
    multitypeCharMultiplier B Φ (t + h) z =
      multitypeCharMultiplier B Φ h z * multitypeCharMultiplier B Φ t (Φ h z) := by
  have hB := (mvPolynomial_contDiff_eval B).continuous
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hB.comp_continuousOn hc0h).intervalIntegrable (hB.comp_continuousOn hcht).intervalIntegrable
  simp only [Function.comp_apply] at hadd
  have hshift : (∫ u in h..(t + h), B.eval (Φ u z)) =
      ∫ u in (0 : ℝ)..t, B.eval (Φ u (Φ h z)) := by
    rw [show (∫ u in h..(t + h), B.eval (Φ u z)) =
        ∫ u in (0 + h)..(t + h), B.eval (Φ u z) by rw [zero_add],
      ← intervalIntegral.integral_comp_add_right (fun u ↦ B.eval (Φ u z)) h]
    exact intervalIntegral.integral_congr fun u hu ↦ by rw [hflow u hu]
  rw [multitypeCharMultiplier_def, multitypeCharMultiplier_def, multitypeCharMultiplier_def,
    ← hadd, hshift, Real.exp_add]

private lemma differentiableAt_multitypeCharMultiplier {K : ℕ} (B : MvPolynomial (Fin K) ℝ)
    {U : Set (Fin K → ℝ)} (hU : IsOpen U) {Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)}
    {t : ℝ} {z : Fin K → ℝ} (hz : z ∈ U)
    (hΦc1 : ContDiffOn ℝ 1 (Function.uncurry Φ) ([[0, t]] ×ˢ U)) :
    DifferentiableAt ℝ (fun w ↦ multitypeCharMultiplier B Φ t w) z := by
  have hcomp : ContDiffOn ℝ 1 (Function.uncurry fun w u ↦ B.eval (Φ u w)) (U ×ˢ [[0, t]]) :=
    ((mvPolynomial_contDiff_eval B).of_le (by simp)).comp_contDiffOn
      (hΦc1.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦ ⟨hp.2, hp.1⟩)
  exact (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (hU.mem_nhds hz)
    hcomp).differentiableAt.exp

/-- Backward transport PDE `∂_t K_t(z) = ∑_i A_i(z) ∂_{z_i} K_t(z) + B(z) K_t(z)`. -/
theorem multitypeCharMultiplier_pde {K : ℕ} (G : MultitypeLinearRate K)
    {I : Set ℝ} (hI : IsOpen I) {U : Set (Fin K → ℝ)} (hU : IsOpen U)
    {Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)} {t : ℝ} {z : Fin K → ℝ}
    (h0I : (0 : ℝ) ∈ I) (htI : t ∈ I) (h0t : [[0, t]] ⊆ I) (hz : z ∈ U) (hΦ0 : Φ 0 z = z)
    (hΦd0 : ∀ i : Fin K, HasDerivAt (fun h ↦ Φ h z i) ((G.polyA i).eval z) 0)
    (hΦc1 : ContDiffOn ℝ 1 (Function.uncurry Φ) (I ×ˢ U))
    (hflow : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ u ∈ [[0, t]], Φ (u + h) z = Φ u (Φ h z)) :
    HasDerivAt (fun s ↦ multitypeCharMultiplier G.polyB Φ s z)
      ((∑ i : Fin K, (G.polyA i).eval z *
          fderiv ℝ (fun w ↦ multitypeCharMultiplier G.polyB Φ t w) z (Pi.single i 1)) +
        G.polyB.eval z * multitypeCharMultiplier G.polyB Φ t z) t := by
  have hcont : ContinuousOn (fun u ↦ Φ u z) I := hΦc1.continuousOn.comp
    (continuous_id.prodMk continuous_const).continuousOn fun u hu ↦ ⟨hu, hz⟩
  have hKt := hasDerivAt_multitypeCharMultiplier G.polyB hI htI h0t hcont
  have hl : HasDerivAt (fun h ↦ multitypeCharMultiplier G.polyB Φ (t + h) z)
      (G.polyB.eval (Φ t z) * multitypeCharMultiplier G.polyB Φ t z) 0 := by
    simpa [Function.comp_def] using
      (hKt.comp_of_eq 0 ((hasDerivAt_id 0).const_add t) (by simp)).congr_deriv (mul_one _)
  have hK0 : HasDerivAt (fun h ↦ multitypeCharMultiplier G.polyB Φ h z) (G.polyB.eval z) 0 := by
    simpa [hΦ0] using hasDerivAt_multitypeCharMultiplier G.polyB hI h0I (by simp [h0I]) hcont
  have hKdiff : DifferentiableAt ℝ (fun w ↦ multitypeCharMultiplier G.polyB Φ t w) (Φ 0 z) :=
    hΦ0.symm ▸ differentiableAt_multitypeCharMultiplier G.polyB hU hz
      (hΦc1.mono (prod_mono h0t Subset.rfl))
  have hKcomp := hKdiff.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr hΦd0)
  rw [hΦ0] at hKcomp
  have hr : HasDerivAt (fun h ↦ multitypeCharMultiplier G.polyB Φ h z *
        multitypeCharMultiplier G.polyB Φ t (Φ h z))
      (G.polyB.eval z * multitypeCharMultiplier G.polyB Φ t z + 1 * ∑ i : Fin K,
        (G.polyA i).eval z *
          fderiv ℝ (fun w ↦ multitypeCharMultiplier G.polyB Φ t w) z (Pi.single i 1)) 0 := by
    simpa [hΦ0] using hK0.fun_mul (hKcomp.congr_deriv (fderiv_comp_pi_single_sum _))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI 0 h0I
  have h0h : ∀ᶠ h in 𝓝 (0 : ℝ), [[0, h]] ⊆ I :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) fun h hh u hu ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hh ⊢
      rcases hh with ⟨hh1, hh2⟩
      rcases mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  obtain ⟨U₀, V₀, _, hV₀o, hU₀s, hV₀s, hUV⟩ := generalized_tube_lemma
    (isCompact_uIcc (a := 0) (b := t)) (isCompact_singleton (x := (0 : ℝ)))
    (hI.preimage (continuous_fst.add continuous_snd))
    fun p ⟨hp1, hp2⟩ ↦ by simpa [mem_singleton_iff.mp hp2] using h0t hp1
  have hht : ∀ᶠ h in 𝓝 (0 : ℝ), [[h, t + h]] ⊆ I :=
    Filter.mem_of_superset (hV₀o.mem_nhds (hV₀s rfl)) fun h hh u hu ↦ by
      have hu' : u - h ∈ [[0, t]] := mem_uIcc.mpr <| by
        rcases mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      simpa using hUV (⟨hU₀s hu', hh⟩ : (u - h, h) ∈ U₀ ×ˢ V₀)
  have heq : (fun h ↦ multitypeCharMultiplier G.polyB Φ (t + h) z) =ᶠ[𝓝 0]
      (fun h ↦ multitypeCharMultiplier G.polyB Φ h z *
        multitypeCharMultiplier G.polyB Φ t (Φ h z)) := by
    filter_upwards [hflow, h0h, hht] with h hh h1 h2
    exact multitypeCharMultiplier_add G.polyB (hcont.mono h1) (hcont.mono h2) hh
  exact hKt.congr_deriv (by linarith [hl.deriv.symm.trans (heq.deriv_eq ▸ hr.deriv)])

/-- **Multivariate composition-multiplier PDE theorem (`eq:multitype_pde`)**: for any `C¹`
(or differentiable at `Φ t z`) initial `F₀`, `F t z := K t z * F₀ (Φ t z)` solves the PDE. -/
theorem hasDerivAt_multitypeCmSolution_pde {K : ℕ} (G : MultitypeLinearRate K)
    {I : Set ℝ} (hI : IsOpen I) {U : Set (Fin K → ℝ)} (hU : IsOpen U)
    {Φ : ℝ → (Fin K → ℝ) → (Fin K → ℝ)} {F₀ : (Fin K → ℝ) → ℝ} {t : ℝ} {z : Fin K → ℝ}
    (h0I : (0 : ℝ) ∈ I) (htI : t ∈ I) (h0t : [[0, t]] ⊆ I) (hz : z ∈ U) (hΦ0 : Φ 0 z = z)
    (hΦdt : ∀ j : Fin K, HasDerivAt (fun s ↦ Φ s z j) ((G.polyA j).eval (Φ t z)) t)
    (hΦd0 : ∀ i : Fin K, HasDerivAt (fun h ↦ Φ h z i) ((G.polyA i).eval z) 0)
    (hΦc1 : ContDiffOn ℝ 1 (Function.uncurry Φ) (I ×ˢ U))
    (hflow : ∀ᶠ h in 𝓝 (0 : ℝ), ∀ u ∈ [[0, t]], Φ (u + h) z = Φ u (Φ h z))
    (hF₀ : DifferentiableAt ℝ F₀ (Φ t z)) :
    HasDerivAt (fun s ↦ multitypeCmSolution Φ (multitypeCharMultiplier G.polyB Φ) F₀ s z)
      ((∑ i : Fin K, (G.polyA i).eval z *
          fderiv ℝ (multitypeCmSolution Φ (multitypeCharMultiplier G.polyB Φ) F₀ t) z
            (Pi.single i 1)) +
        G.polyB.eval z * multitypeCmSolution Φ (multitypeCharMultiplier G.polyB Φ) F₀ t z) t := by
  let M := multitypeCharMultiplier G.polyB Φ
  have hΦ_diff : DifferentiableAt ℝ (Φ t) z :=
    ((hΦc1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun w hw ↦ ⟨htI, hw⟩).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hz)
  have hM_diff : DifferentiableAt ℝ (M t) z :=
    differentiableAt_multitypeCharMultiplier G.polyB hU hz (hΦc1.mono (prod_mono h0t Subset.rfl))
  have hFt := (multitypeCharMultiplier_pde G hI hU h0I htI h0t hz hΦ0 hΦd0 hΦc1 hflow).fun_mul
    (hF₀.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr fun j ↦
      hasDerivAt_multitypeCharFlow_backward_pde G hΦ0 hΦdt hΦd0
        (fun k ↦ (differentiableAt_pi.mp hΦ_diff) k)
        (hflow.mono fun h hh ↦ hh t right_mem_uIcc) j))
  have hFz_diff (i : Fin K) :
      fderiv ℝ (multitypeCmSolution Φ (multitypeCharMultiplier G.polyB Φ) F₀ t) z
        (Pi.single i 1) = fderiv ℝ (M t) z (Pi.single i 1) * F₀ (Φ t z) +
        M t z * fderiv ℝ F₀ (Φ t z) (fderiv ℝ (Φ t) z (Pi.single i 1)) := by
    have hmul : HasFDerivAt (fun w ↦ M t w * F₀ (Φ t w)) _ z :=
      hM_diff.hasFDerivAt.fun_mul (hF₀.hasFDerivAt.comp z hΦ_diff.hasFDerivAt)
    rw [show multitypeCmSolution Φ (multitypeCharMultiplier G.polyB Φ) F₀ t =
      fun w ↦ M t w * F₀ (Φ t w) from rfl, hmul.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      smul_eq_mul]; ring
  refine hFt.congr_deriv ?_
  have hvec : (fun j : Fin K ↦
      ∑ i : Fin K, (G.polyA i).eval z * fderiv ℝ (fun w ↦ Φ t w j) z (Pi.single i 1)) =
      ∑ i : Fin K, (G.polyA i).eval z • fderiv ℝ (Φ t) z (Pi.single i 1) := by
    ext j; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hj : fderiv ℝ (fun w ↦ Φ t w j) z =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j).comp
          (fderiv ℝ (Φ t) z) := by
      simpa [Function.comp_def] using
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) j).hasFDerivAt.comp z
          hΦ_diff.hasFDerivAt).fderiv
    have hj' := congrArg (fun L : (Fin K → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hj
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.proj_apply] at hj'
    exact congrArg ((G.polyA i).eval z * ·) hj'
  rw [hvec, map_sum]; simp_rw [map_smul, smul_eq_mul, hFz_diff, mul_add]
  dsimp only [M, Function.comp_apply]
  simp only [Finset.sum_add_distrib, Finset.mul_sum, multitypeCmSolution_def]
  rw [add_mul, Finset.sum_mul]
  simp only [mul_assoc, mul_left_comm, mul_comm]
  ring

/-- **Multivariate composition-multiplier uniqueness (`eq:multitype_pde`)**: any jointly
differentiable PDE solution `H` along characteristic `γ` satisfies
`H t z = exp(∫₀ᵗ B(γ(u)) du) * H 0 (γ t)`. -/
theorem multitypeCmSolution_unique_of_pde {K : ℕ} (G : MultitypeLinearRate K)
    {H : ℝ → (Fin K → ℝ) → ℝ} {γ : ℝ → (Fin K → ℝ)} {t : ℝ} {z : Fin K → ℝ} (hγ0 : γ 0 = z)
    (hγd : ∀ s ∈ [[0, t]], ∀ i : Fin K,
      HasDerivWithinAt (fun r ↦ γ r i) ((G.polyA i).eval (γ s)) [[0, t]] s)
    (hHdiff : ∀ s ∈ [[0, t]], DifferentiableAt ℝ (Function.uncurry H) (t - s, γ s))
    (hHpde : ∀ s ∈ [[0, t]], deriv (fun τ ↦ H τ (γ s)) (t - s) =
        (∑ i : Fin K, (G.polyA i).eval (γ s) *
            fderiv ℝ (fun w ↦ H (t - s) w) (γ s) (Pi.single i 1)) +
          G.polyB.eval (γ s) * H (t - s) (γ s)) :
    H t z = Real.exp (∫ u in (0 : ℝ)..t, G.polyB.eval (γ u)) * H 0 (γ t) := by
  let P : ℝ → ℝ := fun s ↦ H (t - s) (γ s)
  have hcontB : ContinuousOn (fun u ↦ -G.polyB.eval (γ u)) [[0, t]] :=
    ((mvPolynomial_contDiff_eval G.polyB).continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i s hs ↦ (hγd s hs i).continuousWithinAt)).neg
  have hPd : ∀ s ∈ [[0, t]], HasDerivWithinAt P ((-G.polyB.eval (γ s)) • P s) [[0, t]] s := by
    intro s hs; have hD := (hHdiff s hs).hasFDerivAt
    have hDf_t : fderiv ℝ (Function.uncurry H) (t - s, γ s) ((1 : ℝ), (0 : Fin K → ℝ)) =
        deriv (fun τ ↦ H τ (γ s)) (t - s) := by
      have harg := (hasDerivAt_id (t - s)).hasFDerivAt.prodMk (hasFDerivAt_const (γ s) (t - s))
      simpa [Function.comp_def] using (hD.comp_hasDerivAt (t - s) harg.hasDerivAt).deriv.symm
    have hDf_z : fderiv ℝ (Function.uncurry H) (t - s, γ s)
        ((0 : ℝ), fun i ↦ (G.polyA i).eval (γ s)) = ∑ i : Fin K, (G.polyA i).eval (γ s) *
          fderiv ℝ (fun w ↦ H (t - s) w) (γ s) (Pi.single i 1) := by
      have hw : HasFDerivAt (fun w : Fin K → ℝ ↦ H (t - s) w)
          ((fderiv ℝ (Function.uncurry H) (t - s, γ s)).comp
            ((0 : (Fin K → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin K → ℝ)))) (γ s) :=
        hD.comp (γ s) ((hasFDerivAt_const (t - s) (γ s)).prodMk (hasFDerivAt_id (γ s)))
      rw [← fderiv_comp_pi_single_sum (f := fun w ↦ H (t - s) w) (z := γ s)
        (fun i ↦ (G.polyA i).eval (γ s)), hw.fderiv]; rfl
    refine (hD.comp_hasDerivWithinAt s (((hasDerivWithinAt_id s [[0, t]]).const_sub t).prodMk
      (hasDerivWithinAt_pi.mpr fun i ↦ hγd s hs i))).congr_deriv ?_
    change fderiv ℝ (Function.uncurry H) (t - s, γ s)
      ((-1 : ℝ), fun i ↦ (G.polyA i).eval (γ s)) = (-G.polyB.eval (γ s)) • P s
    rw [show ((-1 : ℝ), fun i ↦ (G.polyA i).eval (γ s)) = (-1 : ℝ) • ((1 : ℝ), (0 : Fin K → ℝ)) +
          ((0 : ℝ), fun i ↦ (G.polyA i).eval (γ s)) by ext <;> simp,
      map_add, map_smul, hDf_t, hDf_z, hHpde s hs]
    dsimp [P]; ring
  have hsol := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul
    (convex_uIcc (0 : ℝ) t).ordConnected hcontB hPd left_mem_uIcc right_mem_uIcc
  simp only [P, sub_self, sub_zero, hγ0, smul_eq_mul, intervalIntegral.integral_neg] at hsol
  rw [hsol, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

end MultitypeCompositionMultiplier


end Papers.arxiv_2605_17186

end
