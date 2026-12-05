module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Hamblin, Victor Calo, Klaus
   Regenauer-Lieb, "Thermodynamic Invariants of Coupled Channels: A Many-Channel
   Tolman-Ehrenfest Effect", arXiv:2605.15653 (v1), https://arxiv.org/abs/2605.15653v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15653.Defs
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-!
# Variational Euler--Lagrange Derivation of MCTE

Formalizes the virtual-fluctuation multiplicative-energy characterization of SM S1 and the
constrained entropy functional Euler--Lagrange theorems of `main.tex:68` and SM S2 Eq. (S3).

## Main declarations
- `Papers.arxiv_2605_15653.virtual_fluctuation_mcte`: First-order stationarity of entropy
  subject to multiplicative effective-energy conservation forces $\zeta_a T_a = C$ (SM S1).
- `Papers.arxiv_2605_15653.lagrangianFunctional`: Constrained entropy functional
  $\mathcal{L}[e] = \int_B (s(e(x)) - \beta \sum_a \zeta_a(x) e_a(x))\, d\mu(x)$ (SM S2 Eq. (S3)).
- `Papers.arxiv_2605_15653.variational_eulerLagrange_mcte`: Almost-everywhere Euler--Lagrange
  stationarity $\partial s / \partial e_a = \beta \zeta_a$ and $\zeta_a T_a = \beta^{-1}$.
- `Papers.arxiv_2605_15653.variational_eulerLagrange_mcte_continuous`: Pointwise continuous
  specialization on an open domain $B \subseteq \mathbb{R}^m$.

## Source correspondence
- `main.tex:67-68`, SM S1 ("Multiplicative energy"): virtual-fluctuation proportionality.
- `main.tex:68`, SM S2 Eq. (S3): variational Euler--Lagrange equation.
-/

namespace Papers.arxiv_2605_15653

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped RealInnerProductSpace

/-- Virtual-fluctuation characterization of the multiplicative effective energy (SM S1): assuming
non-degenerate temperatures ($T_a \neq 0$) and at least one nonzero weight ($\zeta_b \neq 0$),
entropy stationarity ($\sum_a \delta E_a / T_a = 0$) holds for every energy fluctuation conserving
$E_{\mathrm{eff}}$ ($\sum_a \zeta_a \delta E_a = 0$) if and only if $\zeta_a T_a = C$ for a common
scalar $C$. -/
theorem virtual_fluctuation_mcte {n : ℕ} (ζ T : Fin n → ℝ)
    (hT : ∀ a, T a ≠ 0) (hζ : ∃ b, ζ b ≠ 0) :
    (∀ δE : Fin n → ℝ, (∑ a : Fin n, ζ a * δE a = 0) →
      ∑ a : Fin n, δE a / T a = 0) ↔
    ∃ C : ℝ, ∀ a : Fin n, ζ a * T a = C := by
  obtain ⟨b, hb⟩ := hζ
  constructor
  · intro hstat
    refine ⟨ζ b * T b, fun a ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; rfl
    · let δE : Fin n → ℝ := fun c ↦ if c = a then ζ b else if c = b then -ζ a else 0
      have hcons : ∑ c : Fin n, ζ c * δE c = 0 := by
        have hterm : ∀ c : Fin n, ζ c * δE c =
            (if c = a then ζ a * ζ b else 0) + (if c = b then -(ζ b * ζ a) else 0) := by
          intro c
          by_cases hca : c = a
          · subst hca; simp [δE, hab]
          · by_cases hcb : c = b
            · subst hcb; simp [δE, hca]
            · simp [δE, hca, hcb]
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
      have hent := hstat δE hcons
      have hterm2 : ∀ c : Fin n, δE c / T c =
          (if c = a then ζ b / T a else 0) + (if c = b then (-ζ a) / T b else 0) := by
        intro c
        by_cases hca : c = a
        · subst hca; simp [δE, hab]
        · by_cases hcb : c = b
          · subst hcb; simp [δE, hca]
          · simp [δE, hca, hcb]
      simp only [hterm2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        at hent
      have hTa : T a ≠ 0 := hT a
      have hTb : T b ≠ 0 := hT b
      field_simp at hent
      linarith
  · rintro ⟨C, hC⟩ δE hcons
    have hCne : C ≠ 0 := by
      rw [← hC b]
      exact mul_ne_zero hb (hT b)
    have hinv : ∀ a : Fin n, δE a / T a = (ζ a * δE a) / C := by
      intro a
      have hTa : T a ≠ 0 := hT a
      rw [div_eq_div_iff hTa hCne]
      calc δE a * C = δE a * (ζ a * T a) := by rw [hC a]
        _ = ζ a * δE a * T a := by ring
    simp only [hinv, ← Finset.sum_div, hcons, zero_div]

/-- Variational entropy functional $\mathcal{L}[e] = \int_B (s(e(x)) - \beta \sum_a \zeta_a(x)
e_a(x))\, d\mu(x)$ of `main.tex:68` and SM S2 Eq. (S3). -/
def lagrangianFunctional {X : Type*} [MeasureSpace X] {n : ℕ}
    (s : (Fin n → ℝ) → ℝ) (ζ : X → Fin n → ℝ) (β : ℝ) (B : Set X)
    (e : X → Fin n → ℝ) : ℝ :=
  ∫ x in B, (s (e x) - β * ∑ a : Fin n, ζ x a * e x a)

theorem lagrangianFunctional_def {X : Type*} [MeasureSpace X] {n : ℕ}
    (s : (Fin n → ℝ) → ℝ) (ζ : X → Fin n → ℝ) (β : ℝ) (B : Set X)
    (e : X → Fin n → ℝ) :
    lagrangianFunctional s ζ β B e =
      ∫ x in B, (s (e x) - β * ∑ a : Fin n, ζ x a * e x a) := by
  rw [lagrangianFunctional]

private lemma hasDerivAt_lagrangianFunctional_indicator {X : Type*} [MeasureSpace X] {n : ℕ}
    {s : (Fin n → ℝ) → ℝ} {ζ : X → Fin n → ℝ} {β : ℝ} {B A : Set X}
    {e : X → Fin n → ℝ} (a : Fin n) {M : ℝ} (hM : 0 ≤ M)
    (hs : ContDiff ℝ 1 s) (hB : MeasurableSet B) (hA : MeasurableSet A) (hAB : A ⊆ B)
    (hAfin : volume A < ⊤)
    (hL_int : IntegrableOn (fun x ↦ s (e x) - β * ∑ j : Fin n, ζ x j * e x j) B)
    (hζ_int : IntegrableOn (fun x ↦ ζ x a) A)
    (he_meas : AEStronglyMeasurable e (volume.restrict B))
    (he_bd : ∀ᵐ x ∂(volume.restrict A), ‖e x‖ ≤ M) :
    HasDerivAt
      (fun ε : ℝ ↦ lagrangianFunctional s ζ β B
        (fun x j ↦ e x j + ε * Set.indicator A (fun _ ↦ (Pi.single a (1 : ℝ) : Fin n → ℝ)) x j))
      (∫ x in A, (fderiv ℝ s (e x) (Pi.single a 1) - β * ζ x a)) 0 := by
  let η : X → Fin n → ℝ := Set.indicator A (fun _ ↦ (Pi.single a (1 : ℝ) : Fin n → ℝ))
  let L0 : X → ℝ := fun x ↦ s (e x) - β * ∑ j : Fin n, ζ x j * e x j
  have hs_diff : Differentiable ℝ s := hs.differentiable one_ne_zero
  have hs_cont : Continuous s := hs_diff.continuous
  have hdf_cont : Continuous (fderiv ℝ s) := hs.continuous_fderiv one_ne_zero
  have hcomp_bd : ∃ K : ℝ, 0 ≤ K ∧
      ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) (M + 1), ‖fderiv ℝ s y‖ ≤ K := by
    have hne : (Metric.closedBall (0 : Fin n → ℝ) (M + 1)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (by linarith)⟩
    obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (M + 1)).exists_isMaxOn hne
      hdf_cont.norm.continuousOn
    exact ⟨max ‖fderiv ℝ s y₀‖ 0, le_max_right _ _, fun y hy ↦ (hy₀ hy).trans (le_max_left _ _)⟩
  obtain ⟨K, hK0, hK⟩ := hcomp_bd
  have hs_bd : ∃ C : ℝ, ∀ y ∈ Metric.closedBall (0 : Fin n → ℝ) (M + 1), ‖s y‖ ≤ C := by
    have hne : (Metric.closedBall (0 : Fin n → ℝ) (M + 1)).Nonempty :=
      ⟨0, Metric.mem_closedBall_self (by linarith)⟩
    obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : Fin n → ℝ) (M + 1)).exists_isMaxOn hne
      hs_cont.norm.continuousOn
    exact ⟨‖s y₀‖, fun y hy ↦ hy₀ hy⟩
  obtain ⟨C, hC⟩ := hs_bd
  let μA : Measure X := volume.restrict A
  have : IsFiniteMeasure μA := ⟨by simpa [μA, Measure.restrict_apply_univ] using hAfin⟩
  have he_measA : AEStronglyMeasurable e μA :=
    he_meas.mono_measure (Measure.restrict_mono hAB le_rfl)
  let eₐ : Fin n → ℝ := Pi.single a 1
  have hsing_norm : ‖eₐ‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    by_cases hja : j = a <;> simp [eₐ, hja]
  have hF_meas : ∀ ε : ℝ, AEStronglyMeasurable (fun x ↦ s (e x + ε • eₐ)) μA :=
    fun ε ↦ hs_cont.comp_aestronglyMeasurable (he_measA.add aestronglyMeasurable_const)
  have hF_int : ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      Integrable (fun x ↦ s (e x + ε • eₐ)) μA := by
    intro ε hε
    have hε_lt : |ε| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hε
    refine Integrable.of_bound (hF_meas ε) C ?_
    filter_upwards [he_bd] with x hx
    apply hC
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm_smul : ‖ε • eₐ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      simpa using mul_le_mul hε_lt.le hsing_norm (norm_nonneg eₐ) zero_le_one
    exact (norm_add_le (e x) (ε • eₐ)).trans (add_le_add hx hnorm_smul)
  have hF'_meas : AEStronglyMeasurable (fun x ↦ fderiv ℝ s (e x) eₐ) μA := by
    have h1 : AEStronglyMeasurable (fun x ↦ fderiv ℝ s (e x)) μA :=
      hdf_cont.comp_aestronglyMeasurable he_measA
    exact (ContinuousLinearMap.apply ℝ ℝ eₐ).continuous.comp_aestronglyMeasurable h1
  have h_bound : ∀ᵐ x ∂μA, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      ‖fderiv ℝ s (e x + ε • eₐ) eₐ‖ ≤ K := by
    filter_upwards [he_bd] with x hx ε hε
    have hε_lt : |ε| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hε
    have hnorm_smul : ‖ε • eₐ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      simpa using mul_le_mul hε_lt.le hsing_norm (norm_nonneg eₐ) zero_le_one
    have hmem : e x + ε • eₐ ∈ Metric.closedBall 0 (M + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_add_le (e x) (ε • eₐ)).trans (add_le_add hx hnorm_smul)
    have hle : ‖fderiv ℝ s (e x + ε • eₐ) eₐ‖ ≤
        ‖fderiv ℝ s (e x + ε • eₐ)‖ * ‖eₐ‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hle2 : ‖fderiv ℝ s (e x + ε • eₐ)‖ * ‖eₐ‖ ≤ K * 1 :=
      mul_le_mul (hK _ hmem) hsing_norm (norm_nonneg eₐ) hK0
    exact hle.trans (hle2.trans (mul_one K).le)
  have h_diff : ∀ᵐ x ∂μA, ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      HasDerivAt (fun ε' : ℝ ↦ s (e x + ε' • eₐ))
        (fderiv ℝ s (e x + ε • eₐ) eₐ) ε := by
    filter_upwards with x ε _
    have hline : HasDerivAt (fun ε' : ℝ ↦ e x + ε' • eₐ) eₐ ε := by
      simpa using ((hasDerivAt_id ε).smul_const eₐ).const_add (e x)
    exact (hs_diff (e x + ε • eₐ)).hasFDerivAt.comp_hasDerivAt ε hline
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall hF_meas)
    (by simpa using hF_int 0 (Metric.mem_ball_self zero_lt_one))
    (by simpa using hF'_meas) h_bound (integrable_const K) h_diff
  have hs0_int : Integrable (fun x ↦ s (e x)) μA := by
    simpa using hF_int 0 (Metric.mem_ball_self zero_lt_one)
  have hF'_int : Integrable (fun x ↦ fderiv ℝ s (e x) eₐ) μA := by
    simpa using hdom.1
  have heq_lag : ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      lagrangianFunctional s ζ β B (fun x j ↦ e x j + ε * η x j) =
        (∫ x in B, L0 x) + (∫ x in A, s (e x + ε • eₐ)) -
          (∫ x in A, s (e x)) - ε * (β * ∫ x in A, ζ x a) := by
    intro ε hε
    have hpw : ∀ x : X,
        s (fun j ↦ e x j + ε * η x j) - β * ∑ j : Fin n, ζ x j * (e x j + ε * η x j) =
          L0 x + Set.indicator A (fun y ↦ (s (e y + ε • eₐ) - s (e y)) -
            ε * β * ζ y a) x := by
      intro x
      by_cases hx : x ∈ A
      · have he1 : (fun j ↦ e x j + ε * η x j) = e x + ε • eₐ := by
          ext j
          by_cases hja : j = a <;> simp [η, eₐ, hx, hja]
        have hsum1 : ∑ j : Fin n, ζ x j * (e x j + ε * η x j) =
            (∑ j : Fin n, ζ x j * e x j) + ε * ζ x a := by
          have hterm : ∀ j : Fin n,
              ζ x j * (e x j + ε * η x j) =
                ζ x j * e x j + (if j = a then ε * ζ x a else 0) := by
            intro j
            by_cases hja : j = a <;> simp [η, hx, hja, mul_add, mul_comm]
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [Set.indicator_of_mem hx, he1, hsum1]
        dsimp only [L0]
        ring
      · have he0 : ∀ j, e x j + ε * η x j = e x j := fun j ↦ by simp [η, hx]
        have he0' : (fun j ↦ e x j + ε * η x j) = e x := funext he0
        rw [Set.indicator_of_notMem hx, add_zero, he0']
        simp only [he0, L0]
    have hind_intA : IntegrableOn
        (fun y ↦ (s (e y + ε • eₐ) - s (e y)) - ε * β * ζ y a) A :=
      ((hF_int ε hε).sub hs0_int).sub (hζ_int.const_mul (ε * β))
    have hind_intB : IntegrableOn
        (Set.indicator A (fun y ↦ (s (e y + ε • eₐ) - s (e y)) -
          ε * β * ζ y a)) B := by
      rw [integrableOn_indicator_iff hA.nullMeasurableSet, Set.inter_eq_self_of_subset_left hAB]
      exact hind_intA
    rw [lagrangianFunctional_def]
    calc ∫ x in B, (s (fun j ↦ e x j + ε * η x j) -
            β * ∑ j : Fin n, ζ x j * (e x j + ε * η x j))
      _ = ∫ x in B, (L0 x + Set.indicator A
            (fun y ↦ (s (e y + ε • eₐ) - s (e y)) - ε * β * ζ y a) x) := by
          refine setIntegral_congr_fun hB fun x _ ↦ hpw x
      _ = (∫ x in B, L0 x) + ∫ x in B, Set.indicator A
            (fun y ↦ (s (e y + ε • eₐ) - s (e y)) - ε * β * ζ y a) x :=
          integral_add hL_int hind_intB
      _ = (∫ x in B, L0 x) + ∫ x in A,
            ((s (e x + ε • eₐ) - s (e x)) - ε * β * ζ x a) := by
          rw [setIntegral_indicator hA, Set.inter_comm B A, Set.inter_eq_self_of_subset_left hAB]
      _ = (∫ x in B, L0 x) + ((∫ x in A, (s (e x + ε • eₐ) - s (e x))) -
            ∫ x in A, ε * β * ζ x a) := by
          rw [integral_sub (f := fun x ↦ s (e x + ε • eₐ) - s (e x))
            (g := fun x ↦ ε * β * ζ x a) ((hF_int ε hε).sub hs0_int) (hζ_int.const_mul (ε * β))]
      _ = (∫ x in B, L0 x) + (∫ x in A, s (e x + ε • eₐ)) -
            (∫ x in A, s (e x)) - ε * (β * ∫ x in A, ζ x a) := by
          rw [integral_sub (f := fun x ↦ s (e x + ε • eₐ)) (g := fun x ↦ s (e x))
            (hF_int ε hε) hs0_int, integral_const_mul]
          ring
  have hlin : HasDerivAt
      (fun ε : ℝ ↦ (∫ x in B, L0 x) + (∫ x in A, s (e x + ε • eₐ)) -
        (∫ x in A, s (e x)) - ε * (β * ∫ x in A, ζ x a))
      ((∫ x in A, fderiv ℝ s (e x) eₐ) - 1 * (β * ∫ x in A, ζ x a)) 0 := by
    have hd := ((hdom.2.const_add (∫ x in B, L0 x)).sub_const (∫ x in A, s (e x))).sub
      ((hasDerivAt_id (0 : ℝ)).mul_const (β * ∫ x in A, ζ x a))
    dsimp only [μA] at hd
    simpa only [zero_smul, add_zero] using
      (show HasDerivAt
        (fun ε : ℝ ↦ (∫ x in B, L0 x) + (∫ x in A, s (e x + ε • eₐ)) -
          (∫ x in A, s (e x)) - ε * (β * ∫ x in A, ζ x a))
        ((∫ x in A, fderiv ℝ s (e x + (0 : ℝ) • eₐ) eₐ) - 1 * (β * ∫ x in A, ζ x a)) 0 from hd)
  have hval : (∫ x in A, fderiv ℝ s (e x) eₐ) - 1 * (β * ∫ x in A, ζ x a) =
      ∫ x in A, (fderiv ℝ s (e x) (Pi.single a 1) - β * ζ x a) := by
    dsimp only [eₐ]
    rw [one_mul, ← integral_const_mul,
      ← integral_sub (by simpa [eₐ] using hF'_int) (hζ_int.const_mul β)]
  rw [hval] at hlin
  exact hlin.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 zero_lt_one) heq_lag)

/-- Variational Euler--Lagrange theorem for the MCTE functional (SM S2 Eq. (S3), `main.tex:68`):
stationarity under bounded measurable finite-measure-supported variations inside `B` implies
$\partial s / \partial e_a = \beta \zeta_a$ almost everywhere on `B`, hence
$\zeta_a T_a = \beta^{-1}$ whenever $\zeta_a \neq 0$ and $\beta \neq 0$. -/
theorem variational_eulerLagrange_mcte {X : Type*} [MeasureSpace X] {n : ℕ}
    {s : (Fin n → ℝ) → ℝ} {ζ : X → Fin n → ℝ} {β : ℝ} {B : Set X} {e : X → Fin n → ℝ}
    (hβ : β ≠ 0) (hs : ContDiff ℝ 1 s) (hB : MeasurableSet B)
    (hse_int : IntegrableOn (fun x ↦ s (e x)) B)
    (hζ_int : ∀ a : Fin n, IntegrableOn (fun x ↦ ζ x a) B)
    (hζe_int : IntegrableOn (fun x ↦ ∑ a : Fin n, ζ x a * e x a) B)
    (he_meas : AEStronglyMeasurable e (volume.restrict B))
    (hds_int : ∀ a : Fin n, IntegrableOn (fun x ↦ fderiv ℝ s (e x) (Pi.single a 1)) B)
    (hstat : ∀ η : X → Fin n → ℝ, Measurable η → (∃ C : ℝ, ∀ x, ‖η x‖ ≤ C) →
      (∃ A ⊆ B, MeasurableSet A ∧ volume A < ⊤ ∧ ∀ x, x ∉ A → η x = 0) →
      HasDerivAt
        (fun ε ↦ lagrangianFunctional s ζ β B (fun x j ↦ e x j + ε * η x j)) 0 0) :
    (∀ a : Fin n,
      ∀ᵐ x ∂(volume.restrict B), fderiv ℝ s (e x) (Pi.single a 1) = β * ζ x a) ∧
    (∀ a : Fin n, ∀ᵐ x ∂(volume.restrict B),
      ζ x a ≠ 0 →
        fderiv ℝ s (e x) (Pi.single a 1) ≠ 0 ∧
        ζ x a * (fderiv ℝ s (e x) (Pi.single a 1))⁻¹ = β⁻¹) := by
  have hL_int : IntegrableOn (fun x ↦ s (e x) - β * ∑ j : Fin n, ζ x j * e x j) B :=
    hse_int.sub (hζe_int.const_mul β)
  let e' : X → Fin n → ℝ := he_meas.mk e
  have he_eq : e =ᵐ[volume.restrict B] e' := he_meas.ae_eq_mk
  have he'_meas : Measurable e' := he_meas.stronglyMeasurable_mk.measurable
  have hae : ∀ a : Fin n,
      ∀ᵐ x ∂(volume.restrict B), fderiv ℝ s (e x) (Pi.single a 1) = β * ζ x a := by
    intro a
    let f : X → ℝ := fun x ↦ fderiv ℝ s (e x) (Pi.single a 1) - β * ζ x a
    have hf_int : Integrable f (volume.restrict B) := (hds_int a).sub ((hζ_int a).const_mul β)
    suffices hf0 : f =ᵐ[volume.restrict B] 0 by
      filter_upwards [hf0] with x hx
      exact sub_eq_zero.mp hx
    refine hf_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun S' hS'm hS'fin ↦ ?_
    let A : Set X := S' ∩ B
    have hAm : MeasurableSet A := hS'm.inter hB
    have hAB : A ⊆ B := Set.inter_subset_right
    have hAfin : volume A < ⊤ := by
      simpa [A, Measure.restrict_apply hS'm] using hS'fin
    let t : ℕ → Set X := fun M ↦ A ∩ {x : X | ‖e' x‖ ≤ (M : ℝ)}
    have htm : ∀ M : ℕ, MeasurableSet (t M) := fun M ↦
      hAm.inter (measurableSet_le he'_meas.norm measurable_const)
    have ht_mono : Monotone t := fun M₁ M₂ hM x hx ↦ by
      simp only [t, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨hx.1, hx.2.trans (Nat.cast_le.mpr hM)⟩
    have ht_union : ⋃ M : ℕ, t M = A := by
      ext x
      simp only [Set.mem_iUnion, t, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨M, hxA, _⟩; exact hxA
      · intro hxA
        obtain ⟨M, hM⟩ := exists_nat_ge ‖e' x‖
        exact ⟨M, hxA, hM⟩
    have ht_int_zero : ∀ M : ℕ, ∫ x in t M, f x = 0 := by
      intro M
      have htB : t M ⊆ B := (Set.inter_subset_left).trans hAB
      have ht_fin : volume (t M) < ⊤ := (measure_mono Set.inter_subset_left).trans_lt hAfin
      have he_bd : ∀ᵐ x ∂(volume.restrict (t M)), ‖e x‖ ≤ (M : ℝ) := by
        have he_eqM : e =ᵐ[volume.restrict (t M)] e' :=
          ae_mono (Measure.restrict_mono htB le_rfl) he_eq
        filter_upwards [he_eqM, ae_restrict_mem (htm M)] with x hxe hxt
        rw [hxe]
        exact hxt.2
      have hd1 := hasDerivAt_lagrangianFunctional_indicator a (Nat.cast_nonneg M) hs hB (htm M)
        htB ht_fin hL_int ((hζ_int a).mono_set htB) he_meas he_bd
      let η : X → Fin n → ℝ := Set.indicator (t M) (fun _ ↦ Pi.single a (1 : ℝ))
      have hη_meas : Measurable η := measurable_const.indicator (htm M)
      have hη_bd : ∃ C : ℝ, ∀ x, ‖η x‖ ≤ C := by
        refine ⟨1, fun x ↦ ?_⟩
        by_cases hx : x ∈ t M
        · dsimp only [η]
          rw [Set.indicator_of_mem hx, pi_norm_le_iff_of_nonneg zero_le_one]
          intro j; by_cases hja : j = a <;> simp [hja]
        · simp [η, hx]
      have hd2 := hstat η hη_meas hη_bd
        ⟨t M, htB, htm M, ht_fin, fun x hx ↦ Set.indicator_of_notMem hx _⟩
      exact hd1.unique hd2
    have htend : Filter.Tendsto (fun M : ℕ ↦ ∫ x in t M, f x) Filter.atTop (𝓝 (∫ x in A, f x)) := by
      rw [← ht_union]
      exact tendsto_setIntegral_of_monotone htm ht_mono
        (hf_int.mono_measure (Measure.restrict_mono (ht_union.symm ▸ hAB) le_rfl))
    simp_rw [ht_int_zero] at htend
    have hA_zero : ∫ x in A, f x = 0 := (tendsto_const_nhds_iff.mp htend).symm
    have hS'_eq : ∫ x in S', f x ∂(volume.restrict B) = ∫ x in A, f x := by
      rw [Measure.restrict_restrict hS'm]
    rw [hS'_eq, hA_zero]
  refine ⟨hae, fun a ↦ ?_⟩
  filter_upwards [hae a] with x hx hζne
  refine ⟨?_, ?_⟩
  · rw [hx]
    exact mul_ne_zero hβ hζne
  · rw [hx, mul_inv, mul_comm β⁻¹, ← mul_assoc, mul_inv_cancel₀ hζne, one_mul]

/-- Pointwise continuous variational Euler--Lagrange theorem on an open set `B` in
`EuclideanSpace ℝ (Fin m)`: $\partial s / \partial e_a = \beta \zeta_a$ everywhere on `B`. -/
theorem variational_eulerLagrange_mcte_continuous {m n : ℕ}
    {s : (Fin n → ℝ) → ℝ} {ζ : EuclideanSpace ℝ (Fin m) → Fin n → ℝ}
    {β : ℝ} {B : Set (EuclideanSpace ℝ (Fin m))}
    {e : EuclideanSpace ℝ (Fin m) → Fin n → ℝ}
    (hβ : β ≠ 0) (hs : ContDiff ℝ 1 s) (hB : IsOpen B)
    (he_cont : ContinuousOn e B) (hζ_cont : ContinuousOn ζ B)
    (hL_int : IntegrableOn (fun x ↦ s (e x) - β * ∑ a : Fin n, ζ x a * e x a) B)
    (hstat : ∀ η : EuclideanSpace ℝ (Fin m) → Fin n → ℝ, Measurable η →
      (∃ C : ℝ, ∀ x, ‖η x‖ ≤ C) →
      (∃ A ⊆ B, MeasurableSet A ∧ volume A < ⊤ ∧ ∀ x, x ∉ A → η x = 0) →
      HasDerivAt
        (fun ε ↦ lagrangianFunctional s ζ β B (fun x j ↦ e x j + ε * η x j)) 0 0) :
    (∀ x ∈ B, ∀ a : Fin n, fderiv ℝ s (e x) (Pi.single a 1) = β * ζ x a) ∧
    (∀ x ∈ B, ∀ a : Fin n, ζ x a ≠ 0 →
      fderiv ℝ s (e x) (Pi.single a 1) ≠ 0 ∧
      ζ x a * (fderiv ℝ s (e x) (Pi.single a 1))⁻¹ = β⁻¹) := by
  have hdf_cont : Continuous (fderiv ℝ s) := hs.continuous_fderiv one_ne_zero
  have hpw : ∀ x ∈ B, ∀ a : Fin n, fderiv ℝ s (e x) (Pi.single a 1) = β * ζ x a := by
    intro x₀ hx₀ a
    let f : EuclideanSpace ℝ (Fin m) → ℝ := fun x ↦
      fderiv ℝ s (e x) (Pi.single a 1) - β * ζ x a
    have hf_cont : ContinuousOn f B := by
      have h1 : ContinuousOn (fun x ↦ fderiv ℝ s (e x) (Pi.single a 1)) B :=
        (ContinuousLinearMap.apply ℝ ℝ
          (Pi.single a (1 : ℝ) : Fin n → ℝ)).continuous.comp_continuousOn
          (hdf_cont.comp_continuousOn he_cont)
      have h2 : ContinuousOn (fun x ↦ β * ζ x a) B :=
        continuousOn_const.mul ((continuous_apply a).comp_continuousOn hζ_cont)
      exact h1.sub h2
    by_contra hne
    have hfx₀_ne : f x₀ ≠ 0 := sub_ne_zero.mpr hne
    have hf_at : ContinuousAt f x₀ := hf_cont.continuousAt (hB.mem_nhds hx₀)
    obtain ⟨r₁, hr₁, hball_B⟩ := Metric.isOpen_iff.mp hB x₀ hx₀
    have hsub : ∀ r : ℝ, 0 < r → r ≤ r₁ / 2 →
        Metric.closedBall x₀ r ⊆ B := by
      intro r _ hrr₁ x hx
      apply hball_B
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith))
    have hsign : ∃ r > 0, Metric.closedBall x₀ r ⊆ B ∧
        (∀ x ∈ Metric.ball x₀ r, 0 < f x ∨ f x < 0) := by
      rcases lt_or_gt_of_ne hfx₀_ne with hneg | hpos
      · obtain ⟨r₂, hr₂, hball_neg⟩ := Metric.mem_nhds_iff.mp
          (hf_at.preimage_mem_nhds (Iio_mem_nhds hneg))
        refine ⟨min (r₁ / 2) r₂, lt_min (half_pos hr₁) hr₂,
          hsub _ (lt_min (half_pos hr₁) hr₂) (min_le_left _ _), fun x hx ↦ Or.inr ?_⟩
        exact hball_neg (Metric.ball_subset_ball (min_le_right _ _) hx)
      · obtain ⟨r₂, hr₂, hball_pos⟩ := Metric.mem_nhds_iff.mp
          (hf_at.preimage_mem_nhds (Ioi_mem_nhds hpos))
        refine ⟨min (r₁ / 2) r₂, lt_min (half_pos hr₁) hr₂,
          hsub _ (lt_min (half_pos hr₁) hr₂) (min_le_left _ _), fun x hx ↦ Or.inl ?_⟩
        exact hball_pos (Metric.ball_subset_ball (min_le_right _ _) hx)
    obtain ⟨r, hr, hcl_B, _⟩ := hsign
    let A : Set (EuclideanSpace ℝ (Fin m)) := Metric.ball x₀ r
    have hA_meas : MeasurableSet A := measurableSet_ball
    have hAB : A ⊆ B := Metric.ball_subset_closedBall.trans hcl_B
    have he_bd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ A, ‖e x‖ ≤ M := by
      obtain ⟨y, _, hy⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
        ⟨x₀, Metric.mem_closedBall_self hr.le⟩
        (he_cont.mono hcl_B).norm
      exact ⟨max ‖e y‖ 0, le_max_right _ _, fun x hx ↦
        (hy (Metric.ball_subset_closedBall hx)).trans (le_max_left _ _)⟩
    obtain ⟨M, hM0, he_bdM⟩ := he_bd
    have hζ_intA : IntegrableOn (fun x ↦ ζ x a) A :=
      (((continuous_apply a).comp_continuousOn hζ_cont).mono hcl_B).integrableOn_compact
        (isCompact_closedBall x₀ r) |>.mono_set Metric.ball_subset_closedBall
    have hf_intA : IntegrableOn f A :=
      ((hf_cont.mono hcl_B).integrableOn_compact (isCompact_closedBall x₀ r)).mono_set
        Metric.ball_subset_closedBall
    rcases lt_or_gt_of_ne hfx₀_ne with hneg | hpos
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        (hf_at.preimage_mem_nhds (Iio_mem_nhds (by linarith : f x₀ < f x₀ / 2)))
      let A' := Metric.ball x₀ (min r δ)
      have hA'm : MeasurableSet A' := measurableSet_ball
      have hA'A : A' ⊆ A := Metric.ball_subset_ball (min_le_left _ _)
      have hA'B : A' ⊆ B := hA'A.trans hAB
      have hA'fin : volume A' < ⊤ :=
        (measure_mono Metric.ball_subset_closedBall).trans_lt
          (isCompact_closedBall x₀ (min r δ)).measure_lt_top
      have hd1' := hasDerivAt_lagrangianFunctional_indicator a hM0 hs hB.measurableSet hA'm hA'B
        hA'fin hL_int (hζ_intA.mono_set hA'A) (he_cont.aestronglyMeasurable hB.measurableSet)
        (by filter_upwards [ae_restrict_mem hA'm] with x hx; exact he_bdM x (hA'A hx))
      let η' : EuclideanSpace ℝ (Fin m) → Fin n → ℝ :=
        Set.indicator A' (fun _ ↦ Pi.single a (1 : ℝ))
      have hη'_meas : Measurable η' := measurable_const.indicator hA'm
      have hη'_bd : ∃ C : ℝ, ∀ x, ‖η' x‖ ≤ C := by
        refine ⟨1, fun x ↦ ?_⟩
        by_cases hx : x ∈ A'
        · dsimp only [η']
          rw [Set.indicator_of_mem hx, pi_norm_le_iff_of_nonneg zero_le_one]
          intro j; by_cases hja : j = a <;> simp [hja]
        · simp [η', hx]
      have hd2' := hstat η' hη'_meas hη'_bd
        ⟨A', hA'B, hA'm, hA'fin, fun x hx ↦ Set.indicator_of_notMem hx _⟩
      have hint'_zero : ∫ x in A', f x = 0 := hd1'.unique hd2'
      have hf_neg_int : Integrable (fun x ↦ -f x) (volume.restrict A') :=
        (hf_intA.mono_set hA'A).neg
      have hneg_pos : 0 < ∫ x in A', (-f x) := by
        have hnonneg : ∀ᵐ x ∂(volume.restrict A'), 0 ≤ -f x := by
          filter_upwards [ae_restrict_mem hA'm] with x hx
          have hmem : x ∈ Metric.ball x₀ δ := Metric.ball_subset_ball (min_le_right _ _) hx
          have hfx : f x < f x₀ / 2 := hball hmem
          linarith
        rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hf_neg_int]
        have hsupp : A' ⊆ Function.support (fun x ↦ -f x) ∩ A' := by
          intro x hx
          have hfx : f x < f x₀ / 2 := hball (Metric.ball_subset_ball (min_le_right _ _) hx)
          exact ⟨Function.mem_support.mpr (by linarith), hx⟩
        exact (Metric.measure_ball_pos volume x₀ (lt_min hr hδ)).trans_le (measure_mono hsupp)
      rw [integral_neg, hint'_zero, neg_zero] at hneg_pos
      exact lt_irrefl 0 hneg_pos
    · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
        (hf_at.preimage_mem_nhds (Ioi_mem_nhds (by linarith : f x₀ / 2 < f x₀)))
      let A' := Metric.ball x₀ (min r δ)
      have hA'm : MeasurableSet A' := measurableSet_ball
      have hA'A : A' ⊆ A := Metric.ball_subset_ball (min_le_left _ _)
      have hA'B : A' ⊆ B := hA'A.trans hAB
      have hA'fin : volume A' < ⊤ :=
        (measure_mono Metric.ball_subset_closedBall).trans_lt
          (isCompact_closedBall x₀ (min r δ)).measure_lt_top
      have hd1' := hasDerivAt_lagrangianFunctional_indicator a hM0 hs hB.measurableSet hA'm hA'B
        hA'fin hL_int (hζ_intA.mono_set hA'A) (he_cont.aestronglyMeasurable hB.measurableSet)
        (by filter_upwards [ae_restrict_mem hA'm] with x hx; exact he_bdM x (hA'A hx))
      let η' : EuclideanSpace ℝ (Fin m) → Fin n → ℝ :=
        Set.indicator A' (fun _ ↦ Pi.single a (1 : ℝ))
      have hη'_meas : Measurable η' := measurable_const.indicator hA'm
      have hη'_bd : ∃ C : ℝ, ∀ x, ‖η' x‖ ≤ C := by
        refine ⟨1, fun x ↦ ?_⟩
        by_cases hx : x ∈ A'
        · dsimp only [η']
          rw [Set.indicator_of_mem hx, pi_norm_le_iff_of_nonneg zero_le_one]
          intro j; by_cases hja : j = a <;> simp [hja]
        · simp [η', hx]
      have hd2' := hstat η' hη'_meas hη'_bd
        ⟨A', hA'B, hA'm, hA'fin, fun x hx ↦ Set.indicator_of_notMem hx _⟩
      have hint'_zero : ∫ x in A', f x = 0 := hd1'.unique hd2'
      have hpos_int : 0 < ∫ x in A', f x := by
        have hnonneg : ∀ᵐ x ∂(volume.restrict A'), 0 ≤ f x := by
          filter_upwards [ae_restrict_mem hA'm] with x hx
          have hfx : f x₀ / 2 < f x := hball (Metric.ball_subset_ball (min_le_right _ _) hx)
          linarith
        rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg (hf_intA.mono_set hA'A)]
        have hsupp : A' ⊆ Function.support f ∩ A' := by
          intro x hx
          have hfx : f x₀ / 2 < f x := hball (Metric.ball_subset_ball (min_le_right _ _) hx)
          exact ⟨Function.mem_support.mpr (by linarith), hx⟩
        exact (Metric.measure_ball_pos volume x₀ (lt_min hr hδ)).trans_le (measure_mono hsupp)
      rw [hint'_zero] at hpos_int
      exact lt_irrefl 0 hpos_int
  refine ⟨hpw, fun x hx a hζne ↦ ?_⟩
  have hx' := hpw x hx a
  refine ⟨?_, ?_⟩
  · rw [hx']
    exact mul_ne_zero hβ hζne
  · rw [hx', mul_inv, mul_comm β⁻¹, ← mul_assoc, mul_inv_cancel₀ hζne, one_mul]

end

end

end Papers.arxiv_2605_15653
