module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Chapman, Akshat Mudgal, "Counting
   solutions to the quadratic determinant equation", arXiv:2605.15434,
   https://arxiv.org/abs/2605.15434. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15434.LocalDensities

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Archimedean Density Decomposition and Lipschitz Shift Estimates

This module establishes the 16-orthant decomposition of $[-1, 1]^4$ proving existence and symmetry
of the full Archimedean density $\sigma_\infty(\lambda) = 4 J(\lambda) + 4 J(-\lambda) +
8 K(\lambda)$, together with the $O(\eta (\log(2/\eta))^2)$ modulus of continuity and the discrete
Lipschitz shift estimates for $J(\lambda)$, $K(\lambda)$, and $\sigma_\infty(\lambda)$ in Chapman
and Mudgal's paper *Counting solutions to the quadratic determinant equation*
(`arXiv:2605.15434v1`),
under standard Lean axioms.

## Main declarations

- `sigmaInfApprox_eq`, `tendsto_sigmaInfApprox_formula`, `sigmaInf_eq`, `tendsto_sigmaInfApprox`:
  exact 16-orthant decomposition of $\sigma_{\infty,\eta}(\lambda)$ and convergence to
  $\sigma_\infty(\lambda) = 4 J(\lambda) + 4 J(-\lambda) + 8 K(\lambda)$.
- `sigmaInf_neg`, `sigmaInf_eq_four_add_eight`, `sigmaInf_eq_zero_of_two_le`, `sigmaInf_nonneg`,
  `sigmaInf_le_fortyeight`: even symmetry, simplified formula $\sigma_\infty(\lambda) =
  4 J(\lambda) + 8 K(\lambda)$ for $\lambda \ge 0$, support bound, nonnegativity, and uniform
  upper bound $\sigma_\infty(\lambda) \le 48$.
- `abs_addRealDensity_sub_le`, `abs_diffRealDensity_sub_le`, `abs_sigmaInf_sub_le`:
  $O(\eta (\log(2/\eta))^2)$ modulus-of-continuity bounds for $J$, $K$, and $\sigma_\infty$.
- `abs_addRealDensity_shift_le`, `abs_sigmaInf_sub_le_of_real`, `addRealDensity_shift_bound`,
  `sigmaInf_shift_bound`: real-shift and integer-shift bounds of order
  $O(|\Delta| (\log N)^2 N^{-2})$ for $N \ge 2$.

## Source correspondence

Corresponds to `QuadraticDeterminantPaper_arXiv.tex`
(`arXiv:2605.15434v1`):

- Section 1 (`\ref{prop1.5}`) & Section 5.4: `sigmaInfApprox_eq`,
  `tendsto_sigmaInfApprox_formula`, `sigmaInf_eq`, `tendsto_sigmaInfApprox`, `sigmaInf_neg`,
  `sigmaInf_eq_four_add_eight`, `sigmaInf_eq_zero_of_two_le`, `sigmaInf_nonneg`,
  `sigmaInf_le_fortyeight`.
- Section 7 (`\ref{lem7.1}`): `abs_addRealDensity_sub_le`, `abs_diffRealDensity_sub_le`,
  `abs_sigmaInf_sub_le`, `abs_addRealDensity_shift_le`, `abs_sigmaInf_sub_le_of_real`,
  `addRealDensity_shift_bound`, `sigmaInf_shift_bound`.
-/

public section

namespace Papers.arxiv_2605_15434

open MeasureTheory Set Filter
open scoped Topology

/-! ### Section 5.4: 16-Orthant Decomposition and Existence of $\sigma_\infty(\lambda)$ -/

section SigmaInfDecomposition

private lemma measurableSet_quad_det_strip (a b lam eta : ℝ) :
    MeasurableSet {x : Fin 4 → ℝ | |a * x 0 * x 3 + b * x 1 * x 2 - lam| < eta} :=
  measurableSet_lt (continuous_abs.measurable.comp
    (((((measurable_const.mul (measurable_pi_apply 0)).mul (measurable_pi_apply 3)).add
      ((measurable_const.mul (measurable_pi_apply 1)).mul (measurable_pi_apply 2))).sub
      measurable_const))) measurable_const

private lemma setIntegral_pi_fin_succ {n : ℕ} (S : Fin (n + 1) → Set ℝ)
    {g : (Fin (n + 1) → ℝ) → ℝ} (hg : IntegrableOn g (Set.pi Set.univ S)) :
    ∫ x in Set.pi Set.univ S, g x =
      ∫ x₀ in S 0, ∫ y in Set.pi Set.univ (fun i : Fin n ↦ S i.succ), g (Fin.cons x₀ y) := by
  let μ : Fin (n + 1) → Measure ℝ := fun i ↦ volume.restrict (S i)
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have hmp := (measurePreserving_piFinSuccAbove μ 0).symm
  have hcomp_int : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ g (e p))
      ((volume.restrict (S 0)).prod (Measure.pi fun i : Fin n ↦ volume.restrict (S i.succ))) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (by rwa [IntegrableOn, MeasureTheory.volume_pi,
        Measure.restrict_pi_pi (fun _ ↦ volume) S] at hg)
  have he_eq : ∀ (x₀ : ℝ) (y : Fin n → ℝ), e (x₀, y) = Fin.cons x₀ y := fun x₀ y ↦ by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi (fun _ ↦ volume) S, ← hmp.integral_comp']
  dsimp only [μ]
  simp_rw [Fin.succAbove_zero]
  rw [integral_prod (fun p ↦ g (e p)) hcomp_int]
  simp_rw [he_eq, MeasureTheory.volume_pi,
    Measure.restrict_pi_pi (fun _ ↦ volume) (fun i : Fin n ↦ S i.succ)]

private lemma setIntegral_pi_four_box (S : Fin 4 → Set ℝ)
    {f : (Fin 4 → ℝ) → ℝ} (hf : IntegrableOn f (Set.pi Set.univ S)) :
    ∫ x in Set.pi Set.univ S, f x =
      ∫ x₀ in S 0, ∫ x₁ in S 1, ∫ x₂ in S 2, ∫ x₃ in S 3, f ![x₀, x₁, x₂, x₃] := by
  have step : ∀ (m : ℕ) (T : Fin (m + 1) → Set ℝ) (g : (Fin (m + 1) → ℝ) → ℝ),
      IntegrableOn g (Set.pi Set.univ T) →
      ∀ᵐ x₀ ∂(volume.restrict (T 0)),
        IntegrableOn (fun y : Fin m → ℝ ↦ g (Fin.cons x₀ y))
          (Set.pi Set.univ fun i : Fin m ↦ T i.succ) := fun m T g hg ↦ by
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
    have hmp := (measurePreserving_piFinSuccAbove (fun i ↦ volume.restrict (T i)) 0).symm
    refine ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
      (by rwa [IntegrableOn, MeasureTheory.volume_pi,
        Measure.restrict_pi_pi (fun _ ↦ volume) T] at hg)).prod_right_ae.mono
      fun x₀ hx₀ ↦ ?_
    rw [IntegrableOn, MeasureTheory.volume_pi,
      Measure.restrict_pi_pi (fun _ ↦ volume) (fun i : Fin m ↦ T i.succ)]
    exact hx₀.congr (ae_of_all _ fun y ↦ congr_arg g (by ext i; refine Fin.cases ?_ ?_ i <;> simp))
  rw [setIntegral_pi_fin_succ S hf]
  refine integral_congr_ae ((step 3 S f hf).mono fun x₀ hx₀ ↦ ?_)
  dsimp only; rw [setIntegral_pi_fin_succ _ hx₀]
  refine integral_congr_ae ((step 2 _ _ hx₀).mono fun x₁ hx₁ ↦ ?_)
  dsimp only; rw [setIntegral_pi_fin_succ _ hx₁]
  refine integral_congr_ae ((step 1 _ _ hx₁).mono fun x₂ hx₂ ↦ ?_)
  dsimp only; rw [setIntegral_pi_fin_succ _ hx₂]
  refine integral_congr_ae (ae_of_all _ fun x₃ ↦ ?_)
  dsimp only
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi (fun _ ↦ volume),
    Measure.pi_of_empty _ finZeroElim, integral_dirac]
  have hvec : Fin.cons x₀ (Fin.cons x₁ (Fin.cons x₂ (Fin.cons x₃ finZeroElim))) =
      ![x₀, x₁, x₂, x₃] := by ext i; fin_cases i <;> rfl
  rw [hvec]

private lemma integrableOn_indicator_box {P : (Fin 4 → ℝ) → Prop} [DecidablePred P]
    (hP : MeasurableSet {x : Fin 4 → ℝ | P x}) (S : Fin 4 → Set ℝ)
    (hS_fin : ∀ i, volume (S i) < ⊤) :
    IntegrableOn (fun x : Fin 4 → ℝ ↦ if P x then (1 : ℝ) else 0) (Set.pi Set.univ S) :=
  IntegrableOn.of_bound
    (by rw [MeasureTheory.volume_pi, Measure.pi_pi]; exact ENNReal.prod_lt_top fun i _ ↦ hS_fin i)
    (Measurable.ite hP measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; split_ifs <;> norm_num)

private lemma setIntegral_pi_four_ite (S : Fin 4 → Set ℝ)
    (P : ℝ → ℝ → ℝ → ℝ → Prop) [∀ x₀ x₁ x₂ x₃, Decidable (P x₀ x₁ x₂ x₃)]
    (hP : MeasurableSet {x : Fin 4 → ℝ | P (x 0) (x 1) (x 2) (x 3)})
    (hS_fin : ∀ i, volume (S i) < ⊤) :
    (∫ x in Set.pi Set.univ S, if P (x 0) (x 1) (x 2) (x 3) then (1 : ℝ) else 0) =
      ∫ x₀ in S 0, ∫ x₁ in S 1, ∫ x₂ in S 2, ∫ x₃ in S 3,
        if P x₀ x₁ x₂ x₃ then (1 : ℝ) else 0 :=
  setIntegral_pi_four_box S (integrableOn_indicator_box hP S hS_fin)

private def orthantInterval (b : Bool) : Set ℝ :=
  if b then Set.Ioo (0 : ℝ) 1 else Set.Ioo (-1 : ℝ) 0

private def orthantSign (b : Bool) : ℝ := if b then 1 else -1

private def orthantSide (s : Bool × Bool × Bool × Bool) : Fin 4 → Bool :=
  ![s.1, s.2.1, s.2.2.1, s.2.2.2]

private lemma integral_orthantInterval (b : Bool) (g : ℝ → ℝ) :
    (∫ u in orthantInterval b, g u) = ∫ u in Set.Ioo (0 : ℝ) 1, g (orthantSign b * u) := by
  cases b
  · simp only [orthantInterval, orthantSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    simp
  · simp [orthantInterval, orthantSign]

private lemma orthant_integral_eval (lam eta : ℝ) (s : Bool × Bool × Bool × Bool) :
    (2 * eta)⁻¹ * (∫ x in Set.pi Set.univ (fun i ↦ orthantInterval (orthantSide s i)),
      if |x 0 * x 3 - x 1 * x 2 - lam| < eta then (1 : ℝ) else 0) =
      if orthantSign s.1 * orthantSign s.2.2.2 = 1 then
        (if orthantSign s.2.1 * orthantSign s.2.2.1 = 1 then
          diffRealDensityApprox lam eta else addRealDensityApprox lam eta)
      else
        (if orthantSign s.2.1 * orthantSign s.2.2.1 = 1 then
          addRealDensityApprox (-lam) eta else diffRealDensityApprox (-lam) eta) := by
  let B : Fin 4 → Set ℝ := fun i ↦ orthantInterval (orthantSide s i)
  let U : Fin 4 → Set ℝ := fun _ ↦ Set.Ioo (0 : ℝ) 1
  have hP_m : MeasurableSet {x : Fin 4 → ℝ | |x 0 * x 3 - x 1 * x 2 - lam| < eta} := by
    simpa [one_mul, neg_one_mul, sub_eq_add_neg] using measurableSet_quad_det_strip 1 (-1) lam eta
  have hB_fin : ∀ i : Fin 4, volume (B i) < ⊤ := fun i ↦ by
    cases h : orthantSide s i <;> simp [B, orthantInterval, h]
  rw [setIntegral_pi_four_ite B (fun x₀ x₁ x₂ x₃ ↦ |x₀ * x₃ - x₁ * x₂ - lam| < eta) hP_m hB_fin]
  have hB0 : B 0 = orthantInterval s.1 := rfl
  have hB1 : B 1 = orthantInterval s.2.1 := rfl
  have hB2 : B 2 = orthantInterval s.2.2.1 := rfl
  have hB3 : B 3 = orthantInterval s.2.2.2 := rfl
  rw [hB0, hB1, hB2, hB3]
  simp_rw [integral_orthantInterval s.1, integral_orthantInterval s.2.1,
    integral_orthantInterval s.2.2.1, integral_orthantInterval s.2.2.2]
  have hG_m : MeasurableSet {y : Fin 4 → ℝ |
      |(orthantSign s.1 * y 0) * (orthantSign s.2.2.2 * y 3) -
        (orthantSign s.2.1 * y 1) * (orthantSign s.2.2.1 * y 2) - lam| < eta} := by
    simpa [mul_assoc, mul_left_comm, mul_comm, sub_eq_add_neg, neg_mul] using
      measurableSet_quad_det_strip (orthantSign s.1 * orthantSign s.2.2.2)
        (-(orthantSign s.2.1 * orthantSign s.2.2.1)) lam eta
  have hU_eq := setIntegral_pi_four_ite U
    (fun y₀ y₁ y₂ y₃ ↦
      |(orthantSign s.1 * y₀) * (orthantSign s.2.2.2 * y₃) -
        (orthantSign s.2.1 * y₁) * (orthantSign s.2.2.1 * y₂) - lam| < eta)
    hG_m (fun _ ↦ measure_Ioo_lt_top)
  dsimp only [U] at hU_eq
  rw [← hU_eq]
  rcases s with ⟨b₀, b₁, b₂, b₃⟩
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;>
    simp only [orthantSign, Bool.false_eq_true, ↓reduceIte, one_mul,
      neg_mul, mul_neg, neg_neg, show (-1 : ℝ) * -1 = 1 by norm_num,
      show (-1 : ℝ) ≠ 1 by norm_num] <;>
    (try rw [addRealDensityApprox_def]) <;> (try rw [diffRealDensityApprox_def]) <;> congr 1 <;>
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun y _ ↦ ?_ <;>
    congr 2 <;> first | (congr 1; ring1) | (rw [← abs_neg]; congr 1; ring1)

private lemma integral_finset_sum_four {ι : Type*} (s : Finset ι)
    (f : ι → (Fin 4 → ℝ) → ℝ) (hf : ∀ i ∈ s, Integrable (f i)) :
    ((∫ x, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x) ∧ Integrable (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨ih_eq, ih_int⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int := hf a (Finset.mem_insert_self a s)
    simp_rw [Finset.sum_insert ha]
    exact ⟨by rw [integral_add ha_int ih_int, ih_eq], ha_int.add ih_int⟩

/-- Exact 16-orthant decomposition of $\sigma_{\infty,\eta}(\lambda)$ on $[-1, 1]^4$. -/
theorem sigmaInfApprox_eq (lam eta : ℝ) :
    sigmaInfApprox lam eta =
      4 * addRealDensityApprox lam eta + 4 * addRealDensityApprox (-lam) eta +
        4 * diffRealDensityApprox lam eta + 4 * diffRealDensityApprox (-lam) eta := by
  rw [sigmaInfApprox_def]
  let Box : Set (Fin 4 → ℝ) := Set.pi Set.univ (fun _ : Fin 4 ↦ Set.Icc (-1 : ℝ) 1)
  let F : (Fin 4 → ℝ) → ℝ := fun x ↦ if |x 0 * x 3 - x 1 * x 2 - lam| < eta then 1 else 0
  let Q : (Bool × Bool × Bool × Bool) → Set (Fin 4 → ℝ) := fun s ↦
    Set.pi Set.univ (fun i ↦ orthantInterval (orthantSide s i))
  have hP_m : MeasurableSet {x : Fin 4 → ℝ | |x 0 * x 3 - x 1 * x 2 - lam| < eta} := by
    simpa [one_mul, neg_one_mul, sub_eq_add_neg] using measurableSet_quad_det_strip 1 (-1) lam eta
  have hBox_m : MeasurableSet Box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hQ_m : ∀ s, MeasurableSet (Q s) := fun s ↦ MeasurableSet.univ_pi fun i ↦ by
    cases h : orthantSide s i <;> simp [orthantInterval, measurableSet_Ioo]
  have hQ_sub : ∀ s, Q s ⊆ Box := fun s x hx i _ ↦ by
    have hi := hx i (Set.mem_univ i); simp only [Set.mem_Icc]
    cases h : orthantSide s i <;> simp only [orthantInterval, h, Bool.false_eq_true, ↓reduceIte,
      Set.mem_Ioo] at hi <;> exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  have hF_int : IntegrableOn F Box :=
    integrableOn_indicator_box hP_m _ (fun _ ↦ measure_Icc_lt_top)
  have hae_coord : ∀ᵐ x ∂(volume : Measure (Fin 4 → ℝ)),
      ∀ i : Fin 4, x i ≠ 0 ∧ x i ≠ 1 ∧ x i ≠ -1 := by
    rw [MeasureTheory.volume_pi, ae_all_iff]
    intro i
    exact (Measure.ae_eval_ne (fun _ : Fin 4 ↦ volume) i 0).and
      ((Measure.ae_eval_ne (fun _ : Fin 4 ↦ volume) i 1).and
        (Measure.ae_eval_ne (fun _ : Fin 4 ↦ volume) i (-1)))
  have hae : Set.indicator Box F =ᵐ[volume]
      ∑ s : Bool × Bool × Bool × Bool, Set.indicator (Q s) F := by
    filter_upwards [hae_coord] with x hne
    rw [Finset.sum_apply]
    by_cases hx : x ∈ Box
    · rw [Set.indicator_of_mem hx]
      let s₀ : Bool × Bool × Bool × Bool :=
        (decide (0 < x 0), decide (0 < x 1), decide (0 < x 2), decide (0 < x 3))
      have hside : ∀ i : Fin 4, orthantSide s₀ i = decide (0 < x i) := fun i ↦ by
        fin_cases i <;> rfl
      have hs₀ : x ∈ Q s₀ := fun i _ ↦ by
        have hi := hx i (Set.mem_univ i)
        simp only [Set.mem_Icc] at hi
        obtain ⟨hne0, hne1, hnem1⟩ := hne i
        dsimp only [Q]
        rw [hside i]
        by_cases h : 0 < x i
        · simp only [decide_eq_true h, orthantInterval, ↓reduceIte, Set.mem_Ioo]
          exact ⟨h, hi.2.lt_of_ne hne1⟩
        · simp only [decide_eq_false h, orthantInterval, Bool.false_eq_true, ↓reduceIte,
            Set.mem_Ioo]
          exact ⟨hi.1.lt_of_ne hnem1.symm, lt_of_le_of_ne (not_lt.mp h) hne0⟩
      rw [Finset.sum_eq_single s₀
        (fun s _ hne_s ↦ Set.indicator_of_notMem (fun hs ↦ hne_s (by
          have heq : ∀ i : Fin 4, orthantSide s i = decide (0 < x i) := fun i ↦ by
            have hsi := hs i (Set.mem_univ i)
            cases h : orthantSide s i <;>
              simp only [orthantInterval, h, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioo] at hsi
            · exact (decide_eq_false (by linarith [hsi.2])).symm
            · exact (decide_eq_true hsi.1).symm
          exact Prod.ext (heq 0) (Prod.ext (heq 1) (Prod.ext (heq 2) (heq 3))))) F)
        (fun h ↦ False.elim (h (Finset.mem_univ s₀))), Set.indicator_of_mem hs₀]
    · rw [Set.indicator_of_notMem hx]
      exact (Finset.sum_eq_zero fun s _ ↦
        Set.indicator_of_notMem (fun hs ↦ hx (hQ_sub s hs)) F).symm
  have hsum_int : (∫ x in Box, F x) = ∑ s : Bool × Bool × Bool × Bool, ∫ x in Q s, F x := by
    rw [← integral_indicator hBox_m, integral_congr_ae hae]; simp_rw [Finset.sum_apply]
    rw [(integral_finset_sum_four _ _ fun s _ ↦
      (hF_int.mono_set (hQ_sub s)).integrable_indicator (hQ_m s)).1]
    exact Finset.sum_congr rfl fun s _ ↦ integral_indicator (hQ_m s)
  rw [hsum_int, Finset.mul_sum]
  dsimp only [F, Q]
  simp_rw [orthant_integral_eval lam eta]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, orthantSign, Bool.false_eq_true, ↓reduceIte,
    one_mul, neg_one_mul, neg_neg, show (-1 : ℝ) ≠ 1 by norm_num]; ring

/-- Convergence $\sigma_{\infty,\eta}(\lambda) \to 4 J(\lambda) + 4 J(-\lambda) + 8 K(\lambda)$
as $\eta \to 0^+$. -/
theorem tendsto_sigmaInfApprox_formula (lam : ℝ) :
    Filter.Tendsto (sigmaInfApprox lam) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 * addRealDensity lam + 4 * addRealDensity (-lam) + 8 * diffRealDensity lam)) := by
  have h4 := (tendsto_diffRealDensityApprox (-lam)).const_mul 4; rw [diffRealDensity_neg] at h4
  have hsum := (((tendsto_addRealDensityApprox lam).const_mul 4).add
    ((tendsto_addRealDensityApprox (-lam)).const_mul 4)).add
    (((tendsto_diffRealDensityApprox lam).const_mul 4).add h4)
  have hlim : 4 * addRealDensity lam + 4 * addRealDensity (-lam) +
      (4 * diffRealDensity lam + 4 * diffRealDensity lam) =
      4 * addRealDensity lam + 4 * addRealDensity (-lam) + 8 * diffRealDensity lam := by ring
  rw [hlim] at hsum
  exact hsum.congr fun eta ↦ by rw [sigmaInfApprox_eq lam eta]; ring

/-- Exact decomposition $\sigma_\infty(\lambda) = 4 J(\lambda) + 4 J(-\lambda) + 8 K(\lambda)$
for all $\lambda \in \mathbb{R}$. -/
theorem sigmaInf_eq (lam : ℝ) :
    sigmaInf lam =
      4 * addRealDensity lam + 4 * addRealDensity (-lam) + 8 * diffRealDensity lam := by
  rw [sigmaInf_def]; exact (tendsto_sigmaInfApprox_formula lam).limUnder_eq

/-- Convergence $\sigma_{\infty,\eta}(\lambda) \to \sigma_\infty(\lambda)$ as $\eta \to 0^+$. -/
theorem tendsto_sigmaInfApprox (lam : ℝ) :
    Filter.Tendsto (sigmaInfApprox lam) (nhdsWithin 0 (Set.Ioi 0)) (nhds (sigmaInf lam)) := by
  rw [sigmaInf_eq]; exact tendsto_sigmaInfApprox_formula lam

/-- Even symmetry $\sigma_\infty(-\lambda) = \sigma_\infty(\lambda)$. -/
theorem sigmaInf_neg (lam : ℝ) : sigmaInf (-lam) = sigmaInf lam := by
  rw [sigmaInf_eq, sigmaInf_eq, neg_neg, diffRealDensity_neg]; ring

/-- Real-density decomposition $\sigma_\infty(\lambda) = 4 J(\lambda) + 8 K(\lambda)$ for
$\lambda \ge 0$. -/
theorem sigmaInf_eq_four_add_eight {lam : ℝ} (hlam : 0 ≤ lam) :
    sigmaInf lam = 4 * addRealDensity lam + 8 * diffRealDensity lam := by
  rw [sigmaInf_eq, addRealDensity_eq_zero_of_le_zero (by linarith : -lam ≤ 0)]; ring

/-- Vanishing $\sigma_\infty(\lambda) = 0$ for $|\lambda| \ge 2$. -/
theorem sigmaInf_eq_zero_of_two_le {lam : ℝ} (hlam : 2 ≤ |lam|) : sigmaInf lam = 0 := by
  have hpos : ∀ z : ℝ, 2 ≤ z → sigmaInf z = 0 := fun z hz ↦ by
    rw [sigmaInf_eq_four_add_eight (by linarith), addRealDensity_eq_zero_of_two_le hz,
      diffRealDensity_eq_zero_of_one_le_abs (by rw [abs_of_nonneg (by linarith)]; linarith)]; ring
  rcases le_abs.mp hlam with h1 | h2
  · exact hpos lam h1
  · rw [← sigmaInf_neg]; exact hpos (-lam) h2

/-- Nonnegativity $0 \le \sigma_\infty(\lambda)$. -/
theorem sigmaInf_nonneg (lam : ℝ) : 0 ≤ sigmaInf lam := by
  rw [sigmaInf_eq]
  linarith [addRealDensity_nonneg lam, addRealDensity_nonneg (-lam), diffRealDensity_nonneg lam]

/-- Uniform upper bound $\sigma_\infty(\lambda) \le 48$. -/
theorem sigmaInf_le_fortyeight (lam : ℝ) : sigmaInf lam ≤ 48 := by
  have hpos : ∀ z : ℝ, 0 ≤ z → sigmaInf z ≤ 48 := fun z hz ↦ by
    rw [sigmaInf_eq_four_add_eight hz]
    linarith [addRealDensity_le_four z, diffRealDensity_le_four z]
  rcases le_total 0 lam with h | h
  · exact hpos lam h
  · rw [← sigmaInf_neg]; exact hpos (-lam) (by linarith)

end SigmaInfDecomposition

/-! ### Section 7: Lipschitz Shift Estimates -/

section LipschitzShift

private lemma integrableOn_inv_Ioo {eta : ℝ} (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹) (Set.Ioo eta 1) := by
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le heta1).mp
    (intervalIntegral.intervalIntegrable_inv
      (fun x hx ↦ (heta0.trans_le (Set.uIcc_of_le heta1 ▸ hx).1).ne') continuousOn_id)

private lemma integral_inv_Ioo {eta : ℝ} (heta0 : 0 < eta) (heta1 : eta ≤ 1) :
    (∫ x in Set.Ioo eta 1, x⁻¹) = Real.log (1 / eta) := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le heta1,
    integral_inv_of_pos heta0 zero_lt_one]

private lemma abs_max_zero_sub_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  simp only [max_def, abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

private lemma abs_min_left_sub_le (c u v : ℝ) : |min c u - min c v| ≤ |u - v| := by
  simp only [min_def, abs_le]
  split_ifs <;> constructor <;> linarith [le_abs_self (u - v), neg_abs_le (u - v)]

private lemma abs_addKernel_sub_le (z z' α β : ℝ) :
    |max 0 (min β z - max 0 (z - α)) - max 0 (min β z' - max 0 (z' - α))| ≤ 2 * |z - z'| := by
  refine (abs_max_zero_sub_le _ _).trans ?_
  rw [show (min β z - max 0 (z - α)) - (min β z' - max 0 (z' - α)) =
    (min β z - min β z') + -(max 0 (z - α) - max 0 (z' - α)) by ring]
  have h1 : |min β z - min β z'| ≤ |z - z'| := abs_min_left_sub_le β z z'
  have h2 : |max 0 (z - α) - max 0 (z' - α)| ≤ |z - z'| := by
    simpa [sub_sub_sub_cancel_right] using abs_max_zero_sub_le (z - α) (z' - α)
  have htri := abs_add_le (min β z - min β z') (-(max 0 (z - α) - max 0 (z' - α)))
  rw [abs_neg] at htri
  linarith

private lemma abs_diffKernel_sub_le (z z' α β : ℝ) :
    |max 0 (min α (β + z) - max 0 z) - max 0 (min α (β + z') - max 0 z')| ≤ 2 * |z - z'| := by
  refine (abs_max_zero_sub_le _ _).trans ?_
  rw [show (min α (β + z) - max 0 z) - (min α (β + z') - max 0 z') =
    (min α (β + z) - min α (β + z')) + -(max 0 z - max 0 z') by ring]
  have h1 : |min α (β + z) - min α (β + z')| ≤ |z - z'| := by
    simpa [add_sub_add_left_eq_sub] using abs_min_left_sub_le α (β + z) (β + z')
  have h2 : |max 0 z - max 0 z'| ≤ |z - z'| := abs_max_zero_sub_le z z'
  have htri := abs_add_le (min α (β + z) - min α (β + z')) (-(max 0 z - max 0 z'))
  rw [abs_neg] at htri
  linarith

private lemma integral_Ioo_sq_lip_bound {A B : ℝ → ℝ → ℝ} {eta : ℝ}
    (heta0 : 0 < eta) (heta1 : eta ≤ 1)
    (hA_meas : Measurable (Function.uncurry A))
    (hB_meas : Measurable (Function.uncurry B))
    (hA_bound : ∀ a ∈ Set.Ioo eta 1, ∀ b ∈ Set.Ioo eta 1, 0 ≤ A a b ∧ A a b ≤ 1)
    (hB_bound : ∀ a ∈ Set.Ioo eta 1, ∀ b ∈ Set.Ioo eta 1, 0 ≤ B a b ∧ B a b ≤ 1)
    (hdiff : ∀ a ∈ Set.Ioo eta 1, ∀ b ∈ Set.Ioo eta 1, |A a b - B a b| ≤ 2 * eta) :
    |(∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1, A a b / (a * b)) -
      (∫ a in Set.Ioo eta 1, ∫ b in Set.Ioo eta 1, B a b / (a * b))| ≤
      2 * eta * (Real.log (2 / eta)) ^ 2 := by
  have hint_of : ∀ (G : ℝ → ℝ → ℝ), Measurable (Function.uncurry G) →
      (∀ a ∈ Set.Ioo eta 1, ∀ b ∈ Set.Ioo eta 1, 0 ≤ G a b ∧ G a b ≤ 1) →
      IntegrableOn (fun p : ℝ × ℝ ↦ G p.1 p.2 / (p.1 * p.2))
        (Set.Ioo eta 1 ×ˢ Set.Ioo eta 1) := fun G hGm hGb ↦ by
    refine IntegrableOn.of_bound
      (by rw [Measure.volume_eq_prod, Measure.prod_prod]
          exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_Ioo_lt_top)
      (hGm.div (measurable_fst.mul measurable_snd)).aestronglyMeasurable ((eta ^ 2)⁻¹)
      (ae_restrict_of_forall_mem (measurableSet_Ioo.prod measurableSet_Ioo)
        fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_)
    have ha_pos : 0 < a := heta0.trans ha.1; have hb_pos : 0 < b := heta0.trans hb.1
    obtain ⟨h0, h1⟩ := hGb a ha b hb
    rw [Real.norm_of_nonneg (div_nonneg h0 (mul_pos ha_pos hb_pos).le), div_eq_mul_inv]
    calc G a b * (a * b)⁻¹
        ≤ 1 * (eta * eta)⁻¹ := mul_le_mul h1
          (inv_anti₀ (by positivity) (mul_le_mul ha.1.le hb.1.le heta0.le ha_pos.le))
          (by positivity) zero_le_one
      _ = (eta ^ 2)⁻¹ := by rw [one_mul, sq]
  have hA_int_on := hint_of A hA_meas hA_bound
  have hB_int_on := hint_of B hB_meas hB_bound
  have hA_int : Integrable (fun p : ℝ × ℝ ↦ A p.1 p.2 / (p.1 * p.2))
      ((volume.restrict (Set.Ioo eta 1)).prod (volume.restrict (Set.Ioo eta 1))) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hA_int_on
  have hB_int : Integrable (fun p : ℝ × ℝ ↦ B p.1 p.2 / (p.1 * p.2))
      ((volume.restrict (Set.Ioo eta 1)).prod (volume.restrict (Set.Ioo eta 1))) := by
    rwa [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hB_int_on
  have hmaj : IntegrableOn (fun p : ℝ × ℝ ↦ (2 * eta) * (p.1⁻¹ * p.2⁻¹))
      (Set.Ioo eta 1 ×ˢ Set.Ioo eta 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact ((integrableOn_inv_Ioo heta0 heta1).mul_prod
      (integrableOn_inv_Ioo heta0 heta1)).const_mul (2 * eta)
  rw [← integral_prod _ hA_int, ← integral_prod _ hB_int, ← integral_sub hA_int hB_int,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hpt : (∫ p in Set.Ioo eta 1 ×ˢ Set.Ioo eta 1,
      ‖A p.1 p.2 / (p.1 * p.2) - B p.1 p.2 / (p.1 * p.2)‖) ≤
      ∫ p in Set.Ioo eta 1 ×ˢ Set.Ioo eta 1, (2 * eta) * (p.1⁻¹ * p.2⁻¹) := by
    refine setIntegral_mono_on (hA_int_on.sub hB_int_on).norm hmaj
      (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨a, b⟩ ⟨ha, hb⟩ ↦ ?_
    have ha_pos : 0 < a := heta0.trans ha.1; have hb_pos : 0 < b := heta0.trans hb.1
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
    exact (div_le_div_of_nonneg_right (hdiff a ha b hb) (mul_pos ha_pos hb_pos).le).trans_eq
      (by field_simp [ha_pos.ne', hb_pos.ne'])
  refine hpt.trans ?_
  rw [integral_const_mul, Measure.volume_eq_prod, setIntegral_prod_mul,
    integral_inv_Ioo heta0 heta1, ← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Real.log_nonneg ((one_le_div heta0).mpr heta1))
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) heta0.le)) 2)
    (by positivity)

/-- Modulus of continuity $|J(\lambda') - J(\lambda)| \ll \eta (\log(2/\eta))^2$ for
$\eta \in (0, 1]$ and $|\lambda' - \lambda| \le \eta$. -/
theorem abs_addRealDensity_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ lam lam' eta : ℝ, 0 < eta → eta ≤ 1 → |lam' - lam| ≤ eta →
      |addRealDensity lam' - addRealDensity lam| ≤ C * eta * (Real.log (2 / eta)) ^ 2 := by
  obtain ⟨C_tr, _, hC_tr⟩ := abs_addRealDensityApprox_sub_le
  refine ⟨2 * C_tr + 2, by positivity, fun lam lam' eta heta0 heta1 hdiff ↦ ?_⟩
  have hb1 := (hC_tr lam' eta heta0 heta1).2
  have hb2 := (hC_tr lam eta heta0 heta1).2
  have hmid : |addRealDensityTrunc lam' eta - addRealDensityTrunc lam eta| ≤
      2 * eta * (Real.log (2 / eta)) ^ 2 := by
    simp_rw [addRealDensityTrunc_def, volume_real_Ioc_inter_sub_Ioc]
    exact integral_Ioo_sq_lip_bound heta0 heta1 (by fun_prop) (by fun_prop)
      (fun a ha b _ ↦ ⟨le_max_left _ _, max_le zero_le_one
        (by linarith [min_le_right b lam', le_max_right (0 : ℝ) (lam' - a), ha.2])⟩)
      (fun a ha b _ ↦ ⟨le_max_left _ _, max_le zero_le_one
        (by linarith [min_le_right b lam, le_max_right (0 : ℝ) (lam - a), ha.2])⟩)
      fun a _ b _ ↦ (abs_addKernel_sub_le lam' lam a b).trans
        (mul_le_mul_of_nonneg_left hdiff zero_le_two)
  have htri : |addRealDensity lam' - addRealDensity lam| ≤
      |addRealDensityTrunc lam' eta - addRealDensity lam'| +
        |addRealDensityTrunc lam' eta - addRealDensityTrunc lam eta| +
        |addRealDensityTrunc lam eta - addRealDensity lam| := by
    have h1 := abs_sub_le (addRealDensity lam') (addRealDensityTrunc lam' eta) (addRealDensity lam)
    have h2 := abs_sub_le (addRealDensityTrunc lam' eta) (addRealDensityTrunc lam eta)
      (addRealDensity lam)
    rw [abs_sub_comm (addRealDensity lam') (addRealDensityTrunc lam' eta)] at h1
    linarith
  calc |addRealDensity lam' - addRealDensity lam|
      ≤ C_tr * eta * (Real.log (2 / eta)) ^ 2 + 2 * eta * (Real.log (2 / eta)) ^ 2 +
          C_tr * eta * (Real.log (2 / eta)) ^ 2 := by linarith
    _ = (2 * C_tr + 2) * eta * (Real.log (2 / eta)) ^ 2 := by ring

/-- Modulus of continuity $|K(\lambda') - K(\lambda)| \ll \eta (\log(2/\eta))^2$ for
$\eta \in (0, 1]$ and $|\lambda' - \lambda| \le \eta$. -/
theorem abs_diffRealDensity_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ lam lam' eta : ℝ, 0 < eta → eta ≤ 1 → |lam' - lam| ≤ eta →
      |diffRealDensity lam' - diffRealDensity lam| ≤ C * eta * (Real.log (2 / eta)) ^ 2 := by
  obtain ⟨C_tr, _, hC_tr⟩ := abs_diffRealDensityApprox_sub_le
  refine ⟨2 * C_tr + 2, by positivity, fun lam lam' eta heta0 heta1 hdiff ↦ ?_⟩
  have hb1 := (hC_tr lam' eta heta0 heta1).2
  have hb2 := (hC_tr lam eta heta0 heta1).2
  have hmid : |diffRealDensityTrunc lam' eta - diffRealDensityTrunc lam eta| ≤
      2 * eta * (Real.log (2 / eta)) ^ 2 := by
    simp_rw [diffRealDensityTrunc_def, volume_real_Icc_inter_Icc]
    exact integral_Ioo_sq_lip_bound heta0 heta1 (by fun_prop) (by fun_prop)
      (fun a ha b _ ↦ ⟨le_max_left _ _, max_le zero_le_one
        (by linarith [min_le_left a (b + lam'), le_max_left (0 : ℝ) lam', ha.2])⟩)
      (fun a ha b _ ↦ ⟨le_max_left _ _, max_le zero_le_one
        (by linarith [min_le_left a (b + lam), le_max_left (0 : ℝ) lam, ha.2])⟩)
      fun a _ b _ ↦ (abs_diffKernel_sub_le lam' lam a b).trans
        (mul_le_mul_of_nonneg_left hdiff zero_le_two)
  have htri : |diffRealDensity lam' - diffRealDensity lam| ≤
      |diffRealDensityTrunc lam' eta - diffRealDensity lam'| +
        |diffRealDensityTrunc lam' eta - diffRealDensityTrunc lam eta| +
        |diffRealDensityTrunc lam eta - diffRealDensity lam| := by
    have h1 := abs_sub_le (diffRealDensity lam') (diffRealDensityTrunc lam' eta)
      (diffRealDensity lam)
    have h2 := abs_sub_le (diffRealDensityTrunc lam' eta) (diffRealDensityTrunc lam eta)
      (diffRealDensity lam)
    rw [abs_sub_comm (diffRealDensity lam') (diffRealDensityTrunc lam' eta)] at h1
    linarith
  calc |diffRealDensity lam' - diffRealDensity lam|
      ≤ C_tr * eta * (Real.log (2 / eta)) ^ 2 + 2 * eta * (Real.log (2 / eta)) ^ 2 +
          C_tr * eta * (Real.log (2 / eta)) ^ 2 := by linarith
    _ = (2 * C_tr + 2) * eta * (Real.log (2 / eta)) ^ 2 := by ring

/-- Modulus of continuity $|\sigma_\infty(\lambda') - \sigma_\infty(\lambda)| \ll
\eta (\log(2/\eta))^2$ for $\eta \in (0, 1]$ and $|\lambda' - \lambda| \le \eta$. -/
theorem abs_sigmaInf_sub_le :
    ∃ C : ℝ, 0 < C ∧ ∀ lam lam' eta : ℝ, 0 < eta → eta ≤ 1 → |lam' - lam| ≤ eta →
      |sigmaInf lam' - sigmaInf lam| ≤ C * eta * (Real.log (2 / eta)) ^ 2 := by
  obtain ⟨C₁, _, hC₁⟩ := abs_addRealDensity_sub_le
  obtain ⟨C₂, _, hC₂⟩ := abs_diffRealDensity_sub_le
  refine ⟨8 * C₁ + 8 * C₂, by positivity, fun lam lam' eta heta0 heta1 hdiff ↦ ?_⟩
  rw [sigmaInf_eq, sigmaInf_eq]
  have h1 := hC₁ lam lam' eta heta0 heta1 hdiff
  have h2 := hC₁ (-lam) (-lam') eta heta0 heta1 (by rw [neg_sub_neg, abs_sub_comm]; exact hdiff)
  have h3 := hC₂ lam lam' eta heta0 heta1 hdiff
  have e : (4 * addRealDensity lam' + 4 * addRealDensity (-lam') + 8 * diffRealDensity lam') -
      (4 * addRealDensity lam + 4 * addRealDensity (-lam) + 8 * diffRealDensity lam) =
      4 * (addRealDensity lam' - addRealDensity lam) +
        4 * (addRealDensity (-lam') - addRealDensity (-lam)) +
        8 * (diffRealDensity lam' - diffRealDensity lam) := by ring
  rw [e]
  have htri : |4 * (addRealDensity lam' - addRealDensity lam) +
          4 * (addRealDensity (-lam') - addRealDensity (-lam)) +
          8 * (diffRealDensity lam' - diffRealDensity lam)| ≤
      4 * |addRealDensity lam' - addRealDensity lam| +
        4 * |addRealDensity (-lam') - addRealDensity (-lam)| +
        8 * |diffRealDensity lam' - diffRealDensity lam| := by
    calc |4 * (addRealDensity lam' - addRealDensity lam) +
            4 * (addRealDensity (-lam') - addRealDensity (-lam)) +
            8 * (diffRealDensity lam' - diffRealDensity lam)|
        ≤ |4 * (addRealDensity lam' - addRealDensity lam) +
            4 * (addRealDensity (-lam') - addRealDensity (-lam))| +
          |8 * (diffRealDensity lam' - diffRealDensity lam)| := abs_add_le _ _
      _ ≤ |4 * (addRealDensity lam' - addRealDensity lam)| +
            |4 * (addRealDensity (-lam') - addRealDensity (-lam))| +
            |8 * (diffRealDensity lam' - diffRealDensity lam)| := add_le_add (abs_add_le _ _) le_rfl
      _ = 4 * |addRealDensity lam' - addRealDensity lam| +
            4 * |addRealDensity (-lam') - addRealDensity (-lam)| +
            8 * |diffRealDensity lam' - diffRealDensity lam| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  calc |4 * (addRealDensity lam' - addRealDensity lam) +
        4 * (addRealDensity (-lam') - addRealDensity (-lam)) +
        8 * (diffRealDensity lam' - diffRealDensity lam)|
      ≤ 4 * (C₁ * eta * (Real.log (2 / eta)) ^ 2) + 4 * (C₁ * eta * (Real.log (2 / eta)) ^ 2) +
          8 * (C₂ * eta * (Real.log (2 / eta)) ^ 2) := by linarith
    _ = (8 * C₁ + 8 * C₂) * eta * (Real.log (2 / eta)) ^ 2 := by ring

private lemma shift_bound_of_modulus {F : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hF_bound : ∀ z : ℝ, 0 ≤ F z ∧ F z ≤ M)
    (hF_mod : ∃ C : ℝ, 0 < C ∧ ∀ lam lam' eta : ℝ, 0 < eta → eta ≤ 1 → |lam' - lam| ≤ eta →
      |F lam' - F lam| ≤ C * eta * (Real.log (2 / eta)) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ lam Δ : ℝ, |Δ| ≤ 2 * (N : ℝ) ^ 2 →
      |F (lam + Δ / (N : ℝ) ^ 2) - F lam| ≤
        C * ((|Δ| + 1) * (Real.log N) ^ 2 / (N : ℝ) ^ 2) := by
  obtain ⟨C₀, hC₀, hmod⟩ := hF_mod
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨max (16 * C₀) (4 * M / (Real.log 2) ^ 2), by positivity, fun N hN lam Δ hΔ ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have hNsq_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hlogN_ge : Real.log 2 ≤ Real.log N := Real.log_le_log zero_lt_two hN2
  by_cases hle : |Δ| ≤ (N : ℝ) ^ 2
  · let eta : ℝ := max 1 |Δ| / (N : ℝ) ^ 2
    have hmax_pos : 0 < max 1 |Δ| := lt_of_lt_of_le zero_lt_one (le_max_left 1 |Δ|)
    have heta0 : 0 < eta := div_pos hmax_pos (by positivity)
    have heta1 : eta ≤ 1 := (div_le_one (by positivity)).mpr (max_le (by linarith) hle)
    have hdiff : |(lam + Δ / (N : ℝ) ^ 2) - lam| ≤ eta := by
      rw [add_sub_cancel_left, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) ^ 2)]
      exact div_le_div_of_nonneg_right (le_max_right 1 |Δ|) (by positivity)
    have h2eta_le : 2 / eta ≤ (N : ℝ) ^ 4 := by
      have h1 : 2 / eta = 2 * (N : ℝ) ^ 2 / max 1 |Δ| := by
        dsimp only [eta]; field_simp [heta0.ne']
      rw [h1]
      calc 2 * (N : ℝ) ^ 2 / max 1 |Δ|
          ≤ 2 * (N : ℝ) ^ 2 / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one (le_max_left 1 |Δ|)
        _ = 2 * (N : ℝ) ^ 2 := div_one _
        _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (N : ℝ) ^ 4 := by ring
    have hlog_le : Real.log (2 / eta) ≤ 4 * Real.log N := by
      calc Real.log (2 / eta) ≤ Real.log ((N : ℝ) ^ 4) := Real.log_le_log (by positivity) h2eta_le
        _ = 4 * Real.log N := by rw [Real.log_pow]; ring
    have hlog_sq : (Real.log (2 / eta)) ^ 2 ≤ 16 * (Real.log N) ^ 2 := by
      have h := pow_le_pow_left₀
        (Real.log_nonneg ((one_le_div heta0).mpr (heta1.trans one_le_two))) hlog_le 2
      linarith [show (4 * Real.log N) ^ 2 = 16 * (Real.log N) ^ 2 by ring]
    have heta_le : eta ≤ (|Δ| + 1) / (N : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right (max_le (by linarith [abs_nonneg Δ]) (by linarith)) (by positivity)
    calc |F (lam + Δ / (N : ℝ) ^ 2) - F lam|
        ≤ C₀ * eta * (Real.log (2 / eta)) ^ 2 :=
          hmod lam (lam + Δ / (N : ℝ) ^ 2) eta heta0 heta1 hdiff
      _ ≤ C₀ * ((|Δ| + 1) / (N : ℝ) ^ 2) * (16 * (Real.log N) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left heta_le hC₀.le) hlog_sq
            (sq_nonneg _) (by positivity)
      _ = (16 * C₀) * ((|Δ| + 1) * (Real.log N) ^ 2 / (N : ℝ) ^ 2) := by ring
      _ ≤ max (16 * C₀) (4 * M / (Real.log 2) ^ 2) *
            ((|Δ| + 1) * (Real.log N) ^ 2 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · push Not at hle
    have hdiff_le : |F (lam + Δ / (N : ℝ) ^ 2) - F lam| ≤ M := by
      have b1 := hF_bound (lam + Δ / (N : ℝ) ^ 2); have b2 := hF_bound lam
      rw [abs_le]; constructor <;> linarith
    have hratio : 1 ≤ (|Δ| + 1) / (N : ℝ) ^ 2 := (one_le_div (by positivity)).mpr (by linarith)
    have hlog_lb : (Real.log 2) ^ 2 ≤ (Real.log N) ^ 2 := pow_le_pow_left₀ hlog2_pos.le hlogN_ge 2
    have hprod_lb : 1 * (Real.log 2) ^ 2 ≤ ((|Δ| + 1) / (N : ℝ) ^ 2) * (Real.log N) ^ 2 :=
      mul_le_mul hratio hlog_lb (sq_nonneg _) (by positivity)
    have hconst_pos : 0 < 4 * M / (Real.log 2) ^ 2 := by positivity
    calc |F (lam + Δ / (N : ℝ) ^ 2) - F lam|
        ≤ M := hdiff_le
      _ = (4 * M / (Real.log 2) ^ 2) * (1 * (Real.log 2) ^ 2) / 4 := by field_simp [hlog2_pos.ne']
      _ ≤ (4 * M / (Real.log 2) ^ 2) * (((|Δ| + 1) / (N : ℝ) ^ 2) * (Real.log N) ^ 2) := by
          nlinarith
      _ = (4 * M / (Real.log 2) ^ 2) * ((|Δ| + 1) * (Real.log N) ^ 2 / (N : ℝ) ^ 2) := by ring
      _ ≤ max (16 * C₀) (4 * M / (Real.log 2) ^ 2) *
            ((|Δ| + 1) * (Real.log N) ^ 2 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma int_shift_of_real_shift {F : ℝ → ℝ}
    (hreal : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ lam Δ : ℝ, |Δ| ≤ 2 * (N : ℝ) ^ 2 →
      |F (lam + Δ / (N : ℝ) ^ 2) - F lam| ≤
        C * ((|Δ| + 1) * (Real.log N) ^ 2 / (N : ℝ) ^ 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ lam : ℝ, lam ∈ Set.Ico 0 2 →
      ∀ Δ : ℤ, -(N : ℤ) ^ 2 ≤ Δ → Δ ≤ (N : ℤ) ^ 2 →
        |F (lam + (Δ : ℝ) / (N : ℝ) ^ 2) - F lam| ≤
          C * ((|(Δ : ℝ)| * (Real.log N) ^ 2) / (N : ℝ) ^ 2) := by
  obtain ⟨C₀, hC₀, hC⟩ := hreal
  refine ⟨2 * C₀, by positivity, fun N hN lam _ Δ hΔ1 hΔ2 ↦ ?_⟩
  by_cases h0 : Δ = 0
  · subst h0; simp
  · have h1_le : (1 : ℝ) ≤ |(Δ : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have hΔ_abs : |(Δ : ℝ)| ≤ 2 * (N : ℝ) ^ 2 := by
      have h1 : (-(N : ℤ) ^ 2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
      have h2 : (Δ : ℝ) ≤ ((N : ℤ) ^ 2 : ℝ) := by exact_mod_cast hΔ2
      push_cast at h1 h2; rw [abs_le]; constructor <;> nlinarith
    calc |F (lam + (Δ : ℝ) / (N : ℝ) ^ 2) - F lam|
        ≤ C₀ * ((|(Δ : ℝ)| + 1) * (Real.log N) ^ 2 / (N : ℝ) ^ 2) := hC N hN lam Δ hΔ_abs
      _ ≤ C₀ * ((2 * |(Δ : ℝ)|) * (Real.log N) ^ 2 / (N : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (by positivity)) hC₀.le
      _ = (2 * C₀) * ((|(Δ : ℝ)| * (Real.log N) ^ 2) / (N : ℝ) ^ 2) := by ring

/-- Real-shift bound $|J(\lambda + \Delta N^{-2}) - J(\lambda)| \ll
(|\Delta| + 1) (\log N)^2 N^{-2}$ for $N \ge 2$ and $|\Delta| \le 2 N^2$. -/
theorem abs_addRealDensity_shift_le :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ lam Δ : ℝ, |Δ| ≤ 2 * (N : ℝ) ^ 2 →
      |addRealDensity (lam + Δ / (N : ℝ) ^ 2) - addRealDensity lam| ≤
        C * ((|Δ| + 1) * (Real.log N) ^ 2 / (N : ℝ) ^ 2) :=
  shift_bound_of_modulus (by norm_num)
    (fun z ↦ ⟨addRealDensity_nonneg z, addRealDensity_le_four z⟩) abs_addRealDensity_sub_le

/-- Real-shift bound $|\sigma_\infty(\lambda + \Delta N^{-2}) - \sigma_\infty(\lambda)| \ll
(|\Delta| + 1) (\log N)^2 N^{-2}$ for $N \ge 2$ and $|\Delta| \le 2 N^2$. -/
theorem abs_sigmaInf_sub_le_of_real :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ lam Δ : ℝ, |Δ| ≤ 2 * (N : ℝ) ^ 2 →
      |sigmaInf (lam + Δ / (N : ℝ) ^ 2) - sigmaInf lam| ≤
        C * ((|Δ| + 1) * (Real.log N) ^ 2 / (N : ℝ) ^ 2) :=
  shift_bound_of_modulus (by norm_num)
    (fun z ↦ ⟨sigmaInf_nonneg z, sigmaInf_le_fortyeight z⟩) abs_sigmaInf_sub_le

/-- Integer-shift bound $|J(\lambda + \Delta N^{-2}) - J(\lambda)| \ll
|\Delta| (\log N)^2 N^{-2}$ for $N \ge 2$, $\lambda \in [0, 2)$, and $|\Delta| \le N^2$. -/
theorem addRealDensity_shift_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ lam : ℝ, lam ∈ Set.Ico 0 2 →
      ∀ Δ : ℤ, -(N : ℤ) ^ 2 ≤ Δ → Δ ≤ (N : ℤ) ^ 2 →
        |addRealDensity (lam + (Δ : ℝ) / (N : ℝ) ^ 2) - addRealDensity lam| ≤
          C * ((|(Δ : ℝ)| * (Real.log N) ^ 2) / (N : ℝ) ^ 2) :=
  int_shift_of_real_shift abs_addRealDensity_shift_le

/-- Lipschitz shift bound $|\sigma_\infty(\lambda + \Delta N^{-2}) - \sigma_\infty(\lambda)| \ll
|\Delta| (\log N)^2 N^{-2}$ for $N \ge 2$, $\lambda \in [0, 2)$, and $|\Delta| \le N^2$. -/
theorem sigmaInf_shift_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ lam : ℝ, lam ∈ Set.Ico 0 2 →
      ∀ Δ : ℤ, -(N : ℤ) ^ 2 ≤ Δ → Δ ≤ (N : ℤ) ^ 2 →
        |sigmaInf (lam + (Δ : ℝ) / (N : ℝ) ^ 2) - sigmaInf lam| ≤
          C * ((|(Δ : ℝ)| * (Real.log N) ^ 2) / (N : ℝ) ^ 2) :=
  int_shift_of_real_shift abs_sigmaInf_sub_le_of_real

end LipschitzShift

end Papers.arxiv_2605_15434
