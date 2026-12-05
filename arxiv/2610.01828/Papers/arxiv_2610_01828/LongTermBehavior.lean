module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, V. Arvind
   Rameshwar, "The Asymptotics of Language Model Alignment with Memory", arXiv:2610.01828 (v1),
   https://arxiv.org/abs/2610.01828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01828.KLConstrainedRL
public import PaperLib.Probability.MarkovChain.FiniteMixing

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Long-Term Behavior and Cumulant Sensitivity of Tilted Markov Chains

Formalization of Section 3.1 (`Long-term behavior`: Theorem 3.3, Lemma 3.4, Theorem 3.5, and
Theorem 2.3) and Appendices C–E of Haricharan Balasundaram and V. Arvind Rameshwar,
*"The Asymptotics of Language Model Alignment with Memory"* (`arXiv:2610.01828v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 3.3 (`thm:s_delta_value`, Appendix C)**: `tiltedCumulant` (`Λ_β = log λ_β`),
   `hasDerivAt_perronRoot_tiltedTransitionMatrix`, `hasDerivAt_tiltedCumulant`, and
   `deriv_tiltedCumulant` proving `Λ'_β = E_{μ, p}[r] = s_δ`.
2. **Lemma 3.4 (`lem:G_beta_perron_frobenius`, Appendix D)**:
   `stationaryTiltedMatrix_pow_apply`, `tendsto_stationaryTiltedMatrix_pow_apply`,
   `tendsto_inv_perronRoot_pow_smul_tiltedTransitionMatrix_pow`, and
   `isLittleO_tiltedTransitionMatrix_pow_apply_sub` establishing `G_β^n = λ_β^n h g^T + o(λ_β^n)`
   with `g^T h = 1`.
3. **Theorems 3.5 and 2.3 (`thm:p_relation` and `thm:p_convergence_informal`, Appendix E)**:
   `tendsto_inv_perronRoot_pow_smul_pow_mulVec_one`, `tendsto_tiltedStepMatrix_along`,
   `tendsto_tiltedStepMatrix`, and `tendsto_tiltedStepMatrix_two_times` proving
   `lim_{m → ∞} p^{(t)} = p` whenever `1 ≤ t ≤ m` and `m - t → ∞`.

## Source correspondence

* `main_content.tex` (Section 2.3 lines 125–134; Section 3.1
  lines 316–335) and `appendices_content.tex` (lines 57–133).
-/

public section

open Asymptotics Filter Finset Matrix ProbabilityTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2610_01828

/-! ### 1. Cumulant log-Perron root `Λ_β` and optimal flow reward `s_δ = Λ'_β` (Theorem 3.3) -/

section CumulantSensitivity

variable {Y : Type*} [Fintype Y]

/-- Cumulant generating function `Λ_β = log λ_β` of the exponentially tilted transition matrix
`G_β = tiltedTransitionMatrix P r β` (Theorem `thm:s_delta_value`). -/
@[expose] noncomputable def tiltedCumulant (P r : Matrix Y Y ℝ) (β : ℝ) : ℝ :=
  tiltedLogPerronRoot P (fun ab ↦ β * r ab.1 ab.2)

/-- Definitional expansion of `tiltedCumulant`. -/
theorem tiltedCumulant_def (P r : Matrix Y Y ℝ) (β : ℝ) :
    tiltedCumulant P r β = tiltedLogPerronRoot P (fun ab ↦ β * r ab.1 ab.2) := rfl

/-- Evaluation of `tiltedCumulant P r β` as `Real.log (perronRoot (tiltedTransitionMatrix P r β))`.
-/
theorem tiltedCumulant_eq_log_perronRoot (P r : Matrix Y Y ℝ) (β : ℝ) :
    tiltedCumulant P r β = Real.log (perronRoot (tiltedTransitionMatrix P r β)) := rfl

private lemma one_add_le_exp_le_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    1 + u ≤ Real.exp u ∧ Real.exp u ≤ (1 + u) * (1 + 2 * u ^ 2) := by
  refine ⟨by linarith [Real.add_one_le_exp u], ?_⟩
  have hu1 : |u| ≤ 1 := hu.trans (by norm_num)
  have hb := Real.exp_bound hu1 (n := 2) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hb
  simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, Nat.factorial_one, pow_one,
    Nat.factorial_two, Nat.cast_ofNat] at hb
  have hsq : |u| ^ 2 = u ^ 2 := sq_abs u
  rw [hsq] at hb
  have hexp_le : Real.exp u ≤ 1 + u + u ^ 2 := by
    have h1 := (abs_le.mp hb).2
    nlinarith [sq_nonneg u]
  have hu_ge : -(1 / 2 : ℝ) ≤ u := (abs_le.mp hu).1
  nlinarith [sq_nonneg u]

private lemma perronRoot_smul_of_isIrreducible [Nonempty Y]
    {M : Matrix Y Y ℝ} (hM : M.IsIrreducible) {c : ℝ} (hc : 0 < c) :
    perronRoot (c • M) = c * perronRoot M := by
  classical
  have hcM : (c • M).IsIrreducible := by
    refine (Matrix.isIrreducible_iff_exists_pow_pos
      (fun i j ↦ mul_nonneg hc.le (hM.1 i j))).mpr fun i j ↦ ?_
    obtain ⟨k, hk_pos, hk_entry⟩ :=
      (Matrix.isIrreducible_iff_exists_pow_pos hM.1).mp hM i j
    refine ⟨k, hk_pos, ?_⟩
    have hpow : (c • M) ^ k = (c ^ k) • (M ^ k) := smul_pow c M k
    have hcm : (fun i j ↦ c * M i j) = c • M := rfl
    rw [hcm, hpow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (pow_pos hc k) hk_entry
  have heig : (c • M) *ᵥ perronVec M = (c * perronRoot M) • perronVec M := by
    rw [Matrix.smul_mulVec, mulVec_perronVec hM, smul_smul]
  exact perronRoot_eq_of_isIrreducible_mulVec hcM
    (mul_nonneg hc.le (perronRoot_nonneg M)) (perronVec_pos hM) heig

omit [Fintype Y] in
private lemma isIrreducible_of_pos_smul_le [Finite Y]
    {A M : Matrix Y Y ℝ} (hA : A.IsIrreducible) {c : ℝ} (hc : 0 < c)
    (hle : ∀ i j, (c • A) i j ≤ M i j) : M.IsIrreducible := by
  let _ := Fintype.ofFinite Y
  classical
  have hM_nn : ∀ i j, 0 ≤ M i j := fun i j ↦
    (mul_nonneg hc.le (hA.1 i j)).trans (hle i j)
  refine (Matrix.isIrreducible_iff_exists_pow_pos hM_nn).mpr fun i j ↦ ?_
  obtain ⟨k, hk_pos, hk_entry⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos hA.1).mp hA i j
  refine ⟨k, hk_pos, ?_⟩
  have hpow_le : ∀ n : ℕ, ∀ a b, ((c • A) ^ n) a b ≤ (M ^ n) a b := by
    intro n
    induction n with
    | zero => intro a b; simp
    | succ n ih =>
      intro a b
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      exact mul_le_mul (ih a l) (hle l b) (mul_nonneg hc.le (hA.1 l b))
        (pow_apply_nonneg hM_nn n a l)
  have hpos_cA : 0 < ((c • A) ^ k) i j := by
    rw [smul_pow, Matrix.smul_apply, smul_eq_mul]
    exact mul_pos (pow_pos hc k) hk_entry
  exact lt_of_lt_of_le hpos_cA (hpow_le k i j)

private lemma wilkinson_dotProduct_eq_perronRoot_mul_flowExpectedReward [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    (perronVec (tiltedTransitionMatrix P r β)ᵀ ⬝ᵥ
        ((Matrix.of fun a b ↦ tiltedTransitionMatrix P r β a b * r a b) *ᵥ
          perronVec (tiltedTransitionMatrix P r β))) /
      (perronVec (tiltedTransitionMatrix P r β)ᵀ ⬝ᵥ
        perronVec (tiltedTransitionMatrix P r β)) =
      perronRoot (tiltedTransitionMatrix P r β) *
        flowExpectedReward r (stationaryTiltedDist P r β)
          (stationaryTiltedMatrix P r β) := by
  set G := tiltedTransitionMatrix P r β
  have hG : G.IsIrreducible := isIrreducible_tiltedTransitionMatrix hP r β
  have hlam : perronRoot G ≠ 0 := (perronRoot_pos_of_isIrreducible hG).ne'
  rw [flowExpectedReward_def]
  change (perronVec Gᵀ ⬝ᵥ ((Matrix.of fun a b ↦ G a b * r a b) *ᵥ perronVec G)) /
      (perronVec Gᵀ ⬝ᵥ perronVec G) =
    perronRoot G * ∑ a : Y, ∑ b : Y,
      stationaryTiltedDist P r β a * stationaryTiltedMatrix P r β a b * r a b
  have hmulvec : ∀ a : Y,
      ((Matrix.of fun i j ↦ G i j * r i j) *ᵥ perronVec G) a =
        ∑ b : Y, G a b * r a b * perronVec G b := fun a ↦ by
    simp [Matrix.mulVec, dotProduct]
  have hnum : (perronVec Gᵀ ⬝ᵥ
      ((Matrix.of fun i j ↦ G i j * r i j) *ᵥ perronVec G)) =
      ∑ a : Y, perronVec Gᵀ a * ∑ b : Y, G a b * r a b * perronVec G b := by
    rw [dotProduct]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hmulvec a]
  rw [hnum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hha : perronVec G a ≠ 0 := (perronVec_pos hG a).ne'
  rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [stationaryTiltedDist_apply, stationaryTiltedMatrix_apply]
  have h1 :
      perronRoot G *
        ((perronVec Gᵀ a * perronVec G a / (perronVec Gᵀ ⬝ᵥ perronVec G)) *
          (G a b * perronVec G b / (perronRoot G * perronVec G a)) * r a b) =
        (perronRoot G * perronVec G a) *
          (perronVec Gᵀ a * G a b * r a b * perronVec G b) /
            ((perronRoot G * perronVec G a) * (perronVec Gᵀ ⬝ᵥ perronVec G)) := by
    ring
  rw [h1, mul_div_mul_left _ _ (mul_ne_zero hlam hha)]; ring

/-- Derivative of the tilted Perron root `β ↦ perronRoot (tiltedTransitionMatrix P r β)`
(Eq. (83) in Appendix C): `λ'_β = λ_β * E_{μ, p}[r]`. -/
theorem hasDerivAt_perronRoot_tiltedTransitionMatrix [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    HasDerivAt (fun x : ℝ ↦ perronRoot (tiltedTransitionMatrix P r x))
      (perronRoot (tiltedTransitionMatrix P r β) *
        flowExpectedReward r (stationaryTiltedDist P r β)
          (stationaryTiltedMatrix P r β)) β := by
  set A := tiltedTransitionMatrix P r β
  let B : Matrix Y Y ℝ := Matrix.of fun a b ↦ A a b * r a b
  have hA : A.IsIrreducible := isIrreducible_tiltedTransitionMatrix hP r β
  have hsupp : ∀ a b : Y, A a b = 0 → B a b = 0 := fun a b h0 ↦ by simp [B, h0]
  set D : ℝ :=
    (perronVec Aᵀ ⬝ᵥ (B *ᵥ perronVec A)) / (perronVec Aᵀ ⬝ᵥ perronVec A)
  have hlin : HasDerivAt (fun t : ℝ ↦ perronRoot (A + t • B)) D 0 :=
    hA.hasDerivAt_perronRoot_of_support hsupp
  let Rmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun ab : Y × Y ↦ |r ab.1 ab.2|)
  have hR_le : ∀ a b : Y, |r a b| ≤ Rmax := fun a b ↦
    Finset.le_sup' (fun ab : Y × Y ↦ |r ab.1 ab.2|) (Finset.mem_univ (a, b))
  have hR_nn : 0 ≤ Rmax :=
    (abs_nonneg _).trans (hR_le (Classical.arbitrary Y) (Classical.arbitrary Y))
  let C : ℝ := 2 * Rmax ^ 2
  have hC_nn : 0 ≤ C := by positivity
  let δ : ℝ := 1 / (2 * (Rmax + 1))
  have hδ_pos : 0 < δ := by positivity
  have h_entry_bounds : ∀ {t : ℝ}, |t| < δ → ∀ a b : Y,
      ((1 / 2 : ℝ) • A) a b ≤ (A + t • B) a b ∧
      (A + t • B) a b ≤ tiltedTransitionMatrix P r (β + t) a b ∧
      tiltedTransitionMatrix P r (β + t) a b ≤ ((1 + C * t ^ 2) • (A + t • B)) a b := by
    intro t ht a b
    have htr_abs : |t * r a b| ≤ 1 / 2 := by
      rw [abs_mul]
      have hmul : |t| * |r a b| ≤ δ * (Rmax + 1) :=
        mul_le_mul ht.le ((hR_le a b).trans (by linarith)) (abs_nonneg _) hδ_pos.le
      have hδ_eq : δ * (Rmax + 1) = 1 / 2 := by
        dsimp [δ]; field_simp [show Rmax + 1 ≠ 0 by linarith]
      linarith
    obtain ⟨hlow, hup⟩ := one_add_le_exp_le_mul htr_abs
    have htr_ge : -(1 / 2 : ℝ) ≤ t * r a b := (abs_le.mp htr_abs).1
    have h1tr_pos : 0 < 1 + t * r a b := by linarith
    have hA_nn : 0 ≤ A a b := hA.1 a b
    have hAtB : (A + t • B) a b = A a b * (1 + t * r a b) := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, B, Matrix.of_apply]; ring
    have hG_bt : tiltedTransitionMatrix P r (β + t) a b = A a b * Real.exp (t * r a b) := by
      simp only [A, tiltedTransitionMatrix_apply]
      rw [show (β + t) * r a b = β * r a b + t * r a b by ring, Real.exp_add]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul, mul_comm (1 / 2 : ℝ), hAtB]
      exact mul_le_mul_of_nonneg_left (by linarith) hA_nn
    · rw [hAtB, hG_bt]
      exact mul_le_mul_of_nonneg_left hlow hA_nn
    · rw [Matrix.smul_apply, smul_eq_mul, hAtB, hG_bt]
      have hsq_le : (t * r a b) ^ 2 ≤ t ^ 2 * Rmax ^ 2 := by
        rw [mul_pow]
        have hr2 : r a b ^ 2 ≤ Rmax ^ 2 := by
          have h1 : |r a b| ^ 2 ≤ Rmax ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hR_le a b) 2
          rwa [sq_abs] at h1
        exact mul_le_mul_of_nonneg_left hr2 (sq_nonneg t)
      have hfac : 1 + 2 * (t * r a b) ^ 2 ≤ 1 + C * t ^ 2 := by
        dsimp [C]; linarith
      calc A a b * Real.exp (t * r a b)
          ≤ A a b * ((1 + t * r a b) * (1 + 2 * (t * r a b) ^ 2)) :=
            mul_le_mul_of_nonneg_left hup hA_nn
        _ ≤ A a b * ((1 + t * r a b) * (1 + C * t ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac h1tr_pos.le) hA_nn
        _ = (1 + C * t ^ 2) * (A a b * (1 + t * r a b)) := by ring
  let f : ℝ → ℝ := fun t ↦ perronRoot (tiltedTransitionMatrix P r (β + t))
  let g : ℝ → ℝ := fun t ↦ perronRoot (A + t • B)
  have hg_cont : ContinuousAt g 0 := hlin.continuousAt
  have hfg_ev : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ f t ∧ f t ≤ (1 + C * t ^ 2) * g t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have hAtB_irr : (A + t • B).IsIrreducible :=
      isIrreducible_of_pos_smul_le hA (by norm_num) fun a b ↦ (h_entry_bounds ht a b).1
    have hAtB_nn : (A + t • B).IsEntrywiseNonneg := fun a b ↦ hAtB_irr.1 a b
    have hG_nn : (tiltedTransitionMatrix P r (β + t)).IsEntrywiseNonneg :=
      fun a b ↦ tiltedTransitionMatrix_nonneg hP.1 r (β + t) a b
    refine ⟨perronRoot_le_of_entrywise_le hAtB_nn fun a b ↦ (h_entry_bounds ht a b).2.1, ?_⟩
    have hle_root := perronRoot_le_of_entrywise_le hG_nn fun a b ↦ (h_entry_bounds ht a b).2.2
    have h1C_pos : 0 < 1 + C * t ^ 2 := by positivity
    rwa [perronRoot_smul_of_isIrreducible hAtB_irr h1C_pos] at hle_root
  have hf_zero : HasDerivAt f D 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero] at hlin ⊢
    have h_err : Tendsto (fun t : ℝ ↦ t⁻¹ • (f t - g t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have hbounds_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
          min 0 (C * t * g t) ≤ t⁻¹ * (f t - g t) ∧
            t⁻¹ * (f t - g t) ≤ max 0 (C * t * g t) := by
        filter_upwards [nhdsWithin_le_nhds hfg_ev, self_mem_nhdsWithin] with t ⟨h1, h2⟩ ht0
        have hdiff_nn : 0 ≤ f t - g t := sub_nonneg.mpr h1
        have hdiff_le : f t - g t ≤ C * t ^ 2 * g t := by linarith
        have hid : t⁻¹ * (C * t ^ 2 * g t) = C * t * g t := by field_simp [ht0]
        rcases lt_or_gt_of_ne ht0 with hneg | hpos
        · have hlow : C * t * g t ≤ t⁻¹ * (f t - g t) := by
            rw [← hid]
            exact mul_le_mul_of_nonpos_left hdiff_le (inv_nonpos.mpr hneg.le)
          have hup : t⁻¹ * (f t - g t) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hneg.le) hdiff_nn
          exact ⟨le_trans (min_le_right _ _) hlow, le_trans hup (le_max_left _ _)⟩
        · have hlow : 0 ≤ t⁻¹ * (f t - g t) :=
            mul_nonneg (inv_nonneg.mpr hpos.le) hdiff_nn
          have hup : t⁻¹ * (f t - g t) ≤ C * t * g t := by
            rw [← hid]
            exact mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hpos.le)
          exact ⟨le_trans (min_le_left _ _) hlow, le_trans hup (le_max_right _ _)⟩
      have hlim_aux : Tendsto (fun t : ℝ ↦ C * t * g t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        have hmul : Tendsto (fun t : ℝ ↦ C * t * g t) (𝓝 (0 : ℝ)) (𝓝 (C * 0 * g 0)) :=
          ((continuous_const.mul continuous_id).continuousAt.mul hg_cont)
        simpa using hmul.mono_left nhdsWithin_le_nhds
      have hlim_min : Tendsto (fun t : ℝ ↦ min 0 (C * t * g t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (0 : ℝ))).min hlim_aux
      have hlim_max : Tendsto (fun t : ℝ ↦ max 0 (C * t * g t)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (0 : ℝ))).max hlim_aux
      simpa [smul_eq_mul] using tendsto_of_tendsto_of_tendsto_of_le_of_le'
        hlim_min hlim_max
        (hbounds_ev.mono fun _ h ↦ h.1) (hbounds_ev.mono fun _ h ↦ h.2)
    have hsum := hlin.add h_err
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [smul_eq_mul, f, g, A, add_zero, zero_add, zero_smul]
    ring
  have hshift : HasDerivAt (fun x : ℝ ↦ f (x - β)) (D * 1) β :=
    hf_zero.comp_of_eq β ((hasDerivAt_id β).sub_const β) (sub_self β).symm
  rw [mul_one] at hshift
  have hshift_eq : (fun x : ℝ ↦ f (x - β)) =
      fun x : ℝ ↦ perronRoot (tiltedTransitionMatrix P r x) := by
    ext x; simp [f, add_sub_cancel]
  rw [hshift_eq] at hshift
  have hD_eq : D =
      perronRoot (tiltedTransitionMatrix P r β) *
        flowExpectedReward r (stationaryTiltedDist P r β)
          (stationaryTiltedMatrix P r β) :=
    wilkinson_dotProduct_eq_perronRoot_mul_flowExpectedReward hP r β
  rwa [hD_eq] at hshift

/-- Pointwise `deriv` form of `hasDerivAt_perronRoot_tiltedTransitionMatrix`. -/
theorem deriv_perronRoot_tiltedTransitionMatrix [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    deriv (fun x : ℝ ↦ perronRoot (tiltedTransitionMatrix P r x)) β =
      perronRoot (tiltedTransitionMatrix P r β) *
        flowExpectedReward r (stationaryTiltedDist P r β)
          (stationaryTiltedMatrix P r β) :=
  (hasDerivAt_perronRoot_tiltedTransitionMatrix hP r β).deriv

/-- **Theorem 3.3 (`thm:s_delta_value`)**: `tiltedCumulant P r` (`Λ_β = log λ_β`) is
differentiable at every `β : ℝ` with derivative equal to the stationary flow expected reward
`flowExpectedReward r (stationaryTiltedDist P r β) (stationaryTiltedMatrix P r β)`. -/
theorem hasDerivAt_tiltedCumulant [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    HasDerivAt (tiltedCumulant P r)
      (flowExpectedReward r (stationaryTiltedDist P r β)
        (stationaryTiltedMatrix P r β)) β := by
  have hG : (tiltedTransitionMatrix P r β).IsIrreducible :=
    isIrreducible_tiltedTransitionMatrix hP r β
  have hlam_pos : 0 < perronRoot (tiltedTransitionMatrix P r β) :=
    perronRoot_pos_of_isIrreducible hG
  have hlog := Real.hasDerivAt_log hlam_pos.ne'
  have hcomp : HasDerivAt (tiltedCumulant P r)
      ((perronRoot (tiltedTransitionMatrix P r β))⁻¹ *
        (perronRoot (tiltedTransitionMatrix P r β) *
          flowExpectedReward r (stationaryTiltedDist P r β)
            (stationaryTiltedMatrix P r β))) β :=
    hlog.comp β (hasDerivAt_perronRoot_tiltedTransitionMatrix hP r β)
  have hval :
      (perronRoot (tiltedTransitionMatrix P r β))⁻¹ *
        (perronRoot (tiltedTransitionMatrix P r β) *
          flowExpectedReward r (stationaryTiltedDist P r β)
            (stationaryTiltedMatrix P r β)) =
        flowExpectedReward r (stationaryTiltedDist P r β)
          (stationaryTiltedMatrix P r β) := by
    field_simp [hlam_pos.ne']
  rwa [hval] at hcomp

/-- **Theorem 3.3 (`thm:s_delta_value`, `deriv` form)**: `Λ'_β = s_δ = E_{μ, p}[r]`. -/
theorem deriv_tiltedCumulant [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    deriv (tiltedCumulant P r) β =
      flowExpectedReward r (stationaryTiltedDist P r β)
        (stationaryTiltedMatrix P r β) :=
  (hasDerivAt_tiltedCumulant hP r β).deriv

end CumulantSensitivity

/-! ### 2. Perron–Frobenius asymptotics of `G_β^n` (Lemma 3.4) -/

section PerronFrobeniusLimit

variable {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]

/-- Multi-step Doob conjugation identity `(p ^ n)_{ab} = (G_β^n)_{ab} h_b / (λ_β^n h_a)`. -/
theorem stationaryTiltedMatrix_pow_apply
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ)
    (n : ℕ) (a b : Y) :
    (stationaryTiltedMatrix P r β ^ n) a b =
      ((tiltedTransitionMatrix P r β ^ n) a b *
          perronVec (tiltedTransitionMatrix P r β) b) /
        (perronRoot (tiltedTransitionMatrix P r β) ^ n *
          perronVec (tiltedTransitionMatrix P r β) a) := by
  set p := stationaryTiltedMatrix P r β
  set G := tiltedTransitionMatrix P r β
  have hG : G.IsIrreducible := isIrreducible_tiltedTransitionMatrix hP r β
  have hlam : perronRoot G ≠ 0 := (perronRoot_pos_of_isIrreducible hG).ne'
  induction n generalizing a b with
  | zero =>
    have hha : perronVec G a ≠ 0 := (perronVec_pos hG a).ne'
    by_cases hab : a = b
    · subst hab; simp [div_self hha]
    · simp [hab]
  | succ n ih =>
    rw [pow_succ', pow_succ', Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hha : perronVec G a ≠ 0 := (perronVec_pos hG a).ne'
    have hhk : perronVec G k ≠ 0 := (perronVec_pos hG k).ne'
    have hih : (p ^ n) k b = ((G ^ n) k b * perronVec G b) / (perronRoot G ^ n * perronVec G k) :=
      ih k b
    rw [hih]
    dsimp only [p]
    rw [stationaryTiltedMatrix_apply]
    dsimp only [G]
    have hstep :
        (G a k * perronVec G k / (perronRoot G * perronVec G a)) *
          ((G ^ n) k b * perronVec G b / (perronRoot G ^ n * perronVec G k)) =
          perronVec G k * (G a k * (G ^ n) k b * perronVec G b) /
            (perronVec G k * (perronRoot G ^ (n + 1) * perronVec G a)) := by
      rw [pow_succ]; ring
    rw [hstep, mul_div_mul_left _ _ hhk]

/-- Convergence of the `n`-step transition probabilities `(p ^ n) a b` of the stationary tilted
chain to `stationaryTiltedDist P r β b` when `P` is primitive. -/
theorem tendsto_stationaryTiltedMatrix_pow_apply
    {P : Matrix Y Y ℝ} (hP : P.IsPrimitive) (r : Matrix Y Y ℝ) (β : ℝ) (a b : Y) :
    Tendsto (fun n : ℕ ↦ (stationaryTiltedMatrix P r β ^ n) a b) atTop
      (𝓝 (stationaryTiltedDist P r β b)) := by
  set p := stationaryTiltedMatrix P r β
  set μ := stationaryTiltedDist P r β
  have hp_stoch : IsStochasticMatrix p :=
    isStochasticMatrix_stationaryTiltedMatrix hP.isIrreducible r β
  have hp_prim : p.IsPrimitive := isPrimitive_stationaryTiltedMatrix hP r β
  have hμ_prob : IsProbDist μ := isProbDist_stationaryTiltedDist hP.isIrreducible r β
  have hμ_stat : IsStationaryMeasure p μ :=
    isStationaryMeasure_stationaryTiltedDist hP.isIrreducible r β
  have hmix : Tendsto (fun n : ℕ ↦ 2 * p.maxTvDist μ n) atTop (𝓝 0) := by
    simpa using (hp_prim.tendsto_maxTvDist hp_stoch hμ_stat hμ_prob).const_mul (2 : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmix
  rw [Real.norm_eq_abs]
  calc |(p ^ n) a b - μ b|
      ≤ ∑ y : Y, |(p ^ n) a y - μ y| :=
        Finset.single_le_sum (f := fun y : Y ↦ |(p ^ n) a y - μ y|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ b)
    _ = 2 * tvDistVec ((p ^ n) a) μ := by rw [tvDistVec_apply]; ring
    _ ≤ 2 * Finset.univ.sup' Finset.univ_nonempty (fun x : Y ↦ tvDistVec ((p ^ n) x) μ) :=
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun x : Y ↦ tvDistVec ((p ^ n) x) μ) (Finset.mem_univ a))
          (by norm_num)
    _ = 2 * p.maxTvDist μ n := by rw [← Matrix.maxTvDist_eq_sup']

/-- **Lemma 3.4 (`lem:G_beta_perron_frobenius`, normalized limit form)**: for primitive `P`,
`λ_β^{-n} G_β^n → (g ⬝ᵥ h)⁻¹ • (h g^T)` as `n → ∞`. -/
theorem tendsto_inv_perronRoot_pow_smul_tiltedTransitionMatrix_pow
    {P : Matrix Y Y ℝ} (hP : P.IsPrimitive) (r : Matrix Y Y ℝ) (β : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (perronRoot (tiltedTransitionMatrix P r β) ^ n)⁻¹ •
          (tiltedTransitionMatrix P r β ^ n))
      atTop
      (𝓝 (((perronVec (tiltedTransitionMatrix P r β)ᵀ ⬝ᵥ
            perronVec (tiltedTransitionMatrix P r β))⁻¹) •
          Matrix.vecMulVec (perronVec (tiltedTransitionMatrix P r β))
            (perronVec (tiltedTransitionMatrix P r β)ᵀ))) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  set G := tiltedTransitionMatrix P r β
  have hG : G.IsIrreducible := isIrreducible_tiltedTransitionMatrix hP.isIrreducible r β
  have hlam : perronRoot G ≠ 0 := (perronRoot_pos_of_isIrreducible hG).ne'
  have hha : perronVec G a ≠ 0 := (perronVec_pos hG a).ne'
  have hhb : perronVec G b ≠ 0 := (perronVec_pos hG b).ne'
  have heq_entry : ∀ n : ℕ,
      ((perronRoot G ^ n)⁻¹ • (G ^ n)) a b =
        (stationaryTiltedMatrix P r β ^ n) a b * (perronVec G a / perronVec G b) := by
    intro n
    rw [Matrix.smul_apply, smul_eq_mul, stationaryTiltedMatrix_pow_apply hP.isIrreducible r β n a b]
    dsimp only [G]
    have hmul :
        ((G ^ n) a b * perronVec G b / (perronRoot G ^ n * perronVec G a)) *
          (perronVec G a / perronVec G b) =
          (perronVec G a * perronVec G b) * ((G ^ n) a b * (perronRoot G ^ n)⁻¹) /
            (perronVec G a * perronVec G b) := by
      rw [div_eq_mul_inv]; ring
    rw [hmul, mul_div_cancel_left₀ _ (mul_ne_zero hha hhb), mul_comm]
  have hlim_val :
      stationaryTiltedDist P r β b * (perronVec G a / perronVec G b) =
        (((perronVec Gᵀ ⬝ᵥ perronVec G)⁻¹) •
          Matrix.vecMulVec (perronVec G) (perronVec Gᵀ)) a b := by
    rw [stationaryTiltedDist_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    dsimp only [G]
    have hmul :
        (perronVec Gᵀ b * perronVec G b / (perronVec Gᵀ ⬝ᵥ perronVec G)) *
          (perronVec G a / perronVec G b) =
          perronVec G b * ((perronVec Gᵀ ⬝ᵥ perronVec G)⁻¹ * (perronVec G a * perronVec Gᵀ b)) /
            perronVec G b := by
      rw [div_eq_mul_inv]; ring
    rw [hmul, mul_div_cancel_left₀ _ hhb]
  simp_rw [heq_entry]
  rw [← hlim_val]
  exact (tendsto_stationaryTiltedMatrix_pow_apply hP r β a b).mul_const _

/-- **Lemma 3.4 (`lem:G_beta_perron_frobenius`, entrywise `o(λ_β^n)` form)**:
`(G_β^n)_{ab} = λ_β^n (g ⬝ᵥ h)⁻¹ h_a g_b + o(λ_β^n)` as `n → ∞`. -/
theorem isLittleO_tiltedTransitionMatrix_pow_apply_sub
    {P : Matrix Y Y ℝ} (hP : P.IsPrimitive) (r : Matrix Y Y ℝ) (β : ℝ) (a b : Y) :
    (fun n : ℕ ↦
      (tiltedTransitionMatrix P r β ^ n) a b -
        perronRoot (tiltedTransitionMatrix P r β) ^ n *
          ((perronVec (tiltedTransitionMatrix P r β)ᵀ ⬝ᵥ
              perronVec (tiltedTransitionMatrix P r β))⁻¹ *
            (perronVec (tiltedTransitionMatrix P r β) a *
              perronVec (tiltedTransitionMatrix P r β)ᵀ b))) =o[atTop]
      (fun n : ℕ ↦ perronRoot (tiltedTransitionMatrix P r β) ^ n) := by
  set G := tiltedTransitionMatrix P r β
  set lam := perronRoot G
  set l : ℝ :=
    (perronVec Gᵀ ⬝ᵥ perronVec G)⁻¹ * (perronVec G a * perronVec Gᵀ b)
  have hG : G.IsIrreducible := isIrreducible_tiltedTransitionMatrix hP.isIrreducible r β
  have hlam_pos : 0 < lam := perronRoot_pos_of_isIrreducible hG
  rw [isLittleO_iff_tendsto' (Eventually.of_forall fun n h0 ↦ absurd h0 (pow_pos hlam_pos n).ne')]
  have hmat := tendsto_inv_perronRoot_pow_smul_tiltedTransitionMatrix_pow hP r β
  have hentry : Tendsto (fun n : ℕ ↦ (lam ^ n)⁻¹ * (G ^ n) a b) atTop (𝓝 l) := by
    simpa [G, lam, l, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul] using
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat a) b
  have hlim : Tendsto (fun n : ℕ ↦ (lam ^ n)⁻¹ * (G ^ n) a b - l) atTop (𝓝 0) := by
    simpa [sub_self] using hentry.sub (tendsto_const_nhds (x := l))
  refine hlim.congr fun n ↦ ?_
  have hlamn : lam ^ n ≠ 0 := (pow_pos hlam_pos n).ne'
  rw [div_eq_inv_mul, mul_sub, inv_mul_cancel_left₀ hlamn]

end PerronFrobeniusLimit

/-! ### 3. Long-term convergence of non-stationary tilted transitions (Theorems 3.4 and 2.3) -/

section NonstationaryLimit

variable {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y]

/-- Normalized convergence of `λ_β^{-k} (G_β^k 1)` as `k → ∞` (Eq. (116) in Appendix E). -/
theorem tendsto_inv_perronRoot_pow_smul_pow_mulVec_one
    {P : Matrix Y Y ℝ} (hP : P.IsPrimitive) (r : Matrix Y Y ℝ) (β : ℝ) :
    Tendsto
      (fun k : ℕ ↦
        (perronRoot (tiltedTransitionMatrix P r β) ^ k)⁻¹ •
          ((tiltedTransitionMatrix P r β ^ k) *ᵥ (1 : Y → ℝ)))
      atTop
      (𝓝 (((perronVec (tiltedTransitionMatrix P r β)ᵀ ⬝ᵥ
              perronVec (tiltedTransitionMatrix P r β))⁻¹ *
            (perronVec (tiltedTransitionMatrix P r β)ᵀ ⬝ᵥ (1 : Y → ℝ))) •
          perronVec (tiltedTransitionMatrix P r β))) := by
  rw [tendsto_pi_nhds]
  intro a
  set G := tiltedTransitionMatrix P r β
  have hmat := tendsto_inv_perronRoot_pow_smul_tiltedTransitionMatrix_pow hP r β
  have hsum : Tendsto
      (fun k : ℕ ↦ ∑ b : Y, ((perronRoot G ^ k)⁻¹ • (G ^ k)) a b) atTop
      (𝓝 (∑ b : Y,
        (((perronVec Gᵀ ⬝ᵥ perronVec G)⁻¹) •
          Matrix.vecMulVec (perronVec G) (perronVec Gᵀ)) a b)) :=
    tendsto_finsetSum Finset.univ fun b _ ↦
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hmat a) b)
  refine (hsum.congr' (Eventually.of_forall fun k ↦ ?_)).trans_eq ?_
  · simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  · congr 1
    simp only [dotProduct, Pi.one_apply, mul_one, Matrix.smul_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, Pi.smul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring

private noncomputable def stepMatrixOfRemaining
    (P r : Matrix Y Y ℝ) (β : ℝ) (k : ℕ) : Matrix Y Y ℝ :=
  Matrix.of fun a b ↦
    tiltedTransitionMatrix P r β a b *
      ((tiltedTransitionMatrix P r β ^ k) *ᵥ (1 : Y → ℝ)) b /
      ((tiltedTransitionMatrix P r β ^ (k + 1)) *ᵥ (1 : Y → ℝ)) a

omit [Nonempty Y] in
private lemma tiltedStepMatrix_eq_stepMatrixOfRemaining
    (P r : Matrix Y Y ℝ) (β : ℝ) {m t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) :
    tiltedStepMatrix P r β m t = stepMatrixOfRemaining P r β (m - t) := by
  ext a b
  have hsub : m - (t - 1) = (m - t) + 1 := by omega
  simp [tiltedStepMatrix_apply, stepMatrixOfRemaining, backwardPotential_apply, hsub]

private lemma tendsto_stepMatrixOfRemaining
    {P : Matrix Y Y ℝ} (hP : P.IsPrimitive) (r : Matrix Y Y ℝ) (β : ℝ) :
    Tendsto (stepMatrixOfRemaining P r β) atTop (𝓝 (stationaryTiltedMatrix P r β)) := by
  refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
  set G := tiltedTransitionMatrix P r β
  have hG : G.IsIrreducible := isIrreducible_tiltedTransitionMatrix hP.isIrreducible r β
  have hlam_pos : 0 < perronRoot G := perronRoot_pos_of_isIrreducible hG
  have hlam : perronRoot G ≠ 0 := hlam_pos.ne'
  set c : ℝ :=
    (perronVec Gᵀ ⬝ᵥ perronVec G)⁻¹ * (perronVec Gᵀ ⬝ᵥ (1 : Y → ℝ))
  have hc_pos : 0 < c := by
    refine mul_pos (inv_pos.mpr (dotProduct_perronVec_transpose_pos hG)) ?_
    rw [dotProduct]
    exact Finset.sum_pos (fun i _ ↦ by simpa using perronVec_pos hG.transpose i)
      Finset.univ_nonempty
  have hvec := tendsto_inv_perronRoot_pow_smul_pow_mulVec_one hP r β
  have hnum : Tendsto
      (fun k : ℕ ↦ ((perronRoot G ^ k)⁻¹ • ((G ^ k) *ᵥ (1 : Y → ℝ))) b) atTop
      (𝓝 (c * perronVec G b)) := by
    simpa [c, Pi.smul_apply, smul_eq_mul] using tendsto_pi_nhds.mp hvec b
  have hden : Tendsto
      (fun k : ℕ ↦ perronRoot G *
        ((perronRoot G ^ (k + 1))⁻¹ • ((G ^ (k + 1)) *ᵥ (1 : Y → ℝ))) a) atTop
      (𝓝 (perronRoot G * (c * perronVec G a))) := by
    have hshift_raw := (tendsto_pi_nhds.mp hvec a).comp (tendsto_add_atTop_nat 1)
    simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul] at hshift_raw
    exact hshift_raw.const_mul (perronRoot G)
  have hden_ne : perronRoot G * (c * perronVec G a) ≠ 0 :=
    mul_ne_zero hlam (mul_ne_zero hc_pos.ne' (perronVec_pos hG a).ne')
  have hquot : Tendsto
      (fun k : ℕ ↦
        G a b * (((perronRoot G ^ k)⁻¹ • ((G ^ k) *ᵥ (1 : Y → ℝ))) b /
          (perronRoot G * ((perronRoot G ^ (k + 1))⁻¹ • ((G ^ (k + 1)) *ᵥ (1 : Y → ℝ))) a)))
      atTop (𝓝 (G a b * ((c * perronVec G b) / (perronRoot G * (c * perronVec G a))))) :=
    (hnum.div hden hden_ne).const_mul (G a b)
  have hlim_eq :
      G a b * ((c * perronVec G b) / (perronRoot G * (c * perronVec G a))) =
        stationaryTiltedMatrix P r β a b := by
    rw [stationaryTiltedMatrix_apply]
    dsimp only [G]
    field_simp [hc_pos.ne', hlam, (perronVec_pos hG a).ne']
  rw [hlim_eq] at hquot
  refine hquot.congr fun k ↦ ?_
  have hlamk : perronRoot G ^ k ≠ 0 := (pow_pos hlam_pos k).ne'
  simp only [stepMatrixOfRemaining, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
  dsimp only [G]
  have hstep :
      tiltedTransitionMatrix P r β a b *
          ((tiltedTransitionMatrix P r β ^ k) *ᵥ (1 : Y → ℝ)) b /
        ((tiltedTransitionMatrix P r β ^ (k + 1)) *ᵥ (1 : Y → ℝ)) a =
        (perronRoot (tiltedTransitionMatrix P r β) ^ (k + 1)) *
          (tiltedTransitionMatrix P r β a b *
            ((tiltedTransitionMatrix P r β ^ k) *ᵥ (1 : Y → ℝ)) b) /
          ((perronRoot (tiltedTransitionMatrix P r β) ^ (k + 1)) *
            ((tiltedTransitionMatrix P r β ^ (k + 1)) *ᵥ (1 : Y → ℝ)) a) :=
    (mul_div_mul_left _ _ (pow_pos hlam_pos (k + 1)).ne').symm
  rw [hstep, pow_succ']
  have hmul_num :
      (perronRoot (tiltedTransitionMatrix P r β) *
          perronRoot (tiltedTransitionMatrix P r β) ^ k) *
        (tiltedTransitionMatrix P r β a b *
          ((tiltedTransitionMatrix P r β ^ k) *ᵥ (1 : Y → ℝ)) b) =
        tiltedTransitionMatrix P r β a b *
          ((perronRoot (tiltedTransitionMatrix P r β) ^ k) *
            ((tiltedTransitionMatrix P r β ^ k) *ᵥ (1 : Y → ℝ)) b) *
          perronRoot (tiltedTransitionMatrix P r β) := by
    ring
  rw [hmul_num]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- General filter-indexed convergence of the non-stationary tilted transition matrix
`tiltedStepMatrix P r β (m i) (t i)` to `stationaryTiltedMatrix P r β` whenever `1 ≤ t i ≤ m i`
eventually and `m i - t i → ∞`. -/
theorem tendsto_tiltedStepMatrix_along {ι : Type*} {l : Filter ι}
    {P : Matrix Y Y ℝ} (hP : P.IsPrimitive) (r : Matrix Y Y ℝ) (β : ℝ)
    {m t : ι → ℕ} (ht1 : ∀ᶠ i in l, 1 ≤ t i) (htm : ∀ᶠ i in l, t i ≤ m i)
    (hrem : Tendsto (fun i ↦ m i - t i) l atTop) :
    Tendsto (fun i ↦ tiltedStepMatrix P r β (m i) (t i)) l
      (𝓝 (stationaryTiltedMatrix P r β)) := by
  refine ((tendsto_stepMatrixOfRemaining hP r β).comp hrem).congr' ?_
  filter_upwards [ht1, htm] with i h1 hm
  exact (tiltedStepMatrix_eq_stepMatrixOfRemaining P r β h1 hm).symm

/-- **Theorem 3.5 (`thm:p_relation`)**: for `1 ≤ t m ≤ m` with `m - t m → ∞`, the time-`t`
tilted transition matrix `tiltedStepMatrix P r β m (t m)` converges to the optimal stationary
tilted matrix `stationaryTiltedMatrix P r β`. -/
theorem tendsto_tiltedStepMatrix
    {P : Matrix Y Y ℝ} (hP : P.IsPrimitive) (r : Matrix Y Y ℝ) (β : ℝ)
    {t : ℕ → ℕ} (ht1 : ∀ᶠ m in atTop, 1 ≤ t m) (htm : ∀ᶠ m in atTop, t m ≤ m)
    (hrem : Tendsto (fun m ↦ m - t m) atTop atTop) :
    Tendsto (fun m ↦ tiltedStepMatrix P r β m (t m)) atTop
      (𝓝 (stationaryTiltedMatrix P r β)) :=
  tendsto_tiltedStepMatrix_along hP r β ht1 htm hrem

/-- **Theorem 2.3 (`thm:p_convergence_informal`)**: for any two time schedules `t₁, t₂` with
`1 ≤ t₁ m, t₂ m ≤ m`, `m - t₁ m → ∞`, and `m - t₂ m → ∞`, both `p^{(t₁)}` and `p^{(t₂)}`
converge to `stationaryTiltedMatrix P r β` (and hence have the same limit as `m → ∞`). -/
theorem tendsto_tiltedStepMatrix_two_times
    {P : Matrix Y Y ℝ} (hP : P.IsPrimitive) (r : Matrix Y Y ℝ) (β : ℝ)
    {t₁ t₂ : ℕ → ℕ}
    (ht₁1 : ∀ᶠ m in atTop, 1 ≤ t₁ m) (ht₁m : ∀ᶠ m in atTop, t₁ m ≤ m)
    (hrem₁ : Tendsto (fun m ↦ m - t₁ m) atTop atTop)
    (ht₂1 : ∀ᶠ m in atTop, 1 ≤ t₂ m) (ht₂m : ∀ᶠ m in atTop, t₂ m ≤ m)
    (hrem₂ : Tendsto (fun m ↦ m - t₂ m) atTop atTop) :
    Tendsto (fun m ↦ tiltedStepMatrix P r β m (t₁ m)) atTop
      (𝓝 (stationaryTiltedMatrix P r β)) ∧
    Tendsto (fun m ↦ tiltedStepMatrix P r β m (t₂ m)) atTop
      (𝓝 (stationaryTiltedMatrix P r β)) :=
  ⟨tendsto_tiltedStepMatrix hP r β ht₁1 ht₁m hrem₁,
   tendsto_tiltedStepMatrix hP r β ht₂1 ht₂m hrem₂⟩

end NonstationaryLimit

end Papers.arxiv_2610_01828
