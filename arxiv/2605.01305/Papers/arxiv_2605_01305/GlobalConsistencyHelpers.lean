module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himanshu Kumar Dwivedi, Matthias Ehrhardt,
   Rajeev, "Alikhanov-XfPINNs: Adaptive Physics-Informed Learning for Nonlinear Fractional PDEs
   on Nonuniform Meshes", arXiv:2605.01305, https://arxiv.org/abs/2605.01305. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01305.FastConsistency
public import Papers.arxiv_2605_01305.ShiftedTruncationError

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Alikhanov Consistency Helpers

Integrability, kernel, Gamma, Peano, and complementary-kernel tail estimates for Theorem 2.4
(`arXiv:2605.01305`, <https://arxiv.org/abs/2605.01305>), under standard Lean axioms.

## Main declarations

* `intervalIntegrable_sq_mul_abs_of_bd`, `rpow_sub_two_le_two_mul_rpow_sub_three`,
  `alikhanovKernel_diag_le_of_M1`, `localStep_congr`, `gamma_two_sub_le_one`,
  `rpow_le_max_one_rpow`, `integral_first_sq_mul_abs_le`, `peanoLocBound_first_le`,
  `loc_tail_bound`, `hisLeft_tail_bound`, `hisRight_bound` (in `Papers.«arxiv-2605.01305»`).
-/

namespace Papers.arxiv_2605_01305

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology Interval

section Helpers

private lemma sq_mul_rpow_sub_three {s υ : ℝ} (hs : 0 < s) :
    s ^ 2 * s ^ (υ - 3) = s ^ (υ - 1) := by
  rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs]
  congr 1; ring

/-- From $v''' \in C((0, T])$ and $|v'''(s)| \le C_v(1 + s^{\upsilon - 3})$ with $\upsilon > 0$,
the weighted third derivative $s \mapsto s^2 |v'''(s)|$ is interval integrable on $[0, T]$. -/
theorem intervalIntegrable_sq_mul_abs_of_bd {T υ Cv : ℝ} (hT : 0 < T) (hυ0 : 0 < υ)
    {v3 : ℝ → ℝ} (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3))) :
    IntervalIntegrable (fun s ↦ s ^ 2 * |v3 s|) volume 0 T := by
  have hint_dom : IntervalIntegrable (fun s : ℝ ↦ Cv * (s ^ 2 + s ^ (υ - 1))) volume 0 T :=
    (((continuous_pow 2).intervalIntegrable 0 T).add
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul Cv
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le] at hint_dom ⊢
  have hmeas : AEStronglyMeasurable (fun s ↦ s ^ 2 * |v3 s|) (volume.restrict (Ioc 0 T)) :=
    ((continuousOn_pow 2).mul hv3_cont.abs).aestronglyMeasurable measurableSet_Ioc
  refine hint_dom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hle : s ^ 2 * |v3 s| ≤ Cv * (s ^ 2 + s ^ (υ - 1)) := by
    calc s ^ 2 * |v3 s|
        ≤ s ^ 2 * (Cv * (1 + s ^ (υ - 3))) :=
          mul_le_mul_of_nonneg_left (hv3_bd s hs) (sq_nonneg s)
      _ = Cv * (s ^ 2 + s ^ 2 * s ^ (υ - 3)) := by ring
      _ = Cv * (s ^ 2 + s ^ (υ - 1)) := by rw [sq_mul_rpow_sub_three hs.1]
  have hnn : 0 ≤ s ^ 2 * |v3 s| := mul_nonneg (sq_nonneg s) (abs_nonneg _)
  simpa only [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (hnn.trans hle)] using hle

/-- Singularity comparison for the printed $t^{\upsilon - 2}$ third-derivative hypothesis:
for $s > 0$ and $\upsilon < 1$, $1 + s^{\upsilon - 2} \le 2(1 + s^{\upsilon - 3})$. -/
theorem rpow_sub_two_le_two_mul_rpow_sub_three {s υ : ℝ} (hs : 0 < s) (hυ1 : υ < 1) :
    1 + s ^ (υ - 2) ≤ 2 * (1 + s ^ (υ - 3)) := by
  rcases le_or_gt s 1 with hs1 | h1s
  · have hpow : s ^ (υ - 2) ≤ s ^ (υ - 3) := by
      have hmul : s ^ (υ - 2) = s * s ^ (υ - 3) := by
        rw [mul_comm, ← Real.rpow_add_one hs.ne']; congr 1; ring
      rw [hmul]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hs.le _) hs1
    linarith [Real.rpow_nonneg hs.le (υ - 3)]
  · have hpow : s ^ (υ - 2) ≤ 1 := by
      simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one h1s.le (by linarith : υ - 2 ≤ 0)
    linarith [Real.rpow_nonneg hs.le (υ - 3)]

/-- Diagonal Alikhanov kernel upper bound under **M1**: for $0 < \alpha < 1$ and $1 \le i \le K$,
$\mathcal{D}^{(0,i)} \le \frac{3}{2} \frac{\tau_i^{-\alpha}}{\Gamma(2 - \alpha)}$. -/
theorem alikhanovKernel_diag_le_of_M1 {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ℕ) (hi1 : 1 ≤ i) (hiK : i ≤ K) :
    alikhanovKernel G α i i hi1 hiK hi1 le_rfl ≤
      (3 / 2 : ℝ) * (G.localStep i hi1 hiK) ^ (-α) / Real.Gamma (2 - α) := by
  have hup := lemma21_a_upper G hM1 hα0 hα1 i hi1 hiK
  rw [integral_rlKernel_sub_diag_eq G hα1 i hi1 hiK] at hup
  have hτ_pos := G.localStep_pos i hi1 hiK
  have hpow : (G.localStep i hi1 hiK)⁻¹ * (G.localStep i hi1 hiK) ^ (1 - α) =
      (G.localStep i hi1 hiK) ^ (-α) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hτ_pos]; congr 1; ring
  refine hup.trans_eq ?_
  calc ((3 : ℝ) / (2 * G.localStep i hi1 hiK)) *
        ((G.localStep i hi1 hiK) ^ (1 - α) / Real.Gamma (2 - α))
      = (3 / 2 : ℝ) * (((G.localStep i hi1 hiK)⁻¹ * (G.localStep i hi1 hiK) ^ (1 - α)) /
          Real.Gamma (2 - α)) := by ring
    _ = (3 / 2 : ℝ) * (G.localStep i hi1 hiK) ^ (-α) / Real.Gamma (2 - α) := by
        rw [hpow]; ring

/-- Congruence for `NonuniformTimeGrid.localStep` under equal step indices. -/
theorem localStep_congr {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K) {j k : ℕ}
    (hjk : j = k) (hj1 : 1 ≤ j) (hjK : j ≤ K) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    G.localStep j hj1 hjK = G.localStep k hk1 hkK := by
  subst hjk; rfl

/-- Upper bound $\Gamma(2 - \alpha) \le 1$ for $0 < \alpha < 1$ by convexity of $\Gamma$. -/
theorem gamma_two_sub_le_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.Gamma (2 - α) ≤ 1 := by
  have hconv := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) hα0.le (sub_pos.mpr hα1).le (by ring)
  have hpt : α • (1 : ℝ) + (1 - α) • (2 : ℝ) = 2 - α := by simp only [smul_eq_mul]; ring
  rw [hpt, Real.Gamma_one, Real.Gamma_two, smul_eq_mul, smul_eq_mul] at hconv
  linarith

/-- Envelope bound $x^a \le \max\{1, x^b\}$ for $x \ge 0$ and $0 \le a \le b$. -/
theorem rpow_le_max_one_rpow {x a b : ℝ} (hx : 0 ≤ x) (ha0 : 0 ≤ a) (hab : a ≤ b) :
    x ^ a ≤ max 1 (x ^ b) := by
  rcases le_or_gt x 1 with hx1 | h1x
  · exact (Real.rpow_le_rpow hx hx1 ha0).trans (by simp)
  · exact (Real.rpow_le_rpow_of_exponent_le h1x.le hab).trans (le_max_right _ _)

private lemma integral_sub_left_sq {a b : ℝ} :
    ∫ s in a..b, (s - a) ^ 2 = (b - a) ^ 3 / 3 := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ (s - a) ^ 3 / 3) ((x - a) ^ 2) x :=
    fun x _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s - a) 1 x := by
        simpa using (hasDerivAt_id x).sub_const a
      simpa [Function.comp_def] using ((hasDerivAt_pow 3 (x - a)).comp x h1).div_const 3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
  ring

private lemma integral_right_sub_sq {a b : ℝ} :
    ∫ s in a..b, (b - s) ^ 2 = (b - a) ^ 3 / 3 := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ -((b - s) ^ 3 / 3)) ((b - x) ^ 2) x :=
    fun x _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ b - s) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub b
      have h3 : HasDerivAt (fun s : ℝ ↦ (b - s) ^ 3) (3 * (b - x) ^ 2 * (-1)) x :=
        (hasDerivAt_pow 3 (b - x)).comp x h1
      convert (h3.div_const 3).neg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
  ring

private lemma integral_right_sub_lin {a b : ℝ} :
    ∫ s in a..b, (b - s) = (b - a) ^ 2 / 2 := by
  have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun s : ℝ ↦ -((b - s) ^ 2 / 2)) (b - x) x :=
    fun x _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ b - s) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub b
      have h2 : HasDerivAt (fun s : ℝ ↦ (b - s) ^ 2) (2 * (b - x) ^ 1 * (-1)) x :=
        (hasDerivAt_pow 2 (b - x)).comp x h1
      convert (h2.div_const 2).neg using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable]
  ring

private lemma abs_v3_le_on_Icc_of_pos {T υ Cv : ℝ} (hυ1 : υ < 1) (hCv : 0 < Cv)
    {v3 : ℝ → ℝ} (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3)))
    {a s : ℝ} (ha0 : 0 < a) (has : a ≤ s) (hsT : s ≤ T) :
    |v3 s| ≤ Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3) := by
  have hs_pos : 0 < s := ha0.trans_le has
  have haT : a ≤ T := has.trans hsT
  have h1 : s ^ (υ - 3) ≤ a ^ (υ - 3) :=
    Real.rpow_le_rpow_of_nonpos ha0 has (by linarith)
  have h2 : 1 ≤ T ^ (3 - υ) * a ^ (υ - 3) := by
    have hmul : a ^ (3 - υ) * a ^ (υ - 3) = 1 := by
      rw [← Real.rpow_add ha0, show (3 - υ) + (υ - 3) = 0 by ring, Real.rpow_zero]
    rw [← hmul]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow ha0.le haT (by linarith : 0 ≤ 3 - υ)) (Real.rpow_nonneg ha0.le _)
  calc |v3 s| ≤ Cv * (1 + s ^ (υ - 3)) := hv3_bd s ⟨hs_pos, hsT⟩
    _ ≤ Cv * (T ^ (3 - υ) * a ^ (υ - 3) + a ^ (υ - 3)) :=
        mul_le_mul_of_nonneg_left (add_le_add h2 h1) hCv.le
    _ = Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3) := by ring

private lemma integral_sub_left_sq_mul_abs_le {T υ Cv : ℝ} (hυ1 : υ < 1) (hCv : 0 < Cv)
    {v3 : ℝ → ℝ} (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3)))
    {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hbT : b ≤ T) :
    ∫ s in a..b, (s - a) ^ 2 * |v3 s| ≤
      Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3) * ((b - a) ^ 3 / 3) := by
  let M := Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3)
  have hv3_ab : ContinuousOn v3 (Icc a b) :=
    hv3_cont.mono fun s hs ↦ ⟨ha0.trans_le hs.1, hs.2.trans hbT⟩
  have hiL : IntervalIntegrable (fun s ↦ (s - a) ^ 2 * |v3 s|) volume a b :=
    (((continuousOn_id.sub continuousOn_const).pow 2).mul hv3_ab.abs).intervalIntegrable_of_Icc
      hab
  have hiR : IntervalIntegrable (fun s ↦ (s - a) ^ 2 * M) volume a b :=
    ((Continuous.continuousOn (by fun_prop)).mul continuousOn_const).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hiL hiR fun s hs ↦
    mul_le_mul_of_nonneg_left
      (abs_v3_le_on_Icc_of_pos hυ1 hCv hv3_bd ha0 hs.1 (hs.2.trans hbT)) (sq_nonneg _)
  rw [intervalIntegral.integral_mul_const, integral_sub_left_sq] at hmono
  exact hmono.trans_eq (by dsimp only [M]; ring)

private lemma integral_right_sub_sq_mul_abs_le {T υ Cv : ℝ} (hυ1 : υ < 1) (hCv : 0 < Cv)
    {v3 : ℝ → ℝ} (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3)))
    {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hbT : b ≤ T) :
    ∫ s in a..b, (b - s) ^ 2 * |v3 s| ≤
      Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3) * ((b - a) ^ 3 / 3) := by
  let M := Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3)
  have hv3_ab : ContinuousOn v3 (Icc a b) :=
    hv3_cont.mono fun s hs ↦ ⟨ha0.trans_le hs.1, hs.2.trans hbT⟩
  have hiL : IntervalIntegrable (fun s ↦ (b - s) ^ 2 * |v3 s|) volume a b :=
    (((continuousOn_const.sub continuousOn_id).pow 2).mul hv3_ab.abs).intervalIntegrable_of_Icc
      hab
  have hiR : IntervalIntegrable (fun s ↦ (b - s) ^ 2 * M) volume a b :=
    ((Continuous.continuousOn (by fun_prop)).mul continuousOn_const).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hab hiL hiR fun s hs ↦
    mul_le_mul_of_nonneg_left
      (abs_v3_le_on_Icc_of_pos hυ1 hCv hv3_bd ha0 hs.1 (hs.2.trans hbT)) (sq_nonneg _)
  rw [intervalIntegral.integral_mul_const, integral_right_sub_sq] at hmono
  exact hmono.trans_eq (by dsimp only [M]; ring)

private lemma localStep_neg_rpow_mul_stepRatio_div_le {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ℕ) (hi1 : 1 ≤ i) (hiK : i + 1 ≤ K) :
    (G.localStep i hi1 (Nat.le_of_succ_le hiK)) ^ (-α) *
        (G.stepRatio i hi1 hiK / (1 + G.stepRatio i hi1 hiK)) ≤
      (G.localStep (i + 1) (Nat.le_add_left 1 i) hiK) ^ (-α) := by
  let ρ := G.stepRatio i hi1 hiK
  let τi := G.localStep i hi1 (Nat.le_of_succ_le hiK)
  let τi1 := G.localStep (i + 1) (Nat.le_add_left 1 i) hiK
  have hρ_pos : 0 < ρ := G.stepRatio_pos i hi1 hiK
  have hτi1_pos : 0 < τi1 := G.localStep_pos (i + 1) (Nat.le_add_left 1 i) hiK
  have hτi_eq : τi = ρ * τi1 := by
    dsimp [τi, τi1, ρ]; rw [G.stepRatio_def, div_mul_cancel₀ _ hτi1_pos.ne']
  have hrpow_mul : τi ^ (-α) * ρ = τi1 ^ (-α) * ρ ^ (1 - α) := by
    rw [hτi_eq, Real.mul_rpow hρ_pos.le hτi1_pos.le]
    have hρ_comb : ρ ^ (-α) * ρ = ρ ^ (1 - α) := by
      rw [← Real.rpow_add_one hρ_pos.ne']; congr 1; ring
    calc (ρ ^ (-α) * τi1 ^ (-α)) * ρ = τi1 ^ (-α) * (ρ ^ (-α) * ρ) := by ring
      _ = τi1 ^ (-α) * ρ ^ (1 - α) := by rw [hρ_comb]
  have hfrac_le : ρ ^ (1 - α) / (1 + ρ) ≤ 1 := by
    rw [div_le_one (by linarith)]
    rcases le_or_gt ρ 1 with hρ1 | h1ρ
    · exact (Real.rpow_le_rpow hρ_pos.le hρ1 (sub_pos.mpr hα1).le).trans (by simp; linarith)
    · exact (Real.rpow_le_rpow_of_exponent_le h1ρ.le (by linarith : 1 - α ≤ 1)).trans (by simp)
  calc τi ^ (-α) * (ρ / (1 + ρ))
      = (τi ^ (-α) * ρ) / (1 + ρ) := by ring
    _ = τi1 ^ (-α) * (ρ ^ (1 - α) / (1 + ρ)) := by rw [hrpow_mul]; ring
    _ ≤ τi1 ^ (-α) * 1 := mul_le_mul_of_nonneg_left hfrac_le (Real.rpow_nonneg hτi1_pos.le _)
    _ = τi1 ^ (-α) := mul_one _

private lemma sum_subset_complementaryKernel_mul_timeLevel_rpow_neg_le {T : ℝ} {K : ℕ}
    (G : NonuniformTimeGrid T K) (hM1 : MeshStepRatioBound G) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 k) :
    ∑ i ∈ S.attach,
        complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp (hS i.2)).1 (Finset.mem_Icc.mp (hS i.2)).2 *
          (G.timeLevel i.1 ((Finset.mem_Icc.mp (hS i.2)).2.trans hkK)) ^ (-α) ≤
      (11 / 4 : ℝ) * Real.Gamma (1 - α) := by
  classical
  let f : ℕ → ℝ := fun i ↦
    if hi : 1 ≤ i ∧ i ≤ k then
      complementaryKernel G α k i hk1 hkK hi.1 hi.2 *
        (G.timeLevel i (hi.2.trans hkK)) ^ (-α)
    else 0
  have h1 : (∑ i ∈ S.attach,
      complementaryKernel G α k i.1 hk1 hkK
        (Finset.mem_Icc.mp (hS i.2)).1 (Finset.mem_Icc.mp (hS i.2)).2 *
        (G.timeLevel i.1 ((Finset.mem_Icc.mp (hS i.2)).2.trans hkK)) ^ (-α)) =
      ∑ i ∈ S, f i := by
    rw [← Finset.sum_attach S f]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := Finset.mem_Icc.mp (hS i.2)
    simp only [f, dite_eq_left hi]
  have hIco : Finset.Icc 1 k = Finset.Ico 1 (k + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have h2 : ∑ i ∈ S, f i ≤ ∑ i ∈ Finset.Ico 1 (k + 1), f i := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (hIco ▸ hS) fun i _ _ ↦ ?_
    by_cases hi : 1 ≤ i ∧ i ≤ k
    · simp only [f, dite_eq_left hi]
      exact mul_nonneg (complementaryKernel_pos G hM1 hα0 hα1 k i hk1 hkK hi.1 hi.2).le
        (Real.rpow_nonneg (G.timeLevel_nonneg _ _) _)
    · simp only [f, dite_eq_right hi, le_rfl]
  exact h1.trans_le (h2.trans (sum_complementaryKernel_mul_timeLevel_rpow_neg_le G hM1 hα0 hα1
    k hk1 hkK))

/-- Weighted first-step Peano integral bound: $\int_0^b s^2 |v'''(s)|\,ds \le
C_v(1 + T^{3 - \upsilon}) b^\upsilon / \upsilon$. -/
theorem integral_first_sq_mul_abs_le {T υ Cv : ℝ} (hT : 0 < T) (hυ0 : 0 < υ)
    (hυ3 : υ < 3) {v3 : ℝ → ℝ} (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3))) {b : ℝ} (hb0 : 0 ≤ b)
    (hbT : b ≤ T) :
    ∫ s in (0 : ℝ)..b, s ^ 2 * |v3 s| ≤ Cv * (1 + T ^ (3 - υ)) * b ^ υ / υ := by
  have hdom : IntervalIntegrable (fun s : ℝ ↦ Cv * (1 + T ^ (3 - υ)) * s ^ (υ - 1)) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
  have hint := (intervalIntegrable_sq_mul_abs_of_bd hT hυ0 hv3_cont hv3_bd).mono_set
    (by rw [uIcc_of_le hb0, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hbT)
  have hmono : ∫ s in (0 : ℝ)..b, s ^ 2 * |v3 s| ≤
      ∫ s in (0 : ℝ)..b, Cv * (1 + T ^ (3 - υ)) * s ^ (υ - 1) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hb0 hint hdom fun s hs ↦ ?_
    have hsT : s ∈ Ioc 0 T := ⟨hs.1, hs.2.le.trans hbT⟩
    have hpow_T : s ^ (3 - υ) ≤ T ^ (3 - υ) :=
      Real.rpow_le_rpow hs.1.le hsT.2 (sub_nonneg.mpr hυ3.le)
    have hpow_split : s ^ 2 = s ^ (3 - υ) * s ^ (υ - 1) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_add hs.1]; congr 1; ring
    have hCv_nn : 0 ≤ Cv := nonneg_of_mul_nonneg_left
      ((abs_nonneg (v3 s)).trans (hv3_bd s hsT))
      (add_pos zero_lt_one (Real.rpow_pos_of_pos hs.1 _))
    have hs_pow_nn : 0 ≤ s ^ (υ - 1) := Real.rpow_nonneg hs.1.le _
    calc s ^ 2 * |v3 s|
        ≤ s ^ 2 * (Cv * (1 + s ^ (υ - 3))) :=
          mul_le_mul_of_nonneg_left (hv3_bd s hsT) (sq_nonneg s)
      _ = Cv * (s ^ 2 + s ^ 2 * s ^ (υ - 3)) := by ring
      _ = Cv * (s ^ (3 - υ) * s ^ (υ - 1) + s ^ (υ - 1)) := by
          rw [sq_mul_rpow_sub_three hs.1, hpow_split]
      _ ≤ Cv * (T ^ (3 - υ) * s ^ (υ - 1) + s ^ (υ - 1)) := by gcongr
      _ = Cv * (1 + T ^ (3 - υ)) * s ^ (υ - 1) := by ring
  have heval : ∫ s in (0 : ℝ)..b, Cv * (1 + T ^ (3 - υ)) * s ^ (υ - 1) =
      Cv * (1 + T ^ (3 - υ)) * b ^ υ / υ := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    have hexp : υ - 1 + 1 = υ := by ring
    rw [hexp, Real.zero_rpow hυ0.ne', sub_zero]; ring
  exact hmono.trans_eq heval

/-- First-step local Peano remainder bound:
$\mathcal{P}_{\mathrm{loc}}^1[v] \le 3 C_v (1 + T^{3 - \upsilon}) \tau_1^\upsilon / \upsilon$. -/
theorem peanoLocBound_first_le {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {υ Cv : ℝ} (hυ0 : 0 < υ) (hυ1 : υ < 1) (h1K : 1 ≤ K)
    {v3 : ℝ → ℝ} (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3))) :
    peanoLocBound G v3 1 le_rfl h1K ≤
      3 * Cv * (1 + T ^ (3 - υ)) * (G.localStep 1 le_rfl h1K) ^ υ / υ := by
  have hT_pos : 0 < T := G.T_pos h1K
  let τ₁ := G.localStep 1 le_rfl h1K
  have hτ₁_pos : 0 < τ₁ := G.localStep_pos 1 le_rfl h1K
  have hτ₁_le_T : τ₁ ≤ T := G.localStep_le_T 1 le_rfl h1K
  have ht0 : G.timeLevel (1 - 1) ((Nat.sub_le 1 1).trans h1K) = 0 :=
    (G.timeLevel_congr (Nat.sub_self 1) _ (Nat.zero_le K)).trans G.timeLevel_zero
  have ht1 : G.timeLevel 1 h1K = τ₁ := by simp only [τ₁, G.localStep_def, ht0, sub_zero]
  have hint_all := intervalIntegrable_sq_mul_abs_of_bd hT_pos hυ0 hv3_cont hv3_bd
  have hint_1 : IntervalIntegrable (fun s ↦ s ^ 2 * |v3 s|) volume 0 (τ₁ / 2) :=
    hint_all.mono_set (by
      rw [uIcc_of_le (by positivity), uIcc_of_le hT_pos.le]
      exact Icc_subset_Icc_right (by linarith))
  have hint_2 : IntervalIntegrable (fun s ↦ s ^ 2 * |v3 s|) volume (τ₁ / 2) τ₁ :=
    hint_all.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hT_pos.le]
      exact Icc_subset_Icc (by positivity) hτ₁_le_T)
  have hint_R : IntervalIntegrable (fun s ↦ (τ₁ - s) * |v3 s|) volume (τ₁ / 2) τ₁ := by
    have hv3_c : ContinuousOn v3 (Icc (τ₁ / 2) τ₁) :=
      hv3_cont.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2.trans hτ₁_le_T⟩
    exact ((continuousOn_const.sub continuousOn_id).mul hv3_c.abs).intervalIntegrable_of_Icc
      (by linarith)
  have hR_le : τ₁ * ∫ s in (τ₁ / 2)..τ₁, (τ₁ - s) * |v3 s| ≤
      2 * ∫ s in (τ₁ / 2)..τ₁, s ^ 2 * |v3 s| := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      (hint_R.const_mul τ₁) (hint_2.const_mul 2) fun s hs ↦ ?_
    have hprod : τ₁ * (τ₁ - s) ≤ 2 * s ^ 2 := by nlinarith [hs.1, hs.2]
    calc τ₁ * ((τ₁ - s) * |v3 s|) = (τ₁ * (τ₁ - s)) * |v3 s| := by ring
      _ ≤ (2 * s ^ 2) * |v3 s| := mul_le_mul_of_nonneg_right hprod (abs_nonneg _)
      _ = 2 * (s ^ 2 * |v3 s|) := by ring
  have h1_nn : 0 ≤ ∫ s in (0 : ℝ)..(τ₁ / 2), s ^ 2 * |v3 s| :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ by positivity
  have hsum_le : (∫ s in (0 : ℝ)..(τ₁ / 2), s ^ 2 * |v3 s|) +
      τ₁ * ∫ s in (τ₁ / 2)..τ₁, (τ₁ - s) * |v3 s| ≤
      2 * ∫ s in (0 : ℝ)..τ₁, s ^ 2 * |v3 s| := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint_1 hint_2
    linarith
  have hmain := integral_first_sq_mul_abs_le hT_pos hυ0 (by linarith : υ < 3) hv3_cont hv3_bd
    hτ₁_pos.le hτ₁_le_T
  rw [peanoLocBound_def, ht0, ht1]
  simp only [sub_zero, zero_add]
  calc (3 / 2 : ℝ) * ((∫ s in (0 : ℝ)..(τ₁ / 2), s ^ 2 * |v3 s|) +
        τ₁ * ∫ s in (τ₁ / 2)..τ₁, (τ₁ - s) * |v3 s|)
      ≤ (3 / 2 : ℝ) * (2 * ∫ s in (0 : ℝ)..τ₁, s ^ 2 * |v3 s|) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = 3 * ∫ s in (0 : ℝ)..τ₁, s ^ 2 * |v3 s| := by ring
    _ ≤ 3 * (Cv * (1 + T ^ (3 - υ)) * τ₁ ^ υ / υ) :=
        mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = 3 * Cv * (1 + T ^ (3 - υ)) * τ₁ ^ υ / υ := by ring

private lemma peanoLocBound_step_le {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    {υ Cv : ℝ} (hυ1 : υ < 1) (hCv : 0 < Cv) (n : ℕ) (hn2 : 2 ≤ n) (hnK : n ≤ K)
    {v3 : ℝ → ℝ} (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3))) :
    peanoLocBound G v3 n (by omega) hnK ≤
      (1 / 4 : ℝ) * Cv * (1 + T ^ (3 - υ)) *
        (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans hnK)) ^ (υ - 3) *
        (G.localStep n (by omega) hnK) ^ 3 := by
  have hn1 : 1 ≤ n := by omega
  have hnm1K : n - 1 ≤ K := (Nat.sub_le n 1).trans hnK
  let a := G.timeLevel (n - 1) hnm1K
  let b := G.timeLevel n hnK
  let m := (a + b) / 2
  let τn := G.localStep n hn1 hnK
  let M := Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3)
  have ha_pos : 0 < a := G.timeLevel_pos (by omega) hnm1K
  have hab : a ≤ b := G.timeLevel_mono hnm1K hnK (Nat.sub_le n 1)
  have hbT : b ≤ T := G.timeLevel_le_T n hnK
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have hτn_eq : b - a = τn := (G.localStep_def n hn1 hnK).symm
  have hma_eq : m - a = τn / 2 := by dsimp [m]; linarith [hτn_eq]
  have hbm_eq : b - m = τn / 2 := by dsimp [m]; linarith [hτn_eq]
  have h1 : ∫ s in a..m, (s - a) ^ 2 * |v3 s| ≤ M * (τn ^ 3 / 24) := by
    have h := integral_sub_left_sq_mul_abs_le hυ1 hCv hv3_cont hv3_bd ha_pos ham (hmb.trans hbT)
    rw [hma_eq] at h
    exact h.trans_eq (by dsimp only [M]; ring)
  have h2 : ∫ s in m..b, (b - s) * |v3 s| ≤ M * (τn ^ 2 / 8) := by
    have hv3_mb : ContinuousOn v3 (Icc m b) :=
      hv3_cont.mono fun s hs ↦ ⟨(ha_pos.trans_le ham).trans_le hs.1, hs.2.trans hbT⟩
    have hiL : IntervalIntegrable (fun s ↦ (b - s) * |v3 s|) volume m b :=
      ((continuousOn_const.sub continuousOn_id).mul hv3_mb.abs).intervalIntegrable_of_Icc hmb
    have hiR : IntervalIntegrable (fun s ↦ (b - s) * M) volume m b :=
      ((Continuous.continuousOn (by fun_prop)).mul continuousOn_const).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hmb hiL hiR fun s hs ↦
      mul_le_mul_of_nonneg_left
        (abs_v3_le_on_Icc_of_pos hυ1 hCv hv3_bd ha_pos (ham.trans hs.1) (hs.2.trans hbT))
        (sub_nonneg.mpr hs.2)
    rw [intervalIntegral.integral_mul_const, integral_right_sub_lin, hbm_eq] at hmono
    exact hmono.trans_eq (by ring)
  have hτn_pos : 0 ≤ τn := G.localStep_nonneg n hn1 hnK
  rw [peanoLocBound_def]
  calc (3 / 2 : ℝ) * ((∫ s in a..m, (s - a) ^ 2 * |v3 s|) + τn * ∫ s in m..b, (b - s) * |v3 s|)
      ≤ (3 / 2 : ℝ) * (M * (τn ^ 3 / 24) + τn * (M * (τn ^ 2 / 8))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hτn_pos)) (by norm_num)
    _ = (1 / 4 : ℝ) * Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3) * τn ^ 3 := by
        dsimp only [M]; ring

private lemma gamma_one_sub_div_two_sub {α : ℝ} (hα1 : α < 1) :
    Real.Gamma (1 - α) / Real.Gamma (2 - α) = 1 / (1 - α) := by
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hG1m : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1m
  have hG2 : Real.Gamma (2 - α) = (1 - α) * Real.Gamma (1 - α) := by
    rw [show (2 - α : ℝ) = (1 - α) + 1 by ring, Real.Gamma_add_one h1m.ne']
  rw [hG2]; field_simp [hG1m.ne', h1m.ne']

/-- Complementary-kernel tail bound for local Peano errors over $2 \le n \le k$ under **M1**. -/
theorem loc_tail_bound {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ1 : υ < 1)
    (hCv : 0 < Cv) {v3 : ℝ → ℝ} (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (Msup : ℝ) (hMsup_nn : 0 ≤ Msup)
    (hMsup : ∀ n (hn2 : 2 ≤ n) (hnk : n ≤ k),
      (G.timeLevel n (hnk.trans hkK)) ^ α *
        (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK))) ^ (υ - 3) *
        (G.localStep n (by omega) (hnk.trans hkK)) ^ (3 - α) ≤ Msup) :
    ∑ n ∈ (Finset.Icc 2 k).attach,
        complementaryKernel G α k n.1 hk1 hkK
            (by have := (Finset.mem_Icc.mp n.2).1; omega) (Finset.mem_Icc.mp n.2).2 *
          alikhanovKernel G α n.1 n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
            ((Finset.mem_Icc.mp n.2).2.trans hkK)
            (by have := (Finset.mem_Icc.mp n.2).1; omega) le_rfl *
          peanoLocBound G v3 n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
            ((Finset.mem_Icc.mp n.2).2.trans hkK) ≤
      ((33 / 32 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup := by
  have hT_pos : 0 < T := G.T_pos (hk1.trans hkK)
  have hTpow_nn : 0 ≤ 1 + T ^ (3 - υ) := add_nonneg zero_le_one (Real.rpow_nonneg hT_pos.le _)
  have hG2m_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hterm : ∀ n ∈ (Finset.Icc 2 k).attach,
      complementaryKernel G α k n.1 hk1 hkK
          (by have := (Finset.mem_Icc.mp n.2).1; omega) (Finset.mem_Icc.mp n.2).2 *
        alikhanovKernel G α n.1 n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
          ((Finset.mem_Icc.mp n.2).2.trans hkK)
          (by have := (Finset.mem_Icc.mp n.2).1; omega) le_rfl *
        peanoLocBound G v3 n.1 (by have := (Finset.mem_Icc.mp n.2).1; omega)
          ((Finset.mem_Icc.mp n.2).2.trans hkK) ≤
      ((3 / 8 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup *
        (complementaryKernel G α k n.1 hk1 hkK
            (by have := (Finset.mem_Icc.mp n.2).1; omega) (Finset.mem_Icc.mp n.2).2 *
          (G.timeLevel n.1 ((Finset.mem_Icc.mp n.2).2.trans hkK)) ^ (-α)) := by
    intro n _
    have hn' := Finset.mem_Icc.mp n.2
    have hn1 : 1 ≤ n.1 := by omega
    have hnK : n.1 ≤ K := hn'.2.trans hkK
    have hC_nn := (complementaryKernel_pos G hM1 hα0 hα1 k n.1 hk1 hkK hn1 hn'.2).le
    have hD_le := alikhanovKernel_diag_le_of_M1 G hM1 hα0 hα1 n.1 hn1 hnK
    have hp_le := peanoLocBound_step_le G hυ1 hCv n.1 hn'.1 hnK hv3_cont hv3_bd
    have htn_pos := G.timeLevel_pos hn1 hnK
    have hτn_pos := G.localStep_pos n.1 hn1 hnK
    have htn_inv : (G.timeLevel n.1 hnK) ^ (-α) * (G.timeLevel n.1 hnK) ^ α = 1 := by
      rw [← Real.rpow_add htn_pos, neg_add_cancel, Real.rpow_zero]
    have hτn_split : (G.localStep n.1 hn1 hnK) ^ (-α) * (G.localStep n.1 hn1 hnK) ^ 3 =
        (G.localStep n.1 hn1 hnK) ^ (3 - α) := by
      rw [← Real.rpow_natCast (G.localStep n.1 hn1 hnK) 3, ← Real.rpow_add hτn_pos]
      congr 1; ring
    have hg_le := hMsup n.1 hn'.1 hn'.2
    calc _ ≤ complementaryKernel G α k n.1 hk1 hkK hn1 hn'.2 *
            ((3 / 2 : ℝ) * (G.localStep n.1 hn1 hnK) ^ (-α) / Real.Gamma (2 - α)) *
            ((1 / 4 : ℝ) * Cv * (1 + T ^ (3 - υ)) *
              (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans hnK)) ^ (υ - 3) *
              (G.localStep n.1 hn1 hnK) ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD_le hC_nn) hp_le
            (peanoLocBound_nonneg G v3 n.1 hn1 hnK) (mul_nonneg hC_nn (by positivity))
      _ = ((3 / 8 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) *
            ((G.timeLevel n.1 hnK) ^ α *
              (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans hnK)) ^ (υ - 3) *
              (G.localStep n.1 hn1 hnK) ^ (3 - α)) *
            (complementaryKernel G α k n.1 hk1 hkK hn1 hn'.2 *
              (G.timeLevel n.1 hnK) ^ (-α)) := by
          calc _ = ((3 / 8 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) *
                (((G.timeLevel n.1 hnK) ^ (-α) * (G.timeLevel n.1 hnK) ^ α) *
                  (G.timeLevel (n.1 - 1) ((Nat.sub_le n.1 1).trans hnK)) ^ (υ - 3) *
                  ((G.localStep n.1 hn1 hnK) ^ (-α) * (G.localStep n.1 hn1 hnK) ^ 3) *
                  complementaryKernel G α k n.1 hk1 hkK hn1 hn'.2) := by
                rw [htn_inv, one_mul]; ring
            _ = _ := by rw [hτn_split]; ring
      _ ≤ ((3 / 8 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup *
            (complementaryKernel G α k n.1 hk1 hkK hn1 hn'.2 *
              (G.timeLevel n.1 hnK) ^ (-α)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le (by positivity))
            (mul_nonneg hC_nn (Real.rpow_nonneg htn_pos.le _))
  have hsub := sum_subset_complementaryKernel_mul_timeLevel_rpow_neg_le G hM1 hα0 hα1 k hk1 hkK
    (Finset.Icc 2 k) (Finset.Icc_subset_Icc (by decide) le_rfl)
  calc ∑ n ∈ (Finset.Icc 2 k).attach, _
      ≤ ((3 / 8 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup *
          ((11 / 4 : ℝ) * Real.Gamma (1 - α)) :=
        ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left hsub (by positivity))
    _ = ((33 / 32 : ℝ) * (Real.Gamma (1 - α) / Real.Gamma (2 - α))) *
          Cv * (1 + T ^ (3 - υ)) * Msup := by ring
    _ = ((33 / 32 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup := by
        rw [gamma_one_sub_div_two_sub hα1]; ring

/-- Complementary-kernel tail bound for left history Peano terms over $2 \le i \le k - 1$
under **M1**. -/
theorem hisLeft_tail_bound {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ1 : υ < 1)
    (hCv : 0 < Cv) {v3 : ℝ → ℝ} (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (Msup : ℝ) (hMsup_nn : 0 ≤ Msup)
    (hMsup : ∀ n (hn2 : 2 ≤ n) (hnk : n ≤ k),
      (G.timeLevel n (hnk.trans hkK)) ^ α *
        (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK))) ^ (υ - 3) *
        (G.localStep n (by omega) (hnk.trans hkK)) ^ (3 - α) ≤ Msup) :
    ∑ i ∈ (Finset.Icc 2 (k - 1)).attach,
        complementaryKernel G α k i.1 hk1 hkK
            (by have := (Finset.mem_Icc.mp i.2).1; omega)
            ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
          alikhanovKernel G α i.1 i.1 (by have := (Finset.mem_Icc.mp i.2).1; omega)
            (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
            (by have := (Finset.mem_Icc.mp i.2).1; omega) le_rfl *
          ((5 / 2 : ℝ) * ∫ s in
            (G.timeLevel (i.1 - 1) ((Nat.sub_le i.1 1).trans
              (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
            (G.timeLevel i.1 (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)),
            (s - G.timeLevel (i.1 - 1) ((Nat.sub_le i.1 1).trans
              (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK))) ^ 2 * |v3 s|) ≤
      ((55 / 16 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup := by
  have hT_pos : 0 < T := G.T_pos (hk1.trans hkK)
  have hTpow_nn : 0 ≤ 1 + T ^ (3 - υ) := add_nonneg zero_le_one (Real.rpow_nonneg hT_pos.le _)
  have hG2m_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hterm : ∀ i ∈ (Finset.Icc 2 (k - 1)).attach,
      complementaryKernel G α k i.1 hk1 hkK
          (by have := (Finset.mem_Icc.mp i.2).1; omega)
          ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
        alikhanovKernel G α i.1 i.1 (by have := (Finset.mem_Icc.mp i.2).1; omega)
          (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
          (by have := (Finset.mem_Icc.mp i.2).1; omega) le_rfl *
        ((5 / 2 : ℝ) * ∫ s in
          (G.timeLevel (i.1 - 1) ((Nat.sub_le i.1 1).trans
            (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)))..
          (G.timeLevel i.1 (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)),
          (s - G.timeLevel (i.1 - 1) ((Nat.sub_le i.1 1).trans
            (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK))) ^ 2 * |v3 s|) ≤
      ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup *
        (complementaryKernel G α k i.1 hk1 hkK
            (by have := (Finset.mem_Icc.mp i.2).1; omega)
            ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
          (G.timeLevel i.1
            (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)) ^ (-α)) := by
    intro i _
    have hi := Finset.mem_Icc.mp i.2
    have hi1 : 1 ≤ i.1 := by omega
    have hiK : i.1 ≤ K := (hi.2.trans (Nat.sub_le k 1)).trans hkK
    have him1K : i.1 - 1 ≤ K := (Nat.sub_le i.1 1).trans hiK
    let a := G.timeLevel (i.1 - 1) him1K
    let b := G.timeLevel i.1 hiK
    let τi := G.localStep i.1 hi1 hiK
    have ha_pos := G.timeLevel_pos (by omega) him1K
    have hab := G.timeLevel_mono him1K hiK (Nat.sub_le i.1 1)
    have hbT := G.timeLevel_le_T i.1 hiK
    have hτi_pos := G.localStep_pos i.1 hi1 hiK
    have hint_le : (5 / 2 : ℝ) * ∫ s in a..b, (s - a) ^ 2 * |v3 s| ≤
        (5 / 6 : ℝ) * Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3) * τi ^ 3 := by
      have h := integral_sub_left_sq_mul_abs_le hυ1 hCv hv3_cont hv3_bd ha_pos hab hbT
      rw [(G.localStep_def i.1 hi1 hiK).symm] at h
      exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)
    have hint_nn : 0 ≤ (5 / 2 : ℝ) * ∫ s in a..b, (s - a) ^ 2 * |v3 s| :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity)
    have hC_nn := (complementaryKernel_pos G hM1 hα0 hα1 k i.1 hk1 hkK hi1
      (hi.2.trans (Nat.sub_le k 1))).le
    have hD_le := alikhanovKernel_diag_le_of_M1 G hM1 hα0 hα1 i.1 hi1 hiK
    have hb_pos := G.timeLevel_pos hi1 hiK
    have hb_inv : b ^ (-α) * b ^ α = 1 := by
      rw [← Real.rpow_add hb_pos, neg_add_cancel, Real.rpow_zero]
    have hτi_split : τi ^ (-α) * τi ^ 3 = τi ^ (3 - α) := by
      rw [← Real.rpow_natCast τi 3, ← Real.rpow_add hτi_pos]; congr 1; ring
    have hg_le := hMsup i.1 hi.1 (hi.2.trans (Nat.sub_le k 1))
    calc _ ≤ complementaryKernel G α k i.1 hk1 hkK hi1 (hi.2.trans (Nat.sub_le k 1)) *
            ((3 / 2 : ℝ) * τi ^ (-α) / Real.Gamma (2 - α)) *
            ((5 / 6 : ℝ) * Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3) * τi ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD_le hC_nn) hint_le hint_nn
            (mul_nonneg hC_nn (by positivity))
      _ = ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) *
            (b ^ α * a ^ (υ - 3) * τi ^ (3 - α)) *
            (complementaryKernel G α k i.1 hk1 hkK hi1 (hi.2.trans (Nat.sub_le k 1)) *
              b ^ (-α)) := by
          calc _ = ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) *
                ((b ^ (-α) * b ^ α) * a ^ (υ - 3) * (τi ^ (-α) * τi ^ 3) *
                  complementaryKernel G α k i.1 hk1 hkK hi1 (hi.2.trans (Nat.sub_le k 1))) := by
                rw [hb_inv, one_mul]; ring
            _ = _ := by rw [hτi_split]; ring
      _ ≤ ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup *
            (complementaryKernel G α k i.1 hk1 hkK hi1 (hi.2.trans (Nat.sub_le k 1)) *
              b ^ (-α)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hg_le (by positivity))
            (mul_nonneg hC_nn (Real.rpow_nonneg hb_pos.le _))
  have hsub := sum_subset_complementaryKernel_mul_timeLevel_rpow_neg_le G hM1 hα0 hα1 k hk1 hkK
    (Finset.Icc 2 (k - 1)) (Finset.Icc_subset_Icc (by decide) (Nat.sub_le k 1))
  calc ∑ i ∈ (Finset.Icc 2 (k - 1)).attach, _
      ≤ ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup *
          ((11 / 4 : ℝ) * Real.Gamma (1 - α)) :=
        ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left hsub (by positivity))
    _ = ((55 / 16 : ℝ) * (Real.Gamma (1 - α) / Real.Gamma (2 - α))) *
          Cv * (1 + T ^ (3 - υ)) * Msup := by ring
    _ = ((55 / 16 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup := by
        rw [gamma_one_sub_div_two_sub hα1]; ring

/-- Complementary-kernel bound for right history Peano terms over $1 \le i \le k - 1$
under **M1**. -/
theorem hisRight_bound {T : ℝ} {K : ℕ} (G : NonuniformTimeGrid T K)
    (hM1 : MeshStepRatioBound G) {α υ Cv : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hυ1 : υ < 1)
    (hCv : 0 < Cv) {v3 : ℝ → ℝ} (hv3_cont : ContinuousOn v3 (Ioc 0 T))
    (hv3_bd : ∀ s ∈ Ioc 0 T, |v3 s| ≤ Cv * (1 + s ^ (υ - 3)))
    (k : ℕ) (hk1 : 1 ≤ k) (hkK : k ≤ K) (Msup : ℝ) (hMsup_nn : 0 ≤ Msup)
    (hMsup : ∀ n (hn2 : 2 ≤ n) (hnk : n ≤ k),
      (G.timeLevel n (hnk.trans hkK)) ^ α *
        (G.timeLevel (n - 1) ((Nat.sub_le n 1).trans (hnk.trans hkK))) ^ (υ - 3) *
        (G.localStep n (by omega) (hnk.trans hkK)) ^ (3 - α) ≤ Msup) :
    ∑ i ∈ (Finset.Icc 1 (k - 1)).attach,
        complementaryKernel G α k i.1 hk1 hkK
            (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
          alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
            (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
            (Finset.mem_Icc.mp i.2).1 le_rfl *
          ((5 / 2 : ℝ) * (G.stepRatio i.1 (Finset.mem_Icc.mp i.2).1
                ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK) /
              (1 + G.stepRatio i.1 (Finset.mem_Icc.mp i.2).1
                ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK))) *
            ∫ s in
              (G.timeLevel i.1 (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK))..
              (G.timeLevel (i.1 + 1)
                ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK)),
              (G.timeLevel (i.1 + 1)
                ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK) - s) ^ 2 *
                |v3 s|) ≤
      ((55 / 16 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup := by
  have hT_pos : 0 < T := G.T_pos (hk1.trans hkK)
  have hTpow_nn : 0 ≤ 1 + T ^ (3 - υ) := add_nonneg zero_le_one (Real.rpow_nonneg hT_pos.le _)
  have hG2m_pos : 0 < Real.Gamma (2 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hterm : ∀ i ∈ (Finset.Icc 1 (k - 1)).attach,
      complementaryKernel G α k i.1 hk1 hkK
          (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
        alikhanovKernel G α i.1 i.1 (Finset.mem_Icc.mp i.2).1
          (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)
          (Finset.mem_Icc.mp i.2).1 le_rfl *
        ((5 / 2 : ℝ) * (G.stepRatio i.1 (Finset.mem_Icc.mp i.2).1
              ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK) /
            (1 + G.stepRatio i.1 (Finset.mem_Icc.mp i.2).1
              ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK))) *
          ∫ s in
            (G.timeLevel i.1 (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK))..
            (G.timeLevel (i.1 + 1)
              ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK)),
            (G.timeLevel (i.1 + 1)
              ((by have := (Finset.mem_Icc.mp i.2).2; omega : i.1 + 1 ≤ k).trans hkK) - s) ^ 2 *
              |v3 s|) ≤
      ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup *
        (complementaryKernel G α k i.1 hk1 hkK
            (Finset.mem_Icc.mp i.2).1 ((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)) *
          (G.timeLevel i.1
            (((Finset.mem_Icc.mp i.2).2.trans (Nat.sub_le k 1)).trans hkK)) ^ (-α)) := by
    intro i _
    have hi := Finset.mem_Icc.mp i.2
    have hik1 : i.1 + 1 ≤ k := by omega
    have hiK : i.1 ≤ K := (hi.2.trans (Nat.sub_le k 1)).trans hkK
    have hip1K : i.1 + 1 ≤ K := hik1.trans hkK
    let a := G.timeLevel i.1 hiK
    let b := G.timeLevel (i.1 + 1) hip1K
    let τi := G.localStep i.1 hi.1 hiK
    let τi1 := G.localStep (i.1 + 1) (Nat.le_add_left 1 i.1) hip1K
    let ρi := G.stepRatio i.1 hi.1 hip1K
    have ha_pos := G.timeLevel_pos hi.1 hiK
    have hab := G.timeLevel_mono hiK hip1K (Nat.le_succ i.1)
    have hbT := G.timeLevel_le_T (i.1 + 1) hip1K
    have hτi1_pos := G.localStep_pos (i.1 + 1) (Nat.le_add_left 1 i.1) hip1K
    have hρ_nn : 0 ≤ ρi / (1 + ρi) := by
      have hρ_pos := G.stepRatio_pos i.1 hi.1 hip1K; positivity
    have hint_le : (5 / 2 : ℝ) * (ρi / (1 + ρi)) * ∫ s in a..b, (b - s) ^ 2 * |v3 s| ≤
        (5 / 6 : ℝ) * (ρi / (1 + ρi)) * Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3) * τi1 ^ 3 := by
      have h := integral_right_sub_sq_mul_abs_le hυ1 hCv hv3_cont hv3_bd ha_pos hab hbT
      have hτ_eq : G.timeLevel (i.1 + 1) hip1K - G.timeLevel i.1 hiK = τi1 := by
        simp only [τi1, G.localStep_def]; congr 2
      rw [show b - a = τi1 from hτ_eq] at h
      exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)
    have hint_nn : 0 ≤ (5 / 2 : ℝ) * (ρi / (1 + ρi)) * ∫ s in a..b, (b - s) ^ 2 * |v3 s| :=
      mul_nonneg (mul_nonneg (by norm_num) hρ_nn)
        (intervalIntegral.integral_nonneg hab fun _ _ ↦ by positivity)
    have hC_nn := (complementaryKernel_pos G hM1 hα0 hα1 k i.1 hk1 hkK hi.1
      (hi.2.trans (Nat.sub_le k 1))).le
    have hD_le := alikhanovKernel_diag_le_of_M1 G hM1 hα0 hα1 i.1 hi.1 hiK
    have hstep_le := localStep_neg_rpow_mul_stepRatio_div_le G hα0 hα1 i.1 hi.1 hip1K
    have h1_le_t : 1 ≤ a ^ (-α) * b ^ α := by
      have hinv : a ^ (-α) * a ^ α = 1 := by
        rw [← Real.rpow_add ha_pos, neg_add_cancel, Real.rpow_zero]
      rw [← hinv]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_pos.le hab hα0.le)
        (Real.rpow_nonneg ha_pos.le _)
    have hτi1_split : τi1 ^ (-α) * τi1 ^ 3 = τi1 ^ (3 - α) := by
      rw [← Real.rpow_natCast τi1 3, ← Real.rpow_add hτi1_pos]; congr 1; ring
    have hg_le : b ^ α * a ^ (υ - 3) * τi1 ^ (3 - α) ≤ Msup := by
      have hprev : G.timeLevel (i.1 + 1 - 1)
          ((Nat.sub_le (i.1 + 1) 1).trans (hik1.trans hkK)) = a :=
        G.timeLevel_congr (Nat.add_sub_cancel i.1 1) _ _
      have hm := hMsup (i.1 + 1) (by omega) hik1
      rw [hprev] at hm; exact hm
    have hpre_nn : 0 ≤ ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) *
        complementaryKernel G α k i.1 hk1 hkK hi.1 (hi.2.trans (Nat.sub_le k 1)) :=
      mul_nonneg (by positivity) hC_nn
    have ha_pow_nn : 0 ≤ a ^ (υ - 3) := Real.rpow_nonneg ha_pos.le _
    have hτ_pow_nn : 0 ≤ τi1 ^ 3 := pow_nonneg hτi1_pos.le 3
    have hright_nn : 0 ≤ a ^ (υ - 3) * τi1 ^ (3 - α) :=
      mul_nonneg ha_pow_nn (Real.rpow_nonneg hτi1_pos.le _)
    have h_pos : 0 ≤ complementaryKernel G α k i.1 hk1 hkK hi.1
        (hi.2.trans (Nat.sub_le k 1)) * ((3 / 2 : ℝ) * τi ^ (-α) / Real.Gamma (2 - α)) := by
      have hτi_nn : 0 ≤ τi := G.localStep_nonneg i.1 hi.1 hiK; positivity
    calc _ ≤ complementaryKernel G α k i.1 hk1 hkK hi.1 (hi.2.trans (Nat.sub_le k 1)) *
            ((3 / 2 : ℝ) * τi ^ (-α) / Real.Gamma (2 - α)) *
            ((5 / 6 : ℝ) * (ρi / (1 + ρi)) * Cv * (1 + T ^ (3 - υ)) * a ^ (υ - 3) * τi1 ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD_le hC_nn) hint_le hint_nn h_pos
      _ = ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) *
            complementaryKernel G α k i.1 hk1 hkK hi.1 (hi.2.trans (Nat.sub_le k 1)) *
            ((τi ^ (-α) * (ρi / (1 + ρi))) * a ^ (υ - 3) * τi1 ^ 3) := by ring
      _ ≤ ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) *
            complementaryKernel G α k i.1 hk1 hkK hi.1 (hi.2.trans (Nat.sub_le k 1)) *
            (τi1 ^ (-α) * a ^ (υ - 3) * τi1 ^ 3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hstep_le ha_pow_nn) hτ_pow_nn) hpre_nn
      _ = ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) *
            complementaryKernel G α k i.1 hk1 hkK hi.1 (hi.2.trans (Nat.sub_le k 1)) *
            (1 * (a ^ (υ - 3) * τi1 ^ (3 - α))) := by rw [← hτi1_split]; ring
      _ ≤ ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) *
            complementaryKernel G α k i.1 hk1 hkK hi.1 (hi.2.trans (Nat.sub_le k 1)) *
            ((a ^ (-α) * b ^ α) * (a ^ (υ - 3) * τi1 ^ (3 - α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le_t hright_nn) hpre_nn
      _ = ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) *
            (b ^ α * a ^ (υ - 3) * τi1 ^ (3 - α)) *
            (complementaryKernel G α k i.1 hk1 hkK hi.1 (hi.2.trans (Nat.sub_le k 1)) *
              a ^ (-α)) := by ring
      _ ≤ ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup *
            (complementaryKernel G α k i.1 hk1 hkK hi.1 (hi.2.trans (Nat.sub_le k 1)) *
              a ^ (-α)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg_le (by positivity))
            (mul_nonneg hC_nn (Real.rpow_nonneg ha_pos.le _))
  have hsub := sum_subset_complementaryKernel_mul_timeLevel_rpow_neg_le G hM1 hα0 hα1 k hk1 hkK
    (Finset.Icc 1 (k - 1)) (Finset.Icc_subset_Icc le_rfl (Nat.sub_le k 1))
  calc ∑ i ∈ (Finset.Icc 1 (k - 1)).attach, _
      ≤ ((5 / 4 : ℝ) / Real.Gamma (2 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup *
          ((11 / 4 : ℝ) * Real.Gamma (1 - α)) :=
        ((Finset.sum_le_sum hterm).trans_eq (Finset.mul_sum _ _ _).symm).trans
          (mul_le_mul_of_nonneg_left hsub (by positivity))
    _ = ((55 / 16 : ℝ) * (Real.Gamma (1 - α) / Real.Gamma (2 - α))) *
          Cv * (1 + T ^ (3 - υ)) * Msup := by ring
    _ = ((55 / 16 : ℝ) / (1 - α)) * Cv * (1 + T ^ (3 - υ)) * Msup := by
        rw [gamma_one_sub_div_two_sub hα1]; ring

end Helpers

end

end Papers.arxiv_2605_01305
