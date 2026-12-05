module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kijung Jeon, Thuy-Duong Vuong, Molei Tao,
   "VGB for Masked Diffusion Model: Efficient Test-time Scaling for Reward Satisfaction and
   Sample Editing", arXiv:2606.28301 (v1), https://arxiv.org/abs/2606.28301. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28301.BirthDeathHitting
public import Papers.arxiv_2606_28301.FixedOrderTrees
public import Papers.arxiv_2606_28301.MomentumLift
public import Papers.arxiv_2606_28301.GeometricAOAR
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.MarkovChain.ClosedClass

/-!
# First-Leaf Hitting Times for Flow-Cancelled Momentum AOAR-VGB

Formalization of uniform directional near-balance (`ass:directional_near_balance`), the
non-asymptotic and linear first-leaf hitting bounds for `flowCancelledKernel`
(`thm:robust_flow_cancelled_hitting`), the quadratic-over-linear depth-axis speedup
(`cor:robust_depth_axis_speedup`), the directional-ratio form (`cor:ratio_form_robust_speedup`),
and the multiplicative verifier accuracy criterion (`cor:kappa_for_linear_momentum`). The `λ = 0`
and `λ = 1` specializations of `thm:main_momentum_hitting` live in `MainMomentumHitting`.

## Main declarations

- `isDirectionalNearBalance`, `directionalImbalanceSup`: uniform interior directional imbalance
  condition and supremum over interior states.
- `robust_flow_cancelled_hitting`, `robust_flow_cancelled_hitting_linear`,
  `robust_flow_cancelled_hitting_chi_one`, `robust_flow_cancelled_hitting_isBigO`: non-asymptotic
  and `O(n)` first-leaf hitting bounds for `flowCancelledKernel`.
- `robust_depth_axis_speedup`, `ratio_form_robust_speedup`: `Θ_c(n^2)` vs. `O_{c,c_χ}(n)` speedup
  and ratio-form criterion.
- `balMoveKernel_kappa_ratio_bounds`, `kappa_for_linear_momentum`,
  `kappa_for_linear_momentum_of_add`: `κ`-accuracy implication for canonical balanced AOAR-VGB.

## Source correspondence (`arXiv:2606.28301v1`)

- `appendix/momentum_balanced_aoar_vgb.tex`: `\label{ass:directional_near_balance}`,
  `\label{thm:robust_flow_cancelled_hitting}`, `\label{cor:robust_depth_axis_speedup}`,
  `\label{cor:ratio_form_robust_speedup}`, `\label{cor:kappa_for_linear_momentum}`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Finset Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_28301

/-! ### 1. Uniform Directional Near-Balance (`ass:directional_near_balance`) -/

section DirectionalNearBalance

variable {n : ℕ} {V : Type*} [Fintype V] [MeasurableSpace (MaskedState n V)]

/-- Uniform directional near-balance (`ass:directional_near_balance`): `0 ≤ eps < 1` and
`|p_↓(z) - p_↑(z)| ≤ eps` for every interior state `z ∈ S` (`1 ≤ depth z ≤ n - 1`). -/
def isDirectionalNearBalance (S : Set (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) (eps : ℝ) : Prop :=
  0 ≤ eps ∧ eps < 1 ∧
    ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 → |fwdMass K z - bwdMass K z| ≤ eps

theorem isDirectionalNearBalance_def (S : Set (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) (eps : ℝ) :
    isDirectionalNearBalance S K eps ↔ 0 ≤ eps ∧ eps < 1 ∧
      ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 → |fwdMass K z - bwdMass K z| ≤ eps := Iff.rfl

theorem abs_fwdMass_sub_bwdMass_le_iff (K : Kernel (MaskedState n V) (MaskedState n V))
    {z : MaskedState n V} (hsum : fwdMass K z + bwdMass K z = 1) (eps : ℝ) :
    |fwdMass K z - bwdMass K z| ≤ eps ↔
      (1 - eps) / 2 ≤ fwdMass K z ∧ fwdMass K z ≤ (1 + eps) / 2 ∧
        (1 - eps) / 2 ≤ bwdMass K z ∧ bwdMass K z ≤ (1 + eps) / 2 := by
  have hb : bwdMass K z = 1 - fwdMass K z := by linarith
  rw [hb]; constructor
  · intro h; have := abs_le.mp h; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨hf1, hf2, _, _⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem isDirectionalNearBalance_iff_bounds (S : Set (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V))
    (hsum : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 → fwdMass K z + bwdMass K z = 1) (eps : ℝ) :
    isDirectionalNearBalance S K eps ↔ 0 ≤ eps ∧ eps < 1 ∧
      ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 →
        (1 - eps) / 2 ≤ fwdMass K z ∧ fwdMass K z ≤ (1 + eps) / 2 ∧
          (1 - eps) / 2 ≤ bwdMass K z ∧ bwdMass K z ≤ (1 + eps) / 2 :=
  and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₄_congr fun z hz hk1 hkn ↦ abs_fwdMass_sub_bwdMass_le_iff K (hsum z hz hk1 hkn) eps

/-- Interior directional imbalance supremum
`Δ := sup_{z ∈ S, 0 < depth z < n} |p_↓(z) - p_↑(z)|` (totalized to `0` if empty). -/
noncomputable def directionalImbalanceSup (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) : ℝ :=
  let interior := S.filter fun z ↦ 0 < depth z ∧ depth z < n
  if h : interior.Nonempty then interior.sup' h fun z ↦ |fwdMass K z - bwdMass K z| else 0

theorem directionalImbalanceSup_def (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) :
    directionalImbalanceSup S K =
      let interior := S.filter fun z ↦ 0 < depth z ∧ depth z < n
      if h : interior.Nonempty then interior.sup' h fun z ↦ |fwdMass K z - bwdMass K z|
      else 0 := by rfl

theorem directionalImbalanceSup_nonneg (S : Finset (MaskedState n V))
    (K : Kernel (MaskedState n V) (MaskedState n V)) : 0 ≤ directionalImbalanceSup S K := by
  rw [directionalImbalanceSup_def]; dsimp only; split_ifs with h
  · exact (abs_nonneg _).trans (Finset.le_sup' (fun z ↦ |fwdMass K z - bwdMass K z|) h.choose_spec)
  · exact le_rfl

theorem le_directionalImbalanceSup {S : Finset (MaskedState n V)}
    (K : Kernel (MaskedState n V) (MaskedState n V)) {z : MaskedState n V}
    (hz : z ∈ S) (hk1 : 1 ≤ depth z) (hkn : depth z ≤ n - 1) :
    |fwdMass K z - bwdMass K z| ≤ directionalImbalanceSup S K := by
  have hdn := depth_le z
  have hm : z ∈ S.filter fun z ↦ 0 < depth z ∧ depth z < n := mem_filter.mpr ⟨hz, hk1, by omega⟩
  rw [directionalImbalanceSup_def]; dsimp only; split_ifs with h
  · exact Finset.le_sup' (fun z ↦ |fwdMass K z - bwdMass K z|) hm
  · exact absurd ⟨z, hm⟩ h

theorem directionalImbalanceSup_le {S : Finset (MaskedState n V)}
    (K : Kernel (MaskedState n V) (MaskedState n V)) {eps : ℝ} (heps : 0 ≤ eps)
    (hp : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 → |fwdMass K z - bwdMass K z| ≤ eps) :
    directionalImbalanceSup S K ≤ eps := by
  rw [directionalImbalanceSup_def]; dsimp only; split_ifs with h
  · exact Finset.sup'_le h _ fun z hz ↦ by
      rcases mem_filter.mp hz with ⟨hzS, hpos, _⟩; exact hp z hzS hpos (by omega)
  · exact heps

theorem isDirectionalNearBalance_of_sup_lt_one {S : Finset (MaskedState n V)}
    {K : Kernel (MaskedState n V) (MaskedState n V)} (hlt : directionalImbalanceSup S K < 1) :
    isDirectionalNearBalance (S : Set (MaskedState n V)) K (directionalImbalanceSup S K) :=
  ⟨directionalImbalanceSup_nonneg S K, hlt,
    fun _ hz hk1 hkn ↦ le_directionalImbalanceSup K hz hk1 hkn⟩

end DirectionalNearBalance

/-! ### 2. First-Leaf Hitting for Near-Maximal Flow Cancellation
(`thm:robust_flow_cancelled_hitting`) -/

section FlowCancelledHitting

private noncomputable def fcAlpha (q chi : ℝ) : ℝ := q / (1 - chi * q)

private noncomputable def fcMUp (n : ℕ) (q chi : ℝ) : ℝ :=
  (fcAlpha q chi)⁻¹ ^ n *
    ((n : ℝ) / q + 1 + (∑ j ∈ range n, (fcAlpha q chi) ^ j) / (1 - chi * q))

private noncomputable def fcU (n : ℕ) (q chi : ℝ) (k : ℕ) : ℝ :=
  (fcAlpha q chi) ^ (n - k) * fcMUp n q chi -
    (∑ j ∈ range (n - k), (fcAlpha q chi) ^ j) / (1 - chi * q)

private noncomputable def fcF (n : ℕ) (q chi : ℝ) (k : ℕ) : ℝ := fcMUp n q chi - fcU n q chi k

private noncomputable def fcH0 (n : ℕ) (q chi : ℝ) : ℝ := fcMUp n q chi - ((n : ℝ) / q + 1)

private noncomputable def fcHUp (n : ℕ) (q chi : ℝ) (k : ℕ) : ℝ := fcH0 n q chi + (k : ℝ) / q + 1

private lemma fcAlpha_pos_le {q chi : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hchi1 : chi ≤ 1) :
    q ≤ 1 - chi * q ∧ 0 < fcAlpha q chi ∧ fcAlpha q chi ≤ 1 := by
  have hden : q ≤ 1 - chi * q := by linarith [mul_le_of_le_one_left hq0.le hchi1]
  have hden_pos : 0 < 1 - chi * q := lt_of_lt_of_le hq0 hden
  exact ⟨hden, div_pos hq0 hden_pos, (div_le_one hden_pos).mpr hden⟩

private lemma fcU_zero (n : ℕ) {q chi : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hchi1 : chi ≤ 1) :
    fcU n q chi 0 = (n : ℝ) / q + 1 := by
  have hα := (fcAlpha_pos_le hq0 hq1 hchi1).2.1; dsimp only [fcU, fcMUp]
  rw [Nat.sub_zero, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα.ne', one_pow, one_mul]; ring

private lemma fcU_step {n : ℕ} {q chi : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) (hchi1 : chi ≤ 1)
    {k : ℕ} (hk : k < n) : (1 - chi * q) * fcU n q chi k = q * fcU n q chi (k + 1) - 1 := by
  have hden : 0 < 1 - chi * q := lt_of_lt_of_le hq0 (fcAlpha_pos_le hq0 hq1 hchi1).1
  let α := fcAlpha q chi
  have hα : (1 - chi * q) * α = q := mul_div_cancel₀ q hden.ne'
  have hsum_mul : ∑ x ∈ range (n - (k + 1)), α ^ (x + 1) =
      α * ∑ x ∈ range (n - (k + 1)), α ^ x := by
    rw [mul_sum]; exact sum_congr rfl fun x _ ↦ pow_succ' α x
  dsimp only [fcU]
  rw [mul_sub, mul_div_cancel₀ _ hden.ne', show n - k = (n - (k + 1)) + 1 by omega, pow_succ',
    show (1 - chi * q) * (α * α ^ (n - (k + 1)) * fcMUp n q chi) =
      ((1 - chi * q) * α) * (α ^ (n - (k + 1)) * fcMUp n q chi) by ring, hα, sum_range_succ',
    pow_zero, hsum_mul, mul_sub, show q * ((∑ j ∈ range (n - (k + 1)), α ^ j) / (1 - chi * q))
      = α * ∑ j ∈ range (n - (k + 1)), α ^ j by dsimp [α, fcAlpha]; ring]; ring

private lemma fcU_nonneg_and_step {n : ℕ} {q chi : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hchi1 : chi ≤ 1) :
    (∀ k ≤ n, (n : ℝ) / q + 1 ≤ fcU n q chi k) ∧
      (∀ k < n, fcU n q chi k + 1 / q ≤ fcU n q chi (k + 1)) ∧
      (∀ k ≤ n, fcU n q chi k ≤ fcMUp n q chi) := by
  have hrec (k : ℕ) (hk : k < n) (hu : 0 ≤ fcU n q chi k) :
      fcU n q chi k + 1 / q ≤ fcU n q chi (k + 1) := by
    have := fcU_step hq0 hq1 hchi1 hk
    have : 0 ≤ (1 - (1 + chi) * q) * fcU n q chi k := mul_nonneg (by nlinarith) hu
    have hdiv : 1 / q ≤ fcU n q chi (k + 1) - fcU n q chi k :=
      (div_le_iff₀ hq0).mpr (by linarith)
    linarith
  have hmain : ∀ k ≤ n, (n : ℝ) / q + 1 ≤ fcU n q chi k ∧
      (k < n → fcU n q chi k + 1 / q ≤ fcU n q chi (k + 1)) := fun k hk ↦ by
    induction k with
    | zero =>
      have h0 := fcU_zero n hq0 hq1 hchi1
      exact ⟨h0.ge, fun hlt ↦ hrec 0 hlt (by rw [h0]; positivity)⟩
    | succ k ih =>
      obtain ⟨ih_lb, ih_step⟩ := ih (by omega)
      have hlb : (n : ℝ) / q + 1 ≤ fcU n q chi (k + 1) :=
        le_trans ih_lb (le_trans (le_add_of_nonneg_right (by positivity)) (ih_step (by omega)))
      exact ⟨hlb, fun hlt ↦ hrec (k + 1) hlt (le_trans (by positivity) hlb)⟩
  have hle_n : ∀ d k, k + d = n → fcU n q chi k ≤ fcMUp n q chi := fun d ↦ by
    induction d with
    | zero => intro k hk; subst hk; dsimp [fcU]; simp
    | succ d ih =>
      intro k hk; have := (hmain k (by omega)).2 (by omega); have : 0 ≤ 1 / q := by positivity
      exact le_trans (by linarith) (ih (k + 1) (by omega))
  exact ⟨fun k hk ↦ (hmain k hk).1, fun k hk ↦ (hmain k hk.le).2 hk,
    fun k hk ↦ hle_n (n - k) k (Nat.add_sub_of_le hk)⟩

private lemma fcF_nonneg {n : ℕ} {q chi : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hchi1 : chi ≤ 1) {k : ℕ} (hk : k ≤ n) : 0 ≤ fcF n q chi k := by
  dsimp only [fcF]; linarith [(fcU_nonneg_and_step hq0 hq1 hchi1).2.2 k hk]

private lemma fcH0_nonneg (n : ℕ) {q chi : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1 / 2)
    (hchi1 : chi ≤ 1) : 0 ≤ fcH0 n q chi := by
  rw [show fcH0 n q chi = fcF n q chi 0 by
    dsimp only [fcF, fcH0]; rw [fcU_zero n hq0 hq1 hchi1]]
  exact fcF_nonneg hq0 hq1 hchi1 (Nat.zero_le n)

private lemma fcH0_le_bound (n : ℕ) {eps chi : ℝ} (heps0 : 0 ≤ eps) (heps1 : eps < 1)
    (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) :
    let q := (1 - eps) / 2
    fcH0 n q chi ≤ (4 * (n : ℝ) / (1 - eps) + 1) * ((2 - chi * (1 - eps)) / (1 - eps)) ^ n := by
  intro q; have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 / 2 := by dsimp [q]; linarith
  obtain ⟨hden_ge, hα0, hα1⟩ := fcAlpha_pos_le hq0 hq1 hchi1
  have hsum_le : ∑ j ∈ range n, (fcAlpha q chi) ^ j ≤ (n : ℝ) :=
    (sum_le_sum fun _ _ ↦ pow_le_one₀ hα0.le hα1).trans_eq (by simp)
  have hdiv_le : (∑ j ∈ range n, (fcAlpha q chi) ^ j) / (1 - chi * q) ≤ (n : ℝ) / q :=
    (div_le_div_of_nonneg_right hsum_le (lt_of_lt_of_le hq0 hden_ge).le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hq0 hden_ge)
  have h1e : 1 - eps ≠ 0 := by linarith
  have hα_inv : (fcAlpha q chi)⁻¹ = (2 - chi * (1 - eps)) / (1 - eps) := by
    dsimp [fcAlpha, q]; field_simp [h1e]
  have h4n : 2 * (n : ℝ) / q + 1 = 4 * (n : ℝ) / (1 - eps) + 1 := by
    dsimp [q]; field_simp [h1e]; ring
  have hM_le : fcMUp n q chi ≤
      (4 * (n : ℝ) / (1 - eps) + 1) * ((2 - chi * (1 - eps)) / (1 - eps)) ^ n := by
    dsimp only [fcMUp]; rw [hα_inv, mul_comm, ← h4n]
    exact mul_le_mul_of_nonneg_right
      (by linarith [hdiv_le, show 2 * (n : ℝ) / q = (n : ℝ) / q + (n : ℝ) / q by ring])
      (pow_nonneg (div_nonneg (by nlinarith) (by linarith)) n)
  dsimp only [fcH0]; linarith [show (0 : ℝ) ≤ (n : ℝ) / q + 1 by positivity]

private lemma flowCancelledKernel_isClosedSet {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (S : Set (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V)) (chi : ℝ)
    (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S) :
    (flowCancelledKernel K chi).IsClosedSet {p : LiftedState n V | p.1 ∈ S} := by
  rw [Kernel.isClosedSet_def]; rintro ⟨z, d⟩ hzS
  refine (measure_null_iff_singleton
    (Set.toFinite {p : LiftedState n V | p.1 ∈ S}ᶜ).countable).mpr ?_
  rintro ⟨u, d'⟩ hu_not; change u ∉ S at hu_not; have huz : u ≠ z := fun h ↦ hu_not (h ▸ hzS)
  have hK0 : (K z).real {u} = 0 := by_contra fun hne ↦
    hu_not (hclosed z hzS u (lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)))
  by_cases hinact : fwdMass K z + bwdMass K z = 0 ∨ chi < 0 ∨ 1 < chi
  · rw [flowCancelledKernel_apply_of_inactive K d hinact]; exact dirac_pair_of_ne_fst huz.symm
  · push Not at hinact; rcases hinact with ⟨hz0, hchi0, hchi1⟩; cases d <;> cases d'
    · by_cases hlt : depth z < depth u
      · rw [flowCancelledKernel_apply_down_child K hchi0 hchi1 hz0 hlt, hK0, ENNReal.ofReal_zero]
      · exact flowCancelledKernel_apply_down_down_of_not_lt_of_ne K hchi0 hchi1 hz0 hlt huz
    · exact flowCancelledKernel_apply_down_up_of_ne K hchi0 hchi1 hz0 huz
    · exact flowCancelledKernel_apply_up_down_of_ne K hchi0 hchi1 hz0 huz
    · by_cases hlt : depth u < depth z
      · rw [flowCancelledKernel_apply_up_parent K hchi0 hchi1 hz0 hlt, hK0, ENNReal.ofReal_zero]
      · exact flowCancelledKernel_apply_up_up_of_not_lt_of_ne K hchi0 hchi1 hz0 hlt huz

private lemma sum_flowCancelled_sameDir {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)]
    (Kt : Kernel (LiftedState n V) (LiftedState n V)) (g : LiftedState n V → ℝ≥0∞)
    (z : MaskedState n V) (d : MomentumDir) (p : MaskedState n V → Prop) [DecidablePred p]
    (hpz : ¬ p z) (K : Kernel (MaskedState n V) (MaskedState n V)) (mStay mDir : ℝ)
    (hm_nn : 0 ≤ mStay) (hM : ∑ u ∈ univ.filter p, (K z).real {u} = mDir) (vStay vStep : ℝ)
    (hs_nn : 0 ≤ vStay) (ht_nn : 0 ≤ vStep) (hgz : g (z, d) = ENNReal.ofReal vStay)
    (hstay_k : Kt (z, d) {(z, d)} = ENNReal.ofReal mStay)
    (hmove : ∀ u : MaskedState n V, u ≠ z → g (u, d) * Kt (z, d) {(u, d)} =
      ENNReal.ofReal (if p u then (K z).real {u} * vStep else 0)) :
    ∑ u : MaskedState n V, g (u, d) * Kt (z, d) {(u, d)} =
      ENNReal.ofReal (mDir * vStep + mStay * vStay) := by
  classical
  rw [← add_sum_erase univ _ (mem_univ z), hgz, hstay_k, mul_comm (ENNReal.ofReal _),
    ← ENNReal.ofReal_mul hm_nn]
  have hrest :
      ∑ u ∈ univ.erase z, g (u, d) * Kt (z, d) {(u, d)} = ENNReal.ofReal (mDir * vStep) := by
    have heq :=
      add_sum_erase univ (fun u ↦ if p u then (K z).real {u} * vStep else 0) (mem_univ z)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hpz), zero_add] at heq
    rw [sum_congr rfl (fun u hu ↦ hmove u (ne_of_mem_erase hu)),
      ← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ by
        split_ifs <;> [exact mul_nonneg measureReal_nonneg ht_nn; exact le_rfl],
      heq, ← sum_filter, ← sum_mul, hM]
  rw [hrest, add_comm, ← ENNReal.ofReal_add (mul_nonneg (by
    rw [← hM]; exact sum_nonneg fun _ _ ↦ measureReal_nonneg) ht_nn) (mul_nonneg hm_nn hs_nn)]

private lemma sum_flowCancelled_switchDir {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] (Kt : Kernel (LiftedState n V) (LiftedState n V))
    (g : LiftedState n V → ℝ≥0∞) (z : MaskedState n V) (d d' : MomentumDir) (mSw val : ℝ)
    (hsw_nn : 0 ≤ mSw) (hgz : g (z, d') = ENNReal.ofReal val)
    (hsw_k : Kt (z, d) {(z, d')} = ENNReal.ofReal mSw)
    (hne : ∀ u, u ≠ z → Kt (z, d) {(u, d')} = 0) :
    ∑ u : MaskedState n V, g (u, d') * Kt (z, d) {(u, d')} = ENNReal.ofReal (mSw * val) := by
  rw [sum_eq_single z (fun u _ huz ↦ by rw [hne u huz, mul_zero]) (fun h ↦ absurd (mem_univ z) h),
    hgz, hsw_k, mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul hsw_nn]

private lemma lintegral_flowCancelled_potential {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (K : Kernel (MaskedState n V) (MaskedState n V)) {chi : ℝ} (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (g : LiftedState n V → ℝ≥0∞) (f hUp : ℕ → ℝ) (hf_nn : ∀ k ≤ n, 0 ≤ f k)
    (hh_nn : ∀ k < n, 0 ≤ hUp k)
    (hg_dn : ∀ u : MaskedState n V, g (u, .down) = ENNReal.ofReal (f (depth u)))
    (hg_up : ∀ u : MaskedState n V, depth u < n → g (u, .up) = ENNReal.ofReal (hUp (depth u)))
    {z : MaskedState n V} (hz_lt : depth z < n) (hz_ne : fwdMass K z + bwdMass K z ≠ 0)
    (hz_unit : ∀ u, 0 < (K z).real {u} → depth u = depth z + 1 ∨ depth z = depth u + 1) :
    (∫⁻ p, g p ∂(flowCancelledKernel K chi (z, .down)) =
      ENNReal.ofReal (fwdMass K z * f (depth z + 1) + (chi * minDirMass K z) * f (depth z) +
        (bwdMass K z - chi * minDirMass K z) * hUp (depth z))) ∧
    (∫⁻ p, g p ∂(flowCancelledKernel K chi (z, .up)) =
      ENNReal.ofReal (bwdMass K z * hUp (depth z - 1) + (chi * minDirMass K z) * hUp (depth z) +
        (fwdMass K z - chi * minDirMass K z) * f (depth z))) := by
  classical
  have hm_nn : 0 ≤ chi * minDirMass K z := mul_nonneg hchi0 (minDirMass_nonneg K z)
  have hchim_le := mul_le_of_le_one_left (minDirMass_nonneg K z) hchi1
  have hbw_sw : 0 ≤ bwdMass K z - chi * minDirMass K z :=
    sub_nonneg.mpr (hchim_le.trans (minDirMass_le_bwdMass K z))
  have hfw_sw : 0 ≤ fwdMass K z - chi * minDirMass K z :=
    sub_nonneg.mpr (hchim_le.trans (minDirMass_le_fwdMass K z))
  have hfz_nn := hf_nn (depth z) hz_lt.le; have hf1_nn := hf_nn (depth z + 1) hz_lt
  have hhz_nn := hh_nn (depth z) hz_lt; have hh1_nn := hh_nn (depth z - 1) (by omega)
  constructor
  · rw [lintegral_fintype, Fintype.sum_prod_type]; simp_rw [sum_momentumDir, sum_add_distrib]
    have hdn := sum_flowCancelled_sameDir (flowCancelledKernel K chi) g z .down
      (fun u ↦ depth z < depth u) (lt_irrefl _) K (chi * minDirMass K z) (fwdMass K z) hm_nn
      (fwdMass_def K z).symm (f (depth z)) (f (depth z + 1)) hfz_nn hf1_nn (hg_dn z)
      (flowCancelledKernel_apply_down_stay K hchi0 hchi1 hz_ne) fun u hne ↦ by
        rw [hg_dn u]; by_cases hzu : depth z < depth u
        · rw [flowCancelledKernel_apply_down_child K hchi0 hchi1 hz_ne hzu]
          by_cases h0 : (K z).real {u} = 0
          · simp [hzu, h0]
          · have hdu : depth u = depth z + 1 := (hz_unit u
              (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0))).resolve_right (by omega)
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzu h), hdu, mul_comm (ENNReal.ofReal _),
              ← ENNReal.ofReal_mul measureReal_nonneg]
        · rw [flowCancelledKernel_apply_down_down_of_not_lt_of_ne K hchi0 hchi1 hz_ne hzu hne,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hzu), mul_zero, ENNReal.ofReal_zero]
    have hup := sum_flowCancelled_switchDir (flowCancelledKernel K chi) g z .down .up
      (bwdMass K z - chi * minDirMass K z) (hUp (depth z)) hbw_sw (hg_up z hz_lt)
      (flowCancelledKernel_apply_down_switch K hchi0 hchi1 hz_ne)
      fun u huz ↦ flowCancelledKernel_apply_down_up_of_ne K hchi0 hchi1 hz_ne huz
    rw [hdn, hup, ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (fwdMass_nonneg K z) hf1_nn)
      (mul_nonneg hm_nn hfz_nn)) (mul_nonneg hbw_sw hhz_nn)]
  · rw [lintegral_fintype, Fintype.sum_prod_type]; simp_rw [sum_momentumDir, sum_add_distrib]
    have hup := sum_flowCancelled_sameDir (flowCancelledKernel K chi) g z .up
      (fun u ↦ depth u < depth z) (lt_irrefl _) K (chi * minDirMass K z) (bwdMass K z) hm_nn
      (bwdMass_def K z).symm (hUp (depth z)) (hUp (depth z - 1)) hhz_nn hh1_nn (hg_up z hz_lt)
      (flowCancelledKernel_apply_up_stay K hchi0 hchi1 hz_ne) fun u hne ↦ by
        by_cases huz : depth u < depth z
        · rw [hg_up u (lt_trans huz hz_lt),
            flowCancelledKernel_apply_up_parent K hchi0 hchi1 hz_ne huz]
          by_cases h0 : (K z).real {u} = 0
          · simp [huz, h0]
          · have hdu : depth u = depth z - 1 := by
              rcases hz_unit u (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)) with h1 | h2 <;>
                omega
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd huz h), hdu, mul_comm (ENNReal.ofReal _),
              ← ENNReal.ofReal_mul measureReal_nonneg]
        · rw [flowCancelledKernel_apply_up_up_of_not_lt_of_ne K hchi0 hchi1 hz_ne huz hne,
            ite_eq_right_iff.mpr (fun h ↦ absurd h huz), mul_zero, ENNReal.ofReal_zero]
    have hdn := sum_flowCancelled_switchDir (flowCancelledKernel K chi) g z .up .down
      (fwdMass K z - chi * minDirMass K z) (f (depth z)) hfw_sw (hg_dn z)
      (flowCancelledKernel_apply_up_switch K hchi0 hchi1 hz_ne)
      fun u huz ↦ flowCancelledKernel_apply_up_down_of_ne K hchi0 hchi1 hz_ne huz
    rw [hdn, hup, add_comm, ← ENNReal.ofReal_add (add_nonneg (mul_nonneg (bwdMass_nonneg K z)
      hh1_nn) (mul_nonneg hm_nn hhz_nn)) (mul_nonneg hfw_sw hfz_nn)]

/-- **Theorem (`thm:robust_flow_cancelled_hitting`)**: exact non-asymptotic upper bound on the
first-leaf hitting time of `flowCancelledKernel K chi` initialized at `(rootState n V, .down)`
under `isDirectionalNearBalance S K eps` (`0 ≤ chi ≤ 1`). -/
theorem robust_flow_cancelled_hitting {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (S : Set (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V))
    [IsMarkovKernel K] {chi : ℝ} [IsMarkovKernel (flowCancelledKernel K chi)]
    (hroot : rootState n V ∈ S) (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, depth z < n → ∀ u, 0 < (K z).real {u} →
      depth u = depth z + 1 ∨ depth z = depth u + 1)
    (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) {eps : ℝ} (hbal : isDirectionalNearBalance S K eps) :
    (liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ≤
      (4 * (n : ℝ) / (1 - eps) + 1) * ((2 - chi * (1 - eps)) / (1 - eps)) ^ n ∧
      liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≠ ⊤ := by
  obtain ⟨heps0, heps1, hp⟩ := (isDirectionalNearBalance_def S K eps).mp hbal
  let q : ℝ := (1 - eps) / 2
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hq1 : q ≤ 1 / 2 := by dsimp [q]; linarith
  let g : LiftedState n V → ℝ≥0∞ := fun p ↦ if depth p.1 = n then 0 else
    ENNReal.ofReal (if p.2 = .down then fcF n q chi (depth p.1) else fcHUp n q chi (depth p.1))
  have hg_dn (u : MaskedState n V) : g (u, .down) = ENNReal.ofReal (fcF n q chi (depth u)) := by
    dsimp only [g]; by_cases hu : depth u = n
    · simp [hu, show fcF n q chi n = 0 by dsimp only [fcF, fcU]; simp]
    · simp [hu]
  have hg_up (u : MaskedState n V) (hu : depth u < n) :
      g (u, .up) = ENNReal.ofReal (fcHUp n q chi (depth u)) := by dsimp only [g]; simp [hu.ne]
  have hf_nn : ∀ k ≤ n, 0 ≤ fcF n q chi k := fun _ hk ↦ fcF_nonneg hq0 hq1 hchi1 hk
  have hh0_nn : 0 ≤ fcH0 n q chi := fcH0_nonneg n hq0 hq1 hchi1
  have hh_nn (k : ℕ) : 0 ≤ fcHUp n q chi k := by dsimp only [fcHUp]; positivity
  have hstep : ∀ p ∈ ({p : LiftedState n V | p.1 ∈ S} : Set (LiftedState n V)),
      p ∉ liftedLeafTargetSet n V → 1 + ∫⁻ r, g r ∂(flowCancelledKernel K chi p) ≤ g p := by
    rintro ⟨z, d⟩ hzS hpA
    have hz_lt : depth z < n := lt_of_le_of_ne (depth_le z) (by simpa using hpA)
    have hsum : fwdMass K z + bwdMass K z = 1 := fwdMass_add_bwdMass_eq_one K fun u hu ↦
      (hunit z hzS hz_lt u hu).imp (fun h ↦ by omega) (fun h ↦ by omega)
    have hz_ne : fwdMass K z + bwdMass K z ≠ 0 := by rw [hsum]; exact one_ne_zero
    obtain ⟨hdn_int, hup_int⟩ := lintegral_flowCancelled_potential K hchi0 hchi1 g
      (fcF n q chi) (fcHUp n q chi) hf_nn (fun k _ ↦ hh_nn k) hg_dn hg_up hz_lt hz_ne
      (hunit z hzS hz_lt)
    have hm_nn : 0 ≤ chi * minDirMass K z := mul_nonneg hchi0 (minDirMass_nonneg K z)
    have hchim_le := mul_le_of_le_one_left (minDirMass_nonneg K z) hchi1
    have hbw_sw : 0 ≤ bwdMass K z - chi * minDirMass K z :=
      sub_nonneg.mpr (hchim_le.trans (minDirMass_le_bwdMass K z))
    have hfw_sw : 0 ≤ fwdMass K z - chi * minDirMass K z :=
      sub_nonneg.mpr (hchim_le.trans (minDirMass_le_fwdMass K z))
    have hd0 (h0 : depth z = 0) : bwdMass K z = 0 ∧ fwdMass K z = 1 ∧ minDirMass K z = 0 := by
      have hb0 : bwdMass K z = 0 := by
        rw [bwdMass_def]; exact sum_eq_zero fun r hr ↦ by have := (mem_filter.mp hr).2; omega
      exact ⟨hb0, by linarith, by rw [minDirMass_def, hb0, min_eq_right (fwdMass_nonneg K z)]⟩
    cases d
    · rw [hdn_int, hg_dn z, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
        (add_nonneg (add_nonneg (mul_nonneg (fwdMass_nonneg K z) (hf_nn _ hz_lt))
          (mul_nonneg hm_nn (hf_nn _ hz_lt.le))) (mul_nonneg hbw_sw (hh_nn _)))]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_ne (depth z) 0 with h0 | h0
      · obtain ⟨hb0, hf1, hm0⟩ := hd0 h0; rw [h0, hb0, hf1, hm0]
        have hs := (fcU_nonneg_and_step hq0 hq1 hchi1).2.1 0 hn
        have h1q : 1 ≤ 1 / q := (one_le_div hq0).mpr (by linarith)
        dsimp only [fcF] at hs ⊢; linarith
      · have hk1 : 1 ≤ depth z := Nat.pos_of_ne_zero h0
        obtain ⟨hf_lb, _, hb_lb, _⟩ :=
          (abs_fwdMass_sub_bwdMass_le_iff K hsum eps).mp (hp z hzS hk1 (by omega))
        have hfq : q ≤ fwdMass K z := hf_lb
        have hbq : q ≤ bwdMass K z := hb_lb
        have hm_lb : q ≤ minDirMass K z := by rw [minDirMass_def]; exact le_min hfq hbq
        have hh_le : fcHUp n q chi (depth z) ≤ fcMUp n q chi := by
          dsimp only [fcHUp, fcH0]
          linarith [div_le_div_of_nonneg_right (Nat.cast_le.mpr hz_lt.le) hq0.le]
        have hu := fcU_nonneg_and_step (n := n) hq0 hq1 hchi1
        have h1 := mul_le_mul_of_nonneg_left hh_le hbw_sw
        have h2 := mul_le_mul_of_nonneg_right hfq
          (le_trans (by positivity) (hu.1 (depth z + 1) hz_lt))
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_lb hchi0)
          (le_trans (by positivity) (hu.1 (depth z) hz_lt.le))
        have halg : 1 + (fwdMass K z * (fcMUp n q chi - fcU n q chi (depth z + 1)) +
              chi * minDirMass K z * (fcMUp n q chi - fcU n q chi (depth z)) +
              (bwdMass K z - chi * minDirMass K z) * fcMUp n q chi) =
            (fwdMass K z + bwdMass K z) * fcMUp n q chi + 1 -
              fwdMass K z * fcU n q chi (depth z + 1) -
              chi * minDirMass K z * fcU n q chi (depth z) := by ring
        rw [hsum, one_mul] at halg
        have hst : q * fcU n q chi (depth z + 1) + (chi * q) * fcU n q chi (depth z) =
            fcU n q chi (depth z) + 1 := by
          have := fcU_step hq0 hq1 hchi1 hz_lt; rw [sub_mul, one_mul] at this; linarith
        dsimp only [fcF]; linarith [h1, h2, h3, halg, hst]
    · rw [hup_int, hg_up z hz_lt, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
        (add_nonneg (add_nonneg (mul_nonneg (bwdMass_nonneg K z) (hh_nn _))
          (mul_nonneg hm_nn (hh_nn _))) (mul_nonneg hfw_sw (hf_nn _ hz_lt.le)))]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_ne (depth z) 0 with h0 | h0
      · obtain ⟨hb0, hf1, hm0⟩ := hd0 h0
        rw [h0, hb0, hf1, hm0, show fcF n q chi 0 = fcH0 n q chi by
          dsimp only [fcF, fcH0]; rw [fcU_zero n hq0 hq1 hchi1]]
        dsimp only [fcHUp]; simp; linarith
      · have hk1 : 1 ≤ depth z := Nat.pos_of_ne_zero h0
        obtain ⟨_, _, hb_lb, _⟩ :=
          (abs_fwdMass_sub_bwdMass_le_iff K hsum eps).mp (hp z hzS hk1 (by omega))
        have hf_le : fcF n q chi (depth z) ≤ fcHUp n q chi (depth z) := by
          have := (fcU_nonneg_and_step (n := n) hq0 hq1 hchi1).1 _ hz_lt.le
          have : 0 ≤ (depth z : ℝ) / q := by positivity
          dsimp only [fcF, fcHUp, fcH0]; linarith
        have h1 := mul_le_mul_of_nonneg_left hf_le hfw_sw
        have hpred : fcHUp n q chi (depth z - 1) = fcHUp n q chi (depth z) - 1 / q := by
          dsimp only [fcHUp]; rw [Nat.cast_sub hk1, Nat.cast_one]; ring
        have hq_div : 1 ≤ bwdMass K z / q := (one_le_div hq0).mpr hb_lb
        have hc : bwdMass K z * (fcHUp n q chi (depth z) - 1 / q) +
              (chi * minDirMass K z) * fcHUp n q chi (depth z) +
              (fwdMass K z - chi * minDirMass K z) * fcHUp n q chi (depth z) =
            (fwdMass K z + bwdMass K z) * fcHUp n q chi (depth z) - bwdMass K z / q := by ring
        rw [hpred]; rw [hsum, one_mul] at hc; linarith
  have hle_g : liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≤
      ENNReal.ofReal (fcH0 n q chi) := by
    rw [liftedMeanLeafHittingTime_def]
    exact (meanSetHittingTime_le_of_superharmonic_on_closed (flowCancelledKernel K chi)
      (flowCancelledKernel_isClosedSet S K chi hclosed) hstep hroot).trans_eq
      (by rw [hg_dn, depth_rootState]; dsimp only [fcF, fcH0]; rw [fcU_zero n hq0 hq1 hchi1])
  refine ⟨?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle_g⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_g).trans
    ((ENNReal.toReal_ofReal hh0_nn).trans_le (fcH0_le_bound n heps0 heps1 hchi0 hchi1))

theorem one_le_liftedMeanLeafHittingTime {n : ℕ} {V : Type*} [Finite V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (Kt : Kernel (LiftedState n V) (LiftedState n V)) [IsMarkovKernel Kt]
    (d : MomentumDir) : 1 ≤ liftedMeanLeafHittingTime Kt (rootState n V, d) := by
  rw [liftedMeanLeafHittingTime_def, Kt.meanSetHittingTime_eq_one_add_lintegral
    (Set.toFinite _).measurableSet
    (by rw [mem_liftedLeafTargetSet_iff, depth_rootState]; exact hn.ne)]
  exact le_self_add

/-- Linear `O_{c, c_χ}(n)` first-leaf hitting bound for `flowCancelledKernel K chi` when
`eps ≤ min (c / n) (1 / 2)` and `1 - chi ≤ c_chi / n` (`0 ≤ c`, `0 ≤ c_chi`). -/
theorem robust_flow_cancelled_hitting_linear {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (S : Set (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V))
    [IsMarkovKernel K] {chi : ℝ} [IsMarkovKernel (flowCancelledKernel K chi)]
    (hroot : rootState n V ∈ S) (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, depth z < n → ∀ u, 0 < (K z).real {u} →
      depth u = depth z + 1 ∨ depth z = depth u + 1)
    {c c_chi eps : ℝ} (_hc : 0 ≤ c) (_hc_chi : 0 ≤ c_chi) (heps0 : 0 ≤ eps)
    (heps_c : eps ≤ c / (n : ℝ)) (heps_half : eps ≤ 1 / 2) (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hchi_c : 1 - chi ≤ c_chi / (n : ℝ))
    (hp : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 → |fwdMass K z - bwdMass K z| ≤ eps) :
    (liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ≤
      9 * Real.exp (2 * (c_chi + 2 * c)) * (n : ℝ) ∧
      liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≠ ⊤ := by
  obtain ⟨hle, hne⟩ := robust_flow_cancelled_hitting hn S K hroot hclosed hunit hchi0 hchi1
    ((isDirectionalNearBalance_def S K eps).mpr ⟨heps0, by linarith, hp⟩)
  refine ⟨hle.trans ?_, hne⟩
  have h1e : 1 / 2 ≤ 1 - eps := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpref : 4 * (n : ℝ) / (1 - eps) + 1 ≤ 9 * (n : ℝ) := by
    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * (n : ℝ)) (by norm_num) h1e]
  have hbase_eq : (2 - chi * (1 - eps)) / (1 - eps) =
      1 + (1 - chi + eps * (1 + chi)) / (1 - eps) := by
    have hne1 : 1 - eps ≠ 0 := by linarith
    field_simp [hne1]; ring
  have hnum_le : 1 - chi + eps * (1 + chi) ≤ (c_chi + 2 * c) / (n : ℝ) := by
    have := mul_le_mul heps_c (by linarith : 1 + chi ≤ 2) (by linarith) (by positivity)
    linarith [show (c_chi + 2 * c) / (n : ℝ) = c_chi / (n : ℝ) + (c / (n : ℝ)) * 2 by ring]
  have hfrac_le : (1 - chi + eps * (1 + chi)) / (1 - eps) ≤ 2 * (c_chi + 2 * c) / (n : ℝ) :=
    (div_le_div₀ (by positivity) hnum_le (by norm_num) h1e).trans_eq (by ring)
  have hbase_nn : 0 ≤ (2 - chi * (1 - eps)) / (1 - eps) := div_nonneg (by nlinarith) (by linarith)
  have hbase_exp : (2 - chi * (1 - eps)) / (1 - eps) ≤
      Real.exp (2 * (c_chi + 2 * c) / (n : ℝ)) := by
    have := Real.add_one_le_exp (2 * (c_chi + 2 * c) / (n : ℝ)); rw [hbase_eq]; linarith
  have hpow_le : ((2 - chi * (1 - eps)) / (1 - eps)) ^ n ≤ Real.exp (2 * (c_chi + 2 * c)) :=
    (pow_le_pow_left₀ hbase_nn hbase_exp n).trans_eq (by
      rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne'])
  exact (mul_le_mul hpref hpow_le (pow_nonneg hbase_nn n) (by positivity)).trans_eq (by ring)

/-- Asymptotic (`n ≥ 2c`) version of `robust_flow_cancelled_hitting_linear` omitting
`eps ≤ 1 / 2`. -/
theorem robust_flow_cancelled_hitting_linear_of_ge {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (S : Set (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V))
    [IsMarkovKernel K] {chi : ℝ} [IsMarkovKernel (flowCancelledKernel K chi)]
    (hroot : rootState n V ∈ S) (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, depth z < n → ∀ u, 0 < (K z).real {u} →
      depth u = depth z + 1 ∨ depth z = depth u + 1)
    {c c_chi eps : ℝ} (hc : 0 ≤ c) (hc_chi : 0 ≤ c_chi) (hn2c : 2 * c ≤ (n : ℝ))
    (heps0 : 0 ≤ eps) (heps_c : eps ≤ c / (n : ℝ)) (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hchi_c : 1 - chi ≤ c_chi / (n : ℝ))
    (hp : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 → |fwdMass K z - bwdMass K z| ≤ eps) :
    (liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ≤
      9 * Real.exp (2 * (c_chi + 2 * c)) * (n : ℝ) ∧
      liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≠ ⊤ :=
  robust_flow_cancelled_hitting_linear hn S K hroot hclosed hunit hc hc_chi heps0 heps_c
    (heps_c.trans ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith))) hchi0 hchi1 hchi_c hp

/-- Maximally flow-cancelled (`χ = 1`) specialization of `thm:robust_flow_cancelled_hitting`. -/
theorem robust_flow_cancelled_hitting_chi_one {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (S : Set (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V))
    [IsMarkovKernel K] [IsMarkovKernel (flowCancelledKernel K 1)]
    (hroot : rootState n V ∈ S) (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, depth z < n → ∀ u, 0 < (K z).real {u} →
      depth u = depth z + 1 ∨ depth z = depth u + 1)
    {eps : ℝ} (hbal : isDirectionalNearBalance S K eps) :
    (liftedMeanLeafHittingTime (flowCancelledKernel K 1) (rootState n V, .down)).toReal ≤
      (4 * (n : ℝ) / (1 - eps) + 1) * ((1 + eps) / (1 - eps)) ^ n ∧
      liftedMeanLeafHittingTime (flowCancelledKernel K 1) (rootState n V, .down) ≠ ⊤ := by
  have h := robust_flow_cancelled_hitting hn S K hroot hclosed hunit zero_le_one le_rfl hbal
  rwa [show 2 - (1 : ℝ) * (1 - eps) = 1 + eps by ring] at h

/-- Asymptotic `Asymptotics.IsBigO` formulation of `thm:robust_flow_cancelled_hitting` along
sequences of chains with `eps n ≤ min (c / n) (1 / 2)` and `1 - chi n ≤ c_chi / n`. -/
theorem robust_flow_cancelled_hitting_isBigO (V : ℕ → Type*)
    [∀ n, Fintype (V n)] [∀ n, MeasurableSpace (MaskedState n (V n))]
    [∀ n, MeasurableSingletonClass (MaskedState n (V n))]
    (S : ∀ n, Set (MaskedState n (V n)))
    (K : ∀ n, Kernel (MaskedState n (V n)) (MaskedState n (V n))) [∀ n, IsMarkovKernel (K n)]
    (chi eps : ℕ → ℝ) [∀ n, IsMarkovKernel (flowCancelledKernel (K n) (chi n))]
    (c c_chi : ℝ) (hc : 0 ≤ c) (hc_chi : 0 ≤ c_chi)
    (hev : ∀ᶠ n : ℕ in Filter.atTop,
      0 < n ∧ rootState n (V n) ∈ S n ∧
      (∀ z ∈ S n, ∀ u, 0 < (K n z).real {u} → u ∈ S n) ∧
      (∀ z ∈ S n, depth z < n → ∀ u, 0 < (K n z).real {u} →
        depth u = depth z + 1 ∨ depth z = depth u + 1) ∧
      0 ≤ eps n ∧ eps n ≤ c / (n : ℝ) ∧ eps n ≤ 1 / 2 ∧
      0 ≤ chi n ∧ chi n ≤ 1 ∧ 1 - chi n ≤ c_chi / (n : ℝ) ∧
      ∀ z ∈ S n, 1 ≤ depth z → depth z ≤ n - 1 → |fwdMass (K n) z - bwdMass (K n) z| ≤ eps n) :
    Asymptotics.IsBigO Filter.atTop
      (fun n : ℕ ↦ (liftedMeanLeafHittingTime (flowCancelledKernel (K n) (chi n))
        (rootState n (V n), .down)).toReal)
      (fun n : ℕ ↦ (n : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨9 * Real.exp (2 * (c_chi + 2 * c)), ?_⟩
  filter_upwards [hev] with n ⟨hn0, hr, hcl, hu, he0, hec, heh, hc0, hc1, hcc, hp⟩
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  exact (robust_flow_cancelled_hitting_linear hn0 (S n) (K n) hr hcl hu hc hc_chi
    he0 hec heh hc0 hc1 hcc hp).1

end FlowCancelledHitting

/-! ### 3. Depth-Axis Speedup with Near-Maximal Momentum
(`cor:robust_depth_axis_speedup`) -/

section DepthAxisSpeedup

/-- **Corollary (`cor:robust_depth_axis_speedup`)**: under directional near-balance
`eps ≤ min (c / n) (1 / 2)` (`c > 0`) and near-maximal flow cancellation `1 - chi ≤ c_chi / n`
(`c_chi ≥ 0`, including `χ = 1` via `c_chi = 0`), the no-momentum chain hits a leaf in
`Θ_c(n^2)` steps, the flow-cancelled momentum lift hits a leaf in `O_{c, c_χ}(n)` steps, and
the speedup ratio is `Ω_{c, c_χ}(n)`. -/
theorem robust_depth_axis_speedup {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (S : Set (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V))
    [IsMarkovKernel K] {chi : ℝ} [IsMarkovKernel (flowCancelledKernel K chi)]
    (hroot : rootState n V ∈ S) (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, depth z < n → ∀ u, 0 < (K z).real {u} →
      depth u = depth z + 1 ∨ depth z = depth u + 1)
    {c c_chi eps : ℝ} (hc : 0 < c) (hc_chi : 0 ≤ c_chi) (heps0 : 0 ≤ eps)
    (heps_c : eps ≤ c / (n : ℝ)) (heps_half : eps ≤ 1 / 2) (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hchi_c : 1 - chi ≤ c_chi / (n : ℝ))
    (hp : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 → |fwdMass K z - bwdMass K z| ≤ eps) :
    ((1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2 ≤
        (meanLeafHittingTime K (rootState n V)).toReal ∧
      (meanLeafHittingTime K (rootState n V)).toReal ≤ 4 * Real.exp (4 * c) * (n : ℝ) ^ 2 ∧
      meanLeafHittingTime K (rootState n V) ≠ ⊤) ∧
    ((liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ≤
        9 * Real.exp (2 * (c_chi + 2 * c)) * (n : ℝ) ∧
      liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≠ ⊤) ∧
    1 ≤ (liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ∧
    (Real.exp (-4 * c) / (18 * Real.exp (2 * (c_chi + 2 * c)))) * (n : ℝ) ≤
      (meanLeafHittingTime K (rootState n V)).toReal /
        (liftedMeanLeafHittingTime (flowCancelledKernel K chi)
          (rootState n V, .down)).toReal := by
  have hquad := no_momentum_near_balance_quadratic hn S K hroot hclosed hunit hc heps0 heps_c
    heps_half hp
  have hlin := robust_flow_cancelled_hitting_linear hn S K hroot hclosed hunit hc.le hc_chi
    heps0 heps_c heps_half hchi0 hchi1 hchi_c hp
  have h1 : 1 ≤
      (liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal := by
    simpa using ENNReal.toReal_mono hlin.2
      (one_le_liftedMeanLeafHittingTime hn (flowCancelledKernel K chi) .down)
  have hmo_pos : 0 <
      (liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal := by
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnum : ((1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2) /
        (9 * Real.exp (2 * (c_chi + 2 * c)) * (n : ℝ)) =
      (Real.exp (-4 * c) / (18 * Real.exp (2 * (c_chi + 2 * c)))) * (n : ℝ) := by
    field_simp [hn_pos.ne', (Real.exp_pos _).ne']; ring
  exact ⟨hquad, hlin, h1, hnum ▸ ((div_le_div_of_nonneg_left (by positivity) hmo_pos hlin.1).trans
    (div_le_div_of_nonneg_right hquad.1 hmo_pos.le))⟩

/-- Asymptotic (`n ≥ 2c`) version of `robust_depth_axis_speedup` omitting `eps ≤ 1 / 2`. -/
theorem robust_depth_axis_speedup_of_ge {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (S : Set (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V))
    [IsMarkovKernel K] {chi : ℝ} [IsMarkovKernel (flowCancelledKernel K chi)]
    (hroot : rootState n V ∈ S) (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, depth z < n → ∀ u, 0 < (K z).real {u} →
      depth u = depth z + 1 ∨ depth z = depth u + 1)
    {c c_chi eps : ℝ} (hc : 0 < c) (hc_chi : 0 ≤ c_chi) (hn2c : 2 * c ≤ (n : ℝ))
    (heps0 : 0 ≤ eps) (heps_c : eps ≤ c / (n : ℝ)) (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hchi_c : 1 - chi ≤ c_chi / (n : ℝ))
    (hp : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 → |fwdMass K z - bwdMass K z| ≤ eps) :
    ((1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2 ≤
        (meanLeafHittingTime K (rootState n V)).toReal ∧
      (meanLeafHittingTime K (rootState n V)).toReal ≤ 4 * Real.exp (4 * c) * (n : ℝ) ^ 2 ∧
      meanLeafHittingTime K (rootState n V) ≠ ⊤) ∧
    ((liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ≤
        9 * Real.exp (2 * (c_chi + 2 * c)) * (n : ℝ) ∧
      liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≠ ⊤) ∧
    1 ≤ (liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ∧
    (Real.exp (-4 * c) / (18 * Real.exp (2 * (c_chi + 2 * c)))) * (n : ℝ) ≤
      (meanLeafHittingTime K (rootState n V)).toReal /
        (liftedMeanLeafHittingTime (flowCancelledKernel K chi)
          (rootState n V, .down)).toReal :=
  robust_depth_axis_speedup hn S K hroot hclosed hunit hc hc_chi heps0 heps_c
    (heps_c.trans ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith))) hchi0 hchi1 hchi_c hp

end DepthAxisSpeedup

/-! ### 4. Ratio Form of the Near-Balance Condition (`cor:ratio_form_robust_speedup`) -/

section RatioFormSpeedup

/-- Pointwise bound: if `rho⁻¹ ≤ fwd / bwd ≤ rho` (`1 ≤ rho`, `fwd + bwd = 1`, `0 < bwd`), then
`|fwd - bwd| ≤ (rho - 1) / (rho + 1)`. -/
theorem abs_fwdMass_sub_bwdMass_le_of_ratio {fwd bwd rho : ℝ} (hrho : 1 ≤ rho)
    (hsum : fwd + bwd = 1) (hbwd : 0 < bwd) (hlb : rho⁻¹ ≤ fwd / bwd) (hub : fwd / bwd ≤ rho) :
    |fwd - bwd| ≤ (rho - 1) / (rho + 1) := by
  have hrho_pos : 0 < rho := by linarith
  have h1rho : 0 < rho + 1 := by linarith
  have hb : bwd = 1 - fwd := by linarith
  have h1 : fwd ≤ rho * (1 - fwd) := by have := (div_le_iff₀ hbwd).mp hub; rwa [hb] at this
  have h2 : 1 - fwd ≤ rho * fwd := by
    have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hbwd).mp hlb) hrho_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hrho_pos.ne', one_mul] at hmul; linarith
  have hf_ub : fwd ≤ rho / (rho + 1) := (le_div_iff₀ h1rho).mpr (by linarith)
  have hf_lb : 1 / (rho + 1) ≤ fwd := (div_le_iff₀ h1rho).mpr (by linarith)
  have hlo : 2 * (1 / (rho + 1)) - 1 = -((rho - 1) / (rho + 1)) := by field_simp [h1rho.ne']; ring
  have hhi : 2 * (rho / (rho + 1)) - 1 = (rho - 1) / (rho + 1) := by field_simp [h1rho.ne']; ring
  rw [show fwd - bwd = 2 * fwd - 1 by linarith]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Corollary (`cor:ratio_form_robust_speedup`)**: ratio-form directional near-balance
`rho⁻¹ ≤ p_↓(z) / p_↑(z) ≤ rho` with `(rho - 1) / (rho + 1) ≤ min (c / n) (1 / 2)` implies the
full depth-axis speedup. -/
theorem ratio_form_robust_speedup {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (S : Set (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V))
    [IsMarkovKernel K] {chi : ℝ} [IsMarkovKernel (flowCancelledKernel K chi)]
    (hroot : rootState n V ∈ S) (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, depth z < n → ∀ u, 0 < (K z).real {u} →
      depth u = depth z + 1 ∨ depth z = depth u + 1)
    {c c_chi rho : ℝ} (hc : 0 < c) (hc_chi : 0 ≤ c_chi) (hrho : 1 ≤ rho)
    (hrho_c : (rho - 1) / (rho + 1) ≤ c / (n : ℝ)) (hrho_half : (rho - 1) / (rho + 1) ≤ 1 / 2)
    (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) (hchi_c : 1 - chi ≤ c_chi / (n : ℝ))
    (hratio : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 →
      0 < bwdMass K z ∧ rho⁻¹ ≤ fwdMass K z / bwdMass K z ∧ fwdMass K z / bwdMass K z ≤ rho) :
    isDirectionalNearBalance S K ((rho - 1) / (rho + 1)) ∧
      ((1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2 ≤
          (meanLeafHittingTime K (rootState n V)).toReal ∧
        (meanLeafHittingTime K (rootState n V)).toReal ≤ 4 * Real.exp (4 * c) * (n : ℝ) ^ 2 ∧
        meanLeafHittingTime K (rootState n V) ≠ ⊤) ∧
      ((liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ≤
          9 * Real.exp (2 * (c_chi + 2 * c)) * (n : ℝ) ∧
        liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≠ ⊤) ∧
      1 ≤ (liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ∧
      (Real.exp (-4 * c) / (18 * Real.exp (2 * (c_chi + 2 * c)))) * (n : ℝ) ≤
        (meanLeafHittingTime K (rootState n V)).toReal /
          (liftedMeanLeafHittingTime (flowCancelledKernel K chi)
            (rootState n V, .down)).toReal := by
  have heps0 : 0 ≤ (rho - 1) / (rho + 1) := div_nonneg (by linarith) (by linarith)
  have hp : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 →
      |fwdMass K z - bwdMass K z| ≤ (rho - 1) / (rho + 1) := fun z hz hk1 hkn ↦ by
    have hz_lt : depth z < n := by omega
    have hsum := fwdMass_add_bwdMass_eq_one K fun u hu ↦
      (hunit z hz hz_lt u hu).imp (fun h ↦ by omega) (fun h ↦ by omega)
    obtain ⟨hb_pos, hlb, hub⟩ := hratio z hz hk1 hkn
    exact abs_fwdMass_sub_bwdMass_le_of_ratio hrho hsum hb_pos hlb hub
  exact ⟨⟨heps0, by linarith, hp⟩, robust_depth_axis_speedup hn S K hroot hclosed hunit hc hc_chi
    heps0 hrho_c hrho_half hchi0 hchi1 hchi_c hp⟩

theorem ratio_sub_one_div_add_one_le_of_le_add {rho c₀ : ℝ} {n : ℕ}
    (hrho : 1 ≤ rho) (hrho_add : rho ≤ 1 + c₀ / (n : ℝ)) :
    (rho - 1) / (rho + 1) ≤ c₀ / (2 * (n : ℝ)) :=
  (div_le_div₀ (by linarith) (by linarith) (by norm_num) (by linarith : 2 ≤ rho + 1)).trans_eq
    (by ring)

theorem ratio_form_robust_speedup_of_add {n : ℕ} {V : Type*} [Fintype V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    (hn : 0 < n) (S : Set (MaskedState n V)) (K : Kernel (MaskedState n V) (MaskedState n V))
    [IsMarkovKernel K] {chi : ℝ} [IsMarkovKernel (flowCancelledKernel K chi)]
    (hroot : rootState n V ∈ S) (hclosed : ∀ z ∈ S, ∀ u, 0 < (K z).real {u} → u ∈ S)
    (hunit : ∀ z ∈ S, depth z < n → ∀ u, 0 < (K z).real {u} →
      depth u = depth z + 1 ∨ depth z = depth u + 1)
    {c₀ c_chi rho : ℝ} (hc₀ : 0 < c₀) (hc_chi : 0 ≤ c_chi) (hn_c : c₀ ≤ (n : ℝ))
    (hrho : 1 ≤ rho) (hrho_add : rho ≤ 1 + c₀ / (n : ℝ)) (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hchi_c : 1 - chi ≤ c_chi / (n : ℝ))
    (hratio : ∀ z ∈ S, 1 ≤ depth z → depth z ≤ n - 1 →
      0 < bwdMass K z ∧ rho⁻¹ ≤ fwdMass K z / bwdMass K z ∧ fwdMass K z / bwdMass K z ≤ rho) :
    ((1 / 2 : ℝ) * Real.exp (-2 * c₀) * (n : ℝ) ^ 2 ≤
        (meanLeafHittingTime K (rootState n V)).toReal ∧
      (meanLeafHittingTime K (rootState n V)).toReal ≤ 4 * Real.exp (2 * c₀) * (n : ℝ) ^ 2 ∧
      meanLeafHittingTime K (rootState n V) ≠ ⊤) ∧
    ((liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ≤
        9 * Real.exp (2 * (c_chi + c₀)) * (n : ℝ) ∧
      liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≠ ⊤) ∧
    1 ≤ (liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ∧
    (Real.exp (-2 * c₀) / (18 * Real.exp (2 * (c_chi + c₀)))) * (n : ℝ) ≤
      (meanLeafHittingTime K (rootState n V)).toReal /
        (liftedMeanLeafHittingTime (flowCancelledKernel K chi)
          (rootState n V, .down)).toReal := by
  have hrho_c : (rho - 1) / (rho + 1) ≤ (c₀ / 2) / (n : ℝ) :=
    (ratio_sub_one_div_add_one_le_of_le_add hrho hrho_add).trans_eq (by ring)
  have hrho_half : (rho - 1) / (rho + 1) ≤ 1 / 2 :=
    hrho_c.trans ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith))
  simpa [show -4 * (c₀ / 2) = -2 * c₀ by ring, show 4 * (c₀ / 2) = 2 * c₀ by ring,
    show 2 * (c₀ / 2) = c₀ by ring] using (ratio_form_robust_speedup hn S K hroot hclosed hunit
    (half_pos hc₀) hc_chi hrho hrho_c hrho_half hchi0 hchi1 hchi_c hratio).2

end RatioFormSpeedup

/-! ### 5. Implication of Multiplicative Verifier Accuracy
(`cor:kappa_for_linear_momentum`) -/

section KappaLinearMomentum

/-- Forward and backward directional masses for any AOAR move kernel normalized over
`aoarNeighbors`. -/
theorem fwdMass_bwdMass_of_aoar_moveKernel {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef : LeafSeq n V → ℝ} {w : MaskedState n V → MaskedState n V → ℝ}
    (tot : MaskedState n V → ℝ) (htot : ∀ z', tot z' = ∑ v ∈ aoarNeighbors piRef z', w z' v)
    (K : Kernel (MaskedState n V) (MaskedState n V))
    (hK : K = Kernel.ofFunOfCountable fun z' ↦ if tot z' = 0 then Measure.dirac z' else
      ∑ v ∈ aoarNeighbors piRef z', ENNReal.ofReal (w z' v / tot z') • Measure.dirac v)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef)
    (hw_nn : ∀ u ∈ aoarNeighbors piRef z, 0 ≤ w z u)
    (hW : 0 < (∑ c ∈ aoarChildren piRef z, w z c) + ∑ p ∈ aoarParents z, w z p) :
    fwdMass K z = (∑ c ∈ aoarChildren piRef z, w z c) /
        ((∑ c ∈ aoarChildren piRef z, w z c) + ∑ p ∈ aoarParents z, w z p) ∧
      bwdMass K z = (∑ p ∈ aoarParents z, w z p) /
        ((∑ c ∈ aoarChildren piRef z, w z c) + ∑ p ∈ aoarParents z, w z p) := by
  let K' : Kernel (MaskedState n V) (MaskedState n V) := Kernel.ofFunOfCountable fun z' ↦
    if (∑ v ∈ aoarNeighbors piRef z', w z' v) = 0 then Measure.dirac z' else
      ∑ v ∈ aoarNeighbors piRef z',
        ENNReal.ofReal (w z' v / (∑ t ∈ aoarNeighbors piRef z', w z' t)) • Measure.dirac v
  have hK' : K = K' := by rw [hK]; simp_rw [htot]; rfl
  rw [hK']
  have hsum : ∑ v ∈ aoarNeighbors piRef z, w z v =
      (∑ c ∈ aoarChildren piRef z, w z c) + ∑ p ∈ aoarParents z, w z p := by
    rw [aoarNeighbors_eq_union hz, sum_union (aoarChildren_disjoint_aoarParents piRef z)]
  have hW' : 0 < ∑ v ∈ aoarNeighbors piRef z, w z v := hsum.symm ▸ hW
  have hnot_in (u) (hu : u ∉ aoarNeighbors piRef z) : (K' z).real {u} = 0 := by
    change ((if (∑ v ∈ aoarNeighbors piRef z, w z v) = 0 then Measure.dirac z else
      ∑ v ∈ aoarNeighbors piRef z, ENNReal.ofReal
        (w z v / (∑ t ∈ aoarNeighbors piRef z, w z t)) • Measure.dirac v) {u}).toReal = 0
    simp only [hW'.ne', ↓reduceIte, sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton u)]
    rw [sum_eq_zero fun v hv ↦ by simp [show v ≠ u from fun h ↦ hu (h ▸ hv)], ENNReal.toReal_zero]
  have hsub (A : Finset (MaskedState n V)) (p : MaskedState n V → Prop) [DecidablePred p]
      (hA : ∀ u ∈ A, p u) (hnot : ∀ u ∉ A, p u → (K' z).real {u} = 0) :
      ∑ u ∈ univ.filter p, (K' z).real {u} = ∑ u ∈ A, (K' z).real {u} := by
    rw [sum_filter]; symm; rw [← sum_subset (subset_univ A)]
    · exact sum_congr rfl fun u hu ↦ by simp [hA u hu]
    · intro u _ hnA; by_cases hpu : p u <;> simp [hpu, hnot u hnA]
  have hfwd_eq : fwdMass K' z = ∑ c ∈ aoarChildren piRef z, (K' z).real {c} :=
    (fwdMass_def K' z).trans <| hsub _ _ (fun c hc ↦ by have := depth_mem_aoarChildren hc; omega)
      fun u hnc _ ↦ hnot_in u fun hu ↦ by
        rcases mem_union.mp (aoarNeighbors_eq_union hz ▸ hu) with hc | hp
        · exact hnc hc
        · exact absurd (depth_mem_aoarParents hp) (by omega)
  have hbwd_eq : bwdMass K' z = ∑ p ∈ aoarParents z, (K' z).real {p} :=
    (bwdMass_def K' z).trans <| hsub _ _ (fun p hp ↦ by have := depth_mem_aoarParents hp; omega)
      fun u hnp _ ↦ hnot_in u fun hu ↦ by
        rcases mem_union.mp (aoarNeighbors_eq_union hz ▸ hu) with hc | hp
        · exact absurd (depth_mem_aoarChildren hc) (by omega)
        · exact hnp hp
  rw [hfwd_eq, hbwd_eq]; exact aoar_dir_probs_of_moveKernel hz hw_nn hW

theorem isKappaAccurate_idealValue_bounds {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {piRef tau : LeafSeq n V → ℝ} (_hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    {z : MaskedState n V} (hz : z ∈ reachableStates piRef) :
    kappa⁻¹ * idealValue piRef tau z ≤ vHat z ∧ vHat z ≤ kappa * idealValue piRef tau z := by
  have hacc' := (isKappaAccurate_def _ _ _ _).mp hacc
  by_cases hleaf : isLeaf z
  · obtain ⟨y, rfl⟩ := exists_embedLeaf_of_isLeaf hleaf
    have hpi_y : 0 < piRef y := by simpa [refMass_embedLeaf] using mem_reachableStates_iff.mp hz
    rw [idealValue_embedLeaf_of_pos hpi_y, (isTerminalAnchored_def _ _).mp hacc'.2.2 y]
    exact ⟨mul_le_of_le_one_left (htau y) (inv_le_one_of_one_le₀ hacc'.1),
      le_mul_of_one_le_left (htau y) hacc'.1⟩
  · exact hacc'.2.1 z hz hleaf

theorem isMarkovKernel_balMoveKernel {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y)
    {vHat : MaskedState n V → ℝ} (hv : ∀ z ∈ reachableStates piRef, 0 ≤ vHat z)
    (hanc : isTerminalAnchored vHat tau) (hn : 0 < n) (hZ : 0 < normConst piRef tau)
    {beta alpha : ℕ → ℝ} (hbeta : ∀ k, k < n → 0 < beta k)
    (halpha : ∀ k, 1 ≤ k → k ≤ n → 0 < alpha k) :
    IsMarkovKernel (balMoveKernel piRef vHat beta alpha) := by
  rw [(balanced_weighted_graph hpi hv hanc hn hZ zero_lt_one hbeta halpha le_rfl).2.1]
  infer_instance

theorem balMoveKernel_posSupport_closed_and_unit {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n) {beta alpha : ℕ → ℝ}
    (hbeta : ∀ k, k < n → 0 < beta k) (halpha : ∀ k, 1 ≤ k → k ≤ n → 0 < alpha k)
    [IsMarkovKernel (balMoveKernel piRef vHat beta alpha)] (chi : ℝ) :
    rootState n V ∈ (posSupport piRef tau : Set (MaskedState n V)) ∧
      (∀ z ∈ posSupport piRef tau, ∀ u,
        0 < (balMoveKernel piRef vHat beta alpha z).real {u} → u ∈ posSupport piRef tau) ∧
      (∀ z, fwdMass (balMoveKernel piRef vHat beta alpha) z +
          bwdMass (balMoveKernel piRef vHat beta alpha) z = 0 ∨
        ∀ u, 0 < (balMoveKernel piRef vHat beta alpha z).real {u} →
          depth z < depth u ∨ depth u < depth z) ∧
      (∀ z ∈ posSupport piRef tau, depth z < n → ∀ u,
        0 < (balMoveKernel piRef vHat beta alpha z).real {u} →
          depth u = depth z + 1 ∨ depth z = depth u + 1) ∧
      IsMarkovKernel (flowCancelledKernel (balMoveKernel piRef vHat beta alpha) chi) := by
  have hacc' := (isKappaAccurate_def _ _ _ _).mp hacc
  have hk_pos : 0 < kappa := by linarith [hacc'.1]
  have hmove := (balanced_weighted_graph hpi (isKappaAccurate_nonneg hpi htau hacc) hacc'.2.2 hn
    hZ zero_lt_one hbeta halpha le_rfl).2.1
  let g := balDepthWeight beta alpha 1; let c := balEdgeWeight piRef vHat g
  have hgpos : ∀ k, 1 ≤ k → k ≤ n → 0 < g k := fun k hk1 hkn ↦ balDepthWeight_pos zero_lt_one
    (fun m _ hm ↦ hbeta m hm) (fun m hm1 hm ↦ halpha m hm1 hm.le) hk1 hkn
  have hclosure := bg_positive_support_closure hpi htau hZ hacc g (fun _ ↦ 1) 0
  have hdeg_pos : ∀ z ∈ posSupport piRef tau, 0 < ProbabilityTheory.vertexConductance c z :=
    fun z hz ↦ by
      have hzr := (mem_posSupport_iff.mp hz).1; have hzU := (mem_posSupport_iff.mp hz).2
      by_cases h0 : 0 < depth z
      · obtain ⟨i, hi⟩ := card_pos.mp (by rw [← depth_def]; exact h0)
        have hp : remaskSite z i ∈ aoarParents z := mem_aoarParents_iff.mpr ⟨i, hi, rfl⟩
        have hadj : aoarAdj piRef z (remaskSite z i) := (mem_aoarNeighbors_iff hpi).mp
          (by rw [aoarNeighbors_eq_union hzr]; exact mem_union_right _ hp)
        have hlt : ¬ depth z < depth (remaskSite z i) := by
          have := depth_mem_aoarParents hp; omega
        have hmul := mul_pos (hgpos _ h0 (depth_le z)) (lt_of_lt_of_le (mul_pos
          (inv_pos.mpr hk_pos) hzU) (isKappaAccurate_pluggedTiltedMass hpi htau hacc z).1)
        exact lt_of_lt_of_le (by
          simp only [c, balEdgeWeight_def, hadj, hlt, ↓reduceIte]
          rwa [Real.coe_toNNReal _ hmul.le])
          (ProbabilityTheory.le_vertexConductance c z (remaskSite z i))
      · have hdz0 : depth z = 0 := Nat.eq_zero_of_not_pos h0
        have hsum_pos : 0 < ∑ ch ∈ aoarChildren piRef z, tiltedMass piRef tau ch := by
          rw [aoar_sum_children_tiltedMass hpi htau hzr, hdz0, Nat.sub_zero]
          exact mul_pos (Nat.cast_pos.mpr hn) hzU
        obtain ⟨ch, hch, hchU⟩ : ∃ ch ∈ aoarChildren piRef z, 0 < tiltedMass piRef tau ch := by
          by_contra hnone; push Not at hnone; linarith [sum_nonpos hnone]
        have hadj : aoarAdj piRef z ch := (mem_aoarNeighbors_iff hpi).mp
          (by rw [aoarNeighbors_eq_union hzr]; exact mem_union_left _ hch)
        have hdc := depth_mem_aoarChildren hch; have hlt : depth z < depth ch := by omega
        have hmul := mul_pos (hgpos _ (by omega) (depth_le ch))
          (lt_of_lt_of_le (mul_pos (inv_pos.mpr hk_pos) hchU)
            (isKappaAccurate_pluggedTiltedMass hpi htau hacc ch).1)
        exact lt_of_lt_of_le (by
          simp only [c, balEdgeWeight_def, hadj, hlt, ↓reduceIte]
          rwa [Real.coe_toNNReal _ hmul.le]) (ProbabilityTheory.le_vertexConductance c z ch)
  have hadj_of_pos (z u) (hpos : 0 < ProbabilityTheory.vertexConductance c z)
      (hu : 0 < (balMoveKernel piRef vHat beta alpha z).real {u}) : aoarAdj piRef z u := by
    rw [hmove, ProbabilityTheory.conductanceKernel_real_singleton_of_pos hpos u] at hu
    by_contra hnadj; simp [c, balEdgeWeight_def, hnadj] at hu
  have hstep_all : ∀ z, fwdMass (balMoveKernel piRef vHat beta alpha) z +
      bwdMass (balMoveKernel piRef vHat beta alpha) z = 0 ∨
      ∀ u, 0 < (balMoveKernel piRef vHat beta alpha z).real {u} →
        depth z < depth u ∨ depth u < depth z := fun z ↦ by
    by_cases hdeg : ProbabilityTheory.vertexConductance c z = 0
    · left
      have hKz : balMoveKernel piRef vHat beta alpha z = Measure.dirac z := by
        rw [hmove, ProbabilityTheory.conductanceKernel_apply_of_eq_zero hdeg]
      have hz0 (p : MaskedState n V → Prop) [DecidablePred p] (hpz : ¬ p z) :
          ∑ u ∈ univ.filter p, (balMoveKernel piRef vHat beta alpha z).real {u} = 0 :=
        sum_eq_zero fun u hu ↦ by
          have huz : u ≠ z := fun h ↦ hpz (h ▸ (mem_filter.mp hu).2)
          rw [hKz, Measure.real_def, Measure.dirac_apply' _ (measurableSet_singleton u),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr huz.symm), ENNReal.toReal_zero]
      rw [fwdMass_def, bwdMass_def, hz0 (fun u ↦ depth z < depth u) (lt_irrefl _),
        hz0 (fun u ↦ depth u < depth z) (lt_irrefl _), zero_add]
    · right; have hpos := lt_of_le_of_ne (ProbabilityTheory.vertexConductance_nonneg c z)
        (Ne.symm hdeg)
      intro u hu; exact (aoarAdj_depth_cases (hadj_of_pos z u hpos hu)).imp
        (fun h ↦ by omega) (fun h ↦ by omega)
  have hclosed : ∀ z ∈ posSupport piRef tau, ∀ u,
      0 < (balMoveKernel piRef vHat beta alpha z).real {u} → u ∈ posSupport piRef tau := by
    intro z hz u hu; have hpos := hdeg_pos z hz; have hadj := hadj_of_pos z u hpos hu
    rw [hmove, ProbabilityTheory.conductanceKernel_real_singleton_of_pos hpos u] at hu
    have hcu : c z u ≠ 0 := fun h ↦ by simp [h] at hu
    rcases (aoarAdj_def _ _ _).mp hadj with ⟨_, _, ⟨j, hj, a, rfl⟩ | ⟨i, hi, a, hzu⟩⟩
    · by_contra hnot; exact hcu (hclosure.2.2 z hz j hj a hnot).1
    · rw [show u = remaskSite z i by rw [hzu, remaskSite_revealSite_of_notMem hi a]]
      exact remaskSite_mem_posSupport hpi htau hz i
  exact ⟨hclosure.1, hclosed, hstep_all,
    fun z hz _ u hu ↦ aoarAdj_depth_cases (hadj_of_pos z u (hdeg_pos z hz) hu),
    isMarkovKernel_flowCancelledKernel _ hstep_all chi⟩

/-- Interior directional mass bounds for canonical balanced AOAR-VGB under `κ`-multiplicative
verifier accuracy (`cor:kappa_for_linear_momentum`). -/
theorem balMoveKernel_kappa_ratio_bounds {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    {vHat : MaskedState n V → ℝ} {kappa : ℝ} (hacc : isKappaAccurate piRef tau vHat kappa)
    {beta alpha : ℕ → ℝ} (hbeta_int : ∀ k, 1 ≤ k → k ≤ n - 1 → beta k = (k : ℝ))
    (halpha_int : ∀ k, 1 ≤ k → k ≤ n - 1 → alpha k = ((n - k : ℕ) : ℝ))
    {z : MaskedState n V} (hz : z ∈ posSupport piRef tau) (hk1 : 1 ≤ depth z)
    (hkn : depth z ≤ n - 1) :
    0 < idealValue piRef tau z ∧ 0 < balBwdMass piRef vHat alpha z ∧
      0 < balFwdMass piRef vHat beta z ∧
      (kappa⁻¹ * balFwdMass piRef (idealValue piRef tau) beta z ≤ balFwdMass piRef vHat beta z ∧
        balFwdMass piRef vHat beta z ≤ kappa * balFwdMass piRef (idealValue piRef tau) beta z) ∧
      (kappa⁻¹ * balBwdMass piRef (idealValue piRef tau) alpha z ≤ balBwdMass piRef vHat alpha z ∧
        balBwdMass piRef vHat alpha z ≤ kappa * balBwdMass piRef (idealValue piRef tau) alpha z) ∧
      fwdMass (balMoveKernel piRef vHat beta alpha) z =
        balFwdMass piRef vHat beta z / balTotalWeight piRef vHat beta alpha z ∧
      bwdMass (balMoveKernel piRef vHat beta alpha) z =
        balBwdMass piRef vHat alpha z / balTotalWeight piRef vHat beta alpha z ∧
      0 < bwdMass (balMoveKernel piRef vHat beta alpha) z ∧
      (kappa ^ 2)⁻¹ ≤ fwdMass (balMoveKernel piRef vHat beta alpha) z /
        bwdMass (balMoveKernel piRef vHat beta alpha) z ∧
      fwdMass (balMoveKernel piRef vHat beta alpha) z /
        bwdMass (balMoveKernel piRef vHat beta alpha) z ≤ kappa ^ 2 ∧
      |fwdMass (balMoveKernel piRef vHat beta alpha) z -
        bwdMass (balMoveKernel piRef vHat beta alpha) z| ≤ (kappa ^ 2 - 1) / (kappa ^ 2 + 1) := by
  have hk_ge1 : 1 ≤ kappa := ((isKappaAccurate_def _ _ _ _).mp hacc).1
  have hk_pos : 0 < kappa := by linarith
  have hzr : z ∈ reachableStates piRef := (mem_posSupport_iff.mp hz).1
  have hzM : 0 < refMass piRef z := mem_reachableStates_iff.mp hzr
  have hVz : 0 < idealValue piRef tau z :=
    (idealValue_pos_iff_tiltedMass_pos hpi htau hzM).mpr (mem_posSupport_iff.mp hz).2
  have hb_eq := hbeta_int (depth z) hk1 hkn; have ha_eq := halpha_int (depth z) hk1 hkn
  have hb_pos : 0 < beta (depth z) := by rw [hb_eq]; exact Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < alpha (depth z) := by rw [ha_eq]; exact Nat.cast_pos.mpr (by omega)
  have hhv := isKappaAccurate_nonneg hpi htau hacc
  have hfwd_bd : kappa⁻¹ * balFwdMass piRef (idealValue piRef tau) beta z ≤
        balFwdMass piRef vHat beta z ∧
      balFwdMass piRef vHat beta z ≤ kappa * balFwdMass piRef (idealValue piRef tau) beta z := by
    rw [balFwdMass_def, balFwdMass_def, mul_sum, mul_sum]
    refine ⟨sum_le_sum fun c hc ↦ ?_, sum_le_sum fun c hc ↦ ?_⟩ <;>
    · have hbd := isKappaAccurate_idealValue_bounds hpi htau hacc (mem_aoarChildren_iff.mp hc).2.1
      have hco : 0 ≤ beta (depth z) * (refMass piRef c / refMass piRef z) :=
        mul_nonneg hb_pos.le (div_nonneg (refMass_nonneg hpi c) hzM.le)
      nlinarith [hbd.1, hbd.2, hco]
  have hbwd_bd : kappa⁻¹ * balBwdMass piRef (idealValue piRef tau) alpha z ≤
        balBwdMass piRef vHat alpha z ∧ balBwdMass piRef vHat alpha z ≤
        kappa * balBwdMass piRef (idealValue piRef tau) alpha z := by
    rw [balBwdMass_def, balBwdMass_def]
    simp only [hzr, ↓reduceIte, sum_const, card_aoarParents, nsmul_eq_mul]
    have hbd := isKappaAccurate_idealValue_bounds hpi htau hacc hzr
    have hco : 0 ≤ (depth z : ℝ) * alpha (depth z) := mul_nonneg (Nat.cast_nonneg _) ha_pos.le
    exact ⟨by nlinarith [hbd.1, hco], by nlinarith [hbd.2, hco]⟩
  obtain ⟨hf_star, hb_star, _, _, _⟩ :=
    balanced_directional_masses hpi htau beta alpha hzr hk1 hkn hVz hb_pos ha_pos
  have hstar_eq : balFwdMass piRef (idealValue piRef tau) beta z =
      balBwdMass piRef (idealValue piRef tau) alpha z := by
    rw [hf_star, hb_star, hb_eq, ha_eq]; ring
  have hstar_pos : 0 < balBwdMass piRef (idealValue piRef tau) alpha z := by
    rw [hb_star]; exact mul_pos (mul_pos (Nat.cast_pos.mpr (by omega)) ha_pos) hVz
  have hbwd_pos := lt_of_lt_of_le (mul_pos (inv_pos.mpr hk_pos) hstar_pos) hbwd_bd.1
  have hfwd_pos := lt_of_lt_of_le (mul_pos (inv_pos.mpr hk_pos) (hstar_eq.symm ▸ hstar_pos))
    hfwd_bd.1
  have hw_nn : ∀ u ∈ aoarNeighbors piRef z, 0 ≤ balLocalWeight piRef vHat beta alpha z u := by
    intro u _; simp only [balLocalWeight_def, hzr, ↓reduceIte]; split_ifs with hc _
    · exact mul_nonneg (mul_nonneg hb_pos.le (div_nonneg (refMass_nonneg hpi u) hzM.le))
        (hhv u (mem_aoarChildren_iff.mp hc).2.1)
    · exact mul_nonneg ha_pos.le (hhv z hzr)
    · exact le_rfl
  have hsum_c : ∑ c ∈ aoarChildren piRef z, balLocalWeight piRef vHat beta alpha z c =
      balFwdMass piRef vHat beta z := by
    rw [balFwdMass_def]; exact sum_congr rfl fun c hc ↦ by simp [balLocalWeight_def, hzr, hc]
  have hsum_p : ∑ p ∈ aoarParents z, balLocalWeight piRef vHat beta alpha z p =
      balBwdMass piRef vHat alpha z := by
    rw [balBwdMass_def, ite_eq_left_iff.mpr fun h ↦ absurd hzr h]
    exact sum_congr rfl fun p hp ↦ by
      simp [balLocalWeight_def, hzr,
        disjoint_right.mp (aoarChildren_disjoint_aoarParents piRef z) hp, hp]
  have hdir := fwdMass_bwdMass_of_aoar_moveKernel (balTotalWeight piRef vHat beta alpha)
    (fun z' ↦ balTotalWeight_def piRef vHat beta alpha z') (balMoveKernel piRef vHat beta alpha)
    (balMoveKernel_def piRef vHat beta alpha) hzr hw_nn
    (by rw [hsum_c, hsum_p]; exact add_pos hfwd_pos hbwd_pos)
  rw [hsum_c, hsum_p, ← balTotalWeight_eq_add] at hdir
  have htot_pos : 0 < balTotalWeight piRef vHat beta alpha z := by
    rw [balTotalWeight_eq_add]; exact add_pos hfwd_pos hbwd_pos
  have hb_mass_pos : 0 < bwdMass (balMoveKernel piRef vHat beta alpha) z :=
    hdir.2.symm ▸ div_pos hbwd_pos htot_pos
  have hratio_eq : fwdMass (balMoveKernel piRef vHat beta alpha) z /
      bwdMass (balMoveKernel piRef vHat beta alpha) z =
      balFwdMass piRef vHat beta z / balBwdMass piRef vHat alpha z := by
    rw [hdir.1, hdir.2, div_div_div_cancel_right₀ htot_pos.ne']
  have hratio_lb : (kappa ^ 2)⁻¹ ≤ fwdMass (balMoveKernel piRef vHat beta alpha) z /
      bwdMass (balMoveKernel piRef vHat beta alpha) z := by
    rw [hratio_eq, show (kappa ^ 2)⁻¹ =
        (kappa⁻¹ * balBwdMass piRef (idealValue piRef tau) alpha z) /
          (kappa * balBwdMass piRef (idealValue piRef tau) alpha z) by
      field_simp [hk_pos.ne', hstar_pos.ne']]
    exact div_le_div₀ (by positivity) (hstar_eq ▸ hfwd_bd.1) hbwd_pos hbwd_bd.2
  have hratio_ub : fwdMass (balMoveKernel piRef vHat beta alpha) z /
      bwdMass (balMoveKernel piRef vHat beta alpha) z ≤ kappa ^ 2 := by
    rw [hratio_eq, show kappa ^ 2 = (kappa * balBwdMass piRef (idealValue piRef tau) alpha z) /
      (kappa⁻¹ * balBwdMass piRef (idealValue piRef tau) alpha z) by
        field_simp [hk_pos.ne', hstar_pos.ne']]
    exact div_le_div₀ (mul_nonneg hk_pos.le hstar_pos.le) (hstar_eq ▸ hfwd_bd.2)
      (mul_pos (inv_pos.mpr hk_pos) hstar_pos) hbwd_bd.1
  have hsum1 : fwdMass (balMoveKernel piRef vHat beta alpha) z +
      bwdMass (balMoveKernel piRef vHat beta alpha) z = 1 := by
    rw [hdir.1, hdir.2, ← add_div, ← balTotalWeight_eq_add, div_self htot_pos.ne']
  exact ⟨hVz, hbwd_pos, hfwd_pos, hfwd_bd, hbwd_bd, hdir.1, hdir.2, hb_mass_pos, hratio_lb,
    hratio_ub, abs_fwdMass_sub_bwdMass_le_of_ratio (by nlinarith) hsum1 hb_mass_pos hratio_lb
      hratio_ub⟩

/-- **Corollary (`cor:kappa_for_linear_momentum`)**: under `κ`-multiplicative verifier accuracy
with `(κ^2 - 1) / (κ^2 + 1) ≤ min (c / n) (1 / 2)` and `1 - χ ≤ c_χ / n`, canonical balanced
AOAR-VGB hits a leaf in `Θ_c(n^2)` steps, its flow-cancelled momentum lift hits a leaf in
`O_{c, c_χ}(n)` steps, and the speedup ratio is `Ω_{c, c_χ}(n)`. -/
theorem kappa_for_linear_momentum {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n) {beta alpha : ℕ → ℝ}
    (hbeta0 : 0 < beta 0) (halpha_n : 0 < alpha n)
    (hbeta_int : ∀ k, 1 ≤ k → k ≤ n - 1 → beta k = (k : ℝ))
    (halpha_int : ∀ k, 1 ≤ k → k ≤ n - 1 → alpha k = ((n - k : ℕ) : ℝ))
    {chi c c_chi : ℝ} (hc : 0 < c) (hc_chi : 0 ≤ c_chi)
    (hkap_c : (kappa ^ 2 - 1) / (kappa ^ 2 + 1) ≤ c / (n : ℝ))
    (hkap_half : (kappa ^ 2 - 1) / (kappa ^ 2 + 1) ≤ 1 / 2)
    (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1) (hchi_c : 1 - chi ≤ c_chi / (n : ℝ)) :
    let K := balMoveKernel piRef vHat beta alpha
    IsMarkovKernel K ∧ IsMarkovKernel (flowCancelledKernel K chi) ∧
      ∀ [IsMarkovKernel K] [IsMarkovKernel (flowCancelledKernel K chi)],
        ((1 / 2 : ℝ) * Real.exp (-4 * c) * (n : ℝ) ^ 2 ≤ (meanLeafHittingTime K
            (rootState n V)).toReal ∧ (meanLeafHittingTime K (rootState n V)).toReal ≤
            4 * Real.exp (4 * c) * (n : ℝ) ^ 2 ∧ meanLeafHittingTime K (rootState n V) ≠ ⊤) ∧
        ((liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ≤
            9 * Real.exp (2 * (c_chi + 2 * c)) * (n : ℝ) ∧
          liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≠ ⊤) ∧
        1 ≤ (liftedMeanLeafHittingTime (flowCancelledKernel K chi)
          (rootState n V, .down)).toReal ∧
        (Real.exp (-4 * c) / (18 * Real.exp (2 * (c_chi + 2 * c)))) * (n : ℝ) ≤
          (meanLeafHittingTime K (rootState n V)).toReal / (liftedMeanLeafHittingTime
            (flowCancelledKernel K chi) (rootState n V, .down)).toReal := by
  intro K; have hacc' := (isKappaAccurate_def _ _ _ _).mp hacc
  have hbeta : ∀ k, k < n → 0 < beta k := fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | h0
    · exact hbeta0
    · rw [hbeta_int k (Nat.pos_of_ne_zero h0) (by omega)]; exact Nat.cast_pos.mpr (by omega)
  have halpha : ∀ k, 1 ≤ k → k ≤ n → 0 < alpha k := fun k hk1 hkn ↦ by
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · exact halpha_n
    · rw [halpha_int k hk1 (by omega)]; exact Nat.cast_pos.mpr (by omega)
  have hMK := isMarkovKernel_balMoveKernel hpi (isKappaAccurate_nonneg hpi htau hacc) hacc'.2.2
    hn hZ hbeta halpha
  have hFC : IsMarkovKernel (flowCancelledKernel K chi) := by
    have : IsMarkovKernel K := hMK
    exact (balMoveKernel_posSupport_closed_and_unit hpi htau hZ hacc hn hbeta halpha chi).2.2.2.2
  refine ⟨hMK, hFC, fun [IsMarkovKernel K] [IsMarkovKernel (flowCancelledKernel K chi)] ↦ ?_⟩
  obtain ⟨hroot, hclosed, _, hunit, _⟩ :=
    balMoveKernel_posSupport_closed_and_unit hpi htau hZ hacc hn hbeta halpha chi
  have hratio : ∀ z ∈ (posSupport piRef tau : Set (MaskedState n V)),
      1 ≤ depth z → depth z ≤ n - 1 → 0 < bwdMass K z ∧
        (kappa ^ 2)⁻¹ ≤ fwdMass K z / bwdMass K z ∧ fwdMass K z / bwdMass K z ≤ kappa ^ 2 :=
    fun z hz hk1 hkn ↦ by
      have hbd := balMoveKernel_kappa_ratio_bounds hpi htau hacc hbeta_int halpha_int hz hk1 hkn
      exact ⟨hbd.2.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.2.1, hbd.2.2.2.2.2.2.2.2.2.1⟩
  exact (ratio_form_robust_speedup hn (posSupport piRef tau : Set (MaskedState n V)) K hroot
    hclosed hunit hc hc_chi (by nlinarith [hacc'.1]) hkap_c hkap_half hchi0 hchi1 hchi_c
    hratio).2

/-- Additive `κ ≤ 1 + c₀ / n` (`n ≥ 2 c₀`) form of `cor:kappa_for_linear_momentum`. -/
theorem kappa_for_linear_momentum_of_add {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace (MaskedState n V)] [MeasurableSingletonClass (MaskedState n V)]
    {piRef tau : LeafSeq n V → ℝ} (hpi : ∀ y, 0 ≤ piRef y) (htau : ∀ y, 0 ≤ tau y)
    (hZ : 0 < normConst piRef tau) {vHat : MaskedState n V → ℝ} {kappa : ℝ}
    (hacc : isKappaAccurate piRef tau vHat kappa) (hn : 0 < n) {beta alpha : ℕ → ℝ}
    (hbeta0 : 0 < beta 0) (halpha_n : 0 < alpha n)
    (hbeta_int : ∀ k, 1 ≤ k → k ≤ n - 1 → beta k = (k : ℝ))
    (halpha_int : ∀ k, 1 ≤ k → k ≤ n - 1 → alpha k = ((n - k : ℕ) : ℝ))
    {chi c₀ c_chi : ℝ} (hc₀ : 0 < c₀) (hc_chi : 0 ≤ c_chi) (hn2c : 2 * c₀ ≤ (n : ℝ))
    (hkap_add : kappa ≤ 1 + c₀ / (n : ℝ)) (hchi0 : 0 ≤ chi) (hchi1 : chi ≤ 1)
    (hchi_c : 1 - chi ≤ c_chi / (n : ℝ)) :
    let K := balMoveKernel piRef vHat beta alpha
    IsMarkovKernel K ∧ IsMarkovKernel (flowCancelledKernel K chi) ∧
      ∀ [IsMarkovKernel K] [IsMarkovKernel (flowCancelledKernel K chi)],
        ((1 / 2 : ℝ) * Real.exp (-4 * c₀) * (n : ℝ) ^ 2 ≤ (meanLeafHittingTime K
            (rootState n V)).toReal ∧ (meanLeafHittingTime K (rootState n V)).toReal ≤
            4 * Real.exp (4 * c₀) * (n : ℝ) ^ 2 ∧ meanLeafHittingTime K (rootState n V) ≠ ⊤) ∧
        ((liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down)).toReal ≤
            9 * Real.exp (2 * (c_chi + 2 * c₀)) * (n : ℝ) ∧
          liftedMeanLeafHittingTime (flowCancelledKernel K chi) (rootState n V, .down) ≠ ⊤) ∧
        1 ≤ (liftedMeanLeafHittingTime (flowCancelledKernel K chi)
          (rootState n V, .down)).toReal ∧
        (Real.exp (-4 * c₀) / (18 * Real.exp (2 * (c_chi + 2 * c₀)))) * (n : ℝ) ≤
          (meanLeafHittingTime K (rootState n V)).toReal / (liftedMeanLeafHittingTime
            (flowCancelledKernel K chi) (rootState n V, .down)).toReal := by
  have hk_ge1 : 1 ≤ kappa := ((isKappaAccurate_def _ _ _ _).mp hacc).1
  have hkap_c : (kappa ^ 2 - 1) / (kappa ^ 2 + 1) ≤ c₀ / (n : ℝ) :=
    ((div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (kappa - 1)])).trans (by linarith)
  exact kappa_for_linear_momentum hpi htau hZ hacc hn hbeta0 halpha_n hbeta_int halpha_int hc₀
    hc_chi hkap_c (hkap_c.trans ((div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr (by linarith)))
    hchi0 hchi1 hchi_c

end KappaLinearMomentum

end Papers.arxiv_2606_28301
