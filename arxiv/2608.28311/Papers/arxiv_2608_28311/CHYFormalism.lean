module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng-Hong Lai, Jen-Chi Lee, Yi Yang,
   "Scattering Equations as the lowest order K-identities in the calculation of Stringy Scaling
   of Hard String Scattering Amplitudes", arXiv:2608.28311 (v2),
   https://arxiv.org/abs/2608.28311v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28311/README.md.
-/

public import Papers.arxiv_2608_28311.Defs
public import Papers.arxiv_2608_28311.OffShellKIdentities
public import Papers.arxiv_2608_28311.StringScaling
public import Papers.arxiv_2608_28311.ComplexGKI
public import Papers.arxiv_2608_28311.MobiusSymmetry
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.Contour.Residue.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CHY Formalism, Worldsheet Null-Cone Bridge, Gauge Fixing, and Joint Witnesses

Formalizes Section 6 (`DK_identity_fixed__1_.tex`, lines 630–731) and its Section 2/4/5 bridges
for `arXiv:2608.28311v2` under standard Lean axioms, using `OnePoint` projective-line Möbius
actions (`GL (Fin 2) 𝕜` and `PSL(2, 𝕜)`).

## Main declarations

- Worldsheet contour & residue: `Papers.arxiv_2608_28311.circleIntegral_kFun`,
  `Papers.arxiv_2608_28311.cauchyNormalized_kFun_eq`,
  `Papers.arxiv_2608_28311.residue_kFun_eq`,
  `Papers.arxiv_2608_28311.circleIntegral_kFun_erratum_counterexample`.
- Null-cone equivalence: `Papers.arxiv_2608_28311.kFun_sq_eq_double_sum`,
  `Papers.arxiv_2608_28311.residue_kFun_sq_eq`,
  `Papers.arxiv_2608_28311.kFun_sq_eq_zero_iff_forall_scatteringEq_zero`,
  `Papers.arxiv_2608_28311.kFun_sq_eq_zero_implies_forall_gki`.
- Gauge fixing & CHY–HSSA bridge: `Papers.arxiv_2608_28311.exists_sl2_real_gauge_fix_zero_one`,
  `Papers.arxiv_2608_28311.exists_sl2_complex_gauge_fix_zero_one`,
  `Papers.arxiv_2608_28311.reducedScatteringEq_gl2_smul_last_eq`,
  `Papers.arxiv_2608_28311.forall_scatteringEq_eq_zero_iff_gaugeFixed_interior`,
  `Papers.arxiv_2608_28311.saddlePotentialGF_crit_iff_reducedScatteringEq_zero`,
  `Papers.arxiv_2608_28311.saddlePotentialGF_interior_crit_iff_forall_reducedScatteringEq_zero`,
  `Papers.arxiv_2608_28311.chy_hssa_equivalence`.
- Joint non-vacuity witnesses: `Papers.arxiv_2608_28311.fourPoint_real_joint_witness`,
  `Papers.arxiv_2608_28311.fourPoint_complex_chy_witness`,
  `Papers.arxiv_2608_28311.fourPoint_complex_chy_gauge_witness`,
  `Papers.arxiv_2608_28311.hssa_r1_n4_joint_witness`,
  `Papers.arxiv_2608_28311.sixPoint_r3_joint_witness`,
  `Papers.arxiv_2608_28311.hssa_r3_n6_joint_witness`,
  `Papers.arxiv_2608_28311.fivePoint_complex_joint_witness`,
  `Papers.arxiv_2608_28311.fourPoint_bezout_and_hsl_witness`.

## Source correspondence

Section 6 (`DK_identity_fixed__1_.tex`, Eqs. (6.2), `\ref{p}`, `\ref{p2}`, `\ref{sadd2}`, lines
654–661, and Eq. (6.2) at `DK_identity_fixed__1_.tex:672–680`) and Section 2 Eq. (2.3)
(`arXiv:2608.28311`) for `arXiv:2608.28311v2`.

## Formalization notes

- **Eq. (6.2) contour normalization (`DK_identity_fixed__1_.tex:672–680`,
  `arXiv:2608.28311v2`)**: Eq. (6.2) writes `k_a^μ = ∮_{|σ - σ_a| = ε} dσ P^μ(σ)` without
  the Cauchy factor `(2πi)⁻¹` (`circleIntegral_kFun_erratum_counterexample`);
  `cauchyNormalized_kFun_eq` records the normalized identity
  `((2πi)⁻¹ • ∮ w in C(σ a, ε), kFun k σ w) = k a`.
-/

public section

namespace Papers.arxiv_2608_28311

open scoped Topology OnePoint LinearAlgebra.Projectivization MatrixGroups

section WorldsheetContour

/-- Worldsheet Cauchy contour integral of `K(w)` around an isolated puncture `σ a` yields
`(2πi) • k a` (`DK_identity_fixed__1_.tex:672–684`, Eq. (6.2) with `(2πi)` normalization). -/
theorem circleIntegral_kFun {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {n : ℕ} (k : Fin n → V) {σ : Fin n → ℂ} (a : Fin n) {ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ b ≠ a, ε < ‖σ b - σ a‖) :
    (∮ w in C(σ a, ε), kFun k σ w) = (2 * Real.pi * Complex.I) • k a := by
  have hnot : ∀ b : Fin n, σ b ∉ Metric.sphere (σ a) |ε| := fun b hb ↦ by
    rw [abs_of_pos hε, Metric.mem_sphere, dist_eq_norm] at hb
    by_cases hba : b = a
    · subst hba; rw [sub_self, norm_zero] at hb; linarith
    · exact absurd hb (ne_of_gt (hsep b hba))
  have hint : ∀ b ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun w ↦ (w - σ b)⁻¹ • k b) (σ a) ε := fun b _ ↦
    (circleIntegrable_sub_inv_iff.mpr (Or.inr (hnot b))).smul_continuousOn continuousOn_const
  simp_rw [kFun_def]
  rw [circleIntegral.integral_fun_sum hint, Finset.sum_eq_single a]
  · rw [circleIntegral.integral_smul_const, circleIntegral.integral_sub_center_inv (σ a) hε.ne']
  · intro b _ hba
    have hball : ∀ w ∈ Metric.closedBall (σ a) ε, w - σ b ≠ 0 := fun w hw h0 ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_eq_zero.mp h0] at hw
      exact absurd hw (not_le_of_gt (hsep b hba))
    have hcont : ContinuousOn (fun z ↦ (z - σ b)⁻¹) (Metric.closedBall (σ a) ε) :=
      (continuousOn_id.sub continuousOn_const).inv₀ hball
    rw [circleIntegral.integral_smul_const,
      Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hε.le Set.countable_empty
        hcont (fun w hw ↦ (differentiableAt_id.sub (differentiableAt_const _)).inv
          (hball w (Metric.ball_subset_closedBall hw.1))), zero_smul]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Cauchy-normalized contour integral recovers `k a`:
`((2πi)⁻¹ • ∮ w in C(σ a, ε), K(w)) = k a`. -/
theorem cauchyNormalized_kFun_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {n : ℕ} (k : Fin n → V) {σ : Fin n → ℂ} (a : Fin n) {ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ b ≠ a, ε < ‖σ b - σ a‖) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • (∮ w in C(σ a, ε), kFun k σ w) = k a := by
  rw [circleIntegral_kFun k a hε hsep, smul_smul, inv_mul_cancel₀ (mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero),
    one_smul]

/-- Residue of the worldsheet momentum map `K(w)` at puncture `σ a` equals `k a`. -/
theorem residue_kFun_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {n : ℕ} (k : Fin n → V) {σ : Fin n → ℂ} (hσ : Function.Injective σ)
    (a : Fin n) : TauCeti.Contour.residue (kFun k σ) (σ a) = k a := by
  let g : ℂ → V := fun w ↦ k a + (w - σ a) • kReg k σ a w
  have hg : AnalyticAt ℂ g (σ a) :=
    analyticAt_const.add ((analyticAt_id.sub analyticAt_const).smul (analyticAt_kReg k hσ a))
  have hfg : kFun k σ =ᶠ[𝓝[≠] (σ a)] fun w ↦ (w - σ a) ^ (-1 : ℤ) • g w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp only [g, zpow_neg_one, smul_add, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hw),
      one_smul]
    exact kFun_eq_pole_add_kReg k σ a w
  simpa [g] using TauCeti.Contour.residue_eq_of_eventuallyEq_zpow_smul (n := -1) le_rfl hg hfg

private lemma fourPoint_complex_bilin (i j : Fin 4) :
    minkowskiBilin ℂ (Fin 2)
        (![(1, ![-1, 0]), (1, ![1, 0]), (-1, ![0, -1]), (-1, ![0, 1])] i)
        (![(1, ![-1, 0]), (1, ![1, 0]), (-1, ![0, -1]), (-1, ![0, 1])] j) =
      ![![0, -2, 1, 1], ![-2, 0, 1, 1], ![1, 1, 0, -2], ![1, 1, -2, 0]] i j := by
  fin_cases i <;> fin_cases j <;> simp [minkowskiBilin_apply, Fin.sum_univ_two] <;> norm_num

private lemma fourPoint_complex_kinematics :
    let B := minkowskiBilin ℂ (Fin 2)
    let k : Fin 4 → ℂ × (Fin 2 → ℂ) :=
      ![(1, ![-1, 0]), (1, ![1, 0]), (-1, ![0, -1]), (-1, ![0, 1])]
    let z : Fin 4 → ℂ := ![6, 2, 3, 0]
    (∑ i : Fin 4, k i = 0) ∧ (∀ i : Fin 4, B (k i) (k i) = 0) ∧
      (∀ i j : Fin 4, i ≠ j → B (k i) (k j) ≠ 0) ∧ Function.Injective z ∧
      (∀ b : Fin 4, b ≠ 0 → (1 / 2 : ℝ) < ‖z b - z 0‖) ∧
      (∀ i : Fin 4, scatteringEq B k z i = 0) := by
  intro B k z; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_four]; ext <;> [simp [k]; (rename_i a; fin_cases a <;> simp [k])]
  · intro i; dsimp only [B, k]; rw [fourPoint_complex_bilin i i]; fin_cases i <;> norm_num
  · intro i j hij; dsimp only [B, k]; rw [fourPoint_complex_bilin i j]
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (simp only [z] at hij; norm_num at hij)
  · intro b hb; fin_cases b <;> [exact absurd rfl hb; norm_num [z]; norm_num [z]; norm_num [z]]
  · intro i; rw [scatteringEq_eq_sum_sub, Finset.sum_filter, Fin.sum_univ_four]
    dsimp only [B, k]; simp only [mandelstam_apply, fourPoint_complex_bilin]
    fin_cases i <;> simp [z] <;> norm_num

/-- Counterexample for unnormalized Eq. (6.2) (`DK_identity_fixed__1_.tex:672`,
`arXiv:2608.28311v2`): all standing kinematic and separation hypotheses hold for complexified
4-point massless momenta at `σ = ![6, 2, 3, 0]` and `ε = 1 / 2`, yet
`∮ w in C(σ 0, 1 / 2), kFun k σ w ≠ k 0` because Eq. (6.2) omits `(2πi)⁻¹`. -/
theorem circleIntegral_kFun_erratum_counterexample :
    let B := minkowskiBilin ℂ (Fin 2)
    let k : Fin 4 → ℂ × (Fin 2 → ℂ) :=
      ![(1, ![-1, 0]), (1, ![1, 0]), (-1, ![0, -1]), (-1, ![0, 1])]
    let σ : Fin 4 → ℂ := ![6, 2, 3, 0]
    (∑ i : Fin 4, k i = 0) ∧ (∀ i : Fin 4, B (k i) (k i) = 0) ∧
      (∀ i j : Fin 4, i ≠ j → B (k i) (k j) ≠ 0) ∧ Function.Injective σ ∧ (0 : ℝ) < 1 / 2 ∧
      (∀ b : Fin 4, b ≠ 0 → (1 / 2 : ℝ) < ‖σ b - σ 0‖) ∧
      (∀ i : Fin 4, scatteringEq B k σ i = 0) ∧ (∮ w in C(σ 0, 1 / 2), kFun k σ w) ≠ k 0 := by
  intro B k σ
  obtain ⟨hsum, hnull, hnondeg, hinj, hsep, hspe⟩ := fourPoint_complex_kinematics
  refine ⟨hsum, hnull, hnondeg, hinj, by norm_num, hsep, hspe, fun heq ↦ ?_⟩
  rw [circleIntegral_kFun k 0 (by norm_num) hsep] at heq
  have hfst := congrArg Prod.fst heq
  simp only [Prod.smul_fst, smul_eq_mul, k, Matrix.cons_val_zero, mul_one] at hfst
  have him := congrArg Complex.im hfst; norm_num [Real.pi_ne_zero] at him

end WorldsheetContour

section NullConeEquivalence

/-- Double-sum worldsheet expansion of `B (K(w)) (K(w))` (Eq. `\ref{p2}`). -/
theorem kFun_sq_eq_double_sum {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {n : ℕ} (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (σ : Fin n → 𝕜) (w : 𝕜) :
    B (kFun k σ w) (kFun k σ w) =
      ∑ a : Fin n, ∑ b : Fin n, B (k a) (k b) / ((w - σ a) * (w - σ b)) := by
  rw [kFun_def, LinearMap.map_sum₂]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

/-- Residue of `B (K(w)) (K(w))` at `w = σ i` equals `2 * scatteringEq B k σ i`. -/
theorem residue_kFun_sq_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm) (k : Fin n → V) {σ : Fin n → ℂ}
    (hσ : Function.Injective σ) (i : Fin n) :
    TauCeti.Contour.residue (fun w ↦ B (kFun k σ w) (kFun k σ w)) (σ i) =
      2 * scatteringEq B k σ i := by
  let g : ℂ → ℂ := fun w ↦ kIdentityLHS B k σ i +
      (w - σ i) * (2 * B (kVec k σ i) (dkVec k σ i) + B (k i) (dkVecIter 2 k σ i)) +
      (w - σ i) ^ 2 * (B (dkVec k σ i) (dkVec k σ i) + B (kVec k σ i) (dkVecIter 2 k σ i) +
        (1 / 3 : ℂ) * B (k i) (dkVecIter 3 k σ i)) + (w - σ i) ^ 3 * kFunSqRem3 B k σ i w
  have hid : AnalyticAt ℂ (fun w : ℂ ↦ w - σ i) (σ i) := analyticAt_id.sub analyticAt_const
  have hg : AnalyticAt ℂ g (σ i) := ((analyticAt_const.add (hid.mul analyticAt_const)).add
    ((hid.pow 2).mul analyticAt_const)).add ((hid.pow 3).mul (analyticAt_kFunSqRem3 B k hσ i))
  let a : Fin 2 → ℂ := ![2 * scatteringEq B k σ i, B (k i) (k i)]
  have hne_all : ∀ᶠ w in 𝓝[≠] (σ i), ∀ j : Fin n, j ≠ i → w ≠ σ j := by
    rw [Filter.eventually_all]
    exact fun j ↦ if hji : j = i then Filter.Eventually.of_forall fun _ h ↦ absurd hji h
      else Filter.Eventually.mono (nhdsWithin_le_nhds (eventually_ne_nhds (hσ.ne hji).symm))
        fun _ hw _ ↦ hw
  have hfl : ∀ᶠ w in 𝓝[≠] (σ i), B (kFun k σ w) (kFun k σ w) =
      g w + ∑ m : Fin 2, a m / (w - σ i) ^ (m.val + 1) := by
    filter_upwards [self_mem_nhdsWithin, hne_all] with w hwi hw
    rw [kFun_sq_laurent_five_term hB k hσ i hwi hw, Fin.sum_univ_two]
    simp only [g, a, kIdentityLHS_def, Fin.val_zero, zero_add, pow_one, Fin.val_one,
      Nat.reduceAdd, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  simpa [a] using TauCeti.Contour.residue_of_laurent_expansion hg hfl

private lemma kFun_sq_eventually_zero_of_forall {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} (B : LinearMap.BilinForm ℂ V) (k : Fin n → V) {σ : Fin n → ℂ}
    (hσ : Function.Injective σ)
    (hzero : ∀ w : ℂ, (∀ j, w ≠ σ j) → B (kFun k σ w) (kFun k σ w) = 0) (i : Fin n) :
    ∀ᶠ w in 𝓝[≠] (σ i), B (kFun k σ w) (kFun k σ w) = 0 := by
  have hne_all : ∀ᶠ w in 𝓝[≠] (σ i), ∀ j : Fin n, w ≠ σ j := by
    rw [Filter.eventually_all]
    exact fun j ↦ if hji : j = i then hji ▸ self_mem_nhdsWithin
      else nhdsWithin_le_nhds (eventually_ne_nhds (hσ.ne hji).symm)
  filter_upwards [hne_all] with w hw; exact hzero w hw

/-- Worldsheet null-cone equivalence (Eqs. `\ref{p2}` ↔ `\ref{sadd2}`): for massless symmetric
kinematics, `B (K(w)) (K(w)) = 0` off the punctures iff all scattering equations vanish. -/
theorem kFun_sq_eq_zero_iff_forall_scatteringEq_zero {V : Type*} [AddCommGroup V]
    [Module ℂ V] {n : ℕ} {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm) {k : Fin n → V}
    (hk_null : ∀ i, B (k i) (k i) = 0) {σ : Fin n → ℂ} (hσ : Function.Injective σ) :
    (∀ w : ℂ, (∀ i, w ≠ σ i) → B (kFun k σ w) (kFun k σ w) = 0) ↔
      ∀ i, scatteringEq B k σ i = 0 := by
  refine ⟨fun hzero i ↦ ?_,
    fun hspe w hw ↦ kFun_sq_eq_zero_of_null_of_onShell hB hk_null hσ hspe hw⟩
  have hres := TauCeti.Contour.residue_congr_nhdsNE
    (kFun_sq_eventually_zero_of_forall B k hσ hzero i)
  rw [residue_kFun_sq_eq hB k hσ i,
    TauCeti.Contour.residue_eq_zero_of_analyticAt analyticAt_const, mul_eq_zero] at hres
  exact hres.resolve_left two_ne_zero

/-- Vanishing of `B (K(w)) (K(w))` away from the punctures implies nullness `k_i^2 = 0`, the
scattering equation `ℰ_i = 0`, and the full infinite tower of generalized K-identities. -/
theorem kFun_sq_eq_zero_implies_forall_gki {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm) (k : Fin n → V)
    {σ : Fin n → ℂ} (hσ : Function.Injective σ)
    (hzero : ∀ w : ℂ, (∀ j, w ≠ σ j) → B (kFun k σ w) (kFun k σ w) = 0) (i : Fin n) :
    B (k i) (k i) = 0 ∧ scatteringEq B k σ i = 0 ∧ ∀ m : ℕ, gkiLHS B k σ i m = 0 :=
  pole_coeffs_and_gki_eq_zero_of_kFun_sq_eventually_zero hB k hσ i
    (kFun_sq_eventually_zero_of_forall B k hσ hzero i)

end NullConeEquivalence

section GaugeFixingAndBridge

private lemma exists_sl2_gauge_fix_of_sq {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜] {z₁ z₂ z₃ s : 𝕜}
    (h12 : z₁ ≠ z₂) (h23 : z₂ ≠ z₃) (hs0 : s ≠ 0)
    (hs : s ^ 2 = (z₂ - z₃) * (z₂ - z₁) * (z₁ - z₃)) :
    ∃ g : SL(2, 𝕜),
      (g : PSL(2, 𝕜)) • (z₁ : OnePoint 𝕜) = ((0 : 𝕜) : OnePoint 𝕜) ∧
        (g : PSL(2, 𝕜)) • (z₂ : OnePoint 𝕜) = ((1 : 𝕜) : OnePoint 𝕜) ∧
        (g : PSL(2, 𝕜)) • (z₃ : OnePoint 𝕜) = ∞ := by
  have h13 : z₁ - z₃ ≠ 0 := fun h ↦ hs0 (eq_zero_of_pow_eq_zero (by rw [hs, h, mul_zero]))
  let A : Matrix (Fin 2) (Fin 2) 𝕜 :=
    ![![(z₂ - z₃) / s, -z₁ * (z₂ - z₃) / s], ![(z₂ - z₁) / s, -z₃ * (z₂ - z₁) / s]]
  have hdet : A.det = 1 := by
    rw [Matrix.det_fin_two]; simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (z₂ - z₃) / s * (-z₃ * (z₂ - z₁) / s) - -z₁ * (z₂ - z₃) / s * ((z₂ - z₁) / s) =
        ((z₂ - z₃) * (z₂ - z₁) * (z₁ - z₃)) / s ^ 2 by ring, ← hs, div_self (pow_ne_zero 2 hs0)]
  let g : SL(2, 𝕜) := ⟨A, hdet⟩
  have hgGL : ((g : GL (Fin 2) 𝕜) : Matrix (Fin 2) (Fin 2) 𝕜) = A :=
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix g
  have hd1 : (g : GL (Fin 2) 𝕜) 1 0 * z₁ + (g : GL (Fin 2) 𝕜) 1 1 ≠ 0 := by
    simp only [hgGL, A, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (z₂ - z₁) / s * z₁ + -z₃ * (z₂ - z₁) / s = (z₂ - z₁) * (z₁ - z₃) / s by ring]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12.symm) h13) hs0
  have hd2 : (g : GL (Fin 2) 𝕜) 1 0 * z₂ + (g : GL (Fin 2) 𝕜) 1 1 ≠ 0 := by
    simp only [hgGL, A, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (z₂ - z₁) / s * z₂ + -z₃ * (z₂ - z₁) / s = (z₂ - z₃) * (z₂ - z₁) / s by ring]
    exact div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h23) (sub_ne_zero.mpr h12.symm)) hs0
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hd1]
    congr 1; simp only [hgGL, A, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (z₂ - z₃) / s * z₁ + -z₁ * (z₂ - z₃) / s = 0 by ring, zero_div]
  · rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h hd2]
    congr 1; simp only [hgGL, A, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (z₂ - z₃) / s * z₂ + -z₁ * (z₂ - z₃) / s = ((z₂ - z₃) * (z₂ - z₁)) / s by ring,
      show (z₂ - z₁) / s * z₂ + -z₃ * (z₂ - z₁) / s = ((z₂ - z₃) * (z₂ - z₁)) / s by ring]
    exact div_self
      (div_ne_zero (mul_ne_zero (sub_ne_zero.mpr h23) (sub_ne_zero.mpr h12.symm)) hs0)
  · rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_infty_iff]
    simp only [hgGL, A, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- `SL(2, ℝ)` gauge fixing sending strictly ordered `(x₁, x₂, x₃)` to `(0, 1, ∞)` in
`OnePoint ℝ` via `PSL(2, ℝ)`. -/
theorem exists_sl2_real_gauge_fix_zero_one {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃) :
    ∃ g : SL(2, ℝ),
      (g : PSL(2, ℝ)) • (x₁ : OnePoint ℝ) = ((0 : ℝ) : OnePoint ℝ) ∧
        (g : PSL(2, ℝ)) • (x₂ : OnePoint ℝ) = ((1 : ℝ) : OnePoint ℝ) ∧
        (g : PSL(2, ℝ)) • (x₃ : OnePoint ℝ) = ∞ := by
  have hΔ : 0 < (x₂ - x₃) * (x₂ - x₁) * (x₁ - x₃) :=
    mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (sub_neg.mpr h23) (sub_pos.mpr h12))
      (sub_neg.mpr (lt_trans h12 h23))
  exact exists_sl2_gauge_fix_of_sq h12.ne h23.ne (Real.sqrt_pos.mpr hΔ).ne' (Real.sq_sqrt hΔ.le)

/-- `SL(2, ℂ)` gauge fixing sending arbitrary distinct `(z₁, z₂, z₃)` in `OnePoint ℂ` to
`(0, 1, ∞)` via `PSL(2, ℂ)`. -/
theorem exists_sl2_complex_gauge_fix_zero_one {z₁ z₂ z₃ : OnePoint ℂ} (h12 : z₁ ≠ z₂)
    (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) :
    ∃ g : SL(2, ℂ),
      (g : PSL(2, ℂ)) • z₁ = ((0 : ℂ) : OnePoint ℂ) ∧
        (g : PSL(2, ℂ)) • z₂ = ((1 : ℂ) : OnePoint ℂ) ∧
        (g : PSL(2, ℂ)) • z₃ = ∞ := by
  obtain ⟨h, hhdet, hh0, hhinf⟩ := OnePoint.exists_smul_zero_infty_eq h13
  let hSL : SL(2, ℂ) := ⟨(h : Matrix (Fin 2) (Fin 2) ℂ), hhdet⟩
  have hhGL : (hSL : GL (Fin 2) ℂ) = h := Units.ext
    (Matrix.SpecialLinearGroup.coe_GL_coe_matrix hSL)
  have hz1 : h⁻¹ • z₁ = ((0 : ℂ) : OnePoint ℂ) := inv_smul_eq_iff.mpr hh0.symm
  have hz3 : h⁻¹ • z₃ = ∞ := inv_smul_eq_iff.mpr hhinf.symm
  have hw0_pt : h⁻¹ • z₂ ≠ ((0 : ℂ) : OnePoint ℂ) := fun heq ↦
    h12 (MulAction.injective h⁻¹ (hz1.trans heq.symm))
  have hw_inf : h⁻¹ • z₂ ≠ ∞ := fun heq ↦ h23 (MulAction.injective h⁻¹ (heq.trans hz3.symm))
  let w : ℂ := affineCoord (h⁻¹ • z₂) hw_inf
  have hw_eq : (w : OnePoint ℂ) = h⁻¹ • z₂ := coe_affineCoord (h⁻¹ • z₂) hw_inf
  have hw0 : w ≠ 0 := fun h0 ↦ hw0_pt (by rw [← hw_eq, h0])
  let s : ℂ := Complex.exp (Complex.log w / 2)
  have hs0 : s ≠ 0 := Complex.exp_ne_zero _
  have hs2 : s ^ 2 = w := by
    dsimp only [s]; rw [← Complex.exp_nat_mul]
    rw [show ((2 : ℕ) : ℂ) * (Complex.log w / 2) = Complex.log w by ring, Complex.exp_log hw0]
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![s⁻¹, 0; 0, s]
  have hdetD : D.det = 1 := by rw [Matrix.det_fin_two]; simp [D, inv_mul_cancel₀ hs0]
  let d : SL(2, ℂ) := ⟨D, hdetD⟩
  have hdGL : ((d : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = D :=
    Matrix.SpecialLinearGroup.coe_GL_coe_matrix d
  refine ⟨d * hSL⁻¹, ?_, ?_, ?_⟩
  · rw [OnePoint.pslMk_smul, map_mul, map_inv, hhGL, mul_smul, hz1, OnePoint.smul_some_eq_ite]
    simp [hdGL, D, hs0]
  · rw [OnePoint.pslMk_smul, map_mul, map_inv, hhGL, mul_smul, ← hw_eq, OnePoint.smul_some_eq_ite]
    have hden : (d : GL (Fin 2) ℂ) 1 0 * w + (d : GL (Fin 2) ℂ) 1 1 ≠ 0 := by simp [hdGL, D, hs0]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hden]
    congr 1; simp only [hdGL, D, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, zero_add]
    rw [← hs2]; field_simp; ring
  · rw [OnePoint.pslMk_smul, map_mul, map_inv, hhGL, mul_smul, hz3,
      OnePoint.smul_infty_eq_self_iff]
    simp [hdGL, D]

/-- Covariance of `reducedScatteringEq` when `g : GL (Fin 2) 𝕜` sends the last puncture `z_m` to
infinity in `OnePoint 𝕜`. -/
theorem reducedScatteringEq_gl2_smul_last_eq {𝕜 V : Type*} [Field 𝕜] [DecidableEq 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {m : ℕ} {B : LinearMap.BilinForm 𝕜 V} {k : Fin (m + 1) → V}
    (hk_sum : ∑ i : Fin (m + 1), k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    {z : Fin (m + 1) → 𝕜} (hz : Function.Injective z) (g : GL (Fin 2) 𝕜)
    (hg_last : g • (z (Fin.last m) : OnePoint 𝕜) = ∞) {z' : Fin m → 𝕜}
    (hz' : ∀ b : Fin m, (z' b : OnePoint 𝕜) = g • (z b.castSucc : OnePoint 𝕜)) (a : Fin m) :
    reducedScatteringEq B k z' a =
      ((g 1 0 * z a.castSucc + g 1 1) ^ 2 / (g : Matrix (Fin 2) (Fin 2) 𝕜).det) *
        scatteringEq B k z a.castSucc := by
  let d : Fin (m + 1) → 𝕜 := fun i ↦ g 1 0 * z i + g 1 1
  let Δ : 𝕜 := (g : Matrix (Fin 2) (Fin 2) 𝕜).det
  have hΔ : Δ ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero g
  have hg_last' : g 1 0 * z (Fin.last m) + g 1 1 = 0 := OnePoint.smul_some_eq_infty_iff.mp hg_last
  have hden : ∀ b : Fin m, d b.castSucc ≠ 0 := fun b ↦ (eq_div_of_coe_eq_gl2_smul (hz' b)).1
  have hrow_last :
      (∑ b : Fin m with b ≠ a, B (k a.castSucc) (k b.castSucc)) =
        -B (k a.castSucc) (k (Fin.last m)) := by
    have htot : (∑ i : Fin (m + 1), B (k a.castSucc) (k i)) = 0 := by
      rw [← map_sum, hk_sum, map_zero]
    rw [Fin.sum_univ_castSucc] at htot
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun b : Fin m ↦ B (k a.castSucc) (k b.castSucc)) (Finset.mem_univ a)
    rw [← Finset.filter_ne', hk_null a.castSucc, zero_add] at hsplit
    rw [← hsplit] at htot; exact eq_neg_of_add_eq_zero_left htot
  have hse_split :
      scatteringEq B k z a.castSucc =
        (∑ b : Fin m with b ≠ a, B (k a.castSucc) (k b.castSucc) /
            (z a.castSucc - z b.castSucc)) +
          B (k a.castSucc) (k (Fin.last m)) / (z a.castSucc - z (Fin.last m)) := by
    rw [scatteringEq_eq_sum_sub, Finset.sum_filter, Fin.sum_univ_castSucc]
    simp only [mandelstam_apply, Fin.castSucc_inj, ne_eq, (Fin.castSucc_lt_last a).ne',
      not_false_eq_true, ↓reduceIte, ← Finset.sum_filter]
  have hda_last : d a.castSucc = g 1 0 * (z a.castSucc - z (Fin.last m)) := by
    dsimp only [d]; rw [← sub_zero (g 1 0 * z a.castSucc + g 1 1), ← hg_last']; ring
  have hred :
      reducedScatteringEq B k z' a =
        (d a.castSucc ^ 2 / Δ) * (∑ b : Fin m with b ≠ a,
            B (k a.castSucc) (k b.castSucc) / (z a.castSucc - z b.castSucc)) -
          (d a.castSucc * g 1 0 / Δ) *
            ∑ b : Fin m with b ≠ a, B (k a.castSucc) (k b.castSucc) := by
    rw [reducedScatteringEq_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hzab : z a.castSucc - z b.castSucc ≠ 0 :=
      sub_ne_zero.mpr (hz.ne (Fin.castSucc_inj.ne.mpr (Finset.mem_filter.mp hb).2.symm))
    have hda := hden a; have hdb := hden b
    rw [coe_gl2_smul_sub g (hz' a) (hz' b)]
    have hdab : d b.castSucc = d a.castSucc - g 1 0 * (z a.castSucc - z b.castSucc) := by
      dsimp only [d]; ring
    dsimp only [d, Δ] at hda hdb hdab ⊢; rw [hdab]; field_simp
  have hda := hden a
  have hza_last : z a.castSucc - z (Fin.last m) ≠ 0 :=
    sub_ne_zero.mpr (hz.ne (Fin.castSucc_lt_last a).ne)
  have hlast_term :
      -(d a.castSucc * g 1 0 / Δ) * -B (k a.castSucc) (k (Fin.last m)) =
        (d a.castSucc ^ 2 / Δ) *
          (B (k a.castSucc) (k (Fin.last m)) / (z a.castSucc - z (Fin.last m))) := by
    rw [hda_last] at hda ⊢; field_simp
  rw [hred, hrow_last, hse_split, mul_add, sub_eq_add_neg, neg_mul_eq_neg_mul]
  congr 1

/-- Under `GL (Fin 2) 𝕜` gauge fixing sending `z_m → ∞` in `OnePoint 𝕜`, all `n = m + 1`
scattering equations vanish iff the `m - 2 = n - 3` interior reduced scattering equations vanish
(`Sec. 6`, lines 656–658). -/
theorem forall_scatteringEq_eq_zero_iff_gaugeFixed_interior {𝕜 V : Type*} [Field 𝕜] [DecidableEq 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {m : ℕ} (hm : 2 ≤ m) {B : LinearMap.BilinForm 𝕜 V}
    (hB : B.IsSymm) (h2 : (2 : 𝕜) ≠ 0) {k : Fin (m + 1) → V}
    (hk_sum : ∑ i : Fin (m + 1), k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    {z : Fin (m + 1) → 𝕜} (hz : Function.Injective z) (g : GL (Fin 2) 𝕜)
    (hg_last : g • (z (Fin.last m) : OnePoint 𝕜) = ∞) {z' : Fin m → 𝕜}
    (hz' : ∀ b : Fin m, (z' b : OnePoint 𝕜) = g • (z b.castSucc : OnePoint 𝕜)) :
    (∀ i : Fin (m + 1), scatteringEq B k z i = 0) ↔
      ∀ a : Fin m, a.val ≠ 0 → a.val ≠ m - 1 → reducedScatteringEq B k z' a = 0 := by
  have hz'_inj : Function.Injective z' :=
    gl2_smul_inj_of_coe_eq g (hz.comp (Fin.castSucc_injective m)) hz'
  rw [← forall_reducedScatteringEq_eq_zero_iff_interior hm hB h2 hk_sum hk_null hz'_inj]
  have hcast :
      (∀ a : Fin m, reducedScatteringEq B k z' a = 0) ↔
        ∀ a : Fin m, scatteringEq B k z a.castSucc = 0 := by
    refine forall_congr' fun a ↦ ?_
    rw [reducedScatteringEq_gl2_smul_last_eq hk_sum hk_null hz g hg_last hz' a, mul_eq_zero]
    have hfac : (g 1 0 * z a.castSucc + g 1 1) ^ 2 / (g : Matrix (Fin 2) (Fin 2) 𝕜).det ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 (eq_div_of_coe_eq_gl2_smul (hz' a)).1)
        (Matrix.GeneralLinearGroup.det_ne_zero g)
    simp [hfac]
  rw [hcast]
  refine ⟨fun h a ↦ h a.castSucc, fun h i ↦ Fin.lastCases ?_ h i⟩
  have hsum := sum_scatteringEq_eq_zero hB k z
  rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun a _ ↦ h a), zero_add] at hsum; exact hsum

/-- Coordinate critical point characterization of the gauge-fixed saddle potential `f` in terms of
`reducedScatteringEq` (Section 2, Eq. (2.3)). -/
theorem saddlePotentialGF_crit_iff_reducedScatteringEq_zero {V : Type*} [AddCommGroup V]
    [Module ℝ V] {m : ℕ} (hm : 2 ≤ m) {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm)
    (k : Fin (m + 1) → V) (hΛ : saddleLambda B k (by omega) ≠ 0) {x : Fin (m + 1) → ℝ}
    (hx : Set.InjOn x {i : Fin (m + 1) | i.val < m}) (a : Fin m) :
    deriv (fun t ↦ saddlePotentialGF B k (by omega) (Function.update x a.castSucc t))
        (x a.castSucc) = 0 ↔
      reducedScatteringEq B k (fun b ↦ x b.castSucc) a = 0 := by
  have hd := (hasDerivAt_saddlePotentialGF_coord hB k (by omega)
    (by simpa [Nat.add_sub_cancel] using hx) (p := a.castSucc) a.isLt).deriv
  have hIio : (Finset.Iio (⟨(m + 1) - 1, by omega⟩ : Fin (m + 1))).filter (· ≠ a.castSucc) =
      Finset.univ.filter fun i : Fin (m + 1) ↦
        i < ⟨(m + 1) - 1, by omega⟩ ∧ i ≠ a.castSucc := by ext i; simp
  have heq :
      B (k a.castSucc)
          (-∑ i ∈ Finset.Iio (⟨(m + 1) - 1, by omega⟩ : Fin (m + 1)) with i ≠ a.castSucc,
            (x i - x a.castSucc)⁻¹ • k i) =
        reducedScatteringEq B k (fun b ↦ x b.castSucc) a := by
    rw [map_neg, map_sum, ← Finset.sum_neg_distrib, reducedScatteringEq_def, hIio,
      Finset.sum_filter, Fin.sum_univ_castSucc]
    have hlast : ¬(Fin.last m < (⟨(m + 1) - 1, by omega⟩ : Fin (m + 1)) ∧
        Fin.last m ≠ a.castSucc) := fun h ↦ by simp [Fin.lt_def] at h
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast, add_zero, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext b; simp [Fin.lt_def, Fin.castSucc_inj]) fun b _ ↦ ?_
    rw [LinearMap.map_smul, smul_eq_mul, ← neg_mul, ← inv_neg, neg_sub, div_eq_mul_inv, mul_comm]
  rw [heq] at hd; rw [hd, div_eq_zero_iff, neg_eq_zero]; simp [hΛ]

/-- Vanishing of the `m - 2 = n - 3` interior critical equations of `saddlePotentialGF` is
equivalent to vanishing of all `m` reduced scattering equations. -/
theorem saddlePotentialGF_interior_crit_iff_forall_reducedScatteringEq_zero {V : Type*}
    [AddCommGroup V] [Module ℝ V] {m : ℕ} (hm : 2 ≤ m) {B : LinearMap.BilinForm ℝ V}
    (hB : B.IsSymm) {k : Fin (m + 1) → V} (hk_sum : ∑ i : Fin (m + 1), k i = 0)
    (hk_null : ∀ i, B (k i) (k i) = 0) (hΛ : saddleLambda B k (by omega) ≠ 0)
    {x : Fin (m + 1) → ℝ} (hx : Set.InjOn x {i : Fin (m + 1) | i.val < m}) :
    (∀ a : Fin m, a.val ≠ 0 → a.val ≠ m - 1 →
        deriv (fun t ↦ saddlePotentialGF B k (by omega) (Function.update x a.castSucc t))
          (x a.castSucc) = 0) ↔
      ∀ a : Fin m, reducedScatteringEq B k (fun b ↦ x b.castSucc) a = 0 := by
  have hxz : Function.Injective (fun b : Fin m ↦ x b.castSucc) := fun a b hab ↦
    Fin.ext (Fin.mk.inj (hx a.isLt b.isLt hab))
  rw [forall_reducedScatteringEq_eq_zero_iff_interior hm hB two_ne_zero hk_sum hk_null hxz]
  exact forall_congr' fun a ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    saddlePotentialGF_crit_iff_reducedScatteringEq_zero hm hB k hΛ hx a

/-- Full CHY–HSSA equivalence over `ℂ` (`DK_identity_fixed__1_.tex:656–703`) linking all `n`
scattering equations, `G(w) = 0`, worldsheet nullity `K(w)^2 = 0`, the `n - 3` `PSL(2, ℂ)`
gauge-fixed reduced scattering equations, and the infinite tower of generalized K-identities. -/
theorem chy_hssa_equivalence {V : Type*} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (hm : 2 ≤ m) {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm) {k : Fin (m + 1) → V}
    (hk_sum : ∑ i : Fin (m + 1), k i = 0) (hk_null : ∀ i, B (k i) (k i) = 0)
    {z : Fin (m + 1) → ℂ} (hz : Function.Injective z) (g : PSL(2, ℂ))
    (hg_last : g • (z (Fin.last m) : OnePoint ℂ) = ∞) {z' : Fin m → ℂ}
    (hz' : ∀ b : Fin m, (z' b : OnePoint ℂ) = g • (z b.castSucc : OnePoint ℂ)) :
    ((∀ i : Fin (m + 1), scatteringEq B k z i = 0) ↔
        ∀ w : ℂ, (∀ i, w ≠ z i) → gFun B k z w = 0) ∧
      ((∀ w : ℂ, (∀ i, w ≠ z i) → gFun B k z w = 0) ↔
        ∀ w : ℂ, (∀ i, w ≠ z i) → B (kFun k z w) (kFun k z w) = 0) ∧
      ((∀ w : ℂ, (∀ i, w ≠ z i) → B (kFun k z w) (kFun k z w) = 0) ↔
        ∀ a : Fin m, a.val ≠ 0 → a.val ≠ m - 1 → reducedScatteringEq B k z' a = 0) ∧
      ((∀ i : Fin (m + 1), scatteringEq B k z i = 0) →
        ∀ (i : Fin (m + 1)) (r : ℕ), gkiLHS B k z i r = 0) := by
  have h23 :
      (∀ w : ℂ, (∀ i, w ≠ z i) → gFun B k z w = 0) ↔
        ∀ w : ℂ, (∀ i, w ≠ z i) → B (kFun k z w) (kFun k z w) = 0 :=
    forall_congr' fun w ↦ forall_congr' fun hw ↦ by
      rw [kFun_sq_eq_gFun_of_null hB hk_null hz hw]
  have h31 := kFun_sq_eq_zero_iff_forall_scatteringEq_zero hB hk_null hz
  have h14 :
      (∀ i : Fin (m + 1), scatteringEq B k z i = 0) ↔
        ∀ a : Fin m, a.val ≠ 0 → a.val ≠ m - 1 → reducedScatteringEq B k z' a = 0 := by
    induction g using QuotientGroup.induction_on with
    | H γ =>
      have hg_last' : (γ : GL (Fin 2) ℂ) • (z (Fin.last m) : OnePoint ℂ) = ∞ := by
        simpa [OnePoint.pslMk_smul] using hg_last
      have hz'' : ∀ b : Fin m,
          (z' b : OnePoint ℂ) = (γ : GL (Fin 2) ℂ) • (z b.castSucc : OnePoint ℂ) :=
        fun b ↦ by simpa [OnePoint.pslMk_smul] using hz' b
      exact forall_scatteringEq_eq_zero_iff_gaugeFixed_interior hm hB two_ne_zero hk_sum hk_null
        hz (γ : GL (Fin 2) ℂ) hg_last' hz''
  exact ⟨h31.symm.trans h23.symm, h23, h31.trans h14, fun hspe i r ↦
    onShell_gki hB hk_null hz hspe i r⟩

end GaugeFixingAndBridge

section JointWitnesses

private lemma fourPoint_real_bilin (i j : Fin 4) :
    lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
        (fourPointHSLMomenta 1 (Real.pi / 2) i) (fourPointHSLMomenta 1 (Real.pi / 2) j) =
      ![![0, -2, 1, 1], ![-2, 0, 1, 1], ![1, 1, 0, -2], ![1, 1, -2, 0]] i j := by
  rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply]
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.equiv, Fin.sum_univ_two, Real.cos_pi_div_two, Real.sin_pi_div_two] <;>
    norm_num

/-- Joint non-vacuity witness on `lorentzBilinReal (EuclideanSpace ℝ (Fin 2))` (backed by
`TauCeti.lorentzForm`) for 4-point HSL kinematics `k = fourPointHSLMomenta 1 (Real.pi / 2)` and
`x = ![6, 2, 3, 0]`. -/
theorem fourPoint_real_joint_witness :
    let B := lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
    let k := fourPointHSLMomenta 1 (Real.pi / 2)
    let x : Fin 4 → ℝ := ![6, 2, 3, 0]
    (∑ i : Fin 4, k i = 0) ∧ (∀ i : Fin 4, B (k i) (k i) = 0) ∧
      (∀ i j : Fin 4, i ≠ j → B (k i) (k j) ≠ 0) ∧ saddleLambda B k (by omega) ≠ 0 ∧
      Function.Injective x ∧ (∀ i : Fin 4, scatteringEq B k x i = 0) ∧
      (∀ i : Fin 4,
        deriv (fun t ↦ saddlePotential B k (by omega) (Function.update x i t)) (x i) = 0) ∧
      (∀ i : Fin 4, kIdentityLHS B k x i = 0) ∧
      (∀ (i : Fin 4) (m : ℕ), gkiLHS B k x i m = 0) := by
  intro B k x
  have hsymm := lorentzBilinReal_isSymm (EuclideanSpace ℝ (Fin 2))
  have hnull := fourPointHSLMomenta_null 1 (Real.pi / 2)
  have hΛ : saddleLambda B k (by omega) ≠ 0 := by rw [fourPointHSL_saddleLambda]; norm_num
  have hinj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (simp only [x] at hij; norm_num at hij)
  have hspe : ∀ i : Fin 4, scatteringEq B k x i = 0 := fun i ↦ by
    rw [scatteringEq_eq_sum_sub, Finset.sum_filter, Fin.sum_univ_four]
    dsimp only [B, k]; simp only [mandelstam_apply, fourPoint_real_bilin]
    fin_cases i <;> simp [x] <;> norm_num
  exact ⟨fourPointHSLMomenta_sum_eq_zero 1 _, hnull, fun i j hij ↦ by
      dsimp only [B, k]; rw [fourPoint_real_bilin i j]; fin_cases i <;> fin_cases j <;> simp_all,
    hΛ, hinj, hspe,
    fun i ↦ (saddlePotential_crit_iff_scatteringEq_zero hsymm k (by omega) hΛ hinj i).mpr
      (hspe i),
    fun i ↦ onShell_kIdentity hsymm hnull hinj hspe i,
    fun i m ↦ onShell_gki hsymm hnull hinj hspe i m⟩

/-- Joint complex CHY witness on `ℂ × (Fin 2 → ℂ)` with `minkowskiBilin ℂ (Fin 2)` and
`z = ![6, 2, 3, 0]`, verifying momentum conservation, masslessness, scattering equations,
worldsheet nullity `K(w)^2 = 0`, residue extraction, and Cauchy contour integration. -/
theorem fourPoint_complex_chy_witness :
    let B := minkowskiBilin ℂ (Fin 2)
    let k : Fin 4 → ℂ × (Fin 2 → ℂ) :=
      ![(1, ![-1, 0]), (1, ![1, 0]), (-1, ![0, -1]), (-1, ![0, 1])]
    let z : Fin 4 → ℂ := ![6, 2, 3, 0]
    (∑ i : Fin 4, k i = 0) ∧ (∀ i : Fin 4, B (k i) (k i) = 0) ∧ Function.Injective z ∧
      (∀ i : Fin 4, scatteringEq B k z i = 0) ∧
      (∀ w : ℂ, (∀ i, w ≠ z i) → B (kFun k z w) (kFun k z w) = 0) ∧
      (∀ a : Fin 4, TauCeti.Contour.residue (kFun k z) (z a) = k a) ∧
      (∮ w in C(z 0, 1 / 2), kFun k z w) = (2 * Real.pi * Complex.I) • k 0 := by
  intro B k z
  obtain ⟨hsum, hnull, _, hinj, hsep, hspe⟩ := fourPoint_complex_kinematics
  exact ⟨hsum, hnull, hinj, hspe,
    (kFun_sq_eq_zero_iff_forall_scatteringEq_zero
      (minkowskiBilin_isSymm ℂ (Fin 2)) hnull hinj).mpr hspe,
    fun a ↦ residue_kFun_eq k hinj a, circleIntegral_kFun k 0 (by norm_num) hsep⟩

/-- Gauge-fixed complex CHY witness on `ℂ × (Fin 2 → ℂ)` at `z = ![6, 2, 3, 0]`, explicitly
instantiating `exists_sl2_complex_gauge_fix_zero_one` and `chy_hssa_equivalence` with
`g : SL(2, ℂ)` sending `(z 0, z 2, z 3)` to `(0, 1, ∞)`. -/
theorem fourPoint_complex_chy_gauge_witness :
    let B := minkowskiBilin ℂ (Fin 2)
    let k : Fin 4 → ℂ × (Fin 2 → ℂ) :=
      ![(1, ![-1, 0]), (1, ![1, 0]), (-1, ![0, -1]), (-1, ![0, 1])]
    let z : Fin 4 → ℂ := ![6, 2, 3, 0]
    ∃ g : SL(2, ℂ), ∃ z' : Fin 3 → ℂ,
      (g : PSL(2, ℂ)) • (z 3 : OnePoint ℂ) = ∞ ∧
      (∀ b : Fin 3, (z' b : OnePoint ℂ) = (g : PSL(2, ℂ)) • (z b.castSucc : OnePoint ℂ)) ∧
      z' 0 = 0 ∧ z' 2 = 1 ∧
      (∀ w : ℂ, (∀ i, w ≠ z i) → gFun B k z w = 0) ∧
      (∀ w : ℂ, (∀ i, w ≠ z i) → B (kFun k z w) (kFun k z w) = 0) ∧
      (∀ a : Fin 3, a.val ≠ 0 → a.val ≠ 2 → reducedScatteringEq B k z' a = 0) ∧
      (∀ (i : Fin 4) (r : ℕ), gkiLHS B k z i r = 0) := by
  intro B k z
  obtain ⟨hsum, hnull, _, hinj, _, hspe⟩ := fourPoint_complex_kinematics
  have h02 : (z 0 : OnePoint ℂ) ≠ (z 2 : OnePoint ℂ) :=
    OnePoint.coe_injective.ne (by norm_num [z])
  have h03 : (z 0 : OnePoint ℂ) ≠ (z 3 : OnePoint ℂ) :=
    OnePoint.coe_injective.ne (by norm_num [z])
  have h23 : (z 2 : OnePoint ℂ) ≠ (z 3 : OnePoint ℂ) :=
    OnePoint.coe_injective.ne (by norm_num [z])
  obtain ⟨g, hg0, hg2, hg3⟩ := exists_sl2_complex_gauge_fix_zero_one h02 h03 h23
  have hfin : ∀ b : Fin 3, (g : PSL(2, ℂ)) • (z b.castSucc : OnePoint ℂ) ≠ ∞ := fun b ↦ by
    rw [OnePoint.pslMk_smul]
    exact onePoint_smul_castSucc_ne_infty (g : GL (Fin 2) ℂ) hinj
      (by rw [← OnePoint.pslMk_smul]; exact hg3) b
  let z' : Fin 3 → ℂ := fun b ↦
    affineCoord ((g : PSL(2, ℂ)) • (z b.castSucc : OnePoint ℂ)) (hfin b)
  have hz' : ∀ b : Fin 3, (z' b : OnePoint ℂ) = (g : PSL(2, ℂ)) • (z b.castSucc : OnePoint ℂ) :=
    fun b ↦ coe_affineCoord _ (hfin b)
  have hz'0 : z' 0 = 0 := OnePoint.coe_injective (by simpa [z] using (hz' 0).trans hg0)
  have hz'2 : z' 2 = 1 := OnePoint.coe_injective (by simpa [z] using (hz' 2).trans hg2)
  have hequiv := chy_hssa_equivalence (m := 3) (by omega) (minkowskiBilin_isSymm ℂ (Fin 2)) hsum
    hnull hinj (g : PSL(2, ℂ)) hg3 hz'
  exact ⟨g, z', hg3, hz', hz'0, hz'2, hequiv.1.mp hspe, (hequiv.1.trans hequiv.2.1).mp hspe,
    (hequiv.1.trans (hequiv.2.1.trans hequiv.2.2.1)).mp hspe, hequiv.2.2.2 hspe⟩

/-- Joint non-vacuity witness for `hssa_gf_kIdentity_from_string_ratios` at `r = 1, n = 4` with
`E = 1`, `M₂ = 1`, `f₂₂ = 1 / 4`, `x = ![0, 2, 1, 3]`, `θ = ![0]`, `φ 2 0 = π / 2`,
`φ 3 0 = -π / 2`, and `q = ![0, 0, 1, 1]`. -/
theorem hssa_r1_n4_joint_witness :
    let E : ℝ := 1
    let M₂ : ℝ := 1
    let f₂₂ : ℝ := 1 / 4
    let q : Fin 4 → ℝ := ![0, 0, 1, 1]
    let φ : Fin 4 → ℕ → ℝ := fun i a ↦
      if i = 2 ∧ a = 0 then Real.pi / 2 else if i = 3 ∧ a = 0 then -(Real.pi / 2) else 0
    let x : Fin 4 → ℝ := ![0, 2, 1, 3]
    let θ : Fin 1 → ℝ := ![0]
    let B := lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
    let k := hssaMomenta 1 E q φ
    (0 < E) ∧ (0 < M₂) ∧ (0 < f₂₂) ∧ (∑ i : Fin 4, k i = 0) ∧ (∀ i : Fin 4, B (k i) (k i) = 0) ∧
      Set.InjOn x {i : Fin 4 | i.val < 4 - 1} ∧ θ ⟨1 - 1, by omega⟩ = 0 ∧
      (∀ j : Fin 1, omegaVec 1 θ j ≠ 0) ∧
      f₂₂ = deriv (fun t ↦ deriv (fun s ↦ saddlePotentialGF B k (by omega)
        (Function.update x ⟨1, by omega⟩ s)) t) (x ⟨1, by omega⟩) ∧
      (gfKVec k x ⟨1, by omega⟩).2 ⟨1, by omega⟩ ≠ 0 ∧
      znsRatio 1 M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 =
        saddlePointRatio 1 M₂ (saddleLambda B k (by omega)) f₂₂
          (fun j ↦ (gfKVec k x ⟨1, by omega⟩).2 j.succ)
          (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 ∧
      (∀ j : Fin 1, j ≠ ⟨0, by omega⟩ →
        znsRatio 1 M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 =
          saddlePointRatio 1 M₂ (saddleLambda B k (by omega)) f₂₂
            (fun j ↦ (gfKVec k x ⟨1, by omega⟩).2 j.succ)
            (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0) ∧
      deriv (fun t ↦ saddlePotentialGF B k (by omega) (Function.update x ⟨1, by omega⟩ t))
        (x ⟨1, by omega⟩) = 0 ∧
      B (gfKVec k x ⟨1, by omega⟩) (gfKVec k x ⟨1, by omega⟩) +
        2 * B (k ⟨1, by omega⟩) (gfDKVec k x ⟨1, by omega⟩) = 0 := by
  intro E M₂ f₂₂ q φ x θ B k
  have hsymm := lorentzBilinReal_isSymm (EuclideanSpace ℝ (Fin 2))
  have hk_eq : k = fourPointHSLMomenta 1 (Real.pi / 2) := by
    funext i; fin_cases i <;>
      · ext <;> [simp [k, hssaMomenta_def, E, q]; (rename_i a; fin_cases a <;>
          simp [k, hssaMomenta_def, E, q, φ, solidAngle_def, EuclideanSpace.equiv,
            Real.cos_pi_div_two, Real.sin_pi_div_two])]
  have hx : Set.InjOn x {i : Fin 4 | i.val < 4 - 1} := fun i hi j hj hij ↦ by
    simp only [Set.mem_ofPred_eq] at hi hj
    fin_cases i <;> fin_cases j <;> first | rfl | omega | (simp only [x] at hij; norm_num at hij)
  have hω0 : omegaVec 1 θ 0 = 1 := by
    have : (Finset.univ.filter fun σ : Fin 1 ↦ σ.val < 0) = ∅ := by decide
    simp [omegaVec_def, θ]
  have hω : ∀ j : Fin 1, omegaVec 1 θ j ≠ 0 := fun j ↦ by fin_cases j; simp [hω0]
  have hS : (Finset.Iio (⟨4 - 1, by omega⟩ : Fin 4)).filter (· ≠ 1) = {0, 2} := by decide
  have hK : gfKVec k x ⟨1, by omega⟩ = (1 / 2 : ℝ) • k 0 + (1 : ℝ) • k 2 := by
    rw [gfKVec_eq_sum_Iio (by omega), show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, hS,
      Finset.sum_pair (by decide), show x 0 - x 1 = -2 by norm_num [x],
      show x 2 - x 1 = -1 by norm_num [x]]; norm_num; abel
  have hdK : gfDKVec k x ⟨1, by omega⟩ = -((1 / 4 : ℝ) • k 0 + (1 : ℝ) • k 2) := by
    rw [gfDKVec_eq_sum_Iio (by omega), show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, hS,
      Finset.sum_pair (by decide), show x 0 - x 1 = -2 by norm_num [x],
      show x 2 - x 1 = -1 by norm_num [x]]; norm_num
  have hf₂₂_eq : f₂₂ = deriv (fun t ↦ deriv (fun s ↦ saddlePotentialGF B k (by omega)
      (Function.update x ⟨1, by omega⟩ s)) t) (x ⟨1, by omega⟩) := by
    rw [deriv_deriv_saddlePotentialGF_coord hsymm k (by omega) hx (p := ⟨1, by omega⟩)
      (by decide), hdK, hk_eq, fourPointHSL_saddleLambda]
    change f₂₂ = -(B (fourPointHSLMomenta 1 (Real.pi / 2) 1) (-((1 / 4 : ℝ) •
      fourPointHSLMomenta 1 (Real.pi / 2) 0 + (1 : ℝ) • fourPointHSLMomenta 1 (Real.pi / 2) 2))) /
        (2 * 1 ^ 2)
    simp only [map_neg, map_add, LinearMap.map_smul, smul_eq_mul, neg_neg]
    rw [fourPoint_real_bilin 1 0, fourPoint_real_bilin 1 2]; norm_num [f₂₂]
  have hK₀_val : (gfKVec k x 1).2 1 = -1 := by
    rw [show (1 : Fin 4) = ⟨1, by omega⟩ from rfl, hK, hk_eq]
    simp [EuclideanSpace.equiv, Real.sin_pi_div_two]
  have hK₀ : (gfKVec k x ⟨1, by omega⟩).2 ⟨1, by omega⟩ ≠ 0 := by
    change (gfKVec k x 1).2 1 ≠ 0; simp [hK₀_val]
  have hΛ_val : saddleLambda B k (by omega) = 2 := by
    rw [hk_eq, fourPointHSL_saddleLambda]; norm_num [E]
  have hmode₁ :
      znsRatio 1 M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 =
        saddlePointRatio 1 M₂ (saddleLambda B k (by omega)) f₂₂
          (fun j ↦ (gfKVec k x ⟨1, by omega⟩).2 j.succ)
          (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 := by
    rw [znsRatio_def, saddlePointRatio_def, hΛ_val, Fin.prod_univ_one, Fin.prod_univ_one,
      show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, show (0 : Fin 1).succ = 1 from rfl,
      show (if (0 : Fin 1) = ⟨0, by omega⟩ then (-2 : ℤ) else 0) = -2 by decide,
      hω0, hK₀_val]
    norm_num [M₂, f₂₂]
  have hmode₂ : ∀ j : Fin 1, j ≠ ⟨0, by omega⟩ →
      znsRatio 1 M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 =
        saddlePointRatio 1 M₂ (saddleLambda B k (by omega)) f₂₂
          (fun j ↦ (gfKVec k x ⟨1, by omega⟩).2 j.succ)
          (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 :=
    fun j hj ↦ absurd (Subsingleton.elim j ⟨0, by omega⟩) hj
  have hcrit : deriv (fun t ↦ saddlePotentialGF B k (by omega)
      (Function.update x ⟨1, by omega⟩ t)) (x ⟨1, by omega⟩) = 0 := by
    have hupd : (fun t ↦ saddlePotentialGF B k (by omega) (Function.update x ⟨1, by omega⟩ t)) =
        fun t ↦ saddlePotentialGF B (fourPointHSLMomenta 1 (Real.pi / 2)) (by omega)
          ![0, t, 1, 3] := by ext t; rw [hk_eq]; congr 1; ext i; fin_cases i <;> simp [x]
    have hτ : fourPointTau (Real.pi / 2) = 1 / 2 := by
      rw [fourPointTau_def, show (Real.pi / 2 / 2 : ℝ) = Real.pi / 4 by ring,
        Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hupd, show (x ⟨1, by omega⟩ : ℝ) = 2 by rfl,
      fourPointSaddlePotentialGF_deriv_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [hτ]), hτ]; norm_num
  exact ⟨by norm_num, by norm_num, by norm_num,
    by rw [hk_eq]; exact fourPointHSLMomenta_sum_eq_zero 1 _,
    hssaMomenta_null E q (fun i hi ↦ by fin_cases i <;> simp at hi ⊢ <;> simp [φ]), hx, rfl, hω,
    hf₂₂_eq, hK₀, hmode₁, hmode₂, hcrit, hssa_gf_kIdentity_from_string_ratios (by omega)
      (by omega) (by norm_num : 0 < E) (by norm_num : 0 < M₂) (by norm_num : 0 < f₂₂) hx rfl hω
      hf₂₂_eq hmode₁ hmode₂ hcrit⟩

/-- Joint non-vacuity witness instantiating `kIdentity_from_string_ratios` for `r = 3` (where
`hmode₂` is non-vacuous!) at `θ = ![π/4, π/4, 0]`, `K_T = ![√2, 1, 1]`, `Λ = 2`, `f₂₂ = 1`,
`M₂ = 1`, via `sixPoint_ratios_eq_of_c1`. -/
theorem sixPoint_r3_joint_witness :
    let E : ℝ := 1
    let M₂ : ℝ := 1
    let Λ : ℝ := 2
    let f₂₂ : ℝ := 1
    let θ : Fin 3 → ℝ := ![Real.pi / 4, Real.pi / 4, 0]
    let K_T : Fin 3 → ℝ := ![Real.sqrt 2, 1, 1]
    let B := lorentzBilinReal (EuclideanSpace ℝ (Fin 4))
    let k₂ : ℝ × EuclideanSpace ℝ (Fin 4) :=
      (E, (EuclideanSpace.equiv (Fin 4) ℝ).symm (fun a ↦ if a.val = 0 then E else 0))
    let K₂ : ℝ × EuclideanSpace ℝ (Fin 4) :=
      (1, (EuclideanSpace.equiv (Fin 4) ℝ).symm ![1, Real.sqrt 2, 1, 1])
    let dK₂ : ℝ × EuclideanSpace ℝ (Fin 4) :=
      (2, (EuclideanSpace.equiv (Fin 4) ℝ).symm ![0, 0, 0, 0])
    E ≠ 0 ∧ 0 < M₂ ∧ 0 < Λ ∧ 0 < f₂₂ ∧ θ ⟨3 - 1, by omega⟩ = 0 ∧
      (∀ j : Fin 3, omegaVec 3 θ j ≠ 0) ∧ K_T ⟨0, by omega⟩ ≠ 0 ∧
      (znsRatio 3 M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 =
        saddlePointRatio 3 M₂ Λ f₂₂ K_T
          (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0) ∧
      (∀ j : Fin 3, j ≠ ⟨0, by omega⟩ →
        znsRatio 3 M₂ θ
            (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 =
          saddlePointRatio 3 M₂ Λ f₂₂ K_T
            (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0) ∧
      (∀ j : Fin 3, K₂.2 j.succ = K_T j) ∧ B k₂ K₂ = 0 ∧
      2 * Λ * f₂₂ = -2 * B k₂ dK₂ ∧ B K₂ K₂ + 2 * B k₂ dK₂ = 0 := by
  intro E M₂ Λ f₂₂ θ K_T B k₂ K₂ dK₂
  have hθ₂ : θ 2 = 0 := rfl
  have hω : ∀ j : Fin 3, omegaVec 3 θ j ≠ 0 := fun j ↦ by
    rw [omegaVec_three_eq hθ₂]
    fin_cases j <;> simp [θ, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hsqrt : Real.sqrt (2 * Λ * f₂₂) = 2 := by
    rw [show (2 * Λ * f₂₂ : ℝ) = 2 ^ 2 by norm_num [Λ, f₂₂], Real.sqrt_sq (by norm_num)]
  have hc1 : ∀ j : Fin 3, K_T j = Real.sqrt (2 * Λ * f₂₂) * omegaVec 3 θ j := fun j ↦ by
    rw [omegaVec_three_eq hθ₂, hsqrt]
    fin_cases j <;> simp [K_T, θ, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmode₁ := sixPoint_ratios_eq_of_c1 (M₂ := M₂) (by norm_num) (by norm_num) hc1
    (p := fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) (m := 1) (q := 0)
  have hmode₂ : ∀ j : Fin 3, j ≠ ⟨0, by omega⟩ →
      znsRatio 3 M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 =
        saddlePointRatio 3 M₂ Λ f₂₂ K_T
          (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 :=
    fun _ _ ↦ sixPoint_ratios_eq_of_c1 (by norm_num) (by norm_num) hc1
  have hKT : ∀ j : Fin 3, K₂.2 j.succ = K_T j := fun j ↦ by
    fin_cases j <;> simp [K₂, K_T, EuclideanSpace.equiv]
  have hspe : B k₂ K₂ = 0 := by
    rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply, Fin.sum_univ_four]
    simp [k₂, K₂, EuclideanSpace.equiv, E]
  have hf₂₂ : 2 * Λ * f₂₂ = -2 * B k₂ dK₂ := by
    rw [← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply, Fin.sum_univ_four]
    simp [k₂, dK₂, EuclideanSpace.equiv, E, Λ, f₂₂]
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, hθ₂, hω, hsq2, hmode₁, hmode₂, hKT,
    hspe, hf₂₂, kIdentity_from_string_ratios (r := 3) (by omega) (by norm_num : E ≠ 0)
      (by norm_num : 0 < M₂) (by norm_num : 0 < Λ) (by norm_num : 0 < f₂₂) hθ₂ hω hmode₁
      hmode₂ hKT hspe hf₂₂⟩

/-- Direct `n = 6, r = 3` joint non-vacuity witness instantiating
`hssa_gf_kIdentity_from_string_ratios` on `hssaMomenta 3` at `E = 3 / 2`, `M₂ = 1`, `f₂₂ = 1`,
`x = ![0, 1, 2, -1, 1 / 2, 3]`, `K_T = ![2, -1, -2]`, and
`θ = ![Real.arccos (2 / 3), Real.pi + Real.arccos (1 / Real.sqrt 5), 0]`, where `hmode₂` is
non-vacuous for both `j = 1` and `j = 2`. -/
theorem hssa_r3_n6_joint_witness :
    let E : ℝ := 3 / 2
    let M₂ : ℝ := 1
    let f₂₂ : ℝ := 1
    let q : Fin 6 → ℝ := ![0, 0, 5 / 2, 5 / 2, 1, -3]
    let φ : Fin 6 → ℕ → ℝ := ![
      fun _ ↦ 0,
      fun _ ↦ 0,
      fun a ↦ if a = 0 then Real.arccos (3 / 5) else 0,
      fun a ↦ if a = 0 then Real.arccos (-3 / 5) else if a = 1 then Real.pi / 2 else 0,
      fun a ↦ if a < 3 then Real.pi / 2 else 0,
      fun a ↦ if a = 0 then Real.pi / 2 else if a = 1 then Real.arccos (2 / 3)
        else if a = 2 then Real.arccos (2 / Real.sqrt 5) else 0]
    let x : Fin 6 → ℝ := ![0, 1, 2, -1, 1 / 2, 3]
    let θ : Fin 3 → ℝ := ![Real.arccos (2 / 3), Real.pi + Real.arccos (1 / Real.sqrt 5), 0]
    let B := lorentzBilinReal (EuclideanSpace ℝ (Fin 4))
    let k := hssaMomenta 3 E q φ
    (0 < E) ∧ (0 < M₂) ∧ (0 < f₂₂) ∧ (∑ i : Fin 6, k i = 0) ∧ (∀ i : Fin 6, B (k i) (k i) = 0) ∧
      Set.InjOn x {i : Fin 6 | i.val < 6 - 1} ∧ θ ⟨3 - 1, by omega⟩ = 0 ∧
      (∀ j : Fin 3, omegaVec 3 θ j ≠ 0) ∧
      f₂₂ = deriv (fun t ↦ deriv (fun s ↦ saddlePotentialGF B k (by omega)
        (Function.update x ⟨1, by omega⟩ s)) t) (x ⟨1, by omega⟩) ∧
      (gfKVec k x ⟨1, by omega⟩).2 ⟨1, by omega⟩ ≠ 0 ∧
      znsRatio 3 M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 =
        saddlePointRatio 3 M₂ (saddleLambda B k (by omega)) f₂₂
          (fun j ↦ (gfKVec k x ⟨1, by omega⟩).2 j.succ)
          (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 ∧
      (∀ j : Fin 3, j ≠ ⟨0, by omega⟩ →
        znsRatio 3 M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 =
          saddlePointRatio 3 M₂ (saddleLambda B k (by omega)) f₂₂
            (fun j ↦ (gfKVec k x ⟨1, by omega⟩).2 j.succ)
            (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0) ∧
      deriv (fun t ↦ saddlePotentialGF B k (by omega) (Function.update x ⟨1, by omega⟩ t))
        (x ⟨1, by omega⟩) = 0 ∧
      B (gfKVec k x ⟨1, by omega⟩) (gfKVec k x ⟨1, by omega⟩) +
        2 * B (k ⟨1, by omega⟩) (gfDKVec k x ⟨1, by omega⟩) = 0 := by
  intro E M₂ f₂₂ q φ x θ B k
  have hsymm := lorentzBilinReal_isSymm (EuclideanSpace ℝ (Fin 4))
  have hsq5 : (Real.sqrt 5 : ℝ) ≠ 0 := by positivity
  have h1_le_sq5 : (1 : ℝ) ≤ Real.sqrt 5 := Real.one_le_sqrt.mpr (by norm_num)
  have h2_le_sq5 : (2 : ℝ) ≤ Real.sqrt 5 := by
    simpa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
      Real.sqrt_le_sqrt (by norm_num : (4 : ℝ) ≤ 5)
  have hc35 : Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hs35 : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
    rw [Real.sin_arccos, show (1 - (3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hcm35 : Real.cos (Real.arccos (-3 / 5)) = -3 / 5 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hsm35 : Real.sin (Real.arccos (-3 / 5)) = 4 / 5 := by
    rw [Real.sin_arccos, show (1 - (-3 / 5 : ℝ) ^ 2) = (4 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hc23 : Real.cos (Real.arccos (2 / 3)) = 2 / 3 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hs23 : Real.sin (Real.arccos (2 / 3)) = Real.sqrt 5 / 3 := by
    rw [Real.sin_arccos, show (1 - (2 / 3 : ℝ) ^ 2) = 5 / 9 by norm_num,
      Real.sqrt_div (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc2s : Real.cos (Real.arccos (2 / Real.sqrt 5)) = 2 / Real.sqrt 5 :=
    Real.cos_arccos (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity))
      (div_le_one_of_le₀ h2_le_sq5 (by positivity))
  have hs2s : Real.sin (Real.arccos (2 / Real.sqrt 5)) = 1 / Real.sqrt 5 := by
    rw [Real.sin_arccos, div_pow, Real.sq_sqrt (by norm_num),
      show (1 - (2 : ℝ) ^ 2 / 5) = 1 / 5 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_one]
  let m0 : Fin 6 → ℝ × EuclideanSpace ℝ (Fin 4) :=
    ![(3 / 2, (EuclideanSpace.equiv (Fin 4) ℝ).symm ![-3 / 2, 0, 0, 0]),
      (3 / 2, (EuclideanSpace.equiv (Fin 4) ℝ).symm ![3 / 2, 0, 0, 0]),
      (-5 / 2, (EuclideanSpace.equiv (Fin 4) ℝ).symm ![-3 / 2, -2, 0, 0]),
      (-5 / 2, (EuclideanSpace.equiv (Fin 4) ℝ).symm ![3 / 2, 0, -2, 0]),
      (-1, (EuclideanSpace.equiv (Fin 4) ℝ).symm ![0, 0, 0, -1]),
      (3, (EuclideanSpace.equiv (Fin 4) ℝ).symm ![0, 2, 2, 1])]
  have hk_eq : k = m0 := by
    funext i; fin_cases i
    · ext <;> [simp [k, m0, hssaMomenta_def, E]; (rename_i a; fin_cases a <;>
        simp [k, m0, hssaMomenta_def, EuclideanSpace.equiv, E])]; norm_num
    · ext <;> [simp [k, m0, hssaMomenta_def, E]; (rename_i a; fin_cases a <;>
        simp [k, m0, hssaMomenta_def, EuclideanSpace.equiv, E])]
    · ext <;> [simp [k, m0, hssaMomenta_def, q]; (rename_i a; fin_cases a <;>
        simp [k, m0, hssaMomenta_def, q, φ, solidAngle_def, EuclideanSpace.equiv,
          hc35, hs35, Finset.prod_range_succ])] <;> norm_num
    · ext <;> [simp [k, m0, hssaMomenta_def, q]; (rename_i a; fin_cases a <;>
        simp [k, m0, hssaMomenta_def, q, φ, solidAngle_def, EuclideanSpace.equiv,
          hcm35, hsm35, Finset.prod_range_succ, Real.cos_pi_div_two, Real.sin_pi_div_two])] <;>
        norm_num
    · ext <;> [simp [k, m0, hssaMomenta_def, q]; (rename_i a; fin_cases a <;>
        simp [k, m0, hssaMomenta_def, q, φ, solidAngle_def, EuclideanSpace.equiv,
          Finset.prod_range_succ, Real.cos_pi_div_two, Real.sin_pi_div_two])]
    · ext
      · simp [k, m0, hssaMomenta_def, q]
      · rename_i a; fin_cases a <;>
          simp [k, m0, hssaMomenta_def, q, φ, solidAngle_def, EuclideanSpace.equiv,
            hc23, hs23, hc2s, hs2s, Finset.prod_range_succ, Real.cos_pi_div_two,
            Real.sin_pi_div_two]
        all_goals field_simp
  have hk_sum : ∑ i : Fin 6, k i = 0 := by
    rw [hk_eq, Fin.sum_univ_six]; ext <;> [simp [m0]; (rename_i a; fin_cases a <;> simp [m0])]
    all_goals norm_num
  have hk_null : ∀ i : Fin 6, B (k i) (k i) = 0 :=
    hssaMomenta_null E q (fun i hi ↦ by fin_cases i <;> simp at hi ⊢ <;> simp [φ])
  have hx : Set.InjOn x {i : Fin 6 | i.val < 6 - 1} := fun i hi j hj hij ↦ by
    simp only [Set.mem_ofPred_eq] at hi hj
    fin_cases i <;> fin_cases j <;> first | rfl | omega | (simp only [x] at hij; norm_num at hij)
  have hc0 : Real.cos (θ 0) = 2 / 3 := by simpa [θ] using hc23
  have hs0 : Real.sin (θ 0) = Real.sqrt 5 / 3 := by simpa [θ] using hs23
  have hc1s : Real.cos (θ 1) = -(1 / Real.sqrt 5) := by
    simp only [θ, Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_add, Real.cos_pi,
      Real.sin_pi, neg_one_mul, zero_mul, sub_zero, neg_inj]
    exact Real.cos_arccos (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (by positivity))
      (div_le_one_of_le₀ h1_le_sq5 (by positivity))
  have hs1s : Real.sin (θ 1) = -(2 / Real.sqrt 5) := by
    simp only [θ, Matrix.cons_val_one, Matrix.cons_val_zero, Real.sin_add, Real.sin_pi,
      Real.cos_pi, zero_mul, neg_one_mul, zero_add, neg_inj]
    rw [Real.sin_arccos, one_div, inv_pow, Real.sq_sqrt (by norm_num),
      show (1 - (5 : ℝ)⁻¹) = 2 ^ 2 / 5 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hθ₂ : θ ⟨3 - 1, by omega⟩ = 0 := rfl
  have hω : ∀ j : Fin 3, omegaVec 3 θ j ≠ 0 := fun j ↦ by
    rw [omegaVec_three_eq hθ₂]
    fin_cases j <;> simp [hc0, hs0, hc1s, hs1s, hsq5]
  have hS : (Finset.Iio (⟨6 - 1, by omega⟩ : Fin 6)).filter (· ≠ 1) = {0, 2, 3, 4} := by decide
  have hK : gfKVec k x ⟨1, by omega⟩ =
      -(((-1 : ℝ) • k 0 + (1 : ℝ) • k 2 + (-1 / 2 : ℝ) • k 3 + (-2 : ℝ) • k 4)) := by
    rw [gfKVec_eq_sum_Iio (by omega), show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, hS,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show x 0 - x 1 = -1 by norm_num [x], show x 2 - x 1 = 1 by norm_num [x],
      show x 3 - x 1 = -2 by norm_num [x], show x 4 - x 1 = -1 / 2 by norm_num [x]]
    norm_num [add_assoc]
  have hdK : gfDKVec k x ⟨1, by omega⟩ =
      -((1 : ℝ) • k 0 + (1 : ℝ) • k 2 + (1 / 4 : ℝ) • k 3 + (4 : ℝ) • k 4) := by
    rw [gfDKVec_eq_sum_Iio (by omega), show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, hS,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide),
      show x 0 - x 1 = -1 by norm_num [x], show x 2 - x 1 = 1 by norm_num [x],
      show x 3 - x 1 = -2 by norm_num [x], show x 4 - x 1 = -1 / 2 by norm_num [x]]
    norm_num [add_assoc]
  have hK_val : gfKVec k x ⟨1, by omega⟩ =
      (3 / 4, (EuclideanSpace.equiv (Fin 4) ℝ).symm ![3 / 4, 2, -1, -2]) := by
    rw [hK, hk_eq]
    ext <;> [simp [m0]; (rename_i a; fin_cases a <;> simp [m0, EuclideanSpace.equiv])]
    all_goals norm_num
  have hKT_vec : (fun j : Fin 3 ↦ (gfKVec k x ⟨1, by omega⟩).2 j.succ) = ![2, -1, -2] := by
    ext j; rw [hK_val]; fin_cases j <;> simp [EuclideanSpace.equiv]
  have hΛ_val : saddleLambda B k (by omega) = 9 / 2 := by
    rw [hssaMomenta_saddleLambda]; norm_num [E]
  have hf₂₂_eq : f₂₂ = deriv (fun t ↦ deriv (fun s ↦ saddlePotentialGF B k (by omega)
      (Function.update x ⟨1, by omega⟩ s)) t) (x ⟨1, by omega⟩) := by
    rw [deriv_deriv_saddlePotentialGF_coord hsymm k (by omega) hx (p := ⟨1, by omega⟩)
      (by decide), hdK, hk_eq, show (⟨1, by omega⟩ : Fin 6) = 1 from rfl,
      ← hk_eq, hΛ_val, hk_eq, ← minkowskiBilin_real_eq_lorentzBilinReal, minkowskiBilin_apply,
      Fin.sum_univ_four]
    simp [m0, EuclideanSpace.equiv]; norm_num [f₂₂]
  have hK₀ : (gfKVec k x ⟨1, by omega⟩).2 ⟨1, by omega⟩ ≠ 0 := by
    rw [hK_val]; simp [EuclideanSpace.equiv]
  have hsqrt_val : Real.sqrt (2 * saddleLambda B k (by omega) * f₂₂) = 3 := by
    rw [hΛ_val, show (2 * (9 / 2) * f₂₂ : ℝ) = 3 ^ 2 by norm_num [f₂₂], Real.sqrt_sq (by norm_num)]
  have hc1 : ∀ j : Fin 3, (![2, -1, -2] : Fin 3 → ℝ) j =
      Real.sqrt (2 * saddleLambda B k (by omega) * f₂₂) * omegaVec 3 θ j := fun j ↦ by
    rw [omegaVec_three_eq hθ₂, hsqrt_val]
    fin_cases j <;> simp [hc0, hs0, hc1s, hs1s] <;> field_simp
  have hΛ_pos : 0 < saddleLambda B k (by omega) := by rw [hΛ_val]; norm_num
  have hmode₁ :
      znsRatio 3 M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 =
        saddlePointRatio 3 M₂ (saddleLambda B k (by omega)) f₂₂
          (fun j ↦ (gfKVec k x ⟨1, by omega⟩).2 j.succ)
          (fun i ↦ if i = ⟨0, by omega⟩ then -2 else 0) 1 0 := by
    rw [hKT_vec]
    exact sixPoint_ratios_eq_of_c1 hΛ_pos (by norm_num : 0 < f₂₂) hc1
  have hmode₂ : ∀ j : Fin 3, j ≠ ⟨0, by omega⟩ →
      znsRatio 3 M₂ θ (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 =
        saddlePointRatio 3 M₂ (saddleLambda B k (by omega)) f₂₂
          (fun j ↦ (gfKVec k x ⟨1, by omega⟩).2 j.succ)
          (fun i ↦ if i = ⟨0, by omega⟩ then -3 else if i = j then 1 else 0) 1 0 :=
    fun _ _ ↦ by rw [hKT_vec]; exact sixPoint_ratios_eq_of_c1 hΛ_pos (by norm_num : 0 < f₂₂) hc1
  have hcrit : deriv (fun t ↦ saddlePotentialGF B k (by omega)
      (Function.update x ⟨1, by omega⟩ t)) (x ⟨1, by omega⟩) = 0 := by
    rw [(hasDerivAt_saddlePotentialGF_coord hsymm k (by omega) hx (p := ⟨1, by omega⟩)
      (by decide)).deriv, ← gfKVec_eq_sum_Iio (by omega), hK_val, hk_eq]
    rw [show (⟨1, by omega⟩ : Fin 6) = 1 from rfl, ← minkowskiBilin_real_eq_lorentzBilinReal,
      minkowskiBilin_apply, Fin.sum_univ_four]
    simp [m0, EuclideanSpace.equiv]
  exact ⟨by norm_num, by norm_num, by norm_num, hk_sum, hk_null, hx, hθ₂, hω, hf₂₂_eq, hK₀,
    hmode₁, hmode₂, hcrit, hssa_gf_kIdentity_from_string_ratios (by omega) (by omega)
      (by norm_num : 0 < E) (by norm_num : 0 < M₂) (by norm_num : 0 < f₂₂) hx hθ₂ hω hf₂₂_eq
      hmode₁ hmode₂ hcrit⟩

private lemma fivePoint_complex_bilin (i j : Fin 5) :
    minkowskiBilin ℂ (Fin 3)
        (![(1, ![1, 0, 0]), (1, ![0, 1, 0]), (2, ![0, 0, 2]),
          (-3, ![-2, -1, -2]), (-1, ![1, 0, 0])] i)
        (![(1, ![1, 0, 0]), (1, ![0, 1, 0]), (2, ![0, 0, 2]),
          (-3, ![-2, -1, -2]), (-1, ![1, 0, 0])] j) =
      ![![0, -1, -2, 1, 2], ![-1, 0, -2, 2, 1], ![-2, -2, 0, 2, 2],
        ![1, 2, 2, 0, -5], ![2, 1, 2, -5, 0]] i j := by
  fin_cases i <;> fin_cases j <;> simp [minkowskiBilin_apply, Fin.sum_univ_three] <;> norm_num

/-- Joint non-vacuity witness for `n = 5` complex CHY scattering equations over `ℂ × (Fin 3 → ℂ)`,
proving momentum conservation, masslessness, all `10` Mandelstam invariants nonzero, nonzero
discriminant, and exact solution count `(5 - 3)! = 2`. -/
theorem fivePoint_complex_joint_witness :
    let B := minkowskiBilin ℂ (Fin 3)
    let k : Fin 5 → ℂ × (Fin 3 → ℂ) :=
      ![(1, ![1, 0, 0]), (1, ![0, 1, 0]), (2, ![0, 0, 2]),
        (-3, ![-2, -1, -2]), (-1, ![1, 0, 0])]
    (∑ i : Fin 5, k i = 0) ∧ (∀ i : Fin 5, B (k i) (k i) = 0) ∧
      (∀ i j : Fin 5, i ≠ j → B (k i) (k j) ≠ 0) ∧
      discrim (B (k 0) (k 3) * B (k 1) (k 4))
        (B (k 0) (k 3) * B (k 3) (k 4) + B (k 0) (k 1) * B (k 1) (k 4) -
          B (k 0) (k 2) * B (k 2) (k 4))
        (B (k 0) (k 1) * B (k 3) (k 4)) ≠ 0 ∧
      Nat.card {p : ℂ × ℂ // Function.Injective ![0, p.1, p.2, 1] ∧
        ∀ a : Fin 4, reducedScatteringEq B k ![0, p.1, p.2, 1] a = 0} = 2 := by
  intro B k
  have hsum : ∑ i : Fin 5, k i = 0 := by
    rw [Fin.sum_univ_five]
    ext <;> [simp [k]; (rename_i a; fin_cases a <;> simp [k])] <;> norm_num
  have hnull : ∀ i : Fin 5, B (k i) (k i) = 0 := fun i ↦ by
    dsimp only [B, k]; rw [fivePoint_complex_bilin i i]; fin_cases i <;> norm_num
  have hnondeg : ∀ i j : Fin 5, i ≠ j → B (k i) (k j) ≠ 0 := fun i j hij ↦ by
    dsimp only [B, k]; rw [fivePoint_complex_bilin i j]; fin_cases i <;> fin_cases j <;> simp_all
  have hdisc : discrim (B (k 0) (k 3) * B (k 1) (k 4))
      (B (k 0) (k 3) * B (k 3) (k 4) + B (k 0) (k 1) * B (k 1) (k 4) -
        B (k 0) (k 2) * B (k 2) (k 4))
      (B (k 0) (k 1) * B (k 3) (k 4)) ≠ 0 := by
    dsimp only [discrim, B, k]; simp only [fivePoint_complex_bilin]; norm_num
  exact ⟨hsum, hnull, hnondeg, hdisc,
    card_fivePoint_reducedScatteringEq_eq_two (minkowskiBilin_isSymm ℂ (Fin 3))
      hsum hnull hnondeg hdisc⟩

private lemma fourPoint_dolanGoddardPoly_eq {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (B : LinearMap.BilinForm 𝕜 V) (k : Fin 4 → V) :
    dolanGoddardPoly B k 1 =
      -(MvPolynomial.C (B (k 0) (k 2)) * MvPolynomial.X 0 + MvPolynomial.C (B (k 0) (k 1))) := by
  rw [dolanGoddardPoly_def, Nat.sub_self, Fin.sum_univ_three]
  rw [show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
    show Finset.Ioi (1 : Fin 3) = {2} by decide,
    show Finset.Ioi (2 : Fin 3) = ∅ by decide]
  simp only [Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.sum_singleton, Finset.sum_empty]
  rw [show (Finset.univ.erase (0 : Fin 3)).erase 1 = {2} by decide,
    show (Finset.univ.erase (0 : Fin 3)).erase 2 = {1} by decide,
    show (Finset.univ.erase (1 : Fin 3)).erase 2 = {0} by decide]
  have h0 : (0 : Fin 3).castSucc = 0 := rfl
  have h1 : (1 : Fin 3).castSucc = 1 := rfl
  have h2 : (2 : Fin 3).castSucc = 2 := rfl
  have hZ0 : Fin.cons (α := fun _ ↦ MvPolynomial (Fin 1) 𝕜) 0
      (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 1) 𝕜) MvPolynomial.X 1) 0 = 0 := rfl
  have hZ1 : Fin.cons (α := fun _ ↦ MvPolynomial (Fin 1) 𝕜) 0
      (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 1) 𝕜) MvPolynomial.X 1) 1 = MvPolynomial.X 0 := rfl
  have hZ2 : Fin.cons (α := fun _ ↦ MvPolynomial (Fin 1) 𝕜) 0
      (Fin.snoc (α := fun _ ↦ MvPolynomial (Fin 1) 𝕜) MvPolynomial.X 1) 2 = 1 := rfl
  simp only [Finset.prod_singleton, h0, h1, h2, hZ0, hZ1, hZ2,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
    Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, AddMonoidAlgebra.coeff_one_zero,
    map_zero, map_one, sub_zero, zero_sub, add_zero]
  ring

/-- Joint non-vacuity witness for `card_reducedScatteringEq_le_factorial`,
`dolanGoddardPoly_card_commonZeros_le`, `fourPointTau_eq_neg_t_div_s`,
`fourPointSaddlePotentialGF_crit_and_kIdentity`, and the `n = 6, r = 3` `arctan` angle recovery
theorems (`sixPoint_theta0_arctan_eq`, `sixPoint_theta1_arctan_eq`). -/
theorem fourPoint_bezout_and_hsl_witness :
    let B₁ := lorentzBilinReal (EuclideanSpace ℝ (Fin 2))
    let k₁ := fourPointHSLMomenta 1 (Real.pi / 2)
    let s := -B₁ (k₁ 0 + k₁ 1) (k₁ 0 + k₁ 1)
    let t := -B₁ (k₁ 1 + k₁ 2) (k₁ 1 + k₁ 2)
    let B₂ := minkowskiBilin ℂ (Fin 2)
    let k₂ : Fin 4 → ℂ × (Fin 2 → ℂ) :=
      ![(1, ![-1, 0]), (1, ![1, 0]), (-1, ![0, -1]), (-1, ![0, 1])]
    let θ : Fin 3 → ℝ := ![Real.pi / 4, Real.pi / 4, 0]
    let K_T : Fin 3 → ℝ := ![Real.sqrt 2, 1, 1];
    -t / s = fourPointTau (Real.pi / 2) ∧
      deriv (fun u ↦ saddlePotentialGF B₁ k₁ (by omega) ![0, u, 1, 3]) 2 = 0 ∧
      (2 : ℝ) = (1 - fourPointTau (Real.pi / 2))⁻¹ ∧
      Real.arctan (Real.sqrt (K_T 1 ^ 2 + K_T 2 ^ 2) / K_T 0) = θ 0 ∧
      Real.arctan (K_T 2 / K_T 1) = θ 1 ∧
      (∀ x : Fin 1 → ℂ, MvPolynomial.eval x (Matrix.of fun s t ↦
        MvPolynomial.pderiv t (dolanGoddardPoly B₂ k₂ (s.val + 1))).det ≠ 0) ∧
      Nat.card {x : Fin 1 → ℂ //
        Function.Injective (Fin.cons (α := fun _ ↦ ℂ) 0 (Fin.snoc (α := fun _ ↦ ℂ) x 1)) ∧
        ∀ a : Fin 3, reducedScatteringEq B₂ k₂
          (Fin.cons (α := fun _ ↦ ℂ) 0 (Fin.snoc (α := fun _ ↦ ℂ) x 1)) a = 0} ≤ 1 := by
  intro B₁ k₁ s t B₂ k₂ θ K_T
  have htau : fourPointTau (Real.pi / 2) = 1 / 2 := by
    rw [fourPointTau_def, show (Real.pi / 2 / 2 : ℝ) = Real.pi / 4 by ring,
      Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcrit : deriv (fun u ↦ saddlePotentialGF B₁ k₁ (by omega) ![0, u, 1, 3]) 2 = 0 := by
    rw [fourPointSaddlePotentialGF_deriv_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [htau]), htau]; norm_num
  have hc1 : ∀ j : Fin 3, K_T j = Real.sqrt (2 * 2 * 1) * omegaVec 3 θ j := fun j ↦ by
    rw [omegaVec_three_eq (by rfl : θ 2 = 0),
      show Real.sqrt (2 * (2 : ℝ) * 1) = 2 by
        rw [show (2 * 2 * 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    fin_cases j <;> simp [K_T, θ, Real.cos_pi_div_four, Real.sin_pi_div_four] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨hsum₂, hnull₂, _, _, _, _⟩ := fourPoint_complex_kinematics
  have hjac : ∀ x : Fin 1 → ℂ, MvPolynomial.eval x (Matrix.of fun s t ↦
      MvPolynomial.pderiv t (dolanGoddardPoly B₂ k₂ (s.val + 1))).det ≠ 0 := fun x ↦ by
    let _ : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
    rw [Matrix.det_unique, Matrix.of_apply]
    change MvPolynomial.eval x (MvPolynomial.pderiv (0 : Fin 1) (dolanGoddardPoly B₂ k₂ 1)) ≠ 0
    rw [fourPoint_dolanGoddardPoly_eq]
    simp only [map_neg, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
      add_zero, MvPolynomial.pderiv_X_self, mul_one, MvPolynomial.eval_C, zero_add,
      neg_ne_zero]
    rw [show B₂ (k₂ 0) (k₂ 2) = 1 from fourPoint_complex_bilin 0 2]
    exact one_ne_zero (α := ℂ)
  have hbez := (card_reducedScatteringEq_le_factorial (r := 0) (two_ne_zero (α := ℂ))
    (minkowskiBilin_isSymm ℂ (Fin 2)) hsum₂ hnull₂ (fun x _ _ ↦ hjac x)).2
  have hbez1 : Nat.card {x : Fin 1 → ℂ //
      Function.Injective (Fin.cons (α := fun _ ↦ ℂ) 0 (Fin.snoc (α := fun _ ↦ ℂ) x 1)) ∧
      ∀ a : Fin 3, reducedScatteringEq B₂ k₂
        (Fin.cons (α := fun _ ↦ ℂ) 0 (Fin.snoc (α := fun _ ↦ ℂ) x 1)) a = 0} ≤ 1 := hbez
  exact ⟨fourPointTau_eq_neg_t_div_s (by norm_num), hcrit,
    (fourPointSaddlePotentialGF_crit_and_kIdentity (by norm_num)
      (by simp [Real.sin_pi_div_two]) (by norm_num) (by norm_num) hcrit).1,
    sixPoint_theta0_arctan_eq (by norm_num) (by norm_num)
      (show (0 : ℝ) ≤ θ 0 by simp only [θ, Matrix.cons_val_zero]; positivity)
      (show θ 0 < Real.pi / 2 by simp only [θ, Matrix.cons_val_zero]; linarith [Real.pi_pos])
      rfl hc1,
    sixPoint_theta1_arctan_eq (by norm_num) (by norm_num)
      (show (0 : ℝ) < θ 0 by simp only [θ, Matrix.cons_val_zero]; positivity)
      (show θ 0 < Real.pi / 2 by simp only [θ, Matrix.cons_val_zero]; linarith [Real.pi_pos])
      (show -(Real.pi / 2) < θ 1 by
        simp only [θ, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [Real.pi_pos])
      (show θ 1 < Real.pi / 2 by
        simp only [θ, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith [Real.pi_pos])
      rfl hc1,
    hjac, hbez1⟩

end JointWitnesses

end Papers.arxiv_2608_28311
