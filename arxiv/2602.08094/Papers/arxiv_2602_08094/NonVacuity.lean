module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin You, Juntian Zheng, Minchen Li,
   "Energy-Controllable Time Integration for Elastodynamic Contact", arXiv:2602.08094 (v1),
   https://arxiv.org/abs/2602.08094v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08094.ASearchCollision
public import Papers.arxiv_2602_08094.HigherOrder
public import Papers.arxiv_2602_08094.IPCBarrierCollision
public import Papers.arxiv_2602_08094.MethodExtensions
public import Papers.arxiv_2602_08094.OrderTwoConvergence

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Intended-Domain Joint Non-Vacuity Witnesses

Explicit joint instantiations demonstrating satisfiability of all hypotheses and conclusions across
non-degenerate systems from *Energy-Controllable Time Integration for Elastodynamic Contact*
(`arXiv:2602.08094v1`):

1. **2D anisotropic elastodynamic system** (`nonVac_elasticTwoDim_and_alg1`,
   `nonVac_stifflyAccurate_admissible`) on `EuclideanSpace ℝ (Fin 2)` with positive diagonal mass
   `M = diag(2, 3)`, strictly convex elastic potential `P(x) = (1/2) ⟪x, x⟫_ℝ`, Fenchel–Legendre
   duality, explicit/implicit Euler energy bounds, exact energy preservation by `alg1Step` inside
   `α ∈ (0, 1) ⊆ [0, 3/2]`, multi-particle spring momentum conservation, and `dirk2Tableau`
   positional admissibility.
2. **Nonlinear mathematical pendulum** `pendulumVecField (x, p) = (p / 2, -Real.sin x)` on
   `ℝ × ℝ` proving `LipschitzWith 1`, `ContDiff ℝ 2`, and `1`-Lipschitz Fréchet derivative,
   jointly satisfying `aSearch_orderOne_flowOfLipschitz_convergence`,
   `a1_orderOne_flowOfLipschitz_convergence`, `implicitMidpoint_decoupledSeq_orderTwo_convergence`,
   and `decoupledSeq_orderTwo_flowOfLipschitz_convergence` (on `dirk2Tableau`) with adaptive
   `aSearchAlpha`-driven `αSeq`.
3. **Linear stability & 1D barrier restitution** (`nonVac_stability_and_collisions`):
   `decoupled_linearlySymplectic dirk2Tableau`, `symplecticAdjoint_isSymplectic`,
   `aSearchLinearMatrix_stability_Icc`, `a1QuadStep_four_step_exact`,
   `aSearch1D_unitEnergy_four_step`, `ipc_nonpenetration_sublevel`, and `ipc_a1_four_step_exact`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_08094

open ButcherTableau NumericalAnalysis Filter
open scoped InnerProductSpace NNReal Topology

/-! ### 1. 2D Anisotropic Elastic Oscillator & Energy-Conserving A-search / Algorithm 1 -/

section ElasticTwoDimWitness

private def mass2DLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![2 * v 0, 3 * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring

private def invMass2DLM : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := WithLp.toLp 2 ![(1 / 2 : ℝ) * v 0, (1 / 3 : ℝ) * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring

/-- Positive diagonal mass operator `M = diag(2, 3)` on `EuclideanSpace ℝ (Fin 2)`. -/
def nonVacMass2D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mass2DLM.toContinuousLinearMap

/-- Inverse mass operator `M⁻¹ = diag(1/2, 1/3)` on `EuclideanSpace ℝ (Fin 2)`. -/
def nonVacInvMass2D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  invMass2DLM.toContinuousLinearMap

private lemma euclid2_add_ofLp (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (u + v).ofLp i = u.ofLp i + v.ofLp i := rfl

private lemma euclid2_sub_ofLp (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (u - v).ofLp i = u.ofLp i - v.ofLp i := rfl

private lemma euclid2_smul_ofLp (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (c • u).ofLp i = c * u.ofLp i := rfl

private lemma nonVacMass2D_ofLp_zero (v : EuclideanSpace ℝ (Fin 2)) :
    (nonVacMass2D v).ofLp 0 = 2 * v.ofLp 0 := rfl

private lemma nonVacMass2D_ofLp_one (v : EuclideanSpace ℝ (Fin 2)) :
    (nonVacMass2D v).ofLp 1 = 3 * v.ofLp 1 := rfl

private lemma nonVacInvMass2D_ofLp_zero (v : EuclideanSpace ℝ (Fin 2)) :
    (nonVacInvMass2D v).ofLp 0 = (1 / 2 : ℝ) * v.ofLp 0 := rfl

private lemma nonVacInvMass2D_ofLp_one (v : EuclideanSpace ℝ (Fin 2)) :
    (nonVacInvMass2D v).ofLp 1 = (1 / 3 : ℝ) * v.ofLp 1 := rfl

private lemma euclid2_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

private lemma nonVacMass2D_inner (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, nonVacMass2D v⟫_ℝ = 2 * u.ofLp 0 * v.ofLp 0 + 3 * u.ofLp 1 * v.ofLp 1 := by
  rw [euclid2_inner, nonVacMass2D_ofLp_zero, nonVacMass2D_ofLp_one]
  ring

private lemma nonVacInvMass2D_mass2D (u : EuclideanSpace ℝ (Fin 2)) :
    nonVacInvMass2D (nonVacMass2D u) = u := by
  ext i
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [nonVacInvMass2D_ofLp_zero, nonVacMass2D_ofLp_zero]; ring
  · rw [nonVacInvMass2D_ofLp_one, nonVacMass2D_ofLp_one]; ring

private lemma nonVacMass2D_invMass2D (u : EuclideanSpace ℝ (Fin 2)) :
    nonVacMass2D (nonVacInvMass2D u) = u := by
  ext i
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [nonVacMass2D_ofLp_zero, nonVacInvMass2D_ofLp_zero]; ring
  · rw [nonVacMass2D_ofLp_one, nonVacInvMass2D_ofLp_one]; ring

private lemma nonVacMass2D_sym (u w : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, nonVacMass2D w⟫_ℝ = ⟪nonVacMass2D u, w⟫_ℝ := by
  rw [nonVacMass2D_inner, euclid2_inner, nonVacMass2D_ofLp_zero, nonVacMass2D_ofLp_one]

private lemma nonVacMass2D_psd (u : EuclideanSpace ℝ (Fin 2)) : 0 ≤ ⟪u, nonVacMass2D u⟫_ℝ := by
  rw [nonVacMass2D_inner]
  nlinarith [sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1)]

private lemma quadPot_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ) (innerSL ℝ x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hsub : (fun k : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ⟪x + k, x + k⟫_ℝ - (1 / 2 : ℝ) * ⟪x, x⟫_ℝ - innerSL ℝ x k) =
      (fun k : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖k‖ ^ 2) := by
    ext k
    simp only [innerSL_apply_apply, inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_comm k x]
    ring
  rw [hsub, Asymptotics.isLittleO_iff]
  intro c hc
  refine Metric.eventually_nhds_iff.mpr ⟨2 * c, by positivity, fun y hy ↦ ?_⟩
  rw [dist_zero_right] at hy
  rw [Real.norm_of_nonneg (by positivity), sq]
  nlinarith [norm_nonneg y]

private lemma aSearchAlpha_root_of_bracket {a b c E_target : ℝ} (hc : 0 < c)
    (hlt : a < E_target) (hgt : E_target < a + b + c) :
    a + b * aSearchAlpha a b c E_target 0 (3 / 2) +
        c * (aSearchAlpha a b c E_target 0 (3 / 2)) ^ 2 = E_target ∧
      aSearchAlpha a b c E_target 0 (3 / 2) ∈ Set.Icc (0 : ℝ) (3 / 2) := by
  have hdisc : 0 ≤ b ^ 2 - 4 * c * (a - E_target) := by nlinarith
  set d := Real.sqrt (b ^ 2 - 4 * c * (a - E_target))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have hd2 : d ^ 2 = b ^ 2 - 4 * c * (a - E_target) := Real.sq_sqrt hdisc
  set r₁ := (-b + d) / (2 * c)
  set r₂ := (-b - d) / (2 * c)
  have hb_lt_d : |b| < d := by
    rw [← sq_lt_sq₀ (abs_nonneg b) hd_pos.le, sq_abs, hd2]; nlinarith
  have hr1_pos : 0 < r₁ := div_pos (by linarith [neg_le_abs b, le_abs_self b]) (by linarith)
  have hr2_neg : r₂ < 0 := div_neg_of_neg_of_pos (by linarith [neg_le_abs b]) (by linarith)
  have hsum_pos : 0 < b + 2 * c := by
    by_contra hle; push Not at hle
    have : d ^ 2 - (b + 2 * c) ^ 2 = -4 * c * (a + b + c - E_target) := by rw [hd2]; ring
    have hlt_sq : d ^ 2 < (b + 2 * c) ^ 2 := by nlinarith
    have hlt_neg : d < -(b + 2 * c) := by nlinarith
    nlinarith [mul_neg_of_neg_of_pos (by linarith : b + 2 * c < 0) (by linarith : 0 < c)]
  have hdsq_lt : d ^ 2 < (b + 2 * c) ^ 2 := by rw [hd2]; nlinarith
  have hd_lt : d < b + 2 * c := by nlinarith
  have hr1_lt_one : r₁ < 1 := by
    dsimp only [r₁]; rw [div_lt_one (by linarith)]; linarith
  have hcloser : |r₁ - 1| ≤ |r₂ - 1| := by
    rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  have hmem : (if |r₁ - 1| ≤ |r₂ - 1| then r₁ else r₂) ∈ Set.Icc (0 : ℝ) (3 / 2) := by
    rw [ite_eq_left_iff.mpr fun h ↦ (h hcloser).elim]
    exact ⟨hr1_pos.le, by linarith⟩
  exact ⟨aSearchAlpha_eq_of_root_mem hc hdisc hmem,
    aSearchAlpha_mem_Icc a b c E_target (by norm_num)⟩

/-- Joint intended-domain witness on the 2D anisotropic harmonic oscillator with `M = diag(2, 3)`,
potential `P(x) = (1/2) ⟪x, x⟫_ℝ`, initial state `x₀ = (1, 1), v₀ = (1, -1)`, and step `h = 1/2`:
verifies `separableHamiltonian_eq_legendre`, `explicitEuler_energy_ge_of_convex`,
`implicitEuler_energy_le_of_convex`, exact energy conservation by `alg1Step` (`alg1Step_energy_eq`),
and 2-particle spring momentum conservation (`aSearchVelStep_linearMomentum`). -/
theorem nonVac_elasticTwoDim_and_alg1 :
    let V := EuclideanSpace ℝ (Fin 2)
    let P : V → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, x⟫_ℝ
    let x₀ : V := WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)
    let v₀ : V := WithLp.toLp 2 (![1, -1] : Fin 2 → ℝ)
    let x₁ : V := WithLp.toLp 2 (![4 / 3, 6 / 13] : Fin 2 → ℝ)
    let E₀ := separableHamiltonian nonVacInvMass2D P (legendreTransformMap nonVacMass2D (x₀, v₀))
    let res := alg1Step nonVacMass2D nonVacInvMass2D P id (1 / 2) E₀ 0 (3 / 2) x₀ x₁
    E₀ = 7 / 2 ∧
      separableHamiltonian nonVacInvMass2D P (legendreTransformMap nonVacMass2D (res.1, res.2.1)) =
        E₀ ∧
      res.2.2 ∈ Set.Icc (0 : ℝ) (3 / 2) ∧
      (x₁ = x₀ + (1 / 2 : ℝ) • (v₀ - (1 / 2 : ℝ) • nonVacInvMass2D x₁)) ∧
      (let vExp := v₀ - (1 / 2 : ℝ) • nonVacInvMass2D x₀
      let xExp := x₀ + (1 / 2 : ℝ) • v₀
      E₀ ≤ separableHamiltonian nonVacInvMass2D P (legendreTransformMap nonVacMass2D (xExp, vExp)) ∧
        separableHamiltonian nonVacInvMass2D P
          (legendreTransformMap nonVacMass2D (x₁, v₀ - (1 / 2 : ℝ) • nonVacInvMass2D x₁)) ≤ E₀) ∧
      (∑ k : Fin 2, (![2, 3] : Fin 2 → ℝ) k •
        (aSearchVelStep (ContinuousLinearMap.pi fun k : Fin 2 ↦
          ((![2, 3] : Fin 2 → ℝ) k)⁻¹ • ContinuousLinearMap.proj k)
          (fun x : Fin 2 → ℝ ↦ ![x 0 - x 1, x 1 - x 0]) (1 / 2) res.2.2 ![1, 2] ![1, -1]
          ![4 / 3, 6 / 13]).2 k =
        ∑ k : Fin 2, (![2, 3] : Fin 2 → ℝ) k • (![1, -1] : Fin 2 → ℝ) k) := by
  intro V P x₀ v₀ x₁ E₀ res
  dsimp only [V] at P x₀ v₀ x₁ E₀ res ⊢
  have hE₀ : E₀ = 7 / 2 := by
    have hleg := (separableHamiltonian_eq_legendre nonVacMass2D nonVacInvMass2D P
      nonVacInvMass2D_mass2D nonVacMass2D_sym nonVacMass2D_psd x₀ v₀).1
    dsimp only [E₀]
    rw [hleg]
    dsimp only [P]
    rw [nonVacMass2D_inner, euclid2_inner]
    dsimp only [x₀, v₀]
    norm_num
  have hx₁ : x₁ = x₀ + (1 / 2 : ℝ) • (v₀ - (1 / 2 : ℝ) • nonVacInvMass2D x₁) := by
    ext i
    revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · simp only [euclid2_add_ofLp, euclid2_smul_ofLp, euclid2_sub_ofLp,
        nonVacInvMass2D_ofLp_zero]
      dsimp only [x₁, x₀, v₀]
      norm_num
    · simp only [euclid2_add_ofLp, euclid2_smul_ofLp, euclid2_sub_ofLp,
        nonVacInvMass2D_ofLp_one]
      dsimp only [x₁, x₀, v₀]
      norm_num
  have hconv : ConvexOn ℝ Set.univ P := by
    refine ⟨convex_univ, fun a _ b _ u v hu hv huv ↦ ?_⟩
    have hsq : ∀ z : EuclideanSpace ℝ (Fin 2), ⟪z, z⟫_ℝ = ‖z‖ ^ 2 :=
      fun z ↦ real_inner_self_eq_norm_sq z
    simp only [P, hsq, smul_eq_mul]
    have hle : ‖u • a + v • b‖ ^ 2 ≤ u * ‖a‖ ^ 2 + v * ‖b‖ ^ 2 := by
      have hn : ‖u • a + v • b‖ ≤ u * ‖a‖ + v * ‖b‖ :=
        (norm_add_le _ _).trans (by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu,
            abs_of_nonneg hv])
      have hdiff : u * ‖a‖ ^ 2 + v * ‖b‖ ^ 2 - (u * ‖a‖ + v * ‖b‖) ^ 2 =
          u * v * (‖a‖ - ‖b‖) ^ 2 := by
        calc u * ‖a‖ ^ 2 + v * ‖b‖ ^ 2 - (u * ‖a‖ + v * ‖b‖) ^ 2
            = (u + v) * (u * ‖a‖ ^ 2 + v * ‖b‖ ^ 2) - (u * ‖a‖ + v * ‖b‖) ^ 2 := by
              rw [huv, one_mul]
          _ = u * v * (‖a‖ - ‖b‖) ^ 2 := by ring
      nlinarith [norm_nonneg (u • a + v • b), mul_nonneg (mul_nonneg hu hv) (sq_nonneg (‖a‖ - ‖b‖))]
    linarith
  have hExp := explicitEuler_energy_ge_of_convex nonVacMass2D nonVacInvMass2D P id hconv
    nonVacMass2D_sym nonVacMass2D_psd nonVacMass2D_invMass2D nonVacInvMass2D_mass2D (1 / 2) x₀ v₀
    (quadPot_hasFDerivAt x₀)
  have hImp := implicitEuler_energy_le_of_convex nonVacMass2D nonVacInvMass2D P id hconv
    nonVacMass2D_sym nonVacMass2D_psd nonVacMass2D_invMass2D nonVacInvMass2D_mass2D (1 / 2) x₀ v₀
    x₁ (v₀ - (1 / 2 : ℝ) • nonVacInvMass2D x₁) hx₁ rfl (quadPot_hasFDerivAt x₁)
  obtain ⟨_, hH_eq⟩ := alg1Step_energy_eq nonVacMass2D nonVacInvMass2D P id nonVacMass2D_sym
    nonVacInvMass2D_mass2D (by norm_num) E₀ 0 (3 / 2) x₀ v₀ x₁ hx₁
  set w₁ := v₀ - (1 / 2 : ℝ) • nonVacInvMass2D x₁
  set dv := (1 / 2 : ℝ) • nonVacInvMass2D (x₀ - x₁)
  set a := P x₁ + (1 / 2 : ℝ) * ⟪w₁, nonVacMass2D w₁⟫_ℝ
  set b := -⟪w₁, nonVacMass2D dv⟫_ℝ
  set c := (1 / 2 : ℝ) * ⟪dv, nonVacMass2D dv⟫_ℝ
  have hw₁_eq : (1 / (1 / 2 : ℝ)) • (x₁ - x₀) = w₁ := by
    rw [hx₁, add_sub_cancel_left, smul_smul]; norm_num
  have hres_alpha : res.2.2 = aSearchAlpha a b c E₀ 0 (3 / 2) := by
    dsimp only [res]
    rw [alg1Step_def]
    dsimp only
    rw [hw₁_eq]
    rfl
  have ha_lt : a < E₀ := by
    have ha_val : a = 124 / 39 := by
      dsimp only [a, P]
      rw [euclid2_inner, nonVacMass2D_inner]
      simp only [w₁, euclid2_sub_ofLp, euclid2_smul_ofLp, nonVacInvMass2D_ofLp_zero,
        nonVacInvMass2D_ofLp_one]
      dsimp only [x₁, v₀]
      norm_num
    linarith [hE₀, ha_val]
  have habc_gt : E₀ < a + b + c := by
    have habc_eq : a + b + c = P x₁ + (1 / 2 : ℝ) * ⟪w₁ - dv, nonVacMass2D (w₁ - dv)⟫_ℝ := by
      dsimp only [a, b, c]
      simp only [map_sub, inner_sub_left, inner_sub_right]
      have hsym := nonVacMass2D_sym w₁ dv
      have hcomm : ⟪dv, nonVacMass2D w₁⟫_ℝ = ⟪w₁, nonVacMass2D dv⟫_ℝ := by
        rw [real_inner_comm, hsym]
      linarith
    have habc_val : a + b + c = 87599 / 24336 := by
      rw [habc_eq]
      dsimp only [P]
      rw [euclid2_inner, nonVacMass2D_inner]
      simp only [w₁, dv, euclid2_sub_ofLp, euclid2_smul_ofLp, nonVacInvMass2D_ofLp_zero,
        nonVacInvMass2D_ofLp_one]
      dsimp only [x₀, x₁, v₀]
      norm_num
    linarith [hE₀, habc_val]
  have hc_pos : 0 < c := by
    have hc_val : c = (1 / 2 : ℝ) * (2 * ((1 / 2 : ℝ) * ((1 / 2 : ℝ) * (1 - 4 / 3))) ^ 2 +
        3 * ((1 / 2 : ℝ) * ((1 / 3 : ℝ) * (1 - 6 / 13))) ^ 2) := by
      dsimp only [c]
      rw [nonVacMass2D_inner]
      simp only [dv, euclid2_smul_ofLp, euclid2_sub_ofLp, nonVacInvMass2D_ofLp_zero,
        nonVacInvMass2D_ofLp_one]
      dsimp only [x₀, x₁]
      norm_num
    rw [hc_val]; norm_num
  obtain ⟨hquad_eq, halpha_mem⟩ := aSearchAlpha_root_of_bracket hc_pos ha_lt habc_gt
  have hmom := aSearchVelStep_linearMomentum (E := ℝ) ![2, 3]
    (fun k ↦ by fin_cases k <;> norm_num) (fun x : Fin 2 → ℝ ↦ ![x 0 - x 1, x 1 - x 0])
    (fun x ↦ by simp [Fin.sum_univ_two]) (1 / 2) res.2.2 ![1, 2] ![1, -1] ![4 / 3, 6 / 13]
  refine ⟨hE₀, ?_, ?_, hx₁, ⟨hExp, hImp⟩, hmom⟩
  · rw [hH_eq]
    rwa [hres_alpha]
  · rw [hres_alpha]; exact halpha_mem

/-- Joint witness for `stifflyAccurate_pos_mem_admissible` (`dirk2Tableau` preserving the
half-space admissibility constraint `{x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0}`) on a non-zero
2-stage trajectory. -/
theorem nonVac_stifflyAccurate_admissible :
    let V := EuclideanSpace ℝ (Fin 2)
    let C : Set V := {x | 0 ≤ x 0}
    let F : V × V → V × V := fun z ↦ (z.2, 0)
    let Y : Fin 2 → V × V := fun i ↦
      if i = 0 then
        (WithLp.toLp 2 (![dirk2Nu, 2] : Fin 2 → ℝ), WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
      else
        (WithLp.toLp 2 (![1, 2] : Fin 2 → ℝ), WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
    let z₀ : V × V :=
      (WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ), WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ))
    dirk2Tableau.IsStageSolution F 1 z₀ Y ∧
      (∀ i : Fin 2, (Y i).1 ∈ C) ∧
      (dirk2Tableau.stageOut F 1 z₀ Y).1 ∈ C := by
  intro V C F Y z₀
  dsimp only [V] at C F Y z₀ ⊢
  have hY : dirk2Tableau.IsStageSolution F 1 z₀ Y := by
    rw [isStageSolution_iff_forall]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · refine Prod.ext ?_ ?_
      · ext k
        revert k
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · simp only [Fin.sum_univ_two, Fin.isValue, dirk2Tableau_matrix_zero_zero,
            dirk2Tableau_matrix_zero_one, one_smul, zero_smul, add_zero, Prod.fst_add,
            F, Y, z₀, ↓reduceIte, one_ne_zero, euclid2_add_ofLp]
          change (0 : ℝ) + dirk2Nu * 1 = dirk2Nu
          ring
        · simp only [Fin.sum_univ_two, Fin.isValue, dirk2Tableau_matrix_zero_zero,
            dirk2Tableau_matrix_zero_one, one_smul, zero_smul, add_zero, Prod.fst_add,
            F, Y, z₀, ↓reduceIte, one_ne_zero, euclid2_add_ofLp]
          change (2 : ℝ) + dirk2Nu * 0 = 2
          ring
      · simp [Fin.sum_univ_two, F, Y, z₀]
    · refine Prod.ext ?_ ?_
      · ext k
        revert k
        refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
        · simp only [Fin.sum_univ_two, Fin.isValue, dirk2Tableau_matrix_one_zero,
            dirk2Tableau_matrix_one_one, one_smul, Prod.fst_add, F, Y, z₀, ↓reduceIte,
            one_ne_zero, euclid2_add_ofLp]
          change (0 : ℝ) + ((1 - dirk2Nu) * 1 + dirk2Nu * 1) = 1
          ring
        · simp only [Fin.sum_univ_two, Fin.isValue, dirk2Tableau_matrix_one_zero,
            dirk2Tableau_matrix_one_one, one_smul, Prod.fst_add, F, Y, z₀, ↓reduceIte,
            one_ne_zero, euclid2_add_ofLp]
          change (2 : ℝ) + ((1 - dirk2Nu) * 0 + dirk2Nu * 0) = 2
          ring
      · simp [Fin.sum_univ_two, F, Y, z₀]
  have hC : ∀ i : Fin 2, (Y i).1 ∈ C := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · change (0 : ℝ) ≤ dirk2Nu
      exact dirk2Nu_pos.le
    · change (0 : ℝ) ≤ 1
      norm_num
  exact ⟨hY, hC, stifflyAccurate_pos_mem_admissible dirk2Tableau_isStifflyAccurate C F 1 z₀ Y hY hC⟩

end ElasticTwoDimWitness

/-! ### 2. Nonlinear Pendulum Global O(h) and O(h²) Convergence Witness -/

section PendulumConvergenceWitness

/-- Hamiltonian vector field `(x, p) ↦ (p / 2, -sin x)` of the nonlinear mathematical pendulum
with mass `m = 2` and potential `P(x) = 1 - cos x` on `ℝ × ℝ`. -/
def pendulumVecField (z : ℝ × ℝ) : ℝ × ℝ := (z.2 / 2, -Real.sin z.1)

/-- The nonlinear mathematical pendulum vector field is `1`-Lipschitz on `ℝ × ℝ`. -/
lemma pendulumVecField_lipschitz : LipschitzWith 1 pendulumVecField := by
  rw [lipschitzWith_iff_norm_sub_le]
  intro u v
  rw [Prod.norm_def, Prod.norm_def, NNReal.coe_one, one_mul]
  refine max_le ?_ ?_
  · have h1 : |u.2 / 2 - v.2 / 2| = (1 / 2 : ℝ) * |u.2 - v.2| := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    have h2 : |u.2 / 2 - v.2 / 2| ≤ |u.2 - v.2| := by rw [h1]; linarith [abs_nonneg (u.2 - v.2)]
    exact h2.trans (le_max_right _ _)
  · have hsin : ‖-Real.sin u.1 - -Real.sin v.1‖ ≤ (1 : NNReal) * ‖u.1 - v.1‖ := by
      rw [show -Real.sin u.1 - -Real.sin v.1 = -(Real.sin u.1 - Real.sin v.1) by ring, norm_neg]
      exact Real.lipschitzWith_sin.norm_sub_le u.1 v.1
    simp only [NNReal.coe_one, one_mul, Real.norm_eq_abs] at hsin ⊢
    exact hsin.trans (le_max_left _ _)

private lemma pendulumVecField_contDiff : ContDiff ℝ 2 pendulumVecField := by
  refine ContDiff.prodMk ?_ ?_
  · exact contDiff_snd.div_const 2
  · exact (Real.contDiff_sin.comp contDiff_fst).neg

private lemma pendulumVecField_hasFDerivAt (u : ℝ × ℝ) :
    HasFDerivAt pendulumVecField
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (0, -Real.cos u.1) +
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1, 0)) u := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ ↦ z.2 / 2)
      ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
    have hfun : (fun z : ℝ × ℝ ↦ z.2 / 2) =
        fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * (ContinuousLinearMap.snd ℝ ℝ ℝ z) := by
      ext z; change z.2 / 2 = (1 / 2 : ℝ) * z.2; ring
    rw [hfun]
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := u)).const_smul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun z : ℝ × ℝ ↦ -Real.sin z.1)
      ((-Real.cos u.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) u := by
    have hs := ((Real.hasDerivAt_sin u.1).comp_hasFDerivAt u
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).neg
    have hfun : (fun z : ℝ × ℝ ↦ -Real.sin z.1) = -(Real.sin ∘ Prod.fst) := rfl
    rw [hfun]
    simpa [smul_smul] using hs
  have hpair := h1.prodMk h2
  refine hpair.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hfst : ContinuousLinearMap.fst ℝ ℝ ℝ w = w.1 := rfl
  have hsnd : ContinuousLinearMap.snd ℝ ℝ ℝ w = w.2 := rfl
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, Prod.smul_mk, hfst, hsnd]
  refine Prod.ext ?_ ?_ <;> dsimp <;> ring

private lemma pendulumVecField_fderiv_lipschitz (u v : ℝ × ℝ) :
    ‖fderiv ℝ pendulumVecField u - fderiv ℝ pendulumVecField v‖ ≤ 1 * ‖u - v‖ := by
  rw [(pendulumVecField_hasFDerivAt u).fderiv, (pendulumVecField_hasFDerivAt v).fderiv, one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  have heq : ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((0 : ℝ), -Real.cos u.1) +
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((1 : ℝ), (0 : ℝ)) -
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight ((0 : ℝ), -Real.cos v.1) +
        ((1 / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((1 : ℝ), (0 : ℝ)))) w =
      (0, w.1 * (Real.cos v.1 - Real.cos u.1)) := by
    have hfst : ContinuousLinearMap.fst ℝ ℝ ℝ w = w.1 := rfl
    have hsnd : ContinuousLinearMap.snd ℝ ℝ ℝ w = w.2 := rfl
    simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul, Prod.smul_mk, hfst, hsnd]
    refine Prod.ext ?_ ?_ <;> dsimp <;> ring
  rw [heq, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs, abs_mul]
  have hcos : |Real.cos v.1 - Real.cos u.1| ≤ |v.1 - u.1| := by
    simpa [Real.norm_eq_abs] using Real.lipschitzWith_cos.norm_sub_le v.1 u.1
  have hvu : |v.1 - u.1| = |u.1 - v.1| := abs_sub_comm v.1 u.1
  have hw1 : |w.1| ≤ ‖w‖ := norm_fst_le w
  have huv1 : |u.1 - v.1| ≤ ‖u - v‖ := norm_fst_le (u - v)
  calc |w.1| * |Real.cos v.1 - Real.cos u.1|
      ≤ ‖w‖ * |u.1 - v.1| := mul_le_mul hw1 (hvu ▸ hcos) (abs_nonneg _) (norm_nonneg w)
    _ ≤ ‖w‖ * ‖u - v‖ := mul_le_mul_of_nonneg_left huv1 (norm_nonneg w)
    _ = ‖u - v‖ * ‖w‖ := mul_comm _ _

private lemma dirk2Tableau_norms : dirk2Tableau.weightNorm = 1 ∧ dirk2Tableau.rowSumNorm = 1 := by
  have hnu0 : 0 ≤ dirk2Nu := dirk2Nu_pos.le
  have hnu1 : 0 ≤ 1 - dirk2Nu := by linarith [dirk2Nu_lt_one_third]
  have hw : dirk2Tableau.weightNorm = 1 := by
    rw [weightNorm_def, Fin.sum_univ_two]
    simp only [Fin.isValue, dirk2Tableau_weights_zero, dirk2Tableau_weights_one,
      abs_of_nonneg hnu1, abs_of_nonneg hnu0]
    ring
  have hr : dirk2Tableau.rowSumNorm = 1 := by
    rw [ButcherTableau.rowSumNorm_def]
    have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ∑ j : Fin 2, ‖dirk2Tableau.matrix i j‖₊) = 1 := by
      refine le_antisymm (Finset.sup_le (Fin.forall_fin_two.mpr ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩)) ?_
      · simp only [Fin.sum_univ_two, dirk2Tableau_matrix_zero_zero,
          dirk2Tableau_matrix_zero_one, nnNorm_zero, add_zero]
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg hnu0, NNReal.coe_one]
        linarith [dirk2Nu_lt_one_third]
      · simp only [Fin.sum_univ_two, dirk2Tableau_matrix_one_zero,
          dirk2Tableau_matrix_one_one]
        rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_nnNorm, coe_nnNorm,
          Real.norm_of_nonneg hnu1, Real.norm_of_nonneg hnu0, NNReal.coe_one]
        linarith
      · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (1 : Fin 2)))
        simp only [Fin.sum_univ_two, dirk2Tableau_matrix_one_zero,
          dirk2Tableau_matrix_one_one]
        rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_nnNorm, coe_nnNorm,
          Real.norm_of_nonneg hnu1, Real.norm_of_nonneg hnu0, NNReal.coe_one]
        linarith
    rw [hsup, NNReal.coe_one]
  exact ⟨hw, hr⟩

/-- Joint intended-domain non-vacuity witness for **all four** global continuous-time ODE
convergence theorems (`aSearch_orderOne_flowOfLipschitz_convergence`,
`a1_orderOne_flowOfLipschitz_convergence`, `implicitMidpoint_decoupledSeq_orderTwo_convergence`,
and `decoupledSeq_orderTwo_flowOfLipschitz_convergence` on `dirk2Tableau`) applied to the
nonlinear mathematical pendulum `pendulumVecField (x, p) = (p / 2, -Real.sin x)` starting at
`(x₀, p₀) = (1, 1)` with an adaptive `aSearchAlpha`-driven parameter sequence `αSeq` inside
`[0, 3/2]`. -/
theorem nonVac_pendulum_convergence :
    let hv := pendulumVecField_lipschitz
    let hf_lip : ∀ u v : ℝ × ℝ,
        ‖pendulumVecField u - pendulumVecField v‖ ≤ (1 : NNReal) * ‖u - v‖ :=
      fun u v ↦ hv.norm_sub_le u v
    let hθ : (1 / 2 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by norm_num
    let u₀ : ℝ × ℝ := (1, 1)
    let x₀ : ℝ × ℝ := (1, 1)
    let αSeq : ℕ → ℝ × ℝ → ℝ := fun _ u ↦
      aSearchAlpha (1 - Real.cos u.1 + (1 / 4 : ℝ) * u.2 ^ 2) 0 1 (1 / 2) 0 (3 / 2)
    pendulumVecField u₀ ≠ 0 ∧
      (∃ M₁ C_as C_a1 C_mid C_dirk : ℝ, 0 ≤ C_as ∧ 0 ≤ C_a1 ∧ 0 ≤ C_mid ∧ 0 ≤ C_dirk ∧
        (let Φ := rkFlow backwardEulerTableau hf_lip (1 : NNReal).coe_nonneg hθ
        let ΦStar := rkFlow forwardEulerTableau hf_lip (1 : NNReal).coe_nonneg hθ
        let Λd := (1 + 2 * max |(0 : ℝ)| |(3 / 2 : ℝ)|) * ((1 : NNReal) / (1 - (1 / 2 : ℝ)))
        ‖decoupledSeq Φ ΦStar αSeq (1 / 4) u₀ 4 -
            TauCeti.flowOfLipschitz pendulumVecField hv ((4 : ℕ) * (1 / 4 : ℝ)) x₀‖ ≤
          Real.exp (Λd * ((4 : ℕ) * (1 / 4 : ℝ))) * ‖u₀ - x₀‖ +
            C_as * (1 / 4) * gronwallEnvelope Λd ((4 : ℕ) * (1 / 4 : ℝ))) ∧
        (let Φ := rkFlow backwardEulerTableau hf_lip (1 : NNReal).coe_nonneg hθ
        let ΦStar := rkFlow forwardEulerTableau hf_lip (1 : NNReal).coe_nonneg hθ
        let Λd := 3 * ((1 : NNReal) / (1 - (1 / 2 : ℝ)))
        ‖(fun w ↦ decoupledStep 1 (Φ (1 / 4) w) (ΦStar (1 / 4) w))^[4] u₀ -
            TauCeti.flowOfLipschitz pendulumVecField hv ((4 : ℕ) * (1 / 4 : ℝ)) x₀‖ ≤
          Real.exp (Λd * ((4 : ℕ) * (1 / 4 : ℝ))) * ‖u₀ - x₀‖ +
            C_a1 * (1 / 4) * gronwallEnvelope Λd ((4 : ℕ) * (1 / 4 : ℝ))) ∧
        (let Φ := rkFlow implicitMidpointTableau hf_lip (1 : NNReal).coe_nonneg hθ
        let ΦStar := rkFlow implicitMidpointTableau.symmAdjoint hf_lip (1 : NNReal).coe_nonneg hθ
        let Λd := (1 + 2 * max |(0 : ℝ)| |(3 / 2 : ℝ)|) * ((1 : NNReal) / (1 - (1 / 2 : ℝ)))
        ‖decoupledSeq Φ ΦStar αSeq (1 / 4) u₀ 4 -
            TauCeti.flowOfLipschitz pendulumVecField hv ((4 : ℕ) * (1 / 4 : ℝ)) x₀‖ ≤
          Real.exp (Λd * ((4 : ℕ) * (1 / 4 : ℝ))) * ‖u₀ - x₀‖ +
            C_mid * (1 / 4) ^ 2 * gronwallEnvelope Λd ((4 : ℕ) * (1 / 4 : ℝ))) ∧
        (let Φ := rkFlow dirk2Tableau hf_lip (1 : NNReal).coe_nonneg hθ
        let ΦStar := rkFlow dirk2Tableau.symmAdjoint hf_lip (1 : NNReal).coe_nonneg hθ
        let Λd := (1 + 2 * max |(0 : ℝ)| |(3 / 2 : ℝ)|) *
          (dirk2Tableau.weightNorm * (1 : NNReal) / (1 - (1 / 2 : ℝ)))
        ‖decoupledSeq Φ ΦStar αSeq (1 / 4) u₀ 4 -
            TauCeti.flowOfLipschitz pendulumVecField hv ((4 : ℕ) * (1 / 4 : ℝ)) x₀‖ ≤
          Real.exp (Λd * ((4 : ℕ) * (1 / 4 : ℝ))) * ‖u₀ - x₀‖ +
            C_dirk * (1 / 4) ^ 2 * gronwallEnvelope Λd ((4 : ℕ) * (1 / 4 : ℝ))) ∧
        (0 ≤ M₁)) := by
  intro hv hf_lip hθ u₀ x₀ αSeq
  have hne : pendulumVecField u₀ ≠ 0 := by
    intro h0
    have hfst := congrArg Prod.fst h0
    simp [pendulumVecField, u₀] at hfst
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hv.continuous.comp ((TauCeti.flowOfLipschitz pendulumVecField hv).continuous
      continuous_id continuous_const)).continuousOn :
      ContinuousOn (fun t ↦ pendulumVecField (TauCeti.flowOfLipschitz pendulumVecField hv t x₀))
        (Set.Icc 0 1))
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 ⟨le_rfl, zero_le_one⟩)
  have hα_mem : ∀ (u : ℝ × ℝ), αSeq 0 u ∈ Set.Icc (0 : ℝ) (3 / 2) := fun u ↦
    aSearchAlpha_mem_Icc _ _ _ _ (by norm_num)
  have hh : (1 / 4 : ℝ) ∈ Set.Ioc 0 (1 / 4 : ℝ) := ⟨by norm_num, le_rfl⟩
  have hnT : ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) ≤ 1 := by norm_num
  have h_as := aSearch_orderOne_flowOfLipschitz_convergence hv αSeq u₀ x₀ hθ
    (by norm_num : (1 / 4 : ℝ) * (1 : NNReal) ≤ 1 / 2) hM₁ (fun m _ ↦ hα_mem _) hh hnT
  have h_a1 := a1_orderOne_flowOfLipschitz_convergence hv u₀ x₀ hθ
    (by norm_num : (1 / 4 : ℝ) * (1 : NNReal) ≤ 1 / 2) hM₁ hh hnT
  obtain ⟨C_mid, hCmid_nn, h_mid⟩ := implicitMidpoint_decoupledSeq_orderTwo_convergence hv
    pendulumVecField_contDiff αSeq u₀ x₀ hθ
    (by norm_num : (1 / 4 : ℝ) / 2 * (1 : NNReal) ≤ 1 / 2) (fun m _ ↦ hα_mem _) hh hnT
  obtain ⟨hw, hr⟩ := dirk2Tableau_norms
  have hh0_dirk : (1 / 4 : ℝ) * (dirk2Tableau.weightNorm + dirk2Tableau.rowSumNorm) *
      (1 : NNReal) ≤ 1 / 2 := by
    rw [hw, hr]; norm_num
  obtain ⟨C_dirk, hCdirk_nn, h_dirk⟩ := decoupledSeq_orderTwo_flowOfLipschitz_convergence
    dirk2Tableau hv pendulumVecField_contDiff αSeq u₀ x₀ pendulumVecField_fderiv_lipschitz
    zero_le_one dirk2Tableau_isNodeConsistent dirk2Tableau_isOrderTwo hθ hh0_dirk
    (fun m _ ↦ hα_mem _) hh hnT
  set C_as := max |(0 : ℝ)| |(3 / 2 : ℝ)| * ((1 : NNReal) * M₁) +
    (1 + max |(0 : ℝ)| |(3 / 2 : ℝ)|) * ((1 / (1 - (1 / 2 : ℝ)) + 1) * (1 : NNReal) * M₁)
  set C_a1 := ((1 : NNReal) : ℝ) * M₁ + 2 * ((1 / (1 - (1 / 2 : ℝ)) + 1) * (1 : NNReal) * M₁)
  have hCas_nn : 0 ≤ C_as := by positivity
  have hCa1_nn : 0 ≤ C_a1 := by positivity
  exact ⟨hne, M₁, C_as, C_a1, C_mid, C_dirk, hCas_nn, hCa1_nn, hCmid_nn, hCdirk_nn, h_as, h_a1,
    h_mid, h_dirk, hM₁_nn⟩

end PendulumConvergenceWitness

/-! ### 3. Linear Stability, Higher-Order Tableaus, and 1D Collision Witnesses -/

section StabilityAndCollisionWitness

/-- Joint witness instantiating `decoupled_linearlySymplectic dirk2Tableau`,
`symplecticAdjoint_isSymplectic dirk2Tableau`, `aSearchLinearMatrix_stability_Icc`,
`a1QuadStep_four_step_exact`, `aSearch1D_unitEnergy_four_step`, `ipc_nonpenetration_sublevel`, and
`ipc_a1_four_step_exact` on concrete non-degenerate parameters. -/
theorem nonVac_stability_and_collisions :
    (IsLinearlySymplecticMatrix (decoupledHarmonicMatrix dirk2Tableau 1) ∧
      (⟨dirk2Tableau, symplecticAdjoint dirk2Tableau⟩ : PartitionedButcherTableau 2).IsSymplectic ∧
      (aSearchLinearMatrix 1 3 2 (1 / 2)).trace ^ 2 -
        4 * (aSearchLinearMatrix 1 3 2 (1 / 2)).det < 0 ∧
      IsStablySymplecticMatrix (aSearchLinearMatrix 1 3 2 1)) ∧
    (let s₁ := a1QuadStep (4 ^ 2) (1 ^ 2 * 4 ^ 2) 1 ((1 / 2 : ℝ) * 1) (-1)
      let s₂ := a1QuadStep (4 ^ 2) (1 ^ 2 * 4 ^ 2) 1 s₁.1 s₁.2
      let s₃ := a1QuadStep (4 ^ 2) (1 ^ 2 * 4 ^ 2) 1 s₂.1 s₂.2
      let s₄ := a1QuadStep (4 ^ 2) (1 ^ 2 * 4 ^ 2) 1 s₃.1 s₃.2
      (s₁.1 < 0 ∧ s₂.1 < 0 ∧ s₃.1 < 0 ∧ 0 < s₄.1) ∧
        (1 / 2 : ℝ) * s₂.2 ^ 2 < 1 / 2 ∧ (1 / 2 : ℝ) * s₃.2 ^ 2 < 1 / 2) ∧
    (Tendsto (fun ω : ℝ ↦
        let step := aSearch1DQuadStep (ω ^ 2) (1 ^ 2 * ω ^ 2) 1 (1 / 2) 0 (3 / 2)
        let s₁ := step ((1 / 2 : ℝ) * 1) (-1)
        let s₂ := step s₁.1 s₁.2
        let s₃ := step s₂.1 s₂.2
        (step s₃.1 s₃.2).2) atTop (𝓝 1)) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ x₁ : ℝ, 0 < x₁ →
      ((1 / 2 : ℝ) * 2 * ((x₁ - (1 / 2 : ℝ)) / 1) ^ 2 + ipcBarrier 1 1 x₁ ≤
        (1 / 2 : ℝ) * 2 * (((1 / 2 : ℝ) - (1 / 2 : ℝ)) / 1) ^ 2 + ipcBarrier 1 1 (1 / 2)) →
      δ ≤ x₁) ∧
    (∃ x₁ x₂ x₃ x₄ v₂ v₃ v₄ : ℝ → ℝ,
      Tendsto x₁ atTop (𝓝 1) ∧ Tendsto x₂ atTop (𝓝 1) ∧ Tendsto x₃ atTop (𝓝 1) ∧
        Tendsto (fun h ↦ x₄ h / h) atTop (𝓝 (1 - (1 / 2 : ℝ))) ∧
        Tendsto v₂ atTop (𝓝 (-(1 / 2 : ℝ))) ∧ Tendsto v₃ atTop (𝓝 (1 - (1 / 2 : ℝ))) ∧
        Tendsto v₄ atTop (𝓝 1)) := by
  have hdet1 : (dirk2Tableau.stabilityPencil (Complex.I * 1)).det ≠ 0 := by
    rw [det_dirk2Tableau_stabilityPencil]
    apply pow_ne_zero 2
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hdet2 : (dirk2Tableau.symmAdjoint.stabilityPencil (Complex.I * 1)).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    have hnum : (dirk2Tableau.symmAdjoint.stabilityPencil (Complex.I * 1)) 0 0 *
        (dirk2Tableau.symmAdjoint.stabilityPencil (Complex.I * 1)) 1 1 -
        (dirk2Tableau.symmAdjoint.stabilityPencil (Complex.I * 1)) 0 1 *
        (dirk2Tableau.symmAdjoint.stabilityPencil (Complex.I * 1)) 1 0 =
        1 - (((1 - 2 * dirk2Nu : ℝ) : ℂ)) * Complex.I := by
      simp [stabilityPencil_apply]
      ring
    rw [hnum]
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hsymp := decoupled_linearlySymplectic dirk2Tableau hdet1 hdet2
  have hw_ne : ∀ i : Fin 2, dirk2Tableau.weights i ≠ 0 :=
    Fin.forall_fin_two.mpr
      ⟨by rw [dirk2Tableau_weights_zero]; linarith [dirk2Nu_lt_one_third],
       by rw [dirk2Tableau_weights_one]; exact dirk2Nu_ne_zero⟩
  have hprk := (symplecticAdjoint_isSymplectic hw_ne).1
  have hstab := aSearchLinearMatrix_stability_Icc (h := 1) (k := 3) (m := 2) (by norm_num)
    (by norm_num)
  have hdisc := (hstab.1 (1 / 2) (by norm_num)).2 one_ne_zero
  have ha1 := (a1QuadStep_four_step_exact (h := 1) (β := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)).1 4 (by norm_num) (by norm_num)
  have has := (aSearch1D_unitEnergy_four_step (h := 1) (β := 1 / 2) (α_max := 3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.2.2
  have hipc := ipc_nonpenetration_sublevel (κ := 1) (dHat := 1) (m := 2) (h := 1) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨x₁, _, x₂, v₂, x₃, v₃, x₄, v₄, _, hx₁, hx₂, hx₃, hx₄, hv₂, hv₃, hv₄⟩ :=
    ipc_a1_four_step_exact (κ := 1) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨hsymp.1, hprk, hdisc, hstab.2.2.2.2⟩, ha1, has, hipc,
    ⟨x₁, x₂, x₃, x₄, v₂, v₃, v₄, hx₁, hx₂, hx₃, hx₄, hv₂, hv₃, hv₄⟩⟩

end StabilityAndCollisionWitness

end Papers.arxiv_2602_08094
