module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspar Robert, Gianluca Bianchin, "Direct
   Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback",
   arXiv:2608.08979, https://arxiv.org/abs/2608.08979. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_08979/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2608_08979.Appendix
public import Papers.arxiv_2608_08979.ProblemFormulation
public import TauCeti.Probability.Independence.DisjointBlocks

import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.InfinitePi

/-!
# Online Two-Point Direct Search for Time-Varying Optimization

Formalization of Algorithm 2.1 and Section 3.1
(Theorem 3.1, `\eqref{eq:two_point_main_bound}`,
`\eqref{eq:two_point_main_cor}`, and specializations) of
*Direct Search Methods for Online Nonconvex Optimization Under Inexact Bandit Feedback*
(`arXiv:2608.08979`):

* Recursive rollout of the online two-point direct-search iterates `u_t` for both deterministic
  oracles and trajectory-dependent random oracles (Remark 4.6).
* Canonical infinite-product Gaussian direction space `canonicalSearchMeasure`.
* `L^2` moment bounds and integrability of `Φ_t(u_t)` and `‖∇Φ_t(u_t)‖`.
* General trajectory-dependent stationarity theorem (`two_point_tv_inexact_trajectory_bound`
  and `two_point_tv_inexact_trajectory_min`), uniform oracle-error theorem
  (Theorem 3.1), and the three specializations (no temporal
  drift, exact oracle, static exact).

## Main declarations

* `Papers.arxiv_2608_08979.twoPointDSEven`,
  `Papers.arxiv_2608_08979.twoPointDSIterate`: iterates of Algorithm 2.1.
* `Papers.arxiv_2608_08979.canonicalSearchMeasure`: canonical i.i.d. product law for `v_k`.
* `Papers.arxiv_2608_08979.two_point_tv_inexact_trajectory_bound`,
  `Papers.arxiv_2608_08979.two_point_tv_inexact_trajectory_min`: trajectory-dependent
  stationarity guarantees.
* `Papers.arxiv_2608_08979.two_point_tv_inexact_bound`,
  `Papers.arxiv_2608_08979.two_point_tv_inexact_min`: Theorem 3.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2608_08979

/-! ### Online Two-Point Direct Search Iterates (Algorithm 2.1) -/

section AlgorithmDef

variable {Ω : Type*} {p : ℕ}

/-- Even-step accepted iterate `u_{2k}` of the online two-point direct-search method, supporting
trajectory-dependent oracles `Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ`. -/
def twoPointDSEven (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) : ℕ → Ω → EuclideanSpace ℝ (Fin p)
  | 0 => fun _ ↦ u₀
  | k + 1 => fun ω ↦
      let uk := twoPointDSEven Φtilde u₀ δ v k ω
      let uplus := uk + δ (2 * k) • v k ω
      if Φtilde (2 * k + 1) ω uplus ≤ Φtilde (2 * k) ω uk then uplus else uk

/-- Evaluation of `twoPointDSEven` at `0`. -/
@[simp, grind =]
theorem twoPointDSEven_zero (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    twoPointDSEven Φtilde u₀ δ v 0 ω = u₀ := rfl

/-- Evaluation of `twoPointDSEven` at `k + 1`. -/
@[simp, grind =]
theorem twoPointDSEven_succ (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    twoPointDSEven Φtilde u₀ δ v (k + 1) ω =
      let uk := twoPointDSEven Φtilde u₀ δ v k ω
      let uplus := uk + δ (2 * k) • v k ω
      if Φtilde (2 * k + 1) ω uplus ≤ Φtilde (2 * k) ω uk then uplus else uk := rfl

/-- Full iterate sequence `u_t` (`t : ℕ`) of the online two-point direct-search method. -/
def twoPointDSIterate (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin p) :=
  if t % 2 = 0 then twoPointDSEven Φtilde u₀ δ v (t / 2) ω
  else twoPointDSEven Φtilde u₀ δ v (t / 2) ω + δ (t - 1) • v (t / 2) ω

/-- Defining formula for `twoPointDSIterate`. -/
theorem twoPointDSIterate_def (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (t : ℕ) (ω : Ω) :
    twoPointDSIterate Φtilde u₀ δ v t ω =
      if t % 2 = 0 then twoPointDSEven Φtilde u₀ δ v (t / 2) ω
      else twoPointDSEven Φtilde u₀ δ v (t / 2) ω + δ (t - 1) • v (t / 2) ω := rfl

/-- Initial iterate `u_0` equals `u₀`. -/
@[simp, grind =]
theorem twoPointDSIterate_zero (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    twoPointDSIterate Φtilde u₀ δ v 0 ω = u₀ := by
  simp [twoPointDSIterate]

/-- Even-indexed iterate `u_{2k}` equals `twoPointDSEven ... k`. -/
@[simp, grind =]
theorem twoPointDSIterate_two_mul (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    twoPointDSIterate Φtilde u₀ δ v (2 * k) ω = twoPointDSEven Φtilde u₀ δ v k ω := by
  simp [twoPointDSIterate]

/-- Odd-indexed trial iterate `u_{2k+1} = u_{2k} + δ_{2k} v_k`. -/
@[simp, grind =]
theorem twoPointDSIterate_two_mul_add_one (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    twoPointDSIterate Φtilde u₀ δ v (2 * k + 1) ω =
      twoPointDSIterate Φtilde u₀ δ v (2 * k) ω + δ (2 * k) • v k ω := by
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [twoPointDSIterate, hmod, hdiv]

/-- Accept/reject update rule for `u_{2k+2}`. -/
theorem twoPointDSIterate_two_mul_add_two (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ (Fin p)) (k : ℕ) (ω : Ω) :
    twoPointDSIterate Φtilde u₀ δ v (2 * k + 2) ω =
      if Φtilde (2 * k + 1) ω (twoPointDSIterate Φtilde u₀ δ v (2 * k + 1) ω) ≤
          Φtilde (2 * k) ω (twoPointDSIterate Φtilde u₀ δ v (2 * k) ω)
      then twoPointDSIterate Φtilde u₀ δ v (2 * k + 1) ω
      else twoPointDSIterate Φtilde u₀ δ v (2 * k) ω := by
  have h2 : 2 * k + 2 = 2 * (k + 1) := by ring
  rw [h2, twoPointDSIterate_two_mul, twoPointDSEven_succ, twoPointDSIterate_two_mul_add_one,
    twoPointDSIterate_two_mul]

/-- Canonical infinite-product probability measure for the i.i.d. search directions
`v_k ~ N(0, (1/p) I_p)`. -/
def canonicalSearchMeasure (p : ℕ) : Measure (ℕ → EuclideanSpace ℝ (Fin p)) :=
  Measure.infinitePi fun _ : ℕ ↦ scaledGaussian p

/-- Defining formula for `canonicalSearchMeasure`. -/
theorem canonicalSearchMeasure_def (p : ℕ) :
    canonicalSearchMeasure p = Measure.infinitePi fun _ : ℕ ↦ scaledGaussian p := rfl

instance isProbabilityMeasure_canonicalSearchMeasure (p : ℕ) :
    IsProbabilityMeasure (canonicalSearchMeasure p) := by
  rw [canonicalSearchMeasure_def]
  infer_instance

/-- The coordinate projections `ω ↦ ω k` are independent under `canonicalSearchMeasure p`. -/
theorem iIndepFun_canonicalSearchMeasure (p : ℕ) :
    iIndepFun (fun k (ω : ℕ → EuclideanSpace ℝ (Fin p)) ↦ ω k) (canonicalSearchMeasure p) :=
  TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ scaledGaussian p

/-- Each coordinate `ω ↦ ω k` has law `scaledGaussian p` under `canonicalSearchMeasure p`. -/
theorem hasLaw_canonicalSearchMeasure (p : ℕ) (k : ℕ) :
    HasLaw (fun ω : ℕ → EuclideanSpace ℝ (Fin p) ↦ ω k) (scaledGaussian p)
      (canonicalSearchMeasure p) where
  aemeasurable := (measurable_pi_apply k).aemeasurable
  map_eq := Measure.infinitePi_map_eval _ k

end AlgorithmDef

/-! ### Measurability, Integrability, and Deterministic Descent Step -/

section DeterministicAndMeasurability

private lemma measurable_step_aux {Ω : Type*} (m : MeasurableSpace Ω) {p : ℕ}
    {uk vk : Ω → EuclideanSpace ℝ (Fin p)} {δt : ℝ}
    {Φe Φo : Ω → EuclideanSpace ℝ (Fin p) → ℝ}
    (huk : @Measurable Ω (EuclideanSpace ℝ (Fin p)) m inferInstance uk)
    (hvk : @Measurable Ω (EuclideanSpace ℝ (Fin p)) m inferInstance vk)
    (hΦe : @Measurable (Ω × EuclideanSpace ℝ (Fin p)) ℝ (m.prod inferInstance) inferInstance
      (Function.uncurry Φe))
    (hΦo : @Measurable (Ω × EuclideanSpace ℝ (Fin p)) ℝ (m.prod inferInstance) inferInstance
      (Function.uncurry Φo)) :
    @Measurable Ω (EuclideanSpace ℝ (Fin p)) m inferInstance (fun ω ↦
      let uplus := uk ω + δt • vk ω
      if Φo ω uplus ≤ Φe ω (uk ω) then uplus else uk ω) := by
  let _ := m
  have huplus : Measurable (fun ω ↦ uk ω + δt • vk ω) := huk.add (hvk.const_smul δt)
  have hΦe' : Measurable (fun ω ↦ Φe ω (uk ω)) := hΦe.comp (measurable_id.prodMk huk)
  have hΦo' : Measurable (fun ω ↦ Φo ω (uk ω + δt • vk ω)) :=
    hΦo.comp (measurable_id.prodMk huplus)
  exact Measurable.ite (measurableSet_le hΦo' hΦe') huplus huk

private lemma measurable_twoPointDSEven {Ω : Type*} {p : ℕ}
    {Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ}
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hΦtilde_even : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k))))
    (hΦtilde_odd : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k + 1)))) :
    ∀ k, Measurable[TauCeti.Probability.blockSigma v (Set.Iio k)]
      (twoPointDSEven Φtilde u₀ δ v k) := by
  intro k
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    let m₁ := TauCeti.Probability.blockSigma v (Set.Iio k)
    let m₂ := TauCeti.Probability.blockSigma v (Set.Iio (k + 1))
    have hle : m₁ ≤ m₂ :=
      TauCeti.Probability.blockSigma_mono (Set.Iio_subset_Iio (Nat.le_succ k))
    have huk : Measurable[m₂] (twoPointDSEven Φtilde u₀ δ v k) := ih.mono hle le_rfl
    have hvk : Measurable[m₂] (v k) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := v)
        (Set.mem_Iio.mpr (Nat.lt_succ_self k))
    have hm_e : Measurable[m₂.prod inferInstance] (Function.uncurry (Φtilde (2 * k))) :=
      (hΦtilde_even k).mono (MeasurableSpace.prod_mono hle le_rfl) le_rfl
    have hm_o : Measurable[m₂.prod inferInstance] (Function.uncurry (Φtilde (2 * k + 1))) :=
      (hΦtilde_odd k).mono (MeasurableSpace.prod_mono hle le_rfl) le_rfl
    exact measurable_step_aux m₂ huk hvk hm_e hm_o

private lemma measurable_twoPointDSEven_amb {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ}
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hΦtilde_even : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k))))
    (hΦtilde_odd : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k + 1)))) (k : ℕ) :
    Measurable (twoPointDSEven Φtilde u₀ δ v k) :=
  (measurable_twoPointDSEven u₀ δ hΦtilde_even hΦtilde_odd k).mono
    (TauCeti.Probability.blockSigma_le _ fun i _ ↦ hv_meas i) le_rfl

private lemma memLp_twoPointDSEven {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ}
    {Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ}
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    (hΦtilde_even : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k))))
    (hΦtilde_odd : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k + 1)))) :
    ∀ k, MemLp (twoPointDSEven Φtilde u₀ δ v k) 2 P := by
  intro k
  induction k with
  | zero => exact memLp_const u₀
  | succ k ih =>
    have hv_mem : MemLp (v k) 2 P := by
      have hid := memLp_two_id_scaledGaussian p
      rw [← (hv_law k).map_eq, memLp_map_measure_iff aestronglyMeasurable_id
        (hv_meas k).aemeasurable] at hid
      simpa only [Function.comp_def, id_eq] using hid
    have hplus : MemLp (fun ω ↦ twoPointDSEven Φtilde u₀ δ v k ω + δ (2 * k) • v k ω) 2 P :=
      ih.add (hv_mem.const_smul (δ (2 * k)))
    have hmeas_succ : Measurable (twoPointDSEven Φtilde u₀ δ v (k + 1)) :=
      measurable_twoPointDSEven_amb u₀ δ hv_meas hΦtilde_even hΦtilde_odd (k + 1)
    have hbound : MemLp (fun ω ↦ ‖twoPointDSEven Φtilde u₀ δ v k ω‖ +
        ‖twoPointDSEven Φtilde u₀ δ v k ω + δ (2 * k) • v k ω‖) 2 P :=
      ih.norm.add hplus.norm
    refine hbound.mono' hmeas_succ.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    dsimp only [twoPointDSEven]
    split_ifs
    · linarith [norm_nonneg (twoPointDSEven Φtilde u₀ δ v k ω)]
    · linarith [norm_nonneg (twoPointDSEven Φtilde u₀ δ v k ω + δ (2 * k) • v k ω)]

private lemma deterministic_descent_step {p : ℕ}
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {u₀ u₁ u₂ : EuclideanSpace ℝ (Fin p)} {t : ℕ}
    (hu₂ : u₂ = if Φtilde (t + 1) u₁ ≤ Φtilde t u₀ then u₁ else u₀)
    (hd_bdd : ∀ s, BddAbove (Set.range fun u ↦ |Φ (s + 1) u - Φ s u|)) :
    Φ (t + 2) u₂ ≤ min (Φ t u₀) (Φ t u₁) +
      2 * (|Φtilde t u₀ - Φ t u₀| + |Φtilde (t + 1) u₁ - Φ (t + 1) u₁|) +
      2 * oneStepDrift Φ t + oneStepDrift Φ (t + 1) := by
  let e₀ := |Φtilde t u₀ - Φ t u₀|
  let e₁ := |Φtilde (t + 1) u₁ - Φ (t + 1) u₁|
  let d₀ := oneStepDrift Φ t
  let d₁ := oneStepDrift Φ (t + 1)
  have hd_t_u₁ : Φ (t + 1) u₁ - Φ t u₁ ≤ d₀ :=
    (le_abs_self _).trans (abs_sub_le_oneStepDrift (hd_bdd t) u₁)
  have hd_t_u₀ : Φ (t + 1) u₀ - Φ t u₀ ≤ d₀ :=
    (le_abs_self _).trans (abs_sub_le_oneStepDrift (hd_bdd t) u₀)
  have hd_t1_u₁ : Φ (t + 2) u₁ - Φ (t + 1) u₁ ≤ d₁ :=
    (le_abs_self _).trans (abs_sub_le_oneStepDrift (hd_bdd (t + 1)) u₁)
  have hd_t1_u₀ : Φ (t + 2) u₀ - Φ (t + 1) u₀ ≤ d₁ :=
    (le_abs_self _).trans (abs_sub_le_oneStepDrift (hd_bdd (t + 1)) u₀)
  have he₀_l : Φ t u₀ - Φtilde t u₀ ≤ e₀ := by
    dsimp only [e₀]; exact (le_abs_self _).trans_eq (abs_sub_comm _ _)
  have he₀_r : Φtilde t u₀ - Φ t u₀ ≤ e₀ := by
    dsimp only [e₀]; exact le_abs_self _
  have he₁_l : Φ (t + 1) u₁ - Φtilde (t + 1) u₁ ≤ e₁ := by
    dsimp only [e₁]; exact (le_abs_self _).trans_eq (abs_sub_comm _ _)
  have he₁_r : Φtilde (t + 1) u₁ - Φ (t + 1) u₁ ≤ e₁ := by
    dsimp only [e₁]; exact le_abs_self _
  have hstep1 : Φ (t + 2) u₂ ≤ min (Φtilde t u₀) (Φtilde (t + 1) u₁) + e₀ + e₁ + d₀ + d₁ := by
    rw [hu₂]
    split_ifs with hacc
    · rw [min_eq_right hacc]
      have he₀_nonneg : 0 ≤ e₀ := abs_nonneg _
      have hd₀_nonneg : 0 ≤ d₀ := oneStepDrift_nonneg Φ t
      linarith
    · have hlt : Φtilde t u₀ ≤ Φtilde (t + 1) u₁ := le_of_not_ge hacc
      rw [min_eq_left hlt]
      have he₁_nonneg : 0 ≤ e₁ := abs_nonneg _
      linarith
  have hstep2 : min (Φtilde t u₀) (Φtilde (t + 1) u₁) ≤
      min (Φ t u₀) (Φ (t + 1) u₁) + e₀ + e₁ := by
    have he₀_nonneg : 0 ≤ e₀ := abs_nonneg _
    have he₁_nonneg : 0 ≤ e₁ := abs_nonneg _
    rcases le_total (Φ t u₀) (Φ (t + 1) u₁) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by linarith)
  have hstep3 : min (Φ t u₀) (Φ (t + 1) u₁) ≤ min (Φ t u₀) (Φ t u₁) + d₀ := by
    have hd₀_nonneg : 0 ≤ d₀ := oneStepDrift_nonneg Φ t
    rcases le_total (Φ t u₀) (Φ t u₁) with h | h
    · rw [min_eq_left h]
      exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (by linarith)
  linarith

end DeterministicAndMeasurability

/-! ### Section 3.1: Stationarity Guarantees for Online Two-Point Direct Search -/

section StationarityTheorem

private lemma memLp_twoPointDSIterate {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    (hΦtilde_even : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k))))
    (hΦtilde_odd : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k + 1)))) :
    ∀ t, MemLp (twoPointDSIterate Φtilde u₀ δ v t) 2 P := by
  have hu_even := memLp_twoPointDSEven u₀ δ hv_meas hv_law hΦtilde_even hΦtilde_odd
  have hv_memLp : ∀ k, MemLp (v k) 2 P := fun k ↦ by
    have hid := memLp_two_id_scaledGaussian p
    rw [← (hv_law k).map_eq, memLp_map_measure_iff aestronglyMeasurable_id
      (hv_meas k).aemeasurable] at hid
    simpa only [Function.comp_def, id_eq] using hid
  intro t
  by_cases hmod : t % 2 = 0
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    have heq : twoPointDSIterate Φtilde u₀ δ v (2 * k) = twoPointDSEven Φtilde u₀ δ v k :=
      funext fun ω ↦ twoPointDSIterate_two_mul Φtilde u₀ δ v k ω
    rw [heq]
    exact hu_even k
  · have hodd : t = 2 * (t / 2) + 1 := by omega
    have heq : twoPointDSIterate Φtilde u₀ δ v t = fun ω ↦
        twoPointDSEven Φtilde u₀ δ v (t / 2) ω + δ (2 * (t / 2)) • v (t / 2) ω := by
      funext ω
      conv_lhs => rw [hodd]
      rw [twoPointDSIterate_two_mul_add_one, twoPointDSIterate_two_mul]
    rw [heq]
    exact (hu_even (t / 2)).add ((hv_memLp (t / 2)).const_smul (δ (2 * (t / 2))))

private lemma measurable_twoPointDSIterate {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) (δ : ℕ → ℝ)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hΦtilde_even : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k))))
    (hΦtilde_odd : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k + 1)))) :
    ∀ t, Measurable (twoPointDSIterate Φtilde u₀ δ v t) := by
  intro t
  by_cases hmod : t % 2 = 0
  · obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hmod
    have heq : twoPointDSIterate Φtilde u₀ δ v (2 * k) = twoPointDSEven Φtilde u₀ δ v k :=
      funext fun ω ↦ twoPointDSIterate_two_mul Φtilde u₀ δ v k ω
    rw [heq]
    exact measurable_twoPointDSEven_amb u₀ δ hv_meas hΦtilde_even hΦtilde_odd k
  · have hodd : t = 2 * (t / 2) + 1 := by omega
    have heq : twoPointDSIterate Φtilde u₀ δ v t = fun ω ↦
        twoPointDSEven Φtilde u₀ δ v (t / 2) ω + δ (2 * (t / 2)) • v (t / 2) ω := by
      funext ω
      conv_lhs => rw [hodd]
      rw [twoPointDSIterate_two_mul_add_one, twoPointDSIterate_two_mul]
    rw [heq]
    exact (measurable_twoPointDSEven_amb u₀ δ hv_meas hΦtilde_even hΦtilde_odd (t / 2)).add
      ((hv_meas (t / 2)).const_smul (δ (2 * (t / 2))))

private lemma integrable_Φ_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Φ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {LGrad : ℝ}
    (hSmooth : TauCeti.HasLipschitzGrad LGrad Φ gradΦ)
    {u : Ω → EuclideanSpace ℝ (Fin p)} (hu_mem : MemLp u 2 P) (hu_meas : Measurable u) :
    Integrable (fun ω ↦ Φ (u ω)) P := by
  have hbound : ∀ ω, |Φ (u ω)| ≤ |Φ 0| + ‖gradΦ 0‖ * ‖u ω‖ + (LGrad / 2) * ‖u ω‖ ^ 2 := fun ω ↦ by
    have hsand := hSmooth.abs_sub_sub_inner_le 0 (u ω)
    rw [sub_zero] at hsand
    have hcs := abs_real_inner_le_norm (gradΦ 0) (u ω)
    have htri1 := abs_add_le (Φ (u ω) - Φ 0 - ⟪gradΦ 0, u ω⟫) (Φ 0 + ⟪gradΦ 0, u ω⟫)
    have htri2 := abs_add_le (Φ 0) ⟪gradΦ 0, u ω⟫
    have heq : Φ (u ω) - Φ 0 - ⟪gradΦ 0, u ω⟫ + (Φ 0 + ⟪gradΦ 0, u ω⟫) = Φ (u ω) := by ring
    rw [heq] at htri1
    linarith
  have hnorm1 : Integrable (fun ω ↦ ‖u ω‖) P := hu_mem.norm.integrable one_le_two
  have hnorm2 : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P := hu_mem.norm.integrable_sq
  refine (((integrable_const |Φ 0|).add (hnorm1.const_mul ‖gradΦ 0‖)).add
    (hnorm2.const_mul (LGrad / 2))).mono'
    (hSmooth.continuous.measurable.comp hu_meas).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound ω

private lemma integrable_grad_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} {Φ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {LGrad : ℝ}
    (hSmooth : TauCeti.HasLipschitzGrad LGrad Φ gradΦ)
    {u : Ω → EuclideanSpace ℝ (Fin p)} (hu_mem : MemLp u 2 P) (hu_meas : Measurable u) :
    Integrable (fun ω ↦ ‖gradΦ (u ω)‖) P := by
  have hbound : ∀ ω, ‖gradΦ (u ω)‖ ≤ ‖gradΦ 0‖ + LGrad * ‖u ω‖ := fun ω ↦ by
    have hlip := hSmooth.lipschitz (u ω) 0
    rw [sub_zero] at hlip
    calc
      ‖gradΦ (u ω)‖ = ‖gradΦ (u ω) - gradΦ 0 + gradΦ 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖gradΦ (u ω) - gradΦ 0‖ + ‖gradΦ 0‖ := norm_add_le _ _
      _ ≤ ‖gradΦ 0‖ + LGrad * ‖u ω‖ := by linarith
  have hnorm1 : Integrable (fun ω ↦ ‖u ω‖) P := hu_mem.norm.integrable one_le_two
  refine ((integrable_const ‖gradΦ 0‖).add (hnorm1.const_mul LGrad)).mono'
    (hSmooth.continuous_grad.measurable.comp hu_meas).norm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  simpa only [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply] using hbound ω

private lemma integral_posPart_smooth_step {p : ℕ} [NeZero p]
    {LGrad δt : ℝ} (hδt : 0 ≤ δt)
    {Φ : EuclideanSpace ℝ (Fin p) → ℝ} {gradΦ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hSmooth : TauCeti.HasLipschitzGrad LGrad Φ gradΦ) (u : EuclideanSpace ℝ (Fin p)) :
    (δt / √(2 * Real.pi * p)) * ‖gradΦ u‖ - (LGrad / 4) * δt ^ 2 ≤
      ∫ y, max (Φ u - Φ (u + δt • y)) 0 ∂scaledGaussian p := by
  let g := gradΦ u
  have hL : 0 ≤ LGrad := hSmooth.nonneg
  have hint_step : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ max (Φ u - Φ (u + δt • y)) 0)
      (scaledGaussian p) := by
    have hbound : ∀ y : EuclideanSpace ℝ (Fin p),
        |max (Φ u - Φ (u + δt • y)) 0| ≤ δt * ‖g‖ * ‖y‖ + (LGrad / 2) * δt ^ 2 * ‖y‖ ^ 2 := by
      intro y
      have hsand := hSmooth.abs_sub_sub_inner_le u (u + δt • y)
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hδt,
        mul_pow] at hsand
      have h1 : |Φ u - Φ (u + δt • y)| ≤ δt * ‖g‖ * ‖y‖ + (LGrad / 2) * δt ^ 2 * ‖y‖ ^ 2 := by
        have hcs := abs_real_inner_le_norm g y
        have htri := abs_add_le (Φ (u + δt • y) - Φ u - δt * ⟪g, y⟫) (δt * ⟪g, y⟫)
        rw [sub_add_cancel, abs_mul, abs_of_nonneg hδt, abs_sub_comm (Φ (u + δt • y))] at htri
        nlinarith [mul_le_mul_of_nonneg_left hcs hδt]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_trans (le_abs_self _) h1) (by positivity)
    have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y‖) (scaledGaussian p) :=
      integrable_norm_scaledGaussian p
    have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y‖ ^ 2) (scaledGaussian p) :=
      (memLp_two_id_scaledGaussian p).norm.integrable_sq
    have hcont_step : Continuous fun y : EuclideanSpace ℝ (Fin p) ↦
        max (Φ u - Φ (u + δt • y)) 0 := by
      have hΦc := hSmooth.continuous
      fun_prop
    refine ((hint1.const_mul (δt * ‖g‖)).add (hint2.const_mul ((LGrad / 2) * δt ^ 2))).mono'
      hcont_step.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    simpa only [Real.norm_eq_abs, Pi.add_apply] using hbound y
  by_cases hg : g = 0
  · have hnonneg : 0 ≤ ∫ y, max (Φ u - Φ (u + δt • y)) 0 ∂scaledGaussian p :=
      integral_nonneg fun _ ↦ le_max_right _ _
    have hrhs : (δt / √(2 * Real.pi * p)) * ‖g‖ - (LGrad / 4) * δt ^ 2 ≤ 0 := by
      rw [hg, norm_zero, mul_zero, zero_sub]
      nlinarith [sq_nonneg δt]
    exact hrhs.trans hnonneg
  · let lb : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦
      δt * max (-⟪g, y⟫) 0 - (LGrad / 2) * δt ^ 2 * (if ⟪g, y⟫ < 0 then ‖y‖ ^ 2 else 0)
    have hpt : ∀ y : EuclideanSpace ℝ (Fin p), lb y ≤ max (Φ u - Φ (u + δt • y)) 0 := by
      intro y
      have hdesc := hSmooth.apply_le_add_inner_add_div_norm_sq u (u + δt • y)
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hδt,
        mul_pow] at hdesc
      by_cases hy : ⟪g, y⟫ < 0
      · have hmax : max (-⟪g, y⟫) 0 = -⟪g, y⟫ := max_eq_left (by linarith)
        dsimp only [lb]
        simp only [hmax, hy, ↓reduceIte]
        exact le_max_of_le_left (by linarith)
      · have hnonpos : -⟪g, y⟫ ≤ 0 := by linarith [not_lt.mp hy]
        have hmax : max (-⟪g, y⟫) 0 = 0 := max_eq_right hnonpos
        dsimp only [lb]
        simp only [hmax, hy, ↓reduceIte, mul_zero, sub_zero]
        exact le_max_right _ _
    have hint_posPart : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ max (-⟪g, y⟫) 0)
        (scaledGaussian p) := by
      have hint1 : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y‖) (scaledGaussian p) :=
        integrable_norm_scaledGaussian p
      refine (hint1.const_mul ‖g‖).mono' (by fun_prop) (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((neg_le_abs _).trans (abs_real_inner_le_norm g y)) (by positivity)
    have hint_ind : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦
        if ⟪g, y⟫ < 0 then ‖y‖ ^ 2 else 0) (scaledGaussian p) := by
      have hint2 : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y‖ ^ 2) (scaledGaussian p) :=
        (memLp_two_id_scaledGaussian p).norm.integrable_sq
      refine hint2.mono' (Measurable.ite
          (measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const)
          ((continuous_norm (E := EuclideanSpace ℝ (Fin p))).pow 2).measurable
          measurable_const).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
      · by_cases h : ⟪g, y⟫ < 0 <;> simp [h]
    have hint_lb : Integrable lb (scaledGaussian p) :=
      (hint_posPart.const_mul δt).sub (hint_ind.const_mul ((LGrad / 2) * δt ^ 2))
    have hmono := integral_mono hint_lb hint_step hpt
    have hlb_eval : ∫ y, lb y ∂scaledGaussian p =
        (δt / √(2 * Real.pi * p)) * ‖g‖ - (LGrad / 4) * δt ^ 2 := by
      dsimp only [lb]
      rw [integral_sub (hint_posPart.const_mul δt) (hint_ind.const_mul ((LGrad / 2) * δt ^ 2)),
        integral_const_mul, integral_const_mul, integral_posPart_neg_inner_scaledGaussian g,
        integral_norm_sq_indicator_inner_neg_scaledGaussian hg]
      ring
    exact hlb_eval ▸ hmono

private lemma two_point_tv_inexact_step_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad : ℝ} (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k)) (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    (hΦtilde_even : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k))))
    (hΦtilde_odd : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k + 1))))
    (hint_Φ : ∀ s t, Integrable (fun ω ↦ Φ s (twoPointDSIterate Φtilde u₀ δ v t ω)) P)
    (hint_grad : ∀ t, Integrable (fun ω ↦ ‖gradΦ t (twoPointDSIterate Φtilde u₀ δ v t ω)‖) P)
    {k : ℕ}
    (herr0 : Integrable (fun ω ↦ |Φtilde (2 * k) ω (twoPointDSIterate Φtilde u₀ δ v (2 * k) ω) -
      Φ (2 * k) (twoPointDSIterate Φtilde u₀ δ v (2 * k) ω)|) P)
    (herr1 : Integrable (fun ω ↦
      |Φtilde (2 * k + 1) ω (twoPointDSIterate Φtilde u₀ δ v (2 * k + 1) ω) -
        Φ (2 * k + 1) (twoPointDSIterate Φtilde u₀ δ v (2 * k + 1) ω)|) P) :
    (1 / √(2 * Real.pi * p)) * (δ (2 * k) *
        ∫ ω, ‖gradΦ (2 * k) (twoPointDSIterate Φtilde u₀ δ v (2 * k) ω)‖ ∂P) ≤
      ∫ ω, Φ (2 * k) (twoPointDSIterate Φtilde u₀ δ v (2 * k) ω) ∂P -
        ∫ ω, Φ (2 * (k + 1)) (twoPointDSIterate Φtilde u₀ δ v (2 * (k + 1)) ω) ∂P +
        (LGrad / 4) * δ (2 * k) ^ 2 +
        2 * ((∫ ω, |Φtilde (2 * k) ω (twoPointDSIterate Φtilde u₀ δ v (2 * k) ω) -
            Φ (2 * k) (twoPointDSIterate Φtilde u₀ δ v (2 * k) ω)| ∂P) +
          (∫ ω, |Φtilde (2 * k + 1) ω (twoPointDSIterate Φtilde u₀ δ v (2 * k + 1) ω) -
            Φ (2 * k + 1) (twoPointDSIterate Φtilde u₀ δ v (2 * k + 1) ω)| ∂P)) +
        2 * oneStepDrift Φ (2 * k) + oneStepDrift Φ (2 * k + 1) := by
  let u := twoPointDSIterate Φtilde u₀ δ v
  let t := 2 * k
  let err : ℕ → Ω → ℝ := fun s ω ↦ |Φtilde s ω (u s ω) - Φ s (u s ω)|
  have hu_meas := measurable_twoPointDSIterate Φtilde u₀ δ hv_meas hΦtilde_even hΦtilde_odd
  have hm : TauCeti.Probability.blockSigma v (Set.Iio k) ≤ ‹MeasurableSpace Ω› :=
    TauCeti.Probability.blockSigma_le (Set.Iio k) fun i _ ↦ hv_meas i
  have huk_m : Measurable[TauCeti.Probability.blockSigma v (Set.Iio k)]
      (twoPointDSEven Φtilde u₀ δ v k) :=
    measurable_twoPointDSEven u₀ δ hΦtilde_even hΦtilde_odd k
  have hindep : Indep (MeasurableSpace.comap (v k) inferInstance)
      (TauCeti.Probability.blockSigma v (Set.Iio k)) P := by
    have hdisj : Disjoint ({k} : Set ℕ) (Set.Iio k) :=
      Set.disjoint_singleton_left.2 Set.self_notMem_Iio
    have hblocks := TauCeti.Probability.indep_blockSigma_of_disjoint hv_indep hv_meas hdisj
    have hle : @MeasurableSpace.comap Ω (EuclideanSpace ℝ (Fin p)) (v k) inferInstance ≤
        TauCeti.Probability.blockSigma v {k} :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := v) (Set.mem_singleton k)).comap_le
    exact ProbabilityTheory.indep_of_indep_of_le_left hblocks hle
  let F : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → ℝ :=
    fun q ↦ max (Φ t q.1 - Φ t (q.1 + δ t • q.2)) 0
  have hF_cont : Continuous F := by
    have hΦc := (hSmooth t).continuous
    fun_prop
  have hF_rew : (fun ω ↦ F (twoPointDSEven Φtilde u₀ δ v k ω, v k ω)) =
      fun ω ↦ max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 := by
    ext ω
    simp [F, u, t]
  have hint_F : Integrable (fun ω ↦ F (twoPointDSEven Φtilde u₀ δ v k ω, v k ω)) P := by
    rw [hF_rew]
    have hpos : Integrable (fun ω ↦ |Φ t (u t ω) - Φ t (u (t + 1) ω)|) P :=
      ((hint_Φ t t).sub (hint_Φ t (t + 1))).abs
    refine hpos.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
    · exact ((((hSmooth t).continuous.measurable.comp (hu_meas t)).sub
        ((hSmooth t).continuous.measurable.comp (hu_meas (t + 1)))).max
        measurable_const).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm huk_m (hv_meas k) hindep hF_cont.stronglyMeasurable hint_F
  have hmap : P.map (v k) = scaledGaussian p := (hv_law k).map_eq
  have hint_eq : ∫ ω, max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 ∂P =
      ∫ ω, (∫ y, F (twoPointDSEven Φtilde u₀ δ v k ω, y) ∂scaledGaussian p) ∂P := by
    have h1 : ∫ ω, F (twoPointDSEven Φtilde u₀ δ v k ω, v k ω) ∂P =
        ∫ ω, P[fun ω' ↦ F (twoPointDSEven Φtilde u₀ δ v k ω', v k ω') |
          TauCeti.Probability.blockSigma v (Set.Iio k)] ω ∂P :=
      (integral_condExp hm).symm
    rw [integral_congr_ae hcond] at h1
    simp_rw [hmap] at h1
    rw [← hF_rew]
    exact h1
  have hcond_lb : ∀ ω, (δ t / √(2 * Real.pi * p)) * ‖gradΦ t (u t ω)‖ - (LGrad / 4) * δ t ^ 2 ≤
      ∫ y, F (twoPointDSEven Φtilde u₀ δ v k ω, y) ∂scaledGaussian p := fun ω ↦ by
    simpa only [F, u, t, twoPointDSIterate_two_mul] using
      integral_posPart_smooth_step (hδ t) (hSmooth t) (u t ω)
  have hint_int_y : Integrable (fun ω ↦ ∫ y, F (twoPointDSEven Φtilde u₀ δ v k ω, y)
      ∂scaledGaussian p) P :=
    integrable_condExp.congr hcond |>.congr (ae_of_all _ fun ω ↦ by simp [hmap])
  have hint_lb_P : Integrable (fun ω ↦ (δ t / √(2 * Real.pi * p)) * ‖gradΦ t (u t ω)‖ -
      (LGrad / 4) * δ t ^ 2) P :=
    ((hint_grad t).const_mul _).sub (integrable_const _)
  have hexp_posPart : (δ t / √(2 * Real.pi * p)) * ∫ ω, ‖gradΦ t (u t ω)‖ ∂P -
      (LGrad / 4) * δ t ^ 2 ≤ ∫ ω, max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 ∂P := by
    have hm_int := integral_mono hint_lb_P hint_int_y hcond_lb
    rw [integral_sub ((hint_grad t).const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hm_int
    linarith [hm_int, hint_eq]
  have hdet : ∀ ω, Φ (t + 2) (u (t + 2) ω) ≤
      Φ t (u t ω) - max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 +
        2 * (err t ω + err (t + 1) ω) +
        2 * oneStepDrift Φ t + oneStepDrift Φ (t + 1) := fun ω ↦ by
    have hd := deterministic_descent_step (Φ := Φ) (Φtilde := fun s ↦ Φtilde s ω)
      (u₀ := u t ω) (u₁ := u (t + 1) ω) (u₂ := u (t + 2) ω) (t := t)
      (by simpa only [t] using twoPointDSIterate_two_mul_add_two Φtilde u₀ δ v k ω) hd_bdd
    have hmin : min (Φ t (u t ω)) (Φ t (u (t + 1) ω)) =
        Φ t (u t ω) - max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 := by
      rcases le_total (Φ t (u t ω)) (Φ t (u (t + 1) ω)) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [min_eq_right h, max_eq_left (by linarith)]
        ring
    rw [hmin] at hd
    exact hd
  have hint_max : Integrable (fun ω ↦ max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0) P := by
    have hrew : (fun ω ↦ max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0) =
        fun ω ↦ F (twoPointDSEven Φtilde u₀ δ v k ω, v k ω) := by
      ext ω; simp [F, u, t]
    rw [hrew]; exact hint_F
  have hint12 : Integrable (fun ω ↦ Φ t (u t ω) - max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0) P :=
    (hint_Φ t t).sub hint_max
  have hint3 : Integrable (fun ω ↦ 2 * (err t ω + err (t + 1) ω)) P :=
    (herr0.add herr1).const_mul 2
  have hint123 : Integrable (fun ω ↦ Φ t (u t ω) - max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 +
      2 * (err t ω + err (t + 1) ω)) P := hint12.add hint3
  have hint1234 : Integrable (fun ω ↦ Φ t (u t ω) - max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 +
      2 * (err t ω + err (t + 1) ω) + 2 * oneStepDrift Φ t) P :=
    hint123.add (integrable_const _)
  have hint_rhs : Integrable (fun ω ↦ Φ t (u t ω) - max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 +
      2 * (err t ω + err (t + 1) ω) + 2 * oneStepDrift Φ t + oneStepDrift Φ (t + 1)) P :=
    hint1234.add (integrable_const _)
  have hexp_det := integral_mono (hint_Φ (t + 2) (t + 2)) hint_rhs hdet
  have h_i12 : ∫ ω, (Φ t (u t ω) - max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0) ∂P =
      ∫ ω, Φ t (u t ω) ∂P - ∫ ω, max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 ∂P :=
    integral_sub (hint_Φ t t) hint_max
  have h_i3 : ∫ ω, 2 * (err t ω + err (t + 1) ω) ∂P =
      2 * (∫ ω, err t ω ∂P + ∫ ω, err (t + 1) ω ∂P) := by
    rw [integral_const_mul, integral_add herr0 herr1]
  have h_i123 : ∫ ω, (Φ t (u t ω) - max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 +
      2 * (err t ω + err (t + 1) ω)) ∂P =
      (∫ ω, Φ t (u t ω) ∂P - ∫ ω, max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 ∂P) +
      2 * (∫ ω, err t ω ∂P + ∫ ω, err (t + 1) ω ∂P) := by
    rw [integral_add hint12 hint3, h_i12, h_i3]
  have h_i1234 : ∫ ω, (Φ t (u t ω) - max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 +
      2 * (err t ω + err (t + 1) ω) + 2 * oneStepDrift Φ t) ∂P =
      (∫ ω, Φ t (u t ω) ∂P - ∫ ω, max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 ∂P) +
      2 * (∫ ω, err t ω ∂P + ∫ ω, err (t + 1) ω ∂P) + 2 * oneStepDrift Φ t := by
    rw [integral_add hint123 (integrable_const _), h_i123, integral_const, probReal_univ,
      one_smul]
  have h_iall : ∫ ω, (Φ t (u t ω) - max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 +
      2 * (err t ω + err (t + 1) ω) + 2 * oneStepDrift Φ t + oneStepDrift Φ (t + 1)) ∂P =
      (∫ ω, Φ t (u t ω) ∂P - ∫ ω, max (Φ t (u t ω) - Φ t (u (t + 1) ω)) 0 ∂P) +
      2 * (∫ ω, err t ω ∂P + ∫ ω, err (t + 1) ω ∂P) +
      2 * oneStepDrift Φ t + oneStepDrift Φ (t + 1) := by
    rw [integral_add hint1234 (integrable_const _), h_i1234, integral_const, probReal_univ,
      one_smul]
  rw [h_iall] at hexp_det
  have h2eq : 2 * (k + 1) = t + 2 := by ring
  rw [h2eq]
  have hmul_eq : (1 / √(2 * Real.pi * p)) * (δ t * ∫ ω, ‖gradΦ t (u t ω)‖ ∂P) =
      (δ t / √(2 * Real.pi * p)) * ∫ ω, ‖gradΦ t (u t ω)‖ ∂P := by ring
  rw [hmul_eq]
  linarith

/-- General trajectory-dependent stationarity bound: for even `T ≥ 2`, `L`-smooth time-varying
`Φ_t ≥ Φ_low`, nonnegative probing ratios `δ_t ≥ 0`, i.i.d. directions `v_k ~ N(0, (1 / p) I_p)`,
and trajectory-dependent oracle `Φ̃_t(ω, u)`,
`(1 / √(2 π p)) ∑_{t ∈ [T]_2} δ_t E[‖∇Φ_t(u_t)‖] ≤ Φ_0(u_0) - Φ_low + (L_{∇Φ} / 4) ∑ δ_t^2 +
2 D_T + 2 ∑_{t=0}^{T-1} E[|Φ̃_t(u_t) - Φ_t(u_t)|]`. -/
theorem two_point_tv_inexact_trajectory_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow : ℝ}
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Φ t u)
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    (hΦtilde_even : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k))))
    (hΦtilde_odd : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k + 1))))
    {T : ℕ} (hTeven : Even T)
    (herr_int : ∀ t < T, Integrable (fun ω ↦
      |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
        Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)|) P) :
    (1 / √(2 * Real.pi * p)) * ∑ t ∈ evenIndices T,
        δ t * ∫ ω, ‖gradΦ t (twoPointDSIterate Φtilde u₀ δ v t ω)‖ ∂P ≤
      Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 + 2 * cumDrift Φ T +
        2 * ∑ t ∈ Finset.range T, ∫ ω,
          |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
            Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)| ∂P := by
  let u := twoPointDSIterate Φtilde u₀ δ v
  let err : ℕ → Ω → ℝ := fun t ω ↦ |Φtilde t ω (u t ω) - Φ t (u t ω)|
  have hu_mem := memLp_twoPointDSIterate Φtilde u₀ δ hv_meas hv_law hΦtilde_even hΦtilde_odd
  have hu_meas := measurable_twoPointDSIterate Φtilde u₀ δ hv_meas hΦtilde_even hΦtilde_odd
  have hint_Φ : ∀ s t, Integrable (fun ω ↦ Φ s (u t ω)) P :=
    fun s t ↦ integrable_Φ_of_memLp (hSmooth s) (hu_mem t) (hu_meas t)
  have hint_grad : ∀ t, Integrable (fun ω ↦ ‖gradΦ t (u t ω)‖) P :=
    fun t ↦ integrable_grad_of_memLp (hSmooth t) (hu_mem t) (hu_meas t)
  have hsum_even : (1 / √(2 * Real.pi * p)) * ∑ t ∈ evenIndices T,
      δ t * ∫ ω, ‖gradΦ t (u t ω)‖ ∂P ≤
      ∑ k ∈ Finset.range (T / 2),
        (∫ ω, Φ (2 * k) (u (2 * k) ω) ∂P - ∫ ω, Φ (2 * (k + 1)) (u (2 * (k + 1)) ω) ∂P) +
      (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
      2 * ∑ t ∈ evenIndices T, (∫ ω, err t ω ∂P + ∫ ω, err (t + 1) ω ∂P) +
      ∑ t ∈ evenIndices T, (2 * oneStepDrift Φ t + oneStepDrift Φ (t + 1)) := by
    rw [sum_evenIndices_eq, Finset.mul_sum]
    have hle_sum : ∑ k ∈ Finset.range (T / 2),
        (1 / √(2 * Real.pi * p)) * (δ (2 * k) * ∫ ω, ‖gradΦ (2 * k) (u (2 * k) ω)‖ ∂P) ≤
        ∑ k ∈ Finset.range (T / 2),
          ((∫ ω, Φ (2 * k) (u (2 * k) ω) ∂P - ∫ ω, Φ (2 * (k + 1)) (u (2 * (k + 1)) ω) ∂P) +
          (LGrad / 4) * δ (2 * k) ^ 2 +
          2 * (∫ ω, err (2 * k) ω ∂P + ∫ ω, err (2 * k + 1) ω ∂P) +
          (2 * oneStepDrift Φ (2 * k) + oneStepDrift Φ (2 * k + 1))) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_lt : 2 * k < T := by
        rw [Finset.mem_range] at hk
        have := Nat.two_mul_div_two_of_even hTeven
        omega
      have hk1_lt : 2 * k + 1 < T := by
        have := Nat.two_mul_div_two_of_even hTeven
        omega
      linarith [two_point_tv_inexact_step_le hSmooth hd_bdd Φtilde u₀ hδ hv_meas hv_indep hv_law
        hΦtilde_even hΦtilde_odd hint_Φ hint_grad (herr_int (2 * k) hk_lt)
        (herr_int (2 * k + 1) hk1_lt)]
    refine hle_sum.trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_evenIndices_eq]
  have hteles : ∑ k ∈ Finset.range (T / 2),
      (∫ ω, Φ (2 * k) (u (2 * k) ω) ∂P - ∫ ω, Φ (2 * (k + 1)) (u (2 * (k + 1)) ω) ∂P) =
      Φ 0 u₀ - ∫ ω, Φ (2 * (T / 2)) (u (2 * (T / 2)) ω) ∂P := by
    rw [Finset.sum_range_sub' (fun k ↦ ∫ ω, Φ (2 * k) (u (2 * k) ω) ∂P) (T / 2)]
    simp [u]
  have hlow_T : Φlow ≤ ∫ ω, Φ (2 * (T / 2)) (u (2 * (T / 2)) ω) ∂P := by
    calc
      Φlow = ∫ _ω, Φlow ∂P := by simp
      _ ≤ ∫ ω, Φ (2 * (T / 2)) (u (2 * (T / 2)) ω) ∂P :=
        integral_mono (integrable_const _) (hint_Φ _ _) (fun ω ↦ hLow _ _)
  have hdrift_le : ∑ t ∈ evenIndices T, (2 * oneStepDrift Φ t + oneStepDrift Φ (t + 1)) ≤
      2 * cumDrift Φ T := by
    have hpt : ∑ t ∈ evenIndices T, (2 * oneStepDrift Φ t + oneStepDrift Φ (t + 1)) ≤
        ∑ t ∈ evenIndices T, 2 * (oneStepDrift Φ t + oneStepDrift Φ (t + 1)) := by
      refine Finset.sum_le_sum fun t _ ↦ ?_
      linarith [oneStepDrift_nonneg Φ (t + 1)]
    rw [← Finset.mul_sum, sum_evenIndices_add_odd hTeven] at hpt
    exact hpt
  have herr_eq : ∑ t ∈ evenIndices T, (∫ ω, err t ω ∂P + ∫ ω, err (t + 1) ω ∂P) =
      ∑ t ∈ Finset.range T, ∫ ω, err t ω ∂P :=
    sum_evenIndices_add_odd hTeven (fun t ↦ ∫ ω, err t ω ∂P)
  linarith

/-- Minimum expected gradient norm corollary of `two_point_tv_inexact_trajectory_bound`. -/
theorem two_point_tv_inexact_trajectory_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow : ℝ}
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Φ t u)
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    (Φtilde : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin p)) {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    (hΦtilde_even : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k))))
    (hΦtilde_odd : ∀ k,
      Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
        (Function.uncurry (Φtilde (2 * k + 1))))
    {T : ℕ} (hTeven : Even T) (hT : 2 ≤ T)
    (hδ_sum : 0 < ∑ t ∈ evenIndices T, δ t)
    (herr_int : ∀ t < T, Integrable (fun ω ↦
      |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
        Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)|) P) :
    (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ t (twoPointDSIterate Φtilde u₀ δ v t ω)‖ ∂P) ≤
      (√(2 * Real.pi * p) / ∑ t ∈ evenIndices T, δ t) *
        (Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 + 2 * cumDrift Φ T +
          2 * ∑ t ∈ Finset.range T, ∫ ω,
            |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
              Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)| ∂P) := by
  let m := (evenIndices T).inf' (evenIndices_nonempty hT)
    (fun t ↦ ∫ ω, ‖gradΦ t (twoPointDSIterate Φtilde u₀ δ v t ω)‖ ∂P)
  have hmin_le : m * ∑ t ∈ evenIndices T, δ t ≤
      ∑ t ∈ evenIndices T, δ t * ∫ ω, ‖gradΦ t (twoPointDSIterate Φtilde u₀ δ v t ω)‖ ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [mul_comm m (δ t)]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ ht) (hδ t)
  have hbound := two_point_tv_inexact_trajectory_bound hSmooth hLow hd_bdd Φtilde u₀ hδ
    hv_meas hv_indep hv_law hΦtilde_even hΦtilde_odd hTeven herr_int
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_pos : 0 < √(2 * Real.pi * p) := Real.sqrt_pos.mpr (by positivity)
  have hsum_le : ∑ t ∈ evenIndices T,
      δ t * ∫ ω, ‖gradΦ t (twoPointDSIterate Φtilde u₀ δ v t ω)‖ ∂P ≤
      √(2 * Real.pi * p) * (Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
        2 * cumDrift Φ T + 2 * ∑ t ∈ Finset.range T, ∫ ω,
          |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
            Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)| ∂P) := by
    rw [one_div, inv_mul_le_iff₀ hp_pos] at hbound
    exact hbound
  have hm_le : m * ∑ t ∈ evenIndices T, δ t ≤
      √(2 * Real.pi * p) * (Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
        2 * cumDrift Φ T + 2 * ∑ t ∈ Finset.range T, ∫ ω,
          |Φtilde t ω (twoPointDSIterate Φtilde u₀ δ v t ω) -
            Φ t (twoPointDSIterate Φtilde u₀ δ v t ω)| ∂P) :=
    hmin_le.trans hsum_le
  rw [← le_div_iff₀ hδ_sum] at hm_le
  refine hm_le.trans_eq ?_
  ring

private lemma measurable_uncurry_const {Ω : Type*} {m : MeasurableSpace Ω} {p : ℕ}
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf : Continuous f) :
    Measurable[m.prod inferInstance]
      (Function.uncurry fun (_ : Ω) (u : EuclideanSpace ℝ (Fin p)) ↦ f u) :=
  hf.measurable.comp (@measurable_snd Ω (EuclideanSpace ℝ (Fin p)) m inferInstance)

/-- Stationarity guarantee for the two-point direct-search scheme with deterministic continuous
inexact oracle `Φ̃_t` and uniform oracle errors `B_T = ∑_{t=0}^{T-1} b_t`. -/
theorem two_point_tv_inexact_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow : ℝ}
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Φ t u)
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hΦtilde_cont : ∀ t, Continuous (Φtilde t))
    (hb_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φtilde t u - Φ t u|))
    (u₀ : EuclideanSpace ℝ (Fin p)) {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {T : ℕ} (hTeven : Even T) :
    (1 / √(2 * Real.pi * p)) * ∑ t ∈ evenIndices T,
        δ t * ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ δ v t ω)‖ ∂P ≤
      Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
        2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T := by
  let Φtilde' : ℕ → Ω → EuclideanSpace ℝ (Fin p) → ℝ := fun s _ u ↦ Φtilde s u
  have hΦe : ∀ k, Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
      (Function.uncurry (Φtilde' (2 * k))) := fun k ↦
    measurable_uncurry_const (hΦtilde_cont (2 * k))
  have hΦo : ∀ k, Measurable[(TauCeti.Probability.blockSigma v (Set.Iio k)).prod inferInstance]
      (Function.uncurry (Φtilde' (2 * k + 1))) := fun k ↦
    measurable_uncurry_const (hΦtilde_cont (2 * k + 1))
  have hu_meas := measurable_twoPointDSIterate Φtilde' u₀ δ hv_meas hΦe hΦo
  have herr_int : ∀ t < T, Integrable (fun ω ↦
      |Φtilde' t ω (twoPointDSIterate Φtilde' u₀ δ v t ω) -
        Φ t (twoPointDSIterate Φtilde' u₀ δ v t ω)|) P := fun t _ ↦ by
    refine Integrable.of_bound ?_ (oracleError Φ Φtilde t) (ae_of_all _ fun ω ↦ ?_)
    · exact (continuous_abs.measurable.comp (((hΦtilde_cont t).measurable.comp (hu_meas t)).sub
        ((hSmooth t).continuous.measurable.comp (hu_meas t)))).aestronglyMeasurable
    · simpa only [Real.norm_of_nonneg (abs_nonneg _)] using
        abs_oracle_sub_le_oracleError (hb_bdd t) (twoPointDSIterate Φtilde' u₀ δ v t ω)
  have htraj := two_point_tv_inexact_trajectory_bound hSmooth hLow hd_bdd Φtilde' u₀ hδ
    hv_meas hv_indep hv_law hΦe hΦo hTeven herr_int
  have hsum_err : ∑ t ∈ Finset.range T, ∫ ω,
      |Φtilde' t ω (twoPointDSIterate Φtilde' u₀ δ v t ω) -
        Φ t (twoPointDSIterate Φtilde' u₀ δ v t ω)| ∂P ≤ cumOracleError Φ Φtilde T := by
    rw [cumOracleError_def]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    calc
      ∫ ω, |Φtilde' t ω (twoPointDSIterate Φtilde' u₀ δ v t ω) -
          Φ t (twoPointDSIterate Φtilde' u₀ δ v t ω)| ∂P
          ≤ ∫ _ω, oracleError Φ Φtilde t ∂P :=
        integral_mono (herr_int t (Finset.mem_range.mp ht)) (integrable_const _)
          (fun ω ↦ abs_oracle_sub_le_oracleError (hb_bdd t) _)
      _ = oracleError Φ Φtilde t := by simp
  linarith

/-- Minimum expected gradient norm over `[T]_2` for the two-point direct-search scheme with
deterministic continuous inexact oracle `Φ̃_t`. -/
theorem two_point_tv_inexact_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow : ℝ}
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Φ t u)
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hΦtilde_cont : ∀ t, Continuous (Φtilde t))
    (hb_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φtilde t u - Φ t u|))
    (u₀ : EuclideanSpace ℝ (Fin p)) {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {T : ℕ} (hTeven : Even T) (hT : 2 ≤ T)
    (hδ_sum : 0 < ∑ t ∈ evenIndices T, δ t) :
    (evenIndices T).inf' (evenIndices_nonempty hT)
        (fun t ↦ ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ δ v t ω)‖ ∂P) ≤
      (√(2 * Real.pi * p) / ∑ t ∈ evenIndices T, δ t) *
        (Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
          2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) := by
  let m := (evenIndices T).inf' (evenIndices_nonempty hT)
    (fun t ↦ ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ δ v t ω)‖ ∂P)
  have hmin_le : m * ∑ t ∈ evenIndices T, δ t ≤
      ∑ t ∈ evenIndices T,
        δ t * ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ δ v t ω)‖ ∂P := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rw [mul_comm m (δ t)]
    exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ ht) (hδ t)
  have hbound := two_point_tv_inexact_bound hSmooth hLow hd_bdd hΦtilde_cont hb_bdd u₀ hδ
    hv_meas hv_indep hv_law hTeven
  have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  have hp_pos : 0 < √(2 * Real.pi * p) := Real.sqrt_pos.mpr (by positivity)
  have hsum_le : ∑ t ∈ evenIndices T,
      δ t * ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ δ v t ω)‖ ∂P ≤
      √(2 * Real.pi * p) * (Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
        2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) := by
    rw [one_div, inv_mul_le_iff₀ hp_pos] at hbound
    exact hbound
  have hm_le : m * ∑ t ∈ evenIndices T, δ t ≤
      √(2 * Real.pi * p) * (Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
        2 * cumDrift Φ T + 2 * cumOracleError Φ Φtilde T) :=
    hmin_le.trans hsum_le
  rw [← le_div_iff₀ hδ_sum] at hm_le
  refine hm_le.trans_eq ?_
  ring

/-- Stationarity specialization with no temporal drift (`Φ_t ≡ Φ₀`, so `D_T = 0`). -/
theorem two_point_tv_inexact_no_drift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ₀ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow : ℝ}
    (hSmooth : TauCeti.HasLipschitzGrad LGrad Φ₀ gradΦ₀)
    (hLow : ∀ u, Φlow ≤ Φ₀ u)
    {Φtilde : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    (hΦtilde_cont : ∀ t, Continuous (Φtilde t))
    (hb_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φtilde t u - Φ₀ u|))
    (u₀ : EuclideanSpace ℝ (Fin p)) {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {T : ℕ} (hTeven : Even T) :
    (1 / √(2 * Real.pi * p)) * ∑ t ∈ evenIndices T,
        δ t * ∫ ω, ‖gradΦ₀ (twoPointDSIterate (fun s _ u ↦ Φtilde s u) u₀ δ v t ω)‖ ∂P ≤
      Φ₀ u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
        2 * cumOracleError (fun _ ↦ Φ₀) Φtilde T := by
  have hbound := two_point_tv_inexact_bound (Φ := fun _ ↦ Φ₀) (gradΦ := fun _ ↦ gradΦ₀)
    (fun _ ↦ hSmooth) (fun _ ↦ hLow) (fun t ↦ ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩)
    hΦtilde_cont hb_bdd u₀ hδ hv_meas hv_indep hv_law hTeven
  rwa [cumDrift_eq_zero_of_const (fun _ _ ↦ rfl), mul_zero, add_zero] at hbound

/-- Stationarity specialization with exact oracle (`Φ̃_t ≡ Φ_t`, so `B_T = 0`). -/
theorem two_point_tv_inexact_exact_oracle {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ : ℕ → EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ : ℕ → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow : ℝ}
    (hSmooth : ∀ t, TauCeti.HasLipschitzGrad LGrad (Φ t) (gradΦ t))
    (hLow : ∀ t u, Φlow ≤ Φ t u)
    (hd_bdd : ∀ t, BddAbove (Set.range fun u ↦ |Φ (t + 1) u - Φ t u|))
    (u₀ : EuclideanSpace ℝ (Fin p)) {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {T : ℕ} (hTeven : Even T) :
    (1 / √(2 * Real.pi * p)) * ∑ t ∈ evenIndices T,
        δ t * ∫ ω, ‖gradΦ t (twoPointDSIterate (fun s _ u ↦ Φ s u) u₀ δ v t ω)‖ ∂P ≤
      Φ 0 u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 +
        2 * cumDrift Φ T := by
  have hbound := two_point_tv_inexact_bound hSmooth hLow hd_bdd (fun t ↦ (hSmooth t).continuous)
    (fun t ↦ ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩) u₀ hδ hv_meas hv_indep hv_law hTeven
  rwa [cumOracleError_self, mul_zero, add_zero] at hbound

/-- Stationarity specialization with static objective and exact oracle (`D_T = B_T = 0`). -/
theorem two_point_tv_inexact_static_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℕ} [NeZero p]
    {Φ₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradΦ₀ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {LGrad Φlow : ℝ}
    (hSmooth : TauCeti.HasLipschitzGrad LGrad Φ₀ gradΦ₀)
    (hLow : ∀ u, Φlow ≤ Φ₀ u)
    (u₀ : EuclideanSpace ℝ (Fin p)) {δ : ℕ → ℝ} (hδ : ∀ t, 0 ≤ δ t)
    {v : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hv_meas : ∀ k, Measurable (v k))
    (hv_indep : iIndepFun v P)
    (hv_law : ∀ k, HasLaw (v k) (scaledGaussian p) P)
    {T : ℕ} (hTeven : Even T) :
    (1 / √(2 * Real.pi * p)) * ∑ t ∈ evenIndices T,
        δ t * ∫ ω, ‖gradΦ₀ (twoPointDSIterate (fun _ _ u ↦ Φ₀ u) u₀ δ v t ω)‖ ∂P ≤
      Φ₀ u₀ - Φlow + (LGrad / 4) * ∑ t ∈ evenIndices T, δ t ^ 2 := by
  have hbound := two_point_tv_inexact_no_drift hSmooth hLow (fun _ ↦ hSmooth.continuous)
    (fun _ ↦ ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩) u₀ hδ hv_meas hv_indep hv_law hTeven
  rwa [cumOracleError_self, mul_zero, add_zero] at hbound

end StationarityTheorem

end Papers.arxiv_2608_08979

end
