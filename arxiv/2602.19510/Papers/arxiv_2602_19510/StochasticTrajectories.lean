module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rudrajit Das, Neel Patel, Meisam
   Razaviyayn, Vahab Mirrokni, "Less is More: Convergence Benefits of Fewer Data Weight Updates
   over Longer Horizon", arXiv:2602.19510 (v1), https://arxiv.org/abs/2602.19510. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19510.Defs
public import Papers.arxiv_2602_19510.RecursionAndIFT
public import Papers.arxiv_2602_19510.StochasticOracles
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Stochastic Inner Trajectories: Measurability, Contraction, and Tube Invariance

Measurability and independence of Algorithm 3 prefix states, single-round Fubini disintegration,
inner SGD contraction in $L^2$ and $L^1$, and almost-sure trajectory-tube invariance under
bounded noise for
`arXiv:2602.19510v1`.

## Main declarations
* `Papers.arxiv_2602_19510.alg3State`, `alg3State_meas_and_indep`,
  `integral_alg3_round_ae_le`.
* `Papers.arxiv_2602_19510.integrable_and_sq_stocInnerTraj`,
  `integral_norm_stocInnerTraj_sub_thetaStar_sq_le`,
  `integral_norm_stocInnerTraj_sub_thetaStar_le`, `ae_alg3Theta_mem_trajectoryTube`.
-/

public section
namespace Papers.arxiv_2602_19510

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped Gradient BigOperators InnerProductSpace Topology Ring NNReal ENNReal

section OracleAccessors
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] {Z : Type*} [MeasurableSpace Z]

private lemma oracle_nonneg {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) : 0 ≤ σ :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).1
private lemma oracle_meas {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) : StronglyMeasurable (Function.uncurry g) :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.1
private lemma oracle_int {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) : Integrable (g θ) ν :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.1 θ
private lemma oracle_mean {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) : ∫ ζ, g θ ζ ∂ν = ∇ f θ :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.2.1 θ
private lemma oracle_var_int {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) :
    Integrable (fun ζ ↦ ‖g θ ζ - ∇ f θ‖ ^ 2) ν :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.2.2.1 θ
private lemma oracle_var_le {ν : Measure Z} {σ : ℝ} {f : E → ℝ} {g : E → Z → E}
    (h : IsUnbiasedBoundedVarOracle ν σ f g) (θ : E) :
    ∫ ζ, ‖g θ ζ - ∇ f θ‖ ^ 2 ∂ν ≤ σ ^ 2 :=
  (isUnbiasedBoundedVarOracle_def ν σ f g ▸ h).2.2.2.2.2 θ
end OracleAccessors

private noncomputable def stocPrefix {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (gradEst : Fin m → E → Z → E) (η : ℝ) (st : E × (Fin m → ℝ)) :
    (s : ℕ) → (Fin s → Z) → E
  | 0, _ => st.1
  | s + 1, z =>
      let θs := stocPrefix gradEst η st s (fun i ↦ z i.castSucc)
      θs - η • ∑ j : Fin m, st.2 j • gradEst j θs (z (Fin.last s))

private lemma stocInnerTraj_eq_stocPrefix {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (gradEst : Fin m → E → Z → E) (η : ℝ) {T : ℕ}
    (θ₀ : E) (w : Fin m → ℝ) (ζ : Fin T → Z) {s : ℕ} (hs : s ≤ T) :
    stocInnerTraj gradEst η T θ₀ w ζ s =
      stocPrefix gradEst η (θ₀, w) s (fun i : Fin s ↦ ζ ⟨i, lt_of_lt_of_le i.isLt hs⟩) := by
  induction s with
  | zero => rw [stocInnerTraj_zero]; rfl
  | succ t ih => rw [stocInnerTraj_succ_of_lt gradEst η θ₀ w ζ (Nat.lt_of_succ_le hs), stocPrefix,
      ih (Nat.lt_of_succ_le hs).le]; rfl

private noncomputable def alg3PrefixState {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ)
    (θ₀ : E) (w₀ : simplexSet m) : (k : ℕ) → (Fin k → (Fin T → Z) × Z) → E × simplexSet m
  | 0, _ => (θ₀, w₀)
  | k + 1, z =>
      let prev := alg3PrefixState H_approx gradEst valGradEst η α T θ₀ w₀ k (fun i ↦ z i.castSucc)
      let s := z (Fin.last k)
      (stocInnerTraj gradEst η T prev.1 prev.2.1 s.1 T,
        ⟨mirrorStep α prev.2.1 (stocHypergrad H_approx gradEst valGradEst η T prev.1 prev.2.1 s),
          mirrorStep_mem_simplexSet α prev.2.2 _⟩)

/-- Coupled Algorithm 3 state $(\theta_{k,0}(\omega), w_k(\omega)) \in E \times \Delta^m$ starting
from `θ₀` and uniform weights `uniformWeights m`. -/
noncomputable def alg3State {E Z Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E) (gradEst : Fin m → E → Z → E)
    (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ) (θ₀ : E) (hm : 0 < m)
    (ξ : ℕ → Ω → (Fin T → Z) × Z) (k : ℕ) (ω : Ω) : E × simplexSet m :=
  (alg3Theta H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k 0 ω,
    ⟨alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω,
      alg3Weights_mem_simplexSet H_approx gradEst valGradEst η α T θ₀
        (uniformWeights_mem_simplexSet hm) ξ k ω⟩)

/-- Definitional characterization of `alg3State`. -/
lemma alg3State_def {E Z Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E) (gradEst : Fin m → E → Z → E)
    (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ) (θ₀ : E) (hm : 0 < m)
    (ξ : ℕ → Ω → (Fin T → Z) × Z) (k : ℕ) (ω : Ω) :
    alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω =
      (alg3Theta H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k 0 ω,
        ⟨alg3Weights H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k ω,
          alg3Weights_mem_simplexSet H_approx gradEst valGradEst η α T θ₀
            (uniformWeights_mem_simplexSet hm) ξ k ω⟩) := by rfl

private lemma alg3State_eq_prefixState {E Z Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    (gradEst : Fin m → E → Z → E) (valGradEst : E → Z → E) (η α : ℝ) (T : ℕ) (θ₀ : E)
    (hm : 0 < m) (ξ : ℕ → Ω → (Fin T → Z) × Z) (k : ℕ) (ω : Ω) :
    alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω =
      alg3PrefixState H_approx gradEst valGradEst η α T θ₀
        ⟨uniformWeights m, uniformWeights_mem_simplexSet hm⟩ k (fun i ↦ ξ i ω) := by
  induction k with
  | zero => simp [alg3State, alg3PrefixState]
  | succ r ih =>
    have h1 := congr_arg Prod.fst ih; have h2 := congr_arg (Subtype.val ∘ Prod.snd) ih
    dsimp only [alg3State, Function.comp_apply] at h1 h2; refine Prod.ext ?_ (Subtype.ext ?_)
    · dsimp only [alg3State, alg3PrefixState, Fin.val_castSucc, Fin.val_last]
      rw [alg3Theta_succ_zero, alg3Theta_eq_stocInnerTraj, h1, h2]
    · dsimp only [alg3State, alg3PrefixState, Fin.val_castSucc, Fin.val_last]
      rw [alg3Weights_succ, h1, h2]

private lemma sample_path_stocInnerTraj_le {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {m : ℕ} {μ L σ : ℝ} {ℓ : Fin m → E → ℝ}
    {gradEst : Fin m → E → Z → E} (hcurv : HasDomainCurvature μ L ℓ) (hσ0 : 0 ≤ σ)
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2)
    {T : ℕ} (θ_start : E) {ζ : Fin T → Z} (hnoise : ∀ (t : Fin T) (j : Fin m),
      ‖gradEst j (stocInnerTraj gradEst η T θ_start w ζ t) (ζ t) -
        ∇ (ℓ j) (stocInnerTraj gradEst η T θ_start w ζ t)‖ ≤ σ) {s : ℕ} (hs : s ≤ T) :
    ‖stocInnerTraj gradEst η T θ_start w ζ s - thetaStar ℓ w‖ ≤
      (1 - η * μ / 2) ^ s * ‖θ_start - thetaStar ℓ w‖ + 2 * σ / μ := by
  have hμ_pos := (hasDomainCurvature_iff.mp hcurv).1
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Subsingleton.elim (_ - _) (0 : E), Subsingleton.elim (θ_start - _) (0 : E), norm_zero,
      mul_zero, zero_add]; positivity
  · obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw; set q := 1 - η * μ / 2
    have hq0 : 0 ≤ q := by
      dsimp only [q]; linarith [(one_sub_mul_mu_nonneg hcurv hw hη0 hη).1, mul_nonneg hη0 hμ_pos.le]
    suffices htight : ‖stocInnerTraj gradEst η T θ_start w ζ s - thetaStar ℓ w‖ ≤
        q ^ s * ‖θ_start - thetaStar ℓ w‖ + 2 * σ / μ * (1 - q ^ s) from
      htight.trans (by nlinarith [pow_nonneg hq0 s, show 0 ≤ 2 * σ / μ by positivity])
    induction s with
    | zero => simp
    | succ t ih =>
      have ht : t < T := Nat.lt_of_succ_le hs; set θt := stocInnerTraj gradEst η T θ_start w ζ t
      have hdet : ‖(θt - η • ∇ (trainLoss ℓ w) θt) - thetaStar ℓ w‖ ≤ q * ‖θt - thetaStar ℓ w‖ := by
        simpa only [innerTraj_succ, innerTraj_zero, pow_one] using
          norm_innerTraj_sub_thetaStar_le hcurv hw hη0 hη θt 1
      have hdiff_eq : stocInnerTraj gradEst η T θ_start w ζ (t + 1) - thetaStar ℓ w =
          ((θt - η • ∇ (trainLoss ℓ w) θt) - thetaStar ℓ w) -
            η • ∑ j : Fin m, w j • (gradEst j θt (ζ ⟨t, ht⟩) - ∇ (ℓ j) θt) := by
        rw [stocInnerTraj_succ_of_lt gradEst η θ_start w ζ ht, gradient_trainLoss hcurv w θt]
        dsimp only [θt]; simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum]; abel
      have herr : ‖η • ∑ j : Fin m, w j • (gradEst j θt (ζ ⟨t, ht⟩) - ∇ (ℓ j) θt)‖ ≤ η * σ := by
        rw [norm_smul, Real.norm_of_nonneg hη0]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le Finset.univ _).trans ?_) hη0
        refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by rw [← Finset.sum_mul, hw_sum, one_mul])
        rw [norm_smul, Real.norm_of_nonneg (hw_nn j)]
        exact mul_le_mul_of_nonneg_left (hnoise ⟨t, ht⟩ j) (hw_nn j)
      have htri : ‖stocInnerTraj gradEst η T θ_start w ζ (t + 1) - thetaStar ℓ w‖ ≤
          q * ‖θt - thetaStar ℓ w‖ + η * σ :=
        hdiff_eq ▸ (norm_sub_le _ _).trans (add_le_add hdet herr)
      have halg : q * (q ^ t * ‖θ_start - thetaStar ℓ w‖ + 2 * σ / μ * (1 - q ^ t)) + η * σ =
          q ^ (t + 1) * ‖θ_start - thetaStar ℓ w‖ + 2 * σ / μ * (1 - q ^ (t + 1)) := by
        dsimp only [q]; have := hμ_pos.ne'; rw [pow_succ']; field_simp; ring
      linarith [mul_le_mul_of_nonneg_left (ih ht.le) hq0]

private lemma measurable_stocPrefix {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Z] {m : ℕ}
    {gradEst : Fin m → E → Z → E} (hg : ∀ j, StronglyMeasurable (Function.uncurry (gradEst j)))
    (η : ℝ) (s : ℕ) :
    Measurable (fun p : (E × (Fin m → ℝ)) × (Fin s → Z) ↦ stocPrefix gradEst η p.1 s p.2) := by
  induction s with
  | zero => exact measurable_fst.comp measurable_fst
  | succ t ih =>
    have hθt := ih.comp (measurable_fst.prodMk (measurable_pi_iff.mpr fun i : Fin t ↦
      (measurable_pi_apply (X := fun _ : Fin (t + 1) ↦ Z) i.castSucc).comp measurable_snd))
    exact hθt.sub (measurable_const.smul (Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)).smul
        ((hg j).measurable.comp (hθt.prodMk
          ((measurable_pi_apply (Fin.last t)).comp measurable_snd)))))

section Trajectories
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Z : Type*} [MeasurableSpace Z]

omit [CompleteSpace E] in
/-- Joint measurability of `stocInnerTraj` in initial state, weights, and inner noise tuple. -/
lemma measurable_stocInnerTraj_uncurry {m : ℕ} {gradEst : Fin m → E → Z → E}
    (hg : ∀ j, StronglyMeasurable (Function.uncurry (gradEst j))) (η : ℝ) {T s : ℕ} (hs : s ≤ T) :
    Measurable
      (fun p : (E × (Fin m → ℝ)) × (Fin T → Z) ↦ stocInnerTraj gradEst η T p.1.1 p.1.2 p.2 s) := by
  have heq : (fun p : (E × (Fin m → ℝ)) × (Fin T → Z) ↦
      stocInnerTraj gradEst η T p.1.1 p.1.2 p.2 s) =
      fun p ↦ stocPrefix gradEst η p.1 s (fun i ↦ p.2 ⟨i, lt_of_lt_of_le i.isLt hs⟩) :=
    funext fun p ↦ stocInnerTraj_eq_stocPrefix gradEst η p.1.1 p.1.2 p.2 hs
  rw [heq]; exact (measurable_stocPrefix hg η s).comp (measurable_fst.prodMk
    (measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply _).comp measurable_snd))

omit [CompleteSpace E] in
/-- Measurability of `ζ ↦ stocInnerTraj gradEst η T θ₀ w ζ s` for fixed `θ₀, w`. -/
lemma measurable_stocInnerTraj {m : ℕ} {gradEst : Fin m → E → Z → E}
    (hg : ∀ j, StronglyMeasurable (Function.uncurry (gradEst j))) (η : ℝ) {T : ℕ}
    (θ₀ : E) (w : Fin m → ℝ) {s : ℕ} (hs : s ≤ T) :
    Measurable (fun ζ : Fin T → Z ↦ stocInnerTraj gradEst η T θ₀ w ζ s) :=
  (measurable_stocInnerTraj_uncurry hg η hs).comp
    ((measurable_const (a := (θ₀, w))).prodMk measurable_id)

omit [CompleteSpace E] in
/-- Step-$s$ iterate of `stocInnerTraj` is independent of the $s$-th noise coordinate `ζ s`. -/
lemma indepFun_stocInnerTraj_eval {m : ℕ} {ν : Measure Z} [IsProbabilityMeasure ν]
    {gradEst : Fin m → E → Z → E} (hg : ∀ j, StronglyMeasurable (Function.uncurry (gradEst j)))
    (η : ℝ) {T : ℕ} (θ₀ : E) (w : Fin m → ℝ) {s : ℕ} (hs : s < T) :
    (fun ζ : Fin T → Z ↦ stocInnerTraj gradEst η T θ₀ w ζ s)
      ⟂ᵢ[Measure.pi fun _ : Fin T ↦ ν] (fun ζ : Fin T → Z ↦ ζ ⟨s, hs⟩) := by
  set S1 : Finset (Fin T) := Finset.univ.filter fun i : Fin T ↦ (i : ℕ) < s
  set S2 : Finset (Fin T) := {⟨s, hs⟩}
  have hind := (iIndepFun_pi (μ := fun _ : Fin T ↦ ν) (X := fun _ ↦ id)
    (fun _ ↦ aemeasurable_id)).indepFun_finset S1 S2 (by simp [S1, S2]) measurable_pi_apply
  have hφ : Measurable (fun z : S1 → Z ↦ stocPrefix gradEst η (θ₀, w) s fun i : Fin s ↦
      z ⟨⟨i, lt_of_lt_of_le i.isLt hs.le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩⟩) :=
    (measurable_stocPrefix hg η s).comp ((measurable_const (a := (θ₀, w))).prodMk
      (measurable_pi_iff.mpr fun i : Fin s ↦ measurable_pi_apply _))
  exact (hind.comp hφ (measurable_pi_apply ⟨⟨s, hs⟩, Finset.mem_singleton_self _⟩)).congr
    (Eventually.of_forall fun ζ ↦ (stocInnerTraj_eq_stocPrefix gradEst η θ₀ w ζ hs.le).symm)
    (Eventually.of_forall fun _ ↦ rfl)

omit [CompleteSpace E] in
/-- Joint measurability of `stocSensitivity` in round state and inner noise tuple. -/
lemma measurable_stocSensitivity_sub {m : ℕ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    (hH : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    {gradEst : Fin m → E → Z → E} (hg : ∀ j, StronglyMeasurable (Function.uncurry (gradEst j)))
    (η : ℝ) {T s : ℕ} (hs : s ≤ T) (j : Fin m) :
    Measurable (fun p : (E × simplexSet m) × (Fin T → Z) ↦
      stocSensitivity H_approx gradEst η T p.1.1 p.1.2.1 p.2 s j) := by
  induction s with
  | zero => simp only [stocSensitivity_zero]; exact measurable_const
  | succ t ih =>
    have ht : t < T := Nat.lt_of_succ_le hs; have hu := ih ht.le
    simp only [stocSensitivity_succ_of_lt _ _ _ _ _ _ ht, sub_apply, id_apply, smul_apply]
    have hθt := (measurable_stocInnerTraj_uncurry hg η ht.le).comp
      (((measurable_fst.comp measurable_fst).prodMk
        (measurable_simplex_val.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
    exact (hu.sub (measurable_const.smul (hH.measurable.comp
      ((measurable_snd.comp measurable_fst).prodMk hu)))).add ((hg j).measurable.comp
        (hθt.prodMk ((measurable_pi_apply (⟨t, ht⟩ : Fin T)).comp measurable_snd)))

omit [CompleteSpace E] in
/-- Joint measurability of `stocHypergrad` in round state and full round noise sample. -/
lemma measurable_stocHypergrad_sub {m : ℕ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    (hH : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    {gradEst : Fin m → E → Z → E} (hg : ∀ j, StronglyMeasurable (Function.uncurry (gradEst j)))
    {valGradEst : E → Z → E} (hv : StronglyMeasurable (Function.uncurry valGradEst)) (η : ℝ)
    (T : ℕ) :
    Measurable (fun p : (E × simplexSet m) × ((Fin T → Z) × Z) ↦
      stocHypergrad H_approx gradEst valGradEst η T p.1.1 p.1.2.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_; simp only [stocHypergrad_apply]
  have hθT : Measurable (fun p : (E × simplexSet m) × ((Fin T → Z) × Z) ↦
      stocInnerTraj gradEst η T p.1.1 p.1.2.1 p.2.1 T) :=
    (measurable_stocInnerTraj_uncurry hg η (le_rfl : T ≤ T)).comp
      (((measurable_fst.comp measurable_fst).prodMk
        (measurable_simplex_val.comp (measurable_snd.comp measurable_fst))).prodMk
        (measurable_fst.comp measurable_snd))
  exact measurable_const.mul (continuous_inner.measurable.comp
    ((hv.measurable.comp (hθT.prodMk (measurable_snd.comp measurable_snd))).prodMk
      ((measurable_stocSensitivity_sub hH hg η (le_rfl : T ≤ T) j).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))))

omit [CompleteSpace E] in
/-- Measurability of `stocHypergrad` as a function of the round sample `s` for fixed `(θ, w)`. -/
lemma measurable_stocHypergrad_fixed {m : ℕ} (H_approx : (Fin m → ℝ) → E →L[ℝ] E)
    {gradEst : Fin m → E → Z → E} (hg : ∀ j, StronglyMeasurable (Function.uncurry (gradEst j)))
    {valGradEst : E → Z → E} (hv : StronglyMeasurable (Function.uncurry valGradEst))
    (η : ℝ) (T : ℕ) (θ_start : E) {w : Fin m → ℝ} (hw : w ∈ simplexSet m) :
    Measurable (fun s : (Fin T → Z) × Z ↦
      stocHypergrad H_approx gradEst valGradEst η T θ_start w s) := by
  have hm_eq : MeasurableSet {p : simplexSet m × E | p.1.1 = w} :=
    measurableSet_eq_fun (measurable_simplex_val.comp measurable_fst) measurable_const
  have hH_w : StronglyMeasurable
      (fun p : simplexSet m × E ↦ (if p.1.1 = w then H_approx w else 0) p.2) := by
    rw [show (fun p : simplexSet m × E ↦ (if p.1.1 = w then H_approx w else 0) p.2) =
      {p : simplexSet m × E | p.1.1 = w}.indicator (fun p ↦ H_approx w p.2) by
        ext p; by_cases hp : p.1.1 = w <;> simp [hp]]
    exact (((H_approx w).continuous.measurable.comp measurable_snd).indicator
      hm_eq).stronglyMeasurable
  rw [show (fun s ↦ stocHypergrad H_approx gradEst valGradEst η T θ_start w s) =
      fun s ↦ stocHypergrad (fun w' ↦ if w' = w then H_approx w else 0) gradEst valGradEst η T
        θ_start w s by
    ext s j; simp only [stocHypergrad_apply, stocSensitivity_eq_sum _ _ _ _ _ _ le_rfl, ite_true]]
  exact (measurable_stocHypergrad_sub hH_w hg hv η T).comp
    ((measurable_const (a := (θ_start, (⟨w, hw⟩ : simplexSet m)))).prodMk measurable_id)

omit [CompleteSpace E] in
private lemma measurable_alg3PrefixState {m : ℕ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    (hH : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    {gradEst : Fin m → E → Z → E} (hg : ∀ j, StronglyMeasurable (Function.uncurry (gradEst j)))
    {valGradEst : E → Z → E} (hv : StronglyMeasurable (Function.uncurry valGradEst))
    (η α : ℝ) (T : ℕ) (θ₀ : E) (w₀ : simplexSet m) (k : ℕ) :
    Measurable (alg3PrefixState H_approx gradEst valGradEst η α T θ₀ w₀ k) := by
  have hms : Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) ↦ mirrorStep α p.1 p.2) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_; simp only [mirrorStep_apply]; fun_prop
  induction k with
  | zero => exact measurable_const
  | succ r ih =>
    have hprev := ih.comp (measurable_pi_iff.mpr fun i : Fin r ↦
      measurable_pi_apply (X := fun _ : Fin (r + 1) ↦ (Fin T → Z) × Z) i.castSucc)
    have hlast := measurable_pi_apply (X := fun _ : Fin (r + 1) ↦ (Fin T → Z) × Z) (Fin.last r)
    exact ((measurable_stocInnerTraj_uncurry hg η (le_rfl : T ≤ T)).comp
      (((measurable_fst.comp hprev).prodMk
        (measurable_simplex_val.comp (measurable_snd.comp hprev))).prodMk
        (measurable_fst.comp hlast)))
      |>.prodMk ((hms.comp ((measurable_simplex_val.comp (measurable_snd.comp hprev)).prodMk
        ((measurable_stocHypergrad_sub hH hg hv η T).comp (hprev.prodMk hlast)))).subtype_mk)

omit [CompleteSpace E] in
/-- At outer round `k`, `alg3State ... k` is measurable and independent of the `k`-th round sample
`ξ k`. -/
lemma alg3State_meas_and_indep {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure Z} {H_approx : (Fin m → ℝ) → E →L[ℝ] E}
    (hH : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    {gradEst : Fin m → E → Z → E} (hg : ∀ j, StronglyMeasurable (Function.uncurry (gradEst j)))
    {valGradEst : E → Z → E} (hv : StronglyMeasurable (Function.uncurry valGradEst))
    (η α : ℝ) {T : ℕ} (θ₀ : E) (hm : 0 < m) {ξ : ℕ → Ω → (Fin T → Z) × Z}
    (hiid : IsIIDRoundSeq ν T P ξ) (k : ℕ) :
    Measurable (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k) ∧
      (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k) ⟂ᵢ[P] (ξ k) := by
  obtain ⟨hind, hmeas, _⟩ := isIIDRoundSeq_iff.mp hiid
  set w₀ : simplexSet m := ⟨uniformWeights m, uniformWeights_mem_simplexSet hm⟩
  have hm_st := measurable_alg3PrefixState hH hg hv η α T θ₀ w₀ k
  rw [funext (alg3State_eq_prefixState H_approx gradEst valGradEst η α T θ₀ hm ξ k)]
  refine ⟨hm_st.comp (measurable_pi_iff.mpr fun i ↦ hmeas i), ?_⟩
  exact (hind.indepFun_finset (Finset.range k) {k} (by simp) hmeas).comp
    (hm_st.comp (measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply ⟨i, Finset.mem_range.mpr i.isLt⟩))
    (measurable_pi_apply ⟨k, Finset.mem_singleton_self k⟩)

/-- Almost-everywhere round-conditional expectation bound for a joint functional
`Φ (alg3State ... k ω, ξ k ω)`. -/
lemma integral_alg3_round_ae_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν] {σ η α : ℝ} {T : ℕ}
    {ℓ : Fin m → E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E} {gradEst : Fin m → E → Z → E}
    {valGradEst : E → Z → E} {ξ : ℕ → Ω → (Fin T → Z) × Z}
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (hv_meas : StronglyMeasurable (Function.uncurry valGradEst))
    (hH_meas : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    (hiid : IsIIDRoundSeq ν T P ξ) (hm : 0 < m) (θ₀ : E) (k : ℕ)
    {Good : Set (E × simplexSet m)} (hGood : MeasurableSet Good)
    (hgood : ∀ᵐ ω ∂P, alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω ∈ Good)
    {Φ : (E × simplexSet m) × ((Fin T → Z) × Z) → ℝ} (hΦ_meas : StronglyMeasurable Φ)
    (hΦ_y : ∀ st ∈ Good, Integrable (fun s ↦ Φ (st, s)) (roundMeasure ν T))
    {M B : E × simplexSet m → ℝ} (hM_meas : Measurable M)
    (hM_int : Integrable (fun ω ↦ M (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω)) P)
    (hB_int : Integrable (fun ω ↦ B (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω)) P)
    (hΦ_abs : ∀ st ∈ Good, ∫ s, |Φ (st, s)| ∂(roundMeasure ν T) ≤ M st)
    (hΦ_le : ∀ st ∈ Good, ∫ s, Φ (st, s) ∂(roundMeasure ν T) ≤ B st) :
    Integrable (fun ω ↦ Φ (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, ξ k ω)) P ∧
      ∫ ω, Φ (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, ξ k ω) ∂P ≤
        ∫ ω, B (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω) ∂P := by
  obtain ⟨hst_k, hind_k⟩ :=
    alg3State_meas_and_indep hH_meas (fun j ↦ oracle_meas (horacle j)) hv_meas η α θ₀ hm hiid k
  have hmp := measurePreserving_prod_of_indepFun hind_k hst_k ((isIIDRoundSeq_iff.mp hiid).2.1 k)
    ((isIIDRoundSeq_iff.mp hiid).2.2 k)
  set μX := Measure.map (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k) P
  have : IsProbabilityMeasure μX :=
    ⟨by rw [Measure.map_apply hst_k MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hgood_X : ∀ᵐ st ∂μX, st ∈ Good := (ae_map_iff hst_k.aemeasurable hGood).mpr hgood
  have hM_map := (integrable_map_measure hM_meas.aestronglyMeasurable hst_k.aemeasurable).mpr hM_int
  have hΦ_prod : Integrable Φ (μX.prod (roundMeasure ν T)) :=
    (integrable_prod_iff hΦ_meas.aestronglyMeasurable).mpr ⟨hgood_X.mono hΦ_y,
      hM_map.mono' (hΦ_meas.norm.integral_prod_right').aestronglyMeasurable
        (hgood_X.mono fun st hst ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          simpa only [Real.norm_eq_abs] using hΦ_abs st hst)⟩
  have heq : ∫ ω, Φ (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, ξ k ω) ∂P =
      ∫ ω, (∫ s, Φ (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω, s)
        ∂(roundMeasure ν T)) ∂P := by
    rw [← integral_map_of_stronglyMeasurable hmp.measurable hΦ_meas, hmp.map_eq,
      integral_prod Φ hΦ_prod,
      integral_map_of_stronglyMeasurable hst_k hΦ_meas.integral_prod_right']
  have hint_in := hM_int.mono'
    ((hΦ_meas.integral_prod_right').comp_measurable hst_k).aestronglyMeasurable
    (hgood.mono fun _ hω ↦ by
      rw [Real.norm_eq_abs]; exact abs_integral_le_integral_abs.trans (hΦ_abs _ hω))
  exact ⟨hmp.integrable_comp_of_integrable hΦ_prod,
    heq.trans_le (integral_mono_ae hint_in hB_int (hgood.mono fun _ hω ↦ hΦ_le _ hω))⟩

omit [BorelSpace E] [SecondCountableTopology E] in
private lemma single_step_sgd_sq_le {m : ℕ} {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L σ : ℝ} {ℓ : Fin m → E → ℝ} {gradEst : Fin m → E → Z → E}
    (hcurv : HasDomainCurvature μ L ℓ)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2) (θ : E) :
    Integrable (fun y : Z ↦ ‖(θ - η • ∑ j : Fin m, w j • gradEst j θ y) - thetaStar ℓ w‖ ^ 2) ν ∧
      ∫ y : Z, ‖(θ - η • ∑ j : Fin m, w j • gradEst j θ y) - thetaStar ℓ w‖ ^ 2 ∂ν ≤
        (1 - η * μ) * ‖θ - thetaStar ℓ w‖ ^ 2 + η ^ 2 * σ ^ 2 := by
  obtain ⟨hw_nn, hw_sum⟩ := mem_simplexSet_iff.mp hw
  set gHat : Z → E := fun y ↦ ∑ j : Fin m, w j • gradEst j θ y
  set gTrue : E := ∇ (trainLoss ℓ w) θ; set dDet : E := (θ - η • gTrue) - thetaStar ℓ w
  have hgHat_int : Integrable gHat ν := integrable_finsetSum Finset.univ
    (f := fun j y ↦ w j • gradEst j θ y) fun j _ ↦ (oracle_int (horacle j) θ).smul (w j)
  have hξ_int : Integrable (fun y ↦ gHat y - gTrue) ν := hgHat_int.sub (integrable_const _)
  have hξ_mean0 : ∫ y, (gHat y - gTrue) ∂ν = 0 := by
    rw [integral_sub hgHat_int (integrable_const _), integral_finsetSum Finset.univ
      (f := fun j y ↦ w j • gradEst j θ y) fun j _ ↦ (oracle_int (horacle j) θ).smul (w j)]
    dsimp only [gTrue]; rw [gradient_trainLoss hcurv w θ, integral_const, probReal_univ, one_smul,
      sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_smul, oracle_mean (horacle j) θ]
  have hξ_dom : Integrable (fun y ↦ ∑ j : Fin m, w j * ‖gradEst j θ y - ∇ (ℓ j) θ‖ ^ 2) ν :=
    integrable_finsetSum Finset.univ (f := fun j y ↦ w j * ‖gradEst j θ y - ∇ (ℓ j) θ‖ ^ 2)
      fun j _ ↦ (oracle_var_int (horacle j) θ).const_mul (w j)
  have hξ_point : ∀ y : Z,
      ‖gHat y - gTrue‖ ^ 2 ≤ ∑ j : Fin m, w j * ‖gradEst j θ y - ∇ (ℓ j) θ‖ ^ 2 :=
    fun y ↦ by
      have htri : ‖gHat y - gTrue‖ ≤ ∑ j : Fin m, w j * ‖gradEst j θ y - ∇ (ℓ j) θ‖ := by
        rw [show gHat y - gTrue = ∑ j : Fin m, w j • (gradEst j θ y - ∇ (ℓ j) θ) by
          dsimp only [gHat, gTrue]; rw [gradient_trainLoss hcurv w θ, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm]
        refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul, Real.norm_of_nonneg (hw_nn j)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (simplex_sq_sum_le hw _)
  have hξ_sq_int : Integrable (fun y ↦ ‖gHat y - gTrue‖ ^ 2) ν :=
    hξ_dom.mono' (hξ_int.aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hξ_point y)
  have hξ_var : ∫ y, ‖gHat y - gTrue‖ ^ 2 ∂ν ≤ σ ^ 2 := by
    refine (integral_mono hξ_sq_int hξ_dom hξ_point).trans ?_
    rw [integral_finsetSum Finset.univ (f := fun j y ↦ w j * ‖gradEst j θ y - ∇ (ℓ j) θ‖ ^ 2)
      fun j _ ↦ (oracle_var_int (horacle j) θ).const_mul (w j)]
    refine (Finset.sum_le_sum (g := fun j ↦ w j * σ ^ 2) fun j _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, hw_sum, one_mul])
    rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (oracle_var_le (horacle j) θ) (hw_nn j)
  have hcross_int : Integrable (fun y ↦ 2 * η * ⟪dDet, gHat y - gTrue⟫_ℝ) ν :=
    ((innerSL ℝ dDet).integrable_comp hξ_int).const_mul (2 * η)
  have hcross0 : ∫ y, 2 * η * ⟪dDet, gHat y - gTrue⟫_ℝ ∂ν = 0 := by
    rw [integral_const_mul]; have hc := (innerSL ℝ dDet).integral_comp_comm hξ_int
    dsimp only [innerSL_apply_apply] at hc; rw [hc, hξ_mean0, inner_zero_right, mul_zero]
  have hexp : ∀ y : Z, ‖(θ - η • gHat y) - thetaStar ℓ w‖ ^ 2 =
      (‖dDet‖ ^ 2 - 2 * η * ⟪dDet, gHat y - gTrue⟫_ℝ) + η ^ 2 * ‖gHat y - gTrue‖ ^ 2 := fun y ↦ by
    rw [show (θ - η • gHat y) - thetaStar ℓ w = dDet - η • (gHat y - gTrue) by
      dsimp only [dDet]; rw [smul_sub]; abel, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg hη0, mul_pow]; ring
  have hsub_int : Integrable (fun y ↦ ‖dDet‖ ^ 2 - 2 * η * ⟪dDet, gHat y - gTrue⟫_ℝ) ν :=
    (integrable_const (‖dDet‖ ^ 2)).sub hcross_int
  refine ⟨(hsub_int.add (hξ_sq_int.const_mul (η ^ 2))).congr
    (Eventually.of_forall fun y ↦ by
      simp only [Pi.add_apply]; exact (hexp y).symm), ?_⟩
  rw [integral_congr_ae (Eventually.of_forall hexp),
    integral_add hsub_int (hξ_sq_int.const_mul (η ^ 2)),
    integral_sub (integrable_const _) hcross_int, hcross0, sub_zero,
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  linarith [norm_gradStep_trainLoss_sub_thetaStar_sq_le hcurv hw hη0 hη θ,
    mul_le_mul_of_nonneg_left hξ_var (sq_nonneg η)]

/-- Integrability and $L^2$ contraction bound for `stocInnerTraj` over steps $s \le T$. -/
lemma integrable_and_sq_stocInnerTraj {m : ℕ} {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L σ : ℝ} {ℓ : Fin m → E → ℝ} {gradEst : Fin m → E → Z → E}
    (hcurv : HasDomainCurvature μ L ℓ)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2)
    {T : ℕ} (θ₀ : E) {s : ℕ} (hs : s ≤ T) :
    Integrable (fun ζ : Fin T → Z ↦ ‖stocInnerTraj gradEst η T θ₀ w ζ s - thetaStar ℓ w‖ ^ 2)
        (Measure.pi fun _ : Fin T ↦ ν) ∧
      ∫ ζ : Fin T → Z, ‖stocInnerTraj gradEst η T θ₀ w ζ s - thetaStar ℓ w‖ ^ 2
          ∂(Measure.pi fun _ : Fin T ↦ ν) ≤
        (1 - η * μ / 2) ^ (2 * s) * ‖θ₀ - thetaStar ℓ w‖ ^ 2 + η * σ ^ 2 / μ := by
  have hμ_pos := (hasDomainCurvature_iff.mp hcurv).1
  have hvar_nn : 0 ≤ η * σ ^ 2 / μ := div_nonneg (mul_nonneg hη0 (sq_nonneg σ)) hμ_pos.le
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · refine ⟨(integrable_const 0).congr (Eventually.of_forall fun _ ↦ ?_), ?_⟩
    · dsimp only; rw [Subsingleton.elim (_ - _) (0 : E), norm_zero]; norm_num
    · simp_rw [show ∀ ζ : Fin T → Z, ‖stocInnerTraj gradEst η T θ₀ w ζ s - thetaStar ℓ w‖ ^ 2 = 0
        from fun _ ↦ by rw [Subsingleton.elim (_ - _) (0 : E), norm_zero]; norm_num, integral_zero]
      rw [Subsingleton.elim (θ₀ - _) (0 : E), norm_zero]; linarith
  · set μ_pi := Measure.pi fun _ : Fin T ↦ ν; have hg_meas := fun j ↦ oracle_meas (horacle j)
    have hfac_nn := (one_sub_mul_mu_nonneg hcurv hw hη0 hη).1
    have hq_nn : 0 ≤ 1 - η * μ / 2 := by linarith [mul_nonneg hη0 hμ_pos.le]
    induction s with
    | zero =>
      simp only [stocInnerTraj_zero, mul_zero, pow_zero, one_mul]
      exact ⟨integrable_const _, by
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]; linarith⟩
    | succ t ih =>
      have ht : t < T := Nat.lt_of_succ_le hs; obtain ⟨ih_int, ih_le⟩ := ih ht.le
      let Φ : E × Z → ℝ :=
        fun p ↦ ‖(p.1 - η • ∑ j : Fin m, w j • gradEst j p.1 p.2) - thetaStar ℓ w‖ ^ 2
      have hΦ_meas : StronglyMeasurable Φ :=
        (((measurable_fst.sub (measurable_const.smul (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.smul (hg_meas j).measurable))).sub measurable_const).norm.pow_const
          2).stronglyMeasurable
      have hX_meas := measurable_stocInnerTraj hg_meas η θ₀ w ht.le
      let M : E → ℝ := fun θ ↦ (1 - η * μ) * ‖θ - thetaStar ℓ w‖ ^ 2 + η ^ 2 * σ ^ 2
      have hM_int : Integrable (fun ζ ↦ M (stocInnerTraj gradEst η T θ₀ w ζ t)) μ_pi :=
        (ih_int.const_mul (1 - η * μ)).add (integrable_const _)
      have hstep := fun θ ↦ single_step_sgd_sq_le hcurv horacle hw hη0 hη θ
      obtain ⟨hint_next, heq_next⟩ := integral_of_indepFun
        (indepFun_stocInnerTraj_eval hg_meas η θ₀ w ht) hX_meas
        (measurable_pi_apply (⟨t, ht⟩ : Fin T))
        ((measurePreserving_eval (fun _ : Fin T ↦ ν) (⟨t, ht⟩ : Fin T)).map_eq) hΦ_meas
        (fun θ ↦ (hstep θ).1) (by fun_prop) hM_int fun θ ↦ by
          simpa only [show (fun y ↦ ‖Φ (θ, y)‖) = fun y ↦ Φ (θ, y) by
            ext y; exact Real.norm_of_nonneg (sq_nonneg _)] using (hstep θ).2
      rw [show (fun ζ : Fin T → Z ↦
          ‖stocInnerTraj gradEst η T θ₀ w ζ (t + 1) - thetaStar ℓ w‖ ^ 2) =
          fun ζ ↦ Φ (stocInnerTraj gradEst η T θ₀ w ζ t, ζ ⟨t, ht⟩) by
        ext ζ; rw [stocInnerTraj_succ_of_lt gradEst η θ₀ w ζ ht]]
      refine ⟨hint_next, ?_⟩; rw [heq_next]
      have hint_in : Integrable (fun ζ ↦ ∫ y, Φ (stocInnerTraj gradEst η T θ₀ w ζ t, y) ∂ν)
          μ_pi := hM_int.mono'
        ((hΦ_meas.integral_prod_right').comp_measurable hX_meas).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]; exact (hstep _).2)
      have h1 := integral_mono hint_in hM_int fun _ ↦ (hstep _).2
      dsimp only [M] at h1; rw [integral_add (ih_int.const_mul _) (integrable_const _),
        integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
      have h1m_sq : 1 - η * μ ≤ (1 - η * μ / 2) ^ 2 := by nlinarith [sq_nonneg (η * μ / 2)]
      have hpow : (1 - η * μ) * (1 - η * μ / 2) ^ (2 * t) ≤ (1 - η * μ / 2) ^ (2 * (t + 1)) :=
        (mul_le_mul_of_nonneg_right h1m_sq (pow_nonneg hq_nn (2 * t))).trans_eq
          (by rw [← pow_add, show 2 + 2 * t = 2 * (t + 1) by ring])
      have hvar_id : (1 - η * μ) * (η * σ ^ 2 / μ) + η ^ 2 * σ ^ 2 = η * σ ^ 2 / μ := by
        have := hμ_pos.ne'; field_simp; ring
      nlinarith [mul_le_mul_of_nonneg_left ih_le hfac_nn,
        mul_le_mul_of_nonneg_right hpow (sq_nonneg ‖θ₀ - thetaStar ℓ w‖)]

/-- Inner SGD second-moment contraction. -/
theorem integral_norm_stocInnerTraj_sub_thetaStar_sq_le {m : ℕ} {ν : Measure Z}
    [IsProbabilityMeasure ν] {μ L σ : ℝ} {ℓ : Fin m → E → ℝ}
    {gradEst : Fin m → E → Z → E} (hcurv : HasDomainCurvature μ L ℓ)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2)
    {T : ℕ} (θ₀ : E) {s : ℕ} (hs : s ≤ T) :
    ∫ ζ : Fin T → Z, ‖stocInnerTraj gradEst η T θ₀ w ζ s - thetaStar ℓ w‖ ^ 2
      ∂(Measure.pi fun _ : Fin T ↦ ν) ≤
      (1 - η * μ / 2) ^ (2 * s) * ‖θ₀ - thetaStar ℓ w‖ ^ 2 + η * σ ^ 2 / μ :=
  (integrable_and_sq_stocInnerTraj hcurv horacle hw hη0 hη θ₀ hs).2

/-- Inner SGD expected distance contraction. -/
theorem integral_norm_stocInnerTraj_sub_thetaStar_le {m : ℕ} {ν : Measure Z}
    [IsProbabilityMeasure ν] {μ L σ : ℝ} {ℓ : Fin m → E → ℝ}
    {gradEst : Fin m → E → Z → E} (hcurv : HasDomainCurvature μ L ℓ)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ μ / L ^ 2)
    {T : ℕ} (θ₀ : E) {s : ℕ} (hs : s ≤ T) :
    ∫ ζ : Fin T → Z, ‖stocInnerTraj gradEst η T θ₀ w ζ s - thetaStar ℓ w‖
      ∂(Measure.pi fun _ : Fin T ↦ ν) ≤
      (1 - η * μ / 2) ^ s * ‖θ₀ - thetaStar ℓ w‖ + Real.sqrt η * σ / Real.sqrt μ := by
  have hμ_pos : 0 < μ := (hasDomainCurvature_iff.mp hcurv).1
  have hσ0 : 0 ≤ σ := by
    by_cases hm : 0 < m; · exact oracle_nonneg (horacle ⟨0, hm⟩)
    · obtain rfl := Nat.eq_zero_of_not_pos hm; exfalso
      have := (mem_simplexSet_iff.mp hw).2; simp at this
  have hvar_nn : 0 ≤ Real.sqrt η * σ / Real.sqrt μ := by positivity
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · simp_rw [show ∀ ζ : Fin T → Z, ‖stocInnerTraj gradEst η T θ₀ w ζ s - thetaStar ℓ w‖ = 0 from
      fun _ ↦ by rw [Subsingleton.elim (_ - _) (0 : E), norm_zero], integral_zero]
    rw [Subsingleton.elim (θ₀ - _) (0 : E), norm_zero]; linarith
  · have hθs := measurable_stocInnerTraj (fun j ↦ oracle_meas (horacle j)) η θ₀ w hs
    obtain ⟨hsq_int, hsq_le⟩ := integrable_and_sq_stocInnerTraj hcurv horacle hw hη0 hη θ₀ hs
    have hfac_nn : 0 ≤ 1 - η * μ / 2 := by
      linarith [(one_sub_mul_mu_nonneg hcurv hw hη0 hη).1, mul_nonneg hη0 hμ_pos.le]
    refine (integral_le_sqrt_integral_sq (fun _ ↦ norm_nonneg _)
      (hθs.sub measurable_const).norm.aestronglyMeasurable hsq_int).2.trans
      (sqrt_le_add_of_le_sq_add_sq (mul_nonneg (pow_nonneg hfac_nn s) (norm_nonneg _))
        hvar_nn (hsq_le.trans_eq ?_))
    rw [mul_pow, ← pow_mul, mul_comm s 2, div_pow, mul_pow,
      Real.sq_sqrt hη0, Real.sq_sqrt hμ_pos.le]

/-- Second-moment disintegration for a stochastic gradient oracle evaluated along
`stocInnerTraj`. -/
lemma integrable_gradEst_comp_sq {m : ℕ} {ν : Measure Z} [IsProbabilityMeasure ν]
    {μ L L_f σ η : ℝ} {ℓ : Fin m → E → ℝ} {f : E → ℝ} {gradEst : Fin m → E → Z → E}
    {fEst : E → Z → E} (hcurv : HasDomainCurvature μ L ℓ)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (hf_lip : TauCeti.HasLipschitzGrad L_f f (∇ f))
    (hf_oracle : IsUnbiasedBoundedVarOracle ν σ f fEst)
    {w : Fin m → ℝ} (hw : w ∈ simplexSet m) (hη0 : 0 ≤ η) (hη_curv : η ≤ μ / L ^ 2)
    {T r : ℕ} (θ₀ : E) (hr : r < T) :
    Integrable (fun ζ : Fin T → Z ↦ ‖fEst (stocInnerTraj gradEst η T θ₀ w ζ r) (ζ ⟨r, hr⟩)‖ ^ 2)
        (Measure.pi fun _ : Fin T ↦ ν) ∧
      ∫ ζ : Fin T → Z, ‖fEst (stocInnerTraj gradEst η T θ₀ w ζ r) (ζ ⟨r, hr⟩)‖ ^ 2
          ∂(Measure.pi fun _ : Fin T ↦ ν) =
        ∫ ζ : Fin T → Z, (∫ y, ‖fEst (stocInnerTraj gradEst η T θ₀ w ζ r) y‖ ^ 2 ∂ν)
          ∂(Measure.pi fun _ : Fin T ↦ ν) := by
  have hg_meas := fun j ↦ oracle_meas (horacle j)
  have hθr_meas := measurable_stocInnerTraj hg_meas η θ₀ w hr.le
  obtain ⟨hsqr_int, _⟩ := integrable_and_sq_stocInnerTraj hcurv horacle hw hη0 hη_curv θ₀ hr.le
  let Φg : E × Z → ℝ := fun p ↦ ‖fEst p.1 p.2‖ ^ 2
  have hΦg_meas : StronglyMeasurable Φg :=
    (((oracle_meas hf_oracle).measurable.norm).pow_const 2).stronglyMeasurable
  let Mg : E → ℝ :=
    fun θ ↦ σ ^ 2 + 2 * ‖∇ f (thetaStar ℓ w)‖ ^ 2 + 2 * L_f ^ 2 * ‖θ - thetaStar ℓ w‖ ^ 2
  have hΦg_le : ∀ θ : E, ∫ y, ‖Φg (θ, y)‖ ∂ν ≤ Mg θ := fun θ ↦ by
    rw [show (fun y ↦ ‖Φg (θ, y)‖) = fun y ↦ ‖fEst θ y‖ ^ 2 by
      ext; exact Real.norm_of_nonneg (sq_nonneg _), integral_norm_gradEst_sq_eq hf_oracle θ]
    have hl := hf_lip.lipschitz θ (thetaStar ℓ w)
    have hgn : ‖∇ f θ‖ ≤ ‖∇ f (thetaStar ℓ w)‖ + L_f * ‖θ - thetaStar ℓ w‖ := by
      linarith [norm_sub_norm_le (∇ f θ) (∇ f (thetaStar ℓ w))]
    dsimp only [Mg]; nlinarith [pow_le_pow_left₀ (norm_nonneg _) hgn 2, oracle_var_le hf_oracle θ,
      sq_nonneg (‖∇ f (thetaStar ℓ w)‖ - L_f * ‖θ - thetaStar ℓ w‖)]
  exact integral_of_indepFun (indepFun_stocInnerTraj_eval hg_meas η θ₀ w hr) hθr_meas
    (measurable_pi_apply (⟨r, hr⟩ : Fin T))
    ((measurePreserving_eval (fun _ : Fin T ↦ ν) (⟨r, hr⟩ : Fin T)).map_eq) hΦg_meas
    (integrable_norm_gradEst_sq hf_oracle) (by fun_prop)
    ((integrable_const _).add (hsqr_int.const_mul _)) hΦg_le

/-- Almost-sure sample-path noise bound along a single inner stochastic trajectory. -/
lemma ae_round_noise_le {m : ℕ} {ν : Measure Z} [IsProbabilityMeasure ν] {μ L σ : ℝ}
    {ℓ : Fin m → E → ℝ} {gradEst : Fin m → E → Z → E} (hcurv : HasDomainCurvature μ L ℓ)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (has_noise : ∀ j, HasAlmostSureNoiseBound ν σ (ℓ j) (gradEst j))
    (η : ℝ) (T : ℕ) (θ_start : E) (w : Fin m → ℝ) :
    ∀ᵐ ζ ∂(Measure.pi fun _ : Fin T ↦ ν), ∀ (t : Fin T) (j : Fin m),
      ‖gradEst j (stocInnerTraj gradEst η T θ_start w ζ t) (ζ t) -
        ∇ (ℓ j) (stocInnerTraj gradEst η T θ_start w ζ t)‖ ≤ σ := by
  have hg_meas := fun j ↦ oracle_meas (horacle j)
  have hdom := (hasDomainCurvature_iff.mp hcurv).2.2
  rw [ae_all_iff]; intro t; rw [ae_all_iff]; intro j
  exact ae_of_indepFun (indepFun_stocInnerTraj_eval hg_meas η θ_start w t.isLt)
    (measurable_stocInnerTraj hg_meas η θ_start w t.isLt.le) (measurable_pi_apply t)
    ((measurePreserving_eval (fun _ : Fin T ↦ ν) t).map_eq)
    (((hg_meas j).measurable.sub ((continuous_of_hasLipschitzGrad (hdom j).2.2).measurable.comp
      measurable_fst)).norm measurableSet_Iic)
    fun θ ↦ (hasAlmostSureNoiseBound_iff.mp (has_noise j)).2 θ

private lemma ae_alg3_round_noise {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν] {μ L σ η α : ℝ} {T : ℕ}
    {ℓ : Fin m → E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E} {gradEst : Fin m → E → Z → E}
    {valGradEst : E → Z → E} {ξ : ℕ → Ω → (Fin T → Z) × Z} (hcurv : HasDomainCurvature μ L ℓ)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (has_noise : ∀ j, HasAlmostSureNoiseBound ν σ (ℓ j) (gradEst j))
    (hv_meas : StronglyMeasurable (Function.uncurry valGradEst))
    (hH_meas : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    (hiid : IsIIDRoundSeq ν T P ξ) (hm : 0 < m) (θ₀ : E) (k : ℕ) :
    ∀ᵐ ω ∂P, ∀ (s : Fin T) (j : Fin m),
      ‖gradEst j (stocInnerTraj gradEst η T
          (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω).1
          (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω).2.1 (ξ k ω).1 s) ((ξ k ω).1 s) -
        ∇ (ℓ j) (stocInnerTraj gradEst η T
          (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω).1
          (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω).2.1 (ξ k ω).1 s)‖ ≤ σ := by
  have hdom := (hasDomainCurvature_iff.mp hcurv).2.2
  have hg_meas := fun j ↦ oracle_meas (horacle j)
  obtain ⟨hX_k, hind_k⟩ := alg3State_meas_and_indep hH_meas hg_meas hv_meas η α θ₀ hm hiid k
  have hξ_k := (isIIDRoundSeq_iff.mp hiid).2.1 k
  have hmap_k : Measure.map (fun ω ↦ (ξ k ω).1) P = Measure.pi (fun _ : Fin T ↦ ν) := by
    rw [← Function.comp_def Prod.fst (ξ k), ← Measure.map_map measurable_fst hξ_k,
      (isIIDRoundSeq_iff.mp hiid).2.2 k, roundMeasure_def, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hset_k : MeasurableSet {p : (E × simplexSet m) × (Fin T → Z) | ∀ (s : Fin T) (j : Fin m),
      ‖gradEst j (stocInnerTraj gradEst η T p.1.1 p.1.2.1 p.2 s) (p.2 s) -
        ∇ (ℓ j) (stocInnerTraj gradEst η T p.1.1 p.1.2.1 p.2 s)‖ ≤ σ} := by
    rw [show {p : (E × simplexSet m) × (Fin T → Z) | ∀ (s : Fin T) (j : Fin m),
        ‖gradEst j (stocInnerTraj gradEst η T p.1.1 p.1.2.1 p.2 s) (p.2 s) -
          ∇ (ℓ j) (stocInnerTraj gradEst η T p.1.1 p.1.2.1 p.2 s)‖ ≤ σ} =
      ⋂ (s : Fin T) (j : Fin m),
        {p | ‖gradEst j (stocInnerTraj gradEst η T p.1.1 p.1.2.1 p.2 s) (p.2 s) -
          ∇ (ℓ j) (stocInnerTraj gradEst η T p.1.1 p.1.2.1 p.2 s)‖ ≤ σ} by ext; simp]
    refine MeasurableSet.iInter fun s ↦ MeasurableSet.iInter fun j ↦ ?_
    have hθs := (measurable_stocInnerTraj_uncurry hg_meas η s.isLt.le).comp
      (((measurable_fst.comp measurable_fst).prodMk
        (measurable_simplex_val.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
    exact (((hg_meas j).measurable.comp (hθs.prodMk ((measurable_pi_apply s).comp
      measurable_snd))).sub
      ((continuous_of_hasLipschitzGrad (hdom j).2.2).measurable.comp hθs)).norm measurableSet_Iic
  exact ae_of_indepFun (hind_k.comp measurable_id measurable_fst) hX_k
    (measurable_fst.comp hξ_k) hmap_k hset_k
    fun st ↦ ae_round_noise_le hcurv horacle has_noise η T st.1 st.2.1

/-- Almost-sure distance bound `‖θ_{k,0} - θ^*(w_k)‖ ≤ (2 / 3) * stocTubeRadius` for Algorithm 3
at every round `k`. -/
lemma ae_alg3State_dist_le {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν] {μ L D σ η α : ℝ} {T : ℕ}
    {ℓ : Fin m → E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E} {gradEst : Fin m → E → Z → E}
    {valGradEst : E → Z → E} {ξ : ℕ → Ω → (Fin T → Z) × Z} (hcurv : HasDomainCurvature μ L ℓ)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (has_noise : ∀ j, HasAlmostSureNoiseBound ν σ (ℓ j) (gradEst j))
    (hv_meas : StronglyMeasurable (Function.uncurry valGradEst))
    (hH_meas : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    (hiid : IsIIDRoundSeq ν T P ξ) (hm : 0 < m) (hT : 0 < T) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D)
    (hη_low : Real.log 9 / (μ * (T : ℝ)) ≤ η) (hη_curv : η ≤ μ / L ^ 2) (θ₀ : E) (k : ℕ) :
    ∀ᵐ ω ∂P, ‖(alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω).1 -
      thetaStar ℓ (alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω).2.1‖ ≤
        2 / 3 * stocTubeRadius ℓ μ L D σ θ₀ := by
  obtain ⟨hμ, _, _⟩ := hasDomainCurvature_iff.mp hcurv
  have hσ0 := (hasAlmostSureNoiseBound_iff.mp (has_noise ⟨0, hm⟩)).1
  have hη0 : 0 ≤ η :=
    (div_pos (Real.log_pos (by norm_num)) (mul_pos hμ (Nat.cast_pos.mpr hT))).le.trans hη_low
  set R := stocTubeRadius ℓ μ L D σ θ₀
  have hR_init : ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ≤ R / 3 := by
    dsimp only [R]; rw [stocTubeRadius_def]
    linarith [le_max_left ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D + 2 * σ / μ)]
  have hR_Bσ : (2 * L / μ + 1) * D + 2 * σ / μ ≤ R / 3 := by
    dsimp only [R]; rw [stocTubeRadius_def]
    linarith [le_max_right ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D + 2 * σ / μ)]
  induction k with
  | zero =>
    exact Eventually.of_forall fun _ ↦ by
      simp only [alg3State, alg3Theta_zero_zero, alg3Weights_zero]
      linarith [norm_nonneg (θ₀ - thetaStar ℓ (uniformWeights m))]
  | succ r ih =>
    refine (ih.and (ae_alg3_round_noise (η := η) (α := α) hcurv horacle has_noise hv_meas hH_meas
      hiid hm θ₀ r)).mono fun ω ⟨hih, hnr⟩ ↦ ?_
    set str := alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ r ω
    set str1 := alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ (r + 1) ω
    have h1 : str1.1 = stocInnerTraj gradEst η T str.1 str.2.1 (ξ r ω).1 T := by
      dsimp [str1, str, alg3State]; rw [alg3Theta_succ_zero, alg3Theta_eq_stocInnerTraj]
    rw [h1]; rcases subsingleton_or_nontrivial E with hsub | hnt
    · rw [Subsingleton.elim (_ - _) (0 : E), norm_zero]
      linarith [norm_nonneg (θ₀ - thetaStar ℓ (uniformWeights m))]
    · have hq0 : 0 ≤ 1 - η * μ / 2 := by
        linarith [(one_sub_mul_mu_nonneg hcurv str.2.2 hη0 hη_curv).1, mul_nonneg hη0 hμ.le]
      have hqT := pow_one_sub_half_le_third hμ hT hq0 hη_low
      have hstepT := sample_path_stocInnerTraj_le hcurv hσ0 str.2.2 hη0 hη_curv str.1 hnr le_rfl
      have hw_dist := norm_thetaStar_sub_thetaStar_le hcurv hD hdist str.2.2 str1.2.2
      have htri := norm_sub_le
        (stocInnerTraj gradEst η T str.1 str.2.1 (ξ r ω).1 T - thetaStar ℓ str.2.1)
        (thetaStar ℓ str1.2.1 - thetaStar ℓ str.2.1)
      rw [sub_sub_sub_cancel_right, norm_sub_rev (thetaStar ℓ str1.2.1)] at htri
      nlinarith [norm_nonneg (str.1 - thetaStar ℓ str.2.1),
        show 0 ≤ (2 * L / μ + 1) * D by positivity]

/-- Sample-path trajectory-tube invariance for Algorithm 3: every iterate $\theta_{k,t}(\omega)$
($k \ge 0$, $t \le T$) almost surely belongs to `trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀)`. -/
theorem ae_alg3Theta_mem_trajectoryTube {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ν : Measure Z} [IsProbabilityMeasure ν] {μ L D σ η α : ℝ} {T : ℕ}
    {ℓ : Fin m → E → ℝ} {H_approx : (Fin m → ℝ) → E →L[ℝ] E} {gradEst : Fin m → E → Z → E}
    {valGradEst : E → Z → E} {ξ : ℕ → Ω → (Fin T → Z) × Z} (hcurv : HasDomainCurvature μ L ℓ)
    (horacle : ∀ j, IsUnbiasedBoundedVarOracle ν σ (ℓ j) (gradEst j))
    (has_noise : ∀ j, HasAlmostSureNoiseBound ν σ (ℓ j) (gradEst j))
    (hv_meas : StronglyMeasurable (Function.uncurry valGradEst))
    (hH_meas : StronglyMeasurable (fun p : simplexSet m × E ↦ H_approx p.1.1 p.2))
    (hiid : IsIIDRoundSeq ν T P ξ) (hm : 0 < m) (hT : 0 < T) (hD : 0 ≤ D)
    (hdist : ∀ i j : Fin m, ‖domainOpt ℓ i - domainOpt ℓ j‖ ≤ D)
    (hη_low : Real.log 9 / (μ * (T : ℝ)) ≤ η) (hη_curv : η ≤ μ / L ^ 2)
    (θ₀ : E) (k : ℕ) {t : ℕ} (ht : t ≤ T) :
    ∀ᵐ ω ∂P, alg3Theta H_approx gradEst valGradEst η α T θ₀ (uniformWeights m) ξ k t ω ∈
      trajectoryTube ℓ (stocTubeRadius ℓ μ L D σ θ₀) := by
  obtain ⟨hμ, _, _⟩ := hasDomainCurvature_iff.mp hcurv
  have hσ0 := (hasAlmostSureNoiseBound_iff.mp (has_noise ⟨0, hm⟩)).1
  have hη0 : 0 ≤ η :=
    (div_pos (Real.log_pos (by norm_num)) (mul_pos hμ (Nat.cast_pos.mpr hT))).le.trans hη_low
  set R := stocTubeRadius ℓ μ L D σ θ₀
  have hR0 : 0 ≤ R := by
    dsimp only [R]; rw [stocTubeRadius_def]
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (le_max_left _ _))
  have hR_Bσ : (2 * L / μ + 1) * D + 2 * σ / μ ≤ R / 3 := by
    dsimp only [R]; rw [stocTubeRadius_def]
    linarith [le_max_right ‖θ₀ - thetaStar ℓ (uniformWeights m)‖ ((2 * L / μ + 1) * D + 2 * σ / μ)]
  refine ((ae_alg3State_dist_le (η := η) (α := α) hcurv horacle has_noise hv_meas hH_meas hiid hm
    hT hD hdist hη_low hη_curv θ₀ k).and
    (ae_alg3_round_noise (η := η) (α := α) hcurv horacle has_noise hv_meas hH_meas hiid hm θ₀
      k)).mono fun ω ⟨hsk, hnk⟩ ↦ ?_
  set stk := alg3State H_approx gradEst valGradEst η α T θ₀ hm ξ k ω
  rw [mem_trajectoryTube_iff]; refine ⟨stk.2.1, stk.2.2, ?_⟩; rw [alg3Theta_eq_stocInnerTraj]
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · rw [Subsingleton.elim (_ - _) (0 : E), norm_zero]; exact hR0
  · have hq0 : 0 ≤ 1 - η * μ / 2 := by
      linarith [(one_sub_mul_mu_nonneg hcurv stk.2.2 hη0 hη_curv).1, mul_nonneg hη0 hμ.le]
    have hqt : (1 - η * μ / 2) ^ t ≤ 1 := pow_le_one₀ hq0 (by linarith [mul_nonneg hη0 hμ.le])
    have hstep := sample_path_stocInnerTraj_le hcurv hσ0 stk.2.2 hη0 hη_curv stk.1 hnk ht
    change ‖stocInnerTraj gradEst η T stk.1 stk.2.1 (ξ k ω).1 t - thetaStar ℓ stk.2.1‖ ≤ R
    nlinarith [norm_nonneg (stk.1 - thetaStar ℓ stk.2.1),
      show 0 ≤ (2 * L / μ + 1) * D by positivity]

end Trajectories
end Papers.arxiv_2602_19510
