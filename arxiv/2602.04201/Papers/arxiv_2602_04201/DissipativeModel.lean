module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanjie Tong, Peng Chen, "From Sparse
   Sensors to Continuous Fields: STRIDE for Spatiotemporal Reconstruction", arXiv:2602.04201
   (v1), https://arxiv.org/abs/2602.04201v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04201.Stability
public import PaperLib.Topology.MetricSpace.ManeProjection
public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal

import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Appendix A.2 Latent-Extension Counterexample and Infinite-Dimensional Dissipative Model

Formalizes two results on $X = C([0, 1], \mathbb{R})$ (`UnitIntervalFieldSpace`) for Yanjie Tong
and Peng Chen, *From Sparse Sensors to Continuous Fields: STRIDE for Spatiotemporal Reconstruction*
(`arXiv:2602.04201v1`), under standard Lean axioms:

1. **Appendix A.2 counterexample**: Imposing the decoder bound only on $\Omega \times Z$ rather
   than a compact neighborhood of $Z = E(\mathcal{A}_X)$ allows `Real.sigmoid` single-hidden-layer
   networks $\mathcal{G}, \mathcal{F}$ to satisfy both bounds ($\le \delta$ on $Y$,
   $\le \varepsilon / 2$ on $\Omega \times Z$) with
   $\|\hat{\boldsymbol{x}} - T(\boldsymbol{y})\| > \varepsilon$.
2. **Infinite-dimensional dissipative non-vacuity**: A parametric dissipative contraction on $X$
   with one boundary sensor exhibits $\alpha(0) > 0$ at $k = 0$, bi-Lipschitz observability at
   $k = 1$, $1 \le \overline{\dim}_{\mathrm{B}}(\mathcal{A}_X) \le 2$, Lipschitz reconstruction
   stability, and Mañé projection into $\mathbb{R}^5$.

## Main declarations

- `Papers.arxiv_2602_04201.unitIntervalDomain`,
  `Papers.arxiv_2602_04201.UnitIntervalFieldSpace`,
  `Papers.arxiv_2602_04201.not_finiteDimensional_continuousMap_unitInterval`,
  `Papers.arxiv_2602_04201.counterexampleEncoderNet`,
  `Papers.arxiv_2602_04201.counterexampleDecoderNet`,
  `Papers.arxiv_2602_04201.appendixA2_unextended_latent_counterexample`,
  `Papers.arxiv_2602_04201.dissipativeMap`, `Papers.arxiv_2602_04201.dissipativeAugmentedSet`,
  `Papers.arxiv_2602_04201.dissipativeDelayInverse`,
  `Papers.arxiv_2602_04201.infiniteDim_dissipative_parametric_nonvacuity`.

## Source correspondence

- `templateArxiv.tex` (`arXiv:2602.04201v1`): Sections 3.1--3.4, Appendix A.2, Remark A.1.

## Formalization Notes

Provides the compiling genuine-carrier counterexample in `README.md#formalization-notes` for
Appendix A.2.
-/

public section

open Filter Function Metric NeuralNetwork Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2602_04201

/-! ### 1. Unit-Interval Spatial Domain and Infinite-Dimensionality of $C(\Omega, \mathbb{R}^1)$ -/

/-- One-dimensional Euclidean vector with single coordinate `t`. -/
def euclid1 (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ t
lemma euclid1_def (t : ℝ) : euclid1 t = WithLp.toLp 2 (fun _ : Fin 1 ↦ t) := by rfl
@[simp, grind =] lemma ofLp_euclid1_apply (t : ℝ) (i : Fin 1) : (euclid1 t).ofLp i = t := by rfl
@[simp, grind =] private lemma euclid1_zero : euclid1 0 = 0 := by ext i; simp
private lemma euclid1_sub (s t : ℝ) : euclid1 (s - t) = euclid1 s - euclid1 t := by ext i; simp
@[simp, grind =] private lemma norm_euclid1 (t : ℝ) : ‖euclid1 t‖ = |t| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
  change Real.sqrt (‖t‖ ^ 2) = |t|; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
private lemma norm_euclid1_eq (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v.ofLp 0| := by
  conv_lhs => rw [show v = euclid1 (v.ofLp 0) by ext i; rw [Subsingleton.elim i 0]; rfl]
  exact norm_euclid1 (v.ofLp 0)

/-- The compact unit-interval spatial domain $\Omega := \{v \in \mathbb{R}^1 : v_0 \in [0, 1]\}$. -/
def unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {v : EuclideanSpace ℝ (Fin 1) | v.ofLp 0 ∈ Set.Icc (0 : ℝ) 1}
lemma unitIntervalDomain_def :
    unitIntervalDomain = {v : EuclideanSpace ℝ (Fin 1) | v.ofLp 0 ∈ Set.Icc (0 : ℝ) 1} := by rfl
@[simp, grind =] lemma mem_unitIntervalDomain_iff {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ unitIntervalDomain ↔ v.ofLp 0 ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Compactness of `unitIntervalDomain` in `EuclideanSpace ℝ (Fin 1)`. -/
theorem isCompact_unitIntervalDomain : IsCompact unitIntervalDomain := by
  have heq : unitIntervalDomain = euclid1 '' Set.Icc (0 : ℝ) 1 := by
    ext v; refine ⟨fun hv ↦ ⟨v.ofLp 0, hv, by ext i; rw [Subsingleton.elim i 0]; rfl⟩, ?_⟩
    rintro ⟨t, ht, rfl⟩; exact ht
  exact heq ▸ isCompact_Icc.image
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id))

/-- Left endpoint sensor location $\xi_0 = (0) \in \Omega$. -/
def leftSensorPt : ↥unitIntervalDomain := ⟨euclid1 0, by simp⟩
/-- Right endpoint sensor location $\xi_1 = (1) \in \Omega$. -/
def rightSensorPt : ↥unitIntervalDomain := ⟨euclid1 1, by simp⟩
/-- `CompactSpace` instance on `↥unitIntervalDomain`. -/
instance instCompactSpaceUnitIntervalDomain : CompactSpace ↥unitIntervalDomain :=
  isCompact_iff_compactSpace.mp isCompact_unitIntervalDomain
/-- `Nonempty` instance on `↥unitIntervalDomain`. -/
instance instNonemptyUnitIntervalDomain : Nonempty ↥unitIntervalDomain := ⟨rightSensorPt⟩
/-- Infinite-dimensional Banach state space $X := C(\Omega, \mathbb{R}^1)$ on $\Omega = [0, 1]$. -/
abbrev UnitIntervalFieldSpace : Type := C(↥unitIntervalDomain, EuclideanSpace ℝ (Fin 1))

private noncomputable def bumpField (n : ℕ) : UnitIntervalFieldSpace :=
  ⟨fun ξ ↦ euclid1 (max 0 (1 - |((2 : ℝ) ^ (n + 3)) * ξ.1.ofLp 0 - 6|)),
    (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun _ ↦ continuous_const.max <|
      continuous_const.sub ((continuous_const.mul (((continuous_apply (0 : Fin 1)).comp
        (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)).sub continuous_const).abs⟩

private noncomputable def dyadicCenter (n : ℕ) : ↥unitIntervalDomain :=
  ⟨euclid1 (3 / (2 : ℝ) ^ (n + 2)), by
    rw [mem_unitIntervalDomain_iff, ofLp_euclid1_apply]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (n + 2) :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩⟩

private lemma bumpField_eval_dyadicCenter (n m : ℕ) :
    ((bumpField n) (dyadicCenter m)).ofLp 0 = if n = m then 1 else 0 := by
  change max 0 (1 - |(2 : ℝ) ^ (n + 3) * (3 / (2 : ℝ) ^ (m + 2)) - 6|) = _
  split_ifs with hnm
  · subst hnm; have hne : (2 : ℝ) ^ (n + 2) ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ (n + 3) * (3 / (2 : ℝ) ^ (n + 2)) - 6 = 0 by
      rw [pow_succ (2 : ℝ) (n + 2)]; field_simp [hne]; ring, abs_zero, sub_zero,
      max_eq_right zero_le_one]
  · refine max_eq_left ?_; rcases lt_or_gt_of_ne hnm with hlt | hgt
    · have hdiv : (2 : ℝ) ^ (n + 3) / (2 : ℝ) ^ (m + 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (pow_le_pow_right₀ (by norm_num) (by omega))
      rw [mul_div_left_comm]; linarith [abs_of_nonpos (by linarith :
        3 * ((2 : ℝ) ^ (n + 3) / (2 : ℝ) ^ (m + 2)) - 6 ≤ 0)]
    · have hge3 : 3 * (2 : ℝ) ^ (m + 2) ≤ (2 : ℝ) ^ (n + 3) :=
        (mul_le_mul_of_nonneg_right (by norm_num : (3 : ℝ) ≤ 2 ^ 2) (by positivity)).trans <| by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h9 := (le_div_iff₀ (by positivity)).mpr hge3
      rw [mul_div_left_comm]; linarith [abs_of_nonneg (by nlinarith :
        0 ≤ 3 * ((2 : ℝ) ^ (n + 3) / (2 : ℝ) ^ (m + 2)) - 6)]

private lemma linearIndependent_bumpField : LinearIndependent ℝ bumpField := by
  rw [linearIndependent_iff']; intro s g hsum i hi
  have hval := congrArg (fun u : UnitIntervalFieldSpace ↦ (u (dyadicCenter i)).ofLp 0) hsum
  simp only [ContinuousMap.coe_sum, ContinuousMap.zero_apply, Finset.sum_apply,
    ContinuousMap.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, WithLp.ofLp_zero, Pi.zero_apply] at hval
  simpa only [bumpField_eval_dyadicCenter, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', hi, ↓reduceIte] using hval

/-- The Banach space $C(\Omega, \mathbb{R}^1)$ over $\Omega = [0, 1]$ is infinite-dimensional. -/
theorem not_finiteDimensional_continuousMap_unitInterval :
    ¬ FiniteDimensional ℝ UnitIntervalFieldSpace := fun _ ↦
  (not_lt_of_ge (by simpa [Cardinal.mk_nat] using linearIndependent_bumpField.cardinal_le_rank))
    (Module.rank_lt_aleph0 ℝ UnitIntervalFieldSpace)

/-! ### 2. Appendix A.2 Unextended-Latent-Domain Counterexample -/

section Counterexample

/-- Explicit `1 → 1 → 1` single-hidden-layer encoder outputting $\delta = (2\delta)\sigma(0)$. -/
def counterexampleEncoderNet (δ : ℝ) : ANN :=
  ANN.singleHiddenLayerMulti (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
    (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ 2 * δ)
lemma counterexampleEncoderNet_def (δ : ℝ) : counterexampleEncoderNet δ =
    ANN.singleHiddenLayerMulti (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ 2 * δ) := by rfl
@[simp, grind =] lemma inDim_counterexampleEncoderNet (δ : ℝ) :
    (counterexampleEncoderNet δ).inDim = 1 := by rfl
@[simp, grind =] lemma outDim_counterexampleEncoderNet (δ : ℝ) :
    (counterexampleEncoderNet δ).outDim = 1 := by rfl

/-- Evaluation of `counterexampleEncoderNet δ` under `Real.sigmoid` outputs `euclid1 δ`. -/
@[simp, grind =]
theorem realizeEuclidVec_counterexampleEncoderNet (δ : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    (counterexampleEncoderNet δ).realizeEuclidVec Real.sigmoid
      (inDim_counterexampleEncoderNet δ) (outDim_counterexampleEncoderNet δ) y = euclid1 δ := by
  ext i; rw [Subsingleton.elim i 0, ofLp_euclid1_apply]
  change (counterexampleEncoderNet δ).realizeAt Real.sigmoid
    (inDim_counterexampleEncoderNet δ) (outDim_counterexampleEncoderNet δ) y.ofLp 0 = δ
  rw [ANN.realizeAt_apply]
  let net1 : ANN := ANN.singleHiddenLayerMulti (0 : Matrix (Fin 1) (Fin 1) ℝ) 0
    (Matrix.of fun (_ : Fin 1) (_ : Fin 1) ↦ 2 * δ)
  have heq : (counterexampleEncoderNet δ).realize Real.sigmoid
      (castVec (inDim_counterexampleEncoderNet δ) y.ofLp)
      ((0 : Fin 1).cast (outDim_counterexampleEncoderNet δ).symm) =
      net1.realize Real.sigmoid y.ofLp (0 : Fin 1) := by rfl
  rw [heq]; dsimp only [net1]; rw [ANN.realize_singleHiddenLayerMulti_apply, Fin.sum_univ_one]
  simp only [Matrix.of_apply, Matrix.zero_mulVec, Pi.zero_apply, add_zero, Real.sigmoid_zero]; ring

/-- Explicit `2 → 2 → 1` spatial decoder vanishing on $\mathbb{R}^1 \times \{0\}$ while amplifying
nonzero latent perturbations by gain $M$. -/
def counterexampleDecoderNet (M : ℝ) : ANN :=
  ANN.singleHiddenLayerMulti
    (Matrix.of fun (i : Fin 2) (j : Fin 2) ↦ if i = 0 ∧ j = 1 then 1 else 0) 0
    (Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k = 0 then M else -M)
lemma counterexampleDecoderNet_def (M : ℝ) : counterexampleDecoderNet M =
    ANN.singleHiddenLayerMulti
      (Matrix.of fun (i : Fin 2) (j : Fin 2) ↦ if i = 0 ∧ j = 1 then 1 else 0) 0
      (Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k = 0 then M else -M) := by rfl
@[simp, grind =] lemma inDim_counterexampleDecoderNet (M : ℝ) :
    (counterexampleDecoderNet M).inDim = 2 := by rfl
@[simp, grind =] lemma outDim_counterexampleDecoderNet (M : ℝ) :
    (counterexampleDecoderNet M).outDim = 1 := by rfl

/-- Evaluation formula for `counterexampleDecoderNet M` under `Real.sigmoid`. -/
@[simp, grind =]
theorem realizeAt_counterexampleDecoderNet (M : ℝ) (ξ z : EuclideanSpace ℝ (Fin 1)) :
    WithLp.toLp 2 ((counterexampleDecoderNet M).realizeAt Real.sigmoid
      (inDim_counterexampleDecoderNet M) (outDim_counterexampleDecoderNet M)
      (Fin.append ξ.ofLp z.ofLp)) =
      euclid1 (M * (Real.sigmoid (z.ofLp 0) - Real.sigmoid 0)) := by
  ext i; rw [Subsingleton.elim i 0, ofLp_euclid1_apply]
  let net2 : ANN := ANN.singleHiddenLayerMulti
    (Matrix.of fun (i : Fin 2) (j : Fin 2) ↦ if i = 0 ∧ j = 1 then 1 else 0) 0
    (Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k = 0 then M else -M)
  change (counterexampleDecoderNet M).realizeAt Real.sigmoid
    (inDim_counterexampleDecoderNet M) (outDim_counterexampleDecoderNet M)
    (Fin.append ξ.ofLp z.ofLp) 0 = _
  have heq : (counterexampleDecoderNet M).realizeAt Real.sigmoid
      (inDim_counterexampleDecoderNet M) (outDim_counterexampleDecoderNet M)
      (Fin.append ξ.ofLp z.ofLp) 0 =
      net2.realize Real.sigmoid (Fin.append ξ.ofLp z.ofLp) (0 : Fin 1) := by rfl
  rw [heq]; dsimp only [net2]; rw [ANN.realize_singleHiddenLayerMulti_apply, Fin.sum_univ_two]
  have hmv0 : ((Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
      if i = 0 ∧ j = 1 then (1 : ℝ) else 0).mulVec (Fin.append ξ.ofLp z.ofLp)) 0 = z.ofLp 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    simpa using Fin.append_right ξ.ofLp z.ofLp 0
  have hmv1 : ((Matrix.of fun (i : Fin 2) (j : Fin 2) ↦
      if i = 0 ∧ j = 1 then (1 : ℝ) else 0).mulVec (Fin.append ξ.ofLp z.ofLp)) 1 = 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [hmv0, hmv1]; simp only [Matrix.of_apply, Pi.zero_apply, add_zero, ↓reduceIte,
    show ((1 : Fin 2) = 0) = False by simp]; ring

/-- **Unextended-Latent-Domain Counterexample**: On $X = C(\Omega, \mathbb{R}^1)$, for
$\varepsilon, \delta > 0$, the stationary system at lag $k = 0$ satisfies all hypotheses with
$E : X \to_L \mathbb{R}^1$ and $D \equiv 0$, yet `counterexampleEncoderNet` and
`counterexampleDecoderNet` satisfy both unextended approximation bounds ($\le \delta$ on $Y$
and $\le \varepsilon / 2$ on $\Omega \times Z$) while incurring error
$\varepsilon + 1 > \varepsilon$. -/
theorem appendixA2_unextended_latent_counterexample {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let ι := ContinuousLinearMap.id ℝ UnitIntervalFieldSpace
    let sensors : Fin 1 → ↥unitIntervalDomain := fun _ ↦ leftSensorPt
    let proj := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let P : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let F : EuclideanSpace ℝ (Fin 1) → UnitIntervalFieldSpace → UnitIntervalFieldSpace :=
      fun _ _ ↦ 0
    let A_fiber : EuclideanSpace ℝ (Fin 1) → Set UnitIntervalFieldSpace := fun _ ↦ {0}
    let A := augmentedInvariantSet P A_fiber
    let Ψ : EuclideanSpace ℝ (Fin ((0 + 1) * (1 * 1))) →
        AugmentedState 1 UnitIntervalFieldSpace := fun _ ↦ augPair 0 0
    let Y := delayWindowSet ι sensors proj F 0 A
    let E : UnitIntervalFieldSpace →L[ℝ] EuclideanSpace ℝ (Fin 1) := pointEvalCLM ι leftSensorPt
    let Z : Set (EuclideanSpace ℝ (Fin 1)) := E '' stateProjection A
    let E_inv : EuclideanSpace ℝ (Fin 1) → UnitIntervalFieldSpace := fun _ ↦ 0
    let H : EuclideanSpace ℝ (Fin ((0 + 1) * (1 * 1))) → EuclideanSpace ℝ (Fin 1) :=
      fun y ↦ E (endWindowState F 0 (Ψ y))
    let D : ↥unitIntervalDomain × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ (ι (E_inv p.2)) p.1
    let M : ℝ := (ε + 1) / (Real.sigmoid δ - Real.sigmoid 0)
    let G_nn := (counterexampleEncoderNet δ).realizeEuclidVec Real.sigmoid
      (inDim_counterexampleEncoderNet δ) (outDim_counterexampleEncoderNet δ)
    let F_nn : ↥unitIntervalDomain × EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun p ↦ WithLp.toLp 2 ((counterexampleDecoderNet M).realizeAt Real.sigmoid
        (inDim_counterexampleDecoderNet M) (outDim_counterexampleDecoderNet M)
        (Fin.append p.1.1.ofLp p.2.ofLp))
    IsCompact unitIntervalDomain ∧ ¬ FiniteDimensional ℝ UnitIntervalFieldSpace ∧
      IsForwardInvariantFamily P F A_fiber ∧ HasFiniteDimComplexity A ∧
      StableDelayObservability ι sensors proj F 0 A Ψ 1 1 ∧ ContinuousOn (endWindowState F 0) A ∧
      2 * Metric.realUpperBoxDim (stateProjection A) < (1 : ℝ) ∧ InjOn E (stateProjection A) ∧
      MapsTo E_inv Z (stateProjection A) ∧ ContinuousOn E_inv Z ∧
      (∀ x ∈ stateProjection A, E_inv (E x) = x) ∧ (∀ z ∈ Z, E (E_inv z) = z) ∧
      (∀ y ∈ Y, ∀ ξ : ↥unitIntervalDomain, reconstructOp ι F 0 Ψ y ξ = D (ξ, H y)) ∧
      (∀ y ∈ Y, ‖H y - G_nn y‖ ≤ δ) ∧
      (∀ ξ : ↥unitIntervalDomain, ∀ z ∈ Z, ‖D (ξ, z) - F_nn (ξ, z)‖ ≤ ε / 2) ∧
      ∃ y ∈ Y, ∃ ξ : ↥unitIntervalDomain,
        ε < ‖reconstructOp ι F 0 Ψ y ξ - strideEval G_nn F_nn y ξ‖ := by
  intro ι sensors proj P F A_fiber A Ψ Y E Z E_inv H D M G_nn F_nn
  have hA_eq : A = {augPair 0 0} := by
    ext a; simp only [A, mem_augmentedInvariantSet_iff, P, A_fiber, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ by rw [← augPair_fst_snd a, h1, h2], fun h ↦ by simp [h]⟩
  have hAX_eq : stateProjection A = {0} := by
    rw [stateProjection_def, hA_eq, image_singleton, snd_augPair]
  have hZ_eq : Z = {0} := by
    rw [show Z = E '' stateProjection A from rfl, hAX_eq, image_singleton, map_zero]
  have hΦ0 : forwardDelayMap ι sensors proj F 0 (augPair 0 0) = 0 := by
    ext r; rw [show r = finProdFinEquiv ((0 : Fin 1), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)))
      from Fin.ext (by omega), forwardDelayMap_apply_finProdFinEquiv,
      pointSensorMap_apply_finProdFinEquiv]; simp [ι, proj]
  have hY_eq : delayWindowSet ι sensors proj F 0 A = {0} := by
    rw [delayWindowSet_def, hA_eq, image_singleton, hΦ0]
  have hobs : StableDelayObservability ι sensors proj F 0 A Ψ 1 1 :=
    ⟨zero_lt_one, zero_lt_one, by rw [hA_eq]; exact injOn_singleton _ _,
      fun _ _ ↦ by rw [hA_eq]; exact mem_singleton _,
      fun a ha ↦ by rw [hA_eq, mem_singleton_iff] at ha; exact ha.symm,
      fun y hy ↦ by rw [hY_eq, mem_singleton_iff] at hy; rw [hy]; exact hΦ0,
      fun a ha a' ha' ↦ by rw [hA_eq, mem_singleton_iff] at ha ha'; simp [ha, ha'],
      fun y hy y' hy' ↦ by rw [hY_eq, mem_singleton_iff] at hy hy'; simp [Ψ, hy, hy']⟩
  have hcontG : ContinuousOn (endWindowState F 0) A :=
    (funext (endWindowState_zero F)) ▸
      (lipschitzWith_snd_augmentedState (d_μ := 1) (X := UnitIntervalFieldSpace)).continuous
      |>.continuousOn
  have hsig_pos : 0 < Real.sigmoid δ - Real.sigmoid 0 := sub_pos.mpr (Real.sigmoid_lt hδ)
  refine ⟨isCompact_unitIntervalDomain, not_finiteDimensional_continuousMap_unitInterval,
    isForwardInvariantFamily_iff.mpr fun _ _ _ _ ↦ mem_singleton 0,
    ⟨hA_eq ▸ isCompact_singleton, hA_eq ▸ Metric.hasFiniteUpperBoxDim_singleton _⟩,
    hobs, hcontG, by rw [hAX_eq, Metric.realUpperBoxDim_singleton]; norm_num,
    hAX_eq ▸ injOn_singleton _ _, fun _ _ ↦ hAX_eq ▸ mem_singleton 0, continuousOn_const,
    fun x hx ↦ by rw [hAX_eq, mem_singleton_iff] at hx; exact hx.symm,
    fun z hz ↦ by rw [hZ_eq, mem_singleton_iff] at hz; rw [hz]; exact map_zero E,
    fun _ _ _ ↦ by simp [reconstructOp_apply, Ψ, D, E_inv, ι],
    fun y _ ↦ ?_, fun ξ z hz ↦ ?_,
    ⟨0, by dsimp only [Y]; rw [hY_eq]; exact mem_singleton 0, leftSensorPt, ?_⟩⟩
  · rw [show H y = 0 by simp [H, Ψ],
      show G_nn y = euclid1 δ from realizeEuclidVec_counterexampleEncoderNet δ y,
      zero_sub, norm_neg, norm_euclid1, abs_of_pos hδ]
  · rw [hZ_eq, mem_singleton_iff] at hz; subst hz
    rw [show D (ξ, 0) = 0 by simp [D, E_inv, ι],
      show F_nn (ξ, 0) = 0 by dsimp only [F_nn]; rw [realizeAt_counterexampleDecoderNet]; simp,
      sub_self, norm_zero]; positivity
  · have hstr : strideEval G_nn F_nn 0 leftSensorPt = euclid1 (ε + 1) := by
      rw [strideEval_apply, show G_nn 0 = euclid1 δ from
        realizeEuclidVec_counterexampleEncoderNet δ 0]; dsimp only [F_nn, M]
      rw [realizeAt_counterexampleDecoderNet, ofLp_euclid1_apply, div_mul_cancel₀ _ hsig_pos.ne']
    rw [show reconstructOp ι F 0 Ψ 0 leftSensorPt = 0 by simp [reconstructOp_apply, Ψ, ι],
      hstr, zero_sub, norm_neg, norm_euclid1, abs_of_pos (by linarith)]; linarith

end Counterexample

/-! ### 3. Infinite-Dimensional Parametric Dissipative Non-Vacuity Model -/
section DissipativeModel

/-- Constant unit spatial profile $\psi_0(\xi) := (1) \in C(\Omega, \mathbb{R}^1)$. -/
def constSpatialProfile : UnitIntervalFieldSpace := ⟨fun _ ↦ euclid1 1, continuous_const⟩
/-- Linear ramp spatial profile $\psi_1(\xi) := (\xi_0) \in C(\Omega, \mathbb{R}^1)$. -/
def rampSpatialProfile : UnitIntervalFieldSpace :=
  ⟨fun ξ ↦ euclid1 (ξ.1.ofLp 0), (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
    ((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)).comp continuous_subtype_val)⟩
@[simp, grind =] lemma constSpatialProfile_apply (ξ : ↥unitIntervalDomain) :
    constSpatialProfile ξ = euclid1 1 := by rfl
@[simp, grind =] lemma rampSpatialProfile_apply (ξ : ↥unitIntervalDomain) :
    rampSpatialProfile ξ = euclid1 (ξ.1.ofLp 0) := by rfl

private lemma norm_constSpatialProfile : ‖constSpatialProfile‖ = 1 :=
  le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ ↦ by simp) <|
    (by simp : (1 : ℝ) = ‖constSpatialProfile rightSensorPt‖).trans_le
      (ContinuousMap.norm_coe_le_norm constSpatialProfile rightSensorPt)
private lemma norm_rampSpatialProfile_le_one : ‖rampSpatialProfile‖ ≤ 1 :=
  (ContinuousMap.norm_le _ zero_le_one).mpr fun ξ ↦ by
    rcases mem_unitIntervalDomain_iff.mp ξ.2 with ⟨h0, _⟩
    rwa [rampSpatialProfile_apply, norm_euclid1, abs_of_nonneg h0]

/-- Compact parameter ball $\mathcal{P} := \overline{B}(\boldsymbol{0}, 1)$ in $\mathbb{R}^1$. -/
noncomputable def dissipativeParamSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
lemma dissipativeParamSet_def :
    dissipativeParamSet = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by rfl
@[simp, grind =] lemma mem_dissipativeParamSet_iff {μ : EuclideanSpace ℝ (Fin 1)} :
    μ ∈ dissipativeParamSet ↔ μ.ofLp 0 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [dissipativeParamSet_def, Metric.mem_closedBall, dist_zero_right, norm_euclid1_eq]
  exact abs_le

/-- Parametric discrete-time dissipative contraction
$F_{\boldsymbol{\mu}}(\boldsymbol{x}) := \frac{1}{2} \boldsymbol{x} + \mu_0 \psi_1$ on $X$. -/
noncomputable def dissipativeMap (μ : EuclideanSpace ℝ (Fin 1)) (x : UnitIntervalFieldSpace) :
    UnitIntervalFieldSpace := (2⁻¹ : ℝ) • x + (μ.ofLp 0) • rampSpatialProfile
lemma dissipativeMap_def (μ : EuclideanSpace ℝ (Fin 1)) (x : UnitIntervalFieldSpace) :
    dissipativeMap μ x = (2⁻¹ : ℝ) • x + (μ.ofLp 0) • rampSpatialProfile := by rfl
@[simp, grind =] lemma dissipativeMap_apply_coord (μ : EuclideanSpace ℝ (Fin 1))
    (x : UnitIntervalFieldSpace) (ξ : ↥unitIntervalDomain) :
    (dissipativeMap μ x ξ).ofLp 0 = (2⁻¹ : ℝ) * (x ξ).ofLp 0 + μ.ofLp 0 * ξ.1.ofLp 0 := by
  change (2⁻¹ : ℝ) * (x ξ).ofLp 0 + μ.ofLp 0 * (rampSpatialProfile ξ).ofLp 0 = _; simp

/-- Forward-invariant 1D affine fiber
$\mathcal{A}_{\boldsymbol{\mu}} := \{c \psi_0 + 2 \mu_0 \psi_1 : c \in [-1, 1]\} \subseteq X$. -/
def dissipativeFiber (μ : EuclideanSpace ℝ (Fin 1)) : Set UnitIntervalFieldSpace :=
  {x | ∃ c ∈ Set.Icc (-1 : ℝ) 1, x = c • constSpatialProfile + (2 * μ.ofLp 0) • rampSpatialProfile}
lemma dissipativeFiber_def (μ : EuclideanSpace ℝ (Fin 1)) : dissipativeFiber μ =
    {x | ∃ c ∈ Set.Icc (-1 : ℝ) 1,
      x = c • constSpatialProfile + (2 * μ.ofLp 0) • rampSpatialProfile} := by rfl
@[simp, grind =] lemma mem_dissipativeFiber_iff {μ : EuclideanSpace ℝ (Fin 1)}
    {x : UnitIntervalFieldSpace} : x ∈ dissipativeFiber μ ↔ ∃ c ∈ Set.Icc (-1 : ℝ) 1,
      x = c • constSpatialProfile + (2 * μ.ofLp 0) • rampSpatialProfile := by rfl

/-- Augmented parameter-state invariant set $\mathcal{A}$ of the parametric dissipative model. -/
noncomputable def dissipativeAugmentedSet : Set (AugmentedState 1 UnitIntervalFieldSpace) :=
  augmentedInvariantSet dissipativeParamSet dissipativeFiber
lemma dissipativeAugmentedSet_def :
    dissipativeAugmentedSet = augmentedInvariantSet dissipativeParamSet dissipativeFiber := by rfl

/-- Explicit lag-$1$ delay-coordinate inverse $\Psi$ reconstructing
$\mu_0 = y_1 - \frac{1}{2} y_0$ and $c = 2(y_0 - y_1)$ from $(y_0, y_1)$ at $\xi_1 = 1$. -/
noncomputable def dissipativeDelayInverse
    (y : EuclideanSpace ℝ (Fin ((1 + 1) * (1 * 1)))) : AugmentedState 1 UnitIntervalFieldSpace :=
  let y0 := y.ofLp (finProdFinEquiv ((0 : Fin 2), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))
  let y1 := y.ofLp (finProdFinEquiv ((1 : Fin 2), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))))
  let μ0 := y1 - (2⁻¹ : ℝ) * y0
  augPair (euclid1 μ0) ((2 * (y0 - y1)) • constSpatialProfile + (2 * μ0) • rampSpatialProfile)

private noncomputable def dissipativeParamChart (p : ℝ × ℝ) :
    AugmentedState 1 UnitIntervalFieldSpace :=
  augPair (euclid1 p.1) (p.2 • constSpatialProfile + (2 * p.1) • rampSpatialProfile)

private lemma norm_affineProfile_le (c μ0 : ℝ) :
    ‖c • constSpatialProfile + μ0 • rampSpatialProfile‖ ≤ |c| + |μ0| := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, norm_constSpatialProfile, mul_one]
  linarith [mul_le_of_le_one_right (abs_nonneg μ0) norm_rampSpatialProfile_le_one]

private lemma lipschitzWith_dissipativeParamChart : LipschitzWith 6 dissipativeParamChart := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm]; dsimp only [dissipativeParamChart]
  rw [norm_augPair_sub, ← euclid1_sub, norm_euclid1, show
    (p.2 • constSpatialProfile + (2 * p.1) • rampSpatialProfile) -
      (q.2 • constSpatialProfile + (2 * q.1) • rampSpatialProfile) =
      (p.2 - q.2) • constSpatialProfile + (2 * (p.1 - q.1)) • rampSpatialProfile
    by ext ξ i; simp [smul_eq_mul]; ring]
  have h2 := (norm_affineProfile_le (p.2 - q.2) (2 * (p.1 - q.1))).trans_eq (by
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num])
  linarith [dist_nonneg (x := p) (y := q),
    show |p.1 - q.1| ≤ dist p q by simp [Prod.dist_eq, Real.dist_eq],
    show |p.2 - q.2| ≤ dist p q by simp [Prod.dist_eq, Real.dist_eq]]

private lemma dissipativeAugmentedSet_eq_image : dissipativeAugmentedSet =
    dissipativeParamChart '' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) := by
  ext a; simp only [dissipativeAugmentedSet_def, mem_augmentedInvariantSet_iff,
    mem_dissipativeParamSet_iff, mem_dissipativeFiber_iff, mem_image, Prod.exists, mem_prod]
  refine ⟨fun ⟨hμ, c, hc, hx⟩ ↦ ⟨a.fst.ofLp 0, c, ⟨hμ, hc⟩, ?_⟩, ?_⟩
  · dsimp only [dissipativeParamChart]
    rw [show euclid1 (a.fst.ofLp 0) = a.fst by ext i; rw [Subsingleton.elim i 0]; rfl,
      ← hx, augPair_fst_snd]
  · rintro ⟨μ0, c, ⟨hμ0, hc⟩, rfl⟩
    dsimp only [dissipativeParamChart]; rw [fst_augPair, snd_augPair, ofLp_euclid1_apply]
    exact ⟨hμ0, c, hc, rfl⟩

private lemma hasFiniteDimComplexity_and_boxDim_dissipative :
    HasFiniteDimComplexity dissipativeAugmentedSet ∧ augmentedBoxDim dissipativeAugmentedSet ≤ 2 ∧
      1 ≤ Metric.realUpperBoxDim (stateProjection dissipativeAugmentedSet) ∧
      Metric.realUpperBoxDim (stateProjection dissipativeAugmentedSet) ≤ 2 := by
  let sqSet : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hfinI := Metric.hasFiniteUpperBoxDim_Icc (-1 : ℝ) 1; have hfinSq := hfinI.prod hfinI
  have hdimSq_le : Metric.realUpperBoxDim sqSet ≤ 2 :=
    (Metric.realUpperBoxDim_prod_le hfinI hfinI).trans <|
      (add_le_add (Metric.realUpperBoxDim_Icc_le_one (-1) 1)
        (Metric.realUpperBoxDim_Icc_le_one (-1) 1)).trans_eq (by norm_num)
  have hlipOn := lipschitzWith_dissipativeParamChart.lipschitzOnWith (s := sqSet)
  have hcomp_cplx : HasFiniteDimComplexity dissipativeAugmentedSet :=
    ⟨dissipativeAugmentedSet_eq_image ▸ (isCompact_Icc.prod isCompact_Icc).image
        lipschitzWith_dissipativeParamChart.continuous,
      dissipativeAugmentedSet_eq_image ▸ hlipOn.hasFiniteUpperBoxDim_image hfinSq⟩
  have hdimA_le : augmentedBoxDim dissipativeAugmentedSet ≤ 2 := by
    rw [augmentedBoxDim_def, dissipativeAugmentedSet_eq_image]
    exact (hlipOn.realUpperBoxDim_image_le hfinSq).trans hdimSq_le
  let isoEmbed : ℝ → UnitIntervalFieldSpace := fun c ↦ c • constSpatialProfile
  have hiso : BiLipschitzOnWith 1 1 isoEmbed (Set.Icc (-1 : ℝ) 1) :=
    biLipschitzOnWith_iff_dist.mpr fun c _ c' _ ↦ by
      rw [show dist (isoEmbed c) (isoEmbed c') = dist c c' by
        rw [dist_eq_norm, Real.dist_eq, ← sub_smul, norm_smul, Real.norm_eq_abs,
          norm_constSpatialProfile, mul_one]]; simp
  have hsub : isoEmbed '' Set.Icc (-1 : ℝ) 1 ⊆ stateProjection dissipativeAugmentedSet := by
    rintro _ ⟨c, hc, rfl⟩
    refine mem_stateProjection_iff.mpr ⟨augPair 0 (c • constSpatialProfile), ?_, snd_augPair _ _⟩
    exact augPair_mem_augmentedInvariantSet_iff.mpr ⟨by simp, c, hc, by simp⟩
  have hdim_img : Metric.realUpperBoxDim (isoEmbed '' Set.Icc (-1 : ℝ) 1) = 1 :=
    (hiso.realUpperBoxDim_image isCompact_Icc.totallyBounded).trans
      (Metric.realUpperBoxDim_Icc (by norm_num : (-1 : ℝ) < 1))
  exact ⟨hcomp_cplx, hdimA_le,
    hdim_img ▸ Metric.realUpperBoxDim_mono_of_hasFiniteUpperBoxDim hsub
      hcomp_cplx.hasFiniteUpperBoxDim_stateProjection,
    hcomp_cplx.realUpperBoxDim_stateProjection_le.trans hdimA_le⟩

private lemma norm_dissipativeMap_sub_le (a a' : AugmentedState 1 UnitIntervalFieldSpace) :
    ‖dissipativeMap a.fst a.snd - dissipativeMap a'.fst a'.snd‖ ≤ ‖a - a'‖ := by
  rw [dissipativeMap_def, dissipativeMap_def, norm_sub_augmentedState, show
    ((2⁻¹ : ℝ) • a.snd + (a.fst.ofLp 0) • rampSpatialProfile) -
      ((2⁻¹ : ℝ) • a'.snd + (a'.fst.ofLp 0) • rampSpatialProfile) =
      (a.fst.ofLp 0 - a'.fst.ofLp 0) • rampSpatialProfile + (2⁻¹ : ℝ) • (a.snd - a'.snd)
    by rw [smul_sub, sub_smul]; abel]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, norm_euclid1_eq (a.fst - a'.fst)]
    exact mul_le_of_le_one_right (abs_nonneg _) norm_rampSpatialProfile_le_one
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith [norm_nonneg (a.snd - a'.snd)]

private lemma lipschitz_endWindowState_dissipative_one
    (a a' : AugmentedState 1 UnitIntervalFieldSpace) :
    ‖endWindowState dissipativeMap 1 a - endWindowState dissipativeMap 1 a'‖ ≤ ‖a - a'‖ := by
  simpa [endWindowState_apply] using norm_dissipativeMap_sub_le a a'

private lemma stableDelayObservability_dissipative_lag_one :
    StableDelayObservability (ContinuousLinearMap.id ℝ UnitIntervalFieldSpace)
      (fun _ : Fin 1 ↦ rightSensorPt) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)))
      dissipativeMap 1 dissipativeAugmentedSet dissipativeDelayInverse 2 24 := by
  let ι := ContinuousLinearMap.id ℝ UnitIntervalFieldSpace
  let sensors : Fin 1 → ↥unitIntervalDomain := fun _ ↦ rightSensorPt
  let proj := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let q0 : Fin (1 * 1) := finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))
  let r0 : Fin ((1 + 1) * (1 * 1)) := finProdFinEquiv ((0 : Fin 2), q0)
  let r1 : Fin ((1 + 1) * (1 * 1)) := finProdFinEquiv ((1 : Fin 2), q0)
  have hleft : ∀ a ∈ dissipativeAugmentedSet,
      dissipativeDelayInverse (forwardDelayMap ι sensors proj dissipativeMap 1 a) = a := by
    intro a ha
    rw [dissipativeAugmentedSet_def, mem_augmentedInvariantSet_iff, mem_dissipativeFiber_iff] at ha
    rcases ha with ⟨_, c, _, hx⟩
    let x := c • constSpatialProfile + (2 * a.fst.ofLp 0) • rampSpatialProfile
    rw [show a = augPair a.fst x by dsimp only [x]; rw [← hx, augPair_fst_snd]]
    have hx1 : (x rightSensorPt).ofLp 0 = c + 2 * a.fst.ofLp 0 := by simp [x, rightSensorPt]
    have hy0 : (forwardDelayMap ι sensors proj dissipativeMap 1 (augPair a.fst x)).ofLp r0 =
        c + 2 * a.fst.ofLp 0 := by
      dsimp only [r0, q0]; rw [forwardDelayMap_apply_finProdFinEquiv,
        pointSensorMap_apply_finProdFinEquiv]; simpa [ι, sensors, proj] using hx1
    have hy1 : (forwardDelayMap ι sensors proj dissipativeMap 1 (augPair a.fst x)).ofLp r1 =
        (2⁻¹ : ℝ) * c + 2 * a.fst.ofLp 0 := by
      dsimp only [r1, q0]; rw [forwardDelayMap_apply_finProdFinEquiv,
        pointSensorMap_apply_finProdFinEquiv]
      change (proj ((ι ((dissipativeMap (augPair a.fst x).fst)^[1] (augPair a.fst x).snd))
        (sensors 0))).ofLp 0 = _
      simp only [ι, sensors, proj, ContinuousLinearMap.coe_id', id_eq, fst_augPair, snd_augPair,
        Function.iterate_one]
      rw [dissipativeMap_apply_coord, hx1]; simp only [rightSensorPt, ofLp_euclid1_apply]; ring
    dsimp [dissipativeDelayInverse]
    change augPair (euclid1 ((forwardDelayMap ι sensors proj dissipativeMap 1 _).ofLp r1 -
        2⁻¹ * (forwardDelayMap ι sensors proj dissipativeMap 1 _).ofLp r0))
      ((2 * ((forwardDelayMap ι sensors proj dissipativeMap 1 _).ofLp r0 -
        (forwardDelayMap ι sensors proj dissipativeMap 1 _).ofLp r1)) • constSpatialProfile +
        (2 * ((forwardDelayMap ι sensors proj dissipativeMap 1 _).ofLp r1 -
        2⁻¹ * (forwardDelayMap ι sensors proj dissipativeMap 1 _).ofLp r0)) •
        rampSpatialProfile) = _
    rw [hy0, hy1,
      show (2⁻¹ : ℝ) * c + 2 * a.fst.ofLp 0 - 2⁻¹ * (c + 2 * a.fst.ofLp 0) = a.fst.ofLp 0 by ring,
      show 2 * (c + 2 * a.fst.ofLp 0 - ((2⁻¹ : ℝ) * c + 2 * a.fst.ofLp 0)) = c by ring,
      show euclid1 (a.fst.ofLp 0) = a.fst by ext i; rw [Subsingleton.elim i 0]; rfl]
  have hnorm_sensor : ∀ u : UnitIntervalFieldSpace,
      ‖pointSensorMap ι sensors proj u‖ = ‖u rightSensorPt‖ := fun u ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [norm_sq_pointSensorMap, Fin.sum_univ_one]; simp [ι, sensors, proj]
  have hlip_fwd : ∀ a ∈ dissipativeAugmentedSet, ∀ a' ∈ dissipativeAugmentedSet,
      ‖forwardDelayMap ι sensors proj dissipativeMap 1 a -
          forwardDelayMap ι sensors proj dissipativeMap 1 a'‖ ≤ 2 * ‖a - a'‖ := fun a _ a' _ ↦ by
    have hsq := norm_sq_forwardDelayMap_sub ι sensors proj dissipativeMap 1 a a'
    rw [Fin.sum_univ_two] at hsq
    have hs0 : ‖pointSensorMap ι sensors proj a.snd -
        pointSensorMap ι sensors proj a'.snd‖ ≤ ‖a - a'‖ := by
      rw [← map_sub, hnorm_sensor, norm_sub_augmentedState]
      exact (ContinuousMap.norm_coe_le_norm _ rightSensorPt).trans
        (le_add_of_nonneg_left (norm_nonneg _))
    have hs1 : ‖pointSensorMap ι sensors proj (dissipativeMap a.fst a.snd) -
        pointSensorMap ι sensors proj (dissipativeMap a'.fst a'.snd)‖ ≤ ‖a - a'‖ := by
      rw [← map_sub, hnorm_sensor]
      exact (ContinuousMap.norm_coe_le_norm _ rightSensorPt).trans (norm_dissipativeMap_sub_le a a')
    have hsq_le : ‖forwardDelayMap ι sensors proj dissipativeMap 1 a -
        forwardDelayMap ι sensors proj dissipativeMap 1 a'‖ ^ 2 ≤ (2 * ‖a - a'‖) ^ 2 := by
      rw [hsq]; change ‖pointSensorMap ι sensors proj a.snd -
        pointSensorMap ι sensors proj a'.snd‖ ^ 2 + ‖pointSensorMap ι sensors proj
          (dissipativeMap a.fst a.snd) - pointSensorMap ι sensors proj
          (dissipativeMap a'.fst a'.snd)‖ ^ 2 ≤ (2 * ‖a - a'‖) ^ 2
      nlinarith [norm_nonneg (a - a'),
        norm_nonneg (pointSensorMap ι sensors proj a.snd - pointSensorMap ι sensors proj a'.snd),
        norm_nonneg (pointSensorMap ι sensors proj (dissipativeMap a.fst a.snd) -
          pointSensorMap ι sensors proj (dissipativeMap a'.fst a'.snd))]
    nlinarith [norm_nonneg (forwardDelayMap ι sensors proj dissipativeMap 1 a -
      forwardDelayMap ι sensors proj dissipativeMap 1 a'), norm_nonneg (a - a')]
  have hlip_inv : ∀ y ∈ delayWindowSet ι sensors proj dissipativeMap 1 dissipativeAugmentedSet,
      ∀ y' ∈ delayWindowSet ι sensors proj dissipativeMap 1 dissipativeAugmentedSet,
        ‖dissipativeDelayInverse y - dissipativeDelayInverse y'‖ ≤ 24 * ‖y - y'‖ := by
    intro y _ y' _
    have hd : ∀ r, |y.ofLp r - y'.ofLp r| ≤ ‖y - y'‖ := fun r ↦ by
      simpa [WithLp.ofLp_sub, Real.norm_eq_abs] using PiLp.norm_apply_le (y - y') r
    have hlip := lipschitzWith_dissipativeParamChart.dist_le_mul
      (y.ofLp r1 - 2⁻¹ * y.ofLp r0, 2 * (y.ofLp r0 - y.ofLp r1))
      (y'.ofLp r1 - 2⁻¹ * y'.ofLp r0, 2 * (y'.ofLp r0 - y'.ofLp r1))
    rw [NNReal.coe_ofNat, Prod.dist_eq, Real.dist_eq, Real.dist_eq, dist_eq_norm] at hlip
    dsimp only at hlip
    have hc1 :
        |(y.ofLp r1 - 2⁻¹ * y.ofLp r0) - (y'.ofLp r1 - 2⁻¹ * y'.ofLp r0)| ≤ 4 * ‖y - y'‖ := by
      rw [show (y.ofLp r1 - 2⁻¹ * y.ofLp r0) - (y'.ofLp r1 - 2⁻¹ * y'.ofLp r0) =
        (y.ofLp r1 - y'.ofLp r1) + (-2⁻¹ : ℝ) * (y.ofLp r0 - y'.ofLp r0) by ring]
      exact (abs_add_le _ _).trans (by
        rw [abs_mul]; norm_num; linarith [hd r0, hd r1, norm_nonneg (y - y')])
    have hc2 : |2 * (y.ofLp r0 - y.ofLp r1) - 2 * (y'.ofLp r0 - y'.ofLp r1)| ≤ 4 * ‖y - y'‖ := by
      rw [show 2 * (y.ofLp r0 - y.ofLp r1) - 2 * (y'.ofLp r0 - y'.ofLp r1) =
        2 * (y.ofLp r0 - y'.ofLp r0) + (-2 : ℝ) * (y.ofLp r1 - y'.ofLp r1) by ring]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; norm_num; linarith [hd r0, hd r1])
    exact hlip.trans (by linarith [max_le hc1 hc2])
  exact ⟨two_pos, by norm_num, fun a ha a' ha' hEq ↦ by rw [← hleft a ha, ← hleft a' ha', hEq],
    fun y hy ↦ by rcases mem_delayWindowSet_iff.mp hy with ⟨a, ha, rfl⟩; rwa [hleft a ha],
    hleft, fun y hy ↦ by rcases mem_delayWindowSet_iff.mp hy with ⟨a, ha, rfl⟩; rw [hleft a ha],
    hlip_fwd, hlip_inv⟩

/-- **Joint Infinite-Dimensional Dissipative Parametric Non-Vacuity**: On $X = C(\Omega,
\mathbb{R}^1)$, `dissipativeMap` with one sensor at $\xi_1 = 1$ simultaneously satisfies forward
invariance, finite-dimensional complexity ($1 \le \overline{\dim}_{\mathrm{B}}(\mathcal{A}_X)
\le 2$), $\alpha(0) > 0$ at $k = 0$, bi-Lipschitz observability at $k = 1$ via
`dissipativeDelayInverse`, Lipschitz reconstruction stability, and Mañé projection into
$\mathbb{R}^5$. -/
theorem infiniteDim_dissipative_parametric_nonvacuity :
    let ι := ContinuousLinearMap.id ℝ UnitIntervalFieldSpace
    let sensors : Fin 1 → ↥unitIntervalDomain := fun _ ↦ rightSensorPt
    let proj := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let Y1 := delayWindowSet ι sensors proj dissipativeMap 1 dissipativeAugmentedSet
    IsCompact unitIntervalDomain ∧ ¬ FiniteDimensional ℝ UnitIntervalFieldSpace ∧
      IsForwardInvariantFamily dissipativeParamSet dissipativeMap dissipativeFiber ∧
      HasFiniteDimComplexity dissipativeAugmentedSet ∧
      0 < Metric.realUpperBoxDim (stateProjection dissipativeAugmentedSet) ∧
      Metric.realUpperBoxDim (stateProjection dissipativeAugmentedSet) ≤ 2 ∧
      0 < delayAmbiguity ι sensors proj dissipativeMap 0 dissipativeAugmentedSet 0 ∧
      StableDelayObservability ι sensors proj dissipativeMap 1
        dissipativeAugmentedSet dissipativeDelayInverse 2 24 ∧
      ContinuousOn (endWindowState dissipativeMap 1) dissipativeAugmentedSet ∧
      ContinuousOn (reconstructOp ι dissipativeMap 1 dissipativeDelayInverse) Y1 ∧
      (∀ y ∈ Y1, ∀ y' ∈ Y1, (⨆ ξ : ↥unitIntervalDomain,
        ‖reconstructOp ι dissipativeMap 1 dissipativeDelayInverse y ξ -
          reconstructOp ι dissipativeMap 1 dissipativeDelayInverse y' ξ‖) ≤ 24 * ‖y - y'‖) ∧
      2 * Metric.realUpperBoxDim (stateProjection dissipativeAugmentedSet) < (5 : ℝ) ∧
      ∃ E : UnitIntervalFieldSpace →L[ℝ] EuclideanSpace ℝ (Fin 5),
        InjOn E (stateProjection dissipativeAugmentedSet) ∧
        ∃ E_inv : EuclideanSpace ℝ (Fin 5) → UnitIntervalFieldSpace,
          MapsTo E_inv (E '' stateProjection dissipativeAugmentedSet)
            (stateProjection dissipativeAugmentedSet) ∧
          ContinuousOn E_inv (E '' stateProjection dissipativeAugmentedSet) ∧
          (∀ x ∈ stateProjection dissipativeAugmentedSet, E_inv (E x) = x) ∧
          (∀ z ∈ E '' stateProjection dissipativeAugmentedSet, E (E_inv z) = z) := by
  intro ι sensors proj Y1
  obtain ⟨hcplx, _, hdim_ge1, hdim_le2⟩ := hasFiniteDimComplexity_and_boxDim_dissipative
  have hinv : IsForwardInvariantFamily dissipativeParamSet dissipativeMap dissipativeFiber := by
    rw [isForwardInvariantFamily_iff]; intro μ _ x ⟨c, hc, hx⟩
    refine ⟨(2⁻¹ : ℝ) * c, ⟨by linarith [hc.1], by linarith [hc.2]⟩, ?_⟩
    rw [hx, dissipativeMap_def]; ext ξ i; simp [smul_eq_mul]; ring
  have hobs := stableDelayObservability_dissipative_lag_one
  have hcontG1 : ContinuousOn (endWindowState dissipativeMap 1) dissipativeAugmentedSet :=
    Metric.continuousOn_iff.mpr fun a _ ε hε ↦ ⟨ε, hε, fun a' _ hd ↦ by
      rw [dist_eq_norm] at hd ⊢; exact (lipschitz_endWindowState_dissipative_one a' a).trans_lt hd⟩
  have hstabT : ∀ y ∈ Y1, ∀ y' ∈ Y1, (⨆ ξ : ↥unitIntervalDomain,
      ‖reconstructOp ι dissipativeMap 1 dissipativeDelayInverse y ξ -
        reconstructOp ι dissipativeMap 1 dissipativeDelayInverse y' ξ‖) ≤ 24 * ‖y - y'‖ :=
    fun y hy y' hy' ↦ (ciSup_norm_reconstructOp_sub_le (L_Fk := 1) (C_ev := 1) hobs zero_le_one
      zero_le_one (fun a _ a' _ ↦ by simpa only [one_mul] using
        lipschitz_endWindowState_dissipative_one a a')
      (fun x ξ ↦ by simpa [ι] using ContinuousMap.norm_coe_le_norm x ξ) hy hy').trans_eq (by ring)
  have hamb : 0 < delayAmbiguity ι sensors proj dissipativeMap 0 dissipativeAugmentedSet 0 := by
    let a1 := augPair (0 : EuclideanSpace ℝ (Fin 1)) ((1 : ℝ) • constSpatialProfile)
    let a2 := augPair (euclid1 (2⁻¹ : ℝ)) ((2 * (2⁻¹ : ℝ)) • rampSpatialProfile)
    have ha1 : a1 ∈ dissipativeAugmentedSet :=
      augPair_mem_augmentedInvariantSet_iff.mpr ⟨by simp, 1, ⟨by norm_num, le_rfl⟩, by simp⟩
    have ha2 : a2 ∈ dissipativeAugmentedSet :=
      augPair_mem_augmentedInvariantSet_iff.mpr
        ⟨by rw [mem_dissipativeParamSet_iff, ofLp_euclid1_apply]; constructor <;> norm_num,
          0, ⟨by norm_num, by norm_num⟩, by simp⟩
    have hΦ_eq : forwardDelayMap ι sensors proj dissipativeMap 0 a1 =
        forwardDelayMap ι sensors proj dissipativeMap 0 a2 := by
      ext r; rw [show r = finProdFinEquiv ((0 : Fin 1), finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)))
        from Fin.ext (by omega), forwardDelayMap_apply_finProdFinEquiv,
        forwardDelayMap_apply_finProdFinEquiv, pointSensorMap_apply_finProdFinEquiv,
        pointSensorMap_apply_finProdFinEquiv]; simp [a1, a2, ι, sensors, proj, rightSensorPt]
    have hcontG0 : ContinuousOn (endWindowState dissipativeMap 0) dissipativeAugmentedSet :=
      (funext (endWindowState_zero dissipativeMap)) ▸ (lipschitzWith_snd_augmentedState (d_μ := 1)
        (X := UnitIntervalFieldSpace)).continuous.continuousOn
    have hle := le_delayAmbiguity (ι := ι) (sensors := sensors) (proj := proj)
      (F := dissipativeMap) (k := 0) (ε := 0) hcplx.isCompact hcontG0 ha1 ha2
      (by rw [hΦ_eq, sub_self, norm_zero])
    rw [endWindowState_zero, endWindowState_zero] at hle
    have hdiff_ge1 : (1 : ℝ) ≤ ‖a1.snd - a2.snd‖ :=
      (by simp [a1, a2, leftSensorPt] :
        (1 : ℝ) = ‖(a1.snd - a2.snd) leftSensorPt‖).trans_le
        (ContinuousMap.norm_coe_le_norm _ leftSensorPt)
    linarith
  have hdim_lt5 : 2 * Metric.realUpperBoxDim (stateProjection dissipativeAugmentedSet) < (5 : ℝ) :=
    by linarith
  exact ⟨isCompact_unitIntervalDomain, not_finiteDimensional_continuousMap_unitInterval,
    hinv, hcplx, by linarith, hdim_le2, hamb, hobs, hcontG1,
    (continuousOn_reconstructOp hobs hcplx.isCompact hcontG1).2, hstabT, hdim_lt5,
    Metric.exists_continuousLinearMap_injOn_of_two_mul_realUpperBoxDim_lt
      hcplx.isCompact_stateProjection hcplx.hasFiniteUpperBoxDim_stateProjection hdim_lt5⟩

end DissipativeModel

end Papers.arxiv_2602_04201
