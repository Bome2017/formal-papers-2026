module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhirayr Tovmasyan, Artavazd Maranjyan, and Peter
Richtárik, "Rennala MVR: Improved Time Complexity for Parallel Stochastic Optimization via
Momentum-Based Variance Reduction", arXiv:2605.08871 (v1), https://arxiv.org/abs/2605.08871.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2605_08871/README.md.
-/

public import PaperLib.Optimization.FirstOrder.ZeroChain.SmoothedEstimator
public import Papers.arxiv_2605_08871.Protocol

/-!
# Rescaled Zero-Chain Hard Instance Embedded in `ℝ^d`

Coordinate projection and zero-padding lift between `ℝ^T` and `ℝ^d` (`T ≤ d`), the paper's rescaled
smoothed probability-$p$ zero-chain objective, exact gradient, and mean-squared smooth stochastic
gradient, together with function-class and oracle-class membership, large-gradient lower bound, and
one-step/zero-noise coordinate-progress bounds.

## Main declarations

All declarations live in `namespace Papers.arxiv_2605_08871`:

* `projFin`, `liftFin`, `chainProb`, `chainL`, `chainLambda`, `chainDim`, `rescaledChainObj`,
  `rescaledChainGrad`, `rescaledChainStochGrad`: coordinate embedding and rescaled zero-chain
  objective, exact gradient, and mean-squared smooth Bernoulli-$p$ stochastic gradient.
* `inFuncClass_rescaledChain`, `inOracleClass_rescaledChain`,
  `norm_rescaledChainGrad_sq_gt_of_coordProg_lt`, `coordProg_rescaledChainStochGrad_le`,
  `coordProg_rescaledChainStochGrad_zero_le`: function/oracle class membership and zero-chain
  properties of the rescaled instance.

## Source correspondence

From `arXiv:2605.08871v1`:

* `\label{eq:f-rescaled}`,
  `\label{eq:grad-lb-mss}` (`paper.tex` lines 2503–2605): `rescaledChainObj`, `rescaledChainGrad`,
  `rescaledChainStochGrad`, `inFuncClass_rescaledChain`, `inOracleClass_rescaledChain`,
  `norm_rescaledChainGrad_sq_gt_of_coordProg_lt`, `coordProg_rescaledChainStochGrad_le`,
  `coordProg_rescaledChainStochGrad_zero_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2605_08871

/-! ### Coordinate Embedding `ℝ^T ⇆ ℝ^d` -/

section CoordinateEmbedding

/-- Coordinate projection `ℝ^d → ℝ^T` keeping the first `T` entries when `T ≤ d`. -/
def projFin {T d : ℕ} (hTd : T ≤ d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun i : Fin T ↦ x ⟨i.1, lt_of_lt_of_le i.2 hTd⟩

theorem projFin_def {T d : ℕ} (hTd : T ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    projFin hTd x = WithLp.toLp 2 fun i : Fin T ↦ x ⟨i.1, lt_of_lt_of_le i.2 hTd⟩ := by rfl

@[simp, grind =]
theorem projFin_apply {T d : ℕ} (hTd : T ≤ d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin T) :
    projFin hTd x i = x ⟨i.1, lt_of_lt_of_le i.2 hTd⟩ := by rfl

/-- Zero-padding lift `ℝ^T → ℝ^d` placing `u` in the first `T` entries when `T ≤ d`. -/
def liftFin {T d : ℕ} (_hTd : T ≤ d) (u : EuclideanSpace ℝ (Fin T)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦ if hj : j.1 < T then u ⟨j.1, hj⟩ else 0

theorem liftFin_def {T d : ℕ} (hTd : T ≤ d) (u : EuclideanSpace ℝ (Fin T)) :
    liftFin hTd u = WithLp.toLp 2 fun j : Fin d ↦ if hj : j.1 < T then u ⟨j.1, hj⟩ else 0 := by
  rfl

@[simp, grind =]
theorem liftFin_apply {T d : ℕ} (hTd : T ≤ d) (u : EuclideanSpace ℝ (Fin T)) (j : Fin d) :
    liftFin hTd u j = if hj : j.1 < T then u ⟨j.1, hj⟩ else 0 := by rfl

@[simp]
theorem projFin_zero {T d : ℕ} (hTd : T ≤ d) : projFin hTd 0 = 0 := by
  ext i; simp

@[simp]
theorem liftFin_zero {T d : ℕ} (hTd : T ≤ d) : liftFin hTd 0 = 0 := by
  ext j; simp

theorem projFin_add {T d : ℕ} (hTd : T ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    projFin hTd (x + y) = projFin hTd x + projFin hTd y := by
  ext i; simp

theorem projFin_sub {T d : ℕ} (hTd : T ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    projFin hTd (x - y) = projFin hTd x - projFin hTd y := by
  ext i; simp

theorem projFin_smul {T d : ℕ} (hTd : T ≤ d) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    projFin hTd (c • x) = c • projFin hTd x := by
  ext i; simp

theorem liftFin_add {T d : ℕ} (hTd : T ≤ d) (u v : EuclideanSpace ℝ (Fin T)) :
    liftFin hTd (u + v) = liftFin hTd u + liftFin hTd v := by
  ext j; simp only [liftFin_apply, PiLp.add_apply]; split_ifs <;> simp

theorem liftFin_sub {T d : ℕ} (hTd : T ≤ d) (u v : EuclideanSpace ℝ (Fin T)) :
    liftFin hTd (u - v) = liftFin hTd u - liftFin hTd v := by
  ext j; simp only [liftFin_apply, PiLp.sub_apply]; split_ifs <;> simp

theorem liftFin_smul {T d : ℕ} (hTd : T ≤ d) (c : ℝ) (u : EuclideanSpace ℝ (Fin T)) :
    liftFin hTd (c • u) = c • liftFin hTd u := by
  ext j; simp only [liftFin_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem norm_projFin_le {T d : ℕ} (hTd : T ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖projFin hTd x‖ ≤ ‖x‖ := by
  have hsq : ‖projFin hTd x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : Fin T, (projFin hTd x i) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < T), (x j) ^ 2 := by
      refine Finset.sum_nbij (fun i : Fin T ↦ (⟨i.1, lt_of_lt_of_le i.2 hTd⟩ : Fin d))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (projFin hTd x), norm_nonneg x]

theorem norm_liftFin {T d : ℕ} (hTd : T ≤ d) (u : EuclideanSpace ℝ (Fin T)) :
    ‖liftFin hTd u‖ = ‖u‖ := by
  have hsq : ‖liftFin hTd u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    have hfilt : ∑ j : Fin d, (liftFin hTd u j) ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < T), (liftFin hTd u j) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      have hnot : ¬ j.1 < T := by simpa using hj
      simp [liftFin_apply, hnot]
    rw [hfilt]
    symm
    refine Finset.sum_nbij (fun i : Fin T ↦ (⟨i.1, lt_of_lt_of_le i.2 hTd⟩ : Fin d))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ by simp [liftFin_apply, i.2])
  nlinarith [norm_nonneg (liftFin hTd u), norm_nonneg u]

theorem inner_liftFin {T d : ℕ} (hTd : T ≤ d) (u : EuclideanSpace ℝ (Fin T))
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪liftFin hTd u, v⟫ = ⟪u, projFin hTd v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hfilt : ∑ j : Fin d, ⟪liftFin hTd u j, v j⟫ =
      ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ j.1 < T), ⟪liftFin hTd u j, v j⟫ := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    have hnot : ¬ j.1 < T := by simpa using hj
    simp [liftFin_apply, hnot]
  rw [hfilt]
  symm
  refine Finset.sum_nbij (fun i : Fin T ↦ (⟨i.1, lt_of_lt_of_le i.2 hTd⟩ : Fin d))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
    (fun i _ ↦ by simp [liftFin_apply, projFin_apply, i.2])

theorem coordProg_liftFin {T d : ℕ} (hTd : T ≤ d) (α : ℝ) (hα : 0 ≤ α)
    (u : EuclideanSpace ℝ (Fin T)) :
    Optimization.zeroChainProg α (liftFin hTd u) = Optimization.zeroChainProg α u := by
  refine le_antisymm ?_ ?_
  · rw [Optimization.zeroChainProg_def]
    refine Finset.max'_le _ _ _ fun k hk ↦ ?_
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Nat.zero_le _
    · rcases Finset.mem_image.mp hk' with ⟨j, hj, rfl⟩
      have hpos : α < |liftFin hTd u j| := (Finset.mem_filter.mp hj).2
      by_cases hjT : j.1 < T
      · rw [liftFin_apply, dite_eq_left hjT] at hpos
        exact Optimization.lt_zeroChainProg_of_lt_abs hpos
      · rw [liftFin_apply, dite_eq_right hjT, abs_zero] at hpos
        linarith
  · rw [Optimization.zeroChainProg_def]
    refine Finset.max'_le _ _ _ fun k hk ↦ ?_
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Nat.zero_le _
    · rcases Finset.mem_image.mp hk' with ⟨i, hi, rfl⟩
      have hpos : α < |u i| := (Finset.mem_filter.mp hi).2
      have hpos' : α < |liftFin hTd u ⟨i.1, lt_of_lt_of_le i.2 hTd⟩| := by
        simpa [liftFin_apply, i.2] using hpos
      exact Optimization.lt_zeroChainProg_of_lt_abs hpos'

theorem coordProg_projFin_le {T d : ℕ} (hTd : T ≤ d) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Optimization.zeroChainProg α (projFin hTd x) ≤ Optimization.zeroChainProg α x := by
  rw [Optimization.zeroChainProg_def]
  refine Finset.max'_le _ _ _ fun k hk ↦ ?_
  rcases Finset.mem_insert.mp hk with rfl | hk'
  · exact Nat.zero_le _
  · rcases Finset.mem_image.mp hk' with ⟨i, hi, rfl⟩
    have hpos : α < |x ⟨i.1, lt_of_lt_of_le i.2 hTd⟩| := (Finset.mem_filter.mp hi).2
    exact Optimization.lt_zeroChainProg_of_lt_abs hpos

private def projFinCLM {T d : ℕ} (hTd : T ≤ d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin T) :=
  LinearMap.mkContinuous
    { toFun := projFin hTd
      map_add' := projFin_add hTd
      map_smul' := fun c x ↦ projFin_smul hTd c x }
    1 (fun x ↦ by simpa using norm_projFin_le hTd x)

private def liftFinCLM {T d : ℕ} (hTd : T ≤ d) :
    EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := liftFin hTd
      map_add' := liftFin_add hTd
      map_smul' := fun c u ↦ liftFin_smul hTd c u }
    1 (fun u ↦ by simp [norm_liftFin])

theorem continuous_projFin {T d : ℕ} (hTd : T ≤ d) : Continuous (projFin hTd) :=
  (projFinCLM hTd).continuous

theorem continuous_liftFin {T d : ℕ} (hTd : T ≤ d) : Continuous (liftFin hTd) :=
  (liftFinCLM hTd).continuous

end CoordinateEmbedding

/-! ### Rescaled Zero-Chain Hard Instance -/

section RescaledZeroChain

/-- Bernoulli probability `p = min (2 ε ς² / σ², 1)`. -/
def chainProb (σ ε : ℝ) : ℝ :=
  min (2 * ε * Optimization.zeroChainVarsigma ^ 2 / σ ^ 2) 1

theorem chainProb_def (σ ε : ℝ) :
    chainProb σ ε = min (2 * ε * Optimization.zeroChainVarsigma ^ 2 / σ ^ 2) 1 := by rfl

/-- Rescaled smoothness parameter `L = (ℓ₁ / ℓ̄₁) * Lbar * √p`. -/
def chainL (Lbar σ ε : ℝ) : ℝ :=
  (Optimization.zeroChainEll1 / Optimization.zeroChainEll1Bar) * Lbar * Real.sqrt (chainProb σ ε)

theorem chainL_def (Lbar σ ε : ℝ) :
    chainL Lbar σ ε =
      (Optimization.zeroChainEll1 / Optimization.zeroChainEll1Bar) * Lbar *
        Real.sqrt (chainProb σ ε) := by rfl

/-- Rescaling length `λ = (ℓ₁ / L) * √(2 ε)`. -/
def chainLambda (Lbar σ ε : ℝ) : ℝ :=
  (Optimization.zeroChainEll1 / chainL Lbar σ ε) * Real.sqrt (2 * ε)

theorem chainLambda_def (Lbar σ ε : ℝ) :
    chainLambda Lbar σ ε =
      (Optimization.zeroChainEll1 / chainL Lbar σ ε) * Real.sqrt (2 * ε) := by rfl

/-- Active chain dimension `T = ⌊L Δ / (2 Δ₀ ℓ₁ ε)⌋₊`. -/
def chainDim (Δ Lbar σ ε : ℝ) : ℕ :=
  ⌊chainL Lbar σ ε * Δ /
    (2 * Optimization.zeroChainDelta0 * Optimization.zeroChainEll1 * ε)⌋₊

theorem chainDim_def (Δ Lbar σ ε : ℝ) :
    chainDim Δ Lbar σ ε =
      ⌊chainL Lbar σ ε * Δ /
        (2 * Optimization.zeroChainDelta0 * Optimization.zeroChainEll1 * ε)⌋₊ := by rfl

/-- Simplified formula for `chainDim` in terms of `Lbar`, `Δ`, `√p`, and `ε`. -/
theorem chainDim_eq_floor (Δ Lbar σ ε : ℝ) :
    chainDim Δ Lbar σ ε =
      ⌊Lbar * Δ * Real.sqrt (chainProb σ ε) /
        (2 * Optimization.zeroChainDelta0 * Optimization.zeroChainEll1Bar * ε)⌋₊ := by
  rw [chainDim_def, chainL_def]
  congr 1
  have h1 : Optimization.zeroChainEll1 ≠ 0 := by rw [Optimization.zeroChainEll1_def]; norm_num
  have h2 : Optimization.zeroChainEll1Bar ≠ 0 := by rw [Optimization.zeroChainEll1Bar_def]; norm_num
  field_simp [h1, h2]

/-- Rescaled zero-chain objective embedded in `ℝ^d`. -/
def rescaledChainObj {T d : ℕ} (hTd : T ≤ d) (L lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (L * lam ^ 2 / Optimization.zeroChainEll1) *
    Optimization.zeroChainFn T (lam⁻¹ • projFin hTd x)

theorem rescaledChainObj_def {T d : ℕ} (hTd : T ≤ d) (L lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rescaledChainObj hTd L lam x =
      (L * lam ^ 2 / Optimization.zeroChainEll1) *
        Optimization.zeroChainFn T (lam⁻¹ • projFin hTd x) := by rfl

/-- Exact gradient of the rescaled zero-chain objective embedded in `ℝ^d`. -/
def rescaledChainGrad {T d : ℕ} (hTd : T ≤ d) (L lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (L * lam / Optimization.zeroChainEll1) •
    liftFin hTd (Optimization.zeroChainGrad T (lam⁻¹ • projFin hTd x))

theorem rescaledChainGrad_def {T d : ℕ} (hTd : T ≤ d) (L lam : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    rescaledChainGrad hTd L lam x =
      (L * lam / Optimization.zeroChainEll1) •
        liftFin hTd (Optimization.zeroChainGrad T (lam⁻¹ • projFin hTd x)) := by rfl

/-- Mean-squared smooth Bernoulli-`p` stochastic gradient of the rescaled zero-chain. -/
def rescaledChainStochGrad {T d : ℕ} (hTd : T ≤ d) (L lam p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (L * lam / Optimization.zeroChainEll1) •
    liftFin hTd (Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) z)

theorem rescaledChainStochGrad_def {T d : ℕ} (hTd : T ≤ d) (L lam p : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    rescaledChainStochGrad hTd L lam p x z =
      (L * lam / Optimization.zeroChainEll1) •
        liftFin hTd (Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) z) := by rfl

theorem chainProb_pos {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) : 0 < chainProb σ ε := by
  rw [chainProb_def, Optimization.zeroChainVarsigma_def]
  exact lt_min (by positivity) zero_lt_one

theorem chainProb_le_one (σ ε : ℝ) : chainProb σ ε ≤ 1 := by
  rw [chainProb_def]
  exact min_le_right _ _

theorem chainL_pos {Lbar σ ε : ℝ} (hLbar : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε) :
    0 < chainL Lbar σ ε := by
  rw [chainL_def, Optimization.zeroChainEll1_def, Optimization.zeroChainEll1Bar_def]
  have hp := chainProb_pos hσ hε
  positivity

theorem chainL_le {Lbar σ ε : ℝ} (hLbar : 0 < Lbar) : chainL Lbar σ ε ≤ Lbar := by
  rw [chainL_def, Optimization.zeroChainEll1_def, Optimization.zeroChainEll1Bar_def]
  have hsqrt : Real.sqrt (chainProb σ ε) ≤ 1 := by
    calc Real.sqrt (chainProb σ ε) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (chainProb_le_one σ ε)
      _ = 1 := Real.sqrt_one
  have hfrac : (152 / 328 : ℝ) * Lbar ≤ Lbar := by linarith
  have hnonneg : 0 ≤ (152 / 328 : ℝ) * Lbar := by positivity
  calc (152 / 328 : ℝ) * Lbar * Real.sqrt (chainProb σ ε)
      ≤ (152 / 328 : ℝ) * Lbar * 1 := mul_le_mul_of_nonneg_left hsqrt hnonneg
    _ ≤ Lbar := by linarith

theorem chainLambda_pos {Lbar σ ε : ℝ} (hLbar : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε) :
    0 < chainLambda Lbar σ ε := by
  rw [chainLambda_def, Optimization.zeroChainEll1_def]
  have hL := chainL_pos hLbar hσ hε
  positivity

theorem chainL_mul_chainLambda_div_ell1 {Lbar σ ε : ℝ} (hLbar : 0 < Lbar) (hσ : 0 < σ)
    (hε : 0 < ε) :
    chainL Lbar σ ε * chainLambda Lbar σ ε / Optimization.zeroChainEll1 = Real.sqrt (2 * ε) := by
  rw [chainLambda_def]
  have hL : chainL Lbar σ ε ≠ 0 := (chainL_pos hLbar hσ hε).ne'
  have h1 : Optimization.zeroChainEll1 ≠ 0 := by rw [Optimization.zeroChainEll1_def]; norm_num
  field_simp [hL, h1]

/-- Fréchet differentiability of the rescaled zero-chain objective with gradient
`rescaledChainGrad`. -/
theorem hasFDerivAt_rescaledChainObj {T d : ℕ} (hTd : T ≤ d) {L lam : ℝ} (hlam : lam ≠ 0)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (rescaledChainObj hTd L lam) (innerSL ℝ (rescaledChainGrad hTd L lam x)) x := by
  let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin T) := lam⁻¹ • projFinCLM hTd
  have hA : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ lam⁻¹ • projFin hTd y) A x :=
    A.hasFDerivAt
  have hcomp := (Optimization.hasFDerivAt_zeroChainFn T (lam⁻¹ • projFin hTd x)).comp x hA
  have hmul := hcomp.const_mul (L * lam ^ 2 / Optimization.zeroChainEll1)
  have hfun : (fun y ↦ (L * lam ^ 2 / Optimization.zeroChainEll1) *
      Optimization.zeroChainFn T (lam⁻¹ • projFin hTd y)) = rescaledChainObj hTd L lam := by
    ext y; rw [rescaledChainObj_def]
  dsimp only [Function.comp_def] at hmul
  rw [hfun] at hmul
  refine hmul.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, smul_eq_mul, rescaledChainGrad_def, A, projFinCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, real_inner_smul_left,
    real_inner_smul_right, inner_liftFin]
  field_simp [hlam]

/-- Membership of the rescaled zero-chain in `InFuncClass d Δ Lbar`. -/
theorem inFuncClass_rescaledChain {d : ℕ} {Δ Lbar σ ε : ℝ}
    (hΔ : 0 < Δ) (hLbar : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε)
    (hTd : chainDim Δ Lbar σ ε ≤ d) :
    InFuncClass d Δ Lbar
      (rescaledChainObj hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε))
      (rescaledChainGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε)) := by
  set L := chainL Lbar σ ε
  set lam := chainLambda Lbar σ ε
  set T := chainDim Δ Lbar σ ε
  have hL_pos : 0 < L := chainL_pos hLbar hσ hε
  have hL_le : L ≤ Lbar := chainL_le hLbar
  have hlam_pos : 0 < lam := chainLambda_pos hLbar hσ hε
  have hell1_pos : (0 : ℝ) < Optimization.zeroChainEll1 := by
    rw [Optimization.zeroChainEll1_def]; norm_num
  have hΔ0_pos : (0 : ℝ) < Optimization.zeroChainDelta0 := by
    rw [Optimization.zeroChainDelta0_def]; norm_num
  rw [inFuncClass_iff]
  refine ⟨⟨hLbar.le, fun x ↦ hasFDerivAt_rescaledChainObj hTd hlam_pos.ne' x, fun x y ↦ ?_⟩,
    rescaledChainObj hTd L lam 0 - Δ, fun x ↦ ?_, by ring_nf; exact le_rfl⟩
  · have hlip := (Optimization.hasLipschitzGrad_zeroChainFn T).lipschitz
      (lam⁻¹ • projFin hTd x) (lam⁻¹ • projFin hTd y)
    have hcoeff : 0 ≤ L * lam / Optimization.zeroChainEll1 := by positivity
    calc ‖rescaledChainGrad hTd L lam x - rescaledChainGrad hTd L lam y‖
        = ‖(L * lam / Optimization.zeroChainEll1) •
            liftFin hTd (Optimization.zeroChainGrad T (lam⁻¹ • projFin hTd x) -
              Optimization.zeroChainGrad T (lam⁻¹ • projFin hTd y))‖ := by
          rw [rescaledChainGrad_def, rescaledChainGrad_def, ← smul_sub, ← liftFin_sub]
      _ = (L * lam / Optimization.zeroChainEll1) *
            ‖Optimization.zeroChainGrad T (lam⁻¹ • projFin hTd x) -
              Optimization.zeroChainGrad T (lam⁻¹ • projFin hTd y)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff, norm_liftFin]
      _ ≤ (L * lam / Optimization.zeroChainEll1) *
            (Optimization.zeroChainEll1 * ‖lam⁻¹ • projFin hTd x - lam⁻¹ • projFin hTd y‖) :=
          mul_le_mul_of_nonneg_left hlip hcoeff
      _ = L * ‖projFin hTd (x - y)‖ := by
          rw [← smul_sub, ← projFin_sub, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
          field_simp [hlam_pos.ne', hell1_pos.ne']
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_left (norm_projFin_le hTd _) hL_pos.le
      _ ≤ Lbar * ‖x - y‖ := mul_le_mul_of_nonneg_right hL_le (norm_nonneg _)
  · have hgap := Optimization.zeroChainFn_zero_sub_le T (lam⁻¹ • projFin hTd x)
    have hc_pos : 0 < L * lam ^ 2 / Optimization.zeroChainEll1 := by positivity
    have hT_le : (T : ℝ) ≤
        L * Δ / (2 * Optimization.zeroChainDelta0 * Optimization.zeroChainEll1 * ε) := by
      simpa only [T, chainDim_def] using Nat.floor_le (by positivity)
    have hfactor : L * lam ^ 2 / Optimization.zeroChainEll1 =
        2 * Optimization.zeroChainEll1 * ε / L := by
      have hsq := congrArg (· ^ 2) (chainL_mul_chainLambda_div_ell1 hLbar hσ hε)
      rw [Real.sq_sqrt (by positivity)] at hsq
      have hLne : L ≠ 0 := hL_pos.ne'
      have h1ne : Optimization.zeroChainEll1 ≠ 0 := hell1_pos.ne'
      field_simp [hLne, h1ne] at hsq ⊢
      nlinarith
    have hbound : rescaledChainObj hTd L lam 0 - rescaledChainObj hTd L lam x ≤ Δ := by
      rw [rescaledChainObj_def, rescaledChainObj_def, projFin_zero, smul_zero, ← mul_sub]
      calc (L * lam ^ 2 / Optimization.zeroChainEll1) *
              (Optimization.zeroChainFn T 0 -
                Optimization.zeroChainFn T (lam⁻¹ • projFin hTd x))
          ≤ (L * lam ^ 2 / Optimization.zeroChainEll1) *
              (Optimization.zeroChainDelta0 * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hgap hc_pos.le
        _ ≤ (L * lam ^ 2 / Optimization.zeroChainEll1) *
              (Optimization.zeroChainDelta0 *
                (L * Δ / (2 * Optimization.zeroChainDelta0 * Optimization.zeroChainEll1 * ε))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT_le hΔ0_pos.le) hc_pos.le
        _ = Δ := by
            rw [hfactor]
            field_simp [hL_pos.ne', hell1_pos.ne', hΔ0_pos.ne', hε.ne']
    linarith

/-- Membership of the rescaled smoothed Bernoulli-`p` zero-chain gradient in `InOracleClass`. -/
theorem inOracleClass_rescaledChain {d n B : ℕ} {τ : Fin n → ℕ → ℝ} {Δ Lbar σ ε : ℝ}
    (hB : 1 ≤ B) (hτ : IsBatchTimeModel τ) (hLbar : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε)
    (hTd : chainDim Δ Lbar σ ε ≤ d) :
    InOracleClass d n B τ σ Lbar
      (rescaledChainGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε))
      (fun _ ↦ Optimization.zeroChainBernoulliMeasure (chainProb σ ε))
      (fun _ ↦ rescaledChainStochGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε)
        (chainProb σ ε)) := by
  set p := chainProb σ ε
  set L := chainL Lbar σ ε
  set lam := chainLambda Lbar σ ε
  set T := chainDim Δ Lbar σ ε
  have hp0 : 0 < p := chainProb_pos hσ hε
  have hp1 : p ≤ 1 := chainProb_le_one σ ε
  have hL_pos : 0 < L := chainL_pos hLbar hσ hε
  have hlam_pos : 0 < lam := chainLambda_pos hLbar hσ hε
  have hell1_pos : (0 : ℝ) < Optimization.zeroChainEll1 := by
    rw [Optimization.zeroChainEll1_def]; norm_num
  have hell1b_pos : (0 : ℝ) < Optimization.zeroChainEll1Bar := by
    rw [Optimization.zeroChainEll1Bar_def]; norm_num
  have hc_eq : L * lam / Optimization.zeroChainEll1 = Real.sqrt (2 * ε) :=
    chainL_mul_chainLambda_div_ell1 hLbar hσ hε
  have hc_sq : (L * lam / Optimization.zeroChainEll1) ^ 2 = 2 * ε := by
    rw [hc_eq, Real.sq_sqrt (by positivity)]
  have hcont : Continuous (Function.uncurry (rescaledChainStochGrad hTd L lam p)) := by
    have hpair : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (lam⁻¹ • projFin hTd q.1, q.2)) :=
      ((continuous_projFin hTd).comp continuous_fst).const_smul lam⁻¹ |>.prodMk continuous_snd
    have hfun : Function.uncurry (rescaledChainStochGrad hTd L lam p) =
        fun q ↦ (L * lam / Optimization.zeroChainEll1) •
          liftFin hTd (Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd q.1) q.2) := by
      ext ⟨x, z⟩ i; rw [Function.uncurry_apply_pair, rescaledChainStochGrad_def]
    rw [hfun]
    exact (((continuous_liftFin hTd).comp
      ((Optimization.continuous_zeroChainSmoothedGrad T p).comp hpair)).const_smul
        (L * lam / Optimization.zeroChainEll1))
  rw [inOracleClass_iff]
  refine ⟨hB, hτ, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [isUnbiasedBoundedVar_iff]
    refine ⟨Optimization.isProbabilityMeasure_zeroChainBernoulliMeasure hp0.le hp1, hσ.le,
      hcont.stronglyMeasurable, fun x ↦ Optimization.memLp_zeroChainBernoulliMeasure 2 _,
      fun x ↦ ?_, fun x ↦ ?_⟩
    · let S : EuclideanSpace ℝ (Fin T) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        (L * lam / Optimization.zeroChainEll1) • liftFinCLM hTd
      have hcomm := S.integral_comp_comm
        (Optimization.integrable_zeroChainBernoulliMeasure (p := p)
          (Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x)))
      have hS : ∀ z, S (Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) z) =
          rescaledChainStochGrad hTd L lam p x z := fun _ ↦ by
        rw [rescaledChainStochGrad_def]; rfl
      simp_rw [← hS]
      rw [hcomm, Optimization.integral_zeroChainSmoothedGrad T hp0 hp1, rescaledChainGrad_def]
      rfl
    · have hnorm : ∀ z, ‖rescaledChainStochGrad hTd L lam p x z -
          rescaledChainGrad hTd L lam x‖ ^ 2 =
          (2 * ε) * ‖Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) z -
            Optimization.zeroChainGrad T (lam⁻¹ • projFin hTd x)‖ ^ 2 := fun z ↦ by
        rw [rescaledChainStochGrad_def, rescaledChainGrad_def, ← smul_sub, ← liftFin_sub,
          norm_smul, Real.norm_eq_abs, norm_liftFin, mul_pow, sq_abs, hc_sq]
      simp_rw [hnorm]
      rw [integral_const_mul]
      have hvar := Optimization.integral_norm_zeroChainSmoothedGrad_sub_sq_le T hp0 hp1
        (lam⁻¹ • projFin hTd x)
      calc 2 * ε * ∫ z, ‖Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) z -
              Optimization.zeroChainGrad T (lam⁻¹ • projFin hTd x)‖ ^ 2
              ∂Optimization.zeroChainBernoulliMeasure p
          ≤ 2 * ε * (Optimization.zeroChainVarsigma ^ 2 * ((1 - p) / p)) :=
            mul_le_mul_of_nonneg_left hvar (by positivity)
        _ ≤ σ ^ 2 := by
            rcases le_total (2 * ε * Optimization.zeroChainVarsigma ^ 2 / σ ^ 2) 1 with hle | hge
            · have hp_eq : p = 2 * ε * Optimization.zeroChainVarsigma ^ 2 / σ ^ 2 := by
                rw [show p = chainProb σ ε from rfl, chainProb_def]; exact min_eq_left hle
              have hval : 2 * ε * (Optimization.zeroChainVarsigma ^ 2 * ((1 - p) / p)) =
                  σ ^ 2 * (1 - p) := by
                rw [hp_eq]
                have hvar_pos : (0 : ℝ) < Optimization.zeroChainVarsigma := by
                  rw [Optimization.zeroChainVarsigma_def]; norm_num
                field_simp [hε.ne', hvar_pos.ne', hσ.ne']
              rw [hval]; nlinarith [sq_nonneg σ]
            · have hp_eq : p = 1 := by
                rw [show p = chainProb σ ε from rfl, chainProb_def]; exact min_eq_right hge
              rw [hp_eq]; norm_num; positivity
  · rw [isMeanSquaredSmooth_iff]
    refine ⟨hLbar, fun x y ↦ Optimization.integrable_zeroChainBernoulliMeasure _, fun x y ↦ ?_⟩
    have hnorm : ∀ z, ‖rescaledChainStochGrad hTd L lam p x z -
        rescaledChainStochGrad hTd L lam p y z‖ ^ 2 =
        (L * lam / Optimization.zeroChainEll1) ^ 2 *
          ‖Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) z -
            Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd y) z‖ ^ 2 := fun z ↦ by
      rw [rescaledChainStochGrad_def, rescaledChainStochGrad_def, ← smul_sub, ← liftFin_sub,
        norm_smul, Real.norm_eq_abs, norm_liftFin, mul_pow, sq_abs]
    simp_rw [hnorm]
    rw [integral_const_mul]
    have hmss := Optimization.integral_norm_zeroChainSmoothedGrad_sub_grad_sq_le T hp0 hp1
      (lam⁻¹ • projFin hTd x) (lam⁻¹ • projFin hTd y)
    have hcoeff : (L * lam / Optimization.zeroChainEll1) ^ 2 *
        (Optimization.zeroChainEll1Bar ^ 2 / p) * (lam⁻¹) ^ 2 = Lbar ^ 2 := by
      have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
      have hL_eq : L = (Optimization.zeroChainEll1 / Optimization.zeroChainEll1Bar) * Lbar *
          Real.sqrt p := by rw [show L = chainL Lbar σ ε from rfl, chainL_def]
      rw [hL_eq]
      field_simp [hell1_pos.ne', hell1b_pos.ne', hp0.ne', hlam_pos.ne']
      exact hsq
    calc (L * lam / Optimization.zeroChainEll1) ^ 2 *
            ∫ z, ‖Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) z -
              Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd y) z‖ ^ 2
              ∂Optimization.zeroChainBernoulliMeasure p
        ≤ (L * lam / Optimization.zeroChainEll1) ^ 2 *
            ((Optimization.zeroChainEll1Bar ^ 2 / p) *
              ‖lam⁻¹ • projFin hTd x - lam⁻¹ • projFin hTd y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hmss (sq_nonneg _)
      _ = (L * lam / Optimization.zeroChainEll1) ^ 2 *
            (Optimization.zeroChainEll1Bar ^ 2 / p) * (lam⁻¹) ^ 2 *
              ‖projFin hTd (x - y)‖ ^ 2 := by
          rw [← smul_sub, ← projFin_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
      _ = Lbar ^ 2 * ‖projFin hTd (x - y)‖ ^ 2 := by rw [hcoeff]
      _ ≤ Lbar ^ 2 * ‖x - y‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (norm_projFin_le hTd _) 2) (sq_nonneg _)

/-- Large gradient bound: whenever `zeroChainProg 0 x < T`,
`2 * ε < ‖rescaledChainGrad hTd L lam x‖ ^ 2`. -/
theorem norm_rescaledChainGrad_sq_gt_of_coordProg_lt {T d : ℕ} (hTd : T ≤ d)
    {Lbar σ ε : ℝ} (hLbar : 0 < Lbar) (hσ : 0 < σ) (hε : 0 < ε)
    {x : EuclideanSpace ℝ (Fin d)} (hx : Optimization.zeroChainProg 0 x < T) :
    2 * ε < ‖rescaledChainGrad hTd (chainL Lbar σ ε) (chainLambda Lbar σ ε) x‖ ^ 2 := by
  have hlam_pos : 0 < chainLambda Lbar σ ε := chainLambda_pos hLbar hσ hε
  have hprog : Optimization.zeroChainProg 0 ((chainLambda Lbar σ ε)⁻¹ • projFin hTd x) < T := by
    rw [Optimization.zeroChainProg_zero_smul_eq (inv_ne_zero hlam_pos.ne')]
    exact lt_of_le_of_lt (coordProg_projFin_le hTd 0 x) hx
  have hgt : 1 < ‖Optimization.zeroChainGrad T ((chainLambda Lbar σ ε)⁻¹ • projFin hTd x)‖ :=
    Optimization.one_lt_norm_zeroChainGrad_of_coordProg_zero_lt hprog
  have hsq :
      1 < ‖Optimization.zeroChainGrad T ((chainLambda Lbar σ ε)⁻¹ • projFin hTd x)‖ ^ 2 := by
    nlinarith [norm_nonneg
      (Optimization.zeroChainGrad T ((chainLambda Lbar σ ε)⁻¹ • projFin hTd x))]
  rw [rescaledChainGrad_def, norm_smul, Real.norm_eq_abs, norm_liftFin, mul_pow, sq_abs,
    chainL_mul_chainLambda_div_ell1 hLbar hσ hε, Real.sq_sqrt (by positivity)]
  nlinarith

/-- One-step progress bound for the rescaled smoothed stochastic gradient: for every `x` and `z`,
`zeroChainProg 0 (rescaledChainStochGrad hTd L lam p x z) ≤ zeroChainProg 0 x + 1`. -/
theorem coordProg_rescaledChainStochGrad_le {T d : ℕ} (hTd : T ≤ d) {L lam p : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    Optimization.zeroChainProg 0 (rescaledChainStochGrad hTd L lam p x z) ≤
      Optimization.zeroChainProg 0 x + 1 := by
  rw [rescaledChainStochGrad_def]
  by_cases hc : L * lam / Optimization.zeroChainEll1 = 0
  · rw [hc, zero_smul, Optimization.zeroChainProg_zero_right le_rfl]; exact Nat.zero_le _
  · rw [Optimization.zeroChainProg_zero_smul_eq hc, coordProg_liftFin hTd 0 le_rfl]
    have hsupp : Function.support
        (Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) z : Fin T → ℝ) ⊆
        Function.support (Optimization.zeroChainGrad T (lam⁻¹ • projFin hTd x) : Fin T → ℝ) := by
      intro i hi
      simp only [Function.mem_support, Optimization.zeroChainSmoothedGrad_apply] at hi ⊢
      exact left_ne_zero_of_mul hi
    calc Optimization.zeroChainProg 0
            (Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) z)
        ≤ Optimization.zeroChainProg 0 (Optimization.zeroChainGrad T (lam⁻¹ • projFin hTd x)) :=
          Optimization.zeroChainProg_zero_le_of_support_subset hsupp
      _ ≤ Optimization.zeroChainProg (1 / 2) (lam⁻¹ • projFin hTd x) + 1 :=
          Optimization.coordProg_zeroChainGrad_le T _
      _ ≤ Optimization.zeroChainProg 0 (lam⁻¹ • projFin hTd x) + 1 :=
          Nat.add_le_add_right (Optimization.zeroChainProg_antitone _ (by norm_num)) 1
      _ = Optimization.zeroChainProg 0 (projFin hTd x) + 1 := by
          rw [Optimization.zeroChainProg_zero_smul_eq (inv_ne_zero hlam.ne')]
      _ ≤ Optimization.zeroChainProg 0 x + 1 :=
          Nat.add_le_add_right (coordProg_projFin_le hTd 0 x) 1

/-- Zero-noise blocking for the rescaled smoothed stochastic gradient: when `z = 0`,
`zeroChainProg 0 (rescaledChainStochGrad hTd L lam p x 0) ≤ zeroChainProg 0 x`. -/
theorem coordProg_rescaledChainStochGrad_zero_le {T d : ℕ} (hTd : T ≤ d) {L lam p : ℝ}
    (hlam : 0 < lam) (x : EuclideanSpace ℝ (Fin d)) :
    Optimization.zeroChainProg 0 (rescaledChainStochGrad hTd L lam p x 0) ≤
      Optimization.zeroChainProg 0 x := by
  rw [rescaledChainStochGrad_def]
  by_cases hc : L * lam / Optimization.zeroChainEll1 = 0
  · rw [hc, zero_smul, Optimization.zeroChainProg_zero_right le_rfl]; exact Nat.zero_le _
  · rw [Optimization.zeroChainProg_zero_smul_eq hc, coordProg_liftFin hTd 0 le_rfl]
    have hprog : Optimization.zeroChainProg 0
        (Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) 0) ≤
        Optimization.zeroChainProg (1 / 4) (lam⁻¹ • projFin hTd x) := by
      rw [Optimization.zeroChainProg_def]
      refine Finset.max'_le _ _ _ fun k hk ↦ ?_
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact Nat.zero_le _
      · rcases Finset.mem_image.mp hk' with ⟨i, hi, rfl⟩
        have hpos : 0 < |Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) 0 i| :=
          (Finset.mem_filter.mp hi).2
        by_contra hlt
        have hθ := Optimization.zeroChainTheta_eq_one_of_coordProg_quarter_le
          Optimization.isSmoothCutoff_zeroChainGammaBump
          (show Optimization.zeroChainProg (1 / 4) (lam⁻¹ • projFin hTd x) ≤ i.val by omega)
        rw [Optimization.zeroChainSmoothedGrad_apply, Optimization.zeroChainThetaBump_def, hθ,
          zero_div] at hpos
        norm_num at hpos
    calc Optimization.zeroChainProg 0
            (Optimization.zeroChainSmoothedGrad T p (lam⁻¹ • projFin hTd x) 0)
        ≤ Optimization.zeroChainProg (1 / 4) (lam⁻¹ • projFin hTd x) := hprog
      _ ≤ Optimization.zeroChainProg 0 (lam⁻¹ • projFin hTd x) :=
          Optimization.zeroChainProg_antitone _ (by norm_num)
      _ = Optimization.zeroChainProg 0 (projFin hTd x) :=
          Optimization.zeroChainProg_zero_smul_eq (inv_ne_zero hlam.ne') _
      _ ≤ Optimization.zeroChainProg 0 x := coordProg_projFin_le hTd 0 x

end RescaledZeroChain

end Papers.arxiv_2605_08871
