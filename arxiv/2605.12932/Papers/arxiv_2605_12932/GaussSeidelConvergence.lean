module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang, "An NPDo
   Approach for Tensor Block-Diagonalization", arXiv:2605.12932,
   https://arxiv.org/abs/2605.12932. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_12932.Defs

/-!
# Gauss–Seidel Alternating NPDo Convergence Analysis and Multi-Stiefel Extension

Gauss–Seidel alternating NPDo convergence theory in *An NPDo Approach for Tensor
Block-Diagonalization* (`arXiv:2605.12932`), proved under standard Lean axioms in
`namespace Papers.arxiv_2605_12932`:

1. **Isolated cluster-point convergence**: `tendsto_of_isIsolatedClusterPt_of_compact_superset`,
   `tendsto_of_isIsolatedClusterPt_of_isCompact_closure_range`,
   `tendsto_of_isIsolatedClusterPt_of_isCompact_closedBall`,
   `tendsto_of_isIsolatedClusterPt_of_properSpace`, `isolatedconvg_unbounded_dim_counterexample`.
2. **Multi-Stiefel NPDo theory**: `HasModeNPDoAnsatz`, `IsGenAltNPDoSeq`, `gsPrefixLimitTuple`,
   `genNPDo_isUnitaryPolarFactor_of_isMaxOn`, `genAltNPDo_sweep_ascent`,
   `genAltNPDo_accum_isUnitaryPolarFactor`, `genAltNPDo_polar_of_mapClusterPt_of_prefix_rank_eq`,
   `genAltNPDo_tendsto_of_isIsolatedClusterPt`, `genAltNPDo_summable_sq_sinThetaFrobenius`,
   `genAltNPDo_summable_proj_residual`, `genAltNPDo_tendsto_proj_residual_and_sinTheta`.
3. **PTBD convergence & errata**: `hasModeNPDoAnsatz_ptbd`, `gsIntermGrad`, `gsLimitIntermTuple`,
   `altNPDo_sweep_ascent`, `altNPDo_monotone`, `altNPDo_tendsto_ptbdObj`,
   `altNPDo_accum_isUnitaryPolarFactor`, `thm42b_extraneous_postfactor_counterexample`,
   `altNPDo_prefix_eq_and_polarKKT_of_rank_eq`,
   `altNPDo_isPTBDPolarKKT_of_mapClusterPt_of_prefix_rank_eq`,
   `altNPDo_tendsto_of_isIsolatedClusterPt`, `altNPDo_summable_sq_sinThetaFrobenius`,
   `altNPDo_summable_proj_residual`, `altNPDo_tendsto_proj_residual_and_sinTheta`,
   `altNPDo_tendsto_first_mode_proj_residual`.

## Source correspondence & errata

- `NPDo4TensorV2.tex` (`arXiv:2605.12932`), Section 4.1
  (`\label{lm:isolatedconvg}`, `\label{thm:cvg4SCF4NPDo-GS:PBTD}`(a)--(e),
  `\eqref{eq:NPDo-always}`, and Possible Extension `\eqref{eq:opt-on-STM2}`).
- Errata (`README.md#formalization-notes`): `isolatedconvg_unbounded_dim_counterexample` shows
  `\label{lm:isolatedconvg}` needs compactness; `thm42b_extraneous_postfactor_counterexample`
  refutes the extraneous right factor `P_{*\ell}` in `\eqref{eq:BTSVD:KKTatMAX'-GS}`.
-/

public section

namespace Papers.arxiv_2605_12932

open Filter Matrix Topology
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Isolated Cluster-Point Convergence and Counterexample -/

section IsolatedConvergence
variable {G : Type*} [MetricSpace G] {y : ℕ → G} {y_star : G}

/-- Convergence to an isolated cluster point `y_star` inside a compact set `K`. -/
theorem tendsto_of_isIsolatedClusterPt_of_compact_superset
    (hK : ∃ K : Set G, IsCompact K ∧ ∀ i, y i ∈ K) (hiso : Metric.IsIsolatedClusterPt y y_star)
    (hstep : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (y ∘ φ) atTop (𝓝 y_star) → ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ Tendsto (fun r ↦ dist (y (φ (ψ r))) (y (φ (ψ r) + 1))) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 y_star) :=
  Metric.tendsto_of_isIsolatedClusterPt_of_isCompact_range_subseq hK hiso hstep

/-- Convergence to an isolated cluster point `y_star` when `closure (Set.range y)` is compact. -/
theorem tendsto_of_isIsolatedClusterPt_of_isCompact_closure_range
    (hcomp : IsCompact (closure (Set.range y))) (hiso : Metric.IsIsolatedClusterPt y y_star)
    (hstep : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (y ∘ φ) atTop (𝓝 y_star) → ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ Tendsto (fun r ↦ dist (y (φ (ψ r))) (y (φ (ψ r) + 1))) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 y_star) :=
  Metric.tendsto_of_isIsolatedClusterPt_of_isCompact_range_subseq
    ⟨closure (Set.range y), hcomp, fun i ↦ subset_closure (Set.mem_range_self i)⟩ hiso hstep

/-- Convergence to an isolated cluster point `y_star` with a compact closed-ball neighborhood. -/
theorem tendsto_of_isIsolatedClusterPt_of_isCompact_closedBall
    (hloc : ∃ r > 0, IsCompact (Metric.closedBall y_star r))
    (hiso : Metric.IsIsolatedClusterPt y y_star)
    (hstep : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (y ∘ φ) atTop (𝓝 y_star) → ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ Tendsto (fun r ↦ dist (y (φ (ψ r))) (y (φ (ψ r) + 1))) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 y_star) :=
  Metric.tendsto_of_isIsolatedClusterPt_of_isCompact_closedBall_subseq hloc hiso hstep

/-- Convergence to an isolated cluster point `y_star` in a proper metric space. -/
theorem tendsto_of_isIsolatedClusterPt_of_properSpace [ProperSpace G]
    (hiso : Metric.IsIsolatedClusterPt y y_star)
    (hstep : ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (y ∘ φ) atTop (𝓝 y_star) → ∃ ψ : ℕ → ℕ,
      StrictMono ψ ∧ Tendsto (fun r ↦ dist (y (φ (ψ r))) (y (φ (ψ r) + 1))) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 y_star) :=
  Metric.tendsto_of_isIsolatedClusterPt_of_properSpace_subseq hiso hstep

/-- Bounded sequence in `lp (fun _ : ℕ ↦ ℝ) ⊤` with isolated cluster point `0` and
`dist (y i) (y (i + 1)) → 0` that fails to converge to `0`, showing compactness is essential. -/
theorem isolatedconvg_unbounded_dim_counterexample :
    ∃ y : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤, Metric.IsIsolatedClusterPt y 0 ∧ (∀ i : ℕ, ‖y i‖ ≤ 1) ∧
      Tendsto (fun i ↦ dist (y i) (y (i + 1))) atTop (𝓝 0) ∧
      (∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (y ∘ φ) atTop (𝓝 0) → ∃ ψ : ℕ → ℕ,
        StrictMono ψ ∧ Tendsto (fun r ↦ dist (y (φ (ψ r))) (y (φ (ψ r) + 1))) atTop (𝓝 0)) ∧
      ¬ Tendsto y atTop (𝓝 0) :=
  ⟨Metric.lpCounterexampleSeq, Metric.isIsolatedClusterPt_lpCounterexampleSeq,
    Metric.lpCounterexampleSeq_norm_le_one, Metric.tendsto_dist_succ_lpCounterexampleSeq,
    fun φ hφ _ ↦ ⟨id, strictMono_id,
      Metric.tendsto_dist_succ_lpCounterexampleSeq.comp (hφ.tendsto_atTop : Tendsto φ atTop atTop)⟩,
    Metric.not_tendsto_lpCounterexampleSeq⟩
end IsolatedConvergence

/-! ### 2. Multi-Stiefel Alternating NPDo Theory (`\eqref{eq:opt-on-STM2}`) -/

section GeneralMultiStiefelDefs

/-- Mode-wise NPDo Ansatz with scaling factor `κ` on `FactorTuple 𝕜 n k`. -/
def HasModeNPDoAnsatz {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n k : Fin m → ℕ} (f : FactorTuple 𝕜 n k → ℝ)
    (H : FactorTuple 𝕜 n k → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) (κ : ℝ) : Prop :=
  ∀ (P : FactorTuple 𝕜 n k) (ℓ : Fin m) (P_hat : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) (η : ℝ),
    RCLike.re ((P ℓ)ᴴ * H P ℓ).trace + η ≤ RCLike.re (P_hatᴴ * H P ℓ).trace →
      f P + κ * η ≤ f (Function.update P ℓ P_hat)

theorem hasModeNPDoAnsatz_def {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n k : Fin m → ℕ}
    (f : FactorTuple 𝕜 n k → ℝ)
    (H : FactorTuple 𝕜 n k → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) (κ : ℝ) :
    HasModeNPDoAnsatz f H κ =
      (∀ (P : FactorTuple 𝕜 n k) (ℓ : Fin m) (P_hat : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) (η : ℝ),
        RCLike.re ((P ℓ)ᴴ * H P ℓ).trace + η ≤ RCLike.re (P_hatᴴ * H P ℓ).trace →
          f P + κ * η ≤ f (Function.update P ℓ P_hat)) := Eq.refl _

@[simp, grind =] theorem hasModeNPDoAnsatz_iff {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n k : Fin m → ℕ}
    {f : FactorTuple 𝕜 n k → ℝ}
    {H : FactorTuple 𝕜 n k → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜} {κ : ℝ} :
    HasModeNPDoAnsatz f H κ ↔
      ∀ (P : FactorTuple 𝕜 n k) (ℓ : Fin m) (P_hat : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) (η : ℝ),
        RCLike.re ((P ℓ)ᴴ * H P ℓ).trace + η ≤ RCLike.re (P_hatᴴ * H P ℓ).trace →
          f P + κ * η ≤ f (Function.update P ℓ P_hat) := Iff.rfl

/-- General Gauss–Seidel alternating NPDo trajectory predicate for mode-wise matrix maps `H`. -/
def IsGenAltNPDoSeq {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] {m : ℕ}
    {n k : Fin m → ℕ} (H : FactorTuple 𝕜 n k → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜)
    (P : ℕ → FactorTuple 𝕜 n k) : Prop :=
  P 0 ∈ stiefelTupleSet 𝕜 n k ∧ ∀ (j : ℕ) (ℓ : Fin m),
    (H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).IsUnitaryPolarFactor (P (j + 1) ℓ)

theorem isGenAltNPDoSeq_def {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] {m : ℕ}
    {n k : Fin m → ℕ} (H : FactorTuple 𝕜 n k → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜)
    (P : ℕ → FactorTuple 𝕜 n k) :
    IsGenAltNPDoSeq H P = (P 0 ∈ stiefelTupleSet 𝕜 n k ∧ ∀ (j : ℕ) (ℓ : Fin m),
      (H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).IsUnitaryPolarFactor (P (j + 1) ℓ)) := Eq.refl _

@[simp, grind =] theorem isGenAltNPDoSeq_iff {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    {m : ℕ} {n k : Fin m → ℕ}
    {H : FactorTuple 𝕜 n k → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜}
    {P : ℕ → FactorTuple 𝕜 n k} :
    IsGenAltNPDoSeq H P ↔ P 0 ∈ stiefelTupleSet 𝕜 n k ∧ ∀ (j : ℕ) (ℓ : Fin m),
      (H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).IsUnitaryPolarFactor (P (j + 1) ℓ) := Iff.rfl

/-- Every iterate of an `IsGenAltNPDoSeq` trajectory belongs to `stiefelTupleSet 𝕜 n k`. -/
theorem IsGenAltNPDoSeq.mem_stiefelTupleSet {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] {m : ℕ} {n k : Fin m → ℕ}
    {H : FactorTuple 𝕜 n k → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜}
    {P : ℕ → FactorTuple 𝕜 n k} (hP : IsGenAltNPDoSeq H P) (j : ℕ) :
    P j ∈ stiefelTupleSet 𝕜 n k := by
  cases j with
  | zero => exact hP.1
  | succ j => exact mem_stiefelTupleSet_iff.mpr fun ℓ ↦ (hP.2 j ℓ).isUnitaryCols

section PrefixTuple
variable {𝕜 : Type*} {m : ℕ} {n k : Fin m → ℕ}

/-- Gauss–Seidel limit intermediate tuple assembling modes `d < ℓ` from an `(m - 1)`-mode prefix
`P_hat` (indexed strictly by `d.1 + 1 < m`) and modes `ℓ ≤ d` from `P_star`. -/
def gsPrefixLimitTuple (P_star : FactorTuple 𝕜 n k)
    (P_hat : (d : Fin m) → d.1 + 1 < m → Matrix (Fin (n d)) (Fin (k d)) 𝕜) (ℓ : Fin m) :
    FactorTuple 𝕜 n k :=
  fun d ↦ if hd : d < ℓ then P_hat d (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hd) ℓ.isLt)
    else P_star d

theorem gsPrefixLimitTuple_def (P_star : FactorTuple 𝕜 n k)
    (P_hat : (d : Fin m) → d.1 + 1 < m → Matrix (Fin (n d)) (Fin (k d)) 𝕜) (ℓ : Fin m) :
    gsPrefixLimitTuple P_star P_hat ℓ = fun d ↦
      if hd : d < ℓ then P_hat d (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hd) ℓ.isLt)
      else P_star d := Eq.refl _

@[simp, grind =] theorem gsPrefixLimitTuple_apply (P_star : FactorTuple 𝕜 n k)
    (P_hat : (d : Fin m) → d.1 + 1 < m → Matrix (Fin (n d)) (Fin (k d)) 𝕜) (ℓ d : Fin m) :
    gsPrefixLimitTuple P_star P_hat ℓ d =
      if hd : d < ℓ then P_hat d (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hd) ℓ.isLt)
      else P_star d := Eq.refl _

@[simp] theorem gsPrefixLimitTuple_zero (hm : 1 ≤ m) (P_star : FactorTuple 𝕜 n k)
    (P_hat : (d : Fin m) → d.1 + 1 < m → Matrix (Fin (n d)) (Fin (k d)) 𝕜) :
    gsPrefixLimitTuple P_star P_hat ⟨0, hm⟩ = P_star := by
  funext d; simp [gsPrefixLimitTuple_apply, show ¬ d < ⟨0, hm⟩ from fun h ↦ Nat.not_lt_zero d.1 h]

theorem gsPrefixLimitTuple_of_eq {P_star : FactorTuple 𝕜 n k}
    {P_hat : (d : Fin m) → d.1 + 1 < m → Matrix (Fin (n d)) (Fin (k d)) 𝕜}
    (heq : ∀ (d : Fin m) (hd : d.1 + 1 < m), P_hat d hd = P_star d) (ℓ : Fin m) :
    gsPrefixLimitTuple P_star P_hat ℓ = P_star := by
  funext d; by_cases hd : d < ℓ <;> simp [gsPrefixLimitTuple_apply, hd, heq]

theorem gsPrefixLimitTuple_eq_gsIntermTuple (P_star Q_star : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    gsPrefixLimitTuple P_star (fun d _ ↦ Q_star d) ℓ = gsIntermTuple P_star Q_star ℓ := by
  funext d; by_cases hd : d < ℓ <;> simp [gsPrefixLimitTuple_apply, gsIntermTuple_apply, hd]

private def gsPartialTuple (P_curr P_next : FactorTuple 𝕜 n k) (r : ℕ) : FactorTuple 𝕜 n k :=
  fun d ↦ if d.1 < r then P_next d else P_curr d

private lemma gsPartialTuple_succ_eq_update (P_curr P_next : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    gsPartialTuple P_curr P_next (ℓ.1 + 1) =
      Function.update (gsIntermTuple P_curr P_next ℓ) ℓ (P_next ℓ) := by
  funext d; by_cases hd : d = ℓ
  · subst hd; simp [gsPartialTuple]
  · have hiff : (d.1 < ℓ.1 + 1) ↔ d < ℓ := by
      have := Fin.val_ne_of_ne hd; rw [Fin.lt_def]; omega
    simp [gsPartialTuple, gsIntermTuple_apply, hd, hiff]
end PrefixTuple
end GeneralMultiStiefelDefs

section GeneralMultiStiefelTheory
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} {n k : Fin m → ℕ}

/-- Existence of a general Gauss–Seidel alternating NPDo trajectory starting at `P 0 = P₀`. -/
theorem exists_isGenAltNPDoSeq
    (H : FactorTuple 𝕜 n k → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜)
    {P₀ : FactorTuple 𝕜 n k} (hP₀ : P₀ ∈ stiefelTupleSet 𝕜 n k) :
    ∃ P : ℕ → FactorTuple 𝕜 n k, P 0 = P₀ ∧ IsGenAltNPDoSeq H P := by
  have hcard : ∀ ℓ : Fin m, Fintype.card (Fin (k ℓ)) ≤ Fintype.card (Fin (n ℓ)) :=
    fun ℓ ↦ (mem_stiefelTupleSet_iff.mp hP₀ ℓ).card_le
  let step : FactorTuple 𝕜 n k → FactorTuple 𝕜 n k := fun P_curr ↦
    WellFounded.fix (WellFoundedRelation.wf (α := Fin m)) fun ℓ rec ↦
      Classical.choose (Matrix.exists_isUnitaryPolarFactor (hcard ℓ)
        (H (fun d ↦ if hd : d < ℓ then rec d hd else P_curr d) ℓ))
  have hstep : ∀ (P_curr : FactorTuple 𝕜 n k) (ℓ : Fin m),
      (H (gsIntermTuple P_curr (step P_curr) ℓ) ℓ).IsUnitaryPolarFactor (step P_curr ℓ) := by
    intro P_curr ℓ
    have hfix : step P_curr ℓ = Classical.choose (Matrix.exists_isUnitaryPolarFactor (hcard ℓ)
        (H (fun d ↦ if hd : d < ℓ then step P_curr d else P_curr d) ℓ)) :=
      WellFounded.fix_eq (WellFoundedRelation.wf (α := Fin m)) _ ℓ
    have heq : (fun d ↦ if hd : d < ℓ then step P_curr d else P_curr d) =
        gsIntermTuple P_curr (step P_curr) ℓ := by
      funext d; by_cases hd : d < ℓ <;> simp [gsIntermTuple_apply, hd]
    rw [hfix, heq]; exact Classical.choose_spec (Matrix.exists_isUnitaryPolarFactor (hcard ℓ) _)
  exact ⟨fun j ↦ Nat.rec P₀ (fun _ Q ↦ step Q) j, rfl, hP₀, fun j ℓ ↦ hstep _ ℓ⟩

/-- Every subsequence `φ` along a Stiefel-valued sequence `P` admits a further subsequence `ψ`
along which the shifted `(m - 1)`-mode prefix `P (φ (ψ r) + 1) d` (`d.1 + 1 < m`) converges. -/
theorem exists_prefix_subseq_of_mem_stiefelTupleSet {P : ℕ → FactorTuple 𝕜 n k}
    (hmem : ∀ j : ℕ, P j ∈ stiefelTupleSet 𝕜 n k) (φ : ℕ → ℕ) :
    ∃ (P_hat : (d : Fin m) → d.1 + 1 < m → Matrix (Fin (n d)) (Fin (k d)) 𝕜) (ψ : ℕ → ℕ),
      StrictMono ψ ∧
      (∀ (d : Fin m) (hd : d.1 + 1 < m),
        P_hat d hd ∈ Matrix.unitaryColsSet 𝕜 (Fin (n d)) (Fin (k d))) ∧
      ∀ (d : Fin m) (hd : d.1 + 1 < m),
        Tendsto (fun r ↦ P (φ (ψ r) + 1) d) atTop (𝓝 (P_hat d hd)) := by
  have : ∀ ℓ : Fin m, FirstCountableTopology (Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) :=
    fun ℓ ↦ inferInstanceAs (FirstCountableTopology (Fin (n ℓ) → Fin (k ℓ) → 𝕜))
  obtain ⟨Q_star, hQ_mem, ψ, hψ, hQ_lim⟩ :=
    (isCompact_stiefelTupleSet 𝕜 n k).tendsto_subseq fun r ↦ hmem (φ r + 1)
  exact ⟨fun d _ ↦ Q_star d, ψ, hψ,
    fun d _ ↦ Matrix.mem_unitaryColsSet_iff.mpr (mem_stiefelTupleSet_iff.mp hQ_mem d),
    fun d _ ↦ (continuous_apply d).continuousAt.tendsto.comp hQ_lim⟩

section GenAnsatzTheorems
variable {f : FactorTuple 𝕜 n k → ℝ}
  {H : FactorTuple 𝕜 n k → (ℓ : Fin m) → Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜}
  {κ : ℝ} {P : ℕ → FactorTuple 𝕜 n k}

/-- Every global maximizer `P_star` of `f` on `stiefelTupleSet 𝕜 n k` under `HasModeNPDoAnsatz`
(`0 < κ`) satisfies `(H P_star ℓ).IsUnitaryPolarFactor (P_star ℓ)` for all `ℓ`. -/
theorem genNPDo_isUnitaryPolarFactor_of_isMaxOn (hansatz : HasModeNPDoAnsatz f H κ) (hκ : 0 < κ)
    {P_star : FactorTuple 𝕜 n k} (hP_star : P_star ∈ stiefelTupleSet 𝕜 n k)
    (hmax : IsMaxOn f (stiefelTupleSet 𝕜 n k) P_star) (ℓ : Fin m) :
    (H P_star ℓ).IsUnitaryPolarFactor (P_star ℓ) := by
  have hU_ℓ : (P_star ℓ).IsUnitaryCols := mem_stiefelTupleSet_iff.mp hP_star ℓ
  obtain ⟨Q, hQ⟩ := Matrix.exists_isUnitaryPolarFactor hU_ℓ.card_le (H P_star ℓ)
  have hupd_mem : Function.update P_star ℓ Q ∈ stiefelTupleSet 𝕜 n k :=
    mem_stiefelTupleSet_iff.mpr fun d ↦ by
      by_cases hd : d = ℓ
      · subst hd; simpa using hQ.isUnitaryCols
      · simpa [hd] using mem_stiefelTupleSet_iff.mp hP_star d
  let η : ℝ := Matrix.schattenNorm 1 (H P_star ℓ) - RCLike.re ((P_star ℓ)ᴴ * H P_star ℓ).trace
  have hη_nn : 0 ≤ η :=
    sub_nonneg.mpr (Matrix.re_trace_conjTranspose_mul_le_schattenNorm_one hU_ℓ (H P_star ℓ))
  have hlin : RCLike.re ((P_star ℓ)ᴴ * H P_star ℓ).trace + η ≤
      RCLike.re (Qᴴ * H P_star ℓ).trace := by
    rw [hQ.re_trace_conjTranspose_mul_eq]; dsimp [η]; linarith
  have hasc : f P_star + κ * η ≤ f P_star := (hansatz P_star ℓ Q η hlin).trans (hmax hupd_mem)
  have hη_zero : η = 0 := le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hκ) hη_nn
  exact (Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_iff hU_ℓ (H P_star ℓ)).mp
    (by dsimp [η] at hη_zero; linarith)

/-- Quantitative Gauss–Seidel sweep ascent under `HasModeNPDoAnsatz f H κ`. -/
theorem genAltNPDo_sweep_ascent (hansatz : HasModeNPDoAnsatz f H κ) (hP : IsGenAltNPDoSeq H P)
    (j : ℕ) : f (P j) + κ * ∑ ℓ : Fin m,
      (Matrix.schattenNorm 1 (H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ) -
        RCLike.re ((P j ℓ)ᴴ * H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).trace) ≤ f (P (j + 1)) := by
  let g : ℕ → ℝ := fun r ↦ f (gsPartialTuple (P j) (P (j + 1)) r)
  let η : Fin m → ℝ := fun ℓ ↦ Matrix.schattenNorm 1 (H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ) -
    RCLike.re ((P j ℓ)ᴴ * H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).trace
  let η_nat : ℕ → ℝ := fun r ↦ if hr : r < m then η ⟨r, hr⟩ else 0
  have hmode : ∀ ℓ : Fin m, κ * η ℓ ≤ g (ℓ.1 + 1) - g ℓ.1 := fun ℓ ↦ by
    have hself : gsIntermTuple (P j) (P (j + 1)) ℓ ℓ = P j ℓ := by simp [gsIntermTuple_apply]
    have hlin : RCLike.re ((gsIntermTuple (P j) (P (j + 1)) ℓ ℓ)ᴴ *
        H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).trace + η ℓ ≤
        RCLike.re ((P (j + 1) ℓ)ᴴ * H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).trace := by
      rw [hself, (hP.2 j ℓ).re_trace_conjTranspose_mul_eq]; dsimp [η]; linarith
    have hstep := hansatz (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ (P (j + 1) ℓ) (η ℓ) hlin
    have hpart : gsPartialTuple (P j) (P (j + 1)) ℓ.1 = gsIntermTuple (P j) (P (j + 1)) ℓ := by
      funext d; rw [gsPartialTuple, gsIntermTuple_apply]; rfl
    dsimp [g]; rw [hpart, gsPartialTuple_succ_eq_update]; linarith
  have hsum : κ * ∑ ℓ : Fin m, η ℓ ≤ g m - g 0 := by
    rw [Finset.mul_sum, (Finset.sum_congr rfl fun ℓ _ ↦ by simp [η_nat, ℓ.isLt]).trans
      (Fin.sum_univ_eq_sum_range (fun r ↦ κ * η_nat r) m), ← Finset.sum_range_sub g m]
    exact Finset.sum_le_sum fun r hr ↦ by
      have hrm : r < m := Finset.mem_range.mp hr; simpa [η_nat, hrm] using hmode ⟨r, hrm⟩
  have h0 : gsPartialTuple (P j) (P (j + 1)) 0 = P j := by funext d; simp [gsPartialTuple]
  have hm_eq : gsPartialTuple (P j) (P (j + 1)) m = P (j + 1) := by
    funext d; simp [gsPartialTuple, d.isLt]
  dsimp [g] at hsum; rw [hm_eq, h0] at hsum; linarith

/-- Nonnegativity of each mode-wise trace-norm duality gap along an `IsGenAltNPDoSeq` trajectory. -/
theorem genAltNPDo_mode_gap_nonneg (hP : IsGenAltNPDoSeq H P) (j : ℕ) (ℓ : Fin m) :
    0 ≤ Matrix.schattenNorm 1 (H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ) -
      RCLike.re ((P j ℓ)ᴴ * H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).trace :=
  sub_nonneg.mpr (Matrix.re_trace_conjTranspose_mul_le_schattenNorm_one
    (mem_stiefelTupleSet_iff.mp (hP.mem_stiefelTupleSet j) ℓ) _)

/-- Monotonicity of `j ↦ f (P j)` along any `IsGenAltNPDoSeq` trajectory (`0 ≤ κ`). -/
theorem genAltNPDo_monotone (hansatz : HasModeNPDoAnsatz f H κ) (hκ : 0 ≤ κ)
    (hP : IsGenAltNPDoSeq H P) : Monotone (fun j ↦ f (P j)) :=
  monotone_nat_of_le_succ fun j ↦ by
    have hnn := Finset.sum_nonneg fun ℓ (_ : ℓ ∈ Finset.univ) ↦ genAltNPDo_mode_gap_nonneg hP j ℓ
    linarith [genAltNPDo_sweep_ascent hansatz hP j, mul_nonneg hκ hnn]

/-- Convergence of objective values `j ↦ f (P j)` for any continuous objective `f` (`0 ≤ κ`). -/
theorem genAltNPDo_tendsto_obj (hansatz : HasModeNPDoAnsatz f H κ) (hκ : 0 ≤ κ) (hf : Continuous f)
    (hP : IsGenAltNPDoSeq H P) : ∃ f_star : ℝ, Tendsto (fun j ↦ f (P j)) atTop (𝓝 f_star) := by
  obtain ⟨M, hM⟩ := ((isCompact_stiefelTupleSet 𝕜 n k).image hf).bddAbove
  exact ⟨⨆ j, f (P j), tendsto_atTop_ciSup (genAltNPDo_monotone hansatz hκ hP)
    ⟨M, by rintro _ ⟨j, rfl⟩; exact hM ⟨P j, hP.mem_stiefelTupleSet j, rfl⟩⟩⟩

/-- Summability of each mode-wise trace-norm duality gap along an `IsGenAltNPDoSeq` trajectory. -/
theorem genAltNPDo_summable_gap (hansatz : HasModeNPDoAnsatz f H κ) (hκ : 0 < κ)
    (hf : Continuous f) (hP : IsGenAltNPDoSeq H P) (ℓ : Fin m) :
    Summable fun j ↦ Matrix.schattenNorm 1 (H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ) -
      RCLike.re ((P j ℓ)ᴴ * H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).trace := by
  obtain ⟨M, hM⟩ := ((isCompact_stiefelTupleSet 𝕜 n k).image hf).bddAbove
  let η : ℕ → Fin m → ℝ := fun j d ↦ Matrix.schattenNorm 1 (H (gsIntermTuple (P j) (P (j + 1)) d) d)
    - RCLike.re ((P j d)ᴴ * H (gsIntermTuple (P j) (P (j + 1)) d) d).trace
  have hstep : ∀ j : ℕ, η j ℓ ≤ (f (P (j + 1)) - f (P j)) / κ := fun j ↦ by
    have hle := Finset.single_le_sum (fun d _ ↦ genAltNPDo_mode_gap_nonneg hP j d)
      (Finset.mem_univ ℓ)
    rw [le_div_iff₀' hκ]
    linarith [genAltNPDo_sweep_ascent hansatz hP j, mul_le_mul_of_nonneg_left hle hκ.le]
  refine summable_of_sum_range_le (c := (M - f (P 0)) / κ)
    (fun j ↦ genAltNPDo_mode_gap_nonneg hP j ℓ) fun N ↦ ?_
  calc ∑ j ∈ Finset.range N, η j ℓ
      ≤ ∑ j ∈ Finset.range N, (f (P (j + 1)) - f (P j)) / κ := Finset.sum_le_sum fun j _ ↦ hstep j
    _ = (f (P N) - f (P 0)) / κ := by
        rw [← Finset.sum_div, Finset.sum_range_sub (fun j ↦ f (P j)) N]
    _ ≤ (M - f (P 0)) / κ := div_le_div_of_nonneg_right
        (sub_le_sub_right (hM ⟨P N, hP.mem_stiefelTupleSet N, rfl⟩) _) hκ.le

private lemma tendsto_gsIntermTuple_of_tendsto {A B : ℕ → FactorTuple 𝕜 n k}
    {A₀ B₀ : FactorTuple 𝕜 n k} (hA : Tendsto A atTop (𝓝 A₀)) (ℓ : Fin m)
    (hB : ∀ d : Fin m, d < ℓ → Tendsto (fun r ↦ B r d) atTop (𝓝 (B₀ d))) :
    Tendsto (fun r ↦ gsIntermTuple (A r) (B r) ℓ) atTop (𝓝 (gsIntermTuple A₀ B₀ ℓ)) := by
  rw [tendsto_pi_nhds]; intro d; by_cases hd : d < ℓ
  · rw [show (fun r ↦ gsIntermTuple (A r) (B r) ℓ d) = fun r ↦ B r d from
      funext fun r ↦ by simp [gsIntermTuple_apply, hd],
      show gsIntermTuple A₀ B₀ ℓ d = B₀ d by simp [gsIntermTuple_apply, hd]]; exact hB d hd
  · rw [show (fun r ↦ gsIntermTuple (A r) (B r) ℓ d) = fun r ↦ A r d from
      funext fun r ↦ by simp [gsIntermTuple_apply, hd],
      show gsIntermTuple A₀ B₀ ℓ d = A₀ d by simp [gsIntermTuple_apply, hd]]
    exact (continuous_apply d).continuousAt.tendsto.comp hA

omit [RCLike 𝕜] in
private lemma tendsto_sum_finset {ι α : Type*} [TopologicalSpace α] [AddCommMonoid α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {g : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun r ↦ ∑ i ∈ s, f i r) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_re_trace_conjTranspose_mul {n' k' : ℕ}
    {X Y : ℕ → Matrix (Fin n') (Fin k') 𝕜} {X₀ Y₀ : Matrix (Fin n') (Fin k') 𝕜}
    (hX : Tendsto X atTop (𝓝 X₀)) (hY : Tendsto Y atTop (𝓝 Y₀)) :
    Tendsto (fun r ↦ RCLike.re ((X r)ᴴ * Y r).trace) atTop (𝓝 (RCLike.re (X₀ᴴ * Y₀).trace)) := by
  have hXe := fun i j ↦ (continuous_id.matrix_elem i j).continuousAt.tendsto.comp hX
  have hYe := fun i j ↦ (continuous_id.matrix_elem i j).continuousAt.tendsto.comp hY
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply]
  exact RCLike.continuous_re.continuousAt.tendsto.comp (tendsto_sum_finset Finset.univ fun j _ ↦
    tendsto_sum_finset Finset.univ fun i _ ↦ (hXe i j).star.mul (hYe i j))

section GenAccumTheorems
variable {P_star : FactorTuple 𝕜 n k} {φ : ℕ → ℕ}
  {P_hat : (d : Fin m) → d.1 + 1 < m → Matrix (Fin (n d)) (Fin (k d)) 𝕜}

private lemma genAltNPDo_prefix_isUnitaryPolarFactor_aux
    (hH : ∀ ℓ : Fin m, Continuous fun P ↦ H P ℓ) (hP : IsGenAltNPDoSeq H P)
    (hP_lim : Tendsto (fun r ↦ P (φ r)) atTop (𝓝 P_star))
    (hP_hat : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (d : Fin m) (hd : d.1 + 1 < m),
      Tendsto (fun r ↦ P (φ (ψ r) + 1) d) atTop (𝓝 (P_hat d hd))) (d : Fin m) (hd : d.1 + 1 < m) :
    (H (gsPrefixLimitTuple P_star P_hat d) d).IsUnitaryPolarFactor (P_hat d hd) := by
  obtain ⟨ψ, hψ, hψ_lim⟩ := hP_hat
  have hinterm : Tendsto (fun r ↦ gsIntermTuple (P (φ (ψ r))) (P (φ (ψ r) + 1)) d) atTop
      (𝓝 (gsPrefixLimitTuple P_star P_hat d)) := by
    have h := tendsto_gsIntermTuple_of_tendsto (B₀ := gsPrefixLimitTuple P_star P_hat d)
      (hP_lim.comp hψ.tendsto_atTop) d fun c hcd ↦ by
        rw [gsPrefixLimitTuple_apply, dite_eq_left_of_eq_true (eq_true hcd)]
        exact hψ_lim c (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hcd) d.isLt)
    rwa [show gsIntermTuple P_star (gsPrefixLimitTuple P_star P_hat d) d =
      gsPrefixLimitTuple P_star P_hat d from funext fun c ↦ by
        by_cases hcd : c < d <;> simp [gsIntermTuple_apply, gsPrefixLimitTuple_apply, hcd]] at h
  exact Matrix.IsUnitaryPolarFactor.of_tendsto ((hH d).continuousAt.tendsto.comp hinterm)
    (hψ_lim d hd) fun r ↦ hP.2 (φ (ψ r)) d

/-- Accumulation-point polar decomposition for general multi-Stiefel alternating NPDo. -/
theorem genAltNPDo_accum_isUnitaryPolarFactor (hansatz : HasModeNPDoAnsatz f H κ) (hκ : 0 < κ)
    (hf : Continuous f) (hH : ∀ ℓ : Fin m, Continuous fun P ↦ H P ℓ) (hP : IsGenAltNPDoSeq H P)
    (hφ : StrictMono φ) (hP_lim : Tendsto (fun r ↦ P (φ r)) atTop (𝓝 P_star))
    (hP_hat : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (d : Fin m) (hd : d.1 + 1 < m),
      Tendsto (fun r ↦ P (φ (ψ r) + 1) d) atTop (𝓝 (P_hat d hd))) :
    P_star ∈ stiefelTupleSet 𝕜 n k ∧
      ∀ ℓ : Fin m, (H (gsPrefixLimitTuple P_star P_hat ℓ) ℓ).IsUnitaryPolarFactor (P_star ℓ) := by
  have : ∀ ℓ : Fin m, FirstCountableTopology (Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜) :=
    fun ℓ ↦ inferInstanceAs (FirstCountableTopology (Fin (n ℓ) → Fin (k ℓ) → 𝕜))
  have hP_star_mem : P_star ∈ stiefelTupleSet 𝕜 n k :=
    (isClosed_stiefelTupleSet 𝕜 n k).mem_of_tendsto hP_lim
      (Filter.Eventually.of_forall fun r ↦ hP.mem_stiefelTupleSet (φ r))
  refine ⟨hP_star_mem, fun ℓ ↦ ?_⟩
  obtain ⟨ψ, hψ, hψ_lim⟩ := hP_hat
  obtain ⟨Q_star, _, χ, hχ, hQ_lim⟩ :=
    (isCompact_stiefelTupleSet 𝕜 n k).tendsto_subseq fun r ↦ hP.mem_stiefelTupleSet (φ (ψ r) + 1)
  let ω : ℕ → ℕ := fun r ↦ φ (ψ (χ r))
  have hω : StrictMono ω := hφ.comp (hψ.comp hχ)
  have hω_P : Tendsto (fun r ↦ P (ω r)) atTop (𝓝 P_star) := hP_lim.comp (hψ.comp hχ).tendsto_atTop
  have hinterm_eq : gsIntermTuple P_star Q_star ℓ = gsPrefixLimitTuple P_star P_hat ℓ := by
    funext d; by_cases hd : d < ℓ
    · simp only [gsIntermTuple_apply, gsPrefixLimitTuple_apply,
        ite_eq_left_of_eq_true _ _ (eq_true hd), dite_eq_left_of_eq_true (eq_true hd)]
      exact tendsto_nhds_unique ((continuous_apply d).continuousAt.tendsto.comp hQ_lim)
        ((hψ_lim d (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hd) ℓ.isLt)).comp hχ.tendsto_atTop)
    · simp [gsIntermTuple_apply, gsPrefixLimitTuple_apply, hd]
  let H_star := H (gsPrefixLimitTuple P_star P_hat ℓ) ℓ
  have hH_lim : Tendsto (fun r ↦ H (gsIntermTuple (P (ω r)) (P (ω r + 1)) ℓ) ℓ) atTop
      (𝓝 H_star) := (hH ℓ).continuousAt.tendsto.comp (hinterm_eq ▸
    tendsto_gsIntermTuple_of_tendsto hω_P ℓ fun d _ ↦
      (continuous_apply d).continuousAt.tendsto.comp hQ_lim)
  have hQ_ℓ := (continuous_apply ℓ).continuousAt.tendsto.comp hQ_lim
  have hP_ℓ := (continuous_apply ℓ).continuousAt.tendsto.comp hω_P
  have hQ_pol : H_star.IsUnitaryPolarFactor (Q_star ℓ) :=
    Matrix.IsUnitaryPolarFactor.of_tendsto hH_lim hQ_ℓ fun r ↦ hP.2 (ω r) ℓ
  have hgap_lim : Tendsto (fun r ↦
      Matrix.schattenNorm 1 (H (gsIntermTuple (P (ω r)) (P (ω r + 1)) ℓ) ℓ) -
        RCLike.re ((P (ω r) ℓ)ᴴ * H (gsIntermTuple (P (ω r)) (P (ω r + 1)) ℓ) ℓ).trace)
      atTop (𝓝 (Matrix.schattenNorm 1 H_star - RCLike.re ((P_star ℓ)ᴴ * H_star).trace)) := by
    simp_rw [show ∀ r : ℕ, Matrix.schattenNorm 1 (H (gsIntermTuple (P (ω r)) (P (ω r + 1)) ℓ) ℓ) =
      RCLike.re ((P (ω r + 1) ℓ)ᴴ * H (gsIntermTuple (P (ω r)) (P (ω r + 1)) ℓ) ℓ).trace from
      fun r ↦ ((hP.2 (ω r) ℓ).re_trace_conjTranspose_mul_eq).symm]
    rw [← hQ_pol.re_trace_conjTranspose_mul_eq]
    exact (tendsto_re_trace_conjTranspose_mul hQ_ℓ hH_lim).sub
      (tendsto_re_trace_conjTranspose_mul hP_ℓ hH_lim)
  have hgap_zero : Matrix.schattenNorm 1 H_star - RCLike.re ((P_star ℓ)ᴴ * H_star).trace = 0 :=
    tendsto_nhds_unique hgap_lim
      ((genAltNPDo_summable_gap hansatz hκ hf hP ℓ).tendsto_atTop_zero.comp hω.tendsto_atTop)
  exact (Matrix.re_trace_conjTranspose_mul_eq_schattenNorm_one_iff
    (mem_stiefelTupleSet_iff.mp hP_star_mem ℓ) H_star).mp (by linarith)

/-- Polar optimality `(H P_star ℓ).IsUnitaryPolarFactor (P_star ℓ)` when `P_hat` equals `P_star`. -/
theorem genAltNPDo_polar_of_prefix_eq (hansatz : HasModeNPDoAnsatz f H κ) (hκ : 0 < κ)
    (hf : Continuous f) (hH : ∀ ℓ : Fin m, Continuous fun P ↦ H P ℓ) (hP : IsGenAltNPDoSeq H P)
    (hφ : StrictMono φ) (hP_lim : Tendsto (fun r ↦ P (φ r)) atTop (𝓝 P_star))
    (hP_hat : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (d : Fin m) (hd : d.1 + 1 < m),
      Tendsto (fun r ↦ P (φ (ψ r) + 1) d) atTop (𝓝 (P_hat d hd)))
    (heq : ∀ (d : Fin m) (hd : d.1 + 1 < m), P_hat d hd = P_star d) (ℓ : Fin m) :
    (H P_star ℓ).IsUnitaryPolarFactor (P_star ℓ) := by
  have hpol := (genAltNPDo_accum_isUnitaryPolarFactor hansatz hκ hf hH hP hφ hP_lim hP_hat).2 ℓ
  rwa [gsPrefixLimitTuple_of_eq heq ℓ] at hpol

/-- Prefix full-rank uniqueness: if `(H P_star d).rank = k d` for `d.1 + 1 < m`, then `P_hat =
P_star`. -/
theorem genAltNPDo_prefix_eq_of_rank_eq (hansatz : HasModeNPDoAnsatz f H κ) (hκ : 0 < κ)
    (hf : Continuous f) (hH : ∀ ℓ : Fin m, Continuous fun P ↦ H P ℓ) (hP : IsGenAltNPDoSeq H P)
    (hφ : StrictMono φ) (hP_lim : Tendsto (fun r ↦ P (φ r)) atTop (𝓝 P_star))
    (hP_hat : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (d : Fin m) (hd : d.1 + 1 < m),
      Tendsto (fun r ↦ P (φ (ψ r) + 1) d) atTop (𝓝 (P_hat d hd)))
    (hrank : ∀ d : Fin m, d.1 + 1 < m → (H P_star d).rank = k d) :
    ∀ (d : Fin m) (hd : d.1 + 1 < m), P_hat d hd = P_star d := by
  obtain ⟨hP_star_mem, hpol_star⟩ :=
    genAltNPDo_accum_isUnitaryPolarFactor hansatz hκ hf hH hP hφ hP_lim hP_hat
  intro d; exact WellFoundedLT.induction
    (motive := fun d ↦ ∀ hd : d.1 + 1 < m, P_hat d hd = P_star d) d fun d ih hd ↦ by
      have hpref : gsPrefixLimitTuple P_star P_hat d = P_star := funext fun c ↦ by
        by_cases hcd : c < d
        · simp [gsPrefixLimitTuple_apply, hcd,
            ih c hcd (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hcd) d.isLt)]
        · simp [gsPrefixLimitTuple_apply, hcd]
      have h1 : (H P_star d).IsUnitaryPolarFactor (P_star d) := by
        have hp := hpol_star d; rwa [hpref] at hp
      have h2 : (H P_star d).IsUnitaryPolarFactor (P_hat d hd) := by
        have hp := genAltNPDo_prefix_isUnitaryPolarFactor_aux hH hP hP_lim hP_hat d hd
        rwa [hpref] at hp
      exact ((Matrix.subsingleton_isUnitaryPolarFactor_iff_rank_eq
        (mem_stiefelTupleSet_iff.mp hP_star_mem d).card_le (H P_star d)).mpr
          (by simpa using hrank d hd)) h2 h1
end GenAccumTheorems

/-- Cluster-point polar optimality under prefix full rank `(H P_star d).rank = k d`. -/
theorem genAltNPDo_polar_of_mapClusterPt_of_prefix_rank_eq (hansatz : HasModeNPDoAnsatz f H κ)
    (hκ : 0 < κ) (hf : Continuous f) (hH : ∀ ℓ : Fin m, Continuous fun P ↦ H P ℓ)
    (hP : IsGenAltNPDoSeq H P) {P_star : FactorTuple 𝕜 n k} (hcluster : MapClusterPt P_star atTop P)
    (hrank : ∀ d : Fin m, d.1 + 1 < m → (H P_star d).rank = k d) (ℓ : Fin m) :
    (H P_star ℓ).IsUnitaryPolarFactor (P_star ℓ) := by
  have : ∀ d : Fin m, FirstCountableTopology (Matrix (Fin (n d)) (Fin (k d)) 𝕜) :=
    fun d ↦ inferInstanceAs (FirstCountableTopology (Fin (n d) → Fin (k d) → 𝕜))
  obtain ⟨φ, hφ, hP_lim⟩ := Filter.subseq_tendsto_of_neBot hcluster
  obtain ⟨P_hat, ψ, hψ, _, hψ_lim⟩ :=
    exists_prefix_subseq_of_mem_stiefelTupleSet hP.mem_stiefelTupleSet φ
  exact genAltNPDo_polar_of_prefix_eq hansatz hκ hf hH hP hφ hP_lim ⟨ψ, hψ, hψ_lim⟩
    (genAltNPDo_prefix_eq_of_rank_eq hansatz hκ hf hH hP hφ hP_lim ⟨ψ, hψ, hψ_lim⟩ hrank) ℓ

open scoped Matrix.Norms.Frobenius in
/-- Full-sequence convergence at an isolated full-rank cluster point for `IsGenAltNPDoSeq`. -/
theorem genAltNPDo_tendsto_of_isIsolatedClusterPt (hansatz : HasModeNPDoAnsatz f H κ) (hκ : 0 < κ)
    (hf : Continuous f) (hH : ∀ ℓ : Fin m, Continuous fun P ↦ H P ℓ) (hP : IsGenAltNPDoSeq H P)
    {P_star : FactorTuple 𝕜 n k} (hiso : Metric.IsIsolatedClusterPt P P_star)
    (hrank : ∀ ℓ : Fin m, (H P_star ℓ).rank = k ℓ) :
    Tendsto P atTop (𝓝 P_star) ∧ ∀ ℓ : Fin m, (H P_star ℓ).IsUnitaryPolarFactor (P_star ℓ) := by
  have : ∀ d : Fin m, FirstCountableTopology (Matrix (Fin (n d)) (Fin (k d)) 𝕜) :=
    fun d ↦ inferInstanceAs (FirstCountableTopology (Fin (n d) → Fin (k d) → 𝕜))
  have hpol_star := genAltNPDo_polar_of_mapClusterPt_of_prefix_rank_eq hansatz hκ hf hH hP
    hiso.mapClusterPt fun d _ ↦ hrank d
  refine ⟨tendsto_of_isIsolatedClusterPt_of_compact_superset
    ⟨stiefelTupleSet 𝕜 n k, isCompact_stiefelTupleSet 𝕜 n k, hP.mem_stiefelTupleSet⟩ hiso ?_,
    hpol_star⟩
  intro φ _ hφ_lim
  obtain ⟨Q_star, _, ψ, hψ, hQ_lim⟩ :=
    (isCompact_stiefelTupleSet 𝕜 n k).tendsto_subseq fun r ↦ hP.mem_stiefelTupleSet (φ r + 1)
  have hφψ_lim := hφ_lim.comp hψ.tendsto_atTop
  have hQ_eq : ∀ ℓ : Fin m, Q_star ℓ = P_star ℓ := fun ℓ ↦
    WellFoundedLT.induction (motive := fun ℓ ↦ Q_star ℓ = P_star ℓ) ℓ fun ℓ ih ↦ by
      have hinterm_lim := tendsto_gsIntermTuple_of_tendsto hφψ_lim ℓ fun d _ ↦
        (continuous_apply d).continuousAt.tendsto.comp hQ_lim
      rw [show gsIntermTuple P_star Q_star ℓ = P_star from funext fun d ↦ by
        by_cases hd : d < ℓ <;> simp [gsIntermTuple_apply, hd, ih]] at hinterm_lim
      exact ((Matrix.subsingleton_isUnitaryPolarFactor_iff_rank_eq
        (hpol_star ℓ).isUnitaryCols.card_le (H P_star ℓ)).mpr (by simpa using hrank ℓ))
          (Matrix.IsUnitaryPolarFactor.of_tendsto ((hH ℓ).continuousAt.tendsto.comp hinterm_lim)
            ((continuous_apply ℓ).continuousAt.tendsto.comp hQ_lim) fun r ↦ hP.2 (φ (ψ r)) ℓ)
          (hpol_star ℓ)
  rw [funext hQ_eq] at hQ_lim; exact ⟨ψ, hψ, by simpa [dist_self] using hφψ_lim.dist hQ_lim⟩

/-- Summability of weighted squared subspace `sin Θ` steps along an `IsGenAltNPDoSeq` trajectory. -/
theorem genAltNPDo_summable_sq_sinThetaFrobenius (hansatz : HasModeNPDoAnsatz f H κ) (hκ : 0 < κ)
    (hf : Continuous f) (hP : IsGenAltNPDoSeq H P) (ℓ : Fin m) :
    Summable fun j ↦ (H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).minSingularValue *
      ((LinearMap.range (P (j + 1) ℓ).toEuclideanLin).sinThetaFrobenius
        (LinearMap.range (P j ℓ).toEuclideanLin)) ^ 2 :=
  Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Matrix.minSingularValue_nonneg _) (sq_nonneg _))
    (fun j ↦ (hP.2 j ℓ).minSingularValue_mul_sq_sinThetaFrobenius_le_two_mul
      (mem_stiefelTupleSet_iff.mp (hP.mem_stiefelTupleSet j) ℓ))
    ((genAltNPDo_summable_gap hansatz hκ hf hP ℓ).mul_left 2)

open scoped Matrix.Norms.Frobenius in
/-- Summability of normalized squared KKT projection residuals along `IsGenAltNPDoSeq`. -/
theorem genAltNPDo_summable_proj_residual (hansatz : HasModeNPDoAnsatz f H κ) (hκ : 0 < κ)
    (hf : Continuous f) (hP : IsGenAltNPDoSeq H P) (ℓ : Fin m) :
    Summable fun j ↦ (H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).minSingularValue *
      (‖H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ -
          P j ℓ * ((P j ℓ)ᴴ * H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ)‖ ^ 2 /
        ‖H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ‖ ^ 2) :=
  Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (Matrix.minSingularValue_nonneg _) (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    (fun j ↦ mul_le_mul_of_nonneg_left
      ((hP.2 j ℓ).frobenius_norm_sq_sub_proj_div_le_sq_sinThetaFrobenius
        (mem_stiefelTupleSet_iff.mp (hP.mem_stiefelTupleSet j) ℓ))
      (Matrix.minSingularValue_nonneg _))
    (genAltNPDo_summable_sq_sinThetaFrobenius hansatz hκ hf hP ℓ)

private lemma tendsto_zero_of_summable_weighted_sq {σ a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    (hsum : Summable fun j ↦ σ j * a j ^ 2) (hσ : ∃ c > 0, ∀ᶠ j in atTop, c ≤ σ j) :
    Tendsto a atTop (𝓝 0) := by
  obtain ⟨c, hc_pos, hc⟩ := hσ
  have hsq_lim := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hsum.tendsto_atTop_zero.div_const c)
    (Filter.Eventually.of_forall fun j ↦ sq_nonneg (a j))
    (hc.mono fun j hj ↦ (le_div_iff₀' hc_pos).mpr (mul_le_mul_of_nonneg_right hj (sq_nonneg _)))
  rw [funext fun j ↦ (Real.sqrt_sq (ha_nn j)).symm, ← Real.sqrt_zero]
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim

open scoped Matrix.Norms.Frobenius in
/-- Non-degeneracy and vanishing of relative projection residuals and subspace angles. -/
theorem genAltNPDo_tendsto_proj_residual_and_sinTheta (hansatz : HasModeNPDoAnsatz f H κ)
    (hκ : 0 < κ) (hf : Continuous f) (hP : IsGenAltNPDoSeq H P) {ℓ : Fin m}
    (hσ : ∃ c > 0, ∀ᶠ j in atTop, c ≤ (H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).minSingularValue) :
    1 ≤ k ℓ ∧ (∀ᶠ j in atTop, H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ ≠ 0 ∧
        ‖H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ‖ ≠ 0) ∧
      Tendsto (fun j ↦ ‖H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ -
          P j ℓ * ((P j ℓ)ᴴ * H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ)‖ /
        ‖H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ‖) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ (LinearMap.range (P (j + 1) ℓ).toEuclideanLin).sinThetaFrobenius
        (LinearMap.range (P j ℓ).toEuclideanLin)) atTop (𝓝 0) := by
  obtain ⟨c, hc_pos, hc_ev⟩ := hσ
  obtain ⟨j₀, hj₀⟩ := hc_ev.exists
  obtain ⟨⟨r₀⟩, _⟩ := (Matrix.minSingularValue_pos_iff _).mp (lt_of_lt_of_le hc_pos hj₀)
  have hne : ∀ᶠ j in atTop, H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ ≠ 0 ∧
      ‖H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ‖ ≠ 0 := hc_ev.mono fun j hj ↦ by
    have hne0 : H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ ≠ 0 := fun h0 ↦ by
      rw [h0, Matrix.minSingularValue_zero] at hj; linarith
    exact ⟨hne0, norm_ne_zero_iff.mpr hne0⟩
  have hres_sum : Summable fun j ↦ (H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ).minSingularValue *
      (‖H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ -
          P j ℓ * ((P j ℓ)ᴴ * H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ)‖ /
        ‖H (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ‖) ^ 2 := by
    simp_rw [div_pow]; exact genAltNPDo_summable_proj_residual hansatz hκ hf hP ℓ
  exact ⟨Nat.one_le_of_lt r₀.isLt, hne,
    tendsto_zero_of_summable_weighted_sq (fun _ ↦ div_nonneg (norm_nonneg _) (norm_nonneg _))
      hres_sum ⟨c, hc_pos, hc_ev⟩,
    tendsto_zero_of_summable_weighted_sq (fun _ ↦ Submodule.sinThetaFrobenius_nonneg _ _)
      (genAltNPDo_summable_sq_sinThetaFrobenius hansatz hκ hf hP ℓ) ⟨c, hc_pos, hc_ev⟩⟩
end GenAnsatzTheorems
end GeneralMultiStiefelTheory

/-! ### 3. PTBD Gauss–Seidel Convergence and Counterexample -/

section PTBDGaussSeidelDefs

/-- Gauss–Seidel intermediate partial gradient evaluating `ptbdScaledGrad` at `gsIntermTuple`. -/
def gsIntermGrad {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : ℕ → FactorTuple 𝕜 n k) (j : ℕ) (ℓ : Fin m) : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜 :=
  ptbdScaledGrad B b hk (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ

theorem gsIntermGrad_def {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ}
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : ℕ → FactorTuple 𝕜 n k) (j : ℕ) (ℓ : Fin m) :
    gsIntermGrad B b hk P j ℓ =
      ptbdScaledGrad B b hk (gsIntermTuple (P j) (P (j + 1)) ℓ) ℓ := Eq.refl _

/-- On the first mode `0 : Fin (m + 1)`, `gsIntermGrad` coincides with `ptbdScaledGrad` at `P j`. -/
@[simp] theorem gsIntermGrad_zero {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ}
    {n k : Fin (m + 1) → ℕ} (B : ((ℓ : Fin (m + 1)) → Fin (n ℓ)) → 𝕜)
    (b : Fin (m + 1) → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ)
    (P : ℕ → FactorTuple 𝕜 n k) (j : ℕ) :
    gsIntermGrad B b hk P j 0 = ptbdScaledGrad B b hk (P j) 0 := by
  rw [gsIntermGrad_def, gsIntermTuple_zero]

/-- On mode `⟨0, hm⟩ : Fin m` (`1 ≤ m`), `gsIntermGrad` coincides with `ptbdScaledGrad` at `P j`. -/
@[simp] theorem gsIntermGrad_zero_fin {𝕜 : Type*} [CommSemiring 𝕜] [StarRing 𝕜] {m t : ℕ}
    (hm : 1 ≤ m) {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ)
    (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : ℕ → FactorTuple 𝕜 n k) (j : ℕ) :
    gsIntermGrad B b hk P j ⟨0, hm⟩ = ptbdScaledGrad B b hk (P j) ⟨0, hm⟩ := by
  rw [gsIntermGrad_def, show gsIntermTuple (P j) (P (j + 1)) ⟨0, hm⟩ = P j from funext fun d ↦ by
    simp [gsIntermTuple_apply, show ¬ d < ⟨0, hm⟩ from fun h ↦ Nat.not_lt_zero d.1 h]]

/-- Full-tuple Gauss–Seidel limit intermediate tuple overload via `gsIntermTuple`. -/
def gsLimitIntermTuple {𝕜 : Type*} {m : ℕ} {n k : Fin m → ℕ}
    (P_star P_hat_star : FactorTuple 𝕜 n k) (ℓ : Fin m) : FactorTuple 𝕜 n k :=
  gsIntermTuple P_star P_hat_star ℓ

theorem gsLimitIntermTuple_def {𝕜 : Type*} {m : ℕ} {n k : Fin m → ℕ}
    (P_star P_hat_star : FactorTuple 𝕜 n k) (ℓ : Fin m) :
    gsLimitIntermTuple P_star P_hat_star ℓ = gsIntermTuple P_star P_hat_star ℓ := Eq.refl _

@[simp, grind =] theorem gsLimitIntermTuple_apply {𝕜 : Type*} {m : ℕ} {n k : Fin m → ℕ}
    (P_star P_hat_star : FactorTuple 𝕜 n k) (ℓ d : Fin m) :
    gsLimitIntermTuple P_star P_hat_star ℓ d = if d < ℓ then P_hat_star d else P_star d := by
  rw [gsLimitIntermTuple_def, gsIntermTuple_apply]

theorem isAltNPDoSeq_iff_isGenAltNPDoSeq {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] {m t : ℕ} {n k : Fin m → ℕ} (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜)
    (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) (P : ℕ → FactorTuple 𝕜 n k) :
    IsAltNPDoSeq B b hk P ↔ IsGenAltNPDoSeq (ptbdScaledGrad B b hk) P := by
  rw [isAltNPDoSeq_iff, isGenAltNPDoSeq_iff]
end PTBDGaussSeidelDefs

section PTBDGaussSeidelConvergence
variable {𝕜 : Type*} [RCLike 𝕜] {m t : ℕ} {n k : Fin m → ℕ}

/-- `ptbdObj B b hk` and `ptbdScaledGrad B b hk` satisfy `HasModeNPDoAnsatz` with `κ = 2` (`1 ≤ m`).
-/
theorem hasModeNPDoAnsatz_ptbd (hm : 1 ≤ m)
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) :
    HasModeNPDoAnsatz (ptbdObj B b hk) (ptbdScaledGrad B b hk) 2 := by
  intro P ℓ P_hat η hlin
  have hgram : modeGram B b hk (Function.update P ℓ P_hat) ℓ = modeGram B b hk P ℓ :=
    funext fun s ↦ modeGram_congr_off B b hk (fun j hj ↦ Function.update_of_ne hj P_hat P) s
  have hre : ∀ X : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜,
      RCLike.re (Xᴴ * Matrix.coupledTraceGrad (modeGram B b hk P ℓ)
        (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) (P ℓ)).trace =
        2 * RCLike.re (Xᴴ * ptbdScaledGrad B b hk P ℓ).trace := fun X ↦ by
    rw [← two_smul_ptbdScaledGrad_eq_coupledTraceGrad, two_smul, Matrix.mul_add, trace_add,
      map_add]; ring
  rw [ptbdObj_eq_coupledTraceObj hm B b hk P ℓ,
    ptbdObj_eq_coupledTraceObj hm B b hk (Function.update P ℓ P_hat) ℓ, hgram,
    Function.update_self]
  exact Matrix.coupledTraceObj_ge_of_re_trace_ge (posSemidef_modeGram B b hk P ℓ)
    (fun s ↦ blockColSelector 𝕜 (b ℓ) (hk ℓ) s) (by rw [hre (P ℓ), hre P_hat]; linarith)

/-- With `(2 : 𝕜) • ptbdScaledGrad B b hk P ℓ`, `ptbdObj` satisfies `HasModeNPDoAnsatz` (`κ = 1`).
-/
theorem hasModeNPDoAnsatz_two_smul_ptbd (hm : 1 ≤ m)
    (B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜) (b : Fin m → Fin t → ℕ) (hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ) :
    HasModeNPDoAnsatz (ptbdObj B b hk) (fun P ℓ ↦ (2 : 𝕜) • ptbdScaledGrad B b hk P ℓ) 1 := by
  intro P ℓ P_hat η hlin
  have hre : ∀ X : Matrix (Fin (n ℓ)) (Fin (k ℓ)) 𝕜,
      RCLike.re (Xᴴ * (2 : 𝕜) • ptbdScaledGrad B b hk P ℓ).trace =
        2 * RCLike.re (Xᴴ * ptbdScaledGrad B b hk P ℓ).trace := fun X ↦ by
    rw [two_smul, Matrix.mul_add, trace_add, map_add]; ring
  rw [hre (P ℓ), hre P_hat] at hlin
  linarith [hasModeNPDoAnsatz_ptbd hm B b hk P ℓ P_hat (η / 2) (by linarith)]

section PTBDSeqTheorems
variable {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ}
  {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ} {P : ℕ → FactorTuple 𝕜 n k}

omit [RCLike 𝕜] in
private lemma IsAltNPDoSeq.toGen {𝕜 : Type*} [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜]
    {B : ((ℓ : Fin m) → Fin (n ℓ)) → 𝕜} {b : Fin m → Fin t → ℕ} {hk : ∀ ℓ, ∑ s, b ℓ s = k ℓ}
    {P : ℕ → FactorTuple 𝕜 n k} (hP : IsAltNPDoSeq B b hk P) :
    IsGenAltNPDoSeq (ptbdScaledGrad B b hk) P :=
  (isAltNPDoSeq_iff_isGenAltNPDoSeq B b hk P).mp hP

/-- Existence of a convergent shifted `(m - 1)`-mode prefix subsequence along any subsequence `φ`.
-/
theorem altNPDo_exists_prefix_subseq (hP : IsAltNPDoSeq B b hk P) (φ : ℕ → ℕ) :
    ∃ (P_hat : (d : Fin m) → d.1 + 1 < m → Matrix (Fin (n d)) (Fin (k d)) 𝕜) (ψ : ℕ → ℕ),
      StrictMono ψ ∧
      (∀ (d : Fin m) (hd : d.1 + 1 < m),
        P_hat d hd ∈ Matrix.unitaryColsSet 𝕜 (Fin (n d)) (Fin (k d))) ∧
      ∀ (d : Fin m) (hd : d.1 + 1 < m),
        Tendsto (fun r ↦ P (φ (ψ r) + 1) d) atTop (𝓝 (P_hat d hd)) :=
  exists_prefix_subseq_of_mem_stiefelTupleSet hP.mem_stiefelTupleSet φ

/-- Quantitative Gauss–Seidel sweep ascent for PTBD (`1 ≤ m`) with factor `2`. -/
theorem altNPDo_sweep_ascent (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P) (j : ℕ) :
    ptbdObj B b hk (P j) + 2 * ∑ ℓ : Fin m, (Matrix.schattenNorm 1 (gsIntermGrad B b hk P j ℓ) -
        RCLike.re ((P j ℓ)ᴴ * gsIntermGrad B b hk P j ℓ).trace) ≤ ptbdObj B b hk (P (j + 1)) := by
  simp_rw [gsIntermGrad_def]; exact genAltNPDo_sweep_ascent (hasModeNPDoAnsatz_ptbd hm B b hk)
    hP.toGen j

/-- Unscaled sweep ascent inequality for PTBD (`1 ≤ m`). -/
theorem altNPDo_sweep_ascent_unscaled (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P) (j : ℕ) :
    ptbdObj B b hk (P j) + ∑ ℓ : Fin m, (Matrix.schattenNorm 1 (gsIntermGrad B b hk P j ℓ) -
        RCLike.re ((P j ℓ)ᴴ * gsIntermGrad B b hk P j ℓ).trace) ≤ ptbdObj B b hk (P (j + 1)) := by
  have hnn : 0 ≤ ∑ ℓ : Fin m, (Matrix.schattenNorm 1 (gsIntermGrad B b hk P j ℓ) -
      RCLike.re ((P j ℓ)ᴴ * gsIntermGrad B b hk P j ℓ).trace) := Finset.sum_nonneg fun ℓ _ ↦ by
    rw [gsIntermGrad_def]; exact genAltNPDo_mode_gap_nonneg hP.toGen j ℓ
  linarith [altNPDo_sweep_ascent hm hP j]

/-- Monotonicity of `j ↦ ptbdObj B b hk (P j)` along any PTBD Gauss–Seidel trajectory (`1 ≤ m`). -/
theorem altNPDo_monotone (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P) :
    Monotone (fun j ↦ ptbdObj B b hk (P j)) :=
  genAltNPDo_monotone (hasModeNPDoAnsatz_ptbd hm B b hk) (by norm_num) hP.toGen

/-- Convergence of objective values `j ↦ ptbdObj B b hk (P j)` along `IsAltNPDoSeq` (`1 ≤ m`). -/
theorem altNPDo_tendsto_ptbdObj (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P) :
    ∃ f_star : ℝ, Tendsto (fun j ↦ ptbdObj B b hk (P j)) atTop (𝓝 f_star) :=
  genAltNPDo_tendsto_obj (hasModeNPDoAnsatz_ptbd hm B b hk) (by norm_num)
    (continuous_ptbdObj B b hk) hP.toGen

section PTBDAccumTheorems
variable {P_star : FactorTuple 𝕜 n k} {φ : ℕ → ℕ}
  {P_hat : (d : Fin m) → d.1 + 1 < m → Matrix (Fin (n d)) (Fin (k d)) 𝕜}

/-- Accumulation-point polar decomposition for PTBD (`1 ≤ m`) via `gsPrefixLimitTuple`. -/
theorem altNPDo_accum_isUnitaryPolarFactor (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P)
    (hφ : StrictMono φ) (hP_lim : Tendsto (fun r ↦ P (φ r)) atTop (𝓝 P_star))
    (hP_hat : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (d : Fin m) (hd : d.1 + 1 < m),
      Tendsto (fun r ↦ P (φ (ψ r) + 1) d) atTop (𝓝 (P_hat d hd))) :
    P_star ∈ stiefelTupleSet 𝕜 n k ∧ ∀ ℓ : Fin m,
      (ptbdScaledGrad B b hk (gsPrefixLimitTuple P_star P_hat ℓ) ℓ).IsUnitaryPolarFactor
        (P_star ℓ) :=
  genAltNPDo_accum_isUnitaryPolarFactor (hasModeNPDoAnsatz_ptbd hm B b hk) (by norm_num)
    (continuous_ptbdObj B b hk) (continuous_ptbdScaledGrad B b hk) hP.toGen hφ hP_lim hP_hat

/-- Polar-KKT and first-order KKT stationarity when `P_hat d hd = P_star d` for all `d.1 + 1 < m`.
-/
theorem altNPDo_isPTBDPolarKKT_of_prefix_eq (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P)
    (hφ : StrictMono φ) (hP_lim : Tendsto (fun r ↦ P (φ r)) atTop (𝓝 P_star))
    (hP_hat : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (d : Fin m) (hd : d.1 + 1 < m),
      Tendsto (fun r ↦ P (φ (ψ r) + 1) d) atTop (𝓝 (P_hat d hd)))
    (heq : ∀ (d : Fin m) (hd : d.1 + 1 < m), P_hat d hd = P_star d) :
    IsPTBDPolarKKT B b hk P_star ∧ IsPTBDKKT B b hk P_star := by
  have hpol : IsPTBDPolarKKT B b hk P_star := (isPTBDPolarKKT_iff B b hk P_star).mpr <|
    genAltNPDo_polar_of_prefix_eq (hasModeNPDoAnsatz_ptbd hm B b hk) (by norm_num)
      (continuous_ptbdObj B b hk) (continuous_ptbdScaledGrad B b hk) hP.toGen hφ hP_lim hP_hat heq
  exact ⟨hpol, hpol.isPTBDKKT⟩

/-- Prefix full-rank uniqueness and polar-KKT stationarity for PTBD (`1 ≤ m`). -/
theorem altNPDo_prefix_eq_and_polarKKT_of_rank_eq (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P)
    (hφ : StrictMono φ) (hP_lim : Tendsto (fun r ↦ P (φ r)) atTop (𝓝 P_star))
    (hP_hat : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ (d : Fin m) (hd : d.1 + 1 < m),
      Tendsto (fun r ↦ P (φ (ψ r) + 1) d) atTop (𝓝 (P_hat d hd)))
    (hrank : ∀ d : Fin m, d.1 + 1 < m → (ptbdScaledGrad B b hk P_star d).rank = k d) :
    (∀ (d : Fin m) (hd : d.1 + 1 < m), P_hat d hd = P_star d) ∧
      IsPTBDPolarKKT B b hk P_star ∧ IsPTBDKKT B b hk P_star := by
  have heq := genAltNPDo_prefix_eq_of_rank_eq (hasModeNPDoAnsatz_ptbd hm B b hk) (by norm_num)
    (continuous_ptbdObj B b hk) (continuous_ptbdScaledGrad B b hk) hP.toGen hφ hP_lim hP_hat hrank
  exact ⟨heq, altNPDo_isPTBDPolarKKT_of_prefix_eq hm hP hφ hP_lim hP_hat heq⟩
end PTBDAccumTheorems

/-- Subsequence-free cluster-point polar-KKT stationarity under prefix full rank (`1 ≤ m`). -/
theorem altNPDo_isPTBDPolarKKT_of_mapClusterPt_of_prefix_rank_eq (hm : 1 ≤ m)
    (hP : IsAltNPDoSeq B b hk P) {P_star : FactorTuple 𝕜 n k}
    (hcluster : MapClusterPt P_star atTop P)
    (hrank : ∀ d : Fin m, d.1 + 1 < m → (ptbdScaledGrad B b hk P_star d).rank = k d) :
    IsPTBDPolarKKT B b hk P_star :=
  (isPTBDPolarKKT_iff B b hk P_star).mpr <|
    genAltNPDo_polar_of_mapClusterPt_of_prefix_rank_eq (hasModeNPDoAnsatz_ptbd hm B b hk)
      (by norm_num) (continuous_ptbdObj B b hk) (continuous_ptbdScaledGrad B b hk) hP.toGen
      hcluster hrank

open scoped Matrix.Norms.Frobenius in
/-- Full-sequence convergence and polar-KKT stationarity at an isolated full-rank cluster point. -/
theorem altNPDo_tendsto_of_isIsolatedClusterPt (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P)
    {P_star : FactorTuple 𝕜 n k} (hiso : Metric.IsIsolatedClusterPt P P_star)
    (hrank : ∀ ℓ : Fin m, (ptbdScaledGrad B b hk P_star ℓ).rank = k ℓ) :
    Tendsto P atTop (𝓝 P_star) ∧ IsPTBDPolarKKT B b hk P_star := by
  obtain ⟨hlim, hpol⟩ := genAltNPDo_tendsto_of_isIsolatedClusterPt
    (hasModeNPDoAnsatz_ptbd hm B b hk) (by norm_num) (continuous_ptbdObj B b hk)
    (continuous_ptbdScaledGrad B b hk) hP.toGen hiso hrank
  exact ⟨hlim, (isPTBDPolarKKT_iff B b hk P_star).mpr hpol⟩

/-- Summability of weighted squared subspace `sin Θ` steps for PTBD (`1 ≤ m`). -/
theorem altNPDo_summable_sq_sinThetaFrobenius (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P)
    (ℓ : Fin m) :
    Summable fun j ↦ (gsIntermGrad B b hk P j ℓ).minSingularValue *
      ((LinearMap.range (P (j + 1) ℓ).toEuclideanLin).sinThetaFrobenius
        (LinearMap.range (P j ℓ).toEuclideanLin)) ^ 2 := by
  simp_rw [gsIntermGrad_def]; exact genAltNPDo_summable_sq_sinThetaFrobenius
    (hasModeNPDoAnsatz_ptbd hm B b hk) (by norm_num) (continuous_ptbdObj B b hk) hP.toGen ℓ

open scoped Matrix.Norms.Frobenius in
/-- Summability of normalized squared KKT projection residuals for PTBD (`1 ≤ m`). -/
theorem altNPDo_summable_proj_residual (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P) (ℓ : Fin m) :
    Summable fun j ↦ (gsIntermGrad B b hk P j ℓ).minSingularValue *
      (‖gsIntermGrad B b hk P j ℓ - P j ℓ * ((P j ℓ)ᴴ * gsIntermGrad B b hk P j ℓ)‖ ^ 2 /
        ‖gsIntermGrad B b hk P j ℓ‖ ^ 2) := by
  simp_rw [gsIntermGrad_def]; exact genAltNPDo_summable_proj_residual
    (hasModeNPDoAnsatz_ptbd hm B b hk) (by norm_num) (continuous_ptbdObj B b hk) hP.toGen ℓ

/-! ### 4. Asymptotic KKT Residual Convergence (`\eqref{eq:NPDo-always}`) -/

open scoped Matrix.Norms.Frobenius in
/-- Explicit non-degeneracy guard for `gsIntermGrad` when `minSingularValue` is bounded below. -/
theorem altNPDo_eventually_gsIntermGrad_ne_zero (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P)
    {ℓ : Fin m}
    (hσ : ∃ c > 0, ∀ᶠ j in atTop, c ≤ (gsIntermGrad B b hk P j ℓ).minSingularValue) :
    1 ≤ k ℓ ∧ ∀ᶠ j in atTop,
      gsIntermGrad B b hk P j ℓ ≠ 0 ∧ ‖gsIntermGrad B b hk P j ℓ‖ ≠ 0 := by
  simp_rw [gsIntermGrad_def] at hσ ⊢
  obtain ⟨hk_pos, hne, _, _⟩ := genAltNPDo_tendsto_proj_residual_and_sinTheta
    (hasModeNPDoAnsatz_ptbd hm B b hk) (by norm_num) (continuous_ptbdObj B b hk) hP.toGen hσ
  exact ⟨hk_pos, hne⟩

open scoped Matrix.Norms.Frobenius in
/-- Asymptotic relative polar-residual and subspace-angle convergence for mode `ℓ` (`1 ≤ m`). -/
theorem altNPDo_tendsto_proj_residual_and_sinTheta (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P)
    {ℓ : Fin m}
    (hσ : ∃ c > 0, ∀ᶠ j in atTop, c ≤ (gsIntermGrad B b hk P j ℓ).minSingularValue) :
    Tendsto (fun j ↦
        ‖gsIntermGrad B b hk P j ℓ - P j ℓ * ((P j ℓ)ᴴ * gsIntermGrad B b hk P j ℓ)‖ /
          ‖gsIntermGrad B b hk P j ℓ‖) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ (LinearMap.range (P (j + 1) ℓ).toEuclideanLin).sinThetaFrobenius
        (LinearMap.range (P j ℓ).toEuclideanLin)) atTop (𝓝 0) := by
  simp_rw [gsIntermGrad_def] at hσ ⊢
  obtain ⟨_, _, hres, hsin⟩ := genAltNPDo_tendsto_proj_residual_and_sinTheta
    (hasModeNPDoAnsatz_ptbd hm B b hk) (by norm_num) (continuous_ptbdObj B b hk) hP.toGen hσ
  exact ⟨hres, hsin⟩

open scoped Matrix.Norms.Frobenius in
/-- First-mode specialization (`ℓ = ⟨0, hm⟩`) of asymptotic relative polar-residual convergence. -/
theorem altNPDo_tendsto_first_mode_proj_residual (hm : 1 ≤ m) (hP : IsAltNPDoSeq B b hk P)
    (hσ : ∃ c > 0, ∀ᶠ j in atTop, c ≤ (ptbdScaledGrad B b hk (P j) ⟨0, hm⟩).minSingularValue) :
    1 ≤ k ⟨0, hm⟩ ∧ (∀ᶠ j in atTop, ‖ptbdScaledGrad B b hk (P j) ⟨0, hm⟩‖ ≠ 0) ∧
      Tendsto (fun j ↦ ‖ptbdScaledGrad B b hk (P j) ⟨0, hm⟩ -
          P j ⟨0, hm⟩ * ((P j ⟨0, hm⟩)ᴴ * ptbdScaledGrad B b hk (P j) ⟨0, hm⟩)‖ /
        ‖ptbdScaledGrad B b hk (P j) ⟨0, hm⟩‖) atTop (𝓝 0) ∧
      Tendsto (fun j ↦ (LinearMap.range (P (j + 1) ⟨0, hm⟩).toEuclideanLin).sinThetaFrobenius
        (LinearMap.range (P j ⟨0, hm⟩).toEuclideanLin)) atTop (𝓝 0) := by
  let ℓ₀ : Fin m := ⟨0, hm⟩
  have hσ' : ∃ c > 0, ∀ᶠ j in atTop, c ≤ (gsIntermGrad B b hk P j ℓ₀).minSingularValue := by
    simpa [ℓ₀, gsIntermGrad_zero_fin hm] using hσ
  obtain ⟨hk₀, hne⟩ := altNPDo_eventually_gsIntermGrad_ne_zero hm hP hσ'
  obtain ⟨hres, hsin⟩ := altNPDo_tendsto_proj_residual_and_sinTheta hm hP hσ'
  simp only [ℓ₀, gsIntermGrad_zero_fin hm] at hne hres
  exact ⟨hk₀, hne.mono fun _ h ↦ h.2, hres, hsin⟩
end PTBDSeqTheorems

/-- Stationary `2 × 2 × 2` 3-mode PTBD counterexample over `[RCLike 𝕜]` refuting an extraneous
right factor `P_star ℓ` on the left-hand side of the polar identity: `H_hat = P_star ℓ * Λ` holds
with `Λ = I₂`, while `H_hat * P_star ℓ = I₂ ≠ S = P_star ℓ * Λ` on every mode `ℓ : Fin 3`. -/
theorem thm42b_extraneous_postfactor_counterexample :
    let b : Fin 3 → Fin 1 → ℕ := fun _ _ ↦ 2
    let hk : ∀ ℓ : Fin 3, ∑ s : Fin 1, b ℓ s = (fun _ : Fin 3 ↦ 2) ℓ := fun _ ↦ rfl
    let B : (Fin 3 → Fin 2) → 𝕜 := fun idx ↦ if idx 0 = idx 1 ∧ idx 1 = idx 2 then 1 else 0
    let S : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
    let P_star : FactorTuple 𝕜 (fun _ : Fin 3 ↦ 2) (fun _ : Fin 3 ↦ 2) := fun _ ↦ S
    let P : ℕ → FactorTuple 𝕜 (fun _ : Fin 3 ↦ 2) (fun _ : Fin 3 ↦ 2) := fun _ ↦ P_star
    let P_hat : (d : Fin 3) → d.1 + 1 < 3 → Matrix (Fin 2) (Fin 2) 𝕜 := fun d _ ↦ P_star d
    IsAltNPDoSeq B b hk P ∧ Tendsto P atTop (𝓝 P_star) ∧
      (∀ ℓ : Fin 3,
        let H_hat := ptbdScaledGrad B b hk (gsPrefixLimitTuple P_star P_hat ℓ) ℓ
        let Λ := (P_star ℓ)ᴴ * H_hat
        H_hat.IsUnitaryPolarFactor (P_star ℓ) ∧ Λ.PosSemidef ∧
          H_hat = P_star ℓ * Λ ∧ H_hat * P_star ℓ ≠ P_star ℓ * Λ) := by
  dsimp only; set b : Fin 3 → Fin 1 → ℕ := fun _ _ ↦ 2
  let hk : ∀ ℓ : Fin 3, ∑ s : Fin 1, b ℓ s = 2 := fun _ ↦ rfl
  let B : (Fin 3 → Fin 2) → 𝕜 := fun idx ↦ if idx 0 = idx 1 ∧ idx 1 = idx 2 then 1 else 0
  let S : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let P_star : FactorTuple 𝕜 (fun _ : Fin 3 ↦ 2) (fun _ : Fin 3 ↦ 2) := fun _ ↦ S
  let P : ℕ → FactorTuple 𝕜 (fun _ : Fin 3 ↦ 2) (fun _ : Fin 3 ↦ 2) := fun _ ↦ P_star
  have hS_conj : Sᴴ = S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S, conjTranspose_apply]
  have hS_sq : S * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hS_unit : S.IsUnitaryCols := isUnitaryCols_iff.mpr (by rw [hS_conj, hS_sq])
  have hS_pol : S.IsUnitaryPolarFactor S :=
    Matrix.isUnitaryPolarFactor_iff.mpr ⟨hS_unit, 1, Matrix.PosSemidef.one, (Matrix.mul_one S).symm⟩
  have hsel : ∀ ℓ : Fin 3, blockColSelector 𝕜 (b ℓ) (hk ℓ) 0 = 1 := fun ℓ ↦ by
    ext a r; simp [blockColSelector_apply, show blockEmbed (b ℓ) (hk ℓ) 0 r = r by
      ext; simp [blockEmbed_val, blockOffset_def], Matrix.one_apply]
  have hcol : ∀ (ℓ : Fin 3) (M : Matrix (Fin 2) (Fin 2) 𝕜),
      colBlock (b ℓ) (hk ℓ) M 0 = M := fun ℓ M ↦ by rw [colBlock_def, hsel ℓ, Matrix.mul_one]
  have hS_star : ∀ a c : Fin 2, star (S a c) = S a c := fun a c ↦ by
    fin_cases a <;> fin_cases c <;> simp [S]
  have hgram : ∀ ℓ : Fin 3, modeGram B b hk P_star ℓ 0 = 1 := fun ℓ ↦ by
    let j₀ : {j : Fin 3 // j ≠ ℓ} :=
      if h0 : ℓ = 0 then ⟨1, fun he ↦ absurd (he.trans h0) (by decide)⟩
      else ⟨0, fun h ↦ h0 h.symm⟩
    let Sfun : Fin 2 → Fin 2 → 𝕜 := fun a c ↦ if a ≠ c then 1 else 0
    have hcol_fun : ∀ (d : Fin 3) (a c : Fin 2),
        colBlock (b d) (hk d) (P_star d) 0 a c = Sfun a c := fun d a c ↦ by
      rw [colBlock_apply, show blockEmbed (b d) (hk d) 0 c = c by
        ext; simp [blockEmbed_val, blockOffset_def]]; rfl
    have hunfold : ∀ (i : Fin 2) (rest : {j : Fin 3 // j ≠ ℓ} → Fin 2),
        complModeUnfold B b hk P_star ℓ 0 i rest =
          if ∀ j : {j : Fin 3 // j ≠ ℓ}, rest j = rest j₀ then S i (rest j₀) else 0 :=
      fun i rest ↦ by
        change _ = if ∀ j : {j : Fin 3 // j ≠ ℓ}, rest j = rest j₀ then Sfun i (rest j₀) else 0
        rw [complModeUnfold_apply]; simp_rw [hcol_fun]
        let θ₀ : {j : Fin 3 // j ≠ ℓ} → Fin 2 := fun _ ↦ i
        rw [Finset.sum_eq_single θ₀]
        · dsimp only [B]
          rw [ite_eq_left_iff.mpr fun hne ↦ absurd (by fin_cases ℓ <;> simp [θ₀]) hne, mul_one]
          by_cases hall : ∀ j : {j : Fin 3 // j ≠ ℓ}, rest j = rest j₀
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim]
            have hcard : Fintype.card {j : Fin 3 // j ≠ ℓ} = 2 := by
              fin_cases ℓ <;> decide
            have hconst : (∏ _j : {j : Fin 3 // j ≠ ℓ}, Sfun i (rest j₀)) =
                (Sfun i (rest j₀)) ^ 2 := by
              rw [Finset.prod_const, Finset.card_univ, hcard]
            have hsq0 : (Sfun i (rest j₀)) ^ 2 = Sfun i (rest j₀) := by
              fin_cases i <;> generalize rest j₀ = r <;> fin_cases r <;> simp [Sfun]
            have hSfun_star : ∀ a c : Fin 2, star (Sfun a c) = Sfun a c := fun a c ↦ by
              fin_cases a <;> fin_cases c <;> simp [Sfun]
            calc (∏ j : {j : Fin 3 // j ≠ ℓ}, star (Sfun i (rest j)))
                = ∏ _j : {j : Fin 3 // j ≠ ℓ}, Sfun i (rest j₀) :=
                    Finset.prod_congr rfl fun j _ ↦ by rw [hall j, hSfun_star]
              _ = (Sfun i (rest j₀)) ^ 2 := hconst
              _ = Sfun i (rest j₀) := hsq0
          · rw [ite_eq_right_iff.mpr fun h ↦ (hall h).elim]
            have hex2 : ∃ j₁ j₂ : {j : Fin 3 // j ≠ ℓ}, rest j₁ ≠ rest j₂ := by
              by_contra hnot; push Not at hnot; exact hall fun j ↦ hnot j j₀
            obtain ⟨j₁, j₂, hj12⟩ := hex2
            have h10 : star (Sfun i (rest j₁)) = 0 ∨ star (Sfun i (rest j₂)) = 0 := by
              by_cases h1 : rest j₁ = i
              · left; simp [h1, Sfun]
              · right
                have hne1 : (rest j₁).1 ≠ i.1 := fun h ↦ h1 (Fin.ext h)
                have hne12 : (rest j₁).1 ≠ (rest j₂).1 := fun h ↦ hj12 (Fin.ext h)
                have hi2 := i.2; have h1lt := (rest j₁).2; have h2lt := (rest j₂).2
                have h2 : rest j₂ = i := Fin.ext (by omega)
                simp [h2, Sfun]
            rcases h10 with h1 | h2
            · exact Finset.prod_eq_zero (Finset.mem_univ j₁) h1
            · exact Finset.prod_eq_zero (Finset.mem_univ j₂) h2
        · intro θ _ hθ
          have hex : ∃ j : {j : Fin 3 // j ≠ ℓ}, θ j ≠ i := by
            by_contra hall; push Not at hall; exact hθ (funext hall)
          obtain ⟨j, hj⟩ := hex
          refine mul_eq_zero_of_right _ ?_
          dsimp only [B]; rw [ite_eq_right_iff]; intro ⟨h01, h12⟩
          exfalso; apply hj
          rcases j with ⟨jval, hjne⟩
          fin_cases ℓ <;> fin_cases jval <;> (try exact absurd (by decide) hjne) <;> simp_all
        · intro h; exact (h (Finset.mem_univ θ₀)).elim
    ext i₁ i₂; rw [modeGram_def, Matrix.mul_apply]; simp_rw [conjTranspose_apply, hunfold]
    let e : Fin 2 ↪ ({j : Fin 3 // j ≠ ℓ} → Fin 2) :=
      ⟨fun r _ ↦ r, fun _ _ h ↦ congrFun h j₀⟩
    have hsum_const : (∑ rest : {j : Fin 3 // j ≠ ℓ} → Fin 2,
        (if ∀ j : {j : Fin 3 // j ≠ ℓ}, rest j = rest j₀ then Sfun i₁ (rest j₀) else 0) *
          star (if ∀ j : {j : Fin 3 // j ≠ ℓ}, rest j = rest j₀ then Sfun i₂ (rest j₀) else 0)) =
        ∑ r : Fin 2, Sfun i₁ r * star (Sfun i₂ r) := by
      have hite : ∀ rest : {j : Fin 3 // j ≠ ℓ} → Fin 2,
          (if ∀ j, rest j = rest j₀ then Sfun i₁ (rest j₀) else 0) *
            star (if ∀ j, rest j = rest j₀ then Sfun i₂ (rest j₀) else 0) =
          if ∀ j, rest j = rest j₀ then Sfun i₁ (rest j₀) * star (Sfun i₂ (rest j₀)) else 0 :=
        fun rest ↦ by split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter (p := fun rest : {j : Fin 3 // j ≠ ℓ} → Fin 2 ↦
        ∀ j, rest j = rest j₀)]
      have hfilt : (Finset.univ.filter fun rest : {j : Fin 3 // j ≠ ℓ} → Fin 2 ↦
          ∀ j, rest j = rest j₀) = Finset.univ.map e := by
        ext rest; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        exact ⟨fun h ↦ ⟨rest j₀, funext fun j ↦ (h j).symm⟩,
          fun ⟨r, hr⟩ j ↦ by rw [← hr]; rfl⟩
      rw [hfilt, Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [e]; rfl
    have hsum : (∑ r : Fin 2, Sfun i₁ r * star (Sfun i₂ r)) = (S * S) i₁ i₂ := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun r _ ↦ congrArg (Sfun i₁ r * ·) ?_
      fin_cases i₂ <;> fin_cases r <;> simp [S, Sfun]
    exact hsum_const.trans (hsum.trans (congrFun (congrFun hS_sq i₁) i₂))
  have hgrad : ∀ ℓ : Fin 3, ptbdScaledGrad B b hk P_star ℓ = S := fun ℓ ↦ by
    rw [ptbdScaledGrad_def, Fin.sum_univ_one, hgram ℓ, hcol ℓ, hsel ℓ, Matrix.one_mul,
      conjTranspose_one, Matrix.mul_one]
  have hseq : IsAltNPDoSeq B b hk P :=
    (isAltNPDoSeq_iff B b hk P).mpr ⟨mem_stiefelTupleSet_iff.mpr fun _ ↦ hS_unit, fun j ℓ ↦ by
      rw [show gsIntermTuple (P j) (P (j + 1)) ℓ = P_star from
        funext fun _ ↦ by simp [P, gsIntermTuple_apply], hgrad ℓ]; exact hS_pol⟩
  refine ⟨hseq, tendsto_const_nhds, fun ℓ ↦ ?_⟩
  rw [gsPrefixLimitTuple_of_eq (fun _ _ ↦ rfl) ℓ, hgrad ℓ]
  have hΛ : (P_star ℓ)ᴴ * S = 1 := by dsimp [P_star]; rw [hS_conj, hS_sq]
  rw [hΛ]; refine ⟨hS_pol, Matrix.PosSemidef.one, (Matrix.mul_one S).symm, ?_⟩
  dsimp [P_star]; rw [hS_sq, Matrix.mul_one]; intro heq
  have h00 := congrFun (congrFun heq 0) 0; simp at h00
end PTBDGaussSeidelConvergence
end Papers.arxiv_2605_12932
