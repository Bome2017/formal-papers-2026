module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Wendland, Nicolas Freitag, Maik
   Kschischo, "Observable Neural ODEs for Identifiable Causal Forecasting in Continuous Time",
   arXiv:2604.26070 (v3), https://arxiv.org/abs/2604.26070. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_26070.StateSpaceObservability
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Triangular Observable Normal Form, Structural Observability, and ObsNODE Training

This module formalizes the continuous-time triangular observable normal form
(`\eqref{eq:triang_nf}`), proves that any state-space model in triangular observable normal form is
uniformly observable on the entire state space by successive block differentiation, establishes
global Lipschitz continuity under blockwise Lipschitz bounds, and formalizes the missing-data
imputation layer, masked normalized mean squared error loss, and recursive forecasting scheme of
Observable Neural ODEs (ObsNODEs). All results are proved unconditionally under standard Lean
axioms.

## Main declarations

- `TriangularBlockField`, `blockPrefix`, `triangularVectorField`, and `triangularOutput`: the
  block-triangular vector field and first-block output projection of `\eqref{eq:triang_nf}`.
- `triangularNormalForm_block_eq_of_output_eq`: strong-induction proof that output agreement on
  `[0, T]` (`0 < T`) forces equality of all latent state blocks `z₁ t k = z₂ t k` on `[0, T]`.
- `triangularNormalForm_uniformlyObservable`: uniform observability (`UniformlyObservable`) of
  every triangular observable normal form on `Set.univ`.
- `triangularVectorField_lipschitz` and
  `triangularNormalForm_trajectory_eqOn_of_output_eq`: global Lipschitz constant `1 + ∑ i, L i`
  and full-trajectory uniqueness from outputs.
- `imputeObservation`, `imputeObservation_eq_indicator_sum`, `maskedNormalizedMSE`,
  `maskedNormalizedMSE_nonneg`, `maskedNormalizedMSE_eq_zero_iff`, and
  `maskedNormalizedMSE_scale_invariant`: missing-data baseline imputation and scale-invariant
  masked normalized squared-error training objective.
- `recursiveForecast`, `recursiveForecast_eq_directFlow_of_consistent`, and
  `recursiveForecast_eq_trajectory_of_lipschitz`: multi-step recursive forecasting rollout and
  equivalence with direct long-horizon ODE integration under consistent state encoding.

## Source correspondence

- Equation `\eqref{eq:triang_nf}`, Section 4.2, and Section 5 (`arXiv:2604.26070v3`):
  `TriangularBlockField`, `blockPrefix`, `triangularVectorField`, `triangularOutput`,
  `triangularNormalForm_block_eq_of_output_eq`, `triangularNormalForm_uniformlyObservable`,
  `triangularVectorField_lipschitz`, `triangularNormalForm_trajectory_eqOn_of_output_eq`.
- Section 4.3 (`arXiv:2604.26070v3`): `maskedNormalizedMSE`, `maskedNormalizedMSE_nonneg`,
  `maskedNormalizedMSE_eq_zero_iff`, `maskedNormalizedMSE_scale_invariant`.
- Appendix A.2 (`arXiv:2604.26070v3`): `imputeObservation`, `imputeObservation_eq_indicator_sum`,
  `recursiveForecast`, `recursiveForecast_eq_directFlow_of_consistent`,
  `recursiveForecast_eq_trajectory_of_lipschitz`.
-/

public section

namespace Papers.arxiv_2604_26070

/-! ### Triangular observable normal form (`\eqref{eq:triang_nf}`) -/

/-- Block-triangular nonlinearity family `φ = (φ^{(0)}, ..., φ^{(m-1)})` for the continuous
observable normal form `\eqref{eq:triang_nf}`: block `i` depends strictly on the state prefix
`(z 0, ..., z i)` and the control input `a`. -/
abbrev TriangularBlockField (m : ℕ) (Ey Ea : Type*) : Type _ :=
  (i : Fin m) → (Fin (i.1 + 1) → Ey) → Ea → Ey

/-- Prefix `(z 0, ..., z i)` of the block-partitioned state vector `z : Fin m → Ey` up to block
index `i : Fin m`. -/
def blockPrefix {m : ℕ} {Ey : Type*} (z : Fin m → Ey) (i : Fin m) (j : Fin (i.1 + 1)) : Ey :=
  z ⟨j.1, by omega⟩

/-- Function-level definitional identity for `blockPrefix`. -/
theorem blockPrefix_def {m : ℕ} {Ey : Type*} (z : Fin m → Ey) (i : Fin m) :
    blockPrefix z i = fun j ↦ z ⟨j.1, by omega⟩ := by
  rfl

/-- Pointwise evaluation of `blockPrefix`. -/
@[simp]
theorem blockPrefix_apply {m : ℕ} {Ey : Type*} (z : Fin m → Ey) (i : Fin m) (j : Fin (i.1 + 1)) :
    blockPrefix z i j = z ⟨j.1, by omega⟩ := by
  rfl

/-- Continuous-time vector field in triangular observable normal form (`\eqref{eq:triang_nf}`):
block `i < m - 1` evolves via `ż^{(i)} = z^{(i+1)} + φ^{(i)}(z^{(0)}, ..., z^{(i)}, a)`, while
the final block `i = m - 1` evolves via `ż^{(m-1)} = φ^{(m-1)}(z^{(0)}, ..., z^{(m-1)}, a)`. -/
def triangularVectorField {m : ℕ} {Ey Ea : Type*} [Add Ey]
    (φ : TriangularBlockField m Ey Ea) (z : Fin m → Ey) (a : Ea) (i : Fin m) : Ey :=
  if h : i.1 + 1 < m then
    z ⟨i.1 + 1, h⟩ + φ i (blockPrefix z i) a
  else
    φ i (blockPrefix z i) a

/-- Function-level definitional identity for `triangularVectorField`. -/
theorem triangularVectorField_def {m : ℕ} {Ey Ea : Type*} [Add Ey]
    (φ : TriangularBlockField m Ey Ea) (z : Fin m → Ey) (a : Ea) :
    triangularVectorField φ z a = fun i ↦
      if h : i.1 + 1 < m then
        z ⟨i.1 + 1, h⟩ + φ i (blockPrefix z i) a
      else
        φ i (blockPrefix z i) a := by
  rfl

/-- Evaluation of `triangularVectorField` at an interior block index `i.1 + 1 < m`. -/
theorem triangularVectorField_apply_lt {m : ℕ} {Ey Ea : Type*} [Add Ey]
    (φ : TriangularBlockField m Ey Ea) (z : Fin m → Ey) (a : Ea) (i : Fin m) (h : i.1 + 1 < m) :
    triangularVectorField φ z a i = z ⟨i.1 + 1, h⟩ + φ i (blockPrefix z i) a := by
  simp [triangularVectorField, h]

/-- Evaluation of `triangularVectorField` at the terminal block index `¬ (i.1 + 1 < m)`. -/
theorem triangularVectorField_apply_last {m : ℕ} {Ey Ea : Type*} [Add Ey]
    (φ : TriangularBlockField m Ey Ea) (z : Fin m → Ey) (a : Ea) (i : Fin m)
    (h : ¬ i.1 + 1 < m) :
    triangularVectorField φ z a i = φ i (blockPrefix z i) a := by
  simp [triangularVectorField, h]

/-- Output projection `h(z) = z 0` of the triangular observable normal form
(`\eqref{eq:triang_nf}`), extracting the first state block `Y_t = Z_t^{(1)}`. -/
def triangularOutput {m : ℕ} {Ey : Type*} [NeZero m] (z : Fin m → Ey) : Ey :=
  z 0

/-- Function-level definitional identity for `triangularOutput`. -/
theorem triangularOutput_def {m : ℕ} {Ey : Type*} [NeZero m] :
    (triangularOutput : (Fin m → Ey) → Ey) = fun z ↦ z 0 := by
  rfl

/-- Pointwise evaluation of `triangularOutput`. -/
@[simp]
theorem triangularOutput_apply {m : ℕ} {Ey : Type*} [NeZero m] (z : Fin m → Ey) :
    triangularOutput z = z 0 := by
  rfl

/-! ### Observability by construction and Lipschitz continuity -/

/-- Successive block equality along `[0, T]` (`0 < T`) for any two controlled trajectories of
`triangularVectorField φ` sharing the same control `a` and observed output `z₁ t 0 = z₂ t 0`.
Proved by strong induction on the block index `k : Fin m` using interior differentiation on
`(0, T)` and continuous extension to `[0, T]`. -/
theorem triangularNormalForm_block_eq_of_output_eq
    {m : ℕ} [NeZero m] {Ey Ea : Type*} [NormedAddCommGroup Ey] [NormedSpace ℝ Ey]
    (φ : TriangularBlockField m Ey Ea) {T : ℝ} (hT : 0 < T)
    {a : ℝ → Ea} {z₁ z₂ : ℝ → (Fin m → Ey)}
    (hz₁ : IsControlledTrajectory (triangularVectorField φ) a z₁ 0 T)
    (hz₂ : IsControlledTrajectory (triangularVectorField φ) a z₂ 0 T)
    (hy : ∀ t ∈ Set.Icc 0 T, triangularOutput (z₁ t) = triangularOutput (z₂ t)) :
    ∀ (k : Fin m), ∀ t ∈ Set.Icc 0 T, z₁ t k = z₂ t k := by
  have hstrong : ∀ (n : ℕ) (hn : n < m), ∀ t ∈ Set.Icc 0 T, z₁ t ⟨n, hn⟩ = z₂ t ⟨n, hn⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      cases n with
      | zero =>
        intro t ht
        have h0 : (⟨0, hn⟩ : Fin m) = 0 := rfl
        rw [h0]
        simpa only [triangularOutput_apply] using hy t ht
      | succ k =>
        have hk : k < m := Nat.lt_of_succ_lt hn
        have hpref : ∀ t ∈ Set.Icc 0 T,
            blockPrefix (z₁ t) ⟨k, hk⟩ = blockPrefix (z₂ t) ⟨k, hk⟩ := by
          intro t ht
          ext j
          exact ih j.1 j.2 (by omega) t ht
        have hopen : Set.EqOn (fun t ↦ z₁ t ⟨k + 1, hn⟩) (fun t ↦ z₂ t ⟨k + 1, hn⟩)
            (Set.Ioo 0 T) := by
          intro t ht
          have ht_icc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self ht
          have ht_icc0 : t ∈ Set.Icc 0 (0 + T) := by simpa only [zero_add] using ht_icc
          have hmem_nhds : Set.Icc 0 (0 + T) ∈ nhds t := by
            rw [zero_add]
            exact Icc_mem_nhds ht.1 ht.2
          have hd₁ : HasDerivAt (fun s ↦ z₁ s ⟨k, hk⟩)
              (triangularVectorField φ (z₁ t) (a t) ⟨k, hk⟩) t :=
            (hasDerivAt_pi.1 ((hz₁.hasDerivWithinAt ht_icc0).hasDerivAt hmem_nhds)) ⟨k, hk⟩
          have hd₂ : HasDerivAt (fun s ↦ z₂ s ⟨k, hk⟩)
              (triangularVectorField φ (z₂ t) (a t) ⟨k, hk⟩) t :=
            (hasDerivAt_pi.1 ((hz₂.hasDerivWithinAt ht_icc0).hasDerivAt hmem_nhds)) ⟨k, hk⟩
          have hev : (fun s ↦ z₁ s ⟨k, hk⟩) =ᶠ[nhds t] (fun s ↦ z₂ s ⟨k, hk⟩) :=
            Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
              fun s (hs : s ∈ Set.Ioo 0 T) ↦
                ih k (Nat.lt_succ_self k) hk s (Set.Ioo_subset_Icc_self hs)
          have hveq : triangularVectorField φ (z₁ t) (a t) ⟨k, hk⟩ =
              triangularVectorField φ (z₂ t) (a t) ⟨k, hk⟩ :=
            (hd₁.congr_of_eventuallyEq hev.symm).unique hd₂
          rw [triangularVectorField_apply_lt φ (z₁ t) (a t) ⟨k, hk⟩ hn,
            triangularVectorField_apply_lt φ (z₂ t) (a t) ⟨k, hk⟩ hn,
            hpref t ht_icc] at hveq
          exact add_right_cancel hveq
        have hc₁ : ContinuousOn (fun t ↦ z₁ t (⟨k + 1, hn⟩ : Fin m)) (Set.Icc 0 T) :=
          (continuous_apply (⟨k + 1, hn⟩ : Fin m)).comp_continuousOn
            (by simpa only [zero_add] using hz₁.continuousOn)
        have hc₂ : ContinuousOn (fun t ↦ z₂ t (⟨k + 1, hn⟩ : Fin m)) (Set.Icc 0 T) :=
          (continuous_apply (⟨k + 1, hn⟩ : Fin m)).comp_continuousOn
            (by simpa only [zero_add] using hz₂.continuousOn)
        have hclos : Set.Icc 0 T ⊆ closure (Set.Ioo 0 T) := by
          rw [closure_Ioo hT.ne]
        have hsub : Set.Ioo 0 T ⊆ Set.Icc 0 T := Set.Ioo_subset_Icc_self
        exact hopen.of_subset_closure hc₁ hc₂ hsub hclos
  intro k t ht
  exact hstrong k.1 k.2 t ht

/-- Every state-space model in triangular observable normal form (`\eqref{eq:triang_nf}`) is
uniformly observable on the entire latent space `Set.univ` (Section 4.2 & Section 5). -/
theorem triangularNormalForm_uniformlyObservable
    {m : ℕ} [NeZero m] {Ey Ea : Type*} [NormedAddCommGroup Ey] [NormedSpace ℝ Ey]
    (φ : TriangularBlockField m Ey Ea) :
    UniformlyObservable (triangularVectorField φ) (triangularOutput (m := m) (Ey := Ey))
      Set.univ := by
  rw [uniformlyObservable_iff]
  refine ⟨isOpen_univ, fun T hT a z₁ z₂ hz₁ hz₂ _ _ hy ↦ ?_⟩
  ext k
  have hy' : ∀ t ∈ Set.Icc 0 T, triangularOutput (z₁ t) = triangularOutput (z₂ t) :=
    fun t ht ↦ by simpa only [outputTrajectory_apply] using hy t ht
  exact triangularNormalForm_block_eq_of_output_eq φ hT hz₁ hz₂ hy' k 0
    (Set.mem_Icc.mpr ⟨le_rfl, le_of_lt hT⟩)

/-- Prefix projection `blockPrefix · i` is `1`-Lipschitz from `Fin m → Ey` to
`Fin (i.1 + 1) → Ey`. -/
theorem blockPrefix_lipschitz {m : ℕ} {Ey : Type*} [SeminormedAddCommGroup Ey] (i : Fin m) :
    LipschitzWith 1 (fun z : Fin m → Ey ↦ blockPrefix z i) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  have hdist : 0 ≤ dist z₁ z₂ := dist_nonneg
  rw [NNReal.coe_one, one_mul, dist_eq_norm, pi_norm_le_iff_of_nonneg hdist]
  intro j
  rw [Pi.sub_apply, ← dist_eq_norm]
  exact dist_le_pi_dist z₁ z₂ (⟨j.1, by omega⟩ : Fin m)

/-- Global Lipschitz bound for `triangularVectorField φ · a`: if each block nonlinearity `φ i · a`
is `L i`-Lipschitz on `Fin (i.1 + 1) → Ey`, then `triangularVectorField φ · a` is globally
Lipschitz on `Fin m → Ey` with constant `1 + ∑ i : Fin m, L i`. -/
theorem triangularVectorField_lipschitz
    {m : ℕ} {Ey Ea : Type*} [NormedAddCommGroup Ey]
    (φ : TriangularBlockField m Ey Ea) (L : Fin m → NNReal)
    (hLip : ∀ (i : Fin m) (a : Ea), LipschitzWith (L i) (fun p ↦ φ i p a)) (a : Ea) :
    LipschitzWith (1 + ∑ i : Fin m, L i) (fun z ↦ triangularVectorField φ z a) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro z₁ z₂
  have hdist : 0 ≤ dist z₁ z₂ := dist_nonneg
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) hdist)]
  intro i
  rw [Pi.sub_apply, ← dist_eq_norm]
  have hφ : dist (φ i (blockPrefix z₁ i) a) (φ i (blockPrefix z₂ i) a) ≤
      (∑ k : Fin m, (L k : ℝ)) * dist z₁ z₂ := by
    calc
      dist (φ i (blockPrefix z₁ i) a) (φ i (blockPrefix z₂ i) a)
          ≤ (L i : ℝ) * dist (blockPrefix z₁ i) (blockPrefix z₂ i) :=
        (hLip i a).dist_le_mul _ _
      _ ≤ (L i : ℝ) * dist z₁ z₂ := by
        gcongr
        simpa using (blockPrefix_lipschitz i).dist_le_mul z₁ z₂
      _ ≤ (∑ k : Fin m, (L k : ℝ)) * dist z₁ z₂ := by
        gcongr
        exact Finset.single_le_sum (fun k _ ↦ (L k).coe_nonneg) (Finset.mem_univ i)
  by_cases h : i.1 + 1 < m
  · rw [triangularVectorField_apply_lt φ z₁ a i h, triangularVectorField_apply_lt φ z₂ a i h]
    calc
      dist (z₁ ⟨i.1 + 1, h⟩ + φ i (blockPrefix z₁ i) a)
          (z₂ ⟨i.1 + 1, h⟩ + φ i (blockPrefix z₂ i) a)
          ≤ dist (z₁ ⟨i.1 + 1, h⟩) (z₂ ⟨i.1 + 1, h⟩) +
              dist (φ i (blockPrefix z₁ i) a) (φ i (blockPrefix z₂ i) a) :=
        dist_add_add_le _ _ _ _
      _ ≤ dist z₁ z₂ + (∑ k : Fin m, (L k : ℝ)) * dist z₁ z₂ :=
        add_le_add (dist_le_pi_dist z₁ z₂ ⟨i.1 + 1, h⟩) hφ
      _ = ((1 + ∑ k : Fin m, L k : NNReal) : ℝ) * dist z₁ z₂ := by
        push_cast
        ring
  · rw [triangularVectorField_apply_last φ z₁ a i h, triangularVectorField_apply_last φ z₂ a i h]
    calc
      dist (φ i (blockPrefix z₁ i) a) (φ i (blockPrefix z₂ i) a)
          ≤ (∑ k : Fin m, (L k : ℝ)) * dist z₁ z₂ := hφ
      _ ≤ ((1 + ∑ k : Fin m, L k : NNReal) : ℝ) * dist z₁ z₂ := by
        push_cast
        nlinarith [dist_nonneg (x := z₁) (y := z₂)]

/-- Full trajectory agreement on `[0, T]` (`0 < T`) from observed output agreement for a
block-Lipschitz triangular observable normal form. -/
theorem triangularNormalForm_trajectory_eqOn_of_output_eq
    {m : ℕ} [NeZero m] {Ey Ea : Type*} [NormedAddCommGroup Ey] [NormedSpace ℝ Ey]
    (φ : TriangularBlockField m Ey Ea) (L : Fin m → NNReal)
    (hLip : ∀ (i : Fin m) (a : Ea), LipschitzWith (L i) (fun p ↦ φ i p a))
    {T : ℝ} (hT : 0 < T) {a : ℝ → Ea} {z₁ z₂ : ℝ → (Fin m → Ey)}
    (hz₁ : IsControlledTrajectory (triangularVectorField φ) a z₁ 0 T)
    (hz₂ : IsControlledTrajectory (triangularVectorField φ) a z₂ 0 T)
    (hy : ∀ t ∈ Set.Icc 0 T,
      outputTrajectory (triangularOutput (m := m) (Ey := Ey)) z₁ t =
        outputTrajectory (triangularOutput (m := m) (Ey := Ey)) z₂ t) :
    Set.EqOn z₁ z₂ (Set.Icc 0 T) :=
  (triangularNormalForm_uniformlyObservable φ).trajectory_eqOn_of_lipschitz hT
    (fun t _ ↦ (triangularVectorField_lipschitz φ L hLip (a t)).lipschitzOnWith)
    hz₁ hz₂ (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _) hy

/-! ### Missing-data imputation, masked normalized MSE loss, and recursive forecasting -/

/-- Missing-data imputation layer (Appendix A.2): replaces missing entries (`obsMask = false`)
with a learnable baseline value `baseline` while preserving observed entries (`obsMask = true`). -/
def imputeObservation (obsMask : Bool) (yVal baseline : ℝ) : ℝ :=
  if obsMask then yVal else baseline

/-- Function-level definitional identity for `imputeObservation`. -/
theorem imputeObservation_def :
    imputeObservation = fun (obsMask : Bool) (yVal baseline : ℝ) ↦
      if obsMask then yVal else baseline := by
  rfl

/-- Evaluation of `imputeObservation` when an observation is present (`obsMask = true`). -/
@[simp]
theorem imputeObservation_true (yVal baseline : ℝ) :
    imputeObservation true yVal baseline = yVal := by
  rfl

/-- Evaluation of `imputeObservation` when an observation is missing (`obsMask = false`). -/
@[simp]
theorem imputeObservation_false (yVal baseline : ℝ) :
    imputeObservation false yVal baseline = baseline := by
  rfl

/-- Equivalence of `imputeObservation` with the algebraic indicator formula
`y_{tij} * I_{tij} + b_j * (1 - I_{tij})` for `I_{tij} = if obsMask then 1 else 0`. -/
theorem imputeObservation_eq_indicator_sum (obsMask : Bool) (yVal baseline : ℝ) :
    imputeObservation obsMask yVal baseline =
      yVal * (if obsMask then (1 : ℝ) else 0) +
        baseline * (1 - if obsMask then (1 : ℝ) else 0) := by
  cases obsMask <;> simp

/-- Masked normalized mean squared error loss `\mathcal{L}_{(t_c, t_f]}` (Section 4.3) over
units `i : Fin n`, output dimensions `j : Fin dy`, and unit- and component-specific observation
time sets `obsTimes i j`, normalized by batch size `n`, component variance `sigmaSq j`, and
observation count `(obsTimes i j).card`. -/
noncomputable def maskedNormalizedMSE {n dy : ℕ} (obsTimes : Fin n → Fin dy → Finset ℝ)
    (sigmaSq : Fin dy → ℝ) (yPred yDat : ℝ → Fin n → Fin dy → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin dy,
    (1 / ((n : ℝ) * sigmaSq j * ((obsTimes i j).card : ℝ))) *
      ∑ t ∈ obsTimes i j, (yPred t i j - yDat t i j) ^ 2

/-- Function-level definitional identity for `maskedNormalizedMSE`. -/
theorem maskedNormalizedMSE_def {n dy : ℕ} (obsTimes : Fin n → Fin dy → Finset ℝ)
    (sigmaSq : Fin dy → ℝ) (yPred yDat : ℝ → Fin n → Fin dy → ℝ) :
    maskedNormalizedMSE obsTimes sigmaSq yPred yDat =
      ∑ i : Fin n, ∑ j : Fin dy,
        (1 / ((n : ℝ) * sigmaSq j * ((obsTimes i j).card : ℝ))) *
          ∑ t ∈ obsTimes i j, (yPred t i j - yDat t i j) ^ 2 := by
  rfl

/-- Non-negativity of `maskedNormalizedMSE` whenever component variances `sigmaSq j` are
non-negative. -/
theorem maskedNormalizedMSE_nonneg {n dy : ℕ} (obsTimes : Fin n → Fin dy → Finset ℝ)
    {sigmaSq : Fin dy → ℝ} (hSigma : ∀ j : Fin dy, 0 ≤ sigmaSq j)
    (yPred yDat : ℝ → Fin n → Fin dy → ℝ) :
    0 ≤ maskedNormalizedMSE obsTimes sigmaSq yPred yDat := by
  unfold maskedNormalizedMSE
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  refine mul_nonneg ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact one_div_nonneg.mpr
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hSigma j)) (Nat.cast_nonneg _))

/-- `maskedNormalizedMSE` vanishes if and only if predicted and observed values coincide at every
observed time point `t ∈ obsTimes i j`, provided `0 < n`, `0 < sigmaSq j`, and every observation
set `obsTimes i j` is nonempty. -/
theorem maskedNormalizedMSE_eq_zero_iff {n dy : ℕ} (hn : 0 < n)
    (obsTimes : Fin n → Fin dy → Finset ℝ) (hObs : ∀ i j, (obsTimes i j).Nonempty)
    {sigmaSq : Fin dy → ℝ} (hSigma : ∀ j : Fin dy, 0 < sigmaSq j)
    (yPred yDat : ℝ → Fin n → Fin dy → ℝ) :
    maskedNormalizedMSE obsTimes sigmaSq yPred yDat = 0 ↔
      ∀ (i : Fin n) (j : Fin dy) (t : ℝ), t ∈ obsTimes i j → yPred t i j = yDat t i j := by
  have hterm_nonneg : ∀ (i : Fin n) (j : Fin dy),
      0 ≤ (1 / ((n : ℝ) * sigmaSq j * ((obsTimes i j).card : ℝ))) *
        ∑ t ∈ obsTimes i j, (yPred t i j - yDat t i j) ^ 2 := fun i j ↦
    mul_nonneg
      (one_div_nonneg.mpr
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (hSigma j))) (Nat.cast_nonneg _)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hw_pos : ∀ (i : Fin n) (j : Fin dy),
      0 < 1 / ((n : ℝ) * sigmaSq j * ((obsTimes i j).card : ℝ)) := by
    intro i j
    refine one_div_pos.mpr (mul_pos (mul_pos (Nat.cast_pos.mpr hn) (hSigma j)) ?_)
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr (hObs i j))
  unfold maskedNormalizedMSE
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ hterm_nonneg i j]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h i j t ht
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hterm_nonneg i j').mp (h i) j
      (Finset.mem_univ j)
    have hsum : ∑ s ∈ obsTimes i j, (yPred s i j - yDat s i j) ^ 2 = 0 :=
      (mul_eq_zero.mp hj).resolve_left (ne_of_gt (hw_pos i j))
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum t ht
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hall i
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsum : ∑ t ∈ obsTimes i j, (yPred t i j - yDat t i j) ^ 2 = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by rw [hall i j t ht, sub_self, sq, zero_mul]
    rw [hsum, mul_zero]

/-- Scale invariance of `maskedNormalizedMSE` under non-zero outcome rescaling `y ↦ c * y` and
variance rescaling `sigmaSq ↦ c ^ 2 * sigmaSq`, reflecting unit-free Z-score normalization
(Section 4.3 & Appendix A.2). -/
theorem maskedNormalizedMSE_scale_invariant {n dy : ℕ}
    (obsTimes : Fin n → Fin dy → Finset ℝ) (sigmaSq : Fin dy → ℝ)
    (yPred yDat : ℝ → Fin n → Fin dy → ℝ) {c : ℝ} (hc : c ≠ 0) :
    maskedNormalizedMSE obsTimes (fun j ↦ c ^ 2 * sigmaSq j)
        (fun t i j ↦ c * yPred t i j) (fun t i j ↦ c * yDat t i j) =
      maskedNormalizedMSE obsTimes sigmaSq yPred yDat := by
  unfold maskedNormalizedMSE
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : ∑ t ∈ obsTimes i j, (c * yPred t i j - c * yDat t i j) ^ 2 =
      c ^ 2 * ∑ t ∈ obsTimes i j, (yPred t i j - yDat t i j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [hsum]
  by_cases hden : (n : ℝ) * sigmaSq j * ((obsTimes i j).card : ℝ) = 0
  · have hden' : (n : ℝ) * (c ^ 2 * sigmaSq j) * ((obsTimes i j).card : ℝ) = 0 := by
      calc
        (n : ℝ) * (c ^ 2 * sigmaSq j) * ((obsTimes i j).card : ℝ)
            = c ^ 2 * ((n : ℝ) * sigmaSq j * ((obsTimes i j).card : ℝ)) := by ring
        _ = 0 := by rw [hden, mul_zero]
    rw [hden, hden']
    simp
  · have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    field_simp [hc2, hden]

/-- `K`-step recursive forecasting rollout (Appendix A.2): starting from state `z₀` at time `t₀`
with step size `Δt`, each step integrates a short-term ODE rollout `stepFlow` over `[t_k, t_k + Δt]`
and applies the recognition encoder state update `encode` at `t_{k+1} = t₀ + (k + 1) * Δt`. -/
def recursiveForecast {Ez : Type*} (stepFlow : ℝ → ℝ → Ez → Ez) (encode : ℝ → Ez → Ez)
    (t₀ Δt : ℝ) (z₀ : Ez) : ℕ → Ez
  | 0 => z₀
  | k + 1 =>
    encode (t₀ + ((k : ℝ) + 1) * Δt)
      (stepFlow (t₀ + (k : ℝ) * Δt) Δt (recursiveForecast stepFlow encode t₀ Δt z₀ k))

/-- Zero-step evaluation of `recursiveForecast`. -/
@[simp]
theorem recursiveForecast_zero {Ez : Type*} (stepFlow : ℝ → ℝ → Ez → Ez)
    (encode : ℝ → Ez → Ez) (t₀ Δt : ℝ) (z₀ : Ez) :
    recursiveForecast stepFlow encode t₀ Δt z₀ 0 = z₀ := by
  rfl

/-- Inductive step evaluation of `recursiveForecast`. -/
@[simp]
theorem recursiveForecast_succ {Ez : Type*} (stepFlow : ℝ → ℝ → Ez → Ez)
    (encode : ℝ → Ez → Ez) (t₀ Δt : ℝ) (z₀ : Ez) (k : ℕ) :
    recursiveForecast stepFlow encode t₀ Δt z₀ (k + 1) =
      encode (t₀ + ((k : ℝ) + 1) * Δt)
        (stepFlow (t₀ + (k : ℝ) * Δt) Δt (recursiveForecast stepFlow encode t₀ Δt z₀ k)) := by
  rfl

/-- Exact agreement between `K`-step recursive forecasting and direct long-horizon rollout
`directFlow` when `stepFlow` advances along `directFlow` and `encode` recovers the true
intermediate states along `directFlow`. -/
theorem recursiveForecast_eq_directFlow_of_consistent {Ez : Type*}
    (stepFlow directFlow : ℝ → ℝ → Ez → Ez) (encode : ℝ → Ez → Ez)
    (t₀ Δt : ℝ) (z₀ : Ez)
    (hinit : directFlow t₀ 0 z₀ = z₀)
    (hsemi : ∀ k : ℕ,
      stepFlow (t₀ + (k : ℝ) * Δt) Δt (directFlow t₀ ((k : ℝ) * Δt) z₀) =
        directFlow t₀ (((k : ℝ) + 1) * Δt) z₀)
    (henc : ∀ k : ℕ,
      encode (t₀ + ((k : ℝ) + 1) * Δt) (directFlow t₀ (((k : ℝ) + 1) * Δt) z₀) =
        directFlow t₀ (((k : ℝ) + 1) * Δt) z₀) (K : ℕ) :
    recursiveForecast stepFlow encode t₀ Δt z₀ K = directFlow t₀ ((K : ℝ) * Δt) z₀ := by
  induction K with
  | zero =>
    simpa [recursiveForecast_zero] using hinit.symm
  | succ k ih =>
    rw [recursiveForecast_succ, ih, hsemi k, henc k]
    push_cast
    rfl

/-- Trajectory-level consistency of `K`-step recursive forecasting: if `z : ℝ → Ez` is a
controlled trajectory on `[t₀, t₀ + K * Δt]` (`0 ≤ Δt`) under Lipschitz dynamics, `stepFlow t Δt x`
integrates a controlled trajectory from `(t, x)` to `t + Δt`, and `encode` preserves the true
states `z (t₀ + (k + 1) * Δt)`, then the `K`-step recursive forecast equals
`z (t₀ + (K : ℝ) * Δt)`. -/
theorem recursiveForecast_eq_trajectory_of_lipschitz
    {Ez Ea : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {f : Ez → Ea → Ez} {a : ℝ → Ea} {z : ℝ → Ez} {U : Set Ez} {L : NNReal}
    {t₀ Δt : ℝ} (hΔt : 0 ≤ Δt) {K : ℕ}
    (hLip : ∀ t ∈ Set.Icc t₀ (t₀ + (K : ℝ) * Δt), LipschitzOnWith L (fun x ↦ f x (a t)) U)
    (hz : IsControlledTrajectory f a z t₀ ((K : ℝ) * Δt))
    (hU : Set.MapsTo z (Set.Icc t₀ (t₀ + (K : ℝ) * Δt)) U)
    (stepFlow : ℝ → ℝ → Ez → Ez) (encode : ℝ → Ez → Ez)
    (hstep : ∀ (t : ℝ) (x : Ez),
      (∃ zWitness : ℝ → Ez,
        IsControlledTrajectory f a zWitness t Δt ∧
        Set.MapsTo zWitness (Set.Icc t (t + Δt)) U ∧
        zWitness t = x) →
      ∃ zStep : ℝ → Ez,
        IsControlledTrajectory f a zStep t Δt ∧
        Set.MapsTo zStep (Set.Icc t (t + Δt)) U ∧
        zStep t = x ∧
        stepFlow t Δt x = zStep (t + Δt))
    (henc : ∀ k : ℕ, k < K →
      encode (t₀ + ((k : ℝ) + 1) * Δt) (z (t₀ + ((k : ℝ) + 1) * Δt)) =
        z (t₀ + ((k : ℝ) + 1) * Δt)) :
    recursiveForecast stepFlow encode t₀ Δt (z t₀) K = z (t₀ + (K : ℝ) * Δt) := by
  have hsub : ∀ k ≤ K,
      recursiveForecast stepFlow encode t₀ Δt (z t₀) k = z (t₀ + (k : ℝ) * Δt) := by
    intro k hk
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hk_lt : k < K := Nat.lt_of_succ_le hk
      have hk1_le : ((k : ℝ) + 1) * Δt ≤ (K : ℝ) * Δt := by
        have hcast : (k : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hk
        exact mul_le_mul_of_nonneg_right hcast hΔt
      have hmaps_int : Set.MapsTo (fun s : ℝ ↦ s)
          (Set.Icc (t₀ + (k : ℝ) * Δt) (t₀ + (k : ℝ) * Δt + Δt))
          (Set.Icc t₀ (t₀ + (K : ℝ) * Δt)) := by
        intro s hs
        refine ⟨?_, ?_⟩
        · have : 0 ≤ (k : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg k) hΔt
          linarith [hs.1]
        · linarith [hs.2]
      have hz_step : IsControlledTrajectory f a z (t₀ + (k : ℝ) * Δt) Δt := by
        rw [isControlledTrajectory_iff]
        refine ⟨hΔt, fun s hs ↦ ?_⟩
        exact (hz.hasDerivWithinAt (hmaps_int hs)).mono hmaps_int
      have hU_step : Set.MapsTo z (Set.Icc (t₀ + (k : ℝ) * Δt) (t₀ + (k : ℝ) * Δt + Δt)) U :=
        hU.comp hmaps_int
      obtain ⟨zStep, hzStep, hUStep, hinitStep, hflowStep⟩ :=
        hstep (t₀ + (k : ℝ) * Δt) (z (t₀ + (k : ℝ) * Δt)) ⟨z, hz_step, hU_step, rfl⟩
      have heq_step : Set.EqOn zStep z
          (Set.Icc (t₀ + (k : ℝ) * Δt) (t₀ + (k : ℝ) * Δt + Δt)) :=
        trajectory_eq_of_lipschitz (fun s hs ↦ hLip s (hmaps_int hs))
          hzStep hz_step hUStep hU_step hinitStep
      have hstep_k : stepFlow (t₀ + (k : ℝ) * Δt) Δt (z (t₀ + (k : ℝ) * Δt)) =
          z (t₀ + ((k : ℝ) + 1) * Δt) := by
        rw [hflowStep, heq_step ⟨by linarith, le_rfl⟩]
        ring_nf
      rw [recursiveForecast_succ, ih (Nat.le_of_succ_le hk), hstep_k, henc k hk_lt]
      push_cast
      rfl
  exact hsub K le_rfl

end Papers.arxiv_2604_26070
