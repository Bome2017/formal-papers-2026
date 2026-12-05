module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke Bhan, Peter Quawas, Miroslav Krstic,
   Yuanyuan Shi, "Sampling-Horizon Neural Operator Predictors for Nonlinear Control under
   Delayed Inputs", arXiv:2603.29119 (v1), https://arxiv.org/abs/2603.29119. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29119.Operators
public import PaperLib.NumericalAnalysis.DeepOperator.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal

import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# DeepONet Universal Approximation for Sampling-Horizon and Predictor Operators

Formalization of the neural-operator universal approximation results in Section 3 of
`arXiv:2603.29119v1` (*"Sampling-Horizon Neural
Operator Predictors for Nonlinear Control under Delayed Inputs"*, Luke Bhan, Peter Quawas,
Miroslav Krstic, Yuanyuan Shi, 2026):

- **Piecewise-linear hat partition of unity (`hatBasis`, `pwlInterp`)**: continuous hat basis
  functions on uniform temporal grids `gridNode a b N k` forming a non-negative partition of unity
  on `Set.Icc a b` with explicit modulus-of-continuity interpolation error bounds.
- **Multi-output single-hidden-layer network stacking (`singleHiddenLayerVec`,
  `stackSingleHiddenLayers`)**: exact realization-preserving parallel stacking of scalar
  `NeuralNetwork.ANN.singleHiddenLayer` subnetworks into a single vector-valued network.
- **Sensor-encoded `DeepOperator.DeepONet` (`StateHistoryDeepONet`)**: canonical `Real.sigmoid`-
  activated DeepONet architecture taking the current state `X ∈ ℝ^n` concatenated with `N`
  temporal sensor evaluations `U(τ_k) ∈ ℝ^m` in the branch network and scalar time `s ∈ ℝ` in the
  trunk network, producing `C^∞` (in particular `C^1`) trajectories `ℝ → ℝ^n`.
- **Compact-set universal approximation (`exists_stateHistoryDeepONet_approx_continuousOp`)**:
  constructive uniform approximation of any continuous operator
  `ℝ^n × C([a₀, b₀], ℝ^m) → C([a₁, b₁], ℝ^n)` on a compact set `K` via `StateHistoryDeepONet`,
  established directly from `NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact` and
  `NeuralNetwork.exists_singleHiddenLayer1D_sigmoid_approx_Icc`.
- **Lemma 3 (`\label{lemma:approximationNeuralOperator}`, Eq. (15))**:
  `exists_deepONet_approx_samplingHorizonOp` for the sampling-horizon operator $\mathcal{M}$.
- **Predictor UAT**:
  `exists_deepONet_approx_predictorOp` for the delay-compensating predictor operator $\mathcal{P}$.

## Source correspondence

- `main.tex`, Section 3,
  Lemma 3 (`\label{lemma:approximationNeuralOperator}`, Eq. (15)), and Eq.
  (`eq:uat-predictor`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators NNReal

namespace Papers.arxiv_2603_29119

local notation "State" n:max => EuclideanSpace ℝ (Fin n)
local notation "Input" m:max => EuclideanSpace ℝ (Fin m)

/-! ### 1. Uniform Grid Hat Partition of Unity and Piecewise-Linear Interpolation -/

section HatInterpolation

/-- Uniform grid spacing `(b - a) / N` on `[a, b]`. -/
@[expose] noncomputable def gridStep (a b : ℝ) (N : ℕ) : ℝ :=
  (b - a) / (N : ℝ)

theorem gridStep_pos {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 1 ≤ N) :
    0 < gridStep a b N :=
  div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr (by omega))

/-- `k`-th uniform grid node `a + k * ((b - a) / N)` on `[a, b]` for `k : Fin (N + 1)`. -/
@[expose] noncomputable def gridNode (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  a + (k : ℝ) * gridStep a b N

theorem gridNode_mem_Icc {a b : ℝ} {N : ℕ} (hab : a ≤ b) (hN : 1 ≤ N) (k : Fin (N + 1)) :
    gridNode a b N k ∈ Set.Icc a b := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hstep : 0 ≤ gridStep a b N := div_nonneg (sub_nonneg.mpr hab) hN_pos.le
  have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)
  have hNh : (N : ℝ) * gridStep a b N = b - a := mul_div_cancel₀ (b - a) hN_pos.ne'
  refine ⟨?_, ?_⟩
  · dsimp only [gridNode]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · dsimp only [gridNode]; nlinarith

/-- Piecewise-linear hat basis function `max 0 (1 - |t - gridNode a b N k| / gridStep a b N)`. -/
@[expose] noncomputable def hatBasis (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) (t : ℝ) : ℝ :=
  max 0 (1 - |t - gridNode a b N k| / gridStep a b N)

theorem hatBasis_nonneg (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) (t : ℝ) :
    0 ≤ hatBasis a b N k t :=
  le_max_left 0 _

theorem hatBasis_le_one {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 1 ≤ N)
    (k : Fin (N + 1)) (t : ℝ) : hatBasis a b N k t ≤ 1 := by
  have hh := gridStep_pos hab hN
  refine max_le zero_le_one ?_
  have hdiv : 0 ≤ |t - gridNode a b N k| / gridStep a b N := div_nonneg (abs_nonneg _) hh.le
  linarith

theorem continuous_hatBasis (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    Continuous (hatBasis a b N k) := by
  unfold hatBasis
  fun_prop

theorem hatBasis_eq_zero_of_step_le {a b t : ℝ} {N : ℕ} {k : Fin (N + 1)}
    (hh : 0 < gridStep a b N) (hdist : gridStep a b N ≤ |t - gridNode a b N k|) :
    hatBasis a b N k t = 0 := by
  dsimp only [hatBasis]
  have h1 : 1 ≤ |t - gridNode a b N k| / gridStep a b N := (one_le_div hh).mpr hdist
  exact max_eq_left (by linarith)

/-- Non-negative hat functions `hatBasis a b N k` form a partition of unity on `Set.Icc a b`. -/
theorem sum_hatBasis_eq_one {a b : ℝ} {N : ℕ} (hab : a < b) (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∑ k : Fin (N + 1), hatBasis a b N k t = 1 := by
  let h₀ := gridStep a b N
  have hh₀ : 0 < h₀ := gridStep_pos hab hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNh₀ : (N : ℝ) * h₀ = b - a := mul_div_cancel₀ (b - a) hN_pos.ne'
  rcases eq_or_lt_of_le ht.2 with htb_eq | htb
  · rw [Finset.sum_eq_single (Fin.last N)]
    · have hlast : gridNode a b N (Fin.last N) = b := by
        dsimp only [gridNode, Fin.last]; change a + (N : ℝ) * h₀ = b; linarith
      simp [hatBasis, htb_eq, hlast]
    · intro k _ hk
      have hk_lt : (k : ℕ) < N :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt) (fun h ↦ hk (Fin.ext h))
      have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hk_lt
      have hdiff : h₀ ≤ t - gridNode a b N k := by
        dsimp only [gridNode]; change h₀ ≤ t - (a + (k : ℝ) * h₀); nlinarith
      exact hatBasis_eq_zero_of_step_le hh₀ (hdiff.trans (le_abs_self _))
    · intro h; exact absurd (Finset.mem_univ _) h
  · let m : ℕ := ⌊(t - a) / h₀⌋₊
    have hm_lt : m < N := by
      rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr ht.1) hh₀.le), div_lt_iff₀ hh₀]
      linarith
    let km : Fin (N + 1) := ⟨m, by omega⟩
    let km1 : Fin (N + 1) := ⟨m + 1, by omega⟩
    have hkm_ne : km ≠ km1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [km, km1] at this; omega
    have h_lo : gridNode a b N km ≤ t := by
      dsimp only [gridNode, km]; change a + (m : ℝ) * h₀ ≤ t
      have hfl := (le_div_iff₀ hh₀).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ht.1) hh₀.le))
      linarith
    have h_hi : t ≤ gridNode a b N km1 := by
      dsimp only [gridNode, km1]; change t ≤ a + ((m + 1 : ℕ) : ℝ) * h₀
      have hfl := (div_lt_iff₀ hh₀).mp (Nat.lt_floor_add_one ((t - a) / h₀))
      push_cast; linarith
    rw [← Finset.sum_subset (Finset.subset_univ ({km, km1} : Finset (Fin (N + 1))))]
    · rw [Finset.sum_pair hkm_ne]
      have hstep_km : gridNode a b N km1 - gridNode a b N km = h₀ := by
        dsimp only [gridNode, km, km1]
        change (a + ((m + 1 : ℕ) : ℝ) * h₀) - (a + (m : ℝ) * h₀) = h₀
        push_cast; ring
      have hdiv1 : (t - gridNode a b N km) / h₀ ≤ 1 := (div_le_one hh₀).mpr (by linarith)
      have hdiv2 : (gridNode a b N km1 - t) / h₀ ≤ 1 := (div_le_one hh₀).mpr (by linarith)
      have h1 : hatBasis a b N km t = 1 - (t - gridNode a b N km) / h₀ := by
        dsimp only [hatBasis]; change max 0 (1 - |t - gridNode a b N km| / h₀) = _
        rw [abs_of_nonneg (sub_nonneg.mpr h_lo), max_eq_right (by linarith)]
      have h2 : hatBasis a b N km1 t = 1 - (gridNode a b N km1 - t) / h₀ := by
        dsimp only [hatBasis]; change max 0 (1 - |t - gridNode a b N km1| / h₀) = _
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h_hi), max_eq_right (by linarith)]
      rw [h1, h2]
      have hsum : (t - gridNode a b N km) / h₀ + (gridNode a b N km1 - t) / h₀ = 1 := by
        rw [← add_div, sub_add_sub_cancel', hstep_km, div_self hh₀.ne']
      linarith
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk_ne_m : (k : ℕ) ≠ m := fun h ↦ hk.1 (Fin.ext h)
      have hk_ne_m1 : (k : ℕ) ≠ m + 1 := fun h ↦ hk.2 (Fin.ext h)
      rcases lt_or_gt_of_ne hk_ne_m with hlt | hgt
      · have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        have hdiff : h₀ ≤ t - gridNode a b N k := by
          dsimp only [gridNode, km] at h_lo ⊢
          change h₀ ≤ t - (a + (k : ℝ) * h₀); nlinarith
        exact hatBasis_eq_zero_of_step_le hh₀ (hdiff.trans (le_abs_self _))
      · have hk2 : (m : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ (k : ℕ))
        have hdiff : h₀ ≤ gridNode a b N k - t := by
          dsimp only [gridNode, km1] at h_hi ⊢
          change h₀ ≤ (a + (k : ℝ) * h₀) - t
          have h_hi' : t ≤ a + ((m : ℝ) + 1) * h₀ := by simpa [gridNode, km1] using h_hi
          nlinarith
        exact hatBasis_eq_zero_of_step_le hh₀
          (hdiff.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _)))

/-- Piecewise-linear continuous interpolant on `Set.Icc a b` built from node values
`vals : Fin (N + 1) → E`. -/
@[expose] noncomputable def pwlInterpVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (N : ℕ) (vals : Fin (N + 1) → E) : C(Set.Icc a b, E) where
  toFun t := ∑ k : Fin (N + 1), hatBasis a b N k t.1 • vals k
  continuous_toFun := by
    have hterm : ∀ k : Fin (N + 1),
        Continuous (fun t : Set.Icc a b ↦ hatBasis a b N k t.1 • vals k) := fun k ↦
      ((continuous_hatBasis a b N k).comp continuous_subtype_val).smul continuous_const
    fun_prop

@[simp]
theorem pwlInterpVec_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (N : ℕ) (vals : Fin (N + 1) → E) (t : Set.Icc a b) :
    pwlInterpVec a b N vals t = ∑ k : Fin (N + 1), hatBasis a b N k t.1 • vals k := rfl

theorem continuous_pwlInterpVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (N : ℕ) : Continuous (pwlInterpVec (E := E) a b N) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hterm : ∀ k : Fin (N + 1), Continuous
      (fun p : (Fin (N + 1) → E) × Set.Icc a b ↦ hatBasis a b N k p.2.1 • p.1 k) := fun k ↦
    ((continuous_hatBasis a b N k).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply k).comp continuous_fst)
  change Continuous (fun p : (Fin (N + 1) → E) × Set.Icc a b ↦
    ∑ k : Fin (N + 1), hatBasis a b N k p.2.1 • p.1 k)
  fun_prop

/-- Piecewise-linear continuous interpolant of `U : C(Set.Icc a b, E)` on `N + 1` uniform
nodes. -/
@[expose] noncomputable def pwlInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (N : ℕ) (hN : 1 ≤ N) (hab : a ≤ b) (U : C(Set.Icc a b, E)) : C(Set.Icc a b, E) :=
  pwlInterpVec a b N fun k ↦ U ⟨gridNode a b N k, gridNode_mem_Icc hab hN k⟩

theorem continuous_pwlInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (N : ℕ) (hN : 1 ≤ N) (hab : a ≤ b) :
    Continuous (pwlInterp (E := E) a b N hN hab) :=
  (continuous_pwlInterpVec a b N).comp (continuous_pi fun _ ↦ continuous_eval_const _)

/-- Uniform interpolation error bound for `pwlInterp` in terms of the modulus of continuity of `U`
at resolution `gridStep a b N`. -/
theorem norm_pwlInterp_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b η : ℝ} {N : ℕ} (hab : a < b) (hN : 1 ≤ N) (hη : 0 ≤ η)
    (U : C(Set.Icc a b, E))
    (hmod : ∀ t₁ t₂ : Set.Icc a b, |t₁.1 - t₂.1| < gridStep a b N → ‖U t₁ - U t₂‖ ≤ η) :
    ‖pwlInterp a b N hN hab.le U - U‖ ≤ η := by
  rw [(pwlInterp a b N hN hab.le U - U).norm_le hη]
  intro t
  rw [ContinuousMap.sub_apply]
  have hsum1 : ∑ k : Fin (N + 1), hatBasis a b N k t.1 = 1 := sum_hatBasis_eq_one hab hN t.2
  have hUt : U t = ∑ k : Fin (N + 1), hatBasis a b N k t.1 • U t := by
    rw [← Finset.sum_smul, hsum1, one_smul]
  have hdiff : pwlInterp a b N hN hab.le U t - U t =
      ∑ k : Fin (N + 1),
        hatBasis a b N k t.1 • (U ⟨gridNode a b N k, gridNode_mem_Icc hab.le hN k⟩ - U t) := by
    conv_lhs => rw [hUt]
    dsimp only [pwlInterp, pwlInterpVec_apply]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_sub _ _ _).symm
  rw [hdiff]
  calc ‖∑ k : Fin (N + 1),
          hatBasis a b N k t.1 • (U ⟨gridNode a b N k, gridNode_mem_Icc hab.le hN k⟩ - U t)‖
    _ ≤ ∑ k : Fin (N + 1),
          ‖hatBasis a b N k t.1 • (U ⟨gridNode a b N k, gridNode_mem_Icc hab.le hN k⟩ - U t)‖ :=
        norm_sum_le _ _
    _ = ∑ k : Fin (N + 1),
          hatBasis a b N k t.1 * ‖U ⟨gridNode a b N k, gridNode_mem_Icc hab.le hN k⟩ - U t‖ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hatBasis_nonneg a b N k t.1)]
    _ ≤ ∑ k : Fin (N + 1), hatBasis a b N k t.1 * η := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rcases lt_or_ge |t.1 - gridNode a b N k| (gridStep a b N) with hlt | hge
        · refine mul_le_mul_of_nonneg_left ?_ (hatBasis_nonneg a b N k t.1)
          exact hmod ⟨gridNode a b N k, gridNode_mem_Icc hab.le hN k⟩ t
            (by rwa [abs_sub_comm])
        · rw [hatBasis_eq_zero_of_step_le (gridStep_pos hab hN) hge, zero_mul, zero_mul]
    _ = (∑ k : Fin (N + 1), hatBasis a b N k t.1) * η := (Finset.sum_mul _ _ _).symm
    _ = η := by rw [hsum1, one_mul]

end HatInterpolation

/-! ### 2. Multi-Output Single-Hidden-Layer Stacking and Sensor-Encoded DeepONet -/

section StackingAndDeepONet

/-- Single-hidden-layer feedforward network (`ℝ^d → ℝ^N → ℝ^M`) with hidden weight matrix
`W₁`, hidden bias `b₁`, readout weight matrix `W₂`, and readout bias `b₂`. -/
@[expose] def singleHiddenLayerVec {d N M : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin M) (Fin N) ℝ) (b₂ : Fin M → ℝ) : NeuralNetwork.ANN :=
  ⟨d, M, NeuralNetwork.ANNChain.cons ⟨W₁, b₁⟩
    (NeuralNetwork.ANNChain.single ⟨W₂, b₂⟩)⟩

@[simp]
lemma inDim_singleHiddenLayerVec {d N M : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin M) (Fin N) ℝ) (b₂ : Fin M → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).inDim = d := rfl

@[simp]
lemma outDim_singleHiddenLayerVec {d N M : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin M) (Fin N) ℝ) (b₂ : Fin M → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).outDim = M := rfl

@[simp]
theorem realize_singleHiddenLayerVec {d N M : ℕ} (W₁ : Matrix (Fin N) (Fin d) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin M) (Fin N) ℝ) (b₂ : Fin M → ℝ)
    (a : ℝ → ℝ) (x : Fin d → ℝ) (q : Fin M) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).realize a x q =
      ∑ r : Fin N, W₂ q r * a ((W₁.mulVec x) r + b₁ r) + b₂ q := rfl

/-- Stacked hidden-layer weight matrix for `M` scalar single-hidden-layer networks. -/
@[expose] def stackW₁ {d M : ℕ} (N : Fin M → ℕ)
    (W₁ : (q : Fin M) → Matrix (Fin (N q)) (Fin d) ℝ) :
    Matrix (Fin (M * Finset.univ.sup N)) (Fin d) ℝ :=
  Matrix.of fun r j ↦
    let q := (finProdFinEquiv.symm r).1
    let k := (finProdFinEquiv.symm r).2
    if hk : k.1 < N q then W₁ q ⟨k.1, hk⟩ j else 0

/-- Stacked hidden-layer bias vector for `M` scalar single-hidden-layer networks. -/
@[expose] def stackb₁ {M : ℕ} (N : Fin M → ℕ)
    (b₁ : (q : Fin M) → Fin (N q) → ℝ) :
    Fin (M * Finset.univ.sup N) → ℝ :=
  fun r ↦
    let q := (finProdFinEquiv.symm r).1
    let k := (finProdFinEquiv.symm r).2
    if hk : k.1 < N q then b₁ q ⟨k.1, hk⟩ else 0

/-- Block-diagonal readout weight matrix for `M` scalar single-hidden-layer networks. -/
@[expose] def stackW₂ {M : ℕ} (N : Fin M → ℕ)
    (w₂ : (q : Fin M) → Fin (N q) → ℝ) :
    Matrix (Fin M) (Fin (M * Finset.univ.sup N)) ℝ :=
  Matrix.of fun q' r ↦
    let q := (finProdFinEquiv.symm r).1
    let k := (finProdFinEquiv.symm r).2
    if q' = q then
      if hk : k.1 < N q then w₂ q ⟨k.1, hk⟩ else 0
    else 0

/-- Parallel stack of `M` scalar single-hidden-layer networks into a single `M`-output network
`ℝ^d → ℝ^M`. -/
@[expose] def stackSingleHiddenLayers {d M : ℕ} (N : Fin M → ℕ)
    (W₁ : (q : Fin M) → Matrix (Fin (N q)) (Fin d) ℝ)
    (b₁ : (q : Fin M) → Fin (N q) → ℝ)
    (w₂ : (q : Fin M) → Fin (N q) → ℝ)
    (b₂ : Fin M → ℝ) : NeuralNetwork.ANN :=
  singleHiddenLayerVec (stackW₁ N W₁) (stackb₁ N b₁) (stackW₂ N w₂) b₂

@[simp]
lemma inDim_stackSingleHiddenLayers {d M : ℕ} (N : Fin M → ℕ)
    (W₁ : (q : Fin M) → Matrix (Fin (N q)) (Fin d) ℝ)
    (b₁ : (q : Fin M) → Fin (N q) → ℝ)
    (w₂ : (q : Fin M) → Fin (N q) → ℝ) (b₂ : Fin M → ℝ) :
    (stackSingleHiddenLayers N W₁ b₁ w₂ b₂).inDim = d := rfl

@[simp]
lemma outDim_stackSingleHiddenLayers {d M : ℕ} (N : Fin M → ℕ)
    (W₁ : (q : Fin M) → Matrix (Fin (N q)) (Fin d) ℝ)
    (b₁ : (q : Fin M) → Fin (N q) → ℝ)
    (w₂ : (q : Fin M) → Fin (N q) → ℝ) (b₂ : Fin M → ℝ) :
    (stackSingleHiddenLayers N W₁ b₁ w₂ b₂).outDim = M := rfl

/-- Coordinate `q'` of `stackSingleHiddenLayers` equals the realization of the `q'`-th scalar
single-hidden-layer subnetwork. -/
theorem realize_stackSingleHiddenLayers {d M : ℕ} (N : Fin M → ℕ)
    (W₁ : (q : Fin M) → Matrix (Fin (N q)) (Fin d) ℝ)
    (b₁ : (q : Fin M) → Fin (N q) → ℝ)
    (w₂ : (q : Fin M) → Fin (N q) → ℝ) (b₂ : Fin M → ℝ)
    (a : ℝ → ℝ) (x : Fin d → ℝ) (q' : Fin M) :
    (stackSingleHiddenLayers N W₁ b₁ w₂ b₂).realize a x q' =
      (NeuralNetwork.ANN.singleHiddenLayer (W₁ q') (b₁ q') (w₂ q') (b₂ q')).realize a x 0 := by
  dsimp only [stackSingleHiddenLayers]
  rw [realize_singleHiddenLayerVec, NeuralNetwork.ANN.realize_singleHiddenLayer]
  refine congrArg (· + b₂ q') ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single q']
  · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin (Finset.univ.sup N) ↦ k.1 < N q')]
    have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (Finset.univ.sup N) ↦ ¬ k.1 < N q'),
        stackW₂ N w₂ q' (finProdFinEquiv (q', k)) *
          a (((stackW₁ N W₁).mulVec x) (finProdFinEquiv (q', k)) +
            stackb₁ N b₁ (finProdFinEquiv (q', k))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hnk : ¬ k.1 < N q' := (Finset.mem_filter.mp hk).2
      have hw : stackW₂ N w₂ q' (finProdFinEquiv (q', k)) = 0 := by
        dsimp only [stackW₂]
        rw [Matrix.of_apply, Equiv.symm_apply_apply]
        simp [hnk]
      rw [hw, zero_mul]
    rw [hzero, add_zero]
    refine Finset.sum_bij'
      (fun k hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (N q')))
      (fun m _ ↦ ⟨m.1, lt_of_lt_of_le m.2 (Finset.le_sup (Finset.mem_univ q'))⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun m _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun k hk ↦ ?_
    have hk_lt : k.1 < N q' := (Finset.mem_filter.mp hk).2
    have hw2 : stackW₂ N w₂ q' (finProdFinEquiv (q', k)) = w₂ q' ⟨k.1, hk_lt⟩ := by
      dsimp only [stackW₂]
      rw [Matrix.of_apply, Equiv.symm_apply_apply]
      simp [hk_lt]
    have hb1 : stackb₁ N b₁ (finProdFinEquiv (q', k)) = b₁ q' ⟨k.1, hk_lt⟩ := by
      dsimp only [stackb₁]
      rw [Equiv.symm_apply_apply]
      simp [hk_lt]
    have hw1 : ((stackW₁ N W₁).mulVec x) (finProdFinEquiv (q', k)) =
        (W₁ q').mulVec x ⟨k.1, hk_lt⟩ := by
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [stackW₁]
      rw [Matrix.of_apply, Equiv.symm_apply_apply]
      simp [hk_lt]
    rw [hw2, hb1, hw1]
  · intro q _ hq
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hw : stackW₂ N w₂ q' (finProdFinEquiv (q, k)) = 0 := by
      dsimp only [stackW₂]
      rw [Matrix.of_apply, Equiv.symm_apply_apply]
      simp [hq.symm]
    rw [hw, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Sensor-encoded, `Real.sigmoid`-activated `DeepOperator.DeepONet` mapping a state-history pair
`(X, U) ∈ ℝ^n × C([a₀, b₀], ℝ^m)` to a smooth trajectory `ℝ → ℝ^n`. -/
@[ext]
structure StateHistoryDeepONet (n m : ℕ) (a₀ b₀ : ℝ) where
  /-- Number of temporal sensor points in `Set.Icc a₀ b₀`. -/
  numSensors : ℕ
  /-- Latent basis dimension per output coordinate. -/
  latentPerCoord : ℕ
  /-- Sensor locations in `Set.Icc a₀ b₀`. -/
  sensors : Fin numSensors → Set.Icc a₀ b₀
  /-- Underlying `DeepOperator.DeepONet` with branch input dimension `n + numSensors * m`,
  trunk input dimension `1`, and output dimension `n`. -/
  net : DeepOperator.DeepONet (n + numSensors * m) 1 n latentPerCoord

namespace StateHistoryDeepONet

variable {n m : ℕ} {a₀ b₀ : ℝ}

/-- Encode `(X, U) ∈ ℝ^n × C([a₀, b₀], ℝ^m)` into the branch input vector
`Fin (n + D.numSensors * m) → ℝ`. -/
@[expose] def encode (D : StateHistoryDeepONet n m a₀ b₀)
    (X : State n) (U : C(Set.Icc a₀ b₀, Input m)) :
    Fin (n + D.numSensors * m) → ℝ :=
  Fin.addCases (fun i ↦ X.ofLp i)
    (fun q ↦ U (D.sensors (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2)

/-- Continuity of `D.encode` on `ℝ^n × C([a₀, b₀], ℝ^m)`. -/
theorem continuous_encode (D : StateHistoryDeepONet n m a₀ b₀) :
    Continuous (fun p : State n × C(Set.Icc a₀ b₀, Input m) ↦ D.encode p.1 p.2) := by
  have hofX : Continuous (WithLp.ofLp : State n → (Fin n → ℝ)) := PiLp.continuous_ofLp 2 _
  have hofU : Continuous (WithLp.ofLp : Input m → (Fin m → ℝ)) := PiLp.continuous_ofLp 2 _
  refine continuous_pi fun r ↦ ?_
  refine Fin.addCases ?_ ?_ r
  · intro i
    dsimp only [StateHistoryDeepONet.encode]
    simp only [Fin.addCases_left]
    exact ((continuous_apply (A := fun _ : Fin n ↦ ℝ) i).comp hofX).comp continuous_fst
  · intro q
    dsimp only [StateHistoryDeepONet.encode]
    simp only [Fin.addCases_right]
    exact ((continuous_apply (A := fun _ : Fin m ↦ ℝ) (finProdFinEquiv.symm q).2).comp hofU).comp
      ((continuous_eval_const (D.sensors (finProdFinEquiv.symm q).1)).comp continuous_snd)

/-- Evaluate the `StateHistoryDeepONet` at `(X, U)` and time query `s : ℝ`. -/
@[expose] noncomputable def eval (D : StateHistoryDeepONet n m a₀ b₀)
    (X : State n) (U : C(Set.Icc a₀ b₀, Input m)) (s : ℝ) : State n :=
  D.net.eval Real.sigmoid (D.encode X U) (WithLp.toLp 2 (fun _ : Fin 1 ↦ s))

/-- Smoothness (`ContDiff ℝ k` for every `k : WithTop ℕ∞`, in particular `C^1`) of the output
trajectory `s ↦ D.eval X U s`. -/
theorem contDiff_eval (D : StateHistoryDeepONet n m a₀ b₀)
    (X : State n) (U : C(Set.Icc a₀ b₀, Input m)) (k : WithTop ℕ∞) :
    ContDiff ℝ k (D.eval X U) := by
  have hquery : ContDiff ℝ k (fun s : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ s) :
      EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun _ ↦ contDiff_id)
  exact (D.net.contDiff_eval NeuralNetwork.contDiff_sigmoid' (D.encode X U)).comp hquery

/-- Joint continuity of `((X, U), s) ↦ D.eval X U s`. -/
theorem continuous_eval_uncurry (D : StateHistoryDeepONet n m a₀ b₀) :
    Continuous (fun p : (State n × C(Set.Icc a₀ b₀, Input m)) × ℝ ↦
      D.eval p.1.1 p.1.2 p.2) := by
  have hquery : Continuous (fun s : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ s) :
      EuclideanSpace ℝ (Fin 1))) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)
  exact (D.net.continuous_eval_uncurry (NeuralNetwork.contDiff_sigmoid' (k := 0)).continuous).comp
    ((D.continuous_encode.comp continuous_fst).prodMk (hquery.comp continuous_snd))

/-- Realization of `D` as a continuous map into `C(Set.Icc a₁ b₁, State n)`. -/
@[expose] noncomputable def evalContinuousMap (D : StateHistoryDeepONet n m a₀ b₀)
    (a₁ b₁ : ℝ) (p : State n × C(Set.Icc a₀ b₀, Input m)) : C(Set.Icc a₁ b₁, State n) where
  toFun s := D.eval p.1 p.2 s.1
  continuous_toFun := (D.contDiff_eval p.1 p.2 0).continuous.comp continuous_subtype_val

/-- Continuity of `D.evalContinuousMap a₁ b₁` on `ℝ^n × C([a₀, b₀], ℝ^m)`. -/
theorem continuous_evalContinuousMap (D : StateHistoryDeepONet n m a₀ b₀) (a₁ b₁ : ℝ) :
    Continuous (D.evalContinuousMap a₁ b₁) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact D.continuous_eval_uncurry.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

end StateHistoryDeepONet

end StackingAndDeepONet

/-! ### 3. Compact-Set Universal Approximation Theorem for Continuous Operators -/

section UniversalApproximation

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) : ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma norm_euclid_le_sum_abs {n : ℕ} (v : State n) :
    ‖v‖ ≤ ∑ i : Fin n, |v i| := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, ?_⟩
  have h1 : ∀ i : Fin n, ‖v i‖ ^ 2 ≤ |v i| ^ 2 := fun i ↦ by rw [Real.norm_eq_abs]
  calc ∑ i : Fin n, ‖v i‖ ^ 2
    _ ≤ ∑ i : Fin n, |v i| ^ 2 := Finset.sum_le_sum fun i _ ↦ h1 i
    _ ≤ (∑ i : Fin n, |v i|) ^ 2 := sum_sq_le_sq_sum_of_nonneg _ fun _ _ ↦ abs_nonneg _

private lemma abs_apply_le_norm_euclid {n : ℕ} (v : State n) (i : Fin n) :
    |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v i

private lemma exists_nat_step_of_isCompact_continuousMap {a b : ℝ} {E : Type*}
    [NormedAddCommGroup E] {S : Set C(Set.Icc a b, E)} (hS : IsCompact S)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ U ∈ S, ∀ t₁ t₂ : Set.Icc a b,
      |t₁.1 - t₂.1| < gridStep a b N → ‖U t₁ - U t₂‖ ≤ η := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨1, le_rfl, fun _ hU ↦ False.elim hU⟩
  · have huc : ∀ U : C(Set.Icc a b, E), ∃ δ > 0, ∀ t₁ t₂ : Set.Icc a b,
        dist t₁ t₂ < δ → dist (U t₁) (U t₂) < η / 3 := fun U ↦
      Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous U.continuous) (η / 3) (by positivity)
    let δ : C(Set.Icc a b, E) → ℝ := fun U ↦ (huc U).choose
    have hδ_pos : ∀ U, 0 < δ U := fun U ↦ (huc U).choose_spec.1
    have hδ_spec : ∀ U (t₁ t₂ : Set.Icc a b), dist t₁ t₂ < δ U → dist (U t₁) (U t₂) < η / 3 :=
      fun U ↦ (huc U).choose_spec.2
    obtain ⟨t, ht_cov⟩ := hS.elim_finite_subcover
      (fun U : C(Set.Icc a b, E) ↦ Metric.ball U (η / 3))
      (fun _ ↦ Metric.isOpen_ball)
      (fun U _ ↦ Set.mem_iUnion.mpr ⟨U, Metric.mem_ball_self (by positivity)⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨U₀, hU₀⟩ := hS_ne
      obtain ⟨U₁, hU₁, _⟩ := Set.mem_iUnion₂.mp (ht_cov hU₀)
      exact ⟨U₁, hU₁⟩
    let δ₀ : ℝ := (t.image δ).min' (ht_ne.image δ)
    have hδ₀ : 0 < δ₀ := by
      rw [Finset.lt_min'_iff]
      intro r hr
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hr
      exact hδ_pos U
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ₀)
    let N : ℕ := max N₀ 1
    have hN : 1 ≤ N := le_max_right N₀ 1
    have hstep_lt : gridStep a b N < δ₀ := by
      have hN₀_le : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_left N₀ 1)
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have h1 : (b - a) / δ₀ < (N : ℝ) := hN₀.trans_le hN₀_le
      exact (div_lt_iff₀ hN_pos).mpr ((div_lt_iff₀ hδ₀).mp h1 |>.trans_eq (mul_comm (N : ℝ) δ₀))
    refine ⟨N, hN, fun U hU t₁ t₂ hdist ↦ ?_⟩
    obtain ⟨U₀, hU₀_mem, hU_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hU)
    have hδ₀_le : δ₀ ≤ δ U₀ := Finset.min'_le _ _ (Finset.mem_image_of_mem δ hU₀_mem)
    have ht_dist : dist t₁ t₂ < δ U₀ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact hdist.trans (hstep_lt.trans_le hδ₀_le)
    have hmid : ‖U₀ t₁ - U₀ t₂‖ < η / 3 := by
      simpa only [dist_eq_norm] using hδ_spec U₀ t₁ t₂ ht_dist
    have hU_norm : ‖U - U₀‖ < η / 3 := by
      simpa only [dist_eq_norm] using Metric.mem_ball.mp hU_ball
    have h1 : ‖U t₁ - U₀ t₁‖ < η / 3 :=
      ((U - U₀).norm_coe_le_norm t₁).trans_lt hU_norm
    have h2 : ‖U₀ t₂ - U t₂‖ < η / 3 := by
      rw [norm_sub_rev]; exact ((U - U₀).norm_coe_le_norm t₂).trans_lt hU_norm
    calc ‖U t₁ - U t₂‖
      _ = ‖(U t₁ - U₀ t₁) + (U₀ t₁ - U₀ t₂) + (U₀ t₂ - U t₂)‖ := by abel_nf
      _ ≤ ‖(U t₁ - U₀ t₁) + (U₀ t₁ - U₀ t₂)‖ + ‖U₀ t₂ - U t₂‖ := norm_add_le _ _
      _ ≤ ‖U t₁ - U₀ t₁‖ + ‖U₀ t₁ - U₀ t₂‖ + ‖U₀ t₂ - U t₂‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ η / 3 + η / 3 + η / 3 := by linarith
      _ = η := by ring

private lemma exists_delta_of_continuous_on_isCompact {α β : Type*}
    [PseudoMetricSpace α] [PseudoMetricSpace β] {𝒢 : α → β} (h𝒢 : Continuous 𝒢)
    {K : Set α} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p ∈ K, ∀ q : α, dist q p < δ → dist (𝒢 q) (𝒢 p) < ε := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1, zero_lt_one, fun _ hp ↦ False.elim hp⟩
  · have hcont : ∀ p : α, ∃ r > 0, ∀ q : α, dist q p < r → dist (𝒢 q) (𝒢 p) < ε / 2 := fun p ↦
      Metric.continuousAt_iff.mp h𝒢.continuousAt (ε / 2) (half_pos hε)
    let r : α → ℝ := fun p ↦ (hcont p).choose
    have hr_pos : ∀ p, 0 < r p := fun p ↦ (hcont p).choose_spec.1
    have hr_spec : ∀ p q : α, dist q p < r p → dist (𝒢 q) (𝒢 p) < ε / 2 :=
      fun p ↦ (hcont p).choose_spec.2
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover
      (fun p : α ↦ Metric.ball p (r p / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun p _ ↦ Set.mem_iUnion.mpr ⟨p, Metric.mem_ball_self (half_pos (hr_pos p))⟩)
    have ht_ne : t.Nonempty := by
      obtain ⟨p₀, hp₀⟩ := hK_ne
      obtain ⟨p₁, hp₁, _⟩ := Set.mem_iUnion₂.mp (ht_cov hp₀)
      exact ⟨p₁, hp₁⟩
    let δ : ℝ := (t.image (fun p ↦ r p / 2)).min' (ht_ne.image _)
    have hδ : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro v hv
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
      exact half_pos (hr_pos p)
    refine ⟨δ, hδ, fun p hp q hqp ↦ ?_⟩
    obtain ⟨p₀, hp₀_mem, hp_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hp)
    have hδ_le : δ ≤ r p₀ / 2 :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem (fun x ↦ r x / 2) hp₀_mem)
    have hp_dist : dist p p₀ < r p₀ / 2 := Metric.mem_ball.mp hp_ball
    have hq_dist : dist q p₀ < r p₀ := by
      calc dist q p₀
        _ ≤ dist q p + dist p p₀ := dist_triangle q p p₀
        _ < δ + r p₀ / 2 := add_lt_add hqp hp_dist
        _ ≤ r p₀ / 2 + r p₀ / 2 := add_le_add hδ_le le_rfl
        _ = r p₀ := add_halves _
    calc dist (𝒢 q) (𝒢 p)
      _ ≤ dist (𝒢 q) (𝒢 p₀) + dist (𝒢 p₀) (𝒢 p) := dist_triangle _ _ _
      _ = dist (𝒢 q) (𝒢 p₀) + dist (𝒢 p) (𝒢 p₀) := by rw [dist_comm (𝒢 p₀) (𝒢 p)]
      _ < ε / 2 + ε / 2 := add_lt_add (hr_spec p₀ q hq_dist)
          (hr_spec p₀ p (hp_dist.trans (half_lt_self (hr_pos p₀))))
      _ = ε := add_halves ε

/-- **Compact-Set DeepONet Universal Approximation Theorem**: every continuous operator
`𝒢 : ℝ^n × C([a₀, b₀], ℝ^m) → C([a₁, b₁], ℝ^n)` (`a₀ < b₀`, `a₁ < b₁`) can be uniformly
approximated within any `ε > 0` on any compact set `K ⊆ ℝ^n × C([a₀, b₀], ℝ^m)` by a
`Real.sigmoid`-activated sensor-encoded `DeepOperator.DeepONet` `D : StateHistoryDeepONet n m a₀ b₀`
whose realizations `D.eval X U` are `C^∞` (`ContDiff ℝ ⊤`). -/
theorem exists_stateHistoryDeepONet_approx_continuousOp {n m : ℕ} {a₀ b₀ a₁ b₁ ε : ℝ}
    (ha₀ : a₀ < b₀) (ha₁ : a₁ < b₁) (hε : 0 < ε)
    {𝒢 : State n × C(Set.Icc a₀ b₀, Input m) → C(Set.Icc a₁ b₁, State n)}
    (h𝒢 : Continuous 𝒢)
    {K : Set (State n × C(Set.Icc a₀ b₀, Input m))} (hK : IsCompact K) :
    ∃ D : StateHistoryDeepONet n m a₀ b₀,
      (∀ (X : State n) (U : C(Set.Icc a₀ b₀, Input m)), ContDiff ℝ ⊤ (D.eval X U)) ∧
      ∀ p ∈ K, ∀ (s : ℝ) (hs : s ∈ Set.Icc a₁ b₁), ‖𝒢 p ⟨s, hs⟩ - D.eval p.1 p.2 s‖ < ε := by
  classical
  obtain ⟨δ₀, hδ₀, h𝒢_uc⟩ := exists_delta_of_continuous_on_isCompact h𝒢 hK (half_pos hε)
  have hKU : IsCompact (Prod.snd '' K) := hK.image continuous_snd
  obtain ⟨N_in, hN_in, hmod_in⟩ :=
    exists_nat_step_of_isCompact_continuousMap hKU (half_pos hδ₀)
  let interpIn : C(Set.Icc a₀ b₀, Input m) → C(Set.Icc a₀ b₀, Input m) :=
    pwlInterp a₀ b₀ N_in hN_in ha₀.le
  let interpOp : State n × C(Set.Icc a₀ b₀, Input m) → C(Set.Icc a₁ b₁, State n) :=
    fun p ↦ 𝒢 (p.1, interpIn p.2)
  have hinterpOp_cont : Continuous interpOp :=
    h𝒢.comp (continuous_fst.prodMk ((continuous_pwlInterp a₀ b₀ N_in hN_in ha₀.le).comp
      continuous_snd))
  have hK_out : IsCompact (interpOp '' K) := hK.image hinterpOp_cont
  obtain ⟨N_out, hN_out, hmod_out⟩ :=
    exists_nat_step_of_isCompact_continuousMap hK_out (by positivity : 0 < ε / 4)
  let numSensors : ℕ := N_in + 1
  let L : ℕ := N_out + 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  let sensors : Fin numSensors → Set.Icc a₀ b₀ :=
    fun k ↦ ⟨gridNode a₀ b₀ N_in k, gridNode_mem_Icc ha₀.le hN_in k⟩
  let d_in : ℕ := n + numSensors * m
  let encodeEuclid : State n × C(Set.Icc a₀ b₀, Input m) → State d_in :=
    fun p ↦ WithLp.toLp 2 (Fin.addCases (fun i ↦ p.1.ofLp i)
      (fun q ↦ p.2 (sensors (finProdFinEquiv.symm q).1) (finProdFinEquiv.symm q).2))
  have hofX : Continuous (WithLp.ofLp : State n → (Fin n → ℝ)) := PiLp.continuous_ofLp 2 _
  have hofU : Continuous (WithLp.ofLp : Input m → (Fin m → ℝ)) := PiLp.continuous_ofLp 2 _
  have hofD : Continuous (WithLp.ofLp : State d_in → (Fin d_in → ℝ)) := PiLp.continuous_ofLp 2 _
  have henc_cont : Continuous encodeEuclid := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ ?_)
    refine Fin.addCases ?_ ?_ r
    · intro i
      dsimp only [encodeEuclid]
      simp only [Fin.addCases_left]
      exact ((continuous_apply (A := fun _ : Fin n ↦ ℝ) i).comp hofX).comp continuous_fst
    · intro q
      dsimp only [encodeEuclid]
      simp only [Fin.addCases_right]
      exact ((continuous_apply (A := fun _ : Fin m ↦ ℝ) (finProdFinEquiv.symm q).2).comp hofU).comp
        ((continuous_eval_const (sensors (finProdFinEquiv.symm q).1)).comp continuous_snd)
  let decodeX : State d_in → State n :=
    fun z ↦ WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (Fin.castAdd (numSensors * m) i))
  let decodeU : State d_in → C(Set.Icc a₀ b₀, Input m) :=
    fun z ↦ pwlInterpVec a₀ b₀ N_in fun k ↦
      WithLp.toLp 2 (fun j : Fin m ↦ z.ofLp (Fin.natAdd n (finProdFinEquiv (k, j))))
  have hdecX_cont : Continuous decodeX :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      (continuous_apply (Fin.castAdd (numSensors * m) i)).comp hofD)
  have hdecU_cont : Continuous decodeU := by
    refine (continuous_pwlInterpVec a₀ b₀ N_in).comp (continuous_pi fun k ↦ ?_)
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (continuous_apply (Fin.natAdd n (finProdFinEquiv (k, j)))).comp hofD)
  have hdec_enc : ∀ p : State n × C(Set.Icc a₀ b₀, Input m),
      (decodeX (encodeEuclid p), decodeU (encodeEuclid p)) = (p.1, interpIn p.2) := by
    intro ⟨X, U⟩
    refine Prod.ext (PiLp.ext fun i ↦ ?_) (ContinuousMap.ext fun t ↦ PiLp.ext fun j ↦ ?_)
    · simp [decodeX, encodeEuclid]
    · simp only [decodeU, encodeEuclid, interpIn, pwlInterp, pwlInterpVec_apply,
        WithLp.ofLp_sum, Finset.sum_apply, Fin.addCases_right,
        Equiv.symm_apply_apply]
      rfl
  let K_enc : Set (State d_in) := encodeEuclid '' K
  have hK_enc : IsCompact K_enc := hK.image henc_cont
  let φ_bnd : State d_in × Set.Icc a₁ b₁ → ℝ :=
    fun zs ↦ ‖𝒢 (decodeX zs.1, decodeU zs.1) zs.2‖
  have hφ_cont : Continuous φ_bnd := by
    have h1 : Continuous (fun zs : State d_in × Set.Icc a₁ b₁ ↦ 𝒢 (decodeX zs.1, decodeU zs.1)) :=
      h𝒢.comp ((hdecX_cont.comp continuous_fst).prodMk (hdecU_cont.comp continuous_fst))
    exact (continuous_eval.comp (h1.prodMk continuous_snd)).norm
  obtain ⟨M_G, hM_G⟩ := (hK_enc.prod isCompact_univ).exists_bound_of_continuousOn
    hφ_cont.continuousOn
  let M : ℝ := max M_G 0
  have hM0 : 0 ≤ M := le_max_right M_G 0
  let outNode : Fin L → Set.Icc a₁ b₁ :=
    fun ℓ ↦ ⟨gridNode a₁ b₁ N_out ℓ, gridNode_mem_Icc ha₁.le hN_out ℓ⟩
  have hM_bound : ∀ z ∈ K_enc, ∀ ℓ : Fin L, ∀ i : Fin n,
      |𝒢 (decodeX z, decodeU z) (outNode ℓ) i| ≤ M := by
    intro z hz ℓ i
    refine (abs_apply_le_norm_euclid _ i).trans ?_
    have h1 := hM_G (z, outNode ℓ) ⟨hz, Set.mem_univ _⟩
    dsimp only [φ_bnd] at h1
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left M_G 0)
  let δ_B : ℝ := ε / (32 * ((n : ℝ) + 1) * (L : ℝ))
  let δ_T : ℝ := min 1 (ε / (8 * ((n : ℝ) + 1) * (L : ℝ) * (M + 1)))
  have hδ_B : 0 < δ_B := by positivity
  have hδ_T : 0 < δ_T := lt_min zero_lt_one (by positivity)
  have hbranch_ex : ∀ q : Fin (n * L), ∃ (NB : ℕ) (W₁ : Matrix (Fin NB) (Fin d_in) ℝ)
      (b₁' w₂ : Fin NB → ℝ) (b₂ : ℝ), ∀ z ∈ K_enc,
        |(NeuralNetwork.ANN.singleHiddenLayer W₁ b₁' w₂ b₂).realizeEuclidScalar
          Real.sigmoid rfl rfl z -
          𝒢 (decodeX z, decodeU z)
            ⟨gridNode a₁ b₁ N_out (finProdFinEquiv.symm q).2,
              gridNode_mem_Icc ha₁.le hN_out (finProdFinEquiv.symm q).2⟩
            (finProdFinEquiv.symm q).1| < δ_B := by
    intro q
    let i := (finProdFinEquiv.symm q).1
    let ℓ := (finProdFinEquiv.symm q).2
    let sℓ : Set.Icc a₁ b₁ := ⟨gridNode a₁ b₁ N_out ℓ, gridNode_mem_Icc ha₁.le hN_out ℓ⟩
    have hg_cont : Continuous (fun z : State d_in ↦ 𝒢 (decodeX z, decodeU z) sℓ i) := by
      have h1 : Continuous (fun z : State d_in ↦ 𝒢 (decodeX z, decodeU z)) :=
        h𝒢.comp (hdecX_cont.prodMk hdecU_cont)
      exact ((continuous_apply i).comp hofX).comp ((continuous_eval_const sℓ).comp h1)
    exact NeuralNetwork.exists_singleHiddenLayer_sigmoid_approx_compact hK_enc
      hg_cont.continuousOn hδ_B
  have htrunk_ex : ∀ ℓ : Fin L, ∃ (NT : ℕ) (w₁ b₁' w₂ : Fin NT → ℝ) (b₂ : ℝ),
      ∀ s ∈ Set.Icc a₁ b₁,
        |(NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁' w₂ b₂).realize
          Real.sigmoid (fun _ ↦ s) 0 - hatBasis a₁ b₁ N_out ℓ s| < δ_T := by
    intro ℓ
    exact NeuralNetwork.exists_singleHiddenLayer1D_sigmoid_approx_Icc
      (continuous_hatBasis a₁ b₁ N_out ℓ).continuousOn hδ_T
  let NB : Fin (n * L) → ℕ := fun q ↦ (hbranch_ex q).choose
  let W₁B : (q : Fin (n * L)) → Matrix (Fin (NB q)) (Fin d_in) ℝ :=
    fun q ↦ (hbranch_ex q).choose_spec.choose
  let b₁B : (q : Fin (n * L)) → Fin (NB q) → ℝ :=
    fun q ↦ (hbranch_ex q).choose_spec.choose_spec.choose
  let w₂B : (q : Fin (n * L)) → Fin (NB q) → ℝ :=
    fun q ↦ (hbranch_ex q).choose_spec.choose_spec.choose_spec.choose
  let b₂B : Fin (n * L) → ℝ :=
    fun q ↦ (hbranch_ex q).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hB_spec : ∀ q : Fin (n * L), ∀ z ∈ K_enc,
      |(NeuralNetwork.ANN.singleHiddenLayer (W₁B q) (b₁B q) (w₂B q) (b₂B q)).realize
        Real.sigmoid z.ofLp 0 -
        𝒢 (decodeX z, decodeU z)
          ⟨gridNode a₁ b₁ N_out (finProdFinEquiv.symm q).2,
            gridNode_mem_Icc ha₁.le hN_out (finProdFinEquiv.symm q).2⟩
          (finProdFinEquiv.symm q).1| < δ_B := fun q ↦
    (hbranch_ex q).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let NT₀ : Fin L → ℕ := fun ℓ ↦ (htrunk_ex ℓ).choose
  let w₁T₀ : (ℓ : Fin L) → Fin (NT₀ ℓ) → ℝ := fun ℓ ↦ (htrunk_ex ℓ).choose_spec.choose
  let b₁T₀ : (ℓ : Fin L) → Fin (NT₀ ℓ) → ℝ :=
    fun ℓ ↦ (htrunk_ex ℓ).choose_spec.choose_spec.choose
  let w₂T₀ : (ℓ : Fin L) → Fin (NT₀ ℓ) → ℝ :=
    fun ℓ ↦ (htrunk_ex ℓ).choose_spec.choose_spec.choose_spec.choose
  let b₂T₀ : Fin L → ℝ :=
    fun ℓ ↦ (htrunk_ex ℓ).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hT_spec : ∀ ℓ : Fin L, ∀ s ∈ Set.Icc a₁ b₁,
      |(NeuralNetwork.ANN.singleHiddenLayer1D (w₁T₀ ℓ) (b₁T₀ ℓ) (w₂T₀ ℓ) (b₂T₀ ℓ)).realize
        Real.sigmoid (fun _ ↦ s) 0 - hatBasis a₁ b₁ N_out ℓ s| < δ_T := fun ℓ ↦
    (htrunk_ex ℓ).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let NT : Fin (n * L) → ℕ := fun q ↦ NT₀ (finProdFinEquiv.symm q).2
  let W₁T : (q : Fin (n * L)) → Matrix (Fin (NT q)) (Fin 1) ℝ :=
    fun q ↦ Matrix.of fun k _ ↦ w₁T₀ (finProdFinEquiv.symm q).2 k
  let b₁T : (q : Fin (n * L)) → Fin (NT q) → ℝ := fun q ↦ b₁T₀ (finProdFinEquiv.symm q).2
  let w₂T : (q : Fin (n * L)) → Fin (NT q) → ℝ := fun q ↦ w₂T₀ (finProdFinEquiv.symm q).2
  let b₂T : Fin (n * L) → ℝ := fun q ↦ b₂T₀ (finProdFinEquiv.symm q).2
  let D : StateHistoryDeepONet n m a₀ b₀ := {
    numSensors := numSensors
    latentPerCoord := L
    sensors := sensors
    net := {
      branch := stackSingleHiddenLayers NB W₁B b₁B w₂B b₂B
      trunk := stackSingleHiddenLayers NT W₁T b₁T w₂T b₂T
      branch_inDim := rfl
      trunk_inDim := rfl
      branch_outDim := rfl
      trunk_outDim := rfl
    }
  }
  refine ⟨D, fun X U ↦ D.contDiff_eval X U ⊤, fun p hp s hs ↦ ?_⟩
  rcases p with ⟨X, U⟩
  let s_sub : Set.Icc a₁ b₁ := ⟨s, hs⟩
  have hstep1 : ‖𝒢 (X, U) s_sub - interpOp (X, U) s_sub‖ < ε / 2 := by
    have hU_in : ‖interpIn U - U‖ ≤ δ₀ / 2 :=
      norm_pwlInterp_sub_le ha₀ hN_in (half_pos hδ₀).le U
        fun t₁ t₂ hlt ↦ hmod_in U ⟨(X, U), hp, rfl⟩ t₁ t₂ hlt
    have hdist_q : dist (X, interpIn U) (X, U) < δ₀ := by
      rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_right (norm_nonneg _)]
      exact hU_in.trans_lt (half_lt_self hδ₀)
    have h𝒢_dist : dist (𝒢 (X, interpIn U)) (𝒢 (X, U)) < ε / 2 :=
      h𝒢_uc (X, U) hp (X, interpIn U) hdist_q
    rw [dist_eq_norm, norm_sub_rev] at h𝒢_dist
    exact ((𝒢 (X, U) - interpOp (X, U)).norm_coe_le_norm s_sub).trans_lt h𝒢_dist
  let pwlOut := pwlInterp a₁ b₁ N_out hN_out ha₁.le (interpOp (X, U))
  have hstep2 : ‖interpOp (X, U) s_sub - pwlOut s_sub‖ ≤ ε / 4 := by
    have hnorm := norm_pwlInterp_sub_le ha₁ hN_out (by positivity : 0 ≤ ε / 4) (interpOp (X, U))
      fun t₁ t₂ hlt ↦ hmod_out (interpOp (X, U)) ⟨(X, U), hp, rfl⟩ t₁ t₂ hlt
    rw [norm_sub_rev] at hnorm
    exact ((interpOp (X, U) - pwlOut).norm_coe_le_norm s_sub).trans hnorm
  have hstep3 : ‖pwlOut s_sub - D.eval X U s‖ < ε / 4 := by
    let z : State d_in := encodeEuclid (X, U)
    have hz_mem : z ∈ K_enc := ⟨(X, U), hp, rfl⟩
    have hinterp_eq : interpOp (X, U) = 𝒢 (decodeX z, decodeU z) := by
      dsimp only [interpOp, z]; rw [hdec_enc]
    have hnl_ne : ((n : ℝ) + 1) * (L : ℝ) ≠ 0 := by positivity
    have hcoord : ∀ i : Fin n,
        |pwlOut s_sub i - D.eval X U s i| ≤ 3 * ε / (16 * ((n : ℝ) + 1)) := by
      intro i
      have hpwl_i : pwlOut s_sub i = ∑ ℓ : Fin L,
          hatBasis a₁ b₁ N_out ℓ s * 𝒢 (decodeX z, decodeU z) (outNode ℓ) i := by
        dsimp only [pwlOut, pwlInterp, pwlInterpVec_apply]
        rw [hinterp_eq]
        change (∑ ℓ : Fin L,
          hatBasis a₁ b₁ N_out ℓ s • 𝒢 (decodeX z, decodeU z) (outNode ℓ)).ofLp i = _
        rw [WithLp.ofLp_sum]
        simp only [Finset.sum_apply]
        exact Finset.sum_congr rfl fun _ _ ↦ rfl
      have heval_i : D.eval X U s i = ∑ ℓ : Fin L,
          D.net.branchEval Real.sigmoid (D.encode X U) (finProdFinEquiv (i, ℓ)) *
            D.net.trunkEval Real.sigmoid (WithLp.toLp 2 (fun _ : Fin 1 ↦ s))
              (finProdFinEquiv (i, ℓ)) := by
        dsimp only [StateHistoryDeepONet.eval]
        exact D.net.eval_apply Real.sigmoid (D.encode X U) (WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) i
      rw [hpwl_i, heval_i, ← Finset.sum_sub_distrib]
      calc |∑ ℓ : Fin L,
            (hatBasis a₁ b₁ N_out ℓ s * 𝒢 (decodeX z, decodeU z) (outNode ℓ) i -
            D.net.branchEval Real.sigmoid (D.encode X U) (finProdFinEquiv (i, ℓ)) *
              D.net.trunkEval Real.sigmoid (WithLp.toLp 2 (fun _ : Fin 1 ↦ s))
                (finProdFinEquiv (i, ℓ)))|
        _ ≤ ∑ ℓ : Fin L,
            |hatBasis a₁ b₁ N_out ℓ s * 𝒢 (decodeX z, decodeU z) (outNode ℓ) i -
            D.net.branchEval Real.sigmoid (D.encode X U) (finProdFinEquiv (i, ℓ)) *
              D.net.trunkEval Real.sigmoid (WithLp.toLp 2 (fun _ : Fin 1 ↦ s))
                (finProdFinEquiv (i, ℓ))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ℓ : Fin L, (3 * ε / (16 * ((n : ℝ) + 1) * (L : ℝ))) := by
            refine Finset.sum_le_sum fun ℓ _ ↦ ?_
            let q := finProdFinEquiv (i, ℓ)
            have hsymm : finProdFinEquiv.symm q = (i, ℓ) := Equiv.symm_apply_apply _ _
            have hb_val : D.net.branchEval Real.sigmoid (D.encode X U) q =
                (NeuralNetwork.ANN.singleHiddenLayer (W₁B q) (b₁B q) (w₂B q) (b₂B q)).realize
                  Real.sigmoid z.ofLp 0 := by
              change (stackSingleHiddenLayers NB W₁B b₁B w₂B b₂B).realize Real.sigmoid z.ofLp q = _
              exact realize_stackSingleHiddenLayers NB W₁B b₁B w₂B b₂B Real.sigmoid z.ofLp q
            have ht_val : D.net.trunkEval Real.sigmoid (WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) q =
                (NeuralNetwork.ANN.singleHiddenLayer1D (w₁T₀ ℓ) (b₁T₀ ℓ) (w₂T₀ ℓ) (b₂T₀ ℓ)).realize
                  Real.sigmoid (fun _ ↦ s) 0 := by
              change (stackSingleHiddenLayers NT W₁T b₁T w₂T b₂T).realize
                Real.sigmoid (fun _ : Fin 1 ↦ s) q = _
              rw [realize_stackSingleHiddenLayers NT W₁T b₁T w₂T b₂T
                Real.sigmoid (fun _ : Fin 1 ↦ s) q]
              have haux : ∀ ℓ' : Fin L, ℓ' = ℓ →
                  (NeuralNetwork.ANN.singleHiddenLayer
                    (Matrix.of fun k (_ : Fin 1) ↦ w₁T₀ ℓ' k)
                    (b₁T₀ ℓ') (w₂T₀ ℓ') (b₂T₀ ℓ')).realize
                    Real.sigmoid (fun _ : Fin 1 ↦ s) 0 =
                  (NeuralNetwork.ANN.singleHiddenLayer1D
                    (w₁T₀ ℓ) (b₁T₀ ℓ) (w₂T₀ ℓ) (b₂T₀ ℓ)).realize
                    Real.sigmoid (fun _ : Fin 1 ↦ s) 0 := by
                rintro _ rfl; rfl
              exact haux (finProdFinEquiv.symm q).2 (congrArg Prod.snd hsymm)
            let b_ex := 𝒢 (decodeX z, decodeU z) (outNode ℓ) i
            let t_ex := hatBasis a₁ b₁ N_out ℓ s
            let b_ap := D.net.branchEval Real.sigmoid (D.encode X U) q
            let t_ap := D.net.trunkEval Real.sigmoid (WithLp.toLp 2 (fun _ : Fin 1 ↦ s)) q
            have hb_err : |b_ex - b_ap| ≤ δ_B := by
              dsimp only [b_ex, b_ap]
              rw [abs_sub_comm, hb_val]
              have h := hB_spec q z hz_mem
              rw [hsymm] at h
              exact h.le
            have ht_err : |t_ex - t_ap| ≤ δ_T := by
              dsimp only [t_ex, t_ap]
              rw [abs_sub_comm, ht_val]
              exact (hT_spec ℓ s hs).le
            have hb_bnd : |b_ex| ≤ M := hM_bound z hz_mem ℓ i
            have ht_bnd : |t_ap| ≤ 2 := by
              have htex1 : |t_ex| ≤ 1 := by
                rw [abs_of_nonneg (hatBasis_nonneg a₁ b₁ N_out ℓ s)]
                exact hatBasis_le_one ha₁ hN_out ℓ s
              have hδT1 : δ_T ≤ 1 := min_le_left _ _
              calc |t_ap|
                _ = |(t_ap - t_ex) + t_ex| := by ring_nf
                _ ≤ |t_ap - t_ex| + |t_ex| := abs_add_le _ _
                _ = |t_ex - t_ap| + |t_ex| := by rw [abs_sub_comm]
                _ ≤ δ_T + 1 := add_le_add ht_err htex1
                _ ≤ 2 := by linarith
            have hterm1 : |b_ex - b_ap| * |t_ap| ≤ ε / (16 * ((n : ℝ) + 1) * (L : ℝ)) := by
              calc |b_ex - b_ap| * |t_ap|
                _ ≤ δ_B * 2 := mul_le_mul hb_err ht_bnd (abs_nonneg _) hδ_B.le
                _ = ε / (16 * ((n : ℝ) + 1) * (L : ℝ)) := by
                    dsimp only [δ_B]; field_simp [hnl_ne]; ring
            have hterm2 : |b_ex| * |t_ex - t_ap| ≤ ε / (8 * ((n : ℝ) + 1) * (L : ℝ)) := by
              have hδT2 : δ_T ≤ ε / (8 * ((n : ℝ) + 1) * (L : ℝ) * (M + 1)) := min_le_right _ _
              calc |b_ex| * |t_ex - t_ap|
                _ ≤ M * δ_T := mul_le_mul hb_bnd ht_err (abs_nonneg _) hM0
                _ ≤ (M + 1) * (ε / (8 * ((n : ℝ) + 1) * (L : ℝ) * (M + 1))) :=
                    mul_le_mul (by linarith) hδT2 hδ_T.le (by positivity)
                _ = ε / (8 * ((n : ℝ) + 1) * (L : ℝ)) := by
                    have hne : M + 1 ≠ 0 := by positivity
                    field_simp [hne]
            calc |t_ex * b_ex - b_ap * t_ap|
              _ = |(b_ex - b_ap) * t_ap + b_ex * (t_ex - t_ap)| := by ring_nf
              _ ≤ |(b_ex - b_ap) * t_ap| + |b_ex * (t_ex - t_ap)| := abs_add_le _ _
              _ = |b_ex - b_ap| * |t_ap| + |b_ex| * |t_ex - t_ap| := by rw [abs_mul, abs_mul]
              _ ≤ ε / (16 * ((n : ℝ) + 1) * (L : ℝ)) + ε / (8 * ((n : ℝ) + 1) * (L : ℝ)) :=
                  add_le_add hterm1 hterm2
              _ = 3 * ε / (16 * ((n : ℝ) + 1) * (L : ℝ)) := by field_simp [hnl_ne]; ring
        _ = (L : ℝ) * (3 * ε / (16 * ((n : ℝ) + 1) * (L : ℝ))) := by simp
        _ = 3 * ε / (16 * ((n : ℝ) + 1)) := by field_simp [hL_pos.ne']
    calc ‖pwlOut s_sub - D.eval X U s‖
      _ ≤ ∑ i : Fin n, |(pwlOut s_sub - D.eval X U s) i| := norm_euclid_le_sum_abs _
      _ = ∑ i : Fin n, |pwlOut s_sub i - D.eval X U s i| := rfl
      _ ≤ ∑ _i : Fin n, (3 * ε / (16 * ((n : ℝ) + 1))) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = (n : ℝ) * (3 * ε / (16 * ((n : ℝ) + 1))) := by simp
      _ < ((n : ℝ) + 1) * (3 * ε / (16 * ((n : ℝ) + 1))) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = 3 * ε / 16 := by
          have hne : (n : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
      _ < ε / 4 := by linarith
  calc ‖𝒢 (X, U) s_sub - D.eval X U s‖
    _ = ‖(𝒢 (X, U) s_sub - interpOp (X, U) s_sub) +
          (interpOp (X, U) s_sub - pwlOut s_sub) +
          (pwlOut s_sub - D.eval X U s)‖ := by abel_nf
    _ ≤ ‖(𝒢 (X, U) s_sub - interpOp (X, U) s_sub) +
          (interpOp (X, U) s_sub - pwlOut s_sub)‖ +
          ‖pwlOut s_sub - D.eval X U s‖ := norm_add_le _ _
    _ ≤ ‖𝒢 (X, U) s_sub - interpOp (X, U) s_sub‖ +
          ‖interpOp (X, U) s_sub - pwlOut s_sub‖ +
          ‖pwlOut s_sub - D.eval X U s‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 2 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

end UniversalApproximation

/-! ### 4. Lemma 3 (Sampling-Horizon Operator UAT) and Predictor Operator UAT -/

section PaperUATCorollaries

variable {n m : ℕ}

/-- Restriction of a continuous function `U : ℝ → E` on `Set.Icc a b` to `C(Set.Icc a b, E)`. -/
@[expose] def toContinuousMapOnIcc {a b : ℝ} {E : Type*} [TopologicalSpace E]
    {U : ℝ → E} (hU : ContinuousOn U (Set.Icc a b)) : C(Set.Icc a b, E) where
  toFun s := U s.1
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp hU

@[simp]
theorem toContinuousMapOnIcc_apply {a b : ℝ} {E : Type*} [TopologicalSpace E]
    {U : ℝ → E} (hU : ContinuousOn U (Set.Icc a b)) (s : Set.Icc a b) :
    toContinuousMapOnIcc hU s = U s.1 := rfl

theorem extendOnIcc_toContinuousMapOnIcc {a b : ℝ} {E : Type*} [TopologicalSpace E] [Zero E]
    {U : ℝ → E} (hU : ContinuousOn U (Set.Icc a b)) {θ : ℝ} (hθ : θ ∈ Set.Icc a b) :
    extendOnIcc (toContinuousMapOnIcc hU) θ = U θ :=
  extendOnIcc_of_mem (toContinuousMapOnIcc hU) hθ

/-- `predictorOp` depends only on the values of the input history `U` on `Set.Icc (-D) 0`. -/
theorem predictorOp_congr_Icc {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D : ℝ} (hD : 0 < D) (X : State n) {U₁ U₂ : ℝ → Input m}
    (hU₁ : IsValidInputHistory D U₁) (hU₂ : IsValidInputHistory D U₂)
    (heq : Set.EqOn U₁ U₂ (Set.Icc (-D) 0)) :
    Set.EqOn (predictorOp hf hfc hD X U₁) (predictorOp hf hfc hD X U₂) (Set.Icc (-D) 0) := by
  refine predictorOp_unique hf hfc hD X hU₂ (predictorOp_continuousOn hf hfc hD X hU₁) ?_
  intro s hs
  rw [predictorOp_eq_add_intervalIntegral hf hfc hD X hU₁ s hs]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [uIcc_of_le hs.1] at hθ
  rw [heq ⟨hθ.1, hθ.2.trans hs.2⟩]

/-- `samplingHorizonOp` depends only on the values of the input history `U` on `Set.Icc (-D) 0`. -/
theorem samplingHorizonOp_congr_Icc {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) {D h : ℝ} (hD : 0 < D) (hh : 0 < h)
    (X : State n) {U₁ U₂ : ℝ → Input m}
    (hU₁ : IsValidInputHistory D U₁) (hU₂ : IsValidInputHistory D U₂)
    (heq : Set.EqOn U₁ U₂ (Set.Icc (-D) 0)) :
    Set.EqOn (samplingHorizonOp hf hfc hgas hD hh X U₁)
      (samplingHorizonOp hf hfc hgas hD hh X U₂) (Set.Icc 0 h) := by
  have h0 : predictorOp hf hfc hD X U₁ 0 = predictorOp hf hfc hD X U₂ 0 :=
    predictorOp_congr_Icc hf hfc hD X hU₁ hU₂ heq (right_mem_Icc.mpr (neg_nonpos.mpr hD.le))
  intro s _
  simp only [samplingHorizonOp_apply, h0]

/-- **Lemma 3 (`\label{lemma:approximationNeuralOperator}`, Eq. (15))**:
For any compact set `K ⊆ ℝ^n × C([-D, 0], ℝ^m)` and any `ε > 0`, there exists a `Real.sigmoid`-
activated sensor-encoded `DeepOperator.DeepONet` `M_hat : StateHistoryDeepONet n m (-D) 0` whose
realizations `M_hat.eval X U : ℝ → ℝ^n` are `C^∞` (hence `C^1` on `[0, h]` and `[0, h)`) and
satisfy `‖samplingHorizonOp hf hfc hgas hD hh p.1 (extendOnIcc p.2) s - M_hat.eval p.1 p.2 s‖ < ε`
for all `p ∈ K` and all `s ∈ Set.Icc 0 h`. -/
theorem exists_deepONet_approx_samplingHorizonOp {f : State n → Input m → State n}
    {κ : State n → Input m} (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    (hgas : IsGASFeedback f κ) {D h ε : ℝ} (hD : 0 < D) (hh : 0 < h) (hε : 0 < ε)
    {K : Set (State n × C(Set.Icc (-D) 0, Input m))} (hK : IsCompact K) :
    ∃ M_hat : StateHistoryDeepONet n m (-D) 0,
      (∀ (X : State n) (U : C(Set.Icc (-D) 0, Input m)), ContDiff ℝ ⊤ (M_hat.eval X U)) ∧
      ∀ p ∈ K, ∀ s ∈ Set.Icc 0 h,
        ‖samplingHorizonOp hf hfc hgas hD hh p.1 (extendOnIcc p.2) s -
          M_hat.eval p.1 p.2 s‖ < ε := by
  obtain ⟨D_net, hD_smooth, hD_approx⟩ :=
    exists_stateHistoryDeepONet_approx_continuousOp (neg_lt_zero.mpr hD) hh hε
      (continuous_samplingHorizonOpContinuousMap hf hfc hgas hD hh) hK
  exact ⟨D_net, hD_smooth, fun p hp s hs ↦ hD_approx p hp s hs⟩

/-- **Predictor Operator UAT**:
For any compact set `K₁ ⊆ ℝ^n × C([-D, 0], ℝ^m)` and any `ε > 0`, there exists a `Real.sigmoid`-
activated sensor-encoded `DeepOperator.DeepONet` `P_hat : StateHistoryDeepONet n m (-D) 0` whose
realizations `P_hat.eval X U : ℝ → ℝ^n` are `C^∞` (hence `C^1` on `[-D, 0]`) and satisfy
`‖predictorOp hf hfc hD p.1 (extendOnIcc p.2) θ - P_hat.eval p.1 p.2 θ‖ < ε` for all `p ∈ K₁` and
all `θ ∈ Set.Icc (-D) 0`. -/
theorem exists_deepONet_approx_predictorOp {f : State n → Input m → State n}
    (hf : LocallyLipschitzProd f) (hfc : IsStronglyForwardComplete f)
    {D ε : ℝ} (hD : 0 < D) (hε : 0 < ε)
    {K₁ : Set (State n × C(Set.Icc (-D) 0, Input m))} (hK₁ : IsCompact K₁) :
    ∃ P_hat : StateHistoryDeepONet n m (-D) 0,
      (∀ (X : State n) (U : C(Set.Icc (-D) 0, Input m)), ContDiff ℝ ⊤ (P_hat.eval X U)) ∧
      ∀ p ∈ K₁, ∀ θ ∈ Set.Icc (-D) 0,
        ‖predictorOp hf hfc hD p.1 (extendOnIcc p.2) θ -
          P_hat.eval p.1 p.2 θ‖ < ε := by
  obtain ⟨D_net, hD_smooth, hD_approx⟩ :=
    exists_stateHistoryDeepONet_approx_continuousOp (neg_lt_zero.mpr hD) (neg_lt_zero.mpr hD) hε
      (continuous_predictorOpContinuousMap hf hfc hD) hK₁
  exact ⟨D_net, hD_smooth, fun p hp θ hθ ↦ hD_approx p hp θ hθ⟩

end PaperUATCorollaries

end Papers.arxiv_2603_29119
