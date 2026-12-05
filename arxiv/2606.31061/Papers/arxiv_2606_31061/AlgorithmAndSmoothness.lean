module

/- Source paper attribution (adapted work):
Title: Online TT-ALS for Streaming Tensor Decomposition with Incremental Orthogonalization
Authors: Hiroki Takeda, Yuto Miyatake, Daisuke Furihata
Source: arXiv:2606.31061 (2026-06-30), https://arxiv.org/abs/2606.31061
Copyright: Copyright (c) 2026 Hiroki Takeda, Yuto Miyatake, Daisuke Furihata
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2606_31061.OrthogonalityAndLocalSolve

/-!
# Online TT-ALS Algorithm and Temporal Smoothness Bound

Formalization of Section 3.4 (`\label{alg:online-tt-als}`, lines 424--564) and Proposition 4.2
(Temporal Smoothness Bound, lines 606--615) of Hiroki Takeda, Yuto Miyatake, and Daisuke Furihata,
*Online TT-ALS for Streaming Tensor Decomposition with Incremental Orthogonalization*
(`arXiv:2606.31061`).

## Main declarations

* **Streaming TT state and reconstruction**: `Papers.«arxiv-2606.31061».TTState`,
  `Papers.«arxiv-2606.31061».TTState.reconstruct`, `Papers.«arxiv-2606.31061».vecNorm`.
* **Phase 1: Right-orthogonalization (`L429–446`, Algorithm 1 lines 5–10)**:
  `Papers.«arxiv-2606.31061».normalizeLastStep`,
  `Papers.«arxiv-2606.31061».rightOrthogonalizeStep`,
  `Papers.«arxiv-2606.31061».rightOrthogonalizeStep_reconstruct`,
  `Papers.«arxiv-2606.31061».rightOrthogonalizeStep_isRightOrth`.
* **Phase 2 & 3: Forward core update, left-orthogonalization, and Algorithm 1 (`L448–563`)**:
  `Papers.«arxiv-2606.31061».forwardSingleCoreStep`,
  `Papers.«arxiv-2606.31061».forwardSingleCoreStep_reconstruct`,
  `Papers.«arxiv-2606.31061».frobeniusNorm_sub_forwardSingleCoreStep_le`,
  `Papers.«arxiv-2606.31061».onlineTTALSStep`, `Papers.«arxiv-2606.31061».onlineTTALSRun`,
  `Papers.«arxiv-2606.31061».onlineTTALSStep_isLeftOrth`,
  `Papers.«arxiv-2606.31061».frobeniusNorm_sub_onlineTTALSStep_le_of_last_one`.
* **Proposition 4.2 (Temporal Smoothness Bound, `L606–615`)**:
  `Papers.«arxiv-2606.31061».temporal_smoothness_bound`,
  `Papers.«arxiv-2606.31061».onlineTTALSStep_temporal_smoothness_bound`.
* **Intended-domain non-vacuity witness**:
  `Papers.«arxiv-2606.31061».witnessInitState`,
  `Papers.«arxiv-2606.31061».witness_onlineTTALSStep_smoothness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.31061`):
- Section 3.4.1 (`L429–446`, Algorithm 1 lines 5–10): `normalizeLastStep`,
  `rightOrthogonalizeStep`, `rightOrthogonalizeStep_reconstruct`,
  `rightOrthogonalizeStep_isRightOrth`.
- Section 3.4.2 & Algorithm 1 (`L448–563`): `forwardSingleCoreStep`,
  `forwardSingleCoreStep_reconstruct`, `frobeniusNorm_sub_forwardSingleCoreStep_le`,
  `onlineTTALSStep`, `onlineTTALSRun`, `onlineTTALSStep_isLeftOrth`,
  `frobeniusNorm_sub_onlineTTALSStep_le_of_last_one`.
- Section 4.1 Proposition 4.2 (`L606–615`): `temporal_smoothness_bound`,
  `onlineTTALSStep_temporal_smoothness_bound`.
-/

public section

namespace Papers.arxiv_2606_31061

open scoped Matrix

/-! ### 1. Streaming TT state representation and Euclidean vector norm -/

section StateDefs

/-- State `({G_k}_{k=1}^{n-1}, g_n)` of Online TT-ALS on `d = n - 1` spatial modes with dimensions
`I : Fin d → ℕ` and bond ranks `r : Fin (d + 1) → ℕ`. -/
@[ext]
structure TTState (d : ℕ) (I : Fin d → ℕ) (r : Fin (d + 1) → ℕ) where
  /-- The `d` spatial tensor-train cores `G_1, …, G_{n-1}`. -/
  T : TensorTrain.TTDecomposition d I r ℝ
  /-- The current slice weight vector `g_n ∈ ℝ^{r_{n-1}}`. -/
  gLast : Fin (r (Fin.last d)) → ℝ

/-- Reconstructed spatial slice `M_t = G_1 × ⋯ × G_{n-1} × g_n` of a `TTState`. -/
def TTState.reconstruct {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)]
    (s : TTState d I r) : ((p : Fin d) → Fin (I p)) → ℝ :=
  spatialWithLast s.T s.gLast

/-- Definitional expansion of `TTState.reconstruct`. -/
theorem TTState.reconstruct_def {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} [NeZero (r 0)]
    (s : TTState d I r) : s.reconstruct = spatialWithLast s.T s.gLast := by
  unfold TTState.reconstruct
  rfl

/-- Euclidean `ℓ₂`-norm `‖v‖₂ = √(∑ i, v i ^ 2)` on finite real vectors. -/
noncomputable def vecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : ι, v i ^ 2)

/-- Definitional expansion of `vecNorm`. -/
theorem vecNorm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecNorm v = Real.sqrt (∑ i : ι, v i ^ 2) := by
  unfold vecNorm
  rfl

/-- Nonnegativity of `vecNorm`. -/
theorem vecNorm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ vecNorm v :=
  Real.sqrt_nonneg _

/-- Squared Euclidean norm `vecNorm v ^ 2 = ∑ i, v i ^ 2`. -/
@[simp, grind =] theorem sq_vecNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    vecNorm v ^ 2 = ∑ i : ι, v i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `vecNorm v = 0 ↔ v = 0`. -/
theorem vecNorm_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) : vecNorm v = 0 ↔ v = 0 := by
  rw [vecNorm_def, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- Normalizing a nonzero vector `v` yields unit `ℓ₂`-norm. -/
theorem sum_sq_smul_inv_vecNorm {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    ∑ i : ι, ((1 / vecNorm v) * v i) ^ 2 = 1 := by
  have hnorm : vecNorm v ≠ 0 := mt (vecNorm_eq_zero_iff v).mp hv
  have hsq : vecNorm v ^ 2 ≠ 0 := pow_ne_zero 2 hnorm
  calc ∑ i : ι, ((1 / vecNorm v) * v i) ^ 2
      = (1 / vecNorm v ^ 2) * ∑ i : ι, v i ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
        ring
    _ = (1 / vecNorm v ^ 2) * vecNorm v ^ 2 := by rw [sq_vecNorm]
    _ = 1 := one_div_mul_cancel hsq

end StateDefs

/-! ### 2. Core update helpers and Phase 1: Right-Orthogonalization (`L429–446`) -/

section RightOrthogonalization

/-- Replaces the `p`-th core of a tensor-train decomposition `T` with `G`. -/
def setCore {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d I r ℝ) (p : Fin d)
    (G : Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → ℝ) :
    TensorTrain.TTDecomposition d I r ℝ where
  cores q α s β :=
    if h : q = p then G (h ▸ α) (h ▸ s) (h ▸ β) else T.cores q α s β

private lemma setCore_cores_self {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d I r ℝ) (p : Fin d)
    (G : Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → ℝ) :
    (setCore T p G).cores p = G := by
  funext α s β
  simp [setCore]

private lemma setCore_cores_ne {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d I r ℝ) {p q : Fin d} (hq : q ≠ p)
    (G : Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → ℝ) :
    (setCore T p G).cores q = T.cores q := by
  funext α s β
  simp [setCore, hq]

private lemma setCore_slice_self {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d I r ℝ) (p : Fin d)
    (G : Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → ℝ) (idx : Fin (I p)) :
    (setCore T p G).slice p idx = Matrix.of fun α β ↦ G α idx β := by
  ext α β
  simp [TensorTrain.TTDecomposition.slice_apply, setCore]

private lemma setCore_slice_ne {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d I r ℝ) {p q : Fin d} (hq : q ≠ p)
    (G : Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → ℝ) (idx : Fin (I q)) :
    (setCore T p G).slice q idx = T.slice q idx := by
  ext α β
  simp [TensorTrain.TTDecomposition.slice_apply, setCore, hq]

private lemma setCore_prefixMat_of_le {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d I r ℝ) (p : Fin d)
    (G : Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → ℝ)
    (k : ℕ) (hk : k ≤ d) (hkp : k ≤ p.1) (i : (q : Fin d) → Fin (I q)) :
    (setCore T p G).prefixMat k hk i = T.prefixMat k hk i := by
  induction k with
  | zero =>
    rw [TensorTrain.TTDecomposition.prefixMat_zero, TensorTrain.TTDecomposition.prefixMat_zero]
  | succ k ih =>
    have hne : (⟨k, hk⟩ : Fin d) ≠ p := fun h ↦ by
      have hv : k = p.1 := congr_arg Fin.val h
      omega
    rw [TensorTrain.TTDecomposition.prefixMat_succ, TensorTrain.TTDecomposition.prefixMat_succ,
      ih (Nat.le_of_succ_le hk) (Nat.le_of_succ_le hkp), setCore_slice_ne T hne]

private lemma setCore_suffixMat_of_gt {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (T : TensorTrain.TTDecomposition d I r ℝ) (p : Fin d)
    (G : Fin (r p.castSucc) → Fin (I p) → Fin (r p.succ) → ℝ)
    (k : ℕ) (hk : k ≤ d) (hpk : p.1 < k) (i : (q : Fin d) → Fin (I q)) :
    (setCore T p G).suffixMat k hk i = T.suffixMat k hk i := by
  generalize hm : d - k = m
  induction m generalizing k with
  | zero =>
    have hkd : k = d := by omega
    subst hkd
    rw [TensorTrain.TTDecomposition.suffixMat_last, TensorTrain.TTDecomposition.suffixMat_last]
  | succ m ih =>
    have hlt : k < d := by omega
    have hne : (⟨k, hlt⟩ : Fin d) ≠ p := fun h ↦ by
      have hv : k = p.1 := congr_arg Fin.val h
      omega
    rw [T.suffixMat_eq_slice_mul k hlt i, (setCore T p G).suffixMat_eq_slice_mul k hlt i,
      setCore_slice_ne T hne, ih (k + 1) hlt (Nat.lt_succ_of_lt hpk) (by omega)]

/-- Step 1 of right-orthogonalization (Algorithm 1 line 5, `L431–435`):
normalizes `g_n` and absorbs `‖g_n‖₂` into `G_{n-1}` (leaving the state unchanged if `g_n = 0`). -/
noncomputable def normalizeLastStep {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (s : TTState d I r) : TTState d I r :=
  match d with
  | 0 => s
  | d' + 1 =>
    let c := vecNorm s.gLast
    if c = 0 then s
    else
      { T := setCore s.T (Fin.last d') (fun α m β ↦ c * s.T.cores (Fin.last d') α m β)
        gLast := fun β ↦ (1 / c) * s.gLast β }

/-- `normalizeLastStep` preserves the reconstructed tensor slice `M_{t-1}` (`L611`). -/
theorem normalizeLastStep_reconstruct {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (s : TTState d I r) :
    (normalizeLastStep s).reconstruct = s.reconstruct := by
  cases d with
  | zero => rfl
  | succ d' =>
    dsimp only [normalizeLastStep]
    split_ifs with hc
    · rfl
    · funext i
      simp only [TTState.reconstruct_def, spatialWithLast_apply]
      let pLast : Fin (d' + 1) := Fin.last d'
      let Gscaled : Fin (r pLast.castSucc) → Fin (I pLast) → Fin (r pLast.succ) → ℝ :=
        fun α m β ↦ vecNorm s.gLast * s.T.cores pLast α m β
      rw [← (setCore s.T pLast Gscaled).prefixMat_mul_slice_mul_suffixMat pLast i,
        ← s.T.prefixMat_mul_slice_mul_suffixMat pLast i]
      dsimp only [pLast, Fin.val_last]
      rw [setCore_prefixMat_of_le s.T pLast Gscaled d' (Nat.le_succ d') le_rfl i,
        setCore_suffixMat_of_gt s.T pLast Gscaled (d' + 1) le_rfl (Nat.lt_succ_self d') i,
        TensorTrain.TTDecomposition.suffixMat_last, Matrix.mul_one, Matrix.mul_one]
      have hslice :
          (setCore s.T pLast Gscaled).slice pLast (i pLast) =
            vecNorm s.gLast • s.T.slice pLast (i pLast) := by
        ext α β
        simp [Gscaled, setCore_cores_self, TensorTrain.TTDecomposition.slice_apply]
      rw [hslice, Matrix.mul_smul, Finset.sum_congr rfl]
      intro β _
      simp only [Matrix.smul_apply, smul_eq_mul]
      calc (vecNorm s.gLast * (s.T.prefixMat pLast.1 pLast.2.le i *
              s.T.slice pLast (i pLast)) ⟨0, NeZero.pos (r 0)⟩ β) *
            ((1 / vecNorm s.gLast) * s.gLast β)
          = (vecNorm s.gLast * (1 / vecNorm s.gLast)) *
              ((s.T.prefixMat pLast.1 pLast.2.le i *
                s.T.slice pLast (i pLast)) ⟨0, NeZero.pos (r 0)⟩ β *
              s.gLast β) := by ring
        _ = (s.T.prefixMat pLast.1 pLast.2.le i *
              s.T.slice pLast (i pLast)) ⟨0, NeZero.pos (r 0)⟩ β *
            s.gLast β := by
          rw [mul_one_div_cancel hc, one_mul]

/-- After `normalizeLastStep`, `g_n` has unit `ℓ₂`-norm whenever `0 < d` and `g_n ≠ 0`. -/
theorem sum_sq_normalizeLastStep_gLast {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 0 < d) {s : TTState d I r} (hg : s.gLast ≠ 0) :
    ∑ β : Fin (r (Fin.last d)), (normalizeLastStep s).gLast β ^ 2 = 1 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have hc : vecNorm s.gLast ≠ 0 := mt (vecNorm_eq_zero_iff s.gLast).mp hg
  simp only [normalizeLastStep, hc, ↓reduceIte]
  exact sum_sq_smul_inv_vecNorm hg

/-- Downward thin-LQ sweep over cores `k, k - 1, …, 1` (`L436–446`, Algorithm 1 lines 6–10). -/
noncomputable def rightSweepAux {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} :
    (k : ℕ) → (hk : k < d) →
      (∀ j : Fin d, 0 < j.1 → j.1 ≤ k → r j.castSucc ≤ I j * r j.succ) →
      TensorTrain.TTDecomposition d I r ℝ → TensorTrain.TTDecomposition d I r ℝ
  | 0, _, _, T => T
  | m + 1, hk, hrank, T =>
    let p : Fin d := ⟨m + 1, hk⟩
    let pPrev : Fin d := ⟨m, Nat.lt_of_succ_lt hk⟩
    let hmn : r p.castSucc ≤ I p * r p.succ := hrank p (Nat.succ_pos m) le_rfl
    let lq := thinLQ hmn (matRight3 (T.cores p))
    let T1 := setCore T p (foldRight3 lq.2)
    let T2 := setCore T1 pPrev (coreContractRight (T.cores pPrev) lq.1)
    rightSweepAux m (Nat.lt_of_succ_lt hk)
      (fun j hj0 hjm ↦ hrank j hj0 (Nat.le_succ_of_le hjm)) T2

private lemma prefixMat_rightSweepAux_last {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} :
    ∀ (k : ℕ) (hk : k < d)
      (hrank : ∀ j : Fin d, 0 < j.1 → j.1 ≤ k → r j.castSucc ≤ I j * r j.succ)
      (T : TensorTrain.TTDecomposition d I r ℝ) (i : (q : Fin d) → Fin (I q)),
      (rightSweepAux k hk hrank T).prefixMat d le_rfl i = T.prefixMat d le_rfl i
  | 0, _, _, T, i => rfl
  | m + 1, hk, hrank, T, i => by
    let p : Fin d := ⟨m + 1, hk⟩
    let pPrev : Fin d := ⟨m, Nat.lt_of_succ_lt hk⟩
    let hmn : r p.castSucc ≤ I p * r p.succ := hrank p (Nat.succ_pos m) le_rfl
    let lq := thinLQ hmn (matRight3 (T.cores p))
    let T1 := setCore T p (foldRight3 lq.2)
    let T2 := setCore T1 pPrev (coreContractRight (T.cores pPrev) lq.1)
    rw [rightSweepAux, prefixMat_rightSweepAux_last m (Nat.lt_of_succ_lt hk) _ T2 i]
    rw [← T2.prefixMat_mul_suffixMat (m + 2) hk i, ← T.prefixMat_mul_suffixMat (m + 2) hk i]
    congr 1
    · have hpPrev_ne : pPrev ≠ p := fun h ↦ by
        have hv : m = m + 1 := congr_arg Fin.val h
        omega
      have hpref_m : T2.prefixMat m (Nat.le_of_succ_le (Nat.lt_of_succ_lt hk)) i =
          T.prefixMat m (Nat.le_of_succ_le (Nat.lt_of_succ_lt hk)) i := by
        rw [setCore_prefixMat_of_le T1 pPrev _ m _ le_rfl i,
          setCore_prefixMat_of_le T p _ m _ (Nat.le_succ m) i]
      have hlc := leftContractCore_foldRight3_thinLQ hmn (T.cores p)
      ext α γ
      simp only [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply,
        TensorTrain.TTDecomposition.slice_apply, hpref_m]
      have hc_prev : T2.cores pPrev = coreContractRight (T.cores pPrev) lq.1 :=
        setCore_cores_self T1 pPrev _
      have hc_p : T2.cores p = foldRight3 lq.2 := by
        rw [setCore_cores_ne T1 hpPrev_ne.symm, setCore_cores_self]
      change ∑ δ, (∑ β, T.prefixMat m _ i α β * T2.cores pPrev β (i pPrev) δ) *
            T2.cores p δ (i p) γ =
          ∑ ε, (∑ β, T.prefixMat m _ i α β * T.cores pPrev β (i pPrev) ε) *
            T.cores p ε (i p) γ
      rw [hc_prev, hc_p]
      simp_rw [coreContractRight_apply, Finset.mul_sum, Finset.sum_mul]
      calc (∑ δ, ∑ β, ∑ ε, T.prefixMat m _ i α β * (T.cores pPrev β (i pPrev) ε * lq.1 ε δ) *
              foldRight3 lq.2 δ (i p) γ)
          = ∑ β, ∑ δ, ∑ ε, T.prefixMat m _ i α β * (T.cores pPrev β (i pPrev) ε * lq.1 ε δ) *
              foldRight3 lq.2 δ (i p) γ := Finset.sum_comm
        _ = ∑ β, ∑ ε, ∑ δ, T.prefixMat m _ i α β * (T.cores pPrev β (i pPrev) ε * lq.1 ε δ) *
              foldRight3 lq.2 δ (i p) γ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ ε, ∑ β,
              (T.prefixMat m _ i α β * T.cores pPrev β (i pPrev) ε) *
                T.cores p ε (i p) γ := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
            have hentry := congr_fun (congr_fun (congr_fun hlc ε) (i p)) γ
            simp only [leftContractCore_apply] at hentry
            calc (∑ δ, T.prefixMat m _ i α β * (T.cores pPrev β (i pPrev) ε * lq.1 ε δ) *
                    foldRight3 lq.2 δ (i p) γ)
                = (T.prefixMat m _ i α β * T.cores pPrev β (i pPrev) ε) *
                    (∑ δ, lq.1 ε δ * foldRight3 lq.2 δ (i p) γ) := by
                  simp only [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun δ _ ↦ by ring
              _ = (T.prefixMat m _ i α β * T.cores pPrev β (i pPrev) ε) *
                    T.cores p ε (i p) γ := by rw [hentry]
    · have hpPrev_lt : pPrev.1 < m + 2 := by simp [pPrev]
      have hp_lt : p.1 < m + 2 := by simp [p]
      rw [setCore_suffixMat_of_gt T1 pPrev _ (m + 2) hk hpPrev_lt i,
        setCore_suffixMat_of_gt T p _ (m + 2) hk hp_lt i]

private lemma isRightOrthCore_rightSweepAux {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} :
    ∀ (k : ℕ) (hk : k < d)
      (hrank : ∀ j : Fin d, 0 < j.1 → j.1 ≤ k → r j.castSucc ≤ I j * r j.succ)
      (T : TensorTrain.TTDecomposition d I r ℝ) (j : Fin d),
      0 < j.1 → j.1 ≤ k → IsRightOrthCore ((rightSweepAux k hk hrank T).cores j)
  | 0, _, _, _, j, hj0, hjle => by omega
  | m + 1, hk, hrank, T, j, hj0, hjle => by
    let p : Fin d := ⟨m + 1, hk⟩
    let pPrev : Fin d := ⟨m, Nat.lt_of_succ_lt hk⟩
    let hmn : r p.castSucc ≤ I p * r p.succ := hrank p (Nat.succ_pos m) le_rfl
    let lq := thinLQ hmn (matRight3 (T.cores p))
    let T1 := setCore T p (foldRight3 lq.2)
    let T2 := setCore T1 pPrev (coreContractRight (T.cores pPrev) lq.1)
    rw [rightSweepAux]
    by_cases hjm : j.1 ≤ m
    · exact isRightOrthCore_rightSweepAux m (Nat.lt_of_succ_lt hk) _ T2 j hj0 hjm
    · have hjp : j = p := Fin.ext (by dsimp [p]; omega)
      subst hjp
      have hrest : ∀ (k' : ℕ) (hk' : k' < d)
          (hrank' : ∀ q : Fin d, 0 < q.1 → q.1 ≤ k' → r q.castSucc ≤ I q * r q.succ)
          (T' : TensorTrain.TTDecomposition d I r ℝ),
          k' < p.1 → (rightSweepAux k' hk' hrank' T').cores p = T'.cores p := by
        intro k'
        induction k' with
        | zero => intro _ _ _ _; rfl
        | succ m' ih' =>
          intro hk' hrank' T' hm'
          rw [rightSweepAux, ih' (Nat.lt_of_succ_lt hk') _ _ (by omega)]
          have hne1 : p ≠ ⟨m', Nat.lt_of_succ_lt hk'⟩ := fun h ↦ by
            have hv : p.1 = m' := congr_arg Fin.val h
            omega
          have hne2 : p ≠ ⟨m' + 1, hk'⟩ := fun h ↦ by
            have hv : p.1 = m' + 1 := congr_arg Fin.val h
            omega
          rw [setCore_cores_ne _ hne1, setCore_cores_ne _ hne2]
      rw [hrest m (Nat.lt_of_succ_lt hk) _ T2 (by simp [p])]
      have hpPrev_ne : p ≠ pPrev := fun h ↦ by
        have hv : p.1 = pPrev.1 := congr_arg Fin.val h
        simp [p, pPrev] at hv
      rw [setCore_cores_ne T1 hpPrev_ne, setCore_cores_self]
      exact isRightOrthCore_foldRight3_thinLQ hmn (T.cores p)

private noncomputable def rightOrthogonalizeStepAux :
    (d : ℕ) → {I : Fin d → ℕ} → {r : Fin (d + 1) → ℕ} →
      (∀ j : Fin d, 0 < j.1 → r j.castSucc ≤ I j * r j.succ) →
      TTState d I r → TTState d I r
  | 0, _, _, _, s => normalizeLastStep s
  | d' + 1, _, _, hrankLQ, s =>
    let s0 := normalizeLastStep s
    { T := rightSweepAux d' (Nat.lt_succ_self d')
        (fun j hj0 _ ↦ hrankLQ j hj0) s0.T
      gLast := s0.gLast }

/-- **Phase 1: Right-Orthogonalization (`L429–446`, Algorithm 1 lines 5–10)**:
normalizes `g_n` (absorbing its norm into `G_{n-1}`) and sweeps thin LQ factorizations from
`k = n - 1` down to `2` (`d - 1` down to `1` in 0-indexed spatial modes). -/
noncomputable def rightOrthogonalizeStep {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hrankLQ : ∀ j : Fin d, 0 < j.1 → r j.castSucc ≤ I j * r j.succ)
    (s : TTState d I r) : TTState d I r :=
  rightOrthogonalizeStepAux d hrankLQ s

/-- **Gauge invariance of Right-Orthogonalization (`L611`)**:
`rightOrthogonalizeStep` preserves the reconstructed tensor slice `M_{t-1}` identically. -/
theorem rightOrthogonalizeStep_reconstruct {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hrankLQ : ∀ j : Fin d, 0 < j.1 → r j.castSucc ≤ I j * r j.succ)
    (s : TTState d I r) :
    (rightOrthogonalizeStep hrankLQ s).reconstruct = s.reconstruct := by
  rw [← normalizeLastStep_reconstruct s]
  cases d with
  | zero => rfl
  | succ d' =>
    funext i
    simp only [rightOrthogonalizeStep, rightOrthogonalizeStepAux,
      TTState.reconstruct_def, spatialWithLast_apply]
    rw [prefixMat_rightSweepAux_last]

/-- **Right-orthogonality guarantee after Phase 1 (`L446`, Fig. 3)**:
when `0 < d` and `s.gLast ≠ 0`, `rightOrthogonalizeStep` makes every spatial core `j ≥ 1`
right-orthogonal (`IsRightOrthCore`) and normalizes `g_n` to unit `ℓ₂`-norm. -/
theorem rightOrthogonalizeStep_isRightOrth {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    (hd : 0 < d) (hrankLQ : ∀ j : Fin d, 0 < j.1 → r j.castSucc ≤ I j * r j.succ)
    {s : TTState d I r} (hg : s.gLast ≠ 0) :
    (∀ j : Fin d, 0 < j.1 → IsRightOrthCore ((rightOrthogonalizeStep hrankLQ s).T.cores j)) ∧
      ∑ β : Fin (r (Fin.last d)), (rightOrthogonalizeStep hrankLQ s).gLast β ^ 2 = 1 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  refine ⟨fun j hj0 ↦ ?_, ?_⟩
  · dsimp only [rightOrthogonalizeStep, rightOrthogonalizeStepAux]
    exact isRightOrthCore_rightSweepAux d' (Nat.lt_succ_self d') _ _ j hj0 (Nat.le_of_lt_succ j.2)
  · dsimp only [rightOrthogonalizeStep, rightOrthogonalizeStepAux]
    exact sum_sq_normalizeLastStep_gLast hd hg

end RightOrthogonalization

/-! ### 3. Phase 2 & 3: Forward Core Update, Left-Orthogonalization, and Algorithm 1 (`L448–563`) -/

section ForwardSweepAndAlgorithm

private def castVec {n₁ n₂ : ℕ} (h : n₁ = n₂) (v : Fin n₁ → ℝ) : Fin n₂ → ℝ :=
  fun i ↦ v (Fin.cast h.symm i)

/-- Single-core update and QR left-orthogonalization at spatial mode `k` (`L475–488`, `L517–535`):
computes `G̃_k = A_kᵀ × X̂_t × B_kᵀ`, factors `matLeft3 G̃_k = Q R`, sets `G_k ← foldLeft3 Q`, and
absorbs `R` into `G_{k+1}` (or `g_n` when `k = d - 1`). -/
noncomputable def forwardSingleCoreStep {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ) (k : ℕ) (hk : k < d)
    (s : TTState d I r) : TTState d I r :=
  let p : Fin d := ⟨k, hk⟩
  let Ak := prefixUnfoldMat hI s.T k hk.le
  let Bk := suffixUnfoldMatWithLast hI s.T s.gLast p
  let Gtilde := localCoreOptUpdate Ak (reshape3At p Xbar) Bk
  let qr := thinQR (hrankQR p) (matLeft3 Gtilde)
  let GpNew := foldLeft3 qr.1
  let T1 := setCore s.T p GpNew
  if hnext : k + 1 < d then
    let pNext : Fin d := ⟨k + 1, hnext⟩
    { T := setCore T1 pNext (leftContractCore qr.2 (s.T.cores pNext))
      gLast := s.gLast }
  else
    have hidx : r (Fin.last d) = r p.succ :=
      congr_arg r (Fin.ext (by dsimp [p]; omega))
    { T := T1
      gLast := castVec hidx.symm (qr.2.mulVec (castVec hidx s.gLast)) }

/-- Exact reconstruction equivalence between `forwardSingleCoreStep` (after QR +
`R`-propagation) and replacing core `k` by the un-orthogonalized local optimum `G̃_k`
(`L478–485`). -/
theorem forwardSingleCoreStep_reconstruct {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ) (k : ℕ) (hk : k < d)
    (s : TTState d I r) :
    let p : Fin d := ⟨k, hk⟩
    let Gtilde := localCoreOptUpdate (prefixUnfoldMat hI s.T k hk.le) (reshape3At p Xbar)
      (suffixUnfoldMatWithLast hI s.T s.gLast p)
    (forwardSingleCoreStep hI hrankQR Xbar k hk s).reconstruct =
      spatialWithLast (setCore s.T p Gtilde) s.gLast := by
  intro p Gtilde
  let qr := thinQR (hrankQR p) (matLeft3 Gtilde)
  let GpNew := foldLeft3 qr.1
  let T1 := setCore s.T p GpNew
  have hQRprop : coreContractRight GpNew qr.2 = Gtilde :=
    coreContractRight_foldLeft3_thinQR (hrankQR p) Gtilde
  funext i
  dsimp only [forwardSingleCoreStep]
  split_ifs with hnext
  · let pNext : Fin d := ⟨k + 1, hnext⟩
    let T2 := setCore T1 pNext (leftContractCore qr.2 (s.T.cores pNext))
    simp only [TTState.reconstruct_def, spatialWithLast_apply]
    refine Finset.sum_congr rfl fun β _ ↦ congrArg (· * s.gLast β) ?_
    rw [← T2.prefixMat_mul_suffixMat (k + 2) hnext i,
      ← (setCore s.T p Gtilde).prefixMat_mul_suffixMat (k + 2) hnext i]
    have hpNext_ne : pNext ≠ p := fun h ↦ by
      have hv : k + 1 = k := congr_arg Fin.val h
      omega
    have hpref : T2.prefixMat (k + 2) hnext i =
        (setCore s.T p Gtilde).prefixMat (k + 2) hnext i := by
      have hk_le : T2.prefixMat k hk.le i = (setCore s.T p Gtilde).prefixMat k hk.le i := by
        rw [setCore_prefixMat_of_le T1 pNext _ k hk.le (Nat.le_succ k) i,
          setCore_prefixMat_of_le s.T p _ k hk.le le_rfl i,
          setCore_prefixMat_of_le s.T p _ k hk.le le_rfl i]
      have hc_p : T2.cores p = GpNew := by
        rw [setCore_cores_ne T1 hpNext_ne.symm, setCore_cores_self]
      have hc_next : T2.cores pNext = leftContractCore qr.2 (s.T.cores pNext) :=
        setCore_cores_self T1 pNext _
      have hc_tilde_p : (setCore s.T p Gtilde).cores p = Gtilde :=
        setCore_cores_self s.T p Gtilde
      have hc_tilde_next : (setCore s.T p Gtilde).cores pNext = s.T.cores pNext :=
        setCore_cores_ne s.T hpNext_ne Gtilde
      ext α γ
      simp only [TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply,
        TensorTrain.TTDecomposition.slice_apply, hk_le]
      change ∑ δ, (∑ β, (setCore s.T p Gtilde).prefixMat k hk.le i α β *
            T2.cores p β (i p) δ) * T2.cores pNext δ (i pNext) γ =
          ∑ ε, (∑ β, (setCore s.T p Gtilde).prefixMat k hk.le i α β *
            (setCore s.T p Gtilde).cores p β (i p) ε) *
            (setCore s.T p Gtilde).cores pNext ε (i pNext) γ
      rw [hc_p, hc_next, hc_tilde_p, hc_tilde_next]
      simp_rw [leftContractCore_apply, Finset.sum_mul, Finset.mul_sum]
      calc (∑ δ, ∑ β, ∑ ε,
              (setCore s.T p Gtilde).prefixMat k hk.le i α β * GpNew β (i p) δ *
                (qr.2 δ ε * s.T.cores pNext ε (i pNext) γ))
          = ∑ δ, ∑ ε, ∑ β,
              (setCore s.T p Gtilde).prefixMat k hk.le i α β * GpNew β (i p) δ *
                (qr.2 δ ε * s.T.cores pNext ε (i pNext) γ) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ ε, ∑ δ, ∑ β,
              (setCore s.T p Gtilde).prefixMat k hk.le i α β * GpNew β (i p) δ *
                (qr.2 δ ε * s.T.cores pNext ε (i pNext) γ) :=
            Finset.sum_comm
        _ = ∑ ε, ∑ β, ∑ δ,
              (setCore s.T p Gtilde).prefixMat k hk.le i α β * GpNew β (i p) δ *
                (qr.2 δ ε * s.T.cores pNext ε (i pNext) γ) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ ε, ∑ β,
              (setCore s.T p Gtilde).prefixMat k hk.le i α β * Gtilde β (i p) ε *
                s.T.cores pNext ε (i pNext) γ := by
            refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
            have hentry := congr_fun (congr_fun (congr_fun hQRprop β) (i p)) ε
            simp only [coreContractRight_apply] at hentry
            calc (∑ δ, (setCore s.T p Gtilde).prefixMat k hk.le i α β * GpNew β (i p) δ *
                    (qr.2 δ ε * s.T.cores pNext ε (i pNext) γ))
                = (setCore s.T p Gtilde).prefixMat k hk.le i α β *
                    (∑ δ, GpNew β (i p) δ * qr.2 δ ε) * s.T.cores pNext ε (i pNext) γ := by
                  simp only [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun δ _ ↦ by ring
              _ = (setCore s.T p Gtilde).prefixMat k hk.le i α β * Gtilde β (i p) ε *
                    s.T.cores pNext ε (i pNext) γ := by rw [hentry]
    have hsuf : T2.suffixMat (k + 2) hnext i =
        (setCore s.T p Gtilde).suffixMat (k + 2) hnext i := by
      have hpNext_lt : pNext.1 < k + 2 := by simp [pNext]
      have hp_lt : p.1 < k + 2 := by simp [p]
      rw [setCore_suffixMat_of_gt T1 pNext _ (k + 2) hnext hpNext_lt i,
        setCore_suffixMat_of_gt s.T p _ (k + 2) hnext hp_lt i,
        setCore_suffixMat_of_gt s.T p _ (k + 2) hnext hp_lt i]
    rw [hpref, hsuf]
  · have hkd : k + 1 = d := by omega
    subst hkd
    simp only [TTState.reconstruct_def, spatialWithLast_apply]
    have hsuf1 : T1.suffixMat (p.1 + 1) p.2 i = 1 := by
      rw [setCore_suffixMat_of_gt s.T p _ (p.1 + 1) p.2 (Nat.lt_succ_self p.1) i]
      exact TensorTrain.TTDecomposition.suffixMat_last s.T i
    have hsuf2 : (setCore s.T p Gtilde).suffixMat (p.1 + 1) p.2 i = 1 := by
      rw [setCore_suffixMat_of_gt s.T p _ (p.1 + 1) p.2 (Nat.lt_succ_self p.1) i]
      exact TensorTrain.TTDecomposition.suffixMat_last s.T i
    rw [← T1.prefixMat_mul_slice_mul_suffixMat p i,
      ← (setCore s.T p Gtilde).prefixMat_mul_slice_mul_suffixMat p i]
    rw [setCore_prefixMat_of_le s.T p _ p.1 p.2.le le_rfl i,
      setCore_prefixMat_of_le s.T p _ p.1 p.2.le le_rfl i,
      hsuf1, hsuf2, Matrix.mul_one, Matrix.mul_one]
    have hsl1 :
        T1.slice ⟨k, hk⟩ (i ⟨k, hk⟩) =
          (Matrix.of fun α γ ↦ GpNew α (i p) γ :
            Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) (Fin (r p.succ)) ℝ) :=
      setCore_slice_self s.T p GpNew (i p)
    have hsl2 :
        (setCore s.T p Gtilde).slice ⟨k, hk⟩ (i ⟨k, hk⟩) =
          (Matrix.of fun α γ ↦ Gtilde α (i p) γ :
            Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) (Fin (r p.succ)) ℝ) :=
      setCore_slice_self s.T p Gtilde (i p)
    rw [hsl1, hsl2]
    have hfactor :
        (Matrix.of fun α γ ↦ GpNew α (i p) γ :
            Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) (Fin (r p.succ)) ℝ) * qr.2 =
          (Matrix.of fun α γ ↦ Gtilde α (i p) γ :
            Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) (Fin (r p.succ)) ℝ) := by
      ext α γ
      have hentry := congr_fun (congr_fun (congr_fun hQRprop α) (i p)) γ
      simpa [coreContractRight_apply, Matrix.mul_apply] using hentry
    have hcast_rfl : ∀ {n : ℕ} (v : Fin n → ℝ), castVec rfl v = v := fun _ ↦ rfl
    simp only [hcast_rfl]
    symm
    calc ∑ β : Fin (r (Fin.last (k + 1))),
          (s.T.prefixMat p.1 p.2.le i *
            (Matrix.of fun α γ ↦ Gtilde α (i p) γ :
              Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) (Fin (r p.succ)) ℝ))
            ⟨0, NeZero.pos (r 0)⟩ β * s.gLast β
        = ∑ β : Fin (r (Fin.last (k + 1))),
            ((s.T.prefixMat p.1 p.2.le i *
              (Matrix.of fun α γ ↦ GpNew α (i p) γ :
                Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) (Fin (r p.succ)) ℝ)) * qr.2)
              ⟨0, NeZero.pos (r 0)⟩ β * s.gLast β := by
          simp_rw [← hfactor, Matrix.mul_assoc]
      _ = ∑ β : Fin (r p.succ),
            (∑ γ : Fin (r p.succ),
              (s.T.prefixMat p.1 p.2.le i *
                (Matrix.of fun α γ ↦ GpNew α (i p) γ :
                  Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) (Fin (r p.succ)) ℝ))
                ⟨0, NeZero.pos (r 0)⟩ γ * qr.2 γ β) * s.gLast β := rfl
      _ = ∑ γ : Fin (r p.succ),
            (s.T.prefixMat p.1 p.2.le i *
              (Matrix.of fun α γ ↦ GpNew α (i p) γ :
                Matrix (Fin (r ⟨k, Nat.lt_succ_of_le hk.le⟩)) (Fin (r p.succ)) ℝ))
              ⟨0, NeZero.pos (r 0)⟩ γ * (qr.2.mulVec s.gLast) γ := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ ↦ mul_assoc _ _ _

/-- Monotonicity of a single forward core update step `forwardSingleCoreStep` under left- and
right-orthogonality of `A_k` and `B_k` (Proposition 4.1 applied to Algorithm 1 lines 18–25). -/
theorem frobeniusNorm_sub_forwardSingleCoreStep_le {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ) (k : ℕ) (hk : k < d) (s : TTState d I r)
    (hA : (prefixUnfoldMat hI s.T k hk.le).IsOrthonormalCols)
    (hB : (suffixUnfoldMatWithLast hI s.T s.gLast ⟨k, hk⟩)ᵀ.IsOrthonormalCols) :
    Matrix.frobeniusNorm (Xbar - (forwardSingleCoreStep hI hrankQR Xbar k hk s).reconstruct) ≤
      Matrix.frobeniusNorm (Xbar - s.reconstruct) := by
  let p : Fin d := ⟨k, hk⟩
  let Ak := prefixUnfoldMat hI s.T k hk.le
  let Bk := suffixUnfoldMatWithLast hI s.T s.gLast p
  let Gtilde := localCoreOptUpdate Ak (reshape3At p Xbar) Bk
  rw [forwardSingleCoreStep_reconstruct hI hrankQR Xbar k hk s]
  rw [← sq_le_sq₀ (Matrix.frobeniusNorm_nonneg _) (Matrix.frobeniusNorm_nonneg _)]
  rw [frobeniusNorm_sq_sub_spatialWithLast_eq_core3Norm_sq hI Xbar (setCore s.T p Gtilde) s.gLast p,
    TTState.reconstruct_def,
    frobeniusNorm_sq_sub_spatialWithLast_eq_core3Norm_sq hI Xbar s.T s.gLast p]
  have hpref_eq : prefixUnfoldMat hI (setCore s.T p Gtilde) k hk.le = Ak := by
    ext u β
    dsimp only [Ak]
    rw [prefixUnfoldMat_apply, prefixUnfoldMat_apply,
      setCore_prefixMat_of_le s.T p Gtilde k hk.le le_rfl]
  have hsuf_eq : suffixUnfoldMatWithLast hI (setCore s.T p Gtilde) s.gLast p = Bk := by
    ext β v
    dsimp only [Bk]
    rw [suffixUnfoldMatWithLast_apply, suffixUnfoldMatWithLast_apply]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [setCore_suffixMat_of_gt s.T p Gtilde (p.1 + 1) p.2 (Nat.lt_succ_self p.1)]
  rw [hpref_eq, hsuf_eq, setCore_cores_self]
  have hobj := localCoreObj_opt_le hA hB (reshape3At p Xbar) (s.T.cores p)
  simp only [localCoreObj_def] at hobj
  linarith

private lemma forwardSingleCoreStep_cores_lt {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ) (k : ℕ) (hk : k < d) (s : TTState d I r)
    {j : Fin d} (hjk : j.1 < k) :
    (forwardSingleCoreStep hI hrankQR Xbar k hk s).T.cores j = s.T.cores j := by
  have hjp : j ≠ ⟨k, hk⟩ := fun h ↦ by
    have hv : j.1 = k := congr_arg Fin.val h
    omega
  dsimp only [forwardSingleCoreStep]
  split_ifs with hnext
  · have hjpNext : j ≠ ⟨k + 1, hnext⟩ := fun h ↦ by
      have hv : j.1 = k + 1 := congr_arg Fin.val h
      omega
    rw [setCore_cores_ne _ hjpNext, setCore_cores_ne _ hjp]
  · rw [setCore_cores_ne _ hjp]

private lemma forwardSingleCoreStep_isLeftOrth_self {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ) (k : ℕ) (hk : k < d) (s : TTState d I r) :
    IsLeftOrthCore ((forwardSingleCoreStep hI hrankQR Xbar k hk s).T.cores ⟨k, hk⟩) := by
  dsimp only [forwardSingleCoreStep]
  split_ifs with hnext
  · have hne : (⟨k, hk⟩ : Fin d) ≠ ⟨k + 1, hnext⟩ := fun h ↦ by
      have hv : k = k + 1 := congr_arg Fin.val h
      omega
    rw [setCore_cores_ne _ hne, setCore_cores_self]
    exact isLeftOrthCore_foldLeft3_thinQR (hrankQR ⟨k, hk⟩) _
  · rw [setCore_cores_self]
    exact isLeftOrthCore_foldLeft3_thinQR (hrankQR ⟨k, hk⟩) _

private lemma forwardSingleCoreStep_preserves_right {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ) (k : ℕ) (hk : k < d) (s : TTState d I r) :
    (∀ j : Fin d, k + 1 < j.1 →
      (forwardSingleCoreStep hI hrankQR Xbar k hk s).T.cores j = s.T.cores j) ∧
      (k + 1 < d → (forwardSingleCoreStep hI hrankQR Xbar k hk s).gLast = s.gLast) := by
  refine ⟨fun j hj ↦ ?_, fun hnext ↦ ?_⟩
  · have hjp : j ≠ ⟨k, hk⟩ := fun h ↦ by
      have hv : j.1 = k := congr_arg Fin.val h
      omega
    dsimp only [forwardSingleCoreStep]
    split_ifs with hnext
    · have hjpNext : j ≠ ⟨k + 1, hnext⟩ := fun h ↦ by
        have hv : j.1 = k + 1 := congr_arg Fin.val h
        omega
      rw [setCore_cores_ne _ hjpNext, setCore_cores_ne _ hjp]
    · rw [setCore_cores_ne _ hjp]
  · simp [forwardSingleCoreStep, hnext]

/-- Forward sweep over spatial cores `0, 1, …, k - 1` (Algorithm 1 lines 16–26). -/
noncomputable def forwardSweepAux {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ) :
    (k : ℕ) → k ≤ d → TTState d I r → TTState d I r
  | 0, _, s => s
  | k + 1, hk, s =>
    forwardSingleCoreStep hI hrankQR Xbar k hk
      (forwardSweepAux hI hrankQR Xbar k (Nat.le_of_succ_le hk) s)

private lemma forwardSweepAux_invariants {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hr0 : r 0 = 1) (hI : ∀ p, 0 < I p)
    (hrd : r (Fin.last d) = 1)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ)
    {s : TTState d I r}
    (hright0 : ∀ j : Fin d, 0 < j.1 → IsRightOrthCore (s.T.cores j))
    (hg0 : ∑ β : Fin (r (Fin.last d)), s.gLast β ^ 2 = 1) :
    ∀ (k : ℕ) (hk : k ≤ d),
      let sk := forwardSweepAux hI hrankQR Xbar k hk s
      Matrix.frobeniusNorm (Xbar - sk.reconstruct) ≤ Matrix.frobeniusNorm (Xbar - s.reconstruct) ∧
      (∀ j : Fin d, j.1 < k → IsLeftOrthCore (sk.T.cores j)) ∧
      (∀ j : Fin d, k < j.1 → sk.T.cores j = s.T.cores j) ∧
      (k < d → sk.gLast = s.gLast)
  | 0, hk => ⟨le_rfl, fun j hj ↦ by omega, fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  | k + 1, hk => by
    obtain ⟨hmono_prev, hleft_prev, hright_prev, hg_prev⟩ :=
      forwardSweepAux_invariants hr0 hI hrd hrankQR Xbar hright0 hg0 k (Nat.le_of_succ_le hk)
    let sk := forwardSweepAux hI hrankQR Xbar k (Nat.le_of_succ_le hk) s
    have hA : (prefixUnfoldMat hI sk.T k (Nat.le_of_succ_le hk)).IsOrthonormalCols :=
      isOrthonormalCols_prefixUnfoldMat hr0 hI sk.T k (Nat.le_of_succ_le hk) hleft_prev
    have hB : (suffixUnfoldMatWithLast hI sk.T sk.gLast ⟨k, hk⟩)ᵀ.IsOrthonormalCols := by
      refine isOrthonormalCols_transpose_suffixUnfoldMatWithLast_of_last_one
        hI hrd sk.T ?_ ⟨k, hk⟩ ?_
      · rw [hg_prev hk]
        exact hg0
      · intro j hj
        have hkj : k < j.1 := hj
        rw [hright_prev j hkj]
        exact hright0 j (Nat.lt_of_le_of_lt (Nat.zero_le k) hkj)
    have hstep := frobeniusNorm_sub_forwardSingleCoreStep_le hI hrankQR Xbar k hk sk hA hB
    obtain ⟨hpres_cores, hpres_g⟩ :=
      forwardSingleCoreStep_preserves_right hI hrankQR Xbar k hk sk
    refine ⟨le_trans hstep hmono_prev, fun j hj ↦ ?_, fun j hj ↦ ?_, fun hlt ↦ ?_⟩
    · rw [forwardSweepAux]
      by_cases hjk : j.1 < k
      · rw [forwardSingleCoreStep_cores_lt hI hrankQR Xbar k hk sk hjk]
        exact hleft_prev j hjk
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
        subst hjeq
        exact forwardSingleCoreStep_isLeftOrth_self hI hrankQR Xbar k hk sk
    · rw [forwardSweepAux, hpres_cores j hj, hright_prev j (Nat.lt_of_succ_lt hj)]
    · rw [forwardSweepAux, hpres_g hlt, hg_prev hk]

private lemma forwardSweepAux_isLeftOrth_uncond {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ) (s : TTState d I r) :
    ∀ (k : ℕ) (hk : k ≤ d) (j : Fin d), j.1 < k →
      IsLeftOrthCore ((forwardSweepAux hI hrankQR Xbar k hk s).T.cores j)
  | 0, _, j, hj => by omega
  | k + 1, hk, j, hj => by
    rw [forwardSweepAux]
    by_cases hjk : j.1 < k
    · rw [forwardSingleCoreStep_cores_lt hI hrankQR Xbar k hk _ hjk]
      exact forwardSweepAux_isLeftOrth_uncond hI hrankQR Xbar s k (Nat.le_of_succ_le hk) j hjk
    · have hjeq : j = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      subst hjeq
      exact forwardSingleCoreStep_isLeftOrth_self hI hrankQR Xbar k hk _

/-- **Complete single-step Online TT-ALS update (`\label{alg:online-tt-als}`, lines 4–28)**:
1. Right-orthogonalizes `{G_k}_{k=1}^{n-1}` and `g_n` (`rightOrthogonalizeStep`).
2. Sweeps forward `k = 1, …, n - 1` updating each core and left-orthogonalizing via thin QR
   (`forwardSweepAux`).
3. Updates the final slice weights `g_n[t] ← A_n[t]ᵀ vec(X̄_t)`. -/
noncomputable def onlineTTALSStep {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (hrankLQ : ∀ j : Fin d, 0 < j.1 → r j.castSucc ≤ I j * r j.succ)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (s : TTState d I r) (Xbar : ((p : Fin d) → Fin (I p)) → ℝ) : TTState d I r :=
  let sRight := rightOrthogonalizeStep hrankLQ s
  let sFwd := forwardSweepAux hI hrankQR Xbar d le_rfl sRight
  let An : Matrix ((p : Fin d) → Fin (I p)) (Fin (r (Fin.last d))) ℝ :=
    (prefixUnfoldMat hI sFwd.T d le_rfl).submatrix (prefixIdxNatLastEquiv I).symm id
  { T := sFwd.T
    gLast := lastWeightOptUpdate An Xbar }

/-- Multi-step Online TT-ALS execution over a stream `Xstream : ℕ → ((p : Fin d) → Fin (I p)) → ℝ`
from initial state `s0` (Algorithm 1 lines 1–29). -/
noncomputable def onlineTTALSRun {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (hrankLQ : ∀ j : Fin d, 0 < j.1 → r j.castSucc ≤ I j * r j.succ)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (s0 : TTState d I r) (Xstream : ℕ → ((p : Fin d) → Fin (I p)) → ℝ) :
    ℕ → TTState d I r
  | 0 => s0
  | t + 1 =>
      onlineTTALSStep hI hrankLQ hrankQR
        (onlineTTALSRun hI hrankLQ hrankQR s0 Xstream t) (Xstream (t + 1))

/-- Every spatial core `j : Fin d` produced by `onlineTTALSStep` is left-orthogonal (`L479`). -/
theorem onlineTTALSStep_isLeftOrth {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (hrankLQ : ∀ j : Fin d, 0 < j.1 → r j.castSucc ≤ I j * r j.succ)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    (s : TTState d I r) (Xbar : ((p : Fin d) → Fin (I p)) → ℝ) (j : Fin d) :
    IsLeftOrthCore ((onlineTTALSStep hI hrankLQ hrankQR s Xbar).T.cores j) :=
  forwardSweepAux_isLeftOrth_uncond hI hrankQR Xbar
    (rightOrthogonalizeStep hrankLQ s) d le_rfl j j.2

private lemma isOrthonormalCols_submatrix_iff_alg {m m' n : Type*} [Fintype m] [Fintype m']
    [DecidableEq n] (e : m' ≃ m) (M : Matrix m n ℝ) :
    (M.submatrix e id).IsOrthonormalCols ↔ M.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.isOrthonormalCols_iff]
  constructor <;> intro h <;> ext i j <;> have hij := congr_fun (congr_fun h i) j <;>
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at hij ⊢
  · rwa [e.sum_comp (fun x ↦ M x i * M x j)] at hij
  · rwa [← e.sum_comp (fun x ↦ M x i * M x j)] at hij

/-- **End-to-end single-step monotonicity of Online TT-ALS (`L576–615`)**:
for `0 < d`, `r 0 = 1`, `r (Fin.last d) = 1`, `s.gLast ≠ 0`, and rank feasibility, one full step of
Algorithm 1 never increases the Frobenius reconstruction error on `X̄_t`:
`‖X̄_t - (onlineTTALSStep s X̄_t).reconstruct‖_F ≤ ‖X̄_t - s.reconstruct‖_F`. -/
theorem frobeniusNorm_sub_onlineTTALSStep_le_of_last_one {d : ℕ} {I : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] (hd : 0 < d) (hr0 : r 0 = 1)
    (hrd : r (Fin.last d) = 1) (hI : ∀ p, 0 < I p)
    (hrankLQ : ∀ j : Fin d, 0 < j.1 → r j.castSucc ≤ I j * r j.succ)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    {s : TTState d I r} (hg : s.gLast ≠ 0)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ) :
    Matrix.frobeniusNorm (Xbar - (onlineTTALSStep hI hrankLQ hrankQR s Xbar).reconstruct) ≤
      Matrix.frobeniusNorm (Xbar - s.reconstruct) := by
  let sRight := rightOrthogonalizeStep hrankLQ s
  let sFwd := forwardSweepAux hI hrankQR Xbar d le_rfl sRight
  obtain ⟨hright0, hg0⟩ := rightOrthogonalizeStep_isRightOrth hd hrankLQ hg
  obtain ⟨hfwd_mono, hfwd_left, _, _⟩ :=
    forwardSweepAux_invariants hr0 hI hrd hrankQR Xbar hright0 hg0 d le_rfl
  let An : Matrix ((p : Fin d) → Fin (I p)) (Fin (r (Fin.last d))) ℝ :=
    (prefixUnfoldMat hI sFwd.T d le_rfl).submatrix (prefixIdxNatLastEquiv I).symm id
  have hAn : An.IsOrthonormalCols := by
    rw [isOrthonormalCols_submatrix_iff_alg (prefixIdxNatLastEquiv I).symm]
    exact isOrthonormalCols_prefixUnfoldMat hr0 hI sFwd.T d le_rfl hfwd_left
  have hlast := frobeniusNorm_sub_spatialWithLast_opt_le hI Xbar sFwd.T sFwd.gLast hAn
  calc Matrix.frobeniusNorm (Xbar - (onlineTTALSStep hI hrankLQ hrankQR s Xbar).reconstruct)
      = Matrix.frobeniusNorm (Xbar - spatialWithLast sFwd.T (lastWeightOptUpdate An Xbar)) := rfl
    _ ≤ Matrix.frobeniusNorm (Xbar - sFwd.reconstruct) := hlast
    _ ≤ Matrix.frobeniusNorm (Xbar - sRight.reconstruct) := hfwd_mono
    _ = Matrix.frobeniusNorm (Xbar - s.reconstruct) := by
        rw [rightOrthogonalizeStep_reconstruct]

end ForwardSweepAndAlgorithm

/-! ### 4. Proposition 4.2: Temporal Smoothness Bound (`L606–615`) -/

section TemporalSmoothness

/-- **Proposition 4.2 (Temporal Smoothness Bound, `L606–615`)**:
let `M_{t-1}` be the reconstructed tensor slice at time `t - 1` with approximation error
`E_{t-1} = ‖X̂_{t-1} - M_{t-1}‖_F`. If the slice variation satisfies `‖X̂_t - X̂_{t-1}‖_F ≤ ε`
and the updated reconstruction `M_t` satisfies `E_t = ‖X̂_t - M_t‖_F ≤ ‖X̂_t - M_{t-1}‖_F`, then
`E_t ≤ E_{t-1} + ε`. -/
theorem temporal_smoothness_bound {d : ℕ} {I : Fin d → ℕ}
    (Xprev Xcurr Mprev Mcurr : ((p : Fin d) → Fin (I p)) → ℝ) (eps : ℝ)
    (hvar : Matrix.frobeniusNorm (Xcurr - Xprev) ≤ eps)
    (hmono : Matrix.frobeniusNorm (Xcurr - Mcurr) ≤ Matrix.frobeniusNorm (Xcurr - Mprev)) :
    Matrix.frobeniusNorm (Xcurr - Mcurr) ≤
      Matrix.frobeniusNorm (Xprev - Mprev) + eps := by
  have hsplit : Xcurr - Mprev = (Xcurr - Xprev) + (Xprev - Mprev) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have htri : Matrix.frobeniusNorm (Xcurr - Mprev) ≤
      Matrix.frobeniusNorm (Xcurr - Xprev) + Matrix.frobeniusNorm (Xprev - Mprev) := by
    rw [hsplit]
    exact Matrix.frobeniusNorm_add_le _ _
  linarith

/-- **End-to-end Temporal Smoothness Bound for Online TT-ALS (Proposition 4.2 + Algorithm 1)**:
for any streaming state `sPrev` with `M_{t-1} = sPrev.reconstruct` and `‖X̄_t - X̄_{t-1}‖_F ≤ ε`,
the state `sCurr = onlineTTALSStep sPrev X̄_t` produced by Algorithm 1 satisfies
`‖X̄_t - sCurr.reconstruct‖_F ≤ ‖X̄_{t-1} - sPrev.reconstruct‖_F + ε`. -/
theorem onlineTTALSStep_temporal_smoothness_bound {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hd : 0 < d) (hr0 : r 0 = 1) (hrd : r (Fin.last d) = 1)
    (hI : ∀ p, 0 < I p)
    (hrankLQ : ∀ j : Fin d, 0 < j.1 → r j.castSucc ≤ I j * r j.succ)
    (hrankQR : ∀ j : Fin d, r j.succ ≤ r j.castSucc * I j)
    {sPrev : TTState d I r} (hg : sPrev.gLast ≠ 0)
    (Xprev Xcurr : ((p : Fin d) → Fin (I p)) → ℝ) (eps : ℝ)
    (hvar : Matrix.frobeniusNorm (Xcurr - Xprev) ≤ eps) :
    Matrix.frobeniusNorm
        (Xcurr - (onlineTTALSStep hI hrankLQ hrankQR sPrev Xcurr).reconstruct) ≤
      Matrix.frobeniusNorm (Xprev - sPrev.reconstruct) + eps :=
  temporal_smoothness_bound Xprev Xcurr sPrev.reconstruct
    (onlineTTALSStep hI hrankLQ hrankQR sPrev Xcurr).reconstruct eps hvar
    (frobeniusNorm_sub_onlineTTALSStep_le_of_last_one hd hr0 hrd hI hrankLQ hrankQR hg Xcurr)

end TemporalSmoothness

/-! ### 5. Concrete intended-domain witness (`d = 2`, `I = (2, 2)`, `r = (1, 2, 1)`) -/

section ConcreteWitness

/-- Spatial dimensions `(2, 2)` for the concrete `d = 2` streaming witness. -/
def witnessDims : Fin 2 → ℕ := fun _ ↦ 2

/-- TT rank profile `(1, 2, 1)` for the concrete `d = 2` streaming witness. -/
def witnessRanks : Fin 3 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1

/-- Non-zero left boundary rank instance for `witnessRanks`. -/
instance instNeZeroWitnessRanksZero : NeZero (witnessRanks 0) := ⟨by decide⟩

/-- Non-degenerate initial `2 × 2` TT state with rank profile `(1, 2, 1)` built from
`givensCoreWitness` and nonzero final weight `gLast = ![2]`. -/
noncomputable def witnessInitState : TTState 2 witnessDims witnessRanks where
  T :=
    { cores := fun p ↦ match p with
        | ⟨0, _⟩ => givensCoreWitness
        | ⟨1, _⟩ => fun α i _ ↦ if α.1 = i.1 then 1 else 0 }
  gLast := fun _ ↦ 2

/-- Joint non-vacuity and temporal smoothness witness: `witnessInitState` satisfies all hypotheses
of `onlineTTALSStep_temporal_smoothness_bound` jointly (`0 < 2`, `r 0 = 1`, `r 2 = 1`, `gLast ≠ 0`,
LQ/QR rank feasibility), and `onlineTTALSStep` achieves the temporal smoothness bound on any
`2 × 2` slices `Xprev, Xcurr`. -/
theorem witness_onlineTTALSStep_smoothness
    (Xprev Xcurr : ((p : Fin 2) → Fin (witnessDims p)) → ℝ) (eps : ℝ)
    (hvar : Matrix.frobeniusNorm (Xcurr - Xprev) ≤ eps) :
    have hI : ∀ p : Fin 2, 0 < witnessDims p := fun p ↦ by fin_cases p <;> decide
    have hLQ : ∀ j : Fin 2, 0 < j.1 →
        witnessRanks j.castSucc ≤ witnessDims j * witnessRanks j.succ := by
      intro j hj; fin_cases j <;> simp at hj; decide
    have hQR : ∀ j : Fin 2,
        witnessRanks j.succ ≤ witnessRanks j.castSucc * witnessDims j := by
      intro j; fin_cases j <;> decide
    witnessInitState.gLast ≠ 0 ∧
      Matrix.frobeniusNorm
          (Xcurr - (onlineTTALSStep hI hLQ hQR witnessInitState Xcurr).reconstruct) ≤
        Matrix.frobeniusNorm (Xprev - witnessInitState.reconstruct) + eps := by
  intro hI hLQ hQR
  have hg : witnessInitState.gLast ≠ 0 := by
    intro h
    have h0 : witnessInitState.gLast ⟨0, by decide⟩ = 0 := congr_fun h ⟨0, by decide⟩
    simp [witnessInitState] at h0
  refine ⟨hg, ?_⟩
  exact onlineTTALSStep_temporal_smoothness_bound (by decide) rfl rfl hI hLQ hQR hg Xprev Xcurr
    eps hvar

end ConcreteWitness

end Papers.arxiv_2606_31061
