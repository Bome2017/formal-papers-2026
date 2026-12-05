module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mjalled, Martin Mönnigmann, "Learning
   Control-Affine Reduced-Order Models via Autoencoders", arXiv:2606.05045 (v1),
   https://arxiv.org/abs/2606.05045v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05045.Defs

/-!
# Sequence-Based Control-Affine Latent Dynamics

Extended state-history and input-history representations, block-shift operators, and
sequence-based control-affine reduced-order dynamics (`arXiv:2606.05045v1`), proved under
standard Lean axioms on canonical `EuclideanSpace`, `Matrix`, and `Dynamics.stateRollout`
carriers:

1. **Extended state space and orthogonal block decomposition**: dimension
   `extendedDim H r m = (H + 1) * r + H * m`, block constructor `assembleExtendedState`, block
   projectors `extractStateHistory`, `extractInputHistory`, and `extractCurrentState`,
   linearity, extensionality `ext_extendedState`, norm-squared Pythagoras identity
   `norm_sq_assembleExtendedState`, and trajectory window `extendedStateAt`.
2. **Block-shift and extended control-affine operators**: memory shift blocks
   `stateHistoryShiftMatrix`, `inputHistoryShiftMatrix`, `stateHistoryInsertMatrix`, full
   $3 \times 3$ block-shift matrix `extendedShiftMatrix`, extended drift `extendedDrift`,
   extended input matrix `extendedInputMatrix`, and output selector matrix
   `extendedOutputMatrix`.
3. **Sequence-based control-affine representation**: shifted-memory identity
   `extendedShiftMatrix_toEuclideanLin_assemble`, input-injection identity
   `extendedInputMatrix_toEuclideanLin`, unconditional current-state readout
   `extractCurrentState_extendedStep`, last-input-history readout
   `extractInputHistory_last_extendedStep`, one-step assembled transition
   `extendedControlAffineStep_assemble`, and exact trajectory equivalence and control-affinity
   `prop_seq_based_control_affine`.
4. **Multi-step sequence-based rollout and optional input autoencoder**: extended rollout
   `seqExtendedRollout`, latent output rollout `seqControlAffineRollout`, exact multi-step
   trajectory tracking, and input-encoded rollouts `seqInputAeExtendedRollout` and
   `seqControlAffineInputAeRollout`.

## Main declarations

- `Papers.arxiv_2606_05045.extendedDim`,
  `Papers.arxiv_2606_05045.assembleExtendedState`,
  `Papers.arxiv_2606_05045.extractStateHistory`,
  `Papers.arxiv_2606_05045.extractInputHistory`,
  `Papers.arxiv_2606_05045.extractCurrentState`,
  `Papers.arxiv_2606_05045.norm_sq_assembleExtendedState`,
  `Papers.arxiv_2606_05045.extendedStateAt`.
- `Papers.arxiv_2606_05045.stateHistoryShiftMatrix`,
  `Papers.arxiv_2606_05045.inputHistoryShiftMatrix`,
  `Papers.arxiv_2606_05045.stateHistoryInsertMatrix`,
  `Papers.arxiv_2606_05045.extendedShiftMatrix`,
  `Papers.arxiv_2606_05045.extendedDrift`,
  `Papers.arxiv_2606_05045.extendedInputMatrix`,
  `Papers.arxiv_2606_05045.extendedOutputMatrix`.
- `Papers.arxiv_2606_05045.extendedShiftMatrix_toEuclideanLin_assemble`,
  `Papers.arxiv_2606_05045.extendedInputMatrix_toEuclideanLin`,
  `Papers.arxiv_2606_05045.extractCurrentState_extendedStep`,
  `Papers.arxiv_2606_05045.extractInputHistory_last_extendedStep`,
  `Papers.arxiv_2606_05045.extendedControlAffineStep_assemble`,
  `Papers.arxiv_2606_05045.prop_seq_based_control_affine`.
- `Papers.arxiv_2606_05045.seqExtendedRollout`,
  `Papers.arxiv_2606_05045.seqControlAffineRollout`,
  `Papers.arxiv_2606_05045.seqInputAeExtendedRollout`,
  `Papers.arxiv_2606_05045.seqControlAffineInputAeRollout`.

## Source correspondence

In `Mjalled_ControlAffine_ROM.tex` (`arXiv:2606.05045v1`):
- `\label{sec:seq-based-affine}`, `\label{eq:extended-state}`:
  `extendedDim`, `assembleExtendedState`, `extractStateHistory`, `extractInputHistory`,
  `extractCurrentState`, `norm_sq_assembleExtendedState`, `extendedStateAt`.
- `\label{eq:affine-extended}`, `\label{eq:shifted}`:
  `stateHistoryShiftMatrix`, `inputHistoryShiftMatrix`, `stateHistoryInsertMatrix`,
  `extendedShiftMatrix`, `extendedDrift`, `extendedInputMatrix`, `extendedOutputMatrix`,
  `extendedShiftMatrix_toEuclideanLin_assemble`, `extendedInputMatrix_toEuclideanLin`,
  `extendedControlAffineStep_assemble`, `prop_seq_based_control_affine`.
- `\label{alg:rom-training}`:
  `seqExtendedRollout`, `seqControlAffineRollout`, `seqInputAeExtendedRollout`,
  `seqControlAffineInputAeRollout`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05045

open scoped BigOperators RealInnerProductSpace

/-! ### Extended state dimension, block assembly, and block extraction -/

/-- Dimension $d = (H + 1)r + Hm$ of the extended state vector stacking $H$ past latent states
in $\mathbb{R}^r$, $H$ past control inputs in $\mathbb{R}^m$, and the current latent state in
$\mathbb{R}^r$. -/
abbrev extendedDim (H r m : ℕ) : ℕ := (H + 1) * r + H * m

/-- Explicit formula for `extendedDim`. -/
theorem extendedDim_eq (H r m : ℕ) : extendedDim H r m = (H + 1) * r + H * m := by rfl

private lemma extendedDim_eq_add (H r m : ℕ) :
    extendedDim H r m = H * r + H * m + r := by
  change (H + 1) * r + H * m = H * r + H * m + r; ring

private lemma stateHistIdx_lt_mul {H r : ℕ} (s : Fin H) (i : Fin r) :
    s.1 * r + i.1 < H * r := by
  calc s.1 * r + i.1 < s.1 * r + r := Nat.add_lt_add_left i.2 (s.1 * r)
    _ = (s.1 + 1) * r := (Nat.succ_mul s.1 r).symm
    _ ≤ H * r := Nat.mul_le_mul_right r s.2

/-- Index bound placing the `i`-th coordinate of the `s`-th state-history block inside
`extendedDim H r m`. -/
lemma stateHistIdx_lt {H r m : ℕ} (s : Fin H) (i : Fin r) :
    s.1 * r + i.1 < extendedDim H r m := by
  have := stateHistIdx_lt_mul s i; have := extendedDim_eq_add H r m; omega

private lemma inputHistIdx_lt_add {H r m : ℕ} (s : Fin H) (j : Fin m) :
    H * r + (s.1 * m + j.1) < H * r + H * m := by
  have := stateHistIdx_lt_mul s j; omega

/-- Index bound placing the `j`-th coordinate of the `s`-th input-history block inside
`extendedDim H r m`. -/
lemma inputHistIdx_lt {H r m : ℕ} (s : Fin H) (j : Fin m) :
    H * r + (s.1 * m + j.1) < extendedDim H r m := by
  have := inputHistIdx_lt_add (r := r) s j; have := extendedDim_eq_add H r m; omega

/-- Index bound placing the `i`-th coordinate of the current-state block inside
`extendedDim H r m`. -/
lemma curStateIdx_lt {H r m : ℕ} (i : Fin r) :
    H * r + H * m + i.1 < extendedDim H r m := by
  have := extendedDim_eq_add H r m; omega

private lemma mul_add_div_eq {k n : ℕ} (i : Fin n) : (k * n + i.1) / n = k := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt i.2),
    Nat.div_eq_of_lt i.2, zero_add]

private lemma mul_add_mod_eq {k n : ℕ} (i : Fin n) : (k * n + i.1) % n = i.1 := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]

private lemma mul_div_add_mod_eq (a n : ℕ) : (a / n) * n + a % n = a := by
  rw [Nat.mul_comm]; exact Nat.div_add_mod a n

private lemma block_coord_eq {H d : ℕ} (v : Fin H → EuclideanSpace ℝ (Fin d))
    {a b : ℕ} (ha : a < H) (hb : b < d) {s : Fin H} {j : Fin d}
    (hs : a = s.1) (hj : b = j.1) : v ⟨a, ha⟩ ⟨b, hb⟩ = v s j := by
  rw [show (⟨a, ha⟩ : Fin H) = s from Fin.ext hs, show (⟨b, hb⟩ : Fin d) = j from Fin.ext hj]

private lemma vec_coord_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    {a : ℕ} (ha : a < d) {i : Fin d} (hi : a = i.1) : v ⟨a, ha⟩ = v i := by
  rw [show (⟨a, ha⟩ : Fin d) = i from Fin.ext hi]

/-- Extended state vector $\boldsymbol{\xi} \in \mathbb{R}^{(H+1)r + Hm}$ formed by
concatenating $H$ latent state-history vectors `zHist`, $H$ control input-history vectors
`uHist`, and the current latent state `zCur`. -/
def assembleExtendedState {H r m : ℕ}
    (zHist : Fin H → EuclideanSpace ℝ (Fin r)) (uHist : Fin H → EuclideanSpace ℝ (Fin m))
    (zCur : EuclideanSpace ℝ (Fin r)) : EuclideanSpace ℝ (Fin (extendedDim H r m)) :=
  WithLp.toLp 2 fun idx : Fin (extendedDim H r m) ↦
    if h1 : idx.1 < H * r then
      have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at h1
      zHist ⟨idx.1 / r, (Nat.div_lt_iff_lt_mul hr).mpr h1⟩ ⟨idx.1 % r, Nat.mod_lt _ hr⟩
    else if h2 : idx.1 < H * r + H * m then
      have hsub : idx.1 - H * r < H * m := by omega
      have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hsub
      uHist ⟨(idx.1 - H * r) / m, (Nat.div_lt_iff_lt_mul hm).mpr hsub⟩
        ⟨(idx.1 - H * r) % m, Nat.mod_lt _ hm⟩
    else
      zCur ⟨idx.1 - (H * r + H * m), by
        have hd : extendedDim H r m = H * r + H * m + r := by
          change (H + 1) * r + H * m = _; ring
        omega⟩

/-- Coordinatewise definition of `assembleExtendedState`. -/
theorem assembleExtendedState_def {H r m : ℕ}
    (zHist : Fin H → EuclideanSpace ℝ (Fin r)) (uHist : Fin H → EuclideanSpace ℝ (Fin m))
    (zCur : EuclideanSpace ℝ (Fin r)) :
    assembleExtendedState zHist uHist zCur =
      WithLp.toLp 2 fun idx : Fin (extendedDim H r m) ↦
        if h1 : idx.1 < H * r then
          have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at h1
          zHist ⟨idx.1 / r, (Nat.div_lt_iff_lt_mul hr).mpr h1⟩ ⟨idx.1 % r, Nat.mod_lt _ hr⟩
        else if h2 : idx.1 < H * r + H * m then
          have hsub : idx.1 - H * r < H * m := by omega
          have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hsub
          uHist ⟨(idx.1 - H * r) / m, (Nat.div_lt_iff_lt_mul hm).mpr hsub⟩
            ⟨(idx.1 - H * r) % m, Nat.mod_lt _ hm⟩
        else
          zCur ⟨idx.1 - (H * r + H * m), by
            have hd : extendedDim H r m = H * r + H * m + r := by
              change (H + 1) * r + H * m = _; ring
            omega⟩ := by rfl

/-- Extracts the `s`-th latent state-history block in $\mathbb{R}^r$ from `ξ`. -/
def extractStateHistory (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (s : Fin H) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i ↦ ξ ⟨s.1 * r + i.1, stateHistIdx_lt s i⟩

/-- Unapplied definition of `extractStateHistory`. -/
theorem extractStateHistory_def (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extractStateHistory H ξ =
      fun s ↦ WithLp.toLp 2 fun i ↦ ξ ⟨s.1 * r + i.1, stateHistIdx_lt s i⟩ := by rfl

/-- Coordinatewise evaluation of `extractStateHistory`. -/
@[simp, grind =]
theorem extractStateHistory_apply (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (s : Fin H) (i : Fin r) :
    extractStateHistory H ξ s i = ξ ⟨s.1 * r + i.1, stateHistIdx_lt s i⟩ := by rfl

/-- Extracts the `s`-th control input-history block in $\mathbb{R}^m$ from `ξ`. -/
def extractInputHistory (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (s : Fin H) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ ξ ⟨H * r + (s.1 * m + j.1), inputHistIdx_lt s j⟩

/-- Unapplied definition of `extractInputHistory`. -/
theorem extractInputHistory_def (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extractInputHistory H ξ =
      fun s ↦ WithLp.toLp 2 fun j ↦ ξ ⟨H * r + (s.1 * m + j.1), inputHistIdx_lt s j⟩ := by rfl

/-- Coordinatewise evaluation of `extractInputHistory`. -/
@[simp, grind =]
theorem extractInputHistory_apply (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (s : Fin H) (j : Fin m) :
    extractInputHistory H ξ s j = ξ ⟨H * r + (s.1 * m + j.1), inputHistIdx_lt s j⟩ := by rfl

/-- Extracts the current latent state block in $\mathbb{R}^r$ (last $r$ coordinates) of `ξ`. -/
def extractCurrentState (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i ↦ ξ ⟨H * r + H * m + i.1, curStateIdx_lt i⟩

/-- Unapplied definition of `extractCurrentState`. -/
theorem extractCurrentState_def (H : ℕ) {r m : ℕ} :
    extractCurrentState (H := H) (r := r) (m := m) =
      fun ξ ↦ WithLp.toLp 2 fun i ↦ ξ ⟨H * r + H * m + i.1, curStateIdx_lt i⟩ := by rfl

/-- Coordinatewise evaluation of `extractCurrentState`. -/
@[simp, grind =]
theorem extractCurrentState_apply (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (i : Fin r) :
    extractCurrentState H ξ i = ξ ⟨H * r + H * m + i.1, curStateIdx_lt i⟩ := by rfl

/-- Extracting state-history block `s` from `assembleExtendedState` recovers `zHist s`. -/
@[simp, grind =]
theorem extractStateHistory_assembleExtendedState {H r m : ℕ}
    (zHist : Fin H → EuclideanSpace ℝ (Fin r)) (uHist : Fin H → EuclideanSpace ℝ (Fin m))
    (zCur : EuclideanSpace ℝ (Fin r)) (s : Fin H) :
    extractStateHistory H (assembleExtendedState zHist uHist zCur) s = zHist s := by
  ext i
  rw [extractStateHistory_apply, assembleExtendedState_def]
  have h1 : s.1 * r + i.1 < H * r := stateHistIdx_lt_mul s i
  change (if h1' : s.1 * r + i.1 < H * r then _ else _) = zHist s i
  split_ifs
  exact block_coord_eq zHist _ _ (mul_add_div_eq i) (mul_add_mod_eq i)

/-- Extracting input-history block `s` from `assembleExtendedState` recovers `uHist s`. -/
@[simp, grind =]
theorem extractInputHistory_assembleExtendedState {H r m : ℕ}
    (zHist : Fin H → EuclideanSpace ℝ (Fin r)) (uHist : Fin H → EuclideanSpace ℝ (Fin m))
    (zCur : EuclideanSpace ℝ (Fin r)) (s : Fin H) :
    extractInputHistory H (assembleExtendedState zHist uHist zCur) s = uHist s := by
  ext j
  rw [extractInputHistory_apply, assembleExtendedState_def]
  have hnot1 : ¬ H * r + (s.1 * m + j.1) < H * r := by omega
  have h2 : H * r + (s.1 * m + j.1) < H * r + H * m := inputHistIdx_lt_add s j
  change (if h1' : H * r + (s.1 * m + j.1) < H * r then _
    else if h2' : H * r + (s.1 * m + j.1) < H * r + H * m then _ else _) = uHist s j
  split_ifs
  have hsub : H * r + (s.1 * m + j.1) - H * r = s.1 * m + j.1 := by omega
  apply block_coord_eq uHist
  · dsimp only; rw [hsub, mul_add_div_eq j]
  · dsimp only; rw [hsub, mul_add_mod_eq j]

/-- Extracting the current-state block from `assembleExtendedState` recovers `zCur`. -/
@[simp, grind =]
theorem extractCurrentState_assembleExtendedState {H r m : ℕ}
    (zHist : Fin H → EuclideanSpace ℝ (Fin r)) (uHist : Fin H → EuclideanSpace ℝ (Fin m))
    (zCur : EuclideanSpace ℝ (Fin r)) :
    extractCurrentState H (assembleExtendedState zHist uHist zCur) = zCur := by
  ext i
  rw [extractCurrentState_apply, assembleExtendedState_def]
  have hnot1 : ¬ H * r + H * m + i.1 < H * r := by omega
  have hnot2 : ¬ H * r + H * m + i.1 < H * r + H * m := by omega
  change (if h1' : H * r + H * m + i.1 < H * r then _
    else if h2' : H * r + H * m + i.1 < H * r + H * m then _ else _) = zCur i
  split_ifs
  apply vec_coord_eq zCur; dsimp only; omega

/-- Reassembling the extracted state history, input history, and current state gives `ξ`. -/
@[simp]
theorem assembleExtendedState_extract (H : ℕ) {r m : ℕ}
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    assembleExtendedState (extractStateHistory H ξ) (extractInputHistory H ξ)
      (extractCurrentState H ξ) = ξ := by
  ext idx
  rw [assembleExtendedState_def]
  change (if h1 : idx.1 < H * r then _ else if h2 : idx.1 < H * r + H * m then _ else _) = ξ idx
  split_ifs with h1 h2
  · rw [extractStateHistory_apply]; exact vec_coord_eq ξ _ (mul_div_add_mod_eq idx.1 r)
  · rw [extractInputHistory_apply]; apply vec_coord_eq ξ; dsimp only
    have := mul_div_add_mod_eq (idx.1 - H * r) m; omega
  · rw [extractCurrentState_apply]; apply vec_coord_eq ξ; dsimp only; omega

/-- Two extended state vectors are equal if and only if all three extracted blocks coincide. -/
theorem ext_extendedState (H : ℕ) {r m : ℕ}
    {ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (extendedDim H r m))} :
    ξ₁ = ξ₂ ↔
      extractStateHistory H ξ₁ = extractStateHistory H ξ₂ ∧
        extractInputHistory H ξ₁ = extractInputHistory H ξ₂ ∧
        extractCurrentState H ξ₁ = extractCurrentState H ξ₂ := by
  refine ⟨fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  rw [← assembleExtendedState_extract H ξ₁, ← assembleExtendedState_extract H ξ₂, h1, h2, h3]

/-- Extracting state history from `0` gives `0`. -/
@[simp]
theorem extractStateHistory_zero (H : ℕ) {r m : ℕ} :
    extractStateHistory H (0 : EuclideanSpace ℝ (Fin (extendedDim H r m))) = 0 := by
  ext s i; simp [extractStateHistory_apply]

/-- Extracting input history from `0` gives `0`. -/
@[simp]
theorem extractInputHistory_zero (H : ℕ) {r m : ℕ} :
    extractInputHistory H (0 : EuclideanSpace ℝ (Fin (extendedDim H r m))) = 0 := by
  ext s j; simp [extractInputHistory_apply]

/-- Extracting the current state from `0` gives `0`. -/
@[simp]
theorem extractCurrentState_zero (H : ℕ) {r m : ℕ} :
    extractCurrentState H (0 : EuclideanSpace ℝ (Fin (extendedDim H r m))) = 0 := by
  ext i; simp [extractCurrentState_apply]

/-- `extractStateHistory` preserves addition. -/
@[simp]
theorem extractStateHistory_add (H : ℕ) {r m : ℕ}
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (s : Fin H) :
    extractStateHistory H (ξ₁ + ξ₂) s =
      extractStateHistory H ξ₁ s + extractStateHistory H ξ₂ s := by
  ext i; simp [extractStateHistory_apply]

/-- `extractInputHistory` preserves addition. -/
@[simp]
theorem extractInputHistory_add (H : ℕ) {r m : ℕ}
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (s : Fin H) :
    extractInputHistory H (ξ₁ + ξ₂) s =
      extractInputHistory H ξ₁ s + extractInputHistory H ξ₂ s := by
  ext j; simp [extractInputHistory_apply]

/-- `extractCurrentState` preserves addition. -/
@[simp]
theorem extractCurrentState_add (H : ℕ) {r m : ℕ}
    (ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extractCurrentState H (ξ₁ + ξ₂) =
      extractCurrentState H ξ₁ + extractCurrentState H ξ₂ := by
  ext i; simp [extractCurrentState_apply]

/-- `extractStateHistory` commutes with scalar multiplication. -/
@[simp]
theorem extractStateHistory_smul (H : ℕ) {r m : ℕ} (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (s : Fin H) :
    extractStateHistory H (c • ξ) s = c • extractStateHistory H ξ s := by
  ext i; simp [extractStateHistory_apply]

/-- `extractInputHistory` commutes with scalar multiplication. -/
@[simp]
theorem extractInputHistory_smul (H : ℕ) {r m : ℕ} (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (s : Fin H) :
    extractInputHistory H (c • ξ) s = c • extractInputHistory H ξ s := by
  ext j; simp [extractInputHistory_apply]

/-- `extractCurrentState` commutes with scalar multiplication. -/
@[simp]
theorem extractCurrentState_smul (H : ℕ) {r m : ℕ} (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extractCurrentState H (c • ξ) = c • extractCurrentState H ξ := by
  ext i; simp [extractCurrentState_apply]

/-- Assembling all-zero history and current-state blocks yields `0`. -/
@[simp]
theorem assembleExtendedState_zero {H r m : ℕ} :
    assembleExtendedState (0 : Fin H → EuclideanSpace ℝ (Fin r))
      (0 : Fin H → EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin r)) = 0 := by
  rw [ext_extendedState H]
  exact ⟨by ext s i; simp, by ext s j; simp, by ext i; simp⟩

/-- Componentwise additivity of `assembleExtendedState`. -/
theorem assembleExtendedState_add {H r m : ℕ}
    (zHist₁ zHist₂ : Fin H → EuclideanSpace ℝ (Fin r))
    (uHist₁ uHist₂ : Fin H → EuclideanSpace ℝ (Fin m))
    (zCur₁ zCur₂ : EuclideanSpace ℝ (Fin r)) :
    assembleExtendedState (zHist₁ + zHist₂) (uHist₁ + uHist₂) (zCur₁ + zCur₂) =
      assembleExtendedState zHist₁ uHist₁ zCur₁ +
        assembleExtendedState zHist₂ uHist₂ zCur₂ := by
  rw [ext_extendedState H]
  exact ⟨by ext s i; simp, by ext s j; simp, by ext i; simp⟩

/-- Componentwise scalar homogeneity of `assembleExtendedState`. -/
theorem assembleExtendedState_smul {H r m : ℕ} (c : ℝ)
    (zHist : Fin H → EuclideanSpace ℝ (Fin r)) (uHist : Fin H → EuclideanSpace ℝ (Fin m))
    (zCur : EuclideanSpace ℝ (Fin r)) :
    assembleExtendedState (c • zHist) (c • uHist) (c • zCur) =
      c • assembleExtendedState zHist uHist zCur := by
  rw [ext_extendedState H]
  exact ⟨by ext s i; simp, by ext s j; simp, by ext i; simp⟩

private def extendedIdxEquiv (H r m : ℕ) :
    ((Fin H × Fin r) ⊕ (Fin H × Fin m)) ⊕ Fin r ≃ Fin (extendedDim H r m) where
  toFun
    | .inl (.inl (s, i)) => ⟨s.1 * r + i.1, stateHistIdx_lt s i⟩
    | .inl (.inr (s, j)) => ⟨H * r + (s.1 * m + j.1), inputHistIdx_lt s j⟩
    | .inr i => ⟨H * r + H * m + i.1, curStateIdx_lt i⟩
  invFun idx :=
    if h1 : idx.1 < H * r then
      have hr : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by simp [hr0] at h1
      .inl (.inl (⟨idx.1 / r, (Nat.div_lt_iff_lt_mul hr).mpr h1⟩,
        ⟨idx.1 % r, Nat.mod_lt _ hr⟩))
    else if h2 : idx.1 < H * r + H * m then
      have hsub : idx.1 - H * r < H * m := by omega
      have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hsub
      .inl (.inr (⟨(idx.1 - H * r) / m, (Nat.div_lt_iff_lt_mul hm).mpr hsub⟩,
        ⟨(idx.1 - H * r) % m, Nat.mod_lt _ hm⟩))
    else
      .inr ⟨idx.1 - (H * r + H * m), by have := extendedDim_eq_add H r m; omega⟩
  left_inv x := by
    rcases x with (⟨s, i⟩ | ⟨s, j⟩) | i
    · have h1 : s.1 * r + i.1 < H * r := stateHistIdx_lt_mul s i
      dsimp only; split_ifs; congr 2
      exact Prod.ext (Fin.ext (mul_add_div_eq i)) (Fin.ext (mul_add_mod_eq i))
    · have hnot1 : ¬ H * r + (s.1 * m + j.1) < H * r := by omega
      have h2 : H * r + (s.1 * m + j.1) < H * r + H * m := inputHistIdx_lt_add s j
      dsimp only; split_ifs
      have hsub : H * r + (s.1 * m + j.1) - H * r = s.1 * m + j.1 := by omega
      congr 2
      exact Prod.ext (Fin.ext (by dsimp only; rw [hsub, mul_add_div_eq j]))
        (Fin.ext (by dsimp only; rw [hsub, mul_add_mod_eq j]))
    · have hnot1 : ¬ H * r + H * m + i.1 < H * r := by omega
      have hnot2 : ¬ H * r + H * m + i.1 < H * r + H * m := by omega
      dsimp only; split_ifs; congr 1; apply Fin.ext; dsimp only; omega
  right_inv idx := by
    dsimp only; split_ifs with h1 h2
    · exact Fin.ext (mul_div_add_mod_eq idx.1 r)
    · apply Fin.ext
      change H * r + (((idx.1 - H * r) / m) * m + (idx.1 - H * r) % m) = idx.1
      have := mul_div_add_mod_eq (idx.1 - H * r) m; omega
    · apply Fin.ext; change H * r + H * m + (idx.1 - (H * r + H * m)) = idx.1; omega

/-- Isometric orthogonal block decomposition of the squared Euclidean norm on the extended
state space. -/
theorem norm_sq_assembleExtendedState {H r m : ℕ}
    (zHist : Fin H → EuclideanSpace ℝ (Fin r)) (uHist : Fin H → EuclideanSpace ℝ (Fin m))
    (zCur : EuclideanSpace ℝ (Fin r)) :
    ‖assembleExtendedState zHist uHist zCur‖ ^ 2 =
      (∑ s : Fin H, ‖zHist s‖ ^ 2) + (∑ s : Fin H, ‖uHist s‖ ^ 2) + ‖zCur‖ ^ 2 := by
  set ξ := assembleExtendedState zHist uHist zCur with hξ
  rw [EuclideanSpace.norm_sq_eq, ← (extendedIdxEquiv H r m).sum_comp,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h := congrArg (· i) (extractStateHistory_assembleExtendedState zHist uHist zCur s)
      rw [← hξ, extractStateHistory_apply] at h
      change ‖ξ ⟨s.1 * r + i.1, stateHistIdx_lt s i⟩‖ ^ 2 = ‖zHist s i‖ ^ 2; rw [h]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h := congrArg (· j) (extractInputHistory_assembleExtendedState zHist uHist zCur s)
      rw [← hξ, extractInputHistory_apply] at h
      change ‖ξ ⟨H * r + (s.1 * m + j.1), inputHistIdx_lt s j⟩‖ ^ 2 = ‖uHist s j‖ ^ 2; rw [h]
  · rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := congrArg (· i)
      (extractCurrentState_assembleExtendedState (H := H) zHist uHist zCur)
    rw [← hξ, extractCurrentState_apply] at h
    change ‖ξ ⟨H * r + H * m + i.1, curStateIdx_lt i⟩‖ ^ 2 = ‖zCur i‖ ^ 2; rw [h]

/-- Extended state vector $\boldsymbol{\xi}_k$ assembled from trajectories `z` and `u` over the
window `k - H, ..., k - 1` together with current state `z k`. -/
def extendedStateAt (H : ℕ) {r m : ℕ}
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    EuclideanSpace ℝ (Fin (extendedDim H r m)) :=
  assembleExtendedState (fun s ↦ z (k - H + s.1)) (fun s ↦ u (k - H + s.1)) (z k)

/-- Explicit formula for `extendedStateAt`. -/
theorem extendedStateAt_def (H : ℕ) {r m : ℕ}
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    extendedStateAt H z u k =
      assembleExtendedState (fun s ↦ z (k - H + s.1)) (fun s ↦ u (k - H + s.1)) (z k) := by rfl

/-- State-history extraction from `extendedStateAt` returns `z (k - H + s.1)`. -/
@[simp, grind =]
theorem extractStateHistory_extendedStateAt (H : ℕ) {r m : ℕ}
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (k : ℕ) (s : Fin H) :
    extractStateHistory H (extendedStateAt H z u k) s = z (k - H + s.1) := by
  rw [extendedStateAt_def, extractStateHistory_assembleExtendedState]

/-- Input-history extraction from `extendedStateAt` returns `u (k - H + s.1)`. -/
@[simp, grind =]
theorem extractInputHistory_extendedStateAt (H : ℕ) {r m : ℕ}
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (k : ℕ) (s : Fin H) :
    extractInputHistory H (extendedStateAt H z u k) s = u (k - H + s.1) := by
  rw [extendedStateAt_def, extractInputHistory_assembleExtendedState]

/-- Current-state extraction from `extendedStateAt` returns `z k`. -/
@[simp, grind =]
theorem extractCurrentState_extendedStateAt (H : ℕ) {r m : ℕ}
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    extractCurrentState H (extendedStateAt H z u k) = z k := by
  rw [extendedStateAt_def, extractCurrentState_assembleExtendedState]

/-! ### Block-shift matrices and extended control-affine operators -/

/-- Block upper-shift matrix $\mathbf{S}_z \in \mathbb{R}^{Hr \times Hr}$ placing $r \times r$
identity blocks on the first block superdiagonal. -/
def stateHistoryShiftMatrix (H r : ℕ) : Matrix (Fin (H * r)) (Fin (H * r)) ℝ :=
  Matrix.of fun p q ↦ if p.1 / r + 1 = q.1 / r ∧ p.1 % r = q.1 % r then 1 else 0

/-- Definition of `stateHistoryShiftMatrix`. -/
theorem stateHistoryShiftMatrix_def (H r : ℕ) :
    stateHistoryShiftMatrix H r =
      Matrix.of fun p q ↦ if p.1 / r + 1 = q.1 / r ∧ p.1 % r = q.1 % r then 1 else 0 := by rfl

/-- Entrywise evaluation of `stateHistoryShiftMatrix`. -/
@[simp, grind =]
theorem stateHistoryShiftMatrix_apply (H r : ℕ) (p q : Fin (H * r)) :
    stateHistoryShiftMatrix H r p q =
      if p.1 / r + 1 = q.1 / r ∧ p.1 % r = q.1 % r then 1 else 0 := by rfl

/-- Block upper-shift matrix $\mathbf{S}_u \in \mathbb{R}^{Hm \times Hm}$ placing $m \times m$
identity blocks on the first block superdiagonal. -/
def inputHistoryShiftMatrix (H m : ℕ) : Matrix (Fin (H * m)) (Fin (H * m)) ℝ :=
  Matrix.of fun p q ↦ if p.1 / m + 1 = q.1 / m ∧ p.1 % m = q.1 % m then 1 else 0

/-- Definition of `inputHistoryShiftMatrix`. -/
theorem inputHistoryShiftMatrix_def (H m : ℕ) :
    inputHistoryShiftMatrix H m =
      Matrix.of fun p q ↦ if p.1 / m + 1 = q.1 / m ∧ p.1 % m = q.1 % m then 1 else 0 := by rfl

/-- Entrywise evaluation of `inputHistoryShiftMatrix`. -/
@[simp, grind =]
theorem inputHistoryShiftMatrix_apply (H m : ℕ) (p q : Fin (H * m)) :
    inputHistoryShiftMatrix H m p q =
      if p.1 / m + 1 = q.1 / m ∧ p.1 % m = q.1 % m then 1 else 0 := by rfl

/-- Block insertion matrix $\mathbf{E}_z \in \mathbb{R}^{Hr \times r}$ placing $\mathbf{I}_r$ in
its bottom block row to move the current latent state into the state-history buffer. -/
def stateHistoryInsertMatrix (H r : ℕ) : Matrix (Fin (H * r)) (Fin r) ℝ :=
  Matrix.of fun p j ↦ if p.1 / r + 1 = H ∧ p.1 % r = j.1 then 1 else 0

/-- Definition of `stateHistoryInsertMatrix`. -/
theorem stateHistoryInsertMatrix_def (H r : ℕ) :
    stateHistoryInsertMatrix H r =
      Matrix.of fun p j ↦ if p.1 / r + 1 = H ∧ p.1 % r = j.1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `stateHistoryInsertMatrix`. -/
@[simp, grind =]
theorem stateHistoryInsertMatrix_apply (H r : ℕ) (p : Fin (H * r)) (j : Fin r) :
    stateHistoryInsertMatrix H r p j =
      if p.1 / r + 1 = H ∧ p.1 % r = j.1 then 1 else 0 := by rfl

/-- Extended $3 \times 3$ block-shift matrix $\mathbf{S} \in \mathbb{R}^{d \times d}$ advancing
the latent state-history and control input-history buffers by one discrete step. -/
def extendedShiftMatrix (H r m : ℕ) :
    Matrix (Fin (extendedDim H r m)) (Fin (extendedDim H r m)) ℝ :=
  Matrix.of fun p q ↦
    if hp1 : p.1 < H * r then
      if hq1 : q.1 < H * r then stateHistoryShiftMatrix H r ⟨p.1, hp1⟩ ⟨q.1, hq1⟩
      else if hq2 : q.1 < H * r + H * m then 0
      else stateHistoryInsertMatrix H r ⟨p.1, hp1⟩
        ⟨q.1 - (H * r + H * m), by
          have hd : extendedDim H r m = H * r + H * m + r := by
            change (H + 1) * r + H * m = _; ring
          omega⟩
    else if hp2 : p.1 < H * r + H * m then
      if hq1 : q.1 < H * r then 0
      else if hq2 : q.1 < H * r + H * m then
        inputHistoryShiftMatrix H m ⟨p.1 - H * r, by omega⟩ ⟨q.1 - H * r, by omega⟩
      else 0
    else 0

/-- Definition of `extendedShiftMatrix`. -/
theorem extendedShiftMatrix_def (H r m : ℕ) :
    extendedShiftMatrix H r m =
      Matrix.of fun p q ↦
        if hp1 : p.1 < H * r then
          if hq1 : q.1 < H * r then stateHistoryShiftMatrix H r ⟨p.1, hp1⟩ ⟨q.1, hq1⟩
          else if hq2 : q.1 < H * r + H * m then 0
          else stateHistoryInsertMatrix H r ⟨p.1, hp1⟩
            ⟨q.1 - (H * r + H * m), by
              have hd : extendedDim H r m = H * r + H * m + r := by
                change (H + 1) * r + H * m = _; ring
              omega⟩
        else if hp2 : p.1 < H * r + H * m then
          if hq1 : q.1 < H * r then 0
          else if hq2 : q.1 < H * r + H * m then
            inputHistoryShiftMatrix H m ⟨p.1 - H * r, by omega⟩ ⟨q.1 - H * r, by omega⟩
          else 0
        else 0 := by rfl

/-- Every entry in the bottom $r$ rows of `extendedShiftMatrix` vanishes. -/
theorem extendedShiftMatrix_apply_of_curState {H r m : ℕ}
    (p q : Fin (extendedDim H r m)) (hp : H * r + H * m ≤ p.1) :
    extendedShiftMatrix H r m p q = 0 := by
  rw [extendedShiftMatrix_def]
  have h1 : ¬ p.1 < H * r := by omega
  have h2 : ¬ p.1 < H * r + H * m := by omega
  change (if hp1 : p.1 < H * r then _ else if hp2 : p.1 < H * r + H * m then _ else 0) = 0
  simp only [h1, h2, ↓reduceDIte]

/-- Extended drift operator
$\boldsymbol{\alpha}(\boldsymbol{\xi}) = \mathbf{S}\boldsymbol{\xi}
+ [0, 0, \widetilde{\mathbf{a}}(\boldsymbol{\xi})]^T$
combining linear memory shifting with the nonlinear latent drift `aTilde`. -/
noncomputable def extendedDrift (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    EuclideanSpace ℝ (Fin (extendedDim H r m)) :=
  (extendedShiftMatrix H r m).toEuclideanLin ξ + assembleExtendedState 0 0 (aTilde ξ)

/-- Unapplied definition of `extendedDrift`. -/
theorem extendedDrift_def (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r)) :
    extendedDrift H aTilde =
      fun ξ ↦ (extendedShiftMatrix H r m).toEuclideanLin ξ +
        assembleExtendedState 0 0 (aTilde ξ) := by rfl

/-- Pointwise formula for `extendedDrift`. -/
theorem extendedDrift_apply (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extendedDrift H aTilde ξ =
      (extendedShiftMatrix H r m).toEuclideanLin ξ +
        assembleExtendedState 0 0 (aTilde ξ) := by rfl

/-- Extended state-dependent input matrix
$\boldsymbol{\beta}(\boldsymbol{\xi}) \in \mathbb{R}^{d \times m}$ inserting the current input
into the final input-history slot via $\mathbf{I}_m$ and applying
$\widetilde{\mathbf{B}}(\boldsymbol{\xi})$ on the current-state block. -/
def extendedInputMatrix (H : ℕ) {r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    Matrix (Fin (extendedDim H r m)) (Fin m) ℝ :=
  Matrix.of fun p j ↦
    if hp1 : p.1 < H * r then 0
    else if hp2 : p.1 < H * r + (H - 1) * m then 0
    else if hp3 : p.1 < H * r + H * m then
      (1 : Matrix (Fin m) (Fin m) ℝ)
        ⟨p.1 - (H * r + (H - 1) * m), by
          rcases Nat.eq_zero_or_pos H with rfl | hH
          · simp at hp3
          · have hm : (H - 1) * m + m = H * m := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hH]
            omega⟩ j
    else
      BTilde ξ ⟨p.1 - (H * r + H * m), by
        have hd : extendedDim H r m = H * r + H * m + r := by
          change (H + 1) * r + H * m = _; ring
        omega⟩ j

/-- Definition of `extendedInputMatrix`. -/
theorem extendedInputMatrix_def (H : ℕ) {r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extendedInputMatrix H BTilde ξ =
      Matrix.of fun p j ↦
        if hp1 : p.1 < H * r then 0
        else if hp2 : p.1 < H * r + (H - 1) * m then 0
        else if hp3 : p.1 < H * r + H * m then
          (1 : Matrix (Fin m) (Fin m) ℝ)
            ⟨p.1 - (H * r + (H - 1) * m), by
              rcases Nat.eq_zero_or_pos H with rfl | hH
              · simp at hp3
              · have hm : (H - 1) * m + m = H * m := by
                  rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hH]
                omega⟩ j
        else
          BTilde ξ ⟨p.1 - (H * r + H * m), by
            have hd : extendedDim H r m = H * r + H * m + r := by
              change (H + 1) * r + H * m = _; ring
            omega⟩ j := by rfl

/-- `extendedInputMatrix` vanishes on the state-history block `p.1 < H * r`. -/
theorem extendedInputMatrix_apply_of_lt_state {H r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m)))
    (p : Fin (extendedDim H r m)) (j : Fin m) (hp : p.1 < H * r) :
    extendedInputMatrix H BTilde ξ p j = 0 := by
  rw [extendedInputMatrix_def]
  change (if hp1 : p.1 < H * r then 0 else _) = 0
  simp only [hp, ↓reduceDIte]

/-- `extendedInputMatrix` vanishes on the first `H - 1` input-history blocks. -/
theorem extendedInputMatrix_apply_of_lt_earlyInput {H r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m)))
    (p : Fin (extendedDim H r m)) (j : Fin m)
    (hp1 : H * r ≤ p.1) (hp2 : p.1 < H * r + (H - 1) * m) :
    extendedInputMatrix H BTilde ξ p j = 0 := by
  rw [extendedInputMatrix_def]
  have hn1 : ¬ p.1 < H * r := by omega
  change (if h1 : p.1 < H * r then 0 else if h2 : p.1 < H * r + (H - 1) * m then 0 else _) = 0
  simp only [hn1, hp2, ↓reduceDIte]

/-- `extendedInputMatrix` equals $\mathbf{I}_m$ on the final input-history block
`H * r + (H - 1) * m ≤ p.1 < H * r + H * m`. -/
theorem extendedInputMatrix_apply_of_lastInput {H r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m)))
    (p : Fin (extendedDim H r m)) (j : Fin m)
    (hp1 : H * r + (H - 1) * m ≤ p.1) (hp2 : p.1 < H * r + H * m)
    (hi : p.1 - (H * r + (H - 1) * m) < m) :
    extendedInputMatrix H BTilde ξ p j =
      (1 : Matrix (Fin m) (Fin m) ℝ) ⟨p.1 - (H * r + (H - 1) * m), hi⟩ j := by
  rw [extendedInputMatrix_def]
  have hn1 : ¬ p.1 < H * r := by omega
  have hn2 : ¬ p.1 < H * r + (H - 1) * m := by omega
  change (if h1 : p.1 < H * r then 0 else if h2 : p.1 < H * r + (H - 1) * m then 0
    else if h3 : p.1 < H * r + H * m then _ else _) = _
  simp only [hn1, hn2, hp2, ↓reduceDIte]

/-- `extendedInputMatrix` equals `BTilde ξ` on the current-state block `H * r + H * m ≤ p.1`. -/
theorem extendedInputMatrix_apply_of_curState {H r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m)))
    (p : Fin (extendedDim H r m)) (j : Fin m)
    (hp : H * r + H * m ≤ p.1) (hi : p.1 - (H * r + H * m) < r) :
    extendedInputMatrix H BTilde ξ p j = BTilde ξ ⟨p.1 - (H * r + H * m), hi⟩ j := by
  rw [extendedInputMatrix_def]
  have hn1 : ¬ p.1 < H * r := by omega
  have hn2 : ¬ p.1 < H * r + (H - 1) * m := by
    have := Nat.mul_le_mul_right m (Nat.sub_le H 1); omega
  have hn3 : ¬ p.1 < H * r + H * m := by omega
  change (if h1 : p.1 < H * r then 0 else if h2 : p.1 < H * r + (H - 1) * m then 0
    else if h3 : p.1 < H * r + H * m then _ else _) = _
  simp only [hn1, hn2, hn3, ↓reduceDIte]

/-- Entry evaluation of `extendedInputMatrix` on a state-history coordinate. -/
@[simp, grind =]
theorem extendedInputMatrix_stateHistIdx {H r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m)))
    (s : Fin H) (i : Fin r) (j : Fin m) :
    extendedInputMatrix H BTilde ξ ⟨s.1 * r + i.1, stateHistIdx_lt s i⟩ j = 0 :=
  extendedInputMatrix_apply_of_lt_state BTilde ξ _ j (stateHistIdx_lt_mul s i)

/-- Entry evaluation of `extendedInputMatrix` on the final (`H - 1`)-th input-history slot,
recovering $\mathbf{I}_m$. -/
@[simp, grind =]
theorem extendedInputMatrix_lastInputIdx {H r m : ℕ} (hH : 0 < H)
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (i j : Fin m) :
    extendedInputMatrix H BTilde ξ
      ⟨H * r + ((H - 1) * m + i.1), inputHistIdx_lt ⟨H - 1, Nat.sub_lt hH zero_lt_one⟩ i⟩ j =
      (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
  have hp1 : H * r + (H - 1) * m ≤ H * r + ((H - 1) * m + i.1) := by omega
  have hp2 := inputHistIdx_lt_add (r := r) ⟨H - 1, Nat.sub_lt hH zero_lt_one⟩ i
  have hi : H * r + ((H - 1) * m + i.1) - (H * r + (H - 1) * m) < m := by omega
  rw [extendedInputMatrix_apply_of_lastInput BTilde ξ _ j hp1 hp2 hi,
    show (⟨H * r + ((H - 1) * m + i.1) - (H * r + (H - 1) * m), hi⟩ : Fin m) = i from
      Fin.ext (by dsimp only; omega)]

/-- Entry evaluation of `extendedInputMatrix` on a current-state coordinate, recovering
`BTilde ξ i j`. -/
@[simp, grind =]
theorem extendedInputMatrix_curStateIdx {H r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (i : Fin r) (j : Fin m) :
    extendedInputMatrix H BTilde ξ ⟨H * r + H * m + i.1, curStateIdx_lt i⟩ j =
      BTilde ξ i j := by
  have hp : H * r + H * m ≤ H * r + H * m + i.1 := by omega
  have hi : H * r + H * m + i.1 - (H * r + H * m) < r := by omega
  rw [extendedInputMatrix_apply_of_curState BTilde ξ _ j hp hi,
    show (⟨H * r + H * m + i.1 - (H * r + H * m), hi⟩ : Fin r) = i from
      Fin.ext (by dsimp only; omega)]

/-- Output selector matrix
$\mathbf{C} = [\mathbf{0}, \mathbf{0}, \mathbf{I}_r] \in \mathbb{R}^{r \times d}$ projecting an
extended state vector onto its final $r$ current-state components. -/
def extendedOutputMatrix (H r m : ℕ) : Matrix (Fin r) (Fin (extendedDim H r m)) ℝ :=
  Matrix.of fun i q ↦ if q.1 = H * r + H * m + i.1 then 1 else 0

/-- Definition of `extendedOutputMatrix`. -/
theorem extendedOutputMatrix_def (H r m : ℕ) :
    extendedOutputMatrix H r m =
      Matrix.of fun i q ↦ if q.1 = H * r + H * m + i.1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `extendedOutputMatrix`. -/
@[simp, grind =]
theorem extendedOutputMatrix_apply (H r m : ℕ) (i : Fin r) (q : Fin (extendedDim H r m)) :
    extendedOutputMatrix H r m i q = if q.1 = H * r + H * m + i.1 then 1 else 0 := by rfl

private lemma toEuclideanLin_apply_coord {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℝ) (v : EuclideanSpace ℝ (Fin d₂)) (p : Fin d₁) :
    M.toEuclideanLin v p = ∑ q : Fin d₂, M p q * v q := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Applying `extendedOutputMatrix` as a linear map returns `extractCurrentState H ξ`. -/
@[simp]
theorem extendedOutputMatrix_toEuclideanLin (H r m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    (extendedOutputMatrix H r m).toEuclideanLin ξ = extractCurrentState H ξ := by
  ext i
  rw [toEuclideanLin_apply_coord, extractCurrentState_apply]
  let q₀ : Fin (extendedDim H r m) := ⟨H * r + H * m + i.1, curStateIdx_lt i⟩
  rw [Finset.sum_eq_single q₀]
  · simp [q₀]
  · intro q _ hq
    have hne : q.1 ≠ H * r + H * m + i.1 := fun heq ↦ hq (Fin.ext heq)
    simp [extendedOutputMatrix_apply, hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ q₀))

/-! ### Shifted-memory identity, input-matrix action, and sequence-based control-affinity -/

/-- The bottom (current-state) block of `(extendedShiftMatrix H r m).toEuclideanLin ξ` is zero
for every `H : ℕ`. -/
@[simp]
theorem extractCurrentState_extendedShiftMatrix (H r m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extractCurrentState H ((extendedShiftMatrix H r m).toEuclideanLin ξ) = 0 := by
  ext i
  rw [extractCurrentState_apply, toEuclideanLin_apply_coord]
  simp only [PiLp.zero_apply]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [extendedShiftMatrix_apply_of_curState _ q (by dsimp only; omega), zero_mul]

/-- Action of `extendedShiftMatrix` on the `s`-th state-history slot: shifts `s + 1` into `s`
for `s + 1 < H`, and inserts `extractCurrentState H ξ` at `s = H - 1`. -/
theorem extractStateHistory_extendedShiftMatrix (H r m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (s : Fin H) :
    extractStateHistory H ((extendedShiftMatrix H r m).toEuclideanLin ξ) s =
      if hs : s.1 + 1 < H then extractStateHistory H ξ ⟨s.1 + 1, hs⟩
      else extractCurrentState H ξ := by
  ext i
  rw [extractStateHistory_apply, toEuclideanLin_apply_coord]
  let p : Fin (extendedDim H r m) := ⟨s.1 * r + i.1, stateHistIdx_lt s i⟩
  have hp1 : p.1 < H * r := stateHistIdx_lt_mul s i
  have hpdiv : p.1 / r = s.1 := mul_add_div_eq i
  have hpmod : p.1 % r = i.1 := mul_add_mod_eq i
  split_ifs with hs
  · rw [extractStateHistory_apply]
    let q₀ : Fin (extendedDim H r m) := ⟨(s.1 + 1) * r + i.1, stateHistIdx_lt ⟨s.1 + 1, hs⟩ i⟩
    rw [Finset.sum_eq_single q₀]
    · have hq1 : q₀.1 < H * r := stateHistIdx_lt_mul ⟨s.1 + 1, hs⟩ i
      have hqdiv : q₀.1 / r = s.1 + 1 := mul_add_div_eq i
      have hqmod : q₀.1 % r = i.1 := mul_add_mod_eq i
      have hentry : extendedShiftMatrix H r m p q₀ = 1 := by
        rw [extendedShiftMatrix_def]
        change (if h1 : p.1 < H * r then if h2 : q₀.1 < H * r then _ else _ else _) = 1
        simp only [hp1, hq1, ↓reduceDIte, stateHistoryShiftMatrix_apply,
          hpdiv, hpmod, hqdiv, hqmod, and_self, ↓reduceIte]
      rw [hentry, one_mul]
    · intro q _ hqne
      have hzero : extendedShiftMatrix H r m p q = 0 := by
        rw [extendedShiftMatrix_def]
        change (if h1 : p.1 < H * r then if h2 : q.1 < H * r then _
          else if h3 : q.1 < H * r + H * m then 0 else _ else _) = 0
        simp only [hp1, ↓reduceDIte]
        by_cases hq1 : q.1 < H * r
        · simp only [hq1, ↓reduceDIte, stateHistoryShiftMatrix_apply, hpdiv, hpmod,
            ite_eq_right_iff, one_ne_zero, imp_false, not_and]
          intro hdiv hmod; apply hqne; ext
          calc q.1 = (q.1 / r) * r + q.1 % r := (mul_div_add_mod_eq q.1 r).symm
            _ = (s.1 + 1) * r + i.1 := by rw [← hdiv, ← hmod]
        · simp only [hq1, ↓reduceDIte]
          by_cases hq2 : q.1 < H * r + H * m
          · simp only [hq2, ↓reduceDIte]
          · simp [hq2, stateHistoryInsertMatrix_apply, hpdiv, Nat.ne_of_lt hs]
      rw [hzero, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ q₀))
  · have hsH : s.1 + 1 = H := by omega
    rw [extractCurrentState_apply]
    let q₀ : Fin (extendedDim H r m) := ⟨H * r + H * m + i.1, curStateIdx_lt i⟩
    rw [Finset.sum_eq_single q₀]
    · have hnq1 : ¬ q₀.1 < H * r := by change ¬ H * r + H * m + i.1 < H * r; omega
      have hnq2 : ¬ q₀.1 < H * r + H * m := by
        change ¬ H * r + H * m + i.1 < H * r + H * m; omega
      have hentry : extendedShiftMatrix H r m p q₀ = 1 := by
        rw [extendedShiftMatrix_def]
        change (if h1 : p.1 < H * r then if h2 : q₀.1 < H * r then _
          else if h3 : q₀.1 < H * r + H * m then 0 else _ else _) = 1
        simp only [hp1, hnq1, hnq2, ↓reduceDIte, stateHistoryInsertMatrix_apply]
        have hqsub : q₀.1 - (H * r + H * m) = i.1 := by
          change H * r + H * m + i.1 - (H * r + H * m) = i.1; omega
        simp [hpdiv, hpmod, hsH, hqsub]
      rw [hentry, one_mul]
    · intro q _ hqne
      have hzero : extendedShiftMatrix H r m p q = 0 := by
        rw [extendedShiftMatrix_def]
        change (if h1 : p.1 < H * r then if h2 : q.1 < H * r then _
          else if h3 : q.1 < H * r + H * m then 0 else _ else _) = 0
        simp only [hp1, ↓reduceDIte]
        by_cases hq1 : q.1 < H * r
        · have hqdiv_lt : q.1 / r < H := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt i.2)).mpr hq1
          have hne : s.1 + 1 ≠ q.1 / r := by omega
          simp [hq1, stateHistoryShiftMatrix_apply, hpdiv, hne]
        · simp only [hq1, ↓reduceDIte]
          by_cases hq2 : q.1 < H * r + H * m
          · simp only [hq2, ↓reduceDIte]
          · simp only [hq2, ↓reduceDIte, stateHistoryInsertMatrix_apply,
              hpdiv, hpmod, hsH, true_and, ite_eq_right_iff, one_ne_zero, imp_false]
            intro hsub; apply hqne; ext; change q.1 = H * r + H * m + i.1; omega
      rw [hzero, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ q₀))

/-- Action of `extendedShiftMatrix` on the `s`-th input-history slot: shifts `s + 1` into `s`
for `s + 1 < H`, and clears the final slot `s = H - 1` to zero. -/
theorem extractInputHistory_extendedShiftMatrix (H r m : ℕ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (s : Fin H) :
    extractInputHistory H ((extendedShiftMatrix H r m).toEuclideanLin ξ) s =
      if hs : s.1 + 1 < H then extractInputHistory H ξ ⟨s.1 + 1, hs⟩ else 0 := by
  ext j
  rw [extractInputHistory_apply, toEuclideanLin_apply_coord]
  let p : Fin (extendedDim H r m) := ⟨H * r + (s.1 * m + j.1), inputHistIdx_lt s j⟩
  have hnp1 : ¬ p.1 < H * r := by change ¬ H * r + (s.1 * m + j.1) < H * r; omega
  have hp2 : p.1 < H * r + H * m := inputHistIdx_lt_add s j
  have hpsub : p.1 - H * r = s.1 * m + j.1 := by
    change H * r + (s.1 * m + j.1) - H * r = s.1 * m + j.1; omega
  have hpdiv : (p.1 - H * r) / m = s.1 := by rw [hpsub, mul_add_div_eq j]
  have hpmod : (p.1 - H * r) % m = j.1 := by rw [hpsub, mul_add_mod_eq j]
  split_ifs with hs
  · rw [extractInputHistory_apply]
    let q₀ : Fin (extendedDim H r m) :=
      ⟨H * r + ((s.1 + 1) * m + j.1), inputHistIdx_lt ⟨s.1 + 1, hs⟩ j⟩
    rw [Finset.sum_eq_single q₀]
    · have hnq1 : ¬ q₀.1 < H * r := by change ¬ H * r + ((s.1 + 1) * m + j.1) < H * r; omega
      have hq2 : q₀.1 < H * r + H * m := inputHistIdx_lt_add ⟨s.1 + 1, hs⟩ j
      have hqsub : q₀.1 - H * r = (s.1 + 1) * m + j.1 := by
        change H * r + ((s.1 + 1) * m + j.1) - H * r = (s.1 + 1) * m + j.1; omega
      have hqdiv : (q₀.1 - H * r) / m = s.1 + 1 := by rw [hqsub, mul_add_div_eq j]
      have hqmod : (q₀.1 - H * r) % m = j.1 := by rw [hqsub, mul_add_mod_eq j]
      have hentry : extendedShiftMatrix H r m p q₀ = 1 := by
        rw [extendedShiftMatrix_def]
        change (if h1 : p.1 < H * r then _ else if h2 : p.1 < H * r + H * m then
          if h3 : q₀.1 < H * r then 0
          else if h4 : q₀.1 < H * r + H * m then _ else 0 else 0) = 1
        simp only [hnp1, hp2, hnq1, hq2, ↓reduceDIte, inputHistoryShiftMatrix_apply,
          hpdiv, hpmod, hqdiv, hqmod, and_self, ↓reduceIte]
      rw [hentry, one_mul]
    · intro q _ hqne
      have hzero : extendedShiftMatrix H r m p q = 0 := by
        rw [extendedShiftMatrix_def]
        change (if h1 : p.1 < H * r then _ else if h2 : p.1 < H * r + H * m then
          if h3 : q.1 < H * r then 0 else if h4 : q.1 < H * r + H * m then _ else 0 else 0) = 0
        simp only [hnp1, hp2, ↓reduceDIte]
        by_cases hq1 : q.1 < H * r
        · simp only [hq1, ↓reduceDIte]
        · simp only [hq1, ↓reduceDIte]
          by_cases hq2 : q.1 < H * r + H * m
          · simp only [hq2, ↓reduceDIte, inputHistoryShiftMatrix_apply, hpdiv, hpmod,
              ite_eq_right_iff, one_ne_zero, imp_false, not_and]
            intro hdiv hmod; apply hqne; ext
            have hqm := mul_div_add_mod_eq (q.1 - H * r) m
            rw [← hdiv, ← hmod] at hqm
            change q.1 = H * r + ((s.1 + 1) * m + j.1); omega
          · simp only [hq2, ↓reduceDIte]
      rw [hzero, zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ q₀))
  · simp only [PiLp.zero_apply]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    have hzero : extendedShiftMatrix H r m p q = 0 := by
      rw [extendedShiftMatrix_def]
      change (if h1 : p.1 < H * r then _ else if h2 : p.1 < H * r + H * m then
        if h3 : q.1 < H * r then 0 else if h4 : q.1 < H * r + H * m then _ else 0 else 0) = 0
      simp only [hnp1, hp2, ↓reduceDIte]
      by_cases hq1 : q.1 < H * r
      · simp only [hq1, ↓reduceDIte]
      · simp only [hq1, ↓reduceDIte]
        by_cases hq2 : q.1 < H * r + H * m
        · have hqsub_lt : q.1 - H * r < H * m := by omega
          have hqdiv_lt : (q.1 - H * r) / m < H :=
            (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt j.2)).mpr hqsub_lt
          have hne : s.1 + 1 ≠ (q.1 - H * r) / m := by omega
          simp [hq2, inputHistoryShiftMatrix_apply, hpdiv, hne]
        · simp only [hq2, ↓reduceDIte]
    rw [hzero, zero_mul]

/-- Shifted-memory identity: applying `extendedShiftMatrix H r m` shifts both history buffers
forward by one slot, moves `zCur` into the final state-history slot, and zeros the final
input-history and current-state slots. -/
theorem extendedShiftMatrix_toEuclideanLin_assemble {H r m : ℕ}
    (zHist : Fin H → EuclideanSpace ℝ (Fin r)) (uHist : Fin H → EuclideanSpace ℝ (Fin m))
    (zCur : EuclideanSpace ℝ (Fin r)) :
    (extendedShiftMatrix H r m).toEuclideanLin (assembleExtendedState zHist uHist zCur) =
      assembleExtendedState
        (fun s ↦ if hs : s.1 + 1 < H then zHist ⟨s.1 + 1, hs⟩ else zCur)
        (fun s ↦ if hs : s.1 + 1 < H then uHist ⟨s.1 + 1, hs⟩ else 0) 0 := by
  rw [ext_extendedState H]
  refine ⟨?_, ?_, by simp⟩
  · ext s i
    rw [extractStateHistory_extendedShiftMatrix, extractStateHistory_assembleExtendedState]
    split_ifs with hs <;> simp
  · ext s j
    rw [extractInputHistory_extendedShiftMatrix, extractInputHistory_assembleExtendedState]
    split_ifs with hs <;> simp

/-- Specialization of the shifted-memory identity to `extendedStateAt H z u k` when `H ≤ k`. -/
theorem extendedShiftMatrix_toEuclideanLin_extendedStateAt {H r m : ℕ} {k : ℕ} (hk : H ≤ k)
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    (extendedShiftMatrix H r m).toEuclideanLin (extendedStateAt H z u k) =
      assembleExtendedState (fun s ↦ z (k + 1 - H + s.1))
        (fun s ↦ if s.1 + 1 < H then u (k + 1 - H + s.1) else 0) 0 := by
  rw [extendedStateAt_def, extendedShiftMatrix_toEuclideanLin_assemble]
  congr 1
  · ext s i
    split_ifs with hs
    · rw [show k - H + (s.1 + 1) = k + 1 - H + s.1 by omega]
    · rw [← show k = k + 1 - H + s.1 by omega]
  · ext s j
    split_ifs with hs
    · rw [show k - H + (s.1 + 1) = k + 1 - H + s.1 by omega]
    · rfl

/-- Unconditional current-state readout of `extendedDrift`: for every `H : ℕ`, the last $r$
components of `extendedDrift H aTilde ξ` equal `aTilde ξ`. -/
@[simp, grind =]
theorem extractCurrentState_extendedDrift (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) :
    extractCurrentState H (extendedDrift H aTilde ξ) = aTilde ξ := by
  rw [extendedDrift_apply, extractCurrentState_add, extractCurrentState_extendedShiftMatrix,
    extractCurrentState_assembleExtendedState, zero_add]

/-- State-history block of `(extendedInputMatrix H BTilde ξ).toEuclideanLin u` vanishes. -/
@[simp]
theorem extractStateHistory_extendedInputMatrix (H : ℕ) {r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m)))
    (u : EuclideanSpace ℝ (Fin m)) (s : Fin H) :
    extractStateHistory H ((extendedInputMatrix H BTilde ξ).toEuclideanLin u) s = 0 := by
  ext i
  rw [extractStateHistory_apply, toEuclideanLin_apply_coord]
  simp only [PiLp.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [extendedInputMatrix_stateHistIdx, zero_mul]

/-- Input-history block of `(extendedInputMatrix H BTilde ξ).toEuclideanLin u` places `u` in
the final slot `s.1 + 1 = H` and zeros all earlier slots. -/
theorem extractInputHistory_extendedInputMatrix (H : ℕ) {r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m)))
    (u : EuclideanSpace ℝ (Fin m)) (s : Fin H) :
    extractInputHistory H ((extendedInputMatrix H BTilde ξ).toEuclideanLin u) s =
      if s.1 + 1 = H then u else 0 := by
  ext j
  rw [extractInputHistory_apply, toEuclideanLin_apply_coord]
  have hH : 0 < H := Nat.zero_lt_of_lt s.2
  split_ifs with hs
  · have hs_eq : s.1 = H - 1 := by omega
    have hp_eq :
        (⟨H * r + (s.1 * m + j.1), inputHistIdx_lt s j⟩ : Fin (extendedDim H r m)) =
          ⟨H * r + ((H - 1) * m + j.1),
            inputHistIdx_lt ⟨H - 1, Nat.sub_lt hH zero_lt_one⟩ j⟩ := by ext; simp [hs_eq]
    rw [Finset.sum_eq_single j]
    · rw [hp_eq, extendedInputMatrix_lastInputIdx hH, Matrix.one_apply_eq, one_mul]
    · intro k _ hkne
      rw [hp_eq, extendedInputMatrix_lastInputIdx hH,
        Matrix.one_apply_ne (Ne.symm hkne), zero_mul]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
  · simp only [PiLp.zero_apply]
    have hs_le : s.1 + 1 ≤ H - 1 := by omega
    have hp1 : H * r ≤ H * r + (s.1 * m + j.1) := by omega
    have hp2 : H * r + (s.1 * m + j.1) < H * r + (H - 1) * m := by
      have hj : s.1 * m + j.1 < (s.1 + 1) * m := by
        calc s.1 * m + j.1 < s.1 * m + m := Nat.add_lt_add_left j.2 _
          _ = (s.1 + 1) * m := (Nat.succ_mul s.1 m).symm
      have := Nat.mul_le_mul_right m hs_le; omega
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [extendedInputMatrix_apply_of_lt_earlyInput BTilde ξ _ k hp1 hp2, zero_mul]

/-- Unconditional current-state readout of `extendedInputMatrix`: for every `H : ℕ`, the last
$r$ components of `(extendedInputMatrix H BTilde ξ).toEuclideanLin u` equal
`(BTilde ξ).toEuclideanLin u`. -/
@[simp, grind =]
theorem extractCurrentState_extendedInputMatrix (H : ℕ) {r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (u : EuclideanSpace ℝ (Fin m)) :
    extractCurrentState H ((extendedInputMatrix H BTilde ξ).toEuclideanLin u) =
      (BTilde ξ).toEuclideanLin u := by
  ext i
  rw [extractCurrentState_apply, toEuclideanLin_apply_coord, toEuclideanLin_apply_coord]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [extendedInputMatrix_curStateIdx]

/-- Block decomposition of `(extendedInputMatrix H BTilde ξ).toEuclideanLin u` as an assembled
extended state vector. -/
theorem extendedInputMatrix_toEuclideanLin {H r m : ℕ}
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (u : EuclideanSpace ℝ (Fin m)) :
    (extendedInputMatrix H BTilde ξ).toEuclideanLin u =
      assembleExtendedState 0 (fun s ↦ if s.1 + 1 = H then u else 0)
        ((BTilde ξ).toEuclideanLin u) := by
  rw [ext_extendedState H]
  refine ⟨by ext s i; simp, ?_, by simp⟩
  ext s j
  rw [extractInputHistory_extendedInputMatrix, extractInputHistory_assembleExtendedState]

/-- Unconditional current-state readout of one extended control-affine step: for every `H : ℕ`,
extracting the current state recovers `aTilde ξ + (BTilde ξ).toEuclideanLin u`. -/
theorem extractCurrentState_extendedStep (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (u : EuclideanSpace ℝ (Fin m)) :
    extractCurrentState H
        (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ u) =
      aTilde ξ + (BTilde ξ).toEuclideanLin u := by
  rw [controlAffineStep_apply, extractCurrentState_add,
    extractCurrentState_extendedDrift, extractCurrentState_extendedInputMatrix]

/-- Applying `extendedOutputMatrix` to one extended control-affine step yields the reduced
latent update `aTilde ξ + (BTilde ξ).toEuclideanLin u`. -/
theorem extendedOutputMatrix_extendedStep (H : ℕ) {r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (u : EuclideanSpace ℝ (Fin m)) :
    (extendedOutputMatrix H r m).toEuclideanLin
        (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ u) =
      aTilde ξ + (BTilde ξ).toEuclideanLin u := by
  rw [extendedOutputMatrix_toEuclideanLin, extractCurrentState_extendedStep]

/-- For `0 < H`, the final (`H - 1`)-th input-history slot after one extended control-affine
step equals the applied control input `u`. -/
theorem extractInputHistory_last_extendedStep {H r m : ℕ} (hH : 0 < H)
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (u : EuclideanSpace ℝ (Fin m)) :
    extractInputHistory H
        (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ u)
        ⟨H - 1, Nat.sub_lt hH zero_lt_one⟩ = u := by
  have hlast : (H - 1) + 1 = H := Nat.sub_add_cancel hH
  rw [controlAffineStep_apply, extendedDrift_apply, extractInputHistory_add,
    extractInputHistory_add, extractInputHistory_extendedShiftMatrix,
    extractInputHistory_assembleExtendedState, extractInputHistory_extendedInputMatrix]
  simp [hlast]

/-- For `0 < H`, the final (`H - 1`)-th state-history slot after one extended control-affine
step equals the previous current state `extractCurrentState H ξ`. -/
theorem extractStateHistory_last_extendedStep {H r m : ℕ} (hH : 0 < H)
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m))) (u : EuclideanSpace ℝ (Fin m)) :
    extractStateHistory H
        (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ u)
        ⟨H - 1, Nat.sub_lt hH zero_lt_one⟩ = extractCurrentState H ξ := by
  have hnlt : ¬ (H - 1) + 1 < H := by omega
  rw [controlAffineStep_apply, extendedDrift_apply, extractStateHistory_add,
    extractStateHistory_add, extractStateHistory_extendedShiftMatrix,
    extractStateHistory_assembleExtendedState, extractStateHistory_extendedInputMatrix]
  simp [hnlt]

/-- Full assembled update formula for one extended control-affine transition step: shifts the
state history (appending `zCur`), shifts the input history (appending `u`), and updates the
current latent state via `aTilde ξ + (BTilde ξ).toEuclideanLin u`. -/
theorem extendedControlAffineStep_assemble {H r m : ℕ}
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (zHist : Fin H → EuclideanSpace ℝ (Fin r)) (uHist : Fin H → EuclideanSpace ℝ (Fin m))
    (zCur : EuclideanSpace ℝ (Fin r)) (u : EuclideanSpace ℝ (Fin m)) :
    controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde)
        (assembleExtendedState zHist uHist zCur) u =
      assembleExtendedState
        (fun s ↦ if hs : s.1 + 1 < H then zHist ⟨s.1 + 1, hs⟩ else zCur)
        (fun s ↦ if hs : s.1 + 1 < H then uHist ⟨s.1 + 1, hs⟩ else u)
        (aTilde (assembleExtendedState zHist uHist zCur) +
          (BTilde (assembleExtendedState zHist uHist zCur)).toEuclideanLin u) := by
  rw [ext_extendedState H]
  refine ⟨?_, ?_, ?_⟩
  · ext s i
    rw [controlAffineStep_apply, extendedDrift_apply, extractStateHistory_add,
      extractStateHistory_add, extendedShiftMatrix_toEuclideanLin_assemble,
      extractStateHistory_assembleExtendedState, extractStateHistory_assembleExtendedState,
      extractStateHistory_extendedInputMatrix, extractStateHistory_assembleExtendedState]
    simp
  · ext s j
    rw [controlAffineStep_apply, extendedDrift_apply, extractInputHistory_add,
      extractInputHistory_add, extendedShiftMatrix_toEuclideanLin_assemble,
      extractInputHistory_assembleExtendedState, extractInputHistory_assembleExtendedState,
      extractInputHistory_extendedInputMatrix, extractInputHistory_assembleExtendedState]
    split_ifs with hs hlast <;> first | omega | simp
  · rw [extractCurrentState_extendedStep, extractCurrentState_assembleExtendedState]

/-- Specialization of `extendedControlAffineStep_assemble` to `extendedStateAt H z u k` when
`H ≤ k`. -/
theorem extendedControlAffineStep_extendedStateAt {H r m : ℕ} {k : ℕ} (hk : H ≤ k)
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde)
        (extendedStateAt H z u k) (u k) =
      assembleExtendedState (fun s ↦ z (k + 1 - H + s.1)) (fun s ↦ u (k + 1 - H + s.1))
        (aTilde (extendedStateAt H z u k) +
          (BTilde (extendedStateAt H z u k)).toEuclideanLin (u k)) := by
  rw [extendedStateAt_def, extendedControlAffineStep_assemble]
  congr 1
  · ext s i
    split_ifs with hs
    · rw [show k - H + (s.1 + 1) = k + 1 - H + s.1 by omega]
    · rw [← show k = k + 1 - H + s.1 by omega]
  · ext s j
    split_ifs with hs
    · rw [show k - H + (s.1 + 1) = k + 1 - H + s.1 by omega]
    · rw [← show k = k + 1 - H + s.1 by omega]

/-- Exact trajectory equivalence between the extended state update at step `k + 1` (`H ≤ k`)
and the sequence-based reduced latent state update. -/
theorem extendedStateAt_succ_eq_extendedStep_iff {H r m : ℕ} {k : ℕ} (hk : H ≤ k)
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    extendedStateAt H z u (k + 1) =
        controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde)
          (extendedStateAt H z u k) (u k) ↔
      z (k + 1) = aTilde (extendedStateAt H z u k) +
        (BTilde (extendedStateAt H z u k)).toEuclideanLin (u k) := by
  rw [extendedControlAffineStep_extendedStateAt hk, extendedStateAt_def, ext_extendedState H]
  have h1 : extractStateHistory H
      (assembleExtendedState (fun s ↦ z (k + 1 - H + s.1)) (fun s ↦ u (k + 1 - H + s.1))
        (z (k + 1))) =
      extractStateHistory H
        (assembleExtendedState (fun s ↦ z (k + 1 - H + s.1)) (fun s ↦ u (k + 1 - H + s.1))
          (aTilde (extendedStateAt H z u k) +
            (BTilde (extendedStateAt H z u k)).toEuclideanLin (u k))) := funext fun _ ↦ by simp
  have h2 : extractInputHistory H
      (assembleExtendedState (fun s ↦ z (k + 1 - H + s.1)) (fun s ↦ u (k + 1 - H + s.1))
        (z (k + 1))) =
      extractInputHistory H
        (assembleExtendedState (fun s ↦ z (k + 1 - H + s.1)) (fun s ↦ u (k + 1 - H + s.1))
          (aTilde (extendedStateAt H z u k) +
            (BTilde (extendedStateAt H z u k)).toEuclideanLin (u k))) := funext fun _ ↦ by simp
  simp [h1, h2]

/-- Sequence-based control-affine representation theorem: for `H ≤ k`, the extended transition
governed by `extendedDrift` and `extendedInputMatrix` recovers `extendedStateAt H z u (k + 1)`
if and only if `z (k + 1)` satisfies the sequence-based latent update, and the extended step
map preserves affine combinations in the control input `u`. -/
theorem prop_seq_based_control_affine {H r m : ℕ} {k : ℕ} (hk : H ≤ k)
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (z : ℕ → EuclideanSpace ℝ (Fin r)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    (extendedStateAt H z u (k + 1) =
        controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde)
          (extendedStateAt H z u k) (u k) ↔
      z (k + 1) = aTilde (extendedStateAt H z u k) +
        (BTilde (extendedStateAt H z u k)).toEuclideanLin (u k)) ∧
    (∀ (ξ : EuclideanSpace ℝ (Fin (extendedDim H r m)))
        (u₁ u₂ : EuclideanSpace ℝ (Fin m)) {c₁ c₂ : ℝ},
      c₁ + c₂ = 1 →
      controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ
        (c₁ • u₁ + c₂ • u₂) =
        c₁ • controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde) ξ u₁ +
          c₂ • controlAffineStep (extendedDrift H aTilde)
            (extendedInputMatrix H BTilde) ξ u₂) :=
  ⟨extendedStateAt_succ_eq_extendedStep_iff hk aTilde BTilde z u,
    fun ξ u₁ u₂ _ _ hc ↦
      controlAffineStep_affine_combination (extendedDrift H aTilde)
        (extendedInputMatrix H BTilde) ξ u₁ u₂ hc⟩

/-! ### Multi-step sequence-based rollout and optional input autoencoder -/

section SequenceDirectRollout

variable (H : ℕ) {X : Type*} {r m : ℕ} (E : X → EuclideanSpace ℝ (Fin r))
  (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
  (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
  (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m))

/-- Recursive $l$-step extended-state rollout $\boldsymbol{\xi}_{l \mid k}$ initialized from
encoded past states `t ↦ E (x t)` and control inputs `u` at time index `k`. -/
noncomputable def seqExtendedRollout (k l : ℕ) :
    EuclideanSpace ℝ (Fin (extendedDim H r m)) :=
  latentRollout (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde))
    (extendedStateAt H (fun t ↦ E (x t)) u k) u k l

/-- Definition of `seqExtendedRollout`. -/
theorem seqExtendedRollout_def (k l : ℕ) :
    seqExtendedRollout H E aTilde BTilde x u k l =
      latentRollout (controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde))
        (extendedStateAt H (fun t ↦ E (x t)) u k) u k l := by rfl

/-- Initial extended rollout state at `l = 0`. -/
@[simp, grind =]
theorem seqExtendedRollout_zero (k : ℕ) :
    seqExtendedRollout H E aTilde BTilde x u k 0 =
      extendedStateAt H (fun t ↦ E (x t)) u k := by
  rw [seqExtendedRollout_def, latentRollout_zero]

/-- One-step recurrence of `seqExtendedRollout` at step `l + 1`. -/
@[simp, grind =]
theorem seqExtendedRollout_succ (k l : ℕ) :
    seqExtendedRollout H E aTilde BTilde x u k (l + 1) =
      controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde)
        (seqExtendedRollout H E aTilde BTilde x u k l) (u (k + l)) := by
  rw [seqExtendedRollout_def, latentRollout_succ, ← seqExtendedRollout_def]

/-- Sequence-based $l$-step latent state prediction
$\hat{\mathbf{z}}_{l \mid k} = \mathbf{C} \boldsymbol{\xi}_{l \mid k}$ extracted from
`seqExtendedRollout` via `extendedOutputMatrix`. -/
noncomputable def seqControlAffineRollout (k l : ℕ) : EuclideanSpace ℝ (Fin r) :=
  (extendedOutputMatrix H r m).toEuclideanLin (seqExtendedRollout H E aTilde BTilde x u k l)

/-- Definition of `seqControlAffineRollout`. -/
theorem seqControlAffineRollout_def (k l : ℕ) :
    seqControlAffineRollout H E aTilde BTilde x u k l =
      (extendedOutputMatrix H r m).toEuclideanLin
        (seqExtendedRollout H E aTilde BTilde x u k l) := by rfl

/-- `seqControlAffineRollout` equals `extractCurrentState` applied to `seqExtendedRollout`. -/
theorem seqControlAffineRollout_eq_extractCurrentState (k l : ℕ) :
    seqControlAffineRollout H E aTilde BTilde x u k l =
      extractCurrentState H (seqExtendedRollout H E aTilde BTilde x u k l) := by
  rw [seqControlAffineRollout_def, extendedOutputMatrix_toEuclideanLin]

/-- At `l = 0`, `seqControlAffineRollout` initializes at `E (x k)`. -/
@[simp, grind =]
theorem seqControlAffineRollout_zero (k : ℕ) :
    seqControlAffineRollout H E aTilde BTilde x u k 0 = E (x k) := by
  rw [seqControlAffineRollout_eq_extractCurrentState, seqExtendedRollout_zero,
    extractCurrentState_extendedStateAt]

/-- Step recursion of `seqControlAffineRollout`: at step `l + 1`, the predicted latent state is
`aTilde ξ_l + (BTilde ξ_l).toEuclideanLin (u (k + l))` for `ξ_l = seqExtendedRollout ... l`. -/
theorem seqControlAffineRollout_succ (k l : ℕ) :
    seqControlAffineRollout H E aTilde BTilde x u k (l + 1) =
      aTilde (seqExtendedRollout H E aTilde BTilde x u k l) +
        (BTilde (seqExtendedRollout H E aTilde BTilde x u k l)).toEuclideanLin (u (k + l)) := by
  rw [seqControlAffineRollout_def, seqExtendedRollout_succ, extendedOutputMatrix_extendedStep]

/-- Memory-buffer update of `seqExtendedRollout` at step `l + 1`, shifting the predicted state
and input histories and placing `seqControlAffineRollout ... (l + 1)` in the current-state
block. -/
theorem seqExtendedRollout_succ_eq_assemble (k l : ℕ) :
    seqExtendedRollout H E aTilde BTilde x u k (l + 1) =
      assembleExtendedState
        (fun s ↦ if hs : s.1 + 1 < H then
            extractStateHistory H (seqExtendedRollout H E aTilde BTilde x u k l) ⟨s.1 + 1, hs⟩
          else seqControlAffineRollout H E aTilde BTilde x u k l)
        (fun s ↦ if hs : s.1 + 1 < H then
            extractInputHistory H (seqExtendedRollout H E aTilde BTilde x u k l) ⟨s.1 + 1, hs⟩
          else u (k + l))
        (seqControlAffineRollout H E aTilde BTilde x u k (l + 1)) := by
  rw [seqExtendedRollout_succ, seqControlAffineRollout_succ,
    seqControlAffineRollout_eq_extractCurrentState]
  set ξ := seqExtendedRollout H E aTilde BTilde x u k l
  conv_lhs => rw [← assembleExtendedState_extract H ξ]
  rw [extendedControlAffineStep_assemble, assembleExtendedState_extract]

end SequenceDirectRollout

section SequenceTracking

variable {X : Type*} {H r m : ℕ}

/-- Multi-step exact trajectory tracking: if `H ≤ k` and the encoded trajectory `t ↦ E (x t)`
obeys the sequence-based latent transition on `0 ..< l`, then `seqExtendedRollout` matches
`extendedStateAt H (fun t ↦ E (x t)) u (k + l)`. -/
theorem seqExtendedRollout_eq_extendedStateAt {k l : ℕ} (hk : H ≤ k)
    (E : X → EuclideanSpace ℝ (Fin r))
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (htraj : ∀ t < l,
      E (x (k + t + 1)) =
        aTilde (extendedStateAt H (fun s ↦ E (x s)) u (k + t)) +
          (BTilde (extendedStateAt H (fun s ↦ E (x s)) u (k + t))).toEuclideanLin (u (k + t))) :
    seqExtendedRollout H E aTilde BTilde x u k l =
      extendedStateAt H (fun s ↦ E (x s)) u (k + l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hprev := ih (fun t ht ↦ htraj t (Nat.lt_succ_of_lt ht))
    rw [seqExtendedRollout_succ, hprev, ← Nat.add_assoc]
    exact ((extendedStateAt_succ_eq_extendedStep_iff (Nat.le_add_right_of_le hk)
      aTilde BTilde (fun s ↦ E (x s)) u).mpr (htraj l (Nat.lt_succ_self l))).symm

/-- Multi-step latent output tracking: under the hypotheses of
`seqExtendedRollout_eq_extendedStateAt`, `seqControlAffineRollout` recovers `E (x (k + l))`. -/
theorem seqControlAffineRollout_eq_encode {k l : ℕ} (hk : H ≤ k)
    (E : X → EuclideanSpace ℝ (Fin r))
    (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → EuclideanSpace ℝ (Fin r))
    (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m)) → Matrix (Fin r) (Fin m) ℝ)
    (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (htraj : ∀ t < l,
      E (x (k + t + 1)) =
        aTilde (extendedStateAt H (fun s ↦ E (x s)) u (k + t)) +
          (BTilde (extendedStateAt H (fun s ↦ E (x s)) u (k + t))).toEuclideanLin (u (k + t))) :
    seqControlAffineRollout H E aTilde BTilde x u k l = E (x (k + l)) := by
  rw [seqControlAffineRollout_eq_extractCurrentState,
    seqExtendedRollout_eq_extendedStateAt hk E aTilde BTilde x u htraj,
    extractCurrentState_extendedStateAt]

end SequenceTracking

section SequenceInputAeRollout

variable (H : ℕ) {X : Type*} {r m m' : ℕ} (E : X → EuclideanSpace ℝ (Fin r))
  (Eu : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m'))
  (aTilde : EuclideanSpace ℝ (Fin (extendedDim H r m')) → EuclideanSpace ℝ (Fin r))
  (BTilde : EuclideanSpace ℝ (Fin (extendedDim H r m')) → Matrix (Fin r) (Fin m') ℝ)
  (x : ℕ → X) (u : ℕ → EuclideanSpace ℝ (Fin m))

/-- Extended-state sequence rollout driven by latent control inputs encoded by `Eu`. -/
noncomputable def seqInputAeExtendedRollout (k l : ℕ) :
    EuclideanSpace ℝ (Fin (extendedDim H r m')) :=
  seqExtendedRollout H E aTilde BTilde x (fun t ↦ Eu (u t)) k l

/-- Definition of `seqInputAeExtendedRollout`. -/
theorem seqInputAeExtendedRollout_def (k l : ℕ) :
    seqInputAeExtendedRollout H E Eu aTilde BTilde x u k l =
      seqExtendedRollout H E aTilde BTilde x (fun t ↦ Eu (u t)) k l := by rfl

/-- Initial state of `seqInputAeExtendedRollout` at `l = 0`. -/
@[simp, grind =]
theorem seqInputAeExtendedRollout_zero (k : ℕ) :
    seqInputAeExtendedRollout H E Eu aTilde BTilde x u k 0 =
      extendedStateAt H (fun t ↦ E (x t)) (fun t ↦ Eu (u t)) k := by
  rw [seqInputAeExtendedRollout_def, seqExtendedRollout_zero]

/-- One-step recurrence of `seqInputAeExtendedRollout` at step `l + 1`. -/
@[simp, grind =]
theorem seqInputAeExtendedRollout_succ (k l : ℕ) :
    seqInputAeExtendedRollout H E Eu aTilde BTilde x u k (l + 1) =
      controlAffineStep (extendedDrift H aTilde) (extendedInputMatrix H BTilde)
        (seqInputAeExtendedRollout H E Eu aTilde BTilde x u k l) (Eu (u (k + l))) := by
  rw [seqInputAeExtendedRollout_def, seqExtendedRollout_succ, ← seqInputAeExtendedRollout_def]

/-- Sequence-based $l$-step latent state rollout driven by encoded inputs `t ↦ Eu (u t)`. -/
noncomputable def seqControlAffineInputAeRollout (k l : ℕ) : EuclideanSpace ℝ (Fin r) :=
  seqControlAffineRollout H E aTilde BTilde x (fun t ↦ Eu (u t)) k l

/-- Definition of `seqControlAffineInputAeRollout`. -/
theorem seqControlAffineInputAeRollout_def (k l : ℕ) :
    seqControlAffineInputAeRollout H E Eu aTilde BTilde x u k l =
      seqControlAffineRollout H E aTilde BTilde x (fun t ↦ Eu (u t)) k l := by rfl

/-- At `l = 0`, `seqControlAffineInputAeRollout` initializes at `E (x k)`. -/
@[simp, grind =]
theorem seqControlAffineInputAeRollout_zero (k : ℕ) :
    seqControlAffineInputAeRollout H E Eu aTilde BTilde x u k 0 = E (x k) := by
  rw [seqControlAffineInputAeRollout_def, seqControlAffineRollout_zero]

/-- Step recursion of `seqControlAffineInputAeRollout` with encoded control input
`Eu (u (k + l))`. -/
theorem seqControlAffineInputAeRollout_succ (k l : ℕ) :
    seqControlAffineInputAeRollout H E Eu aTilde BTilde x u k (l + 1) =
      aTilde (seqInputAeExtendedRollout H E Eu aTilde BTilde x u k l) +
        (BTilde (seqInputAeExtendedRollout H E Eu aTilde BTilde x u k l)).toEuclideanLin
          (Eu (u (k + l))) := by
  rw [seqControlAffineInputAeRollout_def, seqControlAffineRollout_succ,
    ← seqInputAeExtendedRollout_def]

end SequenceInputAeRollout

end Papers.arxiv_2606_05045
