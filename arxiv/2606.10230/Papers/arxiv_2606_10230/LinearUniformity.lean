module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzam Nosrati, Nicolás Borrajo, Antonio
   Fernández Anta, Vincenzo Mancuso, "Variational Approach for Uniform Quantum Permutation
   Generators", arXiv:2606.10230, https://arxiv.org/abs/2606.10230. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_10230/README.md.
-/

public import Papers.arxiv_2606_10230.LinearAlgebraic
public import Papers.arxiv_2606_10230.QuantumChannel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Uniformity of the Recursive Linear-Topology Swap Matrix `M_n` (`arXiv:2606.10230`)

Formalizes the recursive non-swap probability matrix `M_n` of Section 5 (`main.tex:276-305`)
and **proves Conjecture 1 (`main.tex:300-302`) and Observation 1 (`main.tex:294-296`)
unconditionally for every `n ≥ 1`** under standard Lean axioms:

- `swapRecipMatrix n`: the exact `(n - 1) × n` integer matrix `M_n` defined recursively from
  `M₂ = [2, 1]` with inherited upper/lower blocks and parity-dependent anti-diagonals
  (`[2, 4, …, n, n - 1, …, 3]` for even `n`, `[3, 5, …, n, n - 1, …, 2]` for odd `n`,
  `main.tex:280-290`).
- `swapRecipMatrix_eq_min`: closed-form identity showing every active entry (`(r + c) % 2 = 0`)
  equals `min(2c + 2, 2r + 3, 2n - 2r - 1, 2n - 2c)`, matching the wire-label distance
  `|wire_R - wire_L| + 1` in the alternating brick-wall reduced word of `w₀`.
- `wireProd_col_eq_antiDiag` and `wireProd_antiDiag_eq_uniform`: commutation reordering from
  column-major to anti-diagonal order and inductive reduction via `LinearAlgebraic`.
- `linear_swapMatrix_uniform`, `linearCircuit_angles_uniform`,
  `linearCircuit_generatesUniformPermSuperposition`, `linearCircuit_channelCost_eq_zero`,
  `linearCircuit_projLoss_eq_zero`, `conjecture1_linear_uniform_generator`: complete proof of
  Conjecture 1 and Observation 1 for all `n ≥ 1`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_10230

open Finset Cslib.Quantum

/-! ### Recursive non-swap reciprocal matrix `M_n` and closed form -/

/-- Parity-dependent anti-diagonal sequence of length `n - 1` inserted when building `M_n`
from `M_{n-1}` (`main.tex:287-289`), read from bottom-left (`idx = 0`) to top-right
(`idx = n - 2`): `[2, 4, …, n, n - 1, n - 3, …, 3]` for even `n`, and
`[3, 5, …, n, n - 1, n - 3, …, 2]` for odd `n`. -/
def antiDiagSeq (n idx : ℕ) : ℕ :=
  if n % 2 = 0 then
    if 2 * idx + 2 ≤ n then 2 * idx + 2 else 2 * n - 2 * idx - 1
  else
    if 2 * idx + 3 ≤ n then 2 * idx + 3 else 2 * n - 2 * idx - 2

/-- Recursive `(n - 1) × n` matrix `M_n` of reciprocal non-swap probabilities
(`main.tex:280-290`), with base `M₂ = [2, 1]`. Entry `m` encodes no-swap probability `1 / m`
and swap probability `1 - 1 / m` (`m = 1` means no gate). -/
def swapRecipMatrix : (n : ℕ) → Matrix (Fin (n - 1)) (Fin n) ℕ
  | 0 => Matrix.of fun r _ => Fin.elim0 r
  | 1 => Matrix.of fun r _ => Fin.elim0 r
  | 2 => Matrix.of fun _ c => if c.1 = 0 then 2 else 1
  | n + 3 =>
    let prev := swapRecipMatrix (n + 2)
    Matrix.of fun r c =>
      if h1 : r.1 + c.1 < n + 1 then
        prev ⟨r.1, by omega⟩ ⟨c.1, by omega⟩
      else if h2 : r.1 + c.1 = n + 1 then
        if (n + 3) % 2 = 0 then antiDiagSeq (n + 3) c.1 else 1
      else if h3 : r.1 + c.1 = n + 2 then
        if (n + 3) % 2 = 0 then 1 else antiDiagSeq (n + 3) (c.1 - 1)
      else
        prev ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩

/-- Closed-form identity for `swapRecipMatrix n`: off-parity entries equal `1`, and on-parity
entries (`(r + c) % 2 = 0`) equal `min(2c + 2, 2r + 3, 2n - 2r - 1, 2n - 2c)`. -/
theorem swapRecipMatrix_eq_min (n : ℕ) (r : Fin (n - 1)) (c : Fin n) :
    swapRecipMatrix n r c =
      if (r.1 + c.1) % 2 = 0 then
        min (min (2 * c.1 + 2) (2 * r.1 + 3)) (min (2 * n - 2 * r.1 - 1) (2 * n - 2 * c.1))
      else 1 := by
  induction n with
  | zero => exact Fin.elim0 r
  | succ k ih =>
    cases k with
    | zero => exact Fin.elim0 r
    | succ m =>
      cases m with
      | zero =>
        simp only [swapRecipMatrix, Matrix.of_apply]
        have hr : r.1 = 0 := by omega
        have hc := c.2
        split_ifs <;> omega
      | succ p =>
        change (if h1 : r.1 + c.1 < p + 1 then
            swapRecipMatrix (p + 2) ⟨r.1, by omega⟩ ⟨c.1, by omega⟩
          else if h2 : r.1 + c.1 = p + 1 then
            if (p + 3) % 2 = 0 then antiDiagSeq (p + 3) c.1 else 1
          else if h3 : r.1 + c.1 = p + 2 then
            if (p + 3) % 2 = 0 then 1 else antiDiagSeq (p + 3) (c.1 - 1)
          else
            swapRecipMatrix (p + 2) ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩) = _
        have hr := r.2
        have hc := c.2
        by_cases h1 : r.1 + c.1 < p + 1
        · simp only [h1, ↓reduceDIte]
          rw [ih ⟨r.1, by omega⟩ ⟨c.1, by omega⟩]
          dsimp
          split_ifs <;> omega
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : r.1 + c.1 = p + 1
          · simp only [h2, ↓reduceDIte]
            unfold antiDiagSeq
            split_ifs <;> omega
          · simp only [h2, ↓reduceDIte]
            by_cases h3 : r.1 + c.1 = p + 2
            · simp only [h3, ↓reduceDIte]
              unfold antiDiagSeq
              split_ifs <;> omega
            · simp only [h3, ↓reduceDIte]
              rw [ih ⟨r.1 - 1, by omega⟩ ⟨c.1 - 1, by omega⟩]
              dsimp
              split_ifs <;> omega

/-- Every entry of `M_n` lies in `{1, …, n}`, and active entries (`(r + c) % 2 = 0`) lie in
`{2, …, n}` (`main.tex:276`). -/
theorem swapRecipMatrix_bounds (n : ℕ) (r : Fin (n - 1)) (c : Fin n) :
    1 ≤ swapRecipMatrix n r c ∧ swapRecipMatrix n r c ≤ n ∧
      (2 ≤ swapRecipMatrix n r c ↔ (r.1 + c.1) % 2 = 0) := by
  rw [swapRecipMatrix_eq_min]
  have hr := r.2
  have hc := c.2
  split_ifs <;> omega

/-! ### Explicit linear-topology PCS circuit determined by `M_n` -/

/-- Ordered list of active gate coordinates `(r, c)` in column `c` of `M_n`. -/
def linearColCoords (n : ℕ) (c : Fin n) : List (Fin (n - 1) × Fin n) :=
  ((List.finRange (n - 1)).filter fun r => decide ((r.1 + c.1) % 2 = 0)).map fun r => (r, c)

/-- Column-major ordered list of all active gate coordinates `(r, c)` in `M_n`. -/
def linearAllCoords (n : ℕ) : List (Fin (n - 1) × Fin n) :=
  ((List.finRange n).map (linearColCoords n)).flatten

/-- Subsystem pair associated with coordinate `(r, c)`. -/
def coordToPair {n : ℕ} (g : Fin (n - 1) × Fin n) : Fin n × Fin n :=
  (⟨g.1.1, by omega⟩, ⟨g.1.1 + 1, by omega⟩)

/-- The linear-topology PCS circuit defined by `M_n` (`main.tex:244, 276-302`):
`n` sequential alternating layers, each containing the active nearest-neighbor pairs in
column `c` of `M_n`. -/
def linearCircuit (n : ℕ) : PCSCircuit n where
  layers := (List.finRange n).map fun c => (linearColCoords n c).map coordToPair

/-- Compact linear circuit dropping empty trailing layers (depth `1` for `n = 2`, depth `n`
for `n ≥ 3`, matching `main.tex:244`). -/
def compactLinearCircuit (n : ℕ) : PCSCircuit n where
  layers := (linearCircuit n).layers.filter fun L => !L.isEmpty

/-- `linearCircuit n` has depth `n` (`main.tex:244, 301`). -/
theorem linearCircuit_depth (n : ℕ) : (linearCircuit n).depth = n := by
  rw [PCSCircuit.depth_eq]
  simp [linearCircuit]

/-- `compactLinearCircuit 2` has depth `1` (`main.tex:244`). -/
theorem compactLinearCircuit_two_depth : (compactLinearCircuit 2).depth = 1 := by
  rw [PCSCircuit.depth_eq]
  decide

/-- `compactLinearCircuit n` has depth `n` for all `n ≥ 3` (`main.tex:244`). -/
theorem compactLinearCircuit_depth {n : ℕ} (hn : 3 ≤ n) :
    (compactLinearCircuit n).depth = n := by
  rw [PCSCircuit.depth_eq]
  dsimp only [compactLinearCircuit, linearCircuit]
  have hnonempty : ∀ L ∈ (List.finRange n).map (fun c => (linearColCoords n c).map coordToPair),
      (!L.isEmpty) = true := by
    intro L hL
    simp only [List.mem_map] at hL
    rcases hL with ⟨c, _, rfl⟩
    rw [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
    by_cases hcp : c.1 % 2 = 0
    · refine ⟨coordToPair (⟨0, by omega⟩, c), List.mem_map.mpr ⟨(⟨0, by omega⟩, c), ?_, rfl⟩⟩
      exact List.mem_map.mpr ⟨⟨0, by omega⟩,
        List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hcp]⟩, rfl⟩
    · refine ⟨coordToPair (⟨1, by omega⟩, c), List.mem_map.mpr ⟨(⟨1, by omega⟩, c), ?_, rfl⟩⟩
      exact List.mem_map.mpr ⟨⟨1, by omega⟩,
        List.mem_filter.mpr ⟨List.mem_finRange _, by simp; omega⟩, rfl⟩
  rw [List.filter_eq_self.mpr hnonempty, List.length_map, List.length_finRange]

/-- `linearCircuit n` is admissible on `pathGraph n` (`main.tex:231`). -/
theorem linearCircuit_admissible (n : ℕ) : (linearCircuit n).AdmissibleOn (pathGraph n) := by
  rw [PCSCircuit.admissibleOn_iff]
  intro L hL e he
  simp only [linearCircuit, List.mem_map] at hL
  rcases hL with ⟨c, _, rfl⟩
  simp only [List.mem_map] at he
  rcases he with ⟨g, _, rfl⟩
  rw [pathGraph_adj_iff]
  left
  rfl

/-- Every layer of `linearCircuit n` is a disjoint matching (`main.tex:229, 244`). -/
theorem linearCircuit_hasDisjointLayers (n : ℕ) : (linearCircuit n).HasDisjointLayers := by
  rw [PCSCircuit.hasDisjointLayers_iff]
  intro L hL
  simp only [linearCircuit, List.mem_map] at hL
  rcases hL with ⟨c, _, rfl⟩
  rw [isDisjointLayer_iff]
  unfold linearColCoords
  rw [List.map_map, List.pairwise_map]
  have hfilt : ((List.finRange (n - 1)).filter fun r => decide ((r.1 + c.1) % 2 = 0)).Pairwise
      fun r₁ r₂ => r₁.1 + 1 < r₂.1 := by
    have hlt : (List.finRange (n - 1)).Pairwise fun r₁ r₂ => r₁.1 < r₂.1 :=
      List.pairwise_lt_finRange (n - 1)
    have h1 := List.Pairwise.filter (fun r => decide ((r.1 + c.1) % 2 = 0)) hlt
    refine List.Pairwise.imp_of_mem ?_ h1
    intro a b ha hb hab
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
    omega
  refine List.Pairwise.imp ?_ hfilt
  intro a b hab
  dsimp [coordToPair]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

/-- Number of indices `r < m` with `(r + p) % 2 = 0`. -/
private theorem length_filter_parity (m p : ℕ) :
    ((List.finRange m).filter fun r => decide ((r.1 + p) % 2 = 0)).length =
      if p % 2 = 0 then (m + 1) / 2 else m / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.finRange_succ_last, List.filter_append, List.length_append, List.filter_map,
      List.length_map]
    have hcomp : ((fun r : Fin (m + 1) => decide ((r.1 + p) % 2 = 0)) ∘ Fin.castSucc) =
        (fun r : Fin m => decide ((r.1 + p) % 2 = 0)) := rfl
    rw [hcomp, ih, List.filter_singleton]
    simp only [Fin.val_last]
    by_cases hp : p % 2 = 0 <;> by_cases hmp : (m + p) % 2 = 0 <;> simp [hp, hmp] <;> omega

/-- Number of active gates in column `c` of `M_n`. -/
private theorem length_linearColCoords (n : ℕ) (c : Fin n) :
    (linearColCoords n c).length = if c.1 % 2 = 0 then n / 2 else (n - 1) / 2 := by
  unfold linearColCoords
  rw [List.length_map, length_filter_parity]
  have hc := c.2
  split_ifs <;> omega

/-- `linearCircuit n` uses exactly `n * (n - 1) / 2` controlled-SWAP gates (and ancillary
control qubits) (`main.tex:234, 301`). -/
theorem linearCircuit_size (n : ℕ) : (linearCircuit n).size = n * (n - 1) / 2 := by
  rw [PCSCircuit.size_eq]
  unfold linearCircuit
  rw [List.map_map]
  have hmap : (List.finRange n).map (List.length ∘ fun c => (linearColCoords n c).map coordToPair) =
      (List.finRange n).map fun c => if c.1 % 2 = 0 then n / 2 else (n - 1) / 2 := by
    refine List.map_congr_left fun c _ => ?_
    simp [length_linearColCoords]
  rw [hmap]
  suffices h : ∀ (k a b : ℕ),
      ((List.finRange k).map fun c => if c.1 % 2 = 0 then a else b).sum =
        ((k + 1) / 2) * a + (k / 2) * b by
    rw [h n (n / 2) ((n - 1) / 2)]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : (m + m + 1) / 2 = m := by omega
      have h2 : (m + m) / 2 = m := by omega
      have h3 : (m + m - 1) / 2 = m - 1 := by omega
      rw [h1, h2, h3]
      cases m with
      | zero => simp
      | succ t =>
        have h4 : (t + 1 + (t + 1)) * (t + 1 + (t + 1) - 1) / 2 =
            (t + 1) * (2 * t + 1) := by
          have : (t + 1 + (t + 1)) * (t + 1 + (t + 1) - 1) =
              2 * ((t + 1) * (2 * t + 1)) := by
            have hs : t + 1 + (t + 1) - 1 = 2 * t + 1 := by omega
            rw [hs]; ring
          rw [this, Nat.mul_div_cancel_left _ (by decide)]
        rw [h4]
        simp only [Nat.add_sub_cancel]
        ring
    · have h1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      have h3 : (2 * m + 1 - 1) / 2 = m := by omega
      rw [h1, h2, h3]
      have h4 : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
        have : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
          have hs : 2 * m + 1 - 1 = 2 * m := by omega
          rw [hs]; ring
        rw [this, Nat.mul_div_cancel_left _ (by decide)]
      rw [h4]
      ring
  intro k a b
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, List.map_map]
    have hcomp : ((fun c : Fin (k + 1) => if c.1 % 2 = 0 then a else b) ∘ Fin.castSucc) =
        (fun c : Fin k => if c.1 % 2 = 0 then a else b) := rfl
    rw [hcomp, ih, Fin.val_last]
    split_ifs with hp
    · have h1 : (k + 1 + 1) / 2 = (k + 1) / 2 + 1 := by omega
      have h2 : (k + 1) / 2 = k / 2 := by omega
      rw [h1, h2]; ring
    · have h1 : (k + 1 + 1) / 2 = (k + 1) / 2 := by omega
      have h2 : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [h1, h2]; ring

/-- `(linearCircuit n).allGates = (linearAllCoords n).map coordToPair`. -/
theorem linearCircuit_allGates_eq (n : ℕ) :
    (linearCircuit n).allGates = (linearAllCoords n).map coordToPair := by
  rw [PCSCircuit.allGates_eq]
  simp [linearCircuit, linearAllCoords, List.map_flatten, List.map_map, Function.comp_def]

/-- Exact swap probability `1 - 1 / M_n(r, c)` associated with the `k`-th gate of
`linearCircuit n` (`main.tex:276`). -/
noncomputable def linearSwapProb (n : ℕ) (k : Fin (linearCircuit n).allGates.length) : ℝ :=
  let g := (linearAllCoords n).get
    ⟨k.1, lt_of_lt_of_eq k.2 (by rw [linearCircuit_allGates_eq, List.length_map])⟩
  1 - (swapRecipMatrix n g.1 g.2 : ℝ)⁻¹

/-- Exact Pauli-`Y` rotation angle `θ_k = 2 arcsin(√(1 - 1 / M_n(r, c))) ∈ (0, π)` realizing
swap probability `1 - 1 / M_n(r, c)` and non-swap probability `1 / M_n(r, c)`
(`main.tex:167-171, 276`). -/
noncomputable def linearCircuitAngles (n : ℕ)
    (k : Fin (linearCircuit n).allGates.length) : ℝ :=
  2 * Real.arcsin (Real.sqrt (linearSwapProb n k))

/-- Each gate angle in `linearCircuitAngles n` induces exact swap probability
`linearSwapProb n k`. -/
theorem swapProbOfAngle_linearCircuitAngles (n : ℕ)
    (k : Fin (linearCircuit n).allGates.length) :
    swapProbOfAngle (linearCircuitAngles n k) = linearSwapProb n k := by
  have hk : k.1 < (linearAllCoords n).length :=
    lt_of_lt_of_eq k.2 (by rw [linearCircuit_allGates_eq, List.length_map])
  set g := (linearAllCoords n).get ⟨k.1, hk⟩
  have hm_ge1 : (1 : ℝ) ≤ (swapRecipMatrix n g.1 g.2 : ℝ) := by
    exact_mod_cast (swapRecipMatrix_bounds n g.1 g.2).1
  have hinv_le1 : (swapRecipMatrix n g.1 g.2 : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hm_ge1
  have hinv_nn : (0 : ℝ) ≤ (swapRecipMatrix n g.1 g.2 : ℝ)⁻¹ := by positivity
  have hp0 : 0 ≤ linearSwapProb n k := by
    unfold linearSwapProb; dsimp only [g]; linarith
  have hp1 : linearSwapProb n k ≤ 1 := by
    unfold linearSwapProb; dsimp only [g]; linarith
  unfold linearCircuitAngles
  rw [swapProbOfAngle_eq]
  have hle : Real.sqrt (linearSwapProb n k) ≤ 1 := (Real.sqrt_le_one).mpr hp1
  have hge : -1 ≤ Real.sqrt (linearSwapProb n k) := by
    linarith [Real.sqrt_nonneg (linearSwapProb n k)]
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arcsin hge hle, Real.sq_sqrt hp0]

/-! ### Anti-diagonal reordering and column-to-wire-distance matching -/

/-- Anti-diagonal ordered list of all active coordinates `(r, c)` of `M_n`
(`d = r + c` ascending through even values, `c` ascending within each anti-diagonal). -/
def linearAntiDiagCoords (n : ℕ) : List (Fin (n - 1) × Fin n) :=
  ((List.range n).map fun h =>
    let d := 2 * h
    ((List.finRange n).filterMap fun c =>
      if hr : c.1 ≤ d ∧ d - c.1 < n - 1 then some (⟨d - c.1, hr.2⟩, c) else none)).flatten

/-- Every active coordinate `(r, c)` with `(r + c) % 2 = 0` appears in `linearAllCoords n`. -/
private theorem mem_linearAllCoords_iff (n : ℕ) (g : Fin (n - 1) × Fin n) :
    g ∈ linearAllCoords n ↔ (g.1.1 + g.2.1) % 2 = 0 := by
  simp only [linearAllCoords, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, hg⟩
    simp only [linearColCoords, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq] at hg
    rcases hg with ⟨r, hr, heq⟩
    have h1 : g.1 = r := (congrArg Prod.fst heq).symm
    have h2 : g.2 = c := (congrArg Prod.snd heq).symm
    rw [h1, h2]; exact hr
  · intro hp
    refine ⟨linearColCoords n g.2, ⟨g.2, rfl⟩, ?_⟩
    simp only [linearColCoords, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    exact ⟨g.1, hp, rfl⟩

/-- Every active coordinate `(r, c)` with `(r + c) % 2 = 0` appears in `linearAntiDiagCoords n`. -/
private theorem mem_linearAntiDiagCoords_iff (n : ℕ) (g : Fin (n - 1) × Fin n) :
    g ∈ linearAntiDiagCoords n ↔ (g.1.1 + g.2.1) % 2 = 0 := by
  simp only [linearAntiDiagCoords, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨h, _, rfl⟩, hg⟩
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hg
    rcases hg with ⟨c, hc⟩
    by_cases hr : c.1 ≤ 2 * h ∧ 2 * h - c.1 < n - 1
    · rw [dite_eq_left hr] at hc
      simp only [Option.some.injEq] at hc
      have h1 : g.1.1 = 2 * h - c.1 := (congrArg (fun p => p.1.1) hc).symm
      have h2 : g.2.1 = c.1 := (congrArg (fun p => p.2.1) hc).symm
      omega
    · rw [dite_eq_right hr] at hc; simp at hc
  · intro hp
    have hlt : (g.1.1 + g.2.1) / 2 < n := by have := g.1.2; have := g.2.2; omega
    refine ⟨_, ⟨(g.1.1 + g.2.1) / 2, hlt, rfl⟩, ?_⟩
    simp only [List.mem_filterMap, List.mem_finRange, true_and]
    refine ⟨g.2, ?_⟩
    have hr : g.2.1 ≤ 2 * ((g.1.1 + g.2.1) / 2) ∧
        2 * ((g.1.1 + g.2.1) / 2) - g.2.1 < n - 1 := by have := g.1.2; omega
    rw [dite_eq_left hr]
    congr 1
    apply Prod.ext
    · apply Fin.ext; dsimp; omega
    · rfl

/-- `linearAllCoords n` has no duplicate coordinates. -/
private theorem nodup_linearAllCoords (n : ℕ) : (linearAllCoords n).Nodup := by
  unfold linearAllCoords
  rw [List.nodup_flatten]
  constructor
  · intro L hL
    simp only [List.mem_map] at hL
    rcases hL with ⟨c, _, rfl⟩
    unfold linearColCoords
    exact (List.nodup_finRange (n - 1)).filter _ |>.map (fun _ _ h => congrArg Prod.fst h)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange n)
    intro c₁ c₂ _ _ hne g hg₁ hg₂
    simp only [linearColCoords, List.mem_map] at hg₁ hg₂
    rcases hg₁ with ⟨_, _, rfl⟩
    rcases hg₂ with ⟨_, _, heq⟩
    exact hne (congrArg Prod.snd heq).symm

/-- `linearAntiDiagCoords n` has no duplicate coordinates. -/
private theorem nodup_linearAntiDiagCoords (n : ℕ) : (linearAntiDiagCoords n).Nodup := by
  unfold linearAntiDiagCoords
  rw [List.nodup_flatten]
  constructor
  · intro L hL
    simp only [List.mem_map] at hL
    rcases hL with ⟨h, _, rfl⟩
    change List.Pairwise (· ≠ ·) _
    refine List.Pairwise.filterMap
      (f := fun c : Fin n =>
        if hr : c.1 ≤ 2 * h ∧ 2 * h - c.1 < n - 1 then
          some ((⟨2 * h - c.1, hr.2⟩ : Fin (n - 1)), c)
        else none)
      (R := (· ≠ ·)) ?_ (List.nodup_finRange n)
    intro c₁ c₂ hne g₁ hg₁ g₂ hg₂
    by_cases hr₁ : c₁.1 ≤ 2 * h ∧ 2 * h - c₁.1 < n - 1
    · rw [dite_eq_left hr₁] at hg₁
      simp only [Option.some.injEq] at hg₁
      by_cases hr₂ : c₂.1 ≤ 2 * h ∧ 2 * h - c₂.1 < n - 1
      · rw [dite_eq_left hr₂] at hg₂
        simp only [Option.some.injEq] at hg₂
        intro heq
        subst heq
        exact hne ((congrArg Prod.snd hg₁).trans (congrArg Prod.snd hg₂).symm)
      · rw [dite_eq_right hr₂] at hg₂; simp at hg₂
    · rw [dite_eq_right hr₁] at hg₁; simp at hg₁
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range (n := n))
    intro h₁ h₂ _ _ hne g hg₁ hg₂
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hg₁ hg₂
    rcases hg₁ with ⟨c₁, hc₁⟩
    rcases hg₂ with ⟨c₂, hc₂⟩
    by_cases hr₁ : c₁.1 ≤ 2 * h₁ ∧ 2 * h₁ - c₁.1 < n - 1
    · rw [dite_eq_left hr₁] at hc₁
      simp only [Option.some.injEq] at hc₁
      by_cases hr₂ : c₂.1 ≤ 2 * h₂ ∧ 2 * h₂ - c₂.1 < n - 1
      · rw [dite_eq_left hr₂] at hc₂
        simp only [Option.some.injEq] at hc₂
        have hs1 : g.1.1 + g.2.1 = 2 * h₁ := by
          have a := congrArg (fun p => p.1.1) hc₁
          have b := congrArg (fun p => p.2.1) hc₁
          dsimp at a b; omega
        have hs2 : g.1.1 + g.2.1 = 2 * h₂ := by
          have a := congrArg (fun p => p.1.1) hc₂
          have b := congrArg (fun p => p.2.1) hc₂
          dsimp at a b; omega
        omega
      · rw [dite_eq_right hr₂] at hc₂; simp at hc₂
    · rw [dite_eq_right hr₁] at hc₁; simp at hc₁

/-- Order invariant of `linearAllCoords n`: `a` precedes `b` implies `a.2 ≤ b.2`, and if
`a.2 = b.2` then `a.1 < b.1`. -/
private theorem linearAllCoords_ordered (n : ℕ) {a b : Fin (n - 1) × Fin n}
    (h : ∃ P Q R, linearAllCoords n = P ++ a :: Q ++ b :: R) :
    a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.1.1 < b.1.1) := by
  have hpair : (linearAllCoords n).Pairwise
      fun x y => x.2.1 < y.2.1 ∨ (x.2.1 = y.2.1 ∧ x.1.1 < y.1.1) := by
    unfold linearAllCoords
    rw [List.pairwise_flatten]
    constructor
    · intro L hL
      simp only [List.mem_map] at hL
      rcases hL with ⟨c, _, rfl⟩
      unfold linearColCoords
      rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {r₁ r₂} hr => Or.inr ⟨rfl, hr⟩) ?_
      exact (List.pairwise_lt_finRange (n - 1)).filter _
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {c₁ c₂} hc x hx y hy => ?_) (List.pairwise_lt_finRange n)
      simp only [linearColCoords, List.mem_map] at hx hy
      rcases hx with ⟨_, _, rfl⟩
      rcases hy with ⟨_, _, rfl⟩
      exact Or.inl hc
  rcases h with ⟨P, Q, R, heq⟩
  rw [heq] at hpair
  exact (List.pairwise_append.mp hpair).2.2 a (List.mem_append_right P List.mem_cons_self) b
    List.mem_cons_self

/-- Order invariant of `linearAntiDiagCoords n`: `a` precedes `b` implies `a.1 + a.2 < b.1 + b.2`,
or `a.1 + a.2 = b.1 + b.2 ∧ a.2 < b.2`. -/
private theorem linearAntiDiagCoords_ordered (n : ℕ) {a b : Fin (n - 1) × Fin n}
    (h : ∃ P Q R, linearAntiDiagCoords n = P ++ a :: Q ++ b :: R) :
    a.1.1 + a.2.1 < b.1.1 + b.2.1 ∨ (a.1.1 + a.2.1 = b.1.1 + b.2.1 ∧ a.2.1 < b.2.1) := by
  have hpair : (linearAntiDiagCoords n).Pairwise
      fun x y => x.1.1 + x.2.1 < y.1.1 + y.2.1 ∨
        (x.1.1 + x.2.1 = y.1.1 + y.2.1 ∧ x.2.1 < y.2.1) := by
    unfold linearAntiDiagCoords
    rw [List.pairwise_flatten]
    constructor
    · intro L hL
      simp only [List.mem_map] at hL
      rcases hL with ⟨h, _, rfl⟩
      refine List.Pairwise.filterMap
        (f := fun c : Fin n =>
          if hr : c.1 ≤ 2 * h ∧ 2 * h - c.1 < n - 1 then
            some ((⟨2 * h - c.1, hr.2⟩ : Fin (n - 1)), c)
          else none)
        ?_ (List.pairwise_lt_finRange n)
      intro c₁ c₂ hc x hx y hy
      by_cases hr₁ : c₁.1 ≤ 2 * h ∧ 2 * h - c₁.1 < n - 1
      · rw [dite_eq_left hr₁] at hx
        simp only [Option.some.injEq] at hx
        by_cases hr₂ : c₂.1 ≤ 2 * h ∧ 2 * h - c₂.1 < n - 1
        · rw [dite_eq_left hr₂] at hy
          simp only [Option.some.injEq] at hy
          subst hx; subst hy
          right; refine ⟨by dsimp; omega, hc⟩
        · rw [dite_eq_right hr₂] at hy; simp at hy
      · rw [dite_eq_right hr₁] at hx; simp at hx
    · rw [List.pairwise_map]
      refine List.Pairwise.imp (fun {h₁ h₂} hh x hx y hy => ?_) List.pairwise_lt_range
      simp only [List.mem_filterMap, List.mem_finRange, true_and] at hx hy
      rcases hx with ⟨c₁, hc₁⟩
      rcases hy with ⟨c₂, hc₂⟩
      by_cases hr₁ : c₁.1 ≤ 2 * h₁ ∧ 2 * h₁ - c₁.1 < n - 1
      · rw [dite_eq_left hr₁] at hc₁
        simp only [Option.some.injEq] at hc₁
        by_cases hr₂ : c₂.1 ≤ 2 * h₂ ∧ 2 * h₂ - c₂.1 < n - 1
        · rw [dite_eq_left hr₂] at hc₂
          simp only [Option.some.injEq] at hc₂
          subst hc₁; subst hc₂
          left; dsimp; omega
        · rw [dite_eq_right hr₂] at hc₂; simp at hc₂
      · rw [dite_eq_right hr₁] at hc₁; simp at hc₁
  rcases h with ⟨P, Q, R, heq⟩
  rw [heq] at hpair
  exact (List.pairwise_append.mp hpair).2.2 a (List.mem_append_right P List.mem_cons_self) b
    List.mem_cons_self

/-- Column-major order and anti-diagonal order give the exact same `wireProd` from `1`. -/
theorem wireProd_col_eq_antiDiag (n : ℕ)
    (hred : IsReducedFrom (1 : Equiv.Perm (Fin n)) ((linearAllCoords n).map Prod.fst)) :
    IsReducedFrom (1 : Equiv.Perm (Fin n)) ((linearAntiDiagCoords n).map Prod.fst) ∧
      wireProd (1 : Equiv.Perm (Fin n)) ((linearAllCoords n).map Prod.fst) =
        wireProd (1 : Equiv.Perm (Fin n)) ((linearAntiDiagCoords n).map Prod.fst) := by
  have hperm : (linearAllCoords n).Perm (linearAntiDiagCoords n) :=
    (List.perm_ext_iff_of_nodup (nodup_linearAllCoords n) (nodup_linearAntiDiagCoords n)).mpr
      fun g => by rw [mem_linearAllCoords_iff, mem_linearAntiDiagCoords_iff]
  refine wireProd_eq_of_perm_comm Prod.fst (linearAllCoords n) (linearAntiDiagCoords n)
    hperm (nodup_linearAllCoords n) ?_ 1 hred
  intro a b hab1 hab2
  have ho1 := linearAllCoords_ordered n hab1
  have ho2 := linearAntiDiagCoords_ordered n hab2
  have ha_par : (a.1.1 + a.2.1) % 2 = 0 := by
    rcases hab1 with ⟨P, Q, R, heq⟩
    exact (mem_linearAllCoords_iff n a).mp (by rw [heq]; simp)
  have hb_par : (b.1.1 + b.2.1) % 2 = 0 := by
    rcases hab1 with ⟨P, Q, R, heq⟩
    exact (mem_linearAllCoords_iff n b).mp (by rw [heq]; simp)
  rcases ho1 with hcol_lt | ⟨hcol_eq, hrow_lt⟩
  · rcases ho2 with hsum_lt | ⟨hsum_eq, hcol_gt⟩ <;> omega
  · rcases ho2 with hsum_lt | ⟨hsum_eq, hcol_gt⟩ <;> omega

/-- Exact decomposition of `(linearAntiDiagCoords (n + 1)).map Prod.fst` into
`embedAdjList upper ++ upwardSweep (n + 1) n ++ shiftAdjList lower`, where
`upper ++ lower = (linearAntiDiagCoords n).map Prod.fst`. -/
private theorem antiDiag_decompose (n : ℕ) (hn : 1 ≤ n) :
    ∃ (upper lower : List (Fin (n - 1))),
      (linearAntiDiagCoords (n + 1)).map Prod.fst =
        (embedAdjList upper : List (Fin (n + 1 - 1))) ++ upwardSweep (n + 1) n le_rfl ++
          (shiftAdjList lower : List (Fin (n + 1 - 1))) ∧
      (linearAntiDiagCoords n).map Prod.fst = upper ++ lower := by
  let kMid := n / 2
  let slice (m h : ℕ) : List (Fin (m - 1)) :=
    ((List.finRange m).filterMap fun c =>
      if hr : c.1 ≤ 2 * h ∧ 2 * h - c.1 < m - 1 then some (⟨2 * h - c.1, hr.2⟩, c)
      else none).map Prod.fst
  have hflat : ∀ m, (linearAntiDiagCoords m).map Prod.fst =
      ((List.range m).map (slice m)).flatten := by
    intro m
    simp [linearAntiDiagCoords, slice, List.map_flatten, List.map_map, Function.comp_def]
  have hrange_split : List.range (n + 1) =
      List.range kMid ++ kMid :: (List.range (n - kMid)).map (fun t => kMid + 1 + t) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      have hi_lt : i < n + 1 := by simpa using hi1
      simp only [List.getElem_range]
      by_cases h1 : i < kMid
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases h2 : i = kMid
        · subst h2; simp
        · simp only [List.length_range]
          have hget : ∀ (j : ℕ) (hj : j < (kMid :: (List.range (n - kMid)).map
                (fun t => kMid + 1 + t)).length),
              j = i - kMid - 1 + 1 →
              (kMid :: (List.range (n - kMid)).map (fun t => kMid + 1 + t))[j]'hj =
                ((List.range (n - kMid)).map (fun t => kMid + 1 + t))[i - kMid - 1]'(by
                  simp; omega) := by
            rintro _ _ rfl; rfl
          rw [hget (i - kMid) _ (by omega), List.getElem_map, List.getElem_range]
          omega
  have hrange_n : List.range n =
      List.range kMid ++ (List.range (n - kMid)).map (fun t => kMid + t) := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.getElem_range]
      by_cases h1 : i < kMid
      · rw [List.getElem_append_left (by simp; omega), List.getElem_range]
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_range, List.getElem_map, List.getElem_range]
        omega
  let upper := ((List.range kMid).map (slice n)).flatten
  let lower := (((List.range (n - kMid)).map (fun t => kMid + t)).map (slice n)).flatten
  refine ⟨upper, lower, ?_, ?_⟩
  · rw [hflat (n + 1), hrange_split, List.map_append, List.map_cons, List.flatten_append,
      List.flatten_cons, ← List.append_assoc]
    have hup : ((List.range kMid).map (slice (n + 1))).flatten =
        (embedAdjList upper : List (Fin (n + 1 - 1))) := by
      rw [embedAdjList_eq]
      dsimp only [upper]
      rw [List.map_flatten, List.map_map]
      congr 1
      refine List.map_congr_left fun h hh => ?_
      simp only [List.mem_range] at hh
      have h2h : 2 * h < n - 1 := by omega
      simp only [Function.comp_def, slice, List.map_map]
      rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map,
        List.filterMap_cons, List.filterMap_nil]
      have hlast : (if hr : (Fin.last n : Fin (n + 1)).1 ≤ 2 * h ∧
          2 * h - (Fin.last n : Fin (n + 1)).1 < n + 1 - 1 then
          some ((⟨2 * h - (Fin.last n : Fin (n + 1)).1, hr.2⟩ : Fin (n + 1 - 1)),
            (Fin.last n : Fin (n + 1))) else none) = none := by
        rw [dite_eq_right (by simp only [Fin.val_last]; omega)]
      simp only [hlast, List.append_nil, List.map_filterMap]
      refine List.filterMap_congr fun c _ => ?_
      simp only [Function.comp_def, Fin.val_castSucc]
      by_cases hc : c.1 ≤ 2 * h
      · have hr1 : c.1 ≤ 2 * h ∧ 2 * h - c.1 < n + 1 - 1 := ⟨hc, by omega⟩
        have hr2 : c.1 ≤ 2 * h ∧ 2 * h - c.1 < n - 1 := ⟨hc, by omega⟩
        rw [dite_eq_left hr1, dite_eq_left hr2]; rfl
      · have hr1 : ¬ (c.1 ≤ 2 * h ∧ 2 * h - c.1 < n + 1 - 1) := by omega
        have hr2 : ¬ (c.1 ≤ 2 * h ∧ 2 * h - c.1 < n - 1) := by omega
        rw [dite_eq_right hr1, dite_eq_right hr2]; rfl
    have hmid : slice (n + 1) kMid = upwardSweep (n + 1) n le_rfl := by
      have hlen_sw : ∀ (m : ℕ) (hm : m ≤ n), (upwardSweep (n + 1) m hm).length = m := by
        intro m; induction m with
        | zero => intro _; simp
        | succ m ihm => intro hm; simp [ihm (by omega)]
      have hget_sw : ∀ (m : ℕ) (hm : m ≤ n) (i : ℕ) (hi : i < (upwardSweep (n + 1) m hm).length),
          ((upwardSweep (n + 1) m hm)[i]'hi).1 = m - 1 - i := by
        intro m
        induction m with
        | zero => intro _ i hi; simp at hi
        | succ m ihm =>
          intro hm i hi
          cases i with
          | zero => simp
          | succ i =>
            simp only [upwardSweep_succ, List.getElem_cons_succ]
            have := ihm (by omega) i (by simpa using hi)
            omega
      have hsub : slice (n + 1) kMid =
          (List.finRange n).map fun i => (⟨n - 1 - i.1, by omega⟩ : Fin (n + 1 - 1)) := by
        have hfm_some : ∀ {α β : Type} (f : α → β) (l : List α),
            l.filterMap (fun x => some (f x)) = l.map f := fun f l => by
          induction l with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        dsimp only [slice]
        rw [List.map_filterMap]
        rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hk : 2 * kMid = 2 * m := by dsimp [kMid]; omega
          rw [List.finRange_succ, List.filterMap_cons]
          have h0 : (if hr : (0 : Fin (m + m + 1)).1 ≤ 2 * kMid ∧
              2 * kMid - (0 : Fin (m + m + 1)).1 < m + m + 1 - 1 then
              some ((⟨2 * kMid - (0 : Fin (m + m + 1)).1, hr.2⟩ : Fin (m + m + 1 - 1)),
                (0 : Fin (m + m + 1)))
              else none).map Prod.fst = none := by
            rw [dite_eq_right (by simp; omega)]; rfl
          simp only [h0]
          rw [List.filterMap_map]
          have hall : ∀ i : Fin (m + m),
              ((if hr : (Fin.succ i).1 ≤ 2 * kMid ∧
                  2 * kMid - (Fin.succ i).1 < m + m + 1 - 1 then
                  some ((⟨2 * kMid - (Fin.succ i).1, hr.2⟩ : Fin (m + m + 1 - 1)), Fin.succ i)
                  else none).map Prod.fst) =
              some (⟨m + m - 1 - i.1, by omega⟩ : Fin (m + m + 1 - 1)) := by
            intro i
            have hi := i.2
            have hr : (Fin.succ i).1 ≤ 2 * kMid ∧ 2 * kMid - (Fin.succ i).1 < m + m + 1 - 1 := by
              simp only [Fin.val_succ]; omega
            rw [dite_eq_left hr]
            simp only [Option.map_some, Option.some.injEq]
            apply Fin.ext; simp only [Fin.val_succ]; omega
          simp_rw [Function.comp_def, hall]
          exact hfm_some _ _
        · have hk : 2 * kMid = 2 * m := by dsimp [kMid]; omega
          rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map,
            List.filterMap_cons, List.filterMap_nil]
          have hlast : ((if hr : (Fin.last (2 * m + 1)).1 ≤ 2 * kMid ∧
              2 * kMid - (Fin.last (2 * m + 1)).1 < 2 * m + 1 + 1 - 1 then
              some ((⟨2 * kMid - (Fin.last (2 * m + 1)).1, hr.2⟩ : Fin (2 * m + 1 + 1 - 1)),
                Fin.last (2 * m + 1))
              else none).map Prod.fst) = none := by
            rw [dite_eq_right (by simp; omega)]; rfl
          simp only [Function.comp_def, hlast, List.append_nil]
          have hall : ∀ i : Fin (2 * m + 1),
              ((if hr : (Fin.castSucc i).1 ≤ 2 * kMid ∧
                  2 * kMid - (Fin.castSucc i).1 < 2 * m + 1 + 1 - 1 then
                  some ((⟨2 * kMid - (Fin.castSucc i).1, hr.2⟩ : Fin (2 * m + 1 + 1 - 1)),
                    Fin.castSucc i)
                  else none).map Prod.fst) =
              some (⟨2 * m + 1 - 1 - i.1, by omega⟩ : Fin (2 * m + 1 + 1 - 1)) := by
            intro i
            have hi := i.2
            have hr : (Fin.castSucc i).1 ≤ 2 * kMid ∧
                2 * kMid - (Fin.castSucc i).1 < 2 * m + 1 + 1 - 1 := by
              simp only [Fin.val_castSucc]; omega
            rw [dite_eq_left hr]
            simp only [Option.map_some, Option.some.injEq]
            apply Fin.ext; simp only [Fin.val_castSucc]; omega
          simp_rw [hall]
          exact hfm_some _ _
      rw [hsub]
      apply List.ext_getElem
      · simp [hlen_sw n le_rfl]
      · intro i hi1 hi2
        apply Fin.ext
        rw [hget_sw n le_rfl i hi2]
        simp
    have hlow : (((List.range (n - kMid)).map (fun t => kMid + 1 + t)).map
          (slice (n + 1))).flatten = (shiftAdjList lower : List (Fin (n + 1 - 1))) := by
      rw [shiftAdjList_eq]
      dsimp only [lower]
      rw [List.map_flatten, List.map_map, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun t ht => ?_
      simp only [List.mem_range] at ht
      simp only [Function.comp_def, slice, List.map_filterMap]
      rw [List.finRange_succ, List.filterMap_cons]
      have h0 : ((if hr : (0 : Fin (n + 1)).1 ≤ 2 * (kMid + 1 + t) ∧
          2 * (kMid + 1 + t) - (0 : Fin (n + 1)).1 < n + 1 - 1 then
          some ((⟨2 * (kMid + 1 + t) - (0 : Fin (n + 1)).1, hr.2⟩ : Fin (n + 1 - 1)),
            (0 : Fin (n + 1)))
          else none).map Prod.fst) = none := by
        rw [dite_eq_right (by simp; omega)]; rfl
      simp only [h0]
      rw [List.filterMap_map]
      refine List.filterMap_congr fun c _ => ?_
      simp only [Function.comp_def, Fin.val_succ]
      by_cases hr : c.1 ≤ 2 * (kMid + t) ∧ 2 * (kMid + t) - c.1 < n - 1
      · have hr' : c.1 + 1 ≤ 2 * (kMid + 1 + t) ∧
            2 * (kMid + 1 + t) - (c.1 + 1) < n + 1 - 1 := by omega
        rw [dite_eq_left hr', dite_eq_left hr]
        simp only [Option.map_some, Option.some.injEq]
        apply Fin.ext; dsimp; omega
      · have hr' : ¬ (c.1 + 1 ≤ 2 * (kMid + 1 + t) ∧
            2 * (kMid + 1 + t) - (c.1 + 1) < n + 1 - 1) := by omega
        rw [dite_eq_right hr', dite_eq_right hr]; rfl
    rw [hup, hmid, hlow]
  · rw [hflat n, hrange_n, List.map_append, List.flatten_append]

/-- Exact match: the group-algebra operator `gateListAlg` of `(linearCircuit n)` with
`linearSwapProb n` equals `wireProd 1 ((linearAllCoords n).map Prod.fst)` (and the column-major
list is reduced from `1`). -/
private theorem gateListAlg_linearCircuit_eq_wireProd (n : ℕ) :
    IsReducedFrom (1 : Equiv.Perm (Fin n)) ((linearAllCoords n).map Prod.fst) ∧
      gateListAlg (linearCircuit n).allGates (linearSwapProb n) =
        wireProd (1 : Equiv.Perm (Fin n)) ((linearAllCoords n).map Prod.fst) := by
  have hcol : ∀ (c : Fin n),
      let w := (brickPrefix n c.1)⁻¹
      IsReducedFrom w ((linearColCoords n c).map Prod.fst) ∧
      w * listAdjPerm ((linearColCoords n c).map Prod.fst) = (brickPrefix n (c.1 + 1))⁻¹ ∧
      (∀ r : Fin (n - 1), (r.1 + c.1) % 2 = 0 →
        ((w ⟨r.1 + 1, by omega⟩).1 : ℕ) - (w ⟨r.1, by omega⟩).1 + 1 = swapRecipMatrix n r c ∧
        (w ⟨r.1, by omega⟩).1 < (w ⟨r.1 + 1, by omega⟩).1) := by
    intro c
    let w := (brickPrefix n c.1)⁻¹
    have hw_val : ∀ r : Fin (n - 1), (r.1 + c.1) % 2 = 0 →
        (w ⟨r.1, by omega⟩).1 = (if c.1 ≤ r.1 then r.1 - c.1 else c.1 - r.1 - 1) ∧
        (w ⟨r.1 + 1, by omega⟩).1 =
          (if r.1 + c.1 + 1 < n then r.1 + c.1 + 1 else 2 * n - 2 - r.1 - c.1) := by
      intro r hpar
      have hr := r.2; have hc := c.2
      constructor
      · let xL : Fin n := ⟨if c.1 ≤ r.1 then r.1 - c.1 else c.1 - r.1 - 1, by split_ifs <;> omega⟩
        suffices h : brickPrefix n c.1 xL = ⟨r.1, by omega⟩ by
          have : w ⟨r.1, by omega⟩ = xL := (Equiv.symm_apply_eq _).mpr h.symm
          rw [this]
        apply Fin.ext
        rw [brickPrefix_apply n c.1 (by omega) xL]
        dsimp [xL]
        by_cases hcr : c.1 ≤ r.1
        · simp only [hcr, ↓reduceIte, show (r.1 - c.1) % 2 = 0 by omega, circleFold_eq,
            Nat.mod_eq_of_lt (show r.1 - c.1 + c.1 < 2 * n by omega),
            show r.1 - c.1 + c.1 < n by omega]
          omega
        · simp only [hcr, ↓reduceIte, show ¬ (c.1 - r.1 - 1) % 2 = 0 by omega, circleFold_eq,
            Nat.mod_eq_of_lt (show c.1 - r.1 - 1 + 2 * n - c.1 < 2 * n by omega),
            show ¬ (c.1 - r.1 - 1 + 2 * n - c.1 < n) by omega]
          omega
      · let xR : Fin n :=
          ⟨if r.1 + c.1 + 1 < n then r.1 + c.1 + 1 else 2 * n - 2 - r.1 - c.1, by
            split_ifs <;> omega⟩
        suffices h : brickPrefix n c.1 xR = ⟨r.1 + 1, by omega⟩ by
          have : w ⟨r.1 + 1, by omega⟩ = xR := (Equiv.symm_apply_eq _).mpr h.symm
          rw [this]
        apply Fin.ext
        rw [brickPrefix_apply n c.1 (by omega) xR]
        dsimp [xR]
        by_cases hlt : r.1 + c.1 + 1 < n
        · have heq : r.1 + c.1 + 1 + 2 * n - c.1 = (r.1 + 1) + 2 * n := by omega
          simp only [hlt, ↓reduceIte, show ¬ (r.1 + c.1 + 1) % 2 = 0 by omega, circleFold_eq,
            heq, Nat.add_mod_right, Nat.mod_eq_of_lt (show r.1 + 1 < 2 * n by omega),
            show r.1 + 1 < n by omega]
        · simp only [hlt, ↓reduceIte, show (2 * n - 2 - r.1 - c.1) % 2 = 0 by omega,
            circleFold_eq,
            Nat.mod_eq_of_lt (show 2 * n - 2 - r.1 - c.1 + c.1 < 2 * n by omega),
            show ¬ (2 * n - 2 - r.1 - c.1 + c.1 < n) by omega]
          omega
    have hmatch : ∀ r : Fin (n - 1), (r.1 + c.1) % 2 = 0 →
        ((w ⟨r.1 + 1, by omega⟩).1 : ℕ) - (w ⟨r.1, by omega⟩).1 + 1 = swapRecipMatrix n r c ∧
        (w ⟨r.1, by omega⟩).1 < (w ⟨r.1 + 1, by omega⟩).1 := by
      intro r hpar
      obtain ⟨hL, hR⟩ := hw_val r hpar
      rw [hL, hR, swapRecipMatrix_eq_min]
      simp only [hpar, ↓reduceIte]
      have hr := r.2; have hc := c.2
      split_ifs <;> omega
    have hdisj_col : ∀ (l : List (Fin (n - 1))),
        (∀ r ∈ l, (r.1 + c.1) % 2 = 0) →
        l.Pairwise (fun a b => a.1 + 1 < b.1) →
        ∀ u : Equiv.Perm (Fin n),
          (∀ r ∈ l, u ⟨r.1, by omega⟩ = w ⟨r.1, by omega⟩ ∧
            u ⟨r.1 + 1, by omega⟩ = w ⟨r.1 + 1, by omega⟩) →
          IsReducedFrom u l := by
      intro l
      induction l with
      | nil => intro _ _ _ _; exact isReducedFrom_nil _
      | cons a rest ihl =>
        intro hpar hpw u hu
        have ha_eq := hu a List.mem_cons_self
        have ha_inc := (hmatch a (hpar a List.mem_cons_self)).2
        rw [isReducedFrom_cons]
        refine ⟨by rw [ha_eq.1, ha_eq.2]; exact ha_inc, ?_⟩
        refine ihl (fun r hr => hpar r (List.mem_cons_of_mem a hr)) (List.pairwise_cons.mp hpw).2
          (u * adjSwap n a) ?_
        intro r hr
        have hlt : a.1 + 1 < r.1 := (List.pairwise_cons.mp hpw).1 r hr
        have hf0 : adjSwap n a ⟨r.1, by omega⟩ = ⟨r.1, by omega⟩ :=
          Fin.ext (by rw [adjSwap_apply]; dsimp; split_ifs <;> omega)
        have hf1 : adjSwap n a ⟨r.1 + 1, by omega⟩ = ⟨r.1 + 1, by omega⟩ :=
          Fin.ext (by rw [adjSwap_apply]; dsimp; split_ifs <;> omega)
        simp only [Equiv.Perm.mul_apply, hf0, hf1]
        exact hu r (List.mem_cons_of_mem a hr)
    have hmap_col : (linearColCoords n c).map Prod.fst =
        (List.finRange (n - 1)).filter fun r => decide ((r.1 + c.1) % 2 = 0) := by
      simp [linearColCoords, List.map_map, Function.comp_def]
    have hred_col : IsReducedFrom w ((linearColCoords n c).map Prod.fst) := by
      rw [hmap_col]
      refine hdisj_col _ (fun r hr => by simpa using (List.mem_filter.mp hr).2) ?_ w
        (fun _ _ => ⟨rfl, rfl⟩)
      have h1 := (List.pairwise_lt_finRange (n - 1)).filter (fun r => decide ((r.1 + c.1) % 2 = 0))
      refine List.Pairwise.imp_of_mem ?_ h1
      intro a b ha hb hab
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
      omega
    have hlayer_eq : listAdjPerm ((linearColCoords n c).map Prod.fst) =
        if c.1 % 2 = 0 then brickOddPerm n else brickEvenPerm n := by
      rw [hmap_col]
      have hget_par : ∀ (m i : ℕ) (hi : i < ((List.finRange m).filter fun r =>
          decide ((r.1 + c.1) % 2 = 0)).length),
          (((List.finRange m).filter fun r =>
            decide ((r.1 + c.1) % 2 = 0))[i]'hi).1 =
            if c.1 % 2 = 0 then 2 * i else 2 * i + 1 := by
        intro m
        induction m with
        | zero => intro i hi; simp at hi
        | succ m ihm =>
          intro i hi
          have hval_eq : ∀ (L₁ L₂ : List (Fin (m + 1))) (h : L₁ = L₂) (j : ℕ)
              (hj1 : j < L₁.length), (L₁[j]'hj1).1 = (L₂[j]'(h ▸ hj1)).1 := by
            rintro _ _ rfl _ _; rfl
          by_cases hlast : (m + c.1) % 2 = 0
          · have hfilt_eq : (List.finRange (m + 1)).filter (fun r => decide ((r.1 + c.1) % 2 = 0)) =
                ((List.finRange m).filter (fun r => decide ((r.1 + c.1) % 2 = 0))).map Fin.castSucc
                  ++ [Fin.last m] := by
              rw [List.finRange_succ_last, List.filter_append, List.filter_map,
                List.filter_singleton]
              have hcomp : ((fun r : Fin (m + 1) => decide ((r.1 + c.1) % 2 = 0)) ∘ Fin.castSucc) =
                  (fun r : Fin m => decide ((r.1 + c.1) % 2 = 0)) := rfl
              rw [hcomp]
              simp [Fin.val_last, hlast]
            rw [hval_eq _ _ hfilt_eq i hi]
            by_cases hlt : i < ((List.finRange m).filter fun r =>
                decide ((r.1 + c.1) % 2 = 0)).length
            · rw [List.getElem_append_left (by simpa using hlt), List.getElem_map]
              exact ihm i hlt
            · rw [List.getElem_append_right (by simpa using hlt)]
              have hi' : i < ((List.finRange m).filter (fun r =>
                    decide ((r.1 + c.1) % 2 = 0))).length + 1 := by
                have := hfilt_eq ▸ hi
                simpa using this
              have hlen_m := length_filter_parity m c.1
              have hsub : i - (((List.finRange m).filter (fun r =>
                    decide ((r.1 + c.1) % 2 = 0))).map Fin.castSucc).length = 0 := by
                simp only [List.length_map]; omega
              simp only [hsub, List.getElem_cons_zero, Fin.val_last]
              split_ifs at hlen_m ⊢ <;> omega
          · have hfilt_eq : (List.finRange (m + 1)).filter (fun r => decide ((r.1 + c.1) % 2 = 0)) =
                ((List.finRange m).filter (fun r =>
                  decide ((r.1 + c.1) % 2 = 0))).map Fin.castSucc := by
              rw [List.finRange_succ_last, List.filter_append, List.filter_map,
                List.filter_singleton]
              have hcomp : ((fun r : Fin (m + 1) => decide ((r.1 + c.1) % 2 = 0)) ∘ Fin.castSucc) =
                  (fun r : Fin m => decide ((r.1 + c.1) % 2 = 0)) := rfl
              rw [hcomp]
              simp [Fin.val_last, hlast]
            rw [hval_eq _ _ hfilt_eq i hi, List.getElem_map]
            exact ihm i (by have := hfilt_eq ▸ hi; simpa using this)
      by_cases hcp : c.1 % 2 = 0
      · simp only [hcp, ↓reduceIte, brickOddPerm_eq]
        congr 1
        apply List.ext_getElem
        · have hl := length_linearColCoords n c
          unfold linearColCoords at hl
          rw [List.length_map] at hl
          simp only [hcp, ↓reduceIte] at hl
          simpa using hl
        · intro i hi1 hi2
          apply Fin.ext
          rw [hget_par (n - 1) i hi1]
          simp [hcp]
      · simp only [hcp, ↓reduceIte, brickEvenPerm_eq]
        congr 1
        apply List.ext_getElem
        · have hl := length_linearColCoords n c
          unfold linearColCoords at hl
          rw [List.length_map] at hl
          simp only [hcp, ↓reduceIte] at hl
          simpa using hl
        · intro i hi1 hi2
          apply Fin.ext
          rw [hget_par (n - 1) i hi1]
          simp [hcp]
    have hstep_perm : w * listAdjPerm ((linearColCoords n c).map Prod.fst) =
        (brickPrefix n (c.1 + 1))⁻¹ := by
      rw [hlayer_eq, brickPrefix_succ, mul_inv_rev]
      have ho : (brickOddPerm n)⁻¹ = brickOddPerm n := by
        rw [inv_eq_iff_mul_eq_one, brickOddPerm_mul_self]
      have he : (brickEvenPerm n)⁻¹ = brickEvenPerm n := by
        rw [inv_eq_iff_mul_eq_one, brickEvenPerm_mul_self]
      by_cases hcp : c.1 % 2 = 0 <;> simp [w, hcp, ho, he]
    exact ⟨hred_col, hstep_perm, hmatch⟩
  let coordsAlg (coords : List (Fin (n - 1) × Fin n)) : MonoidAlgebra ℝ (Equiv.Perm (Fin n)) :=
    gateListAlg (coords.map coordToPair) (fun k =>
      let g := coords.get ⟨k.1, lt_of_lt_of_eq k.2 (by rw [List.length_map])⟩
      1 - (swapRecipMatrix n g.1 g.2 : ℝ)⁻¹)
  have hcoordsAlg_append : ∀ L₁ L₂,
      coordsAlg (L₁ ++ L₂) = coordsAlg L₂ * coordsAlg L₁ := by
    intro L₁
    induction L₁ with
    | nil =>
      intro L₂
      have hnil : coordsAlg [] = 1 := by
        dsimp only [coordsAlg]
        change gateListAlg [] _ = 1
        exact gateListAlg_nil _
      rw [List.nil_append, hnil, mul_one]
    | cons g rest ih =>
      intro L₂
      have hcons : ∀ L : List (Fin (n - 1) × Fin n),
          coordsAlg (g :: L) = coordsAlg L *
            pairSwapAlg (coordToPair g).1 (coordToPair g).2
              (1 - (swapRecipMatrix n g.1 g.2 : ℝ)⁻¹) := fun L => by
        dsimp only [coordsAlg]
        change gateListAlg (coordToPair g :: L.map coordToPair) _ = _
        rw [gateListAlg_cons]
        rfl
      rw [List.cons_append, hcons (rest ++ L₂), hcons rest, ih L₂, mul_assoc]
  have hcol_alg : ∀ (c : Fin n),
      coordsAlg (linearColCoords n c) =
        wireProd (brickPrefix n c.1)⁻¹ ((linearColCoords n c).map Prod.fst) := by
    intro c
    obtain ⟨_, _, hmatch⟩ := hcol c
    let w := (brickPrefix n c.1)⁻¹
    suffices h : ∀ (l : List (Fin (n - 1))) (u : Equiv.Perm (Fin n)),
        (∀ r ∈ l, (r.1 + c.1) % 2 = 0) →
        l.Pairwise (fun a b => a.1 + 1 < b.1) →
        (∀ r ∈ l, u ⟨r.1, by omega⟩ = w ⟨r.1, by omega⟩ ∧
          u ⟨r.1 + 1, by omega⟩ = w ⟨r.1 + 1, by omega⟩) →
        coordsAlg (l.map fun r => (r, c)) = wireProd u l by
      have hspec := h ((List.finRange (n - 1)).filter fun r => decide ((r.1 + c.1) % 2 = 0)) w
        (fun r hr => by simpa using (List.mem_filter.mp hr).2)
        (by
          have h1 := (List.pairwise_lt_finRange (n - 1)).filter
            (fun r => decide ((r.1 + c.1) % 2 = 0))
          refine List.Pairwise.imp_of_mem ?_ h1
          intro a b ha hb hab
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha hb
          omega)
        (fun _ _ => ⟨rfl, rfl⟩)
      simpa [linearColCoords, List.map_map, Function.comp_def] using hspec
    intro l
    induction l with
    | nil =>
      intro u _ _ _
      rw [wireProd_nil]
      exact gateListAlg_nil _
    | cons a rest ihl =>
      intro u hpar hpw hu
      dsimp only [coordsAlg]
      change gateListAlg (coordToPair (a, c) :: ((rest.map fun r => (r, c)).map coordToPair)) _ = _
      rw [gateListAlg_cons, wireProd_cons]
      have ha_eq := hu a List.mem_cons_self
      have ha_m := hmatch a (hpar a List.mem_cons_self)
      have hwt : (((u ⟨a.1 + 1, by omega⟩).1 : ℝ) - ((u ⟨a.1, by omega⟩).1 : ℝ) + 1) =
          (swapRecipMatrix n a c : ℝ) := by
        rw [ha_eq.1, ha_eq.2]
        have hnat := ha_m.1
        have hlt := ha_m.2
        have hcast : ((swapRecipMatrix n a c : ℕ) : ℝ) =
            ((((w ⟨a.1 + 1, by omega⟩).1 - (w ⟨a.1, by omega⟩).1 + 1 : ℕ)) : ℝ) := by
          rw [hnat]
        rw [hcast, Nat.cast_add, Nat.cast_one, Nat.cast_sub (le_of_lt hlt)]
      rw [hwt]
      have hih := ihl (u * adjSwap n a) (fun r hr => hpar r (List.mem_cons_of_mem a hr))
        (List.pairwise_cons.mp hpw).2 (by
          intro r hr
          have hlt : a.1 + 1 < r.1 := (List.pairwise_cons.mp hpw).1 r hr
          have hf0 : adjSwap n a ⟨r.1, by omega⟩ = ⟨r.1, by omega⟩ :=
            Fin.ext (by rw [adjSwap_apply]; dsimp; split_ifs <;> omega)
          have hf1 : adjSwap n a ⟨r.1 + 1, by omega⟩ = ⟨r.1 + 1, by omega⟩ :=
            Fin.ext (by rw [adjSwap_apply]; dsimp; split_ifs <;> omega)
          simp only [Equiv.Perm.mul_apply, hf0, hf1]
          exact hu r (List.mem_cons_of_mem a hr))
      have hfactor : pairSwapAlg (coordToPair (a, c)).1 (coordToPair (a, c)).2
          (1 - (swapRecipMatrix n a c : ℝ)⁻¹) =
          adjSwapAlg n a (swapRecipMatrix n a c : ℝ) := by
        rw [adjSwapAlg_eq, pairSwapAlg_eq, adjSwap_eq]
        dsimp [coordToPair]
        simp
      rw [← hih]
      congr 1
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n),
      let coords := (((List.finRange k).map fun c => linearColCoords n ⟨c.1, by omega⟩)).flatten
      IsReducedFrom (1 : Equiv.Perm (Fin n)) (coords.map Prod.fst) ∧
      listAdjPerm (coords.map Prod.fst) = (brickPrefix n k)⁻¹ ∧
      coordsAlg coords = wireProd (1 : Equiv.Perm (Fin n)) (coords.map Prod.fst) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (((List.finRange 0).map fun c =>
          linearColCoords n ⟨c.1, by omega⟩)).flatten = [] := rfl
      dsimp only
      rw [h0, List.map_nil]
      refine ⟨isReducedFrom_nil _, by simp, ?_⟩
      rw [wireProd_nil]
      dsimp only [coordsAlg]
      change gateListAlg [] _ = 1
      exact gateListAlg_nil _
    | succ k ih =>
      intro hk
      obtain ⟨hred_prev, hperm_prev, halg_prev⟩ := ih (by omega)
      obtain ⟨hred_c, hperm_c, _⟩ := hcol ⟨k, hk⟩
      have hcat : (((List.finRange (k + 1)).map fun c =>
            linearColCoords n ⟨c.1, by omega⟩)).flatten =
          (((List.finRange k).map fun c =>
            linearColCoords n ⟨c.1, by omega⟩)).flatten ++ linearColCoords n ⟨k, hk⟩ := by
        rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.flatten_append,
          List.flatten_singleton, List.map_map]
        rfl
      dsimp only
      rw [hcat, List.map_append, isReducedFrom_append, listAdjPerm_append,
        hcoordsAlg_append, wireProd_append, one_mul, hperm_prev]
      refine ⟨⟨hred_prev, hred_c⟩, hperm_c, ?_⟩
      rw [halg_prev, hcol_alg ⟨k, hk⟩]
  obtain ⟨hred_all, _, halg_all⟩ := hprefix n le_rfl
  have hcoords_eq : (((List.finRange n).map fun c => linearColCoords n ⟨c.1, c.2⟩)).flatten =
      linearAllCoords n := rfl
  rw [hcoords_eq] at hred_all halg_all
  refine ⟨hred_all, ?_⟩
  rw [← halg_all]
  dsimp only [coordsAlg]
  have hall := linearCircuit_allGates_eq n
  have hgl : ∀ (gs : List (Fin n × Fin n)) (hgs : gs = (linearAllCoords n).map coordToPair)
      (p : Fin gs.length → ℝ)
      (hp : ∀ k : Fin gs.length, p k =
        let g := (linearAllCoords n).get
          ⟨k.1, lt_of_lt_of_eq k.2 (by rw [hgs, List.length_map])⟩
        1 - (swapRecipMatrix n g.1 g.2 : ℝ)⁻¹),
      gateListAlg gs p =
        gateListAlg ((linearAllCoords n).map coordToPair) (fun k =>
          let g := (linearAllCoords n).get
            ⟨k.1, lt_of_lt_of_eq k.2 (by rw [List.length_map])⟩
          1 - (swapRecipMatrix n g.1 g.2 : ℝ)⁻¹) := by
    intro gs hgs p hp
    subst hgs
    congr 1
    funext k
    exact hp k
  exact hgl (linearCircuit n).allGates hall (linearSwapProb n) (fun k => rfl)

/-- **Core algebraic uniformity theorem**: `wireProd 1 ((linearAntiDiagCoords n).map Prod.fst) =
uniformPermAlg n` for every `n ≥ 1`, proved by induction on `n` via `antiDiag_decompose`,
`wireProd_sweep_append_shift`, and `fyProd_mul_prefixUniformAlg_eq_succ`. -/
private theorem wireProd_antiDiag_eq_uniform (n : ℕ) (hn : 1 ≤ n) :
    wireProd (1 : Equiv.Perm (Fin n)) ((linearAntiDiagCoords n).map Prod.fst) =
      uniformPermAlg n ∧
    listAdjPerm ((linearAntiDiagCoords n).map Prod.fst) = revPerm n := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hempty : linearAntiDiagCoords 1 = [] := by decide
      rw [hempty]
      constructor
      · ext π
        have hπ : π = 1 := by apply Equiv.Perm.ext; intro x; apply Fin.ext; omega
        subst hπ
        rw [List.map_nil, wireProd_nil, coeff_uniformPermAlg]
        simp [MonoidAlgebra.one_def]
      · apply Equiv.Perm.ext; intro x; apply Fin.ext; omega
    | succ k =>
      let n := k + 1
      have hn1 : 1 ≤ n := by omega
      obtain ⟨hih_alg, hih_perm⟩ := ih hn1
      obtain ⟨upper, lower, hdecomp_succ, hdecomp_n⟩ := antiDiag_decompose n hn1
      have hred_n : IsReducedFrom (1 : Equiv.Perm (Fin n))
          ((linearAntiDiagCoords n).map Prod.fst) :=
        (wireProd_col_eq_antiDiag n (gateListAlg_linearCircuit_eq_wireProd n).1).1
      rw [hdecomp_n, isReducedFrom_append] at hred_n
      have hperm_up : listAdjPerm (embedAdjList upper) = embedPerm n (listAdjPerm upper) :=
        listAdjPerm_embedAdjList upper
      let w_up : Equiv.Perm (Fin (n + 1)) := embedPerm n (listAdjPerm upper)
      have hw_up_max : (w_up ⟨n, by omega⟩).1 = n := by simp [w_up, embedPerm_apply]
      have hred_low_emb : IsReducedFrom w_up (embedAdjList lower : List (Fin (n + 1 - 1))) := by
        have h := (wireProd_embedAdjList (listAdjPerm upper) lower).1
        exact h.mpr (by simpa [one_mul] using hred_n.2)
      obtain ⟨_, hslide⟩ := wireProd_sweep_append_shift w_up lower hw_up_max hred_low_emb
      have hwire_eq : wireProd (1 : Equiv.Perm (Fin (n + 1)))
            ((linearAntiDiagCoords (n + 1)).map Prod.fst) =
          fyProd (n + 1) n le_rfl * embedAlg n (uniformPermAlg n) := by
        rw [hdecomp_succ, List.append_assoc, wireProd_append, one_mul, hperm_up]
        change wireProd w_up (upwardSweep (n + 1) n le_rfl ++
              (shiftAdjList lower : List (Fin (n + 1 - 1)))) *
            wireProd 1 (embedAdjList upper : List (Fin (n + 1 - 1))) = _
        rw [hslide,
          show w_up = 1 * listAdjPerm (embedAdjList upper : List (Fin (n + 1 - 1))) by
            rw [one_mul, hperm_up],
          ← wireProd_append, ← List.append_assoc,
          wireProd_append _ ((embedAdjList upper : List (Fin (n + 1 - 1))) ++
            (embedAdjList lower : List (Fin (n + 1 - 1)))), one_mul]
        have hemb_app : (embedAdjList upper : List (Fin (n + 1 - 1))) ++
            (embedAdjList lower : List (Fin (n + 1 - 1))) =
            (embedAdjList (upper ++ lower) : List (Fin (n + 1 - 1))) := by
          simp only [embedAdjList_eq, List.map_append]
        rw [hemb_app, ← hdecomp_n, listAdjPerm_embedAdjList, hih_perm,
          wireProd_sweep_revPerm_eq_fyProd n]
        have hwp := (wireProd_embedAdjList (1 : Equiv.Perm (Fin n))
          ((linearAntiDiagCoords n).map Prod.fst)).2
        rw [map_one] at hwp
        rw [hwp, hih_alg]
      have hperm_full : listAdjPerm ((linearAntiDiagCoords (n + 1)).map Prod.fst) =
          revPerm (n + 1) := by
        rw [hdecomp_succ, List.append_assoc, listAdjPerm_append, listAdjPerm_sweep_append_shift,
          listAdjPerm_append, ← mul_assoc, ← listAdjPerm_append,
          show (embedAdjList upper : List (Fin (n + 1 - 1))) ++
              (embedAdjList lower : List (Fin (n + 1 - 1))) =
              (embedAdjList (upper ++ lower) : List (Fin (n + 1 - 1))) by
            simp only [embedAdjList_eq, List.map_append],
          ← hdecomp_n, listAdjPerm_embedAdjList, hih_perm]
        have hsw_act : ∀ (m : ℕ) (hm : m ≤ n) (x : Fin (n + 1)),
            (listAdjPerm (upwardSweep (n + 1) m hm) x).1 =
              if x.1 = 0 then m else if x.1 ≤ m then x.1 - 1 else x.1 := by
          intro m
          induction m with
          | zero =>
            intro _ x
            simp only [upwardSweep_zero, listAdjPerm_nil, Equiv.Perm.one_apply]
            split_ifs <;> omega
          | succ m ihm =>
            intro hm x
            simp only [upwardSweep_succ, listAdjPerm_cons, Equiv.Perm.mul_apply, adjSwap_apply,
              ihm (by omega)]
            split_ifs <;> omega
        ext x
        simp only [Equiv.Perm.mul_apply, revPerm_apply, embedPerm_apply]
        have hx_sw := hsw_act n le_rfl x
        have hx2 := x.2
        by_cases hx0 : x.1 = 0
        · simp only [hx0, ↓reduceIte] at hx_sw
          have hnot : ¬ (listAdjPerm (upwardSweep (n + 1) n le_rfl) x).1 < n := by omega
          simp only [hnot, ↓reduceDIte, Fin.val_last]
          omega
        · simp only [hx0, show x.1 ≤ n by omega, ↓reduceIte] at hx_sw
          have hlt : (listAdjPerm (upwardSweep (n + 1) n le_rfl) x).1 < n := by omega
          simp only [hlt, ↓reduceDIte]
          omega
      constructor
      · rw [hwire_eq, embedAlg_uniformPermAlg_eq_prefixUniformAlg,
          fyProd_mul_prefixUniformAlg_eq_succ (n := n + 1) (k := n) le_rfl (by omega),
          prefixUniformAlg_full_eq_uniformPermAlg]
      · exact hperm_full

/-! ### Headline Theorems: Proof of Conjecture 1 and Observation 1 for ALL `n ≥ 1` -/

/-- **Proof of Conjecture 1 (exact permutation uniformity)** (`main.tex:300-302`):
for EVERY `n ≥ 1`, the recursive linear-topology swap matrix `M_n` induces the exact uniform
probability distribution `1 / n!` over all `n!` permutations in `S_n`. -/
theorem linear_swapMatrix_uniform (n : ℕ) (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    pcsPermProb (linearCircuit n).allGates (linearSwapProb n) π = (Nat.factorial n : ℝ)⁻¹ := by
  revert π
  rw [← gateListAlg_eq_uniformPermAlg_iff]
  obtain ⟨hred, hcol⟩ := gateListAlg_linearCircuit_eq_wireProd n
  rw [hcol, (wireProd_col_eq_antiDiag n hred).2, (wireProd_antiDiag_eq_uniform n hn).1]

/-- **Proof of Conjecture 1 (angle-parameterized uniformity)** (`main.tex:300-302`):
under the Pauli-`Y` rotation angles `linearCircuitAngles n`, the induced permutation
distribution is exact uniform `1 / n!` for every `n ≥ 1`. -/
theorem linearCircuit_angles_uniform (n : ℕ) (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    pcsPermProb (linearCircuit n).allGates
      (fun k => swapProbOfAngle (linearCircuitAngles n k)) π = (Nat.factorial n : ℝ)⁻¹ := by
  have hfun : (fun k => swapProbOfAngle (linearCircuitAngles n k)) = linearSwapProb n :=
    funext (swapProbOfAngle_linearCircuitAngles n)
  rw [hfun]
  exact linear_swapMatrix_uniform n hn π

/-- **Proof of Conjecture 1 (coherent uniform superposition, Definition 1)**
(`main.tex:120-130, 300-302`): for every `n ≥ 1`, the linear-topology quantum circuit unitary
constructed from `M_n` satisfies Definition 1 (`GeneratesUniformPermSuperposition`) on every
product state `ψ`, using `n(n-1)/2` controlled-SWAP gates, `n(n-1)/2` ancillary qubits, and
circuit depth `n` (`1` for `n = 2`), strictly on `pathGraph n`. -/
theorem linearCircuit_generatesUniformPermSuperposition {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : Fin n → EuclideanSpace ℂ ι) :
    GeneratesUniformPermSuperposition
      (pcsCircuitUnitary (linearCircuit n).allGates (linearCircuitAngles n))
      (ket (fun _ : Fin (linearCircuit n).allGates.length => false)) ψ :=
  generatesUniformPermSuperposition_of_uniform _ _ (linearCircuit_angles_uniform n hn) ψ

/-- **Proof of Observation 1 & Conjecture 1 (exact zero trace-distance channel cost)**
(`main.tex:294-302`): for every `n ≥ 1` (extending Observation 1 from `n ≤ 12` to all `n`),
the trace-distance channel cost `ℒ(Θ)` of Eq. (`eq:costfunction`) is identically `0`. -/
theorem linearCircuit_channelCost_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    channelCost ι (linearCircuit n).allGates (linearCircuitAngles n) = 0 :=
  channelCost_eq_zero_of_uniform ι _ _ (linearCircuit_angles_uniform n hn)

/-- **Proof of Conjecture 1 (exact zero Frobenius projection loss)** (`main.tex:221-225, 273`):
for every `n ≥ 1` and every representation `U`, the projection loss `ℒ_proj(Θ)` is identically
`0`. -/
theorem linearCircuit_projLoss_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {α : Type*} [Fintype α] (U : Equiv.Perm (Fin n) → Matrix α α ℂ) :
    projLoss U (linearCircuit n).allGates (linearCircuitAngles n) = 0 :=
  projLoss_eq_zero_of_uniform U _ _ (linearCircuit_angles_uniform n hn)

/-- Full Conjecture 1 resource-and-uniformity summary (`main.tex:300-302`):
exact uniform distribution, size `n(n-1)/2`, depth `n`, linear nearest-neighbor admissibility,
and disjoint matching layers for all `n ≥ 1`. -/
theorem conjecture1_linear_uniform_generator (n : ℕ) (hn : 1 ≤ n) :
    (∀ π : Equiv.Perm (Fin n),
      pcsPermProb (linearCircuit n).allGates
        (fun k => swapProbOfAngle (linearCircuitAngles n k)) π = (Nat.factorial n : ℝ)⁻¹) ∧
    (linearCircuit n).size = n * (n - 1) / 2 ∧
    (linearCircuit n).depth = n ∧
    (linearCircuit n).AdmissibleOn (pathGraph n) ∧
    (linearCircuit n).HasDisjointLayers :=
  ⟨linearCircuit_angles_uniform n hn, linearCircuit_size n, linearCircuit_depth n,
   linearCircuit_admissible n, linearCircuit_hasDisjointLayers n⟩

/-- Non-degenerate intended-domain witness for Conjecture 1 on `n = 4`, `ι = Fin 4`:
`linearCircuit 4` is nearest-neighbor on `pathGraph 4` with disjoint layers, size `6`, depth `4`,
generates a coherent uniform superposition with orthonormal ancillas over all `24` permutations
in `S₄`, and achieves zero trace-distance channel cost and zero regular-representation loss. -/
theorem witness_linear4_nondegenerate :
    (linearCircuit 4).AdmissibleOn (pathGraph 4) ∧
    (linearCircuit 4).HasDisjointLayers ∧
    (linearCircuit 4).size = 6 ∧
    (linearCircuit 4).depth = 4 ∧
    GeneratesUniformPermSuperposition
      (pcsCircuitUnitary (linearCircuit 4).allGates (linearCircuitAngles 4))
      (ket (fun _ : Fin (linearCircuit 4).allGates.length => false))
      (fun i : Fin 4 => ket i) ∧
    channelCost (Fin 4) (linearCircuit 4).allGates (linearCircuitAngles 4) = 0 ∧
    projLoss (regularRepMatrix 4) (linearCircuit 4).allGates (linearCircuitAngles 4) = 0 :=
  ⟨linearCircuit_admissible 4, linearCircuit_hasDisjointLayers 4,
   linearCircuit_size 4, linearCircuit_depth 4,
   linearCircuit_generatesUniformPermSuperposition (by omega) (fun i : Fin 4 => ket i),
   linearCircuit_channelCost_eq_zero (by omega) (Fin 4),
   linearCircuit_projLoss_eq_zero (by omega) (regularRepMatrix 4)⟩

end Papers.arxiv_2606_10230
