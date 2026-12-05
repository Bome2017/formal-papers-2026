module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, "The Quantum Query
   Complexity of Finding a Tarski Fixed Point on the 2D Grid", arXiv:2604.08223,
   https://arxiv.org/abs/2604.08223. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_08223.ChunkedSpine
public import Papers.arxiv_2604_08223.OrderedSearch

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hard `TARSKI(n', 2)` Herringbone Instances `\mathcal{T}(n')` (`§4.3`, Appendix D)

This module formalizes Definition 12 (`def:tarski-instances`, `main.tex:568-581`) and the chunk
boundary equivalence (`eq:tarski-D-equals-NOS-for-chunk-boundary`, `main.tex:1121-1133`) connecting
the hard `TARSKI(n', 2)` instances `\mathcal{T}(n')` (`n' = n(n^2 + n - 1)`) to `NOS_{n+1, n}`:

* `tarskiChunkBound`: chunk boundary coordinate sum `\textsc{Bound}(i)`.
* `tarskiHardFn` and `tarskiHardInstances`: herringbone functions
  `h^{\vec{s}_C, \textsc{Bound}(\ell)}` forming `\mathcal{T}(n')`.
* `tarskiHardFn_eq_at_chunkBound_iff` and `tarskiHardFn_injective`: exact match between querying
  `B^{\textsc{Bound}(i)}_j` in `\mathcal{T}(n')` and querying `(i, j)` in `NOS_{n+1, n}`.
-/

public section

namespace Papers.arxiv_2604_08223

open Finset Function PaperLib.Quantum

/-- Step identity `chunkSum n (p + 1) = chunkSum n p + 2 * (n - 1)`. -/
theorem chunkSum_succ (n p : ℕ) : chunkSum n (p + 1) = chunkSum n p + 2 * (n - 1) := by
  rw [chunkSum_eq, chunkSum_eq]; ring

/-- Index bound `(n + 2) * i.val ≤ n * (n + 2)` for `i : Fin (n + 1)`. -/
theorem chunkBoundIdx_le {n : ℕ} (i : Fin (n + 1)) :
    (n + 2) * i.val ≤ n * (n + 2) := by
  have := i.isLt; nlinarith

/-- Coordinate sum `\textsc{Bound}(i)` of the `i`-th chunk boundary (`i : Fin (n + 1)`), equal to
`\textsc{Low}(i, 1)` for `i < n` and `\textsc{High}(n, n + 2)` for `i = n` (`def:tarski-instances`,
`main.tex:570-576`). -/
@[expose] def tarskiChunkBound (n : ℕ) (i : Fin (n + 1)) : ℕ :=
  chunkSum n ((n + 2) * i.val)

/-- Explicit formula `tarskiChunkBound n i = chunkSum n ((n + 2) * i.val)`. -/
theorem tarskiChunkBound_eq (n : ℕ) (i : Fin (n + 1)) :
    tarskiChunkBound n i = chunkSum n ((n + 2) * i.val) :=
  rfl

theorem tarskiChunkBound_eq_low {n : ℕ} (i : Fin (n + 1)) (hi : i.val < n) :
    tarskiChunkBound n i = chunkLow n ⟨i.val, hi⟩ ⟨0, by omega⟩ := by
  simp [tarskiChunkBound, chunkLow_eq]

theorem tarskiChunkBound_last {n : ℕ} (hn : 1 ≤ n) :
    tarskiChunkBound n ⟨n, by omega⟩ =
      chunkHigh n ⟨n - 1, by omega⟩ ⟨n + 1, by omega⟩ := by
  dsimp only [tarskiChunkBound]
  rw [chunkHigh_eq]
  dsimp only
  congr 1
  have : (n + 2) * (n - 1) + (n + 2) = (n + 2) * n := by
    zify [hn]; ring
  omega

theorem tarskiChunkBound_lt_max {n : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) :
    tarskiChunkBound n i < 2 * tarskiGridSize n - 1 := by
  have htop := tarskiGridSize_eq_chunk_top hn
  have hle : (n + 2) * i.val ≤ n * (n + 2) := chunkBoundIdx_le i
  have hmul : (n - 1) * ((n + 2) * i.val) ≤ (n - 1) * (n * (n + 2)) :=
    Nat.mul_le_mul_left (n - 1) hle
  have h2 : 2 * (n - 1) * ((n + 2) * i.val) = 2 * ((n - 1) * ((n + 2) * i.val)) :=
    mul_assoc 2 (n - 1) _
  dsimp only [tarskiChunkBound]
  rw [chunkSum_eq]
  omega

theorem tarskiChunkBound_strictMono {n : ℕ} (hn : 2 ≤ n) :
    StrictMono (tarskiChunkBound n) := by
  intro i₁ i₂ hlt
  have hi : i₁.val < i₂.val := hlt
  dsimp only [tarskiChunkBound]
  rw [chunkSum_eq, chunkSum_eq]
  exact Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hi (by omega)) (by omega)) (n - 1)

/-- Individual hard `TARSKI(n', 2)` herringbone instance `h^{\vec{s}_C, \textsc{Bound}(\ell)}`
parameterized by `ℓ : Fin (n + 1)` and `C : Fin (n + 1) → Fin n` (`main.tex:579`). -/
@[expose] noncomputable def tarskiHardFn {n : ℕ} (hn : 2 ≤ n) (ℓ : Fin (n + 1))
    (C : Fin (n + 1) → Fin n) :
    GridLattice (tarskiGridSize n) 2 → GridLattice (tarskiGridSize n) 2 :=
  herringbone (isValidSpine_chunkedSpine hn C)
    ⟨tarskiChunkBound n ℓ, tarskiChunkBound_lt_max (by omega) ℓ⟩

/-- Expression of `tarskiHardFn hn ℓ C` as `herringbone` on `chunkedSpine hn C`. -/
theorem tarskiHardFn_eq {n : ℕ} (hn : 2 ≤ n) (ℓ : Fin (n + 1))
    (C : Fin (n + 1) → Fin n) :
    tarskiHardFn hn ℓ C =
      herringbone (isValidSpine_chunkedSpine hn C)
        ⟨tarskiChunkBound n ℓ, tarskiChunkBound_lt_max (Nat.one_le_of_lt hn) ℓ⟩ :=
  rfl

/-- The set `\mathcal{T}(n')` of hard `TARSKI(n', 2)` instances (`def:tarski-instances`,
`main.tex:578-580`). -/
@[expose] def tarskiHardInstances (n : ℕ) (hn : 2 ≤ n) :
    Set (GridLattice (tarskiGridSize n) 2 → GridLattice (tarskiGridSize n) 2) :=
  {f | ∃ (ℓ : Fin (n + 1)) (C : Fin (n + 1) → Fin n), f = tarskiHardFn hn ℓ C}

theorem tarskiHardFn_mem_uniqueTarskiDomain {n : ℕ} (hn : 2 ≤ n) (ℓ : Fin (n + 1))
    (C : Fin (n + 1) → Fin n) :
    tarskiHardFn hn ℓ C ∈ UniqueTarskiDomain (tarskiGridSize n) 2 :=
  herringbone_mem_uniqueTarskiDomain (isValidSpine_chunkedSpine hn C) _

theorem tarskiHardInstances_subset_uniqueTarskiDomain {n : ℕ} (hn : 2 ≤ n) :
    tarskiHardInstances n hn ⊆ UniqueTarskiDomain (tarskiGridSize n) 2 := by
  rintro _ ⟨ℓ, C, rfl⟩
  exact tarskiHardFn_mem_uniqueTarskiDomain hn ℓ C

theorem chunkedWaypointIdx_mul_n_add_two {n : ℕ} (C : Fin (n + 1) → Fin n)
    (i : Fin (n + 1)) :
    chunkedWaypointIdx C ((n + 2) * i.val) = C i := by
  by_cases hi : i.val < n
  · have hlt : (n + 2) * i.val < n * (n + 2) := by nlinarith
    rw [chunkedWaypointIdx_of_lt C hlt]
    have hdiv : ((n + 2) * i.val) / (n + 2) = i.val :=
      Nat.mul_div_right i.val (by omega)
    have hmod : ((n + 2) * i.val) % (n + 2) = 0 :=
      Nat.mul_mod_right (n + 2) i.val
    simp only [hdiv, hmod, Nat.zero_le, ↓reduceIte]
  · have hi_eq : i.val = n := by have := i.isLt; omega
    have hge : n * (n + 2) ≤ (n + 2) * i.val := by rw [hi_eq]; linarith
    rw [chunkedWaypointIdx_of_ge C hge]
    exact congrArg C (Fin.ext hi_eq.symm)

theorem uniqueTarskiFn_tarskiHardFn {n : ℕ} (hn : 2 ≤ n) (ℓ : Fin (n + 1))
    (C : Fin (n + 1) → Fin n) :
    uniqueTarskiFn (tarskiGridSize n) 2
      ⟨tarskiHardFn hn ℓ C, tarskiHardFn_mem_uniqueTarskiDomain hn ℓ C⟩ =
      boundaryPoint (by omega) (p := (n + 2) * ℓ.val)
        (by have := ℓ.isLt; nlinarith) (C ℓ) := by
  dsimp only [tarskiHardFn]
  rw [uniqueTarskiFn_herringbone]
  dsimp only [tarskiChunkBound]
  rw [chunkedSpine_at_boundary hn C (by have := ℓ.isLt; nlinarith),
    chunkedWaypointIdx_mul_n_add_two]

/-- Exact behavior of `tarskiHardFn` on chunk boundary points `B^{\textsc{Bound}(i)}_j`
(`eq:tarski-D-equals-NOS-for-chunk-boundary`, `main.tex:1121-1133`). -/
theorem tarskiHardFn_eq_at_chunkBound_iff {n : ℕ} (hn : 2 ≤ n)
    (ℓ₁ ℓ₂ : Fin (n + 1)) (C₁ C₂ : Fin (n + 1) → Fin n)
    (i : Fin (n + 1)) (j : Fin n) :
    tarskiHardFn hn ℓ₁ C₁ (boundaryPoint (Nat.one_le_of_lt hn) (chunkBoundIdx_le i) j) =
      tarskiHardFn hn ℓ₂ C₂ (boundaryPoint (Nat.one_le_of_lt hn) (chunkBoundIdx_le i) j) ↔
      nosParamVal (n + 1) n (ℓ₁, C₁) ⟨i, j⟩ =
        nosParamVal (n + 1) n (ℓ₂, C₂) ⟨i, j⟩ := by
  have hn1 : 1 ≤ n := Nat.one_le_of_lt hn
  have hp : (n + 2) * i.val ≤ n * (n + 2) := chunkBoundIdx_le i
  set v := boundaryPoint hn1 hp j
  have hv_sum : grid2Sum v = tarskiChunkBound n i := grid2Sum_boundaryPoint hn1 hp j
  let stepUpPt (hi : i.val < n) : GridLattice (tarskiGridSize n) 2 :=
    gridLine (c := tarskiChunkBound n i + 1)
      (boundaryPoint_le_of_eq_idx hn1 (p := (n + 2) * i.val) (q := (n + 2) * i.val + 1)
        (Nat.le_succ _) (by nlinarith) j)
      (by rw [grid2Sum_boundaryPoint]; dsimp only [tarskiChunkBound]; omega)
      (by
        rw [grid2Sum_boundaryPoint, chunkSum_succ]
        dsimp only [tarskiChunkBound]; omega)
  let stepDnPt (hi0 : 0 < i.val) : GridLattice (tarskiGridSize n) 2 :=
    have hp0_succ : (n + 2) * i.val - 1 + 1 = (n + 2) * i.val :=
      Nat.sub_add_cancel (Nat.mul_pos (by omega) hi0)
    gridLine (c := tarskiChunkBound n i - 1)
      (boundaryPoint_le_of_eq_idx hn1 (p := (n + 2) * i.val - 1) (q := (n + 2) * i.val)
        (Nat.sub_le _ 1) hp j)
      (by
        rw [grid2Sum_boundaryPoint]
        dsimp only [tarskiChunkBound]
        have h1 := chunkSum_succ n ((n + 2) * i.val - 1)
        rw [hp0_succ] at h1
        omega)
      (by
        rw [grid2Sum_boundaryPoint]
        dsimp only [tarskiChunkBound]; omega)
  have hregime (ℓ : Fin (n + 1)) (C : Fin (n + 1) → Fin n) :
      let w := tarskiHardFn hn ℓ C v
      (j < C i → grid2Sum w = tarskiChunkBound n i ∧ (w 0).val = (v 0).val + 1) ∧
      (C i < j → grid2Sum w = tarskiChunkBound n i ∧ (w 0).val + 1 = (v 0).val) ∧
      (j = C i ∧ i = ℓ → w = v) ∧
      (j = C i ∧ i < ℓ →
        ∃ hi : i.val < n,
          grid2Sum w = tarskiChunkBound n i + 1 ∧ w = stepUpPt hi) ∧
      (j = C i ∧ ℓ < i →
        ∃ hi0 : 0 < i.val,
          grid2Sum w = tarskiChunkBound n i - 1 ∧ w = stepDnPt hi0) := by
    intro w
    have hsc_eq : chunkedSpine hn C
        ⟨grid2Sum v, grid2Sum_lt (pos_tarskiGridSize hn1) v⟩ =
        boundaryPoint hn1 hp (C i) := by
      have hfin : (⟨grid2Sum v, grid2Sum_lt (pos_tarskiGridSize hn1) v⟩ :
          Fin (2 * tarskiGridSize n - 1)) =
          ⟨tarskiChunkBound n i, tarskiChunkBound_lt_max hn1 i⟩ := Fin.ext hv_sum
      rw [hfin]
      dsimp only [tarskiChunkBound]
      rw [chunkedSpine_at_boundary hn C hp, chunkedWaypointIdx_mul_n_add_two]
    have hx_cmp : (v 0).val < (boundaryPoint hn1 hp (C i) 0).val ↔ j < C i := by
      simp only [v, boundaryPoint_zero_val, Fin.lt_def]; omega
    have hx_gt : (boundaryPoint hn1 hp (C i) 0).val < (v 0).val ↔ C i < j := by
      simp only [v, boundaryPoint_zero_val, Fin.lt_def]; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hjlt
      have hlt : (v 0).val <
          (chunkedSpine hn C ⟨grid2Sum v, grid2Sum_lt (pos_tarskiGridSize hn1) v⟩ 0).val := by
        rw [hsc_eq]; exact hx_cmp.mpr hjlt
      dsimp only [w, tarskiHardFn]
      rw [herringbone_eq_of_lt _ _ hlt, grid2Sum_mkGrid2, mkGrid2_zero]
      dsimp only
      have hv1_pos : 1 ≤ (v 1).val := by
        simp only [v, boundaryPoint_one_val]
        have := (C i).isLt; have : j.val < (C i).val := hjlt; omega
      rw [grid2Sum_apply] at hv_sum
      exact ⟨by omega, rfl⟩
    · intro hjgt
      have hgt :
          (chunkedSpine hn C ⟨grid2Sum v, grid2Sum_lt (pos_tarskiGridSize hn1) v⟩ 0).val <
            (v 0).val := by
        rw [hsc_eq]; exact hx_gt.mpr hjgt
      dsimp only [w, tarskiHardFn]
      rw [herringbone_eq_of_gt _ _ hgt, grid2Sum_mkGrid2, mkGrid2_zero]
      dsimp only
      have hv0_pos : 1 ≤ (v 0).val := by
        simp only [v, boundaryPoint_zero_val]
        have : (C i).val < j.val := hjgt; omega
      rw [grid2Sum_apply] at hv_sum
      exact ⟨by omega, by omega⟩
    · rintro ⟨hjc, hiℓ⟩
      subst hiℓ
      have hv_sp : v = chunkedSpine hn C
          ⟨tarskiChunkBound n i, tarskiChunkBound_lt_max hn1 i⟩ := by
        dsimp only [tarskiChunkBound]
        rw [chunkedSpine_at_boundary hn C hp, chunkedWaypointIdx_mul_n_add_two, ← hjc]
      dsimp only [w, tarskiHardFn]
      rw [hv_sp, herringbone_spine]
      simp
    · rintro ⟨hjc, hiℓ⟩
      have hi_lt_n : i.val < n := by have := ℓ.isLt; have : i.val < ℓ.val := hiℓ; omega
      refine ⟨hi_lt_n, ?_, ?_⟩
      · have hv_sp : v = chunkedSpine hn C
            ⟨tarskiChunkBound n i, tarskiChunkBound_lt_max hn1 i⟩ := by
          dsimp only [tarskiChunkBound]
          rw [chunkedSpine_at_boundary hn C hp, chunkedWaypointIdx_mul_n_add_two, ← hjc]
        have hlt_b : tarskiChunkBound n i < tarskiChunkBound n ℓ :=
          tarskiChunkBound_strictMono hn hiℓ
        dsimp only [w, tarskiHardFn]
        rw [hv_sp, herringbone_spine]
        simp only [hlt_b, ↓reduceDIte]
        exact (isValidSpine_chunkedSpine hn C).sum_eq _
      · have hv_sp : v = chunkedSpine hn C
            ⟨tarskiChunkBound n i, tarskiChunkBound_lt_max hn1 i⟩ := by
          dsimp only [tarskiChunkBound]
          rw [chunkedSpine_at_boundary hn C hp, chunkedWaypointIdx_mul_n_add_two, ← hjc]
        have hlt_b : tarskiChunkBound n i < tarskiChunkBound n ℓ :=
          tarskiChunkBound_strictMono hn hiℓ
        dsimp only [w, tarskiHardFn]
        rw [hv_sp, herringbone_spine]
        simp only [hlt_b, ↓reduceDIte]
        have hreg := chunkedSpine_region_segment hn C ⟨i.val, hi_lt_n⟩ ⟨0, by omega⟩
          ⟨tarskiChunkBound n i + 1, by
            have := tarskiChunkBound_lt_max hn1 ℓ; omega⟩
          (by simp only [chunkLow_eq, tarskiChunkBound, Nat.add_zero]; omega)
          (by
            simp only [chunkHigh_eq, Nat.add_zero, chunkSum_succ]
            dsimp only [tarskiChunkBound]; omega)
        rw [hreg]
        have hidx0 : chunkedWaypointIdx C ((n + 2) * i.val) = j := by
          rw [chunkedWaypointIdx_mul_n_add_two, ← hjc]
        have hidx1 : chunkedWaypointIdx C ((n + 2) * i.val + 1) = j := by
          have hlt1 : (n + 2) * i.val + 1 < n * (n + 2) := by nlinarith
          rw [chunkedWaypointIdx_of_lt C hlt1]
          have hdiv1 : ((n + 2) * i.val + 1) / (n + 2) = i.val := by
            rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
              Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hmod1 : ((n + 2) * i.val + 1) % (n + 2) = 1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hdiv1, hmod1]
          have hci : C ⟨i.val, by omega⟩ = j := hjc.symm
          rw [hci] at *
          simp
        dsimp only [stepUpPt]
        exact gridLine_congr (by apply grid2_ext <;> simp [hidx0])
          (by apply grid2_ext <;> simp [hidx1]) rfl _ _ _ _ _ _
    · rintro ⟨hjc, hℓi⟩
      have hi_pos : 0 < i.val := by have : ℓ.val < i.val := hℓi; omega
      have hv_sp : v = chunkedSpine hn C
          ⟨tarskiChunkBound n i, tarskiChunkBound_lt_max hn1 i⟩ := by
        dsimp only [tarskiChunkBound]
        rw [chunkedSpine_at_boundary hn C hp, chunkedWaypointIdx_mul_n_add_two, ← hjc]
      have hgt_b : tarskiChunkBound n ℓ < tarskiChunkBound n i :=
        tarskiChunkBound_strictMono hn hℓi
      have hnl_b : ¬ tarskiChunkBound n i < tarskiChunkBound n ℓ := by omega
      refine ⟨hi_pos, ?_, ?_⟩
      · dsimp only [w, tarskiHardFn]
        rw [hv_sp, herringbone_spine]
        simp only [hnl_b, hgt_b, ↓reduceDIte]
        exact (isValidSpine_chunkedSpine hn C).sum_eq _
      · dsimp only [w, tarskiHardFn]
        rw [hv_sp, herringbone_spine]
        simp only [hnl_b, hgt_b, ↓reduceDIte]
        have hi_succ : i.val - 1 + 1 = i.val := Nat.sub_add_cancel hi_pos
        have hp_succ : (n + 2) * (i.val - 1) + (n + 1) + 1 = (n + 2) * i.val := by
          calc
            (n + 2) * (i.val - 1) + (n + 1) + 1 = (n + 2) * (i.val - 1 + 1) := by ring
            _ = (n + 2) * i.val := by rw [hi_succ]
        have hp_eq : (n + 2) * (i.val - 1) + (n + 1) = (n + 2) * i.val - 1 := by omega
        have hreg := chunkedSpine_region_segment hn C ⟨i.val - 1, by omega⟩ ⟨n + 1, by omega⟩
          ⟨tarskiChunkBound n i - 1, by
            have := tarskiChunkBound_lt_max hn1 i; omega⟩
          (by
            rw [chunkLow_eq]
            dsimp only [tarskiChunkBound]
            rw [← hp_succ, chunkSum_succ]; omega)
          (by
            rw [chunkHigh_eq]
            dsimp only [tarskiChunkBound]
            rw [hp_succ]; omega)
        rw [hreg]
        have hidxL : chunkedWaypointIdx C ((n + 2) * i.val - 1) = j := by
          rw [← hp_eq]
          have hltL : (n + 2) * (i.val - 1) + (n + 1) < n * (n + 2) := by
            have := i.isLt; nlinarith
          rw [chunkedWaypointIdx_of_lt C hltL]
          have hdivL : ((n + 2) * (i.val - 1) + (n + 1)) / (n + 2) = i.val - 1 := by
            rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
              Nat.div_eq_of_lt (by omega), Nat.zero_add]
          have hmodL : ((n + 2) * (i.val - 1) + (n + 1)) % (n + 2) = n + 1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          simp only [hdivL, hmodL]
          have hnotle : ¬ n + 1 ≤ (C ⟨i.val - 1, by omega⟩).val + 1 := by
            have := (C ⟨i.val - 1, by omega⟩).isLt; omega
          simp only [hnotle, ↓reduceIte]
          have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext hi_succ
          rw [hfin, ← hjc]
        have hidxR : chunkedWaypointIdx C ((n + 2) * i.val) = j := by
          rw [chunkedWaypointIdx_mul_n_add_two, ← hjc]
        dsimp only [stepDnPt]
        exact gridLine_congr (by apply grid2_ext <;> simp [hp_eq, hidxL])
          (by apply grid2_ext <;> simp [hp_succ, hidxR]) rfl _ _ _ _ _ _
  have hnos_eval := fun (ℓ : Fin (n + 1)) (C : Fin (n + 1) → Fin n) ↦
    nosParamVal_apply ℓ C i j
  have hr₁ := hregime ℓ₁ C₁
  have hr₂ := hregime ℓ₂ C₂
  have hbound_pos : 1 ≤ tarskiChunkBound n i := by
    dsimp only [tarskiChunkBound]; rw [chunkSum_eq]; omega
  rw [hnos_eval, hnos_eval]
  constructor
  · intro hweq
    by_cases h1lt : j < C₁ i
    · obtain ⟨hs1, hx1⟩ := hr₁.1 h1lt
      have h2lt : j < C₂ i := by
        by_contra hnot
        by_cases h2gt : C₂ i < j
        · obtain ⟨_, hx2⟩ := hr₂.2.1 h2gt
          rw [← hweq] at hx2; omega
        · have h2eq : j = C₂ i := Fin.ext (by have := not_lt.mp hnot; omega)
          by_cases hi2 : i = ℓ₂
          · have hw2 := hr₂.2.2.1 ⟨h2eq, hi2⟩
            rw [← hweq] at hw2
            have h0 := congrArg (fun u ↦ (u 0).val) hw2
            omega
          · by_cases hilt2 : i < ℓ₂
            · obtain ⟨_, hs2, _⟩ := hr₂.2.2.2.1 ⟨h2eq, hilt2⟩
              rw [← hweq] at hs2; omega
            · obtain ⟨_, hs2, _⟩ := hr₂.2.2.2.2 ⟨h2eq, lt_of_le_of_ne (not_lt.mp hilt2)
                (Ne.symm hi2)⟩
              rw [← hweq] at hs2; omega
      simp [h1lt, h2lt]
    · by_cases h1eq : j = C₁ i
      · have h2notlt : ¬ j < C₂ i := by
          intro h2lt
          obtain ⟨_, hx2⟩ := hr₂.1 h2lt
          by_cases hi1 : i = ℓ₁
          · have hw1 := hr₁.2.2.1 ⟨h1eq, hi1⟩
            rw [hweq] at hw1
            have h0 := congrArg (fun u ↦ (u 0).val) hw1
            omega
          · by_cases hilt1 : i < ℓ₁
            · obtain ⟨_, hs1, _⟩ := hr₁.2.2.2.1 ⟨h1eq, hilt1⟩
              have ⟨hs2, _⟩ := hr₂.1 h2lt
              rw [hweq] at hs1; omega
            · obtain ⟨_, hs1, _⟩ := hr₁.2.2.2.2 ⟨h1eq, lt_of_le_of_ne (not_lt.mp hilt1)
                (Ne.symm hi1)⟩
              have ⟨hs2, _⟩ := hr₂.1 h2lt
              rw [hweq] at hs1; omega
        have h2notgt : ¬ C₂ i < j := by
          intro h2gt
          obtain ⟨hs2, hx2⟩ := hr₂.2.1 h2gt
          by_cases hi1 : i = ℓ₁
          · have hw1 := hr₁.2.2.1 ⟨h1eq, hi1⟩
            rw [hweq] at hw1
            have h0 := congrArg (fun u ↦ (u 0).val) hw1
            omega
          · by_cases hilt1 : i < ℓ₁
            · obtain ⟨_, hs1, _⟩ := hr₁.2.2.2.1 ⟨h1eq, hilt1⟩
              rw [hweq] at hs1; omega
            · obtain ⟨_, hs1, _⟩ := hr₁.2.2.2.2 ⟨h1eq, lt_of_le_of_ne (not_lt.mp hilt1)
                (Ne.symm hi1)⟩
              rw [hweq] at hs1; omega
        have h2eq : j = C₂ i := Fin.ext (by
          have := not_lt.mp h2notlt; have := not_lt.mp h2notgt; omega)
        rw [ite_eq_right h1lt, ite_eq_left h1eq, ite_eq_right h2notlt, ite_eq_left h2eq]
        by_cases hilt1 : i < ℓ₁
        · obtain ⟨_, hs1, _⟩ := hr₁.2.2.2.1 ⟨h1eq, hilt1⟩
          have hilt2 : i < ℓ₂ := by
            by_contra hnot2
            by_cases hieq2 : i = ℓ₂
            · have hw2 := hr₂.2.2.1 ⟨h2eq, hieq2⟩
              rw [← hweq] at hw2
              rw [hw2, hv_sum] at hs1; omega
            · obtain ⟨_, hs2, _⟩ := hr₂.2.2.2.2 ⟨h2eq, lt_of_le_of_ne (not_lt.mp hnot2)
                (Ne.symm hieq2)⟩
              rw [← hweq] at hs2; omega
          rw [ite_eq_left hilt1, ite_eq_left hilt2]
        · by_cases hieq1 : i = ℓ₁
          · have hw1 := hr₁.2.2.1 ⟨h1eq, hieq1⟩
            have hieq2 : i = ℓ₂ := by
              by_contra hne2
              by_cases hilt2 : i < ℓ₂
              · obtain ⟨_, hs2, _⟩ := hr₂.2.2.2.1 ⟨h2eq, hilt2⟩
                rw [← hweq, hw1, hv_sum] at hs2; omega
              · obtain ⟨_, hs2, _⟩ := hr₂.2.2.2.2 ⟨h2eq, lt_of_le_of_ne (not_lt.mp hilt2)
                  (Ne.symm hne2)⟩
                rw [← hweq, hw1, hv_sum] at hs2; omega
            rw [← hieq1, ← hieq2]
          · obtain ⟨_, hs1, _⟩ := hr₁.2.2.2.2 ⟨h1eq, lt_of_le_of_ne (not_lt.mp hilt1)
              (Ne.symm hieq1)⟩
            have higt2 : ℓ₂ < i := by
              by_contra hnot2
              by_cases hilt2 : i < ℓ₂
              · obtain ⟨_, hs2, _⟩ := hr₂.2.2.2.1 ⟨h2eq, hilt2⟩
                rw [← hweq] at hs2; omega
              · have hieq2 : i = ℓ₂ := Fin.ext (by
                  have := not_lt.mp hnot2; have := not_lt.mp hilt2; omega)
                have hw2 := hr₂.2.2.1 ⟨h2eq, hieq2⟩
                rw [hweq, hw2, hv_sum] at hs1; omega
            have hnl2 : ¬ i < ℓ₂ := not_lt.mpr higt2.le
            have hne2 : i ≠ ℓ₂ := higt2.ne'
            simp [hilt1, hieq1, hnl2, hne2]
      · have h1gt : C₁ i < j := lt_of_le_of_ne (not_lt.mp h1lt) (Ne.symm h1eq)
        obtain ⟨hs1, hx1⟩ := hr₁.2.1 h1gt
        have h2gt : C₂ i < j := by
          by_contra hnot2
          by_cases h2lt : j < C₂ i
          · obtain ⟨_, hx2⟩ := hr₂.1 h2lt
            rw [← hweq] at hx2; omega
          · have h2eq : j = C₂ i := Fin.ext (by
              have := not_lt.mp hnot2; have := not_lt.mp h2lt; omega)
            by_cases hi2 : i = ℓ₂
            · have hw2 := hr₂.2.2.1 ⟨h2eq, hi2⟩
              rw [← hweq] at hw2
              have h0 := congrArg (fun u ↦ (u 0).val) hw2
              omega
            · by_cases hilt2 : i < ℓ₂
              · obtain ⟨_, hs2, _⟩ := hr₂.2.2.2.1 ⟨h2eq, hilt2⟩
                rw [← hweq] at hs2; omega
              · obtain ⟨_, hs2, _⟩ := hr₂.2.2.2.2 ⟨h2eq, lt_of_le_of_ne (not_lt.mp hilt2)
                  (Ne.symm hi2)⟩
                rw [← hweq] at hs2; omega
        have h2nl : ¬ j < C₂ i := not_lt.mpr h2gt.le
        have h2ne : j ≠ C₂ i := h2gt.ne'
        simp [h1lt, h1eq, h2nl, h2ne]
  · intro hnos
    by_cases h1lt : j < C₁ i
    · rw [ite_eq_left h1lt] at hnos
      have h2lt : j < C₂ i := by
        by_contra hnot
        rw [ite_eq_right hnot] at hnos
        split_ifs at hnos
      obtain ⟨hs1, hx1⟩ := hr₁.1 h1lt
      obtain ⟨hs2, hx2⟩ := hr₂.1 h2lt
      rw [grid2Sum_apply] at hs1 hs2
      exact grid2_ext (by omega) (by omega)
    · rw [ite_eq_right h1lt] at hnos
      by_cases h1eq : j = C₁ i
      · rw [ite_eq_left h1eq] at hnos
        have h2nl : ¬ j < C₂ i := by
          intro h2lt
          rw [ite_eq_left h2lt] at hnos
          split_ifs at hnos
        have h2eq : j = C₂ i := by
          by_contra h2ne
          rw [ite_eq_right h2nl, ite_eq_right h2ne] at hnos
          split_ifs at hnos
        rw [ite_eq_right h2nl, ite_eq_left h2eq] at hnos
        by_cases hilt1 : i < ℓ₁
        · rw [ite_eq_left hilt1] at hnos
          have hilt2 : i < ℓ₂ := by
            by_contra hnot2
            rw [ite_eq_right hnot2] at hnos
            split_ifs at hnos
          obtain ⟨hi_n, _, hw1⟩ := hr₁.2.2.2.1 ⟨h1eq, hilt1⟩
          obtain ⟨_, _, hw2⟩ := hr₂.2.2.2.1 ⟨h2eq, hilt2⟩
          exact hw1.trans hw2.symm
        · rw [ite_eq_right hilt1] at hnos
          by_cases hieq1 : i = ℓ₁
          · rw [ite_eq_left hieq1] at hnos
            have hieq2 : i = ℓ₂ := by
              by_contra hne2
              by_cases hilt2 : i < ℓ₂
              · rw [ite_eq_left hilt2] at hnos; cases hnos
              · rw [ite_eq_right hilt2, ite_eq_right hne2] at hnos; cases hnos
            exact (hr₁.2.2.1 ⟨h1eq, hieq1⟩).trans (hr₂.2.2.1 ⟨h2eq, hieq2⟩).symm
          · rw [ite_eq_right hieq1] at hnos
            have higt1 : ℓ₁ < i := lt_of_le_of_ne (not_lt.mp hilt1) (Ne.symm hieq1)
            have higt2 : ℓ₂ < i := by
              by_contra hnot2
              by_cases hilt2 : i < ℓ₂
              · rw [ite_eq_left hilt2] at hnos; cases hnos
              · have hieq2 : i = ℓ₂ := Fin.ext (by
                  have := not_lt.mp hnot2; have := not_lt.mp hilt2; omega)
                rw [ite_eq_right hilt2, ite_eq_left hieq2] at hnos; cases hnos
            obtain ⟨hi_p, _, hw1⟩ := hr₁.2.2.2.2 ⟨h1eq, higt1⟩
            obtain ⟨_, _, hw2⟩ := hr₂.2.2.2.2 ⟨h2eq, higt2⟩
            exact hw1.trans hw2.symm
      · rw [ite_eq_right h1eq] at hnos
        have h1gt : C₁ i < j := lt_of_le_of_ne (not_lt.mp h1lt) (Ne.symm h1eq)
        have h2gt : C₂ i < j := by
          by_contra hnot2
          by_cases h2lt : j < C₂ i
          · rw [ite_eq_left h2lt] at hnos; cases hnos
          · have h2eq : j = C₂ i := Fin.ext (by
              have := not_lt.mp hnot2; have := not_lt.mp h2lt; omega)
            rw [ite_eq_right h2lt, ite_eq_left h2eq] at hnos
            split_ifs at hnos
        obtain ⟨hs1, hx1⟩ := hr₁.2.1 h1gt
        obtain ⟨hs2, hx2⟩ := hr₂.2.1 h2gt
        rw [grid2Sum_apply] at hs1 hs2
        exact grid2_ext (by omega) (by omega)

/-- `tarskiHardFn hn` is injective on `Fin (n + 1) × (Fin (n + 1) → Fin n)`. -/
theorem tarskiHardFn_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (fun p : Fin (n + 1) × (Fin (n + 1) → Fin n) ↦
      tarskiHardFn hn p.1 p.2) := by
  intro ⟨ℓ₁, C₁⟩ ⟨ℓ₂, C₂⟩ h
  have hval : nosParamVal (n + 1) n (ℓ₁, C₁) = nosParamVal (n + 1) n (ℓ₂, C₂) := by
    ext ⟨i, j⟩
    exact (tarskiHardFn_eq_at_chunkBound_iff hn ℓ₁ ℓ₂ C₁ C₂ i j).mp (congrFun h _)
  exact (nosParamEquiv (n + 1) n).injective (Subtype.ext hval)

end Papers.arxiv_2604_08223
