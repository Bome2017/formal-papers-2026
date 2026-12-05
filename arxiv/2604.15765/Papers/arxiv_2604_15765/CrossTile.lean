module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timo Ziegler, "Orkan: Cache-friendly
   simulation of quantum operations on hermitian operators", arXiv:2604.15765,
   https://arxiv.org/abs/2604.15765. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2604_15765.BitInsert
public import Papers.arxiv_2604_15765.IntraTile
public import Papers.arxiv_2604_15765.KrausOps
public import Papers.arxiv_2604_15765.NativeGates
public import Papers.arxiv_2604_15765.TiledLayout
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cross-Tile Single-Qubit Update Algorithm and Unified Tiled Simulation

This module formalizes the cross-tile single-qubit update algorithm (Section 3.3,
`alg:SingleQubitMultiTile`, `main.tex:451-536`) and Appendix A Subroutines 2–4
(`sec:AppendixA`, `main.tex:716-835`) of Timo Ziegler, *"Orkan: Cache-friendly simulation of
quantum operations on hermitian operators"* (`arXiv:2604.15765`):

- **Cross-tile bit-splitting identity** (`insertBits_crossTile_split`): for `m ≤ a`, inserting
  bit `b` at position `a` shifts into the tile coordinate at relative position `a' = a - m`.
- **Subroutine 2** (`crossTile`, `sub:crossTile`, `main.tex:719-750`): flat `M²`-loop four-tile
  update when all four tiles reside in the lower triangle.
- **Subroutine 3** (`crossTileAdj`, `sub:MultiTileAdj`, `main.tex:760-794`): adjoint-tile
  gather/scatter update when `T_{t_{i₀}, t_{j₁}}` lies in the upper triangle (`t_i ≠ t_j`).
- **Subroutine 4** (`crossTileDiag`, `sub:Diagonal`, `main.tex:800-835`): lower-triangular
  diagonal-tile update for `t_i = t_j`, including diagonal write-back self-consistency
  (`crossTileDiag_diag_consistent`).
- **Algorithm 3** (`crossTileUpdate`, `alg:SingleQubitMultiTile`): three-way lower-triangular
  tile-grid partition theorem (`crossTile_tile_partition`) and exact simulation theorems
  (`crossTileUpdate_encodeTiled`, `decodeTiled_crossTileUpdate`).
- **Unified single-qubit tiled simulation** (`singleQubitTiledUpdate_encodeTiled`,
  `decodeTiled_singleQubitTiledUpdate`) covering all `a < n`, plus a concrete 4-qubit density-matrix
  non-vacuity witness exercising Algorithm 2 and all three cross-tile subcases A, B, C.
-/

public section

namespace Papers.arxiv_2604_15765

open scoped Matrix

/-! ### Cross-tile bit-arithmetic splitting lemma -/

/-- Cross-tile bit-splitting identity (`m ≤ a`): inserting bit `b` at position `a` into
`t * 2 ^ m + r` (with `r < 2 ^ m`) leaves the intra-tile offset `r` unchanged and inserts `b`
at relative position `a - m` inside the tile coordinate `t`. -/
theorem insertBits_crossTile_split {m a t r b : ℕ} (ha : m ≤ a) (hr : r < 2 ^ m) :
    insertBits (t * 2 ^ m + r) b [a] = insertBits t b [a - m] * 2 ^ m + r := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [mul_comm (insertBits t b [a - m]) (2 ^ m), Nat.testBit_two_pow_mul_add _ hr]
  by_cases hkm : k < m
  · simp only [hkm, ↓reduceIte]
    have hnot : k ∉ [a] := by simp; omega
    have hcnt : countLt [a] k = 0 := by
      rw [countLt_singleton]; simp [show ¬ a < k by omega]
    rw [testBit_insertBits_of_not_mem (List.pairwise_singleton _ _) hnot, hcnt, Nat.sub_zero,
      mul_comm t (2 ^ m), Nat.testBit_two_pow_mul_add _ hr]
    simp [hkm]
  · simp only [hkm, ↓reduceIte]
    by_cases hka : k = a
    · subst k
      have h1 := testBit_insertBits_of_mem (s := t * 2 ^ m + r) (a := b)
        (List.pairwise_singleton _ a) 0 (by simp)
      have h2 := testBit_insertBits_of_mem (s := t) (a := b)
        (List.pairwise_singleton _ (a - m)) 0 (by simp)
      simpa using h1.trans h2.symm
    · have hnot1 : k ∉ [a] := by simp [hka]
      have hnot2 : k - m ∉ [a - m] := by simp; omega
      rw [testBit_insertBits_of_not_mem (List.pairwise_singleton _ _) hnot1,
        testBit_insertBits_of_not_mem (List.pairwise_singleton _ _) hnot2]
      rw [mul_comm t (2 ^ m), Nat.testBit_two_pow_mul_add _ hr]
      by_cases hlt : a < k
      · have hc1 : countLt [a] k = 1 := by rw [countLt_singleton]; simp [hlt]
        have hc2 : countLt [a - m] (k - m) = 1 := by
          rw [countLt_singleton]; simp [show a - m < k - m by omega]
        rw [hc1, hc2]
        have hge : ¬ (k - 1 < m) := by omega
        simp only [hge, ↓reduceIte]
        congr 1; omega
      · have hc1 : countLt [a] k = 0 := by rw [countLt_singleton]; simp [hlt]
        have hc2 : countLt [a - m] (k - m) = 0 := by
          rw [countLt_singleton]; simp [show ¬ (a - m < k - m) by omega]
        rw [hc1, hc2, Nat.sub_zero, Nat.sub_zero]
        simp [hkm]

/-! ### Appendix A Subroutines 2, 3, 4 (`sub:crossTile`, `sub:MultiTileAdj`, `sub:Diagonal`) -/

/-- Subroutine 2 (`crossTile`, `sub:crossTile`, `main.tex:719-750`): flat `M²`-loop updating
four lower-triangular tiles `(T00, T01, T10, T11)` in a single pass. -/
def crossTile (m : ℕ) (T00 T01 T10 T11 : Tile m) (S : Matrix (Fin 4) (Fin 4) ℂ) :
    Tile m × Tile m × Tile m × Tile m :=
  let w : Fin ((2 ^ m) ^ 2) → Fin 4 → ℂ := fun k ↦ S *ᵥ ![T00 k, T01 k, T10 k, T11 k]
  (fun k ↦ w k 0, fun k ↦ w k 1, fun k ↦ w k 2, fun k ↦ w k 3)

/-- Transposed intra-tile index `(r, c) ↦ (c, r)` on `Fin ((2 ^ m) ^ 2)`. -/
def tileTransposeIdx (m : ℕ) (k : Fin ((2 ^ m) ^ 2)) : Fin ((2 ^ m) ^ 2) :=
  have hM : 0 < 2 ^ m := by positivity
  let r := k.val / 2 ^ m
  let c := k.val % 2 ^ m
  ⟨tileElemIdx m c r, tileElemIdx_lt (Nat.mod_lt _ hM)
    ((Nat.div_lt_iff_lt_mul hM).mpr (by simpa [sq] using k.isLt))⟩

lemma tileTransposeIdx_tileElemIdx {m r c : ℕ} (hr : r < 2 ^ m) (hc : c < 2 ^ m) :
    tileTransposeIdx m ⟨tileElemIdx m r c, tileElemIdx_lt hr hc⟩ =
      ⟨tileElemIdx m c r, tileElemIdx_lt hc hr⟩ := by
  apply Fin.ext
  unfold tileTransposeIdx
  have hM : 0 < 2 ^ m := by positivity
  have hdiv : tileElemIdx m r c / 2 ^ m = r := by
    rw [tileElemIdx_eq, mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hc, add_zero]
  have hmod : tileElemIdx m r c % 2 ^ m = c := by
    rw [tileElemIdx_eq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hc]
  simp [hdiv, hmod]

/-- Subroutine 3 (`crossTileAdj`, `sub:MultiTileAdj`, `main.tex:760-794`): updates
`T00 = T_{t_{i₀},t_{j₀}}`, adjoint-stored `T01adj = T_{t_{j₁},t_{i₀}}`,
`T10 = T_{t_{i₁},t_{j₀}}`, and `T11 = T_{t_{i₁},t_{j₁}}`, reading `conj(T01adj[j*M + i])` and
writing `conj(w₁)` back to `T01adj[j*M + i]`. -/
def crossTileAdj (m : ℕ) (T00 T01adj T10 T11 : Tile m) (S : Matrix (Fin 4) (Fin 4) ℂ) :
    Tile m × Tile m × Tile m × Tile m :=
  let w : Fin ((2 ^ m) ^ 2) → Fin 4 → ℂ := fun k ↦
    S *ᵥ ![T00 k, star (T01adj (tileTransposeIdx m k)), T10 k, T11 k]
  (fun k ↦ w k 0,
   fun k ↦ star (w (tileTransposeIdx m k) 1),
   fun k ↦ w k 2,
   fun k ↦ w k 3)

/-- Subroutine 4 (`crossTileDiag`, `sub:Diagonal`, `main.tex:800-835`): updates the three
stored tiles `(T00, T10, T11)` in Subcase C (`t_i = t_j`) by iterating only over the lower
triangle `0 ≤ j ≤ i < M` within each tile and writing Hermitian-symmetric counterparts
`(T00[j, i] ← conj w₀, T10[j, i] ← conj w₁, T11[j, i] ← conj w₃)` explicitly. -/
def crossTileDiag (m : ℕ) (T00 T10 T11 : Tile m) (S : Matrix (Fin 4) (Fin 4) ℂ) :
    Tile m × Tile m × Tile m :=
  let w : Fin ((2 ^ m) ^ 2) → Fin 4 → ℂ := fun k ↦
    S *ᵥ ![T00 k, star (T10 (tileTransposeIdx m k)), T10 k, T11 k]
  (fun k ↦ if k.val % 2 ^ m ≤ k.val / 2 ^ m then w k 0 else star (w (tileTransposeIdx m k) 0),
   fun k ↦ if k.val % 2 ^ m ≤ k.val / 2 ^ m then w k 2 else star (w (tileTransposeIdx m k) 1),
   fun k ↦ if k.val % 2 ^ m ≤ k.val / 2 ^ m then w k 3 else star (w (tileTransposeIdx m k) 3))

/-- Self-consistency of the diagonal write-back (`j = i`) in Subroutine 4 (`main.tex:825-830`):
for any Kraus channel `L` and Hermitian diagonal entries `T00[i, i]`, `T11[i, i]`, the two writes
at `j = i` (`w₀` vs `conj w₀`, `w₂` vs `conj w₁`, `w₃` vs `conj w₃`) write identical values. -/
theorem crossTileDiag_diag_consistent {m : ℕ} {α : Type*} [Fintype α]
    (L : α → Matrix (Fin 2) (Fin 2) ℂ) (T00 T10 T11 : Tile m)
    (i : Fin (2 ^ m))
    (h00 : star (T00 ⟨tileElemIdx m i.val i.val, tileElemIdx_lt i.isLt i.isLt⟩) =
      T00 ⟨tileElemIdx m i.val i.val, tileElemIdx_lt i.isLt i.isLt⟩)
    (h11 : star (T11 ⟨tileElemIdx m i.val i.val, tileElemIdx_lt i.isLt i.isLt⟩) =
      T11 ⟨tileElemIdx m i.val i.val, tileElemIdx_lt i.isLt i.isLt⟩) :
    let k : Fin ((2 ^ m) ^ 2) := ⟨tileElemIdx m i.val i.val, tileElemIdx_lt i.isLt i.isLt⟩
    let w := transferMatrixRow L *ᵥ ![T00 k, star (T10 k), T10 k, T11 k]
    star (w 0) = w 0 ∧ star (w 1) = w 2 ∧ star (w 3) = w 3 := by
  intro k w
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun r c : Fin 2 ↦
      match r, c with
      | 0, 0 => T00 k
      | 0, 1 => star (T10 k)
      | 1, 0 => T10 k
      | 1, 1 => T11 k
  have h00' : star (T00 k) = T00 k := h00
  have h11' : star (T11 k) = T11 k := h11
  have hB : B.IsHermitian := by
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [Matrix.conjTranspose_apply, B, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        star_star, h00', h11']
  have hΦB : (krausMap L B).IsHermitian := krausMap_isHermitian L hB
  have hw : w = ![krausMap L B 0 0, krausMap L B 0 1, krausMap L B 1 0, krausMap L B 1 1] := by
    simpa [w, B] using transferMatrixRow_two_apply L B
  rw [hw]
  refine ⟨?_, ?_, ?_⟩
  · change star (krausMap L B 0 0) = krausMap L B 0 0
    simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hΦB.eq 0) 0
  · change star (krausMap L B 0 1) = krausMap L B 1 0
    simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hΦB.eq 1) 0
  · change star (krausMap L B 1 1) = krausMap L B 1 1
    simpa only [Matrix.conjTranspose_apply] using congrFun (congrFun hΦB.eq 1) 1

/-! ### Algorithm 3: Cross-tile single-qubit update (`alg:SingleQubitMultiTile`) -/

/-- Lower-triangular invariants for Algorithm 3 (`main.tex:468-473, 502-525`):
for `0 ≤ tj ≤ ti < 2 ^ (n - m - 1)` and `a' = a - m < n - m`:
1. `ti₀ ≥ tj₀`, `ti₁ > tj₀`, `ti₁ ≥ tj₁` (so `T_{ti₀,tj₀}`, `T_{ti₁,tj₀}`, `T_{ti₁,tj₁}` always
   lie in the lower triangle and within bounds `< 2 ^ (n - m)`).
2. `ti₀ ≠ tj₁` always (their `a'`-th bits differ).
3. If `¬ (ti₀ > tj₁)` then `ti₀ < tj₁`, so `(tj₁, ti₀)` lies strictly in the lower triangle. -/
theorem crossTile_lowerTri_invariants {n m a ti tj : ℕ} (ha_m : m ≤ a) (ha_n : a < n)
    (htj : tj ≤ ti) (hti : ti < 2 ^ (n - m - 1)) :
    let a' := a - m
    let ti₀ := insertBits ti 0 [a']
    let ti₁ := ti₀ + 2 ^ a'
    let tj₀ := insertBits tj 0 [a']
    let tj₁ := tj₀ + 2 ^ a'
    tj₀ ≤ ti₀ ∧ tj₀ < ti₁ ∧ tj₁ ≤ ti₁ ∧
      ti₀ < 2 ^ (n - m) ∧ ti₁ < 2 ^ (n - m) ∧ tj₀ < 2 ^ (n - m) ∧ tj₁ < 2 ^ (n - m) ∧
      ti₀ ≠ tj₁ ∧ (¬ (ti₀ > tj₁) → ti₀ < tj₁) := by
  intro a' ti₀ ti₁ tj₀ tj₁
  have ha' : a' < n - m := by omega
  have hti1_eq : ti₁ = insertBits ti 1 [a'] := (insertBits_single_one ti a').symm
  have htj1_eq : tj₁ = insertBits tj 1 [a'] := (insertBits_single_one tj a').symm
  have h1 : tj₀ ≤ ti₀ := (insertBits_single_zero_le_iff tj ti a').mpr htj
  have h2 : tj₀ < ti₁ := by
    have : 0 < 2 ^ a' := by positivity
    omega
  have h3 : tj₁ ≤ ti₁ := by omega
  have hti1_lt : ti₁ < 2 ^ (n - m) := by
    rw [hti1_eq]
    exact insertBits_lt (validActiveQubits_singleton ha') (by simpa using hti)
  have hti0_lt : ti₀ < 2 ^ (n - m) := lt_of_le_of_lt (Nat.le_add_right _ _) hti1_lt
  have htj1_lt : tj₁ < 2 ^ (n - m) := lt_of_le_of_lt h3 hti1_lt
  have htj0_lt : tj₀ < 2 ^ (n - m) := lt_of_le_of_lt (Nat.le_add_right _ _) htj1_lt
  have hne : ti₀ ≠ tj₁ := by
    rw [htj1_eq]
    exact insertBits_single_zero_ne_one ti tj a'
  refine ⟨h1, h2, h3, hti0_lt, hti1_lt, htj0_lt, htj1_lt, hne, fun hnot ↦ ?_⟩
  omega

/-- The list of lower-triangular tile coordinates `(p, q)` touched by iteration `(ti, tj)` of
Algorithm 3 (`alg:SingleQubitMultiTile`, `main.tex:503-525`):
- Subcase A (`ti₀ > tj₁`): `[(ti₀, tj₀), (ti₀, tj₁), (ti₁, tj₀), (ti₁, tj₁)]`
- Subcase B (`¬ ti₀ > tj₁ ∧ ti ≠ tj`): `[(ti₀, tj₀), (tj₁, ti₀), (ti₁, tj₀), (ti₁, tj₁)]`
- Subcase C (`ti = tj`): `[(ti₀, tj₀), (ti₁, tj₀), (ti₁, tj₁)]`. -/
def crossTileTouched (a' ti tj : ℕ) : List (ℕ × ℕ) :=
  let ti₀ := insertBits ti 0 [a']
  let ti₁ := ti₀ + 2 ^ a'
  let tj₀ := insertBits tj 0 [a']
  let tj₁ := tj₀ + 2 ^ a'
  if ti₀ > tj₁ then [(ti₀, tj₀), (ti₀, tj₁), (ti₁, tj₀), (ti₁, tj₁)]
  else if ti ≠ tj then [(ti₀, tj₀), (tj₁, ti₀), (ti₁, tj₀), (ti₁, tj₁)]
  else [(ti₀, tj₀), (ti₁, tj₀), (ti₁, tj₁)]

/-- Pairwise distinctness of the tiles accessed within a single iteration `(ti, tj)` of
Algorithm 3 (4 distinct tiles in Subcases A and B, 3 distinct tiles in Subcase C). -/
theorem crossTileTouched_nodup {a' ti tj : ℕ} :
    (crossTileTouched a' ti tj).Nodup := by
  unfold crossTileTouched
  dsimp only
  set ti₀ := insertBits ti 0 [a']
  set ti₁ := ti₀ + 2 ^ a'
  set tj₀ := insertBits tj 0 [a']
  set tj₁ := tj₀ + 2 ^ a'
  have hpos : 0 < 2 ^ a' := by positivity
  have hne01 : ti₀ ≠ tj₁ := by
    rw [show tj₁ = insertBits tj 1 [a'] from (insertBits_single_one tj a').symm]
    exact insertBits_single_zero_ne_one ti tj a'
  have hti_ne : ti₀ ≠ ti₁ := by omega
  have htj_ne : tj₀ ≠ tj₁ := by omega
  by_cases hA : ti₀ > tj₁
  · simp only [hA, ↓reduceIte, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      Prod.mk.injEq, hti_ne, htj_ne, and_false, false_and, or_self, not_false_eq_true,
      List.nodup_nil, and_self]
  · simp only [hA, ↓reduceIte]
    by_cases hB : ti ≠ tj
    · have hneq_ij : ti₀ ≠ tj₀ := fun heq ↦ hB (by
        have := congrArg (fun x ↦ extractSubspace x [a']) heq
        simpa [ti₀, tj₀, extractSubspace_insertBits] using this)
      have hneq_ij1 : ti₁ ≠ tj₁ := fun heq ↦ hneq_ij (by omega)
      simp only [ne_eq, hB, not_false_eq_true, ↓reduceIte, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, Prod.mk.injEq, hne01, hneq_ij, hneq_ij.symm,
        hneq_ij1.symm, hti_ne, htj_ne, and_false, false_and, or_self, List.nodup_nil,
        and_self]
    · simp only [hB, ↓reduceIte, List.nodup_cons, List.mem_cons, List.not_mem_nil,
        Prod.mk.injEq, hti_ne, htj_ne, and_false, false_and, or_self, not_false_eq_true,
        List.nodup_nil, and_self]

/-- Exact Tile-Grid Partition Theorem for Algorithm 3 (`alg:SingleQubitMultiTile`,
`main.tex:476-532`): every lower-triangular grid tile `(p, q)` (`0 ≤ q ≤ p < 2 ^ (n - m)`)
belongs to `crossTileTouched (a - m) ti tj` for a **UNIQUE** base-index pair `(ti, tj)` with
`0 ≤ tj ≤ ti < 2 ^ (n - m - 1)`. Hence every stored tile is updated exactly once and distinct
`(ti, tj)` iterations touch disjoint sets of tiles. -/
theorem crossTile_tile_partition {n m a : ℕ} (ha_m : m ≤ a) (ha_n : a < n)
    {p q : ℕ} (hqp : q ≤ p) (hp : p < 2 ^ (n - m)) :
    ∃! (t : { x : Fin (2 ^ (n - m - 1)) × Fin (2 ^ (n - m - 1)) // x.2 ≤ x.1 }),
      (p, q) ∈ crossTileTouched (a - m) t.1.1.val t.1.2.val := by
  set a' := a - m
  have ha' : a' < n - m := by omega
  let dp := (singleQubitEquiv (n - m) a' ha').symm ⟨p, hp⟩
  let dq := (singleQubitEquiv (n - m) a' ha').symm ⟨q, lt_of_le_of_lt hqp hp⟩
  have hdp2_cases : dp.2 = 0 ∨ dp.2 = 1 := by generalize dp.2 = x; fin_cases x <;> simp
  have hdq2_cases : dq.2 = 0 ∨ dq.2 = 1 := by generalize dq.2 = x; fin_cases x <;> simp
  have hp_eq : insertBits dp.1.val dp.2.val [a'] = p := by
    have h := congrArg Fin.val ((singleQubitEquiv (n - m) a' ha').apply_symm_apply ⟨p, hp⟩)
    rw [singleQubitEquiv_apply_val] at h
    exact h
  have hq_eq : insertBits dq.1.val dq.2.val [a'] = q := by
    have h := congrArg Fin.val ((singleQubitEquiv (n - m) a' ha').apply_symm_apply
      ⟨q, lt_of_le_of_lt hqp hp⟩)
    rw [singleQubitEquiv_apply_val] at h
    exact h
  have hmem_iff : ∀ (ti tj : Fin (2 ^ (n - m - 1))) (hle : tj ≤ ti),
      (p, q) ∈ crossTileTouched a' ti.val tj.val ↔
        (dp.1 = ti ∧ dq.1 = tj ∧ ¬ (dp.2 = 0 ∧ dq.2 = 1 ∧ ¬ (insertBits ti.val 0 [a'] >
            insertBits tj.val 1 [a']))) ∨
        (dp.1 = tj ∧ dq.1 = ti ∧ dp.2 = 1 ∧ dq.2 = 0 ∧ tj < ti ∧
          ¬ (insertBits ti.val 0 [a'] > insertBits tj.val 1 [a'])) := by
    intro ti tj hle
    have hinj : ∀ (x : Fin (2 ^ (n - m - 1))) (bx : Fin 2) (y : Fin (2 ^ (n - m - 1)))
        (by' : Fin 2),
        (insertBits x.val bx.val [a'] = p ∧ insertBits y.val by'.val [a'] = q) ↔
          (dp.1 = x ∧ dp.2 = bx ∧ dq.1 = y ∧ dq.2 = by') := by
      intro x bx y by'
      constructor
      · intro ⟨hx, hy⟩
        have h1 : singleQubitEquiv (n - m) a' ha' (x, bx) = ⟨p, hp⟩ :=
          Fin.ext (by rw [singleQubitEquiv_apply_val]; exact hx)
        have h2 : singleQubitEquiv (n - m) a' ha' (y, by') = ⟨q, lt_of_le_of_lt hqp hp⟩ :=
          Fin.ext (by rw [singleQubitEquiv_apply_val]; exact hy)
        have h1' : (x, bx) = dp := (Equiv.symm_apply_eq _).mpr h1.symm |>.symm
        have h2' : (y, by') = dq := (Equiv.symm_apply_eq _).mpr h2.symm |>.symm
        rcases Prod.mk.inj h1' with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2' with ⟨rfl, rfl⟩
        exact ⟨rfl, rfl, rfl, rfl⟩
      · rintro ⟨rfl, rfl, rfl, rfl⟩
        exact ⟨hp_eq, hq_eq⟩
    unfold crossTileTouched
    dsimp only
    rw [← insertBits_single_one ti.val a', ← insertBits_single_one tj.val a']
    by_cases hA : insertBits ti.val 0 [a'] > insertBits tj.val 1 [a']
    · simp only [hA, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
      have h00 := hinj ti 0 tj 0
      have h01 := hinj ti 0 tj 1
      have h10 := hinj ti 1 tj 0
      have h11 := hinj ti 1 tj 1
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · obtain ⟨rfl, _, rfl, _⟩ := h00.mp ⟨h1.symm, h2.symm⟩
          exact Or.inl ⟨rfl, rfl, by simp⟩
        · obtain ⟨rfl, _, rfl, _⟩ := h01.mp ⟨h1.symm, h2.symm⟩
          exact Or.inl ⟨rfl, rfl, by simp⟩
        · obtain ⟨rfl, _, rfl, _⟩ := h10.mp ⟨h1.symm, h2.symm⟩
          exact Or.inl ⟨rfl, rfl, by simp⟩
        · obtain ⟨rfl, _, rfl, _⟩ := h11.mp ⟨h1.symm, h2.symm⟩
          exact Or.inl ⟨rfl, rfl, by simp⟩
      · rintro (⟨rfl, rfl, _⟩ | ⟨_, _, _, _, _, hnotA⟩)
        · rcases hdp2_cases with h1 | h1 <;> rcases hdq2_cases with h2 | h2
          · exact Or.inl ⟨(h00.mpr ⟨rfl, h1, rfl, h2⟩).1.symm,
              (h00.mpr ⟨rfl, h1, rfl, h2⟩).2.symm⟩
          · exact Or.inr (Or.inl ⟨(h01.mpr ⟨rfl, h1, rfl, h2⟩).1.symm,
              (h01.mpr ⟨rfl, h1, rfl, h2⟩).2.symm⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨(h10.mpr ⟨rfl, h1, rfl, h2⟩).1.symm,
              (h10.mpr ⟨rfl, h1, rfl, h2⟩).2.symm⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨(h11.mpr ⟨rfl, h1, rfl, h2⟩).1.symm,
              (h11.mpr ⟨rfl, h1, rfl, h2⟩).2.symm⟩))
        · exact absurd trivial hnotA
    · simp only [hA, ↓reduceIte]
      by_cases hB : ti.val ≠ tj.val
      · have hlt_ij : tj < ti := lt_of_le_of_ne hle (fun h ↦ hB (congrArg Fin.val h).symm)
        simp only [ne_eq, hB, not_false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
          or_false, Prod.mk.injEq]
        have h00 := hinj ti 0 tj 0
        have h01adj := hinj tj 1 ti 0
        have h10 := hinj ti 1 tj 0
        have h11 := hinj ti 1 tj 1
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · obtain ⟨rfl, hdp2, rfl, hdq2⟩ := h00.mp ⟨h1.symm, h2.symm⟩
            exact Or.inl ⟨rfl, rfl, by simp [hdp2, hdq2]⟩
          · obtain ⟨rfl, hdp2, rfl, hdq2⟩ := h01adj.mp ⟨h1.symm, h2.symm⟩
            exact Or.inr ⟨rfl, rfl, hdp2, hdq2, hlt_ij, trivial⟩
          · obtain ⟨rfl, hdp2, rfl, _⟩ := h10.mp ⟨h1.symm, h2.symm⟩
            exact Or.inl ⟨rfl, rfl, by simp [hdp2]⟩
          · obtain ⟨rfl, hdp2, rfl, _⟩ := h11.mp ⟨h1.symm, h2.symm⟩
            exact Or.inl ⟨rfl, rfl, by simp [hdp2]⟩
        · rintro (⟨rfl, rfl, hnot01⟩ | ⟨rfl, rfl, hdp2, hdq2, _, _⟩)
          · rcases hdp2_cases with h1 | h1 <;> rcases hdq2_cases with h2 | h2
            · exact Or.inl ⟨(h00.mpr ⟨rfl, h1, rfl, h2⟩).1.symm,
                (h00.mpr ⟨rfl, h1, rfl, h2⟩).2.symm⟩
            · exact absurd ⟨h1, h2, trivial⟩ hnot01
            · exact Or.inr (Or.inr (Or.inl ⟨(h10.mpr ⟨rfl, h1, rfl, h2⟩).1.symm,
                (h10.mpr ⟨rfl, h1, rfl, h2⟩).2.symm⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨(h11.mpr ⟨rfl, h1, rfl, h2⟩).1.symm,
                (h11.mpr ⟨rfl, h1, rfl, h2⟩).2.symm⟩))
          · exact Or.inr (Or.inl ⟨(h01adj.mpr ⟨rfl, hdp2, rfl, hdq2⟩).1.symm,
              (h01adj.mpr ⟨rfl, hdp2, rfl, hdq2⟩).2.symm⟩)
      · have heq_ij : ti = tj := Fin.ext (not_ne_iff.mp hB)
        subst heq_ij
        simp only [hB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
        have h00 := hinj ti 0 ti 0
        have h10 := hinj ti 1 ti 0
        have h11 := hinj ti 1 ti 1
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
          · obtain ⟨hdp1, hdp2, hdq1, hdq2⟩ := h00.mp ⟨h1.symm, h2.symm⟩
            exact Or.inl ⟨hdp1, hdq1, by simp [hdp2, hdq2]⟩
          · obtain ⟨hdp1, hdp2, hdq1, _⟩ := h10.mp ⟨h1.symm, h2.symm⟩
            exact Or.inl ⟨hdp1, hdq1, by simp [hdp2]⟩
          · obtain ⟨hdp1, hdp2, hdq1, _⟩ := h11.mp ⟨h1.symm, h2.symm⟩
            exact Or.inl ⟨hdp1, hdq1, by simp [hdp2]⟩
        · rintro (⟨hdp1, hdq1, hnot01⟩ | ⟨_, _, _, _, hlt, _⟩)
          · rcases hdp2_cases with h1 | h1 <;> rcases hdq2_cases with h2 | h2
            · exact Or.inl ⟨(h00.mpr ⟨hdp1, h1, hdq1, h2⟩).1.symm,
                (h00.mpr ⟨hdp1, h1, hdq1, h2⟩).2.symm⟩
            · exact absurd ⟨h1, h2, not_false⟩ hnot01
            · exact Or.inr (Or.inl ⟨(h10.mpr ⟨hdp1, h1, hdq1, h2⟩).1.symm,
                (h10.mpr ⟨hdp1, h1, hdq1, h2⟩).2.symm⟩)
            · exact Or.inr (Or.inr ⟨(h11.mpr ⟨hdp1, h1, hdq1, h2⟩).1.symm,
                (h11.mpr ⟨hdp1, h1, hdq1, h2⟩).2.symm⟩)
          · exact absurd hlt (lt_irrefl _)
  by_cases hord : dq.1 ≤ dp.1
  · refine ⟨⟨(dp.1, dq.1), hord⟩, ?_, ?_⟩
    · dsimp only
      rw [hmem_iff dp.1 dq.1 hord]
      refine Or.inl ⟨rfl, rfl, ?_⟩
      rintro ⟨hdp2, hdq2, hnotA⟩
      have hp0 : p = insertBits dp.1.val 0 [a'] := by rw [← hp_eq, hdp2]; rfl
      have hq1 : q = insertBits dq.1.val 1 [a'] := by rw [← hq_eq, hdq2]; rfl
      have hne : p ≠ q := by rw [hp0, hq1]; exact insertBits_single_zero_ne_one _ _ _
      have hgt : insertBits dp.1.val 0 [a'] > insertBits dq.1.val 1 [a'] := by omega
      exact hnotA hgt
    · rintro ⟨⟨ti, tj⟩, hle⟩ hmem
      dsimp only at hmem
      rw [hmem_iff ti tj hle] at hmem
      rcases hmem with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _, hlt, _⟩
      · rfl
      · exact absurd hlt (not_lt.mpr hord)
  · have hlt_pq : dp.1 < dq.1 := lt_of_not_ge hord
    have hbits :
        dp.2 = 1 ∧ dq.2 = 0 ∧ ¬ (insertBits dq.1.val 0 [a'] > insertBits dp.1.val 1 [a']) := by
      rcases hdp2_cases with h1 | h1 <;> rcases hdq2_cases with h2 | h2
      · have hp0 : p = insertBits dp.1.val 0 [a'] := by rw [← hp_eq, h1]; rfl
        have hq0 : q = insertBits dq.1.val 0 [a'] := by rw [← hq_eq, h2]; rfl
        have : p < q := by rw [hp0, hq0]; exact (insertBits_single_zero_lt_iff _ _ _).mpr hlt_pq
        omega
      · have hp0 : p = insertBits dp.1.val 0 [a'] := by rw [← hp_eq, h1]; rfl
        have hq1 : q = insertBits dq.1.val 1 [a'] := by rw [← hq_eq, h2]; rfl
        have hq0 : insertBits dp.1.val 0 [a'] < insertBits dq.1.val 0 [a'] :=
          (insertBits_single_zero_lt_iff _ _ _).mpr hlt_pq
        have : p < q := by
          rw [hp0, hq1, insertBits_single_one]
          exact Nat.lt_add_right (2 ^ a') hq0
        omega
      · refine ⟨h1, h2, ?_⟩
        have hp1 : p = insertBits dp.1.val 1 [a'] := by rw [← hp_eq, h1]; rfl
        have hq0 : q = insertBits dq.1.val 0 [a'] := by rw [← hq_eq, h2]; rfl
        omega
      · have hp1 : p = insertBits dp.1.val 1 [a'] := by rw [← hp_eq, h1]; rfl
        have hq1 : q = insertBits dq.1.val 1 [a'] := by rw [← hq_eq, h2]; rfl
        have h0 : insertBits dp.1.val 0 [a'] < insertBits dq.1.val 0 [a'] :=
          (insertBits_single_zero_lt_iff _ _ _).mpr hlt_pq
        have : p < q := by rw [hp1, hq1, insertBits_single_one, insertBits_single_one]; omega
        omega
    refine ⟨⟨(dq.1, dp.1), le_of_lt hlt_pq⟩, ?_, ?_⟩
    · dsimp only
      rw [hmem_iff dq.1 dp.1 (le_of_lt hlt_pq)]
      exact Or.inr ⟨rfl, rfl, hbits.1, hbits.2.1, hlt_pq, hbits.2.2⟩
    · rintro ⟨⟨ti, tj⟩, hle⟩ hmem
      dsimp only at hmem
      rw [hmem_iff ti tj hle] at hmem
      rcases hmem with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _, _, _, _⟩
      · exact absurd hle (not_le.mpr hlt_pq)
      · rfl

/-- Single `(ti, tj)` iteration of Algorithm 3 (`alg:SingleQubitMultiTile`, `main.tex:492-525`):
reads the 3 or 4 tiles, invokes `crossTile` (Subcase A), `crossTileAdj` (Subcase B), or
`crossTileDiag` (Subcase C), and writes the updated tiles back into `h[]`. -/
def crossTileStep (n m a : ℕ) (ha_m : m ≤ a) (ha_n : a < n)
    (S : Matrix (Fin 4) (Fin 4) ℂ) (h : TiledArray n m)
    (ti tj : ℕ) (htj : tj ≤ ti) (hti : ti < 2 ^ (n - m - 1)) : TiledArray n m :=
  let a' := a - m
  let ti₀ := insertBits ti 0 [a']
  let ti₁ := ti₀ + 2 ^ a'
  let tj₀ := insertBits tj 0 [a']
  let tj₁ := tj₀ + 2 ^ a'
  have hinv := crossTile_lowerTri_invariants ha_m ha_n htj hti
  have hdim : tileGridDim n m = 2 ^ (n - m) := tileGridDim_of_le (le_trans ha_m (le_of_lt ha_n))
  let T00 := readTile n m h ti₀ tj₀ hinv.1 (hdim ▸ hinv.2.2.2.1)
  let T10 := readTile n m h ti₁ tj₀ (le_of_lt hinv.2.1) (hdim ▸ hinv.2.2.2.2.1)
  let T11 := readTile n m h ti₁ tj₁ hinv.2.2.1 (hdim ▸ hinv.2.2.2.2.1)
  if hA : ti₀ > tj₁ then
    let T01 := readTile n m h ti₀ tj₁ (le_of_lt hA) (hdim ▸ hinv.2.2.2.1)
    let res := crossTile m T00 T01 T10 T11 S
    let h1 := writeTile n m h ti₀ tj₀ res.1
    let h2 := writeTile n m h1 ti₀ tj₁ res.2.1
    let h3 := writeTile n m h2 ti₁ tj₀ res.2.2.1
    writeTile n m h3 ti₁ tj₁ res.2.2.2
  else if ti ≠ tj then
    have hlt : ti₀ < tj₁ := hinv.2.2.2.2.2.2.2.2 hA
    let T01adj := readTile n m h tj₁ ti₀ (le_of_lt hlt) (hdim ▸ hinv.2.2.2.2.2.2.1)
    let res := crossTileAdj m T00 T01adj T10 T11 S
    let h1 := writeTile n m h ti₀ tj₀ res.1
    let h2 := writeTile n m h1 tj₁ ti₀ res.2.1
    let h3 := writeTile n m h2 ti₁ tj₀ res.2.2.1
    writeTile n m h3 ti₁ tj₁ res.2.2.2
  else
    let res := crossTileDiag m T00 T10 T11 S
    let h1 := writeTile n m h ti₀ tj₀ res.1
    let h2 := writeTile n m h1 ti₁ tj₀ res.2.1
    writeTile n m h2 ti₁ tj₁ res.2.2

/-- Lower-triangular list of all `(ti, tj)` pairs with `0 ≤ tj ≤ ti < nb`, in the exact nested
loop order of Algorithm 3 (`for ti = 0 .. nb - 1: for tj = 0 .. ti`, `main.tex:491-497`). -/
def crossTileLoopPairs (nb : ℕ) : List { x : Fin nb × Fin nb // x.2 ≤ x.1 } :=
  (List.finRange nb).flatMap fun ti ↦
    (List.finRange (ti.val + 1)).map fun tj ↦
      ⟨(ti, ⟨tj.val, lt_of_lt_of_le tj.isLt ti.isLt⟩), Nat.le_of_lt_succ tj.isLt⟩

lemma crossTileLoopPairs_nodup (nb : ℕ) : (crossTileLoopPairs nb).Nodup := by
  unfold crossTileLoopPairs
  rw [List.nodup_flatMap]
  refine ⟨fun _ _ ↦ (List.nodup_finRange _).map (fun _ _ h ↦ by
      have h2 := congrArg (fun x : { x : Fin nb × Fin nb // x.2 ≤ x.1 } ↦ x.1.2.val) h
      exact Fin.ext h2), ?_⟩
  exact (List.nodup_finRange nb).imp fun {i₁ i₂} hne x hx1 hx2 ↦ by
    rw [List.mem_map] at hx1 hx2
    rcases hx1 with ⟨_, _, rfl⟩
    rcases hx2 with ⟨_, _, heq⟩
    have h1 := congrArg (fun y : { y : Fin nb × Fin nb // y.2 ≤ y.1 } ↦ y.1.1) heq
    exact hne h1.symm

lemma mem_crossTileLoopPairs {nb : ℕ} (p : { x : Fin nb × Fin nb // x.2 ≤ x.1 }) :
    p ∈ crossTileLoopPairs nb := by
  rcases p with ⟨⟨ti, tj⟩, hle⟩
  unfold crossTileLoopPairs
  rw [List.mem_flatMap]
  refine ⟨ti, List.mem_finRange ti, List.mem_map.mpr ?_⟩
  refine ⟨⟨tj.val, Nat.lt_succ_of_le hle⟩, List.mem_finRange _, rfl⟩

/-- Algorithm 3 (`alg:SingleQubitMultiTile`, `main.tex:476-532`): updates an `n`-qubit Hermitian
matrix stored in tiled format (`M = 2 ^ m`) for a single-qubit quantum operation on `a ∈ [m, n-1]`
by iterating over all lower-triangular tile base-index pairs `(ti, tj)` (`0 ≤ tj ≤ ti < N/(2M)`). -/
def crossTileUpdate (n m a : ℕ) (ha_m : m ≤ a) (ha_n : a < n)
    (S : Matrix (Fin 4) (Fin 4) ℂ) (h : TiledArray n m) : TiledArray n m :=
  (crossTileLoopPairs (2 ^ (n - m - 1))).foldl
    (fun acc p ↦ crossTileStep n m a ha_m ha_n S acc p.1.1.val p.1.2.val p.2 p.1.1.isLt) h

/-- Reading any tile `(p, q)` not in `crossTileTouched (a - m) ti tj` is unchanged by
`crossTileStep`. -/
private lemma readTile_crossTileStep_of_not_mem {n m a ti tj p q : ℕ}
    (ha_m : m ≤ a) (ha_n : a < n) (htj : tj ≤ ti) (hti : ti < 2 ^ (n - m - 1))
    (hqp : q ≤ p) (hp : p < tileGridDim n m)
    (hnot : (p, q) ∉ crossTileTouched (a - m) ti tj)
    (S : Matrix (Fin 4) (Fin 4) ℂ) (h : TiledArray n m) :
    readTile n m (crossTileStep n m a ha_m ha_n S h ti tj htj hti) p q hqp hp =
      readTile n m h p q hqp hp := by
  have hinv := crossTile_lowerTri_invariants ha_m ha_n htj hti
  unfold crossTileStep
  unfold crossTileTouched at hnot
  dsimp only at hnot ⊢
  by_cases hA : insertBits ti 0 [a - m] > insertBits tj 0 [a - m] + 2 ^ (a - m)
  · simp only [hA, ↓reduceDIte, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hnot ⊢
    rw [readTile_writeTile_of_ne _ hinv.2.2.1 hqp hp (Ne.symm hnot.2.2.2),
      readTile_writeTile_of_ne _ (le_of_lt hinv.2.1) hqp hp (Ne.symm hnot.2.2.1),
      readTile_writeTile_of_ne _ (le_of_lt hA) hqp hp (Ne.symm hnot.2.1),
      readTile_writeTile_of_ne _ hinv.1 hqp hp (Ne.symm hnot.1)]
  · simp only [hA, ↓reduceDIte, ↓reduceIte] at hnot ⊢
    by_cases hB : ti ≠ tj
    · simp only [ne_eq, hB, not_false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false, not_or] at hnot ⊢
      have hlt := hinv.2.2.2.2.2.2.2.2 hA
      rw [readTile_writeTile_of_ne _ hinv.2.2.1 hqp hp (Ne.symm hnot.2.2.2),
        readTile_writeTile_of_ne _ (le_of_lt hinv.2.1) hqp hp (Ne.symm hnot.2.2.1),
        readTile_writeTile_of_ne _ (le_of_lt hlt) hqp hp (Ne.symm hnot.2.1),
        readTile_writeTile_of_ne _ hinv.1 hqp hp (Ne.symm hnot.1)]
    · simp only [hB, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnot ⊢
      rw [readTile_writeTile_of_ne _ hinv.2.2.1 hqp hp (Ne.symm hnot.2.2),
        readTile_writeTile_of_ne _ (le_of_lt hinv.2.1) hqp hp (Ne.symm hnot.2.1),
        readTile_writeTile_of_ne _ hinv.1 hqp hp (Ne.symm hnot.1)]

/-- Per-iteration correctness of `crossTileStep` across all three branches (Subcases A, B, C):
if `h` agrees with `encodeTiled n m H` (for Hermitian `H`) on every tile touched by `(ti, tj)`,
then after `crossTileStep` with `transferMatrixRow L`, every tile touched by `(ti, tj)` equals
`encodeTiled n m (Φ H)`. -/
private lemma readTile_crossTileStep_of_mem {n m a ti tj : ℕ}
    (ha_m : m ≤ a) (ha_n : a < n) (htj : tj ≤ ti) (hti : ti < 2 ^ (n - m - 1))
    {α : Type*} [Fintype α] (L : α → Matrix (Fin 2) (Fin 2) ℂ)
    {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hH : H.IsHermitian)
    (h : TiledArray n m)
    (hagree : ∀ (p q : ℕ) (hqp : q ≤ p) (hp : p < tileGridDim n m),
      (p, q) ∈ crossTileTouched (a - m) ti tj →
      readTile n m h p q hqp hp = readTile n m (encodeTiled n m H) p q hqp hp) :
    let ΦH := krausMap (fun i ↦ embedLocalOp n [a] (validActiveQubits_singleton ha_n) (L i)) H
    ∀ (p q : ℕ) (hqp : q ≤ p) (hp : p < tileGridDim n m),
      (p, q) ∈ crossTileTouched (a - m) ti tj →
      readTile n m (crossTileStep n m a ha_m ha_n (transferMatrixRow L) h ti tj htj hti) p q
          hqp hp =
        readTile n m (encodeTiled n m ΦH) p q hqp hp := by
  intro ΦH
  set a' := a - m
  set ti₀ := insertBits ti 0 [a']
  set ti₁ := ti₀ + 2 ^ a'
  set tj₀ := insertBits tj 0 [a']
  set tj₁ := tj₀ + 2 ^ a'
  have hinv := crossTile_lowerTri_invariants ha_m ha_n htj hti
  have hmn : m ≤ n := le_trans ha_m (le_of_lt ha_n)
  have hdim : tileGridDim n m = 2 ^ (n - m) := tileGridDim_of_le hmn
  have hti₀_lt : ti₀ < tileGridDim n m := hdim ▸ hinv.2.2.2.1
  have hti₁_lt : ti₁ < tileGridDim n m := hdim ▸ hinv.2.2.2.2.1
  have htj₀_lt : tj₀ < tileGridDim n m := hdim ▸ hinv.2.2.2.2.2.1
  have htj₁_lt : tj₁ < tileGridDim n m := hdim ▸ hinv.2.2.2.2.2.2.1
  have hsr_lt : ∀ r : ℕ, r < 2 ^ m → ti * 2 ^ m + r < 2 ^ (n - 1) := by
    intro r hr
    have hmul : (ti + 1) * 2 ^ m ≤ 2 ^ (n - m - 1) * 2 ^ m := Nat.mul_le_mul_right _ hti
    have hpow : 2 ^ (n - m - 1) * 2 ^ m = 2 ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    nlinarith
  have hsc_lt : ∀ c : ℕ, c < 2 ^ m → tj * 2 ^ m + c < 2 ^ (n - 1) := by
    intro c hc
    have htj' : tj < 2 ^ (n - m - 1) := lt_of_le_of_lt htj hti
    have hmul : (tj + 1) * 2 ^ m ≤ 2 ^ (n - m - 1) * 2 ^ m := Nat.mul_le_mul_right _ htj'
    have hpow : 2 ^ (n - m - 1) * 2 ^ m = 2 ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    nlinarith
  have htile_val : ∀ (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (r c : Fin (2 ^ m)) (br bc : Fin 2)
      (tp tq : ℕ) (htp : tp = insertBits ti br.val [a']) (htq : tq = insertBits tj bc.val [a'])
      (htp_lt : tp < tileGridDim n m) (htq_lt : tq < tileGridDim n m),
      extractTileMatrix n m M ⟨tp, htp_lt⟩ ⟨tq, htq_lt⟩ r c =
        M (singleQubitEquiv n a ha_n (⟨ti * 2 ^ m + r.val, hsr_lt r.val r.isLt⟩, br))
          (singleQubitEquiv n a ha_n (⟨tj * 2 ^ m + c.val, hsc_lt c.val c.isLt⟩, bc)) := by
    intro M r c br bc tp tq htp htq htp_lt htq_lt
    rw [extractTileMatrix_apply]
    have hI : tp * 2 ^ m + r.val =
        (singleQubitEquiv n a ha_n (⟨ti * 2 ^ m + r.val, hsr_lt r.val r.isLt⟩, br)).val := by
      rw [singleQubitEquiv_apply_val, htp]
      exact (insertBits_crossTile_split ha_m r.isLt).symm
    have hJ : tq * 2 ^ m + c.val =
        (singleQubitEquiv n a ha_n (⟨tj * 2 ^ m + c.val, hsc_lt c.val c.isLt⟩, bc)).val := by
      rw [singleQubitEquiv_apply_val, htq]
      exact (insertBits_crossTile_split ha_m c.isLt).symm
    have hIlt : tp * 2 ^ m + r.val < 2 ^ n := by rw [hI]; exact (singleQubitEquiv n a ha_n _).isLt
    have hJlt : tq * 2 ^ m + c.val < 2 ^ n := by rw [hJ]; exact (singleQubitEquiv n a ha_n _).isLt
    simp only [hIlt, hJlt, ↓reduceDIte]
    exact congrArg₂ M (Fin.ext hI) (Fin.ext hJ)
  have hB_apply : ∀ (r c : Fin (2 ^ m)),
      let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun br bc ↦
        H (singleQubitEquiv n a ha_n (⟨ti * 2 ^ m + r.val, hsr_lt r.val r.isLt⟩, br))
          (singleQubitEquiv n a ha_n (⟨tj * 2 ^ m + c.val, hsc_lt c.val c.isLt⟩, bc))
      transferMatrixRow L *ᵥ
          ![extractTileMatrix n m H ⟨ti₀, hti₀_lt⟩ ⟨tj₀, htj₀_lt⟩ r c,
            extractTileMatrix n m H ⟨ti₀, hti₀_lt⟩ ⟨tj₁, htj₁_lt⟩ r c,
            extractTileMatrix n m H ⟨ti₁, hti₁_lt⟩ ⟨tj₀, htj₀_lt⟩ r c,
            extractTileMatrix n m H ⟨ti₁, hti₁_lt⟩ ⟨tj₁, htj₁_lt⟩ r c] =
        ![extractTileMatrix n m ΦH ⟨ti₀, hti₀_lt⟩ ⟨tj₀, htj₀_lt⟩ r c,
          extractTileMatrix n m ΦH ⟨ti₀, hti₀_lt⟩ ⟨tj₁, htj₁_lt⟩ r c,
          extractTileMatrix n m ΦH ⟨ti₁, hti₁_lt⟩ ⟨tj₀, htj₀_lt⟩ r c,
          extractTileMatrix n m ΦH ⟨ti₁, hti₁_lt⟩ ⟨tj₁, htj₁_lt⟩ r c] := by
    intro r c B
    have hv0 : extractTileMatrix n m H ⟨ti₀, hti₀_lt⟩ ⟨tj₀, htj₀_lt⟩ r c = B 0 0 :=
      htile_val H r c 0 0 ti₀ tj₀ rfl rfl hti₀_lt htj₀_lt
    have hv1 : extractTileMatrix n m H ⟨ti₀, hti₀_lt⟩ ⟨tj₁, htj₁_lt⟩ r c = B 0 1 :=
      htile_val H r c 0 1 ti₀ tj₁ rfl (insertBits_single_one tj a').symm hti₀_lt htj₁_lt
    have hv2 : extractTileMatrix n m H ⟨ti₁, hti₁_lt⟩ ⟨tj₀, htj₀_lt⟩ r c = B 1 0 :=
      htile_val H r c 1 0 ti₁ tj₀ (insertBits_single_one ti a').symm rfl hti₁_lt htj₀_lt
    have hv3 : extractTileMatrix n m H ⟨ti₁, hti₁_lt⟩ ⟨tj₁, htj₁_lt⟩ r c = B 1 1 :=
      htile_val H r c 1 1 ti₁ tj₁ (insertBits_single_one ti a').symm
        (insertBits_single_one tj a').symm hti₁_lt htj₁_lt
    rw [hv0, hv1, hv2, hv3, transferMatrixRow_two_apply L B]
    have h00 : krausMap L B 0 0 = extractTileMatrix n m ΦH ⟨ti₀, hti₀_lt⟩ ⟨tj₀, htj₀_lt⟩ r c := by
      rw [htile_val ΦH r c 0 0 ti₀ tj₀ rfl rfl hti₀_lt htj₀_lt]
      exact (singleQubit_krausMap_apply ha_n L H _ _ 0 0).symm
    have h01 : krausMap L B 0 1 = extractTileMatrix n m ΦH ⟨ti₀, hti₀_lt⟩ ⟨tj₁, htj₁_lt⟩ r c := by
      rw [htile_val ΦH r c 0 1 ti₀ tj₁ rfl (insertBits_single_one tj a').symm hti₀_lt htj₁_lt]
      exact (singleQubit_krausMap_apply ha_n L H _ _ 0 1).symm
    have h10 : krausMap L B 1 0 = extractTileMatrix n m ΦH ⟨ti₁, hti₁_lt⟩ ⟨tj₀, htj₀_lt⟩ r c := by
      rw [htile_val ΦH r c 1 0 ti₁ tj₀ (insertBits_single_one ti a').symm rfl hti₁_lt htj₀_lt]
      exact (singleQubit_krausMap_apply ha_n L H _ _ 1 0).symm
    have h11 : krausMap L B 1 1 = extractTileMatrix n m ΦH ⟨ti₁, hti₁_lt⟩ ⟨tj₁, htj₁_lt⟩ r c := by
      rw [htile_val ΦH r c 1 1 ti₁ tj₁ (insertBits_single_one ti a').symm
        (insertBits_single_one tj a').symm hti₁_lt htj₁_lt]
      exact (singleQubit_krausMap_apply ha_n L H _ _ 1 1).symm
    rw [h00, h01, h10, h11]
  have hM : 0 < 2 ^ m := by positivity
  have hsplit_k : ∀ k : Fin ((2 ^ m) ^ 2),
      ∃ (r c : Fin (2 ^ m)), k = ⟨tileElemIdx m r.val c.val, tileElemIdx_lt r.isLt c.isLt⟩ := by
    intro k
    let r : Fin (2 ^ m) :=
      ⟨k.val / 2 ^ m, (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [sq] using k.isLt)⟩
    let c : Fin (2 ^ m) := ⟨k.val % 2 ^ m, Nat.mod_lt _ hM⟩
    refine ⟨r, c, Fin.ext ?_⟩
    dsimp only
    rw [tileElemIdx_eq, mul_comm]
    exact (Nat.div_add_mod k.val (2 ^ m)).symm
  have hread : ∀ (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (tp tq : ℕ)
      (hle : tq ≤ tp) (hlt : tp < tileGridDim n m) (r c : Fin (2 ^ m)),
      readTile n m (encodeTiled n m M) tp tq hle hlt
          ⟨tileElemIdx m r.val c.val, tileElemIdx_lt r.isLt c.isLt⟩ =
        extractTileMatrix n m M ⟨tp, hlt⟩ ⟨tq, lt_of_le_of_lt hle hlt⟩ r c :=
    fun M tp tq hle hlt r c ↦ readTile_encodeTiled hle hlt r.isLt c.isLt M
  have htrans : ∀ (r c : Fin (2 ^ m)),
      tileTransposeIdx m ⟨tileElemIdx m r.val c.val, tileElemIdx_lt r.isLt c.isLt⟩ =
        ⟨tileElemIdx m c.val r.val, tileElemIdx_lt c.isLt r.isLt⟩ :=
    fun r c ↦ tileTransposeIdx_tileElemIdx r.isLt c.isLt
  have hΦH_herm : ΦH.IsHermitian := krausMap_isHermitian _ hH
  intro p q hqp hp hmem
  have hnodup := crossTileTouched_nodup (a' := a') (ti := ti) (tj := tj)
  unfold crossTileStep
  unfold crossTileTouched at hmem hnodup
  dsimp only at hmem hnodup ⊢
  change readTile n m
      (if hA : ti₀ > tj₁ then
          let res := crossTile m
            (readTile n m h ti₀ tj₀ hinv.1 (hdim ▸ hinv.2.2.2.1))
            (readTile n m h ti₀ tj₁ (le_of_lt hA) (hdim ▸ hinv.2.2.2.1))
            (readTile n m h ti₁ tj₀ (le_of_lt hinv.2.1) (hdim ▸ hinv.2.2.2.2.1))
            (readTile n m h ti₁ tj₁ hinv.2.2.1 (hdim ▸ hinv.2.2.2.2.1)) (transferMatrixRow L)
          writeTile n m (writeTile n m (writeTile n m (writeTile n m h ti₀ tj₀ res.1)
            ti₀ tj₁ res.2.1) ti₁ tj₀ res.2.2.1) ti₁ tj₁ res.2.2.2
        else if ti ≠ tj then
          let res := crossTileAdj m
            (readTile n m h ti₀ tj₀ hinv.1 (hdim ▸ hinv.2.2.2.1))
            (readTile n m h tj₁ ti₀ (le_of_lt (hinv.2.2.2.2.2.2.2.2 hA))
              (hdim ▸ hinv.2.2.2.2.2.2.1))
            (readTile n m h ti₁ tj₀ (le_of_lt hinv.2.1) (hdim ▸ hinv.2.2.2.2.1))
            (readTile n m h ti₁ tj₁ hinv.2.2.1 (hdim ▸ hinv.2.2.2.2.1)) (transferMatrixRow L)
          writeTile n m (writeTile n m (writeTile n m (writeTile n m h ti₀ tj₀ res.1)
            tj₁ ti₀ res.2.1) ti₁ tj₀ res.2.2.1) ti₁ tj₁ res.2.2.2
        else
          let res := crossTileDiag m
            (readTile n m h ti₀ tj₀ hinv.1 (hdim ▸ hinv.2.2.2.1))
            (readTile n m h ti₁ tj₀ (le_of_lt hinv.2.1) (hdim ▸ hinv.2.2.2.2.1))
            (readTile n m h ti₁ tj₁ hinv.2.2.1 (hdim ▸ hinv.2.2.2.2.1)) (transferMatrixRow L)
          writeTile n m (writeTile n m (writeTile n m h ti₀ tj₀ res.1)
            ti₁ tj₀ res.2.1) ti₁ tj₁ res.2.2) p q hqp hp =
      readTile n m (encodeTiled n m ΦH) p q hqp hp
  change (p, q) ∈ (if ti₀ > tj₁ then [(ti₀, tj₀), (ti₀, tj₁), (ti₁, tj₀), (ti₁, tj₁)]
      else if ti ≠ tj then [(ti₀, tj₀), (tj₁, ti₀), (ti₁, tj₀), (ti₁, tj₁)]
      else [(ti₀, tj₀), (ti₁, tj₀), (ti₁, tj₁)]) at hmem
  change (if ti₀ > tj₁ then [(ti₀, tj₀), (ti₀, tj₁), (ti₁, tj₀), (ti₁, tj₁)]
      else if ti ≠ tj then [(ti₀, tj₀), (tj₁, ti₀), (ti₁, tj₀), (ti₁, tj₁)]
      else [(ti₀, tj₀), (ti₁, tj₀), (ti₁, tj₁)]).Nodup at hnodup
  by_cases hA : ti₀ > tj₁
  · -- Subcase A: all 4 tiles are in the lower triangle, using `crossTile`
    simp only [hA, ↓reduceDIte, ↓reduceIte] at hmem hnodup ⊢
    have hctA : crossTileTouched a' ti tj = [(ti₀, tj₀), (ti₀, tj₁), (ti₁, tj₀), (ti₁, tj₁)] := by
      unfold crossTileTouched; dsimp only
      change (if ti₀ > tj₁ then [(ti₀, tj₀), (ti₀, tj₁), (ti₁, tj₀), (ti₁, tj₁)] else _) = _
      simp only [hA, ↓reduceIte]
    have hT00 : readTile n m h ti₀ tj₀ hinv.1 (hdim ▸ hinv.2.2.2.1) =
        readTile n m (encodeTiled n m H) ti₀ tj₀ hinv.1 hti₀_lt :=
      hagree ti₀ tj₀ hinv.1 hti₀_lt (by rw [hctA]; simp)
    have hT01 : readTile n m h ti₀ tj₁ (le_of_lt hA) (hdim ▸ hinv.2.2.2.1) =
        readTile n m (encodeTiled n m H) ti₀ tj₁ (le_of_lt hA) hti₀_lt :=
      hagree ti₀ tj₁ (le_of_lt hA) hti₀_lt (by rw [hctA]; simp)
    have hT10 : readTile n m h ti₁ tj₀ (le_of_lt hinv.2.1) (hdim ▸ hinv.2.2.2.2.1) =
        readTile n m (encodeTiled n m H) ti₁ tj₀ (le_of_lt hinv.2.1) hti₁_lt :=
      hagree ti₁ tj₀ (le_of_lt hinv.2.1) hti₁_lt (by rw [hctA]; simp)
    have hT11 : readTile n m h ti₁ tj₁ hinv.2.2.1 (hdim ▸ hinv.2.2.2.2.1) =
        readTile n m (encodeTiled n m H) ti₁ tj₁ hinv.2.2.1 hti₁_lt :=
      hagree ti₁ tj₁ hinv.2.2.1 hti₁_lt (by rw [hctA]; simp)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [readTile_writeTile_of_ne _ hinv.2.2.1 hqp hp (Ne.symm hnodup.1.2.2),
        readTile_writeTile_of_ne _ (le_of_lt hinv.2.1) hqp hp (Ne.symm hnodup.1.2.1),
        readTile_writeTile_of_ne _ (le_of_lt hA) hqp hp (Ne.symm hnodup.1.1),
        readTile_writeTile_self]
      ext k; obtain ⟨r, c, rfl⟩ := hsplit_k k
      simp only [crossTile, hT00, hT01, hT10, hT11, hread]
      exact congrFun (hB_apply r c) 0
    · rw [readTile_writeTile_of_ne _ hinv.2.2.1 hqp hp (Ne.symm hnodup.2.1.2),
        readTile_writeTile_of_ne _ (le_of_lt hinv.2.1) hqp hp (Ne.symm hnodup.2.1.1),
        readTile_writeTile_self]
      ext k; obtain ⟨r, c, rfl⟩ := hsplit_k k
      simp only [crossTile, hT00, hT01, hT10, hT11, hread]
      exact congrFun (hB_apply r c) 1
    · rw [readTile_writeTile_of_ne _ hinv.2.2.1 hqp hp (Ne.symm hnodup.2.2.1),
        readTile_writeTile_self]
      ext k; obtain ⟨r, c, rfl⟩ := hsplit_k k
      simp only [crossTile, hT00, hT01, hT10, hT11, hread]
      exact congrFun (hB_apply r c) 2
    · rw [readTile_writeTile_self]
      ext k; obtain ⟨r, c, rfl⟩ := hsplit_k k
      simp only [crossTile, hT00, hT01, hT10, hT11, hread]
      exact congrFun (hB_apply r c) 3
  · simp only [hA, ↓reduceDIte, ↓reduceIte] at hmem hnodup ⊢
    by_cases hB : ti ≠ tj
    · -- Subcase B: T01 lies in upper triangle, stored as adjoint T01adj = T_{tj₁, ti₀}
      simp only [ne_eq, hB, not_false_eq_true, ↓reduceIte] at hmem hnodup ⊢
      have hctB : crossTileTouched a' ti tj = [(ti₀, tj₀), (tj₁, ti₀), (ti₁, tj₀), (ti₁, tj₁)] := by
        unfold crossTileTouched; dsimp only
        change (if ti₀ > tj₁ then _ else if ti ≠ tj then _ else _) = _
        simp only [hA, ne_eq, hB, not_false_eq_true, ↓reduceIte]; rfl
      have hlt := hinv.2.2.2.2.2.2.2.2 hA
      have hT00 : readTile n m h ti₀ tj₀ hinv.1 (hdim ▸ hinv.2.2.2.1) =
          readTile n m (encodeTiled n m H) ti₀ tj₀ hinv.1 hti₀_lt :=
        hagree ti₀ tj₀ hinv.1 hti₀_lt (by rw [hctB]; simp)
      have hT01adj : readTile n m h tj₁ ti₀ (le_of_lt hlt) (hdim ▸ hinv.2.2.2.2.2.2.1) =
          readTile n m (encodeTiled n m H) tj₁ ti₀ (le_of_lt hlt) htj₁_lt :=
        hagree tj₁ ti₀ (le_of_lt hlt) htj₁_lt (by rw [hctB]; simp)
      have hT10 : readTile n m h ti₁ tj₀ (le_of_lt hinv.2.1) (hdim ▸ hinv.2.2.2.2.1) =
          readTile n m (encodeTiled n m H) ti₁ tj₀ (le_of_lt hinv.2.1) hti₁_lt :=
        hagree ti₁ tj₀ (le_of_lt hinv.2.1) hti₁_lt (by rw [hctB]; simp)
      have hT11 : readTile n m h ti₁ tj₁ hinv.2.2.1 (hdim ▸ hinv.2.2.2.2.1) =
          readTile n m (encodeTiled n m H) ti₁ tj₁ hinv.2.2.1 hti₁_lt :=
        hagree ti₁ tj₁ hinv.2.2.1 hti₁_lt (by rw [hctB]; simp)
      have hadj_H : ∀ r c : Fin (2 ^ m),
          star (extractTileMatrix n m H ⟨tj₁, htj₁_lt⟩ ⟨ti₀, hti₀_lt⟩ c r) =
            extractTileMatrix n m H ⟨ti₀, hti₀_lt⟩ ⟨tj₁, htj₁_lt⟩ r c := by
        intro r c
        have := congrFun (congrFun (extractTileMatrix_conjTranspose hH ⟨tj₁, htj₁_lt⟩
          ⟨ti₀, hti₀_lt⟩) r) c
        simpa only [Matrix.conjTranspose_apply] using this
      have hadj_ΦH : ∀ r c : Fin (2 ^ m),
          star (extractTileMatrix n m ΦH ⟨ti₀, hti₀_lt⟩ ⟨tj₁, htj₁_lt⟩ c r) =
            extractTileMatrix n m ΦH ⟨tj₁, htj₁_lt⟩ ⟨ti₀, hti₀_lt⟩ r c := by
        intro r c
        have := congrFun (congrFun (extractTileMatrix_conjTranspose hΦH_herm ⟨ti₀, hti₀_lt⟩
          ⟨tj₁, htj₁_lt⟩) r) c
        simpa only [Matrix.conjTranspose_apply] using this
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [readTile_writeTile_of_ne _ hinv.2.2.1 hqp hp (Ne.symm hnodup.1.2.2),
          readTile_writeTile_of_ne _ (le_of_lt hinv.2.1) hqp hp (Ne.symm hnodup.1.2.1),
          readTile_writeTile_of_ne _ (le_of_lt hlt) hqp hp (Ne.symm hnodup.1.1),
          readTile_writeTile_self]
        ext k; obtain ⟨r, c, rfl⟩ := hsplit_k k
        simp only [crossTileAdj, hT00, hT01adj, hT10, hT11, htrans, hread, hadj_H]
        exact congrFun (hB_apply r c) 0
      · rw [readTile_writeTile_of_ne _ hinv.2.2.1 hqp hp (Ne.symm hnodup.2.1.2),
          readTile_writeTile_of_ne _ (le_of_lt hinv.2.1) hqp hp (Ne.symm hnodup.2.1.1),
          readTile_writeTile_self]
        ext k; obtain ⟨r, c, rfl⟩ := hsplit_k k
        simp only [crossTileAdj, hT00, hT01adj, hT10, hT11, htrans, hread, hadj_H]
        rw [congrFun (hB_apply c r) 1]
        exact hadj_ΦH r c
      · rw [readTile_writeTile_of_ne _ hinv.2.2.1 hqp hp (Ne.symm hnodup.2.2.1),
          readTile_writeTile_self]
        ext k; obtain ⟨r, c, rfl⟩ := hsplit_k k
        simp only [crossTileAdj, hT00, hT01adj, hT10, hT11, htrans, hread, hadj_H]
        exact congrFun (hB_apply r c) 2
      · rw [readTile_writeTile_self]
        ext k; obtain ⟨r, c, rfl⟩ := hsplit_k k
        simp only [crossTileAdj, hT00, hT01adj, hT10, hT11, htrans, hread, hadj_H]
        exact congrFun (hB_apply r c) 3
    · -- Subcase C: ti = tj, so ti₀ = tj₀, ti₁ = tj₁, and T01 = T10†
      simp only [hB, ↓reduceIte] at hmem hnodup ⊢
      have hctC : crossTileTouched a' ti tj = [(ti₀, tj₀), (ti₁, tj₀), (ti₁, tj₁)] := by
        unfold crossTileTouched; dsimp only
        change (if ti₀ > tj₁ then _ else if ti ≠ tj then _ else _) = _
        simp only [hA, hB, ↓reduceIte]; rfl
      have heq_ij : ti = tj := not_ne_iff.mp hB
      have hti0_eq : ti₀ = tj₀ := by simp [ti₀, tj₀, heq_ij]
      have hti1_eq : ti₁ = tj₁ := by
        change ti₀ + 2 ^ a' = tj₀ + 2 ^ a'
        rw [hti0_eq]
      have hT00 : readTile n m h ti₀ tj₀ hinv.1 (hdim ▸ hinv.2.2.2.1) =
          readTile n m (encodeTiled n m H) ti₀ tj₀ hinv.1 hti₀_lt :=
        hagree ti₀ tj₀ hinv.1 hti₀_lt (by rw [hctC]; simp)
      have hT10 : readTile n m h ti₁ tj₀ (le_of_lt hinv.2.1) (hdim ▸ hinv.2.2.2.2.1) =
          readTile n m (encodeTiled n m H) ti₁ tj₀ (le_of_lt hinv.2.1) hti₁_lt :=
        hagree ti₁ tj₀ (le_of_lt hinv.2.1) hti₁_lt (by rw [hctC]; simp)
      have hT11 : readTile n m h ti₁ tj₁ hinv.2.2.1 (hdim ▸ hinv.2.2.2.2.1) =
          readTile n m (encodeTiled n m H) ti₁ tj₁ hinv.2.2.1 hti₁_lt :=
        hagree ti₁ tj₁ hinv.2.2.1 hti₁_lt (by rw [hctC]; simp)
      have hadj_H10 : ∀ r c : Fin (2 ^ m),
          star (extractTileMatrix n m H ⟨ti₁, hti₁_lt⟩ ⟨tj₀, htj₀_lt⟩ c r) =
            extractTileMatrix n m H ⟨ti₀, hti₀_lt⟩ ⟨tj₁, htj₁_lt⟩ r c := by
        intro r c
        have h1 := congrFun (congrFun (extractTileMatrix_conjTranspose hH ⟨ti₁, hti₁_lt⟩
          ⟨tj₀, htj₀_lt⟩) r) c
        simp only [Matrix.conjTranspose_apply] at h1
        have hfin0 : (⟨tj₀, htj₀_lt⟩ : Fin (tileGridDim n m)) = ⟨ti₀, hti₀_lt⟩ :=
          Fin.ext hti0_eq.symm
        have hfin1 : (⟨ti₁, hti₁_lt⟩ : Fin (tileGridDim n m)) = ⟨tj₁, htj₁_lt⟩ :=
          Fin.ext hti1_eq
        conv_rhs at h1 => rw [hfin0, hfin1]
        exact h1
      have hadj_Φ00 : ∀ r c : Fin (2 ^ m),
          star (extractTileMatrix n m ΦH ⟨ti₀, hti₀_lt⟩ ⟨tj₀, htj₀_lt⟩ c r) =
            extractTileMatrix n m ΦH ⟨ti₀, hti₀_lt⟩ ⟨tj₀, htj₀_lt⟩ r c := by
        intro r c
        have h1 := congrFun (congrFun (extractTileMatrix_conjTranspose hΦH_herm ⟨ti₀, hti₀_lt⟩
          ⟨tj₀, htj₀_lt⟩) r) c
        have hfin0 : (⟨tj₀, htj₀_lt⟩ : Fin (tileGridDim n m)) = ⟨ti₀, hti₀_lt⟩ :=
          Fin.ext hti0_eq.symm
        simpa only [Matrix.conjTranspose_apply, hfin0] using h1
      have hadj_Φ10 : ∀ r c : Fin (2 ^ m),
          star (extractTileMatrix n m ΦH ⟨ti₀, hti₀_lt⟩ ⟨tj₁, htj₁_lt⟩ c r) =
            extractTileMatrix n m ΦH ⟨ti₁, hti₁_lt⟩ ⟨tj₀, htj₀_lt⟩ r c := by
        intro r c
        have h1 := congrFun (congrFun (extractTileMatrix_conjTranspose hΦH_herm ⟨ti₀, hti₀_lt⟩
          ⟨tj₁, htj₁_lt⟩) r) c
        have hfin0 : (⟨ti₀, hti₀_lt⟩ : Fin (tileGridDim n m)) = ⟨tj₀, htj₀_lt⟩ := Fin.ext hti0_eq
        have hfin1 : (⟨tj₁, htj₁_lt⟩ : Fin (tileGridDim n m)) = ⟨ti₁, hti₁_lt⟩ :=
          Fin.ext hti1_eq.symm
        simpa only [Matrix.conjTranspose_apply, hfin0, hfin1] using h1
      have hadj_Φ11 : ∀ r c : Fin (2 ^ m),
          star (extractTileMatrix n m ΦH ⟨ti₁, hti₁_lt⟩ ⟨tj₁, htj₁_lt⟩ c r) =
            extractTileMatrix n m ΦH ⟨ti₁, hti₁_lt⟩ ⟨tj₁, htj₁_lt⟩ r c := by
        intro r c
        have h1 := congrFun (congrFun (extractTileMatrix_conjTranspose hΦH_herm ⟨ti₁, hti₁_lt⟩
          ⟨tj₁, htj₁_lt⟩) r) c
        have hfin1 : (⟨tj₁, htj₁_lt⟩ : Fin (tileGridDim n m)) = ⟨ti₁, hti₁_lt⟩ :=
          Fin.ext hti1_eq.symm
        simpa only [Matrix.conjTranspose_apply, hfin1] using h1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [readTile_writeTile_of_ne _ hinv.2.2.1 hqp hp (Ne.symm hnodup.1.2),
          readTile_writeTile_of_ne _ (le_of_lt hinv.2.1) hqp hp (Ne.symm hnodup.1.1),
          readTile_writeTile_self]
        ext k; obtain ⟨r, c, rfl⟩ := hsplit_k k
        simp only [crossTileDiag, hT00, hT10, hT11, htrans, hread, hadj_H10]
        split_ifs
        · exact congrFun (hB_apply r c) 0
        · rw [congrFun (hB_apply c r) 0]; exact hadj_Φ00 r c
      · rw [readTile_writeTile_of_ne _ hinv.2.2.1 hqp hp (Ne.symm hnodup.2.1),
          readTile_writeTile_self]
        ext k; obtain ⟨r, c, rfl⟩ := hsplit_k k
        simp only [crossTileDiag, hT00, hT10, hT11, htrans, hread, hadj_H10]
        split_ifs
        · exact congrFun (hB_apply r c) 2
        · rw [congrFun (hB_apply c r) 1]; exact hadj_Φ10 r c
      · rw [readTile_writeTile_self]
        ext k; obtain ⟨r, c, rfl⟩ := hsplit_k k
        simp only [crossTileDiag, hT00, hT10, hT11, htrans, hread, hadj_H10]
        split_ifs
        · exact congrFun (hB_apply r c) 3
        · rw [congrFun (hB_apply c r) 3]; exact hadj_Φ11 r c

/-- Exact simulation theorem for Algorithm 3 (`alg:SingleQubitMultiTile`, `main.tex:476-532`):
for any Hermitian `n`-qubit matrix `H`, tile size `M = 2 ^ m`, target qubit `a ∈ [m, n - 1]`,
and 1-qubit Kraus operators `L`, running Algorithm 3 on `encodeTiled n m H` with
`transferMatrixRow L` produces the exact tiled encoding of
`Φ(H) = ∑_α (I ⊗ L_α) H (I ⊗ L_α)†`. -/
theorem crossTileUpdate_encodeTiled {n m a : ℕ} (ha_m : m ≤ a) (ha_n : a < n)
    {α : Type*} [Fintype α] (L : α → Matrix (Fin 2) (Fin 2) ℂ)
    {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hH : H.IsHermitian) :
    crossTileUpdate n m a ha_m ha_n (transferMatrixRow L) (encodeTiled n m H) =
      encodeTiled n m
        (krausMap (fun i ↦ embedLocalOp n [a] (validActiveQubits_singleton ha_n) (L i)) H) := by
  let ΦH := krausMap (fun i ↦ embedLocalOp n [a] (validActiveQubits_singleton ha_n) (L i)) H
  let nb := 2 ^ (n - m - 1)
  let Pair := { x : Fin nb × Fin nb // x.2 ≤ x.1 }
  let step : TiledArray n m → Pair → TiledArray n m := fun acc t ↦
    crossTileStep n m a ha_m ha_n (transferMatrixRow L) acc t.1.1.val t.1.2.val t.2 t.1.1.isLt
  have hdim : tileGridDim n m = 2 ^ (n - m) := tileGridDim_of_le (le_trans ha_m (le_of_lt ha_n))
  have hdisj : ∀ (t₁ t₂ : Pair), t₁ ≠ t₂ →
      ∀ (p q : ℕ), q ≤ p → p < tileGridDim n m →
        (p, q) ∈ crossTileTouched (a - m) t₁.1.1.val t₁.1.2.val →
        (p, q) ∉ crossTileTouched (a - m) t₂.1.1.val t₂.1.2.val := by
    intro t₁ t₂ hne p q hqp hp hm1 hm2
    have huniq := (crossTile_tile_partition ha_m ha_n hqp (hdim ▸ hp)).unique hm1 hm2
    exact hne huniq
  have hfold : ∀ (ls : List Pair) (h : TiledArray n m),
      ls.Nodup →
      (∀ t ∈ ls, ∀ (p q : ℕ) (hqp : q ≤ p) (hp : p < tileGridDim n m),
        (p, q) ∈ crossTileTouched (a - m) t.1.1.val t.1.2.val →
        readTile n m h p q hqp hp = readTile n m (encodeTiled n m H) p q hqp hp) →
      (∀ (p q : ℕ) (hqp : q ≤ p) (hp : p < tileGridDim n m),
        (∃ t ∈ ls, (p, q) ∈ crossTileTouched (a - m) t.1.1.val t.1.2.val) →
        readTile n m (ls.foldl step h) p q hqp hp =
          readTile n m (encodeTiled n m ΦH) p q hqp hp) ∧
      (∀ (p q : ℕ) (hqp : q ≤ p) (hp : p < tileGridDim n m),
        (∀ t ∈ ls, (p, q) ∉ crossTileTouched (a - m) t.1.1.val t.1.2.val) →
        readTile n m (ls.foldl step h) p q hqp hp = readTile n m h p q hqp hp) := by
    intro ls
    induction ls with
    | nil =>
      intro h _ _
      exact ⟨fun _ _ _ _ ⟨_, hm, _⟩ ↦ absurd hm List.not_mem_nil, fun _ _ _ _ _ ↦ rfl⟩
    | cons t rest ih =>
      intro h hnd hpre
      have ht_not : t ∉ rest := (List.nodup_cons.mp hnd).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hpre_rest : ∀ t' ∈ rest, ∀ (p q : ℕ) (hqp : q ≤ p) (hp : p < tileGridDim n m),
          (p, q) ∈ crossTileTouched (a - m) t'.1.1.val t'.1.2.val →
          readTile n m (step h t) p q hqp hp = readTile n m (encodeTiled n m H) p q hqp hp := by
        intro t' ht' p q hqp hp hm
        have hnot_t : (p, q) ∉ crossTileTouched (a - m) t.1.1.val t.1.2.val :=
          hdisj t' t (fun heq ↦ ht_not (heq ▸ ht')) p q hqp hp hm
        rw [readTile_crossTileStep_of_not_mem ha_m ha_n t.2 t.1.1.isLt hqp hp hnot_t]
        exact hpre t' (List.mem_cons_of_mem t ht') p q hqp hp hm
      have ⟨hih_in, hih_out⟩ := ih (step h t) hrest_nd hpre_rest
      refine ⟨?_, ?_⟩
      · intro p q hqp hp ⟨t', ht', hm⟩
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp ht' with rfl | hmem
        · rw [hih_out p q hqp hp (fun t'' ht'' ↦ hdisj t' t'' (fun heq ↦ ht_not (heq ▸ ht''))
            p q hqp hp hm)]
          exact readTile_crossTileStep_of_mem ha_m ha_n t'.2 t'.1.1.isLt L hH h
            (hpre t' List.mem_cons_self) p q hqp hp hm
        · exact hih_in p q hqp hp ⟨t', hmem, hm⟩
      · intro p q hqp hp hnot
        simp only [List.foldl_cons]
        rw [hih_out p q hqp hp (fun t' ht' ↦ hnot t' (List.mem_cons_of_mem t ht')),
          readTile_crossTileStep_of_not_mem ha_m ha_n t.2 t.1.1.isLt hqp hp
            (hnot t List.mem_cons_self)]
  have ⟨hres, _⟩ := hfold (crossTileLoopPairs nb) (encodeTiled n m H)
    (crossTileLoopPairs_nodup nb) (fun _ _ _ _ _ _ _ ↦ rfl)
  apply tiledArray_ext_tiles
  intro p q hqp hp
  obtain ⟨t, ht, _⟩ := crossTile_tile_partition ha_m ha_n hqp (hdim ▸ hp)
  exact hres p q hqp hp ⟨t, mem_crossTileLoopPairs t, ht⟩

/-- Decoded-matrix corollary for Algorithm 3 (`alg:SingleQubitMultiTile`): on any Hermitian
matrix `H`, applying Algorithm 3 and decoding recovers `Φ(H)` exactly. -/
theorem decodeTiled_crossTileUpdate {n m a : ℕ} (ha_m : m ≤ a) (ha_n : a < n)
    {α : Type*} [Fintype α] (L : α → Matrix (Fin 2) (Fin 2) ℂ)
    {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hH : H.IsHermitian) :
    decodeTiled n m (crossTileUpdate n m a ha_m ha_n (transferMatrixRow L) (encodeTiled n m H)) =
      krausMap (fun i ↦ embedLocalOp n [a] (validActiveQubits_singleton ha_n) (L i)) H := by
  rw [crossTileUpdate_encodeTiled ha_m ha_n L hH,
    decodeTiled_encodeTiled (krausMap_isHermitian _ hH)]

/-! ### Unified single-qubit tiled update and concrete intended-domain witness -/

/-- Unified single-qubit tiled update dispatching to Algorithm 2 (`a < m`) or Algorithm 3
(`m ≤ a < n`) (`main.tex:452-475`). -/
def singleQubitTiledUpdate (n m a : ℕ) (ha : a < n) (S : Matrix (Fin 4) (Fin 4) ℂ)
    (h : TiledArray n m) : TiledArray n m :=
  if hlt : a < m then
    intraTileUpdate n m a hlt ha S h
  else
    crossTileUpdate n m a (Nat.le_of_not_lt hlt) ha S h

/-- Unified exact simulation theorem (Algorithms 2 & 3 combined): for ALL `n, m : ℕ`, ALL
target qubits `a < n`, ALL Hermitian `n`-qubit matrices `H`, and ALL single-qubit Kraus
channels `L`, `singleQubitTiledUpdate` preserves the tiled encoding of `Φ(H)`. -/
theorem singleQubitTiledUpdate_encodeTiled {n m a : ℕ} (ha : a < n)
    {α : Type*} [Fintype α] (L : α → Matrix (Fin 2) (Fin 2) ℂ)
    {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hH : H.IsHermitian) :
    singleQubitTiledUpdate n m a ha (transferMatrixRow L) (encodeTiled n m H) =
      encodeTiled n m
        (krausMap (fun i ↦ embedLocalOp n [a] (validActiveQubits_singleton ha) (L i)) H) := by
  unfold singleQubitTiledUpdate
  split_ifs with hlt
  · exact intraTileUpdate_encodeTiled hlt ha L H
  · exact crossTileUpdate_encodeTiled (Nat.le_of_not_lt hlt) ha L hH

/-- Unified decoded-matrix corollary: decoding after `singleQubitTiledUpdate` recovers `Φ(H)`. -/
theorem decodeTiled_singleQubitTiledUpdate {n m a : ℕ} (ha : a < n)
    {α : Type*} [Fintype α] (L : α → Matrix (Fin 2) (Fin 2) ℂ)
    {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hH : H.IsHermitian) :
    decodeTiled n m (singleQubitTiledUpdate n m a ha (transferMatrixRow L) (encodeTiled n m H)) =
      krausMap (fun i ↦ embedLocalOp n [a] (validActiveQubits_singleton ha) (L i)) H := by
  rw [singleQubitTiledUpdate_encodeTiled ha L hH,
    decodeTiled_encodeTiled (krausMap_isHermitian _ hH)]

/-- Intended-domain joint non-vacuity witness on a 4-qubit system (`n = 4`, `m = 1`, `N = 16`,
`M = 2`, `N_t = 8` tiles):
1. A non-diagonal Hermitian 4-qubit density matrix `ρ = |+000⟩⟨+000|` satisfies
   `Cslib.Quantum.IsDensityMatrix ρ` and `ρ.IsHermitian`.
2. Target qubit `a = 0 < m = 1` exercises Algorithm 2 (intra-tile update) under the
   depolarising channel at `p = 1 / 10` (`main.tex:594`).
3. Target qubit `a = 2 ≥ m = 1` (`a' = 1`) exercises Algorithm 3 across ALL THREE cross-tile
   subcases in a single call: Subcase A at `(ti, tj) = (2, 1)`, Subcase B at `(1, 0)`, and
   Subcase C at `(0, 0)`. -/
theorem fourQubit_tiled_nonvacuity_witness :
    let n := 4
    let m := 1
    let ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
      Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then (1 / 2 : ℂ) else 0
    Cslib.Quantum.IsDensityMatrix ρ ∧
      (∀ (ha0 : 0 < n),
        decodeTiled n m (singleQubitTiledUpdate n m 0 ha0
          (transferMatrixRow (depolarisingKraus (1 / 10))) (encodeTiled n m ρ)) =
          krausMap (fun α ↦ embedLocalOp n [0] (validActiveQubits_singleton ha0)
            (depolarisingKraus (1 / 10) α)) ρ) ∧
      (∀ (ha2 : 2 < n),
        decodeTiled n m (singleQubitTiledUpdate n m 2 ha2
          (transferMatrixRow (depolarisingKraus (1 / 10))) (encodeTiled n m ρ)) =
          krausMap (fun α ↦ embedLocalOp n [2] (validActiveQubits_singleton ha2)
            (depolarisingKraus (1 / 10) α)) ρ) ∧
      (insertBits 2 0 [1] > insertBits 1 1 [1]) ∧
      (¬ (insertBits 1 0 [1] > insertBits 0 1 [1]) ∧ (1 : ℕ) ≠ 0) ∧
      (¬ (insertBits 0 0 [1] > insertBits 0 1 [1]) ∧ (0 : ℕ) = 0) := by
  intro n m ρ
  let ψ : EuclideanSpace ℂ (Fin (2 ^ n)) :=
    WithLp.toLp 2 (fun i ↦ if i = 0 ∨ i = 1 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)
  have hρ_eq : ρ = Cslib.Quantum.pureState ψ := by
    ext i j
    rw [Cslib.Quantum.pureState_apply]
    simp only [ρ, Matrix.of_apply, ψ]
    by_cases hi : i = 0 ∨ i = 1
    · by_cases hj : j = 0 ∨ j = 1
      · simp only [hi, hj, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      · simp only [hi, hj, and_false, ↓reduceIte, star_zero, mul_zero]
    · simp only [hi, false_and, ↓reduceIte, zero_mul]
  have hρ_psd := hρ_eq ▸ Cslib.Quantum.posSemidef_pureState ψ
  have hρ_herm : ρ.IsHermitian := hρ_psd.1
  have hρ_tr : ρ.trace = 1 := by
    rw [Matrix.trace]
    have hdiag : ∀ i : Fin 16, ρ i i = if i = 0 ∨ i = 1 then (1 / 2 : ℂ) else 0 := by
      intro i
      change (if (i = 0 ∨ i = 1) ∧ (i = 0 ∨ i = 1) then (1 / 2 : ℂ) else 0) = _
      simp only [and_self]
    change ∑ i : Fin 16, ρ i i = 1
    simp_rw [hdiag]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hset : Finset.univ.filter (fun i : Fin 16 ↦ i = 0 ∨ i = 1) = {0, 1} := by
      ext i; simp
    rw [hset, Finset.sum_pair (by decide)]
    norm_num
  have hρ_dm : Cslib.Quantum.IsDensityMatrix ρ := ⟨hρ_psd, hρ_tr⟩
  refine ⟨hρ_dm,
    fun ha0 ↦ decodeTiled_singleQubitTiledUpdate ha0 (depolarisingKraus (1 / 10)) hρ_herm,
    fun ha2 ↦ decodeTiled_singleQubitTiledUpdate ha2 (depolarisingKraus (1 / 10)) hρ_herm,
    ?_, ?_, ?_⟩
  · rw [insertBits_single_zero_gt_one_iff]; norm_num
  · refine ⟨?_, by omega⟩
    rw [insertBits_single_zero_gt_one_iff]; norm_num
  · refine ⟨?_, rfl⟩
    rw [insertBits_single_zero_gt_one_iff]; norm_num

end Papers.arxiv_2604_15765

end
