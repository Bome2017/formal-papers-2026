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

public import Papers.arxiv_2604_15765.BitInsert
public import Papers.arxiv_2604_15765.KrausOps
public import Papers.arxiv_2604_15765.TiledLayout
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Intra-Tile Single-Qubit Update Algorithm

This module formalizes Algorithm 2 (`alg:SingleQubitSingleTile`, `main.tex:394-450`) from
Section 3.3 of Timo Ziegler, *"Orkan: Cache-friendly simulation of quantum operations on hermitian
operators"* (`arXiv:2604.15765`):

- **Intra-tile bit-splitting identity** (`insertBits_intraTile_split`): for `a < m`, bit insertion
  at position `a` commutes with tile decomposition `t * 2 ^ (m - 1) + i ↦ t * 2 ^ m + ...`.
- **Algorithm 2** (`intraTileBlockStep`, `intraTileOnTile`, `intraTileUpdate`): in-place
  single-tile gather–transform–scatter update for `a < min m n`.
- **Block disjointness** (`intraTile_block_disjoint`): distinct base-index pairs `(i, j)` update
  pairwise disjoint 4-element subsets of each `M × M` tile.
- **Exact simulation** (`intraTileUpdate_encodeTiled`, `decodeTiled_intraTileUpdate`): running
  Algorithm 2 with `transferMatrixRow L` on `encodeTiled n m H` produces `encodeTiled n m (Φ H)`
  exactly.
-/

public section

namespace Papers.arxiv_2604_15765

open scoped Matrix

/-! ### Intra-tile bit-arithmetic splitting lemma -/

/-- Intra-tile bit-splitting identity (`a < m`): inserting bit `b` at position `a` into
`t * 2 ^ (m - 1) + i` (with `i < 2 ^ (m - 1)`) leaves the tile coordinate `t` unchanged and
inserts `b` inside the intra-tile offset `i`. -/
theorem insertBits_intraTile_split {m a t i b : ℕ} (ha : a < m) (hi : i < 2 ^ (m - 1)) :
    insertBits (t * 2 ^ (m - 1) + i) b [a] = t * 2 ^ m + insertBits i b [a] := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hlt : insertBits i b [a] < 2 ^ m :=
    insertBits_lt (validActiveQubits_singleton ha) hi
  rw [mul_comm t (2 ^ m), Nat.testBit_two_pow_mul_add _ hlt]
  by_cases hkm : k < m
  · simp only [hkm, ↓reduceIte]
    by_cases hka : k = a
    · subst k
      have h1 := testBit_insertBits_of_mem (s := t * 2 ^ (m - 1) + i) (a := b)
        (List.pairwise_singleton _ a) 0 (by simp)
      have h2 := testBit_insertBits_of_mem (s := i) (a := b)
        (List.pairwise_singleton _ a) 0 (by simp)
      simpa using h1.trans h2.symm
    · have hnot : k ∉ [a] := by simp [hka]
      rw [testBit_insertBits_of_not_mem (List.pairwise_singleton _ _) hnot,
        testBit_insertBits_of_not_mem (List.pairwise_singleton _ _) hnot]
      rw [mul_comm t (2 ^ (m - 1)), Nat.testBit_two_pow_mul_add _ hi]
      have hcnt : k - countLt [a] k < m - 1 := by
        rw [countLt_singleton]
        by_cases hlt' : a < k
        · simp [hlt']; omega
        · simp [hlt']; omega
      simp [hcnt]
  · simp only [hkm, ↓reduceIte]
    have hnot : k ∉ [a] := by simp; omega
    rw [testBit_insertBits_of_not_mem (List.pairwise_singleton _ _) hnot]
    have hcnt : countLt [a] k = 1 := by
      rw [countLt_singleton]
      have hlt' : a < k := by omega
      simp [hlt']
    rw [hcnt, mul_comm t (2 ^ (m - 1)), Nat.testBit_two_pow_mul_add _ hi]
    have hnot' : ¬ (k - 1 < m - 1) := by omega
    simp only [hnot', ↓reduceIte]
    congr 1
    omega

/-! ### Algorithm 2: Intra-tile single-qubit update (`alg:SingleQubitSingleTile`) -/

/-- Number of row/column base-index pairs per tile in Algorithm 2 (`main.tex:408`):
`n_base = min(M, N) / 2`. -/
def intraTileBaseCount (n m : ℕ) : ℕ :=
  min (2 ^ m) (2 ^ n) / 2

lemma intraTileBaseCount_eq (n m : ℕ) (ha_m : 0 < m) (ha_n : 0 < n) :
    intraTileBaseCount n m = 2 ^ (min m n - 1) := by
  unfold intraTileBaseCount
  have hmin : min (2 ^ m) (2 ^ n) = 2 ^ min m n := by
    by_cases h : m ≤ n
    · rw [min_eq_left h, min_eq_left (Nat.pow_le_pow_right (by norm_num : 0 < 2) h)]
    · have h' : n ≤ m := le_of_not_ge h
      rw [min_eq_right h', min_eq_right (Nat.pow_le_pow_right (by norm_num : 0 < 2) h')]
  rw [hmin]
  have hpos : 1 ≤ min m n := by omega
  conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
  exact Nat.mul_div_cancel _ (by norm_num)

private lemma insertBits_single_lt_min {n m a x b : ℕ} (ha_m : a < m) (ha_n : a < n)
    (hx : x < intraTileBaseCount n m) :
    insertBits x b [a] < 2 ^ min m n := by
  have hnb : intraTileBaseCount n m = 2 ^ (min m n - 1) :=
    intraTileBaseCount_eq n m (lt_of_le_of_lt (Nat.zero_le a) ha_m)
      (lt_of_le_of_lt (Nat.zero_le a) ha_n)
  have hmin_a : a < min m n := lt_min ha_m ha_n
  exact insertBits_lt (validActiveQubits_singleton hmin_a) (hnb ▸ hx)

private lemma insertBits_single_lt_pow {n m a x b : ℕ} (ha_m : a < m) (ha_n : a < n)
    (hx : x < intraTileBaseCount n m) :
    insertBits x b [a] < 2 ^ m :=
  lt_of_lt_of_le (insertBits_single_lt_min ha_m ha_n hx)
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (min_le_left m n))

private lemma insertBits_single_bit_lt_of_one {x a B : ℕ} (b : Fin 2)
    (h : insertBits x 1 [a] < B) : insertBits x b.val [a] < B := by
  fin_cases b
  · exact lt_of_le_of_lt (by rw [insertBits_single_one]; exact Nat.le_add_right _ _) h
  · exact h

/-- Single 2×2 block gather–transform–scatter step inside a tile `T` from Algorithm 2
(`main.tex:418-442`) at row/column base pair `(i, j)`. -/
def intraTileBlockStep (m a : ℕ) (S : Matrix (Fin 4) (Fin 4) ℂ) (T : Tile m)
    (i j : ℕ) (hi : insertBits i 1 [a] < 2 ^ m) (hj : insertBits j 1 [a] < 2 ^ m) : Tile m :=
  let i₀ := insertBits i 0 [a]
  let i₁ := i₀ + 2 ^ a
  let j₀ := insertBits j 0 [a]
  let j₁ := j₀ + 2 ^ a
  have hi₁ : i₁ < 2 ^ m := by simpa [i₀, i₁, insertBits_single_one] using hi
  have hj₁ : j₁ < 2 ^ m := by simpa [j₀, j₁, insertBits_single_one] using hj
  have hi₀ : i₀ < 2 ^ m := lt_of_le_of_lt (Nat.le_add_right _ _) hi₁
  have hj₀ : j₀ < 2 ^ m := lt_of_le_of_lt (Nat.le_add_right _ _) hj₁
  let ℓ₀₀ : Fin ((2 ^ m) ^ 2) := ⟨tileElemIdx m i₀ j₀, tileElemIdx_lt hi₀ hj₀⟩
  let ℓ₀₁ : Fin ((2 ^ m) ^ 2) := ⟨tileElemIdx m i₀ j₁, tileElemIdx_lt hi₀ hj₁⟩
  let ℓ₁₀ : Fin ((2 ^ m) ^ 2) := ⟨tileElemIdx m i₁ j₀, tileElemIdx_lt hi₁ hj₀⟩
  let ℓ₁₁ : Fin ((2 ^ m) ^ 2) := ⟨tileElemIdx m i₁ j₁, tileElemIdx_lt hi₁ hj₁⟩
  let v : Fin 4 → ℂ := ![T ℓ₀₀, T ℓ₀₁, T ℓ₁₀, T ℓ₁₁]
  let w : Fin 4 → ℂ := S *ᵥ v
  fun elem ↦
    if elem = ℓ₀₀ then w 0
    else if elem = ℓ₀₁ then w 1
    else if elem = ℓ₁₀ then w 2
    else if elem = ℓ₁₁ then w 3
    else T elem

private def intraTileStep (n m a : ℕ) (ha_m : a < m) (ha_n : a < n)
    (S : Matrix (Fin 4) (Fin 4) ℂ) (acc : Tile m)
    (ij : Fin (intraTileBaseCount n m) × Fin (intraTileBaseCount n m)) : Tile m :=
  intraTileBlockStep m a S acc ij.1.val ij.2.val
    (insertBits_single_lt_pow ha_m ha_n ij.1.isLt)
    (insertBits_single_lt_pow ha_m ha_n ij.2.isLt)

/-- Algorithm 2 inner loop on a single tile `T` (`main.tex:417-444`): sequentially applies
`intraTileBlockStep` over all base-index pairs `(i, j) ∈ [0, n_base - 1]²`. -/
def intraTileOnTile (n m a : ℕ) (ha_m : a < m) (ha_n : a < n)
    (S : Matrix (Fin 4) (Fin 4) ℂ) (T : Tile m) : Tile m :=
  let nb := intraTileBaseCount n m
  let pairs : List (Fin nb × Fin nb) :=
    (List.finRange nb).flatMap fun i ↦ (List.finRange nb).map fun j ↦ (i, j)
  pairs.foldl (intraTileStep n m a ha_m ha_n S) T

/-- Algorithm 2 (`alg:SingleQubitSingleTile`, `main.tex:394-450`): updates every stored
lower-triangular tile in-place for a single-qubit operation on `a < m` (`a < n`). -/
def intraTileUpdate (n m a : ℕ) (ha_m : a < m) (ha_n : a < n)
    (S : Matrix (Fin 4) (Fin 4) ℂ) (h : TiledArray n m) : TiledArray n m :=
  fun idx ↦
    have hM2 : 0 < (2 ^ m) ^ 2 := by positivity
    let t := idx.val / (2 ^ m) ^ 2
    let elem : Fin ((2 ^ m) ^ 2) := ⟨idx.val % (2 ^ m) ^ 2, Nat.mod_lt _ hM2⟩
    let T : Tile m := fun e ↦
      have hlt : t * (2 ^ m) ^ 2 + e.val < tiledStorageCount n m := by
        have hlt_idx : idx.val < numTiles n m * (2 ^ m) ^ 2 :=
          tiledStorageCount_eq n m ▸ idx.isLt
        have ht : t < numTiles n m := (Nat.div_lt_iff_lt_mul hM2).mpr hlt_idx
        rw [tiledStorageCount_eq]
        have hmul : (t + 1) * (2 ^ m) ^ 2 ≤ numTiles n m * (2 ^ m) ^ 2 :=
          Nat.mul_le_mul_right ((2 ^ m) ^ 2) ht
        nlinarith [e.isLt]
      h ⟨t * (2 ^ m) ^ 2 + e.val, hlt⟩
    intraTileOnTile n m a ha_m ha_n S T elem

/-- `readTile` of `intraTileUpdate` equals `intraTileOnTile` applied to `readTile`. -/
theorem readTile_intraTileUpdate {n m a ti tj : ℕ} (ha_m : a < m) (ha_n : a < n)
    (htj : tj ≤ ti) (hti : ti < tileGridDim n m)
    (S : Matrix (Fin 4) (Fin 4) ℂ) (h : TiledArray n m) :
    readTile n m (intraTileUpdate n m a ha_m ha_n S h) ti tj htj hti =
      intraTileOnTile n m a ha_m ha_n S (readTile n m h ti tj htj hti) := by
  ext elem
  rw [readTile_apply]
  unfold intraTileUpdate
  have hM2 : 0 < (2 ^ m) ^ 2 := by positivity
  have hdiv : (lowerTriTileIdx ti tj * (2 ^ m) ^ 2 + elem.val) / (2 ^ m) ^ 2 =
      lowerTriTileIdx ti tj := by
    rw [mul_comm, Nat.mul_add_div hM2, Nat.div_eq_of_lt elem.isLt, add_zero]
  have hmod : (lowerTriTileIdx ti tj * (2 ^ m) ^ 2 + elem.val) % (2 ^ m) ^ 2 = elem.val := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt elem.isLt]
  have helem : (⟨(lowerTriTileIdx ti tj * (2 ^ m) ^ 2 + elem.val) % (2 ^ m) ^ 2,
      Nat.mod_lt _ hM2⟩ : Fin ((2 ^ m) ^ 2)) = elem := Fin.ext hmod
  dsimp only
  rw [helem]
  congr 1
  ext e
  rw [readTile_apply]
  exact congrArg h (Fin.ext (by simp [hdiv]))

private lemma tileElemIdx_inj {m r₁ c₁ r₂ c₂ : ℕ} (hc₁ : c₁ < 2 ^ m) (hc₂ : c₂ < 2 ^ m)
    (heq : tileElemIdx m r₁ c₁ = tileElemIdx m r₂ c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  rw [tileElemIdx_eq, tileElemIdx_eq] at heq
  have hM : 0 < 2 ^ m := by positivity
  have hd1 : (r₁ * 2 ^ m + c₁) / 2 ^ m = r₁ := by
    rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hc₁, add_zero]
  have hd2 : (r₂ * 2 ^ m + c₂) / 2 ^ m = r₂ := by
    rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hc₂, add_zero]
  have hr : r₁ = r₂ := by rw [← hd1, heq, hd2]
  exact ⟨hr, by rw [hr] at heq; omega⟩

/-- The four intra-tile offsets `(ℓ₀₀, ℓ₀₁, ℓ₁₀, ℓ₁₁)` at `(i, j)` belong uniquely to `(i, j)`:
blocks for distinct `(i, j)` are pairwise disjoint and every active `(r, c) < min(M, N)` lies
in a unique block. -/
theorem intraTile_block_disjoint {m a i₁ j₁ b₁ c₁ i₂ j₂ b₂ c₂ : ℕ}
    (hb₁ : b₁ < 2) (hc₁ : c₁ < 2) (hb₂ : b₂ < 2) (hc₂ : c₂ < 2)
    (hcol₁ : insertBits j₁ c₁ [a] < 2 ^ m) (hcol₂ : insertBits j₂ c₂ [a] < 2 ^ m)
    (heq : tileElemIdx m (insertBits i₁ b₁ [a]) (insertBits j₁ c₁ [a]) =
      tileElemIdx m (insertBits i₂ b₂ [a]) (insertBits j₂ c₂ [a])) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  have ⟨hrow, hcol⟩ := tileElemIdx_inj hcol₁ hcol₂ heq
  have hi : i₁ = i₂ := by
    calc i₁ = extractSubspace (insertBits i₁ b₁ [a]) [a] := (extractSubspace_insertBits _ _ _).symm
      _ = extractSubspace (insertBits i₂ b₂ [a]) [a] := by rw [hrow]
      _ = i₂ := extractSubspace_insertBits _ _ _
  have hj : j₁ = j₂ := by
    calc j₁ = extractSubspace (insertBits j₁ c₁ [a]) [a] := (extractSubspace_insertBits _ _ _).symm
      _ = extractSubspace (insertBits j₂ c₂ [a]) [a] := by rw [hcol]
      _ = j₂ := extractSubspace_insertBits _ _ _
  have hb : b₁ = b₂ := by
    calc b₁ = extractLocal (insertBits i₁ b₁ [a]) [a] :=
          (extractLocal_insertBits (List.pairwise_singleton _ _) hb₁).symm
      _ = extractLocal (insertBits i₂ b₂ [a]) [a] := by rw [hrow]
      _ = b₂ := extractLocal_insertBits (List.pairwise_singleton _ _) hb₂
  have hc : c₁ = c₂ := by
    calc c₁ = extractLocal (insertBits j₁ c₁ [a]) [a] :=
          (extractLocal_insertBits (List.pairwise_singleton _ _) hc₁).symm
      _ = extractLocal (insertBits j₂ c₂ [a]) [a] := by rw [hcol]
      _ = c₂ := extractLocal_insertBits (List.pairwise_singleton _ _) hc₂
  exact ⟨hi, hj, hb, hc⟩

/-- Exact simulation theorem for Algorithm 2 (`alg:SingleQubitSingleTile`, `main.tex:394-450`):
for any `n`-qubit matrix `H`, tile size `M = 2 ^ m`, target qubit `a < min m n`, and 1-qubit
Kraus operators `L`, running Algorithm 2 on `encodeTiled n m H` with `transferMatrixRow L`
produces the exact tiled encoding of `Φ(H) = ∑_α (I ⊗ L_α) H (I ⊗ L_α)†`. -/
theorem intraTileUpdate_encodeTiled {n m a : ℕ} (ha_m : a < m) (ha_n : a < n)
    {α : Type*} [Fintype α] (L : α → Matrix (Fin 2) (Fin 2) ℂ)
    (H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    intraTileUpdate n m a ha_m ha_n (transferMatrixRow L) (encodeTiled n m H) =
      encodeTiled n m
        (krausMap (fun i ↦ embedLocalOp n [a] (validActiveQubits_singleton ha_n) (L i)) H) := by
  let ΦH := krausMap (fun i ↦ embedLocalOp n [a] (validActiveQubits_singleton ha_n) (L i)) H
  apply tiledArray_ext_tiles
  intro ti tj htj hti
  rw [readTile_intraTileUpdate ha_m ha_n htj hti]
  set T₀ := readTile n m (encodeTiled n m H) ti tj htj hti
  set T₁ := readTile n m (encodeTiled n m ΦH) ti tj htj hti
  let nb := intraTileBaseCount n m
  have hnb : nb = 2 ^ (min m n - 1) :=
    intraTileBaseCount_eq n m (lt_of_le_of_lt (Nat.zero_le a) ha_m)
      (lt_of_le_of_lt (Nat.zero_le a) ha_n)
  have hmin_a : a < min m n := lt_min ha_m ha_n
  have hstep_ok : ∀ (T : Tile m) (ij : Fin nb × Fin nb)
      (hi : insertBits ij.1.val 1 [a] < 2 ^ m) (hj : insertBits ij.2.val 1 [a] < 2 ^ m),
      (∀ br bc : Fin 2,
        let e : Fin ((2 ^ m) ^ 2) :=
          ⟨tileElemIdx m (insertBits ij.1.val br.val [a]) (insertBits ij.2.val bc.val [a]),
            tileElemIdx_lt (insertBits_single_bit_lt_of_one br hi)
              (insertBits_single_bit_lt_of_one bc hj)⟩
        T e = T₀ e) →
      ∀ br bc : Fin 2,
        let e : Fin ((2 ^ m) ^ 2) :=
          ⟨tileElemIdx m (insertBits ij.1.val br.val [a]) (insertBits ij.2.val bc.val [a]),
            tileElemIdx_lt (insertBits_single_bit_lt_of_one br hi)
              (insertBits_single_bit_lt_of_one bc hj)⟩
        intraTileBlockStep m a (transferMatrixRow L) T ij.1.val ij.2.val hi hj e = T₁ e := by
    intro T ij hi hj hagree br bc
    dsimp only
    have hhi0 : insertBits ij.1.val 0 [a] < 2 ^ m := insertBits_single_bit_lt_of_one 0 hi
    have hhj0 : insertBits ij.2.val 0 [a] < 2 ^ m := insertBits_single_bit_lt_of_one 0 hj
    have hi_sub : ij.1.val < 2 ^ (m - 1) := by
      have hlt1 : ij.1.val < 2 ^ (min m n - 1) := by rw [← hnb]; exact ij.1.isLt
      exact lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega))
    have hj_sub : ij.2.val < 2 ^ (m - 1) := by
      have hlt2 : ij.2.val < 2 ^ (min m n - 1) := by rw [← hnb]; exact ij.2.isLt
      exact lt_of_lt_of_le hlt2 (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega))
    have hsr_lt : ti * 2 ^ (m - 1) + ij.1.val < 2 ^ (n - 1) := by
      by_cases hmn : m ≤ n
      · have hti' : ti < 2 ^ (n - m) := by rwa [tileGridDim_of_le hmn] at hti
        have hmul : (ti + 1) * 2 ^ (m - 1) ≤ 2 ^ (n - m) * 2 ^ (m - 1) :=
          Nat.mul_le_mul_right _ hti'
        have hpow : 2 ^ (n - m) * 2 ^ (m - 1) = 2 ^ (n - 1) := by
          rw [← pow_add]; congr 1; omega
        nlinarith
      · have hti0 : ti = 0 := by have := tileGridDim_of_lt (lt_of_not_ge hmn); omega
        have hmin_eq : min m n = n := min_eq_right (le_of_lt (lt_of_not_ge hmn))
        rw [hti0, zero_mul, zero_add]
        have hlt1 : ij.1.val < 2 ^ (min m n - 1) := by rw [← hnb]; exact ij.1.isLt
        rwa [hmin_eq] at hlt1
    have hsc_lt : tj * 2 ^ (m - 1) + ij.2.val < 2 ^ (n - 1) := by
      by_cases hmn : m ≤ n
      · have htj' : tj < 2 ^ (n - m) := lt_of_le_of_lt htj (by rwa [tileGridDim_of_le hmn] at hti)
        have hmul : (tj + 1) * 2 ^ (m - 1) ≤ 2 ^ (n - m) * 2 ^ (m - 1) :=
          Nat.mul_le_mul_right _ htj'
        have hpow : 2 ^ (n - m) * 2 ^ (m - 1) = 2 ^ (n - 1) := by
          rw [← pow_add]; congr 1; omega
        nlinarith
      · have htj0 : tj = 0 := by have := tileGridDim_of_lt (lt_of_not_ge hmn); omega
        have hmin_eq : min m n = n := min_eq_right (le_of_lt (lt_of_not_ge hmn))
        rw [htj0, zero_mul, zero_add]
        have hlt2 : ij.2.val < 2 ^ (min m n - 1) := by rw [← hnb]; exact ij.2.isLt
        rwa [hmin_eq] at hlt2
    let sr : Fin (2 ^ (n - 1)) := ⟨ti * 2 ^ (m - 1) + ij.1.val, hsr_lt⟩
    let sc : Fin (2 ^ (n - 1)) := ⟨tj * 2 ^ (m - 1) + ij.2.val, hsc_lt⟩
    have hcell : ∀ (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x y : Fin 2)
        (hx : insertBits ij.1.val x.val [a] < 2 ^ m)
        (hy : insertBits ij.2.val y.val [a] < 2 ^ m),
        readTile n m (encodeTiled n m M) ti tj htj hti
            ⟨tileElemIdx m (insertBits ij.1.val x.val [a]) (insertBits ij.2.val y.val [a]),
              tileElemIdx_lt hx hy⟩ =
          M (singleQubitEquiv n a ha_n (sr, x)) (singleQubitEquiv n a ha_n (sc, y)) := by
      intro M x y hx hy
      rw [readTile_encodeTiled htj hti hx hy, extractTileMatrix_apply]
      have hIeq : ti * 2 ^ m + insertBits ij.1.val x.val [a] =
          (singleQubitEquiv n a ha_n (sr, x)).val := by
        rw [singleQubitEquiv_apply_val]
        exact (insertBits_intraTile_split ha_m hi_sub).symm
      have hJeq : tj * 2 ^ m + insertBits ij.2.val y.val [a] =
          (singleQubitEquiv n a ha_n (sc, y)).val := by
        rw [singleQubitEquiv_apply_val]
        exact (insertBits_intraTile_split ha_m hj_sub).symm
      have hIlt : ti * 2 ^ m + insertBits ij.1.val x.val [a] < 2 ^ n := by
        rw [hIeq]; exact (singleQubitEquiv n a ha_n (sr, x)).isLt
      have hJlt : tj * 2 ^ m + insertBits ij.2.val y.val [a] < 2 ^ n := by
        rw [hJeq]; exact (singleQubitEquiv n a ha_n (sc, y)).isLt
      simp only [hIlt, hJlt, ↓reduceDIte]
      exact congrArg₂ M (Fin.ext hIeq) (Fin.ext hJeq)
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun x y : Fin 2 ↦
      H (singleQubitEquiv n a ha_n (sr, x)) (singleQubitEquiv n a ha_n (sc, y))
    have hT00 : T ⟨tileElemIdx m (insertBits ij.1.val 0 [a]) (insertBits ij.2.val 0 [a]),
        tileElemIdx_lt hhi0 hhj0⟩ = B 0 0 := by
      simpa [T₀, B] using (hagree 0 0).trans (hcell H 0 0 hhi0 hhj0)
    have hT01 : T ⟨tileElemIdx m (insertBits ij.1.val 0 [a]) (insertBits ij.2.val 0 [a] + 2 ^ a),
        tileElemIdx_lt hhi0 (by simpa [insertBits_single_one] using hj)⟩ = B 0 1 := by
      have h1 := (hagree 0 1).trans (hcell H 0 1 hhi0 hj)
      simpa [T₀, B, insertBits_single_one] using h1
    have hT10 : T ⟨tileElemIdx m (insertBits ij.1.val 0 [a] + 2 ^ a) (insertBits ij.2.val 0 [a]),
        tileElemIdx_lt (by simpa [insertBits_single_one] using hi) hhj0⟩ = B 1 0 := by
      have h1 := (hagree 1 0).trans (hcell H 1 0 hi hhj0)
      simpa [T₀, B, insertBits_single_one] using h1
    have hT11 : T ⟨tileElemIdx m (insertBits ij.1.val 0 [a] + 2 ^ a)
        (insertBits ij.2.val 0 [a] + 2 ^ a),
        tileElemIdx_lt (by simpa [insertBits_single_one] using hi)
          (by simpa [insertBits_single_one] using hj)⟩ = B 1 1 := by
      have h1 := (hagree 1 1).trans (hcell H 1 1 hi hj)
      simpa [T₀, B, insertBits_single_one] using h1
    have hvec : ![T ⟨tileElemIdx m (insertBits ij.1.val 0 [a]) (insertBits ij.2.val 0 [a]),
          tileElemIdx_lt hhi0 hhj0⟩,
        T ⟨tileElemIdx m (insertBits ij.1.val 0 [a]) (insertBits ij.2.val 0 [a] + 2 ^ a),
          tileElemIdx_lt hhi0 (by simpa [insertBits_single_one] using hj)⟩,
        T ⟨tileElemIdx m (insertBits ij.1.val 0 [a] + 2 ^ a) (insertBits ij.2.val 0 [a]),
          tileElemIdx_lt (by simpa [insertBits_single_one] using hi) hhj0⟩,
        T ⟨tileElemIdx m (insertBits ij.1.val 0 [a] + 2 ^ a) (insertBits ij.2.val 0 [a] + 2 ^ a),
          tileElemIdx_lt (by simpa [insertBits_single_one] using hi)
            (by simpa [insertBits_single_one] using hj)⟩] =
        ![B 0 0, B 0 1, B 1 0, B 1 1] := by
      rw [hT00, hT01, hT10, hT11]
    have hw := transferMatrixRow_two_apply L B
    have htarget : T₁ ⟨tileElemIdx m (insertBits ij.1.val br.val [a])
        (insertBits ij.2.val bc.val [a]),
        tileElemIdx_lt (insertBits_single_bit_lt_of_one br hi)
          (insertBits_single_bit_lt_of_one bc hj)⟩ =
        krausMap L B br bc := by
      rw [show T₁ = readTile n m (encodeTiled n m ΦH) ti tj htj hti from rfl,
        hcell ΦH br bc (insertBits_single_bit_lt_of_one br hi)
          (insertBits_single_bit_lt_of_one bc hj)]
      exact singleQubit_krausMap_apply ha_n L H sr sc br bc
    rw [htarget]
    simp only [intraTileBlockStep, hvec, hw]
    have hpos_a : 0 < 2 ^ a := by positivity
    have hM2 : 2 ≤ 2 ^ m := by
      simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 1 ≤ m by omega)
    fin_cases br <;> fin_cases bc <;>
      simp only [Fin.zero_eta, Fin.mk_one, insertBits_single_one,
        Fin.mk.injEq, tileElemIdx_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] <;>
      split_ifs <;> first | rfl | nlinarith
  let step : Tile m → Fin nb × Fin nb → Tile m :=
    intraTileStep n m a ha_m ha_n (transferMatrixRow L)
  let inBlock (ij : Fin nb × Fin nb) (e : Fin ((2 ^ m) ^ 2)) : Prop :=
    ∃ br bc : Fin 2, e.val = tileElemIdx m (insertBits ij.1.val br.val [a])
      (insertBits ij.2.val bc.val [a])
  have hfold : ∀ (ls : List (Fin nb × Fin nb)) (T : Tile m),
      ls.Nodup →
      (∀ ij ∈ ls, ∀ e, inBlock ij e → T e = T₀ e) →
      (∀ e, (∃ ij ∈ ls, inBlock ij e) → ls.foldl step T e = T₁ e) ∧
      (∀ e, (∀ ij ∈ ls, ¬ inBlock ij e) → ls.foldl step T e = T e) := by
    intro ls
    induction ls with
    | nil =>
      intro T _ _
      exact ⟨fun _ ⟨_, hmem, _⟩ ↦ absurd hmem List.not_mem_nil, fun _ _ ↦ rfl⟩
    | cons ij rest ih =>
      intro T hnd hpre
      have hij_not : ij ∉ rest := (List.nodup_cons.mp hnd).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hdisj : ∀ ij' ∈ rest, ∀ e, inBlock ij e → ¬ inBlock ij' e := by
        intro ij' hij' e ⟨br, bc, he1⟩ ⟨br', bc', he2⟩
        have hhj := insertBits_single_lt_pow ha_m ha_n (b := bc.val) ij.2.isLt
        have hhj' := insertBits_single_lt_pow ha_m ha_n (b := bc'.val) ij'.2.isLt
        have ⟨h1, h2, _, _⟩ := intraTile_block_disjoint br.isLt bc.isLt br'.isLt bc'.isLt
          hhj hhj' (he1.symm.trans he2)
        have : ij = ij' := Prod.ext (Fin.ext h1) (Fin.ext h2)
        exact hij_not (this ▸ hij')
      have hstep_outside : ∀ e, ¬ inBlock ij e → step T ij e = T e := by
        intro e hnot
        simp only [step, intraTileStep, intraTileBlockStep]
        have h00 : e.val ≠ tileElemIdx m (insertBits ij.1.val 0 [a])
            (insertBits ij.2.val 0 [a]) :=
          fun h ↦ hnot ⟨0, 0, h⟩
        have h01 : e.val ≠ tileElemIdx m (insertBits ij.1.val 0 [a])
            (insertBits ij.2.val 0 [a] + 2 ^ a) :=
          fun h ↦ hnot ⟨0, 1, by simpa [insertBits_single_one] using h⟩
        have h10 : e.val ≠ tileElemIdx m (insertBits ij.1.val 0 [a] + 2 ^ a)
            (insertBits ij.2.val 0 [a]) :=
          fun h ↦ hnot ⟨1, 0, by simpa [insertBits_single_one] using h⟩
        have h11 : e.val ≠ tileElemIdx m (insertBits ij.1.val 0 [a] + 2 ^ a)
            (insertBits ij.2.val 0 [a] + 2 ^ a) :=
          fun h ↦ hnot ⟨1, 1, by simpa [insertBits_single_one] using h⟩
        simp only [Fin.ext_iff, h00, h01, h10, h11, ↓reduceIte]
      have hpre_rest : ∀ ij' ∈ rest, ∀ e, inBlock ij' e → step T ij e = T₀ e := by
        intro ij' hij' e he
        rw [hstep_outside e (fun h ↦ hdisj ij' hij' e h he)]
        exact hpre ij' (List.mem_cons_of_mem ij hij') e he
      have ⟨hih_in, hih_out⟩ := ih (step T ij) hrest_nd hpre_rest
      refine ⟨?_, ?_⟩
      · intro e ⟨ij', hij', he⟩
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hij' with rfl | hmem
        · rw [hih_out e (fun ij'' hij'' h'' ↦ hdisj ij'' hij'' e he h'')]
          rcases he with ⟨br, bc, hval⟩
          have hi1 := insertBits_single_lt_pow ha_m ha_n (b := 1) ij'.1.isLt
          have hj1 := insertBits_single_lt_pow ha_m ha_n (b := 1) ij'.2.isLt
          have hfin : e = ⟨tileElemIdx m (insertBits ij'.1.val br.val [a])
              (insertBits ij'.2.val bc.val [a]),
              tileElemIdx_lt (insertBits_single_bit_lt_of_one br hi1)
                (insertBits_single_bit_lt_of_one bc hj1)⟩ :=
            Fin.ext hval
          rw [hfin]
          exact hstep_ok T ij' hi1 hj1 (fun x y ↦ hpre ij' List.mem_cons_self _ ⟨x, y, rfl⟩) br bc
        · exact hih_in e ⟨ij', hmem, he⟩
      · intro e hnot
        simp only [List.foldl_cons]
        rw [hih_out e (fun ij' hij' ↦ hnot ij' (List.mem_cons_of_mem ij hij')),
          hstep_outside e (hnot ij List.mem_cons_self)]
  let pairs : List (Fin nb × Fin nb) :=
    (List.finRange nb).flatMap fun i ↦ (List.finRange nb).map fun j ↦ (i, j)
  have hpairs_nd : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun _ _ ↦ (List.nodup_finRange nb).map (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
    exact (List.nodup_finRange nb).imp fun {i₁ i₂} hne x hx1 hx2 ↦ by
      rw [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hpairs_mem : ∀ p : Fin nb × Fin nb, p ∈ pairs := by
    intro ⟨i, j⟩
    rw [List.mem_flatMap]
    exact ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
  have ⟨hfold_in, hfold_out⟩ := hfold pairs T₀ hpairs_nd (fun _ _ _ _ ↦ rfl)
  ext elem
  change pairs.foldl step T₀ elem = T₁ elem
  have hM : 0 < 2 ^ m := by positivity
  let r := elem.val / 2 ^ m
  let c := elem.val % 2 ^ m
  have hr : r < 2 ^ m := (Nat.div_lt_iff_lt_mul hM).mpr (by simpa [sq] using elem.isLt)
  have hc : c < 2 ^ m := Nat.mod_lt _ hM
  have helem_eq : elem.val = tileElemIdx m r c := by
    rw [tileElemIdx_eq, mul_comm]; exact (Nat.div_add_mod elem.val (2 ^ m)).symm
  by_cases hact : r < 2 ^ min m n ∧ c < 2 ^ min m n
  · let p_r := (singleQubitEquiv (min m n) a hmin_a).symm ⟨r, hact.1⟩
    let p_c := (singleQubitEquiv (min m n) a hmin_a).symm ⟨c, hact.2⟩
    let ij : Fin nb × Fin nb :=
      (⟨p_r.1.val, by rw [hnb]; exact p_r.1.isLt⟩, ⟨p_c.1.val, by rw [hnb]; exact p_c.1.isLt⟩)
    apply hfold_in elem
    refine ⟨ij, hpairs_mem ij, p_r.2, p_c.2, ?_⟩
    have hr_eq : insertBits ij.1.val p_r.2.val [a] = r := by
      have h := congrArg Fin.val
        ((singleQubitEquiv (min m n) a hmin_a).apply_symm_apply ⟨r, hact.1⟩)
      rw [singleQubitEquiv_apply_val] at h
      exact h
    have hc_eq : insertBits ij.2.val p_c.2.val [a] = c := by
      have h := congrArg Fin.val
        ((singleQubitEquiv (min m n) a hmin_a).apply_symm_apply ⟨c, hact.2⟩)
      rw [singleQubitEquiv_apply_val] at h
      exact h
    rw [hr_eq, hc_eq, helem_eq]
  · have hnot : ∀ ij ∈ pairs, ¬ inBlock ij elem := by
      rintro ij _ ⟨br, bc, hval⟩
      have hhi := insertBits_single_lt_min ha_m ha_n (b := br.val) ij.1.isLt
      have hhj := insertBits_single_lt_min ha_m ha_n (b := bc.val) ij.2.isLt
      have hhj_m := insertBits_single_lt_pow ha_m ha_n (b := bc.val) ij.2.isLt
      have ⟨hr_eq, hc_eq⟩ := tileElemIdx_inj hc hhj_m (helem_eq.symm.trans hval)
      exact hact ⟨hr_eq ▸ hhi, hc_eq ▸ hhj⟩
    rw [hfold_out elem hnot]
    have hfin : elem = ⟨tileElemIdx m r c, tileElemIdx_lt hr hc⟩ := Fin.ext helem_eq
    rw [hfin]
    change readTile n m (encodeTiled n m H) ti tj htj hti
        ⟨tileElemIdx m r c, tileElemIdx_lt hr hc⟩ =
      readTile n m (encodeTiled n m ΦH) ti tj htj hti
        ⟨tileElemIdx m r c, tileElemIdx_lt hr hc⟩
    rw [readTile_encodeTiled htj hti hr hc, readTile_encodeTiled htj hti hr hc,
      extractTileMatrix_apply, extractTileMatrix_apply]
    have hge : 2 ^ n ≤ r ∨ 2 ^ n ≤ c := by
      by_cases hmn : m ≤ n
      · have hmin_eq : min m n = m := min_eq_left hmn
        rw [hmin_eq] at hact
        exact absurd ⟨hr, hc⟩ hact
      · have hmin_eq : min m n = n := min_eq_right (le_of_lt (lt_of_not_ge hmn))
        rw [hmin_eq] at hact
        omega
    rcases hge with hge_r | hge_c
    · have hnotI : ¬ (ti * 2 ^ m + r < 2 ^ n) := by omega
      simp [hnotI]
    · have hnotJ : ¬ (tj * 2 ^ m + c < 2 ^ n) := by omega
      simp [hnotJ]

/-- Decoded-matrix corollary for Algorithm 2 (`alg:SingleQubitSingleTile`): on any Hermitian
matrix `H`, applying Algorithm 2 and decoding recovers `Φ(H)` exactly. -/
theorem decodeTiled_intraTileUpdate {n m a : ℕ} (ha_m : a < m) (ha_n : a < n)
    {α : Type*} [Fintype α] (L : α → Matrix (Fin 2) (Fin 2) ℂ)
    {H : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hH : H.IsHermitian) :
    decodeTiled n m (intraTileUpdate n m a ha_m ha_n (transferMatrixRow L) (encodeTiled n m H)) =
      krausMap (fun i ↦ embedLocalOp n [a] (validActiveQubits_singleton ha_n) (L i)) H := by
  rw [intraTileUpdate_encodeTiled ha_m ha_n L H,
    decodeTiled_encodeTiled (krausMap_isHermitian _ hH)]

end Papers.arxiv_2604_15765

end
