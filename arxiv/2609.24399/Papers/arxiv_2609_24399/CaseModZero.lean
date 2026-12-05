module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Mella, "Completing the Existence
   Problem for Integer Relative Heffter Arrays $\mathrm{H}_k(n;k)$", arXiv:2609.24399,
   https://arxiv.org/abs/2609.24399. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HeffterArray.ShiftExtension
public import Papers.arxiv_2609_24399.DiagonalSubstitution
public import Papers.arxiv_2609_24399.SporadicArrays

/-!
# Construction of Integer Relative Heffter Arrays H_5(n; 5) for n % 8 = 0 and 16 ≤ n

Formalization of the Section 2 construction of integer relative Heffter arrays `H_5(n; 5)` over
`ZMod (10 * n + 5)` when `n % 8 = 0` and `16 ≤ n`, together with Example
(`n = 16`):
- Two-element row/column index embeddings `posLowPair`, `posHighPair`, `negLowPair`, and
  `negHighPair` (`Fin 2 ↪ Fin n`) partitioning `posRowOrder` (`P`) and `negRowOrder` (`N`) into
  adjacent pairs across `r : Fin (n / 8)`.
- Overlay construction `heffter5Mod0` inserting `-Q(8r + 1)`, `-Q(8r + 3)^t`, `Q(8r + 5)`, and
  `Q(8r + 7)^t` into `heffterSubstB`, proving pairwise cell-disjointness, row/column counts `5`,
  exact cancellation of row and column sums to `0`, and support `[1, 5n + 2] \ {2n + 1, 4n + 2}`.
- Verification `isIntRelativeHeffterArrayInt_heffter5Mod0`,
  `isIntRelativeHeffterArray_heffter5Mod0`, and bundled `heffter5Mod0Array`, followed by the
  explicit order-`16` specialization `heffter5Order16Int` / `heffter5Order16`.

## Main declarations

- `Papers.arxiv_2609_24399.posLowPair`, `Papers.arxiv_2609_24399.posHighPair`,
  `Papers.arxiv_2609_24399.negLowPair`, `Papers.arxiv_2609_24399.negHighPair`.
- `Papers.arxiv_2609_24399.heffter5Mod0Blocks`, `Papers.arxiv_2609_24399.heffter5Mod0`,
  `Papers.arxiv_2609_24399.isIntRelativeHeffterArrayInt_heffter5Mod0`,
  `Papers.arxiv_2609_24399.isIntRelativeHeffterArray_heffter5Mod0`,
  `Papers.arxiv_2609_24399.heffter5Mod0Array`.
- `Papers.arxiv_2609_24399.heffter5Order16Int`,
  `Papers.arxiv_2609_24399.isIntRelativeHeffterArrayInt_heffter5Order16Int`,
  `Papers.arxiv_2609_24399.isIntRelativeHeffterArray_heffter5Order16`,
  `Papers.arxiv_2609_24399.heffter5Order16`.

## Source correspondence

- `main.tex`:
  - Section 2, case `n ≡ 0 (mod 8)` (lines 329–372): `Papers.arxiv_2609_24399.posLowPair`,
    `Papers.arxiv_2609_24399.posHighPair`, `Papers.arxiv_2609_24399.negLowPair`,
    `Papers.arxiv_2609_24399.negHighPair`, `Papers.arxiv_2609_24399.heffter5Mod0Blocks`,
    `Papers.arxiv_2609_24399.heffter5Mod0`,
    `Papers.arxiv_2609_24399.isIntRelativeHeffterArrayInt_heffter5Mod0`,
    `Papers.arxiv_2609_24399.isIntRelativeHeffterArray_heffter5Mod0`,
    `Papers.arxiv_2609_24399.heffter5Mod0Array`.
  -  (lines 423–584): `Papers.arxiv_2609_24399.heffter5Order16Int`,
    `Papers.arxiv_2609_24399.isIntRelativeHeffterArrayInt_heffter5Order16Int`,
    `Papers.arxiv_2609_24399.isIntRelativeHeffterArray_heffter5Order16`,
    `Papers.arxiv_2609_24399.heffter5Order16`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24399

open HeffterArray
open scoped Finset

/-! ### Pair index embeddings for `n % 8 = 0` and `16 ≤ n` -/

section PairEmbeddings

/-- Lower positive pair embedding `(p_{2r}, p_{2r + 1})` in `Fin n` for `r : Fin (n / 8)` when
`16 ≤ n` and `n % 8 = 0`. -/
def posLowPair (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) : Fin 2 ↪ Fin n where
  toFun j := posRowOrder n (by omega) ⟨2 * r.1 + j.1, by omega⟩
  inj' _ _ h := by
    have hv := congrArg Fin.val (posRowOrder_injective n (by omega) h)
    dsimp only at hv
    exact Fin.ext (by omega)

@[simp] lemma posLowPair_zero (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) :
    posLowPair n hn16 h8 r 0 = posRowOrder n (by omega) ⟨2 * r.1, by omega⟩ :=
  congrArg (posRowOrder n (by omega)) (Fin.ext (by dsimp only; omega))

@[simp] lemma posLowPair_one (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) :
    posLowPair n hn16 h8 r 1 = posRowOrder n (by omega) ⟨2 * r.1 + 1, by omega⟩ :=
  congrArg (posRowOrder n (by omega)) (Fin.ext (by dsimp only; omega))

/-- Upper positive pair embedding `(p_{n/4 + 2r}, p_{n/4 + 2r + 1})` in `Fin n` for
`r : Fin (n / 8)` when `16 ≤ n` and `n % 8 = 0`. -/
def posHighPair (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) : Fin 2 ↪ Fin n where
  toFun j := posRowOrder n (by omega) ⟨n / 4 + (2 * r.1 + j.1), by omega⟩
  inj' _ _ h := by
    have hv := congrArg Fin.val (posRowOrder_injective n (by omega) h)
    dsimp only at hv
    exact Fin.ext (by omega)

@[simp] lemma posHighPair_zero (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) :
    posHighPair n hn16 h8 r 0 = posRowOrder n (by omega) ⟨n / 4 + 2 * r.1, by omega⟩ :=
  congrArg (posRowOrder n (by omega)) (Fin.ext (by dsimp only; omega))

@[simp] lemma posHighPair_one (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) :
    posHighPair n hn16 h8 r 1 = posRowOrder n (by omega) ⟨n / 4 + 2 * r.1 + 1, by omega⟩ :=
  congrArg (posRowOrder n (by omega)) (Fin.ext (by dsimp only; omega))

/-- Lower negative pair embedding `(q_{2r}, q_{2r + 1})` in `Fin n` for `r : Fin (n / 8)` when
`16 ≤ n` and `n % 8 = 0`. -/
def negLowPair (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) : Fin 2 ↪ Fin n where
  toFun j := negRowOrder n (by omega) (by omega) ⟨2 * r.1 + j.1, by omega⟩
  inj' _ _ h := by
    have hv := congrArg Fin.val (negRowOrder_injective n (by omega) (by omega) h)
    dsimp only at hv
    exact Fin.ext (by omega)

@[simp] lemma negLowPair_zero (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) :
    negLowPair n hn16 h8 r 0 = negRowOrder n (by omega) (by omega) ⟨2 * r.1, by omega⟩ :=
  congrArg (negRowOrder n (by omega) (by omega)) (Fin.ext (by dsimp only; omega))

@[simp] lemma negLowPair_one (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) :
    negLowPair n hn16 h8 r 1 = negRowOrder n (by omega) (by omega) ⟨2 * r.1 + 1, by omega⟩ :=
  congrArg (negRowOrder n (by omega) (by omega)) (Fin.ext (by dsimp only; omega))

/-- Upper negative pair embedding `(q_{n/4 + 2r}, q_{n/4 + 2r + 1})` in `Fin n` for
`r : Fin (n / 8)` when `16 ≤ n` and `n % 8 = 0`. -/
def negHighPair (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) : Fin 2 ↪ Fin n where
  toFun j := negRowOrder n (by omega) (by omega) ⟨n / 4 + (2 * r.1 + j.1), by omega⟩
  inj' _ _ h := by
    have hv := congrArg Fin.val (negRowOrder_injective n (by omega) (by omega) h)
    dsimp only at hv
    exact Fin.ext (by omega)

@[simp] lemma negHighPair_zero (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) :
    negHighPair n hn16 h8 r 0 =
      negRowOrder n (by omega) (by omega) ⟨n / 4 + 2 * r.1, by omega⟩ :=
  congrArg (negRowOrder n (by omega) (by omega)) (Fin.ext (by dsimp only; omega))

@[simp] lemma negHighPair_one (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) :
    negHighPair n hn16 h8 r 1 =
      negRowOrder n (by omega) (by omega) ⟨n / 4 + 2 * r.1 + 1, by omega⟩ :=
  congrArg (negRowOrder n (by omega) (by omega)) (Fin.ext (by dsimp only; omega))

private lemma mem_range_posLowPair_iff {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (r : Fin (n / 8)) (i : Fin (n / 2)) :
    posRowOrder n (by omega) i ∈ Set.range (posLowPair n hn16 h8 r) ↔
      i.1 < n / 4 ∧ i.1 / 2 = r.1 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  constructor
  · rintro ⟨j, hj⟩
    have hv := congrArg Fin.val (posRowOrder_injective n (by omega) hj)
    dsimp only [posLowPair, Function.Embedding.coeFn_mk] at hv
    have hj2 : j.1 < 2 := j.isLt; omega
  · rintro ⟨hlt, hdiv⟩
    refine ⟨⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩, congrArg (posRowOrder n (by omega)) ?_⟩
    exact Fin.ext (by dsimp only; omega)

private lemma mem_range_posHighPair_iff {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (r : Fin (n / 8)) (i : Fin (n / 2)) :
    posRowOrder n (by omega) i ∈ Set.range (posHighPair n hn16 h8 r) ↔
      n / 4 ≤ i.1 ∧ (i.1 - n / 4) / 2 = r.1 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  constructor
  · rintro ⟨j, hj⟩
    have hv := congrArg Fin.val (posRowOrder_injective n (by omega) hj)
    dsimp only [posHighPair, Function.Embedding.coeFn_mk] at hv
    have hj2 : j.1 < 2 := j.isLt; omega
  · rintro ⟨hge, hdiv⟩
    refine ⟨⟨(i.1 - n / 4) % 2, Nat.mod_lt _ (by omega)⟩, congrArg (posRowOrder n (by omega)) ?_⟩
    exact Fin.ext (by dsimp only; omega)

private lemma mem_range_negLowPair_iff {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (r : Fin (n / 8)) (i : Fin (n / 2)) :
    negRowOrder n (by omega) (by omega) i ∈ Set.range (negLowPair n hn16 h8 r) ↔
      i.1 < n / 4 ∧ i.1 / 2 = r.1 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  constructor
  · rintro ⟨j, hj⟩
    have hv := congrArg Fin.val (negRowOrder_injective n (by omega) (by omega) hj)
    dsimp only [negLowPair, Function.Embedding.coeFn_mk] at hv
    have hj2 : j.1 < 2 := j.isLt; omega
  · rintro ⟨hlt, hdiv⟩
    refine ⟨⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩,
      congrArg (negRowOrder n (by omega) (by omega)) ?_⟩
    exact Fin.ext (by dsimp only; omega)

private lemma mem_range_negHighPair_iff {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (r : Fin (n / 8)) (i : Fin (n / 2)) :
    negRowOrder n (by omega) (by omega) i ∈ Set.range (negHighPair n hn16 h8 r) ↔
      n / 4 ≤ i.1 ∧ (i.1 - n / 4) / 2 = r.1 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  constructor
  · rintro ⟨j, hj⟩
    have hv := congrArg Fin.val (negRowOrder_injective n (by omega) (by omega) hj)
    dsimp only [negHighPair, Function.Embedding.coeFn_mk] at hv
    have hj2 : j.1 < 2 := j.isLt; omega
  · rintro ⟨hge, hdiv⟩
    refine ⟨⟨(i.1 - n / 4) % 2, Nat.mod_lt _ (by omega)⟩,
      congrArg (negRowOrder n (by omega) (by omega)) ?_⟩
    exact Fin.ext (by dsimp only; omega)

private lemma posLowPair_notMem_neg {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (r : Fin (n / 8)) (i : Fin (n / 2)) :
    negRowOrder n (by omega) (by omega) i ∉ Set.range (posLowPair n hn16 h8 r) :=
  fun ⟨_, hj⟩ ↦ posRowOrder_ne_negRowOrder n (by omega) (by omega) _ i hj

private lemma posHighPair_notMem_neg {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (r : Fin (n / 8)) (i : Fin (n / 2)) :
    negRowOrder n (by omega) (by omega) i ∉ Set.range (posHighPair n hn16 h8 r) :=
  fun ⟨_, hj⟩ ↦ posRowOrder_ne_negRowOrder n (by omega) (by omega) _ i hj

private lemma negLowPair_notMem_pos {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (r : Fin (n / 8)) (i : Fin (n / 2)) :
    posRowOrder n (by omega) i ∉ Set.range (negLowPair n hn16 h8 r) :=
  fun ⟨_, hj⟩ ↦ posRowOrder_ne_negRowOrder n (by omega) (by omega) i _ hj.symm

private lemma negHighPair_notMem_pos {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (r : Fin (n / 8)) (i : Fin (n / 2)) :
    posRowOrder n (by omega) i ∉ Set.range (negHighPair n hn16 h8 r) :=
  fun ⟨_, hj⟩ ↦ posRowOrder_ne_negRowOrder n (by omega) (by omega) i _ hj.symm

end PairEmbeddings

/-! ### Auxiliary block list and overlay construction `heffter5Mod0` -/

section Construction

private abbrev mod0QuadBlocks (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8)) :
    List (Fin n → Fin n → Option ℤ) :=
  [ embedBlock (posLowPair n hn16 h8 r) (posHighPair n hn16 h8 r)
      (negArray (qBlock n (8 * r.1 + 1))),
    embedBlock (posHighPair n hn16 h8 r) (posLowPair n hn16 h8 r)
      (negArray (transposeArray (qBlock n (8 * r.1 + 3)))),
    embedBlock (negLowPair n hn16 h8 r) (negHighPair n hn16 h8 r)
      (qBlock n (8 * r.1 + 5)),
    embedBlock (negHighPair n hn16 h8 r) (negLowPair n hn16 h8 r)
      (transposeArray (qBlock n (8 * r.1 + 7))) ]

/-- List of all `4 * (n / 8)` embedded `2 × 2` blocks `-Q(8r + 1)`, `-Q(8r + 3)^t`, `Q(8r + 5)`,
and `Q(8r + 7)^t` for `r : Fin (n / 8)` when `16 ≤ n` and `n % 8 = 0`. -/
def heffter5Mod0Blocks (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) :
    List (Fin n → Fin n → Option ℤ) :=
  (List.finRange (n / 8)).flatMap fun r ↦
    [ embedBlock (posLowPair n hn16 h8 r) (posHighPair n hn16 h8 r)
        (negArray (qBlock n (8 * r.1 + 1))),
      embedBlock (posHighPair n hn16 h8 r) (posLowPair n hn16 h8 r)
        (negArray (transposeArray (qBlock n (8 * r.1 + 3)))),
      embedBlock (negLowPair n hn16 h8 r) (negHighPair n hn16 h8 r)
        (qBlock n (8 * r.1 + 5)),
      embedBlock (negHighPair n hn16 h8 r) (negLowPair n hn16 h8 r)
        (transposeArray (qBlock n (8 * r.1 + 7))) ]

lemma heffter5Mod0Blocks_def (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) :
    heffter5Mod0Blocks n hn16 h8 =
      (List.finRange (n / 8)).flatMap fun r ↦
        [ embedBlock (posLowPair n hn16 h8 r) (posHighPair n hn16 h8 r)
            (negArray (qBlock n (8 * r.1 + 1))),
          embedBlock (posHighPair n hn16 h8 r) (posLowPair n hn16 h8 r)
            (negArray (transposeArray (qBlock n (8 * r.1 + 3)))),
          embedBlock (negLowPair n hn16 h8 r) (negHighPair n hn16 h8 r)
            (qBlock n (8 * r.1 + 5)),
          embedBlock (negHighPair n hn16 h8 r) (negLowPair n hn16 h8 r)
            (transposeArray (qBlock n (8 * r.1 + 7))) ] := rfl

/-- Integer `n × n` partial array realizing `H_5(n; 5)` for `16 ≤ n` and `n % 8 = 0`, obtained by
overlaying `heffterSubstB` with the `4 * (n / 8)` embedded `2 × 2` blocks in
`heffter5Mod0Blocks`. -/
def heffter5Mod0 (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) : Fin n → Fin n → Option ℤ :=
  overlayList (heffterSubstB n (by omega) (by omega) :: heffter5Mod0Blocks n hn16 h8)

lemma heffter5Mod0_def (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) :
    heffter5Mod0 n hn16 h8 =
      overlayList (heffterSubstB n (by omega) (by omega) :: heffter5Mod0Blocks n hn16 h8) := rfl

private lemma disjoint_pair_ranges_same_r {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (r : Fin (n / 8)) :
    [Set.range (posLowPair n hn16 h8 r), Set.range (posHighPair n hn16 h8 r),
     Set.range (negLowPair n hn16 h8 r), Set.range (negHighPair n hn16 h8 r)].Pairwise
      Disjoint := by
  have h12 : Disjoint (Set.range (posLowPair n hn16 h8 r))
      (Set.range (posHighPair n hn16 h8 r)) := by
    rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    have hv := congrArg Fin.val (posRowOrder_injective n (by omega) hj)
    dsimp only [posLowPair, posHighPair, Function.Embedding.coeFn_mk] at hv
    have hj1 : j₁.1 < 2 := j₁.isLt; omega
  have h13 : Disjoint (Set.range (posLowPair n hn16 h8 r))
      (Set.range (negLowPair n hn16 h8 r)) :=
    Set.disjoint_left.mpr fun _ ⟨_, hj₁⟩ ⟨_, hj₂⟩ ↦
      posRowOrder_ne_negRowOrder n (by omega) (by omega) _ _ (hj₁.trans hj₂.symm)
  have h14 : Disjoint (Set.range (posLowPair n hn16 h8 r))
      (Set.range (negHighPair n hn16 h8 r)) :=
    Set.disjoint_left.mpr fun _ ⟨_, hj₁⟩ ⟨_, hj₂⟩ ↦
      posRowOrder_ne_negRowOrder n (by omega) (by omega) _ _ (hj₁.trans hj₂.symm)
  have h23 : Disjoint (Set.range (posHighPair n hn16 h8 r))
      (Set.range (negLowPair n hn16 h8 r)) :=
    Set.disjoint_left.mpr fun _ ⟨_, hj₁⟩ ⟨_, hj₂⟩ ↦
      posRowOrder_ne_negRowOrder n (by omega) (by omega) _ _ (hj₁.trans hj₂.symm)
  have h24 : Disjoint (Set.range (posHighPair n hn16 h8 r))
      (Set.range (negHighPair n hn16 h8 r)) :=
    Set.disjoint_left.mpr fun _ ⟨_, hj₁⟩ ⟨_, hj₂⟩ ↦
      posRowOrder_ne_negRowOrder n (by omega) (by omega) _ _ (hj₁.trans hj₂.symm)
  have h34 : Disjoint (Set.range (negLowPair n hn16 h8 r))
      (Set.range (negHighPair n hn16 h8 r)) := by
    rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    have hv := congrArg Fin.val (negRowOrder_injective n (by omega) (by omega) hj)
    dsimp only [negLowPair, negHighPair, Function.Embedding.coeFn_mk] at hv
    have hj1 : j₁.1 < 2 := j₁.isLt; omega
  simp [h12, h13, h14, h23, h24, h34]

private lemma mod0QuadBlocks_pairwise {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (r : Fin (n / 8)) : (mod0QuadBlocks n hn16 h8 r).Pairwise DisjointCells := by
  have hd := disjoint_pair_ranges_same_r hn16 h8 r
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at hd
  rcases hd with ⟨⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34, -⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h12),
    disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h13),
    disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h14)⟩,
    ⟨disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h23),
      disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h24)⟩,
    disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h34), fun _ h ↦ False.elim h⟩

private lemma mod0QuadBlocks_disjoint_of_ne {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    {r₁ r₂ : Fin (n / 8)} (hne : r₁ ≠ r₂) {B₁ B₂ : Fin n → Fin n → Option ℤ}
    (hB₁ : B₁ ∈ mod0QuadBlocks n hn16 h8 r₁) (hB₂ : B₂ ∈ mod0QuadBlocks n hn16 h8 r₂) :
    DisjointCells B₁ B₂ := by
  have hrne : r₁.1 ≠ r₂.1 := Fin.val_ne_of_ne hne
  have h12 : Disjoint (Set.range (posLowPair n hn16 h8 r₁))
      (Set.range (posHighPair n hn16 h8 r₂)) := by
    rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    have hv := congrArg Fin.val (posRowOrder_injective n (by omega) hj)
    dsimp only [posLowPair, posHighPair, Function.Embedding.coeFn_mk] at hv
    have hj1 : j₁.1 < 2 := j₁.isLt; omega
  have h21 : Disjoint (Set.range (posHighPair n hn16 h8 r₁))
      (Set.range (posLowPair n hn16 h8 r₂)) := by
    rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    have hv := congrArg Fin.val (posRowOrder_injective n (by omega) hj)
    dsimp only [posLowPair, posHighPair, Function.Embedding.coeFn_mk] at hv
    have hj2 : j₂.1 < 2 := j₂.isLt; omega
  have h34 : Disjoint (Set.range (negLowPair n hn16 h8 r₁))
      (Set.range (negHighPair n hn16 h8 r₂)) := by
    rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    have hv := congrArg Fin.val (negRowOrder_injective n (by omega) (by omega) hj)
    dsimp only [negLowPair, negHighPair, Function.Embedding.coeFn_mk] at hv
    have hj1 : j₁.1 < 2 := j₁.isLt; omega
  have h43 : Disjoint (Set.range (negHighPair n hn16 h8 r₁))
      (Set.range (negLowPair n hn16 h8 r₂)) := by
    rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    have hv := congrArg Fin.val (negRowOrder_injective n (by omega) (by omega) hj)
    dsimp only [negLowPair, negHighPair, Function.Embedding.coeFn_mk] at hv
    have hj2 : j₂.1 < 2 := j₂.isLt; omega
  have h11 : Disjoint (Set.range (posLowPair n hn16 h8 r₁))
      (Set.range (posLowPair n hn16 h8 r₂)) := by
    rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    have hv := congrArg Fin.val (posRowOrder_injective n (by omega) hj)
    dsimp only [posLowPair, Function.Embedding.coeFn_mk] at hv
    have hj1 : j₁.1 < 2 := j₁.isLt; have hj2 : j₂.1 < 2 := j₂.isLt; omega
  have h22 : Disjoint (Set.range (posHighPair n hn16 h8 r₁))
      (Set.range (posHighPair n hn16 h8 r₂)) := by
    rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    have hv := congrArg Fin.val (posRowOrder_injective n (by omega) hj)
    dsimp only [posHighPair, Function.Embedding.coeFn_mk] at hv
    have hj1 : j₁.1 < 2 := j₁.isLt; have hj2 : j₂.1 < 2 := j₂.isLt; omega
  have h33 : Disjoint (Set.range (negLowPair n hn16 h8 r₁))
      (Set.range (negLowPair n hn16 h8 r₂)) := by
    rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    have hv := congrArg Fin.val (negRowOrder_injective n (by omega) (by omega) hj)
    dsimp only [negLowPair, Function.Embedding.coeFn_mk] at hv
    have hj1 : j₁.1 < 2 := j₁.isLt; have hj2 : j₂.1 < 2 := j₂.isLt; omega
  have h44 : Disjoint (Set.range (negHighPair n hn16 h8 r₁))
      (Set.range (negHighPair n hn16 h8 r₂)) := by
    rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    have hv := congrArg Fin.val (negRowOrder_injective n (by omega) (by omega) hj)
    dsimp only [negHighPair, Function.Embedding.coeFn_mk] at hv
    have hj1 : j₁.1 < 2 := j₁.isLt; have hj2 : j₂.1 < 2 := j₂.isLt; omega
  have hpn : ∀ (s₁ s₂ : Fin (n / 8)) (f : Fin (n / 8) → Fin 2 ↪ Fin n)
      (g : Fin (n / 8) → Fin 2 ↪ Fin n),
      (∀ s j, ∃ i, f s j = posRowOrder n (by omega) i) →
      (∀ s j, ∃ i, g s j = negRowOrder n (by omega) (by omega) i) →
      Disjoint (Set.range (f s₁)) (Set.range (g s₂)) := by
    intro s₁ s₂ f g hf hg
    rw [Set.disjoint_left]; rintro _ ⟨j₁, rfl⟩ ⟨j₂, hj⟩
    obtain ⟨i₁, hi₁⟩ := hf s₁ j₁; obtain ⟨i₂, hi₂⟩ := hg s₂ j₂
    exact posRowOrder_ne_negRowOrder n (by omega) (by omega) i₁ i₂
      (hi₁.symm.trans (hj.symm.trans hi₂))
  have hpn13 := hpn r₁ r₂ (posLowPair n hn16 h8) (negLowPair n hn16 h8)
    (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)
  have hpn14 := hpn r₁ r₂ (posLowPair n hn16 h8) (negHighPair n hn16 h8)
    (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)
  have hpn23 := hpn r₁ r₂ (posHighPair n hn16 h8) (negLowPair n hn16 h8)
    (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)
  have hpn24 := hpn r₁ r₂ (posHighPair n hn16 h8) (negHighPair n hn16 h8)
    (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)
  have hpn31 := (hpn r₂ r₁ (posLowPair n hn16 h8) (negLowPair n hn16 h8)
    (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)).symm
  have hpn32 := (hpn r₂ r₁ (posHighPair n hn16 h8) (negLowPair n hn16 h8)
    (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)).symm
  have hpn41 := (hpn r₂ r₁ (posLowPair n hn16 h8) (negHighPair n hn16 h8)
    (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)).symm
  have hpn42 := (hpn r₂ r₁ (posHighPair n hn16 h8) (negHighPair n hn16 h8)
    (fun _ _ ↦ ⟨_, rfl⟩) (fun _ _ ↦ ⟨_, rfl⟩)).symm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB₁ hB₂
  rcases hB₁ with rfl | rfl | rfl | rfl <;> rcases hB₂ with rfl | rfl | rfl | rfl
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h11)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h12)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl hpn13)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl hpn14)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h21)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h22)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl hpn23)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl hpn24)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl hpn31)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl hpn32)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h33)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h34)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl hpn41)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl hpn42)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h43)
  · exact disjointCells_embedBlock _ _ _ _ _ _ (Or.inl h44)

private lemma disjointCells_heffterSubstB_mod0QuadBlocks {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (r : Fin (n / 8)) {B : Fin n → Fin n → Option ℤ} (hB : B ∈ mod0QuadBlocks n hn16 h8 r) :
    DisjointCells (heffterSubstB n (by omega) (by omega)) B := by
  have hv : NeZero n := ⟨by omega⟩
  have hdiags : ∀ r' c' z, heffterSubstB n (by omega) (by omega) r' c' = some z →
      c' - r' ∈ ({0, 1, -1} : Finset (Fin n)) := fun r' c' z hz ↦
    heffterSubstB_mem_diags (Option.isSome_iff_exists.mpr ⟨z, hz⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl | rfl | rfl
  · refine disjointCells_of_off_diags_embedBlock hdiags _ _ _ fun i j ↦ ?_
    have hi : i.1 < 2 := i.isLt; have hj : j.1 < 2 := j.isLt
    dsimp only [posLowPair, posHighPair, Function.Embedding.coeFn_mk]
    refine @posRowOrder_off_three_diags n hv (by omega) hn16 (by omega)
      ⟨2 * r.1 + i.1, by omega⟩ ⟨2 * r.1 + j.1, by omega⟩ ?_
    dsimp only; exact abs_le.mpr ⟨by omega, by omega⟩
  · refine disjointCells_of_off_diags_embedBlock hdiags _ _ _ fun i j ↦ ?_
    have hi : i.1 < 2 := i.isLt; have hj : j.1 < 2 := j.isLt
    dsimp only [posLowPair, posHighPair, Function.Embedding.coeFn_mk]
    refine @posRowOrder_off_three_diags_symm n hv (by omega) hn16 (by omega)
      ⟨2 * r.1 + j.1, by omega⟩ ⟨2 * r.1 + i.1, by omega⟩ ?_
    dsimp only; exact abs_le.mpr ⟨by omega, by omega⟩
  · refine disjointCells_of_off_diags_embedBlock hdiags _ _ _ fun i j ↦ ?_
    have hi : i.1 < 2 := i.isLt; have hj : j.1 < 2 := j.isLt
    dsimp only [negLowPair, negHighPair, Function.Embedding.coeFn_mk]
    refine @negRowOrder_off_three_diags n hv (by omega) hn16 (by omega)
      ⟨2 * r.1 + i.1, by omega⟩ ⟨2 * r.1 + j.1, by omega⟩ ?_
    dsimp only; exact abs_le.mpr ⟨by omega, by omega⟩
  · refine disjointCells_of_off_diags_embedBlock hdiags _ _ _ fun i j ↦ ?_
    have hi : i.1 < 2 := i.isLt; have hj : j.1 < 2 := j.isLt
    dsimp only [negLowPair, negHighPair, Function.Embedding.coeFn_mk]
    refine @negRowOrder_off_three_diags_symm n hv (by omega) hn16 (by omega)
      ⟨2 * r.1 + j.1, by omega⟩ ⟨2 * r.1 + i.1, by omega⟩ ?_
    dsimp only; exact abs_le.mpr ⟨by omega, by omega⟩

private lemma pairwise_heffter5Mod0_list {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) :
    (heffterSubstB n (by omega) (by omega) :: heffter5Mod0Blocks n hn16 h8).Pairwise
      DisjointCells := by
  rw [List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro B hB
    obtain ⟨r, -, hBr⟩ := List.mem_flatMap.mp hB
    exact disjointCells_heffterSubstB_mod0QuadBlocks hn16 h8 r hBr
  · rw [heffter5Mod0Blocks, List.pairwise_flatMap]
    refine ⟨fun r _ ↦ mod0QuadBlocks_pairwise hn16 h8 r, ?_⟩
    exact (List.nodup_finRange (n / 8)).imp fun {r₁ r₂} hne _ hB₁ _ hB₂ ↦
      mod0QuadBlocks_disjoint_of_ne hn16 h8 hne hB₁ hB₂

private lemma sum_finRange_ite_eq {M : Type*} [AddCommMonoid M] {m : ℕ} (k : Fin m) (v : M) :
    ((List.finRange m).map fun r : Fin m ↦ if r = k then v else 0).sum = v := by
  have hmem : k ∈ List.finRange m := List.mem_finRange k
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  rw [hl] at hnd ⊢
  have hnot1 : ∀ r ∈ l₁, r ≠ k := fun r hr heq ↦
    (List.nodup_append.mp hnd).2.2 r hr k List.mem_cons_self heq
  have hnot2 : ∀ r ∈ l₂, r ≠ k := fun r hr heq ↦
    (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (heq ▸ hr)
  simp only [List.map_append, List.map_cons, ↓reduceIte, List.sum_append, List.sum_cons]
  have hs1 : (l₁.map fun r ↦ if r = k then v else 0).sum = 0 :=
    List.sum_eq_zero fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      simp [hnot1 r hr]
  have hs2 : (l₂.map fun r ↦ if r = k then v else 0).sum = 0 :=
    List.sum_eq_zero fun x hx ↦ by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      simp [hnot2 r hr]
  rw [hs1, hs2, zero_add, add_zero]

private lemma sum_flatMap_eq_sum_map {M : Type*} [AddCommMonoid M] {α β : Type*}
    (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a ↦ ((g a).map f).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma rowCount_embedBlock_two {n : ℕ} (rows cols : Fin 2 ↪ Fin n)
    {blk : Fin 2 → Fin 2 → Option ℤ} (hblk : ∀ j, rowCount blk j = 2) (x : Fin n) :
    rowCount (embedBlock rows cols blk) x = if x ∈ Set.range rows then 2 else 0 := by
  by_cases hx : x ∈ Set.range rows
  · obtain ⟨j, rfl⟩ := hx
    rw [rowCount_embedBlock_apply, hblk j, ite_eq_left_iff.mpr (fun h ↦ (h ⟨j, rfl⟩).elim)]
  · rw [rowCount_embedBlock_of_notMem _ _ _ hx, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]

private lemma colCount_embedBlock_two {n : ℕ} (rows cols : Fin 2 ↪ Fin n)
    {blk : Fin 2 → Fin 2 → Option ℤ} (hblk : ∀ j, colCount blk j = 2) (x : Fin n) :
    colCount (embedBlock rows cols blk) x = if x ∈ Set.range cols then 2 else 0 := by
  by_cases hx : x ∈ Set.range cols
  · obtain ⟨j, rfl⟩ := hx
    rw [colCount_embedBlock_apply, hblk j, ite_eq_left_iff.mpr (fun h ↦ (h ⟨j, rfl⟩).elim)]
  · rw [colCount_embedBlock_of_notMem _ _ _ hx, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]

private lemma rowCount_quad_pos {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8))
    (i : Fin (n / 2)) :
    ((mod0QuadBlocks n hn16 h8 r).map fun B ↦ rowCount B (posRowOrder n (by omega) i)).sum =
      if hlt : i.1 < n / 4 then if r = ⟨i.1 / 2, by omega⟩ then 2 else 0
      else if r = ⟨(i.1 - n / 4) / 2, by omega⟩ then 2 else 0 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  dsimp only [mod0QuadBlocks]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [rowCount_embedBlock_two _ _ (fun _ ↦ by simp),
    rowCount_embedBlock_two _ _ (fun _ ↦ by simp),
    rowCount_embedBlock_two _ _ (fun _ ↦ by simp),
    rowCount_embedBlock_two _ _ (fun _ ↦ by simp)]
  simp only [negLowPair_notMem_pos hn16 h8 r i, negHighPair_notMem_pos hn16 h8 r i,
    ↓reduceIte, add_zero]
  by_cases hlt : i.1 < n / 4
  · have h1 : posRowOrder n (by omega) i ∈ Set.range (posLowPair n hn16 h8 r) ↔
        r = ⟨i.1 / 2, by omega⟩ := by
      rw [mem_range_posLowPair_iff, Fin.ext_iff]; dsimp only; omega
    have h2 : posRowOrder n (by omega) i ∉ Set.range (posHighPair n hn16 h8 r) := by
      rw [mem_range_posHighPair_iff]; omega
    simp [hlt, h1, h2]
  · have h1 : posRowOrder n (by omega) i ∉ Set.range (posLowPair n hn16 h8 r) := by
      rw [mem_range_posLowPair_iff]; omega
    have h2 : posRowOrder n (by omega) i ∈ Set.range (posHighPair n hn16 h8 r) ↔
        r = ⟨(i.1 - n / 4) / 2, by omega⟩ := by
      rw [mem_range_posHighPair_iff, Fin.ext_iff]; dsimp only; omega
    simp [hlt, h1, h2]

private lemma rowCount_quad_neg {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8))
    (i : Fin (n / 2)) :
    ((mod0QuadBlocks n hn16 h8 r).map fun B ↦
        rowCount B (negRowOrder n (by omega) (by omega) i)).sum =
      if hlt : i.1 < n / 4 then if r = ⟨i.1 / 2, by omega⟩ then 2 else 0
      else if r = ⟨(i.1 - n / 4) / 2, by omega⟩ then 2 else 0 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  dsimp only [mod0QuadBlocks]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [rowCount_embedBlock_two _ _ (fun _ ↦ by simp),
    rowCount_embedBlock_two _ _ (fun _ ↦ by simp),
    rowCount_embedBlock_two _ _ (fun _ ↦ by simp),
    rowCount_embedBlock_two _ _ (fun _ ↦ by simp)]
  simp only [posLowPair_notMem_neg hn16 h8 r i, posHighPair_notMem_neg hn16 h8 r i,
    ↓reduceIte, zero_add]
  by_cases hlt : i.1 < n / 4
  · have h3 : negRowOrder n (by omega) (by omega) i ∈ Set.range (negLowPair n hn16 h8 r) ↔
        r = ⟨i.1 / 2, by omega⟩ := by
      rw [mem_range_negLowPair_iff, Fin.ext_iff]; dsimp only; omega
    have h4 : negRowOrder n (by omega) (by omega) i ∉ Set.range (negHighPair n hn16 h8 r) := by
      rw [mem_range_negHighPair_iff]; omega
    simp [hlt, h3, h4]
  · have h3 : negRowOrder n (by omega) (by omega) i ∉ Set.range (negLowPair n hn16 h8 r) := by
      rw [mem_range_negLowPair_iff]; omega
    have h4 : negRowOrder n (by omega) (by omega) i ∈ Set.range (negHighPair n hn16 h8 r) ↔
        r = ⟨(i.1 - n / 4) / 2, by omega⟩ := by
      rw [mem_range_negHighPair_iff, Fin.ext_iff]; dsimp only; omega
    simp [hlt, h3, h4]

private lemma colCount_quad_pos {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8))
    (i : Fin (n / 2)) :
    ((mod0QuadBlocks n hn16 h8 r).map fun B ↦ colCount B (posRowOrder n (by omega) i)).sum =
      if hlt : i.1 < n / 4 then if r = ⟨i.1 / 2, by omega⟩ then 2 else 0
      else if r = ⟨(i.1 - n / 4) / 2, by omega⟩ then 2 else 0 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  dsimp only [mod0QuadBlocks]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [colCount_embedBlock_two _ _ (fun _ ↦ by simp),
    colCount_embedBlock_two _ _ (fun _ ↦ by simp),
    colCount_embedBlock_two _ _ (fun _ ↦ by simp),
    colCount_embedBlock_two _ _ (fun _ ↦ by simp)]
  simp only [negHighPair_notMem_pos hn16 h8 r i, negLowPair_notMem_pos hn16 h8 r i,
    ↓reduceIte, add_zero]
  by_cases hlt : i.1 < n / 4
  · have h1 : posRowOrder n (by omega) i ∉ Set.range (posHighPair n hn16 h8 r) := by
      rw [mem_range_posHighPair_iff]; omega
    have h2 : posRowOrder n (by omega) i ∈ Set.range (posLowPair n hn16 h8 r) ↔
        r = ⟨i.1 / 2, by omega⟩ := by
      rw [mem_range_posLowPair_iff, Fin.ext_iff]; dsimp only; omega
    simp [hlt, h1, h2]
  · have h1 : posRowOrder n (by omega) i ∈ Set.range (posHighPair n hn16 h8 r) ↔
        r = ⟨(i.1 - n / 4) / 2, by omega⟩ := by
      rw [mem_range_posHighPair_iff, Fin.ext_iff]; dsimp only; omega
    have h2 : posRowOrder n (by omega) i ∉ Set.range (posLowPair n hn16 h8 r) := by
      rw [mem_range_posLowPair_iff]; omega
    simp [hlt, h1, h2]

private lemma colCount_quad_neg {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8))
    (i : Fin (n / 2)) :
    ((mod0QuadBlocks n hn16 h8 r).map fun B ↦
        colCount B (negRowOrder n (by omega) (by omega) i)).sum =
      if hlt : i.1 < n / 4 then if r = ⟨i.1 / 2, by omega⟩ then 2 else 0
      else if r = ⟨(i.1 - n / 4) / 2, by omega⟩ then 2 else 0 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  dsimp only [mod0QuadBlocks]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [colCount_embedBlock_two _ _ (fun _ ↦ by simp),
    colCount_embedBlock_two _ _ (fun _ ↦ by simp),
    colCount_embedBlock_two _ _ (fun _ ↦ by simp),
    colCount_embedBlock_two _ _ (fun _ ↦ by simp)]
  simp only [posHighPair_notMem_neg hn16 h8 r i, posLowPair_notMem_neg hn16 h8 r i,
    ↓reduceIte, zero_add]
  by_cases hlt : i.1 < n / 4
  · have h3 : negRowOrder n (by omega) (by omega) i ∉ Set.range (negHighPair n hn16 h8 r) := by
      rw [mem_range_negHighPair_iff]; omega
    have h4 : negRowOrder n (by omega) (by omega) i ∈ Set.range (negLowPair n hn16 h8 r) ↔
        r = ⟨i.1 / 2, by omega⟩ := by
      rw [mem_range_negLowPair_iff, Fin.ext_iff]; dsimp only; omega
    simp [hlt, h3, h4]
  · have h3 : negRowOrder n (by omega) (by omega) i ∈ Set.range (negHighPair n hn16 h8 r) ↔
        r = ⟨(i.1 - n / 4) / 2, by omega⟩ := by
      rw [mem_range_negHighPair_iff, Fin.ext_iff]; dsimp only; omega
    have h4 : negRowOrder n (by omega) (by omega) i ∉ Set.range (negLowPair n hn16 h8 r) := by
      rw [mem_range_negLowPair_iff]; omega
    simp [hlt, h3, h4]

private lemma rowCount_heffter5Mod0 {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (x : Fin n) :
    rowCount (heffter5Mod0 n hn16 h8) x = 5 := by
  rw [heffter5Mod0, rowCount_overlayList (pairwise_heffter5Mod0_list hn16 h8), List.map_cons,
    List.sum_cons, rowCount_heffterSubstB, heffter5Mod0Blocks, sum_flatMap_eq_sum_map]
  rcases forall_fin_eq_posRowOrder_or_negRowOrder n (by omega) (by omega) x with
    ⟨i, rfl, -⟩ | ⟨i, rfl, -⟩
  · simp only [rowCount_quad_pos hn16 h8 _ i]
    by_cases hlt : i.1 < n / 4 <;> simp [hlt, sum_finRange_ite_eq]
  · simp only [rowCount_quad_neg hn16 h8 _ i]
    by_cases hlt : i.1 < n / 4 <;> simp [hlt, sum_finRange_ite_eq]

private lemma colCount_heffter5Mod0 {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (x : Fin n) :
    colCount (heffter5Mod0 n hn16 h8) x = 5 := by
  rw [heffter5Mod0, colCount_overlayList (pairwise_heffter5Mod0_list hn16 h8), List.map_cons,
    List.sum_cons, colCount_heffterSubstB, heffter5Mod0Blocks, sum_flatMap_eq_sum_map]
  rcases forall_fin_eq_posRowOrder_or_negRowOrder n (by omega) (by omega) x with
    ⟨i, rfl, -⟩ | ⟨i, rfl, -⟩
  · simp only [colCount_quad_pos hn16 h8 _ i]
    by_cases hlt : i.1 < n / 4 <;> simp [hlt, sum_finRange_ite_eq]
  · simp only [colCount_quad_neg hn16 h8 _ i]
    by_cases hlt : i.1 < n / 4 <;> simp [hlt, sum_finRange_ite_eq]

private lemma rowSum_qBlock_fin2 (n a : ℕ) (j : Fin 2) :
    rowSum (qBlock n a) j = if j.1 % 2 = 0 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1 := by
  fin_cases j <;> simp

private lemma rowSum_quad_pos {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8))
    (i : Fin (n / 2)) :
    ((mod0QuadBlocks n hn16 h8 r).map fun B ↦ rowSum B (posRowOrder n (by omega) i)).sum =
      if hlt : i.1 < n / 4 then
        if r = ⟨i.1 / 2, by omega⟩ then
          -(if i.1 % 2 = 0 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1)
        else 0
      else if r = ⟨(i.1 - n / 4) / 2, by omega⟩ then -(4 * (n : ℤ) + 2) else 0 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  dsimp only [mod0QuadBlocks]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [rowSum_embedBlock_of_notMem _ _ _ (negLowPair_notMem_pos hn16 h8 r i),
    rowSum_embedBlock_of_notMem _ _ _ (negHighPair_notMem_pos hn16 h8 r i)]
  by_cases hlt : i.1 < n / 4
  · have hmem1 : posRowOrder n (by omega) i ∈ Set.range (posLowPair n hn16 h8 r) ↔
        r = ⟨i.1 / 2, by omega⟩ := by
      rw [mem_range_posLowPair_iff, Fin.ext_iff]; dsimp only; omega
    have hnot2 : posRowOrder n (by omega) i ∉ Set.range (posHighPair n hn16 h8 r) := by
      rw [mem_range_posHighPair_iff]; omega
    rw [rowSum_embedBlock_of_notMem (posHighPair n hn16 h8 r) (posLowPair n hn16 h8 r) _ hnot2]
    simp only [hlt, ↓reduceDIte]
    by_cases hr : r = ⟨i.1 / 2, by omega⟩
    · obtain ⟨j, hj⟩ := hmem1.mpr hr
      have hv := congrArg Fin.val (posRowOrder_injective n (by omega) hj)
      dsimp only [posLowPair, Function.Embedding.coeFn_mk] at hv
      have hmod : j.1 % 2 = i.1 % 2 := by omega
      rw [← hj, rowSum_embedBlock_apply, rowSum_negArray, rowSum_qBlock_fin2, hmod,
        ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
      omega
    · rw [rowSum_embedBlock_of_notMem (posLowPair n hn16 h8 r) (posHighPair n hn16 h8 r) _
          (fun h ↦ hr (hmem1.mp h)), ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
      omega
  · have hnot1 : posRowOrder n (by omega) i ∉ Set.range (posLowPair n hn16 h8 r) := by
      rw [mem_range_posLowPair_iff]; omega
    have hmem2 : posRowOrder n (by omega) i ∈ Set.range (posHighPair n hn16 h8 r) ↔
        r = ⟨(i.1 - n / 4) / 2, by omega⟩ := by
      rw [mem_range_posHighPair_iff, Fin.ext_iff]; dsimp only; omega
    rw [rowSum_embedBlock_of_notMem (posLowPair n hn16 h8 r) (posHighPair n hn16 h8 r) _ hnot1]
    simp only [hlt, ↓reduceDIte]
    by_cases hr : r = ⟨(i.1 - n / 4) / 2, by omega⟩
    · obtain ⟨j, hj⟩ := hmem2.mpr hr
      rw [← hj, rowSum_embedBlock_apply, rowSum_negArray, rowSum_transposeArray,
        colSum_qBlock, ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
      omega
    · rw [rowSum_embedBlock_of_notMem (posHighPair n hn16 h8 r) (posLowPair n hn16 h8 r) _
          (fun h ↦ hr (hmem2.mp h)), ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
      omega

private lemma rowSum_quad_neg {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8))
    (i : Fin (n / 2)) :
    ((mod0QuadBlocks n hn16 h8 r).map fun B ↦
        rowSum B (negRowOrder n (by omega) (by omega) i)).sum =
      if hlt : i.1 < n / 4 then
        if r = ⟨i.1 / 2, by omega⟩ then
          if i.1 % 2 = 0 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1
        else 0
      else if r = ⟨(i.1 - n / 4) / 2, by omega⟩ then 4 * (n : ℤ) + 2 else 0 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  dsimp only [mod0QuadBlocks]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [rowSum_embedBlock_of_notMem _ _ _ (posLowPair_notMem_neg hn16 h8 r i),
    rowSum_embedBlock_of_notMem _ _ _ (posHighPair_notMem_neg hn16 h8 r i)]
  by_cases hlt : i.1 < n / 4
  · have hmem3 : negRowOrder n (by omega) (by omega) i ∈ Set.range (negLowPair n hn16 h8 r) ↔
        r = ⟨i.1 / 2, by omega⟩ := by
      rw [mem_range_negLowPair_iff, Fin.ext_iff]; dsimp only; omega
    have hnot4 : negRowOrder n (by omega) (by omega) i ∉ Set.range (negHighPair n hn16 h8 r) := by
      rw [mem_range_negHighPair_iff]; omega
    rw [rowSum_embedBlock_of_notMem (negHighPair n hn16 h8 r) (negLowPair n hn16 h8 r) _ hnot4]
    simp only [hlt, ↓reduceDIte]
    by_cases hr : r = ⟨i.1 / 2, by omega⟩
    · obtain ⟨j, hj⟩ := hmem3.mpr hr
      have hv := congrArg Fin.val (negRowOrder_injective n (by omega) (by omega) hj)
      dsimp only [negLowPair, Function.Embedding.coeFn_mk] at hv
      have hmod : j.1 % 2 = i.1 % 2 := by omega
      rw [← hj, rowSum_embedBlock_apply, rowSum_qBlock_fin2, hmod,
        ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
      omega
    · rw [rowSum_embedBlock_of_notMem (negLowPair n hn16 h8 r) (negHighPair n hn16 h8 r) _
          (fun h ↦ hr (hmem3.mp h)), ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
      omega
  · have hnot3 : negRowOrder n (by omega) (by omega) i ∉ Set.range (negLowPair n hn16 h8 r) := by
      rw [mem_range_negLowPair_iff]; omega
    have hmem4 : negRowOrder n (by omega) (by omega) i ∈ Set.range (negHighPair n hn16 h8 r) ↔
        r = ⟨(i.1 - n / 4) / 2, by omega⟩ := by
      rw [mem_range_negHighPair_iff, Fin.ext_iff]; dsimp only; omega
    rw [rowSum_embedBlock_of_notMem (negLowPair n hn16 h8 r) (negHighPair n hn16 h8 r) _ hnot3]
    simp only [hlt, ↓reduceDIte]
    by_cases hr : r = ⟨(i.1 - n / 4) / 2, by omega⟩
    · obtain ⟨j, hj⟩ := hmem4.mpr hr
      rw [← hj, rowSum_embedBlock_apply, rowSum_transposeArray, colSum_qBlock,
        ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
      omega
    · rw [rowSum_embedBlock_of_notMem (negHighPair n hn16 h8 r) (negLowPair n hn16 h8 r) _
          (fun h ↦ hr (hmem4.mp h)), ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
      omega

private lemma colSum_quad_pos {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8))
    (i : Fin (n / 2)) :
    ((mod0QuadBlocks n hn16 h8 r).map fun B ↦ colSum B (posRowOrder n (by omega) i)).sum =
      if hlt : i.1 < n / 4 then
        if r = ⟨i.1 / 2, by omega⟩ then
          -(if i.1 % 2 = 0 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1)
        else 0
      else if r = ⟨(i.1 - n / 4) / 2, by omega⟩ then -(4 * (n : ℤ) + 2) else 0 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  dsimp only [mod0QuadBlocks]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [colSum_embedBlock_of_notMem _ _ _ (negHighPair_notMem_pos hn16 h8 r i),
    colSum_embedBlock_of_notMem _ _ _ (negLowPair_notMem_pos hn16 h8 r i)]
  by_cases hlt : i.1 < n / 4
  · have hnot1 : posRowOrder n (by omega) i ∉ Set.range (posHighPair n hn16 h8 r) := by
      rw [mem_range_posHighPair_iff]; omega
    have hmem2 : posRowOrder n (by omega) i ∈ Set.range (posLowPair n hn16 h8 r) ↔
        r = ⟨i.1 / 2, by omega⟩ := by
      rw [mem_range_posLowPair_iff, Fin.ext_iff]; dsimp only; omega
    rw [colSum_embedBlock_of_notMem (posLowPair n hn16 h8 r) (posHighPair n hn16 h8 r) _ hnot1]
    simp only [hlt, ↓reduceDIte]
    by_cases hr : r = ⟨i.1 / 2, by omega⟩
    · obtain ⟨j, hj⟩ := hmem2.mpr hr
      have hv := congrArg Fin.val (posRowOrder_injective n (by omega) hj)
      dsimp only [posLowPair, Function.Embedding.coeFn_mk] at hv
      have hmod : j.1 % 2 = i.1 % 2 := by omega
      rw [← hj, colSum_embedBlock_apply, colSum_negArray, colSum_transposeArray,
        rowSum_qBlock_fin2, hmod, ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
      omega
    · rw [colSum_embedBlock_of_notMem (posHighPair n hn16 h8 r) (posLowPair n hn16 h8 r) _
          (fun h ↦ hr (hmem2.mp h)), ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
      omega
  · have hmem1 : posRowOrder n (by omega) i ∈ Set.range (posHighPair n hn16 h8 r) ↔
        r = ⟨(i.1 - n / 4) / 2, by omega⟩ := by
      rw [mem_range_posHighPair_iff, Fin.ext_iff]; dsimp only; omega
    have hnot2 : posRowOrder n (by omega) i ∉ Set.range (posLowPair n hn16 h8 r) := by
      rw [mem_range_posLowPair_iff]; omega
    rw [colSum_embedBlock_of_notMem (posHighPair n hn16 h8 r) (posLowPair n hn16 h8 r) _ hnot2]
    simp only [hlt, ↓reduceDIte]
    by_cases hr : r = ⟨(i.1 - n / 4) / 2, by omega⟩
    · obtain ⟨j, hj⟩ := hmem1.mpr hr
      rw [← hj, colSum_embedBlock_apply, colSum_negArray, colSum_qBlock,
        ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
      omega
    · rw [colSum_embedBlock_of_notMem (posLowPair n hn16 h8 r) (posHighPair n hn16 h8 r) _
          (fun h ↦ hr (hmem1.mp h)), ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
      omega

private lemma colSum_quad_neg {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (r : Fin (n / 8))
    (i : Fin (n / 2)) :
    ((mod0QuadBlocks n hn16 h8 r).map fun B ↦
        colSum B (negRowOrder n (by omega) (by omega) i)).sum =
      if hlt : i.1 < n / 4 then
        if r = ⟨i.1 / 2, by omega⟩ then
          if i.1 % 2 = 0 then 4 * (n : ℤ) + 3 else 4 * (n : ℤ) + 1
        else 0
      else if r = ⟨(i.1 - n / 4) / 2, by omega⟩ then 4 * (n : ℤ) + 2 else 0 := by
  have hn8 : n / 4 = 2 * (n / 8) := by omega
  dsimp only [mod0QuadBlocks]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [colSum_embedBlock_of_notMem _ _ _ (posHighPair_notMem_neg hn16 h8 r i),
    colSum_embedBlock_of_notMem _ _ _ (posLowPair_notMem_neg hn16 h8 r i)]
  by_cases hlt : i.1 < n / 4
  · have hnot3 : negRowOrder n (by omega) (by omega) i ∉ Set.range (negHighPair n hn16 h8 r) := by
      rw [mem_range_negHighPair_iff]; omega
    have hmem4 : negRowOrder n (by omega) (by omega) i ∈ Set.range (negLowPair n hn16 h8 r) ↔
        r = ⟨i.1 / 2, by omega⟩ := by
      rw [mem_range_negLowPair_iff, Fin.ext_iff]; dsimp only; omega
    rw [colSum_embedBlock_of_notMem (negLowPair n hn16 h8 r) (negHighPair n hn16 h8 r) _ hnot3]
    simp only [hlt, ↓reduceDIte]
    by_cases hr : r = ⟨i.1 / 2, by omega⟩
    · obtain ⟨j, hj⟩ := hmem4.mpr hr
      have hv := congrArg Fin.val (negRowOrder_injective n (by omega) (by omega) hj)
      dsimp only [negLowPair, Function.Embedding.coeFn_mk] at hv
      have hmod : j.1 % 2 = i.1 % 2 := by omega
      rw [← hj, colSum_embedBlock_apply, colSum_transposeArray, rowSum_qBlock_fin2, hmod,
        ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
      omega
    · rw [colSum_embedBlock_of_notMem (negHighPair n hn16 h8 r) (negLowPair n hn16 h8 r) _
          (fun h ↦ hr (hmem4.mp h)), ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
      omega
  · have hmem3 : negRowOrder n (by omega) (by omega) i ∈ Set.range (negHighPair n hn16 h8 r) ↔
        r = ⟨(i.1 - n / 4) / 2, by omega⟩ := by
      rw [mem_range_negHighPair_iff, Fin.ext_iff]; dsimp only; omega
    have hnot4 : negRowOrder n (by omega) (by omega) i ∉ Set.range (negLowPair n hn16 h8 r) := by
      rw [mem_range_negLowPair_iff]; omega
    rw [colSum_embedBlock_of_notMem (negHighPair n hn16 h8 r) (negLowPair n hn16 h8 r) _ hnot4]
    simp only [hlt, ↓reduceDIte]
    by_cases hr : r = ⟨(i.1 - n / 4) / 2, by omega⟩
    · obtain ⟨j, hj⟩ := hmem3.mpr hr
      rw [← hj, colSum_embedBlock_apply, colSum_qBlock,
        ite_eq_left_iff.mpr (fun h ↦ (h hr).elim)]
      omega
    · rw [colSum_embedBlock_of_notMem (negLowPair n hn16 h8 r) (negHighPair n hn16 h8 r) _
          (fun h ↦ hr (hmem3.mp h)), ite_eq_right_iff.mpr (fun h ↦ (hr h).elim)]
      omega

private lemma rowSum_heffter5Mod0 {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (x : Fin n) :
    rowSum (heffter5Mod0 n hn16 h8) x = 0 := by
  rw [heffter5Mod0, rowSum_overlayList (pairwise_heffter5Mod0_list hn16 h8), List.map_cons,
    List.sum_cons, heffter5Mod0Blocks, sum_flatMap_eq_sum_map]
  rcases forall_fin_eq_posRowOrder_or_negRowOrder n (by omega) (by omega) x with
    ⟨i, rfl, -⟩ | ⟨i, rfl, -⟩
  · rw [rowSum_heffterSubstB_pos_mod8 (by omega) (by omega) h8 i]
    simp only [rowSum_quad_pos hn16 h8 _ i]
    by_cases hlt : i.1 < n / 4
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, sum_finRange_ite_eq]; omega
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, sum_finRange_ite_eq]; omega
  · rw [rowSum_heffterSubstB_neg_mod8 (by omega) (by omega) h8 i]
    simp only [rowSum_quad_neg hn16 h8 _ i]
    by_cases hlt : i.1 < n / 4
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, sum_finRange_ite_eq]; omega
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, sum_finRange_ite_eq]; omega

private lemma colSum_heffter5Mod0 {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) (x : Fin n) :
    colSum (heffter5Mod0 n hn16 h8) x = 0 := by
  rw [heffter5Mod0, colSum_overlayList (pairwise_heffter5Mod0_list hn16 h8), List.map_cons,
    List.sum_cons, heffter5Mod0Blocks, sum_flatMap_eq_sum_map]
  rcases forall_fin_eq_posRowOrder_or_negRowOrder n (by omega) (by omega) x with
    ⟨i, rfl, -⟩ | ⟨i, rfl, -⟩
  · rw [colSum_heffterSubstB_pos_mod8 (by omega) (by omega) h8 i]
    simp only [colSum_quad_pos hn16 h8 _ i]
    by_cases hlt : i.1 < n / 4
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, sum_finRange_ite_eq]; omega
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, sum_finRange_ite_eq]; omega
  · rw [colSum_heffterSubstB_neg_mod8 (by omega) (by omega) h8 i]
    simp only [colSum_quad_neg hn16 h8 _ i]
    by_cases hlt : i.1 < n / 4
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, sum_finRange_ite_eq]; omega
    · simp only [hlt, ↓reduceIte, ↓reduceDIte, sum_finRange_ite_eq]; omega

private lemma heffter5Mod0_ne_zero {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    (i j : Fin n) (z : ℤ) (hz : heffter5Mod0 n hn16 h8 i j = some z) : z ≠ 0 := by
  obtain ⟨B, hBL, hBij⟩ := overlayList_eq_some_iff hz
  simp only [List.mem_cons] at hBL
  rcases hBL with rfl | hB
  · exact heffterSubstB_ne_zero hBij
  · obtain ⟨r, -, hBr⟩ := List.mem_flatMap.mp hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hBr
    rcases hBr with rfl | rfl | rfl | rfl
    · refine embedBlock_ne_zero _ _ (fun a b w hw ↦ ?_) hBij
      simp only [negArray_apply, Option.map_eq_some_iff] at hw
      rcases hw with ⟨u, hu, rfl⟩
      exact neg_ne_zero.mpr (qBlock_ne_zero (by omega) (by omega) hu)
    · refine embedBlock_ne_zero _ _ (fun a b w hw ↦ ?_) hBij
      simp only [negArray_apply, transposeArray_apply, Option.map_eq_some_iff] at hw
      rcases hw with ⟨u, hu, rfl⟩
      exact neg_ne_zero.mpr (qBlock_ne_zero (by omega) (by omega) hu)
    · exact embedBlock_ne_zero _ _ (fun a b w hw ↦ qBlock_ne_zero (by omega) (by omega) hw) hBij
    · exact embedBlock_ne_zero _ _ (fun a b w hw ↦ qBlock_ne_zero (by omega) (by omega) hw) hBij

private lemma mem_supportFinset_heffter5Mod0Blocks_iff {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0)
    {m : ℕ} :
    (∃ B ∈ heffter5Mod0Blocks n hn16 h8, m ∈ supportFinset B) ↔
      m ∈ Finset.Icc 1 n ∪ Finset.Icc (3 * n + 2) (4 * n + 1) := by
  simp only [heffter5Mod0Blocks, List.mem_flatMap, List.mem_finRange, true_and,
    Finset.mem_union, Finset.mem_Icc]
  constructor
  · rintro ⟨B, ⟨r, hBr⟩, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hBr
    rcases hBr with rfl | rfl | rfl | rfl
    · simp only [supportFinset_embedBlock, supportFinset_negArray,
        supportFinset_qBlock (show (8 * r.1 + 1) + 1 ≤ 4 * n by omega),
        Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · simp only [supportFinset_embedBlock, supportFinset_negArray, supportFinset_transposeArray,
        supportFinset_qBlock (show (8 * r.1 + 3) + 1 ≤ 4 * n by omega),
        Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · simp only [supportFinset_embedBlock,
        supportFinset_qBlock (show (8 * r.1 + 5) + 1 ≤ 4 * n by omega),
        Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    · simp only [supportFinset_embedBlock, supportFinset_transposeArray,
        supportFinset_qBlock (show (8 * r.1 + 7) + 1 ≤ 4 * n by omega),
        Finset.mem_insert, Finset.mem_singleton] at hm
      omega
  · rintro (⟨hm1, hm2⟩ | ⟨hm1, hm2⟩)
    · let a := if m % 2 = 1 then m else m - 1
      have ha_lo : 1 ≤ a := by dsimp only [a]; split_ifs <;> omega
      have ha_hi : a ≤ n - 1 := by dsimp only [a]; split_ifs <;> omega
      have ha_odd : a % 2 = 1 := by dsimp only [a]; split_ifs <;> omega
      have hm_eq : m = a ∨ m = a + 1 := by dsimp only [a]; split_ifs <;> omega
      let r : Fin (n / 8) := ⟨a / 8, by omega⟩
      have ha_mod : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rcases ha_mod with h1 | h3 | h5 | h7
      · refine ⟨_, ⟨r, List.mem_cons_self⟩, ?_⟩
        simp only [supportFinset_embedBlock, supportFinset_negArray,
          supportFinset_qBlock (show (8 * r.1 + 1) + 1 ≤ 4 * n by omega),
          Finset.mem_insert, Finset.mem_singleton]
        dsimp only [r] at *; omega
      · refine ⟨_, ⟨r, List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_⟩
        simp only [supportFinset_embedBlock, supportFinset_negArray, supportFinset_transposeArray,
          supportFinset_qBlock (show (8 * r.1 + 3) + 1 ≤ 4 * n by omega),
          Finset.mem_insert, Finset.mem_singleton]
        dsimp only [r] at *; omega
      · refine ⟨_, ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩, ?_⟩
        simp only [supportFinset_embedBlock,
          supportFinset_qBlock (show (8 * r.1 + 5) + 1 ≤ 4 * n by omega),
          Finset.mem_insert, Finset.mem_singleton]
        dsimp only [r] at *; omega
      · refine ⟨_, ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))⟩, ?_⟩
        simp only [supportFinset_embedBlock, supportFinset_transposeArray,
          supportFinset_qBlock (show (8 * r.1 + 7) + 1 ≤ 4 * n by omega),
          Finset.mem_insert, Finset.mem_singleton]
        dsimp only [r] at *; omega
    · let d := 4 * n + 2 - m
      let a := if d % 2 = 1 then d else d - 1
      have ha_lo : 1 ≤ a := by dsimp only [a, d]; split_ifs <;> omega
      have ha_hi : a ≤ n - 1 := by dsimp only [a, d]; split_ifs <;> omega
      have ha_odd : a % 2 = 1 := by dsimp only [a, d]; split_ifs <;> omega
      have hm_eq : m = 4 * n + 1 - a ∨ m = 4 * n + 2 - a := by
        dsimp only [a, d]; split_ifs <;> omega
      let r : Fin (n / 8) := ⟨a / 8, by omega⟩
      have ha_mod : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
      rcases ha_mod with h1 | h3 | h5 | h7
      · refine ⟨_, ⟨r, List.mem_cons_self⟩, ?_⟩
        simp only [supportFinset_embedBlock, supportFinset_negArray,
          supportFinset_qBlock (show (8 * r.1 + 1) + 1 ≤ 4 * n by omega),
          Finset.mem_insert, Finset.mem_singleton]
        dsimp only [r] at *; omega
      · refine ⟨_, ⟨r, List.mem_cons_of_mem _ List.mem_cons_self⟩, ?_⟩
        simp only [supportFinset_embedBlock, supportFinset_negArray, supportFinset_transposeArray,
          supportFinset_qBlock (show (8 * r.1 + 3) + 1 ≤ 4 * n by omega),
          Finset.mem_insert, Finset.mem_singleton]
        dsimp only [r] at *; omega
      · refine ⟨_, ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩, ?_⟩
        simp only [supportFinset_embedBlock,
          supportFinset_qBlock (show (8 * r.1 + 5) + 1 ≤ 4 * n by omega),
          Finset.mem_insert, Finset.mem_singleton]
        dsimp only [r] at *; omega
      · refine ⟨_, ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))⟩, ?_⟩
        simp only [supportFinset_embedBlock, supportFinset_transposeArray,
          supportFinset_qBlock (show (8 * r.1 + 7) + 1 ≤ 4 * n by omega),
          Finset.mem_insert, Finset.mem_singleton]
        dsimp only [r] at *; omega

private lemma supportFinset_heffter5Mod0 {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) :
    supportFinset (heffter5Mod0 n hn16 h8) = allowedSupport n 5 5 := by
  have hstep : relativeStep n 5 5 = 2 * n + 1 := by
    rw [relativeStep_def, show 2 * n * 5 + 5 = 5 * (2 * n + 1) by omega,
      Nat.mul_div_right _ (by omega)]
  have hsubB : supportFinset (heffterSubstB n (by omega) (by omega)) =
      (Finset.Icc (n + 1) (3 * n + 1)).erase (2 * n + 1) ∪ Finset.Icc (4 * n + 3) (5 * n + 2) :=
    supportFinset_heffterSubstB n (by omega) (by omega)
  ext m
  rw [heffter5Mod0, mem_supportFinset_overlayList (pairwise_heffter5Mod0_list hn16 h8)]
  simp only [List.mem_cons, exists_eq_or_imp]
  rw [hsubB, mem_supportFinset_heffter5Mod0Blocks_iff hn16 h8, mem_allowedSupport, hstep]
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_Icc]
  constructor
  · rintro ((⟨hne, hlo, hhi⟩ | ⟨hlo, hhi⟩) | (⟨hlo, hhi⟩ | ⟨hlo, hhi⟩))
    · refine ⟨by omega, by omega, ?_⟩
      rintro ⟨q, rfl⟩
      rcases q with _ | _ | q
      · omega
      · omega
      · have hm := Nat.mul_le_mul_left (2 * n + 1) (show 2 ≤ q + 1 + 1 by omega); omega
    · refine ⟨by omega, by omega, ?_⟩
      rintro ⟨q, rfl⟩
      rcases q with _ | _ | _ | q
      · omega
      · omega
      · omega
      · have hm := Nat.mul_le_mul_left (2 * n + 1) (show 3 ≤ q + 1 + 1 + 1 by omega); omega
    · refine ⟨by omega, by omega, ?_⟩
      rintro ⟨q, rfl⟩
      rcases q with _ | q
      · omega
      · have hm := Nat.mul_le_mul_left (2 * n + 1) (show 1 ≤ q + 1 by omega); omega
    · refine ⟨by omega, by omega, ?_⟩
      rintro ⟨q, rfl⟩
      rcases q with _ | _ | q
      · omega
      · omega
      · have hm := Nat.mul_le_mul_left (2 * n + 1) (show 2 ≤ q + 1 + 1 by omega); omega
  · rintro ⟨hm1, hm2, hndvd⟩
    have hne1 : m ≠ 2 * n + 1 := fun heq ↦ hndvd ⟨1, by omega⟩
    have hne2 : m ≠ 4 * n + 2 := fun heq ↦ hndvd ⟨2, by omega⟩
    omega

/-- For every `n` with `16 ≤ n` and `n % 8 = 0`, `heffter5Mod0 n hn16 h8` satisfies the integer
relative Heffter array axioms `IsIntRelativeHeffterArrayInt n 5 5`. -/
theorem isIntRelativeHeffterArrayInt_heffter5Mod0 {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) :
    IsIntRelativeHeffterArrayInt n 5 5 (heffter5Mod0 n hn16 h8) := by
  rw [isIntRelativeHeffterArrayInt_iff]
  exact ⟨by omega, ⟨2 * n, by omega⟩, rowCount_heffter5Mod0 hn16 h8,
    colCount_heffter5Mod0 hn16 h8, heffter5Mod0_ne_zero hn16 h8,
    supportFinset_heffter5Mod0 hn16 h8, rowSum_heffter5Mod0 hn16 h8,
    colSum_heffter5Mod0 hn16 h8⟩

/-- Reducing `heffter5Mod0 n hn16 h8` modulo `2 * n * 5 + 5 = 10 * n + 5` yields an integer
relative Heffter array `H_5(n; 5)` over `ZMod (2 * n * 5 + 5)` for every `16 ≤ n` with
`n % 8 = 0`. -/
theorem isIntRelativeHeffterArray_heffter5Mod0 {n : ℕ} (hn16 : 16 ≤ n) (h8 : n % 8 = 0) :
    IsIntRelativeHeffterArray n 5 5 (ofIntArray (2 * n * 5 + 5) (heffter5Mod0 n hn16 h8)) :=
  (isIntRelativeHeffterArrayInt_heffter5Mod0 hn16 h8).toIsIntRelativeHeffterArray

/-- Bundled integer relative Heffter array `H_5(n; 5)` over `ZMod (10 * n + 5)` for `16 ≤ n` and
`n % 8 = 0`. -/
def heffter5Mod0Array (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) :
    IntRelativeHeffterArray n 5 5 :=
  IntRelativeHeffterArray.ofInt (heffter5Mod0 n hn16 h8)
    (isIntRelativeHeffterArrayInt_heffter5Mod0 hn16 h8)

lemma heffter5Mod0Array_def (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) :
    heffter5Mod0Array n hn16 h8 =
      IntRelativeHeffterArray.ofInt (heffter5Mod0 n hn16 h8)
        (isIntRelativeHeffterArrayInt_heffter5Mod0 hn16 h8) := rfl

@[simp] lemma heffter5Mod0Array_entries (n : ℕ) (hn16 : 16 ≤ n) (h8 : n % 8 = 0) :
    (heffter5Mod0Array n hn16 h8).entries =
      ofIntArray (2 * n * 5 + 5) (heffter5Mod0 n hn16 h8) := rfl

end Construction

/-! ### Explicit `16 × 16` integer relative Heffter array `H_5(16; 5)` -/

section OrderSixteen

/-- Subgroup generator step for `H_5(16; 5)` in `ZMod 165` is `33`. -/
theorem relativeStep_sixteen_five : relativeStep 16 5 5 = 33 := by
  rw [relativeStep_def]

/-- Forbidden subgroup `relativeSubgroup 16 5 5` in `ZMod 165` has cardinality `5`. -/
theorem card_relativeSubgroup_sixteen_five : Nat.card (relativeSubgroup 16 5 5) = 5 :=
  card_relativeSubgroup (by decide) (by decide)

/-- Explicit `16 × 16` partial integer array realizing `H_5(16; 5)` as the
`n = 16` specialization of `heffter5Mod0` with support `[1, 82] \ {33, 66}`. -/
def heffter5Order16Int : Fin 16 → Fin 16 → Option ℤ :=
  heffter5Mod0 16 (by decide) (by decide)

lemma heffter5Order16Int_def :
    heffter5Order16Int = heffter5Mod0 16 (by decide) (by decide) := rfl

/-- The `16 × 16` partial integer array `heffter5Order16Int` satisfies the integer relative Heffter
array axioms for parameters `(n, k, t) = (16, 5, 5)`. -/
theorem isIntRelativeHeffterArrayInt_heffter5Order16Int :
    IsIntRelativeHeffterArrayInt 16 5 5 heffter5Order16Int :=
  isIntRelativeHeffterArrayInt_heffter5Mod0 (by decide) (by decide)

/-- Reducing `heffter5Order16Int` modulo `165` yields an integer relative Heffter array
`H_5(16; 5)` over `ZMod 165`. -/
theorem isIntRelativeHeffterArray_heffter5Order16 :
    IsIntRelativeHeffterArray 16 5 5 (ofIntArray 165 heffter5Order16Int) :=
  isIntRelativeHeffterArrayInt_heffter5Order16Int.toIsIntRelativeHeffterArray

/-- Bundled integer relative Heffter array `H_5(16; 5)` over `ZMod 165`. -/
def heffter5Order16 : IntRelativeHeffterArray 16 5 5 :=
  IntRelativeHeffterArray.ofInt heffter5Order16Int isIntRelativeHeffterArrayInt_heffter5Order16Int

lemma heffter5Order16_def :
    heffter5Order16 =
      IntRelativeHeffterArray.ofInt heffter5Order16Int
        isIntRelativeHeffterArrayInt_heffter5Order16Int := rfl

@[simp] lemma heffter5Order16_entries :
    heffter5Order16.entries = ofIntArray 165 heffter5Order16Int := rfl

end OrderSixteen

end Papers.arxiv_2609_24399
