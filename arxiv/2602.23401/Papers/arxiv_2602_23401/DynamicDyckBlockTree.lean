module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.DynamicDyckTree

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-!
# Vertex-Bipartition Block-Pair Sparsification Tree (Regime 2: Geometry & Dynamic Updates)

This module implements the vertex-bipartition block-pair sparsification tree `BlockPairTree N`
used as Regime 2 in our unconditional formalization of Theorem 4.2 (`thm:dyn-dyck`,
`main.tex:550-571`). Direct and staged builders live in `DynamicDyckBlockBuild.lean`.

## Main definitions and results

- **Tree geometry (`treeDepth`, `numBlocks`, `blockWidth`, `levelWidth`)**: partitions `Fin N`
  into `B = 2^d ∈ [√N, 2√N]` blocks of width `s = ⌈N / B⌉`, proving `N ≤ B · s ≤ 3 · N`,
  `s² ≤ 9 · N`, and `B² ≤ 4 · N` for all `N ≥ 1`.
- **`BlockPairTree`**: stores canonical adjacency `adj`, per-level spanning forests
  `forest ℓ b₁ b₂` of size `≤ 2 · levelWidth N ℓ`, and the root component table `comp`.
- **`BlockPairTree.update` & `BlockPairTree.update_spec`**: handles any single-edge insertion or
  deletion on `Fin N` in `≤ 30 * N * (5 * α(6 * N) + 6)` worst-case steps while preserving exact
  connectivity `AdjConn`.
-/

namespace Papers.arxiv_2602_23401

public section

/-! ### Block-pair tree geometry and exact bounds -/

/-- Tree depth `d` chosen so `B = 2^d ∈ [√N, 2√N]` (with `d = 0, B = 1` for `N ≤ 3`). -/
@[expose] def treeDepth (N : ℕ) : ℕ :=
  if Nat.sqrt N ≤ 1 then 0 else Nat.log 2 (Nat.sqrt N) + 1

/-- Number of leaf blocks `B = 2^(treeDepth N)`. -/
@[expose] def numBlocks (N : ℕ) : ℕ := 2 ^ treeDepth N

/-- Leaf block width `s = max 1 ⌈N / B⌉`. -/
@[expose] def blockWidth (N : ℕ) : ℕ := max 1 ((N + numBlocks N - 1) / numBlocks N)

/-- Block width at tree level `ℓ ≤ treeDepth N`: `s · 2^(d - ℓ)`. -/
@[expose] def levelWidth (N ℓ : ℕ) : ℕ := blockWidth N * 2 ^ (treeDepth N - ℓ)

theorem numBlocks_pos (N : ℕ) : 0 < numBlocks N := Nat.two_pow_pos _

theorem blockWidth_pos (N : ℕ) : 0 < blockWidth N :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

theorem levelWidth_pos (N ℓ : ℕ) : 0 < levelWidth N ℓ :=
  Nat.mul_pos (blockWidth_pos N) (Nat.two_pow_pos _)

theorem levelWidth_zero (N : ℕ) : levelWidth N 0 = blockWidth N * numBlocks N := by
  simp [levelWidth, numBlocks]

theorem levelWidth_depth (N : ℕ) : levelWidth N (treeDepth N) = blockWidth N := by
  simp [levelWidth]

theorem levelWidth_succ (N ℓ : ℕ) (hℓ : ℓ < treeDepth N) :
    levelWidth N ℓ = 2 * levelWidth N (ℓ + 1) := by
  unfold levelWidth
  have hsub : treeDepth N - ℓ = (treeDepth N - (ℓ + 1)) + 1 := by omega
  rw [hsub, pow_succ, ← Nat.mul_assoc, Nat.mul_comm (blockWidth N * 2 ^ (treeDepth N - (ℓ + 1))) 2]

theorem levelWidth_le_zero (N ℓ : ℕ) : levelWidth N ℓ ≤ levelWidth N 0 := by
  unfold levelWidth
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))

theorem numBlocks_le_two_sqrt (N : ℕ) (hN : 0 < N) : numBlocks N ≤ 2 * Nat.sqrt N := by
  unfold numBlocks treeDepth
  split_ifs with hsq
  · have h1 : 1 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
    simp only [pow_zero]; omega
  · have hsq_pos : 0 < Nat.sqrt N := by omega
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

theorem numBlocks_sq_le (N : ℕ) (hN : 0 < N) : numBlocks N * numBlocks N ≤ 4 * N := by
  have h1 := numBlocks_le_two_sqrt N hN
  have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
  calc numBlocks N * numBlocks N
      ≤ (2 * Nat.sqrt N) * (2 * Nat.sqrt N) := Nat.mul_le_mul h1 h1
    _ = 4 * (Nat.sqrt N * Nat.sqrt N) := by
        rw [Nat.mul_assoc, Nat.mul_left_comm (Nat.sqrt N) 2 (Nat.sqrt N), ← Nat.mul_assoc]
    _ ≤ 4 * N := Nat.mul_le_mul_left 4 h2

theorem le_numBlocks_mul_blockWidth (N : ℕ) : N ≤ numBlocks N * blockWidth N := by
  by_cases hN : N = 0
  · subst hN; exact Nat.zero_le _
  · have hB : 0 < numBlocks N := numBlocks_pos N
    have hdiv : N ≤ numBlocks N * ((N + numBlocks N - 1) / numBlocks N) := by
      have hdm := Nat.div_add_mod (N + numBlocks N - 1) (numBlocks N)
      have hmod : (N + numBlocks N - 1) % numBlocks N < numBlocks N := Nat.mod_lt _ hB
      omega
    exact le_trans hdiv (Nat.mul_le_mul_left _ (le_max_right _ _))

theorem numBlocks_mul_blockWidth_le (N : ℕ) (hN : 0 < N) :
    numBlocks N * blockWidth N ≤ 3 * N := by
  have hB : 0 < numBlocks N := numBlocks_pos N
  have hq_pos : 1 ≤ (N + numBlocks N - 1) / numBlocks N :=
    (Nat.le_div_iff_mul_le hB).mpr (by omega)
  have hbw : blockWidth N = (N + numBlocks N - 1) / numBlocks N := max_eq_right hq_pos
  rw [hbw]
  have hle : numBlocks N * ((N + numBlocks N - 1) / numBlocks N) ≤ N + numBlocks N - 1 :=
    Nat.mul_div_le _ _
  have hB2 : numBlocks N ≤ 2 * N := by
    have h1 := numBlocks_le_two_sqrt N hN
    have h2 : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
    omega
  omega

theorem blockWidth_sq_le (N : ℕ) (hN : 0 < N) : blockWidth N * blockWidth N ≤ 9 * N := by
  unfold blockWidth
  by_cases hsq : Nat.sqrt N ≤ 1
  · have hN3 : N ≤ 3 := by
      by_contra h4
      have : 2 ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by omega)
      omega
    have hB1 : numBlocks N = 1 := by simp [numBlocks, treeDepth, hsq]
    rw [hB1]
    have hmax : max 1 ((N + 1 - 1) / 1) = N := by simp; omega
    rw [hmax]
    exact Nat.mul_le_mul_right N (by omega)
  · have hB : 0 < numBlocks N := numBlocks_pos N
    have hsq_lt_B : Nat.sqrt N < numBlocks N := by
      unfold numBlocks treeDepth
      simp only [hsq, ↓reduceIte]
      exact Nat.lt_pow_succ_log_self (by omega) (Nat.sqrt N)
    have hN_lt_BB : N < numBlocks N * numBlocks N := by
      have h1 : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
      have h2 : Nat.sqrt N + 1 ≤ numBlocks N := hsq_lt_B
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul h2 h2)
    have hq_le_B : (N + numBlocks N - 1) / numBlocks N ≤ numBlocks N := by
      rw [Nat.div_le_iff_le_mul_add_pred hB]
      omega
    have hmax_le : max 1 ((N + numBlocks N - 1) / numBlocks N) ≤ numBlocks N :=
      max_le hB hq_le_B
    exact le_trans (Nat.mul_le_mul hmax_le hmax_le)
      (le_trans (numBlocks_sq_le N hN) (by omega))

theorem levelWidth_le_three_mul (N ℓ : ℕ) (hN : 0 < N) : levelWidth N ℓ ≤ 3 * N := by
  calc levelWidth N ℓ ≤ levelWidth N 0 := levelWidth_le_zero N ℓ
    _ = blockWidth N * numBlocks N := levelWidth_zero N
    _ = numBlocks N * blockWidth N := Nat.mul_comm _ _
    _ ≤ 3 * N := numBlocks_mul_blockWidth_le N hN

/-- Geometric sum of block widths along a single root-to-leaf path `ℓ = 0 .. d - 1`:
`∑_{ℓ < d} levelWidth N ℓ ≤ 6 * N`. -/
theorem sum_levelWidth_lt_depth (N : ℕ) (hN : 0 < N) :
    (Finset.range (treeDepth N)).sum (fun ℓ ↦ levelWidth N ℓ) ≤ 6 * N := by
  have hpow : ∀ d : ℕ, (Finset.range d).sum (fun ℓ ↦ 2 ^ (d - ℓ)) + 2 = 2 * 2 ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have hshift : (Finset.range d).sum (fun ℓ ↦ 2 ^ (d + 1 - ℓ)) =
          2 * (Finset.range d).sum (fun ℓ ↦ 2 ^ (d - ℓ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        have hlt : ℓ < d := Finset.mem_range.mp hℓ
        have hsub : d + 1 - ℓ = (d - ℓ) + 1 := by omega
        rw [hsub, pow_succ, Nat.mul_comm]
      have hd1 : d + 1 - d = 1 := by omega
      rw [hshift, hd1, pow_one, pow_succ, Nat.mul_comm (2 ^ d) 2]
      omega
  have hsum : (Finset.range (treeDepth N)).sum (fun ℓ ↦ levelWidth N ℓ) =
      blockWidth N * (Finset.range (treeDepth N)).sum (fun ℓ ↦ 2 ^ (treeDepth N - ℓ)) := by
    rw [Finset.mul_sum]; rfl
  rw [hsum]
  have h1 : (Finset.range (treeDepth N)).sum (fun ℓ ↦ 2 ^ (treeDepth N - ℓ)) ≤
      2 * 2 ^ treeDepth N := by have := hpow (treeDepth N); omega
  have h2 := numBlocks_mul_blockWidth_le N hN
  calc blockWidth N * (Finset.range (treeDepth N)).sum (fun ℓ ↦ 2 ^ (treeDepth N - ℓ))
      ≤ blockWidth N * (2 * 2 ^ treeDepth N) := Nat.mul_le_mul_left _ h1
    _ = 2 * (numBlocks N * blockWidth N) := by
        unfold numBlocks; rw [← Nat.mul_assoc, Nat.mul_comm (blockWidth N) 2, Nat.mul_assoc,
          Nat.mul_comm (blockWidth N) (2 ^ treeDepth N)]
    _ ≤ 2 * (3 * N) := Nat.mul_le_mul_left 2 h2
    _ = 6 * N := by omega

/-- Sum of `4^ℓ · levelWidth N ℓ` over all internal levels `ℓ < d`: bounded by `3 * N * B`. -/
theorem sum_four_pow_mul_levelWidth (N : ℕ) (hN : 0 < N) :
    (Finset.range (treeDepth N)).sum (fun ℓ ↦ 4 ^ ℓ * levelWidth N ℓ) ≤
      3 * N * numBlocks N := by
  have hterm : ∀ ℓ ∈ Finset.range (treeDepth N),
      4 ^ ℓ * levelWidth N ℓ = 2 ^ ℓ * (numBlocks N * blockWidth N) := by
    intro ℓ hℓ
    have hlt : ℓ < treeDepth N := Finset.mem_range.mp hℓ
    unfold levelWidth numBlocks
    have h4 : 4 ^ ℓ = 2 ^ ℓ * 2 ^ ℓ := by
      calc 4 ^ ℓ = (2 * 2) ^ ℓ := rfl
        _ = 2 ^ ℓ * 2 ^ ℓ := Nat.mul_pow 2 2 ℓ
    have hadd : 2 ^ ℓ * 2 ^ (treeDepth N - ℓ) = 2 ^ treeDepth N := by
      rw [← pow_add]; congr 1; omega
    calc 4 ^ ℓ * (blockWidth N * 2 ^ (treeDepth N - ℓ))
        = (2 ^ ℓ * 2 ^ ℓ) * (blockWidth N * 2 ^ (treeDepth N - ℓ)) := by rw [h4]
      _ = 2 ^ ℓ * ((2 ^ ℓ * 2 ^ (treeDepth N - ℓ)) * blockWidth N) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm (2 ^ ℓ) (blockWidth N), ← Nat.mul_assoc,
            Nat.mul_assoc (2 ^ ℓ), Nat.mul_comm (blockWidth N)]
      _ = 2 ^ ℓ * (2 ^ treeDepth N * blockWidth N) := by rw [hadd]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hgeo : ∀ d : ℕ, (Finset.range d).sum (fun ℓ ↦ 2 ^ ℓ) < 2 ^ d := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have h1 : (Finset.range (treeDepth N)).sum (fun ℓ ↦ 2 ^ ℓ) ≤ numBlocks N :=
    Nat.le_of_lt (hgeo (treeDepth N))
  have h2 := numBlocks_mul_blockWidth_le N hN
  calc ((Finset.range (treeDepth N)).sum fun ℓ ↦ 2 ^ ℓ) * (numBlocks N * blockWidth N)
      ≤ numBlocks N * (3 * N) := Nat.mul_le_mul h1 h2
    _ = 3 * N * numBlocks N := Nat.mul_comm _ _

/-! ### Block membership, local encoding/decoding, and connectivity transfer -/

/-- Oriented block-pair membership for a canonical edge `(u, v)`. -/
def InBlockPair (N ℓ b₁ b₂ : ℕ) (u v : Fin N) : Prop :=
  u.1 / levelWidth N ℓ = b₁ ∧ v.1 / levelWidth N ℓ = b₂

/-- Symmetric block-pair endpoint predicate: every endpoint of `(u, v)` belongs to block `b₁` or
block `b₂` at level `ℓ`. -/
def EndpointsInBlocks (N ℓ b₁ b₂ : ℕ) (u v : Fin N) : Prop :=
  (u.1 / levelWidth N ℓ = b₁ ∨ u.1 / levelWidth N ℓ = b₂) ∧
  (v.1 / levelWidth N ℓ = b₁ ∨ v.1 / levelWidth N ℓ = b₂)

theorem inBlockPair_iff (N ℓ b₁ b₂ : ℕ) (u v : Fin N) :
    InBlockPair N ℓ b₁ b₂ u v ↔ u.1 / levelWidth N ℓ = b₁ ∧ v.1 / levelWidth N ℓ = b₂ :=
  Iff.rfl

theorem inBlockPair_endpoints {N ℓ b₁ b₂ : ℕ} {u v : Fin N}
    (h : InBlockPair N ℓ b₁ b₂ u v) : EndpointsInBlocks N ℓ b₁ b₂ u v :=
  ⟨Or.inl h.1, Or.inr h.2⟩

theorem endpointsInBlocks_symm {N ℓ b₁ b₂ : ℕ} {u v : Fin N}
    (h : EndpointsInBlocks N ℓ b₁ b₂ u v) : EndpointsInBlocks N ℓ b₁ b₂ v u :=
  ⟨h.2, h.1⟩

/-- Exact 4-child partition of `InBlockPair` when moving from level `ℓ < d` to `ℓ + 1`. -/
theorem inBlockPair_iff_children {N ℓ b₁ b₂ : ℕ} (hℓ : ℓ < treeDepth N) (u v : Fin N) :
    InBlockPair N ℓ b₁ b₂ u v ↔
      InBlockPair N (ℓ + 1) (2 * b₁) (2 * b₂) u v ∨
      InBlockPair N (ℓ + 1) (2 * b₁) (2 * b₂ + 1) u v ∨
      InBlockPair N (ℓ + 1) (2 * b₁ + 1) (2 * b₂) u v ∨
      InBlockPair N (ℓ + 1) (2 * b₁ + 1) (2 * b₂ + 1) u v := by
  unfold InBlockPair
  have hw := levelWidth_succ N ℓ hℓ
  have hdiv : ∀ (a b : ℕ), a / levelWidth N ℓ = b ↔
      a / levelWidth N (ℓ + 1) = 2 * b ∨ a / levelWidth N (ℓ + 1) = 2 * b + 1 := by
    intro a b
    rw [hw, Nat.mul_comm 2, ← Nat.div_div_eq_div_mul]
    omega
  rw [hdiv u.1 b₁, hdiv v.1 b₂]
  tauto

theorem inBlockPair_zero {N : ℕ} (u v : Fin N) : InBlockPair N 0 0 0 u v := by
  unfold InBlockPair
  have hle : N ≤ levelWidth N 0 := by
    rw [levelWidth_zero, Nat.mul_comm]; exact le_numBlocks_mul_blockWidth N
  exact ⟨Nat.div_eq_of_lt (lt_of_lt_of_le u.2 hle), Nat.div_eq_of_lt (lt_of_lt_of_le v.2 hle)⟩

/-- Local vertex encoder mapping `block(ℓ, b₁) ∪ block(ℓ, b₂)` injectively into
`Fin (2 * levelWidth N ℓ)`. -/
def localEnc (N ℓ b₁ : ℕ) (v : Fin N) : Fin (2 * levelWidth N ℓ) :=
  if v.1 / levelWidth N ℓ = b₁ then
    ⟨v.1 % levelWidth N ℓ, by
      have hm := Nat.mod_lt v.1 (levelWidth_pos N ℓ)
      omega⟩
  else
    ⟨levelWidth N ℓ + v.1 % levelWidth N ℓ, by
      have hm := Nat.mod_lt v.1 (levelWidth_pos N ℓ)
      omega⟩

/-- Computable partial left-inverse of `localEnc N ℓ b₁` on `block(ℓ, b₁) ∪ block(ℓ, b₂)`. -/
def localDec (N ℓ b₁ b₂ : ℕ) (x : Fin (2 * levelWidth N ℓ)) : Option (Fin N) :=
  let w := levelWidth N ℓ
  let raw := if x.1 < w then b₁ * w + x.1 else b₂ * w + (x.1 - w)
  if h : raw < N then some ⟨raw, h⟩ else none

theorem localDec_localEnc {N ℓ b₁ b₂ : ℕ} (v : Fin N)
    (hv : v.1 / levelWidth N ℓ = b₁ ∨ v.1 / levelWidth N ℓ = b₂) :
    localDec N ℓ b₁ b₂ (localEnc N ℓ b₁ v) = some v := by
  dsimp only [localDec, localEnc]
  have hw : 0 < levelWidth N ℓ := levelWidth_pos N ℓ
  have hm : v.1 % levelWidth N ℓ < levelWidth N ℓ := Nat.mod_lt v.1 hw
  have hdm : levelWidth N ℓ * (v.1 / levelWidth N ℓ) + v.1 % levelWidth N ℓ = v.1 :=
    Nat.div_add_mod v.1 (levelWidth N ℓ)
  by_cases h1 : v.1 / levelWidth N ℓ = b₁
  · simp only [h1, ↓reduceIte, hm]
    have hraw : b₁ * levelWidth N ℓ + v.1 % levelWidth N ℓ = v.1 := by
      rw [Nat.mul_comm, ← h1, hdm]
    have hlt : b₁ * levelWidth N ℓ + v.1 % levelWidth N ℓ < N := hraw.symm ▸ v.2
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    exact congrArg some (Fin.ext hraw)
  · have h2 : v.1 / levelWidth N ℓ = b₂ := hv.resolve_left h1
    have hnotlt : ¬(levelWidth N ℓ + v.1 % levelWidth N ℓ < levelWidth N ℓ) := by omega
    simp only [h1, ↓reduceIte, hnotlt]
    have hsub : levelWidth N ℓ + v.1 % levelWidth N ℓ - levelWidth N ℓ = v.1 % levelWidth N ℓ := by
      omega
    have hraw : b₂ * levelWidth N ℓ +
        (levelWidth N ℓ + v.1 % levelWidth N ℓ - levelWidth N ℓ) = v.1 := by
      rw [hsub, Nat.mul_comm, ← h2, hdm]
    have hlt : b₂ * levelWidth N ℓ +
        (levelWidth N ℓ + v.1 % levelWidth N ℓ - levelWidth N ℓ) < N := hraw.symm ▸ v.2
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    exact congrArg some (Fin.ext hraw)

/-- If two relations `R₁, R₂` on `Fin N` have all related endpoints in `S` and `f : Fin N → β`
has a partial left inverse `g : β → Option (Fin N)` on `S` (`∀ v, S v → g (f v) = some v`),
then equality of `EqvGen` on the `f`-images implies equality of `EqvGen` on `Fin N`. -/
theorem eqvGen_of_partial_leftInv {N : ℕ} {β : Type} {S : Fin N → Prop}
    {f : Fin N → β} {g : β → Option (Fin N)}
    (hinv : ∀ v, S v → g (f v) = some v)
    {R₁ R₂ : Fin N → Fin N → Prop}
    (hS₁ : ∀ u v, R₁ u v → S u ∧ S v)
    (hS₂ : ∀ u v, R₂ u v → S u ∧ S v)
    (himg : ∀ x y : β,
      Relation.EqvGen (fun p q ↦ ∃ u v, R₁ u v ∧ p = f u ∧ q = f v) x y ↔
      Relation.EqvGen (fun p q ↦ ∃ u v, R₂ u v ∧ p = f u ∧ q = f v) x y)
    (a b : Fin N) :
    Relation.EqvGen R₁ a b ↔ Relation.EqvGen R₂ a b := by
  have hpush : ∀ {A B : Fin N → Fin N → Prop},
      (∀ u v, A u v → S u ∧ S v) → (∀ u v, B u v → S u ∧ S v) →
      (∀ x y, Relation.EqvGen (fun p q ↦ ∃ u v, A u v ∧ p = f u ∧ q = f v) x y →
        Relation.EqvGen (fun p q ↦ ∃ u v, B u v ∧ p = f u ∧ q = f v) x y) →
      Relation.EqvGen A a b → Relation.EqvGen B a b := by
    intro A B hSA hSB hAB hab
    by_cases hEq : a = b
    · subst hEq; exact .refl a
    · have hSab : S a ∧ S b := by
        have hstep : ∀ x y, Relation.EqvGen A x y → x ≠ y → S x ∧ S y := by
          intro x y hxy
          induction hxy with
          | rel u v huv => intro _; exact hSA u v huv
          | refl _ => intro h; exact absurd rfl h
          | symm _ _ _ ih => intro h; exact (ih h.symm).symm
          | trans x z y _ _ ih1 ih2 =>
            intro hne
            by_cases hxz : x = z
            · subst hxz; exact ih2 hne
            · by_cases hzy : z = y
              · subst hzy; exact ih1 hne
              · exact ⟨(ih1 hxz).1, (ih2 hzy).2⟩
        exact hstep a b hab hEq
      have hA_img : Relation.EqvGen (fun p q ↦ ∃ u v, A u v ∧ p = f u ∧ q = f v) (f a) (f b) := by
        clear hEq hSab
        induction hab with
        | rel u v huv => exact .rel _ _ ⟨u, v, huv, rfl, rfl⟩
        | refl x => exact .refl (f x)
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
      have hB_img := hAB (f a) (f b) hA_img
      let pull : β → Fin N := fun z ↦ (g z).getD a
      have hpull : ∀ x y,
          Relation.EqvGen (fun p q ↦ ∃ u v, B u v ∧ p = f u ∧ q = f v) x y →
          Relation.EqvGen B (pull x) (pull y) := by
        intro x y hxy
        induction hxy with
        | rel p q hpq =>
          rcases hpq with ⟨u, v, huv, rfl, rfl⟩
          have hu := hinv u (hSB u v huv).1
          have hv := hinv v (hSB u v huv).2
          dsimp only [pull]; rw [hu, hv]; exact .rel u v huv
        | refl z => exact .refl (pull z)
        | symm _ _ _ ih => exact .symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
      have hpa : pull (f a) = a := by dsimp only [pull]; rw [hinv a hSab.1]; rfl
      have hpb : pull (f b) = b := by dsimp only [pull]; rw [hinv b hSab.2]; rfl
      simpa [hpa, hpb] using hpull (f a) (f b) hB_img
  exact ⟨hpush hS₁ hS₂ (fun x y h ↦ (himg x y).mp h),
    hpush hS₂ hS₁ (fun x y h ↦ (himg x y).mpr h)⟩

/-! ### Leaf BFS compressor and internal Union-Find compressor -/

/-- Linear-time leaf spanning-forest compressor: maps edges in `block(d, b₁) × block(d, b₂)` to
`Fin (2 * s)`, runs `bfsSpanningForest`, and decodes the forest edges back to `Fin N × Fin N`. -/
def compressLeafBFS {N : ℕ} (b₁ b₂ : ℕ) (es : List (Fin N × Fin N)) :
    List (Fin N × Fin N) × ℕ :=
  let d := treeDepth N
  let enc := localEnc N d b₁
  let locEs := es.map fun e ↦ (enc e.1, enc e.2)
  let res := bfsSpanningForest locEs
  let dec := localDec N d b₁ b₂
  let forest := res.forest.filterMap fun e ↦
    match dec e.1, dec e.2 with
    | some u, some v => some (u, v)
    | _, _ => none
  (forest, res.steps)

theorem compressLeafBFS_len_le {N : ℕ} (b₁ b₂ : ℕ) (es : List (Fin N × Fin N)) :
    (compressLeafBFS b₁ b₂ es).1.length ≤ 2 * blockWidth N := by
  unfold compressLeafBFS
  dsimp only
  let locEs := es.map fun e ↦ (localEnc N (treeDepth N) b₁ e.1, localEnc N (treeDepth N) b₁ e.2)
  have hbfs : (bfsSpanningForest locEs).forest.length ≤ 2 * levelWidth N (treeDepth N) :=
    (bfsSpanningForest_spec locEs).2.1
  have hfm := List.length_filterMap_le
    (fun e : Fin (2 * levelWidth N (treeDepth N)) × Fin (2 * levelWidth N (treeDepth N)) ↦
      match localDec N (treeDepth N) b₁ b₂ e.1, localDec N (treeDepth N) b₁ b₂ e.2 with
      | some u, some v => some (u, v) | _, _ => none) (bfsSpanningForest locEs).forest
  have hw : levelWidth N (treeDepth N) = blockWidth N := levelWidth_depth N
  exact le_trans hfm (by omega)

theorem compressLeafBFS_steps_le {N : ℕ} (b₁ b₂ : ℕ) (es : List (Fin N × Fin N)) :
    (compressLeafBFS b₁ b₂ es).2 ≤ 6 * blockWidth N + 4 * es.length := by
  unfold compressLeafBFS
  dsimp only
  let locEs := es.map fun e ↦ (localEnc N (treeDepth N) b₁ e.1, localEnc N (treeDepth N) b₁ e.2)
  have hbfs := (bfsSpanningForest_spec locEs).2.2.2.2
  have hlen : locEs.length = es.length := List.length_map _
  have hw : levelWidth N (treeDepth N) = blockWidth N := levelWidth_depth N
  change (bfsSpanningForest locEs).steps ≤ 6 * blockWidth N + 4 * es.length
  omega

theorem compressLeafBFS_spec {N : ℕ} (b₁ b₂ : ℕ) (es : List (Fin N × Fin N))
    (hend : ∀ e ∈ es, EndpointsInBlocks N (treeDepth N) b₁ b₂ e.1 e.2) :
    let res := compressLeafBFS b₁ b₂ es
    (∀ e ∈ res.1, (e.1, e.2) ∈ es ∨ (e.2, e.1) ∈ es) ∧
    res.1.length ≤ 2 * blockWidth N ∧
    (∀ x y : Fin N,
      Relation.EqvGen (fun u v ↦ (u, v) ∈ res.1) x y ↔
      Relation.EqvGen (fun u v ↦ (u, v) ∈ es) x y) ∧
    res.2 ≤ 6 * blockWidth N + 4 * es.length := by
  refine ⟨?_, compressLeafBFS_len_le b₁ b₂ es, ?_, compressLeafBFS_steps_le b₁ b₂ es⟩
  · unfold compressLeafBFS
    dsimp only
    let d := treeDepth N
    let enc := localEnc N d b₁
    let dec := localDec N d b₁ b₂
    let locEs := es.map fun e ↦ (enc e.1, enc e.2)
    have hsub := (bfsSpanningForest_spec locEs).1
    intro e he
    rcases List.mem_filterMap.mp he with ⟨f, hf, hmatch⟩
    rcases hsub f hf with hm | hm
    · rcases List.mem_map.mp hm with ⟨⟨u, v⟩, huv, heq⟩
      have heu := hend (u, v) huv
      have h1 : enc u = f.1 := congrArg Prod.fst heq
      have h2 : enc v = f.2 := congrArg Prod.snd heq
      have hd1 : localDec N (treeDepth N) b₁ b₂ f.1 = some u := by
        rw [← h1]; exact localDec_localEnc u heu.1
      have hd2 : localDec N (treeDepth N) b₁ b₂ f.2 = some v := by
        rw [← h2]; exact localDec_localEnc v heu.2
      rw [hd1, hd2] at hmatch
      have := Option.some.inj hmatch; subst this; exact Or.inl huv
    · rcases List.mem_map.mp hm with ⟨⟨u, v⟩, huv, heq⟩
      have heu := hend (u, v) huv
      have h1 : enc u = f.2 := congrArg Prod.fst heq
      have h2 : enc v = f.1 := congrArg Prod.snd heq
      have hd1 : localDec N (treeDepth N) b₁ b₂ f.1 = some v := by
        rw [← h2]; exact localDec_localEnc v heu.2
      have hd2 : localDec N (treeDepth N) b₁ b₂ f.2 = some u := by
        rw [← h1]; exact localDec_localEnc u heu.1
      rw [hd1, hd2] at hmatch
      have := Option.some.inj hmatch; subst this; exact Or.inr huv
  · unfold compressLeafBFS
    dsimp only
    let d := treeDepth N
    let enc := localEnc N d b₁
    let dec := localDec N d b₁ b₂
    let locEs := es.map fun e ↦ (enc e.1, enc e.2)
    obtain ⟨hsub, -, hcf, hces, -⟩ := bfsSpanningForest_spec locEs
    have hdec_mem : ∀ e ∈ (bfsSpanningForest locEs).forest, ∃ u v : Fin N,
        ((u, v) ∈ es ∨ (v, u) ∈ es) ∧ e = (enc u, enc v) ∧
        dec e.1 = some u ∧ dec e.2 = some v := by
      intro e he
      rcases hsub e he with hm | hm
      · rcases List.mem_map.mp hm with ⟨⟨u, v⟩, huv, heq⟩
        have heu := hend (u, v) huv
        have h1 : enc u = e.1 := congrArg Prod.fst heq
        have h2 : enc v = e.2 := congrArg Prod.snd heq
        refine ⟨u, v, Or.inl huv, Prod.ext h1.symm h2.symm, ?_, ?_⟩
        · rw [← h1]; exact localDec_localEnc u heu.1
        · rw [← h2]; exact localDec_localEnc v heu.2
      · rcases List.mem_map.mp hm with ⟨⟨u, v⟩, huv, heq⟩
        have heu := hend (u, v) huv
        have h1 : enc u = e.2 := congrArg Prod.fst heq
        have h2 : enc v = e.1 := congrArg Prod.snd heq
        refine ⟨v, u, Or.inr huv, Prod.ext h2.symm h1.symm, ?_, ?_⟩
        · rw [← h2]; exact localDec_localEnc v heu.2
        · rw [← h1]; exact localDec_localEnc u heu.1
    let forest := (bfsSpanningForest locEs).forest.filterMap fun e ↦
      match dec e.1, dec e.2 with
      | some u, some v => some (u, v)
      | _, _ => none
    have hforest_sub : ∀ e ∈ forest, (e.1, e.2) ∈ es ∨ (e.2, e.1) ∈ es := by
      intro e he
      rcases List.mem_filterMap.mp he with ⟨f, hf, hmatch⟩
      obtain ⟨u, v, huv, -, hd1, hd2⟩ := hdec_mem f hf
      rw [hd1, hd2] at hmatch
      have := Option.some.inj hmatch; subst this; exact huv
    have himg : ∀ p q : Fin (2 * levelWidth N d),
        Relation.EqvGen (fun x y ↦ ∃ u v, (u, v) ∈ forest ∧ x = enc u ∧ y = enc v) p q ↔
        Relation.EqvGen (fun x y ↦ ∃ u v, (u, v) ∈ es ∧ x = enc u ∧ y = enc v) p q := by
      intro p q
      have h1 : ∀ x y, (∃ u v, (u, v) ∈ forest ∧ x = enc u ∧ y = enc v) ↔
          (x, y) ∈ (bfsSpanningForest locEs).forest := by
        intro x y
        constructor
        · rintro ⟨u, v, huv, rfl, rfl⟩
          rcases List.mem_filterMap.mp huv with ⟨f, hf, hm⟩
          obtain ⟨u', v', -, hfeq, hd1, hd2⟩ := hdec_mem f hf
          rw [hd1, hd2] at hm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
          exact hfeq ▸ hf
        · intro hxy
          obtain ⟨u, v, -, heq, hd1, hd2⟩ := hdec_mem (x, y) hxy
          refine ⟨u, v, List.mem_filterMap.mpr ⟨(x, y), hxy, by rw [hd1, hd2]⟩,
            congrArg Prod.fst heq, congrArg Prod.snd heq⟩
      have h2 : ∀ x y, (∃ u v, (u, v) ∈ es ∧ x = enc u ∧ y = enc v) ↔ (x, y) ∈ locEs := by
        intro x y
        simp only [locEs, List.mem_map, Prod.mk.injEq]
        constructor
        · rintro ⟨u, v, huv, rfl, rfl⟩; exact ⟨(u, v), huv, rfl, rfl⟩
        · rintro ⟨⟨u, v⟩, huv, rfl, rfl⟩; exact ⟨u, v, huv, rfl, rfl⟩
      simp_rw [h1, h2]
      rw [← hcf p q, hces p q]
    intro x y
    exact eqvGen_of_partial_leftInv
      (S := fun v ↦ v.1 / levelWidth N d = b₁ ∨ v.1 / levelWidth N d = b₂)
      (f := enc) (g := dec) (fun v hv ↦ localDec_localEnc v hv)
      (fun u v huv ↦ by
        rcases hforest_sub (u, v) huv with h | h
        · exact hend (u, v) h
        · exact endpointsInBlocks_symm (hend (v, u) h))
      (fun u v huv ↦ hend (u, v) huv) himg x y

/-- Internal-node `UnionFind` spanning-forest compressor on `block(ℓ, b₁) ∪ block(ℓ, b₂)`. -/
def compressInternalUF {N : ℕ} (ℓ b₁ : ℕ) (es : List (Fin N × Fin N)) :
    List (Fin N × Fin N) × ℕ :=
  let enc := localEnc N ℓ b₁
  let res := ufSpanningForest (fun e : Fin N × Fin N ↦ (enc e.1, enc e.2)) es
  (res.1, res.2.2)

theorem compressInternalUF_len_le {N : ℕ} (ℓ b₁ : ℕ) (es : List (Fin N × Fin N)) :
    (compressInternalUF ℓ b₁ es).1.length ≤ 2 * levelWidth N ℓ := by
  unfold compressInternalUF
  exact (ufSpanningForest_spec _ _).2.1

theorem compressInternalUF_steps_le {N : ℕ} (ℓ b₁ : ℕ) (es : List (Fin N × Fin N)) :
    (compressInternalUF ℓ b₁ es).2 ≤
      4 * levelWidth N ℓ + es.length * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 2) := by
  unfold compressInternalUF
  have h := (ufSpanningForest_spec
    (fun e : Fin N × Fin N ↦ (localEnc N ℓ b₁ e.1, localEnc N ℓ b₁ e.2)) es).2.2.2.2
  dsimp only
  omega

theorem compressInternalUF_spec {N : ℕ} (ℓ b₁ b₂ : ℕ) (es : List (Fin N × Fin N))
    (hend : ∀ e ∈ es, EndpointsInBlocks N ℓ b₁ b₂ e.1 e.2) :
    let res := compressInternalUF ℓ b₁ es
    res.1.Sublist es ∧
    res.1.length ≤ 2 * levelWidth N ℓ ∧
    (∀ x y : Fin N,
      Relation.EqvGen (fun u v ↦ (u, v) ∈ res.1) x y ↔
      Relation.EqvGen (fun u v ↦ (u, v) ∈ es) x y) ∧
    res.2 ≤ 4 * levelWidth N ℓ +
      es.length * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 2) := by
  let enc := localEnc N ℓ b₁
  obtain ⟨hsub, -, hcomp_es, hcomp_f, -⟩ :=
    ufSpanningForest_spec (fun e : Fin N × Fin N ↦ (enc e.1, enc e.2)) es
  refine ⟨hsub, compressInternalUF_len_le ℓ b₁ es, ?_,
    compressInternalUF_steps_le ℓ b₁ es⟩
  intro x y
  refine eqvGen_of_partial_leftInv
    (S := fun v ↦ v.1 / levelWidth N ℓ = b₁ ∨ v.1 / levelWidth N ℓ = b₂)
    (f := enc) (g := localDec N ℓ b₁ b₂) (fun v hv ↦ localDec_localEnc v hv)
    (fun u v huv ↦ hend (u, v) (hsub.subset huv))
    (fun u v huv ↦ hend (u, v) huv) ?_ x y
  intro p q
  have h1 : ∀ a b,
      (∃ u v, (u, v) ∈ (compressInternalUF ℓ b₁ es).1 ∧ a = enc u ∧ b = enc v) ↔
      ∃ e ∈ (ufSpanningForest (fun e : Fin N × Fin N ↦ (enc e.1, enc e.2)) es).1,
        a = enc e.1 ∧ b = enc e.2 := fun a b ↦
    ⟨fun ⟨u, v, h, ha, hb⟩ ↦ ⟨(u, v), h, ha, hb⟩, fun ⟨⟨u, v⟩, h, ha, hb⟩ ↦ ⟨u, v, h, ha, hb⟩⟩
  have h2 : ∀ a b, (∃ u v, (u, v) ∈ es ∧ a = enc u ∧ b = enc v) ↔
      ∃ e ∈ es, a = enc e.1 ∧ b = enc e.2 := fun a b ↦
    ⟨fun ⟨u, v, h, ha, hb⟩ ↦ ⟨(u, v), h, ha, hb⟩, fun ⟨⟨u, v⟩, h, ha, hb⟩ ↦ ⟨u, v, h, ha, hb⟩⟩
  change Relation.EqvGen
      (fun a b ↦ ∃ u v, (u, v) ∈ (compressInternalUF ℓ b₁ es).1 ∧ a = enc u ∧ b = enc v) p q ↔
    Relation.EqvGen (fun a b ↦ ∃ u v, (u, v) ∈ es ∧ a = enc u ∧ b = enc v) p q
  simp_rw [h1, h2]
  dsimp only at hcomp_f hcomp_es
  rw [← hcomp_f p q, hcomp_es p q]

/-! ### `BlockPairTree` structure, invariants, and `O(N · α(N))` worst-case update -/

/-- Vertex-bipartition block-pair sparsification tree (Regime 2) on `Fin N`. -/
structure BlockPairTree (N : ℕ) where
  /-- Current canonical upper-triangular adjacency predicate. -/
  adj : Fin N → Fin N → Bool
  /-- Spanning forest at level `ℓ ≤ treeDepth N`, block pair `(b₁, b₂)`. -/
  forest : ℕ → ℕ → ℕ → List (Fin N × Fin N)
  /-- Root component table supporting `1`-step (`O(1)`) queries. -/
  comp : Fin N → Fin N

/-- Exact node invariant for `(ℓ, b₁, b₂)` in `BlockPairTree N`. -/
structure BlockNodeValid {N : ℕ} (adj : Fin N → Fin N → Bool)
    (forest : ℕ → ℕ → ℕ → List (Fin N × Fin N)) (ℓ b₁ b₂ : ℕ) : Prop where
  endpoints : ∀ e ∈ forest ℓ b₁ b₂, EndpointsInBlocks N ℓ b₁ b₂ e.1 e.2
  length_le : (forest ℓ b₁ b₂).length ≤ 2 * levelWidth N ℓ
  eqv_iff : ∀ x y : Fin N,
    Relation.EqvGen (fun u v ↦ (u, v) ∈ forest ℓ b₁ b₂) x y ↔
    Relation.EqvGen (fun u v ↦ u.1 ≤ v.1 ∧ adj u v = true ∧ InBlockPair N ℓ b₁ b₂ u v) x y

theorem BlockNodeValid.congr_forest {N : ℕ} {adj : Fin N → Fin N → Bool}
    {f₁ f₂ : ℕ → ℕ → ℕ → List (Fin N × Fin N)} {ℓ b₁ b₂ : ℕ}
    (heq : f₁ ℓ b₁ b₂ = f₂ ℓ b₁ b₂) (h : BlockNodeValid adj f₁ ℓ b₁ b₂) :
    BlockNodeValid adj f₂ ℓ b₁ b₂ :=
  ⟨by rw [← heq]; exact h.endpoints, by rw [← heq]; exact h.length_le,
    by rw [← heq]; exact h.eqv_iff⟩

/-- Full structural validity invariant for `BlockPairTree N`. -/
structure BlockPairTree.Valid {N : ℕ} (t : BlockPairTree N) : Prop where
  nodes : ∀ ℓ ≤ treeDepth N, ∀ b₁ < 2 ^ ℓ, ∀ b₂ < 2 ^ ℓ, BlockNodeValid t.adj t.forest ℓ b₁ b₂
  comp_spec : ∀ x y : Fin N, t.comp x = t.comp y ↔ AdjConn t.adj x y

/-- Enumerate all vertices in block `b` at leaf level `d` (`≤ blockWidth N` elements). -/
def leafBlockVerts (N b : ℕ) : List (Fin N) :=
  let s := blockWidth N
  (List.range s).filterMap fun r ↦
    if h : b * s + r < N then some ⟨b * s + r, h⟩ else none

theorem mem_leafBlockVerts_iff {N b : ℕ} (v : Fin N) :
    v ∈ leafBlockVerts N b ↔ v.1 / blockWidth N = b := by
  unfold leafBlockVerts
  set s := blockWidth N
  have hs : 0 < s := blockWidth_pos N
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨r, hr, hm⟩
    split_ifs at hm with hlt
    have hv := Option.some.inj hm
    have hval : b * s + r = v.1 := congrArg Fin.val hv
    rw [← hval, Nat.mul_comm b s, Nat.mul_add_div hs, Nat.div_eq_of_lt hr, Nat.add_zero]
  · intro hdiv
    refine ⟨v.1 % s, Nat.mod_lt v.1 hs, ?_⟩
    have hraw : b * s + v.1 % s = v.1 := by rw [Nat.mul_comm, ← hdiv, Nat.div_add_mod]
    have hlt : b * s + v.1 % s < N := hraw.symm ▸ v.2
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    exact congrArg some (Fin.ext hraw)

theorem leafBlockVerts_length_le (N b : ℕ) : (leafBlockVerts N b).length ≤ blockWidth N := by
  unfold leafBlockVerts
  calc ((List.range (blockWidth N)).filterMap _).length
      ≤ (List.range (blockWidth N)).length := List.length_filterMap_le _ _
    _ = blockWidth N := List.length_range

/-- Enumerate all active canonical edges in leaf block pair `(b₁, b₂)` directly from `adj` in
`≤ s²` pairs. -/
def scanLeafEdges {N : ℕ} (adj : Fin N → Fin N → Bool) (b₁ b₂ : ℕ) :
    List (Fin N × Fin N) :=
  (leafBlockVerts N b₁).flatMap fun u ↦
    (leafBlockVerts N b₂).filterMap fun v ↦
      if u.1 ≤ v.1 ∧ adj u v = true then some (u, v) else none

theorem mem_scanLeafEdges_iff {N : ℕ} (adj : Fin N → Fin N → Bool) (b₁ b₂ : ℕ)
    (u v : Fin N) :
    (u, v) ∈ scanLeafEdges adj b₁ b₂ ↔
      u.1 ≤ v.1 ∧ adj u v = true ∧ InBlockPair N (treeDepth N) b₁ b₂ u v := by
  unfold scanLeafEdges InBlockPair
  rw [levelWidth_depth]
  simp only [List.mem_flatMap, List.mem_filterMap, mem_leafBlockVerts_iff]
  constructor
  · rintro ⟨u', hu', v', hv', hm⟩
    split_ifs at hm with hcond
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    exact ⟨hcond.1, hcond.2, hu', hv'⟩
  · rintro ⟨hle, hadj, hu, hv⟩
    exact ⟨u, hu, v, hv, by simp [hle, hadj]⟩

private theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (K : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ K) : (l.flatMap f).length ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := h a List.mem_cons_self
    have htl := ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    omega

theorem scanLeafEdges_length_le {N : ℕ} (adj : Fin N → Fin N → Bool) (b₁ b₂ : ℕ) :
    (scanLeafEdges adj b₁ b₂).length ≤ blockWidth N * blockWidth N := by
  unfold scanLeafEdges
  have h1 : ∀ u ∈ leafBlockVerts N b₁,
      ((leafBlockVerts N b₂).filterMap fun v ↦
        if u.1 ≤ v.1 ∧ adj u v = true then some (u, v) else none).length ≤ blockWidth N :=
    fun _ _ ↦ le_trans (List.length_filterMap_le _ _) (leafBlockVerts_length_le N b₂)
  exact le_trans (length_flatMap_le _ _ _ h1)
    (Nat.mul_le_mul_right _ (leafBlockVerts_length_le N b₁))

/-- Recompute one internal node `(ℓ, b₁, b₂)` from its 4 child forests at level `ℓ + 1`. -/
def recomputeInternal {N : ℕ} (forest : ℕ → ℕ → ℕ → List (Fin N × Fin N)) (ℓ b₁ b₂ : ℕ) :
    List (Fin N × Fin N) × ℕ :=
  let combined :=
    forest (ℓ + 1) (2 * b₁) (2 * b₂) ++
    forest (ℓ + 1) (2 * b₁) (2 * b₂ + 1) ++
    forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂) ++
    forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂ + 1)
  compressInternalUF ℓ b₁ combined

theorem recomputeInternal_len_le {N : ℕ} (forest : ℕ → ℕ → ℕ → List (Fin N × Fin N))
    (ℓ b₁ b₂ : ℕ) :
    (recomputeInternal forest ℓ b₁ b₂).1.length ≤ 2 * levelWidth N ℓ :=
  compressInternalUF_len_le ℓ b₁ _

theorem recomputeInternal_steps_le {N : ℕ} {forest : ℕ → ℕ → ℕ → List (Fin N × Fin N)}
    {ℓ b₁ b₂ : ℕ} (hℓ : ℓ < treeDepth N)
    (h0 : (forest (ℓ + 1) (2 * b₁) (2 * b₂)).length ≤ 2 * levelWidth N (ℓ + 1))
    (h1 : (forest (ℓ + 1) (2 * b₁) (2 * b₂ + 1)).length ≤ 2 * levelWidth N (ℓ + 1))
    (h2 : (forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂)).length ≤ 2 * levelWidth N (ℓ + 1))
    (h3 : (forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂ + 1)).length ≤ 2 * levelWidth N (ℓ + 1)) :
    (recomputeInternal forest ℓ b₁ b₂).2 ≤
      4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3) := by
  unfold recomputeInternal
  dsimp only
  have huf := compressInternalUF_steps_le ℓ b₁
    (forest (ℓ + 1) (2 * b₁) (2 * b₂) ++ forest (ℓ + 1) (2 * b₁) (2 * b₂ + 1) ++
     forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂) ++ forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂ + 1))
  have hw := levelWidth_succ N ℓ hℓ
  have hcomb : (forest (ℓ + 1) (2 * b₁) (2 * b₂) ++ forest (ℓ + 1) (2 * b₁) (2 * b₂ + 1) ++
      forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂) ++
      forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂ + 1)).length ≤ 4 * levelWidth N ℓ := by
    simp only [List.length_append]; omega
  have hmul := Nat.mul_le_mul_right (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 2) hcomb
  have hdist : 4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3) =
      4 * levelWidth N ℓ +
        4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 2) := by
    have h3' : 5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3 =
        (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 2) + 1 := by omega
    rw [h3', Nat.mul_add, Nat.mul_one, Nat.add_comm]
  omega

theorem recomputeInternal_spec {N : ℕ} {adj : Fin N → Fin N → Bool}
    {forest : ℕ → ℕ → ℕ → List (Fin N × Fin N)}
    {ℓ b₁ b₂ : ℕ} (hℓ : ℓ < treeDepth N)
    (hc00 : BlockNodeValid adj forest (ℓ + 1) (2 * b₁) (2 * b₂))
    (hc01 : BlockNodeValid adj forest (ℓ + 1) (2 * b₁) (2 * b₂ + 1))
    (hc10 : BlockNodeValid adj forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂))
    (hc11 : BlockNodeValid adj forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂ + 1)) :
    let res := recomputeInternal forest ℓ b₁ b₂
    (∀ e ∈ res.1, EndpointsInBlocks N ℓ b₁ b₂ e.1 e.2) ∧
    res.1.length ≤ 2 * levelWidth N ℓ ∧
    (∀ x y : Fin N,
      Relation.EqvGen (fun u v ↦ (u, v) ∈ res.1) x y ↔
      Relation.EqvGen (fun u v ↦ u.1 ≤ v.1 ∧ adj u v = true ∧ InBlockPair N ℓ b₁ b₂ u v) x y) ∧
    res.2 ≤ 4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3) := by
  let f00 := forest (ℓ + 1) (2 * b₁) (2 * b₂)
  let f01 := forest (ℓ + 1) (2 * b₁) (2 * b₂ + 1)
  let f10 := forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂)
  let f11 := forest (ℓ + 1) (2 * b₁ + 1) (2 * b₂ + 1)
  let comb := f00 ++ f01 ++ f10 ++ f11
  have hlift_v : ∀ (v : Fin N) (c₁ c₂ : ℕ),
      (c₁ = 2 * b₁ ∨ c₁ = 2 * b₁ + 1) → (c₂ = 2 * b₂ ∨ c₂ = 2 * b₂ + 1) →
      (v.1 / levelWidth N (ℓ + 1) = c₁ ∨ v.1 / levelWidth N (ℓ + 1) = c₂) →
      v.1 / levelWidth N ℓ = b₁ ∨ v.1 / levelWidth N ℓ = b₂ := by
    intro v c₁ c₂ hc₁ hc₂ hv
    have hdiv : ∀ b, v.1 / levelWidth N ℓ = b ↔
        v.1 / levelWidth N (ℓ + 1) = 2 * b ∨ v.1 / levelWidth N (ℓ + 1) = 2 * b + 1 := by
      intro b
      rw [levelWidth_succ N ℓ hℓ, Nat.mul_comm 2, ← Nat.div_div_eq_div_mul]
      omega
    rcases hv with h | h
    · exact Or.inl ((hdiv b₁).mpr (h ▸ hc₁))
    · exact Or.inr ((hdiv b₂).mpr (h ▸ hc₂))
  have hcomb_end : ∀ e ∈ comb, EndpointsInBlocks N ℓ b₁ b₂ e.1 e.2 := by
    intro e he
    simp only [comb, List.mem_append] at he
    rcases he with ((h | h) | h) | h
    · have := hc00.endpoints e h
      exact ⟨hlift_v _ _ _ (Or.inl rfl) (Or.inl rfl) this.1,
        hlift_v _ _ _ (Or.inl rfl) (Or.inl rfl) this.2⟩
    · have := hc01.endpoints e h
      exact ⟨hlift_v _ _ _ (Or.inl rfl) (Or.inr rfl) this.1,
        hlift_v _ _ _ (Or.inl rfl) (Or.inr rfl) this.2⟩
    · have := hc10.endpoints e h
      exact ⟨hlift_v _ _ _ (Or.inr rfl) (Or.inl rfl) this.1,
        hlift_v _ _ _ (Or.inr rfl) (Or.inl rfl) this.2⟩
    · have := hc11.endpoints e h
      exact ⟨hlift_v _ _ _ (Or.inr rfl) (Or.inr rfl) this.1,
        hlift_v _ _ _ (Or.inr rfl) (Or.inr rfl) this.2⟩
  obtain ⟨hsub, hlen, heqv, -⟩ := compressInternalUF_spec ℓ b₁ b₂ comb hcomb_end
  refine ⟨fun e he ↦ hcomb_end e (hsub.subset he), hlen, fun x y ↦ ?_,
    recomputeInternal_steps_le hℓ hc00.length_le hc01.length_le hc10.length_le hc11.length_le⟩
  have hrec : (recomputeInternal forest ℓ b₁ b₂).1 = (compressInternalUF ℓ b₁ comb).1 := rfl
  rw [hrec, heqv x y]
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      simp only [comb, List.mem_append] at huv
      rcases huv with ((hm | hm) | hm) | hm
      · exact ((hc00.eqv_iff u v).mp (.rel u v hm)).mono fun a b hab ↦
          ⟨hab.1, hab.2.1, (inBlockPair_iff_children hℓ a b).mpr (Or.inl hab.2.2)⟩
      · exact ((hc01.eqv_iff u v).mp (.rel u v hm)).mono fun a b hab ↦
          ⟨hab.1, hab.2.1, (inBlockPair_iff_children hℓ a b).mpr (Or.inr (Or.inl hab.2.2))⟩
      · exact ((hc10.eqv_iff u v).mp (.rel u v hm)).mono fun a b hab ↦
          ⟨hab.1, hab.2.1, (inBlockPair_iff_children hℓ a b).mpr
            (Or.inr (Or.inr (Or.inl hab.2.2)))⟩
      · exact ((hc11.eqv_iff u v).mp (.rel u v hm)).mono fun a b hab ↦
          ⟨hab.1, hab.2.1, (inBlockPair_iff_children hℓ a b).mpr
            (Or.inr (Or.inr (Or.inr hab.2.2)))⟩
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel u v huv =>
      rcases (inBlockPair_iff_children hℓ u v).mp huv.2.2 with hc | hc | hc | hc
      · exact ((hc00.eqv_iff u v).mpr (.rel u v ⟨huv.1, huv.2.1, hc⟩)).mono fun a b hab ↦
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hab))
      · exact ((hc01.eqv_iff u v).mpr (.rel u v ⟨huv.1, huv.2.1, hc⟩)).mono fun a b hab ↦
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hab))
      · exact ((hc10.eqv_iff u v).mpr (.rel u v ⟨huv.1, huv.2.1, hc⟩)).mono fun a b hab ↦
          List.mem_append_left _ (List.mem_append_right _ hab)
      · exact ((hc11.eqv_iff u v).mpr (.rel u v ⟨huv.1, huv.2.1, hc⟩)).mono fun a b hab ↦
          List.mem_append_right _ hab
    | refl a => exact .refl a
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Walk upward from level `k` down to `0`, recomputing the unique ancestor along `(b₁, b₂)` at
each level `ℓ < k`. -/
private def updateAncestors {N : ℕ} (b₁ b₂ : ℕ) :
    ℕ → (ℕ → ℕ → ℕ → List (Fin N × Fin N)) → (ℕ → ℕ → ℕ → List (Fin N × Fin N)) × ℕ
  | 0, forest => (forest, 0)
  | ℓ + 1, forest =>
    let a₁ := b₁ / 2 ^ (treeDepth N - ℓ)
    let a₂ := b₂ / 2 ^ (treeDepth N - ℓ)
    let (newF, c) := recomputeInternal forest ℓ a₁ a₂
    let forest1 : ℕ → ℕ → ℕ → List (Fin N × Fin N) :=
      fun l c₁ c₂ ↦ if l = ℓ ∧ c₁ = a₁ ∧ c₂ = a₂ then newF else forest l c₁ c₂
    let (forestFinal, cRest) := updateAncestors b₁ b₂ ℓ forest1
    (forestFinal, c + cRest)

private theorem updateAncestors_spec {N : ℕ} {adj : Fin N → Fin N → Bool} {b₁ b₂ : ℕ}
    (hb₁ : b₁ < 2 ^ treeDepth N) (hb₂ : b₂ < 2 ^ treeDepth N) :
    ∀ (k : ℕ), k ≤ treeDepth N →
      ∀ (forest : ℕ → ℕ → ℕ → List (Fin N × Fin N)),
        (∀ ℓ, k ≤ ℓ → ℓ ≤ treeDepth N → ∀ c₁ < 2 ^ ℓ, ∀ c₂ < 2 ^ ℓ,
          BlockNodeValid adj forest ℓ c₁ c₂) →
        (∀ ℓ < k, ∀ c₁ < 2 ^ ℓ, ∀ c₂ < 2 ^ ℓ,
          (c₁ ≠ b₁ / 2 ^ (treeDepth N - ℓ) ∨ c₂ ≠ b₂ / 2 ^ (treeDepth N - ℓ)) →
          BlockNodeValid adj forest ℓ c₁ c₂) →
        let res := updateAncestors b₁ b₂ k forest
        (∀ ℓ ≤ treeDepth N, ∀ c₁ < 2 ^ ℓ, ∀ c₂ < 2 ^ ℓ,
          BlockNodeValid adj res.1 ℓ c₁ c₂) ∧
        res.2 ≤ (Finset.range k).sum fun ℓ ↦
          4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3)
  | 0, _, forest, hge, _ =>
    ⟨fun ℓ hℓ ↦ hge ℓ (Nat.zero_le _) hℓ, by simp [updateAncestors]⟩
  | ℓ + 1, hk, forest, hge, hlt => by
    unfold updateAncestors
    dsimp only
    have hℓ_lt : ℓ < treeDepth N := by omega
    let a₁ := b₁ / 2 ^ (treeDepth N - ℓ)
    let a₂ := b₂ / 2 ^ (treeDepth N - ℓ)
    have ha₁ : a₁ < 2 ^ ℓ := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      have : ℓ + (treeDepth N - ℓ) = treeDepth N := by omega
      rw [this]; exact hb₁
    have ha₂ : a₂ < 2 ^ ℓ := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      have : ℓ + (treeDepth N - ℓ) = treeDepth N := by omega
      rw [this]; exact hb₂
    have hpow : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ, Nat.mul_comm]
    have hc00 := hge (ℓ + 1) (Nat.le_refl _) hk (2 * a₁) (by omega) (2 * a₂) (by omega)
    have hc01 := hge (ℓ + 1) (Nat.le_refl _) hk (2 * a₁) (by omega) (2 * a₂ + 1) (by omega)
    have hc10 := hge (ℓ + 1) (Nat.le_refl _) hk (2 * a₁ + 1) (by omega) (2 * a₂) (by omega)
    have hc11 := hge (ℓ + 1) (Nat.le_refl _) hk (2 * a₁ + 1) (by omega) (2 * a₂ + 1) (by omega)
    obtain ⟨hend, hlen, heqv, hstep⟩ := recomputeInternal_spec hℓ_lt hc00 hc01 hc10 hc11
    let forest1 : ℕ → ℕ → ℕ → List (Fin N × Fin N) :=
      fun l c₁ c₂ ↦ if l = ℓ ∧ c₁ = a₁ ∧ c₂ = a₂ then (recomputeInternal forest ℓ a₁ a₂).1
        else forest l c₁ c₂
    have hge1 : ∀ l, ℓ ≤ l → l ≤ treeDepth N → ∀ c₁ < 2 ^ l, ∀ c₂ < 2 ^ l,
        BlockNodeValid adj forest1 l c₁ c₂ := by
      intro l hle hld c₁ hc₁ c₂ hc₂
      by_cases hl : l = ℓ
      · subst hl
        by_cases hca : c₁ = a₁ ∧ c₂ = a₂
        · rcases hca with ⟨rfl, rfl⟩
          have hf : forest1 l a₁ a₂ = (recomputeInternal forest l a₁ a₂).1 := by simp [forest1]
          exact ⟨by rw [hf]; exact hend, by rw [hf]; exact hlen, by rw [hf]; exact heqv⟩
        · have hne : c₁ ≠ a₁ ∨ c₂ ≠ a₂ := by tauto
          have hf : forest l c₁ c₂ = forest1 l c₁ c₂ := by
            simp [forest1, hca]
          exact (hlt l (Nat.lt_succ_self l) c₁ hc₁ c₂ hc₂ hne).congr_forest hf
      · have hge' : ℓ + 1 ≤ l := by omega
        have hf : forest l c₁ c₂ = forest1 l c₁ c₂ := by
          have hcond : ¬(l = ℓ ∧ c₁ = a₁ ∧ c₂ = a₂) := fun h ↦ hl h.1
          simp [forest1, hcond]
        exact (hge l hge' hld c₁ hc₁ c₂ hc₂).congr_forest hf
    have hlt1 : ∀ l < ℓ, ∀ c₁ < 2 ^ l, ∀ c₂ < 2 ^ l,
        (c₁ ≠ b₁ / 2 ^ (treeDepth N - l) ∨ c₂ ≠ b₂ / 2 ^ (treeDepth N - l)) →
        BlockNodeValid adj forest1 l c₁ c₂ := by
      intro l hll c₁ hc₁ c₂ hc₂ hne
      have hf : forest l c₁ c₂ = forest1 l c₁ c₂ := by
        have hcond : ¬(l = ℓ ∧ c₁ = a₁ ∧ c₂ = a₂) := fun h ↦ by omega
        simp [forest1, hcond]
      exact (hlt l (Nat.lt_succ_of_lt hll) c₁ hc₁ c₂ hc₂ hne).congr_forest hf
    obtain ⟨hnodes, hrest⟩ := updateAncestors_spec hb₁ hb₂ ℓ (by omega) forest1 hge1 hlt1
    refine ⟨hnodes, ?_⟩
    change (recomputeInternal forest ℓ a₁ a₂).2 + (updateAncestors b₁ b₂ ℓ forest1).2 ≤ _
    rw [Finset.sum_range_succ]
    omega

/-- Fully dynamic single-edge update (insertion or deletion) on `BlockPairTree N`, returning
`(updatedTree, steps)`. -/
def BlockPairTree.update {N : ℕ} (t : BlockPairTree N) (op : ConnOp N) :
    BlockPairTree N × ℕ :=
  let e := match op with | .insert u v => canonEdge u v | .delete u v => canonEdge u v
  let adj' := applyConnOp t.adj op
  let d := treeDepth N
  let s := blockWidth N
  let b₁ := e.1.1 / s
  let b₂ := e.2.1 / s
  let leafEs := scanLeafEdges adj' b₁ b₂
  let (leafF, leafSteps) := compressLeafBFS b₁ b₂ leafEs
  let forest1 : ℕ → ℕ → ℕ → List (Fin N × Fin N) :=
    fun ℓ c₁ c₂ ↦ if ℓ = d ∧ c₁ = b₁ ∧ c₂ = b₂ then leafF else t.forest ℓ c₁ c₂
  let (forest2, ancSteps) := updateAncestors b₁ b₂ d forest1
  let (_, comp', rootSteps) := ufSpanningForest id (forest2 0 0 0)
  ({ adj := adj', forest := forest2, comp := comp' },
    s * s + leafSteps + ancSteps + rootSteps)

/-- **Worst-case `O(N · α(N))` update correctness and step bound for `BlockPairTree.update`**:
for every `N ≥ 1` and every insertion or deletion `op : ConnOp N`, `BlockPairTree.update t op`
preserves `BlockPairTree.Valid` with `adj' = applyConnOp t.adj op` in at most
`30 * N * (5 * α(6 * N) + 6)` worst-case steps. -/
theorem BlockPairTree.update_spec {N : ℕ} (hN : 0 < N) {t : BlockPairTree N} (hv : t.Valid)
    (op : ConnOp N) :
    let res := t.update op
    res.1.adj = applyConnOp t.adj op ∧
    res.1.Valid ∧
    res.2 ≤ 30 * N * (5 * Nat.inverseAckermann (6 * N) + 6) := by
  unfold BlockPairTree.update
  dsimp only
  let e := match op with | .insert u v => canonEdge u v | .delete u v => canonEdge u v
  let adj' := applyConnOp t.adj op
  let d := treeDepth N
  let s := blockWidth N
  let b₁ := e.1.1 / s
  let b₂ := e.2.1 / s
  have hadj_diff : ∀ u v : Fin N, (u ≠ e.1 ∨ v ≠ e.2) → adj' u v = t.adj u v := by
    intro u v hne
    cases op with
    | insert x y =>
      dsimp only [adj', e] at hne ⊢
      rw [applyConnOp_insert]
      have : ¬(u = (canonEdge x y).1 ∧ v = (canonEdge x y).2) := by tauto
      simp only [this, ↓reduceIte]
    | delete x y =>
      dsimp only [adj', e] at hne ⊢
      rw [applyConnOp_delete]
      have : ¬(u = (canonEdge x y).1 ∧ v = (canonEdge x y).2) := by tauto
      simp only [this, ↓reduceIte]
  have hb₁ : b₁ < 2 ^ d := by
    have h1 : e.1.1 < 2 ^ d * s := lt_of_lt_of_le e.1.2 (le_numBlocks_mul_blockWidth N)
    exact (Nat.div_lt_iff_lt_mul (blockWidth_pos N)).mpr h1
  have hb₂ : b₂ < 2 ^ d := by
    have h2 : e.2.1 < 2 ^ d * s := lt_of_lt_of_le e.2.2 (le_numBlocks_mul_blockWidth N)
    exact (Nat.div_lt_iff_lt_mul (blockWidth_pos N)).mpr h2
  let leafEs := scanLeafEdges adj' b₁ b₂
  have hleaf_end : ∀ f ∈ leafEs, EndpointsInBlocks N d b₁ b₂ f.1 f.2 := by
    intro f hf
    exact inBlockPair_endpoints ((mem_scanLeafEdges_iff adj' b₁ b₂ f.1 f.2).mp hf).2.2
  obtain ⟨hleaf_sub, hleaf_len, hleaf_eqv, hleaf_steps⟩ :=
    compressLeafBFS_spec b₁ b₂ leafEs hleaf_end
  let forest1 : ℕ → ℕ → ℕ → List (Fin N × Fin N) :=
    fun ℓ c₁ c₂ ↦ if ℓ = d ∧ c₁ = b₁ ∧ c₂ = b₂ then (compressLeafBFS b₁ b₂ leafEs).1
      else t.forest ℓ c₁ c₂
  have hdiv_anc : ∀ ℓ ≤ d, e.1.1 / levelWidth N ℓ = b₁ / 2 ^ (d - ℓ) ∧
      e.2.1 / levelWidth N ℓ = b₂ / 2 ^ (d - ℓ) := by
    intro ℓ _
    unfold levelWidth
    exact ⟨(Nat.div_div_eq_div_mul e.1.1 s (2 ^ (d - ℓ))).symm,
      (Nat.div_div_eq_div_mul e.2.1 s (2 ^ (d - ℓ))).symm⟩
  have hpres_node : ∀ ℓ ≤ d, ∀ c₁ < 2 ^ ℓ, ∀ c₂ < 2 ^ ℓ,
      (c₁ ≠ b₁ / 2 ^ (d - ℓ) ∨ c₂ ≠ b₂ / 2 ^ (d - ℓ)) →
      BlockNodeValid adj' t.forest ℓ c₁ c₂ := by
    intro ℓ hℓ c₁ hc₁ c₂ hc₂ hne
    have h0 := hv.nodes ℓ hℓ c₁ hc₁ c₂ hc₂
    refine ⟨h0.endpoints, h0.length_le, fun x y ↦ ?_⟩
    rw [h0.eqv_iff x y]
    have hrel_eq : ∀ u v : Fin N,
        (u.1 ≤ v.1 ∧ t.adj u v = true ∧ InBlockPair N ℓ c₁ c₂ u v) ↔
        (u.1 ≤ v.1 ∧ adj' u v = true ∧ InBlockPair N ℓ c₁ c₂ u v) := by
      intro u v
      by_cases huv : u = e.1 ∧ v = e.2
      · rcases huv with ⟨rfl, rfl⟩
        have h1 := hdiv_anc ℓ hℓ
        have hnot : ¬InBlockPair N ℓ c₁ c₂ e.1 e.2 := by
          intro ⟨hu, hv⟩; rcases hne with h | h
          · exact h (hu.symm.trans h1.1)
          · exact h (hv.symm.trans h1.2)
        simp [hnot]
      · have hneq : u ≠ e.1 ∨ v ≠ e.2 := by tauto
        rw [hadj_diff u v hneq]
    simp_rw [hrel_eq]
  have hge1 : ∀ ℓ, d ≤ ℓ → ℓ ≤ d → ∀ c₁ < 2 ^ ℓ, ∀ c₂ < 2 ^ ℓ,
      BlockNodeValid adj' forest1 ℓ c₁ c₂ := by
    intro ℓ hle1 hle2 c₁ hc₁ c₂ hc₂
    have hld : ℓ = d := by omega
    subst hld
    by_cases hcb : c₁ = b₁ ∧ c₂ = b₂
    · rcases hcb with ⟨rfl, rfl⟩
      have hf : forest1 d b₁ b₂ = (compressLeafBFS b₁ b₂ leafEs).1 := by simp [forest1]
      refine ⟨?_, ?_, ?_⟩
      · rw [hf]
        intro f hfmem
        rcases hleaf_sub f hfmem with h | h
        · exact hleaf_end f h
        · exact endpointsInBlocks_symm (hleaf_end (f.2, f.1) h)
      · rw [hf, levelWidth_depth]
        exact hleaf_len
      · intro x y
        rw [hf, hleaf_eqv x y]
        change Relation.EqvGen (fun u v ↦ (u, v) ∈ scanLeafEdges adj' b₁ b₂) x y ↔ _
        simp_rw [mem_scanLeafEdges_iff]
        exact Iff.rfl
    · have hf : t.forest d c₁ c₂ = forest1 d c₁ c₂ := by
        simp [forest1, hcb]
      have hne : c₁ ≠ b₁ / 2 ^ (d - d) ∨ c₂ ≠ b₂ / 2 ^ (d - d) := by
        simp only [Nat.sub_self, pow_zero, Nat.div_one]; tauto
      exact (hpres_node d (Nat.le_refl d) c₁ hc₁ c₂ hc₂ hne).congr_forest hf
  have hlt1 : ∀ ℓ < d, ∀ c₁ < 2 ^ ℓ, ∀ c₂ < 2 ^ ℓ,
      (c₁ ≠ b₁ / 2 ^ (d - ℓ) ∨ c₂ ≠ b₂ / 2 ^ (d - ℓ)) →
      BlockNodeValid adj' forest1 ℓ c₁ c₂ := by
    intro ℓ hℓ c₁ hc₁ c₂ hc₂ hne
    have hf : t.forest ℓ c₁ c₂ = forest1 ℓ c₁ c₂ := by
      have hcond : ¬(ℓ = d ∧ c₁ = b₁ ∧ c₂ = b₂) := fun h ↦ by omega
      simp [forest1, hcond]
    exact (hpres_node ℓ (Nat.le_of_lt hℓ) c₁ hc₁ c₂ hc₂ hne).congr_forest hf
  obtain ⟨hnodes2, hanc_steps⟩ := updateAncestors_spec hb₁ hb₂ d (Nat.le_refl d) forest1 hge1 hlt1
  let forest2 := (updateAncestors b₁ b₂ d forest1).1
  have hroot_valid := hnodes2 0 (Nat.zero_le _) 0 (by simp) 0 (by simp)
  obtain ⟨-, -, hcomp_es, -, hroot_steps⟩ := ufSpanningForest_spec id (forest2 0 0 0)
  have hcomp_ok : ∀ x y : Fin N,
      (ufSpanningForest id (forest2 0 0 0)).2.1 x = (ufSpanningForest id (forest2 0 0 0)).2.1 y ↔
      AdjConn adj' x y := by
    intro x y
    rw [hcomp_es x y, adjConn_iff]
    have hrel : ∀ u v : Fin N, (∃ e ∈ forest2 0 0 0, u = e.1 ∧ v = e.2) ↔ (u, v) ∈ forest2 0 0 0 :=
      fun u v ↦ ⟨fun ⟨⟨a, b⟩, h, ha, hb⟩ ↦ ha ▸ hb ▸ h, fun h ↦ ⟨(u, v), h, rfl, rfl⟩⟩
    simp_rw [id, hrel]
    rw [hroot_valid.eqv_iff x y]
    simp_rw [inBlockPair_zero, and_true]
  refine ⟨rfl, ⟨hnodes2, hcomp_ok⟩, ?_⟩
  have hss : s * s ≤ 9 * N := blockWidth_sq_le N hN
  have hs_le : s ≤ 3 * N := by
    have := levelWidth_le_three_mul N d hN
    rwa [levelWidth_depth] at this
  have hleaf_es_len : leafEs.length ≤ 9 * N := le_trans (scanLeafEdges_length_le adj' b₁ b₂) hss
  have hα_mono : ∀ ℓ, Nat.inverseAckermann (2 * levelWidth N ℓ) ≤ Nat.inverseAckermann (6 * N) :=
    fun ℓ ↦ Nat.inverseAckermann_mono (by have := levelWidth_le_three_mul N ℓ hN; omega)
  have hα_N : Nat.inverseAckermann N ≤ Nat.inverseAckermann (6 * N) :=
    Nat.inverseAckermann_mono (by omega)
  have hanc_le : (updateAncestors b₁ b₂ d forest1).2 ≤
      24 * N * (5 * Nat.inverseAckermann (6 * N) + 3) := by
    have h1 : ((Finset.range d).sum fun ℓ ↦
        4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (2 * levelWidth N ℓ) + 3)) ≤
        (Finset.range d).sum fun ℓ ↦
          4 * levelWidth N ℓ * (5 * Nat.inverseAckermann (6 * N) + 3) :=
      Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_left _ (by have := hα_mono ℓ; omega)
    rw [← Finset.sum_mul, ← Finset.mul_sum] at h1
    have hsum : (Finset.range d).sum (fun ℓ ↦ levelWidth N ℓ) ≤ 6 * N :=
      sum_levelWidth_lt_depth N hN
    have h2 : 4 * ((Finset.range d).sum fun ℓ ↦ levelWidth N ℓ) ≤ 24 * N := by omega
    exact le_trans hanc_steps (le_trans h1 (Nat.mul_le_mul_right _ h2))
  have hroot_len : (forest2 0 0 0).length ≤ 6 * N := by
    have h1 : (forest2 0 0 0).length ≤ 2 * levelWidth N 0 := hroot_valid.length_le
    have h2 := levelWidth_le_three_mul N 0 hN
    omega
  have hroot_le : (ufSpanningForest id (forest2 0 0 0)).2.2 ≤
      2 * N + 6 * N * (5 * Nat.inverseAckermann (6 * N) + 2) := by
    have h1 := Nat.mul_le_mul hroot_len (show 5 * Nat.inverseAckermann N + 2 ≤
      5 * Nat.inverseAckermann (6 * N) + 2 by omega)
    omega
  have h30 : 30 * N * (5 * Nat.inverseAckermann (6 * N) + 6) =
      24 * N * (5 * Nat.inverseAckermann (6 * N) + 3) +
      6 * N * (5 * Nat.inverseAckermann (6 * N) + 2) + 96 * N := by
    set A := Nat.inverseAckermann (6 * N)
    calc 30 * N * (5 * A + 6)
        = (24 * N + 6 * N) * (5 * A + 6) := by congr 1; omega
      _ = 24 * N * (5 * A + 6) + 6 * N * (5 * A + 6) := Nat.add_mul _ _ _
      _ = (24 * N * (5 * A + 3) + 24 * N * 3) + (6 * N * (5 * A + 2) + 6 * N * 4) := by
          have h1 : 5 * A + 6 = (5 * A + 3) + 3 := by omega
          have h2 : 5 * A + 6 = (5 * A + 2) + 4 := by omega
          rw [h1, Nat.mul_add (24 * N), ← h1, h2, Nat.mul_add (6 * N)]
      _ = 24 * N * (5 * A + 3) + 6 * N * (5 * A + 2) + 96 * N := by
          have : 24 * N * 3 = 72 * N := by rw [Nat.mul_right_comm]
          have : 6 * N * 4 = 24 * N := by rw [Nat.mul_right_comm]
          omega
  change s * s + (compressLeafBFS b₁ b₂ leafEs).2 + (updateAncestors b₁ b₂ d forest1).2 +
      (ufSpanningForest id (forest2 0 0 0)).2.2 ≤
    30 * N * (5 * Nat.inverseAckermann (6 * N) + 6)
  omega

end

end Papers.arxiv_2602_23401
