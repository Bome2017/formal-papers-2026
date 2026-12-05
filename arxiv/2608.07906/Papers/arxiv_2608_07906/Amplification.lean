module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Long Lattice Paths with No
   Three Collinear Vertices", arXiv:2608.07906, https://arxiv.org/abs/2608.07906. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_2608_07906.Words

import Mathlib.Tactic
import Papers.arxiv_2608_07906.ProbabilityBounds
import Papers.arxiv_2608_07906.AmplificationAux

/-!
# Amplification by Randomly Splitting One Letter

This module formalizes Section 4 of Samuel Korsky's
*Long Lattice Paths with No Three Collinear Vertices* (`arXiv:2608.07906`) in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2608_07906.amplification`: given `p ≥ 3`, there exist constants `c_p, C_p > 0`
  (with `c_p ≤ 1`) such that every marked 3-free word `(X, σ, ρ)` using at most `r` letters with
  `X.length ≥ C_p * ρ⁻¹ ^ 2` yields a marked 3-free word `(Y, τ, c_p * ρ)` over a finite
  alphabet `α'` of size at most `r + p + 1` satisfying
  `c_p * ρ ^ p * X.length ^ p ≤ Y.length ≤ X.length ^ p`.

## Source correspondence

- Proposition (`prop:amplification`, `Lattice.tex`, lines 407–571):
  `Papers.arxiv_2608_07906.amplification`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Finset Real

namespace Papers.arxiv_2608_07906

/-! ### 1. Complete-block decomposition and candidate survival bound -/

private def completeBlocks (g B_count m₀ m₁ : ℕ) : Finset (Fin B_count) :=
  Finset.univ.filter (fun B => m₀ ≤ B.1 * g ∧ (B.1 + 1) * g ≤ m₁)

private lemma completeBlocks_disjoint {g B_count m₀ m₁ m₂ : ℕ} (hg : 1 ≤ g) :
    Disjoint (completeBlocks g B_count m₀ m₁) (completeBlocks g B_count m₁ m₂) := by
  rw [Finset.disjoint_left]
  intro B hB1 hB2
  rw [completeBlocks, Finset.mem_filter] at hB1 hB2
  have h1 := hB1.2.2
  have h2 := hB2.2.1
  have : B.1 * g < (B.1 + 1) * g := by nlinarith
  omega

private lemma card_completeBlocks_ge {g B_count m₀ m₁ a s K : ℕ} (hg : 1 ≤ g)
    (hm₁_eq : m₁ = m₀ + a * s) (hm₁_lt : m₁ < B_count * g)
    (hKs : K * g ≤ s) (ha : 1 ≤ a) (hK : 3 ≤ K) :
    (K - 1) * a ≤ (completeBlocks g B_count m₀ m₁).card := by
  let q₀ := (m₀ + g - 1) / g
  let q₁ := m₁ / g
  have hq0_le : ∀ b : ℕ, m₀ ≤ b * g ↔ q₀ ≤ b := by
    intro b
    dsimp [q₀]
    constructor
    · intro h
      have h' : m₀ + g - 1 ≤ b * g + (g - 1) := by omega
      calc (m₀ + g - 1) / g ≤ (b * g + (g - 1)) / g := Nat.div_le_div_right h'
        _ = (g - 1 + b * g) / g := by ring_nf
        _ = (g - 1) / g + b := Nat.add_mul_div_right (g - 1) b hg
        _ = 0 + b := by rw [Nat.div_eq_of_lt (by omega)]
        _ = b := zero_add b
    · intro h
      have hmul : q₀ * g ≤ b * g := Nat.mul_le_mul_right g h
      have h1 : m₀ ≤ q₀ * g := by
        have hlt := Nat.lt_div_mul_add (a := m₀ + g - 1) hg
        dsimp [q₀]
        omega
      omega
  have hq1_le : ∀ b : ℕ, (b + 1) * g ≤ m₁ ↔ b + 1 ≤ q₁ :=
    fun b => (Nat.le_div_iff_mul_le hg).symm
  have hq1_lt : q₁ < B_count := (Nat.div_lt_iff_lt_mul hg).mpr hm₁_lt
  have hcard : (completeBlocks g B_count m₀ m₁).card = q₁ - q₀ := by
    have hbij : (completeBlocks g B_count m₀ m₁).card = (Finset.Ico q₀ q₁).card := by
      refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
      · intro B hB
        rw [completeBlocks, Finset.mem_filter] at hB
        exact Finset.mem_Ico.mpr ⟨(hq0_le B.1).mp hB.2.1, by have := (hq1_le B.1).mp hB.2.2; omega⟩
      · intro B₁ _ B₂ _ h12; exact Fin.ext h12
      · intro b hb
        rw [Finset.mem_Ico] at hb
        refine ⟨⟨b, hb.2.trans hq1_lt⟩, ?_, rfl⟩
        rw [completeBlocks, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hq0_le b).mpr hb.1, (hq1_le b).mpr hb.2⟩
    rw [hbij, Nat.card_Ico]
  rw [hcard]
  have hq0_mul : q₀ * g ≤ m₀ + g - 1 := Nat.div_mul_le_self (m₀ + g - 1) g
  have hq1_mul : m₁ ≤ q₁ * g + (g - 1) := by
    have hdm := Nat.div_add_mod m₁ g
    have hmod : m₁ % g ≤ g - 1 := Nat.le_pred_of_lt (Nat.mod_lt m₁ hg)
    dsimp [q₁]
    nlinarith
  have has : K * a * g ≤ a * s := by
    calc K * a * g = a * (K * g) := by ring
      _ ≤ a * s := Nat.mul_le_mul_left a hKs
  have hq0_z : (q₀ : ℤ) * (g : ℤ) ≤ (m₀ : ℤ) + (g : ℤ) - 1 := by
    have h1 := Int.ofNat_le.mpr hq0_mul
    push_cast [show 1 ≤ m₀ + g by omega] at h1
    exact h1
  have hq1_z : (m₁ : ℤ) ≤ (q₁ : ℤ) * (g : ℤ) + (g : ℤ) - 1 := by
    have h1 := Int.ofNat_le.mpr hq1_mul
    push_cast [hg] at h1
    linarith
  have hm1_z : (m₁ : ℤ) = (m₀ : ℤ) + (a : ℤ) * (s : ℤ) := by exact_mod_cast hm₁_eq
  have has_z : (K : ℤ) * (a : ℤ) * (g : ℤ) ≤ (a : ℤ) * (s : ℤ) := by exact_mod_cast has
  have hKa_ge1 : 1 ≤ K * a := Nat.mul_pos (by omega) ha
  have hKag_z : ((K * a - 1 : ℕ) : ℤ) * (g : ℤ) = (K : ℤ) * (a : ℤ) * (g : ℤ) - (g : ℤ) := by
    rw [Nat.cast_sub hKa_ge1, Nat.cast_mul, Nat.cast_one]
    ring
  have hdiff_z : ((K * a - 1 : ℕ) : ℤ) * (g : ℤ) < ((q₁ : ℤ) - (q₀ : ℤ) + 1) * (g : ℤ) := by
    rw [hKag_z]
    linarith
  have hmul_pos : 0 < ((q₁ : ℤ) - (q₀ : ℤ) + 1) * (g : ℤ) :=
    lt_of_le_of_lt (by positivity) hdiff_z
  have hq01_z : 0 < (q₁ : ℤ) - (q₀ : ℤ) + 1 :=
    pos_of_mul_pos_left hmul_pos (by positivity : 0 ≤ (g : ℤ))
  have hq01 : q₀ ≤ q₁ + 1 := by clear hdiff_z hq0_z hq1_z hm1_z has_z hKag_z; omega
  have hdiff_mul : (K * a - 1) * g < (q₁ - q₀ + 1) * g := by
    have hcast : ((q₁ - q₀ + 1 : ℕ) : ℤ) = (q₁ : ℤ) - (q₀ : ℤ) + 1 := by
      clear hdiff_z hq0_z hq1_z hm1_z has_z hKag_z; omega
    rw [← hcast] at hdiff_z
    exact_mod_cast hdiff_z
  have hlt : K * a - 1 < q₁ - q₀ + 1 := lt_of_mul_lt_mul_right hdiff_mul (Nat.zero_le g)
  have hle1 : K * a - 1 ≤ q₁ - q₀ := by
    clear hdiff_z hq0_z hq1_z hm1_z has_z hKag_z; omega
  have hle2 : (K - 1) * a ≤ K * a - 1 := by
    have hmul : (K - 1) * a + a = K * a := by
      conv_lhs => rhs; rw [← one_mul a]
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    clear hdiff_z hq0_z hq1_z hm1_z has_z hKag_z hlt hle1
    omega
  exact hle2.trans hle1

private lemma completeBlocks_interval_decomp
    (p g u h B_count : ℕ) (hp : 1 ≤ p) (hug : (p + 1) * u ≤ g) (hpu : p * h ≤ u)
    (hg : 1 ≤ g) (hB : 0 < B_count)
    (ω : Fin B_count → Fin p → uniformSymmFinset h)
    {m₀ m₁ : ℕ} (idx : Fin p) :
    (((Finset.Ico m₀ m₁).filter
      (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) =
        idx.castSucc)).card : ℤ) =
      (completeBlocks g B_count m₀ m₁).card * (u : ℤ) +
        (∑ B ∈ completeBlocks g B_count m₀ m₁, (ω B idx).1) +
        (((Finset.Ico m₀ m₁ \ (completeBlocks g B_count m₀ m₁).biUnion
            (fun B => Finset.Ico (B.1 * g) ((B.1 + 1) * g))).filter
          (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) =
            idx.castSucc)).card : ℤ) := by
  let CB := completeBlocks g B_count m₀ m₁
  let inner := CB.biUnion (fun B => Finset.Ico (B.1 * g) ((B.1 + 1) * g))
  let outer := Finset.Ico m₀ m₁ \ inner
  have hinner_sub : inner ⊆ Finset.Ico m₀ m₁ := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨B, hBmem, hkB⟩
    dsimp only [CB] at hBmem
    rw [completeBlocks, Finset.mem_filter] at hBmem
    rw [Finset.mem_Ico] at hkB ⊢
    exact ⟨hBmem.2.1.trans hkB.1, hkB.2.trans_le hBmem.2.2⟩
  have hpart : Finset.Ico m₀ m₁ = inner ∪ outer := (Finset.union_sdiff_of_subset hinner_sub).symm
  have hdisj_io : Disjoint inner outer := disjoint_sdiff_self_right
  have hfilt_union :
      ((Finset.Ico m₀ m₁).filter
        (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) =
          idx.castSucc)).card =
      (inner.filter
        (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) =
          idx.castSucc)).card +
      (outer.filter
        (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) =
          idx.castSucc)).card := by
    rw [hpart, Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_filter_filter hdisj_io
  have hdisj_cb : (CB : Set (Fin B_count)).PairwiseDisjoint
      (fun B => (Finset.Ico (B.1 * g) ((B.1 + 1) * g)).filter
        (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) =
          idx.castSucc)) := by
    intro B₁ _ B₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hk1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hk2).1
    have hval : B₁.1 ≠ B₂.1 := fun h_eq => hne (Fin.ext h_eq)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have : (B₁.1 + 1) * g ≤ B₂.1 * g := Nat.mul_le_mul_right g hlt
      omega
    · have : (B₂.1 + 1) * g ≤ B₁.1 * g := Nat.mul_le_mul_right g hgt
      omega
  have hinner_eq :
      (inner.filter
        (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) =
          idx.castSucc)).card =
      ∑ B ∈ CB, blockCounts p g u h (ω B) idx.castSucc := by
    rw [show inner.filter (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩)
        (k % g) = idx.castSucc) = CB.biUnion (fun B => (Finset.Ico (B.1 * g) ((B.1 + 1) * g)).filter
        (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) =
          idx.castSucc)) from Finset.filter_biUnion _ _ _]
    rw [Finset.card_biUnion hdisj_cb]
    refine Finset.sum_congr rfl fun B _ => ?_
    exact card_Ico_blockLetter hp hg hug hpu hB ω B idx.castSucc
  have hcast : ((inner.filter
      (fun k => blockLetter p g u h (ω ⟨(k / g) % B_count, Nat.mod_lt _ hB⟩) (k % g) =
        idx.castSucc)).card : ℤ) =
      (CB.card : ℤ) * (u : ℤ) + ∑ B ∈ CB, (ω B idx).1 := by
    rw [hinner_eq]
    push_cast
    have hcongr : ∀ B ∈ CB,
        ((blockCounts p g u h (ω B) idx.castSucc : ℕ) : ℤ) = (u : ℤ) + (ω B idx).1 :=
      fun B _ => blockCounts_castSucc hp hpu (ω B) idx
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hfilt_union]
  push_cast
  rw [hcast]

private lemma outer_block_not_mem {g B_count m₀ m₁ m₂ : ℕ} (hg : 1 ≤ g)
    (hm₁₂ : m₁ ≤ m₂) (hm₂_lt : m₂ < B_count * g) (hB : 0 < B_count) :
    (∀ k ∈ Finset.Ico m₀ m₁ \ (completeBlocks g B_count m₀ m₁).biUnion
        (fun B => Finset.Ico (B.1 * g) ((B.1 + 1) * g)),
      (⟨(k / g) % B_count, Nat.mod_lt _ hB⟩ : Fin B_count) ∉
        completeBlocks g B_count m₀ m₁ ∪ completeBlocks g B_count m₁ m₂) ∧
    (∀ k ∈ Finset.Ico m₁ m₂ \ (completeBlocks g B_count m₁ m₂).biUnion
        (fun B => Finset.Ico (B.1 * g) ((B.1 + 1) * g)),
      (⟨(k / g) % B_count, Nat.mod_lt _ hB⟩ : Fin B_count) ∉
        completeBlocks g B_count m₀ m₁ ∪ completeBlocks g B_count m₁ m₂) := by
  have hk_mod : ∀ k < m₂, (k / g) % B_count = k / g := fun k hk => by
    apply Nat.mod_eq_of_lt
    exact (Nat.div_lt_iff_lt_mul hg).mpr (hk.trans hm₂_lt)
  constructor
  · intro k hk hmem
    rw [Finset.mem_sdiff] at hk
    have hk_Ico := Finset.mem_Ico.mp hk.1
    have hdiv_eq : (k / g) % B_count = k / g := hk_mod k (hk_Ico.2.trans_le hm₁₂)
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rw [completeBlocks, Finset.mem_filter] at h1
      rcases h1 with ⟨_, h1a, h1b⟩
      apply hk.2
      refine Finset.mem_biUnion.mpr ⟨⟨(k / g) % B_count, Nat.mod_lt _ hB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h1a, h1b⟩⟩, Finset.mem_Ico.mpr ?_⟩
      change (k / g) % B_count * g ≤ k ∧ k < ((k / g) % B_count + 1) * g
      rw [hdiv_eq, Nat.succ_mul]
      exact ⟨Nat.div_mul_le_self k g, Nat.lt_div_mul_add hg⟩
    · rw [completeBlocks, Finset.mem_filter] at h2
      rcases h2 with ⟨_, h2a, _⟩
      change m₁ ≤ (k / g) % B_count * g at h2a
      rw [hdiv_eq] at h2a
      have hk_ge : (k / g) * g ≤ k := Nat.div_mul_le_self k g
      omega
  · intro k hk hmem
    rw [Finset.mem_sdiff] at hk
    have hk_Ico := Finset.mem_Ico.mp hk.1
    have hdiv_eq : (k / g) % B_count = k / g := hk_mod k hk_Ico.2
    rcases Finset.mem_union.mp hmem with h1 | h2
    · rw [completeBlocks, Finset.mem_filter] at h1
      rcases h1 with ⟨_, _, h1b⟩
      change ((k / g) % B_count + 1) * g ≤ m₁ at h1b
      rw [hdiv_eq, Nat.succ_mul] at h1b
      have hk_lt : k < (k / g) * g + g := Nat.lt_div_mul_add hg
      omega
    · rw [completeBlocks, Finset.mem_filter] at h2
      rcases h2 with ⟨_, h2a, h2b⟩
      apply hk.2
      refine Finset.mem_biUnion.mpr ⟨⟨(k / g) % B_count, Nat.mod_lt _ hB⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h2a, h2b⟩⟩, Finset.mem_Ico.mpr ?_⟩
      change (k / g) % B_count * g ≤ k ∧ k < ((k / g) % B_count + 1) * g
      rw [hdiv_eq, Nat.succ_mul]
      exact ⟨Nat.div_mul_le_self k g, Nat.lt_div_mul_add hg⟩

private def splitBlockEquiv {B_count : ℕ} (p h : ℕ) (I_blk J_blk : Finset (Fin B_count))
    (hdisj : Disjoint I_blk J_blk) :
    (Fin B_count → Fin p → uniformSymmFinset h) ≃
      (↥(Finset.univ \ (I_blk ∪ J_blk)) → Fin p → uniformSymmFinset h) ×
        (Fin p → (↥I_blk → uniformSymmFinset h) × (↥J_blk → uniformSymmFinset h)) where
  toFun ω :=
    (fun B idx => ω B.1 idx,
     fun idx => (fun B => ω B.1 idx, fun B => ω B.1 idx))
  invFun p_pair B idx :=
    if hI : B ∈ I_blk then (p_pair.2 idx).1 ⟨B, hI⟩
    else if hJ : B ∈ J_blk then (p_pair.2 idx).2 ⟨B, hJ⟩
    else p_pair.1 ⟨B, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hI, hJ]⟩⟩ idx
  left_inv ω := by
    funext B idx
    by_cases hI : B ∈ I_blk
    · simp [hI]
    · by_cases hJ : B ∈ J_blk
      · simp [hI, hJ]
      · simp [hI, hJ]
  right_inv p_pair := by
    rcases p_pair with ⟨ω_out, ω_in⟩
    refine Prod.ext ?_ ?_
    · funext B idx
      have hB_not : B.1 ∉ I_blk ∪ J_blk := (Finset.mem_sdiff.mp B.2).2
      have h1 : B.1 ∉ I_blk := fun h => hB_not (Finset.mem_union_left _ h)
      have h2 : B.1 ∉ J_blk := fun h => hB_not (Finset.mem_union_right _ h)
      simp [h1, h2]
    · funext idx
      refine Prod.ext ?_ ?_
      · funext B
        simp [B.2]
      · funext B
        have h1 : B.1 ∉ I_blk := Finset.disjoint_right.mp hdisj B.2
        simp [h1, B.2]

private def evalOutBlock {B_count p h : ℕ} (S_out : Finset (Fin B_count))
    (ω_out : ↥S_out → Fin p → uniformSymmFinset h) (B : Fin B_count) (idx : Fin p) :
    uniformSymmFinset h :=
  if hB_mem : B ∈ S_out then ω_out ⟨B, hB_mem⟩ idx
  else ⟨0, zero_mem_uniformSymmFinset h⟩

private lemma badPair_candidate_card_bound {α : Type*} [DecidableEq α]
    {X : List α} {σ : α} {p g u h B_count ℓ N : ℕ}
    (hp : 1 ≤ p) (hg : 1 ≤ g) (hh : 1 ≤ h) (hug : (p + 1) * u ≤ g) (hpu : p * h ≤ u)
    (hB : B_count = (ℓ * X.count σ) / g + 1) (hB_pos : 0 < B_count)
    (hN_eq : N = ℓ * (X.length + 1)) (hKs : 4 * g ≤ X.count σ)
    (C_w : ℝ)
    (hCw : ∀ {γ δ : Type} [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ]
      {h' a' b' : ℕ}, 1 ≤ h' → 1 ≤ a' → 1 ≤ b' →
      1 ≤ Fintype.card γ → 1 ≤ Fintype.card δ → ∀ z : ℤ,
      ((Finset.univ.filter
        (fun f : (γ → uniformSymmFinset h') × (δ → uniformSymmFinset h') =>
          (b' : ℤ) * (∑ x, (f.1 x).1) - (a' : ℤ) * (∑ y, (f.2 y).1) = z)).card : ℝ) ≤
        (Fintype.card ((γ → uniformSymmFinset h') × (δ → uniformSymmFinset h')) : ℝ) *
          (C_w * (1 / ((h' : ℝ) ^ 2 *
              Real.sqrt ((Fintype.card γ : ℝ) * (Fintype.card δ : ℝ))) +
            ((Nat.gcd a' b' : ℕ) : ℝ) /
              ((h' : ℝ) * Real.sqrt ((a' : ℝ) ^ 2 * (Fintype.card δ : ℝ) +
                (b' : ℝ) ^ 2 * (Fintype.card γ : ℝ))))))
    {i a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hik : i + (a + b) * (X.length + 1) ≤ N)
    [DecidablePred (fun ω : Fin B_count → Fin p → uniformSymmFinset h =>
      IsBadPair (List.ofFn (fun t : Fin N =>
        splitLetter X σ p g u h B_count hB_pos ω t.1))
        i (i + a * (X.length + 1)) (i + (a + b) * (X.length + 1)))] :
    ((Finset.univ.filter (fun ω : Fin B_count → Fin p → uniformSymmFinset h =>
      IsBadPair (List.ofFn (fun t : Fin N =>
        splitLetter X σ p g u h B_count hB_pos ω t.1))
        i (i + a * (X.length + 1)) (i + (a + b) * (X.length + 1)))).card : ℝ) ≤
      (Fintype.card (Fin B_count → Fin p → uniformSymmFinset h) : ℝ) *
        (C_w * (1 / ((h : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ))) +
          ((Nat.gcd a b : ℕ) : ℝ) /
            ((h : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))))) ^ p := by
  classical
  let M := X.length + 1
  let j := i + a * M
  let k := j + b * M
  have hk_eq : i + (a + b) * M = k := by dsimp [j, k]; ring
  have hk_le_N : k ≤ N := by rw [← hk_eq]; exact hik
  let m₀ := sigmaRank X σ i
  let m₁ := sigmaRank X σ j
  let m₂ := sigmaRank X σ k
  have hm₁_eq : m₁ = m₀ + a * X.count σ := sigmaRank_add_mul X σ i a
  have hm₂_eq : m₂ = m₁ + b * X.count σ := sigmaRank_add_mul X σ j b
  have hm₂_le : m₂ ≤ ℓ * X.count σ := by
    calc m₂ ≤ sigmaRank X σ N := sigmaRank_mono X σ hk_le_N
      _ = ℓ * X.count σ := by rw [hN_eq]; exact sigmaRank_mul X σ ℓ
  have hm₂_lt : m₂ < B_count * g := by
    rw [hB]
    have hlt := Nat.lt_div_mul_add (a := ℓ * X.count σ) hg
    rw [Nat.add_mul, one_mul]
    exact lt_of_le_of_lt hm₂_le hlt
  have hm₁_lt : m₁ < B_count * g := lt_of_le_of_lt (by omega) hm₂_lt
  let I_blk := completeBlocks g B_count m₀ m₁
  let J_blk := completeBlocks g B_count m₁ m₂
  have hIJ_disj : Disjoint I_blk J_blk := completeBlocks_disjoint hg
  have hqI_ge : a ≤ I_blk.card := by
    have h1 := card_completeBlocks_ge (K := 4) hg hm₁_eq hm₁_lt hKs ha (by decide)
    have h2 : a ≤ (4 - 1) * a := by omega
    exact h2.trans h1
  have hqJ_ge : b ≤ J_blk.card := by
    have h1 := card_completeBlocks_ge (K := 4) hg hm₂_eq hm₂_lt hKs hb (by decide)
    have h2 : b ≤ (4 - 1) * b := by omega
    exact h2.trans h1
  have hqI_pos : 1 ≤ Fintype.card ↥I_blk := by
    rw [Fintype.card_coe]; exact ha.trans hqI_ge
  have hqJ_pos : 1 ≤ Fintype.card ↥J_blk := by
    rw [Fintype.card_coe]; exact hb.trans hqJ_ge
  let S_out := Finset.univ \ (I_blk ∪ J_blk)
  let Out := ↥S_out → Fin p → uniformSymmFinset h
  let Slice := (↥I_blk → uniformSymmFinset h) × (↥J_blk → uniformSymmFinset h)
  let splitΩ := splitBlockEquiv p h I_blk J_blk hIJ_disj
  let outerI :=
    Finset.Ico m₀ m₁ \ I_blk.biUnion (fun B => Finset.Ico (B.1 * g) ((B.1 + 1) * g))
  let outerJ :=
    Finset.Ico m₁ m₂ \ J_blk.biUnion (fun B => Finset.Ico (B.1 * g) ((B.1 + 1) * g))
  have h_outer := outer_block_not_mem (m₀ := m₀) (m₁ := m₁) (m₂ := m₂) hg
    (by omega) hm₂_lt hB_pos
  let outCntI (ω_out : Out) (idx : Fin p) : ℤ :=
    ((outerI.filter (fun k' => blockLetter p g u h
      (evalOutBlock S_out ω_out ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩) (k' % g) =
        idx.castSucc)).card : ℤ)
  let outCntJ (ω_out : Out) (idx : Fin p) : ℤ :=
    ((outerJ.filter (fun k' => blockLetter p g u h
      (evalOutBlock S_out ω_out ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩) (k' % g) =
        idx.castSucc)).card : ℤ)
  let z_target (ω_out : Out) (idx : Fin p) : ℤ :=
    (a : ℤ) * ((J_blk.card : ℤ) * (u : ℤ) + outCntJ ω_out idx) -
      (b : ℤ) * ((I_blk.card : ℤ) * (u : ℤ) + outCntI ω_out idx)
  have h_imp : ∀ ω : Fin B_count → Fin p → uniformSymmFinset h,
      IsBadPair (List.ofFn (fun t : Fin N => splitLetter X σ p g u h B_count hB_pos ω t.1))
        i j k →
      ∀ idx : Fin p,
        (b : ℤ) * (∑ B : ↥I_blk, (((splitΩ ω).2 idx).1 B).1) -
          (a : ℤ) * (∑ B : ↥J_blk, (((splitΩ ω).2 idx).2 B).1) =
          z_target (splitΩ ω).1 idx := by
    intro ω hbad idx
    have hinf := (isBadPair_ofFn_iff N (splitLetter X σ p g u h B_count hB_pos ω) i j k).mp hbad
    rcases hinf with ⟨_, _, _, _, _, hcnt⟩
    have hidx := hcnt (some (Sum.inl idx.castSucc))
    have hji_eq : j - i = a * M := by dsimp [j]; omega
    have hkj_eq : k - j = b * M := by dsimp [k]; omega
    rw [hji_eq, hkj_eq, infIntervalCount_splitLetter_inl X σ p g u h B_count hB_pos ω (by omega),
      infIntervalCount_splitLetter_inl X σ p g u h B_count hB_pos ω (by omega)] at hidx
    have hM_ne : (M : ℤ) ≠ 0 := by dsimp [M]; positivity
    have hidx_z : (b : ℤ) * (((Finset.Ico m₀ m₁).filter (fun k' => blockLetter p g u h
        (ω ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩) (k' % g) = idx.castSucc)).card : ℤ) =
        (a : ℤ) * (((Finset.Ico m₁ m₂).filter (fun k' => blockLetter p g u h
        (ω ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩) (k' % g) = idx.castSucc)).card : ℤ) := by
      have h1 : ((M : ℤ) * ((b : ℤ) * (((Finset.Ico m₀ m₁).filter (fun k' => blockLetter p g u h
          (ω ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩) (k' % g) = idx.castSucc)).card : ℤ))) =
          ((M : ℤ) * ((a : ℤ) * (((Finset.Ico m₁ m₂).filter (fun k' => blockLetter p g u h
          (ω ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩) (k' % g) = idx.castSucc)).card : ℤ))) := by
        have hz := congrArg (Nat.cast (R := ℤ)) hidx
        push_cast at hz ⊢
        linarith
      exact mul_left_cancel₀ hM_ne h1
    have hdecompI := completeBlocks_interval_decomp p g u h B_count hp hug hpu hg hB_pos ω idx
      (m₀ := m₀) (m₁ := m₁)
    have hdecompJ := completeBlocks_interval_decomp p g u h B_count hp hug hpu hg hB_pos ω idx
      (m₀ := m₁) (m₁ := m₂)
    have houtI_eq :
        (((outerI.filter (fun k' => blockLetter p g u h
          (ω ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩) (k' % g) = idx.castSucc)).card : ℤ)) =
        outCntI (splitΩ ω).1 idx := by
      dsimp only [outCntI]
      refine congrArg (Nat.cast (R := ℤ))
        (congrArg Finset.card (Finset.filter_congr fun k' hk' => ?_))
      have hnot := h_outer.1 k' hk'
      have hS : (⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩ : Fin B_count) ∈ S_out :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      have heval : evalOutBlock S_out (splitΩ ω).1 ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩ =
          ω ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩ := by
        funext idx'
        simp [evalOutBlock, hS, splitΩ, splitBlockEquiv]
      rw [heval]
    have houtJ_eq :
        (((outerJ.filter (fun k' => blockLetter p g u h
          (ω ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩) (k' % g) = idx.castSucc)).card : ℤ)) =
        outCntJ (splitΩ ω).1 idx := by
      dsimp only [outCntJ]
      refine congrArg (Nat.cast (R := ℤ))
        (congrArg Finset.card (Finset.filter_congr fun k' hk' => ?_))
      have hnot := h_outer.2 k' hk'
      have hS : (⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩ : Fin B_count) ∈ S_out :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      have heval : evalOutBlock S_out (splitΩ ω).1 ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩ =
          ω ⟨(k' / g) % B_count, Nat.mod_lt _ hB_pos⟩ := by
        funext idx'
        simp [evalOutBlock, hS, splitΩ, splitBlockEquiv]
      rw [heval]
    have hsumI_eq : ∑ B ∈ I_blk, (ω B idx).1 =
        ∑ B ∈ I_blk.attach, (((splitΩ ω).2 idx).1 B).1 :=
      (Finset.sum_attach I_blk (fun B => (ω B idx).1)).symm
    have hsumJ_eq : ∑ B ∈ J_blk, (ω B idx).1 =
        ∑ B ∈ J_blk.attach, (((splitΩ ω).2 idx).2 B).1 :=
      (Finset.sum_attach J_blk (fun B => (ω B idx).1)).symm
    dsimp [z_target]
    rw [← hsumI_eq, ← hsumJ_eq]
    rw [hdecompI, hdecompJ, houtI_eq, houtJ_eq] at hidx_z
    linarith
  let GoodPairSet := Finset.univ.filter (fun p_pair : Out × (Fin p → Slice) =>
    ∀ idx : Fin p, (b : ℤ) * (∑ B : ↥I_blk, ((p_pair.2 idx).1 B).1) -
      (a : ℤ) * (∑ B : ↥J_blk, ((p_pair.2 idx).2 B).1) = z_target p_pair.1 idx)
  have hbad_le :
      (Finset.univ.filter (fun ω : Fin B_count → Fin p → uniformSymmFinset h =>
        IsBadPair (List.ofFn (fun t : Fin N =>
          splitLetter X σ p g u h B_count hB_pos ω t.1)) i j k)).card ≤
      GoodPairSet.card := by
    refine Finset.card_le_card_of_injOn (fun ω => splitΩ ω) ?_ ?_
    · intro ω hω
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, GoodPairSet] at hω ⊢
      exact h_imp ω hω
    · intro ω₁ _ ω₂ _ h_eq
      exact splitΩ.injective h_eq
  let FiberFinset : Out → Finset (Fin p → Slice) := fun ω_out =>
    Finset.univ.filter (fun u_in : Fin p → Slice =>
      ∀ idx : Fin p, (b : ℤ) * (∑ B : ↥I_blk, ((u_in idx).1 B).1) -
        (a : ℤ) * (∑ B : ↥J_blk, ((u_in idx).2 B).1) = z_target ω_out idx)
  have hgood_sum : GoodPairSet.card = ∑ ω_out : Out, (FiberFinset ω_out).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p_pair _ => ⟨p_pair.1, p_pair.2⟩) ?_ ?_ ?_
    · intro p_pair hp_mem
      simp only [GoodPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp_mem
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, FiberFinset, Finset.mem_filter]
      exact hp_mem
    · intro p₁ _ p₂ _ h12
      exact Prod.ext (congrArg Sigma.fst h12) (eq_of_heq (Sigma.ext_iff.mp h12).2)
    · rintro ⟨ω_out, u_in⟩ hu
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, FiberFinset, Finset.mem_filter] at hu
      exact ⟨(ω_out, u_in), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩, rfl⟩
  let boundAB : ℝ := C_w * (1 / ((h : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ))) +
    ((Nat.gcd a b : ℕ) : ℝ) /
      ((h : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))))
  have hCw_pos : 0 ≤ C_w := by
    have h0 := hCw hh ha hb hqI_pos hqJ_pos 0
    have hSlice_ne : Nonempty Slice :=
      ⟨(fun _ => ⟨0, zero_mem_uniformSymmFinset h⟩, fun _ => ⟨0, zero_mem_uniformSymmFinset h⟩)⟩
    have hcard_pos : (0 : ℝ) < Fintype.card Slice := Nat.cast_pos.mpr Fintype.card_pos
    by_contra hlt
    push Not at hlt
    have : (0 : ℝ) <
        (1 / ((h : ℝ) ^ 2 * Real.sqrt ((Fintype.card ↥I_blk : ℝ) * (Fintype.card ↥J_blk : ℝ))) +
        ((Nat.gcd a b : ℕ) : ℝ) / ((h : ℝ) * Real.sqrt ((a : ℝ) ^ 2 * (Fintype.card ↥J_blk : ℝ) +
        (b : ℝ) ^ 2 * (Fintype.card ↥I_blk : ℝ)))) := by positivity
    have hneg : (Fintype.card Slice : ℝ) * (C_w * _) < 0 :=
      mul_neg_of_pos_of_neg hcard_pos (mul_neg_of_neg_of_pos hlt this)
    have hnonneg : (0 : ℝ) ≤ (Finset.univ.filter (fun f : Slice =>
        (b : ℤ) * (∑ x, (f.1 x).1) - (a : ℤ) * (∑ y, (f.2 y).1) = 0)).card :=
      Nat.cast_nonneg _
    linarith
  have hbound_nonneg : 0 ≤ boundAB := mul_nonneg hCw_pos (by positivity)
  have hfiber_le : ∀ ω_out : Out,
      ((FiberFinset ω_out).card : ℝ) ≤ (Fintype.card (Fin p → Slice) : ℝ) * boundAB ^ p := by
    intro ω_out
    let SliceGood : Fin p → Finset Slice := fun idx =>
      Finset.univ.filter (fun s : Slice =>
        (b : ℤ) * (∑ B : ↥I_blk, (s.1 B).1) - (a : ℤ) * (∑ B : ↥J_blk, (s.2 B).1) =
          z_target ω_out idx)
    have hpi_eq : (FiberFinset ω_out).card = ∏ idx : Fin p, (SliceGood idx).card := by
      have h1 : (FiberFinset ω_out).card =
          Fintype.card {u_in : Fin p → Slice // ∀ idx : Fin p, u_in idx ∈ SliceGood idx} := by
        rw [Fintype.card_subtype]
        congr 1
        ext u_in
        simp only [FiberFinset, SliceGood, Finset.mem_filter, Finset.mem_univ, true_and]
      have h2 : Fintype.card {u_in : Fin p → Slice // ∀ idx : Fin p, u_in idx ∈ SliceGood idx} =
          Fintype.card (∀ idx : Fin p, ↥(SliceGood idx)) := by
        refine Fintype.card_congr ?_
        exact
          { toFun := fun u idx => ⟨u.1 idx, u.2 idx⟩
            invFun := fun f => ⟨fun idx => (f idx).1, fun idx => (f idx).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1, h2, Fintype.card_pi]
      simp_rw [Fintype.card_coe]
    have hslice_le : ∀ idx : Fin p,
        ((SliceGood idx).card : ℝ) ≤ (Fintype.card Slice : ℝ) * boundAB := by
      intro idx
      have hCw_idx := hCw hh ha hb hqI_pos hqJ_pos (z_target ω_out idx)
      have ha_le : (a : ℝ) ≤ (Fintype.card ↥I_blk : ℝ) := by
        rw [Fintype.card_coe]; exact_mod_cast hqI_ge
      have hb_le : (b : ℝ) ≤ (Fintype.card ↥J_blk : ℝ) := by
        rw [Fintype.card_coe]; exact_mod_cast hqJ_ge
      have hsqrt_ab :
          Real.sqrt ((a : ℝ) * (b : ℝ)) ≤
            Real.sqrt ((Fintype.card ↥I_blk : ℝ) * (Fintype.card ↥J_blk : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul ha_le hb_le (by positivity) (by positivity))
      have hsqrt_sum :
          Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ))) ≤
            Real.sqrt ((a : ℝ) ^ 2 * (Fintype.card ↥J_blk : ℝ) +
              (b : ℝ) ^ 2 * (Fintype.card ↥I_blk : ℝ)) := by
        refine Real.sqrt_le_sqrt ?_
        have : (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) =
            (a : ℝ) ^ 2 * (b : ℝ) + (b : ℝ) ^ 2 * (a : ℝ) := by ring
        rw [this]
        gcongr
      have hmono_b :
          C_w * (1 / ((h : ℝ) ^ 2 *
              Real.sqrt ((Fintype.card ↥I_blk : ℝ) * (Fintype.card ↥J_blk : ℝ))) +
            ((Nat.gcd a b : ℕ) : ℝ) /
              ((h : ℝ) * Real.sqrt ((a : ℝ) ^ 2 * (Fintype.card ↥J_blk : ℝ) +
                (b : ℝ) ^ 2 * (Fintype.card ↥I_blk : ℝ)))) ≤ boundAB := by
        dsimp [boundAB]
        gcongr
      refine hCw_idx.trans (mul_le_mul_of_nonneg_left hmono_b (by positivity))
    rw [hpi_eq]
    push_cast
    calc (∏ idx : Fin p, ((SliceGood idx).card : ℝ))
        ≤ ∏ _idx : Fin p, ((Fintype.card Slice : ℝ) * boundAB) := by
          gcongr
          exact hslice_le _
      _ = ((Fintype.card Slice : ℝ) * boundAB) ^ p := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (Fintype.card (Fin p → Slice) : ℝ) * boundAB ^ p := by
          rw [mul_pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  have hgood_le :
      (GoodPairSet.card : ℝ) ≤
        (Fintype.card (Fin B_count → Fin p → uniformSymmFinset h) : ℝ) * boundAB ^ p := by
    rw [hgood_sum]
    push_cast
    calc ∑ ω_out : Out, ((FiberFinset ω_out).card : ℝ)
        ≤ ∑ _ω_out : Out, ((Fintype.card (Fin p → Slice) : ℝ) * boundAB ^ p) :=
          Finset.sum_le_sum fun ω_out _ => hfiber_le ω_out
      _ = (Fintype.card Out : ℝ) * ((Fintype.card (Fin p → Slice) : ℝ) * boundAB ^ p) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Fintype.card (Out × (Fin p → Slice)) : ℝ) * boundAB ^ p := by
          rw [Fintype.card_prod, Nat.cast_mul]; ring
      _ = (Fintype.card (Fin B_count → Fin p → uniformSymmFinset h) : ℝ) * boundAB ^ p := by
          rw [Fintype.card_congr splitΩ]
  convert (Nat.cast_le.mpr hbad_le).trans hgood_le

private lemma badPair_exists_good_outcome {α : Type} [DecidableEq α]
    {X : List α} {σ : α} (hX_free : IsThreeFree X)
    {p g u h ℓ N B_count : ℕ}
    (hp : 3 ≤ p) (hg_ge1 : 1 ≤ g) (hh_ge1 : 1 ≤ h)
    (hug : (p + 1) * u ≤ g) (h10ph_le_u : 10 * p * h ≤ u) (h4g_le_s : 4 * g ≤ X.count σ)
    (hN_eq : N = ℓ * (X.length + 1))
    (hB_eq : B_count = (ℓ * X.count σ) / g + 1) (hB_pos : 0 < B_count)
    (C_w α_p K_p C_series ε_p : ℝ)
    (hCw : ∀ {γ δ : Type} [Fintype γ] [Fintype δ] [DecidableEq γ] [DecidableEq δ]
      {h' a' b' : ℕ}, 1 ≤ h' → 1 ≤ a' → 1 ≤ b' →
      1 ≤ Fintype.card γ → 1 ≤ Fintype.card δ → ∀ z : ℤ,
      ((Finset.univ.filter
        (fun f : (γ → uniformSymmFinset h') × (δ → uniformSymmFinset h') =>
          (b' : ℤ) * (∑ x, (f.1 x).1) - (a' : ℤ) * (∑ y, (f.2 y).1) = z)).card : ℝ) ≤
        (Fintype.card ((γ → uniformSymmFinset h') × (δ → uniformSymmFinset h')) : ℝ) *
          (C_w * (1 / ((h' : ℝ) ^ 2 *
              Real.sqrt ((Fintype.card γ : ℝ) * (Fintype.card δ : ℝ))) +
            ((Nat.gcd a' b' : ℕ) : ℝ) /
              ((h' : ℝ) * Real.sqrt ((a' : ℝ) ^ 2 * (Fintype.card δ : ℝ) +
                (b' : ℝ) ^ 2 * (Fintype.card γ : ℝ))))))
    (hCw_nonneg : 0 ≤ C_w)
    (hα_pos : 0 < α_p) (hα_le1 : α_p ≤ 1)
    (hKp_eq : K_p = C_w * α_p⁻¹ ^ 2)
    (hCs_eq : C_series = K_p ^ p * 2 ^ p *
      (seriesThreeHalves ^ 2 + seriesThreeHalves * seriesTwo ^ 2))
    (hε_series : ε_p * C_series ≤ 1 / 2)
    (hs_ge1 : 1 ≤ X.count σ)
    (hh_real_lb : α_p * (X.count σ : ℝ) ≤ (h : ℝ))
    (hN_ub_sp : (N : ℝ) ≤ ε_p * (X.count σ : ℝ) ^ p) :
    ∃ ω₀ : Fin B_count → Fin p → uniformSymmFinset h,
      IsThreeFree (List.ofFn (fun t : Fin N => splitLetter X σ p g u h B_count hB_pos ω₀ t.1)) := by
  classical
  let s := X.count σ
  let M := X.length + 1
  let Ω := Fin B_count → Fin p → uniformSymmFinset h
  let Y_of (ω : Ω) := List.ofFn (fun t : Fin N => splitLetter X σ p g u h B_count hB_pos ω t.1)
  have hKp_pos : 0 ≤ K_p := by rw [hKp_eq]; positivity
  have hbad_subset :
      Finset.univ.filter (fun ω : Ω => ¬ IsThreeFree (Y_of ω)) ⊆
        (Finset.range N).biUnion (fun i =>
          (Finset.Icc 1 ℓ).biUnion (fun a =>
            (Finset.Icc 1 ℓ).biUnion (fun b =>
              if _hik : i + (a + b) * M ≤ N then
                Finset.univ.filter (fun ω : Ω =>
                  IsBadPair (Y_of ω) i (i + a * M) (i + (a + b) * M))
              else ∅))) := by
    intro ω hω
    rw [Finset.mem_filter] at hω
    have hnot : ¬ IsThreeFree (Y_of ω) := hω.2
    rw [isThreeFree_def] at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, k, hbad⟩
    have hinf := (isBadPair_ofFn_iff N (splitLetter X σ p g u h B_count hB_pos ω) i j k).mp hbad
    rcases hinf with ⟨hij, hjk, hkN, hinf_split⟩
    have hinf_W : IsInfBadPair (periodicWord X) i j k := by
      have hm := hinf_split.map (projSplitLetter X σ p)
      rwa [projSplitLetter_comp_splitLetter] at hm
    have hdiv := (isInfBadPair_periodicWord_iff hX_free hij hjk).mp hinf_W
    rcases hdiv.1 with ⟨a, ha_eq⟩
    rcases hdiv.2 with ⟨b, hb_eq⟩
    have hM_pos : 0 < M := Nat.succ_pos _
    have ha_pos : 1 ≤ a := by
      by_contra ha0
      have ha_zero : a = 0 := by omega
      rw [ha_zero, mul_zero] at ha_eq
      omega
    have hb_pos : 1 ≤ b := by
      by_contra hb0
      have hb_zero : b = 0 := by omega
      rw [hb_zero, mul_zero] at hb_eq
      omega
    have hj_eq : j = i + a * M := by
      have : j - i = a * M := by rw [ha_eq, Nat.mul_comm]
      omega
    have hkj_eq : k - j = b * M := by rw [hb_eq, Nat.mul_comm]
    have hk_eq : k = i + (a + b) * M := by
      calc k = j + (k - j) := (Nat.add_sub_cancel' hjk.le).symm
        _ = i + a * M + b * M := by rw [hkj_eq, hj_eq]
        _ = i + (a + b) * M := by ring
    have hik_le : i + (a + b) * M ≤ N := by rw [← hk_eq]; exact hkN
    have hi_lt : i < N := lt_of_lt_of_le (hij.trans hjk) hkN
    have hab_le_N : (a + b) * M ≤ N := le_trans (Nat.le_add_left ((a + b) * M) i) hik_le
    have hab_mul : (a + b) * M ≤ ℓ * M := by rwa [← hN_eq]
    have hab_le : a + b ≤ ℓ := Nat.le_of_mul_le_mul_right hab_mul hM_pos
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi_lt, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha_pos, by omega⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨b, Finset.mem_Icc.mpr ⟨hb_pos, by omega⟩, ?_⟩
    split_ifs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [← hj_eq, ← hk_eq]
  have hp1 : 1 ≤ p := by omega
  have hpu : p * h ≤ u := by nlinarith
  have h_each : ∀ i ∈ Finset.range N, ∀ a ∈ Finset.Icc 1 ℓ, ∀ b ∈ Finset.Icc 1 ℓ,
      ((if _hik : i + (a + b) * M ≤ N then
          Finset.univ.filter (fun ω : Ω =>
            IsBadPair (Y_of ω) i (i + a * M) (i + (a + b) * M))
        else ∅).card : ℝ) ≤
        (Fintype.card Ω : ℝ) * (K_p ^ p * 2 ^ p * ((s : ℝ)⁻¹) ^ p *
          ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ p +
            (((Nat.gcd a b : ℕ) : ℝ) /
              Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ^ p)) := by
    intro i _ a ha b hb
    rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩
    by_cases hik : i + (a + b) * M ≤ N
    · split_ifs
      have hcand := badPair_candidate_card_bound hp1 hg_ge1 hh_ge1 hug hpu hB_eq hB_pos
        hN_eq h4g_le_s C_w hCw ha1 hb1 hik
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs_ge1
      have hs_pos : (0 : ℝ) < s := by positivity
      have hh_pos : (0 : ℝ) < h := by positivity
      have hA_le : 1 / ((h : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ))) ≤
          α_p⁻¹ ^ 2 * (s : ℝ)⁻¹ * (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) := by
        have hs_sq : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
        have hden : α_p ^ 2 * (s : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ)) ≤
            (h : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ)) := by
          have h1 : α_p ^ 2 * (s : ℝ) ≤ α_p ^ 2 * (s : ℝ) ^ 2 := by gcongr
          have h2 : (α_p * (s : ℝ)) ^ 2 ≤ (h : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hh_real_lb 2
          have h3 : α_p ^ 2 * (s : ℝ) ≤ (h : ℝ) ^ 2 := by
            linarith [h1, h2, show (α_p * (s : ℝ)) ^ 2 = α_p ^ 2 * (s : ℝ) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _)
        calc 1 / ((h : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ)))
            ≤ 1 / (α_p ^ 2 * (s : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ))) :=
              one_div_le_one_div_of_le (by positivity) hden
          _ = α_p⁻¹ ^ 2 * (s : ℝ)⁻¹ * (1 / Real.sqrt ((a : ℝ) * (b : ℝ))) := by
              field_simp
      have hB_le : ((Nat.gcd a b : ℕ) : ℝ) /
            ((h : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ≤
          α_p⁻¹ ^ 2 * (s : ℝ)⁻¹ *
            (((Nat.gcd a b : ℕ) : ℝ) /
              Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) := by
        have hα_inv_sq : α_p⁻¹ ≤ α_p⁻¹ ^ 2 := by
          have h1 : 1 ≤ α_p⁻¹ := (one_le_inv₀ hα_pos).mpr hα_le1
          nlinarith
        have hden : α_p * (s : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ))) ≤
            (h : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ))) :=
          mul_le_mul_of_nonneg_right hh_real_lb (Real.sqrt_nonneg _)
        calc ((Nat.gcd a b : ℕ) : ℝ) /
              ((h : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ))))
            ≤ ((Nat.gcd a b : ℕ) : ℝ) /
                (α_p * (s : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          _ = α_p⁻¹ * (s : ℝ)⁻¹ * (((Nat.gcd a b : ℕ) : ℝ) /
                Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) := by
              field_simp
          _ ≤ α_p⁻¹ ^ 2 * (s : ℝ)⁻¹ * (((Nat.gcd a b : ℕ) : ℝ) /
                Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) := by
              gcongr
      let tA := 1 / Real.sqrt ((a : ℝ) * (b : ℝ))
      let tB := ((Nat.gcd a b : ℕ) : ℝ) /
        Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))
      have hsum_le : C_w * (1 / ((h : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ))) +
          ((Nat.gcd a b : ℕ) : ℝ) /
            ((h : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ))))) ≤
          K_p * (s : ℝ)⁻¹ * (tA + tB) := by
        calc C_w * (1 / ((h : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ))) +
              ((Nat.gcd a b : ℕ) : ℝ) /
                ((h : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))))
            ≤ C_w * (α_p⁻¹ ^ 2 * (s : ℝ)⁻¹ * tA + α_p⁻¹ ^ 2 * (s : ℝ)⁻¹ * tB) := by
              gcongr
          _ = K_p * (s : ℝ)⁻¹ * (tA + tB) := by rw [hKp_eq]; ring
      have hpow_le : (C_w * (1 / ((h : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ))) +
          ((Nat.gcd a b : ℕ) : ℝ) /
            ((h : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))))) ^ p ≤
          K_p ^ p * 2 ^ p * ((s : ℝ)⁻¹) ^ p * (tA ^ p + tB ^ p) := by
        have h1 : (C_w * (1 / ((h : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ))) +
            ((Nat.gcd a b : ℕ) : ℝ) /
              ((h : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))))) ^ p ≤
            (K_p * (s : ℝ)⁻¹ * (tA + tB)) ^ p :=
          pow_le_pow_left₀ (by positivity) hsum_le p
        have h2 : (tA + tB) ^ p ≤ 2 ^ p * (tA ^ p + tB ^ p) := by
          have hm : tA + tB ≤ 2 * max tA tB := by
            linarith [le_max_left tA tB, le_max_right tA tB]
          have hpowm : (tA + tB) ^ p ≤ (2 * max tA tB) ^ p :=
            pow_le_pow_left₀ (by positivity) hm p
          have hmaxp : (max tA tB) ^ p ≤ tA ^ p + tB ^ p := by
            rcases le_total tA tB with hle | hle
            · rw [max_eq_right hle]; linarith [pow_nonneg (by positivity : 0 ≤ tA) p]
            · rw [max_eq_left hle]; linarith [pow_nonneg (by positivity : 0 ≤ tB) p]
          calc (tA + tB) ^ p ≤ (2 * max tA tB) ^ p := hpowm
            _ = 2 ^ p * (max tA tB) ^ p := mul_pow _ _ _
            _ ≤ 2 ^ p * (tA ^ p + tB ^ p) := by gcongr
        calc (C_w * (1 / ((h : ℝ) ^ 2 * Real.sqrt ((a : ℝ) * (b : ℝ))) +
              ((Nat.gcd a b : ℕ) : ℝ) /
                ((h : ℝ) * Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))))) ^ p
            ≤ (K_p * (s : ℝ)⁻¹ * (tA + tB)) ^ p := h1
          _ = K_p ^ p * ((s : ℝ)⁻¹) ^ p * (tA + tB) ^ p := by rw [mul_pow, mul_pow]
          _ ≤ K_p ^ p * ((s : ℝ)⁻¹) ^ p * (2 ^ p * (tA ^ p + tB ^ p)) := by gcongr
          _ = K_p ^ p * 2 ^ p * ((s : ℝ)⁻¹) ^ p * (tA ^ p + tB ^ p) := by ring
      exact hcand.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    · split_ifs
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
  have hbad_card_lt :
      ((Finset.univ.filter (fun ω : Ω => ¬ IsThreeFree (Y_of ω))).card : ℝ) <
        (Fintype.card Ω : ℝ) := by
    have hsum_card :
        ((Finset.univ.filter (fun ω : Ω => ¬ IsThreeFree (Y_of ω))).card : ℝ) ≤
          ∑ i ∈ Finset.range N, ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.Icc 1 ℓ,
            ((if _hik : i + (a + b) * M ≤ N then
                Finset.univ.filter (fun ω : Ω =>
                  IsBadPair (Y_of ω) i (i + a * M) (i + (a + b) * M))
              else ∅).card : ℝ) := by
      have hnat :
          (Finset.univ.filter (fun ω : Ω => ¬ IsThreeFree (Y_of ω))).card ≤
            ∑ i ∈ Finset.range N, ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.Icc 1 ℓ,
              (if _hik : i + (a + b) * M ≤ N then
                Finset.univ.filter (fun ω : Ω =>
                  IsBadPair (Y_of ω) i (i + a * M) (i + (a + b) * M))
              else ∅).card := by
        refine (Finset.card_le_card hbad_subset).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun i _ => Finset.card_biUnion_le.trans ?_
        refine Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
      exact_mod_cast hnat
    have h_inner_sum :
        ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.Icc 1 ℓ,
          (Fintype.card Ω : ℝ) * (K_p ^ p * 2 ^ p * ((s : ℝ)⁻¹) ^ p *
            ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ p +
              (((Nat.gcd a b : ℕ) : ℝ) /
                Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ^ p)) ≤
          (Fintype.card Ω : ℝ) * (C_series * ((s : ℝ)⁻¹) ^ p) := by
      have hfactor :
          (∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.Icc 1 ℓ,
            (Fintype.card Ω : ℝ) * (K_p ^ p * 2 ^ p * ((s : ℝ)⁻¹) ^ p *
              ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ p +
                (((Nat.gcd a b : ℕ) : ℝ) /
                  Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ^ p))) =
            ((Fintype.card Ω : ℝ) * (K_p ^ p * 2 ^ p * ((s : ℝ)⁻¹) ^ p)) *
              ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.Icc 1 ℓ,
                ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ p +
                  (((Nat.gcd a b : ℕ) : ℝ) /
                    Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ^ p) := by
        simp_rw [← mul_assoc, ← Finset.mul_sum]
      rw [hfactor]
      have hdb := doubleSum_AB_bound hp ℓ
      calc ((Fintype.card Ω : ℝ) * (K_p ^ p * 2 ^ p * ((s : ℝ)⁻¹) ^ p)) * _
          ≤ ((Fintype.card Ω : ℝ) * (K_p ^ p * 2 ^ p * ((s : ℝ)⁻¹) ^ p)) *
              (seriesThreeHalves ^ 2 + seriesThreeHalves * seriesTwo ^ 2) := by
            gcongr
        _ = (Fintype.card Ω : ℝ) * (C_series * ((s : ℝ)⁻¹) ^ p) := by
            rw [hCs_eq]; ring
    have hcard_pos : (0 : ℝ) < Fintype.card Ω := by
      have hne : Nonempty Ω := ⟨fun _ _ => ⟨0, zero_mem_uniformSymmFinset h⟩⟩
      exact Nat.cast_pos.mpr Fintype.card_pos
    calc ((Finset.univ.filter (fun ω : Ω => ¬ IsThreeFree (Y_of ω))).card : ℝ)
        ≤ ∑ i ∈ Finset.range N, ∑ a ∈ Finset.Icc 1 ℓ, ∑ b ∈ Finset.Icc 1 ℓ,
            (Fintype.card Ω : ℝ) * (K_p ^ p * 2 ^ p * ((s : ℝ)⁻¹) ^ p *
              ((1 / Real.sqrt ((a : ℝ) * (b : ℝ))) ^ p +
                (((Nat.gcd a b : ℕ) : ℝ) /
                  Real.sqrt ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)))) ^ p)) := by
          refine hsum_card.trans (Finset.sum_le_sum fun i hi =>
            Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => h_each i hi a ha b hb)
      _ ≤ ∑ _i ∈ Finset.range N, (Fintype.card Ω : ℝ) * (C_series * ((s : ℝ)⁻¹) ^ p) :=
          Finset.sum_le_sum fun _ _ => h_inner_sum
      _ = (Fintype.card Ω : ℝ) * ((N : ℝ) * ((s : ℝ)⁻¹) ^ p * C_series) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (Fintype.card Ω : ℝ) * (ε_p * C_series) := by
          have hs_pow_pos : (0 : ℝ) < (s : ℝ) ^ p := by positivity
          have hNs : (N : ℝ) * ((s : ℝ)⁻¹) ^ p ≤ ε_p := by
            rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ hs_pow_pos]
            exact hN_ub_sp
          have hCs_nonneg : 0 ≤ C_series := by
            have h1 := seriesThreeHalves_pos
            have h2 := seriesTwo_pos
            rw [hCs_eq]; positivity
          gcongr
      _ ≤ (Fintype.card Ω : ℝ) * (1 / 2) := by gcongr
      _ < (Fintype.card Ω : ℝ) := by linarith
  have hgood_ne : (Finset.univ.filter (fun ω : Ω => IsThreeFree (Y_of ω))).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hbad_all : Finset.univ.filter (fun ω : Ω => ¬ IsThreeFree (Y_of ω)) = Finset.univ := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro hfree
      have : ω ∈ Finset.univ.filter (fun ω : Ω => IsThreeFree (Y_of ω)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfree⟩
      rw [hemp] at this
      exact Finset.notMem_empty ω this
    rw [hbad_all, Finset.card_univ] at hbad_card_lt
    exact lt_irrefl _ hbad_card_lt
  rcases hgood_ne with ⟨ω₀, hω₀⟩
  exact ⟨ω₀, (Finset.mem_filter.mp hω₀).2⟩

private lemma splitWord_tau_count_lb {α : Type} [DecidableEq α]
    (X : List α) (σ : α) {p g u h ℓ N B_count : ℕ}
    (hp : 3 ≤ p) (hg_ge1 : 1 ≤ g)
    (hug : (p + 1) * u ≤ g) (hg_le_2pu : g ≤ 2 * (p + 1) * u)
    (h10ph_le_u : 10 * p * h ≤ u) (h4g_le_s : 4 * g ≤ X.count σ)
    (hℓ_ge2 : 2 ≤ ℓ) (hN_eq : N = ℓ * (X.length + 1))
    (hB_eq : B_count = (ℓ * X.count σ) / g + 1) (hB_pos : 0 < B_count)
    (ω₀ : Fin B_count → Fin p → uniformSymmFinset h) :
    let Y := List.ofFn (fun t : Fin N => splitLetter X σ p g u h B_count hB_pos ω₀ t.1)
    let τ : Option (Fin (p + 1) ⊕ ↥(X.toFinset.erase σ)) := some (Sum.inl 0)
    9 * (ℓ * X.count σ) ≤ 40 * (p + 1) * Y.count τ := by
  intro Y τ
  have hp1 : 1 ≤ p := by omega
  have hpu : p * h ≤ u := by nlinarith
  have hbeq : Y.count τ = @List.count _ instBEqOfDecidableEq τ Y := by
    simp only [List.count_eq_countP]
    congr 1
    ext x
    simp
  have hcnt_eq : Y.count τ = infIntervalCount (splitLetter X σ p g u h B_count hB_pos ω₀)
      0 N (some (Sum.inl 0)) := by
    rw [hbeq]
    exact count_ofFn_eq_infIntervalCount N (splitLetter X σ p g u h B_count hB_pos ω₀) τ
  let Q := (ℓ * X.count σ) / g
  let Q_fin : Finset (Fin B_count) := Finset.univ.filter (fun B => B.1 < Q)
  have hQ_card : Q_fin.card = Q := by
    rw [← Finset.card_range Q]
    refine Finset.card_bij (fun B _ => B.1) ?_ ?_ ?_
    · intro B hB; exact Finset.mem_range.mpr (Finset.mem_filter.mp hB).2
    · intro B₁ _ B₂ _ h12; exact Fin.ext h12
    · intro b hb
      rw [Finset.mem_range] at hb
      exact ⟨⟨b, hb.trans (by rw [hB_eq]; exact Nat.lt_succ_self Q)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  have hQ_sub : Q_fin.biUnion (fun B => Finset.Ico (B.1 * g) ((B.1 + 1) * g)) ⊆
      Finset.Ico 0 (ℓ * X.count σ) := by
    intro k hk
    rcases Finset.mem_biUnion.mp hk with ⟨B, hBmem, hkB⟩
    have hBQ : B.1 < Q := (Finset.mem_filter.mp hBmem).2
    rw [Finset.mem_Ico] at hkB ⊢
    have hmul : (B.1 + 1) * g ≤ Q * g := Nat.mul_le_mul_right g hBQ
    have hQg : Q * g ≤ ℓ * X.count σ := Nat.div_mul_le_self (ℓ * X.count σ) g
    exact ⟨Nat.zero_le _, hkB.2.trans_le (hmul.trans hQg)⟩
  have hQ_disj : (Q_fin : Set (Fin B_count)).PairwiseDisjoint
      (fun B => (Finset.Ico (B.1 * g) ((B.1 + 1) * g)).filter
        (fun k => blockLetter p g u h (ω₀ ⟨(k / g) % B_count, Nat.mod_lt _ hB_pos⟩)
          (k % g) = 0)) := by
    intro B₁ _ B₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hk1).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hk2).1
    have hval : B₁.1 ≠ B₂.1 := fun heq => hne (Fin.ext heq)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have : (B₁.1 + 1) * g ≤ B₂.1 * g := Nat.mul_le_mul_right g hlt; omega
    · have : (B₂.1 + 1) * g ≤ B₁.1 * g := Nat.mul_le_mul_right g hgt; omega
  have hfilt_sub :
      (Q_fin.biUnion (fun B => (Finset.Ico (B.1 * g) ((B.1 + 1) * g)).filter
        (fun k => blockLetter p g u h (ω₀ ⟨(k / g) % B_count, Nat.mod_lt _ hB_pos⟩)
          (k % g) = 0))) ⊆
      (Finset.Ico 0 (ℓ * X.count σ)).filter
        (fun k => blockLetter p g u h (ω₀ ⟨(k / g) % B_count, Nat.mod_lt _ hB_pos⟩)
          (k % g) = 0) := by
    rw [← Finset.filter_biUnion]
    exact Finset.filter_subset_filter _ hQ_sub
  have hcnt_ge_sum :
      ∑ B ∈ Q_fin, blockCounts p g u h (ω₀ B) 0 ≤ Y.count τ := by
    rw [hcnt_eq, infIntervalCount_splitLetter_inl X σ p g u h B_count hB_pos ω₀
      (Nat.zero_le N) 0, sigmaRank_zero, hN_eq, sigmaRank_mul]
    calc ∑ B ∈ Q_fin, blockCounts p g u h (ω₀ B) 0
        = ∑ B ∈ Q_fin, ((Finset.Ico (B.1 * g) ((B.1 + 1) * g)).filter
            (fun k => blockLetter p g u h (ω₀ ⟨(k / g) % B_count, Nat.mod_lt _ hB_pos⟩)
              (k % g) = 0)).card := by
          refine Finset.sum_congr rfl fun B _ => ?_
          exact (card_Ico_blockLetter hp1 hg_ge1 hug hpu hB_pos ω₀ B 0).symm
      _ = (Q_fin.biUnion (fun B => (Finset.Ico (B.1 * g) ((B.1 + 1) * g)).filter
            (fun k => blockLetter p g u h (ω₀ ⟨(k / g) % B_count, Nat.mod_lt _ hB_pos⟩)
              (k % g) = 0))).card := (Finset.card_biUnion hQ_disj).symm
      _ ≤ ((Finset.Ico 0 (ℓ * X.count σ)).filter
            (fun k => blockLetter p g u h (ω₀ ⟨(k / g) % B_count, Nat.mod_lt _ hB_pos⟩)
              (k % g) = 0)).card := Finset.card_le_card hfilt_sub
  have hblock0_lb : ∀ B : Fin B_count, u - h ≤ blockCounts p g u h (ω₀ B) 0 := by
    intro B
    have h0 := blockCounts_castSucc (g := g) hp1 hpu (ω₀ B) ⟨0, hp1⟩
    have hcast0 : (⟨0, hp1⟩ : Fin p).castSucc = 0 := rfl
    rw [hcast0] at h0
    have hmem := (mem_uniformSymmFinset.mp (ω₀ B ⟨0, hp1⟩).2).1
    have h_z : ((u - h : ℕ) : ℤ) ≤ ((blockCounts p g u h (ω₀ B) 0 : ℕ) : ℤ) := by
      have hhu : h ≤ u := by nlinarith
      rw [Nat.cast_sub hhu, h0]
      linarith
    exact Nat.cast_le.mp h_z
  have hsum_lb : Q * (u - h) ≤ Y.count τ := by
    calc Q * (u - h) = Q_fin.card * (u - h) := by rw [hQ_card]
      _ = ∑ _B ∈ Q_fin, (u - h) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ B ∈ Q_fin, blockCounts p g u h (ω₀ B) 0 :=
          Finset.sum_le_sum fun B _ => hblock0_lb B
      _ ≤ Y.count τ := hcnt_ge_sum
  have h10h : 10 * h ≤ u := by
    calc 10 * h ≤ 10 * p * h := by nlinarith
      _ ≤ u := h10ph_le_u
  have h9u : 9 * u ≤ 10 * (u - h) := by
    clear hsum_lb hcnt_ge_sum hfilt_sub hQ_disj hQ_sub hQ_card
    omega
  have h9g : 9 * g ≤ 20 * (p + 1) * (u - h) := by nlinarith
  have hls_lt : ℓ * X.count σ < Q * g + g := by
    have hlt := Nat.lt_div_mul_add (a := ℓ * X.count σ) hg_ge1
    simpa [Q] using hlt
  have h8g_ls : 8 * g ≤ ℓ * X.count σ := by
    calc 8 * g = 2 * (4 * g) := by ring
      _ ≤ ℓ * X.count σ := Nat.mul_le_mul hℓ_ge2 h4g_le_s
  have h2Qg : ℓ * X.count σ ≤ 2 * (Q * g) := by
    clear hsum_lb hcnt_ge_sum hfilt_sub hQ_disj hQ_sub hQ_card h9u h9g h10h hug hg_le_2pu h10ph_le_u
    omega
  calc 9 * (ℓ * X.count σ) ≤ 9 * (2 * (Q * g)) := Nat.mul_le_mul_left 9 h2Qg
    _ = 2 * Q * (9 * g) := by ring
    _ ≤ 2 * Q * (20 * (p + 1) * (u - h)) := Nat.mul_le_mul_left (2 * Q) h9g
    _ = 40 * (p + 1) * (Q * (u - h)) := by ring
    _ ≤ 40 * (p + 1) * Y.count τ := Nat.mul_le_mul_left (40 * (p + 1)) hsum_lb

/-! ### 2. Main amplification proposition -/

/-- **Amplification**: for every `p ≥ 3`, there exist constants `c_p, C_p > 0` (with `c_p ≤ 1`)
such that every marked 3-free word `(X, σ, ρ)` using at most `r` letters with
`X.length ≥ C_p * ρ⁻¹ ^ 2` yields a marked 3-free word `(Y, τ, c_p * ρ)` over a finite alphabet
`α'` of size at most `r + p + 1` satisfying `c_p * ρ ^ p * X.length ^ p ≤ Y.length ≤ X.length ^ p`.
-/
theorem amplification {p : ℕ} (hp : 3 ≤ p) :
    ∃ c_p C_p : ℝ, 0 < c_p ∧ c_p ≤ 1 ∧ 0 < C_p ∧
      ∀ {α : Type} [DecidableEq α] {X : List α} {σ : α} {ρ : ℝ},
        IsMarkedThreeFree X σ ρ → ∀ r : ℕ, X.toFinset.card ≤ r →
        C_p * ρ⁻¹ ^ 2 ≤ (X.length : ℝ) →
        ∃ (α' : Type) (_ : DecidableEq α') (_ : Fintype α')
          (Y : List α') (τ : α'),
          IsMarkedThreeFree Y τ (c_p * ρ) ∧
          Y.toFinset.card ≤ r + p + 1 ∧
          Fintype.card α' ≤ r + p + 1 ∧
          c_p * ρ ^ p * (X.length : ℝ) ^ p ≤ (Y.length : ℝ) ∧
          (Y.length : ℝ) ≤ (X.length : ℝ) ^ p := by
  obtain ⟨C_w, hCw_pos, hCw⟩ := weightedUniformSums_finset_bound
  let α_p : ℝ := 1 / (320 * (p : ℝ) * ((p : ℝ) + 1))
  have hp_pos : (0 : ℝ) < p := by positivity
  have hα_pos : 0 < α_p := by dsimp [α_p]; positivity
  have hα_le1 : α_p ≤ 1 := by
    dsimp [α_p]
    rw [div_le_one (by positivity)]
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  let K_p : ℝ := C_w * α_p⁻¹ ^ 2
  have hKp_pos : 0 < K_p := by dsimp [K_p]; positivity
  let S_AB : ℝ := seriesThreeHalves ^ 2 + seriesThreeHalves * seriesTwo ^ 2
  have hSAB_pos : 0 < S_AB := by
    dsimp [S_AB]
    have h1 := seriesThreeHalves_pos
    have h2 := seriesTwo_pos
    positivity
  let C_series : ℝ := K_p ^ p * 2 ^ p * S_AB
  have hCs_pos : 0 < C_series := by dsimp [C_series]; positivity
  let ε_p : ℝ := min 1 (1 / (2 * C_series))
  have hε_pos : 0 < ε_p := lt_min zero_lt_one (by positivity)
  have hε_le1 : ε_p ≤ 1 := min_le_left _ _
  have hε_series : ε_p * C_series ≤ 1 / 2 := by
    have h1 : ε_p ≤ 1 / (2 * C_series) := min_le_right _ _
    calc ε_p * C_series ≤ (1 / (2 * C_series)) * C_series := by gcongr
      _ = 1 / 2 := by field_simp
  let C_p : ℝ := max (320 * (p : ℝ) * ((p : ℝ) + 1)) (4 / ε_p)
  have hCp_ge_par : 320 * (p : ℝ) * ((p : ℝ) + 1) ≤ C_p := le_max_left _ _
  have hCp_ge_eps : 4 / ε_p ≤ C_p := le_max_right _ _
  have hCp_ge1 : 1 ≤ C_p := by
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
    have : (1 : ℝ) ≤ 320 * (p : ℝ) * ((p : ℝ) + 1) := by nlinarith
    exact this.trans hCp_ge_par
  have hCp_pos : 0 < C_p := lt_of_lt_of_le zero_lt_one hCp_ge1
  let c_p : ℝ := min (9 / (80 * ((p : ℝ) + 1))) (ε_p / 2)
  have hcp_pos : 0 < c_p := lt_min (by positivity) (by positivity)
  have hcp_le1 : c_p ≤ 1 := by
    have h1 : c_p ≤ ε_p / 2 := min_le_right _ _
    linarith
  refine ⟨c_p, C_p, hcp_pos, hcp_le1, hCp_pos, ?_⟩
  intro α _ X σ ρ hX r hr hsize
  rcases (isMarkedThreeFree_def X σ ρ).mp hX with ⟨hρ_pos, hρ_le1, hX_free, hX_cnt⟩
  let n : ℕ := X.length
  let s : ℕ := X.count σ
  let M : ℕ := n + 1
  have hρ_inv_ge1 : 1 ≤ ρ⁻¹ := (one_le_inv₀ hρ_pos).mpr hρ_le1
  have hn_ge1_real : (1 : ℝ) ≤ n := by
    have : 1 ≤ C_p * ρ⁻¹ ^ 2 := by nlinarith [sq_nonneg ρ⁻¹]
    exact this.trans hsize
  have hn_ge1 : 1 ≤ n := by exact_mod_cast hn_ge1_real
  have hM_le_2n : (M : ℝ) ≤ 2 * (n : ℝ) := by
    dsimp [M]; push_cast; linarith
  have hs_ge_Cp_inv : C_p * ρ⁻¹ ≤ (s : ℝ) := by
    calc C_p * ρ⁻¹ = ρ * (C_p * ρ⁻¹ ^ 2) := by field_simp
      _ ≤ ρ * (n : ℝ) := mul_le_mul_of_nonneg_left hsize hρ_pos.le
      _ ≤ (s : ℝ) := hX_cnt
  have hs_ge_Cp : C_p ≤ (s : ℝ) := by
    calc C_p = C_p * 1 := (mul_one C_p).symm
      _ ≤ C_p * ρ⁻¹ := mul_le_mul_of_nonneg_left hρ_inv_ge1 hCp_pos.le
      _ ≤ (s : ℝ) := hs_ge_Cp_inv
  have hs_ge_par_nat : 320 * p * (p + 1) ≤ s := by
    have hreal : ((320 * p * (p + 1) : ℕ) : ℝ) ≤ (s : ℝ) := by
      push_cast; exact hCp_ge_par.trans hs_ge_Cp
    exact_mod_cast hreal
  have hs_le_n : s ≤ n := List.count_le_length
  have hs_ge1 : 1 ≤ s := by
    have : 1 ≤ 320 * p * (p + 1) := by nlinarith
    exact this.trans hs_ge_par_nat
  have hsp_over_M : 2 / ε_p ≤ (s : ℝ) ^ p / (M : ℝ) := by
    have hsp1 : (ρ * (n : ℝ)) ^ p ≤ (s : ℝ) ^ p := pow_le_pow_left₀ (by positivity) hX_cnt p
    have hM_pos : (0 : ℝ) < M := by dsimp [M]; positivity
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1 : ρ ^ p * (n : ℝ) ^ (p - 1) / 2 ≤ (ρ * (n : ℝ)) ^ p / (M : ℝ) := by
      rw [mul_pow]
      have hdiv : ρ ^ p * (n : ℝ) ^ (p - 1) / 2 =
          (ρ ^ p * (n : ℝ) ^ p) / (2 * (n : ℝ)) := by
        have hnp : (n : ℝ) ^ p = (n : ℝ) ^ (p - 1) * (n : ℝ) := by
          conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_add, pow_one]
        rw [hnp]
        field_simp
      rw [hdiv]
      exact div_le_div_of_nonneg_left (by positivity) hM_pos hM_le_2n
    have h2 : (C_p * ρ⁻¹ ^ 2) ^ (p - 1) ≤ (n : ℝ) ^ (p - 1) :=
      pow_le_pow_left₀ (by positivity) hsize (p - 1)
    have h3 : (C_p ^ (p - 1) / 2) * ρ⁻¹ ^ (p - 2) ≤ ρ ^ p * (n : ℝ) ^ (p - 1) / 2 := by
      have hid : (C_p ^ (p - 1) / 2) * ρ⁻¹ ^ (p - 2) =
          ρ ^ p * (C_p * ρ⁻¹ ^ 2) ^ (p - 1) / 2 := by
        rw [mul_pow, ← pow_mul]
        have h2p : 2 * (p - 1) = p + (p - 2) := by omega
        rw [h2p, pow_add, inv_pow, inv_pow]
        field_simp
      rw [hid]
      gcongr
    have h4 : 1 ≤ ρ⁻¹ ^ (p - 2) := one_le_pow₀ hρ_inv_ge1
    have h5 : C_p ≤ C_p ^ (p - 1) := by
      conv_lhs => rw [← pow_one C_p]
      exact pow_le_pow_right₀ hCp_ge1 (by omega)
    calc 2 / ε_p = (4 / ε_p) / 2 := by ring
      _ ≤ C_p / 2 := by gcongr
      _ ≤ C_p ^ (p - 1) / 2 := by gcongr
      _ ≤ (C_p ^ (p - 1) / 2) * ρ⁻¹ ^ (p - 2) := by
          conv_lhs => rw [← mul_one (C_p ^ (p - 1) / 2)]
          exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ ρ ^ p * (n : ℝ) ^ (p - 1) / 2 := h3
      _ ≤ (ρ * (n : ℝ)) ^ p / (M : ℝ) := h1
      _ ≤ (s : ℝ) ^ p / (M : ℝ) := by gcongr
  obtain ⟨g, hg_eq⟩ : ∃ g : ℕ, g = s / 4 := ⟨s / 4, rfl⟩
  obtain ⟨u, hu_eq⟩ : ∃ u : ℕ, u = g / (p + 1) := ⟨g / (p + 1), rfl⟩
  obtain ⟨h, hh_eq⟩ : ∃ h : ℕ, h = u / (10 * p) := ⟨u / (10 * p), rfl⟩
  have hg_ge : 80 * p * (p + 1) ≤ g := by
    rw [hg_eq]
    refine (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr ?_
    calc 80 * p * (p + 1) * 4 = 320 * p * (p + 1) := by ring
      _ ≤ s := hs_ge_par_nat
  have hg_ge1 : 1 ≤ g := by nlinarith
  have h4g_le_s : 4 * g ≤ s := by rw [hg_eq, Nat.mul_comm]; exact Nat.div_mul_le_self s 4
  have hs_le_8g : s ≤ 8 * g := by
    have hlt : s < 4 * g + 4 := by
      rw [hg_eq, Nat.mul_comm]
      exact Nat.lt_div_mul_add (by decide : 0 < 4)
    linarith only [hlt, hg_ge1]
  have hu_ge : 80 * p ≤ u := by
    rw [hu_eq]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hg_ge
  have hug : (p + 1) * u ≤ g := by
    rw [hu_eq, Nat.mul_comm]
    exact Nat.div_mul_le_self g (p + 1)
  have hg_le_2pu : g ≤ 2 * (p + 1) * u := by
    have hdm : g / (p + 1) * (p + 1) + g % (p + 1) = g := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod g (p + 1)
    rw [← hu_eq] at hdm
    have hmod : g % (p + 1) < p + 1 := Nat.mod_lt g (by omega)
    have hpu_ge : p ≤ (p + 1) * u := by
      have hu1 : 1 ≤ u := by nlinarith only [hp, hu_ge]
      nlinarith only [hu1]
    nlinarith only [hdm, hmod, hpu_ge]
  have hh_ge : 8 ≤ h := by
    rw [hh_eq]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith only [hu_ge])
  have hh_ge1 : 1 ≤ h := by omega
  have h10ph_le_u : 10 * p * h ≤ u := by
    rw [hh_eq, Nat.mul_comm]
    exact Nat.div_mul_le_self u (10 * p)
  have hu_le_20ph : u ≤ 20 * p * h := by
    have hdm : u / (10 * p) * (10 * p) + u % (10 * p) = u := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod u (10 * p)
    rw [← hh_eq] at hdm
    have hmod : u % (10 * p) < 10 * p := Nat.mod_lt u (by omega)
    nlinarith only [hdm, hmod, hh_ge1]
  have hh_real_lb : α_p * (s : ℝ) ≤ (h : ℝ) := by
    have h_s_le : s ≤ 320 * p * (p + 1) * h := by
      calc s ≤ 8 * g := hs_le_8g
        _ ≤ 8 * (2 * (p + 1) * u) := by gcongr
        _ ≤ 8 * (2 * (p + 1) * (20 * p * h)) := by gcongr
        _ = 320 * p * (p + 1) * h := by ring
    have h_s_real : (s : ℝ) ≤ 320 * (p : ℝ) * ((p : ℝ) + 1) * (h : ℝ) := by exact_mod_cast h_s_le
    dsimp [α_p]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    exact h_s_real
  let x_ℓ : ℝ := ε_p * (s : ℝ) ^ p / (M : ℝ)
  have hx_ge2 : 2 ≤ x_ℓ := by
    dsimp [x_ℓ]
    rw [show ε_p * (s : ℝ) ^ p / (M : ℝ) = ε_p * ((s : ℝ) ^ p / (M : ℝ)) by ring]
    calc (2 : ℝ) = ε_p * (2 / ε_p) := by field_simp
      _ ≤ ε_p * ((s : ℝ) ^ p / (M : ℝ)) := mul_le_mul_of_nonneg_left hsp_over_M hε_pos.le
  obtain ⟨ℓ, hℓ_eq⟩ : ∃ ℓ : ℕ, ℓ = Nat.floor x_ℓ := ⟨Nat.floor x_ℓ, rfl⟩
  have hℓ_ge2 : 2 ≤ ℓ := by
    rw [hℓ_eq]
    exact Nat.le_floor (by norm_num; exact hx_ge2)
  have hℓ_real_lb : x_ℓ / 2 ≤ (ℓ : ℝ) := by
    have hlt := Nat.lt_floor_add_one x_ℓ
    rw [← hℓ_eq] at hlt
    linarith
  have hℓ_real_ub : (ℓ : ℝ) ≤ x_ℓ := by
    rw [hℓ_eq]
    exact Nat.floor_le (by linarith)
  obtain ⟨N, hN_eq'⟩ : ∃ N : ℕ, N = M * ℓ := ⟨M * ℓ, rfl⟩
  have hN_eq : N = ℓ * M := by rw [hN_eq', Nat.mul_comm]
  have hN_lb_sp : (ε_p / 2) * (s : ℝ) ^ p ≤ (N : ℝ) := by
    have hM_pos : (0 : ℝ) < M := by dsimp [M]; positivity
    calc (ε_p / 2) * (s : ℝ) ^ p = (M : ℝ) * (x_ℓ / 2) := by dsimp [x_ℓ]; field_simp
      _ ≤ (M : ℝ) * (ℓ : ℝ) := mul_le_mul_of_nonneg_left hℓ_real_lb hM_pos.le
      _ = (N : ℝ) := by rw [hN_eq']; push_cast; ring
  have hN_ub_sp : (N : ℝ) ≤ ε_p * (s : ℝ) ^ p := by
    have hM_pos : (0 : ℝ) < M := by dsimp [M]; positivity
    calc (N : ℝ) = (M : ℝ) * (ℓ : ℝ) := by rw [hN_eq']; push_cast; ring
      _ ≤ (M : ℝ) * x_ℓ := mul_le_mul_of_nonneg_left hℓ_real_ub hM_pos.le
      _ = ε_p * (s : ℝ) ^ p := by dsimp [x_ℓ]; field_simp
  obtain ⟨B_count, hB_eq⟩ : ∃ B_count : ℕ, B_count = (ℓ * s) / g + 1 := ⟨(ℓ * s) / g + 1, rfl⟩
  have hB_pos : 0 < B_count := by rw [hB_eq]; exact Nat.succ_pos _
  obtain ⟨ω₀, hY_free⟩ := badPair_exists_good_outcome hX_free hp hg_ge1 hh_ge1 hug
    h10ph_le_u h4g_le_s hN_eq hB_eq hB_pos C_w α_p K_p C_series ε_p hCw hCw_pos.le hα_pos
    hα_le1 rfl rfl hε_series hs_ge1 hh_real_lb hN_ub_sp
  have h_nat_mul := splitWord_tau_count_lb X σ hp hg_ge1 hug hg_le_2pu h10ph_le_u
    h4g_le_s hℓ_ge2 hN_eq hB_eq hB_pos ω₀
  dsimp only at h_nat_mul
  let α' : Type := Option (Fin (p + 1) ⊕ ↥(X.toFinset.erase σ))
  let Y : List α' := List.ofFn (fun t : Fin N => splitLetter X σ p g u h B_count hB_pos ω₀ t.1)
  let τ : α' := some (Sum.inl 0)
  have hY_len : Y.length = N := List.length_ofFn
  have hY_cnt_lb : (c_p * ρ) * (Y.length : ℝ) ≤ (Y.count τ : ℝ) := by
    have h_real_lb : 9 * ((ℓ : ℝ) * (s : ℝ)) ≤ 40 * ((p : ℝ) + 1) * (Y.count τ : ℝ) := by
      exact_mod_cast h_nat_mul
    have hℓs_lb : (ρ / 2) * (N : ℝ) ≤ (ℓ : ℝ) * (s : ℝ) := by
      have hM_pos : (0 : ℝ) < M := by dsimp [M]; positivity
      have hℓ_eq : (ℓ : ℝ) = (N : ℝ) / (M : ℝ) := by
        rw [hN_eq]; push_cast; field_simp
      have hdiv : ((N : ℝ) / (M : ℝ)) * (s : ℝ) = ((N : ℝ) * (s : ℝ)) / (M : ℝ) := by ring
      rw [hℓ_eq, hdiv, le_div_iff₀ hM_pos]
      calc (ρ / 2) * (N : ℝ) * (M : ℝ) ≤ (ρ / 2) * (N : ℝ) * (2 * (n : ℝ)) := by gcongr
        _ = (N : ℝ) * (ρ * (n : ℝ)) := by ring
        _ ≤ (N : ℝ) * (s : ℝ) := by gcongr
    have hcp_le_par : c_p ≤ 9 / (80 * ((p : ℝ) + 1)) := min_le_left _ _
    have h9_80 : (9 / (80 * ((p : ℝ) + 1))) * ρ * (N : ℝ) ≤ (Y.count τ : ℝ) := by
      have hp1_pos : (0 : ℝ) < 40 * ((p : ℝ) + 1) := by positivity
      calc (9 / (80 * ((p : ℝ) + 1))) * ρ * (N : ℝ)
          = (9 * ((ρ / 2) * (N : ℝ))) / (40 * ((p : ℝ) + 1)) := by field_simp; ring
        _ ≤ (9 * ((ℓ : ℝ) * (s : ℝ))) / (40 * ((p : ℝ) + 1)) := by gcongr
        _ ≤ (Y.count τ : ℝ) := (div_le_iff₀ hp1_pos).mpr (by linarith)
    calc (c_p * ρ) * (Y.length : ℝ)
        ≤ (9 / (80 * ((p : ℝ) + 1)) * ρ) * (N : ℝ) := by rw [hY_len]; gcongr
      _ = (9 / (80 * ((p : ℝ) + 1))) * ρ * (N : ℝ) := by ring
      _ ≤ (Y.count τ : ℝ) := h9_80
  have hY_marked : IsMarkedThreeFree Y τ (c_p * ρ) := by
    refine (isMarkedThreeFree_def Y τ (c_p * ρ)).mpr ⟨mul_pos hcp_pos hρ_pos, ?_, hY_free, ?_⟩
    · calc c_p * ρ ≤ 1 * 1 := mul_le_mul hcp_le1 hρ_le1 hρ_pos.le zero_le_one
        _ = 1 := one_mul 1
    · convert hY_cnt_lb using 2
      simp only [List.count_eq_countP]
      congr 1
      ext x
      simp
  have hα'_card : Fintype.card α' ≤ r + p + 1 := by
    have hσ_mem : σ ∈ X.toFinset := List.mem_toFinset.mpr (List.count_pos_iff.mp (by omega))
    have hX_pos : 1 ≤ X.toFinset.card := Finset.card_pos.mpr ⟨σ, hσ_mem⟩
    dsimp [α']
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe,
      Finset.card_erase_of_mem hσ_mem]
    omega
  have hY_finset_card : Y.toFinset.card ≤ r + p + 1 := by
    calc Y.toFinset.card ≤ (Finset.univ : Finset α').card := Finset.card_le_univ Y.toFinset
      _ = Fintype.card α' := Finset.card_univ
      _ ≤ r + p + 1 := hα'_card
  have hY_len_lb : c_p * ρ ^ p * (X.length : ℝ) ^ p ≤ (Y.length : ℝ) := by
    have hcp_le_eps : c_p ≤ ε_p / 2 := min_le_right _ _
    have h_pow : ρ ^ p * (n : ℝ) ^ p ≤ (s : ℝ) ^ p := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hX_cnt p
    calc c_p * ρ ^ p * (X.length : ℝ) ^ p
        ≤ (ε_p / 2) * (ρ ^ p * (n : ℝ) ^ p) := by
          dsimp [n]; rw [← mul_assoc]; gcongr
      _ ≤ (ε_p / 2) * (s : ℝ) ^ p := by gcongr
      _ ≤ (N : ℝ) := hN_lb_sp
      _ = (Y.length : ℝ) := by rw [hY_len]
  have hY_len_ub : (Y.length : ℝ) ≤ (X.length : ℝ) ^ p := by
    have hsn : (s : ℝ) ^ p ≤ (n : ℝ) ^ p :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hs_le_n) p
    calc (Y.length : ℝ) = (N : ℝ) := by rw [hY_len]
      _ ≤ ε_p * (s : ℝ) ^ p := hN_ub_sp
      _ ≤ 1 * (n : ℝ) ^ p := mul_le_mul hε_le1 hsn (by positivity) zero_le_one
      _ = (X.length : ℝ) ^ p := by dsimp [n]; ring
  exact ⟨α', inferInstance, inferInstance, Y, τ, hY_marked, hY_finset_card, hα'_card,
    hY_len_lb, hY_len_ub⟩

end Papers.arxiv_2608_07906
