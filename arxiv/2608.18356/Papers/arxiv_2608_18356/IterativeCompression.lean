module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ataleshvara Bhargava, "Mean Value Estimates for a Real-Exponent Analogue of Waring's Problem",
arXiv:2608.18356 (staged 2026-08-18), https://arxiv.org/abs/2608.18356. Original paper
copyright (c) 2026 Ataleshvara Bhargava, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2608_18356.Defs

import Papers.arxiv_2608_18356.Compression
import Papers.arxiv_2608_18356.CountingIntegral

/-!
# Iterative Subinterval Compression for Real-Exponent Exponential Sums

Formalizes the base (`k = 3`, `\label{lem:meancase2}`) and general (`\label{lem:meancasegen}`)
iterative subinterval compression lemmas from Ataleshvara Bhargava, *Mean Value Estimates for a
Real-Exponent Analogue of Waring's Problem* (`arXiv:2608.18356`,
`MeanValEstimates.tex`).

## Main declarations

- **Base and general compression lemmas**: `Papers.«arxiv-2608.18356».meanValue_base_three`,
  `Papers.«arxiv-2608.18356».meanValue_compress`.

## Source correspondence

Corresponds to `MeanValEstimates.tex` (`arXiv:2608.18356`):
- `\label{lem:meancase2}` (lines 353--492): `Papers.«arxiv-2608.18356».meanValue_base_three`.
- `\label{lem:meancasegen}` (lines 507--586): `Papers.«arxiv-2608.18356».meanValue_compress`.

## Formalization notes

None (holds for every real $\theta > 3$, generalizing the non-integer hypothesis in
`\label{lem:meancasegen}`).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2608_18356

open CircleMethod

/-! ### 1. Diophantine head constraint and inductive subinterval compression step -/

private noncomputable def diopairStepBound (θ : ℝ) (n r₀ m_n : ℕ) (j : Fin (n - 1)) : ℝ :=
  let Crem : ℝ := (n : ℝ) * |realBinom θ n| * max (2 ^ (-(θ - (n : ℝ)))) (2 ^ (θ - (n : ℝ)))
  if j.val + 1 = n - 1 then
    (1 / 2 + 2 * (r₀ : ℝ) * Crem * (3 : ℝ) ^ n) *
      (2 : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) / realBinom θ (n - 1) +
      2 * ((r₀ - m_n : ℕ) : ℝ) * (3 : ℝ) ^ (n - 1) + 1
  else
    2 * ((r₀ - m_n : ℕ) : ℝ) * (3 : ℝ) ^ (j.val + 1) + 1

private lemma diopairStepBound_pos {θ : ℝ} {n r₀ m_n : ℕ} (hn3 : 3 ≤ n) (hnθ : (n : ℝ) ≤ θ)
    (j : Fin (n - 1)) : 0 < diopairStepBound θ n r₀ m_n j := by
  have hbin : 0 < realBinom θ (n - 1) := by
    refine realBinom_pos_of_lt ?_
    have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
    linarith
  dsimp [diopairStepBound]
  split_ifs <;> positivity

private lemma inductive_step_mem_diopair {θ X : ℝ} {n m_n r₀ : ℕ}
    (hn3 : 3 ≤ n) (hnθ : (n : ℝ) ≤ θ) (hmn_le : m_n ≤ r₀) (hX : 2 ≤ X)
    {I J : Finset ℤ} {T : ℤ}
    (hT_bounds : X / 2 ≤ (T : ℝ) ∧ (T : ℝ) ≤ 2 * X)
    (hI_bd : ∀ x ∈ I,
      X / 2 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * X ∧ |(x : ℝ) - (T : ℝ)| ≤ 2 * X ^ (((n - 1 : ℕ) : ℝ)⁻¹))
    (hJ_bd : ∀ x ∈ J,
      X / 2 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * X ∧ |(x : ℝ) - (T : ℝ)| ≤ 3 * X ^ ((n : ℝ)⁻¹))
    {p : (Fin r₀ → ℤ) × (Fin r₀ → ℤ)}
    (hp : p ∈ mixedMomentSolFinset θ r₀ m_n (n - 2)
      ((Fintype.piFinset fun _ : Fin m_n ↦ I) ×ˢ (Fintype.piFinset fun _ : Fin m_n ↦ I))
      J (1 / 2) 0) :
    (fun i : Fin m_n ↦ p.1 ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ - T,
     fun i : Fin m_n ↦ p.2 ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ - T) ∈
      diopairSolFinset m_n n 2 (diopairStepBound θ n r₀ m_n) (X ^ (((n - 1 : ℕ) : ℝ)⁻¹)) := by
  have hn1 : 1 ≤ n - 1 := by omega
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hbin_pos : 0 < realBinom θ (n - 1) := by
    refine realBinom_pos_of_lt ?_
    have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
    linarith
  rw [mem_mixedMomentSolFinset_of_le hmn_le] at hp
  rcases hp with ⟨hp_head, hp_tail, hp_δ, hp_poly⟩
  simp only [Finset.mem_product, Fintype.mem_piFinset] at hp_head
  rw [mem_diopairSolFinset]
  let Y : ℝ := X ^ (((n - 1 : ℕ) : ℝ)⁻¹)
  have hinv_le : X ^ ((n : ℝ)⁻¹) ≤ Y := Real.rpow_le_rpow_of_exponent_le hX1
    (inv_anti₀ hn1_pos (by exact_mod_cast (by omega : n - 1 ≤ n)))
  let z₁ : Fin r₀ → ℤ := fun i ↦ p.1 i - T
  let z₂ : Fin r₀ → ℤ := fun i ↦ p.2 i - T
  have hp1_bd : ∀ i : Fin r₀, X / 2 ≤ (p.1 i : ℝ) ∧ (p.1 i : ℝ) ≤ 2 * X := fun i ↦ by
    by_cases hi : i.val < m_n
    · exact ⟨(hI_bd _ (hp_head.1 ⟨i.val, hi⟩)).1, (hI_bd _ (hp_head.1 ⟨i.val, hi⟩)).2.1⟩
    · exact ⟨(hJ_bd _ (hp_tail i (le_of_not_gt hi)).1).1,
        (hJ_bd _ (hp_tail i (le_of_not_gt hi)).1).2.1⟩
  have hp2_bd : ∀ i : Fin r₀, X / 2 ≤ (p.2 i : ℝ) ∧ (p.2 i : ℝ) ≤ 2 * X := fun i ↦ by
    by_cases hi : i.val < m_n
    · exact ⟨(hI_bd _ (hp_head.2 ⟨i.val, hi⟩)).1, (hI_bd _ (hp_head.2 ⟨i.val, hi⟩)).2.1⟩
    · exact ⟨(hJ_bd _ (hp_tail i (le_of_not_gt hi)).2).1,
        (hJ_bd _ (hp_tail i (le_of_not_gt hi)).2).2.1⟩
  have hz1_TY : ∀ i : Fin r₀, |(p.1 i : ℝ) - (T : ℝ)| ≤ 3 * Y := fun i ↦ by
    by_cases hi : i.val < m_n
    · exact (hI_bd _ (hp_head.1 ⟨i.val, hi⟩)).2.2.trans
        (by linarith [Real.rpow_nonneg hX_pos.le (((n - 1 : ℕ) : ℝ)⁻¹)])
    · exact (hJ_bd _ (hp_tail i (le_of_not_gt hi)).1).2.2.trans (by linarith)
  have hz2_TY : ∀ i : Fin r₀, |(p.2 i : ℝ) - (T : ℝ)| ≤ 3 * Y := fun i ↦ by
    by_cases hi : i.val < m_n
    · exact (hI_bd _ (hp_head.2 ⟨i.val, hi⟩)).2.2.trans
        (by linarith [Real.rpow_nonneg hX_pos.le (((n - 1 : ℕ) : ℝ)⁻¹)])
    · exact (hJ_bd _ (hp_tail i (le_of_not_gt hi)).2).2.2.trans (by linarith)
  have hpoly_all_zero :
      ∀ j ∈ Finset.Ico 1 (n - 1), ∑ i : Fin r₀, (p.1 i ^ j - p.2 i ^ j) = 0 := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hn2_ge1 : 1 ≤ n - 2 := by omega
    rcases Nat.eq_or_lt_of_le (by omega : j ≤ n - 2) with rfl | hj_lt
    · exact (hp_poly hn2_ge1).1
    · exact (hp_poly hn2_ge1).2 j (Finset.mem_Ico.mpr ⟨hj.1, hj_lt⟩)
  obtain ⟨hshift_zero, _⟩ := sum_pow_sub_shift_invariant p.1 p.2 T hpoly_all_zero
  have hz_tail_bd : ∀ d : ℕ,
      |((∑ k : Fin (r₀ - m_n),
          (z₁ ⟨m_n + k.val, by omega⟩ ^ d - z₂ ⟨m_n + k.val, by omega⟩ ^ d) : ℤ) : ℝ)| ≤
        2 * ((r₀ - m_n : ℕ) : ℝ) * (3 : ℝ) ^ d * X ^ ((d : ℝ) * (n : ℝ)⁻¹) := by
    intro d
    have htail_bd : ∀ k : Fin (r₀ - m_n),
        |((z₁ ⟨m_n + k.val, by omega⟩ ^ d - z₂ ⟨m_n + k.val, by omega⟩ ^ d : ℤ) : ℝ)| ≤
          2 * (3 : ℝ) ^ d * X ^ ((d : ℝ) * (n : ℝ)⁻¹) := by
      intro k
      have h1 := (hJ_bd _ (hp_tail ⟨m_n + k.val, by omega⟩ (by simp)).1).2.2
      have h2 := (hJ_bd _ (hp_tail ⟨m_n + k.val, by omega⟩ (by simp)).2).2.2
      have hp1 : |(z₁ ⟨m_n + k.val, by omega⟩ : ℝ)| ^ d ≤ (3 * X ^ ((n : ℝ)⁻¹)) ^ d :=
        pow_le_pow_left₀ (abs_nonneg _) (by dsimp [z₁]; push_cast; exact h1) d
      have hp2 : |(z₂ ⟨m_n + k.val, by omega⟩ : ℝ)| ^ d ≤ (3 * X ^ ((n : ℝ)⁻¹)) ^ d :=
        pow_le_pow_left₀ (abs_nonneg _) (by dsimp [z₂]; push_cast; exact h2) d
      have hrpow_d : (3 * X ^ ((n : ℝ)⁻¹)) ^ d = (3 : ℝ) ^ d * X ^ ((d : ℝ) * (n : ℝ)⁻¹) := by
        rw [mul_pow, ← Real.rpow_natCast (X ^ ((n : ℝ)⁻¹)) d, ← Real.rpow_mul hX_pos.le]
        congr 2; ring
      have htri :
          |((z₁ ⟨m_n + k.val, by omega⟩ ^ d - z₂ ⟨m_n + k.val, by omega⟩ ^ d : ℤ) : ℝ)| ≤
          |(z₁ ⟨m_n + k.val, by omega⟩ : ℝ)| ^ d +
            |(z₂ ⟨m_n + k.val, by omega⟩ : ℝ)| ^ d := by
        push_cast
        calc |(z₁ ⟨m_n + k.val, by omega⟩ : ℝ) ^ d - (z₂ ⟨m_n + k.val, by omega⟩ : ℝ) ^ d|
            ≤ |(z₁ ⟨m_n + k.val, by omega⟩ : ℝ) ^ d| +
                |(z₂ ⟨m_n + k.val, by omega⟩ : ℝ) ^ d| := abs_sub _ _
          _ = _ := by rw [abs_pow, abs_pow]
      linarith [hrpow_d]
    calc |((∑ k : Fin (r₀ - m_n),
            (z₁ ⟨m_n + k.val, by omega⟩ ^ d - z₂ ⟨m_n + k.val, by omega⟩ ^ d) : ℤ) : ℝ)|
        ≤ ∑ k : Fin (r₀ - m_n),
            |((z₁ ⟨m_n + k.val, by omega⟩ ^ d - z₂ ⟨m_n + k.val, by omega⟩ ^ d : ℤ) : ℝ)| := by
          push_cast; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin (r₀ - m_n), (2 * (3 : ℝ) ^ d * X ^ ((d : ℝ) * (n : ℝ)⁻¹)) :=
          Finset.sum_le_sum fun k _ ↦ htail_bd k
      _ = 2 * ((r₀ - m_n : ℕ) : ℝ) * (3 : ℝ) ^ d * X ^ ((d : ℝ) * (n : ℝ)⁻¹) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsplit_head_tail : ∀ d : ℕ,
      ∑ i : Fin r₀, (z₁ i ^ d - z₂ i ^ d) =
        (∑ i : Fin m_n, (z₁ ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ ^ d -
          z₂ ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ ^ d)) +
        ∑ k : Fin (r₀ - m_n), (z₁ ⟨m_n + k.val, by omega⟩ ^ d -
          z₂ ⟨m_n + k.val, by omega⟩ ^ d) := fun d ↦ by
    rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hmn_le)), Fin.sum_univ_add]
    congr 1
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun d_idx ↦ ?_⟩
  · dsimp; push_cast; exact (hI_bd _ (hp_head.1 i)).2.2
  · dsimp; push_cast; exact (hI_bd _ (hp_head.2 i)).2.2
  · have hd1 : 1 ≤ d_idx.val + 1 := Nat.succ_pos _
    have hdn1 : d_idx.val + 1 ≤ n - 1 := d_idx.isLt
    have hY_pow_eq : Y ^ ((d_idx.val + 1 : ℝ) * (1 - (n : ℝ)⁻¹)) =
        X ^ (((d_idx.val + 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
      dsimp [Y]; rw [← Real.rpow_mul hX_pos.le]; congr 1
      have h1 : 1 - (n : ℝ)⁻¹ = ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
        rw [hn1_cast]; field_simp [hn_pos.ne']
      rw [h1]; push_cast; field_simp [hn1_pos.ne', hn_pos.ne']
    change |((∑ i : Fin m_n, (z₁ ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ ^ (d_idx.val + 1) -
        z₂ ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ ^ (d_idx.val + 1)) : ℤ) : ℝ)| ≤
      diopairStepBound θ n r₀ m_n d_idx * Y ^ ((d_idx.val + 1 : ℝ) * (1 - (n : ℝ)⁻¹))
    rw [hY_pow_eq]
    by_cases htop : d_idx.val + 1 = n - 1
    · let p₁_hd : Fin m_n → ℤ := fun a ↦ p.1 ⟨a.val, lt_of_lt_of_le a.isLt hmn_le⟩
      let p₂_hd : Fin m_n → ℤ := fun a ↦ p.2 ⟨a.val, lt_of_lt_of_le a.isLt hmn_le⟩
      let p₁_tl : Fin (r₀ - m_n) → ℤ := fun k ↦ p.1 ⟨m_n + k.val, by omega⟩
      let p₂_tl : Fin (r₀ - m_n) → ℤ := fun k ↦ p.2 ⟨m_n + k.val, by omega⟩
      obtain ⟨E_hd, hdec_hd, hE_hd_bd⟩ := taylor_pair_symm_bound (θ := θ) (X := X) (T := (T : ℝ))
        (Y := 2 * Y) (n - 1) hX hT_bounds.1 hT_bounds.2
        (fun a ↦ (hI_bd _ (hp_head.1 a)).1) (fun a ↦ (hI_bd _ (hp_head.1 a)).2.1)
        (fun a ↦ (hI_bd _ (hp_head.1 a)).2.2)
        (fun a ↦ (hI_bd _ (hp_head.2 a)).1) (fun a ↦ (hI_bd _ (hp_head.2 a)).2.1)
        (fun a ↦ (hI_bd _ (hp_head.2 a)).2.2)
      obtain ⟨E_tl, hdec_tl, hE_tl_bd⟩ := taylor_pair_symm_bound (θ := θ) (X := X) (T := (T : ℝ))
        (Y := 3 * X ^ ((n : ℝ)⁻¹)) (x := p₁_tl) (y := p₂_tl) (n - 1) hX hT_bounds.1 hT_bounds.2
        (fun k ↦ (hJ_bd _ (hp_tail ⟨m_n + k.val, by omega⟩ (by simp)).1).1)
        (fun k ↦ (hJ_bd _ (hp_tail ⟨m_n + k.val, by omega⟩ (by simp)).1).2.1)
        (fun k ↦ (hJ_bd _ (hp_tail ⟨m_n + k.val, by omega⟩ (by simp)).1).2.2)
        (fun k ↦ (hJ_bd _ (hp_tail ⟨m_n + k.val, by omega⟩ (by simp)).2).1)
        (fun k ↦ (hJ_bd _ (hp_tail ⟨m_n + k.val, by omega⟩ (by simp)).2).2.1)
        (fun k ↦ (hJ_bd _ (hp_tail ⟨m_n + k.val, by omega⟩ (by simp)).2).2.2)
      have hcast_nat : (n - 1 : ℕ) + 1 = n := by omega
      have hcast_n1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hcast_nat
      have hsplit_rpow : ∑ i : Fin r₀, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ) =
          (∑ a : Fin m_n, ((p₁_hd a : ℝ) ^ θ - (p₂_hd a : ℝ) ^ θ)) +
            ∑ k : Fin (r₀ - m_n), ((p₁_tl k : ℝ) ^ θ - (p₂_tl k : ℝ) ^ θ) := by
        rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hmn_le)), Fin.sum_univ_add]
        rfl
      have hsum_tail_eq :
          (∑ j : Fin (n - 1), realBinom θ (j.val + 1) * (T : ℝ) ^ (θ - (j.val + 1 : ℝ)) *
              ∑ a : Fin m_n, (((p₁_hd a : ℝ) - (T : ℝ)) ^ (j.val + 1) -
                ((p₂_hd a : ℝ) - (T : ℝ)) ^ (j.val + 1))) +
            (∑ j : Fin (n - 1), realBinom θ (j.val + 1) * (T : ℝ) ^ (θ - (j.val + 1 : ℝ)) *
              ∑ k : Fin (r₀ - m_n), (((p₁_tl k : ℝ) - (T : ℝ)) ^ (j.val + 1) -
                ((p₂_tl k : ℝ) - (T : ℝ)) ^ (j.val + 1))) =
          realBinom θ (n - 1) * (T : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) *
            ((∑ i : Fin r₀, (z₁ i ^ (n - 1) - z₂ i ^ (n - 1)) : ℤ) : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have hcomb_j : ∀ j : Fin (n - 1),
            realBinom θ (j.val + 1) * (T : ℝ) ^ (θ - (j.val + 1 : ℝ)) *
                (∑ a : Fin m_n, (((p₁_hd a : ℝ) - (T : ℝ)) ^ (j.val + 1) -
                  ((p₂_hd a : ℝ) - (T : ℝ)) ^ (j.val + 1))) +
              realBinom θ (j.val + 1) * (T : ℝ) ^ (θ - (j.val + 1 : ℝ)) *
                (∑ k : Fin (r₀ - m_n), (((p₁_tl k : ℝ) - (T : ℝ)) ^ (j.val + 1) -
                  ((p₂_tl k : ℝ) - (T : ℝ)) ^ (j.val + 1))) =
            realBinom θ (j.val + 1) * (T : ℝ) ^ (θ - (j.val + 1 : ℝ)) *
              ((∑ i : Fin r₀, (z₁ i ^ (j.val + 1) - z₂ i ^ (j.val + 1)) : ℤ) : ℝ) := fun j ↦ by
          rw [← mul_add, hsplit_head_tail (j.val + 1)]
          congr 1; dsimp [z₁, z₂, p₁_hd, p₂_hd, p₁_tl, p₂_tl]; push_cast; rfl
        simp_rw [hcomb_j]
        let lastIdx : Fin (n - 1) := ⟨n - 2, Nat.sub_lt hn1 zero_lt_one⟩
        rw [Finset.sum_eq_single lastIdx]
        · have hlast_val : lastIdx.val + 1 = n - 1 := by dsimp [lastIdx]; omega
          have hlastR : ((lastIdx.val : ℝ) + 1) = ((n - 1 : ℕ) : ℝ) := by
            exact_mod_cast hlast_val
          rw [hlastR, hlast_val]
        · intro j _ hne
          have hj_lt : j.val + 1 < n - 1 := by
            have : j.val ≠ n - 2 := fun h ↦ hne (Fin.ext h)
            omega
          have hz_int := hshift_zero (j.val + 1) (Finset.mem_Ico.mpr ⟨Nat.succ_pos _, hj_lt⟩)
          rw [hz_int, Int.cast_zero, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ lastIdx) hmem
      let E : ℝ := E_hd + E_tl
      have hdecomp : ∑ i : Fin r₀, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ) =
          realBinom θ (n - 1) * (T : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) *
            ((∑ i : Fin r₀, (z₁ i ^ (n - 1) - z₂ i ^ (n - 1)) : ℤ) : ℝ) + E := by
        rw [hsplit_rpow, hdec_hd, hdec_tl]
        linarith [hsum_tail_eq]
      have hexp_hd_le : θ - (n : ℝ) + (n : ℝ) * (((n - 1 : ℕ) : ℝ)⁻¹) ≤
          θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
        rw [hn1_cast]
        have hne : (n : ℝ) - 1 ≠ 0 := by rw [← hn1_cast]; exact hn1_pos.ne'
        have hn1_gt0 : 0 < (n : ℝ) - 1 := by rw [← hn1_cast]; exact hn1_pos
        have hdiff : (θ - ((n : ℝ) - 1) + ((n : ℝ) - 1) * (n : ℝ)⁻¹) -
            (θ - (n : ℝ) + (n : ℝ) * ((n : ℝ) - 1)⁻¹) =
            ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - 1)) := by
          field_simp [hn_pos.ne', hne]; ring
        have hn3R : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        have hnn : 0 ≤ ((n : ℝ) ^ 2 - 3 * (n : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) - 1)) :=
          div_nonneg (by nlinarith) (mul_nonneg hn_pos.le hn1_gt0.le)
        linarith
      have hexp_tl_le : θ - (n : ℝ) + 1 ≤
          θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
        rw [hn1_cast]
        have : 0 ≤ ((n : ℝ) - 1) * (n : ℝ)⁻¹ := mul_nonneg (by linarith [hn1_pos]) (by positivity)
        linarith
      have hpow_hd : X ^ (θ - (n : ℝ)) * (2 * Y) ^ n ≤
          (3 : ℝ) ^ n * X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
        dsimp [Y]
        rw [mul_pow, ← Real.rpow_natCast (X ^ (((n - 1 : ℕ) : ℝ)⁻¹)) n,
          ← Real.rpow_mul hX_pos.le, mul_comm ((2 : ℝ) ^ n), ← mul_assoc,
          ← Real.rpow_add hX_pos, mul_comm _ ((2 : ℝ) ^ n), mul_comm ((n - 1 : ℕ) : ℝ)⁻¹ (n : ℝ)]
        exact mul_le_mul (pow_le_pow_left₀ zero_le_two (by norm_num) n)
          (Real.rpow_le_rpow_of_exponent_le hX1 hexp_hd_le) (by positivity) (by positivity)
      have hpow_tl : X ^ (θ - (n : ℝ)) * (3 * X ^ ((n : ℝ)⁻¹)) ^ n ≤
          (3 : ℝ) ^ n * X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
        rw [mul_pow, ← Real.rpow_natCast (X ^ ((n : ℝ)⁻¹)) n,
          ← Real.rpow_mul hX_pos.le, inv_mul_cancel₀ hn_pos.ne', mul_comm ((3 : ℝ) ^ n),
          ← mul_assoc, ← Real.rpow_add hX_pos, mul_comm _ ((3 : ℝ) ^ n)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hX1 hexp_tl_le)
          (by positivity)
      let Crem : ℝ := (n : ℝ) * |realBinom θ n| *
        max (2 ^ (-(θ - (n : ℝ)))) (2 ^ (θ - (n : ℝ)))
      have hX_exp_ge1 :
          1 ≤ X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
        refine Real.one_le_rpow hX1 ?_
        have hsub_nn : 0 ≤ θ - ((n - 1 : ℕ) : ℝ) := by linarith
        positivity
      have hE_le : |E| ≤ 2 * (r₀ : ℝ) * Crem * (3 : ℝ) ^ n *
          X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
        rw [hcast_nat, hcast_n1] at hE_hd_bd hE_tl_bd
        have hCrem_nn : 0 ≤ Crem := by dsimp [Crem]; positivity
        have h1 : |E_hd| ≤ 2 * (m_n : ℝ) * Crem * (3 : ℝ) ^ n *
            X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
          calc |E_hd| ≤ 2 * (m_n : ℝ) * (Crem * (X ^ (θ - (n : ℝ)) * (2 * Y) ^ n)) := by
                refine hE_hd_bd.trans_eq ?_; dsimp [Crem]; ring
            _ ≤ 2 * (m_n : ℝ) *
                  (Crem * ((3 : ℝ) ^ n *
                    X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_hd hCrem_nn)
                  (by positivity)
            _ = _ := by ring
        have h2 : |E_tl| ≤ 2 * ((r₀ - m_n : ℕ) : ℝ) * Crem * (3 : ℝ) ^ n *
            X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
          calc |E_tl|
              ≤ 2 * ((r₀ - m_n : ℕ) : ℝ) *
                  (Crem * (X ^ (θ - (n : ℝ)) * (3 * X ^ ((n : ℝ)⁻¹)) ^ n)) := by
                refine hE_tl_bd.trans_eq ?_; dsimp [Crem]; ring
            _ ≤ 2 * ((r₀ - m_n : ℕ) : ℝ) *
                  (Crem * ((3 : ℝ) ^ n *
                    X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_tl hCrem_nn)
                  (by positivity)
            _ = _ := by ring
        have hr_add : (m_n : ℝ) + ((r₀ - m_n : ℕ) : ℝ) = (r₀ : ℝ) := by
          exact_mod_cast Nat.add_sub_of_le hmn_le
        calc |E| ≤ |E_hd| + |E_tl| := abs_add_le _ _
          _ ≤ 2 * ((m_n : ℝ) + ((r₀ - m_n : ℕ) : ℝ)) * Crem * (3 : ℝ) ^ n *
                X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by linarith
          _ = 2 * (r₀ : ℝ) * Crem * (3 : ℝ) ^ n *
                X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by rw [hr_add]
      have hT_pow_lo : (2 : ℝ) ^ (-(θ - ((n - 1 : ℕ) : ℝ))) * X ^ (θ - ((n - 1 : ℕ) : ℝ)) ≤
          (T : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) := by
        have h1 : (2 : ℝ) ^ (-(θ - ((n - 1 : ℕ) : ℝ))) * X ^ (θ - ((n - 1 : ℕ) : ℝ)) =
            (X / 2) ^ (θ - ((n - 1 : ℕ) : ℝ)) := by
          rw [div_eq_mul_inv, Real.mul_rpow hX_pos.le (by norm_num),
            Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, mul_comm]
        rw [h1]
        exact Real.rpow_le_rpow (by linarith) hT_bounds.1 (by linarith)
      have hT_pos : 0 < (T : ℝ) := by linarith [hT_bounds.1]
      have hden_pos : 0 < realBinom θ (n - 1) * (T : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) :=
        mul_pos hbin_pos (Real.rpow_pos_of_pos hT_pos _)
      have hfull_abs : |((∑ i : Fin r₀, (z₁ i ^ (n - 1) - z₂ i ^ (n - 1)) : ℤ) : ℝ)| ≤
          (1 / 2 + 2 * (r₀ : ℝ) * Crem * (3 : ℝ) ^ n) * (2 : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) /
            realBinom θ (n - 1) * X ^ (((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
        have htri : |realBinom θ (n - 1) * (T : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) *
              ((∑ i : Fin r₀, (z₁ i ^ (n - 1) - z₂ i ^ (n - 1)) : ℤ) : ℝ)| ≤
            |∑ i : Fin r₀, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)| + |E| := by
          have hsub : realBinom θ (n - 1) * (T : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) *
                ((∑ i : Fin r₀, (z₁ i ^ (n - 1) - z₂ i ^ (n - 1)) : ℤ) : ℝ) =
              (∑ i : Fin r₀, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)) - E := by linarith [hdecomp]
          rw [hsub]; exact abs_sub _ _
        have hprod_le : realBinom θ (n - 1) * (T : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) *
            |((∑ i : Fin r₀, (z₁ i ^ (n - 1) - z₂ i ^ (n - 1)) : ℤ) : ℝ)| ≤
            (1 / 2 + 2 * (r₀ : ℝ) * Crem * (3 : ℝ) ^ n) *
              X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
          rw [← abs_of_pos hden_pos, ← abs_mul]
          have hhalf_le : |∑ i : Fin r₀, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)| ≤
              (1 / 2) * X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
            calc |∑ i : Fin r₀, ((p.1 i : ℝ) ^ θ - (p.2 i : ℝ) ^ θ)|
                ≤ (1 / 2 : ℝ) * 1 := by linarith [hp_δ.le]
              _ ≤ (1 / 2) * X ^ (θ - ((n - 1 : ℕ) : ℝ) + ((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) :=
                  mul_le_mul_of_nonneg_left hX_exp_ge1 (by norm_num)
          exact (htri.trans (add_le_add hhalf_le hE_le)).trans_eq (by ring)
        have hdiv_le := (le_div_iff₀' hden_pos).mpr hprod_le
        have hden_lo : realBinom θ (n - 1) *
            ((2 : ℝ) ^ (-(θ - ((n - 1 : ℕ) : ℝ))) * X ^ (θ - ((n - 1 : ℕ) : ℝ))) ≤
            realBinom θ (n - 1) * (T : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hT_pow_lo hbin_pos.le
        have hden_lo_pos : 0 < realBinom θ (n - 1) *
            ((2 : ℝ) ^ (-(θ - ((n - 1 : ℕ) : ℝ))) * X ^ (θ - ((n - 1 : ℕ) : ℝ))) := by
          positivity
        have hstep :=
          hdiv_le.trans (div_le_div_of_nonneg_left (by positivity) hden_lo_pos hden_lo)
        refine hstep.trans_eq ?_
        rw [Real.rpow_add hX_pos]
        have hX_ne : X ^ (θ - ((n - 1 : ℕ) : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
        have h2_ne : (2 : ℝ) ^ (-(θ - ((n - 1 : ℕ) : ℝ))) ≠ 0 := by positivity
        have h2_inv : ((2 : ℝ) ^ (-(θ - ((n - 1 : ℕ) : ℝ))))⁻¹ =
            (2 : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_neg zero_le_two, neg_neg]
        calc ((1 / 2 + 2 * (r₀ : ℝ) * Crem * (3 : ℝ) ^ n) *
                (X ^ (θ - ((n - 1 : ℕ) : ℝ)) * X ^ (((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹))) /
                (realBinom θ (n - 1) *
                  ((2 : ℝ) ^ (-(θ - ((n - 1 : ℕ) : ℝ))) * X ^ (θ - ((n - 1 : ℕ) : ℝ))))
            = (1 / 2 + 2 * (r₀ : ℝ) * Crem * (3 : ℝ) ^ n) *
                ((2 : ℝ) ^ (-(θ - ((n - 1 : ℕ) : ℝ))))⁻¹ *
                X ^ (((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) / realBinom θ (n - 1) := by
              field_simp [hX_ne, hbin_pos.ne', h2_ne]
          _ = (1 / 2 + 2 * (r₀ : ℝ) * Crem * (3 : ℝ) ^ n) * (2 : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) /
                realBinom θ (n - 1) * X ^ (((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := by
              rw [h2_inv]; ring
      have htail := hz_tail_bd (n - 1)
      have hhead_sub :
          ∑ i : Fin m_n, (z₁ ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ ^ (n - 1) -
            z₂ ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ ^ (n - 1)) =
          (∑ i : Fin r₀, (z₁ i ^ (n - 1) - z₂ i ^ (n - 1))) -
            ∑ k : Fin (r₀ - m_n), (z₁ ⟨m_n + k.val, by omega⟩ ^ (n - 1) -
              z₂ ⟨m_n + k.val, by omega⟩ ^ (n - 1)) :=
        eq_sub_of_add_eq (hsplit_head_tail (n - 1)).symm
      have hhead_abs :
          |((∑ i : Fin m_n, (z₁ ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ ^ (n - 1) -
              z₂ ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ ^ (n - 1)) : ℤ) : ℝ)| ≤
          |((∑ i : Fin r₀, (z₁ i ^ (n - 1) - z₂ i ^ (n - 1)) : ℤ) : ℝ)| +
            |((∑ k : Fin (r₀ - m_n), (z₁ ⟨m_n + k.val, by omega⟩ ^ (n - 1) -
              z₂ ⟨m_n + k.val, by omega⟩ ^ (n - 1)) : ℤ) : ℝ)| := by
        rw [hhead_sub, Int.cast_sub]; exact abs_sub _ _
      have hC_eq : diopairStepBound θ n r₀ m_n d_idx =
          (1 / 2 + 2 * (r₀ : ℝ) * Crem * (3 : ℝ) ^ n) * (2 : ℝ) ^ (θ - ((n - 1 : ℕ) : ℝ)) /
            realBinom θ (n - 1) + 2 * ((r₀ - m_n : ℕ) : ℝ) * (3 : ℝ) ^ (n - 1) + 1 := by
        simp [diopairStepBound, Crem, htop]
      rw [htop, hC_eq]
      have hcomb := hhead_abs.trans (add_le_add hfull_abs htail)
      have hX_pos_pow : 0 ≤ X ^ (((n - 1 : ℕ) : ℝ) * (n : ℝ)⁻¹) := Real.rpow_nonneg hX_pos.le _
      refine hcomb.trans ?_
      rw [add_one_mul]
      exact le_add_of_le_of_nonneg (le_of_eq (by ring)) hX_pos_pow
    · have hzero : ∑ i : Fin r₀, (z₁ i ^ (d_idx.val + 1) - z₂ i ^ (d_idx.val + 1)) = 0 :=
        hshift_zero (d_idx.val + 1) (Finset.mem_Ico.mpr ⟨hd1, lt_of_le_of_ne hdn1 htop⟩)
      have hhead_eq :
          ∑ i : Fin m_n, (z₁ ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ ^ (d_idx.val + 1) -
            z₂ ⟨i.val, lt_of_lt_of_le i.isLt hmn_le⟩ ^ (d_idx.val + 1)) =
          -(∑ k : Fin (r₀ - m_n), (z₁ ⟨m_n + k.val, by omega⟩ ^ (d_idx.val + 1) -
            z₂ ⟨m_n + k.val, by omega⟩ ^ (d_idx.val + 1))) :=
        eq_neg_of_add_eq_zero_left ((hsplit_head_tail (d_idx.val + 1)).symm.trans hzero)
      rw [hhead_eq, Int.cast_neg, abs_neg]
      have htail := hz_tail_bd (d_idx.val + 1)
      have hC_eq : diopairStepBound θ n r₀ m_n d_idx =
          2 * ((r₀ - m_n : ℕ) : ℝ) * (3 : ℝ) ^ (d_idx.val + 1) + 1 := by
        simp [diopairStepBound, htop]
      rw [hC_eq, add_one_mul]
      exact le_add_of_le_of_nonneg htail (Real.rpow_nonneg hX_pos.le _)

private lemma mixedMomentCount_half_le_card_mul_integral (θ : ℝ) {r₀ m_n d : ℕ}
    (hmn_le : m_n ≤ r₀) (S : Finset ((Fin m_n → ℤ) × (Fin m_n → ℤ))) (J : Finset ℤ) :
    (mixedMomentCount θ r₀ m_n d S J (1 / 2) 0 : ℝ) ≤
      (Real.pi ^ 2 / 4) * ((S.card : ℝ) *
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ d J α β‖ ^ (2 * (r₀ - m_n))) := by
  have hint := mixedMomentCount_half_le_integral θ (n := d) hmn_le S J 0
  let Iα : Set ℝ := Set.Icc (-1 : ℝ) 1
  let Iβ : Set (Fin d → ℝ) := Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)
  have hIβ_fin : volume Iβ < ⊤ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).measure_lt_top
  have : IsFiniteMeasure (volume.restrict Iβ) := ⟨by simpa using hIβ_fin⟩
  have hcont_F : Continuous (fun p : ℝ × (Fin d → ℝ) ↦
      ‖mixedExpPolySet θ m_n d S p.1 p.2‖ * ‖mixedExpPoly θ d J p.1 p.2‖ ^ (2 * (r₀ - m_n))) :=
    ((continuous_mixedExpPolySet θ m_n d S).norm).mul
      ((continuous_mixedExpPoly θ d J).norm.pow _)
  have hbd_F : ∀ α β,
      ‖‖mixedExpPolySet θ m_n d S α β‖ * ‖mixedExpPoly θ d J α β‖ ^ (2 * (r₀ - m_n))‖ ≤
        (S.card : ℝ) * (J.card : ℝ) ^ (2 * (r₀ - m_n)) := fun α β ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (norm_mixedExpPolySet_le_card θ m_n d S α β)
      (pow_le_pow_left₀ (norm_nonneg _) (norm_mixedExpPoly_le θ d J α β) _)
      (by positivity) (Nat.cast_nonneg _)
  have hi1 : IntegrableOn (fun α : ℝ ↦ ∫ β in Iβ,
      ‖mixedExpPolySet θ m_n d S α β‖ * ‖mixedExpPoly θ d J α β‖ ^ (2 * (r₀ - m_n))) Iα :=
    (continuous_of_dominated (bound := fun _ ↦ (S.card : ℝ) * (J.card : ℝ) ^ (2 * (r₀ - m_n)))
      (fun α ↦ (hcont_F.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun α ↦ .of_forall fun β ↦ hbd_F α β) (integrable_const _)
      (.of_forall fun β ↦
        hcont_F.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hiJ : IntegrableOn (fun α : ℝ ↦ ∫ β in Iβ,
      ‖mixedExpPoly θ d J α β‖ ^ (2 * (r₀ - m_n))) Iα := by
    have hcontJ : Continuous (fun p : ℝ × (Fin d → ℝ) ↦
        ‖mixedExpPoly θ d J p.1 p.2‖ ^ (2 * (r₀ - m_n))) :=
      (continuous_mixedExpPoly θ d J).norm.pow _
    have hbdJ : ∀ α β,
        ‖‖mixedExpPoly θ d J α β‖ ^ (2 * (r₀ - m_n))‖ ≤ (J.card : ℝ) ^ (2 * (r₀ - m_n)) :=
      fun α β ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_mixedExpPoly_le θ d J α β) _
    exact (continuous_of_dominated (bound := fun _ ↦ (J.card : ℝ) ^ (2 * (r₀ - m_n)))
      (fun α ↦ (hcontJ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun α ↦ .of_forall fun β ↦ hbdJ α β) (integrable_const _)
      (.of_forall fun β ↦
        hcontJ.comp (continuous_id.prodMk continuous_const))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hpt : ∫ α in Iα, ∫ β in Iβ,
        ‖mixedExpPolySet θ m_n d S α β‖ * ‖mixedExpPoly θ d J α β‖ ^ (2 * (r₀ - m_n)) ≤
      (S.card : ℝ) * ∫ α in Iα, ∫ β in Iβ, ‖mixedExpPoly θ d J α β‖ ^ (2 * (r₀ - m_n)) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hi1 (hiJ.const_mul _) measurableSet_Icc fun α _ ↦ ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((hcont_F.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc))
      (((continuous_const.mul (((continuous_mixedExpPoly θ d J).comp
        (continuous_const.prodMk continuous_id)).norm.pow _))).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc))
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun β _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (norm_mixedExpPolySet_le_card θ m_n d S α β) (by positivity)
  exact hint.trans (mul_le_mul_of_nonneg_left hpt (by positivity))

private lemma inductive_compression_step {θ : ℝ} {n m_n r₀ : ℕ}
    (hn3 : 3 ≤ n) (hnθ : (n : ℝ) ≤ θ) (hmn_le : m_n ≤ r₀)
    (hadm : IsAdmissibleDiophantinePair m_n n) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X : ℝ, 2 ≤ X →
      ∀ a b : ℝ, X ≤ a → a ≤ b → b ≤ 2 * X → b - a ≤ X ^ (((n - 1 : ℕ) : ℝ)⁻¹) →
        ∃ q : ℕ, q ≤ ⌊X ^ (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹)⌋₊ ∧
          let a' := a + (q : ℝ) * X ^ ((n : ℝ)⁻¹)
          let b' := min (a' + X ^ ((n : ℝ)⁻¹)) b
          X ≤ a' ∧ a' ≤ b' ∧ b' ≤ 2 * X ∧ b' - a' ≤ X ^ ((n : ℝ)⁻¹) ∧
          ∫ α in Set.Icc (-1 : ℝ) 1,
            ∫ β in Set.pi Set.univ (fun _ : Fin (n - 2) ↦ Set.Icc (0 : ℝ) 1),
              ‖mixedExpPoly θ (n - 2) (intFinsetIoc a b) α β‖ ^ (2 * r₀) ≤
            C * X ^ (2 * (r₀ : ℝ) / ((n * (n - 1) : ℕ) : ℝ) -
                2 * (m_n : ℝ) / ((n * (n - 1) : ℕ) : ℝ) +
                (2 * (m_n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / 2) + ε) *
              ∫ α in Set.Icc (-1 : ℝ) 1,
                ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
                  ‖mixedExpPoly θ (n - 1) (intFinsetIoc a' b') α β‖ ^ (2 * (r₀ - m_n)) := by
  have hn1 : 1 ≤ n - 1 := by omega
  have hn1θ : ((n - 1 : ℕ) : ℝ) ≤ θ := by
    have : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ n)
    linarith
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
  obtain ⟨Cslice, hCslice_pos, hslice⟩ :=
    mixedMomentDiagCount_slice_succ (θ := θ) (d := n - 1) (r₀ := r₀ - m_n) hn1 hn1θ
  obtain ⟨A_dio, hA_dio_pos, hA_dio⟩ :=
    hadm.2 2 (diopairStepBound θ n r₀ m_n) two_pos (diopairStepBound_pos hn3 hnθ)
      (ε := ε * ((n - 1 : ℕ) : ℝ)) (mul_pos hε hn1_pos)
  let K_grid : ℝ := (2 : ℝ) ^ (2 * (r₀ - m_n))
  let C_tot : ℝ := (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * K_grid *
    (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * A_dio * (Real.pi ^ 2 / 2) * Cslice
  refine ⟨C_tot, by positivity, fun X hX a b haX hab hb2X hlen ↦ ?_⟩
  have hX1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have hX_inv_n_pos : 0 < X ^ ((n : ℝ)⁻¹) := Real.rpow_pos_of_pos hX_pos _
  have hX_inv_n_ge1 : 1 ≤ X ^ ((n : ℝ)⁻¹) := Real.one_le_rpow hX1 (by positivity)
  have hX_inv_n1_ge1 : 1 ≤ X ^ (((n - 1 : ℕ) : ℝ)⁻¹) := Real.one_le_rpow hX1 (by positivity)
  let I : Finset ℤ := intFinsetIoc a b
  obtain ⟨m, a_q, b_q, hm1, hm_le, hab_q, hdisj, hunion⟩ :=
    subintervalGrid_exists (A := a) (B := b) (L := X ^ (((n - 1 : ℕ) : ℝ)⁻¹))
      (ℓ := X ^ ((n : ℝ)⁻¹)) hab hlen hX_inv_n_pos
  let J : Fin m → Finset ℤ := fun q ↦ intFinsetIoc (a_q q) (b_q q)
  have hdiv_sub : X ^ (((n - 1 : ℕ) : ℝ)⁻¹) / X ^ ((n : ℝ)⁻¹) =
      X ^ (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹) := (Real.rpow_sub hX_pos _ _).symm
  have hsub_eq_prod : ((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹ = (((n * (n - 1) : ℕ) : ℝ)⁻¹) := by
    rw [Nat.cast_mul, hn1_cast]
    have hne : (n : ℝ) - 1 ≠ 0 := by rw [← hn1_cast]; exact hn1_pos.ne'
    field_simp [hn_pos.ne', hne]; ring
  have hm_real_le : (m : ℝ) ≤ 2 * X ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹) := by
    have hge1 : 1 ≤ X ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹) := Real.one_le_rpow hX1 (by positivity)
    have h1 : (m : ℝ) ≤ (⌊X ^ (((n - 1 : ℕ) : ℝ)⁻¹) / X ^ ((n : ℝ)⁻¹)⌋₊ : ℝ) + 1 := by
      exact_mod_cast hm_le
    rw [hdiv_sub, hsub_eq_prod] at h1
    linarith [Nat.floor_le (by positivity : 0 ≤ X ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹))]
  have hpow_m : (m : ℝ) ^ (2 * (r₀ - m_n)) ≤
      K_grid * X ^ (2 * (r₀ : ℝ) / ((n * (n - 1) : ℕ) : ℝ) -
        2 * (m_n : ℝ) / ((n * (n - 1) : ℕ) : ℝ)) := by
    have h1 : (m : ℝ) ^ (2 * (r₀ - m_n)) ≤
        (2 * X ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹)) ^ (2 * (r₀ - m_n)) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hm_real_le _
    have h2 : (X ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹)) ^ (2 * (r₀ - m_n)) =
        X ^ (2 * (r₀ : ℝ) / ((n * (n - 1) : ℕ) : ℝ) -
          2 * (m_n : ℝ) / ((n * (n - 1) : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast (X ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹)) (2 * (r₀ - m_n)),
        ← Real.rpow_mul hX_pos.le]
      congr 1
      have hcast_diff : ((2 * (r₀ - m_n) : ℕ) : ℝ) = 2 * ((r₀ : ℝ) - (m_n : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_sub hmn_le]; norm_num
      rw [hcast_diff]; ring
    calc (m : ℝ) ^ (2 * (r₀ - m_n))
        ≤ (2 * X ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹)) ^ (2 * (r₀ - m_n)) := h1
      _ = K_grid * (X ^ (((n * (n - 1) : ℕ) : ℝ)⁻¹)) ^ (2 * (r₀ - m_n)) := by rw [mul_pow]
      _ = _ := by rw [h2]
  obtain ⟨q₀, hq₀_int⟩ := holder_argmax_mixed_integral (θ := θ) (h := m_n) (d := r₀ - m_n)
    (n := n - 2) hm1 I J hdisj
  rw [← hunion] at hq₀_int
  let T : ℤ := ⌊a_q q₀⌋
  let Y : ℝ := X ^ (((n - 1 : ℕ) : ℝ)⁻¹)
  have hq₀_props := hab_q q₀
  have hT_props : X ≤ a_q q₀ ∧ a_q q₀ ≤ b_q q₀ ∧ b_q q₀ ≤ 2 * X ∧
      b_q q₀ - a_q q₀ ≤ X ^ ((n : ℝ)⁻¹) :=
    ⟨haX.trans hq₀_props.2.2.1, hq₀_props.2.2.2.1, hq₀_props.2.2.2.2.1.trans hb2X,
      hq₀_props.2.2.2.2.2⟩
  have hT_bounds : X / 2 ≤ (T : ℝ) ∧ (T : ℝ) ≤ 2 * X :=
    ⟨by linarith [Int.lt_floor_add_one (a_q q₀), hT_props.1],
      by linarith [Int.floor_le (a_q q₀), hT_props.2.1, hT_props.2.2.1]⟩
  have hI_bd : ∀ x ∈ I, X / 2 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * X ∧ |(x : ℝ) - (T : ℝ)| ≤ 2 * Y := by
    intro x hx
    rcases mem_intFinsetIoc.mp hx with ⟨hax, hxb⟩
    have ha_q_mem : a ≤ a_q q₀ ∧ a_q q₀ ≤ b :=
      ⟨hq₀_props.2.2.1, hq₀_props.2.2.2.1.trans hq₀_props.2.2.2.2.1⟩
    have hT_le : (T : ℝ) ≤ b := (Int.floor_le _).trans ha_q_mem.2
    have hT_ge : a - 1 < (T : ℝ) := by linarith [Int.lt_floor_add_one (a_q q₀), ha_q_mem.1]
    have hdiff : |(x : ℝ) - (T : ℝ)| ≤ (b - a) + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith, hxb.trans hb2X, by dsimp [Y]; linarith [hlen, hX_inv_n1_ge1]⟩
  have hJ_bd : ∀ x ∈ J q₀,
      X / 2 ≤ (x : ℝ) ∧ (x : ℝ) ≤ 2 * X ∧ |(x : ℝ) - (T : ℝ)| ≤ 3 * X ^ ((n : ℝ)⁻¹) := by
    intro x hx
    rcases mem_intFinsetIoc.mp hx with ⟨hax, hxb⟩
    have hsub : |(x : ℝ) - (T : ℝ)| ≤ (b_q q₀ - a_q q₀) + 1 :=
      abs_le.mpr ⟨by linarith [Int.floor_le (a_q q₀)],
        by linarith [Int.lt_floor_add_one (a_q q₀)]⟩
    exact ⟨by linarith [hT_props.1], hxb.trans hT_props.2.2.1,
      by linarith [hT_props.2.2.2, hX_inv_n_ge1]⟩
  let S_n : Finset ((Fin m_n → ℤ) × (Fin m_n → ℤ)) :=
    ((Fintype.piFinset fun _ : Fin m_n ↦ I) ×ˢ (Fintype.piFinset fun _ : Fin m_n ↦ I)).filter
      fun p_head ↦
        (fun i : Fin m_n ↦ p_head.1 i - T, fun i : Fin m_n ↦ p_head.2 i - T) ∈
          diopairSolFinset m_n n 2 (diopairStepBound θ n r₀ m_n) Y
  have hSn_card : (S_n.card : ℝ) ≤
      A_dio * X ^ (2 * (m_n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / 2 + ε) := by
    let shiftInj : (Fin m_n → ℤ) × (Fin m_n → ℤ) → (Fin m_n → ℤ) × (Fin m_n → ℤ) :=
      fun p ↦ (fun i ↦ p.1 i - T, fun i ↦ p.2 i - T)
    have hcard_le : S_n.card ≤ (diopairSolFinset m_n n 2 (diopairStepBound θ n r₀ m_n) Y).card :=
      Finset.card_le_card_of_injOn shiftInj
        (fun p hp ↦ (Finset.mem_filter.mp hp).2)
        (fun p _ q _ hpq ↦ Prod.ext
          (funext fun i ↦ by
            have := congr_fun (congr_arg Prod.fst hpq) i; dsimp [shiftInj] at this; omega)
          (funext fun i ↦ by
            have := congr_fun (congr_arg Prod.snd hpq) i; dsimp [shiftInj] at this; omega))
    have hY_pow : Y ^ ((2 * m_n : ℝ) - (((n - 1 : ℕ) : ℝ) / 2) + ε * ((n - 1 : ℕ) : ℝ)) =
        X ^ (2 * (m_n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / 2 + ε) := by
      dsimp [Y]; rw [← Real.rpow_mul hX_pos.le]; congr 1
      field_simp [hn1_pos.ne']
    have hhA := hA_dio Y hX_inv_n1_ge1
    rw [← hn1_cast] at hhA
    calc (S_n.card : ℝ)
        ≤ (diopairSolFinset m_n n 2 (diopairStepBound θ n r₀ m_n) Y).card := by
            exact_mod_cast hcard_le
      _ ≤ A_dio * Y ^ ((2 * m_n : ℝ) - (((n - 1 : ℕ) : ℝ) / 2) + ε * ((n - 1 : ℕ) : ℝ)) := hhA
      _ = A_dio * X ^ (2 * (m_n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / 2 + ε) := by rw [hY_pow]
  have hSol_sub : mixedMomentSolFinset θ r₀ m_n (n - 2)
      ((Fintype.piFinset fun _ : Fin m_n ↦ I) ×ˢ (Fintype.piFinset fun _ : Fin m_n ↦ I))
      (J q₀) (1 / 2) 0 ⊆
      mixedMomentSolFinset θ r₀ m_n (n - 2) S_n (J q₀) (1 / 2) 0 := fun p hp ↦ by
    have hmem_dio := inductive_step_mem_diopair hn3 hnθ hmn_le hX hT_bounds hI_bd hJ_bd hp
    rw [mem_mixedMomentSolFinset_of_le hmn_le] at hp ⊢
    exact ⟨Finset.mem_filter.mpr ⟨hp.1, hmem_dio⟩, hp.2.1, hp.2.2.1, hp.2.2.2⟩
  have hcnt1 := mixedMomentCount_half_le_card_mul_integral θ (r₀ := r₀) (m_n := m_n) (d := n - 2)
    hmn_le S_n (J q₀)
  have hslice_q₀ := hslice X hX (a_q q₀) (b_q q₀) hT_props.1 hT_props.2.1 hT_props.2.2.1
    (by simpa [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast (by omega : n - 1 + 1 = n)]
      using hT_props.2.2.2)
  rw [show n - 1 - 1 = n - 2 by omega] at hslice_q₀
  have hdiag1 := integral_Icc_one_le_mixedMomentDiagCount_half θ r₀ (n - 2) I
  have hsplit1 : mixedMomentDiagCount θ r₀ (n - 2) I (1 / 2) 0 ≤
      mixedMomentIntervalCount θ r₀ m_n (n - 2) I I (1 / 2) 0 :=
    mixedMomentIntervalCount_diag_le_split θ hmn_le Finset.Subset.rfl (1 / 2) 0
  have hint2 := mixedMomentIntervalCount_half_le_integral θ (n := n - 2) hmn_le I I 0
  have hint3 := integral_Icc_one_le_mixedMomentIntervalCount_half θ (n := n - 2) hmn_le I (J q₀)
  have hdiag_tail :=
    integral_Icc_one_le_mixedMomentDiagCount_half θ (r₀ - m_n) (n - 2) (J q₀)
  have h1 : (mixedMomentIntervalCount θ r₀ m_n (n - 2) I (J q₀) (1 / 2) 0 : ℝ) ≤
      (mixedMomentCount θ r₀ m_n (n - 2) S_n (J q₀) (1 / 2) 0 : ℝ) := by
    exact_mod_cast Finset.card_le_card hSol_sub
  have h3 : (mixedMomentIntervalCount θ r₀ m_n (n - 2) I I (1 / 2) 0 : ℝ) ≤
      (Real.pi ^ 2 / 4) * (m : ℝ) ^ (2 * (r₀ - m_n)) * (Real.pi ^ 2 / 2) *
        (mixedMomentIntervalCount θ r₀ m_n (n - 2) I (J q₀) (1 / 2) 0 : ℝ) := by
    calc (mixedMomentIntervalCount θ r₀ m_n (n - 2) I I (1 / 2) 0 : ℝ)
        ≤ (Real.pi ^ 2 / 4) * ∫ α in Set.Icc (-1 : ℝ) 1,
            ∫ β in Set.pi Set.univ (fun _ : Fin (n - 2) ↦ Set.Icc (0 : ℝ) 1),
              ‖mixedExpPoly θ (n - 2) I α β‖ ^ (2 * m_n) *
                ‖mixedExpPoly θ (n - 2) I α β‖ ^ (2 * (r₀ - m_n)) := hint2
      _ ≤ (Real.pi ^ 2 / 4) * ((m : ℝ) ^ (2 * (r₀ - m_n)) *
            ∫ α in Set.Icc (-1 : ℝ) 1,
              ∫ β in Set.pi Set.univ (fun _ : Fin (n - 2) ↦ Set.Icc (0 : ℝ) 1),
                ‖mixedExpPoly θ (n - 2) I α β‖ ^ (2 * m_n) *
                  ‖mixedExpPoly θ (n - 2) (J q₀) α β‖ ^ (2 * (r₀ - m_n))) := by gcongr
      _ ≤ (Real.pi ^ 2 / 4) * ((m : ℝ) ^ (2 * (r₀ - m_n)) *
            ((Real.pi ^ 2 / 2) *
              (mixedMomentIntervalCount θ r₀ m_n (n - 2) I (J q₀) (1 / 2) 0 : ℝ))) := by gcongr
      _ = _ := by ring
  have h4 : (mixedMomentIntervalCount θ r₀ m_n (n - 2) I (J q₀) (1 / 2) 0 : ℝ) ≤
      (Real.pi ^ 2 / 4) * (S_n.card : ℝ) * ((Real.pi ^ 2 / 2) * Cslice *
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ (n - 1) (J q₀) α β‖ ^ (2 * (r₀ - m_n))) := by
    calc (mixedMomentIntervalCount θ r₀ m_n (n - 2) I (J q₀) (1 / 2) 0 : ℝ)
        ≤ (mixedMomentCount θ r₀ m_n (n - 2) S_n (J q₀) (1 / 2) 0 : ℝ) := h1
      _ ≤ (Real.pi ^ 2 / 4) * ((S_n.card : ℝ) * ∫ α in Set.Icc (-1 : ℝ) 1,
            ∫ β in Set.pi Set.univ (fun _ : Fin (n - 2) ↦ Set.Icc (0 : ℝ) 1),
              ‖mixedExpPoly θ (n - 2) (J q₀) α β‖ ^ (2 * (r₀ - m_n))) := hcnt1
      _ ≤ (Real.pi ^ 2 / 4) * ((S_n.card : ℝ) * ((Real.pi ^ 2 / 2) * Cslice *
            ∫ α in Set.Icc (-1 : ℝ) 1,
              ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
                ‖mixedExpPoly θ (n - 1) (J q₀) α β‖ ^ (2 * (r₀ - m_n)))) := by
          gcongr
          exact hdiag_tail.trans
            ((mul_le_mul_of_nonneg_left hslice_q₀ (by positivity)).trans_eq (by ring))
      _ = _ := by ring
  have hchain :
      ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin (n - 2) ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ (n - 2) (intFinsetIoc a b) α β‖ ^ (2 * r₀) ≤
        ((Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (m : ℝ) ^ (2 * (r₀ - m_n)) *
          (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (S_n.card : ℝ) * (Real.pi ^ 2 / 2) *
          Cslice) *
          ∫ α in Set.Icc (-1 : ℝ) 1,
            ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
              ‖mixedExpPoly θ (n - 1) (J q₀) α β‖ ^ (2 * (r₀ - m_n)) := by
    calc ∫ α in Set.Icc (-1 : ℝ) 1,
            ∫ β in Set.pi Set.univ (fun _ : Fin (n - 2) ↦ Set.Icc (0 : ℝ) 1),
              ‖mixedExpPoly θ (n - 2) (intFinsetIoc a b) α β‖ ^ (2 * r₀)
        ≤ (Real.pi ^ 2 / 2) * (mixedMomentDiagCount θ r₀ (n - 2) I (1 / 2) 0 : ℝ) := hdiag1
      _ ≤ (Real.pi ^ 2 / 2) *
            (mixedMomentIntervalCount θ r₀ m_n (n - 2) I I (1 / 2) 0 : ℝ) := by gcongr
      _ ≤ (Real.pi ^ 2 / 2) *
            ((Real.pi ^ 2 / 4) * (m : ℝ) ^ (2 * (r₀ - m_n)) * (Real.pi ^ 2 / 2) *
              ((Real.pi ^ 2 / 4) * (S_n.card : ℝ) * ((Real.pi ^ 2 / 2) * Cslice *
                ∫ α in Set.Icc (-1 : ℝ) 1,
                  ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
                    ‖mixedExpPoly θ (n - 1) (J q₀) α β‖ ^ (2 * (r₀ - m_n))))) := by
          gcongr; exact h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      _ = _ := by ring
  have hq₀_le : q₀.val ≤ ⌊X ^ (((n - 1 : ℕ) : ℝ)⁻¹ - (n : ℝ)⁻¹)⌋₊ := by
    have hlt := q₀.isLt.trans_le hm_le
    rw [hdiv_sub] at hlt; omega
  refine ⟨q₀.val, hq₀_le, ?_⟩
  dsimp only
  rw [← hq₀_props.1, ← hq₀_props.2.1]
  refine ⟨hT_props.1, hT_props.2.1, hT_props.2.2.1, hT_props.2.2.2, ?_⟩
  have hJ_new_nn : 0 ≤ ∫ α in Set.Icc (-1 : ℝ) 1,
      ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
        ‖mixedExpPoly θ (n - 1) (J q₀) α β‖ ^ (2 * (r₀ - m_n)) :=
    setIntegral_nonneg measurableSet_Icc fun _ _ ↦
      setIntegral_nonneg (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun _ _ ↦
        by positivity
  have hcoeff_bd :
      (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (m : ℝ) ^ (2 * (r₀ - m_n)) *
        (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (S_n.card : ℝ) * (Real.pi ^ 2 / 2) * Cslice ≤
      C_tot * X ^ (2 * (r₀ : ℝ) / ((n * (n - 1) : ℕ) : ℝ) -
        2 * (m_n : ℝ) / ((n * (n - 1) : ℕ) : ℝ) +
        (2 * (m_n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / 2) + ε) := by
    have hmul : (m : ℝ) ^ (2 * (r₀ - m_n)) * (S_n.card : ℝ) ≤
        (K_grid * X ^ (2 * (r₀ : ℝ) / ((n * (n - 1) : ℕ) : ℝ) -
            2 * (m_n : ℝ) / ((n * (n - 1) : ℕ) : ℝ))) *
          (A_dio * X ^ (2 * (m_n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / 2 + ε)) :=
      mul_le_mul hpow_m hSn_card (Nat.cast_nonneg _) (by positivity)
    have hXmul : X ^ (2 * (r₀ : ℝ) / ((n * (n - 1) : ℕ) : ℝ) -
          2 * (m_n : ℝ) / ((n * (n - 1) : ℕ) : ℝ)) *
          X ^ (2 * (m_n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / 2 + ε) =
        X ^ (2 * (r₀ : ℝ) / ((n * (n - 1) : ℕ) : ℝ) -
          2 * (m_n : ℝ) / ((n * (n - 1) : ℕ) : ℝ) +
          (2 * (m_n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / 2) + ε) := by
      rw [← Real.rpow_add hX_pos]; congr 1; ring
    calc (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (m : ℝ) ^ (2 * (r₀ - m_n)) *
          (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (S_n.card : ℝ) * (Real.pi ^ 2 / 2) * Cslice
        = (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) *
            (Real.pi ^ 2 / 2) * Cslice * ((m : ℝ) ^ (2 * (r₀ - m_n)) * (S_n.card : ℝ)) := by ring
      _ ≤ (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) * (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4) *
            (Real.pi ^ 2 / 2) * Cslice *
            ((K_grid * X ^ (2 * (r₀ : ℝ) / ((n * (n - 1) : ℕ) : ℝ) -
                2 * (m_n : ℝ) / ((n * (n - 1) : ℕ) : ℝ))) *
              (A_dio * X ^ (2 * (m_n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / 2 + ε))) := by gcongr
      _ = C_tot * (X ^ (2 * (r₀ : ℝ) / ((n * (n - 1) : ℕ) : ℝ) -
              2 * (m_n : ℝ) / ((n * (n - 1) : ℕ) : ℝ)) *
            X ^ (2 * (m_n : ℝ) / ((n - 1 : ℕ) : ℝ) - 1 / 2 + ε)) := by
          dsimp [C_tot]; ring
      _ = _ := by rw [hXmul]
  exact hchain.trans (mul_le_mul_of_nonneg_right hcoeff_bd hJ_new_nn)

/-! ### 2. Iterative compression (`\label{lem:meancase2}`, `\label{lem:meancasegen}`) -/

private lemma integral_Icc_realExpSum_trivial_le {θ X κ : ℝ} (hX : 1 ≤ X) (hκ : 0 ≤ κ) (r : ℕ) :
    ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
      2 * κ * (2 * X + 1) ^ (2 * r) := by
  have hcard : ((intFinsetIoc X (2 * X)).card : ℝ) ≤ 2 * X + 1 :=
    (card_intFinsetIoc_le (by linarith)).trans (by linarith)
  have hpt : ∀ α : ℝ, ‖realExpSum θ X α‖ ^ (2 * r) ≤ (2 * X + 1) ^ (2 * r) := fun α ↦
    pow_le_pow_left₀ (norm_nonneg _) ((norm_realExpSum_le θ X α).trans hcard) _
  have hint : IntegrableOn (fun α : ℝ ↦ ‖realExpSum θ X α‖ ^ (2 * r)) (Set.Icc (-κ) κ) :=
    ((continuous_realExpSum θ X).norm.pow _).continuousOn.integrableOn_compact isCompact_Icc
  calc ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r)
      ≤ ∫ _α in Set.Icc (-κ) κ, (2 * X + 1) ^ (2 * r) :=
        setIntegral_mono_on hint (integrableOn_const isCompact_Icc.measure_lt_top.ne)
          measurableSet_Icc fun α _ ↦ hpt α
    _ = 2 * κ * (2 * X + 1) ^ (2 * r) := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]; ring

private lemma rpow_bound_on_one_to_X0 {e X₀ X : ℝ} (hX1 : 1 ≤ X) (hXX₀ : X ≤ X₀) :
    1 ≤ max 1 (X₀ ^ (-e)) * X ^ e := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le hX_pos hXX₀
  rcases le_or_gt 0 e with he | he
  · calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ ≤ max 1 (X₀ ^ (-e)) * X ^ e :=
          mul_le_mul (le_max_left _ _) (Real.one_le_rpow hX1 he) zero_le_one
            (le_trans zero_le_one (le_max_left _ _))
  · have hlo : X₀ ^ e ≤ X ^ e := Real.rpow_le_rpow_of_nonpos hX_pos hXX₀ he.le
    calc (1 : ℝ) = X₀ ^ (-e) * X₀ ^ e := by
          rw [← Real.rpow_add hX₀_pos, neg_add_cancel, Real.rpow_zero]
      _ ≤ max 1 (X₀ ^ (-e)) * X ^ e :=
          mul_le_mul (le_max_right _ _) hlo (Real.rpow_nonneg hX₀_pos.le _)
            (le_trans zero_le_one (le_max_left _ _))

private lemma integral_mixedExpPoly_mono_subset (θ : ℝ) (r₀ d : ℕ) {I J : Finset ℤ}
    (hIJ : I ⊆ J) :
    ∫ α in Set.Icc (-1 : ℝ) 1,
        ∫ β in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1),
          ‖mixedExpPoly θ d I α β‖ ^ (2 * r₀) ≤
      ((Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4)) *
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ d J α β‖ ^ (2 * r₀) := by
  have h1 := integral_Icc_one_le_mixedMomentDiagCount_half θ r₀ d I
  have h2 : mixedMomentDiagCount θ r₀ d I (1 / 2) 0 ≤ mixedMomentDiagCount θ r₀ d J (1 / 2) 0 :=
    mixedMomentDiagCount_mono hIJ le_rfl
  have h3 := mixedMomentDiagCount_half_le_integral θ r₀ d J 0
  calc ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ d I α β‖ ^ (2 * r₀)
      ≤ (Real.pi ^ 2 / 2) * (mixedMomentDiagCount θ r₀ d I (1 / 2) 0 : ℝ) := h1
    _ ≤ (Real.pi ^ 2 / 2) * (mixedMomentDiagCount θ r₀ d J (1 / 2) 0 : ℝ) := by gcongr
    _ ≤ (Real.pi ^ 2 / 2) * ((Real.pi ^ 2 / 4) *
          ∫ α in Set.Icc (-1 : ℝ) 1,
            ∫ β in Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1),
              ‖mixedExpPoly θ d J α β‖ ^ (2 * r₀)) := by gcongr
    _ = _ := by ring

private lemma meanValue_compress_core {θ : ℝ} (hθ : 3 < θ) {n : ℕ} (hn3 : 3 ≤ n)
    (hnθ : (n : ℝ) ≤ θ) (m : ℕ → ℕ)
    (hadm : ∀ k ∈ Finset.Icc 3 n, IsAdmissibleDiophantinePair (m k) k) (r : ℕ)
    (hMn_le : ∑ k ∈ Finset.Icc 3 n, m k ≤ r) {ε : ℝ} (hε : 0 < ε) :
    let M_n := ∑ k ∈ Finset.Icc 3 n, m k
    ∃ C > 0, ∀ X : ℝ, 2 ≤ X →
      ∃ q : ℕ → ℕ,
        (∀ i ∈ Finset.Icc 1 (n - 1),
          q i ≤ ⌊X ^ (((i : ℝ)⁻¹) - ((i + 1 : ℕ) : ℝ)⁻¹)⌋₊) ∧
        let a := dyadicCellStart X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (n - 1) q
        let b := min (a + X ^ ((n : ℝ)⁻¹)) (2 * X)
        X ≤ a ∧ a ≤ b ∧ b ≤ 2 * X ∧ b - a ≤ X ^ ((n : ℝ)⁻¹) ∧
        (∀ κ : ℝ, 1 ≤ κ →
          ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
            C * κ *
              X ^ (2 * (r : ℝ) * (1 - (n : ℝ)⁻¹) + 2 * (M_n : ℝ) / (n : ℝ) -
                ((n - 1 : ℕ) : ℝ) / 2 + ε) *
              ∫ α in Set.Icc (-1 : ℝ) 1,
                ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
                  ‖mixedExpPoly θ (n - 1) (intFinsetIoc a b) α β‖ ^ (2 * r - 2 * M_n)) := by
  revert hnθ hadm hMn_le ε hε
  induction n, hn3 using Nat.le_induction with
  | base =>
    intro hnθ hadm hMn_le ε hε
    have hIcc3 : Finset.Icc 3 3 = {3} := rfl
    have hm3_le : m 3 ≤ r := by simpa [hIcc3] using hMn_le
    have hm3_ne : m 3 ≠ 0 := fun h0 ↦
      not_isAdmissibleDiophantinePair_zero (by omega) (h0 ▸ hadm 3 (by simp))
    have hr1 : 1 ≤ r := by omega
    obtain ⟨C₁, hC₁_pos, hpoul⟩ := poulias_first_level_compression (by linarith : 1 < θ) hr1
    obtain ⟨C_sl1, hC_sl1_pos, hsl1⟩ :=
      mixedMomentDiagCount_slice_succ (θ := θ) (d := 1) (r₀ := r) le_rfl (by norm_num; linarith)
    obtain ⟨C_step3, hC_step3_pos, hstep3⟩ :=
      inductive_compression_step (θ := θ) (n := 3) (m_n := m 3) (r₀ := r) le_rfl hnθ hm3_le
        (hadm 3 (by simp)) hε
    let K_sub : ℝ := (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4)
    let C_tot : ℝ := C₁ * (Real.pi ^ 2 / 2) * C_sl1 * C_step3 * K_sub
    refine ⟨C_tot, by positivity, fun X hX ↦ ?_⟩
    have hX1 : 1 ≤ X := by linarith
    have hX_pos : 0 < X := by linarith
    obtain ⟨q₁, hq₁_le, ha₁X, ha₁b₁, hb₁2X, hlen₁, hpoul_bd⟩ := hpoul X hX1
    set a₁ : ℝ := X + (q₁ : ℝ) * X ^ (1 / 2 : ℝ)
    set b₁ : ℝ := min (a₁ + X ^ (1 / 2 : ℝ)) (2 * X)
    let I₁ : Finset ℤ := intFinsetIoc a₁ b₁
    have hdeg0 : ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ I₁ α‖ ^ (2 * r) ≤
        (Real.pi ^ 2 / 2) * C_sl1 *
          ∫ α in Set.Icc (-1 : ℝ) 1,
            ∫ β in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
              ‖mixedExpPoly θ 1 I₁ α β‖ ^ (2 * r) := by
      have h1 := integral_Icc_one_le_mixedMomentDiagCount_half_zero_deg θ r I₁
      have hlen₁' : b₁ - a₁ ≤ X ^ (((1 : ℕ) + 1 : ℝ)⁻¹) := by
        rwa [show (((1 : ℕ) + 1 : ℝ)⁻¹) = (1 / 2 : ℝ) by norm_num]
      have h2 := hsl1 X hX a₁ b₁ ha₁X ha₁b₁ hb₁2X hlen₁'
      calc ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ I₁ α‖ ^ (2 * r)
          ≤ (Real.pi ^ 2 / 2) * (mixedMomentDiagCount θ r 0 I₁ (1 / 2) 0 : ℝ) := h1
        _ ≤ (Real.pi ^ 2 / 2) * (C_sl1 * ∫ α in Set.Icc (-1 : ℝ) 1,
              ∫ β in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
                ‖mixedExpPoly θ 1 I₁ α β‖ ^ (2 * r)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    have hlen₁'' : b₁ - a₁ ≤ X ^ (((3 - 1 : ℕ) : ℝ)⁻¹) := by
      rwa [show (((3 - 1 : ℕ) : ℝ)⁻¹) = (1 / 2 : ℝ) by norm_num]
    obtain ⟨q₂, hq₂_le, ha₂X, ha₂b₂, hb₂2X, hlen₂, hstep3_bd⟩ :=
      hstep3 X hX a₁ b₁ ha₁X ha₁b₁ hb₁2X hlen₁''
    let γ : ℕ → ℝ := fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹
    let q_vec : ℕ → ℕ := Function.update (Function.update (fun _ ↦ 0) 1 q₁) 2 q₂
    have hq_bounds : ∀ i ∈ Finset.Icc 1 2,
        q_vec i ≤ ⌊X ^ (((i : ℝ)⁻¹) - ((i + 1 : ℕ) : ℝ)⁻¹)⌋₊ := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · have hq1 : q_vec 1 = q₁ := by simp [q_vec]
        rw [hq1, show (((1 : ℕ) : ℝ)⁻¹) - ((1 + 1 : ℕ) : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
        exact hq₁_le
      · have hq2 : q_vec 2 = q₂ := by simp [q_vec]
        rw [hq2]; exact hq₂_le
    have hstart2 : dyadicCellStart X γ 2 q_vec = a₁ + (q₂ : ℝ) * X ^ (((3 : ℕ) : ℝ)⁻¹) := by
      dsimp [q_vec]
      rw [dyadicCellStart_succ_update, dyadicCellStart_succ_update, dyadicCellStart_zero]
      dsimp [a₁, γ]; norm_num
    let a₂ : ℝ := dyadicCellStart X γ 2 q_vec
    let b₂ : ℝ := min (a₂ + X ^ (((3 : ℕ) : ℝ)⁻¹)) (2 * X)
    have ha₂_eq : a₂ = a₁ + (q₂ : ℝ) * X ^ (((3 : ℕ) : ℝ)⁻¹) := hstart2
    have ha₂_geX : X ≤ a₂ := by rw [ha₂_eq]; exact ha₂X
    have ha₂_le_2X : a₂ ≤ 2 * X := by rw [ha₂_eq]; exact ha₂b₂.trans hb₂2X
    have hab₂_final : a₂ ≤ b₂ :=
      le_min (by linarith [Real.rpow_nonneg hX_pos.le (((3 : ℕ) : ℝ)⁻¹)]) ha₂_le_2X
    have hb₂_le_2X : b₂ ≤ 2 * X := min_le_right _ _
    have hba₂_len : b₂ - a₂ ≤ X ^ (((3 : ℕ) : ℝ)⁻¹) := by
      dsimp [b₂]; linarith [min_le_left (a₂ + X ^ (((3 : ℕ) : ℝ)⁻¹)) (2 * X)]
    have hsub_int : intFinsetIoc (a₁ + (q₂ : ℝ) * X ^ (((3 : ℕ) : ℝ)⁻¹))
          (min (a₁ + (q₂ : ℝ) * X ^ (((3 : ℕ) : ℝ)⁻¹) + X ^ (((3 : ℕ) : ℝ)⁻¹)) b₁) ⊆
        intFinsetIoc a₂ b₂ := by
      rw [← ha₂_eq]
      exact intFinsetIoc_subset_intFinsetIoc le_rfl
        (min_le_min le_rfl (min_le_right _ _))
    have hmono_int := integral_mixedExpPoly_mono_subset θ (r - m 3) 2 hsub_int
    refine ⟨q_vec, hq_bounds, ?_⟩
    dsimp only
    rw [show 3 - 1 = 2 from rfl]
    refine ⟨ha₂_geX, hab₂_final, hb₂_le_2X, hba₂_len, fun κ hκ ↦ ?_⟩
    have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
    have hp_κ := hpoul_bd κ hκ
    have hM3 : ∑ k ∈ Finset.Icc 3 3, m k = m 3 := by simp
    have h2r_sub : 2 * (r - m 3) = 2 * r - 2 * ∑ k ∈ Finset.Icc 3 3, m k := by
      rw [hM3]; omega
    have hexp_eq : ((r : ℝ) - 1 / 2) +
        (2 * (r : ℝ) / ((3 * (3 - 1) : ℕ) : ℝ) -
          2 * (m 3 : ℝ) / ((3 * (3 - 1) : ℕ) : ℝ) +
          (2 * (m 3 : ℝ) / ((3 - 1 : ℕ) : ℝ) - 1 / 2) + ε) =
        2 * (r : ℝ) * (1 - ((3 : ℕ) : ℝ)⁻¹) +
          2 * ((∑ k ∈ Finset.Icc 3 3, m k : ℕ) : ℝ) / ((3 : ℕ) : ℝ) -
          ((3 - 1 : ℕ) : ℝ) / 2 + ε := by
      rw [hM3]; push_cast; norm_num; ring
    have hJ_nn : 0 ≤ ∫ α in Set.Icc (-1 : ℝ) 1,
        ∫ β in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
          ‖mixedExpPoly θ 2 (intFinsetIoc a₂ b₂) α β‖ ^
            (2 * r - 2 * ∑ k ∈ Finset.Icc 3 3, m k) :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        setIntegral_nonneg (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun _ _ ↦
          by positivity
    rw [h2r_sub] at hmono_int hstep3_bd
    calc ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r)
        ≤ C₁ * κ * X ^ ((r : ℝ) - 1 / 2) *
            ∫ α in Set.Icc (-1 : ℝ) 1, ‖realExpSumOn θ I₁ α‖ ^ (2 * r) := hp_κ
      _ ≤ C₁ * κ * X ^ ((r : ℝ) - 1 / 2) *
            ((Real.pi ^ 2 / 2) * C_sl1 *
              ∫ α in Set.Icc (-1 : ℝ) 1,
                ∫ β in Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1),
                  ‖mixedExpPoly θ 1 I₁ α β‖ ^ (2 * r)) := by gcongr
      _ ≤ C₁ * κ * X ^ ((r : ℝ) - 1 / 2) *
            ((Real.pi ^ 2 / 2) * C_sl1 *
              (C_step3 * X ^ (2 * (r : ℝ) / ((3 * (3 - 1) : ℕ) : ℝ) -
                  2 * (m 3 : ℝ) / ((3 * (3 - 1) : ℕ) : ℝ) +
                  (2 * (m 3 : ℝ) / ((3 - 1 : ℕ) : ℝ) - 1 / 2) + ε) *
                (K_sub * ∫ α in Set.Icc (-1 : ℝ) 1,
                  ∫ β in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
                    ‖mixedExpPoly θ 2 (intFinsetIoc a₂ b₂) α β‖ ^
                      (2 * r - 2 * ∑ k ∈ Finset.Icc 3 3, m k)))) := by
          gcongr
          exact hstep3_bd.trans (mul_le_mul_of_nonneg_left hmono_int (by positivity))
      _ = C_tot * κ *
            (X ^ ((r : ℝ) - 1 / 2) *
              X ^ (2 * (r : ℝ) / ((3 * (3 - 1) : ℕ) : ℝ) -
                2 * (m 3 : ℝ) / ((3 * (3 - 1) : ℕ) : ℝ) +
                (2 * (m 3 : ℝ) / ((3 - 1 : ℕ) : ℝ) - 1 / 2) + ε)) *
            ∫ α in Set.Icc (-1 : ℝ) 1,
              ∫ β in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
                ‖mixedExpPoly θ 2 (intFinsetIoc a₂ b₂) α β‖ ^
                  (2 * r - 2 * ∑ k ∈ Finset.Icc 3 3, m k) := by
          dsimp [C_tot]; ring
      _ = _ := by rw [← Real.rpow_add hX_pos, hexp_eq]
  | succ n hn3 ih =>
    intro hn1_θ hadm hMn1_le ε hε
    have hn_θ : (n : ℝ) ≤ θ := (by exact_mod_cast Nat.le_succ n : (n : ℝ) ≤ (n + 1 : ℕ)).trans hn1_θ
    have hadm_n : ∀ k ∈ Finset.Icc 3 n, IsAdmissibleDiophantinePair (m k) k := fun k hk ↦
      hadm k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
        (Finset.mem_Icc.mp hk).2.trans (Nat.le_succ n)⟩)
    have hsum_succ : ∑ k ∈ Finset.Icc 3 (n + 1), m k =
        (∑ k ∈ Finset.Icc 3 n, m k) + m (n + 1) :=
      Finset.sum_Icc_succ_top (by omega) m
    let M_n : ℕ := ∑ k ∈ Finset.Icc 3 n, m k
    have hMn_le : M_n ≤ r := by dsimp [M_n]; omega
    have hmn1_le : m (n + 1) ≤ r - M_n := by dsimp [M_n]; omega
    obtain ⟨C_prev, hC_prev_pos, hprev⟩ := ih hn_θ hadm_n hMn_le (half_pos hε)
    obtain ⟨C_step, hC_step_pos, hstep⟩ :=
      inductive_compression_step (θ := θ) (n := n + 1) (m_n := m (n + 1)) (r₀ := r - M_n)
        (by omega) hn1_θ hmn1_le (hadm (n + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
        (half_pos hε)
    let K_sub : ℝ := (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / 4)
    let C_tot : ℝ := C_prev * C_step * K_sub
    refine ⟨C_tot, by positivity, fun X hX ↦ ?_⟩
    have hX_pos : 0 < X := by linarith
    obtain ⟨q_prev, hq_prev, ha_prevX, hab_prev, hb_prev2X, hlen_prev, hprev_bd⟩ := hprev X hX
    let γ : ℕ → ℝ := fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹
    set a_prev : ℝ := dyadicCellStart X γ (n - 1) q_prev
    set b_prev : ℝ := min (a_prev + X ^ ((n : ℝ)⁻¹)) (2 * X)
    have h2r₀ : 2 * r - 2 * M_n = 2 * (r - M_n) := by omega
    obtain ⟨q_next, hq_next_le, ha_nextX, hab_next, hb_next2X, hlen_next, hstep_bd⟩ :=
      hstep X hX a_prev b_prev ha_prevX hab_prev hb_prev2X (by simpa using hlen_prev)
    let q_new : ℕ → ℕ := Function.update q_prev n q_next
    have hq_new_bounds : ∀ i ∈ Finset.Icc 1 n,
        q_new i ≤ ⌊X ^ (((i : ℝ)⁻¹) - ((i + 1 : ℕ) : ℝ)⁻¹)⌋₊ := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      rcases Nat.eq_or_lt_of_le hi.2 with rfl | hi_lt
      · simp only [q_new, Function.update_self]
        simpa using hq_next_le
      · have hne : i ≠ n := by omega
        simp only [q_new, Function.update_of_ne hne]
        exact hq_prev i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
    have hstart_new : dyadicCellStart X γ n q_new =
        a_prev + (q_next : ℝ) * X ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
      have hq_eq : q_new = Function.update q_prev ((n - 1) + 1) q_next := by
        dsimp [q_new]; rw [← hn_eq]
      conv_lhs => rw [hn_eq, hq_eq, dyadicCellStart_succ_update]
      dsimp [a_prev, γ]; rw [← hn_eq]
    let a_new : ℝ := dyadicCellStart X γ n q_new
    let b_new : ℝ := min (a_new + X ^ (((n + 1 : ℕ) : ℝ)⁻¹)) (2 * X)
    have ha_newX : X ≤ a_new := by dsimp [a_new]; rw [hstart_new]; exact ha_nextX
    have ha_new_le_2X : a_new ≤ 2 * X := by
      dsimp [a_new]; rw [hstart_new]; exact hab_next.trans hb_next2X
    have hab_new : a_new ≤ b_new :=
      le_min (by linarith [Real.rpow_nonneg hX_pos.le (((n + 1 : ℕ) : ℝ)⁻¹)]) ha_new_le_2X
    have hb_new2X : b_new ≤ 2 * X := min_le_right _ _
    have hlen_new : b_new - a_new ≤ X ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
      linarith [min_le_left (a_new + X ^ (((n + 1 : ℕ) : ℝ)⁻¹)) (2 * X)]
    have hsub_int : intFinsetIoc (a_prev + (q_next : ℝ) * X ^ (((n + 1 : ℕ) : ℝ)⁻¹))
          (min (a_prev + (q_next : ℝ) * X ^ (((n + 1 : ℕ) : ℝ)⁻¹) +
            X ^ (((n + 1 : ℕ) : ℝ)⁻¹)) b_prev) ⊆
        intFinsetIoc a_new b_new := by
      rw [← hstart_new]
      exact intFinsetIoc_subset_intFinsetIoc le_rfl (min_le_min le_rfl (min_le_right _ _))
    have hmono_int := integral_mixedExpPoly_mono_subset θ (r - M_n - m (n + 1)) n hsub_int
    have h2r_final : 2 * (r - M_n - m (n + 1)) =
        2 * r - 2 * ∑ k ∈ Finset.Icc 3 (n + 1), m k := by
      rw [hsum_succ]; dsimp [M_n]; omega
    rw [h2r_final] at hmono_int
    rw [show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega, ← h2r₀, h2r_final] at hstep_bd
    refine ⟨q_new, ?_, ?_⟩
    · simpa using hq_new_bounds
    · dsimp only
      rw [show n + 1 - 1 = n by omega]
      refine ⟨ha_newX, hab_new, hb_new2X, hlen_new, fun κ hκ ↦ ?_⟩
      have hp_κ := hprev_bd κ hκ
      have hexp_eq :
          (2 * (r : ℝ) * (1 - (n : ℝ)⁻¹) + 2 * (M_n : ℝ) / (n : ℝ) -
              ((n - 1 : ℕ) : ℝ) / 2 + ε / 2) +
            (2 * ((r - M_n : ℕ) : ℝ) / (((n + 1) * n : ℕ) : ℝ) -
              2 * (m (n + 1) : ℝ) / (((n + 1) * n : ℕ) : ℝ) +
              (2 * (m (n + 1) : ℝ) / (n : ℝ) - 1 / 2) + ε / 2) =
          2 * (r : ℝ) * (1 - ((n + 1 : ℕ) : ℝ)⁻¹) +
            2 * ((∑ k ∈ Finset.Icc 3 (n + 1), m k : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) -
            (n : ℝ) / 2 + ε := by
        have hn_ne : (n : ℝ) ≠ 0 := by positivity
        have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hn_sub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        rw [hsum_succ, Nat.cast_sub hMn_le, Nat.cast_add, Nat.cast_mul, hn_sub1]
        dsimp [M_n] at *
        field_simp [hn_ne, hn1_ne]
        push_cast; ring
      calc ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r)
          ≤ C_prev * κ *
              X ^ (2 * (r : ℝ) * (1 - (n : ℝ)⁻¹) + 2 * (M_n : ℝ) / (n : ℝ) -
                ((n - 1 : ℕ) : ℝ) / 2 + ε / 2) *
              ∫ α in Set.Icc (-1 : ℝ) 1,
                ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
                  ‖mixedExpPoly θ (n - 1) (intFinsetIoc a_prev b_prev) α β‖ ^
                    (2 * r - 2 * M_n) := hp_κ
        _ ≤ C_prev * κ *
              X ^ (2 * (r : ℝ) * (1 - (n : ℝ)⁻¹) + 2 * (M_n : ℝ) / (n : ℝ) -
                ((n - 1 : ℕ) : ℝ) / 2 + ε / 2) *
              (C_step * X ^ (2 * ((r - M_n : ℕ) : ℝ) / (((n + 1) * n : ℕ) : ℝ) -
                  2 * (m (n + 1) : ℝ) / (((n + 1) * n : ℕ) : ℝ) +
                  (2 * (m (n + 1) : ℝ) / (n : ℝ) - 1 / 2) + ε / 2) *
                (K_sub * ∫ α in Set.Icc (-1 : ℝ) 1,
                  ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
                    ‖mixedExpPoly θ n (intFinsetIoc a_new b_new) α β‖ ^
                      (2 * r - 2 * ∑ k ∈ Finset.Icc 3 (n + 1), m k))) := by
            gcongr
            exact hstep_bd.trans (mul_le_mul_of_nonneg_left hmono_int (by positivity))
        _ = C_tot * κ *
              (X ^ (2 * (r : ℝ) * (1 - (n : ℝ)⁻¹) + 2 * (M_n : ℝ) / (n : ℝ) -
                  ((n - 1 : ℕ) : ℝ) / 2 + ε / 2) *
                X ^ (2 * ((r - M_n : ℕ) : ℝ) / (((n + 1) * n : ℕ) : ℝ) -
                  2 * (m (n + 1) : ℝ) / (((n + 1) * n : ℕ) : ℝ) +
                  (2 * (m (n + 1) : ℝ) / (n : ℝ) - 1 / 2) + ε / 2)) *
              ∫ α in Set.Icc (-1 : ℝ) 1,
                ∫ β in Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1),
                  ‖mixedExpPoly θ n (intFinsetIoc a_new b_new) α β‖ ^
                    (2 * r - 2 * ∑ k ∈ Finset.Icc 3 (n + 1), m k) := by
            dsimp [C_tot]; ring
        _ = _ := by rw [← Real.rpow_add hX_pos, hexp_eq]

/-- **General iterative subinterval compression (`\label{lem:meancasegen}`)**: for any real `θ > 3`,
integer `3 ≤ n` with `(n : ℝ) ≤ θ` (equivalently `n ≤ ⌊θ⌋₊`), family `(m k, k)` of admissible
Diophantine pairs for `3 ≤ k ≤ n` with `M_n = ∑_{k=3}^n m k ≤ r`, and `ε > 0`, there exists `C > 0`
such that for every `X ≥ 1` and `κ ≥ 1` there is a level-`(n - 1)` subinterval cell `I₀ ⊆ (X, 2X]`
(given by `dyadicCell X (fun v ↦ (v + 1)⁻¹) (n - 1) q ∩ intFinsetIoc X (2 * X)` for bounded
coordinates `q`) of real width at most `X ^ (n⁻¹)` satisfying
$$\int_{-\kappa}^{\kappa} |g(\alpha; X)|^{2r}\,\mathrm{d}\alpha
  \le C \kappa X^{2r(1 - 1/n) + 2M_n/n - (n - 1)/2 + \varepsilon}
  \int_{-1}^{1} \int_{[0, 1]^{n-1}} |H(\alpha, \boldsymbol{\beta}_{n-1}; I_0)|^{2r - 2M_n}\,
  \mathrm{d}\boldsymbol{\beta}_{n-1}\,\mathrm{d}\alpha.$$ -/
theorem meanValue_compress {θ : ℝ} (hθ : 3 < θ) {n : ℕ} (hn3 : 3 ≤ n) (hnθ : (n : ℝ) ≤ θ)
    (m : ℕ → ℕ) (hadm : ∀ k ∈ Finset.Icc 3 n, IsAdmissibleDiophantinePair (m k) k)
    {r : ℕ} (hMn_le : ∑ k ∈ Finset.Icc 3 n, m k ≤ r) {ε : ℝ} (hε : 0 < ε) :
    let M_n := ∑ k ∈ Finset.Icc 3 n, m k
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → 1 ≤ κ →
      ∃ q : ℕ → ℕ,
        (∀ i ∈ Finset.Icc 1 (n - 1),
          q i ≤ ⌊X ^ (((i : ℝ)⁻¹) - ((i + 1 : ℕ) : ℝ)⁻¹)⌋₊) ∧
        let γ : ℕ → ℝ := fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹
        let a := dyadicCellStart X γ (n - 1) q
        let b := min (a + X ^ ((n : ℝ)⁻¹)) (2 * X)
        X ≤ a ∧ a ≤ b ∧ b ≤ 2 * X ∧ b - a ≤ X ^ ((n : ℝ)⁻¹) ∧
        intFinsetIoc a b = dyadicCell X γ (n - 1) q ∩ intFinsetIoc X (2 * X) ∧
        ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
          C * κ *
            X ^ (2 * (r : ℝ) * (1 - (n : ℝ)⁻¹) + 2 * (M_n : ℝ) / (n : ℝ) -
              ((n - 1 : ℕ) : ℝ) / 2 + ε) *
            ∫ α in Set.Icc (-1 : ℝ) 1,
              ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
                ‖mixedExpPoly θ (n - 1) (intFinsetIoc a b) α β‖ ^ (2 * r - 2 * M_n) := by
  let M_n : ℕ := ∑ k ∈ Finset.Icc 3 n, m k
  let e : ℝ := 2 * (r : ℝ) * (1 - (n : ℝ)⁻¹) + 2 * (M_n : ℝ) / (n : ℝ) -
    ((n - 1 : ℕ) : ℝ) / 2 + ε
  obtain ⟨C₂, hC₂_pos, hcore⟩ := meanValue_compress_core hθ hn3 hnθ m hadm r hMn_le hε
  let C₁ : ℝ := 2 * (5 : ℝ) ^ (2 * r) * (Real.pi ^ 2 / 4) * max 1 ((2 : ℝ) ^ (-e))
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₂_pos (le_max_right _ _), fun X κ hX hκ ↦ ?_⟩
  have hinter_eq : ∀ q : ℕ → ℕ,
      let γ : ℕ → ℝ := fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹
      let a := dyadicCellStart X γ (n - 1) q
      let b := min (a + X ^ ((n : ℝ)⁻¹)) (2 * X)
      X ≤ a → intFinsetIoc a b = dyadicCell X γ (n - 1) q ∩ intFinsetIoc X (2 * X) := by
    intro q γ a b haX
    have hγn : γ (n - 1) = (n : ℝ)⁻¹ := by dsimp [γ]; rw [Nat.sub_add_cancel (by omega)]
    rw [dyadicCell_def, hγn]
    ext x; simp only [Finset.mem_inter, mem_intFinsetIoc, b, a, le_min_iff]
    exact ⟨fun ⟨hax, hxb1, hxb2⟩ ↦ ⟨⟨hax, hxb1⟩, ⟨lt_of_le_of_lt haX hax, hxb2⟩⟩,
      fun ⟨⟨hax, hxb1⟩, ⟨_, hxb2⟩⟩ ↦ ⟨hax, hxb1, hxb2⟩⟩
  rcases le_or_gt 2 X with hX2 | hX_lt2
  · obtain ⟨q, hq_bd, haX, hab, hb2X, hlen, hbd⟩ := hcore X hX2
    refine ⟨q, hq_bd, haX, hab, hb2X, hlen, hinter_eq q haX, ?_⟩
    have hnn : 0 ≤ κ * X ^ e *
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ (n - 1)
              (intFinsetIoc (dyadicCellStart X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (n - 1) q)
                (min (dyadicCellStart X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (n - 1) q +
                  X ^ ((n : ℝ)⁻¹)) (2 * X))) α β‖ ^ (2 * r - 2 * M_n) := by
      refine mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith) _)) ?_
      exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        setIntegral_nonneg (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun _ _ ↦
          by positivity
    exact (hbd κ hκ).trans (by
      have := mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hnn
      dsimp [e, M_n] at this ⊢; linarith)
  · let γ : ℕ → ℝ := fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹
    let q₀ : ℕ → ℕ := fun _ ↦ 0
    have hstart0 : dyadicCellStart X γ (n - 1) q₀ = X := by simp [dyadicCellStart_def, q₀]
    have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
    have hab0 : X ≤ min (X + X ^ ((n : ℝ)⁻¹)) (2 * X) :=
      le_min (by linarith [Real.rpow_nonneg hX_pos.le ((n : ℝ)⁻¹)]) (by linarith)
    have hinter0 : intFinsetIoc X (min (X + X ^ ((n : ℝ)⁻¹)) (2 * X)) =
        dyadicCell X γ (n - 1) q₀ ∩ intFinsetIoc X (2 * X) := by
      have hh := hinter_eq q₀ (hstart0.symm.le)
      dsimp [γ] at hh ⊢
      rwa [hstart0] at hh
    refine ⟨q₀, fun _ _ ↦ Nat.zero_le _, ?_⟩
    dsimp only
    rw [hstart0]
    refine ⟨le_rfl, hab0, min_le_right _ _,
      by linarith [min_le_left (X + X ^ ((n : ℝ)⁻¹)) (2 * X)], hinter0, ?_⟩
    let I₀ : Finset ℤ := intFinsetIoc X (min (X + X ^ ((n : ℝ)⁻¹)) (2 * X))
    have hX_pow_ge1 : 1 ≤ X ^ ((n : ℝ)⁻¹) := Real.one_le_rpow hX (by positivity)
    let x₀ : ℤ := ⌊X⌋ + 1
    have hx₀_mem : x₀ ∈ I₀ := by
      rw [mem_intFinsetIoc]
      have hx₀_gt : X < (x₀ : ℝ) := by dsimp [x₀]; push_cast; exact Int.lt_floor_add_one X
      have hx₀_le1 : (x₀ : ℝ) ≤ X + 1 := by dsimp [x₀]; push_cast; linarith [Int.floor_le X]
      exact ⟨hx₀_gt, le_min (by linarith) (by linarith)⟩
    have hdiag_ge1 : 1 ≤ mixedMomentDiagCount θ (r - M_n) (n - 1) I₀ (1 / 2) 0 := by
      rw [mixedMomentDiagCount_def, mixedMomentIntervalCount_def, mixedMomentCount_def]
      refine Finset.card_pos.mpr ⟨(fun _ ↦ x₀, fun _ ↦ x₀), ?_⟩
      rw [mem_mixedMomentSolFinset_of_le le_rfl]
      refine ⟨?_, fun i hi ↦ absurd i.isLt (not_lt.mpr hi), by simp,
        fun _ ↦ ⟨by simp, fun _ _ ↦ by simp⟩⟩
      simp [Finset.mem_product, Fintype.mem_piFinset, hx₀_mem]
    have hint_bd := mixedMomentDiagCount_half_le_integral θ (r - M_n) (n - 1) I₀ 0
    have h2r_eq : 2 * (r - M_n) = 2 * r - 2 * M_n := by omega
    rw [h2r_eq] at hint_bd
    have hpi_ge : 1 ≤ (Real.pi ^ 2 / 4) *
        ∫ α in Set.Icc (-1 : ℝ) 1,
          ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
            ‖mixedExpPoly θ (n - 1) I₀ α β‖ ^ (2 * r - 2 * M_n) :=
      (by exact_mod_cast hdiag_ge1 : (1 : ℝ) ≤ _).trans hint_bd
    have htriv := integral_Icc_realExpSum_trivial_le (θ := θ) hX (by linarith : 0 ≤ κ) r
    have h2X1 : (2 * X + 1) ^ (2 * r) ≤ (5 : ℝ) ^ (2 * r) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    have hrpow_lo := rpow_bound_on_one_to_X0 (e := e) hX hX_lt2.le
    set J_val : ℝ := ∫ α in Set.Icc (-1 : ℝ) 1,
      ∫ β in Set.pi Set.univ (fun _ : Fin (n - 1) ↦ Set.Icc (0 : ℝ) 1),
        ‖mixedExpPoly θ (n - 1) I₀ α β‖ ^ (2 * r - 2 * M_n)
    have hJ_nn : 0 ≤ J_val :=
      setIntegral_nonneg measurableSet_Icc fun _ _ ↦
        setIntegral_nonneg (isCompact_univ_pi fun _ ↦ isCompact_Icc).measurableSet fun _ _ ↦
          by positivity
    calc ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r)
        ≤ 2 * κ * (5 : ℝ) ^ (2 * r) :=
          htriv.trans (mul_le_mul_of_nonneg_left h2X1 (by linarith))
      _ = (2 * (5 : ℝ) ^ (2 * r) * κ) * 1 * 1 := by ring
      _ ≤ (2 * (5 : ℝ) ^ (2 * r) * κ) * (max 1 ((2 : ℝ) ^ (-e)) * X ^ e) *
            ((Real.pi ^ 2 / 4) * J_val) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hrpow_lo (by positivity)) hpi_ge zero_le_one ?_
          exact mul_nonneg (by positivity)
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg hX_pos.le _))
      _ = C₁ * κ * X ^ e * J_val := by dsimp [C₁]; ring
      _ ≤ max C₁ C₂ * κ * X ^ e * J_val := by
          have hle := mul_le_mul_of_nonneg_right (le_max_left C₁ C₂)
            (mul_nonneg (mul_nonneg (by linarith : 0 ≤ κ) (Real.rpow_nonneg hX_pos.le e)) hJ_nn)
          linarith [show C₁ * (κ * X ^ e * J_val) = C₁ * κ * X ^ e * J_val by ring,
            show max C₁ C₂ * (κ * X ^ e * J_val) = max C₁ C₂ * κ * X ^ e * J_val by ring]

/-- **Base subinterval compression (`k = 3`, `\label{lem:meancase2}`)**: specialization of
`Papers.«arxiv-2608.18356».meanValue_compress` to `n = 3`. -/
theorem meanValue_base_three {θ : ℝ} (hθ : 3 < θ) {m₃ r : ℕ}
    (hadm : IsAdmissibleDiophantinePair m₃ 3) (hm₃ : m₃ ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ X κ : ℝ, 1 ≤ X → 1 ≤ κ →
      ∃ q : ℕ → ℕ,
        (∀ i ∈ Finset.Icc 1 2,
          q i ≤ ⌊X ^ (((i : ℝ)⁻¹) - ((i + 1 : ℕ) : ℝ)⁻¹)⌋₊) ∧
        let γ : ℕ → ℝ := fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹
        let a := dyadicCellStart X γ 2 q
        let b := min (a + X ^ ((3 : ℝ)⁻¹)) (2 * X)
        X ≤ a ∧ a ≤ b ∧ b ≤ 2 * X ∧ b - a ≤ X ^ ((3 : ℝ)⁻¹) ∧
        intFinsetIoc a b = dyadicCell X γ 2 q ∩ intFinsetIoc X (2 * X) ∧
        ∫ α in Set.Icc (-κ) κ, ‖realExpSum θ X α‖ ^ (2 * r) ≤
          C * κ * X ^ (4 * (r : ℝ) / 3 + 2 * (m₃ : ℝ) / 3 - 1 + ε) *
            ∫ α in Set.Icc (-1 : ℝ) 1,
              ∫ β in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
                ‖mixedExpPoly θ 2 (intFinsetIoc a b) α β‖ ^ (2 * r - 2 * m₃) := by
  have hIcc3 : Finset.Icc 3 3 = {3} := rfl
  obtain ⟨C, hC_pos, hcomp⟩ := meanValue_compress hθ le_rfl hθ.le (fun _ ↦ m₃)
    (fun k hk ↦ by rw [hIcc3, Finset.mem_singleton] at hk; subst hk; exact hadm)
    (by simpa [hIcc3] using hm₃) hε
  refine ⟨C, hC_pos, fun X κ hX hκ ↦ ?_⟩
  obtain ⟨q, hq_bd, haX, hab, hb2X, hlen, hinter, hbd⟩ := hcomp X κ hX hκ
  have h3_cast : ((3 : ℕ) : ℝ) = (3 : ℝ) := by norm_num
  have h3_sub : 3 - 1 = 2 := rfl
  change X ≤ dyadicCellStart X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (3 - 1) q at haX
  change dyadicCellStart X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (3 - 1) q ≤
    min (dyadicCellStart X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (3 - 1) q + X ^ (((3 : ℕ) : ℝ)⁻¹))
      (2 * X) at hab
  change min (dyadicCellStart X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (3 - 1) q +
    X ^ (((3 : ℕ) : ℝ)⁻¹)) (2 * X) ≤ 2 * X at hb2X
  change min (dyadicCellStart X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (3 - 1) q +
    X ^ (((3 : ℕ) : ℝ)⁻¹)) (2 * X) -
    dyadicCellStart X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (3 - 1) q ≤ X ^ (((3 : ℕ) : ℝ)⁻¹) at hlen
  change intFinsetIoc (dyadicCellStart X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (3 - 1) q)
    (min (dyadicCellStart X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (3 - 1) q +
      X ^ (((3 : ℕ) : ℝ)⁻¹)) (2 * X)) =
    dyadicCell X (fun v ↦ ((v + 1 : ℕ) : ℝ)⁻¹) (3 - 1) q ∩ intFinsetIoc X (2 * X) at hinter
  rw [h3_sub] at hq_bd haX hab hb2X hlen hinter hbd
  rw [h3_cast] at hab hb2X hlen hinter hbd
  have hexp : 2 * (r : ℝ) * (1 - (3 : ℝ)⁻¹) +
      2 * ((∑ _k ∈ Finset.Icc 3 3, m₃ : ℕ) : ℝ) / (3 : ℝ) - ((3 - 1 : ℕ) : ℝ) / 2 + ε =
      4 * (r : ℝ) / 3 + 2 * (m₃ : ℝ) / 3 - 1 + ε := by
    rw [hIcc3, Finset.sum_singleton]; push_cast; norm_num; ring
  have hpow : 2 * r - 2 * ∑ _k ∈ Finset.Icc 3 3, m₃ = 2 * r - 2 * m₃ := by
    rw [hIcc3, Finset.sum_singleton]
  rw [hexp, hpow] at hbd
  exact ⟨q, hq_bd, haX, hab, hb2X, hlen, hinter, hbd⟩

end Papers.arxiv_2608_18356
