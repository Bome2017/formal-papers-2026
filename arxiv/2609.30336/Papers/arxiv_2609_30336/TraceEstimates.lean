module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Zhan, Mei Lu, and Xiamiao Zhao,
   "The second-order term for the largest r-fork-free families", arXiv:2609.30336 (v1),
   https://arxiv.org/abs/2609.30336. Original paper copyright (c) 2026 Yiyan Zhan, Mei Lu, and
   Xiamiao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_30336.Blocks

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Trace Fiber Counts and Uniform Asymptotic Trace Estimates

This module formalizes the trace fiber counts $L_P$ and $U_P$ and Lemma 3.2
from Section 3 of Yiyan Zhan, Mei Lu, and Xiamiao Zhao, *The
second-order term for the largest $r$-fork-free families* (`arXiv:2609.30336v1`):

1. **Trace fiber counts $L_P$ and $U_P$**: `traceLowerCount` and `traceUpperCount` count the
   $(h - 1)$-subsets and $h$-subsets of $\mathrm{Fin}\,n$ whose intersection with a $d$-element
   block union $X_0$ equals $P \subseteq X_0$ (returning $0$ whenever $h - 1 < |P|$ or $h < |P|$).
2. **Uniform trace estimates**: for fixed $d$ and every $n \ge 2 d + 2$,
   explicit $O_d(n^{-1})$ bounds hold uniformly over all $P \subseteq X$ (with $|P| \le d$) and
   both parities $\tau \in \{0, 1\}$ for $L_P / M_n - 2^{-d}$, $U_P / M_n - 2^{-d}$, and
   $n(U_P - L_P) / M_n - 2^{1 - d}(\tau - d - 1 + 2|P|)$.

## Main declarations

- `Papers.arxiv_2609_30336.traceLowerCount`,
  `Papers.arxiv_2609_30336.traceUpperCount`,
  `Papers.arxiv_2609_30336.card_filter_powersetCard_inter_eq_traceLowerCount`,
  `Papers.arxiv_2609_30336.card_filter_powersetCard_inter_eq_traceUpperCount`:
  trace fiber binomial counts $L_P$ and $U_P$ and their exact combinatorial interpretations.
- `Papers.arxiv_2609_30336.abs_traceLowerCount_div_choose_sub_le`,
  `Papers.arxiv_2609_30336.mul_traceUpper_sub_traceLower_eq`,
  `Papers.arxiv_2609_30336.abs_traceUpperCount_div_choose_sub_le`,
  `Papers.arxiv_2609_30336.abs_mul_traceUpper_sub_traceLower_div_choose_le`,
  `Papers.arxiv_2609_30336.uniform_trace_estimates`:
  Lemma 3.2 with explicit uniform $O_d(n^{-1})$ constants.

## Source correspondence

From `main.tex` (`arXiv:2609.30336v1`):

- Lines 297–308: `Papers.arxiv_2609_30336.traceLowerCount`,
  `Papers.arxiv_2609_30336.traceUpperCount`,
  `Papers.arxiv_2609_30336.card_filter_powersetCard_inter_eq_traceLowerCount`,
  `Papers.arxiv_2609_30336.card_filter_powersetCard_inter_eq_traceUpperCount`.
- `\label{lem:traces}`, `\label{eq:trace-estimates}` (lines 347–389):
  `Papers.arxiv_2609_30336.abs_traceLowerCount_div_choose_sub_le`,
  `Papers.arxiv_2609_30336.abs_traceUpperCount_div_choose_sub_le`,
  `Papers.arxiv_2609_30336.abs_mul_traceUpper_sub_traceLower_div_choose_le`,
  `Papers.arxiv_2609_30336.uniform_trace_estimates`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30336

open Finset

/-! ### Trace fiber binomial counts $L_P$ and $U_P$ -/

section TraceFiberCounts

/-- Number $L_P = \binom{n - d}{h - 1 - |P|}$ of $(h - 1)$-subsets of $[n]$ with trace $P$ on a
$d$-element set $X$, taking the value $0$ when $h - 1 < |P|$. -/
def traceLowerCount {α : Type*} (n d : ℕ) (P : Finset α) : ℕ :=
  if #P ≤ middleHeight n - 1 then (n - d).choose (middleHeight n - 1 - #P) else 0

/-- Definitional unfolding of `traceLowerCount`. -/
theorem traceLowerCount_def {α : Type*} (n d : ℕ) (P : Finset α) :
    traceLowerCount n d P =
      if #P ≤ middleHeight n - 1 then (n - d).choose (middleHeight n - 1 - #P) else 0 := by
  rw [traceLowerCount]

/-- Number $U_P = \binom{n - d}{h - |P|}$ of $h$-subsets of $[n]$ with trace $P$ on a $d$-element
set $X$, taking the value $0$ when $h < |P|$. -/
def traceUpperCount {α : Type*} (n d : ℕ) (P : Finset α) : ℕ :=
  if #P ≤ middleHeight n then (n - d).choose (middleHeight n - #P) else 0

/-- Definitional unfolding of `traceUpperCount`. -/
theorem traceUpperCount_def {α : Type*} (n d : ℕ) (P : Finset α) :
    traceUpperCount n d P =
      if #P ≤ middleHeight n then (n - d).choose (middleHeight n - #P) else 0 := by
  rw [traceUpperCount]

/-- Explicit binomial formula for `traceLowerCount` when $|P| \le h - 1$. -/
theorem traceLowerCount_eq_choose {α : Type*} {n d : ℕ} {P : Finset α}
    (hP : #P ≤ middleHeight n - 1) :
    traceLowerCount n d P = (n - d).choose (middleHeight n - 1 - #P) := by
  rw [traceLowerCount_def, ite_eq_left hP]

/-- Explicit binomial formula for `traceUpperCount` when $|P| \le h$. -/
theorem traceUpperCount_eq_choose {α : Type*} {n d : ℕ} {P : Finset α}
    (hP : #P ≤ middleHeight n) :
    traceUpperCount n d P = (n - d).choose (middleHeight n - #P) := by
  rw [traceUpperCount_def, ite_eq_left hP]

private lemma card_filter_powersetCard_inter_eq {α : Type*} [Fintype α] [DecidableEq α]
    {X₀ P : Finset α} (hPX : P ⊆ X₀) (k : ℕ) :
    #(((univ : Finset α).powersetCard k).filter fun A ↦ A ∩ X₀ = P) =
      if #P ≤ k then (Fintype.card α - #X₀).choose (k - #P) else 0 := by
  by_cases hPk : #P ≤ k
  · rw [ite_eq_left hPk]
    have hcompl_card : #(univ \ X₀) = Fintype.card α - #X₀ := by
      rw [card_sdiff_of_subset (subset_univ X₀), card_univ]
    rw [← hcompl_card, ← card_powersetCard (k - #P) (univ \ X₀)]
    refine card_nbij' (fun A ↦ A \ X₀) (fun B ↦ P ∪ B) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAk, hAX⟩ := mem_filter.mp hA
      have hcA : #A = k := mem_powersetCard_univ.mp hAk
      have hdisj : Disjoint (A \ X₀) (A ∩ X₀) := disjoint_sdiff_inter A X₀
      have hunion : A \ X₀ ∪ A ∩ X₀ = A := sdiff_union_inter A X₀
      have hc_add : #(A \ X₀) + #(A ∩ X₀) = #A := by
        rw [← card_union_of_disjoint hdisj, hunion]
      rw [hAX, hcA] at hc_add
      have hc_sdiff : #(A \ X₀) = k - #P := by omega
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (subset_univ A) Subset.rfl, hc_sdiff⟩
    · intro B hB
      obtain ⟨hBsub, hcB⟩ := mem_powersetCard.mp hB
      have hdisj_BX : Disjoint B X₀ :=
        disjoint_of_subset_left hBsub disjoint_sdiff_self_left
      have hdisj_PB : Disjoint P B := (hdisj_BX.mono_right hPX).symm
      refine mem_filter.mpr ⟨mem_powersetCard_univ.mpr ?_, ?_⟩
      · rw [card_union_of_disjoint hdisj_PB, hcB]
        omega
      · rw [union_inter_distrib_right, inter_eq_left.mpr hPX,
          Finset.disjoint_iff_inter_eq_empty.mp hdisj_BX, union_empty]
    · intro A hA
      obtain ⟨_, hAX⟩ := mem_filter.mp hA
      dsimp only
      rw [← hAX, union_comm, sdiff_union_inter]
    · intro B hB
      have hBsub := (mem_powersetCard.mp hB).1
      have hdisj_BX : Disjoint B X₀ :=
        disjoint_of_subset_left hBsub disjoint_sdiff_self_left
      ext x
      simp only [mem_sdiff, mem_union]
      refine ⟨fun ⟨hxPB, hxnotX⟩ ↦ hxPB.resolve_left fun hxP ↦ hxnotX (hPX hxP),
        fun hxB ↦ ⟨Or.inr hxB, Finset.disjoint_left.mp hdisj_BX hxB⟩⟩
  · rw [ite_eq_right hPk]
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun A hAk hAX ↦ ?_)
    have hcA : #A = k := mem_powersetCard_univ.mp hAk
    have hle : #P ≤ #A := hAX ▸ card_le_card inter_subset_left
    omega

/-- Combinatorial interpretation of $L_P$: for $X_0 \subseteq \mathrm{Fin}\,n$ with $|X_0| = d$ and
$P \subseteq X_0$, `traceLowerCount n d P` counts the $(h - 1)$-subsets
$A \subseteq \mathrm{Fin}\,n$ satisfying $A \cap X_0 = P$. -/
theorem card_filter_powersetCard_inter_eq_traceLowerCount {n d : ℕ} {X₀ P : Finset (Fin n)}
    (hd : #X₀ = d) (hPX : P ⊆ X₀) :
    #(((univ : Finset (Fin n)).powersetCard (middleHeight n - 1)).filter fun A ↦ A ∩ X₀ = P) =
      traceLowerCount n d P := by
  rw [card_filter_powersetCard_inter_eq hPX (middleHeight n - 1), Fintype.card_fin, hd,
    traceLowerCount_def]

/-- Combinatorial interpretation of $U_P$: for $X_0 \subseteq \mathrm{Fin}\,n$ with $|X_0| = d$ and
$P \subseteq X_0$, `traceUpperCount n d P` counts the $h$-subsets $A \subseteq \mathrm{Fin}\,n$
satisfying $A \cap X_0 = P$. -/
theorem card_filter_powersetCard_inter_eq_traceUpperCount {n d : ℕ} {X₀ P : Finset (Fin n)}
    (hd : #X₀ = d) (hPX : P ⊆ X₀) :
    #(((univ : Finset (Fin n)).powersetCard (middleHeight n)).filter fun A ↦ A ∩ X₀ = P) =
      traceUpperCount n d P := by
  rw [card_filter_powersetCard_inter_eq hPX (middleHeight n), Fintype.card_fin, hd,
    traceUpperCount_def]

end TraceFiberCounts

/-! ### Uniform asymptotic trace estimates -/

section TraceEstimates

private lemma mul_choose_sub_eq_descFactorial {n d k w : ℕ} (hdn : d ≤ n) (hw : w ≤ d)
    (hkw : w ≤ k) (hd_le : k - w ≤ n - d) :
    (n - d).choose (k - w) * n.descFactorial d =
      n.choose k * (k.descFactorial w * (n - k).descFactorial (d - w)) := by
  have hkn : k ≤ n := by omega
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos (k - w))
    (Nat.factorial_pos (n - d - (k - w))))
  have h1 := Nat.choose_mul_factorial_mul_factorial hd_le
  have h2 := Nat.choose_mul_factorial_mul_factorial hkn
  have hsub_eq : n - d - (k - w) = n - k - (d - w) := by omega
  have hf1 : (k - w).factorial * k.descFactorial w = k.factorial :=
    Nat.factorial_mul_descFactorial hkw
  have hf2 : (n - k - (d - w)).factorial * (n - k).descFactorial (d - w) = (n - k).factorial :=
    Nat.factorial_mul_descFactorial (by omega : d - w ≤ n - k)
  have hf3 : (n - d).factorial * n.descFactorial d = n.factorial :=
    Nat.factorial_mul_descFactorial hdn
  calc (k - w).factorial * (n - d - (k - w)).factorial *
        ((n - d).choose (k - w) * n.descFactorial d)
      = ((n - d).choose (k - w) * (k - w).factorial * (n - d - (k - w)).factorial) *
          n.descFactorial d := by ring
    _ = (n - d).factorial * n.descFactorial d := by rw [h1]
    _ = n.factorial := hf3
    _ = n.choose k * k.factorial * (n - k).factorial := h2.symm
    _ = n.choose k * ((k - w).factorial * k.descFactorial w) *
          ((n - k - (d - w)).factorial * (n - k).descFactorial (d - w)) := by rw [← hf1, ← hf2]
    _ = (k - w).factorial * (n - d - (k - w)).factorial *
          (n.choose k * (k.descFactorial w * (n - k).descFactorial (d - w))) := by
        rw [hsub_eq]
        ring

private lemma choose_sub_le_choose {n d k w : ℕ} (hd : w ≤ d) (hkw : w ≤ k) (hkn : k ≤ n) :
    (n - d).choose (k - w) ≤ n.choose k := by
  have hmono : (n - d).choose (k - w) ≤ (n - w).choose (k - w) :=
    Nat.choose_le_choose (k - w) (by omega)
  have hshift : ∀ t : ℕ, (n - w).choose (k - w) ≤ (n - w + t).choose (k - w + t) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.add_succ, Nat.add_succ, Nat.choose_succ_succ]
      exact ih.trans (Nat.le_add_right _ _)
  have h := hshift w
  rw [Nat.sub_add_cancel (hkw.trans hkn), Nat.sub_add_cancel hkw] at h
  exact hmono.trans h

private lemma descFactorial_real_lower {m s : ℕ} (hs : s ≤ m) :
    ((m : ℝ) - (s : ℝ)) ^ s ≤ (m.descFactorial s : ℝ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hs' : s ≤ m := by omega
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hs']
    have hnonneg : 0 ≤ (m : ℝ) - ((s + 1 : ℕ) : ℝ) := by
      have : ((s + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hs
      linarith
    have hbase : (m : ℝ) - ((s + 1 : ℕ) : ℝ) ≤ (m : ℝ) - (s : ℝ) := by
      push_cast
      linarith
    have hpow : ((m : ℝ) - ((s + 1 : ℕ) : ℝ)) ^ s ≤ ((m : ℝ) - (s : ℝ)) ^ s :=
      pow_le_pow_left₀ hnonneg hbase s
    calc ((m : ℝ) - ((s + 1 : ℕ) : ℝ)) ^ (s + 1)
        = ((m : ℝ) - ((s + 1 : ℕ) : ℝ)) * ((m : ℝ) - ((s + 1 : ℕ) : ℝ)) ^ s := pow_succ' _ s
      _ ≤ ((m : ℝ) - (s : ℝ)) * (m.descFactorial s : ℝ) :=
          mul_le_mul hbase (hpow.trans (ih hs')) (pow_nonneg hnonneg s) (by linarith)

private lemma descFactorial_real_upper (m s : ℕ) :
    (m.descFactorial s : ℝ) ≤ (m : ℝ) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
    have hle : ((m - s : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m s)
    exact mul_le_mul hle ih (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma one_sub_pow_ge (s : ℕ) {x : ℝ} (hx1 : x ≤ 1) :
    1 - (s : ℝ) * x ≤ (1 - x) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - x)
    have hsq : 0 ≤ (s : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma one_add_pow_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) (hmx : (m : ℝ) * x ≤ 1 / 2) :
    (1 + x) ^ m ≤ 1 + 2 * (m : ℝ) * x := by
  induction m with
  | zero => simp
  | succ m ihm =>
    rw [Nat.cast_add, Nat.cast_one] at hmx ⊢
    have hm_le : (m : ℝ) * x ≤ 1 / 2 := by nlinarith
    have hih := ihm hm_le
    rw [pow_succ]
    have hprod : (1 + x) ^ m * (1 + x) ≤ (1 + 2 * (m : ℝ) * x) * (1 + x) :=
      mul_le_mul_of_nonneg_right hih (by linarith)
    have hexp_alg : (1 + 2 * (m : ℝ) * x) * (1 + x) =
        1 + (2 * (m : ℝ) + 1) * x + 2 * ((m : ℝ) * x) * x := by ring
    have h2mx : 2 * ((m : ℝ) * x) * x ≤ x := by nlinarith
    linarith

private lemma descFactorial_product_bounds {n d w : ℕ} (hn : 2 * d + 2 ≤ n) (hw : w ≤ d) :
    ((n : ℝ) / 2) ^ d * (1 - (2 * (d : ℝ) + 1) / (n : ℝ)) ^ d ≤
        (((n / 2).descFactorial w : ℝ) * ((n - n / 2).descFactorial (d - w) : ℝ)) ∧
      (((n / 2).descFactorial w : ℝ) * ((n - n / 2).descFactorial (d - w) : ℝ)) ≤
        ((n : ℝ) / 2) ^ d * (1 + 1 / (n : ℝ)) ^ d := by
  set k := n / 2
  have hwk : w ≤ k := by omega
  have hd_nk : d - w ≤ n - k := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_le_half : (k : ℝ) ≤ (n : ℝ) / 2 := by
    have h2k : 2 * k ≤ n := Nat.mul_div_le n 2
    have hcast : ((2 * k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr h2k
    push_cast at hcast
    linarith
  have hnk_le_half : ((n - k : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
    have h2nk : 2 * (n - k) ≤ n + 1 := by omega
    have hcast : ((2 * (n - k) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h2nk
    push_cast at hcast
    linarith
  have hk_sub_ge : (n : ℝ) / 2 - ((d : ℝ) + 1 / 2) ≤ (k : ℝ) - (w : ℝ) := by
    have h2k : n - 1 ≤ 2 * k := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := Nat.cast_le.mpr h2k
    rw [Nat.cast_sub (by omega)] at hcast
    push_cast at hcast
    have hwd : (w : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hw
    linarith
  have hnk_sub_ge : (n : ℝ) / 2 - ((d : ℝ) + 1 / 2) ≤ ((n - k : ℕ) : ℝ) - ((d - w : ℕ) : ℝ) := by
    have h2nk : n ≤ 2 * (n - k) := by omega
    have hcast : (n : ℝ) ≤ ((2 * (n - k) : ℕ) : ℝ) := Nat.cast_le.mpr h2nk
    push_cast at hcast
    have hdw : ((d - w : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.sub_le d w)
    linarith
  have hbase_nonneg : 0 ≤ (n : ℝ) / 2 - ((d : ℝ) + 1 / 2) := by
    have hcast : ((2 * d + 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast at hcast
    linarith
  refine ⟨?_, ?_⟩
  · have hl1 : ((n : ℝ) / 2 - ((d : ℝ) + 1 / 2)) ^ w ≤ (k.descFactorial w : ℝ) :=
      (pow_le_pow_left₀ hbase_nonneg hk_sub_ge w).trans (descFactorial_real_lower hwk)
    have hl2 : ((n : ℝ) / 2 - ((d : ℝ) + 1 / 2)) ^ (d - w) ≤
        ((n - k).descFactorial (d - w) : ℝ) :=
      (pow_le_pow_left₀ hbase_nonneg hnk_sub_ge (d - w)).trans (descFactorial_real_lower hd_nk)
    have hmul := mul_le_mul hl1 hl2 (pow_nonneg hbase_nonneg _) (Nat.cast_nonneg _)
    rw [← pow_add, Nat.add_sub_of_le hw] at hmul
    have hrew : ((n : ℝ) / 2 - ((d : ℝ) + 1 / 2)) ^ d =
        ((n : ℝ) / 2) ^ d * (1 - (2 * (d : ℝ) + 1) / (n : ℝ)) ^ d := by
      rw [← mul_pow]
      congr 1
      field_simp [hn_pos.ne']
    rwa [← hrew]
  · have hu1 : (k.descFactorial w : ℝ) ≤ ((n : ℝ) / 2) ^ w :=
      (descFactorial_real_upper k w).trans (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_half w)
    have hu2 : ((n - k).descFactorial (d - w) : ℝ) ≤ (((n : ℝ) + 1) / 2) ^ (d - w) :=
      (descFactorial_real_upper (n - k) (d - w)).trans
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hnk_le_half (d - w))
    have hprod := mul_le_mul hu1 hu2 (Nat.cast_nonneg _) (by positivity)
    have h1_le : ((n : ℝ) / 2) ≤ ((n : ℝ) + 1) / 2 := by linarith
    have hw_grow : ((n : ℝ) / 2) ^ w ≤ (((n : ℝ) + 1) / 2) ^ w :=
      pow_le_pow_left₀ (by positivity) h1_le w
    have hcomb : ((n : ℝ) / 2) ^ w * (((n : ℝ) + 1) / 2) ^ (d - w) ≤
        (((n : ℝ) + 1) / 2) ^ d := by
      calc ((n : ℝ) / 2) ^ w * (((n : ℝ) + 1) / 2) ^ (d - w)
          ≤ (((n : ℝ) + 1) / 2) ^ w * (((n : ℝ) + 1) / 2) ^ (d - w) :=
            mul_le_mul_of_nonneg_right hw_grow (by positivity)
        _ = (((n : ℝ) + 1) / 2) ^ d := by rw [← pow_add, Nat.add_sub_of_le hw]
    have hrew : (((n : ℝ) + 1) / 2) ^ d = ((n : ℝ) / 2) ^ d * (1 + 1 / (n : ℝ)) ^ d := by
      rw [← mul_pow]
      congr 1
      field_simp [hn_pos.ne']
    exact hprod.trans (hcomb.trans_eq hrew)

private lemma abs_descFactorial_ratio_sub_le_of_large {n d w : ℕ} (hd_pos : 0 < d) (hw : w ≤ d)
    (hn_large : 2 * d * (2 * d + 1) ≤ n) :
    |(((n / 2).descFactorial w : ℝ) * ((n - n / 2).descFactorial (d - w) : ℝ)) /
        (n.descFactorial d : ℝ) - (2 : ℝ)⁻¹ ^ d| ≤
      (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ) := by
  have hd_pos_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  have hn_2d : 2 * d + 2 ≤ n := by nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hndesc_pos : (0 : ℝ) < (n.descFactorial d : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hn_large_real : 2 * (d : ℝ) * (2 * (d : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hn_large
  obtain ⟨hnum_lower, hnum_upper⟩ := descFactorial_product_bounds hn_2d hw
  have hden_lower : (n : ℝ) ^ d * (1 - (d : ℝ) / (n : ℝ)) ^ d ≤ (n.descFactorial d : ℝ) := by
    have hrew : (n : ℝ) ^ d * (1 - (d : ℝ) / (n : ℝ)) ^ d = ((n : ℝ) - (d : ℝ)) ^ d := by
      rw [← mul_pow]
      congr 1
      field_simp [hn_pos.ne']
    rw [hrew]
    exact descFactorial_real_lower (by omega)
  have hden_upper : (n.descFactorial d : ℝ) ≤ (n : ℝ) ^ d := descFactorial_real_upper n d
  have hhalf_cancel : ((n : ℝ) / 2) ^ d / (n : ℝ) ^ d = (2 : ℝ)⁻¹ ^ d := by
    rw [← div_pow, div_div_cancel_left₀ hn_pos.ne']
  have hd_div_le : (d : ℝ) / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]
    nlinarith
  have hdn_half : (d : ℝ) * (1 / (n : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hn_pos]
    nlinarith
  have hup_1 : (1 + 1 / (n : ℝ)) ^ d ≤ 1 + 2 * (d : ℝ) / (n : ℝ) := by
    have h := one_add_pow_le d (by positivity) hdn_half
    linarith [show 2 * (d : ℝ) * (1 / (n : ℝ)) = 2 * (d : ℝ) / (n : ℝ) by ring]
  have hd2_half : (d : ℝ) * ((d : ℝ) / (n : ℝ)) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ hn_pos]
    nlinarith
  have hden_low_1 : 1 - (d : ℝ) ^ 2 / (n : ℝ) ≤ (1 - (d : ℝ) / (n : ℝ)) ^ d := by
    have h := one_sub_pow_ge d (x := (d : ℝ) / (n : ℝ)) (by linarith)
    simpa [sq, mul_div_assoc] using h
  have hden_low_half : (1 : ℝ) / 2 ≤ 1 - (d : ℝ) ^ 2 / (n : ℝ) := by
    have h : (d : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by simpa [sq, mul_div_assoc] using hd2_half
    linarith
  have hden_pos_low : 0 < (n : ℝ) ^ d * (1 - (d : ℝ) ^ 2 / (n : ℝ)) :=
    mul_pos (by positivity) (by linarith)
  have h2pow_le_one : (2 : ℝ)⁻¹ ^ d ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hratio_upper :
      (((n / 2).descFactorial w : ℝ) * ((n - n / 2).descFactorial (d - w) : ℝ)) /
          (n.descFactorial d : ℝ) - (2 : ℝ)⁻¹ ^ d ≤
        (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ) := by
    have h1 : (((n / 2).descFactorial w : ℝ) * ((n - n / 2).descFactorial (d - w) : ℝ)) /
        (n.descFactorial d : ℝ) ≤
        (((n : ℝ) / 2) ^ d * (1 + 2 * (d : ℝ) / (n : ℝ))) /
          ((n : ℝ) ^ d * (1 - (d : ℝ) ^ 2 / (n : ℝ))) := by
      have hnum_u2 := hnum_upper.trans (mul_le_mul_of_nonneg_left hup_1 (by positivity))
      have hden_l2 := (mul_le_mul_of_nonneg_left hden_low_1 (by positivity)).trans hden_lower
      exact div_le_div₀ (by positivity) hnum_u2 hden_pos_low hden_l2
    have h2 : (((n : ℝ) / 2) ^ d * (1 + 2 * (d : ℝ) / (n : ℝ))) /
          ((n : ℝ) ^ d * (1 - (d : ℝ) ^ 2 / (n : ℝ))) =
        (2 : ℝ)⁻¹ ^ d * ((1 + 2 * (d : ℝ) / (n : ℝ)) / (1 - (d : ℝ) ^ 2 / (n : ℝ))) := by
      rw [mul_div_mul_comm, hhalf_cancel]
    have h3 : (1 + 2 * (d : ℝ) / (n : ℝ)) / (1 - (d : ℝ) ^ 2 / (n : ℝ)) - 1 ≤
        (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ) := by
      have hden_s_pos : 0 < 1 - (d : ℝ) ^ 2 / (n : ℝ) := by linarith
      rw [div_sub_one hden_s_pos.ne', div_le_iff₀ hden_s_pos]
      have hrew : 1 + 2 * (d : ℝ) / (n : ℝ) - (1 - (d : ℝ) ^ 2 / (n : ℝ)) =
          (2 * (d : ℝ) + (d : ℝ) ^ 2) / (n : ℝ) := by ring
      rw [hrew]
      calc (2 * (d : ℝ) + (d : ℝ) ^ 2) / (n : ℝ)
          ≤ ((2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ)) * (1 / 2) := by
            rw [div_mul_eq_mul_div, mul_one_div, div_le_div_iff_of_pos_right hn_pos]
            nlinarith
        _ ≤ ((2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ)) * (1 - (d : ℝ) ^ 2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hden_low_half (by positivity)
    have hsub_nonneg : 0 ≤ (1 + 2 * (d : ℝ) / (n : ℝ)) / (1 - (d : ℝ) ^ 2 / (n : ℝ)) - 1 := by
      have hden_s_pos : 0 < 1 - (d : ℝ) ^ 2 / (n : ℝ) := by linarith
      rw [sub_nonneg, le_div_iff₀ hden_s_pos]
      have : 0 ≤ 2 * (d : ℝ) / (n : ℝ) := by positivity
      have : 0 ≤ (d : ℝ) ^ 2 / (n : ℝ) := by positivity
      linarith
    calc (((n / 2).descFactorial w : ℝ) * ((n - n / 2).descFactorial (d - w) : ℝ)) /
          (n.descFactorial d : ℝ) - (2 : ℝ)⁻¹ ^ d
        ≤ (2 : ℝ)⁻¹ ^ d * ((1 + 2 * (d : ℝ) / (n : ℝ)) / (1 - (d : ℝ) ^ 2 / (n : ℝ))) -
            (2 : ℝ)⁻¹ ^ d := by linarith
      _ = (2 : ℝ)⁻¹ ^ d *
            ((1 + 2 * (d : ℝ) / (n : ℝ)) / (1 - (d : ℝ) ^ 2 / (n : ℝ)) - 1) := by ring
      _ ≤ 1 * ((1 + 2 * (d : ℝ) / (n : ℝ)) / (1 - (d : ℝ) ^ 2 / (n : ℝ)) - 1) :=
          mul_le_mul_of_nonneg_right h2pow_le_one hsub_nonneg
      _ ≤ (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ) := by linarith
  have hratio_lower :
      (2 : ℝ)⁻¹ ^ d -
        (((n / 2).descFactorial w : ℝ) * ((n - n / 2).descFactorial (d - w) : ℝ)) /
          (n.descFactorial d : ℝ) ≤
        (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ) := by
    have hx_le_one : (2 * (d : ℝ) + 1) / (n : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hn_pos]
      nlinarith
    have hlow_bern := one_sub_pow_ge d (x := (2 * (d : ℝ) + 1) / (n : ℝ)) hx_le_one
    have h1 : (((n : ℝ) / 2) ^ d * (1 - (d : ℝ) * ((2 * (d : ℝ) + 1) / (n : ℝ)))) /
          (n : ℝ) ^ d ≤
        (((n / 2).descFactorial w : ℝ) * ((n - n / 2).descFactorial (d - w) : ℝ)) /
          (n.descFactorial d : ℝ) := by
      have hnum_l2 := (mul_le_mul_of_nonneg_left hlow_bern (by positivity)).trans hnum_lower
      exact div_le_div₀ (by positivity) hnum_l2 hndesc_pos hden_upper
    have h2 : (((n : ℝ) / 2) ^ d * (1 - (d : ℝ) * ((2 * (d : ℝ) + 1) / (n : ℝ)))) /
        (n : ℝ) ^ d =
        (2 : ℝ)⁻¹ ^ d * (1 - (d : ℝ) * ((2 * (d : ℝ) + 1) / (n : ℝ))) := by
      rw [← div_mul_eq_mul_div, hhalf_cancel]
    calc (2 : ℝ)⁻¹ ^ d -
          (((n / 2).descFactorial w : ℝ) * ((n - n / 2).descFactorial (d - w) : ℝ)) /
            (n.descFactorial d : ℝ)
        ≤ (2 : ℝ)⁻¹ ^ d -
            (2 : ℝ)⁻¹ ^ d * (1 - (d : ℝ) * ((2 * (d : ℝ) + 1) / (n : ℝ))) := by linarith
      _ = (2 : ℝ)⁻¹ ^ d * ((d : ℝ) * (2 * (d : ℝ) + 1) / (n : ℝ)) := by ring
      _ ≤ 1 * ((d : ℝ) * (2 * (d : ℝ) + 1) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h2pow_le_one (by positivity)
      _ ≤ (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ) := by
          rw [one_mul]
          exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  rw [abs_le]
  exact ⟨by linarith, hratio_upper⟩

/-- Explicit uniform estimate for $L_P / M_n$: for every $d \in \mathbb{N}$, $n \ge 2 d + 2$, and
$P$ with $|P| \le d$,
$\left|\frac{L_P}{M_n} - 2^{-d}\right| \le \frac{2 d (2 d + 1)}{n}$. -/
theorem abs_traceLowerCount_div_choose_sub_le {α : Type*} {n d : ℕ} (hn : 2 * d + 2 ≤ n)
    {P : Finset α} (hP : #P ≤ d) :
    |(traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ) - (2 : ℝ)⁻¹ ^ d| ≤
      (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ) := by
  set w := #P
  set k := n / 2
  have hk_eq : middleHeight n - 1 = k := middleHeight_sub_one n
  have hwk : w ≤ k := by omega
  have hkn : k ≤ n := Nat.div_le_self n 2
  have hkw_nd : k - w ≤ n - d := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hndesc_pos : (0 : ℝ) < (n.descFactorial d : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
  have hident_nat := mul_choose_sub_eq_descFactorial (by omega) hP hwk hkw_nd
  have hL_eq : traceLowerCount n d P = (n - d).choose (k - w) := by
    rw [traceLowerCount_eq_choose (by omega), hk_eq]
  have hratio : (traceLowerCount n d P : ℝ) / (n.choose k : ℝ) =
      ((k.descFactorial w : ℝ) * ((n - k).descFactorial (d - w) : ℝ)) /
        (n.descFactorial d : ℝ) := by
    rw [hL_eq, div_eq_div_iff hM_pos.ne' hndesc_pos.ne']
    have hident_real : ((n - d).choose (k - w) : ℝ) * (n.descFactorial d : ℝ) =
        (n.choose k : ℝ) * ((k.descFactorial w : ℝ) * ((n - k).descFactorial (d - w) : ℝ)) := by
      exact_mod_cast hident_nat
    linarith
  rw [hratio]
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have hw0 : w = 0 := by omega
    simp [hw0]
  · by_cases hn_large : 2 * d * (2 * d + 1) ≤ n
    · exact abs_descFactorial_ratio_sub_le_of_large hd_pos hP hn_large
    · have hn_lt_real : (n : ℝ) ≤ 2 * (d : ℝ) * (2 * (d : ℝ) + 1) := by
        have hle : n ≤ 2 * d * (2 * d + 1) := by omega
        exact_mod_cast hle
      have hrhs_ge_one : 1 ≤ (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ) :=
        (one_le_div hn_pos).mpr hn_lt_real
      have hratio_le_one :
          ((k.descFactorial w : ℝ) * ((n - k).descFactorial (d - w) : ℝ)) /
            (n.descFactorial d : ℝ) ≤ 1 := by
        rw [← hratio]
        have hle_nat : traceLowerCount n d P ≤ n.choose k := by
          rw [hL_eq]
          exact choose_sub_le_choose hP hwk hkn
        exact (div_le_one hM_pos).mpr (Nat.cast_le.mpr hle_nat)
      have h2pow_le_one : (2 : ℝ)⁻¹ ^ d ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      have hratio_nonneg :
          0 ≤ ((k.descFactorial w : ℝ) * ((n - k).descFactorial (d - w) : ℝ)) /
            (n.descFactorial d : ℝ) := by positivity
      have h2pow_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ d := by positivity
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩

/-- Exact algebraic relation $(h - |P|)(U_P - L_P) = (\tau - d - 1 + 2|P|) L_P$ for $|P| \le d$
and $n \ge 2 d + 2$. -/
theorem mul_traceUpper_sub_traceLower_eq {α : Type*} {n d : ℕ} (hn : 2 * d + 2 ≤ n)
    {P : Finset α} (hP : #P ≤ d) :
    ((middleHeight n : ℝ) - (#P : ℝ)) *
        ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) =
      ((parityTau n : ℝ) - (d : ℝ) - 1 + 2 * (#P : ℝ)) * (traceLowerCount n d P : ℝ) := by
  set w := #P
  have h1 : w ≤ middleHeight n - 1 := by
    rw [middleHeight_sub_one]
    omega
  have h2 : w ≤ middleHeight n := by
    rw [middleHeight_def]
    omega
  rw [traceLowerCount_eq_choose h1, traceUpperCount_eq_choose h2]
  have hsucc : middleHeight n - w = (middleHeight n - 1 - w) + 1 := by
    rw [middleHeight_def]
    omega
  have habs := Nat.choose_succ_right_eq (n - d) (middleHeight n - 1 - w)
  rw [← hsucc] at habs
  have hcast := congrArg (Nat.cast (R := ℝ)) habs
  push_cast at hcast
  have hsub_hw : ((middleHeight n - w : ℕ) : ℝ) = (middleHeight n : ℝ) - (w : ℝ) :=
    Nat.cast_sub h2
  have htau := two_mul_middleHeight_sub_one_add_parityTau n
  have hrhs_nat : ((n - d - (middleHeight n - 1 - w) : ℕ) : ℝ) =
      (middleHeight n : ℝ) + (parityTau n : ℝ) - 1 + (w : ℝ) - (d : ℝ) := by
    have hnat_eq : n - d - (middleHeight n - 1 - w) + d + 1 =
        middleHeight n + parityTau n + w := by
      have hm1 := one_le_middleHeight n
      have hmid := middleHeight_sub_one n
      omega
    have hrc := congrArg (Nat.cast (R := ℝ)) hnat_eq
    push_cast at hrc
    linarith
  rw [hsub_hw, hrhs_nat] at hcast
  linarith

private lemma half_sub_card_ge_div_four_mul {α : Type*} {n d : ℕ} (hn : 2 * d + 2 ≤ n)
    {P : Finset α} (hP : #P ≤ d) :
    (n : ℝ) / (4 * ((d : ℝ) + 1)) ≤ (middleHeight n : ℝ) - (#P : ℝ) := by
  have hw_le_h : #P ≤ middleHeight n := by
    rw [middleHeight_def]
    omega
  have hnat : n ≤ 4 * (d + 1) * (middleHeight n - #P) := by
    rw [middleHeight_def]
    by_cases hsmall : n ≤ 4 * d + 4
    · have hge2 : 2 ≤ n / 2 + 1 - #P := by omega
      have hmul := Nat.mul_le_mul_left (4 * (d + 1)) hge2
      omega
    · have h2k : n ≤ 2 * (n / 2) + 1 := by omega
      have h4 : n ≤ 4 * (n / 2 + 1 - #P) := by omega
      have h1_le : 1 ≤ d + 1 := by omega
      calc n ≤ 4 * 1 * (n / 2 + 1 - #P) := by simpa using h4
        _ ≤ 4 * (d + 1) * (n / 2 + 1 - #P) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 h1_le)
  have hcast : (n : ℝ) ≤ ((4 * (d + 1) * (middleHeight n - #P) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hw_le_h] at hcast
  push_cast at hcast
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Explicit uniform estimate for $n(U_P - L_P) / M_n$: for every $d \in \mathbb{N}$,
$n \ge 2 d + 2$, and $P$ with $|P| \le d$,
$\left|\frac{n(U_P - L_P)}{M_n} - 2^{1 - d}(\tau - d - 1 + 2|P|)\right|
\le \frac{16(d + 2)(d + 1)^3}{n}$. -/
theorem abs_mul_traceUpper_sub_traceLower_div_choose_le {α : Type*} {n d : ℕ}
    (hn : 2 * d + 2 ≤ n) {P : Finset α} (hP : #P ≤ d) :
    |(n : ℝ) * ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) /
        (n.choose (n / 2) : ℝ) -
      2 * (2 : ℝ)⁻¹ ^ d * ((parityTau n : ℝ) - (d : ℝ) - 1 + 2 * (#P : ℝ))| ≤
      (16 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 3) / (n : ℝ) := by
  set w := #P
  set h := middleHeight n
  set τ := parityTau n
  set A := (τ : ℝ) - (d : ℝ) - 1 + 2 * (w : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hhw_ge : (n : ℝ) / (4 * ((d : ℝ) + 1)) ≤ (h : ℝ) - (w : ℝ) :=
    half_sub_card_ge_div_four_mul hn hP
  have hhw_pos : 0 < (h : ℝ) - (w : ℝ) := lt_of_lt_of_le (by positivity) hhw_ge
  have hrel := mul_traceUpper_sub_traceLower_eq hn hP
  have hdiff_eq : (traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ) =
      A / ((h : ℝ) - (w : ℝ)) * (traceLowerCount n d P : ℝ) := by
    rw [div_mul_eq_mul_div, eq_div_iff hhw_pos.ne']
    simpa [A, h, τ, w, mul_comm] using hrel
  have hlhs_rew :
      (n : ℝ) * ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) /
          (n.choose (n / 2) : ℝ) - 2 * (2 : ℝ)⁻¹ ^ d * A =
        A * (((n : ℝ) / ((h : ℝ) - (w : ℝ))) *
          ((traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ) - (2 : ℝ)⁻¹ ^ d) +
          ((n : ℝ) / ((h : ℝ) - (w : ℝ)) - 2) * (2 : ℝ)⁻¹ ^ d) := by
    rw [hdiff_eq]
    ring
  have hA_abs : |A| ≤ (d : ℝ) + 2 := by
    have hτ_le : (τ : ℝ) ≤ 1 := by
      have := parityTau_lt_two n
      have hle : τ ≤ 1 := by omega
      exact_mod_cast hle
    have hτ_nonneg : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ
    have hw_le : (w : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hP
    have hw_nonneg : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    rw [abs_le]
    dsimp [A]
    constructor <;> linarith
  have hnhw_le : (n : ℝ) / ((h : ℝ) - (w : ℝ)) ≤ 4 * ((d : ℝ) + 1) := by
    rw [div_le_iff₀ hhw_pos]
    have hmul := (div_le_iff₀ (show (0 : ℝ) < 4 * ((d : ℝ) + 1) by positivity)).mp hhw_ge
    linarith [show 4 * ((d : ℝ) + 1) * ((h : ℝ) - (w : ℝ)) =
      ((h : ℝ) - (w : ℝ)) * (4 * ((d : ℝ) + 1)) by ring]
  have hnhw_sub_two_abs : |(n : ℝ) / ((h : ℝ) - (w : ℝ)) - 2| ≤
      4 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 2) / (n : ℝ) := by
    have hdecomp : (n : ℝ) - 2 * ((h : ℝ) - (w : ℝ)) = (τ : ℝ) - 2 + 2 * (w : ℝ) := by
      have htau := two_mul_middleHeight_sub_one_add_parityTau n
      have hrc := congrArg (Nat.cast (R := ℝ)) htau
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (one_le_middleHeight n)] at hrc
      push_cast at hrc
      linarith
    have hnum_abs : |(n : ℝ) - 2 * ((h : ℝ) - (w : ℝ))| ≤ 2 * (d : ℝ) + 2 := by
      rw [hdecomp, abs_le]
      have hτ_le : (τ : ℝ) ≤ 1 := by
        have := parityTau_lt_two n
        have hle : τ ≤ 1 := by omega
        exact_mod_cast hle
      have hτ_nonneg : (0 : ℝ) ≤ (τ : ℝ) := Nat.cast_nonneg τ
      have hw_le : (w : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hP
      have hw_nonneg : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      constructor <;> linarith
    have hdiv_eq : (n : ℝ) / ((h : ℝ) - (w : ℝ)) - 2 =
        ((n : ℝ) - 2 * ((h : ℝ) - (w : ℝ))) / ((h : ℝ) - (w : ℝ)) := by
      field_simp [hhw_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hhw_pos]
    calc |(n : ℝ) - 2 * ((h : ℝ) - (w : ℝ))| / ((h : ℝ) - (w : ℝ))
        ≤ (2 * (d : ℝ) + 2) / ((n : ℝ) / (4 * ((d : ℝ) + 1))) :=
          div_le_div₀ (by positivity) hnum_abs (by positivity) hhw_ge
      _ = 4 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 2) / (n : ℝ) := by
          field_simp [hn_pos.ne']
  have hL_est := abs_traceLowerCount_div_choose_sub_le hn hP
  have h2pow_le_one : (2 : ℝ)⁻¹ ^ d ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  rw [hlhs_rew, abs_mul]
  have hinner :
      |((n : ℝ) / ((h : ℝ) - (w : ℝ))) *
          ((traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ) - (2 : ℝ)⁻¹ ^ d) +
          ((n : ℝ) / ((h : ℝ) - (w : ℝ)) - 2) * (2 : ℝ)⁻¹ ^ d| ≤
        (16 * ((d : ℝ) + 1) ^ 3) / (n : ℝ) := by
    have htri := abs_add_le
      (((n : ℝ) / ((h : ℝ) - (w : ℝ))) *
        ((traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ) - (2 : ℝ)⁻¹ ^ d))
      (((n : ℝ) / ((h : ℝ) - (w : ℝ)) - 2) * (2 : ℝ)⁻¹ ^ d)
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hn_pos hhw_pos),
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d)] at htri
    have ht1 : ((n : ℝ) / ((h : ℝ) - (w : ℝ))) *
        |(traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ) - (2 : ℝ)⁻¹ ^ d| ≤
        4 * ((d : ℝ) + 1) * ((2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ)) :=
      mul_le_mul hnhw_le hL_est (abs_nonneg _) (by positivity)
    have ht2 : |(n : ℝ) / ((h : ℝ) - (w : ℝ)) - 2| * (2 : ℝ)⁻¹ ^ d ≤
        4 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 2) / (n : ℝ) :=
      (mul_le_mul_of_nonneg_left h2pow_le_one (abs_nonneg _)).trans
        (by simpa using hnhw_sub_two_abs)
    have hsum_le : 4 * ((d : ℝ) + 1) * ((2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ)) +
        4 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 2) / (n : ℝ) ≤
        (16 * ((d : ℝ) + 1) ^ 3) / (n : ℝ) := by
      have hrew : 4 * ((d : ℝ) + 1) * ((2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ)) +
          4 * ((d : ℝ) + 1) * (2 * (d : ℝ) + 2) / (n : ℝ) =
          (4 * ((d : ℝ) + 1) * (4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) + 2)) / (n : ℝ) := by ring
      rw [hrew]
      refine div_le_div_of_nonneg_right ?_ hn_pos.le
      have : 4 * (d : ℝ) ^ 2 + 4 * (d : ℝ) + 2 ≤ 4 * ((d : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    linarith
  calc |A| * |((n : ℝ) / ((h : ℝ) - (w : ℝ))) *
          ((traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ) - (2 : ℝ)⁻¹ ^ d) +
          ((n : ℝ) / ((h : ℝ) - (w : ℝ)) - 2) * (2 : ℝ)⁻¹ ^ d|
      ≤ ((d : ℝ) + 2) * ((16 * ((d : ℝ) + 1) ^ 3) / (n : ℝ)) :=
        mul_le_mul hA_abs hinner (abs_nonneg _) (by positivity)
    _ = (16 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 3) / (n : ℝ) := by ring

/-- Explicit uniform estimate for $U_P / M_n$: for every $d \in \mathbb{N}$, $n \ge 2 d + 2$, and
$P$ with $|P| \le d$,
$\left|\frac{U_P}{M_n} - 2^{-d}\right| \le
\frac{2 d (2 d + 1) + 4(d + 1)(d + 2)}{n}$. -/
theorem abs_traceUpperCount_div_choose_sub_le {α : Type*} {n d : ℕ} (hn : 2 * d + 2 ≤ n)
    {P : Finset α} (hP : #P ≤ d) :
    |(traceUpperCount n d P : ℝ) / (n.choose (n / 2) : ℝ) - (2 : ℝ)⁻¹ ^ d| ≤
      (2 * (d : ℝ) * (2 * (d : ℝ) + 1) + 4 * ((d : ℝ) + 1) * ((d : ℝ) + 2)) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hhw_ge : (n : ℝ) / (4 * ((d : ℝ) + 1)) ≤ (middleHeight n : ℝ) - (#P : ℝ) :=
    half_sub_card_ge_div_four_mul hn hP
  have hhw_pos : 0 < (middleHeight n : ℝ) - (#P : ℝ) := lt_of_lt_of_le (by positivity) hhw_ge
  have hrel := mul_traceUpper_sub_traceLower_eq hn hP
  have hLM_le_one : (traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ) ≤ 1 := by
    rw [traceLowerCount_eq_choose (by rw [middleHeight_sub_one]; omega), middleHeight_sub_one]
    exact (div_le_one hM_pos).mpr
      (Nat.cast_le.mpr (choose_sub_le_choose hP (by omega) (Nat.div_le_self n 2)))
  have hA_abs : |(parityTau n : ℝ) - (d : ℝ) - 1 + 2 * (#P : ℝ)| ≤ (d : ℝ) + 2 := by
    have hτ_le : (parityTau n : ℝ) ≤ 1 := by
      have := parityTau_lt_two n
      have hle : parityTau n ≤ 1 := by omega
      exact_mod_cast hle
    have hτ_nonneg : (0 : ℝ) ≤ (parityTau n : ℝ) := Nat.cast_nonneg _
    have hw_le : (#P : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hP
    have hw_nonneg : (0 : ℝ) ≤ (#P : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have hdiff_abs :
      |((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) / (n.choose (n / 2) : ℝ)| ≤
        4 * ((d : ℝ) + 1) * ((d : ℝ) + 2) / (n : ℝ) := by
    have hdiff_eq :
        ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) / (n.choose (n / 2) : ℝ) =
          (((parityTau n : ℝ) - (d : ℝ) - 1 + 2 * (#P : ℝ)) /
            ((middleHeight n : ℝ) - (#P : ℝ))) *
          ((traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ)) := by
      have h1 : (traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ) =
          (((parityTau n : ℝ) - (d : ℝ) - 1 + 2 * (#P : ℝ)) /
            ((middleHeight n : ℝ) - (#P : ℝ))) * (traceLowerCount n d P : ℝ) := by
        rw [div_mul_eq_mul_div, eq_div_iff hhw_pos.ne']
        linarith
      rw [h1, mul_div_assoc]
    rw [hdiff_eq, abs_mul, abs_div, abs_of_pos hhw_pos,
      abs_of_nonneg (by positivity : 0 ≤ (traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ))]
    calc (|(parityTau n : ℝ) - (d : ℝ) - 1 + 2 * (#P : ℝ)| / ((middleHeight n : ℝ) - (#P : ℝ))) *
            ((traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ))
        ≤ (|(parityTau n : ℝ) - (d : ℝ) - 1 + 2 * (#P : ℝ)| / ((middleHeight n : ℝ) - (#P : ℝ))) *
            1 :=
          mul_le_mul_of_nonneg_left hLM_le_one (by positivity)
      _ = |(parityTau n : ℝ) - (d : ℝ) - 1 + 2 * (#P : ℝ)| / ((middleHeight n : ℝ) - (#P : ℝ)) :=
          mul_one _
      _ ≤ ((d : ℝ) + 2) / ((n : ℝ) / (4 * ((d : ℝ) + 1))) :=
          div_le_div₀ (by positivity) hA_abs (by positivity) hhw_ge
      _ = 4 * ((d : ℝ) + 1) * ((d : ℝ) + 2) / (n : ℝ) := by
          field_simp [hn_pos.ne']
  have hL_est := abs_traceLowerCount_div_choose_sub_le hn hP
  have htri :
      |(traceUpperCount n d P : ℝ) / (n.choose (n / 2) : ℝ) - (2 : ℝ)⁻¹ ^ d| ≤
        |((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) / (n.choose (n / 2) : ℝ)| +
          |(traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ) - (2 : ℝ)⁻¹ ^ d| := by
    have hsplit : (traceUpperCount n d P : ℝ) / (n.choose (n / 2) : ℝ) - (2 : ℝ)⁻¹ ^ d =
        ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) / (n.choose (n / 2) : ℝ) +
          ((traceLowerCount n d P : ℝ) / (n.choose (n / 2) : ℝ) - (2 : ℝ)⁻¹ ^ d) := by
      ring
    rw [hsplit]
    exact abs_add_le _ _
  have hadd : 4 * ((d : ℝ) + 1) * ((d : ℝ) + 2) / (n : ℝ) +
      (2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / (n : ℝ) =
      (2 * (d : ℝ) * (2 * (d : ℝ) + 1) + 4 * ((d : ℝ) + 1) * ((d : ℝ) + 2)) / (n : ℝ) := by ring
  linarith

/-- Uniform asymptotic trace estimates: for fixed $d \in \mathbb{N}$, there exists an explicit
constant $C_d \ge 0$ depending only on $d$ such that for all $n \ge 2 d + 2$ and all $P$ with
$|P| \le d$ (hence uniformly over $P \subseteq X$ and both parities $\tau \in \{0, 1\}$),
$|L_P - M_n 2^{-d}| \le M_n C_d / n$, $|U_P - M_n 2^{-d}| \le M_n C_d / n$, and
$|n(U_P - L_P) - M_n 2^{1 - d}(\tau - d - 1 + 2|P|)| \le M_n C_d / n$. -/
theorem uniform_trace_estimates (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type*} {n : ℕ}, 2 * d + 2 ≤ n → ∀ {P : Finset α}, #P ≤ d →
      |(traceLowerCount n d P : ℝ) - (n.choose (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ d| ≤
          (n.choose (n / 2) : ℝ) * (C / (n : ℝ)) ∧
        |(traceUpperCount n d P : ℝ) - (n.choose (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ d| ≤
          (n.choose (n / 2) : ℝ) * (C / (n : ℝ)) ∧
        |(n : ℝ) * ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) -
            (n.choose (n / 2) : ℝ) *
              (2 * (2 : ℝ)⁻¹ ^ d * ((parityTau n : ℝ) - (d : ℝ) - 1 + 2 * (#P : ℝ)))| ≤
          (n.choose (n / 2) : ℝ) * (C / (n : ℝ)) := by
  let C : ℝ := 16 * ((d : ℝ) + 2) * ((d : ℝ) + 1) ^ 3
  refine ⟨C, by positivity, fun {α n} hn {P} hP ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  have hsq_ge : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
  have hC1 : 2 * (d : ℝ) * (2 * (d : ℝ) + 1) ≤ C := by
    dsimp [C]
    have hquad : 2 * (d : ℝ) * (2 * (d : ℝ) + 1) ≤ 16 * ((d : ℝ) + 2) * ((d : ℝ) + 1) := by
      nlinarith
    nlinarith
  have hC2 : 2 * (d : ℝ) * (2 * (d : ℝ) + 1) + 4 * ((d : ℝ) + 1) * ((d : ℝ) + 2) ≤ C := by
    dsimp [C]
    have hquad : 2 * (d : ℝ) * (2 * (d : ℝ) + 1) + 4 * ((d : ℝ) + 1) * ((d : ℝ) + 2) ≤
        16 * ((d : ℝ) + 2) * ((d : ℝ) + 1) := by
      nlinarith
    nlinarith
  have hL := (abs_traceLowerCount_div_choose_sub_le hn hP).trans
    (div_le_div_of_nonneg_right hC1 hn_pos.le)
  have hU := (abs_traceUpperCount_div_choose_sub_le hn hP).trans
    (div_le_div_of_nonneg_right hC2 hn_pos.le)
  have hD := abs_mul_traceUpper_sub_traceLower_div_choose_le hn hP
  have hmul_iff : ∀ x y : ℝ,
      |x / (n.choose (n / 2) : ℝ) - y| ≤ C / (n : ℝ) →
        |x - (n.choose (n / 2) : ℝ) * y| ≤ (n.choose (n / 2) : ℝ) * (C / (n : ℝ)) := by
    intro x y hxy
    have hrew : x - (n.choose (n / 2) : ℝ) * y =
        (n.choose (n / 2) : ℝ) * (x / (n.choose (n / 2) : ℝ) - y) := by
      field_simp [hM_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hM_pos]
    exact mul_le_mul_of_nonneg_left hxy hM_pos.le
  exact ⟨hmul_iff _ _ hL, hmul_iff _ _ hU, hmul_iff _ _ hD⟩

end TraceEstimates

end Papers.arxiv_2609_30336
