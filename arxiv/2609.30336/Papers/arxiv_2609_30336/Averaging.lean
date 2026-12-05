module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Zhan, Mei Lu, and Xiamiao Zhao,
   "The second-order term for the largest r-fork-free families", arXiv:2609.30336 (v1),
   https://arxiv.org/abs/2609.30336. Original paper copyright (c) 2026 Yiyan Zhan, Mei Lu, and
   Xiamiao Zhao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_30336.Construction
public import Papers.arxiv_2609_30336.TraceEstimates
public import Papers.arxiv_2609_30336.TraceParameters

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer Cardinalities, Averaging, and Fixed-Tuple Second-Order Lower Bound

This module formalizes the exact component cardinalities of $\mathcal{F}_a(\boldsymbol{m}, X)$,
Lemma 3.1, and Proposition 3.3 from Section 3 of Yiyan Zhan, Mei Lu, and Xiamiao Zhao, *The
second-order term for the
largest $r$-fork-free families* (`arXiv:2609.30336v1`):

1. **Exact layer cardinalities**: `card_forkPartA_eq` ($|\mathcal{A}| = \binom{n}{\lfloor n / 2
   \rfloor} - \sum_{P \in \mathcal{U}} L_P$), `card_forkPartB_eq` ($|\mathcal{B}| =
   \sum_{P \in \mathcal{U}} U_P$), and `sum_card_forkPartC_eq` ($\sum_{a \in \mathbb{Z}/n\mathbb{Z}}
   |\mathcal{C}_a| = |C| \sum_{P \in \mathcal{V}} U_P$).
2. **Pigeonhole averaging**: `exists_card_forkFamily_ge_average`, finding
   $a \in \mathbb{Z}/n\mathbb{Z}$ with $|\mathcal{F}_a(\boldsymbol{m}, X)| \ge M_n +
   \sum_{P \in \mathcal{U}} (U_P - L_P) + \frac{r - 1}{n}\sum_{P \in \mathcal{V}} U_P$.
3. **Fixed-tuple asymptotic lower bound**:
   `exists_card_forkFamily_ge_coeff`, combining Lemma 3.1, Lemma 3.2, and
   Lemma 3.4 to obtain $K \ge 0$ and $N \ge \max\{2, d, r - 1\}$ such
   that for all $n \ge N$, some $a \in \mathbb{Z}/n\mathbb{Z}$ satisfies
   $|\mathcal{F}_a(\boldsymbol{m}, X)| \ge M_n (1 + (c_{r, \tau}(\boldsymbol{m}) - K / n) / n)$.

## Main declarations

- `Papers.arxiv_2609_30336.card_forkPartA_eq`,
  `Papers.arxiv_2609_30336.sum_traceU_traceLowerCount_le`,
  `Papers.arxiv_2609_30336.card_forkPartB_eq`,
  `Papers.arxiv_2609_30336.sum_card_forkPartC_eq`:
  exact component counts and double-counting identity over $\mathbb{Z}/n\mathbb{Z}$.
- `Papers.arxiv_2609_30336.exists_card_forkFamily_ge_average`:
  Lemma 3.1.
- `Papers.arxiv_2609_30336.exists_card_forkFamily_ge_traceParamCoeff`,
  `Papers.arxiv_2609_30336.exists_card_forkFamily_ge_coeff`:
  Proposition 3.3.

## Source correspondence

From `main.tex` (`arXiv:2609.30336v1`):

- `\label{lem:average}` (lines 309–342):
  `Papers.arxiv_2609_30336.card_forkPartA_eq`,
  `Papers.arxiv_2609_30336.sum_traceU_traceLowerCount_le`,
  `Papers.arxiv_2609_30336.card_forkPartB_eq`,
  `Papers.arxiv_2609_30336.sum_card_forkPartC_eq`,
  `Papers.arxiv_2609_30336.exists_card_forkFamily_ge_average`.
- `\label{prop:coefficient}` (lines 404–434):
  `Papers.arxiv_2609_30336.exists_card_forkFamily_ge_traceParamCoeff`,
  `Papers.arxiv_2609_30336.exists_card_forkFamily_ge_coeff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_30336

open Finset Function

/-! ### Layer cardinalities and Lemma 3.1 -/

section AverageLowerBound

private lemma card_filter_powersetCard_inter_mem {n k : ℕ} (X₀ : Finset (Fin n))
    (𝒯 : Finset (Finset (Fin n))) :
    #(((univ : Finset (Fin n)).powersetCard k).filter fun A ↦ A ∩ X₀ ∈ 𝒯) =
      ∑ P ∈ 𝒯, #(((univ : Finset (Fin n)).powersetCard k).filter fun A ↦ A ∩ X₀ = P) := by
  have hbi : (((univ : Finset (Fin n)).powersetCard k).filter fun A ↦ A ∩ X₀ ∈ 𝒯) =
      𝒯.biUnion fun P ↦ ((univ : Finset (Fin n)).powersetCard k).filter fun A ↦ A ∩ X₀ = P := by
    ext A
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun ⟨hk, hmem⟩ ↦ ⟨A ∩ X₀, hmem, hk, rfl⟩,
      fun ⟨P, hP, hk, heq⟩ ↦ ⟨hk, heq ▸ hP⟩⟩
  rw [hbi, card_biUnion]
  intro P₁ _ P₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro A hA₁ hA₂
  exact hne ((mem_filter.mp hA₁).2.symm.trans (mem_filter.mp hA₂).2)

/-- Exact count $|\mathcal{A}| = \binom{n}{\lfloor n / 2 \rfloor} - \sum_{P \in \mathcal{U}} L_P$
for $|X| = d$. -/
theorem card_forkPartA_eq (r : ℕ) {n ℓ d : ℕ} {X : Fin ℓ → Finset (Fin n)}
    (hd : #(blockUnion X) = d) :
    #(forkPartA r X) =
      n.choose (n / 2) - ∑ P ∈ traceU r X, traceLowerCount n d P := by
  let S := (univ : Finset (Fin n)).powersetCard (middleHeight n - 1)
  have hS : #S = n.choose (n / 2) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin, middleHeight_sub_one]
  have hpart := card_filter_add_card_filter_not (s := S) (fun A ↦ A ∩ blockUnion X ∈ traceU r X)
  have hU := card_filter_powersetCard_inter_mem (k := middleHeight n - 1) (blockUnion X)
    (traceU r X)
  have hsum : ∑ P ∈ traceU r X,
      #(S.filter fun A ↦ A ∩ blockUnion X = P) =
      ∑ P ∈ traceU r X, traceLowerCount n d P :=
    sum_congr rfl fun P hP ↦
      card_filter_powersetCard_inter_eq_traceLowerCount hd (subset_blockUnion_of_mem_traceU hP)
  have hA_eq : forkPartA r X = S.filter (fun A ↦ ¬ A ∩ blockUnion X ∈ traceU r X) :=
    forkPartA_def r X
  rw [hU, hsum, ← hA_eq, hS] at hpart
  omega

/-- Subset bound $\sum_{P \in \mathcal{U}} L_P \le \binom{n}{\lfloor n / 2 \rfloor}$. -/
theorem sum_traceU_traceLowerCount_le (r : ℕ) {n ℓ d : ℕ} {X : Fin ℓ → Finset (Fin n)}
    (hd : #(blockUnion X) = d) :
    ∑ P ∈ traceU r X, traceLowerCount n d P ≤ n.choose (n / 2) := by
  let S := (univ : Finset (Fin n)).powersetCard (middleHeight n - 1)
  have hU := card_filter_powersetCard_inter_mem (k := middleHeight n - 1) (blockUnion X)
    (traceU r X)
  have hsum : ∑ P ∈ traceU r X,
      #(S.filter fun A ↦ A ∩ blockUnion X = P) =
      ∑ P ∈ traceU r X, traceLowerCount n d P :=
    sum_congr rfl fun P hP ↦
      card_filter_powersetCard_inter_eq_traceLowerCount hd (subset_blockUnion_of_mem_traceU hP)
  calc ∑ P ∈ traceU r X, traceLowerCount n d P
      = #(S.filter fun A ↦ A ∩ blockUnion X ∈ traceU r X) := (hU.trans hsum).symm
    _ ≤ #S := card_filter_le _ _
    _ = n.choose (n / 2) := by
        rw [card_powersetCard, card_univ, Fintype.card_fin, middleHeight_sub_one]

/-- Exact count $|\mathcal{B}| = \sum_{P \in \mathcal{U}} U_P$ for $|X| = d$. -/
theorem card_forkPartB_eq (r : ℕ) {n ℓ d : ℕ} {X : Fin ℓ → Finset (Fin n)}
    (hd : #(blockUnion X) = d) :
    #(forkPartB r X) = ∑ P ∈ traceU r X, traceUpperCount n d P := by
  rw [forkPartB_def, card_filter_powersetCard_inter_mem (blockUnion X) (traceU r X)]
  exact sum_congr rfl fun P hP ↦
    card_filter_powersetCard_inter_eq_traceUpperCount hd (subset_blockUnion_of_mem_traceU hP)

/-- Exact double-counting identity $\sum_{a \in \mathbb{Z}/n\mathbb{Z}} |\mathcal{C}_a|
= |C| \sum_{P \in \mathcal{V}} U_P$ for $n \ge 1$ and $|X| = d$. -/
theorem sum_card_forkPartC_eq (r : ℕ) {n ℓ d : ℕ} [NeZero n] {X : Fin ℓ → Finset (Fin n)}
    (hd : #(blockUnion X) = d) (ι : Fin n ≃ ZMod n) (C : Finset (ZMod n)) :
    ∑ a : ZMod n, #(forkPartC r X ι C a) =
      #C * ∑ P ∈ traceV r X, traceUpperCount n d P := by
  let SV := ((univ : Finset (Fin n)).powersetCard (middleHeight n)).filter fun A ↦
    A ∩ blockUnion X ∈ traceV r X
  have hSV : #SV = ∑ P ∈ traceV r X, traceUpperCount n d P := by
    rw [card_filter_powersetCard_inter_mem (blockUnion X) (traceV r X)]
    exact sum_congr rfl fun P hP ↦
      card_filter_powersetCard_inter_eq_traceUpperCount hd (subset_blockUnion_of_mem_traceV hP)
  have hC_eq : ∀ a : ZMod n, forkPartC r X ι C a = SV.filter (fun A ↦ sigmaMap ι A - a ∈ C) := by
    intro a
    ext A
    simp only [SV, mem_filter, mem_powersetCard_univ, mem_forkPartC_iff_sub_mem, and_assoc]
  have hfiber : ∀ A ∈ SV,
      #((univ : Finset (ZMod n)).filter fun a ↦ sigmaMap ι A - a ∈ C) = #C := by
    intro A _
    have himg : ((univ : Finset (ZMod n)).filter fun a ↦ sigmaMap ι A - a ∈ C) =
        C.image (fun c ↦ sigmaMap ι A - c) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h ↦ ⟨sigmaMap ι A - a, h, sub_sub_self _ _⟩,
        fun ⟨c, hc, ha⟩ ↦ ha ▸ (sub_sub_self (sigmaMap ι A) c).symm ▸ hc⟩
    rw [himg, card_image_of_injective]
    intro c₁ c₂ h
    have h' : -(c₁ : ZMod n) = -c₂ := add_left_cancel (a := sigmaMap ι A)
      (by simpa [sub_eq_add_neg] using h)
    exact neg_inj.mp h'
  calc ∑ a : ZMod n, #(forkPartC r X ι C a)
      = ∑ a : ZMod n, ∑ A ∈ SV, if sigmaMap ι A - a ∈ C then (1 : ℕ) else 0 :=
        sum_congr rfl fun a _ ↦ by rw [hC_eq a, card_filter]
    _ = ∑ A ∈ SV, ∑ a : ZMod n, if sigmaMap ι A - a ∈ C then (1 : ℕ) else 0 := sum_comm
    _ = ∑ A ∈ SV, #((univ : Finset (ZMod n)).filter fun a ↦ sigmaMap ι A - a ∈ C) :=
        sum_congr rfl fun A _ ↦ (card_filter _ _).symm
    _ = ∑ _A ∈ SV, #C := sum_congr rfl hfiber
    _ = #SV * #C := by rw [sum_const, smul_eq_mul]
    _ = #C * ∑ P ∈ traceV r X, traceUpperCount n d P := by rw [mul_comm, hSV]

/-- Pigeonhole averaging lower bound: for $r \ge 1$, $n \ge 1$, $|X| = d$, a bijection
$\iota : \mathrm{Fin}\,n \simeq \mathbb{Z}/n\mathbb{Z}$, and $C \subseteq \mathbb{Z}/n\mathbb{Z}$
with $|C| = r - 1$, there exists $a \in \mathbb{Z}/n\mathbb{Z}$ such that
$|\mathcal{F}_a(\boldsymbol{m}, X)| \ge M_n + \sum_{P \in \mathcal{U}} (U_P - L_P)
+ \frac{r - 1}{n}\sum_{P \in \mathcal{V}} U_P$. -/
theorem exists_card_forkFamily_ge_average {r n ℓ d : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n)
    {X : Fin ℓ → Finset (Fin n)} (hd : #(blockUnion X) = d) (ι : Fin n ≃ ZMod n)
    {C : Finset (ZMod n)} (hC : #C = r - 1) :
    ∃ a : ZMod n,
      (n.choose (n / 2) : ℝ) +
          ∑ P ∈ traceU r X, ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) +
          ((r : ℝ) - 1) / (n : ℝ) * ∑ P ∈ traceV r X, (traceUpperCount n d P : ℝ) ≤
        (#(forkFamily r X ι C a) : ℝ) := by
  let instNe : NeZero n := ⟨by omega⟩
  obtain ⟨a₀, _, ha₀⟩ := exists_max_image (univ : Finset (ZMod n))
    (fun a ↦ #(forkPartC r X ι C a)) ⟨0, mem_univ 0⟩
  have hsumC := sum_card_forkPartC_eq r hd ι C
  rw [hC] at hsumC
  have hmul : (r - 1) * ∑ P ∈ traceV r X, traceUpperCount n d P ≤
      n * #(forkPartC r X ι C a₀) := by
    calc (r - 1) * ∑ P ∈ traceV r X, traceUpperCount n d P
        = ∑ a : ZMod n, #(forkPartC r X ι C a) := hsumC.symm
      _ ≤ ∑ _a : ZMod n, #(forkPartC r X ι C a₀) := sum_le_sum fun a _ ↦ ha₀ a (mem_univ a)
      _ = n * #(forkPartC r X ι C a₀) := by rw [sum_const, card_univ, ZMod.card, smul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hr, Nat.cast_one]
  have hCa₀ : ((r : ℝ) - 1) / (n : ℝ) * ∑ P ∈ traceV r X, (traceUpperCount n d P : ℝ) ≤
      (#(forkPartC r X ι C a₀) : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn_pos, mul_comm (#(forkPartC r X ι C a₀) : ℝ)]
    have hcast : (((r - 1) * ∑ P ∈ traceV r X, traceUpperCount n d P : ℕ) : ℝ) ≤
        ((n * #(forkPartC r X ι C a₀) : ℕ) : ℝ) := Nat.cast_le.mpr hmul
    simpa [Nat.cast_mul, Nat.cast_sum, hr1] using hcast
  have hA_le := sum_traceU_traceLowerCount_le r hd
  have hA_real : (#(forkPartA r X) : ℝ) =
      (n.choose (n / 2) : ℝ) - ∑ P ∈ traceU r X, (traceLowerCount n d P : ℝ) := by
    rw [card_forkPartA_eq r hd, Nat.cast_sub hA_le, Nat.cast_sum]
  have hB_real : (#(forkPartB r X) : ℝ) = ∑ P ∈ traceU r X, (traceUpperCount n d P : ℝ) := by
    rw [card_forkPartB_eq r hd, Nat.cast_sum]
  have hdiff_sum : ∑ P ∈ traceU r X,
        ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) =
      (∑ P ∈ traceU r X, (traceUpperCount n d P : ℝ)) -
        ∑ P ∈ traceU r X, (traceLowerCount n d P : ℝ) :=
    sum_sub_distrib _ _
  refine ⟨a₀, ?_⟩
  rw [card_forkFamily, Nat.cast_add, Nat.cast_add, hA_real, hB_real, hdiff_sum]
  linarith

end AverageLowerBound

/-! ### Fixed-tuple second-order lower bound -/

section CoefficientProposition

private lemma sum_traceU_main_term {α : Type*} [DecidableEq α] {ℓ : ℕ} (r τ : ℕ)
    (X : Fin ℓ → Finset α) :
    ∑ P ∈ traceU r X,
        (2 * (2 : ℝ)⁻¹ ^ #(blockUnion X) *
          ((τ : ℝ) - (#(blockUnion X) : ℝ) - 1 + 2 * (#P : ℝ))) =
      2 * traceParamAlpha r X + 2 * ((τ : ℝ) - 1) * traceParamU r X := by
  set d := #(blockUnion X)
  have hrew : ∀ P ∈ traceU r X,
      2 * (2 : ℝ)⁻¹ ^ d * ((τ : ℝ) - (d : ℝ) - 1 + 2 * (#P : ℝ)) =
        2 * (2 : ℝ)⁻¹ ^ d * (2 * (#P : ℝ) - (d : ℝ)) +
          2 * ((τ : ℝ) - 1) * (2 : ℝ)⁻¹ ^ d := fun _ _ ↦ by ring
  rw [sum_congr rfl hrew, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    traceParamAlpha_def, traceParamU_def]
  change 2 * (2 : ℝ)⁻¹ ^ d * ∑ P ∈ traceU r X, (2 * (#P : ℝ) - (d : ℝ)) +
        (#(traceU r X) : ℝ) * (2 * ((τ : ℝ) - 1) * (2 : ℝ)⁻¹ ^ d) =
      2 * ((2 : ℝ)⁻¹ ^ d * ∑ P ∈ traceU r X, (2 * (#P : ℝ) - (d : ℝ))) +
        2 * ((τ : ℝ) - 1) * ((2 : ℝ)⁻¹ ^ d * (#(traceU r X) : ℝ))
  ring

/-- Direct trace-parameter second-order lower bound: for fixed $r \ge 2$ and block union size $d$,
there exist $K \ge 0$ and $N \ge \max\{2, d, r - 1\}$ depending only on $r$ and $d$ such that for
every $n \ge N$, every block family $X$ in $\mathrm{Fin}\,n$ with $|X| = d$, every bijection
$\iota : \mathrm{Fin}\,n \simeq \mathbb{Z}/n\mathbb{Z}$, and every $C \subseteq
\mathbb{Z}/n\mathbb{Z}$ with $|C| = r - 1$, there exists $a \in \mathbb{Z}/n\mathbb{Z}$ satisfying
$|\mathcal{F}_a(\boldsymbol{m}, X)| \ge
M_n (1 + (\mathrm{traceParamCoeff}\,r\,\tau\,X - K / n) / n)$. -/
theorem exists_card_forkFamily_ge_traceParamCoeff {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, max 2 (max d (r - 1)) ≤ N ∧
      ∀ {n ℓ : ℕ}, N ≤ n →
        ∀ (X : Fin ℓ → Finset (Fin n)), #(blockUnion X) = d →
          ∀ (ι : Fin n ≃ ZMod n) {C : Finset (ZMod n)}, #C = r - 1 →
            ∃ a : ZMod n,
              (n.choose (n / 2) : ℝ) *
                  (1 + (traceParamCoeff r (parityTau n) X - K / (n : ℝ)) / (n : ℝ)) ≤
                (#(forkFamily r X ι C a) : ℝ) := by
  obtain ⟨Cd, hCd_nonneg, hCd⟩ := uniform_trace_estimates d
  let K : ℝ := (2 : ℝ) ^ d * Cd + ((r : ℝ) - 1) * (2 : ℝ) ^ d * Cd
  have hr1_nonneg : 0 ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    linarith
  have hK_nonneg : 0 ≤ K := by positivity
  let N : ℕ := max (2 * d + 2) (max 2 (max d (r - 1)))
  refine ⟨K, hK_nonneg, N, le_max_right _ _, fun {n ℓ} hn X hd_X ι {C} hC ↦ ?_⟩
  have hn_2d : 2 * d + 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos_nat : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  obtain ⟨a, ha⟩ := exists_card_forkFamily_ge_average (by omega) hn_pos_nat hd_X ι hC
  refine ⟨a, ?_⟩
  have hU_term : ∀ P ∈ traceU r X,
      (n.choose (n / 2) : ℝ) *
          (2 * (2 : ℝ)⁻¹ ^ d * ((parityTau n : ℝ) - (d : ℝ) - 1 + 2 * (#P : ℝ))) -
        (n.choose (n / 2) : ℝ) * (Cd / (n : ℝ)) ≤
      (n : ℝ) * ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) := by
    intro P hPU
    have hP_le : #P ≤ d := hd_X ▸ card_le_card (subset_blockUnion_of_mem_traceU hPU)
    have h3 := (hCd hn_2d hP_le).2.2
    linarith [(abs_le.mp h3).1]
  have hU_sum_mul := sum_le_sum hU_term
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul] at hU_sum_mul
  have hcard_U_le : (#(traceU r X) : ℝ) ≤ (2 : ℝ) ^ d := by
    have hsub : traceU r X ⊆ (blockUnion X).powerset :=
      fun P hP ↦ mem_powerset.mpr (subset_blockUnion_of_mem_traceU hP)
    have hc : #(traceU r X) ≤ 2 ^ d :=
      (card_le_card hsub).trans_eq (by rw [card_powerset, hd_X])
    exact_mod_cast hc
  have hU_err_le :
      (#(traceU r X) : ℝ) * ((n.choose (n / 2) : ℝ) * (Cd / (n : ℝ))) ≤
        (2 : ℝ) ^ d * ((n.choose (n / 2) : ℝ) * (Cd / (n : ℝ))) :=
    mul_le_mul_of_nonneg_right hcard_U_le (by positivity)
  have hmain_U := sum_traceU_main_term r (parityTau n) X
  rw [hd_X] at hmain_U
  have hU_sum :
      ((n.choose (n / 2) : ℝ) *
          (2 * traceParamAlpha r X + 2 * ((parityTau n : ℝ) - 1) * traceParamU r X) -
        (2 : ℝ) ^ d * ((n.choose (n / 2) : ℝ) * (Cd / (n : ℝ)))) / (n : ℝ) ≤
      ∑ P ∈ traceU r X, ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) := by
    rw [div_le_iff₀ hn_pos, sum_mul]
    have hcomm : (∑ P ∈ traceU r X,
        ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) * (n : ℝ)) =
        (n : ℝ) * ∑ P ∈ traceU r X,
          ((traceUpperCount n d P : ℝ) - (traceLowerCount n d P : ℝ)) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [← mul_sum] at hU_sum_mul
    rw [← mul_sum] at hmain_U
    rw [hcomm, ← hmain_U]
    linarith
  have hV_term : ∀ P ∈ traceV r X,
      (n.choose (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ d - (n.choose (n / 2) : ℝ) * (Cd / (n : ℝ)) ≤
        (traceUpperCount n d P : ℝ) := by
    intro P hPV
    have hP_le : #P ≤ d := hd_X ▸ card_le_card (subset_blockUnion_of_mem_traceV hPV)
    have h2 := (hCd hn_2d hP_le).2.1
    linarith [(abs_le.mp h2).1]
  have hV_sum_raw := sum_le_sum hV_term
  rw [sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hV_sum_raw
  have hcard_V_le : (#(traceV r X) : ℝ) ≤ (2 : ℝ) ^ d := by
    have hsub : traceV r X ⊆ (blockUnion X).powerset :=
      fun P hP ↦ mem_powerset.mpr (subset_blockUnion_of_mem_traceV hP)
    have hc : #(traceV r X) ≤ 2 ^ d :=
      (card_le_card hsub).trans_eq (by rw [card_powerset, hd_X])
    exact_mod_cast hc
  have hV_err_le :
      (#(traceV r X) : ℝ) * ((n.choose (n / 2) : ℝ) * (Cd / (n : ℝ))) ≤
        (2 : ℝ) ^ d * ((n.choose (n / 2) : ℝ) * (Cd / (n : ℝ))) :=
    mul_le_mul_of_nonneg_right hcard_V_le (by positivity)
  have hV_main : (#(traceV r X) : ℝ) * ((n.choose (n / 2) : ℝ) * (2 : ℝ)⁻¹ ^ d) =
      (n.choose (n / 2) : ℝ) * traceParamV r X := by
    rw [traceParamV_def, hd_X]
    ring
  have hV_scaled :
      ((r : ℝ) - 1) / (n : ℝ) *
        ((n.choose (n / 2) : ℝ) * traceParamV r X -
          (2 : ℝ) ^ d * ((n.choose (n / 2) : ℝ) * (Cd / (n : ℝ)))) ≤
      ((r : ℝ) - 1) / (n : ℝ) * ∑ P ∈ traceV r X, (traceUpperCount n d P : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hr1_nonneg hn_pos.le)
  have halg :
      (n.choose (n / 2) : ℝ) *
          (1 + (traceParamCoeff r (parityTau n) X - K / (n : ℝ)) / (n : ℝ)) =
        (n.choose (n / 2) : ℝ) +
          ((n.choose (n / 2) : ℝ) *
              (2 * traceParamAlpha r X + 2 * ((parityTau n : ℝ) - 1) * traceParamU r X) -
            (2 : ℝ) ^ d * ((n.choose (n / 2) : ℝ) * (Cd / (n : ℝ)))) / (n : ℝ) +
          ((r : ℝ) - 1) / (n : ℝ) *
            ((n.choose (n / 2) : ℝ) * traceParamV r X -
              (2 : ℝ) ^ d * ((n.choose (n / 2) : ℝ) * (Cd / (n : ℝ)))) := by
    rw [traceParamCoeff_def]
    dsimp [K]
    field_simp [hn_pos.ne']
    ring
  linarith

/-- Fixed-tuple second-order lower bound: for every fixed $r \ge 2$ and finite tuple
$\boldsymbol{m}$ with $m_i \ge r$ (and $d = \sum_i m_i$), there exist $K \ge 0$ and
$N \ge \max\{2, d, r - 1\}$ depending only on $r$ and $\boldsymbol{m}$ such that for every
$n \ge N$, every pairwise disjoint block realization $X$ of $\boldsymbol{m}$ in $\mathrm{Fin}\,n$,
every bijection $\iota : \mathrm{Fin}\,n \simeq \mathbb{Z}/n\mathbb{Z}$, and every residue set
$C \subseteq \mathbb{Z}/n\mathbb{Z}$ with $|C| = r - 1$, there exists $a \in \mathbb{Z}/n\mathbb{Z}$
satisfying
$|\mathcal{F}_a(\boldsymbol{m}, X)| \ge
M_n (1 + (c_{r, \tau}(\boldsymbol{m}) - K / n) / n)$. -/
theorem exists_card_forkFamily_ge_coeff {r : ℕ} (hr : 2 ≤ r) {m : List ℕ}
    (hm : ∀ k ∈ m, r ≤ k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N : ℕ, max 2 (max m.sum (r - 1)) ≤ N ∧
      ∀ {n : ℕ}, N ≤ n →
        ∀ (X : Fin m.length → Finset (Fin n)),
          Pairwise (Disjoint on X) →
          (∀ i : Fin m.length, #(X i) = m[i]) →
          ∀ (ι : Fin n ≃ ZMod n) {C : Finset (ZMod n)}, #C = r - 1 →
            ∃ a : ZMod n,
              (n.choose (n / 2) : ℝ) *
                  (1 + (forkTupleCoeff r (parityTau n) m - K / (n : ℝ)) / (n : ℝ)) ≤
                (#(forkFamily r X ι C a) : ℝ) := by
  obtain ⟨K, hK, N, hN, hprop⟩ := exists_card_forkFamily_ge_traceParamCoeff hr m.sum
  refine ⟨K, hK, N, hN, fun {n} hn X hdisj hcard ι {C} hC ↦ ?_⟩
  have hd_X : #(blockUnion X) = m.sum := card_blockUnion_eq_sum hdisj hcard
  obtain ⟨a, ha⟩ := hprop hn X hd_X ι hC
  rw [traceParamCoeff_eq_forkTupleCoeff (by omega) (parityTau n) hm hdisj hcard] at ha
  exact ⟨a, ha⟩

end CoefficientProposition

end Papers.arxiv_2609_30336
