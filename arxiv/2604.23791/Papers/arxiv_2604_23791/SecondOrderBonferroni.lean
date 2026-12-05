module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chatchawan Panraksa, "Finite-sample
   Borel--Cantelli inequalities under mixing conditions", arXiv:2604.23791,
   https://arxiv.org/abs/2604.23791, DOI: https://doi.org/10.1016/j.spl.2026.110902. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23791.ElementaryInequalities
public import Papers.arxiv_2604_23791.MDependence

/-!
# Second-Order Bonferroni Mixing Inequalities and Local-Overlap Criterion

This module formalizes Section 3.3 (and the $m$-dependent recovery in Section 4) of Chatchawan
Panraksa, *Finite-sample Borel--Cantelli inequalities under mixing conditions*
(`arXiv:2604.23791v3`, `manuscript.tex`), proved under standard Lean axioms, together with
supplemental weighted-overlap and uniform-overlap extensions:

- Local pairwise overlap sums $T_{L-1}$ (`localOverlapSum`), supplemental weighted local pairwise
  overlap sums $T_{L-1}^{\mathrm{w}}$ (`weightedLocalOverlapSum`), and the block-count cap
  $\kappa_{N,L} = \lceil N / L \rceil + 1$ (`secondOrderBlockCap`).
- Shifted length-$L$ block decompositions $I_j^{(r)}$ (`shiftedBlock`), same-parity separation by
  at least $L + 1$, block-count bounds, and exact pair-counting identity recovering
  $T_{L-1}^{\mathrm{w}}$.
- The finite second-order Bonferroni inequality (`measureReal_biUnion_ge_sum_sub_pairs`).
- Theorem 3.4 (`thm:second`, eq. `eq:second`: `finPhiMixing_secondOrder_union_ge`,
  `seqPhiMixing_secondOrder_union_ge`), $m$-dependent specialization for $m \ge 2$
  (`mDependent_secondOrder_union_ge`), and supplemental weighted-overlap and local-overlap
  improvement criteria.

## Main declarations

- `Papers.«arxiv-2604.23791».localOverlapSum`,
  `Papers.«arxiv-2604.23791».weightedLocalOverlapSum`,
  `Papers.«arxiv-2604.23791».weightedLocalOverlapSum_le_localOverlapSum`,
  `Papers.«arxiv-2604.23791».secondOrderBlockCap`.
- `Papers.«arxiv-2604.23791».shiftedBlock`,
  `Papers.«arxiv-2604.23791».shiftedBlock_gap`,
  `Papers.«arxiv-2604.23791».card_nonempty_shiftedBlock_le_secondOrderBlockCap`,
  `Papers.«arxiv-2604.23791».sum_shiftedBlock_eq_sum_Icc`,
  `Papers.«arxiv-2604.23791».sum_shiftedBlock_pairs_eq_weightedLocalOverlapSum`.
- `Papers.«arxiv-2604.23791».measureReal_biUnion_ge_sum_sub_pairs`.
- `Papers.«arxiv-2604.23791».finPhiMixing_secondOrder_weighted_union_ge`,
  `Papers.«arxiv-2604.23791».seqPhiMixing_secondOrder_weighted_union_ge`,
  `Papers.«arxiv-2604.23791».finPhiMixing_secondOrder_union_ge`,
  `Papers.«arxiv-2604.23791».seqPhiMixing_secondOrder_union_ge`.
- `Papers.«arxiv-2604.23791».mDependent_secondOrder_union_ge`,
  `Papers.«arxiv-2604.23791».secondOrder_exponent_gt_firstOrder_of_residualFree`,
  `Papers.«arxiv-2604.23791».localOverlapSum_le_of_uniform_overlap`,
  `Papers.«arxiv-2604.23791».secondOrder_exponent_gt_firstOrder_of_uniform_overlap`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2604.23791v3`, Section 3.3 and Section 4):

- Section 3.3, Theorem 3.4 (`thm:second`, eq. `eq:second`): `localOverlapSum`,
  `secondOrderBlockCap`, `shiftedBlock`, `measureReal_biUnion_ge_sum_sub_pairs`,
  `finPhiMixing_secondOrder_union_ge`, `seqPhiMixing_secondOrder_union_ge`.
- Section 3.3 and Section 4 (`sec:ex`, $m$-dependent specialization for $m \ge 2$):
  `mDependent_secondOrder_union_ge`.
- Supplemental weighted-overlap and local-overlap extensions:
  `weightedLocalOverlapSum`, `weightedLocalOverlapSum_le_localOverlapSum`,
  `finPhiMixing_secondOrder_weighted_union_ge`, `seqPhiMixing_secondOrder_weighted_union_ge`,
  `secondOrder_exponent_gt_firstOrder_of_residualFree`, `localOverlapSum_le_of_uniform_overlap`,
  `secondOrder_exponent_gt_firstOrder_of_uniform_overlap`.
-/

public section

namespace Papers.arxiv_2604_23791

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Local overlap quantities and block-count cap -/

section LocalOverlaps

variable {Ω : Type*}

/-- Local pairwise overlap sum
$T_{L-1} := \sum_{1 \le i < j \le N,\, |i - j| \le L - 1} \mathbb{P}(A_i \cap A_j)$. -/
noncomputable def localOverlapSum [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω)
    (N L : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ (Finset.Icc 1 N).filter (fun j ↦ i < j ∧ j - i ≤ L - 1),
    P.real (A i ∩ A j)

/-- Nonnegativity of `localOverlapSum`. -/
theorem localOverlapSum_nonneg [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω) (N L : ℕ) :
    0 ≤ localOverlapSum P A N L :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- Weighted local pairwise overlap sum
$T_{L-1}^{\mathrm{w}} := \sum_{1 \le i < j \le N,\, |i - j| \le L - 1}
\frac{L - (j - i)}{L} \mathbb{P}(A_i \cap A_j)$ from Remark 3.11. -/
noncomputable def weightedLocalOverlapSum [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω)
    (N L : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ (Finset.Icc 1 N).filter (fun j ↦ i < j ∧ j - i ≤ L - 1),
    (((L : ℝ) - ((j : ℝ) - (i : ℝ))) / (L : ℝ)) * P.real (A i ∩ A j)

/-- For $L \ge 1$, the weighted local overlap sum is bounded above by the unweighted local overlap
sum: $T_{L-1}^{\mathrm{w}} \le T_{L-1}$ (`\label{rem:weighted-second-order}`). -/
theorem weightedLocalOverlapSum_le_localOverlapSum [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Set Ω) {N L : ℕ} (hL : 1 ≤ L) :
    weightedLocalOverlapSum P A N L ≤ localOverlapSum P A N L := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2.1
  have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hw_le : ((L : ℝ) - ((j : ℝ) - (i : ℝ))) / (L : ℝ) ≤ 1 := by
    rw [div_le_one hLpos]
    linarith
  calc
    (((L : ℝ) - ((j : ℝ) - (i : ℝ))) / (L : ℝ)) * P.real (A i ∩ A j)
        ≤ 1 * P.real (A i ∩ A j) :=
          mul_le_mul_of_nonneg_right hw_le measureReal_nonneg
    _ = P.real (A i ∩ A j) := one_mul _

/-- Block-count cap $\kappa_{N,L} := \lceil N / L \rceil + 1$ from Theorem 3.4 (`thm:second`). -/
noncomputable def secondOrderBlockCap (N L : ℕ) : ℝ :=
  (⌈(N : ℝ) / (L : ℝ)⌉ : ℝ) + 1

/-- `secondOrderBlockCap N L` is always at least `1` and hence nonnegative. -/
theorem one_le_secondOrderBlockCap (N L : ℕ) : 1 ≤ secondOrderBlockCap N L := by
  have hnonneg : (0 : ℝ) ≤ (N : ℝ) / (L : ℝ) := by positivity
  have hceil : (0 : ℝ) ≤ (⌈(N : ℝ) / (L : ℝ)⌉ : ℝ) := by
    exact_mod_cast Int.ceil_nonneg hnonneg
  dsimp only [secondOrderBlockCap]
  linarith

end LocalOverlaps

/-! ### 2. Shifted length-$L$ blocks, parity separation, and pair counting -/

section ShiftedBlocks

variable {Ω : Type*}

/-- Shifted length-$L$ block
$I_j^{(r)} := \{r + (j - 1)L + 1, \dots, r + jL\} \cap \{1, \dots, N\}$,
encoded uniformly for $j \ge 0$ by $r + jL < k + L$ and $k \le r + jL$. -/
def shiftedBlock (N L r j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun k ↦ r + j * L < k + L ∧ k ≤ r + j * L)

/-- Membership characterization for `shiftedBlock`. -/
@[simp, grind =]
theorem mem_shiftedBlock {N L r j k : ℕ} :
    k ∈ shiftedBlock N L r j ↔ 1 ≤ k ∧ k ≤ N ∧ r + j * L < k + L ∧ k ≤ r + j * L := by
  simp [shiftedBlock, and_assoc]

/-- Every shifted block is a subset of `Finset.Icc 1 N`. -/
theorem shiftedBlock_subset_Icc (N L r j : ℕ) :
    shiftedBlock N L r j ⊆ Finset.Icc 1 N :=
  Finset.filter_subset _ _

/-- Elements in blocks whose indices differ by at least `2` are separated by at least $L + 1$. -/
theorem shiftedBlock_gap {N L r j₁ j₂ k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ shiftedBlock N L r j₁) (hk₂ : k₂ ∈ shiftedBlock N L r j₂) (hj : j₁ + 2 ≤ j₂) :
    k₁ + (L + 1) ≤ k₂ := by
  have h1 : k₁ ≤ r + j₁ * L := (mem_shiftedBlock.mp hk₁).2.2.2
  have h2 : r + j₂ * L < k₂ + L := (mem_shiftedBlock.mp hk₂).2.2.1
  have hmul : j₁ * L + 2 * L ≤ j₂ * L := by
    have hmul' : (j₁ + 2) * L ≤ j₂ * L := Nat.mul_le_mul_right L hj
    rwa [Nat.add_mul] at hmul'
  omega

/-- Once $N + L \le r + j L$, the shifted block $I_j^{(r)}$ is empty. -/
theorem shiftedBlock_eq_empty_of_add_le {N L r j : ℕ} (h : N + L ≤ r + j * L) :
    shiftedBlock N L r j = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro k hk
  obtain ⟨_, hkN, hlt, _⟩ := mem_shiftedBlock.mp hk
  omega

/-- For $L \ge 1$, the number of nonempty blocks $I_j^{(r)}$ with
$j \in \{0, \dots, N + 1\}$ is at most $\kappa_{N,L} = \lceil N / L \rceil + 1$. -/
theorem card_nonempty_shiftedBlock_le_secondOrderBlockCap {N L : ℕ} (r : ℕ) (hL : 1 ≤ L) :
    (((Finset.range (N + 2)).filter (fun j ↦ (shiftedBlock N L r j).Nonempty)).card : ℝ) ≤
      secondOrderBlockCap N L := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hdiv_nonneg : (0 : ℝ) ≤ (N : ℝ) / (L : ℝ) := by positivity
  set M : ℕ := Int.toNat ⌈(N : ℝ) / (L : ℝ)⌉
  have hM_int : (M : ℤ) = ⌈(N : ℝ) / (L : ℝ)⌉ :=
    Int.toNat_of_nonneg (Int.ceil_nonneg hdiv_nonneg)
  have hsub :
      (Finset.range (N + 2)).filter (fun j ↦ (shiftedBlock N L r j).Nonempty) ⊆
        Finset.range (M + 1) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · omega
    · obtain ⟨k, hk⟩ := hj.2
      obtain ⟨_, hkN, hlt, _⟩ := mem_shiftedBlock.mp hk
      have hmul_nat : (j - 1) * L < N := by
        have hsub_mul : (j - 1) * L + L = j * L := by
          cases j with
          | zero => omega
          | succ m => simp [Nat.succ_mul]
        omega
      have hmul_real : (((j : ℝ) - 1) * (L : ℝ)) < (N : ℝ) := by
        have hcast : (((j - 1) * L : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hmul_nat
        rwa [Nat.cast_mul, Nat.cast_sub hjpos, Nat.cast_one] at hcast
      have hdiv_gt : (j : ℝ) - 1 < (N : ℝ) / (L : ℝ) := by
        rw [lt_div_iff₀ hLpos]
        exact hmul_real
      have hlt_ceil : (j : ℝ) - 1 < (⌈(N : ℝ) / (L : ℝ)⌉ : ℝ) :=
        hdiv_gt.trans_le (Int.le_ceil _)
      have hlt_int : (j : ℤ) - 1 < ⌈(N : ℝ) / (L : ℝ)⌉ := by exact_mod_cast hlt_ceil
      omega
  have hcard :
      ((Finset.range (N + 2)).filter (fun j ↦ (shiftedBlock N L r j).Nonempty)).card ≤ M + 1 := by
    simpa using Finset.card_le_card hsub
  have hcard_real :
      (((Finset.range (N + 2)).filter (fun j ↦ (shiftedBlock N L r j).Nonempty)).card : ℝ) ≤
        (M : ℝ) + 1 := by
    exact_mod_cast hcard
  have hM_real : (M : ℝ) = (⌈(N : ℝ) / (L : ℝ)⌉ : ℝ) := by exact_mod_cast hM_int
  dsimp only [secondOrderBlockCap]
  rw [← hM_real]
  exact hcard_real

/-- The shifted blocks `shiftedBlock N L r j` for $j \in \{0, \dots, N + 1\}$ are pairwise
disjoint. -/
theorem pairwiseDisjoint_shiftedBlock (N L r : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range (N + 2))) (shiftedBlock N L r) := by
  intro j₁ _ j₂ _ hne
  change Disjoint (shiftedBlock N L r j₁) (shiftedBlock N L r j₂)
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  obtain ⟨_, _, hlt₁, hle₁⟩ := mem_shiftedBlock.mp hk₁
  obtain ⟨_, _, hlt₂, hle₂⟩ := mem_shiftedBlock.mp hk₂
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hmul : j₁ * L + L ≤ j₂ * L := by
      have hmul' : (j₁ + 1) * L ≤ j₂ * L := Nat.mul_le_mul_right L hlt
      rwa [Nat.add_mul, one_mul] at hmul'
    omega
  · exact hne rfl
  · have hmul : j₂ * L + L ≤ j₁ * L := by
      have hmul' : (j₂ + 1) * L ≤ j₁ * L := Nat.mul_le_mul_right L hgt
      rwa [Nat.add_mul, one_mul] at hmul'
    omega

/-- For $L \ge 1$ and $0 \le r < L$, the disjoint union of `shiftedBlock N L r j` over
$j \in \{0, \dots, N + 1\}$ equals `Finset.Icc 1 N`. -/
theorem biUnion_shiftedBlock_eq_Icc {N L r : ℕ} (hL : 1 ≤ L) (hr : r < L) :
    (Finset.range (N + 2)).biUnion (shiftedBlock N L r) = Finset.Icc 1 N := by
  refine Finset.Subset.antisymm
    (Finset.biUnion_subset.mpr fun j _ ↦ shiftedBlock_subset_Icc N L r j) fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  rw [Finset.mem_biUnion]
  let m : ℕ := k + L - 1 - r
  refine ⟨m / L, Finset.mem_range.mpr ?_, mem_shiftedBlock.mpr ⟨hk.1, hk.2, ?_, ?_⟩⟩
  · have hdiv_le : m / L ≤ N := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have hNL : N ≤ L * N := Nat.le_mul_of_pos_left N (by omega)
      dsimp only [m]
      omega
    omega
  · have hmod := Nat.div_add_mod' m L
    have hlt := Nat.mod_lt m (by omega : 0 < L)
    dsimp only [m] at hmod hlt ⊢
    omega
  · have hmod := Nat.div_add_mod' m L
    have hlt := Nat.mod_lt m (by omega : 0 < L)
    dsimp only [m] at hmod hlt ⊢
    omega

/-- Summing any function across `shiftedBlock N L r j` ($j \in \{0, \dots, N + 1\}$) recovers its
sum over `Finset.Icc 1 N`. -/
theorem sum_shiftedBlock_eq_sum_Icc {M : Type*} [AddCommMonoid M] {N L r : ℕ} (hL : 1 ≤ L)
    (hr : r < L) (f : ℕ → M) :
    ∑ j ∈ Finset.range (N + 2), ∑ k ∈ shiftedBlock N L r j, f k = ∑ k ∈ Finset.Icc 1 N, f k := by
  rw [← Finset.sum_biUnion (pairwiseDisjoint_shiftedBlock N L r), biUnion_shiftedBlock_eq_Icc hL hr]

private lemma card_pair_shiftedBlock_eq {N L i k : ℕ} (hL : 1 ≤ L) (hi : 1 ≤ i) (hkN : k ≤ N)
    (hik : i < k) :
    (((Finset.range L ×ˢ Finset.range (N + 2)).filter
      (fun p : ℕ × ℕ ↦ i ∈ shiftedBlock N L p.1 p.2 ∧ k ∈ shiftedBlock N L p.1 p.2)).card : ℝ) =
      if k - i ≤ L - 1 then (L : ℝ) - ((k : ℝ) - (i : ℝ)) else 0 := by
  set Pset := (Finset.range L ×ˢ Finset.range (N + 2)).filter
    (fun p : ℕ × ℕ ↦ i ∈ shiftedBlock N L p.1 p.2 ∧ k ∈ shiftedBlock N L p.1 p.2)
  have hmem_iff : ∀ p : ℕ × ℕ,
      p ∈ Pset ↔ p.1 < L ∧ p.2 < N + 2 ∧ p.1 + p.2 * L ∈ Finset.Ico k (i + L) := by
    intro p
    simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_shiftedBlock,
      Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hp1, hp2⟩, ⟨_, _, hlti, _⟩, ⟨_, _, _, hlek⟩⟩
      exact ⟨hp1, hp2, hlek, hlti⟩
    · rintro ⟨hp1, hp2, hlek, hlti⟩
      exact ⟨⟨hp1, hp2⟩, ⟨hi, by omega, hlti, by omega⟩, ⟨by omega, hkN, by omega, hlek⟩⟩
  by_cases hclose : k - i ≤ L - 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hclose h]
    have hcard_bij : Pset.card = (Finset.Ico k (i + L)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1 + p.2 * L) ?_ ?_ ?_
      · intro p hp
        exact (hmem_iff p).mp hp |>.2.2
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 < L := (hmem_iff p₁).mp hp₁ |>.1
        have h2 : p₂.1 < L := (hmem_iff p₂).mp hp₂ |>.1
        have hm₁ : (p₁.1 + p₁.2 * L) % L = p₁.1 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
        have hm₂ : (p₂.1 + p₂.2 * L) % L = p₂.1 := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
        have hd₁ : (p₁.1 + p₁.2 * L) / L = p₁.2 := by
          rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]
        have hd₂ : (p₂.1 + p₂.2 * L) / L = p₂.2 := by
          rw [Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h2, zero_add]
        ext
        · rw [← hm₁, heq, hm₂]
        · rw [← hd₁, heq, hd₂]
      · intro m hm
        rw [Finset.mem_Ico] at hm
        refine ⟨(m % L, m / L),
          (hmem_iff (m % L, m / L)).mpr ⟨Nat.mod_lt m (by omega), ?_, ?_⟩, Nat.mod_add_div' m L⟩
        · have hdiv_le : m / L ≤ N := by
            rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
            have hNL : N ≤ L * N := Nat.le_mul_of_pos_left N (by omega)
            omega
          omega
        · rw [Finset.mem_Ico, Nat.mod_add_div']
          exact hm
    rw [hcard_bij, Nat.card_Ico]
    have hsub_eq : i + L - k = L - (k - i) := by omega
    rw [hsub_eq, Nat.cast_sub (by omega), Nat.cast_sub hik.le]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hclose]
    have hemp : Pset = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hm := (hmem_iff p).mp hp |>.2.2
      rw [Finset.mem_Ico] at hm
      omega
    simp [hemp]

/-- Exact pair-counting identity (`\label{rem:weighted-second-order}`, lines 1043--1061 and
1099--1106): for $L \ge 2$, averaging the within-block pairwise intersection sums over all shifts
$r \in \{0, \dots, L - 1\}$ yields the weighted local overlap sum $T_{L-1}^{\mathrm{w}}$. -/
theorem sum_shiftedBlock_pairs_eq_weightedLocalOverlapSum [MeasurableSpace Ω] (P : Measure Ω)
    (A : ℕ → Set Ω) {N L : ℕ} (hL : 2 ≤ L) :
    ((1 : ℝ) / (L : ℝ)) *
      ∑ r ∈ Finset.range L, ∑ j ∈ Finset.range (N + 2),
        ∑ i ∈ shiftedBlock N L r j,
          ∑ k ∈ (shiftedBlock N L r j).filter (fun k ↦ i < k), P.real (A i ∩ A k) =
      weightedLocalOverlapSum P A N L := by
  have h1L : 1 ≤ L := by omega
  have hinner :
      ∀ r j : ℕ,
        (∑ i ∈ shiftedBlock N L r j,
          ∑ k ∈ (shiftedBlock N L r j).filter (fun k ↦ i < k), P.real (A i ∩ A k)) =
        ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k),
          if i ∈ shiftedBlock N L r j ∧ k ∈ shiftedBlock N L r j then
            P.real (A i ∩ A k) else 0 := by
    intro r j
    have hflt_i :
        (Finset.Icc 1 N).filter (fun i ↦ i ∈ shiftedBlock N L r j) = shiftedBlock N L r j := by
      ext i
      simp only [Finset.mem_filter, mem_shiftedBlock, Finset.mem_Icc]
      tauto
    have hlhs :
        (∑ i ∈ Finset.Icc 1 N,
          if i ∈ shiftedBlock N L r j then
            ∑ k ∈ (shiftedBlock N L r j).filter (fun k ↦ i < k), P.real (A i ∩ A k)
          else 0) =
        ∑ i ∈ shiftedBlock N L r j,
          ∑ k ∈ (shiftedBlock N L r j).filter (fun k ↦ i < k), P.real (A i ∩ A k) := by
      rw [← Finset.sum_filter, hflt_i]
    rw [← hlhs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hiB
    · have hflt_k :
          ((Finset.Icc 1 N).filter (fun k ↦ i < k)).filter
              (fun k ↦ i ∈ shiftedBlock N L r j ∧ k ∈ shiftedBlock N L r j) =
            (shiftedBlock N L r j).filter (fun k ↦ i < k) := by
        ext k
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨_, hik⟩, _, hkB⟩
          exact ⟨hkB, hik⟩
        · rintro ⟨hkB, hik⟩
          exact ⟨⟨shiftedBlock_subset_Icc N L r j hkB, hik⟩, hiB, hkB⟩
      have hk_eq :
          (∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k),
            if i ∈ shiftedBlock N L r j ∧ k ∈ shiftedBlock N L r j then
              P.real (A i ∩ A k) else 0) =
          ∑ k ∈ (shiftedBlock N L r j).filter (fun k ↦ i < k), P.real (A i ∩ A k) := by
        rw [← Finset.sum_filter, hflt_k]
      exact hk_eq.symm
    · symm
      refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hiB
  simp_rw [hinner]
  have hswap1 :
      (∑ r ∈ Finset.range L, ∑ j ∈ Finset.range (N + 2),
        ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k),
          if i ∈ shiftedBlock N L r j ∧ k ∈ shiftedBlock N L r j then P.real (A i ∩ A k) else 0) =
      ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k),
        ∑ p ∈ Finset.range L ×ˢ Finset.range (N + 2),
          if i ∈ shiftedBlock N L p.1 p.2 ∧ k ∈ shiftedBlock N L p.1 p.2 then
            P.real (A i ∩ A k) else 0 := by
    calc
      (∑ r ∈ Finset.range L, ∑ j ∈ Finset.range (N + 2),
          ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k),
            if i ∈ shiftedBlock N L r j ∧ k ∈ shiftedBlock N L r j then
              P.real (A i ∩ A k) else 0)
          = ∑ r ∈ Finset.range L, ∑ i ∈ Finset.Icc 1 N,
              ∑ j ∈ Finset.range (N + 2), ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k),
                if i ∈ shiftedBlock N L r j ∧ k ∈ shiftedBlock N L r j then
                  P.real (A i ∩ A k) else 0 := by
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ i ∈ Finset.Icc 1 N, ∑ r ∈ Finset.range L,
            ∑ j ∈ Finset.range (N + 2), ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k),
              if i ∈ shiftedBlock N L r j ∧ k ∈ shiftedBlock N L r j then
                P.real (A i ∩ A k) else 0 := Finset.sum_comm
      _ = ∑ i ∈ Finset.Icc 1 N, ∑ r ∈ Finset.range L,
            ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k), ∑ j ∈ Finset.range (N + 2),
              if i ∈ shiftedBlock N L r j ∧ k ∈ shiftedBlock N L r j then
                P.real (A i ∩ A k) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
      _ = ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k),
            ∑ r ∈ Finset.range L, ∑ j ∈ Finset.range (N + 2),
              if i ∈ shiftedBlock N L r j ∧ k ∈ shiftedBlock N L r j then
                P.real (A i ∩ A k) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k),
            ∑ p ∈ Finset.range L ×ˢ Finset.range (N + 2),
              if i ∈ shiftedBlock N L p.1 p.2 ∧ k ∈ shiftedBlock N L p.1 p.2 then
                P.real (A i ∩ A k) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_product]
  rw [hswap1, Finset.mul_sum]
  change (∑ i ∈ Finset.Icc 1 N, ((1 : ℝ) / (L : ℝ)) *
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k),
        ∑ p ∈ Finset.range L ×ˢ Finset.range (N + 2),
          if i ∈ shiftedBlock N L p.1 p.2 ∧ k ∈ shiftedBlock N L p.1 p.2 then
            P.real (A i ∩ A k) else 0) =
    ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k ∧ k - i ≤ L - 1),
      (((L : ℝ) - ((k : ℝ) - (i : ℝ))) / (L : ℝ)) * P.real (A i ∩ A k)
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mul_sum]
  have hflt_split :
      (Finset.Icc 1 N).filter (fun k ↦ i < k ∧ k - i ≤ L - 1) =
        ((Finset.Icc 1 N).filter (fun k ↦ i < k)).filter (fun k ↦ k - i ≤ L - 1) := by
    ext k
    simp only [Finset.mem_filter]
    tauto
  have hrhs_k :
      (∑ k ∈ ((Finset.Icc 1 N).filter (fun k ↦ i < k)).filter (fun k ↦ k - i ≤ L - 1),
        (((L : ℝ) - ((k : ℝ) - (i : ℝ))) / (L : ℝ)) * P.real (A i ∩ A k)) =
      ∑ k ∈ (Finset.Icc 1 N).filter (fun k ↦ i < k),
        if k - i ≤ L - 1 then
          (((L : ℝ) - ((k : ℝ) - (i : ℝ))) / (L : ℝ)) * P.real (A i ∩ A k)
        else 0 :=
    Finset.sum_filter _ _
  rw [hflt_split, hrhs_k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  have hp_card :
      (∑ p ∈ Finset.range L ×ˢ Finset.range (N + 2),
        if i ∈ shiftedBlock N L p.1 p.2 ∧ k ∈ shiftedBlock N L p.1 p.2 then
          P.real (A i ∩ A k) else 0) =
      (((Finset.range L ×ˢ Finset.range (N + 2)).filter
        (fun p : ℕ × ℕ ↦ i ∈ shiftedBlock N L p.1 p.2 ∧ k ∈ shiftedBlock N L p.1 p.2)).card : ℝ) *
          P.real (A i ∩ A k) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hp_card, card_pair_shiftedBlock_eq h1L hi.1 hk.1.2 hk.2]
  split_ifs <;> ring

end ShiftedBlocks

/-! ### 3. Finite second-order Bonferroni inequality -/

section SecondOrderBonferroni

variable {Ω : Type*}

/-- Finite second-order Bonferroni inequality: for any finite index set $I$ and measurable events
$(A_k)_{k \in I}$,
$\sum_{k \in I} \mathbb{P}(A_k) - \sum_{i \in I} \sum_{j \in I,\, i < j} \mathbb{P}(A_i \cap A_j)
\le \mathbb{P}(\bigcup_{k \in I} A_k)$. -/
theorem measureReal_biUnion_ge_sum_sub_pairs
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {I : Finset ℕ} {A : ℕ → Set Ω} (hA : ∀ k ∈ I, MeasurableSet (A k)) :
    (∑ k ∈ I, P.real (A k)) -
        ∑ i ∈ I, ∑ j ∈ I.filter (fun j ↦ i < j), P.real (A i ∩ A j) ≤
      P.real (⋃ k ∈ I, A k) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs_meas : ∀ k ∈ s, MeasurableSet (A k) := fun k hk ↦ hA k (Finset.mem_insert_of_mem hk)
    have hU_meas : MeasurableSet (⋃ k ∈ s, A k) := Finset.measurableSet_biUnion s hs_meas
    have hih := ih hs_meas
    have hunion_eq : (⋃ k ∈ insert a s, A k) = A a ∪ ⋃ k ∈ s, A k :=
      Finset.set_biUnion_insert a s A
    have hadd_inter := measureReal_union_add_inter (μ := P) (s := A a) (t := ⋃ k ∈ s, A k)
      hU_meas (measure_ne_top P _) (measure_ne_top P _)
    have hinter_eq : A a ∩ ⋃ k ∈ s, A k = ⋃ k ∈ s, (A a ∩ A k) := by
      ext x
      simp
    have hinter_le : P.real (A a ∩ ⋃ k ∈ s, A k) ≤ ∑ k ∈ s, P.real (A a ∩ A k) := by
      rw [hinter_eq]
      exact measureReal_biUnion_finset_le s (fun k ↦ A a ∩ A k)
    have hsplit_s :
        (∑ k ∈ s, P.real (A a ∩ A k)) =
          (∑ k ∈ s.filter (fun k ↦ k < a), P.real (A k ∩ A a)) +
            ∑ k ∈ s.filter (fun k ↦ a < k), P.real (A a ∩ A k) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not s (fun k ↦ k < a)
        (fun k ↦ P.real (A a ∩ A k))).symm
      have hflt_gt : s.filter (fun k ↦ ¬ k < a) = s.filter (fun k ↦ a < k) := by
        ext k
        simp only [Finset.mem_filter]
        refine ⟨fun ⟨hks, hnot⟩ ↦ ⟨hks, ?_⟩, fun ⟨hks, hgt⟩ ↦ ⟨hks, by omega⟩⟩
        have hne : k ≠ a := fun h ↦ ha (h ▸ hks)
        omega
      rw [hpart, hflt_gt]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Set.inter_comm]
    have hdouble_insert :
        (∑ i ∈ insert a s, ∑ j ∈ (insert a s).filter (fun j ↦ i < j), P.real (A i ∩ A j)) =
          (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), P.real (A i ∩ A j)) +
            (∑ k ∈ s.filter (fun k ↦ k < a), P.real (A k ∩ A a)) +
            ∑ k ∈ s.filter (fun k ↦ a < k), P.real (A a ∩ A k) := by
      rw [Finset.sum_insert ha]
      have ha_flt : (insert a s).filter (fun j ↦ a < j) = s.filter (fun j ↦ a < j) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hjs, hlt⟩
          · omega
          · exact ⟨hjs, hlt⟩
        · rintro ⟨hjs, hlt⟩
          exact ⟨Or.inr hjs, hlt⟩
      rw [ha_flt]
      have hs_inner :
          (∑ i ∈ s, ∑ j ∈ (insert a s).filter (fun j ↦ i < j), P.real (A i ∩ A j)) =
            (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i < j), P.real (A i ∩ A j)) +
              ∑ i ∈ s.filter (fun i ↦ i < a), P.real (A i ∩ A a) := by
        have hterm :
            ∀ i ∈ s,
              (∑ j ∈ (insert a s).filter (fun j ↦ i < j), P.real (A i ∩ A j)) =
                (∑ j ∈ s.filter (fun j ↦ i < j), P.real (A i ∩ A j)) +
                  if i < a then P.real (A i ∩ A a) else 0 := by
          intro i _
          split_ifs with hia
          · have hins :
                (insert a s).filter (fun j ↦ i < j) = insert a (s.filter (fun j ↦ i < j)) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hjs, hlt⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hjs, hlt⟩
              · rintro (rfl | ⟨hjs, hlt⟩)
                · exact ⟨Or.inl rfl, hia⟩
                · exact ⟨Or.inr hjs, hlt⟩
            have ha_not_flt : a ∉ s.filter (fun j ↦ i < j) :=
              fun h ↦ ha (Finset.mem_filter.mp h).1
            rw [hins, Finset.sum_insert ha_not_flt, add_comm]
          · rw [add_zero]
            have hsame : (insert a s).filter (fun j ↦ i < j) = s.filter (fun j ↦ i < j) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hjs, hlt⟩
                · exact absurd hlt hia
                · exact ⟨hjs, hlt⟩
              · rintro ⟨hjs, hlt⟩
                exact ⟨Or.inr hjs, hlt⟩
            rw [hsame]
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter]
      rw [hs_inner]
      ring
    rw [Finset.sum_insert ha, hdouble_insert, hunion_eq]
    linarith

end SecondOrderBonferroni

/-! ### 4. Second-order $\varphi$-mixing inequalities (Theorem 3.10 and Remark 3.11) -/

section SecondOrderMixing

variable {Ω : Type*}

private lemma shiftedBlock_parity_compl_le_exp
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N L r : ℕ} {A : ℕ → Set Ω} (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    {S : Finset ℕ}
    (hS_ne : ∀ j ∈ S, (shiftedBlock N L r j).Nonempty)
    (hS_gap : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ < j₂ → j₁ + 2 ≤ j₂) :
    P.real (⋂ j ∈ S, (⋃ k ∈ shiftedBlock N L r j, A k)ᶜ) ≤
      Real.exp (-∑ j ∈ S,
        max (P.real (⋃ k ∈ shiftedBlock N L r j, A k) - finPhiMixing A P N (L + 1)) 0) := by
  let mB : ℕ → MeasurableSpace Ω := fun j ↦ eventSigma A ↑(shiftedBlock N L r j)
  refine measureReal_biInter_compl_le_exp_of_finset_phiMixing
    (finPhiMixing_nonneg A P N (L + 1))
    (fun j _ ↦ eventSigma_le fun k hk ↦ hA k (shiftedBlock_subset_Icc N L r j hk))
    (fun j _ ↦ @Finset.measurableSet_biUnion _ _ (mB j) _ _ fun k hk ↦
      measurableSet_eventSigma (Finset.mem_coe.mpr hk))
    (fun j hj hflt ↦ ?_)
  obtain ⟨j₀, hj₀⟩ := hflt
  rw [Finset.mem_filter] at hj₀
  have hj_ne : (shiftedBlock N L r j).Nonempty := hS_ne j hj
  have hj₀_ne : (shiftedBlock N L r j₀).Nonempty := hS_ne j₀ hj₀.1
  set k_min := (shiftedBlock N L r j).min' hj_ne
  have hk_min_mem : k_min ∈ shiftedBlock N L r j := Finset.min'_mem _ hj_ne
  have hk_min_Icc : k_min ∈ Finset.Icc 1 N := shiftedBlock_subset_Icc N L r j hk_min_mem
  rw [Finset.mem_Icc] at hk_min_Icc
  obtain ⟨k₀, hk₀⟩ := hj₀_ne
  have hk₀_Icc : k₀ ∈ Finset.Icc 1 N := shiftedBlock_subset_Icc N L r j₀ hk₀
  rw [Finset.mem_Icc] at hk₀_Icc
  have hgap₀ : k₀ + (L + 1) ≤ k_min :=
    shiftedBlock_gap hk₀ hk_min_mem (hS_gap j₀ hj₀.1 j hj hj₀.2)
  set t : ℕ := k_min - (L + 1)
  have ht1 : 1 ≤ t := by omega
  have htN : t + (L + 1) ≤ N := by omega
  have hpast : sSup (mB '' ↑(S.filter (· < j))) ≤ pastEventSigma A 1 t := by
    refine sSup_le fun _ ⟨j', hj', hEq⟩ ↦ ?_
    subst hEq
    rw [Finset.mem_coe, Finset.mem_filter] at hj'
    refine eventSigma_le fun k' hk' ↦ ?_
    rw [Finset.mem_coe] at hk'
    have hk'_Icc : k' ∈ Finset.Icc 1 N := shiftedBlock_subset_Icc N L r j' hk'
    rw [Finset.mem_Icc] at hk'_Icc
    have hgap' : k' + (L + 1) ≤ k_min :=
      shiftedBlock_gap hk' hk_min_mem (hS_gap j' hj'.1 j hj hj'.2)
    exact measurableSet_eventSigma ⟨hk'_Icc.1, by omega⟩
  have hfut : mB j ≤ pastEventSigma A (t + (L + 1)) N := by
    refine eventSigma_le fun k hk ↦ ?_
    rw [Finset.mem_coe] at hk
    have hk_Icc : k ∈ Finset.Icc 1 N := shiftedBlock_subset_Icc N L r j hk
    rw [Finset.mem_Icc] at hk_Icc
    have hk_ge : k_min ≤ k := Finset.min'_le _ k hk
    exact measurableSet_eventSigma ⟨by omega, hk_Icc.2⟩
  exact (phiMixing_mono hpast hfut).trans
    (phiMixing_pastEventSigma_pastEventSigma_le A P ht1 htN)

private lemma shiftedBlock_shift_compl_le_exp
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N L r : ℕ} {A : ℕ → Set Ω} (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hL : 2 ≤ L) (hr : r < L) :
    P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤
      Real.exp (-((1 / 2 : ℝ) * ∑ j ∈ Finset.range (N + 2),
        max (P.real (⋃ k ∈ shiftedBlock N L r j, A k) - finPhiMixing A P N (L + 1)) 0)) := by
  let B : ℕ → Set Ω := fun j ↦ ⋃ k ∈ shiftedBlock N L r j, A k
  let φ : ℝ := finPhiMixing A P N (L + 1)
  have hφ_nonneg : 0 ≤ φ := finPhiMixing_nonneg A P N (L + 1)
  let J_all : Finset ℕ := (Finset.range (N + 2)).filter (fun j ↦ (shiftedBlock N L r j).Nonempty)
  let J_even : Finset ℕ := J_all.filter (fun j ↦ j % 2 = 0)
  let J_odd : Finset ℕ := J_all.filter (fun j ↦ j % 2 = 1)
  have h1L : 1 ≤ L := by omega
  have hinter_all : (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) = ⋂ j ∈ J_all, (B j)ᶜ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_iUnion, not_exists, J_all,
      Finset.mem_filter, B]
    constructor
    · intro hx j ⟨_, _⟩ k hk
      exact hx k (shiftedBlock_subset_Icc N L r j hk)
    · intro hx k hk
      rw [← biUnion_shiftedBlock_eq_Icc h1L hr, Finset.mem_biUnion] at hk
      obtain ⟨j, hj_rng, hk_blk⟩ := hk
      exact hx j ⟨hj_rng, ⟨k, hk_blk⟩⟩ k hk_blk
  have hsub_even : (⋂ j ∈ J_all, (B j)ᶜ) ⊆ ⋂ j ∈ J_even, (B j)ᶜ :=
    Set.biInter_mono (Finset.filter_subset _ _) fun _ _ ↦ Set.Subset.rfl
  have hsub_odd : (⋂ j ∈ J_all, (B j)ᶜ) ⊆ ⋂ j ∈ J_odd, (B j)ᶜ :=
    Set.biInter_mono (Finset.filter_subset _ _) fun _ _ ↦ Set.Subset.rfl
  have heven_bound :
      P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤
        Real.exp (-∑ j ∈ J_even, max (P.real (B j) - φ) 0) := by
    rw [hinter_all]
    refine (measureReal_mono hsub_even).trans ?_
    exact shiftedBlock_parity_compl_le_exp hA
      (fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
      (fun j₁ hj₁ j₂ hj₂ hlt ↦ by
        have hm1 : j₁ % 2 = 0 := (Finset.mem_filter.mp hj₁).2
        have hm2 : j₂ % 2 = 0 := (Finset.mem_filter.mp hj₂).2
        omega)
  have hodd_bound :
      P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤
        Real.exp (-∑ j ∈ J_odd, max (P.real (B j) - φ) 0) := by
    rw [hinter_all]
    refine (measureReal_mono hsub_odd).trans ?_
    exact shiftedBlock_parity_compl_le_exp hA
      (fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
      (fun j₁ hj₁ j₂ hj₂ hlt ↦ by
        have hm1 : j₁ % 2 = 1 := (Finset.mem_filter.mp hj₁).2
        have hm2 : j₂ % 2 = 1 := (Finset.mem_filter.mp hj₂).2
        omega)
  have hsum_parity :
      (∑ j ∈ J_all, max (P.real (B j) - φ) 0) =
        (∑ j ∈ J_even, max (P.real (B j) - φ) 0) +
          ∑ j ∈ J_odd, max (P.real (B j) - φ) 0 := by
    have hpart := (Finset.sum_filter_add_sum_filter_not J_all (fun j ↦ j % 2 = 0)
      (fun j ↦ max (P.real (B j) - φ) 0)).symm
    have hodd_eq : J_all.filter (fun j ↦ ¬ j % 2 = 0) = J_odd := by
      ext j
      simp only [J_odd, Finset.mem_filter]
      exact and_congr_right fun _ ↦ by omega
    rw [hpart, hodd_eq]
  have hsum_range :
      (∑ j ∈ Finset.range (N + 2), max (P.real (B j) - φ) 0) =
        ∑ j ∈ J_all, max (P.real (B j) - φ) 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · dsimp only [B]
      rw [Finset.not_nonempty_iff_eq_empty.mp hj]
      simp [hφ_nonneg]
  have hexp_le :
      min (Real.exp (-∑ j ∈ J_even, max (P.real (B j) - φ) 0))
          (Real.exp (-∑ j ∈ J_odd, max (P.real (B j) - φ) 0)) ≤
        Real.exp (-((1 / 2 : ℝ) * ∑ j ∈ Finset.range (N + 2), max (P.real (B j) - φ) 0)) := by
    rcases le_total (∑ j ∈ J_even, max (P.real (B j) - φ) 0)
        (∑ j ∈ J_odd, max (P.real (B j) - φ) 0) with hle | hge
    · refine (min_le_right _ _).trans ?_
      rw [Real.exp_le_exp, hsum_range, hsum_parity]
      linarith
    · refine (min_le_left _ _).trans ?_
      rw [Real.exp_le_exp, hsum_range, hsum_parity]
      linarith
  exact (le_min heven_bound hodd_bound).trans hexp_le

/-- Remark 3.11 (`\label{rem:weighted-second-order}`, lines 1097--1116), finite restricted form:
for $L \ge 2$,
$\mathbb{P}(\bigcup_{k=1}^N A_k) \ge
1 - \exp(-\frac{1}{2}(S_N - T_{L-1}^{\mathrm{w}} - \kappa_{N,L} \varphi^{(N)}(L + 1))_+)$. -/
theorem finPhiMixing_secondOrder_weighted_union_ge
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N L : ℕ} {A : ℕ → Set Ω} (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hL : 2 ≤ L) :
    1 - Real.exp (-((1 / 2 : ℝ) *
      max (eventMassSum P A N - weightedLocalOverlapSum P A N L -
        secondOrderBlockCap N L * finPhiMixing A P N (L + 1)) 0)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  let B : ℕ → ℕ → Set Ω := fun r j ↦ ⋃ k ∈ shiftedBlock N L r j, A k
  let φ : ℝ := finPhiMixing A P N (L + 1)
  have hφ_nonneg : 0 ≤ φ := finPhiMixing_nonneg A P N (L + 1)
  have h1L : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  let f : ℕ → ℝ := fun r ↦ ∑ j ∈ Finset.range (N + 2), max (P.real (B r j) - φ) 0
  have hshift_lower :
      ∀ r ∈ Finset.range L,
        eventMassSum P A N -
          (∑ j ∈ Finset.range (N + 2),
            ∑ i ∈ shiftedBlock N L r j,
              ∑ k ∈ (shiftedBlock N L r j).filter (fun k ↦ i < k), P.real (A i ∩ A k)) -
          secondOrderBlockCap N L * φ ≤ f r := by
    intro r hr
    rw [Finset.mem_range] at hr
    let J_all := (Finset.range (N + 2)).filter (fun j ↦ (shiftedBlock N L r j).Nonempty)
    have hf_eq_J : f r = ∑ j ∈ J_all, max (P.real (B r j) - φ) 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rfl
      · dsimp only [B]
        rw [Finset.not_nonempty_iff_eq_empty.mp hj]
        simp [hφ_nonneg]
    have hsumB_eq_J :
        (∑ j ∈ Finset.range (N + 2), P.real (B r j)) = ∑ j ∈ J_all, P.real (B r j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rfl
      · dsimp only [B]
        rw [Finset.not_nonempty_iff_eq_empty.mp hj]
        simp
    have hpos_adj :
        (∑ j ∈ Finset.range (N + 2), P.real (B r j)) - secondOrderBlockCap N L * φ ≤ f r := by
      calc
        (∑ j ∈ Finset.range (N + 2), P.real (B r j)) - secondOrderBlockCap N L * φ
            = (∑ j ∈ J_all, P.real (B r j)) - secondOrderBlockCap N L * φ := by rw [hsumB_eq_J]
        _ ≤ (∑ j ∈ J_all, P.real (B r j)) - (J_all.card : ℝ) * φ := by
              have hcap := card_nonempty_shiftedBlock_le_secondOrderBlockCap (N := N) r h1L
              nlinarith
        _ = ∑ j ∈ J_all, (P.real (B r j) - φ) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ J_all, max (P.real (B r j) - φ) 0 :=
              Finset.sum_le_sum fun _ _ ↦ le_max_left _ _
        _ = f r := hf_eq_J.symm
    have hbonf :
        eventMassSum P A N -
          (∑ j ∈ Finset.range (N + 2),
            ∑ i ∈ shiftedBlock N L r j,
              ∑ k ∈ (shiftedBlock N L r j).filter (fun k ↦ i < k), P.real (A i ∩ A k)) ≤
        ∑ j ∈ Finset.range (N + 2), P.real (B r j) := by
      rw [eventMassSum_def, ← sum_shiftedBlock_eq_sum_Icc h1L hr (fun k ↦ P.real (A k)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact measureReal_biUnion_ge_sum_sub_pairs
        fun k hk ↦ hA k (shiftedBlock_subset_Icc N L r j hk)
    linarith
  have havg_lower :
      eventMassSum P A N - weightedLocalOverlapSum P A N L - secondOrderBlockCap N L * φ ≤
        ((1 : ℝ) / (L : ℝ)) * ∑ r ∈ Finset.range L, f r := by
    have hsum_r := Finset.sum_le_sum hshift_lower
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_r
    have hmul := mul_le_mul_of_nonneg_left hsum_r (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (L : ℝ))
    rw [mul_sub, mul_sub,
      ← mul_assoc ((1 : ℝ) / (L : ℝ)) (L : ℝ), one_div_mul_cancel hLpos.ne', one_mul,
      ← mul_assoc ((1 : ℝ) / (L : ℝ)) (L : ℝ), one_div_mul_cancel hLpos.ne', one_mul,
      sum_shiftedBlock_pairs_eq_weightedLocalOverlapSum P A hL] at hmul
    exact hmul
  have hne_L : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨r₀, hr₀, hmax_r₀⟩ := Finset.exists_max_image (Finset.range L) f hne_L
  have havg_le_r₀ : ((1 : ℝ) / (L : ℝ)) * ∑ r ∈ Finset.range L, f r ≤ f r₀ := by
    calc
      ((1 : ℝ) / (L : ℝ)) * ∑ r ∈ Finset.range L, f r
          ≤ ((1 : ℝ) / (L : ℝ)) * ∑ _r ∈ Finset.range L, f r₀ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hmax_r₀) (by positivity)
      _ = ((1 : ℝ) / (L : ℝ)) * ((L : ℝ) * f r₀) := by simp
      _ = f r₀ := by rw [← mul_assoc, one_div_mul_cancel hLpos.ne', one_mul]
  have hfr₀_nonneg : 0 ≤ f r₀ := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hmax_le_fr₀ :
      max (eventMassSum P A N - weightedLocalOverlapSum P A N L - secondOrderBlockCap N L * φ) 0 ≤
        f r₀ :=
    max_le (havg_lower.trans havg_le_r₀) hfr₀_nonneg
  have hcompl_bound :
      P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) ≤
        Real.exp (-((1 / 2 : ℝ) *
          max (eventMassSum P A N - weightedLocalOverlapSum P A N L -
            secondOrderBlockCap N L * φ) 0)) := by
    refine (shiftedBlock_shift_compl_le_exp hA hL (Finset.mem_range.mp hr₀)).trans ?_
    rw [Real.exp_le_exp]
    linarith
  have hU_meas : MeasurableSet (⋃ k ∈ Finset.Icc 1 N, A k) :=
    Finset.measurableSet_biUnion (Finset.Icc 1 N) hA
  have hcompl_eq : (⋃ k ∈ Finset.Icc 1 N, A k)ᶜ = ⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ := by
    ext x
    simp
  have hprob_compl :
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) = 1 - P.real (⋂ k ∈ Finset.Icc 1 N, (A k)ᶜ) := by
    rw [← hcompl_eq, probReal_compl_eq_one_sub hU_meas]
    ring
  linarith

/-- Remark 3.11 (`\label{rem:weighted-second-order}`, lines 1097--1116), ambient $\varphi$-mixing
form: for $L \ge 2$,
$\mathbb{P}(\bigcup_{k=1}^N A_k) \ge
1 - \exp(-\frac{1}{2}(S_N - T_{L-1}^{\mathrm{w}} - \kappa_{N,L} \varphi(L + 1))_+)$. -/
theorem seqPhiMixing_secondOrder_weighted_union_ge
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N L : ℕ} {A : ℕ → Set Ω} (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hL : 2 ≤ L) :
    1 - Real.exp (-((1 / 2 : ℝ) *
      max (eventMassSum P A N - weightedLocalOverlapSum P A N L -
        secondOrderBlockCap N L * seqPhiMixing A P (L + 1)) 0)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hcap_nonneg : 0 ≤ secondOrderBlockCap N L := by linarith [one_le_secondOrderBlockCap N L]
  have hphi_le : finPhiMixing A P N (L + 1) ≤ seqPhiMixing A P (L + 1) :=
    finPhiMixing_le_seqPhiMixing A P N (L + 1)
  have harg_le :
      max (eventMassSum P A N - weightedLocalOverlapSum P A N L -
        secondOrderBlockCap N L * seqPhiMixing A P (L + 1)) 0 ≤
      max (eventMassSum P A N - weightedLocalOverlapSum P A N L -
        secondOrderBlockCap N L * finPhiMixing A P N (L + 1)) 0 := by
    refine max_le_max_right 0 ?_
    nlinarith
  have hexp_le :
      Real.exp (-((1 / 2 : ℝ) *
        max (eventMassSum P A N - weightedLocalOverlapSum P A N L -
          secondOrderBlockCap N L * finPhiMixing A P N (L + 1)) 0)) ≤
      Real.exp (-((1 / 2 : ℝ) *
        max (eventMassSum P A N - weightedLocalOverlapSum P A N L -
          secondOrderBlockCap N L * seqPhiMixing A P (L + 1)) 0)) := by
    rw [Real.exp_le_exp]
    linarith
  have hbase := finPhiMixing_secondOrder_weighted_union_ge (P := P) hA hL
  linarith

/-- Theorem 3.4 (`thm:second`, eq. `eq:second`), finite restricted
form: for $L \ge 2$,
$\mathbb{P}(\bigcup_{k=1}^N A_k) \ge
1 - \exp(-\frac{1}{2}(S_N - T_{L-1} - \kappa_{N,L} \varphi^{(N)}(L + 1))_+)$. -/
theorem finPhiMixing_secondOrder_union_ge
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N L : ℕ} {A : ℕ → Set Ω} (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hL : 2 ≤ L) :
    1 - Real.exp (-((1 / 2 : ℝ) *
      max (eventMassSum P A N - localOverlapSum P A N L -
        secondOrderBlockCap N L * finPhiMixing A P N (L + 1)) 0)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hw_le : weightedLocalOverlapSum P A N L ≤ localOverlapSum P A N L :=
    weightedLocalOverlapSum_le_localOverlapSum P A (by omega)
  have harg_le :
      max (eventMassSum P A N - localOverlapSum P A N L -
        secondOrderBlockCap N L * finPhiMixing A P N (L + 1)) 0 ≤
      max (eventMassSum P A N - weightedLocalOverlapSum P A N L -
        secondOrderBlockCap N L * finPhiMixing A P N (L + 1)) 0 :=
    max_le_max_right 0 (by linarith)
  have hexp_le :
      Real.exp (-((1 / 2 : ℝ) *
        max (eventMassSum P A N - weightedLocalOverlapSum P A N L -
          secondOrderBlockCap N L * finPhiMixing A P N (L + 1)) 0)) ≤
      Real.exp (-((1 / 2 : ℝ) *
        max (eventMassSum P A N - localOverlapSum P A N L -
          secondOrderBlockCap N L * finPhiMixing A P N (L + 1)) 0)) := by
    rw [Real.exp_le_exp]
    linarith
  have hbase := finPhiMixing_secondOrder_weighted_union_ge (P := P) hA hL
  linarith

/-- Theorem 3.4 (`thm:second`, eq. `eq:second`), ambient
$\varphi$-mixing form: for $L \ge 2$,
$\mathbb{P}(\bigcup_{k=1}^N A_k) \ge
1 - \exp(-\frac{1}{2}(S_N - T_{L-1} - \kappa_{N,L} \varphi(L + 1))_+)$. -/
theorem seqPhiMixing_secondOrder_union_ge
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N L : ℕ} {A : ℕ → Set Ω} (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hL : 2 ≤ L) :
    1 - Real.exp (-((1 / 2 : ℝ) *
      max (eventMassSum P A N - localOverlapSum P A N L -
        secondOrderBlockCap N L * seqPhiMixing A P (L + 1)) 0)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have hw_le : weightedLocalOverlapSum P A N L ≤ localOverlapSum P A N L :=
    weightedLocalOverlapSum_le_localOverlapSum P A (by omega)
  have harg_le :
      max (eventMassSum P A N - localOverlapSum P A N L -
        secondOrderBlockCap N L * seqPhiMixing A P (L + 1)) 0 ≤
      max (eventMassSum P A N - weightedLocalOverlapSum P A N L -
        secondOrderBlockCap N L * seqPhiMixing A P (L + 1)) 0 :=
    max_le_max_right 0 (by linarith)
  have hexp_le :
      Real.exp (-((1 / 2 : ℝ) *
        max (eventMassSum P A N - weightedLocalOverlapSum P A N L -
          secondOrderBlockCap N L * seqPhiMixing A P (L + 1)) 0)) ≤
      Real.exp (-((1 / 2 : ℝ) *
        max (eventMassSum P A N - localOverlapSum P A N L -
          secondOrderBlockCap N L * seqPhiMixing A P (L + 1)) 0)) := by
    rw [Real.exp_le_exp]
    linarith
  have hbase := seqPhiMixing_secondOrder_weighted_union_ge (P := P) hA hL
  linarith

end SecondOrderMixing

/-! ### 5. $m$-dependent specialization and local-overlap comparison criteria -/

section ComparisonCriteria

variable {Ω : Type*}

/-- Remark 3.12 (`\label{rem:second-order-vs-first}`, lines 1120--1126): for an $m$-dependent
sequence with $m \ge 2$, taking $L = m$ eliminates the mixing residual and yields
$\mathbb{P}(\bigcup_{k=1}^N A_k) \ge 1 - \exp(-\frac{1}{2}(S_N - T_{m-1})_+)$. -/
theorem mDependent_secondOrder_union_ge
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m N : ℕ} {A : ℕ → Set Ω} (hA : ∀ k ∈ Finset.Icc 1 N, MeasurableSet (A k))
    (hm_dep : IsPastFutureMDependent m A P) (hm : 2 ≤ m) :
    1 - Real.exp (-((1 / 2 : ℝ) * max (eventMassSum P A N - localOverlapSum P A N m) 0)) ≤
      P.real (⋃ k ∈ Finset.Icc 1 N, A k) := by
  have h := finPhiMixing_secondOrder_union_ge (P := P) (N := N) hA hm
  rw [finPhiMixing_eq_zero_of_isMDependent hm_dep (Nat.lt_succ_self m) N, mul_zero, sub_zero] at h
  exact h

/-- Remark 3.12 (`\label{rem:second-order-vs-first}`, lines 1147--1150): in the residual-free
regime with $L \ge 2$ and $S_N > 0$, the second-order exponent $\frac{1}{2}(S_N - T_{L-1})$
strictly exceeds the first-order exponent $\frac{S_N}{L + 1}$ whenever
$T_{L-1} < \frac{L - 1}{L + 1} S_N$. -/
theorem secondOrder_exponent_gt_firstOrder_of_residualFree
    [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω)
    {N L : ℕ} (hL : 2 ≤ L) (hS : 0 < eventMassSum P A N)
    (hT : localOverlapSum P A N L < (((L : ℝ) - 1) / ((L : ℝ) + 1)) * eventMassSum P A N) :
    eventMassSum P A N / ((L : ℝ) + 1) <
      (1 / 2 : ℝ) * (eventMassSum P A N - localOverlapSum P A N L) := by
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hS_nonneg : 0 ≤ eventMassSum P A N := hS.le
  have hT_mul :
      localOverlapSum P A N L * ((L : ℝ) + 1) < ((L : ℝ) - 1) * eventMassSum P A N := by
    have hmul := mul_lt_mul_of_pos_right hT hLpos
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hLpos.ne'] at hmul
  rw [div_lt_iff₀ hLpos]
  nlinarith

/-- Section 4.4 (`\label{subsec:ex-second-order}`, eq. (28), lines 1567--1572): under the uniform
local-overlap bound $\mathbb{P}(A_i \cap A_j) \le \eta \mathbb{P}(A_i)$ for $1 \le i < j \le N$
with $j - i \le L - 1$ ($\eta \ge 0$, $L \ge 1$), the local overlap sum satisfies
$T_{L-1} \le (L - 1) \eta S_N$. -/
theorem localOverlapSum_le_of_uniform_overlap
    [MeasurableSpace Ω] {P : Measure Ω} {A : ℕ → Set Ω}
    {N L : ℕ} {η : ℝ} (hL : 1 ≤ L) (hη : 0 ≤ η)
    (hOv : ∀ i ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N, i < j → j - i ≤ L - 1 →
      P.real (A i ∩ A j) ≤ η * P.real (A i)) :
    localOverlapSum P A N L ≤ ((L : ℝ) - 1) * η * eventMassSum P A N := by
  dsimp only [localOverlapSum]
  rw [eventMassSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  set J := (Finset.Icc 1 N).filter (fun j ↦ i < j ∧ j - i ≤ L - 1)
  have hJ_sub : J ⊆ Finset.Icc (i + 1) (i + (L - 1)) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_Icc]
    omega
  have hJ_card : J.card ≤ L - 1 := by
    calc
      J.card ≤ (Finset.Icc (i + 1) (i + (L - 1))).card := Finset.card_le_card hJ_sub
      _ = i + (L - 1) + 1 - (i + 1) := Nat.card_Icc (i + 1) (i + (L - 1))
      _ = L - 1 := by omega
  have hJ_card_real : (J.card : ℝ) ≤ (L : ℝ) - 1 := by
    have hcast : ((J.card : ℕ) : ℝ) ≤ ((L - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hJ_card
    rwa [Nat.cast_sub hL, Nat.cast_one] at hcast
  have hterm : ∑ j ∈ J, P.real (A i ∩ A j) ≤ ∑ _j ∈ J, η * P.real (A i) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    exact hOv i hi j hj.1 hj.2.1 hj.2.2
  calc
    ∑ j ∈ J, P.real (A i ∩ A j)
        ≤ ∑ _j ∈ J, η * P.real (A i) := hterm
    _ = (J.card : ℝ) * (η * P.real (A i)) := by simp
    _ ≤ ((L : ℝ) - 1) * (η * P.real (A i)) :=
          mul_le_mul_of_nonneg_right hJ_card_real (mul_nonneg hη measureReal_nonneg)
    _ = ((L : ℝ) - 1) * η * P.real (A i) := by ring

/-- Section 4.4 (`\label{subsec:ex-second-order}`, lines 1572--1578): when $L \ge 2$, $S_N > 0$,
and $\eta < \frac{1}{L + 1}$, the residual-free second-order lower bound
$\frac{1}{2}(1 - (L - 1)\eta) S_N$ strictly exceeds the first-order exponent
$\frac{S_N}{L + 1}$. -/
theorem secondOrder_exponent_gt_firstOrder_of_uniform_overlap
    [MeasurableSpace Ω] (P : Measure Ω) (A : ℕ → Set Ω)
    {N L : ℕ} {η : ℝ} (hL : 2 ≤ L) (hS : 0 < eventMassSum P A N)
    (hη : η < 1 / ((L : ℝ) + 1)) :
    eventMassSum P A N / ((L : ℝ) + 1) <
      (1 / 2 : ℝ) * (1 - ((L : ℝ) - 1) * η) * eventMassSum P A N := by
  have hL2 : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by linarith
  have hη_mul : η * ((L : ℝ) + 1) < 1 := by
    have hmul := mul_lt_mul_of_pos_right hη hLpos
    rwa [one_div_mul_cancel hLpos.ne'] at hmul
  have hcoeff : 1 / ((L : ℝ) + 1) < (1 / 2 : ℝ) * (1 - ((L : ℝ) - 1) * η) := by
    rw [div_lt_iff₀ hLpos]
    have hprod : ((L : ℝ) - 1) * η * ((L : ℝ) + 1) = ((L : ℝ) - 1) * (η * ((L : ℝ) + 1)) := by
      ring
    nlinarith
  calc
    eventMassSum P A N / ((L : ℝ) + 1)
        = (1 / ((L : ℝ) + 1)) * eventMassSum P A N := by ring
    _ < (1 / 2 : ℝ) * (1 - ((L : ℝ) - 1) * η) * eventMassSum P A N :=
          mul_lt_mul_of_pos_right hcoeff hS

end ComparisonCriteria

end Papers.arxiv_2604_23791
