module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Gurumukhani, Daniel Kleber, Ramamohan
   Paturi, Christopher Rosin, Michael Saks, Navid Talebanfard, "The Exact Complexity of Majority
   in Depth-Three Circuits with Bottom Fan-in Three", arXiv:2601.04072,
   https://arxiv.org/abs/2601.04072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04072.Defs
public import Papers.arxiv_2601_04072.Branching
public import Papers.arxiv_2601_04072.Constructions
public import Papers.arxiv_2601_04072.TuranOptimality
public import Papers.arxiv_2601_04072.Circuits
public import Papers.arxiv_2601_04072.MainUpperBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Main Results: Exact Monotone `Σ_3^3` Complexity of Majority (`thm:main`)

This module combines the optimal upper bound `Θ(n, ⌊n/2⌋, 3) ≤ 6^{n/4}` and `TimeM`-instrumented
deterministic local enumeration algorithm `enumMonotone3CNFList` (`MainUpperBounds.lean`), the
tight block-clique lower-bound constructions (`Constructions.lean`, `TuranOptimality.lean`), and
the monotone `Σ_3^k` lower/upper circuit-size bounds (`Circuits.lean`) to prove the paper's main
theorem `thm_main` (`Introduction/intro.tex:39-42`):

1. `Enum^+(3, ⌊n/2⌋)` is solved deterministically in time `9 * (n + 1)^5 * 6^(n / 4)`.
2. Every monotone `Σ_3^3` circuit computing `Cslib.threshold n (n / 2)` (resp. `Cslib.majority n`)
   has top fan-in at least `(2 / 6^(1/4))^n / (n + 1)` (resp. `(2 / 6^(1/4))^n / (2 * (n + 1))`),
   matching the constructive upper bound `6 * n * (2 / 6^(1/4))^n + 1`.
3. The asymptotic logarithmic growth rate of minimum monotone `Σ_3^3` circuit size for both
   `Cslib.threshold n (n / 2)` and `Cslib.majority n` converges to `Real.log (2 / 6^(1/4))`, where
   `1.277 < 2 / 6^(1/4) < 1.278`.
4. Unconditional non-degenerate joint witnesses (`turan63` at `n = 6, t = 3` and the 2-block
   `K_4^3` construction at `n = 8, t = 4`) inhabit all main-theorem hypotheses simultaneously.

## Main definitions

- `minMonotoneSigma3Size`: minimum top fan-in `Size_3^{+k}(f)` of a monotone `Σ_3^k` circuit
  computing a Boolean function `f : BooleanFunction n`.

## Main results

- `const_two_div_sixthRoot_bounds`: `1.277 < 2 / 6^(1/4) < 1.278`.
- `monotoneSigma3_threshold_half_lower_bound`, `monotoneSigma3_majority_lower_bound`: explicit
  non-asymptotic lower bounds for `Cslib.threshold n (n / 2)` and `Cslib.majority n`.
- `monotoneSigma3_threshold_half_upper_bound`, `monotoneSigma3_majority_upper_bound`: matching
  explicit non-asymptotic upper bounds.
- `tendsto_log_minMonotoneSigma3Size_threshold_half`,
  `tendsto_log_minMonotoneSigma3Size_majority`: exact asymptotic exponent
  `log(Size_3^{+3}(Maj_n)) / n → log(2 / 6^(1/4))`.
- `thm_main`: unified headline theorem matching Theorem `thm:main` (`Introduction/intro.tex:39-42`).
- `witness_turan63_exact`, `witness_blocksOfFour_eight_exact`: non-degenerate joint witnesses.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF Cslib Cslib.Logic.PL Cslib.Algorithms.Lean Filter Topology

/-! ### Numerical Bounds and Central Binomial Inequalities -/

/-- Exact numerical bracket `1.277 < 2 / 6^(1/4) < 1.278` (`Introduction/intro.tex:37, 41`). -/
theorem const_two_div_sixthRoot_bounds :
    (1277 : ℝ) / 1000 < 2 / (6 : ℝ) ^ ((1 : ℝ) / 4) ∧
    2 / (6 : ℝ) ^ ((1 : ℝ) / 4) < (1278 : ℝ) / 1000 := by
  have h6pos : (0 : ℝ) < (6 : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by norm_num) _
  have h6pow : ((6 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  constructor
  · rw [lt_div_iff₀ h6pos]
    have h4 : ((1277 : ℝ) / 1000 * (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) < (2 : ℝ) ^ (4 : ℕ) := by
      rw [mul_pow, h6pow]; norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) h4
  · rw [div_lt_iff₀ h6pos]
    have h4 : (2 : ℝ) ^ (4 : ℕ) < ((1278 : ℝ) / 1000 * (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [mul_pow, h6pow]; norm_num
    exact lt_of_pow_lt_pow_left₀ 4 (by positivity) h4

/-- Central binomial lower bound: `2 ^ n ≤ (n + 1) * n.choose (n / 2)`. -/
theorem two_pow_le_succ_mul_choose_half (n : ℕ) :
    2 ^ n ≤ (n + 1) * n.choose (n / 2) := by
  have hsum : ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n := Nat.sum_range_choose n
  have hle : ∑ k ∈ Finset.range (n + 1), n.choose k ≤
      ∑ _k ∈ Finset.range (n + 1), n.choose (n / 2) :=
    Finset.sum_le_sum fun k _ ↦ Nat.choose_le_middle k n
  rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  exact hle

/-- Symmetry of the two central binomial coefficients:
`n.choose (n / 2) = n.choose ((n + 1) / 2)`. -/
theorem choose_half_eq_choose_majority (n : ℕ) :
    n.choose (n / 2) = n.choose ((n + 1) / 2) := by
  have hsub : n - n / 2 = (n + 1) / 2 := by omega
  rw [← hsub, Nat.choose_symm (Nat.div_le_self n 2)]

/-- Algebraic identity: `(2 : ℝ) ^ n / (6 : ℝ) ^ ((n : ℝ) / 4) = (2 / 6^(1/4)) ^ n`. -/
private theorem two_pow_div_six_rpow_eq (n : ℕ) :
    (2 : ℝ) ^ n / (6 : ℝ) ^ ((n : ℝ) / 4) = (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
  rw [div_pow]
  congr 1
  rw [← Real.rpow_natCast ((6 : ℝ) ^ ((1 : ℝ) / 4)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
  congr 1
  ring

/-! ### Explicit Block-`K_4^3` Lower Bound on `maxTransversals n t 3` -/

/-- Explicit `t`-threshold monotone 3-CNF on `Fin n` formed by `q = n / 4` disjoint `K_4^3`
blocks on indices `0 .. 4q - 1` plus `t - 2q` unit clauses on indices `4q .. 4q + (t - 2q) - 1`. -/
private def blocksAndUnitsCNF (n t : ℕ) : MonotoneCNF (Fin n) where
  vars := Finset.univ
  clauses :=
    ((Finset.range (n / 4)).biUnion fun j ↦
      ((Finset.univ : Finset (Fin n)).filter
        fun x ↦ 4 * j ≤ x.val ∧ x.val < 4 * j + 4).powersetCard 3) ∪
    ((Finset.univ : Finset (Fin n)).filter fun x ↦
      4 * (n / 4) ≤ x.val ∧ x.val < 4 * (n / 4) + (t - 2 * (n / 4))).image (fun x ↦ {x})
  clauses_subset := fun _ _ ↦ subset_univ _

/-- Universal lower bound `6 ^ (n / 4) ≤ maxTransversals n t 3` whenever
`2 * (n / 4) ≤ t ≤ 2 * (n / 4) + n % 4` (covering both `t = n / 2` and `t = (n + 1) / 2` for
every `n : ℕ`). -/
theorem six_pow_div_four_le_maxTransversals {n t : ℕ}
    (hlo : 2 * (n / 4) ≤ t) (hhi : t ≤ 2 * (n / 4) + n % 4) :
    6 ^ (n / 4) ≤ maxTransversals n t 3 := by
  let q := n / 4
  let u := t - 2 * q
  let F := blocksAndUnitsCNF n t
  let B : ℕ → Finset (Fin n) := fun j ↦
    Finset.univ.filter fun x : Fin n ↦ 4 * j ≤ x.val ∧ x.val < 4 * j + 4
  let U : Finset (Fin n) :=
    Finset.univ.filter fun x : Fin n ↦ 4 * q ≤ x.val ∧ x.val < 4 * q + u
  have hBcard : ∀ j < q, (B j).card = 4 := by
    intro j hj
    have hbij : (B j).card = (Finset.univ : Finset (Fin 4)).card := by
      refine Finset.card_nbij'
        (fun x ↦ if h : x.val - 4 * j < 4 then ⟨x.val - 4 * j, h⟩ else ⟨0, by decide⟩)
        (fun r ↦ ⟨4 * j + r.val, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_coe.mpr (mem_univ _)
      · intro r _; simp only [mem_coe, B, mem_filter, mem_univ, true_and]; omega
      · intro x hx
        simp only [mem_coe, B, mem_filter, mem_univ, true_and] at hx
        have hlt : x.val - 4 * j < 4 := by omega
        ext; simp [hlt]; omega
      · intro r _
        ext; simp
    simpa using hbij
  have hUcard : U.card = u := by
    by_cases hu0 : u = 0
    · have hUe : U = ∅ := by
        ext x; simp only [U, mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
      rw [hUe, card_empty, hu0]
    · have hupos : 0 < u := Nat.pos_of_ne_zero hu0
      have hbij : U.card = (Finset.univ : Finset (Fin u)).card := by
        refine Finset.card_nbij'
          (fun x ↦ if h : x.val - 4 * q < u then ⟨x.val - 4 * q, h⟩ else ⟨0, hupos⟩)
          (fun r ↦ ⟨4 * q + r.val, by omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact mem_coe.mpr (mem_univ _)
        · intro r _; simp only [mem_coe, U, mem_filter, mem_univ, true_and]; omega
        · intro x hx
          simp only [mem_coe, U, mem_filter, mem_univ, true_and] at hx
          have hlt : x.val - 4 * q < u := by omega
          ext; simp [hlt]; omega
        · intro r _
          ext; simp
      simpa using hbij
  have hBdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [B, mem_filter, mem_univ, true_and] at hx1 hx2
    omega
  have hBUdisj : ∀ j < q, Disjoint (B j) U := by
    intro j hj
    rw [Finset.disjoint_left]; intro x hxB hxU
    simp only [B, U, mem_filter, mem_univ, true_and] at hxB hxU
    omega
  have hFk : F.IsKCNF 3 := by
    rw [isKCNF_iff]; intro C hC
    simp only [F, blocksAndUnitsCNF, mem_union, mem_biUnion, mem_range, mem_powersetCard,
      mem_image] at hC
    rcases hC with ⟨j, -, -, hC3⟩ | ⟨x, -, rfl⟩
    · omega
    · simp
  have hFthr : F.IsThreshold t := by
    rw [isThreshold_iff]; intro T hTr
    obtain ⟨-, hhit⟩ := isTransversal_iff.mp hTr
    have hT_B : ∀ j ∈ Finset.range q, 2 ≤ (T ∩ B j).card := by
      intro j hj
      have hjq : j < q := mem_range.mp hj
      by_contra hlt
      push Not at hlt
      have hdiff_ge : 3 ≤ (B j \ T).card := by
        have hsp := card_sdiff_add_card_inter (B j) T
        rw [Finset.inter_comm, hBcard j hjq] at hsp
        omega
      obtain ⟨C, hCsub, hC3⟩ := exists_subset_card_eq hdiff_ge
      have hCF : C ∈ F.clauses := by
        refine mem_union_left _ (mem_biUnion.mpr ⟨j, hj, mem_powersetCard.mpr ⟨?_, hC3⟩⟩)
        exact hCsub.trans sdiff_subset
      obtain ⟨x, hxT, hxC⟩ := hhit C hCF
      exact (mem_sdiff.mp (hCsub hxC)).2 hxT
    have hU_sub : U ⊆ T := by
      intro x hxU
      have hCF : ({x} : Finset (Fin n)) ∈ F.clauses :=
        mem_union_right _ (mem_image.mpr ⟨x, hxU, rfl⟩)
      obtain ⟨y, hyT, hyx⟩ := hhit {x} hCF
      rwa [mem_singleton.mp hyx] at hyT
    have hsub : ((Finset.range q).biUnion fun j ↦ T ∩ B j) ∪ U ⊆ T := by
      refine union_subset ?_ hU_sub
      intro x hx
      obtain ⟨j, -, hxTB⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hxTB).1
    have hdisj_bi : Disjoint ((Finset.range q).biUnion fun j ↦ T ∩ B j) U := by
      rw [Finset.disjoint_left]; intro x hx1 hxU
      obtain ⟨j, hj, hxTB⟩ := mem_biUnion.mp hx1
      exact Finset.disjoint_left.mp (hBUdisj j (mem_range.mp hj)) (mem_inter.mp hxTB).2 hxU
    have hpw : Set.PairwiseDisjoint (↑(Finset.range q) : Set ℕ) (fun j ↦ T ∩ B j) := by
      intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun x hx1 hx2 ↦
        Finset.disjoint_left.mp (hBdisj j₁ j₂ hne) (mem_inter.mp hx1).2 (mem_inter.mp hx2).2
    have hcard_le := card_le_card hsub
    rw [card_union_of_disjoint hdisj_bi, card_biUnion hpw, hUcard] at hcard_le
    have hsum_ge : 2 * q ≤ ∑ j ∈ Finset.range q, (T ∩ B j).card := by
      calc 2 * q = ∑ _j ∈ Finset.range q, 2 := by simp [mul_comm]
        _ ≤ ∑ j ∈ Finset.range q, (T ∩ B j).card := Finset.sum_le_sum hT_B
    omega
  -- Count explicit `t`-transversals: pick a 2-subset of each block `B j`, plus all of `U`.
  let choiceType := ∀ j : Fin q, {S : Finset (Fin n) // S ∈ (B j.val).powersetCard 2}
  let mkT : choiceType → Finset (Fin n) := fun f ↦
    ((Finset.univ : Finset (Fin q)).biUnion fun j ↦ (f j).1) ∪ U
  have hmkT_mem : ∀ f : choiceType, mkT f ∈ F.transversals t := by
    intro f
    have hpw : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin q)) : Set (Fin q))
        (fun j ↦ (f j).1) := by
      intro j₁ _ j₂ _ hne
      have hsub1 : (f j₁).1 ⊆ B j₁.val := (mem_powersetCard.mp (f j₁).2).1
      have hsub2 : (f j₂).1 ⊆ B j₂.val := (mem_powersetCard.mp (f j₂).2).1
      exact (hBdisj j₁.val j₂.val (fun h ↦ hne (Fin.ext h))).mono hsub1 hsub2
    have hdisjU : Disjoint ((Finset.univ : Finset (Fin q)).biUnion fun j ↦ (f j).1) U := by
      rw [Finset.disjoint_left]; intro x hx1 hxU
      obtain ⟨j, -, hxj⟩ := mem_biUnion.mp hx1
      have hsub : (f j).1 ⊆ B j.val := (mem_powersetCard.mp (f j).2).1
      exact Finset.disjoint_left.mp (hBUdisj j.val j.isLt) (hsub hxj) hxU
    rw [mem_transversals]
    refine ⟨isTransversal_iff.mpr ⟨subset_univ _, fun C hC ↦ ?_⟩, ?_⟩
    · simp only [F, blocksAndUnitsCNF, mem_union, mem_biUnion, mem_range, mem_powersetCard,
        mem_image] at hC
      rcases hC with ⟨j, hj, hCB, hC3⟩ | ⟨x, hxU, rfl⟩
      · let jf : Fin q := ⟨j, hj⟩
        have hSsub : (f jf).1 ⊆ B j := (mem_powersetCard.mp (f jf).2).1
        have hScard : (f jf).1.card = 2 := (mem_powersetCard.mp (f jf).2).2
        have hne : ((f jf).1 ∩ C).Nonempty := by
          rw [← card_pos]
          have hu := card_union_add_card_inter (f jf).1 C
          have hle : ((f jf).1 ∪ C).card ≤ (B j).card := card_le_card (union_subset hSsub hCB)
          rw [hBcard j hj] at hle
          rw [hScard, hC3] at hu
          omega
        obtain ⟨x, hx⟩ := hne
        exact ⟨x, mem_union_left U (mem_biUnion.mpr ⟨jf, mem_univ _, (mem_inter.mp hx).1⟩),
          (mem_inter.mp hx).2⟩
      · exact ⟨x, mem_union_right _ hxU, mem_singleton_self x⟩
    · simp only [mkT]
      rw [card_union_of_disjoint hdisjU, card_biUnion hpw, hUcard]
      have hsum : ∑ j : Fin q, (f j).1.card = 2 * q := by
        have h2 : ∀ j : Fin q, (f j).1.card = 2 := fun j ↦ (mem_powersetCard.mp (f j).2).2
        simp [h2, mul_comm]
      rw [hsum]
      omega
  have hmkT_inj : Function.Injective mkT := by
    intro f₁ f₂ heq
    funext j
    apply Subtype.ext
    ext x
    have hx_iff : ∀ f : choiceType, x ∈ (f j).1 ↔ x ∈ mkT f ∧ x ∈ B j.val := by
      intro f
      have hsub : (f j).1 ⊆ B j.val := (mem_powersetCard.mp (f j).2).1
      constructor
      · intro hx
        exact ⟨mem_union_left U (mem_biUnion.mpr ⟨j, mem_univ _, hx⟩), hsub hx⟩
      · rintro ⟨hxm, hxB⟩
        rcases mem_union.mp hxm with hbi | hxU
        · obtain ⟨j', -, hxj'⟩ := mem_biUnion.mp hbi
          have hsub' : (f j').1 ⊆ B j'.val := (mem_powersetCard.mp (f j').2).1
          by_cases hjj : j' = j
          · exact hjj ▸ hxj'
          · exact (Finset.disjoint_left.mp (hBdisj j'.val j.val (fun h ↦ hjj (Fin.ext h)))
              (hsub' hxj') hxB).elim
        · exact (Finset.disjoint_left.mp (hBUdisj j.val j.isLt) hxB hxU).elim
    rw [hx_iff f₁, hx_iff f₂, heq]
  have hcard_choice : Fintype.card choiceType = 6 ^ q := by
    rw [Fintype.card_pi]
    have h6 : ∀ j : Fin q,
        Fintype.card {S : Finset (Fin n) // S ∈ (B j.val).powersetCard 2} = 6 := by
      intro j
      rw [Fintype.card_coe, card_powersetCard, hBcard j.val j.isLt]
      decide
    simp_rw [h6]
    simp
  have hle_tr : 6 ^ q ≤ F.numTransversals t := by
    rw [numTransversals_eq_card_transversals, ← hcard_choice]
    have hsub : (Finset.univ : Finset choiceType).image mkT ⊆ F.transversals t := by
      intro T hT
      obtain ⟨f, -, rfl⟩ := mem_image.mp hT
      exact hmkT_mem f
    calc Fintype.card choiceType
        = ((Finset.univ : Finset choiceType).image mkT).card :=
          (card_image_of_injective Finset.univ hmkT_inj).symm
      _ ≤ (F.transversals t).card := card_le_card hsub
  have hmax := numTransversals_le_maxTransversals hFk hFthr
  have hvc : F.vars.card = n := by simp [F, blocksAndUnitsCNF]
  rw [hvc] at hmax
  exact hle_tr.trans hmax

/-- Real-valued lower bound `(6 ^ (n / 4)) / 6 ≤ maxTransversals n t 3` for both `t = n / 2` and
`t = (n + 1) / 2` across all `n : ℕ`. -/
theorem six_rpow_div_six_le_maxTransversals {n t : ℕ}
    (hlo : 2 * (n / 4) ≤ t) (hhi : t ≤ 2 * (n / 4) + n % 4) :
    (6 : ℝ) ^ ((n : ℝ) / 4) / 6 ≤ (maxTransversals n t 3 : ℝ) := by
  have hnat : (6 : ℝ) ^ (n / 4) ≤ (maxTransversals n t 3 : ℝ) := by
    exact_mod_cast six_pow_div_four_le_maxTransversals hlo hhi
  have h6le : (6 : ℝ) ^ ((n : ℝ) / 4) / 6 ≤ (6 : ℝ) ^ (n / 4) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6)]
    have hsplit : (6 : ℝ) ^ ((n : ℝ) / 4) =
        (6 : ℝ) ^ (n / 4) * (6 : ℝ) ^ (((n % 4 : ℕ) : ℝ) / 4) := by
      have hqr : n = 4 * (n / 4) + n % 4 := by omega
      have hnR : (n : ℝ) / 4 = ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) / 4 := by
        have : (n : ℝ) = 4 * ((n / 4 : ℕ) : ℝ) + ((n % 4 : ℕ) : ℝ) := by exact_mod_cast hqr
        linarith
      rw [hnR, Real.rpow_add (by norm_num : (0 : ℝ) < 6), Real.rpow_natCast]
    rw [hsplit]
    have hrle : ((n % 4 : ℕ) : ℝ) / 4 ≤ 1 := by
      have : n % 4 ≤ 3 := by omega
      have : ((n % 4 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast this
      linarith
    have hrpow : (6 : ℝ) ^ (((n % 4 : ℕ) : ℝ) / 4) ≤ 6 := by
      calc (6 : ℝ) ^ (((n % 4 : ℕ) : ℝ) / 4)
          ≤ (6 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hrle
        _ = 6 := Real.rpow_one 6
    exact mul_le_mul_of_nonneg_left hrpow (by positivity)
  exact h6le.trans hnat

/-! ### Non-Asymptotic Matching Monotone `Σ_3^3` Bounds for Threshold and Majority -/

/-- Non-asymptotic monotone `Σ_3^3` circuit lower bound for `Cslib.threshold n (n / 2)`
(`Introduction/intro.tex:41`): every monotone `Σ_3^3` circuit computing `Cslib.threshold n (n / 2)`
has top fan-in at least `(2 / 6^(1/4))^n / (n + 1)`. -/
theorem monotoneSigma3_threshold_half_lower_bound {n : ℕ} {Fs : List (CNF (Fin n))}
    (hmono : IsMonotoneSigma3 3 Fs) (hcomp : Sigma3Computes Fs (Cslib.threshold n (n / 2))) :
    (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n / ((n : ℝ) + 1) ≤ (Fs.length : ℝ) := by
  have hlb := monotoneSigma3_threshold_lower_bound_real (by omega : 1 ≤ 3) (Nat.div_le_self n 2)
    hmono hcomp
  have hMpos : (0 : ℝ) < (maxTransversals n (n / 2) 3 : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxTransversals (by omega : 1 ≤ 3) (Nat.div_le_self n 2))
  have hMle := cor_maxTransversals_half n
  have hchoose : (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ (n.choose (n / 2) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h := two_pow_le_succ_mul_choose_half n
    have hR : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by exact_mod_cast h
    linarith
  have hstep : (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n / ((n : ℝ) + 1) ≤
      (n.choose (n / 2) : ℝ) / (maxTransversals n (n / 2) 3 : ℝ) := by
    rw [← two_pow_div_six_rpow_eq n, div_right_comm]
    exact div_le_div₀ (by positivity) hchoose hMpos hMle
  exact hstep.trans hlb

/-- Non-asymptotic monotone `Σ_3^3` circuit lower bound for `Cslib.majority n`
(`Introduction/intro.tex:41`): every monotone `Σ_3^3` circuit computing `Cslib.majority n` has top
fan-in at least `(2 / 6^(1/4))^n / (2 * (n + 1))`. -/
theorem monotoneSigma3_majority_lower_bound {n : ℕ} {Fs : List (CNF (Fin n))}
    (hmono : IsMonotoneSigma3 3 Fs) (hcomp : Sigma3Computes Fs (Cslib.majority n)) :
    (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n / (2 * ((n : ℝ) + 1)) ≤ (Fs.length : ℝ) := by
  have hcomp' : Sigma3Computes Fs (Cslib.threshold n ((n + 1) / 2)) := hcomp
  by_cases hn0 : n = 0
  · subst hn0
    have hpos : (0 : ℝ) ≤ (Fs.length : ℝ) := Nat.cast_nonneg _
    have h1 : (Fs.length : ℝ) ≥ 1 := by
      have h0 := (sigma3Computes_iff.mp hcomp) (fun i ↦ Fin.elim0 i)
      have hmaj : Cslib.majority 0 (fun i ↦ Fin.elim0 i) = true := by
        simp [Cslib.majority, Cslib.threshold]
      rw [hmaj, List.any_eq_true] at h0
      obtain ⟨φ, hφ, _⟩ := h0
      have hne : Fs ≠ [] := fun h ↦ by simp [h] at hφ
      exact_mod_cast List.length_pos_of_ne_nil hne
    norm_num; linarith
  · have ht_le : (n + 1) / 2 ≤ n := by omega
    have hlb := monotoneSigma3_threshold_lower_bound_real (by omega : 1 ≤ 3) ht_le hmono hcomp'
    have hMpos : (0 : ℝ) < (maxTransversals n ((n + 1) / 2) 3 : ℝ) :=
      Nat.cast_pos.mpr (one_le_maxTransversals (by omega : 1 ≤ 3) ht_le)
    have hMle := cor_maxTransversals_majority n
    have hchoose : (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ (n.choose ((n + 1) / 2) : ℝ) := by
      rw [← choose_half_eq_choose_majority n, div_le_iff₀ (by positivity)]
      have h := two_pow_le_succ_mul_choose_half n
      have hR : (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) := by exact_mod_cast h
      linarith
    have hstep : (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n / (2 * ((n : ℝ) + 1)) ≤
        (n.choose ((n + 1) / 2) : ℝ) / (maxTransversals n ((n + 1) / 2) 3 : ℝ) := by
      have hrew : (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n / (2 * ((n : ℝ) + 1)) =
          ((2 : ℝ) ^ n / ((n : ℝ) + 1)) / (2 * (6 : ℝ) ^ ((n : ℝ) / 4)) := by
        rw [← two_pow_div_six_rpow_eq n]
        have h6p : (6 : ℝ) ^ ((n : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        have hnp : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp [h6p, hnp]
      rw [hrew]
      exact div_le_div₀ (by positivity) hchoose hMpos hMle
    exact hstep.trans hlb

/-- Non-asymptotic matching monotone `Σ_3^3` circuit upper bound for `Cslib.threshold n (n / 2)`:
there exists a monotone `Σ_3^3` circuit of size at most `6 * n * (2 / 6^(1/4))^n + 1`. -/
theorem monotoneSigma3_threshold_half_upper_bound (n : ℕ) :
    ∃ Fs : List (CNF (Fin n)),
      IsMonotoneSigma3 3 Fs ∧
      Sigma3Computes Fs (Cslib.threshold n (n / 2)) ∧
      (Fs.length : ℝ) ≤ 6 * (n : ℝ) * (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n + 1 := by
  have ht_le : n / 2 ≤ n := Nat.div_le_self n 2
  have hMpos : 1 ≤ maxTransversals n (n / 2) 3 := one_le_maxTransversals (by omega) ht_le
  obtain ⟨Fs, hmono, hcomp, hlen⟩ := monotoneSigma3_threshold_upper_bound ht_le hMpos
  refine ⟨Fs, hmono, hcomp, ?_⟩
  have hdiv_le : (((n * n.choose (n / 2)) / maxTransversals n (n / 2) 3 : ℕ) : ℝ) ≤
      ((n : ℝ) * (n.choose (n / 2) : ℝ)) / (maxTransversals n (n / 2) 3 : ℝ) := by
    have hMposR : (0 : ℝ) < (maxTransversals n (n / 2) 3 : ℝ) := Nat.cast_pos.mpr hMpos
    rw [le_div_iff₀ hMposR]
    exact_mod_cast Nat.div_mul_le_self (n * n.choose (n / 2)) (maxTransversals n (n / 2) 3)
  have hch_le : (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.choose_le_two_pow n (n / 2)
  have hM_ge : (6 : ℝ) ^ ((n : ℝ) / 4) / 6 ≤ (maxTransversals n (n / 2) 3 : ℝ) :=
    six_rpow_div_six_le_maxTransversals (by omega) (by omega)
  have h6p : (0 : ℝ) < (6 : ℝ) ^ ((n : ℝ) / 4) / 6 := by positivity
  have hfrac : ((n : ℝ) * (n.choose (n / 2) : ℝ)) / (maxTransversals n (n / 2) 3 : ℝ) ≤
      6 * (n : ℝ) * (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
    have h1 : ((n : ℝ) * (n.choose (n / 2) : ℝ)) / (maxTransversals n (n / 2) 3 : ℝ) ≤
        ((n : ℝ) * (2 : ℝ) ^ n) / ((6 : ℝ) ^ ((n : ℝ) / 4) / 6) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hch_le (Nat.cast_nonneg n)) h6p hM_ge
    have h2 : ((n : ℝ) * (2 : ℝ) ^ n) / ((6 : ℝ) ^ ((n : ℝ) / 4) / 6) =
        6 * (n : ℝ) * (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
      rw [← two_pow_div_six_rpow_eq n]
      have hne : (6 : ℝ) ^ ((n : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      field_simp [hne]
    exact h1.trans h2.le
  have hlenR : (Fs.length : ℝ) ≤
      (((n * n.choose (n / 2)) / maxTransversals n (n / 2) 3 : ℕ) : ℝ) + 1 := by
    exact_mod_cast hlen
  linarith

/-- Non-asymptotic matching monotone `Σ_3^3` circuit upper bound for `Cslib.majority n`:
there exists a monotone `Σ_3^3` circuit of size at most `6 * n * (2 / 6^(1/4))^n + 1`. -/
theorem monotoneSigma3_majority_upper_bound (n : ℕ) :
    ∃ Fs : List (CNF (Fin n)),
      IsMonotoneSigma3 3 Fs ∧
      Sigma3Computes Fs (Cslib.majority n) ∧
      (Fs.length : ℝ) ≤ 6 * (n : ℝ) * (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n + 1 := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨[[]], ?_, ?_, by norm_num⟩
    · rw [isMonotoneSigma3_iff]
      intro φ hφ
      rw [List.mem_singleton.mp hφ]
      exact ⟨by rw [isMonotoneCNF_iff]; intro c hc; simp at hc,
        by rw [isKCNFList_iff]; intro c hc; simp at hc⟩
    · rw [sigma3Computes_iff]
      intro x
      simp [Cslib.majority, Cslib.threshold, CNF.eval]
  · have ht_le : (n + 1) / 2 ≤ n := by omega
    have hMpos : 1 ≤ maxTransversals n ((n + 1) / 2) 3 := one_le_maxTransversals (by omega) ht_le
    obtain ⟨Fs, hmono, hcomp, hlen⟩ := monotoneSigma3_threshold_upper_bound ht_le hMpos
    refine ⟨Fs, hmono, hcomp, ?_⟩
    have hdiv_le : (((n * n.choose ((n + 1) / 2)) / maxTransversals n ((n + 1) / 2) 3 : ℕ) : ℝ) ≤
        ((n : ℝ) * (n.choose ((n + 1) / 2) : ℝ)) / (maxTransversals n ((n + 1) / 2) 3 : ℝ) := by
      have hMposR : (0 : ℝ) < (maxTransversals n ((n + 1) / 2) 3 : ℝ) := Nat.cast_pos.mpr hMpos
      rw [le_div_iff₀ hMposR]
      exact_mod_cast Nat.div_mul_le_self (n * n.choose ((n + 1) / 2))
        (maxTransversals n ((n + 1) / 2) 3)
    have hch_le : (n.choose ((n + 1) / 2) : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.choose_le_two_pow n ((n + 1) / 2)
    have hM_ge : (6 : ℝ) ^ ((n : ℝ) / 4) / 6 ≤ (maxTransversals n ((n + 1) / 2) 3 : ℝ) :=
      six_rpow_div_six_le_maxTransversals (by omega) (by omega)
    have h6p : (0 : ℝ) < (6 : ℝ) ^ ((n : ℝ) / 4) / 6 := by positivity
    have hfrac : ((n : ℝ) * (n.choose ((n + 1) / 2) : ℝ)) /
          (maxTransversals n ((n + 1) / 2) 3 : ℝ) ≤
        6 * (n : ℝ) * (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
      have h1 : ((n : ℝ) * (n.choose ((n + 1) / 2) : ℝ)) /
            (maxTransversals n ((n + 1) / 2) 3 : ℝ) ≤
          ((n : ℝ) * (2 : ℝ) ^ n) / ((6 : ℝ) ^ ((n : ℝ) / 4) / 6) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hch_le (Nat.cast_nonneg n)) h6p hM_ge
      have h2 : ((n : ℝ) * (2 : ℝ) ^ n) / ((6 : ℝ) ^ ((n : ℝ) / 4) / 6) =
          6 * (n : ℝ) * (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n := by
        rw [← two_pow_div_six_rpow_eq n]
        have hne : (6 : ℝ) ^ ((n : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hne]
      exact h1.trans h2.le
    have hlenR : (Fs.length : ℝ) ≤
        (((n * n.choose ((n + 1) / 2)) / maxTransversals n ((n + 1) / 2) 3 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hlen
    linarith

/-! ### Minimum Monotone `Σ_3^k` Size and Exact Asymptotic Exponent -/

/-- Minimum top fan-in `Size_3^{+k}(f)` of a monotone `Σ_3^k` circuit computing `f`
(`Introduction/intro.tex:8`). -/
noncomputable def minMonotoneSigma3Size {n : ℕ} (f : BooleanFunction n) (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ Fs : List (CNF (Fin n)),
    IsMonotoneSigma3 k Fs ∧ Sigma3Computes Fs f ∧ Fs.length = m}

/-- Attainment of `minMonotoneSigma3Size` whenever at least one monotone `Σ_3^k` circuit computes
`f`. -/
theorem exists_minMonotoneSigma3Size {n k : ℕ} {f : BooleanFunction n}
    (hne : ∃ Fs : List (CNF (Fin n)), IsMonotoneSigma3 k Fs ∧ Sigma3Computes Fs f) :
    ∃ Fs : List (CNF (Fin n)),
      IsMonotoneSigma3 k Fs ∧ Sigma3Computes Fs f ∧ Fs.length = minMonotoneSigma3Size f k := by
  obtain ⟨Fs₀, hm, hc⟩ := hne
  exact Nat.sInf_mem (s := {m : ℕ | ∃ Fs : List (CNF (Fin n)),
    IsMonotoneSigma3 k Fs ∧ Sigma3Computes Fs f ∧ Fs.length = m}) ⟨Fs₀.length, Fs₀, hm, hc, rfl⟩

/-- Any monotone `Σ_3^k` circuit computing `f` has size at least `minMonotoneSigma3Size f k`. -/
theorem minMonotoneSigma3Size_le {n k : ℕ} {f : BooleanFunction n} {Fs : List (CNF (Fin n))}
    (hmono : IsMonotoneSigma3 k Fs) (hcomp : Sigma3Computes Fs f) :
    minMonotoneSigma3Size f k ≤ Fs.length :=
  Nat.sInf_le ⟨Fs, hmono, hcomp, rfl⟩

/-- Elementary helper: for any `c > 0`, `Real.log (c * n + 1) / n → 0` as `n → ∞`. -/
private theorem tendsto_log_linear_div_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (c * (n : ℝ) + 1) / (n : ℝ)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := (2 * Real.sqrt (c + 1) / ε) ^ 2
  obtain ⟨N, hN⟩ := exists_nat_gt M
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_max_le_right hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hNlt : M < (n : ℝ) := hN.trans_le (by exact_mod_cast le_of_max_le_left hn)
  have harg_ge1 : (1 : ℝ) ≤ c * (n : ℝ) + 1 := by nlinarith
  have harg_le : c * (n : ℝ) + 1 ≤ (c + 1) * (n : ℝ) := by nlinarith
  have hlog_nn : 0 ≤ Real.log (c * (n : ℝ) + 1) := Real.log_nonneg harg_ge1
  have hlog_le : Real.log (c * (n : ℝ) + 1) ≤ 2 * Real.sqrt ((c + 1) * (n : ℝ)) := by
    have h1 : Real.log (c * (n : ℝ) + 1) ≤ Real.log ((c + 1) * (n : ℝ)) :=
      Real.log_le_log (by linarith) harg_le
    have hsqrt_pos : 0 < Real.sqrt ((c + 1) * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.log ((c + 1) * (n : ℝ)) = 2 * Real.log (Real.sqrt ((c + 1) * (n : ℝ))) := by
      calc Real.log ((c + 1) * (n : ℝ))
          = Real.log ((Real.sqrt ((c + 1) * (n : ℝ))) ^ 2) := by rw [Real.sq_sqrt (by positivity)]
        _ = 2 * Real.log (Real.sqrt ((c + 1) * (n : ℝ))) := by rw [Real.log_pow]; norm_num
    have h2 : Real.log (Real.sqrt ((c + 1) * (n : ℝ))) ≤ Real.sqrt ((c + 1) * (n : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos hsqrt_pos
    linarith
  have hsqrt_split : Real.sqrt ((c + 1) * (n : ℝ)) = Real.sqrt (c + 1) * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by positivity) (n : ℝ)
  have hdiv_le : Real.log (c * (n : ℝ) + 1) / (n : ℝ) ≤
      2 * Real.sqrt (c + 1) / Real.sqrt (n : ℝ) := by
    rw [div_le_div_iff₀ hnpos (Real.sqrt_pos.mpr hnpos)]
    have hmul_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnpos.le
    calc Real.log (c * (n : ℝ) + 1) * Real.sqrt (n : ℝ)
        ≤ (2 * Real.sqrt ((c + 1) * (n : ℝ))) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt (c + 1) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [hsqrt_split]; ring
      _ = 2 * Real.sqrt (c + 1) * (n : ℝ) := by rw [hmul_sq]
  have hlt_eps : 2 * Real.sqrt (c + 1) / Real.sqrt (n : ℝ) < ε := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hnpos)]
    have h1 : 2 * Real.sqrt (c + 1) / ε < Real.sqrt (n : ℝ) := by
      have hsq : (2 * Real.sqrt (c + 1) / ε) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hnpos.le]; exact hNlt
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
    rw [div_lt_iff₀ hε] at h1
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hlog_nn hnpos.le)]
  exact hdiv_le.trans_lt hlt_eps

/-- Exact asymptotic logarithmic complexity of `Cslib.threshold n (n / 2)` in monotone `Σ_3^3`
circuits: `log(Size_3^{+3}(Th^n_{⌊n/2⌋})) / n → log(2 / 6^(1/4))`. -/
theorem tendsto_log_minMonotoneSigma3Size_threshold_half :
    Tendsto (fun n : ℕ ↦
        Real.log (minMonotoneSigma3Size (Cslib.threshold n (n / 2)) 3 : ℝ) / (n : ℝ))
      atTop (nhds (Real.log (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)))) := by
  let C : ℝ := 2 / (6 : ℝ) ^ ((1 : ℝ) / 4)
  have hCgt1 : 1 < C := by
    have h := const_two_div_sixthRoot_bounds.1
    dsimp only [C]; linarith
  have hCpos : 0 < C := by linarith
  have hlo : Tendsto (fun n : ℕ ↦ Real.log C - Real.log ((1 : ℝ) * (n : ℝ) + 1) / (n : ℝ))
      atTop (nhds (Real.log C)) := by
    simpa using (tendsto_const_nhds (x := Real.log C)).sub
      (tendsto_log_linear_div_atTop (c := 1) one_pos)
  have hhi : Tendsto (fun n : ℕ ↦ Real.log C + Real.log ((6 : ℝ) * (n : ℝ) + 1) / (n : ℝ))
      atTop (nhds (Real.log C)) := by
    simpa using (tendsto_const_nhds (x := Real.log C)).add
      (tendsto_log_linear_div_atTop (c := 6) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    obtain ⟨Fs_ub, hm_ub, hc_ub, -⟩ := monotoneSigma3_threshold_half_upper_bound n
    obtain ⟨Fs, hm, hc, hlen⟩ := exists_minMonotoneSigma3Size ⟨Fs_ub, hm_ub, hc_ub⟩
    have hlb := monotoneSigma3_threshold_half_lower_bound hm hc
    rw [hlen] at hlb
    have hmin_pos : (0 : ℝ) < (minMonotoneSigma3Size (Cslib.threshold n (n / 2)) 3 : ℝ) :=
      lt_of_lt_of_le (by positivity) hlb
    have hlog := Real.log_le_log (by positivity) hlb
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hnpos.le
    have hrew : ((n : ℝ) * Real.log C - Real.log ((n : ℝ) + 1)) / (n : ℝ) =
        Real.log C - Real.log (1 * (n : ℝ) + 1) / (n : ℝ) := by
      have hne : (n : ℝ) ≠ 0 := hnpos.ne'
      field_simp [hne]
    rwa [hrew] at hdiv
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    obtain ⟨Fs, hm, hc, hub⟩ := monotoneSigma3_threshold_half_upper_bound n
    have hle : (minMonotoneSigma3Size (Cslib.threshold n (n / 2)) 3 : ℝ) ≤ (Fs.length : ℝ) := by
      exact_mod_cast minMonotoneSigma3Size_le hm hc
    obtain ⟨Fs_min, hm_min, hc_min, hlen_min⟩ := exists_minMonotoneSigma3Size ⟨Fs, hm, hc⟩
    have hmin_pos : (0 : ℝ) < (minMonotoneSigma3Size (Cslib.threshold n (n / 2)) 3 : ℝ) := by
      have hlb := monotoneSigma3_threshold_half_lower_bound hm_min hc_min
      rw [hlen_min] at hlb
      exact lt_of_lt_of_le (by positivity) hlb
    have hCn_ge1 : (1 : ℝ) ≤ C ^ n := one_le_pow₀ hCgt1.le
    have hup2 : (minMonotoneSigma3Size (Cslib.threshold n (n / 2)) 3 : ℝ) ≤
        (6 * (n : ℝ) + 1) * C ^ n := by
      have : 6 * (n : ℝ) * C ^ n + 1 ≤ (6 * (n : ℝ) + 1) * C ^ n := by nlinarith
      exact hle.trans (hub.trans this)
    have hlog := Real.log_le_log hmin_pos hup2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hnpos.le
    have hrew : (Real.log (6 * (n : ℝ) + 1) + (n : ℝ) * Real.log C) / (n : ℝ) =
        Real.log C + Real.log (6 * (n : ℝ) + 1) / (n : ℝ) := by
      have hne : (n : ℝ) ≠ 0 := hnpos.ne'
      field_simp [hne]; ring
    rwa [hrew] at hdiv

/-- Exact asymptotic logarithmic complexity of `Cslib.majority n` in monotone `Σ_3^3` circuits
(`Introduction/intro.tex:41`): `log(Size_3^{+3}(Maj_n)) / n → log(2 / 6^(1/4))`. -/
theorem tendsto_log_minMonotoneSigma3Size_majority :
    Tendsto (fun n : ℕ ↦ Real.log (minMonotoneSigma3Size (Cslib.majority n) 3 : ℝ) / (n : ℝ))
      atTop (nhds (Real.log (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)))) := by
  let C : ℝ := 2 / (6 : ℝ) ^ ((1 : ℝ) / 4)
  have hCgt1 : 1 < C := by
    have h := const_two_div_sixthRoot_bounds.1
    dsimp only [C]; linarith
  have hCpos : 0 < C := by linarith
  have hlo : Tendsto (fun n : ℕ ↦ Real.log C - Real.log ((2 : ℝ) * (n : ℝ) + 2) / (n : ℝ))
      atTop (nhds (Real.log C)) := by
    have h2 : Tendsto (fun n : ℕ ↦ Real.log ((2 : ℝ) * (n : ℝ) + 2) / (n : ℝ)) atTop (nhds 0) := by
      have hle_t : Tendsto (fun n : ℕ ↦ Real.log ((4 : ℝ) * (n : ℝ) + 1) / (n : ℝ))
          atTop (nhds 0) := tendsto_log_linear_div_atTop (c := 4) (by norm_num)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hle_t ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        exact div_nonneg (Real.log_nonneg (by linarith)) hnpos.le
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) (by linarith))
          (by linarith)
    simpa using (tendsto_const_nhds (x := Real.log C)).sub h2
  have hhi : Tendsto (fun n : ℕ ↦ Real.log C + Real.log ((6 : ℝ) * (n : ℝ) + 1) / (n : ℝ))
      atTop (nhds (Real.log C)) := by
    simpa using (tendsto_const_nhds (x := Real.log C)).add
      (tendsto_log_linear_div_atTop (c := 6) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    obtain ⟨Fs_ub, hm_ub, hc_ub, -⟩ := monotoneSigma3_majority_upper_bound n
    obtain ⟨Fs, hm, hc, hlen⟩ := exists_minMonotoneSigma3Size ⟨Fs_ub, hm_ub, hc_ub⟩
    have hlb := monotoneSigma3_majority_lower_bound hm hc
    rw [hlen] at hlb
    have hlog := Real.log_le_log (by positivity) hlb
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hnpos.le
    have hrew : ((n : ℝ) * Real.log C - Real.log (2 * ((n : ℝ) + 1))) / (n : ℝ) =
        Real.log C - Real.log (2 * (n : ℝ) + 2) / (n : ℝ) := by
      have hne : (n : ℝ) ≠ 0 := hnpos.ne'
      have h2 : 2 * ((n : ℝ) + 1) = 2 * (n : ℝ) + 2 := by ring
      rw [h2]; field_simp [hne]
    rwa [hrew] at hdiv
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    obtain ⟨Fs, hm, hc, hub⟩ := monotoneSigma3_majority_upper_bound n
    have hle : (minMonotoneSigma3Size (Cslib.majority n) 3 : ℝ) ≤ (Fs.length : ℝ) := by
      exact_mod_cast minMonotoneSigma3Size_le hm hc
    obtain ⟨Fs_min, hm_min, hc_min, hlen_min⟩ := exists_minMonotoneSigma3Size ⟨Fs, hm, hc⟩
    have hmin_pos : (0 : ℝ) < (minMonotoneSigma3Size (Cslib.majority n) 3 : ℝ) := by
      have hlb := monotoneSigma3_majority_lower_bound hm_min hc_min
      rw [hlen_min] at hlb
      exact lt_of_lt_of_le (by positivity) hlb
    have hCn_ge1 : (1 : ℝ) ≤ C ^ n := one_le_pow₀ hCgt1.le
    have hup2 : (minMonotoneSigma3Size (Cslib.majority n) 3 : ℝ) ≤
        (6 * (n : ℝ) + 1) * C ^ n := by
      have : 6 * (n : ℝ) * C ^ n + 1 ≤ (6 * (n : ℝ) + 1) * C ^ n := by nlinarith
      exact hle.trans (hub.trans this)
    have hlog := Real.log_le_log hmin_pos hup2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hnpos.le
    have hrew : (Real.log (6 * (n : ℝ) + 1) + (n : ℝ) * Real.log C) / (n : ℝ) =
        Real.log C + Real.log (6 * (n : ℝ) + 1) / (n : ℝ) := by
      have hne : (n : ℝ) ≠ 0 := hnpos.ne'
      field_simp [hne]; ring
    rwa [hrew] at hdiv

/-! ### Headline Main Theorem (`Introduction/intro.tex:39-42`) -/

/-- **Main Theorem (`thm:main`, `Introduction/intro.tex:39-42`)**:
1. The deterministic `TimeM`-instrumented algorithm `enumMonotone3CNFList` solves
   `Enum^+(3, ⌊n/2⌋)` exactly without duplicates in time at most `9 * (n + 1)^5 * 6^(n / 4)`.
2. Every monotone `Σ_3^3` circuit computing `Cslib.majority n` has size at least
   `(2 / 6^(1/4))^n / (2 * (n + 1))`, matching the constructive upper bound
   `6 * n * (2 / 6^(1/4))^n + 1`, and the logarithmic growth rate
   `log(Size_3^{+3}(Maj_n)) / n` converges to `log(2 / 6^(1/4))`.
3. `1.277 < 2 / 6^(1/4) < 1.278`. -/
theorem thm_main :
    (∀ {n : ℕ} {φ : CNF (Fin n)}, IsMonotoneCNF φ → IsKCNFList 3 φ →
      (∀ y : BitString n, BitString.weight y < n / 2 → φ.eval y = false) →
      (∀ x : BitString n,
        x ∈ (enumMonotone3CNFList φ (n / 2)).ret ↔ φ.eval x = true ∧ BitString.weight x = n / 2) ∧
      (enumMonotone3CNFList φ (n / 2)).ret.Nodup ∧
      (enumMonotone3CNFList φ (n / 2)).ret.length ≤ (enumMonotone3CNFList φ (n / 2)).time ∧
      ((enumMonotone3CNFList φ (n / 2)).time : ℝ) ≤
        9 * ((n + 1 : ℝ) ^ 5) * (6 : ℝ) ^ ((n : ℝ) / 4)) ∧
    (∀ {n : ℕ} {Fs : List (CNF (Fin n))}, IsMonotoneSigma3 3 Fs →
      Sigma3Computes Fs (Cslib.majority n) →
      (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n / (2 * ((n : ℝ) + 1)) ≤ (Fs.length : ℝ)) ∧
    (∀ n : ℕ, ∃ Fs : List (CNF (Fin n)), IsMonotoneSigma3 3 Fs ∧
      Sigma3Computes Fs (Cslib.majority n) ∧
      (Fs.length : ℝ) ≤ 6 * (n : ℝ) * (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)) ^ n + 1) ∧
    Tendsto (fun n : ℕ ↦ Real.log (minMonotoneSigma3Size (Cslib.majority n) 3 : ℝ) / (n : ℝ))
      atTop (nhds (Real.log (2 / (6 : ℝ) ^ ((1 : ℝ) / 4)))) ∧
    ((1277 : ℝ) / 1000 < 2 / (6 : ℝ) ^ ((1 : ℝ) / 4) ∧
      2 / (6 : ℝ) ^ ((1 : ℝ) / 4) < (1278 : ℝ) / 1000) := by
  refine ⟨?_, ?_, ?_, tendsto_log_minMonotoneSigma3Size_majority, const_two_div_sixthRoot_bounds⟩
  · intro n φ hmono hk hrej
    exact ⟨mem_enumMonotone3CNFList_iff hmono hk hrej,
      enumMonotone3CNFList_nodup hmono hk hrej,
      enumMonotone3CNFList_length_le_time hmono hk hrej,
      enumMonotone3CNFList_half_time_le hmono hk hrej⟩
  · intro n Fs hmono hcomp
    exact monotoneSigma3_majority_lower_bound hmono hcomp
  · exact monotoneSigma3_majority_upper_bound

/-! ### Unconditional Non-Degenerate Joint Witnesses -/

/-- Non-degenerate joint witness at `n = 6, t = 3, s = 3`: the Turán-type 3-uniform CNF `turan63`
simultaneously inhabits `IsKCNF 3`, `IsThreshold 3`, `InFamily .zero`, `IsExtremal 3 3`, and
attains exact equality `θ_3(turan63) = 14 = phiBound .zero 3 3 = maxTransversals 6 3 3`. -/
theorem witness_turan63_exact :
    turan63.vars.card = 6 ∧
    turan63.IsKCNF 3 ∧
    turan63.IsThreshold 3 ∧
    turan63.InFamily .zero ∧
    turan63.IsExtremal 3 3 ∧
    (turan63.numTransversals 3 : ℚ) = phiBound .zero 3 3 ∧
    maxTransversals 6 3 3 = 14 := by
  have hp := turan63_properties
  have he := turan63_isExtremal
  refine ⟨hp.1, hp.2.2.1.isKCNF, hp.2.2.2.1, inFamily_zero _, he.1, ?_, he.2⟩
  rw [hp.2.2.2.2.2, phiBound_of_odd .zero (by decide)]
  norm_num

/-- Non-degenerate joint witness at `n = 8, t = 4, s = 4`: two disjoint `K_4^3` blocks attain exact
equality `maxTransversals 8 4 3 = 36 = 6 ^ (8 / 4)`. -/
theorem witness_blocksOfFour_eight_exact :
    maxTransversals 8 4 3 = 36 ∧
    (maxTransversals 8 4 3 : ℝ) = (6 : ℝ) ^ ((8 : ℝ) / 4) := by
  have hge : 36 ≤ maxTransversals 8 4 3 := by
    have h := six_pow_div_four_le_maxTransversals (n := 8) (t := 4) (by omega) (by omega)
    simpa using h
  have hleR : (maxTransversals 8 4 3 : ℝ) ≤ (6 : ℝ) ^ ((8 : ℝ) / 4) :=
    cor_maxTransversals_half 8
  have h6eq : (6 : ℝ) ^ ((8 : ℝ) / 4) = 36 := by
    have h2 : ((8 : ℝ) / 4) = (2 : ℕ) := by norm_num
    rw [h2, Real.rpow_natCast]; norm_num
  rw [h6eq] at hleR
  have hle : maxTransversals 8 4 3 ≤ 36 := by exact_mod_cast hleR
  have heq : maxTransversals 8 4 3 = 36 := by omega
  exact ⟨heq, by rw [heq, h6eq]; norm_num⟩

end Papers.arxiv_2601_04072
