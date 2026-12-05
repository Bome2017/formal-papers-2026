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
public import Papers.arxiv_2601_04072.UpperBoundPhi01
public import Papers.arxiv_2601_04072.UpperBoundPhi2d
public import Papers.arxiv_2601_04072.UpperBoundPhi2o
public import Papers.arxiv_2601_04072.UpperBoundPhi3
public import Papers.arxiv_2601_04072.UpperBoundPhi4
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous Upper Bounds `Φ_i(s, t)`, `Θ(n, ⌊n/2⌋, 3) ≤ 6^{n/4}`, and Deterministic Enumerator

This module combines the six type-specific branching/promotion selectors into a unified selector
`selectAction`, completes the simultaneous induction proving Theorem `thm:upperbounds`
(`UpperBounds/upperbounds.tex:22-167`) and Corollary `Θ(n, ⌊n/2⌋, 3) ≤ 6^{n/4}`
(`UpperBounds/upperbounds.tex:171-173`), and constructs the `TimeM`-instrumented deterministic
local enumeration algorithm `enumMonotone3CNF` for monotone 3-CNFs together with exactness,
duplicate-freedom, output-size accounting, and `poly(n) · Φ_i(3t - n, t)` running-time proofs.

## Main definitions

- `selectAction`: unified computable branching/promotion selector for all six formula types.
- `enumMonotone3CNF`: `TimeM`-instrumented deterministic enumerator of all `t`-transversals of a
  `t`-threshold monotone 3-CNF `F`.
- `enumMonotone3CNFList`: propositional `CNF (Fin n)` wrapper enumerating weight-`t` satisfying
  assignments of a monotone 3-CNF.

## Main results

- `selectAction_spec`: unified `BranchActionSpec` soundness certificate.
- `numTransversals_le_phiBound`: `θ_t(F) ≤ phiBound i (3t - n) t` for every `t`-threshold
  monotone 3-CNF in family `i`.
- `thm_upperbounds`: `(phiMax i s t : ℚ) ≤ phiBound i s t` for all `i`, `t`, and `s ≤ 3t`.
- `cor_maxTransversals_half`: `(maxTransversals n (n / 2) 3 : ℝ) ≤ 6 ^ (n / 4)`.
- `cor_maxTransversals_majority`: `(maxTransversals n ((n + 1) / 2) 3 : ℝ) ≤ 2 * 6 ^ (n / 4)`.
- `mem_enumMonotone3CNF_iff`, `enumMonotone3CNF_nodup`, `enumMonotone3CNF_length_le_time`,
  `enumMonotone3CNF_time_le`: full correctness and polynomial-overhead running-time theorems.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF Cslib Cslib.Logic.PL Cslib.Algorithms.Lean

variable {α : Type*}

/-! ### Unified Selector and Simultaneous Induction (`UpperBounds/upperbounds.tex`) -/

/-- Unified computable branching/promotion selector across all six formula types
`i ∈ {0, 1, 2o, 2d, 3, 4}`. -/
def selectAction [LinearOrder α] (F : MonotoneCNF α) (i : FormulaType) (t : ℕ) : BranchAction α :=
  match i with
  | .zero  => selectActionPhi0 F
  | .one   => selectActionPhi1 F
  | .twoO  => selectActionPhi2o F ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0)
  | .twoD  => selectActionPhi2d F
  | .three => selectActionPhi3 F t
  | .four  => selectActionPhi4 F t

/-- Soundness of `selectAction` on any cleaned nonempty `t`-threshold monotone 3-CNF in family
`i`. -/
theorem selectAction_spec [LinearOrder α] {F : MonotoneCNF α} {i : FormulaType} {t : ℕ}
    (hclean : F.IsClean3) (hne : F.clauses.Nonempty) (ht : F.IsThreshold t) (hfam : F.InFamily i) :
    BranchActionSpec F i t (selectAction F i t) := by
  cases i with
  | zero => exact selectActionPhi0_spec hclean hne ht
  | one => exact selectActionPhi1_spec hclean ht hfam
  | twoO => exact selectActionPhi2o_spec hclean ht hfam
  | twoD => exact selectActionPhi2d_spec hclean ht hfam
  | three => exact selectActionPhi3_spec hclean ht hfam
  | four => exact selectActionPhi4_spec (isClean3_iff.mp hclean).1 hfam

/-- Every `FormulaType` has rank at most `2`. -/
private theorem rank_le_two (i : FormulaType) : i.rank ≤ 2 := by
  cases i <;> decide

/-- A formula with no clauses belongs to family `i` only when `i = .zero`. -/
private theorem eq_zero_of_clauses_empty [DecidableEq α] {F : MonotoneCNF α} {i : FormulaType}
    (hemp : F.clauses = ∅) (hfam : F.InFamily i) : i = .zero := by
  cases i with
  | zero => rfl
  | one =>
    rw [inFamily_one_iff, hasType_one_iff] at hfam
    obtain ⟨C, hC⟩ := card_pos.mp hfam
    have hCF := (mem_twoClauses.mp hC).1
    simp [hemp] at hCF
  | twoO =>
    obtain ⟨hT, -⟩ := inFamily_twoO_iff.mp hfam
    obtain ⟨a, b, -, -, -, -, habF, -⟩ := hasType_twoO_iff.mp hT
    simp [hemp] at habF
  | twoD =>
    obtain ⟨hT, -⟩ := inFamily_twoD_iff.mp hfam
    obtain ⟨a, b, -, -, -, -, -, -, -, -, habF, -⟩ := hasType_twoD_iff.mp hT
    simp [hemp] at habF
  | three =>
    obtain ⟨hT, -⟩ := inFamily_three_iff.mp hfam
    obtain ⟨C₁, hC₁, -⟩ := hasType_three_iff.mp hT
    have hCF := (mem_twoClauses.mp hC₁).1
    simp [hemp] at hCF
  | four =>
    obtain ⟨hT, -⟩ := inFamily_four_iff.mp hfam
    have h4 := hasType_four_iff.mp hT
    obtain ⟨C, hC⟩ := card_pos.mp (by omega : 0 < F.twoClauses.card)
    have hCF := (mem_twoClauses.mp hC).1
    simp [hemp] at hCF

/-- Covering union bound: if every element of `S` matches some branch in `bs`, then `S.card` is at
most the sum of branch-filtered cardinalities. -/
private theorem card_le_sum_filter_branches [DecidableEq α] {S : Finset (Finset α)}
    {bs : List (Branch α)}
    (hcov : ∀ γ ∈ S, ∃ b ∈ bs, b.pos ⊆ γ ∧ Disjoint b.neg γ) :
    S.card ≤ (bs.map fun b ↦ (S.filter fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ).card).sum := by
  induction bs generalizing S with
  | nil =>
    have hSe : S = ∅ := by
      ext γ; simp only [notMem_empty, iff_false]
      intro hγ; obtain ⟨_, hm, _⟩ := hcov γ hγ; exact List.not_mem_nil hm
    simp [hSe]
  | cons b rest ih =>
    let S₁ := S.filter fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ
    let S₂ := S.filter fun γ ↦ ¬ (b.pos ⊆ γ ∧ Disjoint b.neg γ)
    have hsplit : S₁.card + S₂.card = S.card :=
      card_filter_add_card_filter_not (s := S) (p := fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ)
    have hih := ih (S := S₂) fun γ hγ ↦ by
      obtain ⟨hγS, hnot⟩ := mem_filter.mp hγ
      obtain ⟨b', hb', hmatch⟩ := hcov γ hγS
      rcases List.mem_cons.mp hb' with rfl | hrest
      · exact (hnot hmatch).elim
      · exact ⟨b', hrest, hmatch⟩
    have hmono : ∀ l : List (Branch α),
        (l.map fun b' ↦ (S₂.filter fun γ ↦ b'.pos ⊆ γ ∧ Disjoint b'.neg γ).card).sum ≤
        (l.map fun b' ↦ (S.filter fun γ ↦ b'.pos ⊆ γ ∧ Disjoint b'.neg γ).card).sum := by
      intro l
      induction l with
      | nil => simp
      | cons b' tl ihtl =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add
          (card_le_card (filter_subset_filter _ (filter_subset _ S))) ihtl
    have hle := hih.trans (hmono rest)
    simp only [List.map_cons, List.sum_cons]
    dsimp only [S₁] at hsplit
    omega

/-- Main inductive upper bound: every `t`-threshold monotone 3-CNF `F` in family `i` has at most
`phiBound i (3t - n) t` `t`-transversals. -/
theorem numTransversals_le_phiBound [LinearOrder α] (F : MonotoneCNF α) (i : FormulaType)
    (t : ℕ) (hk : F.IsKCNF 3) (ht : F.IsThreshold t) (hfam : F.InFamily i) :
    (F.numTransversals t : ℚ) ≤ phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
  suffices h : ∀ k : ℕ, ∀ (F : MonotoneCNF α) (i : FormulaType) (t : ℕ),
      3 * F.vars.card + i.rank = k → F.IsKCNF 3 → F.IsThreshold t →
      ((∃ C ∈ F.clauses, C.card ≤ 1) ∨ F.InFamily i) →
      (F.numTransversals t : ℚ) ≤ phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) by
    exact h (3 * F.vars.card + i.rank) F i t rfl hk ht (Or.inr hfam)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro F i t hkeq hk ht hsf
    by_cases hsmall : ∃ C ∈ F.clauses, C.card ≤ 1
    · obtain ⟨C, hC, hle1⟩ := hsmall
      have hc01 : C.card = 0 ∨ C.card = 1 := by omega
      rcases hc01 with hc0 | hc1
      · rw [numTransversals_eq_zero_of_empty_mem (card_eq_zero.mp hc0 ▸ hC) t]
        exact (phiBound_pos i _ _).le
      · obtain ⟨x, rfl⟩ := card_eq_one.mp hc1
        cases t with
        | zero =>
          rw [numTransversals_zero_of_clauses_nonempty ⟨{x}, hC⟩]
          exact (phiBound_pos i _ _).le
        | succ t' =>
          have hxV : x ∈ F.vars := F.clauses_subset {x} hC (mem_singleton_self x)
          have hxsub : ({x} : Finset α) ⊆ F.vars := singleton_subset_iff.mpr hxV
          have hall : F.transversals (t' + 1) = (F.transversals (t' + 1)).filter
              (fun γ ↦ ({x} : Finset α) ⊆ γ ∧ Disjoint ∅ γ) := by
            ext γ
            simp only [mem_filter, singleton_subset_iff, disjoint_empty_left, and_true,
              iff_self_and]
            intro hγ
            obtain ⟨y, hyγ, hyx⟩ := (mem_transversals.mp hγ).1.hits hC
            rwa [mem_singleton.mp hyx] at hyγ
          have hnum : F.numTransversals (t' + 1) = (F.restrict {x} ∅).numTransversals t' := by
            rw [numTransversals_eq_card_transversals, hall,
              card_transversals_filter_restrict hxsub (disjoint_empty_right {x}) (by simp)]
            simp
          have hvc : (F.restrict {x} ∅).vars.card = F.vars.card - 1 := by
            rw [restrict_vars, union_empty, card_sdiff_of_subset hxsub, card_singleton]
          have hvpos : 1 ≤ F.vars.card := card_pos.mpr ⟨x, hxV⟩
          have hlt_k : 3 * (F.restrict {x} ∅).vars.card + (FormulaType.zero).rank < k := by
            have := rank_le_two .zero; omega
          have hk' : (F.restrict {x} ∅).IsKCNF 3 := restrict_isKCNF hk {x} ∅
          have ht' : (F.restrict {x} ∅).IsThreshold t' := by
            simpa using restrict_isThreshold ht (T₁ := {x}) (T₀ := ∅) hxsub
          rw [hnum]
          have hchild := ih (3 * (F.restrict {x} ∅).vars.card + (FormulaType.zero).rank) hlt_k
            (F.restrict {x} ∅) .zero t' rfl hk' ht' (Or.inr (inFamily_zero _))
          have h1 : 3 * (t' : ℤ) - ((F.restrict {x} ∅).vars.card : ℤ) =
              (3 * ((t' + 1 : ℕ) : ℤ) - (F.vars.card : ℤ)) - 2 := by rw [hvc]; omega
          have h2 : (t' : ℤ) = ((t' + 1 : ℕ) : ℤ) - 1 := by omega
          rw [h1, h2] at hchild
          exact hchild.trans (phiBound_one_clause_le i _ _)
    · push Not at hsmall
      have hge2 : ∀ C ∈ F.clauses, 2 ≤ C.card := fun C hC ↦ hsmall C hC
      have hfam : F.InFamily i := by
        rcases hsf with ⟨C, hC, hle1⟩ | hf
        · have := hge2 C hC; omega
        · exact hf
      let F' := F.minClauses
      have hvars' : F'.vars = F.vars := minClauses_vars F
      have hnum' : F'.numTransversals t = F.numTransversals t := minClauses_numTransversals F t
      have ht' : F'.IsThreshold t := (minClauses_isThreshold_iff F t).mpr ht
      have hfam' : F'.InFamily i := hfam.minClauses hge2
      have hclean : F'.IsClean3 := F.minClauses_isClean3 hk hge2
      rw [← hnum', ← hvars']
      by_cases hne : F'.clauses.Nonempty
      · have hact := selectAction_spec hclean hne ht' hfam'
        cases hs : selectAction F' i t with
        | promote j =>
          rw [hs, branchActionSpec_promote_iff] at hact
          obtain ⟨hrank, hfamj, hble⟩ := hact
          have hlt : 3 * F'.vars.card + j.rank < k := by rw [hvars']; omega
          exact (ih (3 * F'.vars.card + j.rank) hlt F' j t rfl
            (isClean3_iff.mp hclean).1 ht' (Or.inr hfamj)).trans hble
        | branch bs =>
          rw [hs, branchActionSpec_branch_iff] at hact
          have hcov_card : (F'.numTransversals t : ℚ) ≤
              (bs.map fun b ↦ (((F'.transversals t).filter
                fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ).card : ℚ)).sum := by
            have hnat := card_le_sum_filter_branches hact.covers
            rw [← numTransversals_eq_card_transversals] at hnat
            have hcast : ∀ l : List (Branch α), (((l.map fun b ↦ ((F'.transversals t).filter
                fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ).card).sum : ℕ) : ℚ) =
                (l.map fun b ↦ (((F'.transversals t).filter
                  fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ).card : ℚ)).sum := by
              intro l
              induction l with
              | nil => simp
              | cons b tl ihtl => simp [ihtl]
            rw [← hcast bs]
            exact_mod_cast hnat
          have hterm_le : ∀ b ∈ bs,
              (((F'.transversals t).filter fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ).card : ℚ) ≤
                phiBound b.childType ((3 * (t : ℤ) - (F'.vars.card : ℤ)) + b.ds)
                  ((t : ℤ) + b.dt) := by
            intro b hb
            obtain ⟨hposV, hnegV, hdisj, hprog, hsf_b⟩ := validBranch_iff.mp (hact.valid b hb)
            by_cases hle : b.pos.card ≤ t
            · rw [card_transversals_filter_restrict hposV hdisj hle]
              have hsubV : b.pos ∪ b.neg ⊆ F'.vars := union_subset hposV hnegV
              have hcardle : b.pos.card + b.neg.card ≤ F'.vars.card := by
                rw [← card_union_of_disjoint hdisj]; exact card_le_card hsubV
              have hvc : (F'.restrict b.pos b.neg).vars.card =
                  F'.vars.card - (b.pos.card + b.neg.card) := by
                rw [restrict_vars, card_sdiff_of_subset hsubV, card_union_of_disjoint hdisj]
              have hlt_k : 3 * (F'.restrict b.pos b.neg).vars.card + b.childType.rank < k := by
                have := rank_le_two b.childType; rw [hvars'] at hvc hcardle; omega
              have hk_b := restrict_isKCNF (isClean3_iff.mp hclean).1 b.pos b.neg
              have ht_b := restrict_isThreshold ht' (T₀ := b.neg) hposV
              have hchild := ih (3 * (F'.restrict b.pos b.neg).vars.card + b.childType.rank) hlt_k
                (F'.restrict b.pos b.neg) b.childType (t - b.pos.card) rfl hk_b ht_b hsf_b
              have heqs : 3 * ((t - b.pos.card : ℕ) : ℤ) -
                    ((F'.restrict b.pos b.neg).vars.card : ℤ) =
                  (3 * (t : ℤ) - (F'.vars.card : ℤ)) + b.ds := by
                have hds := Branch.ds_add_two_pos b; rw [hvc]; omega
              have heqt : ((t - b.pos.card : ℕ) : ℤ) = (t : ℤ) + b.dt := by
                have hdt := Branch.dt_add_pos b; omega
              rwa [heqs, heqt] at hchild
            · have hemp_f : ((F'.transversals t).filter
                  fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ) = ∅ := by
                rw [eq_empty_iff_forall_notMem]
                intro γ hγ
                obtain ⟨hγt, hsub, -⟩ := mem_filter.mp hγ
                have hcle := card_le_card hsub
                rw [(mem_transversals.mp hγt).2] at hcle
                omega
              rw [hemp_f, card_empty, Nat.cast_zero]
              exact (phiBound_pos _ _ _).le
          have hsum_le : ∀ l : List (Branch α),
              (∀ b ∈ l, (((F'.transversals t).filter
                  fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ).card : ℚ) ≤
                phiBound b.childType ((3 * (t : ℤ) - (F'.vars.card : ℤ)) + b.ds)
                  ((t : ℤ) + b.dt)) →
              (l.map fun b ↦ (((F'.transversals t).filter
                  fun γ ↦ b.pos ⊆ γ ∧ Disjoint b.neg γ).card : ℚ)).sum ≤
              (l.map fun b ↦ phiBound b.childType ((3 * (t : ℤ) - (F'.vars.card : ℤ)) + b.ds)
                  ((t : ℤ) + b.dt)).sum := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons b tl ihtl =>
              intro h
              simp only [List.map_cons, List.sum_cons]
              exact add_le_add (h b List.mem_cons_self)
                (ihtl fun b' hb' ↦ h b' (List.mem_cons_of_mem _ hb'))
          have hpot : (bs.map fun b ↦ phiBound b.childType
                ((3 * (t : ℤ) - (F'.vars.card : ℤ)) + b.ds) ((t : ℤ) + b.dt)).sum ≤
              phiBound i (3 * (t : ℤ) - (F'.vars.card : ℤ)) (t : ℤ) := by
            have hr := sum_phiBound_le_of_sum_phiRatio_le
              (bs.map fun b ↦ (b.childType, b.ds, b.dt)) i
              (3 * (t : ℤ) - (F'.vars.card : ℤ)) (t : ℤ)
              (by simpa [List.map_map, Function.comp_def] using hact.ratio_le)
            simpa [List.map_map, Function.comp_def] using hr
          exact (hcov_card.trans (hsum_le bs hterm_le)).trans hpot
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hi0 : i = .zero := eq_zero_of_clauses_empty hne hfam'
        subst hi0
        cases t with
        | zero =>
          rw [numTransversals_zero_of_clauses_empty hne]
          simpa using one_le_phiBound_zero_base F'.vars.card
        | succ t' =>
          have h0tr : F'.IsTransversal ∅ := by
            rw [isTransversal_iff]; exact ⟨empty_subset _, fun C hC ↦ by simp [hne] at hC⟩
          have hle := ht'.le_card h0tr
          simp at hle

/-- **Theorem (`UpperBounds/upperbounds.tex:22-167`)**: For every formula type
`i ∈ {0, 1, 2o, 2d, 3, 4}`, every threshold `t : ℕ`, and every deficit `s : ℤ` with `s ≤ 3t`
(so `n = 3t - s ≥ 0`), `Φ_i(s, t) ≤ phiBound i s t`. -/
theorem thm_upperbounds (i : FormulaType) (s : ℤ) (t : ℕ) (hs : s ≤ 3 * (t : ℤ)) :
    (phiMax i s t : ℚ) ≤ phiBound i s (t : ℤ) := by
  let n := (3 * (t : ℤ) - s).toNat
  let S : Set ℕ := {m : ℕ | ∃ F : MonotoneCNF (Fin n),
    F.vars = Finset.univ ∧ F.IsKCNF 3 ∧ F.IsThreshold t ∧ F.InFamily i ∧
      F.numTransversals t = m}
  have hphi : phiMax i s t = sSup S := phiMax_eq_sSup i s t
  rw [hphi]
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := by
      refine ⟨n.choose t, ?_⟩
      rintro m ⟨F, hvars, -, -, -, rfl⟩
      have hle := F.numTransversals_le_choose t
      simpa [hvars] using hle
    obtain ⟨F, hvars, hk, ht, hfam, hnum⟩ := Nat.sSup_mem hne hbdd
    rw [← hnum]
    have hvc : F.vars.card = n := by rw [hvars, card_fin]
    have hseq : 3 * (t : ℤ) - (F.vars.card : ℤ) = s := by
      rw [hvc]; dsimp only [n]; omega
    simpa [hseq] using numTransversals_le_phiBound F i t hk ht hfam
  · have h0 : sSup S = 0 := by simp [Set.not_nonempty_iff_eq_empty.mp hne]
    rw [h0, Nat.cast_zero]
    exact (phiBound_pos i s (t : ℤ)).le

/-! ### Corollaries for `t = ⌊n/2⌋` and `t = ⌈n/2⌉` (`UpperBounds/upperbounds.tex:171-173`) -/

/-- Exact real-valued simplification of `phiBound .zero (3 * (n / 2) - n) (n / 2) ≤ 6^(n/4)` across
all four residue classes modulo `4`. -/
theorem phiBound_zero_half_le (n : ℕ) :
    (phiBound .zero (3 * ((n / 2 : ℕ) : ℤ) - (n : ℤ)) ((n / 2 : ℕ) : ℤ) : ℝ) ≤
      (6 : ℝ) ^ ((n : ℝ) / 4) := by
  let q := n / 4
  let r := n % 4
  have hqr : n = 4 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have h6q_pos : (0 : ℝ) ≤ (6 : ℝ) ^ q := by positivity
  have h6split : (6 : ℝ) ^ ((n : ℝ) / 4) = (6 : ℝ) ^ q * (6 : ℝ) ^ ((r : ℝ) / 4) := by
    have hnR : (n : ℝ) / 4 = (q : ℝ) + (r : ℝ) / 4 := by
      have : (n : ℝ) = 4 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr
      linarith
    rw [hnR, Real.rpow_add (by norm_num : (0 : ℝ) < 6), Real.rpow_natCast]
  have hbase_eq : ((2 : ℝ) / 3) ^ q * (3 : ℝ) ^ (2 * q) = (6 : ℝ) ^ q := by
    rw [pow_mul]
    have h9 : ((3 : ℝ) ^ 2) = 9 := by norm_num
    rw [h9, ← mul_pow]
    norm_num
  rw [h6split]
  rcases hr with hr0 | hr1 | hr2 | hr3
  · have ht : n / 2 = 2 * q := by omega
    have hs : 3 * ((n / 2 : ℕ) : ℤ) - (n : ℤ) = 2 * (q : ℤ) := by omega
    have hmod : (2 * (q : ℤ)) % 2 = 0 := by omega
    have hdiv : (2 * (q : ℤ)) / 2 = (q : ℤ) := by omega
    rw [hs, ht, hr0, phiBound_of_even .zero hmod]
    simp only [phiCoeff_zero_true, hdiv, zpow_natCast, one_mul,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Nat.cast_zero, zero_div,
      Real.rpow_zero, mul_one]
    exact hbase_eq.le
  · have ht : n / 2 = 2 * q := by omega
    have hs : 3 * ((n / 2 : ℕ) : ℤ) - (n : ℤ) = 2 * (q : ℤ) - 1 := by omega
    have hmod : (2 * (q : ℤ) - 1) % 2 = 1 := by omega
    have hdiv : (2 * (q : ℤ) - 1) / 2 = (q : ℤ) - 1 := by omega
    rw [hs, ht, hr1, phiBound_of_odd .zero hmod]
    simp only [phiCoeff_zero_false, hdiv, zpow_natCast, Rat.cast_mul, Rat.cast_zpow,
      Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Nat.cast_one]
    have hz : ((2 : ℝ) / 3) ^ ((q : ℤ) - 1) = ((2 : ℝ) / 3) ^ q * (3 / 2) := by
      rw [zpow_sub₀ (by norm_num : ((2 : ℝ) / 3) ≠ 0), zpow_natCast, zpow_one]
      ring
    rw [hz]
    have hlhs : (7 : ℝ) / 9 * (((2 : ℝ) / 3) ^ q * (3 / 2)) * (3 : ℝ) ^ (2 * q) =
        (6 : ℝ) ^ q * (7 / 6) := by
      calc (7 : ℝ) / 9 * (((2 : ℝ) / 3) ^ q * (3 / 2)) * (3 : ℝ) ^ (2 * q)
          = (((2 : ℝ) / 3) ^ q * (3 : ℝ) ^ (2 * q)) * (7 / 6) := by ring
        _ = (6 : ℝ) ^ q * (7 / 6) := by rw [hbase_eq]
    rw [hlhs]
    refine mul_le_mul_of_nonneg_left ?_ h6q_pos
    have h4 : ((7 : ℝ) / 6) ^ (4 : ℕ) ≤ ((6 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((6 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) h4
  · have ht : n / 2 = 2 * q + 1 := by omega
    have hs : 3 * ((n / 2 : ℕ) : ℤ) - (n : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hmod : (2 * (q : ℤ) + 1) % 2 = 1 := by omega
    have hdiv : (2 * (q : ℤ) + 1) / 2 = (q : ℤ) := by omega
    rw [hs, ht, hr2, phiBound_of_odd .zero hmod]
    simp only [phiCoeff_zero_false, hdiv, zpow_natCast, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_div, Rat.cast_ofNat]
    have hlhs : (7 : ℝ) / 9 * ((2 : ℝ) / 3) ^ q * (3 : ℝ) ^ (2 * q + 1) =
        (6 : ℝ) ^ q * (7 / 3) := by
      rw [pow_succ]
      calc (7 : ℝ) / 9 * ((2 : ℝ) / 3) ^ q * ((3 : ℝ) ^ (2 * q) * 3)
          = (((2 : ℝ) / 3) ^ q * (3 : ℝ) ^ (2 * q)) * (7 / 3) := by ring
        _ = (6 : ℝ) ^ q * (7 / 3) := by rw [hbase_eq]
    rw [hlhs]
    refine mul_le_mul_of_nonneg_left ?_ h6q_pos
    have h2 : ((7 : ℝ) / 3) ^ (2 : ℕ) ≤ ((6 : ℝ) ^ (((2 : ℕ) : ℝ) / 4)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((6 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) h2
  · have ht : n / 2 = 2 * q + 1 := by omega
    have hs : 3 * ((n / 2 : ℕ) : ℤ) - (n : ℤ) = 2 * (q : ℤ) := by omega
    have hmod : (2 * (q : ℤ)) % 2 = 0 := by omega
    have hdiv : (2 * (q : ℤ)) / 2 = (q : ℤ) := by omega
    rw [hs, ht, hr3, phiBound_of_even .zero hmod]
    simp only [phiCoeff_zero_true, hdiv, zpow_natCast, one_mul,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat]
    have hlhs : ((2 : ℝ) / 3) ^ q * (3 : ℝ) ^ (2 * q + 1) = (6 : ℝ) ^ q * 3 := by
      rw [pow_succ]
      calc ((2 : ℝ) / 3) ^ q * ((3 : ℝ) ^ (2 * q) * 3)
          = (((2 : ℝ) / 3) ^ q * (3 : ℝ) ^ (2 * q)) * 3 := by ring
        _ = (6 : ℝ) ^ q * 3 := by rw [hbase_eq]
    rw [hlhs]
    refine mul_le_mul_of_nonneg_left ?_ h6q_pos
    have h4 : (3 : ℝ) ^ (4 : ℕ) ≤ ((6 : ℝ) ^ (((3 : ℕ) : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((6 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) h4

/-- **Corollary (`UpperBounds/upperbounds.tex:171-173`)**: For every `n : ℕ`,
`Θ(n, ⌊n / 2⌋, 3) ≤ 6 ^ (n / 4)`. -/
theorem cor_maxTransversals_half (n : ℕ) :
    (maxTransversals n (n / 2) 3 : ℝ) ≤ (6 : ℝ) ^ ((n : ℝ) / 4) := by
  let s : ℤ := 3 * ((n / 2 : ℕ) : ℤ) - (n : ℤ)
  have hs : s ≤ 3 * ((n / 2 : ℕ) : ℤ) := by omega
  have htonat : (3 * ((n / 2 : ℕ) : ℤ) - s).toNat = n := by omega
  have hq : (maxTransversals n (n / 2) 3 : ℚ) ≤ phiBound .zero s ((n / 2 : ℕ) : ℤ) := by
    have h := thm_upperbounds .zero s (n / 2) hs
    rwa [phiMax_zero_eq_maxTransversals, htonat] at h
  have hr : (maxTransversals n (n / 2) 3 : ℝ) ≤ (phiBound .zero s ((n / 2 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hq
  exact hr.trans (phiBound_zero_half_le n)

/-- Companion upper bound for `Cslib.majority n` (`t = ⌈n / 2⌉ = (n + 1) / 2`):
`Θ(n, (n + 1) / 2, 3) ≤ 2 * 6 ^ (n / 4)`. -/
theorem phiBound_zero_majority_le (n : ℕ) :
    (phiBound .zero (3 * (((n + 1) / 2 : ℕ) : ℤ) - (n : ℤ)) (((n + 1) / 2 : ℕ) : ℤ) : ℝ) ≤
      2 * (6 : ℝ) ^ ((n : ℝ) / 4) := by
  let q := n / 4
  let r := n % 4
  have hqr : n = 4 * q + r := by omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have h6q_pos : (0 : ℝ) ≤ (6 : ℝ) ^ q := by positivity
  have h6split : (6 : ℝ) ^ ((n : ℝ) / 4) = (6 : ℝ) ^ q * (6 : ℝ) ^ ((r : ℝ) / 4) := by
    have hnR : (n : ℝ) / 4 = (q : ℝ) + (r : ℝ) / 4 := by
      have : (n : ℝ) = 4 * (q : ℝ) + (r : ℝ) := by exact_mod_cast hqr
      linarith
    rw [hnR, Real.rpow_add (by norm_num : (0 : ℝ) < 6), Real.rpow_natCast]
  have hbase_eq : ((2 : ℝ) / 3) ^ q * (3 : ℝ) ^ (2 * q) = (6 : ℝ) ^ q := by
    rw [pow_mul]
    have h9 : ((3 : ℝ) ^ 2) = 9 := by norm_num
    rw [h9, ← mul_pow]
    norm_num
  rw [h6split]
  rcases hr with hr0 | hr1 | hr2 | hr3
  · have ht : (n + 1) / 2 = 2 * q := by omega
    have hs : 3 * (((n + 1) / 2 : ℕ) : ℤ) - (n : ℤ) = 2 * (q : ℤ) := by omega
    have hmod : (2 * (q : ℤ)) % 2 = 0 := by omega
    have hdiv : (2 * (q : ℤ)) / 2 = (q : ℤ) := by omega
    rw [hs, ht, hr0, phiBound_of_even .zero hmod]
    simp only [phiCoeff_zero_true, hdiv, zpow_natCast, one_mul,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Nat.cast_zero, zero_div,
      Real.rpow_zero, mul_one]
    rw [hbase_eq]; linarith
  · have ht : (n + 1) / 2 = 2 * q + 1 := by omega
    have hs : 3 * (((n + 1) / 2 : ℕ) : ℤ) - (n : ℤ) = 2 * (q : ℤ) + 2 := by omega
    have hmod : (2 * (q : ℤ) + 2) % 2 = 0 := by omega
    have hdiv : (2 * (q : ℤ) + 2) / 2 = ((q + 1 : ℕ) : ℤ) := by omega
    rw [hs, ht, hr1, phiBound_of_even .zero hmod]
    simp only [phiCoeff_zero_true, hdiv, zpow_natCast, one_mul,
      Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Nat.cast_one]
    have hlhs : ((2 : ℝ) / 3) ^ (q + 1) * (3 : ℝ) ^ (2 * q + 1) = (6 : ℝ) ^ q * 2 := by
      rw [pow_succ, pow_succ]
      calc (((2 : ℝ) / 3) ^ q * (2 / 3)) * ((3 : ℝ) ^ (2 * q) * 3)
          = (((2 : ℝ) / 3) ^ q * (3 : ℝ) ^ (2 * q)) * 2 := by ring
        _ = (6 : ℝ) ^ q * 2 := by rw [hbase_eq]
    rw [hlhs]
    have h1le : (1 : ℝ) ≤ (6 : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by norm_num) (by norm_num)
    nlinarith
  · have ht : (n + 1) / 2 = 2 * q + 1 := by omega
    have hs : 3 * (((n + 1) / 2 : ℕ) : ℤ) - (n : ℤ) = 2 * (q : ℤ) + 1 := by omega
    have hmod : (2 * (q : ℤ) + 1) % 2 = 1 := by omega
    have hdiv : (2 * (q : ℤ) + 1) / 2 = (q : ℤ) := by omega
    rw [hs, ht, hr2, phiBound_of_odd .zero hmod]
    simp only [phiCoeff_zero_false, hdiv, zpow_natCast, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_div, Rat.cast_ofNat]
    have hlhs : (7 : ℝ) / 9 * ((2 : ℝ) / 3) ^ q * (3 : ℝ) ^ (2 * q + 1) =
        (6 : ℝ) ^ q * (7 / 3) := by
      rw [pow_succ]
      calc (7 : ℝ) / 9 * ((2 : ℝ) / 3) ^ q * ((3 : ℝ) ^ (2 * q) * 3)
          = (((2 : ℝ) / 3) ^ q * (3 : ℝ) ^ (2 * q)) * (7 / 3) := by ring
        _ = (6 : ℝ) ^ q * (7 / 3) := by rw [hbase_eq]
    rw [hlhs]
    have h2 : ((7 : ℝ) / 3) ^ (2 : ℕ) ≤ (2 * (6 : ℝ) ^ (((2 : ℕ) : ℝ) / 4)) ^ (2 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((6 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    have hle : (7 : ℝ) / 3 ≤ 2 * (6 : ℝ) ^ (((2 : ℕ) : ℝ) / 4) :=
      le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) h2
    nlinarith
  · have ht : (n + 1) / 2 = 2 * q + 2 := by omega
    have hs : 3 * (((n + 1) / 2 : ℕ) : ℤ) - (n : ℤ) = 2 * (q : ℤ) + 3 := by omega
    have hmod : (2 * (q : ℤ) + 3) % 2 = 1 := by omega
    have hdiv : (2 * (q : ℤ) + 3) / 2 = ((q + 1 : ℕ) : ℤ) := by omega
    rw [hs, ht, hr3, phiBound_of_odd .zero hmod]
    simp only [phiCoeff_zero_false, hdiv, zpow_natCast, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_div, Rat.cast_ofNat]
    have hlhs : (7 : ℝ) / 9 * ((2 : ℝ) / 3) ^ (q + 1) * (3 : ℝ) ^ (2 * q + 2) =
        (6 : ℝ) ^ q * (14 / 3) := by
      rw [pow_succ, pow_succ, pow_succ]
      calc (7 : ℝ) / 9 * (((2 : ℝ) / 3) ^ q * (2 / 3)) * (((3 : ℝ) ^ (2 * q) * 3) * 3)
          = (((2 : ℝ) / 3) ^ q * (3 : ℝ) ^ (2 * q)) * (14 / 3) := by ring
        _ = (6 : ℝ) ^ q * (14 / 3) := by rw [hbase_eq]
    rw [hlhs]
    have h4 : ((14 : ℝ) / 3) ^ (4 : ℕ) ≤ (2 * (6 : ℝ) ^ (((3 : ℕ) : ℝ) / 4)) ^ (4 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((6 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
      norm_num
    have hle : (14 : ℝ) / 3 ≤ 2 * (6 : ℝ) ^ (((3 : ℕ) : ℝ) / 4) :=
      le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) h4
    nlinarith

/-- Companion upper bound for `Cslib.majority n` (`t = ⌈n / 2⌉ = (n + 1) / 2`):
`Θ(n, (n + 1) / 2, 3) ≤ 2 * 6 ^ (n / 4)`. -/
theorem cor_maxTransversals_majority (n : ℕ) :
    (maxTransversals n ((n + 1) / 2) 3 : ℝ) ≤ 2 * (6 : ℝ) ^ ((n : ℝ) / 4) := by
  let s : ℤ := 3 * (((n + 1) / 2 : ℕ) : ℤ) - (n : ℤ)
  have hs : s ≤ 3 * (((n + 1) / 2 : ℕ) : ℤ) := by omega
  have htonat : (3 * (((n + 1) / 2 : ℕ) : ℤ) - s).toNat = n := by omega
  have hq : (maxTransversals n ((n + 1) / 2) 3 : ℚ) ≤ phiBound .zero s (((n + 1) / 2 : ℕ) : ℤ) := by
    have h := thm_upperbounds .zero s ((n + 1) / 2) hs
    rwa [phiMax_zero_eq_maxTransversals, htonat] at h
  have hr : (maxTransversals n ((n + 1) / 2) 3 : ℝ) ≤
      (phiBound .zero s (((n + 1) / 2 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hq
  exact hr.trans (phiBound_zero_majority_le n)

/-! ### `TimeM`-Instrumented Deterministic Enumerator (`Introduction/intro.tex:39-42`) -/

/-- Execute a list of recursive branch computations, prepending each branch's forced-`1` set
`b.pos` to the returned child transversals and accumulating `TimeM` cost. -/
private def runBranches [DecidableEq α] (F : MonotoneCNF α) (t : ℕ)
    (recCall : (b : Branch α) → (F.restrict b.pos b.neg).vars.card < F.vars.card →
      TimeM ℕ (List (Finset α))) :
    List (Branch α) → TimeM ℕ (List (Finset α))
  | [] => pure []
  | b :: bs => do
    let head ←
      if hlt : (F.restrict b.pos b.neg).vars.card < F.vars.card then
        if b.pos.card ≤ t then
          do
            let res ← recCall b hlt
            pure (res.map fun γ ↦ γ ∪ b.pos)
        else pure []
      else pure []
    let tail ← runBranches F t recCall bs
    pure (head ++ tail)

/-- Deterministic `TimeM`-instrumented branching algorithm enumerating all `t`-transversals of a
`t`-threshold monotone 3-CNF `F` of type `i` (`Introduction/intro.tex:39-42`,
`UpperBounds/upperbounds.tex:255`). Each recursion node charges `(F.vars.card + 1) ^ 4` ticks to
cover subsumption elimination, anchor discovery (`findClause`/`findPair`/`findTriple`), and
restriction. -/
def enumMonotone3CNF [LinearOrder α] (F : MonotoneCNF α) (i : FormulaType) (t : ℕ) :
    TimeM ℕ (List (Finset α)) := do
  TimeM.tick ((F.vars.card + 1) ^ 4)
  match findClause F fun C ↦ decide (C.card ≤ 1) with
  | some C =>
    if C = ∅ then
      return []
    else
      match oneElem C, t with
      | some x, t' + 1 =>
        if _hlt : (F.restrict {x} ∅).vars.card < F.vars.card then
          let res ← enumMonotone3CNF (F.restrict {x} ∅) .zero t'
          return res.map fun γ ↦ γ ∪ {x}
        else return []
      | _, _ => return []
  | none =>
    let F' := F.minClauses
    if F'.clauses = ∅ then
      if t = 0 then return [∅] else return []
    else
      match selectAction F' i t with
      | .promote j =>
        if _hj : j.rank < i.rank then
          enumMonotone3CNF F' j t
        else return []
      | .branch bs =>
        runBranches F' t
          (fun b _hlt ↦
            enumMonotone3CNF (F'.restrict b.pos b.neg) b.childType (t - b.pos.card))
          bs
termination_by 3 * F.vars.card + i.rank
decreasing_by
  · have : (FormulaType.zero).rank ≤ 2 := rank_le_two .zero
    omega
  · rw [minClauses_vars]; omega
  · have hr := rank_le_two b.childType
    dsimp only [F'] at _hlt
    rw [minClauses_vars] at _hlt
    omega

/-- Exactness of `· ∪ T₁` mapping `(t - T₁.card)`-transversals of `F.restrict T₁ T₀` to
`t`-transversals of `F` matching `(T₁, T₀)`. -/
private theorem mem_transversals_union_iff [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    {T₁ T₀ γ : Finset α} (hT₁ : T₁ ⊆ F.vars) (hdisj : Disjoint T₁ T₀) (hle : T₁.card ≤ t) :
    (∃ γ' ∈ (F.restrict T₁ T₀).transversals (t - T₁.card), γ' ∪ T₁ = γ) ↔
      γ ∈ F.transversals t ∧ T₁ ⊆ γ ∧ Disjoint T₀ γ := by
  constructor
  · rintro ⟨γ', hγ', rfl⟩
    obtain ⟨hTr', hcard'⟩ := mem_transversals.mp hγ'
    obtain ⟨hTr'1, hTr'2⟩ := isTransversal_iff.mp hTr'
    have hd1 : Disjoint γ' T₁ := by
      rw [Finset.disjoint_left]; intro x hx hx1
      exact (mem_sdiff.mp (restrict_vars F T₁ T₀ ▸ hTr'1 hx)).2 (mem_union_left T₀ hx1)
    have hd0 : Disjoint T₀ γ' := by
      rw [Finset.disjoint_left]; intro x hx0 hx
      exact (mem_sdiff.mp (restrict_vars F T₁ T₀ ▸ hTr'1 hx)).2 (mem_union_right T₁ hx0)
    refine ⟨mem_transversals.mpr ⟨isTransversal_iff.mpr ⟨union_subset
      (hTr'1.trans (by rw [restrict_vars]; exact sdiff_subset)) hT₁, fun C hC ↦ ?_⟩, ?_⟩,
      subset_union_right, Finset.disjoint_union_right.mpr ⟨hd0, hdisj.symm⟩⟩
    · by_cases hCT₁ : Disjoint C T₁
      · obtain ⟨x, hxγ', hxC⟩ := hTr'2 (C \ T₀) (mem_restrict_clauses.mpr ⟨C, hC, hCT₁, rfl⟩)
        exact ⟨x, mem_union_left T₁ hxγ', (mem_sdiff.mp hxC).1⟩
      · obtain ⟨x, hxC, hx1⟩ := Finset.not_disjoint_iff.mp hCT₁
        exact ⟨x, mem_union_right γ' hx1, hxC⟩
    · rw [card_union_of_disjoint hd1, hcard']; omega
  · rintro ⟨hγ, h1, h0⟩
    obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
    obtain ⟨hTr1, hTr2⟩ := isTransversal_iff.mp hTr
    refine ⟨γ \ T₁, mem_transversals.mpr ⟨isTransversal_iff.mpr ⟨?_, ?_⟩, ?_⟩,
      sdiff_union_of_subset h1⟩
    · intro x hx
      rw [mem_sdiff] at hx
      rw [restrict_vars, mem_sdiff, mem_union]
      refine ⟨hTr1 hx.1, ?_⟩
      rintro (hx1 | hx0)
      · exact hx.2 hx1
      · exact Finset.disjoint_left.mp h0 hx0 hx.1
    · intro D hD
      obtain ⟨C, hC, hd, rfl⟩ := mem_restrict_clauses.mp hD
      obtain ⟨x, hxγ, hxC⟩ := hTr2 C hC
      refine ⟨x, mem_sdiff.mpr ⟨hxγ, fun hx1 ↦ Finset.disjoint_left.mp hd hxC hx1⟩,
        mem_sdiff.mpr ⟨hxC, fun hx0 ↦ Finset.disjoint_left.mp h0 hx0 hxγ⟩⟩
    · rw [card_sdiff_of_subset h1, hcard]

/-- Combined specification for `runBranches` on any list `bs` of valid mutually exclusive
branches. -/
private theorem runBranches_spec [DecidableEq α] {F : MonotoneCNF α} {t : ℕ}
    {recCall : (b : Branch α) → (F.restrict b.pos b.neg).vars.card < F.vars.card →
      TimeM ℕ (List (Finset α))}
    {bs : List (Branch α)}
    (hvalid : ∀ b ∈ bs, ValidBranch F b)
    (hexcl : bs.Pairwise Branch.Exclusive)
    (hrec : ∀ b ∈ bs,
      ∀ (hlt : (F.restrict b.pos b.neg).vars.card < F.vars.card),
      (∀ γ', γ' ∈ (recCall b hlt).ret ↔
        γ' ∈ (F.restrict b.pos b.neg).transversals (t - b.pos.card)) ∧
      (recCall b hlt).ret.Nodup ∧
      (recCall b hlt).ret.length ≤ (recCall b hlt).time) :
    (∀ γ, γ ∈ (runBranches F t recCall bs).ret ↔
      γ ∈ F.transversals t ∧ ∃ b ∈ bs, b.pos ⊆ γ ∧ Disjoint b.neg γ) ∧
    (runBranches F t recCall bs).ret.Nodup ∧
    (runBranches F t recCall bs).ret.length ≤ (runBranches F t recCall bs).time ∧
    (∀ fbound : Branch α → ℚ,
      (∀ b ∈ bs,
        ∀ (hlt : (F.restrict b.pos b.neg).vars.card < F.vars.card),
        b.pos.card ≤ t → ((recCall b hlt).time : ℚ) ≤ fbound b) →
      (∀ b ∈ bs, 0 ≤ fbound b) →
      ((runBranches F t recCall bs).time : ℚ) ≤ (bs.map fbound).sum) := by
  induction bs with
  | nil =>
    simp [runBranches]
  | cons b rest ih =>
    have hb_val : ValidBranch F b := hvalid b List.mem_cons_self
    obtain ⟨hposV, hnegV, hdisj, hprog, _⟩ := validBranch_iff.mp hb_val
    have hsubV : b.pos ∪ b.neg ⊆ F.vars := union_subset hposV hnegV
    have hvc : (F.restrict b.pos b.neg).vars.card = F.vars.card - (b.pos.card + b.neg.card) := by
      rw [restrict_vars, card_sdiff_of_subset hsubV, card_union_of_disjoint hdisj]
    have hcardle : b.pos.card + b.neg.card ≤ F.vars.card := by
      rw [← card_union_of_disjoint hdisj]; exact card_le_card hsubV
    have hlt : (F.restrict b.pos b.neg).vars.card < F.vars.card := by omega
    obtain ⟨hmem_b, hnodup_b, hlen_b⟩ := hrec b List.mem_cons_self hlt
    obtain ⟨hb_ex, hrest_ex⟩ := List.pairwise_cons.mp hexcl
    obtain ⟨hmem_r, hnodup_r, hlen_r, htime_r⟩ := ih
      (fun b' hb' ↦ hvalid b' (List.mem_cons_of_mem _ hb'))
      hrest_ex
      (fun b' hb' hlt' ↦ hrec b' (List.mem_cons_of_mem _ hb') hlt')
    have hhead_mem : ∀ γ, γ ∈ (if b.pos.card ≤ t then
        (recCall b hlt).ret.map fun γ' ↦ γ' ∪ b.pos else []) ↔
        γ ∈ F.transversals t ∧ b.pos ⊆ γ ∧ Disjoint b.neg γ := by
      intro γ
      by_cases hle : b.pos.card ≤ t
      · simp only [hle, ↓reduceIte, List.mem_map]
        rw [← mem_transversals_union_iff hposV hdisj hle]
        exact ⟨fun ⟨γ', h1, h2⟩ ↦ ⟨γ', (hmem_b γ').mp h1, h2⟩,
          fun ⟨γ', h1, h2⟩ ↦ ⟨γ', (hmem_b γ').mpr h1, h2⟩⟩
      · simp only [hle, ↓reduceIte, List.not_mem_nil, false_iff, not_and]
        intro hγ hsub _
        have hle' := card_le_card hsub
        rw [(mem_transversals.mp hγ).2] at hle'
        omega
    have hhead_nodup : (if b.pos.card ≤ t then
        (recCall b hlt).ret.map fun γ' ↦ γ' ∪ b.pos else []).Nodup := by
      by_cases hle : b.pos.card ≤ t
      · simp only [hle, ↓reduceIte]
        refine List.Nodup.map_on ?_ hnodup_b
        intro γ₁ h₁ γ₂ h₂ heq
        have hd₁ : Disjoint γ₁ b.pos := by
          rw [Finset.disjoint_left]; intro x hx hx1
          have hxv := (isTransversal_iff.mp (mem_transversals.mp ((hmem_b γ₁).mp h₁)).1).1 hx
          exact (mem_sdiff.mp (restrict_vars F b.pos b.neg ▸ hxv)).2 (mem_union_left b.neg hx1)
        have hd₂ : Disjoint γ₂ b.pos := by
          rw [Finset.disjoint_left]; intro x hx hx1
          have hxv := (isTransversal_iff.mp (mem_transversals.mp ((hmem_b γ₂).mp h₂)).1).1 hx
          exact (mem_sdiff.mp (restrict_vars F b.pos b.neg ▸ hxv)).2 (mem_union_left b.neg hx1)
        calc γ₁ = (γ₁ ∪ b.pos) \ b.pos := (union_sdiff_cancel_right hd₁).symm
          _ = (γ₂ ∪ b.pos) \ b.pos := by rw [heq]
          _ = γ₂ := union_sdiff_cancel_right hd₂
      · simp [hle]
    have hret_eq : (runBranches F t recCall (b :: rest)).ret =
        (if b.pos.card ≤ t then (recCall b hlt).ret.map fun γ' ↦ γ' ∪ b.pos else []) ++
          (runBranches F t recCall rest).ret := by
      simp only [runBranches, hlt, ↓reduceDIte]
      by_cases hle : b.pos.card ≤ t <;> simp [hle]
    have htime_eq : (runBranches F t recCall (b :: rest)).time =
        (if b.pos.card ≤ t then (recCall b hlt).time else 0) +
          (runBranches F t recCall rest).time := by
      simp only [runBranches, hlt, ↓reduceDIte]
      by_cases hle : b.pos.card ≤ t <;> simp [hle]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro γ
      rw [hret_eq, List.mem_append, hhead_mem, hmem_r]
      constructor
      · rintro (⟨hγ, h1, h0⟩ | ⟨hγ, b', hb', h1, h0⟩)
        · exact ⟨hγ, b, List.mem_cons_self, h1, h0⟩
        · exact ⟨hγ, b', List.mem_cons_of_mem _ hb', h1, h0⟩
      · rintro ⟨hγ, b', hb', h1, h0⟩
        rcases List.mem_cons.mp hb' with rfl | hrest'
        · exact Or.inl ⟨hγ, h1, h0⟩
        · exact Or.inr ⟨hγ, b', hrest', h1, h0⟩
    · rw [hret_eq, List.nodup_append]
      refine ⟨hhead_nodup, hnodup_r, fun γ₁ h₁ γ₂ h₂ heq ↦ ?_⟩
      subst heq
      obtain ⟨-, h1, h0⟩ := (hhead_mem γ₁).mp h₁
      obtain ⟨-, b', hb', h1', h0'⟩ := (hmem_r γ₁).mp h₂
      rcases Branch.exclusive_iff.mp (hb_ex b' hb') with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact Finset.disjoint_left.mp h0' (mem_inter.mp hx).2 (h1 (mem_inter.mp hx).1)
      · exact Finset.disjoint_left.mp h0 (mem_inter.mp hx).2 (h1' (mem_inter.mp hx).1)
    · rw [hret_eq, htime_eq, List.length_append]
      by_cases hle : b.pos.card ≤ t
      · simp only [hle, ↓reduceIte, List.length_map]
        omega
      · simp only [hle, ↓reduceIte, List.length_nil, zero_add]
        exact hlen_r
    · intro fbound hfbound hfnn
      rw [htime_eq, Nat.cast_add, List.map_cons, List.sum_cons]
      have hrt := htime_r fbound
        (fun b' hb' hlt' hle' ↦ hfbound b' (List.mem_cons_of_mem _ hb') hlt' hle')
        (fun b' hb' ↦ hfnn b' (List.mem_cons_of_mem _ hb'))
      by_cases hle : b.pos.card ≤ t
      · simp only [hle, ↓reduceIte]
        have hbt := hfbound b List.mem_cons_self hlt hle
        linarith
      · simp only [hle, ↓reduceIte, Nat.cast_zero, zero_add]
        have := hfnn b List.mem_cons_self
        linarith

/-- Joint correctness, duplicate-freedom, output-size accounting, and running-time bound for
`enumMonotone3CNF` proved in a single strong induction on `3 * F.vars.card + i.rank`. -/
private theorem enumMonotone3CNF_spec_aux [LinearOrder α] :
    ∀ k : ℕ, ∀ (F : MonotoneCNF α) (i : FormulaType) (t : ℕ),
      3 * F.vars.card + i.rank = k → F.IsKCNF 3 → F.IsThreshold t →
      ((∃ C ∈ F.clauses, C.card ≤ 1) ∨ F.InFamily i) →
      (∀ γ, γ ∈ (enumMonotone3CNF F i t).ret ↔ γ ∈ F.transversals t) ∧
      (enumMonotone3CNF F i t).ret.Nodup ∧
      (enumMonotone3CNF F i t).ret.length ≤ (enumMonotone3CNF F i t).time ∧
      ((enumMonotone3CNF F i t).time : ℚ) ≤
        (3 * (k + 1) * (F.vars.card + 1) ^ 4 : ℚ) *
          phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro F i t hkeq hk ht hsf
    have hnode_le : (((F.vars.card + 1) ^ 4 : ℕ) : ℚ) ≤
        (3 * ((F.vars.card + 1) ^ 4 : ℚ)) *
          phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
      have h1 := one_le_three_mul_phiBound i F.vars.card t
      have hnn : (0 : ℚ) ≤ ((F.vars.card + 1) ^ 4 : ℚ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 hnn
      push_cast
      linarith
    have hnode_full : (((F.vars.card + 1) ^ 4 : ℕ) : ℚ) ≤
        (3 * (k + 1) * (F.vars.card + 1) ^ 4 : ℚ) *
          phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
      have hphi_nn := (phiBound_pos i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ)).le
      have hk1 : (1 : ℚ) ≤ (k : ℚ) + 1 := by exact_mod_cast Nat.succ_pos k
      have h4nn : (0 : ℚ) ≤ ((F.vars.card + 1) ^ 4 : ℚ) := by positivity
      calc (((F.vars.card + 1) ^ 4 : ℕ) : ℚ)
          ≤ (3 * ((F.vars.card + 1) ^ 4 : ℚ)) *
              phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := hnode_le
        _ ≤ (3 * ((k : ℚ) + 1) * ((F.vars.card + 1) ^ 4 : ℚ)) *
              phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
            gcongr; nlinarith
    rw [enumMonotone3CNF]
    cases hfc : findClause F fun C ↦ decide (C.card ≤ 1) with
    | some C =>
      dsimp only
      obtain ⟨hCF, hCle1⟩ := findClause_eq_some hfc
      simp only [decide_eq_true_eq] at hCle1
      by_cases hC0 : C = ∅
      · simp only [hC0, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
          TimeM.time_tick, TimeM.time_pure, add_zero]
        have h0mem : ∅ ∈ F.clauses := hC0 ▸ hCF
        refine ⟨fun γ ↦ ?_, List.nodup_nil, Nat.zero_le _, hnode_full⟩
        simp only [List.not_mem_nil, false_iff]
        intro hγ
        exact not_isTransversal_of_empty_mem h0mem γ (mem_transversals.mp hγ).1
      · simp only [hC0, ↓reduceIte]
        have hC1 : C.card = 1 := by
          have hpos : 0 < C.card := card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hC0)
          omega
        obtain ⟨x, hoe, hCeq⟩ := oneElem_of_card_one hC1
        have hxF : {x} ∈ F.clauses := hCeq ▸ hCF
        have hxV : x ∈ F.vars := F.clauses_subset {x} hxF (mem_singleton_self x)
        have hxsub : ({x} : Finset α) ⊆ F.vars := singleton_subset_iff.mpr hxV
        have hvc : (F.restrict {x} ∅).vars.card = F.vars.card - 1 := by
          rw [restrict_vars, union_empty, card_sdiff_of_subset hxsub, card_singleton]
        have hvpos : 1 ≤ F.vars.card := card_pos.mpr ⟨x, hxV⟩
        have hlt : (F.restrict {x} ∅).vars.card < F.vars.card := by omega
        cases t with
        | zero =>
          simp only [hoe, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
            TimeM.time_pure, add_zero]
          refine ⟨fun γ ↦ ?_, List.nodup_nil, Nat.zero_le _, hnode_full⟩
          simp only [List.not_mem_nil, false_iff]
          intro hγ
          have h0 := numTransversals_zero_of_clauses_nonempty ⟨{x}, hxF⟩
          rw [numTransversals_eq_card_transversals, card_eq_zero] at h0
          simp [h0] at hγ
        | succ t' =>
          simp only [hoe, hlt, ↓reduceDIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
            TimeM.time_tick, TimeM.time_pure, add_zero]
          have hlt_k : 3 * (F.restrict {x} ∅).vars.card + (FormulaType.zero).rank < k := by
            have := rank_le_two .zero; omega
          have hk' : (F.restrict {x} ∅).IsKCNF 3 := restrict_isKCNF hk {x} ∅
          have ht' : (F.restrict {x} ∅).IsThreshold t' := by
            have h := restrict_isThreshold ht (T₁ := {x}) (T₀ := ∅) hxsub
            simpa using h
          obtain ⟨hmem_c, hnodup_c, hlen_c, htime_c⟩ :=
            ih (3 * (F.restrict {x} ∅).vars.card + (FormulaType.zero).rank) hlt_k
              (F.restrict {x} ∅) .zero t' rfl hk' ht' (Or.inr (inFamily_zero _))
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro γ
            rw [List.mem_map]
            have hiff := mem_transversals_union_iff (F := F) (t := t' + 1) hxsub
              (disjoint_empty_right {x}) (by simp) (γ := γ)
            simp only [card_singleton, Nat.add_sub_cancel, disjoint_empty_left, and_true] at hiff
            constructor
            · rintro ⟨γ', hγ', rfl⟩
              exact (hiff.mp ⟨γ', (hmem_c γ').mp hγ', rfl⟩).1
            · intro hγ
              have hxγ : ({x} : Finset α) ⊆ γ := by
                rw [singleton_subset_iff]
                obtain ⟨y, hyγ, hyx⟩ := (mem_transversals.mp hγ).1.hits hxF
                rwa [mem_singleton.mp hyx] at hyγ
              obtain ⟨γ', hγ', hEq⟩ := hiff.mpr ⟨hγ, hxγ⟩
              exact ⟨γ', (hmem_c γ').mpr hγ', hEq⟩
          · refine List.Nodup.map_on ?_ hnodup_c
            intro γ₁ h₁ γ₂ h₂ heq
            have hd₁ : Disjoint γ₁ {x} := by
              rw [Finset.disjoint_left]; intro z hz hz1
              have hzv := (isTransversal_iff.mp (mem_transversals.mp ((hmem_c γ₁).mp h₁)).1).1 hz
              exact (mem_sdiff.mp (restrict_vars F {x} ∅ ▸ hzv)).2 (mem_union_left ∅ hz1)
            have hd₂ : Disjoint γ₂ {x} := by
              rw [Finset.disjoint_left]; intro z hz hz1
              have hzv := (isTransversal_iff.mp (mem_transversals.mp ((hmem_c γ₂).mp h₂)).1).1 hz
              exact (mem_sdiff.mp (restrict_vars F {x} ∅ ▸ hzv)).2 (mem_union_left ∅ hz1)
            calc γ₁ = (γ₁ ∪ {x}) \ {x} := (union_sdiff_cancel_right hd₁).symm
              _ = (γ₂ ∪ {x}) \ {x} := by rw [heq]
              _ = γ₂ := union_sdiff_cancel_right hd₂
          · rw [List.length_map]; omega
          · have hphi_le : phiBound .zero (3 * (t' : ℤ) - ((F.restrict {x} ∅).vars.card : ℤ))
                (t' : ℤ) ≤ phiBound i (3 * ((t' + 1 : ℕ) : ℤ) - (F.vars.card : ℤ))
                  ((t' + 1 : ℕ) : ℤ) := by
              have h1 : 3 * (t' : ℤ) - ((F.restrict {x} ∅).vars.card : ℤ) =
                  (3 * ((t' + 1 : ℕ) : ℤ) - (F.vars.card : ℤ)) - 2 := by rw [hvc]; omega
              have h2 : (t' : ℤ) = ((t' + 1 : ℕ) : ℤ) - 1 := by omega
              rw [h1, h2]
              exact phiBound_one_clause_le i _ _
            have hkc : ((3 * (F.restrict {x} ∅).vars.card + (FormulaType.zero).rank : ℕ) : ℚ) + 1 ≤
                (k : ℚ) := by exact_mod_cast hlt_k
            have hvc_le : (((F.restrict {x} ∅).vars.card : ℚ) + 1) ^ 4 ≤
                ((F.vars.card : ℚ) + 1) ^ 4 := by
              gcongr
            have hphi_nn := (phiBound_pos i
              (3 * ((t' + 1 : ℕ) : ℤ) - (F.vars.card : ℤ)) ((t' + 1 : ℕ) : ℤ)).le
            have hchild_le : ((enumMonotone3CNF (F.restrict {x} ∅) .zero t').time : ℚ) ≤
                (3 * (k : ℚ) * ((F.vars.card : ℚ) + 1) ^ 4) *
                  phiBound i (3 * ((t' + 1 : ℕ) : ℤ) - (F.vars.card : ℤ))
                    ((t' + 1 : ℕ) : ℤ) := by
              calc ((enumMonotone3CNF (F.restrict {x} ∅) .zero t').time : ℚ)
                  ≤ (3 * (((3 * (F.restrict {x} ∅).vars.card +
                        (FormulaType.zero).rank : ℕ) : ℚ) + 1) *
                      (((F.restrict {x} ∅).vars.card : ℚ) + 1) ^ 4) *
                      phiBound .zero (3 * (t' : ℤ) - ((F.restrict {x} ∅).vars.card : ℤ)) (t' : ℤ) :=
                    by exact_mod_cast htime_c
                _ ≤ (3 * (k : ℚ) * ((F.vars.card : ℚ) + 1) ^ 4) *
                      phiBound i (3 * ((t' + 1 : ℕ) : ℤ) - (F.vars.card : ℤ))
                        ((t' + 1 : ℕ) : ℤ) := by
                    have h0 : (0 : ℚ) ≤ phiBound .zero
                        (3 * (t' : ℤ) - ((F.restrict {x} ∅).vars.card : ℤ)) (t' : ℤ) :=
                      (phiBound_pos _ _ _).le
                    gcongr
            push_cast at hnode_le hchild_le ⊢
            linarith
    | none =>
      dsimp only
      have hge2 : ∀ C ∈ F.clauses, 2 ≤ C.card := by
        intro C hC
        have hf := findClause_eq_none hk hfc hC
        simp only [decide_eq_false_iff_not, not_le] at hf
        omega
      have hfam : F.InFamily i := by
        rcases hsf with ⟨C, hC, hle1⟩ | hf
        · have := hge2 C hC; omega
        · exact hf
      set F' := F.minClauses
      have hvars' : F'.vars = F.vars := minClauses_vars F
      have htr' : F'.transversals t = F.transversals t := minClauses_transversals F t
      have ht' : F'.IsThreshold t := (minClauses_isThreshold_iff F t).mpr ht
      have hfam' : F'.InFamily i := hfam.minClauses hge2
      have hclean : F'.IsClean3 := F.minClauses_isClean3 hk hge2
      by_cases hemp : F'.clauses = ∅
      · simp only [hemp, ↓reduceIte]
        have hi0 : i = .zero := eq_zero_of_clauses_empty hemp hfam'
        cases t with
        | zero =>
          simp only [↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
            TimeM.time_pure, add_zero]
          refine ⟨fun γ ↦ ?_, List.nodup_singleton ∅,
            by simpa using Nat.one_le_pow 4 (F.vars.card + 1) (Nat.succ_pos _), hnode_full⟩
          rw [← htr', List.mem_singleton, mem_transversals, isTransversal_iff]
          simp only [hemp, notMem_empty, IsEmpty.forall_iff, implies_true, and_true, card_eq_zero]
          exact ⟨by rintro rfl; exact ⟨empty_subset _, rfl⟩, fun h ↦ h.2⟩
        | succ t' =>
          have h0tr : F'.IsTransversal ∅ := by
            rw [isTransversal_iff]; exact ⟨empty_subset _, fun C hC ↦ by simp [hemp] at hC⟩
          have hle := ht'.le_card h0tr
          simp at hle
      · simp only [hemp, ↓reduceIte]
        have hne : F'.clauses.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
        have hact := selectAction_spec hclean hne ht' hfam'
        cases hs : selectAction F' i t with
        | promote j =>
          rw [hs, branchActionSpec_promote_iff] at hact
          obtain ⟨hrank, hfamj, hble⟩ := hact
          simp only [hrank, ↓reduceDIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
          have hlt_k : 3 * F'.vars.card + j.rank < k := by rw [hvars']; omega
          obtain ⟨hmem_c, hnodup_c, hlen_c, htime_c⟩ :=
            ih (3 * F'.vars.card + j.rank) hlt_k F' j t rfl
              (isClean3_iff.mp hclean).1 ht' (Or.inr hfamj)
          refine ⟨fun γ ↦ (hmem_c γ).trans (by rw [htr']), hnodup_c, by omega, ?_⟩
          have hkc : ((3 * F.vars.card + j.rank : ℕ) : ℚ) + 1 ≤ (k : ℚ) := by
            rw [← hvars']; exact_mod_cast hlt_k
          have hble' : phiBound j (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) ≤
              phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
            rw [← hvars']; exact hble
          have hchild_le : ((enumMonotone3CNF F' j t).time : ℚ) ≤
              (3 * (k : ℚ) * ((F.vars.card : ℚ) + 1) ^ 4) *
                phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
            calc ((enumMonotone3CNF F' j t).time : ℚ)
                ≤ (3 * (((3 * F'.vars.card + j.rank : ℕ) : ℚ) + 1) *
                    ((F'.vars.card : ℚ) + 1) ^ 4) *
                    phiBound j (3 * (t : ℤ) - (F'.vars.card : ℤ)) (t : ℤ) := by
                  exact_mod_cast htime_c
              _ ≤ (3 * (k : ℚ) * ((F.vars.card : ℚ) + 1) ^ 4) *
                    phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
                  rw [hvars']
                  have h0 : (0 : ℚ) ≤ phiBound j (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) :=
                    (phiBound_pos _ _ _).le
                  gcongr
          push_cast at hnode_le hchild_le ⊢
          linarith
        | branch bs =>
          rw [hs, branchActionSpec_branch_iff] at hact
          simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
          have hrec_all : ∀ (b : Branch α) (hb : b ∈ bs)
              (hlt : (F'.restrict b.pos b.neg).vars.card < F'.vars.card),
              (∀ γ', γ' ∈ (enumMonotone3CNF (F'.restrict b.pos b.neg) b.childType
                  (t - b.pos.card)).ret ↔
                γ' ∈ (F'.restrict b.pos b.neg).transversals (t - b.pos.card)) ∧
              (enumMonotone3CNF (F'.restrict b.pos b.neg) b.childType (t - b.pos.card)).ret.Nodup ∧
              (enumMonotone3CNF (F'.restrict b.pos b.neg) b.childType
                (t - b.pos.card)).ret.length ≤
                (enumMonotone3CNF (F'.restrict b.pos b.neg) b.childType (t - b.pos.card)).time ∧
              (b.pos.card ≤ t →
                ((enumMonotone3CNF (F'.restrict b.pos b.neg) b.childType
                  (t - b.pos.card)).time : ℚ) ≤
                (3 * (k : ℚ) * ((F.vars.card : ℚ) + 1) ^ 4) *
                  phiBound b.childType ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds)
                    ((t : ℤ) + b.dt)) := by
            intro b hb hlt
            obtain ⟨hposV, hnegV, hdisj, hprog, hsf_b⟩ := validBranch_iff.mp (hact.valid b hb)
            have hlt_k : 3 * (F'.restrict b.pos b.neg).vars.card + b.childType.rank < k := by
              have := rank_le_two b.childType; rw [hvars'] at hlt; omega
            have hk_b := restrict_isKCNF (isClean3_iff.mp hclean).1 b.pos b.neg
            have ht_b := restrict_isThreshold ht' (T₀ := b.neg) hposV
            obtain ⟨hm, hn, hl, ht_le⟩ :=
              ih (3 * (F'.restrict b.pos b.neg).vars.card + b.childType.rank) hlt_k
                (F'.restrict b.pos b.neg) b.childType (t - b.pos.card) rfl hk_b ht_b hsf_b
            refine ⟨hm, hn, hl, fun hle ↦ ?_⟩
            have hsubV : b.pos ∪ b.neg ⊆ F'.vars := union_subset hposV hnegV
            have hcardle : b.pos.card + b.neg.card ≤ F.vars.card := by
              rw [← hvars', ← card_union_of_disjoint hdisj]; exact card_le_card hsubV
            have hvc : (F'.restrict b.pos b.neg).vars.card =
                F.vars.card - (b.pos.card + b.neg.card) := by
              rw [restrict_vars, card_sdiff_of_subset hsubV, card_union_of_disjoint hdisj, hvars']
            have heqs : 3 * ((t - b.pos.card : ℕ) : ℤ) -
                  ((F'.restrict b.pos b.neg).vars.card : ℤ) =
                (3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds := by
              have hds := Branch.ds_add_two_pos b; rw [hvc]; omega
            have heqt : ((t - b.pos.card : ℕ) : ℤ) = (t : ℤ) + b.dt := by
              have hdt := Branch.dt_add_pos b; omega
            rw [heqs, heqt] at ht_le
            have hkc : ((3 * (F'.restrict b.pos b.neg).vars.card + b.childType.rank : ℕ) : ℚ) + 1 ≤
                (k : ℚ) := by exact_mod_cast hlt_k
            have hvc_le1 : ((F'.restrict b.pos b.neg).vars.card : ℚ) ≤ (F.vars.card : ℚ) := by
              rw [← hvars']; exact_mod_cast hlt.le
            have hvc_le : (((F'.restrict b.pos b.neg).vars.card : ℚ) + 1) ^ 4 ≤
                ((F.vars.card : ℚ) + 1) ^ 4 := by gcongr
            have h0 : (0 : ℚ) ≤ phiBound b.childType
                ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds) ((t : ℤ) + b.dt) :=
              (phiBound_pos _ _ _).le
            calc ((enumMonotone3CNF (F'.restrict b.pos b.neg) b.childType
                    (t - b.pos.card)).time : ℚ)
                ≤ (3 * (((3 * (F'.restrict b.pos b.neg).vars.card +
                      b.childType.rank : ℕ) : ℚ) + 1) *
                    (((F'.restrict b.pos b.neg).vars.card : ℚ) + 1) ^ 4) *
                    phiBound b.childType ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds)
                      ((t : ℤ) + b.dt) := by exact_mod_cast ht_le
              _ ≤ (3 * (k : ℚ) * ((F.vars.card : ℚ) + 1) ^ 4) *
                    phiBound b.childType ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds)
                      ((t : ℤ) + b.dt) := by gcongr
          have hrb := runBranches_spec hact.valid hact.exclusive
            (fun b hb hlt ↦ ⟨(hrec_all b hb hlt).1, (hrec_all b hb hlt).2.1,
              (hrec_all b hb hlt).2.2.1⟩)
          refine ⟨fun γ ↦ ?_, hrb.2.1, by omega, ?_⟩
          · rw [hrb.1, htr']
            exact ⟨fun h ↦ h.1, fun hγ ↦ ⟨hγ, hact.covers γ (htr'.symm ▸ hγ)⟩⟩
          · have htime_bs := hrb.2.2.2
              (fun b ↦ (3 * (k : ℚ) * ((F.vars.card : ℚ) + 1) ^ 4) *
                phiBound b.childType ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds) ((t : ℤ) + b.dt))
              (fun b hb hlt hle ↦ (hrec_all b hb hlt).2.2.2 hle)
              (fun b _ ↦ mul_nonneg (by positivity) (phiBound_pos _ _ _).le)
            have hsum_mul : ∀ l : List (Branch α),
                (l.map fun b ↦ (3 * (k : ℚ) * ((F.vars.card : ℚ) + 1) ^ 4) *
                  phiBound b.childType ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds)
                    ((t : ℤ) + b.dt)).sum =
                (3 * (k : ℚ) * ((F.vars.card : ℚ) + 1) ^ 4) *
                  (l.map fun b ↦ phiBound b.childType
                    ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds) ((t : ℤ) + b.dt)).sum := by
              intro l
              induction l with
              | nil => simp
              | cons b' tl ihtl => simp only [List.map_cons, List.sum_cons, ihtl]; ring
            have hpot : (bs.map fun b ↦ phiBound b.childType
                  ((3 * (t : ℤ) - (F.vars.card : ℤ)) + b.ds) ((t : ℤ) + b.dt)).sum ≤
                phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
              have hr := sum_phiBound_le_of_sum_phiRatio_le
                (bs.map fun b ↦ (b.childType, b.ds, b.dt)) i
                (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ)
                (by
                  have hrat := hact.ratio_le
                  rw [hvars'] at hrat
                  simpa [List.map_map, Function.comp_def] using hrat)
              simpa [List.map_map, Function.comp_def] using hr
            have hchild_sum :=
              (hsum_mul bs ▸ htime_bs).trans (mul_le_mul_of_nonneg_left hpot (by positivity))
            push_cast at hnode_le hchild_sum ⊢
            linarith

/-- Exactness of `enumMonotone3CNF`: on any `t`-threshold monotone 3-CNF `F` in family `i`,
the returned list contains precisely the `t`-transversals of `F`. -/
theorem mem_enumMonotone3CNF_iff [LinearOrder α] {F : MonotoneCNF α} {i : FormulaType} {t : ℕ}
    (hk : F.IsKCNF 3) (ht : F.IsThreshold t) (hfam : F.InFamily i) (γ : Finset α) :
    γ ∈ (enumMonotone3CNF F i t).ret ↔ γ ∈ F.transversals t :=
  (enumMonotone3CNF_spec_aux (3 * F.vars.card + i.rank) F i t rfl hk ht (Or.inr hfam)).1 γ

/-- Duplicate-freedom of `enumMonotone3CNF`. -/
theorem enumMonotone3CNF_nodup [LinearOrder α] {F : MonotoneCNF α} {i : FormulaType} {t : ℕ}
    (hk : F.IsKCNF 3) (ht : F.IsThreshold t) (hfam : F.InFamily i) :
    (enumMonotone3CNF F i t).ret.Nodup :=
  (enumMonotone3CNF_spec_aux (3 * F.vars.card + i.rank) F i t rfl hk ht (Or.inr hfam)).2.1

/-- Honest output-size accounting: `enumMonotone3CNF` charges at least one tick per emitted
transversal. -/
theorem enumMonotone3CNF_length_le_time [LinearOrder α] {F : MonotoneCNF α} {i : FormulaType}
    {t : ℕ} (hk : F.IsKCNF 3) (ht : F.IsThreshold t) (hfam : F.InFamily i) :
    (enumMonotone3CNF F i t).ret.length ≤ (enumMonotone3CNF F i t).time :=
  (enumMonotone3CNF_spec_aux (3 * F.vars.card + i.rank) F i t rfl hk ht (Or.inr hfam)).2.2.1

/-- Worst-case running time of `enumMonotone3CNF`: at most
`9 * (n + 1) ^ 5 * phiBound i (3t - n) t` ticks. -/
theorem enumMonotone3CNF_time_le [LinearOrder α] {F : MonotoneCNF α} {i : FormulaType} {t : ℕ}
    (hk : F.IsKCNF 3) (ht : F.IsThreshold t) (hfam : F.InFamily i) :
    ((enumMonotone3CNF F i t).time : ℚ) ≤
      (9 * ((F.vars.card + 1) ^ 5 : ℚ)) *
        phiBound i (3 * (t : ℤ) - (F.vars.card : ℤ)) (t : ℤ) := by
  have h := (enumMonotone3CNF_spec_aux (3 * F.vars.card + i.rank) F i t rfl hk ht
    (Or.inr hfam)).2.2.2
  have hkr : i.rank ≤ 2 := rank_le_two i
  have hcoef : (3 * ((3 * F.vars.card + i.rank : ℕ) + 1) * (F.vars.card + 1) ^ 4 : ℚ) ≤
      9 * ((F.vars.card + 1) ^ 5 : ℚ) := by
    have h1 : ((3 * F.vars.card + i.rank : ℕ) + 1 : ℚ) ≤ 3 * ((F.vars.card : ℚ) + 1) := by
      exact_mod_cast (by omega : 3 * F.vars.card + i.rank + 1 ≤ 3 * (F.vars.card + 1))
    have h4 : (0 : ℚ) ≤ ((F.vars.card : ℚ) + 1) ^ 4 := by positivity
    have hpow : ((F.vars.card + 1 : ℚ) ^ 5) =
        ((F.vars.card + 1 : ℚ) ^ 4) * ((F.vars.card : ℚ) + 1) :=
      pow_succ _ 4
    rw [hpow]
    nlinarith
  exact h.trans (mul_le_mul_of_nonneg_right hcoef (phiBound_pos _ _ _).le)

/-! ### Propositional `Enum^+(3, t)` Wrapper on `CNF (Fin n)` -/

/-- Deterministic `TimeM`-instrumented algorithm for `Enum^+(3, t)` on propositional monotone
3-CNFs `φ : CNF (Fin n)` (`Introduction/intro.tex:20-21, 39-42`). -/
def enumMonotone3CNFList {n : ℕ} (φ : CNF (Fin n)) (t : ℕ) : TimeM ℕ (List (BitString n)) := do
  let ts ← enumMonotone3CNF (cnfToMonotoneCNF φ) .zero t
  return ts.map finsetToBitString

/-- Helper: `cnfToMonotoneCNF φ` satisfies `IsThreshold t` whenever `φ` is monotone and rejects
all inputs of weight `< t`. -/
private theorem cnfToMonotoneCNF_isThreshold_of_rejects {n t : ℕ} {φ : CNF (Fin n)}
    (hmono : IsMonotoneCNF φ)
    (hrej : ∀ y : BitString n, BitString.weight y < t → φ.eval y = false) :
    (cnfToMonotoneCNF φ).IsThreshold t := by
  rw [isThreshold_iff]
  intro T hTr
  by_contra hlt
  push Not at hlt
  have hev : φ.eval (finsetToBitString T) = true := by
    rw [eval_eq_true_iff_isTransversal hmono, bitStringSupport_finsetToBitString]
    exact hTr
  have hf := hrej (finsetToBitString T) (by simpa using hlt)
  simp [hev] at hf

/-- Exactness of `enumMonotone3CNFList`: on any monotone 3-CNF `φ` rejecting all inputs of weight
`< t`, `(enumMonotone3CNFList φ t).ret` enumerates exactly the satisfying assignments of `φ` of
weight `t`. -/
theorem mem_enumMonotone3CNFList_iff {n t : ℕ} {φ : CNF (Fin n)}
    (hmono : IsMonotoneCNF φ) (hk : IsKCNFList 3 φ)
    (hrej : ∀ y : BitString n, BitString.weight y < t → φ.eval y = false)
    (x : BitString n) :
    x ∈ (enumMonotone3CNFList φ t).ret ↔ φ.eval x = true ∧ BitString.weight x = t := by
  have hFk := cnfToMonotoneCNF_isKCNF hk
  have hFt := cnfToMonotoneCNF_isThreshold_of_rejects hmono hrej
  simp only [enumMonotone3CNFList, TimeM.ret_bind, TimeM.ret_pure, List.mem_map]
  constructor
  · rintro ⟨T, hT, rfl⟩
    have hTm := (mem_enumMonotone3CNF_iff hFk hFt (inFamily_zero _) T).mp hT
    obtain ⟨hTr, hTc⟩ := mem_transversals.mp hTm
    refine ⟨?_, by simpa using hTc⟩
    rw [eval_eq_true_iff_isTransversal hmono, bitStringSupport_finsetToBitString]
    exact hTr
  · rintro ⟨hev, hwx⟩
    refine ⟨bitStringSupport x, ?_, finsetToBitString_bitStringSupport x⟩
    rw [mem_enumMonotone3CNF_iff hFk hFt (inFamily_zero _), mem_transversals]
    exact ⟨(eval_eq_true_iff_isTransversal hmono x).mp hev, by simpa using hwx⟩

/-- Duplicate-freedom of `enumMonotone3CNFList`. -/
theorem enumMonotone3CNFList_nodup {n t : ℕ} {φ : CNF (Fin n)}
    (hmono : IsMonotoneCNF φ) (hk : IsKCNFList 3 φ)
    (hrej : ∀ y : BitString n, BitString.weight y < t → φ.eval y = false) :
    (enumMonotone3CNFList φ t).ret.Nodup := by
  have hFk := cnfToMonotoneCNF_isKCNF hk
  have hFt := cnfToMonotoneCNF_isThreshold_of_rejects hmono hrej
  simp only [enumMonotone3CNFList, TimeM.ret_bind, TimeM.ret_pure]
  exact (enumMonotone3CNF_nodup hFk hFt (inFamily_zero _)).map
    (Function.LeftInverse.injective bitStringSupport_finsetToBitString)

/-- Output-size accounting for `enumMonotone3CNFList`. -/
theorem enumMonotone3CNFList_length_le_time {n t : ℕ} {φ : CNF (Fin n)}
    (hmono : IsMonotoneCNF φ) (hk : IsKCNFList 3 φ)
    (hrej : ∀ y : BitString n, BitString.weight y < t → φ.eval y = false) :
    (enumMonotone3CNFList φ t).ret.length ≤ (enumMonotone3CNFList φ t).time := by
  have hFk := cnfToMonotoneCNF_isKCNF hk
  have hFt := cnfToMonotoneCNF_isThreshold_of_rejects hmono hrej
  simp only [enumMonotone3CNFList, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
    TimeM.time_pure, List.length_map, add_zero]
  exact enumMonotone3CNF_length_le_time hFk hFt (inFamily_zero _)

/-- Running time of `enumMonotone3CNFList` at `t = n / 2` (`Enum^+(3, ⌊n/2⌋)`): at most
`9 * (n + 1) ^ 5 * 6 ^ (n / 4)` ticks. -/
theorem enumMonotone3CNFList_half_time_le {n : ℕ} {φ : CNF (Fin n)}
    (hmono : IsMonotoneCNF φ) (hk : IsKCNFList 3 φ)
    (hrej : ∀ y : BitString n, BitString.weight y < n / 2 → φ.eval y = false) :
    ((enumMonotone3CNFList φ (n / 2)).time : ℝ) ≤
      9 * ((n + 1 : ℝ) ^ 5) * (6 : ℝ) ^ ((n : ℝ) / 4) := by
  have hFk := cnfToMonotoneCNF_isKCNF hk
  have hFt := cnfToMonotoneCNF_isThreshold_of_rejects hmono hrej
  simp only [enumMonotone3CNFList, TimeM.time_bind, TimeM.time_pure, add_zero]
  have hq := enumMonotone3CNF_time_le hFk hFt (i := .zero) (inFamily_zero _)
  have hvc_le : (cnfToMonotoneCNF φ).vars.card ≤ n := by
    simpa using card_le_card (subset_univ (cnfToMonotoneCNF φ).vars)
  -- Since `F.vars.card ≤ n`, `3 * t - F.vars.card ≥ 3 * t - n`, so `phiBound` is at most
  -- `phiBound .zero (3 * t - n) t` by `phiBound_mono_s`!
  have hmono_s : phiBound .zero (3 * ((n / 2 : ℕ) : ℤ) - ((cnfToMonotoneCNF φ).vars.card : ℤ))
      ((n / 2 : ℕ) : ℤ) ≤
      phiBound .zero (3 * ((n / 2 : ℕ) : ℤ) - (n : ℤ)) ((n / 2 : ℕ) : ℤ) :=
    phiBound_mono_s .zero (by omega) _
  have hq2 : ((enumMonotone3CNF (cnfToMonotoneCNF φ) .zero (n / 2)).time : ℚ) ≤
      (9 * ((n + 1 : ℚ) ^ 5)) * phiBound .zero (3 * ((n / 2 : ℕ) : ℤ) - (n : ℤ))
        ((n / 2 : ℕ) : ℤ) := by
    have hpow : (((cnfToMonotoneCNF φ).vars.card : ℚ) + 1) ^ 5 ≤ ((n : ℚ) + 1) ^ 5 := by
      gcongr
    have hphi_nn := (phiBound_pos .zero
      (3 * ((n / 2 : ℕ) : ℤ) - ((cnfToMonotoneCNF φ).vars.card : ℤ)) ((n / 2 : ℕ) : ℤ)).le
    exact hq.trans (mul_le_mul (by gcongr) hmono_s hphi_nn (by positivity))
  have hr : ((enumMonotone3CNF (cnfToMonotoneCNF φ) .zero (n / 2)).time : ℝ) ≤
      9 * ((n + 1 : ℝ) ^ 5) *
        (phiBound .zero (3 * ((n / 2 : ℕ) : ℤ) - (n : ℤ)) ((n / 2 : ℕ) : ℤ) : ℝ) := by
    exact_mod_cast hq2
  exact hr.trans (mul_le_mul_of_nonneg_left (phiBound_zero_half_le n) (by positivity))

end Papers.arxiv_2601_04072
