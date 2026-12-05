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
public import Papers.arxiv_2601_04072.UpperBoundPhi0Cases

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Computable Branching Selectors for Formula Types `0` and `1` (`Φ_0` and `Φ_1`)

This module defines the computable branching/promotion selectors `selectActionPhi0` and
`selectActionPhi1` (`UpperBounds/phi0.tex` and `UpperBounds/oneclause/phi1.tex`) and proves their
full `BranchActionSpec` soundness certificates.

## Main definitions

- `selectActionPhi0`: computable branching/promotion selector for cleaned monotone 3-CNFs in
  family `0`.
- `selectActionPhi1`: computable branching selector for cleaned monotone 3-CNFs in family `1`.

## Main results

- `selectActionPhi0_spec`, `selectActionPhi1_spec`: full `BranchActionSpec` soundness certificates
  for Types `0` and `1`.
-/

public section

namespace Papers.arxiv_2601_04072

open Finset MonotoneCNF

variable {α : Type*}

/-! ### Computable Selector for Type `0` -/

/-- Helper to extract the three smallest third-variables `c, d, e` from clauses `{a, b, x}` of a
3-uniform CNF when `3 ≤ F.codeg a b`. -/
private def thirdVarsOfPair [LinearOrder α] (F : MonotoneCNF α) (a b : α) : List α :=
  (F.vars.filter fun x ↦ x ≠ a ∧ x ≠ b ∧ {a, b, x} ∈ F.clauses).sort (· ≤ ·)

/-- Computable branching/promotion selector for a cleaned nonempty monotone 3-CNF `F` of Type `0`
(`UpperBounds/phi0.tex`). -/
def selectActionPhi0 [LinearOrder α] (F : MonotoneCNF α) : BranchAction α :=
  -- If `F` has any 2-clause, promote directly to Type `1`.
  if (findPair F.vars fun a b ↦ decide (a < b ∧ {a, b} ∈ F.clauses)).isSome then
    .promote .one
  -- P(0, 1): pair `(a, b)` with codegree `≥ 3`.
  else match findPair F.vars fun a b ↦ decide (a < b ∧ 3 ≤ F.codeg a b) with
  | some (a, b) =>
    match thirdVarsOfPair F a b with
    | c :: d :: e :: _ =>
      if (findClause F fun C ↦ decide (a ∈ C ∧ b ∉ C)).isNone then
        .branch [⟨{a}, {b}, .zero⟩, ⟨{b}, {a}, .zero⟩, ⟨{c, d, e}, {a, b}, .zero⟩]
      else if (findClause F fun C ↦ decide (b ∈ C ∧ a ∉ C)).isNone then
        .branch [⟨{b}, {a}, .zero⟩, ⟨{a}, {b}, .zero⟩, ⟨{c, d, e}, {a, b}, .zero⟩]
      else
        .branch [⟨{a}, ∅, .zero⟩, ⟨{b}, {a}, .one⟩, ⟨{c, d, e}, {a, b}, .zero⟩]
    | _ => .branch []
  | none =>
    -- P(0, 2): vertex `a` with degree `≥ 3`.
    match findFinset F.vars fun a ↦ decide (3 ≤ F.deg a) with
    | some a => .branch [⟨{a}, ∅, .zero⟩, ⟨∅, {a}, .three⟩]
    | none =>
      -- P(0, 3): pair `(a, b)` with codegree `≥ 2`.
      match findPair F.vars fun a b ↦ decide (a < b ∧ 2 ≤ F.codeg a b) with
      | some (a, b) => .branch [⟨{a}, {b}, .zero⟩, ⟨∅, {a}, .twoO⟩]
      | none =>
        -- P(0, 4): triangle configuration `{a, b, d}, {b, c, e}, {a, c, f}`.
        match findTriple F.vars fun a b c ↦
            decide (a < b ∧ b < c ∧
              (findFinset F.vars fun d ↦
                decide (d ∉ ({a, b, c} : Finset α) ∧ {a, b, d} ∈ F.clauses)).isSome ∧
              (findFinset F.vars fun e ↦
                decide (e ∉ ({a, b, c} : Finset α) ∧ {b, c, e} ∈ F.clauses)).isSome ∧
              (findFinset F.vars fun f ↦
                decide (f ∉ ({a, b, c} : Finset α) ∧ {a, c, f} ∈ F.clauses)).isSome) with
        | some (a, b, c) =>
          match findFinset F.vars fun d ↦
                decide (d ∉ ({a, b, c} : Finset α) ∧ {a, b, d} ∈ F.clauses),
              findFinset F.vars fun e ↦
                decide (e ∉ ({a, b, c} : Finset α) ∧ {b, c, e} ∈ F.clauses),
              findFinset F.vars fun f ↦
                decide (f ∉ ({a, b, c} : Finset α) ∧ {a, c, f} ∈ F.clauses) with
          | some d, some e, some f =>
            .branch
              [ ⟨{a, e}, {b, c}, .zero⟩
              , ⟨{b, f}, {a, c}, .zero⟩
              , ⟨{c, d}, {a, b}, .zero⟩
              , ⟨{a, b}, {c, e, f}, .zero⟩
              , ⟨{b, c}, {a, d, f}, .zero⟩
              , ⟨{a, c}, {b, d, e}, .zero⟩
              , ⟨{d, e, f}, {a, b, c}, .zero⟩ ]
          | _, _, _ => .branch []
        | none =>
          -- P(0, 5): `RefE` spine `{a, b, c}` where `deg a = deg b = deg c = 2`.
          match findTriple F.vars fun a b c ↦
              decide (a < b ∧ b < c ∧ {a, b, c} ∈ F.clauses ∧
                F.deg a = 2 ∧ F.deg b = 2 ∧ F.deg c = 2) with
          | some (a, b, c) =>
            match findClause F fun C ↦ decide (a ∈ C ∧ C ≠ {a, b, c}),
                findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b, c}),
                findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, b, c}) with
            | some Ca, some Cb, some Cc =>
              match twoElems (Ca.erase a), twoElems (Cb.erase b), twoElems (Cc.erase c) with
              | some (d, e), some (f, g), some (h, i) =>
                .branch
                  [ ⟨{a}, {b, c}, .twoD⟩
                  , ⟨{b}, {a, c}, .twoD⟩
                  , ⟨{c}, {a, b}, .twoD⟩
                  , ⟨{b, c}, {a, f, g, h, i}, .one⟩
                  , ⟨{a, c}, {b, d, e, h, i}, .one⟩
                  , ⟨{a, b}, {c, d, e, f, g}, .one⟩
                  , ⟨{a, b, c}, {d, e, f, g, h, i}, .zero⟩ ]
              | _, _, _ => .branch []
            | _, _, _ => .branch []
          | none =>
            -- P(0, 6): pick any 3-clause `{x, y, z}`; some variable has degree `1`.
            match findTriple F.vars fun x y z ↦
                decide (x < y ∧ y < z ∧ {x, y, z} ∈ F.clauses) with
            | some (x, y, z) =>
              let (a, b, c) :=
                if F.deg x = 1 then (x, y, z)
                else if F.deg y = 1 then (y, x, z)
                else (z, x, y)
              if F.deg b = 1 then
                .branch [⟨{c}, {a, b}, .zero⟩, ⟨{a}, {b, c}, .zero⟩, ⟨{b}, {a, c}, .zero⟩]
              else if F.deg c = 1 then
                .branch [⟨{b}, {a, c}, .zero⟩, ⟨{a}, {c, b}, .zero⟩, ⟨{c}, {a, b}, .zero⟩]
              else
                match findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b, c}),
                    findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, b, c}) with
                | some Cb, some Cc =>
                  match twoElems (Cb.erase b), twoElems (Cc.erase c) with
                  | some (d, e), some (f, g) =>
                    .branch
                      [ ⟨{a}, {b, c}, .twoD⟩
                      , ⟨{b}, {a, c}, .one⟩
                      , ⟨{c}, {a, b}, .one⟩
                      , ⟨{b, c}, {a, d, e, f, g}, .zero⟩ ]
                  | _, _ => .branch []
                | _, _ => .branch []
            | none => .branch []

/-- Soundness of `selectActionPhi0`: on every cleaned nonempty `t`-threshold monotone 3-CNF `F`,
`selectActionPhi0 F` satisfies `BranchActionSpec F .zero t`. -/
theorem selectActionPhi0_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hclean : F.IsClean3) (hne : F.clauses.Nonempty) (ht : F.IsThreshold t) :
    BranchActionSpec F .zero t (selectActionPhi0 F) := by
  obtain ⟨hk, hge2, -⟩ := isClean3_iff.mp hclean
  unfold selectActionPhi0
  -- Check for a 2-clause.
  cases h2c : findPair F.vars fun a b ↦ decide (a < b ∧ {a, b} ∈ F.clauses) with
  | some ab =>
    obtain ⟨a, b⟩ := ab
    simp only [Option.isSome_some, ↓reduceIte]
    obtain ⟨-, -, hspec⟩ := findPair_eq_some h2c
    simp only [decide_eq_true_eq] at hspec
    rw [branchActionSpec_promote_iff]
    refine ⟨by decide, ?_, phiBound_one_le_zero _ _⟩
    rw [inFamily_one_iff, hasType_one_iff]
    exact card_pos.mpr ⟨{a, b}, mem_twoClauses.mpr ⟨hspec.2, card_pair hspec.1.ne⟩⟩
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    -- `F` is 3-uniform.
    have huni : F.IsUniform 3 := by
      rw [isUniform_iff]
      intro C hC
      have hle := hk.card_le hC
      have hge := hge2 C hC
      by_contra hne3
      have hc2 : C.card = 2 := by omega
      obtain ⟨a, b, -, hab, rfl⟩ := twoElems_of_card_two hc2
      have hf := findPair_eq_none h2c (F.clauses_subset _ hC (by simp : a ∈ _))
        (F.clauses_subset _ hC (by simp : b ∈ _))
      simp [hab, hC] at hf
    -- P(0, 1)
    cases hp1 : findPair F.vars fun a b ↦ decide (a < b ∧ 3 ≤ F.codeg a b) with
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨haV, hbV, hspec⟩ := findPair_eq_some hp1
      simp only [decide_eq_true_eq] at hspec
      obtain ⟨hab_lt, hco3⟩ := hspec
      have hab : a ≠ b := hab_lt.ne
      -- Show `thirdVarsOfPair F a b` has length `≥ 3`.
      let W := F.vars.filter fun x ↦ x ≠ a ∧ x ≠ b ∧ {a, b, x} ∈ F.clauses
      have hWcard : 3 ≤ W.card := by
        have hsub : (F.clauses.filter fun C ↦ a ∈ C ∧ b ∈ C) ⊆ W.image (fun x ↦ {a, b, x}) := by
          intro C hC
          rw [mem_filter] at hC
          obtain ⟨x, hxa, hxb, rfl⟩ := card_three_insert_other (huni.card_eq hC.1) hab hC.2.1 hC.2.2
          exact mem_image.mpr ⟨x, mem_filter.mpr
            ⟨F.clauses_subset _ hC.1 (by simp), hxa, hxb, hC.1⟩, rfl⟩
        have hle := (card_le_card hsub).trans card_image_le
        rw [← codeg_eq] at hle
        omega
      have hlen : 3 ≤ (thirdVarsOfPair F a b).length := by
        simpa [thirdVarsOfPair, W, length_sort] using hWcard
      have hpw : (thirdVarsOfPair F a b).Pairwise (· < ·) := by
        exact W.sortedLT_sort.pairwise
      cases hW : thirdVarsOfPair F a b with
      | nil => simp [hW] at hlen
      | cons c l1 =>
        cases l1 with
        | nil => simp [hW] at hlen
        | cons d l2 =>
          cases l2 with
          | nil => simp [hW] at hlen
          | cons e rest =>
            rw [hW] at hpw
            have hcd : c < d := (List.pairwise_cons.mp hpw).1 d (by simp)
            have hce : c < e := (List.pairwise_cons.mp hpw).1 e (by simp)
            have hde : d < e := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 e (by simp)
            have hmemW : ∀ x ∈ ([c, d, e] : List α), x ≠ a ∧ x ≠ b ∧ {a, b, x} ∈ F.clauses := by
              intro x hx
              have : x ∈ W.sort (· ≤ ·) := by
                change x ∈ thirdVarsOfPair F a b
                rw [hW]
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
                rcases hx with rfl | rfl | rfl <;> simp
              exact (mem_filter.mp ((mem_sort (· ≤ ·)).mp this)).2
            obtain ⟨hca, hcb, hc1⟩ := hmemW c (by simp)
            obtain ⟨hda, hdb, hc2⟩ := hmemW d (by simp)
            obtain ⟨hea, heb, hc3⟩ := hmemW e (by simp)
            simp only [hW]
            cases hCa : findClause F fun C ↦ decide (a ∈ C ∧ b ∉ C) with
            | none =>
              simp only [Option.isNone_none, ↓reduceIte]
              have halways : ∀ C ∈ F.clauses, a ∈ C → b ∈ C := by
                intro C hC haC
                by_contra hbC
                have hf := findClause_eq_none hk hCa hC
                simp [haC, hbC] at hf
              exact branchActionSpec_branch_iff.mpr (branchSpec_phi0_1a ht hab hcd.ne hce.ne
                hde.ne hca hcb hda hdb hea heb hc1 hc2 hc3 halways)
            | some Ca =>
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hCaF, hCaP⟩ := findClause_eq_some hCa
              simp only [decide_eq_true_eq] at hCaP
              cases hCb : findClause F fun C ↦ decide (b ∈ C ∧ a ∉ C) with
              | none =>
                simp only [Option.isNone_none, ↓reduceIte]
                have halways : ∀ C ∈ F.clauses, b ∈ C → a ∈ C := by
                  intro C hC hbC
                  by_contra haC
                  have hf := findClause_eq_none hk hCb hC
                  simp [hbC, haC] at hf
                have hswap : ∀ x : α, ({a, b, x} : Finset α) = {b, a, x} := fun x ↦ by
                  ext z; simp [or_left_comm]
                have hc1' : {b, a, c} ∈ F.clauses := hswap c ▸ hc1
                have hc2' : {b, a, d} ∈ F.clauses := hswap d ▸ hc2
                have hc3' : {b, a, e} ∈ F.clauses := hswap e ▸ hc3
                have hspec' := branchSpec_phi0_1a ht hab.symm hcd.ne hce.ne hde.ne
                  hcb hca hdb hda heb hea hc1' hc2' hc3' halways
                have hpair_eq : ({b, a} : Finset α) = {a, b} := pair_comm b a
                exact branchActionSpec_branch_iff.mpr (by simpa [hpair_eq] using hspec')
              | some Cb =>
                simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
                exact branchActionSpec_branch_iff.mpr (branchSpec_phi0_1b hk hab hcd.ne hce.ne
                  hde.ne hca hcb hda hdb hea heb hc1 hc2 hc3 hCaF hCaP.1 hCaP.2)
    | none =>
      -- `F.NoPairInThree` holds!
      have hnp : F.NoPairInThree := by
        rw [noPairInThree_iff]
        intro u v huv
        rw [← codeg_eq]
        by_cases hu : u ∈ F.vars
        · by_cases hv : v ∈ F.vars
          · rcases lt_or_gt_of_ne huv with hlt | hgt
            · have hf := findPair_eq_none hp1 hu hv
              simp only [decide_eq_false_iff_not, not_and, not_le] at hf
              exact Nat.lt_succ_iff.mp (hf hlt)
            · have hf := findPair_eq_none hp1 hv hu
              simp only [decide_eq_false_iff_not, not_and, not_le] at hf
              have hcomm : F.codeg u v = F.codeg v u := by
                simp only [codeg_eq]; congr 1; ext C; simp [and_comm]
              rw [hcomm]
              exact Nat.lt_succ_iff.mp (hf hgt)
          · have hemp : F.clauses.filter (fun C ↦ u ∈ C ∧ v ∈ C) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro C hC
              rw [mem_filter] at hC
              exact hv (F.clauses_subset C hC.1 hC.2.2)
            rw [codeg_eq, hemp]; simp
        · have hemp : F.clauses.filter (fun C ↦ u ∈ C ∧ v ∈ C) = ∅ := by
            rw [eq_empty_iff_forall_notMem]; intro C hC
            rw [mem_filter] at hC
            exact hu (F.clauses_subset C hC.1 hC.2.1)
          rw [codeg_eq, hemp]; simp
      -- P(0, 2)
      cases hp2 : findFinset F.vars fun a ↦ decide (3 ≤ F.deg a) with
      | some a =>
        obtain ⟨haV, hdeg3⟩ := findFinset_eq_some hp2
        simp only [decide_eq_true_eq] at hdeg3
        rw [branchActionSpec_branch_iff]
        exact branchSpec_phi0_2 huni hnp haV hdeg3
      | none =>
        have hdeg2 : ∀ v : α, F.deg v ≤ 2 := by
          intro v
          by_cases hv : v ∈ F.vars
          · have hf := findFinset_eq_none hp2 hv
            simp only [decide_eq_false_iff_not, not_le] at hf
            omega
          · have hemp : F.clauses.filter (fun C ↦ v ∈ C) = ∅ := by
              rw [eq_empty_iff_forall_notMem]; intro C hC
              rw [mem_filter] at hC
              exact hv (F.clauses_subset C hC.1 hC.2)
            rw [deg_eq, hemp]; simp
        -- P(0, 3)
        cases hp3 : findPair F.vars fun a b ↦ decide (a < b ∧ 2 ≤ F.codeg a b) with
        | some ab =>
          obtain ⟨a, b⟩ := ab
          obtain ⟨-, -, hspec⟩ := findPair_eq_some hp3
          simp only [decide_eq_true_eq] at hspec
          rw [branchActionSpec_branch_iff]
          exact branchSpec_phi0_3 ht huni hnp hdeg2 hspec.1.ne hspec.2
        | none =>
          have hco1 : ∀ u v : α, u ≠ v → F.codeg u v ≤ 1 := by
            intro u v huv
            by_cases hu : u ∈ F.vars
            · by_cases hv : v ∈ F.vars
              · rcases lt_or_gt_of_ne huv with hlt | hgt
                · have hf := findPair_eq_none hp3 hu hv
                  simp only [decide_eq_false_iff_not, not_and, not_le] at hf
                  exact Nat.lt_succ_iff.mp (hf hlt)
                · have hf := findPair_eq_none hp3 hv hu
                  simp only [decide_eq_false_iff_not, not_and, not_le] at hf
                  have hcomm : F.codeg u v = F.codeg v u := by
                    simp only [codeg_eq]; congr 1; ext C; simp [and_comm]
                  rw [hcomm]
                  exact Nat.lt_succ_iff.mp (hf hgt)
              · have hemp : F.clauses.filter (fun C ↦ u ∈ C ∧ v ∈ C) = ∅ := by
                  rw [eq_empty_iff_forall_notMem]; intro C hC
                  rw [mem_filter] at hC
                  exact hv (F.clauses_subset C hC.1 hC.2.2)
                rw [codeg_eq, hemp]; simp
            · have hemp : F.clauses.filter (fun C ↦ u ∈ C ∧ v ∈ C) = ∅ := by
                rw [eq_empty_iff_forall_notMem]; intro C hC
                rw [mem_filter] at hC
                exact hu (F.clauses_subset C hC.1 hC.2.1)
              rw [codeg_eq, hemp]; simp
          -- P(0, 4)
          cases hp4 : findTriple F.vars fun a b c ↦
              decide (a < b ∧ b < c ∧
                (findFinset F.vars fun d ↦
                  decide (d ∉ ({a, b, c} : Finset α) ∧ {a, b, d} ∈ F.clauses)).isSome ∧
                (findFinset F.vars fun e ↦
                  decide (e ∉ ({a, b, c} : Finset α) ∧ {b, c, e} ∈ F.clauses)).isSome ∧
                (findFinset F.vars fun f ↦
                  decide (f ∉ ({a, b, c} : Finset α) ∧ {a, c, f} ∈ F.clauses)).isSome) with
          | some abc =>
            obtain ⟨a, b, c⟩ := abc
            obtain ⟨-, -, -, hspec⟩ := findTriple_eq_some hp4
            simp only [decide_eq_true_eq] at hspec
            obtain ⟨hab, hbc, hd_s, he_s, hf_s⟩ := hspec
            obtain ⟨d, hd_eq⟩ := Option.isSome_iff_exists.mp hd_s
            obtain ⟨e, he_eq⟩ := Option.isSome_iff_exists.mp he_s
            obtain ⟨f, hf_eq⟩ := Option.isSome_iff_exists.mp hf_s
            simp only [hd_eq, he_eq, hf_eq, branchActionSpec_branch_iff]
            have hd_p := (findFinset_eq_some hd_eq).2
            have he_p := (findFinset_eq_some he_eq).2
            have hf_p := (findFinset_eq_some hf_eq).2
            simp only [decide_eq_true_eq] at hd_p he_p hf_p
            exact branchSpec_phi0_4 ht hdeg2 hco1 hab.ne (hab.trans hbc).ne hbc.ne
              hd_p.1 he_p.1 hf_p.1 hd_p.2 he_p.2 hf_p.2
          | none =>
            -- `¬ F.ContainsTriangle` holds!
            have htri : ¬ F.ContainsTriangle := by
              rw [containsTriangle_iff]
              rintro ⟨x, y, z, d, e, f, hxy, hxz, hyz, hd, he, hf, h1, h2, h3⟩
              -- Sort `{x, y, z}` into `a < b < c`.
              have hcard3 : ({x, y, z} : Finset α).card = 3 := by
                rw [card_insert_of_notMem, card_pair hyz]; simp [hxy, hxz]
              have hlen : (({x, y, z} : Finset α).sort (· ≤ ·)).length = 3 := by
                rw [length_sort, hcard3]
              cases hs : ({x, y, z} : Finset α).sort (· ≤ ·) with
              | nil => simp [hs] at hlen
              | cons a l1 =>
                cases l1 with
                | nil => simp [hs] at hlen
                | cons b l2 =>
                  cases l2 with
                  | nil => simp [hs] at hlen
                  | cons c l3 =>
                    cases l3 with
                    | cons w ws => simp [hs] at hlen
                    | nil =>
                      have hpw : (({x, y, z} : Finset α).sort (· ≤ ·)).Pairwise (· < ·) := by
                        exact ({x, y, z} : Finset α).sortedLT_sort.pairwise
                      rw [hs] at hpw
                      have hab : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
                      have hbc : b < c :=
                        (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 c (by simp)
                      have hset : ({a, b, c} : Finset α) = {x, y, z} := by
                        ext w; rw [← mem_sort (· ≤ ·) (s := {x, y, z}), hs]; simp
                      have hpair_hit : ∀ u v : α, u ≠ v → u ∈ ({x, y, z} : Finset α) →
                          v ∈ ({x, y, z} : Finset α) →
                          (findFinset F.vars fun w ↦
                            decide (w ∉ ({a, b, c} : Finset α) ∧ {u, v, w} ∈ F.clauses)).isSome =
                              true := by
                        intro u v huv hu hv
                        suffices ∃ w ∈ F.vars, w ∉ ({a, b, c} : Finset α) ∧
                            {u, v, w} ∈ F.clauses by
                          obtain ⟨w, hwV, hwNot, hwC⟩ := this
                          cases hfind : findFinset F.vars fun w ↦
                              decide (w ∉ ({a, b, c} : Finset α) ∧ {u, v, w} ∈ F.clauses) with
                          | some _ => rfl
                          | none =>
                            have hf' := findFinset_eq_none hfind hwV
                            simp [hwNot, hwC] at hf'
                        have hpair : ∀ p q r : α, ({p, q, r} : Finset α) = {q, p, r} :=
                          fun p q r ↦ by ext w; simp [or_left_comm]
                        simp only [mem_insert, mem_singleton] at hu hv
                        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
                        · exact (huv rfl).elim
                        · exact ⟨d, F.clauses_subset _ h1 (by simp), hset ▸ hd, h1⟩
                        · exact ⟨f, F.clauses_subset _ h3 (by simp), hset ▸ hf, h3⟩
                        · exact ⟨d, F.clauses_subset _ h1 (by simp), hset ▸ hd, hpair v u d ▸ h1⟩
                        · exact (huv rfl).elim
                        · exact ⟨e, F.clauses_subset _ h2 (by simp), hset ▸ he, h2⟩
                        · exact ⟨f, F.clauses_subset _ h3 (by simp), hset ▸ hf, hpair v u f ▸ h3⟩
                        · exact ⟨e, F.clauses_subset _ h2 (by simp), hset ▸ he, hpair v u e ▸ h2⟩
                        · exact (huv rfl).elim
                      have ha_xyz : a ∈ ({x, y, z} : Finset α) := hset ▸ by simp
                      have hb_xyz : b ∈ ({x, y, z} : Finset α) := hset ▸ by simp
                      have hc_xyz : c ∈ ({x, y, z} : Finset α) := hset ▸ by simp
                      have hV_xyz : ∀ u ∈ ({x, y, z} : Finset α), u ∈ F.vars := by
                        intro u hu; simp only [mem_insert, mem_singleton] at hu
                        rcases hu with rfl | rfl | rfl
                        · exact F.clauses_subset _ h1 (by simp)
                        · exact F.clauses_subset _ h1 (by simp)
                        · exact F.clauses_subset _ h2 (by simp)
                      have hnone := findTriple_eq_none hp4 (hV_xyz a ha_xyz) (hV_xyz b hb_xyz)
                        (hV_xyz c hc_xyz)
                      have h1' := hpair_hit a b hab.ne ha_xyz hb_xyz
                      have h2' := hpair_hit b c hbc.ne hb_xyz hc_xyz
                      have h3' := hpair_hit a c (hab.trans hbc).ne ha_xyz hc_xyz
                      simp only [hab, hbc, h1', h2', h3', and_self, decide_true] at hnone
                      exact Bool.noConfusion hnone
            -- P(0, 5)
            cases hp5 : findTriple F.vars fun a b c ↦
                decide (a < b ∧ b < c ∧ {a, b, c} ∈ F.clauses ∧
                  F.deg a = 2 ∧ F.deg b = 2 ∧ F.deg c = 2) with
            | some abc =>
              obtain ⟨a, b, c⟩ := abc
              obtain ⟨-, -, -, hspec⟩ := findTriple_eq_some hp5
              simp only [decide_eq_true_eq] at hspec
              obtain ⟨hab, hbc, h0, hda2, hdb2, hdc2⟩ := hspec
              have hother : ∀ v : α, v ∈ ({a, b, c} : Finset α) → F.deg v = 2 →
                  ∃ S ∈ F.clauses, findClause F (fun C ↦ decide (v ∈ C ∧ C ≠ {a, b, c})) = some S ∧
                    v ∈ S ∧ S ≠ {a, b, c} := by
                intro v hv hdv
                cases hfC : findClause F fun C ↦ decide (v ∈ C ∧ C ≠ {a, b, c}) with
                | some S =>
                  obtain ⟨hSF, hSP⟩ := findClause_eq_some hfC
                  simp only [decide_eq_true_eq] at hSP
                  exact ⟨S, hSF, rfl, hSP.1, hSP.2⟩
                | none =>
                  exfalso
                  have hgt : 1 < (F.clauses.filter fun C ↦ v ∈ C).card := by rw [← deg_eq]; omega
                  obtain ⟨S, hS, hSne⟩ := Finset.exists_mem_ne hgt {a, b, c}
                  have hSF := (mem_filter.mp hS).1
                  have hvS := (mem_filter.mp hS).2
                  have hf' := findClause_eq_none hk hfC hSF
                  simp [hvS, hSne] at hf'
              obtain ⟨Ca, hCaF, hCa_eq, haCa, hCa_ne⟩ := hother a (by simp) hda2
              obtain ⟨Cb, hCbF, hCb_eq, hbCb, hCb_ne⟩ := hother b (by simp) hdb2
              obtain ⟨Cc, hCcF, hCc_eq, hcCc, hCc_ne⟩ := hother c (by simp) hdc2
              obtain ⟨d, e, hde_eq, hde_lt, hCa_er⟩ :=
                twoElems_of_card_two (by rw [card_erase_of_mem haCa, huni.card_eq hCaF])
              obtain ⟨f, g, hfg_eq, hfg_lt, hCb_er⟩ :=
                twoElems_of_card_two (by rw [card_erase_of_mem hbCb, huni.card_eq hCbF])
              obtain ⟨h, i, hhi_eq, hhi_lt, hCc_er⟩ :=
                twoElems_of_card_two (by rw [card_erase_of_mem hcCc, huni.card_eq hCcF])
              have hCa_set : Ca = {a, d, e} := by rw [← insert_erase haCa, hCa_er]
              have hCb_set : Cb = {b, f, g} := by rw [← insert_erase hbCb, hCb_er]
              have hCc_set : Cc = {c, h, i} := by rw [← insert_erase hcCc, hCc_er]
              have hd_na : d ≠ a := (mem_erase.mp (hCa_er ▸ mem_insert_self d {e})).1
              have he_na : e ≠ a :=
                (mem_erase.mp (hCa_er ▸ mem_insert_of_mem (mem_singleton_self e))).1
              have hf_nb : f ≠ b := (mem_erase.mp (hCb_er ▸ mem_insert_self f {g})).1
              have hg_nb : g ≠ b :=
                (mem_erase.mp (hCb_er ▸ mem_insert_of_mem (mem_singleton_self g))).1
              have hh_nc : h ≠ c := (mem_erase.mp (hCc_er ▸ mem_insert_self h {i})).1
              have hi_nc : i ≠ c :=
                (mem_erase.mp (hCc_er ▸ mem_insert_of_mem (mem_singleton_self i))).1
              have hdisj_ab := lemma_Egraph huni hdeg2 hco1 htri h0 hCaF hCbF hab.ne
                (by simp) (by simp) haCa hbCb hCa_ne hCb_ne
              have hdisj_ac := lemma_Egraph huni hdeg2 hco1 htri h0 hCaF hCcF (hab.trans hbc).ne
                (by simp) (by simp) haCa hcCc hCa_ne hCc_ne
              have hdisj_bc := lemma_Egraph huni hdeg2 hco1 htri h0 hCbF hCcF hbc.ne
                (by simp) (by simp) hbCb hcCc hCb_ne hCc_ne
              rw [hCa_set, hCb_set] at hdisj_ab
              rw [hCa_set, hCc_set] at hdisj_ac
              rw [hCb_set, hCc_set] at hdisj_bc
              have hdist : ([a, b, c, d, e, f, g, h, i] : List α).Nodup := by
                have hne_ab : ∀ u ∈ ({a, d, e} : Finset α), ∀ v ∈ ({b, f, g} : Finset α), u ≠ v :=
                  fun u hu v hv heq ↦ Finset.disjoint_left.mp hdisj_ab hu (heq ▸ hv)
                have hne_ac : ∀ u ∈ ({a, d, e} : Finset α), ∀ v ∈ ({c, h, i} : Finset α), u ≠ v :=
                  fun u hu v hv heq ↦ Finset.disjoint_left.mp hdisj_ac hu (heq ▸ hv)
                have hne_bc : ∀ u ∈ ({b, f, g} : Finset α), ∀ v ∈ ({c, h, i} : Finset α), u ≠ v :=
                  fun u hu v hv heq ↦ Finset.disjoint_left.mp hdisj_bc hu (heq ▸ hv)
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, not_false_eq_true, and_true]
                exact ⟨⟨hab.ne, (hab.trans hbc).ne, hd_na.symm, he_na.symm,
                    hne_ab a (by simp) f (by simp), hne_ab a (by simp) g (by simp),
                    hne_ac a (by simp) h (by simp), hne_ac a (by simp) i (by simp)⟩,
                  ⟨hbc.ne, (hne_ab d (by simp) b (by simp)).symm,
                    (hne_ab e (by simp) b (by simp)).symm, hf_nb.symm, hg_nb.symm,
                    hne_bc b (by simp) h (by simp), hne_bc b (by simp) i (by simp)⟩,
                  ⟨(hne_ac d (by simp) c (by simp)).symm, (hne_ac e (by simp) c (by simp)).symm,
                    (hne_bc f (by simp) c (by simp)).symm, (hne_bc g (by simp) c (by simp)).symm,
                    hh_nc.symm, hi_nc.symm⟩,
                  ⟨hde_lt.ne, hne_ab d (by simp) f (by simp), hne_ab d (by simp) g (by simp),
                    hne_ac d (by simp) h (by simp), hne_ac d (by simp) i (by simp)⟩,
                  ⟨hne_ab e (by simp) f (by simp), hne_ab e (by simp) g (by simp),
                    hne_ac e (by simp) h (by simp), hne_ac e (by simp) i (by simp)⟩,
                  ⟨hfg_lt.ne, hne_bc f (by simp) h (by simp), hne_bc f (by simp) i (by simp)⟩,
                  ⟨hne_bc g (by simp) h (by simp), hne_bc g (by simp) i (by simp)⟩,
                  hhi_lt.ne⟩
              simp only [hCa_eq, hCb_eq, hCc_eq, hde_eq, hfg_eq, hhi_eq,
                branchActionSpec_branch_iff]
              exact branchSpec_phi0_5 ht hnp hdeg2 hdist h0 (hCa_set ▸ hCaF)
                (hCb_set ▸ hCbF) (hCc_set ▸ hCcF)
            | none =>
              -- P(0, 6): pick any clause `{x, y, z}`.
              cases hp6 : findTriple F.vars fun x y z ↦
                  decide (x < y ∧ y < z ∧ {x, y, z} ∈ F.clauses) with
              | none =>
                exfalso
                obtain ⟨C, hC⟩ := hne
                have hlen : (C.sort (· ≤ ·)).length = 3 := by rw [length_sort, huni.card_eq hC]
                cases hs : C.sort (· ≤ ·) with
                | nil => simp [hs] at hlen
                | cons x l1 =>
                  cases l1 with
                  | nil => simp [hs] at hlen
                  | cons y l2 =>
                    cases l2 with
                    | nil => simp [hs] at hlen
                    | cons z l3 =>
                      cases l3 with
                      | cons w ws => simp [hs] at hlen
                      | nil =>
                        have hpw : (C.sort (· ≤ ·)).Pairwise (· < ·) := by
                          exact C.sortedLT_sort.pairwise
                        rw [hs] at hpw
                        have hxy : x < y := (List.pairwise_cons.mp hpw).1 y (by simp)
                        have hyz : y < z :=
                          (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 z (by simp)
                        have hCeq : C = {x, y, z} := by
                          ext w; rw [← mem_sort (· ≤ ·), hs]; simp
                        subst hCeq
                        have hf := findTriple_eq_none hp6 (F.clauses_subset _ hC (by simp : x ∈ _))
                          (F.clauses_subset _ hC (by simp : y ∈ _))
                          (F.clauses_subset _ hC (by simp : z ∈ _))
                        simp [hxy, hyz, hC] at hf
              | some xyz =>
                obtain ⟨x, y, z⟩ := xyz
                obtain ⟨hxV, hyV, hzV, hspec⟩ := findTriple_eq_some hp6
                simp only [decide_eq_true_eq] at hspec
                obtain ⟨hxy, hyz, hxyz⟩ := hspec
                have hxz : x < z := hxy.trans hyz
                have hdx_ge : 1 ≤ F.deg x := by
                  rw [deg_eq]; exact card_pos.mpr ⟨{x, y, z}, mem_filter.mpr ⟨hxyz, by simp⟩⟩
                have hdy_ge : 1 ≤ F.deg y := by
                  rw [deg_eq]; exact card_pos.mpr ⟨{x, y, z}, mem_filter.mpr ⟨hxyz, by simp⟩⟩
                have hdz_ge : 1 ≤ F.deg z := by
                  rw [deg_eq]; exact card_pos.mpr ⟨{x, y, z}, mem_filter.mpr ⟨hxyz, by simp⟩⟩
                have hnot_all2 : ¬ (F.deg x = 2 ∧ F.deg y = 2 ∧ F.deg z = 2) := by
                  intro hall
                  have hf := findTriple_eq_none hp5 hxV hyV hzV
                  simp [hxy, hyz, hxyz, hall.1, hall.2.1, hall.2.2] at hf
                have hsome1 : F.deg x = 1 ∨ F.deg y = 1 ∨ F.deg z = 1 := by
                  have := hdeg2 x; have := hdeg2 y; have := hdeg2 z; omega
                -- Let `(a, b, c)` be the permutation putting a deg-1 variable first.
                set abc : α × α × α :=
                  if F.deg x = 1 then (x, y, z)
                  else if F.deg y = 1 then (y, x, z)
                  else (z, x, y)
                have habc_props :
                    let (a, b, c) := abc
                    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ {a, b, c} ∈ F.clauses ∧ F.deg a = 1 ∧
                    1 ≤ F.deg b ∧ 1 ≤ F.deg c := by
                  dsimp only [abc]
                  split_ifs with hx1 hy1
                  · exact ⟨hxy.ne, hxz.ne, hyz.ne, hxyz, hx1, hdy_ge, hdz_ge⟩
                  · have hcl : ({y, x, z} : Finset α) ∈ F.clauses := by
                      convert hxyz using 1; ext w; simp [or_left_comm]
                    exact ⟨hxy.ne.symm, hyz.ne, hxz.ne, hcl, hy1, hdx_ge, hdz_ge⟩
                  · have hz1 : F.deg z = 1 := by omega
                    have hcl : ({z, x, y} : Finset α) ∈ F.clauses := by
                      convert hxyz using 1; ext w; simp [or_comm, or_left_comm]
                    exact ⟨hxz.ne.symm, hyz.ne.symm, hxy.ne, hcl, hz1, hdx_ge, hdy_ge⟩
                rcases hpair_abc : abc with ⟨a, b, c⟩
                rw [hpair_abc] at habc_props
                obtain ⟨hab, hac, hbc, h0, hda1, hdb_ge, hdc_ge⟩ := habc_props
                dsimp only
                rw [show (if F.deg x = 1 then (x, y, z) else if F.deg y = 1 then (y, x, z)
                  else (z, x, y)) = (a, b, c) from hpair_abc]
                change BranchActionSpec F .zero t
                  (if F.deg b = 1 then
                    .branch [⟨{c}, {a, b}, .zero⟩, ⟨{a}, {b, c}, .zero⟩, ⟨{b}, {a, c}, .zero⟩]
                  else if F.deg c = 1 then
                    .branch [⟨{b}, {a, c}, .zero⟩, ⟨{a}, {c, b}, .zero⟩, ⟨{c}, {a, b}, .zero⟩]
                  else
                    match findClause F fun C ↦ decide (b ∈ C ∧ C ≠ {a, b, c}),
                        findClause F fun C ↦ decide (c ∈ C ∧ C ≠ {a, b, c}) with
                    | some Cb, some Cc =>
                      match twoElems (Cb.erase b), twoElems (Cc.erase c) with
                      | some (d, e), some (f, g) =>
                        .branch
                          [ ⟨{a}, {b, c}, .twoD⟩
                          , ⟨{b}, {a, c}, .one⟩
                          , ⟨{c}, {a, b}, .one⟩
                          , ⟨{b, c}, {a, d, e, f, g}, .zero⟩ ]
                      | _, _ => .branch []
                    | _, _ => .branch [])
                by_cases hdb1 : F.deg b = 1
                · simp only [hdb1, ↓reduceIte, branchActionSpec_branch_iff]
                  exact branchSpec_phi0_6b ht hab hac hbc h0 hda1.le hdb1.le
                · by_cases hdc1 : F.deg c = 1
                  · simp only [hdb1, hdc1, ↓reduceIte, branchActionSpec_branch_iff]
                    have h0' : ({a, c, b} : Finset α) ∈ F.clauses := by
                      convert h0 using 1; ext w; simp [or_comm]
                    exact branchSpec_phi0_6b ht hac hab hbc.symm h0' hda1.le hdc1.le
                  · simp only [hdb1, hdc1, ↓reduceIte]
                    have hdb2 : F.deg b = 2 := by have := hdeg2 b; omega
                    have hdc2 : F.deg c = 2 := by have := hdeg2 c; omega
                    have hother : ∀ v : α, F.deg v = 2 →
                        ∃ S ∈ F.clauses,
                          findClause F (fun C ↦ decide (v ∈ C ∧ C ≠ {a, b, c})) = some S ∧
                          v ∈ S ∧ S ≠ {a, b, c} := by
                      intro v hdv
                      cases hfC : findClause F fun C ↦ decide (v ∈ C ∧ C ≠ {a, b, c}) with
                      | some S =>
                        obtain ⟨hSF, hSP⟩ := findClause_eq_some hfC
                        simp only [decide_eq_true_eq] at hSP
                        exact ⟨S, hSF, rfl, hSP.1, hSP.2⟩
                      | none =>
                        exfalso
                        have hgt : 1 < (F.clauses.filter fun C ↦ v ∈ C).card := by
                          rw [← deg_eq]; omega
                        obtain ⟨S, hS, hSne⟩ := Finset.exists_mem_ne hgt {a, b, c}
                        have hSF := (mem_filter.mp hS).1
                        have hvS := (mem_filter.mp hS).2
                        have hf' := findClause_eq_none hk hfC hSF
                        simp [hvS, hSne] at hf'
                    obtain ⟨Cb, hCbF, hCb_eq, hbCb, hCb_ne⟩ := hother b hdb2
                    obtain ⟨Cc, hCcF, hCc_eq, hcCc, hCc_ne⟩ := hother c hdc2
                    obtain ⟨d, e, hde_eq, hde_lt, hCb_er⟩ :=
                      twoElems_of_card_two (by rw [card_erase_of_mem hbCb, huni.card_eq hCbF])
                    obtain ⟨f, g, hfg_eq, hfg_lt, hCc_er⟩ :=
                      twoElems_of_card_two (by rw [card_erase_of_mem hcCc, huni.card_eq hCcF])
                    have hCb_set : Cb = {b, d, e} := by rw [← insert_erase hbCb, hCb_er]
                    have hCc_set : Cc = {c, f, g} := by rw [← insert_erase hcCc, hCc_er]
                    have hd_nb : d ≠ b := (mem_erase.mp (hCb_er ▸ mem_insert_self d {e})).1
                    have he_nb : e ≠ b :=
                      (mem_erase.mp (hCb_er ▸ mem_insert_of_mem (mem_singleton_self e))).1
                    have hf_nc : f ≠ c := (mem_erase.mp (hCc_er ▸ mem_insert_self f {g})).1
                    have hg_nc : g ≠ c :=
                      (mem_erase.mp (hCc_er ▸ mem_insert_of_mem (mem_singleton_self g))).1
                    have hdisj_bc := lemma_Egraph huni hdeg2 hco1 htri h0 hCbF hCcF hbc
                      (by simp) (by simp) hbCb hcCc hCb_ne hCc_ne
                    rw [hCb_set, hCc_set] at hdisj_bc
                    have hna_Cb : a ∉ ({b, d, e} : Finset α) := fun haCb ↦
                      hCb_ne (eq_of_mem_deg_one hda1.le h0 (by simp) hCbF (hCb_set ▸ haCb))
                    have hna_Cc : a ∉ ({c, f, g} : Finset α) := fun haCc ↦
                      hCc_ne (eq_of_mem_deg_one hda1.le h0 (by simp) hCcF (hCc_set ▸ haCc))
                    have hne_bc : ∀ u ∈ ({b, d, e} : Finset α),
                        ∀ v ∈ ({c, f, g} : Finset α), u ≠ v :=
                      fun u hu v hv heq ↦ Finset.disjoint_left.mp hdisj_bc hu (heq ▸ hv)
                    have hdist : ([a, b, c, d, e, f, g] : List α).Nodup := by
                      simp only [mem_insert, mem_singleton, not_or] at hna_Cb hna_Cc
                      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                        not_or, List.nodup_nil, not_false_eq_true, and_true]
                      exact ⟨⟨hab, hac, hna_Cb.2.1, hna_Cb.2.2, hna_Cc.2.1, hna_Cc.2.2⟩,
                        ⟨hbc, hd_nb.symm, he_nb.symm, hne_bc b (by simp) f (by simp),
                          hne_bc b (by simp) g (by simp)⟩,
                        ⟨(hne_bc d (by simp) c (by simp)).symm,
                          (hne_bc e (by simp) c (by simp)).symm, hf_nc.symm, hg_nc.symm⟩,
                        ⟨hde_lt.ne, hne_bc d (by simp) f (by simp), hne_bc d (by simp) g (by simp)⟩,
                        ⟨hne_bc e (by simp) f (by simp), hne_bc e (by simp) g (by simp)⟩,
                        hfg_lt.ne⟩
                    simp only [hCb_eq, hCc_eq, hde_eq, hfg_eq, branchActionSpec_branch_iff]
                    exact branchSpec_phi0_6a ht hnp hdeg2 hdist h0 (hCb_set ▸ hCbF)
                      (hCc_set ▸ hCcF) hda1.le

/-! ### Computable Selector and Soundness for Type `1` (`UpperBounds/oneclause/phi1.tex`) -/

/-- Computable branching selector for a cleaned monotone 3-CNF `F` of Type `1`
(`UpperBounds/oneclause/phi1.tex`). -/
def selectActionPhi1 [LinearOrder α] (F : MonotoneCNF α) : BranchAction α :=
  match findPair F.vars fun a b ↦ decide (a < b ∧ {a, b} ∈ F.clauses) with
  | some (a, b) =>
    if F.deg a = 1 ∨ F.deg b = 1 then
      .branch [⟨{a}, {b}, .zero⟩, ⟨{b}, {a}, .zero⟩]
    else
      .branch [⟨{a}, ∅, .zero⟩, ⟨{b}, {a}, .one⟩]
  | none => .branch []

/-- Soundness of `selectActionPhi1`: on every cleaned `t`-threshold monotone 3-CNF `F` in family
`1`, `selectActionPhi1 F` satisfies `BranchActionSpec F .one t`. -/
theorem selectActionPhi1_spec [LinearOrder α] {F : MonotoneCNF α} {t : ℕ}
    (hclean : F.IsClean3) (ht : F.IsThreshold t) (hfam : F.InFamily .one) :
    BranchActionSpec F .one t (selectActionPhi1 F) := by
  obtain ⟨hk, -, hclut⟩ := isClean3_iff.mp hclean
  unfold selectActionPhi1
  cases h2c : findPair F.vars fun a b ↦ decide (a < b ∧ {a, b} ∈ F.clauses) with
  | none =>
    exfalso
    rw [inFamily_one_iff, hasType_one_iff] at hfam
    obtain ⟨C, hC2⟩ := card_pos.mp hfam
    obtain ⟨hCF, hCcard⟩ := mem_twoClauses.mp hC2
    obtain ⟨a, b, -, hab, rfl⟩ := twoElems_of_card_two hCcard
    have hf := findPair_eq_none h2c (F.clauses_subset _ hCF (by simp : a ∈ _))
      (F.clauses_subset _ hCF (by simp : b ∈ _))
    simp [hab, hCF] at hf
  | some ab =>
    obtain ⟨a, b⟩ := ab
    dsimp only
    obtain ⟨haV, hbV, hspec⟩ := findPair_eq_some h2c
    simp only [decide_eq_true_eq] at hspec
    obtain ⟨hab_lt, habF⟩ := hspec
    have hab : a ≠ b := hab_lt.ne
    split_ifs with hdeg1
    · -- Case `P(1, 1)`: `a` or `b` appears uniquely in `{a, b}`.
      rw [branchActionSpec_branch_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro br hbr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
        rcases hbr with rfl | rfl
        · exact validBranch_zero (by simp [haV]) (by simp [hbV])
            (disjoint_singleton.mpr hab) (by simp)
        · exact validBranch_zero (by simp [hbV]) (by simp [haV])
            (disjoint_singleton.mpr hab.symm) (by simp)
      · intro γ hγ
        obtain ⟨hTr, hcard⟩ := mem_transversals.mp hγ
        have hnotboth : ¬ (a ∈ γ ∧ b ∈ γ) := by
          rintro ⟨haγ, hbγ⟩
          rcases hdeg1 with hda | hdb
          · exact notMem_of_forall_mem_exists_other ht hγ (fun C hC haC ↦ by
              rw [eq_of_mem_deg_one hda.le habF (by simp) hC haC]
              exact ⟨b, by simp, hab.symm, hbγ⟩) haγ
          · exact notMem_of_forall_mem_exists_other ht hγ (fun C hC hbC ↦ by
              rw [eq_of_mem_deg_one hdb.le habF (by simp) hC hbC]
              exact ⟨a, by simp, hab, haγ⟩) hbγ
        by_cases haγ : a ∈ γ
        · exact ⟨⟨{a}, {b}, .zero⟩, by simp, singleton_subset_iff.mpr haγ,
            disjoint_singleton_left.mpr fun hbγ ↦ hnotboth ⟨haγ, hbγ⟩⟩
        · have hbγ : b ∈ γ := by
            obtain ⟨x, hxγ, hxC⟩ := hTr.hits habF
            simp only [mem_insert, mem_singleton] at hxC
            rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
          exact ⟨⟨{b}, {a}, .zero⟩, by simp, singleton_subset_iff.mpr hbγ,
            disjoint_singleton_left.mpr haγ⟩
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
          IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
        exact Branch.exclusive_left (x := a) (by simp) (by simp)
      · cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
          simp <;> norm_num [phiRatio_true, phiRatio_false]
    · -- Case `P(1, 2)`: both `a` and `b` appear in another clause besides `{a, b}`.
      push Not at hdeg1
      have hda_ge : 1 ≤ F.deg a := by
        rw [deg_eq]; exact card_pos.mpr ⟨{a, b}, mem_filter.mpr ⟨habF, by simp⟩⟩
      have hda2 : 1 < (F.clauses.filter fun C ↦ a ∈ C).card := by rw [← deg_eq]; omega
      obtain ⟨Ca, hCa, hCa_ne⟩ := Finset.exists_mem_ne hda2 {a, b}
      have hCaF : Ca ∈ F.clauses := (mem_filter.mp hCa).1
      have haCa : a ∈ Ca := (mem_filter.mp hCa).2
      have hbCa : b ∉ Ca := fun hbCa ↦ by
        have hsub : ({a, b} : Finset α) ⊆ Ca := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        exact hCa_ne ((isClutter_iff.mp hclut) {a, b} habF Ca hCaF hsub).symm
      rw [branchActionSpec_branch_iff]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro br hbr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbr
        rcases hbr with rfl | rfl
        · exact validBranch_zero (by simp [haV]) (empty_subset _)
            (disjoint_empty_right _) (by simp)
        · refine validBranch_one_of_clause (by simp [hbV]) (by simp [haV])
            (disjoint_singleton.mpr hab.symm) (by simp) hCaF
            (disjoint_singleton_right.mpr hbCa) ?_
          rw [sdiff_singleton_eq_erase, card_erase_of_mem haCa]
          have := hk.card_le hCaF
          omega
      · intro γ hγ
        obtain ⟨hTr, -⟩ := mem_transversals.mp hγ
        by_cases haγ : a ∈ γ
        · exact ⟨⟨{a}, ∅, .zero⟩, by simp, singleton_subset_iff.mpr haγ, disjoint_empty_left _⟩
        · have hbγ : b ∈ γ := by
            obtain ⟨x, hxγ, hxC⟩ := hTr.hits habF
            simp only [mem_insert, mem_singleton] at hxC
            rcases hxC with rfl | rfl <;> first | contradiction | exact hxγ
          exact ⟨⟨{b}, {a}, .one⟩, by simp, singleton_subset_iff.mpr hbγ,
            disjoint_singleton_left.mpr haγ⟩
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
          IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_self, and_true]
        exact Branch.exclusive_left (x := a) (by simp) (by simp)
      · cases ((3 * (t : ℤ) - (F.vars.card : ℤ)) % 2 == 0) <;>
          simp <;> norm_num [phiRatio_true, phiRatio_false]

end Papers.arxiv_2601_04072
