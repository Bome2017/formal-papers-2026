module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel González-Regadera, Raúl M. Falcón,
   María Dolores Frau, "Critical sets of Latin squares based on autoparatopisms",
   arXiv:2609.21532 (v1), https://arxiv.org/abs/2609.21532, DOI:
   https://doi.org/10.1007/s10623-026-01959-y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21532.Defs
public import Papers.arxiv_2609_21532.PowersAndOrbits

import Mathlib.Tactic.FinCases

/-!
# Order-`4` Bounds, Order-`3` Classification, and Appendix Table Witnesses

Formalization of the representative Latin squares, small-order classification, Line 151 erratum,
class `c_{3.10}` / Algorithm 1 (`k = 0`) witness, and class `c_{4.2.12}` table witness from
`arXiv:2609.21532v1` (*Critical sets of Latin squares based on autoparatopisms*), proved under
standard Lean axioms inside `namespace Papers.arxiv_2609_21532`:

- Representative Latin squares `latinSquare3`, `latinSquare4_1`, `latinSquare4_2` (`Figure 1`).
- Exact evaluation `latinSquare4_1.scs = 5` and explicit counterexample
  `not_forall_scsTheta_le_scsOrder_four` to the Line 151 claim that Table 1 (`scsOrder n`)
  upper-bounds `scsTheta Θ L`.
- Complete classification `fin3Square` / `latinSquare_fin_three_mem` of all `12` order-`3` Latin
  squares on `Fin 3`.
- Class `c_{3.10}` (Table 8, line 1383): empty critical set witness (`scsTheta = lcsTheta = 0`),
  Type II `(123)` vs `(132)` convention note, and `alg1PosSizes ≠ alg1Sizes` witness for
  Algorithm 1 (`k = 0`).
- Class `c_{4.2.12}` (Table 7, line 1162): printed `(13)(24)` non-membership witness and verified
  repaired autoparatopism `theta4_2_12_repair` with size-`1` critical set `{![0, 0, 0]}`.

## Main declarations

- `Papers.arxiv_2609_21532.latinSquare3`, `Papers.arxiv_2609_21532.latinSquare4_1`,
  `Papers.arxiv_2609_21532.latinSquare4_2`.
- `Papers.arxiv_2609_21532.latinSquare4_1_scs_eq_five`,
  `Papers.arxiv_2609_21532.not_forall_scsTheta_le_scsOrder_four`.
- `Papers.arxiv_2609_21532.fin3Square`, `Papers.arxiv_2609_21532.fin3Square_apply`,
  `Papers.arxiv_2609_21532.latinSquare_fin_three_mem`.
- `Papers.arxiv_2609_21532.theta3_10_printed`, `Papers.arxiv_2609_21532.theta3_10`,
  `Papers.arxiv_2609_21532.fixedLatinSquares_theta3_10`,
  `Papers.arxiv_2609_21532.thetaCriticalSets_theta3_10`,
  `Papers.arxiv_2609_21532.scsTheta_theta3_10`, `Papers.arxiv_2609_21532.lcsTheta_theta3_10`,
  `Papers.arxiv_2609_21532.alg1PosSizes_ne_alg1Sizes_theta3_10`.
- `Papers.arxiv_2609_21532.cycle0213`, `Papers.arxiv_2609_21532.theta4_2_12_printed`,
  `Papers.arxiv_2609_21532.theta4_2_12_repair`,
  `Papers.arxiv_2609_21532.criticalSet_theta4_2_12_repair`.

## Source correspondence

`main_arxiv.tex` (`arXiv:2609.21532v1`):
- Line 151 (`Table 1` upper-bound claim) and Figure `\label{Fig_MainClasses}` (`L_{4.1}`):
  `latinSquare4_1`, `latinSquare4_1_scs_eq_five`, `not_forall_scsTheta_le_scsOrder_four`.
- Algorithm `\label{alg_1}` (`k = 0`) and Table `\label{table2_app}` (`c_{3.10}`, line 1383):
  `latinSquare3`, `theta3_10_printed`, `theta3_10_printed_not_mem`, `theta3_10`,
  `fixedLatinSquares_theta3_10`, `isThetaCriticalSet_none_theta3_10`,
  `thetaCriticalSets_theta3_10`, `scsTheta_theta3_10`, `lcsTheta_theta3_10`,
  `alg1PosSizes_ne_alg1Sizes_theta3_10`.
- Table `\label{table1_app}` (`c_{4.2.12}`, line 1162) and Figure `\label{Fig_MainClasses}`
  (`L_{4.2}`): `latinSquare4_2`, `theta4_2_12_printed`, `theta4_2_12_printed_not_mem`,
  `theta4_2_12_repair`, `theta4_2_12_repair_mem_fixedLatinSquares`,
  `criticalSet_theta4_2_12_repair`.

## Formalization Notes

See `README.md#formalization-notes`:
- Line 151 fails at `n = 4` (`not_forall_scsTheta_le_scsOrder_four`).
- Algorithm 1 (`\label{alg_1}`, line 188) starts at `k = 1`, missing `k = 0` on `c_{3.10}`
  (`alg1PosSizes_ne_alg1Sizes_theta3_10`).
- Table 7 (`\label{table1_app}`, line 1162) prints `((23); ((13)(24), (34), (14)(23)))` for
  `c_{4.2.12}`, which is not an autoparatopism of `L_{4.2}` (`theta4_2_12_printed_not_mem`);
  the repaired permutation `(1324)` fixes `L_{4.2}` and admits `{![0, 0, 0]}`.
- Table 8 (`\label{table2_app}`, line 1383) reverses `3`-cycle notation relative to equation `(1)`
  (`theta3_10_printed_not_mem` vs `theta3_10`).
-/

public section

namespace Papers.arxiv_2609_21532

/-! ### Computable step-triple helpers -/

private def stepTriple3 {α : Type*} (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm α)
    (e : Fin 3 → α) : Fin 3 → α :=
  fun i ↦ f (π i) (e (π i))

private lemma ofPair_smul_eq_stepTriple3 {α : Type*} (π : Equiv.Perm (Fin 3))
    (f : Fin 3 → Equiv.Perm α) (e : Fin 3 → α) :
    Paratopism.ofPair π f • e = stepTriple3 π f e := by
  ext i; exact Paratopism.ofPair_smul_triple_apply π f e i

private lemma mem_fixedLatinSquares_iff_forall_step {α : Type*} [Finite α]
    (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm α) (L : LatinSquare α) :
    L ∈ fixedLatinSquares (Paratopism.ofPair π f) ↔
      ∀ r c : α,
        L (stepTriple3 π f ![r, c, L r c] 0) (stepTriple3 π f ![r, c, L r c] 1) =
          stepTriple3 π f ![r, c, L r c] 2 := by
  rw [mem_fixedLatinSquares_iff, mem_autoparatopismGroup_iff_tripleSet]
  constructor
  · intro h r c
    have hm : Paratopism.ofPair π f • ![r, c, L r c] ∈
        (Paratopism.ofPair π f • ·) '' L.tripleSet :=
      ⟨![r, c, L r c], LatinSquare.mem_tripleSet_iff.mpr rfl, rfl⟩
    rw [h, LatinSquare.mem_tripleSet_iff, ofPair_smul_eq_stepTriple3] at hm
    exact hm
  · intro h
    refine Set.eq_of_subset_of_ncard_le ?_
      (by rw [Set.ncard_image_of_injective _ (MulAction.injective _)]) (Set.toFinite _)
    rintro _ ⟨e, he, rfl⟩
    have he' : e = ![e 0, e 1, L (e 0) (e 1)] :=
      finThree_ext rfl rfl (LatinSquare.mem_tripleSet_iff.mp he).symm
    dsimp only
    rw [he', LatinSquare.mem_tripleSet_iff, ofPair_smul_eq_stepTriple3]
    exact h (e 0) (e 1)

private lemma mem_autoparatopismGroup_iff_step {α : Type*} [Finite α]
    (π : Equiv.Perm (Fin 3)) (f : Fin 3 → Equiv.Perm α) (L : LatinSquare α) :
    Paratopism.ofPair π f ∈ autoparatopismGroup L ↔
      ∀ r c : α,
        L (stepTriple3 π f ![r, c, L r c] 0) (stepTriple3 π f ![r, c, L r c] 1) =
          stepTriple3 π f ![r, c, L r c] 2 :=
  (mem_fixedLatinSquares_iff).symm.trans (mem_fixedLatinSquares_iff_forall_step π f L)

/-! ### Representative Latin squares of orders $3$ and $4$ and the Line 151 erratum -/

/-- The cyclic order-`3` Latin square $L_3 = \mathbb{Z}_3$ on `Fin 3`. -/
def latinSquare3 : LatinSquare (Fin 3) :=
  LatinSquare.ofIsLatinRectangle (L := ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]])
    (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩)

@[simp]
lemma latinSquare3_apply (r c : Fin 3) :
    latinSquare3 r c = (![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] : Fin 3 → Fin 3 → Fin 3) r c := by
  rfl

/-- The Klein-four order-`4` Latin square $L_{4.1} = \mathbb{Z}_2 \times \mathbb{Z}_2$ on
`Fin 4`. -/
def latinSquare4_1 : LatinSquare (Fin 4) :=
  LatinSquare.ofIsLatinRectangle
    (L := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]])
    (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩)

@[simp]
lemma latinSquare4_1_apply (r c : Fin 4) :
    latinSquare4_1 r c =
      (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] :
        Fin 4 → Fin 4 → Fin 4) r c := by
  rfl

/-- The non-group representative order-`4` Latin square $L_{4.2}$ on `Fin 4`. -/
def latinSquare4_2 : LatinSquare (Fin 4) :=
  LatinSquare.ofIsLatinRectangle
    (L := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]])
    (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩)

@[simp]
lemma latinSquare4_2_apply (r c : Fin 4) :
    latinSquare4_2 r c =
      (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 1, 0], ![3, 2, 0, 1]] :
        Fin 4 → Fin 4 → Fin 4) r c := by
  rfl

private def interSwapPairs : Fin 12 → Fin 4 × Fin 4 × Fin 4 × Fin 4
  | 0 => (0, 1, 0, 1) | 1 => (0, 1, 2, 3) | 2 => (0, 2, 0, 2) | 3 => (0, 2, 1, 3)
  | 4 => (0, 3, 0, 3) | 5 => (0, 3, 1, 2) | 6 => (1, 2, 0, 3) | 7 => (1, 2, 1, 2)
  | 8 => (1, 3, 0, 2) | 9 => (1, 3, 1, 3) | 10 => (2, 3, 0, 1) | 11 => (2, 3, 2, 3)

private def interTable4_1 (i : Fin 12) (r c : Fin 4) : Fin 4 :=
  let (r₁, r₂, c₁, c₂) := interSwapPairs i
  if (r = r₁ ∨ r = r₂) ∧ (c = c₁ ∨ c = c₂) then
    latinSquare4_1 r (if c = c₁ then c₂ else c₁)
  else latinSquare4_1 r c

private def witnessTable4_1 (i : Fin 20) : Fin 4 → Fin 4 → Fin 4 :=
  match i.val with
  | 0 => interTable4_1 0 | 1 => interTable4_1 1 | 2 => interTable4_1 2
  | 3 => interTable4_1 3 | 4 => interTable4_1 4 | 5 => interTable4_1 5
  | 6 => interTable4_1 6 | 7 => interTable4_1 7 | 8 => interTable4_1 8
  | 9 => interTable4_1 9 | 10 => interTable4_1 10 | 11 => interTable4_1 11
  | 12 => ![![0, 2, 3, 1], ![3, 1, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3]]
  | 13 => ![![0, 3, 1, 2], ![2, 1, 3, 0], ![3, 0, 2, 1], ![1, 2, 0, 3]]
  | 14 => ![![1, 2, 0, 3], ![3, 0, 2, 1], ![2, 1, 3, 0], ![0, 3, 1, 2]]
  | 15 => ![![1, 3, 2, 0], ![2, 0, 1, 3], ![0, 2, 3, 1], ![3, 1, 0, 2]]
  | 16 => ![![2, 0, 1, 3], ![1, 3, 2, 0], ![3, 1, 0, 2], ![0, 2, 3, 1]]
  | 17 => ![![2, 1, 3, 0], ![0, 3, 1, 2], ![1, 2, 0, 3], ![3, 0, 2, 1]]
  | 18 => ![![3, 0, 2, 1], ![1, 2, 0, 3], ![0, 3, 1, 2], ![2, 1, 3, 0]]
  | _ => ![![3, 1, 0, 2], ![0, 2, 3, 1], ![2, 0, 1, 3], ![1, 3, 2, 0]]

private lemma witnessTable4_1_isLatinRectangle (i : Fin 20) :
    IsLatinRectangle (witnessTable4_1 i) := by
  have hall : ∀ k : Fin 20, IsLatinRectangle (witnessTable4_1 k) := by
    simp only [isLatinRectangle_iff]; decide
  exact hall i

private def witnessSquare4_1 (i : Fin 20) : LatinSquare (Fin 4) :=
  LatinSquare.ofIsLatinRectangle (witnessTable4_1_isLatinRectangle i)

private lemma witnessSquare4_1_ne (i : Fin 20) : witnessSquare4_1 i ≠ latinSquare4_1 := by
  have hne : ∀ k : Fin 20,
      ∃ r c : Fin 4, witnessTable4_1 k r c ≠ latinSquare4_1 r c := by decide
  obtain ⟨r, c, hrc⟩ := hne i
  intro hEq
  exact hrc (congrFun (congrFun (congrArg LatinSquare.toFun hEq) r) c)

private def interHit (p : Fin 4 × Fin 4) : Finset (Fin 12) :=
  Finset.univ.filter fun i ↦ interTable4_1 i p.1 p.2 ≠ latinSquare4_1 p.1 p.2

private lemma interHit_card_eq_three (p : Fin 4 × Fin 4) : (interHit p).card = 3 := by
  have hall : ∀ q : Fin 4 × Fin 4, (interHit q).card = 3 := by decide
  exact hall p

private lemma interHit_union_card_le_five (r c₁ c₂ : Fin 4) (hc : c₁ ≠ c₂) :
    (interHit (r, c₁) ∪ interHit (r, c₂)).card ≤ 5 := by
  have hall : ∀ a b₁ b₂ : Fin 4,
      b₁ ≠ b₂ → (interHit (a, b₁) ∪ interHit (a, b₂)).card ≤ 5 := by decide
  exact hall r c₁ c₂ hc

private lemma witnessTable4_1_covers_tuple (a b c d : Fin 4) :
    ∃ i : Fin 20,
      witnessTable4_1 i 0 a = latinSquare4_1 0 a ∧
      witnessTable4_1 i 1 b = latinSquare4_1 1 b ∧
      witnessTable4_1 i 2 c = latinSquare4_1 2 c ∧
      witnessTable4_1 i 3 d = latinSquare4_1 3 d := by
  have hcov : ((List.finRange 4).all fun x₀ ↦
      (List.finRange 4).all fun x₁ ↦
      (List.finRange 4).all fun x₂ ↦
      (List.finRange 4).all fun x₃ ↦
      (List.finRange 20).any fun i ↦
        witnessTable4_1 i 0 x₀ == latinSquare4_1 0 x₀ &&
        witnessTable4_1 i 1 x₁ == latinSquare4_1 1 x₁ &&
        witnessTable4_1 i 2 x₂ == latinSquare4_1 2 x₂ &&
        witnessTable4_1 i 3 x₃ == latinSquare4_1 3 x₃) = true := by decide
  simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange, Bool.and_eq_true,
    beq_iff_eq, and_assoc, true_and, true_implies] at hcov
  exact hcov a b c d

private lemma five_le_filledCellCount_of_isDefiningSet_4_1
    {P : Fin 4 → Fin 4 → Option (Fin 4)} (hP : LatinSquare.IsDefiningSet P latinSquare4_1) :
    5 ≤ LatinSquare.filledCellCount P := by
  by_contra hlt
  have hcard_le : (LatinSquare.filledCells P).card ≤ 4 := by
    rw [← LatinSquare.filledCellCount_def]; omega
  obtain ⟨_, hExt, hUniq⟩ := LatinSquare.isDefiningSet_iff.mp hP
  have hcov : (LatinSquare.filledCells P).biUnion interHit = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro i
    by_contra hnot
    have hExtI : PartialExtends P (witnessSquare4_1 ⟨i.val, by omega⟩) := fun r c s hs ↦ by
      have hL := hExt r c s hs
      have hni : i ∉ interHit (r, c) := fun hi ↦
        hnot (Finset.mem_biUnion.mpr ⟨(r, c), LatinSquare.mem_filledCells_iff.mpr (by simp [hs]),
          hi⟩)
      simp only [interHit, Finset.mem_filter, Finset.mem_univ, true_and, Classical.not_not] at hni
      have htab : witnessTable4_1 ⟨i.val, by omega⟩ r c = interTable4_1 i r c := by
        rcases i with ⟨v, hv⟩
        match v with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
        | _ + 12 => omega
      exact (htab.trans hni).trans hL
    exact witnessSquare4_1_ne ⟨i.val, by omega⟩ (hUniq _ hExtI)
  have hrow_uniq : ∀ r c₁ c₂ : Fin 4,
      (r, c₁) ∈ LatinSquare.filledCells P → (r, c₂) ∈ LatinSquare.filledCells P → c₁ = c₂ := by
    intro r c₁ c₂ h₁ h₂
    by_contra hcne
    have hsub : LatinSquare.filledCells P ⊆
        {(r, c₁), (r, c₂)} ∪ (LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}) := by
      intro x hx
      by_cases hx1 : x = (r, c₁) ∨ x = (r, c₂)
      · exact Finset.mem_union_left _ (by simp [hx1])
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, by simp [hx1]⟩)
    have hrem : (LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}).card ≤ 2 := by
      have hpair : ({(r, c₁), (r, c₂)} : Finset (Fin 4 × Fin 4)) ⊆ LatinSquare.filledCells P := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 : ({(r, c₁), (r, c₂)} : Finset (Fin 4 × Fin 4)).card = 2 :=
        Finset.card_pair (fun h ↦ hcne (congrArg Prod.snd h))
      rw [Finset.card_sdiff_of_subset hpair, h2]; omega
    have hle12 : (Finset.univ : Finset (Fin 12)).card ≤ 11 := by
      calc
        (Finset.univ : Finset (Fin 12)).card
            = ((LatinSquare.filledCells P).biUnion interHit).card := by rw [hcov]
        _ ≤ (({(r, c₁), (r, c₂)} ∪
              (LatinSquare.filledCells P \ {(r, c₁), (r, c₂)})).biUnion interHit).card :=
            Finset.card_le_card (Finset.biUnion_subset_biUnion_of_subset_left _ hsub)
        _ ≤ (interHit (r, c₁) ∪ interHit (r, c₂)).card +
              ((LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}).biUnion interHit).card := by
            rw [Finset.union_biUnion, Finset.biUnion_insert, Finset.singleton_biUnion]
            exact Finset.card_union_le _ _
        _ ≤ 5 + (LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}).card * 3 := by
            refine Nat.add_le_add (interHit_union_card_le_five r c₁ c₂ hcne) ?_
            calc
              ((LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}).biUnion interHit).card
                  ≤ ∑ p ∈ LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}, (interHit p).card :=
                  Finset.card_biUnion_le
              _ = (LatinSquare.filledCells P \ {(r, c₁), (r, c₂)}).card * 3 := by
                  simp [interHit_card_eq_three]
        _ ≤ 11 := by omega
    have h12 : (Finset.univ : Finset (Fin 12)).card = 12 := by decide
    omega
  have hrow_ex : ∀ r : Fin 4, ∃ c : Fin 4, (r, c) ∈ LatinSquare.filledCells P := by
    intro r
    by_contra hno
    push Not at hno
    have hsub : (LatinSquare.filledCells P).image Prod.fst ⊆ Finset.univ.erase r := by
      intro x hx
      simp only [Finset.mem_image, Prod.exists] at hx
      obtain ⟨a, c, hx, rfl⟩ := hx
      exact Finset.mem_erase.mpr ⟨fun hEq ↦ hno c (hEq ▸ hx), Finset.mem_univ _⟩
    have hinj : Set.InjOn Prod.fst (LatinSquare.filledCells P : Set (Fin 4 × Fin 4)) := by
      intro ⟨r₁, c₁⟩ h₁ ⟨r₂, c₂⟩ h₂ hrEq
      dsimp only at hrEq
      subst hrEq
      exact Prod.ext rfl (hrow_uniq r₁ c₁ c₂ h₁ h₂)
    have hcard3 : (LatinSquare.filledCells P).card ≤ 3 := by
      rw [← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card hsub).trans (by simp)
    have hle12 : (Finset.univ : Finset (Fin 12)).card ≤ 9 := by
      calc
        (Finset.univ : Finset (Fin 12)).card
            = ((LatinSquare.filledCells P).biUnion interHit).card := by rw [hcov]
        _ ≤ ∑ p ∈ LatinSquare.filledCells P, (interHit p).card := Finset.card_biUnion_le
        _ = (LatinSquare.filledCells P).card * 3 := by simp [interHit_card_eq_three]
        _ ≤ 9 := by omega
    have h12 : (Finset.univ : Finset (Fin 12)).card = 12 := by decide
    omega
  choose f hf using hrow_ex
  obtain ⟨k, h0, h1, h2, h3⟩ := witnessTable4_1_covers_tuple (f 0) (f 1) (f 2) (f 3)
  have hExtW : PartialExtends P (witnessSquare4_1 k) := fun r c s hs ↦ by
    have hmem : (r, c) ∈ LatinSquare.filledCells P :=
      LatinSquare.mem_filledCells_iff.mpr (by simp [hs])
    have hc : c = f r := hrow_uniq r c (f r) hmem (hf r)
    subst hc
    have hL : latinSquare4_1 r (f r) = s := hExt r (f r) s hs
    rw [← hL]
    change witnessTable4_1 k r (f r) = latinSquare4_1 r (f r)
    rcases r with ⟨v, hv⟩
    match v with
    | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | _ + 4 => omega
  exact witnessSquare4_1_ne k (hUniq (witnessSquare4_1 k) hExtW)

private def defSet5Table4_1 : Fin 4 → Fin 4 → Option (Fin 4) :=
  fun r c ↦ match r.val, c.val with
  | 0, 0 => some 0 | 0, 1 => some 1 | 1, 2 => some 3 | 2, 0 => some 2 | 3, 3 => some 0
  | _, _ => none

private lemma fin4_eq_of_ne :
    ∀ x s a b c : Fin 4, (s ≠ a ∧ s ≠ b ∧ s ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) →
      x ≠ a → x ≠ b → x ≠ c → x = s := by
  decide

private lemma isDefiningSet_defSet5Table4_1 :
    LatinSquare.IsDefiningSet defSet5Table4_1 latinSquare4_1 := by
  rw [LatinSquare.isDefiningSet_iff_partialExtends]
  refine ⟨?_, fun L' hExt ↦ ?_⟩
  · intro r c s hs
    revert hs; fin_cases r <;> fin_cases c <;> simp [defSet5Table4_1]
  · have e00 : L' 0 0 = 0 := hExt 0 0 0 rfl
    have e01 : L' 0 1 = 1 := hExt 0 1 1 rfl
    have e12 : L' 1 2 = 3 := hExt 1 2 3 rfl
    have e20 : L' 2 0 = 2 := hExt 2 0 2 rfl
    have e33 : L' 3 3 = 0 := hExt 3 3 0 rfl
    have e10 : L' 1 0 = 1 := fin4_eq_of_ne (L' 1 0) 1 0 2 3 (by decide)
      (fun h ↦ absurd (L'.col_injective 0 (h.trans e00.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 0 (h.trans e20.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 1 (h.trans e12.symm)) (by decide))
    have e30 : L' 3 0 = 3 := fin4_eq_of_ne (L' 3 0) 3 0 1 2 (by decide)
      (fun h ↦ absurd (L'.col_injective 0 (h.trans e00.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 0 (h.trans e10.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 0 (h.trans e20.symm)) (by decide))
    have e02 : L' 0 2 = 2 := fin4_eq_of_ne (L' 0 2) 2 0 1 3 (by decide)
      (fun h ↦ absurd (L'.row_injective 0 (h.trans e00.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 0 (h.trans e01.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 2 (h.trans e12.symm)) (by decide))
    have e03 : L' 0 3 = 3 := fin4_eq_of_ne (L' 0 3) 3 0 1 2 (by decide)
      (fun h ↦ absurd (L'.row_injective 0 (h.trans e00.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 0 (h.trans e01.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 0 (h.trans e02.symm)) (by decide))
    have e32 : L' 3 2 = 1 := fin4_eq_of_ne (L' 3 2) 1 0 2 3 (by decide)
      (fun h ↦ absurd (L'.row_injective 3 (h.trans e33.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 2 (h.trans e02.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 3 (h.trans e30.symm)) (by decide))
    have e31 : L' 3 1 = 2 := fin4_eq_of_ne (L' 3 1) 2 0 1 3 (by decide)
      (fun h ↦ absurd (L'.row_injective 3 (h.trans e33.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 3 (h.trans e32.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 3 (h.trans e30.symm)) (by decide))
    have e22 : L' 2 2 = 0 := fin4_eq_of_ne (L' 2 2) 0 1 2 3 (by decide)
      (fun h ↦ absurd (L'.col_injective 2 (h.trans e32.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 2 (h.trans e02.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 2 (h.trans e12.symm)) (by decide))
    have e23 : L' 2 3 = 1 := fin4_eq_of_ne (L' 2 3) 1 0 2 3 (by decide)
      (fun h ↦ absurd (L'.col_injective 3 (h.trans e33.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 2 (h.trans e20.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 3 (h.trans e03.symm)) (by decide))
    have e13 : L' 1 3 = 2 := fin4_eq_of_ne (L' 1 3) 2 0 1 3 (by decide)
      (fun h ↦ absurd (L'.col_injective 3 (h.trans e33.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 3 (h.trans e23.symm)) (by decide))
      (fun h ↦ absurd (L'.col_injective 3 (h.trans e03.symm)) (by decide))
    have e11 : L' 1 1 = 0 := fin4_eq_of_ne (L' 1 1) 0 1 2 3 (by decide)
      (fun h ↦ absurd (L'.row_injective 1 (h.trans e10.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 1 (h.trans e13.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 1 (h.trans e12.symm)) (by decide))
    have e21 : L' 2 1 = 3 := fin4_eq_of_ne (L' 2 1) 3 0 1 2 (by decide)
      (fun h ↦ absurd (L'.row_injective 2 (h.trans e22.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 2 (h.trans e23.symm)) (by decide))
      (fun h ↦ absurd (L'.row_injective 2 (h.trans e20.symm)) (by decide))
    refine LatinSquare.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ ?_
    match r, c with
    | 0, 0 => exact e00 | 0, 1 => exact e01 | 0, 2 => exact e02 | 0, 3 => exact e03
    | 1, 0 => exact e10 | 1, 1 => exact e11 | 1, 2 => exact e12 | 1, 3 => exact e13
    | 2, 0 => exact e20 | 2, 1 => exact e21 | 2, 2 => exact e22 | 2, 3 => exact e23
    | 3, 0 => exact e30 | 3, 1 => exact e31 | 3, 2 => exact e32 | 3, 3 => exact e33
    | _ + 4, _ | _, _ + 4 => omega

/-- Exact smallest critical-set size of $L_{4.1} = \mathbb{Z}_2 \times \mathbb{Z}_2$:
`latinSquare4_1.scs = 5`. -/
theorem latinSquare4_1_scs_eq_five : latinSquare4_1.scs = 5 := by
  have hle : latinSquare4_1.scs ≤ 5 := by
    obtain ⟨Q, _, hQ, hcnt⟩ :=
      exists_partialRefines_isThetaCriticalSet
        (isUniquelyThetaCompletableTo_one_iff.mpr isDefiningSet_defSet5Table4_1)
    have hcnt5 : LatinSquare.filledCellCount defSet5Table4_1 = 5 := by
      rw [LatinSquare.filledCellCount_def]
      decide
    rw [← scsTheta_one_eq_scs]
    exact (scsTheta_le_filledCellCount (mem_thetaCriticalSets_iff.mpr hQ)).trans
      (hcnt.trans_eq hcnt5)
  have hge : 5 ≤ latinSquare4_1.scs := by
    obtain ⟨P, hP, hcnt⟩ := LatinSquare.exists_isCriticalSet_filledCellCount_eq_scs latinSquare4_1
    rw [← hcnt]
    exact five_le_filledCellCount_of_isDefiningSet_4_1 (LatinSquare.isCriticalSet_iff.mp hP).1
  omega

/-- Counterexample showing that `LatinSquare.scsOrder 4` does not upper-bound `scsTheta 1 L` for
all order-`4` Latin squares: `LatinSquare.scsOrder 4 ≤ 4 < 5 = scsTheta 1 latinSquare4_1`. -/
theorem not_forall_scsTheta_le_scsOrder_four :
    ¬ (∀ L : LatinSquare (Fin 4),
        scsTheta (1 : Paratopism (Fin 4)) L ≤ LatinSquare.scsOrder 4) := by
  intro h
  have h5 : scsTheta (1 : Paratopism (Fin 4)) latinSquare4_1 ≤ LatinSquare.scsOrder 4 :=
    h latinSquare4_1
  rw [scsTheta_one_eq_scs, latinSquare4_1_scs_eq_five] at h5
  have h4 : LatinSquare.scsOrder 4 ≤ 4 := by
    simpa using LatinSquare.scsOrder_two_mul_le 2
  omega

/-! ### Complete classification of order-$3$ Latin squares -/

private def fin3Tables : Fin 12 → Fin 3 → Fin 3 → Fin 3
  | 0 => ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]]
  | 1 => ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]]
  | 2 => ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]
  | 3 => ![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]]
  | 4 => ![![1, 0, 2], ![0, 2, 1], ![2, 1, 0]]
  | 5 => ![![1, 0, 2], ![2, 1, 0], ![0, 2, 1]]
  | 6 => ![![1, 2, 0], ![0, 1, 2], ![2, 0, 1]]
  | 7 => ![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]]
  | 8 => ![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]]
  | 9 => ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]]
  | 10 => ![![2, 1, 0], ![0, 2, 1], ![1, 0, 2]]
  | 11 => ![![2, 1, 0], ![1, 0, 2], ![0, 2, 1]]

private lemma fin3Tables_isLatinRectangle (i : Fin 12) :
    IsLatinRectangle (fin3Tables i) := by
  have hall : ∀ k : Fin 12, IsLatinRectangle (fin3Tables k) := by
    simp only [isLatinRectangle_iff]; decide
  exact hall i

/-- Complete indexed enumeration of all `12` Latin squares on `Fin 3`. -/
def fin3Square (i : Fin 12) : LatinSquare (Fin 3) :=
  LatinSquare.ofIsLatinRectangle (fin3Tables_isLatinRectangle i)

/-- Explicit matrix evaluation of `fin3Square i r c`. -/
@[simp]
lemma fin3Square_apply (i : Fin 12) (r c : Fin 3) :
    fin3Square i r c =
      (match i.val with
      | 0 => ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]]
      | 1 => ![![0, 1, 2], ![2, 0, 1], ![1, 2, 0]]
      | 2 => ![![0, 2, 1], ![1, 0, 2], ![2, 1, 0]]
      | 3 => ![![0, 2, 1], ![2, 1, 0], ![1, 0, 2]]
      | 4 => ![![1, 0, 2], ![0, 2, 1], ![2, 1, 0]]
      | 5 => ![![1, 0, 2], ![2, 1, 0], ![0, 2, 1]]
      | 6 => ![![1, 2, 0], ![0, 1, 2], ![2, 0, 1]]
      | 7 => ![![1, 2, 0], ![2, 0, 1], ![0, 1, 2]]
      | 8 => ![![2, 0, 1], ![0, 1, 2], ![1, 2, 0]]
      | 9 => ![![2, 0, 1], ![1, 2, 0], ![0, 1, 2]]
      | 10 => ![![2, 1, 0], ![0, 2, 1], ![1, 0, 2]]
      | _ => ![![2, 1, 0], ![1, 0, 2], ![0, 2, 1]] : Fin 3 → Fin 3 → Fin 3) r c := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => rfl
  | _ + 12 => omega

private lemma fin3_third_eq :
    ∀ a b x y : Fin 3, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x = y := by decide

private lemma fin3_eq_of_corners (A B : LatinSquare (Fin 3))
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) : A = B := by
  have h02 : A 0 2 = B 0 2 := fin3_third_eq (A 0 0) (A 0 1) (A 0 2) (B 0 2)
    (fun h ↦ absurd (A.row_injective 0 h) (by decide))
    (fun h ↦ absurd (A.row_injective 0 h.symm) (by decide))
    (fun h ↦ absurd (A.row_injective 0 h.symm) (by decide))
    (h00 ▸ fun h ↦ absurd (B.row_injective 0 h.symm) (by decide))
    (h01 ▸ fun h ↦ absurd (B.row_injective 0 h.symm) (by decide))
  have h20 : A 2 0 = B 2 0 := fin3_third_eq (A 0 0) (A 1 0) (A 2 0) (B 2 0)
    (fun h ↦ absurd (A.col_injective 0 h) (by decide))
    (fun h ↦ absurd (A.col_injective 0 h.symm) (by decide))
    (fun h ↦ absurd (A.col_injective 0 h.symm) (by decide))
    (h00 ▸ fun h ↦ absurd (B.col_injective 0 h.symm) (by decide))
    (h10 ▸ fun h ↦ absurd (B.col_injective 0 h.symm) (by decide))
  have h11 : A 1 1 = B 1 1 := by
    by_cases hcb : A 1 0 = A 0 1
    · have ha12 : A 1 2 = A 0 0 := fin3_third_eq (A 0 1) (A 0 2) (A 1 2) (A 0 0)
        (fun e ↦ absurd (A.row_injective 0 e) (by decide))
        (hcb ▸ fun e ↦ absurd (A.row_injective 1 e) (by decide))
        (fun e ↦ absurd (A.col_injective 2 e) (by decide))
        (fun e ↦ absurd (A.row_injective 0 e.symm) (by decide))
        (fun e ↦ absurd (A.row_injective 0 e.symm) (by decide))
      have hb12 : B 1 2 = B 0 0 := fin3_third_eq (B 0 1) (B 0 2) (B 1 2) (B 0 0)
        (fun e ↦ absurd (B.row_injective 0 e) (by decide))
        ((h10 ▸ h01 ▸ hcb) ▸ fun e ↦ absurd (B.row_injective 1 e) (by decide))
        (fun e ↦ absurd (B.col_injective 2 e) (by decide))
        (fun e ↦ absurd (B.row_injective 0 e.symm) (by decide))
        (fun e ↦ absurd (B.row_injective 0 e.symm) (by decide))
      exact fin3_third_eq (A 0 0) (A 0 1) (A 1 1) (B 1 1)
        (fun h ↦ absurd (A.row_injective 0 h) (by decide))
        (fun h ↦ absurd (A.row_injective 1 (h.trans ha12.symm)) (by decide))
        (fun h ↦ absurd (A.col_injective 1 h.symm) (by decide))
        (h00 ▸ fun h ↦ absurd (B.row_injective 1 (h.trans hb12.symm)) (by decide))
        (h01 ▸ fun h ↦ absurd (B.col_injective 1 h.symm) (by decide))
    · exact fin3_third_eq (A 1 0) (A 0 1) (A 1 1) (B 1 1) hcb
        (fun h ↦ absurd (A.row_injective 1 h.symm) (by decide))
        (fun h ↦ absurd (A.col_injective 1 h.symm) (by decide))
        (h10 ▸ fun h ↦ absurd (B.row_injective 1 h.symm) (by decide))
        (h01 ▸ fun h ↦ absurd (B.col_injective 1 h.symm) (by decide))
  have h12 : A 1 2 = B 1 2 := fin3_third_eq (A 1 0) (A 1 1) (A 1 2) (B 1 2)
    (fun h ↦ absurd (A.row_injective 1 h) (by decide))
    (fun h ↦ absurd (A.row_injective 1 h.symm) (by decide))
    (fun h ↦ absurd (A.row_injective 1 h.symm) (by decide))
    (h10 ▸ fun h ↦ absurd (B.row_injective 1 h.symm) (by decide))
    (h11 ▸ fun h ↦ absurd (B.row_injective 1 h.symm) (by decide))
  have h21 : A 2 1 = B 2 1 := fin3_third_eq (A 0 1) (A 1 1) (A 2 1) (B 2 1)
    (fun h ↦ absurd (A.col_injective 1 h) (by decide))
    (fun h ↦ absurd (A.col_injective 1 h.symm) (by decide))
    (fun h ↦ absurd (A.col_injective 1 h.symm) (by decide))
    (h01 ▸ fun h ↦ absurd (B.col_injective 1 h.symm) (by decide))
    (h11 ▸ fun h ↦ absurd (B.col_injective 1 h.symm) (by decide))
  have h22 : A 2 2 = B 2 2 := fin3_third_eq (A 2 0) (A 2 1) (A 2 2) (B 2 2)
    (fun h ↦ absurd (A.row_injective 2 h) (by decide))
    (fun h ↦ absurd (A.row_injective 2 h.symm) (by decide))
    (fun h ↦ absurd (A.row_injective 2 h.symm) (by decide))
    (h20 ▸ fun h ↦ absurd (B.row_injective 2 h.symm) (by decide))
    (h21 ▸ fun h ↦ absurd (B.row_injective 2 h.symm) (by decide))
  refine LatinSquare.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ ?_
  match r, c with
  | 0, 0 => exact h00 | 0, 1 => exact h01 | 0, 2 => exact h02
  | 1, 0 => exact h10 | 1, 1 => exact h11 | 1, 2 => exact h12
  | 2, 0 => exact h20 | 2, 1 => exact h21 | 2, 2 => exact h22
  | _ + 3, _ | _, _ + 3 => omega

/-- Every `L : LatinSquare (Fin 3)` equals `fin3Square i` for some `i : Fin 12`. -/
theorem latinSquare_fin_three_mem (L : LatinSquare (Fin 3)) :
    ∃ i : Fin 12, L = fin3Square i := by
  have h01_ne : L 0 0 ≠ L 0 1 := fun h ↦ absurd (L.row_injective 0 h) (by decide)
  have h10_ne : L 0 0 ≠ L 1 0 := fun h ↦ absurd (L.col_injective 0 h) (by decide)
  rcases h0 : L 0 0 with ⟨a, ha⟩
  rcases h1 : L 0 1 with ⟨b, hb⟩
  rcases h2 : L 1 0 with ⟨c, hc⟩
  have h0' : L 0 0 = ⟨a, ha⟩ := h0
  have h1' : L 0 1 = ⟨b, hb⟩ := h1
  have h2' : L 1 0 = ⟨c, hc⟩ := h2
  match a, b, c with
  | 0, 0, _ | 1, 1, _ | 2, 2, _ => exact absurd (h0'.trans h1'.symm) h01_ne
  | 0, _, 0 | 1, _, 1 | 2, _, 2 => exact absurd (h0'.trans h2'.symm) h10_ne
  | 0, 1, 1 => exact ⟨0, fin3_eq_of_corners L (fin3Square 0) h0' h1' h2'⟩
  | 0, 1, 2 => exact ⟨1, fin3_eq_of_corners L (fin3Square 1) h0' h1' h2'⟩
  | 0, 2, 1 => exact ⟨2, fin3_eq_of_corners L (fin3Square 2) h0' h1' h2'⟩
  | 0, 2, 2 => exact ⟨3, fin3_eq_of_corners L (fin3Square 3) h0' h1' h2'⟩
  | 1, 0, 0 => exact ⟨4, fin3_eq_of_corners L (fin3Square 4) h0' h1' h2'⟩
  | 1, 0, 2 => exact ⟨5, fin3_eq_of_corners L (fin3Square 5) h0' h1' h2'⟩
  | 1, 2, 0 => exact ⟨6, fin3_eq_of_corners L (fin3Square 6) h0' h1' h2'⟩
  | 1, 2, 2 => exact ⟨7, fin3_eq_of_corners L (fin3Square 7) h0' h1' h2'⟩
  | 2, 0, 0 => exact ⟨8, fin3_eq_of_corners L (fin3Square 8) h0' h1' h2'⟩
  | 2, 0, 1 => exact ⟨9, fin3_eq_of_corners L (fin3Square 9) h0' h1' h2'⟩
  | 2, 1, 0 => exact ⟨10, fin3_eq_of_corners L (fin3Square 10) h0' h1' h2'⟩
  | 2, 1, 1 => exact ⟨11, fin3_eq_of_corners L (fin3Square 11) h0' h1' h2'⟩
  | _ + 3, _, _ | _, _ + 3, _ | _, _, _ + 3 => omega

/-! ### Class `c_{3.10}` (Table 8, line 1383) and Algorithm 1 `k = 0` erratum -/

/-- The paratopism `((0 1 2); ((1 2), 1, 1))` on `Fin 3`; under left composition, this does not
fix `latinSquare3`. -/
def theta3_10_printed : Paratopism (Fin 3) :=
  Paratopism.ofPair cycle012 ![Equiv.swap 1 2, 1, 1]

lemma theta3_10_printed_def :
    theta3_10_printed = Paratopism.ofPair cycle012 ![Equiv.swap 1 2, 1, 1] := by
  rfl

/-- `theta3_10_printed` does not belong to `autoparatopismGroup latinSquare3`. -/
theorem theta3_10_printed_not_mem : theta3_10_printed ∉ autoparatopismGroup latinSquare3 := by
  rw [theta3_10_printed_def, mem_autoparatopismGroup_iff_step]
  intro h
  have h01 := h 0 1
  rw [cycle012_def] at h01
  revert h01; decide

/-- Left-action autoparatopism `((0 2 1); ((1 2), 1, 1))` for class `c_{3.10}` of `latinSquare3`. -/
def theta3_10 : Paratopism (Fin 3) :=
  Paratopism.ofPair cycle012⁻¹ ![Equiv.swap 1 2, 1, 1]

lemma theta3_10_def :
    theta3_10 = Paratopism.ofPair cycle012⁻¹ ![Equiv.swap 1 2, 1, 1] := by
  rfl

/-- `latinSquare3` is the unique Latin square in `fixedLatinSquares theta3_10`. -/
theorem fixedLatinSquares_theta3_10 : fixedLatinSquares theta3_10 = {latinSquare3} := by
  ext L'
  rw [Set.mem_singleton_iff, theta3_10_def, mem_fixedLatinSquares_iff_forall_step]
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := latinSquare_fin_three_mem L'
    have hall : ∀ j : Fin 12,
        (∀ r c : Fin 3, fin3Square j
          (stepTriple3 cycle012⁻¹ ![Equiv.swap 1 2, 1, 1] ![r, c, fin3Square j r c] 0)
          (stepTriple3 cycle012⁻¹ ![Equiv.swap 1 2, 1, 1] ![r, c, fin3Square j r c] 1) =
          stepTriple3 cycle012⁻¹ ![Equiv.swap 1 2, 1, 1] ![r, c, fin3Square j r c] 2) →
        j = 0 := by
      rw [cycle012_def]; decide
    have h0 := hall i h
    subst h0; rfl
  · rintro rfl
    rw [cycle012_def]; decide

/-- The empty partial array is `theta3_10`-critical for `latinSquare3`. -/
theorem isThetaCriticalSet_none_theta3_10 :
    IsThetaCriticalSet theta3_10 (fun _ _ ↦ none) latinSquare3 := by
  rw [isThetaCriticalSet_iff_eraseCell, isUniquelyThetaCompletableTo_iff, isThetaCompletableTo_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, fun L' hL' _ ↦ ?_⟩, fun r c hrc ↦ by simp at hrc⟩
  · rw [isPartialLatinSquare_iff]; simp
  · rw [fixedLatinSquares_theta3_10]; rfl
  · intro r c s h; simp at h
  · rw [fixedLatinSquares_theta3_10, Set.mem_singleton_iff] at hL'
    exact hL'

/-- The empty partial array is the sole element of `thetaCriticalSets theta3_10 latinSquare3`. -/
theorem thetaCriticalSets_theta3_10 :
    thetaCriticalSets theta3_10 latinSquare3 = {fun _ _ ↦ none} := by
  ext P
  rw [mem_thetaCriticalSets_iff, Set.mem_singleton_iff]
  refine ⟨fun hP ↦ ?_, fun hEq ↦ hEq ▸ isThetaCriticalSet_none_theta3_10⟩
  by_contra hne
  have hRef : PartialRefines (fun _ _ ↦ none) P := fun r c s hs ↦ by simp at hs
  exact (isThetaCriticalSet_iff.mp hP).2 _ hRef (Ne.symm hne)
    (isUniquelyThetaCompletable_iff.mpr
      ⟨latinSquare3, (isThetaCriticalSet_iff.mp isThetaCriticalSet_none_theta3_10).1⟩)

/-- Class `c_{3.10}` has `scsTheta theta3_10 latinSquare3 = 0`. -/
theorem scsTheta_theta3_10 : scsTheta theta3_10 latinSquare3 = 0 := by
  rw [scsTheta_def, thetaCriticalSets_theta3_10, Set.image_singleton,
    LatinSquare.filledCellCount_none, csInf_singleton]

/-- Class `c_{3.10}` has `lcsTheta theta3_10 latinSquare3 = 0`. -/
theorem lcsTheta_theta3_10 : lcsTheta theta3_10 latinSquare3 = 0 := by
  rw [lcsTheta_def, thetaCriticalSets_theta3_10, Set.image_singleton,
    LatinSquare.filledCellCount_none, csSup_singleton]

/-- On `(theta3_10, latinSquare3)`, `0 ∈ alg1Sizes` while `0 ∉ alg1PosSizes`, so the positive-size
scan `alg1PosSizes` strictly misses size `0` relative to `alg1Sizes`. -/
theorem alg1PosSizes_ne_alg1Sizes_theta3_10 {E : Finset (Fin 3 → Fin 3)}
    (hE : IsOrbitTransversal theta3_10 latinSquare3 E) :
    alg1PosSizes theta3_10 latinSquare3 E ≠ alg1Sizes theta3_10 latinSquare3 E := by
  intro hEq
  have hspec : (0 : ℕ) ∈ criticalSetSizeSpectrum theta3_10 latinSquare3 :=
    mem_criticalSetSizeSpectrum_iff.mpr
      ⟨fun _ _ ↦ none, mem_thetaCriticalSets_iff.mpr isThetaCriticalSet_none_theta3_10,
        LatinSquare.filledCellCount_none⟩
  have hmem : (0 : ℕ) ∈ alg1Sizes theta3_10 latinSquare3 E := by
    rw [← Finset.mem_coe, coe_alg1Sizes_eq_criticalSetSizeSpectrum
      (by rw [fixedLatinSquares_theta3_10]; rfl) hE]
    exact hspec
  rw [← hEq, mem_alg1PosSizes_iff] at hmem
  omega

/-! ### Class `c_{4.2.12}` (Table 7, line 1162) erratum and repair -/

/-- The `4`-cycle `(0 2 1 3) ∈ S_4` (`1`-indexed `(1324)`). -/
def cycle0213 : Equiv.Perm (Fin 4) :=
  Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3

lemma cycle0213_def :
    cycle0213 = Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3 := by
  rfl

/-- The paratopism `((1 2); ((0 2)(1 3), (2 3), (0 3)(1 2)))` on `Fin 4`, which fails to fix
`latinSquare4_2`. -/
def theta4_2_12_printed : Paratopism (Fin 4) :=
  Paratopism.ofPair (Equiv.swap 1 2)
    ![Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2]

lemma theta4_2_12_printed_def :
    theta4_2_12_printed =
      Paratopism.ofPair (Equiv.swap 1 2)
        ![Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2] := by
  rfl

/-- `theta4_2_12_printed` does not belong to `autoparatopismGroup latinSquare4_2`. -/
theorem theta4_2_12_printed_not_mem : theta4_2_12_printed ∉ autoparatopismGroup latinSquare4_2 := by
  rw [theta4_2_12_printed_def, mem_autoparatopismGroup_iff_step]
  intro h
  have h20 := h 2 0
  revert h20; decide

/-- Repaired autoparatopism `((1 2); ((0 2 1 3), (2 3), (0 3)(1 2)))` for class `c_{4.2.12}` of
`latinSquare4_2` (1-indexed `((23); ((1324), (34), (14)(23)))`). -/
def theta4_2_12_repair : Paratopism (Fin 4) :=
  Paratopism.ofPair (Equiv.swap 1 2)
    ![cycle0213, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2]

lemma theta4_2_12_repair_def :
    theta4_2_12_repair =
      Paratopism.ofPair (Equiv.swap 1 2)
        ![cycle0213, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2] := by
  rfl

/-- `latinSquare4_2` is fixed by `theta4_2_12_repair`. -/
theorem theta4_2_12_repair_mem_fixedLatinSquares :
    latinSquare4_2 ∈ fixedLatinSquares theta4_2_12_repair := by
  rw [theta4_2_12_repair_def, mem_fixedLatinSquares_iff_forall_step, cycle0213_def]
  decide

private def altSquare4_2_12 : LatinSquare (Fin 4) :=
  LatinSquare.ofIsLatinRectangle
    (L := ![![1, 0, 3, 2], ![0, 1, 2, 3], ![3, 2, 0, 1], ![2, 3, 1, 0]])
    (isLatinRectangle_iff.mpr ⟨by decide, by decide⟩)

private lemma altSquare4_2_12_mem : altSquare4_2_12 ∈ fixedLatinSquares theta4_2_12_repair := by
  rw [theta4_2_12_repair_def, mem_fixedLatinSquares_iff_forall_step, cycle0213_def]
  decide

private lemma altSquare4_2_12_ne : altSquare4_2_12 ≠ latinSquare4_2 := by
  intro hEq
  have := congrFun (congrFun (congrArg LatinSquare.toFun hEq) 0) 0
  revert this; decide

/-- Under `theta4_2_12_repair`, the singleton `{![0, 0, 0]}` is a $\Theta$-critical set of
`latinSquare4_2`. -/
theorem criticalSet_theta4_2_12_repair :
    partialOfTripleSet {![0, 0, 0]} ∈ thetaCriticalSets theta4_2_12_repair latinSquare4_2 := by
  have hOA : IsPartialOrthogonalArray3 ({![0, 0, 0]} : Set (Fin 3 → Fin 4)) := by
    rw [isPartialOrthogonalArray3_iff]
    rintro i j hij e₁ rfl e₂ rfl _ _; rfl
  have hPTS : partialTripleSet (partialOfTripleSet ({![0, 0, 0]} : Set (Fin 3 → Fin 4))) =
      {![0, 0, 0]} := hOA.partialTripleSet_partialOfTripleSet
  rw [mem_thetaCriticalSets_iff, isThetaCriticalSet_iff_eraseCell]
  refine ⟨isUniquelyThetaCompletableTo_iff.mpr ⟨isThetaCompletableTo_iff.mpr
      ⟨hOA.isPartialLatinSquare_partialOfTripleSet, theta4_2_12_repair_mem_fixedLatinSquares,
        partialExtends_iff_partialTripleSet_subset.mpr (by
          rw [hPTS]; rintro x rfl; rw [LatinSquare.mem_tripleSet_iff]; decide)⟩,
      fun L' hL' hExt' ↦ ?_⟩, fun r c hrc ↦ ?_⟩
  · have hstep : ∀ a b : Fin 4,
        L' (stepTriple3 (Equiv.swap 1 2)
          ![cycle0213, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2] ![a, b, L' a b] 0)
          (stepTriple3 (Equiv.swap 1 2)
            ![cycle0213, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2] ![a, b, L' a b] 1) =
          stepTriple3 (Equiv.swap 1 2)
            ![cycle0213, Equiv.swap 2 3, Equiv.swap 0 3 * Equiv.swap 1 2] ![a, b, L' a b] 2 :=
      (mem_fixedLatinSquares_iff_forall_step _ _ L').mp (theta4_2_12_repair_def ▸ hL')
    have adv : ∀ (r c s r' c' s' : Fin 4),
        cycle0213 r = r' →
        ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 : Equiv.Perm (Fin 4)) s = c') →
        (Equiv.swap 2 3) c = s' → L' r c = s → L' r' c' = s' := by
      intro r c s r' c' s' hr hc hs hrc
      have hs' := hstep r c
      simp only [stepTriple3] at hs'
      change L' (cycle0213 r)
        ((Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2 : Equiv.Perm (Fin 4)) (L' r c)) =
        Equiv.swap 2 3 c at hs'
      rw [← hr, ← hc, ← hs, ← hrc, hs']
    have e00 : L' 0 0 = 0 :=
      hExt' 0 0 0 (mem_partialTripleSet_iff.mp (hPTS ▸ Set.mem_singleton _))
    have e23 : L' 2 3 = 0 := by
      refine adv 0 0 0 2 3 0 ?_ (by decide) (by decide) e00
      rw [cycle0213_def]; decide
    have e13 : L' 1 3 = 2 := by
      refine adv 2 3 0 1 3 2 ?_ (by decide) (by decide) e23
      rw [cycle0213_def]; decide
    have e31 : L' 3 1 = 2 := by
      refine adv 1 3 2 3 1 2 ?_ (by decide) (by decide) e13
      rw [cycle0213_def]; decide
    have e01 : L' 0 1 = 1 := by
      refine adv 3 1 2 0 1 1 ?_ (by decide) (by decide) e31
      rw [cycle0213_def]; decide
    have e22 : L' 2 2 = 1 := by
      refine adv 0 1 1 2 2 1 ?_ (by decide) (by decide) e01
      rw [cycle0213_def]; decide
    have e12 : L' 1 2 = 3 := by
      refine adv 2 2 1 1 2 3 ?_ (by decide) (by decide) e22
      rw [cycle0213_def]; decide
    have e30 : L' 3 0 = 3 := by
      refine adv 1 2 3 3 0 3 ?_ (by decide) (by decide) e12
      rw [cycle0213_def]; decide
    have e02_ne0 : L' 0 2 ≠ 0 := fun h ↦ absurd (L'.row_injective 0 (h.trans e00.symm)) (by decide)
    have e02_ne1 : L' 0 2 ≠ 1 := fun h ↦ absurd (L'.row_injective 0 (h.trans e01.symm)) (by decide)
    have e02_ne3 : L' 0 2 ≠ 3 := fun h ↦ by
      have e20 : L' 2 0 = 3 := by
        refine adv 0 2 3 2 0 3 ?_ (by decide) (by decide) h
        rw [cycle0213_def]; decide
      exact absurd (L'.col_injective 0 (e20.trans e30.symm)) (by decide)
    have e02 : L' 0 2 = 2 := by
      rcases h02 : L' 0 2 with ⟨v, hv⟩
      match v with
      | 0 => exact absurd h02 e02_ne0
      | 1 => exact absurd h02 e02_ne1
      | 2 => rfl
      | 3 => exact absurd h02 e02_ne3
      | _ + 4 => omega
    have e21 : L' 2 1 = 3 := by
      refine adv 0 2 2 2 1 3 ?_ (by decide) (by decide) e02
      rw [cycle0213_def]; decide
    have e10 : L' 1 0 = 1 := by
      refine adv 2 1 3 1 0 1 ?_ (by decide) (by decide) e21
      rw [cycle0213_def]; decide
    have e32 : L' 3 2 = 0 := by
      refine adv 1 0 1 3 2 0 ?_ (by decide) (by decide) e10
      rw [cycle0213_def]; decide
    have e03 : L' 0 3 = 3 := by
      refine adv 3 2 0 0 3 3 ?_ (by decide) (by decide) e32
      rw [cycle0213_def]; decide
    have e20 : L' 2 0 = 2 := by
      refine adv 0 3 3 2 0 2 ?_ (by decide) (by decide) e03
      rw [cycle0213_def]; decide
    have e11 : L' 1 1 = 0 := by
      refine adv 2 0 2 1 1 0 ?_ (by decide) (by decide) e20
      rw [cycle0213_def]; decide
    have e33 : L' 3 3 = 1 := by
      refine adv 1 1 0 3 3 1 ?_ (by decide) (by decide) e11
      rw [cycle0213_def]; decide
    refine LatinSquare.ext fun ⟨r, hr⟩ ⟨c, hc⟩ ↦ ?_
    match r, c with
    | 0, 0 => exact e00 | 0, 1 => exact e01 | 0, 2 => exact e02 | 0, 3 => exact e03
    | 1, 0 => exact e10 | 1, 1 => exact e11 | 1, 2 => exact e12 | 1, 3 => exact e13
    | 2, 0 => exact e20 | 2, 1 => exact e21 | 2, 2 => exact e22 | 2, 3 => exact e23
    | 3, 0 => exact e30 | 3, 1 => exact e31 | 3, 2 => exact e32 | 3, 3 => exact e33
    | _ + 4, _ | _, _ + 4 => omega
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hrc
    have hm : ![r, c, s] ∈ ({![0, 0, 0]} : Set (Fin 3 → Fin 4)) := by
      rw [← hPTS, mem_partialTripleSet_iff]; exact hs
    have h0 : r = 0 := congrFun hm 0
    have h1 : c = 0 := congrFun hm 1
    subst h0 h1
    refine ⟨altSquare4_2_12, altSquare4_2_12_mem, altSquare4_2_12_ne, fun u v w huv ↦ ?_⟩
    rw [LatinSquare.eraseCell_apply] at huv
    split_ifs at huv with huv0
    have huw : ![u, v, w] ∈ ({![0, 0, 0]} : Set (Fin 3 → Fin 4)) := by
      rw [← hPTS, mem_partialTripleSet_iff]; exact huv
    exact absurd ⟨congrFun huw 0, congrFun huw 1⟩ huv0

end Papers.arxiv_2609_21532
