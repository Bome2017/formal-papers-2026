module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stacie Baumann, Mika Olufemi, Stafford
   Yerger, "Embedding equitable (s,p)-edge-colorings of $K_n$", arXiv:2610.07546,
   https://arxiv.org/abs/2610.07546. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07546.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_07546.SingleAmalgamation

/-!
# Base `(3, 2)` Coloring and Equitable Chromatic Index Bouquet Cases

This module constructs an explicit equitable `(3, 2)`-edge-coloring `baseThreeTwoColoring b` of
`K_{2b + 1}`, proves general lower bounds and the non-existence of equitable `(p, p)`-edge-colorings
in the special parity regime `Even p ∧ n % (2 * p) = p + 1`, and constructs equitable
`(p, p)`-edge-colorings of `K_n` in the complementary regime via the single-vertex bouquet
detachment corollary `exists_topEdgeLabeling_of_bouquet` (and `Graph.bahmanianRodger_detachment`),
all under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.07546».baseThreeTwoColoring`,
  `Papers.«arxiv-2610.07546».baseThreeTwoColoring_def`,
  `Papers.«arxiv-2610.07546».baseThreeTwoColoring_get`,
  `Papers.«arxiv-2610.07546».isEquitableSPEdgeColoring_baseThreeTwo`: explicit equitable
  `(3, 2)`-edge-coloring on `K_{2b + 1}` for odd `b ≥ 1`, proved under standard Lean axioms.
- `Papers.«arxiv-2610.07546».p_le_card_of_isSPEdgeColoring`,
  `Papers.«arxiv-2610.07546».p_le_of_isEquitableSPEdgeColoring`,
  `Papers.«arxiv-2610.07546».le_equitableChromaticIndex_of_exists`: general lower bound `p ≤ s`
  and `p ≤ equitableChromaticIndex p n`, proved under standard Lean axioms.
- `Papers.«arxiv-2610.07546».not_exists_equitable_self_of_special`,
  `Papers.«arxiv-2610.07546».add_one_le_equitableChromaticIndex_of_special`: impossibility of
  equitable `(p, p)`-edge-colorings of `K_n` when `Even p ∧ n % (2 * p) = p + 1` and resulting
  `p + 1 ≤ equitableChromaticIndex p n` lower bound, proved under standard Lean axioms.
- `Papers.«arxiv-2610.07546».exists_equitable_self_of_not_special`,
  `Papers.«arxiv-2610.07546».equitableChromaticIndex_eq_of_not_special`: existence of an
  equitable `(p, p)`-edge-coloring and exact value `equitableChromaticIndex p n = p` when
  `1 ≤ p ≤ n - 1` and `¬ (Even p ∧ n % (2 * p) = p + 1)`.

## Source correspondence

Corresponds to `Paper-Arxiv.tex` Subsection 1.1
(`\label{subsectdefandprevresults}`, lines `178–195`), specifically Theorem `\label{mainlambda1}`
(lines `182–190`), together with the base `(3, 2)` coloring on `K_{2b + 1}` used to seed the
inductive embedding construction in Section 4 (lines `1685–1704`).
-/

public section

namespace Papers.arxiv_2610_07546

/-! ### Explicit base `(3, 2)` equitable edge-coloring of `K_{2b + 1}` -/

private def baseThreeTwoFun (b : ℕ) (u v : Fin (2 * b + 1)) : Fin 3 :=
  if u.1 = 0 then
    if v.1 ≤ b then 2 else 1
  else if u.1 ≤ b then
    if v.1 ≤ b then 2 else 0
  else
    if v.1 = 0 ∨ b < v.1 then 1 else 0

private lemma baseThreeTwoFun_symm (b : ℕ) (u v : Fin (2 * b + 1)) :
    baseThreeTwoFun b v u = baseThreeTwoFun b u v := by
  dsimp only [baseThreeTwoFun]
  split_ifs <;> first | rfl | omega

/-- Explicit symmetric `3`-edge-coloring of `K_{2b + 1}` obtained by partitioning the vertices into
`{0}`, `A = {1, …, b}`, and `B = {b + 1, …, 2b}`, coloring `{0} ∪ A` with `2`, `{0} ∪ B` with
`1`, and the cross edges between `A` and `B` with `0`. -/
def baseThreeTwoColoring (b : ℕ) : SimpleGraph.TopEdgeLabeling (Fin (2 * b + 1)) (Fin 3) :=
  SimpleGraph.EdgeLabeling.mk (fun u v _ ↦ baseThreeTwoFun b u v)
    (fun u v _ ↦ baseThreeTwoFun_symm b u v)

/-- Definitional expansion of `baseThreeTwoColoring`. -/
theorem baseThreeTwoColoring_def (b : ℕ) :
    baseThreeTwoColoring b =
      SimpleGraph.EdgeLabeling.mk
        (fun u v _ ↦
          if u.1 = 0 then (if v.1 ≤ b then 2 else 1)
          else if u.1 ≤ b then (if v.1 ≤ b then 2 else 0)
          else if v.1 = 0 ∨ b < v.1 then 1 else 0)
        (fun u v _ ↦ by split_ifs <;> first | rfl | omega) := by
  rfl

/-- Pointwise edge-color evaluation of `baseThreeTwoColoring`. -/
@[simp]
theorem baseThreeTwoColoring_get (b : ℕ) {u v : Fin (2 * b + 1)} (h : u ≠ v) :
    (baseThreeTwoColoring b).get u v h =
      if u.1 = 0 then (if v.1 ≤ b then 2 else 1)
      else if u.1 ≤ b then (if v.1 ≤ b then 2 else 0)
      else if v.1 = 0 ∨ b < v.1 then 1 else 0 := by
  rfl

private def setA (b : ℕ) : Finset (Fin (2 * b + 1)) :=
  Finset.univ.image fun k : Fin b ↦ ⟨k.1 + 1, by omega⟩

private lemma mem_setA (b : ℕ) (v : Fin (2 * b + 1)) :
    v ∈ setA b ↔ 1 ≤ v.1 ∧ v.1 ≤ b := by
  simp only [setA, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    dsimp
    omega
  · rintro ⟨hv1, hvb⟩
    refine ⟨⟨v.1 - 1, by omega⟩, Fin.ext ?_⟩
    dsimp
    omega

private lemma card_setA (b : ℕ) : (setA b).card = b := by
  rw [setA, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
    simp only [Fin.ext_iff] at h
    exact Fin.ext (by omega))]
  simp

private def setB (b : ℕ) : Finset (Fin (2 * b + 1)) :=
  Finset.univ.image fun k : Fin b ↦ ⟨b + 1 + k.1, by omega⟩

private lemma mem_setB (b : ℕ) (v : Fin (2 * b + 1)) :
    v ∈ setB b ↔ b < v.1 := by
  simp only [setB, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    dsimp
    omega
  · intro hbv
    refine ⟨⟨v.1 - (b + 1), by omega⟩, Fin.ext ?_⟩
    dsimp
    omega

private lemma card_setB (b : ℕ) : (setB b).card = b := by
  rw [setB, Finset.card_image_of_injective _ (fun k₁ k₂ h ↦ by
    simp only [Fin.ext_iff] at h
    exact Fin.ext (by omega))]
  simp

private def set0A (b : ℕ) : Finset (Fin (2 * b + 1)) :=
  Finset.univ.image (Fin.castLE (by omega : b + 1 ≤ 2 * b + 1))

private lemma mem_set0A (b : ℕ) (v : Fin (2 * b + 1)) :
    v ∈ set0A b ↔ v.1 ≤ b := by
  simp only [set0A, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    dsimp
    omega
  · intro hvb
    exact ⟨⟨v.1, by omega⟩, Fin.ext rfl⟩

private lemma card_set0A (b : ℕ) : (set0A b).card = b + 1 := by
  rw [set0A, Finset.card_image_of_injective _ (Fin.castLE_injective _)]
  simp

private def set0B (b : ℕ) : Finset (Fin (2 * b + 1)) :=
  Finset.univ \ setA b

private lemma mem_set0B (b : ℕ) (v : Fin (2 * b + 1)) :
    v ∈ set0B b ↔ v.1 = 0 ∨ b < v.1 := by
  simp only [set0B, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_setA]
  omega

private lemma card_set0B (b : ℕ) : (set0B b).card = b + 1 := by
  rw [set0B, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, card_setA]
  omega

private lemma colorIncidence_baseThreeTwo (b : ℕ) (u : Fin (2 * b + 1)) (c : Fin 3) :
    colorIncidence (baseThreeTwoColoring b) u c =
      ((Finset.univ : Finset (Fin (2 * b + 1))).filter fun v ↦
        u ≠ v ∧ baseThreeTwoFun b u v = c).card := by
  have hset : ((baseThreeTwoColoring b).labelGraph c).neighborSet u =
      (((Finset.univ : Finset (Fin (2 * b + 1))).filter fun v ↦
        u ≠ v ∧ baseThreeTwoFun b u v = c) : Set (Fin (2 * b + 1))) := by
    ext v
    simp [SimpleGraph.mem_neighborSet, SimpleGraph.TopEdgeLabeling.labelGraph_adj,
      baseThreeTwoColoring, SimpleGraph.EdgeLabeling.get_mk]
  rw [colorIncidence_def, hset, Set.ncard_coe_finset]

private lemma filter_eq_set {n : ℕ} (P : Fin n → Prop) [DecidablePred P] (S : Finset (Fin n))
    (hiff : ∀ v : Fin n, P v ↔ v ∈ S) :
    ((Finset.univ : Finset (Fin n)).filter P) = S := by
  ext v
  simpa using hiff v

/-- For every odd `b ≥ 1`, `baseThreeTwoColoring b` is an equitable `(3, 2)`-edge-coloring of
`K_{2b + 1}`, proved under standard Lean axioms. -/
theorem isEquitableSPEdgeColoring_baseThreeTwo {b : ℕ} (hb : 1 ≤ b) (hb_odd : Odd b) :
    IsEquitableSPEdgeColoring (⊤ : SimpleGraph (Fin (2 * b + 1))) 3 2
      (baseThreeTwoColoring b) := by
  refine isEquitableSPEdgeColoring_top_of_missing_one_const (t := 1) (b := b) le_rfl hb hb_odd
    (by simp) (by simp) (baseThreeTwoColoring b) fun u ↦ ?_
  by_cases hu0 : u.1 = 0
  · refine ⟨0, ?_, fun i hi ↦ ?_⟩
    · rw [colorIncidence_baseThreeTwo]
      have hemp : ((Finset.univ : Finset (Fin (2 * b + 1))).filter fun v ↦
          u ≠ v ∧ baseThreeTwoFun b u v = 0) = ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          not_and]
        intro _
        simp only [baseThreeTwoFun, hu0, ↓reduceIte]
        split_ifs <;> decide
      rw [hemp, Finset.card_empty]
    · fin_cases i
      · exact (hi rfl).elim
      · rw [colorIncidence_baseThreeTwo, filter_eq_set _ (setB b) (fun v ↦ by
          rw [mem_setB]
          simp only [baseThreeTwoFun, hu0, ↓reduceIte]
          constructor
          · rintro ⟨_, h⟩
            split_ifs at h with hvb
            · exact absurd h (by decide)
            · omega
          · intro hbv
            exact ⟨fun huv ↦ by rw [← huv] at hbv; omega,
              by simp only [show ¬ v.1 ≤ b by omega, ↓reduceIte]; rfl⟩),
          card_setB]
      · rw [colorIncidence_baseThreeTwo, filter_eq_set _ (setA b) (fun v ↦ by
          rw [mem_setA]
          simp only [baseThreeTwoFun, hu0, ↓reduceIte]
          constructor
          · rintro ⟨huv, h⟩
            split_ifs at h with hvb
            · have hv0 : v.1 ≠ 0 := fun hv ↦ huv (Fin.ext (hu0.trans hv.symm))
              omega
            · exact absurd h (by decide)
          · rintro ⟨hv1, hvb⟩
            exact ⟨fun huv ↦ by rw [← huv] at hv1; omega,
              by simp only [hvb, ↓reduceIte]; rfl⟩),
          card_setA]
  · by_cases hub : u.1 ≤ b
    · refine ⟨1, ?_, fun i hi ↦ ?_⟩
      · rw [colorIncidence_baseThreeTwo]
        have hemp : ((Finset.univ : Finset (Fin (2 * b + 1))).filter fun v ↦
            u ≠ v ∧ baseThreeTwoFun b u v = 1) = ∅ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          intro _
          simp only [baseThreeTwoFun, hu0, hub, ↓reduceIte]
          split_ifs <;> decide
        rw [hemp, Finset.card_empty]
      · fin_cases i
        · rw [colorIncidence_baseThreeTwo, filter_eq_set _ (setB b) (fun v ↦ by
            rw [mem_setB]
            simp only [baseThreeTwoFun, hu0, hub, ↓reduceIte]
            constructor
            · rintro ⟨_, h⟩
              split_ifs at h with hvb
              · exact absurd h (by decide)
              · omega
            · intro hbv
              exact ⟨fun huv ↦ by rw [← huv] at hbv; omega,
                by simp only [show ¬ v.1 ≤ b by omega, ↓reduceIte]; rfl⟩),
            card_setB]
        · exact (hi rfl).elim
        · rw [colorIncidence_baseThreeTwo, filter_eq_set _ ((set0A b).erase u) (fun v ↦ by
            rw [Finset.mem_erase, mem_set0A]
            simp only [baseThreeTwoFun, hu0, hub, ↓reduceIte]
            constructor
            · rintro ⟨huv, h⟩
              split_ifs at h with hvb
              · exact ⟨huv.symm, hvb⟩
              · exact absurd h (by decide)
            · rintro ⟨hvu, hvb⟩
              exact ⟨hvu.symm, by simp only [hvb, ↓reduceIte]; rfl⟩),
            Finset.card_erase_of_mem ((mem_set0A b u).mpr hub), card_set0A]
          omega
    · refine ⟨2, ?_, fun i hi ↦ ?_⟩
      · rw [colorIncidence_baseThreeTwo]
        have hemp : ((Finset.univ : Finset (Fin (2 * b + 1))).filter fun v ↦
            u ≠ v ∧ baseThreeTwoFun b u v = 2) = ∅ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
            not_and]
          intro _
          simp only [baseThreeTwoFun, hu0, hub, ↓reduceIte]
          split_ifs <;> decide
        rw [hemp, Finset.card_empty]
      · fin_cases i
        · rw [colorIncidence_baseThreeTwo, filter_eq_set _ (setA b) (fun v ↦ by
            rw [mem_setA]
            simp only [baseThreeTwoFun, hu0, hub, ↓reduceIte]
            constructor
            · rintro ⟨_, h⟩
              split_ifs at h with hv0b
              · exact absurd h (by decide)
              · omega
            · rintro ⟨hv1, hvb⟩
              exact ⟨fun huv ↦ by rw [← huv] at hvb; omega,
                by simp only [show ¬ (v.1 = 0 ∨ b < v.1) by omega, ↓reduceIte]; rfl⟩),
            card_setA]
        · rw [colorIncidence_baseThreeTwo, filter_eq_set _ ((set0B b).erase u) (fun v ↦ by
            rw [Finset.mem_erase, mem_set0B]
            simp only [baseThreeTwoFun, hu0, hub, ↓reduceIte]
            constructor
            · rintro ⟨huv, h⟩
              split_ifs at h with hv0b
              · exact ⟨huv.symm, hv0b⟩
              · exact absurd h (by decide)
            · rintro ⟨hvu, hv0b⟩
              exact ⟨hvu.symm, by simp only [hv0b, ↓reduceIte]; rfl⟩),
            Finset.card_erase_of_mem ((mem_set0B b u).mpr (Or.inr (by omega))), card_set0B]
          omega
        · exact (hi rfl).elim

/-! ### Lower bounds and special-case impossibility for `equitableChromaticIndex` -/

/-- Any `(s, p)`-edge-coloring on a nonempty vertex type with a finite color palette satisfies
`p ≤ s`. -/
theorem p_le_card_of_isSPEdgeColoring {V C : Type*} [Finite C] [Nonempty V]
    {G : SimpleGraph V} {s p : ℕ} {W : G.EdgeLabeling C}
    (hW : IsSPEdgeColoring G s p W) :
    p ≤ s := by
  obtain ⟨u⟩ := ‹Nonempty V›
  calc
    p = W.colorDegree u := (hW.colorDegree_eq u).symm
    _ ≤ Nat.card C := W.colorDegree_le_natCard u
    _ = s := hW.natCard_eq

/-- Any equitable `(s, p)`-edge-coloring of `K_n` with `0 < n` satisfies `p ≤ s`. -/
theorem p_le_of_isEquitableSPEdgeColoring {n s p : ℕ} (hn : 0 < n)
    {W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s)}
    (hW : IsEquitableSPEdgeColoring ⊤ s p W) :
    p ≤ s := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact p_le_card_of_isSPEdgeColoring hW.isSPEdgeColoring

/-- Whenever `0 < n` and `K_n` admits at least one equitable `(s, p)`-edge-coloring,
`p ≤ equitableChromaticIndex p n`. -/
theorem le_equitableChromaticIndex_of_exists {p n s : ℕ} (hn : 0 < n)
    (h : ∃ W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s),
      IsEquitableSPEdgeColoring ⊤ s p W) :
    p ≤ equitableChromaticIndex p n :=
  le_equitableChromaticIndex_of_forall ⟨s, h⟩ fun _ ⟨_, hW'⟩ ↦
    p_le_of_isEquitableSPEdgeColoring hn hW'

/-- When `1 ≤ p ≤ n - 1`, `p` is even, and `n ≡ p + 1 (mod 2p)`, `K_n` admits no equitable
`(p, p)`-edge-coloring, proved under standard Lean axioms. -/
theorem not_exists_equitable_self_of_special {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 1)
    (hs : Even p ∧ n % (2 * p) = p + 1) :
    ¬ ∃ W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin p),
      IsEquitableSPEdgeColoring ⊤ p p W := by
  classical
  rintro ⟨W, hW⟩
  obtain ⟨hp_even, hmod⟩ := hs
  let k := n / (2 * p)
  let q := 2 * k + 1
  have hn_eq : n = p * q + 1 := by
    have hdiv := Nat.div_add_mod n (2 * p)
    rw [hmod] at hdiv
    dsimp only [q, k]
    linarith
  have hodd_q : Odd q := ⟨k, rfl⟩
  have hodd_n : Odd n := by
    obtain ⟨t, rfl⟩ := hp_even
    refine ⟨t * q, ?_⟩
    rw [hn_eq]
    ring
  have hinc_const : ∀ (u : Fin n) (i : Fin p), colorIncidence W u i = q := by
    intro u i
    have huniv : W.incidentColorSet u = Set.univ := by
      refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ Set.finite_univ
      rw [Set.ncard_univ, Nat.card_fin]
      exact (hW.colorDegree_eq u).ge
    have hsum : ∑ c : Fin p, colorIncidence W u c = p * q := by
      have htot := (sum_colorIncidence_eq_degree W u).trans (SimpleGraph.IsRegularOfDegree.top u)
      rw [Fintype.card_fin] at htot
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hall_le : ∀ c : Fin p, colorIncidence W u c ≤ q := fun c ↦ by
        have hbal := hW.colorIncidence_le_add_one u
          (huniv.symm ▸ Set.mem_univ c) (huniv.symm ▸ Set.mem_univ i)
        omega
      have hsum_lt := Finset.sum_lt_sum (fun c _ ↦ hall_le c) ⟨i, Finset.mem_univ i, hlt⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_lt
      omega
    · have hall_ge : ∀ c : Fin p, q ≤ colorIncidence W u c := fun c ↦ by
        have hbal := hW.colorIncidence_le_add_one u
          (huniv.symm ▸ Set.mem_univ i) (huniv.symm ▸ Set.mem_univ c)
        omega
      have hsum_gt := Finset.sum_lt_sum (fun c _ ↦ hall_ge c) ⟨i, Finset.mem_univ i, hgt⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_gt
      omega
  let i₀ : Fin p := ⟨0, hp⟩
  have hsum_v : ∑ u : Fin n, colorIncidence W u i₀ = n * q := by
    simp [hinc_const]
  have hodd_sum : Odd (∑ u : Fin n, colorIncidence W u i₀) :=
    hsum_v ▸ hodd_n.mul hodd_q
  exact (Nat.not_even_iff_odd.mpr hodd_sum) (even_sum_vertices_colorIncidence W i₀)

/-- In the special regime `1 ≤ p ≤ n - 1`, `Even p`, and `n % (2 * p) = p + 1`, any witness
showing that `K_n` admits an equitable `(s, p)`-edge-coloring forces
`p + 1 ≤ equitableChromaticIndex p n`. -/
theorem add_one_le_equitableChromaticIndex_of_special {p n s : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 1)
    (hs : Even p ∧ n % (2 * p) = p + 1)
    (h : ∃ W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin s),
      IsEquitableSPEdgeColoring ⊤ s p W) :
    p + 1 ≤ equitableChromaticIndex p n := by
  refine le_equitableChromaticIndex_of_forall ⟨s, h⟩ fun s' hs' ↦ ?_
  obtain ⟨W', hW'⟩ := hs'
  have hle : p ≤ s' := p_le_of_isEquitableSPEdgeColoring (by omega) hW'
  have hne : s' ≠ p := by
    rintro rfl
    exact not_exists_equitable_self_of_special hp hpn hs ⟨W', hW'⟩
  omega

/-! ### Bouquet construction for the non-special case -/

/-- Whenever `1 ≤ p ≤ n - 1` and `¬ (Even p ∧ n % (2 * p) = p + 1)`, `K_n` admits an equitable
`(p, p)`-edge-coloring, constructed via the single-vertex bouquet detachment corollary
`exists_topEdgeLabeling_of_bouquet`. -/
theorem exists_equitable_self_of_not_special {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 1)
    (hns : ¬ (Even p ∧ n % (2 * p) = p + 1)) :
    ∃ W : SimpleGraph.TopEdgeLabeling (Fin n) (Fin p),
      IsEquitableSPEdgeColoring ⊤ p p W := by
  let q := (n - 1) / p
  let r := (n - 1) % p
  have hqr : p * q + r = n - 1 := Nat.div_add_mod (n - 1) p
  have hr_lt : r < p := Nat.mod_lt (n - 1) hp
  have hq_pos : 1 ≤ q := by
    rw [Nat.le_div_iff_mul_le hp, one_mul]
    exact hpn
  have hn2 : 2 ≤ n := by omega
  have hpn1 : p + 1 ≤ n := by omega
  have hchoose_mul : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hchoose_expand : 2 * n.choose 2 = p * q * n + r * n := by
    rw [hchoose_mul, ← hqr]
    ring
  let lo := (q * n + 1) / 2
  let hi := ((q + 1) * n) / 2
  have hlo_bounds : q * n ≤ 2 * lo ∧ 2 * lo ≤ q * n + 1 := by
    dsimp only [lo]
    omega
  have hhi_bounds : (q + 1) * n - 1 ≤ 2 * hi ∧ 2 * hi ≤ (q + 1) * n := by
    dsimp only [hi]
    omega
  have hr_pos_of_odd : (q * n) % 2 = 1 → 1 ≤ r := by
    intro hqn
    by_contra hr0
    have hr_eq : r = 0 := by omega
    have hn_eq : n = p * q + 1 := by omega
    have hq_odd : Odd q := by
      rw [Nat.odd_iff]
      by_contra hq0
      have hq2 : q % 2 = 0 := by omega
      have hmul : (q * n) % 2 = 0 := by
        rw [Nat.mul_mod, hq2, zero_mul, Nat.zero_mod]
      omega
    have hn_odd : Odd n := by
      rw [Nat.odd_iff]
      by_contra hn0
      have hn2m : n % 2 = 0 := by omega
      have hmul : (q * n) % 2 = 0 := by
        rw [Nat.mul_mod, hn2m, mul_zero, Nat.zero_mod]
      omega
    have hpq_even : Even (p * q) := by
      obtain ⟨m, hm⟩ := hn_odd
      exact ⟨m, by omega⟩
    have hp_even : Even p :=
      (Nat.even_mul.mp hpq_even).resolve_right (Nat.not_even_iff_odd.mpr hq_odd)
    have hp2 : 2 ≤ p := by
      obtain ⟨t, rfl⟩ := hp_even
      omega
    obtain ⟨k, hk_eq⟩ := hq_odd
    have hn_mod : n % (2 * p) = p + 1 := by
      have hn_rw : n = (p + 1) + (2 * p) * k := by
        rw [hn_eq, hk_eq]
        ring
      rw [hn_rw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact hns ⟨hp_even, hn_mod⟩
  have hp_lo_le : p * lo ≤ n.choose 2 := by
    have h2 : 2 * (p * lo) ≤ 2 * n.choose 2 := by
      rcases Nat.mod_two_eq_zero_or_one (q * n) with hev | hodd
      · have hlo_eq : 2 * lo = q * n := by
          dsimp only [lo]
          omega
        calc
          2 * (p * lo) = p * (2 * lo) := by ring
          _ = p * q * n := by rw [hlo_eq]; ring
          _ ≤ p * q * n + r * n := Nat.le_add_right _ _
          _ = 2 * n.choose 2 := hchoose_expand.symm
      · have hr1 : 1 ≤ r := hr_pos_of_odd hodd
        have hprn : p ≤ r * n := by nlinarith
        calc
          2 * (p * lo) = p * (2 * lo) := by ring
          _ ≤ p * (q * n + 1) := Nat.mul_le_mul_left p hlo_bounds.2
          _ = p * q * n + p := by ring
          _ ≤ p * q * n + r * n := Nat.add_le_add_left hprn _
          _ = 2 * n.choose 2 := hchoose_expand.symm
    omega
  have hle_p_hi : n.choose 2 ≤ p * hi := by
    have hrn_le : (r + 1) * n ≤ p * n := Nat.mul_le_mul_right n hr_lt
    have hqn_hi : (q + 1) * n ≤ 2 * hi + 1 := by omega
    have hp_hi_step : p * ((q + 1) * n) ≤ 2 * (p * hi) + p := by nlinarith
    have hsum_le : 2 * n.choose 2 + n ≤ p * ((q + 1) * n) := by
      calc
        2 * n.choose 2 + n = p * q * n + (r + 1) * n := by
            rw [hchoose_expand]
            ring
        _ ≤ p * q * n + p * n := Nat.add_le_add_left hrn_le _
        _ = p * ((q + 1) * n) := by ring
    omega
  let d := (n.choose 2 - p * lo) / p
  let rem := (n.choose 2 - p * lo) % p
  have hd_rem : p * d + rem = n.choose 2 - p * lo := Nat.div_add_mod (n.choose 2 - p * lo) p
  have hrem_lt : rem < p := Nat.mod_lt _ hp
  let loopMul : Fin p → ℕ := fun k ↦ lo + d + if k.1 < rem then 1 else 0
  have hsum_ite : (∑ k : Fin p, if k.1 < rem then 1 else 0) = rem := by
    rw [Finset.sum_boole]
    have hfilt : ((Finset.univ : Finset (Fin p)).filter fun k : Fin p ↦ k.1 < rem) =
        Finset.univ.image (Fin.castLE hrem_lt.le) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hk
        exact ⟨⟨k.1, hk⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩
        exact j.2
    rw [hfilt, Finset.card_image_of_injective _ (Fin.castLE_injective _)]
    simp
  have hloops : ∑ k : Fin p, loopMul k = n.choose 2 := by
    calc
      ∑ k : Fin p, loopMul k
          = (∑ _k : Fin p, (lo + d)) + ∑ k : Fin p, (if k.1 < rem then 1 else 0) :=
            Finset.sum_add_distrib
      _ = p * (lo + d) + rem := by simp [hsum_ite]
      _ = p * lo + (p * d + rem) := by ring
      _ = p * lo + (n.choose 2 - p * lo) := by rw [hd_rem]
      _ = n.choose 2 := Nat.add_sub_cancel' hp_lo_le
  have hloop_bounds : ∀ k : Fin p, lo ≤ loopMul k ∧ loopMul k ≤ hi := by
    intro k
    refine ⟨(Nat.le_add_right lo d).trans (Nat.le_add_right _ _), ?_⟩
    have htot_le : p * (lo + d) + rem ≤ p * hi := by
      calc
        p * (lo + d) + rem = p * lo + (p * d + rem) := by ring
        _ = p * lo + (n.choose 2 - p * lo) := by rw [hd_rem]
        _ = n.choose 2 := Nat.add_sub_cancel' hp_lo_le
        _ ≤ p * hi := hle_p_hi
    dsimp only [loopMul]
    split_ifs with hk
    · have hlt : p * (lo + d) < p * hi := by omega
      have hlt' : lo + d < hi := Nat.lt_of_mul_lt_mul_left hlt
      omega
    · have hle : p * (lo + d) ≤ p * hi := by omega
      exact Nat.le_of_mul_le_mul_left hle hp
  obtain ⟨W, hdeg⟩ := exists_topEdgeLabeling_of_bouquet loopMul hloops
  have hpair : ∀ (u : Fin n) (k : Fin p),
      colorIncidence W u k = q ∨ colorIncidence W u k = q + 1 := by
    intro u k
    obtain ⟨hlo_k, hhi_k⟩ := hloop_bounds k
    exact Graph.approxDiv_mem_pair_of_bounds (by omega : 0 < n)
      (hlo_bounds.1.trans (Nat.mul_le_mul_left 2 hlo_k))
      ((Nat.mul_le_mul_left 2 hhi_k).trans hhi_bounds.2)
      (hdeg u k)
  have hmem_all : ∀ (u : Fin n) (k : Fin p), k ∈ W.incidentColorSet u := by
    intro u k
    rw [← colorIncidence_pos_iff]
    rcases hpair u k with hq | hq1 <;> omega
  refine ⟨W, isEquitableSPEdgeColoring_iff.mpr
    ⟨isSPEdgeColoring_iff.mpr ⟨by rw [Nat.card_fin], fun i ↦ ?_, fun u ↦ ?_⟩, ?_⟩⟩
  · let u₀ : Fin n := ⟨0, by omega⟩
    obtain ⟨v, huv, hcol⟩ := hmem_all u₀ i
    exact ⟨s(u₀, v), (SimpleGraph.TopEdgeLabeling.labelGraph_adj u₀ v).mpr ⟨huv, hcol⟩⟩
  · have huniv : W.incidentColorSet u = Set.univ :=
      Set.eq_univ_iff_forall.mpr (hmem_all u)
    rw [SimpleGraph.EdgeLabeling.colorDegree_def, huniv, Set.ncard_univ, Nat.card_fin]
  · intro u i _ j _
    rcases hpair u i with hi_eq | hi_eq <;> rcases hpair u j with hj_eq | hj_eq <;> omega

/-- When `1 ≤ p ≤ n - 1` and `¬ (Even p ∧ n % (2 * p) = p + 1)`, the equitable `p`-chromatic
index of `K_n` equals `p`. -/
theorem equitableChromaticIndex_eq_of_not_special {p n : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 1)
    (hns : ¬ (Even p ∧ n % (2 * p) = p + 1)) :
    equitableChromaticIndex p n = p := by
  have hex := exists_equitable_self_of_not_special hp hpn hns
  exact le_antisymm (equitableChromaticIndex_le_of_exists hex)
    (le_equitableChromaticIndex_of_exists (by omega) hex)

end Papers.arxiv_2610_07546
