module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "A counterexample to the
   quantum Hedetniemi conjecture", arXiv:2609.20690, https://arxiv.org/abs/2609.20690v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20690.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Papers.arxiv_2609_20690.CStarPositivity

/-!
# The Gadget Graph $H_t$ and Operator Effects (`arXiv:2609.20690`, Section 4)

This module constructs the gadget graph $H_t$ (`gadgetGraph t`) with $c = 3t + 2$ anchors and
$(2t + 1)c + 1$ total vertices, establishes the anchor-effect calculus (`lem_effects`) together
with its $M_2(\mathbb{C})$ non-projection example, and proves that
$\chi_{C^*}(H_t) = \chi_q(H_t) = \chi(H_t) = 3t + 3$ (`prop_H`).

## Main declarations

* `Papers.arxiv_2609_20690.labelSetLambda`, `labelSetGamma`, `labelSetLambdaCompl`,
  `gadgetPerm`, `gadgetRho`, `gadgetE`, `gadgetO`: the label sets $[p]$, $\Lambda$, $\Gamma$,
  $\Lambda_i$, the bijections $\rho_i : [p] \to \Lambda_i$, and the partition $\mathcal{E}_i$,
  $\mathcal{O}_i$.
* `Papers.arxiv_2609_20690.GadgetVertex`, `gadgetList`, `gadgetClique`, `gadgetGraph`,
  `card_gadgetVertex`, `gadgetList_eq_not_adj`: the five vertex families, lists $L(v)$, cliques
  $C_i$, edges `(E1)`–`(E5)`, list rule, and order formula $(2t + 1)(3t + 2) + 1$.
* `Papers.arxiv_2609_20690.anchorMat`, `anchorSubsetProj`, `effectOp`, `anchorList`,
  `lem_effects`: general identities and positivity bounds for anchor projections $Q_{b,a}$ and
  effect operators $D_{v,b}$.
* `Papers.arxiv_2609_20690.exGraph`, `exColoring`, `exEffect_zero_not_isIdempotentElem`,
  `exEffect_sum_ne_one`: the $M_2(\mathbb{C})$ example showing $D_{v,0}$ need not be a
  projection and $\sum_b D_{v,b}$ need not equal $1$.
* `Papers.arxiv_2609_20690.not_isCStarColoring_gadgetGraph`,
  `Papers.arxiv_2609_20690.not_isCStarColorable_gadgetGraph`, `gadgetColoring`, `prop_H`:
  non-existence of a $(3t + 2)$-coloring of $H_t$ in any nonzero unital $C^*$-algebra, explicit
  classical $(3t + 3)$-coloring, and equality of $\chi_{C^*}$, $\chi_q$, and $\chi$.

## Source correspondence

Corresponds to Section 4 of `main.tex` and Figure 3(b) of
`construction_schematic.tex`.

## Formalization Notes

None.
-/

open scoped Finset

namespace Papers.arxiv_2609_20690

/-! ### Label sets, bijections, and partitions -/

@[expose] public section

/-- Canonical inclusion of `[p] = Fin (2 * t)` into `[c] = Fin (3 * t + 2)`. -/
def liftLabel (t : ℕ) (i : Fin (2 * t)) : Fin (3 * t + 2) := ⟨i.1, by omega⟩
theorem liftLabel_def (t : ℕ) (i : Fin (2 * t)) : liftLabel t i = ⟨i.1, by omega⟩ := rfl
@[simp] theorem liftLabel_val (t : ℕ) (i : Fin (2 * t)) : (liftLabel t i).1 = i.1 := rfl
theorem liftLabel_injective (t : ℕ) : Function.Injective (liftLabel t) := fun _ _ h ↦
  Fin.ext (by simpa [liftLabel_def] using congrArg (Fin.val (n := 3 * t + 2)) h)
@[simp] theorem liftLabel_inj {t : ℕ} {i j : Fin (2 * t)} :
    liftLabel t i = liftLabel t j ↔ i = j := (liftLabel_injective t).eq_iff
/-- Bundled order embedding of `Fin (2 * t)` into `Fin (3 * t + 2)`. -/
def liftLabelEmb (t : ℕ) : Fin (2 * t) ↪ Fin (3 * t + 2) :=
  ⟨liftLabel t, liftLabel_injective t⟩
@[simp] theorem liftLabelEmb_apply (t : ℕ) (i : Fin (2 * t)) :
    liftLabelEmb t i = liftLabel t i := rfl

/-- The label `p = 2 * t` in `Fin (3 * t + 2)`. -/
def topLambda (t : ℕ) : Fin (3 * t + 2) := ⟨2 * t, by omega⟩
theorem topLambda_def (t : ℕ) : topLambda t = ⟨2 * t, by omega⟩ := rfl
@[simp] theorem topLambda_val (t : ℕ) : (topLambda t).1 = 2 * t := rfl
@[simp] theorem liftLabel_ne_topLambda (t : ℕ) (i : Fin (2 * t)) :
    liftLabel t i ≠ topLambda t := by
  intro h; have := congrArg Fin.val h; simp only [liftLabel_val, topLambda_val] at this; omega
@[simp] theorem topLambda_ne_liftLabel (t : ℕ) (i : Fin (2 * t)) :
    topLambda t ≠ liftLabel t i := (liftLabel_ne_topLambda t i).symm

/-- The center label set `[p] = {0, ..., 2 * t - 1}` inside `Fin (3 * t + 2)`. -/
def labelSetP (t : ℕ) : Finset (Fin (3 * t + 2)) := Finset.univ.filter fun b ↦ b.1 < 2 * t
theorem labelSetP_def (t : ℕ) :
    labelSetP t = Finset.univ.filter fun b : Fin (3 * t + 2) ↦ b.1 < 2 * t := rfl
@[simp] theorem mem_labelSetP {t : ℕ} {b : Fin (3 * t + 2)} :
    b ∈ labelSetP t ↔ b.1 < 2 * t := by simp [labelSetP_def]
theorem liftLabel_mem_labelSetP (t : ℕ) (i : Fin (2 * t)) :
    liftLabel t i ∈ labelSetP t := mem_labelSetP.mpr i.2
theorem topLambda_notMem_labelSetP (t : ℕ) : topLambda t ∉ labelSetP t := by simp
theorem labelSetP_eq_map (t : ℕ) :
    labelSetP t = (Finset.univ : Finset (Fin (2 * t))).map (liftLabelEmb t) := by
  ext b; simp only [mem_labelSetP, Finset.mem_map, Finset.mem_univ, liftLabelEmb_apply, true_and]
  exact ⟨fun hb ↦ ⟨⟨b.1, hb⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
@[simp] theorem labelSetP_card (t : ℕ) : (labelSetP t).card = 2 * t := by
  rw [labelSetP_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- The label set `Λ = {0, ..., 2 * t}` inside `Fin (3 * t + 2)`. -/
def labelSetLambda (t : ℕ) : Finset (Fin (3 * t + 2)) := Finset.univ.filter fun b ↦ b.1 ≤ 2 * t
theorem labelSetLambda_def (t : ℕ) :
    labelSetLambda t = Finset.univ.filter fun b : Fin (3 * t + 2) ↦ b.1 ≤ 2 * t := rfl
@[simp] theorem mem_labelSetLambda {t : ℕ} {b : Fin (3 * t + 2)} :
    b ∈ labelSetLambda t ↔ b.1 ≤ 2 * t := by simp [labelSetLambda_def]
theorem liftLabel_mem_labelSetLambda (t : ℕ) (i : Fin (2 * t)) :
    liftLabel t i ∈ labelSetLambda t := mem_labelSetLambda.mpr i.2.le
theorem topLambda_mem_labelSetLambda (t : ℕ) : topLambda t ∈ labelSetLambda t := by simp
theorem labelSetP_subset_labelSetLambda (t : ℕ) : labelSetP t ⊆ labelSetLambda t :=
  fun _ hb ↦ mem_labelSetLambda.mpr (mem_labelSetP.mp hb).le
theorem labelSetLambda_eq_insert (t : ℕ) :
    labelSetLambda t = insert (topLambda t) (labelSetP t) := by
  ext b
  simp only [mem_labelSetLambda, Finset.mem_insert, mem_labelSetP, Fin.ext_iff, topLambda_val]
  omega
@[simp] theorem labelSetLambda_card (t : ℕ) : (labelSetLambda t).card = 2 * t + 1 := by
  rw [labelSetLambda_eq_insert, Finset.card_insert_of_notMem (topLambda_notMem_labelSetP t),
    labelSetP_card]

/-- The label set `Γ = {2 * t + 1, ..., 3 * t + 1}` inside `Fin (3 * t + 2)`. -/
def labelSetGamma (t : ℕ) : Finset (Fin (3 * t + 2)) :=
  Finset.univ.filter fun b ↦ 2 * t + 1 ≤ b.1
theorem labelSetGamma_def (t : ℕ) :
    labelSetGamma t = Finset.univ.filter fun b : Fin (3 * t + 2) ↦ 2 * t + 1 ≤ b.1 := rfl
@[simp] theorem mem_labelSetGamma {t : ℕ} {b : Fin (3 * t + 2)} :
    b ∈ labelSetGamma t ↔ 2 * t + 1 ≤ b.1 := by simp [labelSetGamma_def]
theorem disjoint_labelSetLambda_labelSetGamma (t : ℕ) :
    Disjoint (labelSetLambda t) (labelSetGamma t) := by
  rw [Finset.disjoint_left]; intro b h1 h2
  rw [mem_labelSetLambda] at h1; rw [mem_labelSetGamma] at h2; omega
theorem disjoint_labelSetP_labelSetGamma (t : ℕ) : Disjoint (labelSetP t) (labelSetGamma t) :=
  (disjoint_labelSetLambda_labelSetGamma t).mono_left (labelSetP_subset_labelSetLambda t)
theorem labelSetLambda_union_labelSetGamma (t : ℕ) :
    labelSetLambda t ∪ labelSetGamma t = Finset.univ := by
  ext b
  simp only [Finset.mem_union, mem_labelSetLambda, mem_labelSetGamma, Finset.mem_univ, iff_true]
  omega
@[simp] theorem labelSetGamma_card (t : ℕ) : (labelSetGamma t).card = t + 1 := by
  have h := congrArg Finset.card (labelSetLambda_union_labelSetGamma t)
  rw [Finset.card_union_of_disjoint (disjoint_labelSetLambda_labelSetGamma t),
    labelSetLambda_card, Finset.card_univ, Fintype.card_fin] at h; omega
theorem notMem_labelSetLambda_of_mem_labelSetGamma {t : ℕ} {b : Fin (3 * t + 2)}
    (hb : b ∈ labelSetGamma t) : b ∉ labelSetLambda t :=
  Finset.disjoint_right.mp (disjoint_labelSetLambda_labelSetGamma t) hb
theorem notMem_labelSetP_of_mem_labelSetGamma {t : ℕ} {b : Fin (3 * t + 2)}
    (hb : b ∈ labelSetGamma t) : b ∉ labelSetP t :=
  Finset.disjoint_right.mp (disjoint_labelSetP_labelSetGamma t) hb
theorem liftLabel_ne_of_mem_labelSetGamma {t : ℕ} (i : Fin (2 * t)) {b : Fin (3 * t + 2)}
    (hb : b ∈ labelSetGamma t) : liftLabel t i ≠ b := fun h ↦
  notMem_labelSetP_of_mem_labelSetGamma hb (h ▸ liftLabel_mem_labelSetP t i)

/-- The complement `Λ_i = Λ \ {i}` for `i : Fin (2 * t)`. -/
def labelSetLambdaCompl (t : ℕ) (i : Fin (2 * t)) : Finset (Fin (3 * t + 2)) :=
  (labelSetLambda t).erase (liftLabel t i)
theorem labelSetLambdaCompl_def (t : ℕ) (i : Fin (2 * t)) :
    labelSetLambdaCompl t i = (labelSetLambda t).erase (liftLabel t i) := rfl
theorem labelSetLambdaCompl_eq_sdiff (t : ℕ) (i : Fin (2 * t)) :
    labelSetLambdaCompl t i = labelSetLambda t \ {liftLabel t i} :=
  (Finset.sdiff_singleton_eq_erase (liftLabel t i) (labelSetLambda t)).symm
@[simp] theorem mem_labelSetLambdaCompl {t : ℕ} {i : Fin (2 * t)} {b : Fin (3 * t + 2)} :
    b ∈ labelSetLambdaCompl t i ↔ b ∈ labelSetLambda t ∧ b ≠ liftLabel t i := by
  simp [labelSetLambdaCompl_def, and_comm]
theorem labelSetLambdaCompl_subset_labelSetLambda (t : ℕ) (i : Fin (2 * t)) :
    labelSetLambdaCompl t i ⊆ labelSetLambda t := Finset.erase_subset _ _
theorem liftLabel_notMem_labelSetLambdaCompl (t : ℕ) (i : Fin (2 * t)) :
    liftLabel t i ∉ labelSetLambdaCompl t i := by simp
theorem topLambda_mem_labelSetLambdaCompl (t : ℕ) (i : Fin (2 * t)) :
    topLambda t ∈ labelSetLambdaCompl t i := by simp
theorem disjoint_labelSetLambdaCompl_labelSetGamma (t : ℕ) (i : Fin (2 * t)) :
    Disjoint (labelSetLambdaCompl t i) (labelSetGamma t) :=
  (disjoint_labelSetLambda_labelSetGamma t).mono_left
    (labelSetLambdaCompl_subset_labelSetLambda t i)
theorem notMem_labelSetLambdaCompl_of_mem_labelSetGamma {t : ℕ} (i : Fin (2 * t))
    {b : Fin (3 * t + 2)} (hb : b ∈ labelSetGamma t) : b ∉ labelSetLambdaCompl t i :=
  Finset.disjoint_right.mp (disjoint_labelSetLambdaCompl_labelSetGamma t i) hb
@[simp] theorem labelSetLambdaCompl_card (t : ℕ) (i : Fin (2 * t)) :
    (labelSetLambdaCompl t i).card = 2 * t := by
  rw [labelSetLambdaCompl_def, Finset.card_erase_of_mem (liftLabel_mem_labelSetLambda t i),
    labelSetLambda_card]; omega

/-- Transposition on `Fin (3 * t + 2)` swapping `liftLabel t i` and `topLambda t`. -/
def gadgetPerm (t : ℕ) (i : Fin (2 * t)) : Equiv.Perm (Fin (3 * t + 2)) :=
  Equiv.swap (liftLabel t i) (topLambda t)
theorem gadgetPerm_def (t : ℕ) (i : Fin (2 * t)) :
    gadgetPerm t i = Equiv.swap (liftLabel t i) (topLambda t) := rfl

/-- The bijection `ρ_i : [p] → Λ_i` defined by `ρ_i(i) = 2 * t` and `ρ_i(j) = j` for `j ≠ i`. -/
def gadgetRho (t : ℕ) (i j : Fin (2 * t)) : Fin (3 * t + 2) :=
  if j = i then topLambda t else liftLabel t j
theorem gadgetRho_def (t : ℕ) (i j : Fin (2 * t)) :
    gadgetRho t i j = if j = i then topLambda t else liftLabel t j := rfl
theorem gadgetRho_eq_gadgetPerm (t : ℕ) (i j : Fin (2 * t)) :
    gadgetRho t i j = gadgetPerm t i (liftLabel t j) := by
  rw [gadgetRho_def, gadgetPerm_def]; split_ifs with hij
  · subst hij; simp
  · exact (Equiv.swap_apply_of_ne_of_ne (by simp [hij]) (liftLabel_ne_topLambda t j)).symm
@[simp] theorem gadgetRho_self (t : ℕ) (i : Fin (2 * t)) :
    gadgetRho t i i = topLambda t := by simp [gadgetRho_def]
@[simp] theorem gadgetRho_of_ne {t : ℕ} {i j : Fin (2 * t)} (h : j ≠ i) :
    gadgetRho t i j = liftLabel t j := by simp [gadgetRho_def, h]
theorem gadgetRho_injective (t : ℕ) (i : Fin (2 * t)) : Function.Injective (gadgetRho t i) := by
  intro j₁ j₂ h; rw [gadgetRho_eq_gadgetPerm, gadgetRho_eq_gadgetPerm] at h
  exact liftLabel_injective t ((gadgetPerm t i).injective h)
@[simp] theorem gadgetRho_inj {t : ℕ} {i j₁ j₂ : Fin (2 * t)} :
    gadgetRho t i j₁ = gadgetRho t i j₂ ↔ j₁ = j₂ := (gadgetRho_injective t i).eq_iff
theorem gadgetRho_mem_labelSetLambdaCompl (t : ℕ) (i j : Fin (2 * t)) :
    gadgetRho t i j ∈ labelSetLambdaCompl t i := by
  rw [gadgetRho_def]; split_ifs with h
  · exact topLambda_mem_labelSetLambdaCompl t i
  · exact mem_labelSetLambdaCompl.mpr
      ⟨liftLabel_mem_labelSetLambda t j, fun heq ↦ h (liftLabel_inj.mp heq)⟩
theorem mem_labelSetLambdaCompl_iff {t : ℕ} {i : Fin (2 * t)} {b : Fin (3 * t + 2)} :
    b ∈ labelSetLambdaCompl t i ↔ ∃ j : Fin (2 * t), gadgetRho t i j = b := by
  refine ⟨fun hb ↦ ?_, fun ⟨j, hj⟩ ↦ hj ▸ gadgetRho_mem_labelSetLambdaCompl t i j⟩
  rw [mem_labelSetLambdaCompl, mem_labelSetLambda] at hb
  rcases Nat.lt_or_eq_of_le hb.1 with hlt | heq
  · refine ⟨⟨b.1, hlt⟩, ?_⟩
    rw [gadgetRho_of_ne (fun h ↦ hb.2 (by rw [← h]; exact Fin.ext rfl))]; exact Fin.ext rfl
  · exact ⟨i, by rw [gadgetRho_self]; exact Fin.ext heq.symm⟩

theorem gadgetPerm_lt_two_mul {t : ℕ} (i : Fin (2 * t)) {b : Fin (3 * t + 2)}
    (hb : b ∈ labelSetLambdaCompl t i) : (gadgetPerm t i b).1 < 2 * t := by
  rw [mem_labelSetLambdaCompl, mem_labelSetLambda] at hb; rw [gadgetPerm_def]
  by_cases htop : b = topLambda t
  · rw [htop, Equiv.swap_apply_right]; exact i.2
  · rw [Equiv.swap_apply_of_ne_of_ne hb.2 htop]
    have : b.1 ≠ 2 * t := fun h ↦ htop (Fin.ext h); omega

/-- Equivalence `Fin (2 * t) ≃ labelSetLambdaCompl t i` induced by `gadgetRho t i`. -/
def gadgetRhoEquiv (t : ℕ) (i : Fin (2 * t)) : Fin (2 * t) ≃ labelSetLambdaCompl t i where
  toFun j := ⟨gadgetRho t i j, gadgetRho_mem_labelSetLambdaCompl t i j⟩
  invFun b := ⟨(gadgetPerm t i b.1).1, gadgetPerm_lt_two_mul i b.2⟩
  left_inv j := by ext; simp [gadgetRho_eq_gadgetPerm, gadgetPerm_def]
  right_inv b := by
    apply Subtype.ext
    have hη : liftLabel t ⟨(gadgetPerm t i b.1).1, gadgetPerm_lt_two_mul i b.2⟩ =
        gadgetPerm t i b.1 := Fin.ext rfl
    change gadgetRho t i ⟨(gadgetPerm t i b.1).1, gadgetPerm_lt_two_mul i b.2⟩ = b.1
    rw [gadgetRho_eq_gadgetPerm, hη, gadgetPerm_def, Equiv.swap_apply_self]

/-- The lower half `E_i = {ρ_i(j) : 0 ≤ j < t}` of `Λ_i`. -/
def gadgetE (t : ℕ) (i : Fin (2 * t)) : Finset (Fin (3 * t + 2)) :=
  (Finset.univ : Finset (Fin t)).image fun j ↦ gadgetRho t i ⟨j.1, by omega⟩
theorem gadgetE_def (t : ℕ) (i : Fin (2 * t)) :
    gadgetE t i = (Finset.univ : Finset (Fin t)).image fun j ↦ gadgetRho t i ⟨j.1, by omega⟩ :=
  rfl
theorem mem_gadgetE_iff {t : ℕ} {i : Fin (2 * t)} {b : Fin (3 * t + 2)} :
    b ∈ gadgetE t i ↔ ∃ j : Fin t, gadgetRho t i ⟨j.1, by omega⟩ = b := by simp [gadgetE_def]
@[simp] theorem gadgetRho_mem_gadgetE (t : ℕ) (i : Fin (2 * t)) (j : Fin t) :
    gadgetRho t i ⟨j.1, by omega⟩ ∈ gadgetE t i := mem_gadgetE_iff.mpr ⟨j, rfl⟩

/-- The upper half `O_i = {ρ_i(t + j) : 0 ≤ j < t}` of `Λ_i`. -/
def gadgetO (t : ℕ) (i : Fin (2 * t)) : Finset (Fin (3 * t + 2)) :=
  (Finset.univ : Finset (Fin t)).image fun j ↦ gadgetRho t i ⟨t + j.1, by omega⟩
theorem gadgetO_def (t : ℕ) (i : Fin (2 * t)) :
    gadgetO t i =
      (Finset.univ : Finset (Fin t)).image fun j ↦ gadgetRho t i ⟨t + j.1, by omega⟩ := rfl
theorem mem_gadgetO_iff {t : ℕ} {i : Fin (2 * t)} {b : Fin (3 * t + 2)} :
    b ∈ gadgetO t i ↔ ∃ j : Fin t, gadgetRho t i ⟨t + j.1, by omega⟩ = b := by simp [gadgetO_def]
@[simp] theorem gadgetRho_add_mem_gadgetO (t : ℕ) (i : Fin (2 * t)) (j : Fin t) :
    gadgetRho t i ⟨t + j.1, by omega⟩ ∈ gadgetO t i := mem_gadgetO_iff.mpr ⟨j, rfl⟩
@[simp] theorem gadgetE_card (t : ℕ) (i : Fin (2 * t)) : (gadgetE t i).card = t := by
  rw [gadgetE_def, Finset.card_image_of_injective _ fun _ _ h ↦
    Fin.ext (Fin.mk.inj (gadgetRho_inj.mp h)), Finset.card_univ, Fintype.card_fin]
@[simp] theorem gadgetO_card (t : ℕ) (i : Fin (2 * t)) : (gadgetO t i).card = t := by
  rw [gadgetO_def, Finset.card_image_of_injective _ fun _ _ h ↦
    Fin.ext (Nat.add_left_cancel (Fin.mk.inj (gadgetRho_inj.mp h))), Finset.card_univ,
    Fintype.card_fin]
theorem gadgetE_subset_labelSetLambdaCompl (t : ℕ) (i : Fin (2 * t)) :
    gadgetE t i ⊆ labelSetLambdaCompl t i := fun _ hb ↦ by
  rcases mem_gadgetE_iff.mp hb with ⟨_, rfl⟩; exact gadgetRho_mem_labelSetLambdaCompl t i _
theorem gadgetO_subset_labelSetLambdaCompl (t : ℕ) (i : Fin (2 * t)) :
    gadgetO t i ⊆ labelSetLambdaCompl t i := fun _ hb ↦ by
  rcases mem_gadgetO_iff.mp hb with ⟨_, rfl⟩; exact gadgetRho_mem_labelSetLambdaCompl t i _
theorem gadgetE_subset_labelSetLambda (t : ℕ) (i : Fin (2 * t)) :
    gadgetE t i ⊆ labelSetLambda t :=
  (gadgetE_subset_labelSetLambdaCompl t i).trans (labelSetLambdaCompl_subset_labelSetLambda t i)
theorem gadgetO_subset_labelSetLambda (t : ℕ) (i : Fin (2 * t)) :
    gadgetO t i ⊆ labelSetLambda t :=
  (gadgetO_subset_labelSetLambdaCompl t i).trans (labelSetLambdaCompl_subset_labelSetLambda t i)
theorem disjoint_gadgetE_gadgetO (t : ℕ) (i : Fin (2 * t)) :
    Disjoint (gadgetE t i) (gadgetO t i) := by
  rw [Finset.disjoint_left]; intro b hE hO
  rcases mem_gadgetE_iff.mp hE with ⟨j₁, rfl⟩; rcases mem_gadgetO_iff.mp hO with ⟨j₂, hj₂⟩
  have := Fin.mk.inj (gadgetRho_inj.mp hj₂.symm); omega
theorem gadgetE_union_gadgetO (t : ℕ) (i : Fin (2 * t)) :
    gadgetE t i ∪ gadgetO t i = labelSetLambdaCompl t i := by
  ext b; rw [Finset.mem_union, mem_gadgetE_iff, mem_gadgetO_iff, mem_labelSetLambdaCompl_iff]
  refine ⟨fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ⟨_, hj⟩) (fun ⟨j, hj⟩ ↦ ⟨_, hj⟩), ?_⟩
  rintro ⟨k, rfl⟩; by_cases hkt : k.1 < t
  · exact Or.inl ⟨⟨k.1, hkt⟩, rfl⟩
  · exact Or.inr ⟨⟨k.1 - t, by omega⟩, by congr 1; ext; simp only; omega⟩
theorem disjoint_gadgetE_labelSetGamma (t : ℕ) (i : Fin (2 * t)) :
    Disjoint (gadgetE t i) (labelSetGamma t) :=
  (disjoint_labelSetLambda_labelSetGamma t).mono_left (gadgetE_subset_labelSetLambda t i)
theorem disjoint_gadgetO_labelSetGamma (t : ℕ) (i : Fin (2 * t)) :
    Disjoint (gadgetO t i) (labelSetGamma t) :=
  (disjoint_labelSetLambda_labelSetGamma t).mono_left (gadgetO_subset_labelSetLambda t i)

theorem symm_lt_t_of_mem_E {t : ℕ} {i : Fin (2 * t)} {o : gadgetE t i} :
    ((gadgetRhoEquiv t i).symm ⟨o.1, gadgetE_subset_labelSetLambdaCompl t i o.2⟩).1 < t := by
  have hk : gadgetRho t i ((gadgetRhoEquiv t i).symm
      ⟨o.1, gadgetE_subset_labelSetLambdaCompl t i o.2⟩) = o.1 :=
    congrArg Subtype.val ((gadgetRhoEquiv t i).apply_symm_apply
      ⟨o.1, gadgetE_subset_labelSetLambdaCompl t i o.2⟩)
  rcases mem_gadgetE_iff.mp o.2 with ⟨j, hj⟩
  rw [gadgetRho_inj.mp (hk.trans hj.symm)]; exact j.2

theorem symm_ge_t_of_mem_O {t : ℕ} {i : Fin (2 * t)} {o : gadgetO t i} :
    t ≤ ((gadgetRhoEquiv t i).symm ⟨o.1, gadgetO_subset_labelSetLambdaCompl t i o.2⟩).1 := by
  have hk : gadgetRho t i ((gadgetRhoEquiv t i).symm
      ⟨o.1, gadgetO_subset_labelSetLambdaCompl t i o.2⟩) = o.1 :=
    congrArg Subtype.val ((gadgetRhoEquiv t i).apply_symm_apply
      ⟨o.1, gadgetO_subset_labelSetLambdaCompl t i o.2⟩)
  rcases mem_gadgetO_iff.mp o.2 with ⟨j, hj⟩
  rw [gadgetRho_inj.mp (hk.trans hj.symm)]; simp

/-- Bijection between `Fin t` and `gadgetE t i` given by `j ↦ ρ_i(j)`. -/
def eIndex (t : ℕ) (i : Fin (2 * t)) : Fin t ≃ gadgetE t i where
  toFun j := ⟨gadgetRho t i ⟨j.1, by omega⟩, gadgetRho_mem_gadgetE t i j⟩
  invFun o := ⟨((gadgetRhoEquiv t i).symm ⟨o.1, gadgetE_subset_labelSetLambdaCompl t i o.2⟩).1,
    symm_lt_t_of_mem_E⟩
  left_inv j := by
    ext; change ((gadgetRhoEquiv t i).symm (gadgetRhoEquiv t i ⟨j.1, by omega⟩)).1 = j.1
    rw [(gadgetRhoEquiv t i).symm_apply_apply]
  right_inv o := by
    apply Subtype.ext
    have hη : (⟨((gadgetRhoEquiv t i).symm
        ⟨o.1, gadgetE_subset_labelSetLambdaCompl t i o.2⟩).1,
        Nat.lt_of_lt_of_le symm_lt_t_of_mem_E (by omega : t ≤ 2 * t)⟩ : Fin (2 * t)) =
      (gadgetRhoEquiv t i).symm ⟨o.1, gadgetE_subset_labelSetLambdaCompl t i o.2⟩ := Fin.ext rfl
    change gadgetRho t i _ = o.1
    rw [hη]
    exact congrArg Subtype.val ((gadgetRhoEquiv t i).apply_symm_apply
      ⟨o.1, gadgetE_subset_labelSetLambdaCompl t i o.2⟩)

/-- Bijection between `Fin t` and `gadgetO t i` given by `j ↦ ρ_i(t + j)`. -/
def ellIndex (t : ℕ) (i : Fin (2 * t)) : Fin t ≃ gadgetO t i where
  toFun j := ⟨gadgetRho t i ⟨t + j.1, by omega⟩, gadgetRho_add_mem_gadgetO t i j⟩
  invFun o :=
    ⟨((gadgetRhoEquiv t i).symm ⟨o.1, gadgetO_subset_labelSetLambdaCompl t i o.2⟩).1 - t, by
      have hlt := ((gadgetRhoEquiv t i).symm
        ⟨o.1, gadgetO_subset_labelSetLambdaCompl t i o.2⟩).2
      omega⟩
  left_inv j := by
    ext; change ((gadgetRhoEquiv t i).symm (gadgetRhoEquiv t i ⟨t + j.1, by omega⟩)).1 - t = j.1
    rw [(gadgetRhoEquiv t i).symm_apply_apply]; simp
  right_inv o := by
    apply Subtype.ext
    have hη : (⟨t + (((gadgetRhoEquiv t i).symm
        ⟨o.1, gadgetO_subset_labelSetLambdaCompl t i o.2⟩).1 - t), by
        have hlt := ((gadgetRhoEquiv t i).symm
          ⟨o.1, gadgetO_subset_labelSetLambdaCompl t i o.2⟩).2
        omega⟩ : Fin (2 * t)) =
      (gadgetRhoEquiv t i).symm ⟨o.1, gadgetO_subset_labelSetLambdaCompl t i o.2⟩ :=
      Fin.ext (Nat.add_sub_of_le symm_ge_t_of_mem_O)
    change gadgetRho t i _ = o.1
    rw [hη]
    exact congrArg Subtype.val ((gadgetRhoEquiv t i).apply_symm_apply
      ⟨o.1, gadgetO_subset_labelSetLambdaCompl t i o.2⟩)

/-! ### Gadget graph vertices, lists, cliques, and edges -/

/-- Vertices of the gadget graph $H_t$. -/
inductive GadgetVertex (t : ℕ) : Type
  | anchor (b : Fin (3 * t + 2))
  | center
  | ell (i : Fin (2 * t)) (o : gadgetO t i)
  | z (i : Fin (2 * t)) (b : labelSetGamma t)
  | h (i : Fin (2 * t)) (b : labelSetGamma t)

/-- Construct an `ell`-vertex `ℓ_{i, o}` of `H_t` from `o ∈ O_i`. -/
def ellVertex {t : ℕ} (i : Fin (2 * t)) (o : Fin (3 * t + 2)) (ho : o ∈ gadgetO t i) :
    GadgetVertex t := .ell i ⟨o, ho⟩

/-- Construct a `z`-vertex `z_{i, b}` of `H_t` from `b ∈ Γ`. -/
def zVertex {t : ℕ} (i : Fin (2 * t)) (b : Fin (3 * t + 2)) (hb : b ∈ labelSetGamma t) :
    GadgetVertex t := .z i ⟨b, hb⟩

/-- Construct an `h`-vertex `h_{i, b}` of `H_t` from `b ∈ Γ`. -/
def hVertex {t : ℕ} (i : Fin (2 * t)) (b : Fin (3 * t + 2)) (hb : b ∈ labelSetGamma t) :
    GadgetVertex t := .h i ⟨b, hb⟩

/-- Equivalence between `GadgetVertex t` and the disjoint union of its five vertex families. -/
def gadgetVertexEquiv (t : ℕ) :
    GadgetVertex t ≃
      Fin (3 * t + 2) ⊕ Unit ⊕ ((i : Fin (2 * t)) × gadgetO t i) ⊕
        (Fin (2 * t) × labelSetGamma t) ⊕ (Fin (2 * t) × labelSetGamma t) where
  toFun
    | .anchor b => Sum.inl b
    | .center => Sum.inr (Sum.inl ())
    | .ell i o => Sum.inr (Sum.inr (Sum.inl ⟨i, o⟩))
    | .z i b => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, b))))
    | .h i b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, b))))
  invFun
    | Sum.inl b => .anchor b
    | Sum.inr (Sum.inl ()) => .center
    | Sum.inr (Sum.inr (Sum.inl ⟨i, o⟩)) => .ell i o
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, b)))) => .z i b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, b)))) => .h i b
  left_inv v := by cases v <;> rfl
  right_inv x := by rcases x with b | ⟨⟩ | ⟨i, o⟩ | ⟨i, b⟩ | ⟨i, b⟩ <;> rfl

/-- Boolean equality check on `GadgetVertex t`. -/
def beqGadgetVertex {t : ℕ} : GadgetVertex t → GadgetVertex t → Bool
  | .anchor b, .anchor b' => b == b'
  | .center, .center => true
  | .ell i o, .ell i' o' => i == i' && o.1 == o'.1
  | .z i b, .z i' b' => i == i' && b.1 == b'.1
  | .h i b, .h i' b' => i == i' && b.1 == b'.1
  | _, _ => false

theorem beqGadgetVertex_eq_true_iff {t : ℕ} (u v : GadgetVertex t) :
    beqGadgetVertex u v = true ↔ u = v := by
  cases u <;> cases v <;>
    simp only [beqGadgetVertex, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true,
      GadgetVertex.anchor.injEq, GadgetVertex.ell.injEq,
      GadgetVertex.z.injEq, GadgetVertex.h.injEq, reduceCtorEq]
  · constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, heq_of_eq (Subtype.ext h)⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, congrArg Subtype.val (eq_of_heq h)⟩
  · exact and_congr_right fun _ ↦ Subtype.ext_iff.symm
  · exact and_congr_right fun _ ↦ Subtype.ext_iff.symm

instance instDecidableEqGadgetVertex (t : ℕ) : DecidableEq (GadgetVertex t) := fun u v ↦
  decidable_of_iff (beqGadgetVertex u v = true) (beqGadgetVertex_eq_true_iff u v)

/-- The list `L(v) ⊆ [c]` associated with each vertex `v` of `H_t`. -/
def gadgetList (t : ℕ) : GadgetVertex t → Finset (Fin (3 * t + 2))
  | .anchor b => {b}
  | .center => labelSetP t
  | .ell i _ => labelSetLambdaCompl t i
  | .z i b => insert b.1 (labelSetLambdaCompl t i)
  | .h i b => {liftLabel t i, b.1}

theorem gadgetList_def (t : ℕ) (v : GadgetVertex t) :
    gadgetList t v =
      match v with
      | .anchor b => {b}
      | .center => labelSetP t
      | .ell i _ => labelSetLambdaCompl t i
      | .z i b => insert b.1 (labelSetLambdaCompl t i)
      | .h i b => {liftLabel t i, b.1} := by cases v <;> rfl

@[simp] theorem gadgetList_anchor (t : ℕ) (b : Fin (3 * t + 2)) :
    gadgetList t (.anchor b) = {b} := rfl
@[simp] theorem gadgetList_center (t : ℕ) : gadgetList t .center = labelSetP t := rfl
@[simp] theorem gadgetList_ell (t : ℕ) (i : Fin (2 * t)) (o : gadgetO t i) :
    gadgetList t (.ell i o) = labelSetLambdaCompl t i := rfl
@[simp] theorem gadgetList_z (t : ℕ) (i : Fin (2 * t)) (b : labelSetGamma t) :
    gadgetList t (.z i b) = insert b.1 (labelSetLambdaCompl t i) := rfl
@[simp] theorem gadgetList_h (t : ℕ) (i : Fin (2 * t)) (b : labelSetGamma t) :
    gadgetList t (.h i b) = {liftLabel t i, b.1} := rfl

/-- Adjacency predicate defining the edges `(E1)`–`(E5)` of the gadget graph `H_t`. -/
def gadgetAdj (t : ℕ) : GadgetVertex t → GadgetVertex t → Prop
  | .anchor b, v => b ∉ gadgetList t v
  | u, .anchor b => b ∉ gadgetList t u
  | .center, .h _ _ => True
  | .h _ _, .center => True
  | .h i b, .z i' b' => i = i' ∧ b = b'
  | .z i' b', .h i b => i = i' ∧ b = b'
  | .ell i o, .ell i' o' => i = i' ∧ o.1 ≠ o'.1
  | .ell i _, .z i' _ => i = i'
  | .z i' _, .ell i _ => i = i'
  | .z i b, .z i' b' => i = i' ∧ b.1 ≠ b'.1
  | _, _ => False

/-- The gadget graph `H_t` on `GadgetVertex t`. -/
def gadgetGraph (t : ℕ) : SimpleGraph (GadgetVertex t) where
  Adj := gadgetAdj t
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v <;> simp only [gadgetAdj, gadgetList] at h ⊢
    all_goals first
      | exact h
      | exact ⟨h.1.symm, h.2.symm⟩
      | (simp only [Finset.mem_singleton] at h ⊢; exact Ne.symm h)⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp [gadgetAdj, gadgetList] at h⟩

theorem gadgetGraph_def (t : ℕ) :
    gadgetGraph t =
      { Adj := gadgetAdj t
        symm := ⟨fun u v h ↦ by
          cases u <;> cases v <;> simp only [gadgetAdj, gadgetList] at h ⊢
          all_goals first
            | exact h
            | exact ⟨h.1.symm, h.2.symm⟩
            | (simp only [Finset.mem_singleton] at h ⊢; exact Ne.symm h)⟩
        loopless := ⟨fun u h ↦ by cases u <;> simp [gadgetAdj, gadgetList] at h⟩ } := rfl

/-- Boolean decision procedure for `(gadgetGraph t).Adj`. -/
def gadgetAdjBool (t : ℕ) : GadgetVertex t → GadgetVertex t → Bool
  | .anchor b, v => decide (b ∉ gadgetList t v)
  | u, .anchor b => decide (b ∉ gadgetList t u)
  | .center, .h _ _ => true
  | .h _ _, .center => true
  | .h i b, .z i' b' => decide (i = i' ∧ b = b')
  | .z i' b', .h i b => decide (i = i' ∧ b = b')
  | .ell i o, .ell i' o' => decide (i = i' ∧ o.1 ≠ o'.1)
  | .ell i _, .z i' _ => decide (i = i')
  | .z i' _, .ell i _ => decide (i = i')
  | .z i b, .z i' b' => decide (i = i' ∧ b.1 ≠ b'.1)
  | _, _ => false

theorem gadgetAdjBool_eq_true_iff (t : ℕ) (u v : GadgetVertex t) :
    gadgetAdjBool t u v = true ↔ (gadgetGraph t).Adj u v := by
  change gadgetAdjBool t u v = true ↔ gadgetAdj t u v
  cases u <;> cases v <;>
    simp only [gadgetAdjBool, gadgetAdj, decide_eq_true_eq, Bool.false_eq_true]

instance instDecidableRelGadgetGraphAdj (t : ℕ) :
    DecidableRel (gadgetGraph t).Adj := fun u v ↦
  decidable_of_iff (gadgetAdjBool t u v = true) (gadgetAdjBool_eq_true_iff t u v)

/-- The clique `C_i` of `2 * t + 1` vertices `ℓ_{i,o}` (`o ∈ O_i`) and `z_{i,b}` (`b ∈ Γ`). -/
def gadgetClique (t : ℕ) (i : Fin (2 * t)) : Finset (GadgetVertex t) :=
  (Finset.univ : Finset (gadgetO t i)).image (GadgetVertex.ell i) ∪
    (Finset.univ : Finset (labelSetGamma t)).image (GadgetVertex.z i)

theorem gadgetClique_def (t : ℕ) (i : Fin (2 * t)) :
    gadgetClique t i =
      (Finset.univ : Finset (gadgetO t i)).image (GadgetVertex.ell i) ∪
        (Finset.univ : Finset (labelSetGamma t)).image (GadgetVertex.z i) := rfl

/-- Canonical embedding of the anchor vertices `e_b` (`b : Fin (3 * t + 2)`) into `H_t`. -/
def gadgetAnchorEmb (t : ℕ) : Fin (3 * t + 2) ↪ GadgetVertex t where
  toFun := GadgetVertex.anchor
  inj' _ _ h := by injection h

@[simp] theorem gadgetAnchorEmb_apply (t : ℕ) (b : Fin (3 * t + 2)) :
    gadgetAnchorEmb t b = .anchor b := rfl

/-! ### Anchor-effect definitions -/

/-- Effective list `L(v)` of labels whose anchors `e_b` are not adjacent to `v`. -/
noncomputable def anchorList {V : Type*} (X : SimpleGraph V) {c : ℕ} (e : Fin c ↪ V) (v : V) :
    Finset (Fin c) :=
  let _ := Classical.decPred (fun b ↦ ¬ X.Adj v (e b))
  Finset.univ.filter fun b ↦ ¬ X.Adj v (e b)

theorem anchorList_def {V : Type*} (X : SimpleGraph V) {c : ℕ} (e : Fin c ↪ V) (v : V) :
    anchorList X e v =
      let _ := Classical.decPred (fun b ↦ ¬ X.Adj v (e b))
      Finset.univ.filter fun b ↦ ¬ X.Adj v (e b) := rfl

/-- Magic-unitary entry `Q_{b, a} = P_{e_b, a}` at anchor `b` and color `a`. -/
def anchorMat {V : Type*} {c : ℕ} {A : Type*} (P : V → Fin c → A) (e : Fin c ↪ V)
    (b a : Fin c) : A := P (e b) a

theorem anchorMat_def {V : Type*} {c : ℕ} {A : Type*} (P : V → Fin c → A) (e : Fin c ↪ V)
    (b a : Fin c) : anchorMat P e b a = P (e b) a := rfl

/-- Anchor-subset projection `Q_{Θ, a} = ∑ b ∈ Θ, Q_{b, a}`. -/
def anchorSubsetProj {V : Type*} {c : ℕ} {A : Type*} [AddCommMonoid A] (P : V → Fin c → A)
    (e : Fin c ↪ V) (Θ : Finset (Fin c)) (a : Fin c) : A :=
  ∑ b ∈ Θ, anchorMat P e b a

theorem anchorSubsetProj_def {V : Type*} {c : ℕ} {A : Type*} [AddCommMonoid A]
    (P : V → Fin c → A) (e : Fin c ↪ V) (Θ : Finset (Fin c)) (a : Fin c) :
    anchorSubsetProj P e Θ a = ∑ b ∈ Θ, anchorMat P e b a := rfl

/-- Anchor-effect operator `D_{v, b} = ∑ a, Q_{b, a} P_{v, a} Q_{b, a}`. -/
def effectOp {V : Type*} {c : ℕ} {A : Type*} [NonUnitalNonAssocSemiring A]
    (P : V → Fin c → A) (e : Fin c ↪ V) (v : V) (b : Fin c) : A :=
  ∑ a : Fin c, anchorMat P e b a * P v a * anchorMat P e b a

theorem effectOp_def {V : Type*} {c : ℕ} {A : Type*} [NonUnitalNonAssocSemiring A]
    (P : V → Fin c → A) (e : Fin c ↪ V) (v : V) (b : Fin c) :
    effectOp P e v b = ∑ a : Fin c, anchorMat P e b a * P v a * anchorMat P e b a := rfl

/-- Explicit `(3 * t + 3)`-coloring function on `GadgetVertex t`. -/
def gadgetColoringFun (t : ℕ) : GadgetVertex t → Fin (3 * t + 3)
  | .anchor r => Fin.castSucc r
  | .center => Fin.last (3 * t + 2)
  | .ell _ o => Fin.castSucc o.1
  | .z _ b => Fin.castSucc b.1
  | .h i _ => Fin.castSucc (liftLabel t i)

theorem gadgetColoringFun_def (t : ℕ) (v : GadgetVertex t) :
    gadgetColoringFun t v =
      match v with
      | .anchor r => Fin.castSucc r
      | .center => Fin.last (3 * t + 2)
      | .ell _ o => Fin.castSucc o.1
      | .z _ b => Fin.castSucc b.1
      | .h i _ => Fin.castSucc (liftLabel t i) := by cases v <;> rfl

@[simp] theorem gadgetColoringFun_anchor (t : ℕ) (r : Fin (3 * t + 2)) :
    gadgetColoringFun t (.anchor r) = Fin.castSucc r := rfl
@[simp] theorem gadgetColoringFun_center (t : ℕ) :
    gadgetColoringFun t .center = Fin.last (3 * t + 2) := rfl
@[simp] theorem gadgetColoringFun_ell (t : ℕ) (i : Fin (2 * t)) (o : gadgetO t i) :
    gadgetColoringFun t (.ell i o) = Fin.castSucc o.1 := rfl
@[simp] theorem gadgetColoringFun_z (t : ℕ) (i : Fin (2 * t)) (b : labelSetGamma t) :
    gadgetColoringFun t (.z i b) = Fin.castSucc b.1 := rfl
@[simp] theorem gadgetColoringFun_h (t : ℕ) (i : Fin (2 * t)) (b : labelSetGamma t) :
    gadgetColoringFun t (.h i b) = Fin.castSucc (liftLabel t i) := rfl

end

/-! ### Graph instances, clique and adjacency API -/

public section

instance instFintypeGadgetVertex (t : ℕ) : Fintype (GadgetVertex t) :=
  Fintype.ofEquiv _ (gadgetVertexEquiv t).symm

instance instNonemptyGadgetVertex (t : ℕ) : Nonempty (GadgetVertex t) := ⟨.center⟩

/-- Vertex count formula `|V(H_t)| = (2 * t + 1) * (3 * t + 2) + 1`. -/
theorem card_gadgetVertex (t : ℕ) :
    Fintype.card (GadgetVertex t) = (2 * t + 1) * (3 * t + 2) + 1 := by
  rw [Fintype.card_congr (gadgetVertexEquiv t)]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, Fintype.card_sigma,
    Fintype.card_prod, Fintype.card_coe, gadgetO_card, labelSetGamma_card, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  ring

theorem mem_gadgetClique_iff {t : ℕ} {i : Fin (2 * t)} {v : GadgetVertex t} :
    v ∈ gadgetClique t i ↔ (∃ o, v = .ell i o) ∨ (∃ b, v = .z i b) := by
  simp only [gadgetClique_def, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.elim (fun ⟨o, ho⟩ ↦ Or.inl ⟨o, ho.symm⟩) (fun ⟨b, hb⟩ ↦ Or.inr ⟨b, hb.symm⟩),
    fun h ↦ h.elim (fun ⟨o, ho⟩ ↦ Or.inl ⟨o, ho.symm⟩) (fun ⟨b, hb⟩ ↦ Or.inr ⟨b, hb.symm⟩)⟩

@[simp] theorem ell_mem_gadgetClique (t : ℕ) (i : Fin (2 * t)) (o : gadgetO t i) :
    .ell i o ∈ gadgetClique t i := mem_gadgetClique_iff.mpr (Or.inl ⟨o, rfl⟩)

@[simp] theorem z_mem_gadgetClique (t : ℕ) (i : Fin (2 * t)) (b : labelSetGamma t) :
    .z i b ∈ gadgetClique t i := mem_gadgetClique_iff.mpr (Or.inr ⟨b, rfl⟩)

@[simp] theorem gadgetClique_card (t : ℕ) (i : Fin (2 * t)) :
    (gadgetClique t i).card = 2 * t + 1 := by
  have hdisj : Disjoint
      ((Finset.univ : Finset (gadgetO t i)).image (GadgetVertex.ell i))
      ((Finset.univ : Finset (labelSetGamma t)).image (GadgetVertex.z i)) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨o, rfl⟩; rcases h2 with ⟨b, hb⟩; cases hb
  rw [gadgetClique_def, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Finset.card_univ, Fintype.card_coe, Fintype.card_coe, gadgetO_card,
    labelSetGamma_card]
  omega

@[simp] theorem gadgetGraph_adj_anchor_left (t : ℕ) (b : Fin (3 * t + 2)) (v : GadgetVertex t) :
    (gadgetGraph t).Adj (.anchor b) v ↔ b ∉ gadgetList t v := Iff.rfl

@[simp] theorem gadgetGraph_adj_anchor_right (t : ℕ) (u : GadgetVertex t) (b : Fin (3 * t + 2)) :
    (gadgetGraph t).Adj u (.anchor b) ↔ b ∉ gadgetList t u := by
  rw [SimpleGraph.adj_comm, gadgetGraph_adj_anchor_left]

theorem gadgetGraph_adj_anchor_anchor (t : ℕ) (b b' : Fin (3 * t + 2)) :
    (gadgetGraph t).Adj (.anchor b) (.anchor b') ↔ b ≠ b' := by
  rw [gadgetGraph_adj_anchor_left, gadgetList_anchor, Finset.mem_singleton]

@[simp] theorem gadgetGraph_adj_center_h (t : ℕ) (i : Fin (2 * t)) (b : labelSetGamma t) :
    (gadgetGraph t).Adj .center (.h i b) := trivial
@[simp] theorem gadgetGraph_adj_h_center (t : ℕ) (i : Fin (2 * t)) (b : labelSetGamma t) :
    (gadgetGraph t).Adj (.h i b) .center := trivial
@[simp] theorem gadgetGraph_adj_h_z (t : ℕ) (i i' : Fin (2 * t)) (b b' : labelSetGamma t) :
    (gadgetGraph t).Adj (.h i b) (.z i' b') ↔ i = i' ∧ b = b' := Iff.rfl
@[simp] theorem gadgetGraph_adj_z_h (t : ℕ) (i i' : Fin (2 * t)) (b b' : labelSetGamma t) :
    (gadgetGraph t).Adj (.z i' b') (.h i b) ↔ i = i' ∧ b = b' := Iff.rfl
@[simp] theorem gadgetGraph_adj_ell_ell (t : ℕ) (i i' : Fin (2 * t)) (o : gadgetO t i)
    (o' : gadgetO t i') : (gadgetGraph t).Adj (.ell i o) (.ell i' o') ↔ i = i' ∧ o.1 ≠ o'.1 :=
  Iff.rfl
@[simp] theorem gadgetGraph_adj_ell_z (t : ℕ) (i i' : Fin (2 * t)) (o : gadgetO t i)
    (b : labelSetGamma t) : (gadgetGraph t).Adj (.ell i o) (.z i' b) ↔ i = i' := Iff.rfl
@[simp] theorem gadgetGraph_adj_z_ell (t : ℕ) (i i' : Fin (2 * t)) (b : labelSetGamma t)
    (o : gadgetO t i) : (gadgetGraph t).Adj (.z i' b) (.ell i o) ↔ i = i' := Iff.rfl
@[simp] theorem gadgetGraph_adj_z_z (t : ℕ) (i i' : Fin (2 * t)) (b b' : labelSetGamma t) :
    (gadgetGraph t).Adj (.z i b) (.z i' b') ↔ i = i' ∧ b.1 ≠ b'.1 := Iff.rfl

/-- Exhaustive `(E1)`–`(E5)` characterization of adjacency in `gadgetGraph t`. -/
theorem gadgetGraph_adj {t : ℕ} {u v : GadgetVertex t} :
    (gadgetGraph t).Adj u v ↔
      (∃ b b', b ≠ b' ∧ u = .anchor b ∧ v = .anchor b') ∨
      (∃ b w, (∀ r, w ≠ .anchor r) ∧ b ∉ gadgetList t w ∧
        ((u = w ∧ v = .anchor b) ∨ (u = .anchor b ∧ v = w))) ∨
      (∃ i : Fin (2 * t), u ∈ gadgetClique t i ∧ v ∈ gadgetClique t i ∧ u ≠ v) ∨
      (∃ i b, (u = .center ∧ v = .h i b) ∨ (u = .h i b ∧ v = .center)) ∨
      (∃ i b, (u = .h i b ∧ v = .z i b) ∨ (u = .z i b ∧ v = .h i b)) := by
  constructor
  · intro h; cases u with
    | anchor b => cases v with
      | anchor b' => exact Or.inl ⟨b, b', (gadgetGraph_adj_anchor_anchor t b b').mp h, rfl, rfl⟩
      | center =>
        exact Or.inr (Or.inl ⟨b, .center, (fun _ hc ↦ by cases hc), h, Or.inr ⟨rfl, rfl⟩⟩)
      | ell i o =>
        exact Or.inr (Or.inl ⟨b, .ell i o, (fun _ hc ↦ by cases hc), h, Or.inr ⟨rfl, rfl⟩⟩)
      | z i b' =>
        exact Or.inr (Or.inl ⟨b, .z i b', (fun _ hc ↦ by cases hc), h, Or.inr ⟨rfl, rfl⟩⟩)
      | h i b' =>
        exact Or.inr (Or.inl ⟨b, .h i b', (fun _ hc ↦ by cases hc), h, Or.inr ⟨rfl, rfl⟩⟩)
    | center => cases v with
      | anchor b =>
        exact Or.inr (Or.inl ⟨b, .center, (fun _ hc ↦ by cases hc), h, Or.inl ⟨rfl, rfl⟩⟩)
      | h i b => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, b, Or.inl ⟨rfl, rfl⟩⟩)))
      | _ => cases h
    | ell i o => cases v with
      | anchor b =>
        exact Or.inr (Or.inl ⟨b, .ell i o, (fun _ hc ↦ by cases hc), h, Or.inl ⟨rfl, rfl⟩⟩)
      | ell i' o' =>
        rcases (gadgetGraph_adj_ell_ell t i i' o o').mp h with ⟨rfl, hne⟩
        exact Or.inr (Or.inr (Or.inl ⟨i, ell_mem_gadgetClique t i o,
          ell_mem_gadgetClique t i o', fun heq ↦ by cases heq; exact hne rfl⟩))
      | z i' b =>
        have hi : i = i' := (gadgetGraph_adj_ell_z t i i' o b).mp h; subst hi
        exact Or.inr (Or.inr (Or.inl ⟨i, ell_mem_gadgetClique t i o, z_mem_gadgetClique t i b,
          fun heq ↦ by cases heq⟩))
      | _ => cases h
    | z i b => cases v with
      | anchor b' =>
        exact Or.inr (Or.inl ⟨b', .z i b, (fun _ hc ↦ by cases hc), h, Or.inl ⟨rfl, rfl⟩⟩)
      | ell i' o =>
        have hi : i' = i := (gadgetGraph_adj_z_ell t i' i b o).mp h; subst hi
        exact Or.inr (Or.inr (Or.inl ⟨i', z_mem_gadgetClique t i' b, ell_mem_gadgetClique t i' o,
          fun heq ↦ by cases heq⟩))
      | z i' b' =>
        rcases (gadgetGraph_adj_z_z t i i' b b').mp h with ⟨rfl, hne⟩
        exact Or.inr (Or.inr (Or.inl ⟨i, z_mem_gadgetClique t i b, z_mem_gadgetClique t i b',
          fun heq ↦ by cases heq; exact hne rfl⟩))
      | h i' b' =>
        rcases (gadgetGraph_adj_z_h t i' i b' b).mp h with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i', b', Or.inr ⟨rfl, rfl⟩⟩)))
      | center => cases h
    | h i b => cases v with
      | anchor b' =>
        exact Or.inr (Or.inl ⟨b', .h i b, (fun _ hc ↦ by cases hc), h, Or.inl ⟨rfl, rfl⟩⟩)
      | center => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, b, Or.inr ⟨rfl, rfl⟩⟩)))
      | z i' b' =>
        rcases (gadgetGraph_adj_h_z t i i' b b').mp h with ⟨rfl, rfl⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, b, Or.inl ⟨rfl, rfl⟩⟩)))
      | _ => cases h
  · rintro (⟨b, b', hne, rfl, rfl⟩ | ⟨b, w, _, hnot, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨i, hu, hv, hne⟩ | ⟨i, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
        ⟨i, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (gadgetGraph_adj_anchor_anchor t b b').mpr hne
    · exact (gadgetGraph_adj_anchor_right t u b).mpr hnot
    · exact (gadgetGraph_adj_anchor_left t b v).mpr hnot
    · rcases mem_gadgetClique_iff.mp hu with ⟨o, rfl⟩ | ⟨b, rfl⟩ <;>
        rcases mem_gadgetClique_iff.mp hv with ⟨o', rfl⟩ | ⟨b', rfl⟩
      · exact ⟨rfl, fun hval ↦ hne (congrArg (GadgetVertex.ell i) (Subtype.ext hval))⟩
      · exact rfl
      · exact rfl
      · exact ⟨rfl, fun hval ↦ hne (congrArg (GadgetVertex.z i) (Subtype.ext hval))⟩
    · exact trivial
    · exact trivial
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

theorem gadgetGraph_adj_of_mem_gadgetClique {t : ℕ} {i : Fin (2 * t)} {u v : GadgetVertex t}
    (hu : u ∈ gadgetClique t i) (hv : v ∈ gadgetClique t i) (huv : u ≠ v) :
    (gadgetGraph t).Adj u v := gadgetGraph_adj.mpr (Or.inr (Or.inr (Or.inl ⟨i, hu, hv, huv⟩)))

theorem gadgetClique_isClique (t : ℕ) (i : Fin (2 * t)) :
    (gadgetGraph t).IsClique (gadgetClique t i : Set (GadgetVertex t)) :=
  fun _ hu _ hv huv ↦ gadgetGraph_adj_of_mem_gadgetClique hu hv huv

/-- Asymmetric `(E1)`–`(E5)` case elimination for edges of `gadgetGraph t`. -/
theorem gadgetGraph_adj_cases {t : ℕ} {R : GadgetVertex t → GadgetVertex t → Prop}
    (hsymm : ∀ {u v}, R u v → R v u)
    (hanchor : ∀ {u : GadgetVertex t} {b : Fin (3 * t + 2)},
      (gadgetGraph t).Adj u (.anchor b) → R u (.anchor b))
    (hfh : ∀ (i : Fin (2 * t)) (b : labelSetGamma t), R .center (.h i b))
    (hhz : ∀ (i : Fin (2 * t)) (b : labelSetGamma t), R (.h i b) (.z i b))
    (hclique : ∀ (i : Fin (2 * t)) {u v : GadgetVertex t},
      u ∈ gadgetClique t i → v ∈ gadgetClique t i → u ≠ v → R u v) :
    ∀ {u v : GadgetVertex t}, (gadgetGraph t).Adj u v → R u v := by
  intro u v hadj
  rcases gadgetGraph_adj.mp hadj with
    ⟨b, b', hne, rfl, rfl⟩ | ⟨b, w, _, hnot, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨i, hu, hv, hne⟩ | ⟨i, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hanchor ((gadgetGraph_adj_anchor_anchor t b b').mpr hne)
  · exact hanchor ((gadgetGraph_adj_anchor_right t u b).mpr hnot)
  · exact hsymm (hanchor ((gadgetGraph_adj_anchor_right t v b).mpr hnot))
  · exact hclique i hu hv hne
  · exact hfh i b
  · exact hsymm (hfh i b)
  · exact hhz i b
  · exact hsymm (hhz i b)

theorem gadgetAnchorEmb_adj (t : ℕ) {b₁ b₂ : Fin (3 * t + 2)} (h : b₁ ≠ b₂) :
    (gadgetGraph t).Adj (gadgetAnchorEmb t b₁) (gadgetAnchorEmb t b₂) :=
  (gadgetGraph_adj_anchor_anchor t b₁ b₂).mpr h

theorem mem_gadgetList_iff_not_adj (t : ℕ) (v : GadgetVertex t) (b : Fin (3 * t + 2)) :
    b ∈ gadgetList t v ↔ ¬ (gadgetGraph t).Adj v (.anchor b) := by
  rw [gadgetGraph_adj_anchor_right, not_not]

theorem gadgetList_eq_not_adj (t : ℕ) (v : GadgetVertex t) :
    gadgetList t v = Finset.univ.filter fun b ↦ ¬ (gadgetGraph t).Adj v (.anchor b) := by
  ext b; rw [Finset.mem_filter, mem_gadgetList_iff_not_adj]; simp

/-! ### Anchor-effect lemma (`lem_effects`) and the $M_2(\mathbb{C})$ example -/

@[simp] theorem mem_anchorList {V : Type*} {X : SimpleGraph V} {c : ℕ} {e : Fin c ↪ V} {v : V}
    {b : Fin c} : b ∈ anchorList X e v ↔ ¬ X.Adj v (e b) := by
  classical
  simp [anchorList_def]

@[simp] theorem anchorList_gadgetGraph (t : ℕ) (v : GadgetVertex t) :
    anchorList (gadgetGraph t) (gadgetAnchorEmb t) v = gadgetList t v := by
  ext b; rw [mem_anchorList, mem_gadgetList_iff_not_adj]; rfl

@[simp] theorem anchorSubsetProj_empty {V : Type*} {c : ℕ} {A : Type*} [AddCommMonoid A]
    (P : V → Fin c → A) (e : Fin c ↪ V) (a : Fin c) : anchorSubsetProj P e ∅ a = 0 := by
  simp [anchorSubsetProj_def]

@[simp] theorem anchorSubsetProj_singleton {V : Type*} {c : ℕ} {A : Type*} [AddCommMonoid A]
    (P : V → Fin c → A) (e : Fin c ↪ V) (b a : Fin c) :
    anchorSubsetProj P e {b} a = anchorMat P e b a := by simp [anchorSubsetProj_def]

theorem anchorSubsetProj_insert {V : Type*} {c : ℕ} {A : Type*} [AddCommMonoid A]
    (P : V → Fin c → A) (e : Fin c ↪ V) {b : Fin c} {Θ : Finset (Fin c)} (hb : b ∉ Θ)
    (a : Fin c) :
    anchorSubsetProj P e (insert b Θ) a = anchorMat P e b a + anchorSubsetProj P e Θ a := by
  simp [anchorSubsetProj_def, Finset.sum_insert hb]

theorem lem_effects_a_row_sum {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*}
    [Ring A] [StarRing A] (e : Fin c ↪ V) {P : V → Fin c → A} (hP : IsCStarColoring X c P)
    (b : Fin c) : ∑ a : Fin c, anchorMat P e b a = 1 := hP.sum_eq_one (e b)

theorem lem_effects_a_orthog_color {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*}
    [CStarAlgebra A] (e : Fin c ↪ V) {P : V → Fin c → A} (hP : IsCStarColoring X c P)
    (b : Fin c) {a a' : Fin c} (haa' : a ≠ a') :
    anchorMat P e b a * anchorMat P e b a' = 0 := hP.orthog_colors haa'

theorem lem_effects_a_orthog_anchor {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*}
    [Ring A] [StarRing A] (e : Fin c ↪ V)
    (he : ∀ {b₁ b₂ : Fin c}, b₁ ≠ b₂ → X.Adj (e b₁) (e b₂)) {P : V → Fin c → A}
    (hP : IsCStarColoring X c P) {b b' : Fin c} (hbb' : b ≠ b') (a : Fin c) :
    anchorMat P e b a * anchorMat P e b' a = 0 := hP.orthog_adj (he hbb') a

theorem lem_effects_a_subset_isStarProjection {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*}
    [Ring A] [StarRing A] (e : Fin c ↪ V)
    (he : ∀ {b₁ b₂ : Fin c}, b₁ ≠ b₂ → X.Adj (e b₁) (e b₂)) {P : V → Fin c → A}
    (hP : IsCStarColoring X c P) (Θ : Finset (Fin c)) (a : Fin c) :
    IsStarProjection (anchorSubsetProj P e Θ a) :=
  isStarProjection_sum_of_orthog (fun _ _ ↦ hP.isProj _ a)
    (fun _ _ _ _ hbb' ↦ hP.orthog_adj (he hbb') a)

theorem lem_effects_a_col_sum {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*}
    [CStarAlgebra A] (e : Fin c ↪ V) (he : ∀ {b₁ b₂ : Fin c}, b₁ ≠ b₂ → X.Adj (e b₁) (e b₂))
    {P : V → Fin c → A} (hP : IsCStarColoring X c P) (a : Fin c) :
    ∑ b : Fin c, anchorMat P e b a = 1 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let U : Fin c → A := fun a' ↦ anchorSubsetProj P e Finset.univ a'
  have hU_nonneg : ∀ a' ∈ (Finset.univ : Finset (Fin c)), 0 ≤ 1 - U a' := fun a' _ ↦
    sub_nonneg.mpr (lem_effects_a_subset_isStarProjection e he hP Finset.univ a').le_one
  have hsum_zero : ∑ a' : Fin c, (1 - U a') = 0 := by
    have hsum_U : ∑ a' : Fin c, U a' = (c : ℕ) • (1 : A) := by
      calc ∑ a' : Fin c, U a'
        _ = ∑ b : Fin c, ∑ a' : Fin c, anchorMat P e b a' := Finset.sum_comm
        _ = ∑ _b : Fin c, (1 : A) := Finset.sum_congr rfl fun b _ ↦ lem_effects_a_row_sum e hP b
        _ = (c : ℕ) • (1 : A) := by simp
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsum_U,
      sub_self]
  exact (sub_eq_zero.mp (eq_zero_of_sum_eq_zero_of_nonneg hU_nonneg hsum_zero
    (Finset.mem_univ a))).symm

theorem anchorSubsetProj_univ {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*}
    [CStarAlgebra A] (e : Fin c ↪ V) (he : ∀ {b₁ b₂ : Fin c}, b₁ ≠ b₂ → X.Adj (e b₁) (e b₂))
    {P : V → Fin c → A} (hP : IsCStarColoring X c P) (a : Fin c) :
    anchorSubsetProj P e Finset.univ a = 1 := lem_effects_a_col_sum e he hP a

theorem lem_effects_a_subset_mul {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*}
    [Ring A] [StarRing A] (e : Fin c ↪ V)
    (he : ∀ {b₁ b₂ : Fin c}, b₁ ≠ b₂ → X.Adj (e b₁) (e b₂)) {P : V → Fin c → A}
    (hP : IsCStarColoring X c P) (Θ Θ' : Finset (Fin c)) (a : Fin c) :
    anchorSubsetProj P e Θ a * anchorSubsetProj P e Θ' a = anchorSubsetProj P e (Θ ∩ Θ') a := by
  classical
  rw [anchorSubsetProj_def, anchorSubsetProj_def, Finset.sum_mul]
  calc ∑ b ∈ Θ, anchorMat P e b a * ∑ b' ∈ Θ', anchorMat P e b' a
    _ = ∑ b ∈ Θ, if b ∈ Θ' then anchorMat P e b a else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      by_cases hb : b ∈ Θ'
      · simp only [hb, ↓reduceIte]
        rw [Finset.sum_eq_single b]
        · exact (hP.isProj (e b) a).isIdempotentElem.eq
        · intro b' _ hne; exact hP.orthog_adj (he hne.symm) a
        · intro hnb; exact absurd hb hnb
      · simp only [hb, ↓reduceIte]
        exact Finset.sum_eq_zero fun b' hb' ↦ hP.orthog_adj (he fun h ↦ hb (by rw [h]; exact hb')) a
    _ = ∑ b ∈ Θ ∩ Θ', anchorMat P e b a := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

theorem lem_effects_b {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*} [CStarAlgebra A]
    (e : Fin c ↪ V) (he : ∀ {b₁ b₂ : Fin c}, b₁ ≠ b₂ → X.Adj (e b₁) (e b₂)) {P : V → Fin c → A}
    (hP : IsCStarColoring X c P) (v : V) (a : Fin c) :
    P v a * anchorSubsetProj P e (anchorList X e v) a = P v a ∧
      anchorSubsetProj P e (anchorList X e v) a * P v a = P v a := by
  classical
  constructor
  · calc P v a * anchorSubsetProj P e (anchorList X e v) a
      _ = ∑ b ∈ anchorList X e v, P v a * anchorMat P e b a := by
        simp [anchorSubsetProj_def, Finset.mul_sum]
      _ = ∑ b : Fin c, P v a * anchorMat P e b a :=
        Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦
          hP.orthog_adj (by simpa [mem_anchorList] using hb) a
      _ = P v a := by rw [← Finset.mul_sum, lem_effects_a_col_sum e he hP a, mul_one]
  · calc anchorSubsetProj P e (anchorList X e v) a * P v a
      _ = ∑ b ∈ anchorList X e v, anchorMat P e b a * P v a := by
        simp [anchorSubsetProj_def, Finset.sum_mul]
      _ = ∑ b : Fin c, anchorMat P e b a * P v a :=
        Finset.sum_subset (Finset.subset_univ _) fun b _ hb ↦
          hP.orthog_adj (by simpa [mem_anchorList] using hb : X.Adj v (e b)).symm a
      _ = P v a := by rw [← Finset.sum_mul, lem_effects_a_col_sum e he hP a, one_mul]

theorem lem_effects_c_eq {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*}
    [Ring A] [StarRing A] (e : Fin c ↪ V) {P : V → Fin c → A} (hP : IsCStarColoring X c P)
    (v : V) (b : Fin c) :
    effectOp P e v b =
      ∑ a : Fin c, star (P v a * anchorMat P e b a) * (P v a * anchorMat P e b a) := by
  rw [effectOp_def]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [star_mul, anchorMat_def, (hP.isProj (e b) a).isSelfAdjoint.star_eq,
    (hP.isProj v a).isSelfAdjoint.star_eq]
  calc P (e b) a * P v a * P (e b) a
    _ = P (e b) a * (P v a * P v a) * P (e b) a := by rw [(hP.isProj v a).isIdempotentElem.eq]
    _ = P (e b) a * P v a * (P v a * P (e b) a) := by simp only [mul_assoc]

theorem effectOp_isSelfAdjoint {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*}
    [Ring A] [StarRing A] (e : Fin c ↪ V) {P : V → Fin c → A} (hP : IsCStarColoring X c P)
    (v : V) (b : Fin c) : IsSelfAdjoint (effectOp P e v b) := by
  rw [lem_effects_c_eq e hP v b, IsSelfAdjoint, star_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [star_mul, star_star]

theorem effectOp_nonneg_le_one {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (e : Fin c ↪ V)
    {P : V → Fin c → A} (hP : IsCStarColoring X c P) (v : V) (b : Fin c) :
    0 ≤ effectOp P e v b ∧ effectOp P e v b ≤ 1 := by
  refine ⟨by rw [lem_effects_c_eq e hP v b]; exact sum_nonneg fun a _ ↦ star_mul_self_nonneg _, ?_⟩
  rw [effectOp_def, ← lem_effects_a_row_sum e hP b]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have hconj := conjugate_le_conjugate (hP.isProj v a).le_one (anchorMat P e b a)
  rwa [anchorMat_def, (hP.isProj (e b) a).isSelfAdjoint.star_eq, mul_one,
    (hP.isProj (e b) a).isIdempotentElem.eq] at hconj

theorem lem_effects_c_nonneg_le_one {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*}
    [CStarAlgebra A] (e : Fin c ↪ V) {P : V → Fin c → A} (hP : IsCStarColoring X c P)
    (v : V) (b : Fin c) :
    (CStarAlgebra.spectralOrder A).le 0 (effectOp P e v b) ∧
      (CStarAlgebra.spectralOrder A).le (effectOp P e v b) 1 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  exact effectOp_nonneg_le_one e hP v b

theorem lem_effects_d {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*} [CStarAlgebra A]
    (e : Fin c ↪ V) (he : ∀ {b₁ b₂ : Fin c}, b₁ ≠ b₂ → X.Adj (e b₁) (e b₂)) {P : V → Fin c → A}
    (hP : IsCStarColoring X c P) {v : V} {b b' : Fin c} (hbb' : b ≠ b')
    (hlist : anchorList X e v = {b, b'}) : effectOp P e v b + effectOp P e v b' = 1 := by
  let Q : Fin c → A := fun a ↦ anchorMat P e b a
  let Q' : Fin c → A := fun a ↦ anchorMat P e b' a
  let Qbar : Fin c → A := fun a ↦ Q a + Q' a
  have hQbar_eq : ∀ a : Fin c, anchorSubsetProj P e (anchorList X e v) a = Qbar a := fun a ↦ by
    rw [hlist, anchorSubsetProj_def, Finset.sum_pair hbb']
  have hQ_sa : ∀ a, IsSelfAdjoint (Q a) := fun a ↦ (hP.isProj (e b) a).isSelfAdjoint
  have hQ'_sa : ∀ a, IsSelfAdjoint (Q' a) := fun a ↦ (hP.isProj (e b') a).isSelfAdjoint
  have hP_sa : ∀ a, IsSelfAdjoint (P v a) := fun a ↦ (hP.isProj v a).isSelfAdjoint
  have hQQ : ∀ a, Q a * Q a = Q a := fun a ↦ (hP.isProj (e b) a).isIdempotentElem.eq
  have hQbar_proj : ∀ a, IsStarProjection (Qbar a) := fun a ↦ by
    rw [← hQbar_eq a]; exact lem_effects_a_subset_isStarProjection e he hP (anchorList X e v) a
  have hQ_Qbar : ∀ a, Q a * Qbar a = Q a := fun a ↦ by
    dsimp only [Qbar, Q, Q']
    rw [mul_add, hQQ a, lem_effects_a_orthog_anchor e he hP hbb' a, add_zero]
  have hQbar_P : ∀ a, Qbar a * P v a = P v a := fun a ↦ by
    rw [← hQbar_eq a]; exact (lem_effects_b e he hP v a).2
  have hP_Qbar : ∀ a, P v a * Qbar a = P v a := fun a ↦ by
    rw [← hQbar_eq a]; exact (lem_effects_b e he hP v a).1
  let P' : Fin c → A := fun a ↦ Qbar a - P v a
  have hP'_sa : ∀ a, IsSelfAdjoint (P' a) := fun a ↦ (hQbar_proj a).isSelfAdjoint.sub (hP_sa a)
  have hP'_proj : ∀ a, IsStarProjection (P' a) := fun a ↦ ⟨by
    change (Qbar a - P v a) * (Qbar a - P v a) = Qbar a - P v a
    rw [sub_mul, mul_sub, mul_sub, (hQbar_proj a).isIdempotentElem.eq, hQbar_P a, hP_Qbar a,
      (hP.isProj v a).isIdempotentElem.eq]; abel, hP'_sa a⟩
  have hP'_sum : ∑ a : Fin c, P' a = 1 := by
    dsimp only [P', Qbar, Q, Q']
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, lem_effects_a_row_sum e hP b,
      lem_effects_a_row_sum e hP b', hP.sum_eq_one v]
    abel
  have hP'_orth : ∀ a a', a ≠ a' → P' a * P' a' = 0 := fun a a' haa' ↦
    orthog_of_sum_eq_one (fun _ _ ↦ hP'_proj _) hP'_sum (Finset.mem_univ a)
      (Finset.mem_univ a') haa'
  let Z : A := ∑ a : Fin c, Q' a * P v a
  have hZ_eq₁ : Z = 1 - ∑ a : Fin c, Q a * P v a := by
    have hsum : ∑ a : Fin c, Q a * P v a + Z = 1 := by
      calc ∑ a : Fin c, Q a * P v a + ∑ a : Fin c, Q' a * P v a
        _ = ∑ a : Fin c, Qbar a * P v a := by simp only [Qbar, add_mul, Finset.sum_add_distrib]
        _ = ∑ a : Fin c, P v a := Finset.sum_congr rfl fun a _ ↦ hQbar_P a
        _ = 1 := hP.sum_eq_one v
    exact eq_sub_of_add_eq' hsum
  have hZ_eq₂ : Z = ∑ a : Fin c, Q a * P' a := by
    calc Z
      _ = ∑ a : Fin c, Q a - ∑ a : Fin c, Q a * P v a := by
        rw [hZ_eq₁]; exact congrArg (· - _) (lem_effects_a_row_sum e hP b).symm
      _ = ∑ a : Fin c, (Q a * Qbar a - Q a * P v a) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hQ_Qbar a]
      _ = ∑ a : Fin c, Q a * P' a := Finset.sum_congr rfl fun a _ ↦ (mul_sub _ _ _).symm
  have hZZ₁ : Z * star Z = effectOp P e v b' := by
    have hstarZ : star Z = ∑ a' : Fin c, P v a' * Q' a' := by
      simp only [Z, star_sum, star_mul]
      exact Finset.sum_congr rfl fun a' _ ↦ by rw [(hP_sa a').star_eq, (hQ'_sa a').star_eq]
    rw [hstarZ]; change (∑ a : Fin c, Q' a * P v a) * (∑ a' : Fin c, P v a' * Q' a') = _
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single a]
    · rw [mul_assoc, ← mul_assoc (P v a) (P v a), (hP.isProj v a).isIdempotentElem.eq, mul_assoc]
    · intro a' _ haa'
      rw [mul_assoc, ← mul_assoc (P v a) (P v a'), hP.orthog_colors haa'.symm, zero_mul, mul_zero]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hZZ₂ : Z * star Z = 1 - effectOp P e v b := by
    have hstarZ : star Z = ∑ a' : Fin c, P' a' * Q a' := by
      simp only [hZ_eq₂, star_sum, star_mul]
      exact Finset.sum_congr rfl fun a' _ ↦ by rw [(hP'_sa a').star_eq, (hQ_sa a').star_eq]
    rw [hstarZ, hZ_eq₂, Finset.sum_mul]
    calc ∑ a : Fin c, (Q a * P' a) * ∑ a' : Fin c, P' a' * Q a'
      _ = ∑ a : Fin c, Q a * P' a * Q a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single a]
        · rw [mul_assoc, ← mul_assoc (P' a) (P' a), (hP'_proj a).isIdempotentElem.eq, mul_assoc]
        · intro a' _ haa'
          rw [mul_assoc, ← mul_assoc (P' a) (P' a'), hP'_orth a a' haa'.symm, zero_mul, mul_zero]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      _ = ∑ a : Fin c, (Q a - Q a * P v a * Q a) :=
        Finset.sum_congr rfl fun a _ ↦ by simp only [P', mul_sub, sub_mul, hQ_Qbar a, hQQ a]
      _ = 1 - effectOp P e v b := by
        rw [Finset.sum_sub_distrib]; exact congrArg (· - _) (lem_effects_a_row_sum e hP b)
  exact (eq_add_of_sub_eq' (hZZ₁.symm.trans hZZ₂).symm).symm

theorem lem_effects_e {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*} [CStarAlgebra A]
    (e : Fin c ↪ V) (he : ∀ {b₁ b₂ : Fin c}, b₁ ≠ b₂ → X.Adj (e b₁) (e b₂)) {P : V → Fin c → A}
    (hP : IsCStarColoring X c P) {u v : V} {b : Fin c} (hadj : X.Adj u v)
    (hinter : anchorList X e u ∩ anchorList X e v = {b}) :
    effectOp P e v b * effectOp P e u b = 0 := by
  have hinter' : anchorList X e v ∩ anchorList X e u = {b} := by
    rw [Finset.inter_comm]; exact hinter
  have hmid : ∀ a : Fin c, P v a * anchorMat P e b a * P u a = 0 := fun a ↦ by
    have hQ : anchorSubsetProj P e (anchorList X e v) a *
        anchorSubsetProj P e (anchorList X e u) a = anchorMat P e b a := by
      rw [lem_effects_a_subset_mul e he hP, hinter', anchorSubsetProj_singleton]
    calc P v a * anchorMat P e b a * P u a
      _ = (P v a * anchorSubsetProj P e (anchorList X e v) a) *
          (anchorSubsetProj P e (anchorList X e u) a * P u a) := by
        rw [← hQ]; simp only [mul_assoc]
      _ = P v a * P u a := by rw [(lem_effects_b e he hP v a).1, (lem_effects_b e he hP u a).2]
      _ = 0 := hP.orthog_adj hadj.symm a
  rw [effectOp_def, effectOp_def, Finset.sum_mul]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single a]
  · calc (anchorMat P e b a * P v a * anchorMat P e b a) *
        (anchorMat P e b a * P u a * anchorMat P e b a)
      _ = anchorMat P e b a * (P v a * (anchorMat P e b a * anchorMat P e b a) * P u a) *
          anchorMat P e b a := by simp only [mul_assoc]
      _ = anchorMat P e b a * (P v a * anchorMat P e b a * P u a) * anchorMat P e b a := by
        rw [anchorMat_def, (hP.isProj (e b) a).isIdempotentElem.eq]
      _ = 0 := by rw [hmid a, mul_zero, zero_mul]
  · intro a' _ haa'
    calc (anchorMat P e b a * P v a * anchorMat P e b a) *
        (anchorMat P e b a' * P u a' * anchorMat P e b a')
      _ = anchorMat P e b a * P v a * (anchorMat P e b a * anchorMat P e b a') *
          (P u a' * anchorMat P e b a') := by simp only [mul_assoc]
      _ = 0 := by rw [lem_effects_a_orthog_color e hP b haa'.symm, mul_zero, zero_mul]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Anchor-effect calculus for a projective coloring `P` relative to a clique of anchors `e`. -/
theorem lem_effects {V : Type*} {X : SimpleGraph V} {c : ℕ} {A : Type*} [CStarAlgebra A]
    (e : Fin c ↪ V) (he : ∀ {b₁ b₂ : Fin c}, b₁ ≠ b₂ → X.Adj (e b₁) (e b₂)) {P : V → Fin c → A}
    (hP : IsCStarColoring X c P) :
    ((∀ b, ∑ a : Fin c, anchorMat P e b a = 1) ∧
      (∀ a, ∑ b : Fin c, anchorMat P e b a = 1) ∧
      (∀ b {a a'}, a ≠ a' → anchorMat P e b a * anchorMat P e b a' = 0) ∧
      (∀ {b b'} a, b ≠ b' → anchorMat P e b a * anchorMat P e b' a = 0) ∧
      (∀ Θ a, IsStarProjection (anchorSubsetProj P e Θ a)) ∧
      (∀ Θ Θ' a, anchorSubsetProj P e Θ a * anchorSubsetProj P e Θ' a =
        anchorSubsetProj P e (Θ ∩ Θ') a)) ∧
    (∀ v a, P v a * anchorSubsetProj P e (anchorList X e v) a = P v a ∧
      anchorSubsetProj P e (anchorList X e v) a * P v a = P v a) ∧
    (∀ v b, effectOp P e v b =
        ∑ a : Fin c, star (P v a * anchorMat P e b a) * (P v a * anchorMat P e b a) ∧
      (CStarAlgebra.spectralOrder A).le 0 (effectOp P e v b) ∧
      (CStarAlgebra.spectralOrder A).le (effectOp P e v b) 1) ∧
    (∀ {v} {b b' : Fin c}, b ≠ b' → anchorList X e v = {b, b'} →
      effectOp P e v b + effectOp P e v b' = 1) ∧
    (∀ {u v : V} {b : Fin c}, X.Adj u v → anchorList X e u ∩ anchorList X e v = {b} →
      effectOp P e v b * effectOp P e u b = 0) :=
  ⟨⟨lem_effects_a_row_sum e hP, lem_effects_a_col_sum e he hP,
    fun b _ _ h ↦ lem_effects_a_orthog_color e hP b h,
    fun {_ _} a h ↦ lem_effects_a_orthog_anchor e he hP h a,
    lem_effects_a_subset_isStarProjection e he hP, lem_effects_a_subset_mul e he hP⟩,
   lem_effects_b e he hP,
   fun v b ↦ ⟨lem_effects_c_eq e hP v b, lem_effects_c_nonneg_le_one e hP v b⟩,
   fun hne hlist ↦ lem_effects_d e he hP hne hlist,
   fun hadj hinter ↦ lem_effects_e e he hP hadj hinter⟩

section M2Example

open scoped Matrix

/-- Auxiliary `4`-vertex graph used to illustrate non-projection effect operators in `M₂(ℂ)`. -/
def exGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u.1 < 3 ∧ v.1 < 3
  symm := ⟨fun _ _ ⟨hne, hu, hv⟩ ↦ ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Anchor embedding `Fin 3 ↪ Fin 4` into `exGraph`. -/
def exAnchorEmb : Fin 3 ↪ Fin 4 := ⟨Fin.castSucc, Fin.castSucc_injective 3⟩

theorem exAnchorEmb_adj {b₁ b₂ : Fin 3} (h : b₁ ≠ b₂) :
    exGraph.Adj (exAnchorEmb b₁) (exAnchorEmb b₂) :=
  ⟨fun heq ↦ h (Fin.castSucc_injective 3 heq), b₁.2, b₂.2⟩

/-- Orthogonal projection `Π` onto the span of `(1, 0)` in `M₂(ℂ)`. -/
noncomputable def exPi : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix !![1, 0; 0, 0]

/-- Orthogonal projection `Π'` onto the span of `(1, 1)` in `M₂(ℂ)`. -/
noncomputable def exPi' : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix !![(1 / 2 : ℂ), (1 / 2 : ℂ); (1 / 2 : ℂ), (1 / 2 : ℂ)]

/-- Explicit projective `3`-coloring of `exGraph` in `M₂(ℂ)`. -/
noncomputable def exColoring (v : Fin 4) (a : Fin 3) : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  if v.1 = 0 then (if a.1 = 0 then exPi else if a.1 = 1 then 1 - exPi else 0)
  else if v.1 = 1 then (if a.1 = 0 then 1 - exPi else if a.1 = 1 then exPi else 0)
  else if v.1 = 2 then (if a.1 = 2 then 1 else 0)
  else (if a.1 = 0 then 1 - exPi' else if a.1 = 2 then exPi' else 0)

private theorem exPi_isProj : IsStarProjection exPi := ⟨by
  change exPi * exPi = exPi; ext i j
  fin_cases i <;> fin_cases j <;> simp [exPi, CStarMatrix.mul_apply, Fin.sum_univ_two], by
  rw [IsSelfAdjoint]; ext i j
  fin_cases i <;> fin_cases j <;> simp [exPi, CStarMatrix.star_apply]⟩

private theorem exPi'_isProj : IsStarProjection exPi' := ⟨by
  change exPi' * exPi' = exPi'; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exPi', CStarMatrix.mul_apply, Fin.sum_univ_two] <;> norm_num, by
  rw [IsSelfAdjoint]; ext i j
  fin_cases i <;> fin_cases j <;> simp [exPi', CStarMatrix.star_apply]⟩

private theorem exPi_mul_one_sub : exPi * (1 - exPi) = 0 := by
  rw [mul_sub, mul_one, exPi_isProj.isIdempotentElem.eq, sub_self]

private theorem one_sub_exPi_mul : (1 - exPi) * exPi = 0 := by
  rw [sub_mul, one_mul, exPi_isProj.isIdempotentElem.eq, sub_self]

theorem exColoring_isCStarColoring : IsCStarColoring exGraph 3 exColoring := by
  refine ⟨?_, ?_, ?_⟩
  · intro v a; fin_cases v <;> fin_cases a <;>
      simp [exColoring, exPi_isProj, exPi_isProj.one_sub, exPi'_isProj, exPi'_isProj.one_sub,
        IsStarProjection.zero, IsStarProjection.one]
  · intro v; fin_cases v <;> rw [Fin.sum_univ_three] <;> simp [exColoring]
  · intro u v huv a
    rcases huv with ⟨hne, hu, hv⟩
    have hne' : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
    interval_cases h1 : u.1 <;> interval_cases h2 : v.1 <;>
      first
      | omega
      | (fin_cases a <;> dsimp only <;>
          simp [exColoring, h1, h2, exPi_mul_one_sub, one_sub_exPi_mul])

theorem exEffect_zero : effectOp exColoring exAnchorEmb 3 0 = ((1 / 2 : ℂ) • exPi) := by
  rw [effectOp_def, Fin.sum_univ_three]; ext i j
  (fin_cases i <;> fin_cases j <;>
    simp [anchorMat_def, exAnchorEmb, exColoring, exPi, exPi', CStarMatrix.mul_apply,
      Fin.sum_univ_two]); norm_num

theorem exEffect_one : effectOp exColoring exAnchorEmb 3 1 = ((1 / 2 : ℂ) • (1 - exPi)) := by
  rw [effectOp_def, Fin.sum_univ_three]; ext i j
  (fin_cases i <;> fin_cases j <;>
    simp [anchorMat_def, exAnchorEmb, exColoring, exPi, exPi', CStarMatrix.mul_apply,
      Fin.sum_univ_two]); norm_num

theorem exEffect_two : effectOp exColoring exAnchorEmb 3 2 = exPi' := by
  rw [effectOp_def, Fin.sum_univ_three]; ext i j
  fin_cases i <;> fin_cases j <;> simp [anchorMat_def, exAnchorEmb, exColoring, exPi']

theorem exEffect_zero_not_isIdempotentElem :
    ¬ IsIdempotentElem (effectOp exColoring exAnchorEmb 3 0) := by
  intro hidem; rw [exEffect_zero] at hidem
  have h00 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hidem.eq
  simp only [CStarMatrix.mul_apply, Fin.sum_univ_two, CStarMatrix.smul_apply, exPi,
    CStarMatrix.ofMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul] at h00
  norm_num at h00

theorem exEffect_zero_not_isStarProjection :
    ¬ IsStarProjection (effectOp exColoring exAnchorEmb 3 0) :=
  fun hp ↦ exEffect_zero_not_isIdempotentElem hp.isIdempotentElem

theorem exEffect_sum_eq :
    ∑ b : Fin 3, effectOp exColoring exAnchorEmb 3 b = (1 / 2 : ℂ) • 1 + exPi' := by
  rw [Fin.sum_univ_three, exEffect_zero, exEffect_one, exEffect_two]; ext i j
  fin_cases i <;> fin_cases j <;> simp [exPi, exPi']

theorem exEffect_sum_ne_one : ∑ b : Fin 3, effectOp exColoring exAnchorEmb 3 b ≠ 1 := by
  intro hsum; rw [exEffect_sum_eq] at hsum
  have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hsum
  simp [exPi'] at h01

end M2Example

/-! ### Non-`(3t + 2)`-C⋆-colorability and `(3t + 3)`-coloring of $H_t$ (`prop_H`) -/

private theorem effectOp_center_eq_zero_of_lt {t : ℕ} {A : Type*} [CStarAlgebra A]
    {P : GadgetVertex t → Fin (3 * t + 2) → A} (hP : IsCStarColoring (gadgetGraph t) (3 * t + 2) P)
    (i : Fin (2 * t)) : effectOp P (gadgetAnchorEmb t) .center (liftLabel t i) = 0 := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have he : ∀ {b₁ b₂ : Fin (3 * t + 2)}, b₁ ≠ b₂ →
      (gadgetGraph t).Adj (gadgetAnchorEmb t b₁) (gadgetAnchorEmb t b₂) :=
    fun h ↦ gadgetAnchorEmb_adj t h
  let Φ : A := effectOp P (gadgetAnchorEmb t) .center (liftLabel t i)
  have hΦ_star : star Φ = Φ :=
    (effectOp_isSelfAdjoint (gadgetAnchorEmb t) hP .center (liftLabel t i)).star_eq
  have hz_kill : ∀ (b : labelSetGamma t) (a : Fin (3 * t + 2)),
      P (.z i b) a * anchorMat P (gadgetAnchorEmb t) b.1 a * Φ = 0 := by
    intro b a
    have hne_ib : liftLabel t i ≠ b.1 := liftLabel_ne_of_mem_labelSetGamma i b.2
    have hfh_inter : anchorList (gadgetGraph t) (gadgetAnchorEmb t) .center ∩
        anchorList (gadgetGraph t) (gadgetAnchorEmb t) (.h i b) = {liftLabel t i} := by
      ext r; rw [anchorList_gadgetGraph, anchorList_gadgetGraph, gadgetList_center, gadgetList_h]
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hrP, hr⟩ ↦ hr.elim id fun hrb ↦
          absurd (hrb ▸ hrP) (notMem_labelSetP_of_mem_labelSetGamma b.2),
        fun hri ↦ ⟨hri ▸ liftLabel_mem_labelSetP t i, Or.inl hri⟩⟩
    have hh_list : anchorList (gadgetGraph t) (gadgetAnchorEmb t) (.h i b) =
        {liftLabel t i, b.1} := by rw [anchorList_gadgetGraph, gadgetList_h]
    have hDh_i : effectOp P (gadgetAnchorEmb t) (.h i b) (liftLabel t i) * Φ = 0 :=
      lem_effects_e (gadgetAnchorEmb t) he hP (gadgetGraph_adj_center_h t i b) hfh_inter
    have hDh_sum : effectOp P (gadgetAnchorEmb t) (.h i b) (liftLabel t i) +
        effectOp P (gadgetAnchorEmb t) (.h i b) b.1 = 1 :=
      lem_effects_d (gadgetAnchorEmb t) he hP hne_ib hh_list
    have hDh_b : effectOp P (gadgetAnchorEmb t) (.h i b) b.1 * Φ = Φ := by
      rw [eq_sub_of_add_eq' hDh_sum, sub_mul, one_mul, hDh_i, sub_zero]
    have hhz_inter : anchorList (gadgetGraph t) (gadgetAnchorEmb t) (.h i b) ∩
        anchorList (gadgetGraph t) (gadgetAnchorEmb t) (.z i b) = {b.1} := by
      ext r; rw [anchorList_gadgetGraph, anchorList_gadgetGraph, gadgetList_h, gadgetList_z]
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hr, hrz⟩ ↦ hr.elim (fun hri ↦ absurd hri (by
          rcases hrz with hrb | hrΛ
          · exact fun h ↦ hne_ib (h ▸ hrb)
          · exact fun h ↦ liftLabel_notMem_labelSetLambdaCompl t i (h ▸ hrΛ))) id,
        fun hrb ↦ ⟨Or.inr hrb, Or.inl hrb⟩⟩
    have hDz_Φ : effectOp P (gadgetAnchorEmb t) (.z i b) b.1 * Φ = 0 := by
      have hDz_h := lem_effects_e (gadgetAnchorEmb t) he hP
        ((gadgetGraph_adj_h_z t i i b b).mpr ⟨rfl, rfl⟩) hhz_inter
      rw [← hDh_b, ← mul_assoc, hDz_h, zero_mul]
    have hsum_zero : ∑ a' : Fin (3 * t + 2),
        star (P (.z i b) a' * anchorMat P (gadgetAnchorEmb t) b.1 a' * Φ) *
          (P (.z i b) a' * anchorMat P (gadgetAnchorEmb t) b.1 a' * Φ) = 0 := by
      have hterm : ∀ a' : Fin (3 * t + 2),
          star (P (.z i b) a' * anchorMat P (gadgetAnchorEmb t) b.1 a' * Φ) *
              (P (.z i b) a' * anchorMat P (gadgetAnchorEmb t) b.1 a' * Φ) =
            Φ * (star (P (.z i b) a' * anchorMat P (gadgetAnchorEmb t) b.1 a') *
              (P (.z i b) a' * anchorMat P (gadgetAnchorEmb t) b.1 a')) * Φ := fun a' ↦ by
        rw [star_mul, hΦ_star]; simp only [mul_assoc]
      simp_rw [hterm]
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        ← lem_effects_c_eq (gadgetAnchorEmb t) hP (.z i b) b.1, mul_assoc, hDz_Φ, mul_zero]
    exact eq_zero_of_star_mul_self_eq_zero (eq_zero_of_sum_eq_zero_of_nonneg
      (fun _ _ ↦ star_mul_self_nonneg _) hsum_zero (Finset.mem_univ a))
  have hrestricted : ∀ v ∈ gadgetClique t i, ∀ a : Fin (3 * t + 2),
      P v a * Φ =
        P v a * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ := by
    intro v hv a
    rcases mem_gadgetClique_iff.mp hv with ⟨o, rfl⟩ | ⟨b, rfl⟩
    · have hb := (lem_effects_b (gadgetAnchorEmb t) he hP (.ell i o) a).1
      rw [anchorList_gadgetGraph, gadgetList_ell] at hb; rw [hb]
    · have hb := (lem_effects_b (gadgetAnchorEmb t) he hP (.z i b) a).1
      rw [anchorList_gadgetGraph, gadgetList_z] at hb
      rw [anchorSubsetProj_insert P (gadgetAnchorEmb t)
        (notMem_labelSetLambdaCompl_of_mem_labelSetGamma i b.2) a, mul_add] at hb
      calc P (.z i b) a * Φ
        _ = (P (.z i b) a * anchorMat P (gadgetAnchorEmb t) b.1 a +
              P (.z i b) a * anchorSubsetProj P (gadgetAnchorEmb t)
                (labelSetLambdaCompl t i) a) * Φ := by rw [hb]
        _ = P (.z i b) a * anchorSubsetProj P (gadgetAnchorEmb t)
              (labelSetLambdaCompl t i) a * Φ := by rw [add_mul, hz_kill b a, zero_add]
  have hcompressed : ∀ v ∈ gadgetClique t i, ∀ a : Fin (3 * t + 2),
      Φ * P v a * Φ = Φ * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a *
        P v a * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ := by
    intro v hv a
    have hQproj := lem_effects_a_subset_isStarProjection (gadgetAnchorEmb t) he hP
      (labelSetLambdaCompl t i) a
    calc Φ * P v a * Φ
      _ = Φ * (P v a * P v a) * Φ := by rw [(hP.isProj v a).isIdempotentElem.eq]
      _ = star (P v a * Φ) * (P v a * Φ) := by
        rw [star_mul, hΦ_star, (hP.isProj v a).isSelfAdjoint.star_eq]; simp only [mul_assoc]
      _ = star (P v a * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ) *
            (P v a * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ) := by
        rw [hrestricted v hv a]
      _ = Φ * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * P v a *
            anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ := by
        simp only [star_mul, hΦ_star, hQproj.isSelfAdjoint.star_eq,
          (hP.isProj v a).isSelfAdjoint.star_eq, mul_assoc]
        rw [← mul_assoc (P v a) (P v a), (hP.isProj v a).isIdempotentElem.eq]
  have hclique_le : ∀ a : Fin (3 * t + 2),
      ∑ v ∈ gadgetClique t i, Φ * P v a * Φ ≤
        Φ * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ := fun a ↦ by
    have hQproj := lem_effects_a_subset_isStarProjection (gadgetAnchorEmb t) he hP
      (labelSetLambdaCompl t i) a
    have hle1 : ∑ v ∈ gadgetClique t i, P v a ≤ 1 :=
      (isStarProjection_sum_of_orthog (fun v _ ↦ hP.isProj v a) (fun u hu v hv huv ↦
        hP.orthog_adj (gadgetGraph_adj_of_mem_gadgetClique hu hv huv) a)).le_one
    have hconj := conjugate_le_conjugate hle1
      (anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ)
    rw [star_mul, hΦ_star, hQproj.isSelfAdjoint.star_eq, mul_one] at hconj
    calc ∑ v ∈ gadgetClique t i, Φ * P v a * Φ
      _ = Φ * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a *
            (∑ v ∈ gadgetClique t i, P v a) *
            (anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ) := by
        rw [Finset.sum_congr rfl fun v hv ↦ hcompressed v hv a]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ ≤ (Φ * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a) *
            (anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ) := hconj
      _ = Φ * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ := by
        simp only [mul_assoc]
        rw [← mul_assoc (anchorSubsetProj _ _ _ a) (anchorSubsetProj _ _ _ a),
          hQproj.isIdempotentElem.eq]
  have htotal_le : (2 * t + 1) • (Φ * Φ) ≤ (2 * t) • (Φ * Φ) := by
    have hlhs : ∑ a : Fin (3 * t + 2), ∑ v ∈ gadgetClique t i, Φ * P v a * Φ =
        (2 * t + 1) • (Φ * Φ) := by
      calc ∑ a : Fin (3 * t + 2), ∑ v ∈ gadgetClique t i, Φ * P v a * Φ
        _ = ∑ v ∈ gadgetClique t i, Φ * (∑ a : Fin (3 * t + 2), P v a) * Φ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ by simp only [Finset.mul_sum, Finset.sum_mul]
        _ = (2 * t + 1) • (Φ * Φ) := by simp [hP.sum_eq_one, gadgetClique_card]
    have hrhs : ∑ a : Fin (3 * t + 2),
        Φ * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ =
          (2 * t) • (Φ * Φ) := by
      calc ∑ a : Fin (3 * t + 2),
            Φ * anchorSubsetProj P (gadgetAnchorEmb t) (labelSetLambdaCompl t i) a * Φ
        _ = Φ * (∑ r ∈ labelSetLambdaCompl t i,
              ∑ a : Fin (3 * t + 2), anchorMat P (gadgetAnchorEmb t) r a) * Φ := by
          simp only [anchorSubsetProj_def, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
        _ = Φ * ((2 * t) • (1 : A)) * Φ := by
          have h1 : ∑ r ∈ labelSetLambdaCompl t i,
              ∑ a : Fin (3 * t + 2), anchorMat P (gadgetAnchorEmb t) r a = (2 * t) • (1 : A) := by
            rw [Finset.sum_congr rfl fun r _ ↦ lem_effects_a_row_sum (gadgetAnchorEmb t) hP r,
              Finset.sum_const, labelSetLambdaCompl_card]
          rw [h1]
        _ = (2 * t) • (Φ * Φ) := by rw [mul_smul_comm, smul_mul_assoc, mul_one]
    rw [← hlhs, ← hrhs]; exact Finset.sum_le_sum fun a _ ↦ hclique_le a
  rw [succ_nsmul] at htotal_le
  have hneg : 0 ≤ -(Φ * Φ) := neg_nonneg.mpr
    (le_of_add_le_add_left (a := (2 * t) • (Φ * Φ)) (htotal_le.trans (by simp)))
  have hpos : 0 ≤ Φ * Φ := by simpa [hΦ_star] using star_mul_self_nonneg Φ
  change Φ = 0
  exact eq_zero_of_star_mul_self_eq_zero
    (by simpa [hΦ_star] using eq_zero_of_nonneg_of_neg_nonneg hpos hneg)

/-- `gadgetGraph t` has no `(3 * t + 2)`-coloring in any nonzero unital C⋆-algebra `A`. -/
theorem not_isCStarColoring_gadgetGraph (t : ℕ) {A : Type*} [CStarAlgebra A] [Nontrivial A]
    (P : GadgetVertex t → Fin (3 * t + 2) → A) :
    ¬ IsCStarColoring (gadgetGraph t) (3 * t + 2) P := by
  intro hP
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have he : ∀ {b₁ b₂ : Fin (3 * t + 2)}, b₁ ≠ b₂ →
      (gadgetGraph t).Adj (gadgetAnchorEmb t b₁) (gadgetAnchorEmb t b₂) :=
    fun h ↦ gadgetAnchorEmb_adj t h
  have hD_zero : ∀ r : Fin (3 * t + 2), effectOp P (gadgetAnchorEmb t) .center r = 0 := by
    intro r; by_cases hr : r.1 < 2 * t
    · exact effectOp_center_eq_zero_of_lt hP ⟨r.1, hr⟩
    · have hadj : (gadgetGraph t).Adj .center (gadgetAnchorEmb t r) :=
        (gadgetGraph_adj_anchor_right t .center r).mpr (by simpa [mem_labelSetP] using hr)
      rw [effectOp_def]; refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [anchorMat_def, hP.orthog_adj hadj.symm a, zero_mul]
  have hPQ_zero : ∀ (r a : Fin (3 * t + 2)),
      P .center a * anchorMat P (gadgetAnchorEmb t) r a = 0 := fun r a ↦ by
    have hsum : ∑ a' : Fin (3 * t + 2),
        star (P .center a' * anchorMat P (gadgetAnchorEmb t) r a') *
          (P .center a' * anchorMat P (gadgetAnchorEmb t) r a') = 0 := by
      rw [← lem_effects_c_eq (gadgetAnchorEmb t) hP .center r, hD_zero r]
    exact eq_zero_of_star_mul_self_eq_zero (eq_zero_of_sum_eq_zero_of_nonneg
      (fun _ _ ↦ star_mul_self_nonneg _) hsum (Finset.mem_univ a))
  have hP_zero : ∀ a : Fin (3 * t + 2), P .center a = 0 := fun a ↦ by
    calc P .center a
      _ = P .center a * ∑ r : Fin (3 * t + 2), anchorMat P (gadgetAnchorEmb t) r a := by
        rw [lem_effects_a_col_sum (gadgetAnchorEmb t) he hP a, mul_one]
      _ = ∑ r : Fin (3 * t + 2), P .center a * anchorMat P (gadgetAnchorEmb t) r a :=
        Finset.mul_sum _ _ _
      _ = 0 := Finset.sum_eq_zero fun r _ ↦ hPQ_zero r a
  exact one_ne_zero (by rw [← hP.sum_eq_one .center]; exact Finset.sum_eq_zero fun a _ ↦ hP_zero a)

/-- `gadgetGraph t` has no `(3 * t + 2)`-coloring in any nonzero unital C⋆-algebra. -/
theorem not_isCStarColorable_gadgetGraph (t : ℕ) :
    ¬ IsCStarColorable (gadgetGraph t) (3 * t + 2) := by
  intro hc
  obtain ⟨A, _, _, P, hP⟩ := isCStarColorable_iff.mp hc
  exact not_isCStarColoring_gadgetGraph t P hP

/-- Proper `(3 * t + 3)`-coloring of `gadgetGraph t`. -/
def gadgetColoring (t : ℕ) : (gadgetGraph t).Coloring (Fin (3 * t + 3)) :=
  SimpleGraph.Coloring.mk (gadgetColoringFun t) fun {u v} hadj ↦ by
    refine gadgetGraph_adj_cases (R := fun x y ↦ gadgetColoringFun t x ≠ gadgetColoringFun t y)
      (fun h ↦ h.symm) ?_ ?_ ?_ ?_ hadj
    · intro x r hx heq
      cases x with
      | anchor r' =>
        simp only [gadgetColoringFun_anchor] at heq
        exact (gadgetGraph_adj_anchor_anchor t r' r).mp hx (Fin.castSucc_injective _ heq)
      | center =>
        simp only [gadgetColoringFun_center, gadgetColoringFun_anchor] at heq
        exact Fin.castSucc_ne_last _ heq.symm
      | ell i o =>
        simp only [gadgetColoringFun_ell, gadgetColoringFun_anchor] at heq
        have ho : o.1 ∈ gadgetList t (.ell i o) := gadgetO_subset_labelSetLambdaCompl t i o.2
        rw [Fin.castSucc_injective _ heq] at ho
        exact (gadgetGraph_adj_anchor_right t (.ell i o) r).mp hx ho
      | z i b =>
        simp only [gadgetColoringFun_z, gadgetColoringFun_anchor] at heq
        have hb : b.1 ∈ gadgetList t (.z i b) := Finset.mem_insert_self _ _
        rw [Fin.castSucc_injective _ heq] at hb
        exact (gadgetGraph_adj_anchor_right t (.z i b) r).mp hx hb
      | h i b =>
        simp only [gadgetColoringFun_h, gadgetColoringFun_anchor] at heq
        have hi : liftLabel t i ∈ gadgetList t (.h i b) := by simp
        rw [Fin.castSucc_injective _ heq] at hi
        exact (gadgetGraph_adj_anchor_right t (.h i b) r).mp hx hi
    · intro i b heq
      simp only [gadgetColoringFun_center, gadgetColoringFun_h] at heq
      exact Fin.castSucc_ne_last _ heq.symm
    · intro i b heq
      simp only [gadgetColoringFun_h, gadgetColoringFun_z] at heq
      exact liftLabel_ne_of_mem_labelSetGamma i b.2 (Fin.castSucc_injective _ heq)
    · intro i x y hx hy hxy heq
      rcases mem_gadgetClique_iff.mp hx with ⟨o, rfl⟩ | ⟨b, rfl⟩ <;>
        rcases mem_gadgetClique_iff.mp hy with ⟨o', rfl⟩ | ⟨b', rfl⟩
      · simp only [gadgetColoringFun_ell] at heq
        exact hxy (congrArg (GadgetVertex.ell i) (Subtype.ext (Fin.castSucc_injective _ heq)))
      · simp only [gadgetColoringFun_ell, gadgetColoringFun_z] at heq
        exact notMem_labelSetLambda_of_mem_labelSetGamma b'.2
          (Fin.castSucc_injective _ heq ▸ gadgetO_subset_labelSetLambda t i o.2)
      · simp only [gadgetColoringFun_z, gadgetColoringFun_ell] at heq
        exact notMem_labelSetLambda_of_mem_labelSetGamma b.2
          ((Fin.castSucc_injective _ heq).symm ▸ gadgetO_subset_labelSetLambda t i o'.2)
      · simp only [gadgetColoringFun_z] at heq
        exact hxy (congrArg (GadgetVertex.z i) (Subtype.ext (Fin.castSucc_injective _ heq)))

theorem gadgetColorable (t : ℕ) : (gadgetGraph t).Colorable (3 * t + 3) := ⟨gadgetColoring t⟩

theorem cstarChromaticNumber_gadgetGraph (t : ℕ) :
    cstarChromaticNumber (gadgetGraph t) = 3 * t + 3 := by
  refine le_antisymm ?_ ?_
  · calc cstarChromaticNumber (gadgetGraph t)
      _ ≤ quantumChromaticNumber (gadgetGraph t) := cstarChromaticNumber_le_quantumChromaticNumber _
      _ ≤ (gadgetGraph t).chromaticNumber := quantumChromaticNumber_le_chromaticNumber _
      _ ≤ ((3 * t + 3 : ℕ) : ℕ∞) := (gadgetColorable t).chromaticNumber_le
  · change ((3 * t + 3 : ℕ) : ℕ∞) ≤ cstarChromaticNumber (gadgetGraph t)
    rw [natCast_le_cstarChromaticNumber_iff]; intro k hk; by_contra! hlt
    exact not_isCStarColorable_gadgetGraph t (hk.mono (Nat.lt_succ_iff.mp hlt))

theorem quantumChromaticNumber_gadgetGraph (t : ℕ) :
    quantumChromaticNumber (gadgetGraph t) = 3 * t + 3 :=
  le_antisymm ((quantumChromaticNumber_le_chromaticNumber _).trans
      (gadgetColorable t).chromaticNumber_le)
    (cstarChromaticNumber_gadgetGraph t ▸ cstarChromaticNumber_le_quantumChromaticNumber _)

theorem chromaticNumber_gadgetGraph (t : ℕ) :
    (gadgetGraph t).chromaticNumber = 3 * t + 3 :=
  le_antisymm (gadgetColorable t).chromaticNumber_le
    (quantumChromaticNumber_gadgetGraph t ▸ quantumChromaticNumber_le_chromaticNumber _)

/-- Chromatic properties of the gadget graph `H_t`: `H_t` admits no `(3 * t + 2)`-coloring
in any nonzero unital C⋆-algebra, is classically `(3 * t + 3)`-colorable, and satisfies
`χ_{C*}(H_t) = χ_q(H_t) = χ(H_t) = 3 * t + 3` (also valid at `t = 0`, where `H_0 ≅ K_3`). -/
theorem prop_H (t : ℕ) :
    ¬ IsCStarColorable (gadgetGraph t) (3 * t + 2) ∧
    (gadgetGraph t).Colorable (3 * t + 3) ∧
    cstarChromaticNumber (gadgetGraph t) = 3 * t + 3 ∧
    quantumChromaticNumber (gadgetGraph t) = 3 * t + 3 ∧
    (gadgetGraph t).chromaticNumber = 3 * t + 3 :=
  ⟨not_isCStarColorable_gadgetGraph t, gadgetColorable t, cstarChromaticNumber_gadgetGraph t,
   quantumChromaticNumber_gadgetGraph t, chromaticNumber_gadgetGraph t⟩

end

end Papers.arxiv_2609_20690
