module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Togni, "On Multi-label radio
   Labelings of Graphs", arXiv:2610.25863v2, https://arxiv.org/abs/2610.25863. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RadioLabeling
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Section 1 Figure 1 and Section 2 General Bounds

Formalization of Figure 1 (Section 1) and the general bounds of Section 2 from
Olivier Togni's *On Multi-label radio Labelings of Graphs* (`arXiv:2610.25863v2`,
Section 1 and Section 2), stated on canonical `SimpleGraph` carriers under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2610_25863.pawGraph`, `figureOneLabeling`,
  `not_isMultiRadioLabeling_figureOneLabeling`, `pawGraph_valid_three_two_labeling`:
  the four-vertex paw graph of Figure 1, disproof of the figure's label assignment
  (adjacent vertices `1 ~ 3` and `2 ~ 3` fail `2`-separation), and a valid
  `(3, 2)`-radio labeling of span `18`.
* `Papers.arxiv_2610_25863.multiRadioNumber_le_add_of_lt`: splitting upper bound on
  `G.multiRadioNumber m k` for `1 ≤ p < m`.
* `Papers.arxiv_2610_25863.multiRadioNumber_le_mul_radioNumber_add` and
  `Papers.arxiv_2610_25863.not_forall_multiRadioNumber_le_radioNumber_add`: iterated bound
  `m * G.radioNumber k + (m - 1) * (k + 1)`, together with a counterexample on `K_2` at
  `k = m = 2` showing that the factor `m` on `G.radioNumber k` is necessary.
* `Papers.arxiv_2610_25863.multiRadioNumber_top`,
  `Papers.arxiv_2610_25863.mul_cliqueNum_sub_one_le_multiRadioNumber`: exact
  `(m, k)`-radio number of complete graphs and the clique-number lower bound.
* `Papers.arxiv_2610_25863.multiRadioNumber_starGraph`,
  `Papers.arxiv_2610_25863.maxDegree_le_multiRadioNumber`: exact `(m, k)`-radio
  number of star graphs and the maximum-degree lower bound.

## Source correspondence

* `mlcol2.tex` (`arXiv:2610.25863v2`), Section 1 & Section 2:
  - Figure `\label{f1}` (`mlcol2.tex:51-71`): `pawGraph`, `figureOneLabeling`,
    `not_isMultiRadioLabeling_figureOneLabeling`, `pawValidLabeling`,
    `pawGraph_valid_three_two_labeling`.
  - Proposition `\label{propGen}` (`mlcol2.tex:96-98`): `multiRadioNumber_le_add_of_lt`
    (and generalized `multiRadioNumber_le_add_of_le`).
  - Corollary (`mlcol2.tex:106-108`): `multiRadioNumber_le_mul_radioNumber_add`,
    `not_multiRadioNumber_top_fin_two_le_radioNumber_add`,
    `not_forall_multiRadioNumber_le_radioNumber_add`.
  - Complete-graph Proposition (`mlcol2.tex:111-113`) and clique-number Corollary
    (`mlcol2.tex:119-121`): `multiRadioNumber_top`, `multiRadioNumber_top_fin`,
    `mul_cliqueNum_sub_one_le_multiRadioNumber`.
  - Star-graph Proposition `\label{pK1n}` (`mlcol2.tex:126-128`) and maximum-degree Corollary
    (`mlcol2.tex:183-185`): `multiRadioNumber_starGraph_fin`, `multiRadioNumber_starGraph`,
    `maxDegree_le_multiRadioNumber`.
-/

public section

namespace Papers.arxiv_2610_25863

open SimpleGraph

universe u

/-! ### 1. Figure 1: Paw Graph Witness and Counterexample -/

private lemma two_le_edist_of_ne_not_adj {V : Type*} {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) (hadj : ¬ G.Adj x y) : (2 : ℕ∞) ≤ G.edist x y :=
  Order.add_one_le_of_lt (lt_of_le_of_ne (Order.one_le_iff_pos.mpr (edist_pos_of_ne hxy))
    (fun h ↦ hadj (edist_eq_one_iff_adj.mp h.symm)))

/-- The four-vertex paw graph with edges `{0, 1}`, `{1, 2}`, `{2, 3}`, and `{3, 1}`. -/
def pawGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel (fun a b : Fin 4 ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1))

/-- Definitional expansion of `pawGraph`. -/
theorem pawGraph_def : pawGraph = SimpleGraph.fromRel (fun a b : Fin 4 ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) := by rfl

/-- Adjacency characterization for `pawGraph`. -/
@[simp] theorem pawGraph_adj (a b : Fin 4) : pawGraph.Adj a b ↔
    a ≠ b ∧ (((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∨
      ((b = 0 ∧ a = 1) ∨ (b = 1 ∧ a = 2) ∨ (b = 2 ∧ a = 3) ∨ (b = 3 ∧ a = 1))) := by
  rw [pawGraph_def, fromRel_adj]

/-- The label assignment `{10, 14, 18}`, `{0, 3, 6}`, `{8, 12, 16}`, `{1, 4, 7}` on `Fin 4`. -/
def figureOneLabeling (v : Fin 4) : Finset ℕ :=
  match v with | 0 => {10, 14, 18} | 1 => {0, 3, 6} | 2 => {8, 12, 16} | 3 => {1, 4, 7}

/-- Definitional expansion of `figureOneLabeling`. -/
theorem figureOneLabeling_def : figureOneLabeling = fun v ↦
    match v with
    | 0 => {10, 14, 18} | 1 => {0, 3, 6} | 2 => {8, 12, 16} | 3 => {1, 4, 7} := by rfl

/-- Value of `figureOneLabeling` at vertex `0`. -/
@[simp] theorem figureOneLabeling_zero : figureOneLabeling 0 = {10, 14, 18} := by rfl
/-- Value of `figureOneLabeling` at vertex `1`. -/
@[simp] theorem figureOneLabeling_one : figureOneLabeling 1 = {0, 3, 6} := by rfl
/-- Value of `figureOneLabeling` at vertex `2`. -/
@[simp] theorem figureOneLabeling_two : figureOneLabeling 2 = {8, 12, 16} := by rfl
/-- Value of `figureOneLabeling` at vertex `3`. -/
@[simp] theorem figureOneLabeling_three : figureOneLabeling 3 = {1, 4, 7} := by rfl

/-- `figureOneLabeling` fails to be a `(3, 2)`-radio labeling of `pawGraph`: adjacent vertices
`1 ~ 3` receive labels `0` and `1`, violating `2`-separation (and `2 ~ 3` similarly receive
`8` and `7`). -/
theorem not_isMultiRadioLabeling_figureOneLabeling :
    ¬ pawGraph.IsMultiRadioLabeling 3 2 figureOneLabeling := by
  intro h
  have hadj : pawGraph.Adj 1 3 := by rw [pawGraph_adj]; decide
  have hsep := h.sep_of_ne (x := (1 : Fin 4)) (y := (3 : Fin 4)) (cx := 0) (cy := 1)
    (by simp) (by simp) (by decide)
  rw [edist_eq_one_iff_adj.mpr hadj] at hsep
  have hnat : 3 ≤ 1 + Int.natAbs ((0 : ℤ) - 1) := by exact_mod_cast hsep
  omega

/-- A repaired `(3, 2)`-radio labeling of `pawGraph` of span `18`, assigning `{9, 13, 17}` to
vertex `0` and `{10, 14, 18}` to vertex `3`. -/
def pawValidLabeling (v : Fin 4) : Finset ℕ :=
  match v with | 0 => {9, 13, 17} | 1 => {0, 3, 6} | 2 => {8, 12, 16} | 3 => {10, 14, 18}

/-- Definitional expansion of `pawValidLabeling`. -/
theorem pawValidLabeling_def : pawValidLabeling = fun v ↦
    match v with
    | 0 => {9, 13, 17} | 1 => {0, 3, 6} | 2 => {8, 12, 16} | 3 => {10, 14, 18} := by rfl

/-- Value of `pawValidLabeling` at vertex `0`. -/
@[simp] theorem pawValidLabeling_zero : pawValidLabeling 0 = {9, 13, 17} := by rfl
/-- Value of `pawValidLabeling` at vertex `1`. -/
@[simp] theorem pawValidLabeling_one : pawValidLabeling 1 = {0, 3, 6} := by rfl
/-- Value of `pawValidLabeling` at vertex `2`. -/
@[simp] theorem pawValidLabeling_two : pawValidLabeling 2 = {8, 12, 16} := by rfl
/-- Value of `pawValidLabeling` at vertex `3`. -/
@[simp] theorem pawValidLabeling_three : pawValidLabeling 3 = {10, 14, 18} := by rfl

/-- `pawValidLabeling` is a valid `(3, 2)`-radio labeling of `pawGraph`. -/
theorem isMultiRadioLabeling_pawValidLabeling :
    pawGraph.IsMultiRadioLabeling 3 2 pawValidLabeling := by
  have hcard : ∀ v : Fin 4, (pawValidLabeling v).card = 3 := fun v ↦ by fin_cases v <;> decide
  have hsame : ∀ x : Fin 4, ∀ a ∈ pawValidLabeling x, ∀ b ∈ pawValidLabeling x, a ≠ b →
      3 ≤ Int.natAbs ((a : ℤ) - b) := fun x ↦ by fin_cases x <;> decide
  have hadj_sep : ∀ x y : Fin 4,
      (((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 1)) ∨
        ((y = 0 ∧ x = 1) ∨ (y = 1 ∧ x = 2) ∨ (y = 2 ∧ x = 3) ∨ (y = 3 ∧ x = 1))) →
      ∀ a ∈ pawValidLabeling x, ∀ b ∈ pawValidLabeling y, 2 ≤ Int.natAbs ((a : ℤ) - b) := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  have hdisj : ∀ x y : Fin 4, x ≠ y → ∀ a ∈ pawValidLabeling x, ∀ b ∈ pawValidLabeling y,
      1 ≤ Int.natAbs ((a : ℤ) - b) := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> revert hxy <;> decide
  refine isMultiRadioLabeling_iff.mpr ⟨hcard, fun x y cx hx cy hy hne ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    exact le_add_of_le_right (Nat.cast_le.mpr
      (hsame x cx hx cy hy (fun h ↦ hne (congrArg (x, ·) h))))
  · by_cases hadj : pawGraph.Adj x y
    · rw [edist_eq_one_iff_adj.mpr hadj]; rw [pawGraph_adj] at hadj
      exact_mod_cast Nat.add_le_add_left (hadj_sep x y hadj.2 cx hx cy hy) 1
    · exact le_trans (by norm_cast : ((2 + 1 : ℕ) : ℕ∞) ≤ 2 + (1 : ℕ))
        (add_le_add (two_le_edist_of_ne_not_adj hxy hadj)
          (Nat.cast_le.mpr (hdisj x y hxy cx hx cy hy)))

/-- The span of `pawValidLabeling` equals `18`. -/
theorem radioSpan_pawValidLabeling : radioSpan pawValidLabeling = 18 := by
  apply le_antisymm
  · refine radioSpan_le_of_mem_le fun v c hc ↦ ?_
    have hall : ∀ w : Fin 4, ∀ a ∈ pawValidLabeling w, a ≤ 18 := fun w ↦ by
      fin_cases w <;> decide
    exact hall v c hc
  · have hsub := sub_le_radioSpan_of_mem (ℓ := pawValidLabeling)
      (v := (1 : Fin 4)) (w := (3 : Fin 4)) (a := 0) (b := 18) (by simp) (by simp)
    omega

/-- `pawGraph` admits a valid `(3, 2)`-radio labeling of span `18`. -/
theorem pawGraph_valid_three_two_labeling :
    ∃ ℓ : Fin 4 → Finset ℕ, pawGraph.IsMultiRadioLabeling 3 2 ℓ ∧ radioSpan ℓ = 18 :=
  ⟨pawValidLabeling, isMultiRadioLabeling_pawValidLabeling, radioSpan_pawValidLabeling⟩

/-! ### 2. Splitting Bound and Iteration to Single-Label Radio Number -/

/-- Splitting `m` into `(m - p) + p` for `p ≤ m` bounds `G.multiRadioNumber m k` above by
`G.multiRadioNumber (m - p) k + G.multiRadioNumber p k + k + 1`. -/
theorem multiRadioNumber_le_add_of_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k m p : ℕ} (hpm : p ≤ m) :
    G.multiRadioNumber m k ≤ G.multiRadioNumber (m - p) k + G.multiRadioNumber p k + k + 1 := by
  classical
  obtain ⟨ℓ₁, hℓ₁, hle₁⟩ := G.exists_optimal_isMultiRadioLabeling (m - p) k
  obtain ⟨ℓ₂, hℓ₂, hle₂⟩ := G.exists_optimal_isMultiRadioLabeling p k
  let s₁ := G.multiRadioNumber (m - p) k
  let s₂ := G.multiRadioNumber p k
  let shift := s₁ + k + 1
  let ℓ₂' : V → Finset ℕ := fun v ↦ (ℓ₂ v).image (· + shift)
  have hℓ₂' : G.IsMultiRadioLabeling p k ℓ₂' := hℓ₂.image_add shift
  have hdisj : ∀ v w : V, Disjoint (ℓ₁ v) (ℓ₂' w) := fun v w ↦
    Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ by
      obtain ⟨b, _, hba⟩ := Finset.mem_image.mp ha₂
      have ha_le : a ≤ s₁ := hle₁ v a ha₁; omega
  refine multiRadioNumber_le_iff.mpr ⟨fun v ↦ ℓ₁ v ∪ ℓ₂' v, ?_, ?_⟩
  · refine isMultiRadioLabeling_iff.mpr ⟨fun v ↦ ?_, fun x y cx hx cy hy hne ↦ ?_⟩
    · rw [Finset.card_union_of_disjoint (hdisj v v), hℓ₁.card_eq v, hℓ₂'.card_eq v]; omega
    · rcases Finset.mem_union.mp hx with hx₁ | hx₂ <;>
          rcases Finset.mem_union.mp hy with hy₁ | hy₂
      · exact hℓ₁.sep_of_ne hx₁ hy₁ hne
      · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy₂
        have hcx : cx ≤ s₁ := hle₁ x cx hx₁
        exact le_add_of_le_right (Nat.cast_le.mpr (by omega))
      · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx₂
        have hcy : cy ≤ s₁ := hle₁ y cy hy₁
        exact le_add_of_le_right (Nat.cast_le.mpr (by omega))
      · exact hℓ₂'.sep_of_ne hx₂ hy₂ hne
  · intro v c hc
    rcases Finset.mem_union.mp hc with hc₁ | hc₂
    · exact (hle₁ v c hc₁).trans (by omega)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hc₂
      have hb_le : b ≤ s₂ := hle₂ v b hb; omega

/-- Splitting `m` into `(m - p) + p` for `p < m` bounds `G.multiRadioNumber m k` above by
`G.multiRadioNumber (m - p) k + G.multiRadioNumber p k + k + 1`. -/
theorem multiRadioNumber_le_add_of_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k m p : ℕ} (hpm : p < m) :
    G.multiRadioNumber m k ≤ G.multiRadioNumber (m - p) k + G.multiRadioNumber p k + k + 1 :=
  multiRadioNumber_le_add_of_le G hpm.le

/-- Concrete counterexample on `⊤ : SimpleGraph (Fin 2)` at `k = 2` and `m = 2` showing that
`G.multiRadioNumber m k` need not be bounded by `G.radioNumber k + (m - 1) * (k + 1)`:
`6 > 2 + 1 * 3 = 5`. -/
theorem not_multiRadioNumber_top_fin_two_le_radioNumber_add :
    ¬ ((⊤ : SimpleGraph (Fin 2)).multiRadioNumber 2 2 ≤
      (⊤ : SimpleGraph (Fin 2)).radioNumber 2 + (2 - 1) * (2 + 1)) := by
  rw [multiRadioNumber_top_fin_two_two_two, radioNumber_top_fin_two]; decide

/-- The inequality `G.multiRadioNumber m k ≤ G.radioNumber k + (m - 1) * (k + 1)` does not hold
for all finite graphs `G` and integers `k, m ≥ 1`. -/
theorem not_forall_multiRadioNumber_le_radioNumber_add :
    ¬ ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (k m : ℕ),
      1 ≤ k → 1 ≤ m → G.multiRadioNumber m k ≤ G.radioNumber k + (m - 1) * (k + 1) := by
  intro h
  let iso : (⊤ : SimpleGraph (ULift.{u} (Fin 2))) ≃g (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.ulift
      map_rel_iff' := by simp [Equiv.ulift] }
  have hle := h (ULift.{u} (Fin 2)) (⊤ : SimpleGraph (ULift.{u} (Fin 2))) 2 2
    (by decide) (by decide)
  rw [iso.multiRadioNumber_eq 2 2, iso.radioNumber_eq 2] at hle
  exact not_multiRadioNumber_top_fin_two_le_radioNumber_add hle

/-- Iterating the splitting bound at `p = 1` yields
`G.multiRadioNumber m k ≤ m * G.radioNumber k + (m - 1) * (k + 1)` for `1 ≤ m`. -/
theorem multiRadioNumber_le_mul_radioNumber_add {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k m : ℕ} (hm : 1 ≤ m) :
    G.multiRadioNumber m k ≤ m * G.radioNumber k + (m - 1) * (k + 1) := by
  induction m with
  | zero => exact absurd hm (by decide)
  | succ m ih =>
    cases m with
    | zero => simp [radioNumber_eq_multiRadioNumber_one]
    | succ m' =>
      have ih' := ih (Nat.succ_pos _)
      have hgen := multiRadioNumber_le_add_of_le G (k := k) (m := m' + 2) (p := 1) (by omega)
      have hsub : m' + 2 - 1 = m' + 1 := rfl
      rw [hsub, ← radioNumber_eq_multiRadioNumber_one] at hgen
      calc G.multiRadioNumber (m' + 2) k
          ≤ G.multiRadioNumber (m' + 1) k + G.radioNumber k + k + 1 := hgen
        _ ≤ ((m' + 1) * G.radioNumber k + (m' + 1 - 1) * (k + 1)) +
              G.radioNumber k + k + 1 := by omega
        _ = (m' + 2) * G.radioNumber k + (m' + 2 - 1) * (k + 1) := by
          have hsub1 : m' + 1 - 1 = m' := rfl
          have hsub2 : m' + 2 - 1 = m' + 1 := rfl
          rw [hsub1, hsub2]; ring

/-! ### 3. Complete Graphs and Clique Number Bound -/

/-- Exact `(m, k)`-radio number of a complete graph on at least two vertices: for `2 ≤ |V|`,
`1 ≤ k`, and `1 ≤ m`, we have
`(⊤ : SimpleGraph V).multiRadioNumber m k = k * (m * Fintype.card V - 1)`. -/
theorem multiRadioNumber_top {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (⊤ : SimpleGraph V).multiRadioNumber m k = k * (m * Fintype.card V - 1) := by
  classical
  let n := Fintype.card V
  apply le_antisymm
  · let e := Fintype.equivFin V
    have hn_pos : 0 < n := by omega
    let ℓ : V → Finset ℕ := fun v ↦ (Finset.range m).image (fun i ↦ (i * n + (e v).1) * k)
    refine multiRadioNumber_le_iff.mpr ⟨ℓ, ?_, ?_⟩
    · refine isMultiRadioLabeling_iff.mpr ⟨fun v ↦ ?_, fun x y cx hx cy hy hne ↦ ?_⟩
      · rw [Finset.card_image_of_injective _ (fun i j hij ↦ Nat.eq_of_mul_eq_mul_right hn_pos
          (Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_right hk hij))), Finset.card_range]
      · obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp hy
        by_cases hxy : x = y
        · subst hxy
          have hixy : ix ≠ iy := fun h ↦
            hne (Prod.ext rfl (congrArg (fun t ↦ (t * n + (e x).1) * k) h))
          have hfac : (((ix * n + (e x).1) * k : ℕ) : ℤ) -
              (((iy * n + (e x).1) * k : ℕ) : ℤ) = ((ix : ℤ) - iy) * (n * k : ℕ) := by
            push_cast; ring
          have habs : k + 1 ≤ Int.natAbs ((((ix * n + (e x).1) * k : ℕ) : ℤ) -
              (((iy * n + (e x).1) * k : ℕ) : ℤ)) := by
            rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]
            have h1 : 1 ≤ Int.natAbs ((ix : ℤ) - iy) := by omega
            have h2 : k + 1 ≤ n * k := by nlinarith
            exact h2.trans (by simpa using Nat.mul_le_mul_right (n * k) h1)
          exact le_add_of_le_right (Nat.cast_le.mpr habs)
        · have hidx : ix * n + (e x).1 ≠ iy * n + (e y).1 := fun heq ↦ by
            have hmod := congrArg (· % n) heq
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (e x).isLt,
              Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (e y).isLt] at hmod
            exact hxy (e.injective (Fin.ext hmod))
          have hfac : (((ix * n + (e x).1) * k : ℕ) : ℤ) -
              (((iy * n + (e y).1) * k : ℕ) : ℤ) =
              ((ix * n + (e x).1 : ℤ) - (iy * n + (e y).1 : ℤ)) * (k : ℕ) := by push_cast; ring
          have habs : k ≤ Int.natAbs ((((ix * n + (e x).1) * k : ℕ) : ℤ) -
              (((iy * n + (e y).1) * k : ℕ) : ℤ)) := by
            rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]
            have h1 : 1 ≤ Int.natAbs ((ix * n + (e x).1 : ℤ) - (iy * n + (e y).1 : ℤ)) := by
              omega
            simpa only [one_mul] using Nat.mul_le_mul_right k h1
          rw [edist_top_of_ne hxy]
          have hk_le : k + 1 ≤ 1 + Int.natAbs ((((ix * n + (e x).1) * k : ℕ) : ℤ) -
              (((iy * n + (e y).1) * k : ℕ) : ℤ)) := by omega
          exact_mod_cast hk_le
    · intro v c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc; rw [Finset.mem_range] at hi
      have hmul : i * n + (e v).1 ≤ m * n - 1 := by
        have h1 : i * n + (e v).1 + 1 ≤ (i + 1) * n := by have := (e v).isLt; nlinarith
        have h2 : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
        omega
      exact (Nat.mul_le_mul_right k hmul).trans_eq (Nat.mul_comm _ _)
  · obtain ⟨ℓ, hℓ, hle⟩ := (⊤ : SimpleGraph V).exists_optimal_isMultiRadioLabeling m k
    let L := Finset.univ.biUnion ℓ
    have hpair : ∀ ⦃x y : V⦄, x ≠ y → Nat.IsFinsetPairSeparated k (ℓ x) (ℓ y) := fun x y hxy ↦ by
      simpa only [Nat.add_sub_cancel] using
        hℓ.isFinsetPairSeparated_of_edist_le (d := 1) hxy (edist_top_of_ne hxy).le
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset V) ℓ := fun x _ y _ hxy ↦
      Nat.disjoint_of_isFinsetPairSeparated hk (hpair hxy)
    have hLcard : L.card = m * n := by
      rw [Finset.card_biUnion (fun x hx y hy hxy ↦ hdisj hx hy hxy)]
      simp only [hℓ.card_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul, n]
      exact Nat.mul_comm _ _
    have hLsep : Nat.IsFinsetSeparated k L := by
      rw [Nat.isFinsetSeparated_iff]; intro a ha b hb hab
      obtain ⟨x, _, hax⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨y, _, hby⟩ := Finset.mem_biUnion.mp hb
      by_cases hxy : x = y
      · subst hxy
        exact Nat.isFinsetSeparated_iff.mp
          ((hℓ.isFinsetSeparated x).mono (Nat.le_succ k)) a hax b hby hab
      · exact Nat.isFinsetPairSeparated_iff.mp (hpair hxy) a hax b hby
    have hLne : L.Nonempty := Finset.card_pos.mp (by rw [hLcard]; nlinarith)
    have hspan := hLsep.mul_card_sub_one_le hLne; rw [hLcard] at hspan
    obtain ⟨vmax, _, hvmax⟩ := Finset.mem_biUnion.mp (Finset.max'_mem L hLne)
    have hmax_le : L.max' hLne ≤ (⊤ : SimpleGraph V).multiRadioNumber m k := hle vmax _ hvmax
    have hmin_le : L.min' hLne ≤ L.max' hLne := Finset.min'_le L _ (Finset.max'_mem L hLne)
    rw [Nat.mul_comm] at hspan; exact hspan.trans (by omega)

/-- Specialization of `multiRadioNumber_top` to `Fin n` for `2 ≤ n`. -/
theorem multiRadioNumber_top_fin {n k m : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    (⊤ : SimpleGraph (Fin n)).multiRadioNumber m k = k * (m * n - 1) := by
  simpa using multiRadioNumber_top (V := Fin n) (by simpa using hn) hk hm

/-- Clique-number lower bound: `k * (m * G.cliqueNum - 1) ≤ G.multiRadioNumber m k` for all
finite simple graphs `G` and integers `1 ≤ k` and `1 ≤ m`. -/
theorem mul_cliqueNum_sub_one_le_multiRadioNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    k * (m * G.cliqueNum - 1) ≤ G.multiRadioNumber m k := by
  by_cases h0 : G.cliqueNum = 0
  · simp [h0]
  · by_cases h1 : G.cliqueNum = 1
    · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      obtain ⟨v₀, _⟩ := Finset.card_pos.mp (by rw [hs.card_eq, h1]; decide : 0 < s.card)
      have : Nonempty V := ⟨v₀⟩
      have hsub := mul_sub_one_le_multiRadioNumber G hm k
      rw [h1, Nat.mul_one]; nlinarith
    · have h2 : 2 ≤ G.cliqueNum := by omega
      obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      let e : Fin G.cliqueNum ≃ s := (Finset.equivFinOfCardEq hs.card_eq).symm
      let f : (⊤ : SimpleGraph (Fin G.cliqueNum)) →g G :=
        { toFun := fun i ↦ (e i).1
          map_rel' := fun {i j} hij ↦ hs.isClique (e i).2 (e j).2
            (fun heq ↦ hij (e.injective (Subtype.ext heq))) }
      have hf : Function.Injective f := Subtype.val_injective.comp e.injective
      calc k * (m * G.cliqueNum - 1)
          = (⊤ : SimpleGraph (Fin G.cliqueNum)).multiRadioNumber m k :=
            (multiRadioNumber_top_fin h2 hk hm).symm
        _ ≤ G.multiRadioNumber m k := multiRadioNumber_le_of_hom_injective f hf m k

/-! ### 4. Star Graphs and Maximum Degree Bound -/

private lemma edist_starGraph_zero_le_two {n : ℕ} [NeZero n] (x y : Fin n) :
    (starGraph (0 : Fin n)).edist x y ≤ 2 := by
  by_cases hxy : x = y
  · subst hxy; simp
  · by_cases hx : x = 0
    · subst hx; exact (edist_eq_one_iff_adj.mpr (starGraph_center_adj hxy)).le.trans (by decide)
    · by_cases hy : y = 0
      · subst hy
        exact (edist_eq_one_iff_adj.mpr (starGraph_center_adj' (Ne.symm hxy))).le.trans
          (by decide)
      · exact (Walk.cons (starGraph_center_adj' (Ne.symm hx))
          (.cons (starGraph_center_adj (Ne.symm hy)) .nil)).edist_le

private lemma multiRadioNumber_starGraph_three_two_le {m : ℕ} (hm : 2 ≤ m) :
    (starGraph (0 : Fin 3)).multiRadioNumber m 2 ≤ 5 * m - 2 := by
  let off : Fin 3 → ℕ := fun v ↦ if v = 0 then 0 else if v = 1 then 2 else 3
  let ℓ : Fin 3 → Finset ℕ := fun v ↦ (Finset.range m).image (fun i ↦ 5 * i + off v)
  refine multiRadioNumber_le_iff.mpr ⟨ℓ, ?_, ?_⟩
  · refine isMultiRadioLabeling_iff.mpr ⟨fun v ↦ ?_, fun x y cx hx cy hy hne ↦ ?_⟩
    · rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Finset.card_range]
    · obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp hy
      by_cases hxy : x = y
      · subst hxy
        have hixy : ix ≠ iy := fun h ↦ hne (Prod.ext rfl (by subst h; rfl))
        exact le_add_of_le_right (Nat.cast_le.mpr (by omega))
      · by_cases hzero : x = 0 ∨ y = 0
        · rw [edist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨hxy, hzero⟩)]
          have habs : 2 ≤ Int.natAbs (((5 * ix + off x : ℕ) : ℤ) - (5 * iy + off y : ℕ)) := by
            fin_cases x <;> fin_cases y <;> simp [off] at hxy hzero ⊢ <;> omega
          exact_mod_cast Nat.add_le_add_left habs 1
        · have hnadj : ¬ (starGraph (0 : Fin 3)).Adj x y := fun h ↦ hzero (starGraph_adj.mp h).2
          have habs : 1 ≤ Int.natAbs (((5 * ix + off x : ℕ) : ℤ) - (5 * iy + off y : ℕ)) := by
            fin_cases x <;> fin_cases y <;> simp [off] at hxy hzero ⊢ <;> omega
          exact le_trans (by norm_cast : ((2 + 1 : ℕ) : ℕ∞) ≤ 2 + (1 : ℕ))
            (add_le_add (two_le_edist_of_ne_not_adj hxy hnadj) (Nat.cast_le.mpr habs))
  · intro v c hc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc; rw [Finset.mem_range] at hi
    fin_cases v <;> simp [off] <;> omega

private lemma multiRadioNumber_starGraph_ne_three_two_le {n m k : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k) (hne : ¬ (n = 3 ∧ k = 2)) :
    (starGraph (0 : Fin n)).multiRadioNumber m k ≤ (m * n - 1) * (k - 1) + 2 * m - 2 := by
  let s := (m * n - 1) * (k - 1) + 2 * m - 2
  have hs_id : s = (m - 2) * (k + 1) + m * (n - 1) * (k - 1) + k + 1 := by
    have hmn : 1 ≤ m * n := by nlinarith
    have hmul : 2 ≤ (m * n - 1) * (k - 1) + 2 * m := by omega
    zify [s, hmn, hmul, show 2 ≤ m by omega, show 1 ≤ n by omega, show 1 ≤ k by omega]; ring
  have hm2_le_s : (m - 2) * (k + 1) + k + 1 ≤ s := by rw [hs_id]; omega
  have htk_le_s : ∀ {t}, t < m - 1 → t * (k + 1) ≤ s := fun {t} ht ↦
    (Nat.mul_le_mul_right (k + 1) (by omega : t ≤ m - 2)).trans (le_trans (by omega) hm2_le_s)
  have hleaf_sep : k + 1 ≤ (n - 1) * (k - 1) := by
    zify [show 1 ≤ n by omega, show 1 ≤ k by omega]
    rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | hn4
    · have hk3 : (3 : ℤ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
      have hn1 : ((3 : ℕ) : ℤ) - 1 = 2 := by norm_num
      rw [hn1]; nlinarith
    · have hn4z : (4 : ℤ) ≤ n := by exact_mod_cast hn4
      have hk2z : (2 : ℤ) ≤ k := by exact_mod_cast hk
      nlinarith
  let ℓ : Fin n → Finset ℕ := fun v ↦
    if v = 0 then insert 0 ((Finset.range (m - 1)).image (fun t ↦ s - t * (k + 1)))
    else (Finset.range m).image (fun p ↦ (p * (n - 1) + v.1) * (k - 1) + 1)
  have hleaf_le : ∀ {p : ℕ} {v : Fin n}, p < m → p * (n - 1) + v.1 ≤ m * (n - 1) := by
    intro p v hp
    have hvn : v.1 ≤ n - 1 := Nat.le_pred_of_lt v.isLt
    exact (by nlinarith : p * (n - 1) + v.1 ≤ (p + 1) * (n - 1)).trans (Nat.mul_le_mul_right _ hp)
  refine multiRadioNumber_le_iff.mpr ⟨ℓ, ?_, ?_⟩
  · refine isMultiRadioLabeling_iff.mpr ⟨fun v ↦ ?_, fun x y cx hx cy hy hpair ↦ ?_⟩
    · by_cases hv : v = 0
      · simp only [ℓ, hv, ↓reduceIte]
        have hnot0 : (0 : ℕ) ∉ (Finset.range (m - 1)).image (fun t ↦ s - t * (k + 1)) := by
          intro h0; obtain ⟨t, ht, hteq⟩ := Finset.mem_image.mp h0
          rw [Finset.mem_range] at ht
          have := Nat.mul_le_mul_right (k + 1) (by omega : t ≤ m - 2); omega
        rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injOn]
        · rw [Finset.card_range]; omega
        · intro t₁ ht₁ t₂ ht₂ heq
          rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
          have h1 := htk_le_s ht₁; have h2 := htk_le_s ht₂; dsimp only at heq
          have hmul_eq : t₁ * (k + 1) = t₂ * (k + 1) := by omega
          exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) hmul_eq
      · simp only [ℓ, hv, ↓reduceIte]
        rw [Finset.card_image_of_injective _ (fun p₁ p₂ (heq :
            (p₁ * (n - 1) + v.1) * (k - 1) + 1 = (p₂ * (n - 1) + v.1) * (k - 1) + 1) ↦ by
          have h1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < k - 1)
            (Nat.add_right_cancel heq)
          exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < n - 1) (Nat.add_right_cancel h1)),
          Finset.card_range]
    · by_cases hxy : x = y
      · subst hxy
        have hcxcy : cx ≠ cy := fun h ↦ hpair (Prod.ext rfl h)
        by_cases hx0 : x = 0
        · simp only [ℓ, hx0, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
            Finset.mem_range] at hx hy
          have hsep0 : k + 1 ≤ Int.natAbs ((cx : ℤ) - cy) := by
            rcases hx with rfl | ⟨t₁, ht₁, rfl⟩ <;> rcases hy with rfl | ⟨t₂, ht₂, rfl⟩
            · exact False.elim (hcxcy rfl)
            · have := Nat.mul_le_mul_right (k + 1) (by omega : t₂ ≤ m - 2); omega
            · have := Nat.mul_le_mul_right (k + 1) (by omega : t₁ ≤ m - 2); omega
            · have h1 := htk_le_s ht₁; have h2 := htk_le_s ht₂
              have htne : t₁ ≠ t₂ := fun h ↦ hcxcy (by subst h; rfl)
              have hfac : ((s - t₁ * (k + 1) : ℕ) : ℤ) - ((s - t₂ * (k + 1) : ℕ) : ℤ) =
                  ((t₂ : ℤ) - t₁) * (k + 1 : ℕ) := by zify [h1, h2]; ring
              rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]
              simpa only [one_mul] using Nat.mul_le_mul_right (k + 1)
                (by omega : 1 ≤ Int.natAbs ((t₂ : ℤ) - t₁))
          exact le_add_of_le_right (Nat.cast_le.mpr hsep0)
        · simp only [ℓ, hx0, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hx hy
          obtain ⟨p₁, _, rfl⟩ := hx; obtain ⟨p₂, _, rfl⟩ := hy
          have hpne : p₁ ≠ p₂ := fun h ↦ hcxcy (by subst h; rfl)
          have hfac : (((p₁ * (n - 1) + x.1) * (k - 1) + 1 : ℕ) : ℤ) -
              (((p₂ * (n - 1) + x.1) * (k - 1) + 1 : ℕ) : ℤ) =
              ((p₁ : ℤ) - p₂) * ((n - 1) * (k - 1) : ℕ) := by
            zify [show 1 ≤ n by omega, show 1 ≤ k by omega]; ring
          have habs : k + 1 ≤ Int.natAbs ((((p₁ * (n - 1) + x.1) * (k - 1) + 1 : ℕ) : ℤ) -
              (((p₂ * (n - 1) + x.1) * (k - 1) + 1 : ℕ) : ℤ)) := by
            rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]
            exact hleaf_sep.trans (by
              simpa only [one_mul] using Nat.mul_le_mul_right ((n - 1) * (k - 1))
                (by omega : 1 ≤ Int.natAbs ((p₁ : ℤ) - p₂)))
          exact le_add_of_le_right (Nat.cast_le.mpr habs)
      · by_cases hzero : x = 0 ∨ y = 0
        · rw [edist_eq_one_iff_adj.mpr (starGraph_adj.mpr ⟨hxy, hzero⟩)]
          have center_sep : ∀ {c₀ c₁ : ℕ} {v : Fin n},
              c₀ ∈ ℓ 0 → v ≠ 0 → c₁ ∈ ℓ v → k ≤ Int.natAbs ((c₀ : ℤ) - c₁) := by
            intro c₀ c₁ v hc₀ hv hc₁
            simp only [ℓ, hv, ↓reduceIte, Finset.mem_insert, Finset.mem_image,
              Finset.mem_range] at hc₀ hc₁
            obtain ⟨p, hp, rfl⟩ := hc₁
            have hv1 : 1 ≤ v.1 := Nat.pos_of_ne_zero (fun h ↦ hv (Fin.ext h))
            have hge := Nat.mul_le_mul_right (k - 1) (by omega : 1 ≤ p * (n - 1) + v.1)
            have htop := Nat.mul_le_mul_right (k - 1) (hleaf_le hp (v := v))
            rcases hc₀ with rfl | ⟨t, ht, rfl⟩
            · omega
            · have := Nat.mul_le_mul_right (k + 1) (by omega : t ≤ m - 2); omega
          have habs : k ≤ Int.natAbs ((cx : ℤ) - cy) := by
            rcases hzero with rfl | rfl
            · exact center_sep hx (Ne.symm hxy) hy
            · rw [← Int.natAbs_neg, neg_sub]; exact center_sep hy hxy hx
          exact_mod_cast (by omega : k + 1 ≤ 1 + Int.natAbs ((cx : ℤ) - cy))
        · have hx0 : x ≠ 0 := fun h ↦ hzero (Or.inl h)
          have hy0 : y ≠ 0 := fun h ↦ hzero (Or.inr h)
          have hnadj : ¬ (starGraph (0 : Fin n)).Adj x y := fun h ↦ hzero (starGraph_adj.mp h).2
          have hdist := two_le_edist_of_ne_not_adj hxy hnadj
          simp only [ℓ, hx0, hy0, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hx hy
          obtain ⟨px, _, rfl⟩ := hx; obtain ⟨py, _, rfl⟩ := hy
          have hidx : px * (n - 1) + x.1 ≠ py * (n - 1) + y.1 := fun heq ↦ by
            have hx1 : 1 ≤ x.1 := Nat.pos_of_ne_zero (fun h ↦ hx0 (Fin.ext h))
            have hy1 : 1 ≤ y.1 := Nat.pos_of_ne_zero (fun h ↦ hy0 (Fin.ext h))
            have hmod := congrArg (· % (n - 1))
              (by omega : px * (n - 1) + (x.1 - 1) = py * (n - 1) + (y.1 - 1))
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega),
              Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
            exact hxy (Fin.ext (by omega))
          have hfac : (((px * (n - 1) + x.1) * (k - 1) + 1 : ℕ) : ℤ) -
              (((py * (n - 1) + y.1) * (k - 1) + 1 : ℕ) : ℤ) =
              (((px * (n - 1) + x.1 : ℕ) : ℤ) - ((py * (n - 1) + y.1 : ℕ) : ℤ)) *
                (k - 1 : ℕ) := by zify [show 1 ≤ k by omega]; ring
          have habs : k - 1 ≤ Int.natAbs
              ((((px * (n - 1) + x.1) * (k - 1) + 1 : ℕ) : ℤ) -
               (((py * (n - 1) + y.1) * (k - 1) + 1 : ℕ) : ℤ)) := by
            rw [hfac, Int.natAbs_mul, Int.natAbs_natCast]
            have hidx_z : ((px * (n - 1) + x.1 : ℕ) : ℤ) ≠ ((py * (n - 1) + y.1 : ℕ) : ℤ) :=
              Nat.cast_injective.ne hidx
            simpa only [one_mul] using Nat.mul_le_mul_right (k - 1)
              (by omega : 1 ≤ Int.natAbs
                (((px * (n - 1) + x.1 : ℕ) : ℤ) - ((py * (n - 1) + y.1 : ℕ) : ℤ)))
          exact (by exact_mod_cast (by omega : k + 1 ≤ 2 + (k - 1)) :
            ((k + 1 : ℕ) : ℕ∞) ≤ ((2 + (k - 1) : ℕ) : ℕ∞)).trans
              (by push_cast; exact add_le_add hdist (Nat.cast_le.mpr habs))
  · intro v c hc
    by_cases hv : v = 0
    · simp only [ℓ, hv, ↓reduceIte, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hc
      rcases hc with rfl | ⟨_, _, rfl⟩ <;> omega
    · simp only [ℓ, hv, ↓reduceIte, Finset.mem_image, Finset.mem_range] at hc
      obtain ⟨p, hp, rfl⟩ := hc
      have hmul := Nat.mul_le_mul_right (k - 1) (hleaf_le hp (v := v)); omega

private lemma card_filter_Ico_succ_left (q : ℕ → Prop) [DecidablePred q] {a b : ℕ} (hab : a < b) :
    ((Finset.Ico a b).filter q).card =
      (if q a then 1 else 0) + ((Finset.Ico (a + 1) b).filter q).card := by
  have hsucc : Order.succ a = a + 1 := rfl
  rw [← Finset.insert_Ico_succ_left_eq_Ico hab, hsucc, Finset.filter_insert]
  split_ifs with hq
  · rw [Finset.card_insert_of_notMem (by simp)]; omega
  · omega

private lemma two_mul_true_ge_false_Ico (p : ℕ → Bool) {a b : ℕ} (hab : a ≤ b)
    (ha : p a = true) (hb : p b = true)
    (hno3 : ∀ t, t + 2 ≤ b → p t = true ∨ p (t + 1) = true ∨ p (t + 2) = true) :
    ((Finset.Ico a b).filter (fun t ↦ p t = false)).card ≤
      2 * ((Finset.Ico a b).filter (fun t ↦ p t = true)).card := by
  suffices key : ∀ d a, b - a = d → a ≤ b → p a = true →
      ((Finset.Ico a b).filter (fun t ↦ p t = false)).card ≤
        2 * ((Finset.Ico a b).filter (fun t ↦ p t = true)).card from
    key (b - a) a rfl hab ha
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro a hd hab ha
    by_cases heq : a = b
    · subst heq; simp
    · have hab' : a < b := lt_of_le_of_ne hab heq
      rw [card_filter_Ico_succ_left _ hab', card_filter_Ico_succ_left _ hab']
      simp only [ha, Bool.true_eq_false, ↓reduceIte]
      by_cases h1 : p (a + 1) = true
      · have ih1 := ih (b - (a + 1)) (by omega) (a + 1) rfl hab' h1; omega
      · have hf1 : p (a + 1) = false := Bool.eq_false_iff.mpr h1
        have ha1b : a + 1 < b := lt_of_le_of_ne hab' (fun h ↦ by rw [h, hb] at hf1; cases hf1)
        have heq2 : a + 1 + 1 = a + 2 := rfl
        rw [card_filter_Ico_succ_left _ ha1b, card_filter_Ico_succ_left _ ha1b, heq2]
        simp only [hf1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : p (a + 2) = true
        · have ih2 := ih (b - (a + 2)) (by omega) (a + 2) rfl ha1b h2; omega
        · have hf2 : p (a + 2) = false := Bool.eq_false_iff.mpr h2
          have ha2b : a + 2 < b := lt_of_le_of_ne ha1b (fun h ↦ by rw [h, hb] at hf2; cases hf2)
          have h3 : p (a + 3) = true := by
            rcases hno3 (a + 1) (by omega) with h | h | h
            · rw [hf1] at h; cases h
            · rw [hf2] at h; cases h
            · exact h
          have heq3 : a + 2 + 1 = a + 3 := rfl
          rw [card_filter_Ico_succ_left _ ha2b, card_filter_Ico_succ_left _ ha2b, heq3]
          simp only [hf2, Bool.false_eq_true, ↓reduceIte]
          have ih3 := ih (b - (a + 3)) (by omega) (a + 3) rfl ha2b h3; omega

private lemma le_multiRadioNumber_starGraph_fin {n m k : ℕ} [NeZero n]
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (if n = 3 ∧ k = 2 then 5 * m - 2 else (m * n - 1) * (k - 1) + 2 * m - 2) ≤
      (starGraph (0 : Fin n)).multiRadioNumber m k := by
  classical
  let s' := (starGraph (0 : Fin n)).multiRadioNumber m k
  obtain ⟨ℓ, hℓ, hle⟩ := (starGraph (0 : Fin n)).exists_optimal_isMultiRadioLabeling m k
  let N := m * n
  have hN6 : 6 ≤ N := Nat.mul_le_mul hm hn
  let L := Finset.univ.biUnion ℓ
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) ℓ := fun x _ y _ hxy ↦
    Finset.disjoint_left.mpr fun c hx hy ↦ by
      have hsep := hℓ.sep_of_ne hx hy (fun h ↦ hxy (congrArg Prod.fst h))
      have hle2 : ((k + 1 : ℕ) : ℕ∞) ≤ ((2 + 0 : ℕ) : ℕ∞) := by
        simpa using hsep.trans (edist_starGraph_zero_le_two x y |> fun hd ↦ by simpa using hd)
      have := Nat.cast_le.mp hle2; omega
  have hLcard : L.card = N := by
    rw [Finset.card_biUnion (fun x hx y hy hxy ↦ hdisj hx hy hxy)]
    simp only [hℓ.card_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, N]
    exact Nat.mul_comm _ _
  let cEmb : Fin N ↪o ℕ := L.orderEmbOfFin hLcard
  choose u hu using fun t : Fin N ↦ Finset.mem_biUnion.mp (Finset.orderEmbOfFin_mem L hLcard t)
  have hu_mem : ∀ t : Fin N, cEmb t ∈ ℓ (u t) := fun t ↦ (hu t).2
  have hu_uniq : ∀ (t : Fin N) (v : Fin n), cEmb t ∈ ℓ v → u t = v := fun t v hv ↦ by
    by_contra hne
    exact (Finset.disjoint_left.mp (hdisj (Finset.mem_univ _) (Finset.mem_univ _) hne))
      (hu_mem t) hv
  let cNat : ℕ → ℕ := fun t ↦ if h : t < N then cEmb ⟨t, h⟩ else 0
  let uNat : ℕ → Fin n := fun t ↦ if h : t < N then u ⟨t, h⟩ else 0
  have hmem : ∀ a, a < N → cNat a ∈ ℓ (uNat a) := fun a ha ↦ by
    simp only [cNat, uNat, ha, ↓reduceDIte]; exact hu_mem ⟨a, ha⟩
  have hc_lt : ∀ t, t + 1 < N → cNat t < cNat (t + 1) := fun t ht ↦ by
    simp only [cNat, show t < N by omega, ht, ↓reduceDIte]
    exact cEmb.strictMono (by simp [Fin.lt_def])
  have hc_lt_of_lt : ∀ {a b}, a < b → b < N → cNat a < cNat b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b' ih =>
      rcases eq_or_ne a b' with rfl | h'
      · exact hc_lt a hb
      · exact (ih (by omega) (by omega)).trans (hc_lt b' hb)
  have hc_step : ∀ t, t + 1 < N → k - 1 ≤ cNat (t + 1) - cNat t := fun t ht ↦ by
    have hlt := hc_lt t ht
    have hsep := hℓ.sep_of_ne (hmem t (by omega)) (hmem (t + 1) ht)
      (fun h ↦ hlt.ne (congrArg Prod.snd h))
    have hle2 : ((k + 1 : ℕ) : ℕ∞) ≤ ((2 + Int.natAbs ((cNat t : ℤ) - cNat (t + 1)) : ℕ) : ℕ∞) :=
      hsep.trans (by push_cast; exact add_le_add (edist_starGraph_zero_le_two _ _) le_rfl)
    have := Nat.cast_le.mp hle2; omega
  let δ : ℕ → ℕ := fun t ↦ cNat (t + 1) - cNat t - (k - 1)
  let ind0 : ℕ → ℕ := fun t ↦ if uNat t = 0 then 1 else 0
  have hδ_ge : ∀ t, t + 1 < N → ind0 t + ind0 (t + 1) ≤ δ t := fun t ht ↦ by
    have hlt := hc_lt t ht
    have hsep := hℓ.sep_of_ne (hmem t (by omega)) (hmem (t + 1) ht)
      (fun h ↦ hlt.ne (congrArg Prod.snd h))
    by_cases h0 : uNat t = 0 <;> by_cases h1 : uNat (t + 1) = 0
    · simp only [δ, ind0, h0, h1, ↓reduceIte]
      rw [h0, h1, SimpleGraph.edist_self, zero_add] at hsep; have := Nat.cast_le.mp hsep; omega
    · simp only [δ, ind0, h0, h1, ↓reduceIte]
      have hadj : (starGraph (0 : Fin n)).Adj (uNat t) (uNat (t + 1)) :=
        starGraph_adj.mpr ⟨by rw [h0]; exact Ne.symm h1, Or.inl h0⟩
      rw [edist_eq_one_iff_adj.mpr hadj] at hsep
      have hnat : k + 1 ≤ 1 + Int.natAbs ((cNat t : ℤ) - cNat (t + 1)) := by exact_mod_cast hsep
      omega
    · simp only [δ, ind0, h0, h1, ↓reduceIte]
      have hadj : (starGraph (0 : Fin n)).Adj (uNat t) (uNat (t + 1)) :=
        starGraph_adj.mpr ⟨by rw [h1]; exact h0, Or.inr h1⟩
      rw [edist_eq_one_iff_adj.mpr hadj] at hsep
      have hnat : k + 1 ≤ 1 + Int.natAbs ((cNat t : ℤ) - cNat (t + 1)) := by exact_mod_cast hsep
      omega
    · simp only [δ, ind0, h0, h1, ↓reduceIte]; exact Nat.zero_le _
  have htele : ∑ t ∈ Finset.range (N - 1), (k - 1 + δ t) = cNat (N - 1) - cNat 0 := by
    have hcongr : ∀ t ∈ Finset.range (N - 1),
        ((k - 1 + δ t : ℕ) : ℤ) = (cNat (t + 1) : ℤ) - cNat t := fun t ht ↦ by
      rw [Finset.mem_range] at ht
      have := hc_lt t (by omega); have := hc_step t (by omega); simp only [δ]; omega
    have hz : ((∑ t ∈ Finset.range (N - 1), (k - 1 + δ t) : ℕ) : ℤ) =
        (cNat (N - 1) : ℤ) - cNat 0 := by
      rw [Nat.cast_sum, Finset.sum_congr rfl fun t ht ↦ hcongr t ht]
      exact Finset.sum_range_sub (fun t ↦ (cNat t : ℤ)) (N - 1)
    have h0le : cNat 0 ≤ cNat (N - 1) := (hc_lt_of_lt (by omega) (by omega)).le
    omega
  have hsum_step : cNat (N - 1) - cNat 0 =
      (N - 1) * (k - 1) + ∑ t ∈ Finset.range (N - 1), δ t := by
    rw [← htele, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hcard0 : ∑ t ∈ Finset.range N, ind0 t = m := by
    have hfilt : (Finset.univ.filter (fun t : Fin N ↦ u t = 0)).card = (ℓ 0).card := by
      refine Finset.card_bij (fun t _ ↦ cEmb t) (fun t ht ↦ ?_)
        (fun _ _ _ _ h ↦ cEmb.injective h) (fun c hc ↦ ?_)
      · rw [Finset.mem_filter] at ht; rw [← ht.2]; exact hu_mem t
      · have hcL : c ∈ Finset.image cEmb Finset.univ := by
          rw [Finset.image_orderEmbOfFin_univ]
          exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, hc⟩
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hcL
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hu_uniq t 0 hc⟩, rfl⟩
    rw [hℓ.card_eq 0] at hfilt
    rw [← hfilt, Finset.card_filter, ← Fin.sum_univ_eq_sum_range ind0]
    exact Finset.sum_congr rfl fun t _ ↦ by simp only [ind0, uNat, t.isLt, ↓reduceDIte, Fin.eta]
  have hind_sum : ∑ t ∈ Finset.range (N - 1), (ind0 t + ind0 (t + 1)) + ind0 0 + ind0 (N - 1) =
      2 * m := by
    have hs1 : ∑ t ∈ Finset.range (N - 1), ind0 t + ind0 (N - 1) = m := by
      rw [← hcard0, ← Finset.sum_range_succ ind0 (N - 1), Nat.sub_add_cancel (by omega)]
    have hs2 : ind0 0 + ∑ t ∈ Finset.range (N - 1), ind0 (t + 1) = m := by
      rw [← hcard0, Nat.add_comm (ind0 0), ← Finset.sum_range_succ' ind0 (N - 1),
        Nat.sub_add_cancel (by omega)]
    rw [Finset.sum_add_distrib]; omega
  have hsum_δ_ge : 2 * m ≤ ind0 0 + ind0 (N - 1) + ∑ t ∈ Finset.range (N - 1), δ t := by
    have := Finset.sum_le_sum (s := Finset.range (N - 1)) fun t ht ↦
      hδ_ge t (by rw [Finset.mem_range] at ht; omega)
    omega
  have hmax_le : cNat (N - 1) ≤ s' := by
    have hN1 : N - 1 < N := by omega
    simp only [cNat, hN1, ↓reduceDIte]; exact hle (u ⟨N - 1, hN1⟩) _ (hu_mem ⟨N - 1, hN1⟩)
  have hind_le1 : ∀ t, ind0 t ≤ 1 := fun t ↦ by simp only [ind0]; split_ifs <;> decide
  split_ifs with h32
  · obtain ⟨rfl, rfl⟩ := h32
    by_contra! hlt
    have hδ_le : ∑ t ∈ Finset.range (N - 1), δ t ≤ 2 * m - 2 := by
      have h1 : (N - 1) * (2 - 1) + ∑ t ∈ Finset.range (N - 1), δ t ≤ 5 * m - 3 := by
        rw [← hsum_step]; omega
      have hN3 : N = 3 * m := Nat.mul_comm m 3; omega
    have hind0_0 : ind0 0 = 1 := by have := hind_le1 0; have := hind_le1 (N - 1); omega
    have hind0_last : ind0 (N - 1) = 1 := by have := hind_le1 0; have := hind_le1 (N - 1); omega
    have hsum_eq : ∑ t ∈ Finset.range (N - 1), (ind0 t + ind0 (t + 1)) =
        ∑ t ∈ Finset.range (N - 1), δ t := by omega
    have hδ_eq : ∀ t, t + 1 < N → δ t = ind0 t + ind0 (t + 1) := fun t ht ↦ by
      have hle_all : ∀ i ∈ Finset.range (N - 1), ind0 i + ind0 (i + 1) ≤ δ i :=
        fun i hi ↦ hδ_ge i (by rw [Finset.mem_range] at hi; omega)
      exact ((Finset.sum_eq_sum_iff_of_le hle_all).mp hsum_eq t
        (Finset.mem_range.mpr (by omega))).symm
    by_cases h3 : ∃ t, t + 2 < N ∧ uNat t ≠ 0 ∧ uNat (t + 1) ≠ 0 ∧ uNat (t + 2) ≠ 0
    · obtain ⟨t, ht, hnt0, hnt1, hnt2⟩ := h3
      have hδ0 : δ t = 0 := by rw [hδ_eq t (by omega)]; simp [ind0, hnt0, hnt1]
      have hδ1 : δ (t + 1) = 0 := by rw [hδ_eq (t + 1) ht]; simp [ind0, hnt1, hnt2]
      have hstep0 : cNat (t + 1) - cNat t = 1 := by
        have := hc_step t (by omega); simp only [δ] at hδ0; omega
      have heq12 : t + 1 + 1 = t + 2 := by omega
      have hstep1 : cNat (t + 2) - cNat (t + 1) = 1 := by
        have hst := hc_step (t + 1) ht; simp only [δ] at hδ1; rw [heq12] at hδ1 hst; omega
      have hc01 : cNat t < cNat (t + 1) := hc_lt t (by omega)
      have hc12 : cNat (t + 1) < cNat (t + 2) := heq12 ▸ hc_lt (t + 1) ht
      have same_sep : ∀ {a b}, a < b → b < N → uNat a = uNat b → 3 ≤ cNat b - cNat a := by
        intro a b hab hb huab
        have hltab := hc_lt_of_lt hab hb
        have hsep := hℓ.sep_of_ne (hmem a (by omega)) (hmem b hb)
          (fun h ↦ hltab.ne (congrArg Prod.snd h))
        rw [huab, SimpleGraph.edist_self, zero_add] at hsep; have := Nat.cast_le.mp hsep; omega
      have hpig :
          uNat t = uNat (t + 1) ∨ uNat (t + 1) = uNat (t + 2) ∨ uNat t = uNat (t + 2) := by
        have hfin : ∀ v : Fin 3, v ≠ 0 → v = 1 ∨ v = 2 := fun v hv ↦ by
          fin_cases v <;> simp at hv ⊢
        rcases hfin _ hnt0 with h | h <;> rcases hfin _ hnt1 with h' | h' <;>
          rcases hfin _ hnt2 with h'' | h'' <;> simp [h, h', h'']
      rcases hpig with h | h | h
      · have := same_sep (by omega : t < t + 1) (by omega) h; omega
      · have := same_sep (by omega : t + 1 < t + 2) ht h; omega
      · have := same_sep (by omega : t < t + 2) ht h; omega
    · push Not at h3
      let p : ℕ → Bool := fun t ↦ decide (uNat t = 0)
      have hpa : p 0 = true := by
        simp only [p, decide_eq_true_eq]; by_contra h; simp [ind0, h] at hind0_0
      have hpb : p (N - 1) = true := by
        simp only [p, decide_eq_true_eq]; by_contra h; simp [ind0, h] at hind0_last
      have hno3 : ∀ t, t + 2 ≤ N - 1 → p t = true ∨ p (t + 1) = true ∨ p (t + 2) = true := by
        intro t ht; simp only [p, decide_eq_true_eq]; by_contra hcon; push Not at hcon
        exact absurd (h3 t (by omega) hcon.1 hcon.2.1) hcon.2.2
      have hcnt := two_mul_true_ge_false_Ico p (by omega : 0 ≤ N - 1) hpa hpb hno3
      have htrue : ((Finset.Ico 0 (N - 1)).filter (fun t ↦ p t = true)).card = m - 1 := by
        have hsub : insert (N - 1) (Finset.Ico 0 (N - 1)) = Finset.range N := by
          ext x; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
        have hadd : ((Finset.Ico 0 (N - 1)).filter (fun t ↦ p t = true)).card + 1 =
            ((Finset.range N).filter (fun t ↦ p t = true)).card := by
          rw [← hsub, Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hpb)),
            Finset.card_insert_of_notMem (by simp)]
        have htot : ((Finset.range N).filter (fun t ↦ p t = true)).card = m := by
          rw [← hcard0, Finset.card_filter]
          exact Finset.sum_congr rfl fun t _ ↦ by simp only [p, ind0, decide_eq_true_eq]
        omega
      have hfalse : ((Finset.Ico 0 (N - 1)).filter (fun t ↦ p t = false)).card = 2 * m := by
        have hpart := (Finset.Ico 0 (N - 1)).card_filter_add_card_filter_not (fun t ↦ p t = true)
        have hcard_not : {a ∈ Finset.Ico 0 (N - 1) | ¬ p a = true} =
            {t ∈ Finset.Ico 0 (N - 1) | p t = false} :=
          Finset.filter_congr (fun t _ ↦ Iff.of_eq (Bool.not_eq_true (p t)))
        rw [hcard_not, Nat.card_Ico, Nat.sub_zero, htrue] at hpart
        have hN3 : N = 3 * m := Nat.mul_comm m 3; omega
      omega
  · have := hind_le1 0; have := hind_le1 (N - 1)
    have hN_mul : (m * n - 1) * (k - 1) = (N - 1) * (k - 1) := rfl
    calc (m * n - 1) * (k - 1) + 2 * m - 2
        = (N - 1) * (k - 1) + (2 * m - 2) := by rw [hN_mul]; omega
      _ ≤ (N - 1) * (k - 1) + ∑ t ∈ Finset.range (N - 1), δ t := by omega
      _ = cNat (N - 1) - cNat 0 := hsum_step.symm
      _ ≤ s' := (Nat.sub_le _ _).trans hmax_le

/-- Exact `(m, k)`-radio number of the star graph `starGraph (0 : Fin n)` on `Fin n` for `n ≥ 3`
and `m, k ≥ 2`. -/
theorem multiRadioNumber_starGraph_fin {n m k : ℕ} [NeZero n] (hn : 3 ≤ n) (hm : 2 ≤ m)
    (hk : 2 ≤ k) :
    (starGraph (0 : Fin n)).multiRadioNumber m k =
      if n = 3 ∧ k = 2 then 5 * m - 2 else (m * n - 1) * (k - 1) + 2 * m - 2 := by
  apply le_antisymm _ (le_multiRadioNumber_starGraph_fin hn hm hk)
  split_ifs with h32
  · obtain ⟨rfl, rfl⟩ := h32; exact multiRadioNumber_starGraph_three_two_le hm
  · exact multiRadioNumber_starGraph_ne_three_two_le hn hm hk h32

/-- Exact `(m, k)`-radio number of any star graph `starGraph r` on a finite vertex type with
`3 ≤ Fintype.card V` and `m, k ≥ 2`: equal to `5 * m - 2` when `Fintype.card V = 3 ∧ k = 2`,
and `(m * Fintype.card V - 1) * (k - 1) + 2 * m - 2` otherwise. -/
theorem multiRadioNumber_starGraph {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V) (r : V)
    {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (starGraph r).multiRadioNumber m k =
      if Fintype.card V = 3 ∧ k = 2 then 5 * m - 2
      else (m * Fintype.card V - 1) * (k - 1) + 2 * m - 2 := by
  classical
  have : NeZero (Fintype.card V) := ⟨by omega⟩
  let e₀ := Fintype.equivFin V
  let e : V ≃ Fin (Fintype.card V) := e₀.trans (Equiv.swap (e₀ r) 0)
  have her : e r = 0 := by simp [e]
  let iso : starGraph r ≃g starGraph (0 : Fin (Fintype.card V)) :=
    { toEquiv := e
      map_rel_iff' := fun {x y} ↦ by
        simp only [starGraph_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq, ← her] }
  rw [iso.multiRadioNumber_eq m k]
  exact multiRadioNumber_starGraph_fin hn hm hk

/-- Maximum-degree lower bound: for any finite simple graph `G` with `2 ≤ G.maxDegree` and
integers `m, k ≥ 2`, we have
`(m * (G.maxDegree + 1) - 1) * (k - 1) + 2 * m - 2 ≤ G.multiRadioNumber m k`. -/
theorem maxDegree_le_multiRadioNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 2 ≤ G.maxDegree) {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (m * (G.maxDegree + 1) - 1) * (k - 1) + 2 * m - 2 ≤ G.multiRadioNumber m k := by
  classical
  have hne : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    rw [maxDegree_of_subsingleton] at hΔ; omega
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  let S : Finset V := insert r (G.neighborFinset r)
  have hS_card : S.card = G.maxDegree + 1 := by
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self r),
      G.card_neighborFinset_eq_degree, hr]
  have hcardS : 3 ≤ Fintype.card S := by rw [Fintype.card_coe, hS_card]; omega
  let r₀ : S := ⟨r, Finset.mem_insert_self r _⟩
  let f : starGraph r₀ →g G :=
    { toFun := fun v ↦ v.1
      map_rel' := fun {x y} hxy ↦ by
        rw [starGraph_adj] at hxy
        rcases hxy.2 with rfl | rfl
        · have hyr : y.1 ≠ r := fun h ↦ hxy.1 (Subtype.ext h).symm
          exact (G.mem_neighborFinset r y.1).mp ((Finset.mem_insert.mp y.2).resolve_left hyr)
        · have hxr : x.1 ≠ r := fun h ↦ hxy.1 (Subtype.ext h)
          exact ((G.mem_neighborFinset r x.1).mp
            ((Finset.mem_insert.mp x.2).resolve_left hxr)).symm }
  have hle := multiRadioNumber_le_of_hom_injective f Subtype.val_injective m k
  rw [multiRadioNumber_starGraph hcardS r₀ hm hk, Fintype.card_coe, hS_card] at hle
  split_ifs at hle with h32
  · obtain ⟨hΔ2, rfl⟩ := h32
    have hΔeq : G.maxDegree = 2 := by omega
    rw [hΔeq]; omega
  · exact hle

end Papers.arxiv_2610_25863
