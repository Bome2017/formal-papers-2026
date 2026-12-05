module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunghyeon Jo, "An Improved Upper Bound for
   Multicolour Ramsey Numbers", arXiv:2609.04596, https://arxiv.org/abs/2609.04596. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DensityIncrement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Colour-Dependent Yang–Mao Book Lemma

This module formalizes the colour-dependent Yang–Mao book lemma from Section 3 of Sunghyeon Jo,
"An Improved Upper Bound for Multicolour Ramsey Numbers" (`arXiv:2609.04596`).

## Main declarations

- `Papers.arxiv_2609_04596.yangMaoConst`, `Papers.arxiv_2609_04596.yangMaoConst_pos`,
  `Papers.arxiv_2609_04596.yangMaoConst_spec`, `Papers.arxiv_2609_04596.yangMaoC`: extracted
  absolute constant from `SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis` and its
  colour/order scaling factor `C_{r,d} = C₀ r d^2 log(2 r d)`.
- `Papers.arxiv_2609_04596.bookPi`, `Papers.arxiv_2609_04596.bookRho`,
  `Papers.arxiv_2609_04596.bookXi`, `Papers.arxiv_2609_04596.bookMaxL`,
  `Papers.arxiv_2609_04596.bookMinDelta`: explicit book-lemma parameters.
- `Papers.arxiv_2609_04596.book_of_density_bounds`: colour-dependent book theorem yielding a
  colour-`i` book `(T, P)` with `T ⊆ X`, `T.card = t`, `P ⊆ Y i \ T`, and `P.card = m i`.

## Source correspondence

Corresponds to `main.tex`:
- `\eqref{eq:corr-params}`, `\label{lem:increment}`: `yangMaoConst`, `yangMaoConst_pos`,
  `yangMaoConst_spec`, `yangMaoC`.
- `\eqref{eq:book-parameters}`, `\eqref{eq:book-reservoir}`, `\label{thm:book}`: `bookPi`,
  `bookRho`, `bookXi`, `bookMaxL`, `bookMinDelta`, `book_of_density_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2609_04596

/-! ### 1. Yang–Mao Hypothesis Constant and Book Parameters -/

section BookParameters

/-- The absolute constant `C₀ > 0` extracted from the Yang–Mao colour-dependent density-increment
hypothesis `SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`. -/
noncomputable def yangMaoConst
    (hYM : SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis) : ℝ :=
  Classical.choose hYM

/-- Definitional unfolding of `yangMaoConst`. -/
lemma yangMaoConst_def
    (hYM : SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis) :
    yangMaoConst hYM = Classical.choose hYM := rfl

/-- Strict positivity of `yangMaoConst`. -/
lemma yangMaoConst_pos
    (hYM : SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis) :
    0 < yangMaoConst hYM :=
  (Classical.choose_spec hYM).1

private lemma colorNeighborsOn_map_pullback {V₀ V κ : Type*} [DecidableEq V₀] [DecidableEq V]
    [DecidableEq κ] (ι : V₀ ↪ V) (C : SimpleGraph.TopEdgeLabeling V κ) (i : κ) (u : V₀)
    (B₀ : Finset V₀) :
    ((C.pullback ι).colorNeighborsOn i u B₀).map ι = C.colorNeighborsOn i (ι u) (B₀.map ι) := by
  ext v
  simp only [Finset.mem_map, SimpleGraph.TopEdgeLabeling.mem_colorNeighborsOn]
  constructor
  · rintro ⟨w, ⟨hwB, hne, hget⟩, rfl⟩
    refine ⟨⟨w, hwB, rfl⟩, ι.injective.ne hne, ?_⟩
    exact hget
  · rintro ⟨⟨w, hwB, rfl⟩, hne, hget⟩
    have huw : u ≠ w := fun h ↦ hne (congrArg ι h)
    refine ⟨w, ⟨hwB, huw, ?_⟩, rfl⟩
    exact hget

private lemma minColorDensity_map_pullback {V₀ V κ : Type*} [DecidableEq V₀] [DecidableEq V]
    [DecidableEq κ] (ι : V₀ ↪ V) (C : SimpleGraph.TopEdgeLabeling V κ) (i : κ)
    (A₀ B₀ : Finset V₀) :
    (C.pullback ι).minColorDensity i A₀ B₀ = C.minColorDensity i (A₀.map ι) (B₀.map ι) := by
  rw [SimpleGraph.TopEdgeLabeling.minColorDensity_def,
    SimpleGraph.TopEdgeLabeling.minColorDensity_def]
  have hAiff : (A₀.map ι).Nonempty ↔ A₀.Nonempty := Finset.map_nonempty
  have hBiff : (B₀.map ι).Nonempty ↔ B₀.Nonempty := Finset.map_nonempty
  by_cases h : A₀.Nonempty ∧ B₀.Nonempty
  · have h' : (A₀.map ι).Nonempty ∧ (B₀.map ι).Nonempty := ⟨hAiff.mpr h.1, hBiff.mpr h.2⟩
    rw [dite_eq_left h, dite_eq_left h', Finset.card_map]
    congr 2
    rw [Finset.inf'_map]
    symm
    refine Finset.inf'_congr h.1 rfl fun u _ ↦ ?_
    dsimp
    rw [← colorNeighborsOn_map_pullback, Finset.card_map]
  · have h' : ¬ ((A₀.map ι).Nonempty ∧ (B₀.map ι).Nonempty) := by rwa [hAiff, hBiff]
    rw [dite_eq_right h, dite_eq_right h']

/-- Universal Yang–Mao colour-dependent density-increment specification for `yangMaoConst hYM`
over any vertex type `V : Type*` (via finite pullback onto `X ∪ ⋃ i, Y i`). -/
theorem yangMaoConst_spec
    (hYM : SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis)
    {V : Type*} [DecidableEq V] {r d : ℕ}
    (hr : 2 ≤ r) (hd : 3 ≤ d) (C : SimpleGraph.TopEdgeLabeling V (Fin r))
    (X : Finset V) (Y : Fin r → Finset V) (α : Fin r → ℝ)
    (hX : X.Nonempty) (hY : ∀ i, (Y i).Nonempty)
    (hp : ∀ i, 0 < C.minColorDensity i X (Y i)) (hα : ∀ i, 0 < α i) :
    ∃ (x : V) (ℓ : Fin r) (lam : ℝ) (X' : Finset V) (Y' : Fin r → Finset V),
      x ∈ X ∧ -1 ≤ lam ∧ X' ⊆ X ∧ X'.Nonempty ∧
      (∀ i, Y' i ⊆ C.colorNeighborsOn i x (Y i)) ∧ (∀ i, (Y' i).Nonempty) ∧
      SimpleGraph.yangMaoBeta r * Real.exp (-(yangMaoConst hYM * (r : ℝ) * (d : ℝ) ^ 2 *
        Real.log (2 * (r : ℝ) * (d : ℝ)) * (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) *
        (X.card : ℝ) ≤ (X'.card : ℝ) ∧
      C.minColorDensity ℓ X (Y ℓ) + lam * α ℓ ≤ C.minColorDensity ℓ X' (Y' ℓ) ∧
      (∀ i, ((Y' i).card : ℝ) = C.minColorDensity i X (Y i) * ((Y i).card : ℝ)) ∧
      (∀ i, C.minColorDensity i X (Y i) - α i ≤ C.minColorDensity i X' (Y' i)) := by
  let S : Finset V := X ∪ Finset.univ.biUnion Y
  have hXS : X ⊆ S := Finset.subset_union_left
  have hYS : ∀ i, Y i ⊆ S := fun i ↦
    (Finset.subset_biUnion_of_mem Y (Finset.mem_univ i)).trans Finset.subset_union_right
  let e : ↥S ≃ Fin (Fintype.card ↥S) := Fintype.equivFin ↥S
  let ι : Fin (Fintype.card ↥S) ↪ V := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hmap_filter : ∀ {A : Finset V}, A ⊆ S →
      (Finset.univ.filter fun u : Fin (Fintype.card ↥S) ↦ ι u ∈ A).map ι = A := by
    intro A hAS
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, huA, rfl⟩; exact huA
    · intro hvA
      refine ⟨e ⟨v, hAS hvA⟩, ?_, ?_⟩
      · simpa [ι] using hvA
      · simp [ι]
  let X₀ : Finset (Fin (Fintype.card ↥S)) := Finset.univ.filter fun u ↦ ι u ∈ X
  let Y₀ : Fin r → Finset (Fin (Fintype.card ↥S)) := fun i ↦ Finset.univ.filter fun u ↦ ι u ∈ Y i
  have hXmap : X₀.map ι = X := hmap_filter hXS
  have hYmap : ∀ i, (Y₀ i).map ι = Y i := fun i ↦ hmap_filter (hYS i)
  have hX₀_ne : X₀.Nonempty := Finset.map_nonempty.mp (by rw [hXmap]; exact hX)
  have hY₀_ne : ∀ i, (Y₀ i).Nonempty := fun i ↦
    Finset.map_nonempty.mp (by rw [hYmap i]; exact hY i)
  let C₀ : SimpleGraph.TopEdgeLabeling (Fin (Fintype.card ↥S)) (Fin r) := C.pullback ι
  have hdens_orig : ∀ i, C₀.minColorDensity i X₀ (Y₀ i) = C.minColorDensity i X (Y i) := by
    intro i
    rw [minColorDensity_map_pullback, hXmap, hYmap i]
  have hp₀ : ∀ i, 0 < C₀.minColorDensity i X₀ (Y₀ i) := fun i ↦ by
    rw [hdens_orig i]; exact hp i
  obtain ⟨u, ℓ, lam, X₀', Y₀', huX, hlam, hX₀'sub, hX₀'ne, hY₀'sub, hY₀'ne,
    hret, hgain, hY₀'card, hloss⟩ :=
    (Classical.choose_spec hYM).2 hr hd C₀ X₀ Y₀ α hX₀_ne hY₀_ne hp₀ hα
  let x : V := ι u
  let X' : Finset V := X₀'.map ι
  let Y' : Fin r → Finset V := fun i ↦ (Y₀' i).map ι
  have hXcard : X.card = X₀.card := by rw [← hXmap, Finset.card_map]
  have hYcard : ∀ i, (Y i).card = (Y₀ i).card := fun i ↦ by rw [← hYmap i, Finset.card_map]
  have hdens_new : ∀ i, C₀.minColorDensity i X₀' (Y₀' i) = C.minColorDensity i X' (Y' i) :=
    fun i ↦ minColorDensity_map_pullback ι C i X₀' (Y₀' i)
  refine ⟨x, ℓ, lam, X', Y', ?_, hlam, ?_, Finset.map_nonempty.mpr hX₀'ne, ?_,
    fun i ↦ Finset.map_nonempty.mpr (hY₀'ne i), ?_, ?_, ?_, ?_⟩
  · rw [← hXmap]; exact Finset.mem_map_of_mem ι huX
  · rw [← hXmap]; exact Finset.map_subset_map.mpr hX₀'sub
  · intro i
    calc Y' i = (Y₀' i).map ι := rfl
      _ ⊆ (C₀.colorNeighborsOn i u (Y₀ i)).map ι := Finset.map_subset_map.mpr (hY₀'sub i)
      _ = C.colorNeighborsOn i x (Y i) := by
          rw [colorNeighborsOn_map_pullback, hYmap i]
  · simpa only [X', Finset.card_map, hXcard, yangMaoConst_def hYM] using hret
  · rw [← hdens_orig ℓ, ← hdens_new ℓ]; exact hgain
  · intro i
    rw [show (Y' i).card = (Y₀' i).card from Finset.card_map _, hYcard i, ← hdens_orig i]
    exact hY₀'card i
  · intro i
    rw [← hdens_orig i, ← hdens_new i]; exact hloss i

/-- The Yang–Mao correlation factor `C_{r,d} = C₀ * r * d^2 * log(2 * r * d)`. -/
noncomputable def yangMaoC (C₀ : ℝ) (r d : ℕ) : ℝ :=
  C₀ * (r : ℝ) * (d : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (d : ℝ))

/-- Definitional unfolding of `yangMaoC`. -/
lemma yangMaoC_def (C₀ : ℝ) (r d : ℕ) :
    yangMaoC C₀ r d = C₀ * (r : ℝ) * (d : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (d : ℝ)) := rfl

/-- Strict positivity of `yangMaoC C₀ r d` for `0 < C₀`, `1 ≤ r`, and `1 ≤ d`. -/
lemma yangMaoC_pos {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    0 < yangMaoC C₀ r d := by
  rw [yangMaoC_def]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have h1 : (1 : ℝ) < 2 * (r : ℝ) * (d : ℝ) := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  exact mul_pos (mul_pos (mul_pos hC₀ hr_pos) (sq_pos_of_pos hd_pos)) (Real.log_pos h1)

/-- Page-loss rate `Π_i = 3 * δ_i / p_i + 6 * log(1 / δ_i) * log(1 / p_i) / λ₀`. -/
noncomputable def bookPi (pᵢ δᵢ lam0 : ℝ) : ℝ :=
  3 * δᵢ / pᵢ + 6 * Real.log (1 / δᵢ) * Real.log (1 / pᵢ) / lam0

/-- Definitional unfolding of `bookPi`. -/
lemma bookPi_def (pᵢ δᵢ lam0 : ℝ) :
    bookPi pᵢ δᵢ lam0 = 3 * δᵢ / pᵢ + 6 * Real.log (1 / δᵢ) * Real.log (1 / pᵢ) / lam0 := rfl

/-- Reservoir-loss parameter `ρ = log(r / yangMaoBeta r)`. -/
noncomputable def bookRho (r : ℕ) : ℝ := Real.log ((r : ℝ) / SimpleGraph.yangMaoBeta r)

/-- Definitional unfolding of `bookRho`. -/
lemma bookRho_def (r : ℕ) : bookRho r = Real.log ((r : ℝ) / SimpleGraph.yangMaoBeta r) := rfl

/-- Strict positivity of `bookRho r` for `1 ≤ r`. -/
lemma bookRho_pos {r : ℕ} (hr : 1 ≤ r) : 0 < bookRho r := by
  rw [bookRho_def]; apply Real.log_pos
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  exact (one_lt_div (SimpleGraph.yangMaoBeta_pos hr)).mpr
    ((SimpleGraph.yangMaoBeta_lt_one hr).trans_le hr1)

/-- Total reservoir exponent factor
`Ξ = 2 * ρ + 4 * C_{r,d} * λ₀^(1/d) + 12 * C_{r,d} * L / λ₀^((d-1)/d)`. -/
noncomputable def bookXi (C₀ : ℝ) (r d : ℕ) (lam0 L : ℝ) : ℝ :=
  2 * bookRho r + 4 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ)) +
    12 * yangMaoC C₀ r d * L / lam0 ^ (((d : ℝ) - 1) / (d : ℝ))

/-- Definitional unfolding of `bookXi`. -/
lemma bookXi_def (C₀ : ℝ) (r d : ℕ) (lam0 L : ℝ) :
    bookXi C₀ r d lam0 L =
      2 * bookRho r + 4 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ)) +
        12 * yangMaoC C₀ r d * L / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) := rfl

/-- Strict positivity of `bookXi C₀ r d lam0 L` when `0 < C₀`, `1 ≤ r`, `1 ≤ d`, `0 < lam0`, and
`0 ≤ L`. -/
lemma bookXi_pos {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) {lam0 L : ℝ}
    (hlam0 : 0 < lam0) (hL : 0 ≤ L) : 0 < bookXi C₀ r d lam0 L := by
  rw [bookXi_def]
  have h1 : 0 < 2 * bookRho r := mul_pos zero_lt_two (bookRho_pos hr)
  have h2 : 0 ≤ 4 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ)) :=
    mul_nonneg (mul_nonneg (by norm_num) (yangMaoC_pos hC₀ hr hd).le)
      (Real.rpow_pos_of_pos hlam0 _).le
  have h3 : 0 ≤ 12 * yangMaoC C₀ r d * L / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (yangMaoC_pos hC₀ hr hd).le) hL)
      (Real.rpow_pos_of_pos hlam0 _).le
  linarith

/-- Maximum logarithmic inverse slack `max_i log(1 / δ_i)` across `Fin r`. -/
noncomputable def bookMaxL {r : ℕ} (δ : Fin r → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin r)).Nonempty then
    Finset.univ.sup' h (fun i ↦ Real.log (1 / δ i)) else 0

/-- Definitional unfolding of `bookMaxL`. -/
lemma bookMaxL_def {r : ℕ} (δ : Fin r → ℝ) :
    bookMaxL δ = if h : (Finset.univ : Finset (Fin r)).Nonempty then
      Finset.univ.sup' h (fun i ↦ Real.log (1 / δ i)) else 0 := rfl

/-- Coordinatewise bound `Real.log (1 / δ i) ≤ bookMaxL δ`. -/
lemma le_bookMaxL {r : ℕ} (δ : Fin r → ℝ) (i : Fin r) : Real.log (1 / δ i) ≤ bookMaxL δ := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [bookMaxL_def, dite_eq_left hne]
  exact Finset.le_sup' (fun j ↦ Real.log (1 / δ j)) (Finset.mem_univ i)

/-- Equivalence `bookMaxL δ ≤ a ↔ ∀ i, Real.log (1 / δ i) ≤ a` when `1 ≤ r`. -/
lemma bookMaxL_le_iff {r : ℕ} (hr : 1 ≤ r) {δ : Fin r → ℝ} {a : ℝ} :
    bookMaxL δ ≤ a ↔ ∀ i, Real.log (1 / δ i) ≤ a := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  rw [bookMaxL_def, dite_eq_left hne, Finset.sup'_le_iff]; simp

/-- Minimum slack `min_i δ_i` across `Fin r`. -/
noncomputable def bookMinDelta {r : ℕ} (δ : Fin r → ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin r)).Nonempty then Finset.univ.inf' h δ else 0

/-- Definitional unfolding of `bookMinDelta`. -/
lemma bookMinDelta_def {r : ℕ} (δ : Fin r → ℝ) : bookMinDelta δ =
    if h : (Finset.univ : Finset (Fin r)).Nonempty then Finset.univ.inf' h δ else 0 := rfl

/-- Coordinatewise upper bound `bookMinDelta δ ≤ δ i`. -/
lemma bookMinDelta_le {r : ℕ} (δ : Fin r → ℝ) (i : Fin r) : bookMinDelta δ ≤ δ i := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [bookMinDelta_def, dite_eq_left hne]; exact Finset.inf'_le δ (Finset.mem_univ i)

/-- Lower-bound equivalence `a ≤ bookMinDelta δ ↔ ∀ i, a ≤ δ i` when `1 ≤ r`. -/
lemma le_bookMinDelta_iff {r : ℕ} (hr : 1 ≤ r) {δ : Fin r → ℝ} {a : ℝ} :
    a ≤ bookMinDelta δ ↔ ∀ i, a ≤ δ i := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  rw [bookMinDelta_def, dite_eq_left hne, Finset.le_inf'_iff]; simp

/-- Positivity of `bookMinDelta δ` when `1 ≤ r` and `∀ i, 0 < δ i`. -/
lemma bookMinDelta_pos {r : ℕ} (hr : 1 ≤ r) {δ : Fin r → ℝ} (hδ : ∀ i, 0 < δ i) :
    0 < bookMinDelta δ := by
  have hne : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  rw [bookMinDelta_def, dite_eq_left hne, Finset.lt_inf'_iff]; exact fun i _ ↦ hδ i

end BookParameters

/-! ### 2. Elementary Analytic Bounds and Book Construction -/

section BookLemma

private lemma one_sub_inv_pow_ge_quarter {t : ℕ} (ht : 2 ≤ t) :
    (1 / 4 : ℝ) ≤ (1 - 1 / (t : ℝ)) ^ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hk2 : 2 ≤ 2 + k := by omega
    refine (ih hk2).trans ?_
    set n : ℝ := ((2 + k : ℕ) : ℝ)
    have hn2 : (2 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast hk2
    have hn_pos : 0 < n := by linarith
    have hn1_pos : 0 < n + 1 := by linarith
    have hn_sub_pos : 0 < n - 1 := by linarith
    have hnsq_sub_pos : 0 < n ^ 2 - 1 := by nlinarith
    have hbern : 1 + n * (1 / (n ^ 2 - 1)) ≤ (1 + 1 / (n ^ 2 - 1)) ^ (2 + k) :=
      one_add_mul_le_pow (by linarith [div_nonneg zero_le_one hnsq_sub_pos.le]) (2 + k)
    have hbern_eq : 1 + n * (1 / (n ^ 2 - 1)) = (n ^ 2 + n - 1) / (n ^ 2 - 1) := by
      field_simp [hnsq_sub_pos.ne']; ring
    have h1_add : 1 + 1 / (n ^ 2 - 1) = n ^ 2 / (n ^ 2 - 1) := by
      field_simp [hnsq_sub_pos.ne']; ring
    have hratio : 1 ≤ (n / (n + 1)) * (n ^ 2 / (n ^ 2 - 1)) ^ (2 + k) := by
      have h1 : 1 ≤ (n / (n + 1)) * ((n ^ 2 + n - 1) / (n ^ 2 - 1)) := by
        rw [div_mul_div_comm, le_div_iff₀ (mul_pos hn1_pos hnsq_sub_pos)]
        nlinarith
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hn_pos.le hn1_pos.le))
      rw [← hbern_eq, ← h1_add]
      exact hbern
    have hLHS : (1 - 1 / n) ^ (2 + k) = ((n - 1) / n) ^ (2 + k) := by
      congr 1; field_simp [hn_pos.ne']
    have hRHS : (1 - 1 / ((2 + (k + 1) : ℕ) : ℝ)) ^ (2 + (k + 1)) =
        (n / (n + 1)) ^ (2 + k + 1) := by
      have hn' : ((2 + (k + 1) : ℕ) : ℝ) = n + 1 := by push_cast [n]; ring
      rw [hn']; congr 1; field_simp [hn1_pos.ne']; ring
    rw [hLHS, hRHS]
    have hid : (n / (n + 1)) ^ (2 + k + 1) =
        ((n / (n + 1)) * (n ^ 2 / (n ^ 2 - 1)) ^ (2 + k)) * ((n - 1) / n) ^ (2 + k) := by
      rw [pow_succ', div_pow, div_pow, div_pow, show n ^ 2 - 1 = (n - 1) * (n + 1) by ring,
        mul_pow]
      field_simp [hn_pos.ne', hn1_pos.ne', hn_sub_pos.ne']
      ring
    rw [hid]
    exact le_mul_of_one_le_left (pow_nonneg (div_pos hn_sub_pos hn_pos).le _) hratio

private lemma log_one_add_ge_half_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h1 : 2 * x / (x + 2) ≤ Real.log (1 + x) := Real.le_log_one_add_of_nonneg hx0
  have h2 : x / 2 ≤ 2 * x / (x + 2) := by
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  exact h2.trans h1

private lemma log_one_sub_ge_neg_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -(2 * x) ≤ Real.log (1 - x) := by
  have hpos : 0 < 1 - x := by linarith
  have hlog_inv : Real.log (1 / (1 - x)) ≤ 1 / (1 - x) - 1 :=
    Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
  have hid : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [hpos.ne']; ring
  have hle : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ hpos]; nlinarith
  have hneg : Real.log (1 - x) = -Real.log (1 / (1 - x)) := by
    rw [one_div, Real.log_inv, neg_neg]
  linarith

private lemma five_rpow_inv_le_four_log_two {d : ℕ} (hd : 3 ≤ d) :
    (5 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ 4 * Real.log 2 := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : (5 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (5 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_div_le_one_div_of_le (by norm_num) hd_real)
  have h2 : (5 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) ≤ (8 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have h3 : (8 : ℝ) ^ ((1 : ℝ) / (3 : ℝ)) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) zero_le_one
    norm_num at h; exact h
  linarith

private lemma boost_threshold_ratio_bound {d t : ℕ} (hd : 3 ≤ d)
    {lam0 δi lam : ℝ} (hlam0 : 2 ≤ lam0) (hlam0_le_t : lam0 ≤ (t : ℝ))
    (hδi_pos : 0 < δi) (hδi_le : δi ≤ 1 / 4)
    (hlam_gt : lam0 < lam) (hlam_le : lam ≤ 4 * (t : ℝ) / δi)
    (ht_ge_d : lam0 * δi ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤ (t : ℝ)) :
    (lam + 1) ^ ((1 : ℝ) / (d : ℝ)) ≤
      4 * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) * Real.log (1 + lam / (t : ℝ)) := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hlam0_pos : 0 < lam0 := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hlam_pos : 0 < lam := by linarith
  have hpow_lam0_pos : 0 < lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) := Real.rpow_pos_of_pos hlam0_pos _
  by_cases hle : lam ≤ (t : ℝ)
  · have hlog : lam / (2 * (t : ℝ)) ≤ Real.log (1 + lam / (t : ℝ)) := by
      have h := log_one_add_ge_half_of_le_one (div_nonneg hlam_pos.le ht_pos.le)
        ((div_le_one ht_pos).mpr hle)
      rwa [div_div, mul_comm (t : ℝ) 2] at h
    have hlam1 : (lam + 1) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 * lam ^ ((1 : ℝ) / (d : ℝ)) := by
      have hexp_le1 : (1 : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
      calc (lam + 1) ^ ((1 : ℝ) / (d : ℝ))
          ≤ (2 * lam) ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
        _ = (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * lam ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.mul_rpow (by norm_num) hlam_pos.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * lam ^ ((1 : ℝ) / (d : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1)
              (Real.rpow_nonneg hlam_pos.le _)
        _ = 2 * lam ^ ((1 : ℝ) / (d : ℝ)) := by simp
    have hrpow_mono : lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) ≤ lam ^ (((d : ℝ) - 1) / (d : ℝ)) :=
      Real.rpow_le_rpow hlam0_pos.le hlam_gt.le (div_nonneg hd_sub_pos.le hd_pos.le)
    have hlam_split :
        lam ^ ((1 : ℝ) / (d : ℝ)) * lam ^ (((d : ℝ) - 1) / (d : ℝ)) = lam := by
      rw [← Real.rpow_add hlam_pos, show (1 : ℝ) / (d : ℝ) + ((d : ℝ) - 1) / (d : ℝ) = 1 by
        field_simp [hd_pos.ne']; ring, Real.rpow_one]
    have h2 : 2 * lam ^ ((1 : ℝ) / (d : ℝ)) ≤
        4 * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) * (lam / (2 * (t : ℝ))) := by
      have hid : 4 * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) * (lam / (2 * (t : ℝ))) =
          2 * lam / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) := by
        field_simp [ht_pos.ne', hpow_lam0_pos.ne']; ring
      rw [hid, le_div_iff₀ hpow_lam0_pos]
      calc 2 * lam ^ ((1 : ℝ) / (d : ℝ)) * lam0 ^ (((d : ℝ) - 1) / (d : ℝ))
          ≤ 2 * lam ^ ((1 : ℝ) / (d : ℝ)) * lam ^ (((d : ℝ) - 1) / (d : ℝ)) := by gcongr
        _ = 2 * lam := by rw [mul_assoc, hlam_split]
    exact hlam1.trans (h2.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
  · push Not at hle
    have hlog2 : Real.log 2 ≤ Real.log (1 + lam / (t : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith [(one_le_div ht_pos).mpr hle.le])
    have hlam_add : lam + 1 ≤ 5 * (t : ℝ) / δi := by
      have h1_le : 1 ≤ (t : ℝ) / δi := (one_le_div hδi_pos).mpr (by linarith)
      linarith [show 4 * (t : ℝ) / δi + (t : ℝ) / δi = 5 * (t : ℝ) / δi by ring]
    have hrpow_delta :
        ((t : ℝ) / δi) ^ ((1 : ℝ) / (d : ℝ)) ≤ (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) := by
      have h1 := Real.rpow_le_rpow (by positivity) ht_ge_d (div_nonneg hd_sub_pos.le hd_pos.le)
      rw [Real.mul_rpow hlam0_pos.le (Real.rpow_pos_of_pos hδi_pos _).le,
        ← Real.rpow_mul hδi_pos.le, show -(1 : ℝ) / ((d : ℝ) - 1) * (((d : ℝ) - 1) / (d : ℝ)) =
          -((1 : ℝ) / (d : ℝ)) by field_simp [hd_sub_pos.ne', hd_pos.ne']] at h1
      have h2 : lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) * ((t : ℝ) / δi) ^ ((1 : ℝ) / (d : ℝ)) ≤
          (t : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) * (t : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
        calc lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) * ((t : ℝ) / δi) ^ ((1 : ℝ) / (d : ℝ))
            = (lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) * δi ^ (-((1 : ℝ) / (d : ℝ)))) *
                (t : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
              rw [Real.div_rpow ht_pos.le hδi_pos.le, Real.rpow_neg hδi_pos.le]; ring
          _ ≤ (t : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) * (t : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by gcongr
      have ht_split : (t : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) * (t : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
          (t : ℝ) := by
        rw [← Real.rpow_add ht_pos, show ((d : ℝ) - 1) / (d : ℝ) + (1 : ℝ) / (d : ℝ) = 1 by
          field_simp [hd_pos.ne']; ring, Real.rpow_one]
      rw [ht_split, ← le_div_iff₀' hpow_lam0_pos] at h2
      exact h2
    calc (lam + 1) ^ ((1 : ℝ) / (d : ℝ))
        ≤ (5 * ((t : ℝ) / δi)) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (by linarith) (by simpa [mul_div_assoc'] using hlam_add) (by positivity)
      _ = (5 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * ((t : ℝ) / δi) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.mul_rpow (by norm_num) (div_nonneg ht_pos.le hδi_pos.le)
      _ ≤ (4 * Real.log 2) * ((t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ))) :=
          mul_le_mul (five_rpow_inv_le_four_log_two hd) hrpow_delta (by positivity)
            (mul_nonneg (by norm_num) (Real.log_pos (by norm_num)).le)
      _ = 4 * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) * Real.log 2 := by ring
      _ ≤ 4 * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) * Real.log (1 + lam / (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)

private lemma log_map_sum_eq_log_prod {α : Type*} (l : List α) (f : α → ℝ)
    (hf : ∀ x ∈ l, 0 < f x) :
    (l.map (fun x ↦ Real.log (f x))).sum = Real.log (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have ha : 0 < f a := hf a (by simp)
    have hxs_pos : ∀ x ∈ xs, 0 < f x := fun x hx ↦ hf x (by simp [hx])
    have hprod_pos : 0 < (xs.map f).prod := by
      have hge : ∀ y ∈ xs.map f, 0 < y := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy; exact hxs_pos x hx
      generalize xs.map f = m at hge ⊢
      induction m with
      | nil => simp
      | cons b bs ihb =>
        rw [List.prod_cons]
        exact mul_pos (hge b (by simp)) (ihb fun y hy ↦ hge y (by simp [hy]))
    rw [List.map_cons, List.sum_cons, List.map_cons, List.prod_cons,
      Real.log_mul ha.ne' hprod_pos.ne', ih hxs_pos]

private lemma book_boost_invariant_bounds {V : Type*} {r t : ℕ} (ht : 2 ≤ t)
    {p δ : Fin r → ℝ} {lam0 : ℝ} (hlam0 : max 2 (6 * bookMaxL δ) ≤ lam0)
    (hlam0_le_t : lam0 ≤ (t : ℝ))
    (hp_pos : ∀ i, 0 < p i) (hδ_pos : ∀ i, 0 < δ i)
    (hδ_le : ∀ i, δ i ≤ min (p i / 4) (1 / 4))
    (a : Fin r → ℝ) (ha_ge : ∀ i, p i ≤ a i)
    (Tcur : Fin r → Finset V) (hT_le : ∀ i, (Tcur i).card ≤ t)
    (boosts : Fin r → List ℝ) (hBoost_gt : ∀ i, ∀ σ ∈ boosts i, lam0 < σ)
    (q_cur : Fin r → ℝ) (hq_le_one : ∀ i, q_cur i ≤ 1 - a i + δ i)
    (hQ_prod : ∀ i, δ i * (1 - 1 / (t : ℝ)) ^ (Tcur i).card *
      ((boosts i).map (fun σ ↦ 1 + σ / (t : ℝ))).prod ≤ q_cur i) :
    (∀ i, δ i / 4 ≤ q_cur i) ∧
    (∀ i, ((boosts i).map (fun σ ↦ Real.log (1 + σ / (t : ℝ)))).sum ≤
      3 * Real.log (1 / δ i)) ∧
    (∀ i, ((boosts i).length : ℝ) ≤ 6 * Real.log (1 / δ i) * (t : ℝ) / lam0) ∧
    (∀ i, (boosts i).length ≤ t) ∧
    ((∑ i, (boosts i).length : ℝ) ≤ (r : ℝ) * (t : ℝ)) := by
  have hlam0_ge2 : 2 ≤ lam0 := (le_max_left _ _).trans hlam0
  have hlam0_ge6L : 6 * bookMaxL δ ≤ lam0 := (le_max_right _ _).trans hlam0
  have hlam0_pos : 0 < lam0 := by linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have h1t_pos : 0 < 1 - 1 / (t : ℝ) := by
    have : (1 : ℝ) / (t : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ht)
    linarith
  have h1t_le : 1 - 1 / (t : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity]
  have hprod_ge_one : ∀ i, 1 ≤ ((boosts i).map (fun σ ↦ 1 + σ / (t : ℝ))).prod := fun i ↦ by
    have hge1 : ∀ x ∈ (boosts i).map (fun σ ↦ 1 + σ / (t : ℝ)), 1 ≤ x := by
      intro x hx
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
      have hσ_gt : lam0 < σ := hBoost_gt i σ hσ
      linarith [div_nonneg (by linarith : 0 ≤ σ) ht_pos.le]
    generalize (boosts i).map (fun σ ↦ 1 + σ / (t : ℝ)) = l at hge1 ⊢
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.prod_cons]
      exact one_le_mul_of_one_le_of_one_le (hge1 x (by simp))
        (ih (fun y hy ↦ hge1 y (by simp [hy])))
  have hq_ge : ∀ i, δ i / 4 ≤ q_cur i := fun i ↦ by
    have hpow_ge : (1 / 4 : ℝ) ≤ (1 - 1 / (t : ℝ)) ^ (Tcur i).card :=
      (one_sub_inv_pow_ge_quarter ht).trans (pow_le_pow_of_le_one h1t_pos.le h1t_le (hT_le i))
    calc δ i / 4 = δ i * (1 / 4) * 1 := by ring
      _ ≤ δ i * (1 - 1 / (t : ℝ)) ^ (Tcur i).card *
            ((boosts i).map (fun σ ↦ 1 + σ / (t : ℝ))).prod :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge (hδ_pos i).le)
            (hprod_ge_one i) zero_le_one (mul_nonneg (hδ_pos i).le (pow_nonneg h1t_pos.le _))
      _ ≤ q_cur i := hQ_prod i
  have hsum_log : ∀ i, ((boosts i).map (fun σ ↦ Real.log (1 + σ / (t : ℝ)))).sum ≤
      3 * Real.log (1 / δ i) := fun i ↦ by
    have hδi_le4 : δ i ≤ 1 / 4 := (hδ_le i).trans (min_le_right _ _)
    have hqi_le : q_cur i ≤ 5 / 4 := by
      have ha_nn : 0 ≤ a i := (hp_pos i).le.trans (ha_ge i)
      linarith [hq_le_one i]
    have hprod_le : ((boosts i).map (fun σ ↦ 1 + σ / (t : ℝ))).prod ≤ 5 / δ i := by
      have hpow_ge : (1 / 4 : ℝ) ≤ (1 - 1 / (t : ℝ)) ^ (Tcur i).card :=
        (one_sub_inv_pow_ge_quarter ht).trans (pow_le_pow_of_le_one h1t_pos.le h1t_le (hT_le i))
      have h1 : δ i * (1 / 4 : ℝ) * ((boosts i).map (fun σ ↦ 1 + σ / (t : ℝ))).prod ≤ 5 / 4 := by
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_ge (hδ_pos i).le) (zero_le_one.trans (hprod_ge_one i))
        exact hmul.trans ((hQ_prod i).trans hqi_le)
      rw [le_div_iff₀ (hδ_pos i)]; linarith
    have hlog_eq :
        ((boosts i).map (fun σ ↦ Real.log (1 + σ / (t : ℝ)))).sum =
          Real.log ((boosts i).map (fun σ ↦ 1 + σ / (t : ℝ))).prod :=
      log_map_sum_eq_log_prod (boosts i) (fun σ ↦ 1 + σ / (t : ℝ)) fun σ hσ ↦
        add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (by linarith [hBoost_gt i σ hσ]) ht_pos.le)
    rw [hlog_eq]
    have hlog_le :
        Real.log ((boosts i).map (fun σ ↦ 1 + σ / (t : ℝ))).prod ≤ Real.log (5 / δ i) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (hprod_ge_one i)) hprod_le
    have hLi_ge : Real.log 4 ≤ Real.log (1 / δ i) :=
      Real.log_le_log (by norm_num) ((le_div_iff₀ (hδ_pos i)).mpr (by linarith))
    have hlog5 : Real.log 5 ≤ 2 * Real.log (1 / δ i) := by
      have h5_16 : Real.log 5 ≤ Real.log ((4 : ℝ) ^ 2) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Nat.cast_ofNat] at h5_16; linarith
    have hsplit : Real.log (5 / δ i) = Real.log 5 + Real.log (1 / δ i) := by
      rw [div_eq_mul_one_div, Real.log_mul (by norm_num) (one_div_pos.mpr (hδ_pos i)).ne']
    linarith
  have hlen_log : ∀ i, ((boosts i).length : ℝ) ≤ 6 * Real.log (1 / δ i) * (t : ℝ) / lam0 := by
    intro i
    have hterm_ge : ∀ x ∈ (boosts i).map (fun σ ↦ Real.log (1 + σ / (t : ℝ))),
        lam0 / (2 * (t : ℝ)) ≤ x := by
      intro x hx
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hx
      have hσ_gt : lam0 < σ := hBoost_gt i σ hσ
      by_cases hσt : σ ≤ (t : ℝ)
      · have h1 := log_one_add_ge_half_of_le_one (div_nonneg (by linarith) ht_pos.le)
          ((div_le_one ht_pos).mpr hσt)
        rw [div_div, mul_comm (t : ℝ) 2] at h1
        exact (div_le_div_of_nonneg_right hσ_gt.le (by positivity)).trans h1
      · push Not at hσt
        have h1 : Real.log 2 ≤ Real.log (1 + σ / (t : ℝ)) :=
          Real.log_le_log (by norm_num) (by linarith [(one_le_div ht_pos).mpr hσt.le])
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.le_log_one_add_of_nonneg (x := (1 : ℝ)) zero_le_one
          norm_num at h; linarith
        have h2 : lam0 / (2 * (t : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        exact h2.trans (hlog2.trans h1)
    have hsum_ge : ((boosts i).length : ℝ) * (lam0 / (2 * (t : ℝ))) ≤
        ((boosts i).map (fun σ ↦ Real.log (1 + σ / (t : ℝ)))).sum := by
      simpa [nsmul_eq_mul] using
        List.length_nsmul_le_sum ((boosts i).map (fun σ ↦ Real.log (1 + σ / (t : ℝ))))
          (lam0 / (2 * (t : ℝ))) hterm_ge
    have h1 := hsum_ge.trans (hsum_log i)
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hlam0_pos]; linarith
  have hlen_le : ∀ i, (boosts i).length ≤ t := fun i ↦ by
    have h1 : ((boosts i).length : ℝ) * lam0 ≤ 6 * bookMaxL δ * (t : ℝ) := by
      have h := (le_div_iff₀ hlam0_pos).mp (hlen_log i)
      have hleL : 6 * Real.log (1 / δ i) * (t : ℝ) ≤ 6 * bookMaxL δ * (t : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_bookMaxL δ i) (by norm_num))
          ht_pos.le
      exact h.trans hleL
    have h2 : ((boosts i).length : ℝ) * lam0 ≤ lam0 * (t : ℝ) :=
      h1.trans (mul_le_mul_of_nonneg_right hlam0_ge6L ht_pos.le)
    exact_mod_cast (le_of_mul_le_mul_right (by linarith) hlam0_pos :
      ((boosts i).length : ℝ) ≤ (t : ℝ))
  have hsum_len : (∑ i, (boosts i).length : ℝ) ≤ (r : ℝ) * (t : ℝ) := by
    calc (∑ i, (boosts i).length : ℝ)
        ≤ ∑ _i : Fin r, (t : ℝ) := Finset.sum_le_sum fun i _ ↦ by exact_mod_cast hlen_le i
      _ = (r : ℝ) * (t : ℝ) := by simp
  exact ⟨hq_ge, hsum_log, hlen_log, hlen_le, hsum_len⟩

private lemma book_page_lower_bound {V : Type*} {r t : ℕ}
    {p δ : Fin r → ℝ} (hp_pos : ∀ i, 0 < p i) (hp_le_one : ∀ i, p i ≤ 1)
    (hδ_pos : ∀ i, 0 < δ i) (hδ_le : ∀ i, δ i ≤ min (p i / 4) (1 / 4))
    (m : Fin r → ℕ) (Y Ycur Tcur : Fin r → Finset V) (hT_le : ∀ i, (Tcur i).card ≤ t)
    (boosts : Fin r → List ℝ) (hB_len : ∀ i, (boosts i).length ≤ t) {lam0 : ℝ}
    (hB_log_bound : ∀ i, ((boosts i).length : ℝ) ≤ 6 * Real.log (1 / δ i) * (t : ℝ) / lam0)
    (hY_prod : ∀ i,
      (p i - 3 * δ i / 4) ^ ((Tcur i).card + (boosts i).length) * ((Y i).card : ℝ) ≤
        ((Ycur i).card : ℝ))
    (hY_card : ∀ i,
      (p i) ^ (-(t : ℤ)) * Real.exp (bookPi (p i) (δ i) lam0 * (t : ℝ)) * (m i : ℝ) ≤
        ((Y i).card : ℝ)) :
    ∀ i, m i ≤ (Ycur i).card := fun i ↦ by
  have hδi_le_p : δ i ≤ p i / 4 := (hδ_le i).trans (min_le_left _ _)
  let ξ : ℝ := 3 * δ i / (4 * p i)
  have hξ_pos : 0 < ξ := by positivity [hδ_pos i, hp_pos i]
  have hξ_le : ξ ≤ 3 / 16 := by
    dsimp only [ξ]; rw [div_le_iff₀ (mul_pos (by norm_num) (hp_pos i))]; linarith
  have h1ξ_pos : 0 < 1 - ξ := by linarith
  have hsplit : p i - 3 * δ i / 4 = p i * (1 - ξ) := by
    dsimp only [ξ]; field_simp [(hp_pos i).ne']
  have hsum_le_2t : (Tcur i).card + (boosts i).length ≤ 2 * t := by
    have := hT_le i; have := hB_len i; omega
  have hξ_pow :
      Real.exp (-(3 * δ i / p i * (t : ℝ))) ≤ (1 - ξ) ^ ((Tcur i).card + (boosts i).length) := by
    have hlog := log_one_sub_ge_neg_two_mul hξ_pos.le (by linarith)
    have hexp : Real.exp (-(3 * δ i / p i * (t : ℝ))) ≤ (1 - ξ) ^ (2 * t) := by
      have hid : -(3 * δ i / p i * (t : ℝ)) = ((2 * t : ℕ) : ℝ) * (-(2 * ξ)) := by
        push_cast [ξ]; ring
      rw [hid, Real.exp_nat_mul]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ (2 * t)
      rw [← Real.exp_log h1ξ_pos]
      exact Real.exp_le_exp.mpr hlog
    exact hexp.trans (pow_le_pow_of_le_one h1ξ_pos.le (by linarith) hsum_le_2t)
  have hp_pow :
      (p i) ^ (t : ℤ) * Real.exp (-(6 * Real.log (1 / δ i) * Real.log (1 / p i) / lam0 * (t : ℝ))) ≤
        (p i) ^ ((Tcur i).card + (boosts i).length) := by
    have hlogp_le : Real.log (p i) ≤ 0 := Real.log_nonpos (hp_pos i).le (hp_le_one i)
    have hsum_le : ((Tcur i).card : ℝ) + ((boosts i).length : ℝ) ≤
        (t : ℝ) + 6 * Real.log (1 / δ i) * (t : ℝ) / lam0 :=
      add_le_add (by exact_mod_cast hT_le i) (hB_log_bound i)
    have hlog_inv : -Real.log (p i) = Real.log (1 / p i) := by rw [one_div, Real.log_inv]
    have hLHS :
        (p i) ^ (t : ℤ) *
            Real.exp (-(6 * Real.log (1 / δ i) * Real.log (1 / p i) / lam0 * (t : ℝ))) =
          Real.exp (((t : ℝ) + 6 * Real.log (1 / δ i) * (t : ℝ) / lam0) * Real.log (p i)) := by
      rw [zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos (hp_pos i), mul_comm (Real.log _),
        ← Real.exp_add]
      congr 1; rw [← hlog_inv]; ring
    have hRHS :
        (p i) ^ ((Tcur i).card + (boosts i).length) =
          Real.exp ((((Tcur i).card : ℝ) + ((boosts i).length : ℝ)) * Real.log (p i)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (hp_pos i), mul_comm, Nat.cast_add]
    rw [hLHS, hRHS]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hsum_le hlogp_le)
  have hcomb :
      (p i) ^ (t : ℤ) * Real.exp (-(bookPi (p i) (δ i) lam0 * (t : ℝ))) ≤
        (p i - 3 * δ i / 4) ^ ((Tcur i).card + (boosts i).length) := by
    rw [hsplit, mul_pow]
    have hid :
        Real.exp (-(bookPi (p i) (δ i) lam0 * (t : ℝ))) =
          Real.exp (-(6 * Real.log (1 / δ i) * Real.log (1 / p i) / lam0 * (t : ℝ))) *
            Real.exp (-(3 * δ i / p i * (t : ℝ))) := by
      rw [← Real.exp_add, bookPi_def]; congr 1; ring
    rw [hid, ← mul_assoc]
    exact mul_le_mul hp_pow hξ_pow (Real.exp_pos _).le (pow_nonneg (hp_pos i).le _)
  have hcast : (m i : ℝ) ≤ ((Ycur i).card : ℝ) := by
    have hsub_nn : 0 ≤ p i - 3 * δ i / 4 := by linarith [hp_pos i]
    calc (m i : ℝ)
        = ((p i) ^ (t : ℤ) * Real.exp (-(bookPi (p i) (δ i) lam0 * (t : ℝ)))) *
            ((p i) ^ (-(t : ℤ)) * Real.exp (bookPi (p i) (δ i) lam0 * (t : ℝ)) * (m i : ℝ)) := by
          have h1 : (p i) ^ (t : ℤ) * (p i) ^ (-(t : ℤ)) = 1 := by
            rw [← zpow_add₀ (hp_pos i).ne', add_neg_cancel, zpow_zero]
          have h2 : Real.exp (-(bookPi (p i) (δ i) lam0 * (t : ℝ))) *
              Real.exp (bookPi (p i) (δ i) lam0 * (t : ℝ)) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc (m i : ℝ) = 1 * 1 * (m i : ℝ) := by ring
            _ = ((p i) ^ (t : ℤ) * (p i) ^ (-(t : ℤ))) *
                (Real.exp (-(bookPi (p i) (δ i) lam0 * (t : ℝ))) *
                  Real.exp (bookPi (p i) (δ i) lam0 * (t : ℝ))) * (m i : ℝ) := by rw [h1, h2]
            _ = _ := by ring
      _ ≤ (p i - 3 * δ i / 4) ^ ((Tcur i).card + (boosts i).length) * ((Y i).card : ℝ) :=
          mul_le_mul hcomb (hY_card i)
            (mul_nonneg (mul_nonneg (zpow_nonneg (hp_pos i).le _) (Real.exp_pos _).le)
              (Nat.cast_nonneg _))
            (pow_nonneg hsub_nn _)
      _ ≤ ((Ycur i).card : ℝ) := hY_prod i
  exact_mod_cast hcast

private noncomputable def bookEps0 (C₀ : ℝ) (r d : ℕ) (lam0 : ℝ) : ℝ :=
  SimpleGraph.yangMaoBeta r / (r : ℝ) *
    Real.exp (-(yangMaoC C₀ r d * (lam0 + 1) ^ ((1 : ℝ) / (d : ℝ))))

private lemma bookEps0_pos (C₀ : ℝ) {r d : ℕ} (hr : 2 ≤ r) {lam0 : ℝ} :
    0 < bookEps0 C₀ r d lam0 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  exact mul_pos (div_pos (SimpleGraph.yangMaoBeta_pos (by omega)) hr_pos) (Real.exp_pos _)

private lemma bookEps0_ge_exp {C₀ : ℝ} (hC₀ : 0 < C₀) {r d : ℕ} (hr : 2 ≤ r) (hd : 3 ≤ d)
    {lam0 : ℝ} (hlam0 : 2 ≤ lam0) :
    Real.exp (-(bookRho r + 2 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ)))) ≤
      bookEps0 C₀ r d lam0 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hβ_pos : 0 < SimpleGraph.yangMaoBeta r := SimpleGraph.yangMaoBeta_pos (by omega)
  have hC_pos : 0 < yangMaoC C₀ r d := yangMaoC_pos hC₀ (by omega) (by omega)
  have hlam0_pos : 0 < lam0 := by linarith
  have hlam1 : (lam0 + 1) ^ ((1 : ℝ) / (d : ℝ)) ≤ 2 * lam0 ^ ((1 : ℝ) / (d : ℝ)) := by
    have hexp_le1 : (1 : ℝ) / (d : ℝ) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (d : ℝ))).mpr (by exact_mod_cast (by omega : 1 ≤ d))
    calc (lam0 + 1) ^ ((1 : ℝ) / (d : ℝ))
        ≤ (2 * lam0) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
      _ = (2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * lam0 ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.mul_rpow (by norm_num) hlam0_pos.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * lam0 ^ ((1 : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le1)
            (Real.rpow_nonneg hlam0_pos.le _)
      _ = 2 * lam0 ^ ((1 : ℝ) / (d : ℝ)) := by simp
  have hrho : Real.exp (-(bookRho r)) = SimpleGraph.yangMaoBeta r / (r : ℝ) := by
    rw [bookRho_def, Real.exp_neg, Real.exp_log (div_pos hr_pos hβ_pos), inv_div]
  rw [neg_add, Real.exp_add, hrho]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (div_pos hβ_pos hr_pos).le
  linarith [mul_le_mul_of_nonneg_left hlam1 hC_pos.le]

private lemma book_reservoir_lower_bound {C₀ : ℝ} (hC₀ : 0 < C₀) {V : Type*} {r d t : ℕ}
    (hr : 2 ≤ r) (hd : 3 ≤ d) {lam0 L : ℝ} (hlam0 : 2 ≤ lam0) (X : Finset V)
    (hX_card : 2 * (r : ℝ) * (t : ℝ) * Real.exp ((r : ℝ) * (t : ℝ) * bookXi C₀ r d lam0 L) ≤
      (X.card : ℝ))
    (nSteps : ℕ) (hnSteps : nSteps ≤ 2 * r * t) (boostSum P E : ℝ) (hP_pos : 0 < P)
    (hboostSum : boostSum ≤ 12 * (r : ℝ) * L * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)))
    (hP_lb : bookEps0 C₀ r d lam0 ^ nSteps * Real.exp (-(yangMaoC C₀ r d * boostSum)) ≤ P)
    (hE_le : E ≤ (r : ℝ) * (t : ℝ)) :
    (r : ℝ) * (t : ℝ) ≤ P * (X.card : ℝ) - E := by
  have hC_pos : 0 < yangMaoC C₀ r d := yangMaoC_pos hC₀ (by omega) (by omega)
  have hlam0_pos : 0 < lam0 := by linarith
  have hinner_nn : 0 ≤ bookRho r + 2 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ)) := by
    have := (bookRho_pos (by omega : 1 ≤ r)).le; positivity
  have hpow :
      Real.exp (-((2 * (r : ℝ) * (t : ℝ)) *
        (bookRho r + 2 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ))))) ≤
          bookEps0 C₀ r d lam0 ^ nSteps := by
    have h1 : Real.exp (-(nSteps : ℝ) *
        (bookRho r + 2 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ)))) ≤
          bookEps0 C₀ r d lam0 ^ nSteps := by
      have hid : -(nSteps : ℝ) * (bookRho r + 2 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ))) =
          (nSteps : ℝ) *
            (-(bookRho r + 2 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ)))) := by ring
      rw [hid, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (bookEps0_ge_exp hC₀ hr hd hlam0) nSteps
    have h2 :
        Real.exp (-((2 * (r : ℝ) * (t : ℝ)) *
          (bookRho r + 2 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ))))) ≤
            Real.exp (-(nSteps : ℝ) *
              (bookRho r + 2 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ)))) := by
      refine Real.exp_le_exp.mpr ?_
      have hn_le : (nSteps : ℝ) ≤ 2 * (r : ℝ) * (t : ℝ) := by exact_mod_cast hnSteps
      nlinarith
    exact h2.trans h1
  have hboost_exp :
      Real.exp (-((r : ℝ) * (t : ℝ) *
        (12 * yangMaoC C₀ r d * L / lam0 ^ (((d : ℝ) - 1) / (d : ℝ))))) ≤
        Real.exp (-(yangMaoC C₀ r d * boostSum)) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hboostSum hC_pos.le
    linarith [show yangMaoC C₀ r d * (12 * (r : ℝ) * L * (t : ℝ) /
        lam0 ^ (((d : ℝ) - 1) / (d : ℝ))) =
      (r : ℝ) * (t : ℝ) * (12 * yangMaoC C₀ r d * L / lam0 ^ (((d : ℝ) - 1) / (d : ℝ))) by ring]
  have hP_exp : Real.exp (-((r : ℝ) * (t : ℝ) * bookXi C₀ r d lam0 L)) ≤ P := by
    have hprod :
        Real.exp (-((r : ℝ) * (t : ℝ) * bookXi C₀ r d lam0 L)) =
          Real.exp (-((2 * (r : ℝ) * (t : ℝ)) *
            (bookRho r + 2 * yangMaoC C₀ r d * lam0 ^ ((1 : ℝ) / (d : ℝ))))) *
            Real.exp (-((r : ℝ) * (t : ℝ) *
              (12 * yangMaoC C₀ r d * L / lam0 ^ (((d : ℝ) - 1) / (d : ℝ))))) := by
      rw [← Real.exp_add, bookXi_def]; congr 1; ring
    rw [hprod]
    exact (mul_le_mul hpow hboost_exp (Real.exp_pos _).le
      (pow_nonneg (bookEps0_pos C₀ hr).le _)).trans hP_lb
  have hPX : 2 * (r : ℝ) * (t : ℝ) ≤ P * (X.card : ℝ) := by
    calc 2 * (r : ℝ) * (t : ℝ)
        = Real.exp (-((r : ℝ) * (t : ℝ) * bookXi C₀ r d lam0 L)) *
            (2 * (r : ℝ) * (t : ℝ) * Real.exp ((r : ℝ) * (t : ℝ) * bookXi C₀ r d lam0 L)) := by
          calc 2 * (r : ℝ) * (t : ℝ)
              = (Real.exp (-((r : ℝ) * (t : ℝ) * bookXi C₀ r d lam0 L)) *
                  Real.exp ((r : ℝ) * (t : ℝ) * bookXi C₀ r d lam0 L)) *
                  (2 * (r : ℝ) * (t : ℝ)) := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
            _ = _ := by ring
      _ ≤ P * (X.card : ℝ) := mul_le_mul hP_exp hX_card (by positivity) hP_pos.le
  linarith

private lemma book_boost_sum_rpow_le {r d t : ℕ} (hd : 3 ≤ d)
    {lam0 : ℝ} (hlam0_ge2 : 2 ≤ lam0) (hlam0_le_t : lam0 ≤ (t : ℝ))
    {δ : Fin r → ℝ} (hδ_pos : ∀ i, 0 < δ i) (hδ_le4 : ∀ i, δ i ≤ 1 / 4)
    (ht_ge : ∀ i, lam0 * (δ i) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤ (t : ℝ))
    (boosts : Fin r → List ℝ) (hBgt : ∀ i, ∀ σ ∈ boosts i, lam0 < σ ∧ σ ≤ 4 * (t : ℝ) / δ i)
    (hsum_log : ∀ i, ((boosts i).map (fun σ ↦ Real.log (1 + σ / (t : ℝ)))).sum ≤
      3 * Real.log (1 / δ i)) :
    ∑ i, ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum ≤
      12 * (r : ℝ) * bookMaxL δ * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) := by
  have hlam0_pos : 0 < lam0 := by linarith
  have hpow_lam0_pos : 0 < lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) := Real.rpow_pos_of_pos hlam0_pos _
  have hterm : ∀ i,
      ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum ≤
        4 * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) * (3 * Real.log (1 / δ i)) := fun i ↦ by
    have hcoeff_nn : 0 ≤ 4 * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) := by positivity
    have hlist :
        ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum ≤
          ((boosts i).map (fun σ ↦ 4 * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) *
            Real.log (1 + σ / (t : ℝ)))).sum := by
      refine List.Forall₂.sum_le_sum ?_
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro σ hσ
      exact boost_threshold_ratio_bound hd hlam0_ge2 hlam0_le_t (hδ_pos i) (hδ_le4 i)
        (hBgt i σ hσ).1 (hBgt i σ hσ).2 (ht_ge i)
    rw [List.sum_map_mul_left] at hlist
    exact hlist.trans (mul_le_mul_of_nonneg_left (hsum_log i) hcoeff_nn)
  have hL : ∀ i, 4 * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) * (3 * Real.log (1 / δ i)) ≤
      12 * bookMaxL δ * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) := fun i ↦ by
    rw [show 4 * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) * (3 * Real.log (1 / δ i)) =
      12 * Real.log (1 / δ i) * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) by ring]
    refine div_le_div_of_nonneg_right ?_ hpow_lam0_pos.le
    have hlog := le_bookMaxL δ i
    have ht_nn : 0 ≤ (t : ℝ) := by positivity
    nlinarith
  calc ∑ i, ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum
      ≤ ∑ _i : Fin r, (12 * bookMaxL δ * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ))) :=
        Finset.sum_le_sum fun i _ ↦ (hterm i).trans (hL i)
    _ = 12 * (r : ℝ) * bookMaxL δ * (t : ℝ) / lam0 ^ (((d : ℝ) - 1) / (d : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma isColorBook_insert_of_subset {V κ : Type*} [DecidableEq V] [DecidableEq κ]
    {C : SimpleGraph.TopEdgeLabeling V κ} {i : κ} {T P Q Q' : Finset V} {x : V}
    (hBP : C.IsColorBook i T P) (hBQ : C.IsColorBook i T Q) (hxP : x ∈ P)
    (hQ' : Q' ⊆ C.colorNeighborsOn i x Q) :
    C.IsColorBook i (insert x T) Q' := by
  have hQ'Q : Q' ⊆ Q := hQ'.trans (C.colorNeighborsOn_subset i x Q)
  refine ⟨Finset.disjoint_insert_left.mpr
    ⟨fun hxQ' ↦ C.not_mem_colorNeighborsOn_self i x Q (hQ' hxQ'), hBQ.1.mono_right hQ'Q⟩, ?_, ?_⟩
  · rw [Finset.coe_insert]
    refine hBP.2.1.insert fun z hz _ ↦ ?_
    obtain ⟨hne, hget⟩ := hBP.2.2 z hz x hxP
    exact (SimpleGraph.TopEdgeLabeling.labelGraph_adj x z).mpr
      ⟨hne.symm, (SimpleGraph.EdgeLabeling.get_comm z x hne.symm).trans hget⟩
  · intro z hz y hy
    rcases Finset.mem_insert.mp hz with rfl | hzT
    · exact (SimpleGraph.TopEdgeLabeling.mem_colorNeighborsOn.mp (hQ' hy)).2
    · exact hBQ.2.2 z hzT y (hQ'Q hy)

private lemma book_loop
    (hYM : SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis)
    {V : Type*} [DecidableEq V] {r d t : ℕ}
    (hr : 2 ≤ r) (hd : 3 ≤ d) (ht : 2 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling V (Fin r)) (m : Fin r → ℕ)
    (p δ : Fin r → ℝ) {lam0 : ℝ}
    (hlam0_ge : max 2 (6 * bookMaxL δ) ≤ lam0) (hlam0_le_t : lam0 ≤ (t : ℝ))
    (hp_pos : ∀ i, 0 < p i) (hp_le_one : ∀ i, p i ≤ 1)
    (hδ_pos : ∀ i, 0 < δ i) (hδ_le : ∀ i, δ i ≤ min (p i / 4) (1 / 4))
    (ht_ge : ∀ i, lam0 * (δ i) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤ (t : ℝ))
    (X : Finset V) (Y : Fin r → Finset V) (a : Fin r → ℝ) (ha_ge : ∀ i, p i ≤ a i)
    (hY_card : ∀ i,
      (p i) ^ (-(t : ℤ)) * Real.exp (bookPi (p i) (δ i) lam0 * (t : ℝ)) * (m i : ℝ) ≤
        ((Y i).card : ℝ))
    (hX_card :
      2 * (r : ℝ) * (t : ℝ) *
        Real.exp ((r : ℝ) * (t : ℝ) * bookXi (yangMaoConst hYM) r d lam0 (bookMaxL δ)) ≤
        (X.card : ℝ)) :
    ∀ (K : ℕ) (Xcur : Finset V) (Ycur Tcur : Fin r → Finset V)
      (boosts : Fin r → List ℝ) (P E : ℝ),
      Xcur ⊆ X → Xcur.Nonempty →
      (∀ i, Ycur i ⊆ Y i) → (∀ i, (Ycur i).Nonempty) → (∀ i, Tcur i ⊆ X) →
      (∀ i, C.IsColorBook i (Tcur i) Xcur) → (∀ i, C.IsColorBook i (Tcur i) (Ycur i)) →
      (∀ i, (Tcur i).card ≤ t) →
      (∀ i, ∀ σ ∈ boosts i, lam0 < σ ∧ σ ≤ 4 * (t : ℝ) / δ i) →
      (∀ i, δ i * (1 - 1 / (t : ℝ)) ^ (Tcur i).card *
        ((boosts i).map (fun σ ↦ 1 + σ / (t : ℝ))).prod ≤
          C.minColorDensity i Xcur (Ycur i) - a i + δ i) →
      (∀ i, (p i - 3 * δ i / 4) ^ ((Tcur i).card + (boosts i).length) * ((Y i).card : ℝ) ≤
        ((Ycur i).card : ℝ)) →
      0 < P → P ≤ 1 → 0 ≤ E → E ≤ (∑ i, (Tcur i).card : ℝ) →
      P * (X.card : ℝ) - E ≤ (Xcur.card : ℝ) →
      bookEps0 (yangMaoConst hYM) r d lam0 ^ (∑ i, (Tcur i).card + ∑ i, (boosts i).length) *
        Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
          ∑ i, ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum)) ≤ P →
      (∑ i, (Tcur i).card) + (∑ i, (boosts i).length) + K = 2 * r * t →
      ∃ (i : Fin r) (T P' : Finset V),
        T ⊆ X ∧ T.card = t ∧ P' ⊆ Y i \ T ∧ P'.card = m i ∧ C.IsColorBook i T P' := by
  intro K
  induction K with
  | zero =>
    intro Xcur Ycur Tcur boosts P E
      _hXsub _hXne hYsub _hYne hTsub _hBX hBY hTle hBgt hQprod hYprod
      _hPpos _hPle _hEnn _hEle _hXrec _hPlb hK
    let q_cur : Fin r → ℝ := fun i ↦ C.minColorDensity i Xcur (Ycur i) - a i + δ i
    have hq_le_one : ∀ i, q_cur i ≤ 1 - a i + δ i := fun i ↦ by
      have := C.minColorDensity_le_one i Xcur (Ycur i); dsimp only [q_cur]; linarith
    obtain ⟨-, -, hB_log_bound, hB_len, _⟩ :=
      book_boost_invariant_bounds ht hlam0_ge hlam0_le_t hp_pos hδ_pos hδ_le a ha_ge
        Tcur hTle boosts (fun i σ hσ ↦ (hBgt i σ hσ).1) q_cur hq_le_one hQprod
    by_cases hdone : ∃ i, (Tcur i).card = t
    · obtain ⟨i, hi⟩ := hdone
      have hm_le := book_page_lower_bound hp_pos hp_le_one hδ_pos hδ_le
        m Y Ycur Tcur hTle boosts hB_len hB_log_bound hYprod hY_card i
      obtain ⟨P', hP'sub, hP'card⟩ := Finset.exists_subset_card_eq hm_le
      exact ⟨i, Tcur i, P', hTsub i, hi, fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨hYsub i (hP'sub hv), Finset.disjoint_right.mp (hBY i).1 (hP'sub hv)⟩,
        hP'card, (hBY i).mono_right hP'sub⟩
    · exfalso
      push Not at hdone
      have hTlt : ∑ i, (Tcur i).card < r * t := by
        calc ∑ i, (Tcur i).card
            ≤ ∑ _i : Fin r, (t - 1) :=
              Finset.sum_le_sum fun i _ ↦ Nat.le_pred_of_lt (lt_of_le_of_ne (hTle i) (hdone i))
          _ = r * (t - 1) := by simp
          _ < r * t := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hBsum_le : ∑ i, (boosts i).length ≤ r * t := by
        calc ∑ i, (boosts i).length ≤ ∑ _i : Fin r, t := Finset.sum_le_sum fun i _ ↦ hB_len i
          _ = r * t := by simp
      have h2rt : 2 * r * t = r * t + r * t := by ring
      omega
  | succ K' ih =>
    intro Xcur Ycur Tcur boosts P E
      hXsub hXne hYsub hYne hTsub hBX hBY hTle hBgt hQprod hYprod
      hPpos hPle hEnn hEle hXrec hPlb hK
    have hlam0_ge2 : 2 ≤ lam0 := (le_max_left _ _).trans hlam0_ge
    have hlam0_pos : 0 < lam0 := by linarith
    let q_cur : Fin r → ℝ := fun i ↦ C.minColorDensity i Xcur (Ycur i) - a i + δ i
    have hq_le_one : ∀ i, q_cur i ≤ 1 - a i + δ i := fun i ↦ by
      have := C.minColorDensity_le_one i Xcur (Ycur i); dsimp only [q_cur]; linarith
    obtain ⟨hq_ge, hsum_log, hB_log_bound, hB_len, hB_sum_len⟩ :=
      book_boost_invariant_bounds ht hlam0_ge hlam0_le_t hp_pos hδ_pos hδ_le a ha_ge
        Tcur hTle boosts (fun i σ hσ ↦ (hBgt i σ hσ).1) q_cur hq_le_one hQprod
    by_cases hdone : ∃ i, (Tcur i).card = t
    · obtain ⟨i, hi⟩ := hdone
      have hm_le := book_page_lower_bound hp_pos hp_le_one hδ_pos hδ_le m Y Ycur Tcur
        hTle boosts hB_len hB_log_bound hYprod hY_card i
      obtain ⟨P', hP'sub, hP'card⟩ := Finset.exists_subset_card_eq hm_le
      refine ⟨i, Tcur i, P', hTsub i, hi, ?_, hP'card, (hBY i).mono_right hP'sub⟩
      exact fun v hv ↦ Finset.mem_sdiff.mpr
        ⟨hYsub i (hP'sub hv), Finset.disjoint_right.mp (hBY i).1 (hP'sub hv)⟩
    · push Not at hdone
      have hTlt : ∀ i, (Tcur i).card < t := fun i ↦ lt_of_le_of_ne (hTle i) (hdone i)
      have hTsum_lt : ∑ i, (Tcur i).card < r * t := by
        calc ∑ i, (Tcur i).card
            ≤ ∑ _i : Fin r, (t - 1) := Finset.sum_le_sum fun i _ ↦ by have := hTlt i; omega
          _ = r * (t - 1) := by simp
          _ < r * t := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hBsum_le : ∑ i, (boosts i).length ≤ r * t := by
        have : ((∑ i, (boosts i).length : ℕ) : ℝ) ≤ ((r * t : ℕ) : ℝ) := by
          simpa using hB_sum_len
        exact_mod_cast this
      have hp_sub_le : ∀ i, p i - 3 * δ i / 4 ≤ C.minColorDensity i Xcur (Ycur i) := fun i ↦ by
        have := hq_ge i; have := ha_ge i; dsimp only [q_cur] at *; linarith
      have hcur_pos : ∀ i, 0 < C.minColorDensity i Xcur (Ycur i) := fun i ↦ by
        have hδp : δ i ≤ p i / 4 := (hδ_le i).trans (min_le_left _ _)
        linarith [hp_sub_le i, hp_pos i]
      let α : Fin r → ℝ := fun i ↦ q_cur i / (t : ℝ)
      have hα_pos : ∀ i, 0 < α i := fun i ↦
        div_pos (lt_of_lt_of_le (div_pos (hδ_pos i) (by norm_num)) (hq_ge i)) (by positivity)
      obtain ⟨x, ℓ, lam, X', Y', hxX, hlam_ge1, hX'sub, hX'ne, hY'sub, hY'ne,
        hret, hgain, hY'card, hloss⟩ :=
        yangMaoConst_spec hYM hr hd C Xcur Ycur α hXne hYne hcur_pos hα_pos
      have hC0_pos : 0 < yangMaoConst hYM := yangMaoConst_pos hYM
      have hret' :
          SimpleGraph.yangMaoBeta r *
              Real.exp (-(yangMaoC (yangMaoConst hYM) r d * (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) *
            (Xcur.card : ℝ) ≤ (X'.card : ℝ) := by
        simpa only [yangMaoC_def, mul_assoc] using hret
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have hC_pos : 0 < yangMaoC (yangMaoConst hYM) r d :=
        yangMaoC_pos hC0_pos (by omega) (by omega)
      by_cases hlam : lam ≤ lam0
      · have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
        obtain ⟨j, hj⟩ := C.exists_color_card_colorNeighborsOn_ge x X'
        let Xnew : Finset V := C.colorNeighborsOn j x X'
        let Ynew : Fin r → Finset V := Function.update Ycur j (Y' j)
        let Tnew : Fin r → Finset V := Function.update Tcur j (insert x (Tcur j))
        let a_s : ℝ :=
          SimpleGraph.yangMaoBeta r / (r : ℝ) *
            Real.exp (-(yangMaoC (yangMaoConst hYM) r d * (lam + 1) ^ ((1 : ℝ) / (d : ℝ))))
        have has_pos : 0 < a_s :=
          mul_pos (div_pos (SimpleGraph.yangMaoBeta_pos (by omega)) hr_pos) (Real.exp_pos _)
        have has_le_one : a_s ≤ 1 := by
          have hdiv : SimpleGraph.yangMaoBeta r / (r : ℝ) ≤ 1 :=
            (div_le_one hr_pos).mpr ((SimpleGraph.yangMaoBeta_lt_one (by omega)).le.trans
              (by exact_mod_cast (by omega : 1 ≤ r)))
          have hexp :
              Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
                (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hC_pos.le
              (Real.rpow_nonneg (by linarith) _)))
          exact (mul_le_mul hdiv hexp (Real.exp_pos _).le zero_le_one).trans (by norm_num)
        have has_ge_eps : bookEps0 (yangMaoConst hYM) r d lam0 ≤ a_s := by
          dsimp only [bookEps0, a_s]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (neg_le_neg (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith)
              (by linarith) (by positivity)) hC_pos.le)))
            (div_nonneg (SimpleGraph.yangMaoBeta_pos (by omega)).le hr_pos.le)
        have hXnew_step : a_s * (Xcur.card : ℝ) - 1 ≤ (Xnew.card : ℝ) := by
          have h1 : ((X'.card : ℝ) - 1) / (r : ℝ) ≤ (Xnew.card : ℝ) := by
            have her : (X'.card : ℝ) - 1 ≤ ((X'.erase x).card : ℝ) := by
              by_cases hx' : x ∈ X'
              · rw [Finset.card_erase_of_mem hx', Nat.cast_sub hX'ne.card_pos, Nat.cast_one]
              · rw [Finset.erase_eq_of_notMem hx']; linarith
            exact (div_le_div_of_nonneg_right her hr_pos.le).trans
              (by simpa [Fintype.card_fin] using hj)
          have h2 : a_s * (Xcur.card : ℝ) - 1 / (r : ℝ) ≤ ((X'.card : ℝ) - 1) / (r : ℝ) := by
            rw [show a_s * (Xcur.card : ℝ) = (SimpleGraph.yangMaoBeta r *
              Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
                (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) *
              (Xcur.card : ℝ)) / (r : ℝ) by dsimp only [a_s]; ring, sub_div]
            exact sub_le_sub_right (div_le_div_of_nonneg_right hret' hr_pos.le) _
          linarith [(div_le_one hr_pos).mpr (by exact_mod_cast (by omega : 1 ≤ r) : (1 : ℝ) ≤ r)]
        let Pnew : ℝ := a_s * P
        let Enew : ℝ := a_s * E + 1
        have hx_not_T : ∀ i, x ∉ Tcur i := fun i hxT ↦ Finset.disjoint_left.mp (hBX i).1 hxT hxX
        have hTnew_sum : ∑ i, (Tnew i).card = (∑ i, (Tcur i).card) + 1 := by
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (Tnew i).card) (Finset.mem_univ j),
            ← Finset.add_sum_erase Finset.univ (fun i ↦ (Tcur i).card) (Finset.mem_univ j)]
          have hj_card : (Tnew j).card = (Tcur j).card + 1 := by
            simp only [Tnew, Function.update_self]
            exact Finset.card_insert_of_notMem (hx_not_T j)
          have her : ∑ i ∈ Finset.univ.erase j, (Tnew i).card =
              ∑ i ∈ Finset.univ.erase j, (Tcur i).card :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp only [Tnew, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hj_card, her]; omega
        have hPnew_pos : 0 < Pnew := mul_pos has_pos hPpos
        have hPnew_le : Pnew ≤ 1 :=
          (mul_le_mul has_le_one hPle hPpos.le zero_le_one).trans (by norm_num)
        have hEnew_le : Enew ≤ (∑ i, (Tnew i).card : ℝ) := by
          have h1 : a_s * E ≤ E := mul_le_of_le_one_left hEnn has_le_one
          have h2 : (∑ i, (Tnew i).card : ℝ) = (∑ i, (Tcur i).card : ℝ) + 1 := by
            exact_mod_cast hTnew_sum
          linarith
        have hXnew_rec : Pnew * (X.card : ℝ) - Enew ≤ (Xnew.card : ℝ) :=
          (calc Pnew * (X.card : ℝ) - Enew
              = a_s * (P * (X.card : ℝ) - E) - 1 := by dsimp only [Pnew, Enew]; ring
            _ ≤ a_s * (Xcur.card : ℝ) - 1 :=
                sub_le_sub_right (mul_le_mul_of_nonneg_left hXrec has_pos.le) 1).trans hXnew_step
        have hPnew_lb :
            bookEps0 (yangMaoConst hYM) r d lam0 ^ (∑ i, (Tnew i).card + ∑ i, (boosts i).length) *
              Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
                ∑ i, ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum)) ≤ Pnew := by
          rw [show ∑ i, (Tnew i).card + ∑ i, (boosts i).length =
            (∑ i, (Tcur i).card + ∑ i, (boosts i).length) + 1 by omega, pow_succ', mul_assoc]
          have htail_nn :
              0 ≤ bookEps0 (yangMaoConst hYM) r d lam0 ^
                  (∑ i, (Tcur i).card + ∑ i, (boosts i).length) *
                Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
                  ∑ i, ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum)) :=
            mul_nonneg (pow_nonneg (bookEps0_pos (yangMaoConst hYM) hr).le _) (Real.exp_pos _).le
          exact mul_le_mul has_ge_eps hPlb htail_nn has_pos.le
        have hboostSum := book_boost_sum_rpow_le hd hlam0_ge2 hlam0_le_t hδ_pos
          (fun i ↦ (hδ_le i).trans (min_le_right _ _)) ht_ge boosts hBgt hsum_log
        have hXnew_rt : (r : ℝ) * (t : ℝ) ≤ Pnew * (X.card : ℝ) - Enew :=
          book_reservoir_lower_bound hC0_pos hr hd hlam0_ge2 X hX_card
            (∑ i, (Tnew i).card + ∑ i, (boosts i).length) (by omega) _ Pnew Enew hPnew_pos
            hboostSum hPnew_lb
            (hEnew_le.trans (by exact_mod_cast (by omega : ∑ i, (Tnew i).card ≤ r * t)))
        have hXnew_ne : Xnew.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hmt
          have hcard0 : (Xnew.card : ℝ) = 0 := by simp [hmt]
          have hrt_pos : (0 : ℝ) < (r : ℝ) * (t : ℝ) := by positivity
          linarith
        have hBXnew : ∀ i, C.IsColorBook i (Tnew i) Xnew := fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp only [Tnew, Function.update_self]
            exact isColorBook_insert_of_subset (hBX i) (hBX i) hxX fun z hz ↦ by
              obtain ⟨hx', hne, hget⟩ := SimpleGraph.TopEdgeLabeling.mem_colorNeighborsOn.mp hz
              exact SimpleGraph.TopEdgeLabeling.mem_colorNeighborsOn.mpr ⟨hX'sub hx', hne, hget⟩
          · simp only [Tnew, Function.update_of_ne hij]
            exact (hBX i).mono_right ((C.colorNeighborsOn_subset j x X').trans hX'sub)
        have hBYnew : ∀ i, C.IsColorBook i (Tnew i) (Ynew i) := fun i ↦ by
          by_cases hij : i = j
          · subst hij; simp only [Tnew, Ynew, Function.update_self]
            exact isColorBook_insert_of_subset (hBX i) (hBY i) hxX (hY'sub i)
          · simp only [Tnew, Ynew, Function.update_of_ne hij]; exact hBY i
        have hTnew_le : ∀ i, (Tnew i).card ≤ t := fun i ↦ by
          by_cases hij : i = j
          · subst hij
            simp only [Tnew, Function.update_self, Finset.card_insert_of_notMem (hx_not_T i)]
            have := hTlt i; omega
          · simp only [Tnew, Function.update_of_ne hij]; exact hTle i
        have hQnew_prod : ∀ i, δ i * (1 - 1 / (t : ℝ)) ^ (Tnew i).card *
            ((boosts i).map (fun σ ↦ 1 + σ / (t : ℝ))).prod ≤
              C.minColorDensity i Xnew (Ynew i) - a i + δ i := fun i ↦ by
          by_cases hij : i = j
          · subst hij
            simp only [Tnew, Ynew, Function.update_self, Finset.card_insert_of_notMem (hx_not_T i)]
            have hmono := C.minColorDensity_mono_left i (Y := Y' i)
              (C.colorNeighborsOn_subset i x X') hXnew_ne
            have hstep : q_cur i * (1 - 1 / (t : ℝ)) ≤
                C.minColorDensity i Xnew (Y' i) - a i + δ i := by
              have h1 := (hloss i).trans hmono
              have hmul : q_cur i * (1 - 1 / (t : ℝ)) = q_cur i - α i := by
                change q_cur i * (1 - 1 / (t : ℝ)) = q_cur i - q_cur i / (t : ℝ); ring
              rw [hmul]
              change C.minColorDensity i Xcur (Ycur i) - a i + δ i - α i ≤
                C.minColorDensity i (C.colorNeighborsOn i x X') (Y' i) - a i + δ i
              linarith
            have h1t_nn : 0 ≤ 1 - 1 / (t : ℝ) := by
              linarith [one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast ht : (2 : ℝ) ≤ t)]
            rw [pow_succ, ← mul_assoc, mul_assoc _ (1 - 1 / (t : ℝ)), mul_comm (1 - 1 / (t : ℝ)),
              ← mul_assoc]
            exact (mul_le_mul_of_nonneg_right (hQprod i) h1t_nn).trans hstep
          · simp only [Tnew, Ynew, Function.update_of_ne hij]
            have hmono := C.minColorDensity_mono_left i (Y := Ycur i)
              ((C.colorNeighborsOn_subset j x X').trans hX'sub) hXnew_ne
            exact (hQprod i).trans (by linarith)
        have hYnew_prod : ∀ i,
            (p i - 3 * δ i / 4) ^ ((Tnew i).card + (boosts i).length) * ((Y i).card : ℝ) ≤
              ((Ynew i).card : ℝ) := fun i ↦ by
          by_cases hij : i = j
          · subst hij
            simp only [Tnew, Ynew, Function.update_self, Finset.card_insert_of_notMem (hx_not_T i)]
            have hsub_nn : 0 ≤ p i - 3 * δ i / 4 := by
              have := (hδ_le i).trans (min_le_left _ _); linarith [hp_pos i]
            rw [show (Tcur i).card + 1 + (boosts i).length =
              (Tcur i).card + (boosts i).length + 1 by omega, pow_succ', mul_assoc]
            exact (mul_le_mul_of_nonneg_left (hYprod i) hsub_nn).trans
              ((mul_le_mul_of_nonneg_right (hp_sub_le i) (Nat.cast_nonneg _)).trans
                (hY'card i).symm.le)
          · simp only [Tnew, Ynew, Function.update_of_ne hij]; exact hYprod i
        exact ih Xnew Ynew Tnew boosts Pnew Enew
          ((C.colorNeighborsOn_subset j x X').trans (hX'sub.trans hXsub)) hXnew_ne
          (fun i ↦ by
            by_cases hij : i = j
            · subst hij; simp only [Ynew, Function.update_self]
              exact (hY'sub i).trans ((C.colorNeighborsOn_subset i x (Ycur i)).trans (hYsub i))
            · simpa only [Ynew, Function.update_of_ne hij] using hYsub i)
          (fun i ↦ by
            by_cases hij : i = j
            · subst hij; simp only [Ynew, Function.update_self]; exact hY'ne i
            · simpa only [Ynew, Function.update_of_ne hij] using hYne i)
          (fun i ↦ by
            by_cases hij : i = j
            · subst hij; simp only [Tnew, Function.update_self]
              exact Finset.insert_subset_iff.mpr ⟨hXsub hxX, hTsub i⟩
            · simpa only [Tnew, Function.update_of_ne hij] using hTsub i)
          hBXnew hBYnew hTnew_le hBgt hQnew_prod hYnew_prod hPnew_pos hPnew_le (by positivity)
          hEnew_le hXnew_rec hPnew_lb (by omega)
      · push Not at hlam
        let Xnew : Finset V := X'
        let Ynew : Fin r → Finset V := Function.update Ycur ℓ (Y' ℓ)
        let boostsNew : Fin r → List ℝ := Function.update boosts ℓ (lam :: boosts ℓ)
        have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
        have hlam_bound : lam ≤ 4 * (t : ℝ) / δ ℓ := by
          have h1 : lam * α ℓ ≤ 1 := by
            linarith [hgain.trans (C.minColorDensity_le_one ℓ X' (Y' ℓ)),
              C.minColorDensity_nonneg ℓ Xcur (Ycur ℓ)]
          have h2 : lam * (δ ℓ / (4 * (t : ℝ))) ≤ lam * α ℓ := by
            have hq_div : δ ℓ / (4 * (t : ℝ)) ≤ α ℓ := by
              rw [show δ ℓ / (4 * (t : ℝ)) = (δ ℓ / 4) / (t : ℝ) by ring]
              exact div_le_div_of_nonneg_right (hq_ge ℓ) ht_pos.le
            exact mul_le_mul_of_nonneg_left hq_div (by linarith)
          have h4' : lam * δ ℓ / (4 * (t : ℝ)) ≤ 1 := by simpa [mul_div_assoc'] using h2.trans h1
          rw [le_div_iff₀ (hδ_pos ℓ)]
          exact (div_le_one (by positivity : (0 : ℝ) < 4 * (t : ℝ))).mp h4'
        have hBgt_new : ∀ i, ∀ σ ∈ boostsNew i, lam0 < σ ∧ σ ≤ 4 * (t : ℝ) / δ i := fun i σ hσ ↦ by
          by_cases hiℓ : i = ℓ
          · subst hiℓ; simp only [boostsNew, Function.update_self, List.mem_cons] at hσ
            rcases hσ with rfl | hσ'
            · exact ⟨hlam, hlam_bound⟩
            · exact hBgt i σ hσ'
          · simp only [boostsNew, Function.update_of_ne hiℓ] at hσ; exact hBgt i σ hσ
        let q_new : Fin r → ℝ := fun i ↦ C.minColorDensity i Xnew (Ynew i) - a i + δ i
        have hQnew_prod : ∀ i, δ i * (1 - 1 / (t : ℝ)) ^ (Tcur i).card *
            ((boostsNew i).map (fun σ ↦ 1 + σ / (t : ℝ))).prod ≤ q_new i := fun i ↦ by
          by_cases hiℓ : i = ℓ
          · subst hiℓ
            simp only [boostsNew, Ynew, Function.update_self, List.map_cons, List.prod_cons, q_new]
            have hstep : q_cur i * (1 + lam / (t : ℝ)) ≤
                C.minColorDensity i X' (Y' i) - a i + δ i := by
              have hq_eq : q_cur i = C.minColorDensity i Xcur (Ycur i) - a i + δ i := rfl
              have hα_eq : α i = q_cur i / (t : ℝ) := rfl
              have hmul_eq : lam * α i = q_cur i * (lam / (t : ℝ)) := by rw [hα_eq]; ring
              linarith [hgain, hmul_eq, hq_eq]
            have hfac_nn : 0 ≤ 1 + lam / (t : ℝ) :=
              add_nonneg zero_le_one (div_nonneg (by linarith) ht_pos.le)
            rw [← mul_assoc, mul_assoc _ (1 + lam / (t : ℝ)), mul_comm (1 + lam / (t : ℝ)),
              ← mul_assoc]
            exact (mul_le_mul_of_nonneg_right (hQprod i) hfac_nn).trans hstep
          · simp only [boostsNew, Ynew, Function.update_of_ne hiℓ, q_new]
            have hmono : C.minColorDensity i Xcur (Ycur i) ≤ C.minColorDensity i Xnew (Ycur i) :=
              C.minColorDensity_mono_left i hX'sub hX'ne
            exact (hQprod i).trans (by linarith)
        have hq_new_le_one : ∀ i, q_new i ≤ 1 - a i + δ i := fun i ↦ by
          have := C.minColorDensity_le_one i Xnew (Ynew i); dsimp only [q_new]; linarith
        obtain ⟨-, -, -, -, hBnew_sum_len⟩ :=
          book_boost_invariant_bounds ht hlam0_ge hlam0_le_t hp_pos hδ_pos hδ_le a ha_ge
            Tcur hTle boostsNew (fun i σ hσ ↦ (hBgt_new i σ hσ).1) q_new hq_new_le_one hQnew_prod
        have hBnew_sum : ∑ i, (boostsNew i).length = (∑ i, (boosts i).length) + 1 := by
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (boostsNew i).length) (Finset.mem_univ ℓ),
            ← Finset.add_sum_erase Finset.univ (fun i ↦ (boosts i).length) (Finset.mem_univ ℓ)]
          have hℓ_len : (boostsNew ℓ).length = (boosts ℓ).length + 1 := by simp [boostsNew]
          have her : ∑ i ∈ Finset.univ.erase ℓ, (boostsNew i).length =
              ∑ i ∈ Finset.univ.erase ℓ, (boosts i).length :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [boostsNew, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hℓ_len, her]; omega
        let a_s : ℝ :=
          SimpleGraph.yangMaoBeta r *
            Real.exp (-(yangMaoC (yangMaoConst hYM) r d * (lam + 1) ^ ((1 : ℝ) / (d : ℝ))))
        have has_pos : 0 < a_s := mul_pos (SimpleGraph.yangMaoBeta_pos (by omega)) (Real.exp_pos _)
        have has_le_one : a_s ≤ 1 := by
          have hhexp :
              Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
                (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) ≤ 1 :=
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hC_pos.le
              (Real.rpow_nonneg (by linarith) _)))
          exact (mul_le_mul (SimpleGraph.yangMaoBeta_lt_one (by omega)).le hhexp
            (Real.exp_pos _).le zero_le_one).trans (by norm_num)
        have has_lb :
            bookEps0 (yangMaoConst hYM) r d lam0 *
              Real.exp (-(yangMaoC (yangMaoConst hYM) r d * (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) ≤
                a_s := by
          have heps_le : bookEps0 (yangMaoConst hYM) r d lam0 ≤ SimpleGraph.yangMaoBeta r := by
            dsimp only [bookEps0]
            calc SimpleGraph.yangMaoBeta r / (r : ℝ) *
                  Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
                    (lam0 + 1) ^ ((1 : ℝ) / (d : ℝ))))
                ≤ SimpleGraph.yangMaoBeta r * 1 :=
                  mul_le_mul (div_le_self (SimpleGraph.yangMaoBeta_pos (by omega)).le
                      (by exact_mod_cast (by omega : 1 ≤ r)))
                    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hC_pos.le
                      (Real.rpow_nonneg (by linarith) _))))
                    (Real.exp_pos _).le (SimpleGraph.yangMaoBeta_pos (by omega)).le
              _ = SimpleGraph.yangMaoBeta r := mul_one _
          exact mul_le_mul_of_nonneg_right heps_le (Real.exp_pos _).le
        let Pnew : ℝ := a_s * P
        let Enew : ℝ := a_s * E
        have hboost_rpow_sum :
            ∑ i, ((boostsNew i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum =
              (lam + 1) ^ ((1 : ℝ) / (d : ℝ)) +
                ∑ i, ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum := by
          rw [← Finset.add_sum_erase Finset.univ
              (fun i ↦ ((boostsNew i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum)
              (Finset.mem_univ ℓ),
            ← Finset.add_sum_erase Finset.univ
              (fun i ↦ ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum)
              (Finset.mem_univ ℓ)]
          have hℓ_sum :
              ((boostsNew ℓ).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum =
                (lam + 1) ^ ((1 : ℝ) / (d : ℝ)) +
                  ((boosts ℓ).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum := by
            simp [boostsNew]
          have her :
              ∑ i ∈ Finset.univ.erase ℓ,
                ((boostsNew i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum =
              ∑ i ∈ Finset.univ.erase ℓ,
                ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [boostsNew, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hℓ_sum, her]; ring
        have hPnew_lb :
            bookEps0 (yangMaoConst hYM) r d lam0 ^
                (∑ i, (Tcur i).card + ∑ i, (boostsNew i).length) *
              Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
                ∑ i, ((boostsNew i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum)) ≤ Pnew := by
          rw [show ∑ i, (Tcur i).card + ∑ i, (boostsNew i).length =
            (∑ i, (Tcur i).card + ∑ i, (boosts i).length) + 1 by omega, pow_succ',
            hboost_rpow_sum, mul_add, neg_add, Real.exp_add]
          have hfactor_nn : 0 ≤
              bookEps0 (yangMaoConst hYM) r d lam0 ^
                  (∑ i, (Tcur i).card + ∑ i, (boosts i).length) *
                Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
                  ∑ i, ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum)) :=
            mul_nonneg (pow_nonneg (bookEps0_pos (yangMaoConst hYM) hr).le _) (Real.exp_pos _).le
          calc (bookEps0 (yangMaoConst hYM) r d lam0 *
                  bookEps0 (yangMaoConst hYM) r d lam0 ^
                    (∑ i, (Tcur i).card + ∑ i, (boosts i).length)) *
                (Real.exp (-(yangMaoC (yangMaoConst hYM) r d * (lam + 1) ^ ((1 : ℝ) / (d : ℝ)))) *
                  Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
                    ∑ i, ((boosts i).map (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum)))
              = (bookEps0 (yangMaoConst hYM) r d lam0 *
                  Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
                    (lam + 1) ^ ((1 : ℝ) / (d : ℝ))))) *
                  (bookEps0 (yangMaoConst hYM) r d lam0 ^
                      (∑ i, (Tcur i).card + ∑ i, (boosts i).length) *
                    Real.exp (-(yangMaoC (yangMaoConst hYM) r d *
                      ∑ i, ((boosts i).map
                        (fun σ ↦ (σ + 1) ^ ((1 : ℝ) / (d : ℝ)))).sum))) := by ring
            _ ≤ a_s * P := mul_le_mul has_lb hPlb hfactor_nn has_pos.le
        have hYnew_prod : ∀ i,
            (p i - 3 * δ i / 4) ^ ((Tcur i).card + (boostsNew i).length) * ((Y i).card : ℝ) ≤
              ((Ynew i).card : ℝ) := fun i ↦ by
          by_cases hiℓ : i = ℓ
          · subst hiℓ; simp only [Ynew, boostsNew, Function.update_self, List.length_cons]
            have hsub_nn : 0 ≤ p i - 3 * δ i / 4 := by
              have := (hδ_le i).trans (min_le_left _ _); linarith [hp_pos i]
            rw [show (Tcur i).card + ((boosts i).length + 1) =
              (Tcur i).card + (boosts i).length + 1 by omega, pow_succ', mul_assoc]
            exact (mul_le_mul_of_nonneg_left (hYprod i) hsub_nn).trans
              ((mul_le_mul_of_nonneg_right (hp_sub_le i) (Nat.cast_nonneg _)).trans
                (hY'card i).symm.le)
          · simp only [Ynew, boostsNew, Function.update_of_ne hiℓ]; exact hYprod i
        exact ih Xnew Ynew Tcur boostsNew Pnew Enew
          (hX'sub.trans hXsub) hX'ne
          (fun i ↦ by
            by_cases hiℓ : i = ℓ
            · subst hiℓ; simp only [Ynew, Function.update_self]
              exact (hY'sub i).trans ((C.colorNeighborsOn_subset i x (Ycur i)).trans (hYsub i))
            · simpa only [Ynew, Function.update_of_ne hiℓ] using hYsub i)
          (fun i ↦ by
            by_cases hiℓ : i = ℓ
            · subst hiℓ; simp only [Ynew, Function.update_self]; exact hY'ne i
            · simpa only [Ynew, Function.update_of_ne hiℓ] using hYne i)
          hTsub (fun i ↦ (hBX i).mono_right hX'sub)
          (fun i ↦ by
            by_cases hiℓ : i = ℓ
            · subst hiℓ; simp only [Ynew, Function.update_self]
              exact (hBY i).mono_right ((hY'sub i).trans (C.colorNeighborsOn_subset i x (Ycur i)))
            · simpa only [Ynew, Function.update_of_ne hiℓ] using hBY i)
          hTle hBgt_new hQnew_prod hYnew_prod (mul_pos has_pos hPpos)
          ((mul_le_mul has_le_one hPle hPpos.le zero_le_one).trans (by norm_num))
          (mul_nonneg has_pos.le hEnn) ((mul_le_of_le_one_left hEnn has_le_one).trans hEle)
          (calc Pnew * (X.card : ℝ) - Enew = a_s * (P * (X.card : ℝ) - E) := by
                  dsimp only [Pnew, Enew]; ring
            _ ≤ a_s * (Xcur.card : ℝ) := mul_le_mul_of_nonneg_left hXrec has_pos.le
            _ ≤ (X'.card : ℝ) := hret')
          hPnew_lb (by omega)

/-- **Colour-dependent Yang–Mao book lemma**: assuming
`SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis`, for `r ≥ 2`, `d ≥ 3`, positive
page sizes `m i`, densities `p i > 0`, slacks `0 < δ i ≤ min (p i / 4) (1 / 4)`, threshold
`lam0 ≥ max 2 (6 * bookMaxL δ)`, spine size `t ≥ lam0 * (bookMinDelta δ)^(-1/(d-1))`, and
nonempty sets `X` and `Y i` satisfying the colour-`i` minimum-degree condition `p i ≤ d_i(X, Y i)`,
the page-size bound `|Y i| ≥ p_i^(-t) exp(bookPi (p i) (δ i) lam0 * t) m_i`, and the reservoir
size bound `|X| ≥ 2 r t exp(r t bookXi (yangMaoConst hYM) r d lam0 (bookMaxL δ))`, there exist a
colour `i : Fin r`, a colour-`i` clique `T ⊆ X` of cardinality `t`, and a page set `P ⊆ Y i \ T` of
cardinality `m i` such that `C.IsColorBook i T P`. -/
theorem book_of_density_bounds
    (hYM : SimpleGraph.TopEdgeLabeling.YangMaoDensityIncrementHypothesis)
    {V : Type*} [DecidableEq V] {r d t : ℕ}
    (hr : 2 ≤ r) (hd : 3 ≤ d)
    (C : SimpleGraph.TopEdgeLabeling V (Fin r))
    (m : Fin r → ℕ) (hm : ∀ i, 1 ≤ m i)
    {lam0 : ℝ} (p δ : Fin r → ℝ) (hp_pos : ∀ i, 0 < p i) (hδ_pos : ∀ i, 0 < δ i)
    (hδ_le : ∀ i, δ i ≤ min (p i / 4) (1 / 4))
    (hlam0_ge : max 2 (6 * bookMaxL δ) ≤ lam0)
    (ht_ge : lam0 * (bookMinDelta δ) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤ (t : ℝ))
    (X : Finset V) (Y : Fin r → Finset V) (hX : X.Nonempty) (hY : ∀ i, (Y i).Nonempty)
    (hdeg : ∀ i, ∀ x ∈ X, p i * ((Y i).card : ℝ) ≤ ((C.colorNeighborsOn i x (Y i)).card : ℝ))
    (hY_card : ∀ i,
      (p i) ^ (-(t : ℤ)) * Real.exp (bookPi (p i) (δ i) lam0 * (t : ℝ)) * (m i : ℝ) ≤
        ((Y i).card : ℝ))
    (hX_card :
      2 * (r : ℝ) * (t : ℝ) *
        Real.exp ((r : ℝ) * (t : ℝ) * bookXi (yangMaoConst hYM) r d lam0 (bookMaxL δ)) ≤
        (X.card : ℝ)) :
    ∃ (i : Fin r) (T P : Finset V),
      T ⊆ X ∧ T.card = t ∧ P ⊆ Y i \ T ∧ P.card = m i ∧ C.IsColorBook i T P := by
  let a : Fin r → ℝ := fun i ↦ C.minColorDensity i X (Y i)
  have ha_ge : ∀ i, p i ≤ a i := fun i ↦ (C.le_minColorDensity_iff i hX (hY i)).mpr (hdeg i)
  have hp_le_one : ∀ i, p i ≤ 1 := fun i ↦ (ha_ge i).trans (C.minColorDensity_le_one i X (Y i))
  have hlam0_ge2 : 2 ≤ lam0 := (le_max_left _ _).trans hlam0_ge
  have hlam0_pos : 0 < lam0 := by linarith
  have hmin_pos : 0 < bookMinDelta δ := bookMinDelta_pos (by omega) hδ_pos
  have hmin_le : bookMinDelta δ ≤ 1 / 4 :=
    (bookMinDelta_le δ ⟨0, by omega⟩).trans ((hδ_le _).trans (min_le_right _ _))
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hmin_inv_gt1 : 1 < (bookMinDelta δ) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
    rw [neg_div, Real.rpow_neg hmin_pos.le, one_lt_inv₀ (Real.rpow_pos_of_pos hmin_pos _)]
    exact Real.rpow_lt_one hmin_pos.le (by linarith) (one_div_pos.mpr hd_sub_pos)
  have ht_ge_lam0 : lam0 ≤ (t : ℝ) := by
    calc lam0 = lam0 * 1 := (mul_one lam0).symm
      _ ≤ lam0 * (bookMinDelta δ) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hmin_inv_gt1.le hlam0_pos.le
      _ ≤ (t : ℝ) := ht_ge
  have ht : 2 ≤ t := by
    have : (2 : ℝ) ≤ (t : ℝ) := hlam0_ge2.trans ht_ge_lam0
    exact_mod_cast this
  have ht_ge_i : ∀ i, lam0 * (δ i) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤ (t : ℝ) := fun i ↦ by
    have h1 : (δ i) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) ≤
        (bookMinDelta δ) ^ (-(1 : ℝ) / ((d : ℝ) - 1)) := by
      rw [neg_div, Real.rpow_neg (hδ_pos i).le, Real.rpow_neg hmin_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hmin_pos _)
        (Real.rpow_le_rpow hmin_pos.le (bookMinDelta_le δ i) (div_nonneg zero_le_one hd_sub_pos.le))
    exact (mul_le_mul_of_nonneg_left h1 hlam0_pos.le).trans ht_ge
  have hres := book_loop hYM hr hd ht C m p δ hlam0_ge ht_ge_lam0 hp_pos hp_le_one hδ_pos hδ_le
    ht_ge_i X Y a ha_ge hY_card hX_card (2 * r * t) X Y (fun _ ↦ ∅) (fun _ ↦ []) 1 0
    Finset.Subset.rfl hX (fun _ ↦ Finset.Subset.rfl) hY (fun _ ↦ Finset.empty_subset _)
    (fun i ↦ C.isColorBook_empty_left i X) (fun i ↦ C.isColorBook_empty_left i (Y i))
    (fun _ ↦ by simp) (fun _ _ h ↦ by simp at h)
    (fun i ↦ by simp [a]) (fun i ↦ by simp)
    zero_lt_one le_rfl le_rfl (by simp) (by simp) (by simp) (by simp)
  rcases hres with ⟨i, T, P, hTX, hTt, hPY, hPm, hBook⟩
  have hPne : 1 ≤ P.card := hPm.symm ▸ hm i
  exact ⟨i, T, P, hTX, hTt, hPY, hPm, hBook⟩

end BookLemma

end Papers.arxiv_2609_04596
