module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Menon, "Gamma-positivity for
   octopuses: a bijective proof", arXiv:2608.13247, https://arxiv.org/abs/2608.13247v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishna Menon,
"Gamma-positivity for octopuses: a bijective proof", arXiv:2608.13247 (v1),
https://arxiv.org/abs/2608.13247v1. Original paper copyright (c) 2026 Krishna Menon,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_13247/README.md.
-/

public import Papers.arxiv_2608_13247.Defs
public import Papers.arxiv_2608_13247.TailBijection
public import TauCeti.Combinatorics.Young.Corner
public import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Octopus Dot-and-Label Diagrams, Weight-Preserving Bijection, and Young Diagram View

This module formalizes Section 2 (`\label{proofsec}`, Definition 2.1 through Example 2.4) of
Krishna Menon, *"Gamma-positivity for octopuses: a bijective proof"*, `arXiv:2608.13247v1`:

1. **Octopus diagrams $\mathcal{O}_{n, k}$** (`Papers.arxiv_2608_13247.OctopusDiagram`,
   `Papers.arxiv_2608_13247.example22Diagram`): row diagrams of $n$ labeled dots (`Fin n`) with
   black-circled dots in $\{0, \dots, k - 1\}$, disjoint red-circled dots, and an equal number of
   red-circled labels in $\{k, \dots, n - 1\}$, weighted by `OctopusDiagram.circledDotCount`.
2. **Weight-preserving bijection $\mathcal{T}_{n, k} \simeq \mathcal{O}_{n, k}$**
   (`Papers.arxiv_2608_13247.octopusTupleEquivDiagram`,
   `Papers.arxiv_2608_13247.circledDotCount_octopusTupleEquivDiagram`,
   `Papers.arxiv_2608_13247.octopusBlockTree_hPoly_eq_sum_octopusDiagram`): explicit equivalence
   via `tailTupleEquivRedPairs` carrying `Combinatorics.nonzeroCount` to `circledDotCount`.
3. **Partial-sum partition and Young diagram corner correspondence**
   (`Papers.arxiv_2608_13247.octopusPartialSums`,
   `Papers.arxiv_2608_13247.octopusYoungDiagram`,
   `Papers.arxiv_2608_13247.isCorner_octopusYoungDiagram_iff`,
   `Papers.arxiv_2608_13247.corners_octopusYoungDiagram`,
   `Papers.arxiv_2608_13247.example23Tuple`, `Papers.arxiv_2608_13247.example23Diagram`,
   `example24_octopusYoungDiagram_corners`): Example 2.3 and Example 2.4 constructed on
   canonical `YoungDiagram.ofRowLensFin` and `YoungDiagram.IsCorner` carriers.

## Main declarations

- `Papers.arxiv_2608_13247.OctopusDiagram`,
  `Papers.arxiv_2608_13247.OctopusDiagram.circledDots`,
  `Papers.arxiv_2608_13247.OctopusDiagram.circledDotCount`,
  `Papers.arxiv_2608_13247.example22Diagram`
- `Papers.arxiv_2608_13247.octopusTupleEquivDiagram`,
  `Papers.arxiv_2608_13247.circledDotCount_octopusTupleEquivDiagram`,
  `Papers.arxiv_2608_13247.octopusBlockTree_hPoly_eq_sum_octopusDiagram`,
  `Papers.arxiv_2608_13247.octopusArbor_hPoly_eq_sum_octopusDiagram`
- `Papers.arxiv_2608_13247.octopusPartialSums`,
  `Papers.arxiv_2608_13247.octopusYoungDiagram`,
  `Papers.arxiv_2608_13247.isCorner_octopusYoungDiagram_iff`,
  `Papers.arxiv_2608_13247.corners_octopusYoungDiagram`,
  `Papers.arxiv_2608_13247.redDot_rank_eq_corner_col_sub`,
  `Papers.arxiv_2608_13247.example23Tuple`, `Papers.arxiv_2608_13247.example23Diagram`,
  `Papers.arxiv_2608_13247.example24_octopusYoungDiagram_corners`

## Source correspondence

- `arXiv:2608.13247v1`, Section 2, Definition 2.1 & Example 2.2:
  `OctopusDiagram`, `OctopusDiagram.circledDotCount`, `example22Diagram`,
  `example22Diagram_circledDotCount`.
- `arXiv:2608.13247v1`, Section 2, bijection
  $\mathcal{T}_{n, k} \simeq \mathcal{O}_{n, k}$ & Example 2.3:
  `octopusTupleEquivDiagram`, `circledDotCount_octopusTupleEquivDiagram`,
  `octopusBlockTree_hPoly_eq_sum_octopusDiagram`, `octopusPartialSums`, `example23Tuple`,
  `example23Diagram`, `octopusTupleEquivDiagram_example23Tuple`,
  `octopusPartialSums_example23Tuple`.
- `arXiv:2608.13247v1`, Section 2, Example 2.4:
  `octopusYoungDiagram`, `isCorner_octopusYoungDiagram_iff`, `corners_octopusYoungDiagram`,
  `redDot_rank_eq_corner_col_sub`, `example24_octopusYoungDiagram_corners`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13247

open Polynomial PaperLib PaperLib.Combinatorics

/-! ### 1. Octopus dot-and-label diagrams $\mathcal{O}_{n, k}$ -/

/-- An octopus dot-and-label diagram in $\mathcal{O}_{n, k}$ on `Fin n` (0-indexed counterpart of
$[n]$ with separator after the first $k$ positions): black-circled dots in $\{0, \dots, k - 1\}$,
red-circled dots disjoint from black-circled dots, and an equal number of red-circled labels in
$\{k, \dots, n - 1\}$. -/
@[ext]
structure OctopusDiagram (n k : ℕ) where
  /-- Subset of dots in `Fin n` circled in black. -/
  blackDots : Finset (Fin n)
  /-- Subset of dots in `Fin n` circled in red. -/
  redDots : Finset (Fin n)
  /-- Subset of labels in `Fin n` circled in red. -/
  redLabels : Finset (Fin n)
  /-- Black-circled dots and red-circled dots are disjoint (at most one circle per dot). -/
  disjoint_dots : Disjoint blackDots redDots
  /-- Every black-circled dot has 0-based index strictly below `k`. -/
  blackDots_lt : ∀ d ∈ blackDots, d.1 < k
  /-- Every red-circled label has 0-based index at least `k`. -/
  le_redLabels : ∀ i ∈ redLabels, k ≤ i.1
  /-- The number of red-circled labels equals the number of red-circled dots. -/
  card_redLabels : redLabels.card = redDots.card

namespace OctopusDiagram

/-- Decidable equality on `OctopusDiagram n k` induced by comparing its three `Finset (Fin n)`
components. -/
instance instDecidableEq (n k : ℕ) : DecidableEq (OctopusDiagram n k) := fun O₁ O₂ ↦
  decidable_of_iff
    ((O₁.blackDots, O₁.redDots, O₁.redLabels) = (O₂.blackDots, O₂.redDots, O₂.redLabels))
    ⟨fun h ↦ by cases O₁; cases O₂; cases h; rfl, fun h ↦ by subst h; rfl⟩

/-- Computable `Fintype` instance on `OctopusDiagram n k` via its embedding into triples of subsets
of `Fin n`. -/
instance instFintype (n k : ℕ) : Fintype (OctopusDiagram n k) :=
  Fintype.ofEquiv
    {t : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) //
      Disjoint t.1 t.2.1 ∧ (∀ d ∈ t.1, d.1 < k) ∧ (∀ i ∈ t.2.2, k ≤ i.1) ∧
        t.2.2.card = t.2.1.card}
    { toFun := fun t ↦ ⟨t.1.1, t.1.2.1, t.1.2.2, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
      invFun := fun O ↦ ⟨(O.blackDots, O.redDots, O.redLabels), O.disjoint_dots, O.blackDots_lt,
        O.le_redLabels, O.card_redLabels⟩
      left_inv := fun t ↦ by rcases t with ⟨⟨_, _, _⟩, _⟩; rfl
      right_inv := fun O ↦ by cases O; rfl }

/-- The `Finset` of all circled dots (either black or red) in `O : OctopusDiagram n k`. -/
def circledDots {n k : ℕ} (O : OctopusDiagram n k) : Finset (Fin n) :=
  O.blackDots ∪ O.redDots

/-- Definitional expansion of `OctopusDiagram.circledDots`. -/
theorem circledDots_def {n k : ℕ} (O : OctopusDiagram n k) :
    O.circledDots = O.blackDots ∪ O.redDots := rfl

/-- Membership characterization for `OctopusDiagram.circledDots`. -/
@[simp, grind =]
theorem mem_circledDots {n k : ℕ} {O : OctopusDiagram n k} {d : Fin n} :
    d ∈ O.circledDots ↔ d ∈ O.blackDots ∨ d ∈ O.redDots := Finset.mem_union

/-- The total number of circled dots in `O : OctopusDiagram n k`. -/
def circledDotCount {n k : ℕ} (O : OctopusDiagram n k) : ℕ :=
  O.circledDots.card

/-- Definitional expansion of `OctopusDiagram.circledDotCount`. -/
theorem circledDotCount_def {n k : ℕ} (O : OctopusDiagram n k) :
    O.circledDotCount = O.circledDots.card := rfl

/-- Because `blackDots` and `redDots` are disjoint, `O.circledDotCount` equals
`O.blackDots.card + O.redDots.card`. -/
@[simp]
theorem circledDotCount_eq_add {n k : ℕ} (O : OctopusDiagram n k) :
    O.circledDotCount = O.blackDots.card + O.redDots.card :=
  Finset.card_union_of_disjoint O.disjoint_dots

/-- Expressing `O.circledDotCount` as `O.blackDots.card + O.redLabels.card` via
`O.card_redLabels`. -/
theorem circledDotCount_eq_blackDots_add_redLabels {n k : ℕ} (O : OctopusDiagram n k) :
    O.circledDotCount = O.blackDots.card + O.redLabels.card := by
  rw [circledDotCount_eq_add, O.card_redLabels]

end OctopusDiagram

/-- Concrete benchmark diagram in $\mathcal{O}_{7, 4}$ on `Fin 7` with 0-indexed black-circled dots
`{1, 3}` (1-based `{2, 4}`), red-circled dots `{2, 5}` (1-based `{3, 6}`), and red-circled labels
`{4, 5}` (1-based `{5, 6}`). -/
def example22Diagram : OctopusDiagram 7 4 :=
  ⟨{1, 3}, {2, 5}, {4, 5}, by decide, by decide, by decide, by decide⟩

/-- `example22Diagram` has `4` circled dots in total. -/
theorem example22Diagram_circledDotCount : example22Diagram.circledDotCount = 4 := by decide

/-! ### 2. Weight-preserving bijection $\mathcal{T}_{n, k} \simeq \mathcal{O}_{n, k}$ -/

private lemma oct_tuple_prefix_eq_ite {n k : ℕ} {x : Fin n → ℤ}
    (hx0 : ∀ i : Fin n, 0 ≤ x i) (hx1 : ∀ i : Fin n, i.1 < k → x i ≤ 1) {i : Fin n}
    (hi : i.1 < k) :
    x i = if i ∈ Finset.univ.filter (fun d : Fin n ↦ d.1 < k ∧ x d = 1) then 1 else 0 := by
  have h0 := hx0 i; have h1 := hx1 i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi]; omega

private lemma oct_tuple_decomp {n k : ℕ} {x : Fin n → ℤ}
    (hx0 : ∀ i : Fin n, 0 ≤ x i) (hx1 : ∀ i : Fin n, i.1 < k → x i ≤ 1) (i : Fin n) :
    x i = (if i ∈ Finset.univ.filter (fun d : Fin n ↦ d.1 < k ∧ x d = 1) then 1 else 0) +
      ((if i.1 < k then 0 else (x i).toNat : ℕ) : ℤ) := by
  by_cases hi : i.1 < k
  · rw [ite_eq_left hi, Nat.cast_zero, add_zero]; exact oct_tuple_prefix_eq_ite hx0 hx1 hi
  · have h0 := hx0 i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, false_and, ↓reduceIte, zero_add]
    omega

private lemma oct_sum_tupleTailFun_le {n k : ℕ} {x : Fin n → ℤ}
    (hx0 : ∀ i : Fin n, 0 ≤ x i) (hx1 : ∀ i : Fin n, i.1 < k → x i ≤ 1)
    (hxsum : ∑ i : Fin n, x i ≤ n) :
    (∑ i : Fin n, if i.1 < k then 0 else (x i).toNat) ≤
      (Finset.univ \ Finset.univ.filter (fun d : Fin n ↦ d.1 < k ∧ x d = 1)).card := by
  have hdecomp : ∑ i : Fin n, x i =
      ((Finset.univ.filter (fun d : Fin n ↦ d.1 < k ∧ x d = 1)).card : ℤ) +
        ((∑ i : Fin n, if i.1 < k then 0 else (x i).toNat : ℕ) : ℤ) := by
    calc
      ∑ i : Fin n, x i
          = (∑ i : Fin n,
                if i ∈ Finset.univ.filter (fun d : Fin n ↦ d.1 < k ∧ x d = 1)
                then (1 : ℤ) else 0) +
              ∑ i : Fin n, ((if i.1 < k then 0 else (x i).toNat : ℕ) : ℤ) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ oct_tuple_decomp hx0 hx1 i
      _ = _ := by simp
  have hB_le : (Finset.univ.filter (fun d : Fin n ↦ d.1 < k ∧ x d = 1)).card ≤ n := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun d : Fin n ↦ d.1 < k ∧ x d = 1)
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega

private lemma oct_inv_mem_octopusTupleFinset {n k : ℕ} (hk : k ≤ n) (O : OctopusDiagram n k)
    (f : TailTuple n k (Finset.univ \ O.blackDots).card) :
    (fun i : Fin n ↦ if i.1 < k then (if i ∈ O.blackDots then 1 else 0) else (f.1 i : ℤ)) ∈
      octopusTupleFinset n k hk := by
  refine (mem_octopusTupleFinset hk).mpr ⟨fun i ↦ ?_, fun i hi ↦ ?_, ?_⟩
  · by_cases hi : i.1 < k <;> by_cases hB : i ∈ O.blackDots <;> simp [hi, hB]
  · by_cases hB : i ∈ O.blackDots <;> simp [hi, hB]
  · have hadd : ∀ i : Fin n,
        (if i.1 < k then (if i ∈ O.blackDots then (1 : ℤ) else 0) else (f.1 i : ℤ)) =
          (if i ∈ O.blackDots then 1 else 0) + (f.1 i : ℤ) := fun i ↦ by
      by_cases hi : i.1 < k
      · rw [ite_eq_left hi, f.apply_eq_zero_of_lt hi, Nat.cast_zero, add_zero]
      · simp [hi, show i ∉ O.blackDots from fun hB ↦ hi (O.blackDots_lt i hB)]
    have hsum_eq :
        (∑ i : Fin n,
            if i.1 < k then (if i ∈ O.blackDots then (1 : ℤ) else 0) else (f.1 i : ℤ)) =
          (O.blackDots.card : ℤ) + (∑ i : Fin n, f.1 i : ℕ) := by
      calc
        _ = (∑ i : Fin n, if i ∈ O.blackDots then (1 : ℤ) else 0) + ∑ i : Fin n, (f.1 i : ℤ) := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ hadd i
        _ = _ := by simp
    have hfle := f.sum_le
    have hAcard : (Finset.univ \ O.blackDots).card = n - O.blackDots.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hBcard : O.blackDots.card ≤ n := by simpa using Finset.card_le_univ O.blackDots
    omega

private lemma oct_tailTupleEquivRedPairs_congr {n k : ℕ} {A₁ A₂ : Finset (Fin n)}
    (hA : A₁ = A₂) (f₁ : TailTuple n k A₁.card) (f₂ : TailTuple n k A₂.card)
    (hf : ∀ i : Fin n, f₁.1 i = f₂.1 i) :
    (tailTupleEquivRedPairs n k A₁ f₁).1 = (tailTupleEquivRedPairs n k A₂ f₂).1 := by
  subst hA
  exact congrArg Subtype.val (congrArg (tailTupleEquivRedPairs n k A₁) (TailTuple.ext hf))

/-- Explicit weight-preserving bijection between the octopus integer lattice tuple set
`octopusTupleFinset n k hk` ($\mathcal{T}_{n, k}$) and `OctopusDiagram n k` ($\mathcal{O}_{n, k}$)
for $0 \le k \le n$: indices $d < k$ with $x_d = 1$ become `blackDots`, nonzero indices $i \ge k$
become `redLabels`, and `redDots` are placed among the remaining dots `Finset.univ \ blackDots`
via cumulative tail partial sums (`tailTupleEquivRedPairs`). -/
def octopusTupleEquivDiagram {n k : ℕ} (hk : k ≤ n) :
    octopusTupleFinset n k hk ≃ OctopusDiagram n k where
  toFun x :=
    let B := Finset.univ.filter fun d : Fin n ↦ d.1 < k ∧ x.1 d = 1
    let A := Finset.univ \ B
    let f : TailTuple n k A.card :=
      ⟨fun i ↦ if i.1 < k then 0 else (x.1 i).toNat, fun i hi ↦ ite_eq_left hi, by
        have hx := (mem_octopusTupleFinset hk).mp x.2
        exact oct_sum_tupleTailFun_le hx.1 hx.2.1 hx.2.2⟩
    let p := tailTupleEquivRedPairs n k A f
    { blackDots := B
      redDots := p.1.1
      redLabels := p.1.2
      disjoint_dots := Finset.disjoint_right.mpr fun _ hd hB ↦
        (Finset.mem_sdiff.mp (p.fst_subset hd)).2 hB
      blackDots_lt := fun _ hd ↦ (Finset.mem_filter.mp hd).2.1
      le_redLabels := fun _ hi ↦ p.le_of_mem_snd hi
      card_redLabels := p.card_snd_eq_card_fst }
  invFun O :=
    let A := Finset.univ \ O.blackDots
    let q : RedCirclePair n k A :=
      ⟨(O.redDots, O.redLabels), fun d hd ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ d,
        Finset.disjoint_right.mp O.disjoint_dots hd⟩, O.le_redLabels, O.card_redLabels⟩
    let f := (tailTupleEquivRedPairs n k A).symm q
    ⟨fun i ↦ if i.1 < k then (if i ∈ O.blackDots then 1 else 0) else (f.1 i : ℤ),
      by exact oct_inv_mem_octopusTupleFinset hk O f⟩
  left_inv x := by
    obtain ⟨vx, hxmem⟩ := x
    have hx := (mem_octopusTupleFinset hk).mp hxmem
    apply Subtype.ext; ext i; dsimp only
    let A := Finset.univ \ Finset.univ.filter (fun d : Fin n ↦ d.1 < k ∧ vx d = 1)
    let f : TailTuple n k A.card :=
      ⟨fun j ↦ if j.1 < k then 0 else (vx j).toNat, fun _ hj ↦ ite_eq_left hj,
        oct_sum_tupleTailFun_le hx.1 hx.2.1 hx.2.2⟩
    have hsymm : ∀ q : RedCirclePair n k A,
        q.1 = (tailTupleEquivRedPairs n k A f).1 → (tailTupleEquivRedPairs n k A).symm q = f :=
      fun q hq ↦ by
        rw [show q = tailTupleEquivRedPairs n k A f from Subtype.ext hq, Equiv.symm_apply_apply]
    by_cases hi : i.1 < k
    · rw [ite_eq_left hi]; exact (oct_tuple_prefix_eq_ite hx.1 hx.2.1 hi).symm
    · rw [ite_eq_right hi, hsymm _ rfl]
      have h0 := hx.1 i; simp only [f, hi, ↓reduceIte]; omega
  right_inv O := by
    let A := Finset.univ \ O.blackDots
    let q : RedCirclePair n k A :=
      ⟨(O.redDots, O.redLabels), fun d hd ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ d,
        Finset.disjoint_right.mp O.disjoint_dots hd⟩, O.le_redLabels, O.card_redLabels⟩
    let f := (tailTupleEquivRedPairs n k A).symm q
    let g : Fin n → ℤ := fun i ↦
      if i.1 < k then (if i ∈ O.blackDots then 1 else 0) else (f.1 i : ℤ)
    have hB : (Finset.univ.filter fun d : Fin n ↦ d.1 < k ∧ g d = 1) = O.blackDots := by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
      refine ⟨fun ⟨hd, h1⟩ ↦ ?_, fun hd ↦ ?_⟩
      · rw [ite_eq_left hd] at h1; by_contra hnot; simp [hnot] at h1
      · have hd_lt := O.blackDots_lt d hd; exact ⟨hd_lt, by simp [hd_lt, hd]⟩
    have hA : (Finset.univ \ Finset.univ.filter fun d : Fin n ↦ d.1 < k ∧ g d = 1) = A :=
      congrArg (Finset.univ \ ·) hB
    have hf_eq : ∀ i : Fin n, (if i.1 < k then 0 else (g i).toNat) = f.1 i := fun i ↦ by
      by_cases hi : i.1 < k <;> simp [g, hi, f.apply_eq_zero_of_lt]
    have hpair : ∀ hp,
        (tailTupleEquivRedPairs n k
          (Finset.univ \ Finset.univ.filter fun d : Fin n ↦ d.1 < k ∧ g d = 1)
          ⟨fun i ↦ if i.1 < k then 0 else (g i).toNat, hp⟩).1 = (O.redDots, O.redLabels) :=
      fun hp ↦ by
        rw [oct_tailTupleEquivRedPairs_congr hA _ f hf_eq]
        exact congrArg Subtype.val ((tailTupleEquivRedPairs n k A).apply_symm_apply q)
    ext d
    · exact Finset.ext_iff.mp hB d
    · exact Finset.ext_iff.mp (congrArg Prod.fst (hpair _)) d
    · exact Finset.ext_iff.mp (congrArg Prod.snd (hpair _)) d

/-- Under `octopusTupleEquivDiagram`, `blackDots` consists of all indices `d` with `d.1 < k` and
`x.1 d = 1`. -/
@[simp]
theorem blackDots_octopusTupleEquivDiagram {n k : ℕ} (hk : k ≤ n)
    (x : octopusTupleFinset n k hk) :
    (octopusTupleEquivDiagram hk x).blackDots =
      Finset.univ.filter (fun d : Fin n ↦ d.1 < k ∧ x.1 d = 1) := rfl

/-- Under `octopusTupleEquivDiagram`, `redLabels` consists of all tail indices `i` (`k ≤ i.1`) with
`x.1 i ≠ 0`. -/
@[simp]
theorem redLabels_octopusTupleEquivDiagram {n k : ℕ} (hk : k ≤ n)
    (x : octopusTupleFinset n k hk) :
    (octopusTupleEquivDiagram hk x).redLabels =
      Finset.univ.filter (fun i : Fin n ↦ k ≤ i.1 ∧ x.1 i ≠ 0) := by
  have hx0 := ((mem_octopusTupleFinset hk).mp x.2).1
  change (tailTupleEquivRedPairs n k _ _).1.2 = _
  rw [snd_tailTupleEquivRedPairs]; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i.1 < k
  · simp only [hi, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_and]; omega
  · have h0 := hx0 i
    simp only [hi, ↓reduceIte, show k ≤ i.1 by omega, true_and]; omega

/-- Explicit rank characterization of `redDots` under `octopusTupleEquivDiagram`: a dot `d` is
circled red if and only if `d` is not circled black and its 1-based rank among non-black-circled
dots equals the cumulative tail sum `∑ j : Fin n with k ≤ j.1 ∧ j ≤ i, x.1 j` at some nonzero tail
index `i`. -/
theorem mem_redDots_octopusTupleEquivDiagram_iff {n k : ℕ} (hk : k ≤ n)
    (x : octopusTupleFinset n k hk) (d : Fin n) :
    d ∈ (octopusTupleEquivDiagram hk x).redDots ↔
      d ∉ (octopusTupleEquivDiagram hk x).blackDots ∧
        ∃ i : Fin n, k ≤ i.1 ∧ x.1 i ≠ 0 ∧
          (((Finset.univ \ (octopusTupleEquivDiagram hk x).blackDots).filter (· ≤ d)).card : ℤ) =
            ∑ j : Fin n with k ≤ j.1 ∧ j ≤ i, x.1 j := by
  have hx0 := ((mem_octopusTupleFinset hk).mp x.2).1
  change d ∈ (tailTupleEquivRedPairs n k _ _).1.1 ↔ _
  rw [mem_fst_tailTupleEquivRedPairs_iff, Finset.mem_sdiff]
  simp only [Finset.mem_univ, true_and, blackDots_octopusTupleEquivDiagram]
  refine and_congr_right' (exists_congr fun i ↦ ?_)
  have hsum : ((∑ j : Fin n with j ≤ i, (if j.1 < k then 0 else (x.1 j).toNat) : ℕ) : ℤ) =
      ∑ j : Fin n with k ≤ j.1 ∧ j ≤ i, x.1 j := by
    rw [Nat.cast_sum]
    calc
      (∑ j : Fin n with j ≤ i, ((if j.1 < k then 0 else (x.1 j).toNat : ℕ) : ℤ))
          = ∑ j : Fin n with j ≤ i, if k ≤ j.1 then x.1 j else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h0 := hx0 j
            by_cases hj : j.1 < k
            · simp [hj, show ¬k ≤ j.1 by omega]
            · simp only [hj, ↓reduceIte, show k ≤ j.1 by omega]; omega
      _ = ∑ j : Fin n with k ≤ j.1 ∧ j ≤ i, x.1 j := by
            rw [Finset.sum_ite]; simp only [Finset.sum_const_zero, add_zero, Finset.filter_filter]
            exact Finset.sum_congr (by ext j; simp [and_comm]) fun _ _ ↦ rfl
  by_cases hi : i.1 < k
  · simp only [hi, ↓reduceIte, ne_eq, not_true_eq_false, false_and, false_iff, not_and]; omega
  · have h0 := hx0 i; have hki : k ≤ i.1 := by omega
    have hne : (if i.1 < k then 0 else (x.1 i).toNat) ≠ 0 ↔ x.1 i ≠ 0 := by
      simp only [hi, ↓reduceIte]; omega
    rw [hne, ← hsum, Nat.cast_inj]; simp [hki]

/-- `octopusTupleEquivDiagram` carries the Hamming support size `Combinatorics.nonzeroCount` of
each lattice tuple to the circled-dot count `OctopusDiagram.circledDotCount`. -/
theorem circledDotCount_octopusTupleEquivDiagram {n k : ℕ} (hk : k ≤ n)
    (x : octopusTupleFinset n k hk) :
    (octopusTupleEquivDiagram hk x).circledDotCount = Combinatorics.nonzeroCount x.1 := by
  have hx := (mem_octopusTupleFinset hk).mp x.2
  rw [OctopusDiagram.circledDotCount_eq_blackDots_add_redLabels,
    blackDots_octopusTupleEquivDiagram, redLabels_octopusTupleEquivDiagram,
    Combinatorics.nonzeroCount_def]
  have hdisj :
      Disjoint (Finset.univ.filter fun d : Fin n ↦ d.1 < k ∧ x.1 d = 1)
        (Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 ∧ x.1 i ≠ 0) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext i
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i.1 < k
  · have h0 := hx.1 i; have h1 := hx.2.1 i hi
    simp only [hi, true_and, show ¬k ≤ i.1 by omega, false_and, or_false]; omega
  · simp [hi, show k ≤ i.1 by omega]

/-- Rewriting `(octopusBlockTree n k hk).hPoly R` via `octopusTupleEquivDiagram` as the
circled-dot generating polynomial over `OctopusDiagram n k`. -/
theorem octopusBlockTree_hPoly_eq_sum_octopusDiagram (R : Type*) [Semiring R] {n k : ℕ}
    (hk : k ≤ n) :
    (octopusBlockTree n k hk).hPoly R =
      ∑ O : OctopusDiagram n k, (X : R[X]) ^ O.circledDotCount := by
  rw [octopusBlockTree_hPoly_eq_sum_octopusTupleFinset,
    ← Finset.sum_coe_sort (octopusTupleFinset n k hk)]
  refine Fintype.sum_equiv (octopusTupleEquivDiagram hk) _ _ fun x ↦ ?_
  rw [circledDotCount_octopusTupleEquivDiagram]

/-- Rewriting `(octopusArbor n k hkn).hPoly R` via `octopusTupleEquivDiagram` as the circled-dot
generating polynomial over `OctopusDiagram n k`. -/
theorem octopusArbor_hPoly_eq_sum_octopusDiagram (R : Type*) [Semiring R] {n k : ℕ}
    (hkn : k < n) :
    (octopusArbor n k hkn).hPoly R =
      ∑ O : OctopusDiagram n k, (X : R[X]) ^ O.circledDotCount := by
  rw [octopusArbor_hPoly, octopusBlockTree_hPoly_eq_sum_octopusDiagram]

/-! ### 3. Partial-sum partition, Young diagram corners, and Examples 2.3–2.4 -/

/-- The cumulative partial-sum sequence $y_i = \sum_{j \le i} x_j$ associated to an integer tuple
$x : \mathrm{Fin}\, n \to \mathbb{Z}$. -/
def octopusPartialSums {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : ℤ :=
  ∑ j : Fin n with j ≤ i, x j

/-- Definitional expansion of `octopusPartialSums`. -/
theorem octopusPartialSums_def {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    octopusPartialSums x i = ∑ j : Fin n with j ≤ i, x j := rfl

/-- For every tuple `x ∈ octopusTuples n k`, the partial-sum sequence `octopusPartialSums x` is
monotone (weakly increasing). -/
theorem monotone_octopusPartialSums {n k : ℕ} {x : Fin n → ℤ} (hx : x ∈ octopusTuples n k) :
    Monotone (octopusPartialSums x) := by
  have hx0 := (mem_octopusTuples.mp hx).1
  intro i₁ i₂ hle
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) fun j _ _ ↦ hx0 j
  rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.trans hle⟩

/-- For every tuple `x ∈ octopusTuples n k`, all partial sums `octopusPartialSums x i` lie in the
grid interval $[0, n]$ (`0 ≤ y_i ≤ n`). -/
theorem octopusPartialSums_le {n k : ℕ} {x : Fin n → ℤ} (hx : x ∈ octopusTuples n k)
    (i : Fin n) :
    0 ≤ octopusPartialSums x i ∧ octopusPartialSums x i ≤ n := by
  obtain ⟨hx0, -, hxsum⟩ := mem_octopusTuples.mp hx
  exact ⟨Finset.sum_nonneg fun j _ ↦ hx0 j,
    (Finset.sum_le_univ_sum_of_nonneg fun j ↦ hx0 j).trans hxsum⟩

private lemma octopusPartialSums_zero_idx {n : ℕ} (x : Fin n → ℤ) {i : Fin n} (hi : i.1 = 0) :
    octopusPartialSums x i = x i := by
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ j ≤ i) = {i} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hle ↦ Fin.ext (by have : j.1 ≤ i.1 := hle; omega), fun h ↦ h ▸ le_rfl⟩
  rw [octopusPartialSums_def, hfilt, Finset.sum_singleton]

private lemma octopusPartialSums_step {n : ℕ} (x : Fin n → ℤ) {i : Fin n} (hi : 0 < i.1) :
    octopusPartialSums x i = octopusPartialSums x ⟨i.1 - 1, by omega⟩ + x i := by
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ j ≤ i) =
      insert i (Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨i.1 - 1, by omega⟩) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_iff_val_le_val, Fin.ext_iff]
    omega
  have hnot : i ∉ Finset.univ.filter fun j : Fin n ↦ j ≤ ⟨i.1 - 1, by omega⟩ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
    omega
  rw [octopusPartialSums_def, hfilt, Finset.sum_insert hnot, octopusPartialSums_def, add_comm]

/-- Row-length sequence `(n - 1 - r) ↦ (octopusPartialSums x i).toNat` converting the monotone
partial sums of `x` into a weakly decreasing partition in English Young-diagram row order. -/
def octopusRevRowLens {n : ℕ} (x : Fin n → ℤ) (r : Fin n) : ℕ :=
  (octopusPartialSums x ⟨n - 1 - r.1, by omega⟩).toNat

/-- Definitional expansion of `octopusRevRowLens`. -/
theorem octopusRevRowLens_def {n : ℕ} (x : Fin n → ℤ) (r : Fin n) :
    octopusRevRowLens x r = (octopusPartialSums x ⟨n - 1 - r.1, by omega⟩).toNat := rfl

/-- For `x ∈ octopusTuples n k`, the reversed partial-sum sequence `octopusRevRowLens x` is
antitone (`Antitone`). -/
theorem antitone_octopusRevRowLens {n k : ℕ} {x : Fin n → ℤ} (hx : x ∈ octopusTuples n k) :
    Antitone (octopusRevRowLens x) := fun r₁ r₂ hle ↦ by
  have hmono := monotone_octopusPartialSums hx
    (show (⟨n - 1 - r₂.1, by omega⟩ : Fin n) ≤ ⟨n - 1 - r₁.1, by omega⟩ by
      simp only [Fin.le_iff_val_le_val]; omega)
  exact Int.toNat_le_toNat hmono

/-- The canonical `YoungDiagram` associated to `x ∈ octopusTuples n k` via its reversed
partial-sum partition `octopusRevRowLens x` (`YoungDiagram.ofRowLensFin`). -/
def octopusYoungDiagram {n k : ℕ} {x : Fin n → ℤ} (hx : x ∈ octopusTuples n k) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (octopusRevRowLens x) (antitone_octopusRevRowLens hx)

/-- Row `n - 1 - i.1` of `octopusYoungDiagram hx` has length `(octopusPartialSums x i).toNat`. -/
theorem rowLen_octopusYoungDiagram {n k : ℕ} {x : Fin n → ℤ} (hx : x ∈ octopusTuples n k)
    (i : Fin n) :
    (octopusYoungDiagram hx).rowLen (n - 1 - i.1) = (octopusPartialSums x i).toNat := by
  have hlt : n - 1 - i.1 < n := by omega
  change (octopusYoungDiagram hx).rowLen (⟨n - 1 - i.1, hlt⟩ : Fin n) = _
  rw [octopusYoungDiagram, YoungDiagram.rowLen_ofRowLensFin, octopusRevRowLens_def]
  congr 2; ext; simp; omega

/-- Corner-box characterization for `octopusYoungDiagram hx` (Example 2.4 / `fig:young`): a cell
`(r, c)` is a corner (`YoungDiagram.IsCorner`) if and only if `r = n - 1 - i.1` for an index
`i : Fin n` with `x i ≠ 0` and `c + 1 = (octopusPartialSums x i).toNat`. -/
theorem isCorner_octopusYoungDiagram_iff {n k : ℕ} {x : Fin n → ℤ} (hx : x ∈ octopusTuples n k)
    (r c : ℕ) :
    (octopusYoungDiagram hx).IsCorner (r, c) ↔
      ∃ i : Fin n, r = n - 1 - i.1 ∧ x i ≠ 0 ∧ c + 1 = (octopusPartialSums x i).toNat := by
  have hx0 := (mem_octopusTuples.mp hx).1
  constructor
  · intro hc
    have hr_lt : r < n :=
      (YoungDiagram.lt_colLen_zero_of_mem hc.mem).trans_le
        (YoungDiagram.colLen_zero_ofRowLensFin_le _ _)
    let i : Fin n := ⟨n - 1 - r, by omega⟩
    have hri : r = n - 1 - i.1 := by dsimp [i]; omega
    have hrow : c + 1 = (octopusPartialSums x i).toNat := by
      have h1 := hc.rowLen_eq_snd_add_one
      rw [hri, rowLen_octopusYoungDiagram hx i] at h1
      exact h1.symm
    refine ⟨i, hri, ?_, hrow⟩
    by_cases hi0 : i.1 = 0
    · rw [octopusPartialSums_zero_idx x hi0] at hrow
      have := hx0 i; omega
    · have hb : (octopusYoungDiagram hx).rowLen (r + 1) ≤ c := by
        simpa [YoungDiagram.mem_iff_lt_rowLen] using hc.below_notMem
      have hr1 : r + 1 = n - 1 - (⟨i.1 - 1, by omega⟩ : Fin n).1 := by
        dsimp; omega
      rw [hr1, rowLen_octopusYoungDiagram hx ⟨i.1 - 1, by omega⟩] at hb
      have hps := octopusPartialSums_step x (Nat.pos_of_ne_zero hi0)
      have hnn := (octopusPartialSums_le hx ⟨i.1 - 1, by omega⟩).1
      have := hx0 i; omega
  · rintro ⟨i, rfl, hxi, hcol⟩
    have hmem : (n - 1 - i.1, c) ∈ octopusYoungDiagram hx := by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_octopusYoungDiagram hx i, ← hcol]
      exact Nat.lt_succ_self c
    have hright : (n - 1 - i.1, c + 1) ∉ octopusYoungDiagram hx := by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_octopusYoungDiagram hx i, ← hcol]
      exact Nat.lt_irrefl _
    have hbelow : (n - 1 - i.1 + 1, c) ∉ octopusYoungDiagram hx := by
      rw [YoungDiagram.mem_iff_lt_rowLen, not_lt]
      by_cases hi0 : i.1 = 0
      · rw [show n - 1 - i.1 + 1 = n by omega]
        exact le_of_eq_of_le (YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl)
          (Nat.zero_le c)
      · rw [show n - 1 - i.1 + 1 = n - 1 - (⟨i.1 - 1, by omega⟩ : Fin n).1 by dsimp; omega,
          rowLen_octopusYoungDiagram hx ⟨i.1 - 1, by omega⟩]
        have hps := octopusPartialSums_step x (Nat.pos_of_ne_zero hi0)
        have hnn := (octopusPartialSums_le hx ⟨i.1 - 1, by omega⟩).1
        have := hx0 i; omega
    exact (YoungDiagram.isCorner_def _ _).mpr ⟨hmem, hright, hbelow⟩

/-- The corner `Finset` `(octopusYoungDiagram hx).corners` equals the image of the nonzero support
`{i : Fin n | x i ≠ 0}` under `i ↦ (n - 1 - i.1, (octopusPartialSums x i).toNat - 1)`. -/
theorem corners_octopusYoungDiagram {n k : ℕ} {x : Fin n → ℤ} (hx : x ∈ octopusTuples n k) :
    (octopusYoungDiagram hx).corners =
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0).image fun i ↦
        (n - 1 - i.1, (octopusPartialSums x i).toNat - 1) := by
  have hx0 := (mem_octopusTuples.mp hx).1
  ext ⟨r, c⟩
  rw [YoungDiagram.mem_corners, isCorner_octopusYoungDiagram_iff hx, Finset.mem_image]
  constructor
  · rintro ⟨i, rfl, hxi, hcol⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩,
      Prod.ext rfl (by simp [← hcol])⟩
  · rintro ⟨i, hi, heq⟩
    obtain ⟨-, hxi⟩ := Finset.mem_filter.mp hi
    have hxi_pos : 0 < x i := lt_of_le_of_ne (hx0 i) hxi.symm
    have hi_le : x i ≤ octopusPartialSums x i :=
      Finset.single_le_sum (fun j _ ↦ hx0 j) (by simp)
    obtain ⟨hr, hc⟩ := Prod.mk.inj heq
    refine ⟨i, hr.symm, hxi, ?_⟩
    rw [← hc]
    omega

/-- In Example 2.4, for any tuple `x : octopusTupleFinset n k hk` and any red-circled label
`i ∈ (octopusTupleEquivDiagram hk x).redLabels` corresponding to a red corner at 1-based column
`col1 = (octopusPartialSums x.1 i).toNat`, subtracting
`(octopusTupleEquivDiagram hk x).blackDots.card` equals the cumulative tail sum
`∑ j with k ≤ j.1 ∧ j ≤ i, x.1 j`, matching the rank among non-black dots of the unique
red-circled dot associated to `i`. -/
theorem redDot_rank_eq_corner_col_sub {n k : ℕ} (hk : k ≤ n) (x : octopusTupleFinset n k hk)
    {i : Fin n} (hi : i ∈ (octopusTupleEquivDiagram hk x).redLabels) :
    (((octopusPartialSums x.1 i).toNat : ℤ) -
        ((octopusTupleEquivDiagram hk x).blackDots.card : ℤ)) =
      ∑ j : Fin n with k ≤ j.1 ∧ j ≤ i, x.1 j := by
  have hx := (mem_octopusTupleFinset hk).mp x.2
  rw [redLabels_octopusTupleEquivDiagram, Finset.mem_filter] at hi
  have hki := hi.2.1
  have hnonneg := (octopusPartialSums_le ((coe_octopusTupleFinset hk).subset x.2) i).1
  rw [Int.toNat_of_nonneg hnonneg, octopusPartialSums_def, blackDots_octopusTupleEquivDiagram]
  have hsplit : (Finset.univ.filter fun j : Fin n ↦ j ≤ i) =
      (Finset.univ.filter fun j : Fin n ↦ j.1 < k) ∪
        (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1 ∧ j ≤ i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ j.1 < k)
      (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1 ∧ j ≤ i) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hblk_sum : (∑ j : Fin n with j.1 < k, x.1 j) =
      ((Finset.univ.filter fun d : Fin n ↦ d.1 < k ∧ x.1 d = 1).card : ℤ) := by
    rw [show (Finset.univ.filter fun d : Fin n ↦ d.1 < k ∧ x.1 d = 1) =
        (Finset.univ.filter fun j : Fin n ↦ j.1 < k).filter (fun d ↦ x.1 d = 1) by
      ext d; simp, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt := (Finset.mem_filter.mp hj).2
    have := hx.1 j; have := hx.2.1 j hjlt
    split_ifs <;> omega
  rw [hsplit, Finset.sum_union hdisj, hblk_sum]
  ring

/-- Concrete benchmark tuple $x = (0, 1, 1, 0, 1, 0, 3, 3, 0) \in \mathcal{T}_{9, 4}$ on
`Fin 9`. -/
def example23Tuple : Fin 9 → ℤ := ![0, 1, 1, 0, 1, 0, 3, 3, 0]

/-- `example23Tuple` belongs to `octopusTupleFinset 9 4`. -/
theorem example23Tuple_mem_octopusTupleFinset :
    example23Tuple ∈ octopusTupleFinset 9 4 (by decide) := by
  rw [mem_octopusTupleFinset]
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, by decide⟩
  · fin_cases i <;> decide
  · fin_cases i <;> revert hi <;> decide

/-- Concrete diagram in $\mathcal{O}_{9, 4}$ with 0-indexed black-circled dots `{1, 2}` (1-based
`{2, 3}`), red-circled dots `{0, 5, 8}` (1-based `{1, 6, 9}`), and red-circled labels `{4, 6, 7}`
(1-based `{5, 7, 8}`). -/
def example23Diagram : OctopusDiagram 9 4 :=
  ⟨{1, 2}, {0, 5, 8}, {4, 6, 7}, by decide, by decide, by decide, by decide⟩

/-- `octopusTupleEquivDiagram` sends `example23Tuple` to `example23Diagram`. -/
theorem octopusTupleEquivDiagram_example23Tuple :
    octopusTupleEquivDiagram (by decide : 4 ≤ 9)
      ⟨example23Tuple, example23Tuple_mem_octopusTupleFinset⟩ = example23Diagram := by
  ext d <;> revert d <;> decide

/-- The cumulative partial-sum partition of `example23Tuple` is `(0, 1, 2, 2, 3, 3, 6, 9, 9)`. -/
theorem octopusPartialSums_example23Tuple :
    octopusPartialSums example23Tuple = ![0, 1, 2, 2, 3, 3, 6, 9, 9] := by
  ext i; fin_cases i <;> decide

/-- Example 2.4: the Young diagram of `example23Tuple`
has exact 0-indexed corner set `{(7, 0), (6, 1), (4, 2), (2, 5), (1, 8)}`. -/
theorem example24_octopusYoungDiagram_corners :
    (octopusYoungDiagram
      ((coe_octopusTupleFinset (by decide : 4 ≤ 9)).subset
        example23Tuple_mem_octopusTupleFinset)).corners =
      {(7, 0), (6, 1), (4, 2), (2, 5), (1, 8)} := by
  rw [corners_octopusYoungDiagram]
  decide

end Papers.arxiv_2608_13247
