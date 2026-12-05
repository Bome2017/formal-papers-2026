module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishabh Iyer, "Explicit Entropic
   Constructions for Coverage, Facility Location, and Graph Cuts", arXiv:2601.12724 (v1),
   https://arxiv.org/abs/2601.12724. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12724.Defs

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Entropic Constructions for Weighted Coverage (Set Cover) and Facility Location

Formalization of Sections IV and V of `arXiv:2601.12724v1`, stated on the canonical `PaperLib`
carriers `InformationTheory.IsEntropicRank`, `InformationTheory.setCoverFn`, and
`Optimization.facilityLocation`:

* **Section IV — Weighted Coverage / Set Cover is Entropic**:
  For a finite universe $U$ with nonnegative weights $(w_u)_{u \in U}$ and subsets
  $U_i \subseteq U$ indexed by $i \in I$, the weighted coverage function
  $f(A) := \sum_{u \in \bigcup_{i \in A} U_i} w_u$ (`InformationTheory.setCoverFn S w`) is entropic
  (`isEntropicRank_setCoverFn`), realized by independent element random variables $(Z_u)_{u \in U}$
  with $H(Z_u) = w_u$ and tuple random variables $X_i := (Z_u)_{u \in U_i}$. We also record the
  exact SIM closed forms for $H_f(A \mid B)$, $I_f(A; B)$, and $I_f(A; B \mid C)$.
* **Section V — Max-of-Weights and Facility Location**:
  * **Lemma 1**: for nonincreasing nonnegative weights
    $w_1 \ge w_2 \ge \cdots \ge w_m \ge 0$, the maximum weight set function
    $g(\emptyset) = 0$, $g(A) = \max_{a \in A} w_a$ (`maxWeightSetFn`) is entropic via independent
    increment variables $B_r$ with $H(B_r) = \delta_r = w_r - w_{r+1} \ge 0$ and nested suffix
    variables $X_r = (B_r, \dots, B_m)$.
  * **Theorem 2**: for any nonnegative similarity matrix
    $S = (s_{ij})_{i, j \in V}$ with $s_{ij} \ge 0$, the facility location objective
    $f(A) := \sum_{i \in V} \max_{a \in A} s_{ia}$ (`Optimization.facilityLocation s`) is entropic
    via row sorting permutations $\pi_i$ and independent customer suffix blocks
    $X_a = (Y_{i, r_i(a)})_{i \in V}$.

## Main declarations

* `Papers.arxiv_2601_12724.isEntropicRank_setCoverFn`,
  `isPolymatroidRank_setCoverFn`: Theorem 1 on canonical `InformationTheory.setCoverFn`.
* `Papers.arxiv_2601_12724.condRank_setCoverFn`,
  `Papers.arxiv_2601_12724.submodularMutualInfo_setCoverFn`,
  `Papers.arxiv_2601_12724.submodCondMutualInfo_setCoverFn`: exact SIM closed forms for weighted
  coverage.
* `Papers.arxiv_2601_12724.maxWeightSetFn`, `Papers.arxiv_2601_12724.suffixIncrement`,
  `Papers.arxiv_2601_12724.sum_Ici_suffixIncrement`,
  `Papers.arxiv_2601_12724.biUnion_Ici_eq_Ici_min'`: max-of-weights objective and suffix
  increment calculus.
* `Papers.arxiv_2601_12724.isEntropicRank_maxWeightSetFn_of_antitone`,
  `Papers.arxiv_2601_12724.isEntropicRank_maxWeightSetFn`: Lemma 1
  for nonincreasing weights and general nonnegative weights via sorting.
* `Papers.arxiv_2601_12724.isEntropicRank_facilityLocation`,
  `isPolymatroidRank_facilityLocation`: Theorem 2 on canonical `Optimization.facilityLocation`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.12724v1`):
* Section IV:
  `isEntropicRank_setCoverFn`, `isPolymatroidRank_setCoverFn`.
* Section V:
  `maxWeightSetFn`, `suffixIncrement`, `isEntropicRank_maxWeightSetFn_of_antitone`,
  `isEntropicRank_maxWeightSetFn`, `isEntropicRank_facilityLocation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory Optimization

namespace Papers.arxiv_2601_12724

/-! ### Section IV: Weighted Coverage / Set Cover is Entropic -/

section WeightedCoverage

variable {I U : Type*} [DecidableEq U]

/-- Exact SIM conditional gain formula for weighted coverage (`InformationTheory.setCoverFn`):
$H_f(A \mid B) = \sum_{u \in (\bigcup_{i \in A} U_i) \setminus (\bigcup_{j \in B} U_j)} w_u$. -/
theorem condRank_setCoverFn [DecidableEq I] (S : I → Finset U) (w : U → ℝ) (A B : Finset I) :
    condRank (setCoverFn S w) A B = ∑ u ∈ (A.biUnion S) \ (B.biUnion S), w u := by
  rw [condRank_def, setCoverFn_def, setCoverFn_def, Finset.union_biUnion]
  have hsdiff := Finset.sum_sdiff (s₁ := B.biUnion S) (s₂ := A.biUnion S ∪ B.biUnion S) (f := w)
    Finset.subset_union_right
  have hcancel : (A.biUnion S ∪ B.biUnion S) \ B.biUnion S = (A.biUnion S) \ (B.biUnion S) := by
    ext u; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
  rw [hcancel] at hsdiff
  linarith

/-- Exact SIM submodular mutual information formula for weighted coverage:
$I_f(A; B) = \sum_{u \in (\bigcup_{i \in A} U_i) \cap (\bigcup_{j \in B} U_j)} w_u$. -/
theorem submodularMutualInfo_setCoverFn [DecidableEq I] (S : I → Finset U) (w : U → ℝ)
    (A B : Finset I) :
    submodularMutualInfo (setCoverFn S w) A B = ∑ u ∈ (A.biUnion S) ∩ (B.biUnion S), w u := by
  rw [submodularMutualInfo_eq_submodMutualInfo (setCoverFn_empty S w)]
  exact submodMutualInfo_setCoverFn S w A B

/-- Exact SIM submodular conditional mutual information formula for weighted coverage:
$I_f(A; B \mid C) =
\sum_{u \in ((\bigcup_{i \in A} U_i) \cap (\bigcup_{j \in B} U_j)) \setminus
(\bigcup_{k \in C} U_k)} w_u$. -/
theorem submodCondMutualInfo_setCoverFn_eq [DecidableEq I] (S : I → Finset U) (w : U → ℝ)
    (A B C : Finset I) :
    submodCondMutualInfo (setCoverFn S w) A B C =
      ∑ u ∈ ((A.biUnion S) ∩ (B.biUnion S)) \ (C.biUnion S), w u :=
  submodCondMutualInfo_setCoverFn S w A B C

/-- **Theorem 1 — Weighted coverage (set cover) is entropic**:
for any finite ground set `I`, finite universe `U`, subsets `S : I → Finset U`, and nonnegative
weights `w : U → ℝ` (`∀ u, 0 ≤ w u`), `InformationTheory.setCoverFn S w` is an entropic rank
function (`InformationTheory.IsEntropicRank`). -/
theorem isEntropicRank_setCoverFn [Finite I] [Finite U] (S : I → Finset U)
    {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) :
    IsEntropicRank (setCoverFn S w) := by
  have h := isEntropicRank_biUnion_sum hw S
  rwa [← funext (setCoverFn_def S w)] at h

/-- Every weighted coverage function with nonnegative weights on a finite universe is a
polymatroid rank function (`InformationTheory.IsPolymatroidRank`). -/
theorem isPolymatroidRank_setCoverFn [Finite I] [DecidableEq I] [Finite U] (S : I → Finset U)
    {w : U → ℝ} (hw : ∀ u, 0 ≤ w u) :
    IsPolymatroidRank (setCoverFn S w) :=
  (isEntropicRank_setCoverFn S hw).isPolymatroidRank

end WeightedCoverage

/-! ### Section V: Facility Location is Entropic (Max-by-Nesting Construction) -/

section MaxByNesting

/-- **Maximum-of-weights set function** $g(A) := \max_{a \in A} w_a$ for $A \ne \emptyset$ and
$g(\emptyset) := 0$. -/
def maxWeightSetFn {I : Type*} (w : I → ℝ) (A : Finset I) : ℝ :=
  if hA : A.Nonempty then A.sup' hA w else 0

/-- Definitional unfolding of `maxWeightSetFn`. -/
lemma maxWeightSetFn_def {I : Type*} (w : I → ℝ) (A : Finset I) :
    maxWeightSetFn w A = if hA : A.Nonempty then A.sup' hA w else 0 := by rfl

/-- On the empty set, `maxWeightSetFn w ∅ = 0`. -/
@[simp, grind =] lemma maxWeightSetFn_empty {I : Type*} (w : I → ℝ) :
    maxWeightSetFn w ∅ = 0 := by simp [maxWeightSetFn_def]

/-- On a nonempty finite set `A`, `maxWeightSetFn w A = A.sup' hA w`. -/
lemma maxWeightSetFn_of_nonempty {I : Type*} (w : I → ℝ) {A : Finset I} (hA : A.Nonempty) :
    maxWeightSetFn w A = A.sup' hA w := by rw [maxWeightSetFn_def]; exact dite_eq_left hA

/-- On a singleton `{a}`, `maxWeightSetFn w {a} = w a`. -/
@[simp, grind =] lemma maxWeightSetFn_singleton {I : Type*} (w : I → ℝ) (a : I) :
    maxWeightSetFn w {a} = w a := by
  simp [maxWeightSetFn_def]

/-- For every `a ∈ A`, `w a ≤ maxWeightSetFn w A`. -/
lemma le_maxWeightSetFn {I : Type*} (w : I → ℝ) {A : Finset I} {a : I} (ha : a ∈ A) :
    w a ≤ maxWeightSetFn w A := by
  rw [maxWeightSetFn_of_nonempty w ⟨a, ha⟩]
  exact Finset.le_sup' w ha

/-- Nonnegativity of `maxWeightSetFn` under nonnegative weights. -/
lemma maxWeightSetFn_nonneg {I : Type*} {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (A : Finset I) :
    0 ≤ maxWeightSetFn w A := by
  by_cases hA : A.Nonempty
  · obtain ⟨a, ha⟩ := hA
    exact (hw a).trans (le_maxWeightSetFn w ha)
  · simp [maxWeightSetFn_def, hA]

/-- Reindexing `maxWeightSetFn` along an arbitrary map `e : J → I` maps `A` to `A.image e`. -/
lemma maxWeightSetFn_image {I J : Type*} [DecidableEq I] (w : I → ℝ) (e : J → I) (A : Finset J) :
    maxWeightSetFn w (A.image e) = maxWeightSetFn (w ∘ e) A := by
  by_cases hA : A.Nonempty
  · rw [maxWeightSetFn_of_nonempty w (hA.image e), maxWeightSetFn_of_nonempty (w ∘ e) hA,
      Finset.sup'_image]
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [hA0]

/-- **Suffix increment** $\delta_r := w_r - w_{r+1}$ on `Fin m` with boundary convention
$w_m := 0$. -/
def suffixIncrement {m : ℕ} (w : Fin m → ℝ) (r : Fin m) : ℝ :=
  w r - if h : r.val + 1 < m then w ⟨r.val + 1, h⟩ else 0

/-- Definitional unfolding of `suffixIncrement`. -/
lemma suffixIncrement_def {m : ℕ} (w : Fin m → ℝ) (r : Fin m) :
    suffixIncrement w r = w r - if h : r.val + 1 < m then w ⟨r.val + 1, h⟩ else 0 := by rfl

/-- When `w : Fin m → ℝ` is antitone (nonincreasing) and nonnegative, every suffix increment
$\delta_r = w_r - w_{r+1}$ is nonnegative. -/
theorem suffixIncrement_nonneg {m : ℕ} {w : Fin m → ℝ} (hanti : Antitone w)
    (hw : ∀ r, 0 ≤ w r) (r : Fin m) :
    0 ≤ suffixIncrement w r := by
  rw [suffixIncrement_def]
  split_ifs with h
  · exact sub_nonneg.mpr (hanti (Fin.le_iff_val_le_val.mpr (Nat.le_succ r.val)))
  · rw [sub_zero]; exact hw r

private lemma sum_Ico_sub_succ (W : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (W k - W (k + 1)) = W a - W b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    ring

/-- **Suffix increment telescoping identity**: for any `w : Fin m → ℝ` and `r : Fin m`,
$\sum_{t \ge r} \delta_t = w_r$. -/
theorem sum_Ici_suffixIncrement {m : ℕ} (w : Fin m → ℝ) (r : Fin m) :
    ∑ t ∈ Finset.Ici r, suffixIncrement w t = w r := by
  let W : ℕ → ℝ := fun k ↦ if hk : k < m then w ⟨k, hk⟩ else 0
  have hbij : ∑ t ∈ Finset.Ici r, suffixIncrement w t =
      ∑ k ∈ Finset.Ico r.val m, (W k - W (k + 1)) := by
    refine Finset.sum_bij (fun (t : Fin m) _ ↦ t.val) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Ici, Fin.le_iff_val_le_val] at ht
      exact Finset.mem_Ico.mpr ⟨ht, t.isLt⟩
    · intro t₁ _ t₂ _ h; exact Fin.ext h
    · intro k hk
      obtain ⟨hrk, hkm⟩ := Finset.mem_Ico.mp hk
      exact ⟨⟨k, hkm⟩, Finset.mem_Ici.mpr (Fin.le_iff_val_le_val.mpr hrk), rfl⟩
    · intro t _
      simp [suffixIncrement_def, W, t.isLt]
  rw [hbij, sum_Ico_sub_succ W r.val m r.isLt.le]
  simp [W, r.isLt]

/-- For any nonempty subset `A : Finset (Fin m)`, the union of suffix intervals
$\bigcup_{a \in A} \{t \mid a \le t\}$ equals the single suffix interval
$\{t \mid \min(A) \le t\}$ starting at $r^\star = \min(A)$. -/
theorem biUnion_Ici_eq_Ici_min' {m : ℕ} {A : Finset (Fin m)} (hA : A.Nonempty) :
    A.biUnion Finset.Ici = Finset.Ici (A.min' hA) := by
  ext t
  simp only [Finset.mem_biUnion, Finset.mem_Ici]
  exact ⟨fun ⟨a, ha, hat⟩ ↦ (Finset.min'_le A a ha).trans hat,
    fun h ↦ ⟨A.min' hA, Finset.min'_mem A hA, h⟩⟩

/-- For an antitone (nonincreasing) weight vector `w : Fin m → ℝ` and a nonempty subset
`A : Finset (Fin m)`, the maximum weight `A.sup' hA w` is attained at `r^\star = A.min' hA`. -/
theorem sup'_eq_apply_min'_of_antitone {m : ℕ} {w : Fin m → ℝ} (hanti : Antitone w)
    {A : Finset (Fin m)} (hA : A.Nonempty) :
    A.sup' hA w = w (A.min' hA) := by
  refine le_antisymm ?_ (Finset.le_sup' w (Finset.min'_mem A hA))
  rw [Finset.sup'_le_iff]
  intro a ha
  exact hanti (Finset.min'_le A a ha)

/-- For an antitone weight vector `w : Fin m → ℝ`, summing `suffixIncrement w` over
`A.biUnion Finset.Ici` recovers `maxWeightSetFn w A` for every `A : Finset (Fin m)`. -/
theorem sum_biUnion_Ici_suffixIncrement_eq_maxWeightSetFn {m : ℕ} {w : Fin m → ℝ}
    (hanti : Antitone w) (A : Finset (Fin m)) :
    ∑ t ∈ A.biUnion Finset.Ici, suffixIncrement w t = maxWeightSetFn w A := by
  by_cases hA : A.Nonempty
  · rw [biUnion_Ici_eq_Ici_min' hA, sum_Ici_suffixIncrement,
      maxWeightSetFn_of_nonempty w hA, sup'_eq_apply_min'_of_antitone hanti hA]
  · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    simp [hA0]

/-- **Lemma 1 — Max is entropic via nested suffix variables**:
for any nonincreasing nonnegative weights $w_1 \ge w_2 \ge \cdots \ge w_m \ge 0$ on `Fin m`,
`maxWeightSetFn w` is an entropic rank function (`InformationTheory.IsEntropicRank`). -/
theorem isEntropicRank_maxWeightSetFn_of_antitone {m : ℕ} {w : Fin m → ℝ}
    (hanti : Antitone w) (hw : ∀ r, 0 ≤ w r) :
    IsEntropicRank (maxWeightSetFn w) := by
  have hent := isEntropicRank_biUnion_sum (suffixIncrement_nonneg hanti hw)
    (fun r : Fin m ↦ Finset.Ici r)
  have heq : (fun A : Finset (Fin m) ↦ ∑ t ∈ A.biUnion Finset.Ici, suffixIncrement w t) =
      maxWeightSetFn w :=
    funext (sum_biUnion_Ici_suffixIncrement_eq_maxWeightSetFn hanti)
  rwa [heq] at hent

/-- For any weight function `w : I → ℝ` on a finite type `I`, there exists a sorting equivalence
`π : Fin (Fintype.card I) ≃ I` such that `w ∘ π` is antitone (nonincreasing). -/
theorem exists_equiv_fin_antitone {I : Type*} [Fintype I] (w : I → ℝ) :
    ∃ π : Fin (Fintype.card I) ≃ I, Antitone (w ∘ π) := by
  let e₀ : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let σ : Equiv.Perm (Fin (Fintype.card I)) :=
    Tuple.sort (fun r : Fin (Fintype.card I) ↦ OrderDual.toDual (w (e₀ r)))
  refine ⟨σ.trans e₀, ?_⟩
  intro r₁ r₂ hr
  exact Tuple.monotone_sort (fun r : Fin (Fintype.card I) ↦ OrderDual.toDual (w (e₀ r))) hr

/-- **General max-of-weights entropic realization**: for any finite index type `I` and arbitrary
nonnegative real weights `w : I → ℝ` (`∀ i, 0 ≤ w i`), `maxWeightSetFn w` is an entropic rank
function (via sorting into nonincreasing order and applying Lemma 1). -/
theorem isEntropicRank_maxWeightSetFn {I : Type*} [Finite I] {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) :
    IsEntropicRank (maxWeightSetFn w) := by
  classical
  have _ : Fintype I := Fintype.ofFinite I
  obtain ⟨π, hanti⟩ := exists_equiv_fin_antitone w
  have hw_π : ∀ r : Fin (Fintype.card I), 0 ≤ (w ∘ π) r := fun r ↦ hw (π r)
  let S : I → Finset (Fin (Fintype.card I)) := fun a ↦ Finset.Ici (π.symm a)
  have hent := isEntropicRank_biUnion_sum (suffixIncrement_nonneg hanti hw_π) S
  have heq : (fun A : Finset I ↦ ∑ t ∈ A.biUnion S, suffixIncrement (w ∘ π) t) =
      maxWeightSetFn w := by
    ext A
    have hbi : A.biUnion S = (A.image π.symm).biUnion Finset.Ici := by
      ext t; simp [S]
    rw [hbi, sum_biUnion_Ici_suffixIncrement_eq_maxWeightSetFn hanti,
      maxWeightSetFn_image (w ∘ π) π.symm A]
    have hcomp : (w ∘ π) ∘ π.symm = w := by ext a; simp
    rw [hcomp]
  rwa [heq] at hent

/-- Every max-of-weights set function with nonnegative weights on a finite ground set is a
polymatroid rank function (`InformationTheory.IsPolymatroidRank`). -/
theorem isPolymatroidRank_maxWeightSetFn {I : Type*} [Finite I] [DecidableEq I] {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) : IsPolymatroidRank (maxWeightSetFn w) :=
  (isEntropicRank_maxWeightSetFn hw).isPolymatroidRank

end MaxByNesting

/-! ### Section V (continued): Facility Location is Entropic -/

section FacilityLocation

variable {V : Type*} [Fintype V]

/-- Expresses canonical `Optimization.facilityLocation` as a sum of per-client `maxWeightSetFn`
terms $\sum_{i \in V} \max_{a \in A} s_{ia}$. -/
theorem facilityLocation_eq_sum_maxWeightSetFn (s : V → V → ℝ) (A : Finset V) :
    facilityLocation s A = ∑ i : V, maxWeightSetFn (s i) A := by
  simp only [facilityLocation_def, maxWeightSetFn_def]

/-- **Theorem 2 — Facility location is entropic**:
for any finite ground set `V` and nonnegative similarity matrix `s : V → V → ℝ`
(`∀ i j, 0 ≤ s i j`), canonical `Optimization.facilityLocation s` is an entropic rank function
(`InformationTheory.IsEntropicRank`). -/
theorem isEntropicRank_facilityLocation {s : V → V → ℝ}
    (hs : ∀ i j, 0 ≤ s i j) :
    IsEntropicRank (facilityLocation s) := by
  have h := isEntropicRank_sum Finset.univ fun i : V ↦ fun _ ↦
    isEntropicRank_maxWeightSetFn (hs i)
  have heq : (fun A : Finset V ↦ ∑ i : V, maxWeightSetFn (s i) A) = facilityLocation s :=
    funext fun A ↦ (facilityLocation_eq_sum_maxWeightSetFn s A).symm
  rwa [heq] at h

/-- Every facility location function with nonnegative similarities is a polymatroid rank function
(`InformationTheory.IsPolymatroidRank`). -/
theorem isPolymatroidRank_facilityLocation [DecidableEq V] {s : V → V → ℝ}
    (hs : ∀ i j, 0 ≤ s i j) :
    IsPolymatroidRank (facilityLocation s) :=
  (isEntropicRank_facilityLocation hs).isPolymatroidRank

end FacilityLocation

end Papers.arxiv_2601_12724

end
