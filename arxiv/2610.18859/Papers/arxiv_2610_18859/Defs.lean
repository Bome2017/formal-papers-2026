module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Dahia, "Szemerédi's theorem with
   random differences and Arithmetic Kakeya", arXiv:2610.18859,
   https://arxiv.org/abs/2610.18859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Arithmetic Progressions, Common Difference Sets, Integer Shifts, and Progression Hypergraphs

This module develops the foundational combinatorial and measure-theoretic definitions and identities
for Gabriel Dahia's *Szemerédi's theorem with random differences and Arithmetic Kakeya*
(`arXiv:2610.18859v1`), formalized under standard Lean axioms:

1. **Non-trivial $k$-term arithmetic progressions**: `arithProgFinset`, `IsNontrivialArithProg`,
   and `arithProgsIn`, together with cardinality, uniqueness of starting point and common difference
   for $k \ge 2$, affine rescaling, and the bijection between $k$-progressions in $S \subseteq [n]$
   and parameter pairs $(a, d) \in [n] \times [n]$.
2. **Sets of common differences $\mathcal{D}_k(S)$**: the set-valued `arithProgDiffSet` and
   computable finite `arithProgDiffFinset`, their exact coercion and `Set.ncard` agreement for
   $k \ge 2$, monotonicity, and containment in $[n]$ when $S \subseteq [n]$.
3. **Truncation-free integer shift intersections**: `intTranslateInter`, `intTranslateImage`, and
   `IsIntTranslateSubset`, formalizing $(t + Y) \cap S$ via $\mathbb{Z}$-casts, its reconstruction
   from $t$ and $Y \cap (S - t) \in 2^Y$, and common-difference transfer from shifted progressions.
4. **Random difference avoidance and progression hypergraphs**: `avoidsRandomDiffsEvent`, its
   measurability on `Set ℕ`, the $k$-uniform progression hypergraphs `arithProgHypergraph`
   ($\mathcal{H}_k$) and `randomArithProgHypergraph` ($\mathcal{H}_{k, D}$) on `↥(Finset.Icc 1 n)`,
   and the equivalence between random difference avoidance and large independent sets.
5. **Difference-set characterization for $k = 2$ and the $\sqrt{n}$ lower bound**: equivalence
   between $[n] \subseteq \mathcal{D}_2(Y)$ and $[n] \subseteq Y - Y$ in $\mathbb{Z}$, and the bound
   $\sqrt{n} \le |Y|$ whenever $[n] \subseteq \mathcal{D}_k(Y)$ for $k \ge 2$.

## Main declarations

- `Papers.arxiv_2610_18859.arithProgFinset`,
  `Papers.arxiv_2610_18859.IsNontrivialArithProg`,
  `Papers.arxiv_2610_18859.arithProgsIn`,
  `Papers.arxiv_2610_18859.arithProgFinset_eq_iff`,
  `Papers.arxiv_2610_18859.card_arithProgsIn_eq_card_pairs`
- `Papers.arxiv_2610_18859.arithProgDiffSet`,
  `Papers.arxiv_2610_18859.arithProgDiffFinset`,
  `Papers.arxiv_2610_18859.coe_arithProgDiffFinset_of_two_le`,
  `Papers.arxiv_2610_18859.ncard_arithProgDiffSet_of_two_le`
- `Papers.arxiv_2610_18859.intTranslateInter`,
  `Papers.arxiv_2610_18859.intTranslateImage`,
  `Papers.arxiv_2610_18859.intTranslateInter_eq_intTranslateImage`,
  `Papers.arxiv_2610_18859.IsIntTranslateSubset`,
  `Papers.arxiv_2610_18859.mem_arithProgDiffFinset_of_isIntTranslateSubset`
- `Papers.arxiv_2610_18859.avoidsRandomDiffsEvent`,
  `Papers.arxiv_2610_18859.measurableSet_avoidsRandomDiffsEvent`,
  `Papers.arxiv_2610_18859.arithProgHypergraph`,
  `Papers.arxiv_2610_18859.randomArithProgHypergraph`,
  `Papers.arxiv_2610_18859.mem_avoidsRandomDiffsEvent_iff_exists_induce_edges_eq_empty`
- `Papers.arxiv_2610_18859.two_ap_diffs_iff_Icc_subset_sub`,
  `Papers.arxiv_2610_18859.sqrt_le_card_of_Icc_subset_arithProgDiffFinset`

## Source correspondence

- `main.tex`, Section 1 (lines 124–140):
  `arithProgFinset`, `IsNontrivialArithProg`, `arithProgsIn`, `arithProgDiffSet`,
  `arithProgDiffFinset`, `avoidsRandomDiffsEvent`, `measurableSet_avoidsRandomDiffsEvent`.
- `main.tex`, Section 1 (lines 163–174):
  `arithProgHypergraph`, `randomArithProgHypergraph`,
  `mem_avoidsRandomDiffsEvent_iff_exists_induce_edges_eq_empty`,
  `mem_avoidsRandomDiffsEvent_iff_exists_isStrongIndep`.
- `main.tex`, Section 1 (lines 203–210):
  `arithProgDiffSet_mono`, `arithProgDiffFinset_mono`, `avoidsRandomDiffsEvent_subset_biUnion`.
- `main.tex`, Section 2 remark (lines 274–278):
  `two_ap_diffs_iff_Icc_subset_sub`, `sqrt_le_card_of_Icc_subset_arithProgDiffFinset`.
- `main.tex`, Section 2 proof of the small cover lemma
  (lines 287–312): `intTranslateInter`, `intTranslateImage`,
  `intTranslateInter_eq_intTranslateImage`, `filter_exists_eq_add_mem_powerset`,
  `IsIntTranslateSubset`, `isIntTranslateSubset_arithProgFinset_sub`,
  `IsIntTranslateSubset.to_intTranslateInter`, `mem_arithProgDiffFinset_of_isIntTranslateSubset`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2610_18859

/-! ### Non-trivial $k$-term arithmetic progressions -/

/-- The finite $k$-term arithmetic progression $\{a, a + d, \dots, a + (k - 1)d\} \subseteq
\mathbb{N}$ with starting point $a$ and step $d$. -/
def arithProgFinset (k a d : ℕ) : Finset ℕ :=
  (Finset.range k).image (fun i ↦ a + i * d)

/-- Definitional unfolding of `arithProgFinset k a d`. -/
lemma arithProgFinset_def (k a d : ℕ) :
    arithProgFinset k a d = (Finset.range k).image (fun i ↦ a + i * d) :=
  rfl

/-- Membership characterization for `arithProgFinset k a d`. -/
@[simp, grind =]
theorem mem_arithProgFinset_iff {k a d x : ℕ} :
    x ∈ arithProgFinset k a d ↔ ∃ i < k, a + i * d = x := by
  simp [arithProgFinset_def]

/-- The $0$-term arithmetic progression is empty. -/
@[simp]
theorem arithProgFinset_zero_left (a d : ℕ) : arithProgFinset 0 a d = ∅ := by
  simp [arithProgFinset_def]

/-- A $1$-term arithmetic progression with starting point $a$ is the singleton $\{a\}$. -/
@[simp]
theorem arithProgFinset_one_left (a d : ℕ) : arithProgFinset 1 a d = {a} := by
  simp [arithProgFinset_def]

/-- A $2$-term arithmetic progression with starting point $a$ and step $d$ is $\{a, a + d\}$. -/
theorem arithProgFinset_two_left (a d : ℕ) : arithProgFinset 2 a d = {a, a + d} := by
  ext x
  simp only [mem_arithProgFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp
    · simp
  · rintro (rfl | rfl)
    · exact ⟨0, by decide, by simp⟩
    · exact ⟨1, by decide, by simp⟩

/-- Every non-trivial $k$-term arithmetic progression ($d > 0$) has cardinality exactly $k$. -/
theorem card_arithProgFinset {k a d : ℕ} (hd : 0 < d) : #(arithProgFinset k a d) = k := by
  rw [arithProgFinset_def, Finset.card_image_of_injOn, Finset.card_range]
  intro i _ j _ hij
  dsimp only at hij
  exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)

/-- Containment of `arithProgFinset k a d` in a finset $S$ means all $k$ terms lie in $S$. -/
@[simp, grind =]
theorem arithProgFinset_subset_iff {k a d : ℕ} {S : Finset ℕ} :
    arithProgFinset k a d ⊆ S ↔ ∀ i < k, a + i * d ∈ S := by
  rw [Finset.subset_iff]
  refine ⟨fun h i hi ↦ h (mem_arithProgFinset_iff.mpr ⟨i, hi, rfl⟩), fun h x hx ↦ ?_⟩
  rcases mem_arithProgFinset_iff.mp hx with ⟨i, hi, rfl⟩
  exact h i hi

/-- Affine maps $x \mapsto u + v x$ carry `arithProgFinset k a d` onto
`arithProgFinset k (u + v * a) (v * d)`. -/
theorem image_affine_arithProgFinset (k a d u v : ℕ) :
    (arithProgFinset k a d).image (fun x ↦ u + v * x) =
      arithProgFinset k (u + v * a) (v * d) := by
  ext y
  simp only [Finset.mem_image, mem_arithProgFinset_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, by ring⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨a + i * d, ⟨i, hi, rfl⟩, by ring⟩

private lemma arithProgFinset_nonempty {k : ℕ} (hk : 0 < k) (a d : ℕ) :
    (arithProgFinset k a d).Nonempty :=
  ⟨a, mem_arithProgFinset_iff.mpr ⟨0, hk, by simp⟩⟩

private lemma min'_arithProgFinset {k : ℕ} (hk : 0 < k) (a d : ℕ) :
    (arithProgFinset k a d).min' (arithProgFinset_nonempty hk a d) = a := by
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ a (mem_arithProgFinset_iff.mpr ⟨0, hk, by simp⟩)
  · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    rcases mem_arithProgFinset_iff.mp hx with ⟨i, _, rfl⟩
    exact Nat.le_add_right a (i * d)

private lemma erase_start_arithProgFinset_nonempty {k a d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ((arithProgFinset k a d).erase a).Nonempty := by
  refine ⟨a + d, Finset.mem_erase.mpr ⟨by omega, ?_⟩⟩
  exact mem_arithProgFinset_iff.mpr ⟨1, hk, by simp⟩

private lemma min'_erase_start_arithProgFinset {k a d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ((arithProgFinset k a d).erase a).min' (erase_start_arithProgFinset_nonempty hk hd) =
      a + d := by
  refine le_antisymm ?_ ?_
  · refine Finset.min'_le _ (a + d) (Finset.mem_erase.mpr ⟨by omega, ?_⟩)
    exact mem_arithProgFinset_iff.mpr ⟨1, hk, by simp⟩
  · refine Finset.le_min' _ _ _ fun x hx ↦ ?_
    rcases Finset.mem_erase.mp hx with ⟨hxa, hxP⟩
    rcases mem_arithProgFinset_iff.mp hxP with ⟨i, _, rfl⟩
    have hi : 1 ≤ i := by
      by_contra h0
      have hi0 : i = 0 := by omega
      exact hxa (by simp [hi0])
    calc
      a + d = a + 1 * d := by simp
      _ ≤ a + i * d := Nat.add_le_add_left (Nat.mul_le_mul_right d hi) a

/-- For $k \ge 2$ and positive common differences $d_1, d_2 > 0$, two $k$-term arithmetic
progressions are equal as finsets if and only if they have the same starting point and step. -/
theorem arithProgFinset_eq_iff {k a₁ d₁ a₂ d₂ : ℕ} (hk : 2 ≤ k) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    arithProgFinset k a₁ d₁ = arithProgFinset k a₂ d₂ ↔ a₁ = a₂ ∧ d₁ = d₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hd⟩ ↦ by rw [ha, hd]⟩
  have hk0 : 0 < k := by omega
  have ha : a₁ = a₂ := by
    have hmin : (arithProgFinset k a₁ d₁).min' (arithProgFinset_nonempty hk0 a₁ d₁) =
        (arithProgFinset k a₂ d₂).min' (arithProgFinset_nonempty hk0 a₂ d₂) := by
      simp_rw [h]
    rwa [min'_arithProgFinset hk0 a₁ d₁, min'_arithProgFinset hk0 a₂ d₂] at hmin
  subst ha
  refine ⟨rfl, ?_⟩
  have hmin2 : ((arithProgFinset k a₁ d₁).erase a₁).min'
      (erase_start_arithProgFinset_nonempty hk hd₁) =
      ((arithProgFinset k a₁ d₂).erase a₁).min'
      (erase_start_arithProgFinset_nonempty hk hd₂) := by
    simp_rw [h]
  rw [min'_erase_start_arithProgFinset hk hd₁, min'_erase_start_arithProgFinset hk hd₂] at hmin2
  omega

/-- Predicate stating that $P \subseteq \mathbb{N}$ is a non-trivial $k$-term arithmetic progression
(i.e. has positive common difference $d > 0$). -/
def IsNontrivialArithProg (k : ℕ) (P : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ P = arithProgFinset k a d

/-- Definitional unfolding of `IsNontrivialArithProg k P`. -/
lemma isNontrivialArithProg_def (k : ℕ) (P : Finset ℕ) :
    IsNontrivialArithProg k P = ∃ a d : ℕ, 0 < d ∧ P = arithProgFinset k a d :=
  rfl

/-- Characterization of `IsNontrivialArithProg k P`. -/
@[simp, grind =]
theorem isNontrivialArithProg_iff {k : ℕ} {P : Finset ℕ} :
    IsNontrivialArithProg k P ↔ ∃ a d : ℕ, 0 < d ∧ P = arithProgFinset k a d :=
  Iff.rfl

/-- Every non-trivial $k$-term arithmetic progression has cardinality $k$. -/
theorem IsNontrivialArithProg.card_eq {k : ℕ} {P : Finset ℕ}
    (hP : IsNontrivialArithProg k P) : #P = k := by
  rcases hP with ⟨a, d, hd, rfl⟩
  exact card_arithProgFinset hd

/-- The finite collection of all non-trivial $k$-term arithmetic progressions contained in a finite
subset $S \subseteq \mathbb{N}$. -/
noncomputable def arithProgsIn (k : ℕ) (S : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact S.powerset.filter (IsNontrivialArithProg k)

/-- Definitional unfolding of `arithProgsIn k S`. -/
lemma arithProgsIn_def (k : ℕ) (S : Finset ℕ) :
    arithProgsIn k S = (by classical exact S.powerset.filter (IsNontrivialArithProg k)) :=
  rfl

/-- Membership characterization for `arithProgsIn k S`. -/
@[simp, grind =]
theorem mem_arithProgsIn_iff {k : ℕ} {S P : Finset ℕ} :
    P ∈ arithProgsIn k S ↔ P ⊆ S ∧ IsNontrivialArithProg k P := by
  classical
  rw [arithProgsIn_def, Finset.mem_filter, Finset.mem_powerset]

/-- Monotonicity of `arithProgsIn k` with respect to subset inclusion. -/
theorem arithProgsIn_mono {k : ℕ} {S T : Finset ℕ} (hST : S ⊆ T) :
    arithProgsIn k S ⊆ arithProgsIn k T := by
  intro P hP
  rw [mem_arithProgsIn_iff] at hP ⊢
  exact ⟨hP.1.trans hST, hP.2⟩

/-- Every singleton subset of $S$ is a $1$-term arithmetic progression, so
`#(arithProgsIn 1 S) = #S`. -/
theorem card_arithProgsIn_one (S : Finset ℕ) : #(arithProgsIn 1 S) = #S := by
  have heq : arithProgsIn 1 S = S.image (fun a : ℕ ↦ ({a} : Finset ℕ)) := by
    ext P
    simp only [mem_arithProgsIn_iff, isNontrivialArithProg_iff, arithProgFinset_one_left,
      Finset.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨hPS, a, _, _, rfl⟩
      exact ⟨a, Finset.singleton_subset_iff.mp hPS, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Finset.singleton_subset_iff.mpr ha, a, 1, Nat.zero_lt_one, rfl⟩
  rw [heq, Finset.card_image_of_injective S Finset.singleton_injective]

/-- For $k \ge 2$ and $S \subseteq [n]$, `(a, d) ↦ arithProgFinset k a d` bijects the valid
parameter pairs in $[n] \times [n]$ onto `arithProgsIn k S`. -/
theorem card_arithProgsIn_eq_card_pairs {k n : ℕ} (hk : 2 ≤ k) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) :
    #(arithProgsIn k S) =
      #((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ arithProgFinset k p.1 p.2 ⊆ S) := by
  symm
  refine Finset.card_bij (fun p _ ↦ arithProgFinset k p.1 p.2) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpIcc, hpSub⟩
    have hd : 0 < p.2 := by
      have hp2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpIcc).2).1
      omega
    exact mem_arithProgsIn_iff.mpr ⟨hpSub, p.1, p.2, hd, rfl⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    have hd₁ : 0 < p₁.2 := by
      have h1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2).1
      omega
    have hd₂ : 0 < p₂.2 := by
      have h2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2).1
      omega
    rcases (arithProgFinset_eq_iff hk hd₁ hd₂).mp hEq with ⟨ha, hd⟩
    exact Prod.ext ha hd
  · intro P hP
    rcases mem_arithProgsIn_iff.mp hP with ⟨hPS, a, d, hd, rfl⟩
    have haS : a ∈ S := by
      have h0 : 0 < k := by omega
      simpa using arithProgFinset_subset_iff.mp hPS 0 h0
    have hadS : a + d ∈ S := by
      simpa using arithProgFinset_subset_iff.mp hPS 1 hk
    rcases Finset.mem_Icc.mp (hS haS) with ⟨ha1, han⟩
    rcases Finset.mem_Icc.mp (hS hadS) with ⟨_, hadn⟩
    refine ⟨(a, d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hPS⟩, rfl⟩
    · exact Finset.mem_Icc.mpr ⟨ha1, han⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-! ### Common differences $\mathcal{D}_k(S)$ -/

/-- The set $\mathcal{D}_k(S) = \{d \in \mathbb{N}_{>0} : \exists a \in \mathbb{N},\;
\{a, a + d, \dots, a + (k - 1)d\} \subseteq S\}$ of positive common differences of $k$-term
arithmetic progressions contained in $S \subseteq \mathbb{N}$. -/
def arithProgDiffSet (k : ℕ) (S : Set ℕ) : Set ℕ :=
  {d : ℕ | 0 < d ∧ ∃ a : ℕ, ∀ i < k, a + i * d ∈ S}

/-- Definitional unfolding of `arithProgDiffSet k S`. -/
lemma arithProgDiffSet_def (k : ℕ) (S : Set ℕ) :
    arithProgDiffSet k S = {d : ℕ | 0 < d ∧ ∃ a : ℕ, ∀ i < k, a + i * d ∈ S} :=
  rfl

/-- Membership characterization for `arithProgDiffSet k S`. -/
@[simp, grind =]
theorem mem_arithProgDiffSet_iff {k d : ℕ} {S : Set ℕ} :
    d ∈ arithProgDiffSet k S ↔ 0 < d ∧ ∃ a : ℕ, ∀ i < k, a + i * d ∈ S :=
  Iff.rfl

/-- Monotonicity of `arithProgDiffSet k` under set inclusion. -/
theorem arithProgDiffSet_mono {k : ℕ} {S T : Set ℕ} (hST : S ⊆ T) :
    arithProgDiffSet k S ⊆ arithProgDiffSet k T :=
  fun _ ⟨hd, a, ha⟩ ↦ ⟨hd, a, fun i hi ↦ hST (ha i hi)⟩

/-- Computable finset of positive common differences of $k$-term arithmetic progressions in a finite
set $S \subseteq \mathbb{N}$. -/
def arithProgDiffFinset (k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 (S.sup id)).filter (fun d ↦ ∃ a ∈ S, ∀ i < k, a + i * d ∈ S)

/-- Definitional unfolding of `arithProgDiffFinset k S`. -/
lemma arithProgDiffFinset_def (k : ℕ) (S : Finset ℕ) :
    arithProgDiffFinset k S =
      (Finset.Icc 1 (S.sup id)).filter (fun d ↦ ∃ a ∈ S, ∀ i < k, a + i * d ∈ S) :=
  rfl

/-- For $k \ge 2$, `d ∈ arithProgDiffFinset k S` if and only if $d > 0$ and $S$ contains a $k$-term
arithmetic progression of common difference $d$. -/
theorem mem_arithProgDiffFinset_iff_of_two_le {k d : ℕ} (hk : 2 ≤ k) {S : Finset ℕ} :
    d ∈ arithProgDiffFinset k S ↔ 0 < d ∧ ∃ a : ℕ, arithProgFinset k a d ⊆ S := by
  rw [arithProgDiffFinset_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hd1, _⟩, a, _, ha⟩
    exact ⟨by omega, a, arithProgFinset_subset_iff.mpr ha⟩
  · rintro ⟨hd, a, ha⟩
    have ha0 : a ∈ S := by
      have h0 : 0 < k := by omega
      simpa using arithProgFinset_subset_iff.mp ha 0 h0
    have ha1 : a + d ∈ S := by
      simpa using arithProgFinset_subset_iff.mp ha 1 hk
    have hsup : a + d ≤ S.sup id := Finset.le_sup (f := id) ha1
    exact ⟨⟨by omega, by omega⟩, a, ha0, arithProgFinset_subset_iff.mp ha⟩

/-- For $k \ge 2$, coercing `arithProgDiffFinset k S` to `Set ℕ` recovers
`arithProgDiffSet k (S : Set ℕ)`. -/
theorem coe_arithProgDiffFinset_of_two_le {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ) :
    (arithProgDiffFinset k S : Set ℕ) = arithProgDiffSet k (S : Set ℕ) := by
  ext d
  simp [mem_arithProgDiffFinset_iff_of_two_le hk]

/-- For $k \ge 2$, the natural cardinality of `arithProgDiffSet k (S : Set ℕ)` equals
`#(arithProgDiffFinset k S)`. -/
theorem ncard_arithProgDiffSet_of_two_le {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ) :
    (arithProgDiffSet k (S : Set ℕ)).ncard = #(arithProgDiffFinset k S) := by
  rw [← coe_arithProgDiffFinset_of_two_le hk S, Set.ncard_coe_finset]

/-- Monotonicity of `arithProgDiffFinset k` under finset inclusion for $k \ge 2$. -/
theorem arithProgDiffFinset_mono {k : ℕ} (hk : 2 ≤ k) {F S : Finset ℕ} (hFS : F ⊆ S) :
    arithProgDiffFinset k F ⊆ arithProgDiffFinset k S := by
  intro d hd
  rw [mem_arithProgDiffFinset_iff_of_two_le hk] at hd ⊢
  rcases hd with ⟨hd0, a, ha⟩
  exact ⟨hd0, a, ha.trans hFS⟩

/-- For $k \ge 2$ and $S \subseteq [n]$, every positive common difference in
`arithProgDiffFinset k S` lies in $[n]$. -/
theorem arithProgDiffFinset_subset_Icc {k n : ℕ} (hk : 2 ≤ k) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) :
    arithProgDiffFinset k S ⊆ Finset.Icc 1 n := by
  intro d hd
  rcases (mem_arithProgDiffFinset_iff_of_two_le hk).mp hd with ⟨hd0, a, ha⟩
  have hadS : a + d ∈ S := by simpa using arithProgFinset_subset_iff.mp ha 1 hk
  have hadn : a + d ≤ n := (Finset.mem_Icc.mp (hS hadS)).2
  exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- For $k \ge 2$, `arithProgDiffSet k (S : Set ℕ) ∩ D = ∅` is equivalent to disjointness of
`(arithProgDiffFinset k S : Set ℕ)` and `D`. -/
theorem arithProgDiffSet_inter_eq_empty_iff_disjoint {k : ℕ} (hk : 2 ≤ k) (S : Finset ℕ)
    (D : Set ℕ) :
    arithProgDiffSet k (S : Set ℕ) ∩ D = ∅ ↔
      Disjoint (arithProgDiffFinset k S : Set ℕ) D := by
  rw [← coe_arithProgDiffFinset_of_two_le hk S, Set.disjoint_iff_inter_eq_empty]

/-! ### Integer shift-intersection helpers -/

/-- Truncation-free intersection $(t + Y) \cap S \subseteq \mathbb{N}$ of an integer translate of
$Y \subseteq \mathbb{N}$ by $t \in \mathbb{Z}$ with $S \subseteq \mathbb{N}$. -/
def intTranslateInter (t : ℤ) (Y S : Finset ℕ) : Finset ℕ :=
  S.filter (fun s : ℕ ↦ ∃ y ∈ Y, (s : ℤ) = t + (y : ℤ))

/-- Definitional unfolding of `intTranslateInter t Y S`. -/
lemma intTranslateInter_def (t : ℤ) (Y S : Finset ℕ) :
    intTranslateInter t Y S = S.filter (fun s : ℕ ↦ ∃ y ∈ Y, (s : ℤ) = t + (y : ℤ)) :=
  rfl

/-- Membership characterization for `intTranslateInter t Y S`. -/
@[simp, grind =]
theorem mem_intTranslateInter_iff {t : ℤ} {Y S : Finset ℕ} {s : ℕ} :
    s ∈ intTranslateInter t Y S ↔ s ∈ S ∧ ∃ y ∈ Y, (s : ℤ) = t + (y : ℤ) := by
  simp [intTranslateInter_def]

/-- Every integer shift-intersection `(t + Y) ∩ S` is a subset of `S`. -/
theorem intTranslateInter_subset_right (t : ℤ) (Y S : Finset ℕ) :
    intTranslateInter t Y S ⊆ S :=
  Finset.filter_subset _ S

/-- The finset of nonnegative integer translates `t + z` (cast back to `ℕ`) of elements `z ∈ Z`. -/
def intTranslateImage (t : ℤ) (Z : Finset ℕ) : Finset ℕ :=
  (Z.filter (fun z : ℕ ↦ 0 ≤ t + (z : ℤ))).image (fun z : ℕ ↦ (t + (z : ℤ)).toNat)

/-- Definitional unfolding of `intTranslateImage t Z`. -/
lemma intTranslateImage_def (t : ℤ) (Z : Finset ℕ) :
    intTranslateImage t Z =
      (Z.filter (fun z : ℕ ↦ 0 ≤ t + (z : ℤ))).image (fun z : ℕ ↦ (t + (z : ℤ)).toNat) :=
  rfl

/-- Membership characterization for `intTranslateImage t Z`. -/
@[simp, grind =]
theorem mem_intTranslateImage_iff {t : ℤ} {Z : Finset ℕ} {s : ℕ} :
    s ∈ intTranslateImage t Z ↔ ∃ z ∈ Z, (s : ℤ) = t + (z : ℤ) := by
  simp only [intTranslateImage_def, Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, ⟨hzZ, hz0⟩, rfl⟩
    exact ⟨z, hzZ, Int.toNat_of_nonneg hz0⟩
  · rintro ⟨z, hzZ, hs⟩
    have hz0 : 0 ≤ t + (z : ℤ) := by omega
    exact ⟨z, ⟨hzZ, hz0⟩, by omega⟩

/-- Reconstruction identity: `(t + Y) ∩ S` is uniquely determined by `t` and the subset
`Z = Y ∩ (S - t) ⊆ Y`. -/
theorem intTranslateInter_eq_intTranslateImage (t : ℤ) (Y S : Finset ℕ) :
    intTranslateInter t Y S =
      intTranslateImage t (Y.filter fun y : ℕ ↦ ∃ s ∈ S, (s : ℤ) = t + (y : ℤ)) := by
  ext s
  simp only [mem_intTranslateInter_iff, mem_intTranslateImage_iff, Finset.mem_filter]
  refine ⟨fun ⟨hsS, y, hyY, hsy⟩ ↦ ⟨y, ⟨hyY, s, hsS, hsy⟩, hsy⟩, ?_⟩
  rintro ⟨y, ⟨hyY, s', hs'S, hs'y⟩, hsy⟩
  have hss' : s = s' := by omega
  exact ⟨hss' ▸ hs'S, y, hyY, hsy⟩

/-- The pre-shifted subset `Y ∩ (S - t)` lies in the powerset `Y.powerset`. -/
theorem filter_exists_eq_add_mem_powerset (t : ℤ) (Y S : Finset ℕ) :
    (Y.filter fun y : ℕ ↦ ∃ s ∈ S, (s : ℤ) = t + (y : ℤ)) ∈ Y.powerset :=
  Finset.mem_powerset.mpr (Finset.filter_subset _ Y)

/-- Truncation-free predicate meaning $t + P \subseteq S$ in $\mathbb{Z}$ for $P, S \subseteq
\mathbb{N}$ and $t \in \mathbb{Z}$. -/
def IsIntTranslateSubset (t : ℤ) (P S : Finset ℕ) : Prop :=
  ∀ y ∈ P, ∃ s ∈ S, (s : ℤ) = t + (y : ℤ)

/-- Definitional unfolding of `IsIntTranslateSubset t P S`. -/
lemma isIntTranslateSubset_def (t : ℤ) (P S : Finset ℕ) :
    IsIntTranslateSubset t P S = ∀ y ∈ P, ∃ s ∈ S, (s : ℤ) = t + (y : ℤ) :=
  rfl

/-- Characterization of `IsIntTranslateSubset t P S`. -/
@[simp, grind =]
theorem isIntTranslateSubset_iff {t : ℤ} {P S : Finset ℕ} :
    IsIntTranslateSubset t P S ↔ ∀ y ∈ P, ∃ s ∈ S, (s : ℤ) = t + (y : ℤ) :=
  Iff.rfl

/-- Monotonicity of `IsIntTranslateSubset t P` in the target finset. -/
theorem IsIntTranslateSubset.mono_right {t : ℤ} {P S T : Finset ℕ}
    (h : IsIntTranslateSubset t P S) (hST : S ⊆ T) :
    IsIntTranslateSubset t P T := by
  intro y hy
  rcases h y hy with ⟨s, hsS, hs⟩
  exact ⟨s, hST hsS, hs⟩

/-- Any $k$-term progression $\{a, \dots, a + (k - 1)d\} \subseteq S$ is the integer translate by
$t = a - b \in \mathbb{Z}$ of $\{b, \dots, b + (k - 1)d\}$. -/
theorem isIntTranslateSubset_arithProgFinset_sub {k a b d : ℕ} {S : Finset ℕ}
    (hP : arithProgFinset k a d ⊆ S) :
    IsIntTranslateSubset ((a : ℤ) - (b : ℤ)) (arithProgFinset k b d) S := by
  intro y hy
  rcases mem_arithProgFinset_iff.mp hy with ⟨i, hi, rfl⟩
  refine ⟨a + i * d, arithProgFinset_subset_iff.mp hP i hi, ?_⟩
  push_cast
  ring

/-- If $P \subseteq Y$ and $t + P \subseteq S$, then $t + P \subseteq (t + Y) \cap S$. -/
theorem IsIntTranslateSubset.to_intTranslateInter {t : ℤ} {P Y S : Finset ℕ}
    (hPY : P ⊆ Y) (hPS : IsIntTranslateSubset t P S) :
    IsIntTranslateSubset t P (intTranslateInter t Y S) := by
  intro y hy
  rcases hPS y hy with ⟨s, hsS, hs⟩
  exact ⟨s, mem_intTranslateInter_iff.mpr ⟨hsS, y, hPY hy, hs⟩, hs⟩

/-- If $F \subseteq \mathbb{N}$ contains an integer translate $t + \{b, \dots, b + (k - 1)d\}$ with
$k \ge 2$ and $d > 0$, then $d \in \mathcal{D}_k(F)$. -/
theorem mem_arithProgDiffFinset_of_isIntTranslateSubset {k b d : ℕ} {t : ℤ} {F : Finset ℕ}
    (hk : 2 ≤ k) (hd : 0 < d) (h : IsIntTranslateSubset t (arithProgFinset k b d) F) :
    d ∈ arithProgDiffFinset k F := by
  have hb : b ∈ arithProgFinset k b d :=
    mem_arithProgFinset_iff.mpr ⟨0, by omega, by simp⟩
  rcases h b hb with ⟨a, _, ha⟩
  rw [mem_arithProgDiffFinset_iff_of_two_le hk]
  refine ⟨hd, a, arithProgFinset_subset_iff.mpr fun i hi ↦ ?_⟩
  have hbi : b + i * d ∈ arithProgFinset k b d :=
    mem_arithProgFinset_iff.mpr ⟨i, hi, rfl⟩
  rcases h (b + i * d) hbi with ⟨s, hsF, hs⟩
  have hsa : s = a + i * d := by
    have hcast : (s : ℤ) = ((a + i * d : ℕ) : ℤ) := by
      push_cast at hs ⊢
      linarith
    exact Nat.cast_injective hcast
  exact hsa ▸ hsF

/-! ### Random difference avoidance event and progression hypergraph bridge -/

/-- The event $\{D \subseteq \mathbb{N} \mid \exists S \subseteq [n],\; |S| \ge \delta n \land
\mathcal{D}_k(S) \cap D = \emptyset\}$ that a subset $D$ misses all common differences of $k$-term
arithmetic progressions inside some $\delta$-dense subset of $[n]$. -/
def avoidsRandomDiffsEvent (k n : ℕ) (δ : ℝ) : Set (Set ℕ) :=
  {D : Set ℕ |
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ δ * (n : ℝ) ≤ (#S : ℝ) ∧
      arithProgDiffSet k (S : Set ℕ) ∩ D = ∅}

/-- Definitional unfolding of `avoidsRandomDiffsEvent k n δ`. -/
lemma avoidsRandomDiffsEvent_def (k n : ℕ) (δ : ℝ) :
    avoidsRandomDiffsEvent k n δ =
      {D : Set ℕ |
        ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ δ * (n : ℝ) ≤ (#S : ℝ) ∧
          arithProgDiffSet k (S : Set ℕ) ∩ D = ∅} :=
  rfl

/-- Membership characterization for `avoidsRandomDiffsEvent k n δ`. -/
@[simp, grind =]
theorem mem_avoidsRandomDiffsEvent_iff {k n : ℕ} {δ : ℝ} {D : Set ℕ} :
    D ∈ avoidsRandomDiffsEvent k n δ ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ δ * (n : ℝ) ≤ (#S : ℝ) ∧
        arithProgDiffSet k (S : Set ℕ) ∩ D = ∅ :=
  Iff.rfl

/-- For $k \ge 2$, if every $\delta$-dense subset $S \subseteq [n]$ contains some fingerprint
$F \in \mathcal{F}$, then `avoidsRandomDiffsEvent k n δ` is covered by the finite union of
disjointness cylinders `{D | Disjoint (arithProgDiffFinset k F : Set ℕ) D}` over
$F \in \mathcal{F}$. -/
theorem avoidsRandomDiffsEvent_subset_biUnion {k n : ℕ} (hk : 2 ≤ k) {δ : ℝ}
    {ℱ : Finset (Finset ℕ)}
    (hcover : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n → δ * (n : ℝ) ≤ (#S : ℝ) → ∃ F ∈ ℱ, F ⊆ S) :
    avoidsRandomDiffsEvent k n δ ⊆
      ⋃ F ∈ ℱ, {D : Set ℕ | Disjoint (arithProgDiffFinset k F : Set ℕ) D} := by
  intro D hD
  rcases mem_avoidsRandomDiffsEvent_iff.mp hD with ⟨S, hS, hcard, hdisjS⟩
  rcases hcover S hS hcard with ⟨F, hFℱ, hFS⟩
  rw [arithProgDiffSet_inter_eq_empty_iff_disjoint hk] at hdisjS
  refine Set.mem_biUnion hFℱ ?_
  rw [Set.mem_ofPred_eq]
  exact Disjoint.mono_left (Finset.coe_subset.mpr (arithProgDiffFinset_mono hk hFS)) hdisjS

/-- For $k \ge 2$, `avoidsRandomDiffsEvent k n δ` is a measurable subset of `Set ℕ`. -/
theorem measurableSet_avoidsRandomDiffsEvent {k n : ℕ} (hk : 2 ≤ k) (δ : ℝ) :
    MeasurableSet (avoidsRandomDiffsEvent k n δ) := by
  classical
  let denseSubsets : Finset (Finset ℕ) :=
    (Finset.Icc 1 n).powerset.filter (fun S ↦ δ * (n : ℝ) ≤ (#S : ℝ))
  have heq : avoidsRandomDiffsEvent k n δ =
      ⋃ S ∈ denseSubsets, {D : Set ℕ | Disjoint (arithProgDiffFinset k S : Set ℕ) D} := by
    ext D
    simp only [mem_avoidsRandomDiffsEvent_iff, Set.mem_iUnion, Set.mem_ofPred_eq,
      Finset.mem_filter, Finset.mem_powerset, denseSubsets, exists_prop,
      arithProgDiffSet_inter_eq_empty_iff_disjoint hk]
    tauto
  rw [heq]
  exact denseSubsets.measurableSet_biUnion fun S _ ↦
    ProbabilityTheory.measurableSet_disjoint_finset (arithProgDiffFinset k S)

/-- The $k$-uniform progression hypergraph $\mathcal{H}_k$ on vertex type `↥(Finset.Icc 1 n)`,
whose hyperedges are the non-trivial $k$-term arithmetic progressions contained in $[n]$. -/
noncomputable def arithProgHypergraph (k n : ℕ) :
    TauCeti.UniformHypergraph k ↥(Finset.Icc 1 n) where
  edges := by
    classical
    exact (Finset.univ : Finset ↥(Finset.Icc 1 n)).powersetCard k |>.filter fun e ↦
      IsNontrivialArithProg k (e.map (Function.Embedding.subtype _))
  edge_card := by
    classical
    intro e he
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- Characterization of hyperedges of `arithProgHypergraph k n`. -/
@[simp, grind =]
theorem mem_arithProgHypergraph_edges_iff {k n : ℕ} {e : Finset ↥(Finset.Icc 1 n)} :
    e ∈ (arithProgHypergraph k n).edges ↔
      IsNontrivialArithProg k (e.map (Function.Embedding.subtype _)) := by
  classical
  change e ∈ (by
    classical
    exact (Finset.univ : Finset ↥(Finset.Icc 1 n)).powersetCard k |>.filter fun e ↦
      IsNontrivialArithProg k (e.map (Function.Embedding.subtype _))) ↔ _
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Finset.subset_univ e, ?_⟩, h⟩⟩
  have hcard := h.card_eq
  rwa [Finset.card_map] at hcard

/-- Induced hyperedges of `arithProgHypergraph k n` on $U \subseteq [n]$ are in bijection with
`arithProgsIn k (U.map (Function.Embedding.subtype _))`. -/
theorem card_induce_arithProgHypergraph_edges (k n : ℕ) (U : Finset ↥(Finset.Icc 1 n)) :
    #((arithProgHypergraph k n).induce U).edges =
      #(arithProgsIn k (U.map (Function.Embedding.subtype _))) := by
  refine Finset.card_bij (fun e _ ↦ e.map (Function.Embedding.subtype _)) ?_ ?_ ?_
  · intro e he
    rcases TauCeti.UniformHypergraph.mem_induce_edges_iff.mp he with ⟨heH, heU⟩
    exact mem_arithProgsIn_iff.mpr
      ⟨Finset.map_subset_map.mpr heU, mem_arithProgHypergraph_edges_iff.mp heH⟩
  · intro e₁ _ e₂ _ hEq
    exact Finset.map_injective (Function.Embedding.subtype _) hEq
  · intro P hP
    rcases mem_arithProgsIn_iff.mp hP with ⟨hPU, hAP⟩
    let e : Finset ↥(Finset.Icc 1 n) := U.filter (fun x : ↥(Finset.Icc 1 n) ↦ x.1 ∈ P)
    have hmap : e.map (Function.Embedding.subtype _) = P := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype, e]
      refine ⟨?_, fun hm ↦ ?_⟩
      · rintro ⟨x, ⟨_, hxP⟩, rfl⟩
        exact hxP
      · rcases Finset.mem_map.mp (hPU hm) with ⟨x, hxU, rfl⟩
        exact ⟨x, ⟨hxU, hm⟩, rfl⟩
    refine ⟨e, ?_, hmap⟩
    refine TauCeti.UniformHypergraph.mem_induce_edges_iff.mpr ⟨?_, Finset.filter_subset _ U⟩
    rw [mem_arithProgHypergraph_edges_iff, hmap]
    exact hAP

/-- The subhypergraph $\mathcal{H}_{k, D}$ of $\mathcal{H}_k$ on `↥(Finset.Icc 1 n)` retaining the
non-trivial $k$-term arithmetic progressions whose common difference lies in $D \subseteq
\mathbb{N}$. -/
noncomputable def randomArithProgHypergraph (k n : ℕ) (D : Set ℕ) :
    TauCeti.UniformHypergraph k ↥(Finset.Icc 1 n) where
  edges := by
    classical
    exact (arithProgHypergraph k n).edges.filter fun e ↦
      ∃ a d : ℕ, 0 < d ∧ d ∈ D ∧
        e.map (Function.Embedding.subtype _) = arithProgFinset k a d
  edge_card := by
    classical
    intro e he
    exact (arithProgHypergraph k n).edge_card e (Finset.mem_filter.mp he).1

/-- Characterization of hyperedges of `randomArithProgHypergraph k n D`. -/
@[simp, grind =]
theorem mem_randomArithProgHypergraph_edges_iff {k n : ℕ} {D : Set ℕ}
    {e : Finset ↥(Finset.Icc 1 n)} :
    e ∈ (randomArithProgHypergraph k n D).edges ↔
      ∃ a d : ℕ, 0 < d ∧ d ∈ D ∧
        e.map (Function.Embedding.subtype _) = arithProgFinset k a d := by
  classical
  change e ∈ (by
    classical
    exact (arithProgHypergraph k n).edges.filter fun e ↦
      ∃ a d : ℕ, 0 < d ∧ d ∈ D ∧
        e.map (Function.Embedding.subtype _) = arithProgFinset k a d) ↔ _
  rw [Finset.mem_filter, mem_arithProgHypergraph_edges_iff]
  exact ⟨fun h ↦ h.2, fun ⟨a, d, hd, hdD, heq⟩ ↦ ⟨⟨a, d, hd, heq⟩, a, d, hd, hdD, heq⟩⟩

/-- Every hyperedge of `randomArithProgHypergraph k n D` is a hyperedge of
`arithProgHypergraph k n`. -/
theorem randomArithProgHypergraph_edges_subset (k n : ℕ) (D : Set ℕ) :
    (randomArithProgHypergraph k n D).edges ⊆ (arithProgHypergraph k n).edges := by
  intro e he
  rcases mem_randomArithProgHypergraph_edges_iff.mp he with ⟨a, d, hd, _, heq⟩
  exact mem_arithProgHypergraph_edges_iff.mpr ⟨a, d, hd, heq⟩

/-- Hypergraph independence reformulation of `avoidsRandomDiffsEvent k n δ`: $D$ belongs to
`avoidsRandomDiffsEvent k n δ` if and only if `randomArithProgHypergraph k n D` admits a vertex
subset $U \subseteq [n]$ of size at least $\delta n$ inducing no hyperedges. -/
theorem mem_avoidsRandomDiffsEvent_iff_exists_induce_edges_eq_empty {k n : ℕ} (δ : ℝ)
    (D : Set ℕ) :
    D ∈ avoidsRandomDiffsEvent k n δ ↔
      ∃ U : Finset ↥(Finset.Icc 1 n),
        δ * (n : ℝ) ≤ (#U : ℝ) ∧
          ((randomArithProgHypergraph k n D).induce U).edges = ∅ := by
  rw [mem_avoidsRandomDiffsEvent_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, hcard, hdisj⟩
    let U : Finset ↥(Finset.Icc 1 n) := S.subtype (· ∈ Finset.Icc 1 n)
    have hmap : U.map (Function.Embedding.subtype _) = S := by
      rw [Finset.subtype_map, Finset.filter_eq_self.mpr hS]
    have hcardU : #U = #S := by
      rw [← hmap, Finset.card_map]
    refine ⟨U, hcardU.symm ▸ hcard, Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_⟩
    rcases TauCeti.UniformHypergraph.mem_induce_edges_iff.mp he with ⟨heH, heU⟩
    rcases mem_randomArithProgHypergraph_edges_iff.mp heH with ⟨a, d, hd, hdD, heq⟩
    have hsubS : arithProgFinset k a d ⊆ S := by
      rw [← heq, ← hmap]
      exact Finset.map_subset_map.mpr heU
    have hdDiff : d ∈ arithProgDiffSet k (S : Set ℕ) :=
      ⟨hd, a, fun i hi ↦ arithProgFinset_subset_iff.mp hsubS i hi⟩
    have hmem : d ∈ arithProgDiffSet k (S : Set ℕ) ∩ D := ⟨hdDiff, hdD⟩
    rw [hdisj] at hmem
    exact hmem
  · rintro ⟨U, hcard, hempty⟩
    let S : Finset ℕ := U.map (Function.Embedding.subtype _)
    have hS : S ⊆ Finset.Icc 1 n := by
      intro m hm
      rcases Finset.mem_map.mp hm with ⟨x, _, rfl⟩
      exact x.2
    have hcardS : #S = #U := Finset.card_map _
    refine ⟨S, hS, hcardS.symm ▸ hcard, Set.eq_empty_iff_forall_notMem.mpr fun d hd ↦ ?_⟩
    rcases hd with ⟨⟨hd0, a, ha⟩, hdD⟩
    have hsubS : arithProgFinset k a d ⊆ S := arithProgFinset_subset_iff.mpr ha
    let e : Finset ↥(Finset.Icc 1 n) :=
      U.filter (fun x : ↥(Finset.Icc 1 n) ↦ x.1 ∈ arithProgFinset k a d)
    have hemap : e.map (Function.Embedding.subtype _) = arithProgFinset k a d := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Function.Embedding.coe_subtype, e]
      refine ⟨?_, fun hm ↦ ?_⟩
      · rintro ⟨x, ⟨_, hxP⟩, rfl⟩
        exact hxP
      · rcases Finset.mem_map.mp (hsubS hm) with ⟨x, hxU, rfl⟩
        exact ⟨x, ⟨hxU, hm⟩, rfl⟩
    have heInd : e ∈ ((randomArithProgHypergraph k n D).induce U).edges :=
      TauCeti.UniformHypergraph.mem_induce_edges_iff.mpr
        ⟨mem_randomArithProgHypergraph_edges_iff.mpr ⟨a, d, hd0, hdD, hemap⟩,
          Finset.filter_subset _ U⟩
    rw [hempty] at heInd
    exact Finset.notMem_empty e heInd

/-- Equivalent strong-independent-set formulation of
`mem_avoidsRandomDiffsEvent_iff_exists_induce_edges_eq_empty`. -/
theorem mem_avoidsRandomDiffsEvent_iff_exists_isStrongIndep {k n : ℕ} (δ : ℝ) (D : Set ℕ) :
    D ∈ avoidsRandomDiffsEvent k n δ ↔
      ∃ U : Finset ↥(Finset.Icc 1 n),
        δ * (n : ℝ) ≤ (#U : ℝ) ∧
          (randomArithProgHypergraph k n D).IsStrongIndep U := by
  simp_rw [← TauCeti.UniformHypergraph.isStrongIndep_induce_edges_eq_empty_iff]
  exact mem_avoidsRandomDiffsEvent_iff_exists_induce_edges_eq_empty δ D

/-! ### Difference-set characterization for $k = 2$ and the $\sqrt{n}$ lower bound -/

/-- Containing a $2$-term arithmetic progression of common difference $d$ for every $d \in [n]$ is
equivalent to $[n] \subseteq Y - Y$ in $\mathbb{Z}$. -/
theorem two_ap_diffs_iff_Icc_subset_sub (n : ℕ) (Y : Finset ℕ) :
    (∀ d ∈ Finset.Icc 1 n, d ∈ arithProgDiffFinset 2 Y) ↔
      ∀ d ∈ Finset.Icc 1 n, ∃ x ∈ Y, ∃ y ∈ Y, (x : ℤ) - (y : ℤ) = (d : ℤ) := by
  refine forall₂_congr fun d hd ↦ ?_
  have hd0 : 0 < d := by
    have h1 := (Finset.mem_Icc.mp hd).1
    omega
  rw [mem_arithProgDiffFinset_iff_of_two_le (by decide : 2 ≤ 2)]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, a, ha⟩
    rw [arithProgFinset_two_left] at ha
    have haY : a ∈ Y := ha (by simp)
    have hadY : a + d ∈ Y := ha (by simp)
    exact ⟨a + d, hadY, a, haY, by push_cast; ring⟩
  · rintro ⟨x, hxY, y, hyY, hxy⟩
    have hx : x = y + d := by omega
    refine ⟨hd0, y, ?_⟩
    rw [arithProgFinset_two_left, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hyY, hx ▸ hxY⟩

/-- If $k \ge 2$ and $Y \subseteq \mathbb{N}$ contains a $k$-term arithmetic progression of common
difference $d$ for every $d \in [n]$, then $\sqrt{n} \le |Y|$. -/
theorem sqrt_le_card_of_Icc_subset_arithProgDiffFinset {k n : ℕ} (hk : 2 ≤ k) {Y : Finset ℕ}
    (h : ∀ d ∈ Finset.Icc 1 n, d ∈ arithProgDiffFinset k Y) :
    Real.sqrt (n : ℝ) ≤ (#Y : ℝ) := by
  refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
  have hsub : (Finset.Icc 1 n).image (fun d : ℕ ↦ (d : ℤ)) ⊆
      (Y ×ˢ Y).image (fun p : ℕ × ℕ ↦ (p.2 : ℤ) - (p.1 : ℤ)) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨d, hdIcc, rfl⟩
    rcases (mem_arithProgDiffFinset_iff_of_two_le hk).mp (h d hdIcc) with ⟨_, a, ha⟩
    have ha0 : a ∈ Y := by
      have h0 : 0 < k := by omega
      simpa using arithProgFinset_subset_iff.mp ha 0 h0
    have ha1 : a + d ∈ Y := by
      simpa using arithProgFinset_subset_iff.mp ha 1 hk
    refine Finset.mem_image.mpr ⟨(a, a + d), Finset.mem_product.mpr ⟨ha0, ha1⟩, ?_⟩
    push_cast
    ring
  have hcard : n ≤ #Y ^ 2 := by
    calc
      n = #(Finset.Icc 1 n) := by rw [Nat.card_Icc]; omega
      _ = #((Finset.Icc 1 n).image (fun d : ℕ ↦ (d : ℤ))) :=
        (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ #((Y ×ˢ Y).image (fun p : ℕ × ℕ ↦ (p.2 : ℤ) - (p.1 : ℤ))) :=
        Finset.card_le_card hsub
      _ ≤ #(Y ×ˢ Y) := Finset.card_image_le
      _ = #Y * #Y := Finset.card_product Y Y
      _ = #Y ^ 2 := (sq #Y).symm
  exact_mod_cast hcard

end Papers.arxiv_2610_18859
