module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Ghazi, Jawad Nasser, Flavio Calmon,
   and Ibrahim Issa, "Sort, Partition, Randomize: Optimal Binary Hypothesis Testing under Local
   Differential Privacy", arXiv:2606.07443 (v1), https://arxiv.org/abs/2606.07443v1. Original
   paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.InformationTheory.FDivergence.Basic
public import Papers.arxiv_2606_07443.Defs

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Likelihood-Ratio Reduction and Discrete $f$-Divergence Bridges

This module establishes the likelihood-ratio tie/zero-mass reduction from arbitrary finite input
alphabets to strictly ordered canonical alphabets `Fin k`, together with discrete Csiszár
$f$-divergence convexity, nonnegativity, and measure-theoretic bridges:

1. **Strict extended likelihood-ratio ordering and alphabet reduction**:
   `Papers.arxiv_2606_07443.IsStrictLROrdered`, `Papers.arxiv_2606_07443.IsLRSorted`, and
   `Papers.arxiv_2606_07443.exists_strictLROrdered_reduction`.
2. **Discrete $f$-divergence and measure-theoretic bridge**:
   `Papers.arxiv_2606_07443.discreteFDiv`,
   `Papers.arxiv_2606_07443.discreteFDiv_convex_combo`,
   `Papers.arxiv_2606_07443.discreteFDiv_convex_on_jointRange`,
   `Papers.arxiv_2606_07443.discreteFDiv_nonneg`,
   `Papers.arxiv_2606_07443.discreteFDiv_nonneg_of_pos_support`,
   `Papers.arxiv_2606_07443.fDiv_toPMF_eq_ofReal_discreteFDiv_of_pos_support`,
   `Papers.arxiv_2606_07443.fDiv_toPMF_eq_ofReal_discreteFDiv`, and
   `Papers.arxiv_2606_07443.fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange`.

## Main declarations

- `Papers.arxiv_2606_07443.IsStrictLROrdered`, `Papers.arxiv_2606_07443.IsLRSorted`,
  `Papers.arxiv_2606_07443.exists_strictLROrdered_reduction`: strict extended likelihood-ratio
  order and reduction of arbitrary finite alphabets by merging ties and deleting zero-mass symbols.
- `Papers.arxiv_2606_07443.discreteFDiv`,
  `Papers.arxiv_2606_07443.discreteFDiv_convex_on_jointRange`,
  `Papers.arxiv_2606_07443.discreteFDiv_nonneg`: discrete $f$-divergence, joint-range
  convexity, and nonnegativity.
- `Papers.arxiv_2606_07443.fDiv_toPMF_eq_ofReal_discreteFDiv`,
  `Papers.arxiv_2606_07443.fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange`: exact bridges from
  `InformationTheory.fDiv` on induced `PMF` measures to `discreteFDiv`.

## Source correspondence

From `arXiv:2606.07443v1` (`sections/01_introduction.tex` and
`sections/02_setup_and_spr.tex`), proved under standard Lean
axioms:
- Section 1 (`eq:core-formulation`): `discreteFDiv`, `fDiv_toPMF_eq_ofReal_discreteFDiv`,
  `fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange`.
- Section 2, Likelihood-ratio ordering and reduction of ties: `IsStrictLROrdered`, `IsLRSorted`,
  `exists_strictLROrdered_reduction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07443

open scoped BigOperators ENNReal
open InformationTheory MeasureTheory ProbabilityTheory Set

section LikelihoodRatioOrderAndReduction

/-- Strict extended likelihood-ratio ordering on `Fin k`: every symbol has nonzero mass under at
least one hypothesis ($p_i \ne 0 \lor q_i \ne 0$) and $p_i q_j < p_j q_i$ for all $i < j$. -/
def IsStrictLROrdered {k : ℕ} (p q : Fin k → ℝ) : Prop :=
  (∀ i : Fin k, p i ≠ 0 ∨ q i ≠ 0) ∧ ∀ i j : Fin k, i < j → p i * q j < p j * q i

/-- Unfolding formula for `Papers.arxiv_2606_07443.IsStrictLROrdered`. -/
lemma isStrictLROrdered_def {k : ℕ} (p q : Fin k → ℝ) :
    IsStrictLROrdered p q =
      ((∀ i : Fin k, p i ≠ 0 ∨ q i ≠ 0) ∧ ∀ i j : Fin k, i < j → p i * q j < p j * q i) := by
  rfl

/-- Characterization of `Papers.arxiv_2606_07443.IsStrictLROrdered`. -/
@[simp, grind =]
lemma isStrictLROrdered_iff {k : ℕ} {p q : Fin k → ℝ} :
    IsStrictLROrdered p q ↔
      (∀ i : Fin k, p i ≠ 0 ∨ q i ≠ 0) ∧ ∀ i j : Fin k, i < j → p i * q j < p j * q i := by
  rfl

/-- Under `IsStrictLROrdered p q` for nonnegative $p, q$, every index $i$ strictly below some $j$
has $q_i > 0$. -/
lemma IsStrictLROrdered.q_pos_of_lt {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (hlr : IsStrictLROrdered p q)
    {i j : Fin k} (hij : i < j) : 0 < q i := by
  by_contra! hle
  have hqi0 : q i = 0 := le_antisymm hle (hq i)
  have hlt := hlr.2 i j hij
  rw [hqi0, mul_zero] at hlt
  linarith [mul_nonneg (hp i) (hq j)]

/-- Under `IsStrictLROrdered p q` for nonnegative $p$, if $q_i = 0$ then $p_i > 0$. -/
lemma IsStrictLROrdered.p_pos_of_q_eq_zero {k : ℕ} {p q : Fin k → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hlr : IsStrictLROrdered p q) {i : Fin k} (hqi : q i = 0) :
    0 < p i := by
  have hne : p i ≠ 0 := (hlr.1 i).resolve_right (not_not.mpr hqi)
  exact lt_of_le_of_ne (hp i) hne.symm

/-- Non-strict likelihood-ratio sortedness on `Fin k`: $p_i q_j \le p_j q_i$ for all $i < j$. -/
def IsLRSorted {k : ℕ} (p q : Fin k → ℝ) : Prop :=
  ∀ i j : Fin k, i < j → p i * q j ≤ p j * q i

/-- Unfolding formula for `Papers.arxiv_2606_07443.IsLRSorted`. -/
lemma isLRSorted_def {k : ℕ} (p q : Fin k → ℝ) :
    IsLRSorted p q = (∀ i j : Fin k, i < j → p i * q j ≤ p j * q i) := by rfl

/-- Characterization of `Papers.arxiv_2606_07443.IsLRSorted`. -/
@[simp, grind =]
lemma isLRSorted_iff {k : ℕ} {p q : Fin k → ℝ} :
    IsLRSorted p q ↔ ∀ i j : Fin k, i < j → p i * q j ≤ p j * q i := by rfl

/-- Every strictly LR-ordered pair is non-strictly LR-sorted. -/
lemma IsStrictLROrdered.isLRSorted {k : ℕ} {p q : Fin k → ℝ} (hlr : IsStrictLROrdered p q) :
    IsLRSorted p q := fun i j hij ↦ (hlr.2 i j hij).le

/-- **Reduction of ties and zero-mass symbols**: given any finite alphabet $X$ and probability
distributions $P_0, P_1$ on $X$, deleting symbols with $P_0(x) = P_1(x) = 0$ and merging symbols
with equal extended likelihood ratio produces $k \ge 1$, reduced probability distributions $p, q$
on $\mathrm{Fin}\,k$ in strict extended likelihood-ratio order, a surjection
$\varphi : X \to \mathrm{Fin}\,k$, and a likelihood-ratio-sorting equivalence
$\sigma : \mathrm{Fin}\,|X| \simeq X$ that preserves
$\varepsilon$-LDP channels, joint ranges, and SPR partitions. -/
theorem exists_strictLROrdered_reduction {X : Type*} [Fintype X] {P₀ P₁ : X → ℝ}
    (hP₀ : IsProbDist P₀) (hP₁ : IsProbDist P₁) :
    ∃ (k : ℕ) (_ : 0 < k) (p q : Fin k → ℝ) (φ : X → Fin k)
      (σ : Fin (Fintype.card X) ≃ X),
      IsProbDist p ∧ IsProbDist q ∧ IsStrictLROrdered p q ∧
      Function.Surjective φ ∧
      IsLRSorted (P₀ ∘ σ) (P₁ ∘ σ) ∧
      (∀ i : Fin k, p i = ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = i), P₀ x) ∧
      (∀ i : Fin k, q i = ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = i), P₁ x) ∧
      (∀ (Y : Type*) [Fintype Y] (ε : ℝ),
        (∀ Q ∈ ldpChannelSet X Y ε, ∃ Q' ∈ ldpChannelSet (Fin k) Y ε,
          pushforwardDist Q' p = pushforwardDist Q P₀ ∧
          pushforwardDist Q' q = pushforwardDist Q P₁) ∧
        (∀ Q' ∈ ldpChannelSet (Fin k) Y ε,
          (fun x y ↦ Q' (φ x) y) ∈ ldpChannelSet X Y ε ∧
          pushforwardDist (fun x y ↦ Q' (φ x) y) P₀ = pushforwardDist Q' p ∧
          pushforwardDist (fun x y ↦ Q' (φ x) y) P₁ = pushforwardDist Q' q) ∧
        jointRange ε P₀ P₁ Y = jointRange ε p q Y) ∧
      (∀ (s : ℕ) (π' : LRPartition k s), ∃ π : LRPartition (Fintype.card X) s,
        (∀ ε : ℝ, ∀ i j, sprChannel ε π i j = sprChannel ε π' (φ (σ i)) j) ∧
        (∀ ε : ℝ,
          pushforwardDist (sprChannel ε π) (P₀ ∘ σ) = pushforwardDist (sprChannel ε π') p ∧
          pushforwardDist (sprChannel ε π) (P₁ ∘ σ) = pushforwardDist (sprChannel ε π') q)) := by
  classical
  let S : Finset X := Finset.univ.filter (fun x ↦ P₀ x ≠ 0 ∨ P₁ x ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hP₀.exists_pos
    exact ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, Or.inl hx₀.ne'⟩⟩
  have hsum_pos : ∀ x ∈ S, 0 < P₀ x + P₁ x := by
    intro x hx
    have hmem := (Finset.mem_filter.mp hx).2
    rcases hmem with h0 | h1
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hP₀.nonneg x) h0.symm) (hP₁.nonneg x)
    · exact add_pos_of_nonneg_of_pos (hP₀.nonneg x) (lt_of_le_of_ne (hP₁.nonneg x) h1.symm)
  let score : X → ℝ := fun x ↦ P₀ x / (P₀ x + P₁ x)
  have hscore_lt : ∀ x ∈ S, ∀ y ∈ S, score x < score y ↔ P₀ x * P₁ y < P₀ y * P₁ x := by
    intro x hx y hy
    dsimp [score]
    rw [div_lt_div_iff₀ (hsum_pos x hx) (hsum_pos y hy)]
    constructor <;> intro h <;> linarith
  have hscore_eq : ∀ x ∈ S, ∀ y ∈ S, score x = score y ↔ P₀ x * P₁ y = P₀ y * P₁ x := by
    intro x hx y hy
    dsimp [score]
    rw [div_eq_div_iff (hsum_pos x hx).ne' (hsum_pos y hy).ne']
    constructor <;> intro h <;> linarith
  let scores : Finset ℝ := S.image score
  have hscores_ne : scores.Nonempty := hS_ne.image score
  let vals : List ℝ := scores.sort (· ≤ ·)
  let k : ℕ := vals.length
  have hk : 0 < k := by
    have hne : vals ≠ [] := by
      intro hnil
      obtain ⟨r, hr⟩ := hscores_ne
      have : r ∈ vals := (Finset.mem_sort (· ≤ ·)).mpr hr
      rw [hnil] at this
      simp at this
    exact List.length_pos_iff.mpr hne
  let valAt : Fin k → ℝ := fun i ↦ vals[i.1]
  have hvals_strict : ∀ i j : Fin k, i < j → valAt i < valAt j := by
    intro i j hij
    have hle : valAt i ≤ valAt j :=
      List.pairwise_iff_getElem.mp (scores.pairwise_sort (· ≤ ·)) i.1 j.1 i.2 j.2 hij
    have hne : valAt i ≠ valAt j := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff (scores.sort_nodup (· ≤ ·))).mp heq
      exact hij.ne (Fin.ext hidx)
    exact lt_of_le_of_ne hle hne
  have hvals_inj : Function.Injective valAt := by
    intro i j heq
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (hvals_strict i j hlt).ne
    · rfl
    · exact absurd heq.symm (hvals_strict j i hgt).ne
  have hmem_vals : ∀ x ∈ S, ∃ i : Fin k, valAt i = score x := by
    intro x hx
    have hmem : score x ∈ vals := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem score hx)
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨⟨idx, hidx⟩, hget⟩
  let φ : X → Fin k := fun x ↦ if hx : x ∈ S then (hmem_vals x hx).choose else ⟨0, hk⟩
  have hφ_spec : ∀ x ∈ S, valAt (φ x) = score x := by
    intro x hx
    simp only [φ, dite_eq_left hx]
    exact (hmem_vals x hx).choose_spec
  have hφ_surj : Function.Surjective φ := by
    intro i
    have hmem : valAt i ∈ scores := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.2)
    obtain ⟨x, hxS, hxscore⟩ := Finset.mem_image.mp hmem
    refine ⟨x, hvals_inj ?_⟩
    rw [hφ_spec x hxS, hxscore]
  let p : Fin k → ℝ := fun i ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = i), P₀ x
  let q : Fin k → ℝ := fun i ↦ ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = i), P₁ x
  have hp_dist : IsProbDist p := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ Finset.sum_nonneg fun x _ ↦ hP₀.nonneg x, ?_⟩
    have hpart := Finset.sum_fiberwise Finset.univ φ P₀
    simpa [p, hP₀.sum_eq_one] using hpart
  have hq_dist : IsProbDist q := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ Finset.sum_nonneg fun x _ ↦ hP₁.nonneg x, ?_⟩
    have hpart := Finset.sum_fiberwise Finset.univ φ P₁
    simpa [q, hP₁.sum_eq_one] using hpart
  have hpq_score : ∀ i : Fin k, 0 < p i + q i ∧ p i / (p i + q i) = valAt i := by
    intro i
    have hmem_scores : valAt i ∈ scores := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem i.2)
    obtain ⟨x₁, hx₁S, hx₁score⟩ := Finset.mem_image.mp hmem_scores
    have hx₁φ : φ x₁ = i := hvals_inj (by rw [hφ_spec x₁ hx₁S, hx₁score])
    have hx₁_fib : x₁ ∈ Finset.univ.filter (fun x ↦ φ x = i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x₁, hx₁φ⟩
    have hp_ge : P₀ x₁ ≤ p i :=
      Finset.single_le_sum (fun x _ ↦ hP₀.nonneg x) hx₁_fib
    have hq_ge : P₁ x₁ ≤ q i :=
      Finset.single_le_sum (fun x _ ↦ hP₁.nonneg x) hx₁_fib
    have hpq_pos : 0 < p i + q i := lt_of_lt_of_le (hsum_pos x₁ hx₁S) (add_le_add hp_ge hq_ge)
    refine ⟨hpq_pos, ?_⟩
    rw [div_eq_iff hpq_pos.ne']
    have hrel : p i = valAt i * (p i + q i) := by
      simp only [p, q, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxφ : φ x = i := (Finset.mem_filter.mp hx).2
      by_cases hxS : x ∈ S
      · have hsc : P₀ x / (P₀ x + P₁ x) = valAt i := by
          change score x = valAt i
          rw [← hφ_spec x hxS, hxφ]
        exact (div_eq_iff (hsum_pos x hxS).ne').mp hsc
      · have hnot : ¬ (P₀ x ≠ 0 ∨ P₁ x ≠ 0) :=
          fun h ↦ hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        push Not at hnot
        simp [hnot.1, hnot.2]
    exact hrel
  have hlr : IsStrictLROrdered p q := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · by_contra! hzero
      linarith [(hpq_score i).1, hzero.1, hzero.2]
    · have hi := hpq_score i
      have hj := hpq_score j
      have hlt : p i / (p i + q i) < p j / (p j + q j) := by
        rw [hi.2, hj.2]
        exact hvals_strict i j hij
      rw [div_lt_div_iff₀ hi.1 hj.1] at hlt
      linarith
  let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
  let perm := Tuple.sort (φ ∘ e)
  let σ : Fin (Fintype.card X) ≃ X := perm.trans e
  have hφσ_mono : Monotone (φ ∘ σ) := Tuple.monotone_sort (φ ∘ e)
  have hσ_sorted : IsLRSorted (P₀ ∘ σ) (P₁ ∘ σ) := by
    intro i j hij
    simp only [Function.comp_apply]
    by_cases hiS : σ i ∈ S
    · by_cases hjS : σ j ∈ S
      · have hle : φ (σ i) ≤ φ (σ j) := hφσ_mono hij.le
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hsc : score (σ i) = score (σ j) := by
            rw [← hφ_spec (σ i) hiS, ← hφ_spec (σ j) hjS, heq]
          exact ((hscore_eq (σ i) hiS (σ j) hjS).mp hsc).le
        · have hsc : score (σ i) < score (σ j) := by
            rw [← hφ_spec (σ i) hiS, ← hφ_spec (σ j) hjS]
            exact hvals_strict _ _ hlt
          exact ((hscore_lt (σ i) hiS (σ j) hjS).mp hsc).le
      · have hnot : ¬ (P₀ (σ j) ≠ 0 ∨ P₁ (σ j) ≠ 0) :=
          fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        push Not at hnot
        simp [hnot.1, hnot.2]
    · have hnot : ¬ (P₀ (σ i) ≠ 0 ∨ P₁ (σ i) ≠ 0) :=
        fun h ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push Not at hnot
      simp [hnot.1, hnot.2]
  refine ⟨k, hk, p, q, φ, σ, hp_dist, hq_dist, hlr, hφ_surj, hσ_sorted,
    fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_⟩
  · intro Y _ ε
    have hlift : ∀ Q' ∈ ldpChannelSet (Fin k) Y ε,
        (fun x y ↦ Q' (φ x) y) ∈ ldpChannelSet X Y ε ∧
        pushforwardDist (fun x y ↦ Q' (φ x) y) P₀ = pushforwardDist Q' p ∧
        pushforwardDist (fun x y ↦ Q' (φ x) y) P₁ = pushforwardDist Q' q := by
      intro Q' hQ'
      rw [mem_ldpChannelSet_iff, isLDPChannel_iff] at hQ'
      refine ⟨mem_ldpChannelSet_iff.mpr ⟨fun x ↦ hQ'.1 (φ x),
        isLDPChannel_iff.mpr fun x x' y ↦ hQ'.2 (φ x) (φ x') y⟩, ?_, ?_⟩
      · ext y
        simp only [pushforwardDist_apply, p, Finset.sum_mul]
        rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₀ x * Q' (φ x) y)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
      · ext y
        simp only [pushforwardDist_apply, q, Finset.sum_mul]
        rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₁ x * Q' (φ x) y)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    have hred : ∀ Q ∈ ldpChannelSet X Y ε, ∃ Q' ∈ ldpChannelSet (Fin k) Y ε,
        pushforwardDist Q' p = pushforwardDist Q P₀ ∧
        pushforwardDist Q' q = pushforwardDist Q P₁ := by
      intro Q hQ
      rw [mem_ldpChannelSet_iff, isLDPChannel_iff] at hQ
      let Q' : Fin k → Y → ℝ := fun i y ↦
        (∑ x ∈ Finset.univ.filter (fun x ↦ φ x = i), (P₀ x + P₁ x) * Q x y) / (p i + q i)
      have hden_pos : ∀ i : Fin k, 0 < p i + q i := fun i ↦ (hpq_score i).1
      have hsum_pq : ∀ i : Fin k,
          ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = i), (P₀ x + P₁ x) = p i + q i := by
        intro i
        simp only [p, q, Finset.sum_add_distrib]
      have hQ'_mem : Q' ∈ ldpChannelSet (Fin k) Y ε := by
        rw [mem_ldpChannelSet_iff, isLDPChannel_iff]
        refine ⟨?_, ?_⟩
        · rw [InformationTheory.isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
          refine ⟨fun i y ↦ div_nonneg (Finset.sum_nonneg fun x _ ↦
            mul_nonneg (add_nonneg (hP₀.nonneg x) (hP₁.nonneg x)) (hQ.1.nonneg x y))
            (hden_pos i).le, fun i ↦ ?_⟩
          simp only [Q', ← Finset.sum_div]
          rw [div_eq_one_iff_eq (hden_pos i).ne', Finset.sum_comm]
          simp_rw [← Finset.mul_sum, hQ.1.sum_eq_one, mul_one]
          exact hsum_pq i
        · intro i i' y
          dsimp [Q']
          rw [div_le_iff₀ (hden_pos i), mul_comm _ (p i + q i), ← mul_assoc, ← mul_div_assoc,
            le_div_iff₀ (hden_pos i')]
          have hbound : ∀ x ∈ Finset.univ.filter (fun x ↦ φ x = i),
              ∀ x' ∈ Finset.univ.filter (fun x' ↦ φ x' = i'),
              Q x y ≤ Real.exp ε * Q x' y := fun x _ x' _ ↦ hQ.2 x x' y
          calc
            (∑ x ∈ Finset.univ.filter (fun x ↦ φ x = i), (P₀ x + P₁ x) * Q x y) * (p i' + q i') =
                ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = i),
                  ∑ x' ∈ Finset.univ.filter (fun x' ↦ φ x' = i'),
                    (P₀ x + P₁ x) * (P₀ x' + P₁ x') * Q x y := by
              rw [← hsum_pq i', Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x' _ ↦ by ring
            _ ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ φ x = i),
                  ∑ x' ∈ Finset.univ.filter (fun x' ↦ φ x' = i'),
                    (P₀ x + P₁ x) * (P₀ x' + P₁ x') * (Real.exp ε * Q x' y) := by
              refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun x' hx' ↦ ?_
              exact mul_le_mul_of_nonneg_left (hbound x hx x' hx')
                (mul_nonneg (add_nonneg (hP₀.nonneg x) (hP₁.nonneg x))
                  (add_nonneg (hP₀.nonneg x') (hP₁.nonneg x')))
            _ = (p i + q i) * (Real.exp ε *
                  ∑ x' ∈ Finset.univ.filter (fun x' ↦ φ x' = i'), (P₀ x' + P₁ x') * Q x' y) := by
              rw [← hsum_pq i, Finset.sum_comm]
              simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
              ring
            _ = ((p i + q i) * Real.exp ε) *
                  ∑ x' ∈ Finset.univ.filter (fun x' ↦ φ x' = i'), (P₀ x' + P₁ x') * Q x' y := by
              rw [mul_assoc]
      have hmatch : ∀ i : Fin k, ∀ x ∈ Finset.univ.filter (fun x ↦ φ x = i),
          p i * (P₀ x + P₁ x) = (p i + q i) * P₀ x ∧
          q i * (P₀ x + P₁ x) = (p i + q i) * P₁ x := by
        intro i x hx
        have hxφ : φ x = i := (Finset.mem_filter.mp hx).2
        by_cases hxS : x ∈ S
        · have hsc : P₀ x / (P₀ x + P₁ x) = p i / (p i + q i) := by
            change score x = p i / (p i + q i)
            rw [← hφ_spec x hxS, hxφ, (hpq_score i).2]
          have hcross : P₀ x * (p i + q i) = p i * (P₀ x + P₁ x) :=
            (div_eq_div_iff (hsum_pos x hxS).ne' (hden_pos i).ne').mp hsc
          exact ⟨by linarith, by linarith⟩
        · have hnot : ¬ (P₀ x ≠ 0 ∨ P₁ x ≠ 0) :=
            fun h ↦ hxS (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
          push Not at hnot
          simp [hnot.1, hnot.2]
      refine ⟨Q', hQ'_mem, ?_, ?_⟩
      · ext y
        simp only [pushforwardDist_apply, Q']
        rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₀ x * Q x y)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_div_assoc', div_eq_iff (hden_pos i).ne', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have h1 := (hmatch i x hx).1
        calc
          p i * ((P₀ x + P₁ x) * Q x y) = (p i * (P₀ x + P₁ x)) * Q x y := by ring
          _ = ((p i + q i) * P₀ x) * Q x y := by rw [h1]
          _ = P₀ x * Q x y * (p i + q i) := by ring
      · ext y
        simp only [pushforwardDist_apply, Q']
        rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₁ x * Q x y)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_div_assoc', div_eq_iff (hden_pos i).ne', Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have h2 := (hmatch i x hx).2
        calc
          q i * ((P₀ x + P₁ x) * Q x y) = (q i * (P₀ x + P₁ x)) * Q x y := by ring
          _ = ((p i + q i) * P₁ x) * Q x y := by rw [h2]
          _ = P₁ x * Q x y * (p i + q i) := by ring
    refine ⟨hred, hlift, ?_⟩
    ext ⟨u, v⟩
    simp only [mem_jointRange_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨Q, hQ, rfl, rfl⟩
      obtain ⟨Q', hQ', hp', hq'⟩ := hred Q hQ
      exact ⟨Q', hQ', hp', hq'⟩
    · rintro ⟨Q', hQ', rfl, rfl⟩
      obtain ⟨hmem, hp', hq'⟩ := hlift Q' hQ'
      exact ⟨fun x y ↦ Q' (φ x) y, hmem, hp', hq'⟩
  · intro s π'
    let B : Fin s → Finset (Fin (Fintype.card X)) :=
      fun j ↦ Finset.univ.filter (fun i ↦ φ (σ i) ∈ π'.block j)
    have hB_ne : ∀ j : Fin s, (B j).Nonempty := by
      intro j
      obtain ⟨i', hi'⟩ := π'.nonempty j
      obtain ⟨x, hx⟩ := hφ_surj i'
      refine ⟨σ.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      simpa [hx] using hi'
    have hB_int : ∀ j : Fin s, ∃ a b : Fin (Fintype.card X), a ≤ b ∧ B j = Finset.Icc a b := by
      intro j
      obtain ⟨a', b', _, hIcc⟩ := π'.interval j
      have hcontig : IsLRContiguous (B j : Set (Fin (Fintype.card X))) := by
        rw [isLRContiguous_iff]
        intro i₁ hi₁ i₂ i₃ hi₃ h₁₂ h₂₃
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and, hIcc,
          Finset.mem_Icc] at hi₁ hi₃ ⊢
        exact ⟨hi₁.1.trans (hφσ_mono h₁₂), (hφσ_mono h₂₃).trans hi₃.2⟩
      obtain ⟨a, b, hab, hset⟩ :=
        (isLRContiguous_iff_exists_Icc (Finset.coe_nonempty.mpr (hB_ne j))).mp hcontig
      refine ⟨a, b, hab, ?_⟩
      ext i
      have hmem := Set.ext_iff.mp hset i
      simpa using hmem
    have hB_ord : ∀ j₁ j₂ : Fin s, j₁ < j₂ → ∀ i₁ ∈ B j₁, ∀ i₂ ∈ B j₂, i₁ < i₂ := by
      intro j₁ j₂ hlt i₁ hi₁ i₂ hi₂
      have h1 : φ (σ i₁) ∈ π'.block j₁ := (Finset.mem_filter.mp hi₁).2
      have h2 : φ (σ i₂) ∈ π'.block j₂ := (Finset.mem_filter.mp hi₂).2
      have hφ_lt : φ (σ i₁) < φ (σ i₂) := π'.ordered j₁ j₂ hlt _ h1 _ h2
      by_contra! hle
      exact not_lt_of_ge (hφσ_mono hle) hφ_lt
    have hB_cov : ∀ i : Fin (Fintype.card X), ∃ j : Fin s, i ∈ B j := by
      intro i
      obtain ⟨j, hj⟩ := π'.cover (φ (σ i))
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩⟩
    let π : LRPartition (Fintype.card X) s := ⟨B, hB_ne, hB_int, hB_ord, hB_cov⟩
    have hspr_eq : ∀ ε : ℝ, ∀ i j, sprChannel ε π i j = sprChannel ε π' (φ (σ i)) j := by
      intro ε i j
      simp [sprChannel_apply, π, B]
    refine ⟨π, hspr_eq, fun ε ↦ ⟨?_, ?_⟩⟩
    · ext j
      simp only [pushforwardDist_apply, Function.comp_apply, hspr_eq ε]
      rw [Equiv.sum_comp σ (fun x ↦ P₀ x * sprChannel ε π' (φ x) j)]
      rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₀ x * sprChannel ε π' (φ x) j)]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    · ext j
      simp only [pushforwardDist_apply, Function.comp_apply, hspr_eq ε]
      rw [Equiv.sum_comp σ (fun x ↦ P₁ x * sprChannel ε π' (φ x) j)]
      rw [← Finset.sum_fiberwise Finset.univ φ (fun x ↦ P₁ x * sprChannel ε π' (φ x) j)]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]

end LikelihoodRatioOrderAndReduction

section DiscreteFDivergence

variable {X Y : Type*}

/-- Discrete Csiszár $f$-divergence $D_f(u \| v) = \sum_{y \in Y} v(y) f(u(y) / v(y))$ on a finite
alphabet $Y$, with the convention $0 \cdot f(0 / 0) = 0$. -/
noncomputable def discreteFDiv [Fintype Y] (f : ℝ → ℝ) (u v : Y → ℝ) : ℝ :=
  ∑ y : Y, if v y = 0 then 0 else v y * f (u y / v y)

/-- Unfolding formula for `Papers.arxiv_2606_07443.discreteFDiv`. -/
lemma discreteFDiv_def [Fintype Y] (f : ℝ → ℝ) (u v : Y → ℝ) :
    discreteFDiv f u v = ∑ y : Y, if v y = 0 then 0 else v y * f (u y / v y) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2606_07443.discreteFDiv`. -/
@[simp, grind =]
lemma discreteFDiv_apply [Fintype Y] (f : ℝ → ℝ) (u v : Y → ℝ) :
    discreteFDiv f u v = ∑ y : Y, if v y = 0 then 0 else v y * f (u y / v y) := by rfl

/-- Perspective convexity of $(u, v) \mapsto v f(u / v)$ on strictly positive pairs $(u, v)$
augmented with $(0, 0)$. -/
lemma discreteFDiv_convex_combo [Fintype Y] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {u₁ v₁ u₂ v₂ : Y → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (h₁ : ∀ y : Y, (u₁ y = 0 ∧ v₁ y = 0) ∨ (0 < u₁ y ∧ 0 < v₁ y))
    (h₂ : ∀ y : Y, (u₂ y = 0 ∧ v₂ y = 0) ∨ (0 < u₂ y ∧ 0 < v₂ y)) :
    discreteFDiv f (a • u₁ + b • u₂) (a • v₁ + b • v₂) ≤
      a * discreteFDiv f u₁ v₁ + b * discreteFDiv f u₂ v₂ := by
  simp only [discreteFDiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1
    simp
  rcases h₁ y with ⟨hu₁, hv₁⟩ | ⟨hu₁, hv₁⟩ <;> rcases h₂ y with ⟨hu₂, hv₂⟩ | ⟨hu₂, hv₂⟩
  · simp [hv₁, hv₂]
  · have hv_ne : a * 0 + b * v₂ y ≠ 0 := by linarith [mul_pos hb_pos hv₂]
    have hdiv : (a * 0 + b * u₂ y) / (a * 0 + b * v₂ y) = u₂ y / v₂ y := by
      simp only [mul_zero, zero_add]
      exact mul_div_mul_left _ _ hb_pos.ne'
    rw [hu₁, hv₁, ite_eq_right hv_ne, ite_eq_right hv₂.ne', hdiv]
    simp only [↓reduceIte]
    linarith
  · have hv_ne : a * v₁ y + b * 0 ≠ 0 := by linarith [mul_pos ha_pos hv₁]
    have hdiv : (a * u₁ y + b * 0) / (a * v₁ y + b * 0) = u₁ y / v₁ y := by
      simp only [mul_zero, add_zero]
      exact mul_div_mul_left _ _ ha_pos.ne'
    rw [hu₂, hv₂, ite_eq_right hv_ne, ite_eq_right hv₁.ne', hdiv]
    simp only [↓reduceIte]
    linarith
  · have hv_pos : 0 < a * v₁ y + b * v₂ y := add_pos (mul_pos ha_pos hv₁) (mul_pos hb_pos hv₂)
    rw [ite_eq_right hv_pos.ne', ite_eq_right hv₁.ne', ite_eq_right hv₂.ne']
    set α := a * v₁ y / (a * v₁ y + b * v₂ y)
    set β := b * v₂ y / (a * v₁ y + b * v₂ y)
    have hα : 0 ≤ α := div_nonneg (mul_nonneg ha hv₁.le) hv_pos.le
    have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb hv₂.le) hv_pos.le
    have hαβ : α + β = 1 := by
      dsimp [α, β]
      rw [← add_div, div_self hv_pos.ne']
    have hcomb : α • (u₁ y / v₁ y) + β • (u₂ y / v₂ y) =
        (a * u₁ y + b * u₂ y) / (a * v₁ y + b * v₂ y) := by
      simp only [α, β, smul_eq_mul]
      field_simp [hv_pos.ne', hv₁.ne', hv₂.ne']
    have hcvx := hf.2 (div_pos hu₁ hv₁) (div_pos hu₂ hv₂) hα hβ hαβ
    rw [hcomb] at hcvx
    have hmul := mul_le_mul_of_nonneg_left hcvx hv_pos.le
    have hsimp : (a * v₁ y + b * v₂ y) * (α • f (u₁ y / v₁ y) + β • f (u₂ y / v₂ y)) =
        a * (v₁ y * f (u₁ y / v₁ y)) + b * (v₂ y * f (u₂ y / v₂ y)) := by
      simp only [α, β, smul_eq_mul]
      field_simp [hv_pos.ne']
    linarith

/-- Convexity of `discreteFDiv f` along convex combinations of points in `jointRange ε p q Y`. -/
theorem discreteFDiv_convex_on_jointRange [Fintype X] [Fintype Y] {ε : ℝ} {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    {u₁ v₁ u₂ v₂ : Y → ℝ} (h₁ : (u₁, v₁) ∈ jointRange ε p q Y)
    (h₂ : (u₂, v₂) ∈ jointRange ε p q Y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    discreteFDiv f (a • u₁ + b • u₂) (a • v₁ + b • v₂) ≤
      a * discreteFDiv f u₁ v₁ + b * discreteFDiv f u₂ v₂ := by
  have hsupport : ∀ {u v : Y → ℝ}, (u, v) ∈ jointRange ε p q Y →
      ∀ y : Y, (u y = 0 ∧ v y = 0) ∨ (0 < u y ∧ 0 < v y) := by
    rintro u v huv y
    obtain ⟨Q, hQ, rfl, rfl⟩ := mem_jointRange_iff.mp huv
    rw [mem_ldpChannelSet_iff] at hQ
    by_cases hy : IsActiveCol Q y
    · exact Or.inr ⟨pushforwardDist_pos_of_isActiveCol hp hQ.1 hQ.2 hy,
        pushforwardDist_pos_of_isActiveCol hq hQ.1 hQ.2 hy⟩
    · exact Or.inl ⟨pushforwardDist_eq_zero_of_not_isActiveCol hy,
        pushforwardDist_eq_zero_of_not_isActiveCol hy⟩
  exact discreteFDiv_convex_combo hf ha hb hab (hsupport h₁) (hsupport h₂)

private lemma subgrad_le_at_zero {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) (hf1 : f 1 = 0) :
    InformationTheory.fDivSubgrad f * (0 - 1) ≤ f 0 := by
  have hsub := InformationTheory.fDivSubgrad_spec (hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0))
    hf1 (by norm_num : (0 : ℝ) < 1 / 2)
  have hcvx := hf.2 (Set.mem_Ici.mpr le_rfl) (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hhalf : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
  rw [hhalf, hf1] at hcvx
  simp only [smul_eq_mul] at hcvx
  linarith

/-- Nonnegativity of `discreteFDiv f u v` for probability distributions $u \ll v$ when $f$ is
convex on $[0, \infty)$ with $f(1) = 0$. -/
theorem discreteFDiv_nonneg [Fintype Y] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hf1 : f 1 = 0) {u v : Y → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (hac : ∀ y : Y, v y = 0 → u y = 0) : 0 ≤ discreteFDiv f u v := by
  set a := InformationTheory.fDivSubgrad f
  have ha_pos : ∀ t > 0, a * (t - 1) ≤ f t := fun t ht ↦
    InformationTheory.fDivSubgrad_spec (hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)) hf1 ht
  have ha_zero : a * (0 - 1) ≤ f 0 := subgrad_le_at_zero hf hf1
  have hterm : ∀ y : Y, a * (u y - v y) ≤ if v y = 0 then 0 else v y * f (u y / v y) := by
    intro y
    by_cases hv0 : v y = 0
    · simp [hv0, hac y hv0]
    · rw [ite_eq_right hv0]
      have hv_pos : 0 < v y := lt_of_le_of_ne (hv.nonneg y) (Ne.symm hv0)
      have hsub : a * (u y / v y - 1) ≤ f (u y / v y) := by
        rcases eq_or_lt_of_le (hu.nonneg y) with hu0 | hu_pos
        · rw [← hu0, zero_div]
          exact ha_zero
        · exact ha_pos (u y / v y) (div_pos hu_pos hv_pos)
      have hmul := mul_le_mul_of_nonneg_left hsub hv_pos.le
      have hlin : v y * (a * (u y / v y - 1)) = a * (u y - v y) := by
        field_simp [hv_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hterm y
  have hzero : ∑ y : Y, a * (u y - v y) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hu.sum_eq_one, hv.sum_eq_one, sub_self, mul_zero]
  rw [discreteFDiv_apply]
  linarith

/-- Nonnegativity of `discreteFDiv f u v` when $f$ is convex on $(0, \infty)$ with $f(1) = 0$ and
$u, v$ have identical support. -/
theorem discreteFDiv_nonneg_of_pos_support [Fintype Y] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {u v : Y → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (hsupp : ∀ y : Y, (u y = 0 ∧ v y = 0) ∨ (0 < u y ∧ 0 < v y)) :
    0 ≤ discreteFDiv f u v := by
  set a := InformationTheory.fDivSubgrad f
  have ha_pos : ∀ t > 0, a * (t - 1) ≤ f t :=
    fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  have hterm : ∀ y : Y, a * (u y - v y) ≤ if v y = 0 then 0 else v y * f (u y / v y) := by
    intro y
    rcases hsupp y with ⟨hu0, hv0⟩ | ⟨hu_pos, hv_pos⟩
    · simp [hu0, hv0]
    · rw [ite_eq_right hv_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left (ha_pos (u y / v y) (div_pos hu_pos hv_pos)) hv_pos.le
      have hlin : v y * (a * (u y / v y - 1)) = a * (u y - v y) := by
        field_simp [hv_pos.ne']
      linarith
  have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) ↦ hterm y
  have hzero : ∑ y : Y, a * (u y - v y) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hu.sum_eq_one, hv.sum_eq_one, sub_self, mul_zero]
  rw [discreteFDiv_apply]
  linarith

private lemma toMeasure_toPMF_ac [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {u v : Y → ℝ} (hu : IsProbDist u) (hv : IsProbDist v) (hac : ∀ y : Y, v y = 0 → u y = 0) :
    hu.toPMF.toMeasure ≪ hv.toPMF.toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  have hνy : hv.toPMF.toMeasure {y} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hy)) hs
  have hvy : v y = 0 := by
    rw [hv.toPMF.toMeasure_apply_singleton y (measurableSet_singleton y), IsProbDist.toPMF_apply,
      ENNReal.ofReal_eq_zero] at hνy
    exact le_antisymm hνy (hv.nonneg y)
  rw [hu.toPMF.toMeasure_apply_singleton y (measurableSet_singleton y), IsProbDist.toPMF_apply,
    hac y hvy, ENNReal.ofReal_zero]

private lemma toReal_rnDeriv_toPMF [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {u v : Y → ℝ} (hu : IsProbDist u) (hv : IsProbDist v) {y : Y} (hvy : 0 < v y) :
    (hu.toPMF.toMeasure.rnDeriv hv.toPMF.toMeasure y).toReal = u y / v y := by
  have hν_ne : hv.toPMF.toMeasure {y} ≠ 0 := by
    rw [hv.toPMF.toMeasure_apply_singleton y (measurableSet_singleton y), IsProbDist.toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr hvy).ne'
  rw [Measure.rnDeriv_eq_measure_singleton_div hν_ne (measure_ne_top _ {y}),
    hu.toPMF.toMeasure_apply_singleton y (measurableSet_singleton y),
    hv.toPMF.toMeasure_apply_singleton y (measurableSet_singleton y),
    IsProbDist.toPMF_apply, IsProbDist.toPMF_apply, ENNReal.toReal_div,
    ENNReal.toReal_ofReal (hu.nonneg y), ENNReal.toReal_ofReal hvy.le]

/-- Exact bridge between `InformationTheory.fDiv` on induced `PMF` measures and `discreteFDiv`
when $u$ and $v$ share the same support (in particular, for every pair in `jointRange ε p q Y`). -/
theorem fDiv_toPMF_eq_ofReal_discreteFDiv_of_pos_support [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    {u v : Y → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (hsupp : ∀ y : Y, (u y = 0 ∧ v y = 0) ∨ (0 < u y ∧ 0 < v y)) :
    InformationTheory.fDiv f hu.toPMF.toMeasure hv.toPMF.toMeasure =
      ENNReal.ofReal (discreteFDiv f u v) := by
  have hac : ∀ y : Y, v y = 0 → u y = 0 := fun y hv0 ↦ by
    rcases hsupp y with ⟨hu0, _⟩ | ⟨_, hv_pos⟩
    · exact hu0
    · exact absurd hv0 hv_pos.ne'
  have hμν : hu.toPMF.toMeasure ≪ hv.toPMF.toMeasure := toMeasure_toPMF_ac hu hv hac
  set a := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t :=
    fun t ht ↦ InformationTheory.fDivSubgrad_spec hf hf1 ht
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf hf1 ha hμν, lintegral_fintype]
  let c : Y → ℝ := fun y ↦ (if v y = 0 then 0 else v y * f (u y / v y)) - a * (u y - v y)
  have hc_nonneg : ∀ y : Y, 0 ≤ c y := by
    intro y
    dsimp [c]
    rcases hsupp y with ⟨hu0, hv0⟩ | ⟨hu_pos, hv_pos⟩
    · simp [hu0, hv0]
    · rw [ite_eq_right hv_pos.ne']
      have hmul := mul_le_mul_of_nonneg_left (ha (u y / v y) (div_pos hu_pos hv_pos)) hv_pos.le
      have hlin : v y * (a * (u y / v y - 1)) = a * (u y - v y) := by
        field_simp [hv_pos.ne']
      linarith
  have hterm : ∀ y : Y,
      InformationTheory.fDivShifted f a
        (hu.toPMF.toMeasure.rnDeriv hv.toPMF.toMeasure y).toReal *
        hv.toPMF.toMeasure {y} = ENNReal.ofReal (c y) := by
    intro y
    rcases hsupp y with ⟨hu0, hv0⟩ | ⟨hu_pos, hv_pos⟩
    · rw [hv.toPMF.toMeasure_apply_singleton y (measurableSet_singleton y), IsProbDist.toPMF_apply,
        hv0, ENNReal.ofReal_zero, mul_zero]
      simp [c, hu0, hv0]
    · rw [toReal_rnDeriv_toPMF hu hv hv_pos,
        InformationTheory.fDivShifted_of_pos f a (div_pos hu_pos hv_pos),
        hv.toPMF.toMeasure_apply_singleton y (measurableSet_singleton y), IsProbDist.toPMF_apply,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr (ha (u y / v y) (div_pos hu_pos hv_pos)))]
      congr 1
      dsimp [c]
      rw [ite_eq_right hv_pos.ne']
      field_simp [hv_pos.ne']
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hc_nonneg y]
  congr 1
  simp only [c, discreteFDiv_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hu.sum_eq_one, hv.sum_eq_one]
  ring

/-- Exact bridge between `InformationTheory.fDiv` and `discreteFDiv` for probability distributions
$u \ll v$ when $f$ is convex on $[0, \infty)$, continuous from the right at $0$, and $f(1) = 0$. -/
theorem fDiv_toPMF_eq_ofReal_discreteFDiv [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f)
    (hcont0 : ContinuousWithinAt f (Set.Ioi 0) 0) (hf1 : f 1 = 0)
    {u v : Y → ℝ} (hu : IsProbDist u) (hv : IsProbDist v)
    (hac : ∀ y : Y, v y = 0 → u y = 0) :
    InformationTheory.fDiv f hu.toPMF.toMeasure hv.toPMF.toMeasure =
      ENNReal.ofReal (discreteFDiv f u v) := by
  have hμν : hu.toPMF.toMeasure ≪ hv.toPMF.toMeasure := toMeasure_toPMF_ac hu hv hac
  have hf_ioi : ConvexOn ℝ (Set.Ioi 0) f := hf.subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  set a := InformationTheory.fDivSubgrad f
  have ha : ∀ t > 0, a * (t - 1) ≤ f t :=
    fun t ht ↦ InformationTheory.fDivSubgrad_spec hf_ioi hf1 ht
  have ha_zero : a * (0 - 1) ≤ f 0 := subgrad_le_at_zero hf hf1
  have hshift0 : InformationTheory.fDivShifted f a 0 = ENNReal.ofReal (f 0 - a * (0 - 1)) := by
    have hcont_shift : Filter.Tendsto (fun t : ℝ ↦ ENNReal.ofReal (f t - a * (t - 1)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ENNReal.ofReal (f 0 - a * (0 - 1)))) := by
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      exact hcont0.sub
        ((continuous_const.mul (continuous_id.sub continuous_const)).continuousWithinAt)
    have hev : InformationTheory.fDivShifted f a =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        fun t : ℝ ↦ ENNReal.ofReal (f t - a * (t - 1)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact InformationTheory.fDivShifted_of_pos f a ht
    have htend : Filter.Tendsto (InformationTheory.fDivShifted f a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (InformationTheory.fDivShifted f a 0)) := by
      have hc := (InformationTheory.continuousOn_fDivShifted hf_ioi hf1 ha 0
        (Set.mem_Ici.mpr le_rfl)).tendsto
      exact hc.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    exact tendsto_nhds_unique (htend.congr' hev) hcont_shift
  rw [InformationTheory.fDiv_eq_lintegral_of_subgrad hf_ioi hf1 ha hμν, lintegral_fintype]
  let c : Y → ℝ := fun y ↦ (if v y = 0 then 0 else v y * f (u y / v y)) - a * (u y - v y)
  have hc_nonneg : ∀ y : Y, 0 ≤ c y := by
    intro y
    dsimp [c]
    by_cases hv0 : v y = 0
    · simp [hv0, hac y hv0]
    · rw [ite_eq_right hv0]
      have hv_pos : 0 < v y := lt_of_le_of_ne (hv.nonneg y) (Ne.symm hv0)
      have hsub : a * (u y / v y - 1) ≤ f (u y / v y) := by
        rcases eq_or_lt_of_le (hu.nonneg y) with hu0 | hu_pos
        · rw [← hu0, zero_div]; exact ha_zero
        · exact ha (u y / v y) (div_pos hu_pos hv_pos)
      have hmul := mul_le_mul_of_nonneg_left hsub hv_pos.le
      have hlin : v y * (a * (u y / v y - 1)) = a * (u y - v y) := by field_simp [hv_pos.ne']
      linarith
  have hterm : ∀ y : Y,
      InformationTheory.fDivShifted f a
        (hu.toPMF.toMeasure.rnDeriv hv.toPMF.toMeasure y).toReal *
        hv.toPMF.toMeasure {y} = ENNReal.ofReal (c y) := by
    intro y
    by_cases hv0 : v y = 0
    · rw [hv.toPMF.toMeasure_apply_singleton y (measurableSet_singleton y), IsProbDist.toPMF_apply,
        hv0, ENNReal.ofReal_zero, mul_zero]
      simp [c, hv0, hac y hv0]
    · have hv_pos : 0 < v y := lt_of_le_of_ne (hv.nonneg y) (Ne.symm hv0)
      rw [toReal_rnDeriv_toPMF hu hv hv_pos,
        hv.toPMF.toMeasure_apply_singleton y (measurableSet_singleton y), IsProbDist.toPMF_apply]
      rcases eq_or_lt_of_le (hu.nonneg y) with hu0 | hu_pos
      · rw [← hu0, zero_div, hshift0,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr ha_zero)]
        congr 1
        dsimp [c]
        rw [ite_eq_right hv0, ← hu0, zero_div]
        ring
      · rw [InformationTheory.fDivShifted_of_pos f a (div_pos hu_pos hv_pos),
          ← ENNReal.ofReal_mul (sub_nonneg.mpr (ha (u y / v y) (div_pos hu_pos hv_pos)))]
        congr 1
        dsimp [c]
        rw [ite_eq_right hv0]
        field_simp [hv_pos.ne']
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hc_nonneg y]
  congr 1
  simp only [c, discreteFDiv_apply, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hu.sum_eq_one, hv.sum_eq_one]
  ring

/-- Exact bridge between `InformationTheory.fDiv` and `discreteFDiv` on any achievable pair
$(u, v) \in \mathcal{R}_Y(p, q)$ of an $\varepsilon$-LDP channel. -/
theorem fDiv_toPMF_eq_ofReal_discreteFDiv_on_jointRange [Fintype X] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {ε : ℝ} {p q : X → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f)
    (hf1 : f 1 = 0) {u v : Y → ℝ} (huv : (u, v) ∈ jointRange ε p q Y) :
    InformationTheory.fDiv f
      (isProbDist_of_mem_jointRange hp hq huv).1.toPMF.toMeasure
      (isProbDist_of_mem_jointRange hp hq huv).2.toPMF.toMeasure =
      ENNReal.ofReal (discreteFDiv f u v) := by
  refine fDiv_toPMF_eq_ofReal_discreteFDiv_of_pos_support hf hf1 _ _ fun y ↦ ?_
  obtain ⟨Q, hQ, rfl, rfl⟩ := mem_jointRange_iff.mp huv
  rw [mem_ldpChannelSet_iff] at hQ
  by_cases hy : IsActiveCol Q y
  · exact Or.inr ⟨pushforwardDist_pos_of_isActiveCol hp hQ.1 hQ.2 hy,
      pushforwardDist_pos_of_isActiveCol hq hQ.1 hQ.2 hy⟩
  · exact Or.inl ⟨pushforwardDist_eq_zero_of_not_isActiveCol hy,
      pushforwardDist_eq_zero_of_not_isActiveCol hy⟩

end DiscreteFDivergence

end Papers.arxiv_2606_07443
