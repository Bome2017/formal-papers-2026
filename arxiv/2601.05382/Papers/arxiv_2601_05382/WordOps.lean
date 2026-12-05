module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacky Cresson, Jordy Palafox, "Variance of
   vector fields -- Definition and properties", arXiv:2601.05382,
   https://arxiv.org/abs/2601.05382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05382.UniversalMould
public import Papers.arxiv_2601_05382.InfinitesimalAuto

import Mathlib.Tactic.Ring

/-!
# Word Operator Products, Subsequence Coproduct, and Weight-Grouped Operators

Formalizes finite word enumerations, reversed differential operator word products
`B_{n₁...n_r} = B_{n_r} ∘ ... ∘ B_{n_1}`, the subsequence splitting coproduct dual to
`List.shuffleWords`, and Remark 1 on weight-grouped operators `F_ω` from Sections 3 and 5.2 of
Jacky Cresson and Jordy Palafox, "Variance of vector fields -- Definition and properties"
(`arXiv:2601.05382`).

## Main declarations

- `Papers.arxiv_2601_05382.wordsOfLen`, `Papers.arxiv_2601_05382.wordsUpTo`,
  `Papers.arxiv_2601_05382.wordOp`: finite word enumerations and reversed operator products
  `B_{n₁...n_r} = B_{n_r} ∘ ... ∘ B_{n_1}`.
- `Papers.arxiv_2601_05382.IsHomogFamily`, `Papers.arxiv_2601_05382.subseqSplits`,
  `Papers.arxiv_2601_05382.wordOp_mul`,
  `Papers.arxiv_2601_05382.sum_wordsOfLen_subseqSplits`: degree-raising homogeneous families,
  subsequence coproduct, and exact finite shuffle-deshuffle duality.
- `Papers.arxiv_2601_05382.weightOp`, `Papers.arxiv_2601_05382.lie_linearVF_weightOp`,
  `Papers.arxiv_2601_05382.linearVF_comp_wordOp_weightOp`: Remark 1 weight-grouped operators
  `F_ω` and `X_lin ∘ F_ω = |ω| F_ω + F_ω ∘ X_lin`.

## Source correspondence

- `main.tex` (`\label{universal}`, lines 250–260; Remark 1,
  lines 812–838).
- `arXiv:2601.05382` (2026). All proofs run under standard Lean axioms.

## Formalization Notes

- None in the word operator or Remark 1 identities formalized here.
-/

public section

namespace Papers.arxiv_2601_05382

open MvPowerSeries

/-! ### 1. Finite word enumerations and operator word products -/

section WordEnumerations

variable {α : Type*} [DecidableEq α]

/-- Finset of all words of exact length `r` over a finite alphabet `S : Finset α`. -/
def wordsOfLen (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | r + 1 => S.biUnion fun a ↦ (wordsOfLen S r).image (a :: ·)

@[simp] theorem wordsOfLen_zero (S : Finset α) : wordsOfLen S 0 = {[]} := by rfl

@[simp] theorem mem_wordsOfLen_iff {S : Finset α} {r : ℕ} {w : List α} :
    w ∈ wordsOfLen S r ↔ w.length = r ∧ ∀ x ∈ w, x ∈ S := by
  induction r generalizing w with
  | zero =>
    rw [wordsOfLen_zero, Finset.mem_singleton]
    cases w <;> simp
  | succ r ih =>
    rw [wordsOfLen, Finset.mem_biUnion]
    cases w with
    | nil => simp
    | cons a u =>
      simp only [Finset.mem_image, ih, List.cons.injEq, List.length_cons, List.mem_cons]
      constructor
      · rintro ⟨b, hb, v, ⟨hv1, hv2⟩, rfl, rfl⟩
        exact ⟨by omega, fun x hx ↦ hx.elim (fun h ↦ h ▸ hb) (hv2 x)⟩
      · rintro ⟨hlen, hmem⟩
        exact ⟨a, hmem a (Or.inl rfl), u, ⟨by omega, fun x hx ↦ hmem x (Or.inr hx)⟩, rfl, rfl⟩

/-- Finset of all words of length `≤ N` over a finite alphabet `S : Finset α`. -/
def wordsUpTo (S : Finset α) (N : ℕ) : Finset (List α) :=
  (Finset.range (N + 1)).biUnion (wordsOfLen S)

@[simp] theorem mem_wordsUpTo_iff {S : Finset α} {N : ℕ} {w : List α} :
    w ∈ wordsUpTo S N ↔ w.length ≤ N ∧ ∀ x ∈ w, x ∈ S := by
  simp only [wordsUpTo, Finset.mem_biUnion, Finset.mem_range, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨r, hr, rfl, hmem⟩
    exact ⟨by omega, hmem⟩
  · rintro ⟨hlen, hmem⟩
    exact ⟨w.length, by omega, rfl, hmem⟩

theorem sum_biUnion_wordsOfLen {R : Type*} [AddCommMonoid R]
    (S : Finset α) (r : ℕ) (F : List α → R) :
    ∑ w ∈ wordsOfLen S (r + 1), F w = ∑ a ∈ S, ∑ w ∈ wordsOfLen S r, F (a :: w) := by
  rw [wordsOfLen, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_image ?_
    intro x _ y _ hxy
    exact (List.cons.inj hxy).2
  · intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun w hwa hwb ↦ ?_
    simp only [Finset.mem_image] at hwa hwb
    rcases hwa with ⟨x, _, rfl⟩
    rcases hwb with ⟨y, _, hy⟩
    exact hab ((List.cons.inj hy).1.symm)

theorem sum_wordsUpTo_eq_sum_range {R : Type*} [AddCommMonoid R]
    (S : Finset α) (N : ℕ) (F : List α → R) :
    ∑ w ∈ wordsUpTo S N, F w = ∑ r ∈ Finset.range (N + 1), ∑ w ∈ wordsOfLen S r, F w := by
  rw [wordsUpTo, Finset.sum_biUnion]
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun w hwi hwj ↦ ?_
  rw [mem_wordsOfLen_iff] at hwi hwj
  exact hij (hwi.1.symm.trans hwj.1)

end WordEnumerations

section WordProducts

variable {d : ℕ} {α : Type*}

/-- Reversed differential operator product `B_{n₁...n_r} = B_{n_r} ∘ ... ∘ B_{n_1}` matching
Equation `(256)` of the source paper. -/
def wordOp (B : α → FormalVF d) : List α → Module.End ℂ (FormalSeries d)
  | [] => LinearMap.id
  | a :: w => wordOp B w ∘ₗ (B a).toLinearMap

@[simp] theorem wordOp_nil (B : α → FormalVF d) : wordOp B [] = LinearMap.id := by rfl

@[simp] theorem wordOp_cons (B : α → FormalVF d) (a : α) (w : List α) :
    wordOp B (a :: w) = wordOp B w ∘ₗ (B a).toLinearMap := by rfl

theorem wordOp_singleton (B : α → FormalVF d) (a : α) :
    wordOp B [a] = (B a).toLinearMap := by
  simp [LinearMap.id_comp]

theorem wordOp_append (B : α → FormalVF d) (u v : List α) :
    wordOp B (u ++ v) = wordOp B v ∘ₗ wordOp B u := by
  induction u with
  | nil => simp [LinearMap.comp_id]
  | cons a u ih =>
    rw [List.cons_append, wordOp_cons, wordOp_cons, ih, LinearMap.comp_assoc]

theorem wordOp_eq_zero_of_mem_eq_zero (B : α → FormalVF d) {w : List α}
    (ha : ∃ a ∈ w, B a = 0) : wordOp B w = 0 := by
  induction w with
  | nil => simp at ha
  | cons x w ih =>
    rcases ha with ⟨a, ha, hBa⟩
    rw [List.mem_cons] at ha
    rcases ha with rfl | haw
    · simp [hBa]
    · simp [ih ⟨a, haw, hBa⟩]

theorem coeff_wordOp_eq_zero_of_lt_add (B : α → FormalVF d)
    (hB : ∀ a, RaisesDeg (B a)) (w : List α) {k : ℕ} {f : FormalSeries d}
    (hf : ∀ m : Fin d →₀ ℕ, m.degree < k → coeff m f = 0)
    {e : Fin d →₀ ℕ} (he : e.degree < k + w.length) :
    coeff e (wordOp B w f) = 0 := by
  induction w generalizing k f with
  | nil => exact hf e (by simpa using he)
  | cons a w ih =>
    rw [wordOp_cons, LinearMap.comp_apply, Derivation.coeFn_coe]
    refine ih (k := k + 1) ?_ (by simp at he ⊢; omega)
    intro m hm
    exact raisesDeg_iff.mp (hB a) k f hf m hm

theorem coeff_wordOp_eq_zero_of_degree_lt (B : α → FormalVF d)
    (hB : ∀ a, RaisesDeg (B a)) (w : List α) (f : FormalSeries d) {e : Fin d →₀ ℕ}
    (he : e.degree < w.length) :
    coeff e (wordOp B w f) = 0 :=
  coeff_wordOp_eq_zero_of_lt_add B hB w (fun m hm ↦ absurd hm (Nat.not_lt_zero _))
    (by omega)

/-- Prepared homogeneity hypothesis for an operator family `B : (Fin d → ℤ) → FormalVF d`:
each `B n` is homogeneous of multidegree `n`, and nonzero terms have `1 ≤ totalDeg n`. -/
def IsHomogFamily (B : (Fin d → ℤ) → FormalVF d) : Prop :=
  ∀ n : Fin d → ℤ, IsHomogDeriv n (B n) ∧ (B n = 0 ∨ 1 ≤ totalDeg n)

@[simp] theorem isHomogFamily_iff {B : (Fin d → ℤ) → FormalVF d} :
    IsHomogFamily B ↔ ∀ n : Fin d → ℤ, IsHomogDeriv n (B n) ∧ (B n = 0 ∨ 1 ≤ totalDeg n) :=
  Iff.rfl

theorem IsHomogFamily.raisesDeg {B : (Fin d → ℤ) → FormalVF d} (hB : IsHomogFamily B)
    (n : Fin d → ℤ) : RaisesDeg (B n) := by
  rcases hB n with ⟨hhom, h0 | hdeg⟩
  · rw [h0]; exact raisesDeg_zero
  · exact hhom.raisesDeg hdeg

theorem PreparedVF.isHomogFamily_term (X : PreparedVF d) : IsHomogFamily X.term := by
  intro n
  refine ⟨X.term_homog n, ?_⟩
  by_cases hn : n ∈ X.alphabet
  · exact Or.inr (isPreparedIndex_iff.mp (X.alphabet_prepared n hn)).2
  · exact Or.inl (X.term_outside n hn)

theorem coeff_wordOp_eq_zero_of_notMem_prepared (B : (Fin d → ℤ) → FormalVF d)
    (hB : IsHomogFamily B) {w : List (Fin d → ℤ)} (f : FormalSeries d) {e : Fin d →₀ ℕ}
    (hnot : ∃ a ∈ w, a ∉ preparedIndexFinset d e.degree) :
    coeff e (wordOp B w f) = 0 := by
  rcases hnot with ⟨a, ha, hanot⟩
  rcases List.append_of_mem ha with ⟨u, v, rfl⟩
  rw [wordOp_append, wordOp_cons, LinearMap.comp_apply, LinearMap.comp_apply,
    Derivation.coeFn_coe]
  by_cases hBa : B a = 0
  · simp [hBa]
  · have hdeg : 1 ≤ totalDeg a := (hB a).2.resolve_left hBa
    have hprep : IsPreparedIndex a := (hB a).1.isPreparedIndex_of_ne_zero hdeg hBa
    have hlt : (e.degree : ℤ) < totalDeg a := by
      by_contra hle
      exact hanot (mem_preparedIndexFinset.mpr ⟨hprep, by omega⟩)
    have hlow : ∀ m : Fin d →₀ ℕ, m.degree < (totalDeg a).toNat →
        coeff m (B a (wordOp B u f)) = 0 := fun m hm ↦
      (hB a).1.coeff_eq_zero_of_lt_add (k := 0) (fun r hr ↦ absurd hr (Nat.not_lt_zero _))
        (by omega)
    refine coeff_wordOp_eq_zero_of_lt_add B hB.raisesDeg v hlow ?_
    omega

end WordProducts

/-! ### 2. Subsequence coproduct and shuffle duality -/

section SubseqDuality

variable {α : Type*}

/-- Subsequence splitting list `(u, v)` of a word `w`, representing the deshuffling coproduct
on words (`wordOp B w (f * g) = ∑_{(u,v) ∈ subseqSplits w} wordOp B u f * wordOp B v g`). -/
def subseqSplits : List α → List (List α × List α)
  | [] => [([], [])]
  | a :: w => (subseqSplits w).map (fun p ↦ (a :: p.1, p.2)) ++
      (subseqSplits w).map (fun p ↦ (p.1, a :: p.2))

@[simp] theorem subseqSplits_nil : subseqSplits ([] : List α) = [([], [])] := by rfl

@[simp] theorem subseqSplits_cons (a : α) (w : List α) :
    subseqSplits (a :: w) =
      (subseqSplits w).map (fun p ↦ (a :: p.1, p.2)) ++
      (subseqSplits w).map (fun p ↦ (p.1, a :: p.2)) := by rfl

theorem length_mem_subseqSplits {w u v : List α} (h : (u, v) ∈ subseqSplits w) :
    u.length + v.length = w.length := by
  induction w generalizing u v with
  | nil =>
    simp only [subseqSplits_nil, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | cons a w ih =>
    rw [subseqSplits_cons, List.mem_append, List.mem_map, List.mem_map] at h
    rcases h with ⟨⟨u', v'⟩, hm, hp⟩ | ⟨⟨u', v'⟩, hm, hp⟩
    · injection hp with hu hv; subst hu hv; have := ih hm; simp; omega
    · injection hp with hu hv; subst hu hv; have := ih hm; simp; omega

theorem mem_subseqSplits_subset {S : Finset α} {w u v : List α}
    (hw : ∀ x ∈ w, x ∈ S) (h : (u, v) ∈ subseqSplits w) :
    (∀ x ∈ u, x ∈ S) ∧ (∀ x ∈ v, x ∈ S) := by
  induction w generalizing u v with
  | nil =>
    simp only [subseqSplits_nil, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | cons a w ih =>
    have hw' : ∀ x ∈ w, x ∈ S := fun x hx ↦ hw x (List.mem_cons_of_mem a hx)
    rw [subseqSplits_cons, List.mem_append, List.mem_map, List.mem_map] at h
    rcases h with ⟨⟨u', v'⟩, hm, hp⟩ | ⟨⟨u', v'⟩, hm, hp⟩
    · injection hp with hu hv; subst hu hv
      rcases ih hw' hm with ⟨hu', hv'⟩
      exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun h1 ↦ h1 ▸ hw a (by simp)) (hu' x), hv'⟩
    · injection hp with hu hv; subst hu hv
      rcases ih hw' hm with ⟨hu', hv'⟩
      exact ⟨hu', fun x hx ↦ (List.mem_cons.mp hx).elim (fun h1 ↦ h1 ▸ hw a (by simp)) (hv' x)⟩

theorem wordOp_mul {d : ℕ} (B : α → FormalVF d) (w : List α) (f g : FormalSeries d) :
    wordOp B w (f * g) =
      ((subseqSplits w).map fun p ↦ wordOp B p.1 f * wordOp B p.2 g).sum := by
  induction w generalizing f g with
  | nil => simp
  | cons a w ih =>
    rw [wordOp_cons, LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, mul_comm g ((B a) f), map_add, ih f ((B a) g), ih ((B a) f) g,
      subseqSplits_cons, List.map_append, List.sum_append, List.map_map, List.map_map, add_comm]
    rfl

/-- Exact finite duality between `subseqSplits` over words of length `r` and `List.shuffleWords`
over word pairs `(u, v)` of lengths `(i, r - i)` for `0 ≤ i ≤ r`. -/
theorem sum_wordsOfLen_subseqSplits {R : Type*} [AddCommMonoid R] [DecidableEq α]
    (S : Finset α) (r : ℕ) (F : List α → List α → List α → R) :
    ∑ w ∈ wordsOfLen S r, ((subseqSplits w).map fun p ↦ F w p.1 p.2).sum =
      ∑ i ∈ Finset.range (r + 1), ∑ u ∈ wordsOfLen S i, ∑ v ∈ wordsOfLen S (r - i),
        ((List.shuffleWords u v).map fun w ↦ F w u v).sum := by
  induction r generalizing F with
  | zero => simp
  | succ r ih =>
    rw [sum_biUnion_wordsOfLen]
    have hsplit : ∀ a ∈ S, ∀ w ∈ wordsOfLen S r,
        ((subseqSplits (a :: w)).map fun p ↦ F (a :: w) p.1 p.2).sum =
          ((subseqSplits w).map fun p ↦ F (a :: w) (a :: p.1) p.2).sum +
          ((subseqSplits w).map fun p ↦ F (a :: w) p.1 (a :: p.2)).sum := by
      intro a _ w _
      simp [subseqSplits_cons, List.map_map, Function.comp_def]
    have hrew : (∑ a ∈ S, ∑ w ∈ wordsOfLen S r,
          ((subseqSplits (a :: w)).map fun p ↦ F (a :: w) p.1 p.2).sum) =
        (∑ a ∈ S, ∑ w ∈ wordsOfLen S r,
          ((subseqSplits w).map fun p ↦ F (a :: w) (a :: p.1) p.2).sum) +
        (∑ a ∈ S, ∑ w ∈ wordsOfLen S r,
          ((subseqSplits w).map fun p ↦ F (a :: w) p.1 (a :: p.2)).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun w hw ↦ hsplit a ha w hw
    rw [hrew]
    have hL1 : (∑ a ∈ S, ∑ w ∈ wordsOfLen S r,
          ((subseqSplits w).map fun p ↦ F (a :: w) (a :: p.1) p.2).sum) =
        ∑ i ∈ Finset.range (r + 1), ∑ a ∈ S, ∑ u ∈ wordsOfLen S i,
          ∑ v ∈ wordsOfLen S (r - i),
            ((List.shuffleWords u v).map fun w ↦ F (a :: w) (a :: u) v).sum := by
      have h1 : ∀ a ∈ S, ∑ w ∈ wordsOfLen S r,
            ((subseqSplits w).map fun p ↦ F (a :: w) (a :: p.1) p.2).sum =
          ∑ i ∈ Finset.range (r + 1), ∑ u ∈ wordsOfLen S i, ∑ v ∈ wordsOfLen S (r - i),
            ((List.shuffleWords u v).map fun w ↦ F (a :: w) (a :: u) v).sum :=
        fun a _ ↦ ih (fun w u v ↦ F (a :: w) (a :: u) v)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have hL2 : (∑ a ∈ S, ∑ w ∈ wordsOfLen S r,
          ((subseqSplits w).map fun p ↦ F (a :: w) p.1 (a :: p.2)).sum) =
        ∑ i ∈ Finset.range (r + 1), ∑ u ∈ wordsOfLen S i, ∑ a ∈ S,
          ∑ v ∈ wordsOfLen S (r - i),
            ((List.shuffleWords u v).map fun w ↦ F (a :: w) u (a :: v)).sum := by
      have h2 : ∀ a ∈ S, ∑ w ∈ wordsOfLen S r,
            ((subseqSplits w).map fun p ↦ F (a :: w) p.1 (a :: p.2)).sum =
          ∑ i ∈ Finset.range (r + 1), ∑ u ∈ wordsOfLen S i, ∑ v ∈ wordsOfLen S (r - i),
            ((List.shuffleWords u v).map fun w ↦ F (a :: w) u (a :: v)).sum :=
        fun a _ ↦ ih (fun w u v ↦ F (a :: w) u (a :: v))
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    rw [hL1, hL2, Finset.sum_range_succ, Finset.sum_range_succ']
    symm
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have htop : (∑ u ∈ wordsOfLen S (r + 1), ∑ v ∈ wordsOfLen S (r + 1 - (r + 1)),
          ((List.shuffleWords u v).map fun w ↦ F w u v).sum) =
        ∑ a ∈ S, ∑ u ∈ wordsOfLen S r, ∑ v ∈ wordsOfLen S (r - r),
          ((List.shuffleWords u v).map fun w ↦ F (a :: w) (a :: u) v).sum := by
      rw [Nat.sub_self, wordsOfLen_zero, sum_biUnion_wordsOfLen]
      simp
    have hbot : (∑ u ∈ wordsOfLen S 0, ∑ v ∈ wordsOfLen S (r + 1 - 0),
          ((List.shuffleWords u v).map fun w ↦ F w u v).sum) =
        ∑ u ∈ wordsOfLen S 0, ∑ a ∈ S, ∑ v ∈ wordsOfLen S (r - 0),
          ((List.shuffleWords u v).map fun w ↦ F (a :: w) u (a :: v)).sum := by
      rw [Nat.sub_zero, Nat.sub_zero, wordsOfLen_zero, Finset.sum_singleton, Finset.sum_singleton,
        sum_biUnion_wordsOfLen]
      simp
    have hmid : (∑ j ∈ Finset.range r, ∑ u ∈ wordsOfLen S (j + 1),
          ∑ v ∈ wordsOfLen S (r + 1 - (j + 1)),
            ((List.shuffleWords u v).map fun w ↦ F w u v).sum) =
        (∑ j ∈ Finset.range r, ∑ a ∈ S, ∑ u ∈ wordsOfLen S j, ∑ v ∈ wordsOfLen S (r - j),
          ((List.shuffleWords u v).map fun w ↦ F (a :: w) (a :: u) v).sum) +
        (∑ j ∈ Finset.range r, ∑ u ∈ wordsOfLen S (j + 1), ∑ a ∈ S,
          ∑ v ∈ wordsOfLen S (r - (j + 1)),
            ((List.shuffleWords u v).map fun w ↦ F (a :: w) u (a :: v)).sum) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hrj : r + 1 - (j + 1) = (r - (j + 1)) + 1 := by omega
      have hrj' : r - j = (r - (j + 1)) + 1 := by omega
      rw [hrj, hrj']
      rw [sum_biUnion_wordsOfLen S j]
      have hinner : ∀ a ∈ S, ∀ u ∈ wordsOfLen S j,
          (∑ v ∈ wordsOfLen S ((r - (j + 1)) + 1),
            ((List.shuffleWords (a :: u) v).map fun w ↦ F w (a :: u) v).sum) =
          (∑ v ∈ wordsOfLen S ((r - (j + 1)) + 1),
            ((List.shuffleWords u v).map fun w ↦ F (a :: w) (a :: u) v).sum) +
          (∑ b ∈ S, ∑ v ∈ wordsOfLen S (r - (j + 1)),
            ((List.shuffleWords (a :: u) v).map fun w ↦ F (b :: w) (a :: u) (b :: v)).sum) := by
        intro a _ u _
        rw [sum_biUnion_wordsOfLen S (r - (j + 1)), sum_biUnion_wordsOfLen S (r - (j + 1)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [List.shuffleWords_cons_cons, List.map_append, List.sum_append, List.map_map,
          List.map_map]
        rfl
      have hcongr : (∑ a ∈ S, ∑ u ∈ wordsOfLen S j, ∑ v ∈ wordsOfLen S ((r - (j + 1)) + 1),
            ((List.shuffleWords (a :: u) v).map fun w ↦ F w (a :: u) v).sum) =
          (∑ a ∈ S, ∑ u ∈ wordsOfLen S j, ∑ v ∈ wordsOfLen S ((r - (j + 1)) + 1),
            ((List.shuffleWords u v).map fun w ↦ F (a :: w) (a :: u) v).sum) +
          (∑ a ∈ S, ∑ u ∈ wordsOfLen S j, ∑ b ∈ S, ∑ v ∈ wordsOfLen S (r - (j + 1)),
            ((List.shuffleWords (a :: u) v).map fun w ↦ F (b :: w) (a :: u) (b :: v)).sum) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u hu ↦ hinner a ha u hu
      rw [hcongr]
      congr 1
      rw [sum_biUnion_wordsOfLen S j]
    rw [htop, hbot, hmid]
    abel

end SubseqDuality

/-! ### 3. Remark 1: Weight-grouped operators `F_ω` -/

section WeightOperators

variable {d : ℕ}

/-- Weight-grouped operator `F_ω = ∑_{n ∈ A(X), ω(n) = ω} B_n` from Remark 1 (line 819). -/
noncomputable def weightOp (X : PreparedVF d) (om : ℂ) : FormalVF d :=
  MvPowerSeries.mkDerivation ℂ (Fin d) fun j ↦
    ofCoeff fun e ↦
      ∑ n ∈ preparedIndexFinset d e.degree,
        if weight X.eig n = om then coeff e (X.term n (MvPowerSeries.X j)) else 0

@[simp] theorem coeff_weightOp_X (X : PreparedVF d) (om : ℂ) (j : Fin d) (e : Fin d →₀ ℕ) :
    coeff e (weightOp X om (MvPowerSeries.X j)) =
      ∑ n ∈ preparedIndexFinset d e.degree,
        if weight X.eig n = om then coeff e (X.term n (MvPowerSeries.X j)) else 0 := by
  rw [weightOp, mkDerivation_X, coeff_ofCoeff]

theorem lie_linearVF_weightOp (X : PreparedVF d) (om : ℂ) :
    ⁅linearVF X.eig, weightOp X om⁆ = om • weightOp X om := by
  classical
  refine derivation_ext fun j ↦ ?_
  ext e
  rw [Derivation.commutator_apply, map_sub, smul_apply, coeff_smul, coeff_linearVF,
    linearVF_X, ← smul_eq_C_mul, (weightOp X om).map_smul, coeff_smul, coeff_weightOp_X,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs with hwn
  · by_cases he : (fun k ↦ (e k : ℤ)) = Pi.single j 1 + n
    · have hsum : (∑ i : Fin d, (e i : ℂ) * X.eig i) = X.eig j + om := by
        calc (∑ i : Fin d, (e i : ℂ) * X.eig i)
            = ∑ i : Fin d, (((Pi.single j (1 : ℤ) : Fin d → ℤ) i + n i : ℤ) : ℂ) * X.eig i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have h := congrFun he i
              simp only [Pi.add_apply] at h
              exact congrArg (fun z : ℤ ↦ (z : ℂ) * X.eig i) h
          _ = weight X.eig (Pi.single j 1 + n) := by simp [weight_def]
          _ = X.eig j + om := by rw [weight_add, weight_single, Int.cast_one, one_mul, hwn]
      rw [hsum]
      ring
    · rw [isHomogDeriv_iff.mp (X.term_homog n) j e he]
      ring
  · ring

private lemma commutator_comp_wordOp {α : Type*} (A : FormalVF d) (B : α → FormalVF d)
    (w : α → ℂ) (hAB : ∀ a, ⁅A, B a⁆ = w a • B a) (ws : List α) :
    A.toLinearMap ∘ₗ wordOp B ws =
      (ws.map w).sum • wordOp B ws + wordOp B ws ∘ₗ A.toLinearMap := by
  induction ws with
  | nil => simp [LinearMap.comp_id, LinearMap.id_comp]
  | cons a ws ih =>
    rw [wordOp_cons, List.map_cons, List.sum_cons, add_smul]
    have hstep : A.toLinearMap ∘ₗ (B a).toLinearMap =
        w a • (B a).toLinearMap + (B a).toLinearMap ∘ₗ A.toLinearMap := by
      have hc : (⁅A, B a⁆ : FormalVF d).toLinearMap = w a • (B a).toLinearMap := by
        rw [hAB a]; rfl
      refine LinearMap.ext fun f ↦ ?_
      have h1 := LinearMap.congr_fun hc f
      rw [Derivation.coeFn_coe, Derivation.commutator_apply, LinearMap.smul_apply,
        Derivation.coeFn_coe] at h1
      change A (B a f) = w a • B a f + B a (A f)
      rw [← h1]
      abel
    rw [← LinearMap.comp_assoc, ih, LinearMap.add_comp, LinearMap.smul_comp,
      LinearMap.comp_assoc, hstep, LinearMap.comp_add, LinearMap.comp_smul,
      ← LinearMap.comp_assoc]
    abel

/-- Remark 1 (`(825)`): `[X_lin, B_{n₁...n_r}] = |ω(n₁...n_r)| B_{n₁...n_r}`, expressed as
`X_lin ∘ B_w = (w.map ω).sum • B_w + B_w ∘ X_lin`. -/
theorem linearVF_comp_wordOp_term (X : PreparedVF d) (w : List (Fin d → ℤ)) :
    (linearVF X.eig).toLinearMap ∘ₗ wordOp X.term w =
      (w.map (weight X.eig)).sum • wordOp X.term w +
        wordOp X.term w ∘ₗ (linearVF X.eig).toLinearMap :=
  commutator_comp_wordOp (linearVF X.eig) X.term (weight X.eig)
    (fun n ↦ (X.term_homog n).lie_linearVF X.eig) w

/-- Remark 1 (`(833)`): `X_lin ∘ F_ω = |ω| F_ω + F_ω ∘ X_lin` for the weight-grouped
operators `F_ω = weightOp X ω`. -/
theorem linearVF_comp_wordOp_weightOp (X : PreparedVF d) (ws : List ℂ) :
    (linearVF X.eig).toLinearMap ∘ₗ wordOp (weightOp X) ws =
      ws.sum • wordOp (weightOp X) ws +
        wordOp (weightOp X) ws ∘ₗ (linearVF X.eig).toLinearMap := by
  have h := commutator_comp_wordOp (linearVF X.eig) (weightOp X) id
    (lie_linearVF_weightOp X) ws
  simpa using h

end WeightOperators

end Papers.arxiv_2601_05382
