module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melissa Beerbower, Jennifer Elder, Pamela
   E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, Molly Oldham, "Lehmer Parking
   Functions and Their Outcomes", arXiv:2603.20535, https://arxiv.org/abs/2603.20535. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20535.MatchingPairs

import Mathlib.Data.Finset.Sort

/-!
# Bijection Between Non-Intersecting Arm-Leg Diagrams and `g`-Balanced Parenthesizations

This module completes Section 3.1.2 of Melissa Beerbower, Jennifer
Elder, Pamela E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, and Molly Oldham, *Lehmer
Parking Functions and Their Outcomes* (`arXiv:2603.20535v1`,
`Final_Article_August_2025.tex`), in zero-indexed coordinates on
`Fin n`. All declarations rely only on standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2603_20535`)

- **Completion, fiber cardinality, and bijection `Φ'`**:
  `GBalancedSpacedParenthesis`, `GBalancedSpacedParenthesis.ext`,
  `instDecidableEqGBalancedSpacedParenthesis`, `gBalancedSpacedParenthesisEquivSigma`,
  `instFintypeGBalancedSpacedParenthesis`, `card_gBalancedSpacedParenthesis_fiber`,
  `card_gBalancedSpacedParenthesis`, `armLegPhi_surjective`, `nonIntersectingArmLegEquivGBSP`
  (with `@[simp]` lemmas), `card_fiber_armLegPhi`, `card_nonIntersectingArmLegPerm_eq_sum_prod`.
- **Literal paper formula (`i.rev ∉ F`) and `n = 4`, `n = 6` benchmarks**:
  `PaperGBalancedSpacedParenthesis`, `PaperGBalancedSpacedParenthesis.ext`,
  `instDecidableEqPaperGBalancedSpacedParenthesis`, `paperGBalancedSpacedParenthesisEquivSigma`,
  `instFintypePaperGBalancedSpacedParenthesis`, `card_paperGBalancedSpacedParenthesis`,
  `bspFin4Witness`, `paperGBSP_fiber_discrepancy_fin4`, `card_nonIntersectingArmLegPerm_fin4`,
  `card_paperGBalancedSpacedParenthesis_fin4`, `not_nonempty_equiv_paperGBSP_fin4`,
  `running_example_fin6`.

## Source correspondence

- `Final_Article_August_2025.tex`:
  - `\label{lem:Phi is surjective}` -> `armLegPhi_surjective`
  - Unlabelled fiber-cardinality Corollary (Section 3.1.2) -> `card_fiber_armLegPhi`
  - `\label{def:gBSP}` -> `GBalancedSpacedParenthesis`, `PaperGBalancedSpacedParenthesis`
  - `\label{lem:ITO <-> BSP}` -> `nonIntersectingArmLegEquivGBSP`

## Formalization Notes

- In `arXiv:2603.20535v1`, Section 3.1.2, the fiber-cardinality Corollary and `\label{def:gBSP}`
  write the product index and tuple domain as `n - i + 1 ∉ F` (zero-indexed `i.rev ∉ b.left`),
  whereas the construction in `\label{lem:Phi is surjective}` indexes empty rows by `i ∉ F`
  (zero-indexed `i ∉ b.left`, matching `\label{def:Psi}` in Section 3.2). At `n = 4`, for
  `b₀ = ({0, 1}, {1, 3})`, the true fiber size is `1` while the literal product over
  `i.rev ∉ b₀.left` is `2` (`paperGBSP_fiber_discrepancy_fin4`), the total counts are `15 ≠ 18`
  (`card_nonIntersectingArmLegPerm_fin4`, `card_paperGBalancedSpacedParenthesis_fin4`), and no
  bijection exists (`not_nonempty_equiv_paperGBSP_fin4`).
-/

public section

namespace Papers.arxiv_2603_20535

section Helpers

private lemma orderEmbOfFin_congr {α : Type*} [LinearOrder α] {s t : Finset α} {k₁ k₂ : ℕ}
    (hst : s = t) (hk : k₁ = k₂) (hs : s.card = k₁) (ht : t.card = k₂)
    (i : Fin k₁) (j : Fin k₂) (hij : i.1 = j.1) :
    s.orderEmbOfFin hs i = t.orderEmbOfFin ht j := by
  subst hst hk; cases Fin.ext hij; rfl

private lemma orderIsoOfFin_symm_val {α : Type*} [LinearOrder α] {s : Finset α} {k : ℕ}
    (hs : s.card = k) {x : α} (hx : x ∈ s) :
    ((s.orderIsoOfFin hs).symm ⟨x, hx⟩).1 = (s.filter (· < x)).card := by
  let r := (s.orderIsoOfFin hs).symm ⟨x, hx⟩
  have hrx : s.orderEmbOfFin hs r = x := by change ((s.orderIsoOfFin hs) r).1 = x; simp [r]
  rw [← Fin.card_Iio r]
  refine Finset.card_bij (fun j _ ↦ s.orderEmbOfFin hs j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem s hs j,
      hrx ▸ (s.orderEmbOfFin hs).strictMono (Finset.mem_Iio.mp hj)⟩)
    (fun _ _ _ _ h ↦ (s.orderEmbOfFin hs).injective h)
    (fun y hy ↦ by
      have hy_range : y ∈ Set.range (s.orderEmbOfFin hs) := by
        rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hy).1
      obtain ⟨j, hjy⟩ := Set.mem_range.mp hy_range
      exact ⟨j, Finset.mem_Iio.mpr ((s.orderEmbOfFin hs).lt_iff_lt.mp
        (by rw [hjy, hrx]; exact (Finset.mem_filter.mp hy).2)), hjy⟩)

private lemma prod_subtype_eq_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℕ) :
    (∏ i : {i : Fin n // p i}, f i.1) = ∏ i ∈ Finset.univ.filter p, f i := by
  rw [← Finset.prod_attach (Finset.univ.filter p) f]
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight (by simp)) _ _ fun _ ↦ rfl

end Helpers

/-! ### 1. `g`-balanced spaced parenthesizations -/

/-- A `g`-balanced spaced parenthesization of length `n`: a balanced spaced parenthesization `bsp`
together with a choice index `choice i hi ∈ Fin (bsp.depth i)` for each `i ∉ bsp.left`. -/
structure GBalancedSpacedParenthesis (n : ℕ) : Type where
  /-- The underlying balanced spaced parenthesization `(F, L)`. -/
  bsp : BalancedSpacedParenthesis n
  /-- For each `i ∉ bsp.left`, the choice index `g_i ∈ Fin (bsp.depth i)`. -/
  choice : ∀ i : Fin n, i ∉ bsp.left → Fin (bsp.depth i)

/-- Extensionality for `GBalancedSpacedParenthesis` comparing choice values. -/
@[ext (iff := false)]
theorem GBalancedSpacedParenthesis.ext {n : ℕ} {x y : GBalancedSpacedParenthesis n}
    (hb : x.bsp = y.bsp)
    (hc : ∀ (i : Fin n) (hi : i ∉ x.bsp.left), (x.choice i hi).1 = (y.choice i (hb ▸ hi)).1) :
    x = y := by
  cases x; cases y; simp only at hb; subst hb; congr 1; funext i hi; exact Fin.ext (hc i hi)

/-- Computable decidable equality for `GBalancedSpacedParenthesis`. -/
instance instDecidableEqGBalancedSpacedParenthesis (n : ℕ) :
    DecidableEq (GBalancedSpacedParenthesis n) := fun x y ↦
  if hb : x.bsp = y.bsp then
    if hc : ∀ i : Fin n, ∀ hi : i ∉ x.bsp.left, (x.choice i hi).1 = (y.choice i (hb ▸ hi)).1
    then isTrue (GBalancedSpacedParenthesis.ext hb hc)
    else isFalse fun h ↦ hc (fun _ _ ↦ by subst h; rfl)
  else isFalse fun h ↦ hb (congrArg GBalancedSpacedParenthesis.bsp h)

/-- Equivalence between `GBalancedSpacedParenthesis n` and dependent choice tuples over `BSP_n`. -/
@[expose]
def gBalancedSpacedParenthesisEquivSigma (n : ℕ) :
    GBalancedSpacedParenthesis n ≃
      Σ b : BalancedSpacedParenthesis n, ∀ i : {i : Fin n // i ∉ b.left}, Fin (b.depth i.1) where
  toFun g := ⟨g.bsp, fun i ↦ g.choice i.1 i.2⟩
  invFun s := ⟨s.1, fun i hi ↦ s.2 ⟨i, hi⟩⟩
  left_inv g := GBalancedSpacedParenthesis.ext rfl fun _ _ ↦ rfl
  right_inv s := by cases s; rfl

/-- `Fintype` instance for `GBalancedSpacedParenthesis`. -/
instance instFintypeGBalancedSpacedParenthesis (n : ℕ) : Fintype (GBalancedSpacedParenthesis n) :=
  Fintype.ofEquiv _ (gBalancedSpacedParenthesisEquivSigma n).symm

/-- Fiber cardinality of `GBalancedSpacedParenthesis n` over `b`. -/
theorem card_gBalancedSpacedParenthesis_fiber (n : ℕ) (b : BalancedSpacedParenthesis n) :
    (Finset.univ.filter fun g : GBalancedSpacedParenthesis n ↦ g.bsp = b).card =
      ∏ i ∈ Finset.univ.filter (· ∉ b.left), b.depth i := by
  have e : {g : GBalancedSpacedParenthesis n // g.bsp = b} ≃
      ∀ i : {i : Fin n // i ∉ b.left}, Fin (b.depth i.1) :=
    { toFun := fun ⟨g, hg⟩ i ↦ Fin.cast (by rw [hg]) (g.choice i.1 (hg ▸ i.2))
      invFun := fun f ↦ ⟨⟨b, fun i hi ↦ f ⟨i, hi⟩⟩, rfl⟩
      left_inv := fun ⟨_, hg⟩ ↦ Subtype.ext (GBalancedSpacedParenthesis.ext hg.symm (by simp))
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_pi]
  simpa only [Fintype.card_fin] using prod_subtype_eq_filter (· ∉ b.left) b.depth

/-- Total cardinality of `GBalancedSpacedParenthesis n`. -/
theorem card_gBalancedSpacedParenthesis (n : ℕ) :
    Fintype.card (GBalancedSpacedParenthesis n) =
      ∑ b : BalancedSpacedParenthesis n, ∏ i ∈ Finset.univ.filter (· ∉ b.left), b.depth i := by
  rw [Fintype.card_congr (gBalancedSpacedParenthesisEquivSigma n), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.card_pi]
  simpa only [Fintype.card_fin] using prod_subtype_eq_filter (· ∉ b.left) b.depth

/-! ### 2. Completion construction, surjectivity of `Φ`, and bijection `Φ'` -/

section Completion

private lemma mem_partialArmLeg_matchClose {n : ℕ} (b : BalancedSpacedParenthesis n) (i : Fin n)
    (hi : i ∈ b.left) : (matchClose b i hi, i.rev) ∈ (partialArmLegOfBSP b).points := by
  rw [mem_points_partialArmLegOfBSP, Fin.rev_rev]; exact pair_matchClose_mem b i hi

private lemma eq_matchClose_of_mem_points {n : ℕ} {b : BalancedSpacedParenthesis n}
    {i : Fin n} (hi : i ∈ b.left) {p : Fin n × Fin n}
    (hp : p ∈ (partialArmLegOfBSP b).points) (hp2 : p.2 = i.rev) :
    p.1 = matchClose b i hi :=
  congrArg Prod.fst ((partialArmLegOfBSP b).row_inj p hp (matchClose b i hi, i.rev)
    (mem_partialArmLeg_matchClose b i hi) hp2)

private def prevBelowCols {n : ℕ} (b : BalancedSpacedParenthesis n) {k : ℕ}
    (col : ∀ i : Fin n, i.1 < k → i ∉ b.left → Fin n) (i : Fin n) (hi : i.1 ≤ k) :
    Finset (Fin n) :=
  (Finset.univ.filter fun j : Fin n ↦ j < i ∧ j ∉ b.left).attach.image fun ⟨j, hj⟩ ↦
    col j (lt_of_lt_of_le (Finset.mem_filter.mp hj).2.1 hi) (Finset.mem_filter.mp hj).2.2

private def availCols {n : ℕ} (b : BalancedSpacedParenthesis n) {k : ℕ}
    (col : ∀ i : Fin n, i.1 < k → i ∉ b.left → Fin n) (i : Fin n) (hi : i.1 ≤ k) :
    Finset (Fin n) :=
  (Finset.univ.filter fun c : Fin n ↦ c < i) \
    (b.right.filter (· < i) ∪ prevBelowCols b col i hi)

private theorem availCols_card_eq_depth {n : ℕ} (b : BalancedSpacedParenthesis n) {k : ℕ}
    (col : ∀ i : Fin n, i.1 < k → i ∉ b.left → Fin n)
    (hlt : ∀ j hj1 hj2, col j hj1 hj2 < j) (hnmem : ∀ j hj1 hj2, col j hj1 hj2 ∉ b.right)
    (hinj : ∀ j₁ j₂ hj₁1 hj₁2 hj₂1 hj₂2, col j₁ hj₁1 hj₁2 = col j₂ hj₂1 hj₂2 → j₁ = j₂)
    {i : Fin n} (hi_le : i.1 ≤ k) (hi : i ∉ b.left) :
    (availCols b col i hi_le).card = b.depth i := by
  have hdisj : Disjoint (b.right.filter (· < i)) (prevBelowCols b col i hi_le) := by
    rw [Finset.disjoint_left]; intro _ hcR hcP; obtain ⟨⟨j, _⟩, _, rfl⟩ := Finset.mem_image.mp hcP
    exact hnmem j _ _ (Finset.mem_filter.mp hcR).1
  have hcard_prev : (prevBelowCols b col i hi_le).card =
      (Finset.univ.filter fun j : Fin n ↦ j < i ∧ j ∉ b.left).card := by
    rw [prevBelowCols, Finset.card_image_of_injective, Finset.card_attach]
    exact fun ⟨j₁, _⟩ ⟨j₂, _⟩ h ↦ Subtype.ext (hinj j₁ j₂ _ _ _ _ h)
  have hpart :=
    Finset.card_filter_add_card_filter_not (fun x ↦ x ∈ b.left) (s := Finset.univ.filter (· < i))
  have h1 : (Finset.univ.filter (· < i)).filter (· ∈ b.left) = b.left.filter (· < i) := by
    ext; simp [and_comm]
  have h2 : (Finset.univ.filter (· < i)).filter (· ∉ b.left) =
      Finset.univ.filter fun j : Fin n ↦ j < i ∧ j ∉ b.left := by ext; simp
  have hleft_eq : b.left.filter (· ≤ i) = b.left.filter (· < i) := by
    ext j; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hjL, hji⟩ ↦ ⟨hjL, lt_of_le_of_ne hji fun heq ↦ hi (heq ▸ hjL)⟩,
      fun ⟨hjL, hji⟩ ↦ ⟨hjL, le_of_lt hji⟩⟩
  have hdepth_pos := b.zero_lt_depth i
  rw [BalancedSpacedParenthesis.depth_def, hleft_eq] at hdepth_pos ⊢
  rw [h1, h2] at hpart
  rw [availCols, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.union_subset
    (fun _ hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩)
    (fun _ hc ↦ by obtain ⟨⟨j, hj⟩, _, rfl⟩ := Finset.mem_image.mp hc
                   exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                     (hlt j _ _).trans (Finset.mem_filter.mp hj).2.1⟩)),
    Finset.card_union_of_disjoint hdisj, hcard_prev]; omega

private structure BelowPrefix {n : ℕ} (b : BalancedSpacedParenthesis n)
    (g : ∀ i : Fin n, i ∉ b.left → Fin (b.depth i)) (k : ℕ) : Type where
  col : ∀ i : Fin n, i.1 < k → i ∉ b.left → Fin n
  lt_id : ∀ i h1 h2, col i h1 h2 < i
  not_mem_legs : ∀ i h1 h2, col i h1 h2 ∉ b.right
  inj : ∀ i₁ i₂ h1₁ h1₂ h2₁ h2₂, col i₁ h1₁ h1₂ = col i₂ h2₁ h2₂ → i₁ = i₂
  choice_eq : ∀ (i : Fin n) (hik : i.1 < k) (hi : i ∉ b.left),
    col i hik hi =
      (availCols b col i (le_of_lt hik)).orderEmbOfFin
        (availCols_card_eq_depth b col lt_id not_mem_legs inj (le_of_lt hik) hi) (g i hi)

private theorem availCols_congr_bsp {n : ℕ} {b₁ b₂ : BalancedSpacedParenthesis n} (hb : b₁ = b₂)
    {k₁ k₂ : ℕ} {col₁ : ∀ i : Fin n, i.1 < k₁ → i ∉ b₁.left → Fin n}
    {col₂ : ∀ i : Fin n, i.1 < k₂ → i ∉ b₂.left → Fin n} {i : Fin n}
    (h1 : i.1 ≤ k₁) (h2 : i.1 ≤ k₂)
    (heq : ∀ j (hj1 : j.1 < k₁) (hj2 : j.1 < k₂) (hj1' : j ∉ b₁.left) (hj2' : j ∉ b₂.left),
      j < i → col₁ j hj1 hj1' = col₂ j hj2 hj2') :
    availCols b₁ col₁ i h1 = availCols b₂ col₂ i h2 := by
  subst hb
  have hprev : prevBelowCols b₁ col₁ i h1 = prevBelowCols b₁ col₂ i h2 := by
    ext c; simp only [prevBelowCols, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_filter, Finset.mem_univ]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h.symm ▸ (heq j _ _ hj.2 hj.2 hj.1).symm⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨j, hj, h.symm ▸ heq j _ _ hj.2 hj.2 hj.1⟩⟩
  simp only [availCols, hprev]

private def stepCol {n : ℕ} {b : BalancedSpacedParenthesis n}
    {g : ∀ i : Fin n, i ∉ b.left → Fin (b.depth i)} {k : ℕ} (P : BelowPrefix b g k)
    (i : Fin n) (hik : i.1 < k + 1) (hi : i ∉ b.left) : Fin n :=
  if hik' : i.1 < k then P.col i hik' hi
  else (availCols b P.col i (Nat.lt_succ_iff.mp hik)).orderEmbOfFin
    (availCols_card_eq_depth b P.col P.lt_id P.not_mem_legs P.inj (Nat.lt_succ_iff.mp hik) hi)
    (g i hi)

private lemma mem_availCols_stepCol {n : ℕ} {b : BalancedSpacedParenthesis n}
    {g : ∀ i : Fin n, i ∉ b.left → Fin (b.depth i)} {k : ℕ} (P : BelowPrefix b g k)
    {i : Fin n} (hik : i.1 < k + 1) (hi : i ∉ b.left) (hnk : ¬ i.1 < k) :
    stepCol P i hik hi ∈ availCols b P.col i (Nat.lt_succ_iff.mp hik) := by
  simp only [stepCol, dite_eq_right hnk]
  exact Finset.orderEmbOfFin_mem _ _ _

private lemma stepCol_lt {n : ℕ} {b : BalancedSpacedParenthesis n}
    {g : ∀ i : Fin n, i ∉ b.left → Fin (b.depth i)} {k : ℕ} (P : BelowPrefix b g k)
    (i : Fin n) (hik : i.1 < k + 1) (hi : i ∉ b.left) : stepCol P i hik hi < i := by
  by_cases hik' : i.1 < k
  · simp only [stepCol, dite_eq_left hik']; exact P.lt_id i hik' hi
  · have hmem := mem_availCols_stepCol P hik hi hik'
    simp only [availCols, Finset.mem_sdiff, Finset.mem_filter] at hmem; exact hmem.1.2

private lemma stepCol_not_mem {n : ℕ} {b : BalancedSpacedParenthesis n}
    {g : ∀ i : Fin n, i ∉ b.left → Fin (b.depth i)} {k : ℕ} (P : BelowPrefix b g k)
    (i : Fin n) (hik : i.1 < k + 1) (hi : i ∉ b.left) : stepCol P i hik hi ∉ b.right := by
  by_cases hik' : i.1 < k
  · simp only [stepCol, dite_eq_left hik']; exact P.not_mem_legs i hik' hi
  · have hmem := mem_availCols_stepCol P hik hi hik'
    simp only [availCols, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_union] at hmem
    exact fun hcR ↦ hmem.2 (Or.inl ⟨hcR, hmem.1.2⟩)

private lemma stepCol_inj {n : ℕ} {b : BalancedSpacedParenthesis n}
    {g : ∀ i : Fin n, i ∉ b.left → Fin (b.depth i)} {k : ℕ} (P : BelowPrefix b g k) :
    ∀ i₁ i₂ h1₁ h1₂ h2₁ h2₂, stepCol P i₁ h1₁ h1₂ = stepCol P i₂ h2₁ h2₂ → i₁ = i₂ := by
  have hcross : ∀ {a c : Fin n} (ha : a.1 < k) (ha' : a ∉ b.left) (hc : ¬ c.1 < k)
      (hc1 : c.1 < k + 1) (hc2 : c ∉ b.left), P.col a ha ha' ≠ stepCol P c hc1 hc2 := by
    intro a c ha ha' hc hc1 hc2 heq
    have hmem := mem_availCols_stepCol P hc1 hc2 hc
    rw [← heq] at hmem; simp only [availCols, Finset.mem_sdiff, Finset.mem_union] at hmem
    exact hmem.2 (Or.inr (Finset.mem_image.mpr
      ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by omega), ha'⟩⟩,
        Finset.mem_attach _ _, rfl⟩))
  intro i₁ i₂ h1₁ h1₂ h2₁ h2₂ heq
  by_cases hlt1 : i₁.1 < k <;> by_cases hlt2 : i₂.1 < k
  · simp only [stepCol, dite_eq_left hlt1, dite_eq_left hlt2] at heq
    exact P.inj i₁ i₂ hlt1 h1₂ hlt2 h2₂ heq
  · simp only [stepCol, dite_eq_left hlt1] at heq
    exact absurd heq (hcross hlt1 h1₂ hlt2 h2₁ h2₂)
  · simp only [stepCol, dite_eq_left hlt2] at heq
    exact absurd heq.symm (hcross hlt2 h2₂ hlt1 h1₁ h1₂)
  · exact Fin.ext (by omega)

private lemma stepCol_choice_eq {n : ℕ} {b : BalancedSpacedParenthesis n}
    {g : ∀ i : Fin n, i ∉ b.left → Fin (b.depth i)} {k : ℕ} (P : BelowPrefix b g k)
    (i : Fin n) (hik : i.1 < k + 1) (hi : i ∉ b.left) :
    stepCol P i hik hi =
      (availCols b (stepCol P) i (le_of_lt hik)).orderEmbOfFin
        (availCols_card_eq_depth b (stepCol P) (stepCol_lt P) (stepCol_not_mem P)
          (stepCol_inj P) (le_of_lt hik) hi) (g i hi) := by
  have heq_avail :
      availCols b P.col i (Nat.lt_succ_iff.mp hik) = availCols b (stepCol P) i (le_of_lt hik) :=
    availCols_congr_bsp (b₁ := b) rfl (Nat.lt_succ_iff.mp hik) (le_of_lt hik)
      fun j hj1 _ _ _ _ ↦ by simp only [stepCol, dite_eq_left hj1]
  by_cases hik' : i.1 < k
  · simp only [stepCol, dite_eq_left hik']
    exact (P.choice_eq i hik' hi).trans (orderEmbOfFin_congr heq_avail rfl _ _ _ _ rfl)
  · simp only [stepCol, dite_eq_right hik']
    exact orderEmbOfFin_congr heq_avail rfl _ _ _ _ rfl

private def belowPrefixRec {n : ℕ} (b : BalancedSpacedParenthesis n)
    (g : ∀ i : Fin n, i ∉ b.left → Fin (b.depth i)) : ∀ k : ℕ, BelowPrefix b g k
  | 0 =>
    { col := fun _ h _ ↦ absurd h (Nat.not_lt_zero _)
      lt_id := fun _ h _ ↦ absurd h (Nat.not_lt_zero _)
      not_mem_legs := fun _ h _ ↦ absurd h (Nat.not_lt_zero _)
      inj := fun _ _ h _ _ _ _ ↦ absurd h (Nat.not_lt_zero _)
      choice_eq := fun _ h _ ↦ absurd h (Nat.not_lt_zero _) }
  | k + 1 =>
    let P := belowPrefixRec b g k
    { col := stepCol P, lt_id := stepCol_lt P, not_mem_legs := stepCol_not_mem P
      inj := stepCol_inj P, choice_eq := stepCol_choice_eq P }

private theorem belowPrefix_unique {n : ℕ} {b : BalancedSpacedParenthesis n}
    {g : ∀ i : Fin n, i ∉ b.left → Fin (b.depth i)} {k : ℕ}
    (P₁ P₂ : BelowPrefix b g k) :
    ∀ (i : Fin n) (hik : i.1 < k) (hi : i ∉ b.left), P₁.col i hik hi = P₂.col i hik hi := by
  have hstrong : ∀ m : ℕ, ∀ (i : Fin n), i.1 = m →
      ∀ (hik : i.1 < k) (hi : i ∉ b.left), P₁.col i hik hi = P₂.col i hik hi := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i him hik hi
      have heq_avail := availCols_congr_bsp (b₁ := b) rfl (le_of_lt hik) (le_of_lt hik)
        fun j hj1 _ hj _ hji ↦ ih j.1 (him ▸ hji) j rfl hj1 hj
      rw [P₁.choice_eq i hik hi, P₂.choice_eq i hik hi]
      exact orderEmbOfFin_congr heq_avail rfl _ _ _ _ rfl
  exact fun i hik hi ↦ hstrong i.1 i rfl hik hi

private noncomputable def gbspToPermFun {n : ℕ} (x : GBalancedSpacedParenthesis n) :
    Equiv.Perm (Fin n) :=
  let P := belowPrefixRec x.bsp x.choice n
  let rowToCol : Fin n → Fin n := fun r ↦
    if hr : r.rev ∈ x.bsp.left then matchClose x.bsp r.rev hr else P.col r.rev r.rev.2 hr
  have hcross : ∀ {a c : Fin n} (ha : a.rev ∈ x.bsp.left) (hc : c.rev ∉ x.bsp.left),
      matchClose x.bsp a.rev ha ≠ P.col c.rev c.rev.2 hc := fun {a c} ha hc h ↦
    P.not_mem_legs c.rev c.rev.2 hc (h ▸ matchClose_mem_right x.bsp a.rev ha)
  have hinj : Function.Injective rowToCol := by
    intro r₁ r₂ h; dsimp only [rowToCol] at h
    by_cases h1 : r₁.rev ∈ x.bsp.left <;> by_cases h2 : r₂.rev ∈ x.bsp.left
    · rw [dite_eq_left h1, dite_eq_left h2] at h; exact Fin.rev_injective (matchClose_inj h)
    · rw [dite_eq_left h1, dite_eq_right h2] at h; exact absurd h (hcross h1 h2)
    · rw [dite_eq_right h1, dite_eq_left h2] at h; exact absurd h.symm (hcross h2 h1)
    · rw [dite_eq_right h1, dite_eq_right h2] at h
      exact Fin.rev_injective (P.inj r₁.rev r₂.rev r₁.rev.2 h1 r₂.rev.2 h2 h)
  (Equiv.ofBijective rowToCol
    ((Fintype.bijective_iff_injective_and_card rowToCol).2 ⟨hinj, rfl⟩)).symm

private theorem gbspToPermFun_symm_apply {n : ℕ} (x : GBalancedSpacedParenthesis n) (r : Fin n) :
    (gbspToPermFun x).symm r =
      if hr : r.rev ∈ x.bsp.left then matchClose x.bsp r.rev hr
      else (belowPrefixRec x.bsp x.choice n).col r.rev r.rev.2 hr := by simp [gbspToPermFun]

private theorem gbspToPermFun_peak_iff {n : ℕ} (x : GBalancedSpacedParenthesis n) (k : Fin n) :
    k.rev ≤ gbspToPermFun x k ↔ (k, gbspToPermFun x k) ∈ (partialArmLegOfBSP x.bsp).points := by
  let π := gbspToPermFun x
  have hsymm : π.symm (π k) = k := Equiv.symm_apply_apply π k
  rw [gbspToPermFun_symm_apply] at hsymm
  by_cases hr : (π k).rev ∈ x.bsp.left
  · rw [dite_eq_left hr] at hsymm
    have hm := mem_partialArmLeg_matchClose x.bsp (π k).rev hr
    rw [hsymm, Fin.rev_rev] at hm
    exact ⟨fun _ ↦ hm, fun _ ↦ (partialArmLegOfBSP x.bsp).above_antidiag (k, π k) hm⟩
  · rw [dite_eq_right hr] at hsymm
    have hlt := (belowPrefixRec x.bsp x.choice n).lt_id (π k).rev (π k).rev.2 hr
    rw [hsymm] at hlt
    exact ⟨fun hle ↦ absurd
        (lt_of_lt_of_le hlt (by simpa [Fin.rev_rev] using Fin.rev_le_rev.mpr hle)) (lt_irrefl _),
      fun hmem ↦ absurd (arms_partialArmLegOfBSP x.bsp ▸
        PartialArmLeg.mem_arms.mpr ⟨(k, π k), hmem, rfl⟩) hr⟩

private theorem eq_of_mem_partialArmLeg_points {n : ℕ} (x : GBalancedSpacedParenthesis n)
    {p : Fin n × Fin n} (hp : p ∈ (partialArmLegOfBSP x.bsp).points) :
    gbspToPermFun x p.1 = p.2 := by
  have ha : p.2.rev ∈ x.bsp.left :=
    arms_partialArmLegOfBSP x.bsp ▸ PartialArmLeg.mem_arms.mpr ⟨p, hp, rfl⟩
  have hsymm := gbspToPermFun_symm_apply x p.2
  rw [dite_eq_left ha, ← eq_matchClose_of_mem_points ha hp (Fin.rev_rev p.2).symm] at hsymm
  exact ((Equiv.symm_apply_eq (gbspToPermFun x)).mp hsymm).symm

private theorem partialArmLeg_ofPerm_gbspToPermFun {n : ℕ} (x : GBalancedSpacedParenthesis n) :
    PartialArmLeg.ofPerm (gbspToPermFun x) = partialArmLegOfBSP x.bsp := by
  ext ⟨k, y⟩
  rw [PartialArmLeg.mem_ofPerm_points]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun hp ↦ ?_⟩
  · dsimp only at h1 h2; subst h2; exact (gbspToPermFun_peak_iff x k).mp h1
  · have hval : gbspToPermFun x k = y := eq_of_mem_partialArmLeg_points x hp
    exact ⟨hval ▸ (partialArmLegOfBSP x.bsp).above_antidiag (k, y) hp, hval.symm⟩

private theorem gbspToPermFun_nonIntersecting {n : ℕ} (x : GBalancedSpacedParenthesis n) :
    HasNonIntersectingArmLeg (gbspToPermFun x) :=
  PartialArmLeg.isNonIntersecting_ofPerm_iff.mp
    (partialArmLeg_ofPerm_gbspToPermFun x ▸ isNonIntersecting_partialArmLegOfBSP x.bsp)

private noncomputable def gbspToPerm {n : ℕ} (x : GBalancedSpacedParenthesis n) :
    NonIntersectingArmLegPerm n := ⟨gbspToPermFun x, gbspToPermFun_nonIntersecting x⟩

private theorem armLegPhi_gbspToPerm {n : ℕ} (x : GBalancedSpacedParenthesis n) :
    armLegPhi (gbspToPerm x) = x.bsp := by
  have h := partialArmLeg_ofPerm_gbspToPermFun x
  ext : 1
  · change permArms (gbspToPermFun x) = x.bsp.left
    rw [← PartialArmLeg.arms_ofPerm, h, arms_partialArmLegOfBSP]
  · change permLegs (gbspToPermFun x) = x.bsp.right
    rw [← PartialArmLeg.legs_ofPerm, h, legs_partialArmLegOfBSP]

private def permAvailCols {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun c : Fin n ↦ c < i ∧ π c ≤ i.rev

private theorem permAvailCols_eq_availCols {n : ℕ} (π : NonIntersectingArmLegPerm n) (i : Fin n) :
    permAvailCols π.1 i =
      availCols (armLegPhi π) (fun j _ _ ↦ π.1.symm j.rev) i (le_refl i.1) := by
  ext c
  simp only [permAvailCols, availCols, prevBelowCols, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_sdiff, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
    Subtype.exists, armLegPhi_right, armLegPhi_left, mem_permLegs, mem_permArms]
  constructor
  · rintro ⟨hci, hpi⟩; refine ⟨hci, ?_⟩
    rintro (⟨hrev, _⟩ | ⟨j, hj, rfl⟩)
    · exact absurd ((Fin.rev_lt_rev.mpr hci).trans_le hrev) (not_lt_of_ge hpi)
    · rw [Equiv.apply_symm_apply] at hpi
      exact absurd (Fin.rev_lt_rev.mpr hj.1) (not_lt_of_ge hpi)
  · rintro ⟨hci, hnot⟩; refine ⟨hci, ?_⟩; by_contra hlt'; apply hnot
    by_cases hc_peak : c.rev ≤ π.1 c
    · exact Or.inl ⟨hc_peak, hci⟩
    · refine Or.inr ⟨(π.1 c).rev,
        ⟨by rw [← Fin.rev_lt_rev, Fin.rev_rev]; exact lt_of_not_ge hlt', ?_⟩, ?_⟩
      · rintro ⟨k, hk_peak, hk_eq⟩
        exact hc_peak ((π.1.injective (Fin.rev_injective hk_eq)) ▸ hk_peak)
      · rw [Fin.rev_rev, Equiv.symm_apply_apply]

private theorem not_symm_rev_le {n : ℕ} (π : NonIntersectingArmLegPerm n) {j : Fin n}
    (hj : j ∉ (armLegPhi π).left) : π.1.symm j.rev < j := by
  by_contra hle; apply hj; rw [armLegPhi_left, mem_permArms]
  exact ⟨π.1.symm j.rev, by simpa using Fin.rev_le_rev.mpr (le_of_not_gt hle), by simp⟩

private theorem symm_rev_not_mem_right {n : ℕ} (π : NonIntersectingArmLegPerm n) {j : Fin n}
    (hj : j ∉ (armLegPhi π).left) : π.1.symm j.rev ∉ (armLegPhi π).right := by
  intro hleg; rw [armLegPhi_right, mem_permLegs, Equiv.apply_symm_apply] at hleg
  exact absurd (not_symm_rev_le π hj) (not_lt_of_ge (Fin.rev_le_rev.mp hleg))

private theorem permAvailCols_card_eq_depth {n : ℕ} (π : NonIntersectingArmLegPerm n)
    {i : Fin n} (hi : i ∉ (armLegPhi π).left) :
    (permAvailCols π.1 i).card = (armLegPhi π).depth i := by
  rw [permAvailCols_eq_availCols π i]
  exact availCols_card_eq_depth (armLegPhi π) (fun j _ _ ↦ π.1.symm j.rev)
    (fun _ _ hj ↦ not_symm_rev_le π hj) (fun _ _ hj ↦ symm_rev_not_mem_right π hj)
    (fun _ _ _ _ _ _ heq ↦ Fin.rev_injective (π.1.symm.injective heq)) (le_refl i.1) hi

private theorem symm_rev_mem_permAvailCols {n : ℕ} (π : NonIntersectingArmLegPerm n)
    {i : Fin n} (hi : i ∉ (armLegPhi π).left) :
    π.1.symm i.rev ∈ permAvailCols π.1 i :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_symm_rev_le π hi, by simp⟩

private def permToGBSP {n : ℕ} (π : NonIntersectingArmLegPerm n) :
    GBalancedSpacedParenthesis n where
  bsp := armLegPhi π
  choice i hi :=
    ((permAvailCols π.1 i).orderIsoOfFin (permAvailCols_card_eq_depth π hi)).symm
      ⟨π.1.symm i.rev, symm_rev_mem_permAvailCols π hi⟩

private def permBelowPrefix_spec {n : ℕ} (π : NonIntersectingArmLegPerm n) :
    BelowPrefix (armLegPhi π) (permToGBSP π).choice n :=
  ⟨fun i _ _ ↦ π.1.symm i.rev, fun _ _ hj ↦ not_symm_rev_le π hj,
    fun _ _ hj ↦ symm_rev_not_mem_right π hj,
    fun _ _ _ _ _ _ heq ↦ Fin.rev_injective (π.1.symm.injective heq), fun i hik hi ↦ by
      have h1 := orderEmbOfFin_congr (permAvailCols_eq_availCols π i).symm rfl
        (availCols_card_eq_depth (armLegPhi π) (fun j _ _ ↦ π.1.symm j.rev)
          (fun _ _ hj ↦ not_symm_rev_le π hj) (fun _ _ hj ↦ symm_rev_not_mem_right π hj)
          (fun _ _ _ _ _ _ heq ↦ Fin.rev_injective (π.1.symm.injective heq)) (le_of_lt hik) hi)
        (permAvailCols_card_eq_depth π hi) ((permToGBSP π).choice i hi)
        ((permToGBSP π).choice i hi) rfl
      refine Eq.trans ?_ h1.symm
      change π.1.symm i.rev = ((permAvailCols π.1 i).orderIsoOfFin
        (permAvailCols_card_eq_depth π hi) ((permToGBSP π).choice i hi)).1
      simp only [permToGBSP, OrderIso.apply_symm_apply]⟩

/-- Surjectivity of `Φ` (`armLegPhi`): every balanced spaced parenthesization `b` arises as
`armLegPhi π` for some `π : NonIntersectingArmLegPerm n`. -/
theorem armLegPhi_surjective {n : ℕ} : Function.Surjective (@armLegPhi n) := fun b ↦
  ⟨gbspToPerm ⟨b, fun i _ ↦ ⟨0, b.zero_lt_depth i⟩⟩, armLegPhi_gbspToPerm _⟩

/-- Bijection `Φ' : NonIntersectingArmLegPerm n ≃ GBalancedSpacedParenthesis n`. -/
noncomputable def nonIntersectingArmLegEquivGBSP (n : ℕ) :
    NonIntersectingArmLegPerm n ≃ GBalancedSpacedParenthesis n where
  toFun := permToGBSP
  invFun := gbspToPerm
  left_inv π := by
    apply Subtype.ext
    refine Equiv.symm_bijective.injective (Equiv.ext fun r ↦ ?_)
    change (gbspToPermFun (permToGBSP π)).symm r = π.1.symm r
    rw [gbspToPermFun_symm_apply]
    by_cases hr : r.rev ∈ (armLegPhi π).left
    · have hr' : r.rev ∈ (permToGBSP π).bsp.left := hr
      rw [dite_eq_left hr']
      change matchClose (armLegPhi π) r.rev hr = π.1.symm r
      have hpart : PartialArmLeg.ofPerm π.1 = partialArmLegOfBSP (armLegPhi π) :=
        partialArmLegOfBSP_unique (PartialArmLeg.isNonIntersecting_ofPerm_iff.mpr π.2)
          (by simp) (by simp)
      obtain ⟨k, hk_peak, hk_eq⟩ := mem_permArms.mp hr
      have hpk : π.1 k = r := Fin.rev_injective (by simpa [Fin.rev_rev] using hk_eq)
      have hmem : (k, r) ∈ (partialArmLegOfBSP (armLegPhi π)).points :=
        hpart ▸ PartialArmLeg.mem_ofPerm_points.mpr ⟨hk_peak, hpk.symm⟩
      rw [← eq_matchClose_of_mem_points hr hmem (Fin.rev_rev r).symm, ← hpk,
        Equiv.symm_apply_apply]
    · have hr' : r.rev ∉ (permToGBSP π).bsp.left := hr
      rw [dite_eq_right hr']
      exact (belowPrefix_unique (belowPrefixRec (armLegPhi π) (permToGBSP π).choice n)
        (permBelowPrefix_spec π) r.rev r.rev.2 hr).trans (by
          change π.1.symm r.rev.rev = π.1.symm r; rw [Fin.rev_rev])
  right_inv x := by
    let π := gbspToPerm x
    have hb : armLegPhi π = x.bsp := armLegPhi_gbspToPerm x
    refine GBalancedSpacedParenthesis.ext hb fun i hi ↦ ?_
    have hi' : i ∉ x.bsp.left := hb ▸ hi
    have hperm_symm : ∀ j : Fin n, ∀ hj : j ∉ x.bsp.left,
        π.1.symm j.rev = (belowPrefixRec x.bsp x.choice n).col j j.2 hj := fun j hj ↦ by
      change (gbspToPermFun x).symm j.rev = _
      rw [gbspToPermFun_symm_apply, dite_eq_right (by simpa [Fin.rev_rev] using hj)]
      simp [Fin.rev_rev]
    have havail_eq : permAvailCols π.1 i =
        availCols x.bsp (belowPrefixRec x.bsp x.choice n).col i (le_of_lt i.2) := by
      rw [permAvailCols_eq_availCols π i]
      exact availCols_congr_bsp hb (le_refl i.1) (le_of_lt i.2) fun j _ _ _ hj' _ ↦ hperm_symm j hj'
    have hemb :
        (permAvailCols π.1 i).orderEmbOfFin (permAvailCols_card_eq_depth π hi)
            ((permToGBSP π).choice i hi) =
          (permAvailCols π.1 i).orderEmbOfFin (permAvailCols_card_eq_depth π hi)
            (Fin.cast (by rw [hb]) (x.choice i hi')) := by
      change ((permAvailCols π.1 i).orderIsoOfFin (permAvailCols_card_eq_depth π hi)
          ((permToGBSP π).choice i hi)).1 = _
      simp only [permToGBSP, OrderIso.apply_symm_apply]
      rw [hperm_symm i hi', (belowPrefixRec x.bsp x.choice n).choice_eq i i.2 hi']
      exact orderEmbOfFin_congr havail_eq.symm (by rw [hb]) _ _ _ _ (by simp)
    exact congrArg Fin.val (((permAvailCols π.1 i).orderEmbOfFin
      (permAvailCols_card_eq_depth π hi)).injective hemb) |>.trans (by simp)

/-- Underlying balanced spaced parenthesization of `nonIntersectingArmLegEquivGBSP n π`. -/
@[simp]
theorem nonIntersectingArmLegEquivGBSP_apply_bsp {n : ℕ} (π : NonIntersectingArmLegPerm n) :
    (nonIntersectingArmLegEquivGBSP n π).bsp = armLegPhi π := by rfl

/-- Choice index of `nonIntersectingArmLegEquivGBSP n π` at row `i ∉ (armLegPhi π).left`. -/
@[simp]
theorem nonIntersectingArmLegEquivGBSP_apply_choice_val {n : ℕ}
    (π : NonIntersectingArmLegPerm n) (i : Fin n)
    (hi : i ∉ (nonIntersectingArmLegEquivGBSP n π).bsp.left) :
    ((nonIntersectingArmLegEquivGBSP n π).choice i hi).1 =
      ((Finset.univ.filter fun c : Fin n ↦ c < i ∧ π.1 c ≤ i.rev).filter
        (· < π.1.symm i.rev)).card := by
  simp only [nonIntersectingArmLegEquivGBSP, Equiv.coe_fn_mk, permToGBSP, permAvailCols]
  exact orderIsoOfFin_symm_val (permAvailCols_card_eq_depth π hi) (symm_rev_mem_permAvailCols π hi)

/-- Image under `armLegPhi` of `(nonIntersectingArmLegEquivGBSP n).symm x`. -/
@[simp]
theorem armLegPhi_nonIntersectingArmLegEquivGBSP_symm {n : ℕ}
    (x : GBalancedSpacedParenthesis n) :
    armLegPhi ((nonIntersectingArmLegEquivGBSP n).symm x) = x.bsp := by
  simp [nonIntersectingArmLegEquivGBSP, armLegPhi_gbspToPerm]

/-- Fiber cardinality formula for `Φ` (`armLegPhi`). -/
theorem card_fiber_armLegPhi (n : ℕ) (b : BalancedSpacedParenthesis n) :
    (Finset.univ.filter fun π : NonIntersectingArmLegPerm n ↦ armLegPhi π = b).card =
      ∏ i ∈ Finset.univ.filter (· ∉ b.left), b.depth i := by
  let e : {π : NonIntersectingArmLegPerm n // armLegPhi π = b} ≃
      {g : GBalancedSpacedParenthesis n // g.bsp = b} :=
    Equiv.subtypeEquiv (nonIntersectingArmLegEquivGBSP n) fun _ ↦ by simp
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_subtype,
    card_gBalancedSpacedParenthesis_fiber]

/-- Total cardinality of `NonIntersectingArmLegPerm n` as `∑ b, ∏ i ∉ b.left, b.depth i`. -/
theorem card_nonIntersectingArmLegPerm_eq_sum_prod (n : ℕ) :
    Fintype.card (NonIntersectingArmLegPerm n) =
      ∑ b : BalancedSpacedParenthesis n, ∏ i ∈ Finset.univ.filter (· ∉ b.left), b.depth i := by
  rw [Fintype.card_congr (nonIntersectingArmLegEquivGBSP n), card_gBalancedSpacedParenthesis]

end Completion

/-! ### 3. Literal paper formula (`i.rev ∉ F`) and `n = 4`, `n = 6` witnesses -/

/-- Literal version of `GBalancedSpacedParenthesis` using the index condition `i.rev ∉ bsp.left`
(`n - i + 1 ∉ F`) printed in Section 3.1.2 of `arXiv:2603.20535v1`. -/
structure PaperGBalancedSpacedParenthesis (n : ℕ) : Type where
  /-- The underlying balanced spaced parenthesization `(F, L)`. -/
  bsp : BalancedSpacedParenthesis n
  /-- For each `i` with `i.rev ∉ bsp.left`, the choice index in `Fin (bsp.depth i)`. -/
  choice : ∀ i : Fin n, i.rev ∉ bsp.left → Fin (bsp.depth i)

/-- Extensionality for `PaperGBalancedSpacedParenthesis`. -/
@[ext (iff := false)]
theorem PaperGBalancedSpacedParenthesis.ext {n : ℕ} {x y : PaperGBalancedSpacedParenthesis n}
    (hb : x.bsp = y.bsp)
    (hc : ∀ (i : Fin n) (hi : i.rev ∉ x.bsp.left), (x.choice i hi).1 = (y.choice i (hb ▸ hi)).1) :
    x = y := by
  cases x; cases y; simp only at hb; subst hb; congr 1; funext i hi; exact Fin.ext (hc i hi)

/-- Computable decidable equality for `PaperGBalancedSpacedParenthesis`. -/
instance instDecidableEqPaperGBalancedSpacedParenthesis (n : ℕ) :
    DecidableEq (PaperGBalancedSpacedParenthesis n) := fun x y ↦
  if hb : x.bsp = y.bsp then
    if hc : ∀ i : Fin n, ∀ hi : i.rev ∉ x.bsp.left,
        (x.choice i hi).1 = (y.choice i (hb ▸ hi)).1
    then isTrue (PaperGBalancedSpacedParenthesis.ext hb hc)
    else isFalse fun h ↦ hc (fun _ _ ↦ by subst h; rfl)
  else isFalse fun h ↦ hb (congrArg PaperGBalancedSpacedParenthesis.bsp h)

/-- Equivalence between `PaperGBalancedSpacedParenthesis n` and sigma type over `i.rev ∉ b.left`. -/
@[expose]
def paperGBalancedSpacedParenthesisEquivSigma (n : ℕ) :
    PaperGBalancedSpacedParenthesis n ≃
      Σ b : BalancedSpacedParenthesis n,
        ∀ i : {i : Fin n // i.rev ∉ b.left}, Fin (b.depth i.1) where
  toFun g := ⟨g.bsp, fun i ↦ g.choice i.1 i.2⟩
  invFun s := ⟨s.1, fun i hi ↦ s.2 ⟨i, hi⟩⟩
  left_inv g := PaperGBalancedSpacedParenthesis.ext rfl fun _ _ ↦ rfl
  right_inv s := by cases s; rfl

/-- `Fintype` instance for `PaperGBalancedSpacedParenthesis`. -/
instance instFintypePaperGBalancedSpacedParenthesis (n : ℕ) :
    Fintype (PaperGBalancedSpacedParenthesis n) :=
  Fintype.ofEquiv _ (paperGBalancedSpacedParenthesisEquivSigma n).symm

/-- Total cardinality of `PaperGBalancedSpacedParenthesis n`. -/
theorem card_paperGBalancedSpacedParenthesis (n : ℕ) :
    Fintype.card (PaperGBalancedSpacedParenthesis n) =
      ∑ b : BalancedSpacedParenthesis n,
        ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.rev ∉ b.left), b.depth i := by
  rw [Fintype.card_congr (paperGBalancedSpacedParenthesisEquivSigma n), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Fintype.card_pi]
  simpa only [Fintype.card_fin] using
    prod_subtype_eq_filter (fun i : Fin n ↦ i.rev ∉ b.left) b.depth

/-- Concrete balanced spaced parenthesization `({0, 1}, {1, 3})` of length `4`. -/
@[expose]
def bspFin4Witness : BalancedSpacedParenthesis 4 where
  left := {0, 1}
  right := {1, 3}
  card_eq := by decide
  depth_pos := by decide

/-- Erratum witness at `n = 4`: for `b₀ = ({0, 1}, {1, 3})`, the fiber of `armLegPhi` has
cardinality `1`, whereas `∏_{i.rev ∉ b₀.left} b₀.depth i = 2`. -/
theorem paperGBSP_fiber_discrepancy_fin4 :
    (Finset.univ.filter fun π : NonIntersectingArmLegPerm 4 ↦
        armLegPhi π = bspFin4Witness).card = 1 ∧
      (∏ i ∈ Finset.univ.filter (· ∉ bspFin4Witness.left), bspFin4Witness.depth i) = 1 ∧
      (∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.rev ∉ bspFin4Witness.left),
        bspFin4Witness.depth i) = 2 := by
  refine ⟨?_, by decide, by decide⟩; rw [card_fiber_armLegPhi]; decide

private def bsp4FromPair (p : Finset (Fin 3) × Finset (Fin 3)) :
    Finset (Fin 4) × Finset (Fin 4) :=
  (insert 0 (p.1.map (Fin.succEmb 3)), insert 3 (p.2.map Fin.castSuccEmb))

private theorem bsp4FromPair_injOn :
    Set.InjOn bsp4FromPair (Finset.univ : Finset (Finset (Fin 3) × Finset (Fin 3))) := by
  intro p _ q _ heq; ext x
  · have h : Fin.succ x ∈ (bsp4FromPair p).1 ↔ Fin.succ x ∈ (bsp4FromPair q).1 := by
      rw [congrArg Prod.fst heq]
    simpa [bsp4FromPair, Fin.succ_ne_zero] using h
  · have h : Fin.castSucc x ∈ (bsp4FromPair p).2 ↔ Fin.castSucc x ∈ (bsp4FromPair q).2 := by
      rw [congrArg Prod.snd heq]
    have hne : Fin.castSucc x ≠ (3 : Fin 4) := Fin.castSucc_ne_last x
    simpa [bsp4FromPair, hne] using h

private theorem bspSet_fin4_eq_image :
    bspSet 4 =
      (Finset.univ.filter fun p : Finset (Fin 3) × Finset (Fin 3) ↦
        IsBalancedSpacedParenthesis (bsp4FromPair p).1 (bsp4FromPair p).2).image bsp4FromPair := by
  ext ⟨F, L⟩
  simp only [mem_bspSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    let b : BalancedSpacedParenthesis 4 := ⟨F, L, h.1, h.2⟩
    have h0 : (0 : Fin 4) ∈ F := zero_mem_left_of_pos (by decide) b
    have h3 : (3 : Fin 4) ∈ L := last_mem_right_of_pos (by decide) b
    let A : Finset (Fin 3) := (F.erase 0).preimage Fin.succ (Fin.succ_injective _).injOn
    let B : Finset (Fin 3) := (L.erase 3).preimage Fin.castSucc (Fin.castSucc_injective _).injOn
    have hpair : bsp4FromPair (A, B) = (F, L) := by
      ext x
      · simp only [bsp4FromPair, Finset.mem_insert, Finset.mem_map, Fin.coe_succEmb, A,
          Finset.mem_preimage, Finset.mem_erase]
        refine ⟨fun hx ↦ hx.elim (fun h ↦ h ▸ h0) fun ⟨_, ⟨_, hy⟩, hyx⟩ ↦ hyx ▸ hy, fun hxF ↦ ?_⟩
        rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨y, ⟨Fin.succ_ne_zero y, hxF⟩, rfl⟩
      · simp only [bsp4FromPair, Finset.mem_insert, Finset.mem_map, Fin.coe_castSuccEmb, B,
          Finset.mem_preimage, Finset.mem_erase]
        refine ⟨fun hx ↦ hx.elim (fun h ↦ h ▸ h3) fun ⟨_, ⟨_, hy⟩, hyx⟩ ↦ hyx ▸ hy, fun hxL ↦ ?_⟩
        rcases Fin.eq_castSucc_or_eq_last x with ⟨y, rfl⟩ | rfl
        · exact Or.inr ⟨y, ⟨Fin.castSucc_ne_last y, hxL⟩, rfl⟩
        · exact Or.inl rfl
    exact ⟨(A, B), hpair ▸ h, hpair⟩
  · rintro ⟨p, hp, heq⟩; cases heq; exact hp

private lemma sum_bsp4_eq (g : Finset (Fin 4) × Finset (Fin 4) → ℕ) :
    (∑ b : BalancedSpacedParenthesis 4, g (b.left, b.right)) =
      ∑ p ∈ (Finset.univ.filter fun p : Finset (Fin 3) × Finset (Fin 3) ↦
        IsBalancedSpacedParenthesis (bsp4FromPair p).1 (bsp4FromPair p).2),
          g (bsp4FromPair p) := by
  rw [Fintype.sum_equiv (balancedSpacedParenthesisEquivBspSet 4) (fun b ↦ g (b.left, b.right))
    (fun p ↦ g p.1) fun _ ↦ rfl, Finset.sum_coe_sort (bspSet 4) g, bspSet_fin4_eq_image,
    Finset.sum_image]
  exact fun p _ q _ heq ↦ bsp4FromPair_injOn (Finset.mem_univ p) (Finset.mem_univ q) heq

/-- At `n = 4`, there are `15` permutations with non-intersecting arm-leg diagrams (`B_4 = 15`). -/
theorem card_nonIntersectingArmLegPerm_fin4 :
    Fintype.card (NonIntersectingArmLegPerm 4) = 15 := by
  rw [card_nonIntersectingArmLegPerm_eq_sum_prod]; simp_rw [BalancedSpacedParenthesis.depth_def]
  rw [sum_bsp4_eq fun p ↦ ∏ i ∈ Finset.univ.filter (· ∉ p.1),
    ((p.1.filter (· ≤ i)).card - (p.2.filter (· < i)).card)]
  decide

/-- At `n = 4`, the literal paper `PaperGBalancedSpacedParenthesis 4` has cardinality `18 ≠ 15`. -/
theorem card_paperGBalancedSpacedParenthesis_fin4 :
    Fintype.card (PaperGBalancedSpacedParenthesis 4) = 18 := by
  rw [card_paperGBalancedSpacedParenthesis]; simp_rw [BalancedSpacedParenthesis.depth_def]
  rw [sum_bsp4_eq fun p ↦ ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ i.rev ∉ p.1),
    ((p.1.filter (· ≤ i)).card - (p.2.filter (· < i)).card)]
  decide

/-- Explicit bijection refutation at `n = 4`: `NonIntersectingArmLegPerm 4` (cardinality `15`)
is not in bijection with `PaperGBalancedSpacedParenthesis 4` (cardinality `18`). -/
theorem not_nonempty_equiv_paperGBSP_fin4 :
    ¬ Nonempty (NonIntersectingArmLegPerm 4 ≃ PaperGBalancedSpacedParenthesis 4) := by
  rintro ⟨e⟩
  have h := Fintype.card_congr e
  rw [card_nonIntersectingArmLegPerm_fin4, card_paperGBalancedSpacedParenthesis_fin4] at h
  omega

/-- Running example (`n = 6`, `π = 341526`, zero-indexed `![2, 3, 0, 4, 1, 5]`, matching
`figBSPtoITO.png`): `π` has non-intersecting arm-leg diagram, maps under `armLegPhi` to
`({0, 1, 4}, {3, 4, 5})`, and under `nonIntersectingArmLegEquivGBSP` carries choices `2 ↦ 1`,
`3 ↦ 0`, `5 ↦ 0`. -/
theorem running_example_fin6 :
    ∃ π : NonIntersectingArmLegPerm 6,
      (∀ i : Fin 6, π.1 i = ![2, 3, 0, 4, 1, 5] i) ∧
        (armLegPhi π).left = {0, 1, 4} ∧ (armLegPhi π).right = {3, 4, 5} ∧
        (∀ h2 : (2 : Fin 6) ∉ (nonIntersectingArmLegEquivGBSP 6 π).bsp.left,
          ((nonIntersectingArmLegEquivGBSP 6 π).choice 2 h2).1 = 1) ∧
        (∀ h3 : (3 : Fin 6) ∉ (nonIntersectingArmLegEquivGBSP 6 π).bsp.left,
          ((nonIntersectingArmLegEquivGBSP 6 π).choice 3 h3).1 = 0) ∧
        (∀ h5 : (5 : Fin 6) ∉ (nonIntersectingArmLegEquivGBSP 6 π).bsp.left,
          ((nonIntersectingArmLegEquivGBSP 6 π).choice 5 h5).1 = 0) := by
  let π : NonIntersectingArmLegPerm 6 :=
    ⟨perm341526Fin6, hasNonIntersectingArmLeg_perm341526Fin6⟩
  refine ⟨π, fun i ↦ perm341526Fin6_apply i, ?_, ?_, ?_, ?_, ?_⟩
  · rw [armLegPhi_left]; ext a
    simp only [mem_permArms, Finset.mem_insert, Finset.mem_singleton]; revert a; decide
  · rw [armLegPhi_right]; ext i
    simp only [mem_permLegs, Finset.mem_insert, Finset.mem_singleton]; revert i; decide
  · intro h2; rw [nonIntersectingArmLegEquivGBSP_apply_choice_val]; decide
  · intro h3; rw [nonIntersectingArmLegEquivGBSP_apply_choice_val]; decide
  · intro h5; rw [nonIntersectingArmLegEquivGBSP_apply_choice_val]; decide

end Papers.arxiv_2603_20535
