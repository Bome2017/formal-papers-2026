module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Kumar, Rajiv Kumar, Paramhans
   Kushwaha, "The Waldschmidt constant of square-free principal Borel ideals", arXiv:2609.32524,
   https://arxiv.org/abs/2609.32524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.WaldschmidtConstant
public import PaperLib.RingTheory.MvPolynomial.SquarefreeBorel
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Definitions, Preliminaries, and Constructions for Square-Free Principal Borel Ideals

1-based indexing bridges, gap tuples `T(m)` and `IT(m)`, associated-prime and Waldschmidt LP
bridges, Construction 1 (`T'(m)`) and Remark 1 (`t_l`), and minimal-prime / Borel-move counting
lemmas for `sfBorel.tex` (arXiv:2609.32524). All results use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_32524

open MvPolynomial

/-! ### 1. 1-based position and index helpers -/

section OneIdx

private lemma strictMono_nat_le {k : ℕ} (f : Fin k → ℕ) (hf : StrictMono f) (r : Fin k) :
    r.1 ≤ f r := by
  rcases r with ⟨r, hr⟩
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih => exact (ih (Nat.lt_of_succ_lt hr)).trans_lt (hf (Nat.lt_succ_self r))

private lemma strictMono_nat_add_le {k : ℕ} (f : Fin k → ℕ) (hf : StrictMono f)
    {q r : Fin k} (hqr : q ≤ r) : f q + (r.1 - q.1) ≤ f r := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hqr)
  have hdr : r.1 - q.1 = d := by omega
  rw [hdr]; clear hqr hdr
  induction d generalizing r with
  | zero => obtain rfl : q = r := Fin.ext (by omega); simp
  | succ d ih =>
    have hlt : q.1 + d < k := by have := r.2; omega
    have ih' := ih (r := ⟨q.1 + d, hlt⟩) rfl
    have hstep := hf (show (⟨q.1 + d, hlt⟩ : Fin k) < r from Fin.lt_def.mpr (by simp; omega))
    omega

/-- 1-based variable index `i_{j+1}` corresponding to the `(j+1)`-th variable of `σ`. -/
def oneIdx {n : ℕ} (σ : Finset (Fin n)) (j : Fin σ.card) : ℕ := (σ.orderEmbOfFin rfl j).1 + 1
/-- Definitional unfolding of `oneIdx`. -/
lemma oneIdx_def {n : ℕ} (σ : Finset (Fin n)) (j : Fin σ.card) :
    oneIdx σ j = (σ.orderEmbOfFin rfl j).1 + 1 := by rfl
/-- Every 1-based index `oneIdx σ j` is at least `1`. -/
@[simp] theorem oneIdx_pos {n : ℕ} (σ : Finset (Fin n)) (j : Fin σ.card) : 1 ≤ oneIdx σ j := by
  rw [oneIdx_def]; exact Nat.succ_pos _
/-- Every 1-based index `oneIdx σ j` is at most the ambient polynomial ring rank `n`. -/
theorem oneIdx_le {n : ℕ} (σ : Finset (Fin n)) (j : Fin σ.card) : oneIdx σ j ≤ n := by
  rw [oneIdx_def]; exact (σ.orderEmbOfFin rfl j).2
/-- Strict monotonicity of `oneIdx σ` in the position index `j : Fin σ.card`. -/
theorem strictMono_oneIdx {n : ℕ} (σ : Finset (Fin n)) : StrictMono (oneIdx σ) := fun _ _ h ↦ by
  rw [oneIdx_def, oneIdx_def]; exact Nat.succ_lt_succ ((σ.orderEmbOfFin rfl).strictMono h)
/-- The 1-based position `j.1 + 1` satisfies `j.1 + 1 ≤ oneIdx σ j`. -/
theorem pos_le_oneIdx {n : ℕ} (σ : Finset (Fin n)) (j : Fin σ.card) : j.1 + 1 ≤ oneIdx σ j := by
  rw [oneIdx_def]
  exact Nat.succ_le_succ (strictMono_nat_le (fun q ↦ (σ.orderEmbOfFin rfl q).1)
    (fun _ _ h ↦ (σ.orderEmbOfFin rfl).strictMono h) j)
/-- Spacing inequality `oneIdx σ j₁ + (j₂.1 - j₁.1) ≤ oneIdx σ j₂` for `j₁ ≤ j₂`. -/
theorem oneIdx_add_sub_le {n : ℕ} (σ : Finset (Fin n)) {j₁ j₂ : Fin σ.card} (h : j₁ ≤ j₂) :
    oneIdx σ j₁ + (j₂.1 - j₁.1) ≤ oneIdx σ j₂ :=
  strictMono_nat_add_le (oneIdx σ) (strictMono_oneIdx σ) h
/-- Cardinality of `tailInterval σ j` in 1-based coordinates: `i_{j+1} - (j+1) + 1`. -/
theorem card_tailInterval_eq_oneIdx {n : ℕ} (σ : Finset (Fin n)) (j : Fin σ.card) :
    (tailInterval σ j).card = oneIdx σ j - (j.1 + 1) + 1 := by
  rw [card_tailInterval, oneIdx_def]; omega
/-- Membership in `tailInterval σ j` expressed in 1-based coordinates `x.1 + 1`. -/
theorem mem_tailInterval_iff_oneIdx {n : ℕ} (σ : Finset (Fin n)) (j : Fin σ.card) (x : Fin n) :
    x ∈ tailInterval σ j ↔ j.1 + 1 ≤ x.1 + 1 ∧ x.1 + 1 ≤ oneIdx σ j := by
  rw [mem_tailInterval, Fin.le_def, oneIdx_def]; omega
/-- Gap-index predicate `IsGapIndex σ r` expressed via 1-based indices `oneIdx σ`. -/
theorem isGapIndex_iff_oneIdx {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) :
    IsGapIndex σ r ↔ r.1 = σ.card - 1 ∨
      ∃ h : r.1 + 1 < σ.card, oneIdx σ r + 1 < oneIdx σ ⟨r.1 + 1, h⟩ := by
  rw [isGapIndex_def, oneIdx_def]
  refine or_congr_right (exists_congr fun h ↦ by rw [oneIdx_def]; omega)

private lemma cast_le_orderEmb {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) :
    (⟨r.1, r.2.trans_le (σ.card_le_univ.trans_eq (Fintype.card_fin n))⟩ : Fin n) ≤
      σ.orderEmbOfFin rfl r := Fin.le_def.mpr (Nat.lt_succ_iff.mp (pos_le_oneIdx σ r))

private lemma orderEmb_succ_eq_of_not_isGapIndex {n : ℕ} (σ : Finset (Fin n))
    {r : Fin σ.card} (hr : ¬ IsGapIndex σ r) (hr1 : r.1 + 1 < σ.card) :
    (σ.orderEmbOfFin rfl ⟨r.1 + 1, hr1⟩).1 = (σ.orderEmbOfFin rfl r).1 + 1 := by
  have h1 : ¬ (σ.orderEmbOfFin rfl r).1 + 1 < (σ.orderEmbOfFin rfl ⟨r.1 + 1, hr1⟩).1 :=
    fun hlt ↦ hr ((isGapIndex_def σ r).mpr (Or.inr ⟨hr1, hlt⟩))
  have h2 : (σ.orderEmbOfFin rfl r).1 < (σ.orderEmbOfFin rfl ⟨r.1 + 1, hr1⟩).1 :=
    (σ.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (Nat.lt_succ_self r.1))
  omega

end OneIdx

/-! ### 2. Gap tuple `T(m)` and `IT(m)` -/

section GapTuple

/-- Finite set of gap positions `r : Fin σ.card` (`IsGapIndex σ r`), corresponding to `T(m)`. -/
def gapIndices {n : ℕ} (σ : Finset (Fin n)) : Finset (Fin σ.card) :=
  Finset.univ.filter (IsGapIndex σ)
/-- Definitional unfolding of `gapIndices`. -/
lemma gapIndices_def {n : ℕ} (σ : Finset (Fin n)) :
    gapIndices σ = Finset.univ.filter (IsGapIndex σ) := by rfl
/-- Membership in `gapIndices σ` is `IsGapIndex σ`. -/
@[simp] theorem mem_gapIndices_iff {n : ℕ} (σ : Finset (Fin n)) (j : Fin σ.card) :
    j ∈ gapIndices σ ↔ IsGapIndex σ j := by
  rw [gapIndices_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ j)
/-- Sorted list `(t_k, ..., t_0)` of gap positions in strictly increasing order. -/
def gapList {n : ℕ} (σ : Finset (Fin n)) : List (Fin σ.card) := (gapIndices σ).sort (· ≤ ·)
/-- Definitional unfolding of `gapList`. -/
lemma gapList_def {n : ℕ} (σ : Finset (Fin n)) : gapList σ = (gapIndices σ).sort (· ≤ ·) := by rfl
/-- Membership in `gapList σ` coincides with `IsGapIndex σ`. -/
@[simp] theorem mem_gapList_iff {n : ℕ} (σ : Finset (Fin n)) (j : Fin σ.card) :
    j ∈ gapList σ ↔ IsGapIndex σ j := by rw [gapList_def, Finset.mem_sort, mem_gapIndices_iff]
/-- `gapList σ` is strictly increasing. -/
theorem gapList_sorted {n : ℕ} (σ : Finset (Fin n)) : (gapList σ).Pairwise (· < ·) := by
  rw [gapList_def]; exact ((gapIndices σ).sortedLT_sort).pairwise
/-- `gapList σ` has no duplicate entries. -/
theorem gapList_nodup {n : ℕ} (σ : Finset (Fin n)) :
    (gapList σ).Nodup := by rw [gapList_def]; exact Finset.sort_nodup _ _
/-- Largest gap position `t_0` (namely `σ.card - 1`, corresponding to `s`) when `σ.Nonempty`. -/
def maxGap {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) : Fin σ.card :=
  ⟨σ.card - 1, Nat.sub_lt hs.card_pos one_pos⟩
/-- Definitional unfolding of `maxGap`. -/
lemma maxGap_def {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) :
    maxGap σ hs = ⟨σ.card - 1, Nat.sub_lt hs.card_pos one_pos⟩ := by rfl
/-- Numeric value `(maxGap σ hs).1 = σ.card - 1`. -/
@[simp] theorem maxGap_val {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) :
    (maxGap σ hs).1 = σ.card - 1 := by rfl
/-- `maxGap σ hs` belongs to `gapIndices σ`. -/
theorem maxGap_mem_gapIndices {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) :
    maxGap σ hs ∈ gapIndices σ := by
  rw [mem_gapIndices_iff, isGapIndex_def]; exact Or.inl (maxGap_val σ hs)
/-- Every `r : Fin σ.card` satisfies `r ≤ maxGap σ hs`. -/
theorem le_maxGap {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) (r : Fin σ.card) :
    r ≤ maxGap σ hs := by rw [Fin.le_def, maxGap_val]; have hr := r.2; omega
/-- The 1-based variable index at `maxGap σ hs` equals `(σ.max' hs).1 + 1`. -/
theorem oneIdx_maxGap_eq_max' {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) :
    oneIdx σ (maxGap σ hs) = (σ.max' hs).1 + 1 := by
  rw [oneIdx_def, maxGap_def]; congr 1
  exact congrArg Fin.val (Finset.orderEmbOfFin_last rfl hs.card_pos)
/-- When `σ.Nonempty`, `gapIndices σ` is nonempty (it contains `maxGap σ hs`). -/
theorem gapIndices_nonempty {n : ℕ} {σ : Finset (Fin n)} (hs : σ.Nonempty) :
    (gapIndices σ).Nonempty := ⟨maxGap σ hs, maxGap_mem_gapIndices σ hs⟩
/-- Smallest gap position `t_k` in `gapIndices σ` when `σ.Nonempty`. -/
def minGap {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) : Fin σ.card :=
  (gapIndices σ).min' (gapIndices_nonempty hs)
/-- Definitional unfolding of `minGap`. -/
lemma minGap_def {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) :
    minGap σ hs = (gapIndices σ).min' (gapIndices_nonempty hs) := by rfl
/-- `minGap σ hs` belongs to `gapIndices σ`. -/
theorem minGap_mem_gapIndices {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) :
    minGap σ hs ∈ gapIndices σ := by
  rw [minGap_def]; exact Finset.min'_mem (gapIndices σ) (gapIndices_nonempty hs)
/-- Every element `r ∈ gapIndices σ` satisfies `minGap σ hs ≤ r`. -/
theorem minGap_le {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty) {r : Fin σ.card}
    (hr : r ∈ gapIndices σ) :
    minGap σ hs ≤ r := by rw [minGap_def]; exact Finset.min'_le (gapIndices σ) r hr

/-- **CKSV Lemma 2.4 (`sfBorel.tex:154`)**: if `IsGapIndex σ j₁` and `j₁ < j₂`, then
`(tailInterval σ j₁).card < (tailInterval σ j₂).card`. -/
theorem gapIndex_tailCard_strictMono {n : ℕ} (σ : Finset (Fin n)) {j₁ j₂ : Fin σ.card}
    (hj₁ : IsGapIndex σ j₁) (h : j₁ < j₂) :
    (tailInterval σ j₁).card < (tailInterval σ j₂).card := by
  have hj1_ne : j₁.1 ≠ σ.card - 1 := by have hlt : j₁.1 < j₂.1 := h; have := j₂.2; omega
  obtain ⟨hj1', hgap⟩ := ((isGapIndex_iff_oneIdx σ j₁).mp hj₁).resolve_left hj1_ne
  let j₁' : Fin σ.card := ⟨j₁.1 + 1, hj1'⟩
  have hadd := oneIdx_add_sub_le σ (show j₁' ≤ j₂ from Fin.le_def.mpr h)
  have h1 := pos_le_oneIdx σ j₁; have h2 := pos_le_oneIdx σ j₂
  rw [card_tailInterval_eq_oneIdx, card_tailInterval_eq_oneIdx]
  change oneIdx σ j₁ + 1 < oneIdx σ j₁' at hgap
  change oneIdx σ j₁' + (j₂.1 - (j₁.1 + 1)) ≤ oneIdx σ j₂ at hadd; omega

/-- 1-based spacing form of CKSV Lemma 2.4:
`oneIdx σ j₁ - (j₁.1 + 1) < oneIdx σ j₂ - (j₂.1 + 1)` for `IsGapIndex σ j₁` and `j₁ < j₂`. -/
theorem gapIndex_oneIdx_sub_lt {n : ℕ} (σ : Finset (Fin n)) {j₁ j₂ : Fin σ.card}
    (hj₁ : IsGapIndex σ j₁) (h : j₁ < j₂) :
    oneIdx σ j₁ - (j₁.1 + 1) < oneIdx σ j₂ - (j₂.1 + 1) := by
  have hlt := gapIndex_tailCard_strictMono σ hj₁ h
  rw [card_tailInterval_eq_oneIdx, card_tailInterval_eq_oneIdx] at hlt; omega

/-- **Theorem `thm: description of primes` (`sfBorel.tex:157-159`)**: associated primes of
`sfPrincipalBorelIdeal K σ` correspond to minimal monomial generators of
`sfBorelIdeal K ((tailInterval σ) '' {r | IsGapIndex σ r})`. -/
theorem mem_associatedPrimes_sfPrincipalBorelIdeal_paper {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (P : Ideal (MvPolynomial (Fin n) K)) :
    P ∈ (sfPrincipalBorelIdeal K σ).associatedPrimes ↔
      ∃ C : Finset (Fin n), P = coordVarIdeal K (C : Set (Fin n)) ∧
        (C.sum fun v ↦ Finsupp.single v 1) ∈
          minimalMonomialExponents
            (sfBorelIdeal K ((tailInterval σ) '' {r : Fin σ.card | IsGapIndex σ r})) := by
  rw [mem_associatedPrimes_sfPrincipalBorelIdeal_iff, mem_minimalPrimes_sfPrincipalBorelIdeal_iff]
  refine exists_congr fun C ↦ and_congr_right fun _ ↦ ?_
  rw [minimal_tailInterval_iff_mem_minimalMonomialExponents (R := K) σ C,
    sfBorelIdeal_range_tailInterval_eq_gap K σ]

/-- **Irredundancy remark (`sfBorel.tex:161-162`)**: every `t ∈ gapIndices σ` yields
`coordVarIdeal K (tailInterval σ t : Set (Fin n))` inside
`(sfPrincipalBorelIdeal K σ).associatedPrimes`. -/
theorem coordVarIdeal_tailInterval_mem_associatedPrimes {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) {t : Fin σ.card} (ht : t ∈ gapIndices σ) :
    coordVarIdeal K (tailInterval σ t : Set (Fin n)) ∈
      (sfPrincipalBorelIdeal K σ).associatedPrimes := by
  rw [mem_associatedPrimes_sfPrincipalBorelIdeal_iff]
  exact coordVarIdeal_tailInterval_mem_minimalPrimes_of_isGapIndex σ
    ((mem_gapIndices_iff σ t).mp ht)

end GapTuple

/-! ### 3. Waldschmidt LP and submatrix reduction bridges -/

section LPBridges

private lemma mem_coordVarIdeal_X_iff {R : Type*} [CommSemiring R] [Nontrivial R] {n : ℕ}
    {S : Finset (Fin n)} {v : Fin n} :
    (X v : MvPolynomial (Fin n) R) ∈ coordVarIdeal R (S : Set (Fin n)) ↔ v ∈ S := by
  classical
  rw [mem_coordVarIdeal_iff]
  refine ⟨fun h ↦ ?_, fun hv m hm ↦ ?_⟩
  · obtain ⟨w, hw, hw0⟩ := h (Finsupp.single v 1)
      (by rw [X, support_monomial, ite_eq_right one_ne_zero]; simp)
    exact (em (w = v)).elim (· ▸ hw) (fun hne ↦ False.elim (hw0 (Finsupp.single_eq_of_ne hne)))
  · have hm' : m = Finsupp.single v 1 := Finset.mem_singleton.mp (support_monomial_subset hm)
    subst hm'; exact ⟨v, hv, by simp⟩

/-- Over `[Nontrivial R]`, `sfPrincipalBorelIdeal R σ ≠ ⊥`. -/
theorem sfPrincipalBorelIdeal_ne_bot (R : Type*) [CommSemiring R] [Nontrivial R] {n : ℕ}
    (σ : Finset (Fin n)) : sfPrincipalBorelIdeal R σ ≠ ⊥ := by
  intro hbot
  have hmem :=
    squarefreeMonomial_mem_sfPrincipalBorelIdeal (R := R) (IsSquarefreeBorelMove.refl σ)
  rw [hbot, Ideal.mem_bot, squarefreeMonomial_eq_monomial, monomial_eq_zero] at hmem
  exact one_ne_zero hmem

/-- Over `[Nontrivial R]`, if `σ.Nonempty`, then `sfPrincipalBorelIdeal R σ ≠ ⊤`. -/
theorem sfPrincipalBorelIdeal_ne_top (R : Type*) [CommSemiring R] [Nontrivial R] {n : ℕ}
    {σ : Finset (Fin n)} (hs : σ.Nonempty) : sfPrincipalBorelIdeal R σ ≠ ⊤ := by
  classical
  intro htop
  have hle : sfPrincipalBorelIdeal R σ ≤ coordVarIdeal R (Set.univ : Set (Fin n)) := by
    rw [sfPrincipalBorelIdeal_eq_span, Ideal.span_le]
    rintro _ ⟨τ, hmove, rfl⟩
    rw [SetLike.mem_coe, squarefreeMonomial_eq_monomial, mem_coordVarIdeal_iff]
    intro m hm
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (hmove.card_eq ▸ hs.card_pos)
    rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm; subst hm
    refine ⟨v, Set.mem_univ v, ?_⟩
    have hsum : (∑ u ∈ τ, Finsupp.single u (1 : ℕ)) v = ∑ u ∈ τ, (Finsupp.single u (1 : ℕ)) v :=
      map_sum (Finsupp.lapply v : (Fin n →₀ ℕ) →ₗ[ℕ] ℕ) _ τ
    rw [hsum]; exact (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨v, hv, by simp⟩).ne'
  have h1 : (1 : MvPolynomial (Fin n) R) ∈ coordVarIdeal R (Set.univ : Set (Fin n)) :=
    (top_unique (htop ▸ hle)) ▸ Submodule.mem_top
  rw [mem_coordVarIdeal_iff] at h1; obtain ⟨_, _, hv⟩ := h1 0 (by simp); exact hv rfl

/-- For nonempty `σ : Finset (Fin n)`, `1 ≤ waldschmidtConstant (sfPrincipalBorelIdeal K σ)`. -/
theorem one_le_waldschmidtConstant_sfPrincipalBorelIdeal {K : Type*} [Field K] {n : ℕ}
    {σ : Finset (Fin n)} (hs : σ.Nonempty) :
    1 ≤ waldschmidtConstant (sfPrincipalBorelIdeal K σ) := by
  rw [waldschmidtConstant_eq_sInf_primal (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K σ)
    (sfPrincipalBorelIdeal_ne_bot K σ) (sfPrincipalBorelIdeal_ne_top K hs)]
  have hC₀ : tailInterval σ (maxGap σ hs) ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) :=
    (mem_minimalPrimeFinsets_iff).mpr <| coordVarIdeal_tailInterval_mem_minimalPrimes_of_isGapIndex
      σ ((mem_gapIndices_iff σ (maxGap σ hs)).mp (maxGap_mem_gapIndices σ hs))
  refine le_csInf ?_ fun _ ⟨y, ⟨hy0, hy1⟩, hEq⟩ ↦
      hEq ▸ (hy1 _ hC₀).trans (Finset.sum_le_univ_sum_of_nonneg hy0)
  refine ⟨∑ _ : Fin n, (1 : ℝ), fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, fun C hC ↦ ?_⟩, rfl⟩
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hCne : C.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
    have hP := mem_minimalPrimeFinsets_iff.mp hC
    rw [Finset.coe_empty, coordVarIdeal_empty] at hP
    exact sfPrincipalBorelIdeal_ne_bot K σ (le_bot_iff.mp hP.le)
  exact Nat.one_le_cast.mpr hCne.card_pos

/-- For nonempty `σ : Finset (Fin n)`, `0 < waldschmidtConstant (sfPrincipalBorelIdeal K σ)`. -/
theorem waldschmidtConstant_sfPrincipalBorel_pos {K : Type*} [Field K] {n : ℕ}
    {σ : Finset (Fin n)} (hs : σ.Nonempty) :
    0 < waldschmidtConstant (sfPrincipalBorelIdeal K σ) :=
  lt_of_lt_of_le zero_lt_one (one_le_waldschmidtConstant_sfPrincipalBorelIdeal hs)

/-- **CKSV Lemma 3.1 (`sfBorel.tex:192`, `sfBorel.tex:236`)**:
every `C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)` satisfies `∀ v ∈ C, v ≤ σ.max' hs`. -/
theorem mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_subset_Iic {K : Type*} [Field K] {n : ℕ}
    {σ : Finset (Fin n)} (hs : σ.Nonempty) {C : Finset (Fin n)}
    (hC : C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)) :
    ∀ v ∈ C, v ≤ σ.max' hs := by
  obtain ⟨C', hCeq, ⟨r, τ, hmove, hτC'⟩, hC_min⟩ :=
    (mem_minimalPrimes_sfPrincipalBorelIdeal_iff σ _).mp (mem_minimalPrimeFinsets_iff.mp hC)
  have hCC' : C = C' := Finset.ext fun v ↦ by
    rw [← mem_coordVarIdeal_X_iff (R := K), hCeq, mem_coordVarIdeal_X_iff]
  subst hCC'
  have hCτ : C = τ := Finset.Subset.antisymm (hC_min ⟨r, τ, hmove, Finset.Subset.rfl⟩ hτC') hτC'
  subst hCτ
  rw [tailInterval_def, isSquarefreeBorelMove_Icc_iff (cast_le_orderEmb σ r)] at hmove
  exact fun v hv ↦ (hmove.2 v hv).trans
    (((σ.orderEmbOfFin rfl).monotone (le_maxGap σ hs r)).trans_eq
      (by rw [maxGap_def]; exact Finset.orderEmbOfFin_last rfl hs.card_pos))

/-- **Waldschmidt LP & Submatrix Reduction Bridge (`sfBorel.tex:184-192`)**:
any nonnegative `y : Fin n → ℝ` satisfying the submatrix rows `tailInterval σ r` and monotonicity
up to `σ.max' hs` upper-bounds `waldschmidtConstant (sfPrincipalBorelIdeal K σ)`. -/
theorem waldschmidtConstant_le_of_submatrix_primal {K : Type*} [Field K] {n : ℕ}
    {σ : Finset (Fin n)} (hs : σ.Nonempty) (y : Fin n → ℝ) (hy0 : ∀ v, 0 ≤ y v)
    (h1 : ∀ r : Fin σ.card, 1 ≤ ∑ v ∈ tailInterval σ r, y v)
    (h2 : ∀ a b : Fin n, a ≤ b → b.1 < σ.card → y b ≤ y a)
    (h3 : ∀ v : Fin n, σ.card ≤ v.1 → v ≤ σ.max' hs →
      y v ≤ y ⟨σ.card - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hs.card_pos one_pos)
        (by simpa using Finset.card_le_univ σ)⟩) :
    waldschmidtConstant (sfPrincipalBorelIdeal K σ) ≤ ∑ v : Fin n, y v :=
  waldschmidtConstant_le_of_primal (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K σ)
    (sfPrincipalBorelIdeal_ne_bot K σ) (sfPrincipalBorelIdeal_ne_top K hs) hy0 fun _ hC ↦
      forall_le_sum_of_monotone_submatrix hs y h1 h2 h3 (mem_minimalPrimeFinsets_iff.mp hC)

/-- Under `h2` and `h3` of Lemma 3.3, `1 ≤ ∑ v ∈ tailInterval σ r, y v` at `r ∈ gapIndices σ`
suffices for all `r : Fin σ.card`. -/
theorem forall_tailInterval_ge_one_of_gap {n : ℕ} {σ : Finset (Fin n)} (hs : σ.Nonempty)
    (y : Fin n → ℝ) (hgap : ∀ r ∈ gapIndices σ, 1 ≤ ∑ v ∈ tailInterval σ r, y v)
    (h2 : ∀ a b : Fin n, a ≤ b → b.1 < σ.card → y b ≤ y a)
    (h3 : ∀ v : Fin n, σ.card ≤ v.1 → v ≤ σ.max' hs →
      y v ≤ y ⟨σ.card - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hs.card_pos one_pos)
        (by simpa using Finset.card_le_univ σ)⟩) :
    ∀ r : Fin σ.card, 1 ≤ ∑ v ∈ tailInterval σ r, y v := by
  intro r; obtain ⟨d, hd⟩ : ∃ d : ℕ, σ.card - 1 - r.1 = d := ⟨_, rfl⟩
  induction d generalizing r with
  | zero =>
    have hr : r = maxGap σ hs := Fin.ext (by have := r.2; rw [maxGap_val]; omega)
    exact hr ▸ hgap _ (maxGap_mem_gapIndices σ hs)
  | succ d ih =>
    by_cases hrg : r ∈ gapIndices σ
    · exact hgap r hrg
    · have hr1 : r.1 + 1 < σ.card := by have := r.2; omega
      let r' : Fin σ.card := ⟨r.1 + 1, hr1⟩
      have ih' := ih r' (by simp [r']; omega)
      have hsucc_eq : (σ.orderEmbOfFin rfl r').1 = (σ.orderEmbOfFin rfl r).1 + 1 :=
        orderEmb_succ_eq_of_not_isGapIndex σ (fun h ↦ hrg ((mem_gapIndices_iff σ r).mpr h)) hr1
      let a : Fin n := ⟨r.1, r.2.trans_le (σ.card_le_univ.trans_eq (Fintype.card_fin n))⟩
      let b' : Fin n := σ.orderEmbOfFin rfl r'
      have ha_le : a ≤ b' := (cast_le_orderEmb σ r).trans
        ((σ.orderEmbOfFin rfl).monotone (Fin.le_def.mpr (Nat.le_succ r.1)))
      have hya : y b' ≤ y a := by
        by_cases hb' : b'.1 < σ.card
        · exact h2 a b' ha_le hb'
        · have hb'_le : b' ≤ σ.max' hs :=
            ((σ.orderEmbOfFin rfl).monotone (le_maxGap σ hs r')).trans_eq
              (by rw [maxGap_def]; exact Finset.orderEmbOfFin_last rfl hs.card_pos)
          exact (h3 b' (not_lt.mp hb') hb'_le).trans (h2 a ⟨σ.card - 1, _⟩
            (Fin.le_def.mpr (by simp [a]; omega)) (Nat.sub_lt hs.card_pos one_pos))
      have ha_not : a ∉ tailInterval σ r' := fun hm ↦
        (Nat.lt_succ_self r.1).not_ge ((mem_tailInterval σ r' a).mp hm).1
      have hb'_not : b' ∉ tailInterval σ r := fun hm ↦
        (Fin.lt_def.mpr (by rw [hsucc_eq]; exact Nat.lt_succ_self _)).not_ge
          ((mem_tailInterval σ r b').mp hm).2
      have hinsert_eq : insert a (tailInterval σ r') = insert b' (tailInterval σ r) := by
        ext x; simp only [Finset.mem_insert, mem_tailInterval, Fin.ext_iff, Fin.le_def]
        have hpos := pos_le_oneIdx σ r; rw [oneIdx_def] at hpos
        change x.1 = r.1 ∨ (r.1 + 1 ≤ x.1 ∧ x.1 ≤ (σ.orderEmbOfFin rfl r').1) ↔
          x.1 = (σ.orderEmbOfFin rfl r').1 ∨ (r.1 ≤ x.1 ∧ x.1 ≤ (σ.orderEmbOfFin rfl r).1)
        rw [hsucc_eq]; omega
      have hsum_eq : y a + ∑ v ∈ tailInterval σ r', y v = y b' + ∑ v ∈ tailInterval σ r, y v :=
        by rw [← Finset.sum_insert ha_not, hinsert_eq, Finset.sum_insert hb'_not]
      linarith

end LPBridges

/-! ### 4. Construction `cons: definition of T'(m)` and Remark `remk: existence of l ...` -/

section TPrimeConstruction

private lemma tPrimeAux_dec {n : ℕ} {σ : Finset (Fin n)} {cur nxt : Fin σ.card}
    (hlt : oneIdx σ cur < nxt.1 + 1) : σ.card - nxt.1 < σ.card - cur.1 := by
  have hle := pos_le_oneIdx σ cur; have hnxt := nxt.2; omega

private def tPrimeAux {n : ℕ} (σ : Finset (Fin n)) (cur : Fin σ.card) : List (Fin σ.card) :=
  let S := (gapIndices σ).filter fun t ↦ oneIdx σ cur < t.1 + 1 ∧ oneIdx σ t < σ.card
  if hS : S.Nonempty then cur :: tPrimeAux σ (S.min' hS) else [cur]
termination_by σ.card - cur.1
decreasing_by exact tPrimeAux_dec (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2.1

private lemma tPrimeAux_ne_nil {n : ℕ} (σ : Finset (Fin n)) (cur : Fin σ.card) :
    tPrimeAux σ cur ≠ [] := by rw [tPrimeAux.eq_1]; split_ifs <;> simp

private lemma tPrimeAux_head {n : ℕ} (σ : Finset (Fin n)) (cur : Fin σ.card) :
    (tPrimeAux σ cur).head (tPrimeAux_ne_nil σ cur) = cur := by
  rw [List.head_eq_iff_head?_eq_some, tPrimeAux.eq_1]; split_ifs <;> rfl

private lemma mem_tPrimeAux_props {n : ℕ} (σ : Finset (Fin n)) (cur : Fin σ.card)
    (hcur_gap : IsGapIndex σ cur) (hcur_lt : oneIdx σ cur < σ.card) :
    ∀ t ∈ tPrimeAux σ cur, IsGapIndex σ t ∧ oneIdx σ t < σ.card := by
  rw [tPrimeAux.eq_1]; split_ifs with hS
  · intro t ht; rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨hcur_gap, hcur_lt⟩
    · have hm := Finset.mem_filter.mp (Finset.min'_mem _ hS)
      exact mem_tPrimeAux_props σ _ ((mem_gapIndices_iff σ _).mp hm.1) hm.2.2 t ht'
  · intro t ht; rw [List.mem_singleton] at ht; exact ht ▸ ⟨hcur_gap, hcur_lt⟩
termination_by σ.card - cur.1
decreasing_by exact tPrimeAux_dec (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2.1

private lemma tPrimeAux_chain {n : ℕ} (σ : Finset (Fin n)) (cur : Fin σ.card) :
    (tPrimeAux σ cur).IsChain fun a b ↦
      oneIdx σ a < b.1 + 1 ∧ b ∈ gapIndices σ ∧ oneIdx σ b ≤ σ.card - 1 ∧
        ∀ t ∈ gapIndices σ, oneIdx σ a < t.1 + 1 → oneIdx σ t ≤ σ.card - 1 → b ≤ t := by
  rw [tPrimeAux.eq_1]; split_ifs with hS
  · rw [List.isChain_cons]; refine ⟨fun b hb ↦ ?_, tPrimeAux_chain σ _⟩
    have hhead : (tPrimeAux σ (Finset.min' _ hS)).head? = some (Finset.min' _ hS) := by
      rw [← List.head_eq_iff_head?_eq_some (tPrimeAux_ne_nil σ _), tPrimeAux_head]
    rw [hhead, Option.mem_some_iff] at hb; subst hb
    have hm := Finset.mem_filter.mp (Finset.min'_mem _ hS)
    exact ⟨hm.2.1, hm.1, Nat.le_sub_one_of_lt hm.2.2, fun t ht h1 h2 ↦
      Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht, h1, by have := cur.2; omega⟩)⟩
  · exact List.IsChain.singleton cur
termination_by σ.card - cur.1
decreasing_by exact tPrimeAux_dec (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2.1

private lemma tPrimeAux_getLast?_maximal {n : ℕ} (σ : Finset (Fin n)) (cur : Fin σ.card) :
    ∀ l ∈ (tPrimeAux σ cur).getLast?,
      ∀ t ∈ gapIndices σ, oneIdx σ l < t.1 + 1 → σ.card ≤ oneIdx σ t := by
  rw [tPrimeAux.eq_1]; split_ifs with hS
  · have ih := tPrimeAux_getLast?_maximal σ (Finset.min' _ hS)
    cases h : tPrimeAux σ (Finset.min' _ hS) with
    | nil => exact absurd h (tPrimeAux_ne_nil σ _)
    | cons _ _ => rwa [h] at ih
  · intro l hl t ht hlt
    rw [List.getLast?_singleton, Option.mem_some_iff] at hl; subst hl
    by_contra! hnot; exact hS ⟨t, Finset.mem_filter.mpr ⟨ht, hlt, hnot⟩⟩
termination_by σ.card - cur.1
decreasing_by exact tPrimeAux_dec (Finset.mem_filter.mp (Finset.min'_mem _ hS)).2.1

/-- Construction `cons: definition of T'(m)` (`sfBorel.tex:196-204`):
the subsequence `(t_{k_r}, ..., t_{k_1})` of `T(m)` in increasing order, starting from `t_k` while
`i_t ≤ s - 1` (empty if `σ = ∅` or `s ≤ i_{t_k}`). -/
def tPrimeList {n : ℕ} (σ : Finset (Fin n)) : List (Fin σ.card) :=
  if hs : σ.Nonempty then
    if _htk : oneIdx σ (minGap σ hs) < σ.card then tPrimeAux σ (minGap σ hs) else []
  else []

private lemma tPrimeList_eq_aux {n : ℕ} {σ : Finset (Fin n)} (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    tPrimeList σ = tPrimeAux σ (minGap σ hs) := by
  rw [tPrimeList, dite_eq_left hs, dite_eq_left htk]

/-- When `σ = ∅`, `tPrimeList σ = []`. -/
theorem tPrimeList_eq_nil_of_empty {n : ℕ} (σ : Finset (Fin n)) (h : σ = ∅) :
    tPrimeList σ = [] := by subst h; simp [tPrimeList]
/-- When `σ.card ≤ oneIdx σ (minGap σ hs)`, `tPrimeList σ = []`. -/
theorem tPrimeList_eq_nil_of_card_le {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (hle : σ.card ≤ oneIdx σ (minGap σ hs)) : tPrimeList σ = [] := by
  rw [tPrimeList, dite_eq_left hs, dite_eq_right (not_lt.mpr hle)]
/-- When `σ.Nonempty` and `oneIdx σ (minGap σ hs) < σ.card`, `tPrimeList σ` is nonempty. -/
theorem tPrimeList_nonempty {n : ℕ} {σ : Finset (Fin n)} (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) : tPrimeList σ ≠ [] := by
  rw [tPrimeList_eq_aux hs htk]; exact tPrimeAux_ne_nil σ (minGap σ hs)
/-- The first element of `tPrimeList σ` is `t_k = minGap σ hs`. -/
theorem tPrimeList_head {n : ℕ} {σ : Finset (Fin n)} (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    (tPrimeList σ).head (tPrimeList_nonempty hs htk) = minGap σ hs := by
  rw [List.head_eq_iff_head?_eq_some, tPrimeList_eq_aux hs htk,
    ← List.head_eq_iff_head?_eq_some (tPrimeAux_ne_nil σ _)]
  exact tPrimeAux_head σ (minGap σ hs)

private lemma mem_tPrimeList_props {n : ℕ} (σ : Finset (Fin n)) {t : Fin σ.card}
    (ht : t ∈ tPrimeList σ) : IsGapIndex σ t ∧ oneIdx σ t < σ.card := by
  by_cases hs : σ.Nonempty
  · by_cases htk : oneIdx σ (minGap σ hs) < σ.card
    · rw [tPrimeList_eq_aux hs htk] at ht
      exact mem_tPrimeAux_props σ (minGap σ hs)
        ((mem_gapIndices_iff σ _).mp (minGap_mem_gapIndices σ hs)) htk t ht
    · rw [tPrimeList_eq_nil_of_card_le σ hs (not_lt.mp htk)] at ht; simp at ht
  · rw [tPrimeList_eq_nil_of_empty σ (Finset.not_nonempty_iff_eq_empty.mp hs)] at ht; simp at ht

/-- Every element of `tPrimeList σ` is a gap index of `σ`. -/
theorem mem_tPrimeList_isGapIndex {n : ℕ} (σ : Finset (Fin n)) {t : Fin σ.card}
    (ht : t ∈ tPrimeList σ) : IsGapIndex σ t := (mem_tPrimeList_props σ ht).1
/-- Every element `t ∈ tPrimeList σ` satisfies `oneIdx σ t < σ.card` (i.e. `i_t ≤ s - 1`). -/
theorem mem_tPrimeList_oneIdx_lt {n : ℕ} (σ : Finset (Fin n)) {t : Fin σ.card}
    (ht : t ∈ tPrimeList σ) : oneIdx σ t < σ.card := (mem_tPrimeList_props σ ht).2
/-- Consecutive pairs `(a, b)` in `tPrimeList σ` satisfy `oneIdx σ a < b.1 + 1` with `b` minimal
in `gapIndices σ` satisfying `oneIdx σ a < b.1 + 1` and `oneIdx σ b ≤ σ.card - 1`. -/
theorem tPrimeList_chain {n : ℕ} (σ : Finset (Fin n)) :
    (tPrimeList σ).IsChain fun a b ↦
      oneIdx σ a < b.1 + 1 ∧ b ∈ gapIndices σ ∧ oneIdx σ b ≤ σ.card - 1 ∧
        ∀ t ∈ gapIndices σ, oneIdx σ a < t.1 + 1 → oneIdx σ t ≤ σ.card - 1 → b ≤ t := by
  by_cases hs : σ.Nonempty
  · by_cases htk : oneIdx σ (minGap σ hs) < σ.card
    · rw [tPrimeList_eq_aux hs htk]; exact tPrimeAux_chain σ (minGap σ hs)
    · rw [tPrimeList_eq_nil_of_card_le σ hs (not_lt.mp htk)]; exact List.IsChain.nil
  · rw [tPrimeList_eq_nil_of_empty σ (Finset.not_nonempty_iff_eq_empty.mp hs)]
    exact List.IsChain.nil
/-- `tPrimeList σ` is strictly increasing. -/
theorem tPrimeList_pairwise_lt {n : ℕ} (σ : Finset (Fin n)) :
    (tPrimeList σ).Pairwise (· < ·) := by
  rw [← List.isChain_iff_pairwise]
  exact (tPrimeList_chain σ).imp fun {a b} hab ↦ by
    have ha := pos_le_oneIdx σ a; exact Fin.lt_def.mpr (by omega)
/-- The last element `t_{k_1}` of `tPrimeList σ` when `σ.Nonempty` and `i_{t_k} < s`. -/
def tPrimeLast {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) : Fin σ.card :=
  (tPrimeList σ).getLast (tPrimeList_nonempty hs htk)
/-- Definitional unfolding of `tPrimeLast`. -/
lemma tPrimeLast_def {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    tPrimeLast σ hs htk = (tPrimeList σ).getLast (tPrimeList_nonempty hs htk) := by rfl
/-- `tPrimeLast σ hs htk` belongs to `tPrimeList σ`. -/
theorem tPrimeLast_mem_tPrimeList {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) : tPrimeLast σ hs htk ∈ tPrimeList σ := by
  rw [tPrimeLast_def]; exact List.getLast_mem (tPrimeList_nonempty hs htk)
/-- `tPrimeLast σ hs htk` is a gap index of `σ`. -/
theorem tPrimeLast_isGapIndex {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) : IsGapIndex σ (tPrimeLast σ hs htk) :=
  mem_tPrimeList_isGapIndex σ (tPrimeLast_mem_tPrimeList σ hs htk)
/-- `oneIdx σ (tPrimeLast σ hs htk) < σ.card` (i.e. `i_{t_{k_1}} ≤ s - 1`). -/
theorem tPrimeLast_oneIdx_lt {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) : oneIdx σ (tPrimeLast σ hs htk) < σ.card :=
  mem_tPrimeList_oneIdx_lt σ (tPrimeLast_mem_tPrimeList σ hs htk)
/-- Maximality of `tPrimeLast` (`t_{k_1}`): every `t ∈ gapIndices σ` with
`oneIdx σ (tPrimeLast σ hs htk) < t.1 + 1` satisfies `σ.card ≤ oneIdx σ t`. -/
theorem tPrimeLast_maximal {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    ∀ t ∈ gapIndices σ, oneIdx σ (tPrimeLast σ hs htk) < t.1 + 1 → σ.card ≤ oneIdx σ t := by
  have hlast_mem : tPrimeLast σ hs htk ∈ (tPrimeAux σ (minGap σ hs)).getLast? := by
    rw [tPrimeLast_def, List.getLast?_eq_some_getLast (tPrimeAux_ne_nil σ _)]
    simp [tPrimeList_eq_aux hs htk]
  exact tPrimeAux_getLast?_maximal σ (minGap σ hs) (tPrimeLast σ hs htk) hlast_mem
/-- Nonemptiness of `{t ∈ gapIndices σ | i_{t_{k_1}} + 1 ≤ t}`. -/
lemma cutoffCandidates_nonempty {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    ((gapIndices σ).filter fun t ↦ oneIdx σ (tPrimeLast σ hs htk) + 1 ≤ t.1 + 1).Nonempty := by
  refine ⟨maxGap σ hs, Finset.mem_filter.mpr ⟨maxGap_mem_gapIndices σ hs, ?_⟩⟩
  have hlt := tPrimeLast_oneIdx_lt σ hs htk; rw [maxGap_val]; have := hs.card_pos; omega
/-- Remark `remk: existence of l ...` (`sfBorel.tex:206-210`): cutoff gap index `t_l`. -/
def cutoffGapIndex {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) : Fin σ.card :=
  ((gapIndices σ).filter fun t ↦ oneIdx σ (tPrimeLast σ hs htk) + 1 ≤ t.1 + 1).min'
    (cutoffCandidates_nonempty σ hs htk)
/-- Definitional unfolding of `cutoffGapIndex`. -/
lemma cutoffGapIndex_def {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    cutoffGapIndex σ hs htk =
      ((gapIndices σ).filter fun t ↦ oneIdx σ (tPrimeLast σ hs htk) + 1 ≤ t.1 + 1).min'
        (cutoffCandidates_nonempty σ hs htk) := by rfl
/-- Specification of `t_l = cutoffGapIndex σ hs htk` (`sfBorel.tex:206-210`). -/
theorem cutoffGapIndex_spec {n : ℕ} (σ : Finset (Fin n)) (hs : σ.Nonempty)
    (htk : oneIdx σ (minGap σ hs) < σ.card) :
    let t_l := cutoffGapIndex σ hs htk
    IsGapIndex σ t_l ∧ oneIdx σ (tPrimeLast σ hs htk) + 1 ≤ t_l.1 + 1 ∧
      σ.card ≤ oneIdx σ t_l ∧
      ∀ t ∈ gapIndices σ, t < t_l → t.1 + 1 ≤ oneIdx σ (tPrimeLast σ hs htk) := by
  intro t_l
  have hmem : t_l ∈ (gapIndices σ).filter fun t ↦
      oneIdx σ (tPrimeLast σ hs htk) + 1 ≤ t.1 + 1 := by
    change cutoffGapIndex σ hs htk ∈ _
    rw [cutoffGapIndex_def]; exact Finset.min'_mem _ (cutoffCandidates_nonempty σ hs htk)
  rw [Finset.mem_filter] at hmem
  refine ⟨(mem_gapIndices_iff σ t_l).mp hmem.1, hmem.2,
    tPrimeLast_maximal σ hs htk t_l hmem.1 (by omega), fun t ht hlt ↦ ?_⟩
  by_contra! hge
  have hmin : cutoffGapIndex σ hs htk ≤ t := by
    rw [cutoffGapIndex_def]; exact Finset.min'_le _ t (Finset.mem_filter.mpr ⟨ht, by omega⟩)
  exact hlt.not_ge hmin

end TPrimeConstruction

/-! ### 5. Reusable minimal-prime verification and Borel-move counting -/

section CountingAndMinPrimes

private lemma tailInterval_card_eq_of_no_gap_between {n : ℕ} (σ : Finset (Fin n))
    {q r : Fin σ.card} (hqr : q ≤ r) (hr : r ∈ gapIndices σ) :
    ∃ q' ∈ gapIndices σ, q ≤ q' ∧ q' ≤ r ∧
      (tailInterval σ q).card = (tailInterval σ q').card := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, r.1 - q.1 = d := ⟨_, rfl⟩
  induction d generalizing q with
  | zero =>
    obtain rfl : q = r := Fin.ext (by have : q.1 ≤ r.1 := hqr; omega)
    exact ⟨q, hr, le_rfl, le_rfl, rfl⟩
  | succ d ih =>
    by_cases hqg : q ∈ gapIndices σ
    · exact ⟨q, hqg, le_rfl, hqr, rfl⟩
    · have hq_lt : q.1 < r.1 := by have : q.1 ≤ r.1 := hqr; omega
      have hq1 : q.1 + 1 < σ.card := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hq_lt) r.2
      let q1 : Fin σ.card := ⟨q.1 + 1, hq1⟩
      obtain ⟨q', hq'g, hq1q', hq'r, hcard⟩ :=
        ih (Fin.le_def.mpr hq_lt : q1 ≤ r) (by simp [q1]; omega)
      have hsucc_eq : (σ.orderEmbOfFin rfl q1).1 = (σ.orderEmbOfFin rfl q).1 + 1 :=
        orderEmb_succ_eq_of_not_isGapIndex σ (fun h ↦ hqg ((mem_gapIndices_iff σ q).mpr h)) hq1
      have hcard_qq1 : (tailInterval σ q).card = (tailInterval σ q1).card := by
        rw [card_tailInterval, card_tailInterval]
        have h1 := pos_le_oneIdx σ q; have h2 := pos_le_oneIdx σ q1; rw [oneIdx_def] at h1 h2
        change (σ.orderEmbOfFin rfl q).1 - q.1 + 1 = (σ.orderEmbOfFin rfl q1).1 - (q.1 + 1) + 1
        rw [hsucc_eq]; omega
      exact ⟨q', hq'g, (Fin.le_def.mpr (Nat.le_succ q.1)).trans hq1q', hq'r,
        hcard_qq1.trans hcard⟩

/-- Reusable minimal-prime verification: if `C` is a Borel move of `tailInterval σ r` (`r` a gap
index) and `C` intersects every earlier gap interval `{1, ..., i_q}` in fewer than
`(tailInterval σ q).card` variables, then `C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)`. -/
theorem mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_of_lt_card {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) {r : Fin σ.card} (hr : IsGapIndex σ r) {C : Finset (Fin n)}
    (hmove : IsSquarefreeBorelMove C (tailInterval σ r))
    (hlt : ∀ q ∈ gapIndices σ, q < r →
      (C ∩ Finset.Iic (σ.orderEmbOfFin rfl q)).card < (tailInterval σ q).card) :
    C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) := by
  rw [mem_minimalPrimeFinsets_iff, mem_minimalPrimes_sfPrincipalBorelIdeal_iff]
  refine ⟨C, rfl, ⟨r, C, hmove, Finset.Subset.rfl⟩, ?_⟩
  rintro D ⟨q, τ, hτ_move, hτD⟩ hDC
  have hτC : τ ⊆ C := hτD.trans hDC
  rcases lt_trichotomy q r with hqr | rfl | hrq
  · obtain ⟨q', hq'g, hqq', hq'r, hcard_eq⟩ :=
      tailInterval_card_eq_of_no_gap_between σ hqr.le ((mem_gapIndices_iff σ r).mpr hr)
    rcases lt_or_eq_of_le hq'r with hq'r_lt | rfl
    · have hτ_le : ∀ x ∈ τ, x ≤ σ.orderEmbOfFin rfl q' := fun x hx ↦
        (((isSquarefreeBorelMove_Icc_iff (cast_le_orderEmb σ q) τ).mp
          (tailInterval_def σ q ▸ hτ_move)).2 x hx).trans ((σ.orderEmbOfFin rfl).monotone hqq')
      have hcard_le : (tailInterval σ q').card ≤
          (C ∩ Finset.Iic (σ.orderEmbOfFin rfl q')).card := by
        rw [← hcard_eq, ← hτ_move.card_eq]
        exact Finset.card_le_card
          (Finset.subset_inter hτC fun x hx ↦ Finset.mem_Iic.mpr (hτ_le x hx))
      exact absurd hcard_le (not_le_of_gt (hlt q' hq'g hq'r_lt))
    · exact (Finset.eq_of_subset_of_card_le hτC
        (by rw [hτ_move.card_eq, hcard_eq, hmove.card_eq])) ▸ hτD
  · exact (Finset.eq_of_subset_of_card_le hτC (by rw [hτ_move.card_eq, hmove.card_eq])) ▸ hτD
  · exfalso; have hcard_lt := gapIndex_tailCard_strictMono σ hr hrq
    have hcard_le : (tailInterval σ q).card ≤ (tailInterval σ r).card := by
      rw [← hτ_move.card_eq, ← hmove.card_eq]; exact Finset.card_le_card hτC
    omega

/-- Any `e` in a squarefree Borel move `τ` of `tailInterval σ r` satisfies
`e ≤ σ.orderEmbOfFin rfl r`. -/
theorem mem_borelMove_tailInterval_le {n : ℕ} {σ : Finset (Fin n)} {r : Fin σ.card}
    {τ : Finset (Fin n)} (hmove : IsSquarefreeBorelMove τ (tailInterval σ r)) {e : Fin n}
    (he : e ∈ τ) : e ≤ σ.orderEmbOfFin rfl r := by
  rw [tailInterval_def, isSquarefreeBorelMove_Icc_iff (cast_le_orderEmb σ r)] at hmove
  exact hmove.2 e he

/-- Bridge identifying `Finset.Iio ⟨oneIdx σ a, h⟩` with `Finset.Iic (σ.orderEmbOfFin rfl a)`. -/
theorem Iio_oneIdx_eq_Iic {n : ℕ} (σ : Finset (Fin n)) (a : Fin σ.card) (h : oneIdx σ a < n) :
    Finset.Iio (⟨oneIdx σ a, h⟩ : Fin n) = Finset.Iic (σ.orderEmbOfFin rfl a) := by
  ext x; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, oneIdx_def]; omega

private lemma card_filter_borelMove_tailInterval_base {n : ℕ} (σ : Finset (Fin n))
    (r : Fin σ.card) {c : Fin n} {S : Finset (Fin n)}
    (hSb : ∀ x ∈ S, x ≤ σ.orderEmbOfFin rfl r) (hST : Disjoint S (Finset.Iio c))
    (hcb : c ≤ σ.orderEmbOfFin rfl r) (hScard : S.card ≤ (tailInterval σ r).card) :
    (Finset.univ.filter fun τ : Finset (Fin n) ↦
        IsSquarefreeBorelMove τ (tailInterval σ r) ∧ Disjoint (Finset.Iio c) τ ∧ S ⊆ τ).card =
      Nat.choose ((σ.orderEmbOfFin rfl r).1 + 1 - S.card - c.1)
        ((σ.orderEmbOfFin rfl r).1 - r.1 + 1 - S.card) := by
  rw [card_tailInterval] at hScard
  have hcount := card_filter_isSquarefreeBorelMove_Icc_subset_disjoint
    (cast_le_orderEmb σ r) hSb hST hScard
  have hfilt_eq :
      (Finset.univ.filter fun τ : Finset (Fin n) ↦
          IsSquarefreeBorelMove τ (tailInterval σ r) ∧ Disjoint (Finset.Iio c) τ ∧ S ⊆ τ) =
        (Finset.univ.filter fun τ : Finset (Fin n) ↦
          IsSquarefreeBorelMove τ (Finset.Icc
            ⟨r.1, r.2.trans_le (σ.card_le_univ.trans_eq (Fintype.card_fin n))⟩
            (σ.orderEmbOfFin rfl r)) ∧ S ⊆ τ ∧ Disjoint (Finset.Iio c) τ) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [tailInterval_def]; tauto
  rw [hfilt_eq, hcount, Finset.filter_true_of_mem fun x hx ↦
    (Finset.mem_Iio.mp hx).le.trans hcb, Fin.card_Iio]

/-- Counting Borel moves `τ` of `tailInterval σ r` disjoint from `Finset.Iio c` and containing
`Finset.Ioc d (σ.orderEmbOfFin rfl r)`. -/
theorem card_filter_borelMove_tailInterval {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card)
    {c d : Fin n} (hcd : c ≤ d) (hdb : d ≤ σ.orderEmbOfFin rfl r) (hrd : r.1 ≤ d.1 + 1) :
    (Finset.univ.filter fun τ : Finset (Fin n) ↦
        IsSquarefreeBorelMove τ (tailInterval σ r) ∧
          Disjoint (Finset.Iio c) τ ∧ Finset.Ioc d (σ.orderEmbOfFin rfl r) ⊆ τ).card =
      Nat.choose (d.1 + 1 - c.1) (d.1 + 1 - r.1) := by
  let b := σ.orderEmbOfFin rfl r
  have hST : Disjoint (Finset.Ioc d b) (Finset.Iio c) := Finset.disjoint_left.mpr fun x hxS hxT ↦
    ((Finset.mem_Iio.mp hxT).trans_le hcd).not_gt (Finset.mem_Ioc.mp hxS).1
  have hdb' : d.1 ≤ b.1 := hdb; have hcd' : c.1 ≤ d.1 := hcd
  have hr_le : r.1 ≤ b.1 := Nat.lt_succ_iff.mp (pos_le_oneIdx σ r)
  have h := card_filter_borelMove_tailInterval_base σ r (fun _ hx ↦ (Finset.mem_Ioc.mp hx).2)
    hST (hcd.trans hdb) (by rw [Fin.card_Ioc, card_tailInterval]; omega)
  rw [Fin.card_Ioc] at h; rw [h]; congr 1 <;> omega
/-- Counting Borel moves `τ` of `tailInterval σ r` disjoint from `Finset.Iio c`, containing
`Finset.Ioc d (σ.orderEmbOfFin rfl r)`, and containing a fixed `e : Fin n` (`c ≤ e ≤ d`). -/
theorem card_filter_borelMove_tailInterval_mem {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card)
    {c d e : Fin n} (hce : c ≤ e) (hed : e ≤ d) (hdb : d ≤ σ.orderEmbOfFin rfl r)
    (hrd : r.1 ≤ d.1) :
    (Finset.univ.filter fun τ : Finset (Fin n) ↦
        IsSquarefreeBorelMove τ (tailInterval σ r) ∧ Disjoint (Finset.Iio c) τ ∧
          Finset.Ioc d (σ.orderEmbOfFin rfl r) ⊆ τ ∧ e ∈ τ).card =
      Nat.choose (d.1 - c.1) (d.1 - r.1) := by
  let b := σ.orderEmbOfFin rfl r; let S := insert e (Finset.Ioc d b)
  have he_not : e ∉ Finset.Ioc d b := fun hm ↦ hed.not_gt (Finset.mem_Ioc.mp hm).1
  have hS_card : S.card = b.1 - d.1 + 1 := by
    rw [Finset.card_insert_of_notMem he_not, Fin.card_Ioc]
  have hSb : ∀ x ∈ S, x ≤ b := fun x hx ↦
    (Finset.mem_insert.mp hx).elim (· ▸ hed.trans hdb) (fun h ↦ (Finset.mem_Ioc.mp h).2)
  have hST : Disjoint S (Finset.Iio c) := Finset.disjoint_left.mpr fun x hxS hxT ↦
    (Finset.mem_insert.mp hxS).elim (fun h ↦ (h ▸ Finset.mem_Iio.mp hxT).not_ge hce)
      (fun h ↦ ((Finset.mem_Iio.mp hxT).trans_le (hce.trans hed)).not_gt (Finset.mem_Ioc.mp h).1)
  have hdb' : d.1 ≤ b.1 := hdb; have hcd' : c.1 ≤ d.1 := hce.trans hed
  have h := card_filter_borelMove_tailInterval_base σ r hSb hST (hce.trans (hed.trans hdb))
    (by rw [hS_card, card_tailInterval]; omega)
  have hfilt_eq :
      (Finset.univ.filter fun τ : Finset (Fin n) ↦
          IsSquarefreeBorelMove τ (tailInterval σ r) ∧ Disjoint (Finset.Iio c) τ ∧
            Finset.Ioc d (σ.orderEmbOfFin rfl r) ⊆ τ ∧ e ∈ τ) =
        (Finset.univ.filter fun τ : Finset (Fin n) ↦
          IsSquarefreeBorelMove τ (tailInterval σ r) ∧ Disjoint (Finset.Iio c) τ ∧ S ⊆ τ) := by
    ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.insert_subset_iff]
    tauto
  rw [hfilt_eq, h, hS_card]; congr 1 <;> omega
/-- When `d.1 < r.1` (with `e ≤ d ≤ σ.orderEmbOfFin rfl r`), no Borel move of `tailInterval σ r`
can contain both `Finset.Ioc d (σ.orderEmbOfFin rfl r)` and `e`. -/
theorem card_filter_borelMove_tailInterval_mem_eq_zero_of_lt {n : ℕ} (σ : Finset (Fin n))
    (r : Fin σ.card) {c d e : Fin n} (hed : e ≤ d) (hdb : d ≤ σ.orderEmbOfFin rfl r)
    (hdr : d.1 < r.1) :
    (Finset.univ.filter fun τ : Finset (Fin n) ↦
        IsSquarefreeBorelMove τ (tailInterval σ r) ∧ Disjoint (Finset.Iio c) τ ∧
          Finset.Ioc d (σ.orderEmbOfFin rfl r) ⊆ τ ∧ e ∈ τ).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ ⟨hmove, _, hIoc, heτ⟩
  have he_not : e ∉ Finset.Ioc d (σ.orderEmbOfFin rfl r) :=
    fun hm ↦ hed.not_gt (Finset.mem_Ioc.mp hm).1
  have hcard_le := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨heτ, hIoc⟩)
  rw [Finset.card_insert_of_notMem he_not, Fin.card_Ioc, hmove.card_eq, card_tailInterval]
    at hcard_le
  have hdb' : d.1 ≤ (σ.orderEmbOfFin rfl r).1 := hdb
  have hr_le : r.1 ≤ (σ.orderEmbOfFin rfl r).1 := Nat.lt_succ_iff.mp (pos_le_oneIdx σ r)
  omega
/-- Counting Borel moves of `tailInterval σ r` disjoint from `Finset.Iio c`. -/
theorem card_filter_borelMove_tailInterval_disjoint {n : ℕ} (σ : Finset (Fin n))
    (r : Fin σ.card) {c : Fin n} (hcb : c ≤ σ.orderEmbOfFin rfl r) :
    (Finset.univ.filter fun τ : Finset (Fin n) ↦
        IsSquarefreeBorelMove τ (tailInterval σ r) ∧ Disjoint (Finset.Iio c) τ).card =
      Nat.choose ((σ.orderEmbOfFin rfl r).1 + 1 - c.1)
        ((σ.orderEmbOfFin rfl r).1 + 1 - r.1) := by
  simpa [Finset.Ioc_self] using card_filter_borelMove_tailInterval σ r hcb le_rfl
    ((Nat.lt_succ_iff.mp (pos_le_oneIdx σ r)).trans (Nat.le_succ _))
/-- Counting Borel moves of `tailInterval σ r` disjoint from `Finset.Iio c` containing `e`. -/
theorem card_filter_borelMove_tailInterval_disjoint_mem {n : ℕ} (σ : Finset (Fin n))
    (r : Fin σ.card) {c e : Fin n} (hce : c ≤ e) (heb : e ≤ σ.orderEmbOfFin rfl r) :
    (Finset.univ.filter fun τ : Finset (Fin n) ↦
        IsSquarefreeBorelMove τ (tailInterval σ r) ∧ Disjoint (Finset.Iio c) τ ∧ e ∈ τ).card =
      Nat.choose ((σ.orderEmbOfFin rfl r).1 - c.1) ((σ.orderEmbOfFin rfl r).1 - r.1) := by
  simpa [Finset.Ioc_self] using card_filter_borelMove_tailInterval_mem σ r hce heb le_rfl
    (Nat.lt_succ_iff.mp (pos_le_oneIdx σ r))

private lemma div_eq_div_of_nat_mul {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : a * d = c * b) : (a : ℝ) / b = (c : ℝ) / d := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr : (a : ℝ) * d = (c : ℝ) * b := by exact_mod_cast h
  rw [div_eq_div_iff hb' hd']; linarith
/-- Real binomial ratio: `(n.choose k : ℝ) / ((n - 1).choose (k - 1) : ℝ) = n / k`
for `1 ≤ k ≤ n`. -/
theorem choose_div_choose_pred_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (n.choose k : ℝ) / ((n - 1).choose (k - 1) : ℝ) = (n : ℝ) / k := by
  have hnat := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel (hk.trans hkn), Nat.sub_add_cancel hk] at hnat
  exact div_eq_div_of_nat_mul (Nat.choose_pos (by omega)) (by omega) hnat.symm
/-- Real binomial ratio: `((n - 1).choose (k - 1) : ℝ) / (n.choose k : ℝ) = k / n`
for `1 ≤ k ≤ n`. -/
theorem choose_pred_div_choose_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n - 1).choose (k - 1) : ℝ) / (n.choose k : ℝ) = (k : ℝ) / n := by
  rw [← inv_div (n.choose k : ℝ) ((n - 1).choose (k - 1) : ℝ),
    choose_div_choose_pred_eq hk hkn, inv_div]
/-- Real binomial ratio: `((n - 1).choose k : ℝ) / (n.choose k : ℝ) = (n - k) / n`
for `0 < n` and `k ≤ n`. -/
theorem choose_sub_one_div_choose_eq {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    ((n - 1).choose k : ℝ) / (n.choose k : ℝ) = ((n : ℝ) - k) / n := by
  have hnat := Nat.choose_mul_succ_eq (n - 1) k
  rw [Nat.sub_add_cancel hn] at hnat; rw [← Nat.cast_sub hkn]
  exact div_eq_div_of_nat_mul (Nat.choose_pos hkn) hn (hnat.trans (mul_comm _ _))
/-- Real binomial ratio: `(n.choose k : ℝ) / ((n - 1).choose k : ℝ) = n / (n - k)` for `k < n`. -/
theorem choose_div_choose_sub_one_eq {n k : ℕ} (hkn : k < n) :
    (n.choose k : ℝ) / ((n - 1).choose k : ℝ) = (n : ℝ) / ((n : ℝ) - k) := by
  rw [← inv_div ((n - 1).choose k : ℝ) (n.choose k : ℝ),
    choose_sub_one_div_choose_eq (by omega) hkn.le, inv_div]

end CountingAndMinPrimes

end Papers.arxiv_2609_32524
end
