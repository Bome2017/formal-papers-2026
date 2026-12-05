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

public import Papers.arxiv_2603_20535.LehmerParking
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

/-!
# Catalan Outcomes of Weakly Decreasing Lehmer Parking Functions

Formalization of Section 4 of Melissa Beerbower, Jennifer Elder,
Pamela E. Harris, Ilana Lavene, Lucy Martinez, Adam Martinson, and Molly Oldham,
*Lehmer Parking Functions and Their Outcomes* (`arXiv:2603.20535v1`,
`Final_Article_August_2025.tex`).

We develop the theory of weakly decreasing (antitone) Lehmer parking functions on `Fin n → Fin n`
(zero-indexed: `x i ≤ i.rev` corresponds to 1-indexed `a_i ≤ n - i + 1`, and `Antitone x`
corresponds to `a_i ≥ a_{i+1}`), connect them directly to `IsLehmerParkingFunction`,
`lehmerParkingFunctions`, and `lehmerOutcomes` from `Papers.arxiv_2603_20535.LehmerParking`,
identify them with `Combinatorics.antitoneParkingFunctions n` and `catalan n`, prove that their
parking outcomes (`Combinatorics.parkingOrder`) avoid the pattern `132` and that the outcome map
is injective, establish the resulting Catalan bijection with `132`-avoiding permutations for all
`n : ℕ` (in particular `n ≥ 1`), contrast this with monotone parking functions whose outcome is
always the identity permutation, and verify concrete `n = 3` witnesses.

## Main declarations

All declarations below lie in `namespace Papers.arxiv_2603_20535`:

* `Papers.arxiv_2603_20535.IsAntitoneLehmerParkingFunction`,
  `Papers.arxiv_2603_20535.isAntitoneLehmerParkingFunction_def`,
  `Papers.arxiv_2603_20535.isAntitoneLehmerParkingFunction_iff`,
  `Papers.arxiv_2603_20535.instDecidableIsAntitoneLehmerParkingFunction`,
  `Papers.arxiv_2603_20535.IsAntitoneLehmerParkingFunction.le_rev`,
  `Papers.arxiv_2603_20535.IsAntitoneLehmerParkingFunction.antitone`,
  `Papers.arxiv_2603_20535.IsAntitoneLehmerParkingFunction.isLehmerParkingFunction`,
  `Papers.arxiv_2603_20535.IsAntitoneLehmerParkingFunction.isParkingFunction`,
  `isAntitoneLehmerParkingFunction_iff_isLehmerParkingFunction_and_antitone`,
  `Papers.arxiv_2603_20535.isAntitoneLehmerParkingFunction_iff_isParkingFunction_and_antitone`,
  `Papers.arxiv_2603_20535.isAntitoneLehmerParkingFunction_succ_iff`:
  the predicate for weakly decreasing Lehmer parking functions, its bridges to
  `IsLehmerParkingFunction` and `Combinatorics.IsParkingFunction`, and its characterizations.
* `Papers.arxiv_2603_20535.antitoneLehmerParkingFunctions`,
  `Papers.arxiv_2603_20535.antitoneLehmerParkingFunctions_def`,
  `Papers.arxiv_2603_20535.mem_antitoneLehmerParkingFunctions`,
  `Papers.arxiv_2603_20535.antitoneLehmerParkingFunctions_subset_lehmerParkingFunctions`,
  `Papers.arxiv_2603_20535.antitoneLehmerParkingFunctions_eq_antitoneParkingFunctions`,
  `Papers.arxiv_2603_20535.card_antitoneLehmerParkingFunctions`,
  `Papers.arxiv_2603_20535.card_antitoneLehmerParkingFunctions_eq_card_avoids132`:
  the finset of weakly decreasing Lehmer parking functions, its inclusion in
  `lehmerParkingFunctions n`, its equality with `Combinatorics.antitoneParkingFunctions n`, and
  its Catalan cardinality `catalan n`.
* `Papers.arxiv_2603_20535.avoidsPattern_perm132_of_isParkingFunction_of_antitone`,
  `Papers.arxiv_2603_20535.avoidsPattern_perm132_of_antitone_parkingOrder`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomes`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomes_def`,
  `Papers.arxiv_2603_20535.mem_antitoneLehmerOutcomes`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomes_subset_lehmerOutcomes`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomes_subset_avoids132`:
  every outcome of an antitone (in particular, weakly decreasing Lehmer) parking function lies in
  `lehmerOutcomes n` and avoids the pattern `132`.
* `Papers.arxiv_2603_20535.eq_of_isParkingFunction_of_antitone_parkingOrder_eq`,
  `Papers.arxiv_2603_20535.eq_of_antitone_parkingOrder_eq`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomeMap`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomeMap_def`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomeMap_coe`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomeMap_injective`:
  injectivity of `Combinatorics.parkingOrder` on antitone parking functions and on weakly
  decreasing Lehmer parking functions.
* `Papers.arxiv_2603_20535.antitoneLehmerEquivAvoids132`,
  `Papers.arxiv_2603_20535.antitoneLehmerEquivAvoids132_apply`,
  `Papers.arxiv_2603_20535.parkingOrder_antitoneLehmerEquivAvoids132_symm`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomes_eq_avoids132`,
  `Papers.arxiv_2603_20535.mem_antitoneLehmerOutcomes_iff_avoids132`,
  `Papers.arxiv_2603_20535.existsUnique_antitoneLehmerParkingFunction_of_avoids132`,
  `Papers.arxiv_2603_20535.card_antitoneLehmerOutcomes`:
  explicit bijection and exact finset equality between outcomes of weakly decreasing Lehmer
  parking functions and `132`-avoiding permutations.
* `Papers.arxiv_2603_20535.parkingOrder_eq_one_of_monotone`,
  `Papers.arxiv_2603_20535.eq_zero_of_le_rev_of_monotone`,
  `Papers.arxiv_2603_20535.antitoneLehmerParkingFunctions_three_eq`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomes_three_witness`,
  `Papers.arxiv_2603_20535.perm132_notMem_antitoneLehmerOutcomes_three`:
  contrast with monotone parking functions and explicit `n = 3` witnesses.

## Source correspondence

Anchored to Section 4 (lines 812–862) of `Final_Article_August_2025.tex`:
* Definition of $\mathrm{LPF}_n^\downarrow$ (lines 819–820):
  `Papers.arxiv_2603_20535.IsAntitoneLehmerParkingFunction`,
  `Papers.arxiv_2603_20535.isAntitoneLehmerParkingFunction_succ_iff`,
  `Papers.arxiv_2603_20535.antitoneLehmerParkingFunctions`,
  `Papers.arxiv_2603_20535.antitoneLehmerParkingFunctions_subset_lehmerParkingFunctions`.
* Catalan cardinality and $\mathrm{LPF}_n^\downarrow = \mathrm{PF}_n^\downarrow$ (lines 826–830):
  `Papers.arxiv_2603_20535.antitoneLehmerParkingFunctions_eq_antitoneParkingFunctions`,
  `Papers.arxiv_2603_20535.card_antitoneLehmerParkingFunctions`,
  `Papers.arxiv_2603_20535.card_antitoneLehmerParkingFunctions_eq_card_avoids132`.
* Proposition 4.1 (line 834; generalized to all `n : ℕ`):
  `Papers.arxiv_2603_20535.avoidsPattern_perm132_of_antitone_parkingOrder`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomes_subset_lehmerOutcomes`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomes_subset_avoids132`.
* Lemma 4.1 (line 845):
  `Papers.arxiv_2603_20535.eq_of_antitone_parkingOrder_eq`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomeMap_injective`.
* Theorem 4.2 (line 859; generalized to all `n : ℕ`):
  `Papers.arxiv_2603_20535.antitoneLehmerEquivAvoids132`,
  `Papers.arxiv_2603_20535.antitoneLehmerOutcomes_eq_avoids132`,
  `Papers.arxiv_2603_20535.existsUnique_antitoneLehmerParkingFunction_of_avoids132`.
-/

public section

namespace Papers.arxiv_2603_20535

/-! ### Weakly decreasing Lehmer parking functions -/

/-- A preference vector `x : Fin n → Fin n` is a *weakly decreasing Lehmer parking function* if it
satisfies the Lehmer upper bound `x i ≤ i.rev` for every `i : Fin n` and is weakly decreasing
(`Antitone x`). -/
@[expose]
def IsAntitoneLehmerParkingFunction {n : ℕ} (x : Fin n → Fin n) : Prop :=
  (∀ i : Fin n, x i ≤ i.rev) ∧ Antitone x

/-- Definitional unfolding of `IsAntitoneLehmerParkingFunction`. -/
theorem isAntitoneLehmerParkingFunction_def {n : ℕ} (x : Fin n → Fin n) :
    IsAntitoneLehmerParkingFunction x = ((∀ i : Fin n, x i ≤ i.rev) ∧ Antitone x) := by
  rfl

/-- Characterization of `IsAntitoneLehmerParkingFunction`. -/
theorem isAntitoneLehmerParkingFunction_iff {n : ℕ} {x : Fin n → Fin n} :
    IsAntitoneLehmerParkingFunction x ↔ (∀ i : Fin n, x i ≤ i.rev) ∧ Antitone x := by
  rfl

private theorem antitone_iff_forall_le_explicit {n : ℕ} (x : Fin n → Fin n) :
    Antitone x ↔ ∀ i j : Fin n, i ≤ j → x j ≤ x i :=
  ⟨fun h _ _ hij ↦ h hij, fun h _ _ hij ↦ h _ _ hij⟩

/-- Computable decidability instance for `IsAntitoneLehmerParkingFunction`. -/
instance instDecidableIsAntitoneLehmerParkingFunction {n : ℕ} (x : Fin n → Fin n) :
    Decidable (IsAntitoneLehmerParkingFunction x) :=
  decidable_of_iff
    ((∀ i : Fin n, x i ≤ i.rev) ∧ ∀ i j : Fin n, i ≤ j → x j ≤ x i)
    (by
      rw [isAntitoneLehmerParkingFunction_iff, antitone_iff_forall_le_explicit])

/-- Every weakly decreasing Lehmer parking function satisfies the Lehmer bound `x i ≤ i.rev`. -/
theorem IsAntitoneLehmerParkingFunction.le_rev {n : ℕ} {x : Fin n → Fin n}
    (hx : IsAntitoneLehmerParkingFunction x) (i : Fin n) : x i ≤ i.rev :=
  hx.1 i

/-- Every weakly decreasing Lehmer parking function is antitone. -/
theorem IsAntitoneLehmerParkingFunction.antitone {n : ℕ} {x : Fin n → Fin n}
    (hx : IsAntitoneLehmerParkingFunction x) : Antitone x :=
  hx.2

/-- Every weakly decreasing Lehmer parking function is a Lehmer parking function. -/
theorem IsAntitoneLehmerParkingFunction.isLehmerParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsAntitoneLehmerParkingFunction x) : IsLehmerParkingFunction x :=
  isLehmerParkingFunction_iff.mpr hx.le_rev

/-- Every weakly decreasing Lehmer parking function is a classical parking function. -/
theorem IsAntitoneLehmerParkingFunction.isParkingFunction {n : ℕ} {x : Fin n → Fin n}
    (hx : IsAntitoneLehmerParkingFunction x) : Combinatorics.IsParkingFunction x :=
  isParkingFunction_of_isLehmerParkingFunction hx.isLehmerParkingFunction

/-- Equivalence between weakly decreasing Lehmer parking functions and antitone
`IsLehmerParkingFunction` vectors. -/
theorem isAntitoneLehmerParkingFunction_iff_isLehmerParkingFunction_and_antitone {n : ℕ}
    {x : Fin n → Fin n} :
    IsAntitoneLehmerParkingFunction x ↔ IsLehmerParkingFunction x ∧ Antitone x :=
  ⟨fun hx ↦ ⟨hx.isLehmerParkingFunction, hx.antitone⟩,
   fun ⟨hx, ha⟩ ↦ isAntitoneLehmerParkingFunction_iff.mpr
     ⟨isLehmerParkingFunction_iff.mp hx, ha⟩⟩

/-- Equivalence between weakly decreasing Lehmer parking functions and weakly decreasing
classical parking functions. -/
theorem isAntitoneLehmerParkingFunction_iff_isParkingFunction_and_antitone {n : ℕ}
    {x : Fin n → Fin n} :
    IsAntitoneLehmerParkingFunction x ↔ Combinatorics.IsParkingFunction x ∧ Antitone x :=
  ⟨fun hx ↦ ⟨hx.isParkingFunction, hx.antitone⟩,
   fun ⟨hx, ha⟩ ↦ isAntitoneLehmerParkingFunction_iff.mpr
     ⟨(Combinatorics.isParkingFunction_iff_le_rev_of_antitone ha).mp hx, ha⟩⟩

/-- Adjacent-step characterization of `IsAntitoneLehmerParkingFunction` on `Fin (n + 1)`:
`x` is a weakly decreasing Lehmer parking function if and only if `x i ≤ i.rev` for all `i` and
`x i.succ ≤ x i.castSucc` for all `i : Fin n`. -/
theorem isAntitoneLehmerParkingFunction_succ_iff {n : ℕ} {x : Fin (n + 1) → Fin (n + 1)} :
    IsAntitoneLehmerParkingFunction x ↔
      (∀ i : Fin (n + 1), x i ≤ i.rev) ∧ ∀ i : Fin n, x i.succ ≤ x i.castSucc := by
  rw [isAntitoneLehmerParkingFunction_iff, Fin.antitone_iff_succ_le]

/-- The finset of weakly decreasing Lehmer parking functions of length `n`. -/
@[expose]
def antitoneLehmerParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter IsAntitoneLehmerParkingFunction

/-- Definitional unfolding of `antitoneLehmerParkingFunctions`. -/
theorem antitoneLehmerParkingFunctions_def (n : ℕ) :
    antitoneLehmerParkingFunctions n = Finset.univ.filter IsAntitoneLehmerParkingFunction := by
  rfl

/-- Membership characterization for `antitoneLehmerParkingFunctions`. -/
@[simp, grind =]
theorem mem_antitoneLehmerParkingFunctions {n : ℕ} {x : Fin n → Fin n} :
    x ∈ antitoneLehmerParkingFunctions n ↔ IsAntitoneLehmerParkingFunction x := by
  simp only [antitoneLehmerParkingFunctions_def, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every weakly decreasing Lehmer parking function of length `n` lies in
`lehmerParkingFunctions n`. -/
theorem antitoneLehmerParkingFunctions_subset_lehmerParkingFunctions (n : ℕ) :
    antitoneLehmerParkingFunctions n ⊆ lehmerParkingFunctions n := fun _ hx ↦
  mem_lehmerParkingFunctions.mpr (mem_antitoneLehmerParkingFunctions.mp hx).isLehmerParkingFunction

/-- The finset of weakly decreasing Lehmer parking functions of length `n` equals the finset of
weakly decreasing parking functions of length `n`. -/
theorem antitoneLehmerParkingFunctions_eq_antitoneParkingFunctions (n : ℕ) :
    antitoneLehmerParkingFunctions n = Combinatorics.antitoneParkingFunctions n := by
  ext x
  rw [mem_antitoneLehmerParkingFunctions, Combinatorics.mem_antitoneParkingFunctions,
    isAntitoneLehmerParkingFunction_iff_isParkingFunction_and_antitone]

/-- **Catalan enumeration of weakly decreasing Lehmer parking functions**: the number of weakly
decreasing Lehmer parking functions of length `n` equals `catalan n`. -/
theorem card_antitoneLehmerParkingFunctions (n : ℕ) :
    (antitoneLehmerParkingFunctions n).card = catalan n := by
  rw [antitoneLehmerParkingFunctions_eq_antitoneParkingFunctions,
    Combinatorics.card_antitoneParkingFunctions]

/-! ### `132`-avoidance and injectivity of the outcome map -/

/-- The parking outcome of any weakly decreasing parking function avoids the pattern `132`. -/
theorem avoidsPattern_perm132_of_isParkingFunction_of_antitone {n : ℕ} {x : Fin n → Fin n}
    (hx : Combinatorics.IsParkingFunction x) (ha : Antitone x) :
    (Combinatorics.parkingOrder x hx).AvoidsPattern PatternPerm.perm132 := by
  rw [Equiv.Perm.avoidsPattern_perm132_iff]
  intro i j k hij hjk ⟨hik, hkj⟩
  have hxi : x (Combinatorics.parkingOrder x hx i) ≤ i :=
    Combinatorics.le_of_parkingOrder x hx i
  have hxki :
      x (Combinatorics.parkingOrder x hx k) ≤ x (Combinatorics.parkingOrder x hx i) :=
    ha (le_of_lt hik)
  have hxj : x (Combinatorics.parkingOrder x hx k) ≤ j :=
    hxki.trans (hxi.trans (le_of_lt hij))
  have hlt := Combinatorics.parkingOrder_lt_of_between x hx hxj hjk
  exact not_lt_of_ge (le_of_lt hlt) hkj

/-- Every parking outcome of a weakly decreasing Lehmer parking function avoids the pattern
`132`. -/
theorem avoidsPattern_perm132_of_antitone_parkingOrder {n : ℕ} {x : Fin n → Fin n}
    (hx : IsAntitoneLehmerParkingFunction x) :
    (Combinatorics.parkingOrder x hx.isParkingFunction).AvoidsPattern PatternPerm.perm132 :=
  avoidsPattern_perm132_of_isParkingFunction_of_antitone hx.isParkingFunction hx.antitone

/-- The finset of parking outcomes of weakly decreasing Lehmer parking functions of length `n`. -/
noncomputable def antitoneLehmerOutcomes (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (antitoneLehmerParkingFunctions n).attach.image fun x ↦
    Combinatorics.parkingOrder x.1 (mem_antitoneLehmerParkingFunctions.mp x.2).isParkingFunction

/-- Definitional unfolding of `antitoneLehmerOutcomes`. -/
theorem antitoneLehmerOutcomes_def (n : ℕ) :
    antitoneLehmerOutcomes n =
      (antitoneLehmerParkingFunctions n).attach.image fun x ↦
        Combinatorics.parkingOrder x.1
          (mem_antitoneLehmerParkingFunctions.mp x.2).isParkingFunction := by
  rfl

/-- Membership characterization for `antitoneLehmerOutcomes`. -/
@[simp, grind =]
theorem mem_antitoneLehmerOutcomes {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ antitoneLehmerOutcomes n ↔
      ∃ (x : Fin n → Fin n) (hx : IsAntitoneLehmerParkingFunction x),
        Combinatorics.parkingOrder x hx.isParkingFunction = π := by
  rw [antitoneLehmerOutcomes_def, Finset.mem_image]
  constructor
  · rintro ⟨⟨x, hx_mem⟩, _, rfl⟩
    exact ⟨x, mem_antitoneLehmerParkingFunctions.mp hx_mem, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, mem_antitoneLehmerParkingFunctions.mpr hx⟩, Finset.mem_attach _ _, rfl⟩

/-- Every outcome of a weakly decreasing Lehmer parking function of length `n` is a Lehmer
outcome. -/
theorem antitoneLehmerOutcomes_subset_lehmerOutcomes (n : ℕ) :
    antitoneLehmerOutcomes n ⊆ lehmerOutcomes n := by
  intro π hπ
  obtain ⟨x, hx, rfl⟩ := mem_antitoneLehmerOutcomes.mp hπ
  rw [mem_lehmerOutcomes, isLehmerOutcome_iff]
  exact ⟨x, hx.isLehmerParkingFunction, rfl⟩

/-- **Inclusion in `132`-avoiding permutations**: for every `n : ℕ`, every outcome of a weakly
decreasing Lehmer parking function of length `n` avoids the pattern `132`. -/
theorem antitoneLehmerOutcomes_subset_avoids132 (n : ℕ) :
    antitoneLehmerOutcomes n ⊆
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.AvoidsPattern PatternPerm.perm132 := by
  intro π hπ
  obtain ⟨x, hx, rfl⟩ := mem_antitoneLehmerOutcomes.mp hπ
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, avoidsPattern_perm132_of_antitone_parkingOrder hx⟩

private theorem not_lt_at_min_diff_of_antitone_parkingOrder_eq {n : ℕ} {x y : Fin n → Fin n}
    (hx : Combinatorics.IsParkingFunction x) (hy : Combinatorics.IsParkingFunction y)
    (hay : Antitone y)
    (hEq : Combinatorics.parkingOrder x hx = Combinatorics.parkingOrder y hy)
    {i : Fin n} (hmin : ∀ j < i, x j = y j) (hxy : x i < y i) : False := by
  have hspot_ne : ∀ j < i, Combinatorics.parkingSpot x hx j ≠ x i := by
    intro j hj heq
    have h1 : x j = y j := hmin j hj
    have h2 : y i ≤ y j := hay (le_of_lt hj)
    have h3 : x j ≤ Combinatorics.parkingSpot x hx j := Combinatorics.parkingSpot_ge x hx j
    rw [heq, h1] at h3
    exact not_lt_of_ge (h2.trans h3) hxy
  have hspot_x : Combinatorics.parkingSpot x hx i = x i := by
    apply le_antisymm _ (Combinatorics.parkingSpot_ge x hx i)
    by_contra hgt
    obtain ⟨j, hj, hjeq⟩ := Combinatorics.parkingSpot_min x hx le_rfl (lt_of_not_ge hgt)
    exact hspot_ne j hj hjeq
  have hsymm :
      (Combinatorics.parkingOrder x hx).symm = (Combinatorics.parkingOrder y hy).symm :=
    congrArg Equiv.symm hEq
  rw [Combinatorics.parkingOrder_symm_eq_parkingSpotEquiv,
    Combinatorics.parkingOrder_symm_eq_parkingSpotEquiv] at hsymm
  have hspot_eq : Combinatorics.parkingSpot x hx i = Combinatorics.parkingSpot y hy i := by
    simpa only [Combinatorics.parkingSpotEquiv_apply] using DFunLike.congr_fun hsymm i
  have hle_y : y i ≤ Combinatorics.parkingSpot y hy i := Combinatorics.parkingSpot_ge y hy i
  rw [← hspot_eq, hspot_x] at hle_y
  exact not_lt_of_ge hle_y hxy

/-- **Injectivity on antitone parking functions**: if two weakly decreasing parking functions
`x, y : Fin n → Fin n` produce the same parking outcome, then `x = y`. -/
theorem eq_of_isParkingFunction_of_antitone_parkingOrder_eq {n : ℕ} {x y : Fin n → Fin n}
    (hx : Combinatorics.IsParkingFunction x) (hy : Combinatorics.IsParkingFunction y)
    (hax : Antitone x) (hay : Antitone y)
    (hEq : Combinatorics.parkingOrder x hx = Combinatorics.parkingOrder y hy) :
    x = y := by
  by_contra hne
  let diff : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i ≠ y i
  have hdiff : diff.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hne
    funext i
    by_contra hi
    have hmem : i ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty i hmem
  let i : Fin n := diff.min' hdiff
  have hi_ne : x i ≠ y i := (Finset.mem_filter.mp (Finset.min'_mem diff hdiff)).2
  have hmin : ∀ j < i, x j = y j := by
    intro j hj
    by_contra hj_ne
    have hle : i ≤ j := Finset.min'_le diff j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩)
    exact not_lt_of_ge hle hj
  rcases lt_or_gt_of_ne hi_ne with hlt | hgt
  · exact not_lt_at_min_diff_of_antitone_parkingOrder_eq hx hy hay hEq hmin hlt
  · exact not_lt_at_min_diff_of_antitone_parkingOrder_eq hy hx hax hEq.symm
      (fun j hj ↦ (hmin j hj).symm) hgt

/-- **Injectivity on weakly decreasing Lehmer parking functions**: if two weakly decreasing Lehmer
parking functions `x, y : Fin n → Fin n` produce the same parking outcome, then `x = y`. -/
theorem eq_of_antitone_parkingOrder_eq {n : ℕ} {x y : Fin n → Fin n}
    (hx : IsAntitoneLehmerParkingFunction x) (hy : IsAntitoneLehmerParkingFunction y)
    (hEq : Combinatorics.parkingOrder x hx.isParkingFunction =
      Combinatorics.parkingOrder y hy.isParkingFunction) :
    x = y :=
  eq_of_isParkingFunction_of_antitone_parkingOrder_eq hx.isParkingFunction hy.isParkingFunction
    hx.antitone hy.antitone hEq

/-- The outcome map from weakly decreasing Lehmer parking functions of length `n` to
`132`-avoiding permutations of `Fin n`. -/
noncomputable def antitoneLehmerOutcomeMap (n : ℕ)
    (x : {x // x ∈ antitoneLehmerParkingFunctions n}) :
    {π : Equiv.Perm (Fin n) // π.AvoidsPattern PatternPerm.perm132} :=
  ⟨Combinatorics.parkingOrder x.1 (mem_antitoneLehmerParkingFunctions.mp x.2).isParkingFunction,
    avoidsPattern_perm132_of_antitone_parkingOrder (mem_antitoneLehmerParkingFunctions.mp x.2)⟩

/-- Definitional unfolding of `antitoneLehmerOutcomeMap`. -/
theorem antitoneLehmerOutcomeMap_def (n : ℕ)
    (x : {x // x ∈ antitoneLehmerParkingFunctions n}) :
    antitoneLehmerOutcomeMap n x =
      ⟨Combinatorics.parkingOrder x.1
          (mem_antitoneLehmerParkingFunctions.mp x.2).isParkingFunction,
        avoidsPattern_perm132_of_antitone_parkingOrder
          (mem_antitoneLehmerParkingFunctions.mp x.2)⟩ := by
  rfl

/-- Underlying permutation of `antitoneLehmerOutcomeMap`. -/
@[simp, grind =]
theorem antitoneLehmerOutcomeMap_coe (n : ℕ)
    (x : {x // x ∈ antitoneLehmerParkingFunctions n}) :
    (antitoneLehmerOutcomeMap n x).1 =
      Combinatorics.parkingOrder x.1
        (mem_antitoneLehmerParkingFunctions.mp x.2).isParkingFunction := by
  rfl

/-- **Injectivity of the outcome map**: `antitoneLehmerOutcomeMap n` is injective for every
`n : ℕ`. -/
theorem antitoneLehmerOutcomeMap_injective (n : ℕ) :
    Function.Injective (antitoneLehmerOutcomeMap n) := by
  intro x y hEq
  apply Subtype.ext
  exact eq_of_antitone_parkingOrder_eq
    (mem_antitoneLehmerParkingFunctions.mp x.2)
    (mem_antitoneLehmerParkingFunctions.mp y.2)
    (congrArg Subtype.val hEq)

private theorem antitoneLehmerOutcomeMap_surjective (n : ℕ) :
    Function.Surjective (antitoneLehmerOutcomeMap n) := by
  rintro ⟨π, hπ⟩
  let S (k : Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun t : Fin n ↦ t < π.symm k ∧ k < π t
  let x : Fin n → Fin n := fun k ↦
    if hS : (S k).Nonempty then
      ⟨((S k).max' hS).1 + 1,
        Nat.lt_of_le_of_lt ((Finset.mem_filter.mp (Finset.max'_mem (S k) hS)).2.1)
          (π.symm k).isLt⟩
    else ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.isLt⟩
  have hx_le : ∀ k : Fin n, x k ≤ π.symm k := by
    intro k
    dsimp only [x]
    split_ifs with hS
    · exact Nat.succ_le_of_lt (Finset.mem_filter.mp (Finset.max'_mem (S k) hS)).2.1
    · exact Fin.le_def.mpr (Nat.zero_le _)
  have hx_between : ∀ k t : Fin n, x k ≤ t → t < π.symm k → π t < k := by
    intro k t hxt hts
    by_contra hle
    have hlt : k < π t := lt_of_le_of_ne (not_lt.mp hle) fun heq ↦
      hts.ne (π.injective (heq.symm.trans (π.apply_symm_apply k).symm))
    have ht_mem : t ∈ S k := Finset.mem_filter.mpr ⟨Finset.mem_univ t, hts, hlt⟩
    have hS : (S k).Nonempty := ⟨t, ht_mem⟩
    have hmax : t ≤ (S k).max' hS := Finset.le_max' (S k) t ht_mem
    have hxk_eq : (x k).1 = ((S k).max' hS).1 + 1 := by
      dsimp only [x]
      rw [dite_eq_left hS]
    have hle_val : (x k).1 ≤ t.1 := hxt
    have hmax_val : t.1 ≤ ((S k).max' hS).1 := hmax
    omega
  have hx_antitone : Antitone x := by
    intro k₁ k₂ hk
    by_contra hlt
    have hlt' : x k₁ < x k₂ := lt_of_not_ge hlt
    have hk_lt : k₁ < k₂ := lt_of_le_of_ne hk fun heq ↦ by
      subst heq
      exact lt_irrefl _ hlt'
    have hS₂ : (S k₂).Nonempty := by
      by_contra hne
      have h0 : x k₂ = ⟨0, lt_of_le_of_lt (Nat.zero_le _) k₂.isLt⟩ := by
        dsimp only [x]; rw [dite_eq_right hne]
      rw [h0] at hlt'
      exact not_lt_of_ge (Fin.le_def.mpr (Nat.zero_le _)) hlt'
    let t : Fin n := (S k₂).max' hS₂
    have ht_mem : t ∈ S k₂ := Finset.max'_mem (S k₂) hS₂
    obtain ⟨ht_lt, hk₂_lt⟩ := (Finset.mem_filter.mp ht_mem).2
    have hxk₂_val : (x k₂).1 = t.1 + 1 := by
      dsimp only [x]
      rw [dite_eq_left hS₂]
    have hxk₁_le_t : x k₁ ≤ t := by
      change (x k₁).1 ≤ t.1
      have : (x k₁).1 < (x k₂).1 := hlt'
      omega
    have hk₁_lt : k₁ < π t := hk_lt.trans hk₂_lt
    rcases lt_or_ge t (π.symm k₁) with ht_lt₁ | ht_ge₁
    · exact not_lt_of_gt hk₁_lt (hx_between k₁ t hxk₁_le_t ht_lt₁)
    · have ht_ne : π.symm k₁ ≠ t := fun heq ↦ by
        rw [← heq, π.apply_symm_apply] at hk₁_lt
        exact lt_irrefl _ hk₁_lt
      have h1 : π.symm k₁ < t := lt_of_le_of_ne ht_ge₁ ht_ne
      have h132 := (Equiv.Perm.avoidsPattern_perm132_iff π).mp hπ
        (π.symm k₁) t (π.symm k₂) h1 ht_lt
      apply h132
      rw [π.apply_symm_apply, π.apply_symm_apply]
      exact ⟨hk_lt, hk₂_lt⟩
  have hx_pf : Combinatorics.IsParkingFunction x :=
    (Combinatorics.isParkingFunction_iff_exists_perm_le x).mpr
      ⟨π, fun i ↦ (hx_le (π i)).trans_eq (π.symm_apply_apply i)⟩
  have hx_lehmer : IsAntitoneLehmerParkingFunction x :=
    isAntitoneLehmerParkingFunction_iff_isParkingFunction_and_antitone.mpr ⟨hx_pf, hx_antitone⟩
  refine ⟨⟨x, mem_antitoneLehmerParkingFunctions.mpr hx_lehmer⟩, Subtype.ext ?_⟩
  rw [antitoneLehmerOutcomeMap_coe, Combinatorics.parkingOrder_eq_iff_symm]
  exact ⟨hx_le, hx_between⟩

/-! ### Catalan bijection and equality of outcome and `132`-avoiding sets -/

/-- **Catalan bijection**: explicit equivalence between weakly decreasing Lehmer parking functions
of length `n` and `132`-avoiding permutations of `Fin n`, induced by the sequential parking outcome
map. -/
noncomputable def antitoneLehmerEquivAvoids132 (n : ℕ) :
    {x // x ∈ antitoneLehmerParkingFunctions n} ≃
      {π : Equiv.Perm (Fin n) // π.AvoidsPattern PatternPerm.perm132} :=
  Equiv.ofBijective (antitoneLehmerOutcomeMap n)
    ⟨antitoneLehmerOutcomeMap_injective n, antitoneLehmerOutcomeMap_surjective n⟩

/-- The number of weakly decreasing Lehmer parking functions of length `n` equals the number of
`132`-avoiding permutations of `Fin n`. -/
theorem card_antitoneLehmerParkingFunctions_eq_card_avoids132 (n : ℕ) :
    (antitoneLehmerParkingFunctions n).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦
        π.AvoidsPattern PatternPerm.perm132).card := by
  have h := Fintype.card_congr (antitoneLehmerEquivAvoids132 n)
  rwa [Fintype.card_coe, Fintype.card_subtype] at h

/-- Forward evaluation of `antitoneLehmerEquivAvoids132`. -/
@[simp, grind =]
theorem antitoneLehmerEquivAvoids132_apply (n : ℕ)
    (x : {x // x ∈ antitoneLehmerParkingFunctions n}) :
    (antitoneLehmerEquivAvoids132 n x).1 =
      Combinatorics.parkingOrder x.1
        (mem_antitoneLehmerParkingFunctions.mp x.2).isParkingFunction := by
  rfl

/-- Applying the parking outcome map to the inverse of `antitoneLehmerEquivAvoids132` recovers the
input `132`-avoiding permutation. -/
@[simp, grind =]
theorem parkingOrder_antitoneLehmerEquivAvoids132_symm (n : ℕ)
    (π : {π : Equiv.Perm (Fin n) // π.AvoidsPattern PatternPerm.perm132}) :
    Combinatorics.parkingOrder ((antitoneLehmerEquivAvoids132 n).symm π).1
        (mem_antitoneLehmerParkingFunctions.mp
          ((antitoneLehmerEquivAvoids132 n).symm π).2).isParkingFunction =
      π.1 :=
  congrArg Subtype.val ((antitoneLehmerEquivAvoids132 n).apply_symm_apply π)

/-- **Characterization of outcomes of weakly decreasing Lehmer parking functions**: for every
`n : ℕ` (in particular for `n ≥ 1`), the finset of outcomes of weakly decreasing Lehmer parking
functions of length `n` equals the finset of `132`-avoiding permutations of `Fin n`. -/
theorem antitoneLehmerOutcomes_eq_avoids132 (n : ℕ) :
    antitoneLehmerOutcomes n =
      Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.AvoidsPattern PatternPerm.perm132 := by
  refine Finset.eq_of_subset_of_card_le (antitoneLehmerOutcomes_subset_avoids132 n) ?_
  have hcard : (antitoneLehmerOutcomes n).card = (antitoneLehmerParkingFunctions n).card := by
    rw [antitoneLehmerOutcomes_def, Finset.card_image_of_injective]
    · rw [Finset.card_attach]
    · intro x y hEq
      have hinj := eq_of_antitone_parkingOrder_eq
        (mem_antitoneLehmerParkingFunctions.mp x.2)
        (mem_antitoneLehmerParkingFunctions.mp y.2) hEq
      exact Subtype.ext hinj
  rw [hcard, card_antitoneLehmerParkingFunctions_eq_card_avoids132]

/-- A permutation `π : Equiv.Perm (Fin n)` lies in `antitoneLehmerOutcomes n` if and only if it
avoids the pattern `132`. -/
theorem mem_antitoneLehmerOutcomes_iff_avoids132 {n : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ antitoneLehmerOutcomes n ↔ π.AvoidsPattern PatternPerm.perm132 := by
  rw [antitoneLehmerOutcomes_eq_avoids132, Finset.mem_filter, and_iff_right (Finset.mem_univ π)]

/-- Every `132`-avoiding permutation `π : Equiv.Perm (Fin n)` is realized as the parking outcome
of a unique weakly decreasing Lehmer parking function of length `n`. -/
theorem existsUnique_antitoneLehmerParkingFunction_of_avoids132 {n : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π.AvoidsPattern PatternPerm.perm132) :
    ∃! x : {x // x ∈ antitoneLehmerParkingFunctions n},
      Combinatorics.parkingOrder x.1
          (mem_antitoneLehmerParkingFunctions.mp x.2).isParkingFunction =
        π := by
  refine ⟨(antitoneLehmerEquivAvoids132 n).symm ⟨π, hπ⟩,
    parkingOrder_antitoneLehmerEquivAvoids132_symm n ⟨π, hπ⟩, fun y hy ↦ ?_⟩
  apply (antitoneLehmerEquivAvoids132 n).injective
  ext1
  exact hy.trans (parkingOrder_antitoneLehmerEquivAvoids132_symm n ⟨π, hπ⟩).symm

/-- The finset of outcomes of weakly decreasing Lehmer parking functions of length `n` has
cardinality `catalan n`. -/
theorem card_antitoneLehmerOutcomes (n : ℕ) :
    (antitoneLehmerOutcomes n).card = catalan n := by
  rw [antitoneLehmerOutcomes_eq_avoids132, ← card_antitoneLehmerParkingFunctions_eq_card_avoids132,
    card_antitoneLehmerParkingFunctions]

/-! ### Contrast with monotone parking functions and concrete `n = 3` witnesses -/

/-- Every weakly increasing (monotone) parking function has the identity permutation as its
parking outcome, in sharp contrast to antitone parking functions whose outcomes exhaust all
`catalan n` `132`-avoiding permutations. -/
theorem parkingOrder_eq_one_of_monotone {n : ℕ} {x : Fin n → Fin n}
    (hx : Combinatorics.IsParkingFunction x) (hm : Monotone x) :
    Combinatorics.parkingOrder x hx = 1 := by
  rw [Combinatorics.parkingOrder_eq_iff]
  refine ⟨fun s ↦ ?_, fun _ _ _ hts ↦ hts⟩
  simpa using (Combinatorics.isParkingFunction_iff_le_id_of_monotone hm).mp hx s

/-- Any weakly increasing vector `x : Fin (n + 1) → Fin (n + 1)` satisfying the Lehmer upper
bound `x i ≤ i.rev` is identically zero. -/
theorem eq_zero_of_le_rev_of_monotone {n : ℕ} {x : Fin (n + 1) → Fin (n + 1)}
    (hleh : ∀ i : Fin (n + 1), x i ≤ i.rev) (hm : Monotone x) :
    x = 0 := by
  funext i
  have hlast : x (Fin.last n) ≤ (Fin.last n).rev := hleh (Fin.last n)
  rw [Fin.rev_last] at hlast
  exact le_antisymm ((hm (Fin.le_last i)).trans hlast) (Fin.zero_le _)

/-- Concrete enumeration of `antitoneLehmerParkingFunctions 3`: the five weakly decreasing Lehmer
parking functions of length `3`. -/
theorem antitoneLehmerParkingFunctions_three_eq :
    antitoneLehmerParkingFunctions 3 =
      { ![0, 0, 0], ![1, 0, 0], ![2, 0, 0], ![1, 1, 0], ![2, 1, 0] } := by
  decide

private theorem parkingOrder_of_spec_fin3 {x : Fin 3 → Fin 3}
    (hx : Combinatorics.IsParkingFunction x)
    (π : Equiv.Perm (Fin 3)) (h1 : ∀ s : Fin 3, x (π s) ≤ s)
    (h2 : ∀ s t : Fin 3, x (π s) ≤ t → t < s → π t < π s) :
    Combinatorics.parkingOrder x hx = π :=
  (Combinatorics.parkingOrder_eq_iff x hx π).mpr ⟨h1, h2⟩

/-- Concrete `n = 3` outcome witness: the five weakly decreasing Lehmer parking functions map
respectively to the five `132`-avoiding permutations `123`, `213`, `231`, `312`, and `321` (in
one-indexed notation). -/
theorem antitoneLehmerOutcomes_three_witness :
    ∃ (h0 : IsAntitoneLehmerParkingFunction (![0, 0, 0] : Fin 3 → Fin 3))
      (h1 : IsAntitoneLehmerParkingFunction (![1, 0, 0] : Fin 3 → Fin 3))
      (h2 : IsAntitoneLehmerParkingFunction (![2, 0, 0] : Fin 3 → Fin 3))
      (h3 : IsAntitoneLehmerParkingFunction (![1, 1, 0] : Fin 3 → Fin 3))
      (h4 : IsAntitoneLehmerParkingFunction (![2, 1, 0] : Fin 3 → Fin 3)),
      (∀ s : Fin 3,
        Combinatorics.parkingOrder (![0, 0, 0] : Fin 3 → Fin 3) h0.isParkingFunction s =
          (![0, 1, 2] : Fin 3 → Fin 3) s) ∧
      (∀ s : Fin 3,
        Combinatorics.parkingOrder (![1, 0, 0] : Fin 3 → Fin 3) h1.isParkingFunction s =
          (![1, 0, 2] : Fin 3 → Fin 3) s) ∧
      (∀ s : Fin 3,
        Combinatorics.parkingOrder (![2, 0, 0] : Fin 3 → Fin 3) h2.isParkingFunction s =
          (![1, 2, 0] : Fin 3 → Fin 3) s) ∧
      (∀ s : Fin 3,
        Combinatorics.parkingOrder (![1, 1, 0] : Fin 3 → Fin 3) h3.isParkingFunction s =
          (![2, 0, 1] : Fin 3 → Fin 3) s) ∧
      (∀ s : Fin 3,
        Combinatorics.parkingOrder (![2, 1, 0] : Fin 3 → Fin 3) h4.isParkingFunction s =
          (![2, 1, 0] : Fin 3 → Fin 3) s) := by
  have h0 : IsAntitoneLehmerParkingFunction (![0, 0, 0] : Fin 3 → Fin 3) := by decide
  have h1 : IsAntitoneLehmerParkingFunction (![1, 0, 0] : Fin 3 → Fin 3) := by decide
  have h2 : IsAntitoneLehmerParkingFunction (![2, 0, 0] : Fin 3 → Fin 3) := by decide
  have h3 : IsAntitoneLehmerParkingFunction (![1, 1, 0] : Fin 3 → Fin 3) := by decide
  have h4 : IsAntitoneLehmerParkingFunction (![2, 1, 0] : Fin 3 → Fin 3) := by decide
  let p0 : Equiv.Perm (Fin 3) := ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩
  let p1 : Equiv.Perm (Fin 3) := ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩
  let p2 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  let p3 : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  let p4 : Equiv.Perm (Fin 3) := ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩
  refine ⟨h0, h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · have heq := parkingOrder_of_spec_fin3 h0.isParkingFunction p0 (by decide) (by decide)
    intro s; rw [heq]; rfl
  · have heq := parkingOrder_of_spec_fin3 h1.isParkingFunction p1 (by decide) (by decide)
    intro s; rw [heq]; rfl
  · have heq := parkingOrder_of_spec_fin3 h2.isParkingFunction p2 (by decide) (by decide)
    intro s; rw [heq]; rfl
  · have heq := parkingOrder_of_spec_fin3 h3.isParkingFunction p3 (by decide) (by decide)
    intro s; rw [heq]; rfl
  · have heq := parkingOrder_of_spec_fin3 h4.isParkingFunction p4 (by decide) (by decide)
    intro s; rw [heq]; rfl

/-- Negative `n = 3` witness: the permutation `132` (`![0, 2, 1]` on `Fin 3`) does not avoid
`132` and therefore is not an outcome of any weakly decreasing Lehmer parking function. -/
theorem perm132_notMem_antitoneLehmerOutcomes_three :
    ({ toFun := ![0, 2, 1]
       invFun := ![0, 2, 1]
       left_inv := by decide
       right_inv := by decide } : Equiv.Perm (Fin 3)) ∉ antitoneLehmerOutcomes 3 := by
  rw [mem_antitoneLehmerOutcomes_iff_avoids132]
  decide

end Papers.arxiv_2603_20535
