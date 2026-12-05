module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Myles Nichols, "Surjectivity of
   Finite Rank-Capped Enots-Wolley Sequences", arXiv:2609.14265,
   https://arxiv.org/abs/2609.14265. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14265.RecordSurplus

/-!
# Queue Saturation and Surjectivity of Rank-Capped Enots--Wolley Sequences

Completion of the finite-cap surjectivity proof for `arXiv:2609.14265`: every allowed prime-factor
support is saturated along `EnotsWolley.enotsWolleyCapped`, so for every fixed integer `K ≥ 2` the
rank-capped Enots--Wolley sequence `EnotsWolley.enotsWolleyCapped K` (equivalently, the
lexicographically earliest infinite rank-`K` Enots--Wolley sequence) is a bijection from `ℕ` onto
`{1, 2} ∪ EnotsWolley.allowedRankSet K`.

## Main declarations

- Full queue saturation:
  `EnotsWolley.isSaturated_of_isAllowedSupport`,
  `EnotsWolley.infinite_primeFactors_eq_of_isAllowedSupport`.
- Range, bijectivity, and equivalence onto `{1, 2} ∪ allowedRankSet K`:
  `EnotsWolley.mem_range_enotsWolleyCapped_of_mem_allowedRankSet`,
  `EnotsWolley.mem_range_enotsWolleyCapped_of_cardDistinctFactors_le`,
  `EnotsWolley.disjoint_pair_allowedRankSet`,
  `EnotsWolley.range_enotsWolleyCapped`,
  `EnotsWolley.mem_range_enotsWolleyCapped_iff`,
  `EnotsWolley.bijOn_enotsWolleyCapped`,
  `EnotsWolley.enotsWolleyEquiv`,
  `EnotsWolley.enotsWolleyEquiv_def`,
  `EnotsWolley.enotsWolleyEquiv_apply`,
  `EnotsWolley.enotsWolleyCapped_enotsWolleyEquiv_symm`,
  `EnotsWolley.enotsWolleyEquiv_symm_apply_enotsWolleyCapped`,
  `EnotsWolley.range_of_lex_earliest`,
  `EnotsWolley.bijOn_of_lex_earliest`.
- Prime-power exclusion and concrete `K = 2, 3` instances:
  `EnotsWolley.prime_pow_mem_range_enotsWolleyCapped_iff`,
  `EnotsWolley.three_notMem_range_enotsWolleyCapped`,
  `EnotsWolley.four_notMem_range_enotsWolleyCapped`,
  `EnotsWolley.isSaturated_pair_two_three_two`,
  `EnotsWolley.isSaturated_pair_two_three_three`,
  `EnotsWolley.isSaturated_triple_two_three_five_three`,
  `EnotsWolley.twelve_mem_range_enotsWolleyCapped_two`,
  `EnotsWolley.twelve_mem_range_enotsWolleyCapped_three`,
  `EnotsWolley.thirty_mem_range_enotsWolleyCapped_three`,
  `EnotsWolley.thirty_notMem_range_enotsWolleyCapped_two`.

## Source correspondence

- `00-introduction.tex` (`\label{thm:main-intro}`, `lines 59–71`):
  finite-cap surjectivity and permutation of `{1, 2} ∪ {m ≥ 1 : 2 ≤ ω(m) ≤ K}` for every fixed
  `K ≥ 2`, together with eventual occurrence of every fixed integer with `ω(m) ≥ 2` for all
  sufficiently large caps `K ≥ ω(m)`.
- `06-finish.tex` (`\label{sec:finish}`, `lines 1–67`):
  contradiction between the record necessary upper bound `\eqref{eq:final-upper}` and the uniform
  proper-record surplus divergence, establishing queue saturation `\mathrm{Sat}(T)` for every
  allowed support `T` and exhausting all allowed exact-support queues.

## Formalization Notes

None.
-/

@[expose] public section

namespace EnotsWolley

/-! ### Full queue saturation -/

/-- Every allowed prime-factor support `T` for a fixed cap `K ≥ 2` is saturated: every positive
integer with exact prime-factor support `T` occurs in `enotsWolleyCapped K`. -/
theorem isSaturated_of_isAllowedSupport {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) : IsSaturated K T := by
  by_contra hnot
  have hcard := card_lt_of_isAllowedSupport_of_not_isSaturated hK hT hnot
  have hTp : ∀ t ∈ T, t.Prime := (isAllowedSupport_iff.mp hT).1
  obtain ⟨n₀, hcut⟩ := exists_isTailCutoff_of_not_isSaturated hK hT hnot
  have hev := recordShadowCount_sub_fullPopulation_uniform_tendsto_atTop hTp hcard.1 hcard.2.1
    ((openingProperCount K T n₀ : ℝ) + 1)
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, hrec, hgt⟩ := exists_isProperRecord_gt hK hT hcut ⌈H₀⌉₊
  have hloc := properRecord_local_structure hK hcut hrec
  have hH_ge : H₀ ≤ (enotsWolleyCapped K n : ℝ) :=
    (Nat.le_ceil H₀).trans (by exact_mod_cast hgt.le)
  have hlow := hH₀ (enotsWolleyCapped K n : ℝ) hH_ge
    (enotsWolleyCapped K (n - 2)).primeFactors hloc.2.2.2.1 hloc.2.2.2.2.1
  have hupp := recordShadowCount_sub_fullPopulation_le hK hT hcut hrec
  linarith

/-- For `K ≥ 2`, every allowed prime-factor support `T` occurs infinitely often as the exact
prime-factor support along `enotsWolleyCapped K`. -/
theorem infinite_primeFactors_eq_of_isAllowedSupport {K : ℕ} (hK : 2 ≤ K) {T : Finset ℕ}
    (hT : IsAllowedSupport K T) :
    {n : ℕ | (enotsWolleyCapped K n).primeFactors = T}.Infinite :=
  (isSaturated_iff_infinite_primeFactors_eq hK hT).mp (isSaturated_of_isAllowedSupport hK hT)

/-! ### Range, bijectivity, and equivalence onto `{1, 2} ∪ allowedRankSet K` -/

/-- Every integer in `allowedRankSet K` occurs in `enotsWolleyCapped K` when `K ≥ 2`. -/
theorem mem_range_enotsWolleyCapped_of_mem_allowedRankSet {K : ℕ} (hK : 2 ≤ K) {m : ℕ}
    (hm : m ∈ allowedRankSet K) : m ∈ Set.range (enotsWolleyCapped K) := by
  have hT : IsAllowedSupport K m.primeFactors :=
    isAllowedSupport_primeFactors_of_mem_allowedRankSet hm
  have hmQ : m ∈ exactSupportQueue m.primeFactors :=
    mem_exactSupportQueue.mpr ⟨(mem_allowedRankSet.mp hm).1, rfl⟩
  exact (isSaturated_iff.mp (isSaturated_of_isAllowedSupport hK hT)) hmQ

/-- Every positive integer `m` with at least two distinct prime factors occurs in
`enotsWolleyCapped K` for every rank cap `K ≥ ω(m)`. -/
theorem mem_range_enotsWolleyCapped_of_cardDistinctFactors_le {K m : ℕ} (hm1 : 1 ≤ m)
    (hm2 : 2 ≤ ArithmeticFunction.cardDistinctFactors m)
    (hmK : ArithmeticFunction.cardDistinctFactors m ≤ K) :
    m ∈ Set.range (enotsWolleyCapped K) :=
  mem_range_enotsWolleyCapped_of_mem_allowedRankSet (hm2.trans hmK)
    (mem_allowedRankSet.mpr ⟨hm1, hm2, hmK⟩)

/-- The initial seed set `{1, 2}` is disjoint from `allowedRankSet K` for every `K`. -/
theorem disjoint_pair_allowedRankSet (K : ℕ) :
    Disjoint ({1, 2} : Set ℕ) (allowedRankSet K) := by
  rw [Set.disjoint_left]
  intro m hm12 hmA
  have hcard := (mem_allowedRankSet.mp hmA).2.1
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors] at hcard
  rcases hm12 with rfl | rfl
  · simp at hcard
  · rw [Nat.prime_two.primeFactors, Finset.card_singleton] at hcard
    omega

/-- For every fixed cap `K ≥ 2`, the range of `enotsWolleyCapped K` is
`{1, 2} ∪ allowedRankSet K`. -/
theorem range_enotsWolleyCapped {K : ℕ} (hK : 2 ≤ K) :
    Set.range (enotsWolleyCapped K) = ({1, 2} : Set ℕ) ∪ allowedRankSet K := by
  ext m
  constructor
  · rintro ⟨n, rfl⟩
    match n with
    | 0 => exact Or.inl (by simp)
    | 1 => exact Or.inl (by simp)
    | n + 2 => exact Or.inr (enotsWolleyCapped_mem_allowedRankSet hK (by omega))
  · rintro (hm12 | hm)
    · rcases hm12 with rfl | rfl
      · exact ⟨0, enotsWolleyCapped_zero K⟩
      · exact ⟨1, enotsWolleyCapped_one K⟩
    · exact mem_range_enotsWolleyCapped_of_mem_allowedRankSet hK hm

/-- Membership characterization for the range of `enotsWolleyCapped K` when `K ≥ 2`. -/
theorem mem_range_enotsWolleyCapped_iff {K : ℕ} (hK : 2 ≤ K) {m : ℕ} :
    m ∈ Set.range (enotsWolleyCapped K) ↔ m = 1 ∨ m = 2 ∨ m ∈ allowedRankSet K := by
  rw [range_enotsWolleyCapped hK]
  simp [or_assoc]

/-- For every fixed cap `K ≥ 2`, `enotsWolleyCapped K` is a bijection from `Set.univ` onto
`{1, 2} ∪ allowedRankSet K`. -/
theorem bijOn_enotsWolleyCapped {K : ℕ} (hK : 2 ≤ K) :
    Set.BijOn (enotsWolleyCapped K) Set.univ (({1, 2} : Set ℕ) ∪ allowedRankSet K) := by
  rw [← range_enotsWolleyCapped hK]
  exact ⟨Set.mapsTo_range (enotsWolleyCapped K) Set.univ,
    (injective_enotsWolleyCapped hK).injOn,
    fun _ ⟨n, hn⟩ ↦ ⟨n, Set.mem_univ n, hn⟩⟩

/-- Bundled equivalence `ℕ ≃ ↑({1, 2} ∪ allowedRankSet K)` induced by `enotsWolleyCapped K` for
`K ≥ 2`. -/
noncomputable def enotsWolleyEquiv {K : ℕ} (hK : 2 ≤ K) :
    ℕ ≃ (({1, 2} : Set ℕ) ∪ allowedRankSet K : Set ℕ) :=
  Equiv.ofBijective
    (fun n ↦ ⟨enotsWolleyCapped K n,
      range_enotsWolleyCapped hK ▸ Set.mem_range_self n⟩)
    ⟨fun _ _ h ↦ injective_enotsWolleyCapped hK (Subtype.ext_iff.mp h),
     fun ⟨m, hm⟩ ↦ by
      rw [← range_enotsWolleyCapped hK] at hm
      obtain ⟨n, rfl⟩ := hm
      exact ⟨n, rfl⟩⟩

/-- Definitional expansion of `enotsWolleyEquiv`. -/
theorem enotsWolleyEquiv_def {K : ℕ} (hK : 2 ≤ K) :
    enotsWolleyEquiv hK =
      Equiv.ofBijective
        (fun n ↦ ⟨enotsWolleyCapped K n,
          range_enotsWolleyCapped hK ▸ Set.mem_range_self n⟩)
        ⟨fun _ _ h ↦ injective_enotsWolleyCapped hK (Subtype.ext_iff.mp h),
         fun ⟨m, hm⟩ ↦ by
          rw [← range_enotsWolleyCapped hK] at hm
          obtain ⟨n, rfl⟩ := hm
          exact ⟨n, rfl⟩⟩ :=
  rfl

/-- Coercion to `ℕ` of `enotsWolleyEquiv hK n` evaluates to `enotsWolleyCapped K n`. -/
@[simp, grind =]
theorem enotsWolleyEquiv_apply {K : ℕ} (hK : 2 ≤ K) (n : ℕ) :
    (enotsWolleyEquiv hK n : ℕ) = enotsWolleyCapped K n :=
  rfl

/-- Evaluating `enotsWolleyCapped K` at `(enotsWolleyEquiv hK).symm x` recovers `(x : ℕ)`. -/
@[simp, grind =]
theorem enotsWolleyCapped_enotsWolleyEquiv_symm {K : ℕ} (hK : 2 ≤ K)
    (x : (({1, 2} : Set ℕ) ∪ allowedRankSet K : Set ℕ)) :
    enotsWolleyCapped K ((enotsWolleyEquiv hK).symm x) = (x : ℕ) := by
  rw [← enotsWolleyEquiv_apply hK, Equiv.apply_symm_apply]

/-- Applying `(enotsWolleyEquiv hK).symm` to `⟨enotsWolleyCapped K n, hn⟩` recovers `n`. -/
@[simp, grind =]
theorem enotsWolleyEquiv_symm_apply_enotsWolleyCapped {K : ℕ} (hK : 2 ≤ K) (n : ℕ)
    (hn : enotsWolleyCapped K n ∈ (({1, 2} : Set ℕ) ∪ allowedRankSet K)) :
    (enotsWolleyEquiv hK).symm ⟨enotsWolleyCapped K n, hn⟩ = n :=
  (enotsWolleyEquiv hK).symm_apply_eq.mpr (Subtype.ext rfl)

/-- For `K ≥ 2`, any sequence `f : ℕ → ℕ` that is lexicographically earliest among all infinite
rank-`K` Enots--Wolley sequences has range `{1, 2} ∪ allowedRankSet K`. -/
theorem range_of_lex_earliest {K : ℕ} (hK : 2 ≤ K) {f : ℕ → ℕ}
    (hf : IsRankCappedEnotsWolleySeq K f)
    (hmin : ∀ g, IsRankCappedEnotsWolleySeq K g → ¬ Pi.Lex (· < ·) (· < ·) g f) :
    Set.range f = ({1, 2} : Set ℕ) ∪ allowedRankSet K := by
  rw [(eq_enotsWolleyCapped_iff_lex_earliest hK).mp ⟨hf, hmin⟩]
  exact range_enotsWolleyCapped hK

/-- Main theorem in global lexicographically-earliest form: for every fixed cap `K ≥ 2`, if `f` is
lexicographically earliest among all infinite rank-`K` Enots--Wolley sequences, then `f` is a
bijection from `Set.univ` onto `{1, 2} ∪ allowedRankSet K`. -/
theorem bijOn_of_lex_earliest {K : ℕ} (hK : 2 ≤ K) {f : ℕ → ℕ}
    (hf : IsRankCappedEnotsWolleySeq K f)
    (hmin : ∀ g, IsRankCappedEnotsWolleySeq K g → ¬ Pi.Lex (· < ·) (· < ·) g f) :
    Set.BijOn f Set.univ (({1, 2} : Set ℕ) ∪ allowedRankSet K) := by
  rw [(eq_enotsWolleyCapped_iff_lex_earliest hK).mp ⟨hf, hmin⟩]
  exact bijOn_enotsWolleyCapped hK

/-! ### Prime-power exclusion and concrete `K = 2, 3` instances -/

/-- For `K ≥ 2`, a nontrivial prime power `p ^ k` (`p` prime, `k ≥ 1`) occurs in
`enotsWolleyCapped K` if and only if `p = 2` and `k = 1`. -/
theorem prime_pow_mem_range_enotsWolleyCapped_iff {K p k : ℕ} (hK : 2 ≤ K) (hp : p.Prime)
    (hk : 1 ≤ k) :
    p ^ k ∈ Set.range (enotsWolleyCapped K) ↔ p = 2 ∧ k = 1 := by
  rw [mem_range_enotsWolleyCapped_iff hK]
  constructor
  · rintro (h1 | h2 | hA)
    · have hgt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
      omega
    · have hdvd : p ∣ 2 := h2 ▸ dvd_pow_self p (by omega)
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
      subst hp2
      exact ⟨rfl, Nat.pow_right_injective (by decide : 1 < 2) (by simpa using h2)⟩
    · have hcard := (mem_allowedRankSet.mp hA).2.1
      rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
        Nat.primeFactors_prime_pow (by omega) hp, Finset.card_singleton] at hcard
      omega
  · rintro ⟨rfl, rfl⟩
    simp

/-- For every cap `K ≥ 2`, the odd prime `3` never occurs in `enotsWolleyCapped K`. -/
theorem three_notMem_range_enotsWolleyCapped {K : ℕ} (hK : 2 ≤ K) :
    3 ∉ Set.range (enotsWolleyCapped K) := by
  have h := prime_pow_mem_range_enotsWolleyCapped_iff hK Nat.prime_three le_rfl
  simpa using mt h.mp (by decide)

/-- For every cap `K ≥ 2`, `4 = 2 ^ 2` never occurs in `enotsWolleyCapped K` (excluded by infinite
continuation). -/
theorem four_notMem_range_enotsWolleyCapped {K : ℕ} (hK : 2 ≤ K) :
    4 ∉ Set.range (enotsWolleyCapped K) := by
  have h := prime_pow_mem_range_enotsWolleyCapped_iff hK Nat.prime_two (by decide : 1 ≤ 2)
  simpa using mt h.mp (by decide)

private lemma isAllowedSupport_two_three {K : ℕ} (hK : 2 ≤ K) :
    IsAllowedSupport K {2, 3} := by
  refine isAllowedSupport_iff.mpr ⟨fun p hp ↦ ?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact Nat.prime_two
    · exact Nat.prime_three
  · simp [Finset.card_pair (by decide : (2 : ℕ) ≠ 3)]
  · simpa [Finset.card_pair (by decide : (2 : ℕ) ≠ 3)] using hK

private lemma isAllowedSupport_two_three_five {K : ℕ} (hK : 3 ≤ K) :
    IsAllowedSupport K {2, 3, 5} := by
  have hcard : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
  refine isAllowedSupport_iff.mpr ⟨fun p hp ↦ ?_, by omega, by omega⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact Nat.prime_two
  · exact Nat.prime_three
  · decide

private lemma primeFactors_twelve : (12 : ℕ).primeFactors = {2, 3} := by
  rw [show (12 : ℕ) = 2 ^ 2 * 3 from rfl, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Nat.prime_three.primeFactors,
    Finset.singleton_union]

private lemma primeFactors_thirty : (30 : ℕ).primeFactors = {2, 3, 5} := by
  have hp5 : Nat.Prime 5 := by decide
  rw [show (30 : ℕ) = 2 * (3 * 5) from rfl, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide), Nat.prime_two.primeFactors,
    Nat.prime_three.primeFactors, hp5.primeFactors, Finset.singleton_union,
    Finset.singleton_union]

/-- Concrete saturation instance at `K = 2`: the support `{2, 3}` is saturated in
`enotsWolleyCapped 2`. -/
theorem isSaturated_pair_two_three_two : IsSaturated 2 {2, 3} :=
  isSaturated_of_isAllowedSupport le_rfl (isAllowedSupport_two_three le_rfl)

/-- Concrete non-top-rank saturation instance at `K = 3`: the rank-`2` support `{2, 3}` is
saturated in `enotsWolleyCapped 3`. -/
theorem isSaturated_pair_two_three_three : IsSaturated 3 {2, 3} :=
  isSaturated_of_isAllowedSupport (by decide : 2 ≤ 3)
    (isAllowedSupport_two_three (by decide : 2 ≤ 3))

/-- Concrete rank-`3` saturation instance at `K = 3`: the support `{2, 3, 5}` is saturated in
`enotsWolleyCapped 3`. -/
theorem isSaturated_triple_two_three_five_three : IsSaturated 3 {2, 3, 5} :=
  isSaturated_of_isAllowedSupport (by decide : 2 ≤ 3) (isAllowedSupport_two_three_five le_rfl)

/-- Concrete occurrence at `K = 2`: `12 = 2 ^ 2 * 3` occurs in `enotsWolleyCapped 2`. -/
theorem twelve_mem_range_enotsWolleyCapped_two : 12 ∈ Set.range (enotsWolleyCapped 2) :=
  (isSaturated_iff.mp isSaturated_pair_two_three_two)
    (mem_exactSupportQueue.mpr ⟨by decide, primeFactors_twelve⟩)

/-- Concrete non-top-rank occurrence at `K = 3`: `12 = 2 ^ 2 * 3` occurs in
`enotsWolleyCapped 3`. -/
theorem twelve_mem_range_enotsWolleyCapped_three : 12 ∈ Set.range (enotsWolleyCapped 3) :=
  (isSaturated_iff.mp isSaturated_pair_two_three_three)
    (mem_exactSupportQueue.mpr ⟨by decide, primeFactors_twelve⟩)

/-- Concrete rank-`3` occurrence at `K = 3`: `30 = 2 * 3 * 5` occurs in `enotsWolleyCapped 3`. -/
theorem thirty_mem_range_enotsWolleyCapped_three : 30 ∈ Set.range (enotsWolleyCapped 3) :=
  (isSaturated_iff.mp isSaturated_triple_two_three_five_three)
    (mem_exactSupportQueue.mpr ⟨by decide, primeFactors_thirty⟩)

/-- Cap-sharpness witness: `30 = 2 * 3 * 5` has three distinct prime factors and therefore does not
occur in `enotsWolleyCapped 2`. -/
theorem thirty_notMem_range_enotsWolleyCapped_two : 30 ∉ Set.range (enotsWolleyCapped 2) := by
  rw [mem_range_enotsWolleyCapped_iff le_rfl]
  rintro (h1 | h2 | hA)
  · omega
  · omega
  · have hcard := (mem_allowedRankSet.mp hA).2.2
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, primeFactors_thirty] at hcard
    have hc3 : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
    omega

end EnotsWolley
