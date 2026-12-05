module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "Formal Foundations and
   Proof-Carrying Certificates for q-ary Covering Codes in Lean 4", arXiv:2606.09600 (v1),
   https://arxiv.org/abs/2606.09600v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09600.CoveringNumber

/-!
# Small and Boundary Exact Covering Numbers

Formalizes the elementary small-case and boundary covering-number certificates of Section 4
(`subsec:large-radius-covers`, `subsec:zero-radius-exactness`, `subsec:length-zero-one`,
`subsec:near-diameter-value`), Table 1 (`tab:edge-cases`), and the constant-symbol pigeonhole
upper bound of Table 5 row 1 (`tab:selected-db-certificates`) of Andreas Florath, *Formal
Foundations and Proof-Carrying Certificates for q-ary Covering Codes in Lean 4*
(`arXiv:2606.09600v1`), proved under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2606_09600.singleton_covers`,
  `Papers.arxiv_2606_09600.singleton_coversFinset`,
  `Papers.arxiv_2606_09600.largeRadiusUpper_valid`,
  `Papers.arxiv_2606_09600.largeRadiusLower_valid`,
  `Papers.arxiv_2606_09600.qaryKSpec_large_radius`.
* `Papers.arxiv_2606_09600.covers_zero_iff_univ_subset`,
  `Papers.arxiv_2606_09600.covers_zero_iff_eq_univ`,
  `Papers.arxiv_2606_09600.kSpec_zero_radius`,
  `Papers.arxiv_2606_09600.qaryKSpec_zero_radius`.
* `Papers.arxiv_2606_09600.qaryKSpec_length_zero`,
  `Papers.arxiv_2606_09600.qaryKSpec_length_one_zero`,
  `Papers.arxiv_2606_09600.qaryKSpec_length_one_pos`,
  `Papers.arxiv_2606_09600.qaryKSpec_length_one_empty`.
* `Papers.arxiv_2606_09600.constQaryWord`,
  `Papers.arxiv_2606_09600.constQaryCode`,
  `Papers.arxiv_2606_09600.card_constQaryCode`,
  `Papers.arxiv_2606_09600.constQaryCode_covers`,
  `Papers.arxiv_2606_09600.missing_symbol_lower_of_covers`,
  `Papers.arxiv_2606_09600.qaryKSpec_radius_nMinusOne`.
* `Papers.arxiv_2606_09600.constQaryCode_covers_of_pigeonhole`,
  `Papers.arxiv_2606_09600.constCodeUpper_valid`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 4, Table 1,
  Table 5 row 1.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

universe u v

section LargeRadiusCovers

variable {ι : Type u} [Fintype ι] {β : ι → Type v} [∀ i, DecidableEq (β i)]

/-- A singleton set-valued code covers the full Hamming space at radius `Fintype.card ι`. -/
theorem singleton_covers (c : Word ι β) :
    Covers ({c} : Set (Word ι β)) (Fintype.card ι) := by
  rw [covers_def]
  intro x
  exact ⟨c, Set.mem_singleton c, dist_le_card x c⟩

/-- A singleton finset code covers the full Hamming space at radius `Fintype.card ι`. -/
theorem singleton_coversFinset (c : Word ι β) :
    CoversFinset ({c} : Finset (Word ι β)) (Fintype.card ι) := by
  rw [coversFinset_def]
  intro x
  exact ⟨c, Finset.mem_singleton_self c, dist_le_card x c⟩

/-- Every nonempty set-valued code covers at every radius at least `Fintype.card ι`. -/
theorem covers_of_nonempty_of_card_le {C : Set (Word ι β)} (hC : C.Nonempty) {r : ℕ}
    (hr : Fintype.card ι ≤ r) : Covers C r := by
  obtain ⟨c, hc⟩ := hC
  exact covers_mono_code (Set.singleton_subset_iff.mpr hc)
    (covers_mono_radius hr (singleton_covers c))

/-- Every nonempty finset code covers at every radius at least `Fintype.card ι`. -/
theorem coversFinset_of_nonempty_of_card_le {C : Finset (Word ι β)} (hC : C.Nonempty) {r : ℕ}
    (hr : Fintype.card ι ≤ r) : CoversFinset C r := by
  obtain ⟨c, hc⟩ := hC
  exact coversFinset_mono_code (Finset.singleton_subset_iff.mpr hc)
    (coversFinset_mono_radius hr (singleton_coversFinset c))

/-- A singleton set-valued code covers at every radius at least `Fintype.card ι`. -/
theorem singleton_covers_of_card_le (c : Word ι β) {r : ℕ} (hr : Fintype.card ι ≤ r) :
    Covers ({c} : Set (Word ι β)) r :=
  covers_mono_radius hr (singleton_covers c)

/-- A singleton finset code covers at every radius at least `Fintype.card ι`. -/
theorem singleton_coversFinset_of_card_le (c : Word ι β) {r : ℕ} (hr : Fintype.card ι ≤ r) :
    CoversFinset ({c} : Finset (Word ι β)) r :=
  coversFinset_mono_radius hr (singleton_coversFinset c)

/-- Any nonempty finite word space admits the large-radius upper bound `1`. -/
theorem kUpper_one_of_nonempty [Nonempty (Word ι β)] {r : ℕ} (hr : Fintype.card ι ≤ r) :
    KUpper (ι := ι) (β := β) r 1 := by
  rw [kUpper_def]
  obtain ⟨c⟩ := ‹Nonempty (Word ι β)›
  exact ⟨{c}, by simp, singleton_coversFinset_of_card_le c hr⟩

/-- Any nonempty finite word space admits the universal lower bound `1` at every radius. -/
theorem kLower_one_of_nonempty [Nonempty (Word ι β)] (r : ℕ) :
    KLower (ι := ι) (β := β) r 1 := by
  rw [kLower_def]
  intro C hC
  rw [coversFinset_def] at hC
  obtain ⟨x⟩ := ‹Nonempty (Word ι β)›
  obtain ⟨c, hc, _⟩ := hC x
  exact Finset.card_pos.mpr ⟨c, hc⟩

/-- Exact covering number `1` for any nonempty finite word space at radius at least
`Fintype.card ι`. -/
theorem kSpec_large_radius [Nonempty (Word ι β)] {r : ℕ} (hr : Fintype.card ι ≤ r) :
    KSpec (ι := ι) (β := β) r 1 :=
  KSpec.ofUpperLower (kUpper_one_of_nonempty hr) (kLower_one_of_nonempty r)

/-- Large-radius upper bound `K_q(n, r) ≤ 1` when the ambient space is nonempty and `n ≤ r`. -/
theorem largeRadiusUpper_valid {q n r : ℕ} (hne : 0 < q ∨ n = 0) (hr : n ≤ r) :
    QaryKUpper q n r 1 := by
  obtain ⟨c⟩ := (qaryWord_nonempty_iff q n).mpr hne
  rw [qaryKUpper_def]
  refine ⟨{c}, by simp, singleton_coversFinset_of_card_le c ?_⟩
  simpa [Fintype.card_fin] using hr

/-- Nonemptiness lower bound `K_q(n, r) ≥ 1` whenever the ambient `q`-ary space is nonempty. -/
theorem largeRadiusLower_valid {q n r : ℕ} (hne : 0 < q ∨ n = 0) :
    QaryKLower q n r 1 := by
  obtain ⟨x⟩ := (qaryWord_nonempty_iff q n).mpr hne
  rw [qaryKLower_def]
  intro C hC
  rw [coversFinset_def] at hC
  obtain ⟨c, hc, _⟩ := hC x
  exact Finset.card_pos.mpr ⟨c, hc⟩

/-- Large-radius exactness `K_q(n, r) = 1` when `0 < q ∨ n = 0` and `n ≤ r`. -/
theorem qaryKSpec_large_radius {q n r : ℕ} (hne : 0 < q ∨ n = 0) (hr : n ≤ r) :
    QaryKSpec q n r 1 :=
  QaryKSpec.ofUpperLower (largeRadiusUpper_valid hne hr) (largeRadiusLower_valid hne)

end LargeRadiusCovers

section ZeroRadiusExactness

variable {ι : Type u} [Fintype ι] {β : ι → Type v} [∀ i, DecidableEq (β i)]

/-- A set-valued code covers at radius `0` iff it equals `Set.univ`. -/
theorem covers_set_zero_iff_eq_univ {C : Set (Word ι β)} :
    Covers C 0 ↔ C = Set.univ := by
  rw [covers_def, Set.eq_univ_iff_forall]
  constructor
  · intro h x
    obtain ⟨c, hc, hle⟩ := h x
    have h0 : dist x c = 0 := Nat.eq_zero_of_le_zero hle
    rw [dist_eq_zero_iff] at h0
    exact h0 ▸ hc
  · intro h x
    exact ⟨x, h x, by simp⟩

/-- A finset code covers at radius `0` iff it contains `Finset.univ`. -/
theorem covers_zero_iff_univ_subset [DecidableEq ι] [∀ i, Fintype (β i)]
    {C : Finset (Word ι β)} : CoversFinset C 0 ↔ Finset.univ ⊆ C := by
  rw [coversFinset_def]
  constructor
  · intro h x _
    obtain ⟨c, hc, hle⟩ := h x
    have h0 : dist x c = 0 := Nat.eq_zero_of_le_zero hle
    rw [dist_eq_zero_iff] at h0
    exact h0 ▸ hc
  · intro h x
    exact ⟨x, h (Finset.mem_univ x), by simp⟩

/-- A finset code covers at radius `0` iff it equals `Finset.univ`. -/
theorem covers_zero_iff_eq_univ [DecidableEq ι] [∀ i, Fintype (β i)]
    {C : Finset (Word ι β)} : CoversFinset C 0 ↔ C = Finset.univ :=
  covers_zero_iff_univ_subset.trans Finset.univ_subset_iff

/-- Radius-zero lower bound: every radius-`0` cover has cardinality at least
`Fintype.card (Word ι β)`. -/
theorem kLower_zero_radius [DecidableEq ι] [∀ i, Fintype (β i)] :
    KLower (ι := ι) (β := β) 0 (Fintype.card (Word ι β)) := by
  rw [kLower_def]
  intro C hC
  have hsub : Finset.univ ⊆ C := covers_zero_iff_univ_subset.mp hC
  simpa using Finset.card_le_card hsub

/-- Zero-radius exactness certificate for general finite word spaces. -/
theorem kSpec_zero_radius [DecidableEq ι] [∀ i, Fintype (β i)] :
    KSpec (ι := ι) (β := β) 0 (Fintype.card (Word ι β)) :=
  KSpec.ofUpperLower (kUpper_univ 0) kLower_zero_radius

/-- Zero-radius lower bound `K_q(n, 0) ≥ q ^ n` for all `q` and `n`. -/
theorem qaryKLower_zero_radius (q n : ℕ) : QaryKLower q n 0 (q ^ n) := by
  rw [qaryKLower_def]
  intro C hC
  have hsub : (Finset.univ : Finset (QaryWord q n)) ⊆ C :=
    covers_zero_iff_univ_subset.mp hC
  have hcard : (Finset.univ : Finset (QaryWord q n)).card ≤ C.card :=
    Finset.card_le_card hsub
  simpa [qaryWord_card] using hcard

/-- Zero-radius exactness `K_q(n, 0) = q ^ n` for all `q` and `n`. -/
theorem qaryKSpec_zero_radius (q n : ℕ) : QaryKSpec q n 0 (q ^ n) :=
  QaryKSpec.ofUpperLower (trivialUpper_valid q n 0) (qaryKLower_zero_radius q n)

end ZeroRadiusExactness

section LengthZeroAndOne

/-- Length-zero exactness `K_q(0, r) = 1` for all `q` and `r`, including `q = 0`. -/
theorem qaryKSpec_length_zero (q r : ℕ) : QaryKSpec q 0 r 1 :=
  qaryKSpec_large_radius (Or.inr rfl) (Nat.zero_le r)

/-- Length-one, radius-zero exactness `K_q(1, 0) = q` for all `q`. -/
theorem qaryKSpec_length_one_zero (q : ℕ) : QaryKSpec q 1 0 q := by
  simpa [pow_one] using qaryKSpec_zero_radius q 1

/-- Length-one, positive-radius exactness `K_q(1, r) = 1` for `0 < q` and `1 ≤ r`. -/
theorem qaryKSpec_length_one_pos {q r : ℕ} (hq : 0 < q) (hr : 1 ≤ r) :
    QaryKSpec q 1 r 1 :=
  qaryKSpec_large_radius (Or.inl hq) hr

/-- Length-one, empty-alphabet exactness `K_0(1, r) = 0` for all `r`. -/
theorem qaryKSpec_length_one_empty (r : ℕ) : QaryKSpec 0 1 r 0 :=
  qaryKSpec_empty_space Nat.one_pos r

end LengthZeroAndOne

section NearDiameterValue

/-- Constant `q`-ary word of length `n` taking value `a` at every coordinate. -/
def constQaryWord (q n : ℕ) (a : Fin q) : QaryWord q n :=
  fun _ ↦ a

/-- Definitional expansion of `constQaryWord`. -/
theorem constQaryWord_def (q n : ℕ) (a : Fin q) :
    constQaryWord q n a = fun _ ↦ a := by rfl

/-- Coordinate evaluation of `constQaryWord`. -/
@[simp, grind =]
theorem constQaryWord_apply (q n : ℕ) (a : Fin q) (i : Fin n) :
    constQaryWord q n a i = a := by rfl

/-- The constant-word embedding is injective whenever the word length is positive. -/
theorem constQaryWord_injective {q n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (constQaryWord q n) := by
  intro a b hab
  have h0 := congrFun hab ⟨0, hn⟩
  simpa using h0

/-- The finite code consisting of all constant `q`-ary words of length `n`. -/
def constQaryCode (q n : ℕ) : Finset (QaryWord q n) :=
  Finset.univ.image (constQaryWord q n)

/-- Definitional expansion of `constQaryCode`. -/
theorem constQaryCode_def (q n : ℕ) :
    constQaryCode q n = Finset.univ.image (constQaryWord q n) := by rfl

/-- Membership characterization for `constQaryCode`. -/
@[simp, grind =]
theorem mem_constQaryCode_iff {q n : ℕ} {x : QaryWord q n} :
    x ∈ constQaryCode q n ↔ ∃ a : Fin q, constQaryWord q n a = x := by
  rw [constQaryCode_def]
  simp

/-- Every constant word belongs to `constQaryCode`. -/
theorem constQaryWord_mem_constQaryCode (q n : ℕ) (a : Fin q) :
    constQaryWord q n a ∈ constQaryCode q n :=
  mem_constQaryCode_iff.mpr ⟨a, rfl⟩

/-- Upper bound on the cardinality of `constQaryCode`. -/
theorem card_constQaryCode_le (q n : ℕ) : (constQaryCode q n).card ≤ q := by
  rw [constQaryCode_def]
  exact Finset.card_image_le.trans (by simp)

/-- For `1 ≤ n`, `constQaryCode q n` has cardinality `q`. -/
theorem card_constQaryCode {q n : ℕ} (hn : 1 ≤ n) :
    (constQaryCode q n).card = q := by
  rw [constQaryCode_def, Finset.card_image_of_injective _ (constQaryWord_injective hn)]
  simp

/-- Hamming distance from `x` to `constQaryWord q n a` counts coordinates different from `a`. -/
theorem dist_constQaryWord_eq_card_filter_ne {q n : ℕ} (x : QaryWord q n) (a : Fin q) :
    dist x (constQaryWord q n a) = (Finset.univ.filter fun i : Fin n ↦ x i ≠ a).card := by
  simp [dist_eq_card_filter]

/-- For `1 ≤ n`, `constQaryCode q n` covers at radius `n - 1`. -/
theorem constQaryCode_covers {q n : ℕ} (hn : 1 ≤ n) :
    CoversFinset (constQaryCode q n) (n - 1) := by
  rw [coversFinset_def]
  intro x
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨constQaryWord q n (x i₀), constQaryWord_mem_constQaryCode q n (x i₀), ?_⟩
  rw [dist_constQaryWord_eq_card_filter_ne]
  have hss : (Finset.univ.filter fun i : Fin n ↦ x i ≠ x i₀) ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro heq
    have hmem : i₀ ∈ (Finset.univ.filter fun i : Fin n ↦ x i ≠ x i₀) := by
      rw [heq]
      exact Finset.mem_univ i₀
    simp at hmem
  have hlt : (Finset.univ.filter fun i : Fin n ↦ x i ≠ x i₀).card <
      (Finset.univ : Finset (Fin n)).card :=
    Finset.card_lt_card hss
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  exact Nat.le_sub_one_of_lt hlt

/-- Near-diameter upper bound `K_q(n, n - 1) ≤ q` for `1 ≤ n`. -/
theorem radiusNMinusOneUpper_valid {q n : ℕ} (hn : 1 ≤ n) :
    QaryKUpper q n (n - 1) q := by
  rw [qaryKUpper_def]
  exact ⟨constQaryCode q n, (card_constQaryCode hn).le, constQaryCode_covers hn⟩

/-- Missing-symbol lower bound: for `1 ≤ n`, any radius-`(n - 1)` cover has at least `q`
codewords. -/
theorem missing_symbol_lower_of_covers {q n : ℕ} (hn : 1 ≤ n)
    {C : Finset (QaryWord q n)} (hC : CoversFinset C (n - 1)) : q ≤ C.card := by
  by_contra! hcard
  have hmiss : ∀ i : Fin n, ∃ a : Fin q, a ∉ C.image fun c ↦ c i := by
    intro i
    have himg : (C.image fun c : QaryWord q n ↦ c i).card <
        (Finset.univ : Finset (Fin q)).card := by
      have hle : (C.image fun c : QaryWord q n ↦ c i).card ≤ C.card :=
        Finset.card_image_le
      simpa using lt_of_le_of_lt hle hcard
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
    exact ⟨a, ha⟩
  choose x hx using hmiss
  rw [coversFinset_def] at hC
  obtain ⟨c, hc, hdist⟩ := hC x
  have hne : ∀ i : Fin n, x i ≠ c i := by
    intro i heq
    apply hx i
    exact Finset.mem_image.mpr ⟨c, hc, heq.symm⟩
  have hfull : (Finset.univ.filter fun i : Fin n ↦ x i ≠ c i) = Finset.univ := by
    ext i
    simp [hne i]
  rw [dist_eq_card_filter, hfull, Finset.card_univ, Fintype.card_fin] at hdist
  omega

/-- Near-diameter lower bound `K_q(n, n - 1) ≥ q` for `1 ≤ n`. -/
theorem radiusNMinusOneLower_valid {q n : ℕ} (hn : 1 ≤ n) :
    QaryKLower q n (n - 1) q := by
  rw [qaryKLower_def]
  intro C hC
  exact missing_symbol_lower_of_covers hn hC

/-- Near-diameter exactness `K_q(n, n - 1) = q` for `1 ≤ n`. -/
theorem qaryKSpec_radius_nMinusOne {q n : ℕ} (hn : 1 ≤ n) :
    QaryKSpec q n (n - 1) q :=
  QaryKSpec.ofUpperLower (radiusNMinusOneUpper_valid hn) (radiusNMinusOneLower_valid hn)

end NearDiameterValue

section ConstantCodePigeonhole

/-- Constant-symbol pigeonhole covering lemma: whenever `q * (n - r - 1) < n`, the constant code
`constQaryCode q n` covers the `q`-ary length-`n` Hamming space at radius `r`. -/
theorem constQaryCode_covers_of_pigeonhole {q n r : ℕ} (hpig : q * (n - r - 1) < n) :
    CoversFinset (constQaryCode q n) r := by
  rw [coversFinset_def]
  intro x
  let fiber (a : Fin q) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ x i = a
  have hsum : ∑ a : Fin q, (fiber a).card = n := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin q)))
      (f := x) (fun i _ ↦ Finset.mem_coe.mpr (Finset.mem_univ (x i)))
    simpa [fiber] using hfib.symm
  have hex : ∃ a : Fin q, n - r - 1 < (fiber a).card := by
    by_contra! hle
    have hsum_le : ∑ a : Fin q, (fiber a).card ≤ ∑ _a : Fin q, (n - r - 1) :=
      Finset.sum_le_sum fun a _ ↦ hle a
    have hconst : ∑ _a : Fin q, (n - r - 1) = q * (n - r - 1) := by
      simp [Finset.sum_const]
    omega
  obtain ⟨a, ha⟩ := hex
  refine ⟨constQaryWord q n a, constQaryWord_mem_constQaryCode q n a, ?_⟩
  have hpart : (fiber a).card + (Finset.univ.filter fun i : Fin n ↦ x i ≠ a).card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i : Fin n ↦ x i = a)
    simpa [fiber] using h
  rw [dist_constQaryWord_eq_card_filter_ne]
  omega

/-- Constant-symbol pigeonhole upper bound: whenever `q * (n - r - 1) < n`, `K_q(n, r) ≤ q`. -/
theorem constCodeUpper_valid {q n r : ℕ} (hpig : q * (n - r - 1) < n) :
    QaryKUpper q n r q := by
  rw [qaryKUpper_def]
  exact ⟨constQaryCode q n, card_constQaryCode_le q n, constQaryCode_covers_of_pigeonhole hpig⟩

end ConstantCodePigeonhole

section CanonicalBridges

/-- Canonical `TauCeti.minCoveringCard` version of zero-radius exactness for `1 ≤ q`. -/
theorem minCoveringCard_zero_radius {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    TauCeti.minCoveringCard q n 0 = q ^ n :=
  (qaryKSpec_iff_minCoveringCard_eq hq n 0 (q ^ n)).mp (qaryKSpec_zero_radius q n)

/-- Canonical `TauCeti.minCoveringCard` version of near-diameter exactness for `1 ≤ q` and
`1 ≤ n`. -/
theorem minCoveringCard_radius_nMinusOne {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    TauCeti.minCoveringCard q n (n - 1) = q :=
  (qaryKSpec_iff_minCoveringCard_eq hq n (n - 1) q).mp (qaryKSpec_radius_nMinusOne hn)

/-- Canonical `TauCeti.minCoveringCard` version of the constant-symbol pigeonhole upper bound for
`1 ≤ q`. -/
theorem minCoveringCard_le_of_pigeonhole {q n r : ℕ} (hq : 1 ≤ q)
    (hpig : q * (n - r - 1) < n) : TauCeti.minCoveringCard q n r ≤ q :=
  (qaryKUpper_iff_minCoveringCard_le hq n r q).mp (constCodeUpper_valid hpig)

end CanonicalBridges

end Papers.arxiv_2606_09600
