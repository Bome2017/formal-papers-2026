module

public import Papers.arxiv_2608_17606.PrefixParity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weight Spectrum and Balanced Binary Delannoy--Steinhaus Triangles

Formalizes Section 4 (through Subsection 4.1) of Hacène Belbachir and Randa Ouchene,
*Delannoy--Steinhaus triangles over $\mathbb{Z}/2\mathbb{Z}$: weight spectrum, balanced
triangles, and extremal values* (`main.tex`):

1. **Weight spectrum and exact multiplicities (`weightSpectrum`, `zeroCountSolutions`,
   `card_filter_zeroCount_prefixParity_eq`, `weightSpectrum_eq`, `card_filter_weight_eq`)**:
   proves that the set of attainable weights $\mathcal{W}_n$ equals
   $\{z(n + 1 - z) : 1 \le z \le n + 1\}$, that exactly $\binom{n}{z - 1}$ binary sequences of
   length $n$ have $z$ zeros in their prefix-parity sequence, and that the multiplicity of weight
   $w$ is $\sum_{z \in \mathcal{Z}_n(w)} \binom{n}{z - 1}$.
2. **Balanced triangles (`exists_balanced_triangle_iff_isSquare`,
   `isBalanced_triangle_iff_zeroCount_of_sq`, `card_filter_isBalanced_of_sq`,
   `card_filter_isBalanced_eq`)**: proves that a balanced triangle of order $n$ exists if and only
   if $n + 1 = q^2$ is a perfect square, characterizes balanced generators by
   $z = (q^2 \pm q) / 2$, and establishes the exact count $\binom{q^2}{(q^2 - q) / 2}$.
3. **Concrete verification**: validates balanced and non-balanced counts on $n = 2$, $n = 3$, and
   $n = 8$.

## Main declarations

- `Papers.arxiv_2608_17606.weightSpectrum`, `weightSpectrum_def`,
  `mem_weightSpectrum_iff_exists_seq`, `mem_weightSpectrum_iff`, `weightSpectrum_eq`.
- `Papers.arxiv_2608_17606.zeroCountSolutions`, `zeroCountSolutions_def`,
  `mem_zeroCountSolutions_iff`, `card_filter_zeroCount_prefixParity_eq`,
  `card_filter_weight_eq`.
- `Papers.arxiv_2608_17606.exists_balanced_triangle_iff_isSquare`,
  `exists_balanced_triangle_iff_exists_sq`, `isBalanced_triangle_iff_zeroCount_of_sq`,
  `card_filter_isBalanced_of_sq`, `card_filter_isBalanced_eq`.

## Source correspondence

- `main.tex`, Section 4 and Subsection 4.1:
  - Definition of $\mathcal{W}_n$: `weightSpectrum`.
  - Theorem 4.1, Equation (5): `weightSpectrum_eq`,
    `card_filter_zeroCount_prefixParity_eq`, `zeroCountSolutions`, `card_filter_weight_eq`.
  - Corollary 4.2, Equation (6):
    `exists_balanced_triangle_iff_isSquare`, `isBalanced_triangle_iff_zeroCount_of_sq`,
    `card_filter_isBalanced_of_sq`, `card_filter_isBalanced_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2608_17606

private lemma zmod_two_cases_spec (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Weight spectrum and prefix-parity class enumeration -/

/-- The spectrum `W_n` of attainable weights `|D(X)|` over all binary generating sequences
`X : Fin n → ZMod 2`. -/
def weightSpectrum (n : ℕ) : Finset ℕ :=
  Finset.univ.image (weight (n := n))

/-- Definitional unfolding lemma for `weightSpectrum`. -/
theorem weightSpectrum_def (n : ℕ) :
    weightSpectrum n = Finset.univ.image (weight (n := n)) :=
  rfl

/-- Membership in `weightSpectrum n` expressed via generating sequences. -/
theorem mem_weightSpectrum_iff_exists_seq {n w : ℕ} :
    w ∈ weightSpectrum n ↔ ∃ X : Fin n → ZMod 2, weight X = w := by
  simp [weightSpectrum_def]

/-- The set `Z_n(w)` of admissible zero counts `z ∈ [1, n + 1]` in the prefix-parity sequence
realizing weight `w = z * (n + 1 - z)`. -/
def zeroCountSolutions (n w : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (n + 1)).filter fun z ↦ z * (n + 1 - z) = w

/-- Definitional unfolding lemma for `zeroCountSolutions`. -/
theorem zeroCountSolutions_def (n w : ℕ) :
    zeroCountSolutions n w = (Finset.Icc 1 (n + 1)).filter fun z ↦ z * (n + 1 - z) = w :=
  rfl

/-- Membership characterization for `zeroCountSolutions`. -/
@[simp, grind =]
theorem mem_zeroCountSolutions_iff {n w z : ℕ} :
    z ∈ zeroCountSolutions n w ↔ 1 ≤ z ∧ z ≤ n + 1 ∧ z * (n + 1 - z) = w := by
  simp [zeroCountSolutions_def, Finset.mem_Icc, and_assoc]

/-- Computable decidability of `IsBalanced` via `isBalanced_iff_four_mul_triangleWeight`. -/
instance instDecidableIsBalanced {n : ℕ} (T : TriangleIndex n → ZMod 2) :
    Decidable (IsBalanced T) :=
  decidable_of_iff (4 * triangleWeight T = n * (n + 1))
    (isBalanced_iff_four_mul_triangleWeight T).symm

private def zeroSupport {n : ℕ} (P : { P : Fin (n + 1) → ZMod 2 // P 0 = 0 }) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ P.1 i.succ = 0

private def zeroSupportEquiv (n : ℕ) :
    { P : Fin (n + 1) → ZMod 2 // P 0 = 0 } ≃ Finset (Fin n) where
  toFun := zeroSupport
  invFun S := ⟨Fin.cases 0 (fun i ↦ if i ∈ S then 0 else 1), rfl⟩
  left_inv P := Subtype.ext <| funext fun r ↦ by
    cases r using Fin.cases with
    | zero => exact P.2.symm
    | succ i =>
      dsimp [zeroSupport]
      rcases zmod_two_cases_spec (P.1 i.succ) with h | h
      · simp [h]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
        decide
  right_inv S := by
    ext i
    simp only [zeroSupport, Fin.cases_succ]
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [ite_eq_left_iff, Finset.mem_filter, Finset.mem_univ, true_and, hi]
      decide

private lemma zeroCount_eq_card_zeroSupport_add_one {n : ℕ}
    (P : { P : Fin (n + 1) → ZMod 2 // P 0 = 0 }) :
    zeroCount P.1 = (zeroSupport P).card + 1 := by
  rw [zeroCount_def]
  let s : Finset (Fin (n + 1)) := Finset.univ.filter fun r ↦ P.1 r = 0
  have h0 : (0 : Fin (n + 1)) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, P.2⟩
  have hmap : s.erase 0 = (zeroSupport P).map (Fin.succEmb n) := by
    ext r
    simp only [s, zeroSupport, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Fin.succEmb]
    cases r using Fin.cases with
    | zero =>
      simp only [ne_eq, not_true_eq_false, false_and, false_iff, not_exists, not_and]
      intro i _
      exact Fin.succ_ne_zero i
    | succ i =>
      simp only [Function.Embedding.coeFn_mk, Fin.succ_inj]
      constructor
      · intro hi
        exact ⟨i, hi.2, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Fin.succ_ne_zero j, hj⟩
  have hcard := Finset.card_erase_add_one h0
  rw [hmap, Finset.card_map] at hcard
  exact hcard.symm

/-- For every `1 ≤ z`, the number of binary sequences `X : Fin n → ZMod 2` whose prefix-parity
sequence contains exactly `z` zeros equals `n.choose (z - 1)`. -/
theorem card_filter_zeroCount_prefixParity_eq {n z : ℕ} (hz1 : 1 ≤ z) :
    (Finset.univ.filter fun X : Fin n → ZMod 2 ↦ zeroCount (prefixParity X) = z).card =
      n.choose (z - 1) := by
  let e : (Fin n → ZMod 2) ≃ Finset (Fin n) := (prefixParityEquiv n).trans (zeroSupportEquiv n)
  have hcard_pow : (Finset.powersetCard (z - 1) (Finset.univ : Finset (Fin n))).card =
      n.choose (z - 1) := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard_pow]
  refine Finset.card_bij (fun X _ ↦ e X) ?_ ?_ ?_
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
    have hsupp := zeroCount_eq_card_zeroSupport_add_one (prefixParityEquiv n X)
    have hpe : (prefixParityEquiv n X).1 = prefixParity X := prefixParityEquiv_apply n X
    have he_eq : e X = zeroSupport (prefixParityEquiv n X) := rfl
    rw [Finset.mem_powersetCard, he_eq]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [hpe] at hsupp
    omega
  · intro X₁ _ X₂ _ h
    exact e.injective h
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
    have hsupp := zeroCount_eq_card_zeroSupport_add_one (prefixParityEquiv n (e.symm S))
    have hpe : (prefixParityEquiv n (e.symm S)).1 = prefixParity (e.symm S) :=
      prefixParityEquiv_apply n (e.symm S)
    have he_eq : zeroSupport (prefixParityEquiv n (e.symm S)) = e (e.symm S) := rfl
    rw [he_eq, e.apply_symm_apply, hpe] at hsupp
    omega

/-- Membership characterization for `weightSpectrum n`: `w` is an attainable weight if and only if
`w = z * (n + 1 - z)` for some `1 ≤ z ≤ n + 1`. -/
theorem mem_weightSpectrum_iff {n w : ℕ} :
    w ∈ weightSpectrum n ↔ ∃ z : ℕ, 1 ≤ z ∧ z ≤ n + 1 ∧ z * (n + 1 - z) = w := by
  rw [mem_weightSpectrum_iff_exists_seq]
  constructor
  · rintro ⟨X, rfl⟩
    exact ⟨zeroCount (prefixParity X), one_le_zeroCount_prefixParity X,
      zeroCount_le (prefixParity X), (weight_eq_zeroCount_mul X).symm⟩
  · rintro ⟨z, hz1, hzn, rfl⟩
    have hpos : 0 < (Finset.univ.filter fun X : Fin n → ZMod 2 ↦
        zeroCount (prefixParity X) = z).card := by
      rw [card_filter_zeroCount_prefixParity_eq hz1]
      exact Nat.choose_pos (by omega)
    obtain ⟨X, hX⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hX
    exact ⟨X, by rw [weight_eq_zeroCount_mul, hX.2]⟩

/-- Complete spectrum theorem: `W_n = {z * (n + 1 - z) : 1 ≤ z ≤ n + 1}`. -/
theorem weightSpectrum_eq (n : ℕ) :
    weightSpectrum n = (Finset.Icc 1 (n + 1)).image fun z ↦ z * (n + 1 - z) := by
  ext w
  rw [mem_weightSpectrum_iff, Finset.mem_image]
  simp [Finset.mem_Icc, and_assoc]

/-- Exact weight multiplicity formula: the number of binary sequences of length `n` whose triangle
has weight `w` equals `∑ z ∈ zeroCountSolutions n w, n.choose (z - 1)`. -/
theorem card_filter_weight_eq (n w : ℕ) :
    (Finset.univ.filter fun X : Fin n → ZMod 2 ↦ weight X = w).card =
      ∑ z ∈ zeroCountSolutions n w, n.choose (z - 1) := by
  have hmaps : ∀ X ∈ Finset.univ.filter (fun X : Fin n → ZMod 2 ↦ weight X = w),
      zeroCount (prefixParity X) ∈ zeroCountSolutions n w := by
    intro X hX
    rw [Finset.mem_filter] at hX
    rw [mem_zeroCountSolutions_iff]
    refine ⟨one_le_zeroCount_prefixParity X, zeroCount_le (prefixParity X), ?_⟩
    rw [← weight_eq_zeroCount_mul, hX.2]
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [mem_zeroCountSolutions_iff] at hz
  have hfilt :
      ((Finset.univ.filter fun X : Fin n → ZMod 2 ↦ weight X = w).filter
        fun X ↦ zeroCount (prefixParity X) = z) =
      Finset.univ.filter fun X : Fin n → ZMod 2 ↦ zeroCount (prefixParity X) = z := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ h.2
    · intro hxz
      refine ⟨?_, hxz⟩
      rw [weight_eq_zeroCount_mul, hxz, hz.2.2]
  rw [hfilt, card_filter_zeroCount_prefixParity_eq hz.1]

/-! ### Balanced Delannoy--Steinhaus triangles -/

private lemma four_mul_mul_compl_eq_iff (M z : ℕ) (hM : 1 ≤ M) (hz : z ≤ M) :
    4 * (z * (M - z)) = (M - 1) * M ↔ (2 * (z : ℤ) - (M : ℤ)) ^ 2 = (M : ℤ) := by
  zify [hM, hz]
  constructor <;> intro h <;> nlinarith

private lemma isBalanced_triangle_iff_sq_sub (n : ℕ) (X : Fin n → ZMod 2) :
    IsBalanced (triangle X) ↔
      (2 * (zeroCount (prefixParity X) : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2 = ((n + 1 : ℕ) : ℤ) := by
  rw [isBalanced_iff_four_mul_triangleWeight, show triangleWeight (triangle X) = weight X from rfl,
    weight_eq_zeroCount_mul]
  have hz : zeroCount (prefixParity X) ≤ n + 1 := zeroCount_le (prefixParity X)
  have hiff := four_mul_mul_compl_eq_iff (n + 1) (zeroCount (prefixParity X)) (Nat.succ_pos n) hz
  simpa [Nat.mul_comm] using hiff

private lemma two_dvd_sq_sub_self (q : ℕ) : 2 ∣ q ^ 2 - q := by
  have hmul : q ^ 2 - q = q * (q - 1) := by
    cases q with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel, sq, Nat.mul_succ]
      omega
  have hpar : Even (q * (q - 1)) := by
    rcases Nat.even_or_odd q with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k * (q - 1), ?_⟩
      rw [hk]
      ring
    · refine ⟨q * k, ?_⟩
      have hq1 : q - 1 = 2 * k := by omega
      rw [hq1]
      ring
  rw [hmul]
  exact even_iff_two_dvd.mp hpar

private lemma two_dvd_sq_add_self (q : ℕ) : 2 ∣ q ^ 2 + q := by
  have hev : Even (q * (q + 1)) := Nat.even_mul_succ_self q
  have hmul : q ^ 2 + q = q * (q + 1) := by ring
  rw [hmul]
  exact even_iff_two_dvd.mp hev

/-- Characterization of balanced triangles when `n + 1 = q ^ 2`: `D(X)` is balanced if and only
if the prefix-parity sequence of `X` has `(q ^ 2 - q) / 2` or `(q ^ 2 + q) / 2` zeros. -/
theorem isBalanced_triangle_iff_zeroCount_of_sq {n q : ℕ} (hsq : n + 1 = q ^ 2)
    (X : Fin n → ZMod 2) :
    IsBalanced (triangle X) ↔
      zeroCount (prefixParity X) = (q ^ 2 - q) / 2 ∨
        zeroCount (prefixParity X) = (q ^ 2 + q) / 2 := by
  rw [isBalanced_triangle_iff_sq_sub, hsq]
  have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) q
  have hdiv_sub : 2 * ((q ^ 2 - q) / 2) = q ^ 2 - q :=
    Nat.mul_div_cancel' (two_dvd_sq_sub_self q)
  have hdiv_add : 2 * ((q ^ 2 + q) / 2) = q ^ 2 + q :=
    Nat.mul_div_cancel' (two_dvd_sq_add_self q)
  push_cast
  have hsq_eq : (2 * (zeroCount (prefixParity X) : ℤ) - (q : ℤ) ^ 2) ^ 2 = (q : ℤ) ^ 2 ↔
      2 * (zeroCount (prefixParity X) : ℤ) - (q : ℤ) ^ 2 = (q : ℤ) ∨
        2 * (zeroCount (prefixParity X) : ℤ) - (q : ℤ) ^ 2 = -(q : ℤ) :=
    sq_eq_sq_iff_eq_or_eq_neg
  rw [hsq_eq]
  have hq2_int : ((q ^ 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 := by push_cast; rfl
  have hsub_int : (2 * ((q ^ 2 - q) / 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 - q := by
    zify [hq_le]
    exact_mod_cast hdiv_sub
  have hadd_int : (2 * ((q ^ 2 + q) / 2 : ℕ) : ℤ) = (q : ℤ) ^ 2 + q := by
    exact_mod_cast hdiv_add
  omega

/-- Existence of a balanced Delannoy--Steinhaus triangle of order `n` is equivalent to `n + 1`
being a perfect square. -/
theorem exists_balanced_triangle_iff_isSquare (n : ℕ) :
    (∃ X : Fin n → ZMod 2, IsBalanced (triangle X)) ↔ IsSquare (n + 1) := by
  constructor
  · rintro ⟨X, hX⟩
    rw [isBalanced_triangle_iff_sq_sub] at hX
    let zint : ℤ := 2 * (zeroCount (prefixParity X) : ℤ) - ((n + 1 : ℕ) : ℤ)
    have hnat : zint.natAbs ^ 2 = n + 1 := by
      have hz_sq : (zint.natAbs : ℤ) ^ 2 = ((n + 1 : ℕ) : ℤ) := by
        rw [Int.natAbs_sq]
        exact hX
      exact_mod_cast hz_sq
    exact ⟨zint.natAbs, by rw [← sq, hnat]⟩
  · rintro ⟨q, hq⟩
    have hsq : n + 1 = q ^ 2 := by rw [hq, sq]
    have hq_pos : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hpos
      · simp at hsq
      · exact hpos
    let zp : ℕ := (q ^ 2 + q) / 2
    have hdiv_add : 2 * zp = q ^ 2 + q := Nat.mul_div_cancel' (two_dvd_sq_add_self q)
    have hzp1 : 1 ≤ zp := by
      have hq2 : q ≤ q ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) q
      omega
    have hpos : 0 < (Finset.univ.filter fun X : Fin n → ZMod 2 ↦
        zeroCount (prefixParity X) = zp).card := by
      rw [card_filter_zeroCount_prefixParity_eq hzp1]
      have hq2 : q ≤ q ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) q
      exact Nat.choose_pos (by omega)
    obtain ⟨X, hX⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hX
    refine ⟨X, (isBalanced_triangle_iff_zeroCount_of_sq hsq X).mpr (Or.inr hX.2)⟩

/-- Existence of a balanced Delannoy--Steinhaus triangle of order `n` expressed as
`∃ q, n + 1 = q ^ 2`. -/
theorem exists_balanced_triangle_iff_exists_sq (n : ℕ) :
    (∃ X : Fin n → ZMod 2, IsBalanced (triangle X)) ↔ ∃ q : ℕ, n + 1 = q ^ 2 := by
  rw [exists_balanced_triangle_iff_isSquare, isSquare_iff_exists_sq]

/-- Exact count of balanced-triangle generators when `n + 1 = q ^ 2`: there are
`(q ^ 2).choose ((q ^ 2 - q) / 2)` binary sequences `X : Fin n → ZMod 2` generating a balanced
triangle. -/
theorem card_filter_isBalanced_of_sq {n q : ℕ} (hsq : n + 1 = q ^ 2) :
    (Finset.univ.filter fun X : Fin n → ZMod 2 ↦ IsBalanced (triangle X)).card =
      (q ^ 2).choose ((q ^ 2 - q) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hq1 : q = 1 := by nlinarith
    subst hq1
    decide
  · have hq2 : 2 ≤ q := by nlinarith
    let zm : ℕ := (q ^ 2 - q) / 2
    let zp : ℕ := (q ^ 2 + q) / 2
    have hdiv_sub : 2 * zm = q ^ 2 - q := Nat.mul_div_cancel' (two_dvd_sq_sub_self q)
    have hdiv_add : 2 * zp = q ^ 2 + q := Nat.mul_div_cancel' (two_dvd_sq_add_self q)
    have hq_le : q ≤ q ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) q
    have hq_sub_ge : 2 ≤ q ^ 2 - q := by
      zify [hq_le]
      nlinarith
    have hzm1 : 1 ≤ zm := by omega
    have hzm_lt_zp : zm < zp := by omega
    have hsum_z : zm + zp = n + 1 := by omega
    let fm : Finset (Fin n → ZMod 2) :=
      Finset.univ.filter fun X ↦ zeroCount (prefixParity X) = zm
    let fp : Finset (Fin n → ZMod 2) :=
      Finset.univ.filter fun X ↦ zeroCount (prefixParity X) = zp
    have hunion :
        (Finset.univ.filter fun X : Fin n → ZMod 2 ↦ IsBalanced (triangle X)) = fm ∪ fp := by
      ext X
      simp only [fm, fp, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact isBalanced_triangle_iff_zeroCount_of_sq hsq X
    have hdisj : Disjoint fm fp := by
      rw [Finset.disjoint_left]
      intro X hXm hXp
      simp only [fm, fp, Finset.mem_filter, Finset.mem_univ, true_and] at hXm hXp
      omega
    have hcm : fm.card = n.choose (zm - 1) := card_filter_zeroCount_prefixParity_eq hzm1
    have hcp : fp.card = n.choose (zp - 1) := card_filter_zeroCount_prefixParity_eq (by omega)
    have hzp_symm : zp - 1 = n - zm := by omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcm, hcp, hzp_symm,
      Nat.choose_symm (by omega : zm ≤ n)]
    have hpascal : n.choose (zm - 1) + n.choose zm = (n + 1).choose zm := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hzm1
      rw [hm, Nat.add_sub_cancel]
      simpa [Nat.add_comm] using (Nat.choose_succ_succ n m).symm
    rw [hpascal, hsq]

/-- Closed-form count of binary sequences of length `n` generating a balanced Delannoy--Steinhaus
triangle: `(n + 1).choose ((n + 1 - Nat.sqrt (n + 1)) / 2)` if `n + 1` is a square, and `0`
otherwise. -/
theorem card_filter_isBalanced_eq (n : ℕ) :
    (Finset.univ.filter fun X : Fin n → ZMod 2 ↦ IsBalanced (triangle X)).card =
      if IsSquare (n + 1) then (n + 1).choose ((n + 1 - Nat.sqrt (n + 1)) / 2) else 0 := by
  by_cases hsq : IsSquare (n + 1)
  · simp only [hsq, ↓reduceIte]
    obtain ⟨q, hq⟩ := hsq
    have hq_sq : n + 1 = q ^ 2 := by rw [hq, sq]
    have hsqrt : Nat.sqrt (n + 1) = q := by rw [hq, Nat.sqrt_eq]
    rw [hsqrt, hq_sq]
    exact card_filter_isBalanced_of_sq hq_sq
  · simp only [hsq, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro X hX
    rw [Finset.mem_filter] at hX
    exact hsq ((exists_balanced_triangle_iff_isSquare n).mp ⟨X, hX.2⟩)

/-! ### Concrete spectrum and balanced-triangle witnesses -/

/-- The length-`3` sequence `(1, 0, 0)` generates a balanced triangle of weight `3`. -/
theorem isBalanced_example_three :
    IsBalanced (triangle (![1, 0, 0] : Fin 3 → ZMod 2)) ∧
      weight (![1, 0, 0] : Fin 3 → ZMod 2) = 3 := by
  decide

/-- For `n = 2`, there are no balanced Delannoy--Steinhaus triangles. -/
theorem card_filter_isBalanced_two :
    (Finset.univ.filter fun X : Fin 2 → ZMod 2 ↦ IsBalanced (triangle X)).card = 0 := by
  decide

/-- For `n = 3` (`n + 1 = 2 ^ 2`), exactly `4` binary sequences generate balanced triangles. -/
theorem card_filter_isBalanced_three :
    (Finset.univ.filter fun X : Fin 3 → ZMod 2 ↦ IsBalanced (triangle X)).card = 4 := by
  rw [card_filter_isBalanced_of_sq (n := 3) (q := 2) (by decide)]
  decide

/-- For `n = 8` (`n + 1 = 3 ^ 2`), exactly `84` binary sequences generate balanced triangles. -/
theorem card_filter_isBalanced_eight :
    (Finset.univ.filter fun X : Fin 8 → ZMod 2 ↦ IsBalanced (triangle X)).card = 84 := by
  rw [card_filter_isBalanced_of_sq (n := 8) (q := 3) (by decide)]
  decide

end Papers.arxiv_2608_17606

end
