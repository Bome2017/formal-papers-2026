module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, Neetu, "Exact and Asymptotic
   Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups", arXiv:2602.09073 (v1),
   https://arxiv.org/abs/2602.09073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09073.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Section 2 Modular Arithmetic and Subset Combinatorics in $\mathbb{Z}/2n\mathbb{Z}$

This module formalizes all preliminary lemmas from Section 2 (`Preliminaries`, `Main.tex:304-461`)
concerning ordered arithmetic-progression triples modulo $2n$, antipodal-free half-subsets of
$\mathbb{Z}/2n\mathbb{Z}$, difference-set membership of $2r + n - 1 \pmod{2n}$, and sumset coverage
by arithmetic progressions of length $n$.

## Main declarations

* `Papers.arxiv_2602_09073.mod2nOrderedTriples`, `Papers.arxiv_2602_09073.mod2nArithTriples`:
  ordered triples $0 \le i < j < k \le 2n - 1$ and those satisfying at least one of
  $2i \equiv j + k$, $2j \equiv i + k$, or $2k \equiv i + j \pmod{2n}$.
* `Papers.arxiv_2602_09073.card_mod2nArithTriples_of_not_dvd`,
  `Papers.arxiv_2602_09073.three_mul_card_mod2nArithTriples_of_dvd`,
  `Papers.arxiv_2602_09073.card_mod2nArithTriples_of_dvd`: exact counts $2n(n - 1)$ when
  $3 \nmid n$ and $2n(3n - 5)/3$ when $3 \mid n$ (`lem:triples-mod2n`).
* `Papers.arxiv_2602_09073.antipodalFreeHalfSubsets`,
  `Papers.arxiv_2602_09073.antipodalFree_unique_pair`,
  `Papers.arxiv_2602_09073.card_antipodalFreeHalfSubsets`: subsets
  $\mathcal{S} \subseteq \mathbb{Z}/2n\mathbb{Z}$ of size $n$ with
  $n \notin \mathcal{S} - \mathcal{S}$ and their exact count $2^n$ (`remark 2.3`).
* `Papers.arxiv_2602_09073.mem_sub_self_of_even_antipodalFree`,
  `Papers.arxiv_2602_09073.mem_sub_self_of_odd_card_eq`: membership
  $2r + n - 1 \pmod{2n} \in \mathcal{S} - \mathcal{S}$ for even $n$ (`Lemma 2.2`) and odd $n$
  (`Lemma 2.3`).
* `Papers.arxiv_2602_09073.arc_add_eq_univ_of_mem_sub`,
  `Papers.arxiv_2602_09073.card_antipodalFree_arc_add_eq_univ`: full coverage of
  $\mathbb{Z}/2n\mathbb{Z}$ by $\{r + t + s : 0 \le t \le n - 1,\, s \in \mathcal{S}\}$ when
  $n \in \mathcal{S} - \mathcal{S}$ (`Lemma 2.4`) and for at least $7 \cdot 2^{n-3} - 4$
  antipodal-free subsets when $n \notin \mathcal{S} - \mathcal{S}$ (`Lemma 2.5`).

## Source correspondence

Corresponds to `Main.tex` (v1, Section 2):
* `lem:triples-mod2n` (`Main.tex:306-323`): `mod2nOrderedTriples`, `mod2nArithTriples`,
  `card_mod2nArithTriples_of_not_dvd`, `card_mod2nArithTriples_of_dvd`.
* `remark 2.3` (`Main.tex:376-380`): `antipodalFreeHalfSubsets`, `antipodalFree_unique_pair`,
  `card_antipodalFreeHalfSubsets`.
* `Lemma 2.2` (`Main.tex:381-383`): `mem_sub_self_of_even_antipodalFree`.
* `Lemma 2.3` (`Main.tex:410-412`): `mem_sub_self_of_odd_card_eq`.
* `Lemma 2.4` (`Main.tex:416-419`): `arc_add_eq_univ_of_mem_sub`.
* `Lemma 2.5` (`Main.tex:424-427`): `card_antipodalFree_arc_add_eq_univ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_09073

open scoped Finset Pointwise

/-! ### 1. Arithmetic Triples Modulo $2n$ (`lem:triples-mod2n`) -/

/-- Ordered triples $(i, j, k)$ with $0 \le i < j < k \le 2n - 1$. -/
def mod2nOrderedTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (2 * n)) ×ˢ ((Finset.range (2 * n)) ×ˢ (Finset.range (2 * n)))).filter
    fun t ↦ t.1 < t.2.1 ∧ t.2.1 < t.2.2

@[simp]
theorem mem_mod2nOrderedTriples_iff {n i j k : ℕ} :
    (i, j, k) ∈ mod2nOrderedTriples n ↔ i < j ∧ j < k ∧ k < 2 * n := by
  simp only [mod2nOrderedTriples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Ordered triples $0 \le i < j < k \le 2n - 1$ satisfying at least one of
$2i \equiv j + k$, $2j \equiv i + k$, or $2k \equiv i + j \pmod{2n}$. -/
def mod2nArithTriples (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (mod2nOrderedTriples n).filter fun t ↦
    (2 * (t.1 : ZMod (2 * n)) = (t.2.1 : ZMod (2 * n)) + (t.2.2 : ZMod (2 * n))) ∨
    (2 * (t.2.1 : ZMod (2 * n)) = (t.1 : ZMod (2 * n)) + (t.2.2 : ZMod (2 * n))) ∨
    (2 * (t.2.2 : ZMod (2 * n)) = (t.1 : ZMod (2 * n)) + (t.2.1 : ZMod (2 * n)))

@[simp]
theorem mem_mod2nArithTriples_iff {n i j k : ℕ} :
    (i, j, k) ∈ mod2nArithTriples n ↔
      (i < j ∧ j < k ∧ k < 2 * n) ∧
        ((2 * (i : ZMod (2 * n)) = (j : ZMod (2 * n)) + (k : ZMod (2 * n))) ∨
         (2 * (j : ZMod (2 * n)) = (i : ZMod (2 * n)) + (k : ZMod (2 * n))) ∨
         (2 * (k : ZMod (2 * n)) = (i : ZMod (2 * n)) + (j : ZMod (2 * n)))) := by
  simp [mod2nArithTriples]

private theorem two_mul_sum_range_sub (m : ℕ) :
    2 * ∑ i ∈ Finset.range m, (m - i) = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
    ring_nf at ih ⊢
    omega

private theorem two_mul_sum_Ico_sub (n : ℕ) :
    2 * ∑ d ∈ Finset.Ico 1 n, (n - d) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hIco : Finset.Ico 1 (k + 2) =
          insert 1 ((Finset.Ico 1 (k + 1)).image (· + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_image]
        constructor
        · rintro ⟨hx1, hx2⟩
          rcases eq_or_lt_of_le hx1 with rfl | hgt
          · exact Or.inl rfl
          · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨y, ⟨hy1, hy2⟩, rfl⟩) <;> omega
      rw [hIco, Finset.sum_insert (by simp),
        Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
      have hcongr : ∑ y ∈ Finset.Ico 1 (k + 1), (k + 2 - (y + 1)) =
          ∑ y ∈ Finset.Ico 1 (k + 1), (k + 1 - y) :=
        Finset.sum_congr rfl fun y _ ↦ by omega
      rw [hcongr]
      simp only [Nat.add_sub_cancel] at ih ⊢
      ring_nf at ih ⊢
      omega

private theorem two_mul_sum_Ico_id (n : ℕ) :
    2 * ∑ m ∈ Finset.Ico 1 n, m = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · simp
    · have hIco : Finset.Ico 1 (k + 2) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
        ext x
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel] at ih ⊢
      ring_nf at ih ⊢
      omega

private def triplesCond1 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (mod2nOrderedTriples n).filter fun t ↦
    2 * (t.1 : ZMod (2 * n)) = (t.2.1 : ZMod (2 * n)) + (t.2.2 : ZMod (2 * n))

private def triplesCond2 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (mod2nOrderedTriples n).filter fun t ↦
    2 * (t.2.1 : ZMod (2 * n)) = (t.1 : ZMod (2 * n)) + (t.2.2 : ZMod (2 * n))

private def triplesCond3 (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (mod2nOrderedTriples n).filter fun t ↦
    2 * (t.2.2 : ZMod (2 * n)) = (t.1 : ZMod (2 * n)) + (t.2.1 : ZMod (2 * n))

private theorem zmod_natCast_eq_iff_exists_mul {m a b : ℕ} (hab : a ≤ b) :
    (a : ZMod m) = (b : ZMod m) ↔ ∃ q : ℕ, b - a = m * q := by
  constructor
  · intro h
    have h0 : (((b - a : ℕ)) : ZMod m) = 0 := by
      rw [Nat.cast_sub hab, h, sub_self]
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    exact Nat.dvd_of_mod_eq_zero hval
  · rintro ⟨q, hq⟩
    have hb : b = a + m * q := by omega
    rw [hb, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]

private theorem mem_triplesCond1_iff {n i j k : ℕ} :
    (i, j, k) ∈ triplesCond1 n ↔
      i < n - 1 ∧ 2 * i + 1 ≤ j ∧ j < i + n ∧ k = 2 * i + 2 * n - j := by
  simp only [triplesCond1, Finset.mem_filter, mem_mod2nOrderedTriples_iff]
  constructor
  · rintro ⟨⟨hij, hjk, hk⟩, hcongr⟩
    have hcast : ((2 * i : ℕ) : ZMod (2 * n)) = ((j + k : ℕ) : ZMod (2 * n)) := by
      push_cast; exact hcongr
    obtain ⟨q, hq⟩ := (zmod_natCast_eq_iff_exists_mul (by omega)).mp hcast
    rcases q with _ | _ | q
    · omega
    · refine ⟨by omega, by omega, by omega, by omega⟩
    · have hge : 2 * n * 2 ≤ 2 * n * (q + 1 + 1) := Nat.mul_le_mul_left (2 * n) (by omega)
      omega
  · rintro ⟨hi, hj1, hj2, rfl⟩
    refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
    have hcast : ((2 * i : ℕ) : ZMod (2 * n)) =
        ((j + (2 * i + 2 * n - j) : ℕ) : ZMod (2 * n)) :=
      (zmod_natCast_eq_iff_exists_mul (by omega)).mpr ⟨1, by omega⟩
    push_cast at hcast
    exact hcast

private theorem mem_triplesCond2_iff {n i j k : ℕ} :
    (i, j, k) ∈ triplesCond2 n ↔
      ∃ d, 1 ≤ d ∧ d < n ∧ i < 2 * n - 2 * d ∧ j = i + d ∧ k = i + 2 * d := by
  simp only [triplesCond2, Finset.mem_filter, mem_mod2nOrderedTriples_iff]
  constructor
  · rintro ⟨⟨hij, hjk, hk⟩, hcongr⟩
    have hdiff : i + k = 2 * j := by
      rcases le_total (2 * j) (i + k) with hle | hle
      · have hcast : ((2 * j : ℕ) : ZMod (2 * n)) = ((i + k : ℕ) : ZMod (2 * n)) := by
          push_cast; exact hcongr
        obtain ⟨q, hq⟩ := (zmod_natCast_eq_iff_exists_mul hle).mp hcast
        rcases q with _ | _ | q
        · omega
        · omega
        · have hge : 2 * n * 2 ≤ 2 * n * (q + 1 + 1) := Nat.mul_le_mul_left (2 * n) (by omega)
          omega
      · have hcast : ((i + k : ℕ) : ZMod (2 * n)) = ((2 * j : ℕ) : ZMod (2 * n)) := by
          push_cast; exact hcongr.symm
        obtain ⟨q, hq⟩ := (zmod_natCast_eq_iff_exists_mul hle).mp hcast
        rcases q with _ | _ | q
        · omega
        · omega
        · have hge : 2 * n * 2 ≤ 2 * n * (q + 1 + 1) := Nat.mul_le_mul_left (2 * n) (by omega)
          omega
    exact ⟨j - i, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨d, hd1, hdn, hi, rfl, rfl⟩
    refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
    have hcast : ((2 * (i + d) : ℕ) : ZMod (2 * n)) = ((i + (i + 2 * d) : ℕ) : ZMod (2 * n)) := by
      congr 1; omega
    push_cast at hcast ⊢
    exact hcast

private theorem mem_triplesCond3_iff {n i j k : ℕ} :
    (i, j, k) ∈ triplesCond3 n ↔
      ∃ m, 1 ≤ m ∧ m < n ∧ i < m ∧ k = n + m ∧ j = 2 * m - i := by
  simp only [triplesCond3, Finset.mem_filter, mem_mod2nOrderedTriples_iff]
  constructor
  · rintro ⟨⟨hij, hjk, hk⟩, hcongr⟩
    have hcast : ((i + j : ℕ) : ZMod (2 * n)) = ((2 * k : ℕ) : ZMod (2 * n)) := by
      push_cast; exact hcongr.symm
    obtain ⟨q, hq⟩ := (zmod_natCast_eq_iff_exists_mul (by omega)).mp hcast
    rcases q with _ | _ | q
    · omega
    · exact ⟨k - n, by omega, by omega, by omega, by omega, by omega⟩
    · have hge : 2 * n * 2 ≤ 2 * n * (q + 1 + 1) := Nat.mul_le_mul_left (2 * n) (by omega)
      omega
  · rintro ⟨m, hm1, hmn, hi, rfl, rfl⟩
    refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
    have hcast : ((2 * m - i + i : ℕ) : ZMod (2 * n)) = ((2 * (n + m) : ℕ) : ZMod (2 * n)) :=
      (zmod_natCast_eq_iff_exists_mul (by omega)).mpr ⟨1, by omega⟩
    push_cast at hcast ⊢
    linear_combination -hcast

private theorem two_mul_card_triplesCond1 {n : ℕ} (hn3 : 3 ≤ n) :
    2 * #(triplesCond1 n) = n * (n - 1) := by
  let dom := (Finset.range (n - 1)).sigma fun i ↦ Finset.Ico (2 * i + 1) (i + n)
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ := fun p ↦ (p.1, p.2, 2 * p.1 + 2 * n - p.2)
  have himg : dom.image φ = triplesCond1 n := by
    ext ⟨i, j, k⟩
    simp only [dom, φ, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico,
      Prod.mk.injEq, mem_triplesCond1_iff]
    constructor
    · rintro ⟨⟨i', j'⟩, ⟨hi', hj1', hj2'⟩, rfl, rfl, rfl⟩
      exact ⟨hi', hj1', hj2', rfl⟩
    · rintro ⟨hi, hj1, hj2, rfl⟩
      exact ⟨⟨i, j⟩, ⟨hi, hj1, hj2⟩, rfl, rfl, rfl⟩
  have hinj : Set.InjOn φ ↑dom := by
    rintro ⟨i1, j1⟩ _ ⟨i2, j2⟩ _ h
    simp only [φ, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, _⟩
    rfl
  rw [← himg, Finset.card_image_of_injOn hinj]
  simp only [dom, Finset.card_sigma, Nat.card_Ico]
  have hsum : ∑ i ∈ Finset.range (n - 1), (i + n - (2 * i + 1)) =
      ∑ i ∈ Finset.range (n - 1), (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ ↦ by omega
  rw [hsum, two_mul_sum_range_sub (n - 1)]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1, Nat.mul_comm]

private theorem card_triplesCond2 (n : ℕ) :
    #(triplesCond2 n) = n * (n - 1) := by
  let dom := (Finset.Ico 1 n).sigma fun d ↦ Finset.range (2 * n - 2 * d)
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ := fun p ↦ (p.2, p.2 + p.1, p.2 + 2 * p.1)
  have himg : dom.image φ = triplesCond2 n := by
    ext ⟨i, j, k⟩
    simp only [dom, φ, Finset.mem_image, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range,
      Prod.mk.injEq, mem_triplesCond2_iff]
    constructor
    · rintro ⟨⟨d, i'⟩, ⟨⟨hd1, hdn⟩, hi'⟩, rfl, rfl, rfl⟩
      exact ⟨d, hd1, hdn, hi', rfl, rfl⟩
    · rintro ⟨d, hd1, hdn, hi, rfl, rfl⟩
      exact ⟨⟨d, i⟩, ⟨⟨hd1, hdn⟩, hi⟩, rfl, rfl, rfl⟩
  have hinj : Set.InjOn φ ↑dom := by
    rintro ⟨d1, i1⟩ _ ⟨d2, i2⟩ _ h
    simp only [φ, Prod.mk.injEq] at h
    have hd : d1 = d2 := by omega
    subst hd
    rcases h with ⟨rfl, _⟩
    rfl
  rw [← himg, Finset.card_image_of_injOn hinj]
  simp only [dom, Finset.card_sigma, Finset.card_range]
  have hsum : ∑ d ∈ Finset.Ico 1 n, (2 * n - 2 * d) = 2 * ∑ d ∈ Finset.Ico 1 n, (n - d) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by omega
  rw [hsum, two_mul_sum_Ico_sub]

private theorem two_mul_card_triplesCond3 (n : ℕ) :
    2 * #(triplesCond3 n) = n * (n - 1) := by
  let dom := (Finset.Ico 1 n).sigma fun m ↦ Finset.range m
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ × ℕ := fun p ↦ (p.2, 2 * p.1 - p.2, n + p.1)
  have himg : dom.image φ = triplesCond3 n := by
    ext ⟨i, j, k⟩
    simp only [dom, φ, Finset.mem_image, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range,
      Prod.mk.injEq, mem_triplesCond3_iff]
    constructor
    · rintro ⟨⟨m, i'⟩, ⟨⟨hm1, hmn⟩, hi'⟩, rfl, rfl, rfl⟩
      exact ⟨m, hm1, hmn, hi', rfl, rfl⟩
    · rintro ⟨m, hm1, hmn, hi, rfl, rfl⟩
      exact ⟨⟨m, i⟩, ⟨⟨hm1, hmn⟩, hi⟩, rfl, rfl, rfl⟩
  have hinj : Set.InjOn φ ↑dom := by
    rintro ⟨m1, i1⟩ _ ⟨m2, i2⟩ _ h
    simp only [φ, Prod.mk.injEq] at h
    have hm : m1 = m2 := by omega
    subst hm
    rcases h with ⟨rfl, _⟩
    rfl
  rw [← himg, Finset.card_image_of_injOn hinj]
  simp only [dom, Finset.card_sigma, Finset.card_range]
  exact two_mul_sum_Ico_id n

private theorem triplesCond_inter_eq (n : ℕ) :
    triplesCond1 n ∩ triplesCond2 n = triplesCond1 n ∩ triplesCond3 n ∧
      triplesCond1 n ∩ triplesCond2 n = triplesCond2 n ∩ triplesCond3 n := by
  constructor
  · ext ⟨i, j, k⟩
    simp only [triplesCond1, triplesCond2, triplesCond3, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hord, h1⟩, ⟨_, h2⟩⟩
      refine ⟨⟨hord, h1⟩, ⟨hord, ?_⟩⟩
      linear_combination -(h1 + h2)
    · rintro ⟨⟨hord, h1⟩, ⟨_, h3⟩⟩
      refine ⟨⟨hord, h1⟩, ⟨hord, ?_⟩⟩
      linear_combination -(h1 + h3)
  · ext ⟨i, j, k⟩
    simp only [triplesCond1, triplesCond2, triplesCond3, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hord, h1⟩, ⟨_, h2⟩⟩
      refine ⟨⟨hord, h2⟩, ⟨hord, ?_⟩⟩
      linear_combination -(h1 + h2)
    · rintro ⟨⟨hord, h2⟩, ⟨_, h3⟩⟩
      refine ⟨⟨hord, ?_⟩, ⟨hord, h2⟩⟩
      linear_combination -h2 - h3

private theorem card_mod2nArithTriples_add_two_mul_inter {n : ℕ} (hn3 : 3 ≤ n) :
    #(mod2nArithTriples n) + 2 * #(triplesCond1 n ∩ triplesCond2 n) = 2 * n * (n - 1) := by
  have hunion : mod2nArithTriples n = (triplesCond1 n ∪ triplesCond2 n) ∪ triplesCond3 n := by
    ext t
    simp only [mod2nArithTriples, triplesCond1, triplesCond2, triplesCond3,
      Finset.mem_union, Finset.mem_filter]
    tauto
  obtain ⟨h13, h23⟩ := triplesCond_inter_eq n
  have hdist : (triplesCond1 n ∪ triplesCond2 n) ∩ triplesCond3 n =
      triplesCond1 n ∩ triplesCond2 n := by
    rw [Finset.union_inter_distrib_right, ← h13, ← h23, Finset.union_idempotent]
  have hc1 := Finset.card_union_add_card_inter (triplesCond1 n) (triplesCond2 n)
  have hc2 := Finset.card_union_add_card_inter (triplesCond1 n ∪ triplesCond2 n) (triplesCond3 n)
  rw [hdist] at hc2
  have h1 := two_mul_card_triplesCond1 hn3
  have h2 := card_triplesCond2 n
  have h3 := two_mul_card_triplesCond3 n
  have hmul : 2 * n * (n - 1) = n * (n - 1) + n * (n - 1) := by ring
  rw [hunion]
  omega

private theorem mem_triplesCond1_inter_triplesCond2_iff {n i j k : ℕ} :
    (i, j, k) ∈ triplesCond1 n ∩ triplesCond2 n ↔
      3 * (j - i) = 2 * n ∧ i < j ∧ j = i + (j - i) ∧ k = 2 * j - i ∧ k < 2 * n := by
  simp only [Finset.mem_inter, mem_triplesCond1_iff, mem_triplesCond2_iff]
  constructor
  · rintro ⟨⟨hi, hj1, hj2, hk1⟩, ⟨d, hd1, hdn, hi', hj, hk2⟩⟩
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨h3, hij, hj, hk, hk2n⟩
    refine ⟨⟨by omega, by omega, by omega, by omega⟩,
      ⟨j - i, by omega, by omega, by omega, by omega, by omega⟩⟩

private theorem card_inter_of_not_dvd {n : ℕ} (hndvd : ¬ 3 ∣ n) :
    #(triplesCond1 n ∩ triplesCond2 n) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨i, j, k⟩ hmem
  obtain ⟨h3, _⟩ := mem_triplesCond1_inter_triplesCond2_iff.mp hmem
  have hdvd2n : 3 ∣ 2 * n := ⟨j - i, h3.symm⟩
  have hdvdn : 3 ∣ n := (Nat.Prime.dvd_mul Nat.prime_three).mp hdvd2n |>.resolve_left (by decide)
  exact hndvd hdvdn

private theorem three_mul_card_inter_of_dvd {n : ℕ} (hdvd : 3 ∣ n) :
    3 * #(triplesCond1 n ∩ triplesCond2 n) = 2 * n := by
  obtain ⟨m, rfl⟩ := hdvd
  let φ : ℕ → ℕ × ℕ × ℕ := fun i ↦ (i, i + 2 * m, i + 4 * m)
  have himg : (Finset.range (2 * m)).image φ = triplesCond1 (3 * m) ∩ triplesCond2 (3 * m) := by
    ext ⟨i, j, k⟩
    simp only [φ, Finset.mem_image, Finset.mem_range, Prod.mk.injEq,
      mem_triplesCond1_inter_triplesCond2_iff]
    constructor
    · rintro ⟨i', hi', rfl, rfl, rfl⟩
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
    · rintro ⟨h3, hij, hj, hk, hk2n⟩
      exact ⟨i, by omega, rfl, by omega, by omega⟩
  have hinj : Function.Injective φ := by
    intro i1 i2 h
    exact (Prod.mk.injEq _ _ _ _).mp h |>.1
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_range]
  omega

/-- For all $n \ge 3$ (including odd $n \ge 3$ as in `lem:triples-mod2n`, `Main.tex:306-323`) with
$3 \nmid n$, there are exactly $2n(n - 1)$ ordered triples $0 \le i < j < k \le 2n - 1$ satisfying
at least one of $2i \equiv j + k$, $2j \equiv i + k$, or $2k \equiv i + j \pmod{2n}$. -/
theorem card_mod2nArithTriples_of_not_dvd {n : ℕ} (hn3 : 3 ≤ n) (hndvd : ¬ 3 ∣ n) :
    #(mod2nArithTriples n) = 2 * n * (n - 1) := by
  have hsum := card_mod2nArithTriples_add_two_mul_inter hn3
  rw [card_inter_of_not_dvd hndvd] at hsum
  omega

/-- For all $n \ge 3$ (including odd $n \ge 3$ as in `lem:triples-mod2n`, `Main.tex:306-323`) with
$3 \mid n$, $3 \cdot |\mathcal{T}_n| = 2n(3n - 5)$. -/
theorem three_mul_card_mod2nArithTriples_of_dvd {n : ℕ} (hn3 : 3 ≤ n) (hdvd : 3 ∣ n) :
    3 * #(mod2nArithTriples n) = 2 * n * (3 * n - 5) := by
  have hsum := card_mod2nArithTriples_add_two_mul_inter hn3
  have hinter := three_mul_card_inter_of_dvd hdvd
  obtain ⟨m, rfl⟩ := hdvd
  have hm1 : 1 ≤ m := by omega
  have h1 : 3 * m - 1 + 1 = 3 * m := by omega
  have hmul1 : 2 * (3 * m) * (3 * m - 1) + 6 * m = 18 * m * m := by
    calc
      2 * (3 * m) * (3 * m - 1) + 6 * m
        = 6 * m * (3 * m - 1 + 1) := by ring
      _ = 6 * m * (3 * m) := by rw [h1]
      _ = 18 * m * m := by ring
  have h5 : 3 * (3 * m) - 5 + 5 = 3 * (3 * m) := by omega
  have hmul2 : 2 * (3 * m) * (3 * (3 * m) - 5) + 30 * m = 54 * m * m := by
    calc
      2 * (3 * m) * (3 * (3 * m) - 5) + 30 * m
        = 6 * m * (3 * (3 * m) - 5 + 5) := by ring
      _ = 6 * m * (3 * (3 * m)) := by rw [h5]
      _ = 54 * m * m := by ring
  have hmul3 : 3 * (18 * m * m) = 54 * m * m := by ring
  omega

/-- For all $n \ge 3$ (including odd $n \ge 3$ as in `lem:triples-mod2n`, `Main.tex:306-323`) with
$3 \mid n$, there are exactly $2n(3n - 5)/3$ ordered triples $0 \le i < j < k \le 2n - 1$ satisfying
at least one of $2i \equiv j + k$, $2j \equiv i + k$, or $2k \equiv i + j \pmod{2n}$. -/
theorem card_mod2nArithTriples_of_dvd {n : ℕ} (hn3 : 3 ≤ n) (hdvd : 3 ∣ n) :
    #(mod2nArithTriples n) = 2 * n * (3 * n - 5) / 3 := by
  rw [← three_mul_card_mod2nArithTriples_of_dvd hn3 hdvd]
  omega

/-! ### 2. Antipodal-Free Half-Subsets (`remark 2.3`) -/

/-- Subsets $\mathcal{S} \subseteq \mathbb{Z}/2n\mathbb{Z}$ of cardinality $n$ satisfying
$n \notin \mathcal{S} - \mathcal{S}$. -/
def antipodalFreeHalfSubsets (n : ℕ) [NeZero n] : Finset (Finset (ZMod (2 * n))) :=
  ((Finset.univ : Finset (ZMod (2 * n))).powersetCard n).filter fun S ↦
    (n : ZMod (2 * n)) ∉ S - S

@[simp]
theorem mem_antipodalFreeHalfSubsets_iff {n : ℕ} [NeZero n] {S : Finset (ZMod (2 * n))} :
    S ∈ antipodalFreeHalfSubsets n ↔ #S = n ∧ (n : ZMod (2 * n)) ∉ S - S := by
  simp [antipodalFreeHalfSubsets, Finset.mem_powersetCard, Finset.subset_univ]

private theorem n_ne_zero_zmod {n : ℕ} (hn : 1 ≤ n) : (n : ZMod (2 * n)) ≠ 0 := by
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
  omega

private theorem n_add_n_zmod (n : ℕ) : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
  have h : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
  simpa [Nat.cast_mul, two_mul] using h

private def modNProj (n : ℕ) : ZMod (2 * n) →+* ZMod n :=
  ZMod.castHom (dvd_mul_left n 2) (ZMod n)

private theorem modNProj_natCast (n k : ℕ) : modNProj n (k : ZMod (2 * n)) = (k : ZMod n) := by
  dsimp only [modNProj]
  rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_mul_left n 2)]

private theorem modNProj_eq_iff {n : ℕ} (hn : 1 ≤ n) (x y : ZMod (2 * n)) :
    modNProj n x = modNProj n y ↔ x = y ∨ x = y + (n : ZMod (2 * n)) := by
  have h2n : NeZero (2 * n) := ⟨by omega⟩
  have hn0 : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    have hx : (x.val : ZMod (2 * n)) = x := ZMod.natCast_zmod_val x
    have hy : (y.val : ZMod (2 * n)) = y := ZMod.natCast_zmod_val y
    have hpx : modNProj n x = (x.val : ZMod n) := by
      calc
        modNProj n x = modNProj n (x.val : ZMod (2 * n)) := by rw [hx]
        _ = (x.val : ZMod n) := modNProj_natCast n x.val
    have hpy : modNProj n y = (y.val : ZMod n) := by
      calc
        modNProj n y = modNProj n (y.val : ZMod (2 * n)) := by rw [hy]
        _ = (y.val : ZMod n) := modNProj_natCast n y.val
    rw [hpx, hpy, ZMod.natCast_eq_natCast_iff'] at h
    have hxlt := ZMod.val_lt x
    have hylt := ZMod.val_lt y
    have hcases : x.val = y.val ∨ x.val = y.val + n ∨ y.val = x.val + n := by
      rcases lt_or_ge x.val n with hlt1 | hge1 <;> rcases lt_or_ge y.val n with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h; omega
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)] at h
        omega
      · rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt2] at h
        omega
      · rw [Nat.mod_eq_sub_mod hge1, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod hge2, Nat.mod_eq_of_lt (by omega)] at h
        omega
    rcases hcases with h1 | h2 | h3
    · left; rw [← hx, ← hy, h1]
    · right; rw [← hx, ← hy, h2, Nat.cast_add]
    · right
      have hyx : y = x + (n : ZMod (2 * n)) := by rw [← hx, ← hy, h3, Nat.cast_add]
      rw [hyx, add_assoc, n_add_n_zmod, add_zero]
  · rintro (rfl | rfl)
    · rfl
    · rw [map_add, modNProj_natCast, ZMod.natCast_self, add_zero]

/-- If $\mathcal{S} \subseteq \mathbb{Z}/2n\mathbb{Z}$ has size $n$ and
$n \notin \mathcal{S} - \mathcal{S}$, then $\mathcal{S}$ contains exactly one element from each
antipodal pair $\{x, x + n\}$ (`remark 2.3`, `Main.tex:376-380`). -/
theorem antipodalFree_unique_pair {n : ℕ} [NeZero n] (hn : 1 ≤ n) {S : Finset (ZMod (2 * n))}
    (hS : S ∈ antipodalFreeHalfSubsets n) (x : ZMod (2 * n)) :
    x ∈ S ↔ x + (n : ZMod (2 * n)) ∉ S := by
  obtain ⟨hcard, hno_n⟩ := mem_antipodalFreeHalfSubsets_iff.mp hS
  constructor
  · intro hx hxn
    apply hno_n
    have hsub : (x + (n : ZMod (2 * n))) - x ∈ S - S := Finset.sub_mem_sub hxn hx
    simpa [add_sub_cancel_left] using hsub
  · intro hxn
    by_contra hx
    have hinj : Set.InjOn (modNProj n) ↑S := by
      intro s1 hs1 s2 hs2 hproj
      rcases (modNProj_eq_iff hn s1 s2).mp hproj with rfl | hdiff
      · rfl
      · exfalso
        apply hno_n
        have hsub : s1 - s2 ∈ S - S := Finset.sub_mem_sub hs1 hs2
        rw [hdiff, add_sub_cancel_left] at hsub
        exact hsub
    have himg_card : #(S.image (modNProj n)) = #(Finset.univ : Finset (ZMod n)) := by
      rw [Finset.card_image_of_injOn hinj, hcard, Finset.card_univ, ZMod.card]
    have himg_univ : S.image (modNProj n) = Finset.univ :=
      Finset.eq_univ_of_card _ himg_card
    have hx_mem : modNProj n x ∈ S.image (modNProj n) := by
      rw [himg_univ]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hx_mem with ⟨s, hs, hproj⟩
    rcases (modNProj_eq_iff hn s x).mp hproj with rfl | rfl
    · exact hx hs
    · exact hxn hs

private def choiceToHalfSubset (n : ℕ) (f : Fin n → Bool) : Finset (ZMod (2 * n)) :=
  Finset.univ.image fun i : Fin n ↦
    (i.val : ZMod (2 * n)) + if f i then (n : ZMod (2 * n)) else 0

private theorem modNProj_choiceToHalfSubset_elem (n : ℕ) (f : Fin n → Bool) (i : Fin n) :
    modNProj n ((i.val : ZMod (2 * n)) + if f i then (n : ZMod (2 * n)) else 0) =
      (i.val : ZMod n) := by
  rw [map_add, modNProj_natCast]
  cases f i <;> simp

private theorem choiceToHalfSubset_mem_antipodalFree {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    (f : Fin n → Bool) :
    choiceToHalfSubset n f ∈ antipodalFreeHalfSubsets n := by
  rw [mem_antipodalFreeHalfSubsets_iff]
  refine ⟨?_, ?_⟩
  · rw [choiceToHalfSubset, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro i j h
    have hp := congrArg (modNProj n) h
    rw [modNProj_choiceToHalfSubset_elem, modNProj_choiceToHalfSubset_elem,
      ZMod.natCast_eq_natCast_iff'] at hp
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hp
    exact Fin.ext hp
  · intro hmem
    rcases Finset.mem_sub.mp hmem with ⟨s1, hs1, s2, hs2, hdiff⟩
    rcases Finset.mem_image.mp hs1 with ⟨i1, _, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨i2, _, rfl⟩
    have hp : modNProj n
        (((i1.val : ZMod (2 * n)) + if f i1 then (n : ZMod (2 * n)) else 0) -
         ((i2.val : ZMod (2 * n)) + if f i2 then (n : ZMod (2 * n)) else 0)) =
        modNProj n (n : ZMod (2 * n)) := congrArg (modNProj n) hdiff
    rw [map_sub, modNProj_choiceToHalfSubset_elem, modNProj_choiceToHalfSubset_elem,
      modNProj_natCast, ZMod.natCast_self, sub_eq_zero,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i1.isLt, Nat.mod_eq_of_lt i2.isLt] at hp
    have hi : i1 = i2 := Fin.ext hp
    subst hi
    rw [sub_self] at hdiff
    exact n_ne_zero_zmod hn hdiff.symm

private theorem choiceToHalfSubset_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (choiceToHalfSubset n) := by
  have hn0 : NeZero n := ⟨by omega⟩
  intro f1 f2 heq
  ext i
  have hmem : (i.val : ZMod (2 * n)) + (if f1 i then (n : ZMod (2 * n)) else 0) ∈
      choiceToHalfSubset n f2 := by
    rw [← heq]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
  have hp := congrArg (modNProj n) hj
  rw [modNProj_choiceToHalfSubset_elem, modNProj_choiceToHalfSubset_elem,
    ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt i.isLt] at hp
  have hij : j = i := Fin.ext hp
  subst hij
  have hif : (if f2 j then (n : ZMod (2 * n)) else 0) =
      if f1 j then (n : ZMod (2 * n)) else 0 := add_left_cancel hj
  cases h1 : f1 j <;> cases h2 : f2 j
  · rfl
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hif
    exact False.elim (n_ne_zero_zmod hn hif)
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hif
    exact False.elim (n_ne_zero_zmod hn hif.symm)
  · rfl

private theorem choiceToHalfSubset_surjective {n : ℕ} [NeZero n] (hn : 1 ≤ n)
    {S : Finset (ZMod (2 * n))} (hS : S ∈ antipodalFreeHalfSubsets n) :
    ∃ f : Fin n → Bool, choiceToHalfSubset n f = S := by
  classical
  let f : Fin n → Bool := fun i ↦
    decide ((i.val : ZMod (2 * n)) + (n : ZMod (2 * n)) ∈ S)
  refine ⟨f, ?_⟩
  have hsub : choiceToHalfSubset n f ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    by_cases h : (i.val : ZMod (2 * n)) + (n : ZMod (2 * n)) ∈ S
    · simp [f, h]
    · have h0 : (i.val : ZMod (2 * n)) ∈ S :=
        (antipodalFree_unique_pair hn hS (i.val : ZMod (2 * n))).mpr h
      simpa [f, h] using h0
  have hcard1 : #(choiceToHalfSubset n f) = n :=
    (mem_antipodalFreeHalfSubsets_iff.mp (choiceToHalfSubset_mem_antipodalFree hn f)).1
  have hcard2 : #S = n := (mem_antipodalFreeHalfSubsets_iff.mp hS).1
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- For $n \ge 1$, there are exactly $2^n$ subsets $\mathcal{S} \subseteq \mathbb{Z}/2n\mathbb{Z}$
of cardinality $n$ with $n \notin \mathcal{S} - \mathcal{S}$ (`remark 2.3`, `Main.tex:376-380`). -/
theorem card_antipodalFreeHalfSubsets {n : ℕ} [NeZero n] (hn : 1 ≤ n) :
    #(antipodalFreeHalfSubsets n) = 2 ^ n := by
  have himg : (Finset.univ : Finset (Fin n → Bool)).image (choiceToHalfSubset n) =
      antipodalFreeHalfSubsets n := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨f, hf⟩ ↦ hf ▸ choiceToHalfSubset_mem_antipodalFree hn f,
      choiceToHalfSubset_surjective hn⟩
  rw [← himg, Finset.card_image_of_injective _ (choiceToHalfSubset_injective hn),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-! ### 3. Difference-Set Membership of $2r + n - 1$ (`Lemmas 2.2` and `2.3`) -/

private def parityProj (n : ℕ) : ZMod (2 * n) →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)

private theorem parityProj_natCast (n k : ℕ) : parityProj n (k : ZMod (2 * n)) = (k : ZMod 2) := by
  dsimp only [parityProj]
  rw [ZMod.castHom_apply, ZMod.cast_natCast (dvd_mul_right 2 n)]

private theorem parityProj_eq_zero_or_one (n : ℕ) (x : ZMod (2 * n)) :
    parityProj n x = 0 ∨ parityProj n x = 1 := by
  generalize parityProj n x = b
  fin_cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem card_parity_fiber {n : ℕ} [NeZero n] (b : ZMod 2) :
    #(Finset.univ.filter fun x : ZMod (2 * n) ↦ parityProj n x = b) = n := by
  let F0 := Finset.univ.filter fun x : ZMod (2 * n) ↦ parityProj n x = 0
  let F1 := Finset.univ.filter fun x : ZMod (2 * n) ↦ parityProj n x = 1
  have hmap : F0.image (· + (1 : ZMod (2 * n))) = F1 := by
    ext x
    simp only [F0, F1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [map_add, hy, map_one, zero_add]
    · intro hx
      refine ⟨x - 1, ?_, sub_add_cancel x 1⟩
      rw [map_sub, hx, map_one, sub_self]
  have hcard_eq : #F0 = #F1 := by
    rw [← hmap, Finset.card_image_of_injective _ (add_left_injective 1)]
  have hunion : F0 ∪ F1 = (Finset.univ : Finset (ZMod (2 * n))) := by
    ext x
    simp only [F0, F1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, iff_true, true_and]
    exact parityProj_eq_zero_or_one n x
  have hdisj : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [F0, F1, Finset.mem_filter] at hx0 hx1
    rw [hx0.2] at hx1
    exact zero_ne_one hx1.2
  have htot : #F0 + #F1 = 2 * n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
  fin_cases b
  · change #F0 = n; omega
  · change #F1 = n; omega

private theorem card_filter_parity_split {n : ℕ} (S : Finset (ZMod (2 * n))) :
    #(S.filter fun x ↦ parityProj n x = 0) + #(S.filter fun x ↦ parityProj n x = 1) = #S := by
  let S0 := S.filter fun x ↦ parityProj n x = 0
  let S1 := S.filter fun x ↦ parityProj n x = 1
  have hunion : S0 ∪ S1 = S := by
    ext x
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases parityProj_eq_zero_or_one n x with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [S0, S1, Finset.mem_filter] at hx0 hx1
    rw [hx0.2] at hx1
    exact zero_ne_one hx1.2
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- For all even $n \ge 2$, all $r \in \mathbb{N}$, and any
$\mathcal{S} \subseteq \mathbb{Z}/2n\mathbb{Z}$ of size $n$ with
$n \notin \mathcal{S} - \mathcal{S}$, we have
$2r + n - 1 \pmod{2n} \in \mathcal{S} - \mathcal{S}$ (generalizing `Lemma 2.2`,
`Main.tex:381-383`). -/
theorem mem_sub_self_of_even_antipodalFree {n r : ℕ} [NeZero n] (heven : Even n)
    {S : Finset (ZMod (2 * n))} (hS : S ∈ antipodalFreeHalfSubsets n) :
    ((2 * r + n - 1 : ℕ) : ZMod (2 * n)) ∈ S - S := by
  have hn1 : 1 ≤ n := NeZero.one_le
  let l : ZMod (2 * n) := ((2 * r + n - 1 : ℕ) : ZMod (2 * n))
  have hl_par : parityProj n l = 1 := by
    obtain ⟨k, rfl⟩ := heven
    have hodd : 2 * r + (k + k) - 1 = 2 * (r + k - 1) + 1 := by omega
    dsimp only [l]
    rw [parityProj_natCast, hodd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_mul, zero_add, Nat.cast_one]
  have hn_par : parityProj n (n : ZMod (2 * n)) = 0 := by
    obtain ⟨k, rfl⟩ := heven
    have htwo : k + k = 2 * k := by omega
    rw [parityProj_natCast, htwo, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [h2, zero_mul]
  let U0 := Finset.univ.filter fun x : ZMod (2 * n) ↦ parityProj n x = 0
  let S0 := S.filter fun x ↦ parityProj n x = 0
  let S1 := S.filter fun x ↦ parityProj n x = 1
  have hU0_card : #U0 = n := card_parity_fiber 0
  have hS0_double : 2 * #S0 = n := by
    have hunion : S0 ∪ S0.image (· + (n : ZMod (2 * n))) = U0 := by
      ext x
      simp only [S0, U0, Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨_, hp⟩ | ⟨y, ⟨_, hy⟩, rfl⟩)
        · exact hp
        · rw [map_add, hy, hn_par, add_zero]
      · intro hp
        by_cases hx : x ∈ S
        · exact Or.inl ⟨hx, hp⟩
        · right
          refine ⟨x + (n : ZMod (2 * n)), ⟨?_, ?_⟩, ?_⟩
          · by_contra hnot
            exact hx ((antipodalFree_unique_pair hn1 hS x).mpr hnot)
          · rw [map_add, hp, hn_par, add_zero]
          · rw [add_assoc, n_add_n_zmod, add_zero]
    have hdisj : Disjoint S0 (S0.image (· + (n : ZMod (2 * n)))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
      simp only [S0, Finset.mem_filter] at hx1 hy
      exact (antipodalFree_unique_pair hn1 hS y).mp hy.1 hx1.1
    have hcard_u : #(S0 ∪ S0.image (· + (n : ZMod (2 * n)))) = n := by rw [hunion, hU0_card]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective _)] at hcard_u
    omega
  have hS_split : #S0 + #S1 = n := by
    rw [card_filter_parity_split S, (mem_antipodalFreeHalfSubsets_iff.mp hS).1]
  have hS1_double : 2 * #S1 = n := by omega
  let E1 := S1.image (· + l)
  let E2 := S1.image (· - l)
  let E3 := S1.image (fun o ↦ o - l + (n : ZMod (2 * n)))
  have hE1_sub : E1 ⊆ U0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨o, ho, rfl⟩
    simp only [S1, U0, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    rw [map_add, ho.2, hl_par]
    decide
  have hE2_sub : E2 ⊆ U0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨o, ho, rfl⟩
    simp only [S1, U0, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    rw [map_sub, ho.2, hl_par]
    decide
  have hE3_sub : E3 ⊆ U0 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨o, ho, rfl⟩
    simp only [S1, U0, Finset.mem_filter, Finset.mem_univ, true_and] at ho ⊢
    rw [map_add, map_sub, ho.2, hl_par, hn_par]
    decide
  have hE1_card : #E1 = #S1 := Finset.card_image_of_injective _ (add_left_injective l)
  have hE2_card : #E2 = #S1 := Finset.card_image_of_injective _ (sub_left_injective)
  have hE3_card : #E3 = #S1 := by
    refine Finset.card_image_of_injective _ fun o1 o2 h ↦ ?_
    exact sub_left_injective (add_right_cancel h)
  have hdisj23 : Disjoint E2 E3 := by
    rw [Finset.disjoint_left]
    intro x hx2 hx3
    rcases Finset.mem_image.mp hx2 with ⟨o2, ho2, rfl⟩
    rcases Finset.mem_image.mp hx3 with ⟨o3, ho3, heq⟩
    simp only [S1, Finset.mem_filter] at ho2 ho3
    have hdiff : o2 - o3 = (n : ZMod (2 * n)) := by
      calc
        o2 - o3 = (o2 - l) - (o3 - l) := by ring
        _ = (o3 - l + (n : ZMod (2 * n))) - (o3 - l) := by rw [← heq]
        _ = (n : ZMod (2 * n)) := add_sub_cancel_left _ _
    exact (mem_antipodalFreeHalfSubsets_iff.mp hS).2 (hdiff ▸ Finset.sub_mem_sub ho2.1 ho3.1)
  have hU0_eq_23 : E2 ∪ E3 = U0 :=
    Finset.eq_of_subset_of_card_le (Finset.union_subset hE2_sub hE3_sub)
      (by rw [Finset.card_union_of_disjoint hdisj23, hE2_card, hE3_card, hU0_card]; omega)
  change l ∈ S - S
  by_contra hnot_mem
  have hdisj_S0_E2 : Disjoint S0 E2 := by
    rw [Finset.disjoint_left]
    intro e he0 he2
    rcases Finset.mem_image.mp he2 with ⟨o, ho, rfl⟩
    simp only [S0, S1, Finset.mem_filter] at he0 ho
    have hdiff : o - (o - l) = l := sub_sub_cancel o l
    exact hnot_mem (by rw [← hdiff]; exact Finset.sub_mem_sub ho.1 he0.1)
  have hS0_sub_E3 : S0 ⊆ E3 := by
    intro e he
    have heU : e ∈ E2 ∪ E3 := by
      rw [hU0_eq_23]
      simp only [S0, U0, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he.2
    rcases Finset.mem_union.mp heU with h2 | h3
    · exact False.elim (Finset.disjoint_left.mp hdisj_S0_E2 he h2)
    · exact h3
  have hS0_eq_E3 : S0 = E3 :=
    Finset.eq_of_subset_of_card_le hS0_sub_E3 (by rw [hE3_card]; omega)
  have hdisj_E1_E3 : Disjoint E1 E3 := by
    rw [← hS0_eq_E3, Finset.disjoint_left]
    intro x hx1 hx0
    rcases Finset.mem_image.mp hx1 with ⟨o, ho, rfl⟩
    simp only [S0, S1, Finset.mem_filter] at ho hx0
    have hdiff : (o + l) - o = l := add_sub_cancel_left o l
    exact hnot_mem (by rw [← hdiff]; exact Finset.sub_mem_sub hx0.1 ho.1)
  have hE1_sub_E2 : E1 ⊆ E2 := by
    intro x hx
    have hxU : x ∈ E2 ∪ E3 := hU0_eq_23 ▸ hE1_sub hx
    rcases Finset.mem_union.mp hxU with h2 | h3
    · exact h2
    · exact False.elim (Finset.disjoint_left.mp hdisj_E1_E3 hx h3)
  have hE1_eq_E2 : E1 = E2 :=
    Finset.eq_of_subset_of_card_le hE1_sub_E2 (by rw [hE1_card, hE2_card])
  have hsum_eq : ∑ x ∈ E1, x = ∑ x ∈ E2, x := by rw [hE1_eq_E2]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ add_left_injective l h),
    Finset.sum_image (fun _ _ _ _ h ↦ sub_left_injective h),
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_eq
  have hmul0 : ((2 * #S1 : ℕ) : ZMod (2 * n)) * l = 0 := by
    push_cast
    linear_combination hsum_eq
  rw [hS1_double] at hmul0
  have hval0 : (((n * l.val : ℕ)) : ZMod (2 * n)) = 0 := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, hmul0]
  have hdiv := congrArg ZMod.val hval0
  rw [ZMod.val_natCast, ZMod.val_zero] at hdiv
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdiv
  have hl_even : l.val % 2 = 0 := by
    have hmul_eq : n * l.val = n * (2 * q) := by linarith
    have hl_eq : l.val = 2 * q := Nat.eq_of_mul_eq_mul_left (by omega) hmul_eq
    omega
  have hl_odd : l.val % 2 = 1 := by
    dsimp only [l]
    obtain ⟨k, rfl⟩ := heven
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 (k + k))]
    omega
  omega

private theorem mem_sub_self_of_card_parity_gt {n : ℕ} [NeZero n]
    {S : Finset (ZMod (2 * n))} {l : ZMod (2 * n)} (hl : parityProj n l = 0)
    (b : ZMod 2) (hb : n < 2 * #(S.filter fun x ↦ parityProj n x = b)) :
    l ∈ S - S := by
  let Ub := Finset.univ.filter fun x : ZMod (2 * n) ↦ parityProj n x = b
  let Sb := S.filter fun x ↦ parityProj n x = b
  have hsub1 : Sb ⊆ Ub := fun x hx ↦ by
    simp only [Sb, Ub, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  have hsub2 : Sb.image (· + l) ⊆ Ub := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    simp only [Sb, Ub, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [map_add, hs.2, hl, add_zero]
  have hlt : #Ub < #(Sb.image (· + l)) + #Sb := by
    rw [card_parity_fiber, Finset.card_image_of_injective _ (add_left_injective l)]
    dsimp only [Sb]
    omega
  obtain ⟨y, hy⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hsub2 hsub1 hlt
  rw [Finset.mem_inter, Finset.mem_image] at hy
  rcases hy with ⟨⟨x, hx, rfl⟩, hyS⟩
  have hdiff : (x + l) - x = l := add_sub_cancel_left x l
  exact hdiff ▸ Finset.sub_mem_sub (Finset.filter_subset _ _ hyS) (Finset.filter_subset _ _ hx)

/-- For all odd $n$, all $r \in \mathbb{N}$, and any
$\mathcal{S} \subseteq \mathbb{Z}/2n\mathbb{Z}$ of size $n$, we have
$2r + n - 1 \pmod{2n} \in \mathcal{S} - \mathcal{S}$ (generalizing `Lemma 2.3`,
`Main.tex:410-412`). -/
theorem mem_sub_self_of_odd_card_eq {n r : ℕ} (hodd : Odd n)
    {S : Finset (ZMod (2 * n))} (hcard : #S = n) :
    ((2 * r + n - 1 : ℕ) : ZMod (2 * n)) ∈ S - S := by
  have hn0 : NeZero n := ⟨by rcases hodd with ⟨k, rfl⟩; omega⟩
  let l : ZMod (2 * n) := ((2 * r + n - 1 : ℕ) : ZMod (2 * n))
  have hl_par : parityProj n l = 0 := by
    obtain ⟨k, rfl⟩ := hodd
    have hev : 2 * r + (2 * k + 1) - 1 = 2 * (r + k) := by omega
    dsimp only [l]
    rw [parityProj_natCast, hev, Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := rfl
    rw [h2, zero_mul]
  have hS_split := card_filter_parity_split S
  rw [hcard] at hS_split
  obtain ⟨k, hk⟩ := hodd
  have hmaj : n < 2 * #(S.filter fun x ↦ parityProj n x = 0) ∨
      n < 2 * #(S.filter fun x ↦ parityProj n x = 1) := by omega
  rcases hmaj with h0 | h1
  · exact mem_sub_self_of_card_parity_gt hl_par 0 h0
  · exact mem_sub_self_of_card_parity_gt hl_par 1 h1

/-! ### 4. Arc Sumsets Covering $\mathbb{Z}/2n\mathbb{Z}$ (`Lemmas 2.4` and `2.5`) -/

/-- If $n \ge 1$ and $\mathcal{S} \subseteq \mathbb{Z}/2n\mathbb{Z}$ satisfies
$n \in \mathcal{S} - \mathcal{S}$, then $\{r + t + s : 0 \le t \le n - 1,\, s \in \mathcal{S}\} =
\mathbb{Z}/2n\mathbb{Z}$ for every $r \in \mathbb{Z}/2n\mathbb{Z}$
(`Lemma 2.4`, `Main.tex:416-419`). -/
theorem arc_add_eq_univ_of_mem_sub {n : ℕ} [NeZero n] {S : Finset (ZMod (2 * n))}
    (hmem : (n : ZMod (2 * n)) ∈ S - S) (r : ZMod (2 * n)) :
    ((Finset.range n) ×ˢ S).image (fun p ↦ r + (p.1 : ZMod (2 * n)) + p.2) = Finset.univ := by
  have hpos : 0 < n := NeZero.pos n
  rcases Finset.mem_sub.mp hmem with ⟨s2, hs2, s1, hs1, hdiff⟩
  have hs2_eq : s2 = s1 + (n : ZMod (2 * n)) := sub_eq_iff_eq_add'.mp hdiff
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ, iff_true]
  let d : ZMod (2 * n) := x - r - s1
  have hd_cast : (d.val : ZMod (2 * n)) = d := ZMod.natCast_zmod_val d
  have hd_lt : d.val < 2 * n := ZMod.val_lt d
  by_cases hlt : d.val < n
  · refine ⟨(d.val, s1), ⟨hlt, hs1⟩, ?_⟩
    dsimp only; rw [hd_cast]; dsimp only [d]; ring
  · have hsub_lt : d.val - n < n := by omega
    refine ⟨(d.val - n, s2), ⟨hsub_lt, hs2⟩, ?_⟩
    dsimp only
    have hsub_cast : ((d.val - n : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n)) = d := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), hd_cast]
    rw [hs2_eq, ← add_assoc, add_right_comm r _ s1, add_assoc (r + s1), hsub_cast]
    dsimp only [d]; ring

private def arcCoverZero (n : ℕ) (S : Finset (ZMod (2 * n))) : Finset (ZMod (2 * n)) :=
  ((Finset.range n) ×ˢ S).image fun p ↦ (p.1 : ZMod (2 * n)) + p.2

private theorem arc_add_eq_univ_iff_arcCoverZero {n : ℕ} [NeZero n] (r : ZMod (2 * n))
    (S : Finset (ZMod (2 * n))) :
    ((Finset.range n) ×ˢ S).image (fun p ↦ r + (p.1 : ZMod (2 * n)) + p.2) = Finset.univ ↔
      arcCoverZero n S = Finset.univ := by
  have himg : ((Finset.range n) ×ˢ S).image (fun p ↦ r + (p.1 : ZMod (2 * n)) + p.2) =
      (arcCoverZero n S).image (r + ·) := by
    ext x
    simp only [arcCoverZero, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1 : ZMod (2 * n)) + p.2, ⟨p, hp, rfl⟩, by ring⟩
    · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨p, hp, by ring⟩
  rw [himg]
  constructor
  · intro h
    ext x
    simp only [Finset.mem_univ, iff_true]
    have hmem : r + x ∈ (arcCoverZero n S).image (r + ·) := by rw [h]; exact Finset.mem_univ _
    rcases Finset.mem_image.mp hmem with ⟨y, hy, hyx⟩
    exact add_left_cancel hyx ▸ hy
  · intro h
    rw [h]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨x - r, add_sub_cancel r x⟩

private theorem natCast_mem_arcCoverZero_of_le {n a m : ℕ} (h1 : a ≤ m) (h2 : m < a + n)
    {S : Finset (ZMod (2 * n))} (ha : (a : ZMod (2 * n)) ∈ S) :
    (m : ZMod (2 * n)) ∈ arcCoverZero n S := by
  rw [arcCoverZero, Finset.mem_image]
  refine ⟨(m - a, (a : ZMod (2 * n))), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩,
    ?_⟩
  dsimp only
  rw [← Nat.cast_add, Nat.sub_add_cancel h1]

private theorem natCast_mem_arcCoverZero_wrap {n a m : ℕ} (h1 : a ≤ m + 2 * n)
    (h2 : m + 2 * n < a + n) {S : Finset (ZMod (2 * n))} (ha : (a : ZMod (2 * n)) ∈ S) :
    (m : ZMod (2 * n)) ∈ arcCoverZero n S := by
  rw [arcCoverZero, Finset.mem_image]
  refine ⟨(m + 2 * n - a, (a : ZMod (2 * n))),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ha⟩, ?_⟩
  dsimp only
  rw [← Nat.cast_add, Nat.sub_add_cancel h1, Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem mem_choiceToHalfSubset_of_false {n : ℕ} (f : Fin n → Bool) (i : Fin n)
    (hi : f i = false) :
    ((i.val : ℕ) : ZMod (2 * n)) ∈ choiceToHalfSubset n f := by
  rw [choiceToHalfSubset, Finset.mem_image]
  exact ⟨i, Finset.mem_univ i, by simp [hi]⟩

private theorem mem_choiceToHalfSubset_of_true {n : ℕ} (f : Fin n → Bool) (i : Fin n)
    (hi : f i = true) :
    ((i.val + n : ℕ) : ZMod (2 * n)) ∈ choiceToHalfSubset n f := by
  rw [choiceToHalfSubset, Finset.mem_image]
  exact ⟨i, Finset.mem_univ i, by simp [hi, Nat.cast_add]⟩

private theorem arcCoverZero_eq_univ_of_forall_lt {n : ℕ} [NeZero n]
    {S : Finset (ZMod (2 * n))}
    (hcov : ∀ m : ℕ, m < 2 * n → (m : ZMod (2 * n)) ∈ arcCoverZero n S) :
    arcCoverZero n S = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  rw [← ZMod.natCast_zmod_val x]
  exact hcov x.val (ZMod.val_lt x)

private theorem card_filter_agreeOn {n : ℕ} (I : Finset (Fin n)) (g : I → Bool) :
    #((Finset.univ : Finset (Fin n → Bool)).filter fun f ↦ ∀ i : I, f i = g i) =
      2 ^ (n - #I) := by
  classical
  let extFn : ({i : Fin n // i ∉ I} → Bool) → (Fin n → Bool) := fun h i ↦
    if hi : i ∈ I then g ⟨i, hi⟩ else h ⟨i, hi⟩
  have himg : (Finset.univ : Finset ({i : Fin n // i ∉ I} → Bool)).image extFn =
      (Finset.univ : Finset (Fin n → Bool)).filter fun f ↦ ∀ i : I, f i = g i := by
    ext f
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨h, rfl⟩ ⟨i, hi⟩
      simp [extFn, hi]
    · intro hf
      refine ⟨fun ⟨i, _⟩ ↦ f i, ?_⟩
      ext i
      by_cases hi : i ∈ I
      · simp [extFn, hi, hf ⟨i, hi⟩]
      · simp [extFn, hi]
  have hinj : Function.Injective extFn := by
    intro h1 h2 heq
    ext ⟨i, hi⟩
    have hval := congrFun heq i
    simp only [extFn] at hval
    split at hval
    · rename_i h; exact False.elim (hi h)
    · exact hval
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

private theorem card_filter_three {n : ℕ} {i0 i1 i2 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2) (b0 b1 b2 : Bool) :
    #((Finset.univ : Finset (Fin n → Bool)).filter fun f ↦
      f i0 = b0 ∧ f i1 = b1 ∧ f i2 = b2) = 2 ^ (n - 3) := by
  let I : Finset (Fin n) := {i0, i1, i2}
  let g : I → Bool := fun x ↦ if x.1 = i0 then b0 else if x.1 = i1 then b1 else b2
  have hI : #I = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
    simp [h01, h02]
  have heq : ((Finset.univ : Finset (Fin n → Bool)).filter fun f ↦
      f i0 = b0 ∧ f i1 = b1 ∧ f i2 = b2) =
      (Finset.univ : Finset (Fin n → Bool)).filter fun f ↦ ∀ x : I, f x = g x := by
    ext f
    simp only [I, g, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h1, h2⟩ x (rfl | rfl | rfl)
      · simp [h0]
      · simp [h01.symm, h1]
      · simp [h02.symm, h12.symm, h2]
    · intro hall
      exact ⟨by simpa using hall i0 (Or.inl rfl),
        by simpa [h01.symm] using hall i1 (Or.inr (Or.inl rfl)),
        by simpa [h02.symm, h12.symm] using hall i2 (Or.inr (Or.inr rfl))⟩
  rw [heq, card_filter_agreeOn I g, hI]

private theorem card_filter_five {n : ℕ} {i0 i1 i2 i3 i4 : Fin n}
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3) (h04 : i0 ≠ i4)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h14 : i1 ≠ i4)
    (h23 : i2 ≠ i3) (h24 : i2 ≠ i4) (h34 : i3 ≠ i4)
    (b0 b1 b2 b3 b4 : Bool) :
    #((Finset.univ : Finset (Fin n → Bool)).filter fun f ↦
      f i0 = b0 ∧ f i1 = b1 ∧ f i2 = b2 ∧ f i3 = b3 ∧ f i4 = b4) = 2 ^ (n - 5) := by
  let I : Finset (Fin n) := {i0, i1, i2, i3, i4}
  let g : I → Bool := fun x ↦
    if x.1 = i0 then b0 else if x.1 = i1 then b1 else if x.1 = i2 then b2
    else if x.1 = i3 then b3 else b4
  have hI : #I = 5 := by
    repeat' rw [Finset.card_insert_of_notMem]
    · rw [Finset.card_singleton]
    · simp [h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
    · simp [h01, h02, h03, h04]
  have heq : ((Finset.univ : Finset (Fin n → Bool)).filter fun f ↦
      f i0 = b0 ∧ f i1 = b1 ∧ f i2 = b2 ∧ f i3 = b3 ∧ f i4 = b4) =
      (Finset.univ : Finset (Fin n → Bool)).filter fun f ↦ ∀ x : I, f x = g x := by
    ext f
    simp only [I, g, Finset.mem_filter, Finset.mem_univ, true_and, Subtype.forall,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩ x (rfl | rfl | rfl | rfl | rfl)
      · simp [h0]
      · simp [h01.symm, h1]
      · simp [h02.symm, h12.symm, h2]
      · simp [h03.symm, h13.symm, h23.symm, h3]
      · simp [h04.symm, h14.symm, h24.symm, h34.symm, h4]
    · intro hall
      exact ⟨by simpa using hall i0 (Or.inl rfl),
        by simpa [h01.symm] using hall i1 (Or.inr (Or.inl rfl)),
        by simpa [h02.symm, h12.symm] using hall i2 (Or.inr (Or.inr (Or.inl rfl))),
        by simpa [h03.symm, h13.symm, h23.symm] using
          hall i3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        by simpa [h04.symm, h14.symm, h24.symm, h34.symm] using
          hall i4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩
  rw [heq, card_filter_agreeOn I g, hI]

private def badChoiceCase2 (n : ℕ) : Fin n → Bool := fun i ↦ decide (i.val ≠ 0)
private def badChoiceCase3 (n : ℕ) : Fin n → Bool := fun i ↦ decide (2 ≤ i.val)
private def badChoiceCase5 (n : ℕ) : Fin n → Bool := fun i ↦ decide (i.val = 0)
private def badChoiceCase6 (n : ℕ) : Fin n → Bool := fun i ↦ decide (i.val < 2)

private def goodChoiceSubfamilies {n : ℕ} (hn : 6 ≤ n) : Finset (Fin n → Bool) :=
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩; let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩; let i4 : Fin n := ⟨4, by omega⟩; let i5 : Fin n := ⟨5, by omega⟩
  let U : Finset (Fin n → Bool) := Finset.univ
  let C1 := U.filter fun f ↦ f i0 = false ∧ f i1 = true ∧ f i2 = false
  let C2 := (U.filter fun f ↦ f i0 = false ∧ f i1 = true ∧ f i2 = true).erase (badChoiceCase2 n)
  let C3 := (U.filter fun f ↦ f i0 = false ∧ f i1 = false ∧ f i2 = true).erase (badChoiceCase3 n)
  let C4 := U.filter fun f ↦ f i0 = true ∧ f i1 = false ∧ f i2 = true
  let C5 := (U.filter fun f ↦ f i0 = true ∧ f i1 = false ∧ f i2 = false).erase (badChoiceCase5 n)
  let C6 := (U.filter fun f ↦ f i0 = true ∧ f i1 = true ∧ f i2 = false).erase (badChoiceCase6 n)
  let C7a := U.filter fun f ↦
    f i0 = false ∧ f i1 = false ∧ f i2 = false ∧ f i3 = true ∧ f i4 = false
  let C7b := U.filter fun f ↦
    f i0 = false ∧ f i1 = false ∧ f i2 = false ∧ f i4 = true ∧ f i5 = false
  let C8a := U.filter fun f ↦ f i0 = true ∧ f i1 = true ∧ f i2 = true ∧ f i3 = false ∧ f i4 = true
  let C8b := U.filter fun f ↦ f i0 = true ∧ f i1 = true ∧ f i2 = true ∧ f i4 = false ∧ f i5 = true
  ((((((((C1 ∪ C2) ∪ C3) ∪ C4) ∪ C5) ∪ C6) ∪ C7a) ∪ C7b) ∪ C8a) ∪ C8b

private theorem exists_ge_three_eq {n : ℕ} (hn : 6 ≤ n) {f g : Fin n → Bool}
    (hne : f ≠ g)
    (h0 : f ⟨0, by omega⟩ = g ⟨0, by omega⟩)
    (h1 : f ⟨1, by omega⟩ = g ⟨1, by omega⟩)
    (h2 : f ⟨2, by omega⟩ = g ⟨2, by omega⟩) :
    ∃ j : Fin n, 3 ≤ j.val ∧ f j ≠ g j := by
  by_contra hall
  push Not at hall
  apply hne
  ext j
  rcases lt_trichotomy j.val 1 with hj0 | hj1 | hjgt
  · have : j = ⟨0, by omega⟩ := Fin.ext (by dsimp only; omega); exact this ▸ h0
  · have : j = ⟨1, by omega⟩ := Fin.ext hj1; exact this ▸ h1
  · by_cases hj2 : j.val = 2
    · have : j = ⟨2, by omega⟩ := Fin.ext hj2; exact this ▸ h2
    · exact hall j (by omega)

private theorem goodChoiceSubfamilies_arcCoverZero {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    {f : Fin n → Bool} (hf : f ∈ goodChoiceSubfamilies hn) :
    arcCoverZero n (choiceToHalfSubset n f) = Finset.univ := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩; let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩; let i4 : Fin n := ⟨4, by omega⟩; let i5 : Fin n := ⟨5, by omega⟩
  apply arcCoverZero_eq_univ_of_forall_lt
  intro m hm
  simp only [goodChoiceSubfamilies, Finset.mem_union, Finset.mem_erase, Finset.mem_filter,
    Finset.mem_univ, true_and] at hf
  rcases hf with ((((((((⟨h0, h1, h2⟩ | ⟨hne, h0, h1, h2⟩) | ⟨hne, h0, h1, h2⟩) |
    ⟨h0, h1, h2⟩) | ⟨hne, h0, h1, h2⟩) | ⟨hne, h0, h1, h2⟩) |
    ⟨h0, h1, h2, h3, h4⟩) | ⟨h0, h1, h2, h4, h5⟩) |
    ⟨h0, h1, h2, h3, h4⟩) | ⟨h0, h1, h2, h4, h5⟩
  · have s0 := mem_choiceToHalfSubset_of_false f i0 h0
    have s1 := mem_choiceToHalfSubset_of_true f i1 h1
    have s2 := mem_choiceToHalfSubset_of_false f i2 h2
    dsimp only [i0, i1, i2] at s0 s1 s2
    by_cases hm_lt : m < n
    · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s0
    · by_cases hm_eq : m < n + 2
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s2
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s1
  · have s0 := mem_choiceToHalfSubset_of_false f i0 h0
    have s1 := mem_choiceToHalfSubset_of_true f i1 h1
    dsimp only [i0, i1] at s0 s1
    by_cases hm_lt : m < n
    · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s0
    · by_cases hm_gt : n + 1 ≤ m
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s1
      · have hm_eq : m = n := by omega
        subst hm_eq
        obtain ⟨j, hj3, hfj⟩ := exists_ge_three_eq hn hne h0 h1 h2
        have hfalse : f j = false := by
          dsimp only [badChoiceCase2] at hfj
          rw [decide_eq_true (by omega)] at hfj
          cases h : f j
          · rfl
          · rw [h] at hfj; exact False.elim (hfj rfl)
        exact natCast_mem_arcCoverZero_of_le (by omega) (by omega)
          (mem_choiceToHalfSubset_of_false f j hfalse)
  · have s0 := mem_choiceToHalfSubset_of_false f i0 h0
    have s1 := mem_choiceToHalfSubset_of_false f i1 h1
    have s2 := mem_choiceToHalfSubset_of_true f i2 h2
    dsimp only [i0, i1, i2] at s0 s1 s2
    by_cases hm_lt : m < n
    · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s0
    · by_cases hm_eq : m = n
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s1
      · by_cases hm_ge : n + 2 ≤ m
        · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s2
        · have hm_eq1 : m = n + 1 := by omega
          subst hm_eq1
          obtain ⟨j, hj3, hfj⟩ := exists_ge_three_eq hn hne h0 h1 h2
          have hfalse : f j = false := by
            dsimp only [badChoiceCase3] at hfj
            rw [decide_eq_true (by omega)] at hfj
            cases h : f j
            · rfl
            · rw [h] at hfj; exact False.elim (hfj rfl)
          exact natCast_mem_arcCoverZero_of_le (by omega) (by omega)
            (mem_choiceToHalfSubset_of_false f j hfalse)
  · have s0 := mem_choiceToHalfSubset_of_true f i0 h0
    have s1 := mem_choiceToHalfSubset_of_false f i1 h1
    have s2 := mem_choiceToHalfSubset_of_true f i2 h2
    dsimp only [i0, i1, i2] at s0 s1 s2
    by_cases hm0 : m = 0
    · subst hm0; exact natCast_mem_arcCoverZero_wrap (by omega) (by omega) s2
    · by_cases hmn : m ≤ n
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s1
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s0
  · have s0 := mem_choiceToHalfSubset_of_true f i0 h0
    have s1 := mem_choiceToHalfSubset_of_false f i1 h1
    dsimp only [i0, i1] at s0 s1
    by_cases hm0 : m = 0
    · subst hm0
      obtain ⟨j, hj3, hfj⟩ := exists_ge_three_eq hn hne h0 h1 h2
      have htrue : f j = true := by
        dsimp only [badChoiceCase5] at hfj
        rw [decide_eq_false (by omega)] at hfj
        cases h : f j
        · rw [h] at hfj; exact False.elim (hfj rfl)
        · rfl
      exact natCast_mem_arcCoverZero_wrap (by omega) (by omega)
        (mem_choiceToHalfSubset_of_true f j htrue)
    · by_cases hmn : m ≤ n
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s1
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s0
  · have s0 := mem_choiceToHalfSubset_of_true f i0 h0
    have s1 := mem_choiceToHalfSubset_of_true f i1 h1
    have s2 := mem_choiceToHalfSubset_of_false f i2 h2
    dsimp only [i0, i1, i2] at s0 s1 s2
    by_cases hm0 : m = 0
    · subst hm0; exact natCast_mem_arcCoverZero_wrap (by omega) (by omega) s1
    · by_cases hm1 : m = 1
      · subst hm1
        obtain ⟨j, hj3, hfj⟩ := exists_ge_three_eq hn hne h0 h1 h2
        have htrue : f j = true := by
          dsimp only [badChoiceCase6] at hfj
          rw [decide_eq_false (by omega)] at hfj
          cases h : f j
          · rw [h] at hfj; exact False.elim (hfj rfl)
          · rfl
        exact natCast_mem_arcCoverZero_wrap (by omega) (by omega)
          (mem_choiceToHalfSubset_of_true f j htrue)
      · by_cases hmn : m ≤ n + 1
        · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s2
        · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s0
  · have s0 := mem_choiceToHalfSubset_of_false f i0 h0
    have s3 := mem_choiceToHalfSubset_of_true f i3 h3
    have s4 := mem_choiceToHalfSubset_of_false f i4 h4
    dsimp only [i0, i3, i4] at s0 s3 s4
    by_cases hm_lt : m < n
    · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s0
    · by_cases hm_lt2 : m < n + 3
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s4
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s3
  · have s0 := mem_choiceToHalfSubset_of_false f i0 h0
    have s4 := mem_choiceToHalfSubset_of_true f i4 h4
    have s5 := mem_choiceToHalfSubset_of_false f i5 h5
    dsimp only [i0, i4, i5] at s0 s4 s5
    by_cases hm_lt : m < n
    · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s0
    · by_cases hm_lt2 : m < n + 4
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s5
      · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s4
  · have s0 := mem_choiceToHalfSubset_of_true f i0 h0
    have s1 := mem_choiceToHalfSubset_of_true f i1 h1
    have s3 := mem_choiceToHalfSubset_of_false f i3 h3
    have s4 := mem_choiceToHalfSubset_of_true f i4 h4
    dsimp only [i0, i1, i3, i4] at s0 s1 s3 s4
    by_cases hm0 : m = 0
    · subst hm0; exact natCast_mem_arcCoverZero_wrap (by omega) (by omega) s1
    · by_cases hm2 : m ≤ 2
      · exact natCast_mem_arcCoverZero_wrap (by omega) (by omega) s4
      · by_cases hmn : m < n
        · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s3
        · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s0
  · have s0 := mem_choiceToHalfSubset_of_true f i0 h0
    have s1 := mem_choiceToHalfSubset_of_true f i1 h1
    have s4 := mem_choiceToHalfSubset_of_false f i4 h4
    have s5 := mem_choiceToHalfSubset_of_true f i5 h5
    dsimp only [i0, i1, i4, i5] at s0 s1 s4 s5
    by_cases hm0 : m = 0
    · subst hm0; exact natCast_mem_arcCoverZero_wrap (by omega) (by omega) s1
    · by_cases hm3 : m ≤ 3
      · exact natCast_mem_arcCoverZero_wrap (by omega) (by omega) s5
      · by_cases hmn : m < n
        · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s4
        · exact natCast_mem_arcCoverZero_of_le (by omega) (by omega) s0

private theorem card_goodChoiceSubfamilies {n : ℕ} (hn : 6 ≤ n) :
    #(goodChoiceSubfamilies hn) = 7 * 2 ^ (n - 3) - 4 := by
  let i0 : Fin n := ⟨0, by omega⟩; let i1 : Fin n := ⟨1, by omega⟩; let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩; let i4 : Fin n := ⟨4, by omega⟩; let i5 : Fin n := ⟨5, by omega⟩
  have hne : ∀ {a b : ℕ} (ha : a < n) (hb : b < n), a ≠ b → (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
    fun _ _ hab h ↦ hab (congrArg Fin.val h)
  let U : Finset (Fin n → Bool) := Finset.univ
  let B1 := U.filter fun f ↦ f i0 = false ∧ f i1 = true ∧ f i2 = false
  let B2 := U.filter fun f ↦ f i0 = false ∧ f i1 = true ∧ f i2 = true
  let B3 := U.filter fun f ↦ f i0 = false ∧ f i1 = false ∧ f i2 = true
  let B4 := U.filter fun f ↦ f i0 = true ∧ f i1 = false ∧ f i2 = true
  let B5 := U.filter fun f ↦ f i0 = true ∧ f i1 = false ∧ f i2 = false
  let B6 := U.filter fun f ↦ f i0 = true ∧ f i1 = true ∧ f i2 = false
  let C2 := Finset.erase B2 (badChoiceCase2 n); let C3 := Finset.erase B3 (badChoiceCase3 n)
  let C5 := Finset.erase B5 (badChoiceCase5 n); let C6 := Finset.erase B6 (badChoiceCase6 n)
  let C7a := U.filter fun f ↦
    f i0 = false ∧ f i1 = false ∧ f i2 = false ∧ f i3 = true ∧ f i4 = false
  let C7b := U.filter fun f ↦
    f i0 = false ∧ f i1 = false ∧ f i2 = false ∧ f i4 = true ∧ f i5 = false
  let C8a := U.filter fun f ↦ f i0 = true ∧ f i1 = true ∧ f i2 = true ∧ f i3 = false ∧ f i4 = true
  let C8b := U.filter fun f ↦ f i0 = true ∧ f i1 = true ∧ f i2 = true ∧ f i4 = false ∧ f i5 = true
  have hc1 : #B1 = 2 ^ (n - 3) :=
    card_filter_three (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      false true false
  have hc2 : #C2 = 2 ^ (n - 3) - 1 := by
    rw [Finset.card_erase_of_mem,
      card_filter_three (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
        false true true]
    simp [B2, U, badChoiceCase2, i0, i1, i2]
  have hc3 : #C3 = 2 ^ (n - 3) - 1 := by
    rw [Finset.card_erase_of_mem,
      card_filter_three (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
        false false true]
    simp [B3, U, badChoiceCase3, i0, i1, i2]
  have hc4 : #B4 = 2 ^ (n - 3) :=
    card_filter_three (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      true false true
  have hc5 : #C5 = 2 ^ (n - 3) - 1 := by
    rw [Finset.card_erase_of_mem,
      card_filter_three (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
        true false false]
    simp [B5, U, badChoiceCase5, i0, i1, i2]
  have hc6 : #C6 = 2 ^ (n - 3) - 1 := by
    rw [Finset.card_erase_of_mem,
      card_filter_three (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
        true true false]
    simp [B6, U, badChoiceCase6, i0, i1, i2]
  have hc7a : #C7a = 2 ^ (n - 5) :=
    card_filter_five (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) false false false true false
  have hc7b : #C7b = 2 ^ (n - 5) :=
    card_filter_five (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) false false false true false
  have hc8a : #C8a = 2 ^ (n - 5) :=
    card_filter_five (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) true true true false true
  have hc8b : #C8b = 2 ^ (n - 5) :=
    card_filter_five (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide))
      (hne _ _ (by decide)) (hne _ _ (by decide)) (hne _ _ (by decide)) true true true false true
  have hcard_union : #(goodChoiceSubfamilies hn) =
      #B1 + #C2 + #C3 + #B4 + #C5 + #C6 + #C7a + #C7b + #C8a + #C8b := by
    let σ : (Fin n → Bool) → Bool × Bool × Bool × Bool := fun f ↦ (f i0, f i1, f i2, f i4)
    have hσB1 : ∀ f ∈ B1, σ f ∈
        ({(false, true, false, false), (false, true, false, true)} : Finset _) := fun f hf ↦ by
      simp only [B1, U, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨h0, h1, h2⟩; dsimp only [σ]; rw [h0, h1, h2]; cases f i4 <;> decide
    have hσC2 : ∀ f ∈ C2, σ f ∈
        ({(false, true, true, false), (false, true, true, true)} : Finset _) := fun f hf ↦ by
      have hf' := Finset.mem_of_mem_erase hf
      simp only [B2, U, Finset.mem_filter, Finset.mem_univ, true_and] at hf'
      rcases hf' with ⟨h0, h1, h2⟩; dsimp only [σ]; rw [h0, h1, h2]; cases f i4 <;> decide
    have hσC3 : ∀ f ∈ C3, σ f ∈
        ({(false, false, true, false), (false, false, true, true)} : Finset _) := fun f hf ↦ by
      have hf' := Finset.mem_of_mem_erase hf
      simp only [B3, U, Finset.mem_filter, Finset.mem_univ, true_and] at hf'
      rcases hf' with ⟨h0, h1, h2⟩; dsimp only [σ]; rw [h0, h1, h2]; cases f i4 <;> decide
    have hσB4 : ∀ f ∈ B4, σ f ∈
        ({(true, false, true, false), (true, false, true, true)} : Finset _) := fun f hf ↦ by
      simp only [B4, U, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨h0, h1, h2⟩; dsimp only [σ]; rw [h0, h1, h2]; cases f i4 <;> decide
    have hσC5 : ∀ f ∈ C5, σ f ∈
        ({(true, false, false, false), (true, false, false, true)} : Finset _) := fun f hf ↦ by
      have hf' := Finset.mem_of_mem_erase hf
      simp only [B5, U, Finset.mem_filter, Finset.mem_univ, true_and] at hf'
      rcases hf' with ⟨h0, h1, h2⟩; dsimp only [σ]; rw [h0, h1, h2]; cases f i4 <;> decide
    have hσC6 : ∀ f ∈ C6, σ f ∈
        ({(true, true, false, false), (true, true, false, true)} : Finset _) := fun f hf ↦ by
      have hf' := Finset.mem_of_mem_erase hf
      simp only [B6, U, Finset.mem_filter, Finset.mem_univ, true_and] at hf'
      rcases hf' with ⟨h0, h1, h2⟩; dsimp only [σ]; rw [h0, h1, h2]; cases f i4 <;> decide
    have hσC7a : ∀ f ∈ C7a, σ f ∈ ({(false, false, false, false)} : Finset _) := fun f hf ↦ by
      simp only [C7a, U, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨h0, h1, h2, _, h4⟩; dsimp only [σ]; rw [h0, h1, h2, h4]; decide
    have hσC7b : ∀ f ∈ C7b, σ f ∈ ({(false, false, false, true)} : Finset _) := fun f hf ↦ by
      simp only [C7b, U, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨h0, h1, h2, h4, _⟩; dsimp only [σ]; rw [h0, h1, h2, h4]; decide
    have hσC8a : ∀ f ∈ C8a, σ f ∈ ({(true, true, true, true)} : Finset _) := fun f hf ↦ by
      simp only [C8a, U, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨h0, h1, h2, _, h4⟩; dsimp only [σ]; rw [h0, h1, h2, h4]; decide
    have hσC8b : ∀ f ∈ C8b, σ f ∈ ({(true, true, true, false)} : Finset _) := fun f hf ↦ by
      simp only [C8b, U, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨h0, h1, h2, h4, _⟩; dsimp only [σ]; rw [h0, h1, h2, h4]; decide
    have hd_union : ∀ {s t : Finset (Fin n → Bool)} {S T : Finset (Bool × Bool × Bool × Bool)},
        (∀ f ∈ s, σ f ∈ S) → (∀ f ∈ t, σ f ∈ T) → Disjoint S T →
        #(s ∪ t) = #s + #t ∧ ∀ f ∈ s ∪ t, σ f ∈ S ∪ T := by
      intro s t S T hs ht hST
      refine ⟨Finset.card_union_of_disjoint ?_, fun f hf ↦ ?_⟩
      · rw [Finset.disjoint_left] at hST ⊢; exact fun f hfs hft ↦ hST (hs f hfs) (ht f hft)
      · rcases Finset.mem_union.mp hf with h | h
        · exact Finset.mem_union_left _ (hs f h)
        · exact Finset.mem_union_right _ (ht f h)
    obtain ⟨hc12, hσ12⟩ := hd_union hσB1 hσC2 (by decide)
    obtain ⟨hc123, hσ123⟩ := hd_union hσ12 hσC3 (by decide)
    obtain ⟨hc1234, hσ1234⟩ := hd_union hσ123 hσB4 (by decide)
    obtain ⟨hc12345, hσ12345⟩ := hd_union hσ1234 hσC5 (by decide)
    obtain ⟨hc123456, hσ123456⟩ := hd_union hσ12345 hσC6 (by decide)
    obtain ⟨hc1234567a, hσ1234567a⟩ := hd_union hσ123456 hσC7a (by decide)
    obtain ⟨hc1234567b, hσ1234567b⟩ := hd_union hσ1234567a hσC7b (by decide)
    obtain ⟨hc12345678a, hσ12345678a⟩ := hd_union hσ1234567b hσC8a (by decide)
    obtain ⟨hc12345678b, _⟩ := hd_union hσ12345678a hσC8b (by decide)
    change #(((((((((B1 ∪ C2) ∪ C3) ∪ B4) ∪ C5) ∪ C6) ∪ C7a) ∪ C7b) ∪ C8a) ∪ C8b) = _
    omega
  rw [hcard_union, hc1, hc2, hc3, hc4, hc5, hc6, hc7a, hc7b, hc8a, hc8b]
  have hpow : 2 ^ (n - 3) = 4 * 2 ^ (n - 5) := by
    have hsplit : n - 3 = (n - 5) + 2 := by omega
    rw [hsplit, pow_add]; ring
  have hpow_pos : 1 ≤ 2 ^ (n - 5) := Nat.one_le_two_pow
  omega

/-- For $n \ge 6$ and all $r \in \mathbb{N}$, there are at least $7 \cdot 2^{n-3} - 4$ subsets
$\mathcal{S} \subseteq \mathbb{Z}/2n\mathbb{Z}$ of cardinality $n$ with
$n \notin \mathcal{S} - \mathcal{S}$ such that
$\{r + t + s : 0 \le t \le n - 1,\, s \in \mathcal{S}\} = \mathbb{Z}/2n\mathbb{Z}$
(generalizing `Lemma 2.5`, `Main.tex:424-427`). -/
theorem card_antipodalFree_arc_add_eq_univ {n r : ℕ} [NeZero n] (hn : 6 ≤ n) :
    #((antipodalFreeHalfSubsets n).filter fun S ↦
      ((Finset.range n) ×ˢ S).image
        (fun p ↦ ((r : ℕ) : ZMod (2 * n)) + (p.1 : ZMod (2 * n)) + p.2) = Finset.univ) ≥
      7 * 2 ^ (n - 3) - 4 := by
  have hn1 : 1 ≤ n := by omega
  let goodSets := (goodChoiceSubfamilies hn).image (choiceToHalfSubset n)
  have hsub : goodSets ⊆ (antipodalFreeHalfSubsets n).filter fun S ↦
      ((Finset.range n) ×ˢ S).image
        (fun p ↦ ((r : ℕ) : ZMod (2 * n)) + (p.1 : ZMod (2 * n)) + p.2) = Finset.univ := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨f, hf, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨choiceToHalfSubset_mem_antipodalFree hn1 f, ?_⟩
    exact (arc_add_eq_univ_iff_arcCoverZero ((r : ℕ) : ZMod (2 * n)) _).mpr
      (goodChoiceSubfamilies_arcCoverZero hn hf)
  calc
    7 * 2 ^ (n - 3) - 4
      = #(goodChoiceSubfamilies hn) := (card_goodChoiceSubfamilies hn).symm
    _ = #goodSets :=
      (Finset.card_image_of_injOn ((choiceToHalfSubset_injective hn1).injOn)).symm
    _ ≤ #((antipodalFreeHalfSubsets n).filter fun S ↦
          ((Finset.range n) ×ˢ S).image
            (fun p ↦ ((r : ℕ) : ZMod (2 * n)) + (p.1 : ZMod (2 * n)) + p.2) = Finset.univ) :=
      Finset.card_le_card hsub

end Papers.arxiv_2602_09073
