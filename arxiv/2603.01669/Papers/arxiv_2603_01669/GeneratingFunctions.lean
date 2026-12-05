module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. P. Thejitha, S. N. Fathima, "Overcolored
   Partition Restricted by Parity of the Parts", arXiv:2603.01669 (v3),
   https://arxiv.org/abs/2603.01669. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_01669.Defs

/-!
# Generating Functions for Colored, Parity-Colored, and Overcolored Partitions

Section 1 generating-function identities over arbitrary commutative rings `R` for $k$-colored
partitions (`coloredPartitionSeries`), parity-colored partitions (`parityColoredSeries`,
`\label{gf0}`), classical overpartitions (`Nat.Partition.overpartitionSeries`), and
parity-restricted overcolored partitions (`overcoloredSeries`, `evenOvercoloredSeries`,
`oddOvercoloredSeries`, `\label{gf}`, `\label{1}`, `\label{2}`), proved under standard Lean
axioms via combinatorial bijections and upstream Euler/pentagonal series relations.

## Main declarations

- `Papers.«arxiv-2603.01669».coloredPartitionSeries_mul_eulerSeries_pow`,
  `Papers.«arxiv-2603.01669».coloredPartitionSeries_eq_eulerPow`: $k$-colored generating series
  $\sum_{n \ge 0} p_k(n) q^n = f_1^{-k}$.
- `Papers.«arxiv-2603.01669».evenPalette`, `Papers.«arxiv-2603.01669».oddPalette`,
  `Papers.«arxiv-2603.01669».parityColoredSeries_mul_eulerSeries`,
  `Papers.«arxiv-2603.01669».parityColoredSeries_eq_eulerPow`: parity-colored generating series
  $\sum_{n \ge 0} a_{r,s}(n) q^n = f_2^{s-r} / f_1^s$ (`\label{gf0}`).
- `Papers.«arxiv-2603.01669».overpartitionSeries_eq_eulerPow`: classical overpartition generating
  series $\sum_{n \ge 0} \bar{p}(n) q^n = f_2 / f_1^2$.
- `Papers.«arxiv-2603.01669».DistinctColoredPartition`,
  `Papers.«arxiv-2603.01669».distinctColoredCount`,
  `Papers.«arxiv-2603.01669».distinctColoredSeries`: distinct colored partitions and their
  factorization identities.
- `Papers.«arxiv-2603.01669».overcoloredSeries_eq_eulerPow`,
  `Papers.«arxiv-2603.01669».overcoloredSeries_mul_eulerPow_denom`,
  `Papers.«arxiv-2603.01669».evenOvercoloredSeries_eq_eulerPow`,
  `Papers.«arxiv-2603.01669».oddOvercoloredSeries_eq_eulerPow`: generating functions for
  $\bar{a}_{r,s}(n)$, $\bar{a}_r^*(n)$, and $\bar{a}_s(n)$ (`\label{gf}`, `\label{1}`,
  `\label{2}`).

## Source correspondence

Corresponds to all generating-function identities in Section 1 of
`Paper_4.tex` (`arXiv:2603.01669v3`):
- `L122`: `coloredPartitionSeries_eq_eulerPow`.
- `L127–129` (`\label{gf0}`): `parityColoredSeries_eq_eulerPow`.
- `L137`: `overpartitionSeries_eq_eulerPow`.
- `L140–142` (`\label{1}`): `evenOvercoloredSeries_eq_eulerPow`.
- `L174–176` (`\label{2}`), `L178–180` (`\label{gf}`): `oddOvercoloredSeries_eq_eulerPow`,
  `overcoloredSeries_eq_eulerPow`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_01669

open PowerSeries

/-! ### Private Helpers -/

private lemma coeff_expand_two_eq_ite {R : Type*} [CommRing R] {n : ℕ} (f : R⟦X⟧)
    (c : ℕ → ℕ) (hf : ∀ m, coeff m f = (c m : R)) :
    ((if Even n then c (n / 2) else 0 : ℕ) : R) = coeff n (expand 2 (NeZero.ne 2) f) := by
  rw [PowerSeries.coeff_expand 2 (NeZero.ne 2) f]
  split_ifs with h1 h2 h2
  · exact (hf (n / 2)).symm
  · exact absurd (even_iff_two_dvd.mp h1) h2
  · exact absurd (even_iff_two_dvd.mpr h2) h1
  · exact Nat.cast_zero

private lemma even_sum_map_fst_of_forall_even {s : Multiset (ℕ × ℕ)}
    (hs : ∀ p ∈ s, Even p.1) : Even (s.map Prod.fst).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact (hs a (Multiset.mem_cons_self a s)).add
      (ih fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp))

private lemma even_finset_sum_fst_of_forall_even {s : Finset (ℕ × ℕ)}
    (hs : ∀ p ∈ s, Even p.1) : Even (∑ p ∈ s, p.1) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hs a (Finset.mem_insert_self a s)).add
      (ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp))

private lemma weightedPartitionSeries_zero_fun (R : Type*) [Semiring R] :
    weightedPartitionSeries R (fun _ ↦ 0) = 1 := by
  ext n
  rw [coeff_weightedPartitionSeries, Combinatorics.weightedPartitionCount_zero_fun]
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

private lemma sum_map_div_two_of_even {s : Multiset (ℕ × ℕ)} (hs : ∀ p ∈ s, Even p.1) :
    2 * (s.map fun p ↦ p.1 / 2).sum = (s.map Prod.fst).sum := by
  have hmul : (Multiset.map (fun i ↦ 2 * i) (s.map fun p ↦ p.1 / 2)).sum =
      2 * (Multiset.map (fun i : ℕ ↦ i) (s.map fun p ↦ p.1 / 2)).sum :=
    Multiset.sum_map_mul_left
  rw [Multiset.map_id'] at hmul
  rw [← hmul, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun p hmem ↦ ?_
  obtain ⟨k, hk⟩ := hs p hmem
  dsimp; omega

private lemma sum_map_two_mul_pair_fst (s : Multiset ℕ) :
    ((s.map fun m ↦ (2 * m, 0)).map Prod.fst).sum = 2 * s.sum := by
  have hmul : (Multiset.map (fun i ↦ 2 * i) s).sum =
      2 * (Multiset.map (fun i : ℕ ↦ i) s).sum := Multiset.sum_map_mul_left
  rw [Multiset.map_id'] at hmul
  rw [Multiset.map_map]
  simpa using hmul

private lemma map_two_mul_div_two_eq {s : Multiset (ℕ × ℕ)}
    (hs : ∀ p ∈ s, Even p.1 ∧ p.2 = 0) :
    (s.map fun p ↦ p.1 / 2).map (fun m ↦ (2 * m, 0)) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' s]
  refine Multiset.map_congr rfl fun p hmem ↦ ?_
  obtain ⟨⟨k, hk⟩, hc⟩ := hs p hmem
  exact Prod.ext (by dsimp; omega) hc.symm

private lemma map_div_two_two_mul_eq (s : Multiset ℕ) :
    (s.map fun m ↦ (2 * m, 0)).map (fun p ↦ p.1 / 2) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id' s]
  exact Multiset.map_congr rfl fun m _ ↦ by dsimp; omega

private lemma weightedPartitionSeries_nsmul (R : Type*) [CommRing R] (k : ℕ) (α : ℕ → ℕ) :
    weightedPartitionSeries R (fun m ↦ k * α m) = weightedPartitionSeries R α ^ k := by
  induction k with
  | zero => simp [weightedPartitionSeries_zero_fun]
  | succ k ih =>
    have hfun : (fun m ↦ (k + 1) * α m) = fun m ↦ k * α m + α m := by
      ext m; ring
    rw [hfun, weightedPartitionSeries_add, ih, pow_succ]

/-! ### $k$-Colored Partitions $p_k(n)$ -/

section KColored

/-- Generating series of $0$-colored partitions equals $1$. -/
@[simp]
theorem coloredPartitionSeries_zero (R : Type*) [Semiring R] :
    coloredPartitionSeries R 0 = 1 := by
  rw [coloredPartitionSeries_eq_weightedPartitionSeries]
  exact weightedPartitionSeries_zero_fun R

/-- Generating series of $1$-colored partitions equals the unrestricted partition series. -/
theorem coloredPartitionSeries_one (R : Type*) [CommRing R] :
    coloredPartitionSeries R 1 = Nat.Partition.partitionSeries R := by
  rw [coloredPartitionSeries_eq_weightedPartitionSeries, weightedPartitionSeries_const_one]

/-- Inductive factorization `coloredPartitionSeries R (k + 1) = ... * P(q)`. -/
theorem coloredPartitionSeries_succ (R : Type*) [CommRing R] (k : ℕ) :
    coloredPartitionSeries R (k + 1) =
      coloredPartitionSeries R k * Nat.Partition.partitionSeries R := by
  rw [coloredPartitionSeries_eq_weightedPartitionSeries,
    coloredPartitionSeries_eq_weightedPartitionSeries, ← weightedPartitionSeries_const_one R,
    ← weightedPartitionSeries_add]

/-- Generating series of $k$-colored partitions equals `Nat.Partition.partitionSeries R ^ k`. -/
theorem coloredPartitionSeries_eq_partitionSeries_pow (R : Type*) [CommRing R] (k : ℕ) :
    coloredPartitionSeries R k = Nat.Partition.partitionSeries R ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [coloredPartitionSeries_succ, ih, pow_succ]

/-- Denominator-free generating-function identity
$\bigl(\sum_{n \ge 0} p_k(n) q^n\bigr) f_1^k = 1$. -/
theorem coloredPartitionSeries_mul_eulerSeries_pow (R : Type*) [CommRing R] (k : ℕ) :
    coloredPartitionSeries R k * eulerSeries R 1 one_ne_zero ^ k = 1 := by
  rw [coloredPartitionSeries_eq_partitionSeries_pow, eulerSeries_one, ← mul_pow,
    Nat.Partition.partitionSeries_mul_pentagonalSeries, one_pow]

/-- Generating function for $k$-colored partitions:
$\sum_{n \ge 0} p_k(n) q^n = f_1^{-k}$. -/
theorem coloredPartitionSeries_eq_eulerPow (R : Type*) [CommRing R] (k : ℕ) :
    coloredPartitionSeries R k = eulerPow R 1 one_ne_zero (-(k : ℤ)) := by
  calc coloredPartitionSeries R k
      = (coloredPartitionSeries R k * eulerSeries R 1 one_ne_zero ^ k) *
          eulerPow R 1 one_ne_zero (-(k : ℤ)) := by
          rw [mul_assoc, ← eulerPow_natCast, eulerPow_mul_neg_cancel, mul_one]
    _ = eulerPow R 1 one_ne_zero (-(k : ℤ)) := by
          rw [coloredPartitionSeries_mul_eulerSeries_pow, one_mul]

end KColored

/-! ### Parity-Colored Partitions $a_{r,s}(n)$ (`\label{gf0}`) -/

section ParityColored

/-- Color multiplicity assigning $1$ color to even part sizes and $0$ colors to odd part sizes.
-/
def evenPalette : ℕ → ℕ :=
  fun m ↦ if Even m then 1 else 0

/-- Definitional unfolding of `evenPalette`. -/
theorem evenPalette_def : evenPalette = fun m ↦ if Even m then 1 else 0 := by
  rfl

/-- Application lemma for `evenPalette`. -/
@[simp]
theorem evenPalette_apply (m : ℕ) : evenPalette m = if Even m then 1 else 0 := by
  rfl

/-- Color multiplicity assigning $0$ colors to even part sizes and $1$ color to odd part sizes. -/
def oddPalette : ℕ → ℕ :=
  fun m ↦ if Even m then 0 else 1

/-- Definitional unfolding of `oddPalette`. -/
theorem oddPalette_def : oddPalette = fun m ↦ if Even m then 0 else 1 := by
  rfl

/-- Application lemma for `oddPalette`. -/
@[simp]
theorem oddPalette_apply (m : ℕ) : oddPalette m = if Even m then 0 else 1 := by
  rfl

/-- Pointwise decomposition `evenPalette m + oddPalette m = 1`. -/
theorem evenPalette_add_oddPalette (m : ℕ) : evenPalette m + oddPalette m = 1 := by
  by_cases hm : Even m <;> simp [hm]

/-- Decomposition of `parityPalette r s` into even-part and odd-part palettes. -/
theorem parityPalette_eq_add_mul (r s m : ℕ) :
    parityPalette r s m = r * evenPalette m + s * oddPalette m := by
  by_cases hm : Even m <;> simp [hm]

private lemma even_of_coloredPartition_evenPalette {n : ℕ}
    (Λ : Combinatorics.ColoredPartition evenPalette n) :
    Even n ∧ ∀ p ∈ Λ.parts, Even p.1 ∧ p.2 = 0 := by
  have hpart : ∀ p ∈ Λ.parts, Even p.1 ∧ p.2 = 0 := by
    intro p hp
    have hc := Λ.parts_color hp
    rw [evenPalette_apply] at hc
    by_cases hev : Even p.1
    · simp only [hev, ↓reduceIte] at hc
      exact ⟨hev, Nat.lt_one_iff.mp hc⟩
    · simp only [hev, ↓reduceIte] at hc
      exact absurd hc (Nat.not_lt_zero _)
  refine ⟨?_, hpart⟩
  rw [← Λ.parts_sum]
  exact even_sum_map_fst_of_forall_even fun p hp ↦ (hpart p hp).1

private def coloredPartitionEvenPaletteEquiv {n : ℕ} (hn : Even n) :
    Combinatorics.ColoredPartition evenPalette n ≃ Nat.Partition (n / 2) where
  toFun Λ :=
    let hp := even_of_coloredPartition_evenPalette Λ
    { parts := Λ.parts.map fun p ↦ p.1 / 2
      parts_pos := fun {m} hm ↦ by
        obtain ⟨p, hmem, rfl⟩ := Multiset.mem_map.mp hm
        have hpos := Λ.parts_pos hmem
        obtain ⟨k, hk⟩ := (hp.2 p hmem).1
        omega
      parts_sum := by
        have h2 := sum_map_div_two_of_even fun p hmem ↦ (hp.2 p hmem).1
        rw [Λ.parts_sum] at h2
        omega }
  invFun q :=
    { parts := q.parts.map fun m ↦ (2 * m, 0)
      parts_pos := fun {p} hp ↦ by
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hp
        have := q.parts_pos hm
        omega
      parts_color := fun {p} hp ↦ by
        obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hp
        simp
      parts_sum := by
        rw [sum_map_two_mul_pair_fst, q.parts_sum]
        obtain ⟨k, hk⟩ := hn
        omega }
  left_inv Λ :=
    Combinatorics.ColoredPartition.ext <|
      map_two_mul_div_two_eq (even_of_coloredPartition_evenPalette Λ).2
  right_inv q :=
    Nat.Partition.ext (map_div_two_two_mul_eq q.parts)

/-- Counting formula for even-only monochromatic partitions. -/
theorem weightedPartitionCount_evenPalette (n : ℕ) :
    Combinatorics.weightedPartitionCount evenPalette n =
      if Even n then Fintype.card (Nat.Partition (n / 2)) else 0 := by
  rw [← Combinatorics.card_coloredPartition]
  by_cases hn : Even n
  · simp only [hn, ↓reduceIte]
    exact Fintype.card_congr (coloredPartitionEvenPaletteEquiv hn)
  · simp only [hn, ↓reduceIte]
    have hempty : IsEmpty (Combinatorics.ColoredPartition evenPalette n) :=
      ⟨fun Λ ↦ hn (even_of_coloredPartition_evenPalette Λ).1⟩
    exact Fintype.card_eq_zero

/-- Generating series of `evenPalette` equals `expand 2 (Nat.Partition.partitionSeries R)`. -/
theorem weightedPartitionSeries_evenPalette (R : Type*) [CommRing R] :
    weightedPartitionSeries R evenPalette =
      expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) := by
  ext n
  rw [coeff_weightedPartitionSeries, weightedPartitionCount_evenPalette,
    coeff_expand_two_eq_ite (Nat.Partition.partitionSeries R)
      (fun m ↦ Fintype.card (Nat.Partition m)) (Nat.Partition.coeff_partitionSeries R)]

/-- Product relation `weightedPartitionSeries R evenPalette * eulerSeries R 2 _ = 1`. -/
theorem weightedPartitionSeries_evenPalette_mul_eulerSeries (R : Type*) [CommRing R] :
    weightedPartitionSeries R evenPalette * eulerSeries R 2 (NeZero.ne 2) = 1 := by
  rw [weightedPartitionSeries_evenPalette, eulerSeries_def, ← map_mul,
    Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]

/-- Product relation between `oddPalette`, `evenPalette`, and `Nat.Partition.partitionSeries`. -/
theorem weightedPartitionSeries_oddPalette_mul_evenPalette (R : Type*) [CommRing R] :
    weightedPartitionSeries R oddPalette * weightedPartitionSeries R evenPalette =
      Nat.Partition.partitionSeries R := by
  rw [← weightedPartitionSeries_add, ← weightedPartitionSeries_const_one R]
  congr 1
  ext m
  rw [add_comm]
  exact evenPalette_add_oddPalette m

/-- Product relation
`weightedPartitionSeries R oddPalette * expand 2 _ (partitionSeries R) = partitionSeries R`. -/
theorem weightedPartitionSeries_oddPalette_mul_expand_partitionSeries (R : Type*) [CommRing R] :
    weightedPartitionSeries R oddPalette *
        expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) =
      Nat.Partition.partitionSeries R := by
  rw [← weightedPartitionSeries_evenPalette,
    weightedPartitionSeries_oddPalette_mul_evenPalette]

/-- Product relation `weightedPartitionSeries R oddPalette * f_1 = f_2`. -/
theorem weightedPartitionSeries_oddPalette_mul_eulerSeries (R : Type*) [CommRing R] :
    weightedPartitionSeries R oddPalette * eulerSeries R 1 one_ne_zero =
      eulerSeries R 2 (NeZero.ne 2) := by
  calc weightedPartitionSeries R oddPalette * eulerSeries R 1 one_ne_zero
      = weightedPartitionSeries R oddPalette *
          (weightedPartitionSeries R evenPalette * eulerSeries R 2 (NeZero.ne 2)) *
          eulerSeries R 1 one_ne_zero := by
          rw [weightedPartitionSeries_evenPalette_mul_eulerSeries, mul_one]
    _ = ((weightedPartitionSeries R oddPalette * weightedPartitionSeries R evenPalette) *
          eulerSeries R 1 one_ne_zero) * eulerSeries R 2 (NeZero.ne 2) := by ring
    _ = eulerSeries R 2 (NeZero.ne 2) := by
          rw [weightedPartitionSeries_oddPalette_mul_evenPalette, eulerSeries_one,
            Nat.Partition.partitionSeries_mul_pentagonalSeries, one_mul]

/-- Factorization of `parityColoredSeries R r s` into even- and odd-part series powers. -/
theorem parityColoredSeries_eq_pow (R : Type*) [CommRing R] (r s : ℕ) :
    parityColoredSeries R r s =
      weightedPartitionSeries R evenPalette ^ r * weightedPartitionSeries R oddPalette ^ s := by
  rw [parityColoredSeries_eq_weightedPartitionSeries]
  have hpal : parityPalette r s = fun m ↦ r * evenPalette m + s * oddPalette m := by
    ext m; exact parityPalette_eq_add_mul r s m
  rw [hpal, weightedPartitionSeries_add, weightedPartitionSeries_nsmul,
    weightedPartitionSeries_nsmul]

/-- Denominator-free generating-function identity `\label{gf0}` for $a_{r,s}(n)$:
$\bigl(\sum_{n \ge 0} a_{r,s}(n) q^n\bigr) f_2^r f_1^s = f_2^s$. -/
theorem parityColoredSeries_mul_eulerSeries (R : Type*) [CommRing R] (r s : ℕ) :
    parityColoredSeries R r s * eulerSeries R 2 (NeZero.ne 2) ^ r *
        eulerSeries R 1 one_ne_zero ^ s =
      eulerSeries R 2 (NeZero.ne 2) ^ s := by
  calc parityColoredSeries R r s * eulerSeries R 2 (NeZero.ne 2) ^ r *
          eulerSeries R 1 one_ne_zero ^ s
      = (weightedPartitionSeries R evenPalette * eulerSeries R 2 (NeZero.ne 2)) ^ r *
          (weightedPartitionSeries R oddPalette * eulerSeries R 1 one_ne_zero) ^ s := by
          rw [parityColoredSeries_eq_pow]; ring
    _ = eulerSeries R 2 (NeZero.ne 2) ^ s := by
          rw [weightedPartitionSeries_evenPalette_mul_eulerSeries,
            weightedPartitionSeries_oddPalette_mul_eulerSeries, one_pow, one_mul]

/-- Generating function `\label{gf0}` for parity-colored partitions:
$\sum_{n \ge 0} a_{r,s}(n) q^n = f_2^{s-r} f_1^{-s}$. -/
theorem parityColoredSeries_eq_eulerPow (R : Type*) [CommRing R] (r s : ℕ) :
    parityColoredSeries R r s =
      eulerPow R 2 (NeZero.ne 2) ((s : ℤ) - r) * eulerPow R 1 one_ne_zero (-(s : ℤ)) := by
  have hmul : (parityColoredSeries R r s * eulerSeries R 2 (NeZero.ne 2) ^ r *
      eulerSeries R 1 one_ne_zero ^ s) *
      (eulerPow R 2 (NeZero.ne 2) (-(r : ℤ)) * eulerPow R 1 one_ne_zero (-(s : ℤ))) =
      eulerSeries R 2 (NeZero.ne 2) ^ s *
        (eulerPow R 2 (NeZero.ne 2) (-(r : ℤ)) * eulerPow R 1 one_ne_zero (-(s : ℤ))) :=
    congrArg (· * (eulerPow R 2 (NeZero.ne 2) (-(r : ℤ)) * eulerPow R 1 one_ne_zero (-(s : ℤ))))
      (parityColoredSeries_mul_eulerSeries R r s)
  have hlhs : (parityColoredSeries R r s * eulerSeries R 2 (NeZero.ne 2) ^ r *
      eulerSeries R 1 one_ne_zero ^ s) *
      (eulerPow R 2 (NeZero.ne 2) (-(r : ℤ)) * eulerPow R 1 one_ne_zero (-(s : ℤ))) =
      parityColoredSeries R r s := by
    calc (parityColoredSeries R r s * eulerSeries R 2 (NeZero.ne 2) ^ r *
            eulerSeries R 1 one_ne_zero ^ s) *
            (eulerPow R 2 (NeZero.ne 2) (-(r : ℤ)) * eulerPow R 1 one_ne_zero (-(s : ℤ)))
        = parityColoredSeries R r s *
            ((eulerPow R 2 (NeZero.ne 2) (r : ℤ) * eulerPow R 2 (NeZero.ne 2) (-(r : ℤ))) *
              (eulerPow R 1 one_ne_zero (s : ℤ) * eulerPow R 1 one_ne_zero (-(s : ℤ)))) := by
            rw [eulerPow_natCast, eulerPow_natCast]; ring
      _ = parityColoredSeries R r s := by
            rw [eulerPow_mul_neg_cancel, eulerPow_mul_neg_cancel, one_mul, mul_one]
  have hrhs : eulerSeries R 2 (NeZero.ne 2) ^ s *
      (eulerPow R 2 (NeZero.ne 2) (-(r : ℤ)) * eulerPow R 1 one_ne_zero (-(s : ℤ))) =
      eulerPow R 2 (NeZero.ne 2) ((s : ℤ) - r) * eulerPow R 1 one_ne_zero (-(s : ℤ)) := by
    rw [← eulerPow_natCast, ← mul_assoc, ← eulerPow_add, ← sub_eq_add_neg]
  rw [← hlhs, hmul, hrhs]

end ParityColored

/-! ### Classical Overpartition Generating Function -/

/-- Generating function for classical overpartitions:
$\sum_{n \ge 0} \bar{p}(n) q^n = f_2 f_1^{-2}$. -/
theorem overpartitionSeries_eq_eulerPow (R : Type*) [CommRing R] :
    Nat.Partition.overpartitionSeries R =
      eulerPow R 2 (NeZero.ne 2) 1 * eulerPow R 1 one_ne_zero (-2) := by
  have hsq : Nat.Partition.overpartitionSeries R * eulerSeries R 1 one_ne_zero ^ 2 =
      eulerSeries R 2 (NeZero.ne 2) := by
    rw [eulerSeries_one, eulerSeries_def,
      Nat.Partition.overpartitionSeries_mul_pentagonalSeries_sq]
  calc Nat.Partition.overpartitionSeries R
      = (Nat.Partition.overpartitionSeries R * eulerSeries R 1 one_ne_zero ^ 2) *
          eulerPow R 1 one_ne_zero (-2) := by
          rw [mul_assoc, ← eulerPow_natCast, show ((2 : ℕ) : ℤ) = 2 by rfl,
            eulerPow_mul_neg_cancel, mul_one]
    _ = eulerPow R 2 (NeZero.ne 2) 1 * eulerPow R 1 one_ne_zero (-2) := by
          rw [hsq, eulerPow_one]

/-! ### Distinct Colored Partitions and Overcolored Generating Functions -/

/-- A distinct colored partition of `n` with color multiplicity sequence `α : ℕ → ℕ`, represented
as a finite set of distinct `(size, color)` pairs `(m, c)` with `0 < m`, `c < α m`, and part
sizes summing to `n`. -/
@[ext]
structure DistinctColoredPartition (α : ℕ → ℕ) (n : ℕ) where
  /-- Set of distinct colored parts `(size, color)`. -/
  parts : Finset (ℕ × ℕ)
  /-- Every part size is strictly positive. -/
  parts_pos : ∀ {p}, p ∈ parts → 0 < p.1
  /-- Every part color is strictly less than `α p.1`. -/
  parts_color : ∀ {p}, p ∈ parts → p.2 < α p.1
  /-- Sum of all part sizes equals `n`. -/
  parts_sum : ∑ p ∈ parts, p.1 = n
  deriving DecidableEq

namespace DistinctColoredPartition

/-- Equivalence between `DistinctColoredPartition α n` and nodup colored partitions of `n`. -/
def equivColoredPartitionNodup (α : ℕ → ℕ) (n : ℕ) :
    DistinctColoredPartition α n ≃
      {Λ : Combinatorics.ColoredPartition α n // Λ.parts.Nodup} where
  toFun D :=
    ⟨{ parts := D.parts.val
       parts_pos := fun hp ↦ D.parts_pos hp
       parts_color := fun hp ↦ D.parts_color hp
       parts_sum := D.parts_sum }, D.parts.nodup⟩
  invFun Λ :=
    { parts := ⟨Λ.1.parts, Λ.2⟩
      parts_pos := fun hp ↦ Λ.1.parts_pos hp
      parts_color := fun hp ↦ Λ.1.parts_color hp
      parts_sum := Λ.1.parts_sum }
  left_inv _ := by rfl
  right_inv _ := by rfl

/-- Finite enumeration of all distinct `α`-colored partitions of `n`. -/
noncomputable instance instFintype (α : ℕ → ℕ) (n : ℕ) :
    Fintype (DistinctColoredPartition α n) :=
  Fintype.ofEquiv _ (equivColoredPartitionNodup α n).symm

/-- Unique empty distinct colored partition of `0`. -/
def empty (α : ℕ → ℕ) : DistinctColoredPartition α 0 where
  parts := ∅
  parts_pos := by simp
  parts_color := by simp
  parts_sum := by simp

/-- The empty distinct colored partition has empty parts finset. -/
@[simp]
theorem empty_parts (α : ℕ → ℕ) : (empty α).parts = ∅ := by
  rfl

/-- Every distinct colored partition of `0` is empty. -/
theorem eq_empty {α : ℕ → ℕ} (D : DistinctColoredPartition α 0) : D = empty α := by
  ext1
  rw [empty_parts, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  have hpos := D.parts_pos hp
  have hle : p.1 ≤ ∑ q ∈ D.parts, q.1 :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp
  rw [D.parts_sum] at hle
  omega

/-- Unique instance for distinct colored partitions of `0`. -/
instance instUniqueZero (α : ℕ → ℕ) : Unique (DistinctColoredPartition α 0) where
  default := empty α
  uniq := eq_empty

end DistinctColoredPartition

/-- Number of distinct `α`-colored partitions of `n`. -/
noncomputable def distinctColoredCount (α : ℕ → ℕ) (n : ℕ) : ℕ :=
  Fintype.card (DistinctColoredPartition α n)

/-- Definitional unfolding of `distinctColoredCount`. -/
theorem distinctColoredCount_def (α : ℕ → ℕ) (n : ℕ) :
    distinctColoredCount α n = Fintype.card (DistinctColoredPartition α n) := by
  rfl

/-- At `n = 0`, there is exactly one distinct colored partition. -/
@[simp]
theorem distinctColoredCount_zero_right (α : ℕ → ℕ) : distinctColoredCount α 0 = 1 := by
  rw [distinctColoredCount_def, Fintype.card_unique]

/-- Ordinary generating series of distinct `α`-colored partitions. -/
noncomputable def distinctColoredSeries (R : Type*) [Semiring R] (α : ℕ → ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (distinctColoredCount α n : R)

/-- Definitional unfolding of `distinctColoredSeries`. -/
theorem distinctColoredSeries_def (R : Type*) [Semiring R] (α : ℕ → ℕ) :
    distinctColoredSeries R α = PowerSeries.mk fun n ↦ (distinctColoredCount α n : R) := by
  rfl

/-- Coefficient of `X^n` in `distinctColoredSeries R α`. -/
@[simp]
theorem coeff_distinctColoredSeries (R : Type*) [Semiring R] (α : ℕ → ℕ) (n : ℕ) :
    coeff n (distinctColoredSeries R α) = (distinctColoredCount α n : R) := by
  rw [distinctColoredSeries_def, coeff_mk]

/-- Constant coefficient of `distinctColoredSeries R α`. -/
@[simp]
theorem constantCoeff_distinctColoredSeries (R : Type*) [Semiring R] (α : ℕ → ℕ) :
    constantCoeff (distinctColoredSeries R α) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_distinctColoredSeries,
    distinctColoredCount_zero_right, Nat.cast_one]

/-- Ring homomorphisms commute with `distinctColoredSeries`. -/
@[simp]
theorem map_distinctColoredSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (α : ℕ → ℕ) :
    PowerSeries.map φ (distinctColoredSeries R α) = distinctColoredSeries S α := by
  ext n
  simp

private lemma sigma_distinct_colored_ext {α β : ℕ → ℕ} {n : ℕ}
    {x y : Σ k : Fin (n + 1),
      DistinctColoredPartition α k.1 × Combinatorics.ColoredPartition β (n - k.1)}
    (h1 : x.1.1 = y.1.1) (h2 : x.2.1.parts = y.2.1.parts)
    (h3 : x.2.2.parts = y.2.2.parts) : x = y := by
  obtain ⟨k₁, D₁, Λ₁⟩ := x
  obtain ⟨k₂, D₂, Λ₂⟩ := y
  dsimp at h1 h2 h3
  obtain rfl : k₁ = k₂ := Fin.ext h1
  congr 1
  exact Prod.ext (DistinctColoredPartition.ext h2) (Combinatorics.ColoredPartition.ext h3)

private lemma sigma_distinct_distinct_ext {α β : ℕ → ℕ} {n : ℕ}
    {x y : Σ k : Fin (n + 1),
      DistinctColoredPartition α k.1 × DistinctColoredPartition β (n - k.1)}
    (h1 : x.1.1 = y.1.1) (h2 : x.2.1.parts = y.2.1.parts)
    (h3 : x.2.2.parts = y.2.2.parts) : x = y := by
  obtain ⟨k₁, D₁, D₂⟩ := x
  obtain ⟨k₂, E₁, E₂⟩ := y
  dsimp at h1 h2 h3
  obtain rfl : k₁ = k₂ := Fin.ext h1
  congr 1
  exact Prod.ext (DistinctColoredPartition.ext h2) (DistinctColoredPartition.ext h3)

/-- Splitting equivalence decomposing an overcolored partition into its distinct overlined parts
and its remaining parity-colored base parts. -/
noncomputable def overcoloredPartitionSplitEquiv (r s n : ℕ) :
    OvercoloredPartition r s n ≃
      Σ k : Fin (n + 1),
        DistinctColoredPartition (parityPalette r s) k.1 ×
          ParityColoredPartition r s (n - k.1) where
  toFun Q :=
    let kVal : ℕ := ∑ p ∈ Q.overlined, p.1
    have hle : Q.overlined.val ≤ Q.base.parts :=
      (Multiset.le_iff_subset Q.overlined.nodup).mpr fun _ hp ↦
        Multiset.mem_toFinset.mp (Q.overlined_subset hp)
    have hsum : kVal + ((Q.base.parts - Q.overlined.val).map Prod.fst).sum = n := by
      have hadd := congrArg (fun m : Multiset (ℕ × ℕ) ↦ (m.map Prod.fst).sum)
        (Multiset.sub_add_cancel hle)
      rw [Multiset.map_add, Multiset.sum_add, Q.base.parts_sum, add_comm] at hadd
      exact hadd
    ⟨⟨kVal, Nat.lt_succ_of_le (by omega)⟩,
      { parts := Q.overlined
        parts_pos := fun hp ↦ Q.base.parts_pos (Multiset.mem_toFinset.mp (Q.overlined_subset hp))
        parts_color := fun hp ↦
          Q.base.parts_color (Multiset.mem_toFinset.mp (Q.overlined_subset hp))
        parts_sum := by rfl },
      { parts := Q.base.parts - Q.overlined.val
        parts_pos := fun hp ↦ Q.base.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self ..) hp)
        parts_color := fun hp ↦
          Q.base.parts_color (Multiset.mem_of_le (Multiset.sub_le_self ..) hp)
        parts_sum := by dsimp; omega }⟩
  invFun y :=
    { base :=
        { parts := y.2.1.parts.val + y.2.2.parts
          parts_pos := fun hp ↦ (Multiset.mem_add.mp hp).elim y.2.1.parts_pos y.2.2.parts_pos
          parts_color := fun hp ↦
            (Multiset.mem_add.mp hp).elim y.2.1.parts_color y.2.2.parts_color
          parts_sum := by
            have hk := Nat.le_of_lt_succ y.1.isLt
            rw [Multiset.map_add, Multiset.sum_add]
            change (∑ p ∈ y.2.1.parts, p.1) + (y.2.2.parts.map Prod.fst).sum = n
            rw [y.2.1.parts_sum, y.2.2.parts_sum]
            omega }
      overlined := y.2.1.parts
      overlined_subset := fun p hp ↦
        Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hp)) }
  left_inv Q := by
    have hle : Q.overlined.val ≤ Q.base.parts :=
      (Multiset.le_iff_subset Q.overlined.nodup).mpr fun _ hp ↦
        Multiset.mem_toFinset.mp (Q.overlined_subset hp)
    ext1
    · ext1
      change Q.overlined.val + (Q.base.parts - Q.overlined.val) = Q.base.parts
      rw [add_comm, Multiset.sub_add_cancel hle]
    · rfl
  right_inv y := by
    refine sigma_distinct_colored_ext y.2.1.parts_sum rfl ?_
    change (y.2.1.parts.val + y.2.2.parts) - y.2.1.parts.val = y.2.2.parts
    ext p
    simp only [Multiset.count_sub, Multiset.count_add]
    omega

/-- Antidiagonal convolution formula for `overcoloredCount r s n`. -/
theorem overcoloredCount_eq_sum_antidiagonal (r s n : ℕ) :
    overcoloredCount r s n =
      ∑ ij ∈ Finset.antidiagonal n,
        distinctColoredCount (parityPalette r s) ij.1 * parityColoredCount r s ij.2 := by
  rw [overcoloredCount_def, Fintype.card_congr (overcoloredPartitionSplitEquiv r s n),
    Fintype.card_sigma]
  simp_rw [Fintype.card_prod, ← distinctColoredCount_def, ← parityColoredCount_def]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
      distinctColoredCount (parityPalette r s) k * parityColoredCount r s (n - k)) (n + 1)]
  symm
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ distinctColoredCount (parityPalette r s) a * parityColoredCount r s b) n

/-- Factorization `overcoloredSeries R r s = distinctColoredSeries * parityColoredSeries`. -/
theorem overcoloredSeries_eq_distinctColoredSeries_mul_parityColoredSeries
    (R : Type*) [Semiring R] (r s : ℕ) :
    overcoloredSeries R r s =
      distinctColoredSeries R (parityPalette r s) * parityColoredSeries R r s := by
  ext n
  rw [coeff_overcoloredSeries, overcoloredCount_eq_sum_antidiagonal, Nat.cast_sum,
    PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Nat.cast_mul, coeff_distinctColoredSeries, coeff_parityColoredSeries]

private noncomputable def distinctColoredAddEquiv (α β : ℕ → ℕ) (n : ℕ) :
    DistinctColoredPartition (fun m ↦ α m + β m) n ≃
      Σ k : Fin (n + 1),
        DistinctColoredPartition α k.1 × DistinctColoredPartition β (n - k.1) where
  toFun D :=
    let sLo := D.parts.filter fun p ↦ p.2 < α p.1
    let sHi := D.parts.filter fun p ↦ ¬ p.2 < α p.1
    have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ (p.1, p.2 - α p.1)) (sHi : Set (ℕ × ℕ)) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have h1 : α p₁.1 ≤ p₁.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hp₁).2
      have h2 : α p₂.1 ≤ p₂.2 := Nat.le_of_not_lt (Finset.mem_filter.mp hp₂).2
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
      rw [hfst] at h1 hsnd
      exact Prod.ext hfst (by omega)
    have hsplit : ∑ p ∈ sLo, p.1 + ∑ p ∈ sHi, p.1 = n := by
      rw [Finset.sum_filter_add_sum_filter_not, D.parts_sum]
    have himg : ∑ q ∈ sHi.image (fun p ↦ (p.1, p.2 - α p.1)), q.1 = ∑ p ∈ sHi, p.1 :=
      Finset.sum_image fun p₁ hp₁ p₂ hp₂ h ↦ hinj hp₁ hp₂ h
    ⟨⟨∑ p ∈ sLo, p.1, Nat.lt_succ_of_le (by omega)⟩,
      { parts := sLo
        parts_pos := fun hp ↦ D.parts_pos (Finset.mem_filter.mp hp).1
        parts_color := fun hp ↦ (Finset.mem_filter.mp hp).2
        parts_sum := by rfl },
      { parts := sHi.image fun p ↦ (p.1, p.2 - α p.1)
        parts_pos := fun {q} hq ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          have hpos := D.parts_pos (Finset.mem_filter.mp hp).1
          exact hpos
        parts_color := fun {q} hq ↦ by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          have hmem := (Finset.mem_filter.mp hp).1
          have hnot := (Finset.mem_filter.mp hp).2
          have hc := D.parts_color hmem
          dsimp at hc ⊢
          omega
        parts_sum := by dsimp at himg ⊢; omega }⟩
  invFun y :=
    let sImg := y.2.2.parts.image fun q ↦ (q.1, q.2 + α q.1)
    have hinj : Function.Injective (fun q : ℕ × ℕ ↦ (q.1, q.2 + α q.1)) := by
      intro q₁ q₂ heq
      obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
      rw [hfst] at hsnd
      exact Prod.ext hfst (by omega)
    have hdisj : Disjoint y.2.1.parts sImg := by
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp₂
      have hc := y.2.1.parts_color hp₁
      dsimp at hc
      omega
    { parts := y.2.1.parts ∪ sImg
      parts_pos := fun {p} hp ↦ by
        rcases Finset.mem_union.mp hp with hp | hp
        · exact y.2.1.parts_pos hp
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          have hpos := y.2.2.parts_pos hq
          exact hpos
      parts_color := fun {p} hp ↦ by
        rcases Finset.mem_union.mp hp with hp | hp
        · exact Nat.lt_of_lt_of_le (y.2.1.parts_color hp) (Nat.le_add_right _ _)
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
          have hc := y.2.2.parts_color hq
          dsimp
          omega
      parts_sum := by
        have hk := Nat.le_of_lt_succ y.1.isLt
        rw [Finset.sum_union hdisj, Finset.sum_image (fun q₁ _ q₂ _ h ↦ hinj h)]
        change (∑ p ∈ y.2.1.parts, p.1) + (∑ q ∈ y.2.2.parts, q.1) = n
        rw [y.2.1.parts_sum, y.2.2.parts_sum]
        omega }
  left_inv D := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro (⟨hp, _⟩ | ⟨q, ⟨p', ⟨hp', hnot⟩, rfl⟩, heq⟩)
      · exact hp
      · obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
        dsimp at hfst hsnd
        have : p = p' := Prod.ext hfst.symm (by omega)
        rwa [this]
    · intro hp
      by_cases hlt : p.2 < α p.1
      · exact Or.inl ⟨hp, hlt⟩
      · refine Or.inr ⟨(p.1, p.2 - α p.1), ⟨p, ⟨hp, hlt⟩, rfl⟩, Prod.ext rfl ?_⟩
        dsimp
        omega
  right_inv y := by
    have h1 : (y.2.1.parts ∪ y.2.2.parts.image fun q ↦ (q.1, q.2 + α q.1)).filter
        (fun p ↦ p.2 < α p.1) = y.2.1.parts := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hp | ⟨q, _, rfl⟩, hlt⟩
        · exact hp
        · dsimp at hlt; omega
      · intro hp
        exact ⟨Or.inl hp, y.2.1.parts_color hp⟩
    refine sigma_distinct_distinct_ext (by dsimp; rw [h1, y.2.1.parts_sum]) h1 ?_
    ext q
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨p, ⟨hp | ⟨q', hq', rfl⟩, hnot⟩, rfl⟩
      · exact absurd (y.2.1.parts_color hp) hnot
      · dsimp
        convert hq' using 1
        exact Prod.ext rfl (by omega)
    · intro hq
      refine ⟨(q.1, q.2 + α q.1), ⟨Or.inr ⟨q, hq, rfl⟩, ?_⟩, Prod.ext rfl ?_⟩ <;>
        dsimp <;> omega

/-- Antidiagonal convolution formula for `distinctColoredCount (fun m ↦ α m + β m) n`. -/
theorem distinctColoredCount_add (α β : ℕ → ℕ) (n : ℕ) :
    distinctColoredCount (fun m ↦ α m + β m) n =
      ∑ ij ∈ Finset.antidiagonal n,
        distinctColoredCount α ij.1 * distinctColoredCount β ij.2 := by
  rw [distinctColoredCount_def, Fintype.card_congr (distinctColoredAddEquiv α β n),
    Fintype.card_sigma]
  simp_rw [Fintype.card_prod, ← distinctColoredCount_def]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
      distinctColoredCount α k * distinctColoredCount β (n - k)) (n + 1)]
  symm
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ distinctColoredCount α a * distinctColoredCount β b) n

/-- Multiplicativity of `distinctColoredSeries` under pointwise palette addition. -/
theorem distinctColoredSeries_add (R : Type*) [Semiring R] (α β : ℕ → ℕ) :
    distinctColoredSeries R (fun m ↦ α m + β m) =
      distinctColoredSeries R α * distinctColoredSeries R β := by
  ext n
  rw [coeff_distinctColoredSeries, distinctColoredCount_add, Nat.cast_sum, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Nat.cast_mul, coeff_distinctColoredSeries, coeff_distinctColoredSeries]

/-- Zero-palette distinct colored generating series equals $1$. -/
@[simp]
theorem distinctColoredSeries_zero_fun (R : Type*) [Semiring R] :
    distinctColoredSeries R (fun _ ↦ 0) = 1 := by
  ext n
  rw [coeff_distinctColoredSeries, distinctColoredCount_def]
  by_cases hn : n = 0
  · subst hn; simp
  · have hempty : IsEmpty (DistinctColoredPartition (fun _ ↦ 0) n) :=
      ⟨fun D ↦ by
        have hsum : D.parts = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦
          absurd (D.parts_color hp) (Nat.not_lt_zero _)
        have h0 := D.parts_sum
        rw [hsum, Finset.sum_empty] at h0
        exact hn h0.symm⟩
    rw [Fintype.card_eq_zero, Nat.cast_zero, PowerSeries.coeff_one]
    simp only [hn, ↓reduceIte]

/-- Scalar-multiple palette identity for `distinctColoredSeries`. -/
theorem distinctColoredSeries_nsmul (R : Type*) [Semiring R] (k : ℕ) (α : ℕ → ℕ) :
    distinctColoredSeries R (fun m ↦ k * α m) = distinctColoredSeries R α ^ k := by
  induction k with
  | zero => simp [distinctColoredSeries_zero_fun]
  | succ k ih =>
    have hfun : (fun m ↦ (k + 1) * α m) = fun m ↦ k * α m + α m := by
      ext m; ring
    rw [hfun, distinctColoredSeries_add, ih, pow_succ]

/-- Decomposition of `distinctColoredSeries R (parityPalette r s)` by part parity. -/
theorem distinctColoredSeries_parityPalette (R : Type*) [Semiring R] (r s : ℕ) :
    distinctColoredSeries R (parityPalette r s) =
      distinctColoredSeries R evenPalette ^ r * distinctColoredSeries R oddPalette ^ s := by
  have hfun : parityPalette r s = fun m ↦ r * evenPalette m + s * oddPalette m := by
    ext m; exact parityPalette_eq_add_mul r s m
  rw [hfun, distinctColoredSeries_add, distinctColoredSeries_nsmul, distinctColoredSeries_nsmul]

private def distinctColoredConstOneEquiv (n : ℕ) :
    DistinctColoredPartition (fun _ ↦ 1) n ≃
      {p : Nat.Partition n // p ∈ Nat.Partition.distincts n} where
  toFun D :=
    have hinj : ∀ p₁ ∈ D.parts.val, ∀ p₂ ∈ D.parts.val, p₁.1 = p₂.1 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ hfst
      have hc1 : p₁.2 = 0 := Nat.lt_one_iff.mp (D.parts_color hp₁)
      have hc2 : p₂.2 = 0 := Nat.lt_one_iff.mp (D.parts_color hp₂)
      exact Prod.ext hfst (hc1.trans hc2.symm)
    ⟨{ parts := D.parts.val.map Prod.fst
       parts_pos := fun {m} hm ↦ by
         obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hm
         exact D.parts_pos hp
       parts_sum := D.parts_sum }, by
      rw [Nat.Partition.distincts, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Multiset.Nodup.map_on hinj D.parts.nodup⟩⟩
  invFun p :=
    have hnodup : (p.1.parts.map (·, 0)).Nodup := by
      have hnd : p.1.parts.Nodup := (Finset.mem_filter.mp p.2).2
      exact hnd.map (fun _ _ h ↦ (Prod.mk.inj h).1)
    { parts := ⟨p.1.parts.map (·, 0), hnodup⟩
      parts_pos := fun {q} hq ↦ by
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hq
        exact p.1.parts_pos hm
      parts_color := fun {q} hq ↦ by
        obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hq
        exact zero_lt_one
      parts_sum := by
        change ((p.1.parts.map (·, 0)).map Prod.fst).sum = n
        rw [Multiset.map_map]
        simpa using p.1.parts_sum }
  left_inv D := by
    ext1
    apply Finset.val_injective
    change (D.parts.val.map Prod.fst).map (·, 0) = D.parts.val
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' D.parts.val]
    exact Multiset.map_congr rfl fun p hp ↦
      Prod.ext rfl (Nat.lt_one_iff.mp (D.parts_color hp)).symm
  right_inv p := by
    ext1
    ext1
    change (p.1.parts.map (·, 0)).map Prod.fst = p.1.parts
    rw [Multiset.map_map]
    simp

/-- `distinctColoredSeries` with $1$ color equals `Nat.Partition.distinctsSeries R`. -/
theorem distinctColoredSeries_const_one (R : Type*) [Semiring R] :
    distinctColoredSeries R (fun _ ↦ 1) = Nat.Partition.distinctsSeries R := by
  ext n
  rw [coeff_distinctColoredSeries, Nat.Partition.coeff_distinctsSeries, distinctColoredCount_def,
    Fintype.card_congr (distinctColoredConstOneEquiv n), Fintype.card_coe]

private lemma even_of_distinctColored_evenPalette {n : ℕ}
    (D : DistinctColoredPartition evenPalette n) :
    Even n ∧ ∀ p ∈ D.parts, Even p.1 ∧ p.2 = 0 := by
  have hpart : ∀ p ∈ D.parts, Even p.1 ∧ p.2 = 0 := by
    intro p hp
    have hc := D.parts_color hp
    rw [evenPalette_apply] at hc
    by_cases hev : Even p.1
    · simp only [hev, ↓reduceIte] at hc
      exact ⟨hev, Nat.lt_one_iff.mp hc⟩
    · simp only [hev, ↓reduceIte] at hc
      exact absurd hc (Nat.not_lt_zero _)
  refine ⟨?_, hpart⟩
  rw [← D.parts_sum]
  exact even_finset_sum_fst_of_forall_even fun p hp ↦ (hpart p hp).1

private def distinctColoredEvenPaletteEquiv {n : ℕ} (hn : Even n) :
    DistinctColoredPartition evenPalette n ≃
      {p : Nat.Partition (n / 2) // p ∈ Nat.Partition.distincts (n / 2)} where
  toFun D :=
    let hp := even_of_distinctColored_evenPalette D
    have hinj : ∀ p₁ ∈ D.parts.val, ∀ p₂ ∈ D.parts.val, p₁.1 / 2 = p₂.1 / 2 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ hdiv
      obtain ⟨⟨k₁, hk₁⟩, hc₁⟩ := hp.2 p₁ hp₁
      obtain ⟨⟨k₂, hk₂⟩, hc₂⟩ := hp.2 p₂ hp₂
      exact Prod.ext (by omega) (hc₁.trans hc₂.symm)
    ⟨{ parts := D.parts.val.map fun p ↦ p.1 / 2
       parts_pos := fun {m} hm ↦ by
         obtain ⟨p, hmem, rfl⟩ := Multiset.mem_map.mp hm
         have hpos := D.parts_pos hmem
         obtain ⟨k, hk⟩ := (hp.2 p hmem).1
         omega
       parts_sum := by
         have h2 := sum_map_div_two_of_even fun p hmem ↦ (hp.2 p hmem).1
         have hsum : (D.parts.val.map Prod.fst).sum = n := D.parts_sum
         rw [hsum] at h2
         omega }, by
      rw [Nat.Partition.distincts, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Multiset.Nodup.map_on hinj D.parts.nodup⟩⟩
  invFun q :=
    have hnodup : (q.1.parts.map fun m ↦ (2 * m, 0)).Nodup := by
      have hnd : q.1.parts.Nodup := (Finset.mem_filter.mp q.2).2
      exact hnd.map (fun a b h ↦ by obtain ⟨h1, _⟩ := Prod.mk.inj h; omega)
    { parts := ⟨q.1.parts.map fun m ↦ (2 * m, 0), hnodup⟩
      parts_pos := fun {p} hp ↦ by
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hp
        have := q.1.parts_pos hm
        omega
      parts_color := fun {p} hp ↦ by
        obtain ⟨m, _, rfl⟩ := Multiset.mem_map.mp hp
        simp
      parts_sum := by
        change ((q.1.parts.map fun m ↦ (2 * m, 0)).map Prod.fst).sum = n
        rw [sum_map_two_mul_pair_fst, q.1.parts_sum]
        obtain ⟨k, hk⟩ := hn
        omega }
  left_inv D :=
    DistinctColoredPartition.ext <| Finset.val_injective <|
      map_two_mul_div_two_eq (even_of_distinctColored_evenPalette D).2
  right_inv q :=
    Subtype.ext <| Nat.Partition.ext (map_div_two_two_mul_eq q.1.parts)

/-- `distinctColoredSeries` on `evenPalette` equals `expand 2 (distinctsSeries R)`. -/
theorem distinctColoredSeries_evenPalette (R : Type*) [CommRing R] :
    distinctColoredSeries R evenPalette =
      expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) := by
  ext n
  rw [coeff_distinctColoredSeries]
  have hcnt : distinctColoredCount evenPalette n =
      if Even n then (Nat.Partition.distincts (n / 2)).card else 0 := by
    rw [distinctColoredCount_def]
    by_cases hn : Even n
    · simp only [hn, ↓reduceIte]
      rw [Fintype.card_congr (distinctColoredEvenPaletteEquiv hn), Fintype.card_coe]
    · simp only [hn, ↓reduceIte]
      have hempty : IsEmpty (DistinctColoredPartition evenPalette n) :=
        ⟨fun D ↦ hn (even_of_distinctColored_evenPalette D).1⟩
      exact Fintype.card_eq_zero
  rw [hcnt, coeff_expand_two_eq_ite (Nat.Partition.distinctsSeries R)
    (fun m ↦ (Nat.Partition.distincts m).card) (Nat.Partition.coeff_distinctsSeries R)]

private lemma odd_of_distinctColored_oddPalette {n : ℕ}
    (D : DistinctColoredPartition oddPalette n) :
    ∀ p ∈ D.parts, ¬ Even p.1 ∧ p.2 = 0 := by
  intro p hp
  have hc := D.parts_color hp
  rw [oddPalette_apply] at hc
  by_cases hev : Even p.1
  · simp only [hev, ↓reduceIte] at hc
    exact absurd hc (Nat.not_lt_zero _)
  · simp only [hev, ↓reduceIte] at hc
    exact ⟨hev, Nat.lt_one_iff.mp hc⟩

private def distinctColoredOddPaletteEquiv (n : ℕ) :
    DistinctColoredPartition oddPalette n ≃
      {p : Nat.Partition n // p ∈ Nat.Partition.oddDistincts n} where
  toFun D :=
    have hpart := odd_of_distinctColored_oddPalette D
    have hinj : ∀ p₁ ∈ D.parts.val, ∀ p₂ ∈ D.parts.val, p₁.1 = p₂.1 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ hfst
      exact Prod.ext hfst ((hpart p₁ hp₁).2.trans (hpart p₂ hp₂).2.symm)
    ⟨{ parts := D.parts.val.map Prod.fst
       parts_pos := fun {m} hm ↦ by
         obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hm
         exact D.parts_pos hp
       parts_sum := D.parts_sum }, by
      rw [Nat.Partition.oddDistincts, Finset.mem_inter, Nat.Partition.odds,
        Nat.Partition.restricted, Nat.Partition.distincts, Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun m hm ↦ ?_⟩,
        ⟨Finset.mem_univ _, Multiset.Nodup.map_on hinj D.parts.nodup⟩⟩
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hm
      exact (hpart p hp).1⟩
  invFun q :=
    have hmem : q.1 ∈ Nat.Partition.odds n ∧ q.1 ∈ Nat.Partition.distincts n := by
      simpa only [Nat.Partition.oddDistincts, Finset.mem_inter] using q.2
    have hodds : ∀ m ∈ q.1.parts, ¬ Even m := by
      simpa only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and] using hmem.1
    have hnd : q.1.parts.Nodup := by
      simpa only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ,
        true_and] using hmem.2
    { parts := ⟨q.1.parts.map (·, 0), hnd.map (fun _ _ h ↦ (Prod.mk.inj h).1)⟩
      parts_pos := fun {p} hp ↦ by
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hp
        exact q.1.parts_pos hm
      parts_color := fun {p} hp ↦ by
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.mp hp
        have hne := hodds m hm
        simp [oddPalette_apply, hne]
      parts_sum := by
        change ((q.1.parts.map (·, 0)).map Prod.fst).sum = n
        rw [Multiset.map_map]
        simpa using q.1.parts_sum }
  left_inv D := by
    ext1
    apply Finset.val_injective
    have hpart := odd_of_distinctColored_oddPalette D
    change (D.parts.val.map Prod.fst).map (·, 0) = D.parts.val
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' D.parts.val]
    exact Multiset.map_congr rfl fun p hp ↦ Prod.ext rfl (hpart p hp).2.symm
  right_inv q := by
    ext1
    ext1
    change (q.1.parts.map (·, 0)).map Prod.fst = q.1.parts
    rw [Multiset.map_map]
    simp

/-- `distinctColoredSeries` on `oddPalette` equals `Nat.Partition.oddDistinctsSeries R`. -/
theorem distinctColoredSeries_oddPalette (R : Type*) [Semiring R] :
    distinctColoredSeries R oddPalette = Nat.Partition.oddDistinctsSeries R := by
  ext n
  rw [coeff_distinctColoredSeries, Nat.Partition.coeff_oddDistinctsSeries,
    distinctColoredCount_def, Fintype.card_congr (distinctColoredOddPaletteEquiv n),
    Fintype.card_coe]

/-- Expression of `Nat.Partition.distinctsSeries R` as `eulerPow`. -/
theorem distinctsSeries_eq_eulerPow (R : Type*) [CommRing R] :
    Nat.Partition.distinctsSeries R =
      eulerPow R 2 (NeZero.ne 2) 1 * eulerPow R 1 one_ne_zero (-1) := by
  have hmul : Nat.Partition.distinctsSeries R * eulerSeries R 1 one_ne_zero =
      eulerSeries R 2 (NeZero.ne 2) := by
    rw [eulerSeries_one, eulerSeries_def, Nat.Partition.distinctsSeries_mul_pentagonalSeries]
  calc Nat.Partition.distinctsSeries R
      = (Nat.Partition.distinctsSeries R * eulerSeries R 1 one_ne_zero) *
          eulerPow R 1 one_ne_zero (-1) := by
          rw [mul_assoc, ← eulerPow_one R 1 one_ne_zero, eulerPow_mul_neg_cancel, mul_one]
    _ = eulerPow R 2 (NeZero.ne 2) 1 * eulerPow R 1 one_ne_zero (-1) := by
          rw [hmul, eulerPow_one]

/-- Expression of `distinctColoredSeries R evenPalette` as `eulerPow`. -/
theorem distinctColoredSeries_evenPalette_eq_eulerPow (R : Type*) [CommRing R] :
    distinctColoredSeries R evenPalette =
      eulerPow R 4 (NeZero.ne 4) 1 * eulerPow R 2 (NeZero.ne 2) (-1) := by
  rw [distinctColoredSeries_evenPalette, distinctsSeries_eq_eulerPow, map_mul,
    expand_eulerPow, expand_eulerPow]

/-- Expression of `Nat.Partition.oddDistinctsSeries R` as `eulerPow`. -/
theorem oddDistinctsSeries_eq_eulerPow (R : Type*) [CommRing R] :
    Nat.Partition.oddDistinctsSeries R =
      eulerPow R 2 (NeZero.ne 2) 2 * eulerPow R 1 one_ne_zero (-1) *
        eulerPow R 4 (NeZero.ne 4) (-1) := by
  have hmul : Nat.Partition.oddDistinctsSeries R * eulerSeries R 4 (NeZero.ne 4) =
      Nat.Partition.distinctsSeries R * eulerSeries R 2 (NeZero.ne 2) := by
    simpa only [eulerSeries_def] using
      Nat.Partition.oddDistinctsSeries_mul_expand_four_pentagonalSeries R
  calc Nat.Partition.oddDistinctsSeries R
      = (Nat.Partition.oddDistinctsSeries R * eulerSeries R 4 (NeZero.ne 4)) *
          eulerPow R 4 (NeZero.ne 4) (-1) := by
          rw [mul_assoc, ← eulerPow_one R 4 (NeZero.ne 4), eulerPow_mul_neg_cancel, mul_one]
    _ = (Nat.Partition.distinctsSeries R * eulerSeries R 2 (NeZero.ne 2)) *
          eulerPow R 4 (NeZero.ne 4) (-1) := by rw [hmul]
    _ = (eulerPow R 2 (NeZero.ne 2) 1 * eulerPow R 1 one_ne_zero (-1) *
          eulerPow R 2 (NeZero.ne 2) 1) * eulerPow R 4 (NeZero.ne 4) (-1) := by
          rw [distinctsSeries_eq_eulerPow, eulerPow_one]
    _ = eulerPow R 2 (NeZero.ne 2) 2 * eulerPow R 1 one_ne_zero (-1) *
          eulerPow R 4 (NeZero.ne 4) (-1) := by
          have h2 : eulerPow R 2 (NeZero.ne 2) 1 * eulerPow R 2 (NeZero.ne 2) 1 =
              eulerPow R 2 (NeZero.ne 2) 2 := by
            rw [← eulerPow_add, show (1 : ℤ) + 1 = 2 by rfl]
          rw [← h2]
          ring

/-- Main generating function `\label{gf}` for parity-restricted overcolored partitions:
$\bar{A}_{r,s}(q) = \sum_{n \ge 0} \bar{a}_{r,s}(n) q^n = f_2^{3s - 2r} f_1^{-2s} f_4^{r - s}$. -/
theorem overcoloredSeries_eq_eulerPow (R : Type*) [CommRing R] (r s : ℕ) :
    overcoloredSeries R r s =
      eulerPow R 2 (NeZero.ne 2) (3 * (s : ℤ) - 2 * r) *
        eulerPow R 1 one_ne_zero (-2 * (s : ℤ)) *
        eulerPow R 4 (NeZero.ne 4) ((r : ℤ) - s) := by
  rw [overcoloredSeries_eq_distinctColoredSeries_mul_parityColoredSeries,
    distinctColoredSeries_parityPalette, distinctColoredSeries_evenPalette_eq_eulerPow,
    distinctColoredSeries_oddPalette, oddDistinctsSeries_eq_eulerPow,
    parityColoredSeries_eq_eulerPow]
  simp only [mul_pow, eulerPow_pow]
  have hr2 : (eulerPow R 4 (NeZero.ne 4) (1 * (r : ℤ)) *
      eulerPow R 2 (NeZero.ne 2) (-1 * (r : ℤ))) *
      (eulerPow R 2 (NeZero.ne 2) (2 * (s : ℤ)) *
        eulerPow R 1 one_ne_zero (-1 * (s : ℤ)) *
        eulerPow R 4 (NeZero.ne 4) (-1 * (s : ℤ))) *
      (eulerPow R 2 (NeZero.ne 2) ((s : ℤ) - r) *
        eulerPow R 1 one_ne_zero (-(s : ℤ))) =
      (eulerPow R 2 (NeZero.ne 2) (-1 * (r : ℤ)) *
          eulerPow R 2 (NeZero.ne 2) (2 * (s : ℤ)) *
          eulerPow R 2 (NeZero.ne 2) ((s : ℤ) - r)) *
        (eulerPow R 1 one_ne_zero (-1 * (s : ℤ)) *
          eulerPow R 1 one_ne_zero (-(s : ℤ))) *
        (eulerPow R 4 (NeZero.ne 4) (1 * (r : ℤ)) *
          eulerPow R 4 (NeZero.ne 4) (-1 * (s : ℤ))) := by
    ring
  rw [hr2]
  simp only [← eulerPow_add]
  have hz2 : -1 * (r : ℤ) + 2 * (s : ℤ) + ((s : ℤ) - r) = 3 * (s : ℤ) - 2 * r := by ring
  have hz1 : -1 * (s : ℤ) + -(s : ℤ) = -2 * (s : ℤ) := by ring
  have hz4 : 1 * (r : ℤ) + -1 * (s : ℤ) = (r : ℤ) - s := by ring
  rw [hz2, hz1, hz4]

/-- Denominator-free Euler-series form of `\label{gf}`:
$\bar{A}_{r,s}(q) f_2^{2r} f_1^{2s} f_4^s = f_2^{3s} f_4^r$. -/
theorem overcoloredSeries_mul_eulerPow_denom (R : Type*) [CommRing R] (r s : ℕ) :
    overcoloredSeries R r s * eulerSeries R 2 (NeZero.ne 2) ^ (2 * r) *
        eulerSeries R 1 one_ne_zero ^ (2 * s) * eulerSeries R 4 (NeZero.ne 4) ^ s =
      eulerSeries R 2 (NeZero.ne 2) ^ (3 * s) * eulerSeries R 4 (NeZero.ne 4) ^ r := by
  rw [overcoloredSeries_eq_eulerPow, ← eulerPow_natCast R 2 _ (2 * r),
    ← eulerPow_natCast R 1 _ (2 * s), ← eulerPow_natCast R 4 _ s,
    ← eulerPow_natCast R 2 _ (3 * s), ← eulerPow_natCast R 4 _ r]
  have hre : (eulerPow R 2 (NeZero.ne 2) (3 * (s : ℤ) - 2 * r) *
      eulerPow R 1 one_ne_zero (-2 * (s : ℤ)) *
      eulerPow R 4 (NeZero.ne 4) ((r : ℤ) - s)) *
      eulerPow R 2 (NeZero.ne 2) ((2 * r : ℕ) : ℤ) *
      eulerPow R 1 one_ne_zero ((2 * s : ℕ) : ℤ) *
      eulerPow R 4 (NeZero.ne 4) (s : ℤ) =
      (eulerPow R 2 (NeZero.ne 2) (3 * (s : ℤ) - 2 * r) *
          eulerPow R 2 (NeZero.ne 2) ((2 * r : ℕ) : ℤ)) *
        (eulerPow R 1 one_ne_zero (-2 * (s : ℤ)) *
          eulerPow R 1 one_ne_zero ((2 * s : ℕ) : ℤ)) *
        (eulerPow R 4 (NeZero.ne 4) ((r : ℤ) - s) *
          eulerPow R 4 (NeZero.ne 4) (s : ℤ)) := by
    ring
  rw [hre, ← eulerPow_add, ← eulerPow_add, ← eulerPow_add]
  have hz1 : -2 * (s : ℤ) + ((2 * s : ℕ) : ℤ) = 0 := by push_cast; omega
  have hz2 : 3 * (s : ℤ) - 2 * (r : ℤ) + ((2 * r : ℕ) : ℤ) = ((3 * s : ℕ) : ℤ) := by
    push_cast; omega
  have hz4 : (r : ℤ) - s + (s : ℤ) = (r : ℤ) := by omega
  rw [hz1, hz2, hz4, eulerPow_zero, mul_one]

/-- Generating function `\label{1}` for even-colored overpartitions $\bar{a}_r^*(n)$:
$\sum_{n \ge 0} \bar{a}_r^*(n) q^n = f_4^{r-1} f_1^{-2} f_2^{3-2r}$. -/
theorem evenOvercoloredSeries_eq_eulerPow (R : Type*) [CommRing R] (r : ℕ) :
    evenOvercoloredSeries R r =
      eulerPow R 4 (NeZero.ne 4) ((r : ℤ) - 1) * eulerPow R 1 one_ne_zero (-2) *
        eulerPow R 2 (NeZero.ne 2) (3 - 2 * (r : ℤ)) := by
  rw [evenOvercoloredSeries_def, overcoloredSeries_eq_eulerPow]
  simp only [Nat.cast_one, mul_one]
  ring

/-- Generating function `\label{2}` for odd-colored overpartitions $\bar{a}_s(n)$:
$\sum_{n \ge 0} \bar{a}_s(n) q^n = f_2^{3s-2} f_1^{-2s} f_4^{1-s}$. -/
theorem oddOvercoloredSeries_eq_eulerPow (R : Type*) [CommRing R] (s : ℕ) :
    oddOvercoloredSeries R s =
      eulerPow R 2 (NeZero.ne 2) (3 * (s : ℤ) - 2) *
        eulerPow R 1 one_ne_zero (-2 * (s : ℤ)) *
        eulerPow R 4 (NeZero.ne 4) (1 - (s : ℤ)) := by
  rw [oddOvercoloredSeries_def, overcoloredSeries_eq_eulerPow]
  simp only [Nat.cast_one, mul_one]

end Papers.arxiv_2603_01669
