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

public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.NumberTheory.QSeries.RamanujanTheta

/-!
# Combinatorial Carriers and $q$-Series Primitives for Parity-Restricted Overcolored Partitions

Combinatorial types, counting functions, ordinary generating series, and formal Euler-product units
for multicolored partitions and overpartitions whose even and odd part sizes carry independent color
palettes, formalized on canonical upstream `Combinatorics.ColoredPartition` and
`Nat.Partition.overpartitions` carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2603.01669».qPochhammerInf`, `Papers.«arxiv-2603.01669».eulerSeries`,
  `Papers.«arxiv-2603.01669».eulerUnit`, `Papers.«arxiv-2603.01669».eulerPow`: infinite $q$-shifted
  factorial $(a; q)_\infty$ and the invertible formal Euler series
  $f_m = (q^m; q^m)_\infty \in R⟦X⟧^\times$ with integer powers $f_m^z$.
- `Papers.«arxiv-2603.01669».KColoredPartition`, `Papers.«arxiv-2603.01669».coloredPartitionCount`,
  `Papers.«arxiv-2603.01669».coloredPartitionSeries`: $k$-colored integer partitions $p_k(n)$ on
  `Combinatorics.ColoredPartition (fun _ ↦ k) n` and their generating series.
- `Papers.«arxiv-2603.01669».parityPalette`, `Papers.«arxiv-2603.01669».ParityColoredPartition`,
  `Papers.«arxiv-2603.01669».parityColoredCount`, `Papers.«arxiv-2603.01669».parityColoredSeries`:
  multicolored partitions $a_{r,s}(n)$ with $r$ colors for even parts and $s$ colors for odd parts.
- `Papers.«arxiv-2603.01669».OvercoloredPartition`, `Papers.«arxiv-2603.01669».overcoloredCount`,
  `Papers.«arxiv-2603.01669».overcoloredSeries`, `Papers.«arxiv-2603.01669».evenOvercoloredCount`,
  `Papers.«arxiv-2603.01669».evenOvercoloredSeries`,
  `Papers.«arxiv-2603.01669».oddOvercoloredCount`,
  `Papers.«arxiv-2603.01669».oddOvercoloredSeries`: parity-restricted overcolored partitions
  $\bar{a}_{r,s}(n)$, their monochromatic specializations $\bar{a}_r^*(n)$ and $\bar{a}_s(n)$, and
  their generating series $\bar{A}_{r,s}(q)$.

## Source correspondence

Corresponds to the combinatorial and $q$-series definitions in Section 1 of
`Paper_4.tex` (`arXiv:2603.01669v3`):
- Standard $q$-shifted factorials $(a; q)_n$, $(a; q)_\infty$, and $f_m := (q^m; q^m)_\infty$
  (`QAnalogue.qPochhammer`, `qPochhammerInf`, `eulerSeries`, `eulerUnit`).
- Multicolored partitions $p_k(n)$ (`coloredPartitionCount`) and parity-colored partitions
  $a_{r,s}(n)$ (`parityColoredCount`, `\label{gf0}`).
- Overpartitions $\bar{p}(n)$ (`Nat.Partition.overpartitionCount`), even-colored overpartitions
  $\bar{a}_r^*(n)$ (`evenOvercoloredCount`, `\label{1}`), odd-colored overpartitions $\bar{a}_s(n)$
  (`oddOvercoloredCount`, `\label{2}`), and parity-restricted overcolored partitions
  $\bar{a}_{r,s}(n)$ with generating function $\bar{A}_{r,s}(q)$ (`overcoloredCount`,
  `overcoloredSeries`, `\label{gf}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_01669

open PowerSeries

/-! ### Formal $q$-Pochhammer Products and Euler Units $f_m$ -/

section QSeriesPrimitives

/-- The infinite $q$-shifted factorial $(a; q)_\infty = \prod_{n=0}^\infty (1 - a q^n)$ in a
topological commutative ring. -/
noncomputable def qPochhammerInf {R : Type*} [CommRing R] [TopologicalSpace R] (a q : R) : R :=
  ∏' n : ℕ, (1 - a * q ^ n)

theorem qPochhammerInf_def {R : Type*} [CommRing R] [TopologicalSpace R] (a q : R) :
    qPochhammerInf a q = ∏' n : ℕ, (1 - a * q ^ n) := by
  rfl

/-- The formal Euler series $f_m = (q^m; q^m)_\infty \in R⟦X⟧$ for $m \ne 0$, realized via
`PowerSeries.expand m hm (PowerSeries.pentagonalSeries R)`. -/
noncomputable def eulerSeries (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) : R⟦X⟧ :=
  expand m hm (pentagonalSeries R)

theorem eulerSeries_def (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    eulerSeries R m hm = expand m hm (pentagonalSeries R) := by
  rfl

@[simp]
theorem eulerSeries_one (R : Type*) [CommRing R] :
    eulerSeries R 1 one_ne_zero = pentagonalSeries R := by
  rw [eulerSeries_def, expand_one, AlgHom.id_apply]

@[simp]
theorem constantCoeff_eulerSeries (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    constantCoeff (eulerSeries R m hm) = 1 := by
  rw [eulerSeries_def, constantCoeff_expand, constantCoeff_pentagonalSeries]

private lemma map_pentagonalSeries_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (pentagonalSeries R) = pentagonalSeries S := by
  have hmul : Nat.Partition.partitionSeries S * PowerSeries.map φ (pentagonalSeries R) = 1 := by
    rw [← Nat.Partition.map_partitionSeries φ, ← map_mul,
      Nat.Partition.partitionSeries_mul_pentagonalSeries, map_one]
  calc
    PowerSeries.map φ (pentagonalSeries R) =
        (pentagonalSeries S * Nat.Partition.partitionSeries S) *
          PowerSeries.map φ (pentagonalSeries R) := by
      rw [Nat.Partition.pentagonalSeries_mul_partitionSeries, one_mul]
    _ = pentagonalSeries S *
          (Nat.Partition.partitionSeries S * PowerSeries.map φ (pentagonalSeries R)) := by
      rw [mul_assoc]
    _ = pentagonalSeries S := by
      rw [hmul, mul_one]

@[simp]
theorem map_eulerSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℕ) (hm : m ≠ 0) :
    PowerSeries.map φ (eulerSeries R m hm) = eulerSeries S m hm := by
  rw [eulerSeries_def, eulerSeries_def, PowerSeries.map_expand, map_pentagonalSeries_eq]

theorem expand_eulerSeries (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) (m : ℕ) (hm : m ≠ 0) :
    expand k hk (eulerSeries R m hm) = eulerSeries R (k * m) (mul_ne_zero hk hm) := by
  rw [eulerSeries_def, eulerSeries_def, ← expand_mul]

/-- In `PowerSeries.WithPiTopology`, $f_m$ agrees with $(X^m; X^m)_\infty =
\prod_{n=0}^\infty (1 - X^{m(n+1)})$. -/
theorem eulerSeries_eq_qPochhammerInf (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (m : ℕ) (hm : m ≠ 0) :
    let _ : TopologicalSpace R⟦X⟧ := PowerSeries.WithPiTopology.instTopologicalSpace R
    eulerSeries R m hm = qPochhammerInf ((X : R⟦X⟧) ^ m) ((X : R⟦X⟧) ^ m) := by
  let _ : TopologicalSpace R⟦X⟧ := PowerSeries.WithPiTopology.instTopologicalSpace R
  change eulerSeries R m hm = @qPochhammerInf R⟦X⟧ _
    (PowerSeries.WithPiTopology.instTopologicalSpace R) ((X : R⟦X⟧) ^ m) ((X : R⟦X⟧) ^ m)
  rw [eulerSeries_def, expand_pentagonalSeries_eq_tprod hm, qPochhammerInf_def]
  congr 1
  ext n
  rw [← pow_mul, ← pow_add, mul_add_one, add_comm]

theorem isUnit_eulerSeries (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    IsUnit (eulerSeries R m hm) := by
  rw [eulerSeries_def]
  exact isUnit_expand_pentagonalSeries (R := R) hm

/-- The invertible formal Euler element $f_m \in R⟦X⟧^\times$, supporting arbitrary integer powers
$f_m^z$ ($z \in \mathbb{Z}$) over any commutative ring $R$. -/
noncomputable def eulerUnit (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) : R⟦X⟧ˣ :=
  (isUnit_eulerSeries R m hm).unit

@[simp]
theorem val_eulerUnit (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    ((eulerUnit R m hm : R⟦X⟧ˣ) : R⟦X⟧) = eulerSeries R m hm :=
  IsUnit.unit_spec _

theorem val_eulerUnit_pow (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) (k : ℕ) :
    (((eulerUnit R m hm ^ k : R⟦X⟧ˣ) : R⟦X⟧)) = eulerSeries R m hm ^ k := by
  rw [Units.val_pow_eq_pow_val, val_eulerUnit]

@[simp]
theorem map_eulerUnit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℕ) (hm : m ≠ 0) :
    Units.map (PowerSeries.map φ : R⟦X⟧ →* S⟦X⟧) (eulerUnit R m hm) = eulerUnit S m hm := by
  ext
  simp

theorem map_val_eulerUnit_zpow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℕ) (hm : m ≠ 0) (z : ℤ) :
    PowerSeries.map φ (((eulerUnit R m hm ^ z : R⟦X⟧ˣ) : R⟦X⟧)) =
      (((eulerUnit S m hm ^ z : S⟦X⟧ˣ) : S⟦X⟧)) := by
  change ((Units.map (PowerSeries.map φ : R⟦X⟧ →* S⟦X⟧)
    (eulerUnit R m hm ^ z) : S⟦X⟧ˣ) : S⟦X⟧) = _
  rw [map_zpow, map_eulerUnit]

@[simp]
theorem expand_eulerUnit (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0) (m : ℕ) (hm : m ≠ 0) :
    Units.map (↑(expand k hk : R⟦X⟧ →ₐ[R] R⟦X⟧) : R⟦X⟧ →* R⟦X⟧) (eulerUnit R m hm) =
      eulerUnit R (k * m) (mul_ne_zero hk hm) := by
  ext
  simp [expand_eulerSeries]

theorem expand_val_eulerUnit_zpow (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0)
    (m : ℕ) (hm : m ≠ 0) (z : ℤ) :
    expand k hk (((eulerUnit R m hm ^ z : R⟦X⟧ˣ) : R⟦X⟧)) =
      (((eulerUnit R (k * m) (mul_ne_zero hk hm) ^ z : R⟦X⟧ˣ) : R⟦X⟧)) := by
  change ((Units.map (↑(expand k hk : R⟦X⟧ →ₐ[R] R⟦X⟧) : R⟦X⟧ →* R⟦X⟧)
    (eulerUnit R m hm ^ z) : R⟦X⟧ˣ) : R⟦X⟧) = _
  rw [map_zpow, expand_eulerUnit]

/-- Integer power $f_m^z \in R⟦X⟧$ ($z \in \mathbb{Z}$) of the formal Euler series $f_m$ for
$m \ne 0$, realized via the invertible element `eulerUnit R m hm`. -/
noncomputable def eulerPow (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) (z : ℤ) : R⟦X⟧ :=
  ((eulerUnit R m hm ^ z : R⟦X⟧ˣ) : R⟦X⟧)

theorem eulerPow_def (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) (z : ℤ) :
    eulerPow R m hm z = ((eulerUnit R m hm ^ z : R⟦X⟧ˣ) : R⟦X⟧) := by
  rfl

@[simp]
theorem eulerPow_zero (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    eulerPow R m hm 0 = 1 := by
  simp [eulerPow_def]

@[simp]
theorem eulerPow_one (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) :
    eulerPow R m hm 1 = eulerSeries R m hm := by
  simp [eulerPow_def]

theorem eulerPow_natCast (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) (k : ℕ) :
    eulerPow R m hm (k : ℤ) = eulerSeries R m hm ^ k := by
  rw [eulerPow_def, zpow_natCast, val_eulerUnit_pow]

theorem eulerPow_add (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) (z₁ z₂ : ℤ) :
    eulerPow R m hm (z₁ + z₂) = eulerPow R m hm z₁ * eulerPow R m hm z₂ := by
  rw [eulerPow_def, eulerPow_def, eulerPow_def, zpow_add, Units.val_mul]

theorem eulerPow_pow (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) (z : ℤ) (k : ℕ) :
    eulerPow R m hm z ^ k = eulerPow R m hm (z * (k : ℤ)) := by
  rw [eulerPow_def, eulerPow_def, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]

theorem eulerPow_mul_neg_cancel (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) (z : ℤ) :
    eulerPow R m hm z * eulerPow R m hm (-z) = 1 := by
  rw [← eulerPow_add, add_neg_cancel, eulerPow_zero]

theorem eulerPow_neg_mul_cancel (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) (z : ℤ) :
    eulerPow R m hm (-z) * eulerPow R m hm z = 1 := by
  rw [← eulerPow_add, neg_add_cancel, eulerPow_zero]

theorem isUnit_eulerPow (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) (z : ℤ) :
    IsUnit (eulerPow R m hm z) :=
  (eulerUnit R m hm ^ z).isUnit

@[simp]
theorem constantCoeff_eulerPow (R : Type*) [CommRing R] (m : ℕ) (hm : m ≠ 0) (z : ℤ) :
    constantCoeff (eulerPow R m hm z) = 1 := by
  cases z with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, eulerPow_natCast, map_pow, constantCoeff_eulerSeries, one_pow]
  | negSucc k =>
    have h1 : constantCoeff (eulerPow R m hm (k + 1 : ℕ) * eulerPow R m hm (Int.negSucc k)) =
        1 := by
      rw [← eulerPow_add]
      have hz : ((k + 1 : ℕ) : ℤ) + Int.negSucc k = 0 := by omega
      rw [hz, eulerPow_zero, map_one]
    rw [map_mul, eulerPow_natCast, map_pow, constantCoeff_eulerSeries, one_pow, one_mul] at h1
    exact h1

@[simp]
theorem map_eulerPow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (m : ℕ) (hm : m ≠ 0) (z : ℤ) :
    PowerSeries.map φ (eulerPow R m hm z) = eulerPow S m hm z :=
  map_val_eulerUnit_zpow φ m hm z

theorem expand_eulerPow (R : Type*) [CommRing R] (k : ℕ) (hk : k ≠ 0)
    (m : ℕ) (hm : m ≠ 0) (z : ℤ) :
    expand k hk (eulerPow R m hm z) = eulerPow R (k * m) (mul_ne_zero hk hm) z :=
  expand_val_eulerUnit_zpow R k hk m hm z

end QSeriesPrimitives

/-! ### $k$-Colored Partitions $p_k(n)$ on `Combinatorics.ColoredPartition` -/

/-- A $k$-colored partition of $n$, realized as the constant-palette specialization
`Combinatorics.ColoredPartition (fun _ ↦ k) n`. -/
abbrev KColoredPartition (k n : ℕ) : Type :=
  Combinatorics.ColoredPartition (fun _ ↦ k) n

/-- The counting function $p_k(n)$ enumerating $k$-colored partitions of $n$. -/
noncomputable def coloredPartitionCount (k n : ℕ) : ℕ :=
  Fintype.card (KColoredPartition k n)

theorem coloredPartitionCount_def (k n : ℕ) :
    coloredPartitionCount k n = Fintype.card (KColoredPartition k n) := by
  rfl

theorem coloredPartitionCount_eq_weightedPartitionCount (k n : ℕ) :
    coloredPartitionCount k n = Combinatorics.weightedPartitionCount (fun _ ↦ k) n := by
  rw [coloredPartitionCount_def, Combinatorics.card_coloredPartition]

@[simp]
theorem coloredPartitionCount_zero_right (k : ℕ) : coloredPartitionCount k 0 = 1 := by
  rw [coloredPartitionCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_zero]

/-- At $k = 1$, $p_1(n)$ equals the unrestricted integer partition count $p(n)$. -/
theorem coloredPartitionCount_one (n : ℕ) :
    coloredPartitionCount 1 n = Fintype.card (Nat.Partition n) := by
  rw [coloredPartitionCount_def]
  exact Fintype.card_congr (Combinatorics.coloredPartitionConstOneEquiv n)

/-- Ordinary generating series $\sum_{n=0}^\infty p_k(n) X^n \in R⟦X⟧$. -/
noncomputable def coloredPartitionSeries (R : Type*) [Semiring R] (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (coloredPartitionCount k n : R)

theorem coloredPartitionSeries_def (R : Type*) [Semiring R] (k : ℕ) :
    coloredPartitionSeries R k = PowerSeries.mk fun n ↦ (coloredPartitionCount k n : R) := by
  rfl

@[simp]
theorem coeff_coloredPartitionSeries (R : Type*) [Semiring R] (k n : ℕ) :
    coeff n (coloredPartitionSeries R k) = (coloredPartitionCount k n : R) := by
  rw [coloredPartitionSeries_def, coeff_mk]

@[simp]
theorem constantCoeff_coloredPartitionSeries (R : Type*) [Semiring R] (k : ℕ) :
    constantCoeff (coloredPartitionSeries R k) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coloredPartitionSeries,
    coloredPartitionCount_zero_right, Nat.cast_one]

@[simp]
theorem map_coloredPartitionSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (k : ℕ) :
    PowerSeries.map φ (coloredPartitionSeries R k) = coloredPartitionSeries S k := by
  ext n
  simp

theorem coloredPartitionSeries_eq_weightedPartitionSeries (R : Type*) [Semiring R] (k : ℕ) :
    coloredPartitionSeries R k = PowerSeries.weightedPartitionSeries R (fun _ ↦ k) := by
  ext n
  simp [coloredPartitionCount_eq_weightedPartitionCount, PowerSeries.coeff_weightedPartitionSeries]

/-! ### Parity-Restricted Multicolored Partitions $a_{r,s}(n)$ -/

/-- Parity-dependent color multiplicity sequence assigning $r$ colors to even part sizes and $s$
colors to odd part sizes. -/
def parityPalette (r s : ℕ) : ℕ → ℕ :=
  fun m ↦ if Even m then r else s

theorem parityPalette_def (r s : ℕ) :
    parityPalette r s = fun m ↦ if Even m then r else s := by
  rfl

@[simp]
theorem parityPalette_apply (r s m : ℕ) :
    parityPalette r s m = if Even m then r else s := by
  rfl

@[simp]
theorem parityPalette_one_one : parityPalette 1 1 = fun _ ↦ 1 := by
  ext m
  simp

/-- A multicolored partition of $n$ wherein even parts appear in $r$ colors and odd parts appear in
$s$ colors, realized as `Combinatorics.ColoredPartition (parityPalette r s) n`. -/
abbrev ParityColoredPartition (r s n : ℕ) : Type :=
  Combinatorics.ColoredPartition (parityPalette r s) n

/-- The counting function $a_{r,s}(n)$ enumerating partitions of $n$ with $r$ colors for even parts
and $s$ colors for odd parts. -/
noncomputable def parityColoredCount (r s n : ℕ) : ℕ :=
  Fintype.card (ParityColoredPartition r s n)

theorem parityColoredCount_def (r s n : ℕ) :
    parityColoredCount r s n = Fintype.card (ParityColoredPartition r s n) := by
  rfl

theorem parityColoredCount_eq_weightedPartitionCount (r s n : ℕ) :
    parityColoredCount r s n = Combinatorics.weightedPartitionCount (parityPalette r s) n := by
  rw [parityColoredCount_def, Combinatorics.card_coloredPartition]

@[simp]
theorem parityColoredCount_zero_right (r s : ℕ) : parityColoredCount r s 0 = 1 := by
  rw [parityColoredCount_eq_weightedPartitionCount, Combinatorics.weightedPartitionCount_zero]

theorem parityColoredCount_one_one (n : ℕ) :
    parityColoredCount 1 1 n = Fintype.card (Nat.Partition n) := by
  rw [parityColoredCount_eq_weightedPartitionCount, parityPalette_one_one,
    Combinatorics.weightedPartitionCount_const_one]

/-- Ordinary generating series $\sum_{n=0}^\infty a_{r,s}(n) X^n \in R⟦X⟧$. -/
noncomputable def parityColoredSeries (R : Type*) [Semiring R] (r s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (parityColoredCount r s n : R)

theorem parityColoredSeries_def (R : Type*) [Semiring R] (r s : ℕ) :
    parityColoredSeries R r s = PowerSeries.mk fun n ↦ (parityColoredCount r s n : R) := by
  rfl

@[simp]
theorem coeff_parityColoredSeries (R : Type*) [Semiring R] (r s n : ℕ) :
    coeff n (parityColoredSeries R r s) = (parityColoredCount r s n : R) := by
  rw [parityColoredSeries_def, coeff_mk]

@[simp]
theorem constantCoeff_parityColoredSeries (R : Type*) [Semiring R] (r s : ℕ) :
    constantCoeff (parityColoredSeries R r s) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_parityColoredSeries,
    parityColoredCount_zero_right, Nat.cast_one]

@[simp]
theorem map_parityColoredSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (r s : ℕ) :
    PowerSeries.map φ (parityColoredSeries R r s) = parityColoredSeries S r s := by
  ext n
  simp

theorem parityColoredSeries_eq_weightedPartitionSeries (R : Type*) [Semiring R] (r s : ℕ) :
    parityColoredSeries R r s = PowerSeries.weightedPartitionSeries R (parityPalette r s) := by
  ext n
  simp [parityColoredCount_eq_weightedPartitionCount, PowerSeries.coeff_weightedPartitionSeries]

/-! ### Parity-Restricted Overcolored Partitions $\bar{a}_{r,s}(n)$ -/

/-- An overcolored partition of $n$ wherein even parts appear in $r$ colors, odd parts appear in
$s$ colors, and the first occurrence of each colored part may be overlined (`overlined` records the
subset of distinct `(size, color)` parts present in `base` whose first occurrence is overlined). -/
@[ext]
structure OvercoloredPartition (r s n : ℕ) where
  /-- Underlying parity-colored partition of $n$. -/
  base : ParityColoredPartition r s n
  /-- Set of distinct `(size, color)` parts whose first occurrence is overlined. -/
  overlined : Finset (ℕ × ℕ)
  /-- Only colored parts occurring in `base` may be overlined. -/
  overlined_subset : overlined ⊆ base.parts.toFinset
  deriving DecidableEq

/-- Finite enumeration of all $(r, s)$-overcolored partitions of $n$. -/
noncomputable instance instFintypeOvercoloredPartition (r s n : ℕ) :
    Fintype (OvercoloredPartition r s n) :=
  Fintype.ofEquiv
    (Σ P : ParityColoredPartition r s n, {S : Finset (ℕ × ℕ) // S ∈ P.parts.toFinset.powerset})
    { toFun := fun ⟨P, S, hS⟩ ↦ ⟨P, S, Finset.mem_powerset.mp hS⟩
      invFun := fun Q ↦ ⟨Q.base, Q.overlined, Finset.mem_powerset.mpr Q.overlined_subset⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- The counting function $\bar{a}_{r,s}(n)$ enumerating parity-restricted overcolored partitions
of $n$ with $r$ colors for even parts and $s$ colors for odd parts. -/
noncomputable def overcoloredCount (r s n : ℕ) : ℕ :=
  Fintype.card (OvercoloredPartition r s n)

theorem overcoloredCount_def (r s n : ℕ) :
    overcoloredCount r s n = Fintype.card (OvercoloredPartition r s n) := by
  rfl

/-- Fiberwise formula $\bar{a}_{r,s}(n) = \sum_{P} 2^{|\mathrm{supp}(P)|}$ over
$(r, s)$-parity-colored partitions $P$ of $n$. -/
theorem overcoloredCount_eq_sum_two_pow (r s n : ℕ) :
    overcoloredCount r s n =
      ∑ P : ParityColoredPartition r s n, 2 ^ P.parts.toFinset.card := by
  rw [overcoloredCount_def]
  have heq : Fintype.card (OvercoloredPartition r s n) =
      Fintype.card (Σ P : ParityColoredPartition r s n,
        {S : Finset (ℕ × ℕ) // S ∈ P.parts.toFinset.powerset}) := by
    refine Fintype.card_congr
      { toFun := fun Q ↦ ⟨Q.base, Q.overlined, Finset.mem_powerset.mpr Q.overlined_subset⟩
        invFun := fun ⟨P, S, hS⟩ ↦ ⟨P, S, Finset.mem_powerset.mp hS⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [heq, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Fintype.card_coe, Finset.card_powerset]

@[simp]
theorem overcoloredCount_zero_right (r s : ℕ) : overcoloredCount r s 0 = 1 := by
  rw [overcoloredCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨Combinatorics.ColoredPartition.empty _, ∅, by simp⟩, fun Q ↦ ?_⟩
  have hb : Q.base = Combinatorics.ColoredPartition.empty (parityPalette r s) :=
    Combinatorics.ColoredPartition.eq_empty Q.base
  have ho : Q.overlined = ∅ := by
    have hsub := Q.overlined_subset
    rw [hb, Combinatorics.ColoredPartition.empty_parts, Multiset.toFinset_zero,
      Finset.subset_empty] at hsub
    exact hsub
  ext1
  · exact hb
  · exact ho

/-- Monochromatic parity-colored partitions ($r = 1, s = 1$) are in bijection with
`Nat.Partition n`. -/
def parityColoredPartitionOneOneEquiv (n : ℕ) :
    ParityColoredPartition 1 1 n ≃ Nat.Partition n where
  toFun Λ :=
    { parts := Λ.parts.map Prod.fst
      parts_pos := fun {_} hm ↦ by
        obtain ⟨_, hp, rfl⟩ := Multiset.mem_map.mp hm
        exact Λ.parts_pos hp
      parts_sum := Λ.parts_sum }
  invFun p :=
    { parts := p.parts.map (·, 0)
      parts_pos := fun {_} hm ↦ by
        obtain ⟨_, hk, rfl⟩ := Multiset.mem_map.mp hm
        exact p.parts_pos hk
      parts_color := fun {_} hp ↦ by
        obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hp
        simp
      parts_sum := by simp [p.parts_sum] }
  left_inv Λ := by
    ext1
    change (Λ.parts.map Prod.fst).map (·, 0) = Λ.parts
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' Λ.parts]
    refine Multiset.map_congr rfl fun p hp ↦ Prod.ext rfl ?_
    have hc := Λ.parts_color hp
    simp only [parityPalette_apply, ite_self] at hc
    dsimp
    omega
  right_inv p := by
    ext1
    change (p.parts.map (·, 0)).map Prod.fst = p.parts
    rw [Multiset.map_map]
    simp

@[simp]
theorem parityColoredPartitionOneOneEquiv_apply_parts (n : ℕ)
    (Λ : ParityColoredPartition 1 1 n) :
    (parityColoredPartitionOneOneEquiv n Λ).parts = Λ.parts.map Prod.fst := by
  rfl

/-- At $(r, s) = (1, 1)$, $\bar{a}_{1,1}(n)$ coincides with the classical overpartition count
$\bar{p}(n)$ (`Nat.Partition.overpartitionCount n`). -/
theorem overcoloredCount_one_one (n : ℕ) :
    overcoloredCount 1 1 n = Nat.Partition.overpartitionCount n := by
  rw [overcoloredCount_eq_sum_two_pow, Nat.Partition.overpartitionCount_eq_sum_two_pow]
  refine Fintype.sum_equiv (parityColoredPartitionOneOneEquiv n) _ _ fun P ↦ ?_
  congr 1
  symm
  rw [parityColoredPartitionOneOneEquiv_apply_parts, Multiset.toFinset_map,
    Finset.card_image_of_injOn]
  intro x hx y hy hxy
  have hx' : x ∈ P.parts := Multiset.mem_toFinset.mp hx
  have hy' : y ∈ P.parts := Multiset.mem_toFinset.mp hy
  have hx2 := P.parts_color hx'
  have hy2 := P.parts_color hy'
  simp only [parityPalette_apply, ite_self] at hx2 hy2
  exact Prod.ext hxy (by omega)

/-- Illustrative combinatorial example: there are $8$ overpartitions of $3$. -/
theorem overcoloredCount_one_one_three : overcoloredCount 1 1 3 = 8 := by
  rw [overcoloredCount_one_one, Nat.Partition.overpartitionCount_three]

/-- Ordinary generating series $\bar{A}_{r,s}(X) = \sum_{n=0}^\infty \bar{a}_{r,s}(n) X^n$. -/
noncomputable def overcoloredSeries (R : Type*) [Semiring R] (r s : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (overcoloredCount r s n : R)

theorem overcoloredSeries_def (R : Type*) [Semiring R] (r s : ℕ) :
    overcoloredSeries R r s = PowerSeries.mk fun n ↦ (overcoloredCount r s n : R) := by
  rfl

@[simp]
theorem coeff_overcoloredSeries (R : Type*) [Semiring R] (r s n : ℕ) :
    coeff n (overcoloredSeries R r s) = (overcoloredCount r s n : R) := by
  rw [overcoloredSeries_def, coeff_mk]

@[simp]
theorem constantCoeff_overcoloredSeries (R : Type*) [Semiring R] (r s : ℕ) :
    constantCoeff (overcoloredSeries R r s) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_overcoloredSeries,
    overcoloredCount_zero_right, Nat.cast_one]

@[simp]
theorem map_overcoloredSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (r s : ℕ) :
    PowerSeries.map φ (overcoloredSeries R r s) = overcoloredSeries S r s := by
  ext n
  simp

theorem overcoloredSeries_one_one (R : Type*) [Semiring R] :
    overcoloredSeries R 1 1 = Nat.Partition.overpartitionSeries R := by
  ext n
  simp [overcoloredCount_one_one]

/-- The counting function $\bar{a}_r^*(n) = \bar{a}_{r,1}(n)$ enumerating overpartitions of $n$
wherein even parts appear in $r$ colors and odd parts are monochromatic. -/
noncomputable def evenOvercoloredCount (r n : ℕ) : ℕ :=
  overcoloredCount r 1 n

theorem evenOvercoloredCount_def (r : ℕ) :
    evenOvercoloredCount r = overcoloredCount r 1 := by
  rfl

@[simp]
theorem evenOvercoloredCount_apply (r n : ℕ) :
    evenOvercoloredCount r n = overcoloredCount r 1 n := by
  rfl

/-- Ordinary generating series $\sum_{n=0}^\infty \bar{a}_r^*(n) X^n \in R⟦X⟧$. -/
noncomputable def evenOvercoloredSeries (R : Type*) [Semiring R] (r : ℕ) : R⟦X⟧ :=
  overcoloredSeries R r 1

theorem evenOvercoloredSeries_def (R : Type*) [Semiring R] (r : ℕ) :
    evenOvercoloredSeries R r = overcoloredSeries R r 1 := by
  rfl

@[simp]
theorem coeff_evenOvercoloredSeries (R : Type*) [Semiring R] (r n : ℕ) :
    coeff n (evenOvercoloredSeries R r) = (evenOvercoloredCount r n : R) := by
  rw [evenOvercoloredSeries_def, coeff_overcoloredSeries, evenOvercoloredCount_apply]

@[simp]
theorem map_evenOvercoloredSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (r : ℕ) :
    PowerSeries.map φ (evenOvercoloredSeries R r) = evenOvercoloredSeries S r := by
  ext n
  simp

/-- The counting function $\bar{a}_s(n) = \bar{a}_{1,s}(n)$ enumerating overpartitions of $n$
wherein odd parts appear in $s$ colors and even parts are monochromatic. -/
noncomputable def oddOvercoloredCount (s n : ℕ) : ℕ :=
  overcoloredCount 1 s n

theorem oddOvercoloredCount_def (s : ℕ) :
    oddOvercoloredCount s = overcoloredCount 1 s := by
  rfl

@[simp]
theorem oddOvercoloredCount_apply (s n : ℕ) :
    oddOvercoloredCount s n = overcoloredCount 1 s n := by
  rfl

/-- Ordinary generating series $\sum_{n=0}^\infty \bar{a}_s(n) X^n \in R⟦X⟧$. -/
noncomputable def oddOvercoloredSeries (R : Type*) [Semiring R] (s : ℕ) : R⟦X⟧ :=
  overcoloredSeries R 1 s

theorem oddOvercoloredSeries_def (R : Type*) [Semiring R] (s : ℕ) :
    oddOvercoloredSeries R s = overcoloredSeries R 1 s := by
  rfl

@[simp]
theorem coeff_oddOvercoloredSeries (R : Type*) [Semiring R] (s n : ℕ) :
    coeff n (oddOvercoloredSeries R s) = (oddOvercoloredCount s n : R) := by
  rw [oddOvercoloredSeries_def, coeff_overcoloredSeries, oddOvercoloredCount_apply]

@[simp]
theorem map_oddOvercoloredSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (s : ℕ) :
    PowerSeries.map φ (oddOvercoloredSeries R s) = oddOvercoloredSeries S s := by
  ext n
  simp

end Papers.arxiv_2603_01669
