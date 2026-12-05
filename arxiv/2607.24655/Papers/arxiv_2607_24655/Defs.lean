module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Fornal, Yu-Chen Sun, "On the problem of
   large gcd for disjoint residue classes", arXiv:2607.24655, https://arxiv.org/abs/2607.24655.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.CoveringSystem
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.NumberTheory.Divisors

/-!
# Basic Definitions, Weights, and Double Counting for Disjoint Residue Classes

This module defines the colored complete graph construction, maximal-divisor vertex sets, vertex
weights, partition parameters `partitionTi` and `partitionKi`, double-counting identities, and a
concrete finite family witness for `f : Fin k → Int.CongruenceClass`. All results are proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2607_24655.maxPairwiseGcd`: maximum pairwise modulus gcd of a finite family of
  congruence classes, with `gcd_le_maxPairwiseGcd` and `two_le_maxPairwiseGcd`.
- `Papers.arxiv_2607_24655.divisibleVertices`: set of vertices whose modulus is divisible
  by `j`.
- `Papers.arxiv_2607_24655.maximalDivisorVertices`: set of vertices whose modulus is divisible
  by `j` and by no proper multiple `s * j ≤ d`, with `maximalDivisorVertices_eq_sdiff`,
  `mem_maximalDivisorVertices_iff_max`, and `biUnion_maximalDivisorVertices_eq_univ`.
- `Papers.arxiv_2607_24655.vertexWeight`, `Papers.arxiv_2607_24655.vertexWeightAt`: inverse
  multiplicity weights summing to `1` over `[1, d]` for each vertex and to `k` overall.
- `Papers.arxiv_2607_24655.partitionTi`, `Papers.arxiv_2607_24655.partitionKi`: divisor-sum
  parameter and part weight over a finite set of divisors `C : Finset ℕ`.
- `Papers.arxiv_2607_24655.exampleFamily`: concrete pairwise disjoint witness on `Fin 3`.
-/

public section

namespace Papers.arxiv_2607_24655

section MaxPairwiseGcd

/-- Maximum pairwise greatest common divisor of moduli among distinct congruence classes in
`f : Fin k → Int.CongruenceClass`. Equals `0` when `k ≤ 1`. -/
def maxPairwiseGcd {k : ℕ} (f : Fin k → Int.CongruenceClass) : ℕ :=
  ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)).sup
    (fun p ↦ Nat.gcd (f p.1).modulus (f p.2).modulus)

/-- Definitional equality for `maxPairwiseGcd`. -/
theorem maxPairwiseGcd_def {k : ℕ} (f : Fin k → Int.CongruenceClass) :
    maxPairwiseGcd f =
      ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p ↦ p.1 < p.2)).sup
        (fun p ↦ Nat.gcd (f p.1).modulus (f p.2).modulus) := by
  rw [maxPairwiseGcd]

/-- For any two distinct indices `i ≠ j`, the gcd of their moduli is at most
`maxPairwiseGcd f`. -/
theorem gcd_le_maxPairwiseGcd {k : ℕ} (f : Fin k → Int.CongruenceClass) {i j : Fin k}
    (hij : i ≠ j) : Nat.gcd (f i).modulus (f j).modulus ≤ maxPairwiseGcd f := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact Finset.le_sup (f := fun p : Fin k × Fin k ↦ Nat.gcd (f p.1).modulus (f p.2).modulus)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hlt⟩)
  · exact (hij heq).elim
  · rw [Nat.gcd_comm]
    exact Finset.le_sup (f := fun p : Fin k × Fin k ↦ Nat.gcd (f p.1).modulus (f p.2).modulus)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, i), hgt⟩)

/-- If `2 ≤ k`, all moduli are positive, and the congruence classes are pairwise disjoint, then
`2 ≤ maxPairwiseGcd f`. -/
theorem two_le_maxPairwiseGcd {k : ℕ} {f : Fin k → Int.CongruenceClass} (hk : 2 ≤ k)
    (hpos : ∀ i : Fin k, 0 < (f i).modulus)
    (hdisj : Pairwise fun i j ↦ (f i).Disjoint (f j)) : 2 ≤ maxPairwiseGcd f := by
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hlt : 1 < Nat.gcd (f i0).modulus (f i1).modulus :=
    (hdisj hne).one_lt_gcd (hpos i0)
  exact le_trans hlt (gcd_le_maxPairwiseGcd f hne)

/-- If `2 ≤ k`, all moduli are positive, and the congruence classes are pairwise disjoint, then
`1 ≤ maxPairwiseGcd f`. -/
theorem one_le_maxPairwiseGcd {k : ℕ} {f : Fin k → Int.CongruenceClass} (hk : 2 ≤ k)
    (hpos : ∀ i : Fin k, 0 < (f i).modulus)
    (hdisj : Pairwise fun i j ↦ (f i).Disjoint (f j)) : 1 ≤ maxPairwiseGcd f :=
  le_trans (by decide : 1 ≤ 2) (two_le_maxPairwiseGcd hk hpos hdisj)

end MaxPairwiseGcd

section VertexSets

/-- The finset of vertex indices `v : Fin k` whose modulus is divisible by `j`. -/
def divisibleVertices {k : ℕ} (f : Fin k → Int.CongruenceClass) (j : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun v : Fin k ↦ j ∣ (f v).modulus

/-- Definitional equality for `divisibleVertices`. -/
theorem divisibleVertices_def {k : ℕ} (f : Fin k → Int.CongruenceClass) (j : ℕ) :
    divisibleVertices f j = Finset.univ.filter fun v : Fin k ↦ j ∣ (f v).modulus := by
  rw [divisibleVertices]

/-- Membership characterization for `divisibleVertices`. -/
@[simp, grind =]
theorem mem_divisibleVertices {k : ℕ} {f : Fin k → Int.CongruenceClass} {j : ℕ} {v : Fin k} :
    v ∈ divisibleVertices f j ↔ j ∣ (f v).modulus := by
  simp [divisibleVertices]

/-- Every vertex has modulus divisible by `1`. -/
theorem divisibleVertices_one {k : ℕ} (f : Fin k → Int.CongruenceClass) :
    divisibleVertices f 1 = Finset.univ := by
  ext v
  simp

/-- When all moduli are positive, no vertex belongs to `divisibleVertices f 0`. -/
theorem divisibleVertices_zero {k : ℕ} {f : Fin k → Int.CongruenceClass}
    (hpos : ∀ v : Fin k, 0 < (f v).modulus) : divisibleVertices f 0 = ∅ := by
  ext v
  simp only [mem_divisibleVertices, zero_dvd_iff, Finset.notMem_empty, iff_false]
  exact (hpos v).ne'

/-- Antitonicity of `divisibleVertices` under divisibility. -/
theorem divisibleVertices_subset_of_dvd {k : ℕ} (f : Fin k → Int.CongruenceClass) {a b : ℕ}
    (hab : a ∣ b) : divisibleVertices f b ⊆ divisibleVertices f a := by
  intro v hv
  exact mem_divisibleVertices.mpr (dvd_trans hab (mem_divisibleVertices.mp hv))

/-- The finset of vertex indices `v : Fin k` whose modulus is divisible by `j` and by no proper
multiple `s * j` with `2 ≤ s ≤ d / j`. -/
def maximalDivisorVertices {k : ℕ} (f : Fin k → Int.CongruenceClass) (d j : ℕ) :
    Finset (Fin k) :=
  (divisibleVertices f j).filter fun v ↦ ∀ s ∈ Finset.Icc 2 (d / j), ¬ (s * j ∣ (f v).modulus)

/-- Definitional equality for `maximalDivisorVertices`. -/
theorem maximalDivisorVertices_def {k : ℕ} (f : Fin k → Int.CongruenceClass) (d j : ℕ) :
    maximalDivisorVertices f d j =
      (divisibleVertices f j).filter
        fun v ↦ ∀ s ∈ Finset.Icc 2 (d / j), ¬ (s * j ∣ (f v).modulus) := by
  rw [maximalDivisorVertices]

/-- Membership characterization for `maximalDivisorVertices`. -/
@[simp, grind =]
theorem mem_maximalDivisorVertices {k : ℕ} {f : Fin k → Int.CongruenceClass}
    {d j : ℕ} {v : Fin k} :
    v ∈ maximalDivisorVertices f d j ↔
      j ∣ (f v).modulus ∧ ∀ s ∈ Finset.Icc 2 (d / j), ¬ (s * j ∣ (f v).modulus) := by
  simp [maximalDivisorVertices]

/-- Inclusion-exclusion characterization of `maximalDivisorVertices` as the set difference of
`divisibleVertices f j` and the union of `divisibleVertices f (s * j)` over `2 ≤ s ≤ d / j`. -/
theorem maximalDivisorVertices_eq_sdiff {k : ℕ} (f : Fin k → Int.CongruenceClass) (d j : ℕ) :
    maximalDivisorVertices f d j =
      divisibleVertices f j \
        (Finset.Icc 2 (d / j)).biUnion (fun s ↦ divisibleVertices f (s * j)) := by
  ext v
  simp only [mem_maximalDivisorVertices, Finset.mem_sdiff, mem_divisibleVertices,
    Finset.mem_biUnion, not_exists, not_and]

/-- Every vertex in `maximalDivisorVertices f d j` belongs to `divisibleVertices f j`. -/
theorem maximalDivisorVertices_subset_divisibleVertices {k : ℕ}
    (f : Fin k → Int.CongruenceClass) (d j : ℕ) :
    maximalDivisorVertices f d j ⊆ divisibleVertices f j := by
  intro v hv
  exact mem_divisibleVertices.mpr (mem_maximalDivisorVertices.mp hv).1

/-- For positive `j`, `v ∈ maximalDivisorVertices f d j` holds if and only if `j ∣ (f v).modulus`
and no multiple `j' ∈ [1, d]` of `j` divides `(f v).modulus` other than `j` itself. -/
theorem mem_maximalDivisorVertices_iff_max {k : ℕ} {f : Fin k → Int.CongruenceClass}
    {d j : ℕ} (hj : 1 ≤ j) {v : Fin k} :
    v ∈ maximalDivisorVertices f d j ↔
      j ∣ (f v).modulus ∧ ∀ j' ∈ Finset.Icc 1 d, j ∣ j' → j' ∣ (f v).modulus → j' = j := by
  rw [mem_maximalDivisorVertices]
  refine ⟨fun ⟨hjv, hno⟩ ↦ ⟨hjv, fun j' hj' hjj' hj'v ↦ ?_⟩, fun ⟨hjv, hmax⟩ ↦ ⟨hjv, ?_⟩⟩
  · rcases Finset.mem_Icc.mp hj' with ⟨hj'1, hj'd⟩
    rcases hjj' with ⟨s, rfl⟩
    have hs1 : 1 ≤ s := by
      rcases Nat.eq_zero_or_pos s with rfl | hspos
      · simp at hj'1
      · exact hspos
    by_cases hs : s = 1
    · simp [hs]
    · have hs2 : 2 ≤ s := by omega
      have hsd : s ≤ d / j := (Nat.le_div_iff_mul_le hj).mpr (by simpa [mul_comm] using hj'd)
      exact absurd (by simpa [mul_comm] using hj'v) (hno s (Finset.mem_Icc.mpr ⟨hs2, hsd⟩))
  · intro s hs hmul
    rcases Finset.mem_Icc.mp hs with ⟨hs2, hsd⟩
    have hsjd : s * j ≤ d := le_trans (Nat.mul_le_mul_right j hsd) (Nat.div_mul_le_self d j)
    have hsj1 : 1 ≤ s * j := by nlinarith
    have heq : s * j = j :=
      hmax (s * j) (Finset.mem_Icc.mpr ⟨hsj1, hsjd⟩) (dvd_mul_left j s) hmul
    have hs1 : s = 1 := by
      have := congrArg (· / j) heq
      simpa [Nat.mul_div_cancel _ hj, Nat.div_self hj] using this
    omega

/-- When `0 < (f v).modulus`, `v` does not belong to `maximalDivisorVertices f d 0`. -/
theorem notMem_maximalDivisorVertices_zero_right {k : ℕ} {f : Fin k → Int.CongruenceClass}
    {d : ℕ} {v : Fin k} (hv : 0 < (f v).modulus) : v ∉ maximalDivisorVertices f d 0 := by
  rw [mem_maximalDivisorVertices, zero_dvd_iff]
  rintro ⟨h0, _⟩
  exact hv.ne' h0

/-- When all moduli are positive, `maximalDivisorVertices f d 0` is empty. -/
theorem maximalDivisorVertices_zero_right {k : ℕ} {f : Fin k → Int.CongruenceClass} {d : ℕ}
    (hpos : ∀ v : Fin k, 0 < (f v).modulus) : maximalDivisorVertices f d 0 = ∅ := by
  ext v
  simp [notMem_maximalDivisorVertices_zero_right (hpos v)]

/-- For `1 ≤ d`, every vertex `v : Fin k` belongs to `maximalDivisorVertices f d j` for some
`j ∈ [1, d]`. -/
theorem exists_mem_maximalDivisorVertices {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ}
    (hd : 1 ≤ d) (v : Fin k) : ∃ j ∈ Finset.Icc 1 d, v ∈ maximalDivisorVertices f d j := by
  let S : Finset ℕ := (Finset.Icc 1 d).filter fun j ↦ j ∣ (f v).modulus
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hd⟩, one_dvd _⟩
  let j := S.max' ⟨1, h1S⟩
  have hjS : j ∈ S := Finset.max'_mem S ⟨1, h1S⟩
  rcases Finset.mem_filter.mp hjS with ⟨hjIcc, hjv⟩
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hjIcc).1
  refine ⟨j, hjIcc, mem_maximalDivisorVertices.mpr ⟨hjv, fun s hs hmul ↦ ?_⟩⟩
  rcases Finset.mem_Icc.mp hs with ⟨hs2, hsd⟩
  have hsjd : s * j ≤ d := le_trans (Nat.mul_le_mul_right j hsd) (Nat.div_mul_le_self d j)
  have hsj1 : 1 ≤ s * j := by nlinarith
  have hsjS : s * j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hsj1, hsjd⟩, hmul⟩
  have hle : s * j ≤ j := Finset.le_max' S (s * j) hsjS
  nlinarith

/-- For `1 ≤ d`, the sets `maximalDivisorVertices f d j` for `j ∈ [1, d]` cover `Finset.univ`. -/
theorem biUnion_maximalDivisorVertices_eq_univ {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ}
    (hd : 1 ≤ d) : (Finset.Icc 1 d).biUnion (maximalDivisorVertices f d) = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro v
  rw [Finset.mem_biUnion]
  exact exists_mem_maximalDivisorVertices f hd v

/-- For `1 ≤ d`, the number of vertices `k` is at most the sum of the cardinalities of
`maximalDivisorVertices f d j` over `j ∈ [1, d]`. -/
theorem card_le_sum_card_maximalDivisorVertices {k : ℕ} (f : Fin k → Int.CongruenceClass)
    {d : ℕ} (hd : 1 ≤ d) : k ≤ ∑ j ∈ Finset.Icc 1 d, (maximalDivisorVertices f d j).card := by
  calc
    k = (Finset.univ : Finset (Fin k)).card := (Finset.card_fin k).symm
    _ = ((Finset.Icc 1 d).biUnion (maximalDivisorVertices f d)).card := by
      rw [biUnion_maximalDivisorVertices_eq_univ f hd]
    _ ≤ ∑ j ∈ Finset.Icc 1 d, (maximalDivisorVertices f d j).card := Finset.card_biUnion_le

end VertexSets

section VertexWeights

/-- The multiplicity weight of vertex `v`, defined as the reciprocal of the number of indices
`j ∈ [1, d]` with `v ∈ maximalDivisorVertices f d j`. -/
noncomputable def vertexWeight {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ)
    (v : Fin k) : ℝ :=
  1 / (((Finset.Icc 1 d).filter fun j ↦ v ∈ maximalDivisorVertices f d j).card : ℝ)

/-- Definitional equality for `vertexWeight`. -/
theorem vertexWeight_def {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ) (v : Fin k) :
    vertexWeight f d v =
      1 / (((Finset.Icc 1 d).filter fun j ↦ v ∈ maximalDivisorVertices f d j).card : ℝ) := by
  rw [vertexWeight]

/-- When `1 ≤ d`, at least one `j ∈ [1, d]` has `v ∈ maximalDivisorVertices f d j`. -/
theorem one_le_card_filter_maximalDivisorVertices {k : ℕ} (f : Fin k → Int.CongruenceClass)
    {d : ℕ} (hd : 1 ≤ d) (v : Fin k) :
    1 ≤ ((Finset.Icc 1 d).filter fun j ↦ v ∈ maximalDivisorVertices f d j).card := by
  obtain ⟨j, hjIcc, hjv⟩ := exists_mem_maximalDivisorVertices f hd v
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjIcc, hjv⟩⟩

/-- When `1 ≤ d`, every vertex has strictly positive weight. -/
theorem vertexWeight_pos {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ} (hd : 1 ≤ d)
    (v : Fin k) : 0 < vertexWeight f d v := by
  rw [vertexWeight_def]
  have hcard : 0 < ((Finset.Icc 1 d).filter fun j ↦ v ∈ maximalDivisorVertices f d j).card :=
    one_le_card_filter_maximalDivisorVertices f hd v
  positivity

/-- Every vertex weight is nonnegative. -/
theorem vertexWeight_nonneg {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ) (v : Fin k) :
    0 ≤ vertexWeight f d v := by
  rw [vertexWeight_def]
  positivity

/-- Every vertex weight is at most `1`. -/
theorem vertexWeight_le_one {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ) (v : Fin k) :
    vertexWeight f d v ≤ 1 := by
  rw [vertexWeight_def]
  set c := ((Finset.Icc 1 d).filter fun j ↦ v ∈ maximalDivisorVertices f d j).card
  rcases Nat.eq_zero_or_pos c with hc | hc
  · simp [hc]
  · exact div_le_one_of_le₀ (by exact_mod_cast hc) (by positivity)

/-- If `v` belongs to `maximalDivisorVertices f d j` for every `j` in a nonempty subset
`S ⊆ Finset.Icc 1 d`, then `vertexWeight f d v ≤ 1 / S.card`. -/
theorem vertexWeight_le_one_div_card {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ}
    {S : Finset ℕ} (hSIcc : S ⊆ Finset.Icc 1 d) (hSne : S.Nonempty)
    {v : Fin k} (hv : ∀ j ∈ S, v ∈ maximalDivisorVertices f d j) :
    vertexWeight f d v ≤ 1 / (S.card : ℝ) := by
  rw [vertexWeight_def]
  have hsub : S ⊆ (Finset.Icc 1 d).filter fun j ↦ v ∈ maximalDivisorVertices f d j := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨hSIcc hj, hv j hj⟩
  have hcard : S.card ≤ ((Finset.Icc 1 d).filter fun j ↦ v ∈ maximalDivisorVertices f d j).card :=
    Finset.card_le_card hsub
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  exact one_div_le_one_div_of_le hSpos (Nat.cast_le.mpr hcard)

/-- The localized vertex weight `w(v, n)`, equal to `vertexWeight f d v` when
`v ∈ maximalDivisorVertices f d n` and `0` otherwise. -/
noncomputable def vertexWeightAt {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ)
    (v : Fin k) (n : ℕ) : ℝ :=
  if v ∈ maximalDivisorVertices f d n then vertexWeight f d v else 0

/-- Definitional equality for `vertexWeightAt`. -/
theorem vertexWeightAt_def {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ)
    (v : Fin k) (n : ℕ) :
    vertexWeightAt f d v n =
      if v ∈ maximalDivisorVertices f d n then vertexWeight f d v else 0 := by
  rw [vertexWeightAt]

/-- When `v ∈ maximalDivisorVertices f d n`, `vertexWeightAt f d v n` equals
`vertexWeight f d v`. -/
@[simp, grind =]
theorem vertexWeightAt_of_mem {k : ℕ} {f : Fin k → Int.CongruenceClass} {d : ℕ}
    {v : Fin k} {n : ℕ} (hv : v ∈ maximalDivisorVertices f d n) :
    vertexWeightAt f d v n = vertexWeight f d v := by
  simp [vertexWeightAt, hv]

/-- When `v ∉ maximalDivisorVertices f d n`, `vertexWeightAt f d v n` equals `0`. -/
@[simp, grind =]
theorem vertexWeightAt_of_not_mem {k : ℕ} {f : Fin k → Int.CongruenceClass} {d : ℕ}
    {v : Fin k} {n : ℕ} (hv : v ∉ maximalDivisorVertices f d n) :
    vertexWeightAt f d v n = 0 := by
  simp [vertexWeightAt, hv]

/-- Every localized vertex weight is nonnegative. -/
theorem vertexWeightAt_nonneg {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ)
    (v : Fin k) (n : ℕ) : 0 ≤ vertexWeightAt f d v n := by
  rw [vertexWeightAt_def]
  split_ifs
  · exact vertexWeight_nonneg f d v
  · exact le_rfl

/-- Every localized vertex weight is bounded above by `vertexWeight f d v`. -/
theorem vertexWeightAt_le_vertexWeight {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ)
    (v : Fin k) (n : ℕ) : vertexWeightAt f d v n ≤ vertexWeight f d v := by
  rw [vertexWeightAt_def]
  split_ifs
  · exact le_rfl
  · exact vertexWeight_nonneg f d v

/-- Every localized vertex weight is at most `1`. -/
theorem vertexWeightAt_le_one {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ)
    (v : Fin k) (n : ℕ) : vertexWeightAt f d v n ≤ 1 :=
  le_trans (vertexWeightAt_le_vertexWeight f d v n) (vertexWeight_le_one f d v)

/-- For `1 ≤ d`, summing `vertexWeightAt f d v n` over `n ∈ [1, d]` gives `1`. -/
theorem sum_Icc_vertexWeightAt_eq_one {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ}
    (hd : 1 ≤ d) (v : Fin k) : ∑ n ∈ Finset.Icc 1 d, vertexWeightAt f d v n = 1 := by
  have hsum :
      ∑ n ∈ Finset.Icc 1 d, vertexWeightAt f d v n =
        (((Finset.Icc 1 d).filter fun n ↦ v ∈ maximalDivisorVertices f d n).card : ℝ) *
          vertexWeight f d v := by
    simp only [vertexWeightAt_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, vertexWeight_def]
  have hne :
      (((Finset.Icc 1 d).filter fun n ↦ v ∈ maximalDivisorVertices f d n).card : ℝ) ≠ 0 := by
    have hpos := one_le_card_filter_maximalDivisorVertices f hd v
    positivity
  exact mul_one_div_cancel hne

/-- For any subset `C ⊆ [1, d]`, the sum of `vertexWeightAt f d v n` over `n ∈ C` is at most
`1`. -/
theorem sum_subset_Icc_vertexWeightAt_le_one {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ}
    {C : Finset ℕ} (hCIcc : C ⊆ Finset.Icc 1 d) (v : Fin k) :
    ∑ n ∈ C, vertexWeightAt f d v n ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hC : C = ∅ := Finset.subset_empty.mp (by simpa using hCIcc)
    simp [hC]
  · calc
      ∑ n ∈ C, vertexWeightAt f d v n
          ≤ ∑ n ∈ Finset.Icc 1 d, vertexWeightAt f d v n :=
        Finset.sum_le_sum_of_subset_of_nonneg hCIcc fun n _ _ ↦ vertexWeightAt_nonneg f d v n
      _ = 1 := sum_Icc_vertexWeightAt_eq_one f hd v

/-- Summing `vertexWeightAt f d v n` over `v ∈ maximalDivisorVertices f d n` equals summing
over all `v : Fin k`. -/
theorem sum_maximalDivisorVertices_vertexWeightAt_eq {k : ℕ}
    (f : Fin k → Int.CongruenceClass) (d n : ℕ) :
    ∑ v ∈ maximalDivisorVertices f d n, vertexWeightAt f d v n =
      ∑ v : Fin k, vertexWeightAt f d v n := by
  exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ vertexWeightAt_of_not_mem hv

/-- Double counting identity: for `1 ≤ d`, the total weight over all `n ∈ [1, d]` and all
vertices `v : Fin k` equals `k`. -/
theorem sum_Icc_sum_vertexWeightAt_eq_card {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ}
    (hd : 1 ≤ d) :
    ∑ n ∈ Finset.Icc 1 d, ∑ v : Fin k, vertexWeightAt f d v n = (k : ℝ) := by
  rw [Finset.sum_comm]
  simp_rw [sum_Icc_vertexWeightAt_eq_one f hd]
  simp

end VertexWeights

section PartitionQuantities

/-- The divisor-sum parameter `T_i` attached to a subset `C : Finset ℕ` and scale `d`. -/
noncomputable def partitionTi (d : ℕ) (C : Finset ℕ) : ℝ :=
  (((C.sup fun m ↦ ∑ e ∈ m.divisors, ∑ n ∈ C with Nat.gcd n m = e, e) : ℕ) : ℝ) / (d : ℝ)

/-- Definitional equality for `partitionTi`. -/
theorem partitionTi_def (d : ℕ) (C : Finset ℕ) :
    partitionTi d C =
      (((C.sup fun m ↦ ∑ e ∈ m.divisors, ∑ n ∈ C with Nat.gcd n m = e, e) : ℕ) : ℝ) /
        (d : ℝ) := by
  rw [partitionTi]

/-- The parameter `partitionTi d C` is always nonnegative. -/
theorem partitionTi_nonneg (d : ℕ) (C : Finset ℕ) : 0 ≤ partitionTi d C := by
  rw [partitionTi_def]
  positivity

/-- When every element of `C` is positive, `partitionTi d C` equals the normalized supremum of
`∑ n ∈ C, Nat.gcd n m` over `m ∈ C`. -/
theorem partitionTi_eq_sup_sum_gcd {d : ℕ} {C : Finset ℕ} (hpos : ∀ m ∈ C, 1 ≤ m) :
    partitionTi d C = (((C.sup fun m ↦ ∑ n ∈ C, Nat.gcd n m) : ℕ) : ℝ) / (d : ℝ) := by
  rw [partitionTi_def]
  congr 2
  refine Finset.sup_congr rfl fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by have := hpos m hm; omega
  have hcongr :
      (∑ e ∈ m.divisors, ∑ n ∈ C with Nat.gcd n m = e, e) =
        ∑ e ∈ m.divisors, ∑ n ∈ C with Nat.gcd n m = e, Nat.gcd n m := by
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    exact (Finset.mem_filter.mp hn).2.symm
  rw [hcongr]
  exact Finset.sum_fiberwise_of_maps_to
    (fun n _ ↦ Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n m, hm0⟩) _

/-- For `m ∈ C` when all elements of `C` are positive and `0 < d`,
`∑ n ∈ C, (Nat.gcd n m : ℝ) ≤ d * partitionTi d C`. -/
theorem sum_gcd_le_mul_partitionTi {d : ℕ} {C : Finset ℕ} (hpos : ∀ x ∈ C, 1 ≤ x)
    (hd : 0 < d) {m : ℕ} (hm : m ∈ C) :
    ∑ n ∈ C, (Nat.gcd n m : ℝ) ≤ (d : ℝ) * partitionTi d C := by
  rw [partitionTi_eq_sup_sum_gcd hpos]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [mul_div_cancel₀ _ hd0]
  have hle : ∑ n ∈ C, Nat.gcd n m ≤ C.sup fun x ↦ ∑ n ∈ C, Nat.gcd n x :=
    Finset.le_sup (f := fun x ↦ ∑ n ∈ C, Nat.gcd n x) hm
  exact_mod_cast hle

/-- Symmetric variant of `sum_gcd_le_mul_partitionTi` with `Nat.gcd m n`. -/
theorem sum_gcd_left_le_mul_partitionTi {d : ℕ} {C : Finset ℕ} (hpos : ∀ x ∈ C, 1 ≤ x)
    (hd : 0 < d) {m : ℕ} (hm : m ∈ C) :
    ∑ n ∈ C, (Nat.gcd m n : ℝ) ≤ (d : ℝ) * partitionTi d C := by
  simpa only [Nat.gcd_comm m] using sum_gcd_le_mul_partitionTi hpos hd hm

/-- For a singleton `{m}` with `1 ≤ m ≤ d`, `partitionTi d {m} ≤ 1`. -/
theorem partitionTi_singleton_le_one {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    partitionTi d {m} ≤ 1 := by
  have hpos : ∀ x ∈ ({m} : Finset ℕ), 1 ≤ x := by
    intro x hx
    rw [Finset.mem_singleton.mp hx]
    exact hm1
  rw [partitionTi_eq_sup_sum_gcd hpos]
  simp only [Finset.sup_singleton, Finset.sum_singleton, Nat.gcd_self]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hmd) (Nat.cast_nonneg d)

/-- Upper bound for `partitionTi d C` via the relaxed divisor-sum
`∑ e ∣ m, ∑ n ∈ C, [e ∣ n] e`. -/
theorem partitionTi_le_div_of_forall_sum_dvd {d : ℕ} {C : Finset ℕ} {B : ℝ}
    (hd : 0 < d) (hB : 0 ≤ B)
    (hbound : ∀ m ∈ C, ((∑ e ∈ m.divisors, ∑ n ∈ C with e ∣ n, e : ℕ) : ℝ) ≤ B) :
    partitionTi d C ≤ B / (d : ℝ) := by
  rw [partitionTi_def]
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine div_le_div_of_nonneg_right ?_ hdpos.le
  have hsup :
      (((C.sup fun m ↦ ∑ e ∈ m.divisors, ∑ n ∈ C with Nat.gcd n m = e, e) : ℕ) : ℝ) ≤ B := by
    rcases C.eq_empty_or_nonempty with rfl | hCne
    · simpa using hB
    · obtain ⟨m0, hm0C, hm0eq⟩ :=
        Finset.exists_mem_eq_sup C hCne
          (fun m ↦ ∑ e ∈ m.divisors, ∑ n ∈ C with Nat.gcd n m = e, e)
      rw [hm0eq]
      have hle_nat :
          (∑ e ∈ m0.divisors, ∑ n ∈ C with Nat.gcd n m0 = e, e) ≤
            ∑ e ∈ m0.divisors, ∑ n ∈ C with e ∣ n, e := by
        refine Finset.sum_le_sum fun e _ ↦ Finset.sum_le_sum_of_subset ?_
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnC, hgcd⟩
        exact Finset.mem_filter.mpr ⟨hnC, hgcd ▸ Nat.gcd_dvd_left n m0⟩
      exact le_trans (Nat.cast_le.mpr hle_nat) (hbound m0 hm0C)
  exact hsup

/-- The total vertex weight `k_i` carried by the sets `maximalDivisorVertices f d n` for
`n ∈ C`. -/
noncomputable def partitionKi {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ)
    (C : Finset ℕ) : ℝ :=
  ∑ n ∈ C, ∑ v : Fin k, vertexWeightAt f d v n

/-- Definitional equality for `partitionKi`. -/
theorem partitionKi_def {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ) (C : Finset ℕ) :
    partitionKi f d C = ∑ n ∈ C, ∑ v : Fin k, vertexWeightAt f d v n := by
  rw [partitionKi]

/-- The part weight `partitionKi f d C` is always nonnegative. -/
theorem partitionKi_nonneg {k : ℕ} (f : Fin k → Int.CongruenceClass) (d : ℕ) (C : Finset ℕ) :
    0 ≤ partitionKi f d C := by
  rw [partitionKi_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ vertexWeightAt_nonneg f d _ _

/-- For any subset `C ⊆ [1, d]`, `partitionKi f d C ≤ k`. -/
theorem partitionKi_le_card {k : ℕ} (f : Fin k → Int.CongruenceClass) {d : ℕ} {C : Finset ℕ}
    (hCIcc : C ⊆ Finset.Icc 1 d) : partitionKi f d C ≤ (k : ℝ) := by
  rw [partitionKi_def, Finset.sum_comm]
  calc
    ∑ v : Fin k, ∑ n ∈ C, vertexWeightAt f d v n
        ≤ ∑ _v : Fin k, (1 : ℝ) :=
      Finset.sum_le_sum fun v _ ↦ sum_subset_Icc_vertexWeightAt_le_one f hCIcc v
    _ = (k : ℝ) := by simp

/-- For `1 ≤ d` and any pairwise disjoint cover `I.biUnion C = Finset.Icc 1 d`, the sum of
`partitionKi f d (C i)` over `i ∈ I` equals `k`. -/
theorem sum_partitionKi_eq_card {k : ℕ} {ι : Type*} (f : Fin k → Int.CongruenceClass) {d : ℕ}
    (hd : 1 ≤ d) (I : Finset ι) (C : ι → Finset ℕ)
    (hdisj : (I : Set ι).PairwiseDisjoint C) (hcov : I.biUnion C = Finset.Icc 1 d) :
    ∑ i ∈ I, partitionKi f d (C i) = (k : ℝ) := by
  simp_rw [partitionKi_def]
  rw [← Finset.sum_biUnion hdisj, hcov]
  exact sum_Icc_sum_vertexWeightAt_eq_card f hd

end PartitionQuantities

section NonVacuityWitness

/-- Concrete pairwise disjoint family of `3` congruence classes (`0 (mod 2)`, `1 (mod 4)`,
`3 (mod 4)`), serving as an intended-domain witness. -/
def exampleFamily : Fin 3 → Int.CongruenceClass := ![⟨0, 2⟩, ⟨1, 4⟩, ⟨3, 4⟩]

/-- Definitional equality for `exampleFamily`. -/
theorem exampleFamily_def :
    exampleFamily = (![⟨0, 2⟩, ⟨1, 4⟩, ⟨3, 4⟩] : Fin 3 → Int.CongruenceClass) := by
  rw [exampleFamily]

/-- All moduli of `exampleFamily` are strictly positive. -/
theorem exampleFamily_modulus_pos : ∀ i : Fin 3, 0 < (exampleFamily i).modulus := by
  decide

/-- The three congruence classes in `exampleFamily` are pairwise disjoint. -/
theorem exampleFamily_pairwise_disjoint :
    Pairwise fun i j ↦ (exampleFamily i).Disjoint (exampleFamily j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- The maximum pairwise modulus gcd of `exampleFamily` equals `4`. -/
theorem maxPairwiseGcd_exampleFamily : maxPairwiseGcd exampleFamily = 4 := by
  decide

/-- Vertex `0` (`0 mod 2`) belongs to `maximalDivisorVertices exampleFamily 4 2`. -/
theorem mem_maximalDivisorVertices_exampleFamily_zero :
    (0 : Fin 3) ∈ maximalDivisorVertices exampleFamily 4 2 := by
  decide

/-- Vertex `1` (`1 mod 4`) belongs to `maximalDivisorVertices exampleFamily 4 4`. -/
theorem mem_maximalDivisorVertices_exampleFamily_one :
    (1 : Fin 3) ∈ maximalDivisorVertices exampleFamily 4 4 := by
  decide

/-- Vertex `1` (`1 mod 4`) does not belong to `maximalDivisorVertices exampleFamily 4 2`. -/
theorem notMem_maximalDivisorVertices_exampleFamily_one_two :
    (1 : Fin 3) ∉ maximalDivisorVertices exampleFamily 4 2 := by
  decide

/-- Verification of the double-counting total weight identity on `exampleFamily` at `d = 4`. -/
theorem sum_Icc_sum_vertexWeightAt_exampleFamily :
    ∑ n ∈ Finset.Icc 1 4, ∑ v : Fin 3, vertexWeightAt exampleFamily 4 v n = 3 := by
  simpa using sum_Icc_sum_vertexWeightAt_eq_card exampleFamily (by decide : 1 ≤ 4)

end NonVacuityWitness

end Papers.arxiv_2607_24655
