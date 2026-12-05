module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine and Roberto Tauraso,
"Franklin's identity for n-color partitions and companion Beck-type identities",
arXiv:2607.27753 (v1), https://arxiv.org/abs/2607.27753. Original paper copyright (c) 2026
Cristina Ballantine and Roberto Tauraso, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2607_27753/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.ColoredPartition

/-!
# Definitions, Statistics, and Enumerative Foundations for $n$-Color Partitions

Foundational definitions, part-scaling operations, partition statistics, filtered finite families,
and enumerative benchmarks for $n$-color partitions, formalizing the core setup of Cristina
Ballantine and Roberto Tauraso, *Franklin's identity for $n$-color partitions and companion
Beck-type identities* (`arXiv:2607.27753v1`).

An $n$-color partition of $m$ is represented directly by the canonical carrier
`Combinatorics.ColoredPartition id m`, whose multiset of colored parts consists of pairs
`p = (a, c) : ℕ × ℕ` with positive part size `0 < a` and 0-based color index `c < a`,
corresponding bijectively to the paper's 1-based colored part $a_i$ with subscript
$i = c + 1 \in \{1, \dots, a\}$. All definitions and theorems are formalized under standard Lean
axioms inside `namespace Papers.arxiv_2607_27753`.

## Main declarations

- **Colored-part subscripts, membership, divisibility, and scaling**
  (`Papers.arxiv_2607_27753.ColoredPartition`):
  - `Papers.arxiv_2607_27753.ColoredPartition.partSubscript`: 1-based color subscript `p.2 + 1`.
  - `Papers.arxiv_2607_27753.ColoredPartition.IsNColorPart`: $n$-color integer predicate
    `0 < p.1 ∧ p.2 < p.1` ($\mathbb{Z}_c$).
  - `Papers.arxiv_2607_27753.ColoredPartition.IsBothDivisibleBy`: joint divisibility of part
    size and 1-based subscript by `r`, equivalent to `r ∣ Nat.gcd p.1 (partSubscript p)`.
  - `Papers.arxiv_2607_27753.ColoredPartition.scalePart`,
    `Papers.arxiv_2607_27753.ColoredPartition.unscalePart`: multiplicative scaling and exact
    division of colored parts along both size and 1-based subscript, together with inverse,
    injectivity, $n$-color membership, and $\gcd$-homogeneity laws.
- **Partition statistics** (`Papers.arxiv_2607_27753.ColoredPartition`):
  - `parts_eq_zero_of_zero`: empty part multiset for every colored partition of `0`.
  - `Papers.arxiv_2607_27753.ColoredPartition.card_parts_le`: total part count
    $\ell(\Lambda) \le m$.
  - `Papers.arxiv_2607_27753.ColoredPartition.numDistinctParts`: distinct part count
    $\bar{\ell}(\Lambda)$.
  - `Papers.arxiv_2607_27753.ColoredPartition.numDivisibleParts`: number of distinct parts of
    $\Lambda$ whose size and 1-based subscript are both divisible by `r`.
  - `Papers.arxiv_2607_27753.ColoredPartition.numRepeatedParts`: number of distinct parts of
    $\Lambda$ occurring with multiplicity at least `r`.
  - `Papers.arxiv_2607_27753.ColoredPartition.numMidMultiplicityParts`: number of distinct parts
    of $\Lambda$ occurring with multiplicity strictly between `r` and `2 * r`.
- **Filtered $n$-color partition sets and mid-multiplicity totals**
  (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.nColorDivisibleSet`,
    `Papers.arxiv_2607_27753.nColorRepeatedSet`: the families $\mathcal{O}_{j,r}(m)$ and
    $\mathcal{D}_{j,r}(m)$ of $n$-color partitions of $m$.
  - `Papers.arxiv_2607_27753.nColorDivisibleByLength`,
    `Papers.arxiv_2607_27753.nColorRepeatedByLength`,
    `Papers.arxiv_2607_27753.nColorDivisibleByDistinct`,
    `Papers.arxiv_2607_27753.nColorRepeatedByDistinct`,
    `Papers.arxiv_2607_27753.nColorMidMultiplicityByCount`: trivariate refined sets
    $\mathcal{O}_{j,r}(k,m)$, $\mathcal{D}_{j,r}(k,m)$, $\widetilde{\mathcal{O}}_{j,r}(k,m)$,
    $\widetilde{\mathcal{D}}_{j,r}(k,m)$, and $\mathcal{T}_{j,r}(k,m)$, with fiberwise cardinality
    and weighted-sum identities.
  - `Papers.arxiv_2607_27753.nColorMidMultiplicityTotal`,
    `Papers.arxiv_2607_27753.card_nColorMidMultiplicityByCount_one_eq`: total count $T_{j,r}(m)$
    of mid-multiplicity parts across $\mathcal{D}_{j,r}(m)$ and the identity
    $|\mathcal{T}_{1,r}(1, m)| = T_{1,r}(m)$.
- **Enumerative bridges and $m = 3$ benchmark** (`Papers.arxiv_2607_27753`):
  - `Papers.arxiv_2607_27753.card_nColorPartition_eq_natCard_planePartition`: equinumerosity with
    plane partitions of volume $m$.
  - `Papers.arxiv_2607_27753.tsum_real_card_nColorPartition_eq_tprod`: real analytic
    Euler--MacMahon product $\sum_{m=0}^\infty p_{nc}(m) q^m =
    \prod_{m=0}^\infty ((1 - q^{m+1})^{m+1})^{-1}$ for $|q| < 1$.
  - `Papers.arxiv_2607_27753.nColorPartition_initial_counts`: OEIS A000219 values
    $1, 1, 3, 6, 13, 24, 48$ for $0 \le m \le 6$.
  - `Papers.arxiv_2607_27753.nColorPartitions_three_enumeration`: explicit construction and
    exhaustiveness of the six $n$-color partitions $(1_1, 1_1, 1_1)$, $(2_1, 1_1)$, $(2_2, 1_1)$,
    $(3_1)$, $(3_2)$, $(3_3)$ of $3$.

## Source correspondence

Source file: `n_color_Ballantine_Tauraso.tex`
(`arXiv:2607.27753v1`):
- Section 1, Equation (1) (lines 66--70): upstream
  `Combinatorics.tsum_real_card_partition_eq_tprod`.
- Section 1 (lines 85--96): `Papers.arxiv_2607_27753.ColoredPartition.partSubscript`,
  `Papers.arxiv_2607_27753.ColoredPartition.IsNColorPart`,
  `Papers.arxiv_2607_27753.ColoredPartition.IsBothDivisibleBy`,
  `Papers.arxiv_2607_27753.nColorDivisibleSet`,
  `Papers.arxiv_2607_27753.nColorRepeatedSet`,
  `Papers.arxiv_2607_27753.card_nColorPartition_eq_natCard_planePartition`,
  `Papers.arxiv_2607_27753.tsum_real_card_nColorPartition_eq_tprod`,
  `Papers.arxiv_2607_27753.nColorPartition_initial_counts`,
  `Papers.arxiv_2607_27753.nColorPartitions_three_enumeration`.
- Section 2 (lines 116--156): `Papers.arxiv_2607_27753.ColoredPartition.scalePart`,
  `Papers.arxiv_2607_27753.ColoredPartition.unscalePart`,
  `Papers.arxiv_2607_27753.ColoredPartition.numDivisibleParts`,
  `Papers.arxiv_2607_27753.ColoredPartition.numRepeatedParts`,
  `Papers.arxiv_2607_27753.nColorDivisibleByLength`,
  `Papers.arxiv_2607_27753.nColorRepeatedByLength`.
- Section 4 (lines 291--391): `Papers.arxiv_2607_27753.ColoredPartition.numDistinctParts`,
  `Papers.arxiv_2607_27753.ColoredPartition.numMidMultiplicityParts`,
  `Papers.arxiv_2607_27753.nColorDivisibleByDistinct`,
  `Papers.arxiv_2607_27753.nColorRepeatedByDistinct`,
  `Papers.arxiv_2607_27753.nColorMidMultiplicityByCount`,
  `Papers.arxiv_2607_27753.nColorMidMultiplicityTotal`,
  `Papers.arxiv_2607_27753.card_nColorMidMultiplicityByCount_one_eq`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2607_27753

open Combinatorics

namespace ColoredPartition

open Combinatorics.ColoredPartition

/-! ### 1-based part subscripts, $n$-color integers, divisibility, and part scaling -/

/-- The 1-based color subscript $i = c + 1 \in \mathbb{N}_{\ge 1}$ of a colored part $p = (a, c)$
represented with 0-based color index $c$. -/
def partSubscript (p : ℕ × ℕ) : ℕ := p.2 + 1
/-- Definitional unfolding of `partSubscript`. -/
theorem partSubscript_def (p : ℕ × ℕ) : partSubscript p = p.2 + 1 := rfl
@[simp, grind =] theorem partSubscript_mk (a c : ℕ) : partSubscript (a, c) = c + 1 := rfl
@[simp] theorem partSubscript_pos (p : ℕ × ℕ) : 0 < partSubscript p := Nat.succ_pos p.2
/-- Every colored part has 1-based subscript at least `1`. -/
theorem one_le_partSubscript (p : ℕ × ℕ) : 1 ≤ partSubscript p := Nat.succ_le_of_lt p.2.succ_pos
/-- Two colored parts with equal sizes and equal 1-based subscripts are equal. -/
theorem ext_partSubscript {p₁ p₂ : ℕ × ℕ} (h₁ : p₁.1 = p₂.1)
    (h₂ : partSubscript p₁ = partSubscript p₂) : p₁ = p₂ :=
  Prod.ext h₁ (Nat.succ.inj h₂)
/-- Every colored part occurring in an $n$-color partition `Λ : ColoredPartition id m` has 1-based
subscript at most its size `p.1`. -/
theorem partSubscript_le_of_mem_parts {m : ℕ} {Λ : ColoredPartition id m} {p : ℕ × ℕ}
    (hp : p ∈ Λ.parts) : partSubscript p ≤ p.1 :=
  Nat.succ_le_of_lt (Λ.parts_color hp)

/-- Membership predicate for an $n$-color integer `p = (a, c)` ($\mathbb{Z}_c$): positive size
`0 < a` and 0-based color index `c < a` (equivalently, 1-based subscript `1 ≤ c + 1 ≤ a`). -/
def IsNColorPart (p : ℕ × ℕ) : Prop := 0 < p.1 ∧ p.2 < p.1
/-- Definitional unfolding of `IsNColorPart`. -/
theorem isNColorPart_def (p : ℕ × ℕ) : IsNColorPart p = (0 < p.1 ∧ p.2 < p.1) := rfl
@[simp, grind =] theorem isNColorPart_iff {p : ℕ × ℕ} :
    IsNColorPart p ↔ 0 < p.1 ∧ p.2 < p.1 := Iff.rfl
/-- Characterization of `IsNColorPart` in terms of `partSubscript`: `0 < p.1` and
`partSubscript p ≤ p.1`. -/
theorem isNColorPart_iff_partSubscript {p : ℕ × ℕ} :
    IsNColorPart p ↔ 0 < p.1 ∧ partSubscript p ≤ p.1 := by
  rw [isNColorPart_iff, partSubscript_def]; omega
/-- Every colored part occurring in `Λ : ColoredPartition id m` satisfies `IsNColorPart`. -/
theorem isNColorPart_of_mem_parts {m : ℕ} {Λ : ColoredPartition id m} {p : ℕ × ℕ}
    (hp : p ∈ Λ.parts) : IsNColorPart p :=
  ⟨Λ.parts_pos hp, Λ.parts_color hp⟩
/-- Decidability of `IsNColorPart`. -/
instance instDecidablePredIsNColorPart : DecidablePred IsNColorPart :=
  fun p ↦ inferInstanceAs (Decidable (0 < p.1 ∧ p.2 < p.1))

/-- Predicate asserting that both the part size `p.1` and the 1-based color subscript
`partSubscript p = p.2 + 1` of a colored part `p` are divisible by `r`. -/
def IsBothDivisibleBy (r : ℕ) (p : ℕ × ℕ) : Prop := r ∣ p.1 ∧ r ∣ partSubscript p
/-- Definitional unfolding of `IsBothDivisibleBy`. -/
theorem isBothDivisibleBy_def (r : ℕ) (p : ℕ × ℕ) :
    IsBothDivisibleBy r p = (r ∣ p.1 ∧ r ∣ partSubscript p) := rfl
@[simp, grind =] theorem isBothDivisibleBy_iff {r : ℕ} {p : ℕ × ℕ} :
    IsBothDivisibleBy r p ↔ r ∣ p.1 ∧ r ∣ p.2 + 1 := Iff.rfl
/-- `IsBothDivisibleBy r p` holds if and only if `r` divides `Nat.gcd p.1 (partSubscript p)`. -/
theorem isBothDivisibleBy_iff_dvd_gcd {r : ℕ} {p : ℕ × ℕ} :
    IsBothDivisibleBy r p ↔ r ∣ Nat.gcd p.1 (partSubscript p) := by
  rw [isBothDivisibleBy_def, Nat.dvd_gcd_iff]
/-- Transitivity of `IsBothDivisibleBy` along divisibility `r₁ ∣ r₂`. -/
theorem IsBothDivisibleBy.of_dvd {r₁ r₂ : ℕ} {p : ℕ × ℕ} (hr : r₁ ∣ r₂)
    (hp : IsBothDivisibleBy r₂ p) : IsBothDivisibleBy r₁ p :=
  ⟨dvd_trans hr hp.1, dvd_trans hr hp.2⟩
/-- Decidability of `IsBothDivisibleBy r`. -/
instance instDecidablePredIsBothDivisibleBy (r : ℕ) : DecidablePred (IsBothDivisibleBy r) :=
  fun p ↦ inferInstanceAs (Decidable (r ∣ p.1 ∧ r ∣ partSubscript p))

/-- Multiply both the size and the 1-based color subscript of a colored part `p = (a, c)` by `s`,
sending `(a, c)` (representing $a_{c+1}$) to `(s * a, s * (c + 1) - 1)` (representing
$(s a)_{s(c+1)}$ for $s > 0$). -/
def scalePart (s : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (s * p.1, s * (p.2 + 1) - 1)
/-- Definitional unfolding of `scalePart`. -/
theorem scalePart_def (s : ℕ) (p : ℕ × ℕ) : scalePart s p = (s * p.1, s * (p.2 + 1) - 1) := rfl
@[simp, grind =] theorem scalePart_fst (s : ℕ) (p : ℕ × ℕ) : (scalePart s p).1 = s * p.1 := rfl
@[simp, grind =] theorem scalePart_snd (s : ℕ) (p : ℕ × ℕ) :
    (scalePart s p).2 = s * (p.2 + 1) - 1 := rfl
@[simp] theorem partSubscript_scalePart {s : ℕ} (hs : 0 < s) (p : ℕ × ℕ) :
    partSubscript (scalePart s p) = s * partSubscript p := by
  have hpos : 0 < s * (p.2 + 1) := Nat.mul_pos hs (Nat.succ_pos p.2)
  rw [partSubscript_def, scalePart_snd, partSubscript_def]; omega
@[simp] theorem scalePart_one (p : ℕ × ℕ) : scalePart 1 p = p := by
  ext <;> simp [scalePart_def]
/-- Associativity of `scalePart` for positive scale factors `0 < s₁` and `0 < s₂`. -/
theorem scalePart_mul {s₁ s₂ : ℕ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (p : ℕ × ℕ) :
    scalePart (s₁ * s₂) p = scalePart s₁ (scalePart s₂ p) := by
  refine ext_partSubscript (by simp [mul_assoc]) ?_
  rw [partSubscript_scalePart (Nat.mul_pos hs₁ hs₂), partSubscript_scalePart hs₁,
    partSubscript_scalePart hs₂, mul_assoc]
/-- For `0 < s`, `scalePart s p` satisfies `IsNColorPart` if and only if `p` does. -/
theorem isNColorPart_scalePart {s : ℕ} (hs : 0 < s) {p : ℕ × ℕ} :
    IsNColorPart (scalePart s p) ↔ IsNColorPart p := by
  rw [isNColorPart_iff_partSubscript, isNColorPart_iff_partSubscript, scalePart_fst,
    partSubscript_scalePart hs, Nat.mul_pos_iff_of_pos_left hs, Nat.mul_le_mul_left_iff hs]
/-- Scaling an $n$-color part by `s > 0` preserves `IsNColorPart`. -/
theorem IsNColorPart.scalePart {s : ℕ} (hs : 0 < s) {p : ℕ × ℕ} (hp : IsNColorPart p) :
    IsNColorPart (ColoredPartition.scalePart s p) :=
  (isNColorPart_scalePart hs).mpr hp
/-- For `0 < s`, `scalePart s` is injective on `ℕ × ℕ`. -/
theorem scalePart_injective {s : ℕ} (hs : 0 < s) : Function.Injective (scalePart s) := by
  intro p₁ p₂ h
  have h₁ : s * p₁.1 = s * p₂.1 := by simpa using congrArg Prod.fst h
  have h₂ : s * partSubscript p₁ = s * partSubscript p₂ := by
    simpa [partSubscript_scalePart hs] using congrArg partSubscript h
  exact ext_partSubscript (Nat.eq_of_mul_eq_mul_left hs h₁) (Nat.eq_of_mul_eq_mul_left hs h₂)
@[simp] theorem scalePart_inj {s : ℕ} (hs : 0 < s) {p₁ p₂ : ℕ × ℕ} :
    scalePart s p₁ = scalePart s p₂ ↔ p₁ = p₂ :=
  (scalePart_injective hs).eq_iff
/-- Whenever `0 < s` and `r ∣ s`, `scalePart s p` satisfies `IsBothDivisibleBy r`. -/
theorem isBothDivisibleBy_scalePart {r s : ℕ} (hs : 0 < s) (hrs : r ∣ s) (p : ℕ × ℕ) :
    IsBothDivisibleBy r (scalePart s p) := by
  rw [isBothDivisibleBy_def, scalePart_fst, partSubscript_scalePart hs]
  exact ⟨dvd_mul_of_dvd_left hrs p.1, dvd_mul_of_dvd_left hrs (partSubscript p)⟩
/-- Homogeneity of `Nat.gcd` of part size and 1-based subscript under `scalePart s` for `0 < s`. -/
theorem gcd_scalePart {s : ℕ} (hs : 0 < s) (p : ℕ × ℕ) :
    Nat.gcd (scalePart s p).1 (partSubscript (scalePart s p)) =
      s * Nat.gcd p.1 (partSubscript p) := by
  rw [scalePart_fst, partSubscript_scalePart hs, Nat.gcd_mul_left]
/-- For `0 < s`, `scalePart s p` is jointly divisible by `s * r` if and only if `p` is jointly
divisible by `r`. -/
theorem isBothDivisibleBy_mul_scalePart_iff {r s : ℕ} (hs : 0 < s) {p : ℕ × ℕ} :
    IsBothDivisibleBy (s * r) (scalePart s p) ↔ IsBothDivisibleBy r p := by
  rw [isBothDivisibleBy_iff_dvd_gcd, isBothDivisibleBy_iff_dvd_gcd, gcd_scalePart hs,
    mul_dvd_mul_iff_left hs.ne']

/-- Divide both the size and the 1-based color subscript of a colored part `p = (a, c)` by `s`,
sending `(a, c)` to `(a / s, (c + 1) / s - 1)`. -/
def unscalePart (s : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (p.1 / s, (p.2 + 1) / s - 1)
/-- Definitional unfolding of `unscalePart`. -/
theorem unscalePart_def (s : ℕ) (p : ℕ × ℕ) :
    unscalePart s p = (p.1 / s, (p.2 + 1) / s - 1) := rfl
@[simp, grind =] theorem unscalePart_fst (s : ℕ) (p : ℕ × ℕ) : (unscalePart s p).1 = p.1 / s := rfl
@[simp, grind =] theorem unscalePart_snd (s : ℕ) (p : ℕ × ℕ) :
    (unscalePart s p).2 = (p.2 + 1) / s - 1 := rfl
@[simp] theorem unscalePart_one (p : ℕ × ℕ) : unscalePart 1 p = p := by
  ext <;> simp [unscalePart_def]
@[simp] theorem unscalePart_scalePart {s : ℕ} (hs : 0 < s) (p : ℕ × ℕ) :
    unscalePart s (scalePart s p) = p := by
  refine ext_partSubscript (Nat.mul_div_right p.1 hs) ?_
  have hsub : (scalePart s p).2 + 1 = s * (p.2 + 1) := partSubscript_scalePart hs p
  rw [partSubscript_def, unscalePart_snd, hsub, Nat.mul_div_right (p.2 + 1) hs, partSubscript_def]
  omega
/-- For `0 < s` and `IsBothDivisibleBy s p`, `unscalePart s p` divides `partSubscript p` by `s`. -/
theorem partSubscript_unscalePart {s : ℕ} (hs : 0 < s) {p : ℕ × ℕ} (hd : IsBothDivisibleBy s p) :
    partSubscript (unscalePart s p) = partSubscript p / s := by
  have hpos : 0 < (p.2 + 1) / s := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos p.2) hd.2) hs
  rw [partSubscript_def, unscalePart_snd, partSubscript_def]; omega
/-- Left-inverse property `scalePart s (unscalePart s p) = p` when `0 < s` and
`IsBothDivisibleBy s p`. -/
theorem scalePart_unscalePart {s : ℕ} (hs : 0 < s) {p : ℕ × ℕ} (hd : IsBothDivisibleBy s p) :
    scalePart s (unscalePart s p) = p := by
  refine ext_partSubscript ?_ ?_
  · rw [scalePart_fst, unscalePart_fst, Nat.mul_div_cancel' hd.1]
  · rw [partSubscript_scalePart hs, partSubscript_unscalePart hs hd, Nat.mul_div_cancel' hd.2]
/-- Unscaling an $n$-color part `p` divisible by `s > 0` yields an $n$-color part. -/
theorem isNColorPart_unscalePart {s : ℕ} (hs : 0 < s) {p : ℕ × ℕ} (hv : IsNColorPart p)
    (hd : IsBothDivisibleBy s p) : IsNColorPart (unscalePart s p) :=
  (isNColorPart_scalePart hs).mp (by rwa [scalePart_unscalePart hs hd])
/-- Factoring `s` out of `Nat.gcd` under `unscalePart s` when `0 < s` and
`IsBothDivisibleBy s p`. -/
theorem gcd_unscalePart {s : ℕ} (hs : 0 < s) {p : ℕ × ℕ} (hd : IsBothDivisibleBy s p) :
    s * Nat.gcd (unscalePart s p).1 (partSubscript (unscalePart s p)) =
      Nat.gcd p.1 (partSubscript p) := by
  rw [← gcd_scalePart hs, scalePart_unscalePart hs hd]

/-! ### Partition statistics on `ColoredPartition` -/

/-- Every colored partition of `0` has empty multiset of parts. -/
theorem parts_eq_zero_of_zero {α : ℕ → ℕ} (Λ : ColoredPartition α 0) : Λ.parts = 0 := by
  rw [Λ.eq_empty, empty_parts]

private lemma card_le_sum_map_fst {s : Multiset (ℕ × ℕ)} (hpos : ∀ p ∈ s, 0 < p.1) :
    s.card ≤ (s.map Prod.fst).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    have ha : 1 ≤ a.1 := hpos a (Multiset.mem_cons_self a s)
    have hs : s.card ≤ (s.map Prod.fst).sum :=
      ih fun p hp ↦ hpos p (Multiset.mem_cons_of_mem hp)
    omega

/-- The total number of parts $\ell(\Lambda) = |\Lambda.\mathrm{parts}|$ of a colored partition of
`m` is at most `m`. -/
theorem card_parts_le {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) : Λ.parts.card ≤ m :=
  (card_le_sum_map_fst fun _ hp ↦ Λ.parts_pos hp).trans Λ.parts_sum.le

/-- The number of distinct colored parts $\bar{\ell}(\Lambda)$ occurring in `Λ`. -/
def numDistinctParts {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) : ℕ :=
  Λ.parts.toFinset.card
/-- Definitional unfolding of `numDistinctParts`. -/
theorem numDistinctParts_def {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) :
    numDistinctParts Λ = Λ.parts.toFinset.card := rfl
@[simp] theorem numDistinctParts_mk {α : ℕ → ℕ} {m : ℕ} (s : Multiset (ℕ × ℕ))
    (hpos : ∀ {p}, p ∈ s → 0 < p.1) (hcol : ∀ {p}, p ∈ s → p.2 < α p.1)
    (hsum : (s.map Prod.fst).sum = m) :
    numDistinctParts (ColoredPartition.mk s hpos hcol hsum) = s.toFinset.card := rfl
@[simp] theorem numDistinctParts_empty (α : ℕ → ℕ) : numDistinctParts (empty α) = 0 := by
  simp [numDistinctParts_def]
@[simp] theorem numDistinctParts_cast {α : ℕ → ℕ} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (Λ : ColoredPartition α m₁) : numDistinctParts (Λ.cast h) = numDistinctParts Λ := rfl
/-- `numDistinctParts Λ = 0` if and only if `m = 0`. -/
theorem numDistinctParts_eq_zero_iff {α : ℕ → ℕ} {m : ℕ} {Λ : ColoredPartition α m} :
    numDistinctParts Λ = 0 ↔ m = 0 := by
  rw [numDistinctParts_def, Finset.card_eq_zero, Multiset.toFinset_eq_empty]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact parts_eq_zero_of_zero Λ⟩
  rw [← Λ.parts_sum, h]; simp
/-- Every colored partition of a positive integer `m > 0` has at least one distinct part. -/
theorem numDistinctParts_pos {α : ℕ → ℕ} {m : ℕ} (hm : 0 < m) (Λ : ColoredPartition α m) :
    0 < numDistinctParts Λ :=
  Nat.pos_of_ne_zero fun h ↦ hm.ne' (numDistinctParts_eq_zero_iff.mp h)
/-- The number of distinct parts of `Λ` is at most the total number of parts of `Λ`. -/
theorem numDistinctParts_le_card_parts {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) :
    numDistinctParts Λ ≤ Λ.parts.card :=
  Multiset.toFinset_card_le Λ.parts
/-- The number of distinct parts of `Λ : ColoredPartition α m` is at most `m`. -/
theorem numDistinctParts_le {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) :
    numDistinctParts Λ ≤ m :=
  (numDistinctParts_le_card_parts Λ).trans (card_parts_le Λ)

/-- The number of distinct parts of an $n$-color partition `Λ : ColoredPartition id m` whose size
and 1-based subscript are both divisible by `r`. -/
def numDivisibleParts (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) : ℕ :=
  (Λ.parts.toFinset.filter (IsBothDivisibleBy r)).card
/-- Definitional unfolding of `numDivisibleParts`. -/
theorem numDivisibleParts_def (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    numDivisibleParts r Λ = (Λ.parts.toFinset.filter (IsBothDivisibleBy r)).card := rfl
@[simp] theorem numDivisibleParts_mk (r : ℕ) {m : ℕ} (s : Multiset (ℕ × ℕ))
    (hpos : ∀ {p}, p ∈ s → 0 < p.1) (hcol : ∀ {p}, p ∈ s → p.2 < id p.1)
    (hsum : (s.map Prod.fst).sum = m) :
    numDivisibleParts r (ColoredPartition.mk s hpos hcol hsum) =
      (s.toFinset.filter (IsBothDivisibleBy r)).card := rfl
@[simp] theorem numDivisibleParts_empty (r : ℕ) : numDivisibleParts r (empty id) = 0 := by
  simp [numDivisibleParts_def]
@[simp] theorem numDivisibleParts_cast (r : ℕ) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (Λ : ColoredPartition id m₁) : numDivisibleParts r (Λ.cast h) = numDivisibleParts r Λ := rfl
/-- `numDivisibleParts r Λ` is at most `numDistinctParts Λ`. -/
theorem numDivisibleParts_le_numDistinctParts (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    numDivisibleParts r Λ ≤ numDistinctParts Λ :=
  Finset.card_filter_le _ _
/-- `numDivisibleParts r Λ` is at most `m`. -/
theorem numDivisibleParts_le (r : ℕ) {m : ℕ} (Λ : ColoredPartition id m) :
    numDivisibleParts r Λ ≤ m :=
  (numDivisibleParts_le_numDistinctParts r Λ).trans (numDistinctParts_le Λ)
/-- `numDivisibleParts r Λ = 0` if and only if no part in `Λ.parts` has both size and 1-based
subscript divisible by `r`. -/
theorem numDivisibleParts_eq_zero_iff {r m : ℕ} {Λ : ColoredPartition id m} :
    numDivisibleParts r Λ = 0 ↔ ∀ p ∈ Λ.parts, ¬ IsBothDivisibleBy r p := by
  rw [numDivisibleParts_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Multiset.mem_toFinset]

/-- The number of distinct colored parts of `Λ` occurring with multiplicity at least `r`. -/
def numRepeatedParts (r : ℕ) {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) : ℕ :=
  (Λ.parts.toFinset.filter fun p ↦ r ≤ Λ.parts.count p).card
/-- Definitional unfolding of `numRepeatedParts`. -/
theorem numRepeatedParts_def (r : ℕ) {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) :
    numRepeatedParts r Λ = (Λ.parts.toFinset.filter fun p ↦ r ≤ Λ.parts.count p).card := rfl
@[simp] theorem numRepeatedParts_mk (r : ℕ) {α : ℕ → ℕ} {m : ℕ} (s : Multiset (ℕ × ℕ))
    (hpos : ∀ {p}, p ∈ s → 0 < p.1) (hcol : ∀ {p}, p ∈ s → p.2 < α p.1)
    (hsum : (s.map Prod.fst).sum = m) :
    numRepeatedParts r (ColoredPartition.mk s hpos hcol hsum) =
      (s.toFinset.filter fun p ↦ r ≤ s.count p).card := rfl
@[simp] theorem numRepeatedParts_empty (r : ℕ) (α : ℕ → ℕ) :
    numRepeatedParts r (empty α) = 0 := by
  simp [numRepeatedParts_def]
@[simp] theorem numRepeatedParts_cast (r : ℕ) {α : ℕ → ℕ} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (Λ : ColoredPartition α m₁) : numRepeatedParts r (Λ.cast h) = numRepeatedParts r Λ := rfl
/-- `numRepeatedParts r Λ` is at most `numDistinctParts Λ`. -/
theorem numRepeatedParts_le_numDistinctParts (r : ℕ) {α : ℕ → ℕ} {m : ℕ}
    (Λ : ColoredPartition α m) : numRepeatedParts r Λ ≤ numDistinctParts Λ :=
  Finset.card_filter_le _ _
/-- `numRepeatedParts r Λ` is at most `m`. -/
theorem numRepeatedParts_le (r : ℕ) {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) :
    numRepeatedParts r Λ ≤ m :=
  (numRepeatedParts_le_numDistinctParts r Λ).trans (numDistinctParts_le Λ)
/-- For `1 ≤ r`, `numRepeatedParts r Λ = 0` if and only if every colored part has multiplicity
strictly less than `r` in `Λ.parts`. -/
theorem numRepeatedParts_eq_zero_iff {r : ℕ} (hr : 1 ≤ r) {α : ℕ → ℕ} {m : ℕ}
    {Λ : ColoredPartition α m} : numRepeatedParts r Λ = 0 ↔ ∀ p, Λ.parts.count p < r := by
  rw [numRepeatedParts_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Multiset.mem_toFinset, not_le]
  refine ⟨fun h p ↦ ?_, fun h p _ ↦ h p⟩
  by_cases hp : p ∈ Λ.parts
  · exact h hp
  · rw [Multiset.count_eq_zero.mpr hp]; omega

/-- The number of distinct colored parts of `Λ` occurring with multiplicity strictly between `r`
and `2 * r` (`r < count p ∧ count p < 2 * r`). -/
def numMidMultiplicityParts (r : ℕ) {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) : ℕ :=
  (Λ.parts.toFinset.filter fun p ↦ r < Λ.parts.count p ∧ Λ.parts.count p < 2 * r).card
/-- Definitional unfolding of `numMidMultiplicityParts`. -/
theorem numMidMultiplicityParts_def (r : ℕ) {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) :
    numMidMultiplicityParts r Λ =
      (Λ.parts.toFinset.filter fun p ↦ r < Λ.parts.count p ∧ Λ.parts.count p < 2 * r).card := rfl
@[simp] theorem numMidMultiplicityParts_mk (r : ℕ) {α : ℕ → ℕ} {m : ℕ} (s : Multiset (ℕ × ℕ))
    (hpos : ∀ {p}, p ∈ s → 0 < p.1) (hcol : ∀ {p}, p ∈ s → p.2 < α p.1)
    (hsum : (s.map Prod.fst).sum = m) :
    numMidMultiplicityParts r (ColoredPartition.mk s hpos hcol hsum) =
      (s.toFinset.filter fun p ↦ r < s.count p ∧ s.count p < 2 * r).card := rfl
@[simp] theorem numMidMultiplicityParts_empty (r : ℕ) (α : ℕ → ℕ) :
    numMidMultiplicityParts r (empty α) = 0 := by
  simp [numMidMultiplicityParts_def]
@[simp] theorem numMidMultiplicityParts_cast (r : ℕ) {α : ℕ → ℕ} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (Λ : ColoredPartition α m₁) :
    numMidMultiplicityParts r (Λ.cast h) = numMidMultiplicityParts r Λ := rfl
/-- Every part with multiplicity strictly between `r` and `2 * r` has multiplicity at least `r`,
so `numMidMultiplicityParts r Λ ≤ numRepeatedParts r Λ`. -/
theorem numMidMultiplicityParts_le_numRepeatedParts (r : ℕ) {α : ℕ → ℕ} {m : ℕ}
    (Λ : ColoredPartition α m) : numMidMultiplicityParts r Λ ≤ numRepeatedParts r Λ := by
  rw [numMidMultiplicityParts_def, numRepeatedParts_def]
  exact Finset.card_le_card fun p hp ↦ by
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1.le⟩
/-- `numMidMultiplicityParts r Λ` is at most `numDistinctParts Λ`. -/
theorem numMidMultiplicityParts_le_numDistinctParts (r : ℕ) {α : ℕ → ℕ} {m : ℕ}
    (Λ : ColoredPartition α m) : numMidMultiplicityParts r Λ ≤ numDistinctParts Λ :=
  (numMidMultiplicityParts_le_numRepeatedParts r Λ).trans
    (numRepeatedParts_le_numDistinctParts r Λ)
/-- `numMidMultiplicityParts r Λ` is at most `m`. -/
theorem numMidMultiplicityParts_le (r : ℕ) {α : ℕ → ℕ} {m : ℕ} (Λ : ColoredPartition α m) :
    numMidMultiplicityParts r Λ ≤ m :=
  (numMidMultiplicityParts_le_numDistinctParts r Λ).trans (numDistinctParts_le Λ)
/-- If `numRepeatedParts r Λ = 0`, then `numMidMultiplicityParts r Λ = 0`. -/
theorem numMidMultiplicityParts_eq_zero_of_numRepeatedParts_eq_zero {r : ℕ} {α : ℕ → ℕ} {m : ℕ}
    {Λ : ColoredPartition α m} (h : numRepeatedParts r Λ = 0) :
    numMidMultiplicityParts r Λ = 0 := by
  have hle := numMidMultiplicityParts_le_numRepeatedParts r Λ; omega

end ColoredPartition

open ColoredPartition

/-! ### Filtered $n$-color partition families $\mathcal{O}_{j,r}(m)$ and $\mathcal{D}_{j,r}(m)$ -/

private lemma sum_card_filter_eq_range {α : Type*} (S : Finset α) (stat : α → ℕ) (m : ℕ)
    (hstat : ∀ x ∈ S, stat x ≤ m) :
    (∑ k ∈ Finset.range (m + 1), (S.filter fun x ↦ stat x = k).card) = S.card :=
  (Finset.card_eq_sum_card_fiberwise fun x hx ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hstat x hx))).symm

private lemma sum_mul_card_filter_eq_sum {α : Type*} (S : Finset α) (stat : α → ℕ) (m : ℕ)
    (hstat : ∀ x ∈ S, stat x ≤ m) :
    (∑ k ∈ Finset.range (m + 1), k * (S.filter fun x ↦ stat x = k).card) = ∑ x ∈ S, stat x := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := stat) (t := Finset.range (m + 1)) fun x hx ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hstat x hx))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc k * (S.filter fun x ↦ stat x = k).card
      = ∑ _x ∈ S.filter (fun x ↦ stat x = k), k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ x ∈ S.filter (fun x ↦ stat x = k), stat x :=
        Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2.symm

private lemma filter_eq_empty_of_gt {α : Type*} (S : Finset α) (stat : α → ℕ) {k m : ℕ}
    (hstat : ∀ x ∈ S, stat x ≤ m) (hk : m < k) :
    (S.filter fun x ↦ stat x = k) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro x hx heq
  have hle := hstat x hx; omega

/-- The finite set $\mathcal{O}_{j,r}(m)$ of $n$-color partitions of `m` having exactly `j`
distinct parts whose size and 1-based subscript are both divisible by `r`. -/
noncomputable def nColorDivisibleSet (j r m : ℕ) : Finset (ColoredPartition id m) :=
  Finset.univ.filter fun Λ ↦ numDivisibleParts r Λ = j
/-- Definitional unfolding of `nColorDivisibleSet`. -/
theorem nColorDivisibleSet_def (j r m : ℕ) :
    nColorDivisibleSet j r m = Finset.univ.filter fun Λ ↦ numDivisibleParts r Λ = j := rfl
@[simp, grind =] theorem mem_nColorDivisibleSet {j r m : ℕ} {Λ : ColoredPartition id m} :
    Λ ∈ nColorDivisibleSet j r m ↔ numDivisibleParts r Λ = j := by
  simp [nColorDivisibleSet_def]
/-- Distinct values of `j` give disjoint sets `nColorDivisibleSet j r m`. -/
theorem disjoint_nColorDivisibleSet {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) (r m : ℕ) :
    Disjoint (nColorDivisibleSet j₁ r m) (nColorDivisibleSet j₂ r m) := by
  rw [Finset.disjoint_left]
  intro Λ h₁ h₂
  exact hj ((mem_nColorDivisibleSet.mp h₁).symm.trans (mem_nColorDivisibleSet.mp h₂))
/-- The sets `nColorDivisibleSet j r m` for `0 ≤ j ≤ m` partition `ColoredPartition id m`. -/
theorem biUnion_nColorDivisibleSet_range (r m : ℕ) :
    (Finset.range (m + 1)).biUnion (fun j ↦ nColorDivisibleSet j r m) = Finset.univ := by
  ext Λ
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_nColorDivisibleSet, Finset.mem_univ,
    iff_true]
  exact ⟨numDivisibleParts r Λ, Nat.lt_succ_of_le (numDivisibleParts_le r Λ), rfl⟩
/-- Summing `|(nColorDivisibleSet j r m)|` over `0 ≤ j ≤ m` recovers the total number of $n$-color
partitions of `m`. -/
theorem sum_card_nColorDivisibleSet_range (r m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (nColorDivisibleSet j r m).card) =
      Fintype.card (ColoredPartition id m) := by
  rw [← Finset.card_univ]
  exact sum_card_filter_eq_range (Finset.univ : Finset (ColoredPartition id m))
    (fun Λ ↦ numDivisibleParts r Λ) m fun Λ _ ↦ numDivisibleParts_le r Λ
/-- When `m < j`, `nColorDivisibleSet j r m` is empty. -/
theorem nColorDivisibleSet_eq_empty_of_lt {j r m : ℕ} (hm : m < j) :
    nColorDivisibleSet j r m = ∅ :=
  filter_eq_empty_of_gt (Finset.univ : Finset (ColoredPartition id m))
    (fun Λ ↦ numDivisibleParts r Λ) (fun Λ _ ↦ numDivisibleParts_le r Λ) hm
/-- At `m = 0`, `|(nColorDivisibleSet j r 0)|` equals `1` if `j = 0` and `0` otherwise. -/
@[simp] theorem card_nColorDivisibleSet_zero_right (j r : ℕ) :
    (nColorDivisibleSet j r 0).card = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj
    have huniv : nColorDivisibleSet 0 r 0 = Finset.univ := by
      ext Λ
      simp only [mem_nColorDivisibleSet, Finset.mem_univ, iff_true]
      rw [Λ.eq_empty, ColoredPartition.numDivisibleParts_empty]
    rw [huniv, Finset.card_univ, Fintype.card_unique, ite_eq_left rfl]
  · rw [nColorDivisibleSet_eq_empty_of_lt (Nat.pos_of_ne_zero hj), Finset.card_empty,
      ite_eq_right hj]

/-- The finite set $\mathcal{D}_{j,r}(m)$ of $n$-color partitions of `m` having exactly `j`
distinct parts occurring at least `r` times. -/
noncomputable def nColorRepeatedSet (j r m : ℕ) : Finset (ColoredPartition id m) :=
  Finset.univ.filter fun Λ ↦ numRepeatedParts r Λ = j
/-- Definitional unfolding of `nColorRepeatedSet`. -/
theorem nColorRepeatedSet_def (j r m : ℕ) :
    nColorRepeatedSet j r m = Finset.univ.filter fun Λ ↦ numRepeatedParts r Λ = j := rfl
@[simp, grind =] theorem mem_nColorRepeatedSet {j r m : ℕ} {Λ : ColoredPartition id m} :
    Λ ∈ nColorRepeatedSet j r m ↔ numRepeatedParts r Λ = j := by
  simp [nColorRepeatedSet_def]
/-- Distinct values of `j` give disjoint sets `nColorRepeatedSet j r m`. -/
theorem disjoint_nColorRepeatedSet {j₁ j₂ : ℕ} (hj : j₁ ≠ j₂) (r m : ℕ) :
    Disjoint (nColorRepeatedSet j₁ r m) (nColorRepeatedSet j₂ r m) := by
  rw [Finset.disjoint_left]
  intro Λ h₁ h₂
  exact hj ((mem_nColorRepeatedSet.mp h₁).symm.trans (mem_nColorRepeatedSet.mp h₂))
/-- The sets `nColorRepeatedSet j r m` for `0 ≤ j ≤ m` partition `ColoredPartition id m`. -/
theorem biUnion_nColorRepeatedSet_range (r m : ℕ) :
    (Finset.range (m + 1)).biUnion (fun j ↦ nColorRepeatedSet j r m) = Finset.univ := by
  ext Λ
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_nColorRepeatedSet, Finset.mem_univ, iff_true]
  exact ⟨numRepeatedParts r Λ, Nat.lt_succ_of_le (numRepeatedParts_le r Λ), rfl⟩
/-- Summing `|(nColorRepeatedSet j r m)|` over `0 ≤ j ≤ m` recovers the total number of $n$-color
partitions of `m`. -/
theorem sum_card_nColorRepeatedSet_range (r m : ℕ) :
    (∑ j ∈ Finset.range (m + 1), (nColorRepeatedSet j r m).card) =
      Fintype.card (ColoredPartition id m) := by
  rw [← Finset.card_univ]
  exact sum_card_filter_eq_range (Finset.univ : Finset (ColoredPartition id m))
    (fun Λ ↦ numRepeatedParts r Λ) m fun Λ _ ↦ numRepeatedParts_le r Λ
/-- When `m < j`, `nColorRepeatedSet j r m` is empty. -/
theorem nColorRepeatedSet_eq_empty_of_lt {j r m : ℕ} (hm : m < j) :
    nColorRepeatedSet j r m = ∅ :=
  filter_eq_empty_of_gt (Finset.univ : Finset (ColoredPartition id m))
    (fun Λ ↦ numRepeatedParts r Λ) (fun Λ _ ↦ numRepeatedParts_le r Λ) hm
/-- At `m = 0`, `|(nColorRepeatedSet j r 0)|` equals `1` if `j = 0` and `0` otherwise. -/
@[simp] theorem card_nColorRepeatedSet_zero_right (j r : ℕ) :
    (nColorRepeatedSet j r 0).card = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · subst hj
    have huniv : nColorRepeatedSet 0 r 0 = Finset.univ := by
      ext Λ
      simp only [mem_nColorRepeatedSet, Finset.mem_univ, iff_true]
      rw [Λ.eq_empty, ColoredPartition.numRepeatedParts_empty]
    rw [huniv, Finset.card_univ, Fintype.card_unique, ite_eq_left rfl]
  · rw [nColorRepeatedSet_eq_empty_of_lt (Nat.pos_of_ne_zero hj), Finset.card_empty,
      ite_eq_right hj]

/-! ### Trivariate refined partition sets and mid-multiplicity totals -/

/-- The subset $\mathcal{O}_{j,r}(k, m)$ of partitions `Λ ∈ nColorDivisibleSet j r m` having
total part count `Λ.parts.card = k`. -/
noncomputable def nColorDivisibleByLength (j r k m : ℕ) : Finset (ColoredPartition id m) :=
  (nColorDivisibleSet j r m).filter fun Λ ↦ Λ.parts.card = k
/-- Definitional unfolding of `nColorDivisibleByLength`. -/
theorem nColorDivisibleByLength_def (j r k m : ℕ) :
    nColorDivisibleByLength j r k m =
      (nColorDivisibleSet j r m).filter fun Λ ↦ Λ.parts.card = k := rfl
@[simp, grind =] theorem mem_nColorDivisibleByLength {j r k m : ℕ} {Λ : ColoredPartition id m} :
    Λ ∈ nColorDivisibleByLength j r k m ↔ numDivisibleParts r Λ = j ∧ Λ.parts.card = k := by
  simp [nColorDivisibleByLength_def]
/-- `nColorDivisibleByLength j r k m` is a subset of `nColorDivisibleSet j r m`. -/
theorem nColorDivisibleByLength_subset (j r k m : ℕ) :
    nColorDivisibleByLength j r k m ⊆ nColorDivisibleSet j r m :=
  Finset.filter_subset _ _
/-- `nColorDivisibleByLength j r k m` is empty whenever `m < j`. -/
theorem nColorDivisibleByLength_eq_empty_of_lt_left {j r k m : ℕ} (hj : m < j) :
    nColorDivisibleByLength j r k m = ∅ := by
  rw [nColorDivisibleByLength_def, nColorDivisibleSet_eq_empty_of_lt hj, Finset.filter_empty]
/-- `nColorDivisibleByLength j r k m` is empty whenever `m < k`. -/
theorem nColorDivisibleByLength_eq_empty_of_lt_right {j r k m : ℕ} (hk : m < k) :
    nColorDivisibleByLength j r k m = ∅ :=
  filter_eq_empty_of_gt (nColorDivisibleSet j r m) (fun Λ ↦ Λ.parts.card)
    (fun Λ _ ↦ card_parts_le Λ) hk
/-- `nColorDivisibleByLength j r k m` is empty whenever `m < j ∨ m < k`. -/
theorem nColorDivisibleByLength_eq_empty_of_lt {j r k m : ℕ} (h : m < j ∨ m < k) :
    nColorDivisibleByLength j r k m = ∅ :=
  h.elim nColorDivisibleByLength_eq_empty_of_lt_left nColorDivisibleByLength_eq_empty_of_lt_right
/-- Fiberwise cardinality identity recovering `|(nColorDivisibleSet j r m)|` from
`nColorDivisibleByLength j r k m`. -/
theorem sum_card_nColorDivisibleByLength_eq (j r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (nColorDivisibleByLength j r k m).card) =
      (nColorDivisibleSet j r m).card :=
  sum_card_filter_eq_range (nColorDivisibleSet j r m) (fun Λ ↦ Λ.parts.card) m
    fun Λ _ ↦ card_parts_le Λ
/-- Weighted cardinality sum over `k` recovering the total number of parts across
`nColorDivisibleSet j r m`. -/
theorem sum_mul_card_nColorDivisibleByLength_eq (j r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), k * (nColorDivisibleByLength j r k m).card) =
      ∑ Λ ∈ nColorDivisibleSet j r m, Λ.parts.card :=
  sum_mul_card_filter_eq_sum (nColorDivisibleSet j r m) (fun Λ ↦ Λ.parts.card) m
    fun Λ _ ↦ card_parts_le Λ

/-- The subset $\mathcal{D}_{j,r}(k, m)$ of partitions `Λ ∈ nColorRepeatedSet j r m` having
total part count `Λ.parts.card = k`. -/
noncomputable def nColorRepeatedByLength (j r k m : ℕ) : Finset (ColoredPartition id m) :=
  (nColorRepeatedSet j r m).filter fun Λ ↦ Λ.parts.card = k
/-- Definitional unfolding of `nColorRepeatedByLength`. -/
theorem nColorRepeatedByLength_def (j r k m : ℕ) :
    nColorRepeatedByLength j r k m =
      (nColorRepeatedSet j r m).filter fun Λ ↦ Λ.parts.card = k := rfl
@[simp, grind =] theorem mem_nColorRepeatedByLength {j r k m : ℕ} {Λ : ColoredPartition id m} :
    Λ ∈ nColorRepeatedByLength j r k m ↔ numRepeatedParts r Λ = j ∧ Λ.parts.card = k := by
  simp [nColorRepeatedByLength_def]
/-- `nColorRepeatedByLength j r k m` is a subset of `nColorRepeatedSet j r m`. -/
theorem nColorRepeatedByLength_subset (j r k m : ℕ) :
    nColorRepeatedByLength j r k m ⊆ nColorRepeatedSet j r m :=
  Finset.filter_subset _ _
/-- `nColorRepeatedByLength j r k m` is empty whenever `m < j`. -/
theorem nColorRepeatedByLength_eq_empty_of_lt_left {j r k m : ℕ} (hj : m < j) :
    nColorRepeatedByLength j r k m = ∅ := by
  rw [nColorRepeatedByLength_def, nColorRepeatedSet_eq_empty_of_lt hj, Finset.filter_empty]
/-- `nColorRepeatedByLength j r k m` is empty whenever `m < k`. -/
theorem nColorRepeatedByLength_eq_empty_of_lt_right {j r k m : ℕ} (hk : m < k) :
    nColorRepeatedByLength j r k m = ∅ :=
  filter_eq_empty_of_gt (nColorRepeatedSet j r m) (fun Λ ↦ Λ.parts.card)
    (fun Λ _ ↦ card_parts_le Λ) hk
/-- `nColorRepeatedByLength j r k m` is empty whenever `m < j ∨ m < k`. -/
theorem nColorRepeatedByLength_eq_empty_of_lt {j r k m : ℕ} (h : m < j ∨ m < k) :
    nColorRepeatedByLength j r k m = ∅ :=
  h.elim nColorRepeatedByLength_eq_empty_of_lt_left nColorRepeatedByLength_eq_empty_of_lt_right
/-- Fiberwise cardinality identity recovering `|(nColorRepeatedSet j r m)|` from
`nColorRepeatedByLength j r k m`. -/
theorem sum_card_nColorRepeatedByLength_eq (j r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (nColorRepeatedByLength j r k m).card) =
      (nColorRepeatedSet j r m).card :=
  sum_card_filter_eq_range (nColorRepeatedSet j r m) (fun Λ ↦ Λ.parts.card) m
    fun Λ _ ↦ card_parts_le Λ
/-- Weighted cardinality sum over `k` recovering the total number of parts across
`nColorRepeatedSet j r m`. -/
theorem sum_mul_card_nColorRepeatedByLength_eq (j r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), k * (nColorRepeatedByLength j r k m).card) =
      ∑ Λ ∈ nColorRepeatedSet j r m, Λ.parts.card :=
  sum_mul_card_filter_eq_sum (nColorRepeatedSet j r m) (fun Λ ↦ Λ.parts.card) m
    fun Λ _ ↦ card_parts_le Λ

/-- The subset $\widetilde{\mathcal{O}}_{j,r}(k, m)$ of partitions `Λ ∈ nColorDivisibleSet j r m`
having distinct part count `numDistinctParts Λ = k`. -/
noncomputable def nColorDivisibleByDistinct (j r k m : ℕ) : Finset (ColoredPartition id m) :=
  (nColorDivisibleSet j r m).filter fun Λ ↦ numDistinctParts Λ = k
/-- Definitional unfolding of `nColorDivisibleByDistinct`. -/
theorem nColorDivisibleByDistinct_def (j r k m : ℕ) :
    nColorDivisibleByDistinct j r k m =
      (nColorDivisibleSet j r m).filter fun Λ ↦ numDistinctParts Λ = k := rfl
@[simp, grind =] theorem mem_nColorDivisibleByDistinct {j r k m : ℕ} {Λ : ColoredPartition id m} :
    Λ ∈ nColorDivisibleByDistinct j r k m ↔
      numDivisibleParts r Λ = j ∧ numDistinctParts Λ = k := by
  simp [nColorDivisibleByDistinct_def]
/-- `nColorDivisibleByDistinct j r k m` is a subset of `nColorDivisibleSet j r m`. -/
theorem nColorDivisibleByDistinct_subset (j r k m : ℕ) :
    nColorDivisibleByDistinct j r k m ⊆ nColorDivisibleSet j r m :=
  Finset.filter_subset _ _
/-- `nColorDivisibleByDistinct j r k m` is empty whenever `m < j`. -/
theorem nColorDivisibleByDistinct_eq_empty_of_lt_left {j r k m : ℕ} (hj : m < j) :
    nColorDivisibleByDistinct j r k m = ∅ := by
  rw [nColorDivisibleByDistinct_def, nColorDivisibleSet_eq_empty_of_lt hj, Finset.filter_empty]
/-- `nColorDivisibleByDistinct j r k m` is empty whenever `m < k`. -/
theorem nColorDivisibleByDistinct_eq_empty_of_lt_right {j r k m : ℕ} (hk : m < k) :
    nColorDivisibleByDistinct j r k m = ∅ :=
  filter_eq_empty_of_gt (nColorDivisibleSet j r m) numDistinctParts
    (fun Λ _ ↦ numDistinctParts_le Λ) hk
/-- `nColorDivisibleByDistinct j r k m` is empty whenever `m < j ∨ m < k`. -/
theorem nColorDivisibleByDistinct_eq_empty_of_lt {j r k m : ℕ} (h : m < j ∨ m < k) :
    nColorDivisibleByDistinct j r k m = ∅ :=
  h.elim nColorDivisibleByDistinct_eq_empty_of_lt_left
    nColorDivisibleByDistinct_eq_empty_of_lt_right
/-- Fiberwise cardinality identity recovering `|(nColorDivisibleSet j r m)|` from
`nColorDivisibleByDistinct j r k m`. -/
theorem sum_card_nColorDivisibleByDistinct_eq (j r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (nColorDivisibleByDistinct j r k m).card) =
      (nColorDivisibleSet j r m).card :=
  sum_card_filter_eq_range (nColorDivisibleSet j r m) numDistinctParts m
    fun Λ _ ↦ numDistinctParts_le Λ
/-- Weighted cardinality sum over `k` recovering the total number of distinct parts across
`nColorDivisibleSet j r m`. -/
theorem sum_mul_card_nColorDivisibleByDistinct_eq (j r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), k * (nColorDivisibleByDistinct j r k m).card) =
      ∑ Λ ∈ nColorDivisibleSet j r m, numDistinctParts Λ :=
  sum_mul_card_filter_eq_sum (nColorDivisibleSet j r m) numDistinctParts m
    fun Λ _ ↦ numDistinctParts_le Λ

/-- The subset $\widetilde{\mathcal{D}}_{j,r}(k, m)$ of partitions `Λ ∈ nColorRepeatedSet j r m`
having distinct part count `numDistinctParts Λ = k`. -/
noncomputable def nColorRepeatedByDistinct (j r k m : ℕ) : Finset (ColoredPartition id m) :=
  (nColorRepeatedSet j r m).filter fun Λ ↦ numDistinctParts Λ = k
/-- Definitional unfolding of `nColorRepeatedByDistinct`. -/
theorem nColorRepeatedByDistinct_def (j r k m : ℕ) :
    nColorRepeatedByDistinct j r k m =
      (nColorRepeatedSet j r m).filter fun Λ ↦ numDistinctParts Λ = k := rfl
@[simp, grind =] theorem mem_nColorRepeatedByDistinct {j r k m : ℕ} {Λ : ColoredPartition id m} :
    Λ ∈ nColorRepeatedByDistinct j r k m ↔
      numRepeatedParts r Λ = j ∧ numDistinctParts Λ = k := by
  simp [nColorRepeatedByDistinct_def]
/-- `nColorRepeatedByDistinct j r k m` is a subset of `nColorRepeatedSet j r m`. -/
theorem nColorRepeatedByDistinct_subset (j r k m : ℕ) :
    nColorRepeatedByDistinct j r k m ⊆ nColorRepeatedSet j r m :=
  Finset.filter_subset _ _
/-- `nColorRepeatedByDistinct j r k m` is empty whenever `m < j`. -/
theorem nColorRepeatedByDistinct_eq_empty_of_lt_left {j r k m : ℕ} (hj : m < j) :
    nColorRepeatedByDistinct j r k m = ∅ := by
  rw [nColorRepeatedByDistinct_def, nColorRepeatedSet_eq_empty_of_lt hj, Finset.filter_empty]
/-- `nColorRepeatedByDistinct j r k m` is empty whenever `m < k`. -/
theorem nColorRepeatedByDistinct_eq_empty_of_lt_right {j r k m : ℕ} (hk : m < k) :
    nColorRepeatedByDistinct j r k m = ∅ :=
  filter_eq_empty_of_gt (nColorRepeatedSet j r m) numDistinctParts
    (fun Λ _ ↦ numDistinctParts_le Λ) hk
/-- `nColorRepeatedByDistinct j r k m` is empty whenever `m < j ∨ m < k`. -/
theorem nColorRepeatedByDistinct_eq_empty_of_lt {j r k m : ℕ} (h : m < j ∨ m < k) :
    nColorRepeatedByDistinct j r k m = ∅ :=
  h.elim nColorRepeatedByDistinct_eq_empty_of_lt_left nColorRepeatedByDistinct_eq_empty_of_lt_right
/-- Fiberwise cardinality identity recovering `|(nColorRepeatedSet j r m)|` from
`nColorRepeatedByDistinct j r k m`. -/
theorem sum_card_nColorRepeatedByDistinct_eq (j r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (nColorRepeatedByDistinct j r k m).card) =
      (nColorRepeatedSet j r m).card :=
  sum_card_filter_eq_range (nColorRepeatedSet j r m) numDistinctParts m
    fun Λ _ ↦ numDistinctParts_le Λ
/-- Weighted cardinality sum over `k` recovering the total number of distinct parts across
`nColorRepeatedSet j r m`. -/
theorem sum_mul_card_nColorRepeatedByDistinct_eq (j r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), k * (nColorRepeatedByDistinct j r k m).card) =
      ∑ Λ ∈ nColorRepeatedSet j r m, numDistinctParts Λ :=
  sum_mul_card_filter_eq_sum (nColorRepeatedSet j r m) numDistinctParts m
    fun Λ _ ↦ numDistinctParts_le Λ

/-- The subset $\mathcal{T}_{j,r}(k, m)$ of partitions `Λ ∈ nColorRepeatedSet j r m` having
exactly `k` distinct parts with multiplicity strictly between `r` and `2 * r`. -/
noncomputable def nColorMidMultiplicityByCount (j r k m : ℕ) : Finset (ColoredPartition id m) :=
  (nColorRepeatedSet j r m).filter fun Λ ↦ numMidMultiplicityParts r Λ = k
/-- Definitional unfolding of `nColorMidMultiplicityByCount`. -/
theorem nColorMidMultiplicityByCount_def (j r k m : ℕ) :
    nColorMidMultiplicityByCount j r k m =
      (nColorRepeatedSet j r m).filter fun Λ ↦ numMidMultiplicityParts r Λ = k := rfl
@[simp, grind =] theorem mem_nColorMidMultiplicityByCount {j r k m : ℕ}
    {Λ : ColoredPartition id m} :
    Λ ∈ nColorMidMultiplicityByCount j r k m ↔
      numRepeatedParts r Λ = j ∧ numMidMultiplicityParts r Λ = k := by
  simp [nColorMidMultiplicityByCount_def]
/-- `nColorMidMultiplicityByCount j r k m` is a subset of `nColorRepeatedSet j r m`. -/
theorem nColorMidMultiplicityByCount_subset (j r k m : ℕ) :
    nColorMidMultiplicityByCount j r k m ⊆ nColorRepeatedSet j r m :=
  Finset.filter_subset _ _
/-- `nColorMidMultiplicityByCount j r k m` is empty whenever `m < j`. -/
theorem nColorMidMultiplicityByCount_eq_empty_of_lt_left {j r k m : ℕ} (hj : m < j) :
    nColorMidMultiplicityByCount j r k m = ∅ := by
  rw [nColorMidMultiplicityByCount_def, nColorRepeatedSet_eq_empty_of_lt hj, Finset.filter_empty]
/-- `nColorMidMultiplicityByCount j r k m` is empty whenever `m < k`. -/
theorem nColorMidMultiplicityByCount_eq_empty_of_lt_right {j r k m : ℕ} (hk : m < k) :
    nColorMidMultiplicityByCount j r k m = ∅ :=
  filter_eq_empty_of_gt (nColorRepeatedSet j r m) (numMidMultiplicityParts r)
    (fun Λ _ ↦ numMidMultiplicityParts_le r Λ) hk
/-- `nColorMidMultiplicityByCount j r k m` is empty whenever `m < j ∨ m < k`. -/
theorem nColorMidMultiplicityByCount_eq_empty_of_lt {j r k m : ℕ} (h : m < j ∨ m < k) :
    nColorMidMultiplicityByCount j r k m = ∅ :=
  h.elim nColorMidMultiplicityByCount_eq_empty_of_lt_left
    nColorMidMultiplicityByCount_eq_empty_of_lt_right
/-- `nColorMidMultiplicityByCount j r k m` is empty whenever `j < k`. -/
theorem nColorMidMultiplicityByCount_eq_empty_of_lt_count {j r k m : ℕ} (hjk : j < k) :
    nColorMidMultiplicityByCount j r k m = ∅ := by
  rw [nColorMidMultiplicityByCount_def, Finset.filter_eq_empty_iff]
  intro Λ hΛ heq
  have hle : numMidMultiplicityParts r Λ ≤ j :=
    (numMidMultiplicityParts_le_numRepeatedParts r Λ).trans (mem_nColorRepeatedSet.mp hΛ).le
  omega
/-- Fiberwise cardinality identity recovering `|(nColorRepeatedSet j r m)|` from
`nColorMidMultiplicityByCount j r k m`. -/
theorem sum_card_nColorMidMultiplicityByCount_eq (j r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), (nColorMidMultiplicityByCount j r k m).card) =
      (nColorRepeatedSet j r m).card :=
  sum_card_filter_eq_range (nColorRepeatedSet j r m) (numMidMultiplicityParts r) m
    fun Λ _ ↦ numMidMultiplicityParts_le r Λ
/-- Weighted cardinality sum over `k` recovering the sum of `numMidMultiplicityParts r Λ` across
`nColorRepeatedSet j r m`. -/
theorem sum_mul_card_nColorMidMultiplicityByCount_eq_sum (j r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), k * (nColorMidMultiplicityByCount j r k m).card) =
      ∑ Λ ∈ nColorRepeatedSet j r m, numMidMultiplicityParts r Λ :=
  sum_mul_card_filter_eq_sum (nColorRepeatedSet j r m) (numMidMultiplicityParts r) m
    fun Λ _ ↦ numMidMultiplicityParts_le r Λ

/-- The total number $T_{j,r}(m)$ of distinct parts with multiplicity strictly between `r` and
`2 * r` summed across all partitions in `nColorRepeatedSet j r m`. -/
noncomputable def nColorMidMultiplicityTotal (j r m : ℕ) : ℕ :=
  ∑ Λ ∈ nColorRepeatedSet j r m, numMidMultiplicityParts r Λ
/-- Definitional unfolding of `nColorMidMultiplicityTotal`. -/
theorem nColorMidMultiplicityTotal_def (j r m : ℕ) :
    nColorMidMultiplicityTotal j r m =
      ∑ Λ ∈ nColorRepeatedSet j r m, numMidMultiplicityParts r Λ := rfl
@[simp] theorem nColorMidMultiplicityTotal_zero_left (r m : ℕ) :
    nColorMidMultiplicityTotal 0 r m = 0 := by
  rw [nColorMidMultiplicityTotal_def]
  exact Finset.sum_eq_zero fun Λ hΛ ↦
    numMidMultiplicityParts_eq_zero_of_numRepeatedParts_eq_zero (mem_nColorRepeatedSet.mp hΛ)
@[simp] theorem nColorMidMultiplicityTotal_zero_right (j r : ℕ) :
    nColorMidMultiplicityTotal j r 0 = 0 := by
  rw [nColorMidMultiplicityTotal_def]
  exact Finset.sum_eq_zero fun Λ _ ↦ Nat.eq_zero_of_le_zero (numMidMultiplicityParts_le r Λ)
/-- When `m < j`, `nColorMidMultiplicityTotal j r m = 0`. -/
theorem nColorMidMultiplicityTotal_eq_zero_of_lt {j r m : ℕ} (hm : m < j) :
    nColorMidMultiplicityTotal j r m = 0 := by
  rw [nColorMidMultiplicityTotal_def, nColorRepeatedSet_eq_empty_of_lt hm, Finset.sum_empty]
/-- Weighted cardinality identity `∑_{k=0}^m k |\mathcal{T}_{j,r}(k, m)| = T_{j,r}(m)`. -/
theorem sum_mul_card_nColorMidMultiplicityByCount_eq (j r m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), k * (nColorMidMultiplicityByCount j r k m).card) =
      nColorMidMultiplicityTotal j r m :=
  sum_mul_card_nColorMidMultiplicityByCount_eq_sum j r m
/-- At `j = 1`, `|\mathcal{T}_{1,r}(1, m)| = T_{1,r}(m)`: every partition in $\mathcal{D}_{1,r}(m)$
has at most one repeated part of multiplicity $\ge r$, hence either $0$ or $1$ parts of
multiplicity strictly between $r$ and $2r$. -/
theorem card_nColorMidMultiplicityByCount_one_eq (r m : ℕ) :
    (nColorMidMultiplicityByCount 1 r 1 m).card = nColorMidMultiplicityTotal 1 r m := by
  rw [nColorMidMultiplicityTotal_def, nColorMidMultiplicityByCount_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun Λ hΛ ↦ ?_
  have hle : numMidMultiplicityParts r Λ ≤ 1 :=
    (numMidMultiplicityParts_le_numRepeatedParts r Λ).trans (mem_nColorRepeatedSet.mp hΛ).le
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · simp [h0]
  · simp [h1]

/-! ### Enumerative bridges to plane partitions, OEIS A000219, and $m = 3$ enumeration -/

/-- **Equinumerosity with plane partitions**: the number of $n$-color partitions of `m` equals the
number of plane partitions of volume `m`. -/
theorem card_nColorPartition_eq_natCard_planePartition (m : ℕ) :
    Fintype.card (ColoredPartition id m) = Nat.card {π : PlanePartition // π.volume = m} := by
  rw [card_coloredPartition, weightedPartitionCount_id]

/-- Real unit-interval summability of the $n$-color partition generating series
$\sum_{m=0}^\infty p_{nc}(m) q^m$ for $|q| < 1$. -/
theorem summable_real_card_nColorPartition_mul_pow {q : ℝ} (hq : |q| < 1) :
    Summable (fun m : ℕ ↦ (Fintype.card (ColoredPartition id m) : ℝ) * q ^ m) := by
  simpa only [card_coloredPartition] using
    summable_real_weightedPartitionCount_mul_pow hasPolyWeightGrowth_id hq

/-- Unconditional convergence (`Multipliable`) of the real Euler--MacMahon product
$\prod_{m=0}^\infty ((1 - q^{m+1})^{m+1})^{-1}$ for $|q| < 1$. -/
theorem multipliable_real_nColorPartition_eulerFactor {q : ℝ} (hq : |q| < 1) :
    Multipliable (fun m : ℕ ↦ ((1 - q ^ (m + 1)) ^ (m + 1))⁻¹) :=
  multipliable_real_inv_one_sub_pow (α := id) hasPolyWeightGrowth_id hq

/-- **Real analytic generating-function identity for $n$-color partitions**: for $|q| < 1$,
$$\sum_{m=0}^\infty p_{nc}(m)\, q^m = \prod_{m=0}^\infty \frac{1}{(1 - q^{m+1})^{m+1}}.$$ -/
theorem tsum_real_card_nColorPartition_eq_tprod {q : ℝ} (hq : |q| < 1) :
    (∑' m : ℕ, (Fintype.card (ColoredPartition id m) : ℝ) * q ^ m) =
      ∏' m : ℕ, ((1 - q ^ (m + 1)) ^ (m + 1))⁻¹ := by
  simpa only [card_coloredPartition, id_eq] using
    tsum_real_weightedPartitionCount_eq_tprod hasPolyWeightGrowth_id hq

/-- **OEIS A000219 initial counts**: for `m = 0, 1, 2, 3, 4, 5, 6`, the number of $n$-color
partitions `Fintype.card (ColoredPartition id m)` equals `1, 1, 3, 6, 13, 24, 48`. -/
theorem nColorPartition_initial_counts :
    Fintype.card (ColoredPartition id 0) = 1 ∧
      Fintype.card (ColoredPartition id 1) = 1 ∧
      Fintype.card (ColoredPartition id 2) = 3 ∧
      Fintype.card (ColoredPartition id 3) = 6 ∧
      Fintype.card (ColoredPartition id 4) = 13 ∧
      Fintype.card (ColoredPartition id 5) = 24 ∧
      Fintype.card (ColoredPartition id 6) = 48 := by
  simp only [card_coloredPartition, ← weightedPartitionCompute_eq]
  decide

/-- The $n$-color partition $(1_1, 1_1, 1_1)$ of `3`. -/
def nColorPartThree111 : ColoredPartition id 3 where
  parts := {(1, 0), (1, 0), (1, 0)}
  parts_pos := by decide
  parts_color := by decide
  parts_sum := by decide
/-- The $n$-color partition $(2_1, 1_1)$ of `3`. -/
def nColorPartThree2111 : ColoredPartition id 3 where
  parts := {(2, 0), (1, 0)}
  parts_pos := by decide
  parts_color := by decide
  parts_sum := by decide
/-- The $n$-color partition $(2_2, 1_1)$ of `3`. -/
def nColorPartThree2211 : ColoredPartition id 3 where
  parts := {(2, 1), (1, 0)}
  parts_pos := by decide
  parts_color := by decide
  parts_sum := by decide
/-- The $n$-color partition $(3_1)$ of `3`. -/
def nColorPartThree31 : ColoredPartition id 3 where
  parts := {(3, 0)}
  parts_pos := by decide
  parts_color := by decide
  parts_sum := by decide
/-- The $n$-color partition $(3_2)$ of `3`. -/
def nColorPartThree32 : ColoredPartition id 3 where
  parts := {(3, 1)}
  parts_pos := by decide
  parts_color := by decide
  parts_sum := by decide
/-- The $n$-color partition $(3_3)$ of `3`. -/
def nColorPartThree33 : ColoredPartition id 3 where
  parts := {(3, 2)}
  parts_pos := by decide
  parts_color := by decide
  parts_sum := by decide

@[simp] theorem nColorPartThree111_parts :
    nColorPartThree111.parts = {(1, 0), (1, 0), (1, 0)} := rfl
@[simp] theorem nColorPartThree2111_parts :
    nColorPartThree2111.parts = {(2, 0), (1, 0)} := rfl
@[simp] theorem nColorPartThree2211_parts :
    nColorPartThree2211.parts = {(2, 1), (1, 0)} := rfl
@[simp] theorem nColorPartThree31_parts : nColorPartThree31.parts = {(3, 0)} := rfl
@[simp] theorem nColorPartThree32_parts : nColorPartThree32.parts = {(3, 1)} := rfl
@[simp] theorem nColorPartThree33_parts : nColorPartThree33.parts = {(3, 2)} := rfl

/-- Explicit enumeration of `ColoredPartition id 3`: the six $n$-color partitions
$(1_1, 1_1, 1_1)$, $(2_1, 1_1)$, $(2_2, 1_1)$, $(3_1)$, $(3_2)$, $(3_3)$ are pairwise distinct and
exhaust `Finset.univ : Finset (ColoredPartition id 3)`. -/
theorem nColorPartitions_three_enumeration :
    ({nColorPartThree111, nColorPartThree2111, nColorPartThree2211,
        nColorPartThree31, nColorPartThree32, nColorPartThree33} :
        Finset (ColoredPartition id 3)).card = 6 ∧
      ({nColorPartThree111, nColorPartThree2111, nColorPartThree2211,
          nColorPartThree31, nColorPartThree32, nColorPartThree33} :
          Finset (ColoredPartition id 3)) = Finset.univ := by
  let S : Finset (ColoredPartition id 3) :=
    {nColorPartThree111, nColorPartThree2111, nColorPartThree2211,
      nColorPartThree31, nColorPartThree32, nColorPartThree33}
  have hcard : S.card = 6 := by decide
  refine ⟨hcard, Finset.eq_of_subset_of_card_le (Finset.subset_univ S) ?_⟩
  rw [Finset.card_univ, nColorPartition_initial_counts.2.2.2.1, hcard]

/-- Benchmark check on `m = 3, r = 2` separating joint size-and-subscript divisibility from
size-only divisibility and from multiplicity: `(2_1, 1_1)` has `numDivisibleParts 2 = 0`, whereas
`(2_2, 1_1)` has `numDivisibleParts 2 = 1` and `numRepeatedParts 2 = 0`, while `(1_1, 1_1, 1_1)`
has `numDivisibleParts 2 = 0`, `numRepeatedParts 2 = 1`, and `numMidMultiplicityParts 2 = 1`. -/
theorem nColorPartThree_benchmark_stats :
    numDivisibleParts 2 nColorPartThree2111 = 0 ∧
      numDivisibleParts 2 nColorPartThree2211 = 1 ∧
      numRepeatedParts 2 nColorPartThree2211 = 0 ∧
      numDivisibleParts 2 nColorPartThree111 = 0 ∧
      numRepeatedParts 2 nColorPartThree111 = 1 ∧
      numMidMultiplicityParts 2 nColorPartThree111 = 1 := by
  simp only [ColoredPartition.numDivisibleParts_def, ColoredPartition.numRepeatedParts_def,
    ColoredPartition.numMidMultiplicityParts_def, nColorPartThree2111_parts,
    nColorPartThree2211_parts, nColorPartThree111_parts]
  decide

end Papers.arxiv_2607_27753
