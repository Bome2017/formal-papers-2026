module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18818.Covering

import Mathlib.Tactic.FinCases

/-!
# Explicit 13-Runner Counterexample over $\mathbb{F}_2$ and Refutation of the Unrestricted Threshold

Over a finite field $F$ of cardinality $q$, the standard family of all monic polynomials in $F[T]$
of degree at most $k$ has size $Q_k(q) = 1 + q + \dots + q^k$ and loneliness at most $q^{-(k+1)}$.
The unrestricted projective-threshold conjecture of Chow and Rimanić asserts that every family
$\mathcal{F} \subset F[T] \setminus \{0\}$ of size $|\mathcal{F}| < Q_k(q)$ satisfies
$\delta(\mathcal{F}) \ge q^{-k}$, equivalently $C_k(q) = Q_k(q)$ for every $k \ge 1$ and prime
power $q$.

This module formalizes under standard Lean axioms:

1. **Unrestricted projective-threshold statement and covering-size characterization**:
   `UnrestrictedProjectiveThreshold`, `coveringMinCard_eq_projectiveThreshold_iff`, and
   `unrestrictedProjectiveThreshold_iff_minCoveringSize`.
2. **Explicit 13-polynomial monic family $\mathcal{F}_* \subset \mathbb{F}_2[T]$**:
   `counterexampleFamily`, its cardinality `13`, monicity, degree bound `≤ 4`, nonvanishing, and
   exclusion of $T^4$.
3. **Partial-circulant covering certificate and multiplicity distribution on $\mathbb{F}_2^7$**:
   `biUnion_circulantKernel_counterexampleFamily`, `one_le_coveringMultNat_counterexampleFamily`,
   `card_coveringMultNat_counterexampleFamily_eq`, and `sum_coveringMultNat_counterexampleFamily`
   via a fast bit-level decidable mirror on `Fin 128`.
4. **Exact loneliness $\delta(\mathcal{F}_*) = 2^{-4}$ and refutation of the unrestricted
   conjecture**: `minPolyDist_counterexampleFamily_single_four`, `loneliness_counterexampleFamily`,
   `exists_thirteen_monic_counterexample`, `minCoveringSize_three_two_le`,
   `minCoveringSize_three_two_bounds`, and `not_unrestrictedProjectiveThreshold`.

## Main declarations

- `Papers.arxiv_2608_18818.UnrestrictedProjectiveThreshold`,
  `Papers.arxiv_2608_18818.coveringMinCard_eq_projectiveThreshold_iff`,
  `Papers.arxiv_2608_18818.unrestrictedProjectiveThreshold_iff_minCoveringSize`
- `Papers.arxiv_2608_18818.counterexampleFamily`,
  `Papers.arxiv_2608_18818.card_counterexampleFamily`,
  `Papers.arxiv_2608_18818.monic_of_mem_counterexampleFamily`,
  `Papers.arxiv_2608_18818.natDegree_le_four_of_mem_counterexampleFamily`,
  `Papers.arxiv_2608_18818.ne_zero_of_mem_counterexampleFamily`,
  `Papers.arxiv_2608_18818.X_pow_four_notMem_counterexampleFamily`
- `Papers.arxiv_2608_18818.biUnion_circulantKernel_counterexampleFamily`,
  `Papers.arxiv_2608_18818.one_le_coveringMultNat_counterexampleFamily`,
  `Papers.arxiv_2608_18818.card_coveringMultNat_counterexampleFamily_eq`,
  `Papers.arxiv_2608_18818.sum_coveringMultNat_counterexampleFamily`
- `Papers.arxiv_2608_18818.minPolyDist_counterexampleFamily_single_four`,
  `Papers.arxiv_2608_18818.loneliness_counterexampleFamily`,
  `Papers.arxiv_2608_18818.exists_thirteen_monic_counterexample`,
  `Papers.arxiv_2608_18818.minCoveringSize_three_two_le`,
  `Papers.arxiv_2608_18818.minCoveringSize_three_two_bounds`,
  `Papers.arxiv_2608_18818.not_unrestrictedProjectiveThreshold`

## Source correspondence

In `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`:

- Section 1.2 (, , lines 250–272):
  `UnrestrictedProjectiveThreshold`, `coveringMinCard_eq_projectiveThreshold_iff`,
  `unrestrictedProjectiveThreshold_iff_minCoveringSize`.
- Section 1.3 (, lines 284–293), Section 3
  (, lines 688–695, 738–752), and Section 8.3 (lines 1860–1869):
  `counterexampleFamily`, `card_counterexampleFamily`, `monic_of_mem_counterexampleFamily`,
  `natDegree_le_four_of_mem_counterexampleFamily`, `X_pow_four_notMem_counterexampleFamily`,
  `minPolyDist_counterexampleFamily_single_four`, `loneliness_counterexampleFamily`,
  `exists_thirteen_monic_counterexample`, `minCoveringSize_three_two_le`,
  `minCoveringSize_three_two_bounds`, `not_unrestrictedProjectiveThreshold`.
- Section 3 (, , lines 697–736):
  `biUnion_circulantKernel_counterexampleFamily`, `one_le_coveringMultNat_counterexampleFamily`,
  `card_coveringMultNat_counterexampleFamily_eq`, `sum_coveringMultNat_counterexampleFamily`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_18818

open scoped Papers.arxiv_2608_18818

/-! ### Unrestricted Chow–Rimanić statement and covering-size equivalence -/

/-- The unrestricted all-$q$, all-$k$ projective-threshold assertion for function-field lonely
runners: for every finite field $F$, every $k \ge 1$, and every finite family
$\mathcal{F} \subset F[T] \setminus \{0\}$ with $|\mathcal{F}| < Q_k(|F|)$, one has
$\delta(\mathcal{F}) \ge |F|^{-k}$. -/
def UnrestrictedProjectiveThreshold : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 1 ≤ k →
    ∀ cF : Finset F[X], (∀ f ∈ cF, f ≠ 0) →
      cF.card < projectiveThreshold k (Fintype.card F) →
      (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ loneliness F cF

lemma unrestrictedProjectiveThreshold_def :
    UnrestrictedProjectiveThreshold =
      ∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 1 ≤ k →
        ∀ cF : Finset F[X], (∀ f ∈ cF, f ≠ 0) →
          cF.card < projectiveThreshold k (Fintype.card F) →
          (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ loneliness F cF := by
  rfl

theorem unrestrictedProjectiveThreshold_iff :
    UnrestrictedProjectiveThreshold ↔
      ∀ (F : Type) [Field F] [Fintype F] (k : ℕ), 1 ≤ k →
        ∀ cF : Finset F[X], (∀ f ∈ cF, f ≠ 0) →
          cF.card < projectiveThreshold k (Fintype.card F) →
          (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ loneliness F cF :=
  Iff.rfl

/-- Over a fixed finite field $F$ and $k \ge 1$, every nonzero family of cardinality strictly
below $Q_k(|F|)$ has loneliness at least $|F|^{-k}$ if and only if $C_k(F) = Q_k(|F|)$. -/
theorem coveringMinCard_eq_projectiveThreshold_iff (F : Type*) [Field F] [Fintype F] {k : ℕ}
    (hk : 1 ≤ k) :
    (∀ cF : Finset F[X], (∀ f ∈ cF, f ≠ 0) →
      cF.card < projectiveThreshold k (Fintype.card F) →
      (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ loneliness F cF) ↔
      coveringMinCard F k = projectiveThreshold k (Fintype.card F) := by
  refine ⟨fun h ↦ le_antisymm (coveringMinCard_bounds F hk).2 ?_, fun heq cF hne hlt ↦ ?_⟩
  · by_contra! hlt
    obtain ⟨cF, hne, hlon, hcard⟩ := exists_finset_loneliness_lt_and_card_eq_coveringMinCard F k
    exact not_le_of_gt hlon (h cF hne (hcard.trans_lt hlt))
  · by_contra! hlon
    have hle : coveringMinCard F k ≤ cF.card := coveringMinCard_le_of_loneliness_lt hne hlon
    omega

/-- Equivalence between `UnrestrictedProjectiveThreshold` and the covering-minimum identity
$C_k(q) = Q_k(q)$ across all integers $k \ge 1$ and prime powers $q$. -/
theorem unrestrictedProjectiveThreshold_iff_minCoveringSize :
    UnrestrictedProjectiveThreshold ↔
      ∀ (k q : ℕ), 1 ≤ k → IsPrimePow q → minCoveringSize k q = projectiveThreshold k q := by
  rw [unrestrictedProjectiveThreshold_iff]
  refine ⟨fun h k q hk hq ↦ ?_, fun h F _ _ k hk ↦ ?_⟩
  · let p := hq.choose
    let r := hq.choose_spec.choose
    obtain ⟨hp, hr, hpow⟩ := hq.choose_spec.choose_spec
    have _ : Fact p.Prime := ⟨hp.nat_prime⟩
    let _ : Fintype (GaloisField p r) := Fintype.ofFinite (GaloisField p r)
    have hcard : Fintype.card (GaloisField p r) = q := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p r hr.ne', hpow]
    have hK := (coveringMinCard_eq_projectiveThreshold_iff (GaloisField p r) hk).mp
      (h (GaloisField p r) k hk)
    rwa [coveringMinCard_eq_minCoveringSize, hcard] at hK
  · rw [coveringMinCard_eq_projectiveThreshold_iff F hk, coveringMinCard_eq_minCoveringSize]
    exact h k (Fintype.card F) hk (FiniteField.isPrimePow_card F)

/-! ### Explicit 13-polynomial family $\mathcal{F}_* \subset \mathbb{F}_2[T]$ -/

/-- Explicit 13-element family $\mathcal{F}_* \subset \mathbb{F}_2[T]$ of monic polynomials of
degree at most $4$ whose partial-circulant kernels cover $\mathbb{F}_2^7$. -/
noncomputable def counterexampleFamily : Finset (ZMod 2)[X] := by
  classical exact
    {1, Polynomial.X ^ 2 + Polynomial.X, Polynomial.X ^ 2 + Polynomial.X + 1, Polynomial.X ^ 3,
     Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1, Polynomial.X ^ 3 + Polynomial.X + 1,
     Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1,
     Polynomial.X ^ 4 + Polynomial.X ^ 2, Polynomial.X ^ 4 + Polynomial.X,
     Polynomial.X ^ 4 + Polynomial.X ^ 3 + 1, Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1,
     Polynomial.X ^ 4 + Polynomial.X + 1,
     Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1}

lemma counterexampleFamily_def :
    counterexampleFamily = by
      classical exact
        {1, Polynomial.X ^ 2 + Polynomial.X, Polynomial.X ^ 2 + Polynomial.X + 1,
         Polynomial.X ^ 3, Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1,
         Polynomial.X ^ 3 + Polynomial.X + 1,
         Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1,
         Polynomial.X ^ 4 + Polynomial.X ^ 2, Polynomial.X ^ 4 + Polynomial.X,
         Polynomial.X ^ 4 + Polynomial.X ^ 3 + 1, Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1,
         Polynomial.X ^ 4 + Polynomial.X + 1,
         Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1} := by
  rfl

/-- Explicit membership characterization for `counterexampleFamily`. -/
theorem mem_counterexampleFamily_iff {f : (ZMod 2)[X]} :
    f ∈ counterexampleFamily ↔
      f = 1 ∨ f = Polynomial.X ^ 2 + Polynomial.X ∨ f = Polynomial.X ^ 2 + Polynomial.X + 1 ∨
      f = Polynomial.X ^ 3 ∨ f = Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 ∨
      f = Polynomial.X ^ 3 + Polynomial.X + 1 ∨
      f = Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 ∨
      f = Polynomial.X ^ 4 + Polynomial.X ^ 2 ∨ f = Polynomial.X ^ 4 + Polynomial.X ∨
      f = Polynomial.X ^ 4 + Polynomial.X ^ 3 + 1 ∨
      f = Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 ∨ f = Polynomial.X ^ 4 + Polynomial.X + 1 ∨
      f = Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
  classical
  rw [counterexampleFamily_def]
  simp only [Finset.mem_insert, Finset.mem_singleton]

private noncomputable def cePoly : Fin 13 → (ZMod 2)[X]
  | 0 => 1
  | 1 => Polynomial.X ^ 2 + Polynomial.X
  | 2 => Polynomial.X ^ 2 + Polynomial.X + 1
  | 3 => Polynomial.X ^ 3
  | 4 => Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1
  | 5 => Polynomial.X ^ 3 + Polynomial.X + 1
  | 6 => Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  | 7 => Polynomial.X ^ 4 + Polynomial.X ^ 2
  | 8 => Polynomial.X ^ 4 + Polynomial.X
  | 9 => Polynomial.X ^ 4 + Polynomial.X ^ 3 + 1
  | 10 => Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1
  | 11 => Polynomial.X ^ 4 + Polynomial.X + 1
  | 12 => Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1

private def ceBit (idx i : ℕ) : Bool :=
  match idx, i with
  | 0, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 3 => true
  | 4, 0 | 4, 2 | 4, 3 | 5, 0 | 5, 1 | 5, 3 | 6, 0 | 6, 1 | 6, 2 | 6, 3 => true
  | 7, 2 | 7, 4 | 8, 1 | 8, 4 | 9, 0 | 9, 3 | 9, 4 => true
  | 10, 0 | 10, 2 | 10, 4 | 11, 0 | 11, 1 | 11, 4 => true
  | 12, 0 | 12, 1 | 12, 2 | 12, 3 | 12, 4 => true
  | _, _ => false

private def bitToZMod (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma bitToZMod_injective : Function.Injective bitToZMod := by
  intro a b; cases a <;> cases b <;> decide

private lemma bitToZMod_and (a b : Bool) :
    bitToZMod (a && b) = bitToZMod a * bitToZMod b := by
  cases a <;> cases b <;> rfl

private lemma bitToZMod_bne (a b : Bool) :
    bitToZMod (bne a b) = bitToZMod a + bitToZMod b := by
  cases a <;> cases b <;> decide

private lemma bitToZMod_eq_zero_iff (b : Bool) : bitToZMod b = 0 ↔ b = false := by
  cases b <;> decide

private lemma coeff_cePoly_fin (idx : Fin 13) (j : Fin 5) :
    (cePoly idx).coeff j = bitToZMod (ceBit idx.1 j.1) := by
  fin_cases idx <;> fin_cases j <;>
    simp [cePoly, ceBit, bitToZMod, Polynomial.coeff_one, Polynomial.coeff_X,
      Polynomial.coeff_X_pow]

private lemma ceBit_vec_eq_iff :
    ∀ a ∈ Finset.range 13, ∀ b ∈ Finset.range 13,
      (∀ j ∈ Finset.range 5, ceBit a j = ceBit b j) → a = b := by decide

private lemma cePoly_injective : Function.Injective cePoly := by
  intro a b hab
  ext
  refine ceBit_vec_eq_iff a.1 (Finset.mem_range.mpr a.2) b.1 (Finset.mem_range.mpr b.2) ?_
  intro j hj
  apply bitToZMod_injective
  have hj' : j < 5 := Finset.mem_range.mp hj
  rw [← coeff_cePoly_fin a ⟨j, hj'⟩, ← coeff_cePoly_fin b ⟨j, hj'⟩, hab]

private lemma counterexampleFamily_eq_map :
    counterexampleFamily = Finset.univ.map ⟨cePoly, cePoly_injective⟩ := by
  ext f
  rw [mem_counterexampleFamily_iff, Finset.mem_map]
  simp only [Finset.mem_univ, Function.Embedding.coeFn_mk, true_and, Fin.exists_fin_succ,
    IsEmpty.exists_iff, or_false]
  dsimp only [cePoly, Fin.val_zero, Fin.val_succ]
  tauto

/-- `counterexampleFamily` contains exactly $13$ polynomials. -/
@[simp, grind =] theorem card_counterexampleFamily : counterexampleFamily.card = 13 := by
  rw [counterexampleFamily_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private def ceDegNat : ℕ → ℕ
  | 0 => 0
  | 1 | 2 => 2
  | 3 | 4 | 5 | 6 => 3
  | _ => 4

private lemma ceDegNat_lt_five : ∀ idx ∈ Finset.range 13, ceDegNat idx < 5 := by decide

private lemma ceBit_ceDegNat : ∀ idx ∈ Finset.range 13, ceBit idx (ceDegNat idx) = true := by
  decide

private lemma ceBit_eq_false_of_ceDegNat_lt :
    ∀ idx ∈ Finset.range 13, ∀ j ∈ Finset.range 5, ceDegNat idx < j → ceBit idx j = false := by
  decide

private lemma coeff_cePoly_of_gt_four (idx : Fin 13) {n : ℕ} (hn : 4 < n) :
    (cePoly idx).coeff n = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : 1 ≠ n := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  fin_cases idx <;>
    simp [cePoly, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      h0, h1, h2, h3, h4]

private lemma natDegree_cePoly_le_ceDegNat (idx : Fin 13) :
    (cePoly idx).natDegree ≤ ceDegNat idx.1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  by_cases hn5 : n < 5
  · have hc := coeff_cePoly_fin idx ⟨n, hn5⟩
    have hf := ceBit_eq_false_of_ceDegNat_lt idx.1 (Finset.mem_range.mpr idx.2) n
      (Finset.mem_range.mpr hn5) hn
    simpa [hf, bitToZMod] using hc
  · exact coeff_cePoly_of_gt_four idx (by omega)

private lemma monic_and_natDegree_cePoly (idx : Fin 13) :
    (cePoly idx).Monic ∧ (cePoly idx).natDegree = ceDegNat idx.1 := by
  have hlt5 : ceDegNat idx.1 < 5 := ceDegNat_lt_five idx.1 (Finset.mem_range.mpr idx.2)
  have hc : (cePoly idx).coeff (ceDegNat idx.1) = 1 := by
    have h := coeff_cePoly_fin idx ⟨ceDegNat idx.1, hlt5⟩
    have hb := ceBit_ceDegNat idx.1 (Finset.mem_range.mpr idx.2)
    simpa [hb, bitToZMod] using h
  have hd : (cePoly idx).natDegree = ceDegNat idx.1 :=
    le_antisymm (natDegree_cePoly_le_ceDegNat idx)
      (Polynomial.le_natDegree_of_ne_zero (hc.symm ▸ one_ne_zero))
  exact ⟨by rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hd, hc], hd⟩

/-- Every polynomial in `counterexampleFamily` is monic. -/
theorem monic_of_mem_counterexampleFamily : ∀ f ∈ counterexampleFamily, f.Monic := by
  intro f hf
  rw [counterexampleFamily_eq_map, Finset.mem_map] at hf
  obtain ⟨idx, -, rfl⟩ := hf
  exact (monic_and_natDegree_cePoly idx).1

/-- Every polynomial in `counterexampleFamily` has degree at most $4$. -/
theorem natDegree_le_four_of_mem_counterexampleFamily :
    ∀ f ∈ counterexampleFamily, f.natDegree ≤ 4 := by
  intro f hf
  rw [counterexampleFamily_eq_map, Finset.mem_map] at hf
  obtain ⟨idx, -, rfl⟩ := hf
  dsimp only [Function.Embedding.coeFn_mk]
  have hlt := ceDegNat_lt_five idx.1 (Finset.mem_range.mpr idx.2)
  rw [(monic_and_natDegree_cePoly idx).2]
  omega

/-- Every polynomial in `counterexampleFamily` is nonzero. -/
theorem ne_zero_of_mem_counterexampleFamily : ∀ f ∈ counterexampleFamily, f ≠ 0 :=
  fun f hf ↦ (monic_of_mem_counterexampleFamily f hf).ne_zero

/-- The monomial $T^4$ does not belong to `counterexampleFamily`. -/
theorem X_pow_four_notMem_counterexampleFamily :
    (Polynomial.X ^ 4 : (ZMod 2)[X]) ∉ counterexampleFamily := by
  intro hmem
  rw [counterexampleFamily_eq_map, Finset.mem_map] at hmem
  obtain ⟨idx, -, hEq⟩ := hmem
  dsimp only [Function.Embedding.coeFn_mk] at hEq
  have hbits : ∀ j ∈ Finset.range 5, ceBit idx.1 j = decide (j = 4) := fun j hj ↦ by
    apply bitToZMod_injective
    have hj' : j < 5 := Finset.mem_range.mp hj
    rw [← coeff_cePoly_fin idx ⟨j, hj'⟩, hEq, Polynomial.coeff_X_pow]
    cases h4 : decide (j = 4) <;> simp_all [bitToZMod]
  have hnot :
      ¬ ∃ i ∈ Finset.range 13, ∀ j ∈ Finset.range 5, ceBit i j = decide (j = 4) := by
    decide
  exact hnot ⟨idx.1, Finset.mem_range.mpr idx.2, hbits⟩

/-! ### Computable bit-level mirror and covering multiplicity distribution on $\mathbb{F}_2^7$ -/

private lemma coveringMultNat_eq_card_filter {F : Type*} [Field F] (D k : ℕ) (cF : Finset F[X])
    (x : Polynomial.degreeLT F (D + k))
    [DecidablePred fun f : F[X] ↦ x ∈ circulantKernel F D k f] :
    coveringMultNat F D k cF x = (cF.filter fun f ↦ x ∈ circulantKernel F D k f).card := by
  apply Nat.cast_injective (R := ℝ)
  rw [← coveringMult_def, coveringMult_eq_sum_indicator, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hx : x ∈ circulantKernel F D k f <;> simp [Set.indicator, hx]

private def vecOfMask (mask : Fin 128) (i : Fin 7) : ZMod 2 :=
  bitToZMod (mask.1.testBit i.1)

private lemma vecOfMask_injective : Function.Injective vecOfMask := by
  intro a b hab
  ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · exact bitToZMod_injective (congrFun hab ⟨i, hi⟩)
  · have hpow : (128 : ℕ) ≤ 2 ^ i :=
      calc (128 : ℕ) = 2 ^ 7 := rfl
        _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.testBit_lt_two_pow (a.2.trans_le hpow), Nat.testBit_lt_two_pow (b.2.trans_le hpow)]

private noncomputable def vecOfMaskEquiv : Fin 128 ≃ (Fin 7 → ZMod 2) :=
  Equiv.ofBijective vecOfMask <|
    (Fintype.bijective_iff_injective_and_card vecOfMask).mpr
      ⟨vecOfMask_injective, by
        rw [Fintype.card_fin, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
        decide⟩

private noncomputable def degLTSevenEquiv : Fin 128 ≃ Polynomial.degreeLT (ZMod 2) 7 :=
  vecOfMaskEquiv.trans (Polynomial.degreeLTEquiv (ZMod 2) 7).symm.toEquiv

private lemma coeff_degLTSevenEquiv (mask : Fin 128) {j : ℕ} (hj : j < 7) :
    (degLTSevenEquiv mask).1.coeff j = bitToZMod (mask.1.testBit j) := by
  change Polynomial.degreeLTEquiv (ZMod 2) 7 (degLTSevenEquiv mask) ⟨j, hj⟩ = _
  simp [degLTSevenEquiv, vecOfMaskEquiv, vecOfMask]

private def fastDot (idx n s : ℕ) : Bool :=
  bne (bne (bne (bne (ceBit idx 0 && n.testBit (0 + s))
                     (ceBit idx 1 && n.testBit (1 + s)))
                (ceBit idx 2 && n.testBit (2 + s)))
           (ceBit idx 3 && n.testBit (3 + s)))
      (ceBit idx 4 && n.testBit (4 + s))

private def fastInKernel (idx n : ℕ) : Bool :=
  !fastDot idx n 0 && !fastDot idx n 1 && !fastDot idx n 2

private def fastMult (n : ℕ) : ℕ :=
  ((Finset.range 13).filter fun idx ↦ fastInKernel idx n = true).card

private lemma mem_circulantKernel_degLTSevenEquiv_iff (idx : Fin 13) (mask : Fin 128) :
    degLTSevenEquiv mask ∈ circulantKernel (ZMod 2) 4 3 (cePoly idx) ↔
      fastInKernel idx.1 mask.1 = true := by
  have hdeg : (cePoly idx).natDegree ≤ 4 :=
    natDegree_le_four_of_mem_counterexampleFamily (cePoly idx) <| by
      rw [counterexampleFamily_eq_map, Finset.mem_map]
      exact ⟨idx, Finset.mem_univ idx, rfl⟩
  rw [mem_circulantKernel_iff (ZMod 2) hdeg]
  have hsum : ∀ s : Fin 3,
      (∑ i ∈ Finset.range 5,
        (cePoly idx).coeff i * (degLTSevenEquiv mask).1.coeff (i + s)) =
      bitToZMod (fastDot idx.1 mask.1 s.1) := fun s ↦ by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, coeff_cePoly_fin idx ⟨0, by decide⟩,
      coeff_cePoly_fin idx ⟨1, by decide⟩, coeff_cePoly_fin idx ⟨2, by decide⟩,
      coeff_cePoly_fin idx ⟨3, by decide⟩, coeff_cePoly_fin idx ⟨4, by decide⟩,
      coeff_degLTSevenEquiv mask (by omega), coeff_degLTSevenEquiv mask (by omega),
      coeff_degLTSevenEquiv mask (by omega), coeff_degLTSevenEquiv mask (by omega),
      coeff_degLTSevenEquiv mask (by omega)]
    simp only [← bitToZMod_and, ← bitToZMod_bne, fastDot]
  simp only [hsum, bitToZMod_eq_zero_iff, Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    Fin.val_zero, Fin.val_succ, fastInKernel, Bool.and_eq_true, Bool.not_eq_true']
  tauto

private lemma coveringMultNat_degLTSevenEquiv (mask : Fin 128) :
    coveringMultNat (ZMod 2) 4 3 counterexampleFamily (degLTSevenEquiv mask) =
      fastMult mask.1 := by
  classical
  rw [coveringMultNat_eq_card_filter, counterexampleFamily_eq_map, Finset.filter_map,
    Finset.card_map]
  refine Finset.card_bij (fun (idx : Fin 13) _ ↦ idx.1) ?_
    (fun _ _ _ _ hab ↦ Fin.ext hab) ?_
  · intro idx hidx; rw [Finset.mem_filter] at hidx ⊢
    exact ⟨Finset.mem_range.mpr idx.2,
      (mem_circulantKernel_degLTSevenEquiv_iff idx mask).mp hidx.2⟩
  · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_circulantKernel_degLTSevenEquiv_iff ⟨i, hi.1⟩ mask).mpr hi.2⟩, rfl⟩

private def expectedMultCount (m : ℕ) : ℕ :=
  if m = 1 then 83 else if m = 2 then 26 else if m = 3 then 15
  else if m = 4 then 2 else if m = 7 then 1 else if m = 13 then 1 else 0

private lemma card_filter_fastMult_range14 :
    ∀ m ∈ Finset.range 14,
      ((Finset.range 128).filter fun n ↦ fastMult n = m).card = expectedMultCount m := by decide

private lemma one_le_fastMult {n : ℕ} (hn : n ∈ Finset.range 128) : 1 ≤ fastMult n := by
  have h0 := card_filter_fastMult_range14 0 (by decide)
  change ((Finset.range 128).filter fun k ↦ fastMult k = 0).card = 0 at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  exact Nat.one_le_iff_ne_zero.mpr (h0 hn)

private lemma fastMult_le_thirteen (n : ℕ) : fastMult n ≤ 13 :=
  (Finset.card_filter_le (Finset.range 13) _).trans_eq (Finset.card_range 13)

/-- Every vector in $V_7 = \mathbb{F}_2[T]_{< 7}$ is covered by at least one partial-circulant
kernel in `counterexampleFamily`. -/
theorem one_le_coveringMultNat_counterexampleFamily :
    ∀ x : Polynomial.degreeLT (ZMod 2) 7,
      1 ≤ coveringMultNat (ZMod 2) 4 3 counterexampleFamily x := fun x ↦ by
  rw [← degLTSevenEquiv.apply_symm_apply x, coveringMultNat_degLTSevenEquiv]
  exact one_le_fastMult (Finset.mem_range.mpr (degLTSevenEquiv.symm x).2)

/-- The thirteen partial-circulant kernels associated with `counterexampleFamily` cover
$V_7 = \mathbb{F}_2[T]_{< 7}$. -/
theorem biUnion_circulantKernel_counterexampleFamily :
    (⋃ f ∈ counterexampleFamily,
      (circulantKernel (ZMod 2) 4 3 f : Set (Polynomial.degreeLT (ZMod 2) 7))) = Set.univ := by
  rw [Set.eq_univ_iff_forall]; intro x
  have h1 : (1 : ℝ) ≤ coveringMult (ZMod 2) 4 3 counterexampleFamily x := by
    rw [coveringMult_def]; exact_mod_cast one_le_coveringMultNat_counterexampleFamily x
  obtain ⟨f, hf, hx⟩ := (one_le_coveringMult_iff (ZMod 2)).mp h1
  exact Set.mem_biUnion hf hx

/-- Exact covering-multiplicity distribution of `counterexampleFamily` across the $128$ vectors of
$V_7 = \mathbb{F}_2[T]_{< 7}$: counts $(83, 26, 15, 2, 1, 1)$ at multiplicities
$(1, 2, 3, 4, 7, 13)$ and $0$ elsewhere. -/
theorem card_coveringMultNat_counterexampleFamily_eq (m : ℕ) :
    (Finset.univ.filter
        (fun x : Polynomial.degreeLT (ZMod 2) 7 ↦
          coveringMultNat (ZMod 2) 4 3 counterexampleFamily x = m)).card =
      if m = 1 then 83 else if m = 2 then 26 else if m = 3 then 15
      else if m = 4 then 2 else if m = 7 then 1 else if m = 13 then 1 else 0 := by
  have hbij :
      (Finset.univ.filter
          (fun x : Polynomial.degreeLT (ZMod 2) 7 ↦
            coveringMultNat (ZMod 2) 4 3 counterexampleFamily x = m)).card =
        ((Finset.range 128).filter (fun n ↦ fastMult n = m)).card := by
    symm
    refine Finset.card_bij
      (fun n hn ↦ degLTSevenEquiv ⟨n, Finset.mem_range.mp (Finset.mem_of_mem_filter n hn)⟩)
      ?_ (fun _ _ _ _ hab ↦ congrArg Fin.val (degLTSevenEquiv.injective hab)) ?_
    · intro n hn; rw [Finset.mem_filter] at hn ⊢
      exact ⟨Finset.mem_univ _,
        (coveringMultNat_degLTSevenEquiv ⟨n, Finset.mem_range.mp hn.1⟩).trans hn.2⟩
    · intro x hx; rw [Finset.mem_filter] at hx
      let mask := degLTSevenEquiv.symm x
      refine ⟨mask.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr mask.2, ?_⟩, by simp [mask]⟩
      rw [← coveringMultNat_degLTSevenEquiv mask]; simpa [mask] using hx.2
  rw [hbij]
  by_cases hm : m < 14
  · exact card_filter_fastMult_range14 m (Finset.mem_range.mpr hm)
  · have hemp : (Finset.range 128).filter (fun n ↦ fastMult n = m) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro n _ _; have := fastMult_le_thirteen n; omega
    rw [hemp, Finset.card_empty]; split_ifs <;> omega

/-- Total kernel-vector incidence sum $\sum_{x \in V_7} \Phi_{\mathbb{N}}(x) = 208 = 13 \cdot 2^4$
for `counterexampleFamily`. -/
theorem sum_coveringMultNat_counterexampleFamily :
    ∑ x : Polynomial.degreeLT (ZMod 2) 7,
      coveringMultNat (ZMod 2) 4 3 counterexampleFamily x = 208 := by
  have hexp := expect_coveringMult (ZMod 2) (D := 4) (k := 3)
    ne_zero_of_mem_counterexampleFamily natDegree_le_four_of_mem_counterexampleFamily
  rw [card_degreeLT, ZMod.card 2, card_counterexampleFamily] at hexp
  simp_rw [coveringMult_def] at hexp; rw [← Nat.cast_sum] at hexp
  have hreal :
      ((∑ x : Polynomial.degreeLT (ZMod 2) 7,
          coveringMultNat (ZMod 2) 4 3 counterexampleFamily x : ℕ) : ℝ) = ((208 : ℕ) : ℝ) := by
    push_cast at hexp ⊢; norm_num at hexp ⊢; linarith
  exact Nat.cast_injective hreal

/-! ### Exact loneliness $\delta(\mathcal{F}_*) = 2^{-4}$ and refutation of the threshold -/

private lemma coeff_single_four_mul_polyToLaurent (f : (ZMod 2)[X]) (n : ℤ) :
    (HahnSeries.single (4 : ℤ) (1 : ZMod 2) * polyToLaurent (ZMod 2) f).coeff n =
      if n ≤ 4 then f.coeff (4 - n).toNat else 0 := by
  rw [mul_comm, HahnSeries.coeff_mul_single, mul_one, coeff_polyToLaurent]
  by_cases hn : n ≤ 4
  · rw [ite_eq_left (by omega), ite_eq_left hn]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right hn]

private lemma zpow_neg_four_le_polyDist_single_four_mul {f : (ZMod 2)[X]}
    (hf : f ∈ counterexampleFamily) :
    (2 : ℝ) ^ (-4 : ℤ) ≤
      polyDist (ZMod 2) (HahnSeries.single (4 : ℤ) (1 : ZMod 2) * polyToLaurent (ZMod 2) f) := by
  have hmon : f.Monic := monic_of_mem_counterexampleFamily f hf
  have hdeg : f.natDegree ≤ 4 := natDegree_le_four_of_mem_counterexampleFamily f hf
  have hneX4 : f ≠ Polynomial.X ^ 4 :=
    ne_of_mem_of_not_mem hf X_pow_four_notMem_counterexampleFamily
  have hex : ∃ j < 4, f.coeff j ≠ 0 := by
    rcases lt_or_eq_of_le hdeg with hlt | heq
    · exact ⟨f.natDegree, hlt, by
        rw [← Polynomial.leadingCoeff, hmon.leadingCoeff]; exact one_ne_zero⟩
    · by_contra! hall; apply hneX4; ext j; rw [Polynomial.coeff_X_pow]
      rcases lt_trichotomy j 4 with hjlt | rfl | hjgt
      · rw [ite_eq_right (by omega)]; exact hall j hjlt
      · rw [ite_eq_left rfl, ← heq, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
      · rw [ite_eq_right (by omega)]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (heq.trans_lt hjgt)
  obtain ⟨j, hj4, hcj⟩ := hex
  by_contra! hlt
  have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast ZMod.card 2
  rw [← hcard2] at hlt
  have htail := (polyDist_lt_zpow_neg_iff_infTailCoords_eq_zero (ZMod 2)
    (HahnSeries.single (4 : ℤ) (1 : ZMod 2) * polyToLaurent (ZMod 2) f) 4).mp hlt
  let idx : Fin 4 := ⟨3 - j, by omega⟩
  have h0 := congrFun htail idx
  rw [LaurentSeries.infTailCoords_apply, Pi.zero_apply, coeff_single_four_mul_polyToLaurent,
    ite_eq_left (by dsimp [idx]; omega), show (4 - ((idx : ℤ) + 1)).toNat = j by dsimp [idx]; omega]
    at h0
  exact hcj h0

/-- At $\alpha = T^{-4} \in \mathbb{T}$, `counterexampleFamily` achieves exact minimum polynomial
distance $\min_{f \in \mathcal{F}_*} \|T^{-4} f\| = 2^{-4}$. -/
theorem minPolyDist_counterexampleFamily_single_four :
    minPolyDist (ZMod 2) counterexampleFamily (HahnSeries.single (4 : ℤ) (1 : ZMod 2)) =
      (2 : ℝ) ^ (-4 : ℤ) := by
  have h1mem : (1 : (ZMod 2)[X]) ∈ counterexampleFamily :=
    mem_counterexampleFamily_iff.mpr (Or.inl rfl)
  refine le_antisymm ((minPolyDist_le_of_mem (ZMod 2) h1mem _).trans_eq ?_) ?_
  · have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast ZMod.card 2
    rw [map_one (polyToLaurent (ZMod 2)), mul_one,
      polyDist_eq_infNorm_of_mem_torus (ZMod 2) (single_mem_torus (ZMod 2) (by omega) 1),
      hcard2, LaurentSeries.infNorm_single 2 (one_ne_zero : (1 : ZMod 2) ≠ 0)]
  · rw [le_minPolyDist_iff (ZMod 2) (by norm_num)]
    exact fun f hf ↦ zpow_neg_four_le_polyDist_single_four_mul hf

/-- Exact loneliness $\delta(\mathcal{F}_*) = 2^{-4}$ of the 13-element monic family
`counterexampleFamily` over $\mathbb{F}_2$. -/
theorem loneliness_counterexampleFamily :
    loneliness (ZMod 2) counterexampleFamily = (2 : ℝ) ^ (-4 : ℤ) := by
  have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast ZMod.card 2
  refine le_antisymm ?_ ?_
  · have hlt : loneliness (ZMod 2) counterexampleFamily <
        (Fintype.card (ZMod 2) : ℝ) ^ (-(3 : ℤ)) :=
      (loneliness_lt_iff_biUnion_circulantKernel_eq_univ (ZMod 2)
        natDegree_le_four_of_mem_counterexampleFamily).mpr
        biUnion_circulantKernel_counterexampleFamily
    simpa [hcard2] using (loneliness_lt_zpow_neg_iff_le (ZMod 2) counterexampleFamily 3).mp hlt
  · rw [← minPolyDist_counterexampleFamily_single_four]
    exact minPolyDist_le_loneliness (ZMod 2) counterexampleFamily
      (single_mem_torus (ZMod 2) (by omega) 1)

/-- Existence of a 13-element family of monic polynomials in $\mathbb{F}_2[T]$ with exact
loneliness $2^{-4}$. -/
theorem exists_thirteen_monic_counterexample :
    ∃ cF : Finset (ZMod 2)[X],
      cF.card = 13 ∧ (∀ f ∈ cF, f.Monic) ∧ loneliness (ZMod 2) cF = (2 : ℝ) ^ (-4 : ℤ) :=
  ⟨counterexampleFamily, card_counterexampleFamily, monic_of_mem_counterexampleFamily,
    loneliness_counterexampleFamily⟩

/-- Upper bound $C_3(2) \le 13 < 15 = Q_3(2)$ for $k = 3$ and $q = 2$. -/
theorem minCoveringSize_three_two_le :
    coveringMinCard (ZMod 2) 3 ≤ 13 ∧ minCoveringSize 3 2 ≤ 13 ∧
      (13 : ℕ) < 15 ∧ projectiveThreshold 3 2 = 15 := by
  have hcard2 : (Fintype.card (ZMod 2) : ℝ) = 2 := by exact_mod_cast ZMod.card 2
  have hlt : loneliness (ZMod 2) counterexampleFamily <
      (Fintype.card (ZMod 2) : ℝ) ^ (-(3 : ℤ)) := by
    rw [loneliness_counterexampleFamily, hcard2]; norm_num
  have hcov : coveringMinCard (ZMod 2) 3 ≤ 13 :=
    card_counterexampleFamily ▸
      coveringMinCard_le_of_loneliness_lt ne_zero_of_mem_counterexampleFamily hlt
  have hmin : minCoveringSize 3 2 ≤ 13 := by
    have heq := coveringMinCard_eq_minCoveringSize (ZMod 2) 3
    rw [ZMod.card 2] at heq; exact heq ▸ hcov
  have hproj : projectiveThreshold 3 2 = 15 := by
    rw [projectiveThreshold_succ, projectiveThreshold_succ, projectiveThreshold_succ,
      projectiveThreshold_zero]; decide
  exact ⟨hcov, hmin, by omega, hproj⟩

/-- Known exact-value enclosure $9 \le C_3(2) \le 13$ for the exceptional small case $(k, q) =
(3, 2)$ highlighted in the open problem on $C_3(2)$. -/
theorem minCoveringSize_three_two_bounds :
    9 ≤ minCoveringSize 3 2 ∧ minCoveringSize 3 2 ≤ 13 := by
  have hlow := (minCoveringSize_bounds (by decide : 1 ≤ 3) Nat.prime_two.isPrimePow).1
  exact ⟨by omega, minCoveringSize_three_two_le.2.1⟩

/-- Refutation of the unrestricted all-$q$, all-$k$ Chow–Rimanić projective-threshold conjecture.
-/
theorem not_unrestrictedProjectiveThreshold : ¬ UnrestrictedProjectiveThreshold := fun h ↦ by
  have h32 := (unrestrictedProjectiveThreshold_iff_minCoveringSize.mp h) 3 2 (by omega)
    Nat.prime_two.isPrimePow
  obtain ⟨-, hle, hlt, hproj⟩ := minCoveringSize_three_two_le
  omega

end Papers.arxiv_2608_18818
