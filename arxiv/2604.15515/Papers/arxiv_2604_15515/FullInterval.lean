module

/- Source paper attribution (adapted work):
   Creator: Nikola Veselinov.
   Title: "Extremal densities for forbidden configurations in S-smooth numbers",
   arXiv:2604.15515 (v1, https://arxiv.org/abs/2604.15515v1).
   Copyright © 2026 Nikola Veselinov.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties (see Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original author is implied. -/

public import Mathlib.Data.Nat.Totient
public import Papers.arxiv_2604_15515.ReciprocalTail
public import Papers.arxiv_2604_15515.SimplexCounting

import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Full-Interval Extremal Problem, Component Decomposition, Density Constant, and Nested Bounds

This module formalizes the full-interval extremal problem $G_S(N)$, the multiplicative component
decomposition (Proposition 4.1), the full-interval asymptotic density constant $\alpha_S$
(Corollary 1.2), and the nested computable bounds $L_{S,N}, U_{S,N}$ with exact width
$U_{S,N} - L_{S,N} = c_S T_S(d^{(S)}_N)$ (Corollary 1.3) from Sections 1 and 4 of Nikola Veselinov,
*"Extremal densities for forbidden configurations in $S$-smooth numbers"* (`arXiv:2604.15515v1`).
All results are proved under standard Lean axioms.

## Main declarations

- `extremalFullInterval`, `extremalFullInterval_def`, `extremalFullInterval_zero`,
  `le_extremalFullInterval`, `exists_isConfigFree_card_eq_extremalFullInterval`: the full-interval
  extremal count $G_S(N)$ on $[1, N]$
- `primeProd`, `primeProd_def`, `primeProd_pos`, `primeFactors_primeProd`: the prime product
  $P_S = \prod_{p \in S} p$
- `coprimeDensity`, `coprimeDensity_def`, `coprimeDensity_pos`,
  `coprimeDensity_mul_smoothReciprocalProd`, `coprimeDensity_eq_totient_div`: the coprime density
  $c_S = \varphi(P_S)/P_S = \prod_{p \in S} (1 - 1/p)$
- `extremalSmoothDiff`, `extremalSmoothDiff_def`, `extremalSmoothDiff_zero`,
  `extremalSmoothSeq_mono_step`, `extremalSmoothSeq_step_le_add_one`,
  `extremalSmoothDiff_mem_zero_one`, `extremalSmoothDiff_le_one`, `sum_extremalSmoothDiff`:
  first differences $\Delta f_S(k) = f_S(k) - f_S(k-1) \in \{0, 1\}$
- `densityConst`, `densityConst_def`, `summable_extremalSmoothDiff_div_smoothSeq`,
  `densityLowerBound`, `densityLowerBound_def`, `densityUpperBound`, `densityUpperBound_def`:
  the asymptotic density constant $\alpha_S$ and computable bounds $L_{S,N}, U_{S,N}$
- `extremalFullInterval_eq_sum_coprime`: Proposition 4.1 (`prop:component-decomposition`)
- `extremalFullInterval_isBigO`, `exists_densityConst_extremalFullInterval_isBigO`: Corollary 1.2
  (`cor:intro-full-density`)
- `densityLowerBound_le_densityConst`, `densityConst_le_densityUpperBound`,
  `densityLowerBound_mono_step`, `densityUpperBound_anti_step`, `densityBounds_nested`,
  `densityUpperBound_sub_lowerBound`, `densityUpperBound_sub_lowerBound_eq_reciprocalTail`:
  Corollary 1.3 (`cor:intro-bounds`) and exact width $U_{S,N} - L_{S,N} = c_S T_S(d^{(S)}_N)$

## Source correspondence

Corresponds to `main.tex` (`arXiv:2604.15515v1`, Sections 1 and 4):
- Section 1 ($G_S(N)$, $P_S$, $c_S$): `extremalFullInterval`, `primeProd`, `coprimeDensity`,
  `coprimeDensity_eq_totient_div`
- Corollary 1.2: `extremalSmoothDiff`, `densityConst`,
  `extremalFullInterval_isBigO`, `exists_densityConst_extremalFullInterval_isBigO`
- Corollary 1.3: `densityLowerBound`, `densityUpperBound`,
  `densityLowerBound_le_densityConst`, `densityConst_le_densityUpperBound`,
  `densityLowerBound_mono_step`, `densityUpperBound_anti_step`, `densityBounds_nested`,
  `densityUpperBound_sub_lowerBound`, `densityUpperBound_sub_lowerBound_eq_reciprocalTail`
- Proposition 4.1: `extremalFullInterval_eq_sum_coprime`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15515

/-! ### Full-Interval Extremal Function, Prime Product, and Coprime Density -/

section BasicDefs

/-- The full-interval extremal function $G_S(N)$: the maximum cardinality of an
$S$-configuration-free subset of `[1, N]`. -/
def extremalFullInterval (S : Finset ℕ) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).powerset.filter (IsConfigFree S)).sup Finset.card

/-- Explicit definition of `extremalFullInterval`. -/
theorem extremalFullInterval_def (S : Finset ℕ) (N : ℕ) :
    extremalFullInterval S N =
      ((Finset.Icc 1 N).powerset.filter (IsConfigFree S)).sup Finset.card := by rfl

/-- At `N = 0`, `extremalFullInterval S 0 = 0`. -/
@[simp, grind =]
theorem extremalFullInterval_zero (S : Finset ℕ) : extremalFullInterval S 0 = 0 := by
  rw [extremalFullInterval_def, Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.powerset_empty]
  simp

/-- Any $S$-configuration-free subset of `Finset.Icc 1 N` has cardinality at most
`extremalFullInterval S N`. -/
theorem le_extremalFullInterval {S : Finset ℕ} {N : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N) (hA_free : IsConfigFree S A) :
    A.card ≤ extremalFullInterval S N := by
  rw [extremalFullInterval_def]
  exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hA_free⟩)

/-- There exists an $S$-configuration-free subset of `Finset.Icc 1 N` achieving cardinality
`extremalFullInterval S N`. -/
theorem exists_isConfigFree_card_eq_extremalFullInterval (S : Finset ℕ) (N : ℕ) :
    ∃ A ⊆ Finset.Icc 1 N, IsConfigFree S A ∧ A.card = extremalFullInterval S N := by
  have hne : ((Finset.Icc 1 N).powerset.filter (IsConfigFree S)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, isConfigFree_empty S⟩⟩
  obtain ⟨A, hA_mem, hA_eq⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hA_mem
  exact ⟨A, hA_mem.1, hA_mem.2, hA_eq.symm⟩

/-- The product $P_S = \prod_{p \in S} p$ of all primes in `S`. -/
def primeProd (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

/-- Explicit definition of `primeProd`. -/
theorem primeProd_def (S : Finset ℕ) : primeProd S = ∏ p ∈ S, p := by rfl

/-- For any finite set `S` of primes, `primeProd S` is strictly positive. -/
theorem primeProd_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < primeProd S :=
  Finset.prod_pos fun p hp ↦ (hS p hp).pos

/-- For any finite set `S` of primes, the prime factors of `primeProd S` are precisely `S`. -/
theorem primeFactors_primeProd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (primeProd S).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp [primeProd_def]
  | @insert p S' hpS' ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    rw [primeProd_def, Finset.prod_insert hpS', ← primeProd_def,
      Nat.primeFactors_mul hp.ne_zero (primeProd_pos hS').ne', hp.primeFactors, ih hS',
      Finset.singleton_union]

/-- The coprime density $c_S = \prod_{p \in S} (1 - 1/p)$. -/
noncomputable def coprimeDensity (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)

/-- Explicit definition of `coprimeDensity`. -/
theorem coprimeDensity_def (S : Finset ℕ) :
    coprimeDensity S = ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by rfl

/-- For any finite set `S` of primes, `coprimeDensity S` is strictly positive. -/
theorem coprimeDensity_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 < coprimeDensity S := by
  rw [coprimeDensity_def]
  exact Finset.prod_pos fun p hp ↦ sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast (hS p hp).one_lt))

/-- The coprime density and $S$-smooth reciprocal Euler product are reciprocals:
$c_S \prod_{p \in S} (1 - 1/p)^{-1} = 1$. -/
theorem coprimeDensity_mul_smoothReciprocalProd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    coprimeDensity S * smoothReciprocalProd S = 1 := by
  rw [coprimeDensity_def, smoothReciprocalProd_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun p hp ↦ mul_inv_cancel₀ (sub_pos.mpr ?_).ne'
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (hS p hp).one_lt)

private lemma totient_primeProd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (primeProd S) = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp [primeProd_def]
  | @insert p S' hpS' ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S')
    have hS' : ∀ q ∈ S', q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (primeProd S') := hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hpS' (primeFactors_primeProd hS' ▸
        Nat.mem_primeFactors.mpr ⟨hp, hdvd, (primeProd_pos hS').ne'⟩)
    rw [primeProd_def, Finset.prod_insert hpS', ← primeProd_def, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hS', Finset.prod_insert hpS']

/-- Euler totient formula for the coprime density: $c_S = \varphi(P_S) / P_S$. -/
theorem coprimeDensity_eq_totient_div {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    coprimeDensity S = (Nat.totient (primeProd S) : ℝ) / (primeProd S : ℝ) := by
  rw [totient_primeProd hS, primeProd_def, coprimeDensity_def, Nat.cast_prod, Nat.cast_prod,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).pos
  rw [Nat.cast_sub (hS p hp).one_le, Nat.cast_one, sub_div, div_self hp_pos.ne', one_div]

end BasicDefs

/-! ### First Differences, Density Constant, and Computable Bounds -/

section DensityDefs

/-- The first difference $\Delta f_S(k) = f_S(k) - f_S(k - 1)$ for $k \ge 1$, with
$\Delta f_S(0) = 0$. -/
noncomputable def extremalSmoothDiff (S : Finset ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else extremalSmoothSeq S k - extremalSmoothSeq S (k - 1)

/-- Explicit definition of `extremalSmoothDiff`. -/
theorem extremalSmoothDiff_def (S : Finset ℕ) (k : ℕ) :
    extremalSmoothDiff S k =
      if k = 0 then 0 else extremalSmoothSeq S k - extremalSmoothSeq S (k - 1) := by rfl

/-- At `k = 0`, `extremalSmoothDiff S 0 = 0`. -/
@[simp, grind =]
theorem extremalSmoothDiff_zero (S : Finset ℕ) : extremalSmoothDiff S 0 = 0 :=
  ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- Step monotonicity of $f_S$: $f_S(k - 1) \le f_S(k)$ for all `k`. -/
theorem extremalSmoothSeq_mono_step (S : Finset ℕ) (k : ℕ) :
    extremalSmoothSeq S (k - 1) ≤ extremalSmoothSeq S k := by
  rcases eq_or_ne k 0 with rfl | _
  · simp
  · obtain ⟨A, hA_sub, hA_free, hA_card⟩ :=
      exists_isConfigFree_card_eq_extremalSmoothSeq S (k - 1)
    rw [← hA_card]
    exact le_extremalSmoothSeq
      (hA_sub.trans (Finset.image_subset_image (Finset.Icc_subset_Icc_right (Nat.sub_le k 1))))
      hA_free

/-- Step growth bound of $f_S$: $f_S(k) \le f_S(k - 1) + 1$ for all `k`. -/
theorem extremalSmoothSeq_step_le_add_one (S : Finset ℕ) (k : ℕ) :
    extremalSmoothSeq S k ≤ extremalSmoothSeq S (k - 1) + 1 := by
  rcases eq_or_ne k 0 with rfl | _
  · simp
  · obtain ⟨A, hA_sub, hA_free, hA_card⟩ := exists_isConfigFree_card_eq_extremalSmoothSeq S k
    let A' : Finset ℕ := A.erase (smoothSeq S k)
    have hA'_sub : A' ⊆ (Finset.Icc 1 (k - 1)).image (smoothSeq S) := by
      intro x hx
      rcases Finset.mem_image.mp (hA_sub (Finset.mem_erase.mp hx).2) with ⟨j, hj, rfl⟩
      have hj' := Finset.mem_Icc.mp hj
      have hjk : j ≠ k := fun h ↦ (Finset.mem_erase.mp hx).1 (h ▸ rfl)
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩)
    have hA'_le : A'.card ≤ extremalSmoothSeq S (k - 1) :=
      le_extremalSmoothSeq hA'_sub (hA_free.subset (Finset.erase_subset _ _))
    have hcard_le : A.card ≤ A'.card + 1 := by
      dsimp only [A']
      by_cases hmem : smoothSeq S k ∈ A
      · have := Finset.card_erase_add_one hmem; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    omega

/-- Every first difference $\Delta f_S(k)$ lies in $\{0, 1\}$. -/
theorem extremalSmoothDiff_mem_zero_one (S : Finset ℕ) (k : ℕ) :
    extremalSmoothDiff S k = 0 ∨ extremalSmoothDiff S k = 1 := by
  rw [extremalSmoothDiff_def]
  split_ifs
  · exact Or.inl rfl
  · have := extremalSmoothSeq_mono_step S k
    have := extremalSmoothSeq_step_le_add_one S k
    omega

/-- Every first difference satisfies $\Delta f_S(k) \le 1$. -/
theorem extremalSmoothDiff_le_one (S : Finset ℕ) (k : ℕ) : extremalSmoothDiff S k ≤ 1 := by
  rcases extremalSmoothDiff_mem_zero_one S k with h | h <;> omega

private lemma Icc_one_succ (n : ℕ) : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

/-- Telescoping sum identity: $\sum_{k=1}^t \Delta f_S(k) = f_S(t)$. -/
theorem sum_extremalSmoothDiff (S : Finset ℕ) (t : ℕ) :
    ∑ k ∈ Finset.Icc 1 t, extremalSmoothDiff S k = extremalSmoothSeq S t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hmem : t + 1 ∉ Finset.Icc 1 t := by simp
    rw [Icc_one_succ, Finset.sum_insert hmem, ih, extremalSmoothDiff_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero t)), Nat.add_sub_cancel]
    have hmono := extremalSmoothSeq_mono_step S (t + 1)
    rw [Nat.add_sub_cancel] at hmono
    omega

private lemma diff_div_smoothSeq_le_inv (S : Finset ℕ) (k : ℕ) :
    (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ) ≤ ((smoothSeq S k : ℝ))⁻¹ := by
  rw [div_eq_mul_inv]
  have hd_le : (extremalSmoothDiff S k : ℝ) ≤ 1 := by
    exact_mod_cast extremalSmoothDiff_le_one S k
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hd_le (inv_nonneg.mpr (Nat.cast_nonneg (smoothSeq S k)))

/-- The full-interval asymptotic density constant
$\alpha_S = c_S \sum_{k \ge 1} \frac{\Delta f_S(k)}{d^{(S)}_k}$. -/
noncomputable def densityConst (S : Finset ℕ) : ℝ :=
  coprimeDensity S *
    ∑' k : ℕ, if 1 ≤ k then (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ) else 0

/-- Explicit definition of `densityConst`. -/
theorem densityConst_def (S : Finset ℕ) :
    densityConst S =
      coprimeDensity S *
        ∑' k : ℕ, if 1 ≤ k then (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ) else 0 := by
  rfl

/-- The defining series $\sum_{k \ge 1} \Delta f_S(k) / d^{(S)}_k$ of $\alpha_S$ is summable. -/
theorem summable_extremalSmoothDiff_div_smoothSeq {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) :
    Summable (fun k : ℕ ↦
      if 1 ≤ k then (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ) else 0) := by
  refine (summable_inv_smoothSeq hS hS_ne).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  · split_ifs
    · exact diff_div_smoothSeq_le_inv S k
    · exact le_rfl

/-- The computable lower bound
$L_{S,N} = c_S \sum_{k=1}^N \frac{\Delta f_S(k)}{d^{(S)}_k}$ for $\alpha_S$. -/
noncomputable def densityLowerBound (S : Finset ℕ) (N : ℕ) : ℝ :=
  coprimeDensity S *
    ∑ k ∈ Finset.Icc 1 N, (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ)

/-- Explicit definition of `densityLowerBound`. -/
theorem densityLowerBound_def (S : Finset ℕ) (N : ℕ) :
    densityLowerBound S N =
      coprimeDensity S *
        ∑ k ∈ Finset.Icc 1 N, (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ) := by rfl

/-- The computable upper bound
$U_{S,N} = L_{S,N} + c_S \sum_{k > N} \frac{1}{d^{(S)}_k}$ for $\alpha_S$. -/
noncomputable def densityUpperBound (S : Finset ℕ) (N : ℕ) : ℝ :=
  densityLowerBound S N +
    coprimeDensity S * ∑' k : ℕ, if N < k then ((smoothSeq S k : ℝ))⁻¹ else 0

/-- Explicit definition of `densityUpperBound`. -/
theorem densityUpperBound_def (S : Finset ℕ) (N : ℕ) :
    densityUpperBound S N =
      densityLowerBound S N +
        coprimeDensity S * ∑' k : ℕ, if N < k then ((smoothSeq S k : ℝ))⁻¹ else 0 := by rfl

end DensityDefs

/-! ### Component Decomposition (Proposition 4.1) -/

section ComponentDecomposition

private lemma floor_natCast_div_eq_div (N m : ℕ) : ⌊(N : ℝ) / (m : ℝ)⌋₊ = N / m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
  rw [Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg N) hm.le), le_div_iff₀ hm, div_lt_iff₀ hm]
  refine ⟨by exact_mod_cast Nat.div_mul_le_self N m, ?_⟩
  have hlt : N < (N / m + 1) * m := by
    have := Nat.div_add_mod N m
    have := Nat.mod_lt N (Nat.pos_of_ne_zero hm0)
    nlinarith
  exact_mod_cast hlt

private lemma extremalSmoothReal_eq_extremalSmoothSeq_smoothCount {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty) (X : ℝ) :
    extremalSmoothReal S X = extremalSmoothSeq S (smoothCount S X) := by
  by_cases hX : 1 ≤ X
  · set t := smoothCount S X
    have h1_mem : 1 ∈ Nat.factoredNumbersIcc S ⌊X⌋₊ :=
      Nat.mem_factoredNumbersIcc.mpr ⟨⟨le_rfl, Nat.le_floor (by simpa using hX)⟩, by simp⟩
    have ht_pos : 1 ≤ t := by
      rw [show t = (Nat.factoredNumbersIcc S ⌊X⌋₊).card from
        smoothCount_eq_card_factoredNumbersIcc S (zero_le_one.trans hX)]
      exact Finset.card_pos.mpr ⟨1, h1_mem⟩
    have hseq_le : smoothSeq S t ≤ ⌊X⌋₊ :=
      (smoothSeq_le_iff_le_smoothCount hS hS_ne ht_pos hX).mpr le_rfl
    have hsub : Nat.factoredNumbersIcc S (smoothSeq S t) ⊆ Nat.factoredNumbersIcc S ⌊X⌋₊ :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hseq_le)
    have hcard_eq : (Nat.factoredNumbersIcc S (smoothSeq S t)).card = t := by
      rw [factoredNumbersIcc_smoothSeq_eq_image hS hS_ne t,
        Finset.card_image_of_injOn ((strictMonoOn_smoothSeq hS hS_ne).injOn.mono fun j hj ↦
          (Finset.mem_Icc.mp hj).1), Nat.card_Icc, Nat.add_sub_cancel]
    have hset_eq : Nat.factoredNumbersIcc S ⌊X⌋₊ = (Finset.Icc 1 t).image (smoothSeq S) := by
      rw [← factoredNumbersIcc_smoothSeq_eq_image hS hS_ne t]
      refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
      rw [hcard_eq]
      exact (smoothCount_eq_card_factoredNumbersIcc S (zero_le_one.trans hX)).symm.le
    rw [extremalSmoothReal_def, ite_eq_left_iff.mpr (fun h ↦ absurd hX h),
      extremalSmoothSeq_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), hset_eq]
  · have hlt : X < 1 := not_le.mp hX
    rw [extremalSmoothReal_of_lt_one S hlt, smoothCount_of_lt_one S hlt, extremalSmoothSeq_zero]

private lemma isConfigFree_image_mul_iff {S : Finset ℕ} {m : ℕ} (hm : 0 < m) {B : Finset ℕ} :
    IsConfigFree S (B.image (fun d ↦ m * d)) ↔ IsConfigFree S B := by
  rw [isConfigFree_iff, isConfigFree_iff]
  constructor
  · intro hfree d hd0 hdB hpd
    refine hfree (m * d) (mul_pos hm hd0) (Finset.mem_image_of_mem _ hdB) fun p hp ↦ ?_
    rw [show p * (m * d) = m * (p * d) by ring]
    exact Finset.mem_image_of_mem _ (hpd p hp)
  · intro hfree n hn0 hn_mem hpn
    rcases Finset.mem_image.mp hn_mem with ⟨d, hdB, rfl⟩
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn0
    refine hfree d hd0 hdB fun p hp ↦ ?_
    rcases Finset.mem_image.mp (hpn p hp) with ⟨d', hd'B, hd'_eq⟩
    have hd' : d' = p * d := mul_left_cancel₀ hm.ne' (by linarith)
    rwa [← hd']

private lemma component_partition {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    Finset.Icc 1 N =
      ((Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m (primeProd S))).biUnion
        (fun m ↦ (Nat.factoredNumbersIcc S (N / m)).image (fun d ↦ m * d)) ∧
    Set.PairwiseDisjoint
      (((Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m (primeProd S)) : Finset ℕ) : Set ℕ)
      (fun m ↦ (Nat.factoredNumbersIcc S (N / m)).image (fun d ↦ m * d)) := by
  have hP_pos : 0 < primeProd S := primeProd_pos hS
  have hP_pf : (primeProd S).primeFactors = S := primeFactors_primeProd hS
  refine ⟨?_, ?_⟩
  · ext n
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hn1, hnN⟩
      let d := Nat.radicalPart (primeProd S) n
      let m := Nat.radicalCoprimePart (primeProd S) n
      have hdm : d * m = n := Nat.radicalPart_mul_radicalCoprimePart (primeProd S) (by omega)
      have hd_pos : 0 < d := Nat.radicalPart_pos (primeProd S) n
      have hm_pos : 0 < m := Nat.radicalCoprimePart_pos (primeProd S) n
      have hm_le : m ≤ N := (Nat.le_mul_of_pos_left m hd_pos).trans (hdm ▸ hnN)
      have hd_le : d ≤ N / m := (Nat.le_div_iff_mul_le hm_pos).mpr (hdm ▸ hnN)
      have hd_pf : d.primeFactors ⊆ S := by
        rw [← hP_pf, ← Nat.isRadicalSmooth_iff_primeFactors_subset hP_pos.ne' hd_pos.ne']
        exact Nat.isRadicalSmooth_radicalPart (primeProd S) n
      exact ⟨m, ⟨⟨hm_pos, hm_le⟩, Nat.coprime_radicalCoprimePart (primeProd S) n⟩, d,
        Nat.mem_factoredNumbersIcc.mpr ⟨⟨hd_pos, hd_le⟩, hd_pf⟩, by rw [mul_comm, hdm]⟩
    · rintro ⟨m, ⟨⟨hm1, _⟩, _⟩, d, hd_mem, rfl⟩
      have hd := Nat.mem_factoredNumbersIcc.mp hd_mem
      exact ⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega)),
        (Nat.mul_le_mul_left m hd.1.2).trans (Nat.mul_div_le N m)⟩
  · intro m₁ hm₁ m₂ hm₂ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro n ⟨d₁, hd₁_mem, rfl⟩ ⟨d₂, hd₂_mem, h_eq⟩
    have hm₁' := Finset.mem_filter.mp hm₁
    have hm₂' := Finset.mem_filter.mp hm₂
    have hm₁_pos : 0 < m₁ := (Finset.mem_Icc.mp hm₁'.1).1
    have hd₁ := Nat.mem_factoredNumbersIcc.mp hd₁_mem
    have hd₂ := Nat.mem_factoredNumbersIcc.mp hd₂_mem
    have hn0 : m₁ * d₁ ≠ 0 := mul_ne_zero hm₁_pos.ne' (by omega)
    have hd₁_sm : Nat.IsRadicalSmooth (primeProd S) d₁ :=
      (Nat.isRadicalSmooth_iff_primeFactors_subset hP_pos.ne' (by omega)).mpr (hP_pf.symm ▸ hd₁.2)
    have hd₂_sm : Nat.IsRadicalSmooth (primeProd S) d₂ :=
      (Nat.isRadicalSmooth_iff_primeFactors_subset hP_pos.ne' (by omega)).mpr (hP_pf.symm ▸ hd₂.2)
    have heq₁ := Nat.eq_radicalPart_and_radicalCoprimePart_of_mul_eq hn0 hd₁.1.1 hd₁_sm hm₁'.2
      (mul_comm d₁ m₁)
    have heq₂ := Nat.eq_radicalPart_and_radicalCoprimePart_of_mul_eq hn0 hd₂.1.1 hd₂_sm hm₂'.2
      (by rw [mul_comm, h_eq])
    exact hne (heq₁.2.trans heq₂.2.symm)

private lemma isConfigFree_of_forall_inter_comp {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {N : ℕ} {A : Finset ℕ} (hA_sub : A ⊆ Finset.Icc 1 N)
    (hcomp : ∀ m ∈ (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m (primeProd S)),
      IsConfigFree S (A ∩ (Nat.factoredNumbersIcc S (N / m)).image (fun d ↦ m * d))) :
    IsConfigFree S A := by
  obtain ⟨hunion, _⟩ := component_partition hS N
  rw [isConfigFree_iff]
  intro n hn0 hnA hpn
  rcases Finset.mem_biUnion.mp (hunion ▸ hA_sub hnA) with ⟨m, hmM, hn_comp⟩
  rcases Finset.mem_image.mp hn_comp with ⟨d, hd_mem, rfl⟩
  have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1).1
  have hd := Nat.mem_factoredNumbersIcc.mp hd_mem
  refine (isConfigFree_iff.mp (hcomp m hmM)) (m * d) hn0
    (Finset.mem_inter.mpr ⟨hnA, hn_comp⟩) fun p hp ↦ ?_
  have hpn_A : p * (m * d) ∈ A := hpn p hp
  have hpd_le : p * d ≤ N / m := (Nat.le_div_iff_mul_le hm_pos).mpr
    (by linarith [(Finset.mem_Icc.mp (hA_sub hpn_A)).2])
  have hp_prime : p.Prime := hS p hp
  have hpd_pf : (p * d).primeFactors ⊆ S := by
    rw [Nat.primeFactors_mul hp_prime.ne_zero (by omega), hp_prime.primeFactors,
      Finset.singleton_union]
    exact Finset.insert_subset hp hd.2
  exact Finset.mem_inter.mpr ⟨hpn_A, Finset.mem_image.mpr
    ⟨p * d, Nat.mem_factoredNumbersIcc.mpr ⟨⟨mul_pos hp_prime.pos hd.1.1, hpd_le⟩, hpd_pf⟩,
      by ring⟩⟩

/-- Component decomposition of the full-interval extremal function $G_S(N)$ into independent
$S$-smooth components indexed by integers $m \in [1, N]$ coprime to $P_S$:
$$G_S(N) = \sum_{\substack{1 \le m \le N \\ (m, P_S) = 1}} f_S\bigl(\Psi_S(N / m)\bigr).$$ -/
theorem extremalFullInterval_eq_sum_coprime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (N : ℕ) :
    extremalFullInterval S N =
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m (primeProd S)),
        extremalSmoothSeq S (smoothCount S ((N : ℝ) / (m : ℝ))) := by
  let M := (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m (primeProd S))
  let comp : ℕ → Finset ℕ := fun m ↦ (Nat.factoredNumbersIcc S (N / m)).image (fun d ↦ m * d)
  obtain ⟨hunion, hdisj⟩ := component_partition hS N
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA_sub, hA_free, hA_card⟩ := exists_isConfigFree_card_eq_extremalFullInterval S N
    have hA_eq : A = M.biUnion (fun m ↦ A ∩ comp m) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      exact ⟨fun hxA ↦ let ⟨m, hmM, hx⟩ := Finset.mem_biUnion.mp (hunion ▸ hA_sub hxA);
        ⟨m, hmM, hxA, hx⟩, fun ⟨_, _, hxA, _⟩ ↦ hxA⟩
    have hA_disj : Set.PairwiseDisjoint (M : Set ℕ) (fun m ↦ A ∩ comp m) := fun m₁ hm₁ m₂ hm₂ hne ↦
      (hdisj hm₁ hm₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← hA_card, hA_eq, Finset.card_biUnion hA_disj]
    refine Finset.sum_le_sum fun m hmM ↦ ?_
    have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1).1
    let B : Finset ℕ := (Nat.factoredNumbersIcc S (N / m)).filter (fun d ↦ m * d ∈ A)
    have hB_img : B.image (fun d ↦ m * d) = A ∩ comp m := by
      ext x
      simp only [B, comp, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun ⟨d, ⟨hd, hA⟩, h⟩ ↦ h ▸ ⟨hA, d, hd, rfl⟩,
        fun ⟨hA, d, hd, h⟩ ↦ ⟨d, ⟨hd, h ▸ hA⟩, h⟩⟩
    have hB_free : IsConfigFree S B := by
      rw [← isConfigFree_image_mul_iff hm_pos, hB_img]
      exact hA_free.subset Finset.inter_subset_left
    rw [← hB_img, Finset.card_image_of_injective _ (mul_right_injective₀ hm_pos.ne'),
      ← extremalSmoothReal_eq_extremalSmoothSeq_smoothCount hS hS_ne]
    exact le_extremalSmoothReal
      ((Finset.filter_subset _ _).trans_eq (congrArg _ (floor_natCast_div_eq_div N m).symm))
      hB_free
  · choose B hB_sub hB_free hB_card using
      fun m : ℕ ↦ exists_isConfigFree_card_eq_extremalSmoothReal S ((N : ℝ) / (m : ℝ))
    let A : Finset ℕ := M.biUnion (fun m ↦ (B m).image (fun d ↦ m * d))
    have hpiece_sub : ∀ m ∈ M, (B m).image (fun d ↦ m * d) ⊆ comp m := fun m _ ↦
      Finset.image_subset_image (by simpa only [floor_natCast_div_eq_div N m] using hB_sub m)
    have hA_sub : A ⊆ Finset.Icc 1 N := by
      rw [hunion]
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨m, hmM, hxm⟩
      exact Finset.mem_biUnion.mpr ⟨m, hmM, hpiece_sub m hmM hxm⟩
    have hA_disj : Set.PairwiseDisjoint (M : Set ℕ) (fun m ↦ (B m).image (fun d ↦ m * d)) :=
      fun m₁ hm₁ m₂ hm₂ hne ↦
        (hdisj hm₁ hm₂ hne).mono (hpiece_sub m₁ hm₁) (hpiece_sub m₂ hm₂)
    have hA_inter : ∀ m ∈ M, A ∩ comp m = (B m).image (fun d ↦ m * d) := by
      intro m hmM
      ext x
      simp only [A, Finset.mem_inter, Finset.mem_biUnion]
      refine ⟨fun ⟨⟨m', hm'M, hxm'⟩, hxm⟩ ↦ ?_, fun hxm ↦ ⟨⟨m, hmM, hxm⟩, hpiece_sub m hmM hxm⟩⟩
      by_cases hmm' : m' = m
      · exact hmm' ▸ hxm'
      · exact absurd (hpiece_sub m' hm'M hxm')
          (Finset.disjoint_right.mp (hdisj hm'M hmM hmm') hxm)
    have hA_free : IsConfigFree S A := by
      refine isConfigFree_of_forall_inter_comp hS hA_sub fun m hmM ↦ ?_
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1).1
      rw [hA_inter m hmM, isConfigFree_image_mul_iff hm_pos]
      exact hB_free m
    have hA_card : A.card = ∑ m ∈ M, extremalSmoothSeq S (smoothCount S ((N : ℝ) / (m : ℝ))) := by
      rw [Finset.card_biUnion hA_disj]
      refine Finset.sum_congr rfl fun m hmM ↦ ?_
      have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1).1
      rw [Finset.card_image_of_injective _ (mul_right_injective₀ hm_pos.ne'), hB_card m,
        extremalSmoothReal_eq_extremalSmoothSeq_smoothCount hS hS_ne]
    exact hA_card ▸ le_extremalFullInterval hA_sub hA_free

end ComponentDecomposition

/-! ### Coprime Counting Estimate and Full-Interval Density (Corollary 1.2) -/

section FullDensity

private def coprimeCountNat (S : Finset ℕ) (H : ℕ) : ℕ :=
  ((Finset.Icc 1 H).filter (fun m ↦ Nat.Coprime m (primeProd S))).card

private lemma card_coprime_Icc_block {P : ℕ} (hP : 0 < P) (j : ℕ) :
    ((Finset.Icc (j * P + 1) (j * P + P)).filter (fun m ↦ Nat.Coprime m P)).card =
      Nat.totient P := by
  rw [Nat.totient]
  refine Finset.card_bij (fun m _ ↦ m % P) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter] at hm
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hP), ?_⟩
    exact Nat.coprime_iff_gcd_eq_one.mpr
      (by rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]; exact hm.2.gcd_eq_one)
  · intro m₁ hm₁ m₂ hm₂ hmod
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1
    have hdm₁ := Nat.div_add_mod m₁ P
    have hdm₂ := Nat.div_add_mod m₂ P
    by_cases hq : m₁ / P = m₂ / P
    · rw [hq, hmod] at hdm₁; omega
    · rcases lt_or_gt_of_ne hq with hlt | hgt
      · have : m₁ / P + 1 ≤ m₂ / P := hlt; nlinarith
      · have : m₂ / P + 1 ≤ m₁ / P := hgt; nlinarith
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    by_cases ha0 : a = 0
    · refine ⟨j * P + P, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩,
        by rw [ha0, ← Nat.succ_mul, Nat.mul_mod_left]⟩
      have hP1 : P = 1 := by simpa [ha0] using ha.2
      rw [hP1]
      exact Nat.coprime_one_right _
    · refine ⟨j * P + a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩,
        by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha.1]⟩
      rw [add_comm, mul_comm j P]
      exact (Nat.coprime_add_mul_left_left a P j).mpr ha.2.symm

private lemma coprimeCountNat_mul {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (q : ℕ) :
    coprimeCountNat S (q * primeProd S) = q * Nat.totient (primeProd S) := by
  have hP : 0 < primeProd S := primeProd_pos hS
  induction q with
  | zero => simp [coprimeCountNat]
  | succ q ih =>
    have hsplit : Finset.Icc 1 ((q + 1) * primeProd S) =
        Finset.Icc 1 (q * primeProd S) ∪
          Finset.Icc (q * primeProd S + 1) (q * primeProd S + primeProd S) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; rw [Nat.add_mul, one_mul]; omega
    have hdisj : Disjoint (Finset.Icc 1 (q * primeProd S))
        (Finset.Icc (q * primeProd S + 1) (q * primeProd S + primeProd S)) :=
      Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega
    rw [coprimeCountNat, hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)),
      ← coprimeCountNat, ih, card_coprime_Icc_block hP q, Nat.add_mul, one_mul]

private lemma coprimeCountNat_floor_sub_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {x : ℝ} (hx : 0 ≤ x) :
    |(coprimeCountNat S ⌊x⌋₊ : ℝ) - coprimeDensity S * x| ≤ (primeProd S : ℝ) := by
  have hP_pos : 0 < primeProd S := primeProd_pos hS
  have hP_rpos : (0 : ℝ) < (primeProd S : ℝ) := by exact_mod_cast hP_pos
  set H := ⌊x⌋₊
  set q := H / primeProd S
  set r := H % primeProd S
  have hH_eq : q * primeProd S + r = H := by rw [mul_comm]; exact Nat.div_add_mod H (primeProd S)
  have hr_lt : r < primeProd S := Nat.mod_lt H hP_pos
  have hsplit : Finset.Icc 1 H =
      Finset.Icc 1 (q * primeProd S) ∪ Finset.Icc (q * primeProd S + 1) H := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (q * primeProd S)) (Finset.Icc (q * primeProd S + 1) H) :=
    Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦ by rw [Finset.mem_Icc] at hm₁ hm₂; omega
  set rem := ((Finset.Icc (q * primeProd S + 1) H).filter
    (fun m ↦ Nat.Coprime m (primeProd S))).card
  have hcount : coprimeCountNat S H = q * Nat.totient (primeProd S) + rem := by
    rw [coprimeCountNat, hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (hdisj.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)),
      ← coprimeCountNat, coprimeCountNat_mul hS q]
  have hrem_le : rem ≤ r :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Nat.card_Icc]; omega)
  have hc_pos : 0 < coprimeDensity S := coprimeDensity_pos hS
  have hc_le : coprimeDensity S ≤ 1 := by
    rw [coprimeDensity_eq_totient_div hS, div_le_one hP_rpos]
    exact_mod_cast Nat.totient_le (primeProd S)
  have hcx_eq : coprimeDensity S * x =
      (q : ℝ) * (Nat.totient (primeProd S) : ℝ) +
        coprimeDensity S * ((r : ℝ) + (x - (H : ℝ))) := by
    have hH_real : (H : ℝ) = (q : ℝ) * (primeProd S : ℝ) + (r : ℝ) := by exact_mod_cast hH_eq.symm
    have hq_term : coprimeDensity S * ((q : ℝ) * (primeProd S : ℝ)) =
        (q : ℝ) * (Nat.totient (primeProd S) : ℝ) := by
      rw [coprimeDensity_eq_totient_div hS]; field_simp [hP_rpos.ne']
    calc
      coprimeDensity S * x = coprimeDensity S *
          ((q : ℝ) * (primeProd S : ℝ) + ((r : ℝ) + (x - (H : ℝ)))) := by congr 1; linarith
      _ = coprimeDensity S * ((q : ℝ) * (primeProd S : ℝ)) +
            coprimeDensity S * ((r : ℝ) + (x - (H : ℝ))) := mul_add _ _ _
      _ = (q : ℝ) * (Nat.totient (primeProd S) : ℝ) +
            coprimeDensity S * ((r : ℝ) + (x - (H : ℝ))) := by rw [hq_term]
  have hfrac_nn : 0 ≤ x - (H : ℝ) := sub_nonneg.mpr (Nat.floor_le hx)
  have hfrac_lt : x - (H : ℝ) < 1 := by linarith [Nat.lt_floor_add_one x]
  have hrem_le_P : (rem : ℝ) ≤ (primeProd S : ℝ) := by exact_mod_cast (hrem_le.trans hr_lt.le)
  have htail_nn : 0 ≤ coprimeDensity S * ((r : ℝ) + (x - (H : ℝ))) :=
    mul_nonneg hc_pos.le (by positivity)
  have htail_le_P : coprimeDensity S * ((r : ℝ) + (x - (H : ℝ))) ≤ (primeProd S : ℝ) := by
    have hrP : (r : ℝ) + 1 ≤ (primeProd S : ℝ) := by exact_mod_cast hr_lt
    simpa only [one_mul] using mul_le_mul hc_le (by linarith : (r : ℝ) + (x - (H : ℝ)) ≤
      (primeProd S : ℝ)) (by positivity) zero_le_one
  have hdiff : (coprimeCountNat S H : ℝ) - coprimeDensity S * x =
      (rem : ℝ) - coprimeDensity S * ((r : ℝ) + (x - (H : ℝ))) := by
    rw [hcount, hcx_eq]; push_cast; ring
  rw [hdiff, abs_le]
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) rem], by linarith⟩

private lemma extremalFullInterval_eq_sum_diff_coprime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (N : ℕ) :
    extremalFullInterval S N =
      ∑ k ∈ Finset.Icc 1 (smoothCount S (N : ℝ)),
        extremalSmoothDiff S k * coprimeCountNat S (N / smoothSeq S k) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
  set M := (Finset.Icc 1 N).filter (fun m ↦ Nat.Coprime m (primeProd S))
  set K := smoothCount S (N : ℝ)
  rw [extremalFullInterval_eq_sum_coprime hS hS_ne N]
  have hinner : ∀ m ∈ M,
      extremalSmoothSeq S (smoothCount S ((N : ℝ) / (m : ℝ))) =
        ∑ k ∈ Finset.Icc 1 K,
          if k ≤ smoothCount S ((N : ℝ) / (m : ℝ)) then extremalSmoothDiff S k else 0 := by
    intro m hmM
    have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1
    have hle_K : smoothCount S ((N : ℝ) / (m : ℝ)) ≤ K :=
      monotone_smoothCount S (div_le_self (zero_le_one.trans hN1) (by exact_mod_cast hm.1))
    rw [← sum_extremalSmoothDiff, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hd_pos : 0 < smoothSeq S k := smoothSeq_pos hS hS_ne hk1
  have hcond : ∀ m ∈ M,
      (k ≤ smoothCount S ((N : ℝ) / (m : ℝ))) ↔ m ≤ N / smoothSeq S k := by
    intro m hmM
    have hm := Finset.mem_Icc.mp (Finset.mem_filter.mp hmM).1
    have hm_rpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm.1
    have hdiv_ge : 1 ≤ (N : ℝ) / (m : ℝ) := (one_le_div hm_rpos).mpr (by exact_mod_cast hm.2)
    rw [← smoothSeq_le_real_iff_le_smoothCount hS hS_ne hk1 hdiv_ge, le_div_iff₀ hm_rpos,
      Nat.le_div_iff_mul_le hd_pos]
    exact_mod_cast (by rw [mul_comm] : smoothSeq S k * m ≤ N ↔ m * smoothSeq S k ≤ N)
  have hfilter_eq :
      M.filter (fun m : ℕ ↦ k ≤ smoothCount S ((N : ℝ) / (m : ℝ))) =
        (Finset.Icc 1 (N / smoothSeq S k)).filter (fun m ↦ Nat.Coprime m (primeProd S)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, M]
    constructor
    · rintro ⟨⟨⟨hm1, hmN⟩, hcop⟩, hle⟩
      exact ⟨⟨hm1, (hcond m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, hcop⟩)).mp hle⟩,
        hcop⟩
    · rintro ⟨⟨hm1, hmd⟩, hcop⟩
      have hmN : m ≤ N := hmd.trans (Nat.div_le_self N _)
      exact ⟨⟨⟨hm1, hmN⟩, hcop⟩,
        (hcond m (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmN⟩, hcop⟩)).mpr hmd⟩
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm,
    hfilter_eq, ← coprimeCountNat]

private lemma summable_tail_of_summable_one_le {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k)
    (hs : Summable (fun k : ℕ ↦ if 1 ≤ k then g k else 0)) (N : ℕ) :
    Summable (fun k : ℕ ↦ if N < k then g k else 0) := by
  refine hs.of_nonneg_of_le (fun k ↦ by split_ifs <;> [exact hg_nn k; exact le_rfl]) (fun k ↦ ?_)
  split_ifs with hNk hk1 hk1
  · exact le_rfl
  · omega
  · exact hg_nn k
  · exact le_rfl

private lemma finset_sum_add_tail_eq_tsum {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k)
    (hs : Summable (fun k : ℕ ↦ if 1 ≤ k then g k else 0)) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, g k) + (∑' k : ℕ, if N < k then g k else 0) =
      ∑' k : ℕ, if 1 ≤ k then g k else 0 := by
  have hsplit := hs.sum_add_tsum_nat_add (N + 1)
  have hfin : (∑ k ∈ Finset.range (N + 1), if 1 ≤ k then g k else 0) =
      ∑ k ∈ Finset.Icc 1 N, g k := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
  have htail : (∑' k : ℕ, if 1 ≤ k + (N + 1) then g (k + (N + 1)) else 0) =
      ∑' k : ℕ, if N < k then g k else 0 := by
    have hsplit_tail := (summable_tail_of_summable_one_le hg_nn hs N).sum_add_tsum_nat_add (N + 1)
    have hzero : (∑ k ∈ Finset.range (N + 1), if N < k then g k else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (by have := Finset.mem_range.mp hk; omega)
    rw [hzero, zero_add] at hsplit_tail
    rw [← hsplit_tail]
    refine tsum_congr fun k ↦ ?_
    have h1 : 1 ≤ k + (N + 1) := by omega
    have h2 : N < k + (N + 1) := by omega
    simp [h1, h2]
  rwa [hfin, htail] at hsplit

private lemma tsum_tail_diff_le_inv {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS_ne : S.Nonempty)
    (N : ℕ) :
    (∑' k : ℕ, if N < k then (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ) else 0) ≤
      ∑' k : ℕ, if N < k then ((smoothSeq S k : ℝ))⁻¹ else 0 := by
  refine (summable_tail_of_summable_one_le
    (fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (summable_extremalSmoothDiff_div_smoothSeq hS hS_ne) N).tsum_le_tsum (fun k ↦ ?_)
    (summable_tail_of_summable_one_le (fun k ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (summable_inv_smoothSeq hS hS_ne) N)
  split_ifs
  · exact diff_div_smoothSeq_le_inv S k
  · exact le_rfl

private lemma extremalFullInterval_sub_densityConst_bound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) {N : ℕ} (hN : 1 ≤ N) :
    |(extremalFullInterval S N : ℝ) - densityConst S * (N : ℝ)| ≤
      (primeProd S : ℝ) * (smoothCount S (N : ℝ) : ℝ) +
        coprimeDensity S * (N : ℝ) * reciprocalTail S (N : ℝ) := by
  set K := smoothCount S (N : ℝ)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := zero_le_one.trans hN1
  have hc_pos : 0 < coprimeDensity S := coprimeDensity_pos hS
  set mainSum := coprimeDensity S * (N : ℝ) *
    ∑ k ∈ Finset.Icc 1 K, (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ)
  have herr1 : |(extremalFullInterval S N : ℝ) - mainSum| ≤ (primeProd S : ℝ) * (K : ℝ) := by
    have hrewrite : (extremalFullInterval S N : ℝ) - mainSum =
        ∑ k ∈ Finset.Icc 1 K, (extremalSmoothDiff S k : ℝ) *
          ((coprimeCountNat S ⌊(N : ℝ) / (smoothSeq S k : ℝ)⌋₊ : ℝ) -
            coprimeDensity S * ((N : ℝ) / (smoothSeq S k : ℝ))) := by
      rw [extremalFullInterval_eq_sum_diff_coprime hS hS_ne N]
      push_cast; dsimp only [mainSum]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [floor_natCast_div_eq_div N (smoothSeq S k)]; ring
    rw [hrewrite]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm])
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hd_le : (extremalSmoothDiff S k : ℝ) ≤ 1 := by
      exact_mod_cast extremalSmoothDiff_le_one S k
    simpa only [one_mul] using mul_le_mul hd_le
      (coprimeCountNat_floor_sub_bound hS (div_nonneg hN_nn (Nat.cast_nonneg _)))
      (abs_nonneg _) zero_le_one
  have hsplit := finset_sum_add_tail_eq_tsum
    (g := fun k : ℕ ↦ (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ))
    (fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (summable_extremalSmoothDiff_div_smoothSeq hS hS_ne) K
  have hα_split : densityConst S * (N : ℝ) - mainSum =
      coprimeDensity S * (N : ℝ) *
        ∑' k : ℕ, if K < k then (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ) else 0 := by
    rw [densityConst_def, ← hsplit]; dsimp only [mainSum]; ring
  have htail_nn : 0 ≤ ∑' k : ℕ,
      if K < k then (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ) else 0 :=
    tsum_nonneg fun k ↦ by
      split_ifs
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact le_rfl
  have htail_le :
      (∑' k : ℕ, if K < k then (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ) else 0) ≤
        reciprocalTail S (N : ℝ) := by
    rw [reciprocalTail_eq_tsum_smoothSeq hS hS_ne (N : ℝ)]
    have hiff : ∀ k : ℕ, K < k ↔ (1 ≤ k ∧ (N : ℝ) < (smoothSeq S k : ℝ)) := fun k ↦ by
      constructor
      · intro hKk
        refine ⟨by omega, lt_of_not_ge fun hle ↦ ?_⟩
        have := (smoothSeq_le_real_iff_le_smoothCount hS hS_ne (by omega) hN1).mp hle
        omega
      · rintro ⟨hk1, hlt⟩
        exact lt_of_not_ge fun hle ↦
          not_lt.mpr ((smoothSeq_le_real_iff_le_smoothCount hS hS_ne hk1 hN1).mpr hle) hlt
    rw [tsum_congr fun k ↦ if_congr (hiff k).symm rfl rfl]
    exact tsum_tail_diff_le_inv hS hS_ne K
  have herr2 : |mainSum - densityConst S * (N : ℝ)| ≤
      coprimeDensity S * (N : ℝ) * reciprocalTail S (N : ℝ) := by
    rw [abs_sub_comm, hα_split, abs_of_nonneg (mul_nonneg (mul_nonneg hc_pos.le hN_nn) htail_nn)]
    exact mul_le_mul_of_nonneg_left htail_le (mul_nonneg hc_pos.le hN_nn)
  have htri := abs_add_le ((extremalFullInterval S N : ℝ) - mainSum)
    (mainSum - densityConst S * (N : ℝ))
  rw [sub_add_sub_cancel] at htri
  exact htri.trans (add_le_add herr1 herr2)

/-- Full-interval asymptotic density formula: for any finite set `S` of primes with `|S| ≥ 2`,
$$G_S(N) = \alpha_S N + O_S\bigl((\log N)^{|S|}\bigr)$$
as $N \to \infty$. -/
theorem extremalFullInterval_isBigO {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hcard : 2 ≤ S.card) :
    (fun N : ℕ ↦ (extremalFullInterval S N : ℝ) - densityConst S * (N : ℝ)) =O[Filter.atTop]
      fun N : ℕ ↦ (Real.log (N : ℝ)) ^ S.card := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsc_O := (smoothCount_isBigO hS).comp_tendsto tendsto_natCast_atTop_atTop
  have htail_O := (reciprocalTail_isBigO hS hS_ne).comp_tendsto tendsto_natCast_atTop_atTop
  rw [Asymptotics.isBigO_iff] at hsc_O htail_O ⊢
  obtain ⟨C₁, hC₁⟩ := hsc_O
  obtain ⟨C₂, hC₂⟩ := htail_O
  refine ⟨(primeProd S : ℝ) * (simplexConst S + max C₁ 0) + coprimeDensity S * max C₂ 0, ?_⟩
  filter_upwards [hC₁, hC₂, Filter.eventually_ge_atTop (⌈Real.exp 1⌉₊ + 1)] with N hN₁ hN₂ hN_big
  have hN_ge_exp : Real.exp 1 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp 1⌉₊ ≤ N))
  have hN_rpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 1) hN_ge_exp
  have hlog_ge1 : 1 ≤ Real.log (N : ℝ) :=
    Real.log_exp 1 ▸ Real.log_le_log (Real.exp_pos 1) hN_ge_exp
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := zero_le_one.trans hlog_ge1
  have hpow_le : (Real.log (N : ℝ)) ^ (S.card - 1) ≤ (Real.log (N : ℝ)) ^ S.card :=
    pow_le_pow_right₀ hlog_ge1 (Nat.sub_le S.card 1)
  have hsc_le : (smoothCount S (N : ℝ) : ℝ) ≤
      (simplexConst S + max C₁ 0) * (Real.log (N : ℝ)) ^ S.card := by
    dsimp only [Function.comp_apply] at hN₁
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hlog_nn _)] at hN₁
    have hdiff_le : (smoothCount S (N : ℝ) : ℝ) - simplexConst S * (Real.log (N : ℝ)) ^ S.card ≤
        max C₁ 0 * (Real.log (N : ℝ)) ^ S.card :=
      (le_abs_self _).trans <| hN₁.trans <|
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hlog_nn _)).trans
          (mul_le_mul_of_nonneg_left hpow_le (le_max_right _ _))
    linarith
  have htail_le : (N : ℝ) * reciprocalTail S (N : ℝ) ≤
      max C₂ 0 * (Real.log (N : ℝ)) ^ S.card := by
    dsimp only [Function.comp_apply] at hN₂
    rw [Real.norm_of_nonneg (reciprocalTail_nonneg S _),
      Real.norm_of_nonneg (div_nonneg (pow_nonneg hlog_nn _) hN_rpos.le)] at hN₂
    have h2 : reciprocalTail S (N : ℝ) ≤
        max C₂ 0 * ((Real.log (N : ℝ)) ^ (S.card - 1) / (N : ℝ)) :=
      hN₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (div_nonneg (pow_nonneg hlog_nn _) hN_rpos.le))
    have h3 : (N : ℝ) * reciprocalTail S (N : ℝ) ≤
        max C₂ 0 * (Real.log (N : ℝ)) ^ (S.card - 1) := by
      have hmul := mul_le_mul_of_nonneg_left h2 hN_rpos.le
      have hsimp : (N : ℝ) * (max C₂ 0 * ((Real.log (N : ℝ)) ^ (S.card - 1) / (N : ℝ))) =
          max C₂ 0 * (Real.log (N : ℝ)) ^ (S.card - 1) := by field_simp [hN_rpos.ne']
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left hpow_le (le_max_right _ _))
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg hlog_nn _)]
  calc
    |(extremalFullInterval S N : ℝ) - densityConst S * (N : ℝ)| ≤
        (primeProd S : ℝ) * (smoothCount S (N : ℝ) : ℝ) +
          coprimeDensity S * (N : ℝ) * reciprocalTail S (N : ℝ) :=
      extremalFullInterval_sub_densityConst_bound hS hS_ne (by omega)
    _ ≤ (primeProd S : ℝ) * ((simplexConst S + max C₁ 0) * (Real.log (N : ℝ)) ^ S.card) +
          coprimeDensity S * (max C₂ 0 * (Real.log (N : ℝ)) ^ S.card) := by
      rw [mul_assoc (coprimeDensity S)]
      exact add_le_add (mul_le_mul_of_nonneg_left hsc_le (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left htail_le (coprimeDensity_pos hS).le)
    _ = ((primeProd S : ℝ) * (simplexConst S + max C₁ 0) + coprimeDensity S * max C₂ 0) *
          (Real.log (N : ℝ)) ^ S.card := by ring

/-- Existential form of the full-interval asymptotic density formula: there exists a constant
$\alpha_S = c_S \sum_{k \ge 1} \Delta f_S(k)/d^{(S)}_k$ with $\Delta f_S(k) \in \{0, 1\}$ such that
$G_S(N) = \alpha_S N + O_S((\log N)^{|S|})$. -/
theorem exists_densityConst_extremalFullInterval_isBigO {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hcard : 2 ≤ S.card) :
    ∃ α : ℝ,
      α = coprimeDensity S *
        (∑' k : ℕ, if 1 ≤ k then (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ) else 0) ∧
      (∀ k : ℕ, extremalSmoothDiff S k = 0 ∨ extremalSmoothDiff S k = 1) ∧
      (fun N : ℕ ↦ (extremalFullInterval S N : ℝ) - α * (N : ℝ)) =O[Filter.atTop]
        fun N : ℕ ↦ (Real.log (N : ℝ)) ^ S.card :=
  ⟨densityConst S, densityConst_def S, extremalSmoothDiff_mem_zero_one S,
    extremalFullInterval_isBigO hS hcard⟩

end FullDensity

/-! ### Nested Computable Bounds (Corollary 1.3) -/

section NestedBounds

/-- Lower bound inequality: $L_{S,N} \le \alpha_S$. -/
theorem densityLowerBound_le_densityConst {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (N : ℕ) :
    densityLowerBound S N ≤ densityConst S := by
  have hsplit := finset_sum_add_tail_eq_tsum
    (g := fun k : ℕ ↦ (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ))
    (fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (summable_extremalSmoothDiff_div_smoothSeq hS hS_ne) N
  rw [densityLowerBound_def, densityConst_def, ← hsplit, mul_add]
  have htail_nn : 0 ≤ ∑' k : ℕ,
      if N < k then (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ) else 0 :=
    tsum_nonneg fun k ↦ by
      split_ifs
      · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · exact le_rfl
  linarith [mul_nonneg (coprimeDensity_pos hS).le htail_nn]

/-- Upper bound inequality: $\alpha_S \le U_{S,N}$. -/
theorem densityConst_le_densityUpperBound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (N : ℕ) :
    densityConst S ≤ densityUpperBound S N := by
  have hsplit := finset_sum_add_tail_eq_tsum
    (g := fun k : ℕ ↦ (extremalSmoothDiff S k : ℝ) / (smoothSeq S k : ℝ))
    (fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (summable_extremalSmoothDiff_div_smoothSeq hS hS_ne) N
  rw [densityUpperBound_def, densityLowerBound_def, densityConst_def, ← hsplit, mul_add]
  linarith [mul_le_mul_of_nonneg_left (tsum_tail_diff_le_inv hS hS_ne N) (coprimeDensity_pos hS).le]

/-- Monotonicity of the computable lower bounds: $L_{S,N} \le L_{S,N+1}$. -/
theorem densityLowerBound_mono_step {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (N : ℕ) :
    densityLowerBound S N ≤ densityLowerBound S (N + 1) := by
  have hS_pos := smoothSeq_pos hS hS_ne (Nat.succ_pos N)
  have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
  rw [densityLowerBound_def, densityLowerBound_def, Icc_one_succ, Finset.sum_insert hnot, mul_add]
  have hterm_nn : 0 ≤ coprimeDensity S *
      ((extremalSmoothDiff S (N + 1) : ℝ) / (smoothSeq S (N + 1) : ℝ)) :=
    mul_nonneg (coprimeDensity_pos hS).le
      (div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hS_pos.le))
  linarith

/-- Antitonicity of the computable upper bounds: $U_{S,N+1} \le U_{S,N}$. -/
theorem densityUpperBound_anti_step {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (N : ℕ) :
    densityUpperBound S (N + 1) ≤ densityUpperBound S N := by
  have hnot : N + 1 ∉ Finset.Icc 1 N := by simp
  have hsplit_N := finset_sum_add_tail_eq_tsum
    (fun k ↦ inv_nonneg.mpr (Nat.cast_nonneg (smoothSeq S k)))
    (summable_inv_smoothSeq hS hS_ne) N
  have hsplit_N1 := finset_sum_add_tail_eq_tsum
    (fun k ↦ inv_nonneg.mpr (Nat.cast_nonneg (smoothSeq S k)))
    (summable_inv_smoothSeq hS hS_ne) (N + 1)
  rw [Icc_one_succ, Finset.sum_insert hnot] at hsplit_N1
  have htail_step :
      (∑' k : ℕ, if N < k then ((smoothSeq S k : ℝ))⁻¹ else 0) =
        ((smoothSeq S (N + 1) : ℝ))⁻¹ +
          (∑' k : ℕ, if N + 1 < k then ((smoothSeq S k : ℝ))⁻¹ else 0) := by linarith
  have hL_step : densityLowerBound S (N + 1) =
      densityLowerBound S N +
        coprimeDensity S * ((extremalSmoothDiff S (N + 1) : ℝ) / (smoothSeq S (N + 1) : ℝ)) := by
    rw [densityLowerBound_def, densityLowerBound_def, Icc_one_succ, Finset.sum_insert hnot, mul_add]
    ring
  rw [densityUpperBound_def, densityUpperBound_def, hL_step, htail_step]
  have hmul_le := mul_le_mul_of_nonneg_left
    (diff_div_smoothSeq_le_inv S (N + 1)) (coprimeDensity_pos hS).le
  linarith

/-- Nested computable bounds around $\alpha_S$:
$$L_{S,N} \le L_{S,N+1} \le \alpha_S \le U_{S,N+1} \le U_{S,N}.$$ -/
theorem densityBounds_nested {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (N : ℕ) :
    densityLowerBound S N ≤ densityLowerBound S (N + 1) ∧
      densityLowerBound S (N + 1) ≤ densityConst S ∧
      densityConst S ≤ densityUpperBound S (N + 1) ∧
      densityUpperBound S (N + 1) ≤ densityUpperBound S N :=
  ⟨densityLowerBound_mono_step hS hS_ne N,
    densityLowerBound_le_densityConst hS hS_ne (N + 1),
    densityConst_le_densityUpperBound hS hS_ne (N + 1),
    densityUpperBound_anti_step hS hS_ne N⟩

/-- Exact width formula for the nested intervals:
$U_{S,N} - L_{S,N} = c_S \sum_{k > N} 1 / d^{(S)}_k$. -/
theorem densityUpperBound_sub_lowerBound (S : Finset ℕ) (N : ℕ) :
    densityUpperBound S N - densityLowerBound S N =
      coprimeDensity S * ∑' k : ℕ, if N < k then ((smoothSeq S k : ℝ))⁻¹ else 0 := by
  rw [densityUpperBound_def]; ring

/-- Expression of the interval width in terms of the reciprocal tail $T_S$:
$U_{S,N} - L_{S,N} = c_S T_S(d^{(S)}_N)$. -/
theorem densityUpperBound_sub_lowerBound_eq_reciprocalTail {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hS_ne : S.Nonempty) (N : ℕ) :
    densityUpperBound S N - densityLowerBound S N =
      coprimeDensity S * reciprocalTail S (smoothSeq S N) := by
  rw [densityUpperBound_sub_lowerBound, reciprocalTail_smoothSeq hS hS_ne N]

end NestedBounds

end Papers.arxiv_2604_15515
