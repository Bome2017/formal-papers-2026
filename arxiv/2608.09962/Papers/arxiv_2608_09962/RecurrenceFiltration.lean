module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Singh, "Fixed-Lowering
   $\mathfrak{sl}_2$-Triples for Laurent-Shift Operators: Exact Stencil Endpoints and Recurrence
   Locality", arXiv:2608.09962, https://arxiv.org/abs/2608.09962. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09962.Eigenbasis
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Degree-Side Recurrence and Exact Lower Bandwidth

This module formalizes the first part of Section 5 of Kyle Singh, *Fixed-lowering
$\mathfrak{sl}_2$-triples for Laurent-shift operators: exact stencil endpoints and recurrence
locality* (`arXiv:2608.09962`).

## Main definitions

* `Papers.«arxiv-2608.09962».degreeRecurrenceSeries` and
  `Papers.«arxiv-2608.09962».degreeRecurrenceCoeff`: the formal power series
  $h(D) = (1 + D) g(D) = S g(S) = \sum_{k=0}^{\infty} h_k D^k$ (`eq:h-def`).
* `Papers.«arxiv-2608.09962».laurentToRatFunc`: the canonical embedding
  $\mathbb{K}[S, S^{-1}] \hookrightarrow \mathbb{K}(S)$.
* `Papers.«arxiv-2608.09962».HasLowerBandwidthBound` and
  `Papers.«arxiv-2608.09962».exactLowerBandwidth`: uniform lower recurrence bandwidth $r$ of a
  polynomial sequence (`def:bandwidth`).

## Main statements

* `Papers.«arxiv-2608.09962».mem_range_toLaurent_iff`,
  `Papers.«arxiv-2608.09962».laurentToSeriesD_mem_range_aeval_X_iff`, and
  `Papers.«arxiv-2608.09962».range_laurentToRatFunc_inter_range_aeval_sub_one` (`lem:intersection`).
* `Papers.«arxiv-2608.09962».eigenPoly_mul_X`,
  `Papers.«arxiv-2608.09962».exactLowerBandwidth_eigenPoly_lt_top_iff`, and
  `Papers.«arxiv-2608.09962».exactLowerBandwidth_eigenPoly_cases` (`thm:recurrence`,
  `eq:degree-recurrence`, `eq:finite-band-condition`).
* `Papers.«arxiv-2608.09962».numerical_bandwidth_tfae` and
  `Papers.«arxiv-2608.09962».numerical_bandwidth_endpoints` (`thm:numerical-bandwidth`,
  `eq:numerical-bandwidth`).

## Source correspondence

* `eq:h-def`, `lem:intersection`, `def:bandwidth`, `thm:recurrence`, `eq:degree-recurrence`,
  `eq:finite-band-condition`, `thm:numerical-bandwidth`, `eq:numerical-bandwidth` in
  `main-3.tex` (`arXiv:2608.09962`).
-/

public noncomputable section

namespace Papers.arxiv_2608_09962

open Polynomial LaurentPolynomial
open scoped PowerSeries

section DegreeRecurrenceSeries

variable {K : Type*} [CommRing K]

/-- The formal power series $h(D) = (1 + D) g(D) = S g(S) \in \mathbb{K}[[D]]$ governing the
degree-side recurrence (`eq:h-def`). -/
@[expose] def degreeRecurrenceSeries (g : K[T;T⁻¹]) : PowerSeries K :=
  laurentToSeriesD (LaurentPolynomial.T 1 * g)

/-- The $k$th Taylor coefficient $h_k = [D^k] h(D)$ of $h(D) = (1 + D) g(D) = S g(S)$
(`eq:h-def`). -/
@[expose] def degreeRecurrenceCoeff (g : K[T;T⁻¹]) (k : ℕ) : K :=
  PowerSeries.coeff k (degreeRecurrenceSeries g)

theorem degreeRecurrenceSeries_def (g : K[T;T⁻¹]) :
    degreeRecurrenceSeries g = laurentToSeriesD (LaurentPolynomial.T 1 * g) := rfl

@[simp]
theorem degreeRecurrenceCoeff_apply (g : K[T;T⁻¹]) (k : ℕ) :
    degreeRecurrenceCoeff g k = PowerSeries.coeff k (degreeRecurrenceSeries g) := rfl

lemma degreeRecurrenceSeries_eq_one_add_X_mul (g : K[T;T⁻¹]) :
    degreeRecurrenceSeries g = (1 + PowerSeries.X) * laurentToSeriesD g := by
  rw [degreeRecurrenceSeries_def, map_mul, laurentToSeriesD_T_one]

@[simp]
lemma degreeRecurrenceSeries_zero : degreeRecurrenceSeries (0 : K[T;T⁻¹]) = 0 := by
  rw [degreeRecurrenceSeries_def, mul_zero, map_zero]

lemma degreeRecurrenceCoeff_zero (k : ℕ) : degreeRecurrenceCoeff (0 : K[T;T⁻¹]) k = 0 := by
  simp

end DegreeRecurrenceSeries

section IntersectionRing

variable {K : Type*} [CommRing K]

private lemma coeff_toLaurent_of_neg (f : K[X]) {j : ℤ} (hj : j < 0) :
    (Polynomial.toLaurent f).coeff j = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq, add_zero]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (n : ℤ) a) j = 0
    rw [Finsupp.single_apply, ite_eq_right_iff]; intro h; omega

/-- Coefficient of a finite sum of Laurent polynomials. -/
lemma laurent_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K[T;T⁻¹]) (j : ℤ) :
    (∑ i ∈ s, f i).coeff j = ∑ i ∈ s, (f i).coeff j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply, ih]

/-- Coefficient shift under left multiplication by $S^n$:
$(S^n g)_j = g_{j - n}$. -/
lemma coeff_T_mul (n : ℤ) (g : K[T;T⁻¹]) (j : ℤ) :
    (LaurentPolynomial.T n * g).coeff j = g.coeff (j - n) := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, hp, hq]
  | C_mul_T m c =>
    rw [mul_left_comm, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (n + m) c) j = (Finsupp.single m c) (j - n)
    simp only [Finsupp.single_apply]
    split_ifs with h1 h2 h2 <;> first | omega | rfl

/-- Minimum and maximum exponent bounds for the support of a nonzero Laurent polynomial. -/
lemma exists_laurent_support_bounds {g : K[T;T⁻¹]} (hg0 : g ≠ 0) :
    ∃ p q : ℤ, g.coeff.support ⊆ Finset.Icc p q ∧ g.coeff p ≠ 0 ∧ g.coeff q ≠ 0 := by
  classical
  have hne : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun hc0 ↦ hg0 (by ext k; rw [hc0]; rfl)
  exact ⟨g.coeff.support.min' hne, g.coeff.support.max' hne,
    fun i hi ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩,
    Finsupp.mem_support_iff.mp (Finset.min'_mem _ _),
    Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)⟩

/-- A Laurent polynomial $g(S) \in \mathbb{K}[S, S^{-1}]$ lies in $\mathbb{K}[S]$ if and only if
it has no negative power of $S$ (`lem:intersection`). -/
theorem mem_range_toLaurent_iff (g : K[T;T⁻¹]) :
    g ∈ Set.range (Polynomial.toLaurent : K[X] →+* K[T;T⁻¹]) ↔
      ∀ j : ℤ, j < 0 → g.coeff j = 0 := by
  classical
  refine ⟨?_, fun hneg ↦ ?_⟩
  · rintro ⟨f, rfl⟩ j hj; exact coeff_toLaurent_of_neg f hj
  let s : Finset ℕ := g.coeff.support.preimage Int.ofNat Int.ofNat_injective.injOn
  refine ⟨∑ n ∈ s, Polynomial.monomial n (g.coeff n), ?_⟩
  ext j; rw [map_sum, laurent_coeff_finset_sum]
  rcases le_or_gt 0 j with hj0 | hjneg
  · lift j to ℕ using hj0
    simp only [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
    change ∑ m ∈ s, (Finsupp.single (m : ℤ) (g.coeff m)) (j : ℤ) = g.coeff j
    simp only [Finsupp.single_apply, Nat.cast_inj, Finset.sum_ite_eq' s j]
    split_ifs with hj
    · rfl
    · simp only [s, Finset.mem_preimage, Int.ofNat_eq_natCast, Finsupp.mem_support_iff,
        not_not] at hj
      exact hj.symm
  · rw [hneg _ hjneg]; exact Finset.sum_eq_zero fun m _ ↦ coeff_toLaurent_of_neg _ hjneg

private lemma coeff_aeval_powerSeries_X (f : K[X]) (k : ℕ) :
    PowerSeries.coeff k (Polynomial.aeval (PowerSeries.X : PowerSeries K) f) = f.coeff k := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, Polynomial.coeff_monomial, smul_eq_mul]
    by_cases h : n = k
    · subst h; simp
    · simp [Ne.symm h]

private lemma laurentToSeriesD_toLaurent (f : K[X]) :
    laurentToSeriesD (Polynomial.toLaurent f) =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (f.comp (Polynomial.X + 1)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.add_comp, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, LaurentPolynomial.C_eq_algebraMap, ← Algebra.smul_def,
      map_smul, Polynomial.monomial_comp, Polynomial.C_eq_algebraMap, ← Algebra.smul_def,
      map_smul]
    congr 1
    have hTn : (LaurentPolynomial.T (n : ℤ) : K[T;T⁻¹]) = (LaurentPolynomial.T 1) ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, LaurentPolynomial.T_add, pow_succ, ih]
    rw [hTn, map_pow, laurentToSeriesD_T_one, map_pow, map_add, Polynomial.aeval_X, map_one,
      add_comm]

end IntersectionRing

section IntersectionField

/-- A Laurent polynomial $g(S) \in \mathbb{K}[S, S^{-1}]$ expands as a polynomial in $D = S - 1$
if and only if $g$ has no negative power of $S$ (`lem:intersection`). -/
theorem laurentToSeriesD_mem_range_aeval_X_iff {K : Type*} [Field K] [CharZero K]
    (g : K[T;T⁻¹]) :
    laurentToSeriesD g ∈
        Set.range (Polynomial.aeval (PowerSeries.X : PowerSeries K) : K[X] →ₐ[K] PowerSeries K) ↔
      ∀ j : ℤ, j < 0 → g.coeff j = 0 := by
  rw [← mem_range_toLaurent_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    refine ⟨q.comp (Polynomial.X - 1), laurentToSeriesD_injective ?_⟩
    rw [laurentToSeriesD_toLaurent, Polynomial.comp_assoc, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.one_comp, add_sub_cancel_right, Polynomial.comp_X, hq]
  · rintro ⟨f, rfl⟩
    exact ⟨f.comp (Polynomial.X + 1), (laurentToSeriesD_toLaurent f).symm⟩

/-- Canonical embedding $\mathbb{K}[S, S^{-1}] \hookrightarrow \mathbb{K}(S)$ sending
$S \mapsto X \in \mathrm{RatFunc}\,\mathbb{K}$. -/
def laurentToRatFunc (K : Type*) [Field K] : K[T;T⁻¹] →+* RatFunc K :=
  LaurentPolynomial.eval₂ (algebraMap K (RatFunc K)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

@[simp]
lemma laurentToRatFunc_C {K : Type*} [Field K] (c : K) :
    laurentToRatFunc K (LaurentPolynomial.C c) = RatFunc.C c := by
  rw [laurentToRatFunc, LaurentPolynomial.eval₂_C, RatFunc.algebraMap_eq_C]

@[simp]
lemma laurentToRatFunc_T {K : Type*} [Field K] (j : ℤ) :
    laurentToRatFunc K (LaurentPolynomial.T j) = (RatFunc.X : RatFunc K) ^ j := by
  rw [laurentToRatFunc, LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

private lemma laurentToRatFunc_toLaurent {K : Type*} [Field K] (f : K[X]) :
    laurentToRatFunc K (Polynomial.toLaurent f) = algebraMap K[X] (RatFunc K) f := by
  rw [laurentToRatFunc, LaurentPolynomial.eval₂_toLaurent,
    Units.val_mk0, ← Polynomial.aeval_def, RatFunc.aeval_X_left_eq_algebraMap]

/-- Inside $\mathbb{K}(S)$, the intersection $\mathbb{K}[S, S^{-1}] \cap \mathbb{K}[D]$ with
$D = S - 1$ equals $\mathbb{K}[S]$ (`lem:intersection`). -/
theorem range_laurentToRatFunc_inter_range_aeval_sub_one (K : Type*) [Field K] :
    Set.range (laurentToRatFunc K) ∩
      Set.range (Polynomial.aeval (RatFunc.X - 1 : RatFunc K) : K[X] →ₐ[K] RatFunc K) =
    Set.range (algebraMap K[X] (RatFunc K)) := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨q, hq⟩⟩
    refine ⟨q.comp (Polynomial.X - 1), ?_⟩
    rw [← RatFunc.aeval_X_left_eq_algebraMap, Polynomial.aeval_comp, Polynomial.aeval_sub,
      Polynomial.aeval_X, map_one, hq]
  · rintro ⟨f, rfl⟩
    refine ⟨⟨Polynomial.toLaurent f, laurentToRatFunc_toLaurent f⟩, ⟨f.comp (Polynomial.X + 1), ?_⟩⟩
    rw [Polynomial.aeval_comp, Polynomial.aeval_add, Polynomial.aeval_X, map_one,
      sub_add_cancel, RatFunc.aeval_X_left_eq_algebraMap]

end IntersectionField

section BandwidthDefinitions

variable {K : Type*} [CommRing K]

/-- A polynomial sequence $\{p_n\}_{n \ge 0}$ has uniform lower bandwidth bounded by
$r \in \mathbb{N}$ if $x p_n \in \mathrm{span}_{\mathbb{K}}\{p_{n+1}, p_n, \dots, p_{n-r}\}$
for every $n \ge 0$ (`def:bandwidth`). -/
@[expose] def HasLowerBandwidthBound (p : ℕ → K[X]) (r : ℕ) : Prop :=
  ∀ n : ℕ, Polynomial.X * p n ∈ Submodule.span K (p '' {m : ℕ | m ≤ n + 1 ∧ n ≤ m + r})

/-- The exact uniform lower bandwidth $r \in \mathbb{Z}_{\ge 0} \cup \{\infty\}$ of a polynomial
sequence $\{p_n\}_{n \ge 0}$ (`def:bandwidth`). -/
@[expose] def exactLowerBandwidth (p : ℕ → K[X]) : ℕ∞ :=
  sInf ((↑) '' {r : ℕ | HasLowerBandwidthBound p r})

theorem hasLowerBandwidthBound_def (p : ℕ → K[X]) (r : ℕ) :
    HasLowerBandwidthBound p r ↔
      ∀ n : ℕ, Polynomial.X * p n ∈ Submodule.span K (p '' {m : ℕ | m ≤ n + 1 ∧ n ≤ m + r}) :=
  Iff.rfl

lemma exactLowerBandwidth_def (p : ℕ → K[X]) :
    exactLowerBandwidth p = sInf ((↑) '' {r : ℕ | HasLowerBandwidthBound p r}) :=
  rfl

lemma HasLowerBandwidthBound.mono {p : ℕ → K[X]} {r₁ r₂ : ℕ}
    (h : HasLowerBandwidthBound p r₁) (hle : r₁ ≤ r₂) :
    HasLowerBandwidthBound p r₂ := fun n ↦ by
  refine Submodule.span_mono (Set.image_mono fun m hm ↦ ?_) (h n)
  rw [Set.mem_ofPred_eq] at hm ⊢
  exact ⟨hm.1, by omega⟩

theorem exactLowerBandwidth_le_iff {p : ℕ → K[X]} {r : ℕ} :
    exactLowerBandwidth p ≤ (r : ℕ∞) ↔ HasLowerBandwidthBound p r := by
  classical
  let S : Set ℕ := {k : ℕ | HasLowerBandwidthBound p k}
  rw [exactLowerBandwidth_def]
  refine ⟨fun hle ↦ ?_, fun hr ↦ sInf_le (Set.mem_image_of_mem _ hr)⟩
  by_cases hne : S.Nonempty
  · have hinf_le : ((sInf S : ℕ) : ℕ∞) ≤ (r : ℕ∞) := by
      refine le_trans (le_sInf fun x hx ↦ ?_) hle
      obtain ⟨k, hk, rfl⟩ := hx
      exact Nat.cast_le.mpr (Nat.sInf_le hk)
    exact (Nat.sInf_mem hne).mono (Nat.cast_le.mp hinf_le)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hemp : ((↑) '' S : Set ℕ∞) = ∅ := by simp [hne]
    change sInf ((↑) '' S) ≤ (r : ℕ∞) at hle
    rw [hemp, sInf_empty] at hle; simp at hle

theorem exactLowerBandwidth_eq_top_iff {p : ℕ → K[X]} :
    exactLowerBandwidth p = ⊤ ↔ ∀ r : ℕ, ¬ HasLowerBandwidthBound p r := by
  refine ⟨fun htop r hr ↦ ?_, fun hall ↦ ?_⟩
  · have hle := exactLowerBandwidth_le_iff.mpr hr; rw [htop] at hle; simp at hle
  · have hemp : ((↑) '' {r : ℕ | HasLowerBandwidthBound p r} : Set ℕ∞) = ∅ := by
      ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_exists, not_and]; intro r hr _; exact hall r hr
    rw [exactLowerBandwidth_def, hemp, sInf_empty]

theorem exactLowerBandwidth_eq_iff {p : ℕ → K[X]} {r : ℕ} :
    exactLowerBandwidth p = (r : ℕ∞) ↔
      HasLowerBandwidthBound p r ∧ ∀ r' : ℕ, r' < r → ¬ HasLowerBandwidthBound p r' := by
  refine ⟨fun heq ↦ ⟨exactLowerBandwidth_le_iff.mp (le_of_eq heq), fun r' hlt hr' ↦ ?_⟩,
    fun ⟨hr, hmin⟩ ↦ ?_⟩
  · have hle := exactLowerBandwidth_le_iff.mpr hr'; rw [heq, Nat.cast_le] at hle; omega
  · refine le_antisymm (exactLowerBandwidth_le_iff.mpr hr) ?_
    rw [exactLowerBandwidth_def]
    refine le_sInf fun x hx ↦ ?_
    obtain ⟨r', hr', rfl⟩ := hx
    rw [Nat.cast_le]; by_contra hlt; push Not at hlt; exact hmin r' hlt hr'

theorem exactLowerBandwidth_eq_zero_iff {p : ℕ → K[X]} :
    exactLowerBandwidth p = 0 ↔ HasLowerBandwidthBound p 0 := by
  simpa using (exactLowerBandwidth_eq_iff (p := p) (r := 0))

end BandwidthDefinitions

section DegreeRecurrenceTheorem

variable {K : Type*} [Field K] [CharZero K]

/-- Action of $D^k$ on the eigenbasis $p_n$ for $k \le n$. -/
lemma evalPolyHom_opD_pow_eigenPoly (g : K[T;T⁻¹]) :
    ∀ {k n : ℕ}, k ≤ n →
      ((evalPolyHom (opD : LaurentShiftAlg K)) ^ k) (eigenPoly g n) =
        (n.descFactorial k : K) • eigenPoly g (n - k)
  | 0, n, _ => by simp
  | k + 1, n, hkn => by
    rw [pow_succ', mul_apply_eq_comp, evalPolyHom_opD_pow_eigenPoly g (Nat.le_of_succ_le hkn),
      map_smul, evalPolyHom_opD_eigenPoly, smul_smul, Nat.sub_sub, Nat.descFactorial_succ,
      Nat.cast_mul, mul_comm]

/-- Degree-side recurrence satisfied by the polynomial eigenbasis $\{p_n\}$ (`thm:recurrence`,
`eq:degree-recurrence`). -/
theorem eigenPoly_mul_X (g : K[T;T⁻¹]) (n : ℕ) :
    Polynomial.X * eigenPoly g n =
      eigenPoly g (n + 1) + ((n : K) - degreeRecurrenceCoeff g 0) • eigenPoly g n -
        ∑ k ∈ Finset.Icc 1 n,
          (degreeRecurrenceCoeff g k * (n.descFactorial k : K)) • eigenPoly g (n - k) := by
  have hx_decomp : (polyC Polynomial.X : LaurentShiftAlg K) =
      (opX + laurentEmbed g) * (opD + 1) - laurentEmbed (LaurentPolynomial.T 1 * g) := by
    have hshift : (opD : LaurentShiftAlg K) + 1 = laurentEmbed (LaurentPolynomial.T 1) := by
      rw [opD_def, laurentEmbed_T]; abel
    have hcomm : laurentEmbed g * (opD + 1) = laurentEmbed (LaurentPolynomial.T 1 * g) := by
      rw [hshift, ← map_mul, mul_comm]
    rw [← hcomm, opX_def]
    calc (polyC Polynomial.X : LaurentShiftAlg K)
        = polyX * (shiftS (-1) * shiftS 1) := by rw [← polyX_def]; simp
      _ = (polyX * shiftS (-1)) * (opD + 1) := by rw [mul_assoc]; congr 1; rw [opD_def]; abel
      _ = _ := by noncomm_ring
  have h1 := congrArg (fun T : LaurentShiftAlg K ↦ evalPolyHom T (eigenPoly g n)) hx_decomp
  rw [evalPolyHom_polyC, map_sub, map_mul, LinearMap.sub_apply, mul_apply_eq_comp,
    map_add evalPolyHom (opD : LaurentShiftAlg K) 1, map_one, LinearMap.add_apply,
    one_apply_eq_self, evalPolyHom_opD_eigenPoly, LinearMap.map_add, map_smul] at h1
  have hterm_n : (n : K) • evalPolyHom (opX + laurentEmbed g) (eigenPoly g (n - 1)) =
      (n : K) • eigenPoly g n := by
    rcases n with _ | m
    · simp
    · rw [Nat.add_sub_cancel, evalPolyHom_opY_eigenPoly]
  rw [hterm_n, evalPolyHom_opY_eigenPoly] at h1
  have hh_action : evalPolyHom (laurentEmbed (LaurentPolynomial.T 1 * g)) (eigenPoly g n) =
      degreeRecurrenceCoeff g 0 • eigenPoly g n +
        ∑ k ∈ Finset.Icc 1 n,
          (degreeRecurrenceCoeff g k * (n.descFactorial k : K)) • eigenPoly g (n - k) := by
    rw [← evalSeriesDHom_laurentToSeriesD, ← degreeRecurrenceSeries_def, evalSeriesDHom_apply,
      eigenPoly_natDegree, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ n))]
    have hsdiff : (Finset.range (n + 1)).erase 0 = Finset.Icc 1 n := by
      ext k; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hsdiff, pow_zero, one_apply_eq_self, degreeRecurrenceCoeff_apply]
    refine congrArg (degreeRecurrenceCoeff g 0 • eigenPoly g n + ·)
      (Finset.sum_congr rfl fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    rw [evalPolyHom_opD_pow_eigenPoly g hk.2, smul_smul, degreeRecurrenceCoeff_apply]
  rw [hh_action] at h1
  rw [h1, sub_smul]; abel

omit [CharZero K] in
/-- Coefficient of a finite sum of polynomials. -/
lemma poly_coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Polynomial.coeff_add, ih]

/-- Linear independence of the eigenpolynomial basis $\{p_n\}_{n \ge 0}$. -/
lemma eigenPoly_linear_indep (g : K[T;T⁻¹]) :
    ∀ (d : ℕ) (c : ℕ → K),
      (∑ m ∈ Finset.range (d + 1), c m • eigenPoly g m = 0) →
      ∀ m ≤ d, c m = 0
  | 0, c, hsum, m, hm => by
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm; subst hm0
    rw [Finset.range_one, Finset.sum_singleton, eigenPoly_zero] at hsum
    simpa using congrArg (fun u : K[X] ↦ u.coeff 0) hsum
  | d + 1, c, hsum, m, hm => by
    have htop : c (d + 1) = 0 := by
      have hcoeff := congrArg (fun u : K[X] ↦ u.coeff (d + 1)) hsum
      rw [Finset.sum_range_succ, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_zero] at hcoeff
      have hlt_zero : (∑ x ∈ Finset.range (d + 1), c x • eigenPoly g x).coeff (d + 1) = 0 := by
        rw [poly_coeff_finset_sum]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        rw [Finset.mem_range] at hx
        rw [AddMonoidAlgebra.coeff_smul_apply,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [eigenPoly_natDegree]; omega),
          smul_zero]
      have hlead : (eigenPoly g (d + 1)).coeff (d + 1) = 1 := by
        have h := (eigenPoly_monic g (d + 1)).coeff_natDegree; rwa [eigenPoly_natDegree] at h
      rwa [hlt_zero, zero_add, hlead, smul_eq_mul, mul_one] at hcoeff
    rcases Nat.of_le_succ hm with hle | rfl
    · rw [Finset.sum_range_succ, htop, zero_smul, add_zero] at hsum
      exact eigenPoly_linear_indep g d c hsum m hle
    · exact htop

/-- Span membership criterion for expansions in the eigenpolynomial basis. -/
lemma mem_span_eigenPoly_Icc_iff (g : K[T;T⁻¹]) {a b N : ℕ} (hb : b ≤ N)
    (c : ℕ → K) :
    (∑ m ∈ Finset.range (N + 1), c m • eigenPoly g m) ∈
      Submodule.span K (eigenPoly g '' {m : ℕ | a ≤ m ∧ m ≤ b}) ↔
    ∀ m ≤ N, m < a ∨ b < m → c m = 0 := by
  classical
  refine ⟨fun hmem ↦ ?_, fun hzero ↦ ?_⟩
  · have himg : eigenPoly g '' {m : ℕ | a ≤ m ∧ m ≤ b} =
        ↑((Finset.Icc a b).image (eigenPoly g)) := by ext p; simp
    rw [himg, Finset.coe_image, Finsupp.mem_span_image_iff_linearCombination] at hmem
    obtain ⟨l, hl_supp, hl_eq⟩ := hmem
    let d : ℕ → K := fun m ↦ if m ∈ Finset.Icc a b then l m else 0
    have hl_mem : ∀ m ∈ l.support, m ∈ Finset.Icc a b := fun m hm ↦
      Finset.mem_coe.mp ((Finsupp.mem_supported K l).mp hl_supp hm)
    have hd_sum : ∑ m ∈ Finset.range (N + 1), d m • eigenPoly g m =
        ∑ m ∈ Finset.range (N + 1), c m • eigenPoly g m := by
      calc ∑ m ∈ Finset.range (N + 1), d m • eigenPoly g m
          = ∑ m ∈ Finset.Icc a b, d m • eigenPoly g m := by
            symm
            refine Finset.sum_subset (fun m hm ↦ ?_) fun m _ hm ↦ ?_
            · rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
            · simp only [d, hm, ↓reduceIte, zero_smul]
        _ = ∑ m ∈ Finset.Icc a b, l m • eigenPoly g m := by
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            simp only [d, hm, ↓reduceIte]
        _ = (Finsupp.linearCombination K (eigenPoly g)) l := by
            rw [Finsupp.linearCombination_apply, Finsupp.sum]
            refine (Finset.sum_subset (fun m hm ↦ hl_mem m hm) fun m _ hm ↦ ?_).symm
            rw [Finsupp.notMem_support_iff.mp hm, zero_smul]
        _ = ∑ m ∈ Finset.range (N + 1), c m • eigenPoly g m := hl_eq
    have hdiff : ∑ m ∈ Finset.range (N + 1), (d m - c m) • eigenPoly g m = 0 := by
      simp_rw [sub_smul]; rw [Finset.sum_sub_distrib, hd_sum, sub_self]
    intro m hm hnot
    have h0 := eigenPoly_linear_indep g N (fun i ↦ d i - c i) hdiff m hm
    have hdm : d m = 0 := by simp only [d, Finset.mem_Icc]; rw [ite_eq_right_iff]; intro h; omega
    rw [hdm, zero_sub, neg_eq_zero] at h0; exact h0
  · have hsum_eq : ∑ m ∈ Finset.range (N + 1), c m • eigenPoly g m =
        ∑ m ∈ Finset.Icc a b, c m • eigenPoly g m := by
      refine (Finset.sum_subset (fun m hm ↦ ?_) fun m hm hnot ↦ ?_).symm
      · rw [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
      · rw [Finset.mem_range] at hm; rw [Finset.mem_Icc] at hnot
        rw [hzero m (Nat.lt_succ_iff.mp hm) (by omega), zero_smul]
    rw [hsum_eq]
    refine Submodule.sum_mem _ fun m hm ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ?_, rfl⟩)
    simpa [Finset.mem_Icc] using hm

/-- Characterization of uniform lower bandwidth $r$ in terms of the vanishing of Taylor
coefficients $h_k = 0$ for $k > r$. -/
theorem hasLowerBandwidthBound_eigenPoly_iff (g : K[T;T⁻¹]) (r : ℕ) :
    HasLowerBandwidthBound (eigenPoly g) r ↔
      ∀ k : ℕ, r < k → degreeRecurrenceCoeff g k = 0 := by
  refine ⟨fun hbw k hk ↦ ?_, fun hzero n ↦ ?_⟩
  · have hmem := hbw k
    let c : ℕ → K := fun m ↦
      if m = k + 1 then 1
      else if m = k then (k : K) - degreeRecurrenceCoeff g 0
      else -(degreeRecurrenceCoeff g (k - m) * (k.descFactorial (k - m) : K))
    have hexp : Polynomial.X * eigenPoly g k =
        ∑ m ∈ Finset.range (k + 2), c m • eigenPoly g m := by
      rw [eigenPoly_mul_X g k, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [c, ↓reduceIte, show k ≠ k + 1 by omega, one_smul]
      have hsum_k : ∑ m ∈ Finset.range k,
          (if m = k + 1 then (1 : K)
           else if m = k then (k : K) - degreeRecurrenceCoeff g 0
           else -(degreeRecurrenceCoeff g (k - m) * (k.descFactorial (k - m) : K))) •
            eigenPoly g m =
          -(∑ j ∈ Finset.Icc 1 k,
            (degreeRecurrenceCoeff g j * (k.descFactorial j : K)) • eigenPoly g (k - j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun m _ ↦ k - m) ?_ ?_ ?_ ?_
        · intro m hm; rw [Finset.mem_range] at hm; rw [Finset.mem_Icc]; omega
        · intro m₁ hm₁ m₂ hm₂ heq; rw [Finset.mem_range] at hm₁ hm₂; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          refine ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro m hm; rw [Finset.mem_range] at hm
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), neg_smul,
            Nat.sub_sub_self (by omega)]
      rw [hsum_k]; abel
    have hset : {m : ℕ | m ≤ k + 1 ∧ k ≤ m + r} = {m : ℕ | k - r ≤ m ∧ m ≤ k + 1} := by
      ext m; simp only [Set.mem_ofPred_eq]; omega
    rw [hexp, hset, mem_span_eigenPoly_Icc_iff g (N := k + 1) le_rfl c] at hmem
    have hc0 := hmem 0 (Nat.zero_le _) (Or.inl (by omega))
    simp only [c, show (0 : ℕ) ≠ k + 1 by omega, ↓reduceIte, show (0 : ℕ) ≠ k by omega,
      Nat.sub_zero, Nat.descFactorial_self, neg_eq_zero, mul_eq_zero] at hc0
    exact hc0.resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  · rw [eigenPoly_mul_X g n]
    refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)) ?_
    · exact Submodule.subset_span ⟨n + 1, ⟨le_rfl, by omega⟩, rfl⟩
    · exact Submodule.subset_span ⟨n, ⟨by omega, by omega⟩, rfl⟩
    · refine Submodule.sum_mem _ fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      by_cases hkr : r < k
      · rw [hzero k hkr, zero_mul, zero_smul]; exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n - k, ⟨by omega, by omega⟩, rfl⟩)

/-- Finite-bandwidth characterization (`thm:recurrence`, `eq:finite-band-condition`): the eigenbasis
has finite lower bandwidth if and only if $g(S) \in S^{-1}\mathbb{K}[S]$. -/
theorem exactLowerBandwidth_eigenPoly_lt_top_iff (g : K[T;T⁻¹]) :
    exactLowerBandwidth (eigenPoly g) < ⊤ ↔ ∀ j : ℤ, j < -1 → g.coeff j = 0 := by
  have hlt : exactLowerBandwidth (eigenPoly g) < ⊤ ↔
      ∃ r : ℕ, HasLowerBandwidthBound (eigenPoly g) r := by
    rw [lt_top_iff_ne_top, ne_eq, exactLowerBandwidth_eq_top_iff, not_forall]; simp only [not_not]
  rw [hlt]
  have hpoly : (∃ r : ℕ, ∀ k : ℕ, r < k → degreeRecurrenceCoeff g k = 0) ↔
      degreeRecurrenceSeries g ∈
        Set.range (Polynomial.aeval (PowerSeries.X : PowerSeries K) :
          K[X] →ₐ[K] PowerSeries K) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨r, hr⟩
      refine ⟨∑ k ∈ Finset.range (r + 1), Polynomial.monomial k (degreeRecurrenceCoeff g k), ?_⟩
      ext k
      rw [coeff_aeval_powerSeries_X, poly_coeff_finset_sum]
      simp only [Polynomial.coeff_monomial, Finsupp.single_apply,
        Finset.sum_ite_eq' (Finset.range (r + 1)) k]
      split_ifs with hk
      · rfl
      · rw [Finset.mem_range, not_lt] at hk; exact (hr k hk).symm
    · rintro ⟨f, hf⟩
      refine ⟨f.natDegree, fun k hk ↦ ?_⟩
      rw [degreeRecurrenceCoeff_apply, ← hf, coeff_aeval_powerSeries_X,
        Polynomial.coeff_eq_zero_of_natDegree_lt hk]
  calc (∃ r : ℕ, HasLowerBandwidthBound (eigenPoly g) r)
      ↔ ∃ r : ℕ, ∀ k : ℕ, r < k → degreeRecurrenceCoeff g k = 0 := by
        simp_rw [hasLowerBandwidthBound_eigenPoly_iff]
    _ ↔ degreeRecurrenceSeries g ∈
          Set.range (Polynomial.aeval (PowerSeries.X : PowerSeries K) :
            K[X] →ₐ[K] PowerSeries K) := hpoly
    _ ↔ ∀ j : ℤ, j < 0 → (LaurentPolynomial.T 1 * g).coeff j = (0 : K) := by
        rw [degreeRecurrenceSeries_def]
        exact laurentToSeriesD_mem_range_aeval_X_iff (LaurentPolynomial.T 1 * g)
    _ ↔ ∀ j : ℤ, j < -1 → g.coeff j = 0 := by
        refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
        · have h1 := h (j + 1) (by omega); rwa [coeff_T_mul, add_sub_cancel_right] at h1
        · rw [coeff_T_mul]; exact h (j - 1) (by omega)

/-- Equivalent Laurent factorization $g(S) \in S^{-1}\mathbb{K}[S]$ for finite lower bandwidth
(`eq:finite-band-condition`). -/
theorem exactLowerBandwidth_eigenPoly_lt_top_iff_exists_poly (g : K[T;T⁻¹]) :
    exactLowerBandwidth (eigenPoly g) < ⊤ ↔
      ∃ f : K[X], g = LaurentPolynomial.T (-1) * Polynomial.toLaurent f := by
  rw [exactLowerBandwidth_eigenPoly_lt_top_iff]
  refine ⟨fun hneg ↦ ?_, fun ⟨f, hf⟩ j hj ↦ ?_⟩
  · have h1 : ∀ j : ℤ, j < 0 → (LaurentPolynomial.T 1 * g).coeff j = 0 := fun j hj ↦ by
      rw [coeff_T_mul]; exact hneg (j - 1) (by omega)
    obtain ⟨f, hf⟩ := (mem_range_toLaurent_iff (LaurentPolynomial.T 1 * g)).mpr h1
    refine ⟨f, ?_⟩
    have hmul := congrArg (LaurentPolynomial.T (-1) * ·) hf
    rwa [← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
      one_mul, eq_comm] at hmul
  · rw [hf, coeff_T_mul]; exact coeff_toLaurent_of_neg f (by omega)

/-- Exact lower bandwidth trichotomy for a nonzero Laurent shear $g(S) = \sum_{j=p}^q c_j S^j$
with $c_p c_q \ne 0$ (`thm:recurrence`, parts `(a)`, `(b)`, `(c)`). -/
theorem exactLowerBandwidth_eigenPoly_cases {g : K[T;T⁻¹]} {p q : ℤ}
    (hsupp : g.coeff.support ⊆ Finset.Icc p q) (hp : g.coeff p ≠ 0) (hq : g.coeff q ≠ 0) :
    (p < -1 → exactLowerBandwidth (eigenPoly g) = ⊤) ∧
    (-1 ≤ p ∧ q = -1 →
      exactLowerBandwidth (eigenPoly g) = 0 ∧
      ∀ n : ℕ, Polynomial.X * eigenPoly g n =
        eigenPoly g (n + 1) + ((n : K) - g.coeff (-1)) • eigenPoly g n) ∧
    (-1 ≤ p ∧ 0 ≤ q →
      exactLowerBandwidth (eigenPoly g) = ((q + 1).toNat : ℕ∞) ∧
      ∀ n : ℕ, (q + 1).toNat ≤ n →
        Polynomial.X * eigenPoly g n =
          eigenPoly g (n + 1) + ((n : K) - degreeRecurrenceCoeff g 0) • eigenPoly g n -
            ∑ k ∈ Finset.Icc 1 (q + 1).toNat,
              (degreeRecurrenceCoeff g k * (n.descFactorial k : K)) • eigenPoly g (n - k) ∧
        -(degreeRecurrenceCoeff g (q + 1).toNat *
            (n.descFactorial (q + 1).toNat : K)) =
          -g.coeff q * (n.descFactorial (q + 1).toNat : K) ∧
        -g.coeff q * (n.descFactorial (q + 1).toNat : K) ≠ 0) := by
  have hpq : p ≤ q := (Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr hp))).2
  refine ⟨?_, ?_, ?_⟩
  · intro hlt; by_contra hne
    exact hp ((exactLowerBandwidth_eigenPoly_lt_top_iff g).mp (lt_top_iff_ne_top.mpr hne) p hlt)
  · rintro ⟨hp_ge, rfl⟩
    have hp_eq : p = -1 := by omega
    subst hp_eq
    have hg_eq : g = LaurentPolynomial.C (g.coeff (-1)) * LaurentPolynomial.T (-1) := by
      ext j; rw [← LaurentPolynomial.single_eq_C_mul_T]
      change g.coeff j = (Finsupp.single (-1 : ℤ) (g.coeff (-1))) j
      rw [Finsupp.single_apply]; split_ifs with hj
      · subst hj; rfl
      · by_contra hne
        have hj_mem := Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr hne)); omega
    have hh_eq : degreeRecurrenceSeries g = PowerSeries.C (g.coeff (-1)) := by
      rw [degreeRecurrenceSeries_def]
      conv_lhs => rw [hg_eq]
      rw [← mul_assoc, mul_comm (LaurentPolynomial.T 1), mul_assoc, ← LaurentPolynomial.T_add,
        add_neg_cancel, LaurentPolynomial.T_zero, mul_one, LaurentPolynomial.C_eq_algebraMap,
        AlgHom.commutes]
      rfl
    have hh0 : degreeRecurrenceCoeff g 0 = g.coeff (-1) := by
      rw [degreeRecurrenceCoeff_apply, hh_eq, PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.constantCoeff_C]
    have hhk : ∀ k : ℕ, 0 < k → degreeRecurrenceCoeff g k = 0 := fun k hk ↦ by
      rw [degreeRecurrenceCoeff_apply, hh_eq, PowerSeries.coeff_C, ite_eq_right_iff]
      intro h0; omega
    refine ⟨exactLowerBandwidth_eq_zero_iff.mpr
      ((hasLowerBandwidthBound_eigenPoly_iff g 0).mpr hhk), fun n ↦ ?_⟩
    rw [eigenPoly_mul_X g n, hh0]
    have hsum0 : ∑ k ∈ Finset.Icc 1 n,
        (degreeRecurrenceCoeff g k * (n.descFactorial k : K)) • eigenPoly g (n - k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [hhk k (by omega), zero_mul, zero_smul]
    rw [hsum0, sub_zero]
  · rintro ⟨hp_ge, hq_ge⟩
    have hneg : ∀ j : ℤ, j < 0 → (LaurentPolynomial.T 1 * g).coeff j = 0 := fun j hj ↦ by
      rw [coeff_T_mul]; by_contra hne
      have hmem := Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr hne)); omega
    obtain ⟨f, hf⟩ := (mem_range_toLaurent_iff (LaurentPolynomial.T 1 * g)).mpr hneg
    let r : ℕ := (q + 1).toNat
    have hr_int : (r : ℤ) = q + 1 := Int.toNat_of_nonneg (by omega)
    have hf_coeff : ∀ k : ℕ, f.coeff k = g.coeff ((k : ℤ) - 1) := fun k ↦ by
      have hc := congrArg (fun u : K[T;T⁻¹] ↦ u.coeff (k : ℤ)) hf
      rw [coeff_T_mul, LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_apply] at hc
      simp only [Nat.castEmbedding_apply, Finsupp.single_apply, Nat.cast_inj, Finsupp.sum_ite_eq',
        Finsupp.mem_support_iff, ne_eq, Finsupp.if_mem_support] at hc
      exact hc
    have hf_deg : f.natDegree = r := by
      refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
        (Polynomial.le_natDegree_of_ne_zero ?_)
      · rw [hf_coeff]; by_contra hne
        have hmem := Finset.mem_Icc.mp (hsupp (Finsupp.mem_support_iff.mpr hne)); omega
      · rw [hf_coeff, hr_int, add_sub_cancel_right]; exact hq
    have hh_eq : degreeRecurrenceSeries g =
        Polynomial.aeval (PowerSeries.X : PowerSeries K) (f.comp (Polynomial.X + 1)) := by
      rw [degreeRecurrenceSeries_def, ← hf, laurentToSeriesD_toLaurent]
    have hcomp_deg : (f.comp (Polynomial.X + 1)).natDegree = r := by
      rw [Polynomial.natDegree_comp, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one,
        hf_deg]
    have hcomp_lead : (f.comp (Polynomial.X + 1)).coeff r = g.coeff q := by
      have hlc : (f.comp (Polynomial.X + 1)).leadingCoeff = f.leadingCoeff := by
        rw [Polynomial.leadingCoeff_comp
          (by rw [← Polynomial.C_1, Polynomial.natDegree_X_add_C]; exact one_ne_zero),
          ← Polynomial.C_1, Polynomial.leadingCoeff_X_add_C, one_pow, mul_one]
      rw [← hcomp_deg, ← Polynomial.leadingCoeff, hlc, Polynomial.leadingCoeff, hf_deg,
        hf_coeff, hr_int, add_sub_cancel_right]
    have hhk_zero : ∀ k : ℕ, r < k → degreeRecurrenceCoeff g k = 0 := fun k hk ↦ by
      rw [degreeRecurrenceCoeff_apply, hh_eq, coeff_aeval_powerSeries_X,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hhr_eq : degreeRecurrenceCoeff g r = g.coeff q := by
      rw [degreeRecurrenceCoeff_apply, hh_eq, coeff_aeval_powerSeries_X, hcomp_lead]
    have hbw : exactLowerBandwidth (eigenPoly g) = (r : ℕ∞) := by
      rw [exactLowerBandwidth_eq_iff]
      refine ⟨(hasLowerBandwidthBound_eigenPoly_iff g r).mpr hhk_zero, fun r' hlt hr' ↦ ?_⟩
      have h0 := (hasLowerBandwidthBound_eigenPoly_iff g r').mp hr' r hlt
      rw [hhr_eq] at h0; exact hq h0
    refine ⟨hbw, fun n hn ↦ ⟨?_, by rw [hhr_eq]; ring, ?_⟩⟩
    · rw [eigenPoly_mul_X g n]; congr 1
      refine (Finset.sum_subset (fun k hk ↦ ?_) fun k hk hnot ↦ ?_).symm
      · rw [Finset.mem_Icc] at hk ⊢; omega
      · rw [Finset.mem_Icc] at hk hnot; rw [hhk_zero k (by omega), zero_mul, zero_smul]
    · exact mul_ne_zero (neg_ne_zero.mpr hq)
        (Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne')

end DegreeRecurrenceTheorem

section NumericalBandwidthTheorem

variable {K : Type*} [Field K] [CharZero K]

/-- Unconditional nonvanishing of $H = 2 Y D - \lambda$ in characteristic zero. -/
lemma normalH_ne_zero (g : K[T;T⁻¹]) (lam : K) : normalH g lam ≠ 0 :=
  normalH_ne_zero_of_charZero g lam

omit [CharZero K] in
/-- Unconditional nonvanishing of $E = Y^2 D - \lambda Y$ over any field. -/
lemma normalE_ne_zero (g : K[T;T⁻¹]) (lam : K) : normalE g lam ≠ 0 :=
  normalE_ne_zero_of_charZero g lam

/-- Exact lower bandwidth of the unshifted falling-factorial eigenbasis ($g = 0$) is $0$. -/
lemma exactLowerBandwidth_eigenPoly_zero :
    exactLowerBandwidth (eigenPoly (0 : K[T;T⁻¹])) = 0 := by
  rw [exactLowerBandwidth_eq_zero_iff, hasLowerBandwidthBound_eigenPoly_iff]; intro k _; simp

/-- Equivalence between finite recurrence bandwidth, $g(S) \in S^{-1}\mathbb{K}[S]$, and the left
stencil endpoints $\nu_-(H) = -1$ and $\nu_-(E) = -2$ (`thm:numerical-bandwidth`, `(i)`--`(iv)`). -/
theorem numerical_bandwidth_tfae (g : K[T;T⁻¹]) (lam : K) :
    List.TFAE [
      exactLowerBandwidth (eigenPoly g) < ⊤,
      ∀ j : ℤ, j < -1 → g.coeff j = 0,
      nuMin (normalH_ne_zero g lam) = -1,
      nuMin (normalE_ne_zero g lam) = -2
    ] := by
  tfae_have 1 ↔ 2 := exactLowerBandwidth_eigenPoly_lt_top_iff g
  tfae_have 2 ↔ 3 := by
    by_cases hg0 : g = 0
    · subst hg0; obtain ⟨hminH, _, _, _⟩ := stencilEndpoints_zero (K := K) lam; simp [hminH]
    · obtain ⟨p, q, hsupp_set, hp, hq⟩ := exists_laurent_support_bounds hg0
      have hsupp : ∀ i : ℤ, g.coeff i ≠ 0 → p ≤ i ∧ i ≤ q := fun i hi ↦
        Finset.mem_Icc.mp (hsupp_set (Finsupp.mem_support_iff.mpr hi))
      obtain ⟨hminH, _, _, _⟩ := stencilEndpoints_of_bounds hsupp hp hq lam
      rw [hminH]
      refine ⟨fun hneg ↦ min_eq_left (by by_contra hlt; exact hp (hneg p (by omega))),
        fun hmin j hj ↦ ?_⟩
      have hp_ge : -1 ≤ p := min_eq_left_iff.mp hmin
      by_contra hne_c; have hij := hsupp j hne_c; omega
  tfae_have 2 ↔ 4 := by
    by_cases hg0 : g = 0
    · subst hg0; obtain ⟨_, _, hminE, _⟩ := stencilEndpoints_zero (K := K) lam; simp [hminE]
    · obtain ⟨p, q, hsupp_set, hp, hq⟩ := exists_laurent_support_bounds hg0
      have hsupp : ∀ i : ℤ, g.coeff i ≠ 0 → p ≤ i ∧ i ≤ q := fun i hi ↦
        Finset.mem_Icc.mp (hsupp_set (Finsupp.mem_support_iff.mpr hi))
      obtain ⟨_, _, hminE, _⟩ := stencilEndpoints_of_bounds hsupp hp hq lam
      rw [hminE]
      refine ⟨fun hneg ↦ ?_, fun hmin j hj ↦ ?_⟩
      · have hp_ge : -1 ≤ p := by by_contra hlt; exact hp (hneg p (by omega))
        exact min_eq_left (by omega)
      · have hp_ge : -1 ≤ p := by have h2 := min_eq_left_iff.mp hmin; omega
        by_contra hne_c; have hij := hsupp j hne_c; omega
  tfae_finish

/-- Exact right-endpoint identities $r = \nu_+(H)$ and $\nu_+(E) = 2r - 1$ in the finite-bandwidth
regime (`thm:numerical-bandwidth`, `eq:numerical-bandwidth`). -/
theorem numerical_bandwidth_endpoints {g : K[T;T⁻¹]} (lam : K)
    (hfin : exactLowerBandwidth (eigenPoly g) < ⊤) :
    0 ≤ nuMax (normalH_ne_zero g lam) ∧
    ((nuMax (normalH_ne_zero g lam)).toNat : ℕ∞) = exactLowerBandwidth (eigenPoly g) ∧
    nuMax (normalE_ne_zero g lam) = 2 * nuMax (normalH_ne_zero g lam) - 1 := by
  by_cases hg0 : g = 0
  · subst hg0; obtain ⟨_, hmaxH, _, hmaxE⟩ := stencilEndpoints_zero (K := K) lam
    rw [hmaxH, hmaxE, exactLowerBandwidth_eigenPoly_zero]; simp
  · obtain ⟨p, q, hsupp_set, hp, hq⟩ := exists_laurent_support_bounds hg0
    have hsupp : ∀ i : ℤ, g.coeff i ≠ 0 → p ≤ i ∧ i ≤ q := fun i hi ↦
      Finset.mem_Icc.mp (hsupp_set (Finsupp.mem_support_iff.mpr hi))
    have hneg := (exactLowerBandwidth_eigenPoly_lt_top_iff g).mp hfin
    have hp_ge : -1 ≤ p := by by_contra hlt; exact hp (hneg p (by omega))
    have hpq : p ≤ q := (hsupp p hp).2
    obtain ⟨_, hmaxH, _, hmaxE⟩ := stencilEndpoints_of_bounds hsupp hp hq lam
    obtain ⟨_, hcase_b, hcase_c⟩ := exactLowerBandwidth_eigenPoly_cases hsupp_set hp hq
    rw [hmaxH, hmaxE]
    by_cases hq_neg1 : q = -1
    · obtain ⟨hbw0, _⟩ := hcase_b ⟨hp_ge, hq_neg1⟩; rw [hq_neg1, hbw0]; simp
    · have hq_ge : 0 ≤ q := by omega
      obtain ⟨hbw_q, _⟩ := hcase_c ⟨hp_ge, hq_ge⟩
      rw [max_eq_right (by omega), max_eq_right (by omega), hbw_q]
      exact ⟨by omega, rfl, by omega⟩

end NumericalBandwidthTheorem

end Papers.arxiv_2608_09962
