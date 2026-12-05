module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uzma Shafiq, Matthew England, AmirHosein
   Sadeghimanesh, Nayyar Zaidi, "Letting Homogeneity Entropy Select S-Pairs in Buchberger's
   Algorithm", arXiv:2606.07321 (v1), https://arxiv.org/abs/2606.07321. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.RingTheory.ReesAlgebra.JacobianDual
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Homogeneity Entropy of Multivariate Polynomials

Formalizes the degree spectrum $\Omega_f = \{\deg(x^\alpha) \mid \alpha \in \mathrm{supp}(f)\}$,
degree fibers $A_i = \{\alpha \in A \mid \deg(x^\alpha) = i\} = \mathrm{supp}(f_i)$, homogeneity
probability distribution $p_f(i) = |A_i| / |A|$ (`PMF ℕ`), and base-$2$ Shannon homogeneity
entropy $\mathrm{E}_f = -\sum_{i \in \Omega_f} p_f(i)\log_2 p_f(i)$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_07321.degreeSpectrum`, `Papers.arxiv_2606_07321.degreeFiber`,
  `Papers.arxiv_2606_07321.degreeFiber_eq_support_homogeneousComponent`,
  `Papers.arxiv_2606_07321.homogeneityProb`, `Papers.arxiv_2606_07321.homogeneityPMF`,
  `Papers.arxiv_2606_07321.homogeneityEntropy`,
  `Papers.arxiv_2606_07321.homogeneityEntropy_eq_pmfEntropyBase`
- `Papers.arxiv_2606_07321.homogeneityEntropy_eq_zero_iff`,
  `Papers.arxiv_2606_07321.homogeneityEntropy_eq_zero_of_isBinomial_isHomogeneous`,
  `Papers.arxiv_2606_07321.homogeneityEntropy_eq_one_of_isBinomial_not_isHomogeneous`,
  `Papers.arxiv_2606_07321.homogeneityEntropy_dichotomy_of_isBinomial`
- `Papers.arxiv_2606_07321.homogeneityEntropy_bounds`,
  `Papers.arxiv_2606_07321.homogeneityEntropy_eq_logb_card_iff_card_degreeFiber_eq`

## Source correspondence (`main.tex`, §3 `\label{sec:entropy}`)

- Definition 2 & Equation (3):
  `degreeSpectrum`, `degreeFiber`, `homogeneityProb`, `homogeneityPMF`, `homogeneityEntropy`.
- Lemma 1(a): `homogeneityEntropy_eq_zero_of_isHomogeneous`,
  `homogeneityEntropy_eq_zero_iff`, `homogeneityEntropy_sum_X`.
- Lemma 1(b) via `MvPolynomial.IsBinomial`: `homogeneityEntropy_dichotomy_of_isBinomial`.
- Lemma 1(c): `homogeneityEntropy_bounds`, `homogeneityEntropy_le_logb_card`, and
  `homogeneityEntropy_eq_logb_card_iff_card_degreeFiber_eq` (taking `f ≠ 0` so $|\Omega_f| > 0$
  and $\log_2 |\Omega_f|$ is genuine, while `homogeneityEntropy_nonneg` holds for all `f`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07321

open scoped BigOperators ENNReal
open Finset MvPolynomial

variable {σ R : Type*}

/-! ### 1. Degree spectrum $\Omega_f$ of a multivariate polynomial -/
section DegreeSpectrum
variable [CommSemiring R]

/-- The degree spectrum $\Omega_f = \{\deg(x^\alpha) \mid \alpha \in \mathrm{supp}(f)\}$ of `f`. -/
def degreeSpectrum (f : MvPolynomial σ R) : Finset ℕ := f.support.image Finsupp.degree
/-- Definitional unfolding of `degreeSpectrum`. -/
lemma degreeSpectrum_def (f : MvPolynomial σ R) :
    degreeSpectrum f = f.support.image Finsupp.degree := by unfold degreeSpectrum; rfl
/-- `i ∈ degreeSpectrum f` iff some `α ∈ f.support` has total degree `α.degree = i`. -/
@[simp, grind =] lemma mem_degreeSpectrum_iff {f : MvPolynomial σ R} {i : ℕ} :
    i ∈ degreeSpectrum f ↔ ∃ α ∈ f.support, α.degree = i := Finset.mem_image
/-- If `α ∈ f.support`, then its total degree `α.degree` belongs to `degreeSpectrum f`. -/
lemma degree_mem_degreeSpectrum_of_mem_support {f : MvPolynomial σ R} {α : σ →₀ ℕ}
    (hα : α ∈ f.support) : α.degree ∈ degreeSpectrum f := Finset.mem_image_of_mem Finsupp.degree hα
/-- The degree spectrum of the zero polynomial is empty. -/
@[simp, grind =] lemma degreeSpectrum_zero : degreeSpectrum (0 : MvPolynomial σ R) = ∅ := by
  simp [degreeSpectrum_def]
/-- The degree spectrum of `f` is empty if and only if `f = 0`. -/
@[simp, grind =] lemma degreeSpectrum_eq_empty_iff {f : MvPolynomial σ R} :
    degreeSpectrum f = ∅ ↔ f = 0 := by
  rw [degreeSpectrum_def, Finset.image_eq_empty, support_eq_empty]
/-- The degree spectrum of `f` is nonempty if and only if `f ≠ 0`. -/
lemma degreeSpectrum_nonempty_iff {f : MvPolynomial σ R} : (degreeSpectrum f).Nonempty ↔ f ≠ 0 := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, degreeSpectrum_eq_empty_iff]
/-- The cardinality of `degreeSpectrum f` is at most `f.support.card`. -/
lemma card_degreeSpectrum_le_card_support (f : MvPolynomial σ R) :
    (degreeSpectrum f).card ≤ f.support.card := Finset.card_image_le
/-- The cardinality of `degreeSpectrum f` vanishes if and only if `f = 0`. -/
@[grind =] lemma card_degreeSpectrum_eq_zero_iff {f : MvPolynomial σ R} :
    (degreeSpectrum f).card = 0 ↔ f = 0 := by rw [Finset.card_eq_zero, degreeSpectrum_eq_empty_iff]
/-- The cardinality of `degreeSpectrum f` is positive if and only if `f ≠ 0`. -/
lemma card_degreeSpectrum_pos_iff {f : MvPolynomial σ R} :
    0 < (degreeSpectrum f).card ↔ f ≠ 0 := by rw [Finset.card_pos, degreeSpectrum_nonempty_iff]
/-- Every degree in `degreeSpectrum f` is bounded above by `f.totalDegree`. -/
lemma le_totalDegree_of_mem_degreeSpectrum {f : MvPolynomial σ R} {i : ℕ}
    (hi : i ∈ degreeSpectrum f) : i ≤ f.totalDegree := by
  obtain ⟨α, hα, rfl⟩ := mem_degreeSpectrum_iff.mp hi
  exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hα
/-- The supremum of `degreeSpectrum f` equals the total degree `f.totalDegree`. -/
lemma sup_degreeSpectrum_eq_totalDegree (f : MvPolynomial σ R) :
    (degreeSpectrum f).sup id = f.totalDegree := by
  rw [degreeSpectrum_def, Finset.sup_image, totalDegree]; rfl
/-- For any nonzero polynomial `f ≠ 0`, its total degree belongs to `degreeSpectrum f`. -/
lemma totalDegree_mem_degreeSpectrum {f : MvPolynomial σ R} (hf : f ≠ 0) :
    f.totalDegree ∈ degreeSpectrum f := by
  rw [← sup_degreeSpectrum_eq_totalDegree]
  simpa using Finset.sup_mem_of_nonempty (f := (id : ℕ → ℕ)) (degreeSpectrum_nonempty_iff.mpr hf)
private lemma support_monomial_eq_singleton (d : σ →₀ ℕ) {c : R} (hc : c ≠ 0) :
    (monomial d c).support = {d} := by
  classical ext α; simp only [mem_support_iff, coeff_monomial, ne_eq, Finset.mem_singleton]
  by_cases h : d = α <;> [ (subst h; simp [hc]); simp [h, Ne.symm h] ]
/-- The degree spectrum of a nonzero monomial `monomial d c` (`c ≠ 0`) is `{d.degree}`. -/
@[simp, grind =] lemma degreeSpectrum_monomial_of_ne_zero (d : σ →₀ ℕ) {c : R} (hc : c ≠ 0) :
    degreeSpectrum (monomial d c) = {d.degree} := by
  rw [degreeSpectrum_def, support_monomial_eq_singleton d hc, Finset.image_singleton]
/-- The degree spectrum of `monomial d c` is `∅` if `c = 0` and `{d.degree}` otherwise. -/
lemma degreeSpectrum_monomial [DecidableEq R] (d : σ →₀ ℕ) (c : R) :
    degreeSpectrum (monomial d c) = if c = 0 then ∅ else {d.degree} := by
  split_ifs with hc <;> [simp [hc]; exact degreeSpectrum_monomial_of_ne_zero d hc]
/-- The degree spectrum of a nonzero constant polynomial `C c` (`c ≠ 0`) is `{0}`. -/
@[simp, grind =] lemma degreeSpectrum_C_of_ne_zero {c : R} (hc : c ≠ 0) :
    degreeSpectrum (C c : MvPolynomial σ R) = {0} := by
  rw [← monomial_zero', degreeSpectrum_monomial_of_ne_zero 0 hc, map_zero]
/-- Over `[Nontrivial R]`, `degreeSpectrum 1 = {0}`. -/
@[simp, grind =] lemma degreeSpectrum_one [Nontrivial R] :
    degreeSpectrum (1 : MvPolynomial σ R) = {0} := by
  rw [← C_1, degreeSpectrum_C_of_ne_zero one_ne_zero]
/-- Over `[Nontrivial R]`, `degreeSpectrum (X s) = {1}`. -/
@[simp, grind =] lemma degreeSpectrum_X [Nontrivial R] (s : σ) :
    degreeSpectrum (X s : MvPolynomial σ R) = {1} := by
  rw [X, degreeSpectrum_monomial_of_ne_zero (Finsupp.single s 1) one_ne_zero, Finsupp.degree_single]
/-- Over `[Nontrivial R]`, `degreeSpectrum (X s ^ n) = {n}`. -/
@[simp, grind =] lemma degreeSpectrum_X_pow [Nontrivial R] (s : σ) (n : ℕ) :
    degreeSpectrum (X s ^ n : MvPolynomial σ R) = {n} := by
  rw [X_pow_eq_monomial, degreeSpectrum_monomial_of_ne_zero (Finsupp.single s n) one_ne_zero,
    Finsupp.degree_single]
/-- Polynomials with identical monomial support have identical degree spectra. -/
lemma degreeSpectrum_eq_of_support_eq {f g : MvPolynomial σ R} (h : f.support = g.support) :
    degreeSpectrum f = degreeSpectrum g := by rw [degreeSpectrum_def, degreeSpectrum_def, h]
/-- Multiplying by `c ∈ nonZeroDivisors R` preserves the monomial support of `f`. -/
lemma support_C_mul_of_mem_nonZeroDivisors {c : R} (hc : c ∈ nonZeroDivisors R)
    (f : MvPolynomial σ R) : (C c * f).support = f.support := by
  ext α; simp only [mem_support_iff, coeff_C_mul, ne_eq]
  exact not_iff_not.mpr ⟨fun h ↦ (mem_nonZeroDivisors_iff.mp hc).1 (f.coeff α) h,
    fun h ↦ by rw [h, mul_zero]⟩
/-- Over `[NoZeroDivisors R]`, multiplying by `C c` (`c ≠ 0`) preserves the monomial support. -/
lemma support_C_mul [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (f : MvPolynomial σ R) :
    (C c * f).support = f.support :=
  support_C_mul_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hc) f
/-- Multiplying by `C c` for `c ∈ nonZeroDivisors R` preserves the degree spectrum. -/
lemma degreeSpectrum_C_mul_of_mem_nonZeroDivisors {c : R} (hc : c ∈ nonZeroDivisors R)
    (f : MvPolynomial σ R) : degreeSpectrum (C c * f) = degreeSpectrum f :=
  degreeSpectrum_eq_of_support_eq (support_C_mul_of_mem_nonZeroDivisors hc f)
/-- Over `[NoZeroDivisors R]`, multiplying by `C c` (`c ≠ 0`) preserves the degree spectrum. -/
lemma degreeSpectrum_C_mul [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (f : MvPolynomial σ R) :
    degreeSpectrum (C c * f) = degreeSpectrum f :=
  degreeSpectrum_eq_of_support_eq (support_C_mul hc f)
/-- Renaming variables along an injective map preserves the degree spectrum. -/
lemma degreeSpectrum_rename_of_injective {τ : Type*} {e : σ → τ} (he : Function.Injective e)
    (f : MvPolynomial σ R) : degreeSpectrum (rename e f) = degreeSpectrum f := by
  classical rw [degreeSpectrum_def, support_rename_of_injective he, Finset.image_image]
  have hcomp : Finsupp.degree ∘ Finsupp.mapDomain e = (Finsupp.degree : (σ →₀ ℕ) → ℕ) :=
    funext (Finsupp.degree_mapDomain e)
  rw [hcomp, ← degreeSpectrum_def]
end DegreeSpectrum
private lemma support_neg_eq [CommRing R] (f : MvPolynomial σ R) : (-f).support = f.support := by
  ext α; simp [mem_support_iff]
/-- Negating a polynomial preserves its degree spectrum. -/
@[simp, grind =] lemma degreeSpectrum_neg [CommRing R] (f : MvPolynomial σ R) :
    degreeSpectrum (-f) = degreeSpectrum f := degreeSpectrum_eq_of_support_eq (support_neg_eq f)

/-! ### 2. Degree fibers and homogeneous components -/
section DegreeFiber
variable [CommSemiring R]
/-- The degree-$i$ monomial fiber $\{\alpha \in \mathrm{supp}(f) \mid \deg(x^\alpha) = i\}$ of a
multivariate polynomial `f : MvPolynomial σ R`. -/
def degreeFiber (f : MvPolynomial σ R) (i : ℕ) : Finset (σ →₀ ℕ) :=
  f.support.filter (fun α ↦ α.degree = i)
/-- Definitional unfolding of `degreeFiber`. -/
lemma degreeFiber_def (f : MvPolynomial σ R) (i : ℕ) :
    degreeFiber f i = f.support.filter (fun α ↦ α.degree = i) := by unfold degreeFiber; rfl
/-- `α ∈ degreeFiber f i` if and only if `α ∈ f.support` and `α.degree = i`. -/
@[simp, grind =] lemma mem_degreeFiber_iff {f : MvPolynomial σ R} {i : ℕ} {α : σ →₀ ℕ} :
    α ∈ degreeFiber f i ↔ α ∈ f.support ∧ α.degree = i := Finset.mem_filter
/-- Every degree fiber of the zero polynomial is empty. -/
@[simp, grind =] lemma degreeFiber_zero (i : ℕ) : degreeFiber (0 : MvPolynomial σ R) i = ∅ := by
  simp [degreeFiber_def]
/-- Every degree fiber `degreeFiber f i` is a subset of `f.support`. -/
lemma degreeFiber_subset_support (f : MvPolynomial σ R) (i : ℕ) :
    degreeFiber f i ⊆ f.support := Finset.filter_subset _ _
/-- The cardinality of `degreeFiber f i` is at most the cardinality of `f.support`. -/
lemma card_degreeFiber_le_card_support (f : MvPolynomial σ R) (i : ℕ) :
    (degreeFiber f i).card ≤ f.support.card := Finset.card_filter_le _ _
/-- The degree-$i$ fiber `degreeFiber f i` coincides with `(f.homogeneousComponent i).support`. -/
theorem degreeFiber_eq_support_homogeneousComponent (f : MvPolynomial σ R) (i : ℕ) :
    degreeFiber f i = (f.homogeneousComponent i).support := (support_homogeneousComponent i f).symm
/-- The cardinality of `degreeFiber f i` equals `(f.homogeneousComponent i).support.card`. -/
theorem card_degreeFiber_eq_card_support_homogeneousComponent (f : MvPolynomial σ R) (i : ℕ) :
    (degreeFiber f i).card = (f.homogeneousComponent i).support.card := by
  rw [degreeFiber_eq_support_homogeneousComponent]
/-- The degree-$i$ fiber `degreeFiber f i` is nonempty if and only if `i ∈ degreeSpectrum f`. -/
theorem degreeFiber_nonempty_iff {f : MvPolynomial σ R} {i : ℕ} :
    (degreeFiber f i).Nonempty ↔ i ∈ degreeSpectrum f := by
  simp [Finset.Nonempty, mem_degreeFiber_iff, mem_degreeSpectrum_iff]
/-- The degree-$i$ fiber `degreeFiber f i` is empty if and only if `i ∉ degreeSpectrum f`. -/
theorem degreeFiber_eq_empty_iff {f : MvPolynomial σ R} {i : ℕ} :
    degreeFiber f i = ∅ ↔ i ∉ degreeSpectrum f := by
  rw [← Finset.not_nonempty_iff_eq_empty, degreeFiber_nonempty_iff]
/-- The cardinality of `degreeFiber f i` is positive if and only if `i ∈ degreeSpectrum f`. -/
lemma card_degreeFiber_pos_iff {f : MvPolynomial σ R} {i : ℕ} :
    0 < (degreeFiber f i).card ↔ i ∈ degreeSpectrum f := by
  rw [Finset.card_pos, degreeFiber_nonempty_iff]
/-- The cardinality of `degreeFiber f i` vanishes if and only if `i ∉ degreeSpectrum f`. -/
lemma card_degreeFiber_eq_zero_iff {f : MvPolynomial σ R} {i : ℕ} :
    (degreeFiber f i).card = 0 ↔ i ∉ degreeSpectrum f := by
  rw [Finset.card_eq_zero, degreeFiber_eq_empty_iff]
/-- The $i$-th homogeneous component of `f` is nonzero if and only if `i ∈ degreeSpectrum f`. -/
theorem homogeneousComponent_ne_zero_iff {f : MvPolynomial σ R} {i : ℕ} :
    f.homogeneousComponent i ≠ 0 ↔ i ∈ degreeSpectrum f := by
  rw [← support_nonempty, ← degreeFiber_eq_support_homogeneousComponent, degreeFiber_nonempty_iff]
/-- The $i$-th homogeneous component of `f` vanishes if and only if `i ∉ degreeSpectrum f`. -/
theorem homogeneousComponent_eq_zero_iff {f : MvPolynomial σ R} {i : ℕ} :
    f.homogeneousComponent i = 0 ↔ i ∉ degreeSpectrum f := by
  rw [← support_eq_empty, ← degreeFiber_eq_support_homogeneousComponent, degreeFiber_eq_empty_iff]
/-- Distinct degree fibers of `f` are disjoint. -/
lemma disjoint_degreeFiber {f : MvPolynomial σ R} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (degreeFiber f i) (degreeFiber f j) := by
  rw [Finset.disjoint_left]; intro α hαi hαj
  rw [mem_degreeFiber_iff] at hαi hαj; exact hij (hαi.2.symm.trans hαj.2)
/-- The family of degree fibers `degreeFiber f` is pairwise disjoint over `ℕ`. -/
theorem pairwiseDisjoint_degreeFiber (f : MvPolynomial σ R) :
    (Set.univ : Set ℕ).PairwiseDisjoint (degreeFiber f) :=
  fun _ _ _ _ hij ↦ disjoint_degreeFiber hij
/-- The disjoint union of `degreeFiber f i` over `i ∈ degreeSpectrum f` recovers `f.support`. -/
theorem biUnion_degreeFiber [DecidableEq σ] (f : MvPolynomial σ R) :
    (degreeSpectrum f).biUnion (degreeFiber f) = f.support := by
  ext α; simp only [Finset.mem_biUnion, mem_degreeSpectrum_iff, mem_degreeFiber_iff]
  exact ⟨fun ⟨_, _, ⟨hα, _⟩⟩ ↦ hα, fun hα ↦ ⟨α.degree, ⟨α, hα, rfl⟩, hα, rfl⟩⟩
/-- The sum of `(degreeFiber f i).card` over `i ∈ degreeSpectrum f` equals `f.support.card`. -/
theorem sum_card_degreeFiber (f : MvPolynomial σ R) :
    ∑ i ∈ degreeSpectrum f, (degreeFiber f i).card = f.support.card := by
  classical
  rw [← Finset.card_biUnion (fun _ _ _ _ hij ↦ disjoint_degreeFiber hij), biUnion_degreeFiber]
/-- Every polynomial is the sum of its homogeneous components indexed by `degreeSpectrum f`. -/
theorem sum_degreeSpectrum_homogeneousComponent (f : MvPolynomial σ R) :
    ∑ i ∈ degreeSpectrum f, f.homogeneousComponent i = f :=
  (Finset.sum_subset
    (fun _ hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (le_totalDegree_of_mem_degreeSpectrum hi)))
    (fun _ _ hi ↦ homogeneousComponent_eq_zero_iff.mpr hi)).trans (sum_homogeneousComponent f)
/-- Polynomials with identical monomial support have identical degree fibers. -/
lemma degreeFiber_eq_of_support_eq {f g : MvPolynomial σ R} (h : f.support = g.support) (i : ℕ) :
    degreeFiber f i = degreeFiber g i := by rw [degreeFiber_def, degreeFiber_def, h]
/-- Multiplying by `C c` for `c ∈ nonZeroDivisors R` preserves each degree fiber. -/
lemma degreeFiber_C_mul_of_mem_nonZeroDivisors {c : R} (hc : c ∈ nonZeroDivisors R)
    (f : MvPolynomial σ R) (i : ℕ) : degreeFiber (C c * f) i = degreeFiber f i :=
  degreeFiber_eq_of_support_eq (support_C_mul_of_mem_nonZeroDivisors hc f) i
/-- Over `[NoZeroDivisors R]`, multiplying by `C c` (`c ≠ 0`) preserves each degree fiber. -/
lemma degreeFiber_C_mul [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (f : MvPolynomial σ R) (i : ℕ) :
    degreeFiber (C c * f) i = degreeFiber f i :=
  degreeFiber_eq_of_support_eq (support_C_mul hc f) i
end DegreeFiber
/-- Negating a polynomial preserves each degree fiber. -/
@[simp, grind =] lemma degreeFiber_neg [CommRing R] (f : MvPolynomial σ R) (i : ℕ) :
    degreeFiber (-f) i = degreeFiber f i := degreeFiber_eq_of_support_eq (support_neg_eq f) i

/-! ### 3. Homogeneity probability distribution $p_f$ and `PMF ℕ` -/
section HomogeneityProb
variable [CommSemiring R]
/-- The homogeneity probability distribution $p_f(i) = |A_i| / |A|$ assigning to each degree
$i \in \mathbb{N}$ the proportion of monomials of `f` of total degree `i` (and `0` when `f = 0`). -/
noncomputable def homogeneityProb (f : MvPolynomial σ R) (i : ℕ) : ℝ :=
  ((degreeFiber f i).card : ℝ) / (f.support.card : ℝ)
/-- Definitional unfolding of `homogeneityProb`. -/
lemma homogeneityProb_def (f : MvPolynomial σ R) (i : ℕ) :
    homogeneityProb f i = ((degreeFiber f i).card : ℝ) / (f.support.card : ℝ) := by
  unfold homogeneityProb; rfl
/-- $p_f(i)$ equals the ratio of `(f.homogeneousComponent i).support.card` to `f.support.card`. -/
theorem homogeneityProb_eq_card_support_homogeneousComponent_div (f : MvPolynomial σ R) (i : ℕ) :
    homogeneityProb f i = ((f.homogeneousComponent i).support.card : ℝ) / (f.support.card : ℝ) := by
  rw [homogeneityProb_def, card_degreeFiber_eq_card_support_homogeneousComponent]
/-- The homogeneity probability distribution of the zero polynomial is identically zero. -/
@[simp, grind =] lemma homogeneityProb_zero (i : ℕ) :
    homogeneityProb (0 : MvPolynomial σ R) i = 0 := by simp [homogeneityProb_def]
/-- Every homogeneity probability $p_f(i)$ is nonnegative. -/
theorem homogeneityProb_nonneg (f : MvPolynomial σ R) (i : ℕ) : 0 ≤ homogeneityProb f i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Every homogeneity probability $p_f(i)$ is at most $1$. -/
theorem homogeneityProb_le_one (f : MvPolynomial σ R) (i : ℕ) : homogeneityProb f i ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (card_degreeFiber_le_card_support f i)) (Nat.cast_nonneg _)
/-- For `i ∉ degreeSpectrum f`, the homogeneity probability $p_f(i)$ vanishes. -/
lemma homogeneityProb_eq_zero_of_notMem {f : MvPolynomial σ R} {i : ℕ}
    (hi : i ∉ degreeSpectrum f) : homogeneityProb f i = 0 := by
  rw [homogeneityProb_def, card_degreeFiber_eq_zero_iff.mpr hi, Nat.cast_zero, zero_div]
/-- The homogeneity probability $p_f(i)$ vanishes if and only if `i ∉ degreeSpectrum f`. -/
theorem homogeneityProb_eq_zero_iff {f : MvPolynomial σ R} {i : ℕ} :
    homogeneityProb f i = 0 ↔ i ∉ degreeSpectrum f := by
  simp only [homogeneityProb_def, div_eq_zero_iff, Nat.cast_eq_zero,
    Finset.card_eq_zero, degreeFiber_eq_empty_iff, support_eq_empty]
  exact ⟨fun h ↦ h.elim id (fun hf0 ↦ by simp [hf0]), Or.inl⟩
/-- The homogeneity probability $p_f(i)$ is positive if and only if `i ∈ degreeSpectrum f`. -/
theorem homogeneityProb_pos_iff {f : MvPolynomial σ R} {i : ℕ} :
    0 < homogeneityProb f i ↔ i ∈ degreeSpectrum f := by
  rw [lt_iff_le_and_ne, and_iff_right (homogeneityProb_nonneg f i), ne_comm, ne_eq,
    homogeneityProb_eq_zero_iff, Classical.not_not]
/-- For any nonzero polynomial `f ≠ 0`, `homogeneityProb f` sums to $1$ over `degreeSpectrum f`. -/
theorem sum_homogeneityProb {f : MvPolynomial σ R} (hf : f ≠ 0) :
    ∑ i ∈ degreeSpectrum f, homogeneityProb f i = 1 := by
  have hcard_ne : (f.support.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (support_nonempty.mpr hf))
  simp_rw [homogeneityProb_def]
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_card_degreeFiber, div_self hcard_ne]
/-- For any nonzero polynomial `f ≠ 0`, `homogeneityProb f` has sum $1$ over `ℕ`. -/
theorem hasSum_homogeneityProb {f : MvPolynomial σ R} (hf : f ≠ 0) :
    HasSum (homogeneityProb f) 1 := by
  rw [← sum_homogeneityProb hf]
  exact hasSum_sum_of_ne_finset_zero fun _ hi ↦ homogeneityProb_eq_zero_of_notMem hi
/-- For any nonzero polynomial `f ≠ 0`, $\sum_{i \in \mathbb{N}} p_f(i) = 1$. -/
theorem tsum_homogeneityProb {f : MvPolynomial σ R} (hf : f ≠ 0) :
    ∑' i : ℕ, homogeneityProb f i = 1 := (hasSum_homogeneityProb hf).tsum_eq
/-- Polynomials with identical monomial support have identical homogeneity probabilities. -/
lemma homogeneityProb_eq_of_support_eq {f g : MvPolynomial σ R} (h : f.support = g.support)
    (i : ℕ) : homogeneityProb f i = homogeneityProb g i := by
  rw [homogeneityProb_def, homogeneityProb_def, degreeFiber_eq_of_support_eq h i, h]
/-- Multiplying by `C c` for `c ∈ nonZeroDivisors R` preserves `homogeneityProb`. -/
lemma homogeneityProb_C_mul_of_mem_nonZeroDivisors {c : R} (hc : c ∈ nonZeroDivisors R)
    (f : MvPolynomial σ R) (i : ℕ) : homogeneityProb (C c * f) i = homogeneityProb f i :=
  homogeneityProb_eq_of_support_eq (support_C_mul_of_mem_nonZeroDivisors hc f) i
/-- Over `[NoZeroDivisors R]`, multiplying by `C c` (`c ≠ 0`) preserves `homogeneityProb`. -/
lemma homogeneityProb_C_mul [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (f : MvPolynomial σ R)
    (i : ℕ) : homogeneityProb (C c * f) i = homogeneityProb f i :=
  homogeneityProb_eq_of_support_eq (support_C_mul hc f) i
/-- The genuine probability mass function `PMF ℕ` representing the degree distribution $p_f$ of a
nonzero multivariate polynomial `f ≠ 0`. -/
noncomputable def homogeneityPMF (f : MvPolynomial σ R) (hf : f ≠ 0) : PMF ℕ :=
  PMF.ofFinset (fun i ↦ ENNReal.ofReal (homogeneityProb f i)) (degreeSpectrum f)
    (by rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ homogeneityProb_nonneg f i),
      sum_homogeneityProb hf, ENNReal.ofReal_one])
    (fun _ hi ↦ by rw [homogeneityProb_eq_zero_of_notMem hi, ENNReal.ofReal_zero])
/-- Definitional unfolding of `homogeneityPMF` in `ℝ≥0∞`. -/
lemma homogeneityPMF_apply_ofReal (f : MvPolynomial σ R) (hf : f ≠ 0) (i : ℕ) :
    homogeneityPMF f hf i = ENNReal.ofReal (homogeneityProb f i) := by
  unfold homogeneityPMF; rfl
/-- Real-valued pointwise evaluation of `homogeneityPMF f hf` at degree `i`. -/
@[simp, grind =] lemma homogeneityPMF_apply (f : MvPolynomial σ R) (hf : f ≠ 0) (i : ℕ) :
    (homogeneityPMF f hf i).toReal = homogeneityProb f i :=
  ENNReal.toReal_ofReal (homogeneityProb_nonneg f i)
/-- The support of `homogeneityPMF f hf` is `(degreeSpectrum f : Set ℕ)`. -/
@[simp, grind =] theorem support_homogeneityPMF (f : MvPolynomial σ R) (hf : f ≠ 0) :
    (homogeneityPMF f hf).support = (degreeSpectrum f : Set ℕ) := by
  ext i; rw [PMF.mem_support_iff, homogeneityPMF_apply_ofReal, ne_eq, ENNReal.ofReal_eq_zero,
    not_le, homogeneityProb_pos_iff, Finset.mem_coe]
/-- The support of `homogeneityPMF f hf` is finite, equipped with a canonical `Fintype` instance. -/
noncomputable instance fintypeSupport_homogeneityPMF (f : MvPolynomial σ R) (hf : f ≠ 0) :
    Fintype (homogeneityPMF f hf).support :=
  Fintype.ofFinset (degreeSpectrum f) fun _ ↦ by
    rw [← Finset.mem_coe, ← support_homogeneityPMF f hf]
/-- The `Fintype.card` of `(homogeneityPMF f hf).support` equals `(degreeSpectrum f).card`. -/
lemma card_support_homogeneityPMF (f : MvPolynomial σ R) (hf : f ≠ 0) :
    Fintype.card (homogeneityPMF f hf).support = (degreeSpectrum f).card := by
  rw [Fintype.card_ofFinset]
end HomogeneityProb
/-- Negating a polynomial preserves its homogeneity probability distribution. -/
@[simp, grind =] lemma homogeneityProb_neg [CommRing R] (f : MvPolynomial σ R) (i : ℕ) :
    homogeneityProb (-f) i = homogeneityProb f i :=
  homogeneityProb_eq_of_support_eq (support_neg_eq f) i

/-! ### 4. Homogeneity entropy $\mathrm{E}_f$ and bridge to Shannon entropy -/
section HomogeneityEntropy
variable [CommSemiring R]
/-- The homogeneity entropy $\mathrm{E}_f = -\sum_{i \in \Omega_f} p_f(i) \log_2 p_f(i)$ of a
multivariate polynomial `f : MvPolynomial σ R`. -/
noncomputable def homogeneityEntropy (f : MvPolynomial σ R) : ℝ :=
  - ∑ i ∈ degreeSpectrum f, homogeneityProb f i * Real.logb 2 (homogeneityProb f i)
/-- Definitional unfolding of `homogeneityEntropy`. -/
lemma homogeneityEntropy_def (f : MvPolynomial σ R) :
    homogeneityEntropy f =
      - ∑ i ∈ degreeSpectrum f, homogeneityProb f i * Real.logb 2 (homogeneityProb f i) := by
  unfold homogeneityEntropy; rfl
/-- The homogeneity entropy of the zero polynomial vanishes. -/
@[simp, grind =] lemma homogeneityEntropy_zero :
    homogeneityEntropy (0 : MvPolynomial σ R) = 0 := by simp [homogeneityEntropy_def]
/-- Expression of `homogeneityEntropy f` in terms of `Real.negMulLog` and `Real.log 2`. -/
theorem homogeneityEntropy_eq_sum_negMulLog_div_log_two (f : MvPolynomial σ R) :
    homogeneityEntropy f =
      (∑ i ∈ degreeSpectrum f, Real.negMulLog (homogeneityProb f i)) / Real.log 2 := by
  rw [homogeneityEntropy_def, ← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.logb, Real.negMulLog_def]; ring
private lemma sum_support_homogeneityPMF_eq_sum_degreeSpectrum {f : MvPolynomial σ R} (hf : f ≠ 0)
    (g : ℕ → ℝ) :
    (∑ x : (homogeneityPMF f hf).support, g x.1) = ∑ i ∈ degreeSpectrum f, g i := by
  let e : ↥(homogeneityPMF f hf).support ≃ ↥(degreeSpectrum f) :=
    { toFun := fun x ↦ ⟨x.1, by simpa [support_homogeneityPMF f hf] using x.2⟩
      invFun := fun x ↦ ⟨x.1, by simp [support_homogeneityPMF f hf]⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort (degreeSpectrum f)]
  exact e.sum_comp fun x : ↥(degreeSpectrum f) ↦ g x.1
/-- Bridge between `homogeneityEntropy f` and `InformationTheory.pmfShannonEntropyReal`. -/
theorem homogeneityEntropy_eq_pmfShannonEntropyReal_div_log_two {f : MvPolynomial σ R}
    (hf : f ≠ 0) :
    homogeneityEntropy f =
      InformationTheory.pmfShannonEntropyReal (homogeneityPMF f hf).restrictSupport /
        Real.log 2 := by
  rw [homogeneityEntropy_eq_sum_negMulLog_div_log_two,
    InformationTheory.pmfShannonEntropyReal_def]; congr 1
  simp only [PMF.restrictSupport_apply, homogeneityPMF_apply]
  exact (sum_support_homogeneityPMF_eq_sum_degreeSpectrum hf
    (fun i ↦ Real.negMulLog (homogeneityProb f i))).symm
/-- Bridge between `homogeneityEntropy f` and base-$2$ entropy `pmfEntropyBase 2`. -/
theorem homogeneityEntropy_eq_pmfEntropyBase {f : MvPolynomial σ R} (hf : f ≠ 0) :
    homogeneityEntropy f =
      InformationTheory.pmfEntropyBase 2 (homogeneityPMF f hf).restrictSupport := by
  rw [homogeneityEntropy_eq_pmfShannonEntropyReal_div_log_two hf,
    InformationTheory.pmfEntropyBase_def, InformationTheory.pmfShannonEntropyReal_def,
    Nat.cast_ofNat]
/-- Bridge between `homogeneityEntropy f` and the extended-real discrete Shannon entropy
`InformationTheory.pmfShannonEntropy (homogeneityPMF f hf)` on `PMF ℕ`. -/
theorem homogeneityEntropy_eq_toReal_pmfShannonEntropy_div_log_two {f : MvPolynomial σ R}
    (hf : f ≠ 0) :
    homogeneityEntropy f =
      (InformationTheory.pmfShannonEntropy (homogeneityPMF f hf)).toReal / Real.log 2 := by
  rw [homogeneityEntropy_eq_sum_negMulLog_div_log_two,
    InformationTheory.pmfShannonEntropy_def]; congr 1
  have htsum : (∑' i : ℕ, ENNReal.ofReal (-(homogeneityPMF f hf i).toReal *
      Real.log (homogeneityPMF f hf i).toReal)) =
      ∑ i ∈ degreeSpectrum f, ENNReal.ofReal (Real.negMulLog (homogeneityProb f i)) := by
    rw [tsum_eq_sum (s := degreeSpectrum f)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [homogeneityPMF_apply, Real.negMulLog_def]
    · intro i hi; rw [homogeneityPMF_apply, homogeneityProb_eq_zero_of_notMem hi]; simp
  rw [htsum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
    Real.negMulLog_nonneg (homogeneityProb_nonneg f i) (homogeneityProb_le_one f i)),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦
      Real.negMulLog_nonneg (homogeneityProb_nonneg f i) (homogeneityProb_le_one f i))]
/-- Polynomials with identical monomial support have identical homogeneity entropy. -/
theorem homogeneityEntropy_eq_of_support_eq {f g : MvPolynomial σ R} (h : f.support = g.support) :
    homogeneityEntropy f = homogeneityEntropy g := by
  rw [homogeneityEntropy_def, homogeneityEntropy_def, degreeSpectrum_eq_of_support_eq h]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [homogeneityProb_eq_of_support_eq h i]
/-- Multiplying by `C c` for `c ∈ nonZeroDivisors R` preserves homogeneity entropy. -/
theorem homogeneityEntropy_C_mul_of_mem_nonZeroDivisors {c : R} (hc : c ∈ nonZeroDivisors R)
    (f : MvPolynomial σ R) : homogeneityEntropy (C c * f) = homogeneityEntropy f :=
  homogeneityEntropy_eq_of_support_eq (support_C_mul_of_mem_nonZeroDivisors hc f)
/-- Over `[NoZeroDivisors R]`, multiplying by `C c` (`c ≠ 0`) preserves homogeneity entropy. -/
theorem homogeneityEntropy_C_mul [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (f : MvPolynomial σ R) :
    homogeneityEntropy (C c * f) = homogeneityEntropy f :=
  homogeneityEntropy_eq_of_support_eq (support_C_mul hc f)
/-- Over `[NoZeroDivisors R]`, scalar multiplication by `c ≠ 0` preserves homogeneity entropy. -/
theorem homogeneityEntropy_smul [NoZeroDivisors R] {c : R} (hc : c ≠ 0) (f : MvPolynomial σ R) :
    homogeneityEntropy (c • f) = homogeneityEntropy f := by
  rw [smul_eq_C_mul, homogeneityEntropy_C_mul hc f]
/-- Renaming variables along an injective map preserves homogeneity entropy. -/
theorem homogeneityEntropy_rename_of_injective {τ : Type*} {e : σ → τ} (he : Function.Injective e)
    (f : MvPolynomial σ R) : homogeneityEntropy (rename e f) = homogeneityEntropy f := by
  classical
  have hsupp : (rename e f).support.card = f.support.card := by
    rw [support_rename_of_injective he,
      Finset.card_image_of_injective _ (Finsupp.mapDomain_injective he)]
  have hfib (i : ℕ) : (degreeFiber (rename e f) i).card = (degreeFiber f i).card := by
    rw [degreeFiber_def, degreeFiber_def, support_rename_of_injective he, Finset.filter_image,
      Finset.filter_congr fun α _ ↦ by rw [Finsupp.degree_mapDomain],
      Finset.card_image_of_injective _ (Finsupp.mapDomain_injective he)]
  rw [homogeneityEntropy_def, homogeneityEntropy_def, degreeSpectrum_rename_of_injective he]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by
    simp only [homogeneityProb_def, hfib i, hsupp])
end HomogeneityEntropy
/-- Negating a polynomial preserves its homogeneity entropy. -/
@[simp, grind =] theorem homogeneityEntropy_neg [CommRing R] (f : MvPolynomial σ R) :
    homogeneityEntropy (-f) = homogeneityEntropy f :=
  homogeneityEntropy_eq_of_support_eq (support_neg_eq f)

/-! ### 5. Vanishing of homogeneity entropy for homogeneous polynomials -/
section HomogeneousCharacterization
variable [CommSemiring R]
/-- `f` is homogeneous of degree `d` iff every `i ∈ degreeSpectrum f` equals `d`. -/
theorem isHomogeneous_iff_forall_mem_degreeSpectrum {f : MvPolynomial σ R} {d : ℕ} :
    f.IsHomogeneous d ↔ ∀ i ∈ degreeSpectrum f, i = d := by
  simp only [IsHomogeneous, IsWeightedHomogeneous, mem_degreeSpectrum_iff,
    Finsupp.degree_eq_weight_one, ← mem_support_iff]
  exact ⟨fun hf i ⟨α, hα, hdeg⟩ ↦ hdeg.symm.trans (hf hα), fun h α hα ↦ h _ ⟨α, hα, rfl⟩⟩
/-- `f` is homogeneous of degree `d` if and only if `degreeSpectrum f ⊆ {d}`. -/
theorem isHomogeneous_iff_degreeSpectrum_subset_singleton {f : MvPolynomial σ R} {d : ℕ} :
    f.IsHomogeneous d ↔ degreeSpectrum f ⊆ {d} := by
  rw [isHomogeneous_iff_forall_mem_degreeSpectrum, Finset.subset_singleton_iff']
/-- For a nonzero homogeneous polynomial `f` of degree `d`, `degreeSpectrum f = {d}`. -/
theorem degreeSpectrum_eq_singleton_of_isHomogeneous {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) (hne : f ≠ 0) : degreeSpectrum f = {d} :=
  (Finset.subset_singleton_iff.mp (isHomogeneous_iff_degreeSpectrum_subset_singleton.mp hf))
    |>.resolve_left (degreeSpectrum_nonempty_iff.mpr hne).ne_empty
/-- For a homogeneous polynomial `f` of degree `d`, `degreeFiber f d = f.support`. -/
theorem degreeFiber_eq_support_of_isHomogeneous {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) : degreeFiber f d = f.support := by
  rw [degreeFiber_eq_support_homogeneousComponent, homogeneousComponent_eq_self hf]
/-- For a nonzero homogeneous polynomial `f` of degree `d`, `homogeneityProb f d = 1`. -/
theorem homogeneityProb_self_of_isHomogeneous {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) (hne : f ≠ 0) : homogeneityProb f d = 1 := by
  have hcard : (f.support.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (support_nonempty.mpr hne))
  rw [homogeneityProb_def, degreeFiber_eq_support_of_isHomogeneous hf, div_self hcard]
/-- $p_f(i) = 1$ if and only if $f \ne 0$ and $f$ is homogeneous of degree $i$. -/
theorem homogeneityProb_eq_one_iff {f : MvPolynomial σ R} {i : ℕ} :
    homogeneityProb f i = 1 ↔ f ≠ 0 ∧ f.IsHomogeneous i := by
  refine ⟨fun h1 ↦ ?_, fun ⟨hne, hf⟩ ↦ homogeneityProb_self_of_isHomogeneous hf hne⟩
  have hne : f ≠ 0 := by rintro rfl; simp at h1
  have hcard_pos : (0 : ℝ) < f.support.card :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (support_nonempty.mpr hne))
  rw [homogeneityProb_def, div_eq_iff hcard_pos.ne', one_mul, Nat.cast_inj] at h1
  have heq : degreeFiber f i = f.support :=
    Finset.eq_of_subset_of_card_le (degreeFiber_subset_support f i) h1.ge
  refine ⟨hne, isHomogeneous_iff_forall_mem_degreeSpectrum.mpr fun j hj ↦ ?_⟩
  obtain ⟨α, hα, rfl⟩ := mem_degreeSpectrum_iff.mp hj
  rw [← heq, mem_degreeFiber_iff] at hα; exact hα.2
/-- `(degreeSpectrum f).card ≤ 1` if and only if `f` is homogeneous of some degree `d`. -/
theorem card_degreeSpectrum_le_one_iff_exists_isHomogeneous {f : MvPolynomial σ R} :
    (degreeSpectrum f).card ≤ 1 ↔ ∃ d, f.IsHomogeneous d := by
  rw [Finset.card_le_one_iff_subset_singleton]
  exact exists_congr fun _ ↦ isHomogeneous_iff_degreeSpectrum_subset_singleton.symm
/-- `(degreeSpectrum f).card = 1` iff `f ≠ 0` and `f` is homogeneous of some degree `d`. -/
theorem card_degreeSpectrum_eq_one_iff {f : MvPolynomial σ R} :
    (degreeSpectrum f).card = 1 ↔ f ≠ 0 ∧ ∃ d, f.IsHomogeneous d := by
  rw [Finset.card_eq_one]
  refine ⟨fun ⟨d, hd⟩ ↦ ⟨degreeSpectrum_nonempty_iff.mp (hd ▸ Finset.singleton_nonempty d),
      d, isHomogeneous_iff_degreeSpectrum_subset_singleton.mpr (hd ▸ Subset.rfl)⟩,
    fun ⟨hne, d, hd⟩ ↦ ⟨d, degreeSpectrum_eq_singleton_of_isHomogeneous hd hne⟩⟩
/-- If `f` is homogeneous of degree `d`, then $\mathrm{E}_f = 0$. -/
theorem homogeneityEntropy_eq_zero_of_isHomogeneous {f : MvPolynomial σ R} {d : ℕ}
    (hf : f.IsHomogeneous d) : homogeneityEntropy f = 0 := by
  by_cases hne : f = 0
  · subst hne; exact homogeneityEntropy_zero
  · rw [homogeneityEntropy_def, degreeSpectrum_eq_singleton_of_isHomogeneous hf hne,
      Finset.sum_singleton, homogeneityProb_self_of_isHomogeneous hf hne, Real.logb_one,
      mul_zero, neg_zero]
/-- The homogeneity entropy of any polynomial `f` is nonnegative: $0 \le \mathrm{E}_f$. -/
theorem homogeneityEntropy_nonneg (f : MvPolynomial σ R) : 0 ≤ homogeneityEntropy f := by
  rw [homogeneityEntropy_eq_sum_negMulLog_div_log_two]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (Real.log_nonneg (by norm_num))
  exact Real.negMulLog_nonneg (homogeneityProb_nonneg f i) (homogeneityProb_le_one f i)
private lemma negMulLog_eq_zero_iff_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    Real.negMulLog x = 0 ↔ x = 0 ∨ x = 1 := by
  rw [Real.negMulLog_def, mul_eq_zero, neg_eq_zero, Real.log_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim Or.inl fun h1 ↦ Or.inr (Or.inr (Or.inl h1))⟩
  rcases h with rfl | rfl | rfl | h <;> first | exact Or.inl rfl | exact Or.inr rfl | linarith
/-- $\mathrm{E}_f = 0$ if and only if $f$ is homogeneous of some degree $d$. -/
theorem homogeneityEntropy_eq_zero_iff {f : MvPolynomial σ R} :
    homogeneityEntropy f = 0 ↔ ∃ d, f.IsHomogeneous d := by
  refine ⟨fun h0 ↦ ?_, fun ⟨d, hd⟩ ↦ homogeneityEntropy_eq_zero_of_isHomogeneous hd⟩
  by_cases hne : f = 0
  · subst hne; exact ⟨0, isHomogeneous_zero σ R 0⟩
  · have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [homogeneityEntropy_eq_sum_negMulLog_div_log_two, div_eq_zero_iff,
      or_iff_left hlog2.ne', Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
        Real.negMulLog_nonneg (homogeneityProb_nonneg f i) (homogeneityProb_le_one f i))] at h0
    obtain ⟨d, hd⟩ := degreeSpectrum_nonempty_iff.mpr hne
    have hd_zero_or_one := (negMulLog_eq_zero_iff_of_mem_Icc
      (homogeneityProb_nonneg f d) (homogeneityProb_le_one f d)).mp (h0 d hd)
    have hd_one : homogeneityProb f d = 1 :=
      hd_zero_or_one.resolve_left (homogeneityProb_pos_iff.mpr hd).ne'
    exact ⟨d, (homogeneityProb_eq_one_iff.mp hd_one).2⟩
/-- $\mathrm{E}_f > 0$ if and only if $f$ is not homogeneous of any degree $d$. -/
theorem homogeneityEntropy_pos_iff {f : MvPolynomial σ R} :
    0 < homogeneityEntropy f ↔ ∀ d, ¬ f.IsHomogeneous d := by
  rw [lt_iff_le_and_ne, and_iff_right (homogeneityEntropy_nonneg f), ne_comm, ne_eq,
    homogeneityEntropy_eq_zero_iff, not_exists]
/-- $\mathrm{E}_f > 0$ if and only if $1 < |\Omega_f|$. -/
theorem homogeneityEntropy_pos_iff_one_lt_card_degreeSpectrum {f : MvPolynomial σ R} :
    0 < homogeneityEntropy f ↔ 1 < (degreeSpectrum f).card := by
  rw [homogeneityEntropy_pos_iff, ← not_exists,
    ← card_degreeSpectrum_le_one_iff_exists_isHomogeneous, not_le]
/-- Every monomial `monomial d c` has zero homogeneity entropy. -/
@[simp, grind =] theorem homogeneityEntropy_monomial (d : σ →₀ ℕ) (c : R) :
    homogeneityEntropy (monomial d c) = 0 :=
  homogeneityEntropy_eq_zero_of_isHomogeneous (isHomogeneous_monomial c rfl)
/-- Every constant polynomial `C c` has zero homogeneity entropy. -/
@[simp, grind =] theorem homogeneityEntropy_C (c : R) :
    homogeneityEntropy (C c : MvPolynomial σ R) = 0 :=
  homogeneityEntropy_eq_zero_of_isHomogeneous (isHomogeneous_C σ c)
/-- The constant polynomial `1` has zero homogeneity entropy. -/
@[simp, grind =] theorem homogeneityEntropy_one : homogeneityEntropy (1 : MvPolynomial σ R) = 0 :=
  homogeneityEntropy_eq_zero_of_isHomogeneous (isHomogeneous_one σ R)
/-- Every single variable `X s` has zero homogeneity entropy. -/
@[simp, grind =] theorem homogeneityEntropy_X (s : σ) :
    homogeneityEntropy (X s : MvPolynomial σ R) = 0 :=
  homogeneityEntropy_eq_zero_of_isHomogeneous (isHomogeneous_X R s)
/-- Every pure variable power `X s ^ n` has zero homogeneity entropy. -/
@[simp, grind =] theorem homogeneityEntropy_X_pow (s : σ) (n : ℕ) :
    homogeneityEntropy (X s ^ n : MvPolynomial σ R) = 0 :=
  homogeneityEntropy_eq_zero_of_isHomogeneous (isHomogeneous_X_pow s n)
/-- Homogeneity entropy does not distinguish a monomial from any homogeneous polynomial. -/
theorem homogeneityEntropy_monomial_eq_homogeneityEntropy_of_isHomogeneous (d : σ →₀ ℕ) (c : R)
    {f : MvPolynomial σ R} {d' : ℕ} (hf : f.IsHomogeneous d') :
    homogeneityEntropy (monomial d c) = homogeneityEntropy f := by
  rw [homogeneityEntropy_monomial, homogeneityEntropy_eq_zero_of_isHomogeneous hf]
/-- The sum of arbitrarily many variables $\sum_{i \in s} X_i$ has homogeneity entropy $0$. -/
@[simp, grind =] theorem homogeneityEntropy_sum_X (s : Finset σ) :
    homogeneityEntropy (∑ i ∈ s, (X i : MvPolynomial σ R)) = 0 :=
  homogeneityEntropy_eq_zero_of_isHomogeneous <|
    IsHomogeneous.sum s (fun i ↦ (X i : MvPolynomial σ R)) 1 fun i _ ↦ isHomogeneous_X R i
/-- Over `[Nontrivial R]`, $\sum_{i \in s} X_i$ has $|s|$ terms in its support and entropy $0$. -/
theorem card_support_sum_X [Nontrivial R] (s : Finset σ) :
    (∑ i ∈ s, (X i : MvPolynomial σ R)).support.card = s.card := by
  classical
  have hsupp : (∑ i ∈ s, (X i : MvPolynomial σ R)).support = s.image (Finsupp.single · 1) := by
    ext α; simp only [mem_support_iff, coeff_sum, coeff_X, Finset.mem_image]
    refine ⟨fun h ↦ ?_, fun ⟨i, hi, hα⟩ ↦ ?_⟩
    · by_contra! hno
      exact h (Finset.sum_eq_zero fun i hi ↦ by simp [hno i hi])
    · subst hα
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Finsupp.single_left_inj one_ne_zero, hji])
        fun his ↦ absurd hi his]
      simp
  rw [hsupp, Finset.card_image_of_injective _ (Finsupp.single_left_injective one_ne_zero)]
end HomogeneousCharacterization

/-! ### 6. Binomials and the $\{0, 1\}$ entropy dichotomy -/
section BinomialDichotomy
variable [CommRing R]
/-- The degree spectrum of a binomial (`MvPolynomial.IsBinomial`) has cardinality at most $2$. -/
lemma card_degreeSpectrum_le_two_of_isBinomial {f : MvPolynomial σ R} (hb : f.IsBinomial) :
    (degreeSpectrum f).card ≤ 2 :=
  (card_degreeSpectrum_le_card_support f).trans hb.card_support_le_two
/-- A non-homogeneous binomial has exactly $2$ terms in its monomial support. -/
lemma card_support_eq_two_of_isBinomial_not_isHomogeneous {f : MvPolynomial σ R}
    (hb : f.IsBinomial) (hf : ∀ d, ¬ f.IsHomogeneous d) : f.support.card = 2 := by
  have hle : f.support.card ≤ 2 := hb.card_support_le_two
  have hgt : 1 < f.support.card := by
    by_contra! h1
    obtain ⟨d, hd⟩ := card_degreeSpectrum_le_one_iff_exists_isHomogeneous.mp
      ((card_degreeSpectrum_le_card_support f).trans h1)
    exact hf d hd
  omega
/-- A non-homogeneous binomial has degree spectrum of cardinality $2$. -/
lemma card_degreeSpectrum_eq_two_of_isBinomial_not_isHomogeneous {f : MvPolynomial σ R}
    (hb : f.IsBinomial) (hf : ∀ d, ¬ f.IsHomogeneous d) : (degreeSpectrum f).card = 2 := by
  have hpos : 1 < (degreeSpectrum f).card :=
    homogeneityEntropy_pos_iff_one_lt_card_degreeSpectrum.mp (homogeneityEntropy_pos_iff.mpr hf)
  have hle : (degreeSpectrum f).card ≤ 2 := card_degreeSpectrum_le_two_of_isBinomial hb
  omega
/-- If a binomial `f` is homogeneous of degree `d`, then $\mathrm{E}_f = 0$. -/
theorem homogeneityEntropy_eq_zero_of_isBinomial_isHomogeneous {f : MvPolynomial σ R} {d : ℕ}
    (_hb : f.IsBinomial) (hf : f.IsHomogeneous d) : homogeneityEntropy f = 0 :=
  homogeneityEntropy_eq_zero_of_isHomogeneous hf
private lemma card_degreeFiber_eq_one_of_isBinomial_not_isHomogeneous {f : MvPolynomial σ R}
    (hb : f.IsBinomial) (hf : ∀ d, ¬ f.IsHomogeneous d) {i : ℕ} (hi : i ∈ degreeSpectrum f) :
    (degreeFiber f i).card = 1 := by
  obtain ⟨a, b, hab, hspec⟩ :=
    Finset.card_eq_two.mp (card_degreeSpectrum_eq_two_of_isBinomial_not_isHomogeneous hb hf)
  have hsum : (degreeFiber f a).card + (degreeFiber f b).card = 2 := by
    simpa [hspec, Finset.sum_pair hab, card_support_eq_two_of_isBinomial_not_isHomogeneous hb hf]
      using sum_card_degreeFiber f
  have ha := card_degreeFiber_pos_iff.mpr (hspec ▸ Finset.mem_insert_self a {b})
  have hb' := card_degreeFiber_pos_iff.mpr (hspec ▸ Finset.mem_insert_of_mem
    (Finset.mem_singleton_self b))
  rw [hspec, Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> omega
private lemma homogeneityProb_eq_half_of_isBinomial_not_isHomogeneous {f : MvPolynomial σ R}
    (hb : f.IsBinomial) (hf : ∀ d, ¬ f.IsHomogeneous d) {i : ℕ} (hi : i ∈ degreeSpectrum f) :
    homogeneityProb f i = 1 / 2 := by
  rw [homogeneityProb_def, card_degreeFiber_eq_one_of_isBinomial_not_isHomogeneous hb hf hi,
    card_support_eq_two_of_isBinomial_not_isHomogeneous hb hf]; norm_num
/-- If a binomial `f` is not homogeneous, then $\mathrm{E}_f = 1$. -/
theorem homogeneityEntropy_eq_one_of_isBinomial_not_isHomogeneous {f : MvPolynomial σ R}
    (hb : f.IsBinomial) (hf : ∀ d, ¬ f.IsHomogeneous d) : homogeneityEntropy f = 1 := by
  have hcard := card_degreeSpectrum_eq_two_of_isBinomial_not_isHomogeneous hb hf
  have hlog : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [Real.logb, one_div, Real.log_inv, neg_div, div_self (Real.log_pos (by norm_num)).ne']
  rw [homogeneityEntropy_def, show (∑ i ∈ degreeSpectrum f, homogeneityProb f i *
      Real.logb 2 (homogeneityProb f i)) = ∑ _ ∈ degreeSpectrum f, (-(1 / 2 : ℝ)) from
    Finset.sum_congr rfl fun i hi ↦ by
      rw [homogeneityProb_eq_half_of_isBinomial_not_isHomogeneous hb hf hi, hlog]; ring,
    Finset.sum_const, hcard]; norm_num
/-- If `f` is a binomial, then $\mathrm{E}_f$ is $0$ if $f$ is homogeneous and $1$ otherwise. -/
theorem homogeneityEntropy_eq_ite_of_isBinomial (f : MvPolynomial σ R)
    [Decidable (∃ d, f.IsHomogeneous d)] (hb : f.IsBinomial) :
    homogeneityEntropy f = if ∃ d, f.IsHomogeneous d then 0 else 1 := by
  split_ifs with h
  · exact homogeneityEntropy_eq_zero_of_isHomogeneous h.choose_spec
  · push Not at h; exact homogeneityEntropy_eq_one_of_isBinomial_not_isHomogeneous hb h
/-- Dichotomy for a binomial: either `E_f = 0` and homogeneous, or `E_f = 1` and non-homogeneous. -/
theorem homogeneityEntropy_dichotomy_of_isBinomial {f : MvPolynomial σ R} (hb : f.IsBinomial) :
    (homogeneityEntropy f = 0 ∧ ∃ d, f.IsHomogeneous d) ∨
      (homogeneityEntropy f = 1 ∧ ∀ d, ¬ f.IsHomogeneous d) := by
  by_cases h : ∃ d, f.IsHomogeneous d
  · exact Or.inl ⟨homogeneityEntropy_eq_zero_of_isHomogeneous h.choose_spec, h⟩
  · push Not at h; exact Or.inr ⟨homogeneityEntropy_eq_one_of_isBinomial_not_isHomogeneous hb h, h⟩
/-- The sum of two monomials is a binomial (`MvPolynomial.IsBinomial`). -/
theorem isBinomial_monomial_add_monomial (α β : σ →₀ ℕ) (c₁ c₂ : R) :
    (monomial α c₁ + monomial β c₂).IsBinomial := ⟨α, β, c₁, c₂, rfl⟩
/-- The sum of two monomials of equal total degree `α.degree = β.degree` has entropy $0$. -/
theorem homogeneityEntropy_monomial_add_monomial_of_degree_eq {α β : σ →₀ ℕ}
    (hdeg : α.degree = β.degree) (c₁ c₂ : R) :
    homogeneityEntropy (monomial α c₁ + monomial β c₂) = 0 :=
  homogeneityEntropy_eq_zero_of_isHomogeneous
    ((isHomogeneous_monomial c₁ rfl).add (isHomogeneous_monomial c₂ hdeg.symm))
private lemma support_monomial_add_monomial [DecidableEq σ] {α β : σ →₀ ℕ} (hαβ : α ≠ β)
    {c₁ c₂ : R} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (monomial α c₁ + monomial β c₂).support = {α, β} := by
  ext γ
  rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
    coeff_monomial, Finset.mem_insert, Finset.mem_singleton]
  by_cases hγα : α = γ
  · subst hγα; simp [hαβ.symm, hc₁]
  · by_cases hγβ : β = γ
    · subst hγβ; simp [hαβ, hc₂]
    · simp [hγα, hγβ, Ne.symm hγα, Ne.symm hγβ]
/-- The sum of two nonzero monomials of distinct degrees `α.degree ≠ β.degree` has entropy $1$. -/
theorem homogeneityEntropy_monomial_add_monomial_of_degree_ne {α β : σ →₀ ℕ}
    (hdeg : α.degree ≠ β.degree) {c₁ c₂ : R} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    homogeneityEntropy (monomial α c₁ + monomial β c₂) = 1 := by
  classical
  refine homogeneityEntropy_eq_one_of_isBinomial_not_isHomogeneous
    (isBinomial_monomial_add_monomial α β c₁ c₂) fun d hd ↦ hdeg ?_
  have hsupp := support_monomial_add_monomial (fun h ↦ hdeg (congrArg Finsupp.degree h)) hc₁ hc₂
  have hd_iff := isHomogeneous_iff_forall_mem_degreeSpectrum.mp hd
  exact (hd_iff _ (degree_mem_degreeSpectrum_of_mem_support (hsupp ▸ by simp))).trans
    (hd_iff _ (degree_mem_degreeSpectrum_of_mem_support (hsupp ▸ by simp))).symm
end BinomialDichotomy

/-! ### 7. Universal entropy bounds and uniform maximum-entropy characterization -/
section EntropyBoundsAndUniformity
variable [CommSemiring R]
/-- For any nonzero polynomial `f : MvPolynomial σ R`, $\mathrm{E}_f \le \log_2 |\Omega_f|$. -/
theorem homogeneityEntropy_le_logb_card {f : MvPolynomial σ R} (hf : f ≠ 0) :
    homogeneityEntropy f ≤ Real.logb 2 (degreeSpectrum f).card := by
  rw [homogeneityEntropy_eq_pmfShannonEntropyReal_div_log_two hf, Real.logb]
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  simpa [card_support_homogeneityPMF f hf] using
    InformationTheory.pmfShannonEntropyReal_le_log_card (homogeneityPMF f hf).restrictSupport
/-- Combined lower and upper bounds $0 \le \mathrm{E}_f \le \log_2 |\Omega_f|$ for `f ≠ 0`. -/
theorem homogeneityEntropy_bounds {f : MvPolynomial σ R} (hf : f ≠ 0) :
    0 ≤ homogeneityEntropy f ∧ homogeneityEntropy f ≤ Real.logb 2 (degreeSpectrum f).card :=
  ⟨homogeneityEntropy_nonneg f, homogeneityEntropy_le_logb_card hf⟩
/-- For any nonzero `f : MvPolynomial σ R`, $\mathrm{E}_f \le \log_2 |\mathrm{supp}(f)|$. -/
theorem homogeneityEntropy_le_logb_card_support {f : MvPolynomial σ R} (hf : f ≠ 0) :
    homogeneityEntropy f ≤ Real.logb 2 f.support.card := by
  refine (homogeneityEntropy_le_logb_card hf).trans ?_
  rw [Real.logb, Real.logb]
  exact div_le_div_of_nonneg_right (Real.log_le_log
    (Nat.cast_pos.mpr (card_degreeSpectrum_pos_iff.mpr hf))
    (Nat.cast_le.mpr (card_degreeSpectrum_le_card_support f))) (Real.log_nonneg (by norm_num))
/-- **Shannon's uniform maximum-entropy characterization for homogeneity entropy**: for `f ≠ 0`,
$\mathrm{E}_f = \log_2 |\Omega_f|$ iff $p_f(i) = 1 / |\Omega_f|$ for every $i \in \Omega_f$. -/
theorem homogeneityEntropy_eq_logb_card_iff {f : MvPolynomial σ R} (hf : f ≠ 0) :
    homogeneityEntropy f = Real.logb 2 (degreeSpectrum f).card ↔
      ∀ i ∈ degreeSpectrum f, homogeneityProb f i = 1 / ((degreeSpectrum f).card : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hne : Nonempty (homogeneityPMF f hf).support :=
    let ⟨i, hi⟩ := degreeSpectrum_nonempty_iff.mpr hf
    ⟨⟨i, by rw [support_homogeneityPMF f hf, Finset.mem_coe]; exact hi⟩⟩
  rw [homogeneityEntropy_eq_pmfShannonEntropyReal_div_log_two hf, Real.logb,
    div_left_inj₀ hlog2.ne', ← card_support_homogeneityPMF f hf,
    InformationTheory.pmfShannonEntropyReal_eq_log_card_iff,
    card_support_homogeneityPMF f hf, PMF.ext_iff]
  refine ⟨fun h i hi ↦ ?_, fun h ⟨i, hi⟩ ↦ ?_⟩
  · have hx := congrArg ENNReal.toReal
      (h ⟨i, by rw [support_homogeneityPMF f hf, Finset.mem_coe]; exact hi⟩)
    rwa [PMF.restrictSupport_apply, homogeneityPMF_apply, PMF.uniformFintype_apply,
      card_support_homogeneityPMF f hf, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← one_div] at hx
  · have hi' : i ∈ degreeSpectrum f := by simpa [support_homogeneityPMF f hf] using hi
    rw [PMF.restrictSupport_apply, PMF.uniformFintype_apply, card_support_homogeneityPMF f hf,
      homogeneityPMF_apply_ofReal, h i hi', one_div,
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (card_degreeSpectrum_pos_iff.mpr hf)),
      ENNReal.ofReal_natCast]
/-- For `f ≠ 0`, $p_f$ is uniform on $\Omega_f$ iff all degree fibers have equal size. -/
theorem forall_homogeneityProb_eq_inv_card_iff_card_degreeFiber_eq {f : MvPolynomial σ R}
    (hf : f ≠ 0) :
    (∀ i ∈ degreeSpectrum f, homogeneityProb f i = 1 / ((degreeSpectrum f).card : ℝ)) ↔
      ∀ i ∈ degreeSpectrum f, ∀ j ∈ degreeSpectrum f,
        (degreeFiber f i).card = (degreeFiber f j).card := by
  have hsupp_ne : (f.support.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (support_nonempty.mpr hf))
  have hspec_ne : ((degreeSpectrum f).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_degreeSpectrum_pos_iff.mpr hf).ne'
  refine ⟨fun h i hi j hj ↦ ?_, fun h i hi ↦ ?_⟩
  · have hij : homogeneityProb f i = homogeneityProb f j := (h i hi).trans (h j hj).symm
    rw [homogeneityProb_def, homogeneityProb_def, div_left_inj₀ hsupp_ne, Nat.cast_inj] at hij
    exact hij
  · have hsum : f.support.card = (degreeSpectrum f).card * (degreeFiber f i).card := by
      rw [← sum_card_degreeFiber f, Finset.sum_congr rfl (fun j hj ↦ h j hj i hi),
        Finset.sum_const, smul_eq_mul]
    rw [homogeneityProb_def, hsum, Nat.cast_mul]
    field_simp [hspec_ne, Nat.cast_ne_zero.mpr (card_degreeFiber_pos_iff.mpr hi).ne']
/-- For `f ≠ 0`, $\mathrm{E}_f = \log_2 |\Omega_f|$ iff all degree fibers have equal size. -/
theorem homogeneityEntropy_eq_logb_card_iff_card_degreeFiber_eq {f : MvPolynomial σ R}
    (hf : f ≠ 0) :
    homogeneityEntropy f = Real.logb 2 (degreeSpectrum f).card ↔
      ∀ i ∈ degreeSpectrum f, ∀ j ∈ degreeSpectrum f,
        (degreeFiber f i).card = (degreeFiber f j).card :=
  (homogeneityEntropy_eq_logb_card_iff hf).trans
    (forall_homogeneityProb_eq_inv_card_iff_card_degreeFiber_eq hf)
end EntropyBoundsAndUniformity
end Papers.arxiv_2606_07321
