module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Mingyu Liu, "Refinements of
   Alon-Babai-Suzuki-type intersection theorems via non-shadows and binomial support",
   arXiv:2603.10309, https://arxiv.org/abs/2603.10309. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.LinearAlgebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.RingTheory.Polynomial.Binomial.Basis

import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Core Definitions: ABS Bounds, Level Shadows, Non-Shadows, and Binomial Support

This module develops the shared definitions and algebraic API for Jiangdong Ai and Mingyu Liu,
*Refinements of Alon–Babai–Suzuki-type intersection theorems via non-shadows and binomial support*
(`arXiv:2603.10309`):

1. **Alon–Babai–Suzuki upper-level binomial sum**: `absBound n s r` represents
   $N(n, s, r) = \sum_{j = s - r + 1}^{s} \binom{n}{j}$, together with Hamming-ball splitting and
   strict comparison $N(n, s, r) > \binom{n}{s}$ for $2 \le r \le s \le n$.
2. **Level $t$-shadows and $t$-non-shadows**: `levelShadow t 𝓕` ($\partial_t \mathcal{F}$) and
   `nonShadow t 𝓕` ($\mathcal{N}_t(\mathcal{F}) = \binom{X}{t} \setminus \partial_t \mathcal{F}$),
   bridged to `Finset.shadow` on uniform set families and to `Finset.subsetMonomial` vanishing.
3. **Binomial polynomials, annihilator polynomials, and binomial support**: `binomPoly F j`,
   `annihilatorPoly L`, the truncated binomial basis `binomDegreeLTBasis` over any field where
   $0!, \dots, s!$ are invertible, modular coefficients/support `modBinomCoeff` and
   `modBinomSupport` over $\mathbb{F}_p$ ($s < p$), and real coefficients/support `realBinomCoeff`
   and `realBinomSupport` over $\mathbb{R}$ via `TauCeti.binomialPolynomialBasis`.

## Main declarations

* `Papers.«arxiv-2603.10309».absBound`: the Alon–Babai–Suzuki sum $N(n, s, r)$.
* `Papers.«arxiv-2603.10309».levelShadow`: the $t$-shadow $\partial_t \mathcal{F}$.
* `Papers.«arxiv-2603.10309».nonShadow`: the $t$-non-shadow $\mathcal{N}_t(\mathcal{F})$.
* `Papers.«arxiv-2603.10309».binomPoly`: the binomial polynomial $(j!)^{-1} (X)_j \in F[X]$.
* `Papers.«arxiv-2603.10309».annihilatorPoly`: $P_L(X) = \prod_{\ell \in L} (X - \ell)$.
* `Papers.«arxiv-2603.10309».binomDegreeLTBasis`: basis of $F[X]_{< s + 1}$ formed by
  $\binom{X}{0}, \dots, \binom{X}{s}$ when $j! \neq 0$ in $F$ for all $j \le s$.
* `Papers.«arxiv-2603.10309».fieldBinomCoeff`, `Papers.«arxiv-2603.10309».fieldBinomSupport`:
  field-polymorphic binomial expansion coefficients and binomial support of $P_L$.
* `Papers.«arxiv-2603.10309».modBinomCoeff`, `Papers.«arxiv-2603.10309».modBinomSupport`:
  modular binomial coefficients $c_j(L)$ and support $\mathrm{bsupp}(L)$ over $\mathbb{F}_p$.
* `Papers.«arxiv-2603.10309».realBinomCoeff`, `Papers.«arxiv-2603.10309».realBinomSupport`:
  nonmodular binomial coefficients $c_j(L)$ and support $\mathrm{bsupp}(L)$ in $\mathbb{R}[X]$.

## Source correspondence

From `new.tex` (`arXiv:2603.10309`):

- `\label{eq:Nnsr}` (`new.tex:81-83`): `absBound`, `absBound_def`, `sum_range_add_absBound`,
  `choose_lt_absBound`.
- `new.tex:103-111` ($t$-shadow $\partial_t \mathcal{F}$ and $t$-non-shadow
  $\mathcal{N}_t(\mathcal{F})$): `levelShadow`, `nonShadow`, `card_nonShadow_add_card_levelShadow`,
  `card_nonShadow_eq_sub`, `levelShadow_eq_shadow_iterate_of_sized`.
- `\label{eq:PL-expand-intro}` (`new.tex:141-153`), `\label{eq:PL-expand}` (`new.tex:485-493`):
  `binomPoly`, `annihilatorPoly`, `binomDegreeLTBasis`, `modBinomCoeff`, `modBinomSupport`,
  `annihilatorPoly_eq_sum_modBinomCoeff`, `modBinomCoeff_unique`.
- `new.tex:660-667` (binomial expansion and support in $\mathbb{R}[X]$): `realBinomCoeff`,
  `realBinomSupport`, `annihilatorPoly_eq_sum_realBinomCoeff`, `realBinomCoeff_eq_fieldBinomCoeff`.
-/

public section

namespace Papers.arxiv_2603_10309

open Finset Polynomial
open scoped FinsetFamily

/-! ### 1. Alon–Babai–Suzuki Binomial Sum $N(n, s, r)$ -/

/-- The Alon–Babai–Suzuki upper-level binomial sum
$N(n, s, r) = \sum_{j = s - r + 1}^{s} \binom{n}{j}$. -/
def absBound (n s r : ℕ) : ℕ :=
  ∑ j ∈ Icc (s - r + 1) s, n.choose j

/-- Definitional unfolding of `absBound`. -/
theorem absBound_def (n s r : ℕ) :
    absBound n s r = ∑ j ∈ Icc (s - r + 1) s, n.choose j := by
  rfl

@[simp]
theorem absBound_zero_right (n s : ℕ) : absBound n s 0 = 0 := by
  simp [absBound]

/-- At $r = 1 \le s$, `absBound n s 1` reduces to the single binomial coefficient $\binom{n}{s}$. -/
theorem absBound_one_right {n s : ℕ} (hs : 1 ≤ s) :
    absBound n s 1 = n.choose s := by
  have hIcc : Icc (s - 1 + 1) s = {s} := by
    rw [Nat.sub_add_cancel hs, Icc_self]
  simp [absBound, hIcc]

/-- Splitting the full Hamming-ball binomial sum $\sum_{i = 0}^{s} \binom{n}{i}$ into its lower
$s - r + 1$ levels and `absBound n s r` when $r \le s$. -/
theorem sum_range_add_absBound (n : ℕ) {s r : ℕ} (hrs : r ≤ s) :
    (∑ i ∈ range (s - r + 1), n.choose i) + absBound n s r =
      ∑ i ∈ range (s + 1), n.choose i := by
  rw [absBound]
  have hunion : range (s - r + 1) ∪ Icc (s - r + 1) s = range (s + 1) := by
    ext j
    simp only [mem_union, mem_range, mem_Icc]
    omega
  have hdisj : Disjoint (range (s - r + 1)) (Icc (s - r + 1) s) := by
    rw [disjoint_left]
    intro j hj1 hj2
    rw [mem_range] at hj1
    rw [mem_Icc] at hj2
    omega
  rw [← sum_union hdisj, hunion]

/-- Whenever $2 \le r \le s$ and $s \le n$, `absBound n s r` strictly exceeds $\binom{n}{s}$. -/
theorem choose_lt_absBound {n s r : ℕ} (hr2 : 2 ≤ r) (hrs : r ≤ s) (hsn : s ≤ n) :
    n.choose s < absBound n s r := by
  rw [absBound]
  have hs_mem : s ∈ Icc (s - r + 1) s := mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hs1_mem : s - 1 ∈ (Icc (s - r + 1) s).erase s := by
    rw [mem_erase, mem_Icc]
    omega
  rw [← add_sum_erase _ _ hs_mem]
  have hpos : 0 < n.choose (s - 1) := Nat.choose_pos (by omega)
  have hle : n.choose (s - 1) ≤ ∑ j ∈ (Icc (s - r + 1) s).erase s, n.choose j :=
    single_le_sum (fun _ _ ↦ Nat.zero_le _) hs1_mem
  omega

/-! ### 2. Level $t$-Shadows and $t$-Non-Shadows -/

section Shadows

variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Characterization of families supported on sizes in $K$: $\mathcal{F} \subseteq \bigcup_{k \in K}
\binom{X}{k}$ holds if and only if `#F ∈ K` for every $F \in \mathcal{F}$. -/
theorem subset_biUnion_powersetCard_univ_iff {K : Finset ℕ} {𝓕 : Finset (Finset α)} :
    𝓕 ⊆ K.biUnion (fun k ↦ (univ : Finset α).powersetCard k) ↔ ∀ F ∈ 𝓕, #F ∈ K := by
  constructor
  · intro h F hF
    rcases mem_biUnion.mp (h hF) with ⟨k, hk, hFk⟩
    rwa [mem_powersetCard_univ.mp hFk]
  · intro h F hF
    exact mem_biUnion.mpr ⟨#F, h F hF, mem_powersetCard_univ.mpr rfl⟩

/-- The $t$-shadow $\partial_t \mathcal{F} = \{T \in \binom{X}{t} : \exists F \in \mathcal{F},\,
T \subseteq F\}$ of a set family $\mathcal{F}$ on a finite ground type $\alpha$. -/
def levelShadow (t : ℕ) (𝓕 : Finset (Finset α)) : Finset (Finset α) :=
  ((univ : Finset α).powersetCard t).filter fun T ↦ ∃ F ∈ 𝓕, T ⊆ F

/-- Definitional unfolding of `levelShadow`. -/
theorem levelShadow_def (t : ℕ) (𝓕 : Finset (Finset α)) :
    levelShadow t 𝓕 = ((univ : Finset α).powersetCard t).filter fun T ↦ ∃ F ∈ 𝓕, T ⊆ F := by
  rfl

@[simp]
theorem mem_levelShadow_iff {t : ℕ} {𝓕 : Finset (Finset α)} {T : Finset α} :
    T ∈ levelShadow t 𝓕 ↔ #T = t ∧ ∃ F ∈ 𝓕, T ⊆ F := by
  simp [levelShadow]

/-- Every member of `levelShadow t 𝓕` belongs to the $t$-th Boolean layer `powersetCard t univ`. -/
theorem levelShadow_subset_powersetCard (t : ℕ) (𝓕 : Finset (Finset α)) :
    levelShadow t 𝓕 ⊆ (univ : Finset α).powersetCard t :=
  filter_subset _ _

@[simp]
theorem levelShadow_empty (t : ℕ) :
    levelShadow t (∅ : Finset (Finset α)) = ∅ := by
  ext T
  simp

/-- On a $k$-uniform family $\mathcal{F}$ with $t \le k$, the level shadow `levelShadow t 𝓕`
agrees with the $(k - t)$-fold iterated Mathlib shadow `∂^[k - t] 𝓕`. -/
theorem levelShadow_eq_shadow_iterate_of_sized {k t : ℕ} {𝓕 : Finset (Finset α)}
    (h𝓕 : (𝓕 : Set (Finset α)).Sized k) (htk : t ≤ k) :
    levelShadow t 𝓕 = ∂^[k - t] 𝓕 := by
  ext T
  rw [mem_levelShadow_iff, mem_shadow_iterate_iff_exists_mem_card_add]
  constructor
  · rintro ⟨rfl, F, hF, hTF⟩
    exact ⟨F, hF, hTF, by rw [h𝓕 hF]; omega⟩
  · rintro ⟨F, hF, hTF, hcard⟩
    have hF_eq : #F = k := h𝓕 hF
    exact ⟨by omega, F, hF, hTF⟩

/-- The $t$-non-shadow $\mathcal{N}_t(\mathcal{F}) = \binom{X}{t} \setminus \partial_t \mathcal{F}$
of a set family $\mathcal{F}$ on a finite ground type $\alpha$. -/
def nonShadow (t : ℕ) (𝓕 : Finset (Finset α)) : Finset (Finset α) :=
  (univ : Finset α).powersetCard t \ levelShadow t 𝓕

/-- Definitional unfolding of `nonShadow`. -/
theorem nonShadow_def (t : ℕ) (𝓕 : Finset (Finset α)) :
    nonShadow t 𝓕 = (univ : Finset α).powersetCard t \ levelShadow t 𝓕 := by
  rfl

@[simp]
theorem mem_nonShadow_iff {t : ℕ} {𝓕 : Finset (Finset α)} {T : Finset α} :
    T ∈ nonShadow t 𝓕 ↔ #T = t ∧ ∀ F ∈ 𝓕, ¬ T ⊆ F := by
  simp only [nonShadow, mem_sdiff, mem_powersetCard_univ, mem_levelShadow_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun F hF hTF ↦ h2 ⟨h1, F, hF, hTF⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun ⟨_, F, hF, hTF⟩ ↦ h2 F hF hTF⟩

/-- Every member of `nonShadow t 𝓕` belongs to the $t$-th Boolean layer `powersetCard t univ`. -/
theorem nonShadow_subset_powersetCard (t : ℕ) (𝓕 : Finset (Finset α)) :
    nonShadow t 𝓕 ⊆ (univ : Finset α).powersetCard t :=
  sdiff_subset

/-- `nonShadow t 𝓕` and `levelShadow t 𝓕` are disjoint on every level $t$. -/
theorem disjoint_nonShadow_levelShadow (t : ℕ) (𝓕 : Finset (Finset α)) :
    Disjoint (nonShadow t 𝓕) (levelShadow t 𝓕) :=
  sdiff_disjoint

/-- Non-shadows on distinct levels $i \neq j$ are disjoint. -/
theorem disjoint_nonShadow_of_ne {i j : ℕ} (hij : i ≠ j) (𝓕 : Finset (Finset α)) :
    Disjoint (nonShadow i 𝓕) (nonShadow j 𝓕) :=
  (disjoint_powersetCard_of_ne hij univ univ).mono
    (nonShadow_subset_powersetCard i 𝓕) (nonShadow_subset_powersetCard j 𝓕)

@[simp]
theorem nonShadow_empty (t : ℕ) :
    nonShadow t (∅ : Finset (Finset α)) = (univ : Finset α).powersetCard t := by
  simp [nonShadow]

/-- Exact partition of the $t$-th Boolean layer between `nonShadow t 𝓕` and `levelShadow t 𝓕`. -/
theorem card_nonShadow_add_card_levelShadow (t : ℕ) (𝓕 : Finset (Finset α)) :
    #(nonShadow t 𝓕) + #(levelShadow t 𝓕) = (Fintype.card α).choose t := by
  rw [nonShadow, card_sdiff_add_card_eq_card (levelShadow_subset_powersetCard t 𝓕),
    card_powersetCard, card_univ]

/-- The size of `levelShadow t 𝓕` never exceeds $\binom{|\alpha|}{t}$. -/
theorem card_levelShadow_le_choose (t : ℕ) (𝓕 : Finset (Finset α)) :
    #(levelShadow t 𝓕) ≤ (Fintype.card α).choose t := by
  have h := card_nonShadow_add_card_levelShadow t 𝓕
  omega

/-- Subtracted cardinality identity $|\mathcal{N}_t(\mathcal{F})| = \binom{|\alpha|}{t} -
|\partial_t \mathcal{F}|$. -/
theorem card_nonShadow_eq_sub (t : ℕ) (𝓕 : Finset (Finset α)) :
    #(nonShadow t 𝓕) = (Fintype.card α).choose t - #(levelShadow t 𝓕) := by
  have h := card_nonShadow_add_card_levelShadow t 𝓕
  omega

/-- Every subset-inclusion monomial indexed by $T \in \mathcal{N}_t(\mathcal{F})$ vanishes on all
members $A \in \mathcal{F}$. -/
theorem subsetMonomial_eq_zero_of_mem_nonShadow {K : Type*} [Semiring K] {t : ℕ}
    {𝓕 : Finset (Finset α)} {T A : Finset α} (hT : T ∈ nonShadow t 𝓕) (hA : A ∈ 𝓕) :
    subsetMonomial K T A = 0 := by
  simp [subsetMonomial_apply, (mem_nonShadow_iff.mp hT).2 A hA]

end Shadows

/-! ### 3. Binomial Polynomials, Annihilator Polynomials, and Binomial Support -/

section BinomialPolynomials

/-- The $j$-th binomial polynomial $(j!)^{-1} (X)_j \in F[X]$ over a field $F$. Whenever
$(j! : F) \neq 0$, this polynomial has degree $j$ and evaluates at $(m : F)$ to $\binom{m}{j}$. -/
noncomputable def binomPoly (F : Type*) [Field F] (j : ℕ) : F[X] :=
  (j.factorial : F)⁻¹ • descPochhammer F j

/-- Definitional unfolding of `binomPoly`. -/
theorem binomPoly_def (F : Type*) [Field F] (j : ℕ) :
    binomPoly F j = (j.factorial : F)⁻¹ • descPochhammer F j := by
  rfl

@[simp]
theorem binomPoly_zero (F : Type*) [Field F] : binomPoly F 0 = 1 := by
  simp [binomPoly]

/-- Scaling `binomPoly F j` by $j!$ recovers the descending Pochhammer polynomial $(X)_j$. -/
theorem factorial_smul_binomPoly {F : Type*} [Field F] {j : ℕ}
    (hj : (j.factorial : F) ≠ 0) :
    (j.factorial : F) • binomPoly F j = descPochhammer F j := by
  rw [binomPoly, smul_smul, mul_inv_cancel₀ hj, one_smul]

/-- Over $\mathbb{R}$, `binomPoly ℝ j` coincides with `TauCeti.binomialPolynomialBasis ℝ j`. -/
theorem binomPoly_real_eq_binomialPolynomialBasis (j : ℕ) :
    binomPoly ℝ j = TauCeti.binomialPolynomialBasis ℝ j := by
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [TauCeti.binomialPolynomialBasis_apply, binomPoly,
    ← TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer ℝ j,
    smul_smul, inv_mul_cancel₀ hfac, one_smul]

/-- Over $\mathbb{R}$, `binomPoly ℝ j` coincides with `Ring.choose (X : ℝ[X]) j`. -/
theorem binomPoly_real_eq_ringChoose (j : ℕ) :
    binomPoly ℝ j = Ring.choose (X : ℝ[X]) j := by
  have hfac : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hpoch : descPochhammer ℝ j = (j.factorial : ℝ) • Ring.choose (X : ℝ[X]) j := by
    rw [Nat.cast_smul_eq_nsmul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      ← eval₂_smulOneHom_eq_smeval, RingHom.eq_intCast' RingHom.smulOneHom]
    have hX : (X : ℝ[X]) = (mapRingHom (Int.castRingHom ℝ)) X := by simp
    rw [hX, eval₂_intCastRingHom_X, coe_mapRingHom, descPochhammer_map]
  rw [binomPoly, hpoch, smul_smul, inv_mul_cancel₀ hfac, one_smul]

/-- Whenever $(j! : F) \neq 0$, evaluating `binomPoly F j` at $(m : F)$ yields
$(m.\mathrm{choose}\ j : F)$ for every $m \in \mathbb{N}$ (even when $m \ge \mathrm{char}(F)$). -/
theorem eval_natCast_binomPoly {F : Type*} [Field F] {j : ℕ}
    (hj : (j.factorial : F) ≠ 0) (m : ℕ) :
    (binomPoly F j).eval (m : F) = (m.choose j : F) := by
  rw [binomPoly, eval_smul, smul_eq_mul, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, inv_mul_cancel_left₀ hj]

/-- Natural degree of `binomPoly F j` when $(j! : F) \neq 0$. -/
theorem natDegree_binomPoly {F : Type*} [Field F] {j : ℕ} (hj : (j.factorial : F) ≠ 0) :
    (binomPoly F j).natDegree = j := by
  rw [binomPoly, smul_eq_C_mul, natDegree_C_mul (inv_ne_zero hj), descPochhammer_natDegree]

/-- `binomPoly F j` is nonzero whenever $(j! : F) \neq 0$. -/
theorem binomPoly_ne_zero {F : Type*} [Field F] {j : ℕ} (hj : (j.factorial : F) ≠ 0) :
    binomPoly F j ≠ 0 := by
  rw [binomPoly, smul_ne_zero_iff]
  exact ⟨inv_ne_zero hj, (monic_descPochhammer F j).ne_zero⟩

/-- Degree of `binomPoly F j` when $(j! : F) \neq 0$. -/
theorem degree_binomPoly {F : Type*} [Field F] {j : ℕ} (hj : (j.factorial : F) ≠ 0) :
    (binomPoly F j).degree = j := by
  rw [degree_eq_natDegree (binomPoly_ne_zero hj), natDegree_binomPoly hj]

/-- Leading coefficient of `binomPoly F j`. -/
theorem leadingCoeff_binomPoly (F : Type*) [Field F] (j : ℕ) :
    (binomPoly F j).leadingCoeff = (j.factorial : F)⁻¹ := by
  rw [binomPoly, smul_eq_C_mul, leadingCoeff_mul, leadingCoeff_C,
    (monic_descPochhammer F j).leadingCoeff, mul_one]

/-- Membership of `binomPoly F j` in `degreeLT F n` for $j < n$ when $(j! : F) \neq 0$. -/
theorem binomPoly_mem_degreeLT {F : Type*} [Field F] {j n : ℕ}
    (hj : (j.factorial : F) ≠ 0) (hjn : j < n) :
    binomPoly F j ∈ degreeLT F n := by
  rw [mem_degreeLT, degree_binomPoly hj]
  exact Nat.cast_lt.mpr hjn

/-- Descending Pochhammer product identity $(X)_k = \prod_{i = 0}^{k - 1} (X - i)$ in $R[X]$. -/
theorem descPochhammer_eq_prod_range (R : Type*) [CommRing R] (k : ℕ) :
    descPochhammer R k = ∏ i ∈ range k, (X - C (i : R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, ih, prod_range_succ, map_natCast]

private lemma linearIndependent_binomPoly_degreeLT {F : Type*} [Field F] {s : ℕ}
    (hs : ∀ j ≤ s, (j.factorial : F) ≠ 0) :
    LinearIndependent F (fun j : Fin (s + 1) ↦
      (⟨binomPoly F j.1, binomPoly_mem_degreeLT (hs j.1 (Nat.lt_succ_iff.mp j.2)) j.2⟩ :
        degreeLT F (s + 1))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_poly : ∑ j : Fin (s + 1), c j • binomPoly F j.1 = 0 := by
    have hval := congr_arg Subtype.val hc
    rwa [Submodule.coe_sum, Submodule.coe_zero] at hval
  have key : ∀ k : ℕ, ∀ j : Fin (s + 1), s - j.1 = k → c j = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro j₀ hj₀
      have hcoeff : (∑ j : Fin (s + 1), c j • binomPoly F j.1).coeff j₀.1 = 0 := by
        rw [hc_poly, coeff_zero]
      rw [finsetSum_coeff, Finset.sum_eq_single j₀] at hcoeff
      · have hj₀_fac : (j₀.1.factorial : F) ≠ 0 := hs j₀.1 (Nat.lt_succ_iff.mp j₀.2)
        have hcoeff₀ : (binomPoly F j₀.1).coeff j₀.1 = (j₀.1.factorial : F)⁻¹ := by
          rw [← leadingCoeff_binomPoly F j₀.1, leadingCoeff, natDegree_binomPoly hj₀_fac]
        rw [smul_eq_C_mul, coeff_C_mul, hcoeff₀] at hcoeff
        exact (mul_eq_zero.mp hcoeff).resolve_right (inv_ne_zero hj₀_fac)
      · intro j _ hne
        have hj_fac : (j.1.factorial : F) ≠ 0 := hs j.1 (Nat.lt_succ_iff.mp j.2)
        by_cases hlt : j.1 < j₀.1
        · rw [smul_eq_C_mul, coeff_C_mul,
            coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_binomPoly hj_fac]), mul_zero]
        · have hgt : j₀.1 < j.1 := Nat.lt_of_le_of_ne (not_lt.mp hlt) fun h ↦ hne (Fin.ext h.symm)
          have hsub_lt : s - j.1 < k := by
            have := j.2
            omega
          rw [ih (s - j.1) hsub_lt j rfl, zero_smul, coeff_zero]
      · exact fun hmem ↦ absurd (mem_univ j₀) hmem
  exact fun j ↦ key (s - j.1) j rfl

/-- When $0!, 1!, \dots, s!$ are nonzero in a field $F$, the binomial polynomials
$\binom{X}{0}, \dots, \binom{X}{s}$ form an $F$-basis of `Polynomial.degreeLT F (s + 1)`. -/
noncomputable def binomDegreeLTBasis {F : Type*} [Field F] {s : ℕ}
    (hs : ∀ j ≤ s, (j.factorial : F) ≠ 0) :
    Module.Basis (Fin (s + 1)) F (degreeLT F (s + 1)) := by
  have : FiniteDimensional F (degreeLT F (s + 1)) :=
    (degreeLTEquiv F (s + 1)).symm.finiteDimensional
  exact basisOfLinearIndependentOfCardEqFinrank (linearIndependent_binomPoly_degreeLT hs)
    (by rw [Fintype.card_fin, (degreeLTEquiv F (s + 1)).finrank_eq, Module.finrank_fin_fun])

@[simp]
theorem coe_binomDegreeLTBasis_apply {F : Type*} [Field F] {s : ℕ}
    (hs : ∀ j ≤ s, (j.factorial : F) ≠ 0) (j : Fin (s + 1)) :
    ((binomDegreeLTBasis hs j : degreeLT F (s + 1)) : F[X]) = binomPoly F j.1 := by
  simp [binomDegreeLTBasis]

/-- The annihilator polynomial $P_L(X) = \prod_{\ell \in L} (X - \ell) \in R[X]$ of a finite set
$L \subseteq R$. -/
noncomputable def annihilatorPoly {R : Type*} [CommRing R] (L : Finset R) : R[X] :=
  ∏ l ∈ L, (X - C l)

/-- Definitional unfolding of `annihilatorPoly`. -/
theorem annihilatorPoly_def {R : Type*} [CommRing R] (L : Finset R) :
    annihilatorPoly L = ∏ l ∈ L, (X - C l) := by
  rfl

@[simp]
theorem eval_annihilatorPoly {R : Type*} [CommRing R] (L : Finset R) (x : R) :
    (annihilatorPoly L).eval x = ∏ l ∈ L, (x - l) := by
  simp [annihilatorPoly, eval_prod]

/-- Over a field $F$, $P_L(x) = 0$ holds if and only if $x \in L$. -/
theorem eval_annihilatorPoly_eq_zero_iff {F : Type*} [Field F] (L : Finset F) (x : F) :
    (annihilatorPoly L).eval x = 0 ↔ x ∈ L := by
  rw [eval_annihilatorPoly, prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- `annihilatorPoly L` is monic for every finite set $L$. -/
theorem monic_annihilatorPoly {R : Type*} [CommRing R] (L : Finset R) :
    (annihilatorPoly L).Monic :=
  monic_prod_of_monic L _ fun l _ ↦ monic_X_sub_C l

/-- Over a nontrivial commutative ring, `annihilatorPoly L` has natural degree `#L`. -/
theorem natDegree_annihilatorPoly {R : Type*} [CommRing R] [Nontrivial R] (L : Finset R) :
    (annihilatorPoly L).natDegree = #L := by
  rw [annihilatorPoly, natDegree_prod_of_monic _ _ fun l _ ↦ monic_X_sub_C l]
  simp

/-- `annihilatorPoly L` belongs to `degreeLT F (#L + 1)`. -/
theorem annihilatorPoly_mem_degreeLT {F : Type*} [Field F] (L : Finset F) :
    annihilatorPoly L ∈ degreeLT F (#L + 1) := by
  rw [mem_degreeLT, degree_eq_natDegree (monic_annihilatorPoly L).ne_zero,
    natDegree_annihilatorPoly]
  exact Nat.cast_lt.mpr (Nat.lt_succ_self #L)

/-- Field-polymorphic binomial coefficient $c_j(L)$ of `annihilatorPoly L` under
`hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0`, equal to $0$ for $j > |L|$. -/
noncomputable def fieldBinomCoeff {F : Type*} [Field F] (L : Finset F)
    (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) (j : ℕ) : F :=
  if hj : j ≤ #L then
    (binomDegreeLTBasis hs).repr ⟨annihilatorPoly L, annihilatorPoly_mem_degreeLT L⟩
      ⟨j, Nat.lt_succ_of_le hj⟩
  else 0

/-- `fieldBinomCoeff L hs j` vanishes for $j > |L|$. -/
theorem fieldBinomCoeff_eq_zero_of_lt {F : Type*} [Field F] {L : Finset F}
    (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) {j : ℕ} (hj : #L < j) :
    fieldBinomCoeff L hs j = 0 := by
  have hnot : ¬ j ≤ #L := not_le.mpr hj
  simp [fieldBinomCoeff, hnot]

/-- Unique expansion $P_L(X) = \sum_{j = 0}^{|L|} c_j(L) \binom{X}{j}$ in `F[X]`. -/
theorem annihilatorPoly_eq_sum_fieldBinomCoeff {F : Type*} [Field F] (L : Finset F)
    (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) :
    annihilatorPoly L = ∑ j ∈ range (#L + 1), fieldBinomCoeff L hs j • binomPoly F j := by
  have hsum := (binomDegreeLTBasis hs).sum_repr ⟨annihilatorPoly L, annihilatorPoly_mem_degreeLT L⟩
  have hval := congr_arg Subtype.val hsum
  rw [Submodule.coe_sum] at hval
  dsimp only at hval
  rw [← hval, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : j.1 ≤ #L := Nat.lt_succ_iff.mp j.2
  simp [fieldBinomCoeff, hj]

/-- Uniqueness of the binomial coefficients $c_j(L)$ in
$P_L(X) = \sum_{j = 0}^{|L|} c_j \binom{X}{j}$. -/
theorem fieldBinomCoeff_unique {F : Type*} [Field F] {L : Finset F}
    (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) {c : ℕ → F}
    (hc : annihilatorPoly L = ∑ j ∈ range (#L + 1), c j • binomPoly F j) :
    ∀ j ≤ #L, c j = fieldBinomCoeff L hs j := by
  have heq : ∑ j ∈ range (#L + 1), c j • binomPoly F j =
      ∑ j ∈ range (#L + 1), fieldBinomCoeff L hs j • binomPoly F j :=
    hc.symm.trans (annihilatorPoly_eq_sum_fieldBinomCoeff L hs)
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at heq
  have hsub : (∑ j : Fin (#L + 1), c j.1 • binomDegreeLTBasis hs j) =
      ∑ j : Fin (#L + 1), fieldBinomCoeff L hs j.1 • binomDegreeLTBasis hs j := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, SetLike.val_smul, coe_binomDegreeLTBasis_apply] using heq
  have hli := (binomDegreeLTBasis hs).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have hdiff :
      ∑ j : Fin (#L + 1), (c j.1 - fieldBinomCoeff L hs j.1) • binomDegreeLTBasis hs j = 0 := by
    simp_rw [sub_smul, sum_sub_distrib, hsub, sub_self]
  intro j hj
  exact sub_eq_zero.mp (hli _ hdiff ⟨j, Nat.lt_succ_of_le hj⟩)

/-- Field-polymorphic binomial support $\mathrm{bsupp}(L) = \{j \le |L| : c_j(L) \neq 0\}$. -/
noncomputable def fieldBinomSupport {F : Type*} [Field F] (L : Finset F)
    (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) : Finset ℕ :=
  ((binomDegreeLTBasis hs).repr ⟨annihilatorPoly L, annihilatorPoly_mem_degreeLT L⟩).support.map
    ⟨Fin.val, Fin.val_injective⟩

@[simp]
theorem mem_fieldBinomSupport_iff {F : Type*} [Field F] {L : Finset F}
    {hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0} {j : ℕ} :
    j ∈ fieldBinomSupport L hs ↔ j ≤ #L ∧ fieldBinomCoeff L hs j ≠ 0 := by
  rw [fieldBinomSupport, mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hi_le : i.1 ≤ #L := Nat.lt_succ_iff.mp i.2
    refine ⟨hi_le, ?_⟩
    simpa [fieldBinomCoeff, hi_le] using Finsupp.mem_support_iff.mp hi
  · rintro ⟨hj, hne⟩
    refine ⟨⟨j, Nat.lt_succ_of_le hj⟩, Finsupp.mem_support_iff.mpr ?_, rfl⟩
    simpa [fieldBinomCoeff, hj] using hne

/-- Expansion of `annihilatorPoly L` summed strictly over `fieldBinomSupport L hs`. -/
theorem annihilatorPoly_eq_sum_fieldBinomSupport {F : Type*} [Field F] (L : Finset F)
    (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) :
    annihilatorPoly L = ∑ j ∈ fieldBinomSupport L hs, fieldBinomCoeff L hs j • binomPoly F j := by
  classical
  have hfilt : fieldBinomSupport L hs =
      (range (#L + 1)).filter (fun j ↦ fieldBinomCoeff L hs j ≠ 0) := by
    ext j
    simp only [mem_fieldBinomSupport_iff, mem_filter, mem_range, Nat.lt_succ_iff]
  rw [annihilatorPoly_eq_sum_fieldBinomCoeff L hs, hfilt]
  refine (sum_subset (filter_subset _ _) fun j hj hnot ↦ ?_).symm
  have h0 : fieldBinomCoeff L hs j = 0 := by
    by_contra hne
    exact hnot (mem_filter.mpr ⟨hj, hne⟩)
  rw [h0, zero_smul]

/-- Evaluating `annihilatorPoly L` at $(m : F)$ expands over `fieldBinomSupport L hs` as
$\sum_{j \in \mathrm{bsupp}(L)} c_j(L) \binom{m}{j}$. -/
theorem eval_natCast_annihilatorPoly_eq_sum_fieldBinomSupport {F : Type*} [Field F] (L : Finset F)
    (hs : ∀ j ≤ #L, (j.factorial : F) ≠ 0) (m : ℕ) :
    (annihilatorPoly L).eval (m : F) =
      ∑ j ∈ fieldBinomSupport L hs, fieldBinomCoeff L hs j * (m.choose j : F) := by
  calc
    (annihilatorPoly L).eval (m : F) = evalRingHom (m : F) (annihilatorPoly L) := rfl
    _ = ∑ j ∈ fieldBinomSupport L hs,
          evalRingHom (m : F) (fieldBinomCoeff L hs j • binomPoly F j) := by
        rw [annihilatorPoly_eq_sum_fieldBinomSupport L hs, map_sum]
    _ = ∑ j ∈ fieldBinomSupport L hs, fieldBinomCoeff L hs j * (m.choose j : F) := by
        refine sum_congr rfl fun j hj ↦ ?_
        rw [coe_evalRingHom, eval_smul, smul_eq_mul,
          eval_natCast_binomPoly (hs j (mem_fieldBinomSupport_iff.mp hj).1)]

/-! ### 4. Modular Support in $\mathbb{F}_p[X]$ and Real Support in $\mathbb{R}[X]$ -/

/-- For prime $p$ and $j < p$, $(j! : \mathrm{ZMod}\ p) \neq 0$. -/
theorem factorial_natCast_zmod_ne_zero {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j < p) :
    (j.factorial : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff j.factorial p).mp
    (mt hp.dvd_factorial.mp (not_le.mpr hj))

/-- If $p$ is prime and $s < p$, every factorial $j!$ ($j \le s$) is nonzero in `ZMod p`. -/
theorem forall_factorial_zmod_ne_zero_of_lt {p : ℕ} (hp : p.Prime) {s : ℕ} (hsp : s < p) :
    ∀ j ≤ s, (j.factorial : ZMod p) ≠ 0 :=
  fun _ hj ↦ factorial_natCast_zmod_ne_zero hp (lt_of_le_of_lt hj hsp)

/-- Modular binomial coefficient $c_j(L) \in \mathbb{F}_p$ of $P_L(X)$ in the binomial polynomial
basis for $L \subseteq \mathbb{F}_p$ with $|L| < p$. -/
noncomputable def modBinomCoeff {p : ℕ} (L : Finset (ZMod p)) (j : ℕ) : ZMod p :=
  if h : p.Prime ∧ #L < p then
    @fieldBinomCoeff (ZMod p) (@ZMod.instField p ⟨h.1⟩) L
      (forall_factorial_zmod_ne_zero_of_lt h.1 h.2) j
  else 0

/-- Definitional unfolding of `modBinomCoeff`. -/
theorem modBinomCoeff_def {p : ℕ} (L : Finset (ZMod p)) (j : ℕ) :
    modBinomCoeff L j =
      if h : p.Prime ∧ #L < p then
        @fieldBinomCoeff (ZMod p) (@ZMod.instField p ⟨h.1⟩) L
          (forall_factorial_zmod_ne_zero_of_lt h.1 h.2) j
      else 0 := by
  rfl

/-- Under `[Fact p.Prime]` and `#L < p`, `modBinomCoeff L j` agrees with `fieldBinomCoeff`. -/
theorem modBinomCoeff_eq_fieldBinomCoeff {p : ℕ} [Fact p.Prime] {L : Finset (ZMod p)}
    (hLp : #L < p) (j : ℕ) :
    modBinomCoeff L j =
      fieldBinomCoeff L (forall_factorial_zmod_ne_zero_of_lt Fact.out hLp) j := by
  have hp : p.Prime := Fact.out
  simp [modBinomCoeff, hp, hLp]

/-- Modular binomial support $\mathrm{bsupp}(L) = \{j \in \{0, \dots, |L|\} : c_j(L) \neq 0\}$ for
$L \subseteq \mathbb{F}_p$. -/
noncomputable def modBinomSupport {p : ℕ} (L : Finset (ZMod p)) : Finset ℕ :=
  (range (#L + 1)).filter fun j ↦ modBinomCoeff L j ≠ 0

/-- Definitional unfolding of `modBinomSupport`. -/
theorem modBinomSupport_def {p : ℕ} (L : Finset (ZMod p)) :
    modBinomSupport L = (range (#L + 1)).filter fun j ↦ modBinomCoeff L j ≠ 0 := by
  rfl

@[simp]
theorem mem_modBinomSupport_iff {p : ℕ} {L : Finset (ZMod p)} {j : ℕ} :
    j ∈ modBinomSupport L ↔ j ≤ #L ∧ modBinomCoeff L j ≠ 0 := by
  rw [modBinomSupport, mem_filter, mem_range, Nat.lt_succ_iff]

/-- Under `[Fact p.Prime]` and `#L < p`, `modBinomSupport L` agrees with `fieldBinomSupport`. -/
theorem modBinomSupport_eq_fieldBinomSupport {p : ℕ} [Fact p.Prime] {L : Finset (ZMod p)}
    (hLp : #L < p) :
    modBinomSupport L = fieldBinomSupport L (forall_factorial_zmod_ne_zero_of_lt Fact.out hLp) := by
  ext j
  simp [modBinomCoeff_eq_fieldBinomCoeff hLp]

/-- Modular binomial-basis expansion $P_L(X) = \sum_{j = 0}^{|L|} c_j(L) \binom{X}{j}$ in
$\mathbb{F}_p[X]$ when $|L| < p$. -/
theorem annihilatorPoly_eq_sum_modBinomCoeff {p : ℕ} [Fact p.Prime] {L : Finset (ZMod p)}
    (hLp : #L < p) :
    annihilatorPoly L = ∑ j ∈ range (#L + 1), modBinomCoeff L j • binomPoly (ZMod p) j := by
  simp_rw [modBinomCoeff_eq_fieldBinomCoeff hLp]
  exact annihilatorPoly_eq_sum_fieldBinomCoeff L (forall_factorial_zmod_ne_zero_of_lt Fact.out hLp)

/-- Uniqueness of modular binomial coefficients $c_j(L)$ in $\mathbb{F}_p[X]$ when $|L| < p$. -/
theorem modBinomCoeff_unique {p : ℕ} [Fact p.Prime] {L : Finset (ZMod p)} (hLp : #L < p)
    {c : ℕ → ZMod p}
    (hc : annihilatorPoly L = ∑ j ∈ range (#L + 1), c j • binomPoly (ZMod p) j) :
    ∀ j ≤ #L, c j = modBinomCoeff L j := by
  intro j hj
  rw [modBinomCoeff_eq_fieldBinomCoeff hLp]
  exact fieldBinomCoeff_unique (forall_factorial_zmod_ne_zero_of_lt Fact.out hLp) hc j hj

/-- Real binomial coefficient $c_j(L) \in \mathbb{R}$ of $P_L(X)$ expanded in
`TauCeti.binomialPolynomialBasis ℝ` (`Ring.choose X j`) for $L \subseteq \mathbb{N}$. -/
noncomputable def realBinomCoeff (L : Finset ℕ) (j : ℕ) : ℝ :=
  (TauCeti.binomialPolynomialBasis ℝ).repr (annihilatorPoly (L.image (Nat.cast : ℕ → ℝ))) j

/-- Definitional unfolding of `realBinomCoeff`. -/
theorem realBinomCoeff_def (L : Finset ℕ) (j : ℕ) :
    realBinomCoeff L j =
      (TauCeti.binomialPolynomialBasis ℝ).repr
        (annihilatorPoly (L.image (Nat.cast : ℕ → ℝ))) j := by
  rfl

/-- Real binomial support $\mathrm{bsupp}(L) = \{j \in \{0, \dots, |L|\} : c_j(L) \neq 0\}$ for
$L \subseteq \mathbb{N}$ in $\mathbb{R}[X]$. -/
noncomputable def realBinomSupport (L : Finset ℕ) : Finset ℕ :=
  ((TauCeti.binomialPolynomialBasis ℝ).repr
    (annihilatorPoly (L.image (Nat.cast : ℕ → ℝ)))).support

/-- Definitional unfolding of `realBinomSupport`. -/
theorem realBinomSupport_def (L : Finset ℕ) :
    realBinomSupport L =
      ((TauCeti.binomialPolynomialBasis ℝ).repr
        (annihilatorPoly (L.image (Nat.cast : ℕ → ℝ)))).support := by
  rfl

/-- Every factorial $j!$ is nonzero in $\mathbb{R}$. -/
theorem forall_factorial_real_ne_zero (s : ℕ) :
    ∀ j ≤ s, (j.factorial : ℝ) ≠ 0 :=
  fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)

/-- Agreement between `realBinomCoeff L j` (via `TauCeti.binomialPolynomialBasis ℝ`) and
`fieldBinomCoeff` on `L.image (Nat.cast : ℕ → ℝ)` for $j \le |L|$. -/
theorem realBinomCoeff_eq_fieldBinomCoeff (L : Finset ℕ) {j : ℕ} (hj : j ≤ #L) :
    realBinomCoeff L j =
      fieldBinomCoeff (L.image (Nat.cast : ℕ → ℝ))
        (forall_factorial_real_ne_zero #(L.image (Nat.cast : ℕ → ℝ))) j := by
  have hcard : #(L.image (Nat.cast : ℕ → ℝ)) = #L :=
    card_image_of_injective L Nat.cast_injective
  let Lℝ : Finset ℝ := L.image (Nat.cast : ℕ → ℝ)
  have hexp := annihilatorPoly_eq_sum_fieldBinomCoeff Lℝ (forall_factorial_real_ne_zero #Lℝ)
  have hrepr : ∀ i ≤ #Lℝ,
      realBinomCoeff L i = fieldBinomCoeff Lℝ (forall_factorial_real_ne_zero #Lℝ) i := by
    intro i hi
    rw [realBinomCoeff, ← Finsupp.lapply_apply (R := ℝ), hexp, map_sum, map_sum]
    have hterm : ∀ k : ℕ,
        (Finsupp.lapply i : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ)
          ((TauCeti.binomialPolynomialBasis ℝ).repr
            (fieldBinomCoeff Lℝ (forall_factorial_real_ne_zero #Lℝ) k • binomPoly ℝ k)) =
          fieldBinomCoeff Lℝ (forall_factorial_real_ne_zero #Lℝ) k *
            (if k = i then (1 : ℝ) else 0) := by
      intro k
      rw [binomPoly_real_eq_binomialPolynomialBasis, map_smul, Module.Basis.repr_self,
        map_smul, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul]
    simp_rw [hterm]
    rw [sum_eq_single i]
    · simp
    · intro b _ hbi
      simp [hbi]
    · intro hi_mem
      exact absurd (mem_range.mpr (Nat.lt_succ_of_le hi)) hi_mem
  exact hrepr j (hcard.symm ▸ hj)

private lemma realBinomCoeff_eq_zero_of_lt (L : Finset ℕ) {j : ℕ} (hj : #L < j) :
    realBinomCoeff L j = 0 := by
  have hcard : #(L.image (Nat.cast : ℕ → ℝ)) = #L :=
    card_image_of_injective L Nat.cast_injective
  let Lℝ : Finset ℝ := L.image (Nat.cast : ℕ → ℝ)
  have hexp := annihilatorPoly_eq_sum_fieldBinomCoeff Lℝ (forall_factorial_real_ne_zero #Lℝ)
  rw [realBinomCoeff, ← Finsupp.lapply_apply (R := ℝ), hexp, map_sum, map_sum]
  refine sum_eq_zero fun k hk ↦ ?_
  have hkj : k ≠ j := by
    have hk_lt : k < #L + 1 := hcard ▸ mem_range.mp hk
    omega
  rw [binomPoly_real_eq_binomialPolynomialBasis, map_smul, Module.Basis.repr_self,
    map_smul, Finsupp.lapply_apply, Finsupp.single_apply]
  simp [hkj]

@[simp]
theorem mem_realBinomSupport_iff {L : Finset ℕ} {j : ℕ} :
    j ∈ realBinomSupport L ↔ j ≤ #L ∧ realBinomCoeff L j ≠ 0 := by
  rw [realBinomSupport, Finsupp.mem_support_iff]
  change realBinomCoeff L j ≠ 0 ↔ j ≤ #L ∧ realBinomCoeff L j ≠ 0
  constructor
  · intro hne
    exact ⟨le_of_not_gt fun hgt ↦ hne (realBinomCoeff_eq_zero_of_lt L hgt), hne⟩
  · exact And.right

/-- Agreement between `realBinomSupport L` and `fieldBinomSupport` on `L.image Nat.cast`. -/
theorem realBinomSupport_eq_fieldBinomSupport (L : Finset ℕ) :
    realBinomSupport L =
      fieldBinomSupport (L.image (Nat.cast : ℕ → ℝ))
        (forall_factorial_real_ne_zero #(L.image (Nat.cast : ℕ → ℝ))) := by
  have hcard : #(L.image (Nat.cast : ℕ → ℝ)) = #L :=
    card_image_of_injective L Nat.cast_injective
  ext j
  rw [mem_realBinomSupport_iff, mem_fieldBinomSupport_iff]
  constructor
  · rintro ⟨hj, hne⟩
    refine ⟨hcard.symm ▸ hj, ?_⟩
    rwa [← realBinomCoeff_eq_fieldBinomCoeff L hj]
  · rintro ⟨hj, hne⟩
    have hj' : j ≤ #L := hcard ▸ hj
    refine ⟨hj', ?_⟩
    rwa [realBinomCoeff_eq_fieldBinomCoeff L hj']

/-- Binomial expansion $\prod_{\ell \in L} (X - \ell) = \sum_{j = 0}^{|L|} c_j(L) \binom{X}{j}$
in $\mathbb{R}[X]$ using `Ring.choose (X : ℝ[X]) j`. -/
theorem annihilatorPoly_eq_sum_realBinomCoeff (L : Finset ℕ) :
    annihilatorPoly (L.image (Nat.cast : ℕ → ℝ)) =
      ∑ j ∈ range (#L + 1), realBinomCoeff L j • Ring.choose (X : ℝ[X]) j := by
  have hcard : #(L.image (Nat.cast : ℕ → ℝ)) = #L :=
    card_image_of_injective L Nat.cast_injective
  have hexp := annihilatorPoly_eq_sum_fieldBinomCoeff (L.image (Nat.cast : ℕ → ℝ))
    (forall_factorial_real_ne_zero #(L.image (Nat.cast : ℕ → ℝ)))
  have hrng : range (#(L.image (Nat.cast : ℕ → ℝ)) + 1) = range (#L + 1) := by rw [hcard]
  rw [hexp, hrng]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [realBinomCoeff_eq_fieldBinomCoeff L (Nat.lt_succ_iff.mp (mem_range.mp hj)),
    binomPoly_real_eq_ringChoose]

end BinomialPolynomials

end Papers.arxiv_2603_10309
