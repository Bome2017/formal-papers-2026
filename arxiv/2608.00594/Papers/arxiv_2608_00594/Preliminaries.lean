module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Bruno, Ugo Vaccaro, "An Information
   Theoretic Treatment of Yager's Probability Distribution Negation", arXiv:2608.00594 (v1),
   https://arxiv.org/abs/2608.00594, DOI: https://doi.org/10.1007/s00500-026-11413-9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.InformationTheory.Entropy.ProbabilityNegation
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import PaperLib.Analysis.Convex.StrictMajorization

/-!
# Preliminaries: Probability Negations, Majorization, and $\phi$-Entropies

Formalization of the first half of Section 2 (`\label{sec:pre}`, lines 281–360) of Roberto Bruno
and Ugo Vaccaro, *"An Information Theoretic Treatment of Yager's Probability Distribution
Negation"* (`arXiv:2608.00594v1`).

## Main declarations

- Simplex & uniform: `ProbSimplex`, `uniformDist`, `mem_probSimplex_iff_stdSimplex`,
  `convex_probSimplex`, `isSymmetricSet_probSimplex`, `uniformDist_mem_probSimplex`.
- Negations: `IsProbNegation`, `IsNegator`, `IsNegator.isProbNegation`, `yagerNegator`,
  `yagerNegation`, `yagerNegation_eq_yagerNeg`, `uniformNegator`, `uniformNegation`,
  `uniformNegation_eq_uniformDist`, `indepNegator`, `indepNegation`, `indepNegation_eq_smul_add`,
  `isNegator_yagerNegator`, `isNegator_uniformNegator`, `isNegator_indepNegator`,
  `indepNegation_mem_probSimplex`, `isNegator_iff_exists_indepNegator`,
  `exists_isNegator_fin_two_not_indepNegator`.
- Majorization, Schur-concavity & $\phi$-entropies: `majorizedBy_iff_decSort_sum`,
  `majorizedBy_iff_decSort_sum_lt`, `isSchurConvexOn_probSimplex_iff`,
  `isSchurConcaveOn_probSimplex_iff`, `phiEntropy`, `isSchurConcaveOn_phiEntropy`,
  `phiEntropy_lt_of_strictConcaveOn`.

## Source correspondence

In `arXiv.tex` (`\label{sec:pre}`, lines 281–360):
- Probability simplex $\mathcal{P}_n$, uniform distribution $\mathbf{u}_n$, general probability
  negations, negators, Yager's negator, uniform negator, linear/independent negators, and
  Klein's structural equivalence: `ProbSimplex`,
  `uniformDist`, `IsProbNegation`, `IsNegator`, `yagerNegator`, `yagerNegation`, `uniformNegator`,
  `uniformNegation`, `indepNegator`, `indepNegation`, `isNegator_iff_exists_indepNegator`,
  `exists_isNegator_fin_two_not_indepNegator`.
- Majorization definition (lines 339–345), `\label{def:schur}` (lines 347–352), and
  `\label{def:phi_entropy}` (lines 354–360): `majorizedBy_iff_decSort_sum`,
  `majorizedBy_iff_decSort_sum_lt`, `isSchurConvexOn_probSimplex_iff`,
  `isSchurConcaveOn_probSimplex_iff`, `phiEntropy`, `isSchurConcaveOn_phiEntropy`,
  `phiEntropy_lt_of_strictConcaveOn`.

## Formalization Notes

- **Section 2, Independent-Negator Recall (`\label{eq:convex_combination}`, `arXiv:2608.00594v1`,
  lines 326–331)**: Recalls Klein (2022)'s affine characterization of independent $n$-ary negators
  without stating the dimension hypothesis $n \ge 3$. On `Fin 2`, nonlinear antitone maps such as
  $N(x) = \frac{1}{2} + \frac{(1 - 2x)^3}{2}$ satisfy `IsNegator 2 N`
  (`exists_isNegator_fin_two_not_indepNegator`), whereas for $n \ge 3$ every `IsNegator n N`
  coincides on $[0, 1]$ with `indepNegator n α` (`isNegator_iff_exists_indepNegator`). See
  `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section
open scoped BigOperators ENNReal Matrix
open Filter Topology PaperLib
namespace Papers.arxiv_2608_00594

/-! ### 1. Probability simplex and uniform distribution -/
section SimplexAndUniform
/-- The $(n - 1)$-dimensional probability simplex $\mathcal{P}_n$ of nonnegative $n$-tuples
summing to $1$. -/
def ProbSimplex (n : ℕ) : Set (Fin n → ℝ) := {p : Fin n → ℝ | ProbabilityTheory.IsProbDist p}
lemma probSimplex_def (n : ℕ) : ProbSimplex n = {p | ProbabilityTheory.IsProbDist p} := rfl
@[simp, grind =] lemma mem_probSimplex_iff {n : ℕ} {p : Fin n → ℝ} :
    p ∈ ProbSimplex n ↔ ProbabilityTheory.IsProbDist p := Iff.rfl

/-- Membership in `ProbSimplex n` expressed via coordinate nonnegativity and unit sum. -/
lemma mem_probSimplex_iff_nonneg_sum_eq_one {n : ℕ} {p : Fin n → ℝ} :
    p ∈ ProbSimplex n ↔ (∀ i : Fin n, 0 ≤ p i) ∧ ∑ i : Fin n, p i = 1 :=
  ProbabilityTheory.isProbDist_iff

/-- Membership in `ProbSimplex n` coincides with membership in the range of the canonical
standard simplex `Convexity.StdSimplex ℝ (Fin n)`. -/
theorem mem_probSimplex_iff_stdSimplex {n : ℕ} {p : Fin n → ℝ} :
    p ∈ ProbSimplex n ↔
      p ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ (t.weights : Fin n → ℝ)) :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex

lemma nonneg_of_mem_probSimplex {n} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) (i : Fin n) :
    0 ≤ p i := ProbabilityTheory.IsProbDist.nonneg hp i
lemma le_one_of_mem_probSimplex {n} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) (i : Fin n) :
    p i ≤ 1 := ProbabilityTheory.IsProbDist.le_one hp i
lemma mem_Icc_of_mem_probSimplex {n} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) (i : Fin n) :
    p i ∈ Set.Icc (0 : ℝ) 1 := ProbabilityTheory.IsProbDist.mem_Icc hp i
lemma sum_eq_one_of_mem_probSimplex {n} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    ∑ i : Fin n, p i = 1 := ProbabilityTheory.IsProbDist.sum_eq_one hp
lemma pos_of_mem_probSimplex {n} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    0 < n := Fin.pos_iff_nonempty.mpr (ProbabilityTheory.IsProbDist.nonempty hp)

/-- Convert an element of `ProbSimplex n` to a `PMF (Fin n)`. -/
def pmfOfProbSimplex {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) : PMF (Fin n) :=
  ProbabilityTheory.IsProbDist.toPMF hp
@[simp, grind =] lemma pmfOfProbSimplex_apply {n} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) (i) :
    pmfOfProbSimplex hp i = ENNReal.ofReal (p i) := ProbabilityTheory.IsProbDist.toPMF_apply hp i
@[grind =] lemma toReal_pmfOfProbSimplex_apply {n} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n)
    (i : Fin n) : (pmfOfProbSimplex hp i).toReal = p i :=
  ProbabilityTheory.IsProbDist.toReal_toPMF_apply hp i

/-- `ProbSimplex n` is convex. -/
theorem convex_probSimplex (n : ℕ) : Convex ℝ (ProbSimplex n) := by
  intro p hp q hq a b ha hb hab; rw [mem_probSimplex_iff_nonneg_sum_eq_one] at hp hq ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hp.2, hq.2, mul_one, hab]

/-- `ProbSimplex n` is permutation-invariant (`TauCeti.IsSymmetricSet`). -/
theorem isSymmetricSet_probSimplex (n : ℕ) : TauCeti.IsSymmetricSet (ProbSimplex n) := by
  rw [TauCeti.isSymmetricSet_iff]; exact fun _ hp σ ↦ ProbabilityTheory.IsProbDist.comp_equiv hp σ

/-- The uniform probability distribution $\mathbf{u}_n = (1/n, \dots, 1/n)$ on `Fin n`. -/
def uniformDist (n : ℕ) : Fin n → ℝ := ProbabilityTheory.uniformFintypeDist (Fin n)
lemma uniformDist_def (n : ℕ) : uniformDist n = ProbabilityTheory.uniformFintypeDist (Fin n) := rfl
@[simp, grind =] lemma uniformDist_apply (n : ℕ) (i : Fin n) :
    uniformDist n i = 1 / (n : ℝ) := by
  simp [uniformDist]

/-- For every `0 < n`, `uniformDist n` lies in `ProbSimplex n`. -/
theorem uniformDist_mem_probSimplex {n : ℕ} (hn : 0 < n) : uniformDist n ∈ ProbSimplex n :=
  @ProbabilityTheory.isProbDist_uniformFintypeDist (Fin n) _ ⟨⟨0, hn⟩⟩
end SimplexAndUniform

/-! ### 2. Probability negations, negators, and Klein's structural equivalence -/
section Negators

/-- A probability distribution negation on $\mathcal{P}_n$: a self-map of `ProbSimplex n` that
reverses the pairwise order of probabilities. -/
def IsProbNegation (n : ℕ) (N : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  Set.MapsTo N (ProbSimplex n) (ProbSimplex n) ∧
    ∀ p ∈ ProbSimplex n, ∀ i j : Fin n, p i ≤ p j → N p j ≤ N p i
@[simp, grind =] lemma isProbNegation_iff (n : ℕ) (N : (Fin n → ℝ) → (Fin n → ℝ)) :
    IsProbNegation n N ↔ Set.MapsTo N (ProbSimplex n) (ProbSimplex n) ∧
      ∀ p ∈ ProbSimplex n, ∀ i j : Fin n, p i ≤ p j → N p j ≤ N p i := Iff.rfl

/-- An $n$-ary scalar negator: a function $N : \mathbb{R} \to \mathbb{R}$ mapping $[0, 1]$ into
$[0, 1]$, antitone on $[0, 1]$, and normalizing $\sum_{i=1}^n N(p_i) = 1$ for every
$\mathbf{p} \in \mathcal{P}_n$. -/
def IsNegator (n : ℕ) (N : ℝ → ℝ) : Prop :=
  Set.MapsTo N (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ∧
    (∀ p ∈ ProbSimplex n, ∑ i : Fin n, N (p i) = 1) ∧ AntitoneOn N (Set.Icc (0 : ℝ) 1)
@[simp, grind =] lemma isNegator_iff (n : ℕ) (N : ℝ → ℝ) :
    IsNegator n N ↔ Set.MapsTo N (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) ∧
      (∀ p ∈ ProbSimplex n, ∑ i : Fin n, N (p i) = 1) ∧
      AntitoneOn N (Set.Icc (0 : ℝ) 1) := Iff.rfl

/-- Componentwise application of any $n$-ary negator defines a probability negation on
$\mathcal{P}_n$. -/
theorem IsNegator.isProbNegation {n : ℕ} {N : ℝ → ℝ} (hN : IsNegator n N) :
    IsProbNegation n (fun p i ↦ N (p i)) :=
  ⟨fun p hp ↦ mem_probSimplex_iff_nonneg_sum_eq_one.mpr
    ⟨fun i ↦ (hN.1 (mem_Icc_of_mem_probSimplex hp i)).1, hN.2.1 p hp⟩,
   fun _ hp i j hij ↦
     hN.2.2 (mem_Icc_of_mem_probSimplex hp i) (mem_Icc_of_mem_probSimplex hp j) hij⟩

/-- Yager's scalar negator $N_Y(x) = (1 - x) / (n - 1)$. -/
def yagerNegator (n : ℕ) (x : ℝ) : ℝ := (1 - x) / ((n : ℝ) - 1)
@[simp, grind =] lemma yagerNegator_apply (n : ℕ) (x : ℝ) :
    yagerNegator n x = (1 - x) / ((n : ℝ) - 1) := rfl

/-- Yager's distribution negation $\mathcal{N}_Y(\mathbf{p})_i = (1 - p_i) / (n - 1)$. -/
def yagerNegation (n : ℕ) (p : Fin n → ℝ) : Fin n → ℝ := fun i ↦ yagerNegator n (p i)
@[simp, grind =] lemma yagerNegation_apply (n : ℕ) (p : Fin n → ℝ) (i : Fin n) :
    yagerNegation n p i = (1 - p i) / ((n : ℝ) - 1) := rfl

/-- Bridge from `yagerNegation n p` to `ProbabilityTheory.yagerNeg p` on `ProbSimplex n`. -/
theorem yagerNegation_eq_yagerNeg {n : ℕ} {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) :
    yagerNegation n p = ProbabilityTheory.yagerNeg p := by
  ext i
  rw [yagerNegation_apply, ProbabilityTheory.IsProbDist.yagerNeg_apply hp i, Fintype.card_fin]

/-- The uniform scalar negator $N_U(x) = 1 / n$. -/
def uniformNegator (n : ℕ) (_x : ℝ) : ℝ := 1 / (n : ℝ)
@[simp, grind =] lemma uniformNegator_apply (n) (x : ℝ) : uniformNegator n x = 1 / (n : ℝ) := rfl

/-- The uniform probability distribution negation $\mathcal{N}_U(\mathbf{p}) = \mathbf{u}_n$. -/
def uniformNegation (n : ℕ) (p : Fin n → ℝ) : Fin n → ℝ := fun i ↦ uniformNegator n (p i)
@[simp, grind =] lemma uniformNegation_apply (n : ℕ) (p : Fin n → ℝ) (i : Fin n) :
    uniformNegation n p i = 1 / (n : ℝ) := rfl

/-- `uniformNegation n p` is constantly `uniformDist n`. -/
theorem uniformNegation_eq_uniformDist (n : ℕ) (p : Fin n → ℝ) :
    uniformNegation n p = uniformDist n := by ext i; simp

/-- The family of independent scalar negators
$N_\alpha(x) = \alpha \frac{1}{n} + (1 - \alpha) \frac{1 - x}{n - 1}$ for $\alpha \in [0, 1]$. -/
def indepNegator (n : ℕ) (α x : ℝ) : ℝ :=
  α * (1 / (n : ℝ)) + (1 - α) * ((1 - x) / ((n : ℝ) - 1))
@[simp, grind =] lemma indepNegator_apply (n : ℕ) (α x : ℝ) :
    indepNegator n α x = α * (1 / (n : ℝ)) + (1 - α) * ((1 - x) / ((n : ℝ) - 1)) := rfl

/-- The componentwise independent negation $\mathcal{N}_\alpha(\mathbf{p})_i = N_\alpha(p_i)$. -/
def indepNegation (n : ℕ) (α : ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ indepNegator n α (p i)
@[simp, grind =] lemma indepNegation_apply (n : ℕ) (α : ℝ) (p : Fin n → ℝ) (i : Fin n) :
    indepNegation n α p i = α * (1 / (n : ℝ)) + (1 - α) * ((1 - p i) / ((n : ℝ) - 1)) := rfl
@[simp, grind =] lemma indepNegator_zero (n) : indepNegator n 0 = yagerNegator n := by ext x; simp
@[simp, grind =] lemma indepNegator_one (n : ℕ) : indepNegator n 1 = uniformNegator n := by
  ext x; simp
@[simp, grind =] lemma indepNegation_zero (n : ℕ) : indepNegation n 0 = yagerNegation n := by
  ext p i; simp
@[simp, grind =] lemma indepNegation_one (n : ℕ) : indepNegation n 1 = uniformNegation n := by
  ext p i; simp

/-- Convex combination decomposition
$\mathcal{N}_\alpha(\mathbf{p}) = \alpha \mathbf{u}_n + (1 - \alpha) \mathcal{N}_Y(\mathbf{p})$. -/
theorem indepNegation_eq_smul_add (n : ℕ) (α : ℝ) (p : Fin n → ℝ) :
    indepNegation n α p = α • uniformDist n + (1 - α) • yagerNegation n p := by ext i; simp

/-- For $n \ge 2$, `yagerNegator n` is an $n$-ary negator. -/
theorem isNegator_yagerNegator {n : ℕ} (hn : 2 ≤ n) : IsNegator n (yagerNegator n) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  refine ⟨fun x hx ↦ ⟨div_nonneg (sub_nonneg.mpr hx.2) hsub_pos.le,
    by rw [yagerNegator_apply, div_le_one hsub_pos]; linarith [hx.1]⟩, fun p hp ↦ ?_,
    fun x _ y _ hxy ↦ div_le_div_of_nonneg_right (sub_le_sub_left hxy 1) hsub_pos.le⟩
  simp only [yagerNegator_apply, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sum_eq_one_of_mem_probSimplex hp]
  exact div_self hsub_pos.ne'

/-- For $n \ge 1$, `uniformNegator n` is an $n$-ary negator. -/
theorem isNegator_uniformNegator {n : ℕ} (hn : 1 ≤ n) : IsNegator n (uniformNegator n) := by
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  refine ⟨fun _ _ ↦ ⟨div_nonneg zero_le_one hn_pos.le, (div_le_one hn_pos).mpr hn_cast⟩,
    fun _ _ ↦ by simp [uniformNegator_apply, mul_inv_cancel₀ hn_pos.ne'], fun _ _ _ _ _ ↦ le_rfl⟩

/-- For $n \ge 2$ and $\alpha \in [0, 1]$, `indepNegator n α` is an $n$-ary negator. -/
theorem isNegator_indepNegator {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsNegator n (indepNegator n α) := by
  have hy := isNegator_yagerNegator hn; have hu := isNegator_uniformNegator (by omega : 1 ≤ n)
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  refine ⟨fun x hx ↦ by simpa [indepNegator_apply, smul_eq_mul] using
      (convex_Icc (0 : ℝ) 1) (hu.1 hx) (hy.1 hx) hα.1 h1α (add_sub_cancel α 1), fun p hp ↦ ?_,
    fun x hx y hyx hxy ↦ add_le_add (mul_le_mul_of_nonneg_left (hu.2.2 hx hyx hxy) hα.1)
      (mul_le_mul_of_nonneg_left (hy.2.2 hx hyx hxy) h1α)⟩
  simp only [indepNegator_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show ∑ _ : Fin n, (1 / (n : ℝ)) = 1 from hu.2.1 p hp,
    show ∑ i : Fin n, (1 - p i) / ((n : ℝ) - 1) = 1 from hy.2.1 p hp]; ring

/-- For $n \ge 2$ and $\alpha \in [0, 1]$, `indepNegation n α` maps `ProbSimplex n` into itself. -/
theorem indepNegation_mem_probSimplex {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {p : Fin n → ℝ} (hp : p ∈ ProbSimplex n) : indepNegation n α p ∈ ProbSimplex n :=
  (isNegator_indepNegator hn hα).isProbNegation.1 hp

private def threeTuple (n : ℕ) (a b d : ℝ) : Fin n → ℝ :=
  fun i ↦ if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then d else 0
private lemma sum_comp_threeTuple {n : ℕ} (hn : 3 ≤ n) (a b d : ℝ) (g : ℝ → ℝ) :
    ∑ i : Fin n, g (threeTuple n a b d i) = g a + g b + g d + ((n : ℝ) - 3) * g 0 := by
  classical
  have hsingle : ∀ (k : ℕ) (hk : k < n) (v : ℝ), ∑ i : Fin n, (if i.val = k then v else 0) = v :=
    fun k hk v ↦ (Finset.sum_eq_single (⟨k, hk⟩ : Fin n)
      (fun i _ hi ↦ by split_ifs with h; { exact absurd (Fin.ext h) hi }; { rfl })
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans (by simp)
  have hsum : ∑ i : Fin n, (g (threeTuple n a b d i) - g 0) =
      (g a - g 0) + (g b - g 0) + (g d - g 0) := by
    simp_rw [show ∀ i : Fin n, g (threeTuple n a b d i) - g 0 = (if i.val = 0 then g a - g 0
        else 0) + (if i.val = 1 then g b - g 0 else 0) + (if i.val = 2 then g d - g 0 else 0)
      from fun i ↦ by dsimp only [threeTuple]; split_ifs <;> simp_all,
      Finset.sum_add_distrib, hsingle 0 (by omega), hsingle 1 (by omega), hsingle 2 (by omega)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  linarith [show (n : ℝ) * g 0 = 3 * g 0 + ((n : ℝ) - 3) * g 0 by ring]
private lemma threeTuple_mem_probSimplex {n : ℕ} (hn : 3 ≤ n) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hsum : a + b + d = 1) :
    threeTuple n a b d ∈ ProbSimplex n := mem_probSimplex_iff_nonneg_sum_eq_one.mpr
  ⟨fun i ↦ by dsimp only [threeTuple]; split_ifs <;> linarith, by
    have h := sum_comp_threeTuple hn a b d id; simp only [id_eq, mul_zero, add_zero] at h
    linarith⟩
private lemma negator_add_of_sum_le_one {n : ℕ} (hn : 3 ≤ n) {N : ℝ → ℝ} (hN : IsNegator n N)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) : N x + N y = N (x + y) + N 0 := by
  have hp := hN.2.1 (threeTuple n x y (1 - x - y))
    (threeTuple_mem_probSimplex hn hx hy (by linarith) (by ring))
  have hq := hN.2.1 (threeTuple n (x + y) 0 (1 - x - y))
    (threeTuple_mem_probSimplex hn (add_nonneg hx hy) le_rfl (by linarith) (by ring))
  rw [sum_comp_threeTuple hn x y (1 - x - y) N] at hp
  rw [sum_comp_threeTuple hn (x + y) 0 (1 - x - y) N] at hq; linarith
private lemma monotoneOn_linear_of_add {g : ℝ → ℝ} (hmono : MonotoneOn g (Set.Icc (0 : ℝ) 1))
    (hadd : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → g (x + y) = g x + g y)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : g x = g 1 * x := by
  have hg0 : g 0 = 0 := by
    have := hadd (x := 0) (y := 0) le_rfl le_rfl (by norm_num); simp only [add_zero] at this
    linarith
  have hg1_nn : 0 ≤ g 1 := by
    have := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one; linarith
  have hnat_mul : ∀ (m : ℕ) {t : ℝ}, 0 ≤ t → (m : ℝ) * t ≤ 1 →
      g ((m : ℝ) * t) = (m : ℝ) * g t := by
    intro m; induction m with
    | zero => intro t _ _; simp [hg0]
    | succ m ih =>
      intro t ht hmt
      have hmt' : (m : ℝ) * t ≤ 1 := by
        nlinarith [show (m : ℝ) * t ≤ ((m + 1 : ℕ) : ℝ) * t by push_cast; nlinarith]
      rw [show ((m + 1 : ℕ) : ℝ) * t = (m : ℝ) * t + t by push_cast; ring,
        hadd (mul_nonneg (Nat.cast_nonneg m) ht) ht (by push_cast at hmt; linarith), ih ht hmt']
      push_cast; ring
  have hrat : ∀ (m k : ℕ), 0 < k → m ≤ k →
      g ((m : ℝ) / (k : ℝ)) = g 1 * ((m : ℝ) / (k : ℝ)) := by
    intro m k hk hmk; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hmul1 : (k : ℝ) * (1 / (k : ℝ)) = 1 := mul_one_div_cancel hk_pos.ne'
    have h1 : g 1 = (k : ℝ) * g (1 / (k : ℝ)) := by
      have h := hnat_mul k (t := 1 / (k : ℝ)) (div_nonneg zero_le_one hk_pos.le) (by rw [hmul1])
      rwa [hmul1] at h
    have hm := hnat_mul m (t := 1 / (k : ℝ)) (div_nonneg zero_le_one hk_pos.le)
      (by rw [mul_one_div, div_le_one hk_pos]; exact Nat.cast_le.mpr hmk)
    rw [mul_one_div] at hm; rw [hm, h1]; field_simp [hk_pos.ne']
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos; · simp [hg0]
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt1; · simp
  have happrox : ∀ ε > 0, |g x - g 1 * x| ≤ ε := by
    intro ε hε; obtain ⟨k, hk⟩ := exists_nat_gt ((g 1 + 1) / ε)
    have hk_pos_nat : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [Nat.cast_zero] at hk; linarith [div_pos (by linarith : 0 < g 1 + 1) hε]
      · exact hk_pos
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos_nat
    let m : ℕ := Nat.floor ((k : ℝ) * x)
    have hm_le : (m : ℝ) ≤ (k : ℝ) * x := Nat.floor_le (mul_nonneg hk_pos.le hx_pos.le)
    have hx_lt_m1 : (k : ℝ) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hm_lt_k : m < k := Nat.cast_lt.mp
      (hm_le.trans_lt (by simpa using mul_lt_mul_of_pos_left hx_lt1 hk_pos))
    have hlo : (m : ℝ) / (k : ℝ) ≤ x := (div_le_iff₀ hk_pos).mpr (by linarith)
    have hhi : x ≤ ((m + 1 : ℕ) : ℝ) / (k : ℝ) := by rw [le_div_iff₀ hk_pos]; push_cast; linarith
    have h1 := hmono ⟨div_nonneg (Nat.cast_nonneg _) hk_pos.le,
      (div_le_one hk_pos).mpr (Nat.cast_le.mpr hm_lt_k.le)⟩ hx hlo
    have h2 := hmono hx ⟨div_nonneg (Nat.cast_nonneg _) hk_pos.le,
      (div_le_one hk_pos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hm_lt_k))⟩ hhi
    rw [hrat m k hk_pos_nat hm_lt_k.le] at h1
    rw [hrat (m + 1) k hk_pos_nat (Nat.succ_le_of_lt hm_lt_k)] at h2
    have hg1_diff : g 1 * (((m + 1 : ℕ) : ℝ) / (k : ℝ)) - g 1 * ((m : ℝ) / (k : ℝ)) ≤ ε := by
      rw [← mul_sub, show ((m + 1 : ℕ) : ℝ) / (k : ℝ) - (m : ℝ) / (k : ℝ) = 1 / (k : ℝ) by
        push_cast; rw [add_div]; ring, mul_one_div, div_le_iff₀ hk_pos]
      have := (div_lt_iff₀ hε).mp hk; linarith
    have := mul_le_mul_of_nonneg_left hhi hg1_nn; have := mul_le_mul_of_nonneg_left hlo hg1_nn
    rw [abs_le]; constructor <;> linarith
  exact le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by linarith [(abs_le.mp (happrox ε hε)).2])
    (le_of_forall_pos_le_add fun ε hε ↦ by linarith [(abs_le.mp (happrox ε hε)).1])

/-- **Klein's structural characterization of independent negators**: for $n \ge 3$, a function
$N : \mathbb{R} \to \mathbb{R}$ is an $n$-ary negator if and only if on $[0, 1]$ it coincides
with $N_\alpha(x) = \alpha \frac{1}{n} + (1 - \alpha) \frac{1 - x}{n - 1}$ for some
$\alpha \in [0, 1]$. -/
theorem isNegator_iff_exists_indepNegator {n : ℕ} (hn : 3 ≤ n) (N : ℝ → ℝ) :
    IsNegator n N ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, N x = indepNegator n α x := by
  refine ⟨fun hN ↦ ?_, ?_⟩
  · let g : ℝ → ℝ := fun x ↦ N 0 - N x
    have hg_mono : MonotoneOn g (Set.Icc (0 : ℝ) 1) :=
      fun x hx y hy hxy ↦ sub_le_sub_left (hN.2.2 hx hy hxy) (N 0)
    have hg_add : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → g (x + y) = g x + g y :=
      fun hx hy hxy ↦ by dsimp only [g]; linarith [negator_add_of_sum_le_one hn hN hx hy hxy]
    let c : ℝ := g 1
    have hNx : ∀ x ∈ Set.Icc (0 : ℝ) 1, N x = N 0 - c * x := fun x hx ↦ by
      have hgx := monotoneOn_linear_of_add hg_mono hg_add hx; dsimp only [g, c] at hgx ⊢; linarith
    have hc_nn : 0 ≤ c := by
      have := hN.2.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one; linarith
    let i₀ : Fin n := ⟨0, by omega⟩; let p₀ : Fin n → ℝ := Pi.single i₀ 1
    have hsum_p₀ : ∑ i : Fin n, N (p₀ i) = 1 :=
      hN.2.1 p₀ (ProbabilityTheory.isProbDist_pi_single (X := Fin n) i₀)
    have hcongr : ∑ i ∈ Finset.univ.erase i₀, N (p₀ i) = ∑ _i ∈ Finset.univ.erase i₀, N 0 :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [p₀, Pi.single_eq_of_ne (Finset.mem_erase.mp hi).1]
    have hsum_eval : ∑ i : Fin n, N (p₀ i) = (n : ℝ) * N 0 - c := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
        show p₀ i₀ = 1 from Pi.single_eq_same i₀ 1]; dsimp only [c, g]; ring
    have hn_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hN0 : N 0 = (1 + c) / (n : ℝ) := by rw [eq_div_iff hn_pos.ne']; linarith
    let α : ℝ := 1 - ((n : ℝ) - 1) * c
    have hN1_eq : N 1 = α / (n : ℝ) := by
      rw [hNx 1 ⟨zero_le_one, le_rfl⟩, mul_one, hN0]; dsimp only [α]; field_simp [hn_pos.ne']; ring
    have hα_nn : 0 ≤ α := (div_nonneg_iff.mp (hN1_eq ▸ (hN.1 ⟨zero_le_one, le_rfl⟩).1)).elim
      (fun h ↦ h.1) (fun h ↦ absurd h.2 (by linarith))
    refine ⟨α, ⟨hα_nn, by dsimp only [α]; nlinarith⟩, fun x hx ↦ ?_⟩
    rw [hNx x hx, hN0, indepNegator_apply]; dsimp only [α]
    field_simp [hn_pos.ne', hsub_pos.ne']; ring
  · rintro ⟨α, hα, hEq⟩; have hind := isNegator_indepNegator (by omega : 2 ≤ n) hα
    refine ⟨fun x hx ↦ by rw [hEq x hx]; exact hind.1 hx,
      fun p hp ↦ by rw [Finset.sum_congr rfl fun i _ ↦
        hEq (p i) (mem_Icc_of_mem_probSimplex hp i)]; exact hind.2.1 p hp,
      fun x hx y hy hxy ↦ by rw [hEq x hx, hEq y hy]; exact hind.2.2 hx hy hxy⟩

/-- **Sharpness at $n = 2$**: when $n = 2$, $N(x) = \frac{1}{2} + \frac{(1 - 2x)^3}{2}$ is a
nonlinear $2$-ary negator that does not agree with `indepNegator 2 α` on $[0, 1]$ for any
$\alpha \in [0, 1]$. -/
theorem exists_isNegator_fin_two_not_indepNegator :
    ∃ N : ℝ → ℝ, IsNegator 2 N ∧
      ¬ ∃ α ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1, N x = indepNegator 2 α x := by
  let N : ℝ → ℝ := fun x ↦ 1 / 2 + (1 - 2 * x) ^ 3 / 2
  refine ⟨N, ⟨fun x hx ↦ ?_, fun p hp ↦ ?_, fun x hx y hy hxy ↦ ?_⟩, ?_⟩
  · have hpow1 : -1 ≤ (1 - 2 * x) ^ 3 := by nlinarith [hx.1, hx.2, sq_nonneg (1 - 2 * x)]
    have hpow2 : (1 - 2 * x) ^ 3 ≤ 1 := by nlinarith [hx.1, hx.2, sq_nonneg (1 - 2 * x)]
    exact ⟨by dsimp only [N]; linarith, by dsimp only [N]; linarith⟩
  · have hp_sum : p 0 + p 1 = 1 := by
      simpa [Fin.sum_univ_two] using sum_eq_one_of_mem_probSimplex hp
    rw [Fin.sum_univ_two]; dsimp only [N]; rw [show 1 - 2 * p 1 = -(1 - 2 * p 0) by linarith]; ring
  · dsimp only [N]; nlinarith [sq_nonneg ((1 - 2 * x) + (1 - 2 * y) / 2), sq_nonneg (1 - 2 * y)]
  · rintro ⟨α, _, hEq⟩
    have h0 := hEq 0 ⟨le_rfl, zero_le_one⟩; have hq := hEq (1 / 4) ⟨by norm_num, by norm_num⟩
    dsimp only [N] at h0 hq; simp only [indepNegator_apply, Nat.cast_ofNat] at h0 hq; linarith

end Negators

/-! ### 3. Majorization, Schur-concavity, and $\phi$-entropies -/

section MajorizationAndPhiEntropy

/-- **Majorization in decreasing-sum form**: $\mathbf{x} \preceq \mathbf{y}$ holds if and only
if $\sum_{i < k} x_i^\downarrow \le \sum_{i < k} y_i^\downarrow$ for every $k \le n$ and
$\sum_i x_i^\downarrow = \sum_i y_i^\downarrow$. -/
theorem majorizedBy_iff_decSort_sum {n : ℕ} (x y : Fin n → ℝ) :
    TauCeti.MajorizedBy x y ↔
      (∀ k ≤ n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), TauCeti.decSort x i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), TauCeti.decSort y i) ∧
        ∑ i : Fin n, TauCeti.decSort x i = ∑ i : Fin n, TauCeti.decSort y i := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def,
    TauCeti.sum_decSort, TauCeti.sum_decSort]; simp_rw [TauCeti.prefixSum_def]
  refine and_congr_left' ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  rw [← TauCeti.prefixSum_def, ← TauCeti.prefixSum_def, ← TauCeti.prefixSum_min k,
    ← TauCeti.prefixSum_min k (TauCeti.decSort y), TauCeti.prefixSum_def, TauCeti.prefixSum_def]
  exact h (min k n) (min_le_right k n)

/-- Strict-index variant of `majorizedBy_iff_decSort_sum` with $k < n$ and equal total sums. -/
theorem majorizedBy_iff_decSort_sum_lt {n : ℕ} (x y : Fin n → ℝ) :
    TauCeti.MajorizedBy x y ↔
      (∀ k < n,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), TauCeti.decSort x i ≤
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), TauCeti.decSort y i) ∧
        ∑ i : Fin n, TauCeti.decSort x i = ∑ i : Fin n, TauCeti.decSort y i := by
  rw [majorizedBy_iff_decSort_sum]
  refine and_congr_left fun hsum ↦ ⟨fun h k hk ↦ h k hk.le, fun h k hk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with hkn | hlt
  · subst k; rw [Finset.filter_true_of_mem fun i _ ↦ i.isLt, hsum]
  · exact h k hlt

/-- Order-preserving characterization of Schur-convex functions on `ProbSimplex n`. -/
theorem isSchurConvexOn_probSimplex_iff {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} :
    TauCeti.IsSchurConvexOn (ProbSimplex n) ψ ↔
      ∀ ⦃bp⦄, bp ∈ ProbSimplex n → ∀ ⦃bq⦄, bq ∈ ProbSimplex n →
        TauCeti.MajorizedBy bp bq → ψ bp ≤ ψ bq :=
  TauCeti.isSchurConvexOn_iff

/-- Order-reversing characterization of Schur-concave functions on `ProbSimplex n`. -/
theorem isSchurConcaveOn_probSimplex_iff {n : ℕ} {ψ : (Fin n → ℝ) → ℝ} :
    TauCeti.IsSchurConcaveOn (ProbSimplex n) ψ ↔
      ∀ ⦃bp⦄, bp ∈ ProbSimplex n → ∀ ⦃bq⦄, bq ∈ ProbSimplex n →
        TauCeti.MajorizedBy bp bq → ψ bq ≤ ψ bp :=
  TauCeti.isSchurConcaveOn_iff

/-- The $\phi$-entropy $H_\phi(\mathbf{p}) = \sum_{i=1}^n \phi(p_i)$ induced by a real function
$\phi : \mathbb{R} \to \mathbb{R}$. -/
def phiEntropy {n : ℕ} (φ : ℝ → ℝ) (p : Fin n → ℝ) : ℝ := ∑ i : Fin n, φ (p i)
lemma phiEntropy_def {n : ℕ} (φ : ℝ → ℝ) (p : Fin n → ℝ) : phiEntropy φ p = ∑ i, φ (p i) := rfl

/-- Every $\phi$-entropy generated by a concave function $\phi$ on $[0, 1]$ is Schur-concave on
`ProbSimplex n`. -/
theorem isSchurConcaveOn_phiEntropy {n : ℕ} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ) :
    TauCeti.IsSchurConcaveOn (ProbSimplex n) (phiEntropy φ) :=
  (ConcaveOn.isSchurConcaveOn_sum (n := n) hφ).mono fun _ hp i ↦ mem_Icc_of_mem_probSimplex hp i

/-- **Strict Schur-concavity of strictly concave $\phi$-entropies**: if $\phi$ is strictly concave
on $[0, 1]$, $\mathbf{p} \preceq \mathbf{q}$ in `ProbSimplex n`, and $\mathbf{p}$ is not a
permutation of $\mathbf{q}$, then $H_\phi(\mathbf{q}) < H_\phi(\mathbf{p})$. -/
theorem phiEntropy_lt_of_strictConcaveOn {n : ℕ} {φ : ℝ → ℝ}
    (hφ : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ) {p q : Fin n → ℝ}
    (hq : q ∈ ProbSimplex n) (hpq : TauCeti.MajorizedBy p q)
    (hne : TauCeti.decSort p ≠ TauCeti.decSort q) : phiEntropy φ q < phiEntropy φ p :=
  TauCeti.MajorizedBy.sum_comp_gt_of_strictConcaveOn hpq hφ
    (fun i ↦ mem_Icc_of_mem_probSimplex hq i) hne

end MajorizationAndPhiEntropy

end Papers.arxiv_2608_00594
end
