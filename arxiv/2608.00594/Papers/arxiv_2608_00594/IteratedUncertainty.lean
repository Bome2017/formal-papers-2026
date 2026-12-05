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

public import PaperLib.Analysis.Convex.DoublyStochasticMajorization
public import PaperLib.InformationTheory.Entropy.ProbabilityNegation
public import Papers.arxiv_2608_00594.SchurConcave

/-!
# Quantifying Uncertainty Increase and Convergence under Iterated Negation

Formalization of Section 6 (`\label{sec:increasing}`, lines 692–839, including Figure 1 and
Figure 2) of Roberto Bruno and Ugo Vaccaro, *"An Information Theoretic Treatment of Yager's
Probability Distribution Negation"* (`arXiv:2608.00594v1`).

## Main declarations

- Majorization & Schur-concave increase: `yagerNegation_eq_vecMul_yagerNegMatrix`,
  `majorizedBy_yagerNegation_self`, `majorizedBy_indepNegation_self`,
  `schurConcave_le_indepNegation`, `schurConcave_le_of_isNegator`,
  `phiEntropy_le_indepNegation`, `shannonEntropyBase2_le_indepNegation`,
  `phiEntropy_lt_indepNegation_of_three_le`.
- Transition matrix & Dobrushin coefficient: `indepNegMatrix`, `indepNegMatrix_def`,
  `indepNegMatrix_apply`, `isSymm_indepNegMatrix`, `indepNegMatrix_mem_doublyStochastic`,
  `vecMul_indepNegMatrix`, `iterate_indepNegation_mem_probSimplex`,
  `iterate_indepNegation_eq_vecMul_pow`, `ergodicityCoeff_indepNegMatrix`.
- Quantitative $\phi$-entropy lower bounds: `phiEntropy_uniformDist`,
  `phiEntropy_indepNegation_ge_one_step`, `phiEntropy_iterate_indepNegation_ge`,
  `shannonEntropyBase2_iterate_indepNegation_ge`.
- Closed-form iterates & asymptotic convergence: `iterate_indepNegation_sub_uniformDist`,
  `sum_abs_iterate_indepNegation_sub_uniformDist`, `tendsto_iterate_indepNegation`,
  `shannonEntropyBase2_uniformDist`, `shannonEntropyBase2_le_logb_card`,
  `shannonEntropyBase2_eq_logb_card_iff`, `tendsto_shannonEntropyBase2_iterate_indepNegation`.
- Numerical trajectories & lower-bound comparisons: `fig1Initial`,
  `fig1Initial_mem_probSimplex`, `fig1_iterate_values`, `fig1_l1_contraction`, `fig2Initial`,
  `fig2Initial_mem_probSimplex`, `fig2_thm8_comparison`.

## Source correspondence

In `arXiv.tex` (`\label{sec:increasing}`, lines 692–839):
- `\label{th:p_maj_N}`: `yagerNegation_eq_vecMul_yagerNegMatrix`,
  `majorizedBy_yagerNegation_self`, `majorizedBy_indepNegation_self`.
- `\label{cor:schur_concave_increase}` and $\phi$-entropy / Shannon specializations:
  `schurConcave_le_indepNegation`, `schurConcave_le_of_isNegator`, `phiEntropy_le_indepNegation`,
  `shannonEntropyBase2_le_indepNegation`, `phiEntropy_lt_indepNegation_of_three_le`.
- Eqs. `\label{eq:A_alpha_def}`, `\label{eq:sum_def}`:
  `indepNegMatrix`, `indepNegMatrix_mem_doublyStochastic`, `vecMul_indepNegMatrix`,
  `iterate_indepNegation_mem_probSimplex`, `iterate_indepNegation_eq_vecMul_pow`,
  `ergodicityCoeff_indepNegMatrix`.
- `\label{th:lb_alpha}`: `phiEntropy_uniformDist`,
  `phiEntropy_indepNegation_ge_one_step`, `phiEntropy_iterate_indepNegation_ge`,
  `shannonEntropyBase2_iterate_indepNegation_ge`.
- Asymptotic convergence (lines 817–823): `iterate_indepNegation_sub_uniformDist`,
  `sum_abs_iterate_indepNegation_sub_uniformDist`, `tendsto_iterate_indepNegation`,
  `shannonEntropyBase2_uniformDist`, `shannonEntropyBase2_le_logb_card`,
  `shannonEntropyBase2_eq_logb_card_iff`, `tendsto_shannonEntropyBase2_iterate_indepNegation`.
- Figure 1 (`simplex.png`, lines 824–831): `fig1Initial`,
  `fig1Initial_mem_probSimplex`, `fig1_iterate_values`, `fig1_l1_contraction`.
- Figure 2 (`thm8.png`, lines 833–838): `fig2Initial`,
  `fig2Initial_mem_probSimplex`, `fig2_thm8_comparison`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal Matrix
open Filter Topology PaperLib

namespace Papers.arxiv_2608_00594

/-! ### 1. Majorization by initial distribution and Schur-concave uncertainty increase -/

section MajorizationAndSchurConcave

/-- On `ProbSimplex n`, Yager's negation is realized by right multiplication with the hollow
uniform off-diagonal matrix `ProbabilityTheory.yagerNegMatrix ℝ (Fin n)`. -/
theorem yagerNegation_eq_vecMul_yagerNegMatrix {n : ℕ} {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) :
    yagerNegation n bp = Matrix.vecMul bp (ProbabilityTheory.yagerNegMatrix ℝ (Fin n)) := by
  rw [yagerNegation_eq_yagerNeg hp, ← ProbabilityTheory.yagerNegMatrix_mulVec bp,
    ← Matrix.vecMul_transpose, (ProbabilityTheory.isSymm_yagerNegMatrix ℝ (Fin n)).eq]

/-- For $n \ge 2$ and $\mathbf{p} \in \mathcal{P}_n$, Yager's negation $\mathcal{N}_Y(\mathbf{p})$
is majorized by $\mathbf{p}$. -/
theorem majorizedBy_yagerNegation_self {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) : TauCeti.MajorizedBy (yagerNegation n bp) bp := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  rw [yagerNegation_eq_vecMul_yagerNegMatrix hp]
  exact Matrix.majorizedBy_vecMul_of_mem_doublyStochastic
    (ProbabilityTheory.yagerNegMatrix_mem_doublyStochastic (Fin n)) bp

/-- For $n \ge 2$, $\mathbf{p} \in \mathcal{P}_n$, and $\alpha \in [0, 1]$, every independent
negation $\mathcal{N}_\alpha(\mathbf{p})$ is majorized by $\mathbf{p}$. -/
theorem majorizedBy_indepNegation_self {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.MajorizedBy (indepNegation n α bp) bp :=
  (majorizedBy_indepNegation_yagerNegation hn hp hα).trans (majorizedBy_yagerNegation_self hn hp)

/-- Every Schur-concave function $\psi$ on `ProbSimplex n` ($n \ge 2$) is nondecreasing under
any independent negation: $\psi(\mathbf{p}) \le \psi(\mathcal{N}_\alpha(\mathbf{p}))$ for all
$\alpha \in [0, 1]$. -/
theorem schurConcave_le_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : TauCeti.IsSchurConcaveOn (ProbSimplex n) ψ) :
    ψ bp ≤ ψ (indepNegation n α bp) :=
  TauCeti.isSchurConcaveOn_iff.mp hψ (indepNegation_mem_probSimplex hn hα hp) hp
    (majorizedBy_indepNegation_self hn hp hα)

/-- Every Schur-concave function $\psi$ on `ProbSimplex n` ($n \ge 3$) is nondecreasing under
every $n$-ary negator `IsNegator n N`: $\psi(\mathbf{p}) \le \psi(N(\mathbf{p}))$. -/
theorem schurConcave_le_of_isNegator {n : ℕ} (hn : 3 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {N : ℝ → ℝ} (hN : IsNegator n N) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : TauCeti.IsSchurConcaveOn (ProbSimplex n) ψ) :
    ψ bp ≤ ψ (fun i ↦ N (bp i)) := by
  obtain ⟨α, hα, hEq⟩ := (isNegator_iff_exists_indepNegator hn N).mp hN
  have hfun : (fun i ↦ N (bp i)) = indepNegation n α bp :=
    funext fun i ↦ hEq (bp i) (mem_Icc_of_mem_probSimplex hp i)
  rw [hfun]
  exact schurConcave_le_indepNegation (by omega) hp hα hψ

/-- Every concave $\phi$-entropy on $[0, 1]$ is nondecreasing under any independent negation
($n \ge 2$, $\alpha \in [0, 1]$). -/
theorem phiEntropy_le_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ) :
    phiEntropy φ bp ≤ phiEntropy φ (indepNegation n α bp) :=
  schurConcave_le_indepNegation hn hp hα (isSchurConcaveOn_phiEntropy hφ)

/-- Base-$2$ Shannon entropy is nondecreasing under any independent negation ($n \ge 2$,
$\alpha \in [0, 1]$). -/
theorem shannonEntropyBase2_le_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    shannonEntropyBase2 bp ≤ shannonEntropyBase2 (indepNegation n α bp) :=
  schurConcave_le_indepNegation hn hp hα (isSchurConcaveOn_shannonEntropyBase2 n)

private lemma sum_comp_decSort_eq {n : ℕ} (g : ℝ → ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin n, g (TauCeti.decSort x i) = ∑ i : Fin n, g (x i) := by
  have hcomp : (fun i : Fin n ↦ g (TauCeti.decSort x i)) = (g ∘ x) ∘ Tuple.sortDesc x := by
    ext i
    rw [Function.comp_apply, Function.comp_apply, TauCeti.decSort_eq_comp_sortDesc]
    rfl
  rw [hcomp]
  exact Equiv.sum_comp (Tuple.sortDesc x) (g ∘ x)

private lemma decSort_yagerNegation_ne_self {n : ℕ} (hn : 3 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) :
    TauCeti.decSort (yagerNegation n bp) ≠ TauCeti.decSort bp := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hinv_pos : 0 < ((n : ℝ) - 1)⁻¹ := inv_pos.mpr hsub_pos
  have hinv_le : ((n : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ hsub_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hinv_sq_lt : ((n : ℝ) - 1)⁻¹ ^ 2 < 1 := by nlinarith
  have hsum_yag :
      ∑ i : Fin n, (yagerNegation n bp i - (n : ℝ)⁻¹) ^ 2 =
        ((n : ℝ) - 1)⁻¹ ^ 2 * ∑ i : Fin n, (bp i - (n : ℝ)⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstep := ProbabilityTheory.yagerNeg_sub_inv_card (sum_eq_one_of_mem_probSimplex hp) i
    rw [← yagerNegation_eq_yagerNeg hp, Fintype.card_fin] at hstep
    rw [hstep]
    ring
  have hex : ∃ i₀ : Fin n, bp i₀ ≠ (n : ℝ)⁻¹ := by
    by_contra hall
    push Not at hall
    exact hne (funext fun i ↦ by simpa [uniformDist_apply, one_div] using hall i)
  obtain ⟨i₀, hi₀⟩ := hex
  have hsq_pos : 0 < ∑ i : Fin n, (bp i - (n : ℝ)⁻¹) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀))
      (Finset.single_le_sum (fun (i : Fin n) _ ↦ sq_nonneg (bp i - (n : ℝ)⁻¹))
        (Finset.mem_univ i₀))
  intro hdec
  have hsum_eq :
      ∑ i : Fin n, (yagerNegation n bp i - (n : ℝ)⁻¹) ^ 2 =
        ∑ i : Fin n, (bp i - (n : ℝ)⁻¹) ^ 2 := by
    rw [← sum_comp_decSort_eq (fun t : ℝ ↦ (t - (n : ℝ)⁻¹) ^ 2) (yagerNegation n bp), hdec,
      sum_comp_decSort_eq (fun t : ℝ ↦ (t - (n : ℝ)⁻¹) ^ 2) bp]
  rw [hsum_yag] at hsum_eq
  nlinarith

/-- For $n \ge 3$, every non-uniform $\mathbf{p} \in \mathcal{P}_n$, $\alpha \in [0, 1]$, and
strictly concave $\phi$ on $[0, 1]$,
$H_\phi(\mathbf{p}) < H_\phi(\mathcal{N}_\alpha(\mathbf{p}))$. -/
theorem phiEntropy_lt_indepNegation_of_three_le {n : ℕ} (hn : 3 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ) :
    phiEntropy φ bp < phiEntropy φ (indepNegation n α bp) :=
  lt_of_lt_of_le
    (phiEntropy_lt_of_strictConcaveOn hφ hp (majorizedBy_yagerNegation_self (by omega) hp)
      (decSort_yagerNegation_ne_self hn hp hne))
    (phiEntropy_yagerNegation_le_indepNegation (by omega) hp hα hφ.concaveOn)

end MajorizationAndSchurConcave

/-! ### 2. Transition matrix $A_\alpha$, iterates, and Dobrushin ergodicity coefficient -/

section TransitionMatrix

/-- The $n \times n$ transition matrix $A_\alpha$ representing the independent negator $N_\alpha$,
with diagonal entries $\alpha / n$ and off-diagonal entries
$\alpha / n + (1 - \alpha) / (n - 1)$. -/
def indepNegMatrix (n : ℕ) (α : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦
    if k = l then α / (n : ℝ) else α / (n : ℝ) + (1 - α) / ((n : ℝ) - 1)

/-- Definitional unfolding of `indepNegMatrix`. -/
lemma indepNegMatrix_def (n : ℕ) (α : ℝ) :
    indepNegMatrix n α =
      Matrix.of fun k l ↦
        if k = l then α / (n : ℝ) else α / (n : ℝ) + (1 - α) / ((n : ℝ) - 1) :=
  rfl

/-- Entrywise evaluation of `indepNegMatrix`. -/
@[simp, grind =]
lemma indepNegMatrix_apply (n : ℕ) (α : ℝ) (k l : Fin n) :
    indepNegMatrix n α k l =
      if k = l then α / (n : ℝ) else α / (n : ℝ) + (1 - α) / ((n : ℝ) - 1) :=
  rfl

/-- The transition matrix `indepNegMatrix n α` is symmetric. -/
@[simp]
lemma isSymm_indepNegMatrix (n : ℕ) (α : ℝ) : (indepNegMatrix n α).IsSymm := by
  ext k l
  simp [eq_comm]

/-- For $n \ge 2$ and $\alpha \in [0, 1]$, `indepNegMatrix n α` is doubly stochastic. -/
theorem indepNegMatrix_mem_doublyStochastic {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    indepNegMatrix n α ∈ doublyStochastic ℝ (Fin n) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  have hrow : ∀ k : Fin n, ∑ l : Fin n, indepNegMatrix n α k l = 1 := fun k ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      show indepNegMatrix n α k k = α / (n : ℝ) by simp]
    have hcongr :
        ∑ l ∈ Finset.univ.erase k, indepNegMatrix n α k l =
          ∑ _l ∈ Finset.univ.erase k, (α / (n : ℝ) + (1 - α) / ((n : ℝ) - 1)) :=
      Finset.sum_congr rfl fun l hl ↦ by
        simp [indepNegMatrix_apply, (Finset.ne_of_mem_erase hl).symm]
    have hcard : ((Finset.univ.erase k).card : ℝ) = (n : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
    field_simp [hn_pos.ne', hsub_pos.ne']
    ring
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun k l ↦ ?_, hrow, fun l ↦ ?_⟩
  · rw [indepNegMatrix_apply]
    split_ifs
    · exact div_nonneg hα.1 hn_pos.le
    · exact add_nonneg (div_nonneg hα.1 hn_pos.le) (div_nonneg h1α hsub_pos.le)
  · exact (Finset.sum_congr rfl fun k _ ↦ (isSymm_indepNegMatrix n α).apply k l).symm.trans
      (hrow l)

private lemma vecMul_indepNegMatrix_of_sum_eq_one {n : ℕ} {α : ℝ} {p : Fin n → ℝ}
    (hp : ∑ j : Fin n, p j = 1) :
    Matrix.vecMul p (indepNegMatrix n α) = indepNegation n α p := by
  ext k
  rw [Matrix.vecMul, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    show indepNegMatrix n α k k = α / (n : ℝ) by simp]
  have hcongr :
      ∑ j ∈ Finset.univ.erase k, p j * indepNegMatrix n α j k =
        (∑ j ∈ Finset.univ.erase k, p j) * (α / (n : ℝ) + (1 - α) / ((n : ℝ) - 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [indepNegMatrix_apply, Finset.ne_of_mem_erase hj]
  rw [hcongr, Finset.sum_erase_eq_sub (Finset.mem_univ k), hp, indepNegation_apply]
  ring

/-- Right multiplication by `indepNegMatrix n α` on `ProbSimplex n` agrees with
`indepNegation n α`. -/
theorem vecMul_indepNegMatrix {n : ℕ} {α : ℝ} {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n) :
    Matrix.vecMul bp (indepNegMatrix n α) = indepNegation n α bp :=
  vecMul_indepNegMatrix_of_sum_eq_one (sum_eq_one_of_mem_probSimplex hp)

/-- Every iterate `(indepNegation n α)^[i] bp` remains in `ProbSimplex n` for $n \ge 2$ and
$\alpha \in [0, 1]$. -/
theorem iterate_indepNegation_mem_probSimplex {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n) (i : ℕ) :
    (indepNegation n α)^[i] bp ∈ ProbSimplex n := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact indepNegation_mem_probSimplex hn hα ih

private lemma sum_indepNegation_eq_one {n : ℕ} (hn : 2 ≤ n) (α : ℝ) {p : Fin n → ℝ}
    (hp : ∑ j : Fin n, p j = 1) :
    ∑ j : Fin n, indepNegation n α p j = 1 := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  simp only [indepNegation_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
    hp]
  field_simp [hn_pos.ne', hsub_pos.ne']
  ring

private lemma sum_iterate_indepNegation_eq_one {n : ℕ} (hn : 2 ≤ n) (α : ℝ) {p : Fin n → ℝ}
    (hp : ∑ j : Fin n, p j = 1) (i : ℕ) :
    ∑ j : Fin n, ((indepNegation n α)^[i] p) j = 1 := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact sum_indepNegation_eq_one hn α ih

/-- For $n \ge 2$ and $\mathbf{p} \in \mathcal{P}_n$, the $i$-fold iterate of `indepNegation n α`
equals right multiplication by `indepNegMatrix n α ^ i`. -/
theorem iterate_indepNegation_eq_vecMul_pow {n : ℕ} (hn : 2 ≤ n) {α : ℝ} {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) (i : ℕ) :
    (indepNegation n α)^[i] bp = Matrix.vecMul bp (indepNegMatrix n α ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hsum := sum_iterate_indepNegation_eq_one hn α (sum_eq_one_of_mem_probSimplex hp) i
    rw [Function.iterate_succ_apply', ← vecMul_indepNegMatrix_of_sum_eq_one hsum, ih,
      Matrix.vecMul_vecMul, pow_succ]

/-- For $n \ge 2$ and $\alpha \in [0, 1]$, Dobrushin's ergodicity coefficient of
`indepNegMatrix n α` equals $1 - (1 - \alpha) / (n - 1)$. -/
theorem ergodicityCoeff_indepNegMatrix {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    @Matrix.ergodicityCoeff (Fin n) _ ⟨⟨0, by omega⟩⟩ (indepNegMatrix n α) =
      1 - (1 - α) / ((n : ℝ) - 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hr_nonneg : 0 ≤ (1 - α) / ((n : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr hα.2) hsub_pos.le
  have hpair :
      ∀ j k : Fin n, j ≠ k →
        ∑ l : Fin n, |indepNegMatrix n α j l - indepNegMatrix n α k l| =
          2 * ((1 - α) / ((n : ℝ) - 1)) := fun j k hjk ↦ by
    have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hk_mem]
    have hj_term : |indepNegMatrix n α j j - indepNegMatrix n α k j| =
        (1 - α) / ((n : ℝ) - 1) := by
      simp [indepNegMatrix_apply, hjk.symm, abs_of_nonneg hr_nonneg]
    have hk_term : |indepNegMatrix n α j k - indepNegMatrix n α k k| =
        (1 - α) / ((n : ℝ) - 1) := by
      simp [indepNegMatrix_apply, hjk, abs_of_nonneg hr_nonneg]
    have hrest :
        ∑ l ∈ (Finset.univ.erase j).erase k,
            |indepNegMatrix n α j l - indepNegMatrix n α k l| = 0 :=
      Finset.sum_eq_zero fun l hl ↦ by
        have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
        have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [indepNegMatrix_apply, hlj.symm, hlk.symm]
    rw [hj_term, hk_term, hrest, add_zero]
    ring
  have hsup :
      Finset.univ.sup' Finset.univ_nonempty
          (fun p : Fin n × Fin n ↦
            ∑ l : Fin n, |indepNegMatrix n α p.1 l - indepNegMatrix n α p.2 l|) =
        2 * ((1 - α) / ((n : ℝ) - 1)) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun ⟨j, k⟩ _ ↦ ?_
      rcases eq_or_ne j k with rfl | hjk
      · simp only [sub_self, abs_zero, Finset.sum_const_zero]
        positivity
      · exact (hpair j k hjk).le
    · let p₀ : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
      have hp₀ : p₀.1 ≠ p₀.2 := by simp [p₀]
      calc
        2 * ((1 - α) / ((n : ℝ) - 1))
            = ∑ l : Fin n, |indepNegMatrix n α p₀.1 l - indepNegMatrix n α p₀.2 l| :=
          (hpair p₀.1 p₀.2 hp₀).symm
        _ ≤ Finset.univ.sup' Finset.univ_nonempty _ :=
          Finset.le_sup'
            (f := fun p : Fin n × Fin n ↦
              ∑ l : Fin n, |indepNegMatrix n α p.1 l - indepNegMatrix n α p.2 l|)
            (Finset.mem_univ p₀)
  change Matrix.ergodicityCoeff (indepNegMatrix n α) = 1 - (1 - α) / ((n : ℝ) - 1)
  rw [Matrix.ergodicityCoeff_eq_one_sub_half_sup_of_mem_doublyStochastic
      (indepNegMatrix_mem_doublyStochastic hn hα), hsup]
  ring

end TransitionMatrix

/-! ### 3. Quantitative $\phi$-entropy lower bounds for iterated negation -/

section PhiEntropyLowerBound

/-- Evaluation of any $\phi$-entropy at the uniform distribution:
$H_\phi(\mathbf{u}_n) = n \phi(1 / n)$. -/
theorem phiEntropy_uniformDist {n : ℕ} (φ : ℝ → ℝ) :
    phiEntropy φ (uniformDist n) = (n : ℝ) * φ (1 / (n : ℝ)) := by
  simp [phiEntropy_def, uniformDist_apply]

/-- Single-step quantitative lower bound for any concave $\phi$-entropy under an independent
negator ($n \ge 2$, $\alpha \in [0, 1]$). -/
theorem phiEntropy_indepNegation_ge_one_step {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ) :
    (1 - (1 - α) / ((n : ℝ) - 1)) * phiEntropy φ (uniformDist n) +
        ((1 - α) / ((n : ℝ) - 1)) * phiEntropy φ bp ≤
      phiEntropy φ (indepNegation n α bp) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hmo := hφ.le_sum_vecMul_ergodicityCoeff (indepNegMatrix_mem_doublyStochastic hn hα)
    (nonneg_of_mem_probSimplex hp) (sum_eq_one_of_mem_probSimplex hp)
  have herg : (indepNegMatrix n α).ergodicityCoeff = 1 - (1 - α) / ((n : ℝ) - 1) :=
    ergodicityCoeff_indepNegMatrix hn hα
  rw [herg, vecMul_indepNegMatrix hp] at hmo
  simpa only [Fintype.card_fin, inv_eq_one_div, mul_assoc, ← phiEntropy_uniformDist φ,
    ← phiEntropy_def, sub_sub_cancel] using hmo

/-- Quantitative lower bound for any concave $\phi$-entropy after $i$ iterations of an independent
negator ($n \ge 2$, $\alpha \in [0, 1]$). -/
theorem phiEntropy_iterate_indepNegation_ge {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ) (i : ℕ) :
    (1 - ((1 - α) / ((n : ℝ) - 1)) ^ i) * phiEntropy φ (uniformDist n) +
        ((1 - α) / ((n : ℝ) - 1)) ^ i * phiEntropy φ bp ≤
      phiEntropy φ ((indepNegation n α)^[i] bp) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    let r : ℝ := (1 - α) / ((n : ℝ) - 1)
    have hr_nonneg : 0 ≤ r := div_nonneg (sub_nonneg.mpr hα.2) hsub_pos.le
    have hbp_i : (indepNegation n α)^[i] bp ∈ ProbSimplex n :=
      iterate_indepNegation_mem_probSimplex hn hα hp i
    have hstep := phiEntropy_indepNegation_ge_one_step hn hbp_i hα hφ
    rw [← Function.iterate_succ_apply' (indepNegation n α) i bp] at hstep
    have hmul : r * ((1 - r ^ i) * phiEntropy φ (uniformDist n) + r ^ i * phiEntropy φ bp) ≤
        r * phiEntropy φ ((indepNegation n α)^[i] bp) :=
      mul_le_mul_of_nonneg_left ih hr_nonneg
    have hid :
        (1 - r ^ (i + 1)) * phiEntropy φ (uniformDist n) + r ^ (i + 1) * phiEntropy φ bp =
          (1 - r) * phiEntropy φ (uniformDist n) +
            r * ((1 - r ^ i) * phiEntropy φ (uniformDist n) + r ^ i * phiEntropy φ bp) := by
      rw [pow_succ']
      ring
    change (1 - r ^ (i + 1)) * phiEntropy φ (uniformDist n) + r ^ (i + 1) * phiEntropy φ bp ≤
      phiEntropy φ ((indepNegation n α)^[i + 1] bp)
    rw [hid]
    exact (add_le_add le_rfl hmul).trans hstep

/-- Quantitative lower bound for base-$2$ Shannon entropy after $i$ iterations of an independent
negator ($n \ge 2$, $\alpha \in [0, 1]$). -/
theorem shannonEntropyBase2_iterate_indepNegation_ge {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    (1 - ((1 - α) / ((n : ℝ) - 1)) ^ i) * shannonEntropyBase2 (uniformDist n) +
        ((1 - α) / ((n : ℝ) - 1)) ^ i * shannonEntropyBase2 bp ≤
      shannonEntropyBase2 ((indepNegation n α)^[i] bp) := by
  simpa only [shannonEntropyBase2_eq_phiEntropy] using
    phiEntropy_iterate_indepNegation_ge hn hp hα strictConcaveOn_neg_mul_logb_two.concaveOn i

end PhiEntropyLowerBound

/-! ### 4. Closed-form iterates and asymptotic convergence to uniformity -/

section Convergence

private lemma indepNegation_sub_uniformDist_of_sum_eq_one {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    {p : Fin n → ℝ} (hp : ∑ k : Fin n, p k = 1) (j : Fin n) :
    indepNegation n α p j - uniformDist n j =
      -((1 - α) / ((n : ℝ) - 1)) * (p j - uniformDist n j) := by
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hyag := ProbabilityTheory.yagerNeg_sub_inv_card hp j
  rw [Fintype.card_fin, ProbabilityTheory.yagerNeg_of_sum_eq_one hp, Fintype.card_fin] at hyag
  rw [indepNegation_apply, uniformDist_apply]
  have hid :
      α * (1 / (n : ℝ)) + (1 - α) * ((1 - p j) / ((n : ℝ) - 1)) - 1 / (n : ℝ) =
        (1 - α) * ((1 - p j) / ((n : ℝ) - 1) - (n : ℝ)⁻¹) := by
    ring
  rw [hid, hyag, one_div]
  ring

/-- Exact closed-form affine contraction of `((indepNegation n α)^[i] bp) j` around
`uniformDist n j` for $n \ge 2$ and $\mathbf{p} \in \mathcal{P}_n$. -/
theorem iterate_indepNegation_sub_uniformDist {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α : ℝ} (i : ℕ) (j : Fin n) :
    ((indepNegation n α)^[i] bp) j - uniformDist n j =
      (-((1 - α) / ((n : ℝ) - 1))) ^ i * (bp j - uniformDist n j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hsum := sum_iterate_indepNegation_eq_one hn α (sum_eq_one_of_mem_probSimplex hp) i
    rw [Function.iterate_succ_apply', indepNegation_sub_uniformDist_of_sum_eq_one hn hsum j,
      ih, pow_succ']
    ring

/-- Exact $\ell^1$ contraction identity for iterated independent negation around the uniform
distribution ($n \ge 2$, $\alpha \in [0, 1]$). -/
theorem sum_abs_iterate_indepNegation_sub_uniformDist {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    ∑ j : Fin n, |((indepNegation n α)^[i] bp) j - uniformDist n j| =
      ((1 - α) / ((n : ℝ) - 1)) ^ i * ∑ j : Fin n, |bp j - uniformDist n j| := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_nonneg : 0 ≤ (1 - α) / ((n : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr hα.2) (by linarith)
  have hterm : ∀ j : Fin n,
      |((indepNegation n α)^[i] bp) j - uniformDist n j| =
        ((1 - α) / ((n : ℝ) - 1)) ^ i * |bp j - uniformDist n j| := fun j ↦ by
    rw [iterate_indepNegation_sub_uniformDist hn hp i j, abs_mul, abs_pow, abs_neg,
      abs_of_nonneg hr_nonneg]
  simp_rw [hterm, ← Finset.mul_sum]

/-- For $n \ge 3$, $\mathbf{p} \in \mathcal{P}_n$, and $\alpha \in [0, 1]$, the iterates
`(indepNegation n α)^[i] bp` converge to `uniformDist n` as $i \to \infty$. -/
theorem tendsto_iterate_indepNegation {n : ℕ} (hn : 3 ≤ n) {bp : Fin n → ℝ}
    (hp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i : ℕ ↦ (indepNegation n α)^[i] bp) atTop (𝓝 (uniformDist n)) := by
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub_ge : (2 : ℝ) ≤ (n : ℝ) - 1 := by linarith
  have habs : |-((1 - α) / ((n : ℝ) - 1))| < 1 := by
    have hnonneg : 0 ≤ (1 - α) / ((n : ℝ) - 1) :=
      div_nonneg (sub_nonneg.mpr hα.2) (by linarith)
    rw [abs_neg, abs_of_nonneg hnonneg, div_lt_one (by linarith)]
    linarith [hα.1]
  have hpow : Tendsto (fun i : ℕ ↦ (-((1 - α) / ((n : ℝ) - 1))) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
  rw [tendsto_pi_nhds]
  intro j
  have hform :
      (fun i : ℕ ↦ ((indepNegation n α)^[i] bp) j) = fun i : ℕ ↦
        uniformDist n j + (-((1 - α) / ((n : ℝ) - 1))) ^ i * (bp j - uniformDist n j) := by
    ext i
    linarith [iterate_indepNegation_sub_uniformDist (by omega) hp (α := α) i j]
  rw [hform]
  simpa using tendsto_const_nhds.add (hpow.mul_const (bp j - uniformDist n j))

/-- Base-$2$ Shannon entropy of the uniform distribution `uniformDist n` equals $\log_2 n$ for
$n > 0$. -/
theorem shannonEntropyBase2_uniformDist {n : ℕ} (hn : 0 < n) :
    shannonEntropyBase2 (uniformDist n) = Real.logb 2 (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [shannonEntropyBase2_def]
  simp only [uniformDist_apply, one_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Real.logb_inv]
  field_simp [hn_ne]

/-- Base-$2$ Shannon entropy of any distribution in `ProbSimplex n` is at most $\log_2 n$. -/
theorem shannonEntropyBase2_le_logb_card {n : ℕ} {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n) :
    shannonEntropyBase2 bp ≤ Real.logb 2 (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle := InformationTheory.pmfShannonEntropyReal_le_log_card (pmfOfProbSimplex hp)
  have hpmf_eq :
      shannonEntropyBase2 bp =
        InformationTheory.pmfShannonEntropyReal (pmfOfProbSimplex hp) / Real.log 2 := by
    rw [shannonEntropyBase2_eq_div_log_two, InformationTheory.pmfShannonEntropyReal_def]
    simp only [toReal_pmfOfProbSimplex_apply]
  rw [hpmf_eq, Real.logb]
  simpa only [Fintype.card_fin] using div_le_div_of_nonneg_right hle hlog2.le

/-- Base-$2$ Shannon entropy on `ProbSimplex n` attains its maximum $\log_2 n$ if and only if
the distribution equals `uniformDist n`. -/
theorem shannonEntropyBase2_eq_logb_card_iff {n : ℕ} {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n) :
    shannonEntropyBase2 bp = Real.logb 2 (n : ℝ) ↔ bp = uniformDist n := by
  have : Nonempty (Fin n) := ⟨⟨0, pos_of_mem_probSimplex hp⟩⟩
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpmf_eq :
      shannonEntropyBase2 bp =
        InformationTheory.pmfShannonEntropyReal (pmfOfProbSimplex hp) / Real.log 2 := by
    rw [shannonEntropyBase2_eq_div_log_two, InformationTheory.pmfShannonEntropyReal_def]
    simp only [toReal_pmfOfProbSimplex_apply]
  have hiff := InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (pmfOfProbSimplex hp)
  rw [Fintype.card_fin] at hiff
  rw [hpmf_eq, Real.logb, div_left_inj₀ hlog2, hiff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by
    ext i
    rw [pmfOfProbSimplex_apply, h, uniformDist_apply, one_div, PMF.uniformFintype_apply,
      Fintype.card_fin, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (pos_of_mem_probSimplex hp)),
      ENNReal.ofReal_natCast]⟩
  have hi := congr_arg ENNReal.toReal (congr_arg (fun q : PMF (Fin n) ↦ q i) h)
  simpa [PMF.uniformFintype_apply, uniformDist_apply, one_div,
    ENNReal.toReal_ofReal (nonneg_of_mem_probSimplex hp i)] using hi

/-- For $n \ge 3$, $\mathbf{p} \in \mathcal{P}_n$, and $\alpha \in [0, 1]$, the base-$2$ Shannon
entropy of `(indepNegation n α)^[i] bp` converges to $\log_2 n$ as $i \to \infty$. -/
theorem tendsto_shannonEntropyBase2_iterate_indepNegation {n : ℕ} (hn : 3 ≤ n)
    {bp : Fin n → ℝ} (hp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun i : ℕ ↦ shannonEntropyBase2 ((indepNegation n α)^[i] bp)) atTop
      (𝓝 (Real.logb 2 (n : ℝ))) := by
  have hn_pos : 0 < n := by omega
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr_nonneg : 0 ≤ (1 - α) / ((n : ℝ) - 1) :=
    div_nonneg (sub_nonneg.mpr hα.2) (by linarith)
  have hr_lt : (1 - α) / ((n : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith [hα.1]
  have hpow : Tendsto (fun i : ℕ ↦ ((1 - α) / ((n : ℝ) - 1)) ^ i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  have hlower :
      Tendsto
        (fun i : ℕ ↦
          (1 - ((1 - α) / ((n : ℝ) - 1)) ^ i) * Real.logb 2 (n : ℝ) +
            ((1 - α) / ((n : ℝ) - 1)) ^ i * shannonEntropyBase2 bp)
        atTop (𝓝 (Real.logb 2 (n : ℝ))) := by
    simpa using
      ((tendsto_const_nhds (x := (1 : ℝ)).sub hpow).mul_const (Real.logb 2 (n : ℝ))).add
        (hpow.mul_const (shannonEntropyBase2 bp))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds ?_ ?_
  · intro i
    have hlb := shannonEntropyBase2_iterate_indepNegation_ge (by omega) hp hα i
    rwa [shannonEntropyBase2_uniformDist hn_pos] at hlb
  · intro i
    exact shannonEntropyBase2_le_logb_card
      (iterate_indepNegation_mem_probSimplex (by omega) hα hp i)

end Convergence

/-! ### 5. Numerical trajectories and lower-bound comparisons -/

section NumericalTrajectories

/-- Initial ternary probability distribution $(0.85, 0.1, 0.05)$ on `Fin 3`. -/
def fig1Initial : Fin 3 → ℝ := ![85 / 100, 1 / 10, 5 / 100]

/-- `fig1Initial` belongs to `ProbSimplex 3`. -/
theorem fig1Initial_mem_probSimplex : fig1Initial ∈ ProbSimplex 3 := by
  rw [mem_probSimplex_iff_nonneg_sum_eq_one, Fin.sum_univ_three]
  refine ⟨fun i ↦ ?_, by norm_num [fig1Initial]⟩
  fin_cases i <;> norm_num [fig1Initial]

private lemma yagerNegation_three_step (a b c : ℝ) :
    yagerNegation 3 ![a, b, c] = ![(1 - a) / 2, (1 - b) / 2, (1 - c) / 2] := by
  ext j
  fin_cases j <;> norm_num [yagerNegation_apply]

/-- Exact rational trajectory of `(yagerNegation 3)^[i] fig1Initial` for $i = 0, \dots, 6$. -/
theorem fig1_iterate_values :
    (yagerNegation 3)^[0] fig1Initial = ![85 / 100, 1 / 10, 5 / 100] ∧
      (yagerNegation 3)^[1] fig1Initial = ![3 / 40, 9 / 20, 19 / 40] ∧
      (yagerNegation 3)^[2] fig1Initial = ![37 / 80, 11 / 40, 21 / 80] ∧
      (yagerNegation 3)^[3] fig1Initial = ![43 / 160, 29 / 80, 59 / 160] ∧
      (yagerNegation 3)^[4] fig1Initial = ![117 / 320, 51 / 160, 101 / 320] ∧
      (yagerNegation 3)^[5] fig1Initial = ![203 / 640, 109 / 320, 219 / 640] ∧
      (yagerNegation 3)^[6] fig1Initial = ![437 / 1280, 211 / 640, 421 / 1280] := by
  have h0 : (yagerNegation 3)^[0] fig1Initial = ![85 / 100, 1 / 10, 5 / 100] := rfl
  have h1 : (yagerNegation 3)^[1] fig1Initial = ![3 / 40, 9 / 20, 19 / 40] := by
    rw [Function.iterate_succ_apply', h0, yagerNegation_three_step]
    norm_num
  have h2 : (yagerNegation 3)^[2] fig1Initial = ![37 / 80, 11 / 40, 21 / 80] := by
    rw [Function.iterate_succ_apply', h1, yagerNegation_three_step]
    norm_num
  have h3 : (yagerNegation 3)^[3] fig1Initial = ![43 / 160, 29 / 80, 59 / 160] := by
    rw [Function.iterate_succ_apply', h2, yagerNegation_three_step]
    norm_num
  have h4 : (yagerNegation 3)^[4] fig1Initial = ![117 / 320, 51 / 160, 101 / 320] := by
    rw [Function.iterate_succ_apply', h3, yagerNegation_three_step]
    norm_num
  have h5 : (yagerNegation 3)^[5] fig1Initial = ![203 / 640, 109 / 320, 219 / 640] := by
    rw [Function.iterate_succ_apply', h4, yagerNegation_three_step]
    norm_num
  have h6 : (yagerNegation 3)^[6] fig1Initial = ![437 / 1280, 211 / 640, 421 / 1280] := by
    rw [Function.iterate_succ_apply', h5, yagerNegation_three_step]
    norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- Exact $\ell^1$ distance contraction of `(yagerNegation 3)^[i] fig1Initial` toward
`uniformDist 3`, together with the step-6 residual `31 / 1920`. -/
theorem fig1_l1_contraction :
    (∀ i : ℕ,
      ∑ j : Fin 3, |((yagerNegation 3)^[i] fig1Initial) j - uniformDist 3 j| =
        (1 / 2 : ℝ) ^ i * (31 / 30)) ∧
      ∑ j : Fin 3, |((yagerNegation 3)^[6] fig1Initial) j - uniformDist 3 j| = 31 / 1920 := by
  have hsum0 : ∑ j : Fin 3, |fig1Initial j - uniformDist 3 j| = 31 / 30 := by
    rw [Fin.sum_univ_three]
    simp only [fig1Initial, uniformDist_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Nat.cast_ofNat]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 85 / 100 - 1 / 3),
      abs_of_neg (by norm_num : (1 / 10 : ℝ) - 1 / 3 < 0),
      abs_of_neg (by norm_num : (5 / 100 : ℝ) - 1 / 3 < 0)]
    norm_num
  have hall : ∀ i : ℕ,
      ∑ j : Fin 3, |((yagerNegation 3)^[i] fig1Initial) j - uniformDist 3 j| =
        (1 / 2 : ℝ) ^ i * (31 / 30) := fun i ↦ by
    have hsub := sum_abs_iterate_indepNegation_sub_uniformDist (n := 3) (by omega)
      fig1Initial_mem_probSimplex (α := 0) ⟨le_rfl, zero_le_one⟩ i
    rw [indepNegation_zero] at hsub
    rw [hsub, hsum0]
    norm_num
  refine ⟨hall, ?_⟩
  rw [hall 6]
  norm_num

/-- Initial ternary probability distribution $(0.9, 0.08, 0.02)$ on `Fin 3`. -/
def fig2Initial : Fin 3 → ℝ := ![9 / 10, 8 / 100, 2 / 100]

/-- `fig2Initial` belongs to `ProbSimplex 3`. -/
theorem fig2Initial_mem_probSimplex : fig2Initial ∈ ProbSimplex 3 := by
  rw [mem_probSimplex_iff_nonneg_sum_eq_one, Fin.sum_univ_three]
  refine ⟨fun i ↦ ?_, by norm_num [fig2Initial]⟩
  fin_cases i <;> norm_num [fig2Initial]

/-- Exact contraction rates `1 / 2` (at $\alpha = 0$) and `1 / 6` (at $\alpha = 2 / 3$),
base-$2$ Shannon entropy lower bounds across all $i \in \mathbb{N}$, and strict tightening at
$\alpha = 2 / 3$ relative to $\alpha = 0$ starting from `fig2Initial`. -/
theorem fig2_thm8_comparison :
    (1 - (0 : ℝ)) / ((3 : ℝ) - 1) = 1 / 2 ∧
      (1 - (2 / 3 : ℝ)) / ((3 : ℝ) - 1) = 1 / 6 ∧
      (∀ i : ℕ,
        (1 - (1 / 2 : ℝ) ^ i) * Real.logb 2 3 + (1 / 2 : ℝ) ^ i * shannonEntropyBase2 fig2Initial ≤
          shannonEntropyBase2 ((indepNegation 3 0)^[i] fig2Initial)) ∧
      (∀ i : ℕ,
        (1 - (1 / 6 : ℝ) ^ i) * Real.logb 2 3 + (1 / 6 : ℝ) ^ i * shannonEntropyBase2 fig2Initial ≤
          shannonEntropyBase2 ((indepNegation 3 (2 / 3))^[i] fig2Initial)) ∧
      (∀ i : ℕ,
        (1 - (1 / 2 : ℝ) ^ i) * Real.logb 2 3 + (1 / 2 : ℝ) ^ i * shannonEntropyBase2 fig2Initial ≤
          (1 - (1 / 6 : ℝ) ^ i) * Real.logb 2 3 +
            (1 / 6 : ℝ) ^ i * shannonEntropyBase2 fig2Initial) ∧
      (∀ i : ℕ, 1 ≤ i →
        (1 - (1 / 2 : ℝ) ^ i) * Real.logb 2 3 + (1 / 2 : ℝ) ^ i * shannonEntropyBase2 fig2Initial <
          (1 - (1 / 6 : ℝ) ^ i) * Real.logb 2 3 +
            (1 / 6 : ℝ) ^ i * shannonEntropyBase2 fig2Initial) := by
  have hr0 : (1 - (0 : ℝ)) / ((3 : ℝ) - 1) = 1 / 2 := by norm_num
  have hr23 : (1 - (2 / 3 : ℝ)) / ((3 : ℝ) - 1) = 1 / 6 := by norm_num
  have hbound0 : ∀ i : ℕ,
      (1 - (1 / 2 : ℝ) ^ i) * Real.logb 2 3 + (1 / 2 : ℝ) ^ i * shannonEntropyBase2 fig2Initial ≤
        shannonEntropyBase2 ((indepNegation 3 0)^[i] fig2Initial) := fun i ↦ by
    have h := shannonEntropyBase2_iterate_indepNegation_ge (n := 3) (by omega)
      fig2Initial_mem_probSimplex (α := 0) ⟨le_rfl, zero_le_one⟩ i
    rw [shannonEntropyBase2_uniformDist (by omega)] at h
    simp only [Nat.cast_ofNat] at h
    rw [hr0] at h
    exact h
  have hbound23 : ∀ i : ℕ,
      (1 - (1 / 6 : ℝ) ^ i) * Real.logb 2 3 + (1 / 6 : ℝ) ^ i * shannonEntropyBase2 fig2Initial ≤
        shannonEntropyBase2 ((indepNegation 3 (2 / 3))^[i] fig2Initial) := fun i ↦ by
    have h := shannonEntropyBase2_iterate_indepNegation_ge (n := 3) (by omega)
      fig2Initial_mem_probSimplex (α := 2 / 3) ⟨by norm_num, by norm_num⟩ i
    rw [shannonEntropyBase2_uniformDist (by omega)] at h
    simp only [Nat.cast_ofNat] at h
    rw [hr23] at h
    exact h
  have hgap_pos : 0 < Real.logb 2 3 - shannonEntropyBase2 fig2Initial := by
    have hle : shannonEntropyBase2 fig2Initial ≤ Real.logb 2 3 := by
      simpa using shannonEntropyBase2_le_logb_card fig2Initial_mem_probSimplex
    have hne : shannonEntropyBase2 fig2Initial ≠ Real.logb 2 3 := fun heq ↦ by
      have hunif := (shannonEntropyBase2_eq_logb_card_iff fig2Initial_mem_probSimplex).mp
        (by simpa using heq)
      have h0 := congr_fun hunif 0
      simp only [fig2Initial, uniformDist_apply, Matrix.cons_val_zero, Nat.cast_ofNat] at h0
      norm_num at h0
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  have hdiff : ∀ i : ℕ,
      ((1 - (1 / 6 : ℝ) ^ i) * Real.logb 2 3 + (1 / 6 : ℝ) ^ i * shannonEntropyBase2 fig2Initial) -
        ((1 - (1 / 2 : ℝ) ^ i) * Real.logb 2 3 +
          (1 / 2 : ℝ) ^ i * shannonEntropyBase2 fig2Initial) =
        ((1 / 2 : ℝ) ^ i - (1 / 6 : ℝ) ^ i) *
          (Real.logb 2 3 - shannonEntropyBase2 fig2Initial) := fun i ↦ by
    ring
  refine ⟨hr0, hr23, hbound0, hbound23, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hpow_le : (1 / 6 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ i :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) i
    linarith [hdiff i, mul_nonneg (sub_nonneg.mpr hpow_le) hgap_pos.le]
  · have hpow_lt : (1 / 6 : ℝ) ^ i < (1 / 2 : ℝ) ^ i :=
      pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
    linarith [hdiff i, mul_pos (sub_pos.mpr hpow_lt) hgap_pos]

end NumericalTrajectories

end Papers.arxiv_2608_00594

end
