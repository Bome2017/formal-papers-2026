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

public import Papers.arxiv_2608_00594.MajorizationDivergence

import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Majorization, Schur-Concave Minimization, and Shannon Entropy Monotonicity

Formalization of Section 4 of Roberto Bruno and Ugo Vaccaro,
*"An Information Theoretic Treatment of Yager's Probability Distribution Negation"*
(`arXiv:2608.00594v1`).

## Main declarations

- Majorization hierarchy of independent negations: `majorizedBy_uniformDist_of_mem_probSimplex`,
  `indepNegation_eq_smul_add_indepNegation`, `decSort_indepNegation`, `decSort_yagerNegation`,
  `majorizedBy_indepNegation_of_le`, `majorizedBy_indepNegation_of_lt`,
  `majorizedBy_indepNegation_yagerNegation`.
- Schur-concave minimization and $\phi$-entropy bounds: `schurConcave_indepNegation_le_of_le`,
  `schurConcave_yagerNegation_le_indepNegation`, `schurConcave_yagerNegation_le_of_isNegator`,
  `phiEntropy_indepNegation_le_of_le`, `phiEntropy_yagerNegation_le_indepNegation`,
  `phiEntropy_indepNegation_lt_of_lt`, `phiEntropy_yagerNegation_lt_indepNegation`,
  `shannonEntropyBase2_yagerNegation_le_indepNegation`.
- Strengthened Shannon entropy monotonicity via KL divergence: `similarlyOrdered_indepNegation`,
  `shannonEntropyBase2_indepNegation_ge_add_klDivBase2`, `klDivBase2_indepNegation_pos_of_lt`,
  `shannonEntropyBase2_indepNegation_lt`, `strictMonoOn_shannonEntropyBase2_indepNegation`,
  `shannonEntropyBase2_yagerNegation_lt_indepNegation`.

## Source correspondence

In `arXiv.tex`:
- `\label{th:majorization}`: `majorizedBy_indepNegation_of_le`,
  `majorizedBy_indepNegation_of_lt`.
- `\label{cor:majorization}`: `majorizedBy_indepNegation_yagerNegation`.
- `\label{cor:phi_function}` and $\phi$-entropy / Shannon specializations:
  `schurConcave_yagerNegation_le_indepNegation`, `schurConcave_yagerNegation_le_of_isNegator`,
  `phiEntropy_yagerNegation_le_indepNegation`, `phiEntropy_yagerNegation_lt_indepNegation`,
  `shannonEntropyBase2_yagerNegation_le_indepNegation`.
- Strengthened Shannon entropy inequality via relative entropy (eqs. (25)–(26)):
  `similarlyOrdered_indepNegation`, `shannonEntropyBase2_indepNegation_ge_add_klDivBase2`,
  `klDivBase2_indepNegation_pos_of_lt`, `shannonEntropyBase2_indepNegation_lt`,
  `strictMonoOn_shannonEntropyBase2_indepNegation`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped BigOperators ENNReal Matrix
open MeasureTheory InformationTheory

namespace Papers.arxiv_2608_00594

/-! ### 1. Majorization order on the family of independent negations -/

section MajorizationOrder

private lemma yagerNegation_mem_probSimplex_aux {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) : yagerNegation n bp ∈ ProbSimplex n :=
  indepNegation_zero n ▸ indepNegation_mem_probSimplex hn ⟨le_rfl, zero_le_one⟩ hbp

/-- The uniform distribution $\mathbf{u}_n$ is majorized by every $\mathbf{p} \in \mathcal{P}_n$. -/
theorem majorizedBy_uniformDist_of_mem_probSimplex {n : ℕ} {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) : TauCeti.MajorizedBy (uniformDist n) bp := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (pos_of_mem_probSimplex hbp)
  rw [majorizedBy_iff_exists_doublyStochastic_mulVec]
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1 / (n : ℝ)
  refine ⟨M, mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ ↦ div_nonneg zero_le_one hn_pos.le,
    fun _ ↦ ?_, fun _ ↦ ?_⟩, ?_⟩
  · simp [M, mul_inv_cancel₀ hn_pos.ne']
  · simp [M, mul_inv_cancel₀ hn_pos.ne']
  · ext i
    simp [M, Matrix.mulVec, dotProduct, ← Finset.mul_sum, sum_eq_one_of_mem_probSimplex hbp]

/-- Convex-ray representation of `indepNegation n α bp` in terms of `uniformDist n` and
`indepNegation n α' bp` for $\alpha' \ne 1$. -/
theorem indepNegation_eq_smul_add_indepNegation {n : ℕ} {α α' : ℝ} (hα' : α' ≠ 1)
    (bp : Fin n → ℝ) :
    indepNegation n α bp =
      ((α - α') / (1 - α')) • uniformDist n +
        (1 - (α - α') / (1 - α')) • indepNegation n α' bp := by
  have h1α' : 1 - α' ≠ 0 := sub_ne_zero.mpr hα'.symm
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, indepNegation_apply, uniformDist_apply]
  field_simp [h1α']
  ring

/-- For $n \ge 2$ and $\alpha \le 1$, the independent scalar negator `indepNegator n α` is
globally antitone on $\mathbb{R}$. -/
theorem antitone_indepNegator {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α ≤ 1) :
    Antitone (indepNegator n α) := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  intro x y hxy
  simp only [indepNegator_apply]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sub_le_sub_left hxy 1) hsub_pos.le)
      (sub_nonneg.mpr hα))

/-- Decreasing rearrangement of `indepNegation n α bp` for $n \ge 2$ and $\alpha \le 1$. -/
theorem decSort_indepNegation {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : α ≤ 1) (bp : Fin n → ℝ) :
    TauCeti.decSort (indepNegation n α bp) = indepNegator n α ∘ TauCeti.incSort bp :=
  TauCeti.decSort_comp_antitone (antitone_indepNegator hn hα) bp

/-- Decreasing rearrangement of `yagerNegation n bp` for $n \ge 2$. -/
theorem decSort_yagerNegation {n : ℕ} (hn : 2 ≤ n) (bp : Fin n → ℝ) :
    TauCeti.decSort (yagerNegation n bp) = yagerNegator n ∘ TauCeti.incSort bp := by
  simpa [indepNegation_zero, indepNegator_zero] using decSort_indepNegation hn zero_le_one bp

private lemma incSort_zero_lt_inv_card_of_ne_uniformDist {n : ℕ} (hn : 0 < n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) :
    TauCeti.incSort bp ⟨0, hn⟩ < 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_contra hle
  rw [not_lt] at hle
  have hge_all : ∀ j : Fin n, 1 / (n : ℝ) ≤ TauCeti.incSort bp j := fun j ↦
    hle.trans (TauCeti.incSort_monotone bp (Fin.le_def.mpr (Nat.zero_le j.val)))
  have hdiff_sum : ∑ j : Fin n, (TauCeti.incSort bp j - 1 / (n : ℝ)) = 0 := by
    rw [Finset.sum_sub_distrib, TauCeti.sum_incSort, sum_eq_one_of_mem_probSimplex hbp,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one_div_cancel hn_pos.ne', sub_self]
  have heq_all := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hge_all j)).mp
    hdiff_sum
  apply hne
  ext i
  have hi := sub_eq_zero.mp (heq_all ((Tuple.sort bp).symm i) (Finset.mem_univ _))
  simpa [TauCeti.incSort_def, uniformDist_apply] using hi

/-- When $\mathbf{p} \in \mathcal{P}_n$ is non-uniform and $\alpha' < \alpha \le 1$, the largest
coordinate of $\mathcal{N}_\alpha(\mathbf{p})$ is strictly smaller than the largest coordinate of
$\mathcal{N}_{\alpha'}(\mathbf{p})$. -/
theorem decSort_indepNegation_lt_of_lt {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) {α α' : ℝ} (hα : α ≤ 1)
    (hlt : α' < α) :
    TauCeti.decSort (indepNegation n α bp) ⟨0, by omega⟩ <
      TauCeti.decSort (indepNegation n α' bp) ⟨0, by omega⟩ := by
  have hn_pos : 0 < n := by omega
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hinc_lt : TauCeti.incSort bp ⟨0, hn_pos⟩ < 1 / (n : ℝ) :=
    incSort_zero_lt_inv_card_of_ne_uniformDist hn_pos hbp hne
  rw [decSort_indepNegation hn hα bp, decSort_indepNegation hn (hlt.le.trans hα) bp]
  simp only [Function.comp_apply, indepNegator_apply]
  have hdiff :
      (α' * (1 / (n : ℝ)) + (1 - α') * ((1 - TauCeti.incSort bp ⟨0, hn_pos⟩) / ((n : ℝ) - 1))) -
        (α * (1 / (n : ℝ)) + (1 - α) * ((1 - TauCeti.incSort bp ⟨0, hn_pos⟩) / ((n : ℝ) - 1))) =
      (α - α') * (1 / (n : ℝ) - TauCeti.incSort bp ⟨0, hn_pos⟩) / ((n : ℝ) - 1) := by
    field_simp [hn_real_pos.ne', hsub_pos.ne']
    ring
  have hpos : 0 < (α - α') * (1 / (n : ℝ) - TauCeti.incSort bp ⟨0, hn_pos⟩) / ((n : ℝ) - 1) :=
    div_pos (mul_pos (sub_pos.mpr hlt) (sub_pos.mpr hinc_lt)) hsub_pos
  linarith

/-- For non-uniform $\mathbf{p} \in \mathcal{P}_n$ and $\alpha' < \alpha \le 1$, the decreasing
rearrangements of $\mathcal{N}_\alpha(\mathbf{p})$ and $\mathcal{N}_{\alpha'}(\mathbf{p})$ are
distinct. -/
theorem decSort_indepNegation_ne_of_lt {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) {α α' : ℝ} (hα : α ≤ 1)
    (hlt : α' < α) :
    TauCeti.decSort (indepNegation n α bp) ≠ TauCeti.decSort (indepNegation n α' bp) := fun h ↦
  (decSort_indepNegation_lt_of_lt hn hbp hne hα hlt).ne (congr_fun h ⟨0, by omega⟩)

/-- For non-uniform $\mathbf{p} \in \mathcal{P}_n$ and $\alpha' < \alpha \le 1$,
$\mathcal{N}_{\alpha'}(\mathbf{p}) \ne \mathcal{N}_\alpha(\mathbf{p})$. -/
theorem indepNegation_ne_of_lt {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) {α α' : ℝ} (hα : α ≤ 1)
    (hlt : α' < α) :
    indepNegation n α' bp ≠ indepNegation n α bp := fun h ↦
  decSort_indepNegation_ne_of_lt hn hbp hne hα hlt (congrArg TauCeti.decSort h.symm)

/-- **Majorization along the independent negator family**: for $n \ge 2$,
$\mathbf{p} \in \mathcal{P}_n$, and $0 \le \alpha' \le \alpha \le 1$,
$\mathcal{N}_\alpha(\mathbf{p}) \preceq \mathcal{N}_{\alpha'}(\mathbf{p})$. -/
theorem majorizedBy_indepNegation_of_le {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) {α α' : ℝ} (hα' : α' ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hle : α' ≤ α) :
    TauCeti.MajorizedBy (indepNegation n α bp) (indepNegation n α' bp) := by
  rcases eq_or_lt_of_le hα'.2 with rfl | hα'_lt
  · have hα_eq : α = 1 := le_antisymm hα.2 hle
    subst hα_eq
    exact TauCeti.MajorizedBy.refl _
  · let θ : ℝ := (α - α') / (1 - α')
    have h1α'_pos : 0 < 1 - α' := sub_pos.mpr hα'_lt
    have hθ_nonneg : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hle) h1α'_pos.le
    have h1θ_nonneg : 0 ≤ 1 - θ := by
      rw [sub_nonneg]
      exact (div_le_one h1α'_pos).mpr (sub_le_sub_right hα.2 α')
    have hu : uniformDist n ∈ {x : Fin n → ℝ | TauCeti.MajorizedBy x (indepNegation n α' bp)} :=
      majorizedBy_uniformDist_of_mem_probSimplex (indepNegation_mem_probSimplex hn hα' hbp)
    have hq : indepNegation n α' bp ∈
        {x : Fin n → ℝ | TauCeti.MajorizedBy x (indepNegation n α' bp)} :=
      TauCeti.MajorizedBy.refl _
    have hmem := (TauCeti.convex_setOf_majorizedBy (indepNegation n α' bp))
      hu hq hθ_nonneg h1θ_nonneg (add_sub_cancel θ 1)
    rwa [← indepNegation_eq_smul_add_indepNegation hα'_lt.ne bp] at hmem

/-- **Strict-parameter majorization along independent negators**: for $n \ge 2$,
$\mathbf{p} \in \mathcal{P}_n$, and $\alpha, \alpha' \in [0, 1]$ with $\alpha' < \alpha$,
$\mathcal{N}_\alpha(\mathbf{p}) \preceq \mathcal{N}_{\alpha'}(\mathbf{p})$. -/
theorem majorizedBy_indepNegation_of_lt {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) {α α' : ℝ} (hα' : α' ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hlt : α' < α) :
    TauCeti.MajorizedBy (indepNegation n α bp) (indepNegation n α' bp) :=
  majorizedBy_indepNegation_of_le hn hbp hα' hα hlt.le

/-- **Yager majorization**: for $n \ge 2$, $\mathbf{p} \in \mathcal{P}_n$, and
$\alpha \in [0, 1]$, $\mathcal{N}_\alpha(\mathbf{p}) \preceq \mathcal{N}_Y(\mathbf{p})$. -/
theorem majorizedBy_indepNegation_yagerNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.MajorizedBy (indepNegation n α bp) (yagerNegation n bp) := by
  simpa [indepNegation_zero] using
    majorizedBy_indepNegation_of_le hn hbp ⟨le_rfl, zero_le_one⟩ hα hα.1

end MajorizationOrder

/-! ### 2. Schur-concave minimization, $\phi$-entropies, and Shannon entropy -/

section SchurConcaveMinimization

/-- Every Schur-concave function $\psi$ on `ProbSimplex n` is nondecreasing along
$\alpha \mapsto \mathcal{N}_\alpha(\mathbf{p})$. -/
theorem schurConcave_indepNegation_le_of_le {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) {α α' : ℝ} (hα' : α' ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hle : α' ≤ α) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : TauCeti.IsSchurConcaveOn (ProbSimplex n) ψ) :
    ψ (indepNegation n α' bp) ≤ ψ (indepNegation n α bp) :=
  TauCeti.isSchurConcaveOn_iff.mp hψ (indepNegation_mem_probSimplex hn hα hbp)
    (indepNegation_mem_probSimplex hn hα' hbp)
    (majorizedBy_indepNegation_of_le hn hbp hα' hα hle)

/-- **Yager's negator minimizes every Schur-concave function**: for $n \ge 2$,
$\mathbf{p} \in \mathcal{P}_n$, $\alpha \in [0, 1]$, and any Schur-concave function $\psi$ on
$\mathcal{P}_n$, $\psi(\mathcal{N}_Y(\mathbf{p})) \le \psi(\mathcal{N}_\alpha(\mathbf{p}))$. -/
theorem schurConcave_yagerNegation_le_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : TauCeti.IsSchurConcaveOn (ProbSimplex n) ψ) :
    ψ (yagerNegation n bp) ≤ ψ (indepNegation n α bp) :=
  TauCeti.isSchurConcaveOn_iff.mp hψ (indepNegation_mem_probSimplex hn hα hbp)
    (yagerNegation_mem_probSimplex_aux hn hbp)
    (majorizedBy_indepNegation_yagerNegation hn hbp hα)

/-- **Yager's negator minimizes every Schur-concave function across all $n$-ary negators**
($n \ge 3$): combining `isNegator_iff_exists_indepNegator` with
`schurConcave_yagerNegation_le_indepNegation` yields
$\psi(\mathcal{N}_Y(\mathbf{p})) \le \psi(N(\mathbf{p}))$ for every `IsNegator n N`. -/
theorem schurConcave_yagerNegation_le_of_isNegator {n : ℕ} (hn : 3 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) {N : ℝ → ℝ} (hN : IsNegator n N) {ψ : (Fin n → ℝ) → ℝ}
    (hψ : TauCeti.IsSchurConcaveOn (ProbSimplex n) ψ) :
    ψ (yagerNegation n bp) ≤ ψ (fun i ↦ N (bp i)) := by
  obtain ⟨α, hα, hEq⟩ := (isNegator_iff_exists_indepNegator hn N).mp hN
  have hfun : (fun i ↦ N (bp i)) = indepNegation n α bp :=
    funext fun i ↦ hEq (bp i) (mem_Icc_of_mem_probSimplex hbp i)
  rw [hfun]
  exact schurConcave_yagerNegation_le_indepNegation (by omega) hbp hα hψ

/-- Every concave $\phi$-entropy is nondecreasing along
$\alpha \mapsto \mathcal{N}_\alpha(\mathbf{p})$. -/
theorem phiEntropy_indepNegation_le_of_le {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) {α α' : ℝ} (hα' : α' ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hle : α' ≤ α) {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ) :
    phiEntropy φ (indepNegation n α' bp) ≤ phiEntropy φ (indepNegation n α bp) :=
  schurConcave_indepNegation_le_of_le hn hbp hα' hα hle (isSchurConcaveOn_phiEntropy hφ)

/-- **Yager's negator minimizes every concave $\phi$-entropy** among all independent negators. -/
theorem phiEntropy_yagerNegation_le_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ) :
    phiEntropy φ (yagerNegation n bp) ≤ phiEntropy φ (indepNegation n α bp) :=
  schurConcave_yagerNegation_le_indepNegation hn hbp hα (isSchurConcaveOn_phiEntropy hφ)

/-- For any strictly concave $\phi$ on $[0, 1]$, any non-uniform $\mathbf{p} \in \mathcal{P}_n$,
and $0 \le \alpha' < \alpha \le 1$, $H_\phi(\mathcal{N}_{\alpha'}(\mathbf{p})) <
H_\phi(\mathcal{N}_\alpha(\mathbf{p}))$. -/
theorem phiEntropy_indepNegation_lt_of_lt {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) {α α' : ℝ}
    (hα' : α' ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hlt : α' < α)
    {φ : ℝ → ℝ} (hφ : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ) :
    phiEntropy φ (indepNegation n α' bp) < phiEntropy φ (indepNegation n α bp) :=
  phiEntropy_lt_of_strictConcaveOn hφ (indepNegation_mem_probSimplex hn hα' hbp)
    (majorizedBy_indepNegation_of_lt hn hbp hα' hα hlt)
    (decSort_indepNegation_ne_of_lt hn hbp hne hα.2 hlt)

/-- **Strict minimization of strictly concave $\phi$-entropies by Yager's negator**: for any
non-uniform $\mathbf{p} \in \mathcal{P}_n$ and $\alpha \in (0, 1]$,
$H_\phi(\mathcal{N}_Y(\mathbf{p})) < H_\phi(\mathcal{N}_\alpha(\mathbf{p}))$. -/
theorem phiEntropy_yagerNegation_lt_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα0 : 0 < α) {φ : ℝ → ℝ}
    (hφ : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) φ) :
    phiEntropy φ (yagerNegation n bp) < phiEntropy φ (indepNegation n α bp) := by
  simpa [indepNegation_zero] using
    phiEntropy_indepNegation_lt_of_lt hn hbp hne ⟨le_rfl, zero_le_one⟩ hα hα0 hφ

/-- **Yager's negator minimizes Shannon entropy** among all independent negators:
$H(\mathcal{N}_Y(\mathbf{p})) \le H(\mathcal{N}_\alpha(\mathbf{p}))$ for all $\alpha \in [0, 1]$. -/
theorem shannonEntropyBase2_yagerNegation_le_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    shannonEntropyBase2 (yagerNegation n bp) ≤ shannonEntropyBase2 (indepNegation n α bp) :=
  schurConcave_yagerNegation_le_indepNegation hn hbp hα (isSchurConcaveOn_shannonEntropyBase2 n)

end SchurConcaveMinimization

/-! ### 3. Quantitative Shannon entropy monotonicity via Kullback–Leibler divergence -/

section StrengthenedShannon

/-- Any two independent negations $\mathcal{N}_{\alpha'}(\mathbf{p})$ and
$\mathcal{N}_\alpha(\mathbf{p})$ ($\alpha, \alpha' \in [0, 1]$, $n \ge 2$) are similarly
ordered. -/
theorem similarlyOrdered_indepNegation {n : ℕ} (hn : 2 ≤ n) (bp : Fin n → ℝ) {α α' : ℝ}
    (hα' : α' ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    SimilarlyOrdered (indepNegation n α' bp) (indepNegation n α bp) := by
  intro i j
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hid :
      (indepNegation n α' bp i - indepNegation n α' bp j) *
          (indepNegation n α bp i - indepNegation n α bp j) =
        ((1 - α') * (1 - α) / ((n : ℝ) - 1) ^ 2) * (bp j - bp i) ^ 2 := by
    simp only [indepNegation_apply]
    field_simp [hsub_pos.ne']
    ring
  rw [hid]
  exact mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hα'.2) (sub_nonneg.mpr hα.2))
    (sq_nonneg _)) (sq_nonneg _)

/-- **Quantitative Shannon entropy monotonicity**: for $n \ge 2$, $\mathbf{p} \in \mathcal{P}_n$,
and $0 \le \alpha' \le \alpha \le 1$,
$H(\mathcal{N}_{\alpha'}(\mathbf{p})) +
D(\mathcal{N}_{\alpha'}(\mathbf{p}) \Vert \mathcal{N}_\alpha(\mathbf{p})) \le
H(\mathcal{N}_\alpha(\mathbf{p}))$. -/
theorem shannonEntropyBase2_indepNegation_ge_add_klDivBase2 {n : ℕ} (hn : 2 ≤ n)
    {bp : Fin n → ℝ} (hbp : bp ∈ ProbSimplex n) {α α' : ℝ} (hα' : α' ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hle : α' ≤ α) :
    shannonEntropyBase2 (indepNegation n α' bp) +
        klDivBase2 (indepNegation n α' bp) (indepNegation n α bp) ≤
      shannonEntropyBase2 (indepNegation n α bp) := by
  have h := (shannonEntropyBase2_sub_ge_klDivBase2_of_similarlyOrdered
    (indepNegation_mem_probSimplex hn hα' hbp) (indepNegation_mem_probSimplex hn hα hbp)
    (majorizedBy_indepNegation_of_le hn hbp hα' hα hle)
    (similarlyOrdered_indepNegation hn bp hα' hα)).2
  linarith

/-- For $n \ge 2$, $\mathbf{p} \in \mathcal{P}_n$, and $\alpha \in (0, 1]$, every coordinate of
$\mathcal{N}_\alpha(\mathbf{p})$ is strictly positive. -/
theorem indepNegation_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {bp : Fin n → ℝ} (hbp : bp ∈ ProbSimplex n) (i : Fin n) :
    0 < indepNegation n α bp i := by
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsub_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1 : 0 < α * (1 / (n : ℝ)) := mul_pos hα0 (one_div_pos.mpr hn_pos)
  have h2 : 0 ≤ (1 - α) * ((1 - bp i) / ((n : ℝ) - 1)) :=
    mul_nonneg (sub_nonneg.mpr hα1)
      (div_nonneg (sub_nonneg.mpr (le_one_of_mem_probSimplex hbp i)) hsub_pos.le)
  simpa only [indepNegation_apply] using add_pos_of_pos_of_nonneg h1 h2

private lemma klDivBase2_pos_of_pos_ne {n : ℕ} {p q : Fin n → ℝ} (hp : p ∈ ProbSimplex n)
    (hq : q ∈ ProbSimplex n) (hq_pos : ∀ i : Fin n, 0 < q i) (hne : p ≠ q) :
    0 < klDivBase2 p q := by
  let _ : MeasurableSpace (Fin n) := ⊤
  have _ : MeasurableSingletonClass (Fin n) := ⟨fun _ ↦ trivial⟩
  let P : PMF (Fin n) := pmfOfProbSimplex hp
  let Q : PMF (Fin n) := pmfOfProbSimplex hq
  let μ : Measure (Fin n) := P.toMeasure
  let ν : Measure (Fin n) := Q.toMeasure
  have hν_ne : ∀ i : Fin n, ν {i} ≠ 0 := fun i ↦ by
    rw [show ν {i} = ENNReal.ofReal (q i) by
      simp [ν, Q, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i)]]
    exact (ENNReal.ofReal_pos.mpr (hq_pos i)).ne'
  have hkl_eq : klDiv μ ν = ENNReal.ofReal (InformationTheory.discreteKLDiv p q) := by
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_ne,
      InformationTheory.discreteKLDiv_eq_sum]
    have hμr : ∀ i : Fin n, μ.real {i} = p i := fun i ↦ by
      simp [μ, P, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
        nonneg_of_mem_probSimplex hp i]
    have hνr : ∀ i : Fin n, ν.real {i} = q i := fun i ↦ by
      simp [ν, Q, Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
        nonneg_of_mem_probSimplex hq i]
    simp_rw [hμr, hνr, probReal_univ, add_sub_cancel_right]
  have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv p q :=
    InformationTheory.discreteKLDiv_nonneg (nonneg_of_mem_probSimplex hp)
      (nonneg_of_mem_probSimplex hq) (sum_eq_one_of_mem_probSimplex hp)
      (sum_eq_one_of_mem_probSimplex hq) (fun i hqi ↦ absurd hqi (hq_pos i).ne')
  have hkl_pos : 0 < InformationTheory.discreteKLDiv p q := by
    refine lt_of_le_of_ne hkl_nn fun hzero ↦ hne ?_
    have hkl0 : klDiv μ ν = 0 := by rw [hkl_eq, ← hzero, ENNReal.ofReal_zero]
    have hPQ : P = Q := PMF.toMeasure_inj.mp ((InformationTheory.klDiv_eq_zero_iff).mp hkl0)
    ext i
    rw [← toReal_pmfOfProbSimplex_apply hp i, ← toReal_pmfOfProbSimplex_apply hq i]
    exact congrArg (fun r : PMF (Fin n) ↦ (r i).toReal) hPQ
  rw [klDivBase2_eq_discreteKLDiv_div]
  exact div_pos hkl_pos (Real.log_pos (by norm_num))

/-- For non-uniform $\mathbf{p} \in \mathcal{P}_n$ and $0 \le \alpha' < \alpha \le 1$,
$D(\mathcal{N}_{\alpha'}(\mathbf{p}) \Vert \mathcal{N}_\alpha(\mathbf{p})) > 0$. -/
theorem klDivBase2_indepNegation_pos_of_lt {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) {α α' : ℝ}
    (hα' : α' ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hlt : α' < α) :
    0 < klDivBase2 (indepNegation n α' bp) (indepNegation n α bp) :=
  klDivBase2_pos_of_pos_ne (indepNegation_mem_probSimplex hn hα' hbp)
    (indepNegation_mem_probSimplex hn hα hbp)
    (indepNegation_pos hn (lt_of_le_of_lt hα'.1 hlt) hα.2 hbp)
    (indepNegation_ne_of_lt hn hbp hne hα.2 hlt)

/-- **Strict Shannon entropy monotonicity along independent negators**: for $n \ge 2$,
non-uniform $\mathbf{p} \in \mathcal{P}_n$, and $0 \le \alpha' < \alpha \le 1$,
$H(\mathcal{N}_{\alpha'}(\mathbf{p})) < H(\mathcal{N}_\alpha(\mathbf{p}))$. -/
theorem shannonEntropyBase2_indepNegation_lt {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) {α α' : ℝ}
    (hα' : α' ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hlt : α' < α) :
    shannonEntropyBase2 (indepNegation n α' bp) < shannonEntropyBase2 (indepNegation n α bp) := by
  have hge := shannonEntropyBase2_indepNegation_ge_add_klDivBase2 hn hbp hα' hα hlt.le
  have hpos := klDivBase2_indepNegation_pos_of_lt hn hbp hne hα' hα hlt
  linarith

/-- On $[0, 1]$, $\alpha \mapsto H(\mathcal{N}_\alpha(\mathbf{p}))$ is strictly increasing
whenever $\mathbf{p} \in \mathcal{P}_n$ ($n \ge 2$) is non-uniform. -/
theorem strictMonoOn_shannonEntropyBase2_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) :
    StrictMonoOn (fun α ↦ shannonEntropyBase2 (indepNegation n α bp)) (Set.Icc (0 : ℝ) 1) :=
  fun _ hα' _ hα hlt ↦ shannonEntropyBase2_indepNegation_lt hn hbp hne hα' hα hlt

/-- **Strict Shannon entropy minimization by Yager's negator**: for non-uniform
$\mathbf{p} \in \mathcal{P}_n$ ($n \ge 2$) and $\alpha \in (0, 1]$,
$H(\mathcal{N}_Y(\mathbf{p})) < H(\mathcal{N}_\alpha(\mathbf{p}))$. -/
theorem shannonEntropyBase2_yagerNegation_lt_indepNegation {n : ℕ} (hn : 2 ≤ n) {bp : Fin n → ℝ}
    (hbp : bp ∈ ProbSimplex n) (hne : bp ≠ uniformDist n) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hα0 : 0 < α) :
    shannonEntropyBase2 (yagerNegation n bp) < shannonEntropyBase2 (indepNegation n α bp) := by
  simpa [indepNegation_zero] using
    shannonEntropyBase2_indepNegation_lt hn hbp hne ⟨le_rfl, zero_le_one⟩ hα hα0

end StrengthenedShannon

end Papers.arxiv_2608_00594

end
