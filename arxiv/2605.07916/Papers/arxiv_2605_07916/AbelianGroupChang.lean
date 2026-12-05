module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Carenini, Leonardo Franchi, "A
   strengthening of Chang's lemma", arXiv:2605.07916, https://arxiv.org/abs/2605.07916. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WienerNorm
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.Additive.Dissociation
public import Mathlib.Data.Finset.Density
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import PaperLib.Combinatorics.Additive.AdditiveDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Refined Chang's Lemma for Arbitrary Finite Abelian Groups

This module formalizes Section 4 of Gaia Carenini and Leonardo Franchi, *A strengthening of
Chang's lemma* (`arXiv:2605.07916`), under standard Lean axioms. Over an arbitrary finite
additive abelian group $G$ with Pontryagin dual $\widehat{G} = \mathrm{AddChar}(G, \mathbb{C})$,
linear subspaces and cosets are replaced by additively dissociated character sets, their
$\{-1, 0, 1\}$-spans $\langle \Lambda \rangle$, and Fourier-supported non-negative decompositions
of unity indexed by the sign hypercube $\Sigma_r = \{\pm 1\}^r$.

1. **Dissociated character sets, $\{-1, 0, 1\}$-spans, and the sign hypercube $\Sigma_r$**:
   - Structural properties of `Finset.addSpan` (`zero_mem_addSpan`, `neg_mem_addSpan_iff`),
     preservation of `AddDissociated` upon adjoining a character outside the current span
     (`addDissociated_insert_of_notMem_addSpan`), and one-step span containment
     $\langle \Lambda \rangle + \{0, \xi, -\xi\} \subseteq \langle \Lambda \cup \{\xi\} \rangle$
     (`mem_addSpan_insert_of_mem_add_pm`).
   - The sign hypercube `SigmaCube r := Fin r → ℤˣ` of cardinality $2^r$ (`card_sigmaCube`),
     having a unique empty-tuple inhabitant at $r = 0$ and dyadic coordinate splitting
     `sigmaCubeSuccEquiv : SigmaCube (r + 1) ≃ SigmaCube r × ℤˣ`.
2. **Chang's lemma for finite abelian groups (`chang_finite_abelian`)**:
   - Proved directly on $G$ via the iterative Kullback–Leibler potential
     $\Psi_i = D(\mu_A \| \nu_i)$ with Riesz-product density updates
     $\nu_{i+1}(x) = (1 + \varepsilon d(x))\,\nu_i(x)$ and chord-concavity / binary-KL lower
     bounds $\frac{1 + t}{2}\log(1 + t) + \frac{1 - t}{2}\log(1 - t) \ge t^2 / 2$.
   - Equivalent Fourier-transform formulation `chang_finite_abelian_fourierTransform` bounding
     $\|\widehat{\mathbf{1}_A}(\xi)\| \le \varepsilon \cdot \alpha$ outside
     $\langle \Lambda \rangle$.
3. **Refined Chang's lemma for finite abelian groups (`refined_chang_finite_abelian`)**:
   - Constructs $r \le \frac{2}{\varepsilon^2}\log(1/\alpha)$, a dissociated set
     $\Delta \subseteq \widehat{G}$ of cardinality $r$, and non-negative unit-mean weights
     $g_\sigma \colon G \to [0, \infty)$ ($\sigma \in \Sigma_r$) with
     $\mathrm{supp}\,\widehat{g_\sigma} \subseteq \langle \Delta \rangle$ and pointwise average
     $\mathbb{E}_{\sigma \in \Sigma_r} g_\sigma(x) = 1$, such that every character
     $\eta \notin \langle \Delta \rangle$ satisfies the localized cancellation bound
     $\mathbb{E}_{\sigma \in \Sigma_r} |\mathbb{E}_{x \in A} g_\sigma(x)\,\overline{\eta(x)}|
     \le \varepsilon$.
   - Proved via dyadic weight splitting $g_{\sigma, \pm} = (1 \pm d_\sigma)\,g_\sigma$ and strict
     increase $\Phi_{i+1} - \Phi_i > \varepsilon^2 / 2$ of the relative-entropy potential
     $\Phi_i = D(p_i \| u_i)$ bounded above by $\log(1/\alpha)$.
4. **Recovery of classical Chang's lemma from the refined theorem**:
   - Pointwise decompositions of unity control global character averages by localized ones
     (`norm_expect_le_of_decomposition_of_unity`), yielding `chang_finite_abelian_of_refined`.
5. **Non-degenerate witness on $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$**:
   - Concrete subset $A = \{(0, 0), (2, 0), (0, 3)\}$ of density $1/8$ in the non-cyclic,
     non-prime-exponent group `ZMod 4 × ZMod 6` of order $24$, with $\varepsilon = 1/2$ and an
     explicit nontrivial character correlating with $A$ at magnitude $1 > 1/2$, instantiating both
     `chang_finite_abelian` and `refined_chang_finite_abelian` with non-empty exceptional sets.

## Main declarations

* `Papers.arxiv_2605_07916.zero_mem_addSpan`
* `Papers.arxiv_2605_07916.neg_mem_addSpan_iff`
* `Papers.arxiv_2605_07916.addDissociated_insert_of_notMem_addSpan`
* `Papers.arxiv_2605_07916.mem_addSpan_insert_of_mem_add_pm`
* `Papers.arxiv_2605_07916.SigmaCube`
* `Papers.arxiv_2605_07916.card_sigmaCube`
* `Papers.arxiv_2605_07916.sigmaCubeSuccEquiv`
* `Papers.arxiv_2605_07916.chang_finite_abelian`
* `Papers.arxiv_2605_07916.chang_finite_abelian_fourierTransform`
* `Papers.arxiv_2605_07916.refined_chang_finite_abelian`
* `Papers.arxiv_2605_07916.norm_expect_le_of_decomposition_of_unity`
* `Papers.arxiv_2605_07916.chang_finite_abelian_of_refined`
* `Papers.arxiv_2605_07916.WitnessGroup`
* `Papers.arxiv_2605_07916.witnessSet`
* `Papers.arxiv_2605_07916.witnessChar`
* `Papers.arxiv_2605_07916.witness_chang_finite_abelian`
* `Papers.arxiv_2605_07916.witness_refined_chang_finite_abelian`

## Source correspondence

From `main.tex`, Section 4 (*Strengthened Chang's lemma for finite
abelian groups*):

* Dissociation and $\{-1, 0, 1\}$-spans (lines 805–825):
  `zero_mem_addSpan`, `neg_mem_addSpan_iff`, `addDissociated_insert_of_notMem_addSpan`,
  `mem_addSpan_insert_of_mem_add_pm`.
* `\label{Chang-general}` and `\label{eqchang-general}` (Theorem 4.1, lines 837–1022):
  `chang_finite_abelian`, `chang_finite_abelian_fourierTransform`.
* Sign hypercube $\Sigma_r = \{\pm 1\}^r$ (lines 1056–1060):
  `SigmaCube`, `card_sigmaCube`, `sigmaCubeSuccEquiv`.
* `\label{thm:refined-chang-general}` (Theorem 4.2, lines 1062–1274):
  `refined_chang_finite_abelian`.
* Recovery of Theorem 4.1 from Theorem 4.2 (lines 1275–1293):
  `norm_expect_le_of_decomposition_of_unity`, `chang_finite_abelian_of_refined`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2605_07916

/-! ### 1. Dissociated Sets, `{-1, 0, 1}`-Spans, and the Sign Hypercube -/

section AddSpanAPI

variable {H : Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]

/-- The zero element belongs to the `{-1, 0, 1}`-span `Λ.addSpan` of any finite subset `Λ`. -/
theorem zero_mem_addSpan (Λ : Finset H) : (0 : H) ∈ Λ.addSpan :=
  Finset.mem_addSpan.mpr ⟨fun _ ↦ 0, fun _ ↦ Or.inr (Or.inl rfl), by simp⟩

private theorem neg_mem_addSpan {Λ : Finset H} {η : H} (hη : η ∈ Λ.addSpan) :
    -η ∈ Λ.addSpan := by
  obtain ⟨ε, hε, rfl⟩ := Finset.mem_addSpan.mp hη
  refine Finset.mem_addSpan.mpr ⟨fun a ↦ -ε a, fun a ↦ ?_, ?_⟩
  · rcases hε a with h | h | h <;> simp [h]
  · simp [neg_smul, Finset.sum_neg_distrib]

/-- Membership in `Λ.addSpan` is invariant under negation. -/
theorem neg_mem_addSpan_iff {Λ : Finset H} {η : H} :
    -η ∈ Λ.addSpan ↔ η ∈ Λ.addSpan :=
  ⟨fun h ↦ neg_neg η ▸ neg_mem_addSpan h, neg_mem_addSpan⟩

/-- The `{-1, 0, 1}`-span of the empty finset is `{0}`. -/
theorem empty_addSpan : (∅ : Finset H).addSpan = {0} := by
  ext x
  simp only [Finset.mem_addSpan, Finset.sum_empty, Finset.mem_singleton]
  exact ⟨fun ⟨_, _, hx⟩ ↦ hx.symm, fun hx ↦ ⟨fun _ ↦ 0, fun _ ↦ Or.inr (Or.inl rfl), hx.symm⟩⟩

/-- Adjoining an element `ξ` outside the `{-1, 0, 1}`-span `Λ.addSpan` of an additively
dissociated finset `Λ` yields a strictly larger additively dissociated finset `insert ξ Λ`. -/
theorem addDissociated_insert_of_notMem_addSpan {Λ : Finset H} {ξ : H}
    (hΛ : AddDissociated (Λ : Set H)) (hξ : ξ ∉ Λ.addSpan) :
    ξ ∉ Λ ∧ AddDissociated ((insert ξ Λ : Finset H) : Set H) := by
  have hξΛ : ξ ∉ Λ := fun hmem ↦ hξ (Finset.subset_addSpan hmem)
  refine ⟨hξΛ, addDissociated_iff_forall_coeff.mpr ?_⟩
  intro μ hμ hsum
  rw [Finset.sum_insert hξΛ] at hsum
  have hμξ_cases : μ ξ = -1 ∨ μ ξ = 0 ∨ μ ξ = 1 := hμ ξ (Finset.mem_insert_self ξ Λ)
  have hμξ : μ ξ = 0 := by
    rcases hμξ_cases with hneg | hzero | hpos
    · exfalso
      apply hξ
      rw [hneg, neg_one_smul, neg_add_eq_zero] at hsum
      refine Finset.mem_addSpan.mpr ⟨fun a ↦ if a ∈ Λ then μ a else 0, fun a ↦ ?_, ?_⟩
      · by_cases ha : a ∈ Λ
        · simpa [ha] using hμ a (Finset.mem_insert_of_mem ha)
        · simp [ha]
      · rw [hsum]
        exact Finset.sum_congr rfl fun a ha ↦ by simp [ha]
    · exact hzero
    · exfalso
      apply hξ
      rw [hpos, one_smul, add_eq_zero_iff_eq_neg] at hsum
      refine Finset.mem_addSpan.mpr ⟨fun a ↦ if a ∈ Λ then -μ a else 0, fun a ↦ ?_, ?_⟩
      · by_cases ha : a ∈ Λ
        · rcases hμ a (Finset.mem_insert_of_mem ha) with h | h | h <;> simp [ha, h]
        · simp [ha]
      · rw [hsum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a ha ↦ by simp [ha, neg_smul]
  rw [hμξ, zero_smul, zero_add] at hsum
  have hΛ_zero := addDissociated_iff_forall_coeff.mp hΛ μ
    (fun x hx ↦ hμ x (Finset.mem_insert_of_mem hx)) hsum
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hxΛ
  · exact hμξ
  · exact hΛ_zero x hxΛ

/-- One-step span containment: if `χ ∈ Λ.addSpan`, `s ∈ {-1, 0, 1}`, and `ξ ∉ Λ`, then
`χ + s • ξ ∈ (insert ξ Λ).addSpan`. -/
theorem mem_addSpan_insert_of_mem_add_pm {Λ : Finset H} {χ ξ : H} {s : ℤ}
    (hχ : χ ∈ Λ.addSpan) (hs : s ∈ ({-1, 0, 1} : Finset ℤ)) (hξ : ξ ∉ Λ) :
    χ + s • ξ ∈ (insert ξ Λ).addSpan := by
  obtain ⟨ε, hε, rfl⟩ := Finset.mem_addSpan.mp hχ
  have hs_cases : s = -1 ∨ s = 0 ∨ s = 1 := by simpa using hs
  refine Finset.mem_addSpan.mpr ⟨Function.update ε ξ s, fun a ↦ ?_, ?_⟩
  · by_cases ha : a = ξ
    · subst ha
      simpa using hs_cases
    · simpa [ha] using hε a
  · rw [Finset.sum_insert hξ, Function.update_self, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hne : a ≠ ξ := fun h ↦ hξ (h ▸ ha)
    simp [hne]

end AddSpanAPI

section SigmaCubeAPI

/-- The sign hypercube $\Sigma_r = \{\pm 1\}^r$, modeled as functions `Fin r → ℤˣ`. At `r = 0`,
`SigmaCube 0` has the unique empty-tuple inhabitant `Fin.elim0`. -/
abbrev SigmaCube (r : ℕ) : Type := Fin r → ℤˣ

/-- The sign hypercube `SigmaCube r` has cardinality `2 ^ r`. -/
theorem card_sigmaCube (r : ℕ) : Fintype.card (SigmaCube r) = 2 ^ r := by
  simp [SigmaCube]

/-- Coordinate splitting equivalence identifying `SigmaCube (r + 1)` with `SigmaCube r × ℤˣ` via
initial prefix `Fin.init` and last coordinate `Fin.last r`. -/
def sigmaCubeSuccEquiv (r : ℕ) : SigmaCube (r + 1) ≃ SigmaCube r × ℤˣ :=
  (Fin.snocEquiv fun _ : Fin (r + 1) ↦ ℤˣ).symm.trans (Equiv.prodComm _ _)

@[simp]
theorem sigmaCubeSuccEquiv_apply (r : ℕ) (τ : SigmaCube (r + 1)) :
    sigmaCubeSuccEquiv r τ = (Fin.init τ, τ (Fin.last r)) := by
  rfl

@[simp]
theorem sigmaCubeSuccEquiv_symm_apply (r : ℕ) (p : SigmaCube r × ℤˣ) :
    (sigmaCubeSuccEquiv r).symm p = Fin.snoc p.1 p.2 := by
  rfl

private theorem sum_units_int {M : Type*} [AddCommMonoid M] (f : ℤˣ → M) :
    (∑ u : ℤˣ, f u) = f 1 + f (-1) := by
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rw [UnitsInt.univ, Finset.sum_pair hne]

private theorem sum_sigmaCube_succ {M : Type*} [AddCommMonoid M] (r : ℕ)
    (f : SigmaCube (r + 1) → M) :
    (∑ τ : SigmaCube (r + 1), f τ) =
      ∑ σ : SigmaCube r, (f (Fin.snoc σ 1) + f (Fin.snoc σ (-1))) := by
  rw [← (sigmaCubeSuccEquiv r).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [sum_units_int]
  rfl

private theorem expect_sigmaCube_succ (r : ℕ) (f : SigmaCube (r + 1) → ℝ) :
    (𝔼 τ : SigmaCube (r + 1), f τ) =
      𝔼 σ : SigmaCube r, (f (Fin.snoc σ 1) + f (Fin.snoc σ (-1))) / 2 := by
  simp only [Fintype.expect_eq_sum_div_card, card_sigmaCube, sum_sigmaCube_succ, pow_succ,
    Nat.cast_mul, Nat.cast_ofNat, ← Finset.sum_div]
  rw [div_mul_eq_div_div_swap]

end SigmaCubeAPI

/-! ### 2. Analytic KL-Divergence, Chord-Concavity, and Phase-Modulation Helpers -/

section RealKLHelpers

/-- The symmetric binary KL function
$h(t) = \frac{1 + t}{2}\log(1 + t) + \frac{1 - t}{2}\log(1 - t)$, expressed on all of $\mathbb{R}$
so that $h(\pm 1) = \log 2$ via `0 * Real.log 0 = 0`. -/
private noncomputable def symmBinKL (t : ℝ) : ℝ :=
  ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / 2

private theorem symmBinKL_zero : symmBinKL 0 = 0 := by
  simp [symmBinKL]

private theorem symmBinKL_eq_klFun_avg (t : ℝ) :
    symmBinKL t = (InformationTheory.klFun (1 + t) + InformationTheory.klFun (1 - t)) / 2 := by
  simp only [symmBinKL, InformationTheory.klFun_apply]
  ring

/-- Lower bound $\frac{1}{2}(\log(1 + t) - \log(1 - t)) \ge t$ for $t \in [0, 1)$, corresponding
to $h'(t) \ge t$. -/
private theorem half_log_add_sub_log_sub_ge {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    t ≤ (Real.log (1 + t) - Real.log (1 - t)) / 2 := by
  let g : ℝ → ℝ := fun s ↦ (Real.log (1 + s) - Real.log (1 - s)) / 2 - s
  have hcont : ContinuousOn g (Set.Icc 0 t) := by
    intro s hs
    have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
    have hs2 : 1 - s ≠ 0 := by linarith [hs.2]
    refine ContinuousAt.continuousWithinAt ?_
    fun_prop (disch := assumption)
  have hmono : MonotoneOn g (Set.Icc 0 t) := by
    have hd : ∀ s ∈ Set.Ioo 0 t,
        DifferentiableAt ℝ g s ∧
          deriv g s = (1 / (1 + s) - (0 - 1) / (1 - s)) / 2 - 1 := by
      intro s hs
      have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
      have hs2 : 1 - s ≠ 0 := by linarith [hs.2]
      have hadd := (hasDerivAt_id' s).const_add (1 : ℝ)
      have hsub := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
      have hg' := (((hadd.log hs1).fun_sub (hsub.log hs2)).div_const 2).fun_sub (hasDerivAt_id' s)
      exact ⟨hg'.differentiableAt, hg'.deriv⟩
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hd s hs).1.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hd s hs).2]
      have hpos1 : 0 < 1 + s := by linarith [hs.1]
      have hpos2 : 0 < 1 - s := by linarith [hs.2, ht1]
      have heq : (1 / (1 + s) - (0 - 1) / (1 - s)) / 2 - 1 = s ^ 2 / ((1 + s) * (1 - s)) := by
        field_simp
        ring
      rw [heq]
      positivity
  have h0 : g 0 ≤ g t := hmono (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0) ht0
  have hg0 : g 0 = 0 := by simp [g]
  linarith [show g t = (Real.log (1 + t) - Real.log (1 - t)) / 2 - t from rfl]

/-- Quadratic Pinsker-type lower bound $h(t) \ge t^2 / 2$ for all $t \in [0, 1]$ (including the
boundary point $t = 1$ by continuity of $x \mapsto x \log x$ at $0$). -/
private theorem sq_div_two_le_symmBinKL {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 / 2 ≤ symmBinKL t := by
  let f : ℝ → ℝ := fun s ↦ symmBinKL s - s ^ 2 / 2
  have hcont : Continuous f := by
    have hmul : Continuous fun x : ℝ ↦ x * Real.log x := Real.continuous_mul_log
    have h1 : Continuous fun s : ℝ ↦ (1 + s) * Real.log (1 + s) :=
      hmul.comp (continuous_const.add continuous_id)
    have h2 : Continuous fun s : ℝ ↦ (1 - s) * Real.log (1 - s) :=
      hmul.comp (continuous_const.sub continuous_id)
    exact ((h1.add h2).div_const 2).sub ((continuous_id.pow 2).div_const 2)
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    have hd : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        DifferentiableAt ℝ f s ∧
          deriv f s =
            (((1 * Real.log (1 + s) + (1 + s) * (1 / (1 + s))) +
              ((0 - 1) * Real.log (1 - s) + (1 - s) * ((0 - 1) / (1 - s)))) / 2 -
              2 * s ^ (2 - 1) * 1 / 2) := by
      intro s hs
      have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
      have hs2 : 1 - s ≠ 0 := by linarith [hs.2]
      have hadd := (hasDerivAt_id' s).const_add (1 : ℝ)
      have hsub := (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
      have hd1 := hadd.fun_mul (hadd.log hs1)
      have hd2 := hsub.fun_mul (hsub.log hs2)
      have hd3 := ((hasDerivAt_id' s).pow 2).div_const 2
      have hf' := ((hd1.fun_add hd2).div_const 2).fun_sub hd3
      exact ⟨hf'.differentiableAt, hf'.deriv⟩
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont.continuousOn ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hd s hs).1.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hd s hs).2]
      have hs1 : 1 + s ≠ 0 := by linarith [hs.1]
      have hs2 : 1 - s ≠ 0 := by linarith [hs.2]
      have hsimp : (((1 * Real.log (1 + s) + (1 + s) * (1 / (1 + s))) +
          ((0 - 1) * Real.log (1 - s) + (1 - s) * ((0 - 1) / (1 - s)))) / 2 -
          2 * s ^ (2 - 1) * 1 / 2) =
          (Real.log (1 + s) - Real.log (1 - s)) / 2 - s := by
        field_simp [hs1, hs2]
        ring
      rw [hsimp]
      linarith [half_log_add_sub_log_sub_ge (le_of_lt hs.1) hs.2]
  have h0 : f 0 ≤ f t := hmono ⟨le_rfl, zero_le_one⟩ ⟨ht0, ht1⟩ ht0
  have hf0 : f 0 = 0 := by simp [f, symmBinKL_zero]
  linarith [show f t = symmBinKL t - t ^ 2 / 2 from rfl]

/-- Chord-concavity lower bound on $[-1, 1]$: for $\varepsilon \in (0, 1)$ and $t \in [-1, 1]$,
$\log(1 + \varepsilon t) \ge \frac{1 + t}{2}\log(1 + \varepsilon) +
\frac{1 - t}{2}\log(1 - \varepsilon)$. -/
private theorem chord_le_log_one_add_mul {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht_lo : -1 ≤ t) (ht_hi : t ≤ 1) :
    (1 + t) / 2 * Real.log (1 + ε) + (1 - t) / 2 * Real.log (1 - ε) ≤
      Real.log (1 + ε * t) := by
  have hx : (1 + ε : ℝ) ∈ Set.Ioi (0 : ℝ) := by simp; linarith
  have hy : (1 - ε : ℝ) ∈ Set.Ioi (0 : ℝ) := by simp; linarith
  have ha : 0 ≤ (1 + t) / 2 := by linarith
  have hb : 0 ≤ (1 - t) / 2 := by linarith
  have hab : (1 + t) / 2 + (1 - t) / 2 = 1 := by ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hconc
  have hcomb : (1 + t) / 2 * (1 + ε) + (1 - t) / 2 * (1 - ε) = 1 + ε * t := by ring
  rwa [hcomb] at hconc

/-- Phase alignment factor $\theta(z) \in \mathbb{C}$ of unit modulus satisfying
$\mathrm{Re}(\theta(z) z) = \|z\|$. -/
private noncomputable def alignPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else star z / (‖z‖ : ℂ)

private theorem norm_alignPhase (z : ℂ) : ‖alignPhase z‖ = 1 := by
  unfold alignPhase
  split_ifs with hz
  · simp
  · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hnorm]

private theorem re_alignPhase_mul (z : ℂ) : (alignPhase z * z).re = ‖z‖ := by
  unfold alignPhase
  split_ifs with hz
  · simp [hz]
  · have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hconj : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hval : star z / (‖z‖ : ℂ) * z = (‖z‖ : ℂ) := by
      rw [div_mul_eq_mul_div, hconj, sq, Complex.ofReal_mul, mul_div_cancel_right₀ _ hnorm]
    rw [hval, Complex.ofReal_re]

end RealKLHelpers

section DensityHelpers

variable {α : Type*} [Fintype α]

private theorem dens_pos_real {A : Finset α} (hA : A.Nonempty) : 0 < (A.dens : ℝ) := by
  exact_mod_cast hA.dens_pos

private theorem dens_le_one_real (A : Finset α) : (A.dens : ℝ) ≤ 1 := by
  exact_mod_cast Finset.dens_le_one (s := A)

private theorem log_one_div_dens_nonneg {A : Finset α} (hA : A.Nonempty) :
    0 ≤ Real.log (1 / (A.dens : ℝ)) := by
  apply Real.log_nonneg
  rw [one_le_div (dens_pos_real hA)]
  exact dens_le_one_real A

end DensityHelpers

section FiniteGroupPhaseModulation

variable {G : Type*} [AddCommGroup G]

/-- Real cosine-type test function $d_{\theta, \xi}(x) = \mathrm{Re}(\theta\,\overline{\xi(x)})$
associated to a unit-modulus phase $\theta \in \mathbb{C}$ and character $\xi \in \widehat{G}$. -/
private noncomputable def charCosMod (θ : ℂ) (ξ : AddChar G ℂ) (x : G) : ℝ :=
  (θ * star (ξ x)).re

private theorem expect_mul_charCosMod_alignPhase (A : Finset G) (g : G → ℝ) (ξ : AddChar G ℂ) :
    (𝔼 x ∈ A, g x * charCosMod (alignPhase (𝔼 x ∈ A, (g x : ℂ) * star (ξ x))) ξ x) =
      ‖𝔼 x ∈ A, (g x : ℂ) * star (ξ x)‖ := by
  set z : ℂ := 𝔼 x ∈ A, (g x : ℂ) * star (ξ x)
  have hterm : ∀ x : G, g x * charCosMod (alignPhase z) ξ x =
      (alignPhase z * ((g x : ℂ) * star (ξ x))).re := by
    intro x
    simp [charCosMod, Complex.mul_re]
    ring
  simp_rw [hterm]
  have hexp : (𝔼 x ∈ A, (alignPhase z * ((g x : ℂ) * star (ξ x))).re) =
      (alignPhase z * z).re := by
    set S : ℂ := alignPhase z * ∑ x ∈ A, (g x : ℂ) * star (ξ x)
    have hS : ∑ x ∈ A, alignPhase z * ((g x : ℂ) * star (ξ x)) = S :=
      (Finset.mul_sum A _ _).symm
    have hz : alignPhase z * z = S / (#A : ℂ) := by
      simp only [S, z, Finset.expect_eq_sum_div_card, mul_div_assoc]
    have hdiv_re : (S / (#A : ℂ)).re = S.re / (#A : ℝ) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      have hinv : ((#A : ℂ)⁻¹) = (((#A : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hinv]
      simp [Complex.mul_re]
    rw [Finset.expect_eq_sum_div_card, ← Complex.re_sum, hS, hz, hdiv_re]
  rw [hexp, re_alignPhase_mul]

section WithFinite

variable [Finite G]

private theorem star_addChar_apply (ξ : AddChar G ℂ) (x : G) :
    star (ξ x) = ξ (-x) := by
  rw [AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def]

private theorem abs_charCosMod_le_one {θ : ℂ} (hθ : ‖θ‖ = 1) (ξ : AddChar G ℂ) (x : G) :
    |charCosMod θ ξ x| ≤ 1 := by
  calc
    |charCosMod θ ξ x| ≤ ‖θ * star (ξ x)‖ := Complex.abs_re_le_norm _
    _ = ‖θ‖ * ‖ξ x‖ := by rw [norm_mul, norm_star]
    _ = 1 := by rw [hθ, ξ.norm_apply, mul_one]

private theorem abs_charCosMod_alignPhase_le_one (z : ℂ) (ξ : AddChar G ℂ) (x : G) :
    |charCosMod (alignPhase z) ξ x| ≤ 1 :=
  abs_charCosMod_le_one (norm_alignPhase z) ξ x

private theorem charCosMod_coe_complex (θ : ℂ) (ξ : AddChar G ℂ) (x : G) :
    (charCosMod θ ξ x : ℂ) = (θ / 2) * (-ξ) x + (star θ / 2) * ξ x := by
  have hre : ∀ w : ℂ, (w.re : ℂ) = (w + star w) / 2 := fun w ↦ by
    apply Complex.ext
    · simp
    · simp
  rw [charCosMod, hre, star_mul', star_star, star_addChar_apply, ← AddChar.neg_apply]
  ring

private theorem norm_expect_mul_star_char_le {A : Finset G} {h : G → ℝ}
    (hh : ∀ x : G, 0 ≤ h x) (η : AddChar G ℂ) :
    ‖𝔼 x ∈ A, (h x : ℂ) * star (η x)‖ ≤ 𝔼 x ∈ A, h x := by
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  calc
    ‖∑ x ∈ A, (h x : ℂ) * star (η x)‖
      ≤ ∑ x ∈ A, ‖(h x : ℂ) * star (η x)‖ := norm_sum_le _ _
    _ = ∑ x ∈ A, h x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [norm_mul, norm_star, η.norm_apply, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (hh x)]

end WithFinite

section WithFintype

variable [Fintype G]

/-- Orthogonality of $d_{\theta, \xi}$ against any real function $f \colon G \to \mathbb{R}$ whose
Fourier support avoids $\xi$: $\mathbb{E}_{x \in G}[f(x)\,d_{\theta, \xi}(x)] = 0$. -/
private theorem expect_mul_charCosMod_eq_zero {f : G → ℝ} {θ : ℂ} {ξ : AddChar G ℂ}
    (hf : AddChar.fourierTransform (fun x ↦ (f x : ℂ)) ξ = 0) :
    (𝔼 x : G, f x * charCosMod θ ξ x) = 0 := by
  have hterm : ∀ x : G, f x * charCosMod θ ξ x = (θ * ((f x : ℂ) * ξ (-x))).re := by
    intro x
    rw [charCosMod, star_addChar_apply]
    simp [Complex.mul_re]
    ring
  simp_rw [hterm]
  rw [Fintype.expect_eq_sum_div_card, ← Complex.re_sum]
  have hft : (∑ x : G, θ * ((f x : ℂ) * ξ (-x))) =
      (Fintype.card G : ℂ) * (θ * AddChar.fourierTransform (fun x ↦ (f x : ℂ)) ξ) := by
    rw [← Finset.mul_sum, AddChar.fourierTransform_apply, Fintype.expect_eq_sum_div_card]
    have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hG]
  rw [hft, hf, mul_zero, mul_zero, Complex.zero_re, zero_div]

private theorem fourierTransform_char_mul (ψ : AddChar G ℂ) (F : G → ℂ) (χ : AddChar G ℂ) :
    AddChar.fourierTransform (fun x ↦ ψ x * F x) χ = AddChar.fourierTransform F (χ - ψ) := by
  rw [AddChar.fourierTransform_apply, AddChar.fourierTransform_apply]
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  rw [AddChar.sub_apply, neg_neg]
  ring

/-- Modulating a real function $f$ whose Fourier transform is supported in $\langle \Lambda \rangle$
by $1 + c \cdot d_{\theta, \xi}$ keeps its Fourier support inside
$\langle \Lambda \cup \{\xi\} \rangle$. -/
private theorem support_fourierTransform_one_add_mul_charCosMod_subset
    [DecidableEq (AddChar G ℂ)] {Λ : Finset (AddChar G ℂ)} {ξ : AddChar G ℂ} (hξ : ξ ∉ Λ)
    {f : G → ℝ}
    (hf : Function.support (AddChar.fourierTransform (fun x ↦ (f x : ℂ))) ⊆
      (Λ.addSpan : Set (AddChar G ℂ)))
    (θ : ℂ) (c : ℝ) :
    Function.support
        (AddChar.fourierTransform (fun x ↦ (((1 + c * charCosMod θ ξ x) * f x : ℝ) : ℂ))) ⊆
      ((insert ξ Λ).addSpan : Set (AddChar G ℂ)) := by
  intro χ hχ
  rw [Function.mem_support] at hχ
  by_contra hnot
  apply hχ
  let F : G → ℂ := fun x ↦ (f x : ℂ)
  have hfun : (fun x ↦ (((1 + c * charCosMod θ ξ x) * f x : ℝ) : ℂ)) =
      F + ((c : ℂ) * (θ / 2)) • (fun x ↦ (-ξ) x * F x) +
        ((c : ℂ) * (star θ / 2)) • (fun x ↦ ξ x * F x) := by
    ext x
    simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_one, charCosMod_coe_complex]
    ring
  rw [hfun, AddChar.fourierTransform_add, AddChar.fourierTransform_add,
    AddChar.fourierTransform_smul, AddChar.fourierTransform_smul, Pi.add_apply, Pi.add_apply,
    Pi.smul_apply, Pi.smul_apply, fourierTransform_char_mul, fourierTransform_char_mul]
  have hvanish : ∀ ψ : AddChar G ℂ, ψ ∉ Λ.addSpan → AddChar.fourierTransform F ψ = 0 := by
    intro ψ hψ
    by_contra hne
    exact hψ (hf hne)
  have h0 : χ ∉ Λ.addSpan := fun hmem ↦ hnot (by
    simpa using mem_addSpan_insert_of_mem_add_pm hmem (by simp : (0 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ))
      hξ)
  have h1 : χ - -ξ ∉ Λ.addSpan := fun hmem ↦ hnot (by
    have hmem' := mem_addSpan_insert_of_mem_add_pm hmem
      (by simp : (-1 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ)) hξ
    have heq : χ - -ξ + (-1 : ℤ) • ξ = χ := by abel
    rwa [heq] at hmem')
  have h2 : χ - ξ ∉ Λ.addSpan := fun hmem ↦ hnot (by
    have hmem' := mem_addSpan_insert_of_mem_add_pm hmem
      (by simp : (1 : ℤ) ∈ ({-1, 0, 1} : Finset ℤ)) hξ
    have heq : χ - ξ + (1 : ℤ) • ξ = χ := by abel
    rwa [heq] at hmem')
  rw [hvanish χ h0, hvanish (χ - -ξ) h1, hvanish (χ - ξ) h2]
  simp

end WithFintype

end FiniteGroupPhaseModulation

/-! ### 3. Chang's Lemma for Finite Abelian Groups (KL-Divergence Potential Proof) -/

section ClassicalChang

/-- Discrete Kullback–Leibler potential $\Psi(f) = D(\mu_A \| f \mu_G) =
\mathbb{E}_{x \in A}[\log(1 / (\alpha f(x)))]$ for a positive density $f \colon α \to (0, \infty)$
with respect to $\mu_α$. -/
private noncomputable def klPotential {α : Type*} [Fintype α] (A : Finset α) (f : α → ℝ) : ℝ :=
  𝔼 x ∈ A, Real.log (1 / ((A.dens : ℝ) * f x))

private theorem klPotential_const_one {α : Type*} [Fintype α] {A : Finset α} (hA : A.Nonempty) :
    klPotential A (fun _ : α ↦ 1) = Real.log (1 / (A.dens : ℝ)) := by
  unfold klPotential
  simp [Finset.expect_const hA]

section GroupClassicalChang

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Gibbs' inequality $\Psi(f) = D(\mu_A \| f \mu_G) \ge 0$ for any positive density $f$ on $G$
with global expectation $\mathbb{E}_{x \in G} f(x) = 1$. -/
private theorem klPotential_nonneg {A : Finset G} (hA : A.Nonempty) {f : G → ℝ}
    (hf_pos : ∀ x : G, 0 < f x) (hf_mean : (𝔼 x : G, f x) = 1) :
    0 ≤ klPotential A f := by
  have hα : 0 < (A.dens : ℝ) := dens_pos_real hA
  have hcardA : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ x ∈ A, 1 - (A.dens : ℝ) * f x ≤ Real.log (1 / ((A.dens : ℝ) * f x)) := by
    intro x _hx
    have hprod : 0 < (A.dens : ℝ) * f x := mul_pos hα (hf_pos x)
    have hlog := Real.log_le_sub_one_of_pos hprod
    have hinv : Real.log (1 / ((A.dens : ℝ) * f x)) = -Real.log ((A.dens : ℝ) * f x) := by
      rw [one_div, Real.log_inv]
    linarith
  have hsum_le : (#A : ℝ) - (A.dens : ℝ) * ∑ x ∈ A, f x ≤
      ∑ x ∈ A, Real.log (1 / ((A.dens : ℝ) * f x)) := by
    calc
      (#A : ℝ) - (A.dens : ℝ) * ∑ x ∈ A, f x
        = ∑ x ∈ A, (1 - (A.dens : ℝ) * f x) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
      _ ≤ ∑ x ∈ A, Real.log (1 / ((A.dens : ℝ) * f x)) := Finset.sum_le_sum hpt
  have hsumA_le_G : ∑ x ∈ A, f x ≤ (Fintype.card G : ℝ) := by
    have hsub : ∑ x ∈ A, f x ≤ ∑ x : G, f x :=
      Finset.sum_le_univ_sum_of_nonneg fun x ↦ le_of_lt (hf_pos x)
    have hsumG : ∑ x : G, f x = (Fintype.card G : ℝ) := by
      have hm := hf_mean
      rw [Fintype.expect_eq_sum_div_card, div_eq_one_iff_eq hG.ne'] at hm
      exact hm
    linarith
  have hdens_mul : (A.dens : ℝ) * ∑ x ∈ A, f x ≤ (#A : ℝ) := by
    calc
      (A.dens : ℝ) * ∑ x ∈ A, f x
        ≤ (A.dens : ℝ) * (Fintype.card G : ℝ) :=
          mul_le_mul_of_nonneg_left hsumA_le_G (le_of_lt hα)
      _ = (#A : ℝ) := Finset.nnratCast_dens_mul_natCast_card A
  rw [klPotential, Finset.expect_eq_sum_div_card]
  exact div_nonneg (by linarith) (le_of_lt hcardA)

private theorem klPotential_step_le {A : Finset G} (hA : A.Nonempty) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {f : G → ℝ} (hf_pos : ∀ x : G, 0 < f x)
    {ξ : AddChar G ℂ} (hcorr : ε < ‖𝔼 x ∈ A, star (ξ x)‖) :
    let θ := alignPhase (𝔼 x ∈ A, star (ξ x))
    let d := charCosMod θ ξ
    klPotential A (fun x ↦ (1 + ε * d x) * f x) ≤ klPotential A f - ε ^ 2 / 2 := by
  intro θ d
  have hθ : ‖θ‖ = 1 := norm_alignPhase _
  have hα : 0 < (A.dens : ℝ) := dens_pos_real hA
  have hcardA : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hd_pos : ∀ x : G, 0 < 1 + ε * d x := by
    intro x
    have habs : |d x| ≤ 1 := abs_charCosMod_le_one hθ ξ x
    have hlo : -1 ≤ d x := (abs_le.mp habs).1
    nlinarith
  have hsplit : klPotential A (fun x ↦ (1 + ε * d x) * f x) =
      klPotential A f - 𝔼 x ∈ A, Real.log (1 + ε * d x) := by
    simp only [klPotential, ← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    have h1 : 0 < (A.dens : ℝ) * f x := mul_pos hα (hf_pos x)
    have h2 : 0 < 1 + ε * d x := hd_pos x
    rw [one_div, one_div, Real.log_inv, Real.log_inv,
      show (A.dens : ℝ) * ((1 + ε * d x) * f x) = ((A.dens : ℝ) * f x) * (1 + ε * d x) by ring,
      Real.log_mul h1.ne' h2.ne']
    ring
  rw [hsplit]
  suffices hlow : ε ^ 2 / 2 ≤ 𝔼 x ∈ A, Real.log (1 + ε * d x) by linarith
  have hchord_pt : ∀ x ∈ A,
      (1 + d x) / 2 * Real.log (1 + ε) + (1 - d x) / 2 * Real.log (1 - ε) ≤
        Real.log (1 + ε * d x) := by
    intro x _hx
    have habs := abs_le.mp (abs_charCosMod_le_one hθ ξ x)
    exact chord_le_log_one_add_mul hε0 hε1 habs.1 habs.2
  have hexp_d : (𝔼 x ∈ A, d x) = ‖𝔼 x ∈ A, star (ξ x)‖ := by
    simpa [θ, d] using expect_mul_charCosMod_alignPhase A (fun _ ↦ 1) ξ
  set m : ℝ := 𝔼 x ∈ A, d x
  have hm_gt : ε < m := hexp_d ▸ hcorr
  have hexp_chord :
      (1 + m) / 2 * Real.log (1 + ε) + (1 - m) / 2 * Real.log (1 - ε) ≤
        𝔼 x ∈ A, Real.log (1 + ε * d x) := by
    rw [Finset.expect_eq_sum_div_card]
    have hsum := Finset.sum_le_sum hchord_pt
    have hlhs : (∑ x ∈ A, ((1 + d x) / 2 * Real.log (1 + ε) +
        (1 - d x) / 2 * Real.log (1 - ε))) / (#A : ℝ) =
        (1 + m) / 2 * Real.log (1 + ε) + (1 - m) / 2 * Real.log (1 - ε) := by
      have hm_def : m = (∑ x ∈ A, d x) / (#A : ℝ) := Finset.expect_eq_sum_div_card A d
      have hlin : ∑ x ∈ A, ((1 + d x) / 2 * Real.log (1 + ε) +
          (1 - d x) / 2 * Real.log (1 - ε)) =
          (#A : ℝ) * ((Real.log (1 + ε) + Real.log (1 - ε)) / 2) +
            (∑ x ∈ A, d x) * ((Real.log (1 + ε) - Real.log (1 - ε)) / 2) := by
        calc
          ∑ x ∈ A, ((1 + d x) / 2 * Real.log (1 + ε) + (1 - d x) / 2 * Real.log (1 - ε))
            = ∑ x ∈ A, (((Real.log (1 + ε) + Real.log (1 - ε)) / 2) +
                d x * ((Real.log (1 + ε) - Real.log (1 - ε)) / 2)) :=
              Finset.sum_congr rfl fun x _ ↦ by ring
          _ = (#A : ℝ) * ((Real.log (1 + ε) + Real.log (1 - ε)) / 2) +
                (∑ x ∈ A, d x) * ((Real.log (1 + ε) - Real.log (1 - ε)) / 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      rw [hlin, hm_def]
      field_simp [hcardA.ne']
      ring
    exact hlhs ▸ div_le_div_of_nonneg_right hsum (le_of_lt hcardA)
  have hlog_lt : Real.log (1 - ε) < Real.log (1 + ε) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hmono_m : symmBinKL ε ≤
      (1 + m) / 2 * Real.log (1 + ε) + (1 - m) / 2 * Real.log (1 - ε) := by
    unfold symmBinKL
    nlinarith
  exact (sq_div_two_le_symmBinKL (le_of_lt hε0) (le_of_lt hε1)).trans (hmono_m.trans hexp_chord)

private def ChangStepInv [DecidableEq (AddChar G ℂ)] (A : Finset G) (ε : ℝ) (k : ℕ)
    (Λ : Finset (AddChar G ℂ)) (f : G → ℝ) : Prop :=
  AddDissociated (Λ : Set (AddChar G ℂ)) ∧
  #Λ = k ∧
  (∀ x : G, 0 < f x) ∧
  (𝔼 x : G, f x) = 1 ∧
  Function.support (AddChar.fourierTransform (fun x ↦ (f x : ℂ))) ⊆
    (Λ.addSpan : Set (AddChar G ℂ)) ∧
  klPotential A f ≤ Real.log (1 / (A.dens : ℝ)) - (k : ℝ) * (ε ^ 2 / 2)

private theorem chang_step_induction [DecidableEq (AddChar G ℂ)] {A : Finset G}
    (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ k : ℕ,
      (∃ Λ : Finset (AddChar G ℂ),
        AddDissociated (Λ : Set (AddChar G ℂ)) ∧
        #Λ < k ∧
        ∀ ξ : AddChar G ℂ, ξ ∉ Λ.addSpan → ‖𝔼 x ∈ A, star (ξ x)‖ ≤ ε) ∨
      ∃ (Λ : Finset (AddChar G ℂ)) (f : G → ℝ), ChangStepInv A ε k Λ f
  | 0 => Or.inr ⟨∅, fun _ ↦ 1, by simp, Finset.card_empty, fun _ ↦ zero_lt_one, by
      have : Nonempty G := ⟨0⟩
      exact Fintype.expect_const 1,
    by
      intro χ hχ
      rw [Function.mem_support, AddChar.fourierTransform_const] at hχ
      by_cases h0 : χ = 0
      · subst h0
        exact zero_mem_addSpan ∅
      · simp [h0] at hχ,
    by simp [klPotential_const_one hA]⟩
  | k + 1 => by
    rcases chang_step_induction hA hε0 hε1 k with ⟨Λ, hDiss, hlt, hterm⟩ | ⟨Λ, f, hInv⟩
    · exact Or.inl ⟨Λ, hDiss, Nat.lt_succ_of_lt hlt, hterm⟩
    · rcases hInv with ⟨hDiss, hcard, hf_pos, hf_mean, hf_supp, hpot⟩
      by_cases hstop : ∀ ξ : AddChar G ℂ, ξ ∉ Λ.addSpan → ‖𝔼 x ∈ A, star (ξ x)‖ ≤ ε
      · exact Or.inl ⟨Λ, hDiss, hcard ▸ Nat.lt_succ_self k, hstop⟩
      · push Not at hstop
        obtain ⟨ξ, hξ_span, hξ_corr⟩ := hstop
        obtain ⟨hξΛ, hDiss'⟩ := addDissociated_insert_of_notMem_addSpan hDiss hξ_span
        let z₀ : ℂ := 𝔼 x ∈ A, star (ξ x)
        let θ : ℂ := alignPhase z₀
        let d : G → ℝ := charCosMod θ ξ
        let f' : G → ℝ := fun x ↦ (1 + ε * d x) * f x
        refine Or.inr ⟨insert ξ Λ, f', hDiss', ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hξΛ, hcard]
        · intro x
          have habs : |d x| ≤ 1 := abs_charCosMod_alignPhase_le_one z₀ ξ x
          have hlo : -1 ≤ d x := (abs_le.mp habs).1
          exact mul_pos (by nlinarith) (hf_pos x)
        · have hft_zero : AddChar.fourierTransform (fun x ↦ (f x : ℂ)) ξ = 0 := by
            by_contra hne
            exact hξ_span (hf_supp hne)
          have horth : (𝔼 x : G, f x * d x) = 0 := expect_mul_charCosMod_eq_zero hft_zero
          have hexpand : (fun x : G ↦ f' x) = fun x ↦ f x + ε * (f x * d x) := by
            ext x; simp [f']; ring
          rw [hexpand, Finset.expect_add_distrib, hf_mean, ← Finset.mul_expect, horth,
            mul_zero, add_zero]
        · exact support_fourierTransform_one_add_mul_charCosMod_subset hξΛ hf_supp θ ε
        · have hstep : klPotential A f' ≤ klPotential A f - ε ^ 2 / 2 :=
            klPotential_step_le hA hε0 hε1 hf_pos hξ_corr
          rw [Nat.cast_add, Nat.cast_one]
          linarith

/-- Chang's lemma for arbitrary finite abelian groups: for every non-empty subset $A \subseteq G$
of density $\alpha = A.\mathrm{dens} > 0$ and every $\varepsilon \in (0, 1)$, there exists an
additively dissociated character set $\Lambda \subseteq \widehat{G}$ of cardinality at most
$\frac{2}{\varepsilon^2}\log(1/\alpha)$ such that $\|\mathbb{E}_{x \in A} \overline{\xi(x)}\| \le
\varepsilon$ for every character $\xi \notin \langle \Lambda \rangle$. -/
theorem chang_finite_abelian
    (A : Finset G) (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Λ : Finset (AddChar G ℂ),
      AddDissociated (Λ : Set (AddChar G ℂ)) ∧
      (#Λ : ℝ) ≤ 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ∀ ξ : AddChar G ℂ, ξ ∉ Λ.addSpan →
        ‖𝔼 x ∈ A, star (ξ x)‖ ≤ ε := by
  set B : ℝ := 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ))
  have hB_nonneg : 0 ≤ B := mul_nonneg (by positivity) (log_one_div_dens_nonneg hA)
  let K : ℕ := ⌊B⌋₊ + 1
  rcases chang_step_induction hA hε0 hε1 K with ⟨Λ, hDiss, hlt, hterm⟩ | ⟨Λ, f, hInv⟩
  · refine ⟨Λ, hDiss, ?_, hterm⟩
    have hle : #Λ ≤ ⌊B⌋₊ := Nat.lt_succ_iff.mp hlt
    exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hB_nonneg)
  · exfalso
    rcases hInv with ⟨-, -, hf_pos, hf_mean, -, hpot⟩
    have hnonneg : 0 ≤ klPotential A f := klPotential_nonneg hA hf_pos hf_mean
    have hK_le : (K : ℝ) ≤ B := by
      have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε0
      have hmul : (K : ℝ) * (ε ^ 2 / 2) ≤ Real.log (1 / (A.dens : ℝ)) := by linarith
      rw [show B = 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) from rfl]
      calc
        (K : ℝ) = (K : ℝ) * (ε ^ 2 / 2) * (2 / ε ^ 2) := by field_simp
        _ ≤ Real.log (1 / (A.dens : ℝ)) * (2 / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) := mul_comm _ _
    have hlt_K : B < (K : ℝ) := by
      simpa [K] using Nat.lt_floor_add_one B
    linarith

/-- Bridge between the expectation-normalized Fourier transform of $\mathbf{1}_A$ and the subset
average $\mathbb{E}_{x \in A} \overline{\xi(x)}$. -/
theorem fourierTransform_indicator_eq_dens_mul_expect (A : Finset G) (ξ : AddChar G ℂ) :
    AddChar.fourierTransform ((A : Set G).indicator (1 : G → ℂ)) ξ =
      ((A.dens : ℝ) : ℂ) * (𝔼 x ∈ A, star (ξ x)) := by
  by_cases hA : A.Nonempty
  · have hcardA : (#A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    rw [AddChar.fourierTransform_apply, Fintype.expect_eq_sum_div_card,
      Finset.expect_eq_sum_div_card, Finset.nnratCast_dens, Complex.ofReal_div,
      Complex.ofReal_natCast, Complex.ofReal_natCast]
    have hsum : (∑ x : G, (A : Set G).indicator (1 : G → ℂ) x * ξ (-x)) =
        ∑ x ∈ A, star (ξ x) := by
      rw [← Finset.sum_subset A.subset_univ (fun x _ hx ↦ by simp [hx])]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [hx, star_addChar_apply]
    rw [hsum]
    field_simp [hcardA]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

/-- Expectation-normalized Fourier-transform formulation of Chang's lemma for finite abelian
groups: outside $\langle \Lambda \rangle$, $\|\widehat{\mathbf{1}_A}(\xi)\| \le
\varepsilon \cdot A.\mathrm{dens}$. -/
theorem chang_finite_abelian_fourierTransform
    (A : Finset G) (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ Λ : Finset (AddChar G ℂ),
      AddDissociated (Λ : Set (AddChar G ℂ)) ∧
      (#Λ : ℝ) ≤ 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ∀ ξ : AddChar G ℂ, ξ ∉ Λ.addSpan →
        ‖AddChar.fourierTransform ((A : Set G).indicator 1) ξ‖ ≤ ε * (A.dens : ℝ) := by
  obtain ⟨Λ, hDiss, hcard, hbound⟩ := chang_finite_abelian A hA hε0 hε1
  refine ⟨Λ, hDiss, hcard, fun ξ hξ ↦ ?_⟩
  have hα : 0 ≤ (A.dens : ℝ) := le_of_lt (dens_pos_real hA)
  rw [fourierTransform_indicator_eq_dens_mul_expect, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hα, mul_comm]
  exact mul_le_mul_of_nonneg_right (hbound ξ hξ) hα

end GroupClassicalChang

end ClassicalChang

/-! ### 4. Refined Chang's Lemma for Finite Abelian Groups (Dyadic Splitting & Entropy Potential) -/

section RefinedChang

section EntropyPotentialGeneral

/-- Relative-entropy potential $\Phi_i = D(p_i \| u_i) = \mathbb{E}_{\sigma \in \Sigma_i}[m_\sigma
\log m_\sigma]$, where $m_\sigma = \mathbb{E}_{x \in A} g_\sigma(x)$ and $p_i(\sigma) =
2^{-i} m_\sigma$. -/
private noncomputable def entropyPotential {α : Type*} (A : Finset α) {r : ℕ}
    (g : SigmaCube r → α → ℝ) : ℝ :=
  𝔼 σ : SigmaCube r, (𝔼 x ∈ A, g σ x) * Real.log (𝔼 x ∈ A, g σ x)

private theorem entropyPotential_zero {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    entropyPotential A (fun (_ : SigmaCube 0) (_ : α) ↦ (1 : ℝ)) = 0 := by
  simp [entropyPotential, Finset.expect_const hA]

private theorem expect_subset_nonneg {α : Type*} {A : Finset α} {h : α → ℝ}
    (hh : ∀ x : α, 0 ≤ h x) :
    0 ≤ 𝔼 x ∈ A, h x := by
  rw [Finset.expect_eq_sum_div_card]
  exact div_nonneg (Finset.sum_nonneg fun x _ ↦ hh x) (Nat.cast_nonneg _)

private theorem expect_sigmaCube_expect_subset {α : Type*} {A : Finset α} (hA : A.Nonempty)
    {r : ℕ} {g : SigmaCube r → α → ℝ}
    (hg_avg : ∀ x : α, (𝔼 σ : SigmaCube r, g σ x) = 1) :
    (𝔼 σ : SigmaCube r, 𝔼 x ∈ A, g σ x) = 1 := by
  rw [Finset.expect_comm]
  simp_rw [hg_avg]
  exact Finset.expect_const hA 1

private theorem binary_split_mul_log_sub {m c : ℝ} (hc0 : 0 ≤ c) (hcm : c ≤ m) :
    ((m + c) * Real.log (m + c) + (m - c) * Real.log (m - c)) / 2 - m * Real.log m =
      m * symmBinKL (c / m) := by
  rcases eq_or_lt_of_le (hc0.trans hcm) with hm0 | hm_pos
  · have hm : m = 0 := hm0.symm
    have hc : c = 0 := le_antisymm (hm ▸ hcm) hc0
    simp [hm, hc]
  · rcases eq_or_lt_of_le hcm with rfl | hlt
    · have h2c : c + c = 2 * c := by ring
      rw [h2c, sub_self, zero_mul, add_zero, div_self hm_pos.ne',
        Real.log_mul two_ne_zero hm_pos.ne']
      simp only [symmBinKL]
      norm_num
      ring
    · set t : ℝ := c / m
      have ht_hi : 0 < 1 - t := by
        have : t < 1 := (div_lt_one hm_pos).mpr hlt
        linarith
      have ht_lo : 0 < 1 + t := by
        have : 0 ≤ t := div_nonneg hc0 (le_of_lt hm_pos)
        linarith
      have hmc_add : m + c = m * (1 + t) := by
        simp only [t]; field_simp [hm_pos.ne']
      have hmc_sub : m - c = m * (1 - t) := by
        simp only [t]; field_simp [hm_pos.ne']
      rw [hmc_add, hmc_sub, Real.log_mul hm_pos.ne' ht_lo.ne',
        Real.log_mul hm_pos.ne' ht_hi.ne']
      simp only [symmBinKL]
      ring

private theorem sq_sum_le_sum_mul_sq {ι : Type*} [Fintype ι] {p t : ι → ℝ}
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i : ι, p i = 1) :
    (∑ i : ι, p i * t i) ^ 2 ≤ ∑ i : ι, p i * (t i) ^ 2 := by
  set μ : ℝ := ∑ i : ι, p i * t i
  have hvar : 0 ≤ ∑ i : ι, p i * (t i - μ) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_nonneg i) (sq_nonneg _)
  have hexpand : ∑ i : ι, p i * (t i - μ) ^ 2 = (∑ i : ι, p i * (t i) ^ 2) - μ ^ 2 := by
    have hterm : ∀ i : ι, p i * (t i - μ) ^ 2 =
        p i * (t i) ^ 2 - 2 * μ * (p i * t i) + μ ^ 2 * p i := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hp_sum]
    change (∑ i : ι, p i * t i ^ 2) - 2 * μ * μ + μ ^ 2 * 1 = (∑ i : ι, p i * t i ^ 2) - μ ^ 2
    ring
  linarith

end EntropyPotentialGeneral

section EntropyPotentialStep

variable {G : Type*} [AddCommGroup G] [Finite G]

private theorem entropyPotential_step_gt {A : Finset G} (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε)
    {r : ℕ} {g : SigmaCube r → G → ℝ} (hg_nonneg : ∀ σ x, 0 ≤ g σ x)
    (hg_avg : ∀ x : G, (𝔼 σ : SigmaCube r, g σ x) = 1)
    {η : AddChar G ℂ}
    (hcorr : ε < 𝔼 σ : SigmaCube r, ‖𝔼 x ∈ A, (g σ x : ℂ) * star (η x)‖) :
    let d : SigmaCube r → G → ℝ := fun σ ↦
      charCosMod (alignPhase (𝔼 x ∈ A, (g σ x : ℂ) * star (η x))) η
    let g' : SigmaCube (r + 1) → G → ℝ := fun τ x ↦
      (1 + ((τ (Fin.last r) : ℤ) : ℝ) * d (Fin.init τ) x) * g (Fin.init τ) x
    ε ^ 2 / 2 < entropyPotential A g' - entropyPotential A g := by
  intro d g'
  let m : SigmaCube r → ℝ := fun σ ↦ 𝔼 x ∈ A, g σ x
  let c : SigmaCube r → ℝ := fun σ ↦ ‖𝔼 x ∈ A, (g σ x : ℂ) * star (η x)‖
  have hc0 : ∀ σ, 0 ≤ c σ := fun σ ↦ norm_nonneg _
  have hcm : ∀ σ, c σ ≤ m σ := fun σ ↦ norm_expect_mul_star_char_le (hg_nonneg σ) η
  have hm0 : ∀ σ, 0 ≤ m σ := fun σ ↦ (hc0 σ).trans (hcm σ)
  have hd_exp : ∀ σ, (𝔼 x ∈ A, g σ x * d σ x) = c σ := fun σ ↦
    expect_mul_charCosMod_alignPhase A (g σ) η
  have hm_plus : ∀ σ : SigmaCube r, (𝔼 x ∈ A, g' (Fin.snoc σ 1) x) = m σ + c σ := by
    intro σ
    have hfun : (fun x ↦ g' (Fin.snoc σ 1) x) = fun x ↦ g σ x + g σ x * d σ x := by
      ext x
      simp only [g', Fin.snoc_last, Fin.init_snoc, Units.val_one, Int.cast_one, one_mul]
      ring
    rw [hfun, Finset.expect_add_distrib, hd_exp]
  have hm_minus : ∀ σ : SigmaCube r, (𝔼 x ∈ A, g' (Fin.snoc σ (-1)) x) = m σ - c σ := by
    intro σ
    have hfun : (fun x ↦ g' (Fin.snoc σ (-1)) x) = fun x ↦ g σ x - g σ x * d σ x := by
      ext x
      simp only [g', Fin.snoc_last, Fin.init_snoc, Units.val_neg, Units.val_one, Int.cast_neg,
        Int.cast_one]
      ring
    rw [hfun, Finset.expect_sub_distrib, hd_exp]
  have hdiff : entropyPotential A g' - entropyPotential A g =
      𝔼 σ : SigmaCube r, m σ * symmBinKL (c σ / m σ) := by
    rw [entropyPotential, expect_sigmaCube_succ, entropyPotential, ← Finset.expect_sub_distrib]
    refine Finset.expect_congr rfl fun σ _ ↦ ?_
    rw [hm_plus σ, hm_minus σ]
    exact binary_split_mul_log_sub (hc0 σ) (hcm σ)
  rw [hdiff]
  let N : ℝ := (Fintype.card (SigmaCube r) : ℝ)
  have hN_pos : 0 < N := by simp only [N, card_sigmaCube]; positivity
  let p : SigmaCube r → ℝ := fun σ ↦ m σ / N
  have hp_nonneg : ∀ σ, 0 ≤ p σ := fun σ ↦ div_nonneg (hm0 σ) (le_of_lt hN_pos)
  have hp_sum : ∑ σ : SigmaCube r, p σ = 1 := by
    simp only [p, ← Finset.sum_div]
    rw [← Fintype.expect_eq_sum_div_card]
    exact expect_sigmaCube_expect_subset hA hg_avg
  have hpt : ∀ σ : SigmaCube r,
      p σ * (c σ / m σ) ^ 2 / 2 ≤ m σ * symmBinKL (c σ / m σ) / N := by
    intro σ
    rcases eq_or_lt_of_le (hm0 σ) with hm_eq | hm_pos
    · have hm_z : m σ = 0 := hm_eq.symm
      simp [p, hm_z]
    · have ht0 : 0 ≤ c σ / m σ := div_nonneg (hc0 σ) (le_of_lt hm_pos)
      have ht1 : c σ / m σ ≤ 1 := (div_le_one hm_pos).mpr (hcm σ)
      have hkl := sq_div_two_le_symmBinKL ht0 ht1
      have hmul := mul_le_mul_of_nonneg_left hkl (le_of_lt hm_pos)
      have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hN_pos)
      have heq : m σ * ((c σ / m σ) ^ 2 / 2) / N = p σ * (c σ / m σ) ^ 2 / 2 := by
        simp only [p]
        ring
      exact heq ▸ hdiv
  have hexp_ge : (∑ σ : SigmaCube r, p σ * (c σ / m σ) ^ 2) / 2 ≤
      𝔼 σ : SigmaCube r, m σ * symmBinKL (c σ / m σ) := by
    rw [Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.sum_div]
    exact Finset.sum_le_sum fun σ _ ↦ hpt σ
  have hp_mul : ∀ σ : SigmaCube r, p σ * (c σ / m σ) = c σ / N := by
    intro σ
    rcases eq_or_lt_of_le (hm0 σ) with hm_eq | hm_pos
    · have hm_z : m σ = 0 := hm_eq.symm
      have hc_z : c σ = 0 := le_antisymm (hm_z ▸ hcm σ) (hc0 σ)
      simp [p, hm_z, hc_z]
    · simp only [p]
      field_simp [hm_pos.ne', hN_pos.ne']
  have hsum_pc : ∑ σ : SigmaCube r, p σ * (c σ / m σ) = 𝔼 σ : SigmaCube r, c σ := by
    simp_rw [hp_mul, ← Finset.sum_div, Fintype.expect_eq_sum_div_card]
    rfl
  have hcs := sq_sum_le_sum_mul_sq hp_nonneg hp_sum (t := fun σ ↦ c σ / m σ)
  rw [hsum_pc] at hcs
  have hsq_lt : ε ^ 2 < (𝔼 σ : SigmaCube r, c σ) ^ 2 :=
    pow_lt_pow_left₀ hcorr (le_of_lt hε0) two_ne_zero
  linarith

end EntropyPotentialStep

section GroupRefinedChang

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem expect_subset_le_one_div_dens {A : Finset G} (hA : A.Nonempty) {h : G → ℝ}
    (hh_nonneg : ∀ x : G, 0 ≤ h x) (hh_mean : (𝔼 x : G, h x) = 1) :
    (𝔼 x ∈ A, h x) ≤ 1 / (A.dens : ℝ) := by
  have hcardA : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := by
    have : Nonempty G := ⟨0⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hsumA_le_G : ∑ x ∈ A, h x ≤ (Fintype.card G : ℝ) := by
    have hsub : ∑ x ∈ A, h x ≤ ∑ x : G, h x :=
      Finset.sum_le_univ_sum_of_nonneg fun x ↦ hh_nonneg x
    have hsumG : ∑ x : G, h x = (Fintype.card G : ℝ) := by
      have hm := hh_mean
      rw [Fintype.expect_eq_sum_div_card, div_eq_one_iff_eq hG.ne'] at hm
      exact hm
    linarith
  rw [Finset.expect_eq_sum_div_card, Finset.nnratCast_dens, one_div_div]
  exact div_le_div_of_nonneg_right hsumA_le_G (le_of_lt hcardA)

/-- Upper bound $\Phi_i \le \log(1/\alpha)$ for the relative-entropy potential $\Phi_i =
D(p_i \| u_i)$ at every stage of the dyadic splitting induction. -/
private theorem entropyPotential_le_log_one_div_dens {A : Finset G} (hA : A.Nonempty) {r : ℕ}
    {g : SigmaCube r → G → ℝ} (hg_nonneg : ∀ σ x, 0 ≤ g σ x)
    (hg_mean : ∀ σ, (𝔼 x : G, g σ x) = 1)
    (hg_avg : ∀ x : G, (𝔼 σ : SigmaCube r, g σ x) = 1) :
    entropyPotential A g ≤ Real.log (1 / (A.dens : ℝ)) := by
  have hpt : ∀ σ : SigmaCube r,
      (𝔼 x ∈ A, g σ x) * Real.log (𝔼 x ∈ A, g σ x) ≤
        (𝔼 x ∈ A, g σ x) * Real.log (1 / (A.dens : ℝ)) := by
    intro σ
    set m := 𝔼 x ∈ A, g σ x
    have hm0 : 0 ≤ m := expect_subset_nonneg (hg_nonneg σ)
    rcases eq_or_lt_of_le hm0 with hm_eq | hm_pos
    · simp [← hm_eq]
    · have hm_le : m ≤ 1 / (A.dens : ℝ) :=
        expect_subset_le_one_div_dens hA (hg_nonneg σ) (hg_mean σ)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log hm_pos hm_le) (le_of_lt hm_pos)
  unfold entropyPotential
  rw [Fintype.expect_eq_sum_div_card]
  have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) ↦ hpt σ
  have hcard : (0 : ℝ) < (Fintype.card (SigmaCube r) : ℝ) := by
    rw [card_sigmaCube]; positivity
  calc
    (∑ σ : SigmaCube r, (𝔼 x ∈ A, g σ x) * Real.log (𝔼 x ∈ A, g σ x)) /
        (Fintype.card (SigmaCube r) : ℝ)
      ≤ (∑ σ : SigmaCube r, (𝔼 x ∈ A, g σ x) * Real.log (1 / (A.dens : ℝ))) /
          (Fintype.card (SigmaCube r) : ℝ) :=
        div_le_div_of_nonneg_right hsum (le_of_lt hcard)
    _ = (𝔼 σ : SigmaCube r, 𝔼 x ∈ A, g σ x) * Real.log (1 / (A.dens : ℝ)) := by
        rw [← Finset.sum_mul, Fintype.expect_eq_sum_div_card, mul_div_right_comm]
    _ = Real.log (1 / (A.dens : ℝ)) := by
        rw [expect_sigmaCube_expect_subset hA hg_avg, one_mul]

private def RefinedStepInv [DecidableEq (AddChar G ℂ)] (A : Finset G) (ε : ℝ) (k : ℕ)
    (Δ : Finset (AddChar G ℂ)) (g : SigmaCube k → G → ℝ) : Prop :=
  AddDissociated (Δ : Set (AddChar G ℂ)) ∧
  #Δ = k ∧
  (∀ σ : SigmaCube k, ∀ x : G, 0 ≤ g σ x) ∧
  (∀ σ : SigmaCube k, (𝔼 x : G, g σ x) = 1) ∧
  (∀ σ : SigmaCube k,
    Function.support (AddChar.fourierTransform (fun x ↦ (g σ x : ℂ))) ⊆
      (Δ.addSpan : Set (AddChar G ℂ))) ∧
  (∀ x : G, (𝔼 σ : SigmaCube k, g σ x) = 1) ∧
  (k : ℝ) * (ε ^ 2 / 2) ≤ entropyPotential A g

private theorem refined_step_induction [DecidableEq (AddChar G ℂ)] {A : Finset G}
    (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) :
    ∀ k : ℕ,
      (∃ (r : ℕ) (Δ : Finset (AddChar G ℂ)) (g : SigmaCube r → G → ℝ),
        AddDissociated (Δ : Set (AddChar G ℂ)) ∧
        #Δ = r ∧
        r < k ∧
        (∀ σ : SigmaCube r, ∀ x : G, 0 ≤ g σ x) ∧
        (∀ σ : SigmaCube r, (𝔼 x : G, g σ x) = 1) ∧
        (∀ σ : SigmaCube r,
          Function.support (AddChar.fourierTransform (fun x ↦ (g σ x : ℂ))) ⊆
            (Δ.addSpan : Set (AddChar G ℂ))) ∧
        (∀ x : G, (𝔼 σ : SigmaCube r, g σ x) = 1) ∧
        ∀ η : AddChar G ℂ, η ∉ Δ.addSpan →
          (𝔼 σ : SigmaCube r, ‖𝔼 x ∈ A, (g σ x : ℂ) * star (η x)‖) ≤ ε) ∨
      ∃ (Δ : Finset (AddChar G ℂ)) (g : SigmaCube k → G → ℝ), RefinedStepInv A ε k Δ g
  | 0 => Or.inr ⟨∅, fun _ _ ↦ 1, by simp, Finset.card_empty, fun _ _ ↦ zero_le_one,
      fun _ ↦ by
        have : Nonempty G := ⟨0⟩
        exact Fintype.expect_const 1,
      fun _ χ hχ ↦ by
        rw [Function.mem_support, AddChar.fourierTransform_const] at hχ
        by_cases h0 : χ = 0
        · subst h0
          exact zero_mem_addSpan ∅
        · simp [h0] at hχ,
      fun _ ↦ Fintype.expect_const 1,
      by simp [entropyPotential_zero hA]⟩
  | k + 1 => by
    rcases refined_step_induction hA hε0 k with
      ⟨r, Δ, g, hDiss, hcard, hlt, hg_nn, hg_mean, hg_supp, hg_avg, hterm⟩ | ⟨Δ, g, hInv⟩
    · exact Or.inl ⟨r, Δ, g, hDiss, hcard, Nat.lt_succ_of_lt hlt, hg_nn, hg_mean, hg_supp,
        hg_avg, hterm⟩
    · rcases hInv with ⟨hDiss, hcard, hg_nn, hg_mean, hg_supp, hg_avg, hpot⟩
      by_cases hstop : ∀ η : AddChar G ℂ, η ∉ Δ.addSpan →
          (𝔼 σ : SigmaCube k, ‖𝔼 x ∈ A, (g σ x : ℂ) * star (η x)‖) ≤ ε
      · exact Or.inl ⟨k, Δ, g, hDiss, hcard, Nat.lt_succ_self k, hg_nn, hg_mean, hg_supp,
          hg_avg, hstop⟩
      · push Not at hstop
        obtain ⟨η, hη_span, hη_corr⟩ := hstop
        obtain ⟨hηΔ, hDiss'⟩ := addDissociated_insert_of_notMem_addSpan hDiss hη_span
        let d : SigmaCube k → G → ℝ := fun σ ↦
          charCosMod (alignPhase (𝔼 x ∈ A, (g σ x : ℂ) * star (η x))) η
        let g' : SigmaCube (k + 1) → G → ℝ := fun τ x ↦
          (1 + ((τ (Fin.last k) : ℤ) : ℝ) * d (Fin.init τ) x) * g (Fin.init τ) x
        refine Or.inr ⟨insert η Δ, g', hDiss', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hηΔ, hcard]
        · intro τ x
          set z_σ : ℂ := 𝔼 x ∈ A, (g (Fin.init τ) x : ℂ) * star (η x)
          have habs : |d (Fin.init τ) x| ≤ 1 := abs_charCosMod_alignPhase_le_one z_σ η x
          have hbounds := abs_le.mp habs
          have hsign : τ (Fin.last k) = 1 ∨ τ (Fin.last k) = -1 :=
            Int.units_eq_one_or (τ (Fin.last k))
          have hfac : 0 ≤ 1 + ((τ (Fin.last k) : ℤ) : ℝ) * d (Fin.init τ) x := by
            rcases hsign with hu | hu <;> simp only [hu, Units.val_one, Units.val_neg,
              Int.cast_one, Int.cast_neg] <;> linarith
          exact mul_nonneg hfac (hg_nn (Fin.init τ) x)
        · intro τ
          set σ := Fin.init τ
          set c_sign : ℝ := ((τ (Fin.last k) : ℤ) : ℝ)
          have hft_zero : AddChar.fourierTransform (fun x ↦ (g σ x : ℂ)) η = 0 := by
            by_contra hne
            exact hη_span (hg_supp σ hne)
          have horth : (𝔼 x : G, g σ x * d σ x) = 0 := expect_mul_charCosMod_eq_zero hft_zero
          have hexpand : (fun x : G ↦ g' τ x) = fun x ↦ g σ x + c_sign * (g σ x * d σ x) := by
            ext x; simp [g', σ, c_sign]; ring
          rw [hexpand, Finset.expect_add_distrib, hg_mean σ, ← Finset.mul_expect, horth,
            mul_zero, add_zero]
        · intro τ
          exact support_fourierTransform_one_add_mul_charCosMod_subset hηΔ (hg_supp (Fin.init τ))
            (alignPhase (𝔼 x ∈ A, (g (Fin.init τ) x : ℂ) * star (η x)))
            ((τ (Fin.last k) : ℤ) : ℝ)
        · intro x
          rw [expect_sigmaCube_succ]
          have hpair : ∀ σ : SigmaCube k,
              (g' (Fin.snoc σ 1) x + g' (Fin.snoc σ (-1)) x) / 2 = g σ x := by
            intro σ
            simp only [g', Fin.snoc_last, Fin.init_snoc, Units.val_one, Units.val_neg,
              Int.cast_one, Int.cast_neg]
            ring
          simp_rw [hpair]
          exact hg_avg x
        · have hinc : ε ^ 2 / 2 < entropyPotential A g' - entropyPotential A g :=
            entropyPotential_step_gt hA hε0 hg_nn hg_avg hη_corr
          rw [Nat.cast_add, Nat.cast_one]
          linarith

/-- Refined Chang's lemma for arbitrary finite abelian groups: for every non-empty subset
$A \subseteq G$ of density $\alpha = A.\mathrm{dens} > 0$ and $\varepsilon > 0$ (specializing to
$\varepsilon \in (0, 1)$), there exist $r \le \frac{2}{\varepsilon^2}\log(1/\alpha)$, an
additively dissociated set $\Delta \subseteq \widehat{G}$ of cardinality $r$, and non-negative
unit-mean functions $g_\sigma \colon G \to [0, \infty)$ ($\sigma \in \Sigma_r$) with Fourier
support in $\langle \Delta \rangle$ and pointwise average
$\mathbb{E}_{\sigma \in \Sigma_r} g_\sigma(x) = 1$, such that every character
$\eta \notin \langle \Delta \rangle$ satisfies
$\mathbb{E}_{\sigma \in \Sigma_r} \|\mathbb{E}_{x \in A} g_\sigma(x)\,\overline{\eta(x)}\| \le
\varepsilon$. -/
theorem refined_chang_finite_abelian
    (A : Finset G) (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ (r : ℕ) (Δ : Finset (AddChar G ℂ)) (g : SigmaCube r → G → ℝ),
      AddDissociated (Δ : Set (AddChar G ℂ)) ∧
      #Δ = r ∧
      (r : ℝ) ≤ 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      (∀ σ : SigmaCube r, ∀ x : G, 0 ≤ g σ x) ∧
      (∀ σ : SigmaCube r, (𝔼 x : G, g σ x) = 1) ∧
      (∀ σ : SigmaCube r,
        Function.support (AddChar.fourierTransform (fun x ↦ (g σ x : ℂ))) ⊆
          (Δ.addSpan : Set (AddChar G ℂ))) ∧
      (∀ x : G, (𝔼 σ : SigmaCube r, g σ x) = 1) ∧
      ∀ η : AddChar G ℂ, η ∉ Δ.addSpan →
        (𝔼 σ : SigmaCube r, ‖𝔼 x ∈ A, (g σ x : ℂ) * star (η x)‖) ≤ ε := by
  set B : ℝ := 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ))
  have hB_nonneg : 0 ≤ B := mul_nonneg (by positivity) (log_one_div_dens_nonneg hA)
  let K : ℕ := ⌊B⌋₊ + 1
  rcases refined_step_induction hA hε0 K with
    ⟨r, Δ, g, hDiss, hcard, hlt, hg_nn, hg_mean, hg_supp, hg_avg, hterm⟩ | ⟨Δ, g, hInv⟩
  · have hle : r ≤ ⌊B⌋₊ := Nat.lt_succ_iff.mp hlt
    exact ⟨r, Δ, g, hDiss, hcard, (Nat.cast_le.mpr hle).trans (Nat.floor_le hB_nonneg),
      hg_nn, hg_mean, hg_supp, hg_avg, hterm⟩
  · exfalso
    rcases hInv with ⟨-, -, hg_nn, hg_mean, -, hg_avg, hpot⟩
    have hhi : entropyPotential A g ≤ Real.log (1 / (A.dens : ℝ)) :=
      entropyPotential_le_log_one_div_dens hA hg_nn hg_mean hg_avg
    have hK_le : (K : ℝ) ≤ B := by
      have hmul : (K : ℝ) * (ε ^ 2 / 2) ≤ Real.log (1 / (A.dens : ℝ)) := hpot.trans hhi
      calc
        (K : ℝ) = (K : ℝ) * (ε ^ 2 / 2) * (2 / ε ^ 2) := by field_simp
        _ ≤ Real.log (1 / (A.dens : ℝ)) * (2 / ε ^ 2) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = B := mul_comm _ _
    have hlt_K : B < (K : ℝ) := by
      simpa [K] using Nat.lt_floor_add_one B
    linarith

end GroupRefinedChang

end RefinedChang

/-! ### 5. Recovery of Classical Chang's Lemma from the Refined Theorem -/

section Recovery

/-- Any pointwise decomposition of unity $\mathbb{E}_{\sigma \in \iota} g_\sigma(x) = 1$ bounds the
global character correlation $\|\mathbb{E}_{x \in A} \overline{\eta(x)}\|$ by the average localized
correlation $\mathbb{E}_{\sigma \in \iota} \|\mathbb{E}_{x \in A} g_\sigma(x)\,\overline{\eta(x)}\|$
via Fubini and the triangle inequality. -/
theorem norm_expect_le_of_decomposition_of_unity {G ι : Type*} [AddCommGroup G] [Fintype ι]
    (A : Finset G) (g : ι → G → ℝ) (hg : ∀ x : G, (𝔼 σ : ι, g σ x) = 1) (η : AddChar G ℂ) :
    ‖𝔼 x ∈ A, star (η x)‖ ≤ 𝔼 σ : ι, ‖𝔼 x ∈ A, (g σ x : ℂ) * star (η x)‖ := by
  have hunit : ∀ x : G, (𝔼 σ : ι, (g σ x : ℂ) * star (η x)) = star (η x) := by
    intro x
    rw [← Finset.expect_mul]
    have hcast : (𝔼 σ : ι, (g σ x : ℂ)) = ((𝔼 σ : ι, g σ x : ℝ) : ℂ) := by
      simp [Fintype.expect_eq_sum_div_card]
    rw [hcast, hg x, Complex.ofReal_one, one_mul]
  have hfub : (𝔼 x ∈ A, star (η x)) = 𝔼 σ : ι, 𝔼 x ∈ A, (g σ x : ℂ) * star (η x) := by
    rw [Finset.expect_congr rfl fun x _ ↦ (hunit x).symm]
    exact Finset.expect_comm A Finset.univ _
  rw [hfub, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, norm_div,
    Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (Nat.cast_nonneg _)

/-- Direct recovery of Chang's lemma for all $\varepsilon > 0$ (specializing to
$\varepsilon \in (0, 1)$ for `chang_finite_abelian`) as an immediate corollary of the refined
Chang's lemma (`refined_chang_finite_abelian`). -/
theorem chang_finite_abelian_of_refined {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) {ε : ℝ} (hε0 : 0 < ε) :
    ∃ Λ : Finset (AddChar G ℂ),
      AddDissociated (Λ : Set (AddChar G ℂ)) ∧
      (#Λ : ℝ) ≤ 2 / ε ^ 2 * Real.log (1 / (A.dens : ℝ)) ∧
      ∀ ξ : AddChar G ℂ, ξ ∉ Λ.addSpan →
        ‖𝔼 x ∈ A, star (ξ x)‖ ≤ ε := by
  obtain ⟨r, Δ, g, hDiss, hcard, hr, -, -, -, hg_avg, hbound⟩ :=
    refined_chang_finite_abelian A hA hε0
  refine ⟨Δ, hDiss, hcard.symm ▸ hr, fun ξ hξ ↦ ?_⟩
  exact (norm_expect_le_of_decomposition_of_unity A g hg_avg ξ).trans (hbound ξ hξ)

end Recovery

/-! ### 6. Concrete Non-Degenerate Intended-Domain Witness on `ZMod 4 × ZMod 6` -/

section ConcreteWitness

/-- Non-cyclic, non-prime-exponent finite abelian group $\mathbb{Z}/4\mathbb{Z} \times
\mathbb{Z}/6\mathbb{Z}$ of order $24$. -/
abbrev WitnessGroup : Type := ZMod 4 × ZMod 6

/-- `WitnessGroup` has cardinality `24`. -/
theorem card_witnessGroup : Fintype.card WitnessGroup = 24 := by
  decide

/-- Every element of `WitnessGroup` is annihilated by `12`, so `WitnessGroup` is not an additive
cyclic group of order `24`. -/
theorem not_isAddCyclic_witnessGroup : ¬ IsAddCyclic WitnessGroup := by
  have h12 : ∀ x : WitnessGroup, (12 : ℕ) • x = 0 := by decide
  intro hcyc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  have hle : addOrderOf g ≤ 12 := addOrderOf_le_of_nsmul_eq_zero (by positivity) (h12 g)
  have heq : addOrderOf g = Nat.card WitnessGroup :=
    addOrderOf_eq_card_of_forall_mem_zmultiples hg
  rw [heq, Nat.card_eq_fintype_card, card_witnessGroup] at hle
  omega

/-- `WitnessGroup` is not annihilated by any prime scalar $p$ (`p • x = 0` fails at `(1, 1)` for
every prime $p$), confirming it is not an $\mathbb{F}_p$-vector space for any prime $p$. -/
theorem not_prime_exponent_witnessGroup (p : ℕ) (hp : p.Prime) :
    ∃ x : WitnessGroup, p • x ≠ 0 := by
  refine ⟨(1, 1), ?_⟩
  intro h0
  have hfst : (p : ZMod 4) = 0 := by
    simpa using congrArg Prod.fst h0
  have hdvd : 4 ∣ p := (ZMod.natCast_eq_zero_iff p 4).mp hfst
  have h2 : 2 ∣ p := dvd_trans ⟨2, rfl⟩ hdvd
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega

/-- Concrete subset $A = \{(0, 0), (2, 0), (0, 3)\} \subseteq \mathbb{Z}/4\mathbb{Z} \times
\mathbb{Z}/6\mathbb{Z}$ of cardinality $3$ and density $1/8$. -/
def witnessSet : Finset WitnessGroup := {(0, 0), (2, 0), (0, 3)}

/-- `witnessSet` is non-empty. -/
theorem witnessSet_nonempty : witnessSet.Nonempty :=
  ⟨(0, 0), by simp [witnessSet]⟩

/-- `witnessSet` has cardinality `3`. -/
theorem card_witnessSet : #witnessSet = 3 := by
  decide

/-- `witnessSet` has exact density `1 / 8`. -/
theorem dens_witnessSet : witnessSet.dens = 1 / 8 := by
  rw [Finset.dens_eq_card_div_card, card_witnessSet, card_witnessGroup]
  norm_num

/-- `witnessSet` is a non-empty proper subset with `0 < witnessSet.dens` and `witnessSet.dens < 1`.
-/
theorem dens_witnessSet_bounds : 0 < witnessSet.dens ∧ witnessSet.dens < 1 := by
  rw [dens_witnessSet]
  constructor <;> norm_num

/-- Explicit order-$2$ character $\chi(a, b) = (-1)^a$ on `WitnessGroup`. -/
def witnessChar : AddChar WitnessGroup ℂ where
  toFun p := AddChar.zmodFourSignChar p.1
  map_zero_eq_one' := AddChar.map_zero_eq_one AddChar.zmodFourSignChar
  map_add_eq_mul' p q := AddChar.map_add_eq_mul AddChar.zmodFourSignChar p.1 q.1

@[simp]
theorem witnessChar_apply (p : WitnessGroup) :
    witnessChar p = (-1 : ℂ) ^ p.1.val :=
  AddChar.zmodFourSignChar_apply p.1

/-- `witnessChar` is a nontrivial character (`witnessChar ≠ 0`). -/
theorem witnessChar_ne_zero : witnessChar ≠ 0 := by
  intro h
  have h1 := DFunLike.congr_fun h (1, 0)
  have hv : ((1 : ZMod 4).val) = 1 := rfl
  simp only [witnessChar_apply, AddChar.zero_apply, hv, pow_one] at h1
  norm_num at h1

/-- `witnessChar` correlates perfectly with `witnessSet`, achieving magnitude `1 > 1 / 2`. -/
theorem norm_expect_witnessSet_witnessChar :
    (1 / 2 : ℝ) < ‖𝔼 x ∈ witnessSet, star (witnessChar x)‖ := by
  have h02 : ((0 : ZMod 4), (0 : ZMod 6)) ≠ (2, 0) := by decide
  have h03 : ((0 : ZMod 4), (0 : ZMod 6)) ≠ (0, 3) := by decide
  have h23 : ((2 : ZMod 4), (0 : ZMod 6)) ≠ (0, 3) := by decide
  have hexp : (𝔼 x ∈ witnessSet, star (witnessChar x)) = 1 := by
    rw [Finset.expect_eq_sum_div_card, card_witnessSet]
    simp only [witnessSet]
    rw [Finset.sum_insert (by simp [h02, h03]), Finset.sum_pair h23]
    have hv0 : (0 : ZMod 4).val = 0 := rfl
    have hv2 : (2 : ZMod 4).val = 2 := rfl
    simp only [witnessChar_apply, hv0, hv2]
    norm_num
  rw [hexp, norm_one]
  norm_num

/-- Concrete instantiation of `chang_finite_abelian` on `witnessSet ⊆ ZMod 4 × ZMod 6` at
`ε = 1 / 2`, producing a strictly non-empty dissociated exceptional set `Λ` with
`witnessChar ∈ Λ.addSpan` and `#Λ ≤ 8 * log 8`. -/
theorem witness_chang_finite_abelian :
    ∃ Λ : Finset (AddChar WitnessGroup ℂ),
      AddDissociated (Λ : Set (AddChar WitnessGroup ℂ)) ∧
      Λ.Nonempty ∧
      witnessChar ∈ Λ.addSpan ∧
      (#Λ : ℝ) ≤ 8 * Real.log 8 ∧
      ∀ ξ : AddChar WitnessGroup ℂ, ξ ∉ Λ.addSpan →
        ‖𝔼 x ∈ witnessSet, star (ξ x)‖ ≤ 1 / 2 := by
  obtain ⟨Λ, hDiss, hcard, hbound⟩ :=
    chang_finite_abelian witnessSet witnessSet_nonempty
      (ε := 1 / 2) (by norm_num) (by norm_num)
  have hmem : witnessChar ∈ Λ.addSpan := by
    by_contra hnot
    linarith [hbound witnessChar hnot, norm_expect_witnessSet_witnessChar]
  have hne : Λ.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, empty_addSpan, Finset.mem_singleton] at hmem
    exact witnessChar_ne_zero hmem
  have hcard' : (#Λ : ℝ) ≤ 8 * Real.log 8 := by
    rw [dens_witnessSet] at hcard
    norm_num at hcard
    exact hcard
  exact ⟨Λ, hDiss, hne, hmem, hcard', hbound⟩

/-- Concrete instantiation of `refined_chang_finite_abelian` on `witnessSet ⊆ ZMod 4 × ZMod 6` at
`ε = 1 / 2`, producing `1 ≤ r ≤ 8 * log 8`, a dissociated character set `Δ` of size `r` with
`witnessChar ∈ Δ.addSpan`, and a non-negative Fourier-supported decomposition of unity `g`. -/
theorem witness_refined_chang_finite_abelian :
    ∃ (r : ℕ) (Δ : Finset (AddChar WitnessGroup ℂ)) (g : SigmaCube r → WitnessGroup → ℝ),
      AddDissociated (Δ : Set (AddChar WitnessGroup ℂ)) ∧
      #Δ = r ∧
      1 ≤ r ∧
      witnessChar ∈ Δ.addSpan ∧
      (r : ℝ) ≤ 8 * Real.log 8 ∧
      (∀ σ : SigmaCube r, ∀ x : WitnessGroup, 0 ≤ g σ x) ∧
      (∀ σ : SigmaCube r, (𝔼 x : WitnessGroup, g σ x) = 1) ∧
      (∀ σ : SigmaCube r,
        Function.support (AddChar.fourierTransform (fun x ↦ (g σ x : ℂ))) ⊆
          (Δ.addSpan : Set (AddChar WitnessGroup ℂ))) ∧
      (∀ x : WitnessGroup, (𝔼 σ : SigmaCube r, g σ x) = 1) ∧
      ∀ η : AddChar WitnessGroup ℂ, η ∉ Δ.addSpan →
        (𝔼 σ : SigmaCube r, ‖𝔼 x ∈ witnessSet, (g σ x : ℂ) * star (η x)‖) ≤ 1 / 2 := by
  obtain ⟨r, Δ, g, hDiss, hcard, hr, hg_nn, hg_mean, hg_supp, hg_avg, hbound⟩ :=
    refined_chang_finite_abelian witnessSet witnessSet_nonempty (ε := 1 / 2) (by norm_num)
  have hmem : witnessChar ∈ Δ.addSpan := by
    by_contra hnot
    have hglob := (norm_expect_le_of_decomposition_of_unity witnessSet g hg_avg witnessChar).trans
      (hbound witnessChar hnot)
    linarith [hglob, norm_expect_witnessSet_witnessChar]
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hzero : #Δ = 0 := by omega
    rw [Finset.card_eq_zero.mp hzero, empty_addSpan, Finset.mem_singleton] at hmem
    exact witnessChar_ne_zero hmem
  have hr' : (r : ℝ) ≤ 8 * Real.log 8 := by
    rw [dens_witnessSet] at hr
    norm_num at hr
    exact hr
  exact ⟨r, Δ, g, hDiss, hcard, hr_pos, hmem, hr', hg_nn, hg_mean, hg_supp, hg_avg, hbound⟩

end ConcreteWitness

end Papers.arxiv_2605_07916
