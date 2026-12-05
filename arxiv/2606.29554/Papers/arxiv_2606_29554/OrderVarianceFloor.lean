module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Sweeney, "Optimizer Memory Makes
   Shuffle Order a First-Order Source of Fine-Tuning Noise", arXiv:2606.29554 (v1),
   https://arxiv.org/abs/2606.29554. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2606_29554.OptimizerKernels
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-Variance Floor and Permutation-Variance Expansion

Formalization of Section 3 (`thm:variance-floor`, `eq:VK`, `eq:variance-floor`), Appendix A.3
(`app:variance-floor-proof`), and Appendix C.10 (`app:floor-scope`) of John Sweeney,
*Optimizer Memory Makes Shuffle Order a First-Order Source of Fine-Tuning Noise*
(`arXiv:2606.29554v1`).

## Main declarations

- `Papers.arxiv_2606_29554.finitePopMean`, `Papers.arxiv_2606_29554.finitePopVar`,
  `Papers.arxiv_2606_29554.weightedSumContrastFactor`,
  `Papers.arxiv_2606_29554.kernelContrastFactor`, and
  `Papers.arxiv_2606_29554.permLinearStat`: Finite-population mean, variance, kernel contrast
  factor `V_K` (`eq:VK`), and weighted linear permutation statistic.
- `Papers.arxiv_2606_29554.waldWolfowitz_permVariance_eq`,
  `Papers.arxiv_2606_29554.uniformPermMeasure`,
  `Papers.arxiv_2606_29554.waldWolfowitz_variance_uniformPermMeasure`, and
  `Papers.arxiv_2606_29554.var_const_sub_permStat`: Exact finite-population
  Wald–Wolfowitz / Hoeffding permutation-variance identity (`appendix/A_proofs.tex:73-79`) and
  warmed-buffer shift invariance.
- `Papers.arxiv_2606_29554.readout_variance_exact_gen`,
  `Papers.arxiv_2606_29554.orderFluctuation_variance_exact`,
  `Papers.arxiv_2606_29554.orderFluctuation_variance_expansion`,
  `Papers.arxiv_2606_29554.regular_orderFluctuation_variance_isBigO`,
  `Papers.arxiv_2606_29554.regularOptimizerFamily_orderFluctuation_variance_isBigO`,
  `Papers.arxiv_2606_29554.orderFluctuation_variance_perturbative_lower_bound`, and
  `Papers.arxiv_2606_29554.orderFluctuation_variance_twoTerm_lower_bound`: **Theorem 2**
  (`thm:variance-floor`, `eq:variance-floor`), regular-family `O(\eta^4)` scaling (including
  direct wiring from `IsRegularOptimizerFamily`), and domain-grounded perturbative `O(\eta^2)`
  lower bounds (`app:floor-scope`).

## Source correspondence

- `sections/03_first_order.tex`: , ,
  .
- `appendix/A_proofs.tex`:  (`lines 48-93`).
- `appendix/C_additional_results.tex`:  (`line 175`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29554

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory

section FinitePopulationStats

/-- Finite-population mean `\bar f = K^{-1} \sum_{r : \mathrm{Fin}\,K} f(r)` (`eq:VK`). -/
noncomputable def finitePopMean (K : ℕ) (f : Fin K → ℝ) : ℝ :=
  (∑ r : Fin K, f r) / (K : ℝ)

theorem finitePopMean_def (K : ℕ) (f : Fin K → ℝ) :
    finitePopMean K f = (∑ r : Fin K, f r) / (K : ℝ) := by
  rfl

/-- Finite-population variance `\sigma_f^2 = K^{-1} \sum_{r : \mathrm{Fin}\,K} (f(r) - \bar f)^2`
(`sections/03_first_order.tex:33`, `appendix/A_proofs.tex:70`). -/
noncomputable def finitePopVar (K : ℕ) (f : Fin K → ℝ) : ℝ :=
  (∑ r : Fin K, (f r - finitePopMean K f) ^ 2) / (K : ℝ)

theorem finitePopVar_def (K : ℕ) (f : Fin K → ℝ) :
    finitePopVar K f = (∑ r : Fin K, (f r - finitePopMean K f) ^ 2) / (K : ℝ) := by
  rfl

/-- General weight contrast factor `V_K(a) = \sum_{r : \mathrm{Fin}\,K} (a_r - \bar a)^2`
(`appendix/A_proofs.tex:76`). -/
noncomputable def weightedSumContrastFactor {K : ℕ} (a : Fin K → ℝ) : ℝ :=
  ∑ r : Fin K, (a r - finitePopMean K a) ^ 2

theorem weightedSumContrastFactor_def {K : ℕ} (a : Fin K → ℝ) :
    weightedSumContrastFactor a = ∑ r : Fin K, (a r - finitePopMean K a) ^ 2 := by
  rfl

/-- AdamW impulse-weight contrast factor
`V_K = \sum_{r : \mathrm{Fin}\,K} (W_{r,K}^{(s,\beta)} - \bar W)^2` (`eq:VK`). -/
noncomputable def kernelContrastFactor (s : ℕ) (β : ℝ) (K : ℕ) : ℝ :=
  ∑ r : Fin K,
    (adamWKernel s β r.1 K - finitePopMean K (fun i => adamWKernel s β i.1 K)) ^ 2

theorem kernelContrastFactor_def (s : ℕ) (β : ℝ) (K : ℕ) :
    kernelContrastFactor s β K =
      ∑ r : Fin K,
        (adamWKernel s β r.1 K - finitePopMean K (fun i => adamWKernel s β i.1 K)) ^ 2 := by
  rfl

/-- Weighted linear permutation statistic
`T_a(\sigma) = \sum_{r : \mathrm{Fin}\,K} a_r \phi_{\sigma(r)}` (`appendix/A_proofs.tex:74`). -/
def permLinearStat (K : ℕ) (a φ : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) : ℝ :=
  ∑ r : Fin K, a r * φ (σ r)

theorem permLinearStat_def (K : ℕ) (a φ : Fin K → ℝ) (σ : Equiv.Perm (Fin K)) :
    permLinearStat K a φ σ = ∑ r : Fin K, a r * φ (σ r) := by
  rfl

/-- Centered deviations from the finite-population mean sum to zero for `1 \le K`. -/
theorem sum_sub_finitePopMean {K : ℕ} (hK : 1 ≤ K) (f : Fin K → ℝ) :
    ∑ r : Fin K, (f r - finitePopMean K f) = 0 := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [finitePopMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Expansion of `weightedSumContrastFactor` as `\sum_r a_r^2 - (\sum_r a_r)^2 / K`. -/
theorem weightedSumContrastFactor_eq_sum_sq_sub {K : ℕ} (hK : 1 ≤ K) (a : Fin K → ℝ) :
    weightedSumContrastFactor a =
      (∑ r : Fin K, a r ^ 2) - (∑ r : Fin K, a r) ^ 2 / (K : ℝ) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold weightedSumContrastFactor finitePopMean
  have hexp : ∀ r : Fin K, (a r - (∑ i : Fin K, a i) / (K : ℝ)) ^ 2 =
      a r ^ 2 - 2 * ((∑ i : Fin K, a i) / (K : ℝ)) * a r +
        ((∑ i : Fin K, a i) / (K : ℝ)) ^ 2 := fun r => by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- Sum of squared deviations equals `K * finitePopVar K f`. -/
theorem sum_sq_sub_finitePopMean_eq {K : ℕ} (hK : 1 ≤ K) (f : Fin K → ℝ) :
    ∑ r : Fin K, (f r - finitePopMean K f) ^ 2 = (K : ℝ) * finitePopVar K f := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold finitePopVar
  field_simp

/-- Upper bound `weightedSumContrastFactor a \le \sum_r a_r^2` for `1 \le K`. -/
theorem weightedSumContrastFactor_le_sum_sq {K : ℕ} (hK : 1 ≤ K) (a : Fin K → ℝ) :
    weightedSumContrastFactor a ≤ ∑ r : Fin K, a r ^ 2 := by
  rw [weightedSumContrastFactor_eq_sum_sq_sub hK]
  have hnonneg : 0 ≤ (∑ r : Fin K, a r) ^ 2 / (K : ℝ) :=
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  linarith

/-- `kernelContrastFactor` coincides with `weightedSumContrastFactor` applied to
`adamWKernel s \beta \cdot K`. -/
theorem kernelContrastFactor_eq (s : ℕ) (β : ℝ) (K : ℕ) :
    kernelContrastFactor s β K =
      weightedSumContrastFactor (fun r : Fin K => adamWKernel s β r.1 K) := by
  unfold kernelContrastFactor weightedSumContrastFactor
  rfl

/-- Nonnegativity of `finitePopVar`. -/
theorem finitePopVar_nonneg (K : ℕ) (f : Fin K → ℝ) : 0 ≤ finitePopVar K f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- Nonnegativity of `weightedSumContrastFactor`. -/
theorem weightedSumContrastFactor_nonneg {K : ℕ} (a : Fin K → ℝ) :
    0 ≤ weightedSumContrastFactor a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Nonnegativity of `kernelContrastFactor`. -/
theorem kernelContrastFactor_nonneg (s : ℕ) (β : ℝ) (K : ℕ) :
    0 ≤ kernelContrastFactor s β K :=
  weightedSumContrastFactor_nonneg _

end FinitePopulationStats

section PermutationVariance

private lemma card_perm_apply_eq (K : ℕ) (r i : Fin K) :
    K * (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = i)).card = K.factorial := by
  classical
  have heq : ∀ a b : Fin K,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = a)).card =
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = b)).card := fun a b =>
    Finset.card_bij (fun σ _ => Equiv.swap a b * σ)
      (fun σ hσ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.coe_mul,
          Function.comp_apply] at hσ ⊢
        rw [hσ, Equiv.swap_apply_left])
      (fun _ _ _ _ h => (Equiv.mulLeft (Equiv.swap a b)).injective h)
      (fun τ hτ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        exact ⟨Equiv.swap a b * τ, by simp [hτ], by ext x; simp⟩)
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin K))).card =
      ∑ a ∈ (Finset.univ : Finset (Fin K)),
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = a)).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
  simp_rw [heq _ i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    at hpart
  exact hpart.symm

private lemma sum_perm_apply {K : ℕ} (hK : 1 ≤ K) (r : Fin K) (f : Fin K → ℝ) :
    ∑ σ : Equiv.Perm (Fin K), f (σ r) =
      ((K.factorial : ℝ) / (K : ℝ)) * ∑ i : Fin K, f i := by
  classical
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin K) => σ r)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  have hterm : ∀ i : Fin K,
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = i), f (σ r)) =
        ((K.factorial : ℝ) / (K : ℝ)) * f i := fun i => by
    have hcongr :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = i), f (σ r) =
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = i)).card : ℝ) * f i := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    have hcardR : (K : ℝ) *
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = i)).card : ℝ) =
        (K.factorial : ℝ) := by exact_mod_cast card_perm_apply_eq K r i
    have hcard : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = i)).card : ℝ) =
        (K.factorial : ℝ) / (K : ℝ) := (eq_div_iff hK0).mpr (by linarith)
    rw [hcongr, hcard]
  simp_rw [hterm, ← Finset.mul_sum]

private lemma exists_perm_pair_of_ne {K : ℕ} {i j i' j' : Fin K} (hij : i ≠ j) (hij' : i' ≠ j') :
    ∃ τ : Equiv.Perm (Fin K), τ i = i' ∧ τ j = j' := by
  let τ₁ := Equiv.swap i i'
  have h1j_ne : τ₁ j ≠ i' := by
    rw [← (Equiv.swap_apply_left i i' : τ₁ i = i')]
    exact τ₁.injective.ne hij.symm
  exact ⟨Equiv.swap (τ₁ j) j' * τ₁, by
    simp [τ₁, Equiv.swap_apply_of_ne_of_ne h1j_ne.symm hij'], by simp [τ₁]⟩

private lemma card_perm_pair_eq {K : ℕ} {r t : Fin K} (hrt : r ≠ t) {i j : Fin K} (hij : i ≠ j) :
    K * (K - 1) *
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = i ∧ σ t = j)).card =
      K.factorial := by
  classical
  let F : Fin K × Fin K → Finset (Equiv.Perm (Fin K)) :=
    fun p => Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => (σ r, σ t) = p)
  have heq : ∀ p q : Fin K × Fin K, p.1 ≠ p.2 → q.1 ≠ q.2 → (F p).card = (F q).card := by
    intro p q hp hq
    rcases exists_perm_pair_of_ne hp hq with ⟨τ, hτ1, hτ2⟩
    refine Finset.card_bij (fun σ _ => τ * σ)
      ?_ (fun _ _ _ _ h => (Equiv.mulLeft τ).injective h) ?_
    · intro σ hσ
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff,
        Equiv.Perm.coe_mul, Function.comp_apply] at hσ ⊢
      exact ⟨by rw [hσ.1, hτ1], by rw [hσ.2, hτ2]⟩
    · intro σ' hσ'
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hσ'
      refine ⟨τ⁻¹ * σ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, Prod.ext ?_ ?_⟩,
        by ext x; simp⟩
      · simp [hσ'.1, ← hτ1]
      · simp [hσ'.2, ← hτ2]
  let off : Finset (Fin K × Fin K) := Finset.univ.offDiag
  have hpart : (Finset.univ : Finset (Equiv.Perm (Fin K))).card = ∑ p ∈ off, (F p).card :=
    Finset.card_eq_sum_card_fiberwise fun σ _ => Finset.mem_coe.mpr
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, σ.injective.ne hrt⟩)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
  have hsum_const : ∑ p ∈ off, (F p).card = off.card * (F (i, j)).card := by
    rw [Finset.sum_congr rfl fun p hp => heq p (i, j) (Finset.mem_offDiag.mp hp).2.2 hij,
      Finset.sum_const, smul_eq_mul]
  have hoff_card : off.card = K * (K - 1) := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]
  have hFij : F (i, j) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = i ∧ σ t = j) := by
    ext σ; simp [F, Prod.ext_iff]
  rw [hpart, hsum_const, hoff_card, hFij]

private lemma sum_perm_pair_apply {K : ℕ} (hK : 2 ≤ K) {r t : Fin K} (hrt : r ≠ t)
    (g : Fin K → Fin K → ℝ) :
    ∑ σ : Equiv.Perm (Fin K), g (σ r) (σ t) =
      ((K.factorial : ℝ) / ((K : ℝ) * ((K : ℝ) - 1))) *
        ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag, g p.1 p.2 := by
  classical
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKm1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  let off : Finset (Fin K × Fin K) := Finset.univ.offDiag
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin K) => (σ r, σ t))
    (t := off) fun σ _ => Finset.mem_coe.mpr
      (Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, σ.injective.ne hrt⟩)]
  have hterm : ∀ p ∈ off,
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => (σ r, σ t) = p), g (σ r) (σ t)) =
        ((K.factorial : ℝ) / ((K : ℝ) * ((K : ℝ) - 1))) * g p.1 p.2 := fun p hp => by
    rw [show Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => (σ r, σ t) = p) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = p.1 ∧ σ t = p.2) by
        ext σ; simp [Prod.ext_iff]]
    have hcongr :
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin K) => σ r = p.1 ∧ σ t = p.2),
          g (σ r) (σ t) =
          ((Finset.univ.filter (fun σ : Equiv.Perm (Fin K) =>
            σ r = p.1 ∧ σ t = p.2)).card : ℝ) * g p.1 p.2 := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun σ hσ => by
        rcases (Finset.mem_filter.mp hσ).2 with ⟨hr, ht⟩; rw [hr, ht]
    have hcardR : (K : ℝ) * ((K : ℝ) - 1) *
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin K) =>
          σ r = p.1 ∧ σ t = p.2)).card : ℝ) = (K.factorial : ℝ) := by
      have hcast : ((K * (K - 1) * (Finset.univ.filter (fun σ : Equiv.Perm (Fin K) =>
          σ r = p.1 ∧ σ t = p.2)).card : ℕ) : ℝ) = (K.factorial : ℝ) := by
        exact_mod_cast card_perm_pair_eq hrt (Finset.mem_offDiag.mp hp).2.2
      have hsub : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - (1 : ℕ) := Nat.cast_sub (by omega : 1 ≤ K)
      push_cast at hcast
      rwa [show ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 by simpa using hsub] at hcast
    have hcard : ((Finset.univ.filter (fun σ : Equiv.Perm (Fin K) =>
        σ r = p.1 ∧ σ t = p.2)).card : ℝ) = (K.factorial : ℝ) / ((K : ℝ) * ((K : ℝ) - 1)) :=
      (eq_div_iff (mul_ne_zero hK0 hKm1)).mpr (by linarith)
    rw [hcongr, hcard]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- Exact permutation-orbit mean of the weighted linear statistic `permLinearStat K a \phi`
(`appendix/A_proofs.tex:68-70`). -/
theorem mean_permLinearStat {K : ℕ} (hK : 1 ≤ K) (a φ : Fin K → ℝ) :
    (∑ σ : Equiv.Perm (Fin K), permLinearStat K a φ σ) / (K.factorial : ℝ) =
      (K : ℝ) * finitePopMean K a * finitePopMean K φ := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  unfold permLinearStat finitePopMean
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin K, (∑ σ : Equiv.Perm (Fin K), a r * φ (σ r)) =
      a r * (((K.factorial : ℝ) / (K : ℝ)) * ∑ i : Fin K, φ i) := fun r => by
    rw [← Finset.mul_sum, sum_perm_apply hK r φ]
  simp_rw [hinner]
  rw [← Finset.sum_mul]
  field_simp

/-- Marginal finite-population variance of `\phi(\sigma(r))` over `Equiv.Perm (Fin K)`
(`sections/03_first_order.tex:53`, `appendix/A_proofs.tex:69`). -/
theorem var_perm_coord {K : ℕ} (hK : 1 ≤ K) (φ : Fin K → ℝ) (r : Fin K) :
    (∑ σ : Equiv.Perm (Fin K), (φ (σ r) - finitePopMean K φ) ^ 2) / (K.factorial : ℝ) =
      finitePopVar K φ := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  rw [sum_perm_apply hK r (fun i => (φ i - finitePopMean K φ) ^ 2)]
  unfold finitePopVar; field_simp

/-- Off-diagonal finite-population covariance of `\phi(\sigma(r))` and `\phi(\sigma(t))`
(`r \ne t`) over `Equiv.Perm (Fin K)`:
`\mathrm{Cov}(\phi_{\sigma(r)}, \phi_{\sigma(t)}) = -\sigma_\phi^2 / (K - 1)`
(`sections/03_first_order.tex:53`, `appendix/A_proofs.tex:72`). -/
theorem cov_perm_coord {K : ℕ} (hK : 2 ≤ K) (φ : Fin K → ℝ) {r t : Fin K} (hrt : r ≠ t) :
    (∑ σ : Equiv.Perm (Fin K),
        (φ (σ r) - finitePopMean K φ) * (φ (σ t) - finitePopMean K φ)) / (K.factorial : ℝ) =
      -finitePopVar K φ / ((K : ℝ) - 1) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKm1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hfac0 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  let ψ : Fin K → ℝ := fun i => φ i - finitePopMean K φ
  have hψ_sum : ∑ j : Fin K, ψ j = 0 := sum_sub_finitePopMean (by omega) φ
  have hψ_sq : ∑ i : Fin K, ψ i ^ 2 = (K : ℝ) * finitePopVar K φ :=
    sum_sq_sub_finitePopMean_eq (by omega) φ
  rw [sum_perm_pair_apply hK hrt (fun i j => ψ i * ψ j)]
  have hdouble : ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag, ψ p.1 * ψ p.2 =
      -(K : ℝ) * finitePopVar K φ := by
    have hsplit : ∑ p ∈ (Finset.univ : Finset (Fin K)).diag, ψ p.1 * ψ p.2 +
        ∑ p ∈ (Finset.univ : Finset (Fin K)).offDiag, ψ p.1 * ψ p.2 =
        ∑ p ∈ Finset.univ ×ˢ (Finset.univ : Finset (Fin K)), ψ p.1 * ψ p.2 := by
      rw [← Finset.sum_union (Finset.disjoint_diag_offDiag Finset.univ),
        Finset.diag_union_offDiag]
    rw [Finset.sum_diag, Finset.sum_product] at hsplit
    simp_rw [← Finset.mul_sum, hψ_sum, mul_zero, Finset.sum_const_zero] at hsplit
    have hdiag : ∑ i : Fin K, ψ i * ψ i = (K : ℝ) * finitePopVar K φ := by
      simpa [sq] using hψ_sq
    linarith
  rw [hdouble]; field_simp

/-- **Wald–Wolfowitz / Hoeffding permutation-variance identity** (`appendix/A_proofs.tex:74-79`):
For `2 \le K`, the finite-population variance of `permLinearStat K a \phi` over `Equiv.Perm (Fin K)`
equals `\frac{K}{K - 1} \sigma_\phi^2 \sum_{r : \mathrm{Fin}\,K} (a_r - \bar a)^2`. -/
theorem waldWolfowitz_permVariance_eq {K : ℕ} (hK : 2 ≤ K) (a φ : Fin K → ℝ) :
    (∑ σ : Equiv.Perm (Fin K),
        (permLinearStat K a φ σ -
          (∑ τ : Equiv.Perm (Fin K), permLinearStat K a φ τ) / (K.factorial : ℝ)) ^ 2) /
        (K.factorial : ℝ) =
      (K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * weightedSumContrastFactor a := by
  classical
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKm1 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hfac0 : (K.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero K)
  let ψ : Fin K → ℝ := fun i => φ i - finitePopMean K φ
  rw [mean_permLinearStat (by omega) a φ]
  have hdiff : ∀ σ : Equiv.Perm (Fin K),
      permLinearStat K a φ σ - (K : ℝ) * finitePopMean K a * finitePopMean K φ =
        ∑ r : Fin K, a r * ψ (σ r) := fun σ => by
    unfold permLinearStat finitePopMean
    have hconst : (K : ℝ) * ((∑ r : Fin K, a r) / (K : ℝ)) * ((∑ i : Fin K, φ i) / (K : ℝ)) =
        ∑ r : Fin K, a r * ((∑ i : Fin K, φ i) / (K : ℝ)) := by
      rw [← Finset.sum_mul]; field_simp
    rw [hconst, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun r _ => by dsimp [ψ, finitePopMean]; ring
  simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
  have hswap : (∑ σ : Equiv.Perm (Fin K),
        ∑ r : Fin K, ∑ t : Fin K, a r * ψ (σ r) * (a t * ψ (σ t))) =
      ∑ r : Fin K, ∑ t : Fin K, a r * a t * ∑ σ : Equiv.Perm (Fin K), ψ (σ r) * ψ (σ t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
  rw [hswap, Finset.sum_div]
  have hrt_split : ∀ r : Fin K,
      (∑ t : Fin K, a r * a t * ∑ σ : Equiv.Perm (Fin K), ψ (σ r) * ψ (σ t)) /
          (K.factorial : ℝ) =
        a r ^ 2 * finitePopVar K φ +
          (∑ t ∈ Finset.univ.erase r, a r * a t) *
            (-finitePopVar K φ / ((K : ℝ) - 1)) := fun r => by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), add_div, Finset.sum_div]
    congr 1
    · have hdiag : (∑ σ : Equiv.Perm (Fin K), ψ (σ r) * ψ (σ r)) / (K.factorial : ℝ) =
          finitePopVar K φ := by simpa [ψ, sq] using var_perm_coord (by omega) φ r
      rw [mul_div_assoc, sq, hdiag]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [mul_div_assoc, cov_perm_coord hK φ (Finset.mem_erase.mp ht).1.symm]
  simp_rw [hrt_split, Finset.sum_add_distrib, ← Finset.sum_mul]
  have hoff_sum : ∑ r : Fin K, ∑ t ∈ Finset.univ.erase r, a r * a t =
      (∑ r : Fin K, a r) ^ 2 - ∑ r : Fin K, a r ^ 2 := by
    have herase : ∀ r : Fin K,
        ∑ t ∈ Finset.univ.erase r, a r * a t = a r * (∑ t : Fin K, a t) - a r ^ 2 := fun r => by
      rw [← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ r)]; ring
    simp_rw [herase, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  rw [hoff_sum, weightedSumContrastFactor_eq_sum_sq_sub (by omega)]
  field_simp; ring

/-- Uniform probability measure on `Equiv.Perm (Fin K)` equipped with the discrete measurable
space (`sections/03_first_order.tex:43`). -/
noncomputable def uniformPermMeasure (K : ℕ) : @Measure (Equiv.Perm (Fin K)) ⊤ :=
  @MeasureTheory.Measure.uniformOfFinset (Equiv.Perm (Fin K)) ⊤ Finset.univ

theorem uniformPermMeasure_def (K : ℕ) :
    uniformPermMeasure K =
      @MeasureTheory.Measure.uniformOfFinset (Equiv.Perm (Fin K)) ⊤ Finset.univ := by
  rfl

/-- `uniformPermMeasure K` is a probability measure for every `K : ℕ`. -/
theorem uniformPermMeasure_isProbabilityMeasure (K : ℕ) :
    @IsProbabilityMeasure (Equiv.Perm (Fin K)) ⊤ (uniformPermMeasure K) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin K)) := ⟨fun _ => trivial⟩
  refine ⟨?_⟩
  rw [uniformPermMeasure, MeasureTheory.Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self
    (by simp [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_ne_zero])
    (ENNReal.natCast_ne_top _)

/-- Expectation under `uniformPermMeasure K` equals the finite-population average over
`Equiv.Perm (Fin K)`. -/
theorem integral_uniformPermMeasure (K : ℕ) (f : Equiv.Perm (Fin K) → ℝ) :
    @MeasureTheory.integral (Equiv.Perm (Fin K)) ℝ _ _ ⊤ (uniformPermMeasure K) f =
      (∑ σ : Equiv.Perm (Fin K), f σ) / (K.factorial : ℝ) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin K)) := ⟨fun _ => trivial⟩
  have _ : IsProbabilityMeasure (uniformPermMeasure K) :=
    uniformPermMeasure_isProbabilityMeasure K
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ σ : Equiv.Perm (Fin K),
      (uniformPermMeasure K).real {σ} = (K.factorial : ℝ)⁻¹ := fun σ => by
    rw [measureReal_def, uniformPermMeasure, MeasureTheory.Measure.uniformOfFinset_apply_singleton]
    simp [Fintype.card_perm, Fintype.card_fin, ENNReal.toReal_inv]
  simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum]; ring

/-- Measure-theoretic `ProbabilityTheory.variance` under `uniformPermMeasure K` equals the
finite-population variance over `Equiv.Perm (Fin K)`. -/
theorem variance_uniformPermMeasure (K : ℕ) (f : Equiv.Perm (Fin K) → ℝ) :
    @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤ f (uniformPermMeasure K) =
      (∑ σ : Equiv.Perm (Fin K),
        (f σ - (∑ τ : Equiv.Perm (Fin K), f τ) / (K.factorial : ℝ)) ^ 2) / (K.factorial : ℝ) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  have hmeas : Measurable f := fun _ _ => trivial
  rw [variance_eq_integral hmeas.aemeasurable, integral_uniformPermMeasure,
    integral_uniformPermMeasure]

/-- **Wald–Wolfowitz / Hoeffding identity for `ProbabilityTheory.variance`** (`eq:variance-floor`,
`appendix/A_proofs.tex:74-79`). -/
theorem waldWolfowitz_variance_uniformPermMeasure {K : ℕ} (hK : 2 ≤ K) (a φ : Fin K → ℝ) :
    @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤ (permLinearStat K a φ)
        (uniformPermMeasure K) =
      (K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * weightedSumContrastFactor a := by
  rw [variance_uniformPermMeasure, waldWolfowitz_permVariance_eq hK]

/-- **Warmed-buffer shift invariance** (`sections/03_first_order.tex:18`,
`appendix/A_proofs.tex:64-66`): Subtracting the word-independent warmed-buffer term
`A_K \langle g_E, P_0 m_0 \rangle` leaves the permutation variance unchanged. -/
theorem var_const_sub_permStat (K : ℕ) (c₀ : ℝ) (a φ : Fin K → ℝ) :
    @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
        (fun σ => c₀ - permLinearStat K a φ σ) (uniformPermMeasure K) =
      @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
        (permLinearStat K a φ) (uniformPermMeasure K) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  have _ : IsProbabilityMeasure (uniformPermMeasure K) := uniformPermMeasure_isProbabilityMeasure K
  have hmeas : Measurable (permLinearStat K a φ) := fun _ _ => trivial
  exact variance_const_sub hmeas.aestronglyMeasurable c₀

end PermutationVariance

section VarianceFloorExpansion

private lemma memLp_two_of_finite_top {Ω : Type*} [Finite Ω]
    {μ : @Measure Ω ⊤} [IsFiniteMeasure μ] (f : Ω → ℝ) :
    let _ : MeasurableSpace Ω := ⊤
    MemLp f 2 μ := by
  let _ : MeasurableSpace Ω := ⊤
  have hmeas : Measurable f := fun _ _ => trivial
  obtain ⟨C, hC⟩ := Finite.exists_le (fun ω => ‖f ω‖)
  exact MemLp.of_bound hmeas.aestronglyMeasurable C (ae_of_all μ hC)

/-- General exact quadratic-cubic variance expansion for a permutation readout
`readout \eta \sigma =`
`\eta (c_0 - \sum_r a_r \phi_{\sigma(r)}) + \eta^2 Q(\sigma) + \eta^3 R(\eta, \sigma)`
for `2 \le K` (`appendix/A_proofs.tex:74-85`). -/
theorem readout_variance_exact_gen {K : ℕ} (hK : 2 ≤ K) (c₀ : ℝ)
    (a φ : Fin K → ℝ) (Q : Equiv.Perm (Fin K) → ℝ) (R : ℝ → Equiv.Perm (Fin K) → ℝ)
    (readout : ℝ → Equiv.Perm (Fin K) → ℝ)
    (hread : ∀ η σ, readout η σ =
      η * (c₀ - permLinearStat K a φ σ) + η ^ 2 * Q σ + η ^ 3 * R η σ) (η : ℝ) :
    let m : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
    let μ := uniformPermMeasure K
    let L : Equiv.Perm (Fin K) → ℝ := fun σ => c₀ - permLinearStat K a φ σ
    @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (readout η) μ =
      η ^ 2 * ((K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * weightedSumContrastFactor a) +
        2 * η ^ 3 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m L Q μ +
        η ^ 4 * (@ProbabilityTheory.variance (Equiv.Perm (Fin K)) m Q μ +
          2 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m L (R η) μ +
          2 * η * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m Q (R η) μ +
          η ^ 2 * @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (R η) μ) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  let μ := uniformPermMeasure K
  have _ : IsProbabilityMeasure μ := uniformPermMeasure_isProbabilityMeasure K
  let L : Equiv.Perm (Fin K) → ℝ := fun σ => c₀ - permLinearStat K a φ σ
  have hL_mem : MemLp L 2 μ := memLp_two_of_finite_top L
  have hQ_mem : MemLp Q 2 μ := memLp_two_of_finite_top Q
  have hR_mem : MemLp (R η) 2 μ := memLp_two_of_finite_top (R η)
  have hread_eq : readout η =
      (fun σ => η * L σ + η ^ 2 * Q σ) + (fun σ => η ^ 3 * R η σ) := by
    ext σ; exact hread η σ
  have h1_mem : MemLp (fun σ => η * L σ + η ^ 2 * Q σ) 2 μ :=
    (hL_mem.const_mul η).add (hQ_mem.const_mul (η ^ 2))
  have h2_mem : MemLp (fun σ => η ^ 3 * R η σ) 2 μ := hR_mem.const_mul (η ^ 3)
  have hvarL : Var[L; μ] =
      (K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * weightedSumContrastFactor a := by
    dsimp [L, μ]
    rw [var_const_sub_permStat, waldWolfowitz_variance_uniformPermMeasure hK]
  have hlin_eq : (fun σ => η * L σ + η ^ 2 * Q σ) =
      (fun σ => η * L σ) + (fun σ => η ^ 2 * Q σ) := rfl
  have hcov_split : cov[fun σ => η * L σ + η ^ 2 * Q σ, fun σ => η ^ 3 * R η σ; μ] =
      η ^ 4 * cov[L, R η; μ] + η ^ 5 * cov[Q, R η; μ] := by
    rw [hlin_eq, covariance_add_left (hL_mem.const_mul η) (hQ_mem.const_mul (η ^ 2)) h2_mem,
      covariance_const_mul_left, covariance_const_mul_right,
      covariance_const_mul_left, covariance_const_mul_right]
    ring
  change Var[readout η; μ] =
    η ^ 2 * ((K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * weightedSumContrastFactor a) +
      2 * η ^ 3 * cov[L, Q; μ] +
      η ^ 4 * (Var[Q; μ] + 2 * cov[L, R η; μ] + 2 * η * cov[Q, R η; μ] +
        η ^ 2 * Var[R η; μ])
  rw [hread_eq, variance_add h1_mem h2_mem,
    variance_fun_add (hL_mem.const_mul η) (hQ_mem.const_mul (η ^ 2)),
    variance_const_mul, variance_const_mul, variance_const_mul,
    covariance_const_mul_left, covariance_const_mul_right, hcov_split, hvarL]
  ring

/-- **Theorem 2 (exact algebraic variance expansion)** (`thm:variance-floor`, `eq:variance-floor`,
`appendix/A_proofs.tex:55-85`): For `2 \le K`, expanding the scalar readout
`\langle g_E, \theta_K(\sigma) - \theta_0 \rangle =`
`\eta L(\sigma) + \eta^2 Q(\sigma) + \eta^3 R(\eta, \sigma)` with
`L(\sigma) = c_0 - \sum_{r : \mathrm{Fin}\,K} W_{r,K}^{(s,\beta)} \phi_{\sigma(r)}` yields
`\mathrm{Var}_\sigma = \eta^2 \frac{K}{K-1} \sigma_\phi^2 V_K +`
`2\eta^3 \mathrm{Cov}(L, Q) + \eta^4 \mathcal{R}_K(\eta)`. -/
theorem orderFluctuation_variance_exact {K s : ℕ} (hK : 2 ≤ K) (β c₀ : ℝ)
    (φ : Fin K → ℝ) (Q : Equiv.Perm (Fin K) → ℝ) (R : ℝ → Equiv.Perm (Fin K) → ℝ)
    (readout : ℝ → Equiv.Perm (Fin K) → ℝ)
    (hread : ∀ η σ, readout η σ =
      η * (c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ) +
        η ^ 2 * Q σ + η ^ 3 * R η σ) (η : ℝ) :
    let m : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
    let μ := uniformPermMeasure K
    let L : Equiv.Perm (Fin K) → ℝ :=
      fun σ => c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ
    @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (readout η) μ =
      η ^ 2 * ((K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * kernelContrastFactor s β K) +
        2 * η ^ 3 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m L Q μ +
        η ^ 4 * (@ProbabilityTheory.variance (Equiv.Perm (Fin K)) m Q μ +
          2 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m L (R η) μ +
          2 * η * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m Q (R η) μ +
          η ^ 2 * @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (R η) μ) := by
  simpa [kernelContrastFactor_eq] using
    readout_variance_exact_gen hK c₀ (fun r => adamWKernel s β r.1 K) φ Q R readout hread η

private lemma abs_sub_integral_le_two_mul {Ω : Type*} [Finite Ω]
    {μ : @Measure Ω ⊤} [IsProbabilityMeasure μ] (V : Ω → ℝ) {C : ℝ}
    (hV : ∀ ω, |V ω| ≤ C) (ω : Ω) :
    let _ : MeasurableSpace Ω := ⊤
    |V ω - μ[V]| ≤ 2 * C := by
  let _ : MeasurableSpace Ω := ⊤
  have hV_int : Integrable V μ := (memLp_two_of_finite_top V).integrable one_le_two
  have hmeanV : |μ[V]| ≤ C := by
    calc |∫ ω', V ω' ∂μ| ≤ ∫ ω', |V ω'| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω', C ∂μ := integral_mono hV_int.abs (integrable_const C) hV
      _ = C := by simp
  calc |V ω - μ[V]| ≤ |V ω| + |μ[V]| := abs_sub _ _
    _ ≤ C + C := add_le_add (hV ω) hmeanV
    _ = 2 * C := by ring

private lemma abs_cov_le_of_uniform_bound {Ω : Type*} [Finite Ω]
    {μ : @Measure Ω ⊤} [IsProbabilityMeasure μ] (U V : Ω → ℝ) {C : ℝ}
    (hV : ∀ ω, |V ω| ≤ C) :
    let _ : MeasurableSpace Ω := ⊤
    |cov[U, V; μ]| ≤ (∫ ω, |U ω - μ[U]| ∂μ) * (2 * C) := by
  let _ : MeasurableSpace Ω := ⊤
  have hU_mem : MemLp U 2 μ := memLp_two_of_finite_top U
  have hV_mem : MemLp V 2 μ := memLp_two_of_finite_top V
  have hcentU_int : Integrable (fun ω => |U ω - μ[U]|) μ :=
    ((hU_mem.integrable one_le_two).sub (integrable_const _)).abs
  have hprod_int : Integrable (fun ω => |U ω - μ[U]| * |V ω - μ[V]|) μ :=
    ((hU_mem.sub (memLp_const _)).integrable_mul (hV_mem.sub (memLp_const _))).abs.congr
      (ae_of_all μ fun ω => abs_mul _ _)
  rw [covariance]
  calc |∫ ω, (U ω - μ[U]) * (V ω - μ[V]) ∂μ|
      ≤ ∫ ω, |(U ω - μ[U]) * (V ω - μ[V])| ∂μ := abs_integral_le_integral_abs
    _ = ∫ ω, |U ω - μ[U]| * |V ω - μ[V]| ∂μ := by simp_rw [abs_mul]
    _ ≤ ∫ ω, |U ω - μ[U]| * (2 * C) ∂μ :=
        integral_mono hprod_int (hcentU_int.mul_const _) fun ω =>
          mul_le_mul_of_nonneg_left (abs_sub_integral_le_two_mul V hV ω) (abs_nonneg _)
    _ = (∫ ω, |U ω - μ[U]| ∂μ) * (2 * C) := integral_mul_const _ _

private lemma var_le_of_uniform_bound {Ω : Type*} [Finite Ω]
    {μ : @Measure Ω ⊤} [IsProbabilityMeasure μ] (V : Ω → ℝ) {C : ℝ}
    (hV : ∀ ω, |V ω| ≤ C) :
    let _ : MeasurableSpace Ω := ⊤
    Var[V; μ] ≤ (2 * C) ^ 2 := by
  let _ : MeasurableSpace Ω := ⊤
  have hV_mem : MemLp V 2 μ := memLp_two_of_finite_top V
  have hV_cent : ∀ ω, (V ω - μ[V]) ^ 2 ≤ (2 * C) ^ 2 := fun ω => by
    have hsq : |V ω - μ[V]| ^ 2 ≤ (2 * C) ^ 2 := by
      gcongr; exact abs_sub_integral_le_two_mul V hV ω
    simpa [sq_abs] using hsq
  have hsq_int : Integrable (fun ω => (V ω - μ[V]) ^ 2) μ := by
    have hm := (hV_mem.sub (memLp_const (μ[V]))).integrable_mul (hV_mem.sub (memLp_const (μ[V])))
    exact hm.congr (ae_of_all μ fun ω => by dsimp [Pi.mul_apply, Pi.sub_apply]; ring)
  rw [variance_eq_integral hV_mem.aemeasurable]
  calc ∫ ω, (V ω - μ[V]) ^ 2 ∂μ
      ≤ ∫ _ω, (2 * C) ^ 2 ∂μ := integral_mono hsq_int (integrable_const _) hV_cent
    _ = (2 * C) ^ 2 := by simp

private lemma remainder_comb_abs_le {vq bL bQ vR cL cQ η CR : ℝ}
    (hvq : 0 ≤ vq) (hvr : 0 ≤ vR) (hη : |η| ≤ 1)
    (hcL : |cL| ≤ bL) (hcQ : |cQ| ≤ bQ) (hvR : vR ≤ (2 * CR) ^ 2) :
    |vq + 2 * cL + 2 * η * cQ + η ^ 2 * vR| ≤ vq + 2 * bL + 2 * bQ + (2 * CR) ^ 2 := by
  have hη_sq : η ^ 2 ≤ 1 := by nlinarith [abs_nonneg η, sq_abs η]
  have habs2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
  have h1 : 2 * |η| * |cQ| ≤ 2 * bQ := by
    have hQ_nn : 0 ≤ |cQ| := abs_nonneg _
    calc 2 * |η| * |cQ| ≤ 2 * 1 * bQ := mul_le_mul (by linarith) hcQ hQ_nn (by positivity)
      _ = 2 * bQ := by ring
  have h2 : η ^ 2 * vR ≤ (2 * CR) ^ 2 := by
    calc η ^ 2 * vR ≤ 1 * (2 * CR) ^ 2 := mul_le_mul hη_sq hvR hvr zero_le_one
      _ = (2 * CR) ^ 2 := one_mul _
  calc |vq + 2 * cL + 2 * η * cQ + η ^ 2 * vR|
      ≤ |vq + 2 * cL + 2 * η * cQ| + |η ^ 2 * vR| := abs_add_le _ _
    _ ≤ |vq + 2 * cL| + |2 * η * cQ| + |η ^ 2 * vR| := by
        linarith [abs_add_le (vq + 2 * cL) (2 * η * cQ)]
    _ ≤ |vq| + |2 * cL| + |2 * η * cQ| + |η ^ 2 * vR| := by
        linarith [abs_add_le vq (2 * cL)]
    _ = vq + 2 * |cL| + 2 * |η| * |cQ| + η ^ 2 * vR := by
        rw [abs_of_nonneg hvq, abs_mul 2 cL, habs2, abs_mul (2 * η) cQ, abs_mul 2 η, habs2,
          abs_mul (η ^ 2) vR, abs_of_nonneg (sq_nonneg η), abs_of_nonneg hvr]
    _ ≤ vq + 2 * bL + 2 * bQ + (2 * CR) ^ 2 := by linarith

private lemma readout_rem_isBigO {K : ℕ} (L Q : Equiv.Perm (Fin K) → ℝ)
    (R : ℝ → Equiv.Perm (Fin K) → ℝ)
    (hR : ∃ η₀ > 0, ∃ C_R ≥ 0, ∀ η, |η| ≤ η₀ → ∀ σ, |R η σ| ≤ C_R) :
    let m : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
    let μ := uniformPermMeasure K
    (fun η : ℝ => η ^ 4 * (@ProbabilityTheory.variance (Equiv.Perm (Fin K)) m Q μ +
      2 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m L (R η) μ +
      2 * η * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m Q (R η) μ +
      η ^ 2 * @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (R η) μ)) =O[nhds 0]
      fun η : ℝ => η ^ 4 := by
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  let μ := uniformPermMeasure K
  have _ : IsProbabilityMeasure μ := uniformPermMeasure_isProbabilityMeasure K
  rcases hR with ⟨η₀, hη₀, C_R, _hCR, hR_bd⟩
  let bL : ℝ := (∫ ω, |L ω - μ[L]| ∂μ) * (2 * C_R)
  let bQ : ℝ := (∫ ω, |Q ω - μ[Q]| ∂μ) * (2 * C_R)
  let M : ℝ := Var[Q; μ] + 2 * bL + 2 * bQ + (2 * C_R) ^ 2
  rw [Asymptotics.isBigO_iff]
  refine ⟨M, ?_⟩
  have hnhds : Set.Icc (-min η₀ 1) (min η₀ 1) ∈ nhds (0 : ℝ) :=
    Icc_mem_nhds (by linarith [lt_min hη₀ zero_lt_one]) (lt_min hη₀ zero_lt_one)
  filter_upwards [hnhds] with η hη
  have habs_η : |η| ≤ min η₀ 1 := abs_le.mpr ⟨hη.1, hη.2⟩
  have hη_le0 : |η| ≤ η₀ := le_trans habs_η (min_le_left _ _)
  have hη_le1 : |η| ≤ 1 := le_trans habs_η (min_le_right _ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ η ^ 4)]
  have hrem_bd : |Var[Q; μ] + 2 * cov[L, R η; μ] + 2 * η * cov[Q, R η; μ] +
      η ^ 2 * Var[R η; μ]| ≤ M :=
    remainder_comb_abs_le (variance_nonneg Q μ) (variance_nonneg (R η) μ) hη_le1
      (abs_cov_le_of_uniform_bound L (R η) (hR_bd η hη_le0))
      (abs_cov_le_of_uniform_bound Q (R η) (hR_bd η hη_le0))
      (var_le_of_uniform_bound (R η) (hR_bd η hη_le0))
  calc η ^ 4 * |Var[Q; μ] + 2 * cov[L, R η; μ] + 2 * η * cov[Q, R η; μ] +
          η ^ 2 * Var[R η; μ]|
      ≤ η ^ 4 * M := mul_le_mul_of_nonneg_left hrem_bd (by positivity)
    _ = M * η ^ 4 := by ring

/-- **Theorem 2 (asymptotic order-variance expansion)** (`thm:variance-floor`,
`eq:variance-floor`, `appendix/A_proofs.tex:81-85`): When the third-order remainder is uniformly
`O(1)` near `\eta = 0`, the permutation variance satisfies
`\mathrm{Var}_w[\langle g_E, \theta_K(w) - \theta_0 \rangle] =`
`\eta^2 \frac{K}{K-1}\sigma_\phi^2 V_K + 2\eta^3 \mathrm{Cov}_w(L, Q) + O(\eta^4)`. -/
theorem orderFluctuation_variance_expansion {K s : ℕ} (hK : 2 ≤ K) (β c₀ : ℝ)
    (φ : Fin K → ℝ) (Q : Equiv.Perm (Fin K) → ℝ) (R : ℝ → Equiv.Perm (Fin K) → ℝ)
    (readout : ℝ → Equiv.Perm (Fin K) → ℝ)
    (hread : ∀ η σ, readout η σ =
      η * (c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ) +
        η ^ 2 * Q σ + η ^ 3 * R η σ)
    (hR : ∃ η₀ > 0, ∃ C_R ≥ 0, ∀ η, |η| ≤ η₀ → ∀ σ, |R η σ| ≤ C_R) :
    let m : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
    let μ := uniformPermMeasure K
    let L : Equiv.Perm (Fin K) → ℝ :=
      fun σ => c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ
    (fun η : ℝ =>
      @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (readout η) μ -
        (η ^ 2 * ((K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * kernelContrastFactor s β K) +
          2 * η ^ 3 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m L Q μ)) =O[nhds 0]
      fun η : ℝ => η ^ 4 := by
  let m : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  let μ := uniformPermMeasure K
  let L : Equiv.Perm (Fin K) → ℝ :=
    fun σ => c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ
  have hfun : (fun η : ℝ => @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (readout η) μ -
      (η ^ 2 * ((K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * kernelContrastFactor s β K) +
        2 * η ^ 3 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m L Q μ)) =
      fun η : ℝ => η ^ 4 * (@ProbabilityTheory.variance (Equiv.Perm (Fin K)) m Q μ +
        2 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m L (R η) μ +
        2 * η * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m Q (R η) μ +
        η ^ 2 * @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (R η) μ) := by
    ext η
    have hexact := orderFluctuation_variance_exact hK β c₀ φ Q R readout hread η
    dsimp only at hexact
    linarith
  dsimp only
  rw [hfun]
  exact readout_rem_isBigO L Q R hR

/-- **Regular-family `O(\eta^4)` variance scaling** (`thm:variance-floor`,
`appendix/A_proofs.tex:87-92`): When the first-order weights are flat (`a_r \equiv c`), both the
`\eta^2` variance term and the `\eta^3` cross-covariance vanish identically, leaving
`\mathrm{Var}_w = O(\eta^4)`. -/
theorem regular_orderFluctuation_variance_isBigO {K : ℕ} (hK : 2 ≤ K) (c c₀ : ℝ)
    (φ : Fin K → ℝ) (Q : Equiv.Perm (Fin K) → ℝ) (R : ℝ → Equiv.Perm (Fin K) → ℝ)
    (readout : ℝ → Equiv.Perm (Fin K) → ℝ)
    (hread : ∀ η σ, readout η σ =
      η * (c₀ - permLinearStat K (fun _ => c) φ σ) + η ^ 2 * Q σ + η ^ 3 * R η σ)
    (hR : ∃ η₀ > 0, ∃ C_R ≥ 0, ∀ η, |η| ≤ η₀ → ∀ σ, |R η σ| ≤ C_R) :
    (fun η : ℝ => @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
      (readout η) (uniformPermMeasure K)) =O[nhds 0] fun η : ℝ => η ^ 4 := by
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  let μ := uniformPermMeasure K
  have _ : IsProbabilityMeasure μ := uniformPermMeasure_isProbabilityMeasure K
  let L : Equiv.Perm (Fin K) → ℝ := fun σ => c₀ - permLinearStat K (fun _ => c) φ σ
  have hconst : weightedSumContrastFactor (fun _ : Fin K => c) = 0 := by
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    unfold weightedSumContrastFactor finitePopMean
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsub : c - (K : ℝ) * c / (K : ℝ) = 0 := by field_simp; ring
    simp [hsub]
  have hvarL : Var[L; μ] = 0 := by
    dsimp [L, μ]
    rw [var_const_sub_permStat, waldWolfowitz_variance_uniformPermMeasure hK, hconst, mul_zero]
  have hL_meas : Measurable L := fun _ _ => trivial
  have hL_ae : L =ᵐ[μ] fun _ => μ[L] :=
    (evariance_eq_zero_iff hL_meas.aemeasurable).mp
      ((ofReal_variance (memLp_two_of_finite_top L)).symm.trans (by simp [hvarL]))
  have hcovLQ : cov[L, Q; μ] = 0 := by
    rw [covariance]
    exact integral_eq_zero_of_ae (by filter_upwards [hL_ae] with ω hω; simp [hω])
  have hfun : (fun η : ℝ => Var[readout η; μ]) =
      fun η : ℝ => η ^ 4 * (Var[Q; μ] + 2 * cov[L, R η; μ] + 2 * η * cov[Q, R η; μ] +
        η ^ 2 * Var[R η; μ]) := by
    ext η
    have hexact := readout_variance_exact_gen hK c₀ (fun _ => c) φ Q R readout hread η
    dsimp only at hexact
    dsimp only [L, μ]
    have hcovLQ' : cov[fun σ => c₀ - permLinearStat K (fun _ => c) φ σ, Q; uniformPermMeasure K] =
        0 := hcovLQ
    rw [hexact, hconst, mul_zero, mul_zero, zero_add, hcovLQ', mul_zero, zero_add]
  rw [hfun]
  exact readout_rem_isBigO L Q R hR

/-- **Regular-family `O(\eta^4)` variance scaling from `IsRegularOptimizerFamily`**
(`thm:variance-floor`, `appendix/A_proofs.tex:87-92`): For any regular optimizer family `F`
with generators `X`, base state `z₀`, domain multiset `dom : Fin K \to Domain`, and readout `g_E`,
`regular_orbit_expansion` makes the first-order term permutation-invariant, yielding
`\mathrm{Var}_\sigma[\langle g_E, \theta_K(\sigma) \rangle] = O(\eta^4)` without an auxiliary
callback split. -/
theorem regularOptimizerFamily_orderFluctuation_variance_isBigO {Domain Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {F : Domain → ℝ → Z → Z} {X : Domain → Z → Z} {z₀ : Z}
    (hreg : IsRegularOptimizerFamily F X z₀)
    {K : ℕ} (dom : Fin K → Domain) (gE : Z) :
    (fun η : ℝ => @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
      (fun σ => @inner ℝ Z _ gE (composeWord F η (List.ofFn fun r => dom (σ r)) z₀))
      (uniformPermMeasure K)) =O[nhds 0] fun η : ℝ => η ^ 4 := by
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  let μ := uniformPermMeasure K
  have _ : IsProbabilityMeasure μ := uniformPermMeasure_isProbabilityMeasure K
  let w : Equiv.Perm (Fin K) → List Domain := fun σ => List.ofFn fun r => dom (σ r)
  let S₀ : Z := ∑ i : Fin K, X (dom i) z₀
  let c : ℝ → ℝ := fun η => @inner ℝ Z _ gE (z₀ + η • S₀)
  let rem : ℝ → Equiv.Perm (Fin K) → ℝ := fun η σ =>
    @inner ℝ Z _ gE (composeWord F η (w σ) z₀ - (z₀ + η • S₀))
  have hsum : ∀ σ : Equiv.Perm (Fin K), ((w σ).map fun D => X D z₀).sum = S₀ := by
    intro σ
    have hmap : ((w σ).map fun D => X D z₀) = List.ofFn fun r : Fin K => X (dom (σ r)) z₀ := by
      dsimp [w]
      exact List.map_ofFn
    rw [hmap, List.sum_ofFn]
    exact Equiv.sum_comp σ fun i => X (dom i) z₀
  have hvar_eq : ∀ η : ℝ,
      Var[fun σ => @inner ℝ Z _ gE (composeWord F η (w σ) z₀); μ] = Var[rem η; μ] := by
    intro η
    have hread : (fun σ => @inner ℝ Z _ gE (composeWord F η (w σ) z₀)) =
        fun σ => c η + rem η σ := by
      ext σ
      dsimp [c, rem]
      rw [inner_sub_right]
      ring
    have hmeas : Measurable (rem η) := fun _ _ => trivial
    rw [hread]
    exact variance_const_add hmeas.aestronglyMeasurable (c η)
  have hrem_σ : ∀ σ : Equiv.Perm (Fin K), ∃ C ≥ 0, ∀ᶠ η in nhds (0 : ℝ),
      |rem η σ| ≤ C * η ^ 2 := by
    intro σ
    have hexp := regular_orbit_expansion hreg (w σ)
    rcases Asymptotics.isBigO_iff.mp hexp with ⟨C, hC⟩
    refine ⟨‖gE‖ * max C 0, mul_nonneg (norm_nonneg gE) (le_max_right _ _), ?_⟩
    filter_upwards [hC] with η hη
    rw [hsum σ] at hη
    rw [Real.norm_of_nonneg (sq_nonneg η)] at hη
    have hinner : |rem η σ| ≤ ‖gE‖ * ‖composeWord F η (w σ) z₀ - (z₀ + η • S₀)‖ :=
      abs_real_inner_le_norm _ _
    have hle : ‖composeWord F η (w σ) z₀ - (z₀ + η • S₀)‖ ≤ max C 0 * η ^ 2 :=
      le_trans hη (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg η))
    calc |rem η σ|
        ≤ ‖gE‖ * (max C 0 * η ^ 2) :=
          le_trans hinner (mul_le_mul_of_nonneg_left hle (norm_nonneg gE))
      _ = (‖gE‖ * max C 0) * η ^ 2 := by ring
  choose C hC_nn hC_ev using hrem_σ
  have hall_ev : ∀ᶠ η in nhds (0 : ℝ), ∀ σ : Equiv.Perm (Fin K), |rem η σ| ≤ C σ * η ^ 2 :=
    eventually_all.mpr hC_ev
  let C_tot : ℝ := ∑ σ : Equiv.Perm (Fin K), C σ
  have hCtot_nn : 0 ≤ C_tot := Finset.sum_nonneg fun σ _ => hC_nn σ
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * C_tot) ^ 2, ?_⟩
  filter_upwards [hall_ev] with η hη
  have hbd : ∀ σ : Equiv.Perm (Fin K), |rem η σ| ≤ C_tot * η ^ 2 := fun σ => by
    have hle : C σ ≤ C_tot := Finset.single_le_sum (fun τ _ => hC_nn τ) (Finset.mem_univ σ)
    calc |rem η σ| ≤ C σ * η ^ 2 := hη σ
      _ ≤ C_tot * η ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg η)
  have hvar_bd : Var[rem η; μ] ≤ (2 * (C_tot * η ^ 2)) ^ 2 := var_le_of_uniform_bound (rem η) hbd
  change ‖Var[fun σ => @inner ℝ Z _ gE (composeWord F η (w σ) z₀); μ]‖ ≤
    (2 * C_tot) ^ 2 * ‖η ^ 4‖
  rw [hvar_eq η, Real.norm_of_nonneg (variance_nonneg _ _),
    Real.norm_of_nonneg (by positivity : 0 ≤ η ^ 4)]
  calc Var[rem η; μ]
      ≤ (2 * (C_tot * η ^ 2)) ^ 2 := hvar_bd
    _ = (2 * C_tot) ^ 2 * η ^ 4 := by ring

/-- **Perturbative lower bound** (`sections/03_first_order.tex:56`, `app:floor-scope`):
Whenever the higher-order perturbation around the leading AdamW variance coefficient
`\mathcal{A}_K = \frac{K}{K-1} \sigma_\phi^2 V_K` satisfies
`|\mathrm{Var}_\sigma[\mathrm{readout}(\eta, \sigma)] - \eta^2 \mathcal{A}_K| \le`
`\gamma \, \eta^2 \mathcal{A}_K`, the order variance obeys
`\mathrm{Var}_\sigma[\mathrm{readout}(\eta, \sigma)] \ge (1 - \gamma) \, \eta^2 \mathcal{A}_K`. -/
theorem orderFluctuation_variance_perturbative_lower_bound {K s : ℕ} (β : ℝ)
    (φ : Fin K → ℝ) (readout : ℝ → Equiv.Perm (Fin K) → ℝ) {γ η : ℝ} :
    let m : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
    let μ := uniformPermMeasure K
    let A_K : ℝ := (K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * kernelContrastFactor s β K
    |@ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (readout η) μ - η ^ 2 * A_K| ≤
        γ * (η ^ 2 * A_K) →
      (1 - γ) * (η ^ 2 * A_K) ≤
        @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (readout η) μ := by
  intro m μ A_K hpert
  have h1 : -(γ * (η ^ 2 * A_K)) ≤
      @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (readout η) μ - η ^ 2 * A_K :=
    (abs_le.mp hpert).1
  linarith

/-- **Two-term perturbative lower bound** (`app:floor-scope`): Under the exact readout expansion
of `orderFluctuation_variance_exact`, when the cubic cross-covariance term satisfies
`|\eta^3 \mathcal{B}_K| \le \gamma_1 \, \eta^2 \mathcal{A}_K` and the quartic remainder satisfies
`|\eta^4 \mathcal{R}_K(\eta)| \le \gamma_2 \, \eta^2 \mathcal{A}_K`, the permutation variance obeys
`\mathrm{Var}_\sigma[\mathrm{readout}(\eta, \sigma)] \ge`
`(1 - \gamma_1 - \gamma_2) \, \eta^2 \mathcal{A}_K`. -/
theorem orderFluctuation_variance_twoTerm_lower_bound {K s : ℕ} (hK : 2 ≤ K) (β c₀ : ℝ)
    (φ : Fin K → ℝ) (Q : Equiv.Perm (Fin K) → ℝ) (R : ℝ → Equiv.Perm (Fin K) → ℝ)
    (readout : ℝ → Equiv.Perm (Fin K) → ℝ)
    (hread : ∀ η σ, readout η σ =
      η * (c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ) +
        η ^ 2 * Q σ + η ^ 3 * R η σ)
    {γ₁ γ₂ η : ℝ} :
    let m : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
    let μ := uniformPermMeasure K
    let L : Equiv.Perm (Fin K) → ℝ :=
      fun σ => c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ
    let A_K : ℝ := (K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * kernelContrastFactor s β K
    let B_K : ℝ := 2 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m L Q μ
    let rem_K : ℝ :=
      @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m Q μ +
        2 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m L (R η) μ +
        2 * η * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m Q (R η) μ +
        η ^ 2 * @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (R η) μ
    |η ^ 3 * B_K| ≤ γ₁ * (η ^ 2 * A_K) →
      |η ^ 4 * rem_K| ≤ γ₂ * (η ^ 2 * A_K) →
      (1 - γ₁ - γ₂) * (η ^ 2 * A_K) ≤
        @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (readout η) μ := by
  intro m μ L A_K B_K rem_K hB hR
  have hexact := orderFluctuation_variance_exact hK β c₀ φ Q R readout hread η
  dsimp only at hexact
  have hB1 : -(γ₁ * (η ^ 2 * A_K)) ≤ η ^ 3 * B_K := (abs_le.mp hB).1
  have hR1 : -(γ₂ * (η ^ 2 * A_K)) ≤ η ^ 4 * rem_K := (abs_le.mp hR).1
  dsimp only [A_K, B_K, rem_K, L, μ, m] at hB1 hR1 ⊢
  linarith

end VarianceFloorExpansion

end Papers.arxiv_2606_29554
