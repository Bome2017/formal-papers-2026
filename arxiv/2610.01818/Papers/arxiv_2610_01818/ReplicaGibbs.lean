module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yann McLatchie, Louis Sharrock, David T.
   Frazier, Jeremias Knoblauch, "Markov chain Monte Carlo for predictively oriented posteriors",
   arXiv:2610.01818 (v1), https://arxiv.org/abs/2610.01818v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01818.Defs
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Replica Data Augmentation and Conjugate Parallel Particle Updates

Latent-replica data augmentation and blocked Gibbs conditionals for integer-tempered logarithmic-
score predictively oriented (PrO) posteriors ($\alpha = m\lambda_n / n = r \in \mathbb{N}$), with
closed-form parallel updates for the Gaussian location model and conjugate exponential families.

## Main declarations

* `replicaCount`, `replicaJointWeight`, `replicaCountWeight`, `replicaTemperedLikelihood`,
  `multinomialCountMeasure`, `multinomialCountMeasure_eq_multinomialMeasure`,
  `replicaWeightSimplex`, `replicaConditionalCountMeasure`, `replicaConditionalCountKernel`,
  `replicaCountPosterior`.
* `replicaAugmented_marginal_eq`, `replicaAugmented_marginal_eq_particleProGibbs`,
  `replicaAugmented_count_conditional`, `replicaConditionalCountMeasure_eq_pi`,
  `replicaConditionalCountMeasure_eq_pi_multinomialMeasure`,
  `replicaCountPosterior_prod_eq_setLIntegral`, `compProd_fst_replicaConditionalCountKernel`,
  `gibbsPosterior_productPrior_sum`, `replicaAugmented_particle_conditional`,
  `particleMarginal_replicaAugmented_particle_conditional`,
  `replicaCountPosterior_cond_snd_singleton_apply`, `map_fst_cond_replicaCountPosterior_eq`,
  `map_fst_cond_replicaCountPosterior_eq_pi`.
* `gaussianConjugate_particle_conditional`, `isProbabilityMeasure_gaussianReplicaCountPosterior`,
  `expFamilyDensity`, `expFamilyConjugatePrior`, `isProbabilityMeasure_expFamilyConjugatePrior`,
  `expFamilyConjugate_particle_conditional`, `expFamilyConjugatePrior_particle_conditional`
  (§6.2, Appendix B.6).

## Source correspondence & errata

* `mcmc-pro-v3.tex` (`arXiv:2610.01818v1`): §6.1–6.2 and
  Appendix B.6.
* Source discrepancies: None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2610_01818
section AllocationCombinatorics

/-- Count $c_{i,j} = \sum_{s=1}^r \mathbf{1}_{\{z_{i,s} = j\}}$ of replica slots for observation
$i$ assigned to particle $j$ under `z : Fin n → Fin r → Fin m`. -/
def replicaCount {n r m : ℕ} (z : Fin n → Fin r → Fin m) (i : Fin n) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun s : Fin r ↦ z i s = j).card
/-- Unfolding definition of `replicaCount`. -/
theorem replicaCount_def {n r m : ℕ} (z : Fin n → Fin r → Fin m) (i : Fin n) (j : Fin m) :
    replicaCount z i j = (Finset.univ.filter fun s : Fin r ↦ z i s = j).card := by
  unfold replicaCount; rfl

/-- For each observation $i$, the replica counts across all $m$ particles sum to $r$. -/
@[simp] theorem sum_replicaCount {n r m : ℕ} (z : Fin n → Fin r → Fin m) (i : Fin n) :
    ∑ j : Fin m, replicaCount z i j = r := by
  simp_rw [replicaCount_def]
  simpa using Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin r)))
    (t := (Finset.univ : Finset (Fin m))) (g := z i)

private lemma prod_apply_eq_prod_pow_card {r m : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin m → R) (u : Fin r → Fin m) : (∏ s : Fin r, f (u s)) =
      ∏ j : Fin m, f j ^ (Finset.univ.filter fun s : Fin r ↦ u s = j).card := by
  conv_lhs => rw [show (Finset.univ : Finset (Fin r)) =
    Finset.univ.biUnion fun j : Fin m ↦ Finset.univ.filter fun s ↦ u s = j by ext; simp]
  rw [Finset.prod_biUnion fun _ _ _ _ hne ↦
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)]
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2], Finset.prod_const]
private lemma card_fiber_compl_eq {α β : Type} [Fintype α] [DecidableEq α] [DecidableEq β]
    {A : Finset α} {b₀ b : β} (hbb₀ : b ≠ b₀) {u : α → β}
    (huA : (Finset.univ.filter fun a : α ↦ u a = b₀) = A) :
    (Finset.univ.filter fun a : α ↦ u a = b).card =
      (Finset.univ.filter fun x : ↥(Aᶜ : Finset α) ↦ u x.1 = b).card := by
  have huA_iff : ∀ a : α, a ∈ A ↔ u a = b₀ := fun a ↦ by rw [← huA, Finset.mem_filter]; simp
  have hmap : (Finset.univ.filter fun a : α ↦ u a = b) = (Finset.univ.filter
      fun x : ↥(Aᶜ : Finset α) ↦ u x.1 = b).map ⟨Subtype.val, Subtype.val_injective⟩ := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_compl, huA_iff]
    exact ⟨fun h ↦ ⟨a, fun hb₀ ↦ hbb₀ (h.symm.trans hb₀), h, rfl⟩, fun ⟨_, _, hb', h⟩ ↦ h ▸ hb'⟩
  rw [hmap, Finset.card_map]
private lemma card_maps_with_fiber_counts_aux {β : Type} [Fintype β] [DecidableEq β]
    (t : Finset β) : ∀ (α : Type) [Fintype α] [DecidableEq α] (k : β → ℕ),
      (Finset.univ.filter fun u : α → β ↦ (∀ a : α, u a ∈ t) ∧
          ∀ b ∈ t, (Finset.univ.filter fun a : α ↦ u a = b).card = k b).card =
        if ∑ b ∈ t, k b = Fintype.card α then Nat.multinomial t k else 0 := by
  induction t using Finset.cons_induction with
  | empty =>
    intro α _ _ k; rcases isEmpty_or_nonempty α with hα | hα
    · rw [show (Finset.univ.filter fun u : α → β ↦ (∀ a : α, u a ∈ (∅ : Finset β)) ∧
        ∀ b ∈ (∅ : Finset β), (Finset.univ.filter fun a : α ↦ u a = b).card = k b) = Finset.univ by
        ext u; simp]; simp [Fintype.card_eq_zero, Nat.multinomial_empty]
    · obtain ⟨a₀⟩ := hα
      rw [show (Finset.univ.filter fun u : α → β ↦ (∀ a : α, u a ∈ (∅ : Finset β)) ∧
        ∀ b ∈ (∅ : Finset β), (Finset.univ.filter fun a : α ↦ u a = b).card = k b) = ∅ by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; exact fun hu ↦ False.elim (hu a₀), Finset.card_empty]
      split_ifs with hc; · exact absurd hc (@Fintype.card_pos α _ ⟨a₀⟩).ne
      · rfl
  | cons b₀ t' hb₀ ih =>
    intro α _ _ k
    let P (u : α → β) : Prop := (∀ a : α, u a ∈ Finset.cons b₀ t' hb₀) ∧
      ∀ b ∈ Finset.cons b₀ t' hb₀, (Finset.univ.filter fun a : α ↦ u a = b).card = k b
    rw [show Finset.univ.filter P = ((Finset.univ : Finset α).powersetCard (k b₀)).biUnion
        fun A : Finset α ↦ (Finset.univ.filter P).filter
          fun u ↦ (Finset.univ.filter fun a ↦ u a = b₀) = A by
      ext u; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_filter, Finset.mem_univ]
      exact ⟨fun hu ↦ ⟨_, hu.2 b₀ (Finset.mem_cons_self b₀ t'), hu, rfl⟩, fun ⟨_, _, hu, _⟩ ↦ hu⟩,
      Finset.card_biUnion fun _ _ _ _ hne ↦
        Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)]
    have hfiber : ∀ A ∈ (Finset.univ : Finset α).powersetCard (k b₀),
        ((Finset.univ.filter P).filter fun u ↦ (Finset.univ.filter fun a ↦ u a = b₀) = A).card =
          if ∑ b ∈ t', k b = Fintype.card α - k b₀ then Nat.multinomial t' k else 0 := by
      intro A hA
      let Q (v : ↥(Aᶜ : Finset α) → β) : Prop := (∀ x, v x ∈ t') ∧
        ∀ b ∈ t', (Finset.univ.filter fun x ↦ v x = b).card = k b
      have hA_card : A.card = k b₀ := (Finset.mem_powersetCard.mp hA).2
      have hbij : ((Finset.univ.filter P).filter
            fun u ↦ (Finset.univ.filter fun a ↦ u a = b₀) = A).card =
          (Finset.univ.filter Q).card := by
        refine Finset.card_bij (fun u _ x ↦ u x.1) ?_ ?_ ?_
        · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huP, huA⟩
          rcases (Finset.mem_filter.mp huP).2 with ⟨hmem, hcnt⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun x ↦ ?_, fun b hb ↦ ?_⟩⟩
          · refine (Finset.mem_cons.mp (hmem x.1)).resolve_left fun heq ↦
              (Finset.mem_compl.mp x.2)
                ((Finset.ext_iff.mp huA x.1).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
          · rw [← card_fiber_compl_eq (fun heq : b = b₀ ↦ hb₀ (heq ▸ hb)) huA]
            exact hcnt b (Finset.mem_cons_of_mem hb)
        · intro u₁ hu₁ u₂ hu₂ hfun; ext a; by_cases ha : a ∈ A
          · exact (Finset.mem_filter.mp ((Finset.ext_iff.mp (Finset.mem_filter.mp hu₁).2 a).mpr
              ha)).2.trans (Finset.mem_filter.mp
                ((Finset.ext_iff.mp (Finset.mem_filter.mp hu₂).2 a).mpr ha)).2.symm
          · exact congr_fun hfun ⟨a, Finset.mem_compl.mpr ha⟩
        · intro v hv; rcases (Finset.mem_filter.mp hv).2 with ⟨hv_mem, hv_cnt⟩
          let u : α → β := fun a ↦ if ha : a ∈ A then b₀ else v ⟨a, Finset.mem_compl.mpr ha⟩
          have huA : (Finset.univ.filter fun a ↦ u a = b₀) = A := by
            ext a; simp only [u, Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs with ha
            · simp [ha]
            · simp only [ha, iff_false]; exact fun heq ↦ hb₀ (heq ▸ hv_mem _)
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨fun a ↦ ?_, fun b hb ↦ ?_⟩⟩, huA⟩, by ext x; simp [u, Finset.mem_compl.mp x.2]⟩
          · simp only [u]; split_ifs
            · exact Finset.mem_cons_self b₀ t'
            · exact Finset.mem_cons_of_mem (hv_mem _)
          · rcases Finset.mem_cons.mp hb with rfl | hb'
            · rw [huA, hA_card]
            · rw [card_fiber_compl_eq (fun heq : b = b₀ ↦ hb₀ (heq ▸ hb')) huA, ← hv_cnt b hb']
              congr 1; ext x; simp [u, Finset.mem_compl.mp x.2]
      rw [hbij, ih (↥(Aᶜ : Finset α)) k, Fintype.card_coe, Finset.card_compl, hA_card]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      smul_eq_mul, Finset.sum_cons, Nat.multinomial_cons]
    by_cases hsum : k b₀ + ∑ b ∈ t', k b = Fintype.card α
    · have hsub : ∑ b ∈ t', k b = Fintype.card α - k b₀ := by omega
      rw [hsum]; simp only [hsub, ↓reduceIte]
    · simp only [hsum, ↓reduceIte]; by_cases hle : k b₀ ≤ Fintype.card α
      · have hsub : ∑ b ∈ t', k b ≠ Fintype.card α - k b₀ := by omega
        simp only [hsub, ↓reduceIte, mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hle), zero_mul]

/-- Number of joint allocations `z : Fin n → Fin r → Fin m` realizing count array `c`. -/
theorem card_filter_replicaCount_eq {n r m : ℕ} (c : Fin n → Fin m → ℕ) :
    (Finset.univ.filter fun z : Fin n → Fin r → Fin m ↦ replicaCount z = c).card =
      if ∀ i : Fin n, ∑ j : Fin m, c i j = r then ∏ i : Fin n, Nat.multinomial Finset.univ (c i)
      else 0 := by
  have hrow : ∀ k : Fin m → ℕ, (Finset.univ.filter fun u : Fin r → Fin m ↦
      (fun j : Fin m ↦ (Finset.univ.filter fun s : Fin r ↦ u s = j).card) = k).card =
      if ∑ j : Fin m, k j = r then Nat.multinomial Finset.univ k else 0 := fun k ↦ by
    have haux := card_maps_with_fiber_counts_aux (Finset.univ : Finset (Fin m)) (Fin r) k
    rw [Fintype.card_fin] at haux; rw [← haux]; congr 1; ext u; simp [funext_iff]
  rw [show (Finset.univ.filter fun z : Fin n → Fin r → Fin m ↦ replicaCount z = c) =
      Fintype.piFinset fun i : Fin n ↦ Finset.univ.filter fun u : Fin r → Fin m ↦
        (fun j : Fin m ↦ (Finset.univ.filter fun s : Fin r ↦ u s = j).card) = c i by
    ext z; simp [Fintype.mem_piFinset, funext_iff, replicaCount_def], Fintype.card_piFinset]
  simp_rw [hrow]; by_cases hall : ∀ i : Fin n, ∑ j : Fin m, c i j = r
  · simp only [hall, imp_true_iff, ↓reduceIte]
  · simp only [hall, ↓reduceIte]; push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

end AllocationCombinatorics

section ReplicaWeights

variable {Θ 𝓧 : Type*}

/-- Unnormalized joint likelihood weight $m^{-nr}\prod_{i=1}^n \prod_{s=1}^r
p_{\theta_{z_{i,s}}}(x_i)$. -/
noncomputable def replicaJointWeight (p : Θ → 𝓧 → ℝ) {n r m : ℕ}
    (x : Fin n → 𝓧) (θ : Fin m → Θ) (z : Fin n → Fin r → Fin m) : ℝ :=
  (m : ℝ)⁻¹ ^ (n * r) * ∏ i : Fin n, ∏ s : Fin r, p (θ (z i s)) (x i)
/-- Unfolding definition of `replicaJointWeight`. -/
theorem replicaJointWeight_def (p : Θ → 𝓧 → ℝ) {n r m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ)
    (z : Fin n → Fin r → Fin m) : replicaJointWeight p x θ z =
      (m : ℝ)⁻¹ ^ (n * r) * ∏ i : Fin n, ∏ s : Fin r, p (θ (z i s)) (x i) := by
  unfold replicaJointWeight; rfl
private lemma replicaJointWeight_nonneg {p : Θ → 𝓧 → ℝ} (hp : ∀ θ y, 0 ≤ p θ y) {n r m : ℕ}
    (x : Fin n → 𝓧) (θ : Fin m → Θ) (z : Fin n → Fin r → Fin m) :
    0 ≤ replicaJointWeight p x θ z := by
  rw [replicaJointWeight_def]; exact mul_nonneg (by positivity)
    (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hp _ _)
/-- Grouping replica slots by particle index expresses `replicaJointWeight` via `replicaCount`. -/
theorem replicaJointWeight_eq_prod_replicaCount (p : Θ → 𝓧 → ℝ) {n r m : ℕ}
    (x : Fin n → 𝓧) (θ : Fin m → Θ) (z : Fin n → Fin r → Fin m) : replicaJointWeight p x θ z =
      ∏ i : Fin n, (m : ℝ)⁻¹ ^ r * ∏ j : Fin m, p (θ j) (x i) ^ replicaCount z i j := by
  rw [replicaJointWeight_def, show (m : ℝ)⁻¹ ^ (n * r) = ∏ _i : Fin n, (m : ℝ)⁻¹ ^ r by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm],
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 1; simp_rw [replicaCount_def]; exact prod_apply_eq_prod_pow_card (fun j ↦ p (θ j) (x i)) _
/-- Count-grouped unnormalized joint weight
$\prod_{i=1}^n \binom{r}{c_{i,1},\ldots,c_{i,m}} m^{-r}
\prod_{j=1}^m p_{\theta_j}(x_i)^{c_{i,j}}$. -/
noncomputable def replicaCountWeight (p : Θ → 𝓧 → ℝ) (r : ℕ) {n m : ℕ}
    (x : Fin n → 𝓧) (θ : Fin m → Θ) (c : Fin n → Fin m → ℕ) : ℝ :=
  ∏ i : Fin n, (Nat.multinomial Finset.univ (c i) : ℝ) * (m : ℝ)⁻¹ ^ r *
    ∏ j : Fin m, p (θ j) (x i) ^ c i j
/-- Unfolding definition of `replicaCountWeight`. -/
theorem replicaCountWeight_def (p : Θ → 𝓧 → ℝ) (r : ℕ) {n m : ℕ}
    (x : Fin n → 𝓧) (θ : Fin m → Θ) (c : Fin n → Fin m → ℕ) : replicaCountWeight p r x θ c =
      ∏ i : Fin n, (Nat.multinomial Finset.univ (c i) : ℝ) * (m : ℝ)⁻¹ ^ r *
        ∏ j : Fin m, p (θ j) (x i) ^ c i j := by unfold replicaCountWeight; rfl
/-- The $\alpha = r$ tempered equal-weight mixture likelihood
$\prod_{i=1}^n \{m^{-1}\sum_{j=1}^m p_{\theta_j}(x_i)\}^r$. -/
noncomputable def replicaTemperedLikelihood (p : Θ → 𝓧 → ℝ) (r : ℕ) {n m : ℕ}
    (x : Fin n → 𝓧) (θ : Fin m → Θ) : ℝ :=
  ∏ i : Fin n, ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i)) ^ r
/-- Unfolding definition of `replicaTemperedLikelihood`. -/
theorem replicaTemperedLikelihood_def (p : Θ → 𝓧 → ℝ) (r : ℕ) {n m : ℕ}
    (x : Fin n → 𝓧) (θ : Fin m → Θ) : replicaTemperedLikelihood p r x θ =
      ∏ i : Fin n, ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i)) ^ r := by
  unfold replicaTemperedLikelihood; rfl
private lemma replicaTemperedLikelihood_nonneg {p : Θ → 𝓧 → ℝ} (hp : ∀ θ y, 0 ≤ p θ y) (r : ℕ)
    {n m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ) : 0 ≤ replicaTemperedLikelihood p r x θ := by
  rw [replicaTemperedLikelihood_def]
  exact Finset.prod_nonneg fun _ _ ↦
    pow_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ hp _ _)) _
/-- Summing `replicaJointWeight` over allocations realizing `c` yields `replicaCountWeight`. -/
theorem sum_replicaJointWeight_filter_replicaCount (p : Θ → 𝓧 → ℝ) {n r m : ℕ}
    (x : Fin n → 𝓧) (θ : Fin m → Θ) (c : Fin n → Fin m → ℕ) :
    (∑ z ∈ Finset.univ.filter (fun z : Fin n → Fin r → Fin m ↦ replicaCount z = c),
        replicaJointWeight p x θ z) =
      if ∀ i : Fin n, ∑ j : Fin m, c i j = r then replicaCountWeight p r x θ c else 0 := by
  rw [Finset.sum_congr rfl fun z hz ↦ by
      rw [replicaJointWeight_eq_prod_replicaCount, (Finset.mem_filter.mp hz).2],
    Finset.sum_const, nsmul_eq_mul, card_filter_replicaCount_eq]; split_ifs
  · rw [Nat.cast_prod, replicaCountWeight_def, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  · simp
/-- Summing `replicaJointWeight p x θ z` over all `z` yields the $\alpha = r$ tempered mixture
likelihood. -/
theorem sum_replicaJointWeight_eq (p : Θ → 𝓧 → ℝ) {n r m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ) :
    ∑ z : Fin n → Fin r → Fin m, replicaJointWeight p x θ z =
      ∏ i : Fin n, ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i)) ^ r := by
  simp_rw [replicaJointWeight_def, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (i : Fin n) (u : Fin r → Fin m) ↦ ∏ s : Fin r, p (θ (u s)) (x i)),
    Finset.prod_congr rfl fun i _ ↦ by
      rw [← Fintype.prod_sum (fun (_s : Fin r) (j : Fin m) ↦ p (θ j) (x i)),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin],
    show (m : ℝ)⁻¹ ^ (n * r) = ∏ _i : Fin n, (m : ℝ)⁻¹ ^ r by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm],
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ (mul_pow _ _ _).symm
/-- Factorization of `replicaCountWeight` into a $\theta$-independent factor times
$\prod_{j=1}^m \prod_{i=1}^n p_{\theta_j}(x_i)^{c_{i,j}}$. -/
theorem replicaCountWeight_eq_const_mul_prod (p : Θ → 𝓧 → ℝ) (r : ℕ) {n m : ℕ}
    (x : Fin n → 𝓧) (θ : Fin m → Θ) (c : Fin n → Fin m → ℕ) : replicaCountWeight p r x θ c =
      (∏ i : Fin n, (Nat.multinomial Finset.univ (c i) : ℝ) * (m : ℝ)⁻¹ ^ r) *
        ∏ j : Fin m, ∏ i : Fin n, p (θ j) (x i) ^ c i j := by
  rw [replicaCountWeight_def, Finset.prod_mul_distrib, Finset.prod_comm]
private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]
/-- Multinomial distribution $\mathrm{Multinomial}(r; \rho_1, \ldots, \rho_m)$ on `Fin m → ℕ`. -/
noncomputable def multinomialCountMeasure (r : ℕ) {m : ℕ} (ρ : Fin m → ℝ) : Measure (Fin m → ℕ) :=
  ∑ k ∈ Finset.piAntidiag Finset.univ r,
    ENNReal.ofReal ((Nat.multinomial Finset.univ k : ℝ) * ∏ j : Fin m, ρ j ^ k j) • Measure.dirac k
/-- Unfolding definition of `multinomialCountMeasure`. -/
theorem multinomialCountMeasure_def (r : ℕ) {m : ℕ} (ρ : Fin m → ℝ) : multinomialCountMeasure r ρ =
    ∑ k ∈ Finset.piAntidiag Finset.univ r,
      ENNReal.ofReal ((Nat.multinomial Finset.univ k : ℝ) * ∏ j : Fin m, ρ j ^ k j) •
        Measure.dirac k := by unfold multinomialCountMeasure; rfl
/-- When $\rho_j \ge 0$ and $\sum_j \rho_j = 1$, `multinomialCountMeasure r ρ` is a probability
measure. -/
theorem isProbabilityMeasure_multinomialCountMeasure (r : ℕ) {m : ℕ} {ρ : Fin m → ℝ}
    (hρ_nn : ∀ j : Fin m, 0 ≤ ρ j) (hρ_sum : ∑ j : Fin m, ρ j = 1) :
    IsProbabilityMeasure (multinomialCountMeasure r ρ) where
  measure_univ := by
    rw [multinomialCountMeasure_def, measure_finset_sum_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hρ_nn j) _),
      ← Finset.sum_pow_eq_sum_piAntidiag, hρ_sum, one_pow, ENNReal.ofReal_one]
/-- Bridge identifying `multinomialCountMeasure` with `TauCeti.Probability.multinomialMeasure`
on `Convexity.StdSimplex ℝ≥0 (Fin m)`. -/
theorem multinomialCountMeasure_eq_multinomialMeasure (r : ℕ) {m : ℕ}
    (p : Convexity.StdSimplex ℝ≥0 (Fin m)) :
    multinomialCountMeasure r (fun j : Fin m ↦ (p.weights j : ℝ)) =
      TauCeti.Probability.multinomialMeasure r p := by
  rw [multinomialCountMeasure_def, TauCeti.Probability.multinomialMeasure_def]
  rw [show @Finset.piAntidiag (Fin m) ℕ (instDecidableEqFin m) _ _ _ Finset.univ r =
      @Finset.piAntidiag (Fin m) ℕ (Classical.decEq _) _ _ _ Finset.univ r by
    congr; exact Subsingleton.elim _ _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← TauCeti.Probability.multinomialWeightReal_def,
    ← TauCeti.Probability.multinomialWeight_toReal,
    ENNReal.ofReal_toReal (TauCeti.Probability.multinomialWeight_ne_top p.weights k)]

/-- Normalized particle likelihood weights
$\rho_{i,j}(\theta_{1:m}) = p_{\theta_j}(x_i) / \sum_{l=1}^m p_{\theta_l}(x_i)$ packaged as a
probability vector in `Convexity.StdSimplex ℝ≥0 (Fin m)`. -/
noncomputable def replicaWeightSimplex {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    {n m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ)
    (hsum : ∀ i : Fin n, 0 < ∑ l : Fin m, p (θ l) (x i)) (i : Fin n) :
    Convexity.StdSimplex ℝ≥0 (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm fun j ↦
    ⟨p (θ j) (x i) / ∑ l : Fin m, p (θ l) (x i), div_nonneg (hp_nn _ _) (hsum i).le⟩
  nonneg := by intro _; simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    ext; simp only [NNReal.coe_sum, NNReal.coe_one]
    change ∑ j : Fin m, p (θ j) (x i) / ∑ l : Fin m, p (θ l) (x i) = 1
    rw [← Finset.sum_div, div_self (hsum i).ne']

/-- Coordinate evaluation of `replicaWeightSimplex` in `ℝ`. -/
@[simp]
theorem replicaWeightSimplex_weights_coe {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    {n m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ)
    (hsum : ∀ i : Fin n, 0 < ∑ l : Fin m, p (θ l) (x i)) (i : Fin n) (j : Fin m) :
    ((replicaWeightSimplex hp_nn x θ hsum i).weights j : ℝ) =
      p (θ j) (x i) / ∑ l : Fin m, p (θ l) (x i) := by
  unfold replicaWeightSimplex; rfl

/-- Finite counting reference measure $\sum_z \delta_z$ on `Fin n → Fin r → Fin m`. -/
noncomputable def replicaAllocationRefMeasure (n r m : ℕ) : Measure (Fin n → Fin r → Fin m) :=
  ∑ z : Fin n → Fin r → Fin m, Measure.dirac z
/-- Unfolding definition of `replicaAllocationRefMeasure`. -/
theorem replicaAllocationRefMeasure_def (n r m : ℕ) :
    replicaAllocationRefMeasure n r m = ∑ z : Fin n → Fin r → Fin m, Measure.dirac z := by
  unfold replicaAllocationRefMeasure; rfl
/-- `replicaAllocationRefMeasure` is a finite measure on `Fin n → Fin r → Fin m`. -/
instance instIsFiniteMeasureReplicaAllocationRefMeasure (n r m : ℕ) :
    IsFiniteMeasure (replicaAllocationRefMeasure n r m) where
  measure_univ_lt_top := by
    rw [replicaAllocationRefMeasure_def, measure_finset_sum_apply]; simp [ENNReal.natCast_lt_top]
private lemma lintegral_replicaAllocationRefMeasure {n r m : ℕ}
    (f : (Fin n → Fin r → Fin m) → ℝ≥0∞) :
    ∫⁻ z, f z ∂replicaAllocationRefMeasure n r m = ∑ z : Fin n → Fin r → Fin m, f z := by
  rw [lintegral_fintype]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [replicaAllocationRefMeasure_def, measure_finset_sum_apply, Finset.sum_eq_single z]
  · simp
  · intro z' _ hz'; rw [Measure.dirac_apply' _ (measurableSet_singleton z)]; simp [hz']
  · exact fun h ↦ absurd (Finset.mem_univ z) h
/-- Conditional distribution of $c_{1:n}$ given $\theta_{1:m}$ and $x_{1:n}$. -/
noncomputable def replicaConditionalCountMeasure (p : Θ → 𝓧 → ℝ) (r : ℕ) {n m : ℕ}
    (x : Fin n → 𝓧) (θ : Fin m → Θ) : Measure (Fin n → Fin m → ℕ) :=
  (weightedGibbsPosterior (replicaAllocationRefMeasure n r m)
    (replicaJointWeight p x θ) (fun _ ↦ 0)).map replicaCount
/-- Unfolding definition of `replicaConditionalCountMeasure`. -/
theorem replicaConditionalCountMeasure_def (p : Θ → 𝓧 → ℝ) (r : ℕ) {n m : ℕ}
    (x : Fin n → 𝓧) (θ : Fin m → Θ) : replicaConditionalCountMeasure p r x θ =
      (weightedGibbsPosterior (replicaAllocationRefMeasure n r m)
        (replicaJointWeight p x θ) (fun _ ↦ 0)).map replicaCount := by
  unfold replicaConditionalCountMeasure; rfl
private lemma replicaConditionalCountMeasure_singleton {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    {n r m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ)
    (hsum : ∀ i : Fin n, 0 < ∑ l : Fin m, p (θ l) (x i)) (c : Fin n → Fin m → ℕ) :
    replicaConditionalCountMeasure p r x θ {c} = ENNReal.ofReal
      (∏ i : Fin n, if ∑ j : Fin m, c i j = r then (Nat.multinomial Finset.univ (c i) : ℝ) *
        ∏ j : Fin m, (p (θ j) (x i) / ∑ l : Fin m, p (θ l) (x i)) ^ c i j else 0) := by
  have hZ : weightedGibbsPartition (replicaAllocationRefMeasure n r m)
      (replicaJointWeight p x θ) (fun _ ↦ 0) =
      ∏ i : Fin n, ((m : ℝ)⁻¹ * ∑ l : Fin m, p (θ l) (x i)) ^ r := by
    rw [weightedGibbsPartition_def]
    simp_rw [weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one]
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun z ↦ replicaJointWeight_nonneg hp_nn x θ z)
        (Measurable.of_discrete).aestronglyMeasurable, lintegral_replicaAllocationRefMeasure,
      ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ replicaJointWeight_nonneg hp_nn x θ z),
      sum_replicaJointWeight_eq, ← replicaTemperedLikelihood_def,
      ENNReal.toReal_ofReal (replicaTemperedLikelihood_nonneg hp_nn r x θ),
      replicaTemperedLikelihood_def]
  have hm_of_i : ∀ _i : Fin n, 0 < m := fun i ↦
    Nat.pos_of_ne_zero fun hm0 ↦ absurd (hsum i) (by subst hm0; simp)
  have hZ_pos : 0 < ∏ i : Fin n, ((m : ℝ)⁻¹ * ∑ l : Fin m, p (θ l) (x i)) ^ r :=
    Finset.prod_pos fun i _ ↦ pow_pos
      (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (hm_of_i i))) (hsum i)) r
  rw [replicaConditionalCountMeasure_def,
    Measure.map_apply (Measurable.of_discrete (f := replicaCount)) (measurableSet_singleton c),
    weightedGibbsPosterior_apply _ _ _ MeasurableSet.of_discrete,
    ← lintegral_indicator MeasurableSet.of_discrete, lintegral_replicaAllocationRefMeasure,
    show (∑ z : Fin n → Fin r → Fin m,
        (replicaCount ⁻¹' ({c} : Set (Fin n → Fin m → ℕ))).indicator
          (fun z' ↦ ENNReal.ofReal (weightedGibbsDensity (replicaAllocationRefMeasure n r m)
            (replicaJointWeight p x θ) (fun _ ↦ 0) z')) z) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Fin r → Fin m ↦ replicaCount z = c),
          ENNReal.ofReal ((∏ i : Fin n, ((m : ℝ)⁻¹ * ∑ l : Fin m, p (θ l) (x i)) ^ r)⁻¹ *
            replicaJointWeight p x θ z) by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : replicaCount z = c <;>
        simp [hz, weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, hZ],
    ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦
      mul_nonneg (inv_nonneg.mpr hZ_pos.le) (replicaJointWeight_nonneg hp_nn x θ z),
    ← Finset.mul_sum, sum_replicaJointWeight_filter_replicaCount]
  congr 1; by_cases hall : ∀ i : Fin n, ∑ j : Fin m, c i j = r
  · simp only [hall, imp_true_iff, ↓reduceIte]
    rw [replicaCountWeight_def, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_of_i i).ne'
    have hsum_ne : (∑ l : Fin m, p (θ l) (x i)) ^ r ≠ 0 := pow_ne_zero r (hsum i).ne'
    have hdiv : ∏ j : Fin m, (p (θ j) (x i) / ∑ l : Fin m, p (θ l) (x i)) ^ c i j =
        (∏ j : Fin m, p (θ j) (x i) ^ c i j) / (∑ l : Fin m, p (θ l) (x i)) ^ r := by
      simp_rw [div_pow]; rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hall i]
    rw [mul_pow, mul_inv, hdiv]; field_simp [hm0, hsum_ne]
  · simp only [hall, ↓reduceIte, mul_zero]; push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm

/-- **Multinomial count conditional**: conditional on $\theta_{1:m}$, the count vectors
$c_1, \ldots, c_n$ have joint probability mass equal to the product of independent
$\mathrm{Multinomial}(r; \rho_{i,1}, \ldots, \rho_{i,m})$ probability masses. -/
theorem replicaAugmented_count_conditional {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    {n r m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ)
    (hsum : ∀ i : Fin n, 0 < ∑ l : Fin m, p (θ l) (x i)) (c : Fin n → Fin m → ℕ) :
    (replicaConditionalCountMeasure p r x θ {c}).toReal =
      ∏ i : Fin n, if ∑ j : Fin m, c i j = r then (Nat.multinomial Finset.univ (c i) : ℝ) *
        ∏ j : Fin m, (p (θ j) (x i) / ∑ l : Fin m, p (θ l) (x i)) ^ c i j else 0 := by
  rw [replicaConditionalCountMeasure_singleton hp_nn x θ hsum c, ENNReal.toReal_ofReal]
  refine Finset.prod_nonneg fun i _ ↦ ?_; split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (div_nonneg (hp_nn _ _) (hsum i).le) _)
  · exact le_rfl

/-- Measure-level formulation of `replicaAugmented_count_conditional`: the conditional count law
equals the product of independent `multinomialCountMeasure` factors across $i = 1, \ldots, n$. -/
theorem replicaConditionalCountMeasure_eq_pi {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    {n r m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ)
    (hsum : ∀ i : Fin n, 0 < ∑ l : Fin m, p (θ l) (x i)) :
    replicaConditionalCountMeasure p r x θ = Measure.pi fun i : Fin n ↦
      multinomialCountMeasure r (fun j : Fin m ↦ p (θ j) (x i) / ∑ l : Fin m, p (θ l) (x i)) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (multinomialCountMeasure r
      (fun j : Fin m ↦ p (θ j) (x i) / ∑ l : Fin m, p (θ l) (x i))) := fun i ↦
    isProbabilityMeasure_multinomialCountMeasure r (fun _ ↦ div_nonneg (hp_nn _ _) (hsum i).le)
      (by rw [← Finset.sum_div, div_self (hsum i).ne'])
  have hsing : ∀ c : Fin n → Fin m → ℕ, replicaConditionalCountMeasure p r x θ {c} =
      (Measure.pi fun i : Fin n ↦ multinomialCountMeasure r
        (fun j : Fin m ↦ p (θ j) (x i) / ∑ l : Fin m, p (θ l) (x i))) {c} := fun c ↦ by
    rw [replicaConditionalCountMeasure_singleton hp_nn x θ hsum c,
      show ({c} : Set (Fin n → Fin m → ℕ)) = Set.pi Set.univ fun i ↦ {c i} by
        ext; simp [funext_iff], Measure.pi_pi, ENNReal.ofReal_prod_of_nonneg]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [multinomialCountMeasure_def, measure_finset_sum_apply]
      by_cases hci : ∑ j : Fin m, c i j = r
      · simp only [hci, ↓reduceIte]; rw [Finset.sum_eq_single (c i)]
        · simp [Measure.dirac_apply' _ (measurableSet_singleton (c i))]
        · intro k _ hk
          rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton (c i))]; simp [hk]
        · exact fun h ↦ absurd (Finset.mem_piAntidiag.mpr ⟨hci, fun _ _ ↦ Finset.mem_univ _⟩) h
      · simp only [hci, ↓reduceIte, ENNReal.ofReal_zero]
        refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
        have hne : k ≠ c i := by rintro rfl; exact hci (Finset.mem_piAntidiag.mp hk).1
        rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton (c i))]; simp [hne]
    · intro i _; split_ifs
      · exact mul_nonneg (Nat.cast_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (div_nonneg (hp_nn _ _) (hsum i).le) _)
      · exact le_rfl
  ext s hs
  rw [← MeasureTheory.lintegral_indicator_one hs, ← MeasureTheory.lintegral_indicator_one hs,
    lintegral_countable' (s.indicator 1), lintegral_countable' (s.indicator 1)]
  exact tsum_congr fun c ↦ by by_cases hc : c ∈ s <;> simp [hc, hsing c]

/-- Canonical `TauCeti.Probability.multinomialMeasure` formulation of
`replicaConditionalCountMeasure_eq_pi`. -/
theorem replicaConditionalCountMeasure_eq_pi_multinomialMeasure {p : Θ → 𝓧 → ℝ}
    (hp_nn : ∀ θ y, 0 ≤ p θ y) {n r m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ)
    (hsum : ∀ i : Fin n, 0 < ∑ l : Fin m, p (θ l) (x i)) :
    replicaConditionalCountMeasure p r x θ = Measure.pi fun i : Fin n ↦
      TauCeti.Probability.multinomialMeasure r (replicaWeightSimplex hp_nn x θ hsum i) := by
  rw [replicaConditionalCountMeasure_eq_pi hp_nn x θ hsum]
  congr 1; funext i
  simpa using multinomialCountMeasure_eq_multinomialMeasure r
    (replicaWeightSimplex hp_nn x θ hsum i)

end ReplicaWeights

section ReplicaMeasures

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ]

/-- Joint augmented posterior $\widetilde{Q}_{n,m,r}(\theta_{1:m}, c_{1:n} \mid x_{1:n})$ over
particles and allocation count vectors. -/
noncomputable def replicaCountPosterior (p : Θ → 𝓧 → ℝ) (π₀ : Measure Θ)
    (r m : ℕ) {n : ℕ} (x : Fin n → 𝓧) : Measure ((Fin m → Θ) × (Fin n → Fin m → ℕ)) :=
  (weightedGibbsPosterior ((productPrior m π₀).prod (replicaAllocationRefMeasure n r m))
    (fun ω ↦ replicaJointWeight p x ω.1 ω.2) (fun _ ↦ 0)).map (fun ω ↦ (ω.1, replicaCount ω.2))
/-- Unfolding definition of `replicaCountPosterior`. -/
theorem replicaCountPosterior_def (p : Θ → 𝓧 → ℝ) (π₀ : Measure Θ)
    (r m : ℕ) {n : ℕ} (x : Fin n → 𝓧) : replicaCountPosterior p π₀ r m x =
      (weightedGibbsPosterior ((productPrior m π₀).prod (replicaAllocationRefMeasure n r m))
        (fun ω ↦ replicaJointWeight p x ω.1 ω.2) (fun _ ↦ 0)).map
          (fun ω ↦ (ω.1, replicaCount ω.2)) := by unfold replicaCountPosterior; rfl

private lemma measurable_replicaJointWeight {p : Θ → 𝓧 → ℝ} {n r m : ℕ} {x : Fin n → 𝓧}
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i)) : Measurable
      (fun ω : (Fin m → Θ) × (Fin n → Fin r → Fin m) ↦ replicaJointWeight p x ω.1 ω.2) := by
  have hslot : ∀ (i : Fin n) (s : Fin r), Measurable
      (fun ω : (Fin m → Θ) × (Fin n → Fin r → Fin m) ↦ p (ω.1 (ω.2 i s)) (x i)) := fun i s ↦ by
    rw [show (fun ω : (Fin m → Θ) × (Fin n → Fin r → Fin m) ↦ p (ω.1 (ω.2 i s)) (x i)) =
      fun ω ↦ ∑ j : Fin m, if ω.2 i s = j then p (ω.1 j) (x i) else 0 by ext; simp]
    exact Finset.measurable_sum Finset.univ fun j _ ↦ Measurable.ite
      (((Measurable.of_discrete (f := fun z : Fin n → Fin r → Fin m ↦ z i s)).comp measurable_snd)
        (measurableSet_singleton j))
      ((hp_meas i).comp ((measurable_pi_apply j).comp measurable_fst)) measurable_const
  simp_rw [replicaJointWeight_def]
  exact (Finset.measurable_prod Finset.univ fun i _ ↦
    Finset.measurable_prod Finset.univ fun s _ ↦ hslot i s).const_mul _

private lemma measurable_replicaTemperedLikelihood {p : Θ → 𝓧 → ℝ} (r : ℕ) {n m : ℕ}
    {x : Fin n → 𝓧} (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i)) :
    Measurable (replicaTemperedLikelihood p r (m := m) x) := by
  rw [show replicaTemperedLikelihood p r (m := m) x = fun θ ↦ ∏ i : Fin n,
    ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i)) ^ r from funext (replicaTemperedLikelihood_def p r x)]
  exact Finset.measurable_prod Finset.univ fun i _ ↦ ((Finset.measurable_sum Finset.univ fun j _ ↦
    (hp_meas i).comp (measurable_pi_apply j)).const_mul _).pow_const r

private lemma integral_nonneg_measurable_eq_toReal_lintegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} (hf_nn : ∀ a, 0 ≤ f a) (hf_meas : Measurable f) :
    ∫ a, f a ∂μ = (∫⁻ a, ENNReal.ofReal (f a) ∂μ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all μ hf_nn) hf_meas.aestronglyMeasurable

/-- **Marginal equality of the replica-augmented posterior**:
marginalizing $c_{1:n}$ out of `replicaCountPosterior` recovers the exact $\alpha = r$ tempered
mixture posterior on $\Theta^m$ under $\Pi^{\otimes m}$. -/
theorem replicaAugmented_marginal_eq {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (r m : ℕ) {n : ℕ} {x : Fin n → 𝓧}
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i)) :
    (replicaCountPosterior p π₀ r m x).fst = weightedGibbsPosterior (productPrior m π₀)
      (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0) := by
  have hA_meas := measurable_replicaJointWeight (r := r) (m := m) hp_meas
  have hZ : weightedGibbsPartition ((productPrior m π₀).prod (replicaAllocationRefMeasure n r m))
      (fun ω : (Fin m → Θ) × (Fin n → Fin r → Fin m) ↦ replicaJointWeight p x ω.1 ω.2)
      (fun _ ↦ 0) = weightedGibbsPartition (productPrior m π₀)
        (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0) := by
    rw [weightedGibbsPartition_def, weightedGibbsPartition_def]
    simp_rw [weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one]
    rw [integral_nonneg_measurable_eq_toReal_lintegral
        ((productPrior m π₀).prod (replicaAllocationRefMeasure n r m))
        (fun ω ↦ replicaJointWeight_nonneg hp_nn x ω.1 ω.2) hA_meas,
      integral_nonneg_measurable_eq_toReal_lintegral (productPrior m π₀)
        (replicaTemperedLikelihood_nonneg hp_nn r x)
        (measurable_replicaTemperedLikelihood r hp_meas)]
    refine congrArg ENNReal.toReal ?_; rw [lintegral_prod _ hA_meas.ennreal_ofReal.aemeasurable]
    exact lintegral_congr fun θ ↦ by
      rw [lintegral_replicaAllocationRefMeasure,
        ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ replicaJointWeight_nonneg hp_nn x θ z),
        sum_replicaJointWeight_eq, replicaTemperedLikelihood_def]
  rw [show (replicaCountPosterior p π₀ r m x).fst =
      (weightedGibbsPosterior ((productPrior m π₀).prod (replicaAllocationRefMeasure n r m))
        (fun ω ↦ replicaJointWeight p x ω.1 ω.2) (fun _ ↦ 0)).fst by
    rw [replicaCountPosterior_def, Measure.fst, Measure.fst, Measure.map_map measurable_fst
      (show Measurable fun ω : (Fin m → Θ) × (Fin n → Fin r → Fin m) ↦ (ω.1, replicaCount ω.2) from
        measurable_fst.prodMk ((Measurable.of_discrete (f := replicaCount)).comp measurable_snd))]
    rfl]; ext s hs
  rw [Measure.fst_apply hs, show (Prod.fst ⁻¹' s : Set ((Fin m → Θ) × (Fin n → Fin r → Fin m))) =
      s ×ˢ Set.univ by ext; simp, weightedGibbsPosterior_apply _ _ _ (hs.prod MeasurableSet.univ),
    weightedGibbsPosterior_apply _ _ _ hs]
  have hZ_nn : 0 ≤ (weightedGibbsPartition (productPrior m π₀)
      (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ := inv_nonneg.mpr <| by
    rw [weightedGibbsPartition_def]; exact integral_nonneg fun θ' ↦ by
      simp [weightedGibbsLikelihood_apply, replicaTemperedLikelihood_nonneg hp_nn r x θ']
  have hdens_meas : Measurable (fun ω : (Fin m → Θ) × (Fin n → Fin r → Fin m) ↦
      ENNReal.ofReal (weightedGibbsDensity
        ((productPrior m π₀).prod (replicaAllocationRefMeasure n r m))
        (fun ω' ↦ replicaJointWeight p x ω'.1 ω'.2) (fun _ ↦ 0) ω)) := by
    simp_rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero,
      mul_one]; exact (hA_meas.const_mul _).ennreal_ofReal
  rw [← Measure.prod_restrict, lintegral_prod _ hdens_meas.aemeasurable]
  refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
  rw [Measure.restrict_univ, lintegral_replicaAllocationRefMeasure]
  simp_rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero,
    mul_one, hZ]
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦
      mul_nonneg hZ_nn (replicaJointWeight_nonneg hp_nn x θ z),
    ← Finset.mul_sum, sum_replicaJointWeight_eq, replicaTemperedLikelihood_def]

/-- When model densities are positive and $\alpha = m\lambda_n / n = r$, the $\theta_{1:m}$-marginal
of `replicaCountPosterior` coincides with `particleProGibbs`. -/
theorem replicaAugmented_marginal_eq_particleProGibbs {𝓧 : Type*} [MeasurableSpace 𝓧]
    (P : Kernel Θ 𝓧) (S : Measure 𝓧 → 𝓧 → ℝ) {n r m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {x : Fin n → 𝓧} {p : Θ → 𝓧 → ℝ} (hp_pos : ∀ θ y, 0 < p θ y) (π₀ : Measure Θ)
    [IsProbabilityMeasure π₀] {lam : ℝ} (hlam : (m : ℝ) * lam / (n : ℝ) = (r : ℝ))
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i))
    (hS : ∀ (θ : Fin m → Θ) (i : Fin n), S (inducedPredictive P (empiricalMeasure θ)) (x i) =
      -Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i))) :
    (replicaCountPosterior p π₀ r m x).fst = particleProGibbs P S π₀ lam x := by
  have hp_nn : ∀ θ y, 0 ≤ p θ y := fun θ y ↦ (hp_pos θ y).le
  rw [replicaAugmented_marginal_eq hp_nn π₀ r m hp_meas, particleProGibbs_def, gibbsPosterior_def]
  have hexp : ∀ θ : Fin m → Θ, Real.exp (-((m : ℝ) * lam * finiteParticleLoss P S x θ)) =
      replicaTemperedLikelihood p r x θ := fun θ ↦ by
    rw [finiteParticleLoss_def, empiricalScore_def]; simp_rw [hS θ]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [show (m : ℝ) * lam * ((n : ℝ)⁻¹ * ∑ i : Fin n,
          -Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i))) =
          -((r : ℝ) * ∑ i : Fin n, Real.log ((m : ℝ)⁻¹ * ∑ j : Fin m, p (θ j) (x i))) by
        rw [Finset.sum_neg_distrib, (div_eq_iff hn0).mp hlam]; field_simp [hn0],
      neg_neg, Finset.mul_sum, Real.exp_sum, replicaTemperedLikelihood_def]
    obtain ⟨j₀⟩ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm))
      (Finset.sum_pos' (fun _ _ ↦ hp_nn _ _) ⟨j₀, Finset.mem_univ j₀, hp_pos (θ j₀) (x i)⟩)),
      mul_comm]
  have hZ : weightedGibbsPartition (productPrior m π₀) (fun _ ↦ 1)
      (fun θ ↦ (m : ℝ) * lam * finiteParticleLoss P S x θ) = weightedGibbsPartition
        (productPrior m π₀) (replicaTemperedLikelihood p r x) (fun _ ↦ 0) := by
    rw [weightedGibbsPartition_def, weightedGibbsPartition_def]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by simp [weightedGibbsLikelihood_apply, hexp θ])
  ext s hs; rw [weightedGibbsPosterior_apply _ _ _ hs, weightedGibbsPosterior_apply _ _ _ hs]
  exact setLIntegral_congr_fun hs fun θ _ ↦ by
    simp [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, hZ, hexp θ]

/-- Under a product prior $\Pi^{\otimes m}$, any separable Gibbs potential
$\sum_{j=1}^m \Phi_j(\theta_j)$ yields the product measure of component `gibbsPosterior`s. -/
theorem gibbsPosterior_productPrior_sum (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    {m : ℕ} {Φ : Fin m → Θ → ℝ} (hΦ : ∀ j : Fin m, Measurable (Φ j)) :
    gibbsPosterior (productPrior m π₀) (fun θ ↦ ∑ j : Fin m, Φ j (θ j)) =
      Measure.pi fun j : Fin m ↦ gibbsPosterior π₀ (Φ j) := by
  have hexp_sum : ∀ θ : Fin m → Θ, Real.exp (-∑ j : Fin m, Φ j (θ j)) =
      ∏ j : Fin m, Real.exp (-Φ j (θ j)) := fun θ ↦ by rw [← Finset.sum_neg_distrib, Real.exp_sum]
  have hZ_prod : gibbsPartition (productPrior m π₀) (fun θ ↦ ∑ j : Fin m, Φ j (θ j)) =
      ∏ j : Fin m, gibbsPartition π₀ (Φ j) := by
    rw [gibbsPartition_eq_integral, productPrior_def]; simp_rw [hexp_sum]
    rw [integral_fintype_prod_eq_prod (fun (j : Fin m) (t : Θ) ↦ Real.exp (-Φ j t))]
    simp_rw [← gibbsPartition_eq_integral]
  have hZ_nn : ∀ j : Fin m, 0 ≤ gibbsPartition π₀ (Φ j) := fun j ↦ by
    rw [gibbsPartition_eq_integral]; exact integral_nonneg fun _ ↦ (Real.exp_pos _).le
  have : ∀ j : Fin m,
      SigmaFinite (π₀.withDensity (fun t ↦ ENNReal.ofReal (gibbsDensity π₀ (Φ j) t))) := fun j ↦ by
    rw [show π₀.withDensity (fun t ↦ ENNReal.ofReal (gibbsDensity π₀ (Φ j) t)) =
      gibbsPosterior π₀ (Φ j) by
        rw [gibbsPosterior_def, weightedGibbsPosterior_def, ← gibbsDensity_def]]
    by_cases hj : Integrable (fun t ↦ Real.exp (-Φ j t)) π₀
    · have := isProbabilityMeasure_gibbsPosterior hj; infer_instance
    · rw [show gibbsPosterior π₀ (Φ j) = 0 by ext s hs; rw [gibbsPosterior_apply _ _ hs]; simp
        [gibbsDensity_apply, gibbsPartition_eq_integral, integral_undef hj]]; infer_instance
  rw [show (Measure.pi fun j : Fin m ↦ gibbsPosterior π₀ (Φ j)) = Measure.pi fun j : Fin m ↦
      π₀.withDensity (fun t ↦ ENNReal.ofReal (gibbsDensity π₀ (Φ j) t)) by
    congr 1; funext j; rw [gibbsPosterior_def, weightedGibbsPosterior_def, ← gibbsDensity_def],
    TauCeti.pi_withDensity (fun _ ↦ π₀)
      (fun j ↦ (measurable_gibbsDensity π₀ (hΦ j)).ennreal_ofReal),
    ← productPrior_def, gibbsPosterior_def, weightedGibbsPosterior_def]
  congr 1; funext θ
  rw [← gibbsDensity_def, gibbsDensity_apply, hZ_prod, hexp_sum, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg]
  · exact Finset.prod_congr rfl fun j _ ↦ congrArg ENNReal.ofReal (gibbsDensity_apply _ _ _).symm
  · exact fun j _ ↦ mul_nonneg (inv_nonneg.mpr (hZ_nn j)) (Real.exp_pos _).le

/-- **Independent component particle conditional**: conditional on $c_{1:n}$, the posterior over
$\theta_{1:m}$ under $\Pi^{\otimes m}$ factorizes into independent component `gibbsPosterior`s. -/
theorem replicaAugmented_particle_conditional {n r m : ℕ} (hm : 0 < m)
    {x : Fin n → 𝓧} {p : Θ → 𝓧 → ℝ} (hp_pos : ∀ θ (i : Fin n), 0 < p θ (x i)) (π₀ : Measure Θ)
    [IsProbabilityMeasure π₀] (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i))
    (c : Fin n → Fin m → ℕ) : weightedGibbsPosterior (productPrior m π₀)
      (fun θ ↦ replicaCountWeight p r x θ c) (fun _ ↦ 0) = Measure.pi fun j : Fin m ↦
        gibbsPosterior π₀ (fun t ↦ -∑ i : Fin n, (c i j : ℝ) * Real.log (p t (x i))) := by
  let C : ℝ := ∏ i : Fin n, (Nat.multinomial Finset.univ (c i) : ℝ) * (m : ℝ)⁻¹ ^ r
  have hC_pos : 0 < C := Finset.prod_pos fun i _ ↦
    mul_pos (Nat.cast_pos.mpr (Nat.multinomial_pos (s := Finset.univ) (f := c i)))
      (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hm)) r)
  let Φ : Fin m → Θ → ℝ := fun j t ↦ -∑ i : Fin n, (c i j : ℝ) * Real.log (p t (x i))
  have hΦ_meas : ∀ j : Fin m, Measurable (Φ j) := fun _ ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hp_meas i).log.const_mul _).neg
  have hexp_prod : ∀ θ : Fin m → Θ,
      replicaCountWeight p r x θ c = C * Real.exp (-∑ j : Fin m, Φ j (θ j)) := fun θ ↦ by
    rw [replicaCountWeight_eq_const_mul_prod, ← Finset.sum_neg_distrib, Real.exp_sum]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_; simp only [Φ, neg_neg, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (hp_pos (θ j) i), mul_comm]
  rw [← gibbsPosterior_productPrior_sum π₀ hΦ_meas, gibbsPosterior_def]
  set Z₁ := weightedGibbsPartition (productPrior m π₀) (fun _ ↦ 1) (fun θ ↦ ∑ j : Fin m, Φ j (θ j))
  have hZ : weightedGibbsPartition (productPrior m π₀)
      (fun θ ↦ replicaCountWeight p r x θ c) (fun _ ↦ 0) = C * Z₁ := by
    rw [weightedGibbsPartition_def, show Z₁ = _ from weightedGibbsPartition_def _ _ _,
      ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun θ ↦ by
      simp [weightedGibbsLikelihood_apply, hexp_prod θ])
  ext s hs; rw [weightedGibbsPosterior_apply _ _ _ hs, weightedGibbsPosterior_apply _ _ _ hs]
  refine setLIntegral_congr_fun hs fun θ _ ↦ ?_
  rw [weightedGibbsDensity_apply, weightedGibbsDensity_apply, hZ, mul_inv]
  simp only [weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one, one_mul, hexp_prod θ]
  congr 1; calc (C⁻¹ * Z₁⁻¹) * (C * Real.exp (-∑ j : Fin m, Φ j (θ j)))
      = (C⁻¹ * C) * (Z₁⁻¹ * Real.exp (-∑ j : Fin m, Φ j (θ j))) := by ring
    _ = Z₁⁻¹ * Real.exp (-∑ j : Fin m, Φ j (θ j)) := by rw [inv_mul_cancel₀ hC_pos.ne', one_mul]

/-- When every component likelihood factor is integrable under $\Pi$, the $j$-th particle marginal
of the count-conditioned posterior equals the $j$-th component `gibbsPosterior`. -/
theorem particleMarginal_replicaAugmented_particle_conditional {n r m : ℕ} (hm : 0 < m)
    {x : Fin n → 𝓧} {p : Θ → 𝓧 → ℝ} (hp_pos : ∀ θ (i : Fin n), 0 < p θ (x i)) (π₀ : Measure Θ)
    [IsProbabilityMeasure π₀] (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i))
    (c : Fin n → Fin m → ℕ)
    (hint : ∀ k : Fin m, Integrable (fun t ↦ ∏ i : Fin n, p t (x i) ^ c i k) π₀) (j : Fin m) :
    particleMarginal (weightedGibbsPosterior (productPrior m π₀)
      (fun θ ↦ replicaCountWeight p r x θ c) (fun _ ↦ 0)) j =
        gibbsPosterior π₀ (fun t ↦ -∑ i : Fin n, (c i j : ℝ) * Real.log (p t (x i))) := by
  rw [replicaAugmented_particle_conditional hm hp_pos π₀ hp_meas c, particleMarginal_def]
  have : ∀ k : Fin m, IsProbabilityMeasure
      (gibbsPosterior π₀ (fun t ↦ -∑ i : Fin n, (c i k : ℝ) * Real.log (p t (x i)))) := fun k ↦ by
    refine isProbabilityMeasure_gibbsPosterior ((hint k).congr (ae_of_all _ fun t ↦ ?_))
    dsimp only; rw [neg_neg, Real.exp_sum]; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (hp_pos t i), mul_comm]
  exact (MeasureTheory.measurePreserving_eval _ j).map_eq

omit [MeasurableSpace Θ] in
private lemma replicaCountWeight_nonneg {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y) (r : ℕ)
    {n m : ℕ} (x : Fin n → 𝓧) (θ : Fin m → Θ) (c : Fin n → Fin m → ℕ) :
    0 ≤ replicaCountWeight p r x θ c := by
  rw [replicaCountWeight_def]
  exact Finset.prod_nonneg fun _ _ ↦ mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (hp_nn _ _) _)

private lemma measurable_replicaCountWeight {p : Θ → 𝓧 → ℝ} (r : ℕ) {n m : ℕ}
    {x : Fin n → 𝓧} (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i))
    (c : Fin n → Fin m → ℕ) :
    Measurable (fun θ : Fin m → Θ ↦ replicaCountWeight p r x θ c) := by
  simp_rw [replicaCountWeight_def]
  exact Finset.measurable_prod Finset.univ fun i _ ↦
    (Finset.measurable_prod Finset.univ fun j _ ↦
      ((hp_meas i).comp (measurable_pi_apply j)).pow_const (c i j)).const_mul _

private lemma replicaJoint_partition_eq {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (π₀ : Measure Θ) (r m : ℕ) {n : ℕ} {x : Fin n → 𝓧}
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i)) :
    weightedGibbsPartition ((productPrior m π₀).prod (replicaAllocationRefMeasure n r m))
        (fun ω : (Fin m → Θ) × (Fin n → Fin r → Fin m) ↦ replicaJointWeight p x ω.1 ω.2)
        (fun _ ↦ 0) =
      weightedGibbsPartition (productPrior m π₀)
        (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0) := by
  have hA_meas := measurable_replicaJointWeight (r := r) (m := m) hp_meas
  rw [weightedGibbsPartition_def, weightedGibbsPartition_def]
  simp_rw [weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one]
  rw [integral_nonneg_measurable_eq_toReal_lintegral
      ((productPrior m π₀).prod (replicaAllocationRefMeasure n r m))
      (fun ω ↦ replicaJointWeight_nonneg hp_nn x ω.1 ω.2) hA_meas,
    integral_nonneg_measurable_eq_toReal_lintegral (productPrior m π₀)
      (replicaTemperedLikelihood_nonneg hp_nn r x)
      (measurable_replicaTemperedLikelihood r hp_meas)]
  refine congrArg ENNReal.toReal ?_; rw [lintegral_prod _ hA_meas.ennreal_ofReal.aemeasurable]
  exact lintegral_congr fun θ ↦ by
    rw [lintegral_replicaAllocationRefMeasure,
      ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ replicaJointWeight_nonneg hp_nn x θ z),
      sum_replicaJointWeight_eq, replicaTemperedLikelihood_def]

private lemma replicaCountPosterior_prod_apply {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (r m : ℕ) {n : ℕ} {x : Fin n → 𝓧}
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i))
    {A : Set (Fin m → Θ)} (hA : MeasurableSet A) {B : Set (Fin n → Fin m → ℕ)}
    (hB : MeasurableSet B) :
    replicaCountPosterior p π₀ r m x (A ×ˢ B) =
      ∫⁻ θ in A, (∑ z : Fin n → Fin r → Fin m,
        (replicaCount ⁻¹' B).indicator (fun z' ↦ ENNReal.ofReal
          ((weightedGibbsPartition (productPrior m π₀)
            (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ *
            replicaJointWeight p x θ z')) z) ∂productPrior m π₀ := by
  have hA_meas := measurable_replicaJointWeight (r := r) (m := m) hp_meas
  have hF_meas : Measurable
      (fun ω : (Fin m → Θ) × (Fin n → Fin r → Fin m) ↦ (ω.1, replicaCount ω.2)) :=
    measurable_fst.prodMk ((Measurable.of_discrete (f := replicaCount)).comp measurable_snd)
  have hZ := replicaJoint_partition_eq hp_nn π₀ r m hp_meas
  have hdens_meas : Measurable (fun ω : (Fin m → Θ) × (Fin n → Fin r → Fin m) ↦
      ENNReal.ofReal (weightedGibbsDensity
        ((productPrior m π₀).prod (replicaAllocationRefMeasure n r m))
        (fun ω' ↦ replicaJointWeight p x ω'.1 ω'.2) (fun _ ↦ 0) ω)) := by
    simp_rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero,
      mul_one]; exact (hA_meas.const_mul _).ennreal_ofReal
  rw [replicaCountPosterior_def, Measure.map_apply hF_meas (hA.prod hB),
    show ((fun ω : (Fin m → Θ) × (Fin n → Fin r → Fin m) ↦ (ω.1, replicaCount ω.2)) ⁻¹'
        (A ×ˢ B)) = A ×ˢ (replicaCount ⁻¹' B) by ext; simp,
    weightedGibbsPosterior_apply _ _ _ (hA.prod MeasurableSet.of_discrete),
    ← Measure.prod_restrict, lintegral_prod _ hdens_meas.aemeasurable]
  refine setLIntegral_congr_fun hA fun θ _ ↦ ?_
  rw [← lintegral_indicator MeasurableSet.of_discrete, lintegral_replicaAllocationRefMeasure]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : z ∈ replicaCount ⁻¹' B <;>
    simp [hz, weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, hZ]

private lemma replicaCountPosterior_prod_singleton {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (r m : ℕ) {n : ℕ} {x : Fin n → 𝓧}
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i))
    {A : Set (Fin m → Θ)} (hA : MeasurableSet A) (c : Fin n → Fin m → ℕ) :
    replicaCountPosterior p π₀ r m x (A ×ˢ {c}) =
      if ∀ i : Fin n, ∑ j : Fin m, c i j = r then
        ∫⁻ θ in A, ENNReal.ofReal ((weightedGibbsPartition (productPrior m π₀)
          (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ *
          replicaCountWeight p r x θ c) ∂productPrior m π₀
      else 0 := by
  have hZ_nn : 0 ≤ (weightedGibbsPartition (productPrior m π₀)
      (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ := inv_nonneg.mpr <| by
    rw [weightedGibbsPartition_def]; exact integral_nonneg fun θ' ↦ by
      simp [weightedGibbsLikelihood_apply, replicaTemperedLikelihood_nonneg hp_nn r x θ']
  rw [replicaCountPosterior_prod_apply hp_nn π₀ r m hp_meas hA (measurableSet_singleton c)]
  have hinner : ∀ θ : Fin m → Θ, (∑ z : Fin n → Fin r → Fin m,
        (replicaCount ⁻¹' ({c} : Set (Fin n → Fin m → ℕ))).indicator (fun z' ↦ ENNReal.ofReal
          ((weightedGibbsPartition (productPrior m π₀)
            (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ *
            replicaJointWeight p x θ z')) z) =
      if ∀ i : Fin n, ∑ j : Fin m, c i j = r then
        ENNReal.ofReal ((weightedGibbsPartition (productPrior m π₀)
          (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ *
          replicaCountWeight p r x θ c)
      else 0 := fun θ ↦ by
    rw [show (∑ z : Fin n → Fin r → Fin m,
        (replicaCount ⁻¹' ({c} : Set (Fin n → Fin m → ℕ))).indicator (fun z' ↦ ENNReal.ofReal
          ((weightedGibbsPartition (productPrior m π₀)
            (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ *
            replicaJointWeight p x θ z')) z) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin n → Fin r → Fin m ↦ replicaCount z = c),
          ENNReal.ofReal ((weightedGibbsPartition (productPrior m π₀)
            (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ *
            replicaJointWeight p x θ z) by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : replicaCount z = c <;> simp [hz],
      ← ENNReal.ofReal_sum_of_nonneg fun z _ ↦
        mul_nonneg hZ_nn (replicaJointWeight_nonneg hp_nn x θ z),
      ← Finset.mul_sum, sum_replicaJointWeight_filter_replicaCount]
    split_ifs <;> simp
  simp_rw [hinner]; split_ifs <;> simp

private lemma replicaCountPosterior_univ_le_one {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (r m : ℕ) {n : ℕ} {x : Fin n → 𝓧}
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i)) :
    replicaCountPosterior p π₀ r m x Set.univ ≤ 1 := by
  have huniv : replicaCountPosterior p π₀ r m x Set.univ =
      (replicaCountPosterior p π₀ r m x).fst Set.univ := by
    rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ]
  rw [huniv, replicaAugmented_marginal_eq hp_nn π₀ r m hp_meas,
    weightedGibbsPosterior_apply _ _ _ MeasurableSet.univ, Measure.restrict_univ]
  set Z := weightedGibbsPartition (productPrior m π₀)
    (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0)
  by_cases hL : Integrable (weightedGibbsLikelihood
      (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0)) (productPrior m π₀)
  · rcases lt_or_ge 0 Z with hZ_pos | hZ_le
    · have hf_int : Integrable (weightedGibbsDensity (productPrior m π₀)
          (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0)) (productPrior m π₀) := by
        rw [weightedGibbsDensity_def]; exact hL.const_mul Z⁻¹
      have hf_nn : 0 ≤ᵐ[productPrior m π₀] weightedGibbsDensity (productPrior m π₀)
          (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0) := ae_of_all _ fun θ ↦ by
        simp only [Pi.zero_apply, weightedGibbsDensity_apply, weightedGibbsLikelihood_apply,
          neg_zero, Real.exp_zero, mul_one]
        exact mul_nonneg (inv_nonneg.mpr hZ_pos.le) (replicaTemperedLikelihood_nonneg hp_nn r x θ)
      rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn, weightedGibbsDensity_def,
        integral_const_mul, show ∫ a, weightedGibbsLikelihood
          (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0) a ∂productPrior m π₀ = Z from
          (weightedGibbsPartition_def _ _ _).symm, inv_mul_cancel₀ hZ_pos.ne', ENNReal.ofReal_one]
    · have hZ_nn : 0 ≤ Z := by
        rw [show Z = _ from weightedGibbsPartition_def _ _ _]
        exact integral_nonneg fun θ ↦ by
          simp [weightedGibbsLikelihood_apply, replicaTemperedLikelihood_nonneg hp_nn r x θ]
      have hZ0 : Z = 0 := le_antisymm hZ_le hZ_nn
      simp [weightedGibbsDensity_apply, show weightedGibbsPartition (productPrior m π₀)
        (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0) = 0 from hZ0]
  · have hZ0 : Z = 0 := by rw [show Z = _ from weightedGibbsPartition_def _ _ _, integral_undef hL]
    simp [weightedGibbsDensity_apply, show weightedGibbsPartition (productPrior m π₀)
      (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0) = 0 from hZ0]

/-- Measurable kernel $\theta_{1:m} \mapsto \mathbb{P}(c_{1:n} \in \cdot \mid \theta_{1:m},
x_{1:n})$ packaging `replicaConditionalCountMeasure` as a `ProbabilityTheory.Kernel`. -/
noncomputable def replicaConditionalCountKernel {p : Θ → 𝓧 → ℝ} (r m : ℕ) {n : ℕ}
    (x : Fin n → 𝓧) (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i)) :
    Kernel (Fin m → Θ) (Fin n → Fin m → ℕ) where
  toFun := replicaConditionalCountMeasure p r x
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    have hw_meas : ∀ z : Fin n → Fin r → Fin m,
        Measurable (fun θ : Fin m → Θ ↦ replicaJointWeight p x θ z) := fun z ↦
      (measurable_replicaJointWeight (r := r) (m := m) hp_meas).comp
        (measurable_id.prodMk measurable_const)
    have hpart_eq : ∀ θ : Fin m → Θ,
        weightedGibbsPartition (replicaAllocationRefMeasure n r m)
          (replicaJointWeight p x θ) (fun _ ↦ 0) =
          ∑ z : Fin n → Fin r → Fin m, replicaJointWeight p x θ z := fun θ ↦ by
      rw [weightedGibbsPartition_def, replicaAllocationRefMeasure_def, integral_finsetSum_measure]
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp [weightedGibbsLikelihood_apply]
      · exact fun _ _ ↦ integrable_dirac (by simp)
    have hpart_meas : Measurable (fun θ : Fin m → Θ ↦
        weightedGibbsPartition (replicaAllocationRefMeasure n r m)
          (replicaJointWeight p x θ) (fun _ ↦ 0)) := by
      simp_rw [hpart_eq]; exact Finset.measurable_sum Finset.univ fun z _ ↦ hw_meas z
    have hval : (fun θ : Fin m → Θ ↦ replicaConditionalCountMeasure p r x θ s) = fun θ ↦
        ∑ z : Fin n → Fin r → Fin m,
          (replicaCount ⁻¹' s).indicator (fun z' ↦ ENNReal.ofReal
            ((weightedGibbsPartition (replicaAllocationRefMeasure n r m)
              (replicaJointWeight p x θ) (fun _ ↦ 0))⁻¹ * replicaJointWeight p x θ z')) z := by
      ext θ
      rw [replicaConditionalCountMeasure_def,
        Measure.map_apply (Measurable.of_discrete (f := replicaCount)) hs,
        weightedGibbsPosterior_apply _ _ _ MeasurableSet.of_discrete,
        ← lintegral_indicator MeasurableSet.of_discrete, lintegral_replicaAllocationRefMeasure]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : z ∈ replicaCount ⁻¹' s <;>
        simp [hz, weightedGibbsDensity_apply, weightedGibbsLikelihood_apply]
    rw [hval]
    refine Finset.measurable_sum Finset.univ fun z _ ↦ ?_
    by_cases hz : z ∈ replicaCount ⁻¹' s
    · simp only [Set.indicator_of_mem hz]
      exact (hpart_meas.inv.mul (hw_meas z)).ennreal_ofReal
    · simp only [Set.indicator_of_notMem hz]; exact measurable_const

/-- Evaluation of `replicaConditionalCountKernel` at $\theta_{1:m}$. -/
@[simp]
theorem replicaConditionalCountKernel_apply {p : Θ → 𝓧 → ℝ} (r m : ℕ) {n : ℕ}
    (x : Fin n → 𝓧) (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i)) (θ : Fin m → Θ) :
    replicaConditionalCountKernel r m x hp_meas θ = replicaConditionalCountMeasure p r x θ := by
  unfold replicaConditionalCountKernel; rfl

/-- When the mixture likelihood sum is positive for every observation,
`replicaConditionalCountKernel` is a Markov kernel. -/
theorem isMarkovKernel_replicaConditionalCountKernel {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (r m : ℕ) {n : ℕ} {x : Fin n → 𝓧} (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i))
    (hsum : ∀ (θ : Fin m → Θ) (i : Fin n), 0 < ∑ l : Fin m, p (θ l) (x i)) :
    IsMarkovKernel (replicaConditionalCountKernel r m x hp_meas) where
  isProbabilityMeasure θ := by
    rw [replicaConditionalCountKernel_apply,
      replicaConditionalCountMeasure_eq_pi_multinomialMeasure hp_nn x θ (hsum θ)]
    have : ∀ i : Fin n, IsProbabilityMeasure (TauCeti.Probability.multinomialMeasure r
        (replicaWeightSimplex hp_nn x θ (hsum θ) i)) := fun i ↦
      TauCeti.Probability.isProbabilityMeasure_multinomialMeasure r _
    infer_instance

/-- **Count conditional disintegration of `replicaCountPosterior`**: on every measurable
rectangle $A \times B$, the joint
augmented posterior `replicaCountPosterior` disintegrates over its $\theta_{1:m}$-marginal against
`replicaConditionalCountMeasure`. -/
theorem replicaCountPosterior_prod_eq_setLIntegral {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (r m : ℕ) {n : ℕ} {x : Fin n → 𝓧}
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i))
    (hsum : ∀ (θ : Fin m → Θ) (i : Fin n), 0 < ∑ l : Fin m, p (θ l) (x i))
    {A : Set (Fin m → Θ)} (hA : MeasurableSet A) {B : Set (Fin n → Fin m → ℕ)}
    (hB : MeasurableSet B) :
    replicaCountPosterior p π₀ r m x (A ×ˢ B) =
      ∫⁻ θ in A, replicaConditionalCountMeasure p r x θ B
        ∂(replicaCountPosterior p π₀ r m x).fst := by
  have hZ_nn : 0 ≤ (weightedGibbsPartition (productPrior m π₀)
      (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ := inv_nonneg.mpr <| by
    rw [weightedGibbsPartition_def]; exact integral_nonneg fun θ' ↦ by
      simp [weightedGibbsLikelihood_apply, replicaTemperedLikelihood_nonneg hp_nn r x θ']
  have hdens_meas : Measurable (fun θ : Fin m → Θ ↦ ENNReal.ofReal
      (weightedGibbsDensity (productPrior m π₀)
        (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0) θ)) := by
    simp_rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero,
      mul_one]
    exact ((measurable_replicaTemperedLikelihood r hp_meas).const_mul _).ennreal_ofReal
  have hB_meas : Measurable (fun θ : Fin m → Θ ↦ replicaConditionalCountMeasure p r x θ B) :=
    Kernel.measurable_coe (replicaConditionalCountKernel r m x hp_meas) hB
  rw [replicaCountPosterior_prod_apply hp_nn π₀ r m hp_meas hA hB,
    replicaAugmented_marginal_eq hp_nn π₀ r m hp_meas, weightedGibbsPosterior_def,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hdens_meas hB_meas hA]
  refine setLIntegral_congr_fun hA fun θ _ ↦ ?_
  have hm_of_i : ∀ _i : Fin n, 0 < m := fun i ↦
    Nat.pos_of_ne_zero fun hm0 ↦ absurd (hsum θ i) (by subst hm0; simp)
  have hL_pos : 0 < replicaTemperedLikelihood p r x θ := by
    rw [replicaTemperedLikelihood_def]
    exact Finset.prod_pos fun i _ ↦ pow_pos
      (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (hm_of_i i))) (hsum θ i)) r
  have hpart_θ : weightedGibbsPartition (replicaAllocationRefMeasure n r m)
      (replicaJointWeight p x θ) (fun _ ↦ 0) = replicaTemperedLikelihood p r x θ := by
    rw [weightedGibbsPartition_def]
    simp_rw [weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one]
    rw [integral_nonneg_measurable_eq_toReal_lintegral _
        (replicaJointWeight_nonneg hp_nn x θ) Measurable.of_discrete,
      lintegral_replicaAllocationRefMeasure,
      ← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ replicaJointWeight_nonneg hp_nn x θ z),
      sum_replicaJointWeight_eq, ← replicaTemperedLikelihood_def,
      ENNReal.toReal_ofReal (replicaTemperedLikelihood_nonneg hp_nn r x θ)]
  rw [Pi.mul_apply, replicaConditionalCountMeasure_def,
    Measure.map_apply (Measurable.of_discrete (f := replicaCount)) hB,
    weightedGibbsPosterior_apply _ _ _ MeasurableSet.of_discrete,
    ← lintegral_indicator MeasurableSet.of_discrete, lintegral_replicaAllocationRefMeasure,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : z ∈ replicaCount ⁻¹' B
  · simp only [Set.indicator_of_mem hz, weightedGibbsDensity_apply, weightedGibbsLikelihood_apply,
      neg_zero, Real.exp_zero, mul_one, hpart_θ]
    rw [← ENNReal.ofReal_mul (mul_nonneg hZ_nn hL_pos.le)]
    congr 1
    calc ((weightedGibbsPartition (productPrior m π₀)
            (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ *
            replicaJointWeight p x θ z)
        = ((weightedGibbsPartition (productPrior m π₀)
            (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ *
            (replicaTemperedLikelihood p r x θ * (replicaTemperedLikelihood p r x θ)⁻¹)) *
            replicaJointWeight p x θ z := by rw [mul_inv_cancel₀ hL_pos.ne', mul_one]
      _ = ((weightedGibbsPartition (productPrior m π₀)
            (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0))⁻¹ *
            replicaTemperedLikelihood p r x θ) *
            ((replicaTemperedLikelihood p r x θ)⁻¹ * replicaJointWeight p x θ z) := by ring
  · simp [hz]

/-- **Composition-product disintegration of `replicaCountPosterior`**: `(replicaCountPosterior p
π₀ r m x).fst ⊗ₘ
replicaConditionalCountKernel r m x hp_meas = replicaCountPosterior p π₀ r m x`. -/
theorem compProd_fst_replicaConditionalCountKernel {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (r m : ℕ) {n : ℕ} {x : Fin n → 𝓧}
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i))
    (hsum : ∀ (θ : Fin m → Θ) (i : Fin n), 0 < ∑ l : Fin m, p (θ l) (x i)) :
    (replicaCountPosterior p π₀ r m x).fst ⊗ₘ replicaConditionalCountKernel r m x hp_meas =
      replicaCountPosterior p π₀ r m x := by
  have hfin_joint : IsFiniteMeasure (replicaCountPosterior p π₀ r m x) :=
    ⟨(replicaCountPosterior_univ_le_one hp_nn π₀ r m hp_meas).trans_lt ENNReal.one_lt_top⟩
  let _ : IsFiniteMeasure (replicaCountPosterior p π₀ r m x).fst := by
    unfold Measure.fst; infer_instance
  let _ : IsMarkovKernel (replicaConditionalCountKernel r m x hp_meas) :=
    isMarkovKernel_replicaConditionalCountKernel hp_nn r m hp_meas hsum
  refine Measure.ext_prod fun {A B} hA hB ↦ ?_
  rw [Measure.compProd_apply_prod hA hB,
    replicaCountPosterior_prod_eq_setLIntegral hp_nn π₀ r m hp_meas hsum hA hB]
  rfl

/-- **Particle conditional of `replicaCountPosterior` given counts $c_{1:n}$**: for every count
array
$c_{1:n}$ with nonzero marginal mass under `replicaCountPosterior`, Bayes conditioning on
$c_{1:n}$ yields `weightedGibbsPosterior (productPrior m π₀) (fun θ ↦ replicaCountWeight p r x θ c)
(fun _ ↦ 0)`. -/
theorem replicaCountPosterior_cond_snd_singleton_apply {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (r m : ℕ) {n : ℕ} {x : Fin n → 𝓧}
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i)) {c : Fin n → Fin m → ℕ}
    (hc : (replicaCountPosterior p π₀ r m x).snd {c} ≠ 0)
    {A : Set (Fin m → Θ)} (hA : MeasurableSet A) :
    ((replicaCountPosterior p π₀ r m x).snd {c})⁻¹ *
        replicaCountPosterior p π₀ r m x (A ×ˢ {c}) =
      weightedGibbsPosterior (productPrior m π₀)
        (fun θ ↦ replicaCountWeight p r x θ c) (fun _ ↦ 0) A := by
  have hfin_joint : IsFiniteMeasure (replicaCountPosterior p π₀ r m x) :=
    ⟨(replicaCountPosterior_univ_le_one hp_nn π₀ r m hp_meas).trans_lt ENNReal.one_lt_top⟩
  have hsnd_eq : (replicaCountPosterior p π₀ r m x).snd {c} =
      replicaCountPosterior p π₀ r m x (Set.univ ×ˢ {c}) := by
    rw [Measure.snd_apply (measurableSet_singleton c)]
    congr 1; ext; simp
  have hsnd_ne_top : (replicaCountPosterior p π₀ r m x).snd {c} ≠ ∞ :=
    hsnd_eq ▸ measure_ne_top _ _
  have hprod_univ := replicaCountPosterior_prod_singleton hp_nn π₀ r m hp_meas
    MeasurableSet.univ c
  rw [← hsnd_eq] at hprod_univ
  have hall : ∀ i : Fin n, ∑ j : Fin m, c i j = r := by
    by_contra hnot; simp only [hnot, ↓reduceIte] at hprod_univ; exact hc hprod_univ
  simp only [hall, imp_true_iff, ↓reduceIte, Measure.restrict_univ] at hprod_univ
  set Z := weightedGibbsPartition (productPrior m π₀)
    (replicaTemperedLikelihood p r (m := m) x) (fun _ ↦ 0)
  have hZ_pos : 0 < Z := by
    by_contra hle; push Not at hle
    have hZ_inv_le : Z⁻¹ ≤ 0 := inv_nonpos.mpr hle
    have hzero : (replicaCountPosterior p π₀ r m x).snd {c} = 0 := by
      rw [hprod_univ]; refine (lintegral_eq_zero_iff
        (((measurable_replicaCountWeight r hp_meas c).const_mul Z⁻¹).ennreal_ofReal)).mpr
        (ae_of_all _ fun θ ↦ ENNReal.ofReal_eq_zero.mpr
          (mul_nonpos_of_nonpos_of_nonneg hZ_inv_le (replicaCountWeight_nonneg hp_nn r x θ c)))
    exact hc hzero
  have hw_meas := measurable_replicaCountWeight r hp_meas c
  have hsnd_mul : (replicaCountPosterior p π₀ r m x).snd {c} =
      ENNReal.ofReal Z⁻¹ * ∫⁻ θ, ENNReal.ofReal (replicaCountWeight p r x θ c)
        ∂productPrior m π₀ := by
    rw [hprod_univ, ← lintegral_const_mul _ hw_meas.ennreal_ofReal]
    exact lintegral_congr fun θ ↦
      ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)
  have hZinv_ne_zero : ENNReal.ofReal Z⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hZ_pos)).ne'
  have hlint_ne_zero :
      (∫⁻ θ, ENNReal.ofReal (replicaCountWeight p r x θ c) ∂productPrior m π₀) ≠ 0 :=
    fun h0 ↦ hc (by rw [hsnd_mul, h0, mul_zero])
  have hlint_ne_top :
      (∫⁻ θ, ENNReal.ofReal (replicaCountWeight p r x θ c) ∂productPrior m π₀) ≠ ∞ :=
    fun htop ↦ hsnd_ne_top (by rw [hsnd_mul, htop, ENNReal.mul_top hZinv_ne_zero])
  set Zc := weightedGibbsPartition (productPrior m π₀)
    (fun θ ↦ replicaCountWeight p r x θ c) (fun _ ↦ 0)
  have hZc_eq : Zc = (∫⁻ θ, ENNReal.ofReal (replicaCountWeight p r x θ c)
      ∂productPrior m π₀).toReal := by
    rw [show Zc = _ from weightedGibbsPartition_def _ _ _]
    simp_rw [weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one]
    exact integral_nonneg_measurable_eq_toReal_lintegral _
      (fun θ ↦ replicaCountWeight_nonneg hp_nn r x θ c) hw_meas
  have hZc_pos : 0 < Zc := hZc_eq ▸ ENNReal.toReal_pos hlint_ne_zero hlint_ne_top
  have hofReal_Zc : ENNReal.ofReal Zc =
      ∫⁻ θ, ENNReal.ofReal (replicaCountWeight p r x θ c) ∂productPrior m π₀ := by
    rw [hZc_eq, ENNReal.ofReal_toReal hlint_ne_top]
  rw [← hofReal_Zc] at hsnd_mul
  rw [replicaCountPosterior_prod_singleton hp_nn π₀ r m hp_meas hA c]
  simp only [hall, imp_true_iff, ↓reduceIte]
  rw [weightedGibbsPosterior_apply _ _ _ hA]
  have hdens_c_meas : Measurable (fun θ : Fin m → Θ ↦ ENNReal.ofReal
      (weightedGibbsDensity (productPrior m π₀)
        (fun θ' ↦ replicaCountWeight p r x θ' c) (fun _ ↦ 0) θ)) := by
    simp_rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero,
      mul_one]
    exact (hw_meas.const_mul _).ennreal_ofReal
  have hpull_A : ∫⁻ θ in A, ENNReal.ofReal (Z⁻¹ * replicaCountWeight p r x θ c)
        ∂productPrior m π₀ =
      (replicaCountPosterior p π₀ r m x).snd {c} *
        ∫⁻ θ in A, ENNReal.ofReal (weightedGibbsDensity (productPrior m π₀)
          (fun θ' ↦ replicaCountWeight p r x θ' c) (fun _ ↦ 0) θ) ∂productPrior m π₀ := by
    rw [hsnd_mul, mul_assoc, ← lintegral_const_mul _ hdens_c_meas,
      ← lintegral_const_mul _ (hdens_c_meas.const_mul _)]
    refine setLIntegral_congr_fun hA fun θ _ ↦ ?_
    rw [weightedGibbsDensity_apply, weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero,
      mul_one, ← ENNReal.ofReal_mul hZc_pos.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le)]
    congr 1
    change Z⁻¹ * replicaCountWeight p r x θ c = Z⁻¹ * (Zc * (Zc⁻¹ * replicaCountWeight p r x θ c))
    rw [← mul_assoc Zc, mul_inv_cancel₀ hZc_pos.ne', one_mul]
  rw [hpull_A, ← mul_assoc, ENNReal.inv_mul_cancel hc hsnd_ne_top, one_mul]

/-- Measure-level `ProbabilityTheory.cond` formulation of
`replicaCountPosterior_cond_snd_singleton_apply`: conditioning `replicaCountPosterior` on
`Prod.snd ⁻¹' {c}` and projecting onto $\theta_{1:m}$ yields the count-weighted Gibbs posterior. -/
theorem map_fst_cond_replicaCountPosterior_eq {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (π₀ : Measure Θ) [IsProbabilityMeasure π₀] (r m : ℕ) {n : ℕ} {x : Fin n → 𝓧}
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i)) {c : Fin n → Fin m → ℕ}
    (hc : (replicaCountPosterior p π₀ r m x).snd {c} ≠ 0) :
    ((replicaCountPosterior p π₀ r m x)[|Prod.snd ⁻¹' {c}]).map Prod.fst =
      weightedGibbsPosterior (productPrior m π₀)
        (fun θ ↦ replicaCountWeight p r x θ c) (fun _ ↦ 0) := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA,
    cond_apply (measurable_snd (measurableSet_singleton c)),
    show (replicaCountPosterior p π₀ r m x) (Prod.snd ⁻¹' {c}) =
      (replicaCountPosterior p π₀ r m x).snd {c} from
      (Measure.snd_apply (measurableSet_singleton c)).symm,
    show Prod.snd ⁻¹' ({c} : Set (Fin n → Fin m → ℕ)) ∩ Prod.fst ⁻¹' A = A ×ˢ {c} by
      ext; simp [and_comm],
    replicaCountPosterior_cond_snd_singleton_apply hp_nn π₀ r m hp_meas hc hA]

/-- Direct link from `replicaCountPosterior` conditioned on counts $c_{1:n}$ to the product of
independent component `gibbsPosterior`s. -/
theorem map_fst_cond_replicaCountPosterior_eq_pi {n r m : ℕ} (hm : 0 < m)
    {x : Fin n → 𝓧} {p : Θ → 𝓧 → ℝ} (hp_nn : ∀ θ y, 0 ≤ p θ y)
    (hp_pos : ∀ θ (i : Fin n), 0 < p θ (x i)) (π₀ : Measure Θ) [IsProbabilityMeasure π₀]
    (hp_meas : ∀ i : Fin n, Measurable fun θ ↦ p θ (x i)) {c : Fin n → Fin m → ℕ}
    (hc : (replicaCountPosterior p π₀ r m x).snd {c} ≠ 0) :
    ((replicaCountPosterior p π₀ r m x)[|Prod.snd ⁻¹' {c}]).map Prod.fst =
      Measure.pi fun j : Fin m ↦
        gibbsPosterior π₀ (fun t ↦ -∑ i : Fin n, (c i j : ℝ) * Real.log (p t (x i))) := by
  rw [map_fst_cond_replicaCountPosterior_eq hp_nn π₀ r m hp_meas hc,
    replicaAugmented_particle_conditional hm hp_pos π₀ hp_meas c]

end ReplicaMeasures

section GaussianConjugate

private lemma gaussianPDFReal_mul_exp_sum_log {n : ℕ} {σSq τSq : ℝ≥0}
    (hσ : 0 < σSq) (hτ : 0 < τSq) (x : Fin n → ℝ) (k : Fin n → ℕ) :
    let N : ℝ≥0 := ∑ i : Fin n, (k i : ℝ≥0); let T : ℝ := ∑ i : Fin n, (k i : ℝ) * x i
    let vSq : ℝ≥0 := (τSq⁻¹ + N * σSq⁻¹)⁻¹; let μ_post : ℝ := (vSq : ℝ) * (σSq : ℝ)⁻¹ * T
    ∃ C > 0, ∀ θ : ℝ, gaussianPDFReal 0 τSq θ *
      Real.exp (-(-∑ i : Fin n, (k i : ℝ) * Real.log (gaussianPDFReal θ σSq (x i)))) =
        C * gaussianPDFReal μ_post vSq θ := by
  intro N T vSq μ_post
  have hσR : 0 < (σSq : ℝ) := NNReal.coe_pos.mpr hσ
  have hτR : 0 < (τSq : ℝ) := NNReal.coe_pos.mpr hτ
  have hvR : 0 < (vSq : ℝ) := NNReal.coe_pos.mpr (by positivity)
  have hv_inv : (vSq : ℝ)⁻¹ = (τSq : ℝ)⁻¹ + (N : ℝ) * (σSq : ℝ)⁻¹ := by simp [vSq]
  let C_log : ℝ := ∑ i : Fin n, (k i : ℝ) * Real.log ((√(2 * π * (σSq : ℝ)))⁻¹)
  let S_xx : ℝ := ∑ i : Fin n, (k i : ℝ) * (x i) ^ 2
  refine ⟨((√(2 * π * (τSq : ℝ)))⁻¹ / (√(2 * π * (vSq : ℝ)))⁻¹) *
      Real.exp (C_log - S_xx / (2 * (σSq : ℝ)) + μ_post ^ 2 / (2 * (vSq : ℝ))),
    by positivity, fun θ ↦ ?_⟩
  have hlog_sum : ∑ i : Fin n, (k i : ℝ) * Real.log (gaussianPDFReal θ σSq (x i)) =
      C_log - ((N : ℝ) * θ ^ 2 - 2 * θ * T + S_xx) / (2 * (σSq : ℝ)) := by
    simp_rw [fun i : Fin n ↦ show (k i : ℝ) * Real.log (gaussianPDFReal θ σSq (x i)) =
        (k i : ℝ) * Real.log ((√(2 * π * (σSq : ℝ)))⁻¹) -
          (k i : ℝ) * (x i - θ) ^ 2 / (2 * (σSq : ℝ)) by
      rw [gaussianPDFReal_def]; dsimp only
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]; ring]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]; congr 2
    rw [show ∑ i : Fin n, (k i : ℝ) * (x i - θ) ^ 2 = ∑ i : Fin n,
        ((k i : ℝ) * θ ^ 2 - 2 * θ * ((k i : ℝ) * x i) + (k i : ℝ) * (x i) ^ 2) from
      Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    simp [N, T, S_xx]
  have hμ_rel : (vSq : ℝ)⁻¹ * μ_post = (σSq : ℝ)⁻¹ * T := by
    simp only [μ_post]; rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hvR.ne', one_mul]
  have hquad : θ ^ 2 / (2 * (τSq : ℝ)) + ((N : ℝ) * θ ^ 2 - 2 * θ * T + S_xx) / (2 * (σSq : ℝ)) =
      (θ - μ_post) ^ 2 / (2 * (vSq : ℝ)) - μ_post ^ 2 / (2 * (vSq : ℝ)) +
        S_xx / (2 * (σSq : ℝ)) := by
    calc θ ^ 2 / (2 * (τSq : ℝ)) + ((N : ℝ) * θ ^ 2 - 2 * θ * T + S_xx) / (2 * (σSq : ℝ))
        = ((τSq : ℝ)⁻¹ + (N : ℝ) * (σSq : ℝ)⁻¹) * (θ ^ 2 / 2) - ((σSq : ℝ)⁻¹ * T) * θ +
            S_xx / (2 * (σSq : ℝ)) := by field_simp [hτR.ne', hσR.ne']; ring
      _ = (vSq : ℝ)⁻¹ * (θ ^ 2 / 2) - ((vSq : ℝ)⁻¹ * μ_post) * θ +
            S_xx / (2 * (σSq : ℝ)) := by rw [← hv_inv, hμ_rel]
      _ = (θ - μ_post) ^ 2 / (2 * (vSq : ℝ)) - μ_post ^ 2 / (2 * (vSq : ℝ)) +
            S_xx / (2 * (σSq : ℝ)) := by field_simp [hvR.ne', hσR.ne']; ring
  have hB : (√(2 * π * (vSq : ℝ)))⁻¹ ≠ 0 := by positivity
  rw [neg_neg, hlog_sum, gaussianPDFReal_def, gaussianPDFReal_def]; dsimp only
  have hexp : -(θ - 0) ^ 2 / (2 * (τSq : ℝ)) +
      (C_log - ((N : ℝ) * θ ^ 2 - 2 * θ * T + S_xx) / (2 * (σSq : ℝ))) =
      (C_log - S_xx / (2 * (σSq : ℝ)) + μ_post ^ 2 / (2 * (vSq : ℝ))) +
        (-(θ - μ_post) ^ 2 / (2 * (vSq : ℝ))) := by
    have h1 : -(θ - 0) ^ 2 / (2 * (τSq : ℝ)) = -(θ ^ 2 / (2 * (τSq : ℝ))) := by ring
    have h2 : -(θ - μ_post) ^ 2 / (2 * (vSq : ℝ)) = -((θ - μ_post) ^ 2 / (2 * (vSq : ℝ))) := by ring
    linarith [hquad]
  rw [mul_assoc, ← Real.exp_add, hexp, Real.exp_add]
  (conv_lhs => rw [← div_mul_cancel₀ (√(2 * π * (τSq : ℝ)))⁻¹ hB]); ring

/-- **Section 6.2 Gaussian conjugate blocked Gibbs update**: for $P_\theta = \mathcal{N}(\theta,
\sigma^2)$ and $\Pi = \mathcal{N}(0, \tau^2)$, the $j$-th particle conditional equals
`gaussianReal μ_j vSq` with $v_j^2 = (\tau^{-2} + N_j \sigma^{-2})^{-1}$ and
$\mu_j = v_j^2 \sigma^{-2} T_j$. -/
theorem gaussianConjugate_particle_conditional {n m : ℕ} {σSq τSq : ℝ≥0} (hσ : 0 < σSq)
    (hτ : 0 < τSq) (x : Fin n → ℝ) (c : Fin n → Fin m → ℕ) (j : Fin m) :
    let N_j : ℝ≥0 := ∑ i : Fin n, (c i j : ℝ≥0); let T_j : ℝ := ∑ i : Fin n, (c i j : ℝ) * x i
    let vSq : ℝ≥0 := (τSq⁻¹ + N_j * σSq⁻¹)⁻¹; let μ_j : ℝ := (vSq : ℝ) * (σSq : ℝ)⁻¹ * T_j
    gibbsPosterior (gaussianReal 0 τSq)
      (fun θ ↦ -∑ i : Fin n, (c i j : ℝ) * Real.log (gaussianPDFReal θ σSq (x i))) =
        gaussianReal μ_j vSq := by
  intro N_j T_j vSq μ_j
  obtain ⟨C, hC_pos, hC⟩ := gaussianPDFReal_mul_exp_sum_log hσ hτ x (fun i ↦ c i j)
  have hvSq_pos : 0 < vSq := by positivity
  let Φ : ℝ → ℝ := fun θ ↦ -∑ i : Fin n, (c i j : ℝ) * Real.log (gaussianPDFReal θ σSq (x i))
  change gibbsPosterior (gaussianReal 0 τSq) Φ = gaussianReal μ_j vSq
  have hZ : gibbsPartition (gaussianReal 0 τSq) Φ = C := by
    rw [gibbsPartition_eq_integral, integral_gaussianReal_eq_integral_smul hτ.ne']
    simp_rw [smul_eq_mul, Φ, hC, integral_const_mul]
    rw [integral_gaussianPDFReal_eq_one μ_j hvSq_pos.ne', mul_one]
  have hΦ_meas : Measurable Φ := (Finset.measurable_sum Finset.univ fun _ _ ↦
    (measurable_uncurry_gaussianPDFReal.comp
      (measurable_id.prodMk (measurable_const.prodMk measurable_const))).log.const_mul _).neg
  rw [gibbsPosterior_def, weightedGibbsPosterior_def, ← gibbsDensity_def]
  simp_rw [gibbsDensity_apply, hZ]
  rw [gaussianReal_of_var_ne_zero 0 hτ.ne', gaussianReal_of_var_ne_zero μ_j hvSq_pos.ne',
    ← withDensity_mul _ (measurable_gaussianPDF 0 τSq)
      (show Measurable fun θ ↦ ENNReal.ofReal (C⁻¹ * Real.exp (-Φ θ)) from
        (hΦ_meas.neg.exp.const_mul _).ennreal_ofReal)]
  congr 1; funext θ; rw [Pi.mul_apply, gaussianPDF_def, gaussianPDF_def]; dsimp only
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 τSq θ)]; congr 1
  calc gaussianPDFReal 0 τSq θ * (C⁻¹ * Real.exp (-Φ θ))
      = C⁻¹ * (gaussianPDFReal 0 τSq θ * Real.exp (-Φ θ)) := by ring
    _ = C⁻¹ * (C * gaussianPDFReal μ_j vSq θ) := by rw [hC θ]
    _ = gaussianPDFReal μ_j vSq θ := by rw [← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]

/-- Non-vacuity witness on $\mathbb{R}$: for the Section 6.2 Gaussian model with `0 < m` and
`0 < σSq`, `replicaCountPosterior` is a genuine probability measure. -/
theorem isProbabilityMeasure_gaussianReplicaCountPosterior {n r m : ℕ} (hm : 0 < m)
    {σSq τSq : ℝ≥0} (hσ : 0 < σSq) (x : Fin n → ℝ) :
    IsProbabilityMeasure
      (replicaCountPosterior (fun t y ↦ gaussianPDFReal t σSq y) (gaussianReal 0 τSq) r m x) where
  measure_univ := by
    have hp_nn : ∀ t y : ℝ, 0 ≤ gaussianPDFReal t σSq y := fun t y ↦ gaussianPDFReal_nonneg t σSq y
    have hp_meas : ∀ i : Fin n, Measurable (fun t : ℝ ↦ gaussianPDFReal t σSq (x i)) := fun _ ↦
      measurable_uncurry_gaussianPDFReal.comp
        (measurable_id.prodMk (measurable_const.prodMk measurable_const))
    let M : ℝ := (√(2 * π * (σSq : ℝ)))⁻¹
    have hpdf_le : ∀ t y : ℝ, gaussianPDFReal t σSq y ≤ M := fun t y ↦ by
      rw [gaussianPDFReal_def]; dsimp only
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))
    let B : ℝ := ∏ _i : Fin n, ((m : ℝ)⁻¹ * ∑ _j : Fin m, M) ^ r
    have hm_inv_nn : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
    have hbdd : ∀ θ : Fin m → ℝ, ‖weightedGibbsLikelihood
        (replicaTemperedLikelihood (fun t y ↦ gaussianPDFReal t σSq y) r (m := m) x)
        (fun _ ↦ 0) θ‖ ≤ B := fun θ ↦ by
      rw [weightedGibbsLikelihood_apply, neg_zero, Real.exp_zero, mul_one,
        Real.norm_of_nonneg (replicaTemperedLikelihood_nonneg hp_nn r x θ),
        replicaTemperedLikelihood_def]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg
        (mul_nonneg hm_inv_nn (Finset.sum_nonneg fun _ _ ↦ hp_nn _ _)) _) fun i _ ↦ ?_
      exact pow_le_pow_left₀ (mul_nonneg hm_inv_nn (Finset.sum_nonneg fun _ _ ↦ hp_nn _ _))
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hpdf_le (θ j) (x i)) hm_inv_nn) r
    obtain ⟨j₀⟩ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    have hprob := isProbabilityMeasure_weightedGibbsPosterior
      (ψ₀ := productPrior m (gaussianReal 0 τSq))
      (A := replicaTemperedLikelihood (fun t y ↦ gaussianPDFReal t σSq y) r (m := m) x)
      (Φ := fun _ ↦ 0) (ae_of_all _ fun θ ↦ by
        rw [replicaTemperedLikelihood_def]
        exact Finset.prod_pos fun i _ ↦ pow_pos (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hm))
          (Finset.sum_pos' (fun _ _ ↦ hp_nn _ _)
            ⟨j₀, Finset.mem_univ j₀, gaussianPDFReal_pos (θ j₀) σSq (x i) hσ.ne'⟩)) r)
      (Integrable.of_bound
        ((measurable_replicaTemperedLikelihood r hp_meas).aestronglyMeasurable.congr
          (ae_of_all _ fun θ ↦ by simp [weightedGibbsLikelihood_apply])) B (ae_of_all _ hbdd))
    have huniv : (replicaCountPosterior (fun t y ↦ gaussianPDFReal t σSq y)
        (gaussianReal 0 τSq) r m x).fst Set.univ = 1 := by
      rw [replicaAugmented_marginal_eq hp_nn (gaussianReal 0 τSq) r m hp_meas]
      exact hprob.measure_univ
    rwa [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ] at huniv

end GaussianConjugate

section ExponentialFamilyConjugate

variable {E 𝓧 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Natural-parameter exponential-family density
$p_\eta(y) = h(y)\exp(\langle \eta, T(y)\rangle - A(\eta))$. -/
noncomputable def expFamilyDensity (h : 𝓧 → ℝ) (T : 𝓧 → E) (A : E → ℝ) (η : E) (y : 𝓧) : ℝ :=
  h y * Real.exp (inner ℝ η (T y) - A η)
/-- Unfolding definition of `expFamilyDensity`. -/
theorem expFamilyDensity_def (h : 𝓧 → ℝ) (T : 𝓧 → E) (A : E → ℝ) (η : E) (y : 𝓧) :
    expFamilyDensity h T A η y = h y * Real.exp (inner ℝ η (T y) - A η) := by
  unfold expFamilyDensity; rfl

/-- Conjugate exponential-family prior measure
$\mathrm{d}\Pi(\eta) \propto \exp(\langle \eta, T_0\rangle - n_0
A(\eta))\,\mathrm{d}\mu_0(\eta)$. -/
noncomputable def expFamilyConjugatePrior [MeasurableSpace E] (μ₀ : Measure E)
    (T₀ : E) (n₀ : ℝ) (A : E → ℝ) : Measure E :=
  gibbsPosterior μ₀ (fun η ↦ -(inner ℝ η T₀ - n₀ * A η))
/-- Unfolding definition of `expFamilyConjugatePrior`. -/
theorem expFamilyConjugatePrior_def [MeasurableSpace E] (μ₀ : Measure E) (T₀ : E) (n₀ : ℝ)
    (A : E → ℝ) : expFamilyConjugatePrior μ₀ T₀ n₀ A =
      gibbsPosterior μ₀ (fun η ↦ -(inner ℝ η T₀ - n₀ * A η)) := by
  unfold expFamilyConjugatePrior; rfl

/-- When the unnormalized conjugate prior weight $\exp(\langle \eta, T_0\rangle - n_0 A(\eta))$ is
$\mu_0$-integrable with strictly positive integral, `expFamilyConjugatePrior` is a probability
measure (Appendix B.6). -/
theorem isProbabilityMeasure_expFamilyConjugatePrior [MeasurableSpace E] (μ₀ : Measure E)
    (T₀ : E) (n₀ : ℝ) (A : E → ℝ)
    (hpos : 0 < ∫ η, Real.exp (inner ℝ η T₀ - n₀ * A η) ∂μ₀)
    (hint : Integrable (fun η ↦ Real.exp (inner ℝ η T₀ - n₀ * A η)) μ₀) :
    IsProbabilityMeasure (expFamilyConjugatePrior μ₀ T₀ n₀ A) := by
  let _ : NeZero μ₀ := ⟨fun h0 ↦ by simp [h0] at hpos⟩
  rw [expFamilyConjugatePrior_def]
  exact isProbabilityMeasure_gibbsPosterior (by simpa only [neg_neg] using hint)

/-- **Appendix B.6 conjugate exponential-family particle update**: updating the conjugate prior by
$\prod_{i=1}^n p_\eta(x_i)^{c_{i,j}}$ yields the exact same conjugate family with
$T_j = T_0 + \sum_{i=1}^n c_{i,j} T(x_i)$ and $n_j = n_0 + \sum_{i=1}^n c_{i,j}$. -/
theorem expFamilyConjugate_particle_conditional [MeasurableSpace E] {n m : ℕ} (μ₀ : Measure E)
    (h : 𝓧 → ℝ) (T : 𝓧 → E) (A : E → ℝ) (T₀ : E) (n₀ : ℝ) (x : Fin n → 𝓧)
    (hh : ∀ i : Fin n, 0 < h (x i))
    (hprior : Integrable (fun η ↦ Real.exp (inner ℝ η T₀ - n₀ * A η)) μ₀) (c : Fin n → Fin m → ℕ)
    (j : Fin m) : let T_j : E := T₀ + ∑ i : Fin n, (c i j : ℝ) • T (x i)
    let n_j : ℝ := n₀ + ∑ i : Fin n, (c i j : ℝ)
    gibbsPosterior (gibbsPosterior μ₀ (fun η ↦ -(inner ℝ η T₀ - n₀ * A η)))
      (fun η ↦ -∑ i : Fin n,
        (c i j : ℝ) * Real.log (h (x i) * Real.exp (inner ℝ η (T (x i)) - A η))) =
        gibbsPosterior μ₀ (fun η ↦ -(inner ℝ η T_j - n_j * A η)) := by
  intro T_j n_j
  rw [gibbsPosterior_eq_tilted μ₀, gibbsPosterior_eq_tilted (μ₀.tilted _),
    MeasureTheory.tilted_tilted (by simpa [neg_neg] using hprior :
      Integrable (fun η ↦ Real.exp (- -(inner ℝ η T₀ - n₀ * A η))) μ₀)]
  let C_h : ℝ := -∑ i : Fin n, (c i j : ℝ) * Real.log (h (x i))
  have hpot : (fun η : E ↦ (-(inner ℝ η T₀ - n₀ * A η)) + (-∑ i : Fin n, (c i j : ℝ) *
      Real.log (h (x i) * Real.exp (inner ℝ η (T (x i)) - A η)))) =
      fun η : E ↦ -(inner ℝ η T_j - n_j * A η) + C_h := by
    ext η
    have hlog : ∑ i : Fin n, (c i j : ℝ) *
        Real.log (h (x i) * Real.exp (inner ℝ η (T (x i)) - A η)) =
        (∑ i : Fin n, (c i j : ℝ) * Real.log (h (x i))) +
          inner ℝ η (∑ i : Fin n, (c i j : ℝ) • T (x i)) - (∑ i : Fin n, (c i j : ℝ)) * A η := by
      simp_rw [fun i : Fin n ↦ show (c i j : ℝ) *
          Real.log (h (x i) * Real.exp (inner ℝ η (T (x i)) - A η)) =
          (c i j : ℝ) * Real.log (h (x i)) + inner ℝ η ((c i j : ℝ) • T (x i)) -
            (c i j : ℝ) * A η by
        rw [Real.log_mul (hh i).ne' (Real.exp_pos _).ne', Real.log_exp, inner_smul_right]; ring]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← inner_sum, ← Finset.sum_mul]
    rw [hlog, show inner ℝ η T_j = inner ℝ η T₀ + inner ℝ η (∑ i : Fin n, (c i j : ℝ) • T (x i))
      from inner_add_right η T₀ _]; simp only [n_j, C_h]; ring
  rw [show ((fun η : E ↦ - -(inner ℝ η T₀ - n₀ * A η)) + fun η : E ↦ - -∑ i : Fin n, (c i j : ℝ) *
        Real.log (h (x i) * Real.exp (inner ℝ η (T (x i)) - A η))) =
      fun η : E ↦ -((-(inner ℝ η T₀ - n₀ * A η)) + (-∑ i : Fin n, (c i j : ℝ) *
        Real.log (h (x i) * Real.exp (inner ℝ η (T (x i)) - A η)))) by
    ext η; simp only [Pi.add_apply]; ring,
    ← gibbsPosterior_eq_tilted, hpot, gibbsPosterior_add_const]

/-- Reformulation of `expFamilyConjugate_particle_conditional` on `expFamilyConjugatePrior` and
`expFamilyDensity`. -/
theorem expFamilyConjugatePrior_particle_conditional [MeasurableSpace E] {n m : ℕ} (μ₀ : Measure E)
    (h : 𝓧 → ℝ) (T : 𝓧 → E) (A : E → ℝ) (T₀ : E) (n₀ : ℝ) (x : Fin n → 𝓧)
    (hh : ∀ i : Fin n, 0 < h (x i))
    (hprior : Integrable (fun η ↦ Real.exp (inner ℝ η T₀ - n₀ * A η)) μ₀) (c : Fin n → Fin m → ℕ)
    (j : Fin m) : gibbsPosterior (expFamilyConjugatePrior μ₀ T₀ n₀ A)
      (fun η ↦ -∑ i : Fin n, (c i j : ℝ) * Real.log (expFamilyDensity h T A η (x i))) =
        expFamilyConjugatePrior μ₀ (T₀ + ∑ i : Fin n, (c i j : ℝ) • T (x i))
          (n₀ + ∑ i : Fin n, (c i j : ℝ)) A := by
  simp_rw [expFamilyConjugatePrior_def, expFamilyDensity_def]
  exact expFamilyConjugate_particle_conditional μ₀ h T A T₀ n₀ x hh hprior c j

end ExponentialFamilyConjugate
end Papers.arxiv_2610_01818
