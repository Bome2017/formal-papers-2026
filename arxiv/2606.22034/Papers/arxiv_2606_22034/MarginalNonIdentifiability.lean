module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Auditing
   Combinatorial Randomness from Finite Transcripts", arXiv:2606.22034 (v1),
   https://arxiv.org/abs/2606.22034v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22034.AuditModel

/-!
# Marginal Non-Identifiability and Marginal-Preserving Alternative Families

This module formalizes single-coordinate and pair marginals on $\Omega_{m,k}$ via `PMF` and
`MeasureTheory.integral`, Proposition 1 (marginal non-identifiability via four-label alternating
perturbations $P_\theta$), and the Section 4 controlled alternatives (block-cluster,
band-repulsion, and pair-injection) from Faruk Alpay and Levent Sarioglu, *"Auditing Combinatorial
Randomness from Finite Transcripts"* (`arXiv:2606.22034v1`), under standard Lean axioms.

## Main declarations

* `singleMarginal`, `pairMarginal`, `HasUniformSingleMarginals`, `sum_singleMarginal`,
  `singleMarginal_uniformDrawLaw`: coordinate and pair inclusion probabilities on `PMF`.
* `AreFourDistinct`, `quadPerturbation`, `quadPerturbedLaw`, `marginal_non_identifiability`:
  Proposition 1 (non-uniform laws with exact uniform single marginals $k / m$ for $2 \le k \le
  m - 2$).
* `pmfMix`, `blockClusterLaw`, `bandRepulsionLaw`, `bandRepulsionLaw_ne_uniformDrawLaw`,
  `pairInjectionLaw`, `pairMarginal_pairInjectionLaw`: convex mixtures and Section 4 controlled
  alternatives.

## Source correspondence

* `main.tex` (`arXiv:2606.22034v1`):
  * Section 3, Proposition 1 (lines 205–226): `quadPerturbation`, `quadPerturbedLaw`,
    `hasUniformSingleMarginals_quadPerturbedLaw`, `marginal_non_identifiability`.
  * Section 4, *Alternative families* (lines 335–346): `blockClusterLaw`, `bandRepulsionLaw`,
    `pairInjectionLaw`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22034

open Finset MeasureTheory
open scoped ENNReal

/-! ### 1. Single-coordinate and pair marginals of a `PMF` draw law -/

/-- The single-coordinate marginal $\Pr_P(i \in X) = \mathbb{E}_P[x_i(X)]$ of $P$ at label $i$. -/
noncomputable def singleMarginal {m k : ℕ} (P : PMF (DrawSpace m k)) (i : Fin m) : ℝ :=
  ∫ S, incidenceVec S i ∂P.toMeasure

/-- Definitional unfolding of `singleMarginal`. -/
theorem singleMarginal_def {m k : ℕ} (P : PMF (DrawSpace m k)) (i : Fin m) :
    singleMarginal P i = ∫ S, incidenceVec S i ∂P.toMeasure := by rfl

/-- `singleMarginal P i` as the sum of $P(S)$ over draws $S \in \Omega_{m,k}$ containing $i$. -/
theorem singleMarginal_eq_sum_ite {m k : ℕ} (P : PMF (DrawSpace m k)) (i : Fin m) :
    singleMarginal P i = ∑ S : DrawSpace m k, if i ∈ S.1 then (P S).toReal else 0 := by
  rw [singleMarginal_def, integral_pmf_toMeasure]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [incidenceVec_def]; split_ifs <;> ring

/-- Single-coordinate marginals are nonnegative. -/
theorem singleMarginal_nonneg {m k : ℕ} (P : PMF (DrawSpace m k)) (i : Fin m) :
    0 ≤ singleMarginal P i :=
  integral_nonneg fun S ↦ (incidenceVec_mem_Icc S i).1

/-- Single-coordinate marginals are at most $1$. -/
theorem singleMarginal_le_one {m k : ℕ} (P : PMF (DrawSpace m k)) (i : Fin m) :
    singleMarginal P i ≤ 1 := by
  rw [singleMarginal_def]
  calc ∫ S, incidenceVec S i ∂P.toMeasure
      ≤ ∫ _, (1 : ℝ) ∂P.toMeasure :=
        integral_mono Integrable.of_finite Integrable.of_finite
          fun S ↦ (incidenceVec_mem_Icc S i).2
    _ = 1 := by simp

/-- For every draw law $P$ on $\Omega_{m,k}$, the single-coordinate marginals sum to $k$. -/
@[simp, grind =]
theorem sum_singleMarginal {m k : ℕ} (P : PMF (DrawSpace m k)) :
    ∑ i : Fin m, singleMarginal P i = (k : ℝ) := by
  simp only [singleMarginal_def, integral_pmf_toMeasure]
  rw [Finset.sum_comm]
  have hS : ∀ S : DrawSpace m k,
      ∑ i : Fin m, (P S).toReal * incidenceVec S i = (P S).toReal * (k : ℝ) :=
    fun S ↦ by rw [← Finset.mul_sum, sum_incidenceVec]
  simp_rw [hS, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

/-- The pair marginal $\Pr_P(i \in X \wedge j \in X) = \mathbb{E}_P[x_i(X) x_j(X)]$ of $P$. -/
noncomputable def pairMarginal {m k : ℕ} (P : PMF (DrawSpace m k)) (i j : Fin m) : ℝ :=
  ∫ S, incidenceVec S i * incidenceVec S j ∂P.toMeasure

/-- Definitional unfolding of `pairMarginal`. -/
theorem pairMarginal_def {m k : ℕ} (P : PMF (DrawSpace m k)) (i j : Fin m) :
    pairMarginal P i j = ∫ S, incidenceVec S i * incidenceVec S j ∂P.toMeasure := by rfl

/-- `pairMarginal P i j` as the sum of $P(S)$ over draws containing both $i$ and $j$. -/
theorem pairMarginal_eq_sum_ite {m k : ℕ} (P : PMF (DrawSpace m k)) (i j : Fin m) :
    pairMarginal P i j =
      ∑ S : DrawSpace m k, if i ∈ S.1 ∧ j ∈ S.1 then (P S).toReal else 0 := by
  rw [pairMarginal_def, integral_pmf_toMeasure]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [incidenceVec_def, incidenceVec_def]
  by_cases hi : i ∈ S.1 <;> by_cases hj : j ∈ S.1 <;> simp [hi, hj]

/-- Pair marginals are symmetric in $i$ and $j$. -/
theorem pairMarginal_comm {m k : ℕ} (P : PMF (DrawSpace m k)) (i j : Fin m) :
    pairMarginal P i j = pairMarginal P j i := by
  simp only [pairMarginal_def, mul_comm]

/-- Diagonal pair marginals coincide with single-coordinate marginals. -/
@[simp, grind =]
theorem pairMarginal_self {m k : ℕ} (P : PMF (DrawSpace m k)) (i : Fin m) :
    pairMarginal P i i = singleMarginal P i := by
  simp only [pairMarginal_def, singleMarginal_def, incidenceVec_mul_self]

/-- A draw law $P$ on $\Omega_{m,k}$ has uniform single-coordinate marginals if
$\Pr_P(i \in X) = k / m$ for every label $i \in \mathrm{Fin}\, m$. -/
def HasUniformSingleMarginals {m k : ℕ} (P : PMF (DrawSpace m k)) : Prop :=
  ∀ i : Fin m, singleMarginal P i = (k : ℝ) / (m : ℝ)

/-- Definitional unfolding of `HasUniformSingleMarginals`. -/
theorem hasUniformSingleMarginals_def {m k : ℕ} (P : PMF (DrawSpace m k)) :
    HasUniformSingleMarginals P =
      (∀ i : Fin m, singleMarginal P i = (k : ℝ) / (m : ℝ)) := by rfl

/-- Equivalence characterization of `HasUniformSingleMarginals`. -/
@[simp, grind =]
theorem hasUniformSingleMarginals_iff {m k : ℕ} (P : PMF (DrawSpace m k)) :
    HasUniformSingleMarginals P ↔ ∀ i : Fin m, singleMarginal P i = (k : ℝ) / (m : ℝ) := Iff.rfl

/-- Action of a label permutation $\sigma \in \mathrm{Perm}(\mathrm{Fin}\, m)$ on $\Omega_{m,k}$. -/
def permDrawSpace {m k : ℕ} (σ : Equiv.Perm (Fin m)) : DrawSpace m k ≃ DrawSpace m k where
  toFun S := ⟨S.1.map σ.toEmbedding, by rw [Finset.card_map, S.2]⟩
  invFun S := ⟨S.1.map σ.symm.toEmbedding, by rw [Finset.card_map, S.2]⟩
  left_inv S := by ext i; simp
  right_inv S := by ext i; simp

@[simp, grind =]
theorem mem_permDrawSpace_iff {m k : ℕ} (σ : Equiv.Perm (Fin m)) (S : DrawSpace m k) (i : Fin m) :
    i ∈ (permDrawSpace σ S).1 ↔ σ.symm i ∈ S.1 := by
  simp only [permDrawSpace, Equiv.coe_fn_mk, Finset.mem_map, Equiv.toEmbedding_apply]
  exact ⟨fun ⟨j, hj, h⟩ ↦ h ▸ by simpa using hj, fun hi ↦ ⟨σ.symm i, hi, σ.apply_symm_apply i⟩⟩

@[simp, grind =]
theorem incidenceVec_permDrawSpace {m k : ℕ} (σ : Equiv.Perm (Fin m)) (S : DrawSpace m k)
    (i : Fin m) :
    incidenceVec (permDrawSpace σ S) i = incidenceVec S (σ.symm i) := by
  simp only [incidenceVec_def, mem_permDrawSpace_iff]

/-- Under the uniform draw law $U$, all single-coordinate marginals are equal. -/
theorem singleMarginal_uniformDrawLaw_eq {m k : ℕ} (hkm : k ≤ m) (i j : Fin m) :
    singleMarginal (uniformDrawLaw m k hkm) i = singleMarginal (uniformDrawLaw m k hkm) j := by
  rw [singleMarginal_def, singleMarginal_def, integral_pmf_toMeasure, integral_pmf_toMeasure,
    ← Equiv.sum_comp (permDrawSpace (k := k) (Equiv.swap i j))]
  exact Finset.sum_congr rfl fun S _ ↦ by simp [incidenceVec_permDrawSpace]

/-- Every single-coordinate marginal of the exact uniform draw law $U$ equals $k / m$. -/
@[simp, grind =]
theorem singleMarginal_uniformDrawLaw {m k : ℕ} (hkm : k ≤ m) (i : Fin m) :
    singleMarginal (uniformDrawLaw m k hkm) i = (k : ℝ) / (m : ℝ) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fin.pos i).ne'
  have hsum := sum_singleMarginal (uniformDrawLaw m k hkm)
  have hconst : ∑ j : Fin m, singleMarginal (uniformDrawLaw m k hkm) j =
      (m : ℝ) * singleMarginal (uniformDrawLaw m k hkm) i := by
    rw [Finset.sum_congr rfl fun j _ ↦ singleMarginal_uniformDrawLaw_eq hkm j i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst] at hsum
  exact eq_div_of_mul_eq hm_ne (by linarith)

/-- The exact uniform draw law $U$ on $\Omega_{m,k}$ has uniform single-coordinate marginals. -/
theorem hasUniformSingleMarginals_uniformDrawLaw {m k : ℕ} (hkm : k ≤ m) :
    HasUniformSingleMarginals (uniformDrawLaw m k hkm) :=
  fun i ↦ singleMarginal_uniformDrawLaw hkm i

/-- For $2 \le k$ and distinct labels $a \ne b$, exactly $\binom{m - 2}{k - 2}$ draws in
$\Omega_{m,k}$ contain both $a$ and $b$. -/
theorem card_pairDraws {m k : ℕ} (hk : 2 ≤ k) {a b : Fin m} (hab : a ≠ b) :
    (Finset.univ.filter (fun S : DrawSpace m k ↦ a ∈ S.1 ∧ b ∈ S.1)).card =
      Nat.choose (m - 2) (k - 2) := by
  let R : Finset (Fin m) := (Finset.univ.erase a).erase b
  have hbU : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hcardR : R.card = m - 2 := by
    rw [Finset.card_erase_of_mem hbU, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]; omega
  rw [← hcardR, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun S _ ↦ (S.1.erase a).erase b) ?_ ?_ ?_
  · intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨haS, hbS⟩
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [Finset.mem_erase, Finset.mem_univ, and_true, R] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
    · have hbSa : b ∈ S.1.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
      rw [Finset.card_erase_of_mem hbSa, Finset.card_erase_of_mem haS, S.2]; omega
  · intro S₁ hS₁ S₂ hS₂ heq
    rcases (Finset.mem_filter.mp hS₁).2 with ⟨ha₁, hb₁⟩
    rcases (Finset.mem_filter.mp hS₂).2 with ⟨ha₂, hb₂⟩
    apply Subtype.ext; ext x
    by_cases hxa : x = a
    · subst hxa; simp [ha₁, ha₂]
    · by_cases hxb : x = b
      · subst hxb; simp [hb₁, hb₂]
      · simpa [Finset.mem_erase, hxa, hxb] using Finset.ext_iff.mp heq x
  · intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTR, hcardT⟩
    have haT : a ∉ T := fun h ↦ by have := hTR h; simp [R] at this
    have hbT : b ∉ T := fun h ↦ by have := hTR h; simp [R] at this
    refine ⟨⟨insert a (insert b T), by
      rw [Finset.card_insert_of_notMem (by simp [hab, haT]),
        Finset.card_insert_of_notMem hbT, hcardT]; omega⟩, by simp, ?_⟩
    ext x
    by_cases hxa : x = a
    · subst hxa; simp [haT]
    · by_cases hxb : x = b
      · subst hxb; simp [hbT]
      · simp [Finset.mem_erase, hxa, hxb]

/-- Under the uniform draw law $U$ with $2 \le k \le m$, any pair of distinct labels has strictly
positive pair marginal. -/
theorem pairMarginal_uniformDrawLaw_pos {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) {a b : Fin m}
    (hab : a ≠ b) :
    0 < pairMarginal (uniformDrawLaw m k hkm) a b := by
  rw [pairMarginal_eq_sum_ite, ← Finset.sum_filter]
  simp only [uniformDrawLaw_apply_toReal, Finset.sum_const, card_pairDraws hk hab, nsmul_eq_mul]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (inv_pos.mpr (Nat.cast_pos.mpr (Nat.choose_pos hkm)))

/-! ### 2. Proposition 1: Four-label perturbation and marginal non-identifiability -/

/-- Four labels $a, b, c, d \in \mathrm{Fin}\, m$ are pairwise distinct. -/
def AreFourDistinct {m : ℕ} (a b c d : Fin m) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

/-- Definitional unfolding of `AreFourDistinct`. -/
theorem areFourDistinct_def {m : ℕ} (a b c d : Fin m) :
    AreFourDistinct a b c d = (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by rfl

/-- When $4 \le m$, there exist four pairwise distinct labels in $\mathrm{Fin}\, m$. -/
theorem exists_areFourDistinct {m : ℕ} (hm : 4 ≤ m) :
    ∃ a b c d : Fin m, AreFourDistinct a b c d := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have hval := congrArg Fin.val h <;> dsimp at hval <;> omega

/-- The four-label alternating perturbation from Proposition 1:
$h_{a,b,c,d}(S) = x_a(S) x_b(S) + x_c(S) x_d(S) - x_a(S) x_c(S) - x_b(S) x_d(S)$. -/
def quadPerturbation {m k : ℕ} (a b c d : Fin m) (S : DrawSpace m k) : ℝ :=
  incidenceVec S a * incidenceVec S b + incidenceVec S c * incidenceVec S d -
    incidenceVec S a * incidenceVec S c - incidenceVec S b * incidenceVec S d

/-- Definitional unfolding of `quadPerturbation`. -/
theorem quadPerturbation_def {m k : ℕ} (a b c d : Fin m) (S : DrawSpace m k) :
    quadPerturbation a b c d S =
      incidenceVec S a * incidenceVec S b + incidenceVec S c * incidenceVec S d -
        incidenceVec S a * incidenceVec S c - incidenceVec S b * incidenceVec S d := by rfl

/-- Algebraic factorization $h_{a,b,c,d}(S) = (x_a(S) - x_d(S)) (x_b(S) - x_c(S))$. -/
theorem quadPerturbation_eq_mul_sub {m k : ℕ} (a b c d : Fin m) (S : DrawSpace m k) :
    quadPerturbation a b c d S =
      (incidenceVec S a - incidenceVec S d) * (incidenceVec S b - incidenceVec S c) := by
  rw [quadPerturbation_def]; ring

/-- Every value of `quadPerturbation a b c d S` lies in $[-1, 1]$. -/
theorem abs_quadPerturbation_le_one {m k : ℕ} (a b c d : Fin m) (S : DrawSpace m k) :
    |quadPerturbation a b c d S| ≤ 1 := by
  rw [quadPerturbation_eq_mul_sub, abs_mul]
  have h1 : |incidenceVec S a - incidenceVec S d| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(incidenceVec_mem_Icc S a).1, (incidenceVec_mem_Icc S d).2],
      by linarith [(incidenceVec_mem_Icc S a).2, (incidenceVec_mem_Icc S d).1]⟩
  have h2 : |incidenceVec S b - incidenceVec S c| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(incidenceVec_mem_Icc S b).1, (incidenceVec_mem_Icc S c).2],
      by linarith [(incidenceVec_mem_Icc S b).2, (incidenceVec_mem_Icc S c).1]⟩
  simpa using mul_le_mul h1 h2 (abs_nonneg _) zero_le_one

private theorem quadPerturbation_swap_ad {m k : ℕ} {a b c d : Fin m}
    (habcd : AreFourDistinct a b c d) (S : DrawSpace m k) :
    quadPerturbation a b c d (permDrawSpace (Equiv.swap a d) S) = -quadPerturbation a b c d S := by
  rcases habcd with ⟨hab, hac, _, _, hbd, hcd⟩
  simp only [quadPerturbation_eq_mul_sub, incidenceVec_permDrawSpace, Equiv.symm_swap,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab.symm hbd,
    Equiv.swap_apply_of_ne_of_ne hac.symm hcd]; ring

private theorem quadPerturbation_swap_bc {m k : ℕ} {a b c d : Fin m}
    (habcd : AreFourDistinct a b c d) (S : DrawSpace m k) :
    quadPerturbation a b c d (permDrawSpace (Equiv.swap b c) S) = -quadPerturbation a b c d S := by
  rcases habcd with ⟨hab, hac, _, _, hbd, hcd⟩
  simp only [quadPerturbation_eq_mul_sub, incidenceVec_permDrawSpace, Equiv.symm_swap,
    Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab hac,
    Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm]; ring

/-- The perturbation $h_{a,b,c,d}(S)$ sums to zero over $\Omega_{m,k}$. -/
theorem sum_quadPerturbation_eq_zero {m k : ℕ} {a b c d : Fin m}
    (habcd : AreFourDistinct a b c d) :
    ∑ S : DrawSpace m k, quadPerturbation a b c d S = 0 := by
  have hswap := Equiv.sum_comp (permDrawSpace (k := k) (Equiv.swap a d)) (quadPerturbation a b c d)
  simp only [quadPerturbation_swap_ad habcd, Finset.sum_neg_distrib] at hswap
  linarith

/-- For every label $i \in \mathrm{Fin}\, m$, $h_{a,b,c,d}(S)$ is orthogonal to $x_i(S)$. -/
theorem sum_quadPerturbation_mul_incidenceVec_eq_zero {m k : ℕ} {a b c d : Fin m}
    (habcd : AreFourDistinct a b c d) (i : Fin m) :
    ∑ S : DrawSpace m k, quadPerturbation a b c d S * incidenceVec S i = 0 := by
  by_cases hiad : i ≠ a ∧ i ≠ d
  · have hswap := Equiv.sum_comp (permDrawSpace (k := k) (Equiv.swap a d))
      (fun S ↦ quadPerturbation a b c d S * incidenceVec S i)
    simp only [quadPerturbation_swap_ad habcd, incidenceVec_permDrawSpace, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne hiad.1 hiad.2, neg_mul, Finset.sum_neg_distrib] at hswap
    linarith
  · have hibc : i ≠ b ∧ i ≠ c := by
      rcases habcd with ⟨hab, hac, _, _, hbd, hcd⟩
      rw [not_and_or, not_ne_iff, not_ne_iff] at hiad
      rcases hiad with rfl | rfl
      · exact ⟨hab, hac⟩
      · exact ⟨hbd.symm, hcd.symm⟩
    have hswap := Equiv.sum_comp (permDrawSpace (k := k) (Equiv.swap b c))
      (fun S ↦ quadPerturbation a b c d S * incidenceVec S i)
    simp only [quadPerturbation_swap_bc habcd, incidenceVec_permDrawSpace, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne hibc.1 hibc.2, neg_mul, Finset.sum_neg_distrib] at hswap
    linarith

/-- The perturbed law $P_\theta(S) = \binom{m}{k}^{-1} (1 + \theta h_{a,b,c,d}(S))$ from
Proposition 1, valid for every $|\theta| \le 1$. -/
noncomputable def quadPerturbedLaw {m k : ℕ} (hkm : k ≤ m) {a b c d : Fin m}
    (habcd : AreFourDistinct a b c d) (θ : ℝ) (hθ : |θ| ≤ 1) : PMF (DrawSpace m k) :=
  pmfOfReal
    (fun S ↦ (Nat.choose m k : ℝ)⁻¹ * (1 + θ * quadPerturbation a b c d S))
    (fun S ↦ mul_nonneg (by positivity) (by
      have hprod : |θ * quadPerturbation a b c d S| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul hθ (abs_quadPerturbation_le_one a b c d S)
          (abs_nonneg _) zero_le_one
      linarith [(abs_le.mp hprod).1]))
    (by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_quadPerturbation_eq_zero habcd, mul_zero, add_zero, Finset.sum_const,
        Finset.card_univ, card_drawSpace, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne')])

@[simp, grind =]
theorem quadPerturbedLaw_apply {m k : ℕ} (hkm : k ≤ m) {a b c d : Fin m}
    (habcd : AreFourDistinct a b c d) (θ : ℝ) (hθ : |θ| ≤ 1) (S : DrawSpace m k) :
    quadPerturbedLaw hkm habcd θ hθ S =
      ENNReal.ofReal ((Nat.choose m k : ℝ)⁻¹ * (1 + θ * quadPerturbation a b c d S)) :=
  pmfOfReal_apply _ _ _ S

theorem quadPerturbedLaw_apply_toReal {m k : ℕ} (hkm : k ≤ m) {a b c d : Fin m}
    (habcd : AreFourDistinct a b c d) (θ : ℝ) (hθ : |θ| ≤ 1) (S : DrawSpace m k) :
    (quadPerturbedLaw hkm habcd θ hθ S).toReal =
      (Nat.choose m k : ℝ)⁻¹ * (1 + θ * quadPerturbation a b c d S) :=
  pmfOfReal_apply_toReal _ _ _ S

/-- Every single-coordinate marginal of `quadPerturbedLaw` equals $k / m$. -/
@[simp, grind =]
theorem singleMarginal_quadPerturbedLaw {m k : ℕ} (hkm : k ≤ m) {a b c d : Fin m}
    (habcd : AreFourDistinct a b c d) (θ : ℝ) (hθ : |θ| ≤ 1) (i : Fin m) :
    singleMarginal (quadPerturbedLaw hkm habcd θ hθ) i = (k : ℝ) / (m : ℝ) := by
  have hexp : singleMarginal (quadPerturbedLaw hkm habcd θ hθ) i =
      singleMarginal (uniformDrawLaw m k hkm) i +
        (Nat.choose m k : ℝ)⁻¹ * θ *
          ∑ S : DrawSpace m k, quadPerturbation a b c d S * incidenceVec S i := by
    rw [singleMarginal_def, singleMarginal_def, integral_pmf_toMeasure, integral_pmf_toMeasure,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ by
      simp only [quadPerturbedLaw_apply_toReal, uniformDrawLaw_apply_toReal]; ring
  rw [hexp, sum_quadPerturbation_mul_incidenceVec_eq_zero habcd i, mul_zero, add_zero,
    singleMarginal_uniformDrawLaw]

/-- `quadPerturbedLaw` has exact uniform single-coordinate marginals $k / m$. -/
theorem hasUniformSingleMarginals_quadPerturbedLaw {m k : ℕ} (hkm : k ≤ m) {a b c d : Fin m}
    (habcd : AreFourDistinct a b c d) (θ : ℝ) (hθ : |θ| ≤ 1) :
    HasUniformSingleMarginals (quadPerturbedLaw hkm habcd θ hθ) :=
  fun i ↦ singleMarginal_quadPerturbedLaw hkm habcd θ hθ i

private theorem sum_quadPerturbation_mul_ab_pos {m k : ℕ} (hk : 2 ≤ k) (hkm2 : k + 2 ≤ m)
    {a b c d : Fin m} (habcd : AreFourDistinct a b c d) :
    0 < ∑ S : DrawSpace m k,
      quadPerturbation a b c d S * (incidenceVec S a * incidenceVec S b) := by
  rcases habcd with ⟨hab, hac, had, hbc, hbd, hcd⟩
  let R : Finset (Fin m) := (((Finset.univ.erase a).erase b).erase c).erase d
  have hcardR : R.card = m - 4 := by
    have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    have hc : c ∈ (Finset.univ.erase a).erase b :=
      Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ c⟩⟩
    have hd : d ∈ ((Finset.univ.erase a).erase b).erase c :=
      Finset.mem_erase.mpr ⟨hcd.symm, Finset.mem_erase.mpr ⟨hbd.symm,
        Finset.mem_erase.mpr ⟨had.symm, Finset.mem_univ d⟩⟩⟩
    rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨T, hTR, hcardT⟩ := Finset.le_card_iff_exists_subset_card.mp (by omega : k - 2 ≤ R.card)
  have haT : a ∉ T := fun h ↦ by have := hTR h; simp [R] at this
  have hbT : b ∉ T := fun h ↦ by have := hTR h; simp [R] at this
  have hcT : c ∉ T := fun h ↦ by have := hTR h; simp [R] at this
  have hdT : d ∉ T := fun h ↦ by have := hTR h; simp [R] at this
  let S₀ : DrawSpace m k := ⟨insert a (insert b T), by
    rw [Finset.card_insert_of_notMem (by simp [hab, haT]),
      Finset.card_insert_of_notMem hbT, hcardT]; omega⟩
  have hS₀ : quadPerturbation a b c d S₀ * (incidenceVec S₀ a * incidenceVec S₀ b) = 1 := by
    rw [quadPerturbation_eq_mul_sub]
    simp [S₀, incidenceVec_def, hac.symm, hbc.symm, had.symm, hbd.symm, hcT, hdT]
  have hnn : ∀ S : DrawSpace m k,
      0 ≤ quadPerturbation a b c d S * (incidenceVec S a * incidenceVec S b) := fun S ↦ by
    rw [quadPerturbation_eq_mul_sub]
    simp only [incidenceVec_def]
    by_cases ha : a ∈ S.1 <;> by_cases hb : b ∈ S.1 <;>
      by_cases hc : c ∈ S.1 <;> by_cases hd : d ∈ S.1 <;> simp [ha, hb, hc, hd]
  refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ?_
  rw [← hS₀]
  exact Finset.single_le_sum (fun S _ ↦ hnn S) (Finset.mem_univ S₀)

/-- When $2 \le k$, $k + 2 \le m$, and $\theta \ne 0$, the pair marginal at $(a, b)$ under
`quadPerturbedLaw` differs from the uniform pair marginal. -/
theorem pairMarginal_quadPerturbedLaw_ne_uniformDrawLaw {m k : ℕ} (hk : 2 ≤ k)
    (hkm2 : k + 2 ≤ m) {a b c d : Fin m} (habcd : AreFourDistinct a b c d)
    (θ : ℝ) (hθ : |θ| ≤ 1) (hθ_ne : θ ≠ 0) :
    pairMarginal (quadPerturbedLaw (k := k) (by omega) habcd θ hθ) a b ≠
      pairMarginal (uniformDrawLaw m k (by omega)) a b := by
  have hkm : k ≤ m := by omega
  intro heq
  have hsub : (Nat.choose m k : ℝ)⁻¹ * θ *
      ∑ S : DrawSpace m k,
        quadPerturbation a b c d S * (incidenceVec S a * incidenceVec S b) = 0 := by
    rw [← sub_eq_zero.mpr heq, pairMarginal_def, pairMarginal_def, integral_pmf_toMeasure,
      integral_pmf_toMeasure, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by
      simp only [quadPerturbedLaw_apply_toReal, uniformDrawLaw_apply_toReal]; ring
  have hchoose_ne : ((Nat.choose m k : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.choose_pos hkm).ne')
  exact mul_ne_zero (mul_ne_zero hchoose_ne hθ_ne)
    (sum_quadPerturbation_mul_ab_pos hk hkm2 habcd).ne' hsub

/-- When $2 \le k$, $k + 2 \le m$, and $\theta \ne 0$, `quadPerturbedLaw` is non-uniform. -/
theorem quadPerturbedLaw_ne_uniformDrawLaw {m k : ℕ} (hk : 2 ≤ k) (hkm2 : k + 2 ≤ m)
    {a b c d : Fin m} (habcd : AreFourDistinct a b c d) (θ : ℝ) (hθ : |θ| ≤ 1)
    (hθ_ne : θ ≠ 0) :
    quadPerturbedLaw (k := k) (by omega) habcd θ hθ ≠ uniformDrawLaw m k (by omega) :=
  fun heq ↦ pairMarginal_quadPerturbedLaw_ne_uniformDrawLaw hk hkm2 habcd θ hθ hθ_ne (by rw [heq])

/-- **Proposition 1 (Marginal non-identifiability)**: For $2 \le k \le m - 2$ (written on
$\mathbb{N}$ as $2 \le k$ and $k + 2 \le m$), there exists a non-uniform law $P$ on $\Omega_{m,k}$
with exact uniform single-coordinate marginals $k / m$ and altered pair marginals. -/
theorem marginal_non_identifiability {m k : ℕ} (hk : 2 ≤ k) (hkm2 : k + 2 ≤ m) :
    ∃ P : PMF (DrawSpace m k),
      P ≠ uniformDrawLaw m k (by omega) ∧
      HasUniformSingleMarginals P ∧
      ∃ i j : Fin m, i ≠ j ∧
        pairMarginal P i j ≠ pairMarginal (uniformDrawLaw m k (by omega)) i j := by
  obtain ⟨a, b, c, d, habcd⟩ := exists_areFourDistinct (m := m) (by omega)
  have h1 : |(1 : ℝ)| ≤ 1 := by norm_num
  refine ⟨quadPerturbedLaw (k := k) (by omega) habcd 1 h1,
    quadPerturbedLaw_ne_uniformDrawLaw hk hkm2 habcd 1 h1 one_ne_zero,
    hasUniformSingleMarginals_quadPerturbedLaw (k := k) (by omega) habcd 1 h1,
    a, b, habcd.1,
    pairMarginal_quadPerturbedLaw_ne_uniformDrawLaw hk hkm2 habcd 1 h1 one_ne_zero⟩

/-! ### 3. Convex mixtures of `PMF` draw laws -/

/-- Convex mixture $(1 - \rho) P + \rho Q$ of draw laws $P, Q$ with weight $\rho \in [0, 1]$. -/
noncomputable def pmfMix {m k : ℕ} (P Q : PMF (DrawSpace m k)) (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) : PMF (DrawSpace m k) :=
  pmfOfReal
    (fun S ↦ (1 - ρ) * (P S).toReal + ρ * (Q S).toReal)
    (fun S ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hρ₁) ENNReal.toReal_nonneg)
      (mul_nonneg hρ₀ ENNReal.toReal_nonneg))
    (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_pmf_toReal]; ring)

@[simp, grind =]
theorem pmfMix_apply {m k : ℕ} (P Q : PMF (DrawSpace m k)) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (S : DrawSpace m k) :
    pmfMix P Q ρ hρ₀ hρ₁ S = ENNReal.ofReal ((1 - ρ) * (P S).toReal + ρ * (Q S).toReal) :=
  pmfOfReal_apply _ _ _ S

theorem pmfMix_apply_toReal {m k : ℕ} (P Q : PMF (DrawSpace m k)) (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (S : DrawSpace m k) :
    (pmfMix P Q ρ hρ₀ hρ₁ S).toReal = (1 - ρ) * (P S).toReal + ρ * (Q S).toReal :=
  pmfOfReal_apply_toReal _ _ _ S

/-- Expectation under `pmfMix P Q ρ` is the convex combination of expectations. -/
theorem integral_pmfMix {m k : ℕ} (P Q : PMF (DrawSpace m k)) (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (f : DrawSpace m k → ℝ) :
    ∫ S, f S ∂(pmfMix P Q ρ hρ₀ hρ₁).toMeasure =
      (1 - ρ) * (∫ S, f S ∂P.toMeasure) + ρ * (∫ S, f S ∂Q.toMeasure) := by
  simp only [integral_pmf_toMeasure, pmfMix_apply_toReal, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun S _ ↦ by ring

/-- Single-coordinate marginals of `pmfMix P Q ρ`. -/
@[simp, grind =]
theorem singleMarginal_pmfMix {m k : ℕ} (P Q : PMF (DrawSpace m k)) (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (i : Fin m) :
    singleMarginal (pmfMix P Q ρ hρ₀ hρ₁) i =
      (1 - ρ) * singleMarginal P i + ρ * singleMarginal Q i :=
  integral_pmfMix P Q ρ hρ₀ hρ₁ (fun S ↦ incidenceVec S i)

/-- Pair marginals of `pmfMix P Q ρ`. -/
@[simp, grind =]
theorem pairMarginal_pmfMix {m k : ℕ} (P Q : PMF (DrawSpace m k)) (ρ : ℝ) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ 1) (i j : Fin m) :
    pairMarginal (pmfMix P Q ρ hρ₀ hρ₁) i j =
      (1 - ρ) * pairMarginal P i j + ρ * pairMarginal Q i j :=
  integral_pmfMix P Q ρ hρ₀ hρ₁ (fun S ↦ incidenceVec S i * incidenceVec S j)

/-- Convex mixtures preserve uniform single-coordinate marginals. -/
theorem HasUniformSingleMarginals.pmfMix {m k : ℕ} {P Q : PMF (DrawSpace m k)}
    (hP : HasUniformSingleMarginals P) (hQ : HasUniformSingleMarginals Q)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    HasUniformSingleMarginals (pmfMix P Q ρ hρ₀ hρ₁) := fun i ↦ by
  rw [singleMarginal_pmfMix, hP i, hQ i]; ring

/-! ### 4. Section 4 controlled alternative: block-cluster -/

/-- Embedding of `Fin k` into `Fin m` indexing the $b$-th contiguous block when $k \mid m$. -/
def blockEmb {m k : ℕ} (hdvd : k ∣ m) (b : Fin (m / k)) : Fin k ↪ Fin m where
  toFun r := ⟨b.val * k + r.val, by
    have hmul : (m / k) * k = m := Nat.div_mul_cancel hdvd
    have hb : (b.val + 1) * k ≤ (m / k) * k := Nat.mul_le_mul_right k b.isLt
    calc b.val * k + r.val < b.val * k + k := Nat.add_lt_add_left r.isLt _
      _ = (b.val + 1) * k := by ring
      _ ≤ m := by omega⟩
  inj' r₁ r₂ h := Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)

@[simp, grind =]
theorem blockEmb_apply_val {m k : ℕ} (hdvd : k ∣ m) (b : Fin (m / k)) (r : Fin k) :
    (blockEmb hdvd b r).val = b.val * k + r.val := by rfl

/-- The $b$-th contiguous block draw $\{b k, \dots, (b + 1) k - 1\} \in \Omega_{m,k}$. -/
def blockDraw {m k : ℕ} (hdvd : k ∣ m) (b : Fin (m / k)) : DrawSpace m k :=
  ⟨Finset.univ.map (blockEmb hdvd b), by simp⟩

/-- A label $i \in \mathrm{Fin}\, m$ lies in `blockDraw hdvd b` iff $\lfloor i / k \rfloor = b$. -/
theorem mem_blockDraw_iff_div {m k : ℕ} (hdvd : k ∣ m) (b : Fin (m / k)) (i : Fin m) :
    i ∈ (blockDraw hdvd b).1 ↔ i.val / k = b.val := by
  simp only [blockDraw, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff, blockEmb_apply_val]
  constructor
  · rintro ⟨r, hr⟩
    rw [← hr, Nat.add_comm, Nat.add_mul_div_right _ _ (Fin.pos r),
      Nat.div_eq_zero_iff.mpr (Or.inr r.isLt), Nat.zero_add]
  · intro hdiv
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [zero_dvd_iff] at hdvd; exact absurd hdvd (Fin.pos i).ne'
      · exact hk
    exact ⟨⟨i.val % k, Nat.mod_lt _ hk⟩, by rw [← hdiv, Nat.div_add_mod']⟩

/-- The pure block-cluster law $U_{\mathrm{block}}$ selecting one of the $m / k$ contiguous blocks
uniformly at random. -/
noncomputable def pureBlockLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m) :
    PMF (DrawSpace m k) :=
  pmfOfReal
    (fun S ↦ ((m / k : ℕ) : ℝ)⁻¹ *
      ∑ b : Fin (m / k), if S = blockDraw hdvd b then (1 : ℝ) else 0)
    (fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
    (by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.div_pos hkm hk).ne'))

/-- Expectation under `pureBlockLaw`. -/
theorem integral_pureBlockLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    (f : DrawSpace m k → ℝ) :
    ∫ S, f S ∂(pureBlockLaw hk hkm hdvd).toMeasure =
      ((m / k : ℕ) : ℝ)⁻¹ * ∑ b : Fin (m / k), f (blockDraw hdvd b) := by
  rw [integral_pmf_toMeasure]
  simp only [pureBlockLaw, pmfOfReal_apply_toReal, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by simp

/-- Every single-coordinate marginal of `pureBlockLaw` equals $k / m$. -/
@[simp, grind =]
theorem singleMarginal_pureBlockLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    (i : Fin m) :
    singleMarginal (pureBlockLaw hk hkm hdvd) i = (k : ℝ) / (m : ℝ) := by
  rw [singleMarginal_def, integral_pureBlockLaw]
  have hmulN : (m / k) * k = m := Nat.div_mul_cancel hdvd
  let b₀ : Fin (m / k) := ⟨i.val / k, (Nat.div_lt_iff_lt_mul hk).mpr (by omega)⟩
  have hsum : (∑ b : Fin (m / k), incidenceVec (blockDraw hdvd b) i) = 1 := by
    simp only [incidenceVec_def, mem_blockDraw_iff_div]
    rw [Finset.sum_eq_single b₀ (fun b _ hb ↦ by
      have : i.val / k ≠ b.val := fun h ↦ hb (Fin.ext h.symm); simp [this])
      (fun h ↦ absurd (Finset.mem_univ b₀) h)]
    simp [b₀]
  rw [hsum, mul_one]
  have hmul : ((m / k : ℕ) : ℝ) * (k : ℝ) = (m : ℝ) := by exact_mod_cast hmulN
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hdiv_ne : ((m / k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.div_pos hkm hk).ne'
  rw [← hmul]; field_simp

/-- `pureBlockLaw` has exact uniform single-coordinate marginals $k / m$. -/
theorem hasUniformSingleMarginals_pureBlockLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hdvd : k ∣ m) :
    HasUniformSingleMarginals (pureBlockLaw hk hkm hdvd) :=
  fun i ↦ singleMarginal_pureBlockLaw hk hkm hdvd i

/-- Labels in the same block ($\lfloor i / k \rfloor = \lfloor j / k \rfloor$) have pair marginal
$k / m$ under `pureBlockLaw`. -/
theorem pairMarginal_pureBlockLaw_of_eq {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    {i j : Fin m} (hij : i.val / k = j.val / k) :
    pairMarginal (pureBlockLaw hk hkm hdvd) i j = (k : ℝ) / (m : ℝ) := by
  rw [pairMarginal_def, integral_pureBlockLaw, ← singleMarginal_pureBlockLaw hk hkm hdvd i,
    singleMarginal_def, integral_pureBlockLaw]
  congr 1; refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [incidenceVec_def, mem_blockDraw_iff_div, ← hij]; split_ifs <;> ring

/-- Labels in distinct blocks ($\lfloor i / k \rfloor \ne \lfloor j / k \rfloor$) have zero pair
marginal under `pureBlockLaw`. -/
theorem pairMarginal_pureBlockLaw_of_ne {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    {i j : Fin m} (hij : i.val / k ≠ j.val / k) :
    pairMarginal (pureBlockLaw hk hkm hdvd) i j = 0 := by
  rw [pairMarginal_def, integral_pureBlockLaw]
  have hzero : ∀ b : Fin (m / k),
      incidenceVec (blockDraw hdvd b) i * incidenceVec (blockDraw hdvd b) j = 0 := fun b ↦ by
    simp only [incidenceVec_def, mem_blockDraw_iff_div]
    by_cases hi : i.val / k = b.val
    · have hj : j.val / k ≠ b.val := by omega
      simp [hi, hj]
    · simp [hi]
  simp [hzero]

/-- The Section 4 controlled **block-cluster** alternative $(1 - \rho) U + \rho U_{\mathrm{block}}$
with clustering strength $\rho \in [0, 1]$. -/
noncomputable def blockClusterLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : PMF (DrawSpace m k) :=
  pmfMix (uniformDrawLaw m k hkm) (pureBlockLaw hk hkm hdvd) ρ hρ₀ hρ₁

/-- Definitional unfolding of `blockClusterLaw`. -/
theorem blockClusterLaw_def {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    blockClusterLaw hk hkm hdvd ρ hρ₀ hρ₁ =
      pmfMix (uniformDrawLaw m k hkm) (pureBlockLaw hk hkm hdvd) ρ hρ₀ hρ₁ := by rfl

/-- Every single-coordinate marginal of `blockClusterLaw` equals $k / m$. -/
@[simp, grind =]
theorem singleMarginal_blockClusterLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (i : Fin m) :
    singleMarginal (blockClusterLaw hk hkm hdvd ρ hρ₀ hρ₁) i = (k : ℝ) / (m : ℝ) :=
  HasUniformSingleMarginals.pmfMix (hasUniformSingleMarginals_uniformDrawLaw hkm)
    (hasUniformSingleMarginals_pureBlockLaw hk hkm hdvd) ρ hρ₀ hρ₁ i

/-- The block-cluster alternative preserves exact uniform single-coordinate marginals $k / m$. -/
theorem hasUniformSingleMarginals_blockClusterLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hdvd : k ∣ m) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    HasUniformSingleMarginals (blockClusterLaw hk hkm hdvd ρ hρ₀ hρ₁) :=
  fun i ↦ singleMarginal_blockClusterLaw hk hkm hdvd ρ hρ₀ hρ₁ i

/-! ### 5. Section 4 controlled alternative: band-repulsion -/

private theorem div_pos_of_dvd_of_fin {m k : ℕ} (hdvd : k ∣ m) (i : Fin m) : 0 < m / k := by
  have hm : 0 < m := Fin.pos i
  have hmul : k * (m / k) = m := Nat.mul_div_cancel' hdvd
  by_contra h0; push Not at h0
  rw [Nat.le_zero.mp h0, mul_zero] at hmul; omega

private theorem band_div_eq {b r p : ℕ} (hp : p < b) : (r * b + p) / b = r := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega),
    Nat.div_eq_zero_iff.mpr (Or.inr hp), Nat.zero_add]

private theorem band_mod_eq {b r p : ℕ} (hp : p < b) : (r * b + p) % b = p := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]

/-- The band index $\lfloor i / (m / k) \rfloor$ of $i \in \mathrm{Fin}\, m$ lies in `Fin k`. -/
theorem bandIndex_lt {m k : ℕ} (hdvd : k ∣ m) (i : Fin m) : i.val / (m / k) < k := by
  have hmul : k * (m / k) = m := Nat.mul_div_cancel' hdvd
  exact (Nat.div_lt_iff_lt_mul (div_pos_of_dvd_of_fin hdvd i)).mpr (by omega)

/-- The within-band offset $i \bmod (m / k)$ of $i \in \mathrm{Fin}\, m$ lies in `Fin (m / k)`. -/
theorem bandPos_lt {m k : ℕ} (hdvd : k ∣ m) (i : Fin m) : i.val % (m / k) < m / k := by
  have hb : 0 < m / k := div_pos_of_dvd_of_fin hdvd i
  exact Nat.mod_lt i.val hb

/-- Embedding of `Fin k` into `Fin m` selecting `c r` from the $r$-th band of size $m / k$. -/
def bandEmb {m k : ℕ} (hdvd : k ∣ m) (c : Fin k → Fin (m / k)) : Fin k ↪ Fin m where
  toFun r := ⟨r.val * (m / k) + (c r).val, by
    have hmul : k * (m / k) = m := Nat.mul_div_cancel' hdvd
    have hr : (r.val + 1) * (m / k) ≤ k * (m / k) := Nat.mul_le_mul_right (m / k) r.isLt
    calc r.val * (m / k) + (c r).val < r.val * (m / k) + (m / k) := Nat.add_lt_add_left (c r).isLt _
      _ = (r.val + 1) * (m / k) := by ring
      _ ≤ m := by omega⟩
  inj' r₁ r₂ h := by
    have hval := congrArg Fin.val h; dsimp at hval
    exact Fin.ext (by
      rw [← band_div_eq (r := r₁.val) (c r₁).isLt, hval, band_div_eq (r := r₂.val) (c r₂).isLt])

@[simp, grind =]
theorem bandEmb_apply_val {m k : ℕ} (hdvd : k ∣ m) (c : Fin k → Fin (m / k)) (r : Fin k) :
    (bandEmb hdvd c r).val = r.val * (m / k) + (c r).val := by rfl

/-- The band-repulsion draw in $\Omega_{m,k}$ choosing `c r` inside each of $k$ equal bands. -/
def bandDraw {m k : ℕ} (hdvd : k ∣ m) (c : Fin k → Fin (m / k)) : DrawSpace m k :=
  ⟨Finset.univ.map (bandEmb hdvd c), by simp⟩

/-- A label $i \in \mathrm{Fin}\, m$ belongs to `bandDraw hdvd c` iff `c` at the band index of $i$
matches the within-band offset of $i$. -/
theorem mem_bandDraw_iff {m k : ℕ} (hdvd : k ∣ m) (c : Fin k → Fin (m / k)) (i : Fin m) :
    i ∈ (bandDraw hdvd c).1 ↔
      c ⟨i.val / (m / k), bandIndex_lt hdvd i⟩ = ⟨i.val % (m / k), bandPos_lt hdvd i⟩ := by
  simp only [bandDraw, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff, bandEmb_apply_val]
  constructor
  · rintro ⟨r, hr⟩
    have hdiv : i.val / (m / k) = r.val := by rw [← hr, band_div_eq (c r).isLt]
    have hr_eq : (⟨i.val / (m / k), bandIndex_lt hdvd i⟩ : Fin k) = r := Fin.ext hdiv
    rw [hr_eq, ← hr, band_mod_eq (c r).isLt]
  · intro hc
    exact ⟨⟨i.val / (m / k), bandIndex_lt hdvd i⟩, by rw [hc]; exact Nat.div_add_mod' i.val (m / k)⟩

/-- Distinct band-choice tuples determine distinct draws in $\Omega_{m,k}$. -/
theorem bandDraw_injective {m k : ℕ} (hdvd : k ∣ m) :
    Function.Injective (bandDraw hdvd) := by
  intro c₁ c₂ h; funext r
  let i : Fin m := bandEmb hdvd c₁ r
  have hi₂ : i ∈ (bandDraw hdvd c₂).1 := h ▸ Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩
  have h2 := (mem_bandDraw_iff hdvd c₂ i).mp hi₂
  have hr_eq : (⟨i.val / (m / k), bandIndex_lt hdvd i⟩ : Fin k) = r :=
    Fin.ext (band_div_eq (c₁ r).isLt)
  rw [hr_eq] at h2
  exact Fin.ext (by rw [← band_mod_eq (r := r.val) (c₁ r).isLt]; exact (congrArg Fin.val h2).symm)

/-- The pure band-repulsion law $U_{\mathrm{band}}$ on $\Omega_{m,k}$ ($0 < k \le m$, $k \mid m$),
placing uniform mass $((m / k)^k)^{-1}$ on each of the $(m / k)^k$ band draws. -/
noncomputable def pureBandLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m) :
    PMF (DrawSpace m k) :=
  pmfOfReal
    (fun S ↦ ((m / k : ℝ) ^ k)⁻¹ *
      ∑ c : Fin k → Fin (m / k), if S = bandDraw hdvd c then (1 : ℝ) else 0)
    (fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
    (by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hdiv : ((m / k : ℕ) : ℝ) = (m : ℝ) / (k : ℝ) :=
        eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hk.ne') (by exact_mod_cast Nat.div_mul_cancel hdvd)
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one,
        Nat.cast_pow, hdiv]
      exact inv_mul_cancel₀ (pow_ne_zero k (div_ne_zero
        (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr hk.ne'))))

/-- Expectation under `pureBandLaw`. -/
theorem integral_pureBandLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    (f : DrawSpace m k → ℝ) :
    ∫ S, f S ∂(pureBandLaw hk hkm hdvd).toMeasure =
      ((m / k : ℝ) ^ k)⁻¹ * ∑ c : Fin k → Fin (m / k), f (bandDraw hdvd c) := by
  rw [integral_pmf_toMeasure]
  simp only [pureBandLaw, pmfOfReal_apply_toReal, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ ↦ by simp

/-- Every single-coordinate marginal of `pureBandLaw` equals $k / m$. -/
@[simp, grind =]
theorem singleMarginal_pureBandLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    (i : Fin m) :
    singleMarginal (pureBandLaw hk hkm hdvd) i = (k : ℝ) / (m : ℝ) := by
  rw [singleMarginal_def, integral_pureBandLaw]
  let r₀ : Fin k := ⟨i.val / (m / k), bandIndex_lt hdvd i⟩
  let p₀ : Fin (m / k) := ⟨i.val % (m / k), bandPos_lt hdvd i⟩
  have hdiv : ((m / k : ℕ) : ℝ) = (m : ℝ) / (k : ℝ) :=
    eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hk.ne') (by exact_mod_cast Nat.div_mul_cancel hdvd)
  have hprod : ∀ c : Fin k → Fin (m / k),
      incidenceVec (bandDraw hdvd c) i =
        ∏ r : Fin k, if r = r₀ then (if c r = p₀ then (1 : ℝ) else 0) else 1 := fun c ↦ by
    simp only [incidenceVec_def, mem_bandDraw_iff]
    rw [Finset.prod_ite_eq' Finset.univ r₀ (fun r ↦ if c r = p₀ then (1 : ℝ) else 0)]
    simp [r₀, p₀]
  have hsum : (∑ c : Fin k → Fin (m / k), incidenceVec (bandDraw hdvd c) i) =
      (m / k : ℝ) ^ (k - 1) := by
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun (r : Fin k) (x : Fin (m / k)) ↦
      if r = r₀ then (if x = p₀ then (1 : ℝ) else 0) else 1),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have hrest : ∏ r ∈ Finset.univ.erase r₀,
        (∑ x : Fin (m / k), if r = r₀ then (if x = p₀ then (1 : ℝ) else 0) else 1) =
        (m / k : ℝ) ^ (k - 1) := by
      have hterm : ∀ r ∈ Finset.univ.erase r₀,
          (∑ x : Fin (m / k), if r = r₀ then (if x = p₀ then (1 : ℝ) else 0) else 1) =
            (m / k : ℝ) := fun r hr ↦ by
        simp [Finset.ne_of_mem_erase hr, hdiv]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
    rw [hrest]; simp
  have hpow : (m / k : ℝ) ^ k = (m / k : ℝ) ^ (k - 1) * (m / k : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hmk_ne : (m / k : ℝ) ≠ 0 := div_ne_zero hm_ne hk_ne
  rw [hsum, hpow]; field_simp

/-- `pureBandLaw` has exact uniform single-coordinate marginals $k / m$. -/
theorem hasUniformSingleMarginals_pureBandLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hdvd : k ∣ m) :
    HasUniformSingleMarginals (pureBandLaw hk hkm hdvd) :=
  fun i ↦ singleMarginal_pureBandLaw hk hkm hdvd i

/-- Distinct labels $i \ne j$ in the same band ($\lfloor i / (m / k) \rfloor =
\lfloor j / (m / k) \rfloor$) never co-occur under `pureBandLaw`. -/
theorem pairMarginal_pureBandLaw_same_band {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    {i j : Fin m} (hij : i ≠ j) (hband : i.val / (m / k) = j.val / (m / k)) :
    pairMarginal (pureBandLaw hk hkm hdvd) i j = 0 := by
  rw [pairMarginal_def, integral_pureBandLaw]
  have hmod_ne : i.val % (m / k) ≠ j.val % (m / k) := fun hmod ↦ hij <| Fin.ext <| by
    rw [← Nat.div_add_mod' i.val (m / k), ← Nat.div_add_mod' j.val (m / k), hband, hmod]
  have hzero : ∀ c : Fin k → Fin (m / k),
      incidenceVec (bandDraw hdvd c) i * incidenceVec (bandDraw hdvd c) j = 0 := fun c ↦ by
    simp only [incidenceVec_def, mem_bandDraw_iff]
    by_cases hi : c ⟨i.val / (m / k), bandIndex_lt hdvd i⟩ = ⟨i.val % (m / k), bandPos_lt hdvd i⟩
    · have hj : c ⟨j.val / (m / k), bandIndex_lt hdvd j⟩ ≠
          ⟨j.val % (m / k), bandPos_lt hdvd j⟩ := fun hj ↦ by
        have hidx : (⟨i.val / (m / k), bandIndex_lt hdvd i⟩ : Fin k) =
            ⟨j.val / (m / k), bandIndex_lt hdvd j⟩ := Fin.ext hband
        rw [← hidx, hi] at hj
        exact hmod_ne (congrArg Fin.val hj)
      simp [hi, hj]
    · simp [hi]
  simp [hzero]

/-- The Section 4 controlled **band-repulsion** alternative $(1 - \rho) U + \rho U_{\mathrm{band}}$
with repulsion strength $\rho \in [0, 1]$. -/
noncomputable def bandRepulsionLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : PMF (DrawSpace m k) :=
  pmfMix (uniformDrawLaw m k hkm) (pureBandLaw hk hkm hdvd) ρ hρ₀ hρ₁

/-- Definitional unfolding of `bandRepulsionLaw`. -/
theorem bandRepulsionLaw_def {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    bandRepulsionLaw hk hkm hdvd ρ hρ₀ hρ₁ =
      pmfMix (uniformDrawLaw m k hkm) (pureBandLaw hk hkm hdvd) ρ hρ₀ hρ₁ := by rfl

/-- Every single-coordinate marginal of `bandRepulsionLaw` equals $k / m$. -/
@[simp, grind =]
theorem singleMarginal_bandRepulsionLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m) (hdvd : k ∣ m)
    (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (i : Fin m) :
    singleMarginal (bandRepulsionLaw hk hkm hdvd ρ hρ₀ hρ₁) i = (k : ℝ) / (m : ℝ) :=
  HasUniformSingleMarginals.pmfMix (hasUniformSingleMarginals_uniformDrawLaw hkm)
    (hasUniformSingleMarginals_pureBandLaw hk hkm hdvd) ρ hρ₀ hρ₁ i

/-- The band-repulsion alternative preserves exact uniform single-coordinate marginals $k / m$. -/
theorem hasUniformSingleMarginals_bandRepulsionLaw {m k : ℕ} (hk : 0 < k) (hkm : k ≤ m)
    (hdvd : k ∣ m) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    HasUniformSingleMarginals (bandRepulsionLaw hk hkm hdvd ρ hρ₀ hρ₁) :=
  fun i ↦ singleMarginal_bandRepulsionLaw hk hkm hdvd ρ hρ₀ hρ₁ i

/-- Whenever $2 \le k$, $2 k \le m$, $k \mid m$, and $\rho > 0$ (in particular for EuroMillions
$5/50$, $6/54$, and $6/90$), `bandRepulsionLaw` is strictly non-uniform. -/
theorem bandRepulsionLaw_ne_uniformDrawLaw {m k : ℕ} (hk2 : 2 ≤ k) (h2km : 2 * k ≤ m)
    (hdvd : k ∣ m) (ρ : ℝ) (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) :
    bandRepulsionLaw (by omega) (by omega) hdvd ρ hρ₀.le hρ₁ ≠
      uniformDrawLaw m k (by omega) := by
  have hk : 0 < k := by omega
  have hkm : k ≤ m := by omega
  have hb2 : 2 ≤ m / k := (Nat.le_div_iff_mul_le hk).mpr h2km
  let i : Fin m := ⟨0, by omega⟩
  let j : Fin m := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have hv := congrArg Fin.val h; dsimp [i, j] at hv; omega
  have hband : i.val / (m / k) = j.val / (m / k) := by
    simp [i, j, Nat.div_eq_of_lt (by omega : 1 < m / k)]
  have hpos := pairMarginal_uniformDrawLaw_pos hk2 hkm hij
  intro heq
  have hpm := congrArg (fun P ↦ pairMarginal P i j) heq
  rw [bandRepulsionLaw_def, pairMarginal_pmfMix,
    pairMarginal_pureBandLaw_same_band hk hkm hdvd hij hband, mul_zero, add_zero] at hpm
  exact (mul_pos hρ₀ hpos).ne' (by linarith : ρ * pairMarginal (uniformDrawLaw m k hkm) i j = 0)

/-! ### 6. Section 4 controlled alternative: pair-injection -/

/-- The pure pair-injection draw law $U_{a,b}$ on $\Omega_{m,k}$ ($2 \le k \le m$, $a \ne b$),
uniform over the $\binom{m - 2}{k - 2}$ draws containing both $a$ and $b$. -/
noncomputable def purePairInjectLaw {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    {a b : Fin m} (hab : a ≠ b) : PMF (DrawSpace m k) :=
  pmfOfReal
    (fun S ↦ if a ∈ S.1 ∧ b ∈ S.1 then (Nat.choose (m - 2) (k - 2) : ℝ)⁻¹ else 0)
    (fun _ ↦ by split_ifs <;> positivity)
    (by
      rw [← Finset.sum_filter, Finset.sum_const, card_pairDraws hk hab, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')])

@[simp, grind =]
theorem purePairInjectLaw_apply {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) {a b : Fin m} (hab : a ≠ b)
    (S : DrawSpace m k) :
    purePairInjectLaw hk hkm hab S =
      ENNReal.ofReal (if a ∈ S.1 ∧ b ∈ S.1 then (Nat.choose (m - 2) (k - 2) : ℝ)⁻¹ else 0) :=
  pmfOfReal_apply _ _ _ S

theorem purePairInjectLaw_apply_toReal {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m) {a b : Fin m}
    (hab : a ≠ b) (S : DrawSpace m k) :
    (purePairInjectLaw hk hkm hab S).toReal =
      if a ∈ S.1 ∧ b ∈ S.1 then (Nat.choose (m - 2) (k - 2) : ℝ)⁻¹ else 0 :=
  pmfOfReal_apply_toReal _ _ _ S

/-- Under `purePairInjectLaw`, the injected pair $\{a, b\}$ occurs with probability $1$. -/
@[simp, grind =]
theorem pairMarginal_purePairInjectLaw {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    {a b : Fin m} (hab : a ≠ b) :
    pairMarginal (purePairInjectLaw hk hkm hab) a b = 1 := by
  rw [pairMarginal_eq_sum_ite]
  have hterm : ∀ S : DrawSpace m k,
      (if a ∈ S.1 ∧ b ∈ S.1 then (purePairInjectLaw hk hkm hab S).toReal else 0) =
        (purePairInjectLaw hk hkm hab S).toReal := fun S ↦ by
    rw [purePairInjectLaw_apply_toReal]; by_cases h : a ∈ S.1 ∧ b ∈ S.1 <;> simp [h]
  simp_rw [hterm, sum_pmf_toReal]

/-- The Section 4 controlled **pair-injection** alternative $(1 - \rho) U + \rho U_{a,b}$
injecting the fixed pair $\{a, b\}$ with probability $\rho \in [0, 1]$. -/
noncomputable def pairInjectionLaw {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    {a b : Fin m} (hab : a ≠ b) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) : PMF (DrawSpace m k) :=
  pmfMix (uniformDrawLaw m k hkm) (purePairInjectLaw hk hkm hab) ρ hρ₀ hρ₁

/-- Definitional unfolding of `pairInjectionLaw`. -/
theorem pairInjectionLaw_def {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    {a b : Fin m} (hab : a ≠ b) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    pairInjectionLaw hk hkm hab ρ hρ₀ hρ₁ =
      pmfMix (uniformDrawLaw m k hkm) (purePairInjectLaw hk hkm hab) ρ hρ₀ hρ₁ := by rfl

/-- Under `pairInjectionLaw`, the pair marginal at $(a, b)$ equals
$(1 - \rho) \Pr_U(a, b \in X) + \rho$. -/
theorem pairMarginal_pairInjectionLaw {m k : ℕ} (hk : 2 ≤ k) (hkm : k ≤ m)
    {a b : Fin m} (hab : a ≠ b) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    pairMarginal (pairInjectionLaw hk hkm hab ρ hρ₀ hρ₁) a b =
      (1 - ρ) * pairMarginal (uniformDrawLaw m k hkm) a b + ρ := by
  rw [pairInjectionLaw_def, pairMarginal_pmfMix, pairMarginal_purePairInjectLaw, mul_one]

end Papers.arxiv_2606_22034
