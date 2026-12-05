module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saieed Akbari, Hitesh Kumar, Bojan Mohar,
   Shivaramakrishna Pragada, "The switching conjecture for main eigenvalues is asymptotically
   true", arXiv:2609.27046 (v1), https://arxiv.org/abs/2609.27046. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_27046.Basic

import PaperLib.Combinatorics.SimpleGraph.LabeledConnected
import TauCeti.Data.Nat.Choose.Central

/-!
# Littlewood–Offord and Support-Partition Counting Bounds (`arXiv:2609.27046v1`)

Counting and probability bounds from Section 2 of `arXiv:2609.27046v1`, establishing the
large-support bound (Claim 2.1) and small-support bound (Claim 2.2) used in the proof of the
asymptotic switching theorems:

1. **Rademacher Littlewood–Offord theorem (Theorem 2.1)**: monotonicity of
   `2 ^ (-k) * choose k (k / 2)`, counting and probabilistic bounds for
   `SignedGraph.rademacherVec s ⬝ᵥ x = 0`, and the `1 / √(ℓ + 1)` anti-concentration bound.
2. **Large-support bound (Claim 2.1)**: upper bounds on the multiplicity-weighted and distinct
   sums over `largeSupportSpec G L`.
3. **Rademacher vectors in a subspace**: every `k`-dimensional subspace (and affine translate) of
   `V → ℝ` contains at most `2 ^ k` Rademacher vectors, yielding
   `ℙ(s ∈ eigenspaceOrthSwitchings G lam) ≤ 2 ^ (-m_lam)`.
4. **Induced subgraph eigenvalue bound and small-support bound (Claim 2.2)**: support restriction
   of nonzero eigenvectors to an induced subgraph on `Fin k`, the finite eigenvalue set
   `smallGraphEigenvalues L` (`ℰ(L)`), and the `L ^ 2 * 2 ^ (L.choose 2)` bounds over
   `smallSupportSpec G L`.

## Main declarations

- `Papers.arxiv_2609_27046.antitone_two_pow_neg_mul_choose_half`,
  `Papers.arxiv_2609_27046.ncard_rademacher_dotProduct_eq_zero_le_choose`,
  `Papers.arxiv_2609_27046.prob_rademacher_dotProduct_eq_zero_le_choose`,
  `Papers.arxiv_2609_27046.prob_rademacher_dotProduct_eq_zero_le_inv_sqrt`,
  `Papers.arxiv_2609_27046.sum_largeSupportSpec_prob_le`,
  `Papers.arxiv_2609_27046.sum_largeSupportSpec_prob_le_div_sqrt`,
  `Papers.arxiv_2609_27046.sum_largeSupportSpec_prob_distinct_le`,
  `Papers.arxiv_2609_27046.sum_largeSupportSpec_prob_distinct_le_div_sqrt`,
  `Papers.arxiv_2609_27046.ncard_rademacher_sub_mem_submodule_le`,
  `Papers.arxiv_2609_27046.ncard_eigenspaceOrthSwitchings_le`,
  `Papers.arxiv_2609_27046.prob_eigenspaceOrthSwitchings_le_two_pow_neg`,
  `Papers.arxiv_2609_27046.mem_spec_induce_support_of_mem_eigenspace`,
  `Papers.arxiv_2609_27046.smallGraphEigenvalues`,
  `Papers.arxiv_2609_27046.smallSupportSpec_subset_smallGraphEigenvalues`,
  `Papers.arxiv_2609_27046.card_smallGraphEigenvalues_le`,
  `Papers.arxiv_2609_27046.sum_smallSupportSpec_prob_le`,
  `Papers.arxiv_2609_27046.sum_smallSupportSpec_prob_distinct_le`.

## Source correspondence

Corresponds to `Switching_v1.tex` (`arXiv:2609.27046v1`),
Section 2:
- Theorem 2.1 (, L248–256):
  `ncard_rademacher_dotProduct_eq_zero_le_choose`, `prob_rademacher_dotProduct_eq_zero_le_choose`,
  `prob_rademacher_dotProduct_eq_zero_le_inv_sqrt`.
- Claim 2.1 (, L260–272):
  `sum_largeSupportSpec_prob_le`, `sum_largeSupportSpec_prob_le_div_sqrt`,
  `sum_largeSupportSpec_prob_distinct_le`, `sum_largeSupportSpec_prob_distinct_le_div_sqrt`.
- Subspace Rademacher bound (L284–287):
  `ncard_rademacher_sub_mem_submodule_le`, `ncard_eigenspaceOrthSwitchings_le`,
  `prob_eigenspaceOrthSwitchings_le_two_pow_neg`.
- Claim 2.2 (, L276–297):
  `mem_spec_induce_support_of_mem_eigenspace`, `smallGraphEigenvalues`,
  `smallSupportSpec_subset_smallGraphEigenvalues`, `card_smallGraphEigenvalues_le`,
  `sum_smallSupportSpec_prob_le`, `sum_smallSupportSpec_prob_distinct_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_27046

open MeasureTheory ProbabilityTheory
open SimpleGraph (SignedGraph)
open scoped Matrix

private lemma two_pow_sub_div_two_pow {n m : ℕ} (hm : m ≤ n) :
    (2 : ℝ) ^ (n - m) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(m : ℤ)) := by
  calc (2 : ℝ) ^ (n - m) / (2 : ℝ) ^ n
    _ = (2 : ℝ) ^ (n - m) / ((2 : ℝ) ^ (n - m) * (2 : ℝ) ^ m) := by
      rw [← pow_add, Nat.sub_add_cancel hm]
    _ = ((2 : ℝ) ^ m)⁻¹ := div_mul_cancel_left₀ (by positivity) _
    _ = (2 : ℝ) ^ (-(m : ℤ)) := by rw [zpow_neg, zpow_natCast]

/-! ### 1. Rademacher Littlewood–Offord Theorem (Theorem 2.1) -/

section LittlewoodOfford

private lemma choose_succ_half_le (k : ℕ) :
    (k + 1).choose ((k + 1) / 2) ≤ 2 * k.choose (k / 2) := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have hdiv1 : (2 * m) / 2 = m := by omega
    have hdiv2 : (2 * m + 1) / 2 = m := by omega
    rw [hdiv1, hdiv2]
    rcases m with _ | r
    · decide
    · have hmul : 2 * (r + 1) = 2 * r + 2 := by omega
      have hpas : (2 * r + 2 + 1).choose (r + 1) =
          (2 * r + 2).choose r + (2 * r + 2).choose (r + 1) :=
        Nat.choose_succ_succ' (2 * r + 2) r
      have hrel : (2 * r + 2).choose (r + 1) * (r + 1) = (2 * r + 2).choose r * (r + 2) := by
        simpa [show 2 * r + 2 - r = r + 2 by omega] using
          Nat.choose_succ_right_eq (2 * r + 2) r
      have hle : (2 * r + 2).choose r ≤ (2 * r + 2).choose (r + 1) := by nlinarith
      rw [hmul, hpas]
      omega
  · have hdiv1 : (2 * m + 1) / 2 = m := by omega
    have hdiv2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [hdiv1, hdiv2]
    have hpas : (2 * m + 1 + 1).choose (m + 1) =
        (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
      Nat.choose_succ_succ' (2 * m + 1) m
    rw [hpas, Nat.choose_symm_half m, ← two_mul]

private lemma two_pow_sub_mul_choose_le {n l m : ℕ} (hlm : l ≤ m) (hmn : m ≤ n) :
    2 ^ (n - m) * m.choose (m / 2) ≤ 2 ^ (n - l) * l.choose (l / 2) := by
  induction m, hlm using Nat.le_induction with
  | base => rfl
  | succ k _ ih =>
    have hk_le : k ≤ n := Nat.le_of_succ_le hmn
    have hstep : 2 ^ (n - (k + 1)) * (k + 1).choose ((k + 1) / 2) ≤
        2 ^ (n - k) * k.choose (k / 2) := by
      calc 2 ^ (n - (k + 1)) * (k + 1).choose ((k + 1) / 2)
        _ ≤ 2 ^ (n - (k + 1)) * (2 * k.choose (k / 2)) :=
          Nat.mul_le_mul_left _ (choose_succ_half_le k)
        _ = (2 ^ (n - (k + 1)) * 2) * k.choose (k / 2) := by ring
        _ = 2 ^ (n - (k + 1) + 1) * k.choose (k / 2) := by rw [← pow_succ]
        _ = 2 ^ (n - k) * k.choose (k / 2) := by
          rw [show n - (k + 1) + 1 = n - k by omega]
    exact hstep.trans (ih hk_le)

/-- Monotonicity of the central binomial tail `2 ^ (-k) * choose k ⌊k / 2⌋` for `k : ℕ`. -/
theorem antitone_two_pow_neg_mul_choose_half :
    Antitone (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ)) * (k.choose (k / 2) : ℝ)) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hcast : ((k + 1).choose ((k + 1) / 2) : ℝ) ≤ (2 : ℝ) * (k.choose (k / 2) : ℝ) := by
    exact_mod_cast choose_succ_half_le k
  have hpow : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℤ)) := by
    push_cast
    rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one, mul_comm]
  rw [hpow]
  calc (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℤ)) * ((k + 1).choose ((k + 1) / 2) : ℝ)
    _ ≤ (2 : ℝ)⁻¹ * (2 : ℝ) ^ (-(k : ℤ)) * ((2 : ℝ) * (k.choose (k / 2) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcast (by positivity)
    _ = (2 : ℝ) ^ (-(k : ℤ)) * (k.choose (k / 2) : ℝ) := by ring

/-- **Rademacher Littlewood–Offord theorem (counting form)**: if `x : V → ℝ` has at least `ℓ`
nonzero coordinates, at most `2 ^ (|V| - ℓ) * ℓ.choose (ℓ / 2)` switchings `s : V → ℤˣ` are
orthogonal to `x`. -/
theorem ncard_rademacher_dotProduct_eq_zero_le_choose {V : Type*} [Fintype V]
    (x : V → ℝ) {ℓ : ℕ} (hℓ : ℓ ≤ (Function.support x).ncard) :
    {s : V → ℤˣ | SignedGraph.rademacherVec s ⬝ᵥ x = 0}.ncard ≤
      2 ^ (Fintype.card V - ℓ) * ℓ.choose (ℓ / 2) := by
  classical
  let S : Set (V → ℤˣ) := {s : V → ℤˣ | SignedGraph.rademacherVec s ⬝ᵥ x = 0}
  let v : V → ℝ := fun j ↦ (2 : ℝ) * x j
  have hsupp : Function.support v = Function.support x := by
    ext j
    simp [v, Function.mem_support]
  have hpre : (boolCubeToSwitching V) ⁻¹' S =
      {ω : V → Bool | (∑ j : V, if ω j then v j else 0) = ∑ j : V, x j} := by
    ext ω
    simpa [S, v] using rademacherVec_boolCubeToSwitching_dotProduct_eq_zero_iff ω x
  have hncard : S.ncard = ((boolCubeToSwitching V) ⁻¹' S).ncard := by
    rw [← Set.ncard_image_of_injective ((boolCubeToSwitching V) ⁻¹' S)
      (boolCubeToSwitching V).injective,
      (boolCubeToSwitching V).surjective.image_preimage]
  have hlo := ProbabilityTheory.ncard_boolCube_sum_eq_le_choose v (∑ j : V, x j)
  rw [hsupp, ← hpre, ← hncard] at hlo
  have hm_le : (Function.support x).ncard ≤ Fintype.card V := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (Function.support x))
  exact hlo.trans (two_pow_sub_mul_choose_le hℓ hm_le)

/-- **Rademacher Littlewood–Offord theorem (binomial probability form)**: if `x : V → ℝ` has at
least `ℓ` nonzero coordinates, the uniform probability that a random switching is orthogonal to `x`
is at most `2 ^ (-ℓ) * ℓ.choose (ℓ / 2)`. -/
theorem prob_rademacher_dotProduct_eq_zero_le_choose {V : Type*} [Fintype V]
    (x : V → ℝ) {ℓ : ℕ} (hℓ : ℓ ≤ (Function.support x).ncard) :
    (uniformBoolCubeMeasure V).real
        {ω : V → Bool | SignedGraph.rademacherVec (boolCubeToSwitching V ω) ⬝ᵥ x = 0} ≤
      (2 : ℝ) ^ (-(ℓ : ℤ)) * (ℓ.choose (ℓ / 2) : ℝ) := by
  have hm_le : (Function.support x).ncard ≤ Fintype.card V := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ (Function.support x))
  have hℓ_le : ℓ ≤ Fintype.card V := hℓ.trans hm_le
  have hprob : (uniformBoolCubeMeasure V).real
      {ω : V → Bool | SignedGraph.rademacherVec (boolCubeToSwitching V ω) ⬝ᵥ x = 0} =
      ({s : V → ℤˣ | SignedGraph.rademacherVec s ⬝ᵥ x = 0}.ncard : ℝ) /
        (2 : ℝ) ^ Fintype.card V :=
    uniformBoolCubeMeasure_real_boolCubeToSwitching
      {s : V → ℤˣ | SignedGraph.rademacherVec s ⬝ᵥ x = 0}
  have hcount : ({s : V → ℤˣ | SignedGraph.rademacherVec s ⬝ᵥ x = 0}.ncard : ℝ) ≤
      (2 : ℝ) ^ (Fintype.card V - ℓ) * (ℓ.choose (ℓ / 2) : ℝ) := by
    exact_mod_cast ncard_rademacher_dotProduct_eq_zero_le_choose x hℓ
  rw [hprob]
  calc ({s : V → ℤˣ | SignedGraph.rademacherVec s ⬝ᵥ x = 0}.ncard : ℝ) /
        (2 : ℝ) ^ Fintype.card V
    _ ≤ ((2 : ℝ) ^ (Fintype.card V - ℓ) * (ℓ.choose (ℓ / 2) : ℝ)) /
          (2 : ℝ) ^ Fintype.card V :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = ((2 : ℝ) ^ (Fintype.card V - ℓ) / (2 : ℝ) ^ Fintype.card V) *
          (ℓ.choose (ℓ / 2) : ℝ) := by ring
    _ = (2 : ℝ) ^ (-(ℓ : ℤ)) * (ℓ.choose (ℓ / 2) : ℝ) := by
      rw [two_pow_sub_div_two_pow hℓ_le]

/-- **Rademacher Littlewood–Offord theorem (`1 / √(ℓ + 1)` form)**: if `x : V → ℝ` has at least
`ℓ` nonzero coordinates, the uniform probability that a random switching is orthogonal to `x` is
at most `1 / Real.sqrt (ℓ + 1)`. -/
theorem prob_rademacher_dotProduct_eq_zero_le_inv_sqrt {V : Type*} [Fintype V]
    (x : V → ℝ) {ℓ : ℕ} (hℓ : ℓ ≤ (Function.support x).ncard) :
    (uniformBoolCubeMeasure V).real
        {ω : V → Bool | SignedGraph.rademacherVec (boolCubeToSwitching V ω) ⬝ᵥ x = 0} ≤
      1 / Real.sqrt (ℓ + 1) := by
  have hbinom : (ℓ.choose (ℓ / 2) : ℝ) * Real.sqrt (ℓ + 1) ≤ (2 : ℝ) ^ ℓ :=
    Nat.choose_middle_mul_sqrt_le_two_pow ℓ
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (ℓ + 1) := Real.sqrt_pos.mpr (by positivity)
  have hbound : (2 : ℝ) ^ (-(ℓ : ℤ)) * (ℓ.choose (ℓ / 2) : ℝ) ≤ 1 / Real.sqrt (ℓ + 1) := by
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div,
      div_le_div_iff₀ (by positivity) hsqrt_pos, one_mul]
    exact hbinom
  exact (prob_rademacher_dotProduct_eq_zero_le_choose x hℓ).trans hbound

end LittlewoodOfford

/-! ### 2. Large-Support Sum Bound (Claim 2.1) -/

section LargeSupport

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma prob_eigenspaceOrthSwitchings_le_inv_sqrt_of_mem_largeSupportSpec
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) {lam : ℝ}
    (hlam : lam ∈ largeSupportSpec G L) :
    (uniformBoolCubeMeasure V).real
        {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ≤
      1 / Real.sqrt (L + 2) := by
  obtain ⟨x, hx, _, hsupp⟩ := exists_eigenvector_of_mem_largeSupportSpec G L hlam
  have hsub : {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ⊆
      {ω : V → Bool | SignedGraph.rademacherVec (boolCubeToSwitching V ω) ⬝ᵥ x = 0} := by
    intro ω hω
    exact (mem_eigenspaceOrthSwitchings_iff G lam _).mp hω x hx
  have hmono : (uniformBoolCubeMeasure V).real
        {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ≤
      (uniformBoolCubeMeasure V).real
        {ω : V → Bool | SignedGraph.rademacherVec (boolCubeToSwitching V ω) ⬝ᵥ x = 0} :=
    measureReal_mono hsub
  have hlo := prob_rademacher_dotProduct_eq_zero_le_inv_sqrt x hsupp
  have hcast : (((L + 1 : ℕ) : ℝ) + 1) = (L : ℝ) + 2 := by
    push_cast
    ring
  rw [hcast] at hlo
  exact hmono.trans hlo

/-- **Large-support eigenvalue bound (multiplicity-weighted, `√(L + 2)` denominator)**:
`∑_{λ ∈ Λ_L^c} m_λ P(s ⊥ E_λ) ≤ |V| / √(L + 2)`. -/
theorem sum_largeSupportSpec_prob_le (G : SimpleGraph V) [DecidableRel G.Adj] (L : ℕ) :
    ∑ lam ∈ largeSupportSpec G L,
        (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
          (uniformBoolCubeMeasure V).real
            {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ≤
      (Fintype.card V : ℝ) / Real.sqrt (L + 2) := by
  have hterm : ∀ lam ∈ largeSupportSpec G L,
      (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
          (uniformBoolCubeMeasure V).real
            {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ≤
        (G.toAllPos.eigenvalueMultiplicity lam : ℝ) * (1 / Real.sqrt (L + 2)) := by
    intro lam hlam
    exact mul_le_mul_of_nonneg_left
      (prob_eigenspaceOrthSwitchings_le_inv_sqrt_of_mem_largeSupportSpec G L hlam)
      (Nat.cast_nonneg _)
  have hsum_mult : ∑ lam ∈ largeSupportSpec G L, G.toAllPos.eigenvalueMultiplicity lam ≤
      Fintype.card V := by
    calc ∑ lam ∈ largeSupportSpec G L, G.toAllPos.eigenvalueMultiplicity lam
      _ ≤ ∑ lam ∈ G.toAllPos.spec, G.toAllPos.eigenvalueMultiplicity lam :=
        Finset.sum_le_sum_of_subset (largeSupportSpec_subset G L)
      _ = Fintype.card V := G.toAllPos.sum_eigenvalueMultiplicity_spec
  have hsum_cast :
      (∑ lam ∈ largeSupportSpec G L, (G.toAllPos.eigenvalueMultiplicity lam : ℝ)) ≤
        Fintype.card V := by
    exact_mod_cast hsum_mult
  calc ∑ lam ∈ largeSupportSpec G L,
        (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
          (uniformBoolCubeMeasure V).real
            {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam}
    _ ≤ ∑ lam ∈ largeSupportSpec G L,
        (G.toAllPos.eigenvalueMultiplicity lam : ℝ) * (1 / Real.sqrt (L + 2)) :=
      Finset.sum_le_sum hterm
    _ = (∑ lam ∈ largeSupportSpec G L, (G.toAllPos.eigenvalueMultiplicity lam : ℝ)) *
          (1 / Real.sqrt (L + 2)) := by
      rw [Finset.sum_mul]
    _ ≤ (Fintype.card V : ℝ) * (1 / Real.sqrt (L + 2)) :=
      mul_le_mul_of_nonneg_right hsum_cast (by positivity)
    _ = (Fintype.card V : ℝ) / Real.sqrt (L + 2) := by
      rw [mul_one_div]

/-- **Large-support eigenvalue bound (multiplicity-weighted, `1 / √L` form for `1 ≤ L`)**:
`∑_{λ ∈ Λ_L^c} m_λ P(s ⊥ E_λ) ≤ |V| / √L`. -/
theorem sum_largeSupportSpec_prob_le_div_sqrt (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) (hL : 1 ≤ L) :
    ∑ lam ∈ largeSupportSpec G L,
        (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
          (uniformBoolCubeMeasure V).real
            {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ≤
      (Fintype.card V : ℝ) / Real.sqrt L := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsqrt_pos : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsqrt_le : Real.sqrt L ≤ Real.sqrt (L + 2) := Real.sqrt_le_sqrt (by linarith)
  exact (sum_largeSupportSpec_prob_le G L).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hsqrt_pos hsqrt_le)

/-- **Large-support eigenvalue bound (distinct-eigenvalue form, `√(L + 2)` denominator)**:
`∑_{λ ∈ Λ_L^c} P(s ⊥ E_λ) ≤ |spec(G)| / √(L + 2)`. -/
theorem sum_largeSupportSpec_prob_distinct_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) :
    ∑ lam ∈ largeSupportSpec G L,
        (uniformBoolCubeMeasure V).real
          {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ≤
      (G.toAllPos.spec.card : ℝ) / Real.sqrt (L + 2) := by
  have hcard : ((largeSupportSpec G L).card : ℝ) ≤ (G.toAllPos.spec.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (largeSupportSpec_subset G L)
  calc ∑ lam ∈ largeSupportSpec G L,
        (uniformBoolCubeMeasure V).real
          {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam}
    _ ≤ ∑ _lam ∈ largeSupportSpec G L, (1 / Real.sqrt (L + 2)) :=
      Finset.sum_le_sum fun lam hlam ↦
        prob_eigenspaceOrthSwitchings_le_inv_sqrt_of_mem_largeSupportSpec G L hlam
    _ = ((largeSupportSpec G L).card : ℝ) * (1 / Real.sqrt (L + 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (G.toAllPos.spec.card : ℝ) * (1 / Real.sqrt (L + 2)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (G.toAllPos.spec.card : ℝ) / Real.sqrt (L + 2) := by
      rw [mul_one_div]

/-- **Large-support eigenvalue bound (distinct-eigenvalue `1 / √L` form for `1 ≤ L`)**:
`∑_{λ ∈ Λ_L^c} P(s ⊥ E_λ) ≤ |spec(G)| / √L`. -/
theorem sum_largeSupportSpec_prob_distinct_le_div_sqrt (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) (hL : 1 ≤ L) :
    ∑ lam ∈ largeSupportSpec G L,
        (uniformBoolCubeMeasure V).real
          {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ≤
      (G.toAllPos.spec.card : ℝ) / Real.sqrt L := by
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hsqrt_pos : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsqrt_le : Real.sqrt L ≤ Real.sqrt (L + 2) := Real.sqrt_le_sqrt (by linarith)
  exact (sum_largeSupportSpec_prob_distinct_le G L).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hsqrt_pos hsqrt_le)

end LargeSupport

/-! ### 3. Rademacher Vectors in a Subspace -/

section SubspaceCounting

private lemma rademacherVec_injective {V : Type*} :
    Function.Injective (SignedGraph.rademacherVec (V := V)) := by
  intro s₁ s₂ h
  funext v
  have hv := congrFun h v
  simp only [SignedGraph.rademacherVec_apply, Int.cast_inj] at hv
  exact Units.ext hv

private lemma finrank_inf_ker_proj_eq {V : Type*} [Finite V]
    {W : Submodule ℝ (V → ℝ)} {k : ℕ} (hdim : Module.finrank ℝ W = k + 1)
    {v : V} {w : V → ℝ} (hw : w ∈ W) (hwv : w v ≠ 0) :
    Module.finrank ℝ
      ↥(W ⊓ LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v)) = k := by
  let φ : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
  let ψ : W →ₗ[ℝ] ℝ := φ.comp W.subtype
  have hrange : LinearMap.range ψ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / w v) • ⟨w, hw⟩, ?_⟩
    simp [ψ, φ, hwv]
  have hrank : Module.finrank ℝ (LinearMap.range ψ) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hnull := LinearMap.finrank_range_add_finrank_ker ψ
  rw [hrank, hdim] at hnull
  have hker_eq : (LinearMap.ker ψ).map W.subtype = W ⊓ LinearMap.ker φ := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      Submodule.mem_inf, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hxW, hφ⟩ ↦ ⟨hxW, hφ⟩, fun ⟨hxW, hφ⟩ ↦ ⟨hxW, hφ⟩⟩
  have hinj : Function.Injective W.subtype := Subtype.val_injective
  have hfin_map : Module.finrank ℝ ((LinearMap.ker ψ).map W.subtype) =
      Module.finrank ℝ (LinearMap.ker ψ) :=
    (Submodule.equivMapOfInjective W.subtype hinj (LinearMap.ker ψ)).symm.finrank_eq
  rw [← hker_eq, hfin_map]
  omega

/-- Every `k`-dimensional subspace `W` of `V → ℝ` (and every affine translate `a + W`) contains at
most `2 ^ k` Rademacher vectors. -/
theorem ncard_rademacher_sub_mem_submodule_le {V : Type*} [Finite V]
    (W : Submodule ℝ (V → ℝ)) (a : V → ℝ) :
    {s : V → ℤˣ | SignedGraph.rademacherVec s - a ∈ W}.ncard ≤ 2 ^ Module.finrank ℝ W := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℝ W = k := ⟨_, rfl⟩
  rw [hk]
  induction k generalizing W a with
  | zero =>
    have hW : W = ⊥ := Submodule.finrank_eq_zero.mp hk
    have hsub : {s : V → ℤˣ | SignedGraph.rademacherVec s - a ∈ W}.Subsingleton := by
      intro s₁ hs₁ s₂ hs₂
      rw [Set.mem_ofPred_eq, hW, Submodule.mem_bot, sub_eq_zero] at hs₁ hs₂
      exact rademacherVec_injective (hs₁.trans hs₂.symm)
    simpa using (Set.ncard_le_one_iff_subsingleton).mpr hsub
  | succ k ih =>
    have hne_bot : W ≠ ⊥ := by
      intro hbot
      have h0 : Module.finrank ℝ W = 0 := by rw [hbot, finrank_bot]
      omega
    obtain ⟨w, hw, hw0⟩ := W.ne_bot_iff.mp hne_bot
    obtain ⟨v, hwv⟩ := Function.ne_iff.mp hw0
    let φ : (V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v
    let W₀ : Submodule ℝ (V → ℝ) := W ⊓ LinearMap.ker φ
    have hdim0 : Module.finrank ℝ W₀ = k := finrank_inf_ker_proj_eq hk hw hwv
    let S : Set (V → ℤˣ) := {s : V → ℤˣ | SignedGraph.rademacherVec s - a ∈ W}
    let S₁ : Set (V → ℤˣ) := {s ∈ S | s v = 1}
    let S₂ : Set (V → ℤˣ) := {s ∈ S | s v = -1}
    have hS_eq : S = S₁ ∪ S₂ := by
      ext s
      simp only [Set.mem_union, Set.mem_ofPred_eq, S, S₁, S₂]
      constructor
      · intro hs
        rcases Int.units_eq_one_or (s v) with h1 | hn1
        · exact Or.inl ⟨hs, h1⟩
        · exact Or.inr ⟨hs, hn1⟩
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    have hslice : ∀ (u : ℤˣ) (T : Set (V → ℤˣ)), T = {s ∈ S | s v = u} → T.ncard ≤ 2 ^ k := by
      intro u T hT
      subst hT
      by_cases hne : ({s ∈ S | s v = u}).Nonempty
      · obtain ⟨s₀, hs₀S, hs₀v⟩ := hne
        have hsub : {s ∈ S | s v = u} ⊆
            {s : V → ℤˣ | SignedGraph.rademacherVec s - SignedGraph.rademacherVec s₀ ∈ W₀} := by
          intro s ⟨hsS, hsv⟩
          refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
          · have hdiff : SignedGraph.rademacherVec s - SignedGraph.rademacherVec s₀ =
                (SignedGraph.rademacherVec s - a) - (SignedGraph.rademacherVec s₀ - a) := by
              abel
            rw [hdiff]
            exact W.sub_mem hsS hs₀S
          · simp only [LinearMap.mem_ker, φ, LinearMap.proj_apply, Pi.sub_apply,
              SignedGraph.rademacherVec_apply, hsv, hs₀v, sub_self]
        calc ({s ∈ S | s v = u}).ncard
          _ ≤ {s : V → ℤˣ |
                SignedGraph.rademacherVec s - SignedGraph.rademacherVec s₀ ∈ W₀}.ncard :=
            Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ 2 ^ k := ih W₀ (SignedGraph.rademacherVec s₀) hdim0
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    calc S.ncard
      _ = (S₁ ∪ S₂).ncard := by rw [hS_eq]
      _ ≤ S₁.ncard + S₂.ncard := Set.ncard_union_le S₁ S₂
      _ ≤ 2 ^ k + 2 ^ k := add_le_add (hslice 1 S₁ rfl) (hslice (-1) S₂ rfl)
      _ = 2 ^ (k + 1) := by ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of switchings orthogonal to `G.eigenspace lam` is at most
`2 ^ (|V| - m_lam)`. -/
theorem ncard_eigenspaceOrthSwitchings_le (G : SimpleGraph V) [DecidableRel G.Adj] (lam : ℝ) :
    {s : V → ℤˣ | s ∈ eigenspaceOrthSwitchings G lam}.ncard ≤
      2 ^ (Fintype.card V - G.toAllPos.eigenvalueMultiplicity lam) := by
  let E : Submodule ℝ (EuclideanSpace ℝ V) := G.toAllPos.euclideanEigenspace lam
  let e : EuclideanSpace ℝ V ≃ₗ[ℝ] (V → ℝ) := WithLp.linearEquiv 2 ℝ (V → ℝ)
  let W : Submodule ℝ (V → ℝ) := Eᗮ.map e.toLinearMap
  have hdim_sum : Module.finrank ℝ E + Module.finrank ℝ Eᗮ =
      Module.finrank ℝ (EuclideanSpace ℝ V) :=
    Submodule.finrank_add_finrank_orthogonal E
  have hdim_amb : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V :=
    finrank_euclideanSpace
  have hdim_E : Module.finrank ℝ E = G.toAllPos.eigenvalueMultiplicity lam := by
    rw [G.toAllPos.finrank_euclideanEigenspace_eq_finrank_eigenspace,
      G.toAllPos.finrank_eigenspace_eq_eigenvalueMultiplicity]
  have hdim_W :
      Module.finrank ℝ W = Fintype.card V - G.toAllPos.eigenvalueMultiplicity lam := by
    have hmap : Module.finrank ℝ W = Module.finrank ℝ Eᗮ := e.finrank_map_eq Eᗮ
    omega
  have hset : {s : V → ℤˣ | s ∈ eigenspaceOrthSwitchings G lam} =
      {s : V → ℤˣ | SignedGraph.rademacherVec s - 0 ∈ W} := by
    ext s
    change s ∈ eigenspaceOrthSwitchings G lam ↔ SignedGraph.rademacherVec s - 0 ∈ W
    rw [sub_zero, mem_eigenspaceOrthSwitchings_iff]
    constructor
    · intro hs
      refine ⟨WithLp.toLp 2 (SignedGraph.rademacherVec s), ?_, rfl⟩
      intro y hy
      have hy' : y.ofLp ∈ G.eigenspace lam := by
        rw [← SignedGraph.eigenspace_toAllPos, SignedGraph.mem_eigenspace_iff]
        exact (G.toAllPos.mem_euclideanEigenspace_iff lam y).mp hy
      have hdot : SignedGraph.rademacherVec s ⬝ᵥ y.ofLp = 0 := hs y.ofLp hy'
      have hinner : inner ℝ y (WithLp.toLp 2 (SignedGraph.rademacherVec s)) =
          SignedGraph.rademacherVec s ⬝ᵥ y.ofLp := by
        have hy_eq : y = WithLp.toLp 2 y.ofLp := (WithLp.ofLp_injective 2 rfl).symm
        conv_lhs => rw [hy_eq]
        rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
      rw [hinner, hdot]
    · rintro ⟨z, hz, hzs⟩ x hx
      have hxE : WithLp.toLp 2 x ∈ E := by
        rw [SignedGraph.mem_euclideanEigenspace_iff]
        change G.toAllPos.adjMatrix ℝ *ᵥ x = lam • x
        rw [← SignedGraph.eigenspace_toAllPos, SignedGraph.mem_eigenspace_iff] at hx
        exact hx
      have horth := (Submodule.mem_orthogonal E z).mp hz (WithLp.toLp 2 x) hxE
      have hz_eq : z = WithLp.toLp 2 z.ofLp := (WithLp.ofLp_injective 2 rfl).symm
      rw [hz_eq, EuclideanSpace.inner_toLp_toLp, star_trivial] at horth
      have hzeq : z.ofLp = SignedGraph.rademacherVec s := hzs
      rw [← hzeq]
      exact horth
  rw [hset, ← hdim_W]
  exact ncard_rademacher_sub_mem_submodule_le W 0

/-- For `lam ∈ G.toAllPos.spec`, the uniform probability that a random switching lies in
`eigenspaceOrthSwitchings G lam` is at most `2 ^ (-m_lam)`. -/
theorem prob_eigenspaceOrthSwitchings_le_two_pow_neg (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} (hlam : lam ∈ G.toAllPos.spec) :
    (uniformBoolCubeMeasure V).real
        {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ≤
      (2 : ℝ) ^ (-(G.toAllPos.eigenvalueMultiplicity lam : ℤ)) := by
  have hm_le : G.toAllPos.eigenvalueMultiplicity lam ≤ Fintype.card V := by
    calc G.toAllPos.eigenvalueMultiplicity lam
      _ ≤ ∑ μ ∈ G.toAllPos.spec, G.toAllPos.eigenvalueMultiplicity μ :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hlam
      _ = Fintype.card V := G.toAllPos.sum_eigenvalueMultiplicity_spec
  have hprob : (uniformBoolCubeMeasure V).real
      {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} =
      ({s : V → ℤˣ | s ∈ eigenspaceOrthSwitchings G lam}.ncard : ℝ) /
        (2 : ℝ) ^ Fintype.card V := by
    rw [Set.ofPred_mem_eq]
    exact uniformBoolCubeMeasure_real_boolCubeToSwitching (eigenspaceOrthSwitchings G lam)
  have hcount : ({s : V → ℤˣ | s ∈ eigenspaceOrthSwitchings G lam}.ncard : ℝ) ≤
      (2 : ℝ) ^ (Fintype.card V - G.toAllPos.eigenvalueMultiplicity lam) := by
    exact_mod_cast ncard_eigenspaceOrthSwitchings_le G lam
  rw [hprob]
  calc ({s : V → ℤˣ | s ∈ eigenspaceOrthSwitchings G lam}.ncard : ℝ) /
        (2 : ℝ) ^ Fintype.card V
    _ ≤ (2 : ℝ) ^ (Fintype.card V - G.toAllPos.eigenvalueMultiplicity lam) /
          (2 : ℝ) ^ Fintype.card V :=
      div_le_div_of_nonneg_right hcount (by positivity)
    _ = (2 : ℝ) ^ (-(G.toAllPos.eigenvalueMultiplicity lam : ℤ)) :=
      two_pow_sub_div_two_pow hm_le

end SubspaceCounting

/-! ### 4. Induced Subgraph Support Lemma, `ℰ(L)`, and Claim 2.2 -/

section SmallSupport

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Induced subgraph support lemma**: if `x ∈ G.eigenspace lam` is nonzero with `k = |supp(x)|`,
then `1 ≤ k` and `lam` is an eigenvalue of some simple graph `H : SimpleGraph (Fin k)`. -/
theorem mem_spec_induce_support_of_mem_eigenspace (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : ℝ} {x : V → ℝ} (hx : x ∈ G.eigenspace lam) (hne : x ≠ 0) :
    1 ≤ (Function.support x).ncard ∧
      ∃ H : SimpleGraph (Fin (Function.support x).ncard), lam ∈ H.toAllPos.spec := by
  classical
  let S : Set V := Function.support x
  have hS_ne : S.Nonempty := Function.support_nonempty_iff.mpr hne
  have hS_pos : 0 < S.ncard := (Set.ncard_pos S.toFinite).mpr hS_ne
  refine ⟨hS_pos, ?_⟩
  let GS : SimpleGraph S := G.induce S
  let xS : S → ℝ := fun v ↦ x v.1
  have hxS_ne : xS ≠ 0 := by
    obtain ⟨v₀, hv₀⟩ := hS_ne
    intro h0
    have := congrFun h0 ⟨v₀, hv₀⟩
    exact hv₀ this
  have hxS_eig : xS ∈ GS.eigenspace lam := by
    rw [SimpleGraph.mem_eigenspace_iff_sum_neighborFinset]
    intro u
    have hG := (SimpleGraph.mem_eigenspace_iff_sum_neighborFinset G lam x).mp hx u.1
    have hsum : ∑ w ∈ GS.neighborFinset u, xS w = ∑ b ∈ G.neighborFinset u.1, x b := by
      refine Finset.sum_of_injOn Subtype.val Subtype.val_injective.injOn ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, GS,
          SimpleGraph.induce_adj] at hw ⊢
        exact hw
      · intro b hb hnot
        by_contra hb0
        have hbS : b ∈ S := hb0
        apply hnot
        refine ⟨⟨b, hbS⟩, ?_, rfl⟩
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, GS, SimpleGraph.induce_adj]
        exact (SimpleGraph.mem_neighborFinset G u.1 b).mp (Finset.mem_coe.mp hb)
      · intro _ _
        rfl
    rw [hsum, hG]
  have hmem_GS : lam ∈ GS.spectrumMultiset :=
    (GS.mem_spectrumMultiset_iff_exists_eigenvector lam).mpr ⟨xS, hxS_ne, hxS_eig⟩
  have hcard : Fintype.card S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let H : SimpleGraph (Fin S.ncard) := GS.overFin hcard
  let e : GS ≃g H := GS.overFinIso hcard
  have hmem_H : lam ∈ H.toAllPos.spec := by
    rw [SignedGraph.spec_toAllPos, Multiset.mem_toFinset, ← e.spectrumMultiset_eq]
    exact hmem_GS
  exact ⟨H, hmem_H⟩

/-- `ℰ(L)`: finite set of all real eigenvalues of simple graphs on `Fin k` for `1 ≤ k ≤ L`. -/
noncomputable def smallGraphEigenvalues (L : ℕ) : Finset ℝ :=
  @Finset.biUnion ℕ ℝ (Classical.decEq ℝ) (Finset.Icc 1 L) fun k ↦
    @Finset.biUnion (SimpleGraph (Fin k)) ℝ (Classical.decEq ℝ) Finset.univ fun H ↦
      H.toAllPos.spec

/-- Definitional expansion of `smallGraphEigenvalues`. -/
theorem smallGraphEigenvalues_def (L : ℕ) :
    smallGraphEigenvalues L =
      @Finset.biUnion ℕ ℝ (Classical.decEq ℝ) (Finset.Icc 1 L) fun k ↦
        @Finset.biUnion (SimpleGraph (Fin k)) ℝ (Classical.decEq ℝ) Finset.univ fun H ↦
          H.toAllPos.spec := by rfl

/-- Membership characterization for `smallGraphEigenvalues`. -/
theorem mem_smallGraphEigenvalues_iff (L : ℕ) (lam : ℝ) :
    lam ∈ smallGraphEigenvalues L ↔
      ∃ k ∈ Finset.Icc 1 L, ∃ H : SimpleGraph (Fin k), lam ∈ H.toAllPos.spec := by
  classical
  rw [smallGraphEigenvalues_def]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]

/-- Every eigenvalue in `Λ_L` belongs to `ℰ(L)`. -/
theorem smallSupportSpec_subset_smallGraphEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) :
    smallSupportSpec G L ⊆ smallGraphEigenvalues L := by
  intro lam hlam
  obtain ⟨_, x, hx, hne, hle⟩ := (mem_smallSupportSpec_iff G L lam).mp hlam
  obtain ⟨hk_ge, H, hspec⟩ := mem_spec_induce_support_of_mem_eigenspace G hx hne
  exact (mem_smallGraphEigenvalues_iff L lam).mpr
    ⟨(Function.support x).ncard, Finset.mem_Icc.mpr ⟨hk_ge, hle⟩, H, hspec⟩

/-- Cardinality bound `|ℰ(L)| ≤ ∑_{k=1}^L k * 2 ^ (k.choose 2)`. -/
theorem card_smallGraphEigenvalues_le (L : ℕ) :
    (smallGraphEigenvalues L).card ≤ ∑ k ∈ Finset.Icc 1 L, k * 2 ^ (k.choose 2) := by
  classical
  rw [smallGraphEigenvalues_def]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine Finset.card_biUnion_le.trans ?_
  have hspec_card : ∀ H : SimpleGraph (Fin k), H.toAllPos.spec.card ≤ k := fun H ↦ by
    calc H.toAllPos.spec.card
      _ ≤ H.toAllPos.spectrumMultiset.card := by
        rw [SignedGraph.spec_def]
        exact Multiset.toFinset_card_le _
      _ = Fintype.card (Fin k) := H.toAllPos.card_spectrumMultiset
      _ = k := Fintype.card_fin k
  calc ∑ H : SimpleGraph (Fin k), H.toAllPos.spec.card
    _ ≤ ∑ _H : SimpleGraph (Fin k), k := Finset.sum_le_sum fun H _ ↦ hspec_card H
    _ = Fintype.card (SimpleGraph (Fin k)) * k := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = k * 2 ^ (k.choose 2) := by
      rw [SimpleGraph.card_simpleGraph_fin, mul_comm]

private lemma nat_mul_two_pow_neg_le_half (m : ℕ) :
    (m : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ≤ 1 / 2 := by
  rcases m with _ | m
  · norm_num
  · have hpow : 2 * (m + 1) ≤ 2 ^ (m + 1) := by
      induction m with
      | zero => decide
      | succ r ih =>
        have h2 : 2 ≤ 2 ^ (r + 1) :=
          Nat.le_self_pow (Nat.succ_ne_zero r) 2
        calc 2 * (r + 1 + 1)
          _ = 2 * (r + 1) + 2 := by ring
          _ ≤ 2 ^ (r + 1) + 2 ^ (r + 1) := add_le_add ih h2
          _ = 2 ^ (r + 2) := by ring
    have hpowR : (2 : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast hpow
    rw [zpow_neg, zpow_natCast, mul_inv_le_iff₀ (by positivity)]
    linarith

private lemma sum_Icc_mul_two_pow_choose_le (L : ℕ) :
    ∑ k ∈ Finset.Icc 1 L, k * 2 ^ (k.choose 2) ≤ L ^ 2 * 2 ^ (L.choose 2) := by
  have hterm : ∀ k ∈ Finset.Icc 1 L, k * 2 ^ (k.choose 2) ≤ L * 2 ^ (L.choose 2) := by
    intro k hk
    have hk_le : k ≤ L := (Finset.mem_Icc.mp hk).2
    exact Nat.mul_le_mul hk_le (Nat.pow_le_pow_right (by decide) (Nat.choose_le_choose 2 hk_le))
  have hcard : (Finset.Icc 1 L).card = L := by
    rw [Nat.card_Icc]
    omega
  calc ∑ k ∈ Finset.Icc 1 L, k * 2 ^ (k.choose 2)
    _ ≤ ∑ _k ∈ Finset.Icc 1 L, L * 2 ^ (L.choose 2) := Finset.sum_le_sum hterm
    _ = (Finset.Icc 1 L).card * (L * 2 ^ (L.choose 2)) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = L ^ 2 * 2 ^ (L.choose 2) := by
      rw [hcard]
      ring

/-- **Small-support eigenvalue bound (multiplicity-weighted form)**: for `1 ≤ L`,
`∑_{λ ∈ Λ_L} m_λ P(s ⊥ E_λ) ≤ L ^ 2 * 2 ^ (L.choose 2)`. -/
theorem sum_smallSupportSpec_prob_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) (hL : 1 ≤ L) :
    ∑ lam ∈ smallSupportSpec G L,
        (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
          (uniformBoolCubeMeasure V).real
            {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ≤
      (L : ℝ) ^ 2 * (2 : ℝ) ^ (L.choose 2) := by
  let S : ℝ := ∑ lam ∈ smallSupportSpec G L,
    (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
      (uniformBoolCubeMeasure V).real
        {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam}
  have hsum1 : S ≤ ((smallSupportSpec G L).card : ℝ) * (1 / 2 : ℝ) := by
    calc S
      _ ≤ ∑ lam ∈ smallSupportSpec G L,
          (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
            (2 : ℝ) ^ (-(G.toAllPos.eigenvalueMultiplicity lam : ℤ)) :=
        Finset.sum_le_sum fun lam hlam ↦ mul_le_mul_of_nonneg_left
          (prob_eigenspaceOrthSwitchings_le_two_pow_neg G (smallSupportSpec_subset G L hlam))
          (Nat.cast_nonneg _)
      _ ≤ ∑ _lam ∈ smallSupportSpec G L, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun lam _ ↦
          nat_mul_two_pow_neg_le_half (G.toAllPos.eigenvalueMultiplicity lam)
      _ = ((smallSupportSpec G L).card : ℝ) * (1 / 2 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : ((smallSupportSpec G L).card : ℝ) ≤
      ((∑ k ∈ Finset.Icc 1 L, k * 2 ^ (k.choose 2) : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card (smallSupportSpec_subset_smallGraphEigenvalues G L)).trans
      (card_smallGraphEigenvalues_le L)
  have hpos : (0 : ℝ) < ((∑ k ∈ Finset.Icc 1 L, k * 2 ^ (k.choose 2) : ℕ) : ℝ) := by
    have h1 : 1 ≤ ∑ k ∈ Finset.Icc 1 L, k * 2 ^ (k.choose 2) := by
      calc 1 = 1 * 2 ^ ((1 : ℕ).choose 2) := by decide
        _ ≤ ∑ k ∈ Finset.Icc 1 L, k * 2 ^ (k.choose 2) :=
          Finset.single_le_sum (f := fun k : ℕ ↦ k * 2 ^ (k.choose 2))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hL⟩)
    exact_mod_cast h1
  have hbound : ((∑ k ∈ Finset.Icc 1 L, k * 2 ^ (k.choose 2) : ℕ) : ℝ) ≤
      (L : ℝ) ^ 2 * (2 : ℝ) ^ (L.choose 2) := by
    exact_mod_cast sum_Icc_mul_two_pow_choose_le L
  have hlt : S < (L : ℝ) ^ 2 * (2 : ℝ) ^ (L.choose 2) := by
    calc S
      _ ≤ ((smallSupportSpec G L).card : ℝ) * (1 / 2 : ℝ) := hsum1
      _ ≤ ((∑ k ∈ Finset.Icc 1 L, k * 2 ^ (k.choose 2) : ℕ) : ℝ) * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hcard (by norm_num)
      _ < ((∑ k ∈ Finset.Icc 1 L, k * 2 ^ (k.choose 2) : ℕ) : ℝ) := by linarith
      _ ≤ (L : ℝ) ^ 2 * (2 : ℝ) ^ (L.choose 2) := hbound
  exact hlt.le

/-- **Small-support eigenvalue bound (distinct-eigenvalue form)**: for `1 ≤ L`,
`∑_{λ ∈ Λ_L} P(s ⊥ E_λ) ≤ L ^ 2 * 2 ^ (L.choose 2)`. -/
theorem sum_smallSupportSpec_prob_distinct_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (L : ℕ) (hL : 1 ≤ L) :
    ∑ lam ∈ smallSupportSpec G L,
        (uniformBoolCubeMeasure V).real
          {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ≤
      (L : ℝ) ^ 2 * (2 : ℝ) ^ (L.choose 2) := by
  have hterm : ∀ lam ∈ smallSupportSpec G L,
      (uniformBoolCubeMeasure V).real
          {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} ≤
        (G.toAllPos.eigenvalueMultiplicity lam : ℝ) *
          (uniformBoolCubeMeasure V).real
            {ω : V → Bool | boolCubeToSwitching V ω ∈ eigenspaceOrthSwitchings G lam} := by
    intro lam hlam
    have hmem : lam ∈ G.toAllPos.spec := smallSupportSpec_subset G L hlam
    have hm_pos : 1 ≤ G.toAllPos.eigenvalueMultiplicity lam := by
      rw [SignedGraph.spec_def, Multiset.mem_toFinset, ← Multiset.count_pos] at hmem
      rw [SignedGraph.eigenvalueMultiplicity_def]
      exact hmem
    have hm_ge : (1 : ℝ) ≤ (G.toAllPos.eigenvalueMultiplicity lam : ℝ) := by
      exact_mod_cast hm_pos
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm_ge measureReal_nonneg
  exact (Finset.sum_le_sum hterm).trans (sum_smallSupportSpec_prob_le G L hL)

end SmallSupport

end Papers.arxiv_2609_27046
