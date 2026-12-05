module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18232.DoubleCover

/-!
# Permutation-Pair Correspondence for Double-Cover Configurations (`arXiv:2601.18232`)

This module develops the exact permutation-pair correspondence $h$ between
$\mathcal{S}_n \times \mathcal{S}_n$ and valid configurations
$\mathcal{C}(\widehat{\mathcal{N}}_2)$ (Appendices F and H of Zhou and Vontobel,
`arXiv:2601.18232v1`), establishes exact fiber cardinalities $2^{c(x)}$, derives the
weighted master summation identity over `validHatConfigs n`, and proves the average
identity $g_{\mathrm{avg}}(\sigma_1, \sigma_2) = \prod_i \theta_{i,\sigma_1(i)}
\theta_{i,\sigma_2(i)}$ together with the trivial double-cover partition sum identity
$Z(\widehat{\mathsf{N}}_0) = \mathrm{perm}(\boldsymbol{\theta})^2$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_18232.hatConfigOfPermPair`: map $h(\sigma_1, \sigma_2, \mathbf{b})$ from
  permutation pairs and cycle colorings to valid configurations.
* `Papers.arxiv_2601_18232.card_matchingPermPairs`: exact fiber cardinality $2^{c(x)}$.
* `Papers.arxiv_2601_18232.sum_validHatConfigs_eq`: exact weighted summation identity relating
  sums over `validHatConfigs n` to sums over $\mathcal{S}_n \times \mathcal{S}_n$.
* `Papers.arxiv_2601_18232.hatNfgGlobal_avg_hatConfigOfPermPair`: average identity
  $g_{\mathrm{avg}}(\sigma_1, \sigma_2) = \prod_i \theta_{i,\sigma_1(i)} \theta_{i,\sigma_2(i)}$.
* `Papers.arxiv_2601_18232.hatNfgPartitionSum_false_eq_sq_permanent`:
  $Z(\widehat{\mathsf{N}}_0) = \mathrm{perm}(\boldsymbol{\theta})^2$.
-/

namespace Papers.arxiv_2601_18232

public section

open scoped BigOperators Matrix ComplexConjugate

/-! ### Vertex-Profile and Cycle Helpers -/

/-- Characterization of valid vertex profiles in terms of `(1,1)`, `(0,1)`, or `(1,0)`
edge counts. -/
lemma isValidVertexProfile_iff {n : ℕ} (v : Fin n → Fin 2 × Fin 2) :
    IsValidVertexProfile v ↔
      ((Finset.univ.filter fun k => v k = (1, 1)).card = 1 ∧
        ∀ k, v k = (1, 1) ∨ v k = (0, 0)) ∨
      ((Finset.univ.filter fun k => v k = (0, 1)).card = 2 ∧
        ∀ k, v k = (0, 1) ∨ v k = (0, 0)) ∨
      ((Finset.univ.filter fun k => v k = (1, 0)).card = 2 ∧
        ∀ k, v k = (1, 0) ∨ v k = (0, 0)) := by
  rw [← hatLeftCheck_ne_zero_iff, hatLeftCheck_def]
  split_ifs with h1 h2 h3
  · exact ⟨fun _ => Or.inl h1, fun _ => one_ne_zero⟩
  · exact ⟨fun _ => Or.inr (Or.inl h2), fun _ => one_ne_zero⟩
  · exact ⟨fun _ => Or.inr (Or.inr h3), fun _ => neg_ne_zero.mpr one_ne_zero⟩
  · exact ⟨fun h => absurd rfl h, fun h => by rcases h with h | h | h <;> contradiction⟩

/-- Transposing a valid double-cover configuration yields a valid configuration. -/
lemma isValidHatConfig_transpose {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    (hx : IsValidHatConfig x) : IsValidHatConfig (fun j i => x i j) := by
  rw [isValidHatConfig_def] at hx ⊢
  exact ⟨fun j => by simpa [hatRightCheck_def] using hx.2 j,
         fun i => by simpa [hatRightCheck_def] using hx.1 i⟩

private lemma hatLeftCheck_of_single_one_one {n : ℕ} (v : Fin n → Fin 2 × Fin 2) (k₀ : Fin n)
    (h0 : v k₀ = (1, 1)) (hrest : ∀ k, k ≠ k₀ → v k = (0, 0)) : hatLeftCheck v = 1 := by
  rw [hatLeftCheck_def]
  have hfilt : (Finset.univ.filter fun k => v k = (1, 1)) = {k₀} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk => by by_contra hne; rw [hrest k hne] at hk; simp at hk, fun hk => hk ▸ h0⟩
  have hall : ∀ k, v k = (1, 1) ∨ v k = (0, 0) := fun k =>
    if hk : k = k₀ then Or.inl (hk ▸ h0) else Or.inr (hrest k hk)
  simp [hfilt, hall]

private lemma hatLeftCheck_of_pair {n : ℕ} (v : Fin n → Fin 2 × Fin 2)
    (k₁ k₂ : Fin n) (hne : k₁ ≠ k₂) (b : Bool)
    (h1 : v k₁ = if b then (1, 0) else (0, 1))
    (h2 : v k₂ = if b then (1, 0) else (0, 1))
    (hrest : ∀ k, k ≠ k₁ → k ≠ k₂ → v k = (0, 0)) :
    hatLeftCheck v = if b then -1 else 1 := by
  let val : Fin 2 × Fin 2 := if b then (1, 0) else (0, 1)
  have hfilt : (Finset.univ.filter fun k => v k = val) = {k₁, k₂} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hk => by
      by_contra hnot; push Not at hnot
      rw [hrest k hnot.1 hnot.2] at hk; cases b <;> simp [val] at hk,
      fun h => by rcases h with rfl | rfl <;> assumption⟩
  have hall : ∀ k, v k = val ∨ v k = (0, 0) := fun k =>
    if hk1 : k = k₁ then Or.inl (hk1 ▸ h1)
    else if hk2 : k = k₂ then Or.inl (hk2 ▸ h2)
    else Or.inr (hrest k hk1 hk2)
  have hcard : ({k₁, k₂} : Finset (Fin n)).card = 2 := Finset.card_pair hne
  rw [hatLeftCheck_def]
  cases b
  · simp only [val, Bool.false_eq_true, ↓reduceIte] at hfilt hall h1 ⊢
    have h11 : ¬ ((Finset.univ.filter fun k => v k = (1, 1)).card = 1 ∧
        ∀ k, v k = (1, 1) ∨ v k = (0, 0)) := fun ⟨_, h⟩ => by
      rcases h k₁ with h | h <;> simp [h1] at h
    simp [h11, hfilt, hcard, hall]
  · simp only [val, ↓reduceIte] at hfilt hall h1 ⊢
    have h11 : ¬ ((Finset.univ.filter fun k => v k = (1, 1)).card = 1 ∧
        ∀ k, v k = (1, 1) ∨ v k = (0, 0)) := fun ⟨_, h⟩ => by
      rcases h k₁ with h | h <;> simp [h1] at h
    have h01 : ¬ ((Finset.univ.filter fun k => v k = (0, 1)).card = 2 ∧
        ∀ k, v k = (0, 1) ∨ v k = (0, 0)) := fun ⟨_, h⟩ => by
      rcases h k₁ with h | h <;> simp [h1] at h
    simp [h11, h01, hfilt, hcard, hall]

private lemma perm_zpow_apply_succ {α : Type*} (π : Equiv.Perm α) (k : ℤ) (a : α) :
    (π ^ (k + 1)) a = π ((π ^ k) a) := by
  rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]

private lemma perm_prop_const_on_sameCycle {n : ℕ} (π : Equiv.Perm (Fin n)) (P : Fin n → Prop)
    (hstep : ∀ j ∈ π.support, P (π j) ↔ P j)
    {j₁ j₂ : Fin n} (hcyc : π.SameCycle j₁ j₂) (hj₁ : j₁ ∈ π.support) : P j₁ ↔ P j₂ := by
  obtain ⟨k, rfl⟩ := hcyc
  have hsupp : ∀ m : ℤ, (π ^ m) j₁ ∈ π.support := fun m => by
    rw [Equiv.Perm.mem_support]; intro hfix
    have hcomm : π ((π ^ m) j₁) = (π ^ m) (π j₁) := by
      rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_one_add, ← zpow_add_one, add_comm]
    rw [hcomm] at hfix; exact Equiv.Perm.mem_support.mp hj₁ ((π ^ m).injective hfix)
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [perm_zpow_apply_succ]; exact ih.trans (hstep _ (hsupp k)).symm
  | pred k ih =>
    have hk : (π ^ (-(k : ℤ))) j₁ = π ((π ^ (-(k : ℤ) - 1)) j₁) := by
      have := perm_zpow_apply_succ π (-(k : ℤ) - 1) j₁; rwa [sub_add_cancel] at this
    rw [hk] at ih; exact ih.trans (hstep _ (hsupp (-(k : ℤ) - 1)))

private lemma sameCycle_of_mem_cycleFactor_support {n : ℕ} {π c : Equiv.Perm (Fin n)}
    (hc : c ∈ π.cycleFactorsFinset) {a b : Fin n} (ha : a ∈ c.support) (hb : b ∈ c.support) :
    π.SameCycle a b := by
  have ⟨hcyc, hagree⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc
  obtain ⟨k, rfl⟩ := hcyc.sameCycle (Equiv.Perm.mem_support.mp ha) (Equiv.Perm.mem_support.mp hb)
  have hzpow : ∀ m : ℤ, (c ^ m) a ∈ c.support ∧ (c ^ m) a = (π ^ m) a := fun m => by
    induction m using Int.induction_on with
    | zero => exact ⟨ha, rfl⟩
    | succ m ih =>
      rw [perm_zpow_apply_succ, perm_zpow_apply_succ]
      refine ⟨?_, by rw [← ih.2, hagree _ ih.1]⟩
      rw [Equiv.Perm.mem_support]; intro hfix
      exact Equiv.Perm.mem_support.mp ih.1 (c.injective hfix)
    | pred m ih =>
      have h1 : (c ^ (-(m : ℤ))) a = c ((c ^ (-(m : ℤ) - 1)) a) := by
        have := perm_zpow_apply_succ c (-(m : ℤ) - 1) a; rwa [sub_add_cancel] at this
      have h2 : (π ^ (-(m : ℤ))) a = π ((π ^ (-(m : ℤ) - 1)) a) := by
        have := perm_zpow_apply_succ π (-(m : ℤ) - 1) a; rwa [sub_add_cancel] at this
      have hmem : (c ^ (-(m : ℤ) - 1)) a ∈ c.support := by
        rw [Equiv.Perm.mem_support]; intro hfix; rw [hfix] at h1
        exact Equiv.Perm.mem_support.mp ih.1 (by rw [h1, hfix])
      exact ⟨hmem, π.injective (by rw [← h2, ← ih.2, h1, hagree _ hmem])⟩
  exact ⟨k, (hzpow k).2.symm⟩

/-! ### Part 1: Permutation-Pair Correspondence $h$ -/

/-- Valid configuration $h(\sigma_1, \sigma_2, \mathbf{b})$ associated to a permutation pair
$(\sigma_1, \sigma_2) \in \mathcal{S}_n \times \mathcal{S}_n$ and a cycle coloring
$\mathbf{b} : (\sigma_1 \sigma_2^{-1}).\mathrm{cycleFactorsFinset} \to \mathrm{Bool}$,
assigning `(1,1)` to shared edges, `(0,1)` to cycles colored `false`, and `(1,0)` to cycles
colored `true`. -/
noncomputable def hatConfigOfPermPair {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) : Fin n → Fin n → Fin 2 × Fin 2 := by
  classical
  exact fun i j =>
    if j = σ₁ i ∧ j = σ₂ i then (1, 1)
    else if j = σ₁ i ∨ j = σ₂ i then
      if hmem : (σ₁ * σ₂⁻¹).cycleOf j ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset then
        if b ⟨(σ₁ * σ₂⁻¹).cycleOf j, hmem⟩ then (1, 0) else (0, 1)
      else (0, 0)
    else (0, 0)

private lemma cycleOf_apply_sigma_eq {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (i : Fin n) :
    (σ₁ * σ₂⁻¹).cycleOf (σ₁ i) = (σ₁ * σ₂⁻¹).cycleOf (σ₂ i) := by
  classical
  have hsc : (σ₁ * σ₂⁻¹).SameCycle (σ₁ i) (σ₂ i) := by
    have h1 : (σ₁ * σ₂⁻¹) (σ₂ i) = σ₁ i := by simp
    rw [← h1]; exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)
  exact hsc.cycleOf_eq

private lemma mem_support_of_sigma_ne {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) {i j : Fin n}
    (hne : σ₁ i ≠ σ₂ i) (hj : j = σ₁ i ∨ j = σ₂ i) : j ∈ (σ₁ * σ₂⁻¹).support := by
  rw [Equiv.Perm.mem_support]
  rcases hj with rfl | rfl
  · intro heq; have h2 : (σ₁ * σ₂⁻¹) (σ₂ i) = σ₁ i := by simp
    exact hne ((σ₁ * σ₂⁻¹).injective (heq.trans h2.symm))
  · simpa using hne

lemma cycleOf_mem_cycleFactorsFinset_of_sigma_ne {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    {i j : Fin n} (hne : σ₁ i ≠ σ₂ i) (hj : j = σ₁ i ∨ j = σ₂ i) :
    (σ₁ * σ₂⁻¹).cycleOf j ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset := by
  classical
  exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support_of_sigma_ne σ₁ σ₂ hne hj)

private lemma sigma_ne_of_inv_mem_support {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : j ∈ (σ₁ * σ₂⁻¹).support) : σ₁ (σ₁⁻¹ j) ≠ σ₂ (σ₁⁻¹ j) := by
  intro heq
  have h1 : σ₂ (σ₁⁻¹ j) = j := by simpa using heq.symm
  have h2 : (σ₁ * σ₂⁻¹) j = j := by
    change σ₁ (σ₂⁻¹ j) = j; conv_lhs => rw [← h1]
    simp
  exact Equiv.Perm.mem_support.mp hj h2

/-- Every cycle factor `c` of `σ₁ * σ₂⁻¹` is represented by some row index `i` with
`σ₁ i ≠ σ₂ i` and `(σ₁ * σ₂⁻¹).cycleOf (σ₁ i) = c`. -/
lemma exists_row_of_mem_cycleFactorsFinset {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    {c : Equiv.Perm (Fin n)} (hc : c ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset) :
    ∃ i : Fin n, σ₁ i ≠ σ₂ i ∧ (σ₁ * σ₂⁻¹).cycleOf (σ₁ i) = c := by
  classical
  obtain ⟨j, hj⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
  have hceq : c = (σ₁ * σ₂⁻¹).cycleOf j :=
    (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff (σ₁ * σ₂⁻¹) c hc j).mpr
      (Equiv.Perm.mem_support.mpr hj.1)
  have hjmem : j ∈ (σ₁ * σ₂⁻¹).support :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (hceq ▸ hc)
  refine ⟨σ₁⁻¹ j, sigma_ne_of_inv_mem_support σ₁ σ₂ hjmem, ?_⟩
  simpa using hceq.symm

lemma hatConfigOfPermPair_apply_eq_one_one {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) {i j : Fin n}
    (h1 : j = σ₁ i) (h2 : j = σ₂ i) : hatConfigOfPermPair σ₁ σ₂ b i j = (1, 1) := by
  classical subst h1; simp [hatConfigOfPermPair, h2]

lemma hatConfigOfPermPair_apply_of_ne {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) {i j : Fin n}
    (hne : σ₁ i ≠ σ₂ i) (hj : j = σ₁ i ∨ j = σ₂ i) :
    hatConfigOfPermPair σ₁ σ₂ b i j =
      if b ⟨(σ₁ * σ₂⁻¹).cycleOf j, cycleOf_mem_cycleFactorsFinset_of_sigma_ne σ₁ σ₂ hne hj⟩
      then (1, 0) else (0, 1) := by
  classical
  have hnot : ¬ (j = σ₁ i ∧ j = σ₂ i) := fun ⟨h1, h2⟩ => hne (h1.symm.trans h2)
  have hmem := cycleOf_mem_cycleFactorsFinset_of_sigma_ne σ₁ σ₂ hne hj
  simp only [hatConfigOfPermPair, hnot, ↓reduceIte, hj, hmem, ↓reduceDIte]

lemma hatConfigOfPermPair_apply_eq_zero_zero {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) {i j : Fin n}
    (h1 : j ≠ σ₁ i) (h2 : j ≠ σ₂ i) : hatConfigOfPermPair σ₁ σ₂ b i j = (0, 0) := by
  classical simp [hatConfigOfPermPair, h1, h2]

/-- Every cycle factor `c` of `σ₁ * σ₂⁻¹` is witnessed by an edge `(i, j)` whose entry in
`hatConfigOfPermPair σ₁ σ₂ b` reflects the color `b ⟨c, hc⟩`. -/
lemma exists_entry_of_mem_cycleFactorsFinset {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) {c : Equiv.Perm (Fin n)}
    (hc : c ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset) :
    ∃ i j : Fin n, hatConfigOfPermPair σ₁ σ₂ b i j = if b ⟨c, hc⟩ then (1, 0) else (0, 1) := by
  classical
  obtain ⟨i, hne, hci⟩ := exists_row_of_mem_cycleFactorsFinset σ₁ σ₂ hc
  refine ⟨i, σ₁ i, ?_⟩
  rw [hatConfigOfPermPair_apply_of_ne σ₁ σ₂ b hne (Or.inl rfl)]
  have hsub : (⟨(σ₁ * σ₂⁻¹).cycleOf (σ₁ i),
      cycleOf_mem_cycleFactorsFinset_of_sigma_ne σ₁ σ₂ hne (Or.inl rfl)⟩ :
      (σ₁ * σ₂⁻¹).cycleFactorsFinset) = ⟨c, hc⟩ := Subtype.ext hci
  rw [hsub]

/-- Every configuration $h(\sigma_1, \sigma_2, \mathbf{b})$ matches $(\sigma_1, \sigma_2)$. -/
theorem hatConfigOfPermPair_matchesPermPair {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) :
    MatchesPermPair (hatConfigOfPermPair σ₁ σ₂ b) σ₁ σ₂ := by
  rw [matchesPermPair_def]; intro i j
  by_cases h11 : j = σ₁ i ∧ j = σ₂ i
  · rw [hatConfigOfPermPair_apply_eq_one_one σ₁ σ₂ b h11.1 h11.2]
    exact ⟨⟨fun _ => h11, fun _ => rfl⟩, ⟨fun _ => Or.inl h11.1, fun _ => by decide⟩⟩
  · by_cases hor : j = σ₁ i ∨ j = σ₂ i
    · have hne : σ₁ i ≠ σ₂ i := fun heq =>
        h11 (by rcases hor with rfl | rfl <;> exact ⟨by simp [heq], by simp [heq]⟩)
      rw [hatConfigOfPermPair_apply_of_ne σ₁ σ₂ b hne hor]
      split_ifs <;>
        exact ⟨⟨fun h => by simp at h, fun h => absurd h h11⟩, ⟨fun _ => hor, fun _ => by decide⟩⟩
    · push Not at hor
      rw [hatConfigOfPermPair_apply_eq_zero_zero σ₁ σ₂ b hor.1 hor.2]
      exact ⟨⟨fun h => by simp at h, fun h => absurd h h11⟩,
        ⟨fun h => absurd rfl h, fun h => False.elim (h.elim hor.1 hor.2)⟩⟩

private lemma hatLeftCheck_hatConfigOfPermPair {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) (i : Fin n) :
    hatLeftCheck (hatConfigOfPermPair σ₁ σ₂ b i) =
      if hne : σ₁ i ≠ σ₂ i then
        if b ⟨(σ₁ * σ₂⁻¹).cycleOf (σ₁ i),
            cycleOf_mem_cycleFactorsFinset_of_sigma_ne σ₁ σ₂ hne (Or.inl rfl)⟩
        then -1 else 1
      else 1 := by
  classical
  by_cases hne : σ₁ i ≠ σ₂ i
  · rw [dite_eq_left_of_eq_true (eq_true hne)]
    have hmem := cycleOf_mem_cycleFactorsFinset_of_sigma_ne σ₁ σ₂ hne (Or.inl rfl)
    have hsub : (⟨(σ₁ * σ₂⁻¹).cycleOf (σ₂ i),
        cycleOf_mem_cycleFactorsFinset_of_sigma_ne σ₁ σ₂ hne (Or.inr rfl)⟩ :
        (σ₁ * σ₂⁻¹).cycleFactorsFinset) = ⟨(σ₁ * σ₂⁻¹).cycleOf (σ₁ i), hmem⟩ :=
      Subtype.ext (cycleOf_apply_sigma_eq σ₁ σ₂ i).symm
    have h2 := hatConfigOfPermPair_apply_of_ne σ₁ σ₂ b hne (Or.inr rfl)
    rw [hsub] at h2
    exact hatLeftCheck_of_pair _ (σ₁ i) (σ₂ i) hne
      (b ⟨(σ₁ * σ₂⁻¹).cycleOf (σ₁ i), hmem⟩)
      (hatConfigOfPermPair_apply_of_ne σ₁ σ₂ b hne (Or.inl rfl)) h2
      (fun j h1 h2 => hatConfigOfPermPair_apply_eq_zero_zero σ₁ σ₂ b h1 h2)
  · rw [dite_eq_right_of_eq_false (eq_false hne)]
    push Not at hne
    exact hatLeftCheck_of_single_one_one _ (σ₁ i)
      (hatConfigOfPermPair_apply_eq_one_one σ₁ σ₂ b rfl hne)
      (fun j hj => hatConfigOfPermPair_apply_eq_zero_zero σ₁ σ₂ b hj (hne ▸ hj))

private lemma hatRightCheck_hatConfigOfPermPair {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) (j : Fin n) :
    hatRightCheck (fun i => hatConfigOfPermPair σ₁ σ₂ b i j) =
      if hne : σ₁⁻¹ j ≠ σ₂⁻¹ j then
        if b ⟨(σ₁ * σ₂⁻¹).cycleOf j, by
            classical
            rw [Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff, Equiv.Perm.mem_support]
            intro heq; apply hne
            exact σ₁.injective (by simpa using (heq : σ₁ (σ₂⁻¹ j) = j).symm)⟩
        then -1 else 1
      else 1 := by
  classical
  rw [hatRightCheck_def]
  have haux : ∀ hne : σ₁⁻¹ j ≠ σ₂⁻¹ j,
      hatLeftCheck (fun i => hatConfigOfPermPair σ₁ σ₂ b i j) =
        if b ⟨(σ₁ * σ₂⁻¹).cycleOf j, by
            rw [Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff, Equiv.Perm.mem_support]
            intro heq; apply hne
            exact σ₁.injective (by simpa using (heq : σ₁ (σ₂⁻¹ j) = j).symm)⟩
        then -1 else 1 := fun hne => by
    have hne1 : σ₁ (σ₁⁻¹ j) ≠ σ₂ (σ₁⁻¹ j) := fun h => hne
      (σ₂.eq_symm_apply.mpr (by simpa using h.symm : σ₂ (σ₁⁻¹ j) = j))
    have hne2 : σ₁ (σ₂⁻¹ j) ≠ σ₂ (σ₂⁻¹ j) := fun h => hne
      (σ₁.symm_apply_eq.mpr (by simpa using h : σ₁ (σ₂⁻¹ j) = j).symm)
    have h1j : j = σ₁ (σ₁⁻¹ j) := (Equiv.apply_symm_apply σ₁ j).symm
    have h2j : j = σ₂ (σ₂⁻¹ j) := (Equiv.apply_symm_apply σ₂ j).symm
    have hmem := cycleOf_mem_cycleFactorsFinset_of_sigma_ne σ₁ σ₂ hne1 (Or.inl h1j)
    exact hatLeftCheck_of_pair _ (σ₁⁻¹ j) (σ₂⁻¹ j) hne
      (b ⟨(σ₁ * σ₂⁻¹).cycleOf j, hmem⟩)
      (hatConfigOfPermPair_apply_of_ne σ₁ σ₂ b hne1 (Or.inl h1j))
      (hatConfigOfPermPair_apply_of_ne σ₁ σ₂ b hne2 (Or.inr h2j))
      (fun i h1 h2 => hatConfigOfPermPair_apply_eq_zero_zero σ₁ σ₂ b
        (fun h => h1 (σ₁.eq_symm_apply.mpr h.symm))
        (fun h => h2 (σ₂.eq_symm_apply.mpr h.symm)))
  split_ifs with hne hb
  · simpa [hb] using haux hne
  · simpa [hb] using haux hne
  · push Not at hne
    exact hatLeftCheck_of_single_one_one _ (σ₁⁻¹ j)
      (hatConfigOfPermPair_apply_eq_one_one σ₁ σ₂ b (Equiv.apply_symm_apply σ₁ j).symm
        (by rw [hne]; exact (Equiv.apply_symm_apply σ₂ j).symm))
      (fun i hi => hatConfigOfPermPair_apply_eq_zero_zero σ₁ σ₂ b
        (fun h => hi (σ₁.eq_symm_apply.mpr h.symm))
        (fun h => hi ((σ₂.eq_symm_apply.mpr h.symm).trans hne.symm)))

/-- Every configuration $h(\sigma_1, \sigma_2, \mathbf{b})$ is valid in
$\mathcal{C}(\widehat{\mathcal{N}}_2)$. -/
theorem hatConfigOfPermPair_isValid {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) :
    IsValidHatConfig (hatConfigOfPermPair σ₁ σ₂ b) := by
  rw [isValidHatConfig_def]
  refine ⟨fun i => ?_, fun j => ?_⟩
  · rw [hatLeftCheck_hatConfigOfPermPair]; split_ifs <;> norm_num
  · rw [hatRightCheck_hatConfigOfPermPair]; split_ifs <;> norm_num

theorem hatConfigOfPermPair_mem_validHatConfigs {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) :
    hatConfigOfPermPair σ₁ σ₂ b ∈ validHatConfigs n :=
  mem_validHatConfigs.mpr (hatConfigOfPermPair_isValid σ₁ σ₂ b)

/-- For fixed $(\sigma_1, \sigma_2)$, the cycle coloring $\mathbf{b} \mapsto h(\sigma_1, \sigma_2,
\mathbf{b})$ is injective. -/
theorem hatConfigOfPermPair_injective_coloring {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    Function.Injective (hatConfigOfPermPair σ₁ σ₂) := by
  classical
  intro b₁ b₂ h; funext ⟨c, hc⟩
  obtain ⟨i, hne, hci⟩ := exists_row_of_mem_cycleFactorsFinset σ₁ σ₂ hc
  have hval := congrFun (congrFun h i) (σ₁ i)
  rw [hatConfigOfPermPair_apply_of_ne σ₁ σ₂ b₁ hne (Or.inl rfl),
      hatConfigOfPermPair_apply_of_ne σ₁ σ₂ b₂ hne (Or.inl rfl)] at hval
  have hsub : (⟨(σ₁ * σ₂⁻¹).cycleOf (σ₁ i),
      cycleOf_mem_cycleFactorsFinset_of_sigma_ne σ₁ σ₂ hne (Or.inl rfl)⟩ :
      (σ₁ * σ₂⁻¹).cycleFactorsFinset) = ⟨c, hc⟩ := Subtype.ext hci
  rw [hsub] at hval
  cases hb1 : b₁ ⟨c, hc⟩ <;> cases hb2 : b₂ ⟨c, hc⟩ <;> simp_all

/-! ### Existence of Matching Permutation Pairs -/

private def degTwoAdj {n : ℕ} (x : Fin n → Fin n → Fin 2 × Fin 2) :
    Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | Sum.inl i, Sum.inr j => x i j = (0, 1) ∨ x i j = (1, 0)
  | Sum.inr j, Sum.inl i => x i j = (0, 1) ∨ x i j = (1, 0)
  | _, _ => False

private lemma degTwoAdj_symm {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    {u v : Fin n ⊕ Fin n} (h : degTwoAdj x u v) : degTwoAdj x v u := by
  rcases u with i | j <;> rcases v with i' | j' <;> exact h

private lemma degTwoAdj_ne {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    {u v : Fin n ⊕ Fin n} (h : degTwoAdj x u v) : u ≠ v := by
  rcases u with i | j <;> rcases v with i' | j'
  · exact False.elim h
  · exact Sum.inl_ne_inr
  · exact Sum.inr_ne_inl
  · exact False.elim h

private lemma existsUnique_other_neighbor {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    (hx : IsValidHatConfig x) {u v : Fin n ⊕ Fin n} (h : degTwoAdj x u v) :
    ∃! w : Fin n ⊕ Fin n, degTwoAdj x v w ∧ w ≠ u := by
  classical
  have htwo : ∀ (f : Fin n → Fin 2 × Fin 2) (k₀ : Fin n),
      IsValidVertexProfile f → (f k₀ = (0, 1) ∨ f k₀ = (1, 0)) →
      ∃! k₁ : Fin n, (f k₁ = (0, 1) ∨ f k₁ = (1, 0)) ∧ k₁ ≠ k₀ := fun f k₀ hprof hk₀ => by
    have hcard2 : (Finset.univ.filter fun k => f k = (0, 1) ∨ f k = (1, 0)).card = 2 := by
      rcases (isValidVertexProfile_iff f).mp hprof with ⟨_, hall⟩ | ⟨hc, hall⟩ | ⟨hc, hall⟩
      · exfalso; rcases hall k₀ with h0 | h0 <;> rcases hk₀ with h1 | h1 <;> simp_all
      · convert hc using 2; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.elim id (fun h10 => by rcases hall k with h' | h' <;> simp_all), Or.inl⟩
      · convert hc using 2; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.elim (fun h01 => by rcases hall k with h' | h' <;> simp_all) id, Or.inr⟩
    obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard2
    have hmem_of : ∀ k, (f k = (0, 1) ∨ f k = (1, 0)) ↔ k = a ∨ k = b := fun k => by
      have : k ∈ Finset.univ.filter (fun k => f k = (0, 1) ∨ f k = (1, 0)) ↔
          k ∈ ({a, b} : Finset (Fin n)) := by rw [hset]
      simpa using this
    rcases (hmem_of k₀).mp hk₀ with rfl | rfl
    · exact ⟨b, ⟨(hmem_of b).mpr (Or.inr rfl), hab.symm⟩,
        fun k ⟨hk, hne⟩ => ((hmem_of k).mp hk).resolve_left hne⟩
    · exact ⟨a, ⟨(hmem_of a).mpr (Or.inl rfl), hab⟩,
        fun k ⟨hk, hne⟩ => ((hmem_of k).mp hk).resolve_right hne⟩
  rcases u with i | j <;> rcases v with i' | j'
  · exact False.elim h
  · obtain ⟨i₁, ⟨hi₁, hne⟩, huniq⟩ := htwo (fun i => x i j') i (hx.right_vertex_cases j') h
    refine ⟨Sum.inl i₁, ⟨hi₁, fun heq => hne (Sum.inl.inj heq)⟩, ?_⟩
    rintro (k | k) ⟨hk, hkne⟩
    · exact congrArg Sum.inl (huniq k ⟨hk, fun heq => hkne (congrArg Sum.inl heq)⟩)
    · exact False.elim hk
  · obtain ⟨j₁, ⟨hj₁, hne⟩, huniq⟩ := htwo (x i') j (hx.left_vertex_cases i') h
    refine ⟨Sum.inr j₁, ⟨hj₁, fun heq => hne (Sum.inr.inj heq)⟩, ?_⟩
    rintro (k | k) ⟨hk, hkne⟩
    · exact False.elim hk
    · exact congrArg Sum.inr (huniq k ⟨hk, fun heq => hkne (congrArg Sum.inr heq)⟩)
  · exact False.elim h

private lemma exists_degTwo_orientation {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    (hx : IsValidHatConfig x) :
    ∃ inOrient : { p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) // degTwoAdj x p.1 p.2 } → Prop,
      (∀ u v (h : degTwoAdj x u v),
        inOrient ⟨(v, u), degTwoAdj_symm h⟩ ↔ ¬ inOrient ⟨(u, v), h⟩) ∧
      (∀ v u₁ u₂ (h1 : degTwoAdj x v u₁) (h2 : degTwoAdj x v u₂),
        u₁ ≠ u₂ → (inOrient ⟨(v, u₂), h2⟩ ↔ ¬ inOrient ⟨(v, u₁), h1⟩)) := by
  classical
  let D := { p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n) // degTwoAdj x p.1 p.2 }
  let rev : D → D := fun e => ⟨(e.1.2, e.1.1), degTwoAdj_symm e.2⟩
  let nextVert : D → Fin n ⊕ Fin n := fun e => (existsUnique_other_neighbor hx e.2).choose
  have hnext_spec : ∀ e : D, degTwoAdj x e.1.2 (nextVert e) ∧ nextVert e ≠ e.1.1 := fun e =>
    (existsUnique_other_neighbor hx e.2).choose_spec.1
  have hnext_uniq : ∀ (e : D) (w : Fin n ⊕ Fin n),
      degTwoAdj x e.1.2 w → w ≠ e.1.1 → w = nextVert e := fun e w hw hne =>
    (existsUnique_other_neighbor hx e.2).choose_spec.2 w ⟨hw, hne⟩
  let stepFun : D → D := fun e => ⟨(e.1.2, nextVert e), (hnext_spec e).1⟩
  have hrev_rev : ∀ e : D, rev (rev e) = e := fun ⟨⟨_, _⟩, _⟩ => rfl
  have hstep_rev_step : ∀ e : D, rev (stepFun (rev (stepFun e))) = e := fun e => by
    have h1 :=
      (hnext_uniq (rev (stepFun e)) e.1.1 (degTwoAdj_symm e.2) (hnext_spec e).2.symm).symm
    exact Subtype.ext (Prod.ext h1 rfl)
  let step : Equiv.Perm D :=
    { toFun := stepFun
      invFun := fun e => rev (stepFun (rev e))
      left_inv := hstep_rev_step
      right_inv := fun e => by simpa [hrev_rev] using congrArg rev (hstep_rev_step (rev e)) }
  have hrev_step : ∀ e : D, rev (step e) = step⁻¹ (rev e) := fun e => by
    change rev (stepFun e) = rev (stepFun (rev (rev e))); rw [hrev_rev]
  have hrev_step_inv : ∀ e : D, rev (step⁻¹ e) = step (rev e) := fun e => by
    change rev (rev (stepFun (rev e))) = stepFun (rev e); rw [hrev_rev]
  have hrev_zpow : ∀ (k : ℤ) (e : D), rev ((step ^ k) e) = (step ^ (-k)) (rev e) := fun k => by
    induction k using Int.induction_on with
    | zero => intro e; simp
    | succ k ih =>
      intro e; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hrev_step, neg_add, zpow_add,
        Equiv.Perm.mul_apply, zpow_neg_one]
    | pred k ih =>
      intro e; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hrev_step_inv, neg_sub,
        sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one]
  have hnot_same_rev : ∀ e : D, ¬ step.SameCycle e (rev e) := fun e ⟨k, hk⟩ => by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · let e' := (step ^ m) e
      have h1 : (step ^ m) e' = rev e := by
        dsimp [e']; rw [← Equiv.Perm.mul_apply, ← zpow_add]; exact hk
      have h2 : e' = rev e' := by
        calc e' = (step ^ (-m)) ((step ^ m) e') := by simp [← Equiv.Perm.mul_apply]
          _ = (step ^ (-m)) (rev e) := by rw [h1]
          _ = rev e' := (hrev_zpow m e).symm
      exact degTwoAdj_ne e'.2 (congrArg (fun d : D => d.1.1) h2)
    · let e' := (step ^ m) e
      have h1 : step e' = rev e' := by
        have hstep_eq : step e' = (step ^ (-m)) ((step ^ (2 * m + 1)) e) := by
          dsimp [e']
          rw [← Equiv.Perm.mul_apply, ← zpow_one_add, ← Equiv.Perm.mul_apply, ← zpow_add]
          congr 2; omega
        rw [hstep_eq, hk, ← hrev_zpow]
      exact (hnext_spec e').2 (congrArg (fun d : D => d.1.2) h1)
  have hsame_rev_iff : ∀ e₁ e₂ : D,
      step.SameCycle (rev e₁) (rev e₂) ↔ step.SameCycle e₁ e₂ := fun e₁ e₂ =>
    ⟨fun ⟨k, hk⟩ => ⟨-k, by
        have := congrArg rev hk; rw [hrev_zpow, hrev_rev, hrev_rev] at this; exact this⟩,
     fun ⟨k, hk⟩ => ⟨-k, by rw [← hrev_zpow, hk]⟩⟩
  let undirRel : D → D → Prop := fun e₁ e₂ => step.SameCycle e₁ e₂ ∨ step.SameCycle e₁ (rev e₂)
  let S : Setoid D := ⟨undirRel,
    ⟨fun e => Or.inl (Equiv.Perm.SameCycle.refl step e),
     fun h => h.elim (fun h => Or.inl h.symm)
       (fun h => Or.inr ((hsame_rev_iff _ _).mp (by simpa [hrev_rev] using h.symm))),
     fun h12 h23 => by
       rcases h12 with h12 | h12 <;> rcases h23 with h23 | h23
       · exact Or.inl (h12.trans h23)
       · exact Or.inr (h12.trans h23)
       · exact Or.inr (h12.trans ((hsame_rev_iff _ _).mpr h23))
       · exact Or.inl (h12.trans (by simpa [hrev_rev] using (hsame_rev_iff _ _).mpr h23))⟩⟩
  let inOrient : D → Prop := fun e => step.SameCycle (Quotient.out (Quotient.mk S e)) e
  have hinOrient_rev : ∀ e : D, inOrient (rev e) ↔ ¬ inOrient e := fun e => by
    have hq : Quotient.mk S (rev e) = Quotient.mk S e :=
      Quotient.sound (Or.inr (Equiv.Perm.SameCycle.refl step (rev e)))
    have hout : undirRel (Quotient.out (Quotient.mk S e)) e :=
      Quotient.exact (Quotient.out_eq (Quotient.mk S e))
    dsimp only [inOrient]; rw [hq]
    exact ⟨fun h1 h2 => hnot_same_rev e (h2.symm.trans h1), fun hnot => hout.resolve_left hnot⟩
  have hinOrient_step : ∀ e : D, inOrient (step e) ↔ inOrient e := fun e => by
    have hq : Quotient.mk S (step e) = Quotient.mk S e :=
      Quotient.sound
        (Or.inl (Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.SameCycle.refl _ _)))
    dsimp only [inOrient]; rw [hq, Equiv.Perm.sameCycle_apply_right]
  refine ⟨inOrient, fun u v h => hinOrient_rev ⟨(u, v), h⟩, fun v u₁ u₂ h1 h2 hne => ?_⟩
  have hstep_eq : step (rev ⟨(v, u₁), h1⟩) = ⟨(v, u₂), h2⟩ :=
    Subtype.ext (Prod.ext rfl (hnext_uniq (rev ⟨(v, u₁), h1⟩) u₂ h2 hne.symm).symm)
  rw [← hstep_eq, hinOrient_step, hinOrient_rev]

/-- Every valid configuration $x \in \mathcal{C}(\widehat{\mathcal{N}}_2)$ admits at least one
compatible permutation pair $(\sigma_1, \sigma_2)$. -/
theorem matchingPermPairs_nonempty_of_isValid {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    (hx : IsValidHatConfig x) : (matchingPermPairs x).Nonempty := by
  classical
  obtain ⟨inOrient, hinOrient_rev, htwo_orient⟩ := exists_degTwo_orientation hx
  have hleft_choice : ∀ (b : Bool) (i : Fin n),
      ∃! j : Fin n,
        x i j = (1, 1) ∨
        ∃ h : degTwoAdj x (Sum.inl i) (Sum.inr j),
          (if b then inOrient ⟨(Sum.inl i, Sum.inr j), h⟩
           else ¬ inOrient ⟨(Sum.inl i, Sum.inr j), h⟩) := fun b i => by
    have hdeg2 : ∀ val : Fin 2 × Fin 2, (val = (0, 1) ∨ val = (1, 0)) →
        (Finset.univ.filter fun j => x i j = val).card = 2 →
        (∀ j, x i j = val ∨ x i j = (0, 0)) →
        ∃! j : Fin n, x i j = (1, 1) ∨ ∃ h : degTwoAdj x (Sum.inl i) (Sum.inr j),
          (if b then inOrient ⟨(Sum.inl i, Sum.inr j), h⟩
           else ¬ inOrient ⟨(Sum.inl i, Sum.inr j), h⟩) := fun val hval hc hall => by
      obtain ⟨j₁, j₂, hne, hset⟩ := Finset.card_eq_two.mp hc
      have hmem : ∀ j, x i j = val ↔ j = j₁ ∨ j = j₂ := fun j => by
        have : j ∈ Finset.univ.filter (fun j => x i j = val) ↔
            j ∈ ({j₁, j₂} : Finset (Fin n)) := by rw [hset]
        simpa using this
      have h1 : degTwoAdj x (Sum.inl i) (Sum.inr j₁) := by
        have hv := (hmem j₁).mpr (Or.inl rfl)
        rcases hval with rfl | rfl <;> [exact Or.inl hv; exact Or.inr hv]
      have h2 : degTwoAdj x (Sum.inl i) (Sum.inr j₂) := by
        have hv := (hmem j₂).mpr (Or.inr rfl)
        rcases hval with rfl | rfl <;> [exact Or.inl hv; exact Or.inr hv]
      have hiff := htwo_orient (Sum.inl i) (Sum.inr j₁) (Sum.inr j₂) h1 h2
        (fun heq => hne (Sum.inr.inj heq))
      have huniq : ∀ j, degTwoAdj x (Sum.inl i) (Sum.inr j) → j = j₁ ∨ j = j₂ := fun j hj =>
        (hmem j).mp ((hall j).resolve_right fun h0 => by rcases hj with h' | h' <;> simp [h0] at h')
      have hno11 : ∀ j, x i j ≠ (1, 1) := fun j h11 => by
        rcases hall j with h | h <;> rcases hval with rfl | rfl <;> simp_all
      by_cases hor : (if b then inOrient ⟨(Sum.inl i, Sum.inr j₁), h1⟩
          else ¬ inOrient ⟨(Sum.inl i, Sum.inr j₁), h1⟩)
      · refine ⟨j₁, Or.inr ⟨h1, hor⟩, fun j hj => ?_⟩
        rcases hj with h11 | ⟨hadj, hcond⟩
        · exact absurd h11 (hno11 j)
        · rcases huniq j hadj with rfl | rfl
          · rfl
          · exfalso
            cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hor hcond <;> tauto
      · refine ⟨j₂, Or.inr ⟨h2, by
            cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hor ⊢ <;> tauto⟩,
          fun j hj => ?_⟩
        rcases hj with h11 | ⟨hadj, hcond⟩
        · exact absurd h11 (hno11 j)
        · rcases huniq j hadj with rfl | rfl
          · exact absurd hcond hor
          · rfl
    rcases (isValidVertexProfile_iff (x i)).mp (hx.left_vertex_cases i) with
        ⟨hc, hall⟩ | ⟨hc, hall⟩ | ⟨hc, hall⟩
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hc
      have hmem11 : ∀ j, x i j = (1, 1) ↔ j = j₀ := fun j => by
        have : j ∈ Finset.univ.filter (fun j => x i j = (1, 1)) ↔
            j ∈ ({j₀} : Finset (Fin n)) := by rw [hj₀]
        simpa using this
      refine ⟨j₀, Or.inl ((hmem11 j₀).mpr rfl), fun j hj => ?_⟩
      rcases hj with h11 | ⟨hadj, _⟩
      · exact (hmem11 j).mp h11
      · exfalso; rcases hall j with h | h <;> rcases hadj with h' | h' <;> simp_all
    · exact hdeg2 (0, 1) (Or.inl rfl) hc hall
    · exact hdeg2 (1, 0) (Or.inr rfl) hc hall
  let mkPerm : Bool → Equiv.Perm (Fin n) := fun b =>
    let f : Fin n → Fin n := fun i => (hleft_choice b i).choose
    have hf_spec : ∀ i, x i (f i) = (1, 1) ∨
        ∃ h : degTwoAdj x (Sum.inl i) (Sum.inr (f i)),
          (if b then inOrient ⟨(Sum.inl i, Sum.inr (f i)), h⟩
           else ¬ inOrient ⟨(Sum.inl i, Sum.inr (f i)), h⟩) :=
      fun i => (hleft_choice b i).choose_spec.1
    have hf_inj : Function.Injective f := fun i₁ i₂ heq => by
      by_contra hne
      have h1 := hf_spec i₁; rw [heq] at h1; have h2 := hf_spec i₂
      have hdeg2_contra : (∀ i, x i (f i₂) ≠ (1, 1)) → False := fun hno11 => by
        obtain ⟨ha1, hc1⟩ := h1.elim (fun h => absurd h (hno11 i₁)) id
        obtain ⟨ha2, hc2⟩ := h2.elim (fun h => absurd h (hno11 i₂)) id
        have hiff := htwo_orient (Sum.inr (f i₂)) (Sum.inl i₁) (Sum.inl i₂)
          (degTwoAdj_symm ha1) (degTwoAdj_symm ha2) (fun h => hne (Sum.inl.inj h))
        have hr1 := hinOrient_rev (Sum.inl i₁) (Sum.inr (f i₂)) ha1
        have hr2 := hinOrient_rev (Sum.inl i₂) (Sum.inr (f i₂)) ha2
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hc1 hc2 <;> tauto
      rcases (isValidVertexProfile_iff (fun i => x i (f i₂))).mp
          (hx.right_vertex_cases (f i₂)) with ⟨hc, hall⟩ | ⟨_, hall⟩ | ⟨_, hall⟩
      · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hc
        have hmem11 : ∀ i, x i (f i₂) = (1, 1) ↔ i = i₀ := fun i => by
          have : i ∈ Finset.univ.filter (fun i => x i (f i₂) = (1, 1)) ↔
              i ∈ ({i₀} : Finset (Fin n)) := by rw [hi₀]
          simpa using this
        have h1' : x i₁ (f i₂) = (1, 1) := h1.elim id (fun ⟨hadj, _⟩ => by
          rcases hall i₁ with h | h
          · exact h
          · exfalso; rcases hadj with h' | h' <;> simp [h] at h')
        have h2' : x i₂ (f i₂) = (1, 1) := h2.elim id (fun ⟨hadj, _⟩ => by
          rcases hall i₂ with h | h
          · exact h
          · exfalso; rcases hadj with h' | h' <;> simp [h] at h')
        exact hne (((hmem11 i₁).mp h1').trans ((hmem11 i₂).mp h2').symm)
      · exact hdeg2_contra fun i h11 => by rcases hall i with h | h <;> simp_all
      · exact hdeg2_contra fun i h11 => by rcases hall i with h | h <;> simp_all
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨(mkPerm true, mkPerm false), mem_matchingPermPairs.mpr ?_⟩
  rw [matchesPermPair_def]; intro i j
  have hs1 := (hleft_choice true i).choose_spec.1; have hu1 := (hleft_choice true i).choose_spec.2
  have hs2 := (hleft_choice false i).choose_spec.1; have hu2 := (hleft_choice false i).choose_spec.2
  change (x i j = (1, 1) ↔ j = (hleft_choice true i).choose ∧ j = (hleft_choice false i).choose) ∧
    (x i j ≠ (0, 0) ↔ j = (hleft_choice true i).choose ∨ j = (hleft_choice false i).choose)
  refine ⟨⟨fun h11 => ⟨hu1 j (Or.inl h11), hu2 j (Or.inl h11)⟩, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩; rw [h1] at h2 ⊢
    rcases hs1 with h11 | ⟨ha1, ho1⟩
    · exact h11
    · rw [← h2] at hs2
      rcases hs2 with h11 | ⟨ha2, ho2⟩
      · exact h11
      · exfalso; simp only [↓reduceIte, Bool.false_eq_true] at ho1 ho2; exact ho2 ho1
  · intro hne
    have hcases : x i j = (1, 1) ∨ degTwoAdj x (Sum.inl i) (Sum.inr j) := by
      rcases (isValidVertexProfile_iff (x i)).mp (hx.left_vertex_cases i) with
          ⟨_, hall⟩ | ⟨_, hall⟩ | ⟨_, hall⟩
      · exact Or.inl ((hall j).resolve_right hne)
      · exact Or.inr (Or.inl ((hall j).resolve_right hne))
      · exact Or.inr (Or.inr ((hall j).resolve_right hne))
    rcases hcases with h11 | hadj
    · exact Or.inl (hu1 j (Or.inl h11))
    · by_cases ho : inOrient ⟨(Sum.inl i, Sum.inr j), hadj⟩
      · exact Or.inl (hu1 j (Or.inr ⟨hadj, by simpa using ho⟩))
      · exact Or.inr (hu2 j (Or.inr ⟨hadj, by simpa using ho⟩))
  · rintro (rfl | rfl)
    · rcases hs1 with h11 | ⟨hadj, _⟩
      · simp [h11]
      · rcases hadj with h | h <;> simp [h]
    · rcases hs2 with h11 | ⟨hadj, _⟩
      · simp [h11]
      · rcases hadj with h | h <;> simp [h]

/-! ### Cycle Structure and Exact Fiber Cardinality -/

private noncomputable def flipPermPairRaw {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (s : Equiv.Perm (Fin n) → Bool) : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) := by
  classical
  let f : Bool → Fin n → Fin n := fun side i =>
    if xor side (s ((σ₁ * σ₂⁻¹).cycleOf (σ₁ i))) then σ₂ i else σ₁ i
  have hf_inj : ∀ side, Function.Injective (f side) := fun side i₁ i₂ heq => by
    by_contra hne_i
    have hcase : ∀ i, f side i = σ₁ i ∨ f side i = σ₂ i := fun i => by
      dsimp only [f]; split_ifs <;> simp
    rcases hcase i₁ with h1 | h1 <;> rcases hcase i₂ with h2 | h2
    · exact hne_i (σ₁.injective (h1.symm.trans (heq.trans h2)))
    · have hji : σ₁ i₁ = σ₂ i₂ := h1.symm.trans (heq.trans h2)
      have hne1 : σ₁ i₁ ≠ σ₂ i₁ := fun h => hne_i (σ₂.injective (h.symm.trans hji))
      have hne2 : σ₁ i₂ ≠ σ₂ i₂ := fun h => hne_i (σ₁.injective (hji.trans h.symm))
      have hce : (σ₁ * σ₂⁻¹).cycleOf (σ₁ i₁) = (σ₁ * σ₂⁻¹).cycleOf (σ₁ i₂) := by
        rw [hji, ← cycleOf_apply_sigma_eq σ₁ σ₂ i₂]
      dsimp only [f] at h1 h2; rw [hce] at h1
      cases hx : xor side (s ((σ₁ * σ₂⁻¹).cycleOf (σ₁ i₂))) <;> simp_all
    · have hji : σ₂ i₁ = σ₁ i₂ := h1.symm.trans (heq.trans h2)
      have hne1 : σ₁ i₁ ≠ σ₂ i₁ := fun h => hne_i (σ₁.injective (h.trans hji))
      have hne2 : σ₁ i₂ ≠ σ₂ i₂ := fun h => hne_i (σ₂.injective (hji.trans h))
      have hce : (σ₁ * σ₂⁻¹).cycleOf (σ₁ i₁) = (σ₁ * σ₂⁻¹).cycleOf (σ₁ i₂) := by
        rw [cycleOf_apply_sigma_eq σ₁ σ₂ i₁, hji]
      dsimp only [f] at h1 h2; rw [hce] at h1
      cases hx : xor side (s ((σ₁ * σ₂⁻¹).cycleOf (σ₁ i₂))) <;> simp_all
    · exact hne_i (σ₂.injective (h1.symm.trans (heq.trans h2)))
  exact (Equiv.ofBijective (f false) (Finite.injective_iff_bijective.mp (hf_inj false)),
         Equiv.ofBijective (f true) (Finite.injective_iff_bijective.mp (hf_inj true)))

private lemma flipPermPairRaw_apply {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (s : Equiv.Perm (Fin n) → Bool) (i : Fin n) :
    (flipPermPairRaw σ₁ σ₂ s).1 i = (if s ((σ₁ * σ₂⁻¹).cycleOf (σ₁ i)) then σ₂ i else σ₁ i) ∧
    (flipPermPairRaw σ₁ σ₂ s).2 i = (if s ((σ₁ * σ₂⁻¹).cycleOf (σ₁ i)) then σ₁ i else σ₂ i) := by
  classical
  exact ⟨by change (if xor false _ then σ₂ i else σ₁ i) = _; cases s _ <;> rfl,
         by change (if xor true _ then σ₂ i else σ₁ i) = _; cases s _ <;> rfl⟩

private lemma flipPermPairRaw_matches {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hm : MatchesPermPair x σ₁ σ₂)
    (s : Equiv.Perm (Fin n) → Bool) :
    MatchesPermPair x (flipPermPairRaw σ₁ σ₂ s).1 (flipPermPairRaw σ₁ σ₂ s).2 := by
  rw [matchesPermPair_def] at hm ⊢; intro i j
  obtain ⟨h1, h2⟩ := flipPermPairRaw_apply σ₁ σ₂ s i; rw [h1, h2]
  cases s ((σ₁ * σ₂⁻¹).cycleOf (σ₁ i))
  · simpa using hm i j
  · simp only [↓reduceIte]; exact ⟨(hm i j).1.trans and_comm, (hm i j).2.trans or_comm⟩

private lemma flipPermPairRaw_surjective {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hm : MatchesPermPair x σ₁ σ₂)
    {τ₁ τ₂ : Equiv.Perm (Fin n)} (hm' : MatchesPermPair x τ₁ τ₂) :
    ∃ s : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
      flipPermPairRaw σ₁ σ₂
        (fun c => if h : c ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset then s ⟨c, h⟩ else false) =
        (τ₁, τ₂) := by
  classical
  have hset_eq : ∀ i j, (j = τ₁ i ∨ j = τ₂ i) ↔ (j = σ₁ i ∨ j = σ₂ i) := fun i j =>
    ((matchesPermPair_def x τ₁ τ₂).mp hm' i j).2.symm.trans
      (((matchesPermPair_def x σ₁ σ₂).mp hm i j).2)
  have hdiag_eq : ∀ i j, (j = τ₁ i ∧ j = τ₂ i) ↔ (j = σ₁ i ∧ j = σ₂ i) := fun i j =>
    ((matchesPermPair_def x τ₁ τ₂).mp hm' i j).1.symm.trans
      (((matchesPermPair_def x σ₁ σ₂).mp hm i j).1)
  have hpair_cases : ∀ i, σ₁ i ≠ σ₂ i →
      (τ₁ i = σ₁ i ∧ τ₂ i = σ₂ i) ∨ (τ₁ i = σ₂ i ∧ τ₂ i = σ₁ i) := fun i hne => by
    have h1 : τ₁ i = σ₁ i ∨ τ₁ i = σ₂ i := (hset_eq i (τ₁ i)).mp (Or.inl rfl)
    have h2 : τ₂ i = σ₁ i ∨ τ₂ i = σ₂ i := (hset_eq i (τ₂ i)).mp (Or.inr rfl)
    have hτne : τ₁ i ≠ τ₂ i := fun heq =>
      hne (by have := (hdiag_eq i (τ₁ i)).mp ⟨rfl, heq⟩; exact this.1.symm.trans this.2)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hτne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hτne
  have hconst_step : ∀ j ∈ (σ₁ * σ₂⁻¹).support,
      (τ₁ (σ₁⁻¹ ((σ₁ * σ₂⁻¹) j)) = σ₂ (σ₁⁻¹ ((σ₁ * σ₂⁻¹) j)) ↔
       τ₁ (σ₁⁻¹ j) = σ₂ (σ₁⁻¹ j)) := fun j hj => by
    let i := σ₁⁻¹ j; let i' := σ₂⁻¹ j
    have hnext : σ₁⁻¹ ((σ₁ * σ₂⁻¹) j) = i' := by
      change σ₁⁻¹ (σ₁ (σ₂⁻¹ j)) = σ₂⁻¹ j; simp
    rw [hnext]
    have hne : σ₁ i ≠ σ₂ i := sigma_ne_of_inv_mem_support σ₁ σ₂ hj
    have hi'_ne : i' ≠ i := fun h => hne (by
      have : σ₂ i = j := by rw [← h]; simp [i']
      simpa [i] using this.symm)
    have hne' : σ₁ i' ≠ σ₂ i' := fun h => Equiv.Perm.mem_support.mp hj (by simpa [i'] using h)
    rcases hpair_cases i hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hpair_cases i' hne' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact ⟨fun h => absurd (h1'.symm.trans h) hne', fun h => absurd (h1.symm.trans h) hne⟩
    · exfalso; exact hi'_ne (τ₁.injective (by rw [h1', h1]; simp [i, i']))
    · exfalso; exact hi'_ne (τ₂.injective (by rw [h2', h2]; simp [i, i']))
    · exact ⟨fun _ => h1, fun _ => h1'⟩
  let s : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool := fun ⟨c, hc⟩ =>
    let j₀ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.choose
    decide (τ₁ (σ₁⁻¹ j₀) = σ₂ (σ₁⁻¹ j₀))
  let sRaw : Equiv.Perm (Fin n) → Bool :=
    fun c => if h : c ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset then s ⟨c, h⟩ else false
  have hs_eval : ∀ (i : Fin n) (hne : σ₁ i ≠ σ₂ i),
      sRaw ((σ₁ * σ₂⁻¹).cycleOf (σ₁ i)) = decide (τ₁ i = σ₂ i) := fun i hne => by
    have hc := cycleOf_mem_cycleFactorsFinset_of_sigma_ne σ₁ σ₂ hne (Or.inl rfl)
    simp only [sRaw, hc, ↓reduceDIte, s]
    let j₀ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.choose
    have hj0_c : j₀ ∈ ((σ₁ * σ₂⁻¹).cycleOf (σ₁ i)).support :=
      Equiv.Perm.mem_support.mpr (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.choose_spec.1
    have hsi_c : σ₁ i ∈ ((σ₁ * σ₂⁻¹).cycleOf (σ₁ i)).support :=
      (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc (σ₁ i)).mp rfl
    have hj0_supp : j₀ ∈ (σ₁ * σ₂⁻¹).support := by
      have hceq := (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc j₀).mpr hj0_c
      exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (hceq ▸ hc)
    have hiff := perm_prop_const_on_sameCycle (σ₁ * σ₂⁻¹)
      (fun j => τ₁ (σ₁⁻¹ j) = σ₂ (σ₁⁻¹ j)) hconst_step
      (sameCycle_of_mem_cycleFactor_support hc hj0_c hsi_c) hj0_supp
    have hi_inv : σ₁⁻¹ (σ₁ i) = i := Equiv.symm_apply_apply σ₁ i
    rw [hi_inv] at hiff; exact decide_eq_decide.mpr hiff
  refine ⟨s, Prod.ext (Equiv.ext fun i => ?_) (Equiv.ext fun i => ?_)⟩
  · rw [(flipPermPairRaw_apply σ₁ σ₂ sRaw i).1]
    by_cases hne : σ₁ i ≠ σ₂ i
    · rw [hs_eval i hne]
      rcases hpair_cases i hne with ⟨h1, _⟩ | ⟨h1, _⟩
      · have hnot : ¬ (τ₁ i = σ₂ i) := fun h => hne (h1.symm.trans h)
        rw [decide_eq_false hnot]; exact h1.symm
      · rw [decide_eq_true h1]; exact h1.symm
    · push Not at hne; have hd := (hdiag_eq i (σ₁ i)).mpr ⟨rfl, hne⟩
      split_ifs <;> [exact hne.symm.trans hd.1; exact hd.1]
  · rw [(flipPermPairRaw_apply σ₁ σ₂ sRaw i).2]
    by_cases hne : σ₁ i ≠ σ₂ i
    · rw [hs_eval i hne]
      rcases hpair_cases i hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hnot : ¬ (τ₁ i = σ₂ i) := fun h => hne (h1.symm.trans h)
        rw [decide_eq_false hnot]; exact h2.symm
      · rw [decide_eq_true h1]; exact h2.symm
    · push Not at hne; have hd := (hdiag_eq i (σ₁ i)).mpr ⟨rfl, hne⟩
      split_ifs <;> [exact hd.2; exact hne.symm.trans hd.2]

private lemma flipPermPairRaw_injective {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    Function.Injective (fun s : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool =>
      flipPermPairRaw σ₁ σ₂
        (fun c => if h : c ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset then s ⟨c, h⟩ else false)) := by
  classical
  intro s₁ s₂ h; funext ⟨c, hc⟩
  obtain ⟨i, hne, hci⟩ := exists_row_of_mem_cycleFactorsFinset σ₁ σ₂ hc
  have heq1 := congrArg (fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) => p.1 i) h
  rw [(flipPermPairRaw_apply σ₁ σ₂ _ i).1, (flipPermPairRaw_apply σ₁ σ₂ _ i).1, hci] at heq1
  simp only [hc, ↓reduceDIte] at heq1
  cases hs1 : s₁ ⟨c, hc⟩ <;> cases hs2 : s₂ ⟨c, hc⟩ <;> simp_all

private lemma flipPermPairRaw_cycleFactorsFinset_eq {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n))
    (s : Equiv.Perm (Fin n) → Bool) :
    ((flipPermPairRaw σ₁ σ₂ s).1 * (flipPermPairRaw σ₁ σ₂ s).2⁻¹).cycleFactorsFinset =
      (σ₁ * σ₂⁻¹).cycleFactorsFinset.image (fun c => if s c then c⁻¹ else c) := by
  classical
  let τ₁ := (flipPermPairRaw σ₁ σ₂ s).1; let τ₂ := (flipPermPairRaw σ₁ σ₂ s).2
  let f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) := fun c => if s c then c⁻¹ else c
  have hf_cyc : ∀ c ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset, (f c).IsCycle := fun c hc => by
    have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    dsimp only [f]; split_ifs <;> [exact hcyc.inv; exact hcyc]
  have hf_supp : ∀ c, (f c).support = c.support := fun c => by
    dsimp only [f]; split_ifs <;> [exact Equiv.Perm.support_inv c; rfl]
  have hf_apply : ∀ c ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset, ∀ j ∈ c.support,
      (τ₁ * τ₂⁻¹) j = f c j := fun c hc j hj => by
    have hceq : c = (σ₁ * σ₂⁻¹).cycleOf j :=
      (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc j).mpr hj
    have hfc_eq : c j = (σ₁ * σ₂⁻¹) j := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 j hj
    have hfc_inv : c⁻¹ j = (σ₁ * σ₂⁻¹)⁻¹ j := by
      have hj' : (σ₁ * σ₂⁻¹)⁻¹ j ∈ c.support := by
        simpa using (Equiv.Perm.zpow_apply_mem_support_of_mem_cycleFactorsFinset_iff
          (g := σ₁ * σ₂⁻¹) (x := j) (m := -1) (c := ⟨c, hc⟩)).mpr hj
      have hstep : c ((σ₁ * σ₂⁻¹)⁻¹ j) = j := by
        simpa using (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 _ hj'
      exact (c.eq_symm_apply.mpr hstep).symm
    dsimp only [f]
    cases hsc : s c
    · simp only [Bool.false_eq_true, ↓reduceIte, hfc_eq]
      let i := σ₂⁻¹ j
      have hci : (σ₁ * σ₂⁻¹).cycleOf (σ₁ i) = c := by
        rw [cycleOf_apply_sigma_eq σ₁ σ₂ i]; simpa [i] using hceq.symm
      have hτ2 : τ₂ i = j := by rw [(flipPermPairRaw_apply σ₁ σ₂ s i).2, hci, hsc]; simp [i]
      have hτ1 : τ₁ i = σ₁ i := by rw [(flipPermPairRaw_apply σ₁ σ₂ s i).1, hci, hsc]; simp
      have hτ2inv : τ₂⁻¹ j = i := τ₂.symm_apply_eq.mpr hτ2.symm
      change τ₁ (τ₂⁻¹ j) = σ₁ (σ₂⁻¹ j); rw [hτ2inv, hτ1]
    · simp only [↓reduceIte, hfc_inv]
      let i := σ₁⁻¹ j
      have hci : (σ₁ * σ₂⁻¹).cycleOf (σ₁ i) = c := by simpa [i] using hceq.symm
      have hτ2 : τ₂ i = j := by rw [(flipPermPairRaw_apply σ₁ σ₂ s i).2, hci, hsc]; simp [i]
      have hτ1 : τ₁ i = σ₂ i := by rw [(flipPermPairRaw_apply σ₁ σ₂ s i).1, hci, hsc]; simp
      have hτ2inv : τ₂⁻¹ j = i := τ₂.symm_apply_eq.mpr hτ2.symm
      change τ₁ (τ₂⁻¹ j) = (σ₁ * σ₂⁻¹)⁻¹ j; rw [hτ2inv, hτ1]; simp [i]
  ext p; rw [Equiv.Perm.mem_cycleFactorsFinset_iff, Finset.mem_image]
  constructor
  · rintro ⟨hp_cyc, hp_eq⟩; obtain ⟨j, hj⟩ := hp_cyc
    have hjp : j ∈ p.support := Equiv.Perm.mem_support.mpr hj.1
    have hjτ : (τ₁ * τ₂⁻¹) j ≠ j := by rw [← hp_eq j hjp]; exact hj.1
    have hjsupp : j ∈ (σ₁ * σ₂⁻¹).support := by
      by_contra hnot; rw [Equiv.Perm.notMem_support] at hnot
      let i := σ₁⁻¹ j
      have h12 : σ₁ i = σ₂ i := by
        have hi : σ₂⁻¹ j = i := σ₁.injective (by simpa [i] using (hnot : σ₁ (σ₂⁻¹ j) = j))
        have : σ₂ i = j := by rw [← hi]; simp
        simpa [i] using this.symm
      have hτ1 : τ₁ i = j := by
        rw [(flipPermPairRaw_apply σ₁ σ₂ s i).1]
        split_ifs <;> [rw [← h12]; skip] <;> simp [i]
      have hτ2 : τ₂ i = j := by
        rw [(flipPermPairRaw_apply σ₁ σ₂ s i).2]
        split_ifs <;> [skip; rw [← h12]] <;> simp [i]
      have hτ2inv : τ₂⁻¹ j = i := τ₂.symm_apply_eq.mpr hτ2.symm
      exact hjτ (show τ₁ (τ₂⁻¹ j) = j by rw [hτ2inv, hτ1])
    let c := (σ₁ * σ₂⁻¹).cycleOf j
    have hc : c ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset :=
      Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hjsupp
    have hjc : j ∈ c.support :=
      (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc j).mp rfl
    refine ⟨c, hc, ?_⟩
    have hfc_mem : f c ∈ (τ₁ * τ₂⁻¹).cycleFactorsFinset :=
      Equiv.Perm.mem_cycleFactorsFinset_iff.mpr
        ⟨hf_cyc c hc, fun a ha => (hf_apply c hc a (hf_supp c ▸ ha)).symm⟩
    have hp_mem : p ∈ (τ₁ * τ₂⁻¹).cycleFactorsFinset :=
      Equiv.Perm.mem_cycleFactorsFinset_iff.mpr ⟨⟨j, hj⟩, hp_eq⟩
    exact ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hfc_mem j).mpr
      (by rw [hf_supp c]; exact hjc)).trans
      ((Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hp_mem j).mpr hjp).symm
  · rintro ⟨c, hc, rfl⟩
    exact ⟨hf_cyc c hc, fun a ha => (hf_apply c hc a (hf_supp c ▸ ha)).symm⟩

/-- Number of nontrivial cycles of a valid configuration
$x \in \mathcal{C}(\widehat{\mathcal{N}}_2)$, defined canonically from any compatible permutation
pair (and `0` outside valid configurations). -/
noncomputable def numCyclesOfValidConfig {n : ℕ}
    (x : Fin n → Fin n → Fin 2 × Fin 2) : ℕ := by
  classical
  exact if h : (matchingPermPairs x).Nonempty then
    nontrivialCycleCount (h.choose.1 * h.choose.2⁻¹)
  else 0

/-- Every permutation pair matching a valid configuration `x` has the same cycle counts $c_k$
for all $k$, and in particular the same `nontrivialCycleCount`. -/
theorem cycleCount_eq_of_matchesPermPair {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    {σ₁ σ₂ τ₁ τ₂ : Equiv.Perm (Fin n)} (hm : MatchesPermPair x σ₁ σ₂)
    (hm' : MatchesPermPair x τ₁ τ₂) (k : ℕ) :
    cycleCount k (τ₁ * τ₂⁻¹) = cycleCount k (σ₁ * σ₂⁻¹) := by
  classical
  obtain ⟨s, hs⟩ := flipPermPairRaw_surjective hm hm'
  let sRaw : Equiv.Perm (Fin n) → Bool :=
    fun c => if h : c ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset then s ⟨c, h⟩ else false
  rw [show τ₁ = (flipPermPairRaw σ₁ σ₂ sRaw).1 from (congrArg Prod.fst hs).symm,
      show τ₂ = (flipPermPairRaw σ₁ σ₂ sRaw).2 from (congrArg Prod.snd hs).symm]
  have hcf := flipPermPairRaw_cycleFactorsFinset_eq σ₁ σ₂ sRaw
  have hdisj_inj : Set.InjOn (fun c => if sRaw c then c⁻¹ else c)
      (σ₁ * σ₂⁻¹).cycleFactorsFinset := fun c₁ hc₁ c₂ hc₂ heq => by
    by_contra hne
    have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint (σ₁ * σ₂⁻¹) hc₁ hc₂ hne
    have hsupp_eq : c₁.support = c₂.support := by
      have := congrArg Equiv.Perm.support heq; dsimp only at this
      split_ifs at this <;> simpa [Equiv.Perm.support_inv] using this
    obtain ⟨j, hj⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc₁).1
    have hj1 : j ∈ c₁.support := Equiv.Perm.mem_support.mpr hj.1
    rcases hdisj j with h | h
    · exact Equiv.Perm.mem_support.mp hj1 h
    · exact Equiv.Perm.mem_support.mp (hsupp_eq ▸ hj1) h
  have hct : ((flipPermPairRaw σ₁ σ₂ sRaw).1 * (flipPermPairRaw σ₁ σ₂ sRaw).2⁻¹).cycleType =
      (σ₁ * σ₂⁻¹).cycleType := by
    rw [Equiv.Perm.cycleType_def, Equiv.Perm.cycleType_def, hcf,
      Finset.image_val_of_injOn hdisj_inj, Multiset.map_map]
    congr 1; funext c; dsimp only [Function.comp_apply]
    split_ifs <;> simp [Equiv.Perm.support_inv]
  by_cases hk : k = 1
  · subst hk
    have hsupp_card : ((flipPermPairRaw σ₁ σ₂ sRaw).1 *
        (flipPermPairRaw σ₁ σ₂ sRaw).2⁻¹).support.card = (σ₁ * σ₂⁻¹).support.card := by
      rw [← Equiv.Perm.sum_cycleType, ← Equiv.Perm.sum_cycleType, hct]
    have hfix : ∀ π : Equiv.Perm (Fin n), cycleCount 1 π = n - π.support.card := fun π => by
      rw [cycleCount_one]
      have hcompl : (Finset.univ.filter fun i : Fin n => π i = i) = π.supportᶜ := by
        ext i; simp [Equiv.Perm.mem_support]
      rw [hcompl, Finset.card_compl, Fintype.card_fin]
    rw [hfix, hfix, hsupp_card]
  · rw [cycleCount_of_ne_one hk, cycleCount_of_ne_one hk, hct]

/-- Every permutation pair matching a valid configuration `x` has the same
`nontrivialCycleCount`, equal to `numCyclesOfValidConfig x`. -/
theorem nontrivialCycleCount_eq_numCyclesOfValidConfig {n : ℕ}
    {x : Fin n → Fin n → Fin 2 × Fin 2} (hx : IsValidHatConfig x)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hm : MatchesPermPair x σ₁ σ₂) :
    nontrivialCycleCount (σ₁ * σ₂⁻¹) = numCyclesOfValidConfig x := by
  classical
  have hne := matchingPermPairs_nonempty_of_isValid hx
  simp only [numCyclesOfValidConfig, hne, ↓reduceDIte]
  have hm0 : MatchesPermPair x hne.choose.1 hne.choose.2 :=
    mem_matchingPermPairs.mp hne.choose_spec
  rw [nontrivialCycleCount_eq_sum_cycleCount, nontrivialCycleCount_eq_sum_cycleCount]
  exact Finset.sum_congr rfl fun k _ => cycleCount_eq_of_matchesPermPair hm0 hm k

/-- Every valid configuration `x` matches exactly $2^{c(x)}$ permutation pairs. -/
theorem card_matchingPermPairs {n : ℕ} {x : Fin n → Fin n → Fin 2 × Fin 2}
    (hx : IsValidHatConfig x) : (matchingPermPairs x).card = 2 ^ numCyclesOfValidConfig x := by
  classical
  have hne := matchingPermPairs_nonempty_of_isValid hx
  let σ₁ := hne.choose.1; let σ₂ := hne.choose.2
  have hm0 : MatchesPermPair x σ₁ σ₂ := mem_matchingPermPairs.mp hne.choose_spec
  have hbij : (matchingPermPairs x).card =
      Fintype.card ((σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) := by
    symm
    refine Finset.card_bij
      (fun (s : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) _ =>
        flipPermPairRaw σ₁ σ₂
          (fun c => if h : c ∈ (σ₁ * σ₂⁻¹).cycleFactorsFinset then s ⟨c, h⟩ else false))
      (fun s _ => mem_matchingPermPairs.mpr (flipPermPairRaw_matches hm0 _))
      (fun _ _ _ _ h => flipPermPairRaw_injective σ₁ σ₂ h) ?_
    rintro ⟨τ₁, τ₂⟩ hmem
    obtain ⟨s, hs⟩ := flipPermPairRaw_surjective hm0 (mem_matchingPermPairs.mp hmem)
    exact ⟨s, Finset.mem_univ _, hs⟩
  rw [hbij, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    ← nontrivialCycleCount_eq_card_cycleFactorsFinset,
    nontrivialCycleCount_eq_numCyclesOfValidConfig hx hm0]

/-- Given a valid configuration `x` and a matching permutation pair $(\sigma_1, \sigma_2)$, there
is a unique cycle coloring $\mathbf{b}$ such that $h(\sigma_1, \sigma_2, \mathbf{b}) = x$. -/
theorem existsUnique_coloring_of_matchesPermPair {n : ℕ}
    {x : Fin n → Fin n → Fin 2 × Fin 2} (hx : IsValidHatConfig x)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (hm : MatchesPermPair x σ₁ σ₂) :
    ∃! b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool, hatConfigOfPermPair σ₁ σ₂ b = x := by
  classical
  have hcolor_row : ∀ i, σ₁ i ≠ σ₂ i → (x i (σ₂ i) = (1, 0) ↔ x i (σ₁ i) = (1, 0)) :=
    fun i hne => by
    have h1 : x i (σ₁ i) ≠ (0, 0) :=
      ((matchesPermPair_def x σ₁ σ₂).mp hm i (σ₁ i)).2.mpr (Or.inl rfl)
    have h2 : x i (σ₂ i) ≠ (0, 0) :=
      ((matchesPermPair_def x σ₁ σ₂).mp hm i (σ₂ i)).2.mpr (Or.inr rfl)
    have hno11 : x i (σ₁ i) ≠ (1, 1) := fun h => by
      have := ((matchesPermPair_def x σ₁ σ₂).mp hm i (σ₁ i)).1.mp h
      exact hne (this.1.symm.trans this.2)
    rcases (isValidVertexProfile_iff (x i)).mp (hx.left_vertex_cases i) with
        ⟨_, hall⟩ | ⟨_, hall⟩ | ⟨_, hall⟩
    · exfalso; rcases hall (σ₁ i) with h | h <;> contradiction
    · simp [(hall (σ₁ i)).resolve_right h1, (hall (σ₂ i)).resolve_right h2]
    · simp [(hall (σ₁ i)).resolve_right h1, (hall (σ₂ i)).resolve_right h2]
  have hcolor_step : ∀ j ∈ (σ₁ * σ₂⁻¹).support,
      (x (σ₁⁻¹ ((σ₁ * σ₂⁻¹) j)) ((σ₁ * σ₂⁻¹) j) = (1, 0) ↔ x (σ₁⁻¹ j) j = (1, 0)) :=
    fun j hj => by
    let i := σ₁⁻¹ j; let i' := σ₂⁻¹ j
    have hne : σ₁ i ≠ σ₂ i := sigma_ne_of_inv_mem_support σ₁ σ₂ hj
    have hne' : σ₁ i' ≠ σ₂ i' := fun h => Equiv.Perm.mem_support.mp hj (by simpa [i'] using h)
    have hcol : x i' j = (1, 0) ↔ x i j = (1, 0) := by
      have hi1 : x i j ≠ (0, 0) :=
        ((matchesPermPair_def x σ₁ σ₂).mp hm i j).2.mpr (Or.inl (by simp [i]))
      have hi2 : x i' j ≠ (0, 0) :=
        ((matchesPermPair_def x σ₁ σ₂).mp hm i' j).2.mpr (Or.inr (by simp [i']))
      have hno11 : x i j ≠ (1, 1) := fun h => by
        have := ((matchesPermPair_def x σ₁ σ₂).mp hm i j).1.mp h
        exact hne (this.1.symm.trans this.2)
      rcases (isValidVertexProfile_iff (fun k => x k j)).mp (hx.right_vertex_cases j) with
          ⟨_, hall⟩ | ⟨_, hall⟩ | ⟨_, hall⟩
      · exfalso; rcases hall i with h | h <;> contradiction
      · simp [(hall i).resolve_right hi1, (hall i').resolve_right hi2]
      · simp [(hall i).resolve_right hi1, (hall i').resolve_right hi2]
    have hnext_val : (σ₁ * σ₂⁻¹) j = σ₁ i' := rfl
    have hnext_inv : σ₁⁻¹ ((σ₁ * σ₂⁻¹) j) = i' := by
      rw [hnext_val]; exact Equiv.symm_apply_apply σ₁ i'
    rw [hnext_inv, hnext_val]
    have hrow := hcolor_row i' hne'; rw [show σ₂ i' = j by simp [i']] at hrow
    exact hrow.symm.trans hcol
  let b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool := fun ⟨c, hc⟩ =>
    let j₀ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.choose
    decide (x (σ₁⁻¹ j₀) j₀ = (1, 0))
  have hbi : hatConfigOfPermPair σ₁ σ₂ b = x := by
    funext i j
    by_cases h11 : j = σ₁ i ∧ j = σ₂ i
    · rw [hatConfigOfPermPair_apply_eq_one_one σ₁ σ₂ b h11.1 h11.2]
      exact (((matchesPermPair_def x σ₁ σ₂).mp hm i j).1.mpr h11).symm
    · by_cases hor : j = σ₁ i ∨ j = σ₂ i
      · have hne : σ₁ i ≠ σ₂ i := fun heq =>
          h11 (by rcases hor with rfl | rfl <;> exact ⟨by simp [heq], by simp [heq]⟩)
        rw [hatConfigOfPermPair_apply_of_ne σ₁ σ₂ b hne hor]
        let hc := cycleOf_mem_cycleFactorsFinset_of_sigma_ne σ₁ σ₂ hne hor
        let j₀ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.choose
        have hj0_c : j₀ ∈ ((σ₁ * σ₂⁻¹).cycleOf j).support :=
          Equiv.Perm.mem_support.mpr (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.choose_spec.1
        have hj_c : j ∈ ((σ₁ * σ₂⁻¹).cycleOf j).support :=
          (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc j).mp rfl
        have hsame := sameCycle_of_mem_cycleFactor_support hc hj0_c hj_c
        have hj0_supp : j₀ ∈ (σ₁ * σ₂⁻¹).support := by
          have hceq := (Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ _ hc j₀).mpr hj0_c
          exact Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mp (hceq ▸ hc)
        have hiff := perm_prop_const_on_sameCycle (σ₁ * σ₂⁻¹)
          (fun k => x (σ₁⁻¹ k) k = (1, 0)) hcolor_step hsame hj0_supp
        have hiff_j : x (σ₁⁻¹ j₀) j₀ = (1, 0) ↔ x i j = (1, 0) := by
          rcases hor with rfl | rfl
          · have hi_inv : σ₁⁻¹ (σ₁ i) = i := Equiv.symm_apply_apply σ₁ i; rwa [hi_inv] at hiff
          · have hsc : (σ₁ * σ₂⁻¹).SameCycle (σ₂ i) (σ₁ i) := by
              have : (σ₁ * σ₂⁻¹) (σ₂ i) = σ₁ i := by simp
              rw [← this]
              exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl _ _)
            have hiff2 := perm_prop_const_on_sameCycle (σ₁ * σ₂⁻¹)
              (fun k => x (σ₁⁻¹ k) k = (1, 0)) hcolor_step (hsame.trans hsc) hj0_supp
            have hi_inv : σ₁⁻¹ (σ₁ i) = i := Equiv.symm_apply_apply σ₁ i
            rw [hi_inv] at hiff2; exact hiff2.trans (hcolor_row i hne).symm
        have hx_nz : x i j ≠ (0, 0) := ((matchesPermPair_def x σ₁ σ₂).mp hm i j).2.mpr hor
        have hx_n11 : x i j ≠ (1, 1) := fun h =>
          h11 (((matchesPermPair_def x σ₁ σ₂).mp hm i j).1.mp h)
        have hx_cases : x i j = (1, 0) ∨ x i j = (0, 1) := by
          rcases (isValidVertexProfile_iff (x i)).mp (hx.left_vertex_cases i) with
              ⟨_, hall⟩ | ⟨_, hall⟩ | ⟨_, hall⟩
          · exfalso; rcases hall j with h | h <;> contradiction
          · exact Or.inr ((hall j).resolve_right hx_nz)
          · exact Or.inl ((hall j).resolve_right hx_nz)
        have hb_eq : b ⟨(σ₁ * σ₂⁻¹).cycleOf j, hc⟩ = decide (x (σ₁⁻¹ j₀) j₀ = (1, 0)) := rfl
        rw [hb_eq]
        by_cases h10 : x i j = (1, 0)
        · rw [decide_eq_true (hiff_j.mpr h10)]; exact h10.symm
        · rw [decide_eq_false (mt hiff_j.mp h10)]; exact (hx_cases.resolve_left h10).symm
      · push Not at hor
        rw [hatConfigOfPermPair_apply_eq_zero_zero σ₁ σ₂ b hor.1 hor.2]
        by_contra hne0
        exact (((matchesPermPair_def x σ₁ σ₂).mp hm i j).2.mp (Ne.symm hne0)).elim hor.1 hor.2
  exact ⟨b, hbi, fun b' hb' => hatConfigOfPermPair_injective_coloring σ₁ σ₂ (hb'.trans hbi.symm)⟩

/-! ### Master Summation Identity and $g_{\mathrm{avg}}$ -/

/-- Exact master summation identity converting sums over `validHatConfigs n` into weighted sums
over $\mathcal{S}_n \times \mathcal{S}_n$ and cycle colorings. -/
theorem sum_validHatConfigs_eq {n : ℕ} {K : Type*} [Field K] [CharZero K]
    (F : (Fin n → Fin n → Fin 2 × Fin 2) → K) :
    ∑ x ∈ validHatConfigs n, F x =
      ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ((2 : K)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
          ∑ b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool, F (hatConfigOfPermPair σ₁ σ₂ b) := by
  classical
  let T :=
    Σ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), ((p.1 * p.2⁻¹).cycleFactorsFinset → Bool)
  let Φ : T → Fin n → Fin n → Fin 2 × Fin 2 := fun t => hatConfigOfPermPair t.1.1 t.1.2 t.2
  have hrhs :
      (∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
        ((2 : K)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
          ∑ b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool, F (hatConfigOfPermPair σ₁ σ₂ b)) =
      ∑ t : T, ((2 : K)⁻¹ ^ nontrivialCycleCount (t.1.1 * t.1.2⁻¹)) * F (Φ t) := by
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hrhs]; symm
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := Φ) (t := validHatConfigs n) (fun t _ => hatConfigOfPermPair_mem_validHatConfigs _ _ _)]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx_val : IsValidHatConfig x := mem_validHatConfigs.mp hx
  have hconst : ∀ t ∈ Finset.univ.filter (fun t : T => Φ t = x),
      ((2 : K)⁻¹ ^ nontrivialCycleCount (t.1.1 * t.1.2⁻¹)) * F (Φ t) =
      ((2 : K)⁻¹ ^ numCyclesOfValidConfig x) * F x := fun t ht => by
    have hΦ : Φ t = x := (Finset.mem_filter.mp ht).2
    rw [hΦ, nontrivialCycleCount_eq_numCyclesOfValidConfig hx_val
      (hΦ ▸ hatConfigOfPermPair_matchesPermPair t.1.1 t.1.2 t.2)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun t : T => Φ t = x)).card = (matchingPermPairs x).card := by
    refine Finset.card_bij (fun t _ => t.1)
      (fun t ht => mem_matchingPermPairs.mpr
        ((Finset.mem_filter.mp ht).2 ▸ hatConfigOfPermPair_matchesPermPair t.1.1 t.1.2 t.2))
      ?_ ?_
    · rintro ⟨p₁, b₁⟩ ht₁ ⟨p₂, b₂⟩ ht₂ hp; dsimp only at hp; subst hp
      have hb := hatConfigOfPermPair_injective_coloring p₁.1 p₁.2
        ((Finset.mem_filter.mp ht₁).2.trans (Finset.mem_filter.mp ht₂).2.symm)
      subst hb; rfl
    · intro p hp
      obtain ⟨b, hb, _⟩ :=
        existsUnique_coloring_of_matchesPermPair hx_val (mem_matchingPermPairs.mp hp)
      exact ⟨⟨p, b⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
  rw [hcard, card_matchingPermPairs hx_val]
  push_cast
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num : (2 : K) ≠ 0), one_pow, one_mul]

/-- Pointwise evaluation of the trivial double-cover global function
$g(\hat{\mathbf{x}})$ at $\hat{\mathbf{x}} = h(\sigma_1, \sigma_2, \mathbf{b})$:
the check-node signs cancel pairwise along every `(1,0)`-cycle. -/
theorem hatNfgGlobal_false_hatConfigOfPermPair {n : ℕ}
    (θ : Matrix (Fin n) (Fin n) ℂ) (σ₁ σ₂ : Equiv.Perm (Fin n))
    (b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool) :
    hatNfgGlobal (fun _ _ => false) θ (hatConfigOfPermPair σ₁ σ₂ b) =
      ∏ i : Fin n, θ i (σ₁ i) * θ i (σ₂ i) := by
  classical
  rw [hatNfgGlobal_def]
  have hchecks :
      (∏ i : Fin n, hatLeftCheck (hatConfigOfPermPair σ₁ σ₂ b i)) *
      (∏ j : Fin n, hatRightCheck (fun i => hatConfigOfPermPair σ₁ σ₂ b i j)) = 1 := by
    have hreindex :
        (∏ j : Fin n, hatRightCheck (fun i => hatConfigOfPermPair σ₁ σ₂ b i j)) =
        ∏ i : Fin n, hatRightCheck (fun i' => hatConfigOfPermPair σ₁ σ₂ b i' (σ₁ i)) :=
      (Fintype.prod_equiv σ₁ _ _ (fun _ => rfl)).symm
    rw [hreindex, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [hatLeftCheck_hatConfigOfPermPair, hatRightCheck_hatConfigOfPermPair]
    have hiff : σ₁⁻¹ (σ₁ i) ≠ σ₂⁻¹ (σ₁ i) ↔ σ₁ i ≠ σ₂ i := by
      have hi : σ₁⁻¹ (σ₁ i) = i := Equiv.symm_apply_apply σ₁ i
      rw [hi, ne_eq, ne_eq]
      exact not_congr ⟨fun h => by simpa using congrArg (⇑σ₂) h.symm,
        fun h => σ₂.eq_symm_apply.mpr h.symm⟩
    by_cases h1 : σ₁ i ≠ σ₂ i
    · have h2 : σ₁⁻¹ (σ₁ i) ≠ σ₂⁻¹ (σ₁ i) := hiff.mpr h1
      rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
      split_ifs <;> norm_num
    · have h2 : ¬ (σ₁⁻¹ (σ₁ i) ≠ σ₂⁻¹ (σ₁ i)) := mt hiff.mp h1
      rw [dite_eq_right_of_eq_false (eq_false h1),
        dite_eq_right_of_eq_false (eq_false h2), mul_one]
  have hedges :
      (∏ i : Fin n, ∏ j : Fin n,
        hatEdgeWeight false (θ i j) (hatConfigOfPermPair σ₁ σ₂ b i j)) =
      ∏ i : Fin n, θ i (σ₁ i) * θ i (σ₂ i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hne : σ₁ i ≠ σ₂ i
    · rw [Finset.prod_eq_mul (σ₁ i) (σ₂ i) hne]
      · rw [hatConfigOfPermPair_apply_of_ne σ₁ σ₂ b hne (Or.inl rfl),
            hatConfigOfPermPair_apply_of_ne σ₁ σ₂ b hne (Or.inr rfl)]
        split_ifs <;> simp [hatEdgeWeight_one_zero, hatEdgeWeight_zero_one]
      · intro j _ ⟨hj1, hj2⟩
        rw [hatConfigOfPermPair_apply_eq_zero_zero σ₁ σ₂ b hj1 hj2, hatEdgeWeight_zero_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hne
      rw [Finset.prod_eq_single (σ₁ i)]
      · rw [hatConfigOfPermPair_apply_eq_one_one σ₁ σ₂ b rfl hne, hatEdgeWeight_one_one, hne, sq]
      · intro j _ hj
        rw [hatConfigOfPermPair_apply_eq_zero_zero σ₁ σ₂ b hj (hne ▸ hj), hatEdgeWeight_zero_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  calc (∏ i : Fin n, hatLeftCheck (hatConfigOfPermPair σ₁ σ₂ b i)) *
        (∏ i : Fin n, ∏ j : Fin n,
          hatEdgeWeight false (θ i j) (hatConfigOfPermPair σ₁ σ₂ b i j)) *
        (∏ j : Fin n, hatRightCheck (fun i => hatConfigOfPermPair σ₁ σ₂ b i j))
      = ((∏ i : Fin n, hatLeftCheck (hatConfigOfPermPair σ₁ σ₂ b i)) *
          (∏ j : Fin n, hatRightCheck (fun i => hatConfigOfPermPair σ₁ σ₂ b i j))) *
        (∏ i : Fin n, ∏ j : Fin n,
          hatEdgeWeight false (θ i j) (hatConfigOfPermPair σ₁ σ₂ b i j)) := by ring
    _ = ∏ i : Fin n, θ i (σ₁ i) * θ i (σ₂ i) := by rw [hchecks, one_mul, hedges]

/-- Average identity (Appendix H):
$g_{\mathrm{avg}}(\sigma_1, \sigma_2) = \prod_i \theta_{i,\sigma_1(i)} \theta_{i,\sigma_2(i)}$. -/
theorem hatNfgGlobal_avg_hatConfigOfPermPair {n : ℕ}
    (θ : Matrix (Fin n) (Fin n) ℂ) (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    ((2 : ℂ)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) *
      ∑ b : (σ₁ * σ₂⁻¹).cycleFactorsFinset → Bool,
        hatNfgGlobal (fun _ _ => false) θ (hatConfigOfPermPair σ₁ σ₂ b) =
      ∏ i : Fin n, θ i (σ₁ i) * θ i (σ₂ i) := by
  simp_rw [hatNfgGlobal_false_hatConfigOfPermPair]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    ← nontrivialCycleCount_eq_card_cycleFactorsFinset, nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow, one_mul]

/-- The trivial double-cover partition sum equals $\mathrm{perm}(\boldsymbol{\theta})^2$. -/
theorem hatNfgPartitionSum_false_eq_sq_permanent {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    hatNfgPartitionSum (fun _ _ => false) θ = θ.permanent ^ 2 := by
  rw [hatNfgPartitionSum_eq_sum_valid, sum_validHatConfigs_eq]
  simp_rw [hatNfgGlobal_avg_hatConfigOfPermPair, Finset.prod_mul_distrib]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← permanent_eq_sum_row, sq]

end

end Papers.arxiv_2601_18232
