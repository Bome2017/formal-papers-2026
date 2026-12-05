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

import Papers.arxiv_2601_18232.PermPairCorrespondence

/-!
# Exact Double-Cover Analysis for the All-One Matrix (`arXiv:2601.18232`)

Building on the permutation-pair correspondence in `PermPairCorrespondence`, this module proves
the Appendix F pairing lemma for the $2$-cover average
$g(\hat{\mathbf{x}}^{(1)}, \hat{\mathbf{x}}^{(2)})$ and Theorem 1 (`thm:double:cover:allone`)
of Zhou and Vontobel (`arXiv:2601.18232v1`), giving exact closed-form expressions for
$Z^2(\mathsf{N}_{\mathrm{DE}}(\mathbf{1}_n))$ and
$Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\mathbf{1}_n))$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_18232.hatConfigPairAvg`: the $2$-cover average
  $g(\hat{\mathbf{x}}^{(1)}, \hat{\mathbf{x}}^{(2)})$.
* `Papers.arxiv_2601_18232.hatConfigPairAvg_eq_zero_of_one_zero_diff`: Appendix F pairing lemma.
* `Papers.arxiv_2601_18232.thm_double_cover_allone_Z` and
  `Papers.arxiv_2601_18232.thm_double_cover_allone_ZB2`: Theorem 1.
-/

namespace Papers.arxiv_2601_18232

public section

open scoped BigOperators Matrix ComplexConjugate

/-! ### Part 2: Appendix F Pairing Lemma -/

/-- The $2$-cover average
$g(\hat{\mathbf{x}}^{(1)}, \hat{\mathbf{x}}^{(2)}) = 2^{-n^2} \sum_{\widehat{\mathsf{N}} \in
\widehat{\mathcal{N}}_2} g_{\widehat{\mathsf{N}}}(\hat{\mathbf{x}}^{(1)})
\overline{g_{\widehat{\mathsf{N}}}(\hat{\mathbf{x}}^{(2)})}$ (Appendix F). -/
noncomputable def hatConfigPairAvg {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (x₁ x₂ : Fin n → Fin n → Fin 2 × Fin 2) : ℂ :=
  ((2 : ℂ)⁻¹) ^ (n ^ 2) *
    ∑ c : Fin n → Fin n → Bool, hatNfgGlobal c θ x₁ * star (hatNfgGlobal c θ x₂)

lemma hatConfigPairAvg_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (x₁ x₂ : Fin n → Fin n → Fin 2 × Fin 2) :
    hatConfigPairAvg θ x₁ x₂ =
      ((2 : ℂ)⁻¹) ^ (n ^ 2) *
        ∑ c : Fin n → Fin n → Bool, hatNfgGlobal c θ x₁ * star (hatNfgGlobal c θ x₂) := by rfl

/-- Exact edge-by-edge factorization of `hatConfigPairAvg θ x₁ x₂` for arbitrary complex matrix
$\boldsymbol{\theta}$. -/
theorem hatConfigPairAvg_eq_prod {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (x₁ x₂ : Fin n → Fin n → Fin 2 × Fin 2) :
    hatConfigPairAvg θ x₁ x₂ =
      (∏ i : Fin n, hatLeftCheck (x₁ i)) * (∏ j : Fin n, hatRightCheck (fun i => x₁ i j)) *
      star ((∏ i : Fin n, hatLeftCheck (x₂ i)) * (∏ j : Fin n, hatRightCheck (fun i => x₂ i j))) *
      ∏ i : Fin n, ∏ j : Fin n,
        (2 : ℂ)⁻¹ *
          (hatEdgeWeight false (θ i j) (x₁ i j) * star (hatEdgeWeight false (θ i j) (x₂ i j)) +
           hatEdgeWeight true (θ i j) (x₁ i j) * star (hatEdgeWeight true (θ i j) (x₂ i j))) := by
  rw [hatConfigPairAvg_def]
  let G : (Fin n × Fin n) → Bool → ℂ := fun p b =>
    hatEdgeWeight b (θ p.1 p.2) (x₁ p.1 p.2) * star (hatEdgeWeight b (θ p.1 p.2) (x₂ p.1 p.2))
  have hterm : ∀ c : Fin n → Fin n → Bool,
      hatNfgGlobal c θ x₁ * star (hatNfgGlobal c θ x₂) =
        ((∏ i : Fin n, hatLeftCheck (x₁ i)) * (∏ j : Fin n, hatRightCheck (fun i => x₁ i j)) *
         star ((∏ i : Fin n, hatLeftCheck (x₂ i)) *
           (∏ j : Fin n, hatRightCheck (fun i => x₂ i j)))) *
        (∏ p : Fin n × Fin n, G p (c p.1 p.2)) := fun c => by
    rw [hatNfgGlobal_def, hatNfgGlobal_def, star_mul, star_mul]
    have hedge :
        (∏ i : Fin n, ∏ j : Fin n, hatEdgeWeight (c i j) (θ i j) (x₁ i j)) *
        star (∏ i : Fin n, ∏ j : Fin n, hatEdgeWeight (c i j) (θ i j) (x₂ i j)) =
        ∏ p : Fin n × Fin n, G p (c p.1 p.2) := by
      rw [star_prod]; simp_rw [star_prod]
      rw [Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (Finset.prod_mul_distrib).symm
    calc ((∏ i, hatLeftCheck (x₁ i)) * (∏ i, ∏ j, hatEdgeWeight (c i j) (θ i j) (x₁ i j)) *
            (∏ j, hatRightCheck fun i => x₁ i j)) *
          (star (∏ j, hatRightCheck fun i => x₂ i j) *
            (star (∏ i, ∏ j, hatEdgeWeight (c i j) (θ i j) (x₂ i j)) *
              star (∏ i, hatLeftCheck (x₂ i))))
        = ((∏ i, hatLeftCheck (x₁ i)) * (∏ j, hatRightCheck fun i => x₁ i j) *
            (star (∏ j, hatRightCheck fun i => x₂ i j) * star (∏ i, hatLeftCheck (x₂ i)))) *
          ((∏ i, ∏ j, hatEdgeWeight (c i j) (θ i j) (x₁ i j)) *
            star (∏ i, ∏ j, hatEdgeWeight (c i j) (θ i j) (x₂ i j))) := by ring
      _ = _ := by rw [← star_mul, hedge]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_prod : (∑ c : Fin n → Fin n → Bool, ∏ p : Fin n × Fin n, G p (c p.1 p.2)) =
      ∏ p : Fin n × Fin n, (G p false + G p true) := by
    let e : (Fin n → Fin n → Bool) ≃ (Fin n × Fin n → Bool) :=
      { toFun := fun c p => c p.1 p.2, invFun := fun c i j => c (i, j),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    refine (Fintype.sum_equiv e _ (fun c => ∏ p, G p (c p)) (fun _ => rfl)).trans ?_
    rw [← Fintype.prod_sum]
    exact Finset.prod_congr rfl fun p _ => by rw [Fintype.sum_bool, add_comm]
  rw [hsum_prod, Fintype.prod_prod_type]
  have hpow : ((2 : ℂ)⁻¹) ^ (n ^ 2) = ∏ _i : Fin n, ∏ _j : Fin n, (2 : ℂ)⁻¹ := by
    simp [sq, pow_mul]
  rw [← mul_assoc, mul_comm (((2 : ℂ)⁻¹) ^ (n ^ 2)), mul_assoc, hpow]
  congr 1; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (Finset.prod_mul_distrib).symm

private lemma hatEdgeWeight_true_eq {θ : ℂ} (a : Fin 2 × Fin 2) :
    hatEdgeWeight true θ a =
      if a = (1, 0) then -hatEdgeWeight false θ a else hatEdgeWeight false θ a := by
  rcases a with ⟨u, v⟩; fin_cases u <;> fin_cases v <;>
    simp [hatEdgeWeight_zero_zero, hatEdgeWeight_zero_one, hatEdgeWeight_one_zero,
      hatEdgeWeight_one_one]

/-- Appendix F Pairing Lemma: if there exists an edge $(i, j)$ where
exactly one of $\hat{\mathbf{x}}^{(1)}$ and $\hat{\mathbf{x}}^{(2)}$ equals `(1, 0)`, then
$g(\hat{\mathbf{x}}^{(1)}, \hat{\mathbf{x}}^{(2)}) = 0$. -/
theorem hatConfigPairAvg_eq_zero_of_one_zero_diff {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    {x₁ x₂ : Fin n → Fin n → Fin 2 × Fin 2}
    (hdiff : ∃ i j : Fin n,
      (x₁ i j = (1, 0) ∧ x₂ i j ≠ (1, 0)) ∨ (x₁ i j ≠ (1, 0) ∧ x₂ i j = (1, 0))) :
    hatConfigPairAvg θ x₁ x₂ = 0 := by
  rw [hatConfigPairAvg_eq_prod]; obtain ⟨i, j, hij⟩ := hdiff
  have hprod0 :
      (∏ i' : Fin n, ∏ j' : Fin n,
        (2 : ℂ)⁻¹ *
          (hatEdgeWeight false (θ i' j') (x₁ i' j') *
              star (hatEdgeWeight false (θ i' j') (x₂ i' j')) +
           hatEdgeWeight true (θ i' j') (x₁ i' j') *
              star (hatEdgeWeight true (θ i' j') (x₂ i' j')))) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    rw [hatEdgeWeight_true_eq (x₁ i j), hatEdgeWeight_true_eq (x₂ i j)]
    rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  rw [hprod0, mul_zero]

/-- When $\hat{\mathbf{x}}^{(1)}$ and $\hat{\mathbf{x}}^{(2)}$ have identical `(1, 0)`-edges,
$g(\hat{\mathbf{x}}^{(1)}, \hat{\mathbf{x}}^{(2)})$ equals the trivial-double-cover product
$g(\hat{\mathbf{x}}^{(1)}) \overline{g(\hat{\mathbf{x}}^{(2)})}$. -/
theorem hatConfigPairAvg_eq_mul_conj_of_same_one_zero {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    {x₁ x₂ : Fin n → Fin n → Fin 2 × Fin 2}
    (hsame : ∀ i j : Fin n, x₁ i j = (1, 0) ↔ x₂ i j = (1, 0)) :
    hatConfigPairAvg θ x₁ x₂ =
      hatNfgGlobal (fun _ _ => false) θ x₁ * star (hatNfgGlobal (fun _ _ => false) θ x₂) := by
  rw [hatConfigPairAvg_eq_prod, hatNfgGlobal_def, hatNfgGlobal_def, star_mul, star_mul, star_mul]
  have hedge :
      (∏ i : Fin n, ∏ j : Fin n,
        (2 : ℂ)⁻¹ *
          (hatEdgeWeight false (θ i j) (x₁ i j) * star (hatEdgeWeight false (θ i j) (x₂ i j)) +
           hatEdgeWeight true (θ i j) (x₁ i j) * star (hatEdgeWeight true (θ i j) (x₂ i j)))) =
      (∏ i : Fin n, ∏ j : Fin n, hatEdgeWeight false (θ i j) (x₁ i j)) *
      star (∏ i : Fin n, ∏ j : Fin n, hatEdgeWeight false (θ i j) (x₂ i j)) := by
    rw [star_prod]; simp_rw [star_prod]; rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ => ?_
    rw [hatEdgeWeight_true_eq (x₁ i j), hatEdgeWeight_true_eq (x₂ i j)]
    by_cases h1 : x₁ i j = (1, 0)
    · have h2 : x₂ i j = (1, 0) := (hsame i j).mp h1
      simp only [h1, h2, ↓reduceIte, star_neg, neg_mul, mul_neg, neg_neg]; ring
    · have h2 : x₂ i j ≠ (1, 0) := fun h => h1 ((hsame i j).mpr h)
      simp only [h1, h2, ↓reduceIte]; ring
  rw [hedge]; ring

/-- For the all-one matrix $\boldsymbol{\theta} = \mathbf{1}_n$ and valid configurations
$\hat{\mathbf{x}}^{(1)}, \hat{\mathbf{x}}^{(2)}$ sharing the same `(1, 0)`-edges,
$g(\hat{\mathbf{x}}^{(1)}, \hat{\mathbf{x}}^{(2)}) = 1$. -/
theorem hatConfigPairAvg_allOne_eq_one_of_same_one_zero {n : ℕ}
    {x₁ x₂ : Fin n → Fin n → Fin 2 × Fin 2}
    (hx₁ : IsValidHatConfig x₁) (hx₂ : IsValidHatConfig x₂)
    (hsame : ∀ i j : Fin n, x₁ i j = (1, 0) ↔ x₂ i j = (1, 0)) :
    hatConfigPairAvg (allOneMatrix n ℂ) x₁ x₂ = 1 := by
  rw [hatConfigPairAvg_eq_mul_conj_of_same_one_zero (allOneMatrix n ℂ) hsame]
  have hone : ∀ x, IsValidHatConfig x →
      hatNfgGlobal (fun _ _ => false) (allOneMatrix n ℂ) x = 1 := fun x hx => by
    obtain ⟨⟨σ₁, σ₂⟩, hmem⟩ := matchingPermPairs_nonempty_of_isValid hx
    obtain ⟨b, hb, _⟩ := existsUnique_coloring_of_matchesPermPair hx (mem_matchingPermPairs.mp hmem)
    rw [← hb, hatNfgGlobal_false_hatConfigOfPermPair]; simp
  rw [hone x₁ hx₁, hone x₂ hx₂]; simp

/-! ### Part 3: Theorem 1 (`thm:double:cover:allone`) -/

/-- Theorem 1, Part 1 (`thm:double:cover:allone`):
$Z^2(\mathsf{N}_{\mathrm{DE}}(\mathbf{1}_n)) = (n!)^4$. -/
theorem thm_double_cover_allone_Z (n : ℕ) :
    (denfgPartitionSumReal (allOneMatrix n ℂ)) ^ 2 = (n.factorial : ℝ) ^ 4 := by
  rw [denfgPartitionSumReal_eq_normSq_permanent]
  have hperm : (allOneMatrix n ℂ).permanent = (n.factorial : ℂ) := by
    rw [permanent_eq_sum_row]; simp [Fintype.card_perm]
  rw [hperm, Complex.norm_natCast]; ring

/-- Valid configurations of size `m` whose non-`(0,0)` edges are all `(1,0)`. -/
noncomputable def pureOneZeroConfigs (m : ℕ) : Finset (Fin m → Fin m → Fin 2 × Fin 2) := by
  classical exact (validHatConfigs m).filter fun x => ∀ i j, x i j = (1, 0) ∨ x i j = (0, 0)

/-- Valid configurations of size `m` containing no `(1,0)`-edges. -/
noncomputable def noOneZeroConfigs (m : ℕ) : Finset (Fin m → Fin m → Fin 2 × Fin 2) := by
  classical exact (validHatConfigs m).filter fun x => ∀ i j, x i j ≠ (1, 0)

private lemma PsiFun_eq_sum_perm_pair (m : ℕ) (a : ℝ) :
    PsiFun m a 1 (1 / 2) =
      ∑ σ₁ : Equiv.Perm (Fin m), ∑ σ₂ : Equiv.Perm (Fin m),
        ((2 : ℝ)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) * a ^ cycleCount 1 (σ₁ * σ₂⁻¹) := by
  have h1 : PsiFun m a 1 (1 / 2) =
      (m.factorial : ℝ) * ∑ π : Equiv.Perm (Fin m),
        a ^ cycleCount 1 π * ((2 : ℝ)⁻¹) ^ nontrivialCycleCount π := by
    rw [PsiFun_def, cycleIndex_def]
    have hfac : ((m.factorial : ℝ) ^ 2) * ((m.factorial : ℝ)⁻¹) = (m.factorial : ℝ) := by
      have hne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp
    rw [← mul_assoc, hfac]; congr 1
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hm : m = 0
    · subst hm
      have h1 : cycleCount 1 π = 0 := by rw [cycleCount_one]; simp
      have h2 : nontrivialCycleCount π = 0 := by
        rw [nontrivialCycleCount_eq_sum_cycleCount]; simp
      simp [h1, h2]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.prod_insert (by simp)]; simp only [↓reduceIte]; congr 1
      have hprod : (∏ k ∈ Finset.Icc 2 m,
          (if k = 1 then a else (1 / 2 : ℝ) * (1 : ℝ) ^ k) ^ cycleCount k π) =
          ∏ k ∈ Finset.Icc 2 m, ((2 : ℝ)⁻¹) ^ cycleCount k π :=
        Finset.prod_congr rfl fun k hk => by
          have hk1 : k ≠ 1 := by have := (Finset.mem_Icc.mp hk).1; omega
          simp [hk1]
      rw [hprod, Finset.prod_pow_eq_pow_sum, ← nontrivialCycleCount_eq_sum_cycleCount]
  rw [h1, Finset.sum_comm]
  have hshift : ∀ σ₂ : Equiv.Perm (Fin m),
      (∑ σ₁ : Equiv.Perm (Fin m),
        ((2 : ℝ)⁻¹ ^ nontrivialCycleCount (σ₁ * σ₂⁻¹)) * a ^ cycleCount 1 (σ₁ * σ₂⁻¹)) =
      ∑ π : Equiv.Perm (Fin m), a ^ cycleCount 1 π * ((2 : ℝ)⁻¹) ^ nontrivialCycleCount π :=
    fun σ₂ => Fintype.sum_equiv (Equiv.mulRight σ₂⁻¹) _ _ (fun _ => mul_comm _ _)
  simp_rw [hshift, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- The number of pure `(1,0)`-cycle configurations on $K_{m,m}$ equals $\Psi_m(0, 1, 1/2)$. -/
theorem card_pureOneZeroConfigs_eq_PsiFun (m : ℕ) :
    ((pureOneZeroConfigs m).card : ℝ) = PsiFun m 0 1 (1 / 2) := by
  classical
  have hcard : ((pureOneZeroConfigs m).card : ℝ) =
      ∑ x ∈ validHatConfigs m,
        if (∀ i j, x i j = (1, 0) ∨ x i j = (0, 0)) then (1 : ℝ) else 0 := by
    rw [pureOneZeroConfigs, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      nsmul_eq_mul, mul_one]
  rw [hcard, sum_validHatConfigs_eq, PsiFun_eq_sum_perm_pair]
  refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => congrArg _ ?_
  by_cases hder : cycleCount 1 (σ₁ * σ₂⁻¹) = 0
  · rw [hder, pow_zero]
    have hne_all : ∀ i : Fin m, σ₁ i ≠ σ₂ i := fun i heq => by
      have hfix : (σ₁ * σ₂⁻¹) (σ₂ i) = σ₂ i := by simpa using heq
      rw [cycleCount_one, Finset.card_eq_zero] at hder
      have : σ₂ i ∈ Finset.univ.filter (fun k : Fin m => (σ₁ * σ₂⁻¹) k = k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfix⟩
      rw [hder] at this; exact Finset.notMem_empty _ this
    rw [Finset.sum_eq_single (fun _ => true)]
    · refine ite_eq_left_iff.mpr fun hnot => False.elim (hnot fun i j => ?_)
      by_cases hor : j = σ₁ i ∨ j = σ₂ i
      · left; rw [hatConfigOfPermPair_apply_of_ne σ₁ σ₂ (fun _ => true) (hne_all i) hor]; simp
      · push Not at hor
        exact Or.inr (hatConfigOfPermPair_apply_eq_zero_zero σ₁ σ₂ (fun _ => true) hor.1 hor.2)
    · intro b _ hb; refine ite_eq_right_iff.mpr fun hall => False.elim (hb ?_)
      funext ⟨c, hc⟩; by_contra hbf
      have hbf' : b ⟨c, hc⟩ = false := Bool.eq_false_iff.mpr hbf
      obtain ⟨i, j, hval⟩ := exists_entry_of_mem_cycleFactorsFinset σ₁ σ₂ b hc
      rw [hbf'] at hval; rcases hall i j with h | h <;> simp [hval] at h
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [zero_pow hder]
    refine Finset.sum_eq_zero fun b _ => ite_eq_right_iff.mpr fun hall => False.elim ?_
    have hne0 : (Finset.univ.filter fun k : Fin m => (σ₁ * σ₂⁻¹) k = k).card ≠ 0 := by
      simpa [cycleCount_one] using hder
    obtain ⟨j, hj⟩ := Finset.card_ne_zero.mp hne0
    have hfix : (σ₁ * σ₂⁻¹) j = j := (Finset.mem_filter.mp hj).2
    let i := σ₂⁻¹ j
    have h11 : hatConfigOfPermPair σ₁ σ₂ b i j = (1, 1) :=
      hatConfigOfPermPair_apply_eq_one_one σ₁ σ₂ b hfix.symm (Equiv.apply_symm_apply σ₂ j).symm
    rcases hall i j with h | h <;> rw [h11] at h <;> exact absurd h (by decide)

/-- The number of `(1,0)`-free valid configurations on $K_{m,m}$ equals $\Psi_m(1, 1, 1/2)$. -/
theorem card_noOneZeroConfigs_eq_PsiFun (m : ℕ) :
    ((noOneZeroConfigs m).card : ℝ) = PsiFun m 1 1 (1 / 2) := by
  classical
  have hcard : ((noOneZeroConfigs m).card : ℝ) =
      ∑ x ∈ validHatConfigs m, if (∀ i j, x i j ≠ (1, 0)) then (1 : ℝ) else 0 := by
    rw [noOneZeroConfigs, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
      nsmul_eq_mul, mul_one]
  rw [hcard, sum_validHatConfigs_eq, PsiFun_eq_sum_perm_pair]
  refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => congrArg _ ?_
  rw [one_pow, Finset.sum_eq_single (fun _ => false)]
  · refine ite_eq_left_iff.mpr fun hnot => False.elim (hnot fun i j => ?_)
    by_cases h11 : j = σ₁ i ∧ j = σ₂ i
    · rw [hatConfigOfPermPair_apply_eq_one_one σ₁ σ₂ (fun _ => false) h11.1 h11.2]; decide
    · by_cases hor : j = σ₁ i ∨ j = σ₂ i
      · have hne : σ₁ i ≠ σ₂ i := fun heq =>
          h11 (by rcases hor with rfl | rfl <;> exact ⟨by simp [heq], by simp [heq]⟩)
        rw [hatConfigOfPermPair_apply_of_ne σ₁ σ₂ (fun _ => false) hne hor]; simp
      · push Not at hor
        rw [hatConfigOfPermPair_apply_eq_zero_zero σ₁ σ₂ (fun _ => false) hor.1 hor.2]; decide
  · intro b _ hb; refine ite_eq_right_iff.mpr fun hall => False.elim (hb ?_)
    funext ⟨c, hc⟩; by_contra hbt
    have hbt' : b ⟨c, hc⟩ = true := Bool.eq_true_of_not_eq_false hbt
    obtain ⟨i, j, hval⟩ := exists_entry_of_mem_cycleFactorsFinset σ₁ σ₂ b hc
    rw [hbt'] at hval; exact hall i j (by simpa using hval)
  · intro h; exact absurd (Finset.mem_univ _) h

private def leftOneZeroSet {n : ℕ} (x : Fin n → Fin n → Fin 2 × Fin 2) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i => ∃ j, x i j = (1, 0)

private def rightOneZeroSet {n : ℕ} (x : Fin n → Fin n → Fin 2 × Fin 2) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j => ∃ i, x i j = (1, 0)

private lemma card_leftOneZeroSet_eq_rightOneZeroSet {n : ℕ}
    {x : Fin n → Fin n → Fin 2 × Fin 2} (hx : IsValidHatConfig x) :
    (leftOneZeroSet x).card = (rightOneZeroSet x).card := by
  classical
  have hside : ∀ (y : Fin n → Fin n → Fin 2 × Fin 2), IsValidHatConfig y →
      2 * (leftOneZeroSet y).card =
        ∑ i : Fin n, (Finset.univ.filter fun j => y i j = (1, 0)).card := fun y hy => by
    calc 2 * (leftOneZeroSet y).card
        = ∑ _i ∈ leftOneZeroSet y, 2 := by simp [mul_comm]
      _ = ∑ i ∈ leftOneZeroSet y, (Finset.univ.filter fun j => y i j = (1, 0)).card :=
          Finset.sum_congr rfl fun i hi => by
            obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
            rcases (isValidVertexProfile_iff (y i)).mp (hy.left_vertex_cases i) with
                ⟨_, hall⟩ | ⟨_, hall⟩ | ⟨hc, _⟩
            · exfalso; rcases hall j with h | h <;> simp_all
            · exfalso; rcases hall j with h | h <;> simp_all
            · exact hc.symm
      _ = ∑ i : Fin n, (Finset.univ.filter fun j => y i j = (1, 0)).card :=
          Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro j _ hj; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hj⟩⟩)
  have hL := hside x hx
  have hR := hside (fun j i => x i j) (isValidHatConfig_transpose hx)
  have hswap : (∑ i : Fin n, (Finset.univ.filter fun j => x i j = (1, 0)).card) =
      ∑ j : Fin n, (Finset.univ.filter fun i => x i j = (1, 0)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  change (leftOneZeroSet x).card = (leftOneZeroSet (fun j i => x i j)).card; omega

private lemma vertexProfile_of_subset_equiv {n m : ℕ} {A : Finset (Fin n)} (e : Fin m ≃ A)
    (v : Fin n → Fin 2 × Fin 2) (w : Fin m → Fin 2 × Fin 2)
    (hagree : ∀ b : Fin m, v (e b).1 = w b)
    (hzero : ∀ j : Fin n, j ∉ A → v j = (0, 0)) :
    IsValidVertexProfile v ↔ IsValidVertexProfile w := by
  classical
  have hcard_eq : ∀ val : Fin 2 × Fin 2, val ≠ (0, 0) →
      (Finset.univ.filter fun j : Fin n => v j = val).card =
      (Finset.univ.filter fun b : Fin m => w b = val).card := fun val hval => by
    symm
    refine Finset.card_bij (fun b _ => (e b).1)
      (fun b hb => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hagree b).trans (Finset.mem_filter.mp hb).2⟩)
      (fun _ _ _ _ h => e.injective (Subtype.ext h)) ?_
    intro j hj
    have hjA : j ∈ A := by
      by_contra hnot; exact hval ((Finset.mem_filter.mp hj).2.symm.trans (hzero j hnot))
    refine ⟨e.symm ⟨j, hjA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    have h1 := hagree (e.symm ⟨j, hjA⟩); simp only [Equiv.apply_symm_apply] at h1
    exact h1.symm.trans (Finset.mem_filter.mp hj).2
  have hall_eq : ∀ val : Fin 2 × Fin 2,
      (∀ j : Fin n, v j = val ∨ v j = (0, 0)) ↔
        (∀ b : Fin m, w b = val ∨ w b = (0, 0)) := fun val =>
    ⟨fun h b => hagree b ▸ h (e b).1, fun h j => by
      by_cases hj : j ∈ A
      · have h1 := hagree (e.symm ⟨j, hj⟩); simp only [Equiv.apply_symm_apply] at h1
        rw [h1]; exact h _
      · exact Or.inr (hzero j hj)⟩
  rw [isValidVertexProfile_iff, isValidVertexProfile_iff,
    hcard_eq (1, 1) (by decide), hcard_eq (0, 1) (by decide), hcard_eq (1, 0) (by decide),
    hall_eq (1, 1), hall_eq (0, 1), hall_eq (1, 0)]

private lemma exists_oneZero_of_pure {m : ℕ} {y : Fin m → Fin m → Fin 2 × Fin 2}
    (hy : y ∈ pureOneZeroConfigs m) (a : Fin m) : ∃ b : Fin m, y a b = (1, 0) := by
  classical
  have hyV : IsValidHatConfig y := mem_validHatConfigs.mp (Finset.mem_filter.mp hy).1
  have hyP : ∀ a b, y a b = (1, 0) ∨ y a b = (0, 0) := (Finset.mem_filter.mp hy).2
  rcases (isValidVertexProfile_iff (y a)).mp (hyV.left_vertex_cases a) with
      ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
  · exfalso; obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hc
    have : b ∈ Finset.univ.filter (fun b => y a b = (1, 1)) := by rw [hb]; simp
    rcases hyP a b with h | h <;> simp [(Finset.mem_filter.mp this).2] at h
  · exfalso; obtain ⟨b, _, _, hb⟩ := Finset.card_eq_two.mp hc
    have : b ∈ Finset.univ.filter (fun b => y a b = (0, 1)) := by rw [hb]; simp
    rcases hyP a b with h | h <;> simp [(Finset.mem_filter.mp this).2] at h
  · obtain ⟨b, _, _, hb⟩ := Finset.card_eq_two.mp hc
    have : b ∈ Finset.univ.filter (fun b => y a b = (1, 0)) := by rw [hb]; simp
    exact ⟨b, (Finset.mem_filter.mp this).2⟩

private lemma block_embed_card {n k : ℕ} (S T : Finset (Fin n))
    (hS : S.card = k) (hT : T.card = k) :
    ((validHatConfigs n ×ˢ validHatConfigs n).filter fun p =>
      leftOneZeroSet p.1 = S ∧ rightOneZeroSet p.1 = T ∧
      ∀ i j, p.1 i j = (1, 0) ↔ p.2 i j = (1, 0)).card =
      (pureOneZeroConfigs k).card * (noOneZeroConfigs (n - k)).card ^ 2 := by
  classical
  let Sc : Finset (Fin n) := Sᶜ; let Tc : Finset (Fin n) := Tᶜ
  have hSc : Sc.card = n - k := by simp [Sc, Finset.card_compl, hS]
  have hTc : Tc.card = n - k := by simp [Tc, Finset.card_compl, hT]
  let eS : Fin k ≃ S := (S.orderIsoOfFin hS).toEquiv
  let eT : Fin k ≃ T := (T.orderIsoOfFin hT).toEquiv
  let eSc : Fin (n - k) ≃ Sc := (Sc.orderIsoOfFin hSc).toEquiv
  let eTc : Fin (n - k) ≃ Tc := (Tc.orderIsoOfFin hTc).toEquiv
  let glue : (Fin k → Fin k → Fin 2 × Fin 2) → (Fin (n - k) → Fin (n - k) → Fin 2 × Fin 2) →
      (Fin n → Fin n → Fin 2 × Fin 2) := fun y z i j =>
    if hi : i ∈ S then
      if hj : j ∈ T then y (eS.symm ⟨i, hi⟩) (eT.symm ⟨j, hj⟩) else (0, 0)
    else if hj : j ∈ T then (0, 0)
      else z (eSc.symm ⟨i, Finset.mem_compl.mpr hi⟩) (eTc.symm ⟨j, Finset.mem_compl.mpr hj⟩)
  have hglue_valid : ∀ y ∈ pureOneZeroConfigs k, ∀ z ∈ noOneZeroConfigs (n - k),
      IsValidHatConfig (glue y z) ∧
      leftOneZeroSet (glue y z) = S ∧ rightOneZeroSet (glue y z) = T := fun y hy z hz => by
    have hyV : IsValidHatConfig y := mem_validHatConfigs.mp (Finset.mem_filter.mp hy).1
    have hyT : (fun b a => y a b) ∈ pureOneZeroConfigs k :=
      Finset.mem_filter.mpr ⟨mem_validHatConfigs.mpr (isValidHatConfig_transpose hyV),
        fun b a => (Finset.mem_filter.mp hy).2 a b⟩
    have hzV : IsValidHatConfig z := mem_validHatConfigs.mp (Finset.mem_filter.mp hz).1
    have hzN : ∀ a b, z a b ≠ (1, 0) := (Finset.mem_filter.mp hz).2
    refine ⟨(isValidHatConfig_def _).mpr ⟨fun i => (hatLeftCheck_ne_zero_iff _).mpr ?_,
      fun j => ?_⟩, ?_, ?_⟩
    · by_cases hi : i ∈ S
      · exact (vertexProfile_of_subset_equiv eT (glue y z i) (y (eS.symm ⟨i, hi⟩))
          (fun b => by simp [glue, hi, (eT b).2]) (fun j hj => by simp [glue, hi, hj])).mpr
          (hyV.left_vertex_cases _)
      · exact (vertexProfile_of_subset_equiv eTc (glue y z i)
          (z (eSc.symm ⟨i, Finset.mem_compl.mpr hi⟩))
          (fun b => by
            have hb : (eTc b).1 ∉ T := Finset.mem_compl.mp (eTc b).2
            simp [glue, hi, hb])
          (fun j hj => by
            have hjT : j ∈ T := by simpa [Tc, Finset.mem_compl] using hj
            simp [glue, hi, hjT])).mpr (hzV.left_vertex_cases _)
    · rw [hatRightCheck_def]; refine (hatLeftCheck_ne_zero_iff _).mpr ?_
      by_cases hj : j ∈ T
      · exact (vertexProfile_of_subset_equiv eS (fun i => glue y z i j)
          (fun a => y a (eT.symm ⟨j, hj⟩))
          (fun a => by simp [glue, (eS a).2, hj]) (fun i hi => by simp [glue, hi, hj])).mpr
          (hyV.right_vertex_cases _)
      · exact (vertexProfile_of_subset_equiv eSc (fun i => glue y z i j)
          (fun a => z a (eTc.symm ⟨j, Finset.mem_compl.mpr hj⟩))
          (fun a => by
            have ha : (eSc a).1 ∉ S := Finset.mem_compl.mp (eSc a).2
            simp [glue, ha, hj])
          (fun i hi => by
            have hiS : i ∈ S := by simpa [Sc, Finset.mem_compl] using hi
            simp [glue, hiS, hj])).mpr (hzV.right_vertex_cases _)
    · ext i; simp only [leftOneZeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨j, hj⟩ => by
        by_contra hi; by_cases hjT : j ∈ T <;> simp [glue, hi, hjT, hzN] at hj,
        fun hi => by
          obtain ⟨b, hb⟩ := exists_oneZero_of_pure hy (eS.symm ⟨i, hi⟩)
          exact ⟨(eT b).1, by simp [glue, hi, (eT b).2, hb]⟩⟩
    · ext j; simp only [rightOneZeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi⟩ => by
        by_contra hj; by_cases hiS : i ∈ S <;> simp [glue, hiS, hj, hzN] at hi,
        fun hj => by
          obtain ⟨a, ha⟩ := exists_oneZero_of_pure hyT (eT.symm ⟨j, hj⟩)
          exact ⟨(eS a).1, by simp [glue, (eS a).2, hj, ha]⟩⟩
  have hsq : (pureOneZeroConfigs k).card * (noOneZeroConfigs (n - k)).card ^ 2 =
      (pureOneZeroConfigs k ×ˢ (noOneZeroConfigs (n - k) ×ˢ noOneZeroConfigs (n - k))).card := by
    simp [Finset.card_product, sq]
  rw [hsq]; symm
  refine Finset.card_bij (fun q _ => (glue q.1 q.2.1, glue q.1 q.2.2)) ?_ ?_ ?_
  · rintro ⟨y, z₁, z₂⟩ hq; simp only [Finset.mem_product] at hq
    obtain ⟨hy, hz₁, hz₂⟩ := hq
    obtain ⟨hv1, hL1, hR1⟩ := hglue_valid y hy z₁ hz₁
    obtain ⟨hv2, _, _⟩ := hglue_valid y hy z₂ hz₂
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_validHatConfigs.mpr hv1, mem_validHatConfigs.mpr hv2⟩, hL1, hR1, fun i j => ?_⟩
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ T
    · simp [glue, hi, hj]
    · simp [glue, hi, hj]
    · simp [glue, hi, hj]
    · simp only [glue, hi, hj, ↓reduceDIte]
      simp [(Finset.mem_filter.mp hz₁).2, (Finset.mem_filter.mp hz₂).2]
  · rintro ⟨y₁, z₁, z₂⟩ _ ⟨y₂, w₁, w₂⟩ _ heq
    have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
    have hy : y₁ = y₂ := funext fun a => funext fun b => by
      simpa [glue, (eS a).2, (eT b).2] using congrFun (congrFun h1 (eS a).1) (eT b).1
    have hz1 : z₁ = w₁ := funext fun a => funext fun b => by
      have ha : (eSc a).1 ∉ S := Finset.mem_compl.mp (eSc a).2
      have hb : (eTc b).1 ∉ T := Finset.mem_compl.mp (eTc b).2
      simpa [glue, ha, hb] using congrFun (congrFun h1 (eSc a).1) (eTc b).1
    have hz2 : z₂ = w₂ := funext fun a => funext fun b => by
      have ha : (eSc a).1 ∉ S := Finset.mem_compl.mp (eSc a).2
      have hb : (eTc b).1 ∉ T := Finset.mem_compl.mp (eTc b).2
      simpa [glue, ha, hb] using congrFun (congrFun h2 (eSc a).1) (eTc b).1
    simp [hy, hz1, hz2]
  · rintro ⟨x₁, x₂⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, mem_validHatConfigs] at hx
    obtain ⟨⟨hv1, hv2⟩, hL1, hR1, hsame⟩ := hx
    have hL2 : leftOneZeroSet x₂ = S := by rw [← hL1]; ext i; simp [leftOneZeroSet, hsame]
    have hR2 : rightOneZeroSet x₂ = T := by rw [← hR1]; ext j; simp [rightOneZeroSet, hsame]
    have hdecomp : ∀ (x : Fin n → Fin n → Fin 2 × Fin 2),
        IsValidHatConfig x → leftOneZeroSet x = S → rightOneZeroSet x = T →
        (∀ i ∈ S, ∀ j, x i j = (1, 0) ∨ x i j = (0, 0)) ∧
        (∀ i ∈ S, ∀ j ∉ T, x i j = (0, 0)) ∧
        (∀ i ∉ S, ∀ j ∈ T, x i j = (0, 0)) ∧
        (∀ i ∉ S, ∀ j, x i j ≠ (1, 0)) := fun x hxV hLx hRx => by
      have hA : ∀ i ∈ S, ∀ j, x i j = (1, 0) ∨ x i j = (0, 0) := fun i hi j => by
        obtain ⟨j₀, hj₀⟩ := (Finset.mem_filter.mp (hLx ▸ hi : i ∈ leftOneZeroSet x)).2
        rcases (isValidVertexProfile_iff (x i)).mp (hxV.left_vertex_cases i) with
            ⟨_, hall⟩ | ⟨_, hall⟩ | ⟨_, hall⟩
        · exfalso; rcases hall j₀ with h | h <;> simp_all
        · exfalso; rcases hall j₀ with h | h <;> simp_all
        · exact hall j
      have hAR : ∀ j ∈ T, ∀ i, x i j = (1, 0) ∨ x i j = (0, 0) := fun j hj i => by
        obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp (hRx ▸ hj : j ∈ rightOneZeroSet x)).2
        rcases (isValidVertexProfile_iff (fun i => x i j)).mp (hxV.right_vertex_cases j) with
            ⟨_, hall⟩ | ⟨_, hall⟩ | ⟨_, hall⟩
        · exfalso; rcases hall i₀ with h | h <;> simp_all
        · exfalso; rcases hall i₀ with h | h <;> simp_all
        · exact hall i
      exact ⟨hA,
        fun i hi j hj => (hA i hi j).resolve_left fun h =>
          hj (hRx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, h⟩⟩),
        fun i hi j hj => (hAR j hj i).resolve_left fun h =>
          hi (hLx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, h⟩⟩),
        fun i hi j h10 => hi (hLx ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, h10⟩⟩)⟩
    obtain ⟨h1A, h1B, h1C, _⟩ := hdecomp x₁ hv1 hL1 hR1
    obtain ⟨h2A, h2B, h2C, _⟩ := hdecomp x₂ hv2 hL2 hR2
    let y : Fin k → Fin k → Fin 2 × Fin 2 := fun a b => x₁ (eS a).1 (eT b).1
    let z₁ : Fin (n - k) → Fin (n - k) → Fin 2 × Fin 2 := fun a b => x₁ (eSc a).1 (eTc b).1
    let z₂ : Fin (n - k) → Fin (n - k) → Fin 2 × Fin 2 := fun a b => x₂ (eSc a).1 (eTc b).1
    have hy_mem : y ∈ pureOneZeroConfigs k := by
      refine Finset.mem_filter.mpr ⟨mem_validHatConfigs.mpr ((isValidHatConfig_def _).mpr
        ⟨fun a => (hatLeftCheck_ne_zero_iff _).mpr
          ((vertexProfile_of_subset_equiv eT (x₁ (eS a).1) (y a)
            (fun _ => rfl) (h1B _ (eS a).2)).mp (hv1.left_vertex_cases (eS a).1)),
         fun b => ?_⟩), fun a b => h1A _ (eS a).2 _⟩
      rw [hatRightCheck_def]
      exact (hatLeftCheck_ne_zero_iff _).mpr
        ((vertexProfile_of_subset_equiv eS (fun i => x₁ i (eT b).1) (fun a => y a b)
          (fun _ => rfl) (fun i hi => h1C i hi _ (eT b).2)).mp (hv1.right_vertex_cases (eT b).1))
    have hz_mem : ∀ (x : Fin n → Fin n → Fin 2 × Fin 2),
        IsValidHatConfig x → leftOneZeroSet x = S → rightOneZeroSet x = T →
        (fun a b => x (eSc a).1 (eTc b).1) ∈ noOneZeroConfigs (n - k) :=
      fun x hxV hLx hRx => by
      obtain ⟨_, hB, hC, hD⟩ := hdecomp x hxV hLx hRx
      refine Finset.mem_filter.mpr ⟨mem_validHatConfigs.mpr ((isValidHatConfig_def _).mpr ⟨?_, ?_⟩),
        fun a b => hD _ (Finset.mem_compl.mp (eSc a).2) _⟩
      · intro a
        exact (hatLeftCheck_ne_zero_iff _).mpr
          ((vertexProfile_of_subset_equiv eTc (x (eSc a).1) (fun b => x (eSc a).1 (eTc b).1)
            (fun _ => rfl) (fun j hj => hC _ (Finset.mem_compl.mp (eSc a).2) j
              (by simpa [Tc, Finset.mem_compl] using hj))).mp
            (hxV.left_vertex_cases (eSc a).1))
      · intro b; rw [hatRightCheck_def]
        exact (hatLeftCheck_ne_zero_iff _).mpr
          ((vertexProfile_of_subset_equiv eSc (fun i => x i (eTc b).1)
            (fun a => x (eSc a).1 (eTc b).1) (fun _ => rfl)
            (fun i hi => hB i (by simpa [Sc, Finset.mem_compl] using hi) _
              (Finset.mem_compl.mp (eTc b).2))).mp
            (hxV.right_vertex_cases (eTc b).1))
    refine ⟨(y, z₁, z₂), Finset.mem_product.mpr ⟨hy_mem, Finset.mem_product.mpr
      ⟨hz_mem x₁ hv1 hL1 hR1, hz_mem x₂ hv2 hL2 hR2⟩⟩, Prod.ext ?_ ?_⟩
    · funext i j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ T
      · simp [glue, y, hi, hj]
      · simp [glue, hi, hj, h1B i hi j hj]
      · simp [glue, hi, hj, h1C i hi j hj]
      · simp [glue, z₁, hi, hj]
    · funext i j
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ T
      · simp only [glue, y, hi, hj, ↓reduceDIte, Equiv.apply_symm_apply]
        rcases h1A i hi j with h10 | h00
        · rw [h10, (hsame i j).mp h10]
        · have h2n10 : x₂ i j ≠ (1, 0) := fun h => by
            have := (hsame i j).mpr h; simp [h00] at this
          rw [h00, (h2A i hi j).resolve_left h2n10]
      · simp [glue, hi, hj, h2B i hi j hj]
      · simp [glue, hi, hj, h2C i hi j hj]
      · simp [glue, z₂, hi, hj]

/-- Theorem 1, Part 2 (`thm:double:cover:allone`):
$Z_{\mathrm{B},2}^2(\mathsf{N}_{\mathrm{DE}}(\mathbf{1}_n)) =
\sum_{k=0}^{n} \binom{n}{k}^2 \Psi_k(0, 1, 1/2) \Psi_{n-k}^2(1, 1, 1/2)$. -/
theorem thm_double_cover_allone_ZB2 (n : ℕ) :
    denfgBethe2PartitionSumSq (allOneMatrix n ℂ) =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) ^ 2) * PsiFun k 0 1 (1 / 2) * (PsiFun (n - k) 1 1 (1 / 2)) ^ 2 := by
  classical
  rw [denfgBethe2PartitionSumSq_eq_double_sum]
  have havg :
      ((2 : ℝ)⁻¹) ^ (n ^ 2) *
        (∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n,
          ∑ c : Fin n → Fin n → Bool,
            hatNfgGlobal c (allOneMatrix n ℂ) x₁ *
              star (hatNfgGlobal c (allOneMatrix n ℂ) x₂)).re =
      (∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n,
        hatConfigPairAvg (allOneMatrix n ℂ) x₁ x₂).re := by
    have hpull :
        ((2 : ℂ)⁻¹) ^ (n ^ 2) *
          (∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n,
            ∑ c : Fin n → Fin n → Bool,
              hatNfgGlobal c (allOneMatrix n ℂ) x₁ *
                star (hatNfgGlobal c (allOneMatrix n ℂ) x₂)) =
        ∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n,
          hatConfigPairAvg (allOneMatrix n ℂ) x₁ x₂ := by
      simp_rw [hatConfigPairAvg_def, Finset.mul_sum]
    rw [← hpull]
    have hcast : ((2 : ℂ)⁻¹) ^ (n ^ 2) = (((2 : ℝ)⁻¹ ^ (n ^ 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
  rw [havg]
  have hsum_eq :
      (∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n,
        hatConfigPairAvg (allOneMatrix n ℂ) x₁ x₂).re =
      (((validHatConfigs n ×ˢ validHatConfigs n).filter fun p =>
        ∀ i j, p.1 i j = (1, 0) ↔ p.2 i j = (1, 0)).card : ℝ) := by
    have hterm : ∀ x₁ ∈ validHatConfigs n, ∀ x₂ ∈ validHatConfigs n,
        hatConfigPairAvg (allOneMatrix n ℂ) x₁ x₂ =
          if (∀ i j, x₁ i j = (1, 0) ↔ x₂ i j = (1, 0)) then (1 : ℂ) else 0 :=
      fun x₁ hx₁ x₂ hx₂ => by
      split_ifs with hsame
      · exact hatConfigPairAvg_allOne_eq_one_of_same_one_zero
          (mem_validHatConfigs.mp hx₁) (mem_validHatConfigs.mp hx₂) hsame
      · refine hatConfigPairAvg_eq_zero_of_one_zero_diff (allOneMatrix n ℂ) ?_
        push Not at hsame; obtain ⟨i, j, hij⟩ := hsame
        exact ⟨i, j, by by_cases h1 : x₁ i j = (1, 0) <;> simp_all⟩
    calc (∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n,
            hatConfigPairAvg (allOneMatrix n ℂ) x₁ x₂).re
        = (∑ x₁ ∈ validHatConfigs n, ∑ x₂ ∈ validHatConfigs n,
            if (∀ i j, x₁ i j = (1, 0) ↔ x₂ i j = (1, 0)) then (1 : ℂ) else 0).re := by
          congr 1; exact Finset.sum_congr rfl fun x₁ hx₁ =>
            Finset.sum_congr rfl fun x₂ hx₂ => hterm x₁ hx₁ x₂ hx₂
      _ = (∑ p ∈ validHatConfigs n ×ˢ validHatConfigs n,
            if (∀ i j, p.1 i j = (1, 0) ↔ p.2 i j = (1, 0)) then (1 : ℂ) else 0).re := by
          rw [Finset.sum_product]
      _ = (((validHatConfigs n ×ˢ validHatConfigs n).filter fun p =>
            ∀ i j, p.1 i j = (1, 0) ↔ p.2 i j = (1, 0)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero,
            nsmul_eq_mul, mul_one, Complex.natCast_re]
  rw [hsum_eq]
  let P := (validHatConfigs n ×ˢ validHatConfigs n).filter fun p =>
    ∀ i j, p.1 i j = (1, 0) ↔ p.2 i j = (1, 0)
  have hP_card :
      P.card = ∑ k ∈ Finset.range (n + 1),
        (n.choose k) ^ 2 * (pureOneZeroConfigs k).card * (noOneZeroConfigs (n - k)).card ^ 2 := by
    have hfib : P.card = ∑ k ∈ Finset.range (n + 1),
        (P.filter fun p => (leftOneZeroSet p.1).card = k).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun hp => ⟨(leftOneZeroSet p.1).card,
          Nat.lt_succ_of_le (by simpa using (leftOneZeroSet p.1).card_le_univ), hp, rfl⟩,
          fun ⟨_, _, hp, _⟩ => hp⟩
      · intro k₁ _ k₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hfib]; refine Finset.sum_congr rfl fun k _ => ?_
    let Pk := P.filter fun p => (leftOneZeroSet p.1).card = k
    let pairs_k : Finset (Finset (Fin n) × Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard k) ×ˢ
      ((Finset.univ : Finset (Fin n)).powersetCard k)
    have hPk_fib : Pk.card = ∑ ST ∈ pairs_k,
        (Pk.filter fun p => leftOneZeroSet p.1 = ST.1 ∧ rightOneZeroSet p.1 = ST.2).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, pairs_k, Finset.mem_product,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨fun hp => ?_, fun ⟨_, _, hp, _, _⟩ => hp⟩
        have hp' := Finset.mem_filter.mp hp
        have hv1 : IsValidHatConfig p.1 :=
          mem_validHatConfigs.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp'.1).1).1
        exact ⟨(leftOneZeroSet p.1, rightOneZeroSet p.1),
          ⟨hp'.2, (card_leftOneZeroSet_eq_rightOneZeroSet hv1).symm.trans hp'.2⟩, hp, rfl, rfl⟩
      · intro ST₁ _ ST₂ _ hne
        exact Finset.disjoint_left.mpr fun p h1 h2 => by
          have ⟨a1, b1⟩ := (Finset.mem_filter.mp h1).2
          have ⟨a2, b2⟩ := (Finset.mem_filter.mp h2).2
          exact hne (Prod.ext (a1.symm.trans a2) (b1.symm.trans b2))
    rw [hPk_fib]
    have hconst : ∀ ST ∈ pairs_k,
        (Pk.filter fun p => leftOneZeroSet p.1 = ST.1 ∧ rightOneZeroSet p.1 = ST.2).card =
        (pureOneZeroConfigs k).card * (noOneZeroConfigs (n - k)).card ^ 2 := by
      rintro ⟨S, T⟩ hST
      simp only [pairs_k, Finset.mem_product, Finset.mem_powersetCard, Finset.subset_univ,
        true_and] at hST
      rw [← block_embed_card S T hST.1 hST.2]
      congr 1; ext p; simp only [Pk, P, Finset.mem_filter]
      exact ⟨fun ⟨⟨⟨hmem, hsame⟩, _⟩, hL, hR⟩ => ⟨hmem, hL, hR, hsame⟩,
             fun ⟨hmem, hL, hR, hsame⟩ => ⟨⟨⟨hmem, hsame⟩, hL ▸ hST.1⟩, hL, hR⟩⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hcard_pairs : pairs_k.card = (n.choose k) ^ 2 := by
      simp [pairs_k, Finset.card_product, Finset.card_powersetCard, sq]
    rw [hcard_pairs, mul_assoc]
  rw [hP_card, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast; rw [card_pureOneZeroConfigs_eq_PsiFun, card_noOneZeroConfigs_eq_PsiFun]

end

end Papers.arxiv_2601_18232
