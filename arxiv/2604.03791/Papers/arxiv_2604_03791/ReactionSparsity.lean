module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Sadatoshi, Antonis
   Papachristodoulou, Yutaka Hori, "Acceleration of Moment Bound Optimization for Stochastic
   Chemical Reactions Using Reaction-wise Sparsity of Moment Equations", arXiv:2604.03791,
   https://arxiv.org/abs/2604.03791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_03791.Defs

/-!
# Reaction-wise Sparsity of Moment Equations and Monomial Partitions

Formalizes Section 3, Remarks 1–3, and Appendices A–B of Sadatoshi, Papachristodoulou, and Hori
(`arXiv:2604.03791`) under standard Lean axioms:

1. **Reaction-wise moment exponent set $\Xi_i$** (`reactionMomentExponents`, Eq. 9) and its
   explicit coordinate characterization (`mem_reactionMomentExponents_iff`).
2. **Theorem 2 (`thm:seiseikou`, Eq. 9)**: vanishing of `(R.genPoly α).coeff η` outside
   `reactionMomentExponents R μ` (`coeff_genPoly_eq_zero_of_not_mem`), existence of a degree-`≤ μ`
   witness `α` for every `η ∈ reactionMomentExponents R μ` when `R.rate ≠ 0`, `R.stoich ≠ 0`, and
   `1 ≤ μ` (`exists_coeff_genPoly_ne_zero_of_mem`), and their combined equivalence
   (`mem_reactionMomentExponents_iff_exists_coeff_genPoly_ne_zero`).
3. **Constructive moment-matrix partition $\Phi_i, \bar{\Phi}_i$** (`phiIndex`, `phiSet`,
   `phiBarSet`, Appendix A Eq. 27): quadratic exclusion
   (`not_mem_reactionMomentExponents_of_mem_phiBarSet`, Eq. 10) and inclusion-maximality
   (`phiBarSet_maximal`).
4. **Constructive localizing-matrix partition $\Omega_i^{(k)}, \bar{\Omega}_i^{(k)}$**
   (`propDivSet`, `lambdaKappaSet`, `omegaSet`, `omegaBarSet`, Appendix B Eq. 28): localizing
   exclusion (`not_mem_reactionMomentExponents_of_mem_omegaBarSet`, Eq. 11) and
   inclusion-maximality (`omegaBarSet_maximal`).
5. **Remarks 1, 2, and 3**: cross-moment sparsity and partition block-count bound
   `p_i ≤ p_{i1} + p_{i2}` (Remark 1, Eq. 17), additive propensity splitting for reactions
   sharing a stoichiometric vector (Remark 2), and the clique-merging block size `cliqueMergeSize`
   (Remark 3).
-/

public section

open scoped BigOperators
open MvPolynomial Optimization.SumOfSquares

namespace Papers.arxiv_2604_03791

private lemma eq_mk_zerothOrder {σ : Type*} {R : ElementaryReaction σ} (h : R.kind = .zerothOrder) :
    R = { kind := .zerothOrder, rate := R.rate, stoich := R.stoich } := by
  cases R; dsimp only at h; subst h; rfl

private lemma eq_mk_unimolecular {σ : Type*} {R : ElementaryReaction σ} {j : σ}
    (h : R.kind = .unimolecular j) :
    R = { kind := .unimolecular j, rate := R.rate, stoich := R.stoich } := by
  cases R; dsimp only at h; subst h; rfl

private lemma eq_mk_homoBimolecular {σ : Type*} {R : ElementaryReaction σ} {j : σ}
    (h : R.kind = .homoBimolecular j) :
    R = { kind := .homoBimolecular j, rate := R.rate, stoich := R.stoich } := by
  cases R; dsimp only at h; subst h; rfl

private lemma eq_mk_heteroBimolecular {σ : Type*} {R : ElementaryReaction σ} {j k : σ}
    {hjk : j ≠ k} (h : R.kind = .heteroBimolecular j k hjk) :
    R = { kind := .heteroBimolecular j k hjk, rate := R.rate, stoich := R.stoich } := by
  cases R; dsimp only at h; subst h; rfl

/-! ### 1. Reaction-wise moment exponent set $\Xi_i$ (Eq. 9) -/

section ReactionMomentExponents

variable {σ : Type*}

private lemma degree_eq_sum [Fintype σ] (α : σ →₀ ℕ) : α.degree = ∑ j : σ, α j := by
  rw [Finsupp.degree_apply]
  exact Finset.sum_subset (Finset.subset_univ α.support) fun j _ hj ↦
    Finsupp.notMem_support_iff.mp hj

private lemma apply_le_degree (α : σ →₀ ℕ) (j : σ) : α j ≤ α.degree := by
  classical
  rw [Finsupp.degree_apply]
  by_cases hj : j ∈ α.support
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
  · simp [Finsupp.notMem_support_iff.mp hj]

private lemma add_apply_le_degree (α : σ →₀ ℕ) {j l : σ} (hjl : j ≠ l) :
    α j + α l ≤ α.degree := by
  classical
  rw [Finsupp.degree_apply]
  by_cases hj : j ∈ α.support
  · by_cases hl : l ∈ α.support
    · exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) hj hl hjl
    · rw [Finsupp.notMem_support_iff.mp hl, add_zero]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj
  · rw [Finsupp.notMem_support_iff.mp hj, zero_add]
    by_cases hl : l ∈ α.support
    · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hl
    · simp [Finsupp.notMem_support_iff.mp hl]

private lemma sum_sub_single_eq [Fintype σ] (α : σ →₀ ℕ) (j : σ) (c : ℕ) :
    (∑ l : σ, (α l - (Finsupp.single j c) l)) = α.degree - min (α j) c := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have herase : (∑ l ∈ Finset.univ.erase j, (α l - (Finsupp.single j c) l)) =
      ∑ l ∈ Finset.univ.erase j, α l :=
    Finset.sum_congr rfl fun l hl ↦ by
      simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hl).1]
  have hdeg : α j + ∑ l ∈ Finset.univ.erase j, α l = α.degree := by
    rw [degree_eq_sum, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  rw [herase, Finsupp.single_eq_same]; omega

private lemma sum_sub_two_singles_le [Fintype σ] (α : σ →₀ ℕ) {j l : σ}
    (hjl : j ≠ l) (hj : 1 ≤ α j) (hl : 1 ≤ α l) :
    (∑ r : σ, (α r - (Finsupp.single j (1 : ℕ) + Finsupp.single l (1 : ℕ)) r)) ≤
      α.degree - 2 := by
  classical
  have hj_mem : j ∈ Finset.univ := Finset.mem_univ j
  have hl_mem : l ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjl.symm, Finset.mem_univ l⟩
  have hdeg : α j + (α l + ∑ r ∈ (Finset.univ.erase j).erase l, α r) = α.degree := by
    rw [degree_eq_sum, ← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hl_mem]
  rw [← Finset.add_sum_erase _ _ hj_mem, ← Finset.add_sum_erase _ _ hl_mem]
  have herase : (∑ r ∈ (Finset.univ.erase j).erase l,
      (α r - (Finsupp.single j (1 : ℕ) + Finsupp.single l (1 : ℕ)) r)) =
      ∑ r ∈ (Finset.univ.erase j).erase l, α r :=
    Finset.sum_congr rfl fun r hr ↦ by
      simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1,
        Finsupp.single_eq_of_ne (Finset.mem_erase.mp hr).1]
  rw [herase]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hjl,
    Finsupp.single_eq_of_ne hjl.symm]; omega

/-- The set $\Xi_i$ of multi-index exponents $\bm{\eta} = \bm{\beta} + \bm{\gamma}$ of moments
$\mathbb{E}[\bm{x}^{\bm{\eta}}]$ appearing in the $i$-th reaction's moment equation up to
truncation order $\mu$ (Theorem 2, Eq. 9). -/
def reactionMomentExponents [DecidableEq σ] (R : ElementaryReaction σ) (μ : ℕ) : Set (σ →₀ ℕ) :=
  {η | ∃ β γ : σ →₀ ℕ, η = β + γ ∧ β.degree ≤ μ - 1 ∧
    (∀ j ∈ R.reactantSet, 1 ≤ γ j ∧ γ j ≤ R.maxDegreeIndex j) ∧
    (∀ j ∉ R.reactantSet, γ j = 0)}

/-- Explicit quantifier-free characterization of membership in `reactionMomentExponents R μ`
over a finite species set. -/
theorem mem_reactionMomentExponents_iff [Fintype σ] [DecidableEq σ]
    (R : ElementaryReaction σ) (μ : ℕ) (η : σ →₀ ℕ) :
    η ∈ reactionMomentExponents R μ ↔
      (∀ j ∈ R.reactantSet, 1 ≤ η j) ∧ (∑ j : σ, (η j - R.maxDegreeIndex j)) ≤ μ - 1 := by
  constructor
  · rintro ⟨β, γ, rfl, hβ, hγ_in, hγ_out⟩
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have h1 := (hγ_in j hj).1; simp only [Finsupp.add_apply]; omega
    · calc
        ∑ j : σ, ((β + γ) j - R.maxDegreeIndex j) ≤ ∑ j : σ, β j :=
          Finset.sum_le_sum fun j _ ↦ by
            simp only [Finsupp.add_apply]
            by_cases hj : j ∈ R.reactantSet
            · have h2 := (hγ_in j hj).2; omega
            · have h0 := hγ_out j hj; omega
        _ = β.degree := (degree_eq_sum β).symm
        _ ≤ μ - 1 := hβ
  · rintro ⟨hη_pos, hη_deg⟩
    let γ : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ min (η j) (R.maxDegreeIndex j)
    have hγ : ∀ j : σ, γ j = min (η j) (R.maxDegreeIndex j) := fun j ↦ by simp [γ]
    refine ⟨η - γ, γ, ?_, ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, hγ]; omega
    · rw [degree_eq_sum]
      have hterm : ∀ j : σ, (η - γ) j = η j - R.maxDegreeIndex j := fun j ↦ by
        simp only [Finsupp.tsub_apply, hγ]; omega
      simp_rw [hterm]; exact hη_deg
    · have hd1 := (R.one_le_maxDegreeIndex_iff_mem_reactantSet j).mpr hj
      have hη1 := hη_pos j hj; rw [hγ]; omega
    · have hd0 := R.maxDegreeIndex_eq_zero_of_not_mem_reactantSet hj; rw [hγ, hd0]; omega

end ReactionMomentExponents

/-! ### 2. Theorem 2 (`thm:seiseikou`, Eq. 9): Characterizing active moments -/

section Theorem2

variable {σ : Type*}

private noncomputable def binomialShiftCoeff (s : σ → ℤ) (j : σ) (e m : ℕ) : ℝ :=
  (s j : ℝ) ^ (e - m) * (e.choose m : ℝ)

private lemma coeff_sub_apply (p q : MvPolynomial σ ℝ) (β : σ →₀ ℕ) :
    (p - q).coeff β = p.coeff β - q.coeff β := LinearMap.map_sub (lcoeff ℝ β) p q

private lemma pow_X_add_C_eq_sum (s : σ → ℤ) (j : σ) (e : ℕ) :
    (X j + C (s j : ℝ)) ^ e =
      ∑ m ∈ Finset.range (e + 1), monomial (Finsupp.single j m) (binomialShiftCoeff s j e m) := by
  classical
  rw [add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← C_pow, X_pow_eq_monomial, C_apply, monomial_mul_monomial, add_zero, one_mul,
    ← map_natCast C (e.choose m), C_apply, monomial_mul_monomial, add_zero, binomialShiftCoeff]

private lemma prod_monomial_finset {ι : Type*} (s : Finset ι) (e : ι → σ →₀ ℕ) (c : ι → ℝ) :
    ∏ i ∈ s, monomial (e i) (c i) = monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha, ih,
      monomial_mul_monomial]

private lemma shiftedMonomial_eq_sum [DecidableEq σ] (R : ElementaryReaction σ) (α : σ →₀ ℕ) :
    R.shiftedMonomial α =
      ∑ f : ∀ j : α.support, Finset.range (α j.1 + 1),
        monomial (∑ j ∈ α.support.attach, Finsupp.single j.1 (f j).1)
          (∏ j ∈ α.support.attach, binomialShiftCoeff R.stoich j.1 (α j.1) (f j).1) := by
  classical
  change aeval (fun j ↦ X j + C (R.stoich j : ℝ)) (monomial α 1) = _
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod]
  simp_rw [pow_X_add_C_eq_sum]
  rw [← Finset.prod_attach α.support
    (fun j ↦ ∑ m ∈ Finset.range (α j + 1),
      monomial (Finsupp.single j m) (binomialShiftCoeff R.stoich j (α j) m)),
    ← Finset.univ_eq_attach]
  conv_lhs =>
    arg 2; ext x
    rw [← Finset.sum_coe_sort (Finset.range (α x.1 + 1))
      (fun m ↦ monomial (Finsupp.single x.1 m) (binomialShiftCoeff R.stoich x.1 (α x.1) m))]
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun f _ ↦ prod_monomial_finset Finset.univ
    (fun j ↦ Finsupp.single j.1 (f j).1) (fun j ↦ binomialShiftCoeff R.stoich j.1 (α j.1) (f j).1)

private lemma sum_single_attach_apply [DecidableEq σ] (s : Finset σ) (g : ∀ _ : s, ℕ) (x : σ) :
    (∑ j ∈ s.attach, Finsupp.single j.1 (g j)) x = if hx : x ∈ s then g ⟨x, hx⟩ else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]), Finsupp.add_apply,
      Finset.sum_image (fun x _ y _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)), ih]
    by_cases hxa : x = a
    · subst hxa; simp [dite_eq_right_iff.mpr fun h ↦ absurd h ha]
    · simp [Finsupp.single_eq_of_ne hxa, hxa]

private lemma coeff_shiftedMonomial (R : ElementaryReaction σ) (α β : σ →₀ ℕ)
    [Decidable (∀ j, β j ≤ α j)] :
    (R.shiftedMonomial α).coeff β =
      if ∀ j, β j ≤ α j then ∏ j ∈ α.support, binomialShiftCoeff R.stoich j (α j) (β j) else 0 := by
  classical
  change (lcoeff ℝ β) (R.shiftedMonomial α) = _
  rw [shiftedMonomial_eq_sum, map_sum]; simp only [lcoeff_apply, coeff_monomial]
  split_ifs with hle
  · let f₀ : ∀ j : α.support, Finset.range (α j.1 + 1) :=
      fun j ↦ ⟨β j.1, Finset.mem_range.mpr (Nat.lt_succ_of_le (hle j.1))⟩
    have hf₀_eq : (∑ j ∈ α.support.attach, Finsupp.single j.1 (f₀ j).1) = β := by
      ext x; rw [sum_single_attach_apply]; split_ifs with hx
      · rfl
      · have hα0 : α x = 0 := Finsupp.notMem_support_iff.mp hx; have hβle := hle x; omega
    rw [Finset.sum_eq_single f₀]
    · simp only [hf₀_eq, ↓reduceIte, f₀]
      exact Finset.prod_attach α.support (fun j ↦ binomialShiftCoeff R.stoich j (α j) (β j))
    · intro f _ hfne
      rw [ite_eq_right_iff]; intro hfeq; exfalso; apply hfne; ext j
      have hval := congrArg (fun g : σ →₀ ℕ ↦ g j.1) (hfeq.trans hf₀_eq.symm)
      rw [sum_single_attach_apply, sum_single_attach_apply] at hval
      simp only [j.2, ↓reduceDIte] at hval; exact hval
    · intro hnot; exact absurd (Finset.mem_univ f₀) hnot
  · refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [ite_eq_right_iff]; intro hfeq; exfalso; apply hle; intro j
    have hval := congrArg (fun g : σ →₀ ℕ ↦ g j) hfeq
    rw [sum_single_attach_apply] at hval; split_ifs at hval with hj
    · rw [← hval]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (f ⟨j, hj⟩).2)
    · rw [← hval]; exact Nat.zero_le _

private lemma coeff_shiftedMonomial_sub_ne_zero (R : ElementaryReaction σ)
    {α β : σ →₀ ℕ} (h : (R.shiftedMonomial α - monomial α 1).coeff β ≠ 0) :
    (∀ j, β j ≤ α j) ∧ β ≠ α := by
  classical
  rw [coeff_sub_apply, coeff_shiftedMonomial, coeff_monomial] at h
  by_cases hle : ∀ j, β j ≤ α j
  · by_cases hαβ : α = β
    · subst hαβ
      have hprod : (∏ j ∈ α.support, binomialShiftCoeff R.stoich j (α j) (α j)) = 1 :=
        Finset.prod_eq_one fun j _ ↦ by simp [binomialShiftCoeff]
      simp [hprod] at h
    · exact ⟨hle, Ne.symm hαβ⟩
  · by_cases hαβ : α = β
    · subst hαβ; exact absurd (fun _ ↦ le_rfl) hle
    · simp [hle, hαβ] at h

private lemma degree_lt_of_le_of_ne {α β : σ →₀ ℕ}
    (hle : ∀ j, β j ≤ α j) (hne : β ≠ α) : β.degree < α.degree := by
  classical
  have hex : ∃ j, β j < α j := by
    by_contra hall; push Not at hall
    exact hne (Finsupp.ext fun j ↦ Nat.le_antisymm (hle j) (hall j))
  rcases hex with ⟨j₀, hj₀⟩
  have hsub : β.support ⊆ α.support := fun j hj ↦
    Finsupp.mem_support_iff.mpr (by have := Finsupp.mem_support_iff.mp hj; have := hle j; omega)
  rw [Finsupp.degree_apply, Finsupp.degree_apply]
  exact lt_of_le_of_lt (Finset.sum_le_sum_of_subset hsub)
    (Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨j₀, Finsupp.mem_support_iff.mpr (by omega), hj₀⟩)

private lemma monomial_mul_X_eq (α : σ →₀ ℕ) (r : ℝ) (j : σ) :
    monomial α r * X j = monomial (α + Finsupp.single j 1) r := by
  classical
  have hX : (X j : MvPolynomial σ ℝ) = monomial (Finsupp.single j 1) 1 := by
    rw [← pow_one (X j : MvPolynomial σ ℝ), X_pow_eq_monomial]
  rw [hX, monomial_mul_monomial, mul_one]

private lemma homoBimolecular_propensity_eq (j : σ) (rate : ℝ) (stoich : σ → ℤ) :
    ({ kind := .homoBimolecular j, rate := rate, stoich := stoich } :
      ElementaryReaction σ).propensity =
      monomial (Finsupp.single j 2) (rate / 2) - monomial (Finsupp.single j 1) (rate / 2) := by
  classical
  have hring : C (rate / 2) * (X j * (X j - 1)) =
      (C (rate / 2) * X j) * X j - C (rate / 2) * X j := by ring
  rw [ElementaryReaction.propensity_homoBimolecular, hring, C_mul_X_eq_monomial,
    monomial_mul_X_eq, ← Finsupp.single_add]

private lemma heteroBimolecular_propensity_eq (j k : σ) (hjk : j ≠ k)
    (rate : ℝ) (stoich : σ → ℤ) :
    ({ kind := .heteroBimolecular j k hjk, rate := rate, stoich := stoich } :
      ElementaryReaction σ).propensity =
      monomial (Finsupp.single j 1 + Finsupp.single k 1) rate := by
  classical
  rw [ElementaryReaction.propensity_heteroBimolecular, ← mul_assoc,
    C_mul_X_eq_monomial, monomial_mul_X_eq]

private lemma coeff_propensity_ne_zero [DecidableEq σ] (R : ElementaryReaction σ) {γ : σ →₀ ℕ}
    (h : R.propensity.coeff γ ≠ 0) :
    (∀ j ∈ R.reactantSet, 1 ≤ γ j ∧ γ j ≤ R.maxDegreeIndex j) ∧
    (∀ j ∉ R.reactantSet, γ j = 0) := by
  classical
  cases R with
  | mk kind rate stoich =>
    cases kind with
    | zerothOrder =>
      simp only [ElementaryReaction.propensity_zerothOrder, coeff_C] at h
      split_ifs at h with hγ
      · subst hγ; simp
      · exact absurd rfl h
    | unimolecular j =>
      rw [ElementaryReaction.propensity_unimolecular, C_mul_X_eq_monomial, coeff_monomial] at h
      split_ifs at h with hγ
      · subst hγ
        refine ⟨by simp, fun l hl ↦ ?_⟩
        simp only [ElementaryReaction.reactantSet_unimolecular, Finset.mem_singleton] at hl
        exact Finsupp.single_eq_of_ne hl
      · exact absurd rfl h
    | homoBimolecular j =>
      rw [homoBimolecular_propensity_eq, coeff_sub_apply, coeff_monomial, coeff_monomial] at h
      split_ifs at h with h2 h1 h1'
      · have h12 := congrArg (fun g : σ →₀ ℕ ↦ g j) (h2.trans h1.symm); simp at h12
      · subst h2
        refine ⟨by simp, fun l hl ↦ ?_⟩
        simp only [ElementaryReaction.reactantSet_homoBimolecular, Finset.mem_singleton] at hl
        exact Finsupp.single_eq_of_ne hl
      · subst h1'
        refine ⟨by simp, fun l hl ↦ ?_⟩
        simp only [ElementaryReaction.reactantSet_homoBimolecular, Finset.mem_singleton] at hl
        exact Finsupp.single_eq_of_ne hl
      · simp at h
    | heteroBimolecular j k hjk =>
      rw [heteroBimolecular_propensity_eq, coeff_monomial] at h
      split_ifs at h with hγ
      · subst hγ
        refine ⟨?_, fun l hl ↦ ?_⟩
        · simp [Finsupp.single_eq_of_ne hjk, Finsupp.single_eq_of_ne hjk.symm]
        · simp only [ElementaryReaction.reactantSet_heteroBimolecular, Finset.mem_insert,
            Finset.mem_singleton, not_or] at hl
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hl.1,
            Finsupp.single_eq_of_ne hl.2, add_zero]
      · exact absurd rfl h

/-- **Theorem 2 (`thm:seiseikou`, Eq. 9), necessity direction**: for any reaction `R`, any
multi-index `α` with `|α| ≤ μ`, and any `η ∉ reactionMomentExponents R μ`, the coefficient
of `x^η` in the moment-equation generator polynomial `R.genPoly α` is zero. -/
theorem coeff_genPoly_eq_zero_of_not_mem [DecidableEq σ] (R : ElementaryReaction σ)
    {μ : ℕ} {α : σ →₀ ℕ} (hα : α.degree ≤ μ) {η : σ →₀ ℕ}
    (hη : η ∉ reactionMomentExponents R μ) : (R.genPoly α).coeff η = 0 := by
  classical
  rw [ElementaryReaction.genPoly_def, coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  by_cases hp : (R.shiftedMonomial α - monomial α 1).coeff x.1 = 0
  · rw [hp, zero_mul]
  · by_cases hq : R.propensity.coeff x.2 = 0
    · rw [hq, mul_zero]
    · exfalso; apply hη
      obtain ⟨hle, hne⟩ := coeff_shiftedMonomial_sub_ne_zero R hp
      have hlt := degree_lt_of_le_of_ne hle hne
      obtain ⟨hγ_in, hγ_out⟩ := coeff_propensity_ne_zero R hq
      exact ⟨x.1, x.2, (Finset.mem_antidiagonal.mp hx).symm, by omega, hγ_in, hγ_out⟩

private lemma coeff_shiftedMonomial_sub_add_single
    (R : ElementaryReaction σ) (β : σ →₀ ℕ) (s₀ : σ) :
    (R.shiftedMonomial (β + Finsupp.single s₀ (1 : ℕ)) -
      monomial (β + Finsupp.single s₀ (1 : ℕ)) 1).coeff β =
      (R.stoich s₀ : ℝ) * ((β s₀ + 1 : ℕ) : ℝ) := by
  classical
  have hle : ∀ j, β j ≤ (β + Finsupp.single s₀ (1 : ℕ)) j := fun j ↦ by
    simp only [Finsupp.add_apply]; omega
  have hne : β + Finsupp.single s₀ (1 : ℕ) ≠ β := fun heq ↦ by
    have h0 := congrArg (fun g : σ →₀ ℕ ↦ g s₀) heq; simp at h0
  rw [coeff_sub_apply, coeff_shiftedMonomial, ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
    coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), sub_zero,
    ← Finset.mul_prod_erase _ _
      (Finsupp.mem_support_iff.mpr (by simp) : s₀ ∈ (β + Finsupp.single s₀ (1 : ℕ)).support)]
  have hrest : (∏ j ∈ (β + Finsupp.single s₀ (1 : ℕ)).support.erase s₀,
      binomialShiftCoeff R.stoich j ((β + Finsupp.single s₀ (1 : ℕ)) j) (β j)) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp [binomialShiftCoeff, Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1]
  rw [hrest, mul_one, binomialShiftCoeff]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_sub_cancel_left, pow_one,
    Nat.choose_succ_self_right]

private lemma coeff_mul_monomial_of_not_le (p : MvPolynomial σ ℝ)
    {s η : σ →₀ ℕ} (r : ℝ) (hnot : ¬ s ≤ η) : (p * monomial s r).coeff η = 0 := by
  classical
  rw [coeff_mul]; refine Finset.sum_eq_zero fun x hx ↦ ?_; rw [coeff_monomial]
  split_ifs with heq
  · subst heq; exfalso; apply hnot; rw [← Finset.mem_antidiagonal.mp hx]; exact le_add_self
  · rw [mul_zero]

private lemma homoBimolecular_gamma_cases [DecidableEq σ] {R : ElementaryReaction σ}
    {j : σ} (hkind : R.kind = .homoBimolecular j) {γ : σ →₀ ℕ}
    (hγ_in : ∀ l ∈ R.reactantSet, 1 ≤ γ l ∧ γ l ≤ R.maxDegreeIndex l)
    (hγ_out : ∀ l ∉ R.reactantSet, γ l = 0) :
    γ = Finsupp.single j 1 ∨ γ = Finsupp.single j 2 := by
  rw [eq_mk_homoBimolecular hkind] at hγ_in hγ_out
  have h1 := hγ_in j (by simp); simp at h1
  rcases (show γ j = 1 ∨ γ j = 2 by omega) with hv | hv
  · left; ext l; by_cases hlj : l = j
    · subst hlj; simp [hv]
    · simp [hγ_out l (by simp [hlj]), Finsupp.single_eq_of_ne hlj]
  · right; ext l; by_cases hlj : l = j
    · subst hlj; simp [hv]
    · simp [hγ_out l (by simp [hlj]), Finsupp.single_eq_of_ne hlj]

private lemma exists_coeff_genPoly_ne_zero_of_split [DecidableEq σ]
    {R : ElementaryReaction σ} (hrate : R.rate ≠ 0) (hstoich : R.stoich ≠ 0)
    {μ : ℕ} (hμ : 1 ≤ μ) {β γ : σ →₀ ℕ} (hβ : β.degree ≤ μ - 1)
    (hγ_in : ∀ j ∈ R.reactantSet, 1 ≤ γ j ∧ γ j ≤ R.maxDegreeIndex j)
    (hγ_out : ∀ j ∉ R.reactantSet, γ j = 0)
    (hhomo : ∀ j : σ, R.kind = .homoBimolecular j → γ = Finsupp.single j 1 → β j = 0) :
    ∃ α : BoundedDegreeIndex σ μ, (R.genPoly α.1).coeff (β + γ) ≠ 0 := by
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : σ, R.stoich s₀ ≠ 0 := Function.ne_iff.mp hstoich
  let α₀ : σ →₀ ℕ := β + Finsupp.single s₀ (1 : ℕ)
  refine ⟨⟨α₀, by rw [map_add, Finsupp.degree_single]; omega⟩, ?_⟩
  let Δ := R.shiftedMonomial α₀ - monomial α₀ 1
  have hΔβ : Δ.coeff β ≠ 0 := by
    rw [coeff_shiftedMonomial_sub_add_single]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hs₀) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  rw [ElementaryReaction.genPoly_def]
  rcases hkind : R.kind with _ | j | j | ⟨j, k, hjk⟩
  · have hR := eq_mk_zerothOrder hkind
    have hγ0 : γ = 0 := Finsupp.ext fun l ↦ hγ_out l (by rw [hR]; simp)
    rw [hγ0, add_zero, show R.propensity = C R.rate by rw [hR]; simp,
      mul_comm, C_mul', coeff_smul, smul_eq_mul]
    exact mul_ne_zero hrate hΔβ
  · have hR := eq_mk_unimolecular hkind
    have hγj : γ = Finsupp.single j 1 := by
      ext l; by_cases hlj : l = j
      · subst hlj; have h1 := hγ_in l (by rw [hR]; simp); rw [hR] at h1; simp at h1
        simp [show γ l = 1 by omega]
      · simp [hγ_out l (by rw [hR]; simp [hlj]), Finsupp.single_eq_of_ne hlj]
    rw [hγj, show R.propensity = C R.rate * X j by rw [hR]; simp,
      C_mul_X_eq_monomial, coeff_mul_monomial]
    exact mul_ne_zero hΔβ hrate
  · have hR := eq_mk_homoBimolecular hkind
    rw [show R.propensity = monomial (Finsupp.single j 2) (R.rate / 2) -
        monomial (Finsupp.single j 1) (R.rate / 2) by rw [hR, homoBimolecular_propensity_eq],
      mul_sub, coeff_sub_apply]
    rcases homoBimolecular_gamma_cases hkind hγ_in hγ_out with hγ1 | rfl
    · have hβj0 : β j = 0 := hhomo j hkind hγ1; subst hγ1
      have hnot2 : ¬ (Finsupp.single j 2 ≤ β + Finsupp.single j 1) := fun hle ↦ by
        have h0 := hle j; simp [hβj0] at h0
      rw [coeff_mul_monomial_of_not_le _ _ hnot2, coeff_mul_monomial, zero_sub, neg_ne_zero]
      exact mul_ne_zero hΔβ (div_ne_zero hrate two_ne_zero)
    · have h2eq : β + Finsupp.single j 2 = (β + Finsupp.single j 1) + Finsupp.single j 1 := by
        rw [add_assoc, ← Finsupp.single_add]
      have hΔ_hi : Δ.coeff (β + Finsupp.single j 1) = 0 := by
        by_contra hne0; obtain ⟨hle, hne⟩ := coeff_shiftedMonomial_sub_ne_zero R hne0
        have hlt := degree_lt_of_le_of_ne hle hne; simp [α₀] at hlt
      rw [coeff_mul_monomial, h2eq, coeff_mul_monomial, hΔ_hi, zero_mul, sub_zero]
      exact mul_ne_zero hΔβ (div_ne_zero hrate two_ne_zero)
  · have hR := eq_mk_heteroBimolecular hkind
    have hγjk : γ = Finsupp.single j 1 + Finsupp.single k 1 := by
      ext l; by_cases hlj : l = j
      · subst hlj; have h1 := hγ_in l (by rw [hR]; simp); rw [hR] at h1
        simp [Finsupp.single_eq_of_ne hjk] at h1
        simp [Finsupp.single_eq_of_ne hjk, show γ l = 1 by omega]
      · by_cases hlk : l = k
        · subst hlk; have h1 := hγ_in l (by rw [hR]; simp); rw [hR] at h1
          simp [Finsupp.single_eq_of_ne hjk.symm] at h1
          simp [Finsupp.single_eq_of_ne hjk.symm, show γ l = 1 by omega]
        · simp [hγ_out l (by rw [hR]; simp [hlj, hlk]),
            Finsupp.single_eq_of_ne hlj, Finsupp.single_eq_of_ne hlk]
    rw [hγjk, show R.propensity = monomial (Finsupp.single j 1 + Finsupp.single k 1) R.rate by
      rw [hR, heteroBimolecular_propensity_eq], coeff_mul_monomial]
    exact mul_ne_zero hΔβ hrate

/-- **Theorem 2 (`thm:seiseikou`, Eq. 9), sufficiency direction**: whenever `R.rate ≠ 0`,
`R.stoich ≠ 0`, and `1 ≤ μ`, every exponent `η ∈ reactionMomentExponents R μ` appears with a
nonzero coefficient in `R.genPoly α.1` for some `α : BoundedDegreeIndex σ μ`. -/
theorem exists_coeff_genPoly_ne_zero_of_mem [DecidableEq σ]
    {R : ElementaryReaction σ} (hrate : R.rate ≠ 0) (hstoich : R.stoich ≠ 0)
    {μ : ℕ} (hμ : 1 ≤ μ) {η : σ →₀ ℕ} (hη : η ∈ reactionMomentExponents R μ) :
    ∃ α : BoundedDegreeIndex σ μ, (R.genPoly α.1).coeff η ≠ 0 := by
  obtain ⟨β, γ, rfl, hβ, hγ_in, hγ_out⟩ := hη
  rcases hkind : R.kind with _ | j | j | ⟨j, k, _⟩
  · exact exists_coeff_genPoly_ne_zero_of_split hrate hstoich hμ hβ hγ_in hγ_out
      (fun _ hk ↦ by simp [hkind] at hk)
  · exact exists_coeff_genPoly_ne_zero_of_split hrate hstoich hμ hβ hγ_in hγ_out
      (fun _ hk ↦ by simp [hkind] at hk)
  · have htriv : ∀ j' : σ, R.kind = .homoBimolecular j' →
        Finsupp.single j 2 = Finsupp.single j' 1 → β j' = 0 := fun j' _ h12 ↦ by
      have h0 := congrArg (fun g : σ →₀ ℕ ↦ g j') h12
      by_cases hjj : j' = j
      · subst hjj; simp at h0
      · rw [Finsupp.single_eq_of_ne hjj, Finsupp.single_eq_same] at h0; omega
    rcases homoBimolecular_gamma_cases hkind hγ_in hγ_out with hγ1 | rfl
    · by_cases hβj : β j = 0
      · exact exists_coeff_genPoly_ne_zero_of_split hrate hstoich hμ hβ hγ_in hγ_out
          (fun j' hk _ ↦ by
            simp only [hkind, ElementaryReactionType.homoBimolecular.injEq] at hk
            subst hk; exact hβj)
      · let β' : σ →₀ ℕ := β - Finsupp.single j 1
        have hβ'_add : β' + Finsupp.single j 1 = β := by
          ext l; by_cases hlj : l = j
          · subst hlj; simp only [β', Finsupp.add_apply, Finsupp.tsub_apply,
              Finsupp.single_eq_same]; omega
          · simp [β', Finsupp.single_eq_of_ne hlj]
        have hβ'_deg : β'.degree ≤ μ - 1 := by
          have hdeg_eq := congrArg Finsupp.degree hβ'_add
          rw [map_add, Finsupp.degree_single] at hdeg_eq; omega
        rw [show β + γ = β' + Finsupp.single j 2 by
          rw [hγ1, ← hβ'_add, add_assoc, ← Finsupp.single_add]]
        have hR := eq_mk_homoBimolecular hkind
        exact exists_coeff_genPoly_ne_zero_of_split hrate hstoich hμ hβ'_deg
          (fun l hl ↦ by
            rw [hR] at hl ⊢
            simp only [ElementaryReaction.reactantSet_homoBimolecular, Finset.mem_singleton] at hl
            subst hl; simp)
          (fun l hl ↦ by
            rw [hR] at hl
            simp only [ElementaryReaction.reactantSet_homoBimolecular, Finset.mem_singleton] at hl
            exact Finsupp.single_eq_of_ne hl)
          (fun j' hk h12 ↦ by simp [β', htriv j' hk h12])
    · exact exists_coeff_genPoly_ne_zero_of_split hrate hstoich hμ hβ hγ_in hγ_out htriv
  · exact exists_coeff_genPoly_ne_zero_of_split hrate hstoich hμ hβ hγ_in hγ_out
      (fun _ hk ↦ by simp [hkind] at hk)

/-- **Theorem 2 (`thm:seiseikou`, Eq. 9)**: for `R.rate ≠ 0`, `R.stoich ≠ 0`, and `1 ≤ μ`, a
moment $\mathbb{E}[\bm{x}^{\bm{\eta}}]$ appears in `R.genPoly α` for some `|α| ≤ μ` if and only
if `η ∈ reactionMomentExponents R μ`. -/
theorem mem_reactionMomentExponents_iff_exists_coeff_genPoly_ne_zero [DecidableEq σ]
    {R : ElementaryReaction σ} (hrate : R.rate ≠ 0) (hstoich : R.stoich ≠ 0)
    {μ : ℕ} (hμ : 1 ≤ μ) (η : σ →₀ ℕ) :
    η ∈ reactionMomentExponents R μ ↔
      ∃ α : BoundedDegreeIndex σ μ, (R.genPoly α.1).coeff η ≠ 0 :=
  ⟨exists_coeff_genPoly_ne_zero_of_mem hrate hstoich hμ, fun ⟨α, hα⟩ ↦
    by_contra fun hnot ↦ hα (coeff_genPoly_eq_zero_of_not_mem R α.2 hnot)⟩

end Theorem2

/-! ### 3. Constructive moment-matrix partition $\Phi_i, \bar{\Phi}_i$ (Appendix A, Eqs. 10 & 27) -/

section PhiPartition

variable {σ : Type*}

/-- The multi-index $\bm{d} \in \mathbb{N}_0^\sigma$ used to define $\Phi_i$ in Appendix A
(Eq. 27): equal to `R.maxDegreeIndex` for zeroth-order, unimolecular, and homo-bimolecular
reactions, and `Finsupp.single j 1` for hetero-bimolecular reactions
$X_j + X_k \to \text{Products}$. -/
noncomputable def phiIndex (R : ElementaryReaction σ) : σ →₀ ℕ :=
  match R.kind with
  | .zerothOrder => 0
  | .unimolecular j => Finsupp.single j 1
  | .homoBimolecular j => Finsupp.single j 2
  | .heteroBimolecular j _ _ => Finsupp.single j 1

/-- The active monomial index set $\Phi_i \subseteq \mathcal{M}_{\lceil \mu / 2 \rceil}$
constructed in Appendix A (Eq. 27). -/
noncomputable def phiSet [Fintype σ] (R : ElementaryReaction σ) (μ : ℕ) :
    Finset (BoundedDegreeIndex σ (momentHalfDegree μ)) :=
  Finset.univ.filter fun β ↦
    β.1.degree ≤ (μ - 1) / 2 + ((phiIndex R).degree + 1) / 2 ∧
    ∀ l : σ, ((phiIndex R) l + 1) / 2 ≤ β.1 l ∧
      β.1 l ≤ (μ - 1) / 2 + ((phiIndex R) l + 1) / 2

/-- The inactive (zero-block) monomial index set
$\bar{\Phi}_i := \mathcal{M}_{\lceil \mu / 2 \rceil} \setminus \Phi_i$ (Eq. 10, Appendix A). -/
noncomputable def phiBarSet [Fintype σ] [DecidableEq σ] (R : ElementaryReaction σ) (μ : ℕ) :
    Finset (BoundedDegreeIndex σ (momentHalfDegree μ)) :=
  Finset.univ \ phiSet R μ

lemma mem_phiBarSet_iff [Fintype σ] [DecidableEq σ] (R : ElementaryReaction σ) (μ : ℕ)
    (z : BoundedDegreeIndex σ (momentHalfDegree μ)) :
    z ∈ phiBarSet R μ ↔ z ∉ phiSet R μ := by
  simp only [phiBarSet, Finset.mem_sdiff, Finset.mem_univ, true_and]

private lemma mem_phiSet_of_phiIndex_single [Fintype σ]
    (R : ElementaryReaction σ) {μ : ℕ} (hμ : 1 ≤ μ) {j : σ} {c : ℕ} (hc : c = 1 ∨ c = 2)
    (hphi : phiIndex R = Finsupp.single j c) (z : BoundedDegreeIndex σ (momentHalfDegree μ)) :
    z ∈ phiSet R μ ↔ 1 ≤ z.1 j := by
  have hzdeg : z.1.degree ≤ (μ + 1) / 2 := z.2
  simp only [phiSet, hphi, Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.degree_single]
  refine ⟨fun h ↦ by have h1 := (h.2 j).1; simp at h1; omega, fun h ↦ ⟨by omega, fun l ↦ ?_⟩⟩
  by_cases hlj : l = j
  · subst hlj; simp only [Finsupp.single_eq_same]; have hl := apply_le_degree z.1 l; omega
  · simp only [Finsupp.single_eq_of_ne hlj]
    have hsum := add_apply_le_degree z.1 (Ne.symm hlj); omega

private lemma mem_phiSet_iff_of_one_le [Fintype σ]
    (R : ElementaryReaction σ) {μ : ℕ} (hμ : 1 ≤ μ)
    (z : BoundedDegreeIndex σ (momentHalfDegree μ)) :
    z ∈ phiSet R μ ↔
      match R.kind with
      | .zerothOrder => z.1.degree ≤ (μ - 1) / 2
      | .unimolecular j | .homoBimolecular j | .heteroBimolecular j _ _ => 1 ≤ z.1 j := by
  rcases hkind : R.kind with _ | j | j | ⟨j, _, _⟩
  · simp only [phiSet, phiIndex, hkind, Finset.mem_filter, Finset.mem_univ, true_and, map_zero,
      Nat.zero_add, Finsupp.coe_zero, Pi.zero_apply]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun l ↦ by have hl := apply_le_degree z.1 l; omega⟩⟩
  · exact mem_phiSet_of_phiIndex_single R hμ (Or.inl rfl) (by simp [phiIndex, hkind]) z
  · exact mem_phiSet_of_phiIndex_single R hμ (Or.inr rfl) (by simp [phiIndex, hkind]) z
  · exact mem_phiSet_of_phiIndex_single R hμ (Or.inl rfl) (by simp [phiIndex, hkind]) z

/-- **Eq. (10)**: for any `z₁, z₂ ∈ phiBarSet R μ` with `1 ≤ μ`, the product exponent
`z₁.1 + z₂.1` does not belong to `reactionMomentExponents R μ`. -/
theorem not_mem_reactionMomentExponents_of_mem_phiBarSet [Fintype σ] [DecidableEq σ]
    (R : ElementaryReaction σ) {μ : ℕ} (hμ : 1 ≤ μ)
    {z₁ z₂ : BoundedDegreeIndex σ (momentHalfDegree μ)}
    (hz₁ : z₁ ∈ phiBarSet R μ) (hz₂ : z₂ ∈ phiBarSet R μ) :
    z₁.1 + z₂.1 ∉ reactionMomentExponents R μ := by
  have h1 := (mem_phiSet_iff_of_one_le R hμ z₁).not.mp ((mem_phiBarSet_iff R μ z₁).mp hz₁)
  have h2 := (mem_phiSet_iff_of_one_le R hμ z₂).not.mp ((mem_phiBarSet_iff R μ z₂).mp hz₂)
  rw [mem_reactionMomentExponents_iff]
  rcases hkind : R.kind with _ | j | j | ⟨j, k, hjk⟩
  · have hR := eq_mk_zerothOrder hkind; simp only [hkind] at h1 h2; rw [hR]
    simp only [ElementaryReaction.reactantSet_zerothOrder, Finset.notMem_empty, IsEmpty.forall_iff,
      ElementaryReaction.maxDegreeIndex_zerothOrder, Finsupp.coe_zero, Pi.zero_apply, Nat.sub_zero,
      Finsupp.add_apply]
    have hsum : (∑ l : σ, (z₁.1 l + z₂.1 l)) = z₁.1.degree + z₂.1.degree := by
      rw [Finset.sum_add_distrib, degree_eq_sum, degree_eq_sum]
    omega
  · have hR := eq_mk_unimolecular hkind; simp only [hkind] at h1 h2; rintro ⟨hpos, _⟩
    have hj := hpos j (by rw [hR]; simp); simp at hj; omega
  · have hR := eq_mk_homoBimolecular hkind; simp only [hkind] at h1 h2; rintro ⟨hpos, _⟩
    have hj := hpos j (by rw [hR]; simp); simp at hj; omega
  · have hR := eq_mk_heteroBimolecular hkind; simp only [hkind] at h1 h2; rintro ⟨hpos, _⟩
    have hj := hpos j (by rw [hR]; simp); simp at hj; omega

/-- **Inclusion-maximality of $\bar{\Phi}_i$ (Eq. 10)**: any subset
`S ⊆ BoundedDegreeIndex σ (momentHalfDegree μ)` containing `phiBarSet R μ` and satisfying
Eq. (10) coincides with `phiBarSet R μ`. -/
theorem phiBarSet_maximal [Fintype σ] [DecidableEq σ]
    (R : ElementaryReaction σ) {μ : ℕ} (hμ : 1 ≤ μ)
    {S : Finset (BoundedDegreeIndex σ (momentHalfDegree μ))} (hsub : phiBarSet R μ ⊆ S)
    (hvalid : ∀ z₁ ∈ S, ∀ z₂ ∈ S, z₁.1 + z₂.1 ∉ reactionMomentExponents R μ) :
    S = phiBarSet R μ := by
  refine Finset.Subset.antisymm (fun z hz ↦ ?_) hsub
  by_contra hnot
  have hmem : z ∈ phiSet R μ := not_not.mp fun h ↦ hnot ((mem_phiBarSet_iff R μ z).mpr h)
  have hphi := (mem_phiSet_iff_of_one_le R hμ z).mp hmem
  have hzdeg : z.1.degree ≤ (μ + 1) / 2 := z.2
  rcases hkind : R.kind with _ | j | j | ⟨j, k, hjk⟩
  · have hR := eq_mk_zerothOrder hkind; simp only [hkind] at hphi
    apply hvalid z hz z hz; rw [mem_reactionMomentExponents_iff, hR]
    refine ⟨by simp, ?_⟩
    simp only [ElementaryReaction.maxDegreeIndex_zerothOrder, Finsupp.coe_zero, Pi.zero_apply,
      Nat.sub_zero, Finsupp.add_apply]
    have hsum : (∑ l : σ, (z.1 l + z.1 l)) = z.1.degree + z.1.degree := by
      rw [Finset.sum_add_distrib, degree_eq_sum]
    rw [hsum]; omega
  · have hR := eq_mk_unimolecular hkind; simp only [hkind] at hphi
    let z₀ : BoundedDegreeIndex σ (momentHalfDegree μ) := ⟨0, by simp⟩
    have hz₀_bar : z₀ ∈ phiBarSet R μ := by
      rw [mem_phiBarSet_iff, mem_phiSet_iff_of_one_le R hμ, hkind]; simp [z₀]
    apply hvalid z hz z₀ (hsub hz₀_bar); rw [mem_reactionMomentExponents_iff, hR]
    simp only [show z.1 + z₀.1 = z.1 by simp [z₀], ElementaryReaction.reactantSet_unimolecular,
      Finset.mem_singleton, forall_eq, ElementaryReaction.maxDegreeIndex_unimolecular,
      sum_sub_single_eq]
    exact ⟨hphi, by omega⟩
  · have hR := eq_mk_homoBimolecular hkind; simp only [hkind] at hphi
    let z₀ : BoundedDegreeIndex σ (momentHalfDegree μ) := ⟨0, by simp⟩
    have hz₀_bar : z₀ ∈ phiBarSet R μ := by
      rw [mem_phiBarSet_iff, mem_phiSet_iff_of_one_le R hμ, hkind]; simp [z₀]
    apply hvalid z hz z₀ (hsub hz₀_bar); rw [mem_reactionMomentExponents_iff, hR]
    simp only [show z.1 + z₀.1 = z.1 by simp [z₀], ElementaryReaction.reactantSet_homoBimolecular,
      Finset.mem_singleton, forall_eq, ElementaryReaction.maxDegreeIndex_homoBimolecular,
      sum_sub_single_eq]
    refine ⟨hphi, ?_⟩
    by_cases hμ1 : μ = 1
    · subst hμ1; have h1 := apply_le_degree z.1 j; omega
    · omega
  · have hR := eq_mk_heteroBimolecular hkind; simp only [hkind] at hphi
    let zk : BoundedDegreeIndex σ (momentHalfDegree μ) :=
      ⟨Finsupp.single k 1, by rw [Finsupp.degree_single, momentHalfDegree_def]; omega⟩
    have hzk_bar : zk ∈ phiBarSet R μ := by
      rw [mem_phiBarSet_iff, mem_phiSet_iff_of_one_le R hμ, hkind]
      simp [zk, Finsupp.single_eq_of_ne hjk]
    apply hvalid z hz zk (hsub hzk_bar); rw [mem_reactionMomentExponents_iff, hR]
    have hdeg_zk : (z.1 + zk.1).degree = z.1.degree + 1 := by simp [zk, map_add]
    have hpos_j : 1 ≤ (z.1 + zk.1) j := by
      simp only [Finsupp.add_apply, zk, Finsupp.single_eq_of_ne hjk]; omega
    have hpos_k : 1 ≤ (z.1 + zk.1) k := by
      simp only [Finsupp.add_apply, zk, Finsupp.single_eq_same]; omega
    simp only [ElementaryReaction.reactantSet_heteroBimolecular, Finset.mem_insert,
      Finset.mem_singleton, ElementaryReaction.maxDegreeIndex_heteroBimolecular]
    refine ⟨fun l hl ↦ ?_, (sum_sub_two_singles_le (z.1 + zk.1) hjk hpos_j hpos_k).trans (by omega)⟩
    rcases hl with rfl | rfl
    · exact hpos_j
    · exact hpos_k

end PhiPartition

/-! ### 4. Constructive localizing-matrix partition $\Omega_i^{(k)}, \bar{\Omega}_i^{(k)}$
(Appendix B, Eqs. 11 & 28) -/

section OmegaPartition

variable {σ : Type*}

/-- The set $\mathcal{D}_i^{(k)}$ of multi-index exponents obtained by dividing the monomials
in the propensity polynomial $w_i(\bm{x})$ by $x_k$ (Appendix B). -/
noncomputable def propDivSet [DecidableEq σ] (R : ElementaryReaction σ) (k : σ) : Finset (σ →₀ ℕ) :=
  match R.kind with
  | .zerothOrder => ∅
  | .unimolecular j => if k = j then {0} else ∅
  | .homoBimolecular j => if k = j then {0, Finsupp.single j 1} else ∅
  | .heteroBimolecular j l _ =>
    if k = j then {Finsupp.single l 1} else if k = l then {Finsupp.single j 1} else ∅

/-- The component monomial set $\Lambda_{\bm{\kappa}} \subseteq \mathcal{M}_{\lceil (\mu - 1)/2
\rceil}$ associated to $\bm{\kappa} \in \mathcal{D}_i^{(k)}$ in Appendix B (Eq. 28). -/
noncomputable def lambdaKappaSet [Fintype σ] (κ : σ →₀ ℕ) (μ : ℕ) :
    Finset (BoundedDegreeIndex σ (localizingHalfDegree μ)) :=
  Finset.univ.filter fun β ↦
    β.1.degree ≤ (μ + κ.degree - 1) / 2 ∧
    ∀ l : σ, (κ l + 1) / 2 ≤ β.1 l ∧ β.1 l ≤ (μ + κ l - 1) / 2

/-- The active monomial index set
$\Omega_i^{(k)} := \bigcup_{\bm{x}^{\bm{\kappa}} \in \mathcal{D}_i^{(k)}} \Lambda_{\bm{\kappa}}$
for the $k$-th localizing matrix (Appendix B, Eq. 28). -/
noncomputable def omegaSet [Fintype σ] [DecidableEq σ] (R : ElementaryReaction σ) (k : σ) (μ : ℕ) :
    Finset (BoundedDegreeIndex σ (localizingHalfDegree μ)) :=
  (propDivSet R k).biUnion fun κ ↦ lambdaKappaSet κ μ

/-- The inactive (zero-block) monomial index set
$\bar{\Omega}_i^{(k)} := \mathcal{M}_{\lceil (\mu - 1)/2 \rceil} \setminus \Omega_i^{(k)}$
(Eq. 11, Appendix B). -/
noncomputable def omegaBarSet [Fintype σ] [DecidableEq σ] (R : ElementaryReaction σ) (k : σ)
    (μ : ℕ) : Finset (BoundedDegreeIndex σ (localizingHalfDegree μ)) :=
  Finset.univ \ omegaSet R k μ

lemma mem_omegaBarSet_iff [Fintype σ] [DecidableEq σ] (R : ElementaryReaction σ) (k : σ) (μ : ℕ)
    (z : BoundedDegreeIndex σ (localizingHalfDegree μ)) :
    z ∈ omegaBarSet R k μ ↔ z ∉ omegaSet R k μ := by
  simp only [omegaBarSet, Finset.mem_sdiff, Finset.mem_univ, true_and]

private lemma mem_lambdaKappaSet_zero_iff [Fintype σ]
    {μ : ℕ} (z : BoundedDegreeIndex σ (localizingHalfDegree μ)) :
    z ∈ lambdaKappaSet 0 μ ↔ z.1.degree ≤ (μ - 1) / 2 := by
  simp only [lambdaKappaSet, Finset.mem_filter, Finset.mem_univ, true_and, map_zero, Nat.add_zero,
    Finsupp.coe_zero, Pi.zero_apply, Nat.zero_add]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun l ↦ by have hl := apply_le_degree z.1 l; omega⟩⟩

private lemma mem_lambdaKappaSet_single_iff [Fintype σ]
    (m : σ) {μ : ℕ} (z : BoundedDegreeIndex σ (localizingHalfDegree μ)) :
    z ∈ lambdaKappaSet (Finsupp.single m 1) μ ↔ 1 ≤ z.1 m := by
  have hzdeg : z.1.degree ≤ μ / 2 := z.2
  simp only [lambdaKappaSet, Finset.mem_filter, Finset.mem_univ, true_and, Finsupp.degree_single,
    Nat.add_sub_cancel]
  refine ⟨fun h ↦ by have h1 := (h.2 m).1; simp at h1; omega, fun h ↦ ⟨hzdeg, fun l ↦ ?_⟩⟩
  by_cases hlm : l = m
  · subst hlm; simp only [Finsupp.single_eq_same]; have hl := apply_le_degree z.1 l; omega
  · simp only [Finsupp.single_eq_of_ne hlm, Nat.add_zero]
    have hsum := add_apply_le_degree z.1 (Ne.symm hlm); omega

private lemma mem_omegaSet_iff [Fintype σ] [DecidableEq σ]
    (R : ElementaryReaction σ) {k : σ} (hk : k ∈ R.reactantSet) (μ : ℕ)
    (z : BoundedDegreeIndex σ (localizingHalfDegree μ)) :
    z ∈ omegaSet R k μ ↔
      match R.kind with
      | .zerothOrder => False
      | .unimolecular _ => z.1.degree ≤ (μ - 1) / 2
      | .homoBimolecular j => z.1.degree ≤ (μ - 1) / 2 ∨ 1 ≤ z.1 j
      | .heteroBimolecular j l _ => if k = j then 1 ≤ z.1 l else 1 ≤ z.1 j := by
  rcases hkind : R.kind with _ | j | j | ⟨j, l, hjl⟩
  · rw [eq_mk_zerothOrder hkind] at hk
    simp only [ElementaryReaction.reactantSet_zerothOrder, Finset.notMem_empty] at hk
  · rw [eq_mk_unimolecular hkind] at hk
    simp only [ElementaryReaction.reactantSet_unimolecular, Finset.mem_singleton] at hk; subst hk
    simp only [omegaSet, propDivSet, hkind, ↓reduceIte, Finset.mem_biUnion, Finset.mem_singleton,
      exists_eq_left, mem_lambdaKappaSet_zero_iff]
  · rw [eq_mk_homoBimolecular hkind] at hk
    simp only [ElementaryReaction.reactantSet_homoBimolecular, Finset.mem_singleton] at hk; subst hk
    simp only [omegaSet, propDivSet, hkind, ↓reduceIte, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, mem_lambdaKappaSet_zero_iff,
      mem_lambdaKappaSet_single_iff]
  · rw [eq_mk_heteroBimolecular hkind] at hk
    simp only [ElementaryReaction.reactantSet_heteroBimolecular, Finset.mem_insert,
      Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simp only [omegaSet, propDivSet, hkind, ↓reduceIte, Finset.mem_biUnion,
        Finset.mem_singleton, exists_eq_left, mem_lambdaKappaSet_single_iff]
    · simp only [omegaSet, propDivSet, hkind, hjl.symm, ↓reduceIte, Finset.mem_biUnion,
        Finset.mem_singleton, exists_eq_left, mem_lambdaKappaSet_single_iff]

private lemma sum_sub_single_k_eq [Fintype σ] (z₁ z₂ : σ →₀ ℕ) (k : σ) (c : ℕ) :
    (∑ l : σ, ((Finsupp.single k (1 : ℕ) + z₁ + z₂) l - (Finsupp.single k c) l)) =
      (1 + z₁ k + z₂ k - c) + (z₁.degree + z₂.degree - (z₁ k + z₂ k)) := by
  classical
  have hj_mem : k ∈ Finset.univ := Finset.mem_univ k
  rw [← Finset.add_sum_erase _ _ hj_mem]
  have herase : (∑ l ∈ Finset.univ.erase k,
      ((Finsupp.single k (1 : ℕ) + z₁ + z₂) l - (Finsupp.single k c) l)) =
      (∑ l ∈ Finset.univ.erase k, z₁ l) + ∑ l ∈ Finset.univ.erase k, z₂ l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l hl ↦ by
      simp [Finsupp.single_eq_of_ne (Finset.mem_erase.mp hl).1]
  have hdeg_split :
      (z₁ k + ∑ l ∈ Finset.univ.erase k, z₁ l) +
      (z₂ k + ∑ l ∈ Finset.univ.erase k, z₂ l) = z₁.degree + z₂.degree := by
    rw [degree_eq_sum, degree_eq_sum, Finset.add_sum_erase _ _ hj_mem,
      Finset.add_sum_erase _ _ hj_mem]
  rw [herase]; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega

/-- **Eq. (11)**: for any reactant species `k ∈ R.reactantSet` and any
`z₁, z₂ ∈ omegaBarSet R k μ` with `1 ≤ μ`, the shifted product exponent
`Finsupp.single k 1 + z₁.1 + z₂.1` does not belong to `reactionMomentExponents R μ`. -/
theorem not_mem_reactionMomentExponents_of_mem_omegaBarSet [Fintype σ] [DecidableEq σ]
    (R : ElementaryReaction σ) {k : σ} (hk : k ∈ R.reactantSet) {μ : ℕ} (_hμ : 1 ≤ μ)
    {z₁ z₂ : BoundedDegreeIndex σ (localizingHalfDegree μ)}
    (hz₁ : z₁ ∈ omegaBarSet R k μ) (hz₂ : z₂ ∈ omegaBarSet R k μ) :
    Finsupp.single k 1 + z₁.1 + z₂.1 ∉ reactionMomentExponents R μ := by
  have h1 := (mem_omegaSet_iff R hk μ z₁).not.mp ((mem_omegaBarSet_iff R k μ z₁).mp hz₁)
  have h2 := (mem_omegaSet_iff R hk μ z₂).not.mp ((mem_omegaBarSet_iff R k μ z₂).mp hz₂)
  rw [mem_reactionMomentExponents_iff]
  rcases hkind : R.kind with _ | j | j | ⟨j, l, hjl⟩
  · rw [eq_mk_zerothOrder hkind] at hk
    simp only [ElementaryReaction.reactantSet_zerothOrder, Finset.notMem_empty] at hk
  · have hR := eq_mk_unimolecular hkind; rw [hR] at hk
    simp only [ElementaryReaction.reactantSet_unimolecular, Finset.mem_singleton] at hk; subst hk
    simp only [hkind] at h1 h2; rintro ⟨_, hdeg⟩
    rw [hR, ElementaryReaction.maxDegreeIndex_unimolecular, sum_sub_single_k_eq] at hdeg; omega
  · have hR := eq_mk_homoBimolecular hkind; rw [hR] at hk
    simp only [ElementaryReaction.reactantSet_homoBimolecular, Finset.mem_singleton] at hk; subst hk
    simp only [hkind, not_or] at h1 h2; rintro ⟨_, hdeg⟩
    rw [hR, ElementaryReaction.maxDegreeIndex_homoBimolecular, sum_sub_single_k_eq] at hdeg; omega
  · have hR := eq_mk_heteroBimolecular hkind; rw [hR] at hk
    simp only [ElementaryReaction.reactantSet_heteroBimolecular, Finset.mem_insert,
      Finset.mem_singleton] at hk
    rintro ⟨hpos, _⟩
    rcases hk with rfl | rfl
    · simp only [hkind, ↓reduceIte] at h1 h2
      have hl := hpos l (by rw [hR]; simp)
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hjl.symm] at hl; omega
    · simp only [hkind] at h1 h2; split_ifs at h1 h2 with hlj
      · exact absurd hlj hjl.symm
      · have hj := hpos j (by rw [hR]; simp)
        simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hjl] at hj; omega

/-- **Inclusion-maximality of $\bar{\Omega}_i^{(k)}$ (Eq. 11)**: for any `k ∈ R.reactantSet` and
`1 ≤ μ`, any subset `S ⊆ BoundedDegreeIndex σ (localizingHalfDegree μ)` containing
`omegaBarSet R k μ` and satisfying Eq. (11) coincides with `omegaBarSet R k μ`. -/
theorem omegaBarSet_maximal [Fintype σ] [DecidableEq σ]
    (R : ElementaryReaction σ) {k : σ} (hk : k ∈ R.reactantSet) {μ : ℕ} (hμ : 1 ≤ μ)
    {S : Finset (BoundedDegreeIndex σ (localizingHalfDegree μ))} (hsub : omegaBarSet R k μ ⊆ S)
    (hvalid : ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      Finsupp.single k 1 + z₁.1 + z₂.1 ∉ reactionMomentExponents R μ) :
    S = omegaBarSet R k μ := by
  refine Finset.Subset.antisymm (fun z hz ↦ ?_) hsub
  by_contra hnot
  have hmem : z ∈ omegaSet R k μ := not_not.mp fun h ↦ hnot ((mem_omegaBarSet_iff R k μ z).mpr h)
  have homega := (mem_omegaSet_iff R hk μ z).mp hmem
  have hzdeg : z.1.degree ≤ μ / 2 := by simpa using z.2
  have hk_react : k ∈ R.reactantSet := hk
  rcases hkind : R.kind with _ | j | j | ⟨j, l, hjl⟩
  · rw [eq_mk_zerothOrder hkind] at hk
    simp only [ElementaryReaction.reactantSet_zerothOrder, Finset.notMem_empty] at hk
  · have hR := eq_mk_unimolecular hkind; rw [hR] at hk
    simp only [ElementaryReaction.reactantSet_unimolecular, Finset.mem_singleton] at hk; subst hk
    simp only [hkind] at homega
    apply hvalid z hz z hz; rw [mem_reactionMomentExponents_iff, hR]
    let η : σ →₀ ℕ := Finsupp.single k (1 : ℕ) + z.1 + z.1
    have hη_deg : η.degree = 1 + z.1.degree + z.1.degree := by simp [η, map_add]
    have hη_k : 1 ≤ η k := by simp only [η, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    simp only [ElementaryReaction.reactantSet_unimolecular, Finset.mem_singleton, forall_eq,
      ElementaryReaction.maxDegreeIndex_unimolecular, sum_sub_single_eq]
    simp only [η] at hη_deg hη_k; exact ⟨hη_k, by omega⟩
  · have hR := eq_mk_homoBimolecular hkind; rw [hR] at hk
    simp only [ElementaryReaction.reactantSet_homoBimolecular, Finset.mem_singleton] at hk; subst hk
    simp only [hkind] at homega
    apply hvalid z hz z hz; rw [mem_reactionMomentExponents_iff, hR]
    let η : σ →₀ ℕ := Finsupp.single k (1 : ℕ) + z.1 + z.1
    have hη_deg : η.degree = 1 + z.1.degree + z.1.degree := by simp [η, map_add]
    have hη_k : η k = 1 + z.1 k + z.1 k := by simp [η, Finsupp.add_apply]
    simp only [ElementaryReaction.reactantSet_homoBimolecular, Finset.mem_singleton, forall_eq,
      ElementaryReaction.maxDegreeIndex_homoBimolecular, sum_sub_single_eq]
    simp only [η] at hη_deg hη_k
    exact ⟨by omega, by rcases homega with h1 | h2 <;> omega⟩
  · have hR := eq_mk_heteroBimolecular hkind; rw [hR] at hk
    simp only [ElementaryReaction.reactantSet_heteroBimolecular, Finset.mem_insert,
      Finset.mem_singleton] at hk
    have hμ2 : 2 ≤ μ := by
      rcases hk with rfl | rfl
      · simp only [hkind, ↓reduceIte] at homega; have hl := apply_le_degree z.1 l; omega
      · simp only [hkind] at homega; split_ifs at homega with hlj
        · exact absurd hlj hjl.symm
        · have hj := apply_le_degree z.1 j; omega
    let zk : BoundedDegreeIndex σ (localizingHalfDegree μ) :=
      ⟨Finsupp.single k 1, by rw [Finsupp.degree_single, localizingHalfDegree_def]; omega⟩
    have hzk_bar : zk ∈ omegaBarSet R k μ := by
      rw [mem_omegaBarSet_iff, mem_omegaSet_iff R hk_react, hkind]
      rcases hk with rfl | rfl
      · simp [zk, Finsupp.single_eq_of_ne hjl.symm]
      · simp [zk, hjl.symm, Finsupp.single_eq_of_ne hjl]
    apply hvalid z hz zk (hsub hzk_bar); rw [mem_reactionMomentExponents_iff, hR]
    let η : σ →₀ ℕ := Finsupp.single k (1 : ℕ) + z.1 + zk.1
    have hη_deg : η.degree = 2 + z.1.degree := by simp [η, zk, map_add]; omega
    have hη_j : 1 ≤ η j := by
      rcases hk with rfl | rfl
      · simp only [η, Finsupp.add_apply, Finsupp.single_eq_same]; omega
      · simp only [hkind] at homega; split_ifs at homega with hlj
        · exact absurd hlj hjl.symm
        · simp only [η, zk, Finsupp.add_apply, Finsupp.single_eq_of_ne hjl]; omega
    have hη_l : 1 ≤ η l := by
      rcases hk with rfl | rfl
      · simp only [hkind, ↓reduceIte] at homega
        simp only [η, zk, Finsupp.add_apply, Finsupp.single_eq_of_ne hjl.symm]; omega
      · simp only [η, Finsupp.add_apply, Finsupp.single_eq_same]; omega
    simp only [ElementaryReaction.reactantSet_heteroBimolecular, Finset.mem_insert,
      Finset.mem_singleton, ElementaryReaction.maxDegreeIndex_heteroBimolecular]
    refine ⟨fun r hr ↦ ?_, (sum_sub_two_singles_le η hjl hη_j hη_l).trans (by omega)⟩
    rcases hr with rfl | rfl
    · exact hη_j
    · exact hη_l

end OmegaPartition

/-! ### 5. Remarks 1, 2, and 3 -/

section Remarks

variable {σ : Type*}

/-- **Remark 1 (`remark:Phi_i1i2`, Eq. 17), cross-moment vanishing**: if
$\Phi_{i2} = \Phi_i \setminus \Phi_{i1}$ and
$\bar{\Phi}_{i2} = \bar{\Phi}_i \setminus \bar{\Phi}_{i1}$ satisfy $z_1 + z_2 \notin \Xi_i$ for
all $z_1 \in \Phi_{i2}$ and $z_2 \in \bar{\Phi}_{i2}$, then the corresponding cross-moment
coefficient in `R.genPoly α` vanishes for every $|\bm{\alpha}| \le \mu$. -/
theorem remark1_cross_coeff_eq_zero [Fintype σ] [DecidableEq σ]
    (R : ElementaryReaction σ) {μ : ℕ}
    {phi1 phiBar1 : Finset (BoundedDegreeIndex σ (momentHalfDegree μ))}
    (hcross : ∀ z₁ ∈ phiSet R μ \ phi1, ∀ z₂ ∈ phiBarSet R μ \ phiBar1,
      z₁.1 + z₂.1 ∉ reactionMomentExponents R μ)
    {α : σ →₀ ℕ} (hα : α.degree ≤ μ)
    {z₁ z₂ : BoundedDegreeIndex σ (momentHalfDegree μ)}
    (hz₁ : z₁ ∈ phiSet R μ \ phi1) (hz₂ : z₂ ∈ phiBarSet R μ \ phiBar1) :
    (R.genPoly α).coeff (z₁.1 + z₂.1) = 0 :=
  coeff_genPoly_eq_zero_of_not_mem R hα (hcross z₁ hz₁ z₂ hz₂)

/-- **Remark 1 (`remark:Phi_i1i2`), partition union and block-count bound**: given decompositions
$\bar{\Phi}_{i1} = \bigcup_{j=1}^{p_{i1}} \bar{\Phi}_{i1,j}$ and
$\bar{\Phi}_{i2} = \bigcup_{j=1}^{p_{i2}} \bar{\Phi}_{i2,j}$ of subsets $\bar{\Phi}_{i1} \subseteq
\bar{\Phi}_i$ and $\bar{\Phi}_{i2} = \bar{\Phi}_i \setminus \bar{\Phi}_{i1}$, combining the two
families yields a cover of $\bar{\Phi}_i$ with $p_i \le p_{i1} + p_{i2}$ blocks. -/
theorem remark1_partition_card_le [Fintype σ] [DecidableEq σ]
    (R : ElementaryReaction σ) (μ : ℕ)
    {phiBar1 : Finset (BoundedDegreeIndex σ (momentHalfDegree μ))}
    (hsub1 : phiBar1 ⊆ phiBarSet R μ) {p1 p2 : ℕ}
    (blocks1 : Fin p1 → Finset (BoundedDegreeIndex σ (momentHalfDegree μ)))
    (blocks2 : Fin p2 → Finset (BoundedDegreeIndex σ (momentHalfDegree μ)))
    (hcover1 : Finset.univ.biUnion blocks1 = phiBar1)
    (hcover2 : Finset.univ.biUnion blocks2 = phiBarSet R μ \ phiBar1) :
    ∃ (pi : ℕ) (blocks : Fin pi → Finset (BoundedDegreeIndex σ (momentHalfDegree μ))),
      pi ≤ p1 + p2 ∧ Finset.univ.biUnion blocks = phiBarSet R μ := by
  refine ⟨p1 + p2, Fin.addCases blocks1 blocks2, le_rfl, ?_⟩
  ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]; constructor
  · rintro ⟨j, hj⟩
    refine Fin.addCases (fun j₁ hj₁ ↦ ?_) (fun j₂ hj₂ ↦ ?_) j hj
    · rw [Fin.addCases_left] at hj₁
      exact hsub1 (hcover1 ▸ Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁, hj₁⟩)
    · rw [Fin.addCases_right] at hj₂
      exact (Finset.mem_sdiff.mp (hcover2 ▸ Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ j₂, hj₂⟩)).1
  · intro hz; by_cases hz1 : z ∈ phiBar1
    · obtain ⟨j₁, _, hj₁⟩ := Finset.mem_biUnion.mp (hcover1.symm ▸ hz1)
      refine ⟨Fin.castAdd p2 j₁, ?_⟩; rw [Fin.addCases_left]; exact hj₁
    · obtain ⟨j₂, _, hj₂⟩ := Finset.mem_biUnion.mp (hcover2.symm ▸ Finset.mem_sdiff.mpr ⟨hz, hz1⟩)
      refine ⟨Fin.natAdd p1 j₂, ?_⟩; rw [Fin.addCases_right]; exact hj₂

/-- **Remark 2**: reactions sharing the same stoichiometric vector $\bm{s}_i$ have identical
shifted monomials $(\bm{x} + \bm{s}_i)^{\bm{\alpha}}$, so splitting a propensity additively into
two reactions sharing $\bm{s}_i$ splits the generator polynomial $g_{i, \bm{\alpha}}(\bm{x})$
additively. -/
theorem remark2_genPoly_add_of_stoich_eq
    {R₁ R₂ : ElementaryReaction σ} (hstoich : R₁.stoich = R₂.stoich) (α : σ →₀ ℕ) :
    R₁.genPoly α + R₂.genPoly α =
      (R₁.shiftedMonomial α - monomial α 1) * (R₁.propensity + R₂.propensity) := by
  have hshift : R₂.shiftedMonomial α = R₁.shiftedMonomial α :=
    congrArg (fun s : σ → ℤ ↦ aeval (fun j ↦ X j + C (s j : ℝ)) (monomial α 1)) hstoich.symm
  rw [ElementaryReaction.genPoly_def, ElementaryReaction.genPoly_def, hshift, mul_add]

/-- **Remark 3**: the clique-merging block size
$\ell(s) := \max \{ \ell \in \mathbb{N} \mid 2(s + \ell)^3 - (s + 2\ell)^3 \ge 0 \}$
for a base block of size $s = |\mathcal{S}|$. -/
def cliqueMergeSize (s : ℕ) : ℕ :=
  ((Finset.range (s + 1)).filter fun l ↦ (s + 2 * l) ^ 3 ≤ 2 * (s + l) ^ 3).sup id

private lemma sup_id_mem_of_nonempty {T : Finset ℕ} (hT : T.Nonempty) : T.sup id ∈ T := by
  induction T using Finset.induction_on with
  | empty => exact absurd hT Finset.not_nonempty_empty
  | @insert a T ha ih =>
    rw [Finset.sup_insert]
    rcases T.eq_empty_or_nonempty with rfl | hT'
    · simp
    · have hsupT := ih hT'; rw [id_eq]
      rcases le_total a (T.sup id) with hle | hle
      · rw [sup_of_le_right hle]; exact Finset.mem_insert_of_mem hsupT
      · rw [sup_of_le_left hle]; exact Finset.mem_insert_self a T

/-- **Remark 3**: `cliqueMergeSize s` satisfies the clique-merging cubic cost inequality
`2 * (s + cliqueMergeSize s) ^ 3 ≥ (s + 2 * cliqueMergeSize s) ^ 3`. -/
theorem cliqueMergeSize_spec (s : ℕ) :
    2 * (s + cliqueMergeSize s) ^ 3 ≥ (s + 2 * cliqueMergeSize s) ^ 3 := by
  let S := (Finset.range (s + 1)).filter fun l ↦ (s + 2 * l) ^ 3 ≤ 2 * (s + l) ^ 3
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range, Nat.zero_lt_succ, mul_zero, add_zero,
      true_and]
    exact Nat.le_mul_of_pos_left _ (by omega)
  exact (Finset.mem_filter.mp (sup_id_mem_of_nonempty ⟨0, h0⟩)).2

/-- **Remark 3**: `cliqueMergeSize s` is the maximum natural number satisfying the cubic cost
inequality. -/
theorem le_cliqueMergeSize_of_le {s l : ℕ} (hl : 2 * (s + l) ^ 3 ≥ (s + 2 * l) ^ 3) :
    l ≤ cliqueMergeSize s := by
  have hlt : l < s + 1 := by
    by_contra hge
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hge)
    have hcube : 2 * (s + (s + 1 + d)) ^ 3 < (s + 2 * (s + 1 + d)) ^ 3 := by ring_nf; omega
    omega
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hl⟩)

end Remarks

end Papers.arxiv_2604_03791
