module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.StrataConstruction

import Papers.arxiv_2608_19550.StrataLineCounts
import Papers.arxiv_2608_19550.TetrahedralFormulas

/-!
# Exact Recovery Expectation and Asymptotics for the Discrete Wang–Yaakobi Strata Multiset

This module imports `Papers.arxiv_2608_19550.StrataLineCounts` (which establishes the
projective-line incidence sum `finsum_lines_discreteWYMultiset`) and completes the analysis of the
explicit discrete Wang–Yaakobi strata multiset
$\mathcal{H}_q = 5(q - 1)^3 \Omega_1 + 4(q - 1)^2 \Omega_2 + 3 \Omega_4 \subseteq \mathrm{PG}(3, q)$
of Van de Voorde and Zullo (`arXiv:2608.19550v1`), proving the exact $s = 2$ non-spanning pair
count $\beta_{P_0}(\mathcal{H}_q, 2)$, the closed-form rational expectation identity for every
finite field, the asymptotic limits $37968534049 / 11001615240$ and $37968534049 / 44006460960$,
the small-field evaluations at $q \in \{2, 3, 4, 7\}$, and the strict asymptotic comparisons
against the Wang–Yaakobi bound $0.862882$ and the weighted tetrahedral limit
$3428381 / 3969000$, under standard Lean axioms.

## Main declarations

- **Exact $s = 2$ non-spanning pair count**:
  - `Papers.arxiv_2608_19550.betaCount_two_discreteWYMultiset`: exact closed form
    $\beta_{P_0}(\mathcal{H}_q, 2) = 3(q - 1)^3 (532 q^3 - 1580 q^2 + 1561 q - 524) / 2$.
- **Closed-form expectation and asymptotic limits (`prop:fullstrata`)**:
  - `Papers.arxiv_2608_19550.discreteWY_sum_eq_formula`: rational clearing identity equating the
    plane-line-point inclusion-exclusion formula to `discreteWYExpectationFormula q` for all
    $q \ge 2$.
  - `Papers.arxiv_2608_19550.multisetRecoveryExpectation_discreteWYMultiset`,
    `Papers.arxiv_2608_19550.worstCaseRecoveryExpectation_discreteWYMultiset`: exact recovery
    expectation $\mathbb{E}[\tau_{P_i}(\mathcal{H}_q)] = M(\mathcal{H}_q) =
    \mathrm{discreteWYExpectationFormula}(q)$ for every finite field $F$ and every
    $i : \mathrm{Fin}\, 4$.
  - `Papers.arxiv_2608_19550.tendsto_discreteWYExpectationFormula`,
    `Papers.arxiv_2608_19550.tendsto_discreteWYExpectationFormula_div_four`: asymptotic limits
    $37968534049 / 11001615240$ and $37968534049 / 44006460960$ as $q \to \infty$.
- **Small-field evaluations and Section 5 asymptotic comparisons**:
  - `Papers.arxiv_2608_19550.discreteWYExpectationFormula_two`,
    `Papers.arxiv_2608_19550.discreteWYExpectationFormula_three`,
    `Papers.arxiv_2608_19550.discreteWYExpectationFormula_four`,
    `Papers.arxiv_2608_19550.discreteWYExpectationFormula_seven`: exact rational values of
    `discreteWYExpectationFormula` at $q \in \{2, 3, 4, 7\}$.
  - `Papers.arxiv_2608_19550.discreteWY_limit_div_four_lt_wangYaakobi`,
    `Papers.arxiv_2608_19550.discreteWY_limit_div_four_lt_tetrahedral`: strict inequalities
    $37968534049 / 44006460960 < 0.862882$ and $< 3428381 / 3969000$.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`):

- Section 4.3 (, Proposition ):
  `multisetRecoveryExpectation_discreteWYMultiset`,
  `worstCaseRecoveryExpectation_discreteWYMultiset`, `tendsto_discreteWYExpectationFormula`,
  `tendsto_discreteWYExpectationFormula_div_four`.
- Section 5 (, Table ):
  `discreteWY_limit_div_four_lt_wangYaakobi`, `discreteWY_limit_div_four_lt_tetrahedral`.
- Appendix B (`Proof of Proposition \ref{prop:fullstrata}`): `betaCount_two_discreteWYMultiset`,
  `discreteWY_sum_eq_formula`, `discreteWYExpectationFormula_two`,
  `discreteWYExpectationFormula_three`, `discreteWYExpectationFormula_four`,
  `discreteWYExpectationFormula_seven`.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### 1. Exact $s = 2$ Non-Spanning Pair Count $\beta_{P_0}(\mathcal{H}_q, 2)$ -/

private noncomputable def tailProject {F : Type*} [Field F] (Q : PG 3 F)
    (hQ : Q ≠ fundamentalPoint 3 F 0) : PG 2 F :=
  Projectivization.mk F (fun i : Fin 3 ↦ Q.rep i.succ) fun h0 ↦ hQ <| by
    rw [← Q.mk_rep, fundamentalPoint_def, Projectivization.mk_eq_mk_iff']
    refine ⟨Q.rep 0, funext fun k ↦ ?_⟩
    fin_cases k
    · simp
    · simpa using (congr_fun h0 0).symm
    · simpa using (congr_fun h0 1).symm
    · simpa using (congr_fun h0 2).symm

private lemma p0_mem_span_pair_iff_tailProject_eq {F : Type*} [Field F]
    {Q₁ Q₂ : PG 3 F} (h1 : Q₁ ≠ fundamentalPoint 3 F 0) (h2 : Q₂ ≠ fundamentalPoint 3 F 0) :
    fundamentalPoint 3 F 0 ∈ Projectivization.Subspace.span ({Q₁, Q₂} : Set (PG 3 F)) ↔
      Q₁ ≠ Q₂ ∧ tailProject Q₁ h1 = tailProject Q₂ h2 := by
  have hspan : Projectivization.Subspace.span ({Q₁, Q₂} : Set (PG 3 F)) =
      Projectivization.joinLine Q₁ Q₂ := by
    apply le_antisymm
    · rw [Projectivization.Subspace.span_le_subspace_iff, Set.pair_subset_iff]
      exact ⟨Projectivization.mem_joinLine_left Q₁ Q₂, Projectivization.mem_joinLine_right Q₁ Q₂⟩
    · rw [Projectivization.joinLine_le_iff]
      exact ⟨Projectivization.Subspace.subset_span _ (Or.inl rfl),
        Projectivization.Subspace.subset_span _ (Or.inr rfl)⟩
  rw [hspan]
  refine ⟨fun hmem ↦ ?_, fun ⟨hne, htail⟩ ↦ ?_⟩
  · have hne : Q₁ ≠ Q₂ := fun heq ↦ by
      subst heq; rw [Projectivization.joinLine_self] at hmem
      have hsub := Projectivization.Subspace.submodule_span_singleton Q₁ ▸
        (Projectivization.Subspace.mem_submodule_iff _
          (fundamentalPoint 3 F 0).rep_ne_zero).mpr (by rwa [(fundamentalPoint 3 F 0).mk_rep])
      rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hsub
      obtain ⟨c, hc⟩ := hsub
      exact h1 (by
        rw [← (fundamentalPoint 3 F 0).mk_rep, ← Q₁.mk_rep, eq_comm, Projectivization.mk_eq_mk_iff']
        exact ⟨c, hc⟩)
    refine ⟨hne, ?_⟩
    rw [fundamentalPoint_def, ← Projectivization.Subspace.mem_submodule_iff _
      (pi_single_one_ne_zero 0), Projectivization.submodule_joinLine,
      Projectivization.submodule_eq, Projectivization.submodule_eq,
      ← Submodule.span_union, Set.singleton_union, Submodule.mem_span_pair] at hmem
    obtain ⟨c₁, c₂, hc⟩ := hmem
    have hc1 : c₁ ≠ 0 := fun h0 ↦ by
      subst h0
      have h2' : c₂ • Q₂.rep = Pi.single 0 (1 : F) := by simpa using hc
      have hc2 : c₂ ≠ 0 := fun h0' ↦ one_ne_zero (α := F) (by simpa [h0'] using congr_fun h2' 0)
      exact h2 (by
        rw [← Q₂.mk_rep, fundamentalPoint_def, Projectivization.mk_eq_mk_iff']
        exact ⟨c₂⁻¹, by rw [← h2', inv_smul_smul₀ hc2]⟩)
    rw [tailProject, tailProject, Projectivization.mk_eq_mk_iff']
    refine ⟨-(c₂ * c₁⁻¹), funext fun i ↦ ?_⟩
    have hi := congr_fun hc i.succ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
      at hi
    have hmul : c₁ * Q₁.rep i.succ = -(c₂ * Q₂.rep i.succ) := eq_neg_of_add_eq_zero_left hi
    change -(c₂ * c₁⁻¹) * Q₂.rep i.succ = Q₁.rep i.succ
    calc -(c₂ * c₁⁻¹) * Q₂.rep i.succ = c₁⁻¹ * (-(c₂ * Q₂.rep i.succ)) := by ring
      _ = c₁⁻¹ * (c₁ * Q₁.rep i.succ) := by rw [hmul]
      _ = Q₁.rep i.succ := by rw [← mul_assoc, inv_mul_cancel₀ hc1, one_mul]
  · rw [tailProject, tailProject, Projectivization.mk_eq_mk_iff'] at htail
    obtain ⟨c, hc⟩ := htail
    have hdiff0 : Q₁.rep 0 - c * Q₂.rep 0 ≠ 0 := fun h0 ↦ hne <| by
      rw [← Q₁.mk_rep, ← Q₂.mk_rep, Projectivization.mk_eq_mk_iff']
      refine ⟨c, funext fun k ↦ ?_⟩
      cases k using Fin.cases with
      | zero => exact (sub_eq_zero.mp h0).symm
      | succ i => exact congr_fun hc i
    rw [fundamentalPoint_def, ← Projectivization.Subspace.mem_submodule_iff _
      (pi_single_one_ne_zero 0), Projectivization.submodule_joinLine,
      Projectivization.submodule_eq, Projectivization.submodule_eq,
      ← Submodule.span_union, Set.singleton_union, Submodule.mem_span_pair]
    refine ⟨(Q₁.rep 0 - c * Q₂.rep 0)⁻¹, -(Q₁.rep 0 - c * Q₂.rep 0)⁻¹ * c, funext fun k ↦ ?_⟩
    cases k using Fin.cases with
    | zero =>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same]
      calc (Q₁.rep 0 - c * Q₂.rep 0)⁻¹ * Q₁.rep 0 +
            -(Q₁.rep 0 - c * Q₂.rep 0)⁻¹ * c * Q₂.rep 0
          = (Q₁.rep 0 - c * Q₂.rep 0)⁻¹ * (Q₁.rep 0 - c * Q₂.rep 0) := by ring
        _ = 1 := inv_mul_cancel₀ hdiff0
    | succ i =>
      have hi : c * Q₂.rep i.succ = Q₁.rep i.succ := congr_fun hc i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
      calc (Q₁.rep 0 - c * Q₂.rep 0)⁻¹ * Q₁.rep i.succ +
            -(Q₁.rep 0 - c * Q₂.rep 0)⁻¹ * c * Q₂.rep i.succ
          = (Q₁.rep 0 - c * Q₂.rep 0)⁻¹ * (Q₁.rep i.succ - c * Q₂.rep i.succ) := by ring
        _ = 0 := by rw [hi, sub_self, mul_zero]

private lemma card_fiber_tailProject_discreteWY {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG 3 F)] (R : PG 2 F) :
    let q := Fintype.card F
    let w₁ := 5 * (q - 1) ^ 3
    let w₂ := 4 * (q - 1) ^ 2
    let Fset := (Set.toFinite {Q : PG 3 F | ∃ h : Q ≠ fundamentalPoint 3 F 0,
      tailProject Q h = R}).toFinset
    (∑ Q ∈ Fset, (discreteWYMultiset F).count Q) =
      (if supportSize R = 1 then w₁ + (q - 1) * w₂
       else if supportSize R = 2 then w₂
       else 3 * (q - 1)) ∧
    (∑ Q ∈ Fset, ((discreteWYMultiset F).count Q).choose 2) =
      (if supportSize R = 1 then w₁.choose 2 + (q - 1) * w₂.choose 2
       else if supportSize R = 2 then w₂.choose 2
       else (q - 1) * 3) := by
  classical
  intro q w₁ w₂ Fset
  let liftVec : F → (Fin 4 → F) := fun t ↦ Fin.cons t R.rep
  have hlift_ne : ∀ t : F, liftVec t ≠ 0 := fun t h0 ↦ R.rep_ne_zero <| funext fun i ↦ by
    simpa [liftVec] using congr_fun h0 i.succ
  let liftPt : F → PG 3 F := fun t ↦ Projectivization.mk F (liftVec t) (hlift_ne t)
  have hlift_ne0 : ∀ t : F, liftPt t ≠ fundamentalPoint 3 F 0 := fun t heq ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
    exact R.rep_ne_zero <| funext fun i ↦ by
      have hi := congr_fun hc i.succ
      simpa [liftVec, Pi.single_eq_of_ne (Fin.succ_ne_zero i)] using hi.symm
  have hlift_inj : Function.Injective liftPt := fun t₁ t₂ h ↦ by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
    obtain ⟨i, hi⟩ := Function.ne_iff.mp R.rep_ne_zero
    have hci : c * R.rep i = R.rep i := by simpa [liftVec] using congr_fun hc i.succ
    have hc1 : c = 1 := mul_right_cancel₀ hi (by simpa using hci)
    simpa [liftVec, hc1] using (congr_fun hc 0).symm
  have hlift_tail : ∀ t : F, tailProject (liftPt t) (hlift_ne0 t) = R := fun t ↦ by
    rw [tailProject]; conv_rhs => rw [← R.mk_rep]
    rw [Projectivization.mk_eq_mk_iff']
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F (liftVec t) (hlift_ne t)
    exact ⟨(c : F), funext fun i ↦ by
      simpa [liftPt, liftVec, Units.smul_def] using congr_fun hc i.succ⟩
  have hlift_supp : ∀ t : F, supportSize (liftPt t) =
      (if t = 0 then 0 else 1) + supportSize R := fun t ↦ by
    rw [supportSize_def, supportSize_def]
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F (liftVec t) (hlift_ne t)
    have hrep : ∀ k : Fin 4, (liftPt t).rep k = (c : F) * liftVec t k := fun k ↦ by
      simpa [liftPt, Units.smul_def] using (congr_fun hc k).symm
    let S := (pointSupport R).map ⟨Fin.succ, Fin.succ_injective 3⟩
    have hps : pointSupport (liftPt t) = if t = 0 then S else insert 0 S := by
      ext k; cases k using Fin.cases with
      | zero =>
        simp only [mem_pointSupport_iff, hrep 0, liftVec, Fin.cons_zero]
        by_cases ht : t = 0 <;> simp [ht, S, Units.ne_zero c]
      | succ i =>
        simp only [mem_pointSupport_iff, hrep i.succ, liftVec, Fin.cons_succ]
        by_cases ht : t = 0 <;> simp [ht, S, Units.ne_zero c]
    rw [hps]
    have h0not : (0 : Fin 4) ∉ S := by simp [S]
    by_cases ht : t = 0
    · simp [ht, S]
    · simp [ht, Finset.card_insert_of_notMem h0not, S, add_comm]
  have hfin_eq : Fset = Finset.univ.map ⟨liftPt, hlift_inj⟩ := by
    ext Q; simp only [Fset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    refine ⟨fun ⟨hQ0, htail⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ⟨ht ▸ hlift_ne0 t, ht ▸ hlift_tail t⟩⟩
    rw [tailProject] at htail
    conv_rhs at htail => rw [← R.mk_rep]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp htail
    have hc0 : c ≠ 0 := fun h0 ↦ hQ0 <| by
      have htail0 : ∀ i : Fin 3, Q.rep i.succ = 0 := fun i ↦ by
        simpa [h0] using (congr_fun hc i).symm
      rw [← Q.mk_rep, fundamentalPoint_def, Projectivization.mk_eq_mk_iff']
      refine ⟨Q.rep 0, funext fun k ↦ ?_⟩
      cases k using Fin.cases with
      | zero => simp
      | succ i => simpa using (htail0 i).symm
    refine ⟨c⁻¹ * Q.rep 0, ?_⟩
    change Projectivization.mk F (liftVec (c⁻¹ * Q.rep 0)) _ = Q
    conv_rhs => rw [← Q.mk_rep]
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨c⁻¹, funext fun k ↦ ?_⟩
    cases k using Fin.cases with
    | zero => simp [liftVec]
    | succ i =>
      have hi : c * R.rep i = Q.rep i.succ := congr_fun hc i
      simp only [Pi.smul_apply, smul_eq_mul, liftVec, Fin.cons_succ]
      rw [← hi, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  have hU : (Finset.univ.filter (· ≠ (0 : F))).card = q - 1 := card_filter_ne_zero
  have h1 := one_le_supportSize R
  have h3 := supportSize_le R
  have hsplit : ∀ g : F → ℕ, (∑ t : F, g t) = g 0 + ∑ t ∈ Finset.univ.filter (· ≠ (0 : F)), g t :=
    fun g ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
      congr 2; ext t; simp [and_comm]
  rw [hfin_eq, Finset.sum_map, Finset.sum_map]
  change (∑ t : F, (discreteWYMultiset F).count (liftPt t)) = _ ∧
    (∑ t : F, ((discreteWYMultiset F).count (liftPt t)).choose 2) = _
  rw [hsplit, hsplit]
  have hR_cases : supportSize R = 1 ∨ supportSize R = 2 ∨ supportSize R = 3 := by omega
  rcases hR_cases with hR | hR | hR
  · simp only [hR, ite_true, count_discreteWYMultiset, hlift_supp]
    have hnz1 : ∀ t ∈ Finset.univ.filter (· ≠ (0 : F)),
        (if (if t = 0 then 0 else 1) + 1 = 1 then w₁
         else if (if t = 0 then 0 else 1) + 1 = 2 then w₂
         else if (if t = 0 then 0 else 1) + 1 = 4 then 3 else 0) = w₂ :=
      fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
    have hnz2 : ∀ t ∈ Finset.univ.filter (· ≠ (0 : F)),
        ((if (if t = 0 then 0 else 1) + 1 = 1 then w₁
          else if (if t = 0 then 0 else 1) + 1 = 2 then w₂
          else if (if t = 0 then 0 else 1) + 1 = 4 then 3 else 0)).choose 2 = w₂.choose 2 :=
      fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
    rw [Finset.sum_congr rfl hnz1, Finset.sum_congr rfl hnz2, Finset.sum_const, Finset.sum_const,
      smul_eq_mul, smul_eq_mul, hU]
    simp [q, w₁, w₂]
  · simp only [hR, ite_true, (by decide : (2 : ℕ) ≠ 1), ite_false,
      count_discreteWYMultiset, hlift_supp]
    have hnz1 : ∀ t ∈ Finset.univ.filter (· ≠ (0 : F)),
        (if (if t = 0 then 0 else 1) + 2 = 1 then w₁
         else if (if t = 0 then 0 else 1) + 2 = 2 then w₂
         else if (if t = 0 then 0 else 1) + 2 = 4 then 3 else 0) = 0 :=
      fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
    have hnz2 : ∀ t ∈ Finset.univ.filter (· ≠ (0 : F)),
        ((if (if t = 0 then 0 else 1) + 2 = 1 then w₁
          else if (if t = 0 then 0 else 1) + 2 = 2 then w₂
          else if (if t = 0 then 0 else 1) + 2 = 4 then 3 else 0)).choose 2 = 0 :=
      fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
    rw [Finset.sum_congr rfl hnz1, Finset.sum_congr rfl hnz2]
    simp [q, w₂]
  · simp only [hR, (by decide : (3 : ℕ) ≠ 1), (by decide : (3 : ℕ) ≠ 2), ite_false,
      count_discreteWYMultiset, hlift_supp]
    have hnz1 : ∀ t ∈ Finset.univ.filter (· ≠ (0 : F)),
        (if (if t = 0 then 0 else 1) + 3 = 1 then w₁
         else if (if t = 0 then 0 else 1) + 3 = 2 then w₂
         else if (if t = 0 then 0 else 1) + 3 = 4 then 3 else 0) = 3 :=
      fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
    have hnz2 : ∀ t ∈ Finset.univ.filter (· ≠ (0 : F)),
        ((if (if t = 0 then 0 else 1) + 3 = 1 then w₁
          else if (if t = 0 then 0 else 1) + 3 = 2 then w₂
          else if (if t = 0 then 0 else 1) + 3 = 4 then 3 else 0)).choose 2 = 3 :=
      fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
    rw [Finset.sum_congr rfl hnz1, Finset.sum_congr rfl hnz2, Finset.sum_const,
      smul_eq_mul, hU]
    simp [mul_comm]

/-- For $s = 2$, the real-valued count of $2$-submultisets of $\mathcal{H}_q$ whose span avoids
$P_0$ satisfies
$\beta_{P_0}(\mathcal{H}_q, 2) = 3(q - 1)^3(532 q^3 - 1580 q^2 + 1561 q - 524) / 2$. -/
theorem betaCount_two_discreteWYMultiset (F : Type*) [Field F] [Fintype F] :
    (betaCount (fundamentalPoint 3 F 0) (discreteWYMultiset F) 2 : ℝ) =
      let q : ℝ := (Fintype.card F : ℝ)
      3 * (q - 1) ^ 3 * (532 * q ^ 3 - 1580 * q ^ 2 + 1561 * q - 524) / 2 := by
  classical
  have _ : Finite (Fin 3 → F) := Module.finite_of_finite F
  have _ : Fintype (PG 2 F) := Fintype.ofFinite (PG 2 F)
  let G := discreteWYMultiset F
  let P₀ := fundamentalPoint 3 F 0
  let qN := Fintype.card F
  let w₁ := 5 * (qN - 1) ^ 3
  let w₂ := 4 * (qN - 1) ^ 2
  obtain ⟨g, hg⟩ := exists_enumeration_fin G
  rw [betaCount_eq_card_powersetCard_univ g P₀ hg 2]
  let U₀ : Finset (Fin G.card) := Finset.univ.filter (fun k ↦ g k ≠ P₀)
  have hcard_filter_eq : ∀ Q : PG 3 F, (Finset.univ.filter (fun k ↦ g k = Q)).card = G.count Q :=
    fun Q ↦ by
      have hcnt : G.count Q = (Finset.univ.val.map g).count Q := by rw [hg]
      rw [hcnt, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
        ← Finset.card_val, Finset.filter_val]
      exact congr_arg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)
  have hP0_card : (Finset.univ.filter (fun k ↦ g k = P₀)).card = w₁ := by
    rw [hcard_filter_eq, count_discreteWYMultiset, supportSize_fundamentalPoint]
    simp [w₁, qN]
  have hU₀_card : U₀.card = 42 * (qN - 1) ^ 3 := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.card)))
      (p := fun k ↦ g k ≠ P₀)
    simp only [not_not, Finset.card_univ, Fintype.card_fin] at hcomp
    have hGcard : G.card = 47 * (qN - 1) ^ 3 := card_discreteWYMultiset F
    rw [hP0_card] at hcomp
    change U₀.card + w₁ = G.card at hcomp
    dsimp only [w₁, qN] at hcomp hGcard ⊢
    omega
  have hfilter_U₀ : ((Finset.univ : Finset (Fin G.card)).powersetCard 2).filter
      (fun I : Finset (Fin G.card) ↦ P₀ ∉ Projectivization.Subspace.span (g '' (I : Set _))) =
      (U₀.powersetCard 2).filter
        (fun I : Finset (Fin G.card) ↦ P₀ ∉ Projectivization.Subspace.span (g '' (I : Set _))) := by
    ext I; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard_univ,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hc, hnot⟩ ↦ ⟨⟨fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun hgk ↦
      hnot (hgk ▸ Projectivization.Subspace.subset_span _ ⟨k, hk, rfl⟩)⟩, hc⟩, hnot⟩,
      fun ⟨⟨_, hc⟩, hnot⟩ ↦ ⟨hc, hnot⟩⟩
  rw [hfilter_U₀]
  let bad : Finset (Finset (Fin G.card)) := (U₀.powersetCard 2).filter
    (fun I : Finset (Fin G.card) ↦ P₀ ∈ Projectivization.Subspace.span (g '' (I : Set _)))
  have hgood_add_bad : ((U₀.powersetCard 2).filter
      (fun I : Finset (Fin G.card) ↦ P₀ ∉ Projectivization.Subspace.span (g '' (I : Set _)))).card +
      bad.card = (42 * (qN - 1) ^ 3).choose 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := U₀.powersetCard 2)
      (p := fun I : Finset (Fin G.card) ↦ P₀ ∈ Projectivization.Subspace.span (g '' (I : Set _)))
    rw [Finset.card_powersetCard, hU₀_card] at h
    simpa only [bad, add_comm] using h
  let fiberIdx (R : PG 2 F) : Finset (Fin G.card) :=
    U₀.filter (fun k ↦ ∃ h : g k ≠ P₀, tailProject (g k) h = R)
  let eqPairs (R : PG 2 F) : Finset (Finset (Fin G.card)) :=
    ((fiberIdx R).powersetCard 2).filter (fun I ↦ ∀ k₁ ∈ I, ∀ k₂ ∈ I, g k₁ = g k₂)
  have hbad_eq : bad = Finset.univ.biUnion
      (fun R : PG 2 F ↦ (fiberIdx R).powersetCard 2 \ eqPairs R) := by
    ext I
    simp only [bad, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨hIU, hIc⟩, hspan⟩ ↦ ?_, fun ⟨R, ⟨hIF, hIc⟩, hnotEq⟩ ↦ ?_⟩
    · obtain ⟨k₁, k₂, hk12, rfl⟩ := Finset.card_eq_two.mp hIc
      have hk₁ : g k₁ ≠ P₀ := (Finset.mem_filter.mp (hIU (Finset.mem_insert_self _ _))).2
      have hk₂ : g k₂ ≠ P₀ :=
        (Finset.mem_filter.mp (hIU (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
      rw [show g '' (({k₁, k₂} : Finset _) : Set _) = {g k₁, g k₂} by simp,
        p0_mem_span_pair_iff_tailProject_eq hk₁ hk₂] at hspan
      refine ⟨tailProject (g k₁) hk₁, ⟨?_, Finset.card_pair hk12⟩, ?_⟩
      · intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Finset.mem_filter.mpr ⟨hIU (Finset.mem_insert_self _ _), hk₁, rfl⟩
        · have hkeq := Finset.mem_singleton.mp hk'; subst hkeq
          exact Finset.mem_filter.mpr
            ⟨hIU (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), hk₂, hspan.2.symm⟩
      · intro heq
        exact hspan.1 ((Finset.mem_filter.mp heq).2 k₁ (Finset.mem_insert_self _ _) k₂
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    · refine ⟨⟨hIF.trans (Finset.filter_subset _ _), hIc⟩, ?_⟩
      obtain ⟨k₁, k₂, hk12, rfl⟩ := Finset.card_eq_two.mp hIc
      obtain ⟨hk₁, ht₁⟩ := (Finset.mem_filter.mp (hIF (Finset.mem_insert_self _ _))).2
      obtain ⟨hk₂, ht₂⟩ :=
        (Finset.mem_filter.mp (hIF (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2
      have hne : g k₁ ≠ g k₂ := fun heq ↦ hnotEq <| Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨hIF, Finset.card_pair hk12⟩, fun a ha b hb ↦ by
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · rfl
          · exact Finset.mem_singleton.mp hb' ▸ heq
          · exact Finset.mem_singleton.mp ha' ▸ heq.symm
          · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']⟩
      rw [show g '' (({k₁, k₂} : Finset _) : Set _) = {g k₁, g k₂} by simp,
        p0_mem_span_pair_iff_tailProject_eq hk₁ hk₂]
      exact ⟨hne, ht₁.trans ht₂.symm⟩
  have hdisj_bad : ((Finset.univ : Finset (PG 2 F)) : Set (PG 2 F)).PairwiseDisjoint
      (fun R : PG 2 F ↦ (fiberIdx R).powersetCard 2 \ eqPairs R) := by
    intro R₁ _ R₂ _ hne
    change Disjoint _ _; rw [Finset.disjoint_left]; intro I hI₁ hI₂
    rw [Finset.mem_sdiff, Finset.mem_powersetCard] at hI₁ hI₂
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    obtain ⟨_, ht1⟩ := (Finset.mem_filter.mp (hI₁.1.1 hk)).2
    obtain ⟨_, ht2⟩ := (Finset.mem_filter.mp (hI₂.1.1 hk)).2
    exact hne (ht1.symm.trans ht2)
  have hfiberIdx_card : ∀ R : PG 2 F, (fiberIdx R).card =
      ∑ Q ∈ (Set.toFinite {Q : PG 3 F | ∃ h : Q ≠ P₀, tailProject Q h = R}).toFinset,
        G.count Q := fun R ↦ by
    let Fset := (Set.toFinite {Q : PG 3 F | ∃ h : Q ≠ P₀, tailProject Q h = R}).toFinset
    have hbiU : fiberIdx R = Fset.biUnion (fun Q ↦ Finset.univ.filter (fun k ↦ g k = Q)) := by
      ext k; simp only [fiberIdx, U₀, Fset, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, h, ht⟩ ↦ ⟨g k, ⟨h, ht⟩, rfl⟩,
        fun ⟨Q, ⟨h, ht⟩, heq⟩ ↦ ⟨heq ▸ h, heq ▸ h, heq ▸ ht⟩⟩
    have hdisjQ : (Fset : Set (PG 3 F)).PairwiseDisjoint
        (fun Q ↦ Finset.univ.filter (fun k ↦ g k = Q)) := by
      intro Q₁ _ Q₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro k hk₁ hk₂
      exact hne ((Finset.mem_filter.mp hk₁).2.symm.trans (Finset.mem_filter.mp hk₂).2)
    rw [hbiU, Finset.card_biUnion hdisjQ]
    exact Finset.sum_congr rfl fun Q _ ↦ hcard_filter_eq Q
  have heqPairs_card : ∀ R : PG 2 F, (eqPairs R).card =
      ∑ Q ∈ (Set.toFinite {Q : PG 3 F | ∃ h : Q ≠ P₀, tailProject Q h = R}).toFinset,
        (G.count Q).choose 2 := fun R ↦ by
    let Fset := (Set.toFinite {Q : PG 3 F | ∃ h : Q ≠ P₀, tailProject Q h = R}).toFinset
    have hbiU : eqPairs R = Fset.biUnion
        (fun Q ↦ (Finset.univ.filter (fun k ↦ g k = Q)).powersetCard 2) := by
      ext I; simp only [eqPairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_biUnion,
        Fset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      refine ⟨fun ⟨⟨hIF, hIc⟩, hall⟩ ↦ ?_, fun ⟨Q, ⟨hQ0, hQR⟩, hsub, hIc⟩ ↦ ?_⟩
      · obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
        refine ⟨g k₀, (Finset.mem_filter.mp (hIF hk₀)).2, fun k hk ↦ ?_, hIc⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hall k hk k₀ hk₀⟩
      · refine ⟨⟨fun k hk ↦ ?_, hIc⟩, fun k₁ hk₁ k₂ hk₂ ↦
          (Finset.mem_filter.mp (hsub hk₁)).2.trans (Finset.mem_filter.mp (hsub hk₂)).2.symm⟩
        have hgk := (Finset.mem_filter.mp (hsub hk)).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgk ▸ hQ0⟩,
          hgk ▸ hQ0, hgk ▸ hQR⟩
    have hdisjQ : (Fset : Set (PG 3 F)).PairwiseDisjoint
        (fun Q ↦ (Finset.univ.filter (fun k ↦ g k = Q)).powersetCard 2) := by
      intro Q₁ _ Q₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro I hI₁ hI₂
      rw [Finset.mem_powersetCard] at hI₁ hI₂
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
      exact hne ((Finset.mem_filter.mp (hI₁.1 hk)).2.symm.trans (Finset.mem_filter.mp (hI₂.1 hk)).2)
    rw [hbiU, Finset.card_biUnion hdisjQ]
    refine Finset.sum_congr rfl fun Q _ ↦ ?_
    rw [Finset.card_powersetCard, hcard_filter_eq]
  have hbad_cast : (bad.card : ℝ) =
      3 * (((w₁ + (qN - 1) * w₂).choose 2 : ℝ) - (w₁.choose 2 : ℝ) -
          ((qN - 1 : ℕ) : ℝ) * (w₂.choose 2 : ℝ)) +
        (((qN - 1) ^ 2 : ℕ) : ℝ) * (((3 * (qN - 1)).choose 2 : ℝ) - 3 * ((qN - 1 : ℕ) : ℝ)) := by
    rw [hbad_eq, Finset.card_biUnion hdisj_bad, Nat.cast_sum]
    have hterm : ∀ R : PG 2 F, ((((fiberIdx R).powersetCard 2 \ eqPairs R).card : ℕ) : ℝ) =
        if supportSize R = 1 then
          ((w₁ + (qN - 1) * w₂).choose 2 : ℝ) - (w₁.choose 2 : ℝ) -
            ((qN - 1 : ℕ) : ℝ) * (w₂.choose 2 : ℝ)
        else if supportSize R = 2 then 0
        else ((3 * (qN - 1)).choose 2 : ℝ) - 3 * ((qN - 1 : ℕ) : ℝ) := fun R ↦ by
      have hsub : eqPairs R ⊆ (fiberIdx R).powersetCard 2 := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub),
        Finset.card_powersetCard, hfiberIdx_card, heqPairs_card]
      obtain ⟨hfc, hsc⟩ := card_fiber_tailProject_discreteWY R
      rw [hfc, hsc]
      have h1 := one_le_supportSize R; have h3 := supportSize_le R
      rcases (by omega : supportSize R = 1 ∨ supportSize R = 2 ∨ supportSize R = 3) with
        hR | hR | hR
      · simp only [hR, ↓reduceIte, Nat.cast_add, Nat.cast_mul, w₁, qN, w₂]; ring
      · simp [hR]
      · simp only [hR, OfNat.ofNat_ne_one, ↓reduceIte, Nat.succ_ne_self, Nat.cast_mul,
          Nat.cast_ofNat, sub_right_inj, qN]; ring
    simp_rw [hterm]
    let S₁ := supportStratum 2 F 1
    let S₂ := supportStratum 2 F 2
    let S₃ := supportStratum 2 F 3
    have huniv : (Finset.univ : Finset (PG 2 F)) = (S₁ ∪ S₂) ∪ S₃ := by
      ext R; simp only [Finset.mem_univ, Finset.mem_union, S₁, S₂, S₃, mem_supportStratum_iff,
        true_iff]
      have h1 := one_le_supportSize R; have h3 := supportSize_le R; omega
    have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun R h1 h2 ↦ by
      simp only [S₁, S₂, mem_supportStratum_iff] at h1 h2; omega
    have hd123 : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_left.mpr fun R h12 h3 ↦ by
      simp only [Finset.mem_union, S₁, S₂, S₃, mem_supportStratum_iff] at h12 h3
      rcases h12 with h | h <;> omega
    rw [huniv, Finset.sum_union hd123, Finset.sum_union hd12]
    have hs1 : (∑ R ∈ S₁, if supportSize R = 1 then
          ((w₁ + (qN - 1) * w₂).choose 2 : ℝ) - (w₁.choose 2 : ℝ) -
            ((qN - 1 : ℕ) : ℝ) * (w₂.choose 2 : ℝ)
        else if supportSize R = 2 then 0
        else ((3 * (qN - 1)).choose 2 : ℝ) - 3 * ((qN - 1 : ℕ) : ℝ)) =
        3 * (((w₁ + (qN - 1) * w₂).choose 2 : ℝ) - (w₁.choose 2 : ℝ) -
          ((qN - 1 : ℕ) : ℝ) * (w₂.choose 2 : ℝ)) := by
      have hcongr : ∀ R ∈ S₁, (if supportSize R = 1 then
            ((w₁ + (qN - 1) * w₂).choose 2 : ℝ) - (w₁.choose 2 : ℝ) -
              ((qN - 1 : ℕ) : ℝ) * (w₂.choose 2 : ℝ)
          else if supportSize R = 2 then 0
          else ((3 * (qN - 1)).choose 2 : ℝ) - 3 * ((qN - 1 : ℕ) : ℝ)) =
          ((w₁ + (qN - 1) * w₂).choose 2 : ℝ) - (w₁.choose 2 : ℝ) -
            ((qN - 1 : ℕ) : ℝ) * (w₂.choose 2 : ℝ) := fun R hR ↦ by
        rw [mem_supportStratum_iff.mp hR]; simp
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
        card_supportStratum 2 F (by decide)]
      norm_num
    have hs2 : (∑ R ∈ S₂, if supportSize R = 1 then
          ((w₁ + (qN - 1) * w₂).choose 2 : ℝ) - (w₁.choose 2 : ℝ) -
            ((qN - 1 : ℕ) : ℝ) * (w₂.choose 2 : ℝ)
        else if supportSize R = 2 then 0
        else ((3 * (qN - 1)).choose 2 : ℝ) - 3 * ((qN - 1 : ℕ) : ℝ)) = 0 :=
      Finset.sum_eq_zero fun R hR ↦ by rw [mem_supportStratum_iff.mp hR]; simp
    have hs3 : (∑ R ∈ S₃, if supportSize R = 1 then
          ((w₁ + (qN - 1) * w₂).choose 2 : ℝ) - (w₁.choose 2 : ℝ) -
            ((qN - 1 : ℕ) : ℝ) * (w₂.choose 2 : ℝ)
        else if supportSize R = 2 then 0
        else ((3 * (qN - 1)).choose 2 : ℝ) - 3 * ((qN - 1 : ℕ) : ℝ)) =
        (((qN - 1) ^ 2 : ℕ) : ℝ) * (((3 * (qN - 1)).choose 2 : ℝ) - 3 * ((qN - 1 : ℕ) : ℝ)) := by
      have hcongr : ∀ R ∈ S₃, (if supportSize R = 1 then
            ((w₁ + (qN - 1) * w₂).choose 2 : ℝ) - (w₁.choose 2 : ℝ) -
              ((qN - 1 : ℕ) : ℝ) * (w₂.choose 2 : ℝ)
          else if supportSize R = 2 then 0
          else ((3 * (qN - 1)).choose 2 : ℝ) - 3 * ((qN - 1 : ℕ) : ℝ)) =
          ((3 * (qN - 1)).choose 2 : ℝ) - 3 * ((qN - 1 : ℕ) : ℝ) := fun R hR ↦ by
        rw [mem_supportStratum_iff.mp hR]; simp
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
        card_supportStratum 2 F (by decide)]
      dsimp only [qN]; norm_num
    rw [hs1, hs2, hs3, add_zero]
  have hcast := congr_arg (Nat.cast (R := ℝ)) hgood_add_bad
  push_cast at hcast
  rw [hbad_cast] at hcast
  simp only [nat_choose_two_cast] at hcast
  have hq : 2 ≤ qN := Fintype.one_lt_card
  have hqm1 : ((qN - 1 : ℕ) : ℝ) = (qN : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ qN)]; simp
  have hw1 : (w₁ : ℝ) = 5 * ((qN : ℝ) - 1) ^ 3 := by dsimp only [w₁]; push_cast; rw [hqm1]
  have hw2 : (w₂ : ℝ) = 4 * ((qN : ℝ) - 1) ^ 2 := by dsimp only [w₂]; push_cast; rw [hqm1]
  push_cast at hcast
  rw [hqm1, hw1, hw2] at hcast
  dsimp only
  linarith

/-! ### 2. Rational Clearing Identity and Proposition `prop:fullstrata` -/

private def wyD (qr : ℝ) : ℝ := (47 * (qr - 1) ^ 3 - 1) * (47 * (qr - 1) ^ 3 - 2)

private noncomputable def wyT (qr m : ℝ) : ℝ :=
  m * (m - 1) * (m - 2) / (wyD qr * (47 * (qr - 1) ^ 3 - m))

private lemma wyD_pos {qr : ℝ} (hqr : 2 ≤ qr) : 0 < wyD qr := by
  have h1 : (1 : ℝ) ≤ (qr - 1) ^ 3 := one_le_pow₀ (by linarith)
  exact mul_pos (by linarith) (by linarith)

private lemma wyT_pure {qr m c K M P : ℝ} (hqr : 2 ≤ qr) (hK : 0 < K) (hM : 0 < M)
    (hden : 47 * (qr - 1) ^ 3 - m = K * M)
    (hnum : c * (m * (m - 1) * (m - 2)) = P * M) :
    c * wyT qr m = P / (K * wyD qr) := by
  have hD := wyD_pos hqr
  rw [wyT, ← mul_div_assoc, hden, div_eq_div_iff (by positivity) (by positivity)]
  calc c * (m * (m - 1) * (m - 2)) * (K * wyD qr)
      = (P * M) * (K * wyD qr) := by rw [hnum]
    _ = P * (wyD qr * (K * M)) := by ring

private lemma wyT_pf {qr m c N K M G P : ℝ} (hqr : 2 ≤ qr) (hG : 0 < G) (hK : 0 < K) (hM : 0 < M)
    (hden : 47 * (qr - 1) ^ 3 - m = M * G)
    (hpoly : c * (m * (m - 1) * (m - 2)) * K - N * M * wyD qr = P * M * G) :
    c * wyT qr m - N / (K * G) = P / (K * wyD qr) := by
  have hD := wyD_pos hqr
  have h1 : wyD qr * (M * G) ≠ 0 := by positivity
  have h2 : K * G ≠ 0 := by positivity
  have h3 : K * wyD qr ≠ 0 := by positivity
  rw [wyT, ← mul_div_assoc, hden, div_sub_div _ _ h1 h2, div_eq_div_iff (mul_ne_zero h1 h2) h3]
  calc (c * (m * (m - 1) * (m - 2)) * (K * G) - wyD qr * (M * G) * N) * (K * wyD qr)
      = (c * (m * (m - 1) * (m - 2)) * K - N * M * wyD qr) * G * K * wyD qr := by ring
    _ = (P * M * G) * G * K * wyD qr := by rw [hpoly]
    _ = P * (wyD qr * (M * G) * (K * G)) := by ring

private lemma wy_grp_base {qr : ℝ} (hqr : 2 ≤ qr) :
    let W1 : ℝ := 5 * (qr - 1) ^ 3
    let W2 : ℝ := 4 * (qr - 1) ^ 2
    (1 + 42 * (qr - 1) ^ 3 / (47 * (qr - 1) ^ 3 - 1) +
        3 * (qr - 1) ^ 3 * (532 * qr ^ 3 - 1580 * qr ^ 2 + 1561 * qr - 524) / 2 /
          ((47 * (qr - 1) ^ 3 - 1) * (47 * (qr - 1) ^ 3 - 1 - 1) / 2)) +
      wyT qr (3 * W1 + 3 * (qr - 1) * W2) +
      (-(qr - 1) * 3) * wyT qr (2 * W1 + (qr - 1) * W2) +
      ((qr - 1) ^ 2 * (qr + 1) * 3) * wyT qr W1 =
      (13750 * qr ^ 9 - 96250 * qr ^ 8 - 109160 * qr ^ 7 + 12711121 * qr ^ 6 -
        70259446 * qr ^ 5 + 169524475 * qr ^ 4 - 222234879 * qr ^ 3 + 165979992 * qr ^ 2 -
        66916293 * qr + 11393928) / (1540 * wyD qr) := by
  intro W1 W2
  have hD := wyD_pos hqr
  have hqm1 : 0 < qr - 1 := by linarith
  have hn1 : 0 < 47 * (qr - 1) ^ 3 - 1 := by
    have : (1 : ℝ) ≤ (qr - 1) ^ 3 := one_le_pow₀ (by linarith); linarith
  have hb0 : 1 + 42 * (qr - 1) ^ 3 / (47 * (qr - 1) ^ 3 - 1) +
      3 * (qr - 1) ^ 3 * (532 * qr ^ 3 - 1580 * qr ^ 2 + 1561 * qr - 524) / 2 /
        ((47 * (qr - 1) ^ 3 - 1) * (47 * (qr - 1) ^ 3 - 1 - 1) / 2) =
      (5779 * qr ^ 6 - 34626 * qr ^ 5 + 86436 * qr ^ 4 - 115322 * qr ^ 3 +
        86925 * qr ^ 2 - 35172 * qr + 5982) / wyD qr := by
    rw [eq_div_iff hD.ne']
    have hD2 : (47 * (qr - 1) ^ 3 - 1) * (47 * (qr - 1) ^ 3 - 1 - 1) / 2 = wyD qr / 2 := by
      dsimp only [wyD]; ring
    rw [hD2, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), add_mul, add_mul, one_mul,
      div_mul_cancel₀ _ hD.ne',
      show 42 * (qr - 1) ^ 3 / (47 * (qr - 1) ^ 3 - 1) * wyD qr =
        42 * (qr - 1) ^ 3 * (47 * (qr - 1) ^ 3 - 2) by
        dsimp only [wyD]; rw [← mul_assoc, div_mul_cancel₀ _ hn1.ne']]
    dsimp only [wyD]; ring
  have hp1 : wyT qr (3 * W1 + 3 * (qr - 1) * W2) =
      (19683 * qr ^ 6 - 118098 * qr ^ 5 + 295245 * qr ^ 4 - 395847 * qr ^ 3 +
        301806 * qr ^ 2 - 124659 * qr + 21924) / (20 * wyD qr) := by
    rw [← one_mul (wyT qr _)]
    exact wyT_pure hqr (by norm_num) (M := (qr - 1) ^ 3) (by positivity)
      (by dsimp only [W1, W2]; ring) (by dsimp only [W1, W2]; ring)
  have hl1 : (-(qr - 1) * 3) * wyT qr (2 * W1 + (qr - 1) * W2) =
      (-2744 * qr ^ 7 + 19208 * qr ^ 6 - 57624 * qr ^ 5 + 96628 * qr ^ 4 - 98392 * qr ^ 3 +
        61152 * qr ^ 2 - 21588 * qr + 3360) / (11 * wyD qr) :=
    wyT_pure hqr (by norm_num) (M := 3 * (qr - 1) ^ 3) (by positivity)
      (by dsimp only [W1, W2]; ring) (by dsimp only [W1, W2]; ring)
  have hpt1 : ((qr - 1) ^ 2 * (qr + 1) * 3) * wyT qr W1 =
      (125 * qr ^ 9 - 875 * qr ^ 8 + 2500 * qr ^ 7 - 3575 * qr ^ 6 + 2050 * qr ^ 5 +
        1375 * qr ^ 4 - 3490 * qr ^ 3 + 2865 * qr ^ 2 - 1185 * qr + 210) / (14 * wyD qr) :=
    wyT_pure hqr (by norm_num) (M := 3 * (qr - 1) ^ 3) (by positivity)
      (by dsimp only [W1]; ring) (by dsimp only [W1]; ring)
  rw [hb0, hp1, hl1, hpt1]
  have hdf : ∀ a k : ℝ, a / (k * wyD qr) = (a / k) / wyD qr := fun a k ↦ by rw [div_div, mul_comm]
  rw [hdf _ 20, hdf _ 11, hdf _ 14, hdf _ 1540, ← add_div, ← add_div, ← add_div]
  congr 1; ring

private lemma wy_grp_47a {qr : ℝ} (hqr : 2 ≤ qr) :
    let W2 : ℝ := 4 * (qr - 1) ^ 2
    ((-(qr - 1) * ((qr - 1) ^ 3 * (qr - 2))) * wyT qr ((qr - 3) * 3) -
        (-3411 * qr ^ 2 + 8703 * qr - 5562) /
          (2209 * (47 * qr ^ 3 - 141 * qr ^ 2 + 138 * qr - 38))) +
      (((qr - 1) ^ 2 * (qr + 1) * (qr - 1) ^ 3) * wyT qr 3 -
        (846 * qr ^ 2 - 1692 * qr + 873) /
          (2209 * (47 * qr ^ 3 - 141 * qr ^ 2 + 141 * qr - 50))) +
      ((-(qr - 1) * (6 * (qr - 1) ^ 3)) * wyT qr (W2 + (qr - 2) * 3) -
        (11467308 * qr ^ 2 - 27062628 * qr + 15125322) /
          (4879681 * (47 * qr ^ 3 - 145 * qr ^ 2 + 146 * qr - 45))) +
      (((qr - 1) ^ 2 * (qr + 1) * (6 * (qr - 1))) * wyT qr W2 -
        150528 / (4879681 * (47 * qr - 51))) =
      (-212064 * qr ^ 6 - 4334058 * qr ^ 5 + 26461611 * qr ^ 4 - 59205336 * qr ^ 3 +
        65566692 * qr ^ 2 - 36364464 * qr + 8100963) / (103823 * wyD qr) := by
  intro W2
  let s : ℝ := qr - 2
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hqm1 : 0 < qr - 1 := by linarith
  have hg1 : 0 < 47 * qr ^ 3 - 141 * qr ^ 2 + 138 * qr - 38 := by
    rw [show 47 * qr ^ 3 - 141 * qr ^ 2 + 138 * qr - 38 =
      47 * s ^ 3 + 141 * s ^ 2 + 138 * s + 50 by dsimp only [s]; ring]; positivity
  have hg5 : 0 < 47 * qr ^ 3 - 141 * qr ^ 2 + 141 * qr - 50 := by
    rw [show 47 * qr ^ 3 - 141 * qr ^ 2 + 141 * qr - 50 =
      47 * s ^ 3 + 141 * s ^ 2 + 141 * s + 44 by dsimp only [s]; ring]; positivity
  have hg2 : 0 < 47 * qr ^ 3 - 145 * qr ^ 2 + 146 * qr - 45 := by
    rw [show 47 * qr ^ 3 - 145 * qr ^ 2 + 146 * qr - 45 =
      47 * s ^ 3 + 137 * s ^ 2 + 130 * s + 43 by dsimp only [s]; ring]; positivity
  have hp1 := wyT_pf hqr hg1 (K := 2209) (M := 1) (N := -3411 * qr ^ 2 + 8703 * qr - 5562)
    (c := -(qr - 1) * ((qr - 1) ^ 3 * (qr - 2))) (m := (qr - 3) * 3)
    (P := 159048 * qr ^ 5 - 873495 * qr ^ 4 + 1896873 * qr ^ 3 - 2039283 * qr ^ 2 +
      1086105 * qr - 229158) (by norm_num) (by norm_num) (by ring) (by dsimp only [wyD]; ring)
  have hp5 := wyT_pf hqr hg5 (K := 2209) (M := 1) (N := 846 * qr ^ 2 - 1692 * qr + 873)
    (c := (qr - 1) ^ 2 * (qr + 1) * (qr - 1) ^ 3) (m := 3)
    (P := -39762 * qr ^ 5 + 198810 * qr ^ 4 - 398607 * qr ^ 3 + 401145 * qr ^ 2 -
      202899 * qr + 41331) (by norm_num) (by norm_num) (by ring) (by dsimp only [wyD]; ring)
  have hp2 := wyT_pf hqr hg2 (K := 4879681) (M := 1)
    (N := 11467308 * qr ^ 2 - 27062628 * qr + 15125322)
    (c := -(qr - 1) * (6 * (qr - 1) ^ 3)) (m := W2 + (qr - 2) * 3)
    (P := -39868032 * qr ^ 7 + 185980128 * qr ^ 6 - 775756620 * qr ^ 5 + 2795361378 * qr ^ 4 -
      5775174162 * qr ^ 3 + 6354285414 * qr ^ 2 - 3519449958 * qr + 774935184)
    (by norm_num) (by norm_num) (by dsimp only [W2]; ring) (by dsimp only [W2, wyD]; ring)
  have hp6 := wyT_pf hqr (G := 47 * qr - 51) (by linarith) (K := 4879681) (M := (qr - 1) ^ 2)
    (N := 150528) (c := (qr - 1) ^ 2 * (qr + 1) * (6 * (qr - 1))) (m := W2)
    (P := 39868032 * qr ^ 7 - 195947136 * qr ^ 6 + 308553120 * qr ^ 5 - 61286496 * qr ^ 4 -
      317146224 * qr ^ 3 + 345995952 * qr ^ 2 - 140681904 * qr + 20719920)
    (by norm_num) (by positivity) (by dsimp only [W2]; ring) (by dsimp only [W2, wyD]; ring)
  rw [hp1, hp5, hp2, hp6]
  have hdf : ∀ a k : ℝ, a / (k * wyD qr) = (a / k) / wyD qr := fun a k ↦ by rw [div_div, mul_comm]
  rw [hdf _ 2209, hdf _ 2209, hdf _ 4879681, hdf _ 4879681, hdf _ 103823,
    ← add_div, ← add_div, ← add_div]
  congr 1; ring

private lemma wy_grp_47b {qr : ℝ} (hqr : 2 ≤ qr) :
    let W2 : ℝ := 4 * (qr - 1) ^ 2
    ((-(qr - 1) * (4 * (qr - 1) ^ 2)) * wyT qr (3 * W2) +
        82944 / (103823 * (47 * qr - 59))) +
      ((-(qr - 1) * (3 * (qr - 1) ^ 2)) * wyT qr (2 * W2 + (qr - 1) * 3) -
        (128235 - 153147 * qr) / (103823 * (47 * qr ^ 2 - 102 * qr + 52))) +
      ((qr - 1) ^ 3 * wyT qr (6 * W2 + ((qr - 1) * (qr - 2) + 1) * 3) -
        (600813 * qr ^ 2 - 1174806 * qr + 630081) /
          (103823 * (47 * qr ^ 3 - 168 * qr ^ 2 + 198 * qr - 80))) =
      (24818115 * qr ^ 6 - 163859202 * qr ^ 5 + 449151552 * qr ^ 4 - 654867168 * qr ^ 3 +
        535813677 * qr ^ 2 - 233301420 * qr + 42251406) / (103823 * wyD qr) := by
  intro W2
  let s : ℝ := qr - 2
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hqm1 : 0 < qr - 1 := by linarith
  have hg10 : 0 < 47 * qr ^ 2 - 102 * qr + 52 := by
    rw [show 47 * qr ^ 2 - 102 * qr + 52 = 47 * s ^ 2 + 86 * s + 36 by dsimp only [s]; ring]
    positivity
  have hg11 : 0 < 47 * qr ^ 3 - 168 * qr ^ 2 + 198 * qr - 80 := by
    rw [show 47 * qr ^ 3 - 168 * qr ^ 2 + 198 * qr - 80 =
      47 * s ^ 3 + 114 * s ^ 2 + 90 * s + 20 by dsimp only [s]; ring]; positivity
  have hp8 := wyT_pf hqr (G := 47 * qr - 59) (by linarith) (K := 103823) (M := (qr - 1) ^ 2)
    (N := -82944) (c := -(qr - 1) * (4 * (qr - 1) ^ 2)) (m := 3 * W2)
    (P := -15268608 * qr ^ 6 + 91611648 * qr ^ 5 - 225211968 * qr ^ 4 + 291078144 * qr ^ 3 -
      209262048 * qr ^ 2 + 79636800 * qr - 12597792)
    (by norm_num) (by positivity) (by dsimp only [W2]; ring) (by dsimp only [W2, wyD]; ring)
  rw [neg_div, sub_neg_eq_add] at hp8
  have hp10 := wyT_pf hqr hg10 (K := 103823) (M := qr - 1) (N := 128235 - 153147 * qr)
    (c := -(qr - 1) * (3 * (qr - 1) ^ 2)) (m := 2 * W2 + (qr - 1) * 3)
    (P := -3393024 * qr ^ 6 + 23161365 * qr ^ 5 - 63639081 * qr ^ 4 + 91974018 * qr ^ 3 -
      74911890 * qr ^ 2 + 32951559 * qr - 6159555)
    (by norm_num) hqm1 (by dsimp only [W2]; ring) (by dsimp only [W2, wyD]; ring)
  have hp11 := wyT_pf hqr hg11 (K := 103823) (M := 1)
    (N := 600813 * qr ^ 2 - 1174806 * qr + 630081)
    (c := (qr - 1) ^ 3) (m := 6 * W2 + ((qr - 1) * (qr - 2) + 1) * 3)
    (P := 43479747 * qr ^ 6 - 278632215 * qr ^ 5 + 738002601 * qr ^ 4 - 1037919330 * qr ^ 3 +
      819987615 * qr ^ 2 - 345889779 * qr + 61008753)
    (by norm_num) (by norm_num) (by dsimp only [W2]; ring) (by dsimp only [W2, wyD]; ring)
  rw [hp8, hp10, hp11, ← add_div, ← add_div]
  congr 1; ring

private lemma wy_grp_small {qr : ℝ} (hqr : 2 ≤ qr) :
    let W1 : ℝ := 5 * (qr - 1) ^ 3
    let W2 : ℝ := 4 * (qr - 1) ^ 2
    ((3 * (qr - 1)) * wyT qr (2 * W1 + qr * W2 + (qr - 1) ^ 2 * 3) -
        2303 / (363 * (33 * qr - 40))) +
      ((-(qr - 1) * (9 * (qr - 1))) * wyT qr (W1 + W2) + 188 / (1029 * (21 * qr - 23))) +
      ((3 * (qr - 1) ^ 2) * wyT qr (W1 + 3 * W2 + (qr - 1) * (qr - 2) * 3) -
        (188 - 705 * qr) / (2744 * (14 * qr ^ 2 - 33 * qr + 20))) +
      ((-(qr - 1) * (3 * (qr - 1) ^ 2)) * wyT qr (W1 + (qr - 1) * 3) -
        (-47 * qr + 47) / (196 * (14 * qr ^ 2 - 28 * qr + 13))) =
      (-8893500 * qr ^ 9 + 62254500 * qr ^ 8 + 70604688 * qr ^ 7 - 863915317 * qr ^ 6 +
        1495205454 * qr ^ 5 - 305834115 * qr ^ 4 - 1766549863 * qr ^ 3 + 2234248086 * qr ^ 2 -
        1147737351 * qr + 232616328) / (996072 * wyD qr) := by
  intro W1 W2
  let s : ℝ := qr - 2
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hqm1 : 0 < qr - 1 := by linarith
  have hg7 : 0 < 14 * qr ^ 2 - 33 * qr + 20 := by
    rw [show 14 * qr ^ 2 - 33 * qr + 20 = 14 * s ^ 2 + 23 * s + 10 by dsimp only [s]; ring]
    positivity
  have hg9 : 0 < 14 * qr ^ 2 - 28 * qr + 13 := by
    rw [show 14 * qr ^ 2 - 28 * qr + 13 = 14 * s ^ 2 + 28 * s + 13 by dsimp only [s]; ring]
    positivity
  have hp3 := wyT_pf hqr (G := 33 * qr - 40) (by linarith) (K := 363) (M := (qr - 1) ^ 2)
    (N := 2303) (c := 3 * (qr - 1)) (m := 2 * W1 + qr * W2 + (qr - 1) ^ 2 * 3)
    (P := 90552 * qr ^ 7 - 478828 * qr ^ 6 + 918015 * qr ^ 5 - 596379 * qr ^ 4 - 410914 * qr ^ 3 +
      911694 * qr ^ 2 - 555177 * qr + 121695)
    (by norm_num) (by positivity) (by dsimp only [W1, W2]; ring) (by dsimp only [W1, W2, wyD]; ring)
  have hp4 := wyT_pf hqr (G := 21 * qr - 23) (by linarith) (K := 2058) (M := 2 * (qr - 1) ^ 2)
    (N := -376) (c := -(qr - 1) * (9 * (qr - 1))) (m := W1 + W2)
    (P := -55125 * qr ^ 8 + 303450 * qr ^ 7 - 699590 * qr ^ 6 + 945165 * qr ^ 5 - 937905 * qr ^ 4 +
      784528 * qr ^ 3 - 517314 * qr ^ 2 + 217281 * qr - 40866)
    (by norm_num) (by positivity) (by dsimp only [W1, W2]; ring) (by dsimp only [W1, W2, wyD]; ring)
  rw [neg_div, sub_neg_eq_add, show (376 : ℝ) / (2058 * (21 * qr - 23)) =
    188 / (1029 * (21 * qr - 23)) by
      rw [div_eq_div_iff (by nlinarith) (by nlinarith)]; ring] at hp4
  have hp7 := wyT_pf hqr hg7 (K := 2744) (M := 3 * (qr - 1)) (N := 188 - 705 * qr)
    (c := 3 * (qr - 1) ^ 2) (m := W1 + 3 * W2 + (qr - 1) * (qr - 2) * 3)
    (P := 24500 * qr ^ 8 + 33250 * qr ^ 7 - 221225 * qr ^ 6 - 16720 * qr ^ 5 + 355687 * qr ^ 4 +
      486217 * qr ^ 3 - 1489488 * qr ^ 2 + 1086357 * qr - 257544)
    (by norm_num) (by positivity) (by dsimp only [W1, W2]; ring) (by dsimp only [W1, W2, wyD]; ring)
  have hp9 := wyT_pf hqr hg9 (K := 196) (M := 3 * (qr - 1)) (N := -47 * qr + 47)
    (c := -(qr - 1) * (3 * (qr - 1) ^ 2)) (m := W1 + (qr - 1) * 3)
    (P := -1750 * qr ^ 9 + 15750 * qr ^ 8 - 66275 * qr ^ 7 + 170975 * qr ^ 6 - 290283 * qr ^ 5 +
      325750 * qr ^ 4 - 235185 * qr ^ 3 + 103035 * qr ^ 2 - 24369 * qr + 2352)
    (by norm_num) (by positivity) (by dsimp only [W1]; ring) (by dsimp only [W1, wyD]; ring)
  rw [hp3, hp4, hp7, hp9]
  have hdf : ∀ a k : ℝ, a / (k * wyD qr) = (a / k) / wyD qr := fun a k ↦ by rw [div_div, mul_comm]
  rw [hdf _ 363, hdf _ 2058, hdf _ 2744, hdf _ 196, hdf _ 996072,
    ← add_div, ← add_div, ← add_div]
  congr 1; ring

/-- Rational clearing identity equating the plane-line-point inclusion-exclusion sum for
$\mathcal{H}_q$ over every integer $q \ge 2$ to `discreteWYExpectationFormula q`. -/
theorem discreteWY_sum_eq_formula {q : ℕ} (hq : 2 ≤ q) :
    let n : ℕ := 47 * (q - 1) ^ 3
    let w₁ : ℕ := 5 * (q - 1) ^ 3
    let w₂ : ℕ := 4 * (q - 1) ^ 2
    let qr : ℝ := (q : ℝ)
    1 + ((42 * (q - 1) ^ 3 : ℕ) : ℝ) / ((n - 1).choose 1 : ℝ) +
      (3 * (qr - 1) ^ 3 * (532 * qr ^ 3 - 1580 * qr ^ 2 + 1561 * qr - 524) / 2) /
        ((n - 1).choose 2 : ℝ) +
      ((binomialRatioSum n (3 * w₁ + 3 * (q - 1) * w₂) +
          3 * ((q - 1 : ℕ) : ℝ) * binomialRatioSum n (2 * w₁ + q * w₂ + (q - 1) ^ 2 * 3) +
          3 * (((q - 1) ^ 2 : ℕ) : ℝ) * binomialRatioSum n (w₁ + 3 * w₂ + (q - 1) * (q - 2) * 3) +
          (((q - 1) ^ 3 : ℕ) : ℝ) * binomialRatioSum n (6 * w₂ + ((q - 1) * (q - 2) + 1) * 3)) -
        (qr - 1) *
          (3 * binomialRatioSum n (2 * w₁ + (q - 1) * w₂) +
            9 * ((q - 1 : ℕ) : ℝ) * binomialRatioSum n (w₁ + w₂) +
            3 * (((q - 1) ^ 2 : ℕ) : ℝ) * binomialRatioSum n (w₁ + (q - 1) * 3) +
            3 * (((q - 1) ^ 2 : ℕ) : ℝ) * binomialRatioSum n (2 * w₂ + (q - 1) * 3) +
            4 * (((q - 1) ^ 2 : ℕ) : ℝ) * binomialRatioSum n (3 * w₂) +
            6 * (((q - 1) ^ 3 : ℕ) : ℝ) * binomialRatioSum n (w₂ + (q - 2) * 3) +
            (((q - 1) ^ 3 * (q - 2) : ℕ) : ℝ) * binomialRatioSum n ((q - 3) * 3)) +
        (qr - 1) ^ 2 * (qr + 1) *
          (3 * binomialRatioSum n w₁ +
            6 * ((q - 1 : ℕ) : ℝ) * binomialRatioSum n w₂ +
            4 * (((q - 1) ^ 2 : ℕ) : ℝ) * binomialRatioSum n 0 +
            (((q - 1) ^ 3 : ℕ) : ℝ) * binomialRatioSum n 3)) =
      discreteWYExpectationFormula qr := by
  intro n w₁ w₂ qr
  have hqm1_pos : 1 ≤ q - 1 := by omega
  have hqm1_pow : 1 ≤ (q - 1) ^ 3 := Nat.one_le_pow 3 (q - 1) hqm1_pos
  have hn4 : 4 ≤ n := by dsimp only [n]; omega
  have hq_sq : (q - 1) ^ 2 ≤ (q - 1) ^ 3 :=
    Nat.pow_le_pow_right hqm1_pos (by decide : 2 ≤ 3)
  have hq_lin : q - 1 ≤ (q - 1) ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) (q - 1)
  have hq_q2 : (q - 1) * (q - 2) ≤ (q - 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul_left (q - 1) (by omega)
  have hle_p1 : 3 * w₁ + 3 * (q - 1) * w₂ ≤ n - 1 := by
    have : 3 * w₁ + 3 * (q - 1) * w₂ = 27 * (q - 1) ^ 3 := by dsimp only [w₁, w₂]; ring
    dsimp only [n]; omega
  have hle_p2 : 2 * w₁ + q * w₂ + (q - 1) ^ 2 * 3 ≤ n - 1 := by
    have hmul : q * w₂ = 4 * (q - 1) ^ 3 + 4 * (q - 1) ^ 2 := by
      dsimp only [w₂]
      have : q = (q - 1) + 1 := by omega
      nth_rw 1 [this]; ring
    dsimp only [n, w₁]; omega
  have hle_p3 : w₁ + 3 * w₂ + (q - 1) * (q - 2) * 3 ≤ n - 1 := by dsimp only [n, w₁, w₂]; omega
  have hle_p4 : 6 * w₂ + ((q - 1) * (q - 2) + 1) * 3 ≤ n - 1 := by dsimp only [n, w₂]; omega
  have hle_l1 : 2 * w₁ + (q - 1) * w₂ ≤ n - 1 := by
    have : 2 * w₁ + (q - 1) * w₂ = 14 * (q - 1) ^ 3 := by dsimp only [w₁, w₂]; ring
    dsimp only [n]; omega
  have hle_l2 : w₁ + w₂ ≤ n - 1 := by dsimp only [n, w₁, w₂]; omega
  have hle_l3 : w₁ + (q - 1) * 3 ≤ n - 1 := by dsimp only [n, w₁]; omega
  have hle_l4 : 2 * w₂ + (q - 1) * 3 ≤ n - 1 := by dsimp only [n, w₂]; omega
  have hle_l5 : 3 * w₂ ≤ n - 1 := by dsimp only [n, w₂]; omega
  have hle_l6 : w₂ + (q - 2) * 3 ≤ n - 1 := by
    have : q - 2 ≤ (q - 1) ^ 3 := (by omega : q - 2 ≤ q - 1).trans hq_lin
    dsimp only [n, w₂]; omega
  have hle_l7 : (q - 3) * 3 ≤ n - 1 := by
    have : q - 3 ≤ (q - 1) ^ 3 := (by omega : q - 3 ≤ q - 1).trans hq_lin
    dsimp only [n]; omega
  have hl7_eq : (((q - 1) ^ 3 * (q - 2) : ℕ) : ℝ) * binomialRatioSum n ((q - 3) * 3) =
      (qr - 1) ^ 3 * (qr - 2) *
        (((qr - 3) * 3) * ((qr - 3) * 3 - 1) * ((qr - 3) * 3 - 2) /
          (((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - (qr - 3) * 3))) := by
    have hqm1 : ((q - 1 : ℕ) : ℝ) = qr - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp [qr]
    have hqm2 : ((q - 2 : ℕ) : ℝ) = qr - 2 := by rw [Nat.cast_sub hq]; simp [qr]
    rcases (by omega : q = 2 ∨ 3 ≤ q) with rfl | hq3
    · simp [qr]
    · have hqm3 : ((q - 3 : ℕ) : ℝ) = qr - 3 := by rw [Nat.cast_sub hq3]; simp [qr]
      rw [binomialRatioSum_eq_of_le hn4 hle_l7]
      push_cast; rw [hqm1, hqm2, hqm3]
  rw [Nat.choose_one_right, nat_choose_two_cast (n - 1), hl7_eq,
    binomialRatioSum_eq_zero_of_le_two (by decide : (0 : ℕ) ≤ 2),
    binomialRatioSum_eq_of_le hn4 hle_p1, binomialRatioSum_eq_of_le hn4 hle_p2,
    binomialRatioSum_eq_of_le hn4 hle_p3, binomialRatioSum_eq_of_le hn4 hle_p4,
    binomialRatioSum_eq_of_le hn4 hle_l1, binomialRatioSum_eq_of_le hn4 hle_l2,
    binomialRatioSum_eq_of_le hn4 hle_l3, binomialRatioSum_eq_of_le hn4 hle_l4,
    binomialRatioSum_eq_of_le hn4 hle_l5, binomialRatioSum_eq_of_le hn4 hle_l6,
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n, w₁]; omega : w₁ ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n, w₂]; omega : w₂ ≤ n - 1),
    binomialRatioSum_eq_of_le hn4 (by dsimp only [n]; omega : 3 ≤ n - 1),
    discreteWYExpectationFormula_def]
  have hqm1 : ((q - 1 : ℕ) : ℝ) = qr - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp [qr]
  have hqm2 : ((q - 2 : ℕ) : ℝ) = qr - 2 := by rw [Nat.cast_sub hq]; simp [qr]
  have hn_cast : (n : ℝ) = 47 * (qr - 1) ^ 3 := by dsimp only [n]; push_cast; rw [hqm1]
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = 47 * (qr - 1) ^ 3 - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), hn_cast]; push_cast; rfl
  have hw1_cast : (w₁ : ℝ) = 5 * (qr - 1) ^ 3 := by dsimp only [w₁]; push_cast; rw [hqm1]
  have hw2_cast : (w₂ : ℝ) = 4 * (qr - 1) ^ 2 := by dsimp only [w₂]; push_cast; rw [hqm1]
  push_cast
  simp only [hqm1, hqm2, hn_cast, hn1_cast, hw1_cast, hw2_cast]
  have hqr : (2 : ℝ) ≤ qr := Nat.ofNat_le_cast.mpr hq
  have hD := wyD_pos hqr
  have hbase := wy_grp_base hqr
  have h47a := wy_grp_47a hqr
  have h47b := wy_grp_47b hqr
  have hsmall := wy_grp_small hqr
  have htot :
      (13750 * qr ^ 9 - 96250 * qr ^ 8 - 109160 * qr ^ 7 + 12711121 * qr ^ 6 -
        70259446 * qr ^ 5 + 169524475 * qr ^ 4 - 222234879 * qr ^ 3 + 165979992 * qr ^ 2 -
        66916293 * qr + 11393928) / (1540 * wyD qr) +
      (-212064 * qr ^ 6 - 4334058 * qr ^ 5 + 26461611 * qr ^ 4 - 59205336 * qr ^ 3 +
        65566692 * qr ^ 2 - 36364464 * qr + 8100963) / (103823 * wyD qr) +
      (24818115 * qr ^ 6 - 163859202 * qr ^ 5 + 449151552 * qr ^ 4 - 654867168 * qr ^ 3 +
        535813677 * qr ^ 2 - 233301420 * qr + 42251406) / (103823 * wyD qr) +
      (-8893500 * qr ^ 9 + 62254500 * qr ^ 8 + 70604688 * qr ^ 7 - 863915317 * qr ^ 6 +
        1495205454 * qr ^ 5 - 305834115 * qr ^ 4 - 1766549863 * qr ^ 3 + 2234248086 * qr ^ 2 -
        1147737351 * qr + 232616328) / (996072 * wyD qr) =
      37968534049 / 11001615240 := by
    have hdf : ∀ a k : ℝ, a / (k * wyD qr) = (a / k) / wyD qr := fun a k ↦ by rw [div_div, mul_comm]
    rw [hdf _ 1540, hdf _ 103823, hdf _ 103823, hdf _ 996072, ← add_div, ← add_div, ← add_div,
      div_eq_div_iff hD.ne' (by norm_num : (11001615240 : ℝ) ≠ 0)]
    dsimp only [wyD]; ring
  dsimp only [wyT, wyD] at hbase h47a h47b hsmall htot
  linear_combination hbase + h47a + h47b + hsmall + htot

/-- **Proposition `prop:fullstrata` (exact finite-field recovery expectation)**: for every finite
field $F$ of order $q$ and every fundamental point $P_i$ ($i : \mathrm{Fin}\, 4$),
$\mathbb{E}[\tau_{P_i}(\mathcal{H}_q)] = \mathrm{discreteWYExpectationFormula}(q)$. -/
theorem multisetRecoveryExpectation_discreteWYMultiset (F : Type*) [Field F] [Fintype F]
    (i : Fin 4) :
    multisetRecoveryExpectation (fundamentalPoint 3 F i) (discreteWYMultiset F) =
      discreteWYExpectationFormula (Fintype.card F : ℝ) := by
  classical
  rw [multisetRecoveryExpectation_discreteWYMultiset_congr F i 0]
  have hP0_span : fundamentalPoint 3 F 0 ∈
      Projectivization.Subspace.span {Q | Q ∈ discreteWYMultiset F} :=
    Projectivization.Subspace.subset_span _ (fundamentalPoint_mem_discreteWYMultiset 0)
  rw [multisetRecoveryExpectation_eq_one_add_sum_beta hP0_span]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcard : (discreteWYMultiset F).card = 47 * (Fintype.card F - 1) ^ 3 :=
    card_discreteWYMultiset F
  have hcard_ge : 4 ≤ (discreteWYMultiset F).card := by
    have : 1 ≤ (Fintype.card F - 1) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    omega
  have hsplit : (Finset.Icc 1 ((discreteWYMultiset F).card - 1)) =
      insert 1 (insert 2 (Finset.Icc 3 ((discreteWYMultiset F).card - 1))) := by
    ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    betaCount_one_discreteWYMultiset, betaCount_two_discreteWYMultiset,
    sum_betaCount_div_choose_eq_plane_line_point (Module.finrank_fin_fun F),
    finsum_planes_discreteWYMultiset, finsum_lines_discreteWYMultiset,
    finsum_points_discreteWYMultiset, hcard]
  have hform := discreteWY_sum_eq_formula hq
  dsimp only at hform ⊢
  linarith

/-- **Proposition `prop:fullstrata` (worst-case expectation)**: for every finite field $F$,
$M(\mathcal{H}_q) = \mathrm{discreteWYExpectationFormula}(q)$. -/
theorem worstCaseRecoveryExpectation_discreteWYMultiset (F : Type*) [Field F] [Fintype F] :
    worstCaseRecoveryExpectation (fundamentalPoint 3 F) (discreteWYMultiset F) =
      discreteWYExpectationFormula (Fintype.card F : ℝ) :=
  worstCaseRecoveryExpectation_eq_of_const (multisetRecoveryExpectation_discreteWYMultiset F)

/-! ### 3. Asymptotic Limits, Small-Field Evaluations, and Section 5 Comparisons -/

private lemma tendsto_const_div_linear_atTop (c k a b : ℝ) (hk : 0 < k) (ha : 0 < a) :
    Filter.Tendsto (fun q : ℝ ↦ c / (k * (a * q + b))) Filter.atTop (nhds 0) := by
  have hlin : Filter.Tendsto (fun q : ℝ ↦ k * (a * q + b)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hk
      (Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop ha Filter.tendsto_id)
        tendsto_const_nhds)
  have hmul : Filter.Tendsto (fun q : ℝ ↦ c * (k * (a * q + b))⁻¹) Filter.atTop (nhds (c * 0)) :=
    tendsto_const_nhds.mul (Filter.Tendsto.inv_tendsto_atTop hlin)
  rw [mul_zero] at hmul
  exact hmul.congr fun q ↦ (div_eq_mul_inv c _).symm

private lemma tendsto_linear_div_quad_atTop (a₁ a₀ k b₂ b₁ b₀ : ℝ) (hk : 0 < k) (hb₂ : 0 < b₂) :
    Filter.Tendsto (fun q : ℝ ↦ (a₁ * q + a₀) / (k * (b₂ * q ^ 2 + b₁ * q + b₀)))
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun q : ℝ ↦ q⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.inv_tendsto_atTop Filter.tendsto_id
  have hinv2 : Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    have : (fun q : ℝ ↦ (q ^ 2)⁻¹) = fun q : ℝ ↦ q⁻¹ * q⁻¹ := by ext q; rw [sq, mul_inv]
    rw [this, show (0 : ℝ) = 0 * 0 by ring]; exact hinv.mul hinv
  have hnum : Filter.Tendsto (fun q : ℝ ↦ a₁ * q⁻¹ + a₀ * (q ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = a₁ * 0 + a₀ * 0 by ring]
    exact (tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul hinv2)
  have hden : Filter.Tendsto (fun q : ℝ ↦ k * (b₂ + b₁ * q⁻¹ + b₀ * (q ^ 2)⁻¹))
      Filter.atTop (nhds (k * b₂)) := by
    rw [show k * b₂ = k * (b₂ + b₁ * 0 + b₀ * 0) by ring]
    exact tendsto_const_nhds.mul
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add (tendsto_const_nhds.mul hinv2))
  have hdiv : Filter.Tendsto (fun q : ℝ ↦ (a₁ * q⁻¹ + a₀ * (q ^ 2)⁻¹) /
      (k * (b₂ + b₁ * q⁻¹ + b₀ * (q ^ 2)⁻¹))) Filter.atTop (nhds (0 / (k * b₂))) :=
    hnum.div hden (mul_pos hk hb₂).ne'
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with q hq
  have hq0 : q ≠ 0 := hq.ne'
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have heq1 : a₁ * q⁻¹ + a₀ * (q ^ 2)⁻¹ = (a₁ * q + a₀) / q ^ 2 := by field_simp [hq0]
  have heq2 : k * (b₂ + b₁ * q⁻¹ + b₀ * (q ^ 2)⁻¹) =
      (k * (b₂ * q ^ 2 + b₁ * q + b₀)) / q ^ 2 := by field_simp [hq0]
  rw [heq1, heq2, div_div_div_cancel_right₀ hq2]

private lemma tendsto_quad_div_cubic_atTop (a₂ a₁ a₀ k b₃ b₂ b₁ b₀ : ℝ)
    (hk : 0 < k) (hb₃ : 0 < b₃) :
    Filter.Tendsto (fun q : ℝ ↦ (a₂ * q ^ 2 + a₁ * q + a₀) /
        (k * (b₃ * q ^ 3 + b₂ * q ^ 2 + b₁ * q + b₀)))
      Filter.atTop (nhds 0) := by
  have hinv : Filter.Tendsto (fun q : ℝ ↦ q⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.inv_tendsto_atTop Filter.tendsto_id
  have hinv2 : Filter.Tendsto (fun q : ℝ ↦ (q ^ 2)⁻¹) Filter.atTop (nhds 0) := by
    have : (fun q : ℝ ↦ (q ^ 2)⁻¹) = fun q : ℝ ↦ q⁻¹ * q⁻¹ := by ext q; rw [sq, mul_inv]
    rw [this, show (0 : ℝ) = 0 * 0 by ring]; exact hinv.mul hinv
  have hinv3 : Filter.Tendsto (fun q : ℝ ↦ (q ^ 3)⁻¹) Filter.atTop (nhds 0) := by
    have : (fun q : ℝ ↦ (q ^ 3)⁻¹) = fun q : ℝ ↦ (q ^ 2)⁻¹ * q⁻¹ := by
      ext q; rw [pow_succ, mul_inv]
    rw [this, show (0 : ℝ) = 0 * 0 by ring]; exact hinv2.mul hinv
  have hnum : Filter.Tendsto (fun q : ℝ ↦ a₂ * q⁻¹ + a₁ * (q ^ 2)⁻¹ + a₀ * (q ^ 3)⁻¹)
      Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = a₂ * 0 + a₁ * 0 + a₀ * 0 by ring]
    exact ((tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul hinv2)).add
      (tendsto_const_nhds.mul hinv3)
  have hden : Filter.Tendsto (fun q : ℝ ↦ k * (b₃ + b₂ * q⁻¹ + b₁ * (q ^ 2)⁻¹ + b₀ * (q ^ 3)⁻¹))
      Filter.atTop (nhds (k * b₃)) := by
    rw [show k * b₃ = k * (b₃ + b₂ * 0 + b₁ * 0 + b₀ * 0) by ring]
    exact tendsto_const_nhds.mul
      (((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
        (tendsto_const_nhds.mul hinv2)).add (tendsto_const_nhds.mul hinv3))
  have hdiv : Filter.Tendsto (fun q : ℝ ↦
      (a₂ * q⁻¹ + a₁ * (q ^ 2)⁻¹ + a₀ * (q ^ 3)⁻¹) /
        (k * (b₃ + b₂ * q⁻¹ + b₁ * (q ^ 2)⁻¹ + b₀ * (q ^ 3)⁻¹)))
      Filter.atTop (nhds (0 / (k * b₃))) :=
    hnum.div hden (mul_pos hk hb₃).ne'
  rw [zero_div] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with q hq
  have hq0 : q ≠ 0 := hq.ne'
  have hq3 : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have heq1 : a₂ * q⁻¹ + a₁ * (q ^ 2)⁻¹ + a₀ * (q ^ 3)⁻¹ =
      (a₂ * q ^ 2 + a₁ * q + a₀) / q ^ 3 := by field_simp [hq0]
  have heq2 : k * (b₃ + b₂ * q⁻¹ + b₁ * (q ^ 2)⁻¹ + b₀ * (q ^ 3)⁻¹) =
      (k * (b₃ * q ^ 3 + b₂ * q ^ 2 + b₁ * q + b₀)) / q ^ 3 := by field_simp [hq0]
  rw [heq1, heq2, div_div_div_cancel_right₀ hq3]

/-- **Proposition `prop:fullstrata` (asymptotic limit)**:
$\lim_{q \to \infty} \mathrm{discreteWYExpectationFormula}(q) = 37968534049 / 11001615240$. -/
theorem tendsto_discreteWYExpectationFormula :
    Filter.Tendsto discreteWYExpectationFormula Filter.atTop
      (nhds (37968534049 / 11001615240 : ℝ)) := by
  have ht1 : Filter.Tendsto (fun q : ℝ ↦ (-3411 * q ^ 2 + 8703 * q - 5562) /
      (2209 * (47 * q ^ 3 - 141 * q ^ 2 + 138 * q - 38))) Filter.atTop (nhds 0) :=
    (tendsto_quad_div_cubic_atTop (-3411) 8703 (-5562) 2209 47 (-141) 138 (-38)
      (by norm_num) (by norm_num)).congr fun q ↦ by ring_nf
  have ht2 : Filter.Tendsto (fun q : ℝ ↦ (11467308 * q ^ 2 - 27062628 * q + 15125322) /
      (4879681 * (47 * q ^ 3 - 145 * q ^ 2 + 146 * q - 45))) Filter.atTop (nhds 0) :=
    (tendsto_quad_div_cubic_atTop 11467308 (-27062628) 15125322 4879681 47 (-145) 146 (-45)
      (by norm_num) (by norm_num)).congr fun q ↦ by ring_nf
  have ht3 : Filter.Tendsto (fun q : ℝ ↦ (2303 : ℝ) / (363 * (33 * q - 40)))
      Filter.atTop (nhds 0) :=
    (tendsto_const_div_linear_atTop 2303 363 33 (-40) (by norm_num) (by norm_num)).congr
      fun q ↦ by ring_nf
  have ht4 : Filter.Tendsto (fun q : ℝ ↦ (188 : ℝ) / (1029 * (21 * q - 23)))
      Filter.atTop (nhds 0) :=
    (tendsto_const_div_linear_atTop 188 1029 21 (-23) (by norm_num) (by norm_num)).congr
      fun q ↦ by ring_nf
  have ht5 : Filter.Tendsto (fun q : ℝ ↦ (846 * q ^ 2 - 1692 * q + 873) /
      (2209 * (47 * q ^ 3 - 141 * q ^ 2 + 141 * q - 50))) Filter.atTop (nhds 0) :=
    (tendsto_quad_div_cubic_atTop 846 (-1692) 873 2209 47 (-141) 141 (-50)
      (by norm_num) (by norm_num)).congr fun q ↦ by ring_nf
  have ht6 : Filter.Tendsto (fun q : ℝ ↦ (150528 : ℝ) / (4879681 * (47 * q - 51)))
      Filter.atTop (nhds 0) :=
    (tendsto_const_div_linear_atTop 150528 4879681 47 (-51) (by norm_num) (by norm_num)).congr
      fun q ↦ by ring_nf
  have ht7 : Filter.Tendsto (fun q : ℝ ↦ (188 - 705 * q) /
      (2744 * (14 * q ^ 2 - 33 * q + 20))) Filter.atTop (nhds 0) :=
    (tendsto_linear_div_quad_atTop (-705) 188 2744 14 (-33) 20
      (by norm_num) (by norm_num)).congr fun q ↦ by ring_nf
  have ht8 : Filter.Tendsto (fun q : ℝ ↦ (82944 : ℝ) / (103823 * (47 * q - 59)))
      Filter.atTop (nhds 0) :=
    (tendsto_const_div_linear_atTop 82944 103823 47 (-59) (by norm_num) (by norm_num)).congr
      fun q ↦ by ring_nf
  have ht9 : Filter.Tendsto (fun q : ℝ ↦ (-47 * q + 47) /
      (196 * (14 * q ^ 2 - 28 * q + 13))) Filter.atTop (nhds 0) :=
    (tendsto_linear_div_quad_atTop (-47) 47 196 14 (-28) 13
      (by norm_num) (by norm_num)).congr fun q ↦ by ring_nf
  have ht10 : Filter.Tendsto (fun q : ℝ ↦ (128235 - 153147 * q) /
      (103823 * (47 * q ^ 2 - 102 * q + 52))) Filter.atTop (nhds 0) :=
    (tendsto_linear_div_quad_atTop (-153147) 128235 103823 47 (-102) 52
      (by norm_num) (by norm_num)).congr fun q ↦ by ring_nf
  have ht11 : Filter.Tendsto (fun q : ℝ ↦ (600813 * q ^ 2 - 1174806 * q + 630081) /
      (103823 * (47 * q ^ 3 - 168 * q ^ 2 + 198 * q - 80))) Filter.atTop (nhds 0) :=
    (tendsto_quad_div_cubic_atTop 600813 (-1174806) 630081 103823 47 (-168) 198 (-80)
      (by norm_num) (by norm_num)).congr fun q ↦ by ring_nf
  have hsum := ((((((((((tendsto_const_nhds (x := (37968534049 / 11001615240 : ℝ))).add
    ht1).add ht2).add ht3).sub ht4).add ht5).add ht6).add ht7).sub ht8).add ht9).add ht10
      |>.add ht11
  rw [show (37968534049 / 11001615240 : ℝ) + 0 + 0 + 0 - 0 + 0 + 0 + 0 - 0 + 0 + 0 + 0 =
    37968534049 / 11001615240 by ring] at hsum
  exact hsum.congr fun q ↦ (discreteWYExpectationFormula_def q).symm

/-- **Proposition `prop:fullstrata` (normalized asymptotic limit)**:
$\lim_{q \to \infty} \mathrm{discreteWYExpectationFormula}(q) / 4 = 37968534049 / 44006460960$. -/
theorem tendsto_discreteWYExpectationFormula_div_four :
    Filter.Tendsto (fun q : ℝ ↦ discreteWYExpectationFormula q / 4) Filter.atTop
      (nhds (37968534049 / 44006460960 : ℝ)) := by
  rw [show (37968534049 / 44006460960 : ℝ) = (37968534049 / 11001615240 : ℝ) / 4 by norm_num]
  exact tendsto_discreteWYExpectationFormula.div_const 4

/-- Exact evaluation of `discreteWYExpectationFormula` at $q = 2$ ($\approx 3.9075439$). -/
@[simp]
theorem discreteWYExpectationFormula_two :
    discreteWYExpectationFormula 2 = 6847834 / 1752465 := by
  rw [discreteWYExpectationFormula_def]; norm_num

/-- Exact evaluation of `discreteWYExpectationFormula` at $q = 3$ ($\approx 3.6047582$). -/
@[simp]
theorem discreteWYExpectationFormula_three :
    discreteWYExpectationFormula 3 = 11699511644127719 / 3245574575263020 := by
  rw [discreteWYExpectationFormula_def]; norm_num

/-- Exact evaluation of `discreteWYExpectationFormula` at $q = 4$ ($\approx 3.5455837$). -/
@[simp]
theorem discreteWYExpectationFormula_four :
    discreteWYExpectationFormula 4 = 55636894669946383 / 15691885766194000 := by
  rw [discreteWYExpectationFormula_def]; norm_num

/-- Exact evaluation of `discreteWYExpectationFormula` at $q = 7$ ($\approx 3.4952331$). -/
@[simp]
theorem discreteWYExpectationFormula_seven :
    discreteWYExpectationFormula 7 =
      135179070425232812237054912839 / 38675265919683521121927633700 := by
  rw [discreteWYExpectationFormula_def]; norm_num

/-- **Section 5 comparison against Wang–Yaakobi**: the normalized asymptotic limit of
$\mathcal{H}_q$ strictly improves upon the numerical bound $0.862882$. -/
theorem discreteWY_limit_div_four_lt_wangYaakobi :
    (37968534049 / 44006460960 : ℝ) < 0.862882 := by
  norm_num

/-- **Section 5 comparison against tetrahedral weak arcs**: the normalized asymptotic limit of
$\mathcal{H}_q$ is strictly smaller than the weighted full-tetrahedron and weighted weak-arc
limit $3428381 / 3969000$. -/
theorem discreteWY_limit_div_four_lt_tetrahedral :
    (37968534049 / 44006460960 : ℝ) < 3428381 / 3969000 := by
  norm_num

end Papers.arxiv_2608_19550
