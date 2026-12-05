module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Meng, Bin Cheng, Jianan Li, Man-Hong
   Yung, "Weak Permanent Anti-Concentration for Random Gaussian Matrices in Boson Sampling",
   arXiv:2607.22088, https://arxiv.org/abs/2607.22088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22088.Defs
public import Papers.arxiv_2607_22088.GrowthStep
import Papers.arxiv_2607_22088.Preliminaries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Maintaining and Growing Many Large Minors (`arXiv:2607.22088`)

Formalizes the maintaining and population/magnitude-growth dichotomy propositions from Section 4
and Appendix B (`main.tex:320-340`, `main.tex:626-704`) of `arXiv:2607.22088`.

## Main definitions

* `Papers.arxiv_2607_22088.heavyMinorsFinset`: `Finset` of `λ`-heavy `k`-minors of `M₀`.
* `Papers.arxiv_2607_22088.heavyParentCount`: number of `λ`-heavy `k`-minor parents of a
  `(k + 1)`-subset `B`.
* `Papers.arxiv_2607_22088.eventEPrimePrefix`,
  `Papers.arxiv_2607_22088.eventEDoublePrimePrefix`,
  `Papers.arxiv_2607_22088.eventEPrime`, `Papers.arxiv_2607_22088.eventEDoublePrime`:
  the measurable partition `E_{k, N, λ} = E'_{k, N, λ, c} ⊔ E''_{k, N, λ, c}` depending only on
  the first `k` rows (`prop:growingmanylargeminors`).

## Main results

* `Papers.arxiv_2607_22088.maintaining_many_large_minors_row`,
  `Papers.arxiv_2607_22088.maintaining_many_large_minors_inter`, and
  `Papers.arxiv_2607_22088.maintaining_many_large_minors`: maintaining heavy minor counts
  (`maintainingmanylargeminors_main` / `maintainingmanylargeminors`, `main.tex:320-326,626-633`).
* `Papers.arxiv_2607_22088.growing_many_large_minors_row_prime`,
  `Papers.arxiv_2607_22088.growing_many_large_minors_row_doublePrime`, and
  `Papers.arxiv_2607_22088.growing_many_large_minors`: population vs. magnitude dichotomy
  (`lemma:growingmanylargeminors_main` / `prop:growingmanylargeminors`,
  `main.tex:330-340,647-661`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Equiv Set
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_22088

/-! ### Maintaining many large minors (`maintainingmanylargeminors`, `main.tex:320-326,626-641`) -/

/-- The `Finset` of all `λ`-heavy `k`-minors of `M₀ : Matrix (Fin k) (Fin n) ℂ`. -/
def heavyMinorsFinset {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ) (lam : ℝ) :
    Finset (Finset (Fin n)) :=
  (Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter fun A ↦
    ∃ hA : A.card = k, lam ≤ ‖minorPermanent M₀ k le_rfl A hA‖

theorem card_heavyMinorsFinset {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ) (lam : ℝ) :
    (heavyMinorsFinset M₀ lam).card = heavyMinorCount M₀ k le_rfl lam := by
  rw [heavyMinorCount_eq]
  unfold heavyMinorsFinset
  refine Finset.card_bij (fun A hA ↦ ⟨A, (Finset.mem_filter.mp hA).1⟩)
    (fun A hA ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨A, hAm⟩ hAf ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_attach, true_and]
    rcases (Finset.mem_filter.mp hA).2 with ⟨_, h⟩
    exact h
  · refine ⟨A, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨hAm, ⟨(Finset.mem_powersetCard.mp hAm).2,
      (Finset.mem_filter.mp hAf).2⟩⟩

/-- Row-conditioned form of `maintainingmanylargeminors` (`main.tex:626-641`): works for ALL
`N > 0` (including `0 < N < 1`, which is needed during the Step 2 growth phase!). -/
theorem maintaining_many_large_minors_row {n k : ℕ} (hk : k + 1 ≤ n)
    {ε N lam : ℝ} (hε : 0 < ε) (hkε : (k : ℝ) ≤ (1 - ε) * n) (hN : 0 < N)
    {M₀ : Matrix (Fin k) (Fin n) ℂ} (hM₀ : M₀ ∈ eventEPrefix n k N lam) :
    1 - 2 * Real.exp (-cGrow * (ε * n)) ≤
      (rowVector n).real {x | appendRow M₀ x ∈ eventEPrefix n (k + 1) (ε * N / 6) lam} := by
  classical
  let S₀ : Finset (Finset (Fin n)) := heavyMinorsFinset M₀ lam
  have hS₀_card : (S₀.card : ℝ) ≥ N := by
    rw [card_heavyMinorsFinset]
    exact mem_eventEPrefix_iff.mp hM₀
  have hm_pos : 1 ≤ S₀.card := by
    have : (0 : ℝ) < (S₀.card : ℝ) := lt_of_lt_of_le hN hS₀_card
    exact_mod_cast this
  let enum : Fin S₀.card ≃ S₀ := S₀.equivFin.symm
  let Afun : Fin S₀.card → Finset (Fin n) := fun i ↦ (enum i).val
  have hA_card : ∀ i, (Afun i).card = k := fun i ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (enum i).property).1).2
  have hA_heavy : ∀ i, lam ≤ ‖minorPermanent M₀ k le_rfl (Afun i) (hA_card i)‖ := fun i ↦ by
    rcases (Finset.mem_filter.mp (enum i).property).2 with ⟨_, h⟩
    exact h
  let G : Fin S₀.card → Set (Fin n → ℂ) := fun i ↦
    {x | ((Afun i)ᶜ.card : ℝ) / 3 ≤
      (nu M₀ x (Afun i) (hA_card i) (Afun i)ᶜ disjoint_compl_right : ℝ)}
  have hG_meas : ∀ i, MeasurableSet (G i) := fun i ↦
    measurableSet_le measurable_const
      ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
        (measurable_nu M₀ (Afun i) (hA_card i) (Afun i)ᶜ disjoint_compl_right))
  have hG_prob : ∀ i, 1 - Real.exp (-cGrow * (ε * n)) ≤ (rowVector n).real (G i) := by
    intro i
    have hI_ge : ε * (n : ℝ) ≤ ((Afun i)ᶜ.card : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, hA_card i, Nat.cast_sub (Nat.le_of_succ_le hk)]
      linarith
    have hexp_le : Real.exp (-cGrow * ((Afun i)ᶜ.card : ℝ)) ≤ Real.exp (-cGrow * (ε * n)) := by
      refine Real.exp_le_exp.mpr ?_
      nlinarith [cGrow_pos]
    exact (by linarith : 1 - Real.exp (-cGrow * (ε * n)) ≤
      1 - Real.exp (-cGrow * ((Afun i)ᶜ.card : ℝ))).trans
      (growing_many_large_minors_nu M₀ (Afun i) (hA_card i) (Afun i)ᶜ disjoint_compl_right)
  have hfm := first_moment_lemma_card (μ := rowVector n) hm_pos hG_meas
    (by norm_num : (0 : ℝ) < 1 / 2) hG_prob
  have hdiv : Real.exp (-cGrow * (ε * n)) / (1 / 2 : ℝ) = 2 * Real.exp (-cGrow * (ε * n)) := by
    ring
  rw [hdiv] at hfm
  refine hfm.trans (measureReal_mono fun x hx ↦ ?_)
  simp only [Set.mem_ofPred_eq, mem_eventEPrefix_iff] at hx ⊢
  -- Bipartite double counting between `V_P = {i | x ∈ G i}` and `V_C = heavy (k + 1)-minors`.
  let VP : Finset (Fin S₀.card) := Finset.univ.filter fun i ↦ x ∈ G i
  let VC : Finset (Finset (Fin n)) := heavyMinorsFinset (appendRow M₀ x) lam
  have hVP_ge : (S₀.card : ℝ) / 2 ≤ (VP.card : ℝ) := by
    have hsplit : VP.card + (Finset.univ.filter fun i : Fin S₀.card ↦ x ∉ G i).card = S₀.card := by
      simpa [VP] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun i : Fin S₀.card ↦ x ∈ G i)
    have hcast : (VP.card : ℝ) +
        ((Finset.univ.filter fun i : Fin S₀.card ↦ x ∉ G i).card : ℝ) = (S₀.card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  -- Count pairs `(p, B) ∈ VP × VC` with `Afun p ⊆ B`.
  have hdouble :
      ∑ p ∈ VP, (VC.filter fun B ↦ Afun p ⊆ B).card =
        ∑ B ∈ VC, (VP.filter fun p ↦ Afun p ⊆ B).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hLHS : (VP.card : ℝ) * (ε * n / 3) ≤
      ((∑ p ∈ VP, (VC.filter fun B ↦ Afun p ⊆ B).card : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    calc (VP.card : ℝ) * (ε * n / 3)
        = ∑ _ ∈ VP, (ε * n / 3) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ VP, ((VC.filter fun B ↦ Afun p ⊆ B).card : ℝ) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hxp : x ∈ G p := (Finset.mem_filter.mp hp).2
          have hI_ge : ε * (n : ℝ) ≤ ((Afun p)ᶜ.card : ℝ) := by
            rw [Finset.card_compl, Fintype.card_fin, hA_card p, Nat.cast_sub (Nat.le_of_succ_le hk)]
            linarith
          have hnu_ge : ε * n / 3 ≤
              (nu M₀ x (Afun p) (hA_card p) (Afun p)ᶜ disjoint_compl_right : ℝ) := by
            simp only [G, Set.mem_ofPred_eq] at hxp
            linarith
          -- Inject `nu` into `VC.filter (Afun p ⊆ ·)`.
          have hinj : nu M₀ x (Afun p) (hA_card p) (Afun p)ᶜ disjoint_compl_right ≤
              (VC.filter fun B ↦ Afun p ⊆ B).card := by
            rw [nu_eq]
            refine Finset.card_le_card_of_injOn (fun j ↦ insert j.val (Afun p))
              (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_)
            · have hge := (Finset.mem_filter.mp hj).2
              have hjA : j.val ∉ Afun p := Finset.mem_compl.mp j.property
              have hcard_ins : (insert j.val (Afun p)).card = k + 1 := by
                rw [Finset.card_insert_of_notMem hjA, hA_card p]
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_ins⟩,
                  ⟨hcard_ins, (hA_heavy p).trans hge⟩⟩,
                Finset.subset_insert j.val (Afun p)⟩
            · dsimp only at heq
              have hmem : j₁.val ∈ insert j₂.val (Afun p) :=
                heq ▸ Finset.mem_insert_self j₁.val (Afun p)
              exact Subtype.ext ((Finset.mem_insert.mp hmem).resolve_right
                (Finset.mem_compl.mp j₁.property))
          exact hnu_ge.trans (by exact_mod_cast hinj)
  have hRHS : ((∑ B ∈ VC, (VP.filter fun p ↦ Afun p ⊆ B).card : ℕ) : ℝ) ≤
      (VC.card : ℝ) * (n : ℝ) := by
    rw [Nat.cast_sum]
    calc ∑ B ∈ VC, ((VP.filter fun p ↦ Afun p ⊆ B).card : ℝ)
        ≤ ∑ _ ∈ VC, (n : ℝ) := by
          refine Finset.sum_le_sum fun B hB ↦ ?_
          have hB_card : B.card = k + 1 :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
          -- Each `p ∈ VP` with `Afun p ⊆ B` corresponds injectively to `y ∈ B \ Afun p`.
          have hle_B : (VP.filter fun p ↦ Afun p ⊆ B).card ≤ B.card := by
            have hex : ∀ p ∈ VP.filter (fun p ↦ Afun p ⊆ B),
                ∃ y ∈ B, Afun p = B.erase y := by
              intro p hp
              have hsub : Afun p ⊆ B := (Finset.mem_filter.mp hp).2
              have hdiff_card : (B \ Afun p).card = 1 := by
                rw [Finset.card_sdiff_of_subset hsub, hB_card, hA_card p]; simp
              rcases Finset.card_eq_one.mp hdiff_card with ⟨y, hy⟩
              have hyB : y ∈ B := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1
              refine ⟨y, hyB, ?_⟩
              ext z
              simp only [Finset.mem_erase]
              constructor
              · intro hz
                refine ⟨fun hzy ↦ ?_, hsub hz⟩
                have : y ∉ Afun p := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).2
                exact this (hzy ▸ hz)
              · rintro ⟨hzy, hzB⟩
                by_contra hzA
                have hmem : z ∈ B \ Afun p := Finset.mem_sdiff.mpr ⟨hzB, hzA⟩
                rw [hy, Finset.mem_singleton] at hmem
                exact hzy hmem
            refine Finset.card_le_card_of_injOn
              (fun p ↦ if hp : p ∈ VP.filter (fun p ↦ Afun p ⊆ B) then
                (hex p hp).choose else ⟨0, by omega⟩)
              (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
            · rw [Finset.mem_coe] at hp ⊢
              simp only [dite_eq_left hp]
              exact (hex p hp).choose_spec.1
            · rw [Finset.mem_coe] at hp₁ hp₂
              simp only [dite_eq_left hp₁, dite_eq_left hp₂] at heq
              have hAeq : Afun p₁ = Afun p₂ := by
                rw [(hex p₁ hp₁).choose_spec.2, (hex p₂ hp₂).choose_spec.2, heq]
              exact enum.injective (Subtype.ext hAeq)
          have hle_n : (VP.filter fun p ↦ Afun p ⊆ B).card ≤ n := hle_B.trans (by omega)
          exact_mod_cast hle_n
      _ = (VC.card : ℝ) * (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hVC_eq : (VC.card : ℝ) = (heavyMinorCount (appendRow M₀ x) (k + 1) le_rfl lam : ℝ) := by
    exact_mod_cast card_heavyMinorsFinset (appendRow M₀ x) lam
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [hdouble] at hLHS
  have hineq : (N / 2) * (ε * n / 3) ≤ (VC.card : ℝ) * n := by
    calc (N / 2) * (ε * n / 3) ≤ (VP.card : ℝ) * (ε * n / 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := hLHS.trans hRHS
  rw [← hVC_eq]
  nlinarith

/-- Proposition (`maintainingmanylargeminors_main` / `maintainingmanylargeminors`, joint form,
`main.tex:320-326,626-633`): for `1 ≤ k ≤ (1 - ε) n`, `ε > 0`, `N > 0`, `λ > 0`,
`Pr(E_{k, N, λ} ∩ E_{k+1, ε N / 6, λ}) ≥ (1 - 2 exp(-cGrow * ε n)) Pr(E_{k, N, λ})`. -/
theorem maintaining_many_large_minors_inter {n k : ℕ} (hk : k + 1 ≤ n)
    {ε N lam : ℝ} (hε : 0 < ε) (hkε : (k : ℝ) ≤ (1 - ε) * n) (hN : 0 < N) :
    (1 - 2 * Real.exp (-cGrow * (ε * n))) *
        (ginibreComplex n n).real (eventE n k (Nat.le_of_succ_le hk) N lam) ≤
      (ginibreComplex n n).real
        (eventE n k (Nat.le_of_succ_le hk) N lam ∩ eventE n (k + 1) hk (ε * N / 6) lam) := by
  by_cases hp : 0 ≤ 1 - 2 * Real.exp (-cGrow * (ε * n))
  · rw [eventE_eq_preimage_prefix n k (Nat.le_of_succ_le hk) N lam,
      eventE_eq_preimage_prefix n (k + 1) hk (ε * N / 6) lam]
    exact measureReal_inter_ge_of_row_bound hk (measurableSet_eventEPrefix n k N lam)
      (measurableSet_eventEPrefix n (k + 1) (ε * N / 6) lam) hp
      fun M₀ hM₀ ↦ maintaining_many_large_minors_row hk hε hkε hN hM₀
  · push Not at hp
    exact (mul_nonpos_of_nonpos_of_nonneg hp.le measureReal_nonneg).trans measureReal_nonneg

/-- Proposition (`maintainingmanylargeminors_main` / `maintainingmanylargeminors`, conditional
form, `main.tex:320-326,626-633`): for `1 ≤ k ≤ (1 - ε) n`, `ε > 0`, `1 ≤ N ≤ C(n, k)`, `λ > 0`,
`Pr(E_{k+1, ε N / 6, λ} | E_{k, N, λ}) ≥ 1 - 2 exp(-cGrow * ε n)`. -/
theorem maintaining_many_large_minors {n k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ n)
    {ε N lam : ℝ} (hε : 0 < ε) (hkε : (k : ℝ) ≤ (1 - ε) * n) (hN1 : 1 ≤ N)
    (hNmax : N ≤ (Nat.choose n k : ℝ)) :
    1 - 2 * Real.exp (-cGrow * (ε * n)) ≤
      ((ginibreComplex n n)[eventE n (k + 1) hk (ε * N / 6) lam |
        eventE n k (Nat.le_of_succ_le hk) N lam]).toReal := by
  have hmain := maintaining_many_large_minors_inter hk hε hkε (by linarith) (lam := lam)
  have hpos := measureReal_eventE_pos hk1 (Nat.le_of_succ_le hk) (lam := lam) hNmax
  rw [cond_apply (measurableSet_eventE n k (Nat.le_of_succ_le hk) N lam),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [measureReal_def] at hpos hmain
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  exact hmain

/-! ### Growing many large minors (`prop:growingmanylargeminors`, `main.tex:330-340,647-704`) -/

/-- Number of `λ`-heavy `k`-minor parents of a `(k + 1)`-subset `B` inside `M₀`. -/
def heavyParentCount {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ) (lam : ℝ) (B : Finset (Fin n)) : ℕ :=
  ((heavyMinorsFinset M₀ lam).filter fun A ↦ A ⊆ B).card

/-- The population-growth regime `E'_{k, N, λ, c}` (depending only on the first `k` rows):
`M₀ ∈ E_{k, N, λ}` and `F_1 + ... + F_K ≥ ε n N / (2 K)` (`eq:event_E'`, `main.tex:687-689`). -/
def eventEPrimePrefix (n k : ℕ) (N lam ε c : ℝ) : Set (Matrix (Fin k) (Fin n) ℂ) :=
  {M₀ | M₀ ∈ eventEPrefix n k N lam ∧
    ε * (n : ℝ) * N / (2 * (growthK n ε c : ℝ)) ≤
      (((Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n))).filter fun B ↦
        1 ≤ heavyParentCount M₀ lam B ∧ heavyParentCount M₀ lam B ≤ growthK n ε c).card : ℝ)}

/-- The magnitude-growth regime `E''_{k, N, λ, c}` (depending only on the first `k` rows):
the complement of `E'_{k, N, λ, c}` inside `E_{k, N, λ}` (`eq:event_E''`, `main.tex:691-694`). -/
def eventEDoublePrimePrefix (n k : ℕ) (N lam ε c : ℝ) : Set (Matrix (Fin k) (Fin n) ℂ) :=
  eventEPrefix n k N lam \ eventEPrimePrefix n k N lam ε c

/-- Full-matrix population-growth event `E'_{k, N, λ, c}`. -/
def eventEPrime (n k : ℕ) (hk : k ≤ n) (N lam ε c : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  prefixMatrix k hk ⁻¹' eventEPrimePrefix n k N lam ε c

/-- Full-matrix magnitude-growth event `E''_{k, N, λ, c}`. -/
def eventEDoublePrime (n k : ℕ) (hk : k ≤ n) (N lam ε c : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  prefixMatrix k hk ⁻¹' eventEDoublePrimePrefix n k N lam ε c

theorem mem_eventEDoublePrimePrefix_iff {n k : ℕ} {N lam ε c : ℝ}
    {M₀ : Matrix (Fin k) (Fin n) ℂ} :
    M₀ ∈ eventEDoublePrimePrefix n k N lam ε c ↔
      M₀ ∈ eventEPrefix n k N lam ∧ M₀ ∉ eventEPrimePrefix n k N lam ε c := by
  rfl

theorem eventEPrimePrefix_disjoint_doublePrime (n k : ℕ) (N lam ε c : ℝ) :
    Disjoint (eventEPrimePrefix n k N lam ε c) (eventEDoublePrimePrefix n k N lam ε c) := by
  unfold eventEDoublePrimePrefix
  exact disjoint_sdiff_self_right

theorem eventEPrimePrefix_union_doublePrime (n k : ℕ) (N lam ε c : ℝ) :
    eventEPrimePrefix n k N lam ε c ∪ eventEDoublePrimePrefix n k N lam ε c =
      eventEPrefix n k N lam := by
  unfold eventEDoublePrimePrefix
  exact Set.union_sdiff_cancel fun _ h ↦ h.1

@[fun_prop]
private theorem measurable_heavyParentCount {k n : ℕ} (lam : ℝ) (B : Finset (Fin n)) :
    Measurable (fun M₀ : Matrix (Fin k) (Fin n) ℂ ↦ heavyParentCount M₀ lam B) := by
  have hsum : (fun M₀ : Matrix (Fin k) (Fin n) ℂ ↦ heavyParentCount M₀ lam B) =
      fun M₀ ↦ ∑ A ∈ ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter
          fun A ↦ A ⊆ B).attach,
        if lam ≤ ‖minorPermanent M₀ k le_rfl A.val
          (Finset.mem_powersetCard.mp (Finset.mem_filter.mp A.property).1).2‖ then 1 else 0 := by
    funext M₀
    rw [Finset.sum_boole]
    unfold heavyParentCount heavyMinorsFinset
    refine Finset.card_bij (fun A hA ↦ ⟨A, Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1, (Finset.mem_filter.mp hA).2⟩⟩)
      (fun A hA ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun ⟨A, hAm⟩ hAf ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_attach, true_and]
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2 with ⟨_, h⟩
      exact h
    · refine ⟨A, ?_, rfl⟩
      have h1 := Finset.mem_filter.mp hAm
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1.1,
        ⟨(Finset.mem_powersetCard.mp h1.1).2, (Finset.mem_filter.mp hAf).2⟩⟩, h1.2⟩
  rw [hsum]
  refine Finset.measurable_sum _ fun A _ ↦ ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const
    (continuous_norm.measurable.comp (measurable_minorPermanent k le_rfl A.val _))

@[measurability]
theorem measurableSet_eventEPrimePrefix (n k : ℕ) (N lam ε c : ℝ) :
    MeasurableSet (eventEPrimePrefix n k N lam ε c) := by
  have hset : eventEPrimePrefix n k N lam ε c =
      eventEPrefix n k N lam ∩
        {M₀ | ε * (n : ℝ) * N / (2 * (growthK n ε c : ℝ)) ≤
          (((Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n))).filter fun B ↦
            1 ≤ heavyParentCount M₀ lam B ∧
              heavyParentCount M₀ lam B ≤ growthK n ε c).card : ℝ)} := rfl
  rw [hset]
  refine (measurableSet_eventEPrefix n k N lam).inter ?_
  have hsum : (fun M₀ : Matrix (Fin k) (Fin n) ℂ ↦
      ((Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n))).filter fun B ↦
        1 ≤ heavyParentCount M₀ lam B ∧ heavyParentCount M₀ lam B ≤ growthK n ε c).card) =
      fun M₀ ↦ ∑ B ∈ Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n)),
        if 1 ≤ heavyParentCount M₀ lam B ∧ heavyParentCount M₀ lam B ≤ growthK n ε c
        then 1 else 0 := by
    funext M₀; simp [Finset.sum_boole]
  refine measurableSet_le measurable_const
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp ?_)
  rw [hsum]
  refine Finset.measurable_sum _ fun B _ ↦ ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le measurable_const (measurable_heavyParentCount lam B)).inter
    (measurableSet_le (measurable_heavyParentCount lam B) measurable_const)

@[measurability]
theorem measurableSet_eventEDoublePrimePrefix (n k : ℕ) (N lam ε c : ℝ) :
    MeasurableSet (eventEDoublePrimePrefix n k N lam ε c) :=
  (measurableSet_eventEPrefix n k N lam).diff (measurableSet_eventEPrimePrefix n k N lam ε c)

/-- Row-conditioned population-growth branch (`E'`, `main.tex:696-700`): whenever
`1 ≤ growthK n ε c`, `M₀ ∈ E'_{k, N, λ, c}` yields `Pr(E_{k+1, n^c N, λ}) ≥ 1/3`. -/
theorem growing_many_large_minors_row_prime {n k : ℕ} (hk : k + 1 ≤ n)
    {ε N lam c : ℝ} (hε : 0 < ε) (hN : 0 < N)
    (hK : 1 ≤ growthK n ε c)
    {M₀ : Matrix (Fin k) (Fin n) ℂ} (hM₀ : M₀ ∈ eventEPrimePrefix n k N lam ε c) :
    (1 : ℝ) / 3 ≤
      (rowVector n).real {x | appendRow M₀ x ∈ eventEPrefix n (k + 1) ((n : ℝ) ^ c * N) lam} := by
  classical
  let K : ℕ := growthK n ε c
  let S_cand : Finset (Finset (Fin n)) :=
    (Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n))).filter fun B ↦
      1 ≤ heavyParentCount M₀ lam B ∧ heavyParentCount M₀ lam B ≤ K
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hScand_ge : ε * (n : ℝ) * N / (2 * (K : ℝ)) ≤ (S_cand.card : ℝ) := hM₀.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : 1 ≤ S_cand.card := by
    have : (0 : ℝ) < (S_cand.card : ℝ) := lt_of_lt_of_le (by positivity) hScand_ge
    exact_mod_cast this
  let enum : Fin S_cand.card ≃ S_cand := S_cand.equivFin.symm
  let Bfun : Fin S_cand.card → Finset (Fin n) := fun i ↦ (enum i).val
  have hB_card : ∀ i, (Bfun i).card = k + 1 := fun i ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (enum i).property).1).2
  let E : Fin S_cand.card → Set (Fin n → ℂ) := fun i ↦
    {x | lam ≤ ‖minorPermanent (appendRow M₀ x) (k + 1) le_rfl (Bfun i) (hB_card i)‖}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    measurableSet_le measurable_const
      (continuous_norm.measurable.comp
        ((measurable_minorPermanent (k + 1) le_rfl (Bfun i) (hB_card i)).comp
          (measurable_appendRow.comp (measurable_const.prodMk measurable_id))))
  -- Each `Bfun i` has at least one `λ`-heavy parent `A ⊆ Bfun i`, so `Pr(E i) ≥ e⁻¹ = 1 - δ`.
  let δ : ℝ := (Real.exp 1 - 1) / Real.exp 1
  have hE_prob : ∀ i, 1 - δ ≤ (rowVector n).real (E i) := by
    intro i
    have hpar_pos : 0 < heavyParentCount M₀ lam (Bfun i) :=
      lt_of_lt_of_le zero_lt_one (Finset.mem_filter.mp (enum i).property).2.1
    obtain ⟨A, hA_mem⟩ := Finset.card_pos.mp hpar_pos
    have hA_filt := Finset.mem_filter.mp hA_mem
    have hA_heavy_mem := Finset.mem_filter.mp hA_filt.1
    have hA_card : A.card = k := (Finset.mem_powersetCard.mp hA_heavy_mem.1).2
    have hA_heavy : lam ≤ ‖minorPermanent M₀ k le_rfl A hA_card‖ := by
      rcases hA_heavy_mem.2 with ⟨_, h⟩; exact h
    have hdiff_card : (Bfun i \ A).card = 1 := by
      rw [Finset.card_sdiff_of_subset hA_filt.2, hB_card i, hA_card]; simp
    rcases Finset.card_eq_one.mp hdiff_card with ⟨y, hy⟩
    have hyA : y ∉ A := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).2
    have hBins : insert y A = Bfun i := by
      ext z
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hzA)
        · exact (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self z)).1
        · exact hA_filt.2 hzA
      · intro hzB
        by_cases hzA : z ∈ A
        · exact Or.inr hzA
        · left
          have : z ∈ Bfun i \ A := Finset.mem_sdiff.mpr ⟨hzB, hzA⟩
          rwa [hy, Finset.mem_singleton] at this
    have hsub : {x : Fin n → ℂ | ‖minorPermanent M₀ k le_rfl A hA_card‖ ≤
        ‖minorPermanent (appendRow M₀ x) (k + 1) le_rfl (insert y A)
          (by rw [Finset.card_insert_of_notMem hyA, hA_card])‖} ⊆ E i := by
      intro x hx
      simp only [E, Set.mem_ofPred_eq] at hx ⊢
      have heq : minorPermanent (appendRow M₀ x) (k + 1) le_rfl (insert y A)
          (by rw [Finset.card_insert_of_notMem hyA, hA_card]) =
        minorPermanent (appendRow M₀ x) (k + 1) le_rfl (Bfun i) (hB_card i) := by
        grind
      rw [← heq]
      exact hA_heavy.trans hx
    have h1δ : 1 - δ = Real.exp (-1) := by
      dsimp only [δ]
      have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      rw [Real.exp_neg]
      field_simp [he]
      ring
    rw [h1δ]
    exact (large_parent_has_large_child M₀ A hA_card hyA).trans (measureReal_mono hsub)
  let c₀ : ℝ := 3 * (Real.exp 1 - 1) / (2 * Real.exp 1)
  have hc₀_pos : 0 < c₀ := by
    have : (1 : ℝ) < Real.exp 1 := by simp
    exact div_pos (by linarith) (by positivity)
  have hfm := first_moment_lemma_card (μ := rowVector n) hm_pos hE_meas hc₀_pos hE_prob
  have hthird : 1 - δ / c₀ = 1 / 3 := by
    dsimp only [δ, c₀]
    have he1 : Real.exp 1 - 1 ≠ 0 := by
      have : (1 : ℝ) < Real.exp 1 := by simp
      linarith
    have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [he, he1]
    ring
  rw [hthird] at hfm
  refine hfm.trans (measureReal_mono fun x hx ↦ ?_)
  simp only [Set.mem_ofPred_eq, mem_eventEPrefix_iff] at hx ⊢
  -- Lower bound the number of `λ`-heavy elements in `S_cand`.
  let Sgood := Finset.univ.filter fun i : Fin S_cand.card ↦ x ∈ E i
  have hgood_ge : (1 - c₀) * (S_cand.card : ℝ) ≤ (Sgood.card : ℝ) := by
    have hsplit : Sgood.card + (Finset.univ.filter fun i : Fin S_cand.card ↦ x ∉ E i).card =
        S_cand.card := by
      simpa [Sgood] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun i : Fin S_cand.card ↦ x ∈ E i)
    have hcast : (Sgood.card : ℝ) +
        ((Finset.univ.filter fun i : Fin S_cand.card ↦ x ∉ E i).card : ℝ) = (S_cand.card : ℝ) := by
      exact_mod_cast hsplit
    linarith
  have hK_le : (K : ℝ) ≤ ε * gammaGrowth * (n : ℝ) ^ (1 - c) := by
    dsimp only [K]
    rw [growthK_eq]
    exact Nat.floor_le (by positivity [gammaGrowth_pos])
  have h1c₀ : 1 - c₀ = 2 * gammaGrowth := by
    rw [gammaGrowth_eq]
    dsimp only [c₀]
    ring
  have hnc_le : (n : ℝ) ^ c * N ≤ (1 - c₀) * (S_cand.card : ℝ) := by
    rw [h1c₀]
    calc (n : ℝ) ^ c * N
        = (ε * gammaGrowth * (n : ℝ) * N) / (ε * gammaGrowth * (n : ℝ) ^ (1 - c)) := by
          have hpow : (n : ℝ) = (n : ℝ) ^ c * (n : ℝ) ^ (1 - c) := by
            rw [← Real.rpow_add hn_pos]
            simp
          have hden : ε * gammaGrowth * (n : ℝ) ^ (1 - c) ≠ 0 :=
            (mul_pos (mul_pos hε gammaGrowth_pos) (Real.rpow_pos_of_pos hn_pos _)).ne'
          conv_lhs => rw [← mul_div_cancel_right₀ ((n : ℝ) ^ c * N) hden]
          congr 1
          calc (n : ℝ) ^ c * N * (ε * gammaGrowth * (n : ℝ) ^ (1 - c))
              = ε * gammaGrowth * ((n : ℝ) ^ c * (n : ℝ) ^ (1 - c)) * N := by ring
            _ = ε * gammaGrowth * (n : ℝ) * N := by rw [← hpow]
      _ ≤ (ε * gammaGrowth * (n : ℝ) * N) / (K : ℝ) :=
          div_le_div_of_nonneg_left (by positivity [gammaGrowth_pos]) hKpos hK_le
      _ = 2 * gammaGrowth * (ε * (n : ℝ) * N / (2 * (K : ℝ))) := by ring
      _ ≤ 2 * gammaGrowth * (S_cand.card : ℝ) :=
          mul_le_mul_of_nonneg_left hScand_ge (by positivity [gammaGrowth_pos])
  have hinj : Sgood.card ≤ heavyMinorCount (appendRow M₀ x) (k + 1) le_rfl lam := by
    rw [← card_heavyMinorsFinset]
    refine Finset.card_le_card_of_injOn Bfun (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ h ↦ enum.injective (Subtype.ext h))
    refine Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (enum i).property).1, ⟨hB_card i, (Finset.mem_filter.mp hi).2⟩⟩
  exact hnc_le.trans (hgood_ge.trans (by exact_mod_cast hinj))

/-- Row-conditioned magnitude-growth branch (`E''`, `main.tex:702-703`): whenever
`growthK n ε c ≥ 1` and `2 * n^(1 - 2c) / growthK n ε c ≤ n^(-c/4)`, `M₀ ∈ E''_{k, N, λ, c}`
yields `Pr(E_{k+1, ε N / 4, n^{1/2 - c} λ}) ≥ 1 - n^{-c/4}`. -/
theorem growing_many_large_minors_row_doublePrime {n k : ℕ} (hk : k + 1 ≤ n)
    {ε N lam c : ℝ} (hε : 0 < ε) (hkε : (k : ℝ) ≤ (1 - ε) * n) (hN : 0 < N) (hlam : 0 < lam)
    (hK : 1 ≤ growthK n ε c)
    (hn_thresh : 2 * (n : ℝ) ^ (1 - 2 * c) / (growthK n ε c : ℝ) ≤ (n : ℝ) ^ (-c / 4))
    {M₀ : Matrix (Fin k) (Fin n) ℂ} (hM₀ : M₀ ∈ eventEDoublePrimePrefix n k N lam ε c) :
    1 - (n : ℝ) ^ (-c / 4) ≤
      (rowVector n).real
        {x | appendRow M₀ x ∈ eventEPrefix n (k + 1) (ε * N / 4)
          ((n : ℝ) ^ ((1 : ℝ) / 2 - c) * lam)} := by
  classical
  let K : ℕ := growthK n ε c
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let S₀ : Finset (Finset (Fin n)) := heavyMinorsFinset M₀ lam
  let Pkp1 : Finset (Finset (Fin n)) := Finset.powersetCard (k + 1) (Finset.univ : Finset (Fin n))
  let S_low : Finset (Finset (Fin n)) :=
    Pkp1.filter fun B ↦ 1 ≤ heavyParentCount M₀ lam B ∧ heavyParentCount M₀ lam B ≤ K
  let S_high : Finset (Finset (Fin n)) :=
    Pkp1.filter fun B ↦ K < heavyParentCount M₀ lam B
  -- Double counting: `∑_{B ∈ Pkp1} heavyParentCount M₀ lam B = S₀.card * (n - k) ≥ ε n N`.
  have hsum_edges : ∑ B ∈ Pkp1, heavyParentCount M₀ lam B = S₀.card * (n - k) := by
    have h1 : ∑ B ∈ Pkp1, heavyParentCount M₀ lam B =
        ∑ A ∈ S₀, (Pkp1.filter fun B ↦ A ⊆ B).card := by
      simp only [heavyParentCount, Finset.card_filter]
      rw [Finset.sum_comm]
    rw [h1]
    have hdeg : ∀ A ∈ S₀, (Pkp1.filter fun B ↦ A ⊆ B).card = n - k := by
      intro A hA
      have hA_card : A.card = k :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
      have hcard_compl : Aᶜ.card = n - k := by
        rw [Finset.card_compl, Fintype.card_fin, hA_card]
      rw [← hcard_compl]
      symm
      refine Finset.card_bij (fun y _ ↦ insert y A) (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
        (fun B hB ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hy), hA_card]⟩,
          Finset.subset_insert y A⟩
      · have hmem : y₁ ∈ insert y₂ A := heq ▸ Finset.mem_insert_self y₁ A
        exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_compl.mp hy₁)
      · have hsub : A ⊆ B := (Finset.mem_filter.mp hB).2
        have hBcard : B.card = k + 1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
        have hdiff : (B \ A).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub, hBcard, hA_card]; simp
        rcases Finset.card_eq_one.mp hdiff with ⟨y, hy⟩
        have hy_sdiff : y ∈ B \ A := by rw [hy]; exact Finset.mem_singleton_self y
        refine ⟨y, Finset.mem_compl.mpr (Finset.mem_sdiff.mp hy_sdiff).2, ?_⟩
        calc insert y A = {y} ∪ A := rfl
          _ = B \ A ∪ A := by rw [hy]
          _ = B := Finset.sdiff_union_of_subset hsub
    rw [Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  -- Bound `∑ B ∈ Pkp1, heavyParentCount B ≤ K * S_low.card + n * S_high.card`.
  have hsum_ub : ∑ B ∈ Pkp1, heavyParentCount M₀ lam B ≤ K * S_low.card + n * S_high.card := by
    have hsplit : ∑ B ∈ Pkp1, heavyParentCount M₀ lam B =
        (∑ B ∈ S_low, heavyParentCount M₀ lam B) + (∑ B ∈ S_high, heavyParentCount M₀ lam B) := by
      have hdisj : Disjoint S_low S_high := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
      rw [← Finset.sum_union hdisj]
      refine (Finset.sum_subset (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _)) fun B hB hnot ↦ ?_).symm
      by_contra hne
      have hpos : 1 ≤ heavyParentCount M₀ lam B := Nat.pos_of_ne_zero hne
      by_cases hle : heavyParentCount M₀ lam B ≤ K
      · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, hpos, hle⟩))
      · exact hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, by omega⟩))
    rw [hsplit]
    have h1 : ∑ B ∈ S_low, heavyParentCount M₀ lam B ≤ K * S_low.card := by
      calc ∑ B ∈ S_low, heavyParentCount M₀ lam B
          ≤ ∑ _ ∈ S_low, K := Finset.sum_le_sum fun B hB ↦ (Finset.mem_filter.mp hB).2.2
        _ = K * S_low.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ B ∈ S_high, heavyParentCount M₀ lam B ≤ n * S_high.card := by
      calc ∑ B ∈ S_high, heavyParentCount M₀ lam B
          ≤ ∑ _ ∈ S_high, n := by
            refine Finset.sum_le_sum fun B hB ↦ ?_
            have hBcard : B.card = k + 1 :=
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
            -- Each parent `A ⊆ B` of size `k` is `B.erase y` for some `y ∈ B`.
            have hle_B : heavyParentCount M₀ lam B ≤ B.card := by
              unfold heavyParentCount
              have hsub_er : ((heavyMinorsFinset M₀ lam).filter fun A ↦ A ⊆ B) ⊆
                  B.image (fun y ↦ B.erase y) := by
                intro A hA
                have hAf := Finset.mem_filter.mp hA
                have hAc : A.card = k :=
                  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAf.1).1).2
                have hdiff : (B \ A).card = 1 := by
                  rw [Finset.card_sdiff_of_subset hAf.2, hBcard, hAc]; simp
                rcases Finset.card_eq_one.mp hdiff with ⟨y, hy⟩
                have hyB : y ∈ B := (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1
                refine Finset.mem_image.mpr ⟨y, hyB, ?_⟩
                ext z
                simp only [Finset.mem_erase]
                constructor
                · rintro ⟨hzy, hzB⟩
                  by_contra hzA
                  have : z ∈ B \ A := Finset.mem_sdiff.mpr ⟨hzB, hzA⟩
                  rw [hy, Finset.mem_singleton] at this
                  exact hzy this
                · intro hzA
                  exact ⟨fun hzy ↦ (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).2
                    (hzy ▸ hzA), hAf.2 hzA⟩
              exact (Finset.card_le_card hsub_er).trans Finset.card_image_le
            exact hle_B.trans (by omega)
        _ = n * S_high.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- Deduce `S_high.card ≥ ε N / 2` from `M₀ ∉ E'`.
  have hShigh_ge : ε * N / 2 ≤ (S_high.card : ℝ) := by
    have hnotE' : (S_low.card : ℝ) < ε * (n : ℝ) * N / (2 * (K : ℝ)) := by
      by_contra hge
      push Not at hge
      exact hM₀.2 ⟨hM₀.1, hge⟩
    have hS₀_ge : N ≤ (S₀.card : ℝ) := by
      rw [card_heavyMinorsFinset]
      exact mem_eventEPrefix_iff.mp hM₀.1
    have hnk_ge : ε * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.le_of_succ_le hk)]; linarith
    have hlb : ε * (n : ℝ) * N ≤ (K : ℝ) * (S_low.card : ℝ) + (n : ℝ) * (S_high.card : ℝ) := by
      have hcast : ((S₀.card * (n - k) : ℕ) : ℝ) ≤
          (K : ℝ) * (S_low.card : ℝ) + (n : ℝ) * (S_high.card : ℝ) := by
        rw [← hsum_edges]
        exact_mod_cast hsum_ub
      have hmul : ε * (n : ℝ) * N ≤ (S₀.card : ℝ) * ((n - k : ℕ) : ℝ) := by
        calc ε * (n : ℝ) * N = N * (ε * (n : ℝ)) := by ring
          _ ≤ (S₀.card : ℝ) * ((n - k : ℕ) : ℝ) :=
              mul_le_mul hS₀_ge hnk_ge (by positivity) (Nat.cast_nonneg _)
      exact hmul.trans (by simpa [Nat.cast_mul] using hcast)
    have hKlow : (K : ℝ) * (S_low.card : ℝ) < ε * (n : ℝ) * N / 2 := by
      have := mul_lt_mul_of_pos_left hnotE' hKpos
      have hsimp : (K : ℝ) * (ε * (n : ℝ) * N / (2 * (K : ℝ))) = ε * (n : ℝ) * N / 2 := by
        field_simp [hKpos.ne']
      linarith
    nlinarith
  have hm_pos : 1 ≤ S_high.card := by
    have : (0 : ℝ) < (S_high.card : ℝ) := lt_of_lt_of_le (by positivity) hShigh_ge
    exact_mod_cast this
  let enum : Fin S_high.card ≃ S_high := S_high.equivFin.symm
  let Bfun : Fin S_high.card → Finset (Fin n) := fun i ↦ (enum i).val
  have hB_card : ∀ i, (Bfun i).card = k + 1 := fun i ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (enum i).property).1).2
  let r : ℝ := (n : ℝ) ^ ((1 : ℝ) / 2 - c)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hn_pos _
  let E : Fin S_high.card → Set (Fin n → ℂ) := fun i ↦
    {x | r * lam ≤ ‖minorPermanent (appendRow M₀ x) (k + 1) le_rfl (Bfun i) (hB_card i)‖}
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    measurableSet_le measurable_const
      (continuous_norm.measurable.comp
        ((measurable_minorPermanent (k + 1) le_rfl (Bfun i) (hB_card i)).comp
          (measurable_appendRow.comp (measurable_const.prodMk measurable_id))))
  -- Apply `gaussian_littlewood_offord` to each `Bfun i` (which has `> K` `λ`-heavy parents!).
  let δ : ℝ := (n : ℝ) ^ (1 - 2 * c) / (K : ℝ)
  have hE_prob : ∀ i, 1 - δ ≤ (rowVector n).real (E i) := by
    intro i
    let v : Fin n → ℂ := fun j ↦
      if hj : j ∈ Bfun i then
        minorPermanent M₀ k le_rfl ((Bfun i).erase j)
          (by rw [Finset.card_erase_of_mem hj, hB_card i]; simp)
      else 0
    have hcof : ∀ x : Fin n → ℂ,
        minorPermanent (appendRow M₀ x) (k + 1) le_rfl (Bfun i) (hB_card i) =
          ∑ j : Fin n, x j * v j := by
      intro x
      rw [minorPermanent_cofactor le_rfl (appendRow M₀ x) (Bfun i) (hB_card i)]
      have hterm : ∀ y : Bfun i,
          appendRow M₀ x ⟨k, Nat.lt_succ_self k⟩ y.val *
            minorPermanent (appendRow M₀ x) k (Nat.le_succ k) ((Bfun i).erase y.val)
              (by rw [Finset.card_erase_of_mem y.property, hB_card i]; simp) =
          x y.val * v y.val := by
        intro y
        have hrow : appendRow M₀ x ⟨k, Nat.lt_succ_self k⟩ y.val = x y.val :=
          appendRow_last M₀ x y.val
        have hmp : minorPermanent (appendRow M₀ x) k (Nat.le_succ k) ((Bfun i).erase y.val)
            (by rw [Finset.card_erase_of_mem y.property, hB_card i]; simp) =
          minorPermanent M₀ k le_rfl ((Bfun i).erase y.val)
            (by rw [Finset.card_erase_of_mem y.property, hB_card i]; simp) := by
          simpa only [prefixMatrix_appendRow] using
            (minorPermanent_prefixMatrix (hk := le_rfl) (hk' := Nat.le_succ k) (appendRow M₀ x)
              ((Bfun i).erase y.val) _).symm
        rw [hrow, hmp]
        simp [v, y.property]
      simp_rw [hterm]
      rw [Finset.sum_coe_sort (Bfun i) (fun j ↦ x j * v j)]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      simp [v, hj]
    have hv_card : K ≤ (Finset.univ.filter fun j : Fin n ↦ lam ≤ ‖v j‖).card := by
      have hpar : K < heavyParentCount M₀ lam (Bfun i) := (Finset.mem_filter.mp (enum i).property).2
      have hle : heavyParentCount M₀ lam (Bfun i) ≤
          (Finset.univ.filter fun j : Fin n ↦ lam ≤ ‖v j‖).card := by
        unfold heavyParentCount
        refine Finset.card_le_card_of_injOn
          (fun A ↦
            if hA : A ∈ (heavyMinorsFinset M₀ lam).filter fun A ↦ A ⊆ Bfun i then
              have hAf := Finset.mem_filter.mp hA
              have hAc : A.card = k :=
                (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAf.1).1).2
              have hdiff : (Bfun i \ A).card = 1 := by
                rw [Finset.card_sdiff_of_subset hAf.2, hB_card i, hAc]; simp
              (Finset.card_eq_one.mp hdiff).choose
            else ⟨0, by omega⟩)
          (fun A hA ↦ ?_) (fun A₁ hA₁ A₂ hA₂ heq ↦ ?_)
        · rw [Finset.mem_coe] at hA ⊢
          simp only [dite_eq_left hA]
          have hAf := Finset.mem_filter.mp hA
          have hAc : A.card = k :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAf.1).1).2
          have hdiff : (Bfun i \ A).card = 1 := by
            rw [Finset.card_sdiff_of_subset hAf.2, hB_card i, hAc]; simp
          set y := (Finset.card_eq_one.mp hdiff).choose
          have hspec : Bfun i \ A = {y} := (Finset.card_eq_one.mp hdiff).choose_spec
          have hyB : y ∈ Bfun i := (Finset.mem_sdiff.mp (hspec ▸ Finset.mem_singleton_self y)).1
          have her : (Bfun i).erase y = A := by
            ext z
            simp only [Finset.mem_erase]
            constructor
            · rintro ⟨hzy, hzB⟩
              by_contra hzA
              have : z ∈ Bfun i \ A := Finset.mem_sdiff.mpr ⟨hzB, hzA⟩
              rw [hspec, Finset.mem_singleton] at this
              exact hzy this
            · intro hzA
              exact ⟨fun hzy ↦ (Finset.mem_sdiff.mp (hspec ▸ Finset.mem_singleton_self y)).2
                (hzy ▸ hzA), hAf.2 hzA⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, v, dite_eq_left hyB]
          rcases (Finset.mem_filter.mp hAf.1).2 with ⟨_, hlamA⟩
          convert hlamA using 2
          grind
        · rw [Finset.mem_coe] at hA₁ hA₂
          simp only [dite_eq_left hA₁, dite_eq_left hA₂] at heq
          have hAf₁ := Finset.mem_filter.mp hA₁
          have hAc₁ : A₁.card = k :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAf₁.1).1).2
          have hdiff₁ : (Bfun i \ A₁).card = 1 := by
            rw [Finset.card_sdiff_of_subset hAf₁.2, hB_card i, hAc₁]; simp
          have hAf₂ := Finset.mem_filter.mp hA₂
          have hAc₂ : A₂.card = k :=
            (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hAf₂.1).1).2
          have hdiff₂ : (Bfun i \ A₂).card = 1 := by
            rw [Finset.card_sdiff_of_subset hAf₂.2, hB_card i, hAc₂]; simp
          have hsdiff : Bfun i \ A₁ = Bfun i \ A₂ := by
            rw [(Finset.card_eq_one.mp hdiff₁).choose_spec,
              (Finset.card_eq_one.mp hdiff₂).choose_spec, heq]
          have h1 : Bfun i \ (Bfun i \ A₁) = A₁ := Finset.sdiff_sdiff_eq_self hAf₁.2
          have h2 : Bfun i \ (Bfun i \ A₂) = A₂ := Finset.sdiff_sdiff_eq_self hAf₂.2
          rw [← h1, ← h2, hsdiff]
      omega
    have hlo := gaussian_littlewood_offord hK hlam v hv_card hr_pos
    have hr_sq : r ^ 2 = (n : ℝ) ^ (1 - 2 * c) := by
      dsimp only [r]
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2 - c)) 2, ← Real.rpow_mul hn_pos.le]
      congr 1; ring
    rw [hr_sq] at hlo
    have hcompl_sub : (E i)ᶜ ⊆ {a : Fin n → ℂ | ‖∑ j : Fin n, a j * v j‖ ≤ r * lam} := by
      intro x hx
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
      rw [← hcof x]
      exact hx.le
    have hfail : (rowVector n).real (E i)ᶜ ≤ δ :=
      (measureReal_mono hcompl_sub).trans hlo
    rw [measureReal_compl (hE_meas i), probReal_univ] at hfail
    linarith
  have hfm := first_moment_lemma_card (μ := rowVector n) hm_pos hE_meas
    (by norm_num : (0 : ℝ) < 1 / 2) hE_prob
  have hdiv : δ / (1 / 2 : ℝ) = 2 * (n : ℝ) ^ (1 - 2 * c) / (K : ℝ) := by
    dsimp only [δ]; ring
  rw [hdiv] at hfm
  have hprob_step : 1 - (n : ℝ) ^ (-c / 4) ≤
      (rowVector n).real {x | ((Finset.univ.filter fun i : Fin S_high.card ↦ x ∉ E i).card : ℝ) ≤
        1 / 2 * (S_high.card : ℝ)} :=
    (by linarith : 1 - (n : ℝ) ^ (-c / 4) ≤ 1 - 2 * (n : ℝ) ^ (1 - 2 * c) / (K : ℝ)).trans hfm
  refine hprob_step.trans (measureReal_mono fun x hx ↦ ?_)
  simp only [Set.mem_ofPred_eq, mem_eventEPrefix_iff] at hx ⊢
  let Sgood := Finset.univ.filter fun i : Fin S_high.card ↦ x ∈ E i
  have hgood_ge : (S_high.card : ℝ) / 2 ≤ (Sgood.card : ℝ) := by
    have hsplit : Sgood.card + (Finset.univ.filter fun i : Fin S_high.card ↦ x ∉ E i).card =
        S_high.card := by
      simpa [Sgood] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun i : Fin S_high.card ↦ x ∈ E i)
    have hcast : (Sgood.card : ℝ) +
        ((Finset.univ.filter fun i : Fin S_high.card ↦ x ∉ E i).card : ℝ) =
        (S_high.card : ℝ) := by exact_mod_cast hsplit
    linarith
  have hinj : Sgood.card ≤ heavyMinorCount (appendRow M₀ x) (k + 1) le_rfl (r * lam) := by
    rw [← card_heavyMinorsFinset]
    refine Finset.card_le_card_of_injOn Bfun (fun i hi ↦ ?_)
      (fun i₁ _ i₂ _ h ↦ enum.injective (Subtype.ext h))
    exact Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (enum i).property).1, ⟨hB_card i, (Finset.mem_filter.mp hi).2⟩⟩
  have hcnt_real : (Sgood.card : ℝ) ≤
      (heavyMinorCount (appendRow M₀ x) (k + 1) le_rfl (r * lam) : ℝ) := by exact_mod_cast hinj
  linarith

/-- Threshold existence helper: for any `ε > 0` and `0 < c < 1`, there exists `N₀` such that
for all `n ≥ N₀`, `1 ≤ growthK n ε c` and `2 n^(1-2c) / growthK n ε c ≤ n^(-c/4)`. -/
theorem exists_growth_threshold {ε c : ℝ} (hε : 0 < ε) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      1 ≤ growthK n ε c ∧
      2 * (n : ℝ) ^ (1 - 2 * c) / (growthK n ε c : ℝ) ≤ (n : ℝ) ^ (-c / 4) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have h34 : 0 < 3 * c / 4 := by positivity
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ ε * gammaGrowth * (n : ℝ) ^ (1 - c))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (mul_pos hε gammaGrowth_pos)
      ((tendsto_rpow_atTop h1c).comp tendsto_natCast_atTop_atTop)
  have ht2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 * c / 4)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop h34).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (ht1.eventually_ge_atTop 2)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (ht2.eventually_ge_atTop (4 / (ε * gammaGrowth)))
  refine ⟨max N₁ (max N₂ 1), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hge2 : 2 ≤ ε * gammaGrowth * (n : ℝ) ^ (1 - c) := hN₁ n (le_trans (le_max_left _ _) hn)
  have hK1 : 1 ≤ growthK n ε c := by
    rw [growthK_eq]
    exact Nat.le_floor (by push_cast; linarith)
  have hK_half : ε * gammaGrowth * (n : ℝ) ^ (1 - c) / 2 ≤ (growthK n ε c : ℝ) := by
    rw [growthK_eq]
    have hlt := Nat.lt_floor_add_one (ε * gammaGrowth * (n : ℝ) ^ (1 - c))
    linarith
  have hKpos : (0 : ℝ) < (growthK n ε c : ℝ) := by exact_mod_cast hK1
  have hge34 : 4 / (ε * gammaGrowth) ≤ (n : ℝ) ^ (3 * c / 4) :=
    hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
  refine ⟨hK1, ?_⟩
  calc 2 * (n : ℝ) ^ (1 - 2 * c) / (growthK n ε c : ℝ)
      ≤ 2 * (n : ℝ) ^ (1 - 2 * c) / (ε * gammaGrowth * (n : ℝ) ^ (1 - c) / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity [gammaGrowth_pos]) hK_half
    _ = (4 / (ε * gammaGrowth)) * ((n : ℝ) ^ (1 - 2 * c) / (n : ℝ) ^ (1 - c)) := by ring
    _ = (4 / (ε * gammaGrowth)) * (n : ℝ) ^ (-c) := by
        rw [← Real.rpow_sub hn_pos]
        congr 2; ring
    _ ≤ (n : ℝ) ^ (3 * c / 4) * (n : ℝ) ^ (-c) :=
        mul_le_mul_of_nonneg_right hge34 (Real.rpow_nonneg hn_pos.le _)
    _ = (n : ℝ) ^ (-c / 4) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; ring

/-- Proposition (`lemma:growingmanylargeminors_main` / `prop:growingmanylargeminors`,
`main.tex:330-340,647-661`): for `ε > 0`, `0 < c < 1`, and sufficiently large `n` (depending on
`ε, c`), for every `1 ≤ k ≤ (1 - ε) n`, `N > 0`, `λ > 0`, the events `E'_{k, N, λ, c}` and
`E''_{k, N, λ, c}` partition `E_{k, N, λ}`, depend only on the first `k` rows, and satisfy:
* `Pr(E_{k+1, n^c N, λ} ∩ E') ≥ (1/3) Pr(E')` (hence `Pr(· | E') ≥ 1/3` when `Pr(E') > 0`), and
* `Pr(E_{k+1, ε N / 4, n^{1/2-c} λ} ∩ E'') ≥ (1 - n^{-c/4}) Pr(E'')`
  (hence `Pr(· | E'') ≥ 1 - n^{-c/4}` when `Pr(E'') > 0`). -/
theorem growing_many_large_minors {ε c : ℝ} (hε : 0 < ε) (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ, (hk : k + 1 ≤ n) → (k : ℝ) ≤ (1 - ε) * n →
      ∀ {N lam : ℝ}, 0 < N → 0 < lam →
        Disjoint (eventEPrime n k (Nat.le_of_succ_le hk) N lam ε c)
          (eventEDoublePrime n k (Nat.le_of_succ_le hk) N lam ε c) ∧
        eventEPrime n k (Nat.le_of_succ_le hk) N lam ε c ∪
          eventEDoublePrime n k (Nat.le_of_succ_le hk) N lam ε c =
          eventE n k (Nat.le_of_succ_le hk) N lam ∧
        (1 : ℝ) / 3 * (ginibreComplex n n).real
            (eventEPrime n k (Nat.le_of_succ_le hk) N lam ε c) ≤
          (ginibreComplex n n).real
            (eventEPrime n k (Nat.le_of_succ_le hk) N lam ε c ∩
              eventE n (k + 1) hk ((n : ℝ) ^ c * N) lam) ∧
        (1 - (n : ℝ) ^ (-c / 4)) * (ginibreComplex n n).real
            (eventEDoublePrime n k (Nat.le_of_succ_le hk) N lam ε c) ≤
          (ginibreComplex n n).real
            (eventEDoublePrime n k (Nat.le_of_succ_le hk) N lam ε c ∩
              eventE n (k + 1) hk (ε * N / 4) ((n : ℝ) ^ ((1 : ℝ) / 2 - c) * lam)) := by
  obtain ⟨N₀, hN₀⟩ := exists_growth_threshold hε hc0 hc1
  refine ⟨max N₀ 1, fun n hn k hk hkε N lam hN hlam ↦ ?_⟩
  obtain ⟨hK1, hthresh⟩ := hN₀ n (le_trans (le_max_left _ _) hn)
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (eventEPrimePrefix_disjoint_doublePrime n k N lam ε c).preimage _
  · rw [eventEPrime, eventEDoublePrime, ← Set.preimage_union,
      eventEPrimePrefix_union_doublePrime, ← eventE_eq_preimage_prefix]
  · rw [eventEPrime, eventE_eq_preimage_prefix n (k + 1) hk ((n : ℝ) ^ c * N) lam]
    exact measureReal_inter_ge_of_row_bound hk (measurableSet_eventEPrimePrefix n k N lam ε c)
      (measurableSet_eventEPrefix n (k + 1) ((n : ℝ) ^ c * N) lam) (by norm_num)
      fun M₀ hM₀ ↦ growing_many_large_minors_row_prime hk hε hN hK1 hM₀
  · rw [eventEDoublePrime,
      eventE_eq_preimage_prefix n (k + 1) hk (ε * N / 4) ((n : ℝ) ^ ((1 : ℝ) / 2 - c) * lam)]
    have hp : 0 ≤ 1 - (n : ℝ) ^ (-c / 4) := by
      have h1 : (n : ℝ) ^ (-c / 4) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : (1 : ℝ) ≤ n)
          (by linarith : -c / 4 ≤ 0)
      linarith
    exact measureReal_inter_ge_of_row_bound hk
      (measurableSet_eventEDoublePrimePrefix n k N lam ε c)
      (measurableSet_eventEPrefix n (k + 1) (ε * N / 4) ((n : ℝ) ^ ((1 : ℝ) / 2 - c) * lam)) hp
      fun M₀ hM₀ ↦ growing_many_large_minors_row_doublePrime hk hε hkε hN hlam hK1 hthresh hM₀

end Papers.arxiv_2607_22088
