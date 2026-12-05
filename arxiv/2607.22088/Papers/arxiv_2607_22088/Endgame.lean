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

public import Papers.arxiv_2607_22088.EndgameIter
import Papers.arxiv_2607_22088.Preliminaries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Endgame Proposition (`arXiv:2607.22088`)

Formalizes Proposition `endgame` (`main.tex:832-839`, Section `sec:endgame`, `main.tex:960-971`),
combining Corollary 6.2 (`many_complement_disjoint_heavy_minors_inter`), `L - 1` iterations of
Lemma `iteration` (`endgame_iteration_row`), and a final Gaussian Littlewood–Offord step to prove
`Pr(E_{n, 1, n^{-log n} λ} | E_{k, 1, λ}) ≥ 1 - n^{-cEndgame}` uniformly for `1 ≤ k ≤ (1 - ε) n`
and `λ > 0`.

## Main definitions

* `Papers.arxiv_2607_22088.cEndgame`: explicit universal endgame exponent
  `min (cEndgameBase / 200) (1 / 40) > 0`.

## Main results

* `Papers.arxiv_2607_22088.prop_endgame_inter`: joint-event form
  `(1 - n^{-cEndgame}) Pr(E_{k, 1, λ}) ≤ Pr(E_{k, 1, λ} ∩ E_{n, 1, n^{-log n} λ})`.
* `Papers.arxiv_2607_22088.prop_endgame`: Proposition `endgame` (`main.tex:832-839`),
  `Pr(E_{n, 1, n^{-log n} λ} | E_{k, 1, λ}) ≥ 1 - n^{-cEndgame}` for all `n ≥ N₀(ε)`,
  `1 ≤ k ≤ (1 - ε) n`, and `λ > 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Equiv Set
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_22088

/-- Explicit universal endgame decay exponent `min (cEndgameBase / 200) (1 / 40) > 0`. -/
def cEndgame : ℝ := min (cEndgameBase / 200) (1 / 40)

theorem cEndgame_pos : 0 < cEndgame := by
  unfold cEndgame
  exact lt_min (div_pos cEndgameBase_pos (by norm_num)) (by norm_num)

theorem cEndgame_le : cEndgame ≤ 1 / 40 := by
  unfold cEndgame
  exact min_le_right _ _

/-- Bernoulli inequality `1 - m * x ≤ (1 - x) ^ m` for `x ≤ 1`. -/
private theorem one_sub_mul_le_pow {x : ℝ} (hx1 : x ≤ 1) (m : ℕ) :
    1 - (m : ℝ) * x ≤ (1 - x) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul : (1 - (m : ℝ) * x) * (1 - x) ≤ (1 - x) ^ m * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hquad : 1 - ((m : ℝ) + 1) * x ≤ (1 - (m : ℝ) * x) * (1 - x) := by
      have : 0 ≤ (m : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x)
      nlinarith
    exact hquad.trans hmul

/-- Iterated integer division by `12`: `N_0 / 12 ^ t - 1 ≤ N_t` for `N_{t+1} = N_t / 12`. -/
private def div12Iter (N₀ : ℕ) : ℕ → ℕ
  | 0 => N₀
  | t + 1 => div12Iter N₀ t / 12

private theorem div12Iter_ge (N₀ : ℕ) (t : ℕ) :
    (N₀ : ℝ) / (12 : ℝ) ^ t - 1 ≤ (div12Iter N₀ t : ℝ) := by
  induction t with
  | zero => simp [div12Iter]
  | succ t ih =>
    have hstep : (div12Iter N₀ t : ℝ) / 12 - 11 / 12 ≤ (div12Iter N₀ (t + 1) : ℝ) := by
      have hrem : div12Iter N₀ t < 12 * (div12Iter N₀ t / 12) + 12 := by
        have := Nat.div_add_mod (div12Iter N₀ t) 12
        have := Nat.mod_lt (div12Iter N₀ t) (by norm_num : 0 < 12)
        omega
      have hrem_r : (div12Iter N₀ t : ℝ) ≤ 12 * (div12Iter N₀ (t + 1) : ℝ) + 11 := by
        have : div12Iter N₀ t ≤ 12 * (div12Iter N₀ t / 12) + 11 := by omega
        exact_mod_cast this
      linarith
    have hpow : (N₀ : ℝ) / (12 : ℝ) ^ (t + 1) = ((N₀ : ℝ) / (12 : ℝ) ^ t) / 12 := by
      rw [pow_succ, div_div]
    rw [hpow]
    linarith

/-- Final row step (`main.tex:968-971`): conditioned on `M₀ ∈ F_{1, N, λ'}` (with `1 ≤ N`,
`λ' > 0`, `1 ≤ n`), exposing row `n` yields `E_{n, 1, λ'}` with probability at least `1 - 1 / N`. -/
private theorem endgame_final_step_row {n N : ℕ} (hn : 1 ≤ n) (hN : 1 ≤ N) {lam' : ℝ}
    (hlam' : 0 < lam') {M₀ : Matrix (Fin (n - 1)) (Fin n) ℂ}
    (hM₀ : M₀ ∈ eventFPrefix n 1 N lam') :
    1 - 1 / (N : ℝ) ≤
      (rowVector n).real
        {x | appendRow M₀ x ∈
          (fun M₁ : Matrix (Fin (n - 1 + 1)) (Fin n) ℂ ↦
            Matrix.of fun i c ↦ M₁ ⟨i.val, by omega⟩ c) ⁻¹'
          eventEPrefix n n 1 lam'} := by
  classical
  rw [mem_eventFPrefix_iff] at hM₀
  rcases hM₀ with ⟨A, hA_card, hA_heavy, hA_disj⟩
  -- Each `(A i)ᶜ` has size `1`, yielding `N` distinct columns `h i` with `A i = univ.erase (h i)`.
  have hAc_card : ∀ i : Fin N, (A i)ᶜ.card = 1 := fun i ↦ by
    rw [Finset.card_compl, Fintype.card_fin, hA_card i]; omega
  let h : Fin N → Fin n := fun i ↦ (A i)ᶜ.min' (Finset.card_pos.mp (by rw [hAc_card i]; omega))
  have hh_mem : ∀ i, h i ∈ (A i)ᶜ := fun i ↦ Finset.min'_mem _ _
  have hh_inj : Function.Injective h := by
    intro i₁ i₂ heq
    by_contra hne
    exact Finset.disjoint_left.mp (hA_disj hne) (hh_mem i₁) (heq ▸ hh_mem i₂)
  have hA_eq : ∀ i : Fin N, A i = (Finset.univ : Finset (Fin n)).erase (h i) := by
    intro i
    have hsing : (A i)ᶜ = {h i} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨hh_mem i, fun y hy ↦ by
        have hle : ({h i, y} : Finset (Fin n)).card ≤ 1 := by
          have hsub : ({h i, y} : Finset (Fin n)) ⊆ (A i)ᶜ := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hh_mem i
            · exact hy
          exact (Finset.card_le_card hsub).trans (hAc_card i).le
        by_contra hne
        rw [Finset.card_pair (Ne.symm hne)] at hle; omega⟩)
    ext c
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    have hiff : c ∈ (A i)ᶜ ↔ c = h i := by rw [hsing, Finset.mem_singleton]
    rw [Finset.mem_compl] at hiff
    tauto
  have huniv_card : (Finset.univ : Finset (Fin n)).card = n - 1 + 1 := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  let v : Fin n → ℂ := fun c ↦
    minorPermanent M₀ (n - 1) le_rfl ((Finset.univ : Finset (Fin n)).erase c)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, Fintype.card_fin])
  have hdot : ∀ x : Fin n → ℂ,
      ∑ c : Fin n, x c * v c =
        minorPermanent (appendRow M₀ x) (n - 1 + 1) le_rfl Finset.univ huniv_card := by
    intro x
    rw [minorPermanent_cofactor le_rfl (appendRow M₀ x) Finset.univ huniv_card]
    rw [← Finset.sum_attach (Finset.univ : Finset (Fin n))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hrow : appendRow M₀ x ⟨n - 1, Nat.lt_succ_self (n - 1)⟩ y.val = x y.val :=
      appendRow_last M₀ x y.val
    have hmp : minorPermanent (appendRow M₀ x) (n - 1) (Nat.le_succ (n - 1))
        ((Finset.univ : Finset (Fin n)).erase y.val)
        (by rw [Finset.card_erase_of_mem y.property, huniv_card]; simp) =
        v y.val := by
      simpa only [prefixMatrix_appendRow, v] using
        (minorPermanent_prefixMatrix (hk := le_rfl) (hk' := Nat.le_succ (n - 1))
          (appendRow M₀ x) ((Finset.univ : Finset (Fin n)).erase y.val) _).symm
    rw [hrow, hmp]
  have hv_card : N ≤ (Finset.univ.filter fun c : Fin n ↦ lam' ≤ ‖v c‖).card := by
    have hle := Finset.card_le_card_of_injOn h (s := (Finset.univ : Finset (Fin N)))
      (t := Finset.univ.filter fun c : Fin n ↦ lam' ≤ ‖v c‖)
      (fun i _ ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcongr : minorPermanent M₀ (n - 1) le_rfl (A i) (hA_card i) = v (h i) :=
          minorPermanent_congr M₀ (n - 1) le_rfl (hA_eq i) (hA_card i) _
        rw [← hcongr]
        exact hA_heavy i)
      (fun _ _ _ _ heq ↦ hh_inj heq)
    simpa only [Finset.card_univ, Fintype.card_fin] using hle
  have hlo := gaussian_littlewood_offord hN hlam' v hv_card (r := 1) zero_lt_one
  simp only [one_pow, one_mul] at hlo
  let Good : Set (Fin n → ℂ) :=
    {x | lam' ≤ ‖minorPermanent (appendRow M₀ x) (n - 1 + 1) le_rfl Finset.univ huniv_card‖}
  have hGood_meas : MeasurableSet Good :=
    measurableSet_le measurable_const
      (continuous_norm.measurable.comp
        ((measurable_minorPermanent (n - 1 + 1) le_rfl Finset.univ huniv_card).comp
          (measurable_appendRow.comp (measurable_const.prodMk measurable_id))))
  have hcompl_sub : Goodᶜ ⊆ {x : Fin n → ℂ | ‖∑ c : Fin n, x c * v c‖ ≤ lam'} := by
    intro x hx
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
    rw [Set.mem_ofPred_eq, hdot x]
    exact hx.le
  have hGood_ge : 1 - 1 / (N : ℝ) ≤ (rowVector n).real Good := by
    have hcompl_le : (rowVector n).real Goodᶜ ≤ 1 / (N : ℝ) :=
      (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans hlo
    rw [measureReal_compl hGood_meas, probReal_univ] at hcompl_le
    linarith
  refine hGood_ge.trans (measureReal_mono (fun x hx ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_eventEPrefix_iff] at hx ⊢
  have hcast_eq : n - 1 + 1 = n := by omega
  have hperm_eq : minorPermanent
      (Matrix.of fun i c ↦ appendRow M₀ x ⟨i.val, by omega⟩ c) n le_rfl Finset.univ
      (by simp) =
      minorPermanent (appendRow M₀ x) (n - 1 + 1) le_rfl Finset.univ huniv_card := by
    have hgen : ∀ (a b : ℕ) (hab : a = b) (M₁ : Matrix (Fin a) (Fin n) ℂ)
        (S : Finset (Fin n)) (ha : S.card = a),
        minorPermanent (Matrix.of fun (i : Fin b) c ↦ M₁ ⟨i.val, hab ▸ i.isLt⟩ c) b le_rfl S
          (hab ▸ ha) = minorPermanent M₁ a le_rfl S ha := by
      rintro a _ rfl M₁ S ha; rfl
    exact hgen (n - 1 + 1) n hcast_eq (appendRow M₀ x) Finset.univ huniv_card
  have hcnt_pos : 1 ≤ heavyMinorCount
      (Matrix.of fun i c ↦ appendRow M₀ x ⟨i.val, by omega⟩ c) n le_rfl lam' := by
    rw [heavyMinorCount_eq]
    refine Finset.card_pos.mpr ⟨⟨Finset.univ, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, by simp⟩⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_attach, true_and]
    rw [hperm_eq]
    exact hx
  exact_mod_cast hcnt_pos

/-- Chaining `t ≤ L - 1` steps of `endgame_iteration_row` while preserving `E_{k, 1, λ}`
(`k ≤ n - L`). -/
private theorem endgame_iter_chain {n k L N₀ : ℕ} (hn1024 : 1024 ≤ n) (hk1 : 1 ≤ k) (hL2 : 2 ≤ L)
    (hkL : k + L ≤ n) {lam : ℝ} (hlam : 0 < lam)
    (herr : 6 / (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) +
      2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) +
      (n : ℝ) * Real.exp (-(n : ℝ) ^ 2) ≤ (n : ℝ) ^ (-cEndgameIter))
    (h1sub : 0 ≤ 1 - (n : ℝ) ^ (-cEndgameIter))
    (hN_lb : ∀ t < L - 1, (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (div12Iter N₀ t : ℝ))
    (t : ℕ) (ht : t ≤ L - 1) :
    (1 - (n : ℝ) ^ (-cEndgameIter)) ^ t *
        (ginibreComplex n n).real (eventE n k (by omega) 1 lam ∩ eventF n L N₀ lam) ≤
      (ginibreComplex n n).real
        (eventE n k (by omega) 1 lam ∩
          eventF n (L - t) (div12Iter N₀ t) (lam / ((n : ℝ) ^ 2) ^ t)) := by
  induction t with
  | zero => simp [div12Iter]
  | succ t ih =>
    have ht_lt : t < L - 1 := by omega
    have hih := ih ht_lt.le
    let j : ℕ := L - t
    have hj1 : 1 < j := by omega
    have hjn : j < n := by omega
    have hkj : k ≤ n - j := by omega
    have hkr : n - j + 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlam_t : 0 < lam / ((n : ℝ) ^ 2) ^ t := by positivity
    let A : Set (Matrix (Fin (n - j)) (Fin n) ℂ) :=
      (prefixMatrix k hkj ⁻¹' eventEPrefix n k 1 lam) ∩
        eventFPrefix n j (div12Iter N₀ t) (lam / ((n : ℝ) ^ 2) ^ t)
    have hA_meas : MeasurableSet A :=
      ((measurableSet_eventEPrefix n k 1 lam).preimage (measurable_prefixMatrix k hkj)).inter
        (measurableSet_eventFPrefix n j (div12Iter N₀ t) _)
    let castMat : Matrix (Fin (n - j + 1)) (Fin n) ℂ → Matrix (Fin (n - (j - 1))) (Fin n) ℂ :=
      fun M₁ ↦ Matrix.of fun i c ↦ M₁ ⟨i.val, by omega⟩ c
    have hcast_meas : Measurable castMat :=
      (continuous_matrix fun i c ↦
        (continuous_apply c).comp
          (continuous_apply (⟨i.val, by omega⟩ : Fin (n - j + 1)))).measurable
    let B : Set (Matrix (Fin (n - j + 1)) (Fin n) ℂ) :=
      castMat ⁻¹' eventFPrefix n (j - 1) (div12Iter N₀ t / 12)
        ((lam / ((n : ℝ) ^ 2) ^ t) / (n : ℝ) ^ 2)
    have hB_meas : MeasurableSet B := (measurableSet_eventFPrefix _ _ _ _).preimage hcast_meas
    have hstep := measureReal_inter_ge_of_row_bound (n := n) (k := n - j) hkr hA_meas hB_meas h1sub
      fun M₀ hM₀ ↦ by
        exact (by linarith : 1 - (n : ℝ) ^ (-cEndgameIter) ≤
          1 - (6 / (Nat.floor ((n : ℝ) ^ ((1 : ℝ) / 10)) : ℝ) +
            2 * Real.exp (-((n : ℝ) ^ ((3 : ℝ) / 10)) / 18000000) +
            (n : ℝ) * Real.exp (-(n : ℝ) ^ 2))).trans
          (endgame_iteration_row hn1024 hj1 hjn (hN_lb t ht_lt) hlam_t hM₀.2)
    have hpreA : prefixMatrix (n - j) (Nat.le_of_succ_le hkr) ⁻¹' A =
        eventE n k (by omega) 1 lam ∩
          eventF n j (div12Iter N₀ t) (lam / ((n : ℝ) ^ 2) ^ t) := by
      ext M
      simp only [A, Set.mem_preimage, Set.mem_inter_iff, prefixMatrix_prefixMatrix,
        eventE_eq_preimage_prefix, eventF_eq_preimage_prefix]
    have hpreB : prefixMatrix (n - j + 1) hkr ⁻¹' B =
        eventF n (L - (t + 1)) (div12Iter N₀ (t + 1)) (lam / ((n : ℝ) ^ 2) ^ (t + 1)) := by
      have hj_sub : j - 1 = L - (t + 1) := by dsimp only [j]; omega
      have hlam_eq : (lam / ((n : ℝ) ^ 2) ^ t) / (n : ℝ) ^ 2 = lam / ((n : ℝ) ^ 2) ^ (t + 1) := by
        rw [div_div, ← pow_succ]
      ext M
      simp only [B, Set.mem_preimage]
      rw [eventF_eq_preimage_prefix]
      have hmat : castMat (prefixMatrix (n - j + 1) hkr M) =
          prefixMatrix (n - (j - 1)) (Nat.sub_le n (j - 1)) M := by
        ext i c; simp [castMat, prefixMatrix_apply]
      rw [hmat, hj_sub, hlam_eq]
      rfl
    rw [hpreA, hpreB] at hstep
    have hsub_inter :
        (eventE n k (by omega) 1 lam ∩
          eventF n j (div12Iter N₀ t) (lam / ((n : ℝ) ^ 2) ^ t)) ∩
        eventF n (L - (t + 1)) (div12Iter N₀ (t + 1)) (lam / ((n : ℝ) ^ 2) ^ (t + 1)) ⊆
        eventE n k (by omega) 1 lam ∩
          eventF n (L - (t + 1)) (div12Iter N₀ (t + 1)) (lam / ((n : ℝ) ^ 2) ^ (t + 1)) :=
      fun M hM ↦ ⟨hM.1.1, hM.2⟩
    have hstep' := hstep.trans (measureReal_mono hsub_inter (measure_ne_top _ _))
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left hih h1sub).trans hstep'

/-- Joint-event form of Proposition `endgame` (`main.tex:832-839`):
for every `ε ∈ (0, 1)`, there exists `N₀` such that for all `n ≥ N₀`, all `1 ≤ k ≤ (1 - ε) n`,
and all `λ > 0`,
`(1 - n^{-cEndgame}) Pr(E_{k, 1, λ}) ≤ Pr(E_{k, 1, λ} ∩ E_{n, 1, n^{-log n} λ})`. -/
theorem prop_endgame_inter {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ k : ℕ, 1 ≤ k → (hk : k ≤ n) → (k : ℝ) ≤ (1 - ε) * (n : ℝ) →
        ∀ lam : ℝ, 0 < lam →
          (1 - (n : ℝ) ^ (-cEndgame)) * (ginibreComplex n n).real (eventE n k hk 1 lam) ≤
            (ginibreComplex n n).real
              (eventE n k hk 1 lam ∩
                eventE n n le_rfl 1 ((n : ℝ) ^ (-Real.log (n : ℝ)) * lam)) := by
  obtain ⟨Niter, hNiter_1024, hNiter⟩ := exists_endgame_iter_threshold
  -- Gather asymptotic thresholds for `n`.
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_o_pow10 :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10))
        Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hlog_o_pow40 :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 40))
        Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hlog_o_id :
      Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, Real.rpow_one] using
      (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
  have hpow37_top : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((37 : ℝ) / 100))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 37 / 100)).comp tendsto_natCast_atTop_atTop
  have hpowBase_top : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (cEndgameBase / 200))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (div_pos cEndgameBase_pos (by norm_num))).comp tendsto_natCast_atTop_atTop
  have hpow19_top : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((19 : ℝ) / 40))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 40)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hlog_top.eventually_ge_atTop 200)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hlog_o_pow10.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (hlog_o_pow40.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.mp
    (hlog_o_id.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < min (ε / 2) (1 / 2))))
  obtain ⟨N₅, hN₅⟩ := Filter.eventually_atTop.mp (hpow37_top.eventually_ge_atTop (3 / ε))
  obtain ⟨N₆, hN₆⟩ := Filter.eventually_atTop.mp
    (hpowBase_top.eventually_ge_atTop (6 * CEndgameBase * Real.exp cEndgameBase))
  obtain ⟨N₇, hN₇⟩ := Filter.eventually_atTop.mp (hpow19_top.eventually_ge_atTop 3)
  let N₀ : ℕ := max Niter (max N₁ (max N₂ (max N₃ (max N₄ (max N₅ (max N₆ N₇))))))
  refine ⟨N₀, fun n hn k hk1 hk hk_eps lam hlam ↦ ?_⟩
  have hn_iter : Niter ≤ n := le_trans (le_max_left _ _) hn
  have hn1024 : 1024 ≤ n := le_trans hNiter_1024 hn_iter
  have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N₂ ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn3 : N₃ ≤ n :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn4 : N₄ ≤ n :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hn
  have hn5 : N₅ ≤ n :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hn
  have hn6 : N₆ ≤ n :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))) hn
  have hn7 : N₇ ≤ n :=
    le_trans (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_ge200 : 200 ≤ Real.log (n : ℝ) := hN₁ n hn1
  let L : ℕ := endgameL n
  have hL_eq : L = Nat.floor (Real.log (n : ℝ) / 100) := endgameL_eq n
  have hL2 : 2 ≤ L := by
    rw [hL_eq]; exact Nat.le_floor (by linarith)
  have hL_le : (L : ℝ) ≤ Real.log (n : ℝ) / 100 := by
    rw [hL_eq]; exact Nat.floor_le (by linarith)
  have hL_lb : Real.log (n : ℝ) / 100 - 1 < (L : ℝ) := by
    rw [hL_eq]; have := Nat.lt_floor_add_one (Real.log (n : ℝ) / 100); linarith
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hlog_div_n : Real.log (n : ℝ) / (n : ℝ) < min (ε / 2) (1 / 2) := hN₄ n hn4
  have h2L_le_epsn : 2 * (L : ℝ) ≤ ε * (n : ℝ) := by
    have hlt : Real.log (n : ℝ) / (n : ℝ) < ε / 2 := lt_of_lt_of_le hlog_div_n (min_le_left _ _)
    have hlog_lt : Real.log (n : ℝ) < (ε / 2) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlt
    linarith
  have hk2L : k + 2 * L ≤ n := by
    have : (k : ℝ) + 2 * (L : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hkL : k + L ≤ n := by omega
  -- Step 1: Corollary 6.2 (`many_complement_disjoint_heavy_minors_inter`).
  let Ninit : ℕ := Nat.floor (ε * (n : ℝ) / (10 * (L : ℝ)))
  have hNinit_le : Ninit ≤ ((n - k) / (2 * L)) / 2 := by
    have hnk_ge : ε * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk]; linarith
    have hdiv1 : ((n - k : ℕ) : ℝ) / (2 * (L : ℝ)) - 1 < (((n - k) / (2 * L) : ℕ) : ℝ) := by
      have h1 : n - k < 2 * L * ((n - k) / (2 * L)) + 2 * L := by
        have := Nat.div_add_mod (n - k) (2 * L)
        have := Nat.mod_lt (n - k) (by omega : 0 < 2 * L)
        omega
      have h1r : ((n - k : ℕ) : ℝ) < 2 * (L : ℝ) * (((n - k) / (2 * L) : ℕ) : ℝ) + 2 * (L : ℝ) := by
        exact_mod_cast h1
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
      linarith
    have hdiv2 : (((n - k) / (2 * L) : ℕ) : ℝ) / 2 - 1 < ((((n - k) / (2 * L)) / 2 : ℕ) : ℝ) := by
      have h2 : (n - k) / (2 * L) < 2 * (((n - k) / (2 * L)) / 2) + 2 := by
        have := Nat.div_add_mod ((n - k) / (2 * L)) 2
        have := Nat.mod_lt ((n - k) / (2 * L)) (by norm_num : 0 < 2)
        omega
      have h2r : (((n - k) / (2 * L) : ℕ) : ℝ) <
          2 * ((((n - k) / (2 * L)) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast h2
      linarith
    have hbig : 10 ≤ ε * (n : ℝ) / (L : ℝ) := by
      have hlt : Real.log (n : ℝ) / (n : ℝ) < ε / 2 := lt_of_lt_of_le hlog_div_n (min_le_left _ _)
      have hlog_lt : Real.log (n : ℝ) < (ε / 2) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hlt
      rw [le_div_iff₀ hL_pos]
      linarith
    have hge_real : ε * (n : ℝ) / (10 * (L : ℝ)) ≤ ((((n - k) / (2 * L)) / 2 : ℕ) : ℝ) := by
      have hq1 : ε * (n : ℝ) / (2 * (L : ℝ)) ≤ ((n - k : ℕ) : ℝ) / (2 * (L : ℝ)) :=
        div_le_div_of_nonneg_right hnk_ge (by positivity)
      have hq2 : ε * (n : ℝ) / (4 * (L : ℝ)) - 3 / 2 < ((((n - k) / (2 * L)) / 2 : ℕ) : ℝ) := by
        have : ε * (n : ℝ) / (4 * (L : ℝ)) = (ε * (n : ℝ) / (2 * (L : ℝ))) / 2 := by ring
        linarith
      have hgap : (3 : ℝ) / 2 ≤ ε * (n : ℝ) / (4 * (L : ℝ)) - ε * (n : ℝ) / (10 * (L : ℝ)) := by
        have : ε * (n : ℝ) / (4 * (L : ℝ)) - ε * (n : ℝ) / (10 * (L : ℝ)) =
            (3 / 20) * (ε * (n : ℝ) / (L : ℝ)) := by ring
        linarith
      linarith
    exact Nat.floor_le_of_le hge_real
  have hstep1 := many_complement_disjoint_heavy_minors_inter (n := n) (k := k) (L := L)
    (by omega) hk2L (ε := ε) (lam := lam) hNinit_le
  -- Step 2: Check `div12Iter Ninit t ≥ n^{1/2}` for all `t ≤ L - 1`.
  have hN_lb_all : ∀ t ≤ L - 1, (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (div12Iter Ninit t : ℝ) := by
    intro t ht
    have hlog12_lt3 : Real.log 12 < 3 := by
      have hexp1 : (2.7 : ℝ) < Real.exp 1 := by
        have := Real.exp_one_gt_d9; linarith
      have h12_lt : (12 : ℝ) < Real.exp 3 := by
        have he3 : Real.exp 3 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he3]
        nlinarith [sq_nonneg (Real.exp 1 - 2.7)]
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h12_lt
    have h12pow_le : (12 : ℝ) ^ t ≤ (n : ℝ) ^ ((3 : ℝ) / 100) := by
      have ht_le : (t : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : t ≤ L)
      have h12_pos : (0 : ℝ) < 12 := by norm_num
      calc (12 : ℝ) ^ t = Real.exp ((t : ℝ) * Real.log 12) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos h12_pos, mul_comm]
        _ ≤ Real.exp (((3 : ℝ) / 100) * Real.log (n : ℝ)) := by
            refine Real.exp_le_exp.mpr ?_
            have hlog12_pos : 0 < Real.log 12 := Real.log_pos (by norm_num)
            have h1 : (t : ℝ) * Real.log 12 ≤ (L : ℝ) * Real.log 12 :=
              mul_le_mul_of_nonneg_right ht_le hlog12_pos.le
            have h2 : (L : ℝ) * Real.log 12 ≤ (Real.log (n : ℝ) / 100) * 3 :=
              mul_le_mul hL_le hlog12_lt3.le hlog12_pos.le (by linarith)
            linarith
        _ = (n : ℝ) ^ ((3 : ℝ) / 100) := by rw [Real.rpow_def_of_pos hn_pos, mul_comm]
    have h10L_le : 10 * (L : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 10) := by
      have hlt : Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) < 1 := hN₂ n hn2
      have hlt' : Real.log (n : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 10) := by
        simpa only [one_mul] using (div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hlt
      linarith
    have hNinit_lb : ε * (n : ℝ) ^ ((9 : ℝ) / 10) - 1 ≤ (Ninit : ℝ) := by
      have hfl : ε * (n : ℝ) / (10 * (L : ℝ)) - 1 < (Ninit : ℝ) := by
        have := Nat.lt_floor_add_one (ε * (n : ℝ) / (10 * (L : ℝ))); linarith
      have hdiv_ge : ε * (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) ≤ ε * (n : ℝ) / (10 * (L : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h10L_le
      have hpow9 : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) = (n : ℝ) ^ ((9 : ℝ) / 10) := by
        rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]
        norm_num
      have : ε * (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 10) = ε * (n : ℝ) ^ ((9 : ℝ) / 10) := by
        rw [mul_div_assoc, hpow9]
      linarith
    have hpow87 : (n : ℝ) ^ ((9 : ℝ) / 10) / (n : ℝ) ^ ((3 : ℝ) / 100) =
        (n : ℝ) ^ ((87 : ℝ) / 100) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hn_pos _).ne', ← Real.rpow_add hn_pos]; norm_num
    have hpow37 : (n : ℝ) ^ ((87 : ℝ) / 100) =
        (n : ℝ) ^ ((37 : ℝ) / 100) * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h37_ge : 3 ≤ ε * (n : ℝ) ^ ((37 : ℝ) / 100) := by
      have := mul_le_mul_of_nonneg_left (hN₅ n hn5) hε0.le
      rwa [mul_div_cancel₀ _ hε0.ne'] at this
    have h12_ge1 : (1 : ℝ) ≤ (12 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    have h3pow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 100) := Real.one_le_rpow hn_ge1 (by norm_num)
    have h5pow_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hn_ge1 (by norm_num)
    have hdiv_step :
        (ε * (n : ℝ) ^ ((9 : ℝ) / 10) - 1) / (12 : ℝ) ^ t ≥
          ε * (n : ℝ) ^ ((87 : ℝ) / 100) - 1 := by
      rw [sub_div]
      have h1 : ε * (n : ℝ) ^ ((87 : ℝ) / 100) ≤ ε * (n : ℝ) ^ ((9 : ℝ) / 10) / (12 : ℝ) ^ t := by
        rw [← hpow87, ← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h12pow_le
      have h2 : (1 : ℝ) / (12 : ℝ) ^ t ≤ 1 := div_le_one_of_le₀ h12_ge1 (by positivity)
      linarith
    have hge_N : (ε * (n : ℝ) ^ ((9 : ℝ) / 10) - 1) / (12 : ℝ) ^ t ≤
        (Ninit : ℝ) / (12 : ℝ) ^ t :=
      div_le_div_of_nonneg_right hNinit_lb (by positivity)
    have hge_fin := div12Iter_ge Ninit t
    have h3n : 3 * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ ε * (n : ℝ) ^ ((87 : ℝ) / 100) := by
      rw [hpow37, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h37_ge (by positivity)
    linarith
  -- Step 3: Chain `L - 1` iterations of Lemma `iteration`.
  have h1sub_iter : 0 ≤ 1 - (n : ℝ) ^ (-cEndgameIter) := by
    have : (n : ℝ) ^ (-cEndgameIter) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (neg_nonpos.mpr cEndgameIter_pos.le)
    linarith
  have hchain := endgame_iter_chain hn1024 hk1 hL2 hkL hlam (hNiter n hn_iter) h1sub_iter
    (fun t ht ↦ hN_lb_all t ht.le) (L - 1) le_rfl
  have hLsub : L - (L - 1) = 1 := by omega
  rw [hLsub] at hchain
  -- Step 4: Final row step `F_{1, N_{L-1}, λ_{L-1}} → E_{n, 1, λ_{L-1}}`.
  let Nfin : ℕ := div12Iter Ninit (L - 1)
  let lamFin : ℝ := lam / ((n : ℝ) ^ 2) ^ (L - 1)
  have hNfin_lb : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (Nfin : ℝ) := hN_lb_all (L - 1) le_rfl
  have hNfin_pos : 1 ≤ Nfin := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow hn_ge1 (by norm_num)
    exact_mod_cast this.trans hNfin_lb
  have hlamFin_pos : 0 < lamFin := by positivity
  have h1sub_fin : 0 ≤ 1 - 1 / (Nfin : ℝ) := by
    have : (1 : ℝ) ≤ (Nfin : ℝ) := by exact_mod_cast hNfin_pos
    have : 1 / (Nfin : ℝ) ≤ 1 := div_le_one_of_le₀ this (by positivity)
    linarith
  have hfinal_step :
      (1 - 1 / (Nfin : ℝ)) *
          (ginibreComplex n n).real (eventE n k hk 1 lam ∩ eventF n 1 Nfin lamFin) ≤
        (ginibreComplex n n).real (eventE n k hk 1 lam ∩ eventE n n le_rfl 1 lamFin) := by
    have hk_n1 : k ≤ n - 1 := by omega
    have hkr : n - 1 + 1 ≤ n := by omega
    let A : Set (Matrix (Fin (n - 1)) (Fin n) ℂ) :=
      (prefixMatrix k hk_n1 ⁻¹' eventEPrefix n k 1 lam) ∩ eventFPrefix n 1 Nfin lamFin
    have hA_meas : MeasurableSet A :=
      ((measurableSet_eventEPrefix n k 1 lam).preimage (measurable_prefixMatrix k hk_n1)).inter
        (measurableSet_eventFPrefix n 1 Nfin lamFin)
    let castMat : Matrix (Fin (n - 1 + 1)) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ :=
      fun M₁ ↦ Matrix.of fun i c ↦ M₁ ⟨i.val, by omega⟩ c
    have hcast_meas : Measurable castMat :=
      (continuous_matrix fun i c ↦
        (continuous_apply c).comp
          (continuous_apply (⟨i.val, by omega⟩ : Fin (n - 1 + 1)))).measurable
    let B : Set (Matrix (Fin (n - 1 + 1)) (Fin n) ℂ) := castMat ⁻¹' eventEPrefix n n 1 lamFin
    have hB_meas : MeasurableSet B := (measurableSet_eventEPrefix n n 1 lamFin).preimage hcast_meas
    have hbd := measureReal_inter_ge_of_row_bound (n := n) (k := n - 1) hkr hA_meas hB_meas
      h1sub_fin fun M₀ hM₀ ↦ endgame_final_step_row (by omega) hNfin_pos hlamFin_pos hM₀.2
    have hpreA : prefixMatrix (n - 1) (Nat.le_of_succ_le hkr) ⁻¹' A =
        eventE n k hk 1 lam ∩ eventF n 1 Nfin lamFin := by
      ext M
      simp only [A, Set.mem_preimage, Set.mem_inter_iff, prefixMatrix_prefixMatrix,
        eventE_eq_preimage_prefix, eventF_eq_preimage_prefix]
    have hpreB : prefixMatrix (n - 1 + 1) hkr ⁻¹' B = eventE n n le_rfl 1 lamFin := by
      ext M
      simp only [B, Set.mem_preimage]
      rw [eventE_eq_preimage_prefix]
      have hmat : castMat (prefixMatrix (n - 1 + 1) hkr M) = prefixMatrix n le_rfl M := by
        ext i c; simp [castMat, prefixMatrix_apply]
      rw [hmat]
      rfl
    rw [hpreA, hpreB] at hbd
    exact hbd.trans (measureReal_mono (fun M hM ↦ ⟨hM.1.1, hM.2⟩) (measure_ne_top _ _))
  -- Step 5: Monotonicity `n^{-log n} λ ≤ lamFin`.
  have hlam_mono : (n : ℝ) ^ (-Real.log (n : ℝ)) * lam ≤ lamFin := by
    have hexp_le : ((n : ℝ) ^ 2) ^ (L - 1) ≤ (n : ℝ) ^ Real.log (n : ℝ) := by
      have h1 : ((n : ℝ) ^ 2) ^ (L - 1) = (n : ℝ) ^ ((2 * (L - 1) : ℕ) : ℝ) := by
        rw [← pow_mul, Real.rpow_natCast]
      rw [h1]
      refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
      have : ((2 * (L - 1) : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
        have : 2 * (L - 1) ≤ 2 * L := by omega
        exact_mod_cast this
      linarith
    dsimp only [lamFin]
    rw [Real.rpow_neg hn_pos.le, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hlam.le (by positivity) hexp_le
  have hE_mono : eventE n n le_rfl 1 lamFin ⊆
      eventE n n le_rfl 1 ((n : ℝ) ^ (-Real.log (n : ℝ)) * lam) := by
    intro M hM
    rw [mem_eventE_iff] at hM ⊢
    have hcard : heavyMinorCount M n le_rfl lamFin ≤
        heavyMinorCount M n le_rfl ((n : ℝ) ^ (-Real.log (n : ℝ)) * lam) := by
      rw [heavyMinorCount_eq, heavyMinorCount_eq]
      refine Finset.card_le_card fun A hA ↦ ?_
      simp only [Finset.mem_filter] at hA ⊢
      exact ⟨hA.1, hlam_mono.trans hA.2⟩
    exact hM.trans (by exact_mod_cast hcard)
  -- Step 6: Bound each of the 3 failure probabilities by `(1 / 3) * n^{-cEndgame}`.
  have hc1 : cEndgame ≤ cEndgameBase / 200 := min_le_left _ _
  have hc2 : cEndgame ≤ 1 / 40 := min_le_right _ _
  have herr1 : 2 * CEndgameBase * Real.exp (-cEndgameBase * (L : ℝ)) ≤
      (1 / 3) * (n : ℝ) ^ (-cEndgame) := by
    have hexp_L : Real.exp (-cEndgameBase * (L : ℝ)) ≤
        Real.exp cEndgameBase * (n : ℝ) ^ (-(cEndgameBase / 100)) := by
      have hrhs : Real.exp cEndgameBase * (n : ℝ) ^ (-(cEndgameBase / 100)) =
          Real.exp (cEndgameBase - (cEndgameBase / 100) * Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_add]; congr 1; ring
      rw [hrhs]
      refine Real.exp_le_exp.mpr ?_
      have hmul_L : cEndgameBase * (Real.log (n : ℝ) / 100 - 1) ≤ cEndgameBase * (L : ℝ) :=
        mul_le_mul_of_nonneg_left hL_lb.le cEndgameBase_pos.le
      linarith
    have hpow_le : (n : ℝ) ^ (-(cEndgameBase / 200)) ≤ (n : ℝ) ^ (-cEndgame) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hmul : (n : ℝ) ^ (-(cEndgameBase / 100)) =
        ((n : ℝ) ^ (cEndgameBase / 200))⁻¹ * (n : ℝ) ^ (-(cEndgameBase / 200)) := by
      rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
    have h6 := hN₆ n hn6
    have hpos_b : 0 < (n : ℝ) ^ (cEndgameBase / 200) := Real.rpow_pos_of_pos hn_pos _
    have hcoef : 2 * CEndgameBase * Real.exp cEndgameBase *
        ((n : ℝ) ^ (cEndgameBase / 200))⁻¹ ≤ 1 / 3 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hpos_b]; linarith
    calc 2 * CEndgameBase * Real.exp (-cEndgameBase * (L : ℝ))
        ≤ 2 * CEndgameBase * (Real.exp cEndgameBase * (n : ℝ) ^ (-(cEndgameBase / 100))) :=
          mul_le_mul_of_nonneg_left hexp_L (mul_nonneg (by norm_num) CEndgameBase_pos.le)
      _ = (2 * CEndgameBase * Real.exp cEndgameBase * ((n : ℝ) ^ (cEndgameBase / 200))⁻¹) *
            (n : ℝ) ^ (-(cEndgameBase / 200)) := by rw [hmul]; ring
      _ ≤ (1 / 3) * (n : ℝ) ^ (-(cEndgameBase / 200)) :=
          mul_le_mul_of_nonneg_right hcoef (Real.rpow_pos_of_pos hn_pos _).le
      _ ≤ (1 / 3) * (n : ℝ) ^ (-cEndgame) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  have herr2 : ((L - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-cEndgameIter) ≤
      (1 / 3) * (n : ℝ) ^ (-cEndgame) := by
    have hL1_le : ((L - 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) := by
      have : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
      linarith
    have hlog40 : Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 40) < 1 / 3 := hN₃ n hn3
    have hpow_split : (n : ℝ) ^ (-cEndgameIter) =
        ((n : ℝ) ^ ((1 : ℝ) / 40))⁻¹ * (n : ℝ) ^ (-(1 : ℝ) / 40) := by
      rw [cEndgameIter_eq, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; norm_num
    have hpow_le : (n : ℝ) ^ (-(1 : ℝ) / 40) ≤ (n : ℝ) ^ (-cEndgame) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    calc ((L - 1 : ℕ) : ℝ) * (n : ℝ) ^ (-cEndgameIter)
        ≤ Real.log (n : ℝ) * (n : ℝ) ^ (-cEndgameIter) :=
          mul_le_mul_of_nonneg_right hL1_le (Real.rpow_pos_of_pos hn_pos _).le
      _ = (Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 40)) * (n : ℝ) ^ (-(1 : ℝ) / 40) := by
          rw [hpow_split, div_eq_mul_inv]; ring
      _ ≤ (1 / 3) * (n : ℝ) ^ (-(1 : ℝ) / 40) :=
          mul_le_mul_of_nonneg_right hlog40.le (Real.rpow_pos_of_pos hn_pos _).le
      _ ≤ (1 / 3) * (n : ℝ) ^ (-cEndgame) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  have herr3 : 1 / (Nfin : ℝ) ≤ (1 / 3) * (n : ℝ) ^ (-cEndgame) := by
    have hpow_le : (n : ℝ) ^ (-(1 : ℝ) / 40) ≤ (n : ℝ) ^ (-cEndgame) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have h3 := hN₇ n hn7
    have hmul : (n : ℝ) ^ ((1 : ℝ) / 40) * (n : ℝ) ^ ((19 : ℝ) / 40) =
        (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have hge : 3 * (n : ℝ) ^ ((1 : ℝ) / 40) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← hmul, mul_comm]
      exact mul_le_mul_of_nonneg_left h3 (Real.rpow_pos_of_pos hn_pos _).le
    calc 1 / (Nfin : ℝ) ≤ 1 / (n : ℝ) ^ ((1 : ℝ) / 2) :=
          div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos hn_pos _) hNfin_lb
      _ ≤ 1 / (3 * (n : ℝ) ^ ((1 : ℝ) / 40)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hge
      _ = (1 / 3) * (n : ℝ) ^ (-(1 : ℝ) / 40) := by
          rw [neg_div, Real.rpow_neg hn_pos.le]; ring
      _ ≤ (1 / 3) * (n : ℝ) ^ (-cEndgame) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  -- Combine all three steps cleanly using Bernoulli's inequality.
  have h1_ge : 1 - (1 / 3) * (n : ℝ) ^ (-cEndgame) ≤
      1 - 2 * CEndgameBase * Real.exp (-cEndgameBase * (L : ℝ)) := by linarith
  have h2_ge : 1 - (1 / 3) * (n : ℝ) ^ (-cEndgame) ≤
      (1 - (n : ℝ) ^ (-cEndgameIter)) ^ (L - 1) := by
    have hbern := one_sub_mul_le_pow
      (Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (neg_nonpos.mpr cEndgameIter_pos.le)) (L - 1)
    linarith
  have h3_ge : 1 - (1 / 3) * (n : ℝ) ^ (-cEndgame) ≤ 1 - 1 / (Nfin : ℝ) := by linarith
  have hprod_ge : 1 - (n : ℝ) ^ (-cEndgame) ≤
      (1 - 1 / (Nfin : ℝ)) *
        ((1 - (n : ℝ) ^ (-cEndgameIter)) ^ (L - 1) *
          (1 - 2 * CEndgameBase * Real.exp (-cEndgameBase * (L : ℝ)))) := by
    set u : ℝ := (n : ℝ) ^ (-cEndgame)
    have hu_nn : 0 ≤ u := (Real.rpow_pos_of_pos hn_pos _).le
    have hu_le1 : u ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 (neg_nonpos.mpr cEndgame_pos.le)
    have h13 : 0 ≤ 1 - (1 / 3) * u := by linarith
    have hp1 : (1 - (1 / 3) * u) * (1 - (1 / 3) * u) ≤
        (1 - (n : ℝ) ^ (-cEndgameIter)) ^ (L - 1) *
          (1 - 2 * CEndgameBase * Real.exp (-cEndgameBase * (L : ℝ))) :=
      mul_le_mul h2_ge h1_ge h13 (pow_nonneg h1sub_iter _)
    have hp2 : (1 - (1 / 3) * u) * ((1 - (1 / 3) * u) * (1 - (1 / 3) * u)) ≤
        (1 - 1 / (Nfin : ℝ)) *
          ((1 - (n : ℝ) ^ (-cEndgameIter)) ^ (L - 1) *
            (1 - 2 * CEndgameBase * Real.exp (-cEndgameBase * (L : ℝ)))) :=
      mul_le_mul h3_ge hp1 (mul_nonneg h13 h13) h1sub_fin
    have hcube : 1 - u ≤ (1 - (1 / 3) * u) * ((1 - (1 / 3) * u) * (1 - (1 / 3) * u)) := by
      have hdiff : (1 - (1 / 3) * u) * ((1 - (1 / 3) * u) * (1 - (1 / 3) * u)) - (1 - u) =
          (1 / 3) * u ^ 2 * (1 - (1 / 9) * u) := by ring
      have hpos_diff : 0 ≤ (1 / 3) * u ^ 2 * (1 - (1 / 9) * u) :=
        mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg u)) (by linarith)
      linarith
    exact hcube.trans hp2
  calc (1 - (n : ℝ) ^ (-cEndgame)) * (ginibreComplex n n).real (eventE n k hk 1 lam)
      ≤ ((1 - 1 / (Nfin : ℝ)) *
          ((1 - (n : ℝ) ^ (-cEndgameIter)) ^ (L - 1) *
            (1 - 2 * CEndgameBase * Real.exp (-cEndgameBase * (L : ℝ))))) *
          (ginibreComplex n n).real (eventE n k hk 1 lam) :=
        mul_le_mul_of_nonneg_right hprod_ge measureReal_nonneg
    _ = (1 - 1 / (Nfin : ℝ)) *
          ((1 - (n : ℝ) ^ (-cEndgameIter)) ^ (L - 1) *
            ((1 - 2 * CEndgameBase * Real.exp (-cEndgameBase * (L : ℝ))) *
              (ginibreComplex n n).real (eventE n k hk 1 lam))) := by ring
    _ ≤ (1 - 1 / (Nfin : ℝ)) *
          ((1 - (n : ℝ) ^ (-cEndgameIter)) ^ (L - 1) *
            (ginibreComplex n n).real (eventE n k hk 1 lam ∩ eventF n L Ninit lam)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hstep1 (pow_nonneg h1sub_iter _)) h1sub_fin
    _ ≤ (1 - 1 / (Nfin : ℝ)) *
          (ginibreComplex n n).real (eventE n k hk 1 lam ∩ eventF n 1 Nfin lamFin) :=
        mul_le_mul_of_nonneg_left hchain h1sub_fin
    _ ≤ (ginibreComplex n n).real (eventE n k hk 1 lam ∩ eventE n n le_rfl 1 lamFin) := hfinal_step
    _ ≤ (ginibreComplex n n).real
          (eventE n k hk 1 lam ∩
            eventE n n le_rfl 1 ((n : ℝ) ^ (-Real.log (n : ℝ)) * lam)) :=
        measureReal_mono (Set.inter_subset_inter_right _ hE_mono) (measure_ne_top _ _)

/-- Proposition (`endgame`, `main.tex:832-839`): for every `0 < ε < 1`, there exists `N₀` such
that for all `n ≥ N₀`, all `1 ≤ k ≤ (1 - ε) n`, and all `λ > 0`,
`Pr(E_{n, 1, n^{-log n} λ} | E_{k, 1, λ}) ≥ 1 - n^{-cEndgame}`. -/
theorem prop_endgame {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∀ k : ℕ, 1 ≤ k → (hk : k ≤ n) → (k : ℝ) ≤ (1 - ε) * (n : ℝ) →
        ∀ lam : ℝ, 0 < lam →
          1 - (n : ℝ) ^ (-cEndgame) ≤
            ((ginibreComplex n n)[eventE n n le_rfl 1 ((n : ℝ) ^ (-Real.log (n : ℝ)) * lam) |
              eventE n k hk 1 lam]).toReal := by
  obtain ⟨N₀, hN₀⟩ := prop_endgame_inter hε0 hε1
  refine ⟨N₀, fun n hn k hk1 hk hk_eps lam hlam ↦ ?_⟩
  have hmain := hN₀ n hn k hk1 hk hk_eps lam hlam
  have hpos := measureReal_eventE_pos hk1 hk (N := 1) (lam := lam)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hk).ne')
  rw [cond_apply (measurableSet_eventE n k hk 1 lam), ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [measureReal_def] at hpos hmain
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  exact hmain

end Papers.arxiv_2607_22088
