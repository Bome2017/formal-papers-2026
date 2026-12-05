module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pete Rigas, "Multiplayer parallel
   repetition without dependency-breaking and anchoring variables: monotonic, concave
   amplification", arXiv:2605.08259 (v1), https://arxiv.org/abs/2605.08259. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_08259.Nonvacuity

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Formal Refutations of Section 2 Main Results in `arXiv:2605.08259v1`

Provides complete, `sorry`-free refutations under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of all six Main Results in Section 2 of `arXiv:2605.08259v1`
(`sn-article.tex`, `L1118–1957`), keeping every standing
hypothesis intact and instantiating genuine finite multiplayer games and quantum strategies:
- `Theorem 1` (`L1131–1136`): refuted both for zero-acceptance games
  (`not_main_theorem1_of_zero_game`), for positive non-degenerate games `0 < ω*(G) < 1`
  (`not_main_theorem1_of_positive_game`), and in reversed direction `≤`
  (`not_main_theorem1_reversed`).
- `Theorem 2` (`L1142`, `(2)` at `L312`): `main_theorem2_per_instance_trivial` proves the trivial
  per-instance `C` reading, while `not_main_theorem2_universal` refutes `(2)` for any uniform
  constant `C > 0`.
- `Corollary 1` (`L1149`, `(3)` at `L344`, `L1624`, `L1688`): `not_main_corollary1_range` shows
  the `log_2` argument is strictly negative; `not_main_corollary1_counterexample` refutes `(3)`
  for `explicitLogInv`, `explicitLogInvCorrected`, and `diagMultConcaveInv`.
- `Theorem 3` (`L1158`, `(6) < (4)` at `L374`): `not_main_theorem3` refutes `(6) < (4)` for both
  `ineqFourRhs` and `ineqFourRhsAdj`.
- `Corollary 2` (`L1164`, `(6) < (5)` at `L377`): `not_main_corollary2`.
- `Corollary 3` (`L1169`, `(1)` at `L203–214`): refuted both under `ParamConditions` alone
  (`not_main_corollary3`) and with `SingleCoordAmplification` added for unnormalized `ψ_i`
  (`not_main_corollary3_with_singleCoord_unbounded`).

## Main declarations

- `Papers.arxiv_2605_08259.not_main_theorem1_of_zero_game`,
  `Papers.arxiv_2605_08259.not_main_theorem1_of_positive_game`,
  `Papers.arxiv_2605_08259.not_main_theorem1_reversed`: refutations of `Theorem 1`.
- `Papers.arxiv_2605_08259.main_theorem2_per_instance_trivial`,
  `Papers.arxiv_2605_08259.not_main_theorem2_universal`: analysis and refutation of `Theorem 2`.
- `Papers.arxiv_2605_08259.not_main_corollary1_range`,
  `Papers.arxiv_2605_08259.not_main_corollary1_counterexample`: refutations of `Corollary 1`.
- `Papers.arxiv_2605_08259.not_main_theorem3`,
  `Papers.arxiv_2605_08259.not_main_corollary2`,
  `Papers.arxiv_2605_08259.not_main_corollary3`,
  `Papers.arxiv_2605_08259.not_main_corollary3_with_singleCoord_unbounded`: refutations of
  `Theorem 3`, `Corollary 2`, and `Corollary 3`.

## Source correspondence

Corresponds to `sn-article.tex`, Section 2.1 (`L1118–1170`) and
Section 2.2 (`L1184–1957`).

## Formalization Notes

Every Section 2 main result refuted here is logged with exact line references in
`README.md#formalization-notes` and
summarized in `README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_08259

open scoped BigOperators ENNReal
open ProbabilityTheory

section Helpers

private lemma strictMono_fin3_of_lt {f : Fin 3 → ℝ} (h01 : f 0 < f 1) (h12 : f 1 < f 2) :
    Function.Injective f := by
  intro a b hab
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    first | exact rfl | linarith

private lemma ne_of_fin3_sep {ε δ : Fin 3 → ℝ}
    (hε01 : ε 0 < ε 1) (hε12 : ε 1 < ε 2)
    (hδ01 : δ 0 < δ 1) (hδ12 : δ 1 < δ 2)
    (hsep : ε 2 < δ 0 ∨ δ 2 < ε 0) : ∀ j k, ε j ≠ δ k := by
  intro j k hjk
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hj with rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
    rcases hsep with h | h <;> linarith

private lemma paramConditions_fin3_mono {ε δ q : Fin 3 → ℝ}
    (hε0 : 0 < ε 0) (hε01 : ε 0 < ε 1) (hε12 : ε 1 < ε 2) (hε2 : ε 2 ≤ 1)
    (hδ0 : 0 < δ 0) (hδ01 : δ 0 < δ 1) (hδ12 : δ 1 < δ 2) (hδ2 : δ 2 ≤ 1)
    (hsep : ε 2 < δ 0 ∨ δ 2 < ε 0)
    (hq_pos : ∀ i, 0 < q i)
    (hq_lt : ∀ i, q i < 6 * (1 - ε 2) * (δ 0 * δ 1) ^ 3) :
    ParamConditions 3 3 ε δ q := by
  have hε_pos : ∀ k : Fin 3, 0 < ε k := fun k ↦ by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;> linarith
  have hε_le : ∀ k : Fin 3, ε k ≤ 1 := fun k ↦ by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;> linarith
  have hδ_pos : ∀ k : Fin 3, 0 < δ k := fun k ↦ by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;> linarith
  have hδ_le : ∀ k : Fin 3, δ k ≤ 1 := fun k ↦ by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl <;> linarith
  refine
    { N_pos := by norm_num
      n_pos := by norm_num
      N_le_n := by norm_num
      eps_pos := hε_pos
      eps_le_one := hε_le
      delta_pos := hδ_pos
      delta_le_one := hδ_le
      eps_inj := strictMono_fin3_of_lt hε01 hε12
      delta_inj := strictMono_fin3_of_lt hδ01 hδ12
      eps_ne_delta := ne_of_fin3_sep hε01 hε12 hδ01 hδ12 hsep
      q_pos := hq_pos
      q_lt := fun i ↦ ?_ }
  rw [qUpperBound_def]
  have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have hlog : 1 - ε 2 ≤ Real.log (ε i)⁻¹ := by
    have h1 := Real.one_sub_inv_le_log_of_pos (inv_pos.mpr (hε_pos i))
    rw [inv_inv] at h1
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl <;> linarith
  have hprod : δ 0 * δ 1 ≤ ∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1 := by
    rw [Fin.prod_univ_three]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_left (by decide), one_mul]
      nlinarith
    · rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide), mul_one]
      nlinarith
    · rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide), mul_one]
  have hD0 : 0 ≤ δ 0 * δ 1 := mul_nonneg hδ0.le (by linarith)
  have hL0 : 0 ≤ 1 - ε 2 := sub_nonneg.mpr hε2
  have hcub : (δ 0 * δ 1) ^ 3 ≤ (∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1) ^ 3 :=
    pow_le_pow_left₀ hD0 hprod 3
  have hmul1 : 6 * (1 - ε 2) * (δ 0 * δ 1) ^ 3 ≤ 6 * Real.log (ε i)⁻¹ * (δ 0 * δ 1) ^ 3 := by
    nlinarith [pow_nonneg hD0 3]
  have hmul2 : 6 * Real.log (ε i)⁻¹ * (δ 0 * δ 1) ^ 3 ≤
      6 * Real.log (ε i)⁻¹ * (∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1) ^ 3 :=
    mul_le_mul_of_nonneg_left hcub (by linarith)
  have heq : (⟨i.1, i.2⟩ : Fin 3) = i := rfl
  rw [hfact, heq]
  exact lt_of_lt_of_le (hq_lt i) (le_trans hmul1 hmul2)

private lemma constProb_amplification_systems (p : Fin 3 → PMF (Fin 2)) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ε δ : Fin 3 → ℝ)
    (hδ_pos : ∀ j, 0 < δ j) (hδ_le : ∀ j, δ j ≤ 1)
    (e0 d0 : ℝ) (he0 : 0 ≤ e0) (hd0 : 0 ≤ d0)
    (hε_ge : ∀ i, e0 ≤ ε i)
    (hprod_ge : ∀ i : Fin 3, d0 ≤ ∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1)
    (hsingle_le : c ≤ e0 * d0)
    (hsys_le : c ^ 2 ≤ (Real.sqrt 3)⁻¹ * (2 * (e0 * d0))) :
    SingleCoordAmplification (constProbGame p).dist
        (quantumCondWinProb (constProbGame p) (constProbStrategy p hc0 hc1))
        (fun _ t ↦ t) ε δ (le_refl 3) ∧
      AmplificationSystemOne (constProbGame p).dist
        (quantumCondWinProb (constProbGame p) (constProbStrategy p hc0 hc1))
        (fun _ t ↦ t) ε δ (le_refl 3) := by
  let G := constProbGame p
  let S := constProbStrategy p hc0 hc1
  let ψ : Fin 3 → ℝ → ℝ := fun _ t ↦ t
  change SingleCoordAmplification G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) ∧
    AmplificationSystemOne G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3)
  have hμ : quantumCondWinProb G S = fun _ ↦ c :=
    funext (quantumCondWinProb_constProbStrategy p hc0 hc1)
  have hinner : ∀ (i : Fin 3) (qo : OtherTypes G.Q i),
      coordInnerExp G.dist i (quantumCondWinProb G S) qo = c := by
    intro i qo
    rw [hμ]
    exact coordInnerExp_const G.dist i c qo
  rw [singleCoordAmplification_iff, amplificationSystemOne_iff]
  refine ⟨fun i ↦ ?_, fun {k} hk2 hk3 idx _ ↦ ?_⟩
  · simp_rw [hinner]
    dsimp only [ψ]
    rw [multJointExp_const]
    have h1 := hε_ge ⟨i.1, i.2⟩
    have h2 := hprod_ge i
    have hed : e0 * d0 ≤ ε ⟨i.1, i.2⟩ * ∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1 :=
      mul_le_mul h1 h2 hd0 (le_trans he0 h1)
    exact le_trans hsingle_le hed
  · simp_rw [hinner]
    dsimp only [ψ]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, multJointExp_const]
    have hk_ge : c ^ k ≤ c ^ 2 := pow_le_pow_of_le_one hc0 hc1 hk2
    have hsqrt_le : (Real.sqrt 3)⁻¹ ≤ (Real.sqrt (k : ℝ))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by exact_mod_cast hk3))
    have hterm_ge (r : Fin k) :
        e0 * d0 ≤
          ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩ *
            ∏ l : Fin 3, if ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 then δ l else 1 := by
      have heps := hε_ge ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩
      have hsub : (∏ l : Fin 3, if l.1 ≠ (idx r).1 then δ l else 1) ≤
          ∏ l : Fin 3, if ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 then δ l else 1 := by
        refine Finset.prod_le_prod₀
          (fun l _ ↦ by split_ifs <;> linarith [hδ_pos l]) fun l _ ↦ ?_
        by_cases hl : l.1 = (idx r).1
        · have hnot : ¬ ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 := fun h ↦ h r le_rfl hl
          rw [ite_eq_right (not_not.mpr hl), ite_eq_right hnot]
        · rw [ite_eq_left hl]
          by_cases hall : ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1
          · rw [ite_eq_left hall]
          · rw [ite_eq_right hall]
            exact hδ_le l
      have hprod := le_trans (hprod_ge (idx r)) hsub
      exact mul_le_mul heps hprod hd0 (le_trans he0 heps)
    have hsum_ge : 2 * (e0 * d0) ≤
        ∑ r : Fin k, ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩ *
          ∏ l : Fin 3, if ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 then δ l else 1 := by
      let r0 : Fin k := ⟨0, by omega⟩
      let r1 : Fin k := ⟨1, by omega⟩
      have hr01 : r0 ≠ r1 := by simp [r0, r1, Fin.ext_iff]
      have hsub : (Finset.sum ({r0, r1} : Finset (Fin k)) fun r ↦
            ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩ *
              ∏ l : Fin 3, if ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 then δ l else 1) ≤
          ∑ r : Fin k, ε ⟨(idx r).1, lt_of_lt_of_le (idx r).2 (le_refl 3)⟩ *
            ∏ l : Fin 3, if ∀ s : Fin k, s ≤ r → l.1 ≠ (idx s).1 then δ l else 1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun r _ _ ↦
          le_trans (mul_nonneg he0 hd0) (hterm_ge r)
      rw [Finset.sum_pair hr01] at hsub
      linarith [hterm_ge r0, hterm_ge r1]
    calc c ^ k ≤ c ^ 2 := hk_ge
      _ ≤ (Real.sqrt 3)⁻¹ * (2 * (e0 * d0)) := hsys_le
      _ ≤ (Real.sqrt (k : ℝ))⁻¹ * (2 * (e0 * d0)) :=
          mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      _ ≤ (Real.sqrt (k : ℝ))⁻¹ * ∑ r : Fin k, _ :=
          mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr (Real.sqrt_nonneg _))

end Helpers

/-! ### 1. Refutations of `Theorem 1` (`sn-article.tex`, `L1131–1136`) -/

section Theorem1Refutations

/-- **Refutation of `Theorem 1` (`sn-article.tex`, `L1131–1136`) on zero-value games**: for all
`0 < N ≤ n`, there exists a game `G`, valid `ParamConditions N n ε δ q`, and concave monotone
nonnegative `ψ` satisfying `SingleCoordAmplification` and `AmplificationSystemOne` for every
quantum strategy `S`, while `ω*(G^{⊗ n}) = 0` and `(ω*(G))^n = 0` are strictly smaller than the
asserted lower bound for every `H ≥ 0` and every `i : Fin N`. -/
theorem not_main_theorem1_of_zero_game {N n : ℕ} (hN : 0 < N) (hNn : N ≤ n) :
    ∃ (G : MultiplayerGame.{0, 0} N) (ε δ : Fin n → ℝ) (q : Fin N → ℝ) (ψ : Fin N → ℝ → ℝ),
      ParamConditions N n ε δ q ∧
      (∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i)) ∧
      (∀ i, MonotoneOn (ψ i) (Set.Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t) ∧
      (∀ i, 0 < ψ i 1) ∧
      (∀ S : QuantumStrategy G,
        SingleCoordAmplification G.dist (quantumCondWinProb G S) ψ ε δ hNn ∧
        AmplificationSystemOne G.dist (quantumCondWinProb G S) ψ ε δ hNn) ∧
      (∀ (H : Fin N → ℝ), (∀ i, 0 ≤ H i) → ∀ i : Fin N,
        quantumOptimalValue (parallelRepetition G n) <
          ((1 - ε ⟨i.1, lt_of_lt_of_le i.2 hNn⟩) * δ ⟨i.1, lt_of_lt_of_le i.2 hNn⟩) /
            (Real.exp (-(N : ℝ) * q i) + (N : ℝ) * H i) ∧
        (quantumOptimalValue G) ^ n <
          ((1 - ε ⟨i.1, lt_of_lt_of_le i.2 hNn⟩) * δ ⟨i.1, lt_of_lt_of_le i.2 hNn⟩) /
            (Real.exp (-(N : ℝ) * q i) + (N : ℝ) * H i)) := by
  let G : MultiplayerGame.{0, 0} N :=
    { Q := fun _ ↦ Fin 2
      A := fun _ ↦ Fin 2
      dist := fun _ ↦ coinPMF (1 / 2) (by norm_num) (by norm_num)
      pred := fun _ _ ↦ false }
  let ε : Fin n → ℝ := fun k ↦ 1 / ((k.1 : ℝ) + 2)
  let δ : Fin n → ℝ := fun k ↦ 1 / ((k.1 : ℝ) + 2 + (n : ℝ))
  let B : ℝ := (1 / (2 * (n : ℝ) + 2)) ^ n
  let q : Fin N → ℝ := fun _ ↦ (1 / 4 : ℝ) * B ^ N
  let ψ : Fin N → ℝ → ℝ := fun _ t ↦ min (t / B) 1
  have hB_pos : 0 < B := by
    refine pow_pos (div_pos one_pos ?_) n
    positivity
  have hB_le : B ≤ 1 := by
    refine pow_le_one₀ (div_nonneg zero_le_one (by positivity)) ?_
    rw [div_le_one (by positivity)]
    linarith
  have hparam : ParamConditions N n ε δ q :=
    { N_pos := hN
      n_pos := lt_of_lt_of_le hN hNn
      N_le_n := hNn
      eps_pos := fun k ↦ by dsimp [ε]; positivity
      eps_le_one := fun k ↦ by
        dsimp [ε]
        rw [div_le_one (by positivity)]
        linarith
      delta_pos := fun k ↦ by dsimp [δ]; positivity
      delta_le_one := fun k ↦ by
        dsimp [δ]
        rw [div_le_one (by positivity)]
        linarith
      eps_inj := fun a b hab ↦ by
        dsimp [ε] at hab
        have hposa : (0 : ℝ) < (a.1 : ℝ) + 2 := by positivity
        have hposb : (0 : ℝ) < (b.1 : ℝ) + 2 := by positivity
        have heq : (a.1 : ℝ) + 2 = (b.1 : ℝ) + 2 := by
          field_simp [hposa.ne', hposb.ne'] at hab
          exact hab.symm
        exact Fin.ext (by exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ)))
      delta_inj := fun a b hab ↦ by
        dsimp [δ] at hab
        have hposa : (0 : ℝ) < (a.1 : ℝ) + 2 + (n : ℝ) := by positivity
        have hposb : (0 : ℝ) < (b.1 : ℝ) + 2 + (n : ℝ) := by positivity
        have heq : (a.1 : ℝ) + 2 + (n : ℝ) = (b.1 : ℝ) + 2 + (n : ℝ) := by
          field_simp [hposa.ne', hposb.ne'] at hab
          exact hab.symm
        exact Fin.ext (by exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ)))
      eps_ne_delta := fun a b hab ↦ by
        dsimp [ε, δ] at hab
        have hposa : (0 : ℝ) < (a.1 : ℝ) + 2 := by positivity
        have hposb : (0 : ℝ) < (b.1 : ℝ) + 2 + (n : ℝ) := by positivity
        have heq : (a.1 : ℝ) + 2 = (b.1 : ℝ) + 2 + (n : ℝ) := by
          field_simp [hposa.ne', hposb.ne'] at hab
          exact hab.symm
        have ha_lt : (a.1 : ℝ) < (n : ℝ) := by exact_mod_cast a.2
        linarith
      q_pos := fun _ ↦ mul_pos (by norm_num) (pow_pos hB_pos N)
      q_lt := fun i ↦ by
        rw [qUpperBound_def]
        have hi : (i.1 : ℕ) < n := lt_of_lt_of_le i.2 hNn
        have heps_le : ε ⟨i.1, hi⟩ ≤ 1 / 2 := by
          dsimp [ε]
          exact div_le_div_of_nonneg_left zero_le_one zero_lt_two (by linarith)
        have hlog : (1 / 2 : ℝ) ≤ Real.log (ε ⟨i.1, hi⟩)⁻¹ := by
          have hpos : 0 < (ε ⟨i.1, hi⟩)⁻¹ := inv_pos.mpr (by dsimp [ε]; positivity)
          have h1 := Real.one_sub_inv_le_log_of_pos hpos
          rw [inv_inv] at h1
          linarith
        have hprod_ge : B ≤ ∏ j : Fin n, if j.1 ≠ i.1 then δ j else 1 := by
          have hterm_ge (j : Fin n) :
              (1 / (2 * (n : ℝ) + 2)) ≤ if j.1 ≠ i.1 then δ j else 1 := by
            split_ifs
            · dsimp [δ]
              have hj : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast j.2.le
              exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
            · rw [div_le_one (by positivity)]
              linarith
          calc B = ∏ _j : Fin n, (1 / (2 * (n : ℝ) + 2)) := by
                simp [B, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            _ ≤ ∏ j : Fin n, if j.1 ≠ i.1 then δ j else 1 :=
                Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ hterm_ge j
        have hpow_ge : B ^ N ≤ (∏ j : Fin n, if j.1 ≠ i.1 then δ j else 1) ^ N :=
          pow_le_pow_left₀ hB_pos.le hprod_ge N
        have hfact_ge : (1 : ℝ) ≤ (Nat.factorial n : ℝ) := by
          exact_mod_cast Nat.factorial_pos n
        have hq_lt : q i < (1 / 2 : ℝ) * B ^ N := by
          dsimp [q]
          linarith [pow_pos hB_pos N]
        have hmul : (1 / 2 : ℝ) * B ^ N ≤
            (Nat.factorial n : ℝ) * Real.log (ε ⟨i.1, hi⟩)⁻¹ *
              (∏ j : Fin n, if j.1 ≠ i.1 then δ j else 1) ^ N := by
          calc (1 / 2 : ℝ) * B ^ N
              = (1 : ℝ) * (1 / 2 : ℝ) * B ^ N := by ring
            _ ≤ (Nat.factorial n : ℝ) * Real.log (ε ⟨i.1, hi⟩)⁻¹ *
                  (∏ j : Fin n, if j.1 ≠ i.1 then δ j else 1) ^ N := by
                refine mul_le_mul (mul_le_mul hfact_ge hlog (by norm_num) (by positivity))
                  hpow_ge (pow_nonneg hB_pos.le N) (by positivity)
        exact lt_of_lt_of_le hq_lt hmul }
  have hωG : quantumOptimalValue G = 0 :=
    quantumOptimalValue_eq_zero_of_pred_false G (fun _ _ ↦ rfl)
  have hωGn : quantumOptimalValue (parallelRepetition G n) = 0 :=
    quantumOptimalValue_eq_zero_of_pred_false (parallelRepetition G n) fun q a ↦
      (parallelRepetition_pred G n q a).trans <| decide_eq_false_iff_not.mpr fun h ↦ by
        have h0 : G.pred (fun i ↦ q i ⟨0, hparam.n_pos⟩) (fun i ↦ a i ⟨0, hparam.n_pos⟩) = true :=
          h ⟨0, hparam.n_pos⟩
        simp [G] at h0
  refine ⟨G, ε, δ, q, ψ, hparam,
    fun _ ↦ concaveOn_min_linear,
    fun _ ↦ monotoneOn_min_linear hB_pos,
    fun _ t ht ↦ le_min (div_nonneg ht.1 hB_pos.le) zero_le_one,
    fun _ ↦ by dsimp [ψ]; rw [min_eq_right ((one_le_div hB_pos).mpr hB_le)]; norm_num,
    fun S ↦ ?_, fun H hH i ↦ ?_⟩
  · have hcond0 : ∀ q0 : ∀ i, G.Q i, quantumCondWinProb G S q0 = 0 := by
      intro q0
      rw [quantumCondWinProb_def]
      exact Finset.sum_eq_zero fun a _ ↦ by simp [G]
    have hinner0 (i : Fin N) (qo : OtherTypes G.Q i) :
        coordInnerExp G.dist i (quantumCondWinProb G S) qo = 0 := by
      rw [coordInnerExp_def]
      exact Finset.sum_eq_zero fun qi _ ↦ by simp [hcond0]
    have hψ0 (i : Fin N) : ψ i 0 = 0 := by
      dsimp [ψ]
      rw [zero_div, min_eq_left zero_le_one]
    have hψ_nn (i : Fin N) : 0 ≤ ψ i (∏ l : Fin n, if l.1 ≠ i.1 then δ l else 1) := by
      dsimp [ψ]
      refine le_min (div_nonneg (Finset.prod_nonneg fun l _ ↦ by
        split_ifs <;> linarith [hparam.delta_pos l]) hB_pos.le) zero_le_one
    rw [singleCoordAmplification_iff, amplificationSystemOne_iff]
    refine ⟨fun i ↦ ?_, fun {k} hk2 hkN idx _ ↦ ?_⟩
    · have hLHS : multJointExp G.dist
          (fun q0 ↦ ψ i (coordInnerExp G.dist i (quantumCondWinProb G S) (restrictOther i q0))) =
          0 := by
        rw [multJointExp_def]
        exact Finset.sum_eq_zero fun q0 _ ↦ by simp [hinner0, hψ0]
      rw [hLHS]
      exact mul_nonneg (hparam.eps_pos _).le (hψ_nn i)
    · have hkpos : 0 < k := by omega
      let r0 : Fin k := ⟨0, hkpos⟩
      have hLHS : multJointExp G.dist (fun q0 ↦ ∏ r : Fin k,
          ψ (idx r) (coordInnerExp G.dist (idx r) (quantumCondWinProb G S)
            (restrictOther (idx r) q0))) = 0 := by
        rw [multJointExp_def]
        refine Finset.sum_eq_zero fun q0 _ ↦ ?_
        have hprod0 : (∏ r : Fin k, ψ (idx r) (coordInnerExp G.dist (idx r)
            (quantumCondWinProb G S) (restrictOther (idx r) q0))) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [hinner0, hψ0])
        simp [hprod0]
      rw [hLHS]
      refine mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Finset.sum_nonneg fun r _ ↦ ?_)
      refine mul_nonneg (hparam.eps_pos _).le ?_
      dsimp [ψ]
      exact le_min (div_nonneg (Finset.prod_nonneg fun l _ ↦ by
        split_ifs <;> linarith [hparam.delta_pos l]) hB_pos.le) zero_le_one
  · have hi : i.1 < n := lt_of_lt_of_le i.2 hNn
    have hnum_pos : 0 < (1 - ε ⟨i.1, hi⟩) * δ ⟨i.1, hi⟩ := by
      have heps_lt : ε ⟨i.1, hi⟩ < 1 := by
        dsimp [ε]
        rw [div_lt_one (by positivity)]
        linarith
      exact mul_pos (sub_pos.mpr heps_lt) (hparam.delta_pos _)
    have hden_pos : 0 < Real.exp (-(N : ℝ) * q i) + (N : ℝ) * H i := by
      have := Real.exp_pos (-(N : ℝ) * q i)
      have := mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) (hH i)
      linarith
    have hrhs_pos : 0 < ((1 - ε ⟨i.1, hi⟩) * δ ⟨i.1, hi⟩) /
        (Real.exp (-(N : ℝ) * q i) + (N : ℝ) * H i) := div_pos hnum_pos hden_pos
    rw [hωGn, hωG, zero_pow (Nat.ne_of_gt (lt_of_lt_of_le hN hNn))]
    exact ⟨hrhs_pos, hrhs_pos⟩

/-- **Refutation of `Theorem 1` (`sn-article.tex`, `L1131–1136`) on a positive-value game**:
there exists a non-degenerate 3-player game `G` with `0 < ω*(G) = 1 / 1000 < 1`,
`ParamConditions 3 3 ε δ q`, and concave monotone `ψ` satisfying `SingleCoordAmplification` and
`AmplificationSystemOne` for every quantum strategy `S`, yet `ω*(G^{⊗ 3}) = 10^{-9}` is
strictly smaller than the Theorem 1 RHS for all `0 ≤ H i ≤ 1` and all `i : Fin 3`. -/
theorem not_main_theorem1_of_positive_game :
    ∃ (G : MultiplayerGame.{0, 0} 3) (ε δ q : Fin 3 → ℝ) (ψ : Fin 3 → ℝ → ℝ),
      0 < quantumOptimalValue G ∧
      quantumOptimalValue G < 1 ∧
      ParamConditions 3 3 ε δ q ∧
      (∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i)) ∧
      (∀ i, MonotoneOn (ψ i) (Set.Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t) ∧
      (∀ i, 0 < ψ i 1) ∧
      (∀ S : QuantumStrategy G,
        SingleCoordAmplification G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) ∧
        AmplificationSystemOne G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3)) ∧
      (∀ (H : Fin 3 → ℝ), (∀ i, 0 ≤ H i ∧ H i ≤ 1) → ∀ i : Fin 3,
        quantumOptimalValue (parallelRepetition G 3) <
          ((1 - ε i) * δ i) / (Real.exp (-3 * q i) + 3 * H i) ∧
        (quantumOptimalValue G) ^ 3 <
          ((1 - ε i) * δ i) / (Real.exp (-3 * q i) + 3 * H i)) := by
  let r : Fin 3 → ℝ := fun _ ↦ 1 / 10
  have hr0 : ∀ i, 0 ≤ r i := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i, r i ≤ 1 := fun _ ↦ by norm_num [r]
  let G := singlePointGame r hr0 hr1
  let ε : Fin 3 → ℝ := ![1 / 2, 11 / 20, 3 / 5]
  let δ : Fin 3 → ℝ := ![7 / 10, 3 / 4, 4 / 5]
  let q : Fin 3 → ℝ := fun _ ↦ 1 / 100
  let ψ : Fin 3 → ℝ → ℝ := fun _ t ↦ min (t / (1 / 10)) 1
  have hparam : ParamConditions 3 3 ε δ q := by
    refine paramConditions_fin3_mono ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
      norm_num [ε, δ, q]
  have hωG : quantumOptimalValue G = 1 / 1000 := by
    rw [quantumOptimalValue_singlePointGame]
    norm_num [r]
  have hωGn : quantumOptimalValue (parallelRepetition G 3) = (1 / 1000 : ℝ) ^ 3 := by
    rw [quantumOptimalValue_parallelRepetition_singlePointGame hr0 hr1]
    norm_num [r]
  refine ⟨G, ε, δ, q, ψ, by rw [hωG]; norm_num, by rw [hωG]; norm_num, hparam,
    fun _ ↦ concaveOn_min_linear,
    fun _ ↦ monotoneOn_min_linear (by norm_num),
    fun _ t ht ↦ le_min (div_nonneg ht.1 (by norm_num)) zero_le_one,
    fun _ ↦ by norm_num [ψ], fun S ↦ ?_, fun H hH i ↦ ?_⟩
  · exact singlePointGame_amplification_systems (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (by norm_num : (1 / 10 : ℝ) ≤ 1) ε δ hparam.delta_pos hparam.delta_le_one ψ
      (fun _ ↦ by norm_num [ψ]) (fun _ ↦ monotoneOn_min_linear (by norm_num))
      (fun _ t ht ↦ le_min (div_nonneg ht.1 (by norm_num)) zero_le_one)
      (fun _ _ _ ↦ min_le_right _ 1)
      (fun i ↦ by
        have hge : (1 / 10 : ℝ) ≤ ∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1 := by
          rw [Fin.prod_univ_three]; fin_cases i <;> norm_num [δ]
        dsimp only [ψ]
        rw [min_eq_right]
        linarith)
      (fun i ↦ by fin_cases i <;> norm_num [ε]) S
  · have hnum : (7 / 25 : ℝ) ≤ (1 - ε i) * δ i := by fin_cases i <;> norm_num [ε, δ]
    have hexp_le : Real.exp (-3 * q i) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      norm_num [q]
    have hden_pos : 0 < Real.exp (-3 * q i) + 3 * H i := by
      have := Real.exp_pos (-3 * q i)
      linarith [(hH i).1]
    have hden_le : Real.exp (-3 * q i) + 3 * H i ≤ 4 := by
      linarith [(hH i).2]
    have hrhs_ge : (7 / 100 : ℝ) ≤ ((1 - ε i) * δ i) / (Real.exp (-3 * q i) + 3 * H i) := by
      rw [le_div_iff₀ hden_pos]
      calc (7 / 100 : ℝ) * (Real.exp (-3 * q i) + 3 * H i)
          ≤ (7 / 100 : ℝ) * 4 := mul_le_mul_of_nonneg_left hden_le (by norm_num)
        _ = 7 / 25 := by norm_num
        _ ≤ (1 - ε i) * δ i := hnum
    rw [hωGn, hωG]
    constructor <;> linarith

/-- **Refutation of the reversed inequality in `Theorem 1`**: even if the `≥` in Theorem 1 were
reversed to `≤`, there exists a non-degenerate game `G` (`ω*(G) = 0.729 ∈ (0, 1)`) satisfying all
hypotheses for every quantum strategy `S` while `ω*(G^{⊗ 3}) = 0.729^3 > 0.03 ≥ RHS` for every
`H ≥ 0` and every `i : Fin 3`. -/
theorem not_main_theorem1_reversed :
    ∃ (G : MultiplayerGame.{0, 0} 3) (ε δ q : Fin 3 → ℝ) (ψ : Fin 3 → ℝ → ℝ),
      0 < quantumOptimalValue G ∧
      quantumOptimalValue G < 1 ∧
      ParamConditions 3 3 ε δ q ∧
      (∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i)) ∧
      (∀ i, MonotoneOn (ψ i) (Set.Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t) ∧
      (∀ i, 0 < ψ i 1) ∧
      (∀ S : QuantumStrategy G,
        SingleCoordAmplification G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) ∧
        AmplificationSystemOne G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3)) ∧
      (∀ (H : Fin 3 → ℝ), (∀ i, 0 ≤ H i) → ∀ i : Fin 3,
        ((1 - ε i) * δ i) / (Real.exp (-3 * q i) + 3 * H i) <
          quantumOptimalValue (parallelRepetition G 3) ∧
        ((1 - ε i) * δ i) / (Real.exp (-3 * q i) + 3 * H i) < (quantumOptimalValue G) ^ 3) := by
  let r : Fin 3 → ℝ := fun _ ↦ 9 / 10
  have hr0 : ∀ i, 0 ≤ r i := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i, r i ≤ 1 := fun _ ↦ by norm_num [r]
  let G := singlePointGame r hr0 hr1
  let ε : Fin 3 → ℝ := ![9 / 10, 91 / 100, 92 / 100]
  let δ : Fin 3 → ℝ := ![1 / 5, 21 / 100, 11 / 50]
  let q : Fin 3 → ℝ := fun _ ↦ 1 / 1000000
  let ψ : Fin 3 → ℝ → ℝ := fun _ t ↦ min (t / (21 / 500)) 1
  have hparam : ParamConditions 3 3 ε δ q := by
    refine paramConditions_fin3_mono ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
      norm_num [ε, δ, q]
  have hωG : quantumOptimalValue G = 729 / 1000 := by
    rw [quantumOptimalValue_singlePointGame]
    norm_num [r]
  have hωGn : quantumOptimalValue (parallelRepetition G 3) = (729 / 1000 : ℝ) ^ 3 := by
    rw [quantumOptimalValue_parallelRepetition_singlePointGame hr0 hr1]
    norm_num [r]
  refine ⟨G, ε, δ, q, ψ, by rw [hωG]; norm_num, by rw [hωG]; norm_num, hparam,
    fun _ ↦ concaveOn_min_linear,
    fun _ ↦ monotoneOn_min_linear (by norm_num),
    fun _ t ht ↦ le_min (div_nonneg ht.1 (by norm_num)) zero_le_one,
    fun _ ↦ by norm_num [ψ], fun S ↦ ?_, fun H hH i ↦ ?_⟩
  · exact singlePointGame_amplification_systems (by norm_num : (0 : ℝ) ≤ 9 / 10)
      (by norm_num : (9 / 10 : ℝ) ≤ 1) ε δ hparam.delta_pos hparam.delta_le_one ψ
      (fun _ ↦ by norm_num [ψ]) (fun _ ↦ monotoneOn_min_linear (by norm_num))
      (fun _ t ht ↦ le_min (div_nonneg ht.1 (by norm_num)) zero_le_one)
      (fun _ _ _ ↦ min_le_right _ 1)
      (fun i ↦ by
        have hge : (21 / 500 : ℝ) ≤ ∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1 := by
          rw [Fin.prod_univ_three]; fin_cases i <;> norm_num [δ]
        dsimp only [ψ]
        rw [min_eq_right]
        linarith)
      (fun i ↦ by fin_cases i <;> norm_num [ε]) S
  · have hnum_nn : 0 ≤ (1 - ε i) * δ i := by fin_cases i <;> norm_num [ε, δ]
    have hnum_le : (1 - ε i) * δ i ≤ 11 / 500 := by fin_cases i <;> norm_num [ε, δ]
    have hexp_ge : (99 / 100 : ℝ) ≤ Real.exp (-3 * q i) := by
      have h1 := Real.add_one_le_exp (-3 * q i)
      norm_num [q] at h1
      linarith
    have hden_ge : (99 / 100 : ℝ) ≤ Real.exp (-3 * q i) + 3 * H i := by linarith [hH i]
    have hden_pos : 0 < Real.exp (-3 * q i) + 3 * H i :=
      add_pos_of_pos_of_nonneg (Real.exp_pos _) (mul_nonneg (by norm_num) (hH i))
    have hrhs_le : ((1 - ε i) * δ i) / (Real.exp (-3 * q i) + 3 * H i) ≤ 3 / 100 := by
      rw [div_le_iff₀ hden_pos]
      calc (1 - ε i) * δ i ≤ 11 / 500 := hnum_le
        _ ≤ (3 / 100 : ℝ) * (99 / 100) := by norm_num
        _ ≤ (3 / 100 : ℝ) * (Real.exp (-3 * q i) + 3 * H i) :=
          mul_le_mul_of_nonneg_left hden_ge (by norm_num)
    rw [hωGn, hωG]
    constructor <;> norm_num at hrhs_le ⊢ <;> linarith

end Theorem1Refutations

/-! ### 2. Refutations of `Theorem 2`, `Corollary 1`, `Theorem 3`,
`Corollary 2`, and `Corollary 3` -/

section RemainingRefutations

/-- **Per-instance triviality of `Theorem 2` (`sn-article.tex`, `L312`, `L1142`)**: if `C > 0`
is permitted to depend on `(p, μ, ε, δ)`, the bound `(2)` holds trivially by taking
`C := (ineqTwoSup N ε δ)⁻¹` whenever `0 < ineqTwoSup N ε δ`. -/
theorem main_theorem2_per_instance_trivial {N n : ℕ} (hN : 1 ≤ N) (hn : 0 < n)
    {Q : Fin N → Type*} [∀ i, Fintype (Q i)] (p : ∀ i, PMF (Q i)) (μ : (∀ i, Q i) → ℝ)
    (hμ0 : ∀ q, 0 ≤ μ q) (hμ1 : ∀ q, μ q ≤ 1)
    {ε δ : Fin n → ℝ} (hε : ∀ i, 0 < ε i) (hδ : ∀ i, 0 < δ i) :
    ∃ C > 0, multJointExp p μ ≤ C * ineqTwoSup N ε δ := by
  have hpos : 0 < ineqTwoSup N ε δ := ineqTwoSup_pos hN hn hε hδ
  refine ⟨(ineqTwoSup N ε δ)⁻¹, inv_pos.mpr hpos, ?_⟩
  rw [inv_mul_cancel₀ hpos.ne']
  exact (multJointExp_mem_Icc p hμ0 hμ1).2

/-- **Refutation of uniform `Theorem 2` (`sn-article.tex`, `L1142`, `(2)` at `L312`)**: no uniform
constant `C > 0` can satisfy `(2)` across all 3-player games, strategies, and valid parameters,
even when `ParamConditions 3 3 ε δ q`, concavity/monotonicity of `ψ`, `SingleCoordAmplification`,
and `AmplificationSystemOne` all hold. -/
theorem not_main_theorem2_universal :
    ¬ (∃ C > 0, ∀ (G : MultiplayerGame.{0, 0} 3) (S : QuantumStrategy G)
        (ε δ q : Fin 3 → ℝ) (ψ : Fin 3 → ℝ → ℝ),
        ParamConditions 3 3 ε δ q →
        (∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i)) →
        (∀ i, MonotoneOn (ψ i) (Set.Icc 0 1)) →
        (∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t) →
        (∀ i, 0 < ψ i 1) →
        SingleCoordAmplification G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) →
        AmplificationSystemOne G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) →
        multJointExp G.dist (quantumCondWinProb G S) ≤ C * ineqTwoSup 3 ε δ) := by
  rintro ⟨C, hCpos, hbound⟩
  let s : ℝ := min (1 / (33 * C + 10)) (1 / 100)
  have hs_pos : 0 < s := lt_min (div_pos one_pos (by linarith)) (by norm_num)
  have hs_le_100 : s ≤ 1 / 100 := min_le_right _ _
  have hs_le_C : s ≤ 1 / (33 * C + 10) := min_le_left _ _
  have hs_le1 : s ≤ 1 := le_trans hs_le_100 (by norm_num)
  let r : Fin 3 → ℝ := fun _ ↦ s
  let G := singlePointGame r (fun _ ↦ hs_pos.le) (fun _ ↦ hs_le1)
  let S : QuantumStrategy G := deterministicStrategy G (fun _ _ ↦ 0)
  let ε : Fin 3 → ℝ := ![s ^ 2, 2 * s ^ 2, 3 * s ^ 2]
  let δ : Fin 3 → ℝ := ![4 * s ^ 2, 5 * s ^ 2, 6 * s ^ 2]
  let q : Fin 3 → ℝ := fun _ ↦ s ^ 12
  let ψ : Fin 3 → ℝ → ℝ := fun _ t ↦ min (t / (16 * s ^ 4)) 1
  have hs2_pos : 0 < s ^ 2 := sq_pos_of_pos hs_pos
  have hs4_pos : 0 < s ^ 4 := pow_pos hs_pos 4
  have hs2_le : s ^ 2 ≤ 1 / 10000 := by nlinarith [hs_pos, hs_le_100]
  have hparam : ParamConditions 3 3 ε δ q :=
    paramConditions_fin3_mono
      (by dsimp [ε]; positivity) (by dsimp [ε]; linarith) (by dsimp [ε]; linarith)
      (by dsimp [ε]; nlinarith)
      (by dsimp [δ]; positivity) (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
      (by dsimp [δ]; nlinarith)
      (Or.inl (by dsimp [ε, δ]; linarith)) (fun _ ↦ pow_pos hs_pos 12) fun i ↦ by
        have h12 : (1 / 2 : ℝ) ≤ 1 - ε 2 := by dsimp [ε]; nlinarith
        have hs12 : 0 < s ^ 12 := pow_pos hs_pos 12
        have hd : δ 0 * δ 1 = 20 * s ^ 4 := by dsimp [δ]; ring
        rw [hd]
        have hge : 24000 * s ^ 12 ≤ 6 * (1 - ε 2) * (20 * s ^ 4) ^ 3 := by
          have hpow : 0 ≤ (20 * s ^ 4) ^ 3 := pow_nonneg (by positivity) 3
          nlinarith
        dsimp [q]
        linarith
  have hsys := singlePointGame_amplification_systems hs_pos.le hs_le1
    ε δ hparam.delta_pos hparam.delta_le_one ψ
    (fun _ ↦ by dsimp [ψ]; rw [zero_div, min_eq_left zero_le_one])
    (fun _ ↦ monotoneOn_min_linear (by positivity))
    (fun _ t ht ↦ le_min (div_nonneg ht.1 (by positivity)) zero_le_one)
    (fun _ _ _ ↦ min_le_right _ 1)
    (fun i ↦ by
      have hge : 16 * s ^ 4 ≤ ∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1 := by
        rw [Fin.prod_univ_three]
        fin_cases i <;> dsimp [δ] <;> nlinarith [hs2_pos]
      dsimp only [ψ]
      rw [min_eq_right ((one_le_div (by positivity)).mpr hge)])
    (fun i ↦ by fin_cases i <;> dsimp [ε] <;> linarith [hs2_pos]) S
  have hineq := hbound G S ε δ q ψ hparam
    (fun _ ↦ concaveOn_min_linear)
    (fun _ ↦ monotoneOn_min_linear (by positivity))
    (fun _ t ht ↦ le_min (div_nonneg ht.1 (by positivity)) zero_le_one)
    (fun _ ↦ by
      dsimp [ψ]
      have : (16 * s ^ 4 : ℝ) ≤ 1 := by nlinarith [hs_pos, hs_le_100, hs2_pos]
      rw [min_eq_right ((one_le_div (by positivity)).mpr this)]
      exact zero_lt_one)
    hsys.1 hsys.2
  have hsup_le : ineqTwoSup 3 ε δ ≤ 32 * s ^ 4 := by
    rw [ineqTwoSup_def]
    refine max_le (Finset.sup'_le _ _ fun T _ ↦ ?_) (Finset.sup'_le _ _ fun T _ ↦ ?_)
    · split_ifs with hT
      · have hprod_le : ∏ i ∈ T, ε i ≤ ∏ _i ∈ T, (3 * s ^ 2) :=
          Finset.prod_le_prod₀ (fun i _ ↦ (hparam.eps_pos i).le)
            (fun i _ ↦ by fin_cases i <;> dsimp [ε] <;> nlinarith)
        rw [Finset.prod_const] at hprod_le
        have h3s_le1 : 3 * s ^ 2 ≤ 1 := by nlinarith [hs_pos, hs_le_100]
        have hpow_le : (3 * s ^ 2) ^ T.card ≤ (3 * s ^ 2) ^ 2 :=
          pow_le_pow_of_le_one (by positivity) h3s_le1 hT.1
        have h9_le : (3 * s ^ 2) ^ 2 ≤ 32 * s ^ 4 := by nlinarith [hs4_pos]
        exact le_trans hprod_le (le_trans hpow_le h9_le)
      · positivity
    · split_ifs
      · have hsum_le : ∑ i ∈ T, ε i * δ i ≤ ∑ i : Fin 3, ε i * δ i :=
          Finset.sum_le_univ_sum_of_nonneg fun i ↦
            mul_nonneg (hparam.eps_pos i).le (hparam.delta_pos i).le
        have hval : ∑ i : Fin 3, ε i * δ i = 32 * s ^ 4 := by
          rw [Fin.sum_univ_three]
          dsimp [ε, δ]
          ring
        linarith
      · positivity
  have hLHS : multJointExp G.dist (quantumCondWinProb G S) = s ^ 3 := by
    rw [multJointExp_def]
    have hterm : ∀ q0 : Fin 3 → Fin 2,
        (prodPMF G.dist q0).toReal * quantumCondWinProb G S q0 = if q0 = 0 then s ^ 3 else 0 := by
      intro q0
      rw [quantumCondWinProb_deterministicStrategy]
      by_cases hq0 : q0 = 0
      · subst hq0
        have hpred : G.pred 0 (fun _ ↦ 0) = true := by simp [G]; rfl
        rw [ite_eq_left rfl, ite_eq_left hpred, mul_one, singlePointGame_dist_zero]
        ring
      · have hpred : G.pred q0 (fun _ ↦ 0) = false := by simp [G, hq0]
        rw [ite_eq_right hq0, hpred]
        simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [hLHS] at hineq
  have hC32 : C * (32 * s ^ 4) < s ^ 3 := by
    have h32s : C * (32 * s) < 1 := by
      have : (33 * C + 10) * s ≤ 1 := by
        rwa [← le_div_iff₀' (by linarith)]
      nlinarith
    calc C * (32 * s ^ 4) = (C * (32 * s)) * s ^ 3 := by ring
      _ < 1 * s ^ 3 := mul_lt_mul_of_pos_right h32s (pow_pos hs_pos 3)
      _ = s ^ 3 := one_mul _
  nlinarith

/-- **Range failure of `Corollary 1` (`sn-article.tex`, `L344`, `L1149`, `L1624`, `L1688`)**:
whenever `2 ≤ N`, `0 ≤ μ ≤ 1`, and `ψ i t ≤ 1` on `[0, 1]`, the scaled supremum inside `Ψ⁻¹[·]`
satisfies `2^{-N} * ineqThreeSup ≤ 1 / 4 < N - 1` and `-(N : ℝ) + 2^{-N} * ineqThreeSup < 0`. -/
theorem not_main_corollary1_range {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {Q : Fin N → Type*} [∀ i, Fintype (Q i)] (p : ∀ i, PMF (Q i)) (μ : (∀ i, Q i) → ℝ)
    (hμ0 : ∀ q, 0 ≤ μ q) (hμ1 : ∀ q, μ q ≤ 1) (ψ : Fin N → ℝ → ℝ)
    (hψ1 : ∀ i, ∀ t ∈ Set.Icc 0 1, ψ i t ≤ 1) :
    (2 : ℝ)⁻¹ ^ N * ineqThreeSup p μ ψ ≤ 1 / 4 ∧
      (2 : ℝ)⁻¹ ^ N * ineqThreeSup p μ ψ < (N : ℝ) - 1 ∧
      -(N : ℝ) + (2 : ℝ)⁻¹ ^ N * ineqThreeSup p μ ψ < 0 := by
  have hsup_le1 : ineqThreeSup p μ ψ ≤ 1 := by
    rw [ineqThreeSup_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [multJointExp_def]
    calc ∑ q : ∀ j, Q j, (prodPMF p q).toReal *
            ψ i (coordInnerExp p i μ (restrictOther i q))
        ≤ ∑ q : ∀ j, Q j, (prodPMF p q).toReal * 1 := by
          refine Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left
            (hψ1 i _ (coordInnerExp_mem_Icc p i hμ0 hμ1 (restrictOther i q)))
            ENNReal.toReal_nonneg
      _ = 1 := by simp only [mul_one, PMF.sum_toReal_eq_one]
  have hpow_le : (2 : ℝ)⁻¹ ^ N ≤ 1 / 4 := by
    calc (2 : ℝ)⁻¹ ^ N ≤ (2 : ℝ)⁻¹ ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
      _ = 1 / 4 := by norm_num
  have h1 : (2 : ℝ)⁻¹ ^ N * ineqThreeSup p μ ψ ≤ 1 / 4 := by
    calc (2 : ℝ)⁻¹ ^ N * ineqThreeSup p μ ψ ≤ (2 : ℝ)⁻¹ ^ N * 1 :=
          mul_le_mul_of_nonneg_left hsup_le1 (by positivity)
      _ = (2 : ℝ)⁻¹ ^ N := mul_one _
      _ ≤ 1 / 4 := hpow_le
  have hNreal : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨h1, by linarith, by linarith⟩

/-- **Simultaneous refutation of `Corollary 1` (`sn-article.tex`, `L344`, `L1149`, `L1624`,
`L1688`)**: on a genuine 3-player game and strategy satisfying `ParamConditions 3 3 ε δ q`,
`SingleCoordAmplification`, and `AmplificationSystemOne`, `(3)` fails under the literal
`explicitLogInv`, the sign-corrected `explicitLogInvCorrected`, and the actual inverse
`diagMultConcaveInv`, while the `log_2` argument is strictly negative. -/
theorem not_main_corollary1_counterexample :
    ∃ (G : MultiplayerGame.{0, 0} 3) (S : QuantumStrategy G)
      (ε δ q : Fin 3 → ℝ) (ψ : Fin 3 → ℝ → ℝ),
      ParamConditions 3 3 ε δ q ∧
      (∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i)) ∧
      (∀ i, MonotoneOn (ψ i) (Set.Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t) ∧
      (∀ i, 0 < ψ i 1) ∧
      SingleCoordAmplification G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) ∧
      AmplificationSystemOne G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) ∧
      let y := (2 : ℝ)⁻¹ ^ 3 * ineqThreeSup G.dist (quantumCondWinProb G S) ψ;
      -(3 : ℝ) + y < 0 ∧
      amplificationConstant 3 3 * (explicitLogInv q y) ^ (2 ^ 3) <
        multJointExp G.dist (quantumCondWinProb G S) ∧
      amplificationConstant 3 3 * (explicitLogInvCorrected q y) ^ (2 ^ 3) <
        multJointExp G.dist (quantumCondWinProb G S) ∧
      amplificationConstant 3 3 * (diagMultConcaveInv q y) ^ (2 ^ 3) <
        multJointExp G.dist (quantumCondWinProb G S) := by
  let p : Fin 3 → PMF (Fin 2) := fun _ ↦ coinPMF (1 / 2) (by norm_num) (by norm_num)
  let G := constProbGame p
  let S : QuantumStrategy G := constProbStrategy p (by norm_num : (0 : ℝ) ≤ 2 / 25) (by norm_num)
  let ε : Fin 3 → ℝ := ![1 / 10, 11 / 100, 3 / 25]
  let δ : Fin 3 → ℝ := ![97 / 100, 49 / 50, 99 / 100]
  let q : Fin 3 → ℝ := fun _ ↦ 4
  let ψ : Fin 3 → ℝ → ℝ := fun _ t ↦ t
  have hparam : ParamConditions 3 3 ε δ q := by
    refine paramConditions_fin3_mono ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
      norm_num [ε, δ, q]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hamp := constProb_amplification_systems p (by norm_num : (0 : ℝ) ≤ 2 / 25) (by norm_num)
    ε δ hparam.delta_pos hparam.delta_le_one (1 / 10) (9 / 10) (by norm_num) (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ε])
    (fun i ↦ by rw [Fin.prod_univ_three]; fin_cases i <;> norm_num [δ])
    (by norm_num) (by rw [← div_eq_inv_mul, le_div_iff₀ hsqrt3_pos]; nlinarith)
  have hμ : quantumCondWinProb G S = fun _ ↦ 2 / 25 :=
    funext (quantumCondWinProb_constProbStrategy p (by norm_num) (by norm_num))
  have hinner : ∀ (i : Fin 3) (qo : OtherTypes G.Q i),
      coordInnerExp G.dist i (quantumCondWinProb G S) qo = 2 / 25 := by
    intro i qo
    rw [hμ]
    exact coordInnerExp_const G.dist i (2 / 25) qo
  have hy_eq : (2 : ℝ)⁻¹ ^ 3 * ineqThreeSup G.dist (quantumCondWinProb G S) ψ = 1 / 100 := by
    rw [ineqThreeSup_def]
    have hval : (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩ fun i : Fin 3 ↦
        multJointExp G.dist (fun q0 ↦ ψ i (coordInnerExp G.dist i (quantumCondWinProb G S)
          (restrictOther i q0)))) = 2 / 25 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        simp_rw [hinner]
        dsimp [ψ]
        rw [multJointExp_const]
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin 3)))
        simp_rw [hinner]
        dsimp [ψ]
        rw [multJointExp_const]
    rw [hval]
    norm_num
  have hC33 : amplificationConstant 3 3 = 21 := by
    rw [amplificationConstant_def]
    have hsum_nat : ∑ i ∈ Finset.Icc 1 3, Nat.choose 3 i = 7 := by decide
    have hsum : ∑ i ∈ Finset.Icc 1 3, (Nat.choose 3 i : ℝ) = 7 := by
      rw [← Nat.cast_sum, hsum_nat]
      norm_num
    norm_num [hsum]
  have hjoint : multJointExp G.dist (quantumCondWinProb G S) = 2 / 25 := by
    rw [hμ]
    exact multJointExp_const G.dist (2 / 25)
  have hlog299_lt : Real.logb 2 (299 / 100 : ℝ) < 2 := by
    rw [Real.logb]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [div_lt_iff₀ hlog2_pos]
    have hlt : Real.log (299 / 100 : ℝ) < Real.log (2 ^ 2 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at hlt
  have hlog299_pos : 0 < Real.logb 2 (299 / 100 : ℝ) := by
    rw [Real.logb]
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  refine ⟨G, S, ε, δ, q, ψ, hparam,
    fun _ ↦ concaveOn_id (convex_Icc 0 1),
    fun _ _ _ _ _ hxy ↦ hxy,
    fun _ _ ht ↦ ht.1,
    fun _ ↦ zero_lt_one, hamp.1, hamp.2, ?_, ?_, ?_, ?_⟩
  · rw [hy_eq]
    norm_num
  · rw [hy_eq, explicitLogInv_def, hC33, hjoint, Nat.cast_ofNat]
    have hneg : -(3 : ℝ) + 1 / 100 = -(299 / 100 : ℝ) := by norm_num
    rw [hneg, Fin.prod_univ_three]
    have hlog_neg : Real.logb 2 (-(299 / 100 : ℝ)) = Real.logb 2 (299 / 100 : ℝ) := by
      simp [Real.logb]
    have hpow_le : (∏ i : Fin 3, -(q i)⁻¹ * Real.logb 2 (-(299 / 100 : ℝ))) ^ (2 ^ 3) ≤
        (1 / 2 : ℝ) ^ 24 := by
      have habs : |-(4 : ℝ)⁻¹ * Real.logb 2 (299 / 100 : ℝ)| ≤ 1 / 2 := by
        rw [abs_le]
        constructor <;> linarith
      have hprod_eq : (∏ i : Fin 3, -(q i)⁻¹ * Real.logb 2 (-(299 / 100 : ℝ))) =
          (-(4 : ℝ)⁻¹ * Real.logb 2 (299 / 100 : ℝ)) ^ 3 := by
        rw [Fin.prod_univ_three, hlog_neg]
        norm_num [q]
        ring
      rw [hprod_eq, ← pow_mul]
      calc (-(4 : ℝ)⁻¹ * Real.logb 2 (299 / 100 : ℝ)) ^ 24
          = |-(4 : ℝ)⁻¹ * Real.logb 2 (299 / 100 : ℝ)| ^ 24 := by
            have h24 : (24 : ℕ) = 2 * 12 := rfl
            rw [h24, pow_mul, pow_mul, sq_abs]
        _ ≤ (1 / 2 : ℝ) ^ 24 := pow_le_pow_left₀ (abs_nonneg _) habs 24
    have hprod_eq :
        (-(q 0)⁻¹ * Real.logb 2 (-(299 / 100 : ℝ))) *
          (-(q 1)⁻¹ * Real.logb 2 (-(299 / 100 : ℝ))) *
          (-(q 2)⁻¹ * Real.logb 2 (-(299 / 100 : ℝ))) =
          ∏ i : Fin 3, -(q i)⁻¹ * Real.logb 2 (-(299 / 100 : ℝ)) := by
      rw [Fin.prod_univ_three]
    rw [hprod_eq]
    calc 21 * (∏ i : Fin 3, -(q i)⁻¹ * Real.logb 2 (-(299 / 100 : ℝ))) ^ (2 ^ 3)
        ≤ 21 * (1 / 2 : ℝ) ^ 24 := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ < 2 / 25 := by norm_num
  · rw [hy_eq, explicitLogInvCorrected_def, hC33, hjoint, Nat.cast_ofNat]
    have hsub : (3 : ℝ) - 1 / 100 = 299 / 100 := by norm_num
    rw [hsub]
    have hprod_eq : (∏ i : Fin 3, -(q i)⁻¹ * Real.logb 2 (299 / 100 : ℝ)) =
        (-(4 : ℝ)⁻¹ * Real.logb 2 (299 / 100 : ℝ)) ^ 3 := by
      rw [Fin.prod_univ_three]
      norm_num [q]
      ring
    have habs : |-(4 : ℝ)⁻¹ * Real.logb 2 (299 / 100 : ℝ)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    have hpow_le : (∏ i : Fin 3, -(q i)⁻¹ * Real.logb 2 (299 / 100 : ℝ)) ^ (2 ^ 3) ≤
        (1 / 2 : ℝ) ^ 24 := by
      rw [hprod_eq, ← pow_mul]
      calc (-(4 : ℝ)⁻¹ * Real.logb 2 (299 / 100 : ℝ)) ^ 24
          = |-(4 : ℝ)⁻¹ * Real.logb 2 (299 / 100 : ℝ)| ^ 24 := by
            have h24 : (24 : ℕ) = 2 * 12 := rfl
            rw [h24, pow_mul, pow_mul, sq_abs]
        _ ≤ (1 / 2 : ℝ) ^ 24 := pow_le_pow_left₀ (abs_nonneg _) habs 24
    calc 21 * (∏ i : Fin 3, -(q i)⁻¹ * Real.logb 2 (299 / 100 : ℝ)) ^ (2 ^ 3)
        ≤ 21 * (1 / 2 : ℝ) ^ 24 := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ < 2 / 25 := by norm_num
  · rw [hy_eq, diagMultConcaveInv_def, hC33, hjoint, Nat.cast_ofNat]
    have hsumq : ∑ i : Fin 3, q i = 12 := by rw [Fin.sum_univ_three]; norm_num [q]
    have hsub : (3 : ℝ) - 1 / 100 = 299 / 100 := by norm_num
    rw [hsumq, hsub]
    have hlog_pos : 0 < Real.log (299 / 100 : ℝ) := Real.log_pos (by norm_num)
    have hlog_le : Real.log (299 / 100 : ℝ) ≤ 199 / 100 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 299 / 100)
      linarith
    have hpow_le : (-(Real.log (299 / 100 : ℝ) / 12)) ^ (2 ^ 3) ≤ (1 / 6 : ℝ) ^ 8 := by
      have h8 : (2 ^ 3 : ℕ) = 2 * 4 := rfl
      rw [h8, pow_mul, neg_sq, ← pow_mul]
      refine pow_le_pow_left₀ (div_nonneg hlog_pos.le (by norm_num)) ?_ 8
      linarith
    calc 21 * (-(Real.log (299 / 100 : ℝ) / 12)) ^ (2 ^ 3)
        ≤ 21 * (1 / 6 : ℝ) ^ 8 := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
      _ < 2 / 25 := by norm_num

/-- **Refutation of `Theorem 3` (`sn-article.tex`, `L1158`, `(6) < (4)` at `L374`)**: on a
non-degenerate 3-player game and strategy satisfying `ParamConditions 3 3 ε δ q`, concave monotone
`ψ`, `SingleCoordAmplification`, and `AmplificationSystemOne`, `(6) = E[μ]` strictly exceeds BOTH
`ineqFourRhs` (injective tuples) and `ineqFourRhsAdj` (adjacent-distinct tuples). -/
theorem not_main_theorem3 :
    ∃ (G : MultiplayerGame.{0, 0} 3) (S : QuantumStrategy G)
      (ε δ q : Fin 3 → ℝ) (ψ : Fin 3 → ℝ → ℝ),
      ParamConditions 3 3 ε δ q ∧
      (∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i)) ∧
      (∀ i, MonotoneOn (ψ i) (Set.Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t) ∧
      (∀ i, 0 < ψ i 1) ∧
      SingleCoordAmplification G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) ∧
      AmplificationSystemOne G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) ∧
      ineqFourRhs 3 3 ε δ < multJointExp G.dist (quantumCondWinProb G S) ∧
      ineqFourRhsAdj 3 3 ε δ < multJointExp G.dist (quantumCondWinProb G S) := by
  let r : Fin 3 → ℝ := fun _ ↦ 1 / 10
  have hr0 : ∀ i, 0 ≤ r i := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i, r i ≤ 1 := fun _ ↦ by norm_num [r]
  let G := singlePointGame r hr0 hr1
  let S : QuantumStrategy G := deterministicStrategy G (fun _ _ ↦ 0)
  let ε : Fin 3 → ℝ := ![1 / 50, 3 / 100, 1 / 25]
  let δ : Fin 3 → ℝ := ![1 / 10 ^ 8, 2 / 10 ^ 8, 3 / 10 ^ 8]
  let cB : ℝ := 2 / 10 ^ 16
  let q : Fin 3 → ℝ := fun _ ↦ 1 / 10 ^ 50
  let ψ : Fin 3 → ℝ → ℝ := fun _ t ↦ min (t / cB) 1
  have hcB_pos : 0 < cB := by norm_num [cB]
  have hcB_le1 : cB ≤ 1 := by norm_num [cB]
  have hparam : ParamConditions 3 3 ε δ q := by
    refine paramConditions_fin3_mono ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
      norm_num [ε, δ, q]
  have hsys := singlePointGame_amplification_systems (by norm_num : (0 : ℝ) ≤ 1 / 10)
    (by norm_num : (1 / 10 : ℝ) ≤ 1) ε δ hparam.delta_pos hparam.delta_le_one ψ
    (fun _ ↦ by dsimp [ψ]; rw [zero_div, min_eq_left zero_le_one])
    (fun _ ↦ monotoneOn_min_linear hcB_pos)
    (fun _ t ht ↦ le_min (div_nonneg ht.1 hcB_pos.le) zero_le_one)
    (fun _ _ _ ↦ min_le_right _ 1)
    (fun i ↦ by
      have hge : cB ≤ ∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1 := by
        rw [Fin.prod_univ_three]; fin_cases i <;> norm_num [δ, cB]
      dsimp only [ψ]
      rw [min_eq_right ((one_le_div hcB_pos).mpr hge)])
    (fun i ↦ by fin_cases i <;> norm_num [ε]) S
  have hLHS : multJointExp G.dist (quantumCondWinProb G S) = 1 / 1000 := by
    rw [multJointExp_def]
    have hterm : ∀ q0 : Fin 3 → Fin 2,
        (prodPMF G.dist q0).toReal * quantumCondWinProb G S q0 =
          if q0 = 0 then 1 / 1000 else 0 := by
      intro q0
      rw [quantumCondWinProb_deterministicStrategy]
      by_cases hq0 : q0 = 0
      · subst hq0
        have hpred : G.pred 0 (fun _ ↦ 0) = true := by simp [G]; rfl
        rw [ite_eq_left rfl, ite_eq_left hpred, mul_one, singlePointGame_dist_zero]
        norm_num [r]
      · have hpred : G.pred q0 (fun _ ↦ 0) = false := by simp [G, hq0]
        rw [ite_eq_right hq0, hpred]
        simp
    simp_rw [hterm]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  have heps_sum_le (t : Fin 3 → Fin 3) : ∑ r : Fin 3, ε (t r) ≤ 3 / 25 := by
    rw [Fin.sum_univ_three]
    have hle (x : Fin 3) : ε x ≤ 1 / 25 := by fin_cases x <;> norm_num [ε]
    linarith [hle (t 0), hle (t 1), hle (t 2)]
  have hdelta_sum_le (t : Fin 3 → Fin 3) : ∑ r : Fin 3, δ (t r) ≤ 9 / 10 ^ 8 := by
    rw [Fin.sum_univ_three]
    have hle (x : Fin 3) : δ x ≤ 3 / 10 ^ 8 := by fin_cases x <;> norm_num [δ]
    linarith [hle (t 0), hle (t 1), hle (t 2)]
  have hineq4 : ineqFourRhs 3 3 ε δ < 1 / 1000 := by
    rw [ineqFourRhs_def]
    let T := Finset.univ.filter fun t : Fin 3 → Fin 3 ↦ Function.Injective t
    have hcard : T.card = 6 := by decide
    have hprod_le : T.prod (fun t ↦ ∑ r : Fin 3, ε (t r)) ≤ (3 / 25 : ℝ) ^ 6 := by
      calc T.prod (fun t ↦ ∑ r : Fin 3, ε (t r))
          ≤ T.prod (fun _ ↦ (3 / 25 : ℝ)) :=
            Finset.prod_le_prod₀ (fun t _ ↦ Finset.sum_nonneg fun r _ ↦ (hparam.eps_pos _).le)
              fun t _ ↦ heps_sum_le t
        _ = (3 / 25 : ℝ) ^ T.card := Finset.prod_const _
        _ = (3 / 25 : ℝ) ^ 6 := by rw [hcard]
    have hsum_le : T.sum (fun t ↦ ∑ r : Fin 3, δ (t r)) ≤ 6 * (9 / 10 ^ 8 : ℝ) := by
      calc T.sum (fun t ↦ ∑ r : Fin 3, δ (t r))
          ≤ T.sum (fun _ ↦ (9 / 10 ^ 8 : ℝ)) := Finset.sum_le_sum fun t _ ↦ hdelta_sum_le t
        _ = (T.card : ℝ) * (9 / 10 ^ 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 6 * (9 / 10 ^ 8 : ℝ) := by rw [hcard]; norm_num
    change T.prod (fun t ↦ ∑ r : Fin 3, ε (t r)) + T.sum (fun t ↦ ∑ r : Fin 3, δ (t r)) < 1 / 1000
    norm_num at hprod_le hsum_le
    linarith
  have hineq4adj : ineqFourRhsAdj 3 3 ε δ < 1 / 1000 := by
    rw [ineqFourRhsAdj_def]
    let T := Finset.univ.filter fun t : Fin 3 → Fin 3 ↦
      ∀ r : Fin 3, (h : r.1 + 1 < 3) → t r ≠ t ⟨r.1 + 1, h⟩
    have hcard : T.card = 12 := by decide
    have hprod_le : T.prod (fun t ↦ ∑ r : Fin 3, ε (t r)) ≤ (3 / 25 : ℝ) ^ 12 := by
      calc T.prod (fun t ↦ ∑ r : Fin 3, ε (t r))
          ≤ T.prod (fun _ ↦ (3 / 25 : ℝ)) :=
            Finset.prod_le_prod₀ (fun t _ ↦ Finset.sum_nonneg fun r _ ↦ (hparam.eps_pos _).le)
              fun t _ ↦ heps_sum_le t
        _ = (3 / 25 : ℝ) ^ T.card := Finset.prod_const _
        _ = (3 / 25 : ℝ) ^ 12 := by rw [hcard]
    have hsum_le : T.sum (fun t ↦ ∑ r : Fin 3, δ (t r)) ≤ 12 * (9 / 10 ^ 8 : ℝ) := by
      calc T.sum (fun t ↦ ∑ r : Fin 3, δ (t r))
          ≤ T.sum (fun _ ↦ (9 / 10 ^ 8 : ℝ)) := Finset.sum_le_sum fun t _ ↦ hdelta_sum_le t
        _ = (T.card : ℝ) * (9 / 10 ^ 8 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = 12 * (9 / 10 ^ 8 : ℝ) := by rw [hcard]; norm_num
    change T.prod (fun t ↦ ∑ r : Fin 3, ε (t r)) + T.sum (fun t ↦ ∑ r : Fin 3, δ (t r)) < 1 / 1000
    norm_num at hprod_le hsum_le
    linarith
  refine ⟨G, S, ε, δ, q, ψ, hparam,
    fun _ ↦ concaveOn_min_linear,
    fun _ ↦ monotoneOn_min_linear hcB_pos,
    fun _ t ht ↦ le_min (div_nonneg ht.1 hcB_pos.le) zero_le_one,
    fun _ ↦ by dsimp [ψ]; rw [min_eq_right ((one_le_div hcB_pos).mpr hcB_le1)]; exact zero_lt_one,
    hsys.1, hsys.2, ?_, ?_⟩
  · rwa [hLHS]
  · rwa [hLHS]

/-- **Refutation of `Corollary 2` (`sn-article.tex`, `L1164`, `(6) < (5)` at `L377`)**: on a
non-degenerate 3-player game and strategy satisfying `ParamConditions 3 3 ε δ q`,
`SingleCoordAmplification`, and `AmplificationSystemOne` with `ψ_i = id`, `(6) = E[μ] = 1 / 4`
strictly exceeds `ineqFiveRhs 3 3 ε δ ≤ (1 / 2) ^ 27`. -/
theorem not_main_corollary2 :
    ∃ (G : MultiplayerGame.{0, 0} 3) (S : QuantumStrategy G)
      (ε δ q : Fin 3 → ℝ) (ψ : Fin 3 → ℝ → ℝ),
      ParamConditions 3 3 ε δ q ∧
      (∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i)) ∧
      (∀ i, MonotoneOn (ψ i) (Set.Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t) ∧
      (∀ i, 0 < ψ i 1) ∧
      SingleCoordAmplification G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) ∧
      AmplificationSystemOne G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) ∧
      ineqFiveRhs 3 3 ε δ < multJointExp G.dist (quantumCondWinProb G S) := by
  let p : Fin 3 → PMF (Fin 2) := fun _ ↦ coinPMF (1 / 2) (by norm_num) (by norm_num)
  let G := constProbGame p
  let S : QuantumStrategy G := constProbStrategy p (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  let ε : Fin 3 → ℝ := ![1 / 2, 11 / 20, 3 / 5]
  let δ : Fin 3 → ℝ := ![7 / 10, 3 / 4, 4 / 5]
  let q : Fin 3 → ℝ := fun _ ↦ 1 / 100
  let ψ : Fin 3 → ℝ → ℝ := fun _ t ↦ t
  have hparam : ParamConditions 3 3 ε δ q := by
    refine paramConditions_fin3_mono ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
      norm_num [ε, δ, q]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt : Real.sqrt 3 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hamp := constProb_amplification_systems p (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    ε δ hparam.delta_pos hparam.delta_le_one (1 / 2) (21 / 40) (by norm_num) (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num [ε])
    (fun i ↦ by rw [Fin.prod_univ_three]; fin_cases i <;> norm_num [δ])
    (by norm_num) (by rw [← div_eq_inv_mul, le_div_iff₀ hsqrt3_pos]; nlinarith)
  have hμ : ∀ q0 : ∀ i, G.Q i, quantumCondWinProb G S q0 = 1 / 4 :=
    quantumCondWinProb_constProbStrategy p (by norm_num) (by norm_num)
  have hineq5 : ineqFiveRhs 3 3 ε δ ≤ (1 / 2 : ℝ) ^ 27 := by
    rw [ineqFiveRhs_def]
    refine Finset.sup'_le _ _ fun t _ ↦ ?_
    split_ifs
    · have hfac (r₁ r₂ : Fin 3) : δ (t r₁) * ε (t r₂) ≤ 1 / 2 := by
        have h1 : δ (t r₁) ≤ 4 / 5 := by
          generalize t r₁ = x; fin_cases x <;> norm_num [δ]
        have h2 : ε (t r₂) ≤ 3 / 5 := by
          generalize t r₂ = x; fin_cases x <;> norm_num [ε]
        have h1nn : 0 ≤ δ (t r₁) := (hparam.delta_pos _).le
        have h2nn : 0 ≤ ε (t r₂) := (hparam.eps_pos _).le
        nlinarith
      have hinner_prod (r₁ : Fin 3) : ∏ r₂ : Fin 3, δ (t r₁) * ε (t r₂) ≤ (1 / 2 : ℝ) ^ 3 := by
        calc ∏ r₂ : Fin 3, δ (t r₁) * ε (t r₂)
            ≤ ∏ _r₂ : Fin 3, (1 / 2 : ℝ) :=
              Finset.prod_le_prod₀
                (fun r₂ _ ↦ mul_nonneg (hparam.delta_pos _).le (hparam.eps_pos _).le)
                fun r₂ _ ↦ hfac r₁ r₂
          _ = (1 / 2 : ℝ) ^ 3 := by simp
      have houter_prod :
          (∏ r₁ : Fin 3, ∏ r₂ : Fin 3, δ (t r₁) * ε (t r₂)) ≤ (1 / 2 : ℝ) ^ 9 := by
        calc ∏ r₁ : Fin 3, ∏ r₂ : Fin 3, δ (t r₁) * ε (t r₂)
            ≤ ∏ _r₁ : Fin 3, (1 / 2 : ℝ) ^ 3 :=
              Finset.prod_le_prod₀
                (fun r₁ _ ↦ Finset.prod_nonneg fun r₂ _ ↦
                  mul_nonneg (hparam.delta_pos _).le (hparam.eps_pos _).le)
                fun r₁ _ ↦ hinner_prod r₁
          _ = (1 / 2 : ℝ) ^ 9 := by simp; norm_num
      have houter_nn : 0 ≤ ∏ r₁ : Fin 3, ∏ r₂ : Fin 3, δ (t r₁) * ε (t r₂) :=
        Finset.prod_nonneg fun r₁ _ ↦ Finset.prod_nonneg fun r₂ _ ↦
          mul_nonneg (hparam.delta_pos _).le (hparam.eps_pos _).le
      calc (∏ r₁ : Fin 3, ∏ r₂ : Fin 3, δ (t r₁) * ε (t r₂)) ^ 3
          ≤ ((1 / 2 : ℝ) ^ 9) ^ 3 := pow_le_pow_left₀ houter_nn houter_prod 3
        _ = (1 / 2 : ℝ) ^ 27 := by norm_num
    · positivity
  have hjoint : multJointExp G.dist (quantumCondWinProb G S) = 1 / 4 := by
    rw [funext hμ]
    exact multJointExp_const G.dist (1 / 4)
  refine ⟨G, S, ε, δ, q, ψ, hparam,
    fun _ ↦ concaveOn_id (convex_Icc 0 1),
    fun _ _ _ _ _ hxy ↦ hxy,
    fun _ _ ht ↦ ht.1,
    fun _ ↦ zero_lt_one, hamp.1, hamp.2, ?_⟩
  rw [hjoint]
  norm_num at hineq5 ⊢
  linarith

/-- **Refutation of `Corollary 3` (`sn-article.tex`, `L1169`, `(1)` at `L203–214`)**:
`ParamConditions` and normalized concave monotone `ψ` (`ψ_i = id`) do not imply
`AmplificationSystemOne`. -/
theorem not_main_corollary3 :
    ∃ (G : MultiplayerGame.{0, 0} 3) (S : QuantumStrategy G)
      (ε δ q : Fin 3 → ℝ) (ψ : Fin 3 → ℝ → ℝ),
      ParamConditions 3 3 ε δ q ∧
      (∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i)) ∧
      (∀ i, MonotoneOn (ψ i) (Set.Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t) ∧
      (∀ i, 0 < ψ i 1) ∧
      ¬ AmplificationSystemOne G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) := by
  let p : Fin 3 → PMF (Fin 2) := fun _ ↦ coinPMF (1 / 2) (by norm_num) (by norm_num)
  let G := constProbGame p
  let S : QuantumStrategy G := constProbStrategy p (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
  let ε : Fin 3 → ℝ := ![1 / 10, 1 / 5, 3 / 10]
  let δ : Fin 3 → ℝ := ![2 / 5, 1 / 2, 3 / 5]
  let q : Fin 3 → ℝ := fun _ ↦ 1 / 100
  let ψ : Fin 3 → ℝ → ℝ := fun _ t ↦ t
  have hparam : ParamConditions 3 3 ε δ q := by
    refine paramConditions_fin3_mono ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
      norm_num [ε, δ, q]
  refine ⟨G, S, ε, δ, q, ψ, hparam,
    fun _ ↦ concaveOn_id (convex_Icc 0 1),
    fun _ _ _ _ _ hxy ↦ hxy,
    fun _ _ ht ↦ ht.1,
    fun _ ↦ zero_lt_one, fun hsys ↦ ?_⟩
  rw [amplificationSystemOne_iff] at hsys
  let idx : Fin 2 → Fin 3 := fun r ↦ ⟨r.1, by omega⟩
  have hinj : Function.Injective idx := fun a b hab ↦
    Fin.ext (by simpa [idx] using congr_arg Fin.val hab)
  have h2 := hsys (k := 2) (by norm_num) (by norm_num) idx hinj
  have hμ : quantumCondWinProb G S = fun _ ↦ 1 :=
    funext (quantumCondWinProb_constProbStrategy p (by norm_num) (by norm_num))
  have hinner : ∀ (i : Fin 3) (qo : OtherTypes G.Q i),
      coordInnerExp G.dist i (quantumCondWinProb G S) qo = 1 := by
    intro i qo
    rw [hμ]
    exact coordInnerExp_const G.dist i 1 qo
  simp_rw [hinner] at h2
  dsimp only [ψ] at h2
  rw [Finset.prod_const_one, multJointExp_const, Fin.sum_univ_two] at h2
  have hrhs_le :
      (Real.sqrt (2 : ℝ))⁻¹ *
          (ε ⟨(idx 0).1, by omega⟩ *
              (∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 0 → l.1 ≠ (idx s).1 then δ l else 1) +
            ε ⟨(idx 1).1, by omega⟩ *
              (∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 1 → l.1 ≠ (idx s).1 then δ l else 1)) ≤
        (Real.sqrt 2)⁻¹ * (3 / 10) := by
    have h1 : ε ⟨(idx 0).1, by omega⟩ *
        (∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 0 → l.1 ≠ (idx s).1 then δ l else 1) ≤ 1 / 10 := by
      have hp :
          (∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 0 → l.1 ≠ (idx s).1 then δ l else 1) ≤ 1 :=
        Finset.prod_le_one₀ (fun l _ ↦ by split_ifs <;> linarith [hparam.delta_pos l])
          (fun l _ ↦ by split_ifs <;> linarith [hparam.delta_le_one l])
      have he0 : ε ⟨(idx 0).1, by omega⟩ = 1 / 10 := by norm_num [ε, idx]
      rw [he0]
      linarith
    have h2' : ε ⟨(idx 1).1, by omega⟩ *
        (∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 1 → l.1 ≠ (idx s).1 then δ l else 1) ≤ 1 / 5 := by
      have hp :
          (∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 1 → l.1 ≠ (idx s).1 then δ l else 1) ≤ 1 :=
        Finset.prod_le_one₀ (fun l _ ↦ by split_ifs <;> linarith [hparam.delta_pos l])
          (fun l _ ↦ by split_ifs <;> linarith [hparam.delta_le_one l])
      have he1 : ε ⟨(idx 1).1, by omega⟩ = 1 / 5 := by norm_num [ε, idx]
      rw [he1]
      linarith
    refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hsqrt2_gt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrhs_lt1 : (Real.sqrt 2)⁻¹ * (3 / 10 : ℝ) < 1 := by
    rw [← div_eq_inv_mul, div_lt_one hsqrt2_pos]
    linarith
  have hcon : (1 : ℝ) ≤ (Real.sqrt 2)⁻¹ * (3 / 10) := le_trans (by simpa using h2) hrhs_le
  linarith

/-- **Refutation of `Corollary 3` even under `SingleCoordAmplification` for unnormalized `ψ_i`**:
because `(1)` equates a `k`-fold product of `ψ` on the LHS with a linear sum in `ψ` on the RHS,
scaling `ψ_i(t) = 10 * t` preserves `SingleCoordAmplification` while violating `(1)`. -/
theorem not_main_corollary3_with_singleCoord_unbounded :
    ∃ (G : MultiplayerGame.{0, 0} 3) (S : QuantumStrategy G)
      (ε δ q : Fin 3 → ℝ) (ψ : Fin 3 → ℝ → ℝ),
      ParamConditions 3 3 ε δ q ∧
      (∀ i, ConcaveOn ℝ (Set.Icc 0 1) (ψ i)) ∧
      (∀ i, MonotoneOn (ψ i) (Set.Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Set.Icc 0 1, 0 ≤ ψ i t) ∧
      (∀ i, 0 < ψ i 1) ∧
      SingleCoordAmplification G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) ∧
      ¬ AmplificationSystemOne G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) := by
  let p : Fin 3 → PMF (Fin 2) := fun _ ↦ coinPMF (1 / 2) (by norm_num) (by norm_num)
  let G := constProbGame p
  let S : QuantumStrategy G := constProbStrategy p (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  let ε : Fin 3 → ℝ := ![4 / 5, 17 / 20, 9 / 10]
  let δ : Fin 3 → ℝ := ![91 / 100, 92 / 100, 93 / 100]
  let q : Fin 3 → ℝ := fun _ ↦ 1 / 1000
  let ψ : Fin 3 → ℝ → ℝ := fun _ t ↦ 10 * t
  have hparam : ParamConditions 3 3 ε δ q := by
    refine paramConditions_fin3_mono ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun _ ↦ ?_) (fun _ ↦ ?_) <;>
      norm_num [ε, δ, q]
  have hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun t ↦ 10 * t) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith
  have hμ : quantumCondWinProb G S = fun _ ↦ 1 / 2 :=
    funext (quantumCondWinProb_constProbStrategy p (by norm_num) (by norm_num))
  have hinner : ∀ (i : Fin 3) (qo : OtherTypes G.Q i),
      coordInnerExp G.dist i (quantumCondWinProb G S) qo = 1 / 2 := by
    intro i qo
    rw [hμ]
    exact coordInnerExp_const G.dist i (1 / 2) qo
  have hsingle : SingleCoordAmplification G.dist (quantumCondWinProb G S) ψ ε δ (le_refl 3) := by
    rw [singleCoordAmplification_iff]
    intro i
    simp_rw [hinner]
    dsimp only [ψ]
    rw [multJointExp_const]
    have hprod : (8372 / 10000 : ℝ) ≤ ∏ j : Fin 3, if j.1 ≠ i.1 then δ j else 1 := by
      rw [Fin.prod_univ_three]
      fin_cases i <;> norm_num [δ]
    have heps : (4 / 5 : ℝ) ≤ ε ⟨i.1, i.2⟩ := by fin_cases i <;> norm_num [ε]
    nlinarith
  refine ⟨G, S, ε, δ, q, ψ, hparam,
    fun _ ↦ hconc,
    fun _ _ _ _ _ hxy ↦ by linarith,
    fun _ _ ht ↦ by dsimp [ψ]; linarith [ht.1],
    fun _ ↦ by norm_num [ψ], hsingle, fun hsys ↦ ?_⟩
  rw [amplificationSystemOne_iff] at hsys
  let idx : Fin 2 → Fin 3 := fun r ↦ ⟨r.1, by omega⟩
  have hinj : Function.Injective idx := fun a b hab ↦
    Fin.ext (by simpa [idx] using congr_arg Fin.val hab)
  have h2 := hsys (k := 2) (by norm_num) (by norm_num) idx hinj
  simp_rw [hinner] at h2
  dsimp only [ψ] at h2
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, multJointExp_const,
    Fin.sum_univ_two] at h2
  have hLHS : (10 * (1 / 2 : ℝ)) ^ 2 = 25 := by norm_num
  have hrhs_le :
      (Real.sqrt (2 : ℝ))⁻¹ *
          (ε ⟨(idx 0).1, by omega⟩ * (10 *
              ∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 0 → l.1 ≠ (idx s).1 then δ l else 1) +
            ε ⟨(idx 1).1, by omega⟩ * (10 *
              ∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 1 → l.1 ≠ (idx s).1 then δ l else 1)) ≤
        (Real.sqrt 2)⁻¹ * 20 := by
    have h1 : ε ⟨(idx 0).1, by omega⟩ * (10 *
        ∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 0 → l.1 ≠ (idx s).1 then δ l else 1) ≤ 10 := by
      have hp :
          (∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 0 → l.1 ≠ (idx s).1 then δ l else 1) ≤ 1 :=
        Finset.prod_le_one₀ (fun l _ ↦ by split_ifs <;> linarith [hparam.delta_pos l])
          (fun l _ ↦ by split_ifs <;> linarith [hparam.delta_le_one l])
      have hp_nn : 0 ≤ ∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 0 → l.1 ≠ (idx s).1 then δ l else 1 :=
        Finset.prod_nonneg fun l _ ↦ by split_ifs <;> linarith [hparam.delta_pos l]
      have he0 : ε ⟨(idx 0).1, by omega⟩ ≤ 1 := hparam.eps_le_one _
      nlinarith
    have h2' : ε ⟨(idx 1).1, by omega⟩ * (10 *
        ∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 1 → l.1 ≠ (idx s).1 then δ l else 1) ≤ 10 := by
      have hp :
          (∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 1 → l.1 ≠ (idx s).1 then δ l else 1) ≤ 1 :=
        Finset.prod_le_one₀ (fun l _ ↦ by split_ifs <;> linarith [hparam.delta_pos l])
          (fun l _ ↦ by split_ifs <;> linarith [hparam.delta_le_one l])
      have hp_nn : 0 ≤ ∏ l : Fin 3, if ∀ s : Fin 2, s ≤ 1 → l.1 ≠ (idx s).1 then δ l else 1 :=
        Finset.prod_nonneg fun l _ ↦ by split_ifs <;> linarith [hparam.delta_pos l]
      have he1 : ε ⟨(idx 1).1, by omega⟩ ≤ 1 := hparam.eps_le_one _
      nlinarith
    refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hsqrt2_gt : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrhs_lt : (Real.sqrt 2)⁻¹ * (20 : ℝ) < 25 := by
    rw [← div_eq_inv_mul, div_lt_iff₀ hsqrt2_pos]
    linarith
  rw [hLHS] at h2
  linarith

end RemainingRefutations

end Papers.arxiv_2605_08259

end
