module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.MeasurableLearners

import Mathlib.Analysis.MeanInequalities
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Minimax Regret Bounds (`prop:minimax`)

Formalization of Proposition `prop:minimax` (`minimaxRegret_lt_one`, `minimaxRegret_ge_one`) from
`arXiv:2610.36097v1` (`olo_paper_protocol.tex:127-136`, `olo_paper_p_dependence.tex:14-75`),
under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

section MinimaxHelpers

private def zeroAdversary (d : ℕ) : Adversary d :=
  obliviousAdversary d (PMF.pure ()) (fun _ _ ↦ 0)

private lemma zeroAdversary_admissible {d : ℕ} {p : ℝ} (hp : 1 < p) (T : ℕ)
    {Hbar Deltabar : ℝ} (hH : 0 ≤ Hbar) (hΔ : 0 ≤ Deltabar) :
    AdmissibleAdversary d p T Hbar Deltabar (zeroAdversary d) := by
  rw [AdmissibleAdversary_def]
  intro L ωL ωA θ
  have hθ : ∀ t, θ t = 0 := fun t ↦ by
    let u : Unit := ωA
    exact coupledLoss_oblivious L (PMF.pure ()) (fun _ _ ↦ 0) ωL u t
  refine ⟨fun t _ ↦ by rw [hθ t, supportFun_zero hp]; exact zero_le_one, ?_, ?_⟩
  · rw [cumLossNorm_apply]
    simp [hθ, supportFun_zero hp, hH]
  · rw [slack_apply, cumLossNorm_apply, negCumLoss_apply]
    simp [hθ, supportFun_zero hp, hΔ]

private lemma expectedCoupledRegret_zeroAdversary {d : ℕ} {p : ℝ} (hp : 1 < p) (T : ℕ)
    (L : RandomizedCausalLearner d (lpBall d p)) :
    expectedCoupledRegret p T L (zeroAdversary d) = 0 := by
  rw [zeroAdversary, expectedCoupledRegret_oblivious hp T L (PMF.pure ()) (fun _ _ ↦ 0)
    (fun _ _ _ ↦ by rw [supportFun_zero hp]; exact zero_le_one)]
  have h0 : negCumLoss (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin d))) T = 0 := by
    rw [negCumLoss_apply]; simp
  simp [regret_apply, h0, supportFun_zero hp]

private lemma minimax_sets_bounded {d : ℕ} {p : ℝ} (hp : 1 < p) (T : ℕ)
    {Hbar Deltabar : ℝ} (hH : 0 ≤ Hbar) (hΔ : 0 ≤ Deltabar)
    (L : RandomizedCausalLearner d (lpBall d p)) :
    {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
        expectedCoupledRegret p T L A = v}.Nonempty ∧
    BddAbove {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
        expectedCoupledRegret p T L A = v} ∧
    0 ≤ sSup {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
        expectedCoupledRegret p T L A = v} := by
  let S : Set ℝ := {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
    expectedCoupledRegret p T L A = v}
  have h0_mem : (0 : ℝ) ∈ S :=
    ⟨zeroAdversary d, zeroAdversary_admissible hp T hH hΔ,
      expectedCoupledRegret_zeroAdversary hp T L⟩
  have hne : S.Nonempty := ⟨0, h0_mem⟩
  have hbdd : BddAbove S := by
    refine ⟨2 * (T : ℝ), ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    rw [AdmissibleAdversary_def] at hA
    have hint := regret_coupled_integrable hp T L A fun ωL ωA t ht ↦ (hA L ωL ωA).1 t ht
    have hpt : ∀ q : L.Ω × A.Ω,
        regret p (coupledAction L A q.1 q.2) (coupledLoss L A q.1 q.2) T ≤ 2 * (T : ℝ) := fun q ↦ by
      have hterm : ∀ t ∈ Finset.range T,
          ⟪coupledAction L A q.1 q.2 t, coupledLoss L A q.1 q.2 t⟫_ℝ ≤ 1 := fun t ht ↦
        (inner_le_supportFun_of_mem_lpBall hp (coupledAction_mem L A q.1 q.2 t)).trans
          ((hA L q.1 q.2).1 t (Finset.mem_range.1 ht))
      have hY : supportFun p (negCumLoss (coupledLoss L A q.1 q.2) T) ≤ (T : ℝ) := by
        have htri : ∀ k : ℕ, supportFun p (negCumLoss (coupledLoss L A q.1 q.2) k) ≤
            cumLossNorm p (coupledLoss L A q.1 q.2) k := fun k ↦ by
          induction k with
          | zero => simp [negCumLoss_zero, cumLossNorm_zero, supportFun_zero hp]
          | succ m ih =>
            rw [negCumLoss_succ, sub_eq_add_neg, cumLossNorm_succ]
            exact (supportFun_add_le hp _ _).trans (by rw [supportFun_neg]; linarith)
        refine (htri T).trans ?_
        rw [cumLossNorm_apply]
        calc ∑ t ∈ Finset.range T, supportFun p (coupledLoss L A q.1 q.2 t)
            ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum fun t ht ↦
              (hA L q.1 q.2).1 t (Finset.mem_range.1 ht)
          _ = (T : ℝ) := by simp
      rw [regret_apply]
      calc (∑ t ∈ Finset.range T, ⟪coupledAction L A q.1 q.2 t, coupledLoss L A q.1 q.2 t⟫_ℝ) +
            supportFun p (negCumLoss (coupledLoss L A q.1 q.2) T)
          ≤ (∑ _t ∈ Finset.range T, (1 : ℝ)) + (T : ℝ) :=
            add_le_add (Finset.sum_le_sum hterm) hY
        _ = 2 * (T : ℝ) := by simp; ring
    have hle := MeasureTheory.integral_mono hint (integrable_const (2 * (T : ℝ))) hpt
    rw [expectedCoupledRegret_apply]
    exact hle.trans_eq (by rw [MeasureTheory.integral_const, probReal_univ, one_smul])
  exact ⟨hne, hbdd, le_csSup hbdd h0_mem⟩

private lemma unitCoord_supportFun {d : ℕ} {p : ℝ} (hp : 1 < p) (i : Fin d) :
    supportFun p (WithLp.toLp 2 (Pi.single i (1 : ℝ))) = 1 := by
  have hr : 0 < dualExp p := (dualExp_holderConjugate hp).symm.pos
  rw [supportFun_apply, Convex.lpVecNorm_apply, WithLp.ofLp_toLp]
  have hsum : ∑ j : Fin d, |Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) j| ^ dualExp p = 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : |Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) i| ^ dualExp p = 1 := by
      simp [Pi.single_eq_same]
    have hrest : ∑ j ∈ Finset.univ.erase i,
        |Pi.single (M := fun _ : Fin d ↦ ℝ) i (1 : ℝ) j| ^ dualExp p = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj), Real.zero_rpow hr.ne']
    linarith
  rw [hsum, Real.one_rpow]

private noncomputable def uniformFintypePMF (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel]
    · exact Nat.cast_ne_zero.2 Fintype.card_pos.ne'
    · exact ENNReal.natCast_ne_top _)

private lemma uniformFintypePMF_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    uniformFintypePMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ a

private lemma oneStepSign_minimax_lower {d : ℕ} {p : ℝ} {T : ℕ} {Hbar Deltabar m : ℝ}
    (hd : 1 ≤ d) (hp : 1 < p) (hT : 1 ≤ T)
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hmH : m ≤ Hbar) (hΔ0 : 0 ≤ Deltabar)
    (L : RandomizedCausalLearner d (lpBall d p)) :
    m ≤ sSup {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
      expectedCoupledRegret p T L A = v} := by
  let e0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single ⟨0, hd⟩ (1 : ℝ))
  have he0 : supportFun p e0 = 1 := unitCoord_supportFun hp ⟨0, hd⟩
  let loss : Bool → ℕ → EuclideanSpace ℝ (Fin d) :=
    fun b t ↦ if t = 0 then (if b then m else -m) • e0 else 0
  let A1 := obliviousAdversary d (uniformFintypePMF Bool) loss
  have hT_eq : Finset.range T = insert 0 ((Finset.range T).erase 0) :=
    (Finset.insert_erase (Finset.mem_range.2 hT)).symm
  have hbd_loss : ∀ b, ∀ t < T, supportFun p (loss b t) ≤ 1 := fun b t _ ↦ by
    dsimp [loss]; split_ifs
    · rw [supportFun_smul hp, he0, mul_one, abs_of_nonneg hm0]; exact hm1
    · rw [supportFun_smul hp, he0, mul_one, abs_neg, abs_of_nonneg hm0]; exact hm1
    · rw [supportFun_zero hp]; exact zero_le_one
  have hA1_adm : AdmissibleAdversary d p T Hbar Deltabar A1 := by
    rw [AdmissibleAdversary_def]
    intro L' ωL ωA θ
    let ωb : Bool := ωA
    have hθ_eq : θ = loss ωb :=
      funext fun t ↦ coupledLoss_oblivious L' (uniformFintypePMF Bool) loss ωL ωb t
    have hcum : cumLossNorm p θ T = m := by
      rw [cumLossNorm_apply, hT_eq, Finset.sum_insert (Finset.notMem_erase 0 _)]
      have hrest : ∑ t ∈ (Finset.range T).erase 0, supportFun p (θ t) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          rw [hθ_eq]; simp [loss, Finset.ne_of_mem_erase ht, supportFun_zero hp]
      rw [hrest, add_zero, hθ_eq]
      dsimp [loss]; split_ifs
      · rw [supportFun_smul hp, he0, mul_one, abs_of_nonneg hm0]
      · rw [supportFun_smul hp, he0, mul_one, abs_neg, abs_of_nonneg hm0]
    have hY_eq : negCumLoss θ T = -((if ωb then m else -m) • e0) := by
      rw [negCumLoss_apply, hT_eq, Finset.sum_insert (Finset.notMem_erase 0 _)]
      have hrest : ∑ t ∈ (Finset.range T).erase 0, θ t = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by rw [hθ_eq]; simp [loss, Finset.ne_of_mem_erase ht]
      rw [hrest, add_zero, hθ_eq]
      simp [loss]
    have hsupY : supportFun p (negCumLoss θ T) = m := by
      rw [hY_eq, supportFun_neg, supportFun_smul hp, he0, mul_one]
      split_ifs <;> simp [abs_of_nonneg hm0]
    refine ⟨fun t ht ↦ by rw [hθ_eq]; exact hbd_loss ωb t ht, hcum.le.trans hmH, ?_⟩
    rw [slack_apply, hcum, hsupY, sub_self]
    exact hΔ0
  have hH0 : 0 ≤ Hbar := hm0.trans hmH
  have hsup_ge : expectedCoupledRegret p T L A1 ≤
      sSup {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
        expectedCoupledRegret p T L A = v} :=
    le_csSup (minimax_sets_bounded hp T hH0 hΔ0 L).2.1 ⟨A1, hA1_adm, rfl⟩
  have hexp : expectedCoupledRegret p T L A1 = m := by
    rw [expectedCoupledRegret_oblivious hp T L (uniformFintypePMF Bool) loss hbd_loss]
    have hsum_eq : ∀ ωL : L.Ω,
        ∑ b : Bool, (uniformFintypePMF Bool b).toReal *
          regret p (fun t ↦ L.eval ωL t (loss b)) (loss b) T = m := fun ωL ↦ by
      have hx0 : L.eval ωL 0 (loss true) = L.eval ωL 0 (loss false) := by
        rw [RandomizedCausalLearner.eval_apply, RandomizedCausalLearner.eval_apply]
        congr 1; ext i; exact i.elim0
      have hreg : ∀ b : Bool,
          regret p (fun t ↦ L.eval ωL t (loss b)) (loss b) T =
            ⟪L.eval ωL 0 (loss b), (if b then m else -m) • e0⟫_ℝ + m := fun b ↦ by
        rw [regret_apply, hT_eq, Finset.sum_insert (Finset.notMem_erase 0 _)]
        have hrest : ∑ t ∈ (Finset.range T).erase 0, ⟪L.eval ωL t (loss b), loss b t⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun t ht ↦ by simp [loss, Finset.ne_of_mem_erase ht]
        have hY : supportFun p (negCumLoss (loss b) T) = m := by
          rw [negCumLoss_apply, hT_eq, Finset.sum_insert (Finset.notMem_erase 0 _)]
          have hrestY : ∑ t ∈ (Finset.range T).erase 0, loss b t = 0 :=
            Finset.sum_eq_zero fun t ht ↦ by simp [loss, Finset.ne_of_mem_erase ht]
          rw [hrestY, add_zero, supportFun_neg]
          simp only [loss, ↓reduceIte]
          rw [supportFun_smul hp, he0, mul_one]
          split_ifs <;> simp [abs_of_nonneg hm0]
        rw [hrest, add_zero, hY]
        simp [loss]
      rw [Fintype.sum_bool, hreg true, hreg false, ← hx0]
      simp only [uniformFintypePMF_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, ↓reduceIte, Bool.false_eq_true, neg_smul, inner_neg_right]
      ring
    simp_rw [hsum_eq, MeasureTheory.integral_const, probReal_univ, one_smul]
  exact hexp.symm.trans_le hsup_ge

private def flipBoolAt {j : ℕ} (a : Fin j) (σ : Fin j → Bool) : Fin j → Bool :=
  Function.update σ a (!σ a)

private lemma flipBoolAt_involutive {j : ℕ} (a : Fin j) (σ : Fin j → Bool) :
    flipBoolAt a (flipBoolAt a σ) = σ := by
  ext k
  by_cases h : k = a
  · subst h; simp [flipBoolAt]
  · simp [flipBoolAt, h]

private lemma sum_flipBoolAt {j : ℕ} (a : Fin j) (g : (Fin j → Bool) → ℝ) :
    ∑ σ : Fin j → Bool, g (flipBoolAt a σ) = ∑ σ : Fin j → Bool, g σ :=
  Finset.sum_bij (fun σ _ ↦ flipBoolAt a σ) (fun _ _ ↦ Finset.mem_univ _)
    (fun σ₁ σ₂ _ _ h ↦ by
      have := congrArg (flipBoolAt a) h
      simpa [flipBoolAt_involutive] using this)
    (fun σ _ ↦ ⟨flipBoolAt a σ, Finset.mem_univ _, flipBoolAt_involutive a σ⟩)
    (fun _ _ ↦ rfl)

private lemma rademacher_moments {j : ℕ} (S : Finset (Fin j)) :
    let X : (Fin j → Bool) → ℝ := fun σ ↦ ∑ k ∈ S, if σ k then (1 : ℝ) else (-1 : ℝ)
    ∑ σ : Fin j → Bool, X σ ^ 2 = (2 ^ j : ℝ) * (S.card : ℝ) ∧
    ∑ σ : Fin j → Bool, X σ ^ 4 ≤ 3 * (2 ^ j : ℝ) * (S.card : ℝ) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S' ha ih =>
    let X' : (Fin j → Bool) → ℝ := fun σ ↦ ∑ k ∈ S', if σ k then (1 : ℝ) else (-1 : ℝ)
    let s : (Fin j → Bool) → ℝ := fun σ ↦ if σ a then (1 : ℝ) else (-1 : ℝ)
    have hX_eq : ∀ σ, (∑ k ∈ insert a S', if σ k then (1 : ℝ) else (-1 : ℝ)) = X' σ + s σ :=
      fun σ ↦ by rw [Finset.sum_insert ha, add_comm]
    have hX'_flip : ∀ σ, X' (flipBoolAt a σ) = X' σ := fun σ ↦ by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
      simp [flipBoolAt, hka]
    have hs_flip : ∀ σ, s (flipBoolAt a σ) = -s σ := fun σ ↦ by
      dsimp [s, flipBoolAt]; simp only [Function.update_self]; cases σ a <;> norm_num
    have hs_sq : ∀ σ, s σ ^ 2 = 1 := fun σ ↦ by dsimp [s]; split_ifs <;> norm_num
    have hs_odd : ∀ m : ℕ, ∑ σ : Fin j → Bool, X' σ ^ m * s σ = 0 := fun m ↦ by
      have hflip : ∑ σ : Fin j → Bool, X' (flipBoolAt a σ) ^ m * s (flipBoolAt a σ) =
          ∑ σ : Fin j → Bool, X' σ ^ m * s σ :=
        sum_flipBoolAt a (fun σ ↦ X' σ ^ m * s σ)
      have hneg : ∑ σ : Fin j → Bool, X' (flipBoolAt a σ) ^ m * s (flipBoolAt a σ) =
          - ∑ σ : Fin j → Bool, X' σ ^ m * s σ := by
        simp_rw [hX'_flip, hs_flip, mul_neg, Finset.sum_neg_distrib]
      linarith
    have hcard_bool : (∑ _σ : Fin j → Bool, (1 : ℝ)) = (2 ^ j : ℝ) := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have h2 : ∑ σ : Fin j → Bool, (X' σ + s σ) ^ 2 =
        (∑ σ : Fin j → Bool, X' σ ^ 2) + (2 ^ j : ℝ) := by
      have hexp : ∀ σ, (X' σ + s σ) ^ 2 = X' σ ^ 2 + 2 * (X' σ ^ 1 * s σ) + 1 := fun σ ↦ by
        have := hs_sq σ; nlinarith
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hs_odd 1, mul_zero, add_zero,
        hcard_bool]
    have h4 : ∑ σ : Fin j → Bool, (X' σ + s σ) ^ 4 =
        (∑ σ : Fin j → Bool, X' σ ^ 4) + 6 * (∑ σ : Fin j → Bool, X' σ ^ 2) + (2 ^ j : ℝ) := by
      have hexp : ∀ σ, (X' σ + s σ) ^ 4 =
          X' σ ^ 4 + 4 * (X' σ ^ 3 * s σ) + 6 * X' σ ^ 2 + 4 * (X' σ ^ 1 * s σ) + 1 :=
        fun σ ↦ by
          have h1 : s σ ^ 2 = 1 := hs_sq σ
          have h2' : s σ ^ 3 = s σ := by rw [pow_succ, h1, one_mul]
          have h3' : s σ ^ 4 = 1 := by rw [pow_succ, h2', ← sq, h1]
          linear_combination 4 * X' σ * h2' + 6 * X' σ ^ 2 * h1 + h3'
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hs_odd 3, hs_odd 1, mul_zero,
        add_zero, hcard_bool]
    obtain ⟨ih2, ih4⟩ := ih
    dsimp only at ih2 ih4
    rw [Finset.card_insert_of_notMem ha]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_congr rfl (fun σ _ ↦ congrArg (· ^ 2) (hX_eq σ)), h2, ih2]
      push_cast; ring
    · have h2j : (0 : ℝ) ≤ 2 ^ j := by positivity
      have hsc : (0 : ℝ) ≤ S'.card := Nat.cast_nonneg _
      rw [Finset.sum_congr rfl (fun σ _ ↦ congrArg (· ^ 4) (hX_eq σ)), h4]
      push_cast; nlinarith

private lemma rademacher_abs_mean_ge {j : ℕ} {S : Finset (Fin j)} (hS : S.Nonempty) :
    let X : (Fin j → Bool) → ℝ := fun σ ↦ ∑ k ∈ S, if σ k then (1 : ℝ) else (-1 : ℝ)
    Real.sqrt ((S.card : ℝ) / 3) ≤
      (Fintype.card (Fin j → Bool) : ℝ)⁻¹ * ∑ σ : Fin j → Bool, |X σ| := by
  intro X
  obtain ⟨hm2, hm4⟩ := rademacher_moments S
  have hm_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
  have h2j_pos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
  have hcard_eq : (Fintype.card (Fin j → Bool) : ℝ) = (2 ^ j : ℝ) := by
    simp [Fintype.card_pi, Fintype.card_bool]
  have hholder : (3 : ℝ).HolderConjugate (3 / 2 : ℝ) := by
    refine Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  let u : (Fin j → Bool) → ℝ := fun σ ↦ |X σ| ^ (2 / 3 : ℝ)
  let v : (Fin j → Bool) → ℝ := fun σ ↦ |X σ| ^ (4 / 3 : ℝ)
  have hsum_uv : ∑ σ : Fin j → Bool, u σ * v σ = ∑ σ : Fin j → Bool, X σ ^ 2 := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    dsimp [u, v]
    rcases eq_or_lt_of_le (abs_nonneg (X σ)) with hx0 | hx_pos
    · rw [← hx0, abs_eq_zero.1 hx0.symm]; norm_num
    · rw [← Real.rpow_add hx_pos, show (2 / 3 : ℝ) + 4 / 3 = 2 by norm_num, Real.rpow_two,
        sq_abs]
  have hu_norm : Convex.lpVecNorm (3 / 2) u = (∑ σ : Fin j → Bool, |X σ|) ^ (2 / 3 : ℝ) := by
    rw [Convex.lpVecNorm_apply]
    congr 1
    · refine Finset.sum_congr rfl fun σ _ ↦ ?_
      dsimp [u]
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
        show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]
    · norm_num
  have hv_norm : Convex.lpVecNorm 3 v = (∑ σ : Fin j → Bool, X σ ^ 4) ^ (1 / 3 : ℝ) := by
    rw [Convex.lpVecNorm_apply]
    congr 1
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    dsimp [v]
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.rpow_mul (abs_nonneg _),
      show (4 / 3 : ℝ) * 3 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  have hcs := Convex.sum_mul_le_lpVecNorm_mul_lpVecNorm hholder u v
  rw [hsum_uv, hu_norm, hv_norm] at hcs
  have hpow3 : (∑ σ : Fin j → Bool, X σ ^ 2) ^ 3 ≤
      (∑ σ : Fin j → Bool, |X σ|) ^ 2 * ∑ σ : Fin j → Bool, X σ ^ 4 := by
    have h1 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcs 3
    rw [mul_pow, ← Real.rpow_natCast ((∑ σ, |X σ|) ^ (2 / 3 : ℝ)) 3,
      ← Real.rpow_natCast ((∑ σ, X σ ^ 4) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)] at h1
    norm_num at h1
    exact h1
  have hprod_le : (2 ^ j : ℝ) ^ 3 * (S.card : ℝ) ^ 3 ≤
      (∑ σ : Fin j → Bool, |X σ|) ^ 2 * (3 * (2 ^ j : ℝ) * (S.card : ℝ) ^ 2) := by
    have h1 : (∑ σ : Fin j → Bool, X σ ^ 2) ^ 3 = (2 ^ j : ℝ) ^ 3 * (S.card : ℝ) ^ 3 := by
      rw [hm2, mul_pow]
    have h2 : (∑ σ : Fin j → Bool, |X σ|) ^ 2 * ∑ σ : Fin j → Bool, X σ ^ 4 ≤
        (∑ σ : Fin j → Bool, |X σ|) ^ 2 * (3 * (2 ^ j : ℝ) * (S.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hm4 (sq_nonneg _)
    linarith
  have hsq_le : (S.card : ℝ) / 3 ≤
      ((2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool, |X σ|) ^ 2 := by
    calc (S.card : ℝ) / 3
        = ((2 ^ j : ℝ) ^ 3 * (S.card : ℝ) ^ 3) / (3 * (2 ^ j : ℝ) ^ 3 * (S.card : ℝ) ^ 2) := by
          field_simp [h2j_pos.ne', hm_pos.ne']
      _ ≤ ((∑ σ : Fin j → Bool, |X σ|) ^ 2 * (3 * (2 ^ j : ℝ) * (S.card : ℝ) ^ 2)) /
            (3 * (2 ^ j : ℝ) ^ 3 * (S.card : ℝ) ^ 2) := by gcongr
      _ = ((2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool, |X σ|) ^ 2 := by
          field_simp [h2j_pos.ne', hm_pos.ne']
  rw [hcard_eq]
  exact Real.sqrt_le_iff.2 ⟨mul_nonneg (inv_nonneg.2 h2j_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), hsq_le⟩

private lemma l1_le_supportFun {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 1 < p)
    (y : EuclideanSpace ℝ (Fin d)) :
    (d : ℝ) ^ (1 / dualExp p - 1) * ∑ i : Fin d, |y.ofLp i| ≤ supportFun p y := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hq_conj : (dualExp p).HolderConjugate p := (dualExp_holderConjugate hp).symm
  have hho := Convex.sum_mul_le_lpVecNorm_mul_lpVecNorm
    hq_conj (fun i : Fin d ↦ Real.sign (y.ofLp i)) y.ofLp
  have hsign : ∀ i : Fin d, Real.sign (y.ofLp i) * y.ofLp i = |y.ofLp i| := fun i ↦ by
    rcases lt_trichotomy (y.ofLp i) 0 with hlt | heq | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [heq]; simp
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have h1_le : Convex.lpVecNorm p (fun i : Fin d ↦ Real.sign (y.ofLp i)) ≤ (d : ℝ) ^ (1 / p) := by
    rw [Convex.lpVecNorm_apply]
    have hsum1 : ∑ i : Fin d, |Real.sign (y.ofLp i)| ^ p ≤ (d : ℝ) := by
      calc ∑ i : Fin d, |Real.sign (y.ofLp i)| ^ p
          ≤ ∑ _i : Fin d, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            refine Real.rpow_le_one (abs_nonneg _) ?_ (by linarith)
            rcases lt_trichotomy (y.ofLp i) 0 with h | heq | h
            · simp [Real.sign_of_neg h]
            · rw [heq]; simp
            · simp [Real.sign_of_pos h]
        _ = (d : ℝ) := by simp
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hsum1 (by positivity)
  have hexp_inv : 1 / dualExp p - 1 = -(1 / p) := by
    rw [dualExp_apply]; field_simp [(by linarith : p ≠ 0), (by linarith : p - 1 ≠ 0)]; ring
  have hsum_eq : ∑ i : Fin d, |y.ofLp i| ≤ (d : ℝ) ^ (1 / p) * supportFun p y := by
    rw [supportFun_apply]
    calc ∑ i : Fin d, |y.ofLp i|
        = ∑ i : Fin d, Real.sign (y.ofLp i) * y.ofLp i :=
          Finset.sum_congr rfl fun i _ ↦ (hsign i).symm
      _ ≤ Convex.lpVecNorm p (fun i : Fin d ↦ Real.sign (y.ofLp i)) *
            Convex.lpVecNorm (dualExp p) y.ofLp := hho
      _ ≤ (d : ℝ) ^ (1 / p) * Convex.lpVecNorm (dualExp p) y.ofLp :=
          mul_le_mul_of_nonneg_right h1_le (Convex.lpVecNorm_nonneg _ _)
  rw [hexp_inv, Real.rpow_neg hd_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd_pos _)]
  exact hsum_eq

private lemma ofLp_sum {d : ℕ} {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∑ t ∈ s, f t).ofLp i = ∑ t ∈ s, (f t).ofLp i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih => simp [Finset.sum_insert ha, ih]

private lemma rademacher_width_lower {d j T : ℕ} {p : ℝ}
    (hd : 1 ≤ d) (hp : 2 ≤ p) (hj1 : 1 ≤ j) (hj_le_T : j ≤ T) :
    let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
    let coord : Fin j → Fin d := fun k ↦
      if h : j ≤ d then ⟨k.1, k.2.trans_le h⟩ else ⟨k.1 % d, Nat.mod_lt k.1 hd⟩
    let lossJ : (Fin j → Bool) → ℕ → EuclideanSpace ℝ (Fin d) := fun σ t ↦
      if h : t < j then (if σ ⟨t, h⟩ then (1 : ℝ) else (-1 : ℝ)) • e (coord ⟨t, h⟩) else 0
    widthProfile p (j : ℝ) d / Real.sqrt 6 ≤
      (2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool, supportFun p (negCumLoss (lossJ σ) T) := by
  intro e coord lossJ
  have hp1 : 1 < p := by linarith
  have hd_pos : (0 : ℝ) < d := by positivity
  by_cases hjd : j ≤ d
  · have hsup_eq : ∀ σ : Fin j → Bool, supportFun p (negCumLoss (lossJ σ) T) =
        (j : ℝ) ^ (1 / dualExp p) := fun σ ↦ by
      rw [negCumLoss_apply, supportFun_neg]
      have hsum_j : ∑ t ∈ Finset.range T, lossJ σ t =
          WithLp.toLp 2 (fun i : Fin d ↦
            if hi : i.1 < j then (if σ ⟨i.1, hi⟩ then (1 : ℝ) else (-1 : ℝ)) else 0) := by
        rw [← Finset.sum_subset (Finset.range_mono hj_le_T) (fun t _ hnt ↦ by
          rw [Finset.mem_range] at hnt; simp [lossJ, hnt])]
        ext i
        rw [WithLp.ofLp_toLp, ofLp_sum]
        have h_e : ∀ idx : Fin d, (e idx).ofLp i = if i = idx then (1 : ℝ) else 0 := fun idx ↦ by
          dsimp [e]; rw [Pi.single_apply]
        have hterm_coord : ∀ t ∈ Finset.range j, (lossJ σ t).ofLp i =
            if t = i.1 then
              (if h1 : i.1 < j then (if σ ⟨i.1, h1⟩ then (1 : ℝ) else (-1 : ℝ)) else 0)
            else 0 := fun t ht ↦ by
          have htj := Finset.mem_range.1 ht
          dsimp [lossJ, coord]
          simp only [htj, ↓reduceDIte, hjd]
          rw [PiLp.smul_apply, smul_eq_mul, h_e]
          by_cases hti : t = i.1
          · subst hti
            have hEq : i = (⟨i.1, htj.trans_le hjd⟩ : Fin d) := Fin.ext rfl
            rw [ite_eq_left_iff.2 (fun hn ↦ absurd hEq hn), mul_one]
            simp only [↓reduceIte, htj, ↓reduceDIte]
          · have hNe : i ≠ (⟨t, htj.trans_le hjd⟩ : Fin d) :=
              fun h ↦ hti (congrArg Fin.val h).symm
            rw [ite_eq_right_iff.2 (fun h ↦ absurd h hNe), mul_zero,
              ite_eq_right_iff.2 (fun h ↦ absurd h hti)]
        rw [Finset.sum_congr rfl hterm_coord]
        by_cases hi : i.1 < j
        · rw [Finset.sum_eq_single i.1 (fun t _ hne ↦ by simp [hne])
            (fun hnm ↦ False.elim (hnm (Finset.mem_range.2 hi)))]
          simp [hi]
        · rw [Finset.sum_eq_zero fun t ht ↦ by
            have hne : t ≠ i.1 := by have := Finset.mem_range.1 ht; omega
            simp [hne]]
          simp [hi]
      rw [hsum_j, supportFun_apply, Convex.lpVecNorm_apply, WithLp.ofLp_toLp]
      have hpow_r : ∑ i : Fin d, |(if hi : i.1 < j then
          (if σ ⟨i.1, hi⟩ then (1 : ℝ) else (-1 : ℝ)) else 0)| ^ dualExp p = (j : ℝ) := by
        have hinj : ∀ i : Fin d, |(if hi : i.1 < j then
            (if σ ⟨i.1, hi⟩ then (1 : ℝ) else (-1 : ℝ)) else 0)| ^ dualExp p =
            if i.1 < j then (1 : ℝ) else 0 := fun i ↦ by
          split_ifs
          · norm_num
          · norm_num
          · simp [Real.zero_rpow (zero_lt_one.trans (one_lt_dualExp_le_two hp).1).ne']
        simp_rw [hinj]
        have hcard : (Finset.univ.filter fun i : Fin d ↦ i.1 < j).card = j := by
          rw [show (Finset.univ.filter fun i : Fin d ↦ i.1 < j) =
              Finset.image (fun k : Fin j ↦ (⟨k.1, k.2.trans_le hjd⟩ : Fin d)) Finset.univ by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Fin.ext_iff]
            exact ⟨fun h ↦ ⟨⟨i.1, h⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩]
          rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
            Finset.card_fin]
        simp [hcard]
      rw [hpow_r]
    rw [Finset.sum_congr rfl fun σ _ ↦ hsup_eq σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have hW_eq : widthProfile p (j : ℝ) d = (j : ℝ) ^ (1 / dualExp p) := by
      rw [← realWidthProfile_nat]
      exact (realWidthProfile_branch hp (Nat.cast_nonneg j) hd_pos).1 (by exact_mod_cast hjd)
    rw [hW_eq]
    exact div_le_self (Real.rpow_nonneg (Nat.cast_nonneg j) _)
      (Real.le_sqrt_of_sq_le (by norm_num))
  · push Not at hjd
    have hcard2 : (Fintype.card (Fin j → Bool) : ℝ) = (2 ^ j : ℝ) := by
      simp [Fintype.card_pi, Fintype.card_bool]
    have hcoord_eq : ∀ σ : Fin j → Bool, ∀ i : Fin d,
        (negCumLoss (lossJ σ) T).ofLp i =
          - ∑ k ∈ (Finset.univ.filter fun k : Fin j ↦ k.1 % d = i.1),
            if σ k then (1 : ℝ) else (-1 : ℝ) := fun σ i ↦ by
      rw [negCumLoss_apply, WithLp.ofLp_neg, Pi.neg_apply, neg_inj,
        ← Finset.sum_subset (Finset.range_mono hj_le_T) (fun t _ hnt ↦ by
          rw [Finset.mem_range] at hnt; simp [lossJ, hnt]),
        ofLp_sum]
      have hbij : ∑ t ∈ Finset.range j, (lossJ σ t).ofLp i =
          ∑ k : Fin j, (lossJ σ k.1).ofLp i :=
        (Fin.sum_univ_eq_sum_range (fun t ↦ (lossJ σ t).ofLp i) j).symm
      rw [hbij, Finset.sum_filter]
      have h_e : ∀ idx : Fin d, (e idx).ofLp i = if i = idx then (1 : ℝ) else 0 := fun idx ↦ by
        dsimp [e]; rw [Pi.single_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [lossJ, coord]
      have hk_lt : k.1 < j := k.2
      have hnot : ¬ j ≤ d := not_le.2 hjd
      simp only [hk_lt, ↓reduceDIte, hnot]
      rw [PiLp.smul_apply, smul_eq_mul, h_e]
      by_cases hkmod : k.1 % d = i.1
      · have hEq : i = (⟨k.1 % d, Nat.mod_lt k.1 hd⟩ : Fin d) := Fin.ext hkmod.symm
        rw [ite_eq_left_iff.2 (fun hn ↦ absurd hEq hn), mul_one,
          ite_eq_left_iff.2 (fun hn ↦ absurd hkmod hn)]
      · have hNe : i ≠ (⟨k.1 % d, Nat.mod_lt k.1 hd⟩ : Fin d) :=
          fun h ↦ hkmod (congrArg Fin.val h).symm
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hNe), mul_zero,
          ite_eq_right_iff.2 (fun h ↦ absurd h hkmod)]
    have hS_ge : ∀ i : Fin d,
        (j : ℝ) / (2 * d) ≤ ((Finset.univ.filter fun k : Fin j ↦ k.1 % d = i.1).card : ℝ) ∧
        (Finset.univ.filter fun k : Fin j ↦ k.1 % d = i.1).Nonempty := fun i ↦ by
      let q : ℕ := j / d
      have hq1 : 1 ≤ q := Nat.div_pos hjd.le hd
      have hm_lt : ∀ m : Fin q, m.1 * d + i.1 < j := fun m ↦ by
        have hm : m.1 + 1 ≤ q := m.2
        have hm1d : m.1 * d + d ≤ q * d := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right d hm
        have hqd : q * d ≤ j := Nat.div_mul_le_self j d
        have hi_lt : i.1 < d := i.2
        omega
      have himg : Finset.image (fun m : Fin q ↦ (⟨m.1 * d + i.1, hm_lt m⟩ : Fin j)) Finset.univ ⊆
          Finset.univ.filter fun k : Fin j ↦ k.1 % d = i.1 := by
        intro k hk
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.1 hk
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.2]
      have hinj :
          Function.Injective (fun m : Fin q ↦ (⟨m.1 * d + i.1, hm_lt m⟩ : Fin j)) := by
        intro a b h
        have hval := congrArg Fin.val h
        dsimp at hval
        have hmul : a.1 * d = b.1 * d := by omega
        ext; exact Nat.eq_of_mul_eq_mul_right hd hmul
      have hcard_ge : q ≤ (Finset.univ.filter fun k : Fin j ↦ k.1 % d = i.1).card := by
        calc q = (Finset.univ : Finset (Fin q)).card := (Finset.card_fin q).symm
          _ = (Finset.image _ Finset.univ).card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (Finset.univ.filter fun k : Fin j ↦ k.1 % d = i.1).card :=
              Finset.card_le_card himg
      have hq_real : (j : ℝ) ≤ (2 : ℝ) * (q : ℝ) * (d : ℝ) := by
        have hlt : j < (q + 1) * d := by simpa [mul_comm] using Nat.lt_mul_div_succ j hd
        have hlt_r : (j : ℝ) < ((q : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
        have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
        nlinarith [hd_pos]
      refine ⟨?_, Finset.card_pos.1 (hq1.trans hcard_ge)⟩
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
      have hc_r : (q : ℝ) ≤ ((Finset.univ.filter fun k : Fin j ↦ k.1 % d = i.1).card : ℝ) :=
        by exact_mod_cast hcard_ge
      nlinarith [hd_pos]
    have hcoord_avg : ∀ i : Fin d, Real.sqrt ((j : ℝ) / (6 * d)) ≤
        (2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool, |(negCumLoss (lossJ σ) T).ofLp i| := fun i ↦ by
      have hr := rademacher_abs_mean_ge (hS_ge i).2
      dsimp only at hr
      rw [hcard2] at hr
      have heq : ∀ σ : Fin j → Bool, |(negCumLoss (lossJ σ) T).ofLp i| =
          |∑ k ∈ (Finset.univ.filter fun k : Fin j ↦ k.1 % d = i.1),
            if σ k then (1 : ℝ) else (-1 : ℝ)| := fun σ ↦ by
        rw [hcoord_eq σ i, abs_neg]
      simp_rw [heq]
      refine (Real.sqrt_le_sqrt ?_).trans hr
      calc (j : ℝ) / (6 * d) = ((j : ℝ) / (2 * d)) / 3 := by ring
        _ ≤ ((Finset.univ.filter fun k : Fin j ↦ k.1 % d = i.1).card : ℝ) / 3 := by
            gcongr; exact (hS_ge i).1
    have hexp_ge_l1 : (d : ℝ) ^ (1 / dualExp p - 1) *
        ∑ i : Fin d, ((2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool, |(negCumLoss (lossJ σ) T).ofLp i|) ≤
        (2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool, supportFun p (negCumLoss (lossJ σ) T) := by
      have hrhs : (d : ℝ) ^ (1 / dualExp p - 1) *
          ∑ i : Fin d, ((2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool, |(negCumLoss (lossJ σ) T).ofLp i|) =
          (2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool,
            ((d : ℝ) ^ (1 / dualExp p - 1) * ∑ i : Fin d, |(negCumLoss (lossJ σ) T).ofLp i|) := by
        simp_rw [← Finset.mul_sum]
        rw [← mul_assoc, mul_comm ((d : ℝ) ^ (1 / dualExp p - 1)), mul_assoc, Finset.sum_comm,
          Finset.mul_sum]
      rw [hrhs]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun σ _ ↦ l1_le_supportFun hd hp1 _) (by positivity)
    have hW_eq : widthProfile p (j : ℝ) d = (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt j := by
      rw [← realWidthProfile_nat]
      exact (realWidthProfile_branch hp (Nat.cast_nonneg j) hd_pos).2 (by exact_mod_cast hjd.le)
    have hexp_pow : (d : ℝ) ^ (1 / dualExp p - 1) * (d : ℝ) = (d : ℝ) ^ (1 / dualExp p) := by
      nth_rw 2 [← Real.rpow_one (d : ℝ)]
      rw [← Real.rpow_add hd_pos]; ring_nf
    have hexp_pow2 : (d : ℝ) ^ (1 / dualExp p) * Real.sqrt ((j : ℝ) / (6 * d)) =
        ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt j) / Real.sqrt 6 := by
      have hhalf : (1 / dualExp p : ℝ) = (1 / 2 - 1 / p) + 1 / 2 := by
        rw [dualExp_apply]; field_simp [(by linarith : p ≠ 0), (by linarith : p - 1 ≠ 0)]; ring
      rw [hhalf, Real.rpow_add hd_pos, ← Real.sqrt_eq_rpow,
        show (j : ℝ) / (6 * d) = ((j : ℝ) / 6) / d by ring,
        Real.sqrt_div (by positivity), mul_assoc, mul_comm (Real.sqrt d),
        div_mul_cancel₀ _ (Real.sqrt_pos.2 hd_pos).ne', Real.sqrt_div (Nat.cast_nonneg j)]
      ring
    calc widthProfile p (j : ℝ) d / Real.sqrt 6
        = (d : ℝ) ^ (1 / dualExp p - 1) * ((d : ℝ) * Real.sqrt ((j : ℝ) / (6 * d))) := by
          rw [hW_eq, ← mul_assoc, hexp_pow, hexp_pow2]
      _ = (d : ℝ) ^ (1 / dualExp p - 1) * ∑ _i : Fin d, Real.sqrt ((j : ℝ) / (6 * d)) := by
          simp
      _ ≤ (d : ℝ) ^ (1 / dualExp p - 1) *
            ∑ i : Fin d, ((2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool,
              |(negCumLoss (lossJ σ) T).ofLp i|) := by
          gcongr with i; exact hcoord_avg i
      _ ≤ (2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool, supportFun p (negCumLoss (lossJ σ) T) :=
          hexp_ge_l1

end MinimaxHelpers

/-! ### Proposition `prop:minimax` -/

section MinimaxProp

/-- Proposition `prop:minimax` (small-mass exact case): when `0 ≤ Hbar < 1` (`1 ≤ d`, `2 ≤ p`,
`1 ≤ T`, `0 ≤ Deltabar`), `minimaxRegret d p T Hbar Deltabar = Hbar`. -/
theorem minimaxRegret_lt_one {d : ℕ} {p : ℝ} {T : ℕ} {Hbar Deltabar : ℝ}
    (hd : 1 ≤ d) (hp : 2 ≤ p) (hT : 1 ≤ T) (hH0 : 0 ≤ Hbar) (hH1 : Hbar < 1)
    (hΔ0 : 0 ≤ Deltabar) :
    minimaxRegret d p T Hbar Deltabar = Hbar := by
  have hp1 : 1 < p := by linarith
  have hp0 : p ≠ 0 := by linarith
  let L0 := zeroLearner d hp0
  have hBdd_range : BddBelow (Set.range fun L : RandomizedCausalLearner d (lpBall d p) ↦
      sSup {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
        expectedCoupledRegret p T L A = v}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨L, rfl⟩
    exact (minimax_sets_bounded hp1 T hH0 hΔ0 L).2.2
  have hupp : minimaxRegret d p T Hbar Deltabar ≤ Hbar := by
    rw [minimaxRegret_apply]
    refine (csInf_le hBdd_range ⟨L0, rfl⟩).trans ?_
    refine csSup_le (minimax_sets_bounded hp1 T hH0 hΔ0 L0).1 ?_
    rintro _ ⟨A, hA, rfl⟩
    rw [AdmissibleAdversary_def] at hA
    have hint := regret_coupled_integrable hp1 T L0 A fun ωL ωA t ht ↦ (hA L0 ωL ωA).1 t ht
    have hpt : ∀ q : L0.Ω × A.Ω,
        regret p (coupledAction L0 A q.1 q.2) (coupledLoss L0 A q.1 q.2) T ≤ Hbar := fun q ↦ by
      have hact : ∀ t, coupledAction L0 A q.1 q.2 t = 0 := fun t ↦ by
        dsimp only [L0]
        rw [coupledAction_apply, coupledPrefix_last, zeroLearner_step]
      have htri : ∀ k : ℕ, supportFun p (negCumLoss (coupledLoss L0 A q.1 q.2) k) ≤
          cumLossNorm p (coupledLoss L0 A q.1 q.2) k := fun k ↦ by
        induction k with
        | zero => simp [negCumLoss_zero, cumLossNorm_zero, supportFun_zero hp1]
        | succ m ih =>
          rw [negCumLoss_succ, sub_eq_add_neg, cumLossNorm_succ]
          exact (supportFun_add_le hp1 _ _).trans (by rw [supportFun_neg]; linarith)
      rw [regret_apply]
      simp only [hact, inner_zero_left, Finset.sum_const_zero, zero_add]
      exact (htri T).trans (hA L0 q.1 q.2).2.1
    have hle := MeasureTheory.integral_mono hint (integrable_const Hbar) hpt
    rw [expectedCoupledRegret_apply]
    exact hle.trans_eq (by rw [MeasureTheory.integral_const, probReal_univ, one_smul])
  have hlow : Hbar ≤ minimaxRegret d p T Hbar Deltabar := by
    rw [minimaxRegret_apply]
    have : Nonempty (RandomizedCausalLearner d (lpBall d p)) := ⟨L0⟩
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    exact oneStepSign_minimax_lower hd hp1 hT hH0 hH1.le le_rfl hΔ0 L
  exact le_antisymm hupp hlow

/-- Proposition `prop:minimax` (unit-or-larger mass): for `1 ≤ d`, `2 ≤ p`, `1 ≤ T`, `1 ≤ Hbar`,
`0 ≤ Deltabar`, with `n := min Hbar (min Deltabar T)`,
`(1 + W_p(n, d)) / (4 √6) ≤ minimaxRegret d p T Hbar Deltabar ≤`
`oneClockFiniteCoeff p * (1 + W_p(n, d))`.
-/
theorem minimaxRegret_ge_one {d : ℕ} {p : ℝ} {T : ℕ} {Hbar Deltabar : ℝ}
    (hd : 1 ≤ d) (hp : 2 ≤ p) (hT : 1 ≤ T) (hH1 : 1 ≤ Hbar) (hΔ0 : 0 ≤ Deltabar) :
    let n := min Hbar (min Deltabar (T : ℝ))
    (1 + widthProfile p n d) / (4 * Real.sqrt 6) ≤ minimaxRegret d p T Hbar Deltabar ∧
      minimaxRegret d p T Hbar Deltabar ≤
        oneClockFiniteCoeff p * (1 + widthProfile p n d) := by
  intro n
  have hp1 : 1 < p := by linarith
  have hH0 : 0 ≤ Hbar := zero_le_one.trans hH1
  have hd_pos : (0 : ℝ) < d := by positivity
  have hn_nn : 0 ≤ n := le_min hH0 (le_min hΔ0 (Nat.cast_nonneg T))
  have hBdd_range : BddBelow (Set.range fun L : RandomizedCausalLearner d (lpBall d p) ↦
      sSup {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
        expectedCoupledRegret p T L A = v}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨L, rfl⟩
    exact (minimax_sets_bounded hp1 T hH0 hΔ0 L).2.2
  have hupp : minimaxRegret d p T Hbar Deltabar ≤
      oneClockFiniteCoeff p * (1 + widthProfile p n d) := by
    rw [minimaxRegret_apply]
    let L1 := algOneClockLearner d hd p hp
    refine (csInf_le hBdd_range ⟨L1, rfl⟩).trans ?_
    refine csSup_le (minimax_sets_bounded hp1 T hH0 hΔ0 L1).1 ?_
    rintro _ ⟨A, hA, rfl⟩
    rw [AdmissibleAdversary_def] at hA
    have hint := regret_coupled_integrable hp1 T L1 A fun ωL ωA t ht ↦ (hA L1 ωL ωA).1 t ht
    have hpt : ∀ q : L1.Ω × A.Ω,
        regret p (coupledAction L1 A q.1 q.2) (coupledLoss L1 A q.1 q.2) T ≤
          oneClockFiniteCoeff p * (1 + widthProfile p n d) := fun q ↦ by
      let θ := coupledLoss L1 A q.1 q.2
      have hact : ∀ t, coupledAction L1 A q.1 q.2 t = algOneClockAction p θ t := fun t ↦ by
        have hrec : ∀ k : ℕ, coupledPrefix L1 A q.1 q.2 k =
            fun i : Fin k ↦ (algOneClockAction p θ i.1, θ i.1) := fun k ↦ by
          induction k with
          | zero => funext i; exact i.elim0
          | succ m ih =>
            refine funext fun i ↦ Fin.lastCases (Prod.ext ?_ ?_) (fun i' ↦ ?_) i
            · rw [coupledPrefix_last, Fin.val_last]
              have hθm : (fun s : Fin m ↦ (coupledPrefix L1 A q.1 q.2 m s).2) =
                  fun s : Fin m ↦ θ s.1 := funext fun s ↦ by rw [ih]
              rw [hθm, ← RandomizedCausalLearner.eval_apply, algOneClockLearner_eval hd hp]
            · exact (coupledLoss_apply L1 A q.1 q.2 m).symm
            · simp only [coupledPrefix_castSucc, ih, Fin.val_castSucc]
        rw [coupledAction_apply, hrec (t + 1)]; rfl
      have hadm := hA L1 q.1 q.2
      have hΔ_le_T : slack p θ T ≤ (T : ℝ) := by
        have htri : ∀ k : ℕ, supportFun p (negCumLoss θ k) ≤ cumLossNorm p θ k := fun k ↦ by
          induction k with
          | zero => simp [negCumLoss_zero, cumLossNorm_zero, supportFun_zero hp1]
          | succ m ih =>
            rw [negCumLoss_succ, sub_eq_add_neg, cumLossNorm_succ]
            exact (supportFun_add_le hp1 _ _).trans (by rw [supportFun_neg]; linarith)
        have hH_T : cumLossNorm p θ T ≤ (T : ℝ) := by
          rw [cumLossNorm_apply]
          calc ∑ t ∈ Finset.range T, supportFun p (θ t)
              ≤ ∑ _t ∈ Finset.range T, (1 : ℝ) := Finset.sum_le_sum fun t ht ↦
                hadm.1 t (Finset.mem_range.1 ht)
            _ = (T : ℝ) := by simp
        rw [slack_apply]
        linarith [supportFun_nonneg p (negCumLoss θ T)]
      have hΔ_le_H : slack p θ T ≤ Hbar := by
        rw [slack_apply]
        linarith [hadm.2.1, supportFun_nonneg p (negCumLoss θ T)]
      have hΔ_le_n : slack p θ T ≤ n := le_min hΔ_le_H (le_min hadm.2.2 hΔ_le_T)
      have hreg_bd := algOneClock_finite_regret hd hp θ T hadm.1
      have hW_mono : widthProfile p (slack p θ T) d ≤ widthProfile p n d := by
        rw [← realWidthProfile_nat, ← realWidthProfile_nat]
        exact realWidthProfile_mono hp hd_pos.le (slack_nonneg hp1 θ T) hΔ_le_n
      have hC_nn := oneClockFiniteCoeff_nonneg hp
      have hsum_eq : ∑ t ∈ Finset.range T, ⟪coupledAction L1 A q.1 q.2 t, θ t⟫_ℝ =
          ∑ t ∈ Finset.range T, ⟪algOneClockAction p θ t, θ t⟫_ℝ :=
        Finset.sum_congr rfl fun t _ ↦ by rw [hact t]
      rw [regret_apply, hsum_eq, ← regret_apply]
      exact hreg_bd.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hW_mono) hC_nn)
    have hle := MeasureTheory.integral_mono hint
      (integrable_const (oneClockFiniteCoeff p * (1 + widthProfile p n d))) hpt
    rw [expectedCoupledRegret_apply]
    exact hle.trans_eq (by rw [MeasureTheory.integral_const, probReal_univ, one_smul])
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))
  have he : ∀ i : Fin d, supportFun p (e i) = 1 := fun i ↦ unitCoord_supportFun hp1 i
  have hge_one : ∀ L : RandomizedCausalLearner d (lpBall d p),
      1 ≤ sSup {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
        expectedCoupledRegret p T L A = v} :=
    oneStepSign_minimax_lower hd hp1 hT zero_le_one le_rfl hH1 hΔ0
  have hlow_W : ∀ L : RandomizedCausalLearner d (lpBall d p),
      widthProfile p n d / (2 * Real.sqrt 6) ≤
        sSup {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
          expectedCoupledRegret p T L A = v} := fun L ↦ by
    rcases lt_or_ge n 1 with hn1 | hn1
    · have hW_le1 : widthProfile p n d ≤ 1 := by
        rw [widthProfile_apply]
        refine (min_le_left _ _).trans ?_
        have hdr : 0 < 1 / dualExp p :=
          one_div_pos.2 (zero_lt_one.trans (one_lt_dualExp_le_two hp).1)
        exact Real.rpow_le_one hn_nn hn1.le hdr.le
      have hsq6_ge1 : (1 : ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
      have hdiv : widthProfile p n d / (2 * Real.sqrt 6) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact hdiv.trans (hge_one L)
    · let j : ℕ := Nat.floor n
      have hj1 : 1 ≤ j := Nat.le_floor (by exact_mod_cast hn1)
      have hj_le_n : (j : ℝ) ≤ n := Nat.floor_le hn_nn
      have hn_lt_j1 : n < (j : ℝ) + 1 := Nat.lt_floor_add_one n
      have hj_ge_half : n / 2 ≤ (j : ℝ) := by
        have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        linarith
      have hj_le_T : j ≤ T := by
        have : (j : ℝ) ≤ (T : ℝ) := hj_le_n.trans (min_le_right _ _ |>.trans (min_le_right _ _))
        exact_mod_cast this
      let coord : Fin j → Fin d := fun k ↦
        if h : j ≤ d then ⟨k.1, k.2.trans_le h⟩ else ⟨k.1 % d, Nat.mod_lt k.1 hd⟩
      let lossJ : (Fin j → Bool) → ℕ → EuclideanSpace ℝ (Fin d) := fun σ t ↦
        if h : t < j then (if σ ⟨t, h⟩ then (1 : ℝ) else (-1 : ℝ)) • e (coord ⟨t, h⟩) else 0
      let AJ := obliviousAdversary d (uniformFintypePMF (Fin j → Bool)) lossJ
      have hbdJ : ∀ σ, ∀ t < T, supportFun p (lossJ σ t) ≤ 1 := fun σ t _ ↦ by
        dsimp [lossJ]; split_ifs
        · rw [supportFun_smul hp1, he, mul_one, abs_one]
        · rw [supportFun_smul hp1, he, mul_one, abs_neg, abs_one]
        · rw [supportFun_zero hp1]; exact zero_le_one
      have hAJ_adm : AdmissibleAdversary d p T Hbar Deltabar AJ := by
        rw [AdmissibleAdversary_def]
        intro L' ωL ωA θ
        let σ : Fin j → Bool := ωA
        have hθ : θ = lossJ σ :=
          funext fun t ↦ coupledLoss_oblivious L' (uniformFintypePMF (Fin j → Bool)) lossJ ωL σ t
        have hcum : cumLossNorm p θ T = (j : ℝ) := by
          rw [cumLossNorm_apply, ← Finset.sum_subset (Finset.range_mono hj_le_T) (fun t _ hnt ↦ by
            rw [Finset.mem_range] at hnt
            rw [hθ]; simp [lossJ, hnt, supportFun_zero hp1])]
          calc ∑ t ∈ Finset.range j, supportFun p (θ t)
              = ∑ _t ∈ Finset.range j, (1 : ℝ) := Finset.sum_congr rfl fun t ht ↦ by
                rw [hθ]; dsimp [lossJ]; simp only [Finset.mem_range.1 ht, ↓reduceDIte]
                split_ifs <;> rw [supportFun_smul hp1, he, mul_one] <;> norm_num
            _ = (j : ℝ) := by simp
        have hj_H : (j : ℝ) ≤ Hbar := hj_le_n.trans (min_le_left _ _)
        have hj_Δ : (j : ℝ) ≤ Deltabar :=
          hj_le_n.trans ((min_le_right _ _).trans (min_le_left _ _))
        refine ⟨fun t ht ↦ by rw [hθ]; exact hbdJ σ t ht, hcum.le.trans hj_H, ?_⟩
        rw [slack_apply, hcum]
        linarith [supportFun_nonneg p (negCumLoss θ T)]
      have hzero_lin : ∀ ωL : L.Ω, ∀ t < T,
          ∑ σ : Fin j → Bool, ⟪L.eval ωL t (lossJ σ), lossJ σ t⟫_ℝ = 0 := by
        intro ωL t _
        by_cases ht : t < j
        · let a : Fin j := ⟨t, ht⟩
          have heval : ∀ σ : Fin j → Bool,
              L.eval ωL t (lossJ (flipBoolAt a σ)) = L.eval ωL t (lossJ σ) := fun σ ↦ by
            rw [RandomizedCausalLearner.eval_apply, RandomizedCausalLearner.eval_apply]
            congr 1; ext i j'
            have hit : i.1 ≠ t := i.2.ne
            by_cases hi : i.1 < j
            · have hne : (⟨i.1, hi⟩ : Fin j) ≠ a := fun h ↦ hit (congrArg Fin.val h)
              simp only [lossJ, hi, ↓reduceDIte, flipBoolAt, Function.update_of_ne hne]
            · simp [lossJ, hi]
          have hloss_flip : ∀ σ : Fin j → Bool, lossJ (flipBoolAt a σ) t = -(lossJ σ t) :=
            fun σ ↦ by
              dsimp [lossJ, a, flipBoolAt]
              simp only [ht, ↓reduceDIte, Function.update_self]
              cases σ ⟨t, ht⟩ <;> simp
          have hflip := sum_flipBoolAt a (fun σ ↦ ⟪L.eval ωL t (lossJ σ), lossJ σ t⟫_ℝ)
          have hneg : ∑ σ : Fin j → Bool,
              ⟪L.eval ωL t (lossJ (flipBoolAt a σ)), lossJ (flipBoolAt a σ) t⟫_ℝ =
              - ∑ σ : Fin j → Bool, ⟪L.eval ωL t (lossJ σ), lossJ σ t⟫_ℝ := by
            simp_rw [heval, hloss_flip, inner_neg_right, Finset.sum_neg_distrib]
          linarith
        · exact Finset.sum_eq_zero fun σ _ ↦ by simp [lossJ, ht]
      have hexp_const : expectedCoupledRegret p T L AJ =
          (2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool, supportFun p (negCumLoss (lossJ σ) T) := by
        rw [expectedCoupledRegret_oblivious hp1 T L (uniformFintypePMF (Fin j → Bool))
          lossJ hbdJ]
        have hω : ∀ ωL : L.Ω, ∑ σ : Fin j → Bool,
            (uniformFintypePMF (Fin j → Bool) σ).toReal *
              regret p (fun t ↦ L.eval ωL t (lossJ σ)) (lossJ σ) T =
            (2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool, supportFun p (negCumLoss (lossJ σ) T) :=
          fun ωL ↦ by
            have hpmf : ∀ σ : Fin j → Bool,
                (uniformFintypePMF (Fin j → Bool) σ).toReal = (2 ^ j : ℝ)⁻¹ := fun σ ↦ by
              simp [uniformFintypePMF_apply, Fintype.card_pi, Fintype.card_bool]
            simp_rw [hpmf, ← Finset.mul_sum]
            congr 1
            simp_rw [regret_apply, Finset.sum_add_distrib]
            rw [Finset.sum_comm]
            have hlin0 : ∑ t ∈ Finset.range T, ∑ σ : Fin j → Bool,
                ⟪L.eval ωL t (lossJ σ), lossJ σ t⟫_ℝ = 0 :=
              Finset.sum_eq_zero fun t ht ↦ hzero_lin ωL t (Finset.mem_range.1 ht)
            rw [hlin0, zero_add]
        simp_rw [hω, MeasureTheory.integral_const, probReal_univ, one_smul]
      have hWJ_ge : widthProfile p n d / (2 * Real.sqrt 6) ≤
          widthProfile p (j : ℝ) d / Real.sqrt 6 := by
        have hn2 : widthProfile p n d ≤ 2 * widthProfile p (j : ℝ) d := by
          have h1 : widthProfile p n d ≤ widthProfile p (2 * (j : ℝ)) d := by
            rw [← realWidthProfile_nat, ← realWidthProfile_nat]
            exact realWidthProfile_mono hp hd_pos.le hn_nn (by linarith)
          have hr1 := (one_lt_dualExp_le_two hp).1
          have h2r : (2 : ℝ) ^ (1 / dualExp p) ≤ 2 := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (one_div_le_one_div_of_le zero_lt_one hr1.le)
          have h2sq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩
          rw [widthProfile_apply, widthProfile_apply] at h1 ⊢
          rw [mul_min_of_nonneg _ _ (zero_le_two : (0 : ℝ) ≤ 2)]
          refine h1.trans (min_le_min ?_ ?_)
          · rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg j)]
            exact mul_le_mul_of_nonneg_right h2r (Real.rpow_nonneg (Nat.cast_nonneg j) _)
          · rw [Real.sqrt_mul zero_le_two]
            calc (d : ℝ) ^ (1 / 2 - 1 / p) * (Real.sqrt 2 * Real.sqrt j)
                = Real.sqrt 2 * ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt j) := by ring
              _ ≤ 2 * ((d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt j) := by gcongr
        calc widthProfile p n d / (2 * Real.sqrt 6)
            ≤ (2 * widthProfile p (j : ℝ) d) / (2 * Real.sqrt 6) := by gcongr
          _ = widthProfile p (j : ℝ) d / Real.sqrt 6 := by field_simp
      have hY_sum_ge : widthProfile p (j : ℝ) d / Real.sqrt 6 ≤
          (2 ^ j : ℝ)⁻¹ * ∑ σ : Fin j → Bool, supportFun p (negCumLoss (lossJ σ) T) :=
        rademacher_width_lower hd hp hj1 hj_le_T
      have hsup_ge : expectedCoupledRegret p T L AJ ≤
          sSup {v : ℝ | ∃ A : Adversary d, AdmissibleAdversary d p T Hbar Deltabar A ∧
            expectedCoupledRegret p T L A = v} :=
        le_csSup (minimax_sets_bounded hp1 T hH0 hΔ0 L).2.1 ⟨AJ, hAJ_adm, rfl⟩
      rw [hexp_const] at hsup_ge
      exact hWJ_ge.trans (hY_sum_ge.trans hsup_ge)
  have hlow : (1 + widthProfile p n d) / (4 * Real.sqrt 6) ≤ minimaxRegret d p T Hbar Deltabar := by
    rw [minimaxRegret_apply]
    have : Nonempty (RandomizedCausalLearner d (lpBall d p)) :=
      ⟨zeroLearner d (by linarith : p ≠ 0)⟩
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨L, rfl⟩
    have h1 := hge_one L
    have h2 := hlow_W L
    have hsq6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.2 (by norm_num)
    have hsq6_ge1 : 1 ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
    have havg : (1 + widthProfile p n d) / (4 * Real.sqrt 6) ≤
        (1 + widthProfile p n d / (2 * Real.sqrt 6)) / 2 := by
      field_simp [hsq6_pos.ne']
      nlinarith
    linarith
  exact ⟨hlow, hupp⟩

end MinimaxProp

end Papers.arxiv_2610_36097
