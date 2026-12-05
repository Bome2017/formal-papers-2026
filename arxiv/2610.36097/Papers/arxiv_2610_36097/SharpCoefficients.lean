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

public import Papers.arxiv_2610_36097.FtlLowDim
public import Papers.arxiv_2610_36097.MeasurableLearners
public import Papers.arxiv_2610_36097.Switching
public import Papers.arxiv_2610_36097.UniversalLower

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Sharp $p$-Dependence Coefficients, Universal Lower Limit, and Main Theorem

Formalization of `algLpHybridLearner`, the `(2 + o(1)) p / log p` upper asymptotics from
Appendix `app:calibrated-standalone`, Theorem `thm:universal-lower`, and the bundled main result
Theorem `thm:main` in Jack J. Mayo, *Minimax-Optimal Small-Loss Bounds for Online Linear
Optimisation on $\ell_p$ Balls* (`arXiv:2610.36097v1`, `olo_paper_protocol.tex:95-111`,
`olo_paper_p_core.tex:22-55`, `olo_paper_p_dependence.tex:525-711`), under standard Lean axioms
only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

/-! ### 1. Measurable Hybrid Learner, Learner Families, and Least Coefficients -/

section MeasurableHybridAndFamilies

private lemma measurable_lpPowerDeriv (r : ℝ) : Measurable (Convex.lpPowerDeriv r) := by
  rw [show Convex.lpPowerDeriv r = fun x ↦
      if x = 0 then 0 else if 0 < x then x ^ (r - 1) else -((-x) ^ (r - 1)) from
    funext fun x ↦ by rw [Convex.lpPowerDeriv_def]]
  exact Measurable.ite (isClosed_eq continuous_id continuous_const).measurableSet measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_id.pow_const _) (measurable_id.neg.pow_const _).neg)

private lemma measurable_lpVecNorm {d : ℕ} (r : ℝ) :
    Measurable (Convex.lpVecNorm (ι := Fin d) r) := by
  rw [show Convex.lpVecNorm (ι := Fin d) r = fun v ↦ (∑ i : Fin d, |v i| ^ r) ^ (1 / r) from
    funext fun v ↦ by rw [Convex.lpVecNorm_def]]
  exact (Finset.measurable_sum _ fun i _ ↦
    (continuous_abs.measurable.comp (measurable_pi_apply i)).pow_const r).pow_const _

private lemma measurable_lpVecNormGrad {d : ℕ} (r : ℝ) :
    Measurable (Convex.lpVecNormGrad (ι := Fin d) r) := by
  rw [show Convex.lpVecNormGrad (ι := Fin d) r =
      fun v i ↦ Convex.lpPowerDeriv r (v i) / Convex.lpVecNorm r v ^ (r - 1) from
    funext fun v ↦ funext fun i ↦ by rw [Convex.lpVecNormGrad_def]]
  exact measurable_pi_iff.2 fun i ↦
    ((measurable_lpPowerDeriv r).comp (measurable_pi_apply i)).div
      ((measurable_lpVecNorm r).pow_const _)

/-- Borel measurability of `ftlSelect p` on `EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_ftlSelect {d : ℕ} (p : ℝ) : Measurable (ftlSelect (d := d) p) := by
  rw [show ftlSelect (d := d) p = fun y ↦ WithLp.toLp 2 (Convex.lpVecNormGrad (dualExp p) y.ofLp)
    from funext fun y ↦ by rw [ftlSelect_def]]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    ((measurable_lpVecNormGrad (dualExp p)).comp (PiLp.continuous_ofLp 2 _).measurable)

private def hybridHistState {d : ℕ} (p : ℝ) :
    (t : ℕ) → (Fin t → EuclideanSpace ℝ (Fin d)) → HybridState d
  | 0, _ => ⟨0, 0, 0, 0, 0, .ftl⟩
  | t + 1, hist =>
      let s := hybridHistState p t (fun i : Fin t ↦ hist i.castSucc)
      let loss := hist (Fin.last t)
      if s.mode = .ftl then
        let x := ftlSelect p s.y; let y' := s.y - loss
        let A' := s.A + supportFun p y' - supportFun p s.y + ⟪x, loss⟫_ℝ
        ⟨y', A', s.Q, s.M, s.U, if 4 * (hybridC p + s.M) < A' then .ftrl else .ftl⟩
      else
        let x := actionOf p (max 0 s.U) s.y; let y' := s.y - loss
        let Q' := s.Q + supportFun p y' - supportFun p s.y + ⟪x, loss⟫_ℝ
        let M' := max s.M Q'; let U' := s.U + shiftedLoss p x loss
        ⟨y', s.A, Q', M', U', if s.A < 2 * (hybridC p + M') then .ftl else .ftrl⟩

private lemma hybridHistState_eq {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    hybridHistState p t (fun i : Fin t ↦ θ i.1) = algLpHybridState p θ t := by
  induction t with
  | zero => simp [hybridHistState, algLpHybridState_zero]
  | succ k ih =>
    have hU0 : 0 ≤ (algLpHybridState p θ k).U := ((algLpHybrid_state_spec hd hp θ).1 k).2.2.1
    have hprev : hybridHistState p k (fun i : Fin k ↦ θ i.castSucc.1) =
        algLpHybridState p θ k := ih
    rw [hybridHistState, hprev, algLpHybridState_succ]
    cases hm : (algLpHybridState p θ k).mode with
    | ftl => rw [hybridStep_ftl p hm]; simp
    | ftrl => rw [hybridStep_ftrl p hm]; simp [max_eq_right hU0]

private lemma measurable_hybridHistState {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p) (t : ℕ) :
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ (hybridHistState p t hist).y) ∧
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ (hybridHistState p t hist).A) ∧
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ (hybridHistState p t hist).Q) ∧
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ (hybridHistState p t hist).M) ∧
    Measurable (fun hist : Fin t → EuclideanSpace ℝ (Fin d) ↦ (hybridHistState p t hist).U) ∧
    MeasurableSet
      {hist : Fin t → EuclideanSpace ℝ (Fin d) | (hybridHistState p t hist).mode = .ftl} := by
  have hact := measurable_actionOf_nonneg (d := d) hd hp
  have hftl := measurable_ftlSelect (d := d) p
  have hsup : Continuous (supportFun (d := d) p) := continuous_supportFun (by linarith)
  induction t with
  | zero =>
    refine ⟨measurable_const, measurable_const, measurable_const, measurable_const,
      measurable_const, (show {hist : Fin 0 → EuclideanSpace ℝ (Fin d) |
        (hybridHistState p 0 hist).mode = .ftl} = Set.univ by
          ext; simp [hybridHistState]).symm ▸ MeasurableSet.univ⟩
  | succ k ih =>
    obtain ⟨ihy, ihA, ihQ, ihM, ihU, ihMode⟩ := ih
    let pS (hist : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) : HybridState d :=
      hybridHistState p k (fun i : Fin k ↦ hist i.castSucc)
    let loss (hist : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) := hist (Fin.last k)
    have hproj : Measurable (fun hist : Fin (k + 1) → EuclideanSpace ℝ (Fin d) ↦
        fun i : Fin k ↦ hist i.castSucc) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.castSucc
    have hy_p := ihy.comp hproj; have hA_p := ihA.comp hproj; have hQ_p := ihQ.comp hproj
    have hM_p := ihM.comp hproj; have hU_p := ihU.comp hproj; have hm_p := ihMode.preimage hproj
    have hl : Measurable loss := measurable_pi_apply (Fin.last k)
    let y' := fun hist ↦ (pS hist).y - loss hist
    let x1 := fun hist ↦ ftlSelect p (pS hist).y
    let x2 := fun hist ↦ actionOf p (max 0 (pS hist).U) (pS hist).y
    let A' := fun hist ↦
      (pS hist).A + supportFun p (y' hist) - supportFun p (pS hist).y + ⟪x1 hist, loss hist⟫_ℝ
    let Q' := fun hist ↦
      (pS hist).Q + supportFun p (y' hist) - supportFun p (pS hist).y + ⟪x2 hist, loss hist⟫_ℝ
    let M' := fun hist ↦ max (pS hist).M (Q' hist)
    let U' := fun hist ↦ (pS hist).U + shiftedLoss p (x2 hist) (loss hist)
    have hy' : Measurable y' := hy_p.sub hl; have hx1 : Measurable x1 := hftl.comp hy_p
    have hx2 : Measurable x2 := hact.comp (hU_p.prodMk hy_p)
    have hinn : Measurable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪z.1, z.2⟫_ℝ) := (continuous_inner (𝕜 := ℝ)).measurable
    have hA' : Measurable A' := ((hA_p.add (hsup.measurable.comp hy')).sub
      (hsup.measurable.comp hy_p)).add (hinn.comp (hx1.prodMk hl))
    have hQ' : Measurable Q' := ((hQ_p.add (hsup.measurable.comp hy')).sub
      (hsup.measurable.comp hy_p)).add (hinn.comp (hx2.prodMk hl))
    have hM' : Measurable M' := hM_p.max hQ'
    have hU' : Measurable U' := by
      rw [show U' = fun hist ↦ (pS hist).U + (supportFun p (loss hist) + ⟪x2 hist, loss hist⟫_ℝ)
        from funext fun hist ↦ by dsimp only [U']; rw [shiftedLoss_apply]]
      exact hU_p.add ((hsup.measurable.comp hl).add (hinn.comp (hx2.prodMk hl)))
    have hs1 : MeasurableSet {hist | 4 * (hybridC p + (pS hist).M) < A' hist} :=
      measurableSet_lt (measurable_const.mul (measurable_const.add hM_p)) hA'
    have hs2 : MeasurableSet {hist | (pS hist).A < 2 * (hybridC p + M' hist)} :=
      measurableSet_lt hA_p (measurable_const.mul (measurable_const.add hM'))
    have hMode_eq : {hist | (hybridHistState p (k + 1) hist).mode = .ftl} =
        ({hist | (pS hist).mode = .ftl} ∩ {hist | 4 * (hybridC p + (pS hist).M) < A' hist}ᶜ) ∪
        ({hist | (pS hist).mode = .ftl}ᶜ ∩ {hist | (pS hist).A < 2 * (hybridC p + M' hist)}) := by
      ext hist; dsimp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        hybridHistState, pS, A', M', Q', y', x1, x2, loss]
      by_cases hm : (hybridHistState p k fun i ↦ hist i.castSucc).mode = .ftl <;>
        [simp only [hm, ↓reduceIte]; simp only [hm, ↓reduceIte]] <;> split_ifs <;> simp_all
    classical
    have hite : ∀ (g : (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) → ℝ) (f1 f2),
        Measurable f1 → Measurable f2 →
        (∀ h, g h = if (pS h).mode = .ftl then f1 h else f2 h) → Measurable g := by
      intro g f1 f2 hf1 hf2 hge
      rw [show g = fun h ↦ if h ∈ ((fun hist i ↦ hist i.castSucc) ⁻¹'
          {hist | (hybridHistState p k hist).mode = .ftl}) then f1 h else f2 h from
        funext fun h ↦ (hge h).trans (by simp [pS])]
      exact Measurable.ite hm_p hf1 hf2
    refine ⟨?_, hite _ A' (fun h ↦ (pS h).A) hA' hA_p ?_,
      hite _ (fun h ↦ (pS h).Q) Q' hQ_p hQ' ?_,
      hite _ (fun h ↦ (pS h).M) M' hM_p hM' ?_,
      hite _ (fun h ↦ (pS h).U) U' hU_p hU' ?_,
      hMode_eq ▸ (hm_p.inter hs1.compl).union (hm_p.compl.inter hs2)⟩
    · convert hy' using 1; ext h
      by_cases hm : (pS h).mode = .ftl <;> simp [hybridHistState, pS, y', loss, hm]
    · intro h; by_cases hm : (pS h).mode = .ftl <;> simp [hybridHistState, pS, A', y', x1, loss, hm]
    · intro h; by_cases hm : (pS h).mode = .ftl <;> simp [hybridHistState, pS, Q', y', x2, loss, hm]
    · intro h; by_cases hm : (pS h).mode = .ftl <;>
        simp [hybridHistState, pS, M', Q', y', x2, loss, hm]
    · intro h; by_cases hm : (pS h).mode = .ftl <;> simp [hybridHistState, pS, U', x2, loss, hm]

/-- Algorithm 2 (`alg:lp-hybrid`) packaged as a `RandomizedCausalLearner`. -/
def algLpHybridLearner (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp : 2 ≤ p) :
    RandomizedCausalLearner d (lpBall d p) :=
  mkDeterministicLearner
    (fun t hist ↦ let s := hybridHistState p t hist
      if s.mode = .ftl then ftlSelect p s.y else actionOf p (max 0 s.U) s.y)
    (fun t hist ↦ by
      dsimp only; split_ifs
      · exact ftlSelect_mem_lpBall (by linarith) _
      · exact (beta_pos_and_actionOf_mem hd hp (le_max_left 0 _) _).2.2)
    (fun t ↦ by
      obtain ⟨hy, _, _, _, hU, hMode⟩ := measurable_hybridHistState (d := d) hd hp t
      exact Measurable.ite hMode ((measurable_ftlSelect p).comp hy)
        ((measurable_actionOf_nonneg hd hp).comp (hU.prodMk hy)))

/-- Evaluation of `algLpHybridLearner` reproduces `algLpHybridAction`. -/
theorem algLpHybridLearner_eval {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (ω : (algLpHybridLearner d hd p hp).Ω) (t : ℕ) (θ : ℕ → EuclideanSpace ℝ (Fin d)) :
    (algLpHybridLearner d hd p hp).eval ω t θ = algLpHybridAction p θ t := by
  rw [RandomizedCausalLearner.eval_apply]
  change (let s := hybridHistState p t (fun i : Fin t ↦ θ i.1)
    if s.mode = .ftl then ftlSelect p s.y else actionOf p (max 0 s.U) s.y) =
    algLpHybridAction p θ t
  rw [hybridHistState_eq hd hp θ t]; dsimp only
  rw [max_eq_right ((algLpHybrid_state_spec hd hp θ).1 t).2.2.1,
    algLpHybridAction_apply, hybridStateAction_apply]

/-- Family of `RandomizedCausalLearner` instances for Algorithm 1 (`alg:one-clock`). -/
def algOneClockFamily (p : ℝ) (hp : 2 ≤ p) : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p) :=
  fun d _T ↦ if hd : 1 ≤ d then algOneClockLearner d hd p hp else zeroLearner d (by linarith)

/-- Pointwise unfolding of `algOneClockFamily`. -/
theorem algOneClockFamily_apply (p : ℝ) (hp : 2 ≤ p) (d T : ℕ) :
    algOneClockFamily p hp d T =
      if hd : 1 ≤ d then algOneClockLearner d hd p hp else zeroLearner d (by linarith) := by rfl

/-- Family of `RandomizedCausalLearner` instances for Algorithm 2 (`alg:lp-hybrid`). -/
def algLpHybridFamily (p : ℝ) (hp : 2 ≤ p) : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p) :=
  fun d _T ↦ if hd : 1 ≤ d then algLpHybridLearner d hd p hp else zeroLearner d (by linarith)

/-- Pointwise unfolding of `algLpHybridFamily`. -/
theorem algLpHybridFamily_apply (p : ℝ) (hp : 2 ≤ p) (d T : ℕ) :
    algLpHybridFamily p hp d T =
      if hd : 1 ≤ d then algLpHybridLearner d hd p hp else zeroLearner d (by linarith) := by rfl

private lemma integral_regret_eq_of_eval {d : ℕ} {p : ℝ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (L : RandomizedCausalLearner d K) (a θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (heval : ∀ ω t, L.eval ω t θ = a t) :
    (∫ ω, regret p (fun t ↦ L.eval ω t θ) θ T ∂L.prob) = regret p a θ T := by
  have heq : (fun ω ↦ regret p (fun t ↦ L.eval ω t θ) θ T) = fun _ ↦ regret p a θ T := by
    ext ω; rw [regret_apply, regret_apply]
    congr 1; exact Finset.sum_congr rfl fun t _ ↦ by rw [heval ω t]
  rw [heq, MeasureTheory.integral_const, probReal_univ, one_smul]

/-- Pointwise small-loss regret bounds imply `HasSmallLossCoeffFor` for `algOneClockFamily`. -/
theorem hasSmallLossCoeffFor_algOneClockFamily {p C : ℝ} (hp : 2 ≤ p)
    (hC : ∀ (d T : ℕ), 1 ≤ d → ∀ θ : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ t < T, supportFun p (θ t) ≤ 1) →
      regret p (algOneClockAction p θ) θ T ≤ C * (1 + widthProfile p (slack p θ T) d)) :
    HasSmallLossCoeffFor p C (algOneClockFamily p hp) := by
  rw [HasSmallLossCoeffFor_iff]; intro d T hd θ hθ
  rw [show algOneClockFamily p hp d T = algOneClockLearner d hd p hp from by
      rw [algOneClockFamily, dite_eq_left hd],
    integral_regret_eq_of_eval _ _ _ _ fun ω t ↦ algOneClockLearner_eval hd hp ω t θ]
  exact hC d T hd θ hθ

/-- Pointwise small-loss regret bounds imply `HasSmallLossCoeffFor` for `algLpHybridFamily`. -/
theorem hasSmallLossCoeffFor_algLpHybridFamily {p C : ℝ} (hp : 2 ≤ p)
    (hC : ∀ (d T : ℕ), 1 ≤ d → ∀ θ : ℕ → EuclideanSpace ℝ (Fin d),
      (∀ t < T, supportFun p (θ t) ≤ 1) →
      regret p (algLpHybridAction p θ) θ T ≤ C * (1 + widthProfile p (slack p θ T) d)) :
    HasSmallLossCoeffFor p C (algLpHybridFamily p hp) := by
  rw [HasSmallLossCoeffFor_iff]; intro d T hd θ hθ
  rw [show algLpHybridFamily p hp d T = algLpHybridLearner d hd p hp from by
      rw [algLpHybridFamily, dite_eq_left hd],
    integral_regret_eq_of_eval _ _ _ _ fun ω t ↦ algLpHybridLearner_eval hd hp ω t θ]
  exact hC d T hd θ hθ

/-- Monotonicity: any valid small-loss coefficient `C` upper-bounds `leastCoeff p L`. -/
theorem leastCoeff_le_of_hasSmallLossCoeffFor {p C : ℝ} (hp : 1 < p)
    {L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p)}
    (hC : HasSmallLossCoeffFor p C L) : leastCoeff p L ≤ C := by
  rw [leastCoeff_apply]; exact csInf_le ⟨0, fun _ h ↦ nonneg_of_hasSmallLossCoeffFor hp h⟩ hC

private lemma widthProfile_nat_nonneg (p : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (d : ℕ) :
    0 ≤ widthProfile p Δ d := by
  rw [← realWidthProfile_nat]; exact realWidthProfile_nonneg p hΔ (Nat.cast_nonneg d)

/-- The infimal small-loss coefficient `leastCoeff p L` is achieved whenever `L` admits at least
one finite small-loss coefficient. -/
theorem hasSmallLossCoeffFor_leastCoeff {p : ℝ} (hp : 1 < p)
    {L : ∀ d _T : ℕ, RandomizedCausalLearner d (lpBall d p)}
    (hne : ∃ C, HasSmallLossCoeffFor p C L) :
    HasSmallLossCoeffFor p (leastCoeff p L) L := by
  rw [HasSmallLossCoeffFor_iff]; intro d T hd θ hθ
  set W : ℝ := 1 + widthProfile p (slack p θ T) d
  have hW_pos : 0 < W := add_pos_of_pos_of_nonneg zero_lt_one
    (widthProfile_nat_nonneg p (slack_nonneg hp θ T) d)
  exact (div_le_iff₀ hW_pos).1 (by
    rw [leastCoeff_apply]
    exact le_csInf hne fun C hC ↦
      (div_le_iff₀ hW_pos).2 (((HasSmallLossCoeffFor_iff _ _ _).1 hC) d T hd θ hθ))

end MeasurableHybridAndFamilies

/-! ### 2. Radial Counter, Global FTL Bound, and Entry Slack (`app:calibrated-standalone`) -/

section RadialCounterAndEntrySlack

private lemma epsP_lt_half_of_ge130 {p : ℝ} (hp : 130 ≤ p) :
    epsP p < 1 / 2 ∧ epsP p = 1 / Real.log p := by
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp2 : Real.exp 2 < p := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hlog_gt2 : 2 < Real.log p := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hexp2
  have hhalf : 1 / Real.log p < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hlog_gt2
  have heps : epsP p = 1 / Real.log p := by rw [epsP_apply, min_eq_right (by linarith)]
  exact ⟨heps ▸ hhalf, heps⟩

/-- Radial counter inequality (`eq:calibrated-radial-counter`) for Algorithm 1 (`alg:one-clock`)
up to any horizon `T` whose strict predecessors `t < T` all satisfy `S_t < d_*`. -/
theorem algOneClock_radial_counter_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hrad : ∀ t < T, (algOneClockState p θ t).shiftedSum < dStar d p) :
    regret p (algOneClockAction p θ) θ T ≤
      ftlRegret p θ T + 1 + slack p θ T +
        epsP p * ((algOneClockState p θ T).shiftedSum + 2) ^ (1 / dualExp p) ∧
    (epsP p < 1 →
      (algOneClockState p θ T).shiftedSum + 2 ≤
        (3 + ftlRegret p θ T + 2 * slack p θ T) / (1 - epsP p)) := by
  have hp1 : 1 < p := by linarith
  have hsp := (algOneClock_state_spec hd hp θ).1
  let S : ℕ → ℝ := fun t ↦ (algOneClockState p θ t).shiftedSum
  have hS_nn : ∀ t, 0 ≤ S t := fun t ↦ (hsp t).2.2.1
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun t ↦ by
    dsimp only [S]; rw [algOneClockState_succ, oneClockStep_apply]
    have hact := (hsp t).2.2.2; rw [algOneClockAction_apply] at hact
    exact le_add_of_nonneg_right (shiftedLoss_nonneg hp1 hact (θ t))
  have heps_pos : 0 < epsP p := (epsP_bounds hp).1
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
  let β : ℕ → ℝ := fun t ↦ epsP p * (S t + 2) ^ (1 / dualExp p)
  have hβ_bd : ∀ t ∈ Finset.range T, 0 < β t ∧ β t ≤ β T := fun t ht ↦
    ⟨mul_pos heps_pos (Real.rpow_pos_of_pos (by linarith [hS_nn t]) _),
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hS_nn t])
        (by linarith [hS_mono (Finset.mem_range.1 ht).le])
        (one_div_nonneg.2 (zero_lt_one.trans hr1).le)) heps_pos.le⟩
  have hrad_bd := radial_tracking hp1 θ (algOneClockAction p θ) T hθ (Finset.range T) β
    (mul_pos heps_pos (Real.rpow_pos_of_pos (by linarith [hS_nn T]) _)) hβ_bd
    (fun t ht hnot ↦ (hnot (Finset.mem_range.2 ht)).elim) fun t ht _ ↦ by
      have hlt : S t < dStar d p := hrad t ht
      have hβt_pos : 0 < β t := (hβ_bd t (Finset.mem_range.2 ht)).1
      rw [algOneClockAction_apply, (hsp t).1, actionOf_apply, beta2_apply,
        ite_eq_right (not_le.2 hlt), beta1_apply, ite_eq_left hlt,
        potBQ_zero_right hp1 hβt_pos, gradient_radialPot hp1 hβt_pos]
  refine ⟨hrad_bd, fun heps_lt1 ↦ ?_⟩
  have hST_eq : S T = slack p θ T + regret p (algOneClockAction p θ) θ T := by
    dsimp only [S]; rw [(hsp T).2.1, shiftedLossSum_eq_slack_add_regret]
  have hpow_le : (S T + 2) ^ (1 / dualExp p) ≤ S T + 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith [hS_nn T])
      ((div_le_one (zero_lt_one.trans hr1)).2 hr1.le)).trans_eq (Real.rpow_one _)
  exact (le_div_iff₀ (sub_pos.2 heps_lt1)).2
    (by linarith [hrad_bd, mul_le_mul_of_nonneg_left hpow_le heps_pos.le])

/-- Radial counter inequality (`eq:calibrated-radial-counter`) for Algorithm 2 (`alg:lp-hybrid`). -/
theorem algLpHybrid_radial_counter_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    ((∀ t < T, (algLpHybridState p θ t).mode = .ftrl →
      (algLpHybridState p θ t).U < dStar d p) →
      regret p (algLpHybridAction p θ) θ T ≤
        ftlRegret p θ T + 1 + slack p θ T +
          epsP p * ((algLpHybridState p θ T).U + 2) ^ (1 / dualExp p)) ∧
    (epsP p < 1 →
      (algLpHybridState p θ T).U + 2 ≤
        (3 + ftlRegret p θ T + 2 * slack p θ T) / (1 - epsP p)) := by
  have hp1 : 1 < p := by linarith
  have hsp := (algLpHybrid_state_spec hd hp θ).1
  let U : ℕ → ℝ := fun t ↦ (algLpHybridState p θ t).U
  have hU_nn : ∀ t, 0 ≤ U t := fun t ↦ (hsp t).2.2.1
  have hU_mono : Monotone U := monotone_nat_of_le_succ fun t ↦ by
    dsimp only [U]; rw [algLpHybridState_succ]
    cases hm : (algLpHybridState p θ t).mode with
    | ftl => rw [hybridStep_ftl p hm]
    | ftrl =>
      rw [hybridStep_ftrl p hm]
      refine le_add_of_nonneg_right (shiftedLoss_nonneg hp1 ?_ (θ t))
      have hmem := (hsp t).2.2.2
      rwa [algLpHybridAction_apply, hybridStateAction_apply, ite_eq_right (by simp [hm])] at hmem
  have heps_pos : 0 < epsP p := (epsP_bounds hp).1
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp
  refine ⟨fun hrad ↦ ?_, fun heps_lt1 ↦ ?_⟩
  · let I : Finset ℕ := (Finset.range T).filter fun t ↦ (algLpHybridState p θ t).mode = .ftrl
    let β : ℕ → ℝ := fun t ↦ epsP p * (U t + 2) ^ (1 / dualExp p)
    have hβ_bd : ∀ t ∈ I, 0 < β t ∧ β t ≤ β T := fun t ht ↦
      ⟨mul_pos heps_pos (Real.rpow_pos_of_pos (by linarith [hU_nn t]) _),
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith [hU_nn t])
          (by linarith [hU_mono (Finset.mem_range.1 (Finset.mem_filter.1 ht).1).le])
          (one_div_nonneg.2 (zero_lt_one.trans hr1).le)) heps_pos.le⟩
    refine radial_tracking hp1 θ (algLpHybridAction p θ) T hθ I β
      (mul_pos heps_pos (Real.rpow_pos_of_pos (by linarith [hU_nn T]) _)) hβ_bd ?_ ?_
    · intro t ht hnot
      have hm : (algLpHybridState p θ t).mode = .ftl := by
        cases hmt : (algLpHybridState p θ t).mode <;>
          [rfl; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, hmt⟩) hnot]
      rw [algLpHybridAction_apply, hybridStateAction_apply, ite_eq_left hm, algLpHybridState_y]
    · intro t ht htI
      have hmt : (algLpHybridState p θ t).mode = .ftrl := (Finset.mem_filter.1 htI).2
      have hlt : U t < dStar d p := hrad t ht hmt
      have hβt_pos : 0 < β t := (hβ_bd t htI).1
      rw [algLpHybridAction_apply, hybridStateAction_apply, ite_eq_right (by simp [hmt]),
        algLpHybridState_y, actionOf_apply, beta2_apply, ite_eq_right (not_le.2 hlt),
        beta1_apply, ite_eq_left hlt, potBQ_zero_right hp1 hβt_pos, gradient_radialPot hp1 hβt_pos]
  · have hU_le := algLpHybrid_U_le hd hp θ T hθ
    have hftl_nn := ftlRegret_nonneg hp1 θ T; have hΔ_nn : 0 ≤ slack p θ T := slack_nonneg hp1 θ T
    exact (le_div_iff₀ (sub_pos.2 heps_lt1)).2 (by
      nlinarith [mul_le_mul (by linarith : (algLpHybridState p θ T).U + 2 ≤
        3 + ftlRegret p θ T / 2 + slack p θ T) (by linarith : 1 - epsP p ≤ 1)
        (sub_pos.2 heps_lt1).le (by positivity)])

/-- Large-slack FTL regret bound (`exp √p ≤ Δ_t → Reg_t^{FTL} ≤ (2 + 2 √p) Δ_t`) for `130 ≤ p`. -/
theorem ftl_regret_large_slack_le {d : ℕ} {p : ℝ} (hp : 130 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (hθ : ∀ s < t, supportFun p (θ s) ≤ 1)
    (hΔ : Real.exp (Real.sqrt p) ≤ slack p θ t) :
    ftlRegret p θ t ≤ (2 + 2 * Real.sqrt p) * slack p θ t := by
  have hsq_ge : 11 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith)
  have hsq_pos : 0 < Real.sqrt p := by linarith
  let Rbar : ℝ := Real.exp (Real.sqrt p) - 1
  have hRbar_pos : 0 < Rbar := by dsimp [Rbar]; linarith [Real.add_one_lt_exp hsq_pos.ne']
  have hcut := ftl_regret_cutoff_le (by linarith : 2 ≤ p) hRbar_pos θ t hθ
  have hB_le : ftlCutoffB p Rbar ≤ 2 * Real.sqrt p := by
    rw [ftlCutoffB_apply, show 1 + Rbar = Real.exp (Real.sqrt p) by dsimp [Rbar]; ring,
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_one_div]
    have h1 : 1 / (Real.exp (Real.sqrt p / (2 * p - 2)) - 1) ≤ (2 * p - 2) / Real.sqrt p := by
      rw [div_le_iff₀ (sub_pos.2 (Real.one_lt_exp_iff.2 (div_pos hsq_pos (by linarith)))),
        div_mul_eq_mul_div, one_le_div hsq_pos]
      simpa [mul_div_cancel₀ _ (by linarith : 2 * p - 2 ≠ 0)] using mul_le_mul_of_nonneg_left
        (by linarith [Real.add_one_le_exp (Real.sqrt p / (2 * p - 2))] :
          Real.sqrt p / (2 * p - 2) ≤ Real.exp (Real.sqrt p / (2 * p - 2)) - 1)
        (by linarith : 0 ≤ 2 * p - 2)
    exact h1.trans ((div_le_iff₀ hsq_pos).2
      (by nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ p)]))
  have h2 := mul_le_mul_of_nonneg_right (max_le (by linarith : 1 ≤ 2 * Real.sqrt p) hB_le)
    (slack_nonneg (by linarith : 1 < p) θ t)
  dsimp [Rbar] at hcut; linarith

/-- Global FTL regret bound (`eq:calibrated-ftl-global`) for `130 ≤ p`:
`Reg_t^{FTL} ≤ 4 + 2 d + (2 + 2 √p) Δ_t`. -/
theorem ftl_regret_global_le {d : ℕ} {p : ℝ} (hp : 130 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) (hθ : ∀ s < t, supportFun p (θ s) ≤ 1) :
    ftlRegret p θ t ≤ 4 + 2 * (d : ℝ) + (2 + 2 * Real.sqrt p) * slack p θ t := by
  have hΔ_nn : 0 ≤ slack p θ t := slack_nonneg (by linarith : 1 < p) θ t
  rcases le_or_gt (slack p θ t) (Real.exp (Real.sqrt p)) with hle | hgt
  · linarith [ftl_regret_low_dim_le hp θ t hθ hle]
  · linarith [ftl_regret_large_slack_le hp θ t hθ hgt.le, (Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

/-- Crossover entry slack ratio `L_p = ((1 - ε_p) * barKappa p ^ (p / (p - 2)) - 9) / (4 + 2 √p)`
from `eq:calibrated-entry-slack`. -/
def calibratedEntryRatio (p : ℝ) : ℝ :=
  ((1 - epsP p) * barKappa p ^ (p / (p - 2)) - 9) / (4 + 2 * Real.sqrt p)

/-- Pointwise unfolding of `calibratedEntryRatio`. -/
theorem calibratedEntryRatio_apply (p : ℝ) : calibratedEntryRatio p =
    ((1 - epsP p) * barKappa p ^ (p / (p - 2)) - 9) / (4 + 2 * Real.sqrt p) := by rfl

private lemma entry_slack_of_radial_counter {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 130 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) {n T : ℕ} (hn_lt : n < T)
    (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) {V : ℝ} (hd_V : dStar d p ≤ V)
    (hctr : V + 2 ≤ (3 + ftlRegret p θ n + 2 * slack p θ n) / (1 - epsP p)) :
    calibratedEntryRatio p * (d : ℝ) ≤ slack p θ T := by
  have h1me_pos : 0 < 1 - epsP p := by linarith [(epsP_lt_half_of_ge130 hp).1]
  have hftl := ftl_regret_global_le hp θ n (fun t ht ↦ hθ t (ht.trans hn_lt))
  have hΔ_mono : slack p θ n ≤ slack p θ T := slack_mono (by linarith) θ hn_lt.le
  have hden_pos : 0 < 4 + 2 * Real.sqrt p := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdstar_eq : dStar d p = (d : ℝ) * barKappa p ^ (p / (p - 2)) := by
    rw [dStar_apply, ite_eq_right (by linarith)]
  have hmul := mul_le_mul_of_nonneg_left (by linarith : dStar d p ≤ V + 2) h1me_pos.le
  have hbd := (le_div_iff₀ h1me_pos).1 hctr
  have hprod := mul_le_mul_of_nonneg_left hΔ_mono hden_pos.le
  rw [calibratedEntryRatio_apply, div_mul_eq_mul_div, div_le_iff₀ hden_pos]
  rw [hdstar_eq] at hmul; linarith

/-- Crossover entry slack lower bound (`eq:calibrated-entry-slack`) for Algorithm 1: if any round
`n < T` reaches `d_* ≤ S_n`, then `calibratedEntryRatio p * d ≤ Δ_T`. -/
theorem algOneClock_entry_slack_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 130 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hex : ∃ n < T, dStar d p ≤ (algOneClockState p θ n).shiftedSum) :
    calibratedEntryRatio p * (d : ℝ) ≤ slack p θ T := by
  let S_set : Finset ℕ := (Finset.range T).filter fun n ↦
    dStar d p ≤ (algOneClockState p θ n).shiftedSum
  have hSne : S_set.Nonempty := let ⟨n, hnT, hnd⟩ := hex
    ⟨n, Finset.mem_filter.2 ⟨Finset.mem_range.2 hnT, hnd⟩⟩
  let n := S_set.min' hSne; have hn_mem := Finset.mem_filter.1 (S_set.min'_mem hSne)
  have hn_lt : n < T := Finset.mem_range.1 hn_mem.1
  have hrad : ∀ t < n, (algOneClockState p θ t).shiftedSum < dStar d p := fun t htn ↦ by
    by_contra hge; push Not at hge
    exact absurd (S_set.min'_le t (Finset.mem_filter.2
      ⟨Finset.mem_range.2 (htn.trans hn_lt), hge⟩)) (not_le.2 htn)
  exact entry_slack_of_radial_counter hd hp θ hn_lt hθ hn_mem.2
    ((algOneClock_radial_counter_le hd (by linarith) θ n
      (fun t ht ↦ hθ t (ht.trans hn_lt)) hrad).2 (by linarith [(epsP_lt_half_of_ge130 hp).1]))

/-- Crossover entry slack lower bound (`eq:calibrated-entry-slack`) for Algorithm 2: if any round
`n < T` reaches `d_* ≤ U_n`, then `calibratedEntryRatio p * d ≤ Δ_T`. -/
theorem algLpHybrid_entry_slack_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 130 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hex : ∃ n < T, dStar d p ≤ (algLpHybridState p θ n).U) :
    calibratedEntryRatio p * (d : ℝ) ≤ slack p θ T := by
  obtain ⟨n, hn_lt, hn_ge⟩ := hex
  exact entry_slack_of_radial_counter hd hp θ hn_lt hθ hn_ge
    ((algLpHybrid_radial_counter_le hd (by linarith) θ n
      (fun t ht ↦ hθ t (ht.trans hn_lt))).2 (by linarith [(epsP_lt_half_of_ge130 hp).1]))

end RadialCounterAndEntrySlack

/-! ### 3. Asymptotics of the Entry Ratio and Branch Coefficients -/

section AsymptoticHelpers

private lemma tendsto_sub_const_div_log (a b : ℝ) :
    Tendsto (fun p : ℝ ↦ a - b / Real.log p) atTop (𝓝 a) := by
  have hinv : Tendsto (fun p : ℝ ↦ (Real.log p)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  simpa only [mul_zero, sub_zero, div_eq_mul_inv] using
    (tendsto_const_nhds (x := a)).sub (hinv.const_mul b)

private lemma tendsto_max_mul_log_div {f g : ℝ → ℝ} {a b : ℝ}
    (hf : Tendsto (fun p ↦ f p * Real.log p / (2 * p)) atTop (𝓝 a))
    (hg : Tendsto (fun p ↦ g p * Real.log p / (2 * p)) atTop (𝓝 b)) :
    Tendsto (fun p ↦ max (f p) (g p) * Real.log p / (2 * p)) atTop (𝓝 (max a b)) := by
  refine (hf.max hg).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp1
  have hfac : 0 ≤ Real.log p / (2 * p) := div_nonneg (Real.log_pos hp1).le (by linarith)
  simp only [mul_div_assoc, max_mul_of_nonneg _ _ hfac]

private lemma tendsto_log_div_sqrt_atTop_aux :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) atTop (𝓝 0) := by
  have hinv : Tendsto (fun x : ℝ ↦ (x ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4))
  have hup : Tendsto (fun x : ℝ ↦ 4 * (x ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_ <;>
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  · exact div_nonneg (Real.log_nonneg hx) (Real.sqrt_nonneg x)
  · have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hq := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 4 : ℝ))
    rw [Real.log_rpow hx_pos] at hq
    have hxp : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx_pos _
    rw [show Real.sqrt x = x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; norm_num, div_le_iff₀ (mul_pos hxp hxp)]
    calc Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by linarith
      _ = 4 * (x ^ (1 / 4 : ℝ))⁻¹ * (x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ)) := by field_simp [hxp.ne']

private lemma tendsto_sqrt_div_log_atTop :
    Tendsto (fun p : ℝ ↦ Real.sqrt p / Real.log p) atTop atTop :=
  (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_log_div_sqrt_atTop_aux, by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    exact div_pos (Real.log_pos hp) (Real.sqrt_pos.2 (zero_lt_one.trans hp))⟩)).congr
    fun _ ↦ inv_div ..

private lemma tendsto_log_div_id_atTop_aux :
    Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
  have heq : (fun x : ℝ ↦ Real.log x / x) =ᶠ[atTop]
      fun x ↦ (Real.log x / Real.sqrt x) * (Real.sqrt x)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    nth_rw 2 [← Real.mul_self_sqrt (zero_le_one.trans hx)]; ring
  simpa only [mul_zero] using (tendsto_log_div_sqrt_atTop_aux.mul
    (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)).congr' heq.symm

private lemma tendsto_sqrt_three_halves_log_div :
    Tendsto (fun p : ℝ ↦ Real.sqrt (p * Real.sqrt p) * Real.log p / (2 * p)) atTop (𝓝 0) := by
  have heq : (fun p : ℝ ↦ Real.sqrt (p * Real.sqrt p) * Real.log p / (2 * p)) =ᶠ[atTop]
      fun p ↦ Real.log (Real.sqrt p) / Real.sqrt (Real.sqrt p) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hsq_pos : 0 < Real.sqrt p := Real.sqrt_pos.2 hp
    rw [div_eq_div_iff (by positivity) (Real.sqrt_pos.2 hsq_pos).ne', Real.sqrt_mul hp.le,
      Real.sqrt_eq_rpow, Real.log_rpow hp, ← Real.sqrt_eq_rpow]
    linear_combination (Real.log p * Real.sqrt p) * Real.mul_self_sqrt hsq_pos.le +
      Real.log p * Real.mul_self_sqrt hp.le
  exact (tendsto_log_div_sqrt_atTop_aux.comp Real.tendsto_sqrt_atTop).congr' heq.symm

private lemma barKappa_lower_eventually :
    ∀ᶠ p : ℝ in atTop, p / (4 * Real.log p) ≤ barKappa p := by
  have hhalf := barKappa_asymptotic.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hhalf, eventually_gt_atTop (1 : ℝ)] with p hp_half hp1
  have h1 := (le_div_iff₀
    (div_pos (zero_lt_one.trans hp1) (mul_pos two_pos (Real.log_pos hp1)))).1 hp_half
  linarith [show (1 / 2 : ℝ) * (p / (2 * Real.log p)) = p / (4 * Real.log p) by ring]

private lemma calibratedEntryRatio_lower_barKappa_eventually :
    ∀ᶠ p : ℝ in atTop, barKappa p / (9 * Real.sqrt p) ≤ calibratedEntryRatio p := by
  have hge54 : ∀ᶠ p : ℝ in atTop, 54 ≤ p / (4 * Real.log p) := by
    have hrew : (fun p : ℝ ↦ p / (4 * Real.log p)) =ᶠ[atTop]
        fun p ↦ (1 / 4 : ℝ) * (Real.sqrt p * (Real.sqrt p / Real.log p)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp1
      nth_rw 1 [← Real.mul_self_sqrt (zero_le_one.trans hp1.le)]; ring
    exact ((Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)
      (Real.tendsto_sqrt_atTop.atTop_mul_atTop₀ tendsto_sqrt_div_log_atTop)).congr'
        hrew.symm).eventually_ge_atTop 54
  filter_upwards [barKappa_lower_eventually, hge54, eventually_ge_atTop (130 : ℝ)]
    with p hbk hp54 hp130
  have hbk54 : 54 ≤ barKappa p := hp54.trans hbk
  have hpow_ge : barKappa p ≤ barKappa p ^ (p / (p - 2)) :=
    (Real.rpow_one (barKappa p)).symm.trans_le (Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ barKappa p) ((one_le_div (by linarith)).2 (by linarith)))
  have hsq_gt4 : 4 < Real.sqrt p := Real.lt_sqrt_of_sq_lt (by linarith)
  have hden_pos : 0 < 4 + 2 * Real.sqrt p := by positivity
  rw [calibratedEntryRatio_apply]
  calc barKappa p / (9 * Real.sqrt p) = (barKappa p / 3) / (3 * Real.sqrt p) := by ring
    _ ≤ (barKappa p / 3) / (4 + 2 * Real.sqrt p) :=
        div_le_div_of_nonneg_left (by linarith) hden_pos (by linarith)
    _ ≤ ((1 - epsP p) * barKappa p ^ (p / (p - 2)) - 9) / (4 + 2 * Real.sqrt p) :=
        div_le_div_of_nonneg_right (by nlinarith [(epsP_lt_half_of_ge130 hp130).1]) hden_pos.le

/-- Divergence `calibratedEntryRatio p → +∞` as `p → ∞`. -/
theorem calibratedEntryRatio_tendsto_atTop : Tendsto calibratedEntryRatio atTop atTop := by
  refine tendsto_atTop_mono' _ ?_
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 36) tendsto_sqrt_div_log_atTop)
  filter_upwards [calibratedEntryRatio_lower_barKappa_eventually, barKappa_lower_eventually,
    eventually_gt_atTop (1 : ℝ)] with p hL hbk hp1
  have hp_pos := zero_lt_one.trans hp1; have hlp_pos := Real.log_pos hp1
  have h1 : (1 / 36 : ℝ) * (Real.sqrt p / Real.log p) =
      (p / (4 * Real.log p)) / (9 * Real.sqrt p) := by
    rw [div_mul_div_comm, one_mul, div_div, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (36 * Real.log p) * Real.mul_self_sqrt hp_pos.le
  exact (h1 ▸ div_le_div_of_nonneg_right hbk (by positivity)).trans hL

/-- Cutoff radius `Rbar = p / (log (exp 1 + p))^2` on the small-slack power branch in
`app:calibrated-standalone`. -/
def powerBranchRbar (p : ℝ) : ℝ := p / (Real.log (Real.exp 1 + p)) ^ 2

/-- Pointwise unfolding of `powerBranchRbar`. -/
theorem powerBranchRbar_apply (p : ℝ) :
    powerBranchRbar p = p / (Real.log (Real.exp 1 + p)) ^ 2 := by rfl

/-- Small-slack power-branch coefficient for `Δ_T < min d (exp √p)` in `app:calibrated-standalone`.
-/
def powerBranchCoeff (p : ℝ) : ℝ :=
  max ((2 * powerBranchRbar p + 2) / (1 - epsP p) + 1 + 3 * epsP p / (1 - epsP p))
    ((max 1 (ftlCutoffB p (powerBranchRbar p)) + 1 + epsP p) *
      Real.exp (1 / Real.sqrt p) / (1 - epsP p))

/-- Pointwise unfolding of `powerBranchCoeff`. -/
theorem powerBranchCoeff_apply (p : ℝ) : powerBranchCoeff p = max
    ((2 * powerBranchRbar p + 2) / (1 - epsP p) + 1 + 3 * epsP p / (1 - epsP p))
    ((max 1 (ftlCutoffB p (powerBranchRbar p)) + 1 + epsP p) *
      Real.exp (1 / Real.sqrt p) / (1 - epsP p)) := by rfl

/-- Remaining-slack coefficient (`Δ_T ≥ min d (exp √p)`) for Algorithm 1 (`alg:one-clock`). -/
def oneClockRemBranchCoeff (p : ℝ) : ℝ :=
  max (15 * (1 + max ((26 + 4 * Real.sqrt p) ^ (1 / dualExp p))
      (Real.sqrt (mp p * (26 + 4 * Real.sqrt p)))))
    (max (9 / 2) ((675 / 2 : ℝ) * (mp p / Real.sqrt (calibratedEntryRatio p)) +
      15 * Real.sqrt (mp p)))

/-- Pointwise unfolding of `oneClockRemBranchCoeff`. -/
theorem oneClockRemBranchCoeff_apply (p : ℝ) : oneClockRemBranchCoeff p = max
    (15 * (1 + max ((26 + 4 * Real.sqrt p) ^ (1 / dualExp p))
      (Real.sqrt (mp p * (26 + 4 * Real.sqrt p)))))
    (max (9 / 2) ((675 / 2 : ℝ) * (mp p / Real.sqrt (calibratedEntryRatio p)) +
      15 * Real.sqrt (mp p))) := by rfl

/-- Remaining-slack coefficient (`Δ_T ≥ min d (exp √p)`) for Algorithm 2 (`alg:lp-hybrid`). -/
def hybridRemBranchCoeff (p : ℝ) : ℝ :=
  155 * (1 + max ((26 + 4 * Real.sqrt p) ^ (1 / dualExp p))
    (Real.sqrt (mp p * (26 + 4 * Real.sqrt p))))

/-- Pointwise unfolding of `hybridRemBranchCoeff`. -/
theorem hybridRemBranchCoeff_apply (p : ℝ) : hybridRemBranchCoeff p =
    155 * (1 + max ((26 + 4 * Real.sqrt p) ^ (1 / dualExp p))
      (Real.sqrt (mp p * (26 + 4 * Real.sqrt p)))) := by rfl

private lemma tendsto_log_add_div_log {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun p : ℝ ↦ Real.log (c + p) / Real.log p) atTop (𝓝 1) := by
  have heq : (fun p : ℝ ↦ Real.log (c + p) / Real.log p) =ᶠ[atTop]
      fun p ↦ 1 + Real.log (1 + c / p) / Real.log p := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp
    have hp0 : 0 < p := zero_lt_one.trans hp
    rw [show c + p = p * (1 + c / p) by field_simp [hp0.ne']; ring,
      Real.log_mul hp0.ne' (by positivity), add_div, div_self (Real.log_pos hp).ne']
  have h1p : Tendsto (fun p : ℝ ↦ Real.log (1 + c / p)) atTop (𝓝 0) :=
    Real.log_one ▸ (Real.continuousAt_log one_ne_zero).tendsto.comp (by
      simpa only [mul_zero, add_zero, div_eq_mul_inv] using
        (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul c))
  simpa only [add_zero] using
    ((tendsto_const_nhds (x := (1 : ℝ))).add (h1p.div_atTop Real.tendsto_log_atTop)).congr' heq.symm

private lemma powerBranchCoeff_asymp :
    Tendsto (fun p : ℝ ↦ powerBranchCoeff p * Real.log p / (2 * p)) atTop (𝓝 1) := by
  have hinv_log : Tendsto (fun p : ℝ ↦ (Real.log p)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have heps_tend : Tendsto epsP atTop (𝓝 0) := hinv_log.congr' (by
    filter_upwards [eventually_ge_atTop (130 : ℝ)] with p hp
    rw [(epsP_lt_half_of_ge130 hp).2, one_div])
  have h1me_tend : Tendsto (fun p : ℝ ↦ 1 - epsP p) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub heps_tend
  have he_p_log := tendsto_log_add_div_log (Real.exp_pos 1).le
  have hlog_div_p := tendsto_log_div_id_atTop_aux
  have hR_lim : Tendsto (fun p : ℝ ↦ powerBranchRbar p * Real.log p / (2 * p)) atTop (𝓝 0) := by
    have heq : (fun p : ℝ ↦ powerBranchRbar p * Real.log p / (2 * p)) =ᶠ[atTop] fun p ↦
        (1 / 2 : ℝ) * (Real.log p / Real.log (Real.exp 1 + p)) * (Real.log (Real.exp 1 + p))⁻¹ := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp; rw [powerBranchRbar_apply]
      field_simp [(zero_lt_one.trans hp).ne', (Real.log_pos (by linarith [Real.exp_pos 1])).ne']
    simpa only [inv_one, mul_one, mul_zero] using (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      ((he_p_log.inv₀ one_ne_zero).congr fun _ ↦ inv_div ..)).mul (tendsto_inv_atTop_zero.comp
        (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ (Real.exp 1)
          tendsto_id)))).congr' heq.symm
  have hleft_lim : Tendsto (fun p : ℝ ↦
      ((2 * powerBranchRbar p + 2) / (1 - epsP p) + 1 + 3 * epsP p / (1 - epsP p)) *
        Real.log p / (2 * p)) atTop (𝓝 0) := by
    have heq : (fun p : ℝ ↦ ((2 * powerBranchRbar p + 2) / (1 - epsP p) + 1 +
          3 * epsP p / (1 - epsP p)) * Real.log p / (2 * p)) =ᶠ[atTop] fun p ↦
        (2 * (powerBranchRbar p * Real.log p / (2 * p)) +
          (3 / 2 + epsP p) * (Real.log p / p)) / (1 - epsP p) := by
      filter_upwards [eventually_ge_atTop (130 : ℝ)] with p hp
      field_simp [show p ≠ 0 by linarith,
        show 1 - epsP p ≠ 0 by linarith [(epsP_lt_half_of_ge130 hp).1]]; ring
    simpa only [mul_zero, add_zero, zero_div] using (((((tendsto_const_nhds (x := (2 : ℝ))).mul
      hR_lim).add (((tendsto_const_nhds (x := (3 / 2 : ℝ))).add heps_tend).mul hlog_div_p)).div
        h1me_tend one_ne_zero)).congr' heq.symm
  have hlogR_lim :
      Tendsto (fun p : ℝ ↦ Real.log (1 + powerBranchRbar p) / Real.log p) atTop (𝓝 1) := by
    have he_le2 : ∀ᶠ p : ℝ in atTop,
        1 ≤ Real.log (Real.exp 1 + p) ∧ Real.log (Real.exp 1 + p) ≤ 2 * Real.log p := by
      filter_upwards [he_p_log.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
        eventually_gt_atTop (1 : ℝ)] with p hp2 hp1
      exact ⟨by nth_rw 1 [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith),
        by nlinarith [(div_lt_iff₀ (Real.log_pos hp1)).1 hp2]⟩
    have hll : Tendsto (fun x : ℝ ↦ Real.log (4 * x ^ 2) / x) atTop (𝓝 0) := by
      have heq : (fun x : ℝ ↦ Real.log (4 * x ^ 2) / x) =ᶠ[atTop]
          fun x ↦ Real.log 4 * x⁻¹ + 2 * (Real.log x / x) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Nat.cast_ofNat]; ring
      simpa only [mul_zero, add_zero] using ((tendsto_inv_atTop_zero.const_mul (Real.log 4)).add
        (hlog_div_p.const_mul 2)).congr' heq.symm
    have hll' : Tendsto (fun p : ℝ ↦ Real.log (4 * Real.log p ^ 2) / Real.log p) atTop (𝓝 0) :=
      hll.comp Real.tendsto_log_atTop
    have hlog2_lim :
        Tendsto (fun p : ℝ ↦ 1 - Real.log (4 * Real.log p ^ 2) / Real.log p) atTop (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hll'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlog2_lim
      ((tendsto_log_add_div_log zero_le_one).congr fun p ↦ by rw [add_comm 1 p]) ?_ ?_
    · filter_upwards [he_le2, eventually_gt_atTop (Real.exp 1)] with p hep hpe
      have hlp : 1 < Real.log p := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) hpe
      have hp1 : 1 < p := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
      have hR_ge : p / (4 * Real.log p ^ 2) ≤ 1 + powerBranchRbar p := by
        rw [powerBranchRbar_apply]
        have hsq : Real.log (Real.exp 1 + p) ^ 2 ≤ 4 * Real.log p ^ 2 :=
          (pow_le_pow_left₀ (by linarith [hep.1]) hep.2 2).trans_eq (by ring)
        linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ p)
          (pow_pos (by linarith [hep.1]) 2) hsq]
      have hlg := Real.log_le_log (div_pos (by linarith) (by positivity)) hR_ge
      rw [Real.log_div (by linarith) (by positivity)] at hlg
      simpa [sub_div, div_self (by linarith : Real.log p ≠ 0)] using
        div_le_div_of_nonneg_right hlg (by linarith : 0 ≤ Real.log p)
    · filter_upwards [he_le2, eventually_gt_atTop (1 : ℝ)] with p hep hp1
      have hR_le : powerBranchRbar p ≤ p := by
        rw [powerBranchRbar_apply]; exact div_le_self (by linarith) (by nlinarith [hep.1])
      exact div_le_div_of_nonneg_right (Real.log_le_log (by
        rw [powerBranchRbar_apply]; positivity) (by linarith)) (Real.log_pos hp1).le
  have hlogR_pos : ∀ᶠ p in atTop, 0 < Real.log (1 + powerBranchRbar p) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp1
    exact Real.log_pos (by
      rw [powerBranchRbar_apply]
      exact lt_add_of_pos_right 1 (div_pos (by linarith)
        (pow_pos (Real.log_pos (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]))
          2)))
  have hlin : Tendsto (fun p : ℝ ↦ (p - 1) / p) atTop (𝓝 1) := by
    have heq : (fun p : ℝ ↦ (p - 1) / p) =ᶠ[atTop] fun p ↦ 1 - p⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp; field_simp [hp.ne']
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).congr' heq.symm
  have hu_lim :
      Tendsto (fun p : ℝ ↦ Real.log (1 + powerBranchRbar p) / (2 * p - 2)) atTop (𝓝 0) := by
    have heq : (fun p : ℝ ↦ Real.log (1 + powerBranchRbar p) / (2 * p - 2)) =ᶠ[atTop] fun p ↦
        (Real.log (1 + powerBranchRbar p) / Real.log p) * (Real.log p / p) * (p / (2 * p - 2)) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp1
      field_simp [(Real.log_pos hp1).ne', (zero_lt_one.trans hp1).ne']
    have hp2 : Tendsto (fun p : ℝ ↦ p / (2 * p - 2)) atTop (𝓝 (1 / 2 : ℝ)) :=
      (by simpa only [inv_one, one_mul] using ((hlin.inv₀ one_ne_zero).mul_const
        (1 / 2 : ℝ)).congr fun _ ↦ by rw [inv_div] :
        Tendsto (fun p : ℝ ↦ (p / (p - 1)) * (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ))).congr' (by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with p hp1
          field_simp [show p - 1 ≠ 0 by linarith])
    simpa only [mul_zero, zero_mul] using ((hlogR_lim.mul hlog_div_p).mul hp2).congr' heq.symm
  have he_lim : Tendsto (fun p : ℝ ↦ (Real.exp (Real.log (1 + powerBranchRbar p) / (2 * p - 2)) - 1)
      / (Real.log (1 + powerBranchRbar p) / (2 * p - 2))) atTop (𝓝 1) := by
    have hexp_slope : Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
      rw [Real.exp_zero] at hd; exact hd.congr fun _ ↦ by simp [div_eq_inv_mul]
    exact hexp_slope.comp (tendsto_nhdsWithin_iff.2 ⟨hu_lim, by
      filter_upwards [hlogR_pos, eventually_gt_atTop (1 : ℝ)] with p hlr hp1
      exact (div_pos hlr (by linarith)).ne'⟩)
  have hB_lim : Tendsto (fun p : ℝ ↦
      ftlCutoffB p (powerBranchRbar p) * Real.log p / (2 * p)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun p : ℝ ↦ ((p - 1) / p) * (Real.log p / Real.log (1 + powerBranchRbar p)) *
        ((Real.log (1 + powerBranchRbar p) / (2 * p - 2)) /
          (Real.exp (Real.log (1 + powerBranchRbar p) / (2 * p - 2)) - 1))) atTop (𝓝 1) := by
      simpa only [inv_one, mul_one] using
        ((hlin.mul (hlogR_lim.inv₀ one_ne_zero)).mul (he_lim.inv₀ one_ne_zero)).congr fun _ ↦ by
          rw [inv_div, inv_div]
    refine h1.congr' ?_
    filter_upwards [hlogR_pos, eventually_gt_atTop (1 : ℝ)] with p hlr hp1
    have h1R_pos : 0 < 1 + powerBranchRbar p := by rw [powerBranchRbar_apply]; positivity
    have hexp_ne : Real.exp (Real.log (1 + powerBranchRbar p) / (2 * p - 2)) - 1 ≠ 0 :=
      (sub_pos.2 (Real.one_lt_exp_iff.2 (div_pos hlr (by linarith)))).ne'
    rw [ftlCutoffB_apply, Real.rpow_def_of_pos h1R_pos, mul_one_div]
    field_simp [(zero_lt_one.trans hp1).ne', hlr.ne', show 2 * p - 2 ≠ 0 by linarith, hexp_ne]
  have hB_max : Tendsto (fun p : ℝ ↦
      max 1 (ftlCutoffB p (powerBranchRbar p)) * Real.log p / (2 * p)) atTop (𝓝 1) := by
    have h1_lim : Tendsto (fun p : ℝ ↦ (1 : ℝ) * Real.log p / (2 * p)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hlog_div_p.const_mul (1 / 2 : ℝ)).congr fun _ ↦ by ring
    simpa only [max_eq_right zero_le_one] using tendsto_max_mul_log_div h1_lim hB_lim
  have hright_lim : Tendsto (fun p : ℝ ↦
      ((max 1 (ftlCutoffB p (powerBranchRbar p)) + 1 + epsP p) *
        Real.exp (1 / Real.sqrt p) / (1 - epsP p)) * Real.log p / (2 * p)) atTop (𝓝 1) := by
    have heq : (fun p : ℝ ↦ ((max 1 (ftlCutoffB p (powerBranchRbar p)) + 1 + epsP p) *
          Real.exp (1 / Real.sqrt p) / (1 - epsP p)) * Real.log p / (2 * p)) =ᶠ[atTop]
        fun p ↦ (max 1 (ftlCutoffB p (powerBranchRbar p)) * Real.log p / (2 * p) +
          (1 + epsP p) * (1 / 2 : ℝ) * (Real.log p / p)) *
          (Real.exp (1 / Real.sqrt p) / (1 - epsP p)) := by
      filter_upwards [eventually_ge_atTop (130 : ℝ)] with p hp130
      field_simp [show p ≠ 0 by linarith,
        show 1 - epsP p ≠ 0 by linarith [(epsP_lt_half_of_ge130 hp130).1]]; ring
    have hexp_inv : Tendsto (fun p : ℝ ↦ Real.exp (1 / Real.sqrt p)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun p : ℝ ↦ Real.exp (1 / Real.sqrt p)) atTop (𝓝 (Real.exp 0)) :=
        (Real.continuous_exp.tendsto 0).comp (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
      simpa only [Real.exp_zero] using h0
    simpa only [add_zero, mul_zero, div_one, mul_one] using
      ((hB_max.add ((((tendsto_const_nhds (x := (1 : ℝ))).add heps_tend).mul
        (tendsto_const_nhds (x := (1 / 2 : ℝ)))).mul hlog_div_p)).mul
          (hexp_inv.div h1me_tend one_ne_zero)).congr' heq.symm
  simpa only [max_eq_right zero_le_one] using
    (tendsto_max_mul_log_div hleft_lim hright_lim).congr fun p ↦ by rw [powerBranchCoeff_apply]

private lemma rem_q_factor_tendsto_zero :
    Tendsto (fun p : ℝ ↦ (1 + max ((26 + 4 * Real.sqrt p) ^ (1 / dualExp p))
      (Real.sqrt (mp p * (26 + 4 * Real.sqrt p)))) * Real.log p / (2 * p)) atTop (𝓝 0) := by
  have hlog_div_p := tendsto_log_div_id_atTop_aux
  have hup_tend : Tendsto (fun p : ℝ ↦ (1 / 2 : ℝ) * (Real.log p / p) +
      (13 * (Real.log p / p) + 2 * (Real.log p / Real.sqrt p)) +
      6 * (Real.sqrt (p * Real.sqrt p) * Real.log p / (2 * p))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
      hlog_div_p).add (((tendsto_const_nhds (x := (13 : ℝ))).mul hlog_div_p).add
        ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_log_div_sqrt_atTop_aux))).add
          ((tendsto_const_nhds (x := (6 : ℝ))).mul tendsto_sqrt_three_halves_log_div)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp2
    have h1 : 0 ≤ max ((26 + 4 * Real.sqrt p) ^ (1 / dualExp p))
        (Real.sqrt (mp p * (26 + 4 * Real.sqrt p))) :=
      le_max_of_le_left (Real.rpow_nonneg (by positivity) _)
    exact div_nonneg (mul_nonneg (by linarith) (Real.log_pos (by linarith)).le) (by linarith)
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with p hp4
    have hp2 : 2 ≤ p := by linarith
    have hp_pos := zero_lt_two.trans_le hp2; have hlp_nn := (Real.log_pos (by linarith : 1 < p)).le
    have hsq_ge2 : 2 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith)
    have hsq_pos : 0 < Real.sqrt p := zero_lt_two.trans_le hsq_ge2
    obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp2
    have hpow_le : (26 + 4 * Real.sqrt p) ^ (1 / dualExp p) ≤ 26 + 4 * Real.sqrt p :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith)
        ((div_le_one (zero_lt_one.trans hr1)).2 hr1.le)).trans_eq (Real.rpow_one _)
    have hmp_le : mp p ≤ p := (dStar_identities le_rfl hp2).2.1.trans (one_le_barKappa_lt hp2).2.le
    have hrt_le : Real.sqrt (mp p * (26 + 4 * Real.sqrt p)) ≤ 6 * Real.sqrt (p * Real.sqrt p) :=
      (Real.sqrt_le_sqrt ((mul_le_mul hmp_le
        (by linarith : 26 + 4 * Real.sqrt p ≤ 36 * Real.sqrt p) (by positivity)
        hp_pos.le).trans_eq (by ring : p * (36 * Real.sqrt p) = 36 * (p * Real.sqrt p)))).trans_eq
        (by rw [Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)])
    have hmax_le : 1 + max ((26 + 4 * Real.sqrt p) ^ (1 / dualExp p))
        (Real.sqrt (mp p * (26 + 4 * Real.sqrt p))) ≤
        1 + (26 + 4 * Real.sqrt p) + 6 * Real.sqrt (p * Real.sqrt p) := by
      linarith [max_le (le_add_of_le_of_nonneg hpow_le (by positivity))
        (le_add_of_nonneg_of_le (by positivity) hrt_le)]
    have hmid1 : (26 + 4 * Real.sqrt p) * Real.log p / (2 * p) =
        13 * (Real.log p / p) + 2 * (Real.log p / Real.sqrt p) := by
      field_simp [hp_pos.ne', hsq_pos.ne']
      linear_combination (4 * Real.log p) * Real.mul_self_sqrt hp_pos.le
    exact (by gcongr : (1 + max ((26 + 4 * Real.sqrt p) ^ (1 / dualExp p))
      (Real.sqrt (mp p * (26 + 4 * Real.sqrt p)))) * Real.log p / (2 * p) ≤
      (1 + (26 + 4 * Real.sqrt p) + 6 * Real.sqrt (p * Real.sqrt p)) *
        Real.log p / (2 * p)).trans_eq (by rw [← hmid1]; ring)

private lemma oneClockRemBranchCoeff_asymp :
    Tendsto (fun p : ℝ ↦ oneClockRemBranchCoeff p * Real.log p / (2 * p)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun p : ℝ ↦ 15 * (1 + max ((26 + 4 * Real.sqrt p) ^ (1 / dualExp p))
      (Real.sqrt (mp p * (26 + 4 * Real.sqrt p)))) * Real.log p / (2 * p)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (rem_q_factor_tendsto_zero.const_mul 15).congr fun _ ↦ by ring
  have h2a : Tendsto (fun p : ℝ ↦ (9 / 2 : ℝ) * Real.log p / (2 * p)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_log_div_id_atTop_aux.const_mul (9 / 4 : ℝ)).congr fun _ ↦ by ring
  have h2b_lim : Tendsto (fun p : ℝ ↦
      ((675 / 2 : ℝ) * (mp p / Real.sqrt (calibratedEntryRatio p)) + 15 * Real.sqrt (mp p)) *
        Real.log p / (2 * p)) atTop (𝓝 0) := by
    have hup : Tendsto (fun p : ℝ ↦
        (2025 / 2 : ℝ) * (Real.sqrt (p * Real.sqrt p) * Real.log p / (2 * p)) +
        (15 / 2 : ℝ) * (Real.log p / Real.sqrt p)) atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (tendsto_sqrt_three_halves_log_div.const_mul (2025 / 2 : ℝ)).add
          (tendsto_log_div_sqrt_atTop_aux.const_mul (15 / 2 : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [eventually_ge_atTop (2 : ℝ)] with p hp2
      have hmp_nn := zero_le_one.trans (dStar_identities le_rfl hp2).1
      exact div_nonneg (mul_nonneg (by positivity) (Real.log_pos (by linarith)).le) (by linarith)
    · filter_upwards [calibratedEntryRatio_lower_barKappa_eventually,
        eventually_ge_atTop (130 : ℝ)] with p hL hp130
      have hp2 : 2 ≤ p := by linarith
      have hp_pos := zero_lt_two.trans_le hp2; have hsq_pos := Real.sqrt_pos.2 hp_pos
      have hlp_nn := (Real.log_pos (by linarith : 1 < p)).le
      have hbk_pos := lt_of_lt_of_le zero_lt_one (one_le_barKappa_lt hp2).1
      have hbk_lt := (one_le_barKappa_lt hp2).2
      have hmp_eq : mp p = barKappa p := by rw [mp_apply, min_eq_left (by linarith), Real.rpow_one]
      have hrat_le : mp p / Real.sqrt (calibratedEntryRatio p) ≤
          3 * Real.sqrt (p * Real.sqrt p) := by
        have h1' : mp p / Real.sqrt (calibratedEntryRatio p) ≤
            barKappa p / Real.sqrt (barKappa p / (9 * Real.sqrt p)) := by
          rw [hmp_eq]
          exact div_le_div_of_nonneg_left hbk_pos.le (Real.sqrt_pos.2 (by positivity))
            (Real.sqrt_le_sqrt hL)
        have h2' : barKappa p / Real.sqrt (barKappa p / (9 * Real.sqrt p)) =
            3 * Real.sqrt (barKappa p * Real.sqrt p) := by
          rw [Real.sqrt_div hbk_pos.le, show 9 * Real.sqrt p = 3 ^ 2 * Real.sqrt p by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), div_div_eq_mul_div,
            Real.sqrt_mul hbk_pos.le, div_eq_iff (Real.sqrt_pos.2 hbk_pos).ne']
          linear_combination (-3 * Real.sqrt (Real.sqrt p)) * Real.mul_self_sqrt hbk_pos.le
        exact h1'.trans (h2'.trans_le (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right hbk_lt.le hsq_pos.le)) (by norm_num)))
      have hsqrt_mp : Real.sqrt (mp p) ≤ Real.sqrt p := hmp_eq ▸ Real.sqrt_le_sqrt hbk_lt.le
      have hmid2 : Real.sqrt p * Real.log p / (2 * p) =
          (1 / 2 : ℝ) * (Real.log p / Real.sqrt p) := by
        rw [div_mul_div_comm, one_mul, div_eq_div_iff (by positivity) (by positivity)]
        linear_combination (2 * Real.log p) * Real.mul_self_sqrt hp_pos.le
      refine (by gcongr : ((675 / 2 : ℝ) * (mp p / Real.sqrt (calibratedEntryRatio p)) +
          15 * Real.sqrt (mp p)) * Real.log p / (2 * p) ≤
        ((675 / 2 : ℝ) * (3 * Real.sqrt (p * Real.sqrt p)) + 15 * Real.sqrt p) *
          Real.log p / (2 * p)).trans_eq ?_
      rw [show (15 / 2 : ℝ) * (Real.log p / Real.sqrt p) =
        15 * ((1 / 2 : ℝ) * (Real.log p / Real.sqrt p)) by ring, ← hmid2]; ring
  simpa only [max_self] using
    (tendsto_max_mul_log_div h1 (tendsto_max_mul_log_div h2a h2b_lim)).congr fun p ↦ by
      rw [oneClockRemBranchCoeff_apply]

private lemma hybridRemBranchCoeff_asymp :
    Tendsto (fun p : ℝ ↦ hybridRemBranchCoeff p * Real.log p / (2 * p)) atTop (𝓝 0) := by
  simpa only [mul_zero] using ((tendsto_const_nhds (x := (155 : ℝ))).mul
    rem_q_factor_tendsto_zero).congr fun p ↦ by rw [hybridRemBranchCoeff_apply]; ring

end AsymptoticHelpers

/-! ### 4. Explicit Sharp Coefficients and Asymptotic Equivalence -/

section SharpCoefficientsDefsAndProofs

private abbrev hybridWidthBound (p : ℝ) : ℝ :=
  155 * (1 + max ((1 + ftlConst p / 2) ^ (1 / dualExp p))
    (Real.sqrt (mp p * (1 + ftlConst p / 2))))

private lemma one_div_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 := by
  have hsq2_gt : 1 < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt zero_le_two]
  exact (div_lt_one (zero_lt_one.trans hsq2_gt)).2 hsq2_gt

private lemma algLpHybrid_widthBound_regret {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    regret p (algLpHybridAction p θ) θ T ≤
      hybridWidthBound p * (1 + widthProfile p (slack p θ T) d) := by
  have hp1 : 1 < p := by linarith
  have hΔ_nn : 0 ≤ slack p θ T := slack_nonneg hp1 θ T
  have hC_nn : 0 ≤ ftlConst p := by
    have h0 := ftl_regret_const_le hp (fun _ : ℕ ↦ (0 : EuclideanSpace ℝ (Fin d))) 0
      fun _ h ↦ (Nat.not_lt_zero _ h).elim
    rwa [ftlRegret_zero hp1, slack_apply, cumLossNorm_zero, negCumLoss_zero,
      supportFun_zero hp1, sub_zero, add_zero, mul_one] at h0
  set N : ℝ := 1 + ftlConst p / 2
  have hN_nn : 0 ≤ N := by dsimp [N]; positivity
  have hU_le_N : (algLpHybridState p θ T).U ≤ N * (1 + slack p θ T) := by
    have := algLpHybrid_U_le hd hp θ T hθ; have := ftl_regret_const_le hp θ T hθ
    dsimp [N]; linarith
  have hW_fin : realWidthProfile p (algLpHybridState p θ T).U (dStar d p) ≤
      max (N ^ (1 / dualExp p)) (Real.sqrt (mp p * N)) * (1 + widthProfile p (slack p θ T) d) :=
    (realWidthProfile_mono hp (zero_le_one.trans (dStar_identities hd hp).2.2.2.1)
      ((algLpHybrid_state_spec hd hp θ).1 T).2.2.1 hU_le_N).trans
      ((realWidthProfile_scale hd hp hN_nn (by linarith)).trans (mul_le_mul_of_nonneg_left
        (widthProfile_one_add_le hd hp hΔ_nn) (le_max_of_le_left (Real.rpow_nonneg hN_nn _))))
  dsimp only [N, hybridWidthBound] at hW_fin ⊢
  exact (algLpHybrid_width_rate hd hp θ T hθ).trans
    (by nlinarith [hW_fin, widthProfile_nat_nonneg p hΔ_nn d])

private lemma hybridFiniteCoeff_bdd_on_Icc_aux {P : ℝ} (hP : 2 ≤ P) :
    ∃ M : ℝ, ∀ p ∈ Set.Icc (2 : ℝ) P, hybridWidthBound p ≤ M := by
  let Rlo : ℝ := 1 / Real.log (2 * P - 2 + Real.exp 1)
  have hRlo_pos : 0 < Rlo :=
    one_div_pos.2 (Real.log_pos (by linarith [Real.add_one_le_exp (1 : ℝ)]))
  have hc_pos : 0 < Real.log (1 + Rlo) := Real.log_pos (by linarith)
  let Mftl : ℝ := max (2 * P) ((2 * P - 2) / Real.log (1 + Rlo)); let Nmax : ℝ := 1 + Mftl / 2
  have htkP_nn : 0 ≤ tildeKappa P := by rw [tildeKappa_apply]; positivity
  refine ⟨155 * (1 + max Nmax (Real.sqrt (tildeKappa P * Nmax))), fun p ⟨hp2, hpP⟩ ↦ ?_⟩
  have hexp1_gt2 : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hR_le : ftlCutoffR p ≤ P - 1 := by
    rw [ftlCutoffR_apply]; refine (div_le_self (by linarith) ?_).trans (by linarith)
    nth_rw 1 [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hR_ge : Rlo ≤ ftlCutoffR p := by
    rw [ftlCutoffR_apply]; exact div_le_div₀ (by linarith) (by linarith)
      (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) (by linarith))
  have hB_le : ftlCutoffB p (ftlCutoffR p) ≤ (2 * P - 2) / Real.log (1 + Rlo) := by
    rw [ftlCutoffB_apply]
    have harg : Real.log (1 + Rlo) / (2 * P - 2) ≤ Real.log (1 + ftlCutoffR p) / (2 * p - 2) :=
      (div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
        (by linarith : 1 + Rlo ≤ 1 + ftlCutoffR p)) (by linarith)).trans
        (div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) (by linarith) (by linarith))
    have hpow_ge : 1 + Real.log (1 + Rlo) / (2 * P - 2) ≤ (1 + ftlCutoffR p) ^ (1 / (2 * p - 2)) :=
      (by linarith [Real.add_one_le_exp (Real.log (1 + Rlo) / (2 * P - 2))] :
        1 + Real.log (1 + Rlo) / (2 * P - 2) ≤ Real.exp (Real.log (1 + Rlo) / (2 * P - 2))).trans
        (by rw [Real.rpow_def_of_pos (by linarith), mul_one_div]; exact Real.exp_le_exp.2 harg)
    exact (one_div_le_one_div_of_le (div_pos hc_pos (by linarith))
      (by linarith)).trans_eq (one_div_div _ _)
  have hftl_le : ftlConst p ≤ Mftl := by
    rw [ftlConst_def]
    exact max_le (by linarith [le_max_left (2 * P) ((2 * P - 2) / Real.log (1 + Rlo))])
      (hB_le.trans (le_max_right _ _))
  have hC_nn : 0 ≤ ftlConst p := by
    rw [ftlConst_def]; exact le_max_of_le_left (by linarith [hRlo_pos.trans_le hR_ge])
  have hN_le : 1 + ftlConst p / 2 ≤ Nmax := by dsimp [Nmax]; linarith
  obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp2
  have hpow_le : (1 + ftlConst p / 2) ^ (1 / dualExp p) ≤ Nmax :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith)
      ((div_le_one (zero_lt_one.trans hr1)).2 hr1.le)).trans ((Real.rpow_one _).trans_le hN_le)
  have hmp_le : mp p ≤ tildeKappa P :=
    (dStar_identities le_rfl hp2).2.1.trans ((by rw [barKappa_def]; exact min_le_left _ _ :
      barKappa p ≤ tildeKappa p).trans (by rw [tildeKappa_apply, tildeKappa_apply]; gcongr))
  dsimp only [hybridWidthBound]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (max_le_max hpow_le (Real.sqrt_le_sqrt
    (mul_le_mul hmp_le hN_le (by linarith : 0 ≤ 1 + ftlConst p / 2) htkP_nn))) 1) (by norm_num)

/-- Explicit asymptotically sharp small-loss coefficient for Algorithm 1 (`alg:one-clock`),
achieving `(2 + o(1)) p / log p` as `p → ∞` and matching `oneClockFiniteCoeff p` on `[2, P]`. -/
def oneClockSharpCoeff (p : ℝ) : ℝ :=
  if 130 ≤ p ∧ 1 < calibratedEntryRatio p then
    min (oneClockFiniteCoeff p) (max (powerBranchCoeff p) (oneClockRemBranchCoeff p))
  else oneClockFiniteCoeff p

/-- Pointwise unfolding of `oneClockSharpCoeff`. -/
theorem oneClockSharpCoeff_apply (p : ℝ) : oneClockSharpCoeff p =
    if 130 ≤ p ∧ 1 < calibratedEntryRatio p then
      min (oneClockFiniteCoeff p) (max (powerBranchCoeff p) (oneClockRemBranchCoeff p))
    else oneClockFiniteCoeff p := by rfl

/-- Explicit asymptotically sharp small-loss coefficient for Algorithm 2 (`alg:lp-hybrid`),
achieving `(2 + o(1)) p / log p` as `p → ∞` and remaining bounded on `[2, P]`. -/
def hybridSharpCoeff (p : ℝ) : ℝ :=
  let W := 155 * (1 + max ((1 + ftlConst p / 2) ^ (1 / dualExp p))
    (Real.sqrt (mp p * (1 + ftlConst p / 2))))
  if 130 ≤ p ∧ 1 < calibratedEntryRatio p then
    min W (max (powerBranchCoeff p) (hybridRemBranchCoeff p)) else W

/-- Pointwise unfolding of `hybridSharpCoeff`. -/
theorem hybridSharpCoeff_apply (p : ℝ) : hybridSharpCoeff p =
    let W := 155 * (1 + max ((1 + ftlConst p / 2) ^ (1 / dualExp p))
      (Real.sqrt (mp p * (1 + ftlConst p / 2))))
    if 130 ≤ p ∧ 1 < calibratedEntryRatio p then
      min W (max (powerBranchCoeff p) (hybridRemBranchCoeff p)) else W := by rfl

private lemma powerBranch_common_regret {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 130 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hΔ_lt : slack p θ T < min (d : ℝ) (Real.exp (Real.sqrt p))) {R V : ℝ} (hV_nn : 0 ≤ V)
    (hR_rad : R ≤ ftlRegret p θ T + 1 + slack p θ T + epsP p * (V + 2) ^ (1 / dualExp p))
    (hV_ctr : V + 2 ≤ (3 + ftlRegret p θ T + 2 * slack p θ T) / (1 - epsP p)) :
    R ≤ powerBranchCoeff p * (1 + widthProfile p (slack p θ T) d) := by
  have hp2 : 2 ≤ p := by linarith
  have hp_pos := zero_lt_two.trans_le hp2
  have h1me_pos : 0 < 1 - epsP p := by linarith [(epsP_lt_half_of_ge130 hp).1]
  have hpow_le : (V + 2) ^ (1 / dualExp p) ≤ V + 2 := by
    obtain ⟨hr1, _⟩ := one_lt_dualExp_le_two hp2
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) ((div_le_one
      (zero_lt_one.trans hr1)).2 hr1.le)).trans_eq (Real.rpow_one _)
  have hΔ_nn : 0 ≤ slack p θ T := slack_nonneg (by linarith) θ T
  have hW_eq : widthProfile p (slack p θ T) d = slack p θ T ^ (1 / dualExp p) := by
    rw [← realWidthProfile_nat]
    exact (realWidthProfile_branch hp2 hΔ_nn (by positivity)).1
      (hΔ_lt.trans_le (min_le_left _ _)).le
  let W := widthProfile p (slack p θ T) d; let E := Real.exp (1 / Real.sqrt p)
  let B1 := max 1 (ftlCutoffB p (powerBranchRbar p))
  let F := ftlRegret p θ T; let Δ := slack p θ T; let ε := epsP p
  have hW_nn : 0 ≤ W := widthProfile_nat_nonneg p hΔ_nn d
  have hΔ_le_expW : Δ ≤ E * W := by
    dsimp [E, W, Δ]; rw [hW_eq]; rcases eq_or_lt_of_le hΔ_nn with h0 | hpos
    · rw [← h0]; positivity
    · have hexp_sum : 1 / p + 1 / dualExp p = 1 := by
        rw [dualExp_apply]; field_simp [hp_pos.ne', (by linarith : p - 1 ≠ 0)]; ring
      have h1p_le : slack p θ T ^ (1 / p) ≤ Real.exp (1 / Real.sqrt p) := by
        refine (Real.rpow_le_rpow hΔ_nn (hΔ_lt.trans_le (min_le_right _ _)).le
          (one_div_nonneg.2 hp_pos.le)).trans_eq ?_
        rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 1; rw [mul_one_div, div_eq_div_iff hp_pos.ne' (Real.sqrt_pos.2 hp_pos).ne', one_mul]
        exact Real.mul_self_sqrt hp_pos.le
      nth_rw 1 [show slack p θ T = slack p θ T ^ (1 / p) * slack p θ T ^ (1 / dualExp p) by
        rw [← Real.rpow_add hpos, hexp_sum, Real.rpow_one]]
      exact mul_le_mul_of_nonneg_right h1p_le (Real.rpow_nonneg hΔ_nn _)
  have hRbar_pos : 0 < powerBranchRbar p := (powerBranchRbar_apply p).symm ▸
    div_pos hp_pos (pow_pos (Real.log_pos (by linarith [Real.exp_pos 1])) 2)
  have hftl_W : F ≤ 2 * (powerBranchRbar p + 1) + (B1 * E) * W := by
    linarith [ftl_regret_cutoff_le hp2 hRbar_pos θ T hθ,
      mul_le_mul_of_nonneg_left hΔ_le_expW (le_max_of_le_left zero_le_one : 0 ≤ B1)]
  have hcomb : R ≤ F / (1 - ε) + ((1 + ε) / (1 - ε)) * Δ + (1 + 3 * ε / (1 - ε)) := by
    have hmul_eps := mul_le_mul_of_nonneg_left (hpow_le.trans hV_ctr) (epsP_bounds hp2).1.le
    have heq : F + 1 + Δ + ε * ((3 + F + 2 * Δ) / (1 - ε)) =
        F / (1 - ε) + ((1 + ε) / (1 - ε)) * Δ + (1 + 3 * ε / (1 - ε)) := by
      dsimp [ε]; field_simp [h1me_pos.ne']; ring
    linarith
  have hmul1 : F / (1 - ε) ≤ (2 * powerBranchRbar p + 2) / (1 - ε) + (B1 * E / (1 - ε)) * W :=
    (div_le_div_of_nonneg_right hftl_W h1me_pos.le).trans_eq (by ring)
  have hmul2 : ((1 + ε) / (1 - ε)) * Δ ≤ ((1 + ε) * E / (1 - ε)) * W :=
    (mul_le_mul_of_nonneg_left hΔ_le_expW
      (div_nonneg (by linarith [(epsP_bounds hp2).1.le]) h1me_pos.le)).trans_eq (by ring)
  have hsum : (B1 * E / (1 - ε)) * W + ((1 + ε) * E / (1 - ε)) * W =
      ((B1 + 1 + ε) * E / (1 - ε)) * W := by ring
  nlinarith [(by rw [powerBranchCoeff_apply]; exact le_max_left _ _ :
      (2 * powerBranchRbar p + 2) / (1 - ε) + 1 + 3 * ε / (1 - ε) ≤ powerBranchCoeff p),
    (by rw [powerBranchCoeff_apply]; exact le_max_right _ _ :
      (B1 + 1 + ε) * E / (1 - ε) ≤ powerBranchCoeff p)]

private lemma ftl_regret_rem_regime_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 130 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hΔ_ge : min (d : ℝ) (Real.exp (Real.sqrt p)) ≤ slack p θ T) :
    1 ≤ slack p θ T ∧ ftlRegret p θ T ≤ (8 + 2 * Real.sqrt p) * slack p θ T := by
  have hΔ_nn : 0 ≤ slack p θ T := slack_nonneg (by linarith) θ T
  refine ⟨(le_min (by exact_mod_cast hd) (Real.one_le_exp (Real.sqrt_nonneg p))).trans hΔ_ge, ?_⟩
  rcases le_or_gt (Real.exp (Real.sqrt p)) (slack p θ T) with hexp | hexp_lt
  · exact (ftl_regret_large_slack_le hp θ T hθ hexp).trans
      (mul_le_mul_of_nonneg_right (by linarith) hΔ_nn)
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hd_le := (min_le_iff.1 hΔ_ge).resolve_right (not_le.2 hexp_lt)
    linarith [ftl_regret_global_le hp θ T hθ]

private lemma rem_radial_of_width_bound {d : ℕ} {p c V R Δ : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (hc_nn : 0 ≤ c) (hV_nn : 0 ≤ V) (hΔ_nn : 0 ≤ Δ) (hV_le : V ≤ (26 + 4 * Real.sqrt p) * Δ)
    (hR : R ≤ c * (1 + realWidthProfile p V (dStar d p))) :
    R ≤ c * (1 + max ((26 + 4 * Real.sqrt p) ^ (1 / dualExp p))
      (Real.sqrt (mp p * (26 + 4 * Real.sqrt p)))) * (1 + widthProfile p Δ d) := by
  have hW_le := (realWidthProfile_mono hp (zero_le_one.trans (dStar_identities hd hp).2.2.2.1)
    hV_nn hV_le).trans (realWidthProfile_scale hd hp (by positivity : 0 ≤ 26 + 4 * Real.sqrt p)
      hΔ_nn)
  have hW_nn : 0 ≤ widthProfile p Δ d := widthProfile_nat_nonneg p hΔ_nn d
  let M := max ((26 + 4 * Real.sqrt p) ^ (1 / dualExp p))
    (Real.sqrt (mp p * (26 + 4 * Real.sqrt p)))
  have hM_nn : 0 ≤ M := le_max_of_le_left (Real.rpow_nonneg (by positivity) _)
  have h1 : 1 + M * widthProfile p Δ d ≤ (1 + M) * (1 + widthProfile p Δ d) := by nlinarith
  exact (hR.trans (by gcongr)).trans ((mul_le_mul_of_nonneg_left h1 hc_nn).trans_eq (by ring))

private lemma algOneClock_rem_crossed_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 130 ≤ p)
    (hL1 : 1 < calibratedEntryRatio p) (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hex : ∃ n < T, dStar d p ≤ (algOneClockState p θ n).shiftedSum) :
    regret p (algOneClockAction p θ) θ T ≤
      oneClockRemBranchCoeff p * (1 + widthProfile p (slack p θ T) d) := by
  have hp2 : 2 ≤ p := by linarith
  have hΔ_nn : 0 ≤ slack p θ T := slack_nonneg (by linarith) θ T
  have hentry := algOneClock_entry_slack_le hd hp θ T hθ hex
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_le_Δ : (d : ℝ) ≤ slack p θ T := by
    nlinarith [mul_le_mul_of_nonneg_right hL1.le (Nat.cast_nonneg d)]
  have hW_Δ : widthProfile p (slack p θ T) d =
      (d : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt (slack p θ T) := by
    rw [← realWidthProfile_nat]; exact (realWidthProfile_branch hp2 hΔ_nn (by positivity)).2 hd_le_Δ
  let R := regret p (algOneClockAction p θ) θ T; let Δ := slack p θ T
  let S := shiftedLossSum p (algOneClockAction p θ) θ T; let L := calibratedEntryRatio p
  let A := hybridC p + 1 / Real.sqrt 2; let B := tuningUpsilon p + 1 + 1 / Real.sqrt 2
  have hbud := standalone_regret_tuning_bound hd hp2 θ T hθ; dsimp only at hbud
  have hS_eq : S = Δ + R := shiftedLossSum_eq_slack_add_regret p (algOneClockAction p θ) θ T
  have hS_nn : 0 ≤ S := by
    dsimp [S]; rw [← ((algOneClock_state_spec hd hp2 θ).1 T).2.1]
    exact ((algOneClock_state_spec hd hp2 θ).1 T).2.2.1
  have hinv2 := one_div_sqrt_two_lt_one
  have hA_nn : 0 ≤ A := by have := (one_lt_hybridC_lt_two hp2).1; positivity
  have hB_nn : 0 ≤ B := by
    have hups : 0 ≤ tuningUpsilon p := by
      have he := (epsP_bounds hp2).1.le
      rw [tuningUpsilon_apply, tuningUpsilon0_def]
      refine add_nonneg (le_max_of_le_left (mul_nonneg (by positivity)
        (Real.rpow_nonneg he _))) ?_; split_ifs <;> linarith
    positivity
  have hB_le15 : B ≤ 15 := by dsimp [B]; linarith [(tuningUpsilon_bounds hp2).2.1]
  obtain ⟨hm1, _, _, _, _, hsqrt_d⟩ := dStar_identities hd hp2
  let D : ℝ := (d : ℝ) ^ (1 / 2 - 1 / p); let b : ℝ := B * Real.sqrt (mp p) * D
  have hR_quad : R ≤ A + b * Real.sqrt (Δ + R) := by
    rw [tuningCap_apply, ← realWidthProfile_apply] at hbud
    have hW_S : realWidthProfile p S (dStar d p) ≤ dStar d p ^ (1 / 2 - 1 / p) * Real.sqrt S := by
      rw [realWidthProfile_apply]; exact min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left hW_S hB_nn; rw [hsqrt_d, hS_eq] at h2
    dsimp [A, B, R, b] at h2 ⊢; rw [← hS_eq] at h2 ⊢; linarith
  have hcl := exact_closure hA_nn (by positivity : 0 ≤ b) hΔ_nn (hS_eq ▸ hS_nn) hR_quad
  have hb_sq : b ^ 2 = B ^ 2 * mp p * D ^ 2 := by
    dsimp [b]; rw [mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hm1)]
  have hD2_le : D ^ 2 ≤ widthProfile p Δ d / Real.sqrt L := by
    have hD_le_sq : D ≤ Real.sqrt (d : ℝ) := (Real.rpow_le_rpow_of_exponent_le hd1
      (sub_le_self _ (one_div_nonneg.2 (by linarith)))).trans_eq (Real.sqrt_eq_rpow _).symm
    have hsq_ratio : Real.sqrt (d : ℝ) ≤ Real.sqrt Δ / Real.sqrt L := by
      rw [← Real.sqrt_div hΔ_nn]
      exact Real.sqrt_le_sqrt ((le_div_iff₀ (zero_lt_one.trans hL1)).2 (by linarith [hentry]))
    have h1 := mul_le_mul_of_nonneg_left (hD_le_sq.trans hsq_ratio) (by positivity : 0 ≤ D)
    rw [← sq] at h1; exact h1.trans_eq (by rw [hW_Δ]; exact (mul_div_assoc D _ _).symm)
  have h2 : (3 / 2 : ℝ) * B ^ 2 * mp p * D ^ 2 ≤
      (675 / 2 : ℝ) * (mp p / Real.sqrt L) * widthProfile p Δ d :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (by nlinarith : (3 / 2 : ℝ) * B ^ 2 ≤ 675 / 2)
      (zero_le_one.trans hm1)) hD2_le (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hW_nn : 0 ≤ widthProfile p Δ d := widthProfile_nat_nonneg p hΔ_nn d
  have h3 : B * Real.sqrt (mp p) * (D * Real.sqrt Δ) ≤
      15 * Real.sqrt (mp p) * widthProfile p Δ d := by rw [← hW_Δ]; gcongr
  have h1 : (3 / 2 : ℝ) * A ≤ 9 / 2 := by dsimp [A]; linarith [(one_lt_hybridC_lt_two hp2).2]
  have hbd : R ≤ (9 / 2 : ℝ) +
      ((675 / 2 : ℝ) * (mp p / Real.sqrt L) + 15 * Real.sqrt (mp p)) * widthProfile p Δ d := by
    rw [hb_sq] at hcl; dsimp [b] at hcl; linarith
  nlinarith [hbd, hW_nn,
    (by rw [oneClockRemBranchCoeff_apply]; exact le_trans (le_max_left _ _) (le_max_right _ _) :
      (9 / 2 : ℝ) ≤ oneClockRemBranchCoeff p),
    (by rw [oneClockRemBranchCoeff_apply]; exact le_trans (le_max_right _ _) (le_max_right _ _) :
      (675 / 2 : ℝ) * (mp p / Real.sqrt L) + 15 * Real.sqrt (mp p) ≤ oneClockRemBranchCoeff p)]

private lemma algOneClock_rem_radial_le {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 130 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1)
    (hrem : min (d : ℝ) (Real.exp (Real.sqrt p)) ≤ slack p θ T)
    (hrad : ∀ t < T, (algOneClockState p θ t).shiftedSum < dStar d p) :
    regret p (algOneClockAction p θ) θ T ≤
      oneClockRemBranchCoeff p * (1 + widthProfile p (slack p θ T) d) := by
  have hp2 : 2 ≤ p := by linarith
  have heps := epsP_lt_half_of_ge130 hp
  have hΔ_nn : 0 ≤ slack p θ T := slack_nonneg (by linarith) θ T
  obtain ⟨h1_Δ, hftl_rem⟩ := ftl_regret_rem_regime_le hd hp θ T hθ hrem
  have hctr := (algOneClock_radial_counter_le hd hp2 θ T hθ hrad).2 (by linarith [heps.1])
  have hS_le : (algOneClockState p θ T).shiftedSum ≤ (26 + 4 * Real.sqrt p) * slack p θ T := by
    have hnn : 0 ≤ 3 + ftlRegret p θ T + 2 * slack p θ T := by
      linarith [ftlRegret_nonneg (by linarith : 1 < p) θ T]
    have h2 : (algOneClockState p θ T).shiftedSum + 2 ≤
        2 * (3 + ftlRegret p θ T + 2 * slack p θ T) :=
      hctr.trans ((div_le_iff₀ (by linarith [heps.1] : 0 < 1 - epsP p)).2 (by nlinarith [heps.1]))
    linarith
  have hS_nn : 0 ≤ (algOneClockState p θ T).shiftedSum :=
    ((algOneClock_state_spec hd hp2 θ).1 T).2.2.1
  have hreg_le15 : regret p (algOneClockAction p θ) θ T ≤
      15 * (1 + realWidthProfile p (algOneClockState p θ T).shiftedSum (dStar d p)) := by
    have hbud := standalone_regret_tuning_bound hd hp2 θ T hθ; dsimp only at hbud
    rw [tuningCap_apply, ← realWidthProfile_apply,
      ← ((algOneClock_state_spec hd hp2 θ).1 T).2.1] at hbud
    nlinarith [hbud, one_div_sqrt_two_lt_one, realWidthProfile_nonneg p hS_nn
      (zero_le_one.trans (dStar_identities hd hp2).2.2.2.1),
      (tuningUpsilon_bounds hp2).2.1, (one_lt_hybridC_lt_two hp2).2]
  refine (rem_radial_of_width_bound hd hp2 (by norm_num) hS_nn hΔ_nn hS_le hreg_le15).trans
    (mul_le_mul_of_nonneg_right ((oneClockRemBranchCoeff_apply p).symm ▸ le_max_left _ _)
      (by linarith [widthProfile_nat_nonneg p hΔ_nn d]))

/-- Pathwise small-loss regret bound for Algorithm 1 (`alg:one-clock`) with the sharp coefficient
`oneClockSharpCoeff p` valid for all `1 ≤ d`, `2 ≤ p`, `T`, and unit dual-norm losses. -/
theorem algOneClock_sharp_regret {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    regret p (algOneClockAction p θ) θ T ≤
      oneClockSharpCoeff p * (1 + widthProfile p (slack p θ T) d) := by
  have hfin := algOneClock_finite_regret hd hp θ T hθ
  rw [oneClockSharpCoeff_apply]; split_ifs with hcond
  · obtain ⟨hp130, hL1⟩ := hcond
    have hΔ_nn : 0 ≤ slack p θ T := slack_nonneg (by linarith) θ T
    have h1W_nn : 0 ≤ 1 + widthProfile p (slack p θ T) d := by
      linarith [widthProfile_nat_nonneg p hΔ_nn d]
    rw [min_mul_of_nonneg _ _ h1W_nn]; refine le_min hfin ?_
    rcases lt_or_ge (slack p θ T) (min (d : ℝ) (Real.exp (Real.sqrt p))) with hsmall | hrem
    · have hrad : ∀ t < T, (algOneClockState p θ t).shiftedSum < dStar d p := fun t ht ↦ by
        by_contra hge; push Not at hge
        have hentry := algOneClock_entry_slack_le hd hp130 θ T hθ ⟨t, ht, hge⟩
        nlinarith [mul_lt_mul_of_pos_right hL1 (by positivity : (0 : ℝ) < d),
          hsmall.trans_le (min_le_left _ _)]
      have hctr := algOneClock_radial_counter_le hd hp θ T hθ hrad
      exact (powerBranch_common_regret hd hp130 θ T hθ hsmall
        ((algOneClock_state_spec hd hp θ).1 T).2.2.1 hctr.1
        (hctr.2 (by linarith [(epsP_lt_half_of_ge130 hp130).1]))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) h1W_nn)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) h1W_nn)
      by_cases hex : ∃ n < T, dStar d p ≤ (algOneClockState p θ n).shiftedSum
      · exact algOneClock_rem_crossed_le hd hp130 hL1 θ T hθ hex
      · push Not at hex; exact algOneClock_rem_radial_le hd hp130 θ T hθ hrem hex
  · exact hfin

/-- Pathwise small-loss regret bound for Algorithm 2 (`alg:lp-hybrid`) with the sharp coefficient
`hybridSharpCoeff p` valid for all `1 ≤ d`, `2 ≤ p`, `T`, and unit dual-norm losses. -/
theorem algLpHybrid_sharp_regret {d : ℕ} {p : ℝ} (hd : 1 ≤ d) (hp : 2 ≤ p)
    (θ : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (hθ : ∀ t < T, supportFun p (θ t) ≤ 1) :
    regret p (algLpHybridAction p θ) θ T ≤
      hybridSharpCoeff p * (1 + widthProfile p (slack p θ T) d) := by
  have hfin := algLpHybrid_widthBound_regret hd hp θ T hθ
  rw [hybridSharpCoeff_apply]; dsimp only; split_ifs with hcond
  · obtain ⟨hp130, hL1⟩ := hcond
    have hΔ_nn : 0 ≤ slack p θ T := slack_nonneg (by linarith) θ T
    have h1W_nn : 0 ≤ 1 + widthProfile p (slack p θ T) d := by
      linarith [widthProfile_nat_nonneg p hΔ_nn d]
    rw [min_mul_of_nonneg _ _ h1W_nn]; refine le_min hfin ?_
    rcases lt_or_ge (slack p θ T) (min (d : ℝ) (Real.exp (Real.sqrt p))) with hsmall | hrem
    · have hrad : ∀ t < T, (algLpHybridState p θ t).mode = .ftrl →
          (algLpHybridState p θ t).U < dStar d p := fun t ht _ ↦ by
        by_contra hge; push Not at hge
        have hentry := algLpHybrid_entry_slack_le hd hp130 θ T hθ ⟨t, ht, hge⟩
        nlinarith [mul_lt_mul_of_pos_right hL1 (by positivity : (0 : ℝ) < d),
          hsmall.trans_le (min_le_left _ _)]
      have hctr := algLpHybrid_radial_counter_le hd hp θ T hθ
      exact (powerBranch_common_regret hd hp130 θ T hθ hsmall
        ((algLpHybrid_state_spec hd hp θ).1 T).2.2.1 (hctr.1 hrad)
        (hctr.2 (by linarith [(epsP_lt_half_of_ge130 hp130).1]))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) h1W_nn)
    · obtain ⟨_, hftl_rem⟩ := ftl_regret_rem_regime_le hd hp130 θ T hθ hrem
      have hU_le : (algLpHybridState p θ T).U ≤ (26 + 4 * Real.sqrt p) * slack p θ T := by
        have := algLpHybrid_U_le hd hp θ T hθ
        linarith [ftlRegret_nonneg (by linarith : 1 < p) θ T, hftl_rem]
      exact ((rem_radial_of_width_bound hd hp (by norm_num)
        ((algLpHybrid_state_spec hd hp θ).1 T).2.2.1 hΔ_nn hU_le
        (algLpHybrid_width_rate hd hp θ T hθ)).trans_eq
        (by rw [← hybridRemBranchCoeff_apply])).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) h1W_nn)
  · exact hfin

/-- Upper bound `oneClockSharpCoeff p ≤ oneClockFiniteCoeff p`. -/
theorem oneClockSharpCoeff_le_finite (p : ℝ) : oneClockSharpCoeff p ≤ oneClockFiniteCoeff p := by
  rw [oneClockSharpCoeff_apply]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

/-- Nonnegativity of `oneClockSharpCoeff p` for `2 ≤ p`. -/
theorem oneClockSharpCoeff_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ oneClockSharpCoeff p :=
  nonneg_of_hasSmallLossCoeffFor (by linarith) (hasSmallLossCoeffFor_algOneClockFamily hp
    fun _ _ hd θ hθ ↦ algOneClock_sharp_regret hd hp θ _ hθ)

/-- Nonnegativity of `hybridSharpCoeff p` for `2 ≤ p`. -/
theorem hybridSharpCoeff_nonneg {p : ℝ} (hp : 2 ≤ p) : 0 ≤ hybridSharpCoeff p :=
  nonneg_of_hasSmallLossCoeffFor (by linarith) (hasSmallLossCoeffFor_algLpHybridFamily hp
    fun _ _ hd θ hθ ↦ algLpHybrid_sharp_regret hd hp θ _ hθ)

/-- Local boundedness of `oneClockSharpCoeff p` on `[2, P]` for every `P ≥ 2`. -/
theorem oneClockSharpCoeff_bdd_on_Icc {P : ℝ} (hP : 2 ≤ P) :
    ∃ M : ℝ, ∀ p ∈ Set.Icc (2 : ℝ) P, oneClockSharpCoeff p ≤ M :=
  have ⟨M, hM⟩ := oneClockFiniteCoeff_bdd_on_Icc hP
  ⟨M, fun p hp ↦ (oneClockSharpCoeff_le_finite p).trans (hM p hp)⟩

/-- Local boundedness of `hybridSharpCoeff p` on `[2, P]` for every `P ≥ 2`. -/
theorem hybridSharpCoeff_bdd_on_Icc {P : ℝ} (hP : 2 ≤ P) :
    ∃ M : ℝ, ∀ p ∈ Set.Icc (2 : ℝ) P, hybridSharpCoeff p ≤ M := by
  obtain ⟨M, hM⟩ := hybridFiniteCoeff_bdd_on_Icc_aux hP
  refine ⟨M, fun p hp ↦ le_trans ?_ (hM p hp)⟩
  rw [hybridSharpCoeff_apply]; dsimp only; split_ifs <;> [exact min_le_left _ _; exact le_rfl]

private lemma squeeze_sharp_coeff {f rem : ℝ → ℝ}
    (hlow : ∀ᶠ p : ℝ in atTop, (2 - 40 / Real.log p) * (p / Real.log p) ≤ f p)
    (hupp : ∀ᶠ p : ℝ in atTop, f p ≤ max (powerBranchCoeff p) (rem p))
    (hrem : Tendsto (fun p : ℝ ↦ rem p * Real.log p / (2 * p)) atTop (𝓝 0)) :
    Tendsto (fun p : ℝ ↦ f p * Real.log p / (2 * p)) atTop (𝓝 1) := by
  have hupp_lim := powerBranchCoeff_asymp.max hrem; rw [max_eq_left zero_le_one] at hupp_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_sub_const_div_log 1 20) hupp_lim ?_ ?_
  · filter_upwards [hlow, eventually_ge_atTop (4096 : ℝ)] with p hf hp4096
    have hp_pos : 0 < p := by linarith
    have hlp_pos := Real.log_pos (by linarith : 1 < p)
    have h1 := mul_le_mul_of_nonneg_right hf (div_nonneg hlp_pos.le (by linarith : 0 ≤ 2 * p))
    have heq : (2 - 40 / Real.log p) * (p / Real.log p) * (Real.log p / (2 * p)) =
        1 - 20 / Real.log p := by field_simp [hlp_pos.ne', hp_pos.ne']; ring
    linarith [show f p * (Real.log p / (2 * p)) = f p * Real.log p / (2 * p) by ring]
  · filter_upwards [hupp, eventually_gt_atTop (1 : ℝ)] with p hf hp1
    have hfac_nn : 0 ≤ Real.log p / (2 * p) := div_nonneg (Real.log_pos hp1).le (by linarith)
    have h1 := mul_le_mul_of_nonneg_right hf hfac_nn; rw [max_mul_of_nonneg _ _ hfac_nn] at h1
    exact (h1.trans_eq' (by ring)).trans_eq (by congr 1 <;> ring)

/-- Sharp asymptotic upper bound: `oneClockSharpCoeff p ~ 2 p / log p` as `p → ∞`. -/
theorem oneClockCoeffAsymp :
    Tendsto (fun p : ℝ ↦ oneClockSharpCoeff p * Real.log p / (2 * p)) atTop (𝓝 1) :=
  squeeze_sharp_coeff (eventually_atTop.2 ⟨4096, fun _ hp ↦ hasSmallLossCoeffFor_lower_bound hp
    (hasSmallLossCoeffFor_algOneClockFamily (by linarith) fun _ _ hd θ hθ ↦
      algOneClock_sharp_regret hd (by linarith) θ _ hθ)⟩)
    (by filter_upwards [eventually_ge_atTop (130 : ℝ),
          calibratedEntryRatio_tendsto_atTop.eventually_gt_atTop 1] with p hp130 hL1
        rw [oneClockSharpCoeff_apply, ite_eq_left ⟨hp130, hL1⟩]; exact min_le_right _ _)
    oneClockRemBranchCoeff_asymp

/-- Sharp asymptotic upper bound: `hybridSharpCoeff p ~ 2 p / log p` as `p → ∞`. -/
theorem hybridCoeffAsymp :
    Tendsto (fun p : ℝ ↦ hybridSharpCoeff p * Real.log p / (2 * p)) atTop (𝓝 1) :=
  squeeze_sharp_coeff (eventually_atTop.2 ⟨4096, fun _ hp ↦ hasSmallLossCoeffFor_lower_bound hp
    (hasSmallLossCoeffFor_algLpHybridFamily (by linarith) fun _ _ hd θ hθ ↦
      algLpHybrid_sharp_regret hd (by linarith) θ _ hθ)⟩)
    (by filter_upwards [eventually_ge_atTop (130 : ℝ),
          calibratedEntryRatio_tendsto_atTop.eventually_gt_atTop 1] with p hp130 hL1
        rw [hybridSharpCoeff_apply]; dsimp only; rw [ite_eq_left ⟨hp130,
          hL1⟩]; exact min_le_right _ _)
    hybridRemBranchCoeff_asymp

end SharpCoefficientsDefsAndProofs

end Papers.arxiv_2610_36097
