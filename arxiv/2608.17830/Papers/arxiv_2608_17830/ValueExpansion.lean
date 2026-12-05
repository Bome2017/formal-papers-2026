module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Cipolla, Oliver Stein, Alain
   Zemkoho, "A single loop method for quadratic minmax optimization", arXiv:2608.17830,
   https://arxiv.org/abs/2608.17830. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17830.Basic
public import Papers.arxiv_2608_17830.NonDegeneracy
public import Papers.arxiv_2608_17830.EpiRegularity
public import Papers.arxiv_2608_17830.AlternativeCones
public import Papers.arxiv_2608_17830.InnerStability

import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Second-Order Expansion and Epi-Regularity of the Inner Value Function `φ`

Formalization of `eq:phi_sup`, `eq:NablaPhi`, and `eq:Varphi2Primes` (`MinMax.tex:2259,
2315-2346`) from Appendix A of Stefano Cipolla, Oliver Stein, and Alain Zemkoho, *A single loop
method for quadratic minmax optimization* (`arXiv:2608.17830`):

- `QuadraticMinMaxProblem.phiExt`: extended-real inner supremum `φ(x)` taking `(P.optimalValue x)`
  when `Y(x)` is nonempty and `⊥` otherwise.
- `QuadraticMinMaxProblem.isSecondOrderEpiRegularAt_phiExt`: first- and second-order directional
  derivatives and second-order epi-regularity of `φ` at `x̄` under `InnerKKT`, `(ILICQ)`, and
  `(ISOSC')` (without requiring inner strict complementarity `(ISCS)`).

## Formalization Notes

None (notes the sign typo `- A_Iᵀ λ_I` in `MinMax.tex:2337`: under `InnerKKT`, the inner
multiplier signs yield `∇φ(x̄) = Q_{11} x̄ + Q_{12} ȳ + c_x + A_Iᵀ λ_I`).
-/

public section

open Matrix Set Filter
open scoped Topology BigOperators

namespace Papers.arxiv_2608_17830

namespace QuadraticMinMaxProblem

section ValueExpansion

variable {n m p q : ℕ} (P : QuadraticMinMaxProblem n m p q)

/-- Extended-real-valued inner supremum `φ(x)` (`eq:phi_sup`, `MinMax.tex:2259`):
equals `(P.optimalValue x : EReal)` when `Y(x)` is nonempty, and `⊥` otherwise. -/
@[expose] noncomputable def phiExt (x : Fin n → ℝ) : EReal := by
  classical
  exact if (P.innerSet x).Nonempty then (P.optimalValue x : EReal) else ⊥

theorem phiExt_eq_of_nonempty {x : Fin n → ℝ} (hx : (P.innerSet x).Nonempty) :
    P.phiExt x = (P.optimalValue x : EReal) := by
  classical
  simp only [phiExt]; split_ifs; rfl

theorem phiExt_eq_of_mem_outerSet {x : Fin n → ℝ} (hx : x ∈ P.outerSet) :
    P.phiExt x = (P.optimalValue x : EReal) :=
  P.phiExt_eq_of_nonempty (let ⟨y, hy⟩ := P.nonempty_innerOptSet hx; ⟨y, hy.1⟩)

private lemma tendsto_of_inv_smul {k : ℕ} {path : ℝ → Fin k → ℝ}
    (hpath : Tendsto (fun t : ℝ ↦ t⁻¹ • path t) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto path (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h0 : path =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t • (t⁻¹ • path t) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht0
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht0), one_smul]
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  exact Tendsto.congr' h0.symm (by simpa using hid.smul hpath)

/-- Step 1 of `isSecondOrderEpiRegularAt_phiExt`: nonemptiness of `\mathcal{Z}_d`. -/
private lemma innerSecondOrderTangentSet_nonempty_of_hasILICQ
    {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hkkt : P.InnerKKT xBar yBar lamI sI) (hILICQ : P.HasILICQ yBar)
    (hISOSC' : P.HasISOSCPrime xBar yBar) (d : Fin n → ℝ) :
    (P.innerSecondOrderTangentSet xBar yBar sI lamI d).Nonempty := by
  obtain ⟨R_inv, hR_BI, hR_act, hfeas_ev⟩ :=
    P.exists_inner_feasible_perturbation_of_hasILICQ hkkt hILICQ
  obtain ⟨M_lip, _, hlip_ev⟩ := P.innerOptSet_lipschitz_bound hkkt hILICQ hISOSC'
  have hex_ev := P.exists_mem_innerOptSet_of_nonempty hkkt hISOSC'
  have hval_bar : P.optimalValue xBar = P.obj xBar yBar :=
    P.optimalValue_eq_of_mem_innerOptSet (P.mem_innerOptSet_of_innerKKT hkkt)
  let tSeq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < tSeq k := fun k ↦ one_div_pos.mpr (Nat.cast_add_one_pos k)
  have ht_tend : Tendsto tSeq atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx_tend : Tendsto (fun k ↦ xBar + tSeq k • d) atTop (𝓝 xBar) := by
    have hc : Continuous fun t : ℝ ↦ xBar + t • d :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [Function.comp_def, zero_smul, add_zero] using (hc.tendsto 0).comp ht_tend
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx_tend.eventually (hfeas_ev.and (hlip_ev.and hex_ev)))
  choose ySeq hySeq_opt _ using fun k : ℕ ↦
    (hN (k + N) (Nat.le_add_left N k)).2.2 ⟨_, (hN (k + N) (Nat.le_add_left N k)).1⟩
  let eSeq : ℕ → Fin m → ℝ := fun k ↦ (tSeq (k + N))⁻¹ • (ySeq k - yBar)
  have he_bdd : ∀ k, ‖eSeq k‖ ≤ M_lip * ‖d‖ + 1 := fun k ↦ by
    have hlip := (hN (k + N) (Nat.le_add_left N k)).2.1 (ySeq k) (hySeq_opt k)
    have hdx : xBar + tSeq (k + N) • d - xBar = tSeq (k + N) • d := add_sub_cancel_left _ _
    rw [hdx, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos _)] at hlip
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ht_pos _)),
      inv_mul_le_iff₀ (ht_pos _)]
    nlinarith [ht_pos (k + N)]
  obtain ⟨e0, _, φ, hφ_mono, he_tend⟩ :=
    (isCompact_closedBall (0 : Fin m → ℝ) (M_lip * ‖d‖ + 1)).tendsto_subseq (x := eSeq) fun k ↦ by
      simpa [Metric.mem_closedBall, dist_eq_norm] using he_bdd k
  have he0_nn : ∀ j ∈ activeY yBar, 0 ≤ e0 j := fun j hj ↦
    ge_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp he_tend)
      (Eventually.of_forall fun k ↦ by
        have hyj := (hySeq_opt (φ k)).1.2 j
        change 0 ≤ (tSeq (φ k + N))⁻¹ * (ySeq (φ k) j - yBar j)
        rw [mem_activeY_iff.mp hj, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr (ht_pos _).le) hyj)
  have hBI_e0 : P.BI *ᵥ e0 = 0 - P.AI *ᵥ d := by
    have hc : Tendsto (fun k ↦ P.BI *ᵥ eSeq (φ k)) atTop (𝓝 (P.BI *ᵥ e0)) :=
      (P.BI.mulVecLin.toContinuousLinearMap.continuous.tendsto e0).comp he_tend
    have heq : (fun k ↦ P.BI *ᵥ eSeq (φ k)) = fun _ ↦ -(P.AI *ᵥ d) := by
      ext k i
      have h1 := congrFun (hySeq_opt (φ k)).1.1 i
      have h2 := congrFun hkkt.1.1 i
      simp only [eSeq, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, Pi.smul_apply,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul] at h1 h2 ⊢
      have hBI_diff : (P.BI *ᵥ ySeq (φ k)) i - (P.BI *ᵥ yBar) i =
          -(tSeq (φ k + N) * (P.AI *ᵥ d) i) := by linarith
      rw [hBI_diff, mul_neg, ← mul_assoc, inv_mul_cancel₀ (ht_pos (φ k + N)).ne', one_mul]
    rw [heq] at hc
    exact tendsto_nhds_unique hc (by simp)
  have hs_e0 : sI ⬝ᵥ e0 = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ by
      by_cases hj : j ∈ activeY yBar
      · exact mul_nonneg (hkkt.2.1 j) (he0_nn j hj)
      · have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
        rw [hs0, zero_mul])
    let η : Fin m → ℝ := R_inv (-(P.AI *ᵥ d))
    have hfeas_η : ∀ t : ℝ, P.AI *ᵥ (t • d) + P.BI *ᵥ (t • η) = 0 := fun t ↦ by
      dsimp only [η]; rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hR_BI, smul_neg, add_neg_cancel]
    have hs_η : sI ⬝ᵥ η = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hj : j ∈ activeY yBar
      · dsimp only [η]; rw [hR_act _ j hj, mul_zero]
      · have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
        rw [hs0, zero_mul]
    have hquad_η : ∀ t : ℝ, (Sum.elim (t • d) (t • η)) ⬝ᵥ
        (P.jointQ *ᵥ Sum.elim (t • d) (t • η)) =
        t ^ 2 * ((Sum.elim d η) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d η)) := fun t ↦ by
      have hsum : Sum.elim (t • d) (t • η) = t • Sum.elim d η := by ext (i | j) <;> rfl
      rw [hsum, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    have hquad_e : ∀ k, (Sum.elim (tSeq (φ k + N) • d) (ySeq (φ k) - yBar)) ⬝ᵥ
        (P.jointQ *ᵥ Sum.elim (tSeq (φ k + N) • d) (ySeq (φ k) - yBar)) =
        tSeq (φ k + N) ^ 2 * ((Sum.elim d (eSeq (φ k))) ⬝ᵥ
          (P.jointQ *ᵥ Sum.elim d (eSeq (φ k)))) := fun k ↦ by
      have hy_eq : ySeq (φ k) - yBar = tSeq (φ k + N) • eSeq (φ k) := by
        simp [eSeq, smul_smul, mul_inv_cancel₀ (ht_pos _).ne']
      have hsum : Sum.elim (tSeq (φ k + N) • d) (ySeq (φ k) - yBar) =
          tSeq (φ k + N) • Sum.elim d (eSeq (φ k)) := by rw [hy_eq]; ext (i | j) <;> rfl
      rw [hsum, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    have hlim : Tendsto (fun k ↦ (1 / 2 : ℝ) * tSeq (φ k + N) *
        ((Sum.elim d (eSeq (φ k))) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d (eSeq (φ k))) -
          (Sum.elim d η) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d η))) atTop (𝓝 0) := by
      have ht0 : Tendsto (fun k ↦ (1 / 2 : ℝ) * tSeq (φ k + N)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
          (ht_tend.comp ((tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop))
      have hc : Continuous fun e : Fin m → ℝ ↦
          (Sum.elim d e) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d e) -
            (Sum.elim d η) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d η) := by
        have h1 : Continuous fun e : Fin m → ℝ ↦ Sum.elim d e :=
          continuous_pi fun idx ↦ match idx with
            | Sum.inl _ => continuous_const
            | Sum.inr j => continuous_apply j
        exact (h1.dotProduct (P.jointQ.mulVecLin.toContinuousLinearMap.continuous.comp h1)).sub
          continuous_const
      simpa using ht0.mul ((hc.tendsto e0).comp he_tend)
    refine le_of_tendsto_of_tendsto
      (((continuous_const (y := sI).dotProduct continuous_id).tendsto e0).comp he_tend) hlim
      (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    have hfeas_y : P.AI *ᵥ (tSeq (φ k + N) • d) + P.BI *ᵥ (ySeq (φ k) - yBar) = 0 := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub]; ext i
      have h1 := congrFun (hySeq_opt (φ k)).1.1 i
      have h2 := congrFun hkkt.1.1 i
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        Pi.sub_apply, Pi.zero_apply, smul_eq_mul] at h1 h2 ⊢
      linarith
    have hfeas_η_mem :
        yBar + tSeq (φ k + N) • η ∈ P.innerSet (xBar + tSeq (φ k + N) • d) := by
      have heq : yBar + tSeq (φ k + N) • η =
          yBar + R_inv (-(P.AI *ᵥ (xBar + tSeq (φ k + N) • d - xBar))) := by
        rw [add_sub_cancel_left]; dsimp only [η]
        rw [Matrix.mulVec_smul, ← smul_neg, map_smul]
      rw [heq]; exact (hN (φ k + N) (Nat.le_add_left N _)).1
    have hle_opt : P.obj (xBar + tSeq (φ k + N) • d) (yBar + tSeq (φ k + N) • η) ≤
        P.obj (xBar + tSeq (φ k + N) • d) (ySeq (φ k)) :=
      (hySeq_opt (φ k)).2 _ hfeas_η_mem
    have h1 := P.obj_add_sub_obj_of_innerKKT hkkt (hfeas_η (tSeq (φ k + N)))
    have h2 := P.obj_add_sub_obj_of_innerKKT hkkt hfeas_y
    rw [dotProduct_smul, dotProduct_smul, hs_η, smul_zero, sub_zero, hquad_η] at h1
    rw [add_sub_cancel, dotProduct_smul, hquad_e] at h2
    have hse : sI ⬝ᵥ eSeq (φ k) = (tSeq (φ k + N))⁻¹ * (sI ⬝ᵥ (ySeq (φ k) - yBar)) := by
      simp [eSeq, dotProduct_smul, smul_eq_mul]
    have htpos := ht_pos (φ k + N)
    have hdiff : sI ⬝ᵥ (ySeq (φ k) - yBar) ≤
        (1 / 2 : ℝ) * (tSeq (φ k + N) ^ 2 * ((Sum.elim d (eSeq (φ k))) ⬝ᵥ
          (P.jointQ *ᵥ Sum.elim d (eSeq (φ k))))) -
        (1 / 2 : ℝ) * (tSeq (φ k + N) ^ 2 * ((Sum.elim d η) ⬝ᵥ
          (P.jointQ *ᵥ Sum.elim d η))) := by linarith only [h1, h2, hle_opt]
    have hring : tSeq (φ k + N) * ((1 / 2 : ℝ) * tSeq (φ k + N) *
        ((Sum.elim d (eSeq (φ k))) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d (eSeq (φ k))) -
          (Sum.elim d η) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d η))) =
        (1 / 2 : ℝ) * (tSeq (φ k + N) ^ 2 * ((Sum.elim d (eSeq (φ k))) ⬝ᵥ
          (P.jointQ *ᵥ Sum.elim d (eSeq (φ k))))) -
        (1 / 2 : ℝ) * (tSeq (φ k + N) ^ 2 * ((Sum.elim d η) ⬝ᵥ
          (P.jointQ *ᵥ Sum.elim d η))) := by ring
    rw [hse, inv_mul_le_iff₀ htpos]; linarith only [hdiff, hring]
  refine ⟨e0, fun j hj hs ↦ ?_, fun j hj _ ↦ he0_nn j hj, by
    ext i; have := congrFun hBI_e0 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at this ⊢; linarith⟩
  have hterms : ∀ j' ∈ (Finset.univ : Finset (Fin m)), 0 ≤ sI j' * e0 j' := fun j' _ ↦ by
    by_cases hj' : j' ∈ activeY yBar
    · exact mul_nonneg (hkkt.2.1 j') (he0_nn j' hj')
    · have hs0 : sI j' = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j')).resolve_left (by simpa using hj')
      rw [hs0, zero_mul]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hs_e0 j (Finset.mem_univ j)
  exact (mul_eq_zero.mp h0).resolve_left hs.ne'

/-- Step 2 of `isSecondOrderEpiRegularAt_phiExt`: path lower bound along `t⁻¹ • path t → 0`. -/
private lemma phiExt_path_lower_bound
    {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hkkt : P.InnerKKT xBar yBar lamI sI) (hILICQ : P.HasILICQ yBar)
    (hISOSC' : P.HasISOSCPrime xBar yBar) (d : Fin n → ℝ)
    {eOpt : Fin m → ℝ} (heOpt_mem : eOpt ∈ P.innerSecondOrderTangentSet xBar yBar sI lamI d)
    (hρ_eq : P.innerSecondOrderQuadVal xBar yBar sI lamI d =
      (Sum.elim d eOpt) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d eOpt))
    (path : ℝ → Fin n → ℝ) (hpath : Tendsto (fun t : ℝ ↦ t⁻¹ • path t) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ((P.optimalValue xBar +
        t * ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d) +
        (1 / 2 : ℝ) * t ^ 2 *
          ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ ((t ^ 2)⁻¹ • path t) +
            P.innerSecondOrderQuadVal xBar yBar sI lamI d) - ε * t ^ 2 : ℝ) : EReal) ≤
        P.phiExt (xBar + t • d + (1 / 2 : ℝ) • path t) := by
  let g0 := P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI
  set ρ := P.innerSecondOrderQuadVal xBar yBar sI lamI d
  obtain ⟨R_inv, hR_BI, hR_act, _⟩ :=
    P.exists_inner_feasible_perturbation_of_hasILICQ hkkt hILICQ
  have hex_ev := P.exists_mem_innerOptSet_of_nonempty hkkt hISOSC'
  have hval_bar : P.optimalValue xBar = P.obj xBar yBar :=
    P.optimalValue_eq_of_mem_innerOptSet (P.mem_innerOptSet_of_innerKKT hkkt)
  let dx : ℝ → Fin n → ℝ := fun t ↦ t • d + (1 / 2 : ℝ) • path t
  let dy : ℝ → Fin m → ℝ := fun t ↦ t • eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ path t))
  have hp0 := tendsto_of_inv_smul hpath
  have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hdx_tend : Tendsto dx (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous fun p : ℝ × (Fin n → ℝ) ↦ p.1 • d + (1 / 2 : ℝ) • p.2 :=
      (continuous_fst.smul continuous_const).add
        ((continuous_const (y := (1 / 2 : ℝ))).smul continuous_snd)
    simpa only [dx, Function.comp_def, zero_smul, smul_zero, add_zero] using
      (hc.tendsto (0, 0)).comp (hid.prodMk_nhds hp0)
  have hdy_tend : Tendsto dy (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous fun p : ℝ × (Fin n → ℝ) ↦
        p.1 • eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ p.2)) :=
      (continuous_fst.smul continuous_const).add
        ((continuous_const (y := (1 / 2 : ℝ))).smul (R_inv.toContinuousLinearMap.continuous.comp
          (P.AI.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd).neg))
    simpa only [dy, Function.comp_def, zero_smul, Matrix.mulVec_zero, neg_zero, map_zero,
      smul_zero, add_zero] using (hc.tendsto (0, 0)).comp (hid.prodMk_nhds hp0)
  have hy_feas : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), yBar + dy t ∈ P.innerSet (xBar + dx t) := by
    have hfin : ∀ j : Fin m, ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ (yBar + dy t) j := fun j ↦ by
      by_cases hj : j ∈ activeY yBar
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht0
        simp only [dy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mem_activeY_iff.mp hj,
          zero_add, hR_act _ j hj, mul_zero, add_zero]
        rcases lt_or_eq_of_le (hkkt.2.1 j) with hs | hs
        · rw [heOpt_mem.1 j hj hs, mul_zero]
        · exact mul_nonneg (le_of_lt ht0) (heOpt_mem.2.1 j hj hs.symm)
      · have hypos : 0 < yBar j := lt_of_le_of_ne (hkkt.1.2 j) (Ne.symm (by simpa using hj))
        filter_upwards [((continuous_apply j).continuousAt.tendsto.comp hdy_tend).eventually
          (Ioi_mem_nhds (by linarith : -yBar j < 0))] with t ht
        dsimp only [Function.comp_apply] at ht
        simp only [Pi.add_apply]
        linarith
    filter_upwards [eventually_all.mpr hfin] with t ht
    refine ⟨?_, ht⟩
    have hfeas_eq : P.AI *ᵥ dx t + P.BI *ᵥ dy t = 0 := by
      dsimp only [dx, dy]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hR_BI]
      ext i; have h1 := congrFun heOpt_mem.2.2 i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at h1 ⊢
      linear_combination t * h1
    ext i; have h1 := congrFun hkkt.1.1 i; have h2 := congrFun hfeas_eq i
    rw [Matrix.mulVec_add P.AI, Matrix.mulVec_add P.BI]
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
  have hquad_tend : Tendsto (fun t : ℝ ↦
      (Sum.elim (d + (1 / 2 : ℝ) • (t⁻¹ • path t))
        (eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t))))) ⬝ᵥ
      (P.jointQ *ᵥ Sum.elim (d + (1 / 2 : ℝ) • (t⁻¹ • path t))
        (eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t))))))
      (𝓝[>] (0 : ℝ)) (𝓝 ρ) := by
    rw [hρ_eq]
    have h1 : Tendsto (fun t : ℝ ↦ d + (1 / 2 : ℝ) • (t⁻¹ • path t)) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds (x := (1 / 2 : ℝ))).smul hpath)
    have h2 : Tendsto (fun t : ℝ ↦ eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t))))
        (𝓝[>] (0 : ℝ)) (𝓝 eOpt) := by
      have hc : Continuous fun v : Fin n → ℝ ↦ eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ v)) :=
        continuous_const.add ((continuous_const (y := (1 / 2 : ℝ))).smul
          (R_inv.toContinuousLinearMap.continuous.comp
            (P.AI.mulVecLin.toContinuousLinearMap.continuous.comp continuous_id).neg))
      simpa only [Function.comp_def, Matrix.mulVecLin_apply, id_eq, Matrix.mulVec_zero, neg_zero,
        map_zero, smul_zero, add_zero] using (hc.tendsto 0).comp hpath
    have hbil : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        (Sum.elim p.1 p.2) ⬝ᵥ (P.jointQ *ᵥ Sum.elim p.1 p.2) := by
      have hs : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ Sum.elim p.1 p.2 :=
        continuous_pi fun idx ↦ match idx with
          | Sum.inl i => (continuous_apply i).comp continuous_fst
          | Sum.inr j => (continuous_apply j).comp continuous_snd
      exact hs.dotProduct (P.jointQ.mulVecLin.toContinuousLinearMap.continuous.comp hs)
    exact (hbil.tendsto (d, eOpt)).comp (h1.prodMk_nhds h2)
  have hadd_x_tend : Tendsto (fun t : ℝ ↦ xBar + dx t) (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
    simpa using tendsto_const_nhds.add hdx_tend
  filter_upwards [hy_feas, hquad_tend.eventually (Ioi_mem_nhds (by linarith : ρ - 2 * ε < ρ)),
    hadd_x_tend.eventually hex_ev, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with
    t hfeas_t hq_gt hex_t ht0
  have hadd_x : xBar + t • d + (1 / 2 : ℝ) • path t = xBar + dx t := by
    simp only [dx, add_assoc]
  rw [hadd_x, P.phiExt_eq_of_nonempty ⟨_, hfeas_t⟩, EReal.coe_le_coe_iff]
  obtain ⟨yOpt_t, hyOpt_t, hval_t⟩ := hex_t ⟨_, hfeas_t⟩
  have hle_opt : P.obj (xBar + dx t) (yBar + dy t) ≤ P.optimalValue (xBar + dx t) := by
    rw [hval_t]; exact hyOpt_t.2 _ hfeas_t
  have hfeas_eq : P.AI *ᵥ dx t + P.BI *ᵥ dy t = 0 := by
    dsimp only [dx, dy]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul, hR_BI]
    ext i; have h1 := congrFun heOpt_mem.2.2 i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at h1 ⊢
    linear_combination t * h1
  have hs_dy : sI ⬝ᵥ dy t = 0 := Finset.sum_eq_zero fun j _ ↦ by
    by_cases hj : j ∈ activeY yBar
    · simp only [dy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hR_act _ j hj, mul_zero,
        add_zero]
      rcases lt_or_eq_of_le (hkkt.2.1 j) with hs | hs
      · rw [heOpt_mem.1 j hj hs, mul_zero, mul_zero]
      · rw [← hs, zero_mul]
    · have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
      rw [hs0, zero_mul]
  have hobj_exp := P.obj_add_sub_obj_of_innerKKT hkkt hfeas_eq
  rw [hs_dy, sub_zero, ← hval_bar] at hobj_exp
  have hg0_eq : g0 = P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI := rfl
  rw [← hg0_eq] at hobj_exp
  have hg_dx : g0 ⬝ᵥ dx t = t * (g0 ⬝ᵥ d) +
      (1 / 2 : ℝ) * t ^ 2 * (g0 ⬝ᵥ ((t ^ 2)⁻¹ • path t)) := by
    have hinv : t ^ 2 * ((t ^ 2)⁻¹ * (g0 ⬝ᵥ path t)) = g0 ⬝ᵥ path t := by
      rw [← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos ht0).ne', one_mul]
    simp only [dx, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [mul_assoc (1 / 2 : ℝ) (t ^ 2) _, hinv]
  have hq_fac : (Sum.elim (dx t) (dy t)) ⬝ᵥ (P.jointQ *ᵥ Sum.elim (dx t) (dy t)) =
      t ^ 2 * ((Sum.elim (d + (1 / 2 : ℝ) • (t⁻¹ • path t))
        (eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t))))) ⬝ᵥ
        (P.jointQ *ᵥ Sum.elim (d + (1 / 2 : ℝ) • (t⁻¹ • path t))
          (eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t)))))) := by
    have hsum : Sum.elim (dx t) (dy t) =
        t • Sum.elim (d + (1 / 2 : ℝ) • (t⁻¹ • path t))
          (eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t)))) := by
      ext (i | j)
      · simp only [dx, Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [ht0.ne']
      · simp only [dy, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_smul,
          LinearMap.map_neg, LinearMap.map_smul, Pi.neg_apply, smul_eq_mul]
        field_simp [ht0.ne']
    simp only [hsum, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
  rw [hg_dx, hq_fac] at hobj_exp
  have hq_mul : (1 / 2 : ℝ) * t ^ 2 * (ρ - 2 * ε) ≤ (1 / 2 : ℝ) * t ^ 2 *
      ((Sum.elim (d + (1 / 2 : ℝ) • (t⁻¹ • path t))
        (eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t))))) ⬝ᵥ
      (P.jointQ *ᵥ Sum.elim (d + (1 / 2 : ℝ) • (t⁻¹ • path t))
        (eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t)))))) :=
    mul_le_mul_of_nonneg_left hq_gt.le (by positivity)
  linarith only [hle_opt, hobj_exp, hq_mul,
    show (1 / 2 : ℝ) * t ^ 2 * (g0 ⬝ᵥ ((t ^ 2)⁻¹ • path t) + ρ) - ε * t ^ 2 =
      (1 / 2 : ℝ) * t ^ 2 * (g0 ⬝ᵥ ((t ^ 2)⁻¹ • path t)) +
      (1 / 2 : ℝ) * t ^ 2 * (ρ - 2 * ε) by ring,
    show (1 / 2 : ℝ) * (t ^ 2 *
      ((Sum.elim (d + (1 / 2 : ℝ) • (t⁻¹ • path t))
        (eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t))))) ⬝ᵥ
      (P.jointQ *ᵥ Sum.elim (d + (1 / 2 : ℝ) • (t⁻¹ • path t))
        (eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t))))))) =
      (1 / 2 : ℝ) * t ^ 2 *
      ((Sum.elim (d + (1 / 2 : ℝ) • (t⁻¹ • path t))
        (eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t))))) ⬝ᵥ
      (P.jointQ *ᵥ Sum.elim (d + (1 / 2 : ℝ) • (t⁻¹ • path t))
        (eOpt + (1 / 2 : ℝ) • R_inv (-(P.AI *ᵥ (t⁻¹ • path t)))))) by ring]

/-- Step 3 of `isSecondOrderEpiRegularAt_phiExt`: quadratic upper bound along
`x̄ + t d + ((1/2) t²) w`. -/
private lemma phiExt_quad_upper_bound
    {xBar : Fin n → ℝ} {yBar : Fin m → ℝ} {lamI : Fin q → ℝ} {sI : Fin m → ℝ}
    (hkkt : P.InnerKKT xBar yBar lamI sI) (hILICQ : P.HasILICQ yBar)
    (hISOSC' : P.HasISOSCPrime xBar yBar) (d : Fin n → ℝ)
    {eOpt : Fin m → ℝ} (heOpt_max : ∀ e ∈ P.innerSecondOrderTangentSet xBar yBar sI lamI d,
      (Sum.elim d e) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d e) ≤
        (Sum.elim d eOpt) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d eOpt))
    (hρ_eq : P.innerSecondOrderQuadVal xBar yBar sI lamI d =
      (Sum.elim d eOpt) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d eOpt))
    (w : Fin n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      P.phiExt (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w) ≤
        ((P.optimalValue xBar +
          t * ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d) +
          (1 / 2 : ℝ) * t ^ 2 *
            ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ w +
              P.innerSecondOrderQuadVal xBar yBar sI lamI d + ε) : ℝ) : EReal) := by
  let g0 := P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI
  set ρ := P.innerSecondOrderQuadVal xBar yBar sI lamI d
  obtain ⟨_, _, _, hfeas_ev⟩ := P.exists_inner_feasible_perturbation_of_hasILICQ hkkt hILICQ
  obtain ⟨M_lip, _, hlip_ev⟩ := P.innerOptSet_lipschitz_bound hkkt hILICQ hISOSC'
  have hex_ev := P.exists_mem_innerOptSet_of_nonempty hkkt hISOSC'
  have hval_bar : P.optimalValue xBar = P.obj xBar yBar :=
    P.optimalValue_eq_of_mem_innerOptSet (P.mem_innerOptSet_of_innerKKT hkkt)
  by_contra hnot
  have hfreq : ∃ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ((P.optimalValue xBar + t * (g0 ⬝ᵥ d) +
        (1 / 2 : ℝ) * t ^ 2 * (g0 ⬝ᵥ w + ρ + ε) : ℝ) : EReal) <
        P.phiExt (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w) := by
    simpa only [not_le] using Filter.not_eventually.mp hnot
  let xw : ℝ → Fin n → ℝ := fun t ↦ xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w
  have hxw_tend : Tendsto xw (𝓝[>] (0 : ℝ)) (𝓝 xBar) := by
    have hc : Continuous xw := (continuous_const.add (continuous_id.smul continuous_const)).add
      ((continuous_const.mul (continuous_id.pow 2)).smul continuous_const)
    simpa only [xw, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hseq_ex : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
      (∃ yOpt ∈ P.innerOptSet (xw t), P.optimalValue (xw t) = P.obj (xw t) yOpt) ∧
      (∀ y ∈ P.innerOptSet (xw t), ‖y - yBar‖ ≤ M_lip * ‖xw t - xBar‖) ∧
      ((P.optimalValue xBar + t * (g0 ⬝ᵥ d) +
        (1 / 2 : ℝ) * t ^ 2 * (g0 ⬝ᵥ w + ρ + ε) : ℝ) : EReal) < P.phiExt (xw t) := by
    intro k
    have hlt_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 / ((k : ℝ) + 1) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (one_div_pos.mpr (Nat.cast_add_one_pos k)))
    have hcomb := hfreq.and_eventually
      (hlt_ev.and ((hxw_tend.eventually (hfeas_ev.and (hlip_ev.and hex_ev))).and
        self_mem_nhdsWithin))
    obtain ⟨t, hgt, htlt, ⟨hf, hl, hex⟩, ht0⟩ := hcomb.exists
    exact ⟨t, ht0, htlt, hex ⟨_, hf⟩, hl, hgt⟩
  choose tSeq ht_pos ht_lt hopt_seq hlip_seq hgt_seq using hseq_ex
  have ht_tend : Tendsto tSeq atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_lt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose ySeq hySeq_opt hvalSeq using hopt_seq
  let eSeq : ℕ → Fin m → ℝ := fun k ↦ (tSeq k)⁻¹ • (ySeq k - yBar)
  have he_bdd : ∀ k, ‖eSeq k‖ ≤ M_lip * (‖d‖ + ‖w‖) + 1 := fun k ↦ by
    have hlip := hlip_seq k (ySeq k) (hySeq_opt k)
    have hdx : xw (tSeq k) - xBar = tSeq k • d + ((1 / 2 : ℝ) * tSeq k ^ 2) • w := by
      simp [xw, add_assoc]
    have ht1 : tSeq k ≤ 1 := (ht_lt k).le.trans
      (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
    have hdx_bd : ‖xw (tSeq k) - xBar‖ ≤ tSeq k * (‖d‖ + ‖w‖) := by
      rw [hdx]
      calc ‖tSeq k • d + ((1 / 2 : ℝ) * tSeq k ^ 2) • w‖
            ≤ ‖tSeq k • d‖ + ‖((1 / 2 : ℝ) * tSeq k ^ 2) • w‖ := norm_add_le _ _
        _ = tSeq k * ‖d‖ + ((1 / 2 : ℝ) * tSeq k ^ 2) * ‖w‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos (ht_pos k),
              abs_of_pos (mul_pos (by norm_num) (sq_pos_of_pos (ht_pos k)))]
        _ ≤ tSeq k * (‖d‖ + ‖w‖) := by
            have : (1 / 2 : ℝ) * tSeq k ^ 2 ≤ tSeq k := by nlinarith [ht_pos k]
            nlinarith [norm_nonneg w]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ht_pos k)),
      inv_mul_le_iff₀ (ht_pos k)]
    nlinarith [ht_pos k]
  obtain ⟨eStar, _, φ, hφ_mono, he_tend⟩ :=
    (isCompact_closedBall (0 : Fin m → ℝ) (M_lip * (‖d‖ + ‖w‖) + 1)).tendsto_subseq
      (x := eSeq) fun k ↦ by simpa [Metric.mem_closedBall, dist_eq_norm] using he_bdd k
  have ht_φ : Tendsto (fun k ↦ tSeq (φ k)) atTop (𝓝 0) := ht_tend.comp hφ_mono.tendsto_atTop
  have heStar_nn : ∀ j ∈ activeY yBar, 0 ≤ eStar j := fun j hj ↦
    ge_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp he_tend)
      (Eventually.of_forall fun k ↦ by
        have hyj := (hySeq_opt (φ k)).1.2 j
        change 0 ≤ (tSeq (φ k))⁻¹ * (ySeq (φ k) j - yBar j)
        rw [mem_activeY_iff.mp hj, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr (ht_pos _).le) hyj)
  have hBI_eStar : P.AI *ᵥ d + P.BI *ᵥ eStar = 0 := by
    have hc : Continuous fun p : ℝ × (Fin m → ℝ) ↦
        P.AI *ᵥ (d + ((1 / 2 : ℝ) * p.1) • w) + P.BI *ᵥ p.2 :=
      (P.AI.mulVecLin.toContinuousLinearMap.continuous.comp
        (continuous_const.add ((continuous_const.mul continuous_fst).smul continuous_const))).add
        (P.BI.mulVecLin.toContinuousLinearMap.continuous.comp continuous_snd)
    have hlim := (hc.tendsto (0, eStar)).comp (ht_φ.prodMk_nhds he_tend)
    simp only [mul_zero, zero_smul, add_zero] at hlim
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun k ↦ ?_)
    ext i; have h1 := congrFun (hySeq_opt (φ k)).1.1 i; have h2 := congrFun hkkt.1.1 i
    simp only [Function.comp_apply, xw, eSeq, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply,
      smul_eq_mul] at h1 h2 ⊢
    have htpos := ht_pos (φ k)
    have heq : (P.BI *ᵥ ySeq (φ k)) i - (P.BI *ᵥ yBar) i =
        -(tSeq (φ k) * (P.AI *ᵥ d) i + (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (P.AI *ᵥ w) i) := by
      linarith
    rw [heq]
    have hinv : (tSeq (φ k))⁻¹ *
        (-(tSeq (φ k) * (P.AI *ᵥ d) i + (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (P.AI *ᵥ w) i)) =
        -((P.AI *ᵥ d) i + (1 / 2 : ℝ) * tSeq (φ k) * (P.AI *ᵥ w) i) := by
      field_simp [htpos.ne']
    rw [hinv]; ring
  have hs_eStar : sI ⬝ᵥ eStar = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ by
      by_cases hj : j ∈ activeY yBar
      · exact mul_nonneg (hkkt.2.1 j) (heStar_nn j hj)
      · have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
        rw [hs0, zero_mul])
    have hlim : Tendsto (fun k ↦ (1 / 2 : ℝ) * tSeq (φ k) *
        ((Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) ⬝ᵥ
          (P.jointQ *ᵥ Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) -
          (ρ + ε))) atTop (𝓝 0) := by
      have ht0 : Tendsto (fun k ↦ (1 / 2 : ℝ) * tSeq (φ k)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ht_φ
      have h1 : Tendsto (fun k ↦ d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) atTop (𝓝 d) := by
        simpa using tendsto_const_nhds.add
          (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ht_φ).smul_const w)
      have hbil : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
          (Sum.elim p.1 p.2) ⬝ᵥ (P.jointQ *ᵥ Sum.elim p.1 p.2) - (ρ + ε) := by
        have hs : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ Sum.elim p.1 p.2 :=
          continuous_pi fun idx ↦ match idx with
            | Sum.inl i => (continuous_apply i).comp continuous_fst
            | Sum.inr j => (continuous_apply j).comp continuous_snd
        exact (hs.dotProduct (P.jointQ.mulVecLin.toContinuousLinearMap.continuous.comp hs)).sub
          continuous_const
      simpa using ht0.mul ((hbil.tendsto (d, eStar)).comp (h1.prodMk_nhds he_tend))
    refine le_of_tendsto_of_tendsto
      (((continuous_const (y := sI).dotProduct continuous_id).tendsto eStar).comp he_tend) hlim
      (Eventually.of_forall fun k ↦ ?_)
    dsimp only [Function.comp_apply, id_eq]
    have hgt := hgt_seq (φ k)
    rw [P.phiExt_eq_of_nonempty ⟨ySeq (φ k), (hySeq_opt (φ k)).1⟩, EReal.coe_lt_coe_iff,
      hvalSeq] at hgt
    have hdx_eq :
        xw (tSeq (φ k)) - xBar = tSeq (φ k) • d + ((1 / 2 : ℝ) * tSeq (φ k) ^ 2) • w := by
      simp [xw, add_assoc]
    have hfeas_y : P.AI *ᵥ (xw (tSeq (φ k)) - xBar) + P.BI *ᵥ (ySeq (φ k) - yBar) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; ext i
      have h1 := congrFun (hySeq_opt (φ k)).1.1 i; have h2 := congrFun hkkt.1.1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
    have hobj_exp := P.obj_add_sub_obj_of_innerKKT hkkt hfeas_y
    rw [add_sub_cancel, add_sub_cancel, ← hval_bar, hdx_eq] at hobj_exp
    have hg0_eq : g0 = P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI := rfl
    rw [← hg0_eq] at hobj_exp
    have hg_dx : g0 ⬝ᵥ (tSeq (φ k) • d + ((1 / 2 : ℝ) * tSeq (φ k) ^ 2) • w) =
        tSeq (φ k) * (g0 ⬝ᵥ d) + (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (g0 ⬝ᵥ w) := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hq_fac : (Sum.elim (tSeq (φ k) • d + ((1 / 2 : ℝ) * tSeq (φ k) ^ 2) • w)
        (ySeq (φ k) - yBar)) ⬝ᵥ (P.jointQ *ᵥ Sum.elim
        (tSeq (φ k) • d + ((1 / 2 : ℝ) * tSeq (φ k) ^ 2) • w) (ySeq (φ k) - yBar)) =
        tSeq (φ k) ^ 2 * ((Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) ⬝ᵥ
          (P.jointQ *ᵥ Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k)))) := by
      have htpos := ht_pos (φ k)
      have hsum : Sum.elim (tSeq (φ k) • d + ((1 / 2 : ℝ) * tSeq (φ k) ^ 2) • w)
          (ySeq (φ k) - yBar) =
          tSeq (φ k) • Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k)) := by
        ext (i | j)
        · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · simp only [eSeq, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
      simp only [hsum, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    rw [hg_dx, hq_fac] at hobj_exp
    have hse : sI ⬝ᵥ eSeq (φ k) = (tSeq (φ k))⁻¹ * (sI ⬝ᵥ (ySeq (φ k) - yBar)) := by
      simp [eSeq, dotProduct_smul, smul_eq_mul]
    have htpos := ht_pos (φ k)
    have hdiff : sI ⬝ᵥ (ySeq (φ k) - yBar) ≤
        (1 / 2 : ℝ) * (tSeq (φ k) ^ 2 *
          ((Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) ⬝ᵥ
            (P.jointQ *ᵥ Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))))) -
        (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (ρ + ε) := by
      have hm1 : (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (g0 ⬝ᵥ w + ρ + ε) =
          (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (g0 ⬝ᵥ w) +
          (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (ρ + ε) := by ring
      linarith only [hgt, hobj_exp, hm1]
    have hring : tSeq (φ k) * ((1 / 2 : ℝ) * tSeq (φ k) *
        ((Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) ⬝ᵥ
          (P.jointQ *ᵥ Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) -
          (ρ + ε))) =
        (1 / 2 : ℝ) * (tSeq (φ k) ^ 2 *
          ((Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) ⬝ᵥ
            (P.jointQ *ᵥ Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))))) -
        (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (ρ + ε) := by ring
    rw [hse, inv_mul_le_iff₀ htpos]; linarith only [hdiff, hring]
  have heStar_mem : eStar ∈ P.innerSecondOrderTangentSet xBar yBar sI lamI d := by
    refine ⟨fun j hj hs ↦ ?_, fun j hj _ ↦ heStar_nn j hj, hBI_eStar⟩
    have hterms : ∀ j' ∈ (Finset.univ : Finset (Fin m)), 0 ≤ sI j' * eStar j' := fun j' _ ↦ by
      by_cases hj' : j' ∈ activeY yBar
      · exact mul_nonneg (hkkt.2.1 j') (heStar_nn j' hj')
      · have hs0 : sI j' = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j')).resolve_left (by simpa using hj')
        rw [hs0, zero_mul]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterms).mp hs_eStar j (Finset.mem_univ j)
    exact (mul_eq_zero.mp h0).resolve_left hs.ne'
  have hquad_lim : Tendsto (fun k ↦
      (Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) ⬝ᵥ
        (P.jointQ *ᵥ Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))))
      atTop (𝓝 ((Sum.elim d eStar) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d eStar))) := by
    have h1 : Tendsto (fun k ↦ d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) atTop (𝓝 d) := by
      simpa using tendsto_const_nhds.add
        (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul ht_φ).smul_const w)
    have hbil : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦
        (Sum.elim p.1 p.2) ⬝ᵥ (P.jointQ *ᵥ Sum.elim p.1 p.2) := by
      have hs : Continuous fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ Sum.elim p.1 p.2 :=
        continuous_pi fun idx ↦ match idx with
          | Sum.inl i => (continuous_apply i).comp continuous_fst
          | Sum.inr j => (continuous_apply j).comp continuous_snd
      exact hs.dotProduct (P.jointQ.mulVecLin.toContinuousLinearMap.continuous.comp hs)
    exact (hbil.tendsto (d, eStar)).comp (h1.prodMk_nhds he_tend)
  have hge_lim : ρ + ε ≤ (Sum.elim d eStar) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d eStar) := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hquad_lim (Eventually.of_forall fun k ↦ ?_)
    have hgt := hgt_seq (φ k)
    rw [P.phiExt_eq_of_nonempty ⟨ySeq (φ k), (hySeq_opt (φ k)).1⟩, EReal.coe_lt_coe_iff,
      hvalSeq] at hgt
    have hdx_eq :
        xw (tSeq (φ k)) - xBar = tSeq (φ k) • d + ((1 / 2 : ℝ) * tSeq (φ k) ^ 2) • w := by
      simp [xw, add_assoc]
    have hfeas_y : P.AI *ᵥ (xw (tSeq (φ k)) - xBar) + P.BI *ᵥ (ySeq (φ k) - yBar) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]; ext i
      have h1 := congrFun (hySeq_opt (φ k)).1.1 i; have h2 := congrFun hkkt.1.1 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢; linarith
    have hobj_exp := P.obj_add_sub_obj_of_innerKKT hkkt hfeas_y
    rw [add_sub_cancel, add_sub_cancel, ← hval_bar, hdx_eq] at hobj_exp
    have hg0_eq : g0 = P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI := rfl
    rw [← hg0_eq] at hobj_exp
    have hg_dx : g0 ⬝ᵥ (tSeq (φ k) • d + ((1 / 2 : ℝ) * tSeq (φ k) ^ 2) • w) =
        tSeq (φ k) * (g0 ⬝ᵥ d) + (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (g0 ⬝ᵥ w) := by
      simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hq_fac : (Sum.elim (tSeq (φ k) • d + ((1 / 2 : ℝ) * tSeq (φ k) ^ 2) • w)
        (ySeq (φ k) - yBar)) ⬝ᵥ (P.jointQ *ᵥ Sum.elim
        (tSeq (φ k) • d + ((1 / 2 : ℝ) * tSeq (φ k) ^ 2) • w) (ySeq (φ k) - yBar)) =
        tSeq (φ k) ^ 2 * ((Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) ⬝ᵥ
          (P.jointQ *ᵥ Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k)))) := by
      have htpos := ht_pos (φ k)
      have hsum : Sum.elim (tSeq (φ k) • d + ((1 / 2 : ℝ) * tSeq (φ k) ^ 2) • w)
          (ySeq (φ k) - yBar) =
          tSeq (φ k) • Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k)) := by
        ext (i | j)
        · simp only [Sum.elim_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        · simp only [eSeq, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ htpos.ne', one_mul]
      simp only [hsum, smul_dotProduct, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring
    rw [hg_dx, hq_fac] at hobj_exp
    have hs_nn : 0 ≤ sI ⬝ᵥ (ySeq (φ k) - yBar) := Finset.sum_nonneg fun j _ ↦ by
      by_cases hj : j ∈ activeY yBar
      · simp only [Pi.sub_apply, mem_activeY_iff.mp hj, sub_zero]
        exact mul_nonneg (hkkt.2.1 j) ((hySeq_opt (φ k)).1.2 j)
      · have hs0 : sI j = 0 := (mul_eq_zero.mp (hkkt.2.2.1 j)).resolve_left (by simpa using hj)
        rw [hs0, zero_mul]
    have hq_ineq : (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (ρ + ε) <
        (1 / 2 : ℝ) * tSeq (φ k) ^ 2 *
          ((Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) ⬝ᵥ
            (P.jointQ *ᵥ Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k)))) := by
      have hm1 : (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (g0 ⬝ᵥ w + ρ + ε) =
          (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (g0 ⬝ᵥ w) +
          (1 / 2 : ℝ) * tSeq (φ k) ^ 2 * (ρ + ε) := by ring
      have hm2 : (1 / 2 : ℝ) * (tSeq (φ k) ^ 2 *
          ((Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) ⬝ᵥ
            (P.jointQ *ᵥ Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))))) =
          (1 / 2 : ℝ) * tSeq (φ k) ^ 2 *
          ((Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k))) ⬝ᵥ
            (P.jointQ *ᵥ Sum.elim (d + ((1 / 2 : ℝ) * tSeq (φ k)) • w) (eSeq (φ k)))) := by
        ring
      linarith only [hgt, hobj_exp, hs_nn, hm1, hm2]
    exact (lt_of_mul_lt_mul_left hq_ineq (by positivity)).le
  linarith [hρ_eq ▸ heOpt_max eStar heStar_mem]

/-- First- and second-order directional derivatives and second-order epi-regularity of `φ`
(`eq:NablaPhi`, `eq:Varphi2Primes`, `MinMax.tex:2315-2346`). Note: `MinMax.tex:2337` writes
`- A_Iᵀ λ_I` by sign typo; under `P.InnerKKT` (`-(Q_{22} y) + Q_{12}ᵀ x + c_y + B_Iᵀ λ_I + s_I = 0`)
and `L(x, y, λ) = f(x, y) + λ_Iᵀ (A_I x + B_I y - b_I)`, the gradient is
`∇φ(x̄) = Q_{11} x̄ + Q_{12} ȳ + c_x + A_Iᵀ λ_I`. -/
theorem isSecondOrderEpiRegularAt_phiExt {xBar : Fin n → ℝ} {yBar : Fin m → ℝ}
    {lamI : Fin q → ℝ} {sI : Fin m → ℝ} (hkkt : P.InnerKKT xBar yBar lamI sI)
    (hILICQ : P.HasILICQ yBar) (hISOSC' : P.HasISOSCPrime xBar yBar) (d : Fin n → ℝ) :
    IsSecondOrderEpiRegularAt P.phiExt xBar d ∧
      HasDirectionalDerivAt P.phiExt xBar d (P.optimalValue xBar)
        ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d) ∧
      ∀ w : Fin n → ℝ, HasSecondOrderDirectionalDerivAt P.phiExt xBar d w
        (P.optimalValue xBar)
        ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ d)
        ((P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI) ⬝ᵥ w +
          P.innerSecondOrderQuadVal xBar yBar sI lamI d) := by
  let g0 := P.Q11 *ᵥ xBar + P.Q12 *ᵥ yBar + P.cx + P.AIᵀ *ᵥ lamI
  have hphi_val : P.phiExt xBar = (P.optimalValue xBar : EReal) :=
    P.phiExt_eq_of_nonempty ⟨yBar, hkkt.1⟩
  have hZ_ne := P.innerSecondOrderTangentSet_nonempty_of_hasILICQ hkkt hILICQ hISOSC' d
  obtain ⟨eOpt, heOpt_mem, heOpt_max⟩ :=
    P.exists_innerSecondOrderTangentSet_opt hkkt hISOSC' d hZ_ne
  set ρ := P.innerSecondOrderQuadVal xBar yBar sI lamI d
  have hρ_eq : ρ = (Sum.elim d eOpt) ⬝ᵥ (P.jointQ *ᵥ Sum.elim d eOpt) := by
    dsimp only [ρ]; rw [P.innerSecondOrderQuadVal_def]
    exact le_antisymm
      (csSup_le (Set.Nonempty.image _ hZ_ne) (by rintro _ ⟨e, he, rfl⟩; exact heOpt_max e he))
      (le_csSup ⟨_, by rintro _ ⟨e, he, rfl⟩; exact heOpt_max e he⟩ ⟨eOpt, heOpt_mem, rfl⟩)
  have hpath_lb : ∀ (path : ℝ → Fin n → ℝ),
      Tendsto (fun t : ℝ ↦ t⁻¹ • path t) (𝓝[>] (0 : ℝ)) (𝓝 0) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        ((P.optimalValue xBar + t * (g0 ⬝ᵥ d) + (1 / 2 : ℝ) * t ^ 2 *
          (g0 ⬝ᵥ ((t ^ 2)⁻¹ • path t) + ρ) - ε * t ^ 2 : ℝ) : EReal) ≤
          P.phiExt (xBar + t • d + (1 / 2 : ℝ) • path t) :=
    fun path hpath _ hε ↦
      P.phiExt_path_lower_bound hkkt hILICQ hISOSC' d heOpt_mem hρ_eq path hpath hε
  have hquad_ub : ∀ (w : Fin n → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      P.phiExt (xBar + t • d + ((1 / 2 : ℝ) * t ^ 2) • w) ≤
        ((P.optimalValue xBar + t * (g0 ⬝ᵥ d) +
          (1 / 2 : ℝ) * t ^ 2 * (g0 ⬝ᵥ w + ρ + ε) : ℝ) : EReal) :=
    fun w _ hε ↦ P.phiExt_quad_upper_bound hkkt hILICQ hISOSC' d heOpt_max hρ_eq w hε
  have hd1 : HasDirectionalDerivAt P.phiExt xBar d (P.optimalValue xBar) (g0 ⬝ᵥ d) := by
    refine ⟨hphi_val, fun ε hε ↦ ?_⟩
    have hlo := hpath_lb (fun _ ↦ 0) (by simp) 1 zero_lt_one
    have hhi := hquad_ub 0 1 zero_lt_one
    filter_upwards [hlo, hhi, nhdsWithin_le_nhds (Iio_mem_nhds
      (div_pos (by positivity : 0 < 2 * ε) (by positivity : 0 < |ρ| + 3))),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hl hu htlt ht0
    simp only [smul_zero, add_zero, dotProduct_zero, zero_add] at hl hu
    have hmul : t * (|ρ| + 3) < 2 * ε :=
      (lt_div_iff₀ (by positivity : 0 < |ρ| + 3)).mp htlt
    have ht_pos : (0 : ℝ) < t := ht0
    have habs : ρ ≤ |ρ| := le_abs_self ρ
    have habs' : -|ρ| ≤ ρ := neg_abs_le ρ
    have ht2 : (0 : ℝ) < t ^ 2 := sq_pos_of_pos ht0
    refine ⟨(EReal.coe_le_coe_iff.mpr (by nlinarith)).trans hl,
      hu.trans (EReal.coe_le_coe_iff.mpr (by nlinarith))⟩
  have hd2 : ∀ w : Fin n → ℝ, HasSecondOrderDirectionalDerivAt P.phiExt xBar d w
      (P.optimalValue xBar) (g0 ⬝ᵥ d) (g0 ⬝ᵥ w + ρ) := by
    intro w; refine ⟨hd1, fun ε hε ↦ ?_⟩
    have hlo := hpath_lb (fun t : ℝ ↦ t ^ 2 • w) (by
      have h0 : (fun t : ℝ ↦ t⁻¹ • (t ^ 2 • w)) =ᶠ[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t • w := by
        filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht0
        rw [smul_smul]; congr 1; rw [sq, ← mul_assoc, inv_mul_cancel₀ ht0.ne', one_mul]
      exact Tendsto.congr' h0.symm
        (by simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).smul_const w))
      (ε / 2) (half_pos hε)
    filter_upwards [hlo, hquad_ub w (ε / 2) (half_pos hε),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hl hu ht0
    have hinv_eq : (t ^ 2)⁻¹ • (t ^ 2 • w) = w := by
      rw [smul_smul, inv_mul_cancel₀ (sq_pos_of_pos ht0).ne', one_smul]
    have hsmul_eq : (1 / 2 : ℝ) • (t ^ 2 • w) = ((1 / 2 : ℝ) * t ^ 2) • w := by rw [smul_smul]
    rw [hinv_eq, hsmul_eq] at hl
    have ht2 : (0 : ℝ) < t ^ 2 := sq_pos_of_pos ht0
    refine ⟨(EReal.coe_le_coe_iff.mpr (by nlinarith)).trans hl,
      hu.trans (EReal.coe_le_coe_iff.mpr (by nlinarith))⟩
  refine ⟨⟨P.optimalValue xBar, g0 ⬝ᵥ d, hd1, fun w ↦ ⟨g0 ⬝ᵥ w + ρ, hd2 w⟩,
    fun path hpath ↦ ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩⟩, hd1, hd2⟩
  · have hlin_cont : Continuous fun v : Fin n → ℝ ↦ g0 ⬝ᵥ v :=
      continuous_const.dotProduct continuous_id
    have hg_tend : Tendsto (fun t : ℝ ↦ g0 ⬝ᵥ (t⁻¹ • path t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [dotProduct_zero, Function.comp_def] using (hlin_cont.tendsto 0).comp hpath
    filter_upwards [hpath_lb path hpath 1 zero_lt_one,
      hg_tend.eventually (Ioo_mem_nhds (by linarith : -ε < 0) (by positivity : 0 < ε)),
      nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hε (by positivity : 0 < |ρ| + 3))),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hl hglt htlt ht0
    have hmul : t * (|ρ| + 3) < ε := (lt_div_iff₀ (by positivity : 0 < |ρ| + 3)).mp htlt
    have ht_pos : (0 : ℝ) < t := ht0
    have habs' : -|ρ| ≤ ρ := neg_abs_le ρ
    have ht2 : (0 : ℝ) < t ^ 2 := sq_pos_of_pos ht0
    have hsq_eq : (1 / 2 : ℝ) * t ^ 2 * (g0 ⬝ᵥ ((t ^ 2)⁻¹ • path t) + ρ) =
        (1 / 2 : ℝ) * t * (g0 ⬝ᵥ (t⁻¹ • path t)) + (1 / 2 : ℝ) * t ^ 2 * ρ := by
      have hinv1 : t * (t⁻¹ * (g0 ⬝ᵥ path t)) = g0 ⬝ᵥ path t := by
        rw [← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
      have hinv2 : t ^ 2 * ((t ^ 2)⁻¹ * (g0 ⬝ᵥ path t)) = g0 ⬝ᵥ path t := by
        rw [← mul_assoc, mul_inv_cancel₀ ht2.ne', one_mul]
      simp only [dotProduct_smul, smul_eq_mul]
      rw [mul_add, mul_assoc (1 / 2 : ℝ) (t ^ 2) _, hinv2,
        mul_assoc (1 / 2 : ℝ) t _, hinv1]
    rw [hsq_eq] at hl
    rcases hglt with ⟨hg_lo, _⟩
    exact (EReal.coe_le_coe_iff.mpr (by nlinarith)).trans hl
  · filter_upwards [hpath_lb path hpath ε hε] with t hl
    rw [(hd2 ((t ^ 2)⁻¹ • path t)).secondOrderDirectionalDeriv_eq]; exact hl

end ValueExpansion

end QuadraticMinMaxProblem

end Papers.arxiv_2608_17830
