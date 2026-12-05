module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Numerical Reliability of
   Logistic Gene Regulatory Network Models: Preventing Expression Shutdown and Robust
   Integration of Boolean-Derived ODE Systems", arXiv:2605.01056 (v2),
   https://arxiv.org/abs/2605.01056. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01056.RungeKuttaStability
public import Papers.arxiv_2605_01056.NumericalReliability
public import Papers.arxiv_2605_01056.SixGeneMotif

import PaperLib.NumericalAnalysis.TimeIntegration.AutonomousTaylor
import Mathlib.Analysis.Calculus.Taylor

/-!
# A Priori Convergence of One-Step Methods for Logistic GRN Systems

Formalizes Proposition 4.1(i) (`prop:apriori`) and Section 4.7 (`subsec:convergence_check`) of
`arXiv:2605.01056v2`: Faà-di-Bruno / Taylor local truncation defect bounds on compact
forward-invariant boxes, global order-`p` convergence bounds on `parallelRegField` and
`multiGeneField` (`prop_apriori_parallelReg_*`, `prop_apriori_multiGene_*`), and the six-gene
motif verification at `T = 6` (`sixGene_convergence_check*`). The general Runge–Kutta stability and
increment-Lipschitz infrastructure lives in `RungeKuttaStability.lean`, while the Proposition
4.1(ii) Hill breakdown analysis lives in `HillAprioriBreakdown.lean`. All declarations live in
`namespace Papers.«arxiv-2605.01056»` and are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_01056

open Filter Function PropositionalLogic Real Set NumericalAnalysis
open scoped NNReal Topology ContDiff

/-! ### 1. Proposition 4.1(i): Faà-di-Bruno Local Truncation Bounds and A Priori Convergence -/

/-! #### Private Faà-di-Bruno / Taylor Local Truncation Defect Bound on Compact Invariant Sets -/

private lemma contDiff_explicitStages_uncurry {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (T : ButcherTableau s) {p : ℕ} {G : E → E} (hG : ContDiff ℝ p G)
    (i : Fin s) :
    ContDiff ℝ p (fun uy : ℝ × E ↦ T.explicitStages G uy.1 uy.2 i) := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      ContDiff ℝ p (fun uy : ℝ × E ↦ T.explicitStages G uy.1 uy.2 m) from hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [show (fun uy : ℝ × E ↦ T.explicitStages G uy.1 uy.2 m) = fun uy : ℝ × E ↦
        uy.2 + uy.1 • ∑ j : Fin s,
          if j.1 < m.1 then T.matrix m j • G (T.explicitStages G uy.1 uy.2 j) else 0 from
      funext fun uy ↦ T.explicitStages_apply G uy.1 uy.2 m]
    refine contDiff_snd.add (contDiff_fst.smul (ContDiff.sum fun j _ ↦ ?_))
    by_cases hj : j.1 < m.1
    · simp only [hj, ↓reduceIte]; exact contDiff_const.smul (hG.comp (ih j.1 (hm ▸ hj) j rfl))
    · simp only [hj, ↓reduceIte]; exact contDiff_const

private lemma iteratedDeriv_id_smul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {g : ℝ → E} (hg : ContDiffAt ℝ (m + 1) g 0) :
    iteratedDeriv (m + 1) (fun u : ℝ ↦ u • g u) 0 = ((m + 1 : ℕ) : ℝ) • iteratedDeriv m g 0 := by
  have hsmul := iteratedDerivWithin_smul (𝕜 := ℝ) (𝔸 := ℝ) (F := E) (n := m + 1)
    (f := id) (g := g) (Set.mem_univ (0 : ℝ)) uniqueDiffOn_univ
    contDiff_id.contDiffAt.contDiffWithinAt hg.contDiffWithinAt
  simp only [iteratedDerivWithin_univ] at hsmul
  change iteratedDeriv (m + 1) ((id : ℝ → ℝ) • g) 0 = _
  rw [hsmul, Finset.sum_eq_single 1, Nat.cast_smul_eq_nsmul]
  · simp [iteratedDeriv_id]
  · intro b _ hb1; simp [iteratedDeriv_id, hb1]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma iteratedDeriv_explicitStageSlope_zero {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ButcherTableau s} (hT : T.IsExplicit) {p : ℕ} {G : E → E}
    (hG : ContDiff ℝ p G) (y₀ : E) :
    ∀ {r : ℕ}, r ≤ p → ∀ i : Fin s,
      iteratedDeriv r (fun u : ℝ ↦ G (T.explicitStages G u y₀ i)) 0 =
        ∑ τ : ButcherTableau.FaaTree (r + 1),
          ((τ.slopeCoeff : ℝ) * T.faaStageWeight τ i) • τ.elemDiff G y₀ := by
  have hst_cd : ∀ k : Fin s, ContDiff ℝ p (fun u : ℝ ↦ T.explicitStages G u y₀ k) := fun k ↦
    (contDiff_explicitStages_uncurry T hG k).comp (contDiff_id.prodMk contDiff_const)
  have hstage_deriv : ∀ m : ℕ, m + 1 ≤ p → ∀ i : Fin s,
      iteratedDeriv (m + 1) (fun u : ℝ ↦ T.explicitStages G u y₀ i) 0 =
        ((m + 1 : ℕ) : ℝ) • ∑ k : Fin s,
          T.matrix i k • iteratedDeriv m (fun u : ℝ ↦ G (T.explicitStages G u y₀ k)) 0 := by
    intro m hmp i
    let f_k : Fin s → ℝ → E := fun k u ↦ T.matrix i k • G (T.explicitStages G u y₀ k)
    have hfk_cd : ∀ k : Fin s, ContDiff ℝ p (f_k k) :=
      fun k ↦ contDiff_const.smul (hG.comp (hst_cd k))
    rw [show (fun u : ℝ ↦ T.explicitStages G u y₀ i) = fun u ↦ y₀ + u • ∑ k : Fin s, f_k k u from
      funext fun u ↦
        (T.isStageSolution_iff_forall.mp (T.isStageSolution_explicitStages hT G u y₀) i).symm,
      iteratedDeriv_const_add (Nat.succ_pos m),
      iteratedDeriv_id_smul_zero (((ContDiff.sum fun k _ ↦ hfk_cd k).of_le
        (by exact_mod_cast hmp)).contDiffAt),
      iteratedDeriv_fun_sum fun k _ ↦
        ((hfk_cd k).of_le (by exact_mod_cast (by omega : m ≤ p))).contDiffAt]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ iteratedDeriv_fun_const_smul_field _ _)
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrp i
    have hfaa := iteratedDeriv_vcomp_eq_sum_orderedFinpartition (n := p) (i := r)
      (g := G) (f := fun u : ℝ ↦ T.explicitStages G u y₀ i) (x := 0)
      hG.contDiffAt (hst_cd i).contDiffAt (by exact_mod_cast hrp)
    change iteratedDeriv r (G ∘ fun u : ℝ ↦ T.explicitStages G u y₀ i) 0 = _
    rw [hfaa, T.explicitStages_zero_step G y₀ i,
      ← (ButcherTableau.FaaTree.equivSigma r).symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have harg : (fun j : Fin c.length ↦
          iteratedDeriv (c.partSize j) (fun u : ℝ ↦ T.explicitStages G u y₀ i) 0) =
        fun j : Fin c.length ↦ ∑ τ : ButcherTableau.FaaTree (c.partSize j),
          (((c.partSize j * τ.slopeCoeff : ℕ) : ℝ) *
            ∑ k : Fin s, T.matrix i k * T.faaStageWeight τ k) • τ.elemDiff G y₀ := by
      ext j
      have hpos := c.partSize_pos j
      have hle := c.partSize_le j
      have hsub : c.partSize j - 1 + 1 = c.partSize j := Nat.sub_add_cancel hpos
      rw [← hsub, hstage_deriv (c.partSize j - 1) (by omega) i]
      simp_rw [ih (c.partSize j - 1) (by omega) (by omega), hsub, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [← Finset.sum_smul]; congr 1; rw [Nat.cast_mul]; simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [harg]
    change (iteratedFDeriv ℝ c.length G y₀).toMultilinearMap
        (fun j ↦ ∑ τ : ButcherTableau.FaaTree (c.partSize j),
          (((c.partSize j * τ.slopeCoeff : ℕ) : ℝ) *
            ∑ k : Fin s, T.matrix i k * T.faaStageWeight τ k) • τ.elemDiff G y₀) = _
    rw [(iteratedFDeriv ℝ c.length G y₀).toMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun ch _ ↦ ?_
    rw [(iteratedFDeriv ℝ c.length G y₀).toMultilinearMap.map_smul_univ]
    simp only [RingHom.id_apply]
    rw [Finset.prod_mul_distrib, ← Nat.cast_prod,
      ButcherTableau.FaaTree.equivSigma_symm_apply, ← ButcherTableau.FaaTree.slopeCoeff_mk c ch,
      ← T.faaStageWeight_mk c ch i]
    exact congrArg (_ • ·) (ButcherTableau.FaaTree.elemDiff_mk G c ch y₀).symm

private lemma iteratedDeriv_explicitIncrement_zero_of_hasFaaButcherOrder {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ButcherTableau s} (hT : T.IsExplicit)
    {p : ℕ} (hord : T.HasFaaButcherOrder p) {G : E → E} (hG : ContDiff ℝ p G) (y₀ : E)
    {r : ℕ} (hr : r < p) :
    iteratedDeriv r (fun u : ℝ ↦ ∑ i : Fin s, T.weights i • G (T.explicitStages G u y₀ i)) 0 =
      (((r + 1 : ℕ) : ℝ))⁻¹ • ∑ τ : ButcherTableau.FaaTree (r + 1), τ.elemDiff G y₀ := by
  have hst_cd : ∀ i : Fin s, ContDiff ℝ p (fun u : ℝ ↦ T.explicitStages G u y₀ i) := fun i ↦
    (contDiff_explicitStages_uncurry T hG i).comp (contDiff_id.prodMk contDiff_const)
  have hinc :
      iteratedDeriv r (fun u : ℝ ↦ ∑ i : Fin s, T.weights i • G (T.explicitStages G u y₀ i)) 0 =
        ∑ τ : ButcherTableau.FaaTree (r + 1),
          ((τ.slopeCoeff : ℝ) * T.faaTreeWeight τ) • τ.elemDiff G y₀ := by
    rw [iteratedDeriv_fun_sum (f := fun i u ↦ T.weights i • G (T.explicitStages G u y₀ i))
      fun i _ ↦ (contDiff_const.smul
        ((hG.comp (hst_cd i)).of_le (by exact_mod_cast hr.le))).contDiffAt]
    simp_rw [iteratedDeriv_fun_const_smul_field,
      iteratedDeriv_explicitStageSlope_zero hT hG y₀ hr.le, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [← Finset.sum_smul, ButcherTableau.faaTreeWeight_def, Finset.mul_sum]
    exact congrArg (· • τ.elemDiff G y₀) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hinc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have htree := hord.2 (r + 1) (by omega) (by omega) τ
  have hdens : ((r + 1 : ℕ) : ℝ) * (τ.slopeCoeff : ℝ) = (τ.density : ℝ) := by
    exact_mod_cast ButcherTableau.FaaTree.succ_mul_slopeCoeff_eq_density τ
  have hsc_ne : (τ.slopeCoeff : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ButcherTableau.FaaTree.slopeCoeff_pos τ).ne'
  have hr_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
  congr 1; rw [htree, ← hdens]; field_simp [hsc_ne, hr_ne]

private lemma iteratedDeriv_comp_eq_sum_elemDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℕ} {G : E → E} {γ : ℝ → E} (hG : ContDiff ℝ p G)
    (hγ_ode : ∀ t : ℝ, HasDerivAt γ (G (γ t)) t) :
    ∀ {r : ℕ}, r ≤ p → ∀ t : ℝ,
      iteratedDeriv r (G ∘ γ) t = ∑ τ : ButcherTableau.FaaTree (r + 1), τ.elemDiff G (γ t) := by
  have hγ_cd : ContDiff ℝ (p + 1) γ := ODE.contDiff_of_hasDerivAt_autonomous hG hγ_ode
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hrp t
    have hfaa := iteratedDeriv_vcomp_eq_sum_orderedFinpartition (n := p) (i := r)
      (g := G) (f := γ) (x := t) hG.contDiffAt
      (hγ_cd.of_le (by exact_mod_cast Nat.le_succ p)).contDiffAt (by exact_mod_cast hrp)
    rw [hfaa, ← (ButcherTableau.FaaTree.equivSigma r).symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have harg : (fun j : Fin c.length ↦ iteratedDeriv (c.partSize j) γ t) =
        fun j : Fin c.length ↦
          ∑ τ : ButcherTableau.FaaTree (c.partSize j), τ.elemDiff G (γ t) := by
      ext j
      have hpos := c.partSize_pos j
      have hle := c.partSize_le j
      have hsub : c.partSize j - 1 + 1 = c.partSize j := Nat.sub_add_cancel hpos
      rw [← hsub, iteratedDeriv_succ', show deriv γ = G ∘ γ from funext fun s ↦ (hγ_ode s).deriv,
        ih (c.partSize j - 1) (by omega) (by omega) t]
    rw [harg]
    change (iteratedFDeriv ℝ c.length G (γ t)).toMultilinearMap
      (fun j ↦ ∑ τ : ButcherTableau.FaaTree (c.partSize j), τ.elemDiff G (γ t)) = _
    rw [(iteratedFDeriv ℝ c.length G (γ t)).toMultilinearMap.map_sum]; rfl

private lemma norm_iteratedDeriv_fst_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} {Φ : ℝ × E → E} (hΦ : ContDiff ℝ p Φ) (u : ℝ) (y₀ : E) :
    ‖iteratedDeriv p (fun u' : ℝ ↦ Φ (u', y₀)) u‖ ≤ ‖iteratedFDeriv ℝ p Φ (u, y₀)‖ := by
  let L : ℝ →L[ℝ] ℝ × E := ContinuousLinearMap.inl ℝ ℝ E
  have hΦ_shift : ContDiff ℝ p (fun w : ℝ × E ↦ Φ ((0, y₀) + w)) :=
    hΦ.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv,
    show (fun u' : ℝ ↦ Φ (u', y₀)) = (fun w : ℝ × E ↦ Φ ((0, y₀) + w)) ∘ L from
      funext fun _ ↦ by simp [L],
    L.iteratedFDeriv_comp_right hΦ_shift u le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left,
    show ((0 : ℝ), y₀) + L u = (u, y₀) by simp [L]]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by simp [L, Prod.norm_def])

private lemma explicitStep_localTruncationDefect_le_of_compact_invariant {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℕ}
    (T : ButcherTableau p) (hp : 1 ≤ p) (hT : T.IsExplicit) (hord : T.HasFaaButcherOrder p)
    {v : E → E} {K : NNReal} (hv : LipschitzWith K v) (hv_cd : ContDiff ℝ ⊤ v)
    {B : Set E} (hB_comp : IsCompact B)
    (hB_inv : ∀ y ∈ B, ∀ {t : ℝ}, 0 ≤ t → TauCeti.flowOfLipschitz v hv t y ∈ B) :
    ∃ C_loc ≥ (0 : ℝ), ∀ y ∈ B, ∀ h : ℝ, 0 ≤ h →
      ‖localTruncationDefect (T.explicitStep v) (TauCeti.flowOfLipschitz v hv) h y‖ ≤
        C_loc * h ^ (p + 1) := by
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · exact ⟨0, le_rfl, fun _ hy ↦ (Set.notMem_empty _ hy).elim⟩
  let φ := TauCeti.flowOfLipschitz v hv
  have hv_cd_succ : ContDiff ℝ (p + 1 : ℕ) v := hv_cd.of_le le_top
  have hv_cd_p : ContDiff ℝ p v := hv_cd.of_le le_top
  let Φ_num : ℝ × E → E := fun uy ↦ T.explicitStep v uy.1 uy.2
  have hΦ_cd : ContDiff ℝ (p + 1 : ℕ) Φ_num := by
    rw [show Φ_num = fun uy : ℝ × E ↦ uy.2 + uy.1 • ∑ i : Fin p,
        T.weights i • v (T.explicitStages v uy.1 uy.2 i) from
      funext fun uy ↦ T.explicitStep_eq_add_smul v uy.1 uy.2]
    exact contDiff_snd.add (contDiff_fst.smul (ContDiff.sum fun i _ ↦
      contDiff_const.smul (hv_cd_succ.comp (contDiff_explicitStages_uncurry T hv_cd_succ i))))
  obtain ⟨uy_max, _, hmax_num⟩ := (isCompact_Icc.prod hB_comp).exists_isMaxOn
    (Set.Nonempty.prod ⟨0, le_rfl, zero_le_one⟩ hB_ne)
    (hΦ_cd.continuous_iteratedFDeriv le_rfl).norm.continuousOn
  obtain ⟨z_ex, _, hmax_ex⟩ := hB_comp.exists_isMaxOn hB_ne
    (ODE.contDiff_autonomousJet_top hv_cd (p + 1)).continuous.norm.continuousOn
  obtain ⟨z_b, _, hmax_b⟩ := hB_comp.exists_isMaxOn hB_ne continuous_norm.continuousOn
  obtain ⟨z_v, _, hmax_v⟩ := hB_comp.exists_isMaxOn hB_ne hv.continuous.norm.continuousOn
  let M_num : ℝ := ‖iteratedFDeriv ℝ (p + 1) Φ_num uy_max‖
  let M_ex : ℝ := ‖ODE.autonomousJet v (p + 1) z_ex‖
  let R_B : ℝ := ‖z_b‖
  let M_v : ℝ := ‖v z_v‖
  let C_small : ℝ := (M_num + M_ex) / (Nat.factorial p : ℝ)
  let C_large : ℝ :=
    T.weightNorm * M_v * (1 + (K : ℝ) * T.rowSumNorm * (1 + T.rowSumNorm * (K : ℝ)) ^ (p - 1)) +
      2 * R_B
  refine ⟨max C_small C_large, le_max_of_le_left (by positivity), fun y hy h hh ↦ ?_⟩
  rcases hh.eq_or_lt with rfl | hh_pos
  · simp [localTruncationDefect_apply]
  by_cases hh1 : h ≤ 1
  · let G_num : ℝ → E := fun u ↦ T.explicitStep v u y
    let γ : ℝ → E := fun u ↦ φ u y
    have hG_cd : ContDiff ℝ (p + 1 : ℕ) G_num :=
      hΦ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hγ_cd : ContDiff ℝ ((p + 1 : ℕ) + 1 : ℕ) γ :=
      ODE.contDiff_of_hasDerivAt_autonomous hv_cd_succ (TauCeti.hasDerivAt_flowOfLipschitz hv y)
    have hrem1 := taylor_mean_remainder_bound hG_cd.contDiffOn ⟨hh, hh1⟩ fun u hu ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hG_cd.contDiffAt hu]
      exact (norm_iteratedDeriv_fst_le hΦ_cd u y).trans (isMaxOn_iff.mp hmax_num (u, y) ⟨hu, hy⟩)
    have hrem2 := taylor_mean_remainder_bound
      (hγ_cd.of_le (by exact_mod_cast Nat.le_succ (p + 1))).contDiffOn ⟨hh, hh1⟩ fun u hu ↦ by
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
          (hγ_cd.of_le (by exact_mod_cast Nat.le_succ (p + 1))).contDiffAt hu,
          ODE.iteratedDeriv_flowOfLipschitz_eq_autonomousJet hv hv_cd_p le_rfl y u]
        exact isMaxOn_iff.mp hmax_ex (φ u y) (hB_inv y hy hu.1)
    have hpoly_eq : taylorWithinEval G_num p (Set.Icc 0 1) 0 h =
        taylorWithinEval γ p (Set.Icc 0 1) 0 h := by
      rw [taylor_within_apply, taylor_within_apply]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmp : m ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hG_cd.of_le (by exact_mod_cast hmp.trans (Nat.le_succ p))).contDiffAt h0,
        iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hγ_cd.of_le (by exact_mod_cast hmp.trans (by omega))).contDiffAt h0]
      congr 1
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp [G_num, γ, φ]
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
        have hrp : r < p := Nat.lt_of_succ_le hmp
        have hΨ_cd : ContDiff ℝ (r + 1)
            (fun u ↦ ∑ i : Fin p, T.weights i • v (T.explicitStages v u y i)) :=
          ContDiff.sum fun i _ ↦ contDiff_const.smul ((hv_cd_p.comp
            ((contDiff_explicitStages_uncurry T hv_cd_p i).comp
              (contDiff_id.prodMk contDiff_const))).of_le (by exact_mod_cast hmp))
        have hG_deriv : iteratedDeriv (r + 1) G_num 0 =
            ∑ τ : ButcherTableau.FaaTree (r + 1), τ.elemDiff v y := by
          rw [show G_num = fun u ↦ y + u • ∑ i : Fin p,
              T.weights i • v (T.explicitStages v u y i) from
            funext fun u ↦ T.explicitStep_eq_add_smul v u y,
            iteratedDeriv_const_add (Nat.succ_pos r), iteratedDeriv_id_smul_zero hΨ_cd.contDiffAt,
            iteratedDeriv_explicitIncrement_zero_of_hasFaaButcherOrder hT hord hv_cd_p y hrp,
            smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)), one_smul]
        have hγ_deriv : iteratedDeriv (r + 1) γ 0 =
            ∑ τ : ButcherTableau.FaaTree (r + 1), τ.elemDiff v y := by
          rw [iteratedDeriv_succ', show deriv γ = v ∘ γ from funext fun s ↦
            (TauCeti.hasDerivAt_flowOfLipschitz hv y s).deriv,
            iteratedDeriv_comp_eq_sum_elemDiff hv_cd_p (TauCeti.hasDerivAt_flowOfLipschitz hv y)
              hrp.le 0]
          simp
        rw [hG_deriv, hγ_deriv]
    have hsub_eq : T.explicitStep v h y - φ h y =
        (G_num h - taylorWithinEval G_num p (Set.Icc 0 1) 0 h) -
          (γ h - taylorWithinEval γ p (Set.Icc 0 1) 0 h) := by
      rw [hpoly_eq]
      exact (sub_sub_sub_cancel_right (G_num h) (γ h)
        (taylorWithinEval γ p (Set.Icc 0 1) 0 h)).symm
    rw [localTruncationDefect_apply, hsub_eq]
    refine (norm_sub_le _ _).trans ((add_le_add hrem1 hrem2).trans ?_)
    rw [sub_zero, ← add_div, ← add_mul, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hh (p + 1))
  · have h1_le : 1 ≤ h := le_of_not_ge hh1
    have hR_nn : 0 ≤ T.rowSumNorm := T.rowSumNorm_nonneg
    have hflow_bd : ‖y - φ h y‖ ≤ (2 * R_B) * h ^ (p + 1) := by
      have hy_b : ‖y‖ ≤ R_B := isMaxOn_iff.mp hmax_b y hy
      have hφ_b : ‖φ h y‖ ≤ R_B := isMaxOn_iff.mp hmax_b (φ h y) (hB_inv y hy hh)
      exact ((norm_sub_le y (φ h y)).trans (by linarith)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1_le))
    have hst_bound : ∀ i : Fin p, ‖v (T.explicitStages v h y i)‖ ≤
        (1 + (K : ℝ) * T.rowSumNorm * (1 + T.rowSumNorm * (K : ℝ)) ^ (p - 1)) * M_v * h ^ p := by
      intro i
      have hst := T.norm_explicitStages_sub_self_le K.coe_nonneg
        (fun a b ↦ by simpa [dist_eq_norm] using hv.dist_le_mul a b) h y i
      rw [abs_of_nonneg hh] at hst
      have hbase_le : 1 + h * T.rowSumNorm * (K : ℝ) ≤ (1 + T.rowSumNorm * (K : ℝ)) * h := by
        nlinarith [mul_nonneg hR_nn K.coe_nonneg]
      have hpow_le : (1 + h * T.rowSumNorm * (K : ℝ)) ^ (i.1 - 1) ≤
          (1 + T.rowSumNorm * (K : ℝ)) ^ (p - 1) * h ^ (p - 1) :=
        (pow_le_pow_left₀ (by positivity) hbase_le _).trans_eq (mul_pow _ _ _) |>.trans
          (mul_le_mul (pow_le_pow_right₀ (by linarith [mul_nonneg hR_nn K.coe_nonneg])
            (Nat.sub_le_sub_right i.2.le 1))
            (pow_le_pow_right₀ h1_le (Nat.sub_le_sub_right i.2.le 1))
            (pow_nonneg hh _) (pow_nonneg (by positivity) _))
      have hvi : ‖v (T.explicitStages v h y i)‖ ≤
        ‖v y‖ + (K : ℝ) * ‖T.explicitStages v h y i - y‖ := by
        simpa [add_sub_cancel] using (norm_add_le (v y) (v (T.explicitStages v h y i) - v y)).trans
          (add_le_add le_rfl (by simpa [dist_eq_norm] using hv.dist_le_mul _ _))
      have hp_eq : h * h ^ (p - 1) = h ^ p := by
        conv_rhs => rw [← Nat.sub_add_cancel hp, pow_add, pow_one, mul_comm]
      calc ‖v (T.explicitStages v h y i)‖
          ≤ ‖v y‖ + (K : ℝ) * (h * T.rowSumNorm *
              ((1 + T.rowSumNorm * (K : ℝ)) ^ (p - 1) * h ^ (p - 1)) * ‖v y‖) := by
            refine hvi.trans (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (hst.trans ?_) K.coe_nonneg))
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (mul_nonneg hh hR_nn)) (norm_nonneg _)
        _ = (1 + (K : ℝ) * T.rowSumNorm * (1 +
          T.rowSumNorm * (K : ℝ)) ^ (p - 1) * h ^ p) * ‖v y‖ := by
            rw [← hp_eq]; ring
        _ ≤ (h ^ p + (K : ℝ) * T.rowSumNorm * (1 +
          T.rowSumNorm * (K : ℝ)) ^ (p - 1) * h ^ p) * M_v := by
            refine mul_le_mul ?_ (isMaxOn_iff.mp hmax_v y hy) (norm_nonneg _) (by positivity)
            gcongr; exact one_le_pow₀ h1_le
        _ = (1 + (K : ℝ) * T.rowSumNorm * (1 +
          T.rowSumNorm * (K : ℝ)) ^ (p - 1)) * M_v * h ^ p := by
            ring
    have hstep_bd : ‖T.explicitStep v h y - y‖ ≤
        (T.weightNorm * M_v * (1 + (K : ℝ) * T.rowSumNorm *
          (1 + T.rowSumNorm * (K : ℝ)) ^ (p - 1))) * h ^ (p + 1) := by
      rw [T.explicitStep_eq_add_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hh]
      have hsum_bd : ‖∑ i : Fin p, T.weights i • v (T.explicitStages v h y i)‖ ≤
          T.weightNorm *
            ((1 + (K : ℝ) * T.rowSumNorm * (1 + T.rowSumNorm * (K : ℝ)) ^ (p - 1)) * M_v *
              h ^ p) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ i : Fin p, ‖T.weights i • v (T.explicitStages v h y i)‖
            ≤ ∑ i : Fin p, ‖T.weights i‖ *
                ((1 + (K : ℝ) * T.rowSumNorm * (1 + T.rowSumNorm * (K : ℝ)) ^ (p - 1)) *
                  M_v * h ^ p) :=
              Finset.sum_le_sum fun i _ ↦ by
                rw [norm_smul]
                exact mul_le_mul_of_nonneg_left (hst_bound i) (norm_nonneg _)
          _ = T.weightNorm *
                ((1 + (K : ℝ) * T.rowSumNorm * (1 + T.rowSumNorm * (K : ℝ)) ^ (p - 1)) *
                  M_v * h ^ p) := by
              simp only [← Finset.sum_mul, ButcherTableau.weightNorm_def, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hsum_bd hh).trans_eq (by rw [pow_succ]; ring)
    rw [localTruncationDefect_apply, show T.explicitStep v h y - φ h y =
      (T.explicitStep v h y - y) + (y - φ h y) by abel]
    exact (norm_add_le _ _).trans ((add_le_add hstep_bd hflow_bd).trans (by
      rw [← add_mul]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hh (p + 1))))

/-! #### Proposition 4.1(i) on `parallelRegField` and `multiGeneField` -/

/-- **Proposition 4.1(i) (general one-step form on `parallelRegField`)**: any one-step method
`Φ` satisfying exact `e^{L h}` stability and `O(h^{p+1})` local truncation error on the compact
forward-invariant box `B' = ∏ᵢ [0, max{x₀ᵢ, κᵢ / γᵢ}]` converges with order `p` uniformly on
`[0, ∞)` with explicit Lipschitz constant `L = parallelRegLip A R κ γ lam`. -/
theorem prop_apriori_parallelReg_oneStep_exactLip {V : Type*} [Fintype V] [Nonempty V]
    (A R : V → Finset V) {κ γ : V → ℝ} (θ : V → V → ℝ) (lam : ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i)
    (Φ : ℝ → (V → ℝ) → (V → ℝ)) {p : ℕ} {C_p : ℝ} (hC_p : 0 ≤ C_p)
    (hstab : ∀ {h : ℝ}, 0 < h → ∀ u w : V → ℝ,
      ‖Φ h u - Φ h w‖ ≤ Real.exp ((parallelRegLip A R κ γ lam : ℝ) * h) * ‖u - w‖)
    (hloc : ∀ y ∈ {x : V → ℝ | ∀ i, x i ∈ Set.Icc 0 (max (x₀ i) (κ i / γ i))}, ∀ {h : ℝ}, 0 < h →
      ‖localTruncationDefect Φ (parallelRegFlow A R κ γ θ lam) h y‖ ≤ C_p * h ^ (p + 1)) :
    let L : ℝ := parallelRegLip A R κ γ lam
    0 < L ∧
      (∀ {h : ℝ} {m : ℕ}, 0 < h →
        ‖(Φ h)^[m] x₀ - parallelRegFlow A R κ γ θ lam (m * h) x₀‖ ≤
          (C_p / L) * h ^ p * (Real.exp (L * (m * h)) - 1)) := by
  intro L
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hL_pos : 0 < L := by
    have hle : ‖γ i₀‖₊ ≤ parallelRegLip A R κ γ lam := by
      rw [parallelRegLip_def]
      exact le_trans le_self_add (Finset.le_sup (f := fun j ↦
        ‖γ j‖₊ + ‖κ j‖₊ * ‖lam‖₊ * (((A j).card + (R j).card : ℕ) : ℝ≥0) / 4)
        (Finset.mem_univ i₀))
    exact (show (0 : ℝ) < ‖γ i₀‖₊ by simpa [coe_nnNorm, abs_of_pos (hγ i₀)] using hγ i₀).trans_le
      (NNReal.coe_le_coe.mpr hle)
  refine ⟨hL_pos, fun {h} {m} hh ↦ ?_⟩
  obtain ⟨_, _, hinv⟩ := parallelRegFlow_max_box_invariant A R θ lam hκ hγ hx₀
  rw [parallelRegFlow_def]
  refine norm_iterate_sub_flowOfLipschitz_le_exactLip (lipschitzWith_parallelRegField A R κ γ θ lam)
    x₀ hL_pos hh hC_p (hstab hh) fun k _ ↦ ?_
  have hflow_step : parallelRegFlow A R κ γ θ lam (((k : ℕ) + 1 : ℕ) * h) x₀ =
      parallelRegFlow A R κ γ θ lam h (parallelRegFlow A R κ γ θ lam (k * h) x₀) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, Flow.map_add]
  have hloc_k := hloc _ (fun i ↦ hinv (mul_nonneg (Nat.cast_nonneg k) hh.le) i) hh
  rw [localTruncationDefect_apply, ← hflow_step, parallelRegFlow_def] at hloc_k
  simpa only [Nat.cast_add, Nat.cast_one] using hloc_k

private lemma prop_apriori_parallelReg_of_tableau {V : Type*} [Fintype V] [Nonempty V]
    (A R : V → Finset V) {κ γ : V → ℝ} (θ : V → V → ℝ) (lam : ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i)
    {p : ℕ} (T : ButcherTableau p) (hp : 1 ≤ p) (hT : T.IsExplicit)
    (hord : T.HasFaaButcherOrder p)
    (hstab : ∀ {h : ℝ}, 0 ≤ h → ∀ u w : V → ℝ,
      ‖T.explicitStep (parallelRegField A R κ γ θ lam) h u -
          T.explicitStep (parallelRegField A R κ γ θ lam) h w‖ ≤
        Real.exp ((parallelRegLip A R κ γ lam : ℝ) * h) * ‖u - w‖) :
    let v := parallelRegField A R κ γ θ lam
    let L : ℝ := parallelRegLip A R κ γ lam
    0 < L ∧ ∃ C_p ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(T.explicitStep v h)^[m] x₀ - parallelRegFlow A R κ γ θ lam (m * h) x₀‖ ≤
        (C_p / L) * h ^ p * (Real.exp (L * (m * h)) - 1) := by
  intro v L
  have hbox := parallelRegFlow_max_box_invariant A R θ lam hκ hγ hx₀
  obtain ⟨C_p, hC_p, hloc⟩ :=
    explicitStep_localTruncationDefect_le_of_compact_invariant T hp hT hord
      (lipschitzWith_parallelRegField A R κ γ θ lam)
      (contDiff_parallelRegField A R κ γ θ lam (m := ⊤))
      hbox.1 (fun y hy _ ht ↦ by simpa [parallelRegFlow_def] using hbox.2.1 y hy ht)
  have hmain := prop_apriori_parallelReg_oneStep_exactLip A R θ lam hκ hγ hx₀ (T.explicitStep v)
    hC_p (fun {h} hh ↦ hstab hh.le)
    (fun y hy {h} hh ↦ by simpa [parallelRegFlow_def] using hloc y hy h hh.le)
  exact ⟨hmain.1, C_p, hC_p, hmain.2⟩

/-- **Proposition 4.1(i)** on `parallelRegField` for Forward Euler (`p = 1`). -/
theorem prop_apriori_parallelReg_exactLip_euler {V : Type*} [Fintype V] [Nonempty V]
    (A R : V → Finset V) {κ γ : V → ℝ} (θ : V → V → ℝ) (lam : ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    let v := parallelRegField A R κ γ θ lam
    let L : ℝ := parallelRegLip A R κ γ lam
    0 < L ∧ ∃ C_1 ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(forwardEulerTableau.explicitStep v h)^[m] x₀ -
          parallelRegFlow A R κ γ θ lam (m * h) x₀‖ ≤
        (C_1 / L) * h * (Real.exp (L * (m * h)) - 1) := by
  simpa only [pow_one] using prop_apriori_parallelReg_of_tableau A R θ lam hκ hγ hx₀
    forwardEulerTableau le_rfl forwardEulerTableau_isExplicit
    forwardEulerTableau_hasFaaButcherOrder_one fun hh u w ↦
      explicitStep_norm_sub_le_exp_forwardEuler (parallelRegLip A R κ γ lam).coe_nonneg
        (fun a b ↦ by simpa [dist_eq_norm] using
          (lipschitzWith_parallelRegField A R κ γ θ lam).dist_le_mul a b) hh u w

/-- **Proposition 4.1(i)** on `parallelRegField` for Explicit Midpoint (`p = 2`). -/
theorem prop_apriori_parallelReg_exactLip_midpoint {V : Type*} [Fintype V] [Nonempty V]
    (A R : V → Finset V) {κ γ : V → ℝ} (θ : V → V → ℝ) (lam : ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    let v := parallelRegField A R κ γ θ lam
    let L : ℝ := parallelRegLip A R κ γ lam
    0 < L ∧ ∃ C_2 ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(explicitMidpointTableau.explicitStep v h)^[m] x₀ -
          parallelRegFlow A R κ γ θ lam (m * h) x₀‖ ≤
        (C_2 / L) * h ^ 2 * (Real.exp (L * (m * h)) - 1) :=
  prop_apriori_parallelReg_of_tableau A R θ lam hκ hγ hx₀
    explicitMidpointTableau (by norm_num) explicitMidpointTableau_isExplicit
    explicitMidpointTableau_hasFaaButcherOrder_two fun hh u w ↦
      explicitStep_norm_sub_le_exp_explicitMidpoint (parallelRegLip A R κ γ lam).coe_nonneg
        (fun a b ↦ by simpa [dist_eq_norm] using
          (lipschitzWith_parallelRegField A R κ γ θ lam).dist_le_mul a b) hh u w

/-- **Proposition 4.1(i)** on `parallelRegField` for Explicit Heun (`p = 2`). -/
theorem prop_apriori_parallelReg_exactLip_heun {V : Type*} [Fintype V] [Nonempty V]
    (A R : V → Finset V) {κ γ : V → ℝ} (θ : V → V → ℝ) (lam : ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    let v := parallelRegField A R κ γ θ lam
    let L : ℝ := parallelRegLip A R κ γ lam
    0 < L ∧ ∃ C_2 ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(heunTableau.explicitStep v h)^[m] x₀ - parallelRegFlow A R κ γ θ lam (m * h) x₀‖ ≤
        (C_2 / L) * h ^ 2 * (Real.exp (L * (m * h)) - 1) :=
  prop_apriori_parallelReg_of_tableau A R θ lam hκ hγ hx₀
    heunTableau (by norm_num) heunTableau_isExplicit heunTableau_hasFaaButcherOrder_two
    fun hh u w ↦ explicitStep_norm_sub_le_exp_heun (parallelRegLip A R κ γ lam).coe_nonneg
      (fun a b ↦ by simpa [dist_eq_norm] using
        (lipschitzWith_parallelRegField A R κ γ θ lam).dist_le_mul a b) hh u w

/-- **Proposition 4.1(i)** on `parallelRegField` for Shu–Osher RK3 (`p = 3`). -/
theorem prop_apriori_parallelReg_exactLip_shuOsherRK3 {V : Type*} [Fintype V] [Nonempty V]
    (A R : V → Finset V) {κ γ : V → ℝ} (θ : V → V → ℝ) (lam : ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    let v := parallelRegField A R κ γ θ lam
    let L : ℝ := parallelRegLip A R κ γ lam
    0 < L ∧ ∃ C_3 ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(shuOsherRK3Tableau.explicitStep v h)^[m] x₀ -
          parallelRegFlow A R κ γ θ lam (m * h) x₀‖ ≤
        (C_3 / L) * h ^ 3 * (Real.exp (L * (m * h)) - 1) :=
  prop_apriori_parallelReg_of_tableau A R θ lam hκ hγ hx₀
    shuOsherRK3Tableau (by norm_num) shuOsherRK3Tableau_isExplicit
    shuOsherRK3Tableau_hasFaaButcherOrder_three fun hh u w ↦
      explicitStep_norm_sub_le_exp_shuOsherRK3 (parallelRegLip A R κ γ lam).coe_nonneg
        (fun a b ↦ by simpa [dist_eq_norm] using
          (lipschitzWith_parallelRegField A R κ γ θ lam).dist_le_mul a b) hh u w

/-- **Proposition 4.1(i)** on `parallelRegField` for Classical RK4 (`p = 4`). -/
theorem prop_apriori_parallelReg_exactLip_classicRK4 {V : Type*} [Fintype V] [Nonempty V]
    (A R : V → Finset V) {κ γ : V → ℝ} (θ : V → V → ℝ) (lam : ℝ)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    let v := parallelRegField A R κ γ θ lam
    let L : ℝ := parallelRegLip A R κ γ lam
    0 < L ∧ ∃ C_4 ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(classicRK4Tableau.explicitStep v h)^[m] x₀ -
          parallelRegFlow A R κ γ θ lam (m * h) x₀‖ ≤
        (C_4 / L) * h ^ 4 * (Real.exp (L * (m * h)) - 1) :=
  prop_apriori_parallelReg_of_tableau A R θ lam hκ hγ hx₀
    classicRK4Tableau (by norm_num) classicRK4Tableau_isExplicit
    classicRK4Tableau_hasFaaButcherOrder_four fun hh u w ↦
      explicitStep_norm_sub_le_exp_classicRK4 (parallelRegLip A R κ γ lam).coe_nonneg
        (fun a b ↦ by simpa [dist_eq_norm] using
          (lipschitzWith_parallelRegField A R κ γ θ lam).dist_le_mul a b) hh u w

private lemma prop_apriori_multiGene_of_tableau {V : Type*} [Fintype V] [Nonempty V]
    {κ γ : V → ℝ} (θ lam : V → ℝ) (rules : V → PropFormula V)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i)
    {p : ℕ} (T : ButcherTableau p) (hp : 1 ≤ p) (hT : T.IsExplicit)
    (hord : T.HasFaaButcherOrder p)
    (hstab : ∀ {h : ℝ}, 0 ≤ h → ∀ u w : V → ℝ,
      ‖T.explicitStep (multiGeneField κ γ θ lam rules) h u -
          T.explicitStep (multiGeneField κ γ θ lam rules) h w‖ ≤
        Real.exp ((multiGeneLip κ γ lam rules : ℝ) * h) * ‖u - w‖) :
    let v := multiGeneField κ γ θ lam rules
    let L : ℝ := multiGeneLip κ γ lam rules
    0 < L ∧ ∃ C_p ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(T.explicitStep v h)^[m] x₀ - multiGeneFlow κ γ θ lam rules (m * h) x₀‖ ≤
        (C_p / L) * h ^ p * (Real.exp (L * (m * h)) - 1) := by
  intro v L
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hL_pos : 0 < L := by
    have hle : ‖γ i₀‖₊ ≤ multiGeneLip κ γ lam rules := by
      rw [multiGeneLip_def]
      exact le_trans le_add_self (Finset.le_sup (f := fun j ↦
        ‖κ j‖₊ * deMorganLip lam (rules j) + ‖γ j‖₊) (Finset.mem_univ i₀))
    exact (show (0 : ℝ) < ‖γ i₀‖₊ by simpa [coe_nnNorm, abs_of_pos (hγ i₀)] using hγ i₀).trans_le
      (NNReal.coe_le_coe.mpr hle)
  have hbox := multiGeneFlow_max_box_invariant θ lam rules hκ hγ hx₀
  obtain ⟨C_p, hC_p, hloc⟩ :=
    explicitStep_localTruncationDefect_le_of_compact_invariant T hp hT hord
      (lipschitzWith_multiGeneField κ γ θ lam rules)
      (contDiff_multiGeneField κ γ θ lam rules (m := ⊤))
      hbox.1 (fun y hy _ ht ↦ by simpa [multiGeneFlow_def] using hbox.2.1 y hy ht)
  refine ⟨hL_pos, C_p, hC_p, fun {h} {m} hh ↦ ?_⟩
  rw [multiGeneFlow_def]
  refine norm_iterate_sub_flowOfLipschitz_le_exactLip (lipschitzWith_multiGeneField κ γ θ lam rules)
    x₀ hL_pos hh hC_p (hstab hh.le) fun k _ ↦ ?_
  have hflow_step : multiGeneFlow κ γ θ lam rules (((k : ℕ) + 1 : ℕ) * h) x₀ =
      multiGeneFlow κ γ θ lam rules h (multiGeneFlow κ γ θ lam rules (k * h) x₀) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm, Flow.map_add]
  have hloc_k := hloc _ (fun i ↦ hbox.2.2 (mul_nonneg (Nat.cast_nonneg k) hh.le) i) h hh.le
  rw [localTruncationDefect_apply, ← multiGeneFlow_def, ← hflow_step, multiGeneFlow_def] at hloc_k
  simpa only [Nat.cast_add, Nat.cast_one] using hloc_k

/-- **Proposition 4.1(i)** on `multiGeneField` for Forward Euler (`p = 1`). -/
theorem prop_apriori_multiGene_exactLip_euler {V : Type*} [Fintype V] [Nonempty V]
    {κ γ : V → ℝ} (θ lam : V → ℝ) (rules : V → PropFormula V)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    let v := multiGeneField κ γ θ lam rules
    let L : ℝ := multiGeneLip κ γ lam rules
    0 < L ∧ ∃ C_1 ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(forwardEulerTableau.explicitStep v h)^[m] x₀ -
          multiGeneFlow κ γ θ lam rules (m * h) x₀‖ ≤
        (C_1 / L) * h * (Real.exp (L * (m * h)) - 1) := by
  simpa only [pow_one] using prop_apriori_multiGene_of_tableau θ lam rules hκ hγ hx₀
    forwardEulerTableau le_rfl forwardEulerTableau_isExplicit
    forwardEulerTableau_hasFaaButcherOrder_one fun hh u w ↦
      explicitStep_norm_sub_le_exp_forwardEuler (multiGeneLip κ γ lam rules).coe_nonneg
        (fun a b ↦ by simpa [dist_eq_norm] using
          (lipschitzWith_multiGeneField κ γ θ lam rules).dist_le_mul a b) hh u w

/-- **Proposition 4.1(i)** on `multiGeneField` for Explicit Midpoint (`p = 2`). -/
theorem prop_apriori_multiGene_exactLip_midpoint {V : Type*} [Fintype V] [Nonempty V]
    {κ γ : V → ℝ} (θ lam : V → ℝ) (rules : V → PropFormula V)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    let v := multiGeneField κ γ θ lam rules
    let L : ℝ := multiGeneLip κ γ lam rules
    0 < L ∧ ∃ C_2 ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(explicitMidpointTableau.explicitStep v h)^[m] x₀ -
          multiGeneFlow κ γ θ lam rules (m * h) x₀‖ ≤
        (C_2 / L) * h ^ 2 * (Real.exp (L * (m * h)) - 1) :=
  prop_apriori_multiGene_of_tableau θ lam rules hκ hγ hx₀
    explicitMidpointTableau (by norm_num) explicitMidpointTableau_isExplicit
    explicitMidpointTableau_hasFaaButcherOrder_two fun hh u w ↦
      explicitStep_norm_sub_le_exp_explicitMidpoint (multiGeneLip κ γ lam rules).coe_nonneg
        (fun a b ↦ by simpa [dist_eq_norm] using
          (lipschitzWith_multiGeneField κ γ θ lam rules).dist_le_mul a b) hh u w

/-- **Proposition 4.1(i)** on `multiGeneField` for Shu–Osher RK3 (`p = 3`). -/
theorem prop_apriori_multiGene_exactLip_shuOsherRK3 {V : Type*} [Fintype V] [Nonempty V]
    {κ γ : V → ℝ} (θ lam : V → ℝ) (rules : V → PropFormula V)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    let v := multiGeneField κ γ θ lam rules
    let L : ℝ := multiGeneLip κ γ lam rules
    0 < L ∧ ∃ C_3 ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(shuOsherRK3Tableau.explicitStep v h)^[m] x₀ -
          multiGeneFlow κ γ θ lam rules (m * h) x₀‖ ≤
        (C_3 / L) * h ^ 3 * (Real.exp (L * (m * h)) - 1) :=
  prop_apriori_multiGene_of_tableau θ lam rules hκ hγ hx₀
    shuOsherRK3Tableau (by norm_num) shuOsherRK3Tableau_isExplicit
    shuOsherRK3Tableau_hasFaaButcherOrder_three fun hh u w ↦
      explicitStep_norm_sub_le_exp_shuOsherRK3 (multiGeneLip κ γ lam rules).coe_nonneg
        (fun a b ↦ by simpa [dist_eq_norm] using
          (lipschitzWith_multiGeneField κ γ θ lam rules).dist_le_mul a b) hh u w

/-- **Proposition 4.1(i)** on `multiGeneField` for Classical RK4 (`p = 4`). -/
theorem prop_apriori_multiGene_exactLip_classicRK4 {V : Type*} [Fintype V] [Nonempty V]
    {κ γ : V → ℝ} (θ lam : V → ℝ) (rules : V → PropFormula V)
    (hκ : ∀ i, 0 ≤ κ i) (hγ : ∀ i, 0 < γ i) {x₀ : V → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    let v := multiGeneField κ γ θ lam rules
    let L : ℝ := multiGeneLip κ γ lam rules
    0 < L ∧ ∃ C_4 ≥ (0 : ℝ), ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(classicRK4Tableau.explicitStep v h)^[m] x₀ -
          multiGeneFlow κ γ θ lam rules (m * h) x₀‖ ≤
        (C_4 / L) * h ^ 4 * (Real.exp (L * (m * h)) - 1) :=
  prop_apriori_multiGene_of_tableau θ lam rules hκ hγ hx₀
    classicRK4Tableau (by norm_num) classicRK4Tableau_isExplicit
    classicRK4Tableau_hasFaaButcherOrder_four fun hh u w ↦
      explicitStep_norm_sub_le_exp_classicRK4 (multiGeneLip κ γ lam rules).coe_nonneg
        (fun a b ↦ by simpa [dist_eq_norm] using
          (lipschitzWith_multiGeneField κ γ θ lam rules).dist_le_mul a b) hh u w

/-! ### 2. Section 4.7 (`subsec:convergence_check`): Six-Gene Motif Verification (`T = 6`) -/

private lemma sixGene_l2_le_sqrt_six_mul_linf (u : SixGene → ℝ) :
    Real.sqrt (∑ g : SixGene, u g ^ 2) ≤ Real.sqrt 6 * ‖u‖ := by
  have hsum : ∑ g : SixGene, u g ^ 2 ≤ ∑ _g : SixGene, ‖u‖ ^ 2 :=
    Finset.sum_le_sum fun g _ ↦ by
      have hgu : |u g| ≤ ‖u‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm u g
      exact sq_le_sq' (abs_le.mp hgu).1 (abs_le.mp hgu).2
  have hcard : (∑ _g : SixGene, ‖u‖ ^ 2) = 6 * ‖u‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card SixGene = 6 by decide, nsmul_eq_mul]
    norm_num
  calc Real.sqrt (∑ g : SixGene, u g ^ 2)
      ≤ Real.sqrt (6 * ‖u‖ ^ 2) := Real.sqrt_le_sqrt (hsum.trans_eq hcard)
    _ = Real.sqrt 6 * ‖u‖ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg u)]

private lemma sixGene_check_of_linf {p : ℕ} (T : ButcherTableau p) (C_p : ℝ)
    (hbound : ∀ {h : ℝ} {m : ℕ}, 0 < h →
      ‖(T.explicitStep sixGeneLogisticField h)^[m] sixGeneInit -
          sixGeneLogisticTraj (m * h)‖ ≤
        (C_p / (multiGeneLip sixGeneKappa sixGeneGamma sixGeneLam sixGeneRules : ℝ)) * h ^ p *
          (Real.exp ((multiGeneLip sixGeneKappa sixGeneGamma sixGeneLam sixGeneRules : ℝ) *
            (m * h)) - 1)) :
    ∀ k : ℕ,
      let L : ℝ := multiGeneLip sixGeneKappa sixGeneGamma sixGeneLam sixGeneRules
      let h : ℝ := 6 / (2 : ℝ) ^ k
      let err := (T.explicitStep sixGeneLogisticField h)^[2 ^ k] sixGeneInit - sixGeneLogisticTraj 6
      ‖err‖ ≤ (C_p / L) * h ^ p * (Real.exp (L * 6) - 1) ∧
        Real.sqrt (∑ g : SixGene, err g ^ 2) ≤
          (Real.sqrt 6 * C_p / L) * h ^ p * (Real.exp (L * 6) - 1) := by
  intro k L h err
  have hmT : ((2 ^ k : ℕ) : ℝ) * (6 / (2 : ℝ) ^ k) = 6 := by
    push_cast; field_simp [(by positivity : (2 : ℝ) ^ k ≠ 0)]
  have hmain : ‖err‖ ≤ (C_p / L) * h ^ p * (Real.exp (L * 6) - 1) := by
    have hres := hbound (h := h) (m := 2 ^ k) (by positivity)
    rw [hmT] at hres
    exact hres
  refine ⟨hmain, (sixGene_l2_le_sqrt_six_mul_linf err).trans ?_⟩
  calc Real.sqrt 6 * ‖err‖
      ≤ Real.sqrt 6 * ((C_p / L) * h ^ p * (Real.exp (L * 6) - 1)) :=
        mul_le_mul_of_nonneg_left hmain (Real.sqrt_nonneg _)
    _ = (Real.sqrt 6 * C_p / L) * h ^ p * (Real.exp (L * 6) - 1) := by ring

/-- **Section 4.7 (`subsec:convergence_check`) — Forward Euler (`p = 1`)** on `sixGeneLogisticField`
at `T = 6` and `h = 6 / 2 ^ k`. -/
theorem sixGene_convergence_check_euler :
    let L : ℝ := multiGeneLip sixGeneKappa sixGeneGamma sixGeneLam sixGeneRules
    0 < L ∧ ∃ C_1 ≥ (0 : ℝ), ∀ k : ℕ,
      let h : ℝ := 6 / (2 : ℝ) ^ k
      let err := (forwardEulerTableau.explicitStep sixGeneLogisticField h)^[2 ^ k] sixGeneInit -
        sixGeneLogisticTraj 6
      ‖err‖ ≤ (C_1 / L) * h * (Real.exp (L * 6) - 1) ∧
        Real.sqrt (∑ g : SixGene, err g ^ 2) ≤
          (Real.sqrt 6 * C_1 / L) * h * (Real.exp (L * 6) - 1) := by
  obtain ⟨hL, C_1, hC_1, hbound⟩ := prop_apriori_multiGene_exactLip_euler
    sixGeneTheta sixGeneLam sixGeneRules (fun g ↦ (sixGeneKappa_pos g).le) sixGeneGamma_pos
    fun g ↦ (sixGeneInit_mem_box g).1
  refine ⟨hL, C_1, hC_1, fun k ↦ ?_⟩
  simpa only [pow_one] using sixGene_check_of_linf forwardEulerTableau C_1
    (fun {h} {m} hh ↦ by
      simpa only [sixGeneLogisticField_def, sixGeneLogisticTraj_def, sixGeneLogisticFlow_def,
        pow_one] using hbound hh) k

/-- **Section 4.7 (`subsec:convergence_check`) — Explicit Midpoint (`p = 2`)** on
`sixGeneLogisticField` at `T = 6` and `h = 6 / 2 ^ k`. -/
theorem sixGene_convergence_check_midpoint :
    let L : ℝ := multiGeneLip sixGeneKappa sixGeneGamma sixGeneLam sixGeneRules
    0 < L ∧ ∃ C_2 ≥ (0 : ℝ), ∀ k : ℕ,
      let h : ℝ := 6 / (2 : ℝ) ^ k
      let err := (explicitMidpointTableau.explicitStep sixGeneLogisticField h)^[2 ^ k]
        sixGeneInit - sixGeneLogisticTraj 6
      ‖err‖ ≤ (C_2 / L) * h ^ 2 * (Real.exp (L * 6) - 1) ∧
        Real.sqrt (∑ g : SixGene, err g ^ 2) ≤
          (Real.sqrt 6 * C_2 / L) * h ^ 2 * (Real.exp (L * 6) - 1) := by
  obtain ⟨hL, C_2, hC_2, hbound⟩ := prop_apriori_multiGene_exactLip_midpoint
    sixGeneTheta sixGeneLam sixGeneRules (fun g ↦ (sixGeneKappa_pos g).le) sixGeneGamma_pos
    fun g ↦ (sixGeneInit_mem_box g).1
  exact ⟨hL, C_2, hC_2, sixGene_check_of_linf explicitMidpointTableau C_2 (fun {h} {m} hh ↦ by
    simpa only [sixGeneLogisticField_def, sixGeneLogisticTraj_def, sixGeneLogisticFlow_def] using
      hbound hh)⟩

/-- **Section 4.7 (`subsec:convergence_check`) — Classical RK4 (`p = 4`)** on
`sixGeneLogisticField` at `T = 6` and `h = 6 / 2 ^ k`. -/
theorem sixGene_convergence_check_classicRK4 :
    let L : ℝ := multiGeneLip sixGeneKappa sixGeneGamma sixGeneLam sixGeneRules
    0 < L ∧ ∃ C_4 ≥ (0 : ℝ), ∀ k : ℕ,
      let h : ℝ := 6 / (2 : ℝ) ^ k
      let err := (classicRK4Tableau.explicitStep sixGeneLogisticField h)^[2 ^ k] sixGeneInit -
        sixGeneLogisticTraj 6
      ‖err‖ ≤ (C_4 / L) * h ^ 4 * (Real.exp (L * 6) - 1) ∧
        Real.sqrt (∑ g : SixGene, err g ^ 2) ≤
          (Real.sqrt 6 * C_4 / L) * h ^ 4 * (Real.exp (L * 6) - 1) := by
  obtain ⟨hL, C_4, hC_4, hbound⟩ := prop_apriori_multiGene_exactLip_classicRK4
    sixGeneTheta sixGeneLam sixGeneRules (fun g ↦ (sixGeneKappa_pos g).le) sixGeneGamma_pos
    fun g ↦ (sixGeneInit_mem_box g).1
  exact ⟨hL, C_4, hC_4, sixGene_check_of_linf classicRK4Tableau C_4 (fun {h} {m} hh ↦ by
    simpa only [sixGeneLogisticField_def, sixGeneLogisticTraj_def, sixGeneLogisticFlow_def] using
      hbound hh)⟩

/-- Bundled Section 4.7 (`subsec:convergence_check`) verification at `T = 6`, step sizes
`h = 6 / 2 ^ k`, for Forward Euler (`p = 1`), Explicit Midpoint (`p = 2`), and Classical RK4
(`p = 4`). -/
theorem sixGene_convergence_check :
    let L : ℝ := multiGeneLip sixGeneKappa sixGeneGamma sixGeneLam sixGeneRules
    0 < L ∧
      (∃ C_1 ≥ (0 : ℝ), ∀ k : ℕ,
        let h : ℝ := 6 / (2 : ℝ) ^ k
        Real.sqrt (∑ g : SixGene,
            ((forwardEulerTableau.explicitStep sixGeneLogisticField h)^[2 ^ k] sixGeneInit g -
              sixGeneLogisticTraj 6 g) ^ 2) ≤
          (Real.sqrt 6 * C_1 / L) * h * (Real.exp (L * 6) - 1)) ∧
      (∃ C_2 ≥ (0 : ℝ), ∀ k : ℕ,
        let h : ℝ := 6 / (2 : ℝ) ^ k
        Real.sqrt (∑ g : SixGene,
            ((explicitMidpointTableau.explicitStep sixGeneLogisticField h)^[2 ^ k]
              sixGeneInit g - sixGeneLogisticTraj 6 g) ^ 2) ≤
          (Real.sqrt 6 * C_2 / L) * h ^ 2 * (Real.exp (L * 6) - 1)) ∧
      (∃ C_4 ≥ (0 : ℝ), ∀ k : ℕ,
        let h : ℝ := 6 / (2 : ℝ) ^ k
        Real.sqrt (∑ g : SixGene,
            ((classicRK4Tableau.explicitStep sixGeneLogisticField h)^[2 ^ k] sixGeneInit g -
              sixGeneLogisticTraj 6 g) ^ 2) ≤
          (Real.sqrt 6 * C_4 / L) * h ^ 4 * (Real.exp (L * 6) - 1)) := by
  obtain ⟨hL, C_1, hC_1, h1⟩ := sixGene_convergence_check_euler
  obtain ⟨_, C_2, hC_2, h2⟩ := sixGene_convergence_check_midpoint
  obtain ⟨_, C_4, hC_4, h4⟩ := sixGene_convergence_check_classicRK4
  exact ⟨hL, ⟨C_1, hC_1, fun k ↦ (h1 k).2⟩, ⟨C_2, hC_2, fun k ↦ (h2 k).2⟩,
    ⟨C_4, hC_4, fun k ↦ (h4 k).2⟩⟩

end Papers.arxiv_2605_01056
