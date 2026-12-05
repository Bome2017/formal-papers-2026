module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. Schneider, Lukas Looser, Antoine
   Garin, Shuhan Liu, Daniel Kuhn, "Adversarial Training for Deep Hedging in Nonstationary
   Markets", arXiv:2610.07162 (v1), https://arxiv.org/abs/2610.07162v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_07162.Defs
public import Papers.arxiv_2610_07162.DualGeometry
public import Papers.arxiv_2610_07162.EmpiricalConcentration

/-!
# Drift-Aware Wasserstein Coverage, Calibrated Radius, and Weight Optimization

This module formalizes the nonstationary drift-aware Wasserstein coverage theory, next-period
deep-hedging risk guarantees, and truncated-polynomial baseline weight calibration of
`arXiv:2610.07162v1` under standard Lean axioms:

1. **Cumulative drift index (`driftIndex`)**: nonnegativity, powered-sum identity
   $D_p(w)^p = \sum_{n=1}^N w_n (N - n + 1)^p$, sharp simplex bounds $1 \le D_p(w) \le N$, and
   continuity.
2. **Multi-step $W_\infty$ drift coupling**: inductive $W_\infty(P_n, P_{N+1}) \le (N - n + 1)
   \varrho$ bound and independent coupled trajectory pairs comparing $\mu_w$ with an i.i.d. proxy
   $\widetilde\mu_w$ drawn from $P_{N+1}$ up to $D_p(w)\varrho$.
3. **Drift-aware coverage & next-period risk**: full concentration and large-deviation tail bounds,
   $(1 - \beta)$-coverage at `calibratedRadius`, and simultaneous expected-loss dominance across all
   $\vartheta \in \Theta \times \mathbb{R}$ in `EReal` and `ℝ`.
4. **Weight calibration**: simplex compactness, maximizer attainment for `calibrationObjective`, and
   recency monotonicity and `IsWeightVec` validity of `truncatedPolyRaw` and `truncatedPolyWeights`.

## Main declarations

* `Papers.arxiv_2610_07162.driftIndex_nonneg`, `Papers.arxiv_2610_07162.one_le_driftIndex`,
  `Papers.arxiv_2610_07162.driftIndex_le_natCast`, `Papers.arxiv_2610_07162.driftIndex_rpow_p`
* `Papers.arxiv_2610_07162.wassersteinEDist_top_castSucc_last_le`,
  `Papers.arxiv_2610_07162.drift_aware_wasserstein_bound`
* `Papers.arxiv_2610_07162.wassersteinEDist_finiteProbMeasure_ne_top`,
  `Papers.arxiv_2610_07162.measureReal_wassersteinEDist_ge_le_of_drift`,
  `Papers.arxiv_2610_07162.measureReal_wassersteinEDist_ge_le_tail_of_drift`,
  `Papers.arxiv_2610_07162.dlb_coverage`
* `Papers.arxiv_2610_07162.calibrated_coverage_and_risk`,
  `Papers.arxiv_2610_07162.drift_aware_next_period_risk`,
  `Papers.arxiv_2610_07162.drift_aware_next_period_risk_real`
* `Papers.arxiv_2610_07162.calibrationObjective`,
  `Papers.arxiv_2610_07162.exists_maximizer_calibrationObjective`,
  `Papers.arxiv_2610_07162.truncatedPolyRaw`, `Papers.arxiv_2610_07162.truncatedPolyWeights`,
  `Papers.arxiv_2610_07162.truncatedPolyRaw_mono`,
  `Papers.arxiv_2610_07162.isWeightVec_truncatedPolyWeights`

## Source correspondence & errata
* `arxiv-main-v1.tex` (`arXiv:2610.07162v1`):
  `\label{eq:Neff_app}`, `\label{rem:truncation-weights}`. Errata: None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2610_07162

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Cumulative Drift Index API -/

section DriftIndex

/-- Nonnegativity `0 ≤ driftIndex p w` on the probability simplex `IsWeightVec w`. -/
theorem driftIndex_nonneg {N : ℕ} (p : ℝ) {w : Fin N → ℝ} (hw : IsWeightVec w) :
    0 ≤ driftIndex p w := by
  rw [driftIndex_def]; exact Real.rpow_nonneg (Finset.sum_nonneg fun n _ ↦
    mul_nonneg (hw.nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg _) p)) (1 / p)

/-- Powered identity `driftIndex p w ^ p = ∑ n, w n * (N - n.val)^p` for `0 < p`. -/
theorem driftIndex_rpow_p {N : ℕ} {p : ℝ} (hp : 0 < p) {w : Fin N → ℝ} (hw : IsWeightVec w) :
    driftIndex p w ^ p = ∑ n : Fin N, w n * ((N - n.val : ℕ) : ℝ) ^ p := by
  have hsum : 0 ≤ ∑ n : Fin N, w n * ((N - n.val : ℕ) : ℝ) ^ p :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (hw.nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg _) p)
  rw [driftIndex_def, ← Real.rpow_mul hsum, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Lower bound `1 ≤ driftIndex p w` for `0 < p` and any simplex weight vector `w : Fin N → ℝ`. -/
theorem one_le_driftIndex {N : ℕ} {p : ℝ} (hp : 0 < p) {w : Fin N → ℝ} (hw : IsWeightVec w) :
    1 ≤ driftIndex p w := by
  have hsum : 1 ≤ ∑ n : Fin N, w n * ((N - n.val : ℕ) : ℝ) ^ p := by
    rw [← hw.sum_eq_one]; refine Finset.sum_le_sum fun n _ ↦ ?_
    exact (mul_one (w n)).symm.trans_le (mul_le_mul_of_nonneg_left (Real.one_le_rpow
      (by exact_mod_cast Nat.succ_le_of_lt (Nat.sub_pos_of_lt n.isLt)) hp.le) (hw.nonneg n))
  rw [driftIndex_def]; exact Real.one_le_rpow hsum (by positivity)

/-- Upper bound `driftIndex p w ≤ N` for `0 < p` and any simplex weight vector `w : Fin N → ℝ`. -/
theorem driftIndex_le_natCast {N : ℕ} {p : ℝ} (hp : 0 < p) {w : Fin N → ℝ} (hw : IsWeightVec w) :
    driftIndex p w ≤ N := by
  have hsum_nn : 0 ≤ ∑ n : Fin N, w n * ((N - n.val : ℕ) : ℝ) ^ p :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (hw.nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg _) p)
  have hsum_le : ∑ n : Fin N, w n * ((N - n.val : ℕ) : ℝ) ^ p ≤ (N : ℝ) ^ p :=
    (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.sub_le N n.val)) hp.le) (hw.nonneg n)).trans_eq
      (by rw [← Finset.sum_mul, hw.sum_eq_one, one_mul])
  rw [driftIndex_def]; exact (Real.rpow_le_rpow hsum_nn hsum_le (by positivity)).trans_eq
    (by rw [← Real.rpow_mul (Nat.cast_nonneg N), mul_one_div_cancel hp.ne', Real.rpow_one])

/-- Concentrating all weight on the most recent trajectory achieves `driftIndex = 1`. -/
@[simp] theorem driftIndex_single_last (m : ℕ) (p : ℝ) :
    driftIndex p (Pi.single (Fin.last m) (1 : ℝ)) = 1 := by
  rw [driftIndex_def, Fintype.sum_eq_single (Fin.last m)
    (fun n hn ↦ by simp [Pi.single_eq_of_ne hn])]; simp

/-- Continuity of `w ↦ driftIndex p w` on `Fin N → ℝ` when `0 < p`. -/
theorem continuous_driftIndex (N : ℕ) {p : ℝ} (hp : 0 < p) :
    Continuous (driftIndex p : (Fin N → ℝ) → ℝ) := by
  rw [funext (driftIndex_def p)]; exact (continuous_finsetSum _ fun n _ ↦
    (continuous_apply n).mul continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)

end DriftIndex

/-! ### 2. Multi-Step $W_\infty$ Drift Coupling and Drift-Aware Wasserstein Bound -/

section DriftWassersteinBound

variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p ϱ : ℝ}

private lemma wassersteinEDist_top_le_of_step (hϱ : 0 ≤ ϱ)
    (P : Fin (N + 1) → Measure (WeightedTrajectory κ lam p)) [∀ n, IsProbabilityMeasure (P n)]
    (hstep : ∀ n : Fin N,
      TauCeti.wassersteinEDist ∞ (P n.castSucc) (P n.succ) ≤ ENNReal.ofReal ϱ) :
    ∀ (a k : ℕ) (hk : a + k ≤ N),
      TauCeti.wassersteinEDist ∞ (P ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a k).trans hk)⟩)
        (P ⟨a + k, Nat.lt_succ_of_le hk⟩) ≤ ENNReal.ofReal ((k : ℝ) * ϱ)
  | a, 0, hk => by
      have hidx : (⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a 0).trans hk)⟩ : Fin (N + 1)) =
          ⟨a + 0, Nat.lt_succ_of_le hk⟩ := Fin.ext (Nat.add_zero a).symm
      rw [hidx, TauCeti.wassersteinEDist_self]; exact zero_le
  | a, k + 1, hk => by
      let idx_a : Fin (N + 1) := ⟨a, Nat.lt_succ_of_le ((Nat.le_add_right a (k + 1)).trans hk)⟩
      let m : Fin N := ⟨a + k, by omega⟩
      rw [show (⟨a + (k + 1), Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = m.succ from
        Fin.ext (Nat.add_assoc a k 1).symm]
      refine (TauCeti.wassersteinEDist_triangle measurable_edist le_top
        (P idx_a) (P m.castSucc) (P m.succ)).trans ?_
      exact (add_le_add (wassersteinEDist_top_le_of_step hϱ P hstep a k (by omega))
        (hstep m)).trans_eq (by rw [← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg k) hϱ) hϱ,
          Nat.cast_add, Nat.cast_one, add_one_mul])

/-- Multi-step $W_\infty$ drift bound: if consecutive laws satisfy $W_\infty(P_n, P_{n+1}) \le
\varrho$, then $W_\infty(P_n, P_{N+1}) \le (N - n.val)\varrho$ for every $n \in \mathrm{Fin}\,N$. -/
theorem wassersteinEDist_top_castSucc_last_le (hϱ : 0 ≤ ϱ)
    (P : Fin (N + 1) → Measure (WeightedTrajectory κ lam p)) [∀ n, IsProbabilityMeasure (P n)]
    (hstep : ∀ n : Fin N,
      TauCeti.wassersteinEDist ∞ (P n.castSucc) (P n.succ) ≤ ENNReal.ofReal ϱ) (n : Fin N) :
    TauCeti.wassersteinEDist ∞ (P n.castSucc) (P (Fin.last N)) ≤
      ENNReal.ofReal (((N - n.val : ℕ) : ℝ) * ϱ) := by
  have hk : n.val + (N - n.val) ≤ N := (Nat.add_sub_of_le n.isLt.le).le
  exact (Fin.ext (Nat.add_sub_of_le n.isLt.le) :
    (⟨n.val + (N - n.val), Nat.lt_succ_of_le hk⟩ : Fin (N + 1)) = Fin.last N) ▸
      wassersteinEDist_top_le_of_step hϱ P hstep n.val (N - n.val) hk

private lemma wassersteinEDist_drift_triangle_of_dist_le (hp : 1 < p) (hϱ : 0 ≤ ϱ)
    {w : Fin N → ℝ} (hw : IsWeightVec w) (Q : Measure (WeightedTrajectory κ lam p))
    {x y : Fin N → WeightedTrajectory κ lam p}
    (hdist : ∀ n : Fin N, dist (x n) (y n) ≤ ((N - n.val : ℕ) : ℝ) * ϱ) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure x w) Q ≤
        TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure y w) Q +
          ENNReal.ofReal (driftIndex p w * ϱ) ∧
      (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure x w) Q).toReal ≤
        (TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure y w) Q).toReal +
          driftIndex p w * ϱ := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  let μx := finiteProbMeasure x w; let μy := finiteProbMeasure y w
  have : IsProbabilityMeasure μx := isProbabilityMeasure_finiteProbMeasure x hw
  have : IsProbabilityMeasure μy := isProbabilityMeasure_finiteProbMeasure y hw
  have hshift_nn : 0 ≤ driftIndex p w * ϱ := mul_nonneg (driftIndex_nonneg p hw) hϱ
  have hxy_rpow : (TauCeti.wassersteinEDist (ENNReal.ofReal p) μx μy).toReal ^ p ≤
      (driftIndex p w * ϱ) ^ p := (weighted_coupling_bound hp hw x y).trans <|
    calc ∑ n : Fin N, w n * dist (x n) (y n) ^ p
        ≤ ∑ n : Fin N, w n * (((N - n.val : ℕ) : ℝ) * ϱ) ^ p :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg (hdist n) hp_pos.le) (hw.nonneg n)
      _ = (∑ n : Fin N, w n * ((N - n.val : ℕ) : ℝ) ^ p) * ϱ ^ p := by
          simp_rw [Real.mul_rpow (Nat.cast_nonneg _) hϱ, ← mul_assoc, ← Finset.sum_mul]
      _ = (driftIndex p w * ϱ) ^ p := by
          rw [← driftIndex_rpow_p hp_pos hw, ← Real.mul_rpow (driftIndex_nonneg p hw) hϱ]
  have hxy_toReal : (TauCeti.wassersteinEDist (ENNReal.ofReal p) μx μy).toReal ≤
      driftIndex p w * ϱ := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg p) hxy_rpow
      (one_div_nonneg.mpr hp_pos.le)
    rwa [← Real.rpow_mul ENNReal.toReal_nonneg, ← Real.rpow_mul hshift_nn,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at h1
  have hxy_nt : TauCeti.wassersteinEDist (ENNReal.ofReal p) μx μy ≠ ⊤ := by
    have hmix := TauCeti.wassersteinEDist_finset_sum_smul_rpow_le measurable_edist hp0
      ENNReal.ofReal_ne_top Finset.univ (a := fun n : Fin N ↦ ENNReal.ofReal (w n))
      (fun _ _ ↦ ENNReal.ofReal_ne_top) (fun n ↦ Measure.dirac (x n)) (fun n ↦ Measure.dirac (y n))
    rw [← finiteProbMeasure_def, ← finiteProbMeasure_def, ENNReal.toReal_ofReal hp_pos.le] at hmix
    have hsum_nt : (∑ n : Fin N, ENNReal.ofReal (w n) * TauCeti.wassersteinEDist
        (ENNReal.ofReal p) (Measure.dirac (x n)) (Measure.dirac (y n)) ^ p) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun n _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
        rw [TauCeti.wassersteinEDist_dirac_dirac hp0, edist_dist]
        exact ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)
    exact fun htop ↦ hsum_nt (top_le_iff.mp
      ((ENNReal.top_rpow_of_pos hp_pos).symm.trans_le (htop ▸ hmix)))
  have hxy_enn : TauCeti.wassersteinEDist (ENNReal.ofReal p) μx μy ≤
      ENNReal.ofReal (driftIndex p w * ϱ) :=
    (ENNReal.ofReal_toReal hxy_nt) ▸ ENNReal.ofReal_le_ofReal hxy_toReal
  have htri : TauCeti.wassersteinEDist (ENNReal.ofReal p) μx Q ≤
      TauCeti.wassersteinEDist (ENNReal.ofReal p) μy Q + ENNReal.ofReal (driftIndex p w * ϱ) := by
    refine (TauCeti.wassersteinEDist_triangle measurable_edist
      (ENNReal.one_le_ofReal.mpr hp.le) μx μy Q).trans ?_
    rw [add_comm]; exact add_le_add le_rfl hxy_enn
  refine ⟨htri, ?_⟩
  by_cases hQ_nt : TauCeti.wassersteinEDist (ENNReal.ofReal p) μy Q = ⊤
  · have hxQ_top : TauCeti.wassersteinEDist (ENNReal.ofReal p) μx Q = ⊤ := by
      by_contra hxQ_nt
      have hrev := TauCeti.wassersteinEDist_triangle measurable_edist
        (ENNReal.one_le_ofReal.mpr hp.le) μy μx Q
      rw [TauCeti.wassersteinEDist_comm measurable_edist _ μy μx] at hrev
      exact ENNReal.add_ne_top.mpr ⟨hxy_nt, hxQ_nt⟩ (top_le_iff.mp (hQ_nt ▸ hrev))
    rw [hxQ_top, hQ_nt, ENNReal.toReal_top, zero_add]; exact hshift_nn
  · exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hQ_nt, ENNReal.ofReal_ne_top⟩)
      htri).trans_eq (by rw [ENNReal.toReal_add hQ_nt ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hshift_nn])

/-- **Drift-aware Wasserstein bound**: under `NonstationarySamplingDrift P₀ Ξ P X ϱ`, for
$p \in (1, \infty)$ and $w \in \Delta_N$, there exist coupled trajectory pairs
$(X_n^{\mathrm{c}}, \widetilde X_n)$ independent across $n$ with $X_n^{\mathrm{c}} \sim P_n$ and
i.i.d. $\widetilde X_n \sim P_{N+1}$ such that $W_p(\mu_w, P_{N+1}) \le W_p(\widetilde\mu_w,
P_{N+1}) + D_p(w)\varrho$ almost surely (in both `ℝ≥0∞` and `ℝ`). -/
theorem drift_aware_wasserstein_bound (hp : 1 < p) {Ω : Type*} [MeasurableSpace Ω]
    (P₀ : Measure Ω) [IsProbabilityMeasure P₀] {Ξ : Set (WeightedTrajectory κ lam p)}
    {P : Fin (N + 1) → Measure (WeightedTrajectory κ lam p)}
    {X : Fin N → Ω → WeightedTrajectory κ lam p}
    (hdrift : NonstationarySamplingDrift P₀ Ξ P X ϱ) {w : Fin N → ℝ} (hw : IsWeightVec w) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (X_coupled X_tilde : Fin N → Ω' → WeightedTrajectory κ lam p),
      (∀ n, Measurable (X_coupled n)) ∧ (∀ n, Measurable (X_tilde n)) ∧
      ProbabilityTheory.iIndepFun (fun n ω' ↦ (X_coupled n ω', X_tilde n ω')) P' ∧
      (∀ n, Measure.map (X_coupled n) P' = P n.castSucc) ∧
      ProbabilityTheory.iIndepFun X_coupled P' ∧
      (∀ n, Measure.map (X_tilde n) P' = P (Fin.last N)) ∧
      ProbabilityTheory.iIndepFun X_tilde P' ∧
      (∀ᵐ ω' ∂P',
        TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (finiteProbMeasure (fun n ↦ X_coupled n ω') w) (P (Fin.last N)) ≤
          TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (finiteProbMeasure (fun n ↦ X_tilde n ω') w) (P (Fin.last N)) +
            ENNReal.ofReal (driftIndex p w * ϱ) ∧
        (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (finiteProbMeasure (fun n ↦ X_coupled n ω') w) (P (Fin.last N))).toReal ≤
          (TauCeti.wassersteinEDist (ENNReal.ofReal p)
            (finiteProbMeasure (fun n ↦ X_tilde n ω') w) (P (Fin.last N))).toReal +
            driftIndex p w * ϱ) := by
  let E := WeightedTrajectory κ lam p; have hϱ : 0 ≤ ϱ := hdrift.drift_nonneg
  have hP_prob : ∀ n : Fin (N + 1), IsProbabilityMeasure (P n) := fun n ↦ (hdrift.laws_probOn n).1
  have hcoup_ex : ∀ n : Fin N, ∃ π : Measure (E × E),
      TauCeti.IsCoupling π (P n.castSucc) (P (Fin.last N)) ∧
        ∀ᵐ z ∂π, dist z.1 z.2 ≤ ((N - n.val : ℕ) : ℝ) * ϱ := fun n ↦
    (wassersteinEDist_top_le_iff_exists_isCoupling_ae_dist_le (P n.castSucc) (P (Fin.last N))
      (mul_nonneg (Nat.cast_nonneg _) hϱ)).mp
      (wassersteinEDist_top_castSucc_last_le hϱ P hdrift.step_drift n)
  let γ : Fin N → Measure (E × E) := fun n ↦ (hcoup_ex n).choose
  have hγ : ∀ n : Fin N, TauCeti.IsCoupling (γ n) (P n.castSucc) (P (Fin.last N)) ∧
      ∀ᵐ z ∂(γ n), dist z.1 z.2 ≤ ((N - n.val : ℕ) : ℝ) * ϱ := fun n ↦ (hcoup_ex n).choose_spec
  have hγ_prob : ∀ n : Fin N, IsProbabilityMeasure (γ n) := fun n ↦ (hγ n).1.isProbabilityMeasure
  let Ω' := Fin N → E × E; let P' : Measure Ω' := Measure.pi γ
  let X_coupled : Fin N → Ω' → E := fun n ω' ↦ (ω' n).1
  let X_tilde : Fin N → Ω' → E := fun n ω' ↦ (ω' n).2
  have hm_c : ∀ n, Measurable (X_coupled n) := fun n ↦ measurable_fst.comp (measurable_pi_apply n)
  have hm_t : ∀ n, Measurable (X_tilde n) := fun n ↦ measurable_snd.comp (measurable_pi_apply n)
  have hind_pair : ProbabilityTheory.iIndepFun (fun n (ω' : Ω') ↦ (X_coupled n ω', X_tilde n ω'))
      P' := ProbabilityTheory.iIndepFun_pi (μ := γ) fun _ ↦ aemeasurable_id
  have hlaw_c : ∀ n : Fin N, Measure.map (X_coupled n) P' = P n.castSucc := fun n ↦ by
    rw [show X_coupled n = Prod.fst ∘ (fun ω' : Ω' ↦ ω' n) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply n),
      (measurePreserving_eval γ n).map_eq]; exact (hγ n).1.fst_eq
  have hlaw_t : ∀ n : Fin N, Measure.map (X_tilde n) P' = P (Fin.last N) := fun n ↦ by
    rw [show X_tilde n = Prod.snd ∘ (fun ω' : Ω' ↦ ω' n) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply n),
      (measurePreserving_eval γ n).map_eq]; exact (hγ n).1.snd_eq
  have hae_dist : ∀ᵐ ω' ∂P', ∀ n : Fin N,
      dist (X_coupled n ω') (X_tilde n ω') ≤ ((N - n.val : ℕ) : ℝ) * ϱ :=
    eventually_all.mpr fun n ↦ (measurePreserving_eval γ n).quasiMeasurePreserving.ae (hγ n).2
  refine ⟨Ω', inferInstance, P', inferInstance, X_coupled, X_tilde, hm_c, hm_t, hind_pair,
    hlaw_c, hind_pair.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst),
    hlaw_t, hind_pair.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd), ?_⟩
  filter_upwards [hae_dist] with ω' hω'
  exact wassersteinEDist_drift_triangle_of_dist_le hp hϱ hw (P (Fin.last N)) hω'

end DriftWassersteinBound

/-! ### 3. Drift-Aware Finite-Sample Coverage Bounds -/

section DriftCoverage

section ExplicitAmbient

variable {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ} {p ϱ : ℝ}

/-- For any bounded set `Ξ`, any `Q` supported on `Ξ` (`IsProbOn Ξ Q`), and any `w` with
`IsWeightVec w`, $W_p(\mu_w(x), Q) < \infty$ holds deterministically for every sample tuple `x`. -/
theorem wassersteinEDist_finiteProbMeasure_ne_top {Ξ : Set (WeightedTrajectory κ lam p)}
    (hΞ : Bornology.IsBounded Ξ) {Q : Measure (WeightedTrajectory κ lam p)} (hQ : IsProbOn Ξ Q)
    {w : Fin N → ℝ} (hw : IsWeightVec w) (x : Fin N → WeightedTrajectory κ lam p) :
    TauCeti.wassersteinEDist (ENNReal.ofReal p) (finiteProbMeasure x w) Q ≠ ⊤ := by
  have hQ_S : IsProbOn (Ξ ∪ Set.range x) Q :=
    ⟨hQ.1, measure_mono_null (compl_subset_compl.mpr subset_union_left) hQ.2⟩
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (wassersteinEDist_finiteProbMeasure_le_diam
    (hΞ.union (Set.finite_range x).isBounded) hQ_S (ENNReal.ofReal p)
    (fun n ↦ subset_closure (Or.inr (Set.mem_range_self n))) hw)

/-- **Explicit-constant drift-aware Wasserstein concentration bound**: under `IsPathSpace Ξ` and
`NonstationarySamplingDrift P₀ Ξ P X ϱ`, for $p \in (1, \infty)$, $\kappa_t, \lambda_i > 0$,
$w \in \Delta_N$, and $\varepsilon \in \mathbb{R}$, $\mathbb{P}(W_p(\mu_w, P_{N+1}) \ge \varepsilon)
\le \exp(-c_1 N_{\mathrm{eff}}(w) (((\varepsilon - D_p(w)\varrho)_+^p -
c_2 N_{\mathrm{eff}}(w)^{-\nu})_+)^2)$. -/
theorem measureReal_wassersteinEDist_ge_le_of_drift (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : IsPathSpace Ξ)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {P : Fin (N + 1) → Measure (WeightedTrajectory κ lam p)}
    {X : Fin N → Ω → WeightedTrajectory κ lam p}
    (hdrift : NonstationarySamplingDrift P₀ Ξ P X ϱ) {w : Fin N → ℝ} (hw : IsWeightVec w)
    (ε : ℝ) : P₀.real {ω | ε ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (finiteProbMeasure (fun n ↦ X n ω) w) (P (Fin.last N))).toReal} ≤
      Real.exp (-effSampleConcConst p (Metric.diam Ξ) * effSampleSize w *
        max (max (ε - driftIndex p w * ϱ) 0 ^ p -
          effSampleExpConst (d * (T + 1)) p (Metric.diam Ξ) *
            effSampleSize w ^ (-empiricalRateExp (d * (T + 1)) p)) 0 ^ 2) := by
  have hP_last : IsProbOn Ξ (P (Fin.last N)) := hdrift.laws_probOn (Fin.last N)
  have : IsProbabilityMeasure (P (Fin.last N)) := hP_last.1
  obtain ⟨Ω', _, P', _, X_c, X_t, hm_c, hm_t, -, hlaw_c, hind_c, hlaw_t, hind_t, hae⟩ :=
    drift_aware_wasserstein_bound hp P₀ hdrift hw
  let μ_pi : Measure (Fin N → WeightedTrajectory κ lam p) := Measure.pi fun n : Fin N ↦ P n.castSucc
  let M : Set (Fin N → WeightedTrajectory κ lam p) := {x | ε ≤ (TauCeti.wassersteinEDist
    (ENNReal.ofReal p) (finiteProbMeasure x w) (P (Fin.last N))).toReal}
  have hM_meas : MeasurableSet M := measurableSet_le measurable_const
    (measurable_wassersteinEDist_finiteProbMeasure hw (ENNReal.ofReal p)
      (P (Fin.last N))).ennreal_toReal
  have hmap_X : P₀.map (fun ω n ↦ X n ω) = μ_pi := by
    rw [hdrift.indep_sample.map_fun_eq_pi_map (fun n ↦ (hdrift.measurable_sample n).aemeasurable)]
    simp_rw [hdrift.sample_law]; rfl
  have hmap_Xc : P'.map (fun ω' n ↦ X_c n ω') = μ_pi := by
    rw [hind_c.map_fun_eq_pi_map (fun n ↦ (hm_c n).aemeasurable)]; simp_rw [hlaw_c]; rfl
  have hprob_eq : P₀.real ((fun ω n ↦ X n ω) ⁻¹' M) = P'.real ((fun ω' n ↦ X_c n ω') ⁻¹' M) := by
    rw [Measure.real, Measure.real,
      ← Measure.map_apply (measurable_pi_iff.mpr hdrift.measurable_sample) hM_meas, hmap_X,
      ← hmap_Xc, Measure.map_apply (measurable_pi_iff.mpr hm_c) hM_meas]
  have hae_sub : ((fun ω' n ↦ X_c n ω') ⁻¹' M : Set Ω') ≤ᵐ[P']
      {ω' | max (ε - driftIndex p w * ϱ) 0 ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (finiteProbMeasure (fun n ↦ X_t n ω') w) (P (Fin.last N))).toReal} := by
    filter_upwards [hae] with ω' hω' hmem
    exact max_le (by linarith [hω'.2, show ε ≤ _ from hmem]) ENNReal.toReal_nonneg
  change P₀.real ((fun ω n ↦ X n ω) ⁻¹' M) ≤ _; rw [hprob_eq]
  exact (ENNReal.toReal_mono (measure_ne_top P' _) (measure_mono_ae hae_sub)).trans
    (measureReal_wassersteinEDist_ge_le_of_iIndepFun hp.le hκ hlam hΞ.bounded P' hP_last
      hm_t hind_t hlaw_t hw (le_max_right _ 0))

/-- **Explicit-constant simplified drift-aware large-deviation tail bound**: whenever
$\varepsilon \ge D_p(w)\varrho + 2 (c_2 N_{\mathrm{eff}}(w)^{-\nu})^{1/p}$,
$\mathbb{P}(W_p(\mu_w, P_{N+1}) \ge \varepsilon) \le
\exp(-(c_1 / 4) N_{\mathrm{eff}}(w) (\varepsilon - D_p(w)\varrho)_+^{2p})$. -/
theorem measureReal_wassersteinEDist_ge_le_tail_of_drift (hp : 1 < p) (hκ : ∀ t, 0 < κ t)
    (hlam : ∀ i, 0 < lam i) {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : IsPathSpace Ξ)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {P : Fin (N + 1) → Measure (WeightedTrajectory κ lam p)}
    {X : Fin N → Ω → WeightedTrajectory κ lam p}
    (hdrift : NonstationarySamplingDrift P₀ Ξ P X ϱ) {w : Fin N → ℝ} (hw : IsWeightVec w) {ε : ℝ}
    (hε : driftIndex p w * ϱ + 2 * (effSampleExpConst (d * (T + 1)) p (Metric.diam Ξ) *
      effSampleSize w ^ (-empiricalRateExp (d * (T + 1)) p)) ^ (1 / p) ≤ ε) :
    P₀.real {ω | ε ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
        (finiteProbMeasure (fun n ↦ X n ω) w) (P (Fin.last N))).toReal} ≤
      Real.exp (-(effSampleConcConst p (Metric.diam Ξ) / 4) * effSampleSize w *
        max (ε - driftIndex p w * ϱ) 0 ^ (2 * p)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let B : ℝ := effSampleExpConst (d * (T + 1)) p (Metric.diam Ξ) *
    effSampleSize w ^ (-empiricalRateExp (d * (T + 1)) p)
  have hB_pos : 0 < B := mul_pos (effSampleExpConst_pos _ p _)
    (Real.rpow_pos_of_pos (effSampleSize_pos hw) _)
  let t : ℝ := max (ε - driftIndex p w * ϱ) 0
  have ht_ge : 2 * B ^ (1 / p) ≤ t :=
    (by linarith : 2 * B ^ (1 / p) ≤ ε - driftIndex p w * ϱ).trans (le_max_left _ 0)
  have ht_pos : 0 < t := (mul_pos two_pos (Real.rpow_pos_of_pos hB_pos _)).trans_le ht_ge
  refine (measureReal_wassersteinEDist_ge_le_of_drift hp hκ hlam hΞ P₀ hdrift hw ε).trans
    (Real.exp_le_exp.mpr ?_)
  have h2B : 2 * B ≤ t ^ p := by
    have h1 := Real.rpow_le_rpow (by positivity) ht_ge hp_pos.le
    rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_mul hB_pos.le,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one] at h1
    nlinarith [(Real.rpow_one (2 : ℝ)).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le one_le_two hp.le)]
  have hsq : (1 / 4) * t ^ (2 * p) ≤ max (t ^ p - B) 0 ^ 2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity)
      (le_trans (by linarith : (1 / 2) * t ^ p ≤ t ^ p - B) (le_max_left _ 0)) 2)
    rw [mul_pow, ← Real.rpow_natCast (t ^ p) 2, ← Real.rpow_mul ht_pos.le]; ring_nf
    linarith [Real.rpow_nonneg ht_pos.le (p * 2)]
  change _ * max (t ^ p - B) 0 ^ 2 ≤ _ * t ^ (2 * p)
  nlinarith [mul_nonneg (effSampleConcConst_pos p (Metric.diam Ξ)).le (effSampleSize_pos hw).le]

end ExplicitAmbient

/-- **Drift-aware coverage**: for $p \in (1, \infty)$, there exist constants $c_1, c_2 > 0$ and
$\nu \in (0, 1/2)$ depending only on $d(T+1)$, $p$, and $\mathrm{diam}_{\kappa,\lambda}(\Xi)$
yielding both the full finite-sample coverage bound for all $\varepsilon > 0$ and the simplified
tail bound whenever $\varepsilon \ge D_p(w)\varrho + 2 (c_2 N_{\mathrm{eff}}(w)^{-\nu})^{1/p}$. -/
theorem dlb_coverage.{u} (dim : ℕ) {p : ℝ} (hp : 1 < p) (diam : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ ν ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ {d T : ℕ}, d * (T + 1) = dim → ∀ {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ},
        (∀ t, 0 < κ t) → (∀ i, 0 < lam i) →
        ∀ {Ξ : Set (WeightedTrajectory κ lam p)}, IsPathSpace Ξ → Metric.diam Ξ = diam →
        ∀ {N : ℕ} {Ω : Type u} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
          {P : Fin (N + 1) → Measure (WeightedTrajectory κ lam p)}
          {X : Fin N → Ω → WeightedTrajectory κ lam p} {ϱ : ℝ},
          NonstationarySamplingDrift P₀ Ξ P X ϱ → ∀ {w : Fin N → ℝ}, IsWeightVec w →
          (∀ {ε : ℝ}, 0 < ε → P₀.real {ω | ε ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
              (finiteProbMeasure (fun n ↦ X n ω) w) (P (Fin.last N))).toReal} ≤
            Real.exp (-c₁ * effSampleSize w *
              max (max (ε - driftIndex p w * ϱ) 0 ^ p - c₂ * effSampleSize w ^ (-ν)) 0 ^ 2)) ∧
          (∀ {ε : ℝ}, driftIndex p w * ϱ + 2 * (c₂ * effSampleSize w ^ (-ν)) ^ (1 / p) ≤ ε →
            P₀.real {ω | ε ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
                (finiteProbMeasure (fun n ↦ X n ω) w) (P (Fin.last N))).toReal} ≤
              Real.exp (-(c₁ / 4) * effSampleSize w *
                max (ε - driftIndex p w * ϱ) 0 ^ (2 * p))) := by
  refine ⟨effSampleConcConst p diam, effSampleConcConst_pos p diam, effSampleExpConst dim p diam,
    effSampleExpConst_pos dim p diam, empiricalRateExp dim p,
    empiricalRateExp_mem_Ioo dim (zero_lt_one.trans hp), ?_⟩
  rintro d T rfl κ lam hκ hlam Ξ hΞ rfl N Ω _ P₀ _ P X ϱ hdrift w hw
  exact ⟨fun {_} _ ↦ measureReal_wassersteinEDist_ge_le_of_drift hp hκ hlam hΞ P₀ hdrift hw _,
    fun hε ↦ measureReal_wassersteinEDist_ge_le_tail_of_drift hp hκ hlam hΞ P₀ hdrift hw hε⟩

end DriftCoverage

/-! ### 4. Calibrated Radius and Next-Period Deep-Hedging Risk -/

section NextPeriodRisk

/-- Any probability law `η ∈ wassersteinBall p Ξ μ ε` has expectation bounded above by
`wassersteinRobustValue p Ξ μ L ε` in `EReal`. -/
theorem coe_integral_le_wassersteinRobustValue {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ}
    {p ε : ℝ} {Ξ : Set (WeightedTrajectory κ lam p)}
    {μ η : Measure (WeightedTrajectory κ lam p)} (hη : η ∈ wassersteinBall p Ξ μ ε)
    (L : WeightedTrajectory κ lam p → ℝ) :
    ((∫ x, L x ∂η : ℝ) : EReal) ≤ wassersteinRobustValue p Ξ μ L ε := by
  rw [wassersteinRobustValue_def]; exact le_biSup (fun ν ↦ ((∫ x, L x ∂ν : ℝ) : EReal)) hη

/-- Whenever `L` is bounded above on `Ξ`, any `η ∈ wassersteinBall p Ξ μ ε` has real expectation
bounded above by `wassersteinRobustValueReal p Ξ μ L ε`. -/
theorem integral_le_wassersteinRobustValueReal {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ}
    {p ε : ℝ} {Ξ : Set (WeightedTrajectory κ lam p)}
    {μ η : Measure (WeightedTrajectory κ lam p)} (hη : η ∈ wassersteinBall p Ξ μ ε)
    {L : WeightedTrajectory κ lam p → ℝ} (hL : BddAbove (L '' Ξ)) :
    ∫ x, L x ∂η ≤ wassersteinRobustValueReal p Ξ μ L ε := by
  obtain ⟨M, hM⟩ := hL
  have hbdd : BddAbove ((fun ν : Measure (WeightedTrajectory κ lam p) ↦ ∫ x, L x ∂ν) ''
      wassersteinBall p Ξ μ ε) := by
    refine ⟨max M 0, ?_⟩; rintro _ ⟨ν, hν, rfl⟩
    have hprob : IsProbOn Ξ ν := (mem_wassersteinBall_iff.mp hν).1
    have : IsProbabilityMeasure ν := hprob.1
    by_cases hint : Integrable L ν
    · exact (integral_mono_ae hint (integrable_const M)
        (hprob.ae_mem.mono fun x hx ↦ hM (Set.mem_image_of_mem L hx))).trans
        ((by simp : ∫ _, M ∂ν = M).le.trans (le_max_left M 0))
    · dsimp only; rw [integral_undef hint]; exact le_max_right M 0
  rw [wassersteinRobustValueReal_def]; exact le_csSup hbdd (Set.mem_image_of_mem _ hη)

/-- On any bounded trajectory set `Ξ`, a continuous loss `L` is bounded above on `Ξ` and Bochner
integrable under every `IsProbOn Ξ η`. -/
theorem bddAbove_and_integrable_of_continuous {d T : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ}
    {p : ℝ} {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : Bornology.IsBounded Ξ)
    {L : WeightedTrajectory κ lam p → ℝ} (hL : Continuous L) :
    BddAbove (L '' Ξ) ∧
      ∀ {η : Measure (WeightedTrajectory κ lam p)}, IsProbOn Ξ η → Integrable L η := by
  have hcomp : IsCompact (closure Ξ) := hΞ.isCompact_closure
  refine ⟨(hcomp.image hL).bddAbove.mono (Set.image_mono subset_closure), fun {η} hη ↦ ?_⟩
  have : IsProbabilityMeasure η := hη.1
  obtain ⟨C, hC⟩ := (hcomp.image (continuous_norm.comp hL)).bddAbove
  refine (integrable_const (max C 0)).mono' hL.aestronglyMeasurable ?_
  filter_upwards [ae_mem_closure_of_isProbOn hη] with x hx
  exact (hC (Set.mem_image_of_mem _ hx)).trans (le_max_left C 0)

/-- **Explicit-constant calibrated coverage and next-period risk**: for $w \in \Delta_N$ and
$\beta \in (0, 1)$, at `calibratedRadius` with `effSampleConcConst`, `effSampleExpConst`, and
`empiricalRateExp`, the coverage event $E_{\mathrm{cov}}$ has probability at least $1 - \beta$ and
simultaneously dominates next-period expected deep-hedging loss across all $\vartheta \in \Theta
\times \mathbb{R}$ in `EReal` and `ℝ`. -/
theorem calibrated_coverage_and_risk {d T N : ℕ} {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ}
    {p ϱ : ℝ} (hp : 1 < p) (hκ : ∀ t, 0 < κ t) (hlam : ∀ i, 0 < lam i)
    {Ξ : Set (WeightedTrajectory κ lam p)} (hΞ : IsPathSpace Ξ)
    {Ω : Type*} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
    {P : Fin (N + 1) → Measure (WeightedTrajectory κ lam p)}
    {X : Fin N → Ω → WeightedTrajectory κ lam p}
    (hdrift : NonstationarySamplingDrift P₀ Ξ P X ϱ)
    {w : Fin N → ℝ} (hw : IsWeightVec w) {β : ℝ} (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    let c₁ := effSampleConcConst p (Metric.diam Ξ)
    let c₂ := effSampleExpConst (d * (T + 1)) p (Metric.diam Ξ)
    let ν := empiricalRateExp (d * (T + 1)) p
    let ε_cal := calibratedRadius p c₁ c₂ ν ϱ w β
    let E_cov : Set Ω := {ω | P (Fin.last N) ∈
      wassersteinBall p Ξ (finiteProbMeasure (fun n ↦ X n ω) w) ε_cal}
    1 - β ≤ P₀.real E_cov ∧
      ∀ ω ∈ E_cov, ∀ {r k : ℕ} (hr : r ≤ d) (p₀ : ℝ) (δ : HedgingArchitecture r d T k)
        (Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ) (ℓ : ℝ → ℝ) (ϑ : (Fin T → Fin k → ℝ) × ℝ),
        (((∫ x, dhLoss hr p₀ δ Φ ℓ ϑ x.toRaw ∂(P (Fin.last N)) : ℝ) : EReal) ≤
          wassersteinRobustValue p Ξ (finiteProbMeasure (fun n ↦ X n ω) w)
            (fun x ↦ dhLoss hr p₀ δ Φ ℓ ϑ x.toRaw) ε_cal) ∧
        (BddAbove ((fun x : WeightedTrajectory κ lam p ↦ dhLoss hr p₀ δ Φ ℓ ϑ x.toRaw) '' Ξ) →
          ∫ x, dhLoss hr p₀ δ Φ ℓ ϑ x.toRaw ∂(P (Fin.last N)) ≤
            wassersteinRobustValueReal p Ξ (finiteProbMeasure (fun n ↦ X n ω) w)
              (fun x ↦ dhLoss hr p₀ δ Φ ℓ ϑ x.toRaw) ε_cal) := by
  intro c₁ c₂ ν ε_cal E_cov
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hc₁ : 0 < c₁ := effSampleConcConst_pos p (Metric.diam Ξ)
  have hc₂ : 0 < c₂ := effSampleExpConst_pos (d * (T + 1)) p (Metric.diam Ξ)
  have hNeff : 0 < effSampleSize w := effSampleSize_pos hw
  have hP_last : IsProbOn Ξ (P (Fin.last N)) := hdrift.laws_probOn (Fin.last N)
  have : IsProbabilityMeasure (P (Fin.last N)) := hP_last.1
  have hlog : 0 < Real.log (1 / β) := Real.log_pos (one_lt_one_div hβ.1 hβ.2)
  let s : ℝ := Real.sqrt (Real.log (1 / β) / (c₁ * effSampleSize w))
  let A : ℝ := c₂ * effSampleSize w ^ (-ν) + s
  have hA_pos : 0 < A := add_pos (mul_pos hc₂ (Real.rpow_pos_of_pos hNeff (-ν)))
    (Real.sqrt_pos.mpr (div_pos hlog (mul_pos hc₁ hNeff)))
  let Bad : Set Ω := {ω | ε_cal ≤ (TauCeti.wassersteinEDist (ENNReal.ofReal p)
    (finiteProbMeasure (fun n ↦ X n ω) w) (P (Fin.last N))).toReal}
  have htail : P₀.real Bad ≤ β := by
    refine (measureReal_wassersteinEDist_ge_le_of_drift hp hκ hlam hΞ P₀ hdrift hw ε_cal).trans_eq
      ?_
    have hsub : ε_cal - driftIndex p w * ϱ = A ^ (1 / p) := by
      dsimp only [ε_cal, A, s]; rw [calibratedRadius_def]; ring
    have hmax1 : max (ε_cal - driftIndex p w * ϱ) 0 ^ p = A := by
      rw [hsub, max_eq_left (Real.rpow_pos_of_pos hA_pos _).le, ← Real.rpow_mul hA_pos.le,
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hmax2 : max (max (ε_cal - driftIndex p w * ϱ) 0 ^ p - c₂ * effSampleSize w ^ (-ν)) 0 ^ 2 =
        Real.log (1 / β) / (c₁ * effSampleSize w) := by
      rw [hmax1, show A - c₂ * effSampleSize w ^ (-ν) = s by dsimp only [A]; ring,
        max_eq_left (Real.sqrt_nonneg _)]
      exact Real.sq_sqrt (div_pos hlog (mul_pos hc₁ hNeff)).le
    change Real.exp (-c₁ * effSampleSize w * _) = β
    rw [hmax2, show -c₁ * effSampleSize w * (Real.log (1 / β) / (c₁ * effSampleSize w)) =
        -Real.log (1 / β) by field_simp [(mul_pos hc₁ hNeff).ne'],
      one_div, Real.log_inv, neg_neg, Real.exp_log hβ.1]
  have hBad_meas : MeasurableSet Bad := measurableSet_le measurable_const
    (((measurable_wassersteinEDist_finiteProbMeasure hw (ENNReal.ofReal p)
      (P (Fin.last N))).comp (measurable_pi_iff.mpr hdrift.measurable_sample)).ennreal_toReal)
  have hsub_cov : Badᶜ ⊆ E_cov := fun ω hω ↦ by
    have hnt := wassersteinEDist_finiteProbMeasure_ne_top hΞ.bounded hP_last hw (fun n ↦ X n ω)
    change P (Fin.last N) ∈ wassersteinBall p Ξ (finiteProbMeasure (fun n ↦ X n ω) w) ε_cal
    rw [mem_wassersteinBall_iff, TauCeti.wassersteinEDist_comm measurable_edist]
    exact ⟨hP_last, (ENNReal.ofReal_toReal hnt) ▸ ENNReal.ofReal_le_ofReal (lt_of_not_ge hω).le⟩
  have hBad_compl : P₀.real Badᶜ = 1 - P₀.real Bad := by
    rw [Measure.real, Measure.real, measure_compl hBad_meas (measure_ne_top P₀ Bad),
      ENNReal.toReal_sub_of_le (measure_mono (subset_univ Bad)) (measure_ne_top P₀ univ),
      measure_univ, ENNReal.toReal_one]
  exact ⟨(by linarith : 1 - β ≤ 1 - P₀.real Bad).trans
    (hBad_compl.symm.trans_le (measureReal_mono hsub_cov)), fun _ hω _ _ _ _ _ _ _ _ ↦
    ⟨coe_integral_le_wassersteinRobustValue hω _,
      fun hbdd ↦ integral_le_wassersteinRobustValueReal hω hbdd⟩⟩

/-- **Drift-aware coverage and next-period risk (`EReal` formulation)**: for $p \in (1, \infty)$,
there exist $c_1, c_2 > 0$ and $\nu \in (0, 1/2)$ depending only on $d(T+1)$, $p$, and
$\mathrm{diam}_{\kappa,\lambda}(\Xi)$ such that for all $w \in \Delta_N$ and $\beta \in (0, 1)$,
$P_{N+1} \in \mathcal{B}_{\varepsilon_\varrho(w, \beta)}(\mu_w)$ holds with probability at least
$1 - \beta$ and simultaneously implies $\mathbb{E}_{P_{N+1}}[\ell_{\mathrm{DH}}(\vartheta; X)] \le
V_\vartheta(\varepsilon_\varrho(w, \beta))$ for all $\vartheta \in \Theta \times \mathbb{R}$. -/
theorem drift_aware_next_period_risk.{u} (dim : ℕ) {p : ℝ} (hp : 1 < p) (diam : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ ν ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ {d T : ℕ}, d * (T + 1) = dim → ∀ {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ},
        (∀ t, 0 < κ t) → (∀ i, 0 < lam i) →
        ∀ {Ξ : Set (WeightedTrajectory κ lam p)}, IsPathSpace Ξ → Metric.diam Ξ = diam →
        ∀ {N : ℕ} {Ω : Type u} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
          {P : Fin (N + 1) → Measure (WeightedTrajectory κ lam p)}
          {X : Fin N → Ω → WeightedTrajectory κ lam p} {ϱ : ℝ},
          NonstationarySamplingDrift P₀ Ξ P X ϱ → ∀ {w : Fin N → ℝ}, IsWeightVec w →
        ∀ {β : ℝ}, β ∈ Set.Ioo (0 : ℝ) 1 →
          let ε_cal := calibratedRadius p c₁ c₂ ν ϱ w β
          let E_cov : Set Ω := {ω | P (Fin.last N) ∈
            wassersteinBall p Ξ (finiteProbMeasure (fun n ↦ X n ω) w) ε_cal}
          1 - β ≤ P₀.real E_cov ∧ ∀ ω ∈ E_cov, ∀ {r k : ℕ} (hr : r ≤ d) (p₀ : ℝ)
            (δ : HedgingArchitecture r d T k) (Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ) (ℓ : ℝ → ℝ)
            (ϑ : (Fin T → Fin k → ℝ) × ℝ),
            ((∫ x, dhLoss hr p₀ δ Φ ℓ ϑ x.toRaw ∂(P (Fin.last N)) : ℝ) : EReal) ≤
              wassersteinRobustValue p Ξ (finiteProbMeasure (fun n ↦ X n ω) w)
                (fun x ↦ dhLoss hr p₀ δ Φ ℓ ϑ x.toRaw) ε_cal := by
  refine ⟨effSampleConcConst p diam, effSampleConcConst_pos p diam, effSampleExpConst dim p diam,
    effSampleExpConst_pos dim p diam, empiricalRateExp dim p,
    empiricalRateExp_mem_Ioo dim (zero_lt_one.trans hp), ?_⟩
  rintro d T rfl κ lam hκ hlam Ξ hΞ rfl N Ω _ P₀ _ P X ϱ hdrift w hw β hβ
  obtain ⟨hcov, hdom⟩ := calibrated_coverage_and_risk hp hκ hlam hΞ P₀ hdrift hw hβ
  exact ⟨hcov, fun ω hω r k hr p₀ δ Φ ℓ ϑ ↦ (hdom ω hω hr p₀ δ Φ ℓ ϑ).1⟩

/-- **Drift-aware coverage and next-period risk (real-valued formulation)**: on the same
$(1 - \beta)$-coverage event $E_{\mathrm{cov}}$, every deep-hedging loss bounded above on $\Xi$
satisfies $\mathbb{E}_{P_{N+1}}[\ell_{\mathrm{DH}}(\vartheta; X)] \le
\mathrm{wassersteinRobustValueReal}\,p\,\Xi\,\mu_w\,\ell_{\mathrm{DH}}\,\varepsilon_\varrho(w,
\beta)$. -/
theorem drift_aware_next_period_risk_real.{u} (dim : ℕ) {p : ℝ} (hp : 1 < p) (diam : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ ν ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ {d T : ℕ}, d * (T + 1) = dim → ∀ {κ : Fin (T + 1) → ℝ} {lam : Fin d → ℝ},
        (∀ t, 0 < κ t) → (∀ i, 0 < lam i) →
        ∀ {Ξ : Set (WeightedTrajectory κ lam p)}, IsPathSpace Ξ → Metric.diam Ξ = diam →
        ∀ {N : ℕ} {Ω : Type u} [MeasurableSpace Ω] (P₀ : Measure Ω) [IsProbabilityMeasure P₀]
          {P : Fin (N + 1) → Measure (WeightedTrajectory κ lam p)}
          {X : Fin N → Ω → WeightedTrajectory κ lam p} {ϱ : ℝ},
          NonstationarySamplingDrift P₀ Ξ P X ϱ → ∀ {w : Fin N → ℝ}, IsWeightVec w →
        ∀ {β : ℝ}, β ∈ Set.Ioo (0 : ℝ) 1 →
          let ε_cal := calibratedRadius p c₁ c₂ ν ϱ w β
          let E_cov : Set Ω := {ω | P (Fin.last N) ∈
            wassersteinBall p Ξ (finiteProbMeasure (fun n ↦ X n ω) w) ε_cal}
          1 - β ≤ P₀.real E_cov ∧ ∀ ω ∈ E_cov, ∀ {r k : ℕ} (hr : r ≤ d) (p₀ : ℝ)
            (δ : HedgingArchitecture r d T k) (Φ : (Fin d → Fin (T + 1) → ℝ) → ℝ) (ℓ : ℝ → ℝ)
            (ϑ : (Fin T → Fin k → ℝ) × ℝ),
            BddAbove ((fun x : WeightedTrajectory κ lam p ↦ dhLoss hr p₀ δ Φ ℓ ϑ x.toRaw) '' Ξ) →
            ∫ x, dhLoss hr p₀ δ Φ ℓ ϑ x.toRaw ∂(P (Fin.last N)) ≤
              wassersteinRobustValueReal p Ξ (finiteProbMeasure (fun n ↦ X n ω) w)
                (fun x ↦ dhLoss hr p₀ δ Φ ℓ ϑ x.toRaw) ε_cal := by
  refine ⟨effSampleConcConst p diam, effSampleConcConst_pos p diam, effSampleExpConst dim p diam,
    effSampleExpConst_pos dim p diam, empiricalRateExp dim p,
    empiricalRateExp_mem_Ioo dim (zero_lt_one.trans hp), ?_⟩
  rintro d T rfl κ lam hκ hlam Ξ hΞ rfl N Ω _ P₀ _ P X ϱ hdrift w hw β hβ
  obtain ⟨hcov, hdom⟩ := calibrated_coverage_and_risk hp hκ hlam hΞ P₀ hdrift hw hβ
  exact ⟨hcov, fun ω hω r k hr p₀ δ Φ ℓ ϑ hbdd ↦ (hdom ω hω hr p₀ δ Φ ℓ ϑ).2 hbdd⟩

end NextPeriodRisk

/-! ### 5. Weight Calibration Optimization and Truncated-Polynomial Weights -/

section WeightCalibration

/-- Drift-aware weight calibration objective
$J(w) = N_{\mathrm{eff}}(w) (\varepsilon_{\mathrm{target}} - D_p(w)\varrho)_+^{2p}$. -/
def calibrationObjective {N : ℕ} (p ϱ ε_target : ℝ) (w : Fin N → ℝ) : ℝ :=
  effSampleSize w * max (ε_target - driftIndex p w * ϱ) 0 ^ (2 * p)

theorem calibrationObjective_def {N : ℕ} (p ϱ ε_target : ℝ) (w : Fin N → ℝ) :
    calibrationObjective p ϱ ε_target w =
      effSampleSize w * max (ε_target - driftIndex p w * ϱ) 0 ^ (2 * p) := rfl

/-- The probability simplex `{w : Fin N → ℝ | IsWeightVec w}` is compact in `Fin N → ℝ`. -/
theorem isCompact_setOf_isWeightVec (N : ℕ) : IsCompact {w : Fin N → ℝ | IsWeightVec w} := by
  have heq : {w : Fin N → ℝ | IsWeightVec w} =
      (Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) 1) ∩ {w : Fin N → ℝ | ∑ n, w n = 1} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Icc]
    exact ⟨fun hw ↦ ⟨fun n ↦ ⟨hw.nonneg n, hw.le_one n⟩, hw.sum_eq_one⟩,
      fun ⟨hbdd, hsum⟩ ↦ ⟨fun n ↦ (hbdd n).1, hsum⟩⟩
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun n _ ↦ continuous_apply n) continuous_const)

/-- When `1 ≤ N`, the probability simplex `{w : Fin N → ℝ | IsWeightVec w}` is nonempty. -/
theorem nonempty_setOf_isWeightVec {N : ℕ} (hN : 1 ≤ N) :
    {w : Fin N → ℝ | IsWeightVec w}.Nonempty := by
  let _ : NeZero N := ⟨by omega⟩; exact ⟨fun _ ↦ (N : ℝ)⁻¹, by simp [Fintype.card_fin]⟩

/-- Continuity of `effSampleSize` on `{w : Fin N → ℝ | IsWeightVec w}`. -/
theorem continuousOn_effSampleSize (N : ℕ) :
    ContinuousOn effSampleSize {w : Fin N → ℝ | IsWeightVec w} := by
  rw [funext (effSampleSize_def (N := N))]
  exact ContinuousOn.inv₀ (continuous_finsetSum _ fun n _ ↦ (continuous_apply n).pow 2).continuousOn
    fun w hw ↦ (sum_sq_pos_of_isWeightVec hw).1.ne'

/-- Continuity of `calibrationObjective p ϱ ε_target` on `{w | IsWeightVec w}` when `0 < p`. -/
theorem continuousOn_calibrationObjective (N : ℕ) {p : ℝ} (hp : 0 < p) (ϱ ε_target : ℝ) :
    ContinuousOn (calibrationObjective p ϱ ε_target) {w : Fin N → ℝ | IsWeightVec w} := by
  rw [funext (calibrationObjective_def p ϱ ε_target)]; exact (continuousOn_effSampleSize N).mul
    (((continuous_const.sub ((continuous_driftIndex N hp).mul continuous_const)).max
      continuous_const).rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn

/-- **Attainment of optimal drift-aware calibration weights**: for `1 ≤ N` and `0 < p`,
`calibrationObjective p ϱ ε_target` attains its maximum on $\Delta_N$, simultaneously minimizing
$\exp(-(c_1 / 4) N_{\mathrm{eff}}(w) (\varepsilon_{\mathrm{target}} - D_p(w)\varrho)_+^{2p})$ for
all $c_1 \ge 0$. -/
theorem exists_maximizer_calibrationObjective {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p)
    (ϱ ε_target : ℝ) : ∃ w_star : Fin N → ℝ, IsWeightVec w_star ∧
      (∀ w : Fin N → ℝ, IsWeightVec w →
        calibrationObjective p ϱ ε_target w ≤ calibrationObjective p ϱ ε_target w_star) ∧
      (∀ {c₁ : ℝ}, 0 ≤ c₁ → ∀ w : Fin N → ℝ, IsWeightVec w →
        Real.exp (-(c₁ / 4) * calibrationObjective p ϱ ε_target w_star) ≤
          Real.exp (-(c₁ / 4) * calibrationObjective p ϱ ε_target w)) := by
  obtain ⟨w_star, hw_star, hmax⟩ := (isCompact_setOf_isWeightVec N).exists_isMaxOn
    (nonempty_setOf_isWeightVec hN) (continuousOn_calibrationObjective N hp ϱ ε_target)
  refine ⟨w_star, hw_star, fun w hw ↦ hmax hw, fun {c₁} hc₁ w hw ↦ Real.exp_le_exp.mpr ?_⟩
  nlinarith [show calibrationObjective p ϱ ε_target w ≤ calibrationObjective p ϱ ε_target w_star
    from hmax hw]

/-- Unnormalized truncated-polynomial baseline weight $(a_1 - a_2 (N - n.val)^p)_+$. -/
def truncatedPolyRaw (p a₁ a₂ : ℝ) (N : ℕ) (n : Fin N) : ℝ :=
  max (a₁ - a₂ * ((N - n.val : ℕ) : ℝ) ^ p) 0

@[simp, grind =] theorem truncatedPolyRaw_apply (p a₁ a₂ : ℝ) (N : ℕ) (n : Fin N) :
    truncatedPolyRaw p a₁ a₂ N n = max (a₁ - a₂ * ((N - n.val : ℕ) : ℝ) ^ p) 0 := rfl

/-- Nonnegativity `0 ≤ truncatedPolyRaw p a₁ a₂ N n`. -/
theorem truncatedPolyRaw_nonneg (p a₁ a₂ : ℝ) (N : ℕ) (n : Fin N) :
    0 ≤ truncatedPolyRaw p a₁ a₂ N n := le_max_right _ 0

/-- Recency monotonicity of `truncatedPolyRaw`: when `0 < p` and `0 ≤ a₂`, `n₁ ≤ n₂` implies
`truncatedPolyRaw p a₁ a₂ N n₁ ≤ truncatedPolyRaw p a₁ a₂ N n₂`. -/
theorem truncatedPolyRaw_mono {p a₁ a₂ : ℝ} (hp : 0 < p) (ha₂ : 0 ≤ a₂) {N : ℕ}
    {n₁ n₂ : Fin N} (hn : n₁ ≤ n₂) :
    truncatedPolyRaw p a₁ a₂ N n₁ ≤ truncatedPolyRaw p a₁ a₂ N n₂ := by
  have hsub : ((N - n₂.val : ℕ) : ℝ) ≤ ((N - n₁.val : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left hn N
  rw [truncatedPolyRaw_apply, truncatedPolyRaw_apply]; exact max_le_max_right 0 (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hsub hp.le) ha₂) a₁)

/-- Normalized truncated-polynomial baseline weights
$w_n = (a_1 - a_2 (N - n.val)^p)_+ / \sum_{j=1}^N (a_1 - a_2 (N - j.val)^p)_+$. -/
def truncatedPolyWeights (p a₁ a₂ : ℝ) (N : ℕ) (n : Fin N) : ℝ :=
  truncatedPolyRaw p a₁ a₂ N n / ∑ j : Fin N, truncatedPolyRaw p a₁ a₂ N j

theorem truncatedPolyWeights_def (p a₁ a₂ : ℝ) (N : ℕ) (n : Fin N) :
    truncatedPolyWeights p a₁ a₂ N n =
      truncatedPolyRaw p a₁ a₂ N n / ∑ j : Fin N, truncatedPolyRaw p a₁ a₂ N j := rfl

/-- Recency monotonicity of normalized `truncatedPolyWeights` when `0 < p` and `0 ≤ a₂`. -/
theorem truncatedPolyWeights_mono {p a₁ a₂ : ℝ} (hp : 0 < p) (ha₂ : 0 ≤ a₂) {N : ℕ}
    {n₁ n₂ : Fin N} (hn : n₁ ≤ n₂) :
    truncatedPolyWeights p a₁ a₂ N n₁ ≤ truncatedPolyWeights p a₁ a₂ N n₂ := by
  rw [truncatedPolyWeights_def, truncatedPolyWeights_def]
  exact div_le_div_of_nonneg_right (truncatedPolyRaw_mono hp ha₂ hn)
    (Finset.sum_nonneg fun j _ ↦ truncatedPolyRaw_nonneg p a₁ a₂ N j)

/-- Whenever `1 ≤ N` and `a₂ < a₁`, `0 < ∑ j, truncatedPolyRaw p a₁ a₂ N j`. -/
theorem sum_truncatedPolyRaw_pos {N : ℕ} (hN : 1 ≤ N) (p : ℝ) {a₁ a₂ : ℝ} (ha : a₂ < a₁) :
    0 < ∑ j : Fin N, truncatedPolyRaw p a₁ a₂ N j := by
  let j₀ : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hj₀ : 0 < truncatedPolyRaw p a₁ a₂ N j₀ := by
    have hsub : N - j₀.val = 1 := by dsimp only [j₀]; omega
    rw [truncatedPolyRaw_apply, hsub, Nat.cast_one, Real.one_rpow, mul_one]
    exact lt_of_lt_of_le (sub_pos.mpr ha) (le_max_left _ 0)
  exact lt_of_lt_of_le hj₀ (Finset.single_le_sum
    (fun j _ ↦ truncatedPolyRaw_nonneg p a₁ a₂ N j) (Finset.mem_univ j₀))

/-- Normalized `truncatedPolyWeights` form a valid `IsWeightVec` whenever the unnormalized sum is
strictly positive. -/
theorem isWeightVec_truncatedPolyWeights {p a₁ a₂ : ℝ} {N : ℕ}
    (hsum : 0 < ∑ j : Fin N, truncatedPolyRaw p a₁ a₂ N j) :
    IsWeightVec (truncatedPolyWeights p a₁ a₂ N) := by
  refine ⟨fun n ↦ div_nonneg (truncatedPolyRaw_nonneg p a₁ a₂ N n) hsum.le, ?_⟩
  simp_rw [truncatedPolyWeights_def, ← Finset.sum_div]; exact div_self hsum.ne'

/-- When `1 ≤ N` and `a₂ < a₁`, `truncatedPolyWeights p a₁ a₂ N` satisfies `IsWeightVec`. -/
theorem isWeightVec_truncatedPolyWeights_of_lt {N : ℕ} (hN : 1 ≤ N) (p : ℝ) {a₁ a₂ : ℝ}
    (ha : a₂ < a₁) : IsWeightVec (truncatedPolyWeights p a₁ a₂ N) :=
  isWeightVec_truncatedPolyWeights (sum_truncatedPolyRaw_pos hN p ha)

end WeightCalibration

end Papers.arxiv_2610_07162
