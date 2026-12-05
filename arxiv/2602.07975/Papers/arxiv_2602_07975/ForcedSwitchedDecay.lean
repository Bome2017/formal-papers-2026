module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhan Chen, Tao Liu, Jie Huang,
   "Leader-following Consensus over Jointly Connected Switching Networks is Achievable for
   Exponentially Unstable Linear Systems", arXiv:2602.07975 (v1), https://arxiv.org/abs/2602.07975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07975.SwitchedModalDecay

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Forced Switched Error System with Exponentially Decaying Inputs

This module formalizes the input-to-state exponential decay theorem
(`forced_switchedError_exp_decay`) for continuous piecewise-differentiable solutions of the forced
linear switched system
$\dot{z}(t) = (I_N \otimes A - \mathcal{H}_{\sigma(t)} \otimes G_{\mathrm{cpl}}) z(t) + u(t)$ on
$[0, \infty)$ under exponentially decaying continuous forcing $u(t)$, used in Remarks 2 and 11
under standard Lean axioms.

## Main declarations (`Papers.arxiv_2602_07975`)

- `IsForcedSwitchedErrorSolution`, `isForcedSwitchedErrorSolution_def`,
  `isForcedSwitchedErrorSolution_iff`.
- `forced_switchedError_exp_decay`.

## Source correspondence

- `Leader_Following_Consensus_Unstable_A_ArXiv_0319.tex`
  (`arXiv:2602.07975v1`), Section II
  and Section V (Remark 11).
-/

public section

open Filter Finset Function MeasureTheory Matrix Topology
open scoped Matrix Kronecker Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2602_07975

/-- Continuous piecewise-differentiable solution of the forced switched error system
$\dot{z}(t) = (I_N \otimes A - \mathcal{H}_{\sigma(t)} \otimes G_{\mathrm{cpl}}) z(t) + u(t)$ on
$[0, \infty)$. -/
def IsForcedSwitchedErrorSolution {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A Gcpl : Matrix (Fin n) (Fin n) ℝ)
    (u z : ℝ → Fin N × Fin n → ℝ) : Prop :=
  ContinuousOn z (Set.Ici 0) ∧
    ∀ j : ℕ, ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
      HasDerivAt z (switchedModeMatrix net S A Gcpl j *ᵥ z t + u t) t

/-- Definitional unfolding of `IsForcedSwitchedErrorSolution`. -/
theorem isForcedSwitchedErrorSolution_def {N n₀ n : ℕ} (net : SwitchingNetwork N n₀)
    (S : SwitchingSignal n₀) (A Gcpl : Matrix (Fin n) (Fin n) ℝ)
    (u z : ℝ → Fin N × Fin n → ℝ) :
    IsForcedSwitchedErrorSolution net S A Gcpl u z =
      (ContinuousOn z (Set.Ici 0) ∧
        ∀ j : ℕ, ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
          HasDerivAt z (switchedModeMatrix net S A Gcpl j *ᵥ z t + u t) t) := by rfl

@[simp, grind =] theorem isForcedSwitchedErrorSolution_iff {N n₀ n : ℕ}
    {net : SwitchingNetwork N n₀} {S : SwitchingSignal n₀} {A Gcpl : Matrix (Fin n) (Fin n) ℝ}
    {u z : ℝ → Fin N × Fin n → ℝ} :
    IsForcedSwitchedErrorSolution net S A Gcpl u z ↔
      ContinuousOn z (Set.Ici 0) ∧
        ∀ j : ℕ, ∀ t ∈ Set.Ioo (S.instants j) (S.instants (j + 1)),
          HasDerivAt z (switchedModeMatrix net S A Gcpl j *ᵥ z t + u t) t := by rfl

private lemma continuousOn_sum_finset {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) {f : ι → α → ℝ} {S : Set α}
    (hf : ∀ j ∈ s, ContinuousOn (f j) S) :
    ContinuousOn (fun x ↦ ∑ j ∈ s, f j x) S := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ j ∈ insert a s, f j x) =
        fun x ↦ f a x + ∑ j ∈ s, f j x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_exp_shift_mulVec_integrand {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) {u : ℝ → ι → ℝ} {a t : ℝ} (_hat : a ≤ t)
    (hu : ContinuousOn u (Set.Icc a t)) :
    ContinuousOn (fun s ↦ NormedSpace.exp ((t - s) • F) *ᵥ u s) (Set.Icc a t) := by
  have hexp_entry : ∀ i j : ι, Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • F) i j := by
    intro i j
    let ej : ι → ℝ := Pi.single j 1
    have hvec : Continuous fun s : ℝ ↦ NormedSpace.exp ((t - s) • F) *ᵥ ej := by
      refine continuous_iff_continuousAt.mpr fun s ↦ ?_
      have hd := (Matrix.hasDerivAt_exp_smul_mulVec F ej (t - s)).scomp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      exact hd.continuousAt
    have hcoord : (fun s : ℝ ↦ NormedSpace.exp ((t - s) • F) i j) =
        fun s : ℝ ↦ (NormedSpace.exp ((t - s) • F) *ᵥ ej) i := by
      ext s; simp [ej]
    rw [hcoord]
    exact (continuous_apply i).comp hvec
  refine continuousOn_pi.mpr fun i ↦ ?_
  change ContinuousOn (fun s ↦ ∑ j : ι, NormedSpace.exp ((t - s) • F) i j * u s j) (Set.Icc a t)
  exact continuousOn_sum_finset Finset.univ fun j _ ↦
    (hexp_entry i j).continuousOn.mul ((continuous_apply j).comp_continuousOn hu)

private lemma norm_toLp_duhamel_integral_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Matrix ι ι ℝ) {u : ℝ → ι → ℝ} {a t B U : ℝ} (hat : a ≤ t) (hB : 0 ≤ B)
    (hu_cont : ContinuousOn u (Set.Icc a t))
    (hF_bd : ∀ s ∈ Set.Icc a t, ‖NormedSpace.exp ((t - s) • F)‖ ≤ B)
    (hu_bd : ∀ s ∈ Set.Icc a t, ‖WithLp.toLp 2 (u s)‖ ≤ U) :
    ‖WithLp.toLp 2 (∫ s in a..t, NormedSpace.exp ((t - s) • F) *ᵥ u s)‖ ≤ B * U * (t - a) := by
  let L : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap
  have hcont := continuous_exp_shift_mulVec_integrand F hat hu_cont
  have hint : IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • F) *ᵥ u s) volume a t :=
    (hcont.mono (by rw [Set.uIcc_of_le hat])).intervalIntegrable
  have hcomm : WithLp.toLp 2 (∫ s in a..t, NormedSpace.exp ((t - s) • F) *ᵥ u s) =
      ∫ s in a..t, WithLp.toLp 2 (NormedSpace.exp ((t - s) • F) *ᵥ u s) :=
    (L.intervalIntegral_comp_comm hint).symm
  rw [hcomm]
  have hbd : ∀ s ∈ Set.uIoc a t,
      ‖WithLp.toLp 2 (NormedSpace.exp ((t - s) • F) *ᵥ u s)‖ ≤ B * U := by
    intro s hs
    rw [Set.uIoc_of_le hat] at hs
    have hs_cc : s ∈ Set.Icc a t := ⟨hs.1.le, hs.2⟩
    exact (norm_toLp_mulVec_le _ _).trans
      (mul_le_mul (hF_bd s hs_cc) (hu_bd s hs_cc) (norm_nonneg _) hB)
  simpa only [abs_of_nonneg (sub_nonneg.mpr hat)] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Uniform exponential stability of the forced switched error system under epoch contraction of
the homogeneous propagator `generalXiMatrix` and an exponentially decaying continuous forcing input
`u`: there exist explicit constants `Mf > 0` and `ϱf > 0` independent of `z` and `u` such that for
every forcing amplitude `Cu ≥ 0` and every solution `z`,
`‖WithLp.toLp 2 (z t)‖ ≤ Mf * (‖WithLp.toLp 2 (z 0)‖ + Cu) * Real.exp (-ϱf * t)` for all
`t ≥ 0`. -/
theorem forced_switchedError_exp_decay {N n₀ n : ℕ}
    (net : SwitchingNetwork N n₀) (S : SwitchingSignal n₀) (hS : IsPiecewiseConstant S)
    (hund : IsUndirectedFollowerGraph net S) {subseq : ℕ → ℕ} {Tc : ℝ}
    (hjconn : IsJointlyConnectedSwitching net S subseq Tc)
    (A Gcpl : Matrix (Fin n) (Fin n) ℝ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hepoch : ∀ k : ℕ,
      ‖leftProd (fun r ↦ generalXiMatrix net S hS hund A Gcpl r
        (S.instants (r + 1) - S.instants r))
        (subseq (k * ℓ)) (subseq ((k + 1) * ℓ))‖ ≤ ρ)
    {C₀ α C₁ lamStar γ : ℝ} (_hC₀ : 0 ≤ C₀) (_hα : 0 ≤ α) (hC₁ : 1 ≤ C₁) (hlam : 0 ≤ lamStar)
    (hγ : 0 < γ)
    (hexpA : ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ C₁ * Real.exp (lamStar * t))
    (hΦ : ∀ (j : ℕ) (s : ℝ), 0 ≤ s →
      ‖generalPhiMatrix net S hS hund A Gcpl j s‖ ≤ C₀ * Real.exp (-α * s)) :
    ∃ Mf > (0 : ℝ), ∃ ϱf > (0 : ℝ),
      ∀ {u z : ℝ → Fin N × Fin n → ℝ} {Cu : ℝ},
        0 ≤ Cu →
        ContinuousOn u (Set.Ici 0) →
        (∀ t : ℝ, 0 ≤ t → ‖WithLp.toLp 2 (u t)‖ ≤ Cu * Real.exp (-γ * t)) →
        IsForcedSwitchedErrorSolution net S A Gcpl u z →
        ∀ t : ℝ, 0 ≤ t →
          ‖WithLp.toLp 2 (z t)‖ ≤ Mf * (‖WithLp.toLp 2 (z 0)‖ + Cu) * Real.exp (-ϱf * t) := by
  obtain ⟨hTc_pos, hsub, hsub0, hTc_step, _⟩ := isJointlyConnectedSwitching_iff.mp hjconn
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hTcℓ_pos : 0 < Tc * (ℓ : ℝ) := mul_pos hTc_pos hℓ_pos
  let q : ℝ := Real.exp (-γ * ((ℓ : ℝ) * S.dwellTime))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := by
    rw [← Real.exp_zero]
    refine Real.exp_lt_exp.mpr ?_
    have hpos : 0 < γ * ((ℓ : ℝ) * S.dwellTime) := mul_pos hγ (mul_pos hℓ_pos hS.dwellTime_pos)
    rw [neg_mul]
    linarith
  let μ : ℝ := max ρ q
  have hμ_lt1 : μ < 1 := max_lt hρ.2 hq_lt1
  have hμ_pos : 0 < μ := lt_of_lt_of_le hρ.1 (le_max_left ρ q)
  let β : ℝ := (μ + 1) / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt1 : β < 1 := by dsimp [β]; linarith
  have hβ_gap : 0 < β - μ := by dsimp [β]; linarith
  let B₁ : ℝ := C₀ + C₁ * Real.exp (lamStar * Tc)
  have hB₁_ge1 : 1 ≤ B₁ := by
    have hexp_ge1 : 1 ≤ Real.exp (lamStar * Tc) := Real.one_le_exp (mul_nonneg hlam hTc_pos.le)
    have hC1e : 1 ≤ C₁ * Real.exp (lamStar * Tc) := one_le_mul_of_one_le_of_one_le hC₁ hexp_ge1
    dsimp only [B₁]; linarith
  let Kmax : ℕ := Nat.ceil (Tc / S.dwellTime) * ℓ
  let Cforce : ℝ := ((Kmax + 1 : ℕ) : ℝ) * B₁ ^ (Kmax + 1) * Tc
  have hCforce_nn : 0 ≤ Cforce := by dsimp only [Cforce]; positivity
  let Cdisc : ℝ := max 1 (Cforce / (β - μ))
  have hCdisc_pos : 0 < Cdisc := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let Mf : ℝ := (B₁ ^ (Kmax + 1) * Cdisc + Cforce) / β
  have hMf_pos : 0 < Mf := by dsimp only [Mf]; positivity
  let ϱf : ℝ := Real.log (β⁻¹) / (Tc * (ℓ : ℝ))
  have hlogβ_pos : 0 < Real.log (β⁻¹) := Real.log_pos (one_lt_inv₀ hβ_pos |>.mpr hβ_lt1)
  have hϱf_pos : 0 < ϱf := div_pos hlogβ_pos hTcℓ_pos
  refine ⟨Mf, hMf_pos, ϱf, hϱf_pos, fun {u z Cu} hCu hu_cont hu_bd hz t ht ↦ ?_⟩
  rw [isForcedSwitchedErrorSolution_iff] at hz
  let stepExp : ℕ → Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ := fun r ↦
    NormedSpace.exp ((S.instants (r + 1) - S.instants r) • switchedModeMatrix net S A Gcpl r)
  have hstep_eq_xi : stepExp = fun r ↦ generalXiMatrix net S hS hund A Gcpl r
      (S.instants (r + 1) - S.instants r) :=
    funext fun r ↦ exp_switchedModeMatrix_eq_generalXiMatrix net S hS hund A Gcpl r _
  have hexp_le_B₁ : ∀ (r : ℕ) {s : ℝ}, 0 ≤ s → s ≤ Tc →
      ‖NormedSpace.exp (s • switchedModeMatrix net S A Gcpl r)‖ ≤ B₁ := by
    intro r s hs0 hsTc
    rw [exp_switchedModeMatrix_eq_generalXiMatrix net S hS hund A Gcpl r s]
    exact (xi_single_step_norm_le net S hS hund A Gcpl _hα hexpA hΦ r hs0).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsTc hlam)) (by linarith)))
  have hduhamel_step : ∀ (r : ℕ) {s : ℝ},
      s ∈ Set.Icc (S.instants r) (S.instants (r + 1)) →
      z s = NormedSpace.exp ((s - S.instants r) • switchedModeMatrix net S A Gcpl r) *ᵥ
        z (S.instants r) +
        ∫ τ' in S.instants r..s,
          NormedSpace.exp ((s - τ') • switchedModeMatrix net S A Gcpl r) *ᵥ u τ' := by
    intro r s hs
    have hr_le : S.instants r ≤ S.instants (r + 1) :=
      (hS.instants_strictMono (Nat.lt_succ_self r)).le
    have hu_int : IntervalIntegrable u volume (S.instants r) (S.instants (r + 1)) := by
      refine (hu_cont.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hr_le]
      exact fun x hx ↦ (hS.instants_nonneg r).trans hx.1
    have hvoc := Matrix.eq_linearVariationOfConstants_of_hasDerivAt hr_le
      (hz.1.mono fun x hx ↦ (hS.instants_nonneg r).trans hx.1) hu_int
      (fun x hx ↦ hz.2 r x hx) s hs
    rwa [Matrix.linearVariationOfConstants_def] at hvoc
  have hdev_ind : ∀ (a r : ℕ), a ≤ r →
      ‖WithLp.toLp 2 (z (S.instants r) - leftProd stepExp a r *ᵥ z (S.instants a))‖ ≤
        ((r - a : ℕ) : ℝ) * B₁ ^ (r - a) * Tc * Cu * Real.exp (-γ * S.instants a) := by
    intro a r har
    induction r, har using Nat.le_induction with
    | base =>
      rw [Nat.sub_self, leftProd_of_le _ le_rfl, Matrix.one_mulVec, sub_self]
      simp
    | succ m ham ih =>
      have hm_le : S.instants m ≤ S.instants (m + 1) :=
        (hS.instants_strictMono (Nat.lt_succ_self m)).le
      have hstep_Tc : S.instants (m + 1) - S.instants m ≤ Tc :=
        instants_step_le_of_subseq hS hsub hsub0 hTc_step m
      let vdiff := stepExp m *ᵥ (z (S.instants m) - leftProd stepExp a m *ᵥ z (S.instants a))
      let vint := ∫ τ' in S.instants m..S.instants (m + 1),
        NormedSpace.exp ((S.instants (m + 1) - τ') • switchedModeMatrix net S A Gcpl m) *ᵥ u τ'
      have hsplit : z (S.instants (m + 1)) - leftProd stepExp a (m + 1) *ᵥ z (S.instants a) =
          vdiff + vint := by
        rw [hduhamel_step m ⟨hm_le, le_rfl⟩, leftProd_succ_right stepExp ham,
          ← Matrix.mulVec_mulVec]
        dsimp only [vdiff, vint, stepExp]
        rw [Matrix.mulVec_sub]
        abel
      have hint_bd : ‖WithLp.toLp 2 vint‖ ≤ B₁ * (Cu * Real.exp (-γ * S.instants a)) * Tc := by
        have hraw := norm_toLp_duhamel_integral_le (switchedModeMatrix net S A Gcpl m) hm_le
          (zero_le_one.trans hB₁_ge1)
          (hu_cont.mono fun x hx ↦ (hS.instants_nonneg m).trans hx.1)
          (fun x hx ↦ hexp_le_B₁ m (sub_nonneg.mpr hx.2) (by linarith [hx.1]))
          (fun x hx ↦ (hu_bd x ((hS.instants_nonneg m).trans hx.1)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonpos_left
                ((hS.instants_strictMono.monotone ham).trans hx.1)
                (neg_nonpos.mpr hγ.le))) hCu))
        exact hraw.trans (mul_le_mul_of_nonneg_left hstep_Tc (by positivity))
      have hsm_bd : ‖stepExp m‖ ≤ B₁ :=
        hexp_le_B₁ m (sub_nonneg.mpr hm_le) hstep_Tc
      have hsub_succ : m + 1 - a = (m - a) + 1 := Nat.succ_sub ham
      have hto : WithLp.toLp 2 (vdiff + vint) = WithLp.toLp 2 vdiff + WithLp.toLp 2 vint := rfl
      rw [hsplit, hto]
      calc ‖WithLp.toLp 2 vdiff + WithLp.toLp 2 vint‖
          ≤ ‖stepExp m‖ *
              ‖WithLp.toLp 2 (z (S.instants m) - leftProd stepExp a m *ᵥ z (S.instants a))‖ +
              B₁ * (Cu * Real.exp (-γ * S.instants a)) * Tc :=
            (norm_add_le _ _).trans (add_le_add (norm_toLp_mulVec_le _ _) hint_bd)
        _ ≤ B₁ * (((m - a : ℕ) : ℝ) * B₁ ^ (m - a) * Tc * Cu * Real.exp (-γ * S.instants a)) +
              B₁ ^ (m - a + 1) * Tc * Cu * Real.exp (-γ * S.instants a) := by
            refine add_le_add (mul_le_mul hsm_bd ih (norm_nonneg _) (by positivity)) ?_
            have hpow_ge : B₁ ≤ B₁ ^ (m - a + 1) := by
              simpa using pow_le_pow_right₀ hB₁_ge1 (Nat.succ_pos (m - a))
            calc B₁ * (Cu * Real.exp (-γ * S.instants a)) * Tc
                = B₁ * (Tc * Cu * Real.exp (-γ * S.instants a)) := by ring
              _ ≤ B₁ ^ (m - a + 1) * (Tc * Cu * Real.exp (-γ * S.instants a)) :=
                  mul_le_mul_of_nonneg_right hpow_ge (by positivity)
              _ = B₁ ^ (m - a + 1) * Tc * Cu * Real.exp (-γ * S.instants a) := by ring
        _ = ((m + 1 - a : ℕ) : ℝ) * B₁ ^ (m + 1 - a) * Tc * Cu *
              Real.exp (-γ * S.instants a) := by
            rw [hsub_succ, pow_succ']; push_cast; ring
  have hexp_Tk_le : ∀ k : ℕ, Real.exp (-γ * S.instants (subseq (k * ℓ))) ≤ q ^ k := by
    intro k
    have hidx : k * ℓ ≤ subseq (k * ℓ) := hsub.id_le (k * ℓ)
    have htime : ((k * ℓ : ℕ) : ℝ) * S.dwellTime ≤ S.instants (subseq (k * ℓ)) :=
      (hS.instants_ge_mul (k * ℓ)).trans (hS.instants_strictMono.monotone hidx)
    push_cast at htime
    rw [show q ^ k = Real.exp ((k : ℝ) * (-γ * ((ℓ : ℝ) * S.dwellTime))) by
      dsimp only [q]; rw [← Real.exp_nat_mul]]
    exact Real.exp_le_exp.mpr (by nlinarith)
  let Amp : ℝ := Cdisc * (‖WithLp.toLp 2 (z 0)‖ + Cu)
  have hTk_bound : ∀ k : ℕ,
      ‖WithLp.toLp 2 (z (S.instants (subseq (k * ℓ))))‖ ≤ Amp * β ^ k := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_mul, hsub0, hS.instants_zero, pow_zero, mul_one]
      have h1 : 1 ≤ Cdisc := le_max_left _ _
      dsimp only [Amp]
      nlinarith [norm_nonneg (WithLp.toLp 2 (z 0)), hCu]
    | succ k ih =>
      let a := subseq (k * ℓ)
      let b := subseq ((k + 1) * ℓ)
      have hab : a ≤ b := hsub.monotone (Nat.mul_le_mul_right ℓ (Nat.le_succ k))
      have hcard_ab : b - a ≤ Kmax := by
        dsimp only [a, b, Kmax]
        rw [Nat.succ_mul]
        exact subseq_add_card_le_ceil_mul hS hsub hTc_step (k * ℓ) ℓ
      have hdev_ab : ‖WithLp.toLp 2 (z (S.instants b) - leftProd stepExp a b *ᵥ z (S.instants a))‖
          ≤ Cforce * Cu * q ^ k := by
        have h1 := hdev_ind a b hab
        have hcnt : ((b - a : ℕ) : ℝ) ≤ ((Kmax + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        have hpow : B₁ ^ (b - a) ≤ B₁ ^ (Kmax + 1) := pow_le_pow_right₀ hB₁_ge1 (by omega)
        calc ‖WithLp.toLp 2 (z (S.instants b) - leftProd stepExp a b *ᵥ z (S.instants a))‖
            ≤ ((b - a : ℕ) : ℝ) * B₁ ^ (b - a) * Tc * Cu * Real.exp (-γ * S.instants a) := h1
          _ ≤ ((Kmax + 1 : ℕ) : ℝ) * B₁ ^ (Kmax + 1) * Tc * Cu * q ^ k :=
              mul_le_mul (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul hcnt hpow (by positivity) (by positivity))
                  hTc_pos.le) hCu) (hexp_Tk_le k) (Real.exp_pos _).le (by positivity)
          _ = Cforce * Cu * q ^ k := rfl
      have hhom_ab : ‖WithLp.toLp 2 (leftProd stepExp a b *ᵥ z (S.instants a))‖ ≤
          ρ * ‖WithLp.toLp 2 (z (S.instants a))‖ := by
        refine (norm_toLp_mulVec_le _ _).trans ?_
        have hep : ‖leftProd stepExp a b‖ ≤ ρ := by rw [hstep_eq_xi]; exact hepoch k
        exact mul_le_mul_of_nonneg_right hep (norm_nonneg _)
      have htri : ‖WithLp.toLp 2 (z (S.instants b))‖ ≤
          ‖WithLp.toLp 2 (leftProd stepExp a b *ᵥ z (S.instants a))‖ +
            ‖WithLp.toLp 2 (z (S.instants b) - leftProd stepExp a b *ᵥ z (S.instants a))‖ := by
        have heq : WithLp.toLp 2 (z (S.instants b)) =
            WithLp.toLp 2 (leftProd stepExp a b *ᵥ z (S.instants a)) +
              WithLp.toLp 2 (z (S.instants b) - leftProd stepExp a b *ᵥ z (S.instants a)) := by
          ext p; simp
        rw [heq]; exact norm_add_le _ _
      have hρ_le_μ : ρ ≤ μ := le_max_left ρ q
      have hq_le_β : q ≤ β := (le_max_right ρ q).trans (by dsimp [β]; linarith)
      have hCforce_le : Cforce * Cu ≤ (β - μ) * Amp := by
        have hcd : Cforce / (β - μ) ≤ Cdisc := le_max_right _ _
        have hmul_cd : Cforce ≤ (β - μ) * Cdisc := by
          rwa [div_le_iff₀ hβ_gap, mul_comm] at hcd
        dsimp only [Amp]
        calc Cforce * Cu ≤ ((β - μ) * Cdisc) * Cu := mul_le_mul_of_nonneg_right hmul_cd hCu
          _ ≤ (β - μ) * Cdisc * (‖WithLp.toLp 2 (z 0)‖ + Cu) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (WithLp.toLp 2 (z 0))])
                (mul_nonneg hβ_gap.le hCdisc_pos.le)
          _ = (β - μ) * (Cdisc * (‖WithLp.toLp 2 (z 0)‖ + Cu)) := by ring
      calc ‖WithLp.toLp 2 (z (S.instants b))‖
          ≤ ρ * ‖WithLp.toLp 2 (z (S.instants a))‖ + Cforce * Cu * q ^ k :=
            htri.trans (add_le_add hhom_ab hdev_ab)
        _ ≤ μ * (Amp * β ^ k) + Cforce * Cu * β ^ k :=
            add_le_add (mul_le_mul hρ_le_μ ih (norm_nonneg _) hμ_pos.le)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_pos.le hq_le_β k)
                (mul_nonneg hCforce_nn hCu))
        _ = (μ * Amp + Cforce * Cu) * β ^ k := by ring
        _ ≤ (μ * Amp + (β - μ) * Amp) * β ^ k :=
            mul_le_mul_of_nonneg_right (add_le_add le_rfl hCforce_le) (pow_nonneg hβ_pos.le k)
        _ = Amp * β ^ (k + 1) := by rw [pow_succ]; ring
  obtain ⟨j, hj⟩ := hS.exists_interval ht
  obtain ⟨κ, hκ_lo, hκ_hi⟩ := exists_subseq_block hsub hsub0 (by omega : 0 < ℓ) j
  let a := subseq (κ * ℓ)
  have hcard_aj : j - a ≤ Kmax := by
    have hfull : subseq ((κ + 1) * ℓ) - a ≤ Kmax := by
      dsimp only [a, Kmax]; rw [Nat.succ_mul]
      exact subseq_add_card_le_ceil_mul hS hsub hTc_step (κ * ℓ) ℓ
    omega
  have hdt_j_nn : 0 ≤ t - S.instants j := sub_nonneg.mpr hj.1
  have hdt_j_le : t - S.instants j ≤ Tc := by
    have hstep_le := instants_step_le_of_subseq hS hsub hsub0 hTc_step j
    linarith [hj.2]
  let zhom_t :=
    NormedSpace.exp ((t - S.instants j) • switchedModeMatrix net S A Gcpl j) *ᵥ z (S.instants j)
  let zint_t := ∫ τ' in S.instants j..t,
    NormedSpace.exp ((t - τ') • switchedModeMatrix net S A Gcpl j) *ᵥ u τ'
  have hzt_eq : z t = zhom_t + zint_t := hduhamel_step j ⟨hj.1, hj.2.le⟩
  have hint_j : ‖WithLp.toLp 2 zint_t‖ ≤ B₁ * Tc * Cu * q ^ κ := by
    have hraw := norm_toLp_duhamel_integral_le (switchedModeMatrix net S A Gcpl j) hj.1
      (zero_le_one.trans hB₁_ge1)
      (hu_cont.mono fun x hx ↦ (hS.instants_nonneg j).trans hx.1)
      (fun x hx ↦ hexp_le_B₁ j (sub_nonneg.mpr hx.2) (by linarith [hx.1]))
      (fun x hx ↦ (hu_bd x ((hS.instants_nonneg j).trans hx.1)).trans
        (mul_le_mul_of_nonneg_left
          ((Real.exp_le_exp.mpr
            (by nlinarith [hx.1, hS.instants_strictMono.monotone hκ_lo])).trans (hexp_Tk_le κ))
          hCu))
    calc ‖WithLp.toLp 2 zint_t‖
        ≤ B₁ * (Cu * q ^ κ) * (t - S.instants j) := hraw
      _ ≤ B₁ * (Cu * q ^ κ) * Tc := mul_le_mul_of_nonneg_left hdt_j_le (by positivity)
      _ = B₁ * Tc * Cu * q ^ κ := by ring
  have hzj_bd : ‖WithLp.toLp 2 (z (S.instants j))‖ ≤
      B₁ ^ Kmax * (Amp * β ^ κ) + ((Kmax : ℝ) * B₁ ^ Kmax * Tc) * Cu * q ^ κ := by
    have htri : ‖WithLp.toLp 2 (z (S.instants j))‖ ≤
        ‖WithLp.toLp 2 (leftProd stepExp a j *ᵥ z (S.instants a))‖ +
          ‖WithLp.toLp 2 (z (S.instants j) - leftProd stepExp a j *ᵥ z (S.instants a))‖ := by
      have heq : WithLp.toLp 2 (z (S.instants j)) =
          WithLp.toLp 2 (leftProd stepExp a j *ᵥ z (S.instants a)) +
            WithLp.toLp 2 (z (S.instants j) - leftProd stepExp a j *ᵥ z (S.instants a)) := by
        ext p; simp
      rw [heq]; exact norm_add_le _ _
    have hprod_aj : ‖leftProd stepExp a j‖ ≤ B₁ ^ Kmax := by
      calc ‖leftProd stepExp a j‖
          ≤ ∏ r ∈ Finset.Ico a j, ‖stepExp r‖ := l2_opNorm_leftProd_le stepExp a j
        _ ≤ ∏ _r ∈ Finset.Ico a j, B₁ := by
            gcongr with r _
            exact hexp_le_B₁ r (hS.dwellTime_pos.le.trans (hS.instants_step r))
              (instants_step_le_of_subseq hS hsub hsub0 hTc_step r)
        _ = B₁ ^ (j - a) := by rw [Finset.prod_const, Nat.card_Ico]
        _ ≤ B₁ ^ Kmax := pow_le_pow_right₀ hB₁_ge1 hcard_aj
    have h1 : ‖WithLp.toLp 2 (leftProd stepExp a j *ᵥ z (S.instants a))‖ ≤
        B₁ ^ Kmax * (Amp * β ^ κ) :=
      (norm_toLp_mulVec_le _ _).trans (mul_le_mul hprod_aj (hTk_bound κ) (norm_nonneg _)
        (by positivity))
    have h2 : ‖WithLp.toLp 2 (z (S.instants j) - leftProd stepExp a j *ᵥ z (S.instants a))‖ ≤
        ((Kmax : ℝ) * B₁ ^ Kmax * Tc) * Cu * q ^ κ := by
      refine (hdev_ind a j hκ_lo).trans ?_
      have hcnt : ((j - a : ℕ) : ℝ) ≤ (Kmax : ℝ) := Nat.cast_le.mpr hcard_aj
      have hpow : B₁ ^ (j - a) ≤ B₁ ^ Kmax := pow_le_pow_right₀ hB₁_ge1 hcard_aj
      calc ((j - a : ℕ) : ℝ) * B₁ ^ (j - a) * Tc * Cu * Real.exp (-γ * S.instants a)
          ≤ (Kmax : ℝ) * B₁ ^ Kmax * Tc * Cu * q ^ κ :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul hcnt hpow (by positivity) (by positivity))
                hTc_pos.le) hCu) (hexp_Tk_le κ) (Real.exp_pos _).le (by positivity)
        _ = ((Kmax : ℝ) * B₁ ^ Kmax * Tc) * Cu * q ^ κ := by ring
    exact htri.trans (add_le_add h1 h2)
  have hcur_op : ‖NormedSpace.exp ((t - S.instants j) • switchedModeMatrix net S A Gcpl j)‖ ≤
      B₁ := hexp_le_B₁ j hdt_j_nn hdt_j_le
  have hq_pow_le_β : q ^ κ ≤ β ^ κ :=
    pow_le_pow_left₀ hq_pos.le ((le_max_right ρ q).trans (by dsimp [β]; linarith)) κ
  have ht_le_κ1 : t ≤ (Tc * (ℓ : ℝ)) * ((κ + 1 : ℕ) : ℝ) := by
    have hj1_le : S.instants (j + 1) ≤ S.instants (subseq ((κ + 1) * ℓ)) :=
      hS.instants_strictMono.monotone (Nat.succ_le_of_lt hκ_hi)
    have htop_le : S.instants (subseq ((κ + 1) * ℓ)) ≤ Tc * (((κ + 1) * ℓ : ℕ) : ℝ) := by
      have h0 := instants_subseq_add_sub_le S hTc_step 0 ((κ + 1) * ℓ)
      rw [Nat.zero_add, hsub0, hS.instants_zero, sub_zero] at h0
      exact h0
    have hcast : Tc * (((κ + 1) * ℓ : ℕ) : ℝ) = (Tc * (ℓ : ℝ)) * ((κ + 1 : ℕ) : ℝ) := by
      push_cast; ring
    linarith [hj.2]
  have hβ_pow_le : β ^ (κ + 1) ≤ Real.exp (-ϱf * t) := by
    have hdiv_le : t / (Tc * (ℓ : ℝ)) ≤ ((κ + 1 : ℕ) : ℝ) :=
      (div_le_iff₀ hTcℓ_pos).mpr (by linarith)
    have hlog_neg : Real.log β = -Real.log (β⁻¹) := by rw [Real.log_inv, neg_neg]
    calc β ^ (κ + 1)
        = Real.exp (((κ + 1 : ℕ) : ℝ) * Real.log β) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hβ_pos, mul_comm]
      _ = Real.exp (-(((κ + 1 : ℕ) : ℝ) * Real.log (β⁻¹))) := by rw [hlog_neg]; ring_nf
      _ ≤ Real.exp (-(t / (Tc * (ℓ : ℝ)) * Real.log (β⁻¹))) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hdiv_le hlogβ_pos.le))
      _ = Real.exp (-ϱf * t) := by dsimp only [ϱf]; congr 1; ring
  have hzt_raw : ‖WithLp.toLp 2 (z t)‖ ≤
      (B₁ ^ (Kmax + 1) * Cdisc + Cforce) * (‖WithLp.toLp 2 (z 0)‖ + Cu) * β ^ κ := by
    have hto : WithLp.toLp 2 (zhom_t + zint_t) = WithLp.toLp 2 zhom_t + WithLp.toLp 2 zint_t :=
      rfl
    rw [hzt_eq, hto]
    have hB1_pow_ge : B₁ ≤ B₁ ^ (Kmax + 1) := by
      simpa using pow_le_pow_right₀ hB₁_ge1 (Nat.succ_pos Kmax)
    calc ‖WithLp.toLp 2 zhom_t + WithLp.toLp 2 zint_t‖
        ≤ B₁ * ‖WithLp.toLp 2 (z (S.instants j))‖ + B₁ * Tc * Cu * q ^ κ :=
          (norm_add_le _ _).trans (add_le_add
            ((norm_toLp_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right hcur_op (norm_nonneg _)))
            hint_j)
      _ ≤ B₁ * (B₁ ^ Kmax * (Amp * β ^ κ) + ((Kmax : ℝ) * B₁ ^ Kmax * Tc) * Cu * q ^ κ) +
            B₁ ^ (Kmax + 1) * Tc * Cu * q ^ κ :=
          add_le_add (mul_le_mul_of_nonneg_left hzj_bd (zero_le_one.trans hB₁_ge1))
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB1_pow_ge hTc_pos.le) hCu)
              (pow_nonneg hq_pos.le κ))
      _ = B₁ ^ (Kmax + 1) * Amp * β ^ κ + Cforce * Cu * q ^ κ := by
          dsimp only [Cforce]; rw [pow_succ']; push_cast; ring
      _ ≤ B₁ ^ (Kmax + 1) * Amp * β ^ κ + Cforce * (‖WithLp.toLp 2 (z 0)‖ + Cu) * β ^ κ := by
          refine add_le_add le_rfl ?_
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (WithLp.toLp 2 (z 0))])
              hCforce_nn) hq_pow_le_β (pow_nonneg hq_pos.le κ) (by positivity)
      _ = (B₁ ^ (Kmax + 1) * Cdisc + Cforce) * (‖WithLp.toLp 2 (z 0)‖ + Cu) * β ^ κ := by
          dsimp only [Amp]; ring
  calc ‖WithLp.toLp 2 (z t)‖
      ≤ (B₁ ^ (Kmax + 1) * Cdisc + Cforce) * (‖WithLp.toLp 2 (z 0)‖ + Cu) * β ^ κ := hzt_raw
    _ = Mf * (‖WithLp.toLp 2 (z 0)‖ + Cu) * β ^ (κ + 1) := by
        dsimp only [Mf]; rw [pow_succ]; field_simp [hβ_pos.ne']; ring
    _ ≤ Mf * (‖WithLp.toLp 2 (z 0)‖ + Cu) * Real.exp (-ϱf * t) :=
        mul_le_mul_of_nonneg_left hβ_pow_le
          (mul_nonneg hMf_pos.le (add_nonneg (norm_nonneg _) hCu))

end Papers.arxiv_2602_07975
