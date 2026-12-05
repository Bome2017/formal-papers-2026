module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Daniel Stiebel, "When does
   admission control reduce congestion? A stochastic ordering approach", arXiv:2607.29439,
   https://arxiv.org/abs/2607.29439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_29439.Model
import PaperLib.Probability.SkorokhodSpace.Cylindrical
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Marginal Workload Law Uniqueness under Type-Independent Service Requirements

Uniqueness in law of the Skorokhod workload trajectory $\hat{W}^x$ and the stopped busy-period
trajectory $\hat{V}^x$ of any `ControlledModel` under Property **(P2)** (`IsTypeIndepKernel`),
uniquely determined by the arrival-epoch law $\mathbb{P} \circ \hat{\mathcal{T}}^{-1}$ and the
measurable dispatcher admission policy $g = (g_n)_{n \in \mathbb{N}}$.

This module formalizes the marginal-law identification step of Section 6 (`SyS.tex`, lines
1425–1428, 1546–1826) on arbitrary measurable spaces $(\Omega_1, \mathcal{F}_1)$ and
$(\Omega_2, \mathcal{F}_2)$ and arbitrary Borel type spaces $\mathcal{Y}$, without Polish-space,
standard-Borel, or countability assumptions on $\Omega_i$ or $\mathcal{Y}$.

## Main declarations

- `measure_map_prod_eq_prod`: product-measure characterization for joint pushforwards.
- `recoverJumpFromTruncated`, `padJumpPrefix`, `nextJumpPrefixState`.
- `ControlledModel.jumpPrefixState`, `ControlledModel.recoveredJumpPrefixState`,
  `ControlledModel.admJumpPrefixState`.
- `ControlledModel.map_jumpPrefixState_succ`,
  `ControlledModel.map_jumpPrefixState_eq_of_ae_samePolicy`,
  `ControlledModel.map_jumpPrefixState_eq_of_samePolicy`.
- `evalFromJumpPrefix`, `ControlledModel.tendsto_measure_arrival_le_zero`,
  `ControlledModel.map_fin_eval_workload_eq_of_samePolicy`,
  `ControlledModel.map_workload_eq_of_ae_samePolicy`,
  `ControlledModel.map_workload_eq_of_samePolicy`,
  `ControlledModel.map_stoppedWorkload_eq_of_ae_samePolicy`,
  `ControlledModel.map_stoppedWorkload_eq_of_samePolicy`.
-/

public section

namespace Papers.arxiv_2607_29439

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Part 1: Product-Measure Characterization for Joint Pushforwards -/

/-- Joint pushforward characterization of independent extensions: if $X : \Omega \to \alpha$ and
$W : \Omega \to \beta$ are measurable under a finite measure $P$, $\mu$ is $\sigma$-finite on
$\beta$, and $P(X^{-1}(E_A) \cap W^{-1}(E_B)) = P(X^{-1}(E_A)) \, \mu(E_B)$ for all measurable
rectangles, then $P.\mathrm{map}(X, W) = (P.\mathrm{map}\,X).\mathrm{prod}\,\mu$. -/
theorem measure_map_prod_eq_prod {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {W : Ω → β}
    (hX : Measurable X) (hW : Measurable W) {μ : Measure β} [SigmaFinite μ]
    (h : ∀ ⦃EA : Set α⦄, MeasurableSet EA → ∀ ⦃EB : Set β⦄, MeasurableSet EB →
      P (X ⁻¹' EA ∩ W ⁻¹' EB) = P (X ⁻¹' EA) * μ EB) :
    P.map (fun ω ↦ (X ω, W ω)) = (P.map X).prod μ := by
  have : IsFiniteMeasure (P.map X) := Measure.isFiniteMeasure_map P X
  symm
  refine Measure.prod_eq fun EA EB hEA hEB ↦ ?_
  rw [Measure.map_apply (hX.prodMk hW) (hEA.prod hEB), Measure.map_apply hX hEA,
    show (fun ω ↦ (X ω, W ω)) ⁻¹' (EA ×ˢ EB) = X ⁻¹' EA ∩ W ⁻¹' EB from rfl, h hEA hEB]

/-! ### Part 2: Deterministic Jump-Prefix Recovery, Padding, and One-Step Transition -/

/-- Jump functional $w(\tau_j) - w(\tau_j-)$ extracting the $j$-th arrival jump from a càdlàg
trajectory $w \in \mathcal{D}([0, \infty))$. -/
noncomputable def recoverJumpFromTruncated (τ : ℕ → ℝ≥0) (w : SkorokhodSpace ℝ) (j : ℕ) : ℝ :=
  w (τ j) - w.leftLim (τ j)

theorem recoverJumpFromTruncated_def :
    recoverJumpFromTruncated = fun (τ : ℕ → ℝ≥0) (w : SkorokhodSpace ℝ) (j : ℕ) ↦
      w (τ j) - w.leftLim (τ j) := by rfl

@[simp, grind =] theorem recoverJumpFromTruncated_apply (τ : ℕ → ℝ≥0) (w : SkorokhodSpace ℝ)
    (j : ℕ) :
    recoverJumpFromTruncated τ w j = w (τ j) - w.leftLim (τ j) := by rfl

/-- Joint Borel measurability of `recoverJumpFromTruncated` in $(\tau, w)$. -/
@[fun_prop] theorem measurable_recoverJumpFromTruncated (j : ℕ) :
    Measurable (fun p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ ↦ recoverJumpFromTruncated p.1 p.2 j) := by
  have hpair : Measurable (fun p : (ℕ → ℝ≥0) × SkorokhodSpace ℝ ↦ (p.1 j, p.2)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd
  exact (SkorokhodSpace.measurable_uncurry_eval.comp hpair).sub
    (measurable_uncurry_leftLim.comp hpair)

/-- Zero-padded extension of a finite jump prefix $u_0, \dots, u_{m-1}$ to
$\mathbb{N} \to \mathbb{R}$. -/
def padJumpPrefix (m : ℕ) (uFin : Fin m → ℝ) (k : ℕ) : ℝ :=
  if hk : k < m then uFin ⟨k, hk⟩ else 0

theorem padJumpPrefix_def (m : ℕ) :
    padJumpPrefix m = fun (uFin : Fin m → ℝ) (k : ℕ) ↦
      if hk : k < m then uFin ⟨k, hk⟩ else 0 := by rfl

@[simp, grind =] theorem padJumpPrefix_apply (m : ℕ) (uFin : Fin m → ℝ) (k : ℕ) :
    padJumpPrefix m uFin k = if hk : k < m then uFin ⟨k, hk⟩ else 0 := by rfl

theorem padJumpPrefix_of_lt {m : ℕ} (uFin : Fin m → ℝ) {k : ℕ} (hk : k < m) :
    padJumpPrefix m uFin k = uFin ⟨k, hk⟩ := by simp [padJumpPrefix_apply, hk]

/-- Borel measurability of `padJumpPrefix m` from `Fin m → ℝ` into `ℕ → ℝ`. -/
@[fun_prop] theorem measurable_padJumpPrefix (m : ℕ) : Measurable (padJumpPrefix m) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k < m
  · rw [show (fun uFin : Fin m → ℝ ↦ padJumpPrefix m uFin k) =
        fun uFin ↦ uFin (⟨k, hk⟩ : Fin m) from funext fun _ ↦ padJumpPrefix_of_lt _ hk]
    exact measurable_pi_apply (⟨k, hk⟩ : Fin m)
  · rw [show (fun uFin : Fin m → ℝ ↦ padJumpPrefix m uFin k) = fun _ ↦ (0 : ℝ) from
      funext fun _ ↦ by simp [padJumpPrefix_apply, hk]]
    exact measurable_const

/-- Deterministic one-step transition map updating $(\tau, u_{0..m-1})$ with step-$m$ primitives
$(y_m, z_m, s_m)$ to $(\tau, u_{0..m})$ under joining rule $\Phi$ and policy function $g_m$. -/
noncomputable def nextJumpPrefixState {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g_m : ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (m : ℕ)
    (q : ((((ℕ → ℝ≥0) × (Fin m → ℝ)) × YType) × ℝ) × ℝ) :
    (ℕ → ℝ≥0) × (Fin (m + 1) → ℝ) :=
  let p := q.1.1.1
  let join := Φ q.1.1.2 (Real.toNNReal (preJumpWorkload x p.1 (padJumpPrefix m p.2) m))
  let adm := g_m (p.1, truncatedWorkloadFromPrefix x m p, q.1.2)
  let uNext := if join && adm then max q.2 0 else 0
  (p.1, Fin.snoc p.2 uNext)

theorem nextJumpPrefixState_def {YType : Type*} (x : ℝ) (Φ : YType → ℝ≥0 → Bool)
    (g_m : ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (m : ℕ)
    (q : ((((ℕ → ℝ≥0) × (Fin m → ℝ)) × YType) × ℝ) × ℝ) :
    nextJumpPrefixState x Φ g_m m q =
      (q.1.1.1.1, Fin.snoc q.1.1.1.2
        (if Φ q.1.1.2 (Real.toNNReal
              (preJumpWorkload x q.1.1.1.1 (padJumpPrefix m q.1.1.1.2) m)) &&
            g_m (q.1.1.1.1, truncatedWorkloadFromPrefix x m q.1.1.1, q.1.2)
          then max q.2 0 else 0)) := by rfl

/-- Joint Borel measurability of `nextJumpPrefixState` when $\Phi$ and $g_m$ are measurable. -/
@[fun_prop] theorem measurable_nextJumpPrefixState {YType : Type*} [MeasurableSpace YType]
    (x : ℝ) {Φ : YType → ℝ≥0 → Bool} (hΦ : Measurable (Function.uncurry Φ))
    {g_m : ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : Measurable g_m) (m : ℕ) :
    Measurable (nextJumpPrefixState x Φ g_m m) := by
  let Dom := ((((ℕ → ℝ≥0) × (Fin m → ℝ)) × YType) × ℝ) × ℝ
  have hp : Measurable (fun q : Dom ↦ q.1.1.1) :=
    measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hτ : Measurable (fun q : Dom ↦ q.1.1.1.1) := measurable_fst.comp hp
  have hu : Measurable (fun q : Dom ↦ q.1.1.1.2) := measurable_snd.comp hp
  have hy : Measurable (fun q : Dom ↦ q.1.1.2) :=
    measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hz : Measurable (fun q : Dom ↦ q.1.2) := measurable_snd.comp measurable_fst
  have hs : Measurable (fun q : Dom ↦ q.2) := measurable_snd
  have hpre : Measurable (fun q : Dom ↦
      preJumpWorkload x q.1.1.1.1 (padJumpPrefix m q.1.1.1.2) m) :=
    (measurable_preJumpWorkload x m).comp (hτ.prodMk ((measurable_padJumpPrefix m).comp hu))
  have hjoin : Measurable (fun q : Dom ↦
      Φ q.1.1.2 (Real.toNNReal (preJumpWorkload x q.1.1.1.1 (padJumpPrefix m q.1.1.1.2) m))) :=
    hΦ.comp (hy.prodMk (measurable_real_toNNReal.comp hpre))
  have hadm : Measurable (fun q : Dom ↦
      g_m (q.1.1.1.1, truncatedWorkloadFromPrefix x m q.1.1.1, q.1.2)) :=
    hg.comp (hτ.prodMk (((measurable_truncatedWorkloadFromPrefix x m).comp hp).prodMk hz))
  have hdec : MeasurableSet {q : Dom |
      (Φ q.1.1.2 (Real.toNNReal (preJumpWorkload x q.1.1.1.1 (padJumpPrefix m q.1.1.1.2) m)) &&
        g_m (q.1.1.1.1, truncatedWorkloadFromPrefix x m q.1.1.1, q.1.2)) = true} :=
    ((measurable_of_countable (fun b : Bool × Bool ↦ b.1 && b.2)).comp (hjoin.prodMk hadm))
      (MeasurableSet.singleton true)
  have huNext : Measurable (fun q : Dom ↦
      if Φ q.1.1.2 (Real.toNNReal (preJumpWorkload x q.1.1.1.1 (padJumpPrefix m q.1.1.1.2) m)) &&
          g_m (q.1.1.1.1, truncatedWorkloadFromPrefix x m q.1.1.1, q.1.2)
        then max q.2 0 else 0) :=
    Measurable.ite hdec (hs.max measurable_const) measurable_const
  refine hτ.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · simpa [Function.comp_def, nextJumpPrefixState_def, Fin.snoc_castSucc] using
      (measurable_pi_apply k).comp hu
  · simpa [nextJumpPrefixState_def, Fin.snoc_last] using huNext

/-! ### Part 3: Auxiliary Past-$\sigma$-Algebra Measurability Helpers -/

private lemma measurable_recoveredJump_truncSigma {Ω₀ : Type*}
    (T : ℕ → Ω₀ → ℝ≥0) (W : Ω₀ → SkorokhodSpace ℝ) (m : ℕ) :
    Measurable[arrivalSigma T ⊔
      MeasurableSpace.comap (fun ω ↦ truncateBefore (T m ω) (W ω)) inferInstance]
      (fun ω ↦ (fun k ↦ T k ω, fun j : Fin m ↦
        recoverJumpFromTruncated (fun k ↦ T k ω) (truncateBefore (T m ω) (W ω)) j.1)) := by
  let : MeasurableSpace Ω₀ :=
    arrivalSigma T ⊔ MeasurableSpace.comap (fun ω ↦ truncateBefore (T m ω) (W ω)) inferInstance
  have hT_pi : Measurable (fun ω k ↦ T k ω) :=
    measurable_pi_iff.mpr fun k ↦ (measurable_apply_arrivalSigma T k).mono le_sup_left le_rfl
  have htrunc : Measurable (fun ω ↦ truncateBefore (T m ω) (W ω)) :=
    Measurable.of_comap_le le_sup_right
  exact hT_pi.prodMk (measurable_pi_iff.mpr fun j ↦
    (measurable_recoverJumpFromTruncated j.1).comp (hT_pi.prodMk htrunc))

private lemma measurable_admJump_typePastSigma {Ω₀ YType : Type*} [MeasurableSpace YType]
    (x : ℝ) {Φ : YType → ℝ≥0 → Bool} (hΦ : Measurable (Function.uncurry Φ))
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (T : ℕ → Ω₀ → ℝ≥0) (Y : ℕ → Ω₀ → YType) (S Z : ℕ → Ω₀ → ℝ) (m : ℕ) :
    Measurable[ctrlTypePastSigma T Y S Z m]
      (fun ω ↦ (fun k ↦ T k ω, fun j : Fin m ↦
        ctrlJumpRec x Φ (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω)
          (ctrlPolicyAdmRec x Φ g (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω)
            (fun k ↦ Z k ω)) j.1)) := by
  rw [ctrlTypePastSigma_def]
  let : MeasurableSpace Ω₀ :=
    arrivalSigma T ⊔ (⨆ j : Fin m, MeasurableSpace.comap (S j.1) inferInstance) ⊔
      (⨆ j : Fin m, MeasurableSpace.comap (Y j.1) inferInstance) ⊔
      (⨆ j : Fin (m + 1), MeasurableSpace.comap (Z j.1) inferInstance)
  have hT : ∀ k, Measurable (T k) := fun k ↦
    (measurable_apply_arrivalSigma T k).mono
      ((le_sup_left.trans le_sup_left).trans le_sup_left) le_rfl
  have hS : ∀ k < m, Measurable (S k) := fun k hk ↦
    Measurable.of_comap_le
      ((le_iSup (fun j : Fin m ↦ MeasurableSpace.comap (S j.1) _) ⟨k, hk⟩).trans
        ((le_sup_right.trans le_sup_left).trans le_sup_left))
  have hY : ∀ k < m, Measurable (Y k) := fun k hk ↦
    Measurable.of_comap_le
      ((le_iSup (fun j : Fin m ↦ MeasurableSpace.comap (Y j.1) _) ⟨k, hk⟩).trans
        (le_sup_right.trans le_sup_left))
  have hZ : ∀ k ≤ m, Measurable (Z k) := fun k hk ↦
    Measurable.of_comap_le
      ((le_iSup (fun j : Fin (m + 1) ↦ MeasurableSpace.comap (Z j.1) _)
        ⟨k, Nat.lt_succ_of_le hk⟩).trans le_sup_right)
  have hJ : ∀ k < m, Measurable (fun ω ↦
      ctrlPolicyAdmRec x Φ g (fun i ↦ T i ω) (fun i ↦ Y i ω) (fun i ↦ S i ω)
        (fun i ↦ Z i ω) k) := fun k hk ↦
    measurable_ctrlPolicyAdmRec_of_prefix x hΦ hg hT
      (fun i hi ↦ hY i (hi.trans hk)) (fun i hi ↦ hS i (hi.trans hk))
      (fun i hi ↦ hZ i (hi.trans_lt hk).le)
  exact (measurable_pi_iff.mpr hT).prodMk (measurable_pi_iff.mpr fun j ↦
    measurable_ctrlJumpRec_of_prefix x hΦ (fun i _ ↦ hT i)
      (fun i hi ↦ hY i (Nat.lt_of_le_of_lt hi j.2))
      (fun i hi ↦ hS i (Nat.lt_of_le_of_lt hi j.2))
      (fun i hi ↦ hJ i (Nat.lt_of_le_of_lt hi j.2)))

private lemma measurable_recoveredProdY_randPastSigma {Ω₀ YType : Type*} [MeasurableSpace YType]
    (x : ℝ) (Φ : YType → ℝ≥0 → Bool) (T : ℕ → Ω₀ → ℝ≥0) (Y : ℕ → Ω₀ → YType)
    (S : ℕ → Ω₀ → ℝ) (J : ℕ → Ω₀ → Bool) (Z : ℕ → Ω₀ → ℝ) (m : ℕ) :
    Measurable[ctrlRandPastSigma x Φ T Y S J Z m]
      (fun ω ↦ ((fun k ↦ T k ω, fun j : Fin m ↦
        recoverJumpFromTruncated (fun k ↦ T k ω) (truncateBefore (T m ω)
          (workloadPath x (fun k ↦ T k ω) (ctrlJumpRec x Φ (fun k ↦ T k ω)
            (fun k ↦ Y k ω) (fun k ↦ S k ω) (fun k ↦ J k ω)))) j.1), Y m ω)) := by
  rw [ctrlRandPastSigma_def]
  let : MeasurableSpace Ω₀ :=
    arrivalSigma T ⊔
      MeasurableSpace.comap (fun ω ↦ truncateBefore (T m ω) (workloadPath x (fun k ↦ T k ω)
        (ctrlJumpRec x Φ (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω) (fun k ↦ J k ω))))
        inferInstance ⊔
      (⨆ j : Fin (m + 1), MeasurableSpace.comap (Y j.1) inferInstance) ⊔
      (⨆ j : Fin m, MeasurableSpace.comap (Z j.1) inferInstance)
  have h1 : Measurable (fun ω ↦ (fun k ↦ T k ω, fun j : Fin m ↦
      recoverJumpFromTruncated (fun k ↦ T k ω) (truncateBefore (T m ω)
        (workloadPath x (fun k ↦ T k ω) (ctrlJumpRec x Φ (fun k ↦ T k ω) (fun k ↦ Y k ω)
          (fun k ↦ S k ω) (fun k ↦ J k ω)))) j.1)) :=
    (measurable_recoveredJump_truncSigma T _ m).mono (le_sup_left.trans le_sup_left) le_rfl
  have h2 : Measurable (Y m) :=
    Measurable.of_comap_le ((le_iSup (fun j : Fin (m + 1) ↦ MeasurableSpace.comap (Y j.1) _)
      (Fin.last m)).trans (le_sup_right.trans le_sup_left))
  exact h1.prodMk h2

private lemma measurable_recoveredProdYZ_servicePastSigma {Ω₀ YType : Type*}
    [MeasurableSpace YType] (x : ℝ) (Φ : YType → ℝ≥0 → Bool) (T : ℕ → Ω₀ → ℝ≥0)
    (Y : ℕ → Ω₀ → YType) (S : ℕ → Ω₀ → ℝ) (J : ℕ → Ω₀ → Bool) (Z : ℕ → Ω₀ → ℝ) (m : ℕ) :
    Measurable[ctrlServicePastSigma x Φ T Y S J Z m]
      (fun ω ↦ (((fun k ↦ T k ω, fun j : Fin m ↦
        recoverJumpFromTruncated (fun k ↦ T k ω) (truncateBefore (T m ω)
          (workloadPath x (fun k ↦ T k ω) (ctrlJumpRec x Φ (fun k ↦ T k ω)
            (fun k ↦ Y k ω) (fun k ↦ S k ω) (fun k ↦ J k ω)))) j.1), Y m ω),
        Z m ω)) := by
  rw [ctrlServicePastSigma_def]
  let : MeasurableSpace Ω₀ :=
    arrivalSigma T ⊔
      MeasurableSpace.comap (fun ω ↦ truncateBefore (T m ω) (workloadPath x (fun k ↦ T k ω)
        (ctrlJumpRec x Φ (fun k ↦ T k ω) (fun k ↦ Y k ω) (fun k ↦ S k ω) (fun k ↦ J k ω))))
        inferInstance ⊔
      (⨆ j : Fin (m + 1), MeasurableSpace.comap (Y j.1) inferInstance) ⊔
      (⨆ j : Fin (m + 1), MeasurableSpace.comap (Z j.1) inferInstance)
  have h1 : Measurable (fun ω ↦ (fun k ↦ T k ω, fun j : Fin m ↦
      recoverJumpFromTruncated (fun k ↦ T k ω) (truncateBefore (T m ω)
        (workloadPath x (fun k ↦ T k ω) (ctrlJumpRec x Φ (fun k ↦ T k ω) (fun k ↦ Y k ω)
          (fun k ↦ S k ω) (fun k ↦ J k ω)))) j.1)) :=
    (measurable_recoveredJump_truncSigma T _ m).mono (le_sup_left.trans le_sup_left) le_rfl
  have h2 : Measurable (Y m) :=
    Measurable.of_comap_le ((le_iSup (fun j : Fin (m + 1) ↦ MeasurableSpace.comap (Y j.1) _)
      (Fin.last m)).trans (le_sup_right.trans le_sup_left))
  have h3 : Measurable (Z m) :=
    Measurable.of_comap_le ((le_iSup (fun j : Fin (m + 1) ↦ MeasurableSpace.comap (Z j.1) _)
      (Fin.last m)).trans le_sup_right)
  exact (h1.prodMk h2).prodMk h3

/-! ### Part 4: `ControlledModel` Jump-Prefix State and $m$-Step Law Induction -/

namespace ControlledModel

variable {Ω' : Type*} [MeasurableSpace Ω']
  {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ} {Φ : YType → ℝ≥0 → Bool} {x : ℝ}

/-- Full arrival sequence paired with the first $m$ controlled workload jumps
$(\hat{\mathcal{T}}(\omega), (\hat{u}_0(\omega), \dots, \hat{u}_{m-1}(\omega)))$. -/
def jumpPrefixState (C : ControlledModel Ω' YType H Ψ Φ x) (m : ℕ) (ω : Ω') :
    (ℕ → ℝ≥0) × (Fin m → ℝ) :=
  (fun k ↦ C.T k ω, fun j : Fin m ↦ C.jump j.1 ω)

theorem jumpPrefixState_def (C : ControlledModel Ω' YType H Ψ Φ x) (m : ℕ) (ω : Ω') :
    C.jumpPrefixState m ω = (fun k ↦ C.T k ω, fun j : Fin m ↦ C.jump j.1 ω) := by rfl

@[simp, grind =] theorem jumpPrefixState_apply (C : ControlledModel Ω' YType H Ψ Φ x) (m : ℕ)
    (ω : Ω') :
    C.jumpPrefixState m ω = (fun k ↦ C.T k ω, fun j : Fin m ↦ C.jump j.1 ω) := by rfl

@[fun_prop] theorem measurable_jumpPrefixState (C : ControlledModel Ω' YType H Ψ Φ x) (m : ℕ) :
    Measurable (C.jumpPrefixState m) :=
  (measurable_pi_iff.mpr C.hT_meas).prodMk (measurable_pi_iff.mpr fun j ↦ C.measurable_jump j.1)

/-- Version of `jumpPrefixState` reconstructed directly from $\hat{\mathcal{T}}$ and the
pre-arrival truncated path $\hat{W}^x_{[0, \hat{T}_m)}$ via `recoverJumpFromTruncated`. -/
noncomputable def recoveredJumpPrefixState (C : ControlledModel Ω' YType H Ψ Φ x) (m : ℕ)
    (ω : Ω') : (ℕ → ℝ≥0) × (Fin m → ℝ) :=
  (fun k ↦ C.T k ω, fun j : Fin m ↦
    recoverJumpFromTruncated (fun k ↦ C.T k ω) (truncateBefore (C.T m ω) (C.workload ω)) j.1)

theorem recoveredJumpPrefixState_def (C : ControlledModel Ω' YType H Ψ Φ x) (m : ℕ) (ω : Ω') :
    C.recoveredJumpPrefixState m ω =
      (fun k ↦ C.T k ω, fun j : Fin m ↦
        recoverJumpFromTruncated (fun k ↦ C.T k ω)
          (truncateBefore (C.T m ω) (C.workload ω)) j.1) := by rfl

@[simp, grind =] theorem recoveredJumpPrefixState_apply (C : ControlledModel Ω' YType H Ψ Φ x)
    (m : ℕ) (ω : Ω') :
    C.recoveredJumpPrefixState m ω =
      (fun k ↦ C.T k ω, fun j : Fin m ↦
        recoverJumpFromTruncated (fun k ↦ C.T k ω)
          (truncateBefore (C.T m ω) (C.workload ω)) j.1) := by rfl

@[fun_prop] theorem measurable_recoveredJumpPrefixState
    (C : ControlledModel Ω' YType H Ψ Φ x) (m : ℕ) :
    Measurable (C.recoveredJumpPrefixState m) := by
  have hT_pi : Measurable (fun ω k ↦ C.T k ω) := measurable_pi_iff.mpr C.hT_meas
  have htrunc : Measurable (fun ω ↦ truncateBefore (C.T m ω) (C.workload ω)) :=
    measurable_uncurry_truncateBefore.comp ((C.hT_meas m).prodMk C.measurable_workload)
  exact hT_pi.prodMk (measurable_pi_iff.mpr fun j ↦
    (measurable_recoverJumpFromTruncated j.1).comp (hT_pi.prodMk htrunc))

/-- On every sample point with a valid arrival sequence, `recoveredJumpPrefixState` coincides
with `jumpPrefixState`. -/
theorem recoveredJumpPrefixState_eq_of_valid (C : ControlledModel Ω' YType H Ψ Φ x) (m : ℕ)
    {ω : Ω'} (hτ : IsValidArrivalSeq (fun k ↦ C.T k ω)) :
    C.recoveredJumpPrefixState m ω = C.jumpPrefixState m ω := by
  simp only [recoveredJumpPrefixState_apply, jumpPrefixState_apply]
  refine Prod.ext rfl (funext fun j ↦ ?_)
  dsimp only
  rw [recoverJumpFromTruncated_apply, workload_apply]
  exact truncateBefore_workloadPath_jump_at_arrival C.hx.le hτ (C.jump_nonneg · ω) j.2

/-- Almost surely under `C.P`, `recoveredJumpPrefixState` equals `jumpPrefixState`. -/
theorem recoveredJumpPrefixState_ae_eq (C : ControlledModel Ω' YType H Ψ Φ x) (m : ℕ) :
    C.recoveredJumpPrefixState m =ᵐ[C.P] C.jumpPrefixState m :=
  C.hT_valid.mono fun _ hτ ↦ C.recoveredJumpPrefixState_eq_of_valid m hτ

/-- `recoveredJumpPrefixState` is measurable with respect to
$\sigma(\hat{\mathcal{T}}, \hat{W}^x_{[0, \hat{T}_m)})$. -/
theorem measurable_recoveredJumpPrefixState_truncSigma
    (C : ControlledModel Ω' YType H Ψ Φ x) (m : ℕ) :
    Measurable[arrivalSigma C.T ⊔
      MeasurableSpace.comap (fun ω ↦ truncateBefore (C.T m ω) (C.workload ω)) inferInstance]
      (C.recoveredJumpPrefixState m) :=
  measurable_recoveredJump_truncSigma C.T C.workload m

/-- Policy-driven version of `jumpPrefixState` computed from `ctrlPolicyAdmRec x Φ g`. -/
noncomputable def admJumpPrefixState (C : ControlledModel Ω' YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (m : ℕ) (ω : Ω') :
    (ℕ → ℝ≥0) × (Fin m → ℝ) :=
  (fun k ↦ C.T k ω, fun j : Fin m ↦
    ctrlJumpRec x Φ (fun k ↦ C.T k ω) (fun k ↦ C.Y k ω) (fun k ↦ C.S k ω)
      (ctrlPolicyAdmRec x Φ g (fun k ↦ C.T k ω) (fun k ↦ C.Y k ω) (fun k ↦ C.S k ω)
        (fun k ↦ C.Z k ω)) j.1)

theorem admJumpPrefixState_def (C : ControlledModel Ω' YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) (m : ℕ) (ω : Ω') :
    C.admJumpPrefixState g m ω =
      (fun k ↦ C.T k ω, fun j : Fin m ↦
        ctrlJumpRec x Φ (fun k ↦ C.T k ω) (fun k ↦ C.Y k ω) (fun k ↦ C.S k ω)
          (ctrlPolicyAdmRec x Φ g (fun k ↦ C.T k ω) (fun k ↦ C.Y k ω) (fun k ↦ C.S k ω)
            (fun k ↦ C.Z k ω)) j.1) := by rfl

@[fun_prop] theorem measurable_admJumpPrefixState (C : ControlledModel Ω' YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n)) (m : ℕ) :
    Measurable (C.admJumpPrefixState g m) := by
  have hJ : ∀ k, Measurable (fun ω ↦
      ctrlPolicyAdmRec x Φ g (fun i ↦ C.T i ω) (fun i ↦ C.Y i ω) (fun i ↦ C.S i ω)
        (fun i ↦ C.Z i ω) k) := fun k ↦
    measurable_ctrlPolicyAdmRec_of_prefix x C.hΦ hg C.hT_meas
      (fun i _ ↦ C.hY_meas i) (fun i _ ↦ C.hS_meas i) (fun i _ ↦ C.hZ_meas i)
  exact (measurable_pi_iff.mpr C.hT_meas).prodMk (measurable_pi_iff.mpr fun j ↦
    measurable_ctrlJumpRec_of_prefix x C.hΦ (fun i _ ↦ C.hT_meas i)
      (fun i _ ↦ C.hY_meas i) (fun i _ ↦ C.hS_meas i) (fun i _ ↦ hJ i))

/-- `admJumpPrefixState` is measurable with respect to `ctrlTypePastSigma C.T C.Y C.S C.Z m`. -/
theorem measurable_admJumpPrefixState_ctrlTypePastSigma (C : ControlledModel Ω' YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n)) (m : ℕ) :
    Measurable[ctrlTypePastSigma C.T C.Y C.S C.Z m] (C.admJumpPrefixState g m) :=
  measurable_admJump_typePastSigma x C.hΦ hg C.T C.Y C.S C.Z m

/-- At any sample point $\omega$ where $\hat{J}_k(\omega) = g_k(\dots)$ holds for all $k \le n$,
$\hat{J}_n(\omega)$ coincides with `ctrlPolicyAdmRec`. -/
theorem eq_ctrlPolicyAdmRec_of_forall (C : ControlledModel Ω' YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool) {ω : Ω'} {n : ℕ}
    (hJ : ∀ k ≤ n, C.J k ω =
      g k ((fun i ↦ C.T i ω), truncateBefore (C.T k ω) (C.workload ω), C.Z k ω)) :
    C.J n ω = ctrlPolicyAdmRec x Φ g (fun i ↦ C.T i ω) (fun i ↦ C.Y i ω)
      (fun i ↦ C.S i ω) (fun i ↦ C.Z i ω) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let τ : ℕ → ℝ≥0 := fun i ↦ C.T i ω
    let y : ℕ → YType := fun i ↦ C.Y i ω
    let s : ℕ → ℝ := fun i ↦ C.S i ω
    let z : ℕ → ℝ := fun i ↦ C.Z i ω
    let jAdm := ctrlPolicyAdmRec x Φ g τ y s z
    have hprev : ∀ k < n, C.J k ω = jAdm k := fun k hk ↦
      ih k hk fun l hl ↦ hJ l (hl.trans hk.le)
    have htrunc : truncateBefore (τ n) (C.workload ω) =
        truncateBefore (τ n) (workloadPath x τ (ctrlJumpRec x Φ τ y s jAdm)) := by
      rw [workload_apply,
        show (fun k ↦ C.jump k ω) = ctrlJumpRec x Φ τ y s (fun i ↦ C.J i ω) from
          funext fun k ↦ C.jump_def k ω,
        truncateBefore_workloadPath_eq_truncatedWorkloadFromPrefix x τ
          (ctrlJumpRec_nonneg x Φ τ y s _) n,
        truncateBefore_workloadPath_eq_truncatedWorkloadFromPrefix x τ
          (ctrlJumpRec_nonneg x Φ τ y s jAdm) n]
      refine congrArg (fun uPrev : Fin n → ℝ ↦
        truncatedWorkloadFromPrefix x n (τ, uPrev)) (funext fun k ↦ ?_)
      exact ctrlJumpRec_congr x Φ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        fun l hl ↦ hprev l (Nat.lt_of_le_of_lt hl k.2)
    change C.J n ω = jAdm n
    rw [hJ n le_rfl]
    change g n (τ, truncateBefore (τ n) (C.workload ω), z n) = jAdm n
    rw [htrunc]
    exact (ctrlPolicyAdmRec_eq x Φ g τ y s z n).symm

theorem admJumpPrefixState_ae_eq (C : ControlledModel Ω' YType H Ψ Φ x)
    (g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool)
    (hJ : ∀ n, ∀ᵐ ω ∂C.P, C.J n ω =
      g n ((fun k ↦ C.T k ω), truncateBefore (C.T n ω) (C.workload ω), C.Z n ω))
    (m : ℕ) :
    C.admJumpPrefixState g m =ᵐ[C.P] C.jumpPrefixState m := by
  refine (ae_all_iff.mpr hJ).mono fun ω hω ↦ ?_
  simp only [admJumpPrefixState_def, jumpPrefixState_apply]
  refine Prod.ext rfl (funext fun j ↦ ?_)
  dsimp only
  rw [C.jump_def j.1 ω]
  exact ctrlJumpRec_congr x Φ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun k hk ↦
    (C.eq_ctrlPolicyAdmRec_of_forall g (n := k) fun l _ ↦ hω l).symm

/-- Exact one-step recurrence for `jumpPrefixState (m + 1)` at any $\omega$ satisfying the
step-$m$ policy equation. -/
theorem jumpPrefixState_succ_eq_of_policyAt (C : ControlledModel Ω' YType H Ψ Φ x)
    {g_m : ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} {m : ℕ} {ω : Ω'}
    (hJm : C.J m ω =
      g_m ((fun k ↦ C.T k ω), truncateBefore (C.T m ω) (C.workload ω), C.Z m ω)) :
    C.jumpPrefixState (m + 1) ω =
      nextJumpPrefixState x Φ g_m m (((C.jumpPrefixState m ω, C.Y m ω), C.Z m ω), C.S m ω) := by
  refine Prod.ext rfl (funext fun j ↦ ?_)
  rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl
  · simp [nextJumpPrefixState_def, jumpPrefixState_apply]
  · simp only [Fin.val_last, nextJumpPrefixState_def, Fin.snoc_last, jumpPrefixState_apply]
    let τ : ℕ → ℝ≥0 := fun k ↦ C.T k ω
    have hpre : preJumpWorkload x τ (fun k ↦ C.jump k ω) m =
        preJumpWorkload x τ (padJumpPrefix m (fun k : Fin m ↦ C.jump k.1 ω)) m :=
      preJumpWorkload_congr x (fun _ _ ↦ rfl) fun k hk ↦
        (padJumpPrefix_of_lt (fun i : Fin m ↦ C.jump i.1 ω) hk).symm
    have hjoin : C.joinDec m ω =
        Φ (C.Y m ω) (Real.toNNReal (preJumpWorkload x τ
          (padJumpPrefix m (fun k : Fin m ↦ C.jump k.1 ω)) m)) := by
      rw [C.joinDec_apply, ctrlJoinRec_eq,
        show ctrlJumpRec x Φ τ (fun k ↦ C.Y k ω) (fun k ↦ C.S k ω)
          (fun k ↦ C.J k ω) = fun k ↦ C.jump k ω from funext fun k ↦ (C.jump_def k ω).symm,
        hpre]
    have htrunc : truncateBefore (C.T m ω) (C.workload ω) =
        truncatedWorkloadFromPrefix x m (τ, fun k : Fin m ↦ C.jump k.1 ω) := by
      rw [C.workload_apply]
      exact truncateBefore_workloadPath_eq_truncatedWorkloadFromPrefix x τ (C.jump_nonneg · ω) m
    rw [C.jump_apply, hjoin, hJm, htrunc]

private lemma isProbabilityMeasure_of_forall_kernel_eq
    (C : ControlledModel Ω' YType H Ψ Φ x) {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀) :
    IsProbabilityMeasure Ψ₀ := by
  have hne : Nonempty YType := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := C.hH
    exact IsProbabilityMeasure.ne_zero H (Measure.eq_zero_of_isEmpty H)
  rcases hne with ⟨y₀⟩
  have := C.hΨ
  simpa [hΨ₀ y₀] using (inferInstance : IsProbabilityMeasure (Ψ y₀))

/-- Step-$m$ joint law of `(jumpPrefixState m, Y m)` under Assumption **(Â1)**. -/
theorem map_jumpPrefixState_prod_Y (C : ControlledModel Ω' YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ : ∀ n, ∀ᵐ ω ∂C.P, C.J n ω =
      g n ((fun k ↦ C.T k ω), truncateBefore (C.T n ω) (C.workload ω), C.Z n ω))
    (m : ℕ) :
    C.P.map (fun ω ↦ (C.jumpPrefixState m ω, C.Y m ω)) =
      (C.P.map (C.jumpPrefixState m)).prod H := by
  have := C.instIsProbabilityMeasure
  have := C.hH
  have hae := C.admJumpPrefixState_ae_eq g hJ m
  have hprod : C.P.map (fun ω ↦ (C.admJumpPrefixState g m ω, C.Y m ω)) =
      (C.P.map (C.admJumpPrefixState g m)).prod H :=
    measure_map_prod_eq_prod (C.measurable_admJumpPrefixState hg m) (C.hY_meas m)
      fun EA hEA EB hEB ↦ C.hA1 m
        ((C.measurable_admJumpPrefixState_ctrlTypePastSigma hg m) hEA) hEB
  rw [← Measure.map_congr (hae.mono fun ω h ↦ congrArg (fun a ↦ (a, C.Y m ω)) h), hprod,
    Measure.map_congr hae]

/-- Step-$m$ joint law of `((jumpPrefixState m, Y m), Z m)` under **(Â1)** and **(Â4)**. -/
theorem map_jumpPrefixState_prod_Y_Z (C : ControlledModel Ω' YType H Ψ Φ x)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ : ∀ n, ∀ᵐ ω ∂C.P, C.J n ω =
      g n ((fun k ↦ C.T k ω), truncateBefore (C.T n ω) (C.workload ω), C.Z n ω))
    (m : ℕ) :
    C.P.map (fun ω ↦ ((C.jumpPrefixState m ω, C.Y m ω), C.Z m ω)) =
      ((C.P.map (C.jumpPrefixState m)).prod H).prod (TauCeti.Probability.uniformMeasure 0 1) := by
  have := C.instIsProbabilityMeasure
  let X' : Ω' → ((ℕ → ℝ≥0) × (Fin m → ℝ)) × YType :=
    fun ω ↦ (C.recoveredJumpPrefixState m ω, C.Y m ω)
  have hX'_meas : Measurable X' := (C.measurable_recoveredJumpPrefixState m).prodMk (C.hY_meas m)
  have hX'_rand : Measurable[ctrlRandPastSigma x Φ C.T C.Y C.S C.J C.Z m] X' := by
    have haux := measurable_recoveredProdY_randPastSigma x Φ C.T C.Y C.S C.J C.Z m
    have heq : (fun ω ↦ ((fun k ↦ C.T k ω, fun j : Fin m ↦
        recoverJumpFromTruncated (fun k ↦ C.T k ω) (truncateBefore (C.T m ω)
          (workloadPath x (fun k ↦ C.T k ω) (ctrlJumpRec x Φ (fun k ↦ C.T k ω)
            (fun k ↦ C.Y k ω) (fun k ↦ C.S k ω) (fun k ↦ C.J k ω)))) j.1), C.Y m ω)) = X' :=
      funext fun ω ↦ by
        simp only [X', recoveredJumpPrefixState_apply, workload_apply]
        have hj : (fun k ↦ C.jump k ω) = ctrlJumpRec x Φ (fun k ↦ C.T k ω)
            (fun k ↦ C.Y k ω) (fun k ↦ C.S k ω) (fun k ↦ C.J k ω) := funext fun k ↦ C.jump_def k ω
        rw [hj]
    rwa [heq] at haux
  have hae : X' =ᵐ[C.P] fun ω ↦ (C.jumpPrefixState m ω, C.Y m ω) :=
    (C.recoveredJumpPrefixState_ae_eq m).mono fun ω h ↦ congrArg (fun a ↦ (a, C.Y m ω)) h
  have hprod : C.P.map (fun ω ↦ (X' ω, C.Z m ω)) =
      (C.P.map X').prod (TauCeti.Probability.uniformMeasure 0 1) :=
    measure_map_prod_eq_prod hX'_meas (C.hZ_meas m) fun EA hEA EB hEB ↦
      C.hA4 m (hX'_rand hEA) hEB
  rw [← Measure.map_congr (hae.mono fun ω h ↦ congrArg (fun a ↦ (a, C.Z m ω)) h), hprod,
    Measure.map_congr hae, C.map_jumpPrefixState_prod_Y hg hJ m]

/-- Step-$m$ joint law of `(((jumpPrefixState m, Y m), Z m), S m)` under **(Â1)**, **(Â3)**,
**(Â4)**, and Property **(P2)** (`∀ y, Ψ y = Ψ₀`). -/
theorem map_jumpPrefixState_prod_Y_Z_S (C : ControlledModel Ω' YType H Ψ Φ x)
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ : ∀ n, ∀ᵐ ω ∂C.P, C.J n ω =
      g n ((fun k ↦ C.T k ω), truncateBefore (C.T n ω) (C.workload ω), C.Z n ω))
    (m : ℕ) :
    C.P.map (fun ω ↦ (((C.jumpPrefixState m ω, C.Y m ω), C.Z m ω), C.S m ω)) =
      (((C.P.map (C.jumpPrefixState m)).prod H).prod
        (TauCeti.Probability.uniformMeasure 0 1)).prod Ψ₀ := by
  have := C.instIsProbabilityMeasure
  have : IsProbabilityMeasure Ψ₀ := C.isProbabilityMeasure_of_forall_kernel_eq hΨ₀
  let X' : Ω' → (((ℕ → ℝ≥0) × (Fin m → ℝ)) × YType) × ℝ :=
    fun ω ↦ ((C.recoveredJumpPrefixState m ω, C.Y m ω), C.Z m ω)
  have hX'_meas : Measurable X' :=
    ((C.measurable_recoveredJumpPrefixState m).prodMk (C.hY_meas m)).prodMk (C.hZ_meas m)
  have hX'_svc : Measurable[ctrlServicePastSigma x Φ C.T C.Y C.S C.J C.Z m] X' := by
    have haux := measurable_recoveredProdYZ_servicePastSigma x Φ C.T C.Y C.S C.J C.Z m
    have heq : (fun ω ↦ (((fun k ↦ C.T k ω, fun j : Fin m ↦
        recoverJumpFromTruncated (fun k ↦ C.T k ω) (truncateBefore (C.T m ω)
          (workloadPath x (fun k ↦ C.T k ω) (ctrlJumpRec x Φ (fun k ↦ C.T k ω)
            (fun k ↦ C.Y k ω) (fun k ↦ C.S k ω) (fun k ↦ C.J k ω)))) j.1), C.Y m ω),
        C.Z m ω)) = X' :=
      funext fun ω ↦ by
        simp only [X', recoveredJumpPrefixState_apply, workload_apply]
        have hj : (fun k ↦ C.jump k ω) = ctrlJumpRec x Φ (fun k ↦ C.T k ω)
            (fun k ↦ C.Y k ω) (fun k ↦ C.S k ω) (fun k ↦ C.J k ω) := funext fun k ↦ C.jump_def k ω
        rw [hj]
    rwa [heq] at haux
  have hae : X' =ᵐ[C.P] fun ω ↦ ((C.jumpPrefixState m ω, C.Y m ω), C.Z m ω) :=
    (C.recoveredJumpPrefixState_ae_eq m).mono fun ω h ↦
      congrArg (fun a ↦ ((a, C.Y m ω), C.Z m ω)) h
  have hprod : C.P.map (fun ω ↦ (X' ω, C.S m ω)) = (C.P.map X').prod Ψ₀ :=
    measure_map_prod_eq_prod hX'_meas (C.hS_meas m) fun EA hEA EB hEB ↦ by
      rw [C.hA3 m (hX'_svc hEA) hEB]
      simp_rw [hΨ₀]
      rw [setLIntegral_const, mul_comm]
  rw [← Measure.map_congr (hae.mono fun ω h ↦ congrArg (fun a ↦ (a, C.S m ω)) h), hprod,
    Measure.map_congr hae, C.map_jumpPrefixState_prod_Y_Z hg hJ m]

/-- One-step pushforward law recursion for `jumpPrefixState (m + 1)` under Property **(P2)**. -/
theorem map_jumpPrefixState_succ (C : ControlledModel Ω' YType H Ψ Φ x)
    {Ψ₀ : Measure ℝ} (hΨ₀ : ∀ y : YType, Ψ y = Ψ₀)
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ : ∀ n, ∀ᵐ ω ∂C.P, C.J n ω =
      g n ((fun k ↦ C.T k ω), truncateBefore (C.T n ω) (C.workload ω), C.Z n ω))
    (m : ℕ) :
    C.P.map (C.jumpPrefixState (m + 1)) =
      ((((C.P.map (C.jumpPrefixState m)).prod H).prod
        (TauCeti.Probability.uniformMeasure 0 1)).prod Ψ₀).map
        (nextJumpPrefixState x Φ (g m) m) := by
  have hstep : C.jumpPrefixState (m + 1) =ᵐ[C.P] fun ω ↦
      nextJumpPrefixState x Φ (g m) m (((C.jumpPrefixState m ω, C.Y m ω), C.Z m ω), C.S m ω) :=
    (hJ m).mono fun _ hω ↦ C.jumpPrefixState_succ_eq_of_policyAt hω
  have hjoint : Measurable (fun ω ↦
      (((C.jumpPrefixState m ω, C.Y m ω), C.Z m ω), C.S m ω)) :=
    (((C.measurable_jumpPrefixState m).prodMk (C.hY_meas m)).prodMk (C.hZ_meas m)).prodMk
      (C.hS_meas m)
  rw [Measure.map_congr hstep]
  change C.P.map ((nextJumpPrefixState x Φ (g m) m) ∘
    fun ω ↦ (((C.jumpPrefixState m ω, C.Y m ω), C.Z m ω), C.S m ω)) = _
  rw [← Measure.map_map (measurable_nextJumpPrefixState x C.hΦ (hg m) m) hjoint,
    C.map_jumpPrefixState_prod_Y_Z_S hΨ₀ hg hJ m]

/-- Under Property **(P2)**, any two `ControlledModel`s with identical arrival-epoch laws and
almost-surely matching policy $g$ have identical `jumpPrefixState m` laws for all $m$. -/
theorem map_jumpPrefixState_eq_of_ae_samePolicy {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (C₁ : ControlledModel Ω₁ YType H Ψ Φ x)
    (C₂ : ControlledModel Ω₂ YType H Ψ Φ x) (hP2 : IsTypeIndepKernel Ψ)
    (hT : C₁.P.map (fun ω n ↦ C₁.T n ω) = C₂.P.map (fun ω n ↦ C₂.T n ω))
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ₁ : ∀ n, ∀ᵐ ω ∂C₁.P, C₁.J n ω =
      g n ((fun k ↦ C₁.T k ω), truncateBefore (C₁.T n ω) (C₁.workload ω), C₁.Z n ω))
    (hJ₂ : ∀ n, ∀ᵐ ω ∂C₂.P, C₂.J n ω =
      g n ((fun k ↦ C₂.T k ω), truncateBefore (C₂.T n ω) (C₂.workload ω), C₂.Z n ω))
    (m : ℕ) :
    C₁.P.map (C₁.jumpPrefixState m) = C₂.P.map (C₂.jumpPrefixState m) := by
  rcases isTypeIndepKernel_iff.mp hP2 with ⟨Ψ₀, hΨ₀⟩
  induction m with
  | zero =>
    have h0 : Measurable (fun τ : ℕ → ℝ≥0 ↦ (τ, (Fin.elim0 : Fin 0 → ℝ))) :=
      measurable_id.prodMk (measurable_pi_iff.mpr fun j ↦ j.elim0)
    have heq₁ : C₁.jumpPrefixState 0 = (fun τ ↦ (τ, Fin.elim0)) ∘ (fun ω n ↦ C₁.T n ω) :=
      funext fun _ ↦ Prod.ext rfl (funext fun j ↦ j.elim0)
    have heq₂ : C₂.jumpPrefixState 0 = (fun τ ↦ (τ, Fin.elim0)) ∘ (fun ω n ↦ C₂.T n ω) :=
      funext fun _ ↦ Prod.ext rfl (funext fun j ↦ j.elim0)
    rw [heq₁, heq₂, ← Measure.map_map h0 (measurable_pi_iff.mpr C₁.hT_meas),
      ← Measure.map_map h0 (measurable_pi_iff.mpr C₂.hT_meas), hT]
  | succ m ih =>
    rw [C₁.map_jumpPrefixState_succ hΨ₀ hg hJ₁ m, C₂.map_jumpPrefixState_succ hΨ₀ hg hJ₂ m, ih]

/-- Pointwise-policy specialization of `map_jumpPrefixState_eq_of_ae_samePolicy`. -/
theorem map_jumpPrefixState_eq_of_samePolicy {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (C₁ : ControlledModel Ω₁ YType H Ψ Φ x)
    (C₂ : ControlledModel Ω₂ YType H Ψ Φ x) (hP2 : IsTypeIndepKernel Ψ)
    (hT : C₁.P.map (fun ω n ↦ C₁.T n ω) = C₂.P.map (fun ω n ↦ C₂.T n ω))
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ₁ : ∀ n ω, C₁.J n ω =
      g n ((fun k ↦ C₁.T k ω), truncateBefore (C₁.T n ω) (C₁.workload ω), C₁.Z n ω))
    (hJ₂ : ∀ n ω, C₂.J n ω =
      g n ((fun k ↦ C₂.T k ω), truncateBefore (C₂.T n ω) (C₂.workload ω), C₂.Z n ω))
    (m : ℕ) :
    C₁.P.map (C₁.jumpPrefixState m) = C₂.P.map (C₂.jumpPrefixState m) :=
  C₁.map_jumpPrefixState_eq_of_ae_samePolicy C₂ hP2 hT hg
    (fun n ↦ Filter.Eventually.of_forall (hJ₁ n))
    (fun n ↦ Filter.Eventually.of_forall (hJ₂ n)) m

end ControlledModel

/-! ### Part 5: Finite-Dimensional Marginals and Skorokhod Path-Law Identification -/

/-- Deterministic evaluation of the truncated workload at a finite time tuple
$t : \mathrm{Fin}\,r \to \mathbb{R}_{\ge 0}$ from `jumpPrefixState m`. -/
noncomputable def evalFromJumpPrefix (x : ℝ) (m : ℕ) {r : ℕ} (t : Fin r → ℝ≥0)
    (p : (ℕ → ℝ≥0) × (Fin m → ℝ)) : Fin r → ℝ :=
  fun l ↦ truncatedWorkloadFromPrefix x m p (t l)

theorem evalFromJumpPrefix_def (x : ℝ) (m : ℕ) {r : ℕ} (t : Fin r → ℝ≥0)
    (p : (ℕ → ℝ≥0) × (Fin m → ℝ)) :
    evalFromJumpPrefix x m t p = fun l ↦ truncatedWorkloadFromPrefix x m p (t l) := by rfl

@[simp, grind =] theorem evalFromJumpPrefix_apply (x : ℝ) (m : ℕ) {r : ℕ} (t : Fin r → ℝ≥0)
    (p : (ℕ → ℝ≥0) × (Fin m → ℝ)) (l : Fin r) :
    evalFromJumpPrefix x m t p l = truncatedWorkloadFromPrefix x m p (t l) := by rfl

@[fun_prop] theorem measurable_evalFromJumpPrefix (x : ℝ) (m : ℕ) {r : ℕ} (t : Fin r → ℝ≥0) :
    Measurable (evalFromJumpPrefix x m t) :=
  measurable_pi_iff.mpr fun l ↦
    (SkorokhodSpace.measurable_eval (t l)).comp (measurable_truncatedWorkloadFromPrefix x m)

namespace ControlledModel

variable {Ω' : Type*} [MeasurableSpace Ω']
  {YType : Type*} [TopologicalSpace YType] [MeasurableSpace YType] [BorelSpace YType]
  {H : Measure YType} {Ψ : ProbabilityTheory.Kernel YType ℝ} {Φ : YType → ℝ≥0 → Bool} {x : ℝ}

/-- Whenever $\sup_l t_l < \hat{T}_m(\omega)$, `evalFromJumpPrefix` recovers the exact
finite-dimensional evaluation $(\hat{W}^x_{t_l}(\omega))_{l \in \mathrm{Fin}\,r}$. -/
theorem evalFromJumpPrefix_eq_of_sup_lt (C : ControlledModel Ω' YType H Ψ Φ x) (m : ℕ) {r : ℕ}
    (t : Fin r → ℝ≥0) {ω : Ω'} (ht : Finset.univ.sup t < C.T m ω) :
    evalFromJumpPrefix x m t (C.jumpPrefixState m ω) = fun l ↦ C.workload ω (t l) := by
  ext l
  rw [evalFromJumpPrefix_apply, jumpPrefixState_apply,
    ← truncateBefore_workloadPath_eq_truncatedWorkloadFromPrefix x _ (C.jump_nonneg · ω) m,
    ← C.workload_apply,
    truncateBefore_apply_of_lt _ ((Finset.le_sup (Finset.mem_univ l)).trans_lt ht)]

/-- Non-explosion of arrival epochs implies $\hat{\mathbb{P}}(\hat{T}_m \le b) \to 0$ as
$m \to \infty$ for every horizon $b \in \mathbb{R}_{\ge 0}$. -/
theorem tendsto_measure_arrival_le_zero (C : ControlledModel Ω' YType H Ψ Φ x) (b : ℝ≥0) :
    Tendsto (fun m : ℕ ↦ C.P {ω | C.T m ω ≤ b}) atTop (𝓝 0) := by
  have := C.instIsProbabilityMeasure
  let V : Set Ω' := {ω | IsValidArrivalSeq (fun k ↦ C.T k ω)}
  have hV_meas : MeasurableSet V :=
    arrivalSigma_le C.hT_meas _ (measurableSet_isValidArrivalSeq_arrivalSigma C.T)
  have hVc_zero : C.P Vᶜ = 0 := ae_iff.mp C.hT_valid
  let A : ℕ → Set Ω' := fun m ↦ V ∩ {ω | C.T m ω ≤ b}
  have hA_meas : ∀ m, NullMeasurableSet (A m) C.P := fun m ↦
    (hV_meas.inter (measurableSet_le (C.hT_meas m) measurable_const)).nullMeasurableSet
  have hA_anti : Antitone A := fun m₁ m₂ hm ω hω ↦
    ⟨hω.1, (hω.1.strictMono.monotone hm).trans hω.2⟩
  have hA_inter : (⋂ m : ℕ, A m) = ∅ := by
    ext ω; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hω : ω ∈ V
    · rcases hω.exists_gt b with ⟨N, hN⟩
      exact ⟨N, fun hAN ↦ not_le_of_gt hN hAN.2⟩
    · exact ⟨0, fun hA0 ↦ hω hA0.1⟩
  have hA_tendsto : Tendsto (fun m ↦ C.P (A m)) atTop (𝓝 0) := by
    simpa [Function.comp_def, hA_inter] using
      tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top C.P (A 0)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA_tendsto
    (fun _ ↦ zero_le) fun m ↦ ?_
  calc C.P {ω | C.T m ω ≤ b}
      ≤ C.P (A m ∪ Vᶜ) := measure_mono fun ω hω ↦ by
        by_cases hV : ω ∈ V <;> [exact Or.inl ⟨hV, hω⟩; exact Or.inr hV]
    _ ≤ C.P (A m) + C.P Vᶜ := measure_union_le _ _
    _ = C.P (A m) := by rw [hVc_zero, add_zero]

private lemma measure_fin_eval_le_of_jumpPrefix_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (C₁ : ControlledModel Ω₁ YType H Ψ Φ x)
    (C₂ : ControlledModel Ω₂ YType H Ψ Φ x)
    (hjump : ∀ m : ℕ, C₁.P.map (C₁.jumpPrefixState m) = C₂.P.map (C₂.jumpPrefixState m))
    {r : ℕ} (t : Fin r → ℝ≥0) {E : Set (Fin r → ℝ)} (hE : MeasurableSet E) :
    C₁.P ((fun ω l ↦ C₁.workload ω (t l)) ⁻¹' E) ≤
      C₂.P ((fun ω l ↦ C₂.workload ω (t l)) ⁻¹' E) := by
  let b : ℝ≥0 := Finset.univ.sup t
  let F₁ : Ω₁ → Fin r → ℝ := fun ω l ↦ C₁.workload ω (t l)
  let F₂ : Ω₂ → Fin r → ℝ := fun ω l ↦ C₂.workload ω (t l)
  have hbound : ∀ m : ℕ, C₁.P (F₁ ⁻¹' E) ≤
      C₂.P (F₂ ⁻¹' E) + (C₂.P {ω | C₂.T m ω ≤ b} + C₁.P {ω | C₁.T m ω ≤ b}) := fun m ↦ by
    let G₁ : Ω₁ → Fin r → ℝ := fun ω ↦ evalFromJumpPrefix x m t (C₁.jumpPrefixState m ω)
    let G₂ : Ω₂ → Fin r → ℝ := fun ω ↦ evalFromJumpPrefix x m t (C₂.jumpPrefixState m ω)
    have hG_eq : C₁.P (G₁ ⁻¹' E) = C₂.P (G₂ ⁻¹' E) := by
      have hm := congrArg (fun μ ↦ μ.map (evalFromJumpPrefix x m t) E) (hjump m)
      rwa [Measure.map_map (measurable_evalFromJumpPrefix x m t)
          (C₁.measurable_jumpPrefixState m),
        Measure.map_map (measurable_evalFromJumpPrefix x m t)
          (C₂.measurable_jumpPrefixState m),
        Measure.map_apply
          ((measurable_evalFromJumpPrefix x m t).comp (C₁.measurable_jumpPrefixState m)) hE,
        Measure.map_apply
          ((measurable_evalFromJumpPrefix x m t).comp (C₂.measurable_jumpPrefixState m)) hE] at hm
    have hsub₁ : F₁ ⁻¹' E ⊆ G₁ ⁻¹' E ∪ {ω | C₁.T m ω ≤ b} := fun ω hω ↦ by
      rcases le_or_gt (C₁.T m ω) b with hle | hgt
      · exact Or.inr hle
      · left; change G₁ ω ∈ E
        rwa [show G₁ ω = F₁ ω from C₁.evalFromJumpPrefix_eq_of_sup_lt m t hgt]
    have hsub₂ : G₂ ⁻¹' E ⊆ F₂ ⁻¹' E ∪ {ω | C₂.T m ω ≤ b} := fun ω hω ↦ by
      rcases le_or_gt (C₂.T m ω) b with hle | hgt
      · exact Or.inr hle
      · left; change F₂ ω ∈ E
        rwa [← show G₂ ω = F₂ ω from C₂.evalFromJumpPrefix_eq_of_sup_lt m t hgt]
    calc C₁.P (F₁ ⁻¹' E)
        ≤ C₁.P (G₁ ⁻¹' E ∪ {ω | C₁.T m ω ≤ b}) := measure_mono hsub₁
      _ ≤ C₁.P (G₁ ⁻¹' E) + C₁.P {ω | C₁.T m ω ≤ b} := measure_union_le _ _
      _ = C₂.P (G₂ ⁻¹' E) + C₁.P {ω | C₁.T m ω ≤ b} := by rw [hG_eq]
      _ ≤ (C₂.P (F₂ ⁻¹' E) + C₂.P {ω | C₂.T m ω ≤ b}) + C₁.P {ω | C₁.T m ω ≤ b} :=
        add_le_add ((measure_mono hsub₂).trans (measure_union_le _ _)) le_rfl
      _ = C₂.P (F₂ ⁻¹' E) + (C₂.P {ω | C₂.T m ω ≤ b} + C₁.P {ω | C₁.T m ω ≤ b}) := add_assoc _ _ _
  have htend : Tendsto (fun m : ℕ ↦
      C₂.P (F₂ ⁻¹' E) + (C₂.P {ω | C₂.T m ω ≤ b} + C₁.P {ω | C₁.T m ω ≤ b}))
      atTop (𝓝 (C₂.P (F₂ ⁻¹' E))) := by
    simpa using tendsto_const_nhds.add
      ((C₂.tendsto_measure_arrival_le_zero b).add (C₁.tendsto_measure_arrival_le_zero b))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound

/-- Equality of finite-dimensional workload distributions for two `ControlledModel`s under
Property **(P2)**, matching arrival laws, and almost-surely matching policy $g$. -/
theorem map_fin_eval_workload_eq_of_ae_samePolicy {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (C₁ : ControlledModel Ω₁ YType H Ψ Φ x)
    (C₂ : ControlledModel Ω₂ YType H Ψ Φ x) (hP2 : IsTypeIndepKernel Ψ)
    (hT : C₁.P.map (fun ω n ↦ C₁.T n ω) = C₂.P.map (fun ω n ↦ C₂.T n ω))
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ₁ : ∀ n, ∀ᵐ ω ∂C₁.P, C₁.J n ω =
      g n ((fun k ↦ C₁.T k ω), truncateBefore (C₁.T n ω) (C₁.workload ω), C₁.Z n ω))
    (hJ₂ : ∀ n, ∀ᵐ ω ∂C₂.P, C₂.J n ω =
      g n ((fun k ↦ C₂.T k ω), truncateBefore (C₂.T n ω) (C₂.workload ω), C₂.Z n ω))
    (r : ℕ) (t : Fin r → ℝ≥0) :
    C₁.P.map (fun ω l ↦ C₁.workload ω (t l)) = C₂.P.map (fun ω l ↦ C₂.workload ω (t l)) := by
  have hjump : ∀ m, C₁.P.map (C₁.jumpPrefixState m) = C₂.P.map (C₂.jumpPrefixState m) :=
    C₁.map_jumpPrefixState_eq_of_ae_samePolicy C₂ hP2 hT hg hJ₁ hJ₂
  have hF₁ : Measurable (fun ω l ↦ C₁.workload ω (t l)) :=
    measurable_pi_iff.mpr fun l ↦
      (SkorokhodSpace.measurable_eval (t l)).comp C₁.measurable_workload
  have hF₂ : Measurable (fun ω l ↦ C₂.workload ω (t l)) :=
    measurable_pi_iff.mpr fun l ↦
      (SkorokhodSpace.measurable_eval (t l)).comp C₂.measurable_workload
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.map_apply hF₁ hE, Measure.map_apply hF₂ hE]
  exact le_antisymm (measure_fin_eval_le_of_jumpPrefix_eq C₁ C₂ hjump t hE)
    (measure_fin_eval_le_of_jumpPrefix_eq C₂ C₁ (fun m ↦ (hjump m).symm) t hE)

/-- Pointwise-policy specialization of `map_fin_eval_workload_eq_of_ae_samePolicy`. -/
theorem map_fin_eval_workload_eq_of_samePolicy {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (C₁ : ControlledModel Ω₁ YType H Ψ Φ x)
    (C₂ : ControlledModel Ω₂ YType H Ψ Φ x) (hP2 : IsTypeIndepKernel Ψ)
    (hT : C₁.P.map (fun ω n ↦ C₁.T n ω) = C₂.P.map (fun ω n ↦ C₂.T n ω))
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ₁ : ∀ n ω, C₁.J n ω =
      g n ((fun k ↦ C₁.T k ω), truncateBefore (C₁.T n ω) (C₁.workload ω), C₁.Z n ω))
    (hJ₂ : ∀ n ω, C₂.J n ω =
      g n ((fun k ↦ C₂.T k ω), truncateBefore (C₂.T n ω) (C₂.workload ω), C₂.Z n ω))
    (r : ℕ) (t : Fin r → ℝ≥0) :
    C₁.P.map (fun ω l ↦ C₁.workload ω (t l)) = C₂.P.map (fun ω l ↦ C₂.workload ω (t l)) :=
  C₁.map_fin_eval_workload_eq_of_ae_samePolicy C₂ hP2 hT hg
    (fun n ↦ Filter.Eventually.of_forall (hJ₁ n))
    (fun n ↦ Filter.Eventually.of_forall (hJ₂ n)) r t

/-- Full Skorokhod workload path-law uniqueness on $\mathcal{D}([0, \infty))$ under
Property **(P2)** and almost-surely matching policy $g$. -/
theorem map_workload_eq_of_ae_samePolicy {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (C₁ : ControlledModel Ω₁ YType H Ψ Φ x)
    (C₂ : ControlledModel Ω₂ YType H Ψ Φ x) (hP2 : IsTypeIndepKernel Ψ)
    (hT : C₁.P.map (fun ω n ↦ C₁.T n ω) = C₂.P.map (fun ω n ↦ C₂.T n ω))
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ₁ : ∀ n, ∀ᵐ ω ∂C₁.P, C₁.J n ω =
      g n ((fun k ↦ C₁.T k ω), truncateBefore (C₁.T n ω) (C₁.workload ω), C₁.Z n ω))
    (hJ₂ : ∀ n, ∀ᵐ ω ∂C₂.P, C₂.J n ω =
      g n ((fun k ↦ C₂.T k ω), truncateBefore (C₂.T n ω) (C₂.workload ω), C₂.Z n ω)) :
    C₁.P.map C₁.workload = C₂.P.map C₂.workload := by
  have := C₁.instIsProbabilityMeasure
  have := C₂.instIsProbabilityMeasure
  have : IsProbabilityMeasure (C₁.P.map C₁.workload) :=
    (Measure.isProbabilityMeasure_map_iff C₁.measurable_workload.aemeasurable).mpr ‹_›
  have : IsProbabilityMeasure (C₂.P.map C₂.workload) :=
    (Measure.isProbabilityMeasure_map_iff C₂.measurable_workload.aemeasurable).mpr ‹_›
  refine SkorokhodSpace.measure_eq_of_map_eval fun r t ↦ ?_
  have hev : Measurable (fun w : SkorokhodSpace ℝ ↦ fun l : Fin r ↦ w (t l)) :=
    measurable_pi_iff.mpr fun l ↦ SkorokhodSpace.measurable_eval (t l)
  rw [Measure.map_map hev C₁.measurable_workload, Measure.map_map hev C₂.measurable_workload]
  exact C₁.map_fin_eval_workload_eq_of_ae_samePolicy C₂ hP2 hT hg hJ₁ hJ₂ r t

/-- Full Skorokhod workload path-law uniqueness on $\mathcal{D}([0, \infty))$ under
Property **(P2)**, equal arrival laws, and matching policy $g$ (`SyS.tex`, lines 1425–1428,
1546–1826). -/
theorem map_workload_eq_of_samePolicy {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (C₁ : ControlledModel Ω₁ YType H Ψ Φ x)
    (C₂ : ControlledModel Ω₂ YType H Ψ Φ x) (hP2 : IsTypeIndepKernel Ψ)
    (hT : C₁.P.map (fun ω n ↦ C₁.T n ω) = C₂.P.map (fun ω n ↦ C₂.T n ω))
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ₁ : ∀ n ω, C₁.J n ω =
      g n ((fun k ↦ C₁.T k ω), truncateBefore (C₁.T n ω) (C₁.workload ω), C₁.Z n ω))
    (hJ₂ : ∀ n ω, C₂.J n ω =
      g n ((fun k ↦ C₂.T k ω), truncateBefore (C₂.T n ω) (C₂.workload ω), C₂.Z n ω)) :
    C₁.P.map C₁.workload = C₂.P.map C₂.workload :=
  C₁.map_workload_eq_of_ae_samePolicy C₂ hP2 hT hg
    (fun n ↦ Filter.Eventually.of_forall (hJ₁ n))
    (fun n ↦ Filter.Eventually.of_forall (hJ₂ n))

/-- Stopped busy-period Skorokhod path-law uniqueness on $\mathcal{D}([0, \infty))$ under Property
**(P2)** and almost-surely matching policy $g$. -/
theorem map_stoppedWorkload_eq_of_ae_samePolicy {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (C₁ : ControlledModel Ω₁ YType H Ψ Φ x)
    (C₂ : ControlledModel Ω₂ YType H Ψ Φ x) (hP2 : IsTypeIndepKernel Ψ)
    (hT : C₁.P.map (fun ω n ↦ C₁.T n ω) = C₂.P.map (fun ω n ↦ C₂.T n ω))
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ₁ : ∀ n, ∀ᵐ ω ∂C₁.P, C₁.J n ω =
      g n ((fun k ↦ C₁.T k ω), truncateBefore (C₁.T n ω) (C₁.workload ω), C₁.Z n ω))
    (hJ₂ : ∀ n, ∀ᵐ ω ∂C₂.P, C₂.J n ω =
      g n ((fun k ↦ C₂.T k ω), truncateBefore (C₂.T n ω) (C₂.workload ω), C₂.Z n ω)) :
    C₁.P.map C₁.stoppedWorkload = C₂.P.map C₂.stoppedWorkload := by
  have hw := C₁.map_workload_eq_of_ae_samePolicy C₂ hP2 hT hg hJ₁ hJ₂
  rw [show C₁.stoppedWorkload = stopAtZeroMap ∘ C₁.workload from funext C₁.stoppedWorkload_eq,
    show C₂.stoppedWorkload = stopAtZeroMap ∘ C₂.workload from funext C₂.stoppedWorkload_eq,
    ← Measure.map_map measurable_stopAtZeroMap C₁.measurable_workload,
    ← Measure.map_map measurable_stopAtZeroMap C₂.measurable_workload, hw]

/-- Stopped busy-period Skorokhod path-law uniqueness on $\mathcal{D}([0, \infty))$ under Property
**(P2)**, equal arrival laws, and matching policy $g$ (`SyS.tex`, lines 1425–1428, 1546–1826). -/
theorem map_stoppedWorkload_eq_of_samePolicy {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] (C₁ : ControlledModel Ω₁ YType H Ψ Φ x)
    (C₂ : ControlledModel Ω₂ YType H Ψ Φ x) (hP2 : IsTypeIndepKernel Ψ)
    (hT : C₁.P.map (fun ω n ↦ C₁.T n ω) = C₂.P.map (fun ω n ↦ C₂.T n ω))
    {g : ℕ → ((ℕ → ℝ≥0) × SkorokhodSpace ℝ × ℝ) → Bool} (hg : ∀ n, Measurable (g n))
    (hJ₁ : ∀ n ω, C₁.J n ω =
      g n ((fun k ↦ C₁.T k ω), truncateBefore (C₁.T n ω) (C₁.workload ω), C₁.Z n ω))
    (hJ₂ : ∀ n ω, C₂.J n ω =
      g n ((fun k ↦ C₂.T k ω), truncateBefore (C₂.T n ω) (C₂.workload ω), C₂.Z n ω)) :
    C₁.P.map C₁.stoppedWorkload = C₂.P.map C₂.stoppedWorkload :=
  C₁.map_stoppedWorkload_eq_of_ae_samePolicy C₂ hP2 hT hg
    (fun n ↦ Filter.Eventually.of_forall (hJ₁ n))
    (fun n ↦ Filter.Eventually.of_forall (hJ₂ n))

end ControlledModel

end Papers.arxiv_2607_29439
