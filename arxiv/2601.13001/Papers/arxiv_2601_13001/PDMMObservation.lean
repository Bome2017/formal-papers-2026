module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenrui Yu, Jaron Skovsted Gundersen,
   Richard Heusdens, Qiongxiu Li, "When Is Distributed Nonlinear Aggregation Private? Optimality
   and Information-Theoretical Bounds", arXiv:2601.13001 (v1), https://arxiv.org/abs/2601.13001.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.InformationTheory.KullbackLeibler.KernelMutualInformation
public import Papers.arxiv_2601_13001.Protocol
public import Papers.arxiv_2601_13001.PDMMDynamics

/-!
# PDMM Adversarial Observation Model and Protocol Embedding

This module formalizes Section IV-A2 (equation (11)), Algorithm 1, and Algorithm 3 of Wenrui Yu,
Jaron Skovsted Gundersen, Richard Heusdens, and Qiongxiu Li,
"When Is Distributed Nonlinear Aggregation Private? Optimality and Information-Theoretical Bounds"
(`arXiv:2601.13001v1`), establishing the information-theoretic equivalence between the full PDMM
passive-and-eavesdropping transcript and the reduced observation `(S_{V_c}, X^{(0..T)}, Z^{(0)})`,
as well as embedding PDMM consensus protocols into `DistributedProtocol`.

## Main declarations

* `Papers.«arxiv-2601.13001».pdmmObs`, `Papers.«arxiv-2601.13001».pdmmObs_def`,
  `Papers.«arxiv-2601.13001».pdmmFullObs`, `Papers.«arxiv-2601.13001».pdmmFullObs_def`,
  `Papers.«arxiv-2601.13001».mutualInfoRV_pdmmFullObs_eq_pdmmObs`: full versus reduced PDMM
  adversarial observation and mutual-information redundancy elimination (eq. (11)).
* `Papers.«arxiv-2601.13001».pdmmProtocol`,
  `Papers.«arxiv-2601.13001».transcript_pdmmProtocol_zero`,
  `Papers.«arxiv-2601.13001».transcript_pdmmProtocol_succ`,
  `Papers.«arxiv-2601.13001».finalOutput_pdmmProtocol`,
  `Papers.«arxiv-2601.13001».mutualInfoRV_adversaryObs_pdmmProtocol`: synchronous protocol
  realization of PDMM iterations and adversarial leakage equivalence.
* `Papers.«arxiv-2601.13001».pdmmMaxProtocol`, `Papers.«arxiv-2601.13001».pdmmMedProtocol`,
  `Papers.«arxiv-2601.13001».mutualInfoRV_adversaryObs_pdmmMaxProtocol`,
  `Papers.«arxiv-2601.13001».mutualInfoRV_adversaryObs_pdmmMedProtocol`: concrete PDMM protocol
  instantiations for maximum consensus (Algorithm 1) and median consensus (Algorithm 3).
* `Papers.«arxiv-2601.13001».aemeasurable_pdmmObs_traj`,
  `Papers.«arxiv-2601.13001».pdmmDualRec`, `Papers.«arxiv-2601.13001».pdmmDualRec_def`,
  `Papers.«arxiv-2601.13001».measurable_pdmmDualRec`,
  `Papers.«arxiv-2601.13001».measurable_trajEqIndicator`,
  `Papers.«arxiv-2601.13001».exists_measurable_pdmmObs_of_masked`: Borel measurability and
  masked-state reconstruction helpers for PDMM adversarial observations.

## Source correspondence

From `main_with_app.tex` (`arXiv:2601.13001v1`):

* `\label{alg:max_primal}` (Section IV-A, Algorithm 1): `pdmmMaxProtocol`,
  `mutualInfoRV_adversaryObs_pdmmMaxProtocol`.
* `\label{ss.max_prime_privacy}`, eq. (11) (Section IV-A2): `pdmmObs`, `pdmmFullObs`,
  `mutualInfoRV_pdmmFullObs_eq_pdmmObs`.
* `\label{alg:med_primal}` (Section V-A, Algorithm 3): `pdmmMedProtocol`,
  `mutualInfoRV_adversaryObs_pdmmMedProtocol`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace Papers.arxiv_2601_13001

section ObservationHelpers

variable {V : Type*} [Fintype V]

private lemma measurable_decide_set {α : Type*} [MeasurableSpace α] {P : α → Prop}
    [DecidablePred P] (hP : MeasurableSet {a : α | P a}) :
    Measurable (fun a : α ↦ decide (P a)) := by
  have heq : (fun a : α ↦ decide (P a)) = fun a ↦ if P a then true else false := by
    funext a; by_cases ha : P a <;> simp [ha]
  rw [heq]; exact Measurable.ite hP measurable_const measurable_const

private lemma measurable_dualUpdate_comb {α : Type*} [MeasurableSpace α] (w c : ℝ)
    {f₁ f₂ f₃ : α → ℝ} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (hf₃ : Measurable f₃) :
    Measurable (fun p : α ↦ (1 / 2) * f₁ p + (1 / 2) * (f₂ p + 2 * c * w * f₃ p)) :=
  (hf₁.const_mul (1 / 2)).add ((hf₂.add (hf₃.const_mul (2 * c * w))).const_mul (1 / 2))

private lemma measurable_pdmmDualStep_local (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) :
    Measurable (fun p : (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) ↦
      pdmmDualStep G a c p.1 p.2) := by
  refine measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun i ↦ ?_
  let hj : j ∈ G.neighborFinset i.1 :=
    (G.mem_neighborFinset i.1 j).mpr ((G.mem_neighborFinset j i.1).mp i.2).symm
  exact measurable_dualUpdate_comb (a i.1 j) c
    ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_snd))
    ((measurable_pi_apply (⟨j, hj⟩ : G.neighborFinset i.1)).comp
      ((measurable_pi_apply i.1).comp measurable_snd))
    ((measurable_pi_apply i.1).comp measurable_fst)

private lemma measurable_pdmmMaxThreshold_fn (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) : Measurable (pdmmMaxThreshold G a c i) :=
  (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j))).div_const (c * G.degree i)

private lemma measurable_pdmmMinThreshold_fn (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) : Measurable (pdmmMinThreshold G a c i) :=
  (measurable_const.sub (Finset.measurable_sum _ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j))).div_const (c * G.degree i)

private lemma measurable_pdmmMaxXUpdate_fn (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) :
    Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ pdmmMaxXUpdate G a c i q.1 q.2) :=
  ((measurable_pdmmMaxThreshold_fn G a c i).comp measurable_snd).max measurable_fst

private lemma measurable_pdmmMedXUpdate_fn (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (i : V) :
    Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ pdmmMedXUpdate G a c i q.1 q.2) :=
  Measurable.ite
    (measurableSet_lt measurable_fst ((measurable_pdmmMaxThreshold_fn G a c i).comp measurable_snd))
    ((measurable_pdmmMaxThreshold_fn G a c i).comp measurable_snd)
    (Measurable.ite
      (measurableSet_lt
        ((measurable_pdmmMinThreshold_fn G a c i).comp measurable_snd) measurable_fst)
      ((measurable_pdmmMinThreshold_fn G a c i).comp measurable_snd) measurable_fst)

private noncomputable def paramTrajectory {W : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : W → (i : V) → (G.neighborFinset i → ℝ) → ℝ)
    (w : W) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    ℕ → (V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ)
  | 0 => (fun j ↦ xUp w j (z₀ j), z₀)
  | t + 1 =>
    let prev := paramTrajectory G a c xUp w z₀ t
    let zNext := pdmmDualStep G a c prev.1 prev.2
    (fun j ↦ xUp w j (zNext j), zNext)

private lemma measurable_paramTrajectory {W : Type*} [MeasurableSpace W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (xUp : W → (i : V) → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ j : V, Measurable (fun q : W × (G.neighborFinset j → ℝ) ↦ xUp q.1 j q.2))
    (t : ℕ) :
    Measurable (fun q : W × (∀ i : V, G.neighborFinset i → ℝ) ↦
      paramTrajectory G a c xUp q.1 q.2 t) := by
  let Q := W × (∀ i : V, G.neighborFinset i → ℝ)
  have hstep : ∀ {f : Q → ∀ i : V, G.neighborFinset i → ℝ}, Measurable f →
      Measurable (fun q : Q ↦ fun j : V ↦ xUp q.1 j (f q j)) := fun {f} hf ↦
    measurable_pi_iff.mpr fun j ↦
      (hxUp j).comp (measurable_fst.prodMk ((measurable_pi_apply j).comp hf))
  induction t with
  | zero => exact (hstep measurable_snd).prodMk measurable_snd
  | succ t ih =>
    have hzNext : Measurable (fun q : Q ↦ (paramTrajectory G a c xUp q.1 q.2 (t + 1)).2) :=
      (measurable_pdmmDualStep_local G a c).comp ih
    exact (hstep hzNext).prodMk hzNext

end ObservationHelpers

section PDMMObservationAndEmbedding

variable {V : Type*} [Fintype V]

/-- The reduced PDMM adversarial observation
$\mathcal{O} = (\{S_j\}_{j \in \mathcal{V}_c}, \{X_j^{(t)}\}_{j \in \mathcal{V}, t \in \mathcal{T}},
\{Z_{j \mid k}^{(0)}\}_{(j,k) \in \mathcal{E}})$. -/
def pdmmObs (G : SimpleGraph V) [DecidableRel G.Adj] (V_c : Finset V) (T : ℕ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (xTraj : Fin (T + 1) → V → ℝ) :
    (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) :=
  (fun j : V_c ↦ s j.1, xTraj, z₀)

/-- Definitional unfolding of `pdmmObs`. -/
theorem pdmmObs_def (G : SimpleGraph V) [DecidableRel G.Adj] (V_c : Finset V) (T : ℕ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (xTraj : Fin (T + 1) → V → ℝ) :
    pdmmObs G V_c T s z₀ xTraj = (fun j : V_c ↦ s j.1, xTraj, z₀) := (rfl)

/-- Almost-everywhere measurability of the reduced PDMM trajectory observation. -/
theorem aemeasurable_pdmmObs_traj (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    (V_c : Finset V) (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    {S : Ω → V → ℝ} (hS : AEMeasurable S Q)
    {Z₀ : Ω → ∀ u : V, G.neighborFinset u → ℝ} (hZ₀ : AEMeasurable Z₀ Q) :
    AEMeasurable (fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
      (fun t : Fin (T + 1) ↦ (pdmmTrajectory G a c xUp (S ω) (Z₀ ω) t.1).1)) Q := by
  have h1 : Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      fun j : V_c ↦ p.1 j.1) :=
    measurable_pi_iff.mpr fun j : V_c ↦ (measurable_pi_apply j.1).comp measurable_fst
  have h2 : Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      fun t : Fin (T + 1) ↦ (pdmmTrajectory G a c xUp p.1 p.2 t.1).1) :=
    measurable_pi_iff.mpr fun t : Fin (T + 1) ↦
      measurable_fst.comp (measurable_pdmmTrajectory_at G a c xUp hxUp t.1)
  exact (h1.prodMk (h2.prodMk measurable_snd)).comp_aemeasurable (hS.prodMk hZ₀)

/-- Deterministic reconstruction of dual variables at step `t` from `pdmmObs`. -/
noncomputable def pdmmDualRec (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ)
    (c : ℝ) (T : ℕ) (V_c : Finset V)
    (obs : (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ))
    (t : Fin (T + 1)) : ∀ u : V, G.neighborFinset u → ℝ :=
  dualFromPrimal G a c t.1 (obs.2.2, fun τ : Fin t.1 ↦ obs.2.1 ⟨τ.1, Nat.lt_trans τ.2 t.2⟩)

/-- Definitional unfolding of `pdmmDualRec`. -/
theorem pdmmDualRec_def (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ)
    (c : ℝ) (T : ℕ) (V_c : Finset V)
    (obs : (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ))
    (t : Fin (T + 1)) :
    pdmmDualRec G a c T V_c obs t =
      dualFromPrimal G a c t.1
        (obs.2.2, fun τ : Fin t.1 ↦ obs.2.1 ⟨τ.1, Nat.lt_trans τ.2 t.2⟩) := by
  rfl

/-- Borel measurability of `pdmmDualRec` at each iteration `t`. -/
theorem measurable_pdmmDualRec (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (T : ℕ) (V_c : Finset V) (t : Fin (T + 1)) :
    Measurable (fun obs : (V_c → ℝ) × (Fin (T + 1) → V → ℝ) ×
        (∀ u : V, G.neighborFinset u → ℝ) ↦ pdmmDualRec G a c T V_c obs t) :=
  (measurable_dualFromPrimal G a c t.1).comp
    ((measurable_snd.comp measurable_snd).prodMk
      (measurable_pi_iff.mpr fun τ : Fin t.1 ↦
        (measurable_pi_apply (⟨τ.1, Nat.lt_trans τ.2 t.2⟩ : Fin (T + 1))).comp
          (measurable_fst.comp measurable_snd)))

omit [Fintype V] in
/-- Borel measurability of the per-node trajectory-threshold equality indicator. -/
theorem measurable_trajEqIndicator {Obs : Type*} [MeasurableSpace Obs]
    (T : ℕ) (uRec : Obs → Fin (T + 1) → V → ℝ) (xProj : Obs → Fin (T + 1) → V → ℝ)
    (huRec : ∀ (t : Fin (T + 1)) (j : V), Measurable (fun obs : Obs ↦ uRec obs t j))
    (hxProj : ∀ (t : Fin (T + 1)) (j : V), Measurable (fun obs : Obs ↦ xProj obs t j)) :
    Measurable (fun obs : Obs ↦ fun j : V ↦
      @decide (∀ t : Fin (T + 1), xProj obs t j = uRec obs t j) (Classical.propDecidable _)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  have hset : MeasurableSet {obs : Obs | ∀ t : Fin (T + 1), xProj obs t j = uRec obs t j} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun t ↦ measurableSet_eq_fun (hxProj t j) (huRec t j)
  exact @measurable_decide_set _ _ (fun obs : Obs ↦ ∀ t : Fin (T + 1), xProj obs t j = uRec obs t j)
    (fun obs ↦ Classical.propDecidable _) hset

/-- Borel reconstruction of `pdmmObs` from a masked state summary `(mask s z₀, z₀)`. -/
theorem exists_measurable_pdmmObs_of_masked {W : Type*} [MeasurableSpace W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ) (T : ℕ) (V_c : Finset V)
    (mask : (V → ℝ) → (∀ i : V, G.neighborFinset i → ℝ) → W)
    (getS : W → V → ℝ) (hgetS : Measurable getS)
    (xUpMask : W → (i : V) → (G.neighborFinset i → ℝ) → ℝ)
    (hxUpMask : ∀ j : V, Measurable (fun q : W × (G.neighborFinset j → ℝ) ↦ xUpMask q.1 j q.2))
    (hcorrupt : ∀ (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (j : V_c),
      getS (mask s z₀) j.1 = s j.1)
    (hstep : ∀ (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (t : ℕ), t ≤ T →
      ∀ j : V, xUpMask (mask s z₀) j ((pdmmTrajectory G a c xUp s z₀ t).2 j) =
        (pdmmTrajectory G a c xUp s z₀ t).1 j) :
    ∃ f : W × (∀ i : V, G.neighborFinset i → ℝ) →
        (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ),
      Measurable f ∧ ∀ (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ),
        f (mask s z₀, z₀) =
          pdmmObs G V_c T s z₀ (fun t ↦ (pdmmTrajectory G a c xUp s z₀ t.1).1) := by
  refine ⟨fun q ↦ (fun j : V_c ↦ getS q.1 j.1,
      fun t : Fin (T + 1) ↦ (paramTrajectory G a c xUpMask q.1 q.2 t.1).1, q.2),
    (measurable_pi_iff.mpr fun j : V_c ↦ (measurable_pi_apply j.1).comp
      (hgetS.comp measurable_fst)).prodMk ((measurable_pi_iff.mpr fun t : Fin (T + 1) ↦
        measurable_fst.comp (measurable_paramTrajectory G a c xUpMask hxUpMask t.1)).prodMk
      measurable_snd), fun s z₀ ↦ ?_⟩
  have htraj : ∀ t : ℕ, t ≤ T →
      paramTrajectory G a c xUpMask (mask s z₀) z₀ t = pdmmTrajectory G a c xUp s z₀ t := by
    intro t; induction t with
    | zero => intro ht; exact Prod.ext (funext fun j ↦ hstep s z₀ 0 ht j) rfl
    | succ t ih =>
      intro ht; dsimp only [paramTrajectory]; rw [ih (Nat.le_of_succ_le ht)]
      exact Prod.ext (funext fun j ↦ hstep s z₀ (t + 1) ht j) rfl
  dsimp only [pdmmObs]
  exact Prod.ext (funext fun j ↦ hcorrupt s z₀ j)
    (Prod.ext (funext fun t ↦ congrArg Prod.fst (htraj t.1 (Nat.le_of_lt_succ t.2))) rfl)

/-- The full PDMM adversarial observation including corrupted nodes' dual iterates. -/
def pdmmFullObs (G : SimpleGraph V) [DecidableRel G.Adj] (V_c : Finset V) (T : ℕ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ)
    (xTraj : Fin (T + 1) → V → ℝ) (zTraj : Fin (T + 1) → ∀ i : V, G.neighborFinset i → ℝ) :
    (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ i : V, G.neighborFinset i → ℝ) ×
      (Fin (T + 1) → ∀ j : V_c, G.neighborFinset j.1 → ℝ × ℝ) :=
  (fun j : V_c ↦ s j.1, xTraj, z₀,
    fun t j k ↦
      let hj : j.1 ∈ G.neighborFinset k.1 :=
        (G.mem_neighborFinset k.1 j.1).mpr ((G.mem_neighborFinset j.1 k.1).mp k.2).symm
      (zTraj t j.1 k, zTraj t k.1 ⟨j.1, hj⟩))

/-- Definitional unfolding of `pdmmFullObs`. -/
theorem pdmmFullObs_def (G : SimpleGraph V) [DecidableRel G.Adj] (V_c : Finset V) (T : ℕ)
    (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ)
    (xTraj : Fin (T + 1) → V → ℝ) (zTraj : Fin (T + 1) → ∀ i : V, G.neighborFinset i → ℝ) :
    pdmmFullObs G V_c T s z₀ xTraj zTraj =
      (fun j : V_c ↦ s j.1, xTraj, z₀,
        fun (t : Fin (T + 1)) (j : V_c) (k : G.neighborFinset j.1) ↦
          let hj : j.1 ∈ G.neighborFinset k.1 :=
            (G.mem_neighborFinset k.1 j.1).mpr ((G.mem_neighborFinset j.1 k.1).mp k.2).symm
          (zTraj t j.1 k, zTraj t k.1 ⟨j.1, hj⟩)) := (rfl)

/-- Including corrupted nodes' dual iterates in `pdmmFullObs` preserves mutual information. -/
theorem mutualInfoRV_pdmmFullObs_eq_pdmmObs
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    (V_c : Finset V) (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {S : Ω → V → ℝ} (hS : AEMeasurable S Q)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ Q) (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ pdmmFullObs G V_c T (S ω) (Z₀ ω)
          (fun t ↦ (pdmmTrajectory G a c xUp (S ω) (Z₀ ω) t.1).1)
          (fun t ↦ (pdmmTrajectory G a c xUp (S ω) (Z₀ ω) t.1).2)) Q =
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
          (fun t ↦ (pdmmTrajectory G a c xUp (S ω) (Z₀ ω) t.1).1)) Q := by
  let Obs := (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ)
  let FullObs := (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ×
    (Fin (T + 1) → ∀ j : V_c, G.neighborFinset j.1 → ℝ × ℝ)
  let projObs : FullObs → Obs := fun q ↦ (q.1, q.2.1, q.2.2.1)
  have hproj : Measurable projObs := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.comp (measurable_snd.comp measurable_snd)))
  let g : Obs → FullObs := fun obs ↦
    (obs.1, obs.2.1, obs.2.2, fun t j k ↦
      let hj : j.1 ∈ G.neighborFinset k.1 :=
        (G.mem_neighborFinset k.1 j.1).mpr ((G.mem_neighborFinset j.1 k.1).mp k.2).symm
      (pdmmDualRec G a c T V_c obs t j.1 k, pdmmDualRec G a c T V_c obs t k.1 ⟨j.1, hj⟩))
  have hg : Measurable g := measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).prodMk (measurable_pi_iff.mpr fun t ↦
      measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun k ↦ by
        let hj : j.1 ∈ G.neighborFinset k.1 :=
          (G.mem_neighborFinset k.1 j.1).mpr ((G.mem_neighborFinset j.1 k.1).mp k.2).symm
        exact ((measurable_pi_apply k).comp ((measurable_pi_apply j.1).comp
            (measurable_pdmmDualRec G a c T V_c t))).prodMk
          ((measurable_pi_apply (⟨j.1, hj⟩ : G.neighborFinset k.1)).comp
            ((measurable_pi_apply k.1).comp (measurable_pdmmDualRec G a c T V_c t))))))
  have htraj := measurable_pdmmTrajectory G a c xUp hxUp
  have hmap : Measurable (fun p : (V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ) ↦
      pdmmFullObs G V_c T p.1 p.2
        (fun t ↦ (pdmmTrajectory G a c xUp p.1 p.2 t.1).1)
        (fun t ↦ (pdmmTrajectory G a c xUp p.1 p.2 t.1).2)) := by
    refine (measurable_pi_iff.mpr fun j : V_c ↦
        (measurable_pi_apply j.1).comp measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun t : Fin (T + 1) ↦
        measurable_fst.comp ((measurable_pi_apply t.1).comp htraj)).prodMk
        (measurable_snd.prodMk (measurable_pi_iff.mpr fun t : Fin (T + 1) ↦
          measurable_pi_iff.mpr fun j : V_c ↦ measurable_pi_iff.mpr fun k ↦ ?_)))
    let hj : j.1 ∈ G.neighborFinset k.1 :=
      (G.mem_neighborFinset k.1 j.1).mpr ((G.mem_neighborFinset j.1 k.1).mp k.2).symm
    exact ((measurable_pi_apply k).comp ((measurable_pi_apply j.1).comp
        (measurable_snd.comp ((measurable_pi_apply t.1).comp htraj)))).prodMk
      ((measurable_pi_apply (⟨j.1, hj⟩ : G.neighborFinset k.1)).comp
        ((measurable_pi_apply k.1).comp
          (measurable_snd.comp ((measurable_pi_apply t.1).comp htraj))))
  refine (kernelMutualInfoRV_eq_of_comp_ae ((measurable_pi_apply i).comp_aemeasurable hS)
    (hmap.comp_aemeasurable (hS.prodMk hZ₀))
    measurable_id hproj measurable_id hg .rfl .rfl .rfl ?_).symm
  filter_upwards with ω
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
    (funext fun t ↦ funext fun j ↦ funext fun k ↦ ?_)))
  have hzeq := dualFromPrimal_eq_pdmmTrajectory G a c xUp (S ω) (Z₀ ω) t.1
  dsimp only [Function.comp_apply, g, projObs, pdmmFullObs, pdmmDualRec]
  rw [hzeq]

private noncomputable def pdmmLocalIter (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ)
    (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (i : V) (s_i : ℝ) (z₀_i : G.neighborFinset i → ℝ) (z₀_in : G.neighborFinset i → ℝ) :
    (t : ℕ) → (Fin t → G.neighborFinset i → ℝ) →
      (G.neighborFinset i → ℝ) × (G.neighborFinset i → ℝ) × ℝ
  | 0, _ => (z₀_i, z₀_in, xUp i s_i z₀_i)
  | t + 1, x_in =>
    let prev := pdmmLocalIter G a c xUp i s_i z₀_i z₀_in t (fun τ ↦ x_in τ.castSucc)
    let zOwnNext : G.neighborFinset i → ℝ := fun j ↦
      pdmmDualUpdate a c j.1 i (prev.1 j) (prev.2.1 j) (x_in (Fin.last t) j)
    let zNbrNext : G.neighborFinset i → ℝ := fun j ↦
      pdmmDualUpdate a c i j.1 (prev.2.1 j) (prev.1 j) prev.2.2
    (zOwnNext, zNbrNext, xUp i s_i zOwnNext)

private lemma measurable_pdmmLocalIter (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    (i : V) (t : ℕ) :
    Measurable (fun p : ℝ × (G.neighborFinset i → ℝ) × (G.neighborFinset i → ℝ) ×
        (Fin t → G.neighborFinset i → ℝ) ↦
      pdmmLocalIter G a c xUp i p.1 p.2.1 p.2.2.1 t p.2.2.2) := by
  let P_t := fun k : ℕ ↦ ℝ × (G.neighborFinset i → ℝ) × (G.neighborFinset i → ℝ) ×
    (Fin k → G.neighborFinset i → ℝ)
  induction t with
  | zero =>
    exact (measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((hxUp i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))
  | succ t ih =>
    let prev : P_t (t + 1) → (G.neighborFinset i → ℝ) × (G.neighborFinset i → ℝ) × ℝ :=
      fun p ↦ pdmmLocalIter G a c xUp i p.1 p.2.1 p.2.2.1 t (fun τ ↦ p.2.2.2 τ.castSucc)
    have hprev : Measurable prev := ih.comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_pi_iff.mpr fun τ : Fin t ↦ (measurable_pi_apply τ.castSucc).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd))))))
    let lastFn : P_t (t + 1) → G.neighborFinset i → ℝ := fun p ↦ p.2.2.2 (Fin.last t)
    have hlast : Measurable lastFn := (measurable_pi_apply (Fin.last t)).comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
    have hzOwn : Measurable (fun p : P_t (t + 1) ↦ fun j : G.neighborFinset i ↦
        pdmmDualUpdate a c j.1 i ((prev p).1 j) ((prev p).2.1 j) (lastFn p j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_dualUpdate_comb (a j.1 i) c
        ((measurable_pi_apply j).comp (measurable_fst.comp hprev))
        ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hprev)))
        ((measurable_pi_apply j).comp hlast)
    have hzNbr : Measurable (fun p : P_t (t + 1) ↦ fun j : G.neighborFinset i ↦
        pdmmDualUpdate a c i j.1 ((prev p).2.1 j) ((prev p).1 j) (prev p).2.2) :=
      measurable_pi_iff.mpr fun j ↦ measurable_dualUpdate_comb (a i j.1) c
        ((measurable_pi_apply j).comp (measurable_fst.comp (measurable_snd.comp hprev)))
        ((measurable_pi_apply j).comp (measurable_fst.comp hprev))
        (measurable_snd.comp (measurable_snd.comp hprev))
    exact hzOwn.prodMk (hzNbr.prodMk ((hxUp i).comp (measurable_fst.prodMk hzOwn)))

private lemma pdmmLocalIter_eq_trajectory (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (s : V → ℝ) (z₀ : ∀ u : V, G.neighborFinset u → ℝ) (i : V) :
    ∀ (t : ℕ) (x_in : Fin t → G.neighborFinset i → ℝ),
      (∀ (τ : Fin t) (j : G.neighborFinset i),
        x_in τ j = (pdmmTrajectory G a c xUp s z₀ τ.1).1 j.1) →
      pdmmLocalIter G a c xUp i (s i) (z₀ i)
        (fun j : G.neighborFinset i ↦
          z₀ j.1 ⟨i, (G.mem_neighborFinset j.1 i).mpr
            ((G.mem_neighborFinset i j.1).mp j.2).symm⟩) t x_in =
        ((pdmmTrajectory G a c xUp s z₀ t).2 i,
         (fun j : G.neighborFinset i ↦
           (pdmmTrajectory G a c xUp s z₀ t).2 j.1
             ⟨i, (G.mem_neighborFinset j.1 i).mpr
               ((G.mem_neighborFinset i j.1).mp j.2).symm⟩),
         (pdmmTrajectory G a c xUp s z₀ t).1 i)
  | 0, _, _ => rfl
  | t + 1, x_in, hxin => by
    have ih := pdmmLocalIter_eq_trajectory G a c xUp s z₀ i t
      (fun τ ↦ x_in τ.castSucc) (fun τ j ↦ hxin τ.castSucc j)
    dsimp only [pdmmLocalIter]; rw [ih]
    have hzOwn : (fun j : G.neighborFinset i ↦
        pdmmDualUpdate a c j.1 i ((pdmmTrajectory G a c xUp s z₀ t).2 i j)
          ((pdmmTrajectory G a c xUp s z₀ t).2 j.1
            ⟨i, (G.mem_neighborFinset j.1 i).mpr
              ((G.mem_neighborFinset i j.1).mp j.2).symm⟩)
          (x_in (Fin.last t) j)) =
        (pdmmTrajectory G a c xUp s z₀ (t + 1)).2 i := by
      funext j; rw [hxin (Fin.last t) j]
      exact (pdmmTrajectory_succ_dual G a c xUp s z₀ t
        ((G.mem_neighborFinset i j.1).mp j.2).symm).symm
    have hzNbr : (fun j : G.neighborFinset i ↦
        pdmmDualUpdate a c i j.1
          ((pdmmTrajectory G a c xUp s z₀ t).2 j.1
            ⟨i, (G.mem_neighborFinset j.1 i).mpr
              ((G.mem_neighborFinset i j.1).mp j.2).symm⟩)
          ((pdmmTrajectory G a c xUp s z₀ t).2 i j)
          ((pdmmTrajectory G a c xUp s z₀ t).1 i)) =
        fun j : G.neighborFinset i ↦
          (pdmmTrajectory G a c xUp s z₀ (t + 1)).2 j.1
            ⟨i, (G.mem_neighborFinset j.1 i).mpr
              ((G.mem_neighborFinset i j.1).mp j.2).symm⟩ := by
      funext j
      exact (pdmmTrajectory_succ_dual G a c xUp s z₀ t
        ((G.mem_neighborFinset i j.1).mp j.2)).symm
    rw [hzOwn, hzNbr]; rfl

private noncomputable def pdmmProtocolStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    {M : ℕ} (k : ℕ) (hk : k < M) (i : V) (s_i : ℝ) (z₀_i : G.neighborFinset i → ℝ)
    (hist : ∀ _ : Fin M, G.neighborFinset i → ℝ) : ℝ :=
  (pdmmLocalIter G a c xUp i s_i z₀_i (hist ⟨0, Nat.zero_lt_of_lt hk⟩) k
    (fun τ : Fin k ↦ hist ⟨τ.1 + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ τ.2)
      (Nat.succ_le_of_lt hk)⟩)).2.2

private lemma measurable_pdmmProtocolStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    {M : ℕ} (k : ℕ) (hk : k < M) (i : V) :
    Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) × (∀ _ : Fin M, G.neighborFinset i → ℝ) ↦
      pdmmProtocolStep G a c xUp k hk i q.1 q.2.1 q.2.2) :=
  (measurable_snd.comp (measurable_snd.comp (measurable_pdmmLocalIter G a c xUp hxUp i k))).comp
    (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      (((measurable_pi_apply (⟨0, Nat.zero_lt_of_lt hk⟩ : Fin M)).comp
          (measurable_snd.comp measurable_snd)).prodMk
        (measurable_pi_iff.mpr fun τ : Fin k ↦
          (measurable_pi_apply (⟨τ.1 + 1, Nat.lt_of_lt_of_le (Nat.succ_lt_succ τ.2)
            (Nat.succ_le_of_lt hk)⟩ : Fin M)).comp (measurable_snd.comp measurable_snd)))))

private noncomputable def pdmmSendMsg (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ) :
    (r : ℕ) → (i : V) → ℝ → (G.neighborFinset i → ℝ) →
      (∀ _ : Fin r, G.neighborFinset i → ℝ) → (G.neighborFinset i → ℝ)
  | 0, _, _, z₀_i, _ => z₀_i
  | t + 1, i, s_i, z₀_i, hist => fun _ ↦
      pdmmProtocolStep G a c xUp t (Nat.lt_succ_self t) i s_i z₀_i hist

private lemma measurable_pdmmSendMsg (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    (r : ℕ) (i : V) :
    Measurable (fun p : ℝ × (G.neighborFinset i → ℝ) × (∀ _ : Fin r, G.neighborFinset i → ℝ) ↦
      pdmmSendMsg G a c xUp r i p.1 p.2.1 p.2.2) := by
  cases r with
  | zero => exact measurable_fst.comp measurable_snd
  | succ t =>
    exact measurable_pi_iff.mpr fun _ ↦
      measurable_pdmmProtocolStep G a c xUp hxUp t (Nat.lt_succ_self t) i

/-- Concrete `(T + 1)`-round `DistributedProtocol` embedding any synchronous PDMM iteration. -/
noncomputable def pdmmProtocol (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    (T : ℕ) : DistributedProtocol V G ℝ (fun i ↦ G.neighborFinset i → ℝ) (T + 1) where
  sendMsg r i s_i z₀_i hist := pdmmSendMsg G a c xUp r.1 i s_i z₀_i hist
  output i s_i z₀_i fullHist :=
    pdmmProtocolStep G a c xUp T (Nat.lt_succ_of_lt (Nat.lt_succ_self T)) i s_i z₀_i fullHist
  measurable_sendMsg r i := measurable_pdmmSendMsg G a c xUp hxUp r.1 i
  measurable_output i :=
    measurable_pdmmProtocolStep G a c xUp hxUp T (Nat.lt_succ_of_lt (Nat.lt_succ_self T)) i

private lemma transcript_pdmmProtocol_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) :
    ∀ (r : ℕ) (hr : r < T + 1 + 1) (i : V) (j : G.neighborFinset i),
      transcript (pdmmProtocol G a c xUp hxUp T) s z₀ ⟨r, hr⟩ i j =
        match r with
        | 0 => z₀ i j
        | t + 1 => (pdmmTrajectory G a c xUp s z₀ t).1 i := by
  intro r; induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr i j; rw [transcript_apply]; rcases r with _ | t
    · rfl
    · dsimp only [pdmmProtocol, pdmmSendMsg, pdmmProtocolStep]
      have h0 : incoming (transcript (pdmmProtocol G a c xUp hxUp T) s z₀) i ⟨t + 1, hr⟩
          ⟨0, Nat.zero_lt_succ t⟩ =
          fun k : G.neighborFinset i ↦
            z₀ k.1 ⟨i, (G.mem_neighborFinset k.1 i).mpr
              ((G.mem_neighborFinset i k.1).mp k.2).symm⟩ := by
        funext k; exact ih 0 (Nat.zero_lt_succ _) (Nat.lt_trans (Nat.zero_lt_succ t) hr) k.1 _
      have hfun : (fun τ : Fin t ↦
          incoming (transcript (pdmmProtocol G a c xUp hxUp T) s z₀) i ⟨t + 1, hr⟩
            ⟨τ.1 + 1, Nat.succ_lt_succ τ.2⟩) =
          fun τ : Fin t ↦ fun k : G.neighborFinset i ↦
            (pdmmTrajectory G a c xUp s z₀ τ.1).1 k.1 := by
        funext τ k; exact ih (τ.1 + 1) (Nat.succ_lt_succ τ.2)
          (Nat.lt_trans (Nat.succ_lt_succ τ.2) hr) k.1 _
      have htraj_eq := pdmmLocalIter_eq_trajectory G a c xUp s z₀ i t
        (fun τ : Fin t ↦ fun k : G.neighborFinset i ↦ (pdmmTrajectory G a c xUp s z₀ τ.1).1 k.1)
        (fun _ _ ↦ rfl)
      have h1 := congrArg Prod.snd htraj_eq
      have h2 := congrArg Prod.snd h1
      trans (pdmmLocalIter G a c xUp i (s i) (z₀ i)
        (fun k : G.neighborFinset i ↦ z₀ k.1 ⟨i, (G.mem_neighborFinset k.1 i).mpr
          ((G.mem_neighborFinset i k.1).mp k.2).symm⟩) t
        (fun τ : Fin t ↦ fun k : G.neighborFinset i ↦
          (pdmmTrajectory G a c xUp s z₀ τ.1).1 k.1)).2.2
      · exact congrArg₂
          (fun (x₀ : G.neighborFinset i → ℝ) (x_in : Fin t → G.neighborFinset i → ℝ) ↦
            (pdmmLocalIter G a c xUp i (s i) (z₀ i) x₀ t x_in).2.2) h0 hfun
      · exact h2

/-- Round-`0` messages of `pdmmProtocol` transmit the initial outgoing dual variables `z₀`. -/
theorem transcript_pdmmProtocol_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) (j : G.neighborFinset i) :
    transcript (pdmmProtocol G a c xUp hxUp T) s z₀ ⟨0, Nat.zero_lt_succ (T + 1)⟩ i j = z₀ i j :=
  transcript_pdmmProtocol_aux G a c xUp hxUp T s z₀ 0 (Nat.zero_lt_succ (T + 1)) i j

/-- Round-`(t + 1)` messages of `pdmmProtocol` broadcast node `i`'s primal iterate `x_i^{(t)}`. -/
theorem transcript_pdmmProtocol_succ (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ)
    (t : Fin (T + 1)) (i : V) (j : G.neighborFinset i) :
    transcript (pdmmProtocol G a c xUp hxUp T) s z₀ ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ i j =
      (pdmmTrajectory G a c xUp s z₀ t.1).1 i :=
  transcript_pdmmProtocol_aux G a c xUp hxUp T s z₀ (t.1 + 1) (Nat.succ_lt_succ t.2) i j

/-- Terminal output of `pdmmProtocol` at every node `i` equals `x_i^{(T)}`. -/
theorem finalOutput_pdmmProtocol (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    (T : ℕ) (s : V → ℝ) (z₀ : ∀ i : V, G.neighborFinset i → ℝ) (i : V) :
    finalOutput (pdmmProtocol G a c xUp hxUp T) s z₀ i =
      (pdmmTrajectory G a c xUp s z₀ T).1 i := by
  rw [finalOutput_def]; dsimp only [pdmmProtocol, pdmmProtocolStep]
  have h0 : incomingRound (transcript (pdmmProtocol G a c xUp hxUp T) s z₀) i
      ⟨0, Nat.zero_lt_succ (T + 1)⟩ =
      fun k : G.neighborFinset i ↦
        z₀ k.1 ⟨i, (G.mem_neighborFinset k.1 i).mpr
          ((G.mem_neighborFinset i k.1).mp k.2).symm⟩ := by
    funext k; exact transcript_pdmmProtocol_zero G a c xUp hxUp T s z₀ k.1 _
  have hfun : (fun τ : Fin T ↦
      incomingRound (transcript (pdmmProtocol G a c xUp hxUp T) s z₀) i
        ⟨τ.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt τ.2)⟩) =
      fun τ : Fin T ↦ fun k : G.neighborFinset i ↦
        (pdmmTrajectory G a c xUp s z₀ τ.1).1 k.1 := by
    funext τ k
    exact transcript_pdmmProtocol_succ G a c xUp hxUp T s z₀ ⟨τ.1, Nat.lt_succ_of_lt τ.2⟩ k.1 _
  have htraj_eq := pdmmLocalIter_eq_trajectory G a c xUp s z₀ i T
    (fun τ : Fin T ↦ fun k : G.neighborFinset i ↦ (pdmmTrajectory G a c xUp s z₀ τ.1).1 k.1)
    (fun _ _ ↦ rfl)
  have h1 := congrArg Prod.snd htraj_eq
  have h2 := congrArg Prod.snd h1
  trans (pdmmLocalIter G a c xUp i (s i) (z₀ i)
    (fun k : G.neighborFinset i ↦ z₀ k.1 ⟨i, (G.mem_neighborFinset k.1 i).mpr
      ((G.mem_neighborFinset i k.1).mp k.2).symm⟩) T
    (fun τ : Fin T ↦ fun k : G.neighborFinset i ↦
      (pdmmTrajectory G a c xUp s z₀ τ.1).1 k.1)).2.2
  · exact congrArg₂
      (fun (x₀ : G.neighborFinset i → ℝ) (x_in : Fin T → G.neighborFinset i → ℝ) ↦
        (pdmmLocalIter G a c xUp i (s i) (z₀ i) x₀ T x_in).2.2) h0 hfun
  · exact h2

/-- On any graph with no isolated vertices (`∀ i, 0 < G.degree i`),
`adversaryObs (pdmmProtocol ...)` and `pdmmObs` yield identical mutual information with `S ω i`. -/
theorem mutualInfoRV_adversaryObs_pdmmProtocol
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (xUp : (i : V) → ℝ → (G.neighborFinset i → ℝ) → ℝ)
    (hxUp : ∀ i : V, Measurable (fun q : ℝ × (G.neighborFinset i → ℝ) ↦ xUp i q.1 q.2))
    (hdeg : ∀ i : V, 0 < G.degree i) (V_c : Finset V) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {S : Ω → V → ℝ} (hS : AEMeasurable S Q)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ Q) (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs (pdmmProtocol G a c xUp hxUp T) V_c (S ω) (Z₀ ω)) Q =
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
          (fun t ↦ (pdmmTrajectory G a c xUp (S ω) (Z₀ ω) t.1).1)) Q := by
  let Obs := (V_c → ℝ) × (Fin (T + 1) → V → ℝ) × (∀ u : V, G.neighborFinset u → ℝ)
  let AdvObs := (V_c → ℝ) × (∀ u : V_c, G.neighborFinset u.1 → ℝ) ×
    (Fin (T + 1 + 1) → ∀ u : V, G.neighborFinset u → ℝ)
  let nbr : ∀ u : V, G.neighborFinset u := fun u ↦
    ⟨(Finset.card_pos.mp (hdeg u)).choose, (Finset.card_pos.mp (hdeg u)).choose_spec⟩
  let toPdmm : AdvObs → Obs := fun adv ↦
    (adv.1, fun t u ↦ adv.2.2 ⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ u (nbr u),
     fun u ↦ adv.2.2 ⟨0, Nat.zero_lt_succ (T + 1)⟩ u)
  let toAdv : Obs → AdvObs := fun obs ↦
    (obs.1, fun u : V_c ↦ obs.2.2 u.1, fun r u j ↦ match r with
      | ⟨0, _⟩ => obs.2.2 u j | ⟨t + 1, hr⟩ => obs.2.1 ⟨t, Nat.lt_of_succ_lt_succ hr⟩ u)
  have htoPdmm : Measurable toPdmm := measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun t : Fin (T + 1) ↦ measurable_pi_iff.mpr fun u ↦
      (measurable_pi_apply (nbr u)).comp ((measurable_pi_apply u).comp
        ((measurable_pi_apply (⟨t.1 + 1, Nat.succ_lt_succ t.2⟩ : Fin (T + 1 + 1))).comp
          (measurable_snd.comp measurable_snd)))).prodMk
      (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply u).comp
        ((measurable_pi_apply (⟨0, Nat.zero_lt_succ (T + 1)⟩ : Fin (T + 1 + 1))).comp
          (measurable_snd.comp measurable_snd))))
  have htoAdv : Measurable toAdv := measurable_fst.prodMk
    ((measurable_pi_iff.mpr fun u : V_c ↦
      (measurable_pi_apply u.1).comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun u ↦
        measurable_pi_iff.mpr fun j ↦ match r with
          | ⟨0, _⟩ => (measurable_pi_apply j).comp ((measurable_pi_apply u).comp
              (measurable_snd.comp measurable_snd))
          | ⟨t + 1, hr⟩ => (measurable_pi_apply u).comp
              ((measurable_pi_apply (⟨t, Nat.lt_of_succ_lt_succ hr⟩ : Fin (T + 1))).comp
                (measurable_fst.comp measurable_snd))))
  refine kernelMutualInfoRV_eq_of_comp_ae ((measurable_pi_apply i).comp_aemeasurable hS)
    (aemeasurable_pdmmObs_traj G a c xUp hxUp V_c T Q hS hZ₀)
    measurable_id htoAdv measurable_id htoPdmm .rfl ?_ .rfl ?_
  · filter_upwards with ω
    dsimp only [Function.comp_apply]; rw [adversaryObs_def]; simp only [toAdv, pdmmObs]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · rfl
      · funext r u j
        rcases r with ⟨_ | t, hr⟩
        · exact (transcript_pdmmProtocol_zero G a c xUp hxUp T (S ω) (Z₀ ω) u j).symm
        · exact (transcript_pdmmProtocol_succ G a c xUp hxUp T (S ω) (Z₀ ω)
            ⟨t, Nat.lt_of_succ_lt_succ hr⟩ u j).symm
  · filter_upwards with ω
    dsimp only [Function.comp_apply]; rw [adversaryObs_def]; simp only [toPdmm, pdmmObs]
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · funext t u
        exact transcript_pdmmProtocol_succ G a c xUp hxUp T (S ω) (Z₀ ω) t u (nbr u)
      · funext u j
        exact transcript_pdmmProtocol_zero G a c xUp hxUp T (S ω) (Z₀ ω) u j

/-- The `(T + 1)`-round `DistributedProtocol` instance for PDMM maximum consensus (Algorithm 1). -/
noncomputable def pdmmMaxProtocol (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (T : ℕ) :
    DistributedProtocol V G ℝ (fun i ↦ G.neighborFinset i → ℝ) (T + 1) :=
  pdmmProtocol G a c (pdmmMaxXUpdate G a c) (measurable_pdmmMaxXUpdate_fn G a c) T

/-- The `(T + 1)`-round `DistributedProtocol` instance for PDMM median consensus (Algorithm 3). -/
noncomputable def pdmmMedProtocol (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V → V → ℝ) (c : ℝ) (T : ℕ) :
    DistributedProtocol V G ℝ (fun i ↦ G.neighborFinset i → ℝ) (T + 1) :=
  pdmmProtocol G a c (pdmmMedXUpdate G a c) (measurable_pdmmMedXUpdate_fn G a c) T

/-- Protocol-to-trajectory mutual-information equivalence for `pdmmMaxProtocol`. -/
theorem mutualInfoRV_adversaryObs_pdmmMaxProtocol
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (hdeg : ∀ i : V, 0 < G.degree i) (V_c : Finset V) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {S : Ω → V → ℝ} (hS : AEMeasurable S Q)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ Q) (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs (pdmmMaxProtocol G a c T) V_c (S ω) (Z₀ ω)) Q =
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
          (fun t ↦ (pdmmMaxTrajectory G a c (S ω) (Z₀ ω) t.1).1)) Q :=
  mutualInfoRV_adversaryObs_pdmmProtocol G a c (pdmmMaxXUpdate G a c) _ hdeg V_c T Q hS hZ₀ i

/-- Protocol-to-trajectory mutual-information equivalence for `pdmmMedProtocol`. -/
theorem mutualInfoRV_adversaryObs_pdmmMedProtocol
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V → V → ℝ) (c : ℝ)
    (hdeg : ∀ i : V, 0 < G.degree i) (V_c : Finset V) (T : ℕ)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {S : Ω → V → ℝ} (hS : AEMeasurable S Q)
    {Z₀ : Ω → ∀ i : V, G.neighborFinset i → ℝ} (hZ₀ : AEMeasurable Z₀ Q) (i : V) :
    mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ adversaryObs (pdmmMedProtocol G a c T) V_c (S ω) (Z₀ ω)) Q =
      mutualInfoRV (fun ω ↦ S ω i)
        (fun ω ↦ pdmmObs G V_c T (S ω) (Z₀ ω)
          (fun t ↦ (pdmmMedTrajectory G a c (S ω) (Z₀ ω) t.1).1)) Q :=
  mutualInfoRV_adversaryObs_pdmmProtocol G a c (pdmmMedXUpdate G a c) _ hdeg V_c T Q hS hZ₀ i

end PDMMObservationAndEmbedding

end Papers.arxiv_2601_13001
