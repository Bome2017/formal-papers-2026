module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias Alvo, Daniel Russo, Yash Kanoria,
   "Policy Optimization in Hybrid Discrete-Continuous Action Spaces via Mixed Gradients",
   arXiv:2605.14297 (v1), https://arxiv.org/abs/2605.14297. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14297.PiecewiseSmooth
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Benchmark Hybrid MDP Examples: Joint Replenishment Problem and Switched LQR

Formalizations of Example 1 (Joint Replenishment Problem, `\label{ex:jrp}`,
`\label{appendix:jrp-model}`, `\label{appendix:jrp-reformulation}`, including the exact
$\{0\}^p$ vs $\mathbb{R}_{\ge 0}^p \setminus \{0\}^p$ partition and $\epsilon$-hypercube
relaxation) and Example 2 (Switched LQR, `\label{ex:slqr}`).

## Source correspondence

Corresponds to `neurips_2026.tex` (`arXiv:2605.14297v1`):
`\label{ex:jrp}` (lines 303--321), `\label{ex:slqr}` (lines 323--335),
`\label{appendix:jrp-model}` and `\label{appendix:jrp-reformulation}` (lines 808--946).
-/

public section
noncomputable section

namespace Papers.arxiv_2605_14297

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace Topology Papers.arxiv_2605_14297

/-! ### 1. Shared Euclidean Calculus & Hyperplane Helpers -/

private lemma measurable_euclCoord' (d : ℕ) (i : Fin d) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable

private lemma differentiableAt_euclCoord' (d : ℕ) (i : Fin d) (x₀ : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) x₀ := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
  exact (show (fun x ↦ x i) = ⇑L from by ext x; simp [L]) ▸ L.differentiableAt

private lemma differentiableAt_toLp' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) {f : E → Fin d → ℝ} {x₀ : E}
    (hf : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ f y i) x₀) :
    DifferentiableAt ℝ (fun y ↦ WithLp.toLp 2 (f y)) x₀ := by
  let L : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
  exact (show (fun y ↦ WithLp.toLp 2 (f y)) = ⇑L ∘ f from by ext y i; simp [L]) ▸
    L.differentiableAt.comp x₀ (differentiableAt_pi.mpr hf)

private lemma differentiableAt_max_zero' {x : ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (fun y : ℝ ↦ max y 0) x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [isOpen_Iio.mem_nhds hlt] with y hy; exact max_eq_right hy.le)
  · exact differentiableAt_id.congr_of_eventuallyEq
      (by filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy; exact max_eq_left hy.le)

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) : Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  suffices ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih => simp only [Finset.sum_insert has]; exact (hf a).add ih

private lemma differentiableAt_sum_univ {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] {f : ι → E → ℝ} {x : E} (hf : ∀ i, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∑ i : ι, f i y) x := by
  classical
  suffices ∀ s : Finset ι, DifferentiableAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | @insert a s has ih => simp only [Finset.sum_insert has]; exact (hf a).fun_add ih

private lemma ae_eucl_fst_coord_ne {dS p : ℕ} (i : Fin dS) (c : ℝ) :
    ∀ᵐ sb ∂(volume : Measure (EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p))),
      sb.1 i ≠ c := by
  have _ := isAddHaarMeasure_volume_pi (Fin dS)
  let H : AffineSubspace ℝ (Fin dS → ℝ) :=
    AffineSubspace.mk' (fun _ ↦ c) (LinearMap.ker (LinearMap.proj i))
  have hzero_pi : volume {v : Fin dS → ℝ | v i = c} = 0 :=
    (show {v : Fin dS → ℝ | v i = c} = (H : Set (Fin dS → ℝ)) by
      ext v; simp [H, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_zero]) ▸
      Measure.addHaar_affineSubspace volume H (fun htop ↦ by
        have hm : Function.update (fun _ : Fin dS ↦ c) i (c + 1) ∈ H := htop ▸ trivial
        simp [H, AffineSubspace.mem_mk', vsub_eq_sub] at hm)
  have hzero_eucl : volume {s : EuclideanSpace ℝ (Fin dS) | s i = c} = 0 := by
    have hm_pi : NullMeasurableSet {v : Fin dS → ℝ | v i = c} volume :=
      (((continuous_apply i).measurable : Measurable (fun v : Fin dS → ℝ ↦ v i))
        (measurableSet_singleton c)).nullMeasurableSet
    rw [show {s : EuclideanSpace ℝ (Fin dS) | s i = c} =
        WithLp.ofLp ⁻¹' {v : Fin dS → ℝ | v i = c} from rfl,
      (PiLp.volume_preserving_ofLp (ι := Fin dS)).measure_preimage hm_pi, hzero_pi]
  exact ae_iff.mpr (by
    rw [show {sb : EuclideanSpace ℝ (Fin dS) × EuclideanSpace ℝ (Fin p) | ¬sb.1 i ≠ c} =
        {s : EuclideanSpace ℝ (Fin dS) | s i = c} ×ˢ univ from by ext ⟨s, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, hzero_eucl, zero_mul])

/-! ### 2. Example 1 & Appendix A.4: Joint Replenishment Problem (`ex:jrp`) -/

/-- Parameters for the $p$-product Joint Replenishment Problem with lead time $L = m + 1$. -/
structure JRPParams (p m : ℕ) where
  /-- Per-product linear underage cost $u_k$. -/
  u : Fin p → ℝ
  /-- Per-product linear holding cost $h_k$. -/
  h : Fin p → ℝ
  /-- Shared fixed ordering cost $K$. -/
  K : ℝ

/-- On-hand inventory coordinate $I^k$ extracted from JRP state $s \in \mathbb{R}^{p(m+1)}$. -/
def jrpInv {p m : ℕ} (s : EuclideanSpace ℝ (Fin (p * (m + 1)))) (k : Fin p) : ℝ :=
  s (finProdFinEquiv (k, 0))
@[simp] lemma jrpInv_apply {p m : ℕ} (s : EuclideanSpace ℝ (Fin (p * (m + 1)))) (k : Fin p) :
    jrpInv s k = s (finProdFinEquiv (k, 0)) := by rfl

/-- Outstanding pipeline order $Q_j^k$ for slot $j \in \mathrm{Fin}\,m$ and product $k$. -/
def jrpPipe {p m : ℕ} (s : EuclideanSpace ℝ (Fin (p * (m + 1)))) (j : Fin m) (k : Fin p) : ℝ :=
  s (finProdFinEquiv (k, j.succ))
@[simp] lemma jrpPipe_apply {p m : ℕ} (s : EuclideanSpace ℝ (Fin (p * (m + 1))))
    (j : Fin m) (k : Fin p) : jrpPipe s j k = s (finProdFinEquiv (k, j.succ)) := by rfl

/-- Valid JRP state set $\mathcal{S} = \{s = (I, Q) \mid Q \ge 0\}$. -/
def jrpStateSet (p m : ℕ) : Set (EuclideanSpace ℝ (Fin (p * (m + 1)))) :=
  {s | ∀ j k, 0 ≤ jrpPipe s j k}
lemma jrpStateSet_def (p m : ℕ) : jrpStateSet p m =
    {s : EuclideanSpace ℝ (Fin (p * (m + 1))) | ∀ j k, 0 ≤ jrpPipe s j k} := by rfl
@[simp] lemma mem_jrpStateSet {p m : ℕ} {s : EuclideanSpace ℝ (Fin (p * (m + 1)))} :
    s ∈ jrpStateSet p m ↔ ∀ j k, 0 ≤ jrpPipe s j k := by rfl

/-- Feasible continuous order vector set $\mathbb{R}_+^p$. -/
def jrpActionSet (p : ℕ) : Set (EuclideanSpace ℝ (Fin p)) := {a | ∀ k, 0 ≤ a k}
lemma jrpActionSet_def (p : ℕ) :
    jrpActionSet p = {a : EuclideanSpace ℝ (Fin p) | ∀ k, 0 ≤ a k} := by rfl
@[simp] lemma mem_jrpActionSet {p : ℕ} {a : EuclideanSpace ℝ (Fin p)} :
    a ∈ jrpActionSet p ↔ ∀ k, 0 ≤ a k := by rfl

/-- JRP state transition shifting inventory and the $m$-slot order pipeline. -/
def jrpStep {p m : ℕ} (s : EuclideanSpace ℝ (Fin (p * (m + 1))))
    (a ξ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin (p * (m + 1))) :=
  WithLp.toLp 2 fun idx ↦ let kr := finProdFinEquiv.symm idx
    if h : kr.2.1 + 1 < m + 1 then
      if kr.2 = 0 then jrpInv s kr.1 - ξ kr.1 + s (finProdFinEquiv (kr.1, ⟨1, by omega⟩))
      else s (finProdFinEquiv (kr.1, ⟨kr.2.1 + 1, h⟩))
    else if kr.2 = 0 then jrpInv s kr.1 - ξ kr.1 + a kr.1 else a kr.1
lemma jrpStep_def {p m : ℕ} (s : EuclideanSpace ℝ (Fin (p * (m + 1))))
    (a ξ : EuclideanSpace ℝ (Fin p)) : jrpStep s a ξ = WithLp.toLp 2 fun idx ↦
    let kr := finProdFinEquiv.symm idx
    if h : kr.2.1 + 1 < m + 1 then
      if kr.2 = 0 then jrpInv s kr.1 - ξ kr.1 + s (finProdFinEquiv (kr.1, ⟨1, by omega⟩))
      else s (finProdFinEquiv (kr.1, ⟨kr.2.1 + 1, h⟩))
    else if kr.2 = 0 then jrpInv s kr.1 - ξ kr.1 + a kr.1 else a kr.1 := by rfl
@[simp] lemma jrpStep_apply {p m : ℕ} (s : EuclideanSpace ℝ (Fin (p * (m + 1))))
    (a ξ : EuclideanSpace ℝ (Fin p)) : jrpStep s a ξ = WithLp.toLp 2 fun idx ↦
    let kr := finProdFinEquiv.symm idx
    if h : kr.2.1 + 1 < m + 1 then
      if kr.2 = 0 then jrpInv s kr.1 - ξ kr.1 + s (finProdFinEquiv (kr.1, ⟨1, by omega⟩))
      else s (finProdFinEquiv (kr.1, ⟨kr.2.1 + 1, h⟩))
    else if kr.2 = 0 then jrpInv s kr.1 - ξ kr.1 + a kr.1 else a kr.1 := by rfl
/-- When $L = 1$ ($m = 0$), `jrpStep` updates $I_{t+1}^k = I_t^k - \xi_t^k + a_t^k$. -/
lemma jrpInv_jrpStep_zero {p : ℕ} (s : EuclideanSpace ℝ (Fin (p * (0 + 1))))
    (a ξ : EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    jrpInv (jrpStep s a ξ) k = jrpInv s k - ξ k + a k := by
  simp only [jrpInv_apply, jrpStep_apply, Equiv.symm_apply_apply]; simp
/-- When $L = m' + 2 \ge 2$ ($m = m' + 1$), `jrpStep` updates
$I_{t+1}^k = I_t^k - \xi_t^k + Q_{t,0}^k$. -/
lemma jrpInv_jrpStep_succ {p m' : ℕ} (s : EuclideanSpace ℝ (Fin (p * (m' + 1 + 1))))
    (a ξ : EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    jrpInv (jrpStep s a ξ) k = jrpInv s k - ξ k + jrpPipe s 0 k := by
  simp only [jrpInv_apply, jrpStep_apply, Equiv.symm_apply_apply, jrpPipe_apply]; simp
/-- When $L = m' + 2 \ge 2$, `jrpStep` shifts pipeline slot $j + 1$ into slot `castSucc j`. -/
lemma jrpPipe_jrpStep_castSucc {p m' : ℕ}
    (s : EuclideanSpace ℝ (Fin (p * (m' + 1 + 1)))) (a ξ : EuclideanSpace ℝ (Fin p))
    (j : Fin m') (k : Fin p) :
    jrpPipe (jrpStep s a ξ) (Fin.castSucc j) k = jrpPipe s j.succ k := by
  have h1 : (Fin.castSucc j).succ.1 + 1 < m' + 2 := by simp [j.isLt]
  simp only [jrpPipe_apply, jrpStep_apply, Equiv.symm_apply_apply, h1, ↓reduceDIte,
    Fin.succ_ne_zero, ↓reduceIte]
  exact congrArg (fun r ↦ s (finProdFinEquiv (k, r))) (Fin.ext (by simp))
/-- When $L = m' + 2 \ge 2$, `jrpStep` places $a^k$ into the last pipeline slot `Fin.last m'`. -/
lemma jrpPipe_jrpStep_last {p m' : ℕ}
    (s : EuclideanSpace ℝ (Fin (p * (m' + 1 + 1)))) (a ξ : EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    jrpPipe (jrpStep s a ξ) (Fin.last m') k = a k := by
  simp only [jrpPipe_apply, jrpStep_apply, Equiv.symm_apply_apply]; simp
/-- Linear holding and underage cost sum $\sum_k [u_k(\xi_k - I_k)^+ + h_k(I_k - \xi_k)^+]$. -/
def jrpHoldingCost {p m : ℕ} (P : JRPParams p m)
    (s : EuclideanSpace ℝ (Fin (p * (m + 1)))) (ξ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ k : Fin p, (P.u k * max (ξ k - jrpInv s k) 0 + P.h k * max (jrpInv s k - ξ k) 0)
@[simp] lemma jrpHoldingCost_apply {p m : ℕ} (P : JRPParams p m)
    (s : EuclideanSpace ℝ (Fin (p * (m + 1)))) (ξ : EuclideanSpace ℝ (Fin p)) :
    jrpHoldingCost P s ξ = ∑ k : Fin p,
      (P.u k * max (ξ k - jrpInv s k) 0 + P.h k * max (jrpInv s k - ξ k) 0) := by rfl
/-- Original JRP stage cost `jrpHoldingCost P s ξ + K · 1{∑ a_k > 0}` (`appendix:jrp-model`). -/
def jrpCost {p m : ℕ} (P : JRPParams p m)
    (s : EuclideanSpace ℝ (Fin (p * (m + 1)))) (a ξ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  jrpHoldingCost P s ξ + if 0 < ∑ k : Fin p, a k then P.K else 0
@[simp] lemma jrpCost_apply {p m : ℕ} (P : JRPParams p m)
    (s : EuclideanSpace ℝ (Fin (p * (m + 1)))) (a ξ : EuclideanSpace ℝ (Fin p)) :
    jrpCost P s a ξ = jrpHoldingCost P s ξ + if 0 < ∑ k : Fin p, a k then P.K else 0 := by rfl
private abbrev JRPState (p m : ℕ) := EuclideanSpace ℝ (Fin (p * (m + 1)))
private abbrev JRPAct (p : ℕ) := EuclideanSpace ℝ (Fin p)
private abbrev JRPSB (p m : ℕ) := JRPState p m × JRPAct p
private abbrev JRPSAΞ (p m : ℕ) := JRPSB p m × JRPAct p
private lemma jrpStep_mem_stateSet_of_nonneg {p m : ℕ} {s : JRPState p m} (hs : s ∈ jrpStateSet p m)
    {a : JRPAct p} (ha : ∀ k, 0 ≤ a k) (ξ : JRPAct p) : jrpStep s a ξ ∈ jrpStateSet p m := by
  intro j k; simp only [jrpPipe_apply, jrpStep_apply, Equiv.symm_apply_apply,
    Fin.succ_ne_zero, ↓reduceIte]
  split_ifs with h <;> [exact hs ⟨j.1 + 1, by simpa [Fin.val_succ] using h⟩ k; exact ha k]
private lemma jrpStep_zero_mem_stateSet {p m : ℕ} {s : JRPState p m} (hs : s ∈ jrpStateSet p m)
    (ξ : JRPAct p) : jrpStep s 0 ξ ∈ jrpStateSet p m :=
  jrpStep_mem_stateSet_of_nonneg hs (fun _ ↦ by simp) ξ
private lemma differentiableAt_jrpStep {p m : ℕ} (x₀ : JRPSAΞ p m) :
    DifferentiableAt ℝ (fun x : JRPSAΞ p m ↦ jrpStep x.1.1 x.1.2 x.2) x₀ := by
  have hs (i) : DifferentiableAt ℝ (fun x : JRPSAΞ p m ↦ x.1.1 i) x₀ :=
    (differentiableAt_euclCoord' (p * (m + 1)) i x₀.1.1).comp x₀
      (differentiableAt_fst.comp x₀ differentiableAt_fst)
  have ha (k) : DifferentiableAt ℝ (fun x : JRPSAΞ p m ↦ x.1.2 k) x₀ :=
    (differentiableAt_euclCoord' p k x₀.1.2).comp x₀
      (differentiableAt_snd.comp x₀ differentiableAt_fst)
  have hξ (k) : DifferentiableAt ℝ (fun x : JRPSAΞ p m ↦ x.2 k) x₀ :=
    (differentiableAt_euclCoord' p k x₀.2).comp x₀ differentiableAt_snd
  refine differentiableAt_toLp' (p * (m + 1)) fun idx ↦ ?_
  change DifferentiableAt ℝ (fun x : JRPSAΞ p m ↦ jrpStep x.1.1 x.1.2 x.2 idx) x₀
  let k := (finProdFinEquiv.symm idx).1
  simp only [jrpStep_apply, PiLp.toLp_apply, jrpInv_apply]
  by_cases h1 : (finProdFinEquiv.symm idx).2.1 + 1 < m + 1 <;> simp only [h1, ↓reduceDIte] <;>
    by_cases h2 : (finProdFinEquiv.symm idx).2 = 0 <;> simp only [h2, ↓reduceIte]
  · exact ((hs (finProdFinEquiv (k, 0))).fun_sub (hξ k)).fun_add
      (hs (finProdFinEquiv (k, ⟨1, by omega⟩)))
  · exact hs (finProdFinEquiv (k, ⟨(finProdFinEquiv.symm idx).2.1 + 1, h1⟩))
  · exact ((hs (finProdFinEquiv (k, 0))).fun_sub (hξ k)).fun_add (ha k)
  · exact ha k
private lemma continuous_jrpStep {p m : ℕ} :
    Continuous (fun x : JRPSAΞ p m ↦ jrpStep x.1.1 x.1.2 x.2) :=
  continuous_iff_continuousAt.mpr fun x ↦ (differentiableAt_jrpStep x).continuousAt

private lemma measurable_jrpHoldingCost {p m : ℕ} (P : JRPParams p m) :
    Measurable (fun sξ : JRPState p m × JRPAct p ↦ jrpHoldingCost P sξ.1 sξ.2) := by
  simp only [jrpHoldingCost_apply]; refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  have hs := (measurable_euclCoord' (p * (m + 1)) (finProdFinEquiv (k, 0))).comp
    (measurable_fst : Measurable (Prod.fst : JRPState p m × JRPAct p → JRPState p m))
  have hξ := (measurable_euclCoord' p k).comp
    (measurable_snd : Measurable (Prod.snd : JRPState p m × JRPAct p → JRPAct p))
  exact (Measurable.mul measurable_const ((hξ.sub hs).max measurable_const)).add
    (Measurable.mul measurable_const ((hs.sub hξ).max measurable_const))
private lemma measurable_jrpCost {p m : ℕ} (P : JRPParams p m) :
    Measurable (fun saξ : JRPSAΞ p m ↦ jrpCost P saξ.1.1 saξ.1.2 saξ.2) :=
  have hhold := (measurable_jrpHoldingCost P).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hsum : Measurable (fun saξ : JRPSAΞ p m ↦ ∑ k : Fin p, saξ.1.2 k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_euclCoord' p k).comp (measurable_snd.comp measurable_fst)
  hhold.add (Measurable.ite (hsum measurableSet_Ioi) measurable_const measurable_const)
private lemma differentiableAt_jrpStep_branch {p m : ℕ} (x : Fin 2) (ξ : JRPAct p)
    (sb : JRPSB p m) : DifferentiableAt ℝ
      (fun sb' : JRPSB p m ↦ jrpStep sb'.1 (if x = 1 then sb'.2 else 0) ξ) sb := by
  by_cases hx : x = 1
  · have h : DifferentiableAt ℝ (fun sb' : JRPSB p m ↦ (sb', ξ)) sb :=
      differentiableAt_id.prodMk (differentiableAt_const ξ)
    simp only [hx, ↓reduceIte]; exact (differentiableAt_jrpStep (sb, ξ)).comp
      (g := fun y : JRPSAΞ p m ↦ jrpStep y.1.1 y.1.2 y.2) sb h
  · have h : DifferentiableAt ℝ (fun sb' : JRPSB p m ↦ ((sb'.1, (0 : JRPAct p)), ξ)) sb :=
      (differentiableAt_fst.prodMk (differentiableAt_const (0 : JRPAct p))).prodMk
        (differentiableAt_const ξ)
    simp only [hx, ↓reduceIte]; exact (differentiableAt_jrpStep ((sb.1, (0 : JRPAct p)), ξ)).comp
      (g := fun y : JRPSAΞ p m ↦ jrpStep y.1.1 y.1.2 y.2) sb h
private lemma continuous_jrpStep_branch {p m : ℕ} (x : Fin 2) (ξ : JRPAct p) :
    Continuous (fun sb : JRPSB p m ↦ jrpStep sb.1 (if x = 1 then sb.2 else 0) ξ) :=
  continuous_iff_continuousAt.mpr fun sb ↦ (differentiableAt_jrpStep_branch x ξ sb).continuousAt
private lemma continuous_jrpHoldingCost_joint {p m : ℕ} (P : JRPParams p m) (ξ : JRPAct p) :
    Continuous (fun sb : JRPSB p m ↦ jrpHoldingCost P sb.1 ξ) := by
  simp only [jrpHoldingCost_apply]; refine continuous_sum_univ fun k ↦ ?_
  have hs : Continuous (fun sb : JRPSB p m ↦ jrpInv sb.1 k) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (finProdFinEquiv (k, 0))).comp continuous_fst
  exact (Continuous.mul continuous_const (((continuous_const (y := ξ k)).sub hs).max
    continuous_const)).add (Continuous.mul continuous_const
      ((hs.sub (continuous_const (y := ξ k))).max continuous_const))
private lemma ae_differentiableAt_jrpHoldingCost_joint {p m : ℕ} (P : JRPParams p m)
    (ξ : JRPAct p) : ∀ᵐ sb ∂(volume : Measure (JRPSB p m)),
      DifferentiableAt ℝ (fun sb' : JRPSB p m ↦ jrpHoldingCost P sb'.1 ξ) sb := by
  filter_upwards [ae_all_iff.mpr fun k : Fin p ↦
    ae_eucl_fst_coord_ne (finProdFinEquiv (k, 0)) (ξ k)] with sb hne
  simp only [jrpHoldingCost_apply]; refine differentiableAt_sum_univ fun k ↦ ?_
  have hk : DifferentiableAt ℝ (fun sb' : JRPSB p m ↦ jrpInv sb'.1 k) sb :=
    (differentiableAt_euclCoord' (p * (m + 1)) (finProdFinEquiv (k, 0)) sb.1).comp
      sb differentiableAt_fst
  exact ((differentiableAt_const (P.u k)).fun_mul ((differentiableAt_max_zero'
    (sub_ne_zero.mpr (hne k).symm)).comp sb ((differentiableAt_const (ξ k)).fun_sub hk))).fun_add
    ((differentiableAt_const (P.h k)).fun_mul ((differentiableAt_max_zero'
      (sub_ne_zero.mpr (hne k))).comp sb (hk.fun_sub (differentiableAt_const (ξ k)))))
private lemma jrpHybrid_hasSmooth {p m : ℕ} (P : JRPParams p m)
    (M : HybridMDP (p * (m + 1)) p (Fin 2) (JRPAct p))
    (hc : M.cost = fun s xb ξ ↦ jrpHoldingCost P s ξ + if xb.1 = 1 then P.K else 0)
    (hs : M.step = fun s xb ξ ↦ jrpStep s (if xb.1 = 1 then xb.2 else 0) ξ) :
    M.HasSmoothContinuousDynamics where
  continuousOn_step x ξ := by rw [hs]; exact (continuous_jrpStep_branch x ξ).continuousOn
  continuousOn_cost x ξ := by
    rw [hc]; exact (show Continuous (fun sb : JRPSB p m ↦
      jrpHoldingCost P sb.1 ξ + if x = 1 then P.K else 0) from
        (continuous_jrpHoldingCost_joint P ξ).add continuous_const).continuousOn
  ae_differentiableWithinAt_step x ξ := by
    rw [hs]; exact Filter.Eventually.of_forall fun sb ↦
      (differentiableAt_jrpStep_branch x ξ sb).differentiableWithinAt
  ae_differentiableWithinAt_cost x ξ := by
    rw [hc]; filter_upwards [ae_restrict_of_ae (ae_differentiableAt_jrpHoldingCost_joint P ξ)]
      with sb hd
    exact (hd.fun_add (differentiableAt_const (if x = 1 then P.K else 0))).differentiableWithinAt

/-- Appendix A.4.1 exact PS-MDP partition of $\mathbb{R}_+^p$: $\mathcal{B}^0 = \{0\}^p$ and
$\mathcal{B}^1 = \mathbb{R}_+^p \setminus \{0\}^p$. -/
def jrpRegion (p : ℕ) : Fin 2 → Set (EuclideanSpace ℝ (Fin p))
  | 0 => {(0 : EuclideanSpace ℝ (Fin p))}
  | 1 => {a | (∀ k, 0 ≤ a k) ∧ 0 < ∑ k : Fin p, a k}
lemma jrpRegion_def (p : ℕ) (x : Fin 2) : jrpRegion p x = match x with
    | 0 => {(0 : EuclideanSpace ℝ (Fin p))}
    | 1 => {a | (∀ k, 0 ≤ a k) ∧ 0 < ∑ k : Fin p, a k} := by rfl
@[simp] lemma mem_jrpRegion_zero {p : ℕ} {a : EuclideanSpace ℝ (Fin p)} :
    a ∈ jrpRegion p 0 ↔ a = 0 := by rfl
@[simp] lemma mem_jrpRegion_one {p : ℕ} {a : EuclideanSpace ℝ (Fin p)} :
    a ∈ jrpRegion p 1 ↔ (∀ k, 0 ≤ a k) ∧ 0 < ∑ k : Fin p, a k := by rfl
private lemma jrpRegion_iUnion (p : ℕ) : (⋃ x : Fin 2, jrpRegion p x) = jrpActionSet p := by
  ext a; simp only [mem_iUnion, mem_jrpActionSet]; constructor
  · rintro ⟨x, hx⟩; fin_cases x <;> [simp [show a = 0 from hx]; exact (mem_jrpRegion_one.mp hx).1]
  · intro ha; by_cases h0 : a = 0
    · exact ⟨0, by simp [h0]⟩
    · refine ⟨1, ha, lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ ha k) (Ne.symm fun hsum ↦ ?_)⟩
      rw [Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ ha k] at hsum
      exact h0 (WithLp.ofLp_injective 2 (funext fun k ↦ hsum k (Finset.mem_univ k)))
private lemma jrpRegion_pairwiseDisjoint (p : ℕ) :
    Pairwise (fun i j : Fin 2 ↦ Disjoint (jrpRegion p i) (jrpRegion p j)) := by
  intro i j hij; rw [Set.disjoint_left]; intro a hai haj
  fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
  · simp [show a = 0 from hai] at haj
  · simp [show a = 0 from haj] at hai
private lemma jrpRegion_isConnected (p : ℕ) [NeZero p] (x : Fin 2) :
    IsConnected (jrpRegion p x) := by
  fin_cases x
  · exact isConnected_singleton
  · refine (convex_iff_forall_pos.mpr fun x hx y hy a b ha hb _ ↦
      show (a • x + b • y) ∈ jrpRegion p 1 from
        ⟨fun k ↦ add_nonneg (mul_nonneg ha.le (hx.1 k)) (mul_nonneg hb.le (hy.1 k)), by
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          exact add_pos (mul_pos ha hx.2) (mul_pos hb hy.2)⟩).isConnected
      ⟨WithLp.toLp 2 (fun _ ↦ 1), fun _ ↦ zero_le_one, by simp [Nat.pos_of_neZero p]⟩
private lemma measurableSet_jrpStateSet (p m : ℕ) : MeasurableSet (jrpStateSet p m) := by
  rw [show jrpStateSet p m = ⋂ j : Fin m, ⋂ k : Fin p,
      (fun s : JRPState p m ↦ s (finProdFinEquiv (k, j.succ))) ⁻¹' Ici 0 by ext s; simp]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
    (measurable_euclCoord' (p * (m + 1)) (finProdFinEquiv (k, j.succ))) measurableSet_Ici
private lemma measurableSet_jrpRegion (p : ℕ) (x : Fin 2) : MeasurableSet (jrpRegion p x) := by
  fin_cases x
  · exact measurableSet_singleton 0
  · change MeasurableSet (jrpRegion p 1)
    rw [show jrpRegion p 1 = (⋂ k : Fin p, (fun a : JRPAct p ↦ a k) ⁻¹' Ici 0) ∩
        (fun a : JRPAct p ↦ ∑ k : Fin p, a k) ⁻¹' Ioi 0 by ext a; simp]
    exact (MeasurableSet.iInter fun k ↦ (measurable_euclCoord' p k) measurableSet_Ici).inter
      ((Finset.measurable_sum Finset.univ fun k _ ↦ measurable_euclCoord' p k) measurableSet_Ioi)
private lemma jrpCost_eq_region {p m : ℕ} (P : JRPParams p m) {x : Fin 2}
    {s : JRPState p m} {b : JRPAct p} (hb : b ∈ jrpRegion p x) (ξ : JRPAct p) :
    jrpCost P s b ξ = jrpHoldingCost P s ξ + if x = 1 then P.K else 0 := by
  fin_cases x <;> [simp [mem_jrpRegion_zero.mp hb]; simp [(mem_jrpRegion_one.mp hb).2]]
private lemma jrpStep_eq_region {p m : ℕ} {x : Fin 2} {s : JRPState p m} {b : JRPAct p}
    (hb : b ∈ jrpRegion p x) (ξ : JRPAct p) :
    jrpStep s b ξ = jrpStep s (if x = 1 then b else 0) ξ := by
  fin_cases x <;> [simp [mem_jrpRegion_zero.mp hb]; simp]

/-- Practical $\epsilon$-hypercube relaxation (`appendix:jrp-reformulation`, lines 887--889):
$\mathcal{B}^0_\epsilon = [0, \epsilon]^p$ and $\mathcal{B}^1 = \mathbb{R}_+^p \setminus \{0\}^p$.
-/
def jrpEpsRegion (p : ℕ) (ε : ℝ) : Fin 2 → Set (EuclideanSpace ℝ (Fin p))
  | 0 => {b | ∀ k, b k ∈ Set.Icc 0 ε}
  | 1 => jrpRegion p 1
lemma jrpEpsRegion_def (p : ℕ) (ε : ℝ) (x : Fin 2) : jrpEpsRegion p ε x = match x with
    | 0 => {b : EuclideanSpace ℝ (Fin p) | ∀ k, b k ∈ Set.Icc 0 ε}
    | 1 => jrpRegion p 1 := by rfl
@[simp] lemma mem_jrpEpsRegion_zero {p : ℕ} {ε : ℝ} {b : EuclideanSpace ℝ (Fin p)} :
    b ∈ jrpEpsRegion p ε 0 ↔ ∀ k, b k ∈ Set.Icc 0 ε := by rfl
@[simp] lemma mem_jrpEpsRegion_one {p : ℕ} {ε : ℝ} {b : EuclideanSpace ℝ (Fin p)} :
    b ∈ jrpEpsRegion p ε 1 ↔ (∀ k, 0 ≤ b k) ∧ 0 < ∑ k : Fin p, b k := by rfl

section JRPModels
variable {p m : ℕ} (P : JRPParams p m)
  (noiseLaw : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure noiseLaw]
include P noiseLaw

/-- Exogenous MDP for the multi-item Joint Replenishment Problem (`appendix:jrp-model`). -/
def jrpExogenousMDP :
    ExogenousMDP (EuclideanSpace ℝ (Fin (p * (m + 1)))) (EuclideanSpace ℝ (Fin p))
      (EuclideanSpace ℝ (Fin p)) where
  stateSet := jrpStateSet p m; actionSet _ := jrpActionSet p; cost := jrpCost P; step := jrpStep
  scenarioLaw := Measure.infinitePi (fun _ : ℕ ↦ noiseLaw); isProb_scenarioLaw := inferInstance
lemma jrpExogenousMDP_def : jrpExogenousMDP P noiseLaw =
    ExogenousMDP.mk (jrpStateSet p m) (fun _ ↦ jrpActionSet p) (jrpCost P) jrpStep
      (Measure.infinitePi (fun _ : ℕ ↦ noiseLaw)) inferInstance := by rfl
@[simp] lemma jrpExogenousMDP_stateSet :
    (jrpExogenousMDP P noiseLaw).stateSet = jrpStateSet p m := by rfl
@[simp] lemma jrpExogenousMDP_actionSet (s : EuclideanSpace ℝ (Fin (p * (m + 1)))) :
    (jrpExogenousMDP P noiseLaw).actionSet s = jrpActionSet p := by rfl
@[simp] lemma jrpExogenousMDP_cost : (jrpExogenousMDP P noiseLaw).cost = jrpCost P := by rfl
@[simp] lemma jrpExogenousMDP_step : (jrpExogenousMDP P noiseLaw).step = jrpStep := by rfl
@[simp] lemma jrpExogenousMDP_scenarioLaw :
    (jrpExogenousMDP P noiseLaw).scenarioLaw = Measure.infinitePi (fun _ : ℕ ↦ noiseLaw) := by rfl

/-- Main-text Hybrid MDP formulation of the JRP (`\label{ex:jrp}`, lines 307--321). -/
def jrpMainTextHybridMDP : HybridMDP (p * (m + 1)) p (Fin 2) (EuclideanSpace ℝ (Fin p)) where
  stateSet := jrpStateSet p m; contActionSet _ := jrpActionSet p
  cost s xb ξ := jrpHoldingCost P s ξ + if xb.1 = 1 then P.K else 0
  step s xb ξ := jrpStep s (if xb.1 = 1 then xb.2 else 0) ξ
  noiseLaw := noiseLaw; isProb_noiseLaw := inferInstance
  measurable_cost x := ((measurable_jrpHoldingCost P).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).add
    (measurable_const (a := if x = 1 then P.K else 0))
  measurable_step x := by
    by_cases hx : x = 1 <;> simp only [hx, ↓reduceIte]
    · exact (continuous_jrpStep (p := p) (m := m)).measurable
    · exact ((continuous_jrpStep (p := p) (m := m)).comp
        (((continuous_fst.comp continuous_fst).prodMk continuous_const).prodMk
          continuous_snd)).measurable
  step_mem_stateSet {_} hs x {_} hb ξ := by
    by_cases hx : x = 1
    · simpa [hx] using jrpStep_mem_stateSet_of_nonneg hs hb ξ
    · simp only [hx, ↓reduceIte]; exact jrpStep_zero_mem_stateSet hs ξ
@[simp] lemma jrpMainTextHybridMDP_stateSet :
    (jrpMainTextHybridMDP P noiseLaw).stateSet = jrpStateSet p m := by rfl
@[simp] lemma jrpMainTextHybridMDP_contActionSet (x : Fin 2) :
    (jrpMainTextHybridMDP P noiseLaw).contActionSet x = jrpActionSet p := by rfl
@[simp] lemma jrpMainTextHybridMDP_cost (s xb ξ) : (jrpMainTextHybridMDP P noiseLaw).cost s xb ξ =
    jrpHoldingCost P s ξ + if xb.1 = 1 then P.K else 0 := by rfl
@[simp] lemma jrpMainTextHybridMDP_step (s xb ξ) : (jrpMainTextHybridMDP P noiseLaw).step s xb ξ =
    jrpStep s (if xb.1 = 1 then xb.2 else 0) ξ := by rfl
/-- `jrpMainTextHybridMDP` satisfies `HybridMDP.HasSmoothContinuousDynamics`. -/
theorem hasSmoothContinuousDynamics_jrpMainTextHybridMDP :
    (jrpMainTextHybridMDP P noiseLaw).HasSmoothContinuousDynamics :=
  jrpHybrid_hasSmooth P (jrpMainTextHybridMDP P noiseLaw) rfl rfl

/-- Exact PS-MDP reformulation of the JRP (`\label{appendix:jrp-reformulation}`). -/
def jrpExactHybridMDP : HybridMDP (p * (m + 1)) p (Fin 2) (EuclideanSpace ℝ (Fin p)) where
  stateSet := jrpStateSet p m; contActionSet := jrpRegion p
  cost s xb ξ := jrpHoldingCost P s ξ + if xb.1 = 1 then P.K else 0
  step s xb ξ := jrpStep s (if xb.1 = 1 then xb.2 else 0) ξ
  noiseLaw := noiseLaw; isProb_noiseLaw := inferInstance
  measurable_cost := (jrpMainTextHybridMDP P noiseLaw).measurable_cost
  measurable_step := (jrpMainTextHybridMDP P noiseLaw).measurable_step
  step_mem_stateSet {_} hs x {b} hb ξ := by
    by_cases hx : x = 1
    · have hb' : b ∈ jrpActionSet p := by rw [← jrpRegion_iUnion]; exact mem_iUnion.mpr ⟨x, hb⟩
      simp only [hx, ↓reduceIte]; exact jrpStep_mem_stateSet_of_nonneg hs hb' ξ
    · simp only [hx, ↓reduceIte]; exact jrpStep_zero_mem_stateSet hs ξ
@[simp] lemma jrpExactHybridMDP_stateSet :
    (jrpExactHybridMDP P noiseLaw).stateSet = jrpStateSet p m := by rfl
@[simp] lemma jrpExactHybridMDP_contActionSet (x : Fin 2) :
    (jrpExactHybridMDP P noiseLaw).contActionSet x = jrpRegion p x := by rfl
@[simp] lemma jrpExactHybridMDP_cost (s xb ξ) : (jrpExactHybridMDP P noiseLaw).cost s xb ξ =
    jrpHoldingCost P s ξ + if xb.1 = 1 then P.K else 0 := by rfl
@[simp] lemma jrpExactHybridMDP_step (s xb ξ) : (jrpExactHybridMDP P noiseLaw).step s xb ξ =
    jrpStep s (if xb.1 = 1 then xb.2 else 0) ξ := by rfl
@[simp] lemma jrpExactHybridMDP_noiseLaw :
    (jrpExactHybridMDP P noiseLaw).noiseLaw = noiseLaw := by rfl
/-- `jrpExactHybridMDP` satisfies `HybridMDP.HasSmoothContinuousDynamics`. -/
theorem hasSmoothContinuousDynamics_jrpExactHybridMDP :
    (jrpExactHybridMDP P noiseLaw).HasSmoothContinuousDynamics :=
  jrpHybrid_hasSmooth P (jrpExactHybridMDP P noiseLaw) rfl rfl

/-- `jrpExogenousMDP` satisfies `HasJointRegionRegularity` on $\mathcal{S} \times \mathcal{B}^x$.
-/
theorem hasJointRegionRegularity_jrpExogenousMDP :
    HasJointRegionRegularity (jrpExogenousMDP P noiseLaw) (jrpRegion p) where
  continuousOn_step x ξ := (continuous_jrpStep_branch x ξ).continuousOn.congr
    (fun _ h ↦ jrpStep_eq_region h.2 ξ)
  continuousOn_cost x ξ := ((continuous_jrpHoldingCost_joint P ξ).add
    continuous_const).continuousOn.congr (fun _ h ↦ jrpCost_eq_region P h.2 ξ)
  ae_differentiableWithinAt_step x ξ := by
    filter_upwards [ae_restrict_mem ((measurableSet_jrpStateSet p m).prod
      (measurableSet_jrpRegion p x))] with sb hmem
    exact (differentiableAt_jrpStep_branch x ξ sb).differentiableWithinAt.congr
      (fun _ h ↦ jrpStep_eq_region h.2 ξ) (jrpStep_eq_region hmem.2 ξ)
  ae_differentiableWithinAt_cost x ξ := by
    filter_upwards [ae_restrict_mem ((measurableSet_jrpStateSet p m).prod
      (measurableSet_jrpRegion p x)),
      ae_restrict_of_ae (ae_differentiableAt_jrpHoldingCost_joint P ξ)] with sb hmem hdiff
    exact (hdiff.fun_add (differentiableAt_const _)).differentiableWithinAt.congr
      (fun _ h ↦ jrpCost_eq_region P h.2 ξ) (jrpCost_eq_region P hmem.2 ξ)

/-- `jrpExogenousMDP` satisfies `IsPSMDP` (`appendix:jrp-reformulation`) when $p \ge 1$. -/
theorem isPSMDP_jrpExogenousMDP [NeZero p] :
    IsPSMDP (jrpExogenousMDP P noiseLaw) (jrpActionSet p) (jrpRegion p) where
  actionSet_eq _ _ := rfl
  step_mem_stateSet {_} hs {_} ha ξ := jrpStep_mem_stateSet_of_nonneg hs ha ξ
  measurable_cost := measurable_jrpCost P
  measurable_step := (continuous_jrpStep (p := p) (m := m)).measurable
  iUnion_eq := jrpRegion_iUnion p; pairwiseDisjoint := jrpRegion_pairwiseDisjoint p
  isConnected_region := jrpRegion_isConnected p
  continuousOn_cost_action x s hs ξ :=
    ((hasJointRegionRegularity_jrpExogenousMDP P noiseLaw).continuousOn_cost x ξ).comp
      (f := fun a : JRPAct p ↦ (s, a)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ha ↦ ⟨hs, ha⟩)
  continuousOn_step_action x s hs ξ :=
    ((hasJointRegionRegularity_jrpExogenousMDP P noiseLaw).continuousOn_step x ξ).comp
      (f := fun a : JRPAct p ↦ (s, a)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ha ↦ ⟨hs, ha⟩)
  ae_differentiableWithinAt_cost_action x s _ ξ := by
    filter_upwards [ae_restrict_mem (measurableSet_jrpRegion p x)] with a ha
    exact (differentiableWithinAt_const _).congr
      (fun _ ha' ↦ jrpCost_eq_region P ha' ξ) (jrpCost_eq_region P ha ξ)
  ae_differentiableWithinAt_step_action x s _ ξ := by
    filter_upwards [ae_restrict_mem (measurableSet_jrpRegion p x)] with a ha
    exact ((differentiableAt_jrpStep_branch x ξ (s, a)).comp a
      ((differentiableAt_const s).prodMk differentiableAt_id)).differentiableWithinAt.congr
      (fun _ ha' ↦ jrpStep_eq_region ha' ξ) (jrpStep_eq_region ha ξ)

private lemma jrpExact_rolloutState_eq
    {π : ℕ → JRPState p m → JRPAct p} {πH : ℕ → JRPState p m → Fin 2 × JRPAct p}
    (hFeasH : (jrpExactHybridMDP P noiseLaw).toExogenousMDP.IsFeasiblePolicy πH)
    (hAct : ∀ ⦃s⦄, s ∈ jrpStateSet p m → ∀ t, (πH t s).2 = π t s)
    {s₀ : JRPState p m} (hs₀ : s₀ ∈ (jrpExogenousMDP P noiseLaw).stateSet) (ξ : ℕ → JRPAct p) :
    ∀ t, (jrpExactHybridMDP P noiseLaw).toExogenousMDP.rolloutState πH s₀ ξ t =
      (jrpExogenousMDP P noiseLaw).rolloutState π s₀ ξ t
  | 0 => by simp
  | t + 1 => by
    have ih := jrpExact_rolloutState_eq hFeasH hAct hs₀ ξ t
    have hmem := (jrpExactHybridMDP P noiseLaw).toExogenousMDP_rolloutState_mem_stateSet
      hFeasH hs₀ ξ t
    let st := (jrpExactHybridMDP P noiseLaw).toExogenousMDP.rolloutState πH s₀ ξ t
    have hreg : (πH t st).2 ∈ jrpRegion p (πH t st).1 := by
      simpa [HybridMDP.toExogenousMDP_actionSet] using
        (ExogenousMDP.isFeasiblePolicy_iff.mp hFeasH)
          (by simpa [HybridMDP.toExogenousMDP_stateSet] using hmem) t
    simp only [ExogenousMDP.rolloutState_succ, HybridMDP.toExogenousMDP_step,
      jrpExactHybridMDP_step, jrpExogenousMDP_step]
    rw [← ih, ← hAct hmem t]; exact (jrpStep_eq_region hreg (ξ t)).symm

private lemma jrpExact_rollout_eq
    (hScenario : (jrpExogenousMDP P noiseLaw).scenarioLaw =
      (jrpExactHybridMDP P noiseLaw).toExogenousMDP.scenarioLaw)
    {π : ℕ → JRPState p m → JRPAct p} {πH : ℕ → JRPState p m → Fin 2 × JRPAct p}
    (hFeasH : (jrpExactHybridMDP P noiseLaw).toExogenousMDP.IsFeasiblePolicy πH)
    (hAct : ∀ ⦃s⦄, s ∈ jrpStateSet p m → ∀ t, (πH t s).2 = π t s) :
    (∀ s₀ ∈ (jrpExogenousMDP P noiseLaw).stateSet, ∀ ξ t,
      (jrpExactHybridMDP P noiseLaw).toExogenousMDP.rolloutState πH s₀ ξ t =
        (jrpExogenousMDP P noiseLaw).rolloutState π s₀ ξ t ∧
      (jrpExactHybridMDP P noiseLaw).toExogenousMDP.rolloutCost πH s₀ ξ t =
        (jrpExogenousMDP P noiseLaw).rolloutCost π s₀ ξ t) ∧
    (∀ T γ, ∀ s₀ ∈ (jrpExogenousMDP P noiseLaw).stateSet,
      (jrpExactHybridMDP P noiseLaw).toExogenousMDP.finiteHorizonObjective T γ s₀ πH =
        (jrpExogenousMDP P noiseLaw).finiteHorizonObjective T γ s₀ π) := by
  have hCost (s₀) (hs₀ : s₀ ∈ (jrpExogenousMDP P noiseLaw).stateSet) (ξ t) :
      (jrpExactHybridMDP P noiseLaw).toExogenousMDP.rolloutCost πH s₀ ξ t =
        (jrpExogenousMDP P noiseLaw).rolloutCost π s₀ ξ t := by
    have hmem := (jrpExactHybridMDP P noiseLaw).toExogenousMDP_rolloutState_mem_stateSet
      hFeasH hs₀ ξ t
    let st := (jrpExactHybridMDP P noiseLaw).toExogenousMDP.rolloutState πH s₀ ξ t
    have hreg : (πH t st).2 ∈ jrpRegion p (πH t st).1 := by
      simpa [HybridMDP.toExogenousMDP_actionSet] using
        (ExogenousMDP.isFeasiblePolicy_iff.mp hFeasH)
          (by simpa [HybridMDP.toExogenousMDP_stateSet] using hmem) t
    simp only [ExogenousMDP.rolloutCost_apply,
      ← jrpExact_rolloutState_eq P noiseLaw hFeasH hAct hs₀ ξ t, HybridMDP.toExogenousMDP_cost,
      jrpExactHybridMDP_cost, jrpExogenousMDP_cost]
    rw [← hAct hmem t]; exact (jrpCost_eq_region P hreg (ξ t)).symm
  exact ⟨fun s₀ hs₀ ξ t ↦ ⟨jrpExact_rolloutState_eq P noiseLaw hFeasH hAct hs₀ ξ t,
      hCost s₀ hs₀ ξ t⟩, fun T γ s₀ hs₀ ↦ by
    simp only [ExogenousMDP.finiteHorizonObjective_def, hScenario]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦
      Finset.sum_congr rfl fun t _ ↦ by rw [hCost s₀ hs₀ ξ t])⟩

/-- Exact bidirectional policy, trajectory, cost, and finite-horizon objective equivalence between
`jrpExogenousMDP` and `jrpExactHybridMDP` (`\label{appendix:jrp-reformulation}`). -/
theorem jrp_exact_hybrid_equivalence [NeZero p] :
    let Mexo := jrpExogenousMDP P noiseLaw
    let Mhyb := jrpExactHybridMDP P noiseLaw
    Mhyb.HasSmoothContinuousDynamics ∧
      (∀ π, Mexo.IsFeasiblePolicy π →
        ∃ πH, Mhyb.toExogenousMDP.IsFeasiblePolicy πH ∧
          (∀ s₀ ∈ Mexo.stateSet, ∀ ξ t,
            Mhyb.toExogenousMDP.rolloutState πH s₀ ξ t = Mexo.rolloutState π s₀ ξ t ∧
            Mhyb.toExogenousMDP.rolloutCost πH s₀ ξ t = Mexo.rolloutCost π s₀ ξ t) ∧
          (∀ T γ, ∀ s₀ ∈ Mexo.stateSet,
            Mhyb.toExogenousMDP.finiteHorizonObjective T γ s₀ πH =
              Mexo.finiteHorizonObjective T γ s₀ π)) ∧
      (∀ πH, Mhyb.toExogenousMDP.IsFeasiblePolicy πH →
        ∃ π, Mexo.IsFeasiblePolicy π ∧
          (∀ s₀ ∈ Mexo.stateSet, ∀ ξ t,
            Mexo.rolloutState π s₀ ξ t = Mhyb.toExogenousMDP.rolloutState πH s₀ ξ t ∧
            Mexo.rolloutCost π s₀ ξ t = Mhyb.toExogenousMDP.rolloutCost πH s₀ ξ t) ∧
          (∀ T γ, ∀ s₀ ∈ Mexo.stateSet,
            Mexo.finiteHorizonObjective T γ s₀ π =
              Mhyb.toExogenousMDP.finiteHorizonObjective T γ s₀ πH)) := by
  have hPS := isPSMDP_jrpExogenousMDP P noiseLaw
  refine ⟨hasSmoothContinuousDynamics_jrpExactHybridMDP P noiseLaw, ?_, ?_⟩
  · intro π hFeas; let πH := psmdpToHybridPolicy hPS π
    have hFeasH : (jrpExactHybridMDP P noiseLaw).toExogenousMDP.IsFeasiblePolicy πH := by
      rw [ExogenousMDP.isFeasiblePolicy_iff]; intro s hs t
      simp only [HybridMDP.toExogenousMDP_stateSet, jrpExactHybridMDP_stateSet] at hs
      simpa [πH, HybridMDP.toExogenousMDP_actionSet] using
        psmdpRegionIndex_mem hPS ((ExogenousMDP.isFeasiblePolicy_iff.mp hFeas) hs t)
    have hrc := jrpExact_rollout_eq P noiseLaw (by simp) hFeasH
      (fun s _ t ↦ show (psmdpToHybridPolicy hPS π t s).2 = π t s by simp)
    exact ⟨πH, hFeasH, hrc.1, hrc.2⟩
  · intro πH hFeasH; let π := hybridToPSMDPPolicy (J := 2) πH
    have hFeas : (jrpExogenousMDP P noiseLaw).IsFeasiblePolicy π := by
      rw [ExogenousMDP.isFeasiblePolicy_iff]; intro s hs t
      have hb : (πH t s).2 ∈ jrpRegion p (πH t s).1 := by
        simpa [HybridMDP.toExogenousMDP_stateSet, HybridMDP.toExogenousMDP_actionSet] using
          (ExogenousMDP.isFeasiblePolicy_iff.mp hFeasH) (by simpa using hs) t
      rw [jrpExogenousMDP_actionSet, ← jrpRegion_iUnion]
      simpa [π] using mem_iUnion.mpr ⟨(πH t s).1, hb⟩
    have hrc := jrpExact_rollout_eq P noiseLaw (by simp) hFeasH
      (fun s _ t ↦ show (πH t s).2 = hybridToPSMDPPolicy (J := 2) πH t s by simp)
    exact ⟨π, hFeas, fun s₀ hs₀ ξ t ↦ ⟨(hrc.1 s₀ hs₀ ξ t).1.symm, (hrc.1 s₀ hs₀ ξ t).2.symm⟩,
      fun T γ s₀ hs₀ ↦ (hrc.2 T γ s₀ hs₀).symm⟩

/-- $\epsilon$-hypercube practical Hybrid MDP relaxation of the JRP. -/
def jrpEpsHybridMDP (ε : ℝ) : HybridMDP (p * (m + 1)) p (Fin 2) (EuclideanSpace ℝ (Fin p)) where
  stateSet := jrpStateSet p m; contActionSet := jrpEpsRegion p ε
  cost s xb ξ := jrpHoldingCost P s ξ + if xb.1 = 1 then P.K else 0
  step s xb ξ := jrpStep s (if xb.1 = 1 then xb.2 else 0) ξ
  noiseLaw := noiseLaw; isProb_noiseLaw := inferInstance
  measurable_cost := (jrpMainTextHybridMDP P noiseLaw).measurable_cost
  measurable_step := (jrpMainTextHybridMDP P noiseLaw).measurable_step
  step_mem_stateSet {_} hs x {b} hb ξ := by
    by_cases hx : x = 1
    · have hb1 : b ∈ jrpEpsRegion p ε 1 := by simpa [hx] using hb
      simp only [hx, ↓reduceIte]
      exact jrpStep_mem_stateSet_of_nonneg hs (mem_jrpEpsRegion_one.mp hb1).1 ξ
    · simp only [hx, ↓reduceIte]; exact jrpStep_zero_mem_stateSet hs ξ
@[simp] lemma jrpEpsHybridMDP_stateSet (ε : ℝ) :
    (jrpEpsHybridMDP P noiseLaw ε).stateSet = jrpStateSet p m := by rfl
@[simp] lemma jrpEpsHybridMDP_contActionSet (ε : ℝ) (x : Fin 2) :
    (jrpEpsHybridMDP P noiseLaw ε).contActionSet x = jrpEpsRegion p ε x := by rfl
@[simp] lemma jrpEpsHybridMDP_cost (ε : ℝ) (s xb ξ) : (jrpEpsHybridMDP P noiseLaw ε).cost s xb ξ =
    jrpHoldingCost P s ξ + if xb.1 = 1 then P.K else 0 := by rfl
@[simp] lemma jrpEpsHybridMDP_step (ε : ℝ) (s xb ξ) : (jrpEpsHybridMDP P noiseLaw ε).step s xb ξ =
    jrpStep s (if xb.1 = 1 then xb.2 else 0) ξ := by rfl
/-- `jrpEpsHybridMDP` satisfies `HybridMDP.HasSmoothContinuousDynamics`. -/
theorem hasSmoothContinuousDynamics_jrpEpsHybridMDP (ε : ℝ) :
    (jrpEpsHybridMDP P noiseLaw ε).HasSmoothContinuousDynamics :=
  jrpHybrid_hasSmooth P (jrpEpsHybridMDP P noiseLaw ε) rfl rfl
end JRPModels

/-! ### 3. Example 2: Switched Linear Quadratic Regulator (`ex:slqr`) -/

/-- Parameters for the $J$-mode Switched LQR problem (`\label{ex:slqr}`, lines 323--335). -/
structure SLQRParams (p J : ℕ) where
  /-- Mode state transition matrices $A_j$. -/
  A : Fin J → Matrix (Fin p) (Fin p) ℝ
  /-- Mode control input matrices $B_j$. -/
  B : Fin J → Matrix (Fin p) (Fin p) ℝ
  /-- Mode state quadratic cost matrices $Q_j$. -/
  Q : Fin J → Matrix (Fin p) (Fin p) ℝ
  /-- Mode control quadratic cost matrices $R_j$. -/
  R : Fin J → Matrix (Fin p) (Fin p) ℝ
  /-- Positive definiteness of $Q_j$. -/
  hQ : ∀ j : Fin J, (Q j).PosDef
  /-- Positive definiteness of $R_j$. -/
  hR : ∀ j : Fin J, (R j).PosDef
private lemma inner_toEuclideanLin_eq_dotProduct {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    ⟪v, Matrix.toEuclideanLin M v⟫_ℝ = v.ofLp ⬝ᵥ (Matrix.mulVec M v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]; rfl
/-- Switched LQR transition $A_x s + B_x b + W$. -/
def slqrStep {p J : ℕ} (P : SLQRParams p J) (s : EuclideanSpace ℝ (Fin p))
    (xb : Fin J × EuclideanSpace ℝ (Fin p)) (W : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  Matrix.toEuclideanLin (P.A xb.1) s + Matrix.toEuclideanLin (P.B xb.1) xb.2 + W
@[simp] lemma slqrStep_apply {p J : ℕ} (P : SLQRParams p J) (s xb W) : slqrStep P s xb W =
    Matrix.toEuclideanLin (P.A xb.1) s + Matrix.toEuclideanLin (P.B xb.1) xb.2 + W := by rfl
/-- Switched LQR stage cost $s^\top Q_x s + b^\top R_x b$. -/
def slqrCost {p J : ℕ} (P : SLQRParams p J) (s : EuclideanSpace ℝ (Fin p))
    (xb : Fin J × EuclideanSpace ℝ (Fin p)) (_W : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪s, Matrix.toEuclideanLin (P.Q xb.1) s⟫_ℝ + ⟪xb.2, Matrix.toEuclideanLin (P.R xb.1) xb.2⟫_ℝ
@[simp] lemma slqrCost_apply {p J : ℕ} (P : SLQRParams p J) (s xb W) : slqrCost P s xb W =
    ⟪s, Matrix.toEuclideanLin (P.Q xb.1) s⟫_ℝ +
      ⟪xb.2, Matrix.toEuclideanLin (P.R xb.1) xb.2⟫_ℝ := by rfl
/-- Explicit quadratic-form identity `slqrCost P s (x, b) W = sᵀ Qₓ s + bᵀ Rₓ b`. -/
theorem slqrCost_eq_dotProduct {p J : ℕ} (P : SLQRParams p J) (s : EuclideanSpace ℝ (Fin p))
    (xb : Fin J × EuclideanSpace ℝ (Fin p)) (W : EuclideanSpace ℝ (Fin p)) :
    slqrCost P s xb W = s.ofLp ⬝ᵥ (Matrix.mulVec (P.Q xb.1) s.ofLp) +
      xb.2.ofLp ⬝ᵥ (Matrix.mulVec (P.R xb.1) xb.2.ofLp) := by
  simp only [slqrCost_apply, inner_toEuclideanLin_eq_dotProduct]
private abbrev SLQRSAΞ (p : ℕ) :=
  (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) × EuclideanSpace ℝ (Fin p)
private lemma continuous_toEuclideanLin_comp {α : Type*} [TopologicalSpace α] {p : ℕ}
    (M : Matrix (Fin p) (Fin p) ℝ) {f : α → EuclideanSpace ℝ (Fin p)} (hf : Continuous f) :
    Continuous (fun a ↦ Matrix.toEuclideanLin M (f a)) := by
  simp only [← Matrix.toEuclideanCLM_apply]
  exact (Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.comp hf

private lemma slqr_diffAt_step {p J : ℕ} (P : SLQRParams p J) (x : Fin J)
    (W : EuclideanSpace ℝ (Fin p)) (sb : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) :
    DifferentiableAt ℝ (fun sb' : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      slqrStep P sb'.1 (x, sb'.2) W) sb := by
  simp only [slqrStep_apply, ← Matrix.toEuclideanCLM_apply]
  exact (((Matrix.toEuclideanCLM (𝕜 := ℝ) (P.A x)).differentiableAt.comp sb
    differentiableAt_fst).add ((Matrix.toEuclideanCLM (𝕜 := ℝ) (P.B x)).differentiableAt.comp
    sb differentiableAt_snd)).add (differentiableAt_const W)

private lemma slqr_diffAt_cost {p J : ℕ} (P : SLQRParams p J) (x : Fin J)
    (W : EuclideanSpace ℝ (Fin p)) (sb : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) :
    DifferentiableAt ℝ (fun sb' : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) ↦
      slqrCost P sb'.1 (x, sb'.2) W) sb := by
  simp only [slqrCost_apply, ← Matrix.toEuclideanCLM_apply]
  exact (DifferentiableAt.inner (𝕜 := ℝ) differentiableAt_fst
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (P.Q x)).differentiableAt.comp sb
      differentiableAt_fst)).add (DifferentiableAt.inner (𝕜 := ℝ) differentiableAt_snd
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) (P.R x)).differentiableAt.comp sb differentiableAt_snd))

section SLQRModels

variable {p J : ℕ} (P : SLQRParams p J)
  (noiseLaw : Measure (EuclideanSpace ℝ (Fin p))) [IsProbabilityMeasure noiseLaw]
include P noiseLaw

/-- Hybrid MDP representation of Switched LQR (`\label{ex:slqr}`, lines 323--335). -/
def slqrHybridMDP : HybridMDP p p (Fin J) (EuclideanSpace ℝ (Fin p)) where
  stateSet := Set.univ; contActionSet _ := Set.univ; cost := slqrCost P; step := slqrStep P
  noiseLaw := noiseLaw; isProb_noiseLaw := inferInstance
  measurable_cost x :=
    have h1 : Continuous (fun y : SLQRSAΞ p ↦ y.1.1) := continuous_fst.comp continuous_fst
    have h2 : Continuous (fun y : SLQRSAΞ p ↦ y.1.2) := continuous_snd.comp continuous_fst
    ((h1.inner (continuous_toEuclideanLin_comp (P.Q x) h1)).add
      (h2.inner (continuous_toEuclideanLin_comp (P.R x) h2))).measurable
  measurable_step x :=
    have h1 : Continuous (fun y : SLQRSAΞ p ↦ y.1.1) := continuous_fst.comp continuous_fst
    have h2 : Continuous (fun y : SLQRSAΞ p ↦ y.1.2) := continuous_snd.comp continuous_fst
    (((continuous_toEuclideanLin_comp (P.A x) h1).add
      (continuous_toEuclideanLin_comp (P.B x) h2)).add continuous_snd).measurable
  step_mem_stateSet _ _ _ _ _ _ := mem_univ _

@[simp] lemma slqrHybridMDP_stateSet : (slqrHybridMDP P noiseLaw).stateSet = Set.univ := by rfl
@[simp] lemma slqrHybridMDP_contActionSet (x : Fin J) :
    (slqrHybridMDP P noiseLaw).contActionSet x = Set.univ := by rfl
@[simp] lemma slqrHybridMDP_cost : (slqrHybridMDP P noiseLaw).cost = slqrCost P := by rfl
@[simp] lemma slqrHybridMDP_step : (slqrHybridMDP P noiseLaw).step = slqrStep P := by rfl

/-- `slqrHybridMDP` satisfies `HybridMDP.HasSmoothContinuousDynamics`. -/
theorem hasSmoothContinuousDynamics_slqrHybridMDP :
    (slqrHybridMDP P noiseLaw).HasSmoothContinuousDynamics where
  continuousOn_step x W := (continuous_iff_continuousAt.mpr fun sb ↦
    (slqr_diffAt_step P x W sb).continuousAt).continuousOn
  continuousOn_cost x W := (continuous_iff_continuousAt.mpr fun sb ↦
    (slqr_diffAt_cost P x W sb).continuousAt).continuousOn
  ae_differentiableWithinAt_step x W := Filter.Eventually.of_forall fun sb ↦
    (slqr_diffAt_step P x W sb).differentiableWithinAt
  ae_differentiableWithinAt_cost x W := Filter.Eventually.of_forall fun sb ↦
    (slqr_diffAt_cost P x W sb).differentiableWithinAt

end SLQRModels

/-- Nonnegativity of the Switched LQR stage cost $s^\top Q_x s + b^\top R_x b \ge 0$. -/
theorem slqrCost_nonneg {p J : ℕ} (P : SLQRParams p J) (s : EuclideanSpace ℝ (Fin p))
    (x : Fin J) (b W : EuclideanSpace ℝ (Fin p)) : 0 ≤ slqrCost P s (x, b) W := by
  rw [slqrCost_eq_dotProduct]
  have hQ := (P.hQ x).posSemidef.dotProduct_mulVec_nonneg s.ofLp
  have hR := (P.hR x).posSemidef.dotProduct_mulVec_nonneg b.ofLp
  rw [star_trivial] at hQ hR; exact add_nonneg hQ hR

/-- Strict positivity of the Switched LQR stage cost whenever $(s, b) \ne (0, 0)$. -/
theorem slqrCost_pos_of_ne_zero {p J : ℕ} (P : SLQRParams p J) {s : EuclideanSpace ℝ (Fin p)}
    (x : Fin J) {b : EuclideanSpace ℝ (Fin p)} (W : EuclideanSpace ℝ (Fin p))
    (h : (s, b) ≠ 0) : 0 < slqrCost P s (x, b) W := by
  rw [slqrCost_eq_dotProduct]
  by_cases hs : s = 0
  · have hQ := (P.hQ x).posSemidef.dotProduct_mulVec_nonneg s.ofLp
    have hR := (P.hR x).dotProduct_mulVec_pos (fun h0 ↦
      h (Prod.ext hs (WithLp.ofLp_injective 2 h0)))
    rw [star_trivial] at hQ hR; exact add_pos_of_nonneg_of_pos hQ hR
  · have hQ := (P.hQ x).dotProduct_mulVec_pos (fun h0 ↦ hs (WithLp.ofLp_injective 2 h0))
    have hR := (P.hR x).posSemidef.dotProduct_mulVec_nonneg b.ofLp
    rw [star_trivial] at hQ hR; exact add_pos_of_pos_of_nonneg hQ hR

end Papers.arxiv_2605_14297
