module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferdinand Kafando, Jean Kaboré, Ibrahim
   Nonkané, "Differential Operators on $G(r,n)$-Invariant Functions", arXiv:2608.18139,
   https://arxiv.org/abs/2608.18139. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18139.SymmetricSnBasic
public import Papers.arxiv_2608_18139.SymmetricSnDual
public import Papers.arxiv_2608_18139.SymmetricSnOperators
public import Papers.arxiv_2608_18139.TransferPrinciple

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.Polynomial.SymmetricPower
import TauCeti.MeasureTheory.Integral.Circle.ContinuousMap

/-!
# Partial Coincidence Facts, SCV Removable Singularity, and Block Descent

This module formalizes Section 8.2 (`\label{fact:M}`, `\label{fact:N}`) of `arXiv:2608.18139`
together with the several-complex-variables removable-singularity theorem along a polynomial zero
locus and symmetric holomorphic descent into dual coordinates, all under standard Lean axioms.

## Main declarations

- `analyticOnNhd_of_continuousOn_of_differentiableOn_zeroLocus`: SCV removable singularity off the
  zero locus of a nonzero multivariate polynomial.
- `dualSymmMap`, `isOpenMap_dualSymmMap`, `dualSymmMap_eq_iff`,
  `symmetric_holomorphic_descent_dualSymmY`: holomorphic descent of $S_m$-invariant functions along
  $y \mapsto (u_1(y), \dots, u_m(y))$.
- `blockSet`, `blockElemEquiv`, `blockCoordEquiv`, `blockDualMap`, `IsBlockPermStable`,
  `IsBlockPermInvariantOn`, `blockSymmDiffOpY`, `blockDualMap_holomorphic_descent`,
  `blockSymmDiffOpY_comp_blockDualMap`, `fact_M_block_coord_rep`, `fact_M_trace_deriv`,
  `fact_M_trace_counterexample`: block operators $\partial_{H_\alpha}^d$, block descent, repaired
  block trace derivative formula, and counterexample.
- `dualCoordScale`, `blockScaledDualMap`, `fact_N_jacobian_entry`, `fact_N_trace_jacobian_entry`,
  `fact_N_jacobian_counterexample`, `fact_N_trace_counterexample`: repaired scaled-coordinate
  Jacobian and trace formulas with compiling counterexamples.

## Source correspondence

- `manuscript.tex` (`arXiv:2608.18139`, Section 8.2):
  - `\label{fact:M}`: `blockSymmDiffOpY`, `fact_M_block_coord_rep`, `fact_M_trace_deriv`,
    `fact_M_trace_counterexample`.
  - `\label{fact:N}`: `blockScaledDualMap`, `fact_N_jacobian_entry`,
    `fact_N_trace_jacobian_entry`, `fact_N_jacobian_counterexample`,
    `fact_N_trace_counterexample`.

## Formalization Notes

- In Fact 8.3, the trace derivative formula omits the multiplicity factor
  $|H_\alpha|! / (|H_\alpha| - d)!$; `fact_M_trace_deriv` proves the repaired value and
  `fact_M_trace_counterexample` refutes the unscaled expression for $n = 2$, $M = 1$, $d = 1$.
- In Fact 8.4, the Jacobian entry multiplies by $(-1)^{r-1}(r-1)!$ instead of its
  reciprocal, and the trace Jacobian entry omits $|H_\alpha|! / ((|H_\alpha| - r)! ((r-1)!)^2)$;
  `fact_N_jacobian_entry` and `fact_N_trace_jacobian_entry` prove the repaired formulas, refuted by
  `fact_N_jacobian_counterexample` ($n = 3, r = 3$) and `fact_N_trace_counterexample` ($n = 2$).
-/

@[expose] public section

namespace Papers.arxiv_2608_18139

section SCVRemovableSingularity

private lemma neg_one_pow_mul_self (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma eval_aeval_mvPolynomial {n m : ℕ} {R : Type*} [CommSemiring R]
    (z : Fin n → R) (g : Fin m → MvPolynomial (Fin n) R) (Q : MvPolynomial (Fin m) R) :
    MvPolynomial.eval z (MvPolynomial.aeval g Q) =
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval z (g j)) Q :=
  congrArg (fun φ : MvPolynomial (Fin m) R →+* R ↦ φ Q)
    (by apply MvPolynomial.ringHom_ext <;> intro _ <;> simp :
      (MvPolynomial.eval z).comp (MvPolynomial.aeval g).toRingHom =
        MvPolynomial.eval (fun j ↦ MvPolynomial.eval z (g j)))

private lemma eval_mvPoly_eval₂ {n : ℕ} (g : Fin n → Polynomial ℂ) (P : MvPolynomial (Fin n) ℂ)
    (t : ℂ) :
    (MvPolynomial.eval₂ Polynomial.C g P).eval t = MvPolynomial.eval (fun i ↦ (g i).eval t) P :=
  congrArg (fun φ : MvPolynomial (Fin n) ℂ →+* ℂ ↦ φ P)
    (by apply MvPolynomial.ringHom_ext <;> intro _ <;> simp :
      (Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C g) =
        MvPolynomial.eval (fun i ↦ (g i).eval t))

private lemma dense_eval_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) :
    Dense {z : Fin n → ℂ | MvPolynomial.eval z P ≠ 0} := by
  classical
  rw [Metric.dense_iff]; intro w δ hδ
  obtain ⟨z₁, hz₁⟩ : ∃ z₁ : Fin n → ℂ, MvPolynomial.eval z₁ P ≠ 0 := by
    by_contra h; push Not at h; exact hP (MvPolynomial.funext fun z ↦ by simpa using h z)
  let q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
    (fun i ↦ Polynomial.C (w i) + Polynomial.X * Polynomial.C (z₁ i - w i)) P
  have hq_eval : ∀ t, q.eval t = MvPolynomial.eval (fun i ↦ w i + t * (z₁ i - w i)) P :=
    fun t ↦ by rw [eval_mvPoly_eval₂]; simp
  have hq_ne : q ≠ 0 := fun h0 ↦ hz₁ <| by simpa [h0] using (hq_eval 1).symm
  let c : ℝ := δ / (2 * (‖z₁ - w‖ + 1)); have hc_pos : 0 < c := by positivity
  let seq : ℕ → ℂ := fun m ↦ ((c / ((m : ℝ) + 1) : ℝ) : ℂ)
  have hseq_inj : Function.Injective seq := Complex.ofReal_injective.comp fun a b hab ↦ by
    have hab' : c / ((a : ℝ) + 1) = c / ((b : ℝ) + 1) := by simpa using hab
    exact_mod_cast add_right_cancel (by
      simpa [div_eq_mul_inv, hc_pos.ne'] using congrArg (·⁻¹) hab' : (a : ℝ) + 1 = (b : ℝ) + 1)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ :=
    (Set.infinite_range_of_injective hseq_inj).exists_notMem_finset q.roots.toFinset
  refine ⟨fun i ↦ w i + seq m * (z₁ i - w i), ?_, ?_⟩
  · have htnorm : ‖seq m‖ = c / ((m : ℝ) + 1) := by
      simp only [seq, Complex.norm_real, Real.norm_eq_abs]; exact abs_of_pos (by positivity)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_pos m
    rw [Metric.mem_ball, dist_eq_norm, show (fun i ↦ w i + seq m * (z₁ i - w i)) - w =
        seq m • (z₁ - w) from funext fun i ↦ by simp [sub_eq_add_neg, mul_comm], norm_smul, htnorm]
    calc c / ((m : ℝ) + 1) * ‖z₁ - w‖ ≤ c * (‖z₁ - w‖ + 1) :=
          mul_le_mul (div_le_self hc_pos.le hm1) (by linarith) (norm_nonneg _) hc_pos.le
      _ = δ / 2 := by dsimp [c]; field_simp
      _ < δ := half_lt_self hδ
  · rw [Set.mem_ofPred_eq, ← hq_eval (seq m)]
    exact fun h0 ↦ hm (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr h0))

private lemma continuousOn_circleIntegral {X : Type*} [TopologicalSpace X]
    {B : Set X} {c : ℂ} {r : ℝ} {g : X → ℂ → ℂ}
    (hg : Continuous fun p : B × Metric.sphere c |r| ↦ g p.1.1 p.2) :
    ContinuousOn (fun y ↦ ∮ ζ in C(c, r), g y ζ) B := by
  rw [continuousOn_iff_continuous_domRestrict]; let Φ : B → C(Metric.sphere c |r|, ℂ) := fun y ↦
    ⟨fun ζ ↦ g y.1 ζ, hg.comp (continuous_const.prodMk continuous_id)⟩
  exact ((TauCeti.circleIntegralCLM c r).continuous.comp
    (ContinuousMap.continuous_of_continuous_uncurry Φ hg)).congr fun y ↦
      TauCeti.circleIntegralCLM_eq_circleIntegral c r (Φ y) (g y.1) fun _ ↦ rfl

private lemma differentiable_update_coord {n : ℕ} (w : Fin n → ℂ) (k : Fin n) :
    Differentiable ℂ (Function.update w k) := fun _ ↦ differentiableAt_pi.mpr fun j ↦ by
  by_cases hj : j = k
  · subst hj; simpa only [Function.update_self] using differentiableAt_fun_id
  · simp only [Function.update_of_ne hj]; exact differentiableAt_const _

private lemma update_mem_closedBall_of_mem {n : ℕ} {w₀ w : Fin n → ℂ} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hw : w ∈ Metric.ball w₀ r₀) (k : Fin n) {ζ : ℂ}
    (hζ : ζ ∈ Metric.closedBall (w₀ k) r₀) : Function.update w k ζ ∈ Metric.closedBall w₀ r₀ := by
  rw [Metric.mem_closedBall, dist_pi_le_iff hr₀.le]; intro j
  by_cases hj : j = k
  · subst hj; simpa only [Function.update_self, Metric.mem_closedBall] using hζ
  · simp only [Function.update_of_ne hj]
    exact (dist_le_pi_dist w w₀ j).trans (Metric.mem_ball.mp hw).le

/-- **SCV removable singularity along a polynomial zero locus**: if $U \subseteq \mathbb{C}^n$
is open, $P \in \mathbb{C}[z_1, \dots, z_n]$ is nonzero, and $F : \mathbb{C}^n \to \mathbb{C}$
is continuous on $U$ and holomorphic on $U \setminus \{z \mid P(z) = 0\}$, then $F$ is analytic
on all of $U$. -/
theorem analyticOnNhd_of_continuousOn_of_differentiableOn_zeroLocus {n : ℕ}
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0)
    {F : (Fin n → ℂ) → ℂ} (hc : ContinuousOn F U)
    (hd : DifferentiableOn ℂ F (U \ {z | MvPolynomial.eval z P = 0})) : AnalyticOnNhd ℂ F U := by
  classical
  intro w₀ hw₀; obtain ⟨ρ, hρ_pos, hρU⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
  let r₀ : ℝ := ρ / 2; have hr₀_pos : 0 < r₀ := half_pos hρ_pos
  let B : Set (Fin n → ℂ) := Metric.ball w₀ r₀; have hcl_sub : Metric.closedBall w₀ r₀ ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hρ_pos)).trans hρU
  have hc_B : ContinuousOn F B := hc.mono (Metric.ball_subset_closedBall.trans hcl_sub)
  have hU_reg : IsOpen (U \ {z : Fin n → ℂ | MvPolynomial.eval z P = 0}) :=
    hU.sdiff (isClosed_eq (MvPolynomial.continuous_eval (p := P)) continuous_const)
  refine hc_B.analyticAt_of_differentiableAt_update (Metric.ball_mem_nhds w₀ hr₀_pos) ?_
  intro w hwB k
  let G : (Fin n → ℂ) → ℂ := fun y ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    ∮ ζ in C(w₀ k, r₀), (ζ - y k)⁻¹ * F (Function.update y k ζ)
  have hsp : ∀ p : B × Metric.sphere (w₀ k) |r₀|, (p.2 : ℂ) ∈ Metric.sphere (w₀ k) r₀ :=
    fun p ↦ by simpa [abs_of_pos hr₀_pos] using p.2.2
  have hsub_snd : Continuous fun p : B × Metric.sphere (w₀ k) |r₀| ↦ (p.2 : ℂ) :=
    continuous_subtype_val.comp continuous_snd
  have hupd_cont : Continuous fun p : B × Metric.sphere (w₀ k) |r₀| ↦
      Function.update p.1.1 k (p.2 : ℂ) := continuous_pi fun j ↦ by
    by_cases hj : j = k
    · subst hj; simpa only [Function.update_self] using hsub_snd
    · simp only [Function.update_of_ne hj]
      exact (continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)
  have hunc : Continuous fun p : B × Metric.sphere (w₀ k) |r₀| ↦
      ((p.2 : ℂ) - p.1.1 k)⁻¹ * F (Function.update p.1.1 k (p.2 : ℂ)) :=
    (Continuous.inv₀ (hsub_snd.sub ((continuous_apply k).comp
        (continuous_subtype_val.comp continuous_fst))) fun p heq ↦ by
      have h1 : dist (p.2 : ℂ) (w₀ k) = r₀ := Metric.mem_sphere.mp (hsp p)
      change (p.2 : ℂ) - p.1.1 k = 0 at heq; rw [sub_eq_zero.mp heq] at h1
      exact ((dist_le_pi_dist p.1.1 w₀ k).trans_lt (Metric.mem_ball.mp p.1.2)).ne h1).mul
      (hc.comp_continuous hupd_cont fun p ↦ hcl_sub <|
        update_mem_closedBall_of_mem hr₀_pos p.1.2 k (Metric.sphere_subset_closedBall (hsp p)))
  have hG_cont : ContinuousOn G B := continuousOn_const.mul (continuousOn_circleIntegral hunc)
  let S : Set (Fin n → ℂ) := {z | MvPolynomial.eval z P ≠ 0}
  have hEq_BS : ∀ y ∈ B ∩ S, G y = F y := by
    rintro y ⟨hyB, hyS⟩
    have hyk : y k ∈ Metric.ball (w₀ k) r₀ :=
      (dist_le_pi_dist y w₀ k).trans_lt (Metric.mem_ball.mp hyB)
    let q : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C
      (fun j ↦ if j = k then Polynomial.X else Polynomial.C (y j)) P
    have hq_eval : ∀ t, q.eval t = MvPolynomial.eval (Function.update y k t) P := fun t ↦ by
      rw [eval_mvPoly_eval₂]; refine congrArg (fun u ↦ MvPolynomial.eval u P) (funext fun j ↦ ?_)
      by_cases hj : j = k <;> simp [hj]
    have hq_ne : q ≠ 0 := fun h0 ↦ hyS <| by
      simpa [h0, Function.update_eq_self] using (hq_eval (y k)).symm
    have hslice_cont : ContinuousOn (fun t ↦ F (Function.update y k t))
        (Metric.closedBall (w₀ k) r₀) :=
      hc.comp (differentiable_update_coord y k).continuous.continuousOn fun t ht ↦
        hcl_sub (update_mem_closedBall_of_mem hr₀_pos hyB k ht)
    have hslice_diff : ∀ t ∈ Metric.ball (w₀ k) r₀ \ (q.roots.toFinset : Set ℂ),
        DifferentiableAt ℂ (fun u ↦ F (Function.update y k u)) t := fun t ⟨htb, hts⟩ ↦
      (hd.differentiableAt (hU_reg.mem_nhds ⟨hcl_sub (update_mem_closedBall_of_mem hr₀_pos hyB k
        (Metric.ball_subset_closedBall htb)), fun h0 ↦ hts (Finset.mem_coe.mpr
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr
            (by rw [Polynomial.IsRoot, hq_eval, h0]))))⟩)).comp t
        (differentiable_update_coord y k t)
    simpa only [smul_eq_mul, Function.update_eq_self, G] using
      Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
        (Finset.finite_toSet _).countable hyk hslice_cont hslice_diff
  have hEq_B : ∀ y ∈ B, G y = F y := fun y hyB ↦ by
    have hy_cl : y ∈ closure (B ∩ S) := Metric.mem_closure_iff.mpr fun ε hε ↦ by
      obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y hyB
      obtain ⟨z, hzb, hzS⟩ :=
        Metric.dense_iff.mp (dense_eval_ne_zero hP) y (min ε δ₁) (lt_min hε hδ₁)
      exact ⟨z, ⟨hsub₁ (Metric.ball_subset_ball (min_le_right _ _) hzb), hzS⟩,
        (Metric.mem_ball'.mp hzb).trans_le (min_le_left _ _)⟩
    have hnb : Filter.NeBot (nhdsWithin y (B ∩ S)) := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
    exact tendsto_nhds_unique ((hG_cont y hyB).mono Set.inter_subset_left)
      (((hc_B y hyB).mono Set.inter_subset_left).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun z hz ↦ (hEq_BS z hz).symm))
  let r_nn : NNReal := ⟨r₀, hr₀_pos.le⟩
  have hci_int : CircleIntegrable (fun ζ ↦ F (Function.update w k ζ)) (w₀ k) r_nn :=
    (hc.comp (differentiable_update_coord w k).continuous.continuousOn fun ζ hζ ↦
      hcl_sub (update_mem_closedBall_of_mem hr₀_pos hwB k
        (Metric.sphere_subset_closedBall (show ζ ∈ Metric.sphere (w₀ k) r₀ from hζ)))
    ).circleIntegrable hr₀_pos.le
  have hps := hasFPowerSeriesOn_cauchy_integral hci_int (show (0 : NNReal) < r_nn from hr₀_pos)
  have hwk_ball : w k ∈ Metric.eball (w₀ k) (r_nn : ENNReal) := by
    rw [Metric.eball_coe]; exact (dist_le_pi_dist w w₀ k).trans_lt (Metric.mem_ball.mp hwB)
  have hG_an : AnalyticAt ℂ (fun t ↦ (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ ζ in C(w₀ k, r₀), (ζ - t)⁻¹ * F (Function.update w k ζ)) (w k) := by
    simpa only [show (r_nn : ℝ) = r₀ from NNReal.coe_mk _ _, smul_eq_mul] using
      hps.analyticAt_of_mem hwk_ball
  have hev : (fun t ↦ F (Function.update w k t)) =ᶠ[nhds (w k)] fun t ↦
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(w₀ k, r₀), (ζ - t)⁻¹ * F (Function.update w k ζ) := by
    refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds
      ((dist_le_pi_dist w w₀ k).trans_lt (Metric.mem_ball.mp hwB))) fun t ht ↦ ?_
    have hwt_B : Function.update w k t ∈ B := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr₀_pos]; intro j
      by_cases hj : j = k
      · subst hj; simpa only [Function.update_self, Metric.mem_ball] using ht
      · simp only [Function.update_of_ne hj]
        exact (dist_le_pi_dist w w₀ j).trans_lt (Metric.mem_ball.mp hwB)
    dsimp only; rw [← hEq_B (Function.update w k t) hwt_B]
    simp only [G, Function.update_self, Function.update_idem]
  exact (hG_an.congr hev.symm).differentiableAt

end SCVRemovableSingularity

section SymmetricDescent

open scoped Matrix

private lemma holomorphic_descent_of_openMap {n : ℕ} {u : (Fin n → ℂ) → (Fin n → ℂ)}
    (hu_an : AnalyticOnNhd ℂ u Set.univ) (hu_open : IsOpenMap u)
    {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0)
    (hinv : ∀ y, MvPolynomial.eval (u y) P ≠ 0 →
      ∃ L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ), fderiv ℂ u y = L)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {η : (Fin n → ℂ) → ℂ}
    (hη_diff : DifferentiableOn ℂ η U)
    (hη_fiber : ∀ y₁ ∈ U, ∀ y₂ ∈ U, u y₁ = u y₂ → η y₁ = η y₂) :
    IsOpen (u '' U) ∧ ∃ ψ : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ ψ (u '' U) ∧
      ∀ y ∈ U, η y = ψ (u y) := by
  classical
  let V : Set (Fin n → ℂ) := u '' U; have hV_open : IsOpen V := hu_open U hU
  let ψ : (Fin n → ℂ) → ℂ := fun w ↦ if h : ∃ y ∈ U, u y = w then η h.choose else 0
  have hψ_eq : ∀ y ∈ U, η y = ψ (u y) := fun y hy ↦ by
    have hex : ∃ y' ∈ U, u y' = u y := ⟨y, hy, rfl⟩; simp only [ψ, hex, ↓reduceDIte]
    exact hη_fiber y hy hex.choose hex.choose_spec.1 hex.choose_spec.2.symm
  have hψ_cont : ContinuousOn ψ V := by
    rw [continuousOn_iff]; intro w hw s hs hws
    have himg : u '' (U ∩ η ⁻¹' s) = V ∩ ψ ⁻¹' s := by
      ext v; simp only [V, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      exact ⟨fun ⟨y, ⟨hyU, hys⟩, hy⟩ ↦ ⟨⟨y, hyU, hy⟩, by rwa [← hy, ← hψ_eq y hyU]⟩,
        fun ⟨⟨y, hyU, hy⟩, _⟩ ↦ ⟨y, ⟨hyU, by rwa [hψ_eq y hyU, hy]⟩, hy⟩⟩
    refine ⟨u '' (U ∩ η ⁻¹' s), hu_open _ (hη_diff.continuousOn.isOpen_inter_preimage hU hs),
      himg ▸ ⟨hw, hws⟩, himg ▸ Set.inter_subset_left.trans Set.inter_subset_right⟩
  have hψ_diff : DifferentiableOn ℂ ψ (V \ {w | MvPolynomial.eval w P = 0}) := by
    rintro w ⟨⟨y, hyU, rfl⟩, hw_reg⟩; obtain ⟨L, hL⟩ := hinv y (by simpa using hw_reg)
    obtain ⟨Θ, hΘcoe, hy_src, hΘ_sub, _, hΘ_symm⟩ :=
      (hu_an y (Set.mem_univ y)).exists_openPartialHomeomorph hL (hU.mem_nhds hyU)
    have hw_tgt : u y ∈ Θ.target := by simpa [← hΘcoe] using Θ.map_source hy_src
    have hev : ψ =ᶠ[nhds (u y)] fun z ↦ η (Θ.symm z) :=
      Filter.eventually_of_mem (Θ.open_target.mem_nhds hw_tgt) fun z hz ↦ by
        have hz_eq : u (Θ.symm z) = z := by simpa [← hΘcoe] using Θ.right_inv hz
        rw [← hz_eq, ← hψ_eq (Θ.symm z) (hΘ_sub (Θ.map_target hz)), hz_eq]
    have hcomp_an : AnalyticAt ℂ (fun z ↦ η (Θ.symm z)) (u y) :=
      (hη_diff.analyticOnNhd_of_finiteDimensional hU _ (hΘ_sub (Θ.map_target hw_tgt))).comp
        (hΘ_symm _ hw_tgt)
    exact (hcomp_an.congr hev.symm).differentiableAt.differentiableWithinAt
  exact ⟨hV_open, ψ, analyticOnNhd_of_continuousOn_of_differentiableOn_zeroLocus
    hV_open hP hψ_cont hψ_diff, hψ_eq⟩

private noncomputable def injDiscPoly (n : ℕ) (S : Finset (Fin n)) : MvPolynomial (Fin n) ℂ :=
  ∏ p ∈ S ×ˢ S, if p.1 = p.2 then 1 else MvPolynomial.X p.1 - MvPolynomial.X p.2

private lemma eval_injDiscPoly_ne_zero_iff {n : ℕ} (S : Finset (Fin n)) (y : Fin n → ℂ) :
    MvPolynomial.eval y (injDiscPoly n S) ≠ 0 ↔ Set.InjOn y S := by
  simp only [injDiscPoly, map_prod, Finset.prod_ne_zero_iff, Finset.mem_product, and_imp,
    Prod.forall]
  refine ⟨fun h i₁ hi₁ i₂ hi₂ heq ↦ by_contra fun hne ↦ h i₁ i₂ hi₁ hi₂ (by simp [hne, heq]),
    fun hinj i₁ i₂ hi₁ hi₂ ↦ ?_⟩
  by_cases hne : i₁ = i₂
  · simp [hne]
  · simpa [hne, sub_ne_zero] using fun h ↦ hne (hinj hi₁ hi₂ h)

private lemma injDiscPoly_ne_zero {n : ℕ} (S : Finset (Fin n)) : injDiscPoly n S ≠ 0 := fun h0 ↦ by
  have h := (eval_injDiscPoly_ne_zero_iff S fun i : Fin n ↦ (i.1 : ℂ)).mpr
    fun _ _ _ _ h ↦ Fin.ext (Nat.cast_injective h); simp [h0] at h

private lemma injDiscPoly_univ_isSymmetric (m : ℕ) : (injDiscPoly m Finset.univ).IsSymmetric :=
  fun σ ↦ by
    dsimp only [injDiscPoly]; rw [Finset.univ_product_univ, map_prod]
    refine Fintype.prod_equiv (Equiv.prodCongr σ σ) _ _ fun p ↦ ?_
    by_cases hp : p.1 = p.2 <;> simp [hp, σ.injective.eq_iff]

/-- The $S_m$-dual coordinate map $y \mapsto (u_1(y), \dots, u_m(y))$ on $\mathbb{C}^m$. -/
noncomputable def dualSymmMap (m : ℕ) (y : Fin m → ℂ) : Fin m → ℂ :=
  fun k ↦ MvPolynomial.eval y (dualSymmY m (k.1 + 1) ℂ)
theorem dualSymmMap_def (m : ℕ) (y : Fin m → ℂ) :
    dualSymmMap m y = fun k ↦ MvPolynomial.eval y (dualSymmY m (k.1 + 1) ℂ) := rfl
@[simp, grind =] theorem dualSymmMap_apply (m : ℕ) (y : Fin m → ℂ) (k : Fin m) :
    dualSymmMap m y k = MvPolynomial.eval y (dualSymmY m (k.1 + 1) ℂ) := rfl
theorem continuous_dualSymmMap (m : ℕ) : Continuous (dualSymmMap m) :=
  continuous_pi fun k ↦ MvPolynomial.continuous_eval (p := dualSymmY m (k.1 + 1) ℂ)
theorem analyticOnNhd_dualSymmMap (m : ℕ) : AnalyticOnNhd ℂ (dualSymmMap m) Set.univ :=
  TauCeti.analyticOnNhd_eval_family fun k : Fin m ↦ dualSymmY m (k.1 + 1) ℂ

private noncomputable def esymmMap (m : ℕ) (y : Fin m → ℂ) : Fin m → ℂ :=
  fun k ↦ MvPolynomial.eval y (MvPolynomial.esymm (Fin m) ℂ (k.1 + 1))

private noncomputable def esymmCoeffHomeomorph (m : ℕ) : (Fin m → ℂ) ≃ₜ (Fin m → ℂ) where
  toFun c j := (-1 : ℂ) ^ (j.1 + 1) * c j.rev
  invFun e i := (-1 : ℂ) ^ (m - i.1) * e i.rev
  left_inv c := funext fun i ↦ by
    dsimp only; rw [show (i.rev : ℕ) + 1 = m - i.1 by have := i.isLt; rw [Fin.val_rev]; omega,
      ← mul_assoc, neg_one_pow_mul_self, one_mul, Fin.rev_involutive]
  right_inv e := funext fun j ↦ by
    dsimp only; rw [show m - (j.rev : ℕ) = j.1 + 1 by have := j.isLt; rw [Fin.val_rev]; omega,
      ← mul_assoc, neg_one_pow_mul_self, one_mul, Fin.rev_involutive]
  continuous_toFun := continuous_pi fun j ↦ continuous_const.mul (continuous_apply j.rev)
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i.rev)

private lemma esymmMap_eq_comp (m : ℕ) (y : Fin m → ℂ) :
    esymmMap m y = esymmCoeffHomeomorph m (Sym.coeffHomeomorph ℂ m (Sym.ofFn y)) := by
  ext j; dsimp only [esymmMap]
  change _ = (-1 : ℂ) ^ (j.1 + 1) * (Sym.coeffHomeomorph ℂ m (Sym.ofFn y)) j.rev
  rw [Sym.coeffHomeomorph_apply, Sym.coeffEquiv_apply,
    show m - (j.rev : ℕ) = j.1 + 1 by have := j.isLt; rw [Fin.val_rev]; omega,
    ← mul_assoc, neg_one_pow_mul_self, one_mul]
  have hes := MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin m) ℂ (j.1 + 1) y
  simp only [MvPolynomial.aeval_def, Algebra.algebraMap_self, MvPolynomial.eval₂_id] at hes
  rw [show (Sym.ofFn y : Multiset ℂ) = Finset.univ.val.map y by
    rw [Sym.coe_ofFn, ← Fin.univ_val_map], ← hes]

private lemma surjective_esymmMap (m : ℕ) : Function.Surjective (esymmMap m) := by
  rw [show esymmMap m = esymmCoeffHomeomorph m ∘ Sym.coeffHomeomorph ℂ m ∘ Sym.ofFn from
    funext (esymmMap_eq_comp m)]
  exact (esymmCoeffHomeomorph m).surjective.comp
    ((Sym.coeffHomeomorph ℂ m).surjective.comp Sym.ofFn_surjective)

private lemma esymm_mem_adjoin_dualSymmY (m : ℕ) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m → MvPolynomial.esymm (Fin m) ℂ k ∈
      Algebra.adjoin ℂ (Set.range fun j : Fin m ↦ dualSymmY m (j.1 + 1) ℂ) := by
  let S := Algebra.adjoin ℂ (Set.range fun j : Fin m ↦ dualSymmY m (j.1 + 1) ℂ)
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hkm
    have hsub : Algebra.adjoin ℂ (Set.range fun j : Fin (k - 1) ↦ normEsymm m ℂ (j.1 + 1)) ≤ S :=
      Algebra.adjoin_le fun _ ⟨j, hj⟩ ↦ by
        dsimp only at hj; rw [← hj, normEsymm_of_le m ℂ (by omega : j.1 + 1 ≤ m)]
        exact S.smul_mem (ih (j.1 + 1) (by omega) (Nat.succ_pos j.1) (by omega)) _
    have hnorm : normEsymm m ℂ k ∈ S := by
      have hu : dualSymmY m k ℂ ∈ S :=
        Algebra.subset_adjoin ⟨⟨k - 1, by omega⟩, by simp [Nat.sub_add_cancel hk]⟩
      simpa using S.sub_mem hu (hsub (dualSymmY_triangular m k ℂ hk))
    rw [normEsymm_of_le m ℂ hkm] at hnorm
    have hsc : (((m - k).factorial : ℂ) / (m.factorial : ℂ)) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    have h := S.smul_mem hnorm ((((m - k).factorial : ℂ) / (m.factorial : ℂ))⁻¹)
    rwa [smul_smul, inv_mul_cancel₀ hsc, one_smul] at h

private lemma exists_dual_esymm_transition (m : ℕ) :
    ∃ (A B : Fin m → MvPolynomial (Fin m) ℂ),
      (∀ y : Fin m → ℂ, dualSymmMap m y = fun k ↦ MvPolynomial.eval (esymmMap m y) (A k)) ∧
      (∀ y : Fin m → ℂ, esymmMap m y = fun k ↦ MvPolynomial.eval (dualSymmMap m y) (B k)) := by
  classical
  let eqv := MvPolynomial.esymmAlgEquiv (Fin m) ℂ (Fintype.card_fin m)
  let A : Fin m → MvPolynomial (Fin m) ℂ := fun k ↦
    eqv.symm ⟨dualSymmY m (k.1 + 1) ℂ, dualSymmY_isSymmetric m (k.1 + 1) ℂ⟩
  have hB_ex : ∀ k : Fin m, ∃ p : MvPolynomial (Fin m) ℂ,
      MvPolynomial.aeval (fun j : Fin m ↦ dualSymmY m (j.1 + 1) ℂ) p =
        MvPolynomial.esymm (Fin m) ℂ (k.1 + 1) := fun k ↦ by
    have hmem := esymm_mem_adjoin_dualSymmY m (k.1 + 1) (Nat.succ_pos k.1) k.isLt
    rwa [Algebra.adjoin_range_eq_range_aeval] at hmem
  choose B hB using hB_ex
  refine ⟨A, B, fun y ↦ funext fun k ↦ ?_, fun y ↦ funext fun k ↦ ?_⟩
  · have ha : MvPolynomial.aeval (fun j : Fin m ↦ MvPolynomial.esymm (Fin m) ℂ (j.1 + 1)) (A k) =
        dualSymmY m (k.1 + 1) ℂ := by
      have he := congrArg Subtype.val (eqv.apply_symm_apply
        ⟨dualSymmY m (k.1 + 1) ℂ, dualSymmY_isSymmetric m (k.1 + 1) ℂ⟩)
      simpa only [eqv, MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] using he
    rw [dualSymmMap_apply, ← ha, eval_aeval_mvPolynomial]; rfl
  · rw [esymmMap, ← hB k, eval_aeval_mvPolynomial]; rfl

private lemma surjective_dualSymmMap (m : ℕ) : Function.Surjective (dualSymmMap m) := by
  classical
  have htri_ex : ∀ k : Fin m, ∃ Q : MvPolynomial (Fin k.1) ℂ,
      MvPolynomial.aeval (fun j : Fin k.1 ↦ normEsymm m ℂ (j.1 + 1)) Q =
        dualSymmY m (k.1 + 1) ℂ - normEsymm m ℂ (k.1 + 1) := fun k ↦ by
    have hmem := dualSymmY_triangular m (k.1 + 1) ℂ (Nat.succ_pos k.1)
    rwa [Algebra.adjoin_range_eq_range_aeval, Nat.add_sub_cancel] at hmem
  choose Q hQ using htri_ex; intro w
  have hex : ∀ k : ℕ, (hkm : k ≤ m) → ∃ normVal : ℕ → ℂ, ∀ j : ℕ, (hj : j < k) →
      normVal j = w ⟨j, hj.trans_le hkm⟩ -
        MvPolynomial.eval (fun r : Fin j ↦ normVal r.1) (Q ⟨j, hj.trans_le hkm⟩) := fun k ↦ by
    induction k with
    | zero => intro _; exact ⟨fun _ ↦ 0, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hkm; obtain ⟨v, hv⟩ := ih (Nat.le_of_succ_le hkm)
      let c := w ⟨k, hkm⟩ - MvPolynomial.eval (fun r : Fin k ↦ v r.1) (Q ⟨k, hkm⟩)
      refine ⟨Function.update v k c, fun j hj ↦ ?_⟩
      by_cases hjk : j = k
      · subst hjk; simp only [Function.update_self, c]; congr 1
        exact congrArg (fun g ↦ MvPolynomial.eval g _)
          (funext fun r : Fin j ↦ (Function.update_of_ne r.isLt.ne c v).symm)
      · have hlt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk
        simp only [Function.update_of_ne hjk, hv j hlt]; congr 1
        exact congrArg (fun g ↦ MvPolynomial.eval g _)
          (funext fun r : Fin j ↦ (Function.update_of_ne (r.isLt.trans hlt).ne c v).symm)
  obtain ⟨normVal, hnorm_eq⟩ := hex m le_rfl; obtain ⟨y, hy⟩ := surjective_esymmMap m fun k ↦
    ((m.factorial : ℂ) / ((m - (k.1 + 1)).factorial : ℂ)) * normVal k.1
  refine ⟨y, funext fun k ↦ ?_⟩; have hev_norm : ∀ (j : ℕ) (hj : j < m),
      MvPolynomial.eval y (normEsymm m ℂ (j + 1)) = normVal j := fun j hj ↦ by
    rw [normEsymm_of_le m ℂ hj, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      show MvPolynomial.eval y (MvPolynomial.esymm (Fin m) ℂ (j + 1)) = esymmMap m y ⟨j, hj⟩
        from rfl, congrFun hy ⟨j, hj⟩]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  have hQ_eval : MvPolynomial.eval y (dualSymmY m (k.1 + 1) ℂ - normEsymm m ℂ (k.1 + 1)) =
      MvPolynomial.eval (fun j : Fin k.1 ↦ normVal j.1) (Q k) := by
    rw [← hQ k, eval_aeval_mvPolynomial]
    exact congrArg (fun g ↦ MvPolynomial.eval g (Q k))
      (funext fun j ↦ hev_norm j.1 (j.isLt.trans k.isLt))
  rw [map_sub, hev_norm k.1 k.isLt] at hQ_eval
  have hnk := hnorm_eq k.1 k.isLt; rw [dualSymmMap_apply]; linear_combination hQ_eval + hnk

private noncomputable def dualEsymmHomeomorph (m : ℕ) : (Fin m → ℂ) ≃ₜ (Fin m → ℂ) := by
  classical
  let h := exists_dual_esymm_transition m; let A := h.choose; let B := h.choose_spec.choose
  have hA := h.choose_spec.choose_spec.1; have hB := h.choose_spec.choose_spec.2
  exact
    { toFun := fun c k ↦ MvPolynomial.eval c (A k)
      invFun := fun w k ↦ MvPolynomial.eval w (B k)
      left_inv := fun c ↦ by
        obtain ⟨y, rfl⟩ := surjective_esymmMap m c; ext k; dsimp only
        rw [show (fun k ↦ MvPolynomial.eval (esymmMap m y) (A k)) = dualSymmMap m y from
          (hA y).symm, ← congrFun (hB y) k]
      right_inv := fun w ↦ by
        obtain ⟨y, rfl⟩ := surjective_dualSymmMap m w; ext k; dsimp only
        rw [show (fun k ↦ MvPolynomial.eval (dualSymmMap m y) (B k)) = esymmMap m y from
          (hB y).symm, ← congrFun (hA y) k]
      continuous_toFun := continuous_pi fun k ↦ MvPolynomial.continuous_eval (p := A k)
      continuous_invFun := continuous_pi fun k ↦ MvPolynomial.continuous_eval (p := B k) }

private lemma dualSymmMap_eq_homeo_comp_ofFn (m : ℕ) (y : Fin m → ℂ) :
    dualSymmMap m y =
      dualEsymmHomeomorph m (esymmCoeffHomeomorph m (Sym.coeffHomeomorph ℂ m (Sym.ofFn y))) := by
  rw [← esymmMap_eq_comp]; exact (exists_dual_esymm_transition m).choose_spec.choose_spec.1 y

/-- The $S_m$-dual coordinate map `dualSymmMap m : (Fin m → ℂ) → (Fin m → ℂ)` is an open map. -/
theorem isOpenMap_dualSymmMap (m : ℕ) : IsOpenMap (dualSymmMap m) := by
  rw [show dualSymmMap m =
      dualEsymmHomeomorph m ∘ esymmCoeffHomeomorph m ∘ Sym.coeffHomeomorph ℂ m ∘ Sym.ofFn from
    funext (dualSymmMap_eq_homeo_comp_ofFn m)]
  exact (dualEsymmHomeomorph m).isOpenMap.comp ((esymmCoeffHomeomorph m).isOpenMap.comp
    ((Sym.coeffHomeomorph ℂ m).isOpenMap.comp Sym.isOpenMap_ofFn))

/-- Fiber characterization of `dualSymmMap m`: two tuples have the same dual coordinates if and
only if they lie in the same $S_m$-orbit. -/
theorem dualSymmMap_eq_iff {m : ℕ} {y₁ y₂ : Fin m → ℂ} :
    dualSymmMap m y₁ = dualSymmMap m y₂ ↔ ∃ σ : Equiv.Perm (Fin m), y₁ ∘ σ = y₂ := by
  simp only [dualSymmMap_eq_homeo_comp_ofFn, EquivLike.apply_eq_iff_eq, Sym.ofFn_eq_ofFn_iff]

private noncomputable def dualSymmDiscPoly (m : ℕ) : MvPolynomial (Fin m) ℂ :=
  let B := (exists_dual_esymm_transition m).choose_spec.choose
  let eqv := MvPolynomial.esymmAlgEquiv (Fin m) ℂ (Fintype.card_fin m)
  MvPolynomial.aeval B (eqv.symm ⟨injDiscPoly m Finset.univ, injDiscPoly_univ_isSymmetric m⟩)

private lemma eval_dualSymmDiscPoly_ne_zero_iff (m : ℕ) (y : Fin m → ℂ) :
    MvPolynomial.eval (dualSymmMap m y) (dualSymmDiscPoly m) ≠ 0 ↔ Function.Injective y := by
  classical
  let B := (exists_dual_esymm_transition m).choose_spec.choose
  let eqv := MvPolynomial.esymmAlgEquiv (Fin m) ℂ (Fintype.card_fin m)
  have heqv := congrArg Subtype.val
    (eqv.apply_symm_apply ⟨injDiscPoly m Finset.univ, injDiscPoly_univ_isSymmetric m⟩)
  rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] at heqv
  have hev : MvPolynomial.eval (dualSymmMap m y) (dualSymmDiscPoly m) =
      MvPolynomial.eval y (injDiscPoly m Finset.univ) := by
    have hfun : (fun j : Fin m ↦ MvPolynomial.eval (dualSymmMap m y) (B j)) = esymmMap m y :=
      funext fun j ↦
        (congrFun ((exists_dual_esymm_transition m).choose_spec.choose_spec.2 y) j).symm
    have hev' := congrArg (MvPolynomial.eval y) heqv
    rw [eval_aeval_mvPolynomial] at hev'; rwa [dualSymmDiscPoly, eval_aeval_mvPolynomial, hfun]
  rw [hev, eval_injDiscPoly_ne_zero_iff]; simp only [Finset.coe_univ, Set.injOn_univ]

private lemma dualSymmDiscPoly_ne_zero (m : ℕ) : dualSymmDiscPoly m ≠ 0 := fun h0 ↦ by
  have hnz := (eval_dualSymmDiscPoly_ne_zero_iff m (fun k : Fin m ↦ (k.1 : ℂ))).mpr
    fun _ _ h ↦ Fin.ext (Nat.cast_injective h); simp [h0] at hnz

private lemma isInvertible_fderiv_dualSymmMap {m : ℕ} {y₀ : Fin m → ℂ}
    (hy₀ : Function.Injective y₀) :
    ∃ L : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ), fderiv ℂ (dualSymmMap m) y₀ = L := by
  classical
  let J : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun k i ↦
    partialDeriv i (fun z ↦ MvPolynomial.eval z (dualSymmY m (k.1 + 1) ℂ)) y₀
  let C : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun d i ↦ ((d.1 + 1).factorial : ℂ) *
    ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard (d.1 + 1),
      if i ∈ I then (∏ j ∈ I.erase i, (y₀ j - y₀ i))⁻¹ else 0
  have hCJ : C * Jᵀ = 1 := by
    ext d k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ i : Fin m, C d i * Jᵀ i k) =
        symmDiffOpY (d.1 + 1) (fun z ↦ MvPolynomial.eval z (dualSymmY m (k.1 + 1) ℂ)) y₀ := by
      simp only [C, J, Matrix.transpose_apply, Matrix.of_apply, mul_assoc, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm, symmDiffOpY_def]; simp_rw [diffOpY_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      simp_rw [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [div_eq_mul_inv, mul_comm]
    rw [hsum, fact_I_symmDiffOpY_dualSymmY (Nat.succ_pos k.1) k.isLt (Nat.succ_pos d.1) hy₀]
    by_cases hdk : d = k <;> simp [hdk, Fin.val_ne_of_ne]
  have hJC : J * Cᵀ = 1 := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using congrArg Matrix.transpose hCJ
  have hCJ' : Cᵀ * J = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin m))).mp hJC
  let L : (Fin m → ℂ) ≃L[ℂ] (Fin m → ℂ) :=
    { J.mulVecLin with
      invFun := Cᵀ.mulVecLin
      left_inv := fun v ↦ by
        change Cᵀ *ᵥ (J *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hCJ', Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change J *ᵥ (Cᵀ *ᵥ v) = v; rw [Matrix.mulVec_mulVec, hJC, Matrix.one_mulVec]
      continuous_toFun := J.mulVecLin.continuous_of_finiteDimensional
      continuous_invFun := Cᵀ.mulVecLin.continuous_of_finiteDimensional }
  have hfd : HasFDerivAt (dualSymmMap m) (L : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) y₀ := by
    rw [show (L : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) = ContinuousLinearMap.pi fun k ↦
        (ContinuousLinearMap.proj (R := ℂ) k).comp (L : (Fin m → ℂ) →L[ℂ] (Fin m → ℂ)) from
      by ext v k; rfl, hasFDerivAt_pi]
    intro k; refine (MvPolynomial.hasFDerivAt_eval (dualSymmY m (k.1 + 1) ℂ) y₀).congr_fderiv ?_
    ext v; simp [L, J, partialDeriv_eval, Matrix.mulVec, dotProduct, mul_comm]
  exact ⟨L, hfd.fderiv⟩

/-- **Symmetric holomorphic descent**: for any open set $U \subseteq \mathbb{C}^m$ and any
$S_m$-invariant holomorphic function $\eta$ on $U$, the image `dualSymmMap m '' U` is open and
there exists an analytic function $\psi$ on `dualSymmMap m '' U` such that
$\eta(y) = \psi(u_1(y), \dots, u_m(y))$ for all $y \in U$. -/
theorem symmetric_holomorphic_descent_dualSymmY {m : ℕ} {U : Set (Fin m → ℂ)}
    (hU : IsOpen U) {η : (Fin m → ℂ) → ℂ} (hη_diff : DifferentiableOn ℂ η U)
    (hη_symm : ∀ σ : Equiv.Perm (Fin m), ∀ y ∈ U, (fun k ↦ y (σ⁻¹ k)) ∈ U →
      η (fun k ↦ y (σ⁻¹ k)) = η y) :
    IsOpen (dualSymmMap m '' U) ∧
      ∃ ψ : (Fin m → ℂ) → ℂ, AnalyticOnNhd ℂ ψ (dualSymmMap m '' U) ∧
        ∀ y ∈ U, η y = ψ (dualSymmMap m y) :=
  holomorphic_descent_of_openMap (analyticOnNhd_dualSymmMap m) (isOpenMap_dualSymmMap m)
    (dualSymmDiscPoly_ne_zero m) (fun _ h ↦ isInvertible_fderiv_dualSymmMap
      ((eval_dualSymmDiscPoly_ne_zero_iff m _).mp h)) hU hη_diff fun y₁ hy₁ y₂ hy₂ heq ↦ by
    obtain ⟨σ, hσ⟩ := dualSymmMap_eq_iff.mp heq
    have hσ' : (fun k ↦ y₁ ((σ⁻¹)⁻¹ k)) = y₂ := funext fun k ↦ by simpa using congrFun hσ k
    rw [← hσ', hη_symm σ⁻¹ y₁ hy₁ (hσ' ▸ hy₂)]

end SymmetricDescent

section BlockPartitionAndFactM

/-- Block index set $H_\alpha = \{i \in \mathbb{N}_n \mid \mathrm{block}(i) = \alpha\}$. -/
def blockSet {n M : ℕ} (block : Fin n → Fin M) (α : Fin M) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ block i = α)
theorem blockSet_def {n M : ℕ} (block : Fin n → Fin M) (α : Fin M) :
    blockSet block α = Finset.univ.filter (fun i ↦ block i = α) := rfl
@[simp, grind =] theorem mem_blockSet_iff {n M : ℕ} (block : Fin n → Fin M) (α : Fin M)
    (i : Fin n) : i ∈ blockSet block α ↔ block i = α := by simp [blockSet]
theorem blockSet_nonempty {n M : ℕ} {block : Fin n → Fin M} (hblock : Function.Surjective block)
    (α : Fin M) : (blockSet block α).Nonempty := by
  obtain ⟨i, hi⟩ := hblock α; exact ⟨i, (mem_blockSet_iff block α i).mpr hi⟩

/-- Canonical order equivalence `Fin (blockSet block α).card ≃ blockSet block α`. -/
noncomputable def blockElemEquiv {n M : ℕ} (block : Fin n → Fin M) (α : Fin M) :
    Fin (blockSet block α).card ≃ blockSet block α :=
  (Finset.orderIsoOfFin (blockSet block α) rfl).toEquiv
theorem blockElemEquiv_def {n M : ℕ} (block : Fin n → Fin M) (α : Fin M) :
    blockElemEquiv block α = (Finset.orderIsoOfFin (blockSet block α) rfl).toEquiv := rfl

/-- Canonical block-coordinate equivalence `(Σ α : Fin M, Fin (blockSet block α).card) ≃ Fin n`. -/
noncomputable def blockCoordEquiv {n M : ℕ} (block : Fin n → Fin M) :
    (Σ α : Fin M, Fin (blockSet block α).card) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun α ↦ (blockElemEquiv block α).trans
    (Equiv.subtypeEquivRight fun i ↦ mem_blockSet_iff block α i)).trans
    (Equiv.sigmaFiberEquiv block)
theorem blockCoordEquiv_def {n M : ℕ} (block : Fin n → Fin M) :
    blockCoordEquiv block = (Equiv.sigmaCongrRight fun α ↦ (blockElemEquiv block α).trans
      (Equiv.subtypeEquivRight fun i ↦ mem_blockSet_iff block α i)).trans
      (Equiv.sigmaFiberEquiv block) := rfl
@[simp] theorem blockCoordEquiv_apply {n M : ℕ} (block : Fin n → Fin M) (α : Fin M)
    (k : Fin (blockSet block α).card) :
    blockCoordEquiv block ⟨α, k⟩ = (blockElemEquiv block α k).1 := rfl
theorem block_blockCoordEquiv_apply {n M : ℕ} (block : Fin n → Fin M) (α : Fin M)
    (k : Fin (blockSet block α).card) : block (blockCoordEquiv block ⟨α, k⟩) = α :=
  (mem_blockSet_iff block α _).mp (blockElemEquiv block α k).2

private noncomputable def blockSplitCLE {n M : ℕ} (block : Fin n → Fin M) :
    (Fin n → ℂ) ≃L[ℂ] (∀ α : Fin M, Fin (blockSet block α).card → ℂ) where
  toFun y α j := y (blockElemEquiv block α j).1
  invFun w i := let p := (blockCoordEquiv block).symm i; w p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv y := funext fun i ↦ by
    let p := (blockCoordEquiv block).symm i; change y (blockElemEquiv block p.1 p.2).1 = y i
    rw [← blockCoordEquiv_apply, (blockCoordEquiv block).apply_symm_apply]
  right_inv w := funext fun α ↦ funext fun j ↦ by
    dsimp only; rw [← blockCoordEquiv_apply, Equiv.symm_apply_apply]
  continuous_toFun := continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _
  continuous_invFun := continuous_pi fun i ↦
    (continuous_apply ((blockCoordEquiv block).symm i).2).comp
      (continuous_apply ((blockCoordEquiv block).symm i).1)

private lemma blockSplitCLE_apply {n M : ℕ} (block : Fin n → Fin M) (y : Fin n → ℂ)
    (α : Fin M) (j : Fin (blockSet block α).card) :
    blockSplitCLE block y α j = y (blockElemEquiv block α j).1 := rfl

/-- The combined block dual coordinate map packing
`((dualSymmY (blockSet block α).card (k.1 + 1) ℂ).eval (y ∘ blockElemEquiv block α))_{α, k}`
into `Fin n → ℂ` via `blockCoordEquiv block`. -/
noncomputable def blockDualMap {n M : ℕ} (block : Fin n → Fin M) (y : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ let p := (blockCoordEquiv block).symm i
    MvPolynomial.eval (fun j ↦ y (blockElemEquiv block p.1 j).1)
      (dualSymmY (blockSet block p.1).card (p.2.1 + 1) ℂ)
theorem blockDualMap_def {n M : ℕ} (block : Fin n → Fin M) (y : Fin n → ℂ) :
    blockDualMap block y = fun i ↦ let p := (blockCoordEquiv block).symm i
      MvPolynomial.eval (fun j ↦ y (blockElemEquiv block p.1 j).1)
        (dualSymmY (blockSet block p.1).card (p.2.1 + 1) ℂ) := rfl
theorem blockDualMap_apply_coord {n M : ℕ} (block : Fin n → Fin M) (y : Fin n → ℂ) (α : Fin M)
    (k : Fin (blockSet block α).card) :
    blockDualMap block y (blockCoordEquiv block ⟨α, k⟩) =
      MvPolynomial.eval (fun j ↦ y (blockElemEquiv block α j).1)
        (dualSymmY (blockSet block α).card (k.1 + 1) ℂ) := by
  rw [blockDualMap_def]; dsimp only; rw [Equiv.symm_apply_apply]

private lemma blockDualMap_eq_comp {n M : ℕ} (block : Fin n → Fin M) (y : Fin n → ℂ) :
    blockDualMap block y = (blockSplitCLE block).symm
      (Pi.map (fun α ↦ dualSymmMap (blockSet block α).card) (blockSplitCLE block y)) := by
  ext i; rfl

theorem continuous_blockDualMap {n M : ℕ} (block : Fin n → Fin M) :
    Continuous (blockDualMap block) := by
  rw [show blockDualMap block = (blockSplitCLE block).symm ∘
      Pi.map (fun α ↦ dualSymmMap (blockSet block α).card) ∘ blockSplitCLE block from
    funext (blockDualMap_eq_comp block)]
  exact (blockSplitCLE block).symm.continuous.comp ((continuous_pi fun α ↦
    (continuous_dualSymmMap _).comp (continuous_apply α)).comp (blockSplitCLE block).continuous)

theorem analyticOnNhd_blockDualMap {n M : ℕ} (block : Fin n → Fin M) :
    AnalyticOnNhd ℂ (blockDualMap block) Set.univ := fun y _ ↦ by
  rw [show blockDualMap block = fun z ↦ (blockSplitCLE block).symm
      (fun α ↦ dualSymmMap (blockSet block α).card (blockSplitCLE block z α)) from
    funext (blockDualMap_eq_comp block)]
  let Pα (α : Fin M) : (Fin n → ℂ) →L[ℂ] (Fin (blockSet block α).card → ℂ) :=
    (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun β ↦ Fin (blockSet block β).card → ℂ) α).comp (blockSplitCLE block : _ →L[ℂ] _)
  exact ((blockSplitCLE block).symm.analyticAt _).comp (AnalyticAt.pi fun α ↦
    (analyticOnNhd_dualSymmMap _ _ (Set.mem_univ _)).comp ((Pα α).analyticAt y))

/-- The combined block dual coordinate map `blockDualMap block` is an open map. -/
theorem isOpenMap_blockDualMap {n M : ℕ} (block : Fin n → Fin M) :
    IsOpenMap (blockDualMap block) := by
  rw [show blockDualMap block = (blockSplitCLE block).symm ∘
      Pi.map (fun α ↦ dualSymmMap (blockSet block α).card) ∘ blockSplitCLE block from
    funext (blockDualMap_eq_comp block)]
  exact (blockSplitCLE block).symm.isOpenMap.comp ((IsOpenMap.piMap
    (fun α ↦ isOpenMap_dualSymmMap _) (Filter.Eventually.of_forall fun α ↦
      surjective_dualSymmMap _)).comp (blockSplitCLE block).isOpenMap)

theorem blockDualMap_eq_iff {n M : ℕ} (block : Fin n → Fin M) {y₁ y₂ : Fin n → ℂ} :
    blockDualMap block y₁ = blockDualMap block y₂ ↔
      ∃ σ : Equiv.Perm (Fin n), (∀ i, block (σ i) = block i) ∧ y₁ ∘ σ = y₂ := by
  simp only [blockDualMap_eq_comp, EquivLike.apply_eq_iff_eq]; constructor
  · intro h
    have hα : ∀ α : Fin M, ∃ σ_α : Equiv.Perm (Fin (blockSet block α).card),
        (fun j ↦ y₁ (blockElemEquiv block α (σ_α j)).1) =
          fun j ↦ y₂ (blockElemEquiv block α j).1 := fun α ↦ by
      have h1 := congrFun h α; simp only [Pi.map_apply, dualSymmMap_eq_iff] at h1; exact h1
    choose σ_α hσ_α using hα
    let σ : Equiv.Perm (Fin n) :=
      (blockCoordEquiv block).symm.trans ((Equiv.sigmaCongrRight σ_α).trans (blockCoordEquiv block))
    refine ⟨σ, fun i ↦ ?_, funext fun i ↦ ?_⟩
    · let p := (blockCoordEquiv block).symm i
      rw [show σ i = blockCoordEquiv block ⟨p.1, σ_α p.1 p.2⟩ from by simp [σ, p],
        block_blockCoordEquiv_apply block]
      conv_rhs =>
        rw [← (blockCoordEquiv block).apply_symm_apply i, block_blockCoordEquiv_apply block]
    · let p := (blockCoordEquiv block).symm i; change y₁ (σ i) = y₂ i
      rw [show σ i = (blockElemEquiv block p.1 (σ_α p.1 p.2)).1 from by simp [σ, p],
        congrFun (hσ_α p.1) p.2]
      conv_rhs => rw [← (blockCoordEquiv block).apply_symm_apply i, blockCoordEquiv_apply]
  · rintro ⟨σ, hσ_blk, rfl⟩; ext α k; simp only [Pi.map_apply]
    let f : Fin (blockSet block α).card → Fin (blockSet block α).card := fun j ↦
      (blockElemEquiv block α).symm ⟨σ (blockElemEquiv block α j).1, by
        rw [mem_blockSet_iff, hσ_blk]
        exact (mem_blockSet_iff block α _).mp (blockElemEquiv block α j).2⟩
    have hfinj : Function.Injective f := fun j₁ j₂ h ↦ (blockElemEquiv block α).injective
      (Subtype.ext (σ.injective
        (by simpa [f] using congrArg (fun x ↦ (blockElemEquiv block α x).1) h)))
    refine congrFun (dualSymmMap_eq_iff.mpr ⟨Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩), funext fun j ↦ ?_⟩) k
    simp [f, blockSplitCLE_apply]

private noncomputable def blockDualDiscPoly {n M : ℕ} (block : Fin n → Fin M) :
    MvPolynomial (Fin n) ℂ :=
  ∏ α : Fin M, MvPolynomial.rename (fun k ↦ blockCoordEquiv block ⟨α, k⟩)
    (dualSymmDiscPoly (blockSet block α).card)

private lemma eval_blockDualDiscPoly_ne_zero_iff {n M : ℕ} (block : Fin n → Fin M)
    (y : Fin n → ℂ) :
    MvPolynomial.eval (blockDualMap block y) (blockDualDiscPoly block) ≠ 0 ↔
      ∀ α : Fin M, Set.InjOn y (blockSet block α) := by
  classical
  have hterm : ∀ α : Fin M, MvPolynomial.eval (blockDualMap block y)
        (MvPolynomial.rename (fun k ↦ blockCoordEquiv block ⟨α, k⟩)
          (dualSymmDiscPoly (blockSet block α).card)) =
      MvPolynomial.eval (dualSymmMap (blockSet block α).card
          (fun j ↦ y (blockElemEquiv block α j).1))
        (dualSymmDiscPoly (blockSet block α).card) := fun α ↦ by
    rw [MvPolynomial.eval_rename]; exact congrArg (fun g ↦ MvPolynomial.eval g _)
      (funext fun k ↦ blockDualMap_apply_coord block y α k)
  simp only [blockDualDiscPoly, map_prod, hterm, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_true_left, eval_dualSymmDiscPoly_ne_zero_iff]
  refine forall_congr' fun α ↦ ⟨fun hinj i₁ hi₁ i₂ hi₂ heq ↦ ?_, fun hinj j₁ j₂ heq ↦
    (blockElemEquiv block α).injective (Subtype.ext
      (hinj (blockElemEquiv block α j₁).2 (blockElemEquiv block α j₂).2 heq))⟩
  simpa using congrArg (fun x ↦ (blockElemEquiv block α x).1)
    (hinj (a₁ := (blockElemEquiv block α).symm ⟨i₁, hi₁⟩)
      (a₂ := (blockElemEquiv block α).symm ⟨i₂, hi₂⟩) (by simpa using heq))

private lemma blockDualDiscPoly_ne_zero {n M : ℕ} (block : Fin n → Fin M) :
    blockDualDiscPoly block ≠ 0 := fun h0 ↦ by
  have hnz := (eval_blockDualDiscPoly_ne_zero_iff block (fun i : Fin n ↦ (i.1 : ℂ))).mpr
    fun _ _ _ _ _ h ↦ Fin.ext (Nat.cast_injective h); simp [h0] at hnz

private lemma isInvertible_fderiv_blockDualMap {n M : ℕ} (block : Fin n → Fin M)
    {y₀ : Fin n → ℂ} (hy₀ : ∀ α : Fin M, Set.InjOn y₀ (blockSet block α)) :
    ∃ L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ), fderiv ℂ (blockDualMap block) y₀ = L := by
  have hblk_inv : ∀ α : Fin M, ∃ Lα : (Fin (blockSet block α).card → ℂ) ≃L[ℂ]
      (Fin (blockSet block α).card → ℂ),
      fderiv ℂ (dualSymmMap (blockSet block α).card)
        (fun j ↦ y₀ (blockElemEquiv block α j).1) = Lα := fun α ↦
    isInvertible_fderiv_dualSymmMap fun j₁ j₂ heq ↦ (blockElemEquiv block α).injective
      (Subtype.ext (hy₀ α (blockElemEquiv block α j₁).2 (blockElemEquiv block α j₂).2 heq))
  choose Lα hLα using hblk_inv
  let D_lin := ContinuousLinearEquiv.piCongrRight fun α ↦ Lα α
  let L : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    (blockSplitCLE block).trans (D_lin.trans (blockSplitCLE block).symm)
  let proj (α : Fin M) := ContinuousLinearMap.proj (R := ℂ)
    (φ := fun β ↦ Fin (blockSet block β).card → ℂ) α
  let D_clm := ContinuousLinearMap.pi fun α ↦ (Lα α).toContinuousLinearMap.comp (proj α)
  have hD_fderiv : HasFDerivAt (fun w : ∀ α : Fin M, Fin (blockSet block α).card → ℂ ↦
        fun α ↦ dualSymmMap (blockSet block α).card (w α)) (D_lin : _ →L[ℂ] _)
      (blockSplitCLE block y₀) := by
    refine HasFDerivAt.congr_fderiv (f' := D_clm) ?_ (by ext w α k; rfl)
    rw [hasFDerivAt_pi]; intro α
    have hf₀ : HasFDerivAt (dualSymmMap (blockSet block α).card)
        (Lα α : (Fin (blockSet block α).card → ℂ) →L[ℂ] (Fin (blockSet block α).card → ℂ))
        (blockSplitCLE block y₀ α) :=
      ((analyticOnNhd_dualSymmMap (blockSet block α).card _
        (Set.mem_univ _)).differentiableAt.hasFDerivAt).congr_fderiv (hLα α)
    exact hf₀.comp (blockSplitCLE block y₀) (proj α).hasFDerivAt
  have hcomp := (blockSplitCLE block).symm.hasFDerivAt.comp y₀
    (hD_fderiv.comp y₀ (blockSplitCLE block).hasFDerivAt)
  have hfd := (hcomp.congr_fderiv (by ext v i; rfl)).fderiv
  rw [show (blockSplitCLE block).symm ∘ (fun w : ∀ α, Fin (blockSet block α).card → ℂ ↦
      fun α ↦ dualSymmMap (blockSet block α).card (w α)) ∘ blockSplitCLE block =
      blockDualMap block from funext fun z ↦ (blockDualMap_eq_comp block z).symm] at hfd
  exact ⟨L, hfd⟩

/-- Stability of $U \subseteq \mathbb{C}^n$ under $\prod_\alpha S_{H_\alpha} \le S_n$. -/
def IsBlockPermStable {n M : ℕ} (block : Fin n → Fin M) (U : Set (Fin n → ℂ)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), (∀ i, block (σ i) = block i) → ∀ y ∈ U, (fun k ↦ y (σ⁻¹ k)) ∈ U
theorem isBlockPermStable_iff {n M : ℕ} (block : Fin n → Fin M) (U : Set (Fin n → ℂ)) :
    IsBlockPermStable block U ↔
      ∀ σ : Equiv.Perm (Fin n), (∀ i, block (σ i) = block i) →
        ∀ y ∈ U, (fun k ↦ y (σ⁻¹ k)) ∈ U := Iff.rfl

/-- Invariance of $\eta : \mathbb{C}^n \to \mathbb{C}$ on $U$ under $\prod_\alpha S_{H_\alpha}$. -/
def IsBlockPermInvariantOn {n M : ℕ} (block : Fin n → Fin M) (U : Set (Fin n → ℂ))
    (η : (Fin n → ℂ) → ℂ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), (∀ i, block (σ i) = block i) →
    ∀ y ∈ U, (fun k ↦ y (σ⁻¹ k)) ∈ U → η (fun k ↦ y (σ⁻¹ k)) = η y
theorem isBlockPermInvariantOn_iff {n M : ℕ} (block : Fin n → Fin M) (U : Set (Fin n → ℂ))
    (η : (Fin n → ℂ) → ℂ) :
    IsBlockPermInvariantOn block U η ↔
      ∀ σ : Equiv.Perm (Fin n), (∀ i, block (σ i) = block i) →
        ∀ y ∈ U, (fun k ↦ y (σ⁻¹ k)) ∈ U → η (fun k ↦ y (σ⁻¹ k)) = η y := Iff.rfl
theorem isBlockPermInvariantOn_of_snInvariant {n M : ℕ} (block : Fin n → Fin M)
    {U : Set (Fin n → ℂ)} {η : (Fin n → ℂ) → ℂ}
    (hη : ∀ σ : Equiv.Perm (Fin n), ∀ y ∈ U, η (fun k ↦ y (σ⁻¹ k)) = η y) :
    IsBlockPermInvariantOn block U η := fun σ _ y hy _ ↦ hη σ y hy

/-- Any open neighborhood of a point constant on every block contains a block-permutation-stable
open polydisc around that point. -/
theorem exists_blockPermStable_ball_subset {n M : ℕ} (block : Fin n → Fin M)
    {V : Set (Fin n → ℂ)} (hV : IsOpen V) {y₀ : Fin n → ℂ} (hy₀V : y₀ ∈ V)
    (hy₀_blk : ∀ i j, block i = block j → y₀ i = y₀ j) :
    ∃ δ : ℝ, 0 < δ ∧
      let U := Set.univ.pi fun i ↦ Metric.ball (y₀ i) δ
      IsOpen U ∧ y₀ ∈ U ∧ U ⊆ V ∧ IsBlockPermStable block U := by
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.mp hV y₀ hy₀V
  refine ⟨δ, hδ, isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball,
    fun _ _ ↦ Metric.mem_ball_self hδ, by simpa only [← ball_pi y₀ hδ] using hδV, ?_⟩
  intro σ hσ y hy k _
  have hblk : block (σ⁻¹ k) = block k := by simpa using (hσ (σ⁻¹ k)).symm
  rw [Metric.mem_ball, hy₀_blk k (σ⁻¹ k) hblk.symm]; exact hy (σ⁻¹ k) (Set.mem_univ _)

/-- The block symmetrized differential operator
$\partial_{H_\alpha}^d \eta(y) := d! \sum_{I \subseteq H_\alpha,\, |I| = d} D_I \eta(y)$. -/
noncomputable def blockSymmDiffOpY {n : ℕ} (H : Finset (Fin n)) (d : ℕ)
    (η : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) : ℂ :=
  (d.factorial : ℂ) * ∑ I ∈ H.powersetCard d, diffOpY I η y
theorem blockSymmDiffOpY_def {n : ℕ} (H : Finset (Fin n)) (d : ℕ) (η : (Fin n → ℂ) → ℂ)
    (y : Fin n → ℂ) :
    blockSymmDiffOpY H d η y = (d.factorial : ℂ) * ∑ I ∈ H.powersetCard d, diffOpY I η y := rfl
@[simp] theorem blockSymmDiffOpY_univ {n : ℕ} (d : ℕ) (η : (Fin n → ℂ) → ℂ) (y : Fin n → ℂ) :
    blockSymmDiffOpY (Finset.univ : Finset (Fin n)) d η y = symmDiffOpY d η y := by
  rw [blockSymmDiffOpY_def, symmDiffOpY_def]

/-- **Multi-block symmetric holomorphic descent**: any holomorphic function $\eta$ invariant under
$\prod_\alpha S_{H_\alpha}$ on an open set $U$ descends to an analytic function $\psi$ on the open
image `blockDualMap block '' U`. -/
theorem blockDualMap_holomorphic_descent {n M : ℕ} (block : Fin n → Fin M)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {η : (Fin n → ℂ) → ℂ}
    (hη_diff : DifferentiableOn ℂ η U) (hη_inv : IsBlockPermInvariantOn block U η) :
    IsOpen (blockDualMap block '' U) ∧
      ∃ ψ : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ ψ (blockDualMap block '' U) ∧
        ∀ y ∈ U, η y = ψ (blockDualMap block y) :=
  holomorphic_descent_of_openMap (analyticOnNhd_blockDualMap block) (isOpenMap_blockDualMap block)
    (blockDualDiscPoly_ne_zero block) (fun _ h ↦ isInvertible_fderiv_blockDualMap block
      ((eval_blockDualDiscPoly_ne_zero_iff block _).mp h)) hU hη_diff fun y₁ hy₁ y₂ hy₂ heq ↦ by
    obtain ⟨σ, hσ_blk, hσ⟩ := (blockDualMap_eq_iff block).mp heq
    have hσ_inv_blk : ∀ i, block (σ⁻¹ i) = block i := fun i ↦ by simpa using (hσ_blk (σ⁻¹ i)).symm
    have hσ' : (fun k ↦ y₁ ((σ⁻¹)⁻¹ k)) = y₂ := funext fun k ↦ by simpa using congrFun hσ k
    rw [← hσ', hη_inv σ⁻¹ hσ_inv_blk y₁ hy₁ (hσ' ▸ hy₂)]

private lemma partialDeriv_comp_fn {n m : ℕ} (i : Fin n) {u : (Fin n → ℂ) → (Fin m → ℂ)}
    {ψ : (Fin m → ℂ) → ℂ} {y₀ : Fin n → ℂ}
    (hu : ∀ j : Fin m, DifferentiableAt ℂ (fun y ↦ u y j) y₀)
    (hψ : DifferentiableAt ℂ ψ (u y₀)) :
    partialDeriv i (fun y ↦ ψ (u y)) y₀ =
      ∑ j : Fin m, partialDeriv j ψ (u y₀) * partialDeriv i (fun y ↦ u y j) y₀ := by
  classical
  have hcomp := hψ.hasFDerivAt.comp y₀ (hasFDerivAt_pi.mpr fun j ↦ (hu j).hasFDerivAt)
  change partialDeriv i (ψ ∘ u) y₀ = _
  rw [partialDeriv_eq_fderiv i hcomp.differentiableAt, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  let v := ContinuousLinearMap.pi (fun j ↦ fderiv ℂ (fun y ↦ u y j) y₀) (Pi.single i 1)
  have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : ℂ) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  change fderiv ℂ ψ (u y₀) v = _; conv_lhs => rw [hv]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm, partialDeriv_eq_fderiv j hψ, partialDeriv_eq_fderiv i (hu j)]
  simp [v]

/-- **Block chain rule**: whenever $\eta = \psi \circ \mathrm{blockDualMap}$ near $y$ with $\psi$
differentiable at $\mathrm{blockDualMap}(y)$ and $y$ injective on $H_\alpha$,
$\partial_{H_\alpha}^d \eta(y) = \partial_{u_{\alpha, d}} \psi(\mathrm{blockDualMap}(y))$. -/
theorem blockSymmDiffOpY_comp_blockDualMap {n M : ℕ} (block : Fin n → Fin M) (α : Fin M)
    {d : ℕ} (hd1 : 1 ≤ d) (hd_card : d ≤ (blockSet block α).card) {η ψ : (Fin n → ℂ) → ℂ}
    {y : Fin n → ℂ} (hy : Set.InjOn y (blockSet block α))
    (hψ : DifferentiableAt ℂ ψ (blockDualMap block y))
    (hη : η =ᶠ[nhds y] fun z ↦ ψ (blockDualMap block z)) :
    blockSymmDiffOpY (blockSet block α) d η y =
      partialDeriv (blockCoordEquiv block ⟨α, ⟨d - 1, by omega⟩⟩) ψ (blockDualMap block y) := by
  classical
  let emb : Fin (blockSet block α).card ↪ Fin n :=
    ⟨fun r ↦ (blockElemEquiv block α r).1,
      fun _ _ h ↦ (blockElemEquiv block α).injective (Subtype.ext h)⟩
  let y_α : Fin (blockSet block α).card → ℂ := fun r ↦ y (emb r)
  have hy_α_inj : Function.Injective y_α := fun r₁ r₂ heq ↦ (blockElemEquiv block α).injective
    (Subtype.ext (hy (blockElemEquiv block α r₁).2 (blockElemEquiv block α r₂).2 heq))
  have hu_diff : ∀ j : Fin n, DifferentiableAt ℂ (fun z ↦ blockDualMap block z j) y := fun j ↦
    differentiableAt_pi.mp (analyticOnNhd_blockDualMap block y (Set.mem_univ y)).differentiableAt j
  have hpd_r : ∀ r : Fin (blockSet block α).card, partialDeriv (emb r) η y =
      ∑ k : Fin (blockSet block α).card,
        partialDeriv (blockCoordEquiv block ⟨α, k⟩) ψ (blockDualMap block y) *
          partialDeriv r (fun w ↦ MvPolynomial.eval w
            (dualSymmY (blockSet block α).card (k.1 + 1) ℂ)) y_α := fun r ↦ by
    rw [partialDeriv_congr_nhds (emb r) hη, partialDeriv_comp_fn (emb r) hu_diff hψ,
      ← (blockCoordEquiv block).sum_comp, Fintype.sum_sigma]
    refine Finset.sum_eq_single α (fun β _ hβα ↦ Finset.sum_eq_zero fun k _ ↦ ?_)
      (fun hm ↦ absurd (Finset.mem_univ α) hm) |>.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    · have hconst : (fun t ↦ blockDualMap block (Function.update y (emb r) t)
          (blockCoordEquiv block ⟨β, k⟩)) =
          fun _ ↦ blockDualMap block y (blockCoordEquiv block ⟨β, k⟩) := by
        ext t; rw [blockDualMap_apply_coord, blockDualMap_apply_coord]
        refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun s ↦ ?_)
        have hne : (blockElemEquiv block β s).1 ≠ emb r := fun heq ↦ hβα <| by
          rw [← (mem_blockSet_iff block β _).mp (blockElemEquiv block β s).2, heq]
          exact (mem_blockSet_iff block α _).mp (blockElemEquiv block α r).2
        simp [Function.update_of_ne hne]
      rw [show partialDeriv (emb r) (fun z ↦ blockDualMap block z
          (blockCoordEquiv block ⟨β, k⟩)) y = 0 from by rw [partialDeriv_def, hconst]; simp,
        mul_zero]
    · have hfun : (fun t ↦ blockDualMap block (Function.update y (emb r) t)
            (blockCoordEquiv block ⟨α, k⟩)) =
          fun t ↦ MvPolynomial.eval (Function.update y_α r t)
            (dualSymmY (blockSet block α).card (k.1 + 1) ℂ) := by
        ext t; rw [blockDualMap_apply_coord]
        refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun s ↦ ?_)
        by_cases hs : s = r
        · subst hs; change Function.update y (emb s) t (emb s) = _; simp
        · change Function.update y (emb r) t (emb s) = _
          rw [Function.update_of_ne (emb.injective.ne hs), Function.update_of_ne hs]
      have hval : y_α r = y (emb r) := rfl
      have hpd_eq : partialDeriv (emb r) (fun z ↦ blockDualMap block z
          (blockCoordEquiv block ⟨α, k⟩)) y = partialDeriv r (fun w ↦ MvPolynomial.eval w
          (dualSymmY (blockSet block α).card (k.1 + 1) ℂ)) y_α := by
        rw [partialDeriv_def, hfun, ← hval, partialDeriv_def]
      rw [hpd_eq]
  have hmap : (Finset.univ : Finset (Fin (blockSet block α).card)).map emb = blockSet block α := by
    ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (blockElemEquiv block α r).2, fun hi ↦
      ⟨(blockElemEquiv block α).symm ⟨i, hi⟩,
        congrArg Subtype.val ((blockElemEquiv block α).apply_symm_apply ⟨i, hi⟩)⟩⟩
  conv_lhs => rw [blockSymmDiffOpY_def, ← hmap, Finset.powersetCard_map, Finset.sum_map]
  have hsum_J : ∀ J ∈ (Finset.univ : Finset (Fin (blockSet block α).card)).powersetCard d,
      diffOpY ((Finset.mapEmbedding emb).toEmbedding J) η y = ∑ k : Fin (blockSet block α).card,
        partialDeriv (blockCoordEquiv block ⟨α, k⟩) ψ (blockDualMap block y) *
          diffOpY J (fun w ↦ MvPolynomial.eval w
            (dualSymmY (blockSet block α).card (k.1 + 1) ℂ)) y_α := fun J _ ↦ by
    change diffOpY (J.map emb) η y = _; rw [diffOpY_def, Finset.sum_map]
    simp_rw [hpd_r, Finset.sum_div, ← Finset.map_erase, Finset.prod_map, mul_div_assoc]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, diffOpY_def]
  rw [Finset.sum_congr rfl hsum_J, Finset.sum_comm, Finset.mul_sum]
  have hbij : ∀ k : Fin (blockSet block α).card,
      (d.factorial : ℂ) * ∑ J ∈ (Finset.univ : Finset (Fin (blockSet block α).card)).powersetCard d,
        partialDeriv (blockCoordEquiv block ⟨α, k⟩) ψ (blockDualMap block y) *
          diffOpY J (fun w ↦ MvPolynomial.eval w
            (dualSymmY (blockSet block α).card (k.1 + 1) ℂ)) y_α =
        partialDeriv (blockCoordEquiv block ⟨α, k⟩) ψ (blockDualMap block y) *
          if d = k.1 + 1 then 1 else 0 := fun k ↦ by
    rw [← Finset.mul_sum, mul_left_comm, ← symmDiffOpY_def,
      fact_I_symmDiffOpY_dualSymmY (Nat.succ_pos k.1) k.isLt hd1 hy_α_inj]
  simp_rw [hbij]; let d₀ : Fin (blockSet block α).card := ⟨d - 1, by omega⟩
  rw [Finset.sum_eq_single d₀]
  · simp [d₀, Nat.sub_add_cancel hd1]
  · intro k _ hk; have hne : d ≠ k.1 + 1 := fun h ↦ hk (Fin.ext (by dsimp [d₀]; omega)); simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Block-coordinate representation: for any open set $U$, point $y^0 \in U$, and holomorphic
block-invariant $\eta$ on $U$, $\eta$ descends to an analytic function $\psi$ on
`blockDualMap block '' U` such that $\partial_{H_\alpha}^d \eta(y) =
\partial_{u_{\alpha, d}}\psi(\mathrm{blockDualMap}(y))$ whenever $y \in U$ is injective on
$H_\alpha$, extending holomorphically across $y^0$. -/
theorem fact_M_block_coord_rep {n M : ℕ} (block : Fin n → Fin M)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {y₀ : Fin n → ℂ} (hy₀ : y₀ ∈ U)
    {η : (Fin n → ℂ) → ℂ} (hη_diff : DifferentiableOn ℂ η U)
    (hη_inv : IsBlockPermInvariantOn block U η) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ blockDualMap block y₀ ∈ W ∧
      ∃ ψ : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ ψ W ∧
        (∀ y ∈ U, η y = ψ (blockDualMap block y)) ∧
        (∀ α : Fin M, ∀ d : ℕ, (hd1 : 1 ≤ d) → (hd : d ≤ (blockSet block α).card) →
          (∀ y ∈ U, Set.InjOn y (blockSet block α) →
            blockSymmDiffOpY (blockSet block α) d η y =
              partialDeriv (blockCoordEquiv block ⟨α, ⟨d - 1, by omega⟩⟩)
                ψ (blockDualMap block y)) ∧
          AnalyticOnNhd ℂ (fun y ↦
            partialDeriv (blockCoordEquiv block ⟨α, ⟨d - 1, by omega⟩⟩)
              ψ (blockDualMap block y)) U) := by
  obtain ⟨hW_open, ψ, hψ_an, hψ_eq⟩ := blockDualMap_holomorphic_descent block hU hη_diff hη_inv
  refine ⟨blockDualMap block '' U, hW_open, ⟨y₀, hy₀, rfl⟩, ψ, hψ_an, hψ_eq, ?_⟩
  intro α d hd1 hd_card; let idx := blockCoordEquiv block ⟨α, ⟨d - 1, by omega⟩⟩
  refine ⟨fun y hyU hy_inj ↦ blockSymmDiffOpY_comp_blockDualMap block α hd1 hd_card hy_inj
    (hψ_an _ ⟨y, hyU, rfl⟩).differentiableAt (Filter.eventually_of_mem (hU.mem_nhds hyU) hψ_eq),
    fun y hyU ↦ ?_⟩
  have hpd_an : AnalyticOnNhd ℂ (partialDeriv idx ψ) (blockDualMap block '' U) :=
    DifferentiableOn.analyticOnNhd_of_finiteDimensional (fun w hw ↦
      (((hψ_an.fderiv w hw).differentiableAt.clm_apply
        (differentiableAt_const _)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hW_open.mem_nhds hw) fun z hz ↦
          partialDeriv_eq_fderiv idx (hψ_an z hz).differentiableAt)).differentiableWithinAt)
      hW_open
  exact (hpd_an _ ⟨y, hyU, rfl⟩).comp (analyticOnNhd_blockDualMap block y (Set.mem_univ y))

private lemma dense_injOn_blockSet {n M : ℕ} (block : Fin n → Fin M) (α : Fin M) :
    Dense {y : Fin n → ℂ | Set.InjOn y (blockSet block α)} :=
  (dense_eval_ne_zero (injDiscPoly_ne_zero (blockSet block α))).mono fun y hy ↦
    (eval_injDiscPoly_ne_zero_iff (blockSet block α) y).mp hy

private lemma cauchy_integral_trace_subset {n : ℕ} {I : Finset (Fin n)} (hI : I.Nonempty)
    {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.closedBall c ρ))
    {y : Fin n → ℂ} (hy_inj : Set.InjOn y I) (hy_ball : ∀ i ∈ I, y i ∈ Metric.ball c ρ) :
    (∑ i ∈ I, h (y i) / ∏ j ∈ I.erase i, (y i - y j)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ ζ in C(c, ρ), (∏ j ∈ I, (ζ - y j))⁻¹ * h ζ := by
  classical
  have hpf : ∀ ζ ∈ Metric.sphere c ρ, (∏ j ∈ I, (ζ - y j))⁻¹ =
      ∑ i ∈ I, (∏ j ∈ I.erase i, (y i - y j))⁻¹ * (ζ - y i)⁻¹ := fun ζ hζ ↦ by
    have hζ_ne : ∀ j ∈ I, ζ ≠ y j := fun j hj heq ↦
      (hy_ball j hj).ne (heq ▸ Metric.mem_sphere.mp hζ)
    have hlag := Lagrange.eval_interpolate_not_at_node (s := I) (v := y) (1 : Fin n → ℂ)
      (x := ζ) hζ_ne
    rw [Lagrange.interpolate_one hy_inj hI, Polynomial.eval_one, Lagrange.eval_nodal] at hlag
    have hprod_ne : ∏ j ∈ I, (ζ - y j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hζ_ne j hj)
    have hpf' : (∏ j ∈ I, (ζ - y j))⁻¹ = ∑ i ∈ I, Lagrange.nodalWeight I y i * (ζ - y i)⁻¹ := by
      simpa [← mul_assoc, inv_mul_cancel₀ hprod_ne, Pi.one_apply] using
        congrArg (fun z : ℂ ↦ (∏ j ∈ I, (ζ - y j))⁻¹ * z) hlag
    simpa only [Lagrange.nodalWeight, Finset.prod_inv_distrib] using hpf'
  have hint_eq : (∮ ζ in C(c, ρ), (∏ j ∈ I, (ζ - y j))⁻¹ * h ζ) =
      ∑ i ∈ I, (∏ j ∈ I.erase i, (y i - y j))⁻¹ * ∮ ζ in C(c, ρ), (ζ - y i)⁻¹ * h ζ := by
    have hcongr : (∮ ζ in C(c, ρ), (∏ j ∈ I, (ζ - y j))⁻¹ * h ζ) =
        ∮ ζ in C(c, ρ), ∑ i ∈ I, ((∏ j ∈ I.erase i, (y i - y j))⁻¹ * ((ζ - y i)⁻¹ * h ζ)) :=
      circleIntegral.integral_congr hρ.le fun ζ hζ ↦ by
        rw [hpf ζ hζ, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hint_i : ∀ i ∈ I, CircleIntegrable (fun ζ ↦ (∏ j ∈ I.erase i, (y i - y j))⁻¹ *
        ((ζ - y i)⁻¹ * h ζ)) c ρ := fun i hi ↦
      (ContinuousOn.mul continuousOn_const
        ((ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun ζ hζ heq ↦ by
          have h1 : dist ζ c = ρ := Metric.mem_sphere.mp hζ
          change ζ - y i = 0 at heq; rw [sub_eq_zero.mp heq] at h1
          exact (hy_ball i hi).ne h1).mul
          (hh.continuousOn.mono Metric.sphere_subset_closedBall))).circleIntegrable hρ.le
    rw [hcongr, circleIntegral.integral_fun_sum hint_i]
    exact Finset.sum_congr rfl fun i _ ↦ circleIntegral.integral_const_mul _ _ c ρ
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hint_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hci := hh.circleIntegral_sub_inv_smul (hy_ball i hi)
  simp only [smul_eq_mul] at hci; rw [hci]; field_simp [h2piI]

/-- Repaired trace derivative formula for block symmetric operators: for $1 \le d \le |H_\alpha|$,
$f$ holomorphic on $V \ni b_\alpha$, and $y^0 = b_\alpha$ on $H_\alpha$,
$\partial_{H_\alpha}^d \big(\sum_i f(y_i)\big)$ tends along $y \to y^0$ ($y$ injective on
$H_\alpha$) to
$\frac{|H_\alpha|!}{(|H_\alpha| - d)!} \cdot \frac{(-1)^{d-1} f^{(d)}(b_\alpha)}{(d-1)!}$. -/
theorem fact_M_trace_deriv {n M : ℕ} (block : Fin n → Fin M) (α : Fin M) {d : ℕ}
    (hd : 1 ≤ d) (hd_card : d ≤ (blockSet block α).card)
    {V : Set ℂ} (hV : IsOpen V) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    {b : Fin M → ℂ} (hbα : b α ∈ V) {y₀ : Fin n → ℂ}
    (hy₀ : ∀ i ∈ blockSet block α, y₀ i = b α) :
    let η_tr : (Fin n → ℂ) → ℂ := fun y ↦ ∑ i : Fin n, f (y i)
    let val : ℂ := ((blockSet block α).card.factorial : ℂ) /
        (((blockSet block α).card - d).factorial : ℂ) *
      ((-1 : ℂ) ^ (d - 1) * iteratedDeriv d f (b α) / ((d - 1).factorial : ℂ))
    Filter.Tendsto (fun y ↦ blockSymmDiffOpY (blockSet block α) d η_tr y)
      (nhdsWithin y₀ {y | Set.InjOn y (blockSet block α)}) (nhds val) ∧
    (∀ g : (Fin n → ℂ) → ℂ, ContinuousAt g y₀ →
      (∀ᶠ y in nhdsWithin y₀ {y | Set.InjOn y (blockSet block α)},
        g y = blockSymmDiffOpY (blockSet block α) d η_tr y) → g y₀ = val) := by
  classical
  intro η_tr val; obtain ⟨δ, hδ_pos, hδV⟩ := Metric.isOpen_iff.mp hV (b α) hbα
  let ρ : ℝ := δ / 2; have hρ_pos : 0 < ρ := half_pos hδ_pos
  have hcl_sub : Metric.closedBall (b α) ρ ⊆ V :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδV
  have hderiv_diff : DifferentiableOn ℂ (deriv f) (Metric.closedBall (b α) ρ) :=
    (hf.deriv hV).mono hcl_sub
  let B_α : Set (Fin n → ℂ) := {y | ∀ i ∈ blockSet block α, y i ∈ Metric.ball (b α) ρ}
  have hB_open : IsOpen B_α := (show B_α = ⋂ i ∈ blockSet block α,
      {y : Fin n → ℂ | y i ∈ Metric.ball (b α) ρ} by ext y; simp [B_α]) ▸
    isOpen_biInter_finset fun i _ ↦ Metric.isOpen_ball.preimage (continuous_apply i)
  have hy₀_B : y₀ ∈ B_α := fun i hi ↦ by rw [hy₀ i hi]; exact Metric.mem_ball_self hρ_pos
  let K_I : Finset (Fin n) → (Fin n → ℂ) → ℂ := fun I y ↦
    (-1 : ℂ) ^ (d - 1) * (2 * Real.pi * Complex.I : ℂ)⁻¹ *
      ∮ ζ in C(b α, ρ), (∏ j ∈ I, (ζ - y j))⁻¹ * deriv f ζ
  let K : (Fin n → ℂ) → ℂ := fun y ↦
    (d.factorial : ℂ) * ∑ I ∈ (blockSet block α).powersetCard d, K_I I y
  have hK_cont : ContinuousAt K y₀ := by
    refine ContinuousAt.const_mul (tendsto_finsetSum _ fun I hI ↦ ?_) _
    have hI_sub : I ⊆ blockSet block α := (Finset.mem_powersetCard.mp hI).1
    refine ContinuousOn.continuousAt (continuousOn_const.mul (continuousOn_circleIntegral ?_))
      (hB_open.mem_nhds hy₀_B)
    have hsp : ∀ p : B_α × Metric.sphere (b α) |ρ|, (p.2 : ℂ) ∈ Metric.sphere (b α) ρ :=
      fun p ↦ by simpa [abs_of_pos hρ_pos] using p.2.2
    exact (Continuous.inv₀ (continuous_finsetProd _ fun j _ ↦
      (continuous_subtype_val.comp continuous_snd).sub
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)))
      fun p ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun heq ↦ by
        have h1 : dist (p.2 : ℂ) (b α) = ρ := Metric.mem_sphere.mp (hsp p)
        change (p.2 : ℂ) = p.1.1 j at heq; rw [heq] at h1; exact (p.1.2 j (hI_sub hj)).ne h1).mul
      (hderiv_diff.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_snd)
        fun p ↦ Metric.sphere_subset_closedBall (hsp p))
  have hK_eq_op : ∀ y ∈ B_α ∩ {y | Set.InjOn y (blockSet block α)},
      K y = blockSymmDiffOpY (blockSet block α) d η_tr y := by
    rintro y ⟨hyB, hy_inj⟩; dsimp only [K]; rw [blockSymmDiffOpY_def]; congr 1
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hI_sub : I ⊆ blockSet block α := (Finset.mem_powersetCard.mp hI).1
    have hI_card : I.card = d := (Finset.mem_powersetCard.mp hI).2
    have hpd : ∀ i ∈ I, partialDeriv i η_tr y = deriv f (y i) := fun i _ ↦ by
      have hline : (fun t ↦ η_tr (Function.update y i t)) =
          fun t ↦ f t + ∑ j ∈ Finset.univ.erase i, f (y j) := funext fun t ↦ by
        dsimp only [η_tr]
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ f (Function.update y i t j))
          (Finset.mem_univ i), Function.update_self]
        exact congrArg (f t + ·) (Finset.sum_congr rfl fun j hj ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
      rw [partialDeriv_def, hline, deriv_add_const]
    have hsum_sign : (∑ i ∈ I, partialDeriv i η_tr y / ∏ j ∈ I.erase i, (y j - y i)) =
        (-1 : ℂ) ^ (d - 1) * ∑ i ∈ I, deriv f (y i) / ∏ j ∈ I.erase i, (y i - y j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hflip : ∏ j ∈ I.erase i, (y j - y i) =
          (-1 : ℂ) ^ (d - 1) * ∏ j ∈ I.erase i, (y i - y j) := by
        rw [← show (I.erase i).card = d - 1 by rw [Finset.card_erase_of_mem hi, hI_card],
          ← Finset.prod_neg]
        exact Finset.prod_congr rfl fun j _ ↦ by ring
      have hinv := inv_eq_of_mul_eq_one_right (neg_one_pow_mul_self (d - 1))
      rw [hpd i hi, hflip, div_eq_mul_inv, mul_inv, hinv]; ring
    rw [diffOpY_def, hsum_sign, cauchy_integral_trace_subset (Finset.card_pos.mp (by omega))
      hρ_pos hderiv_diff (hy_inj.mono hI_sub) fun i hi ↦ hyB i (hI_sub hi)]
    dsimp only [K_I]; ring
  have hK_val : K y₀ = val := by
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hI_val : ∀ I ∈ (blockSet block α).powersetCard d,
        K_I I y₀ = (-1 : ℂ) ^ (d - 1) * iteratedDeriv d f (b α) / ((d - 1).factorial : ℂ) := by
      intro I hI; have hI_sub := (Finset.mem_powersetCard.mp hI).1
      have hprod_eq : ∀ ζ : ℂ, (∏ j ∈ I, (ζ - y₀ j))⁻¹ * deriv f ζ =
          (1 / (ζ - b α) ^ ((d - 1) + 1)) • deriv f ζ := fun ζ ↦ by
        rw [Finset.prod_congr rfl fun j hj ↦ by rw [hy₀ j (hI_sub hj)], Finset.prod_const,
          (Finset.mem_powersetCard.mp hI).2, Nat.sub_add_cancel hd, smul_eq_mul, one_div]
      have hci := hderiv_diff.circleIntegral_one_div_sub_center_pow_smul hρ_pos (d - 1)
      simp only [← hprod_eq, smul_eq_mul] at hci
      have hdiv : (2 * Real.pi * Complex.I / ((d - 1).factorial : ℂ)) *
          iteratedDeriv (d - 1) (deriv f) (b α) = (2 * Real.pi * Complex.I : ℂ) *
            (iteratedDeriv d f (b α) / ((d - 1).factorial : ℂ)) := by
        rw [← iteratedDeriv_succ', Nat.sub_add_cancel hd]; ring
      dsimp only [K_I]; rw [hci, hdiv]; field_simp [h2piI]
    simp only [K, Finset.sum_congr rfl hI_val, Finset.sum_const, Finset.card_powersetCard,
      nsmul_eq_mul]
    have hnat : (Nat.choose (blockSet block α).card d : ℂ) * (d.factorial : ℂ) *
        (((blockSet block α).card - d).factorial : ℂ) =
        ((blockSet block α).card.factorial : ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hd_card
    rw [← mul_assoc, show (d.factorial : ℂ) * (Nat.choose (blockSet block α).card d : ℂ) =
      ((blockSet block α).card.factorial : ℂ) / (((blockSet block α).card - d).factorial : ℂ) from
        (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))).mpr
          (by linear_combination hnat)]
  have htend : Filter.Tendsto (fun y ↦ blockSymmDiffOpY (blockSet block α) d η_tr y)
      (nhdsWithin y₀ {y | Set.InjOn y (blockSet block α)}) (nhds val) :=
    ((hK_val ▸ hK_cont.tendsto).mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem (inter_mem_nhdsWithin _ (hB_open.mem_nhds hy₀_B))
        fun y hy ↦ hK_eq_op y ⟨hy.2, hy.1⟩)
  refine ⟨htend, fun g hg hev ↦ ?_⟩
  have : Filter.NeBot (nhdsWithin y₀ {y | Set.InjOn y (blockSet block α)}) :=
    mem_closure_iff_nhdsWithin_neBot.mp ((dense_injOn_blockSet block α).closure_eq ▸ Set.mem_univ _)
  exact tendsto_nhds_unique ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' hev) htend

/-- Counterexample to the unscaled trace derivative formula: for $n = 2$, $M = 1$,
$H_0 = \mathbb{N}_2$, $y^0 = (0, 0)$, $f(t) = t$, and $d = 1$,
$\partial_{H_0}^1 \big(\sum_{i=1}^2 f(y_i)\big)(y^0) = 2 \neq 1 = (-1)^{1-1} f'(0) / (1-1)!$. -/
theorem fact_M_trace_counterexample :
    let block : Fin 2 → Fin 1 := fun _ ↦ 0; let y₀ : Fin 2 → ℂ := ![0, 0]; let f : ℂ → ℂ := id
    blockSet block 0 = Finset.univ ∧
      blockSymmDiffOpY (blockSet block 0) 1 (fun y ↦ ∑ i : Fin 2, f (y i)) y₀ = 2 ∧
      (-1 : ℂ) ^ (1 - 1) * iteratedDeriv 1 f (y₀ 0) / ((1 - 1).factorial : ℂ) = 1 ∧
      blockSymmDiffOpY (blockSet block 0) 1 (fun y ↦ ∑ i : Fin 2, f (y i)) y₀ ≠
        (-1 : ℂ) ^ (1 - 1) * iteratedDeriv 1 f (y₀ 0) / ((1 - 1).factorial : ℂ) := by
  intro block y₀ f
  have hblk : blockSet block 0 = Finset.univ := by ext i; simp [blockSet, block]
  have hpd : ∀ i : Fin 2, partialDeriv i (fun y : Fin 2 → ℂ ↦ f (y 0) + f (y 1)) y₀ = 1 :=
    fun i ↦ by fin_cases i <;> simp [partialDeriv_def, f, Function.update]
  have hop : blockSymmDiffOpY (blockSet block 0) 1
      (fun y : Fin 2 → ℂ ↦ ∑ i : Fin 2, f (y i)) y₀ = 2 := by
    rw [hblk, blockSymmDiffOpY_def, Nat.factorial_one, Nat.cast_one, one_mul,
      Finset.powersetCard_one, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, diffOpY_def, Finset.sum_singleton,
      Finset.erase_singleton, Finset.prod_empty, div_one, Fin.sum_univ_two]
    rw [hpd 0, hpd 1]; norm_num
  exact ⟨hblk, hop, by simp [f], by rw [hop]; simp [f]⟩

end BlockPartitionAndFactM

section FactN

/-- Scaling factor $(-1)^{r-1}(r-1)!$ used in the scaled block dual coordinates. -/
noncomputable def dualCoordScale (r : ℕ) : ℂ := (-1 : ℂ) ^ (r - 1) * ((r - 1).factorial : ℂ)
theorem dualCoordScale_def (r : ℕ) :
    dualCoordScale r = (-1 : ℂ) ^ (r - 1) * ((r - 1).factorial : ℂ) := rfl
theorem dualCoordScale_ne_zero (r : ℕ) : dualCoordScale r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- The scaled block dual coordinate map packing
`((-1)^{r-1}(r-1)! \, u_r^{(|H_\alpha|)}(y_{H_\alpha}))_{\alpha, r}` via `blockCoordEquiv`. -/
noncomputable def blockScaledDualMap {n M : ℕ} (block : Fin n → Fin M) (y : Fin n → ℂ) :
    Fin n → ℂ := fun i ↦
  let p := (blockCoordEquiv block).symm i; dualCoordScale (p.2.1 + 1) * blockDualMap block y i
theorem blockScaledDualMap_def {n M : ℕ} (block : Fin n → Fin M) (y : Fin n → ℂ) :
    blockScaledDualMap block y = fun i ↦ let p := (blockCoordEquiv block).symm i
      dualCoordScale (p.2.1 + 1) * blockDualMap block y i := rfl
theorem blockScaledDualMap_apply_coord {n M : ℕ} (block : Fin n → Fin M) (y : Fin n → ℂ)
    (α : Fin M) (k : Fin (blockSet block α).card) :
    blockScaledDualMap block y (blockCoordEquiv block ⟨α, k⟩) =
      dualCoordScale (k.1 + 1) * MvPolynomial.eval (fun j ↦ y (blockElemEquiv block α j).1)
        (dualSymmY (blockSet block α).card (k.1 + 1) ℂ) := by
  rw [blockScaledDualMap_def]; dsimp only; rw [Equiv.symm_apply_apply, blockDualMap_apply_coord]

private noncomputable def blockScaleCLE {n M : ℕ} (block : Fin n → Fin M) :
    (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) where
  toFun w i := dualCoordScale ((blockCoordEquiv block).symm i).2.1.succ * w i
  invFun w i := (dualCoordScale ((blockCoordEquiv block).symm i).2.1.succ)⁻¹ * w i
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv w := funext fun i ↦ by simp [dualCoordScale_ne_zero]
  right_inv w := funext fun i ↦ by simp [dualCoordScale_ne_zero]
  continuous_toFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

private lemma blockScaleCLE_apply {n M : ℕ} (block : Fin n → Fin M) (w : Fin n → ℂ) (i : Fin n) :
    blockScaleCLE block w i = dualCoordScale ((blockCoordEquiv block).symm i).2.1.succ * w i := rfl
private lemma blockScaledDualMap_eq_comp {n M : ℕ} (block : Fin n → Fin M) (y : Fin n → ℂ) :
    blockScaledDualMap block y = blockScaleCLE block (blockDualMap block y) := rfl
theorem continuous_blockScaledDualMap {n M : ℕ} (block : Fin n → Fin M) :
    Continuous (blockScaledDualMap block) :=
  (blockScaleCLE block).continuous.comp (continuous_blockDualMap block)
theorem isOpenMap_blockScaledDualMap {n M : ℕ} (block : Fin n → Fin M) :
    IsOpenMap (blockScaledDualMap block) :=
  (blockScaleCLE block).isOpenMap.comp (isOpenMap_blockDualMap block)

private lemma partialDeriv_comp_scaleCLE {n M : ℕ} (block : Fin n → Fin M) (α : Fin M) {r : ℕ}
    (hr1 : 1 ≤ r) (hr_card : r ≤ (blockSet block α).card) {ψ_tilde : (Fin n → ℂ) → ℂ}
    {w : Fin n → ℂ} (hψ : DifferentiableAt ℂ ψ_tilde (blockScaleCLE block w)) :
    let idx := blockCoordEquiv block ⟨α, ⟨r - 1, by omega⟩⟩
    partialDeriv idx (fun z ↦ ψ_tilde (blockScaleCLE block z)) w =
      dualCoordScale r * partialDeriv idx ψ_tilde (blockScaleCLE block w) := by
  intro idx
  have hu : ∀ j : Fin n, DifferentiableAt ℂ (fun z ↦ blockScaleCLE block z j) w := fun j ↦
    (differentiableAt_const _).mul (differentiableAt_apply j w)
  rw [partialDeriv_comp_fn idx hu hψ]
  have hpd : ∀ j : Fin n, partialDeriv idx (fun z ↦ blockScaleCLE block z j) w =
      if j = idx then dualCoordScale r else 0 := fun j ↦ by
    by_cases hj : j = idx
    · rw [hj, partialDeriv_def, show (fun t ↦ blockScaleCLE block (Function.update w idx t) idx) =
          fun t ↦ dualCoordScale r * t from funext fun t ↦ by
        rw [blockScaleCLE_apply, Function.update_self]; dsimp only [idx]
        rw [Equiv.symm_apply_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hr1]]; simp
    · rw [partialDeriv_def, show (fun t ↦ blockScaleCLE block (Function.update w idx t) j) =
          fun _ ↦ blockScaleCLE block w j from funext fun t ↦ by
        rw [blockScaleCLE_apply, Function.update_of_ne hj]; rfl]; simp [hj]
  simp [hpd, mul_comm]

/-- Repaired block Jacobian entry formula: any holomorphic block-invariant map
$\varphi : U \to \mathbb{C}^n$ descends to an analytic map $\tilde\psi$ near
`blockScaledDualMap block y₀`. Moreover, for any $\tilde\psi$ analytic at
`blockScaledDualMap block y₀` representing $\varphi$, $\partial_{\tilde u_{\alpha, r}}
\tilde\psi_j(\tilde u(y^0)) = ((-1)^{r-1}(r-1)!)^{-1} \, \partial_{H_\alpha}^r \varphi_j(y^0)$. -/
theorem fact_N_jacobian_entry {n M : ℕ} (block : Fin n → Fin M)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {y₀ : Fin n → ℂ} (hy₀ : y₀ ∈ U)
    {φ : (Fin n → ℂ) → (Fin n → ℂ)}
    (hφ_diff : ∀ j : Fin n, DifferentiableOn ℂ (fun y ↦ φ y j) U)
    (hφ_inv : ∀ j : Fin n, IsBlockPermInvariantOn block U (fun y ↦ φ y j)) :
    (∃ W_tilde : Set (Fin n → ℂ), IsOpen W_tilde ∧ blockScaledDualMap block y₀ ∈ W_tilde ∧
      ∃ ψ_tilde : Fin n → (Fin n → ℂ) → ℂ,
        (∀ j : Fin n, AnalyticOnNhd ℂ (ψ_tilde j) W_tilde) ∧
        (∀ y ∈ U, ∀ j : Fin n, φ y j = ψ_tilde j (blockScaledDualMap block y))) ∧
    (∀ (ψ_tilde : Fin n → (Fin n → ℂ) → ℂ),
      (∀ j : Fin n, AnalyticAt ℂ (ψ_tilde j) (blockScaledDualMap block y₀)) →
      (∀ j : Fin n, (fun y ↦ φ y j) =ᶠ[nhds y₀] fun y ↦ ψ_tilde j (blockScaledDualMap block y)) →
      ∀ (j : Fin n) (α : Fin M) (r : ℕ), (hr1 : 1 ≤ r) → (hr : r ≤ (blockSet block α).card) →
        let idx := blockCoordEquiv block ⟨α, ⟨r - 1, by omega⟩⟩
        Filter.Tendsto
          (fun y ↦ (dualCoordScale r)⁻¹ *
            blockSymmDiffOpY (blockSet block α) r (fun z ↦ φ z j) y)
          (nhdsWithin y₀ {y | Set.InjOn y (blockSet block α)})
          (nhds (partialDeriv idx (ψ_tilde j) (blockScaledDualMap block y₀))) ∧
        (∀ g : (Fin n → ℂ) → ℂ, ContinuousAt g y₀ →
          (∀ᶠ y in nhdsWithin y₀ {y | Set.InjOn y (blockSet block α)},
            g y = blockSymmDiffOpY (blockSet block α) r (fun z ↦ φ z j) y) →
          partialDeriv idx (ψ_tilde j) (blockScaledDualMap block y₀) =
            (dualCoordScale r)⁻¹ * g y₀)) := by
  classical
  constructor
  · choose ψ hψ_an hψ_eq using fun j ↦
      (blockDualMap_holomorphic_descent block hU (hφ_diff j) (hφ_inv j)).2
    refine ⟨blockScaledDualMap block '' U, isOpenMap_blockScaledDualMap block U hU,
      ⟨y₀, hy₀, rfl⟩, fun j w ↦ ψ j ((blockScaleCLE block).symm w), ?_, fun y hyU j ↦ by
        simp [blockScaledDualMap_eq_comp, hψ_eq j y hyU]⟩
    rintro j w ⟨y, hyU, rfl⟩; exact (hψ_an j (blockDualMap block y) ⟨y, hyU, rfl⟩).comp_of_eq
      ((blockScaleCLE block).symm.analyticAt _) ((blockScaleCLE block).symm_apply_apply _)
  · intro ψ_tilde hψ_an hφ_eq j α r hr1 hr_card idx
    have hψ₀_an : AnalyticAt ℂ (fun w ↦ ψ_tilde j (blockScaleCLE block w))
        (blockDualMap block y₀) := (hψ_an j).comp_of_eq ((blockScaleCLE block).analyticAt _)
      (blockScaledDualMap_eq_comp block y₀).symm
    have hS_ev : ∀ᶠ y in nhdsWithin y₀ {y | Set.InjOn y (blockSet block α)},
        (dualCoordScale r)⁻¹ * blockSymmDiffOpY (blockSet block α) r (fun z ↦ φ z j) y =
          partialDeriv idx (ψ_tilde j) (blockScaledDualMap block y) := by
      have hnh := (((continuous_blockDualMap block).continuousAt.tendsto).eventually
        hψ₀_an.eventually_analyticAt |>.mono fun _ hy ↦ hy.differentiableAt).and
        (((((continuous_blockScaledDualMap block).continuousAt.tendsto).eventually
          (hψ_an j).eventually_analyticAt |>.mono fun _ hy ↦ hy.differentiableAt)).and
          (eventually_eventually_nhds.mpr (hφ_eq j)))
      filter_upwards [nhdsWithin_le_nhds hnh, self_mem_nhdsWithin] with y ⟨h1, h2, h3⟩ hy_inj
      rw [blockSymmDiffOpY_comp_blockDualMap block α hr1 hr_card hy_inj h1 h3]
      change (dualCoordScale r)⁻¹ *
          partialDeriv idx (fun z ↦ ψ_tilde j (blockScaleCLE block z)) (blockDualMap block y) =
        partialDeriv idx (ψ_tilde j) (blockScaledDualMap block y)
      rw [partialDeriv_comp_scaleCLE block α hr1 hr_card
          ((blockScaledDualMap_eq_comp block y).symm ▸ h2), ← mul_assoc,
        inv_mul_cancel₀ (dualCoordScale_ne_zero r), one_mul, blockScaledDualMap_eq_comp]
    have hpd_cont : ContinuousAt
        (fun y ↦ partialDeriv idx (ψ_tilde j) (blockScaledDualMap block y)) y₀ := by
      have hev : (fun z ↦ fderiv ℂ (ψ_tilde j) z (Pi.single idx 1)) =ᶠ[nhds _]
          partialDeriv idx (ψ_tilde j) := ((hψ_an j).eventually_analyticAt).mono fun z hz ↦
        (partialDeriv_eq_fderiv idx hz.differentiableAt).symm
      exact ((((hψ_an j).fderiv).continuousAt.clm_apply
        (continuousAt_const (y := Pi.single idx (1 : ℂ)))).congr hev).comp
        (continuous_blockScaledDualMap block).continuousAt
    have htend : Filter.Tendsto
        (fun y ↦ (dualCoordScale r)⁻¹ * blockSymmDiffOpY (blockSet block α) r (fun z ↦ φ z j) y)
        (nhdsWithin y₀ {y | Set.InjOn y (blockSet block α)})
        (nhds (partialDeriv idx (ψ_tilde j) (blockScaledDualMap block y₀))) :=
      (hpd_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' (hS_ev.mono fun _ h ↦ h.symm)
    refine ⟨htend, fun g hg hev_g ↦ ?_⟩
    have : Filter.NeBot (nhdsWithin y₀ {y | Set.InjOn y (blockSet block α)}) :=
      mem_closure_iff_nhdsWithin_neBot.mp
        ((dense_injOn_blockSet block α).closure_eq ▸ Set.mem_univ _)
    exact tendsto_nhds_unique htend (((continuousAt_const.mul hg).tendsto.mono_left
      nhdsWithin_le_nhds).congr' (hev_g.mono fun y hy ↦ by simp [hy]))

/-- Repaired trace Jacobian entry formula: for the trace function
$\varphi_j(y) = \sum_{i=1}^n f_j(y_i)$ ($f_j$ holomorphic on $V \ni b_\beta$), $\varphi$ descends
to an analytic $\tilde\psi$ near `blockScaledDualMap block y₀` whose $(j, (\alpha, r))$-Jacobian
entry equals $\frac{|H_\alpha|!}{(|H_\alpha| - r)! \, ((r-1)!)^2} f_j^{(r)}(b_\alpha)$. -/
theorem fact_N_trace_jacobian_entry {n M : ℕ} (block : Fin n → Fin M)
    {V : Set ℂ} (hV : IsOpen V) {f : Fin n → ℂ → ℂ} (hf : ∀ j : Fin n, DifferentiableOn ℂ (f j) V)
    {b : Fin M → ℂ} (hb : ∀ β : Fin M, b β ∈ V) {y₀ : Fin n → ℂ}
    (hy₀ : ∀ i : Fin n, y₀ i = b (block i)) :
    let φ : (Fin n → ℂ) → (Fin n → ℂ) := fun y j ↦ ∑ i : Fin n, f j (y i)
    let U : Set (Fin n → ℂ) := Set.univ.pi fun _ ↦ V
    (∃ W_tilde : Set (Fin n → ℂ), IsOpen W_tilde ∧ blockScaledDualMap block y₀ ∈ W_tilde ∧
      ∃ ψ_tilde : Fin n → (Fin n → ℂ) → ℂ,
        (∀ j : Fin n, AnalyticOnNhd ℂ (ψ_tilde j) W_tilde) ∧
        (∀ y ∈ U, ∀ j : Fin n, φ y j = ψ_tilde j (blockScaledDualMap block y))) ∧
    (∀ (ψ_tilde : Fin n → (Fin n → ℂ) → ℂ),
      (∀ j : Fin n, AnalyticAt ℂ (ψ_tilde j) (blockScaledDualMap block y₀)) →
      (∀ j : Fin n, (fun y ↦ φ y j) =ᶠ[nhds y₀] fun y ↦ ψ_tilde j (blockScaledDualMap block y)) →
      ∀ (j : Fin n) (α : Fin M) (r : ℕ), (hr1 : 1 ≤ r) → (hr : r ≤ (blockSet block α).card) →
        partialDeriv (blockCoordEquiv block ⟨α, ⟨r - 1, by omega⟩⟩) (ψ_tilde j)
            (blockScaledDualMap block y₀) =
          ((blockSet block α).card.factorial : ℂ) /
            (((blockSet block α).card - r).factorial * (((r - 1).factorial : ℂ) ^ 2)) *
            iteratedDeriv r (f j) (b α)) := by
  intro φ U; have hφ_diff : ∀ j : Fin n, DifferentiableOn ℂ (fun y ↦ φ y j) U := fun j y hy ↦
    (DifferentiableAt.fun_sum fun i _ ↦ ((hf j).differentiableAt
      (hV.mem_nhds (hy i (Set.mem_univ i)))).comp y
      (differentiableAt_apply i y)).differentiableWithinAt
  have hφ_inv : ∀ j : Fin n, IsBlockPermInvariantOn block U (fun y ↦ φ y j) :=
    fun j σ _ y _ _ ↦ Equiv.sum_comp σ⁻¹ fun i ↦ f j (y i)
  have hy₀_mem : y₀ ∈ U := fun i _ ↦ by rw [hy₀ i]; exact hb (block i)
  have hN := fact_N_jacobian_entry block (isOpen_set_pi Set.finite_univ fun _ _ ↦ hV)
    hy₀_mem hφ_diff hφ_inv
  refine ⟨hN.1, fun ψ_tilde hψ_an hφ_eq j α r hr1 hr_card ↦ ?_⟩
  have htend1 := (hN.2 ψ_tilde hψ_an hφ_eq j α r hr1 hr_card).1
  have htend2 := Filter.Tendsto.const_mul (dualCoordScale r)⁻¹
    (fact_M_trace_deriv (y₀ := y₀) block α hr1 hr_card hV (hf j) (hb α)
      (fun i hi ↦ by rw [hy₀ i, (mem_blockSet_iff block α i).mp hi])).1
  have : Filter.NeBot (nhdsWithin y₀ {y | Set.InjOn y (blockSet block α)}) :=
    mem_closure_iff_nhdsWithin_neBot.mp ((dense_injOn_blockSet block α).closure_eq ▸ Set.mem_univ _)
  rw [tendsto_nhds_unique htend1 htend2, dualCoordScale_def]
  have hfac : ((r - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm1 : (-1 : ℂ) ^ (r - 1) ≠ 0 := pow_ne_zero _ (by norm_num); field_simp [hfac, hm1]

private lemma blockSet_const_zero (n : ℕ) :
    blockSet (fun _ : Fin n ↦ (0 : Fin 1)) 0 = Finset.univ := by ext i; simp [blockSet]

private lemma blockElemEquiv_const_zero {n k : ℕ}
    (hk : k < (blockSet (fun _ : Fin n ↦ (0 : Fin 1)) 0).card) :
    (blockElemEquiv (fun _ : Fin n ↦ (0 : Fin 1)) 0 ⟨k, hk⟩).1 =
      ⟨k, by rw [blockSet_const_zero, Finset.card_univ, Fintype.card_fin] at hk; exact hk⟩ := by
  let b₀ : Fin n → Fin 1 := fun _ ↦ 0
  have hc : (blockSet b₀ 0).card = n := by rw [blockSet_const_zero]; simp
  let j : Fin n := ⟨k, hc ▸ hk⟩
  let f : Fin n → Fin n := fun r ↦ (blockElemEquiv b₀ 0 (Fin.cast hc.symm r)).1
  let g : Fin n → Fin n := fun i ↦ Fin.cast hc
    ((blockElemEquiv b₀ 0).symm ⟨i, by rw [blockSet_const_zero]; exact Finset.mem_univ i⟩)
  have hf : StrictMono f := fun _ _ h ↦ Subtype.coe_lt_coe.mpr
    ((Finset.orderIsoOfFin (blockSet b₀ 0) rfl).strictMono (Fin.mk_lt_mk.mpr h))
  have hg : StrictMono g := fun _ _ h ↦ Fin.mk_lt_mk.mpr
    ((Finset.orderIsoOfFin (blockSet b₀ 0) rfl).symm.strictMono (Subtype.mk_lt_mk.mpr h))
  have hle : f j ≤ g (f j) := hg.id_le (f j)
  rw [show g (f j) = j by simp [f, g]] at hle; exact le_antisymm hle (hf.id_le j)

private lemma eval_dualSymmY_const_zero {n : ℕ} (k : ℕ) (y : Fin n → ℂ) :
    MvPolynomial.eval (fun j ↦ y (blockElemEquiv (fun _ : Fin n ↦ (0 : Fin 1)) 0 j).1)
      (dualSymmY (blockSet (fun _ : Fin n ↦ (0 : Fin 1)) 0).card k ℂ) =
      MvPolynomial.eval y (dualSymmY n k ℂ) := by
  have hc : (blockSet (fun _ : Fin n ↦ (0 : Fin 1)) 0).card = n := by rw [blockSet_const_zero]; simp
  have : ∀ (m : ℕ) (h : m = n) (f : Fin m → ℂ) (g : Fin n → ℂ), (∀ j, f j = g (Fin.cast h j)) →
      MvPolynomial.eval f (dualSymmY m k ℂ) = MvPolynomial.eval g (dualSymmY n k ℂ) := by
    rintro m rfl f g hfg; exact congrArg (fun u ↦ MvPolynomial.eval u _) (funext hfg)
  exact this _ hc _ y fun j ↦ congrArg y (blockElemEquiv_const_zero j.isLt)

/-- Counterexample to the uninverted block Jacobian coefficient: for $n = 3$, $M = 1$,
$y^0 = 0$, $r = 3$, and $\varphi_1 = u_3$, writing $\varphi_1(y) = \tilde\psi(\tilde u(y))$ gives
$\tilde\psi(w) = \frac{1}{2} w_3$ with $\partial_{w_3} \tilde\psi(\tilde u(0)) = \frac{1}{2}$,
whereas $(-1)^{3-1}(3-1)! \, \partial_{H_0}^3 u_3 = 2 \cdot 1 = 2 \neq \frac{1}{2}$. -/
theorem fact_N_jacobian_counterexample :
    let block : Fin 3 → Fin 1 := fun _ ↦ 0; let y₀ : Fin 3 → ℂ := 0
    let φ₁ : (Fin 3 → ℂ) → ℂ := fun y ↦ MvPolynomial.eval y (dualSymmY 3 3 ℂ)
    let ψ_tilde : (Fin 3 → ℂ) → ℂ := fun w ↦ (2 : ℂ)⁻¹ * w 2
    have hcard : 3 ≤ (blockSet block 0).card := by
      dsimp only [block]; rw [blockSet_const_zero]; simp
    let idx := blockCoordEquiv block ⟨0, ⟨3 - 1, by omega⟩⟩
    (∀ y : Fin 3 → ℂ, φ₁ y = ψ_tilde (blockScaledDualMap block y)) ∧
      partialDeriv idx ψ_tilde (blockScaledDualMap block y₀) = (2 : ℂ)⁻¹ ∧
      (∀ y : Fin 3 → ℂ, Function.Injective y → blockSymmDiffOpY (blockSet block 0) 3 φ₁ y = 1) ∧
      dualCoordScale 3 * 1 = (2 : ℂ) ∧
      partialDeriv idx ψ_tilde (blockScaledDualMap block y₀) ≠ dualCoordScale 3 * 1 := by
  intro block y₀ φ₁ ψ_tilde hcard idx
  have hblk : blockSet block 0 = Finset.univ := blockSet_const_zero 3
  have hidx : idx = (2 : Fin 3) := blockElemEquiv_const_zero _
  have hrep : ∀ y : Fin 3 → ℂ, φ₁ y = ψ_tilde (blockScaledDualMap block y) := fun y ↦ by
    have hk : (2 : ℕ) < (blockSet block 0).card := by rw [hblk]; simp
    have hval := blockScaledDualMap_apply_coord block y 0 ⟨2, hk⟩
    dsimp only [ψ_tilde, φ₁, block] at hval ⊢
    rw [blockCoordEquiv_apply, blockElemEquiv_const_zero hk] at hval
    change blockScaledDualMap (fun _ ↦ 0) y 2 = _ at hval
    rw [hval, eval_dualSymmY_const_zero (n := 3) 3 y,
      show dualCoordScale 3 = (2 : ℂ) by simp [dualCoordScale],
      ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
  have hpd : partialDeriv idx ψ_tilde (blockScaledDualMap block y₀) = (2 : ℂ)⁻¹ := by
    rw [hidx, partialDeriv_def, show (fun t : ℂ ↦ ψ_tilde (Function.update
        (blockScaledDualMap block y₀) 2 t)) = fun t ↦ (2 : ℂ)⁻¹ * t from by ext t; simp [ψ_tilde]]
    simp
  have hop : ∀ y : Fin 3 → ℂ, Function.Injective y →
      blockSymmDiffOpY (blockSet block 0) 3 φ₁ y = 1 := fun y hy ↦ by
    rw [hblk, blockSymmDiffOpY_univ]
    simpa [φ₁] using fact_I_symmDiffOpY_dualSymmY (n := 3) (k := 3) (d := 3) (by omega) le_rfl
      (by omega) hy
  exact ⟨hrep, hpd, hop, by simp [dualCoordScale], by rw [hpd]; simp [dualCoordScale]; norm_num⟩

/-- Counterexample to the unscaled trace Jacobian entry: for $n = 2$, $M = 1$,
$y^0 = 0$, $r = 1$, and $f_1(t) = t$, the trace coordinate $\varphi_1(y) = y_0 + y_1$ expresses via
$\tilde u_1 = \frac{1}{2}(y_0 + y_1)$ as $\tilde\psi(w) = 2 w_1$, so its Jacobian entry is
$2 \neq 1 = f_1'(0)$. -/
theorem fact_N_trace_counterexample :
    let block : Fin 2 → Fin 1 := fun _ ↦ 0; let y₀ : Fin 2 → ℂ := 0; let f₁ : ℂ → ℂ := id
    let φ₁ : (Fin 2 → ℂ) → ℂ := fun y ↦ ∑ i : Fin 2, f₁ (y i)
    let ψ_tilde : (Fin 2 → ℂ) → ℂ := fun w ↦ 2 * w 0
    have hcard : 1 ≤ (blockSet block 0).card := by
      dsimp only [block]; rw [blockSet_const_zero]; simp
    let idx := blockCoordEquiv block ⟨0, ⟨1 - 1, by omega⟩⟩
    (∀ y : Fin 2 → ℂ, φ₁ y = ψ_tilde (blockScaledDualMap block y)) ∧
      partialDeriv idx ψ_tilde (blockScaledDualMap block y₀) = 2 ∧
      iteratedDeriv 1 f₁ (y₀ 0) = 1 ∧
      partialDeriv idx ψ_tilde (blockScaledDualMap block y₀) ≠ iteratedDeriv 1 f₁ (y₀ 0) := by
  intro block y₀ f₁ φ₁ ψ_tilde hcard idx
  have hblk : blockSet block 0 = Finset.univ := blockSet_const_zero 2
  have hidx : idx = (0 : Fin 2) := blockElemEquiv_const_zero _
  have hrep : ∀ y : Fin 2 → ℂ, φ₁ y = ψ_tilde (blockScaledDualMap block y) := fun y ↦ by
    have hk : (0 : ℕ) < (blockSet block 0).card := by rw [hblk]; simp
    have hval := blockScaledDualMap_apply_coord block y 0 ⟨0, hk⟩
    dsimp only [ψ_tilde, φ₁, f₁, block] at hval ⊢
    rw [blockCoordEquiv_apply, blockElemEquiv_const_zero hk] at hval
    change blockScaledDualMap (fun _ ↦ 0) y 0 = _ at hval
    have hu1 : MvPolynomial.eval y (dualSymmY 2 1 ℂ) = (2 : ℂ)⁻¹ * (y 0 + y 1) := by
      rw [dualSymmY_one ℂ (by norm_num), MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C, map_sum]; simp [Fin.sum_univ_two]
    rw [hval, eval_dualSymmY_const_zero (n := 2) 1 y, hu1,
      show dualCoordScale 1 = 1 by simp [dualCoordScale], one_mul, Fin.sum_univ_two]
    simp only [id_eq]; ring
  have hpd : partialDeriv idx ψ_tilde (blockScaledDualMap block y₀) = 2 := by
    rw [hidx, partialDeriv_def, show (fun t : ℂ ↦ ψ_tilde (Function.update
        (blockScaledDualMap block y₀) 0 t)) = fun t ↦ 2 * t from by ext t; simp [ψ_tilde]]; simp
  exact ⟨hrep, hpd, by simp [f₁], by rw [hpd]; simp [f₁]⟩

end FactN

end Papers.arxiv_2608_18139

end
