module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Silano, Martin Saska, "Tilt as a
   Certified Resource: Preserving Motor Wrench-Rate Authority on Articulated Multirotors",
   arXiv:2609.21580 (v1), https://arxiv.org/abs/2609.21580v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDet
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2609_21580.ArticulationResource

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Readiness Conservatism, Saturation Divergence, and Admissible Tilt Set

Formalization of Sections IV-C and IV-D ("Why the certificate excludes servo authority" and "The
admissible tilt set") of Silano and Saska (`arXiv:2609.21580v1`) in Lean 4 under standard Lean
axioms.

We establish Loewner conservatism $D(v,\alpha) \preceq D_{\mathrm{art}}(v,\alpha)$, monotonicity
$L(v,\alpha) \le L_{\mathrm{art}}(v,\alpha)$, and certified-set inclusion
$\{h \ge 0\} \subseteq \{L_{\mathrm{art}} \ge \ell_{\min}\}$; prove terminal-speed saturation
divergence $L(v,\alpha) \to -\infty$ as $v \to v^{\mathrm{sat}}$ contrasted with the finite
servo-augmented limit $L_{\mathrm{art}}(v^{\mathrm{sat}},\alpha)$ under full tilt-Jacobian rank
(avoiding ghost capacity); prove global optimality of $v^\star$ over the sub-saturation speed
envelope; and prove singularity exclusion $\mathrm{rank}\,A(\alpha) = m$ together with nonempty
interior in $v$ of the certified set over the admissible tilt set $\mathcal{A}(\ell_{\min})$.

## Main declarations

- `Papers.arxiv_2609_21580.ArticulatedMultirotor.coMetricArt_eq_coMetric_add_jacAlpha`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.coMetric_le_coMetricArt`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.readinessLevel_le_readinessLevelArt`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.certifiedSet_subset_certifiedSetArt`: Loewner
  conservatism $D \preceq D_{\mathrm{art}}$, readiness monotonicity $L \le L_{\mathrm{art}}$, and
  certified-set inclusion.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.coMetric_vSatVec`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.tendsto_readinessLevel_vSatVec_atBot`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.tendsto_readinessLevel_interior_vSatVec_atBot`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.coMetricArt_posDef_of_rank_jacAlpha`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.tendsto_readinessLevelArt_vSatVec`: saturation
  collapse $L \to -\infty$ vs. finite servo-augmented readiness $L_{\mathrm{art}}$ as
  $v \to v^{\mathrm{sat}}$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.speedEnvelope`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.coMetric_le_coMetric_vStarVec`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.isRegularConstrainedMax_vStarVec`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.readinessLevelEReal`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.maxReadiness`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.maxReadiness_eq_vStarVec`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.admissibleTiltSet`,
  `Papers.arxiv_2609_21580.ArticulatedMultirotor.singularity_exclusion`: envelope optimality of
  $v^\star$, admissible tilt set $\mathcal{A}(\ell_{\min})$, exclusion of rank-deficient tilt
  configurations, and nonempty certified interior in $v$.
- `Papers.arxiv_2609_21580.ArticulatedMultirotor.exists_articulated_escape_witness`: non-vacuity
  witness on an articulated two-rotor vehicle satisfying all hypotheses simultaneously.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.21580v1`):

- `\label{prop:optionA}`: Loewner conservatism $D \preceq D_{\mathrm{art}}$, certified-set
  inclusion, and saturation divergence $L \to -\infty$ vs. finite $L_{\mathrm{art}}$.
- `\label{prop:tiltbox}`: admissible tilt set $\mathcal{A}(\ell_{\min})$, singularity exclusion
  $\mathrm{rank}\,A(\alpha) = m$, and nonempty certified interior in $v$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21580

open scoped Matrix MatrixOrder Topology

namespace ArticulatedMultirotor

variable {m n : ℕ}

section ConservatismAndSaturation

/-- Factorization $D_{\mathrm{art}}(v,\alpha) = D(v,\alpha) + \bar{u}^2 J_\alpha J_\alpha^{\!\top}$.
-/
theorem coMetricArt_eq_coMetric_add_jacAlpha (V : ArticulatedMultirotor m n)
    (v α : Fin n → ℝ) :
    V.coMetricArt v α =
      V.coMetric v α + (V.uBar ^ 2) • (V.jacAlpha v α * (V.jacAlpha v α)ᵀ) := by
  rw [V.coMetricArt_def, V.jacAlpha_def, Matrix.transpose_mul, Matrix.diagonal_transpose]
  congr 1
  have hdiag :
      Matrix.diagonal (fun i ↦ V.artWeight (v i)) =
        (V.uBar ^ 2) • (Matrix.diagonal (phiVec v) * Matrix.diagonal (phiVec v)) := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    ext i
    rw [V.artWeight_def, Pi.smul_apply, smul_eq_mul, phiVec_apply, sq]
    ring
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]

/-- Loewner conservatism $D(v,\alpha) \preceq D_{\mathrm{art}}(v,\alpha)$. -/
theorem coMetric_le_coMetricArt (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.coMetric v α ≤ V.coMetricArt v α :=
  Matrix.le_iff.mpr (V.coMetricArt_sub_coMetric_posSemidef v α)

/-- Determinant monotonicity $\det D(v,\alpha) \le \det D_{\mathrm{art}}(v,\alpha)$. -/
theorem det_coMetric_le_det_coMetricArt (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    (V.coMetric v α).det ≤ (V.coMetricArt v α).det :=
  (V.coMetric_posSemidef v α).det_le_det (V.coMetric_le_coMetricArt v α)

/-- Pointwise readiness conservatism $L(v,\alpha) \le L_{\mathrm{art}}(v,\alpha)$ whenever
$D(v,\alpha) \succ 0$. -/
theorem readinessLevel_le_readinessLevelArt {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) :
    V.readinessLevel v α ≤ V.readinessLevelArt v α := by
  rw [V.readinessLevel_def, V.readinessLevelArt_def]
  exact Real.log_le_log hD.det_pos (V.det_coMetric_le_det_coMetricArt v α)

/-- Unconditional extended-real readiness conservatism
$L(v,\alpha) \le L_{\mathrm{art}}(v,\alpha)$ in `WithBot ℝ`. -/
theorem readinessLevelWithBot_le_readinessLevelArtWithBot (V : ArticulatedMultirotor m n)
    (v α : Fin n → ℝ) :
    V.readinessLevelWithBot v α ≤ V.readinessLevelArtWithBot v α := by
  by_cases hD : (V.coMetric v α).PosDef
  · rw [V.readinessLevelWithBot_of_posDef hD,
      V.readinessLevelArtWithBot_of_posDef (V.coMetricArt_posDef_of_posDef hD)]
    exact WithBot.coe_le_coe.mpr (V.readinessLevel_le_readinessLevelArt hD)
  · rw [V.readinessLevelWithBot_of_not_posDef hD]
    exact bot_le

/-- Motor-only certified state set
$\{(v,\alpha) : D(v,\alpha) \succ 0,\; h(v,\alpha) \ge 0\}$. -/
def certifiedSet (V : ArticulatedMultirotor m n) (lmin : ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {x | (V.coMetric x.1 x.2).PosDef ∧ 0 ≤ V.barrier lmin x.1 x.2}

/-- Defining equation for `certifiedSet`. -/
theorem certifiedSet_def (V : ArticulatedMultirotor m n) (lmin : ℝ) :
    V.certifiedSet lmin = {x | (V.coMetric x.1 x.2).PosDef ∧ 0 ≤ V.barrier lmin x.1 x.2} :=
  Eq.refl _

@[simp, grind =]
theorem mem_certifiedSet_iff (V : ArticulatedMultirotor m n) (lmin : ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    x ∈ V.certifiedSet lmin ↔ (V.coMetric x.1 x.2).PosDef ∧ lmin ≤ V.readinessLevel x.1 x.2 := by
  rw [V.certifiedSet_def, Set.mem_ofPred_eq, V.barrier_def, sub_nonneg]

/-- Servo-augmented certified state set
$\{(v,\alpha) : D_{\mathrm{art}}(v,\alpha) \succ 0,\; L_{\mathrm{art}}(v,\alpha) \ge \ell_{\min}\}$.
-/
def certifiedSetArt (V : ArticulatedMultirotor m n) (lmin : ℝ) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {x | (V.coMetricArt x.1 x.2).PosDef ∧ lmin ≤ V.readinessLevelArt x.1 x.2}

/-- Defining equation for `certifiedSetArt`. -/
theorem certifiedSetArt_def (V : ArticulatedMultirotor m n) (lmin : ℝ) :
    V.certifiedSetArt lmin =
      {x | (V.coMetricArt x.1 x.2).PosDef ∧ lmin ≤ V.readinessLevelArt x.1 x.2} :=
  Eq.refl _

@[simp, grind =]
theorem mem_certifiedSetArt_iff (V : ArticulatedMultirotor m n) (lmin : ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) :
    x ∈ V.certifiedSetArt lmin ↔
      (V.coMetricArt x.1 x.2).PosDef ∧ lmin ≤ V.readinessLevelArt x.1 x.2 :=
  Iff.rfl

/-- Certified-set inclusion $\{L \ge \ell_{\min}\} \subseteq \{L_{\mathrm{art}} \ge \ell_{\min}\}$.
-/
theorem certifiedSet_subset_certifiedSetArt (V : ArticulatedMultirotor m n) (lmin : ℝ) :
    V.certifiedSet lmin ⊆ V.certifiedSetArt lmin := by
  rintro x hx
  rw [V.mem_certifiedSet_iff] at hx
  rw [V.mem_certifiedSetArt_iff]
  exact ⟨V.coMetricArt_posDef_of_posDef hx.1,
    hx.2.trans (V.readinessLevel_le_readinessLevelArt hx.1)⟩

/-- At terminal drag-saturation speed $v^{\mathrm{sat}}$, the motor-only co-metric $D$ vanishes. -/
theorem coMetric_vSatVec {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    (α : Fin n → ℝ) :
    V.coMetric V.vSatVec α = 0 := by
  have hpsi0 : V.psiDiag V.vSatVec = 0 := by
    ext i j
    rw [V.psiDiag_def, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs with hij
    · exact V.psi_vSat (hV.tauBar_pos i).le (hV.drag_pos i)
    · rfl
  rw [V.coMetric_eq_four_mul_psi, hpsi0, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- For any positive wrench dimension $m > 0$, the motor-only extended readiness level at
$v^{\mathrm{sat}}$ is $-\infty$ (`⊥`). -/
theorem readinessLevelWithBot_vSatVec {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    (hm : 0 < m) (α : Fin n → ℝ) :
    V.readinessLevelWithBot V.vSatVec α = ⊥ := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hnot : ¬ (V.coMetric V.vSatVec α).PosDef := by
    intro hD
    have hpos := hD.det_pos
    rw [V.coMetric_vSatVec hV α, Matrix.det_zero] at hpos
    exact lt_irrefl 0 hpos
  exact V.readinessLevelWithBot_of_not_posDef hnot

/-- Under `PositiveActuators`, the saturation speed vector $v^{\mathrm{sat}}$ lies in the closure
of the open sub-saturation domain $\{v : 0 < v < v^{\mathrm{sat}}\}$. -/
theorem neBot_nhdsWithin_interior_vSatVec {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) :
    (𝓝[{v : Fin n → ℝ | ∀ i, 0 < v i ∧ v i < V.vSat i}] V.vSatVec).NeBot := by
  rw [mem_closure_iff_nhdsWithin_neBot.symm, mem_closure_iff_seq_limit]
  refine ⟨fun k : ℕ ↦ fun i ↦ (1 - (1 / ((k : ℝ) + 2))) * V.vSat i, fun k i ↦ ?_, ?_⟩
  · have hsat : 0 < V.vSat i := V.vSat_pos (hV.tauBar_pos i) (hV.drag_pos i)
    have hfrac_pos : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
    have hfrac_lt : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    exact ⟨mul_pos (sub_pos.mpr hfrac_lt) hsat,
      mul_lt_of_lt_one_left hsat (by linarith)⟩
  · rw [tendsto_pi_nhds]
    intro i
    have htend0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((↑(k + 1) : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      refine h1.congr fun k ↦ ?_
      push_cast
      ring
    simpa [V.vSatVec_apply] using (htend0.const_sub 1).mul_const (V.vSat i)

/-- Saturation indication: for $m > 0$, as $v \to v^{\mathrm{sat}}$ through certified states
$D(v,\alpha) \succ 0$, the motor-only readiness level diverges to $-\infty$. -/
theorem tendsto_readinessLevel_vSatVec_atBot {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) (hm : 0 < m) (α : Fin n → ℝ) :
    Filter.Tendsto (fun v ↦ V.readinessLevel v α)
      (𝓝[{v : Fin n → ℝ | (V.coMetric v α).PosDef}] V.vSatVec) Filter.atBot := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hcont : Filter.Tendsto (fun v ↦ V.coMetric v α)
      (𝓝[{v : Fin n → ℝ | (V.coMetric v α).PosDef}] V.vSatVec)
      (𝓝 (0 : Matrix (Fin m) (Fin m) ℝ)) := by
    rw [← V.coMetric_vSatVec hV α]
    exact ((V.continuous_coMetric_left α).tendsto V.vSatVec).mono_left nhdsWithin_le_nhds
  have hnot0 : ¬ (0 : Matrix (Fin m) (Fin m) ℝ).PosDef := by
    intro h0
    have hdet := h0.det_pos
    rw [Matrix.det_zero] at hdet
    exact lt_irrefl 0 hdet
  have hneg := Matrix.tendsto_neg_log_det_atTop_of_not_posDef hcont
    (self_mem_nhdsWithin (s := {v : Fin n → ℝ | (V.coMetric v α).PosDef})) hnot0
  have hfun : (fun v ↦ V.readinessLevel v α) = fun v ↦ -(-Real.log (V.coMetric v α).det) := by
    ext v
    rw [neg_neg, V.readinessLevel_def]
  rw [hfun]
  exact Filter.tendsto_neg_atTop_atBot.comp hneg

/-- When $\mathrm{rank}\,A(\alpha) = m$ and $m > 0$, $L(v,\alpha) \to -\infty$ along the nontrivial
open sub-saturation approach $v \to v^{\mathrm{sat}}$ in $\{0 < v < v^{\mathrm{sat}}\}$. -/
theorem tendsto_readinessLevel_interior_vSatVec_atBot {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) (hm : 0 < m) {α : Fin n → ℝ} (hrank : (V.wrenchMat α).rank = m) :
    Filter.Tendsto (fun v ↦ V.readinessLevel v α)
      (𝓝[{v : Fin n → ℝ | ∀ i, 0 < v i ∧ v i < V.vSat i}] V.vSatVec) Filter.atBot := by
  refine (V.tendsto_readinessLevel_vSatVec_atBot hV hm α).mono_left (nhdsWithin_mono _ ?_)
  intro v hv
  exact V.coMetric_posDef_of_ne_zero_of_abs_lt_vSat_of_rank_wrenchMat hV
    (fun i ↦ (hv i).1.ne') (fun i ↦ by rw [abs_of_pos (hv i).1]; exact (hv i).2) hrank

/-- Full row rank $\mathrm{rank}\,J_\alpha(v,\alpha) = m$ with $\bar{u} > 0$ implies
$D_{\mathrm{art}}(v,\alpha) \succ 0$ regardless of motor torque saturation. -/
theorem coMetricArt_posDef_of_rank_jacAlpha {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {v α : Fin n → ℝ} (hrank : (V.jacAlpha v α).rank = m) :
    (V.coMetricArt v α).PosDef := by
  have hsurj : Function.Surjective (V.jacAlpha v α).mulVec :=
    (V.surjective_mulVec_jacAlpha_iff_rank_eq v α).mpr hrank
  have hinj : Function.Injective (V.jacAlpha v α).vecMul := by
    intro x y hxy
    have hxy' : x ᵥ* V.jacAlpha v α = y ᵥ* V.jacAlpha v α := hxy
    obtain ⟨z, hz⟩ := hsurj (x - y)
    have hdot : (x - y) ⬝ᵥ (x - y) = 0 := by
      calc
        (x - y) ⬝ᵥ (x - y) = (x - y) ⬝ᵥ (V.jacAlpha v α *ᵥ z) := by rw [hz]
        _ = ((x - y) ᵥ* V.jacAlpha v α) ⬝ᵥ z := Matrix.dotProduct_mulVec (x - y) _ z
        _ = 0 := by rw [Matrix.sub_vecMul, hxy', sub_self, zero_dotProduct]
    exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)
  have hpd_jac : (V.jacAlpha v α * (V.jacAlpha v α)ᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self (V.jacAlpha v α) hinj
  rw [V.coMetricArt_eq_coMetric_add_jacAlpha]
  exact Matrix.PosDef.posSemidef_add (V.coMetric_posSemidef v α)
    (hpd_jac.smul (sq_pos_of_pos hV.uBar_pos))

/-- Ghost-capacity phenomenon at saturation: if
$\mathrm{rank}\,J_\alpha(v^{\mathrm{sat}},\alpha)=m$, then
$D_{\mathrm{art}}(v^{\mathrm{sat}},\alpha) \succ 0$, $D_{\mathrm{art}}(v,\alpha) \succ 0$ on a
neighborhood of $v^{\mathrm{sat}}$, and $L_{\mathrm{art}}(v,\alpha)$ converges to the finite real
limit $L_{\mathrm{art}}(v^{\mathrm{sat}},\alpha)$ as $v \to v^{\mathrm{sat}}$. -/
theorem tendsto_readinessLevelArt_vSatVec {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {α : Fin n → ℝ}
    (hrank : (V.jacAlpha V.vSatVec α).rank = m) :
    (V.coMetricArt V.vSatVec α).PosDef ∧
      (∀ᶠ v in 𝓝 V.vSatVec, (V.coMetricArt v α).PosDef) ∧
      Filter.Tendsto (fun v ↦ V.readinessLevelArt v α) (𝓝 V.vSatVec)
        (𝓝 (V.readinessLevelArt V.vSatVec α)) := by
  have hpd : (V.coMetricArt V.vSatVec α).PosDef :=
    V.coMetricArt_posDef_of_rank_jacAlpha hV hrank
  have hcont_phi : Continuous phi := by
    have h : phi = fun r : ℝ ↦ r * |r| := funext phi_def
    rw [h]
    exact continuous_id.mul continuous_abs
  have hcont_art : Continuous (fun v : Fin n → ℝ ↦ V.coMetricArt v α) := by
    change Continuous (fun v (j : Fin m) (k : Fin m) ↦ V.coMetricArt v α j k)
    refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
    have hfun : (fun v : Fin n → ℝ ↦ V.coMetricArt v α j k) =
        fun v ↦ V.coMetric v α j k +
          ∑ i : Fin n, (V.uBar ^ 2 * (phi (v i)) ^ 2) *
            (V.wrenchMatDeriv α j i * V.wrenchMatDeriv α k i) := by
      ext v
      simp [V.coMetricArt_eq_sum_vecMulVec, V.artWeight_def, Matrix.sum_apply,
        Matrix.vecMulVec_apply]
    rw [hfun]
    have h1 : Continuous (fun v : Fin n → ℝ ↦ V.coMetric v α j k) :=
      (continuous_apply k).comp ((continuous_apply j).comp (V.continuous_coMetric_left α))
    fun_prop
  have hcont_det : Continuous (fun v : Fin n → ℝ ↦ (V.coMetricArt v α).det) :=
    continuous_id.matrix_det.comp hcont_art
  have hev_pd : ∀ᶠ v in 𝓝 V.vSatVec, (V.coMetricArt v α).PosDef := by
    have hopen : IsOpen {v : Fin n → ℝ | 0 < (V.coMetricArt v α).det} :=
      isOpen_lt continuous_const hcont_det
    filter_upwards [hopen.mem_nhds hpd.det_pos] with v hv
    exact (V.coMetricArt_posSemidef v α).posDef_iff_det_ne_zero.mpr hv.ne'
  have htend_log : Filter.Tendsto (fun v ↦ V.readinessLevelArt v α) (𝓝 V.vSatVec)
      (𝓝 (V.readinessLevelArt V.vSatVec α)) := by
    have hfun : (fun v ↦ V.readinessLevelArt v α) =
        fun v ↦ Real.log (V.coMetricArt v α).det :=
      funext fun v ↦ V.readinessLevelArt_def v α
    rw [hfun, V.readinessLevelArt_def]
    exact (Real.continuousAt_log hpd.det_pos.ne').tendsto.comp (hcont_det.tendsto V.vSatVec)
  exact ⟨hpd, hev_pd, htend_log⟩

end ConservatismAndSaturation

section AdmissibleTiltSet

/-- Physical sub-saturation rotor-speed envelope
$\{v \in \mathbb{R}^n : \forall i,\; |v_i| \le v_i^{\mathrm{sat}}\}$. -/
noncomputable def speedEnvelope (V : ArticulatedMultirotor m n) : Set (Fin n → ℝ) :=
  {v | ∀ i, |v i| ≤ V.vSat i}

/-- Defining equation for `speedEnvelope`. -/
theorem speedEnvelope_def (V : ArticulatedMultirotor m n) :
    V.speedEnvelope = {v | ∀ i, |v i| ≤ V.vSat i} :=
  Eq.refl _

@[simp, grind =]
theorem mem_speedEnvelope_iff (V : ArticulatedMultirotor m n) (v : Fin n → ℝ) :
    v ∈ V.speedEnvelope ↔ ∀ i, |v i| ≤ V.vSat i :=
  Iff.rfl

/-- Under `PositiveActuators`, the optimal readiness spin vector $v^\star$ lies strictly inside
the sub-saturation speed envelope. -/
theorem vStarVec_mem_speedEnvelope {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators) :
    V.vStarVec ∈ V.speedEnvelope := by
  rw [V.mem_speedEnvelope_iff]
  intro i
  rw [V.vStarVec_apply, abs_of_pos (V.vStar_pos (hV.tauBar_pos i) (hV.drag_pos i))]
  exact (V.vStar_lt_vSat (hV.tauBar_pos i) (hV.drag_pos i)).le

/-- Over $|v_i| \le v_i^{\mathrm{sat}}$, the per-rotor readiness weight $\psi_i(v_i)$ achieves its
global maximum at $v_i^\star = v_i^{\mathrm{sat}} / \sqrt{3}$. -/
theorem psi_le_psi_vStar_of_abs_le_vSat {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {i : Fin n} {v_i : ℝ} (hv : |v_i| ≤ V.vSat i) :
    V.psi i v_i ≤ V.psi i (V.vStar i) := by
  have hj : 0 < V.jm i := hV.jm_pos i
  have hb : 0 < V.drag i := hV.drag_pos i
  have hτ : 0 < V.tauBar i := hV.tauBar_pos i
  have hsq : v_i ^ 2 ≤ V.tauBar i / V.drag i := by
    rw [← sq_abs v_i, ← V.vSat_sq hτ.le hb]
    exact pow_le_pow_left₀ (abs_nonneg v_i) hv 2
  have hbt : V.drag i * v_i ^ 2 ≤ V.tauBar i := by
    calc
      V.drag i * v_i ^ 2 ≤ V.drag i * (V.tauBar i / V.drag i) :=
        mul_le_mul_of_nonneg_left hsq hb.le
      _ = V.tauBar i := mul_div_cancel₀ _ hb.ne'
  rw [V.psi_def, V.psi_def, V.aBar_def, V.aBar_vStar hτ.le hb, V.vStar_sq hτ.le hb]
  have hident :
      V.tauBar i / (3 * V.drag i) * (2 * V.tauBar i / (3 * V.jm i)) ^ 2 -
        v_i ^ 2 * ((V.tauBar i - V.drag i * v_i ^ 2) / V.jm i) ^ 2 =
      (V.tauBar i - 3 * (V.drag i * v_i ^ 2)) ^ 2 *
        (4 * V.tauBar i - 3 * (V.drag i * v_i ^ 2)) /
        (27 * V.drag i * (V.jm i) ^ 2) := by
    field_simp [hb.ne', hj.ne']
    ring
  have hdiff_nonneg :
      0 ≤ (V.tauBar i - 3 * (V.drag i * v_i ^ 2)) ^ 2 *
        (4 * V.tauBar i - 3 * (V.drag i * v_i ^ 2)) /
        (27 * V.drag i * (V.jm i) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)
  linarith

/-- Loewner optimality of $v^\star$ across the speed envelope:
$D(v,\alpha) \preceq D(v^\star,\alpha)$ for all $|v| \le v^{\mathrm{sat}}$. -/
theorem coMetric_le_coMetric_vStarVec {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {v : Fin n → ℝ} (hv : v ∈ V.speedEnvelope) (α : Fin n → ℝ) :
    V.coMetric v α ≤ V.coMetric V.vStarVec α := by
  rw [Matrix.le_iff, V.coMetric_eq_four_mul_psi, V.coMetric_eq_four_mul_psi, ← smul_sub,
    ← Matrix.sub_mul, ← Matrix.mul_sub, V.psiDiag_def, V.psiDiag_def]
  have hdiag_sub :
      (Matrix.diagonal fun i ↦ V.psi i (V.vStarVec i)) -
          (Matrix.diagonal fun i ↦ V.psi i (v i)) =
        Matrix.diagonal fun i ↦ V.psi i (V.vStar i) - V.psi i (v i) := by
    rw [Matrix.diagonal_sub]
    rfl
  rw [hdiag_sub]
  have hpsd_diag :
      (Matrix.diagonal fun i ↦ V.psi i (V.vStar i) - V.psi i (v i)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦
      sub_nonneg.mpr (V.psi_le_psi_vStar_of_abs_le_vSat hV (hv i))
  have hpsd_conj :
      (V.wrenchMat α *
        (Matrix.diagonal fun i ↦ V.psi i (V.vStar i) - V.psi i (v i)) *
        (V.wrenchMat α)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hpsd_diag.mul_mul_conjTranspose_same (V.wrenchMat α)
  exact hpsd_conj.smul (by norm_num)

/-- Whenever $\mathrm{rank}\,A(\alpha) = m$, the unconstrained optimal spin vector $v^\star$
satisfies `IsRegularConstrainedMax`. -/
theorem isRegularConstrainedMax_vStarVec {V : ArticulatedMultirotor m n}
    (hV : V.PositiveActuators) {α : Fin n → ℝ} (hrank : (V.wrenchMat α).rank = m) :
    V.IsRegularConstrainedMax α V.vStarVec := by
  have hint : ∀ i, 0 < V.vStarVec i ∧ V.vStarVec i < V.vSat i := fun i ↦ by
    rw [V.vStarVec_apply]
    exact ⟨V.vStar_pos (hV.tauBar_pos i) (hV.drag_pos i),
      V.vStar_lt_vSat (hV.tauBar_pos i) (hV.drag_pos i)⟩
  have hrankJ : (V.jacV V.vStarVec α).rank = m :=
    (V.rank_jacV_eq_rank_wrenchMat_of_ne_zero fun i ↦ (hint i).1.ne').trans hrank
  have hDstar : (V.coMetric V.vStarVec α).PosDef :=
    V.coMetric_posDef_of_abs_lt_vSat_of_rank_jacV hV
      (fun i ↦ by rw [abs_of_pos (hint i).1]; exact (hint i).2) hrankJ
  have hopen_box : IsOpen {v : Fin n → ℝ | ∀ i, |v i| < V.vSat i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const
  have hlmax : IsLocalMax (fun v ↦ V.readinessLevel v α) V.vStarVec := by
    filter_upwards [(V.isOpen_posDef_coMetric_left α).mem_nhds hDstar,
      hopen_box.mem_nhds (fun i ↦ by rw [abs_of_pos (hint i).1]; exact (hint i).2)]
      with v hDv hvbox
    rw [V.readinessLevel_def, V.readinessLevel_def]
    exact Real.log_le_log hDv.det_pos
      ((V.coMetric_posSemidef v α).det_le_det
        (V.coMetric_le_coMetric_vStarVec hV (fun i ↦ (hvbox i).le) α))
  rw [V.isRegularConstrainedMax_iff]
  exact ⟨hint, hrankJ, hlmax.isLocalMaxOn _⟩

/-- Extended-real readiness level $L(v,\alpha) \in [-\infty, +\infty)$ defined via
`-Matrix.negLogDetEReal (V.coMetric v α)`, taking value `⊥` ($-\infty$) when $D(v,\alpha)$ is not
positive definite. -/
noncomputable def readinessLevelEReal (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    EReal :=
  -Matrix.negLogDetEReal (V.coMetric v α)

/-- Defining equation for `readinessLevelEReal`. -/
theorem readinessLevelEReal_def (V : ArticulatedMultirotor m n) (v α : Fin n → ℝ) :
    V.readinessLevelEReal v α = -Matrix.negLogDetEReal (V.coMetric v α) :=
  Eq.refl _

@[simp, grind =]
theorem readinessLevelEReal_of_posDef {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : (V.coMetric v α).PosDef) :
    V.readinessLevelEReal v α = (V.readinessLevel v α : EReal) := by
  rw [V.readinessLevelEReal_def, Matrix.negLogDetEReal_of_posDef hD, ← EReal.coe_neg, neg_neg,
    V.readinessLevel_def]

@[simp, grind =]
theorem readinessLevelEReal_of_not_posDef {V : ArticulatedMultirotor m n} {v α : Fin n → ℝ}
    (hD : ¬ (V.coMetric v α).PosDef) :
    V.readinessLevelEReal v α = ⊥ := by
  rw [V.readinessLevelEReal_def, Matrix.negLogDetEReal_of_not_posDef hD, EReal.neg_top]

/-- Maximum readiness level $L^{\max}(\alpha) = \sup_{|v| \le v^{\mathrm{sat}}} L(v,\alpha)$ in
`EReal`. -/
noncomputable def maxReadiness (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) : EReal :=
  ⨆ v ∈ V.speedEnvelope, V.readinessLevelEReal v α

/-- Defining equation for `maxReadiness`. -/
theorem maxReadiness_def (V : ArticulatedMultirotor m n) (α : Fin n → ℝ) :
    V.maxReadiness α = ⨆ v ∈ V.speedEnvelope, V.readinessLevelEReal v α :=
  Eq.refl _

/-- Closed-form attainment $L^{\max}(\alpha) = L(v^\star,\alpha)$ over the speed envelope. -/
theorem maxReadiness_eq_vStarVec {V : ArticulatedMultirotor m n} (hV : V.PositiveActuators)
    (α : Fin n → ℝ) :
    V.maxReadiness α = V.readinessLevelEReal V.vStarVec α := by
  rw [V.maxReadiness_def]
  refine le_antisymm (iSup₂_le fun v hv ↦ ?_) (le_biSup (fun v ↦ V.readinessLevelEReal v α)
    (V.vStarVec_mem_speedEnvelope hV))
  by_cases hDv : (V.coMetric v α).PosDef
  · have hdet_le : (V.coMetric v α).det ≤ (V.coMetric V.vStarVec α).det :=
      (V.coMetric_posSemidef v α).det_le_det (V.coMetric_le_coMetric_vStarVec hV hv α)
    have hDstar : (V.coMetric V.vStarVec α).PosDef :=
      (V.coMetric_posSemidef V.vStarVec α).posDef_iff_det_ne_zero.mpr
        (lt_of_lt_of_le hDv.det_pos hdet_le).ne'
    rw [V.readinessLevelEReal_of_posDef hDv, V.readinessLevelEReal_of_posDef hDstar,
      EReal.coe_le_coe_iff, V.readinessLevel_def, V.readinessLevel_def]
    exact Real.log_le_log hDv.det_pos hdet_le
  · rw [V.readinessLevelEReal_of_not_posDef hDv]
    exact bot_le

/-- Admissible tilt set $\mathcal{A}(\ell_{\min}) = \{\alpha \in \mathbb{R}^n :
L^{\max}(\alpha) > \ell_{\min}\}$. -/
noncomputable def admissibleTiltSet (V : ArticulatedMultirotor m n) (lmin : ℝ) :
    Set (Fin n → ℝ) :=
  {α | (lmin : EReal) < V.maxReadiness α}

/-- Defining equation for `admissibleTiltSet`. -/
theorem admissibleTiltSet_def (V : ArticulatedMultirotor m n) (lmin : ℝ) :
    V.admissibleTiltSet lmin = {α | (lmin : EReal) < V.maxReadiness α} :=
  Eq.refl _

@[simp, grind =]
theorem mem_admissibleTiltSet_iff (V : ArticulatedMultirotor m n) (lmin : ℝ) (α : Fin n → ℝ) :
    α ∈ V.admissibleTiltSet lmin ↔ (lmin : EReal) < V.maxReadiness α :=
  Iff.rfl

/-- Witness characterization of $\mathcal{A}(\ell_{\min})$. -/
theorem mem_admissibleTiltSet_iff_exists (V : ArticulatedMultirotor m n) (lmin : ℝ)
    (α : Fin n → ℝ) :
    α ∈ V.admissibleTiltSet lmin ↔
      ∃ v ∈ V.speedEnvelope, (V.coMetric v α).PosDef ∧ lmin < V.readinessLevel v α := by
  rw [V.mem_admissibleTiltSet_iff, V.maxReadiness_def, lt_iSup_iff]
  constructor
  · rintro ⟨v, hlt⟩
    rw [lt_iSup_iff] at hlt
    obtain ⟨hv, hlt⟩ := hlt
    by_cases hD : (V.coMetric v α).PosDef
    · rw [V.readinessLevelEReal_of_posDef hD, EReal.coe_lt_coe_iff] at hlt
      exact ⟨v, hv, hD, hlt⟩
    · rw [V.readinessLevelEReal_of_not_posDef hD] at hlt
      exact absurd hlt not_lt_bot
  · rintro ⟨v, hv, hD, hlt⟩
    refine ⟨v, ?_⟩
    rw [lt_iSup_iff]
    refine ⟨hv, ?_⟩
    rw [V.readinessLevelEReal_of_posDef hD, EReal.coe_lt_coe_iff]
    exact hlt

/-- If $\mathrm{rank}\,A(\alpha) < m$, then $D(v,\alpha)$ is not positive definite for any $v$ and
the unrestricted readiness supremum is $-\infty$ (`⊥`). -/
theorem iSup_readinessLevelEReal_eq_bot_of_rank_lt {V : ArticulatedMultirotor m n} {α : Fin n → ℝ}
    (hrank : (V.wrenchMat α).rank < m) :
    (⨆ v : Fin n → ℝ, V.readinessLevelEReal v α) = ⊥ ∧ V.maxReadiness α = ⊥ := by
  have hbot : ∀ v : Fin n → ℝ, V.readinessLevelEReal v α = ⊥ := by
    intro v
    refine V.readinessLevelEReal_of_not_posDef fun hD ↦ ?_
    exact hrank.ne (V.rank_wrenchMat_eq_of_coMetric_posDef hD)
  refine ⟨iSup_eq_bot.mpr hbot, ?_⟩
  rw [V.maxReadiness_def]
  exact iSup₂_eq_bot.mpr fun v _ ↦ hbot v

/-- Singularity exclusion: $\mathcal{A}(\ell_{\min})$ contains no tilt configuration with
$\mathrm{rank}\,A(\alpha) < m$, and for every $\alpha \in \mathcal{A}(\ell_{\min})$ the certified
set $\{v : D(v,\alpha) \succ 0,\; h(v,\alpha) \ge 0\}$ has nonempty interior in $v$ (even inside
`speedEnvelope` under `PositiveActuators`). -/
theorem singularity_exclusion (V : ArticulatedMultirotor m n) (lmin : ℝ) {α : Fin n → ℝ}
    (hα : α ∈ V.admissibleTiltSet lmin) :
    (V.wrenchMat α).rank = m ∧
      (interior {v : Fin n → ℝ | (V.coMetric v α).PosDef ∧ 0 ≤ V.barrier lmin v α}).Nonempty ∧
      (V.PositiveActuators →
        (interior {v : Fin n → ℝ |
          v ∈ V.speedEnvelope ∧ (V.coMetric v α).PosDef ∧ 0 ≤ V.barrier lmin v α}).Nonempty) := by
  obtain ⟨v₀, hv₀_env, hD₀, hlt₀⟩ := (V.mem_admissibleTiltSet_iff_exists lmin α).mp hα
  have hrank : (V.wrenchMat α).rank = m := V.rank_wrenchMat_eq_of_coMetric_posDef hD₀
  have hnhds_cert : ∀ {w : Fin n → ℝ}, (V.coMetric w α).PosDef → lmin < V.readinessLevel w α →
      {v : Fin n → ℝ | (V.coMetric v α).PosDef ∧ 0 ≤ V.barrier lmin v α} ∈ 𝓝 w := by
    intro w hDw hltw
    have hcont_det : Continuous (fun v : Fin n → ℝ ↦ (V.coMetric v α).det) :=
      continuous_id.matrix_det.comp (V.continuous_coMetric_left α)
    have hcont_L : ContinuousAt (fun v : Fin n → ℝ ↦ V.readinessLevel v α) w := by
      have hfun : (fun v : Fin n → ℝ ↦ V.readinessLevel v α) =
          Real.log ∘ fun v ↦ (V.coMetric v α).det :=
        funext fun v ↦ V.readinessLevel_def v α
      rw [hfun]
      exact ContinuousAt.comp (Real.continuousAt_log hDw.det_pos.ne') hcont_det.continuousAt
    filter_upwards [(V.isOpen_posDef_coMetric_left α).mem_nhds hDw,
      hcont_L.eventually (Ioi_mem_nhds hltw)] with v hDv hvL
    rw [V.barrier_def]
    exact ⟨hDv, sub_nonneg.mpr hvL.le⟩
  have hint_unres :
      (interior {v : Fin n → ℝ | (V.coMetric v α).PosDef ∧ 0 ≤ V.barrier lmin v α}).Nonempty :=
    ⟨v₀, mem_interior_iff_mem_nhds.mpr (hnhds_cert hD₀ hlt₀)⟩
  refine ⟨hrank, hint_unres, fun hV ↦ ?_⟩
  have hstar_lt : (lmin : EReal) < V.readinessLevelEReal V.vStarVec α := by
    rwa [← V.maxReadiness_eq_vStarVec hV α]
  have hDstar : (V.coMetric V.vStarVec α).PosDef :=
    (V.isRegularConstrainedMax_vStarVec hV hrank).coMetric_posDef hV
  rw [V.readinessLevelEReal_of_posDef hDstar, EReal.coe_lt_coe_iff] at hstar_lt
  have hopen_box : IsOpen {v : Fin n → ℝ | ∀ i, |v i| < V.vSat i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt (continuous_abs.comp (continuous_apply i)) continuous_const
  have hmem_box : V.vStarVec ∈ {v : Fin n → ℝ | ∀ i, |v i| < V.vSat i} := fun i ↦ by
    rw [V.vStarVec_apply, abs_of_pos (V.vStar_pos (hV.tauBar_pos i) (hV.drag_pos i))]
    exact V.vStar_lt_vSat (hV.tauBar_pos i) (hV.drag_pos i)
  refine ⟨V.vStarVec, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [hopen_box.mem_nhds hmem_box, hnhds_cert hDstar hstar_lt] with v hvbox hvcert
  exact ⟨fun i ↦ (hvbox i).le, hvcert.1, hvcert.2⟩

end AdmissibleTiltSet

section IntendedDomainWitness

private def twoRotorDemo : ArticulatedMultirotor 1 2 where
  jm := fun _ ↦ 1
  drag := fun _ ↦ 1
  tauBar := fun _ ↦ 3
  tauS := 1
  uBar := 1
  alphaMin := -1
  alphaMax := 1
  col := fun i s _ ↦ if i = 0 then 1 + s else 1 - s

/-- Concrete two-rotor articulated vehicle witnessing simultaneous satisfaction of
`PositiveActuators`, `IsRegularConstrainedMax` with nontrivial null space $\ker J_v \neq \{0\}$,
vanishing motor-only constant-wrench ascent $\gamma = 0$, strictly positive articulated ascent
$\gamma_{\mathrm{art}} > 0$, full saturation tilt-Jacobian rank, and admissible tilt membership. -/
theorem exists_articulated_escape_witness :
    ∃ (V : ArticulatedMultirotor 1 2) (v₀ α : Fin 2 → ℝ),
      V.PositiveActuators ∧
        V.IsRegularConstrainedMax α v₀ ∧
        (∃ ξ ≠ 0, ξ ∈ V.motorConstWrenchSet v₀ α) ∧
        V.motorAscentGamma (V.gradVReadiness v₀ α) v₀ α = 0 ∧
        0 < V.artAscentGamma (V.gradVReadiness v₀ α) (V.gradAlphaReadiness v₀ α) v₀ α ∧
        (V.jacAlpha V.vSatVec α).rank = 1 ∧
        α ∈ V.admissibleTiltSet 0 := by
  let V := twoRotorDemo
  let α : Fin 2 → ℝ := 0
  let v₀ : Fin 2 → ℝ := V.vStarVec
  have hV : V.PositiveActuators := by
    rw [V.positiveActuators_iff]
    exact ⟨fun _ ↦ ⟨by norm_num [V, twoRotorDemo], by norm_num [V, twoRotorDemo],
      by norm_num [V, twoRotorDemo]⟩,
      by norm_num [V, twoRotorDemo], by norm_num [V, twoRotorDemo],
      by norm_num [V, twoRotorDemo]⟩
  have hvStar : ∀ i : Fin 2, V.vStar i = 1 := by
    intro i
    rw [V.vStar_def, V.vSat_def]
    have hdiv : V.tauBar i / V.drag i = 3 := by norm_num [V, twoRotorDemo]
    rw [hdiv, div_self (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hv₀ : v₀ = fun _ ↦ 1 := funext fun i ↦ by rw [show v₀ i = V.vStar i from rfl, hvStar i]
  have hA : ∀ i : Fin 2, V.col i (α i) 0 = 1 := by
    intro i
    fin_cases i <;> simp [V, α, twoRotorDemo]
  have hA' : V.wrenchMatDeriv α 0 0 = 1 ∧ V.wrenchMatDeriv α 0 1 = -1 := by
    constructor
    · rw [V.wrenchMatDeriv_apply]
      have hcol0 : V.col 0 = fun s : ℝ ↦ fun _ : Fin 1 ↦ 1 + s := rfl
      rw [hcol0]
      have hd : HasDerivAt (fun s : ℝ ↦ fun _ : Fin 1 ↦ 1 + s) (fun _ ↦ 1) 0 := by
        rw [hasDerivAt_pi]
        intro _
        exact (hasDerivAt_id (0 : ℝ)).const_add 1
      change deriv (fun s : ℝ ↦ fun _ : Fin 1 ↦ 1 + s) (α 0) 0 = 1
      rw [show α 0 = 0 from rfl, hd.deriv]
    · rw [V.wrenchMatDeriv_apply]
      have hcol1 : V.col 1 = fun s : ℝ ↦ fun _ : Fin 1 ↦ 1 - s := rfl
      rw [hcol1]
      have hd : HasDerivAt (fun s : ℝ ↦ fun _ : Fin 1 ↦ 1 - s) (fun _ ↦ -1) 0 := by
        rw [hasDerivAt_pi]
        intro _
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id (0 : ℝ))
      change deriv (fun s : ℝ ↦ fun _ : Fin 1 ↦ 1 - s) (α 1) 0 = -1
      rw [show α 1 = 0 from rfl, hd.deriv]
  have hrankA : (V.wrenchMat α).rank = 1 := by
    rw [← V.surjective_mulVec_wrenchMat_iff_rank_eq]
    intro y
    refine ⟨fun i ↦ if i = 0 then y 0 else 0, ?_⟩
    ext j
    fin_cases j
    simp [Matrix.mulVec, dotProduct, hA]
  have hreg : V.IsRegularConstrainedMax α v₀ := V.isRegularConstrainedMax_vStarVec hV hrankA
  have hker : ∃ ξ ≠ 0, ξ ∈ V.motorConstWrenchSet v₀ α := by
    let ξ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    refine ⟨ξ, fun h0 ↦ by have := congrFun h0 0; norm_num [ξ] at this, ?_⟩
    rw [V.mem_motorConstWrenchSet_iff]
    refine ⟨?_, fun i ↦ ?_⟩
    · ext j
      fin_cases j
      simp [Matrix.mulVec, dotProduct, hv₀, ξ, V, twoRotorDemo, α]
    · have ha : V.aBar i (v₀ i) = 2 := by
        rw [show v₀ i = V.vStar i from rfl, V.aBar_vStar (hV.tauBar_pos i).le (hV.drag_pos i)]
        norm_num [V, twoRotorDemo]
      rw [ha]
      fin_cases i <;> norm_num [ξ]
  have hgamma0 : V.motorAscentGamma (V.gradVReadiness v₀ α) v₀ α = 0 :=
    (V.zero_sum_authority_degeneracy hV hreg).2.2.2.2
  have hpsi1 : ∀ i : Fin 2, V.psi i (v₀ i) = 4 := by
    intro i
    have hvi : v₀ i = 1 := congrFun hv₀ i
    have hτi : V.tauBar i = 3 := rfl
    have hbi : V.drag i = 1 := rfl
    have hjmi : V.jm i = 1 := rfl
    rw [V.psi_def, V.aBar_def, hvi, hτi, hbi, hjmi]
    ring
  have hdet32 : V.coMetric v₀ α 0 0 = 32 := by
    simp only [V.coMetric_eq_sum_vecMulVec, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Fin.sum_univ_two, V.wrenchMat_apply, hA, hpsi1]
    norm_num
  have hinv_det : (V.coMetric v₀ α)⁻¹ 0 0 = 1 / 32 := by
    have hmul := Matrix.mul_nonsing_inv (V.coMetric v₀ α)
      ((Matrix.isUnit_iff_isUnit_det _).mp (hreg.coMetric_posDef hV).isUnit)
    have h00 := congrFun (congrFun hmul 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hdet32, Matrix.one_apply_eq] at h00
    linarith
  have hgAlpha0 : V.gradAlphaReadiness v₀ α 0 = 1 := by
    rw [V.gradAlphaReadiness_apply, V.tiltCrossLeverage_def, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hpsi1 0, V.wrenchMat_apply,
      hA 0, hA'.1, hinv_det]
    norm_num
  have hgart_pos :
      0 < V.artAscentGamma (V.gradVReadiness v₀ α) (V.gradAlphaReadiness v₀ α) v₀ α := by
    have hgV0 : V.gradVReadiness v₀ α = 0 := V.gradVReadiness_vStarVec hV α
    have hcert := V.certified_articulated_ascent_readiness hV (hreg.coMetric_posDef hV)
      (V.vStarVec_mem_speedEnvelope hV)
    have hβ_pos : 0 < V.artFeasibilityBeta (V.gradVReadiness v₀ α)
        (V.gradAlphaReadiness v₀ α) v₀ α :=
      V.artFeasibilityBeta_pos_of_pos _ _
        (fun i ↦ V.aBar_pos_of_abs_lt_vSat (hV.jm_pos i) (hV.drag_pos i)
          (by rw [show v₀ i = V.vStar i from rfl, abs_of_pos (V.vStar_pos (hV.tauBar_pos i)
            (hV.drag_pos i))]; exact V.vStar_lt_vSat (hV.tauBar_pos i) (hV.drag_pos i)))
        hV.uBar_pos.le
    have hl1_pos : 0 < l1Norm (V.reducedTiltGrad (V.gradVReadiness v₀ α)
        (V.gradAlphaReadiness v₀ α) v₀ α) := by
      rw [hgV0, V.reducedTiltGrad_zero_left, l1Norm_def, Fin.sum_univ_two, hgAlpha0]
      positivity
    exact lt_of_lt_of_le (mul_pos (mul_pos hβ_pos hl1_pos) hV.uBar_pos) hcert
  have hrankJA : (V.jacAlpha V.vSatVec α).rank = 1 := by
    rw [← V.surjective_mulVec_jacAlpha_iff_rank_eq]
    intro y
    have hphi_sat : phi (V.vSat 0) = 3 := by
      have hsat_pos : 0 < V.vSat 0 := V.vSat_pos (hV.tauBar_pos 0) (hV.drag_pos 0)
      rw [phi_of_nonneg hsat_pos.le, V.vSat_sq (hV.tauBar_pos 0).le (hV.drag_pos 0)]
      change (3 : ℝ) / 1 = 3
      norm_num
    refine ⟨fun i ↦ if i = 0 then y 0 / 3 else 0, ?_⟩
    ext j
    fin_cases j
    have hj0 : (⟨0, by decide⟩ : Fin 1) = 0 := rfl
    rw [hj0]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, mul_zero, add_zero, V.jacAlpha_apply, V.vSatVec_apply]
    rw [← V.wrenchMatDeriv_apply, hA'.1, hphi_sat]
    ring
  have hadm : α ∈ V.admissibleTiltSet 0 := by
    rw [V.mem_admissibleTiltSet_iff_exists]
    refine ⟨v₀, V.vStarVec_mem_speedEnvelope hV, hreg.coMetric_posDef hV, ?_⟩
    rw [V.readinessLevel_def, Matrix.det_fin_one, hdet32]
    exact Real.log_pos (by norm_num)
  exact ⟨V, v₀, α, hV, hreg, hker, hgamma0, hgart_pos, hrankJA, hadm⟩

end IntendedDomainWitness

end ArticulatedMultirotor

end Papers.arxiv_2609_21580
