module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danilo Braghini, Eduardo S. Tognetti,
   Matthew M. Peet, "Static Output Feedback Stabilization of Linear Systems with Multiple
   Delays", arXiv:2605.16631 (v1), https://arxiv.org/abs/2605.16631v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16631.PIEDefs
import Papers.arxiv_2605_16631.DualSemigroup
import Papers.arxiv_2605_16631.PIEPencil
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Coercive Operator Invertibility and Lyapunov Stability for PIEs

Coercive self-adjoint operator invertibility, Fubini bilinear integration by parts for
$W^{1,2}_{\mathrm{loc}}$ trajectories, the quadratic Lyapunov Linear PI Inequality (LPI) for PIE
exponential stability (Lemma 7), and primal-dual PIE duality / state-feedback stabilization
(Lemma 8) for Braghini, Tognetti, and Peet (`arXiv:2605.16631v1`).

## Main declarations

- `Papers.arxiv_2605_16631.OpCoercive.isUnit_of_selfAdjoint` and
  `Papers.arxiv_2605_16631.invCoerciveOp`: bounded linear invertibility of coercive
  self-adjoint operators $\mathcal{P} = \mathcal{P}^* \succcurlyeq \delta I$.
- `Papers.arxiv_2605_16631.bochner_bilinear_ibp`: Fubini bilinear integration-by-parts
  identity for $W^{1,2}_{\mathrm{loc}}$ / Carathéodory trajectories.
- `Papers.arxiv_2605_16631.lyapunov_pie_stability`: quadratic Lyapunov LPI certifying
  exponential stability of unforced PIEs (Lemma 7).
- `Papers.arxiv_2605_16631.dual_pie_inner_identity`,
  `Papers.arxiv_2605_16631.state_feedback_stabilization_lpi`, and
  `Papers.arxiv_2605_16631.pie_state_feedback_stabilization_lpi`: primal-dual PIE inner-product
  duality, general 4-PI state-feedback synthesis LPI, and multi-delay DDE PIE state-feedback
  stabilization (Lemma 8).

## Source correspondence

- `Braghini_CDC2025_SOF_Sep7.tex`: `\label{lem:stability}`, `\label{LPIstage1}`.
-/

namespace Papers.arxiv_2605_16631

open MeasureTheory Set Filter
open scoped InnerProductSpace

public section

/-! ### Coercive Self-Adjoint Operator Invertibility -/

/-- Any coercive self-adjoint bounded linear operator $\mathcal{P} = \mathcal{P}^*
\succcurlyeq \delta I$ ($\delta > 0$) on a real Hilbert space is invertible in the Banach
algebra of bounded linear operators. -/
theorem OpCoercive.isUnit_of_selfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : H →L[ℝ] H} {δ : ℝ}
    (hδ : 0 < δ) (hsa : P.adjoint = P) (hcoerc : OpCoercive P δ) :
    IsUnit P := by
  set c : ℝ := ‖P‖ ^ 2 + 1
  set γ : ℝ := δ / c
  have hc_pos : 0 < c := by positivity
  have hγ_pos : 0 < γ := div_pos hδ hc_pos
  have hnorm_lt : ‖(1 : H →L[ℝ] H) - γ • P‖ < 1 := by
    rcases subsingleton_or_nontrivial H with hsub | hnontriv
    · have hzero : (1 : H →L[ℝ] H) - γ • P = 0 := Subsingleton.elim _ _
      rw [hzero, norm_zero]
      exact zero_lt_one
    · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
      have hx₀_sq : 0 < ‖x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
      have h1 : δ * ‖x₀‖ ^ 2 ≤ ⟪x₀, P x₀⟫_ℝ := hcoerc x₀
      have h2 : ⟪x₀, P x₀⟫_ℝ ≤ ‖P‖ * ‖x₀‖ ^ 2 := by
        calc ⟪x₀, P x₀⟫_ℝ ≤ ‖x₀‖ * ‖P x₀‖ := real_inner_le_norm x₀ (P x₀)
          _ ≤ ‖x₀‖ * (‖P‖ * ‖x₀‖) :=
            mul_le_mul_of_nonneg_left (P.le_opNorm x₀) (norm_nonneg x₀)
          _ = ‖P‖ * ‖x₀‖ ^ 2 := by ring
      have hδ_le : δ ≤ ‖P‖ := by nlinarith
      have hδ_sq_lt : δ ^ 2 < c := by
        have hsq : δ ^ 2 ≤ ‖P‖ ^ 2 := by nlinarith
        linarith
      set q : ℝ := 1 - δ ^ 2 / c
      have hq_nonneg : 0 ≤ q := by
        have hdiv : δ ^ 2 / c ≤ 1 := (div_le_one hc_pos).mpr hδ_sq_lt.le
        linarith
      have hq_lt_one : q < 1 := by
        have hdiv : 0 < δ ^ 2 / c := div_pos (sq_pos_of_pos hδ) hc_pos
        linarith
      have hpt : ∀ x : H, ‖((1 : H →L[ℝ] H) - γ • P) x‖ ≤ Real.sqrt q * ‖x‖ := by
        intro x
        have hsub_eq : ((1 : H →L[ℝ] H) - γ • P) x = x - γ • P x := rfl
        rw [hsub_eq]
        have hsq : ‖x - γ • P x‖ ^ 2 ≤ (Real.sqrt q * ‖x‖) ^ 2 := by
          have hinner_symm : ⟪P x, x⟫_ℝ = ⟪x, P x⟫_ℝ := by
            rw [← ContinuousLinearMap.adjoint_inner_left, hsa]
          have hexp : ‖x - γ • P x‖ ^ 2 =
              ‖x‖ ^ 2 - 2 * γ * ⟪x, P x⟫_ℝ + γ ^ 2 * ‖P x‖ ^ 2 := by
            rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hγ_pos.le]
            ring
          have hPx_sq : ‖P x‖ ^ 2 ≤ ‖P‖ ^ 2 * ‖x‖ ^ 2 := by
            have hPx : ‖P x‖ ≤ ‖P‖ * ‖x‖ := P.le_opNorm x
            nlinarith [norm_nonneg (P x), norm_nonneg P, norm_nonneg x]
          have hcoeff : 1 - 2 * γ * δ + γ ^ 2 * ‖P‖ ^ 2 ≤ q := by
            dsimp only [q, γ, c]
            have hc_ne : ‖P‖ ^ 2 + 1 ≠ 0 := hc_pos.ne'
            rw [div_pow, ← sub_nonneg]
            have hid : (1 - δ ^ 2 / (‖P‖ ^ 2 + 1)) -
                (1 - 2 * (δ / (‖P‖ ^ 2 + 1)) * δ + δ ^ 2 / (‖P‖ ^ 2 + 1) ^ 2 * ‖P‖ ^ 2) =
                δ ^ 2 / (‖P‖ ^ 2 + 1) ^ 2 := by
              field_simp [hc_ne]
              ring
            rw [hid]
            positivity
          calc ‖x - γ • P x‖ ^ 2
            _ = ‖x‖ ^ 2 - 2 * γ * ⟪x, P x⟫_ℝ + γ ^ 2 * ‖P x‖ ^ 2 := hexp
            _ ≤ ‖x‖ ^ 2 - 2 * γ * (δ * ‖x‖ ^ 2) + γ ^ 2 * (‖P‖ ^ 2 * ‖x‖ ^ 2) := by
              nlinarith [hcoerc x, sq_nonneg γ]
            _ = (1 - 2 * γ * δ + γ ^ 2 * ‖P‖ ^ 2) * ‖x‖ ^ 2 := by ring
            _ ≤ q * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖x‖)
            _ = (Real.sqrt q * ‖x‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hq_nonneg]
        exact (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (Real.sqrt_nonneg q) (norm_nonneg x))).mp hsq
      have hop : ‖(1 : H →L[ℝ] H) - γ • P‖ ≤ Real.sqrt q :=
        ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg q) hpt
      exact lt_of_le_of_lt hop (by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt hq_nonneg hq_lt_one)
  have hu_smul : IsUnit (γ • P) := by
    have h := isUnit_one_sub_of_norm_lt_one hnorm_lt
    simpa [sub_sub_cancel] using h
  let inv1 : H →L[ℝ] H := (hu_smul.unit⁻¹ : (H →L[ℝ] H)ˣ)
  have h1_mul : (γ • P) * inv1 = 1 := hu_smul.mul_val_inv
  have h2_mul : inv1 * (γ • P) = 1 := hu_smul.val_inv_mul
  refine ⟨⟨P, γ • inv1, ?_, ?_⟩, rfl⟩
  · calc P * (γ • inv1) = (γ • P) * inv1 := by rw [smul_mul_assoc, mul_smul_comm]
      _ = 1 := h1_mul
  · calc (γ • inv1) * P = inv1 * (γ • P) := by rw [smul_mul_assoc, mul_smul_comm]
      _ = 1 := h2_mul

/-- Bounded linear inverse $\mathcal{P}^{-1} \in \mathcal{L}(H)$ of a coercive self-adjoint
operator $\mathcal{P} = \mathcal{P}^* \succcurlyeq \delta I$ ($\delta > 0$). -/
noncomputable def invCoerciveOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {δ : ℝ} (hδ : 0 < δ) (hsa : P.adjoint = P)
    (hcoerc : OpCoercive P δ) : H →L[ℝ] H :=
  ((hcoerc.isUnit_of_selfAdjoint hδ hsa).unit⁻¹ : (H →L[ℝ] H)ˣ)

@[simp]
theorem comp_invCoerciveOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {δ : ℝ} (hδ : 0 < δ) (hsa : P.adjoint = P)
    (hcoerc : OpCoercive P δ) :
    P.comp (invCoerciveOp hδ hsa hcoerc) = ContinuousLinearMap.id ℝ H :=
  (hcoerc.isUnit_of_selfAdjoint hδ hsa).mul_val_inv

@[simp]
theorem invCoerciveOp_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {P : H →L[ℝ] H} {δ : ℝ} (hδ : 0 < δ) (hsa : P.adjoint = P)
    (hcoerc : OpCoercive P δ) :
    (invCoerciveOp hδ hsa hcoerc).comp P = ContinuousLinearMap.id ℝ H :=
  (hcoerc.isUnit_of_selfAdjoint hδ hsa).val_inv_mul

/-! ### Exponential Decay Comparison Lemma -/

/-- Exponential decay comparison lemma on a compact interval $[0, \tau_f]$: if
$\dot{V}(t) \le -2\alpha V(t)$ within $[0, \infty)$ for all $t \in [0, \tau_f]$, then
$V(t) \le V(0) e^{-2\alpha t}$ on $[0, \tau_f]$. -/
theorem lyapunov_exp_decay_on_Icc {V : ℝ → ℝ} {α τ_f : ℝ} (hτ : 0 ≤ τ_f)
    (hdV : ∀ t ∈ Set.Icc 0 τ_f,
      ∃ dV : ℝ, HasDerivWithinAt V dV (Set.Ici 0) t ∧ dV ≤ -2 * α * V t) :
    ∀ t ∈ Set.Icc 0 τ_f, V t ≤ V 0 * Real.exp (-2 * α * t) := by
  let g : ℝ → ℝ := fun s => Real.exp (2 * α * s) * V s
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) τ_f,
      ∃ dg : ℝ, HasDerivWithinAt g dg (Set.Ici 0) s ∧ dg ≤ 0 := by
    intro s hs
    obtain ⟨dV, hVs, hdVs⟩ := hdV s hs
    have hexp : HasDerivWithinAt (fun r => Real.exp (2 * α * r))
        (Real.exp (2 * α * s) * (2 * α)) (Set.Ici 0) s := by
      simpa using (((hasDerivAt_id s).const_mul (2 * α)).exp).hasDerivWithinAt
    refine ⟨Real.exp (2 * α * s) * (2 * α * V s + dV), ?_, ?_⟩
    · convert hexp.mul hVs using 1
      ring
    · exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) τ_f) := by
    intro s hs
    obtain ⟨dg, hgs, _⟩ := hg_deriv s hs
    exact hgs.continuousWithinAt.mono Set.Icc_subset_Ici_self
  classical
  choose dg hdg_deriv hdg_nonpos using fun s (hs : s ∈ interior (Set.Icc (0 : ℝ) τ_f)) =>
    hg_deriv s (interior_subset hs)
  have hg_anti : AntitoneOn g (Set.Icc (0 : ℝ) τ_f) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 τ_f) hg_cont
      (f' := fun s => if hs : s ∈ interior (Set.Icc (0 : ℝ) τ_f) then dg s hs else 0) ?_ ?_
    · intro s hs
      rw [dite_eq_left hs]
      exact (hdg_deriv s hs).mono (interior_subset.trans Set.Icc_subset_Ici_self)
    · intro s hs
      rw [dite_eq_left hs]
      exact hdg_nonpos s hs
  intro t ht
  have hle : g t ≤ g 0 := hg_anti ⟨le_rfl, hτ⟩ ht ht.1
  dsimp only [g] at hle
  simp only [mul_zero, Real.exp_zero, one_mul] at hle
  have hexp_pos : 0 < Real.exp (-2 * α * t) := Real.exp_pos _
  calc V t = Real.exp (-2 * α * t) * (Real.exp (2 * α * t) * V t) := by
        rw [← mul_assoc, ← Real.exp_add]
        have hsum : -2 * α * t + 2 * α * t = 0 := by ring
        rw [hsum, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-2 * α * t) * V 0 := mul_le_mul_of_nonneg_left hle hexp_pos.le
    _ = V 0 * Real.exp (-2 * α * t) := mul_comm _ _

/-- Exponential decay comparison lemma for differentiable Lyapunov functions on
$[0, \infty)$ (Section 3.4 of Khalil): if $V(t) \ge 0$ and $\dot{V}(t) \le -2\alpha V(t)$
for all $t \ge 0$, then $V(t) \le V(0) e^{-2\alpha t}$ for all $t \ge 0$. -/
theorem lyapunov_exp_decay {V : ℝ → ℝ} {α : ℝ}
    (_hV0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ V t)
    (hdV : ∀ t : ℝ, 0 ≤ t → ∃ dV : ℝ, HasDerivWithinAt V dV (Set.Ici 0) t ∧ dV ≤ -2 * α * V t) :
    ∀ t : ℝ, 0 ≤ t → V t ≤ V 0 * Real.exp (-2 * α * t) := by
  intro t ht
  exact lyapunov_exp_decay_on_Icc ht (fun s hs => hdV s hs.1) t ⟨ht, le_rfl⟩

/-! ### Fubini Bilinear Integration by Parts for $W^{1,2}_{\mathrm{loc}}$ Trajectories -/

/-- General Fubini bilinear integration-by-parts identity for Carathéodory /
$W^{1,2}_{\mathrm{loc}}$ trajectories: if $u, v$ satisfy $\int_x^y u'(r)\,dr = u(y) - u(x)$
and $\int_x^y v'(r)\,dr = v(y) - v(x)$ on every subinterval $[x, y] \subseteq [a, b]$ with
$u', v' \in L^1[a, b]$ and $\beta : E \times F \to \mathbb{R}$ is continuous bilinear, then
$\beta(u(b), v(b)) - \beta(u(a), v(a)) =
\int_a^b \bigl(\beta(u'(r), v(r)) + \beta(u(r), v'(r))\bigr)\,dr$. -/
theorem bochner_bilinear_ibp {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (β : E →L[ℝ] F →L[ℝ] ℝ) {a b : ℝ} (hab : a ≤ b)
    (u u' : ℝ → E) (v v' : ℝ → F)
    (hu_int : IntervalIntegrable u' volume a b)
    (hv_int : IntervalIntegrable v' volume a b)
    (hu_ftc : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → ∫ r in x..y, u' r = u y - u x)
    (hv_ftc : ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b → ∫ r in x..y, v' r = v y - v x) :
    β (u b) (v b) - β (u a) (v a) = ∫ r in a..b, (β (u' r) (v r) + β (u r) (v' r)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hu' : Integrable u' μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hu_int
  have hv' : Integrable v' μ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hv_int
  let K : ℝ × ℝ → ℝ := fun p => β (u' p.1) (v' p.2)
  have hu'_fst : AEStronglyMeasurable (fun p : ℝ × ℝ => u' p.1) (μ.prod μ) :=
    hu'.aestronglyMeasurable.comp_fst
  have hv'_snd : AEStronglyMeasurable (fun p : ℝ × ℝ => v' p.2) (μ.prod μ) :=
    hv'.aestronglyMeasurable.comp_snd
  have hK_aesm : AEStronglyMeasurable K (μ.prod μ) :=
    β.continuous₂.comp_aestronglyMeasurable (hu'_fst.prodMk hv'_snd)
  have hK : Integrable K (μ.prod μ) := by
    refine ((hu'.norm.const_mul ‖β‖).mul_prod hv'.norm).mono' hK_aesm
      (ae_of_all _ fun p => ?_)
    simpa [K, Real.norm_eq_abs, mul_assoc] using β.le_opNorm₂ (u' p.1) (v' p.2)
  have hS₁ : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hS₂ : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    measurableSet_lt measurable_fst measurable_snd
  let K₁ : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then K p else 0
  let K₂ : ℝ × ℝ → ℝ := fun p => if p.1 < p.2 then K p else 0
  have hK₁ : Integrable K₁ (μ.prod μ) :=
    (hK.indicator hS₁).congr (ae_of_all _ fun p => by by_cases hp : p.2 ≤ p.1 <;> simp [K₁, hp])
  have hK₂ : Integrable K₂ (μ.prod μ) :=
    (hK.indicator hS₂).congr (ae_of_all _ fun p => by by_cases hp : p.1 < p.2 <;> simp [K₂, hp])
  have hK_split : (fun p => K₁ p + K₂ p) = K := by
    ext p
    rcases le_or_gt p.2 p.1 with h | h
    · simp [K₁, K₂, h, not_lt.mpr h]
    · simp [K₁, K₂, h, not_le.mpr h]
  have htot_eq : ∫ p, K p ∂(μ.prod μ) = β (u b - u a) (v b - v a) := by
    rw [MeasureTheory.integral_prod K hK]
    have hinner : ∀ r, (∫ s, K (r, s) ∂μ) = β (u' r) (v b - v a) := fun r => by
      have hcomm := (β (u' r)).integral_comp_comm hv'
      change (∫ s, β (u' r) (v' s) ∂μ) = β (u' r) (v b - v a)
      rw [hcomm, ← intervalIntegral.integral_of_le hab, hv_ftc a b le_rfl hab le_rfl]
    simp_rw [hinner]
    have hcomm2 := (β.flip (v b - v a)).integral_comp_comm hu'
    change (∫ r, (β.flip (v b - v a)) (u' r) ∂μ) = (β.flip (v b - v a)) (u b - u a)
    rw [hcomm2, ← intervalIntegral.integral_of_le hab, hu_ftc a b le_rfl hab le_rfl]
  have hu_cont : ContinuousOn u (Set.Icc a b) := by
    have hprim : ContinuousOn (fun r => ∫ x in a..r, u' x) (Set.Icc a b) := by
      have hu_icc : IntegrableOn u' (Set.uIcc a b) volume := by
        rw [Set.uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hu_int
      have h1 := intervalIntegral.continuousOn_primitive_interval hu_icc
      rwa [Set.uIcc_of_le hab] at h1
    have heq : Set.EqOn u (fun r => u a + ∫ x in a..r, u' x) (Set.Icc a b) := fun r hr => by
      dsimp only
      rw [hu_ftc a r le_rfl hr.1 hr.2]
      abel
    exact (continuousOn_const.add hprim).congr heq
  have hv_cont : ContinuousOn v (Set.Icc a b) := by
    have hprim : ContinuousOn (fun r => ∫ s in a..r, v' s) (Set.Icc a b) := by
      have hv_icc : IntegrableOn v' (Set.uIcc a b) volume := by
        rw [Set.uIcc_of_le hab, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hv_int
      have h1 := intervalIntegral.continuousOn_primitive_interval hv_icc
      rwa [Set.uIcc_of_le hab] at h1
    have heq : Set.EqOn v (fun r => v a + ∫ s in a..r, v' s) (Set.Icc a b) := fun r hr => by
      dsimp only
      rw [hv_ftc a r le_rfl hr.1 hr.2]
      abel
    exact (continuousOn_const.add hprim).congr heq
  have hi_uv' : IntervalIntegrable (fun r => β (u' r) (v r)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
    have hv_aesm : AEStronglyMeasurable v μ :=
      (hv_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have h_aesm : AEStronglyMeasurable (fun r => β (u' r) (v r)) μ :=
      β.continuous₂.comp_aestronglyMeasurable (hu'.aestronglyMeasurable.prodMk hv_aesm)
    refine (hu'.norm.const_mul (‖β‖ * max Cv 0)).mono' h_aesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_icc : r ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hr
    have h1 := β.le_opNorm₂ (u' r) (v r)
    have h2 : ‖v r‖ ≤ max Cv 0 := (hCv r hr_icc).trans (le_max_left _ _)
    calc ‖β (u' r) (v r)‖ ≤ ‖β‖ * ‖u' r‖ * ‖v r‖ := h1
      _ ≤ ‖β‖ * ‖u' r‖ * max Cv 0 :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg β) (norm_nonneg _))
      _ = ‖β‖ * max Cv 0 * ‖u' r‖ := by ring
  have hi_u'v : IntervalIntegrable (fun r => β (u r) (v' r)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
    have hu_aesm : AEStronglyMeasurable u μ :=
      (hu_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have h_aesm : AEStronglyMeasurable (fun r => β (u r) (v' r)) μ :=
      β.continuous₂.comp_aestronglyMeasurable (hu_aesm.prodMk hv'.aestronglyMeasurable)
    refine (hv'.norm.const_mul (‖β‖ * max Cu 0)).mono' h_aesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr_icc : r ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hr
    have h1 := β.le_opNorm₂ (u r) (v' r)
    have h2 : ‖u r‖ ≤ max Cu 0 := (hCu r hr_icc).trans (le_max_left _ _)
    calc ‖β (u r) (v' r)‖ ≤ ‖β‖ * ‖u r‖ * ‖v' r‖ := h1
      _ ≤ ‖β‖ * max Cu 0 * ‖v' r‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2 (norm_nonneg β)) (norm_nonneg _)
  have hK₁_eq : ∫ p, K₁ p ∂(μ.prod μ) =
      (∫ r in a..b, β (u' r) (v r)) - β (u b - u a) (v a) := by
    rw [MeasureTheory.integral_prod K₁ hK₁]
    have hinner : ∀ r ∈ Set.Ioc a b,
        (∫ s, K₁ (r, s) ∂μ) = β (u' r) (v r) - β (u' r) (v a) := by
      intro r hr
      have hset : Set.Ioc a b ∩ Set.Iic r = Set.Ioc a r := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.trans hr.2⟩, h2⟩⟩
      have hind : (∫ s, K₁ (r, s) ∂μ) =
          ∫ s in Set.Ioc a b, Set.indicator (Set.Iic r) (fun s => β (u' r) (v' s)) s := by
        refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun s _ => ?_)
        simp [K₁, K, Set.indicator, Set.mem_Iic]
      rw [hind, setIntegral_indicator measurableSet_Iic, hset,
        ← intervalIntegral.integral_of_le hr.1.le]
      have hvr : IntervalIntegrable v' volume a r :=
        hv_int.mono_set (by
          rw [Set.uIcc_of_le hr.1.le, Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc le_rfl hr.2)
      have hcomm := (β (u' r)).intervalIntegral_comp_comm hvr
      rw [hcomm, hv_ftc a r le_rfl hr.1.le hr.2, map_sub]
    have hae : (fun r => ∫ s, K₁ (r, s) ∂μ) =ᵐ[μ] fun r => β (u' r) (v r) - β (u' r) (v a) :=
      ae_restrict_of_forall_mem measurableSet_Ioc hinner
    rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hab]
    have hva_int : IntervalIntegrable (fun r => β (u' r) (v a)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact (β.flip (v a)).integrable_comp hu'
    rw [intervalIntegral.integral_sub hi_uv' hva_int]
    congr 1
    have hcomm := (β.flip (v a)).intervalIntegral_comp_comm hu_int
    change ∫ r in a..b, (β.flip (v a)) (u' r) = (β.flip (v a)) (u b - u a)
    rw [hcomm, hu_ftc a b le_rfl hab le_rfl]
  have hK₂_eq : ∫ p, K₂ p ∂(μ.prod μ) =
      (∫ s in a..b, β (u s) (v' s)) - β (u a) (v b - v a) := by
    rw [MeasureTheory.integral_prod_symm K₂ hK₂]
    have hinner : ∀ s ∈ Set.Ioc a b,
        (∫ r, K₂ (r, s) ∂μ) = β (u s) (v' s) - β (u a) (v' s) := by
      intro s hs
      have hset : Set.Ioc a b ∩ Set.Iio s = Set.Ioo a s := by
        ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, h2.le.trans hs.2⟩, h2⟩⟩
      have hind : (∫ r, K₂ (r, s) ∂μ) =
          ∫ r in Set.Ioc a b, Set.indicator (Set.Iio s) (fun r => β (u' r) (v' s)) r := by
        refine setIntegral_congr_ae measurableSet_Ioc (ae_of_all _ fun r _ => ?_)
        simp [K₂, K, Set.indicator, Set.mem_Iio]
      rw [hind, setIntegral_indicator measurableSet_Iio, hset,
        MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hs.1.le]
      have hus : IntervalIntegrable u' volume a s :=
        hu_int.mono_set (by
          rw [Set.uIcc_of_le hs.1.le, Set.uIcc_of_le hab]
          exact Set.Icc_subset_Icc le_rfl hs.2)
      have hcomm := (β.flip (v' s)).intervalIntegral_comp_comm hus
      change ∫ r in a..s, (β.flip (v' s)) (u' r) = (β.flip (v' s)) (u s) - (β.flip (v' s)) (u a)
      rw [hcomm, hu_ftc a s le_rfl hs.1.le hs.2, map_sub]
    have hae : (fun s => ∫ r, K₂ (r, s) ∂μ) =ᵐ[μ] fun s => β (u s) (v' s) - β (u a) (v' s) :=
      ae_restrict_of_forall_mem measurableSet_Ioc hinner
    rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le hab]
    have hua_int : IntervalIntegrable (fun s => β (u a) (v' s)) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact (β (u a)).integrable_comp hv'
    rw [intervalIntegral.integral_sub hi_u'v hua_int]
    congr 1
    have hcomm := (β (u a)).intervalIntegral_comp_comm hv_int
    rw [hcomm, hv_ftc a b le_rfl hab le_rfl]
  have hsum_int : ∫ p, K₁ p ∂(μ.prod μ) + ∫ p, K₂ p ∂(μ.prod μ) = ∫ p, K p ∂(μ.prod μ) := by
    rw [← integral_add hK₁ hK₂]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    exact congrFun hK_split p
  have hadd_int : (∫ r in a..b, (β (u' r) (v r) + β (u r) (v' r))) =
      (∫ r in a..b, β (u' r) (v r)) + ∫ s in a..b, β (u s) (v' s) :=
    intervalIntegral.integral_add hi_uv' hi_u'v
  rw [hK₁_eq, hK₂_eq, htot_eq] at hsum_int
  have hbilin : β (u b - u a) (v b - v a) + β (u b - u a) (v a) + β (u a) (v b - v a) =
      β (u b) (v b) - β (u a) (v a) := by
    simp only [map_sub, sub_apply]
    ring
  linarith

/-- Carathéodory / $W^{1,2}_{\mathrm{loc}}$ exponential decay comparison lemma on $[0, t]$:
if $V(y) - V(x) = \int_x^y dV(r)\,dr$ on subintervals of $[0, t]$ with $dV(r) \le -2\alpha V(r)$
for all $r \in [0, t]$, then $V(t) \le V(0) e^{-2\alpha t}$. -/
theorem lyapunov_exp_decay_of_integral {V dV : ℝ → ℝ} {α t : ℝ} (ht : 0 ≤ t)
    (hdV_int : IntervalIntegrable dV volume 0 t)
    (hdV_ftc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ t → ∫ r in x..y, dV r = V y - V x)
    (hdV_le : ∀ r ∈ Set.Icc 0 t, dV r ≤ -2 * α * V r) :
    V t ≤ V 0 * Real.exp (-2 * α * t) := by
  let u : ℝ → ℝ := fun r => Real.exp (2 * α * r)
  let u' : ℝ → ℝ := fun r => 2 * α * Real.exp (2 * α * r)
  have hu'_cont : Continuous u' :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hu_ftc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ t → ∫ r in x..y, u' r = u y - u x := by
    intro x y _ _ _
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := u) (fun r _ => ?_)
      (hu'_cont.intervalIntegrable x y)
    simpa [u, u', mul_comm] using ((hasDerivAt_id r).const_mul (2 * α)).exp
  have hibp := bochner_bilinear_ibp (ContinuousLinearMap.mul ℝ ℝ) ht u u' V dV
    (hu'_cont.intervalIntegrable 0 t) hdV_int hu_ftc hdV_ftc
  have hnonpos : ∫ r in (0 : ℝ)..t,
      ((ContinuousLinearMap.mul ℝ ℝ) (u' r) (V r) +
        (ContinuousLinearMap.mul ℝ ℝ) (u r) (dV r)) ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_nonpos measurableSet_Ioc fun r hr => ?_
    change u' r * V r + u r * dV r ≤ 0
    have hexp_nn : 0 ≤ Real.exp (2 * α * r) := (Real.exp_pos _).le
    have h1 : 2 * α * V r + dV r ≤ 0 := by linarith [hdV_le r (Set.Ioc_subset_Icc_self hr)]
    calc u' r * V r + u r * dV r
        = Real.exp (2 * α * r) * (2 * α * V r + dV r) := by dsimp only [u, u']; ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hexp_nn h1
  have hmain : Real.exp (2 * α * t) * V t - V 0 ≤ 0 := by
    have h0 : (ContinuousLinearMap.mul ℝ ℝ) (u 0) (V 0) = V 0 := by simp [u]
    have ht' : (ContinuousLinearMap.mul ℝ ℝ) (u t) (V t) = Real.exp (2 * α * t) * V t := rfl
    linarith [hibp, hnonpos]
  have hexp_pos : 0 < Real.exp (-2 * α * t) := Real.exp_pos _
  calc V t = Real.exp (-2 * α * t) * (Real.exp (2 * α * t) * V t) := by
        rw [← mul_assoc, ← Real.exp_add, show -2 * α * t + 2 * α * t = 0 by ring,
          Real.exp_zero, one_mul]
    _ ≤ Real.exp (-2 * α * t) * V 0 := mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
    _ = V 0 * Real.exp (-2 * α * t) := mul_comm _ _

/-! ### Quadratic Lyapunov LPI for PIE Exponential Stability (Lemma 7) -/

/-- Quadratic Lyapunov LPI stability criterion for arbitrary bounded linear operators
$\mathcal{T}, \mathcal{A}$ on $\mathbb{R}L_2^{m,n}$. -/
theorem lyapunov_pie_stability_of_op {m n n_u n_y : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (P : RL2 m n →L[ℝ] RL2 m n)
    (hPcoerc : OpCoercive P δ)
    (hLPI : OpNonpos (A.adjoint.comp (P.comp T) + T.adjoint.comp (P.comp A) +
      (2 * α) • (T.adjoint.comp (P.comp T)))) :
    IsPIEExpStable T A B C α := by
  refine ⟨hα, Real.sqrt (‖P‖ / δ + 1), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro x y hsol t ht
  have hTx_int : ∀ T_end : ℝ, 0 ≤ T_end →
      IntervalIntegrable (fun r => A (x r)) volume 0 T_end := by
    intro T_end hTend
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hTend]
    have hmem : MemLp (fun r => A (x r)) 2 (volume.restrict (Set.Icc 0 T_end)) := by
      simpa only [Pi.zero_apply, map_zero, add_zero] using hsol.1 T_end hTend
    exact (hmem.integrable one_le_two).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  have hTx_ftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∫ r in a..b, A (x r) = T (x b) - T (x a) := by
    intro a b ha hab
    simpa only [Pi.zero_apply, map_zero, add_zero] using hsol.2.1 a b ha hab
  let u : ℝ → RL2 m n := fun r => T (x r)
  let u' : ℝ → RL2 m n := fun r => A (x r)
  let v : ℝ → RL2 m n := fun r => P (T (x r))
  let v' : ℝ → RL2 m n := fun r => P (A (x r))
  have hv_int : IntervalIntegrable v' volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact P.integrable_comp ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hTx_int t ht))
  have hv_ftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → ∫ r in a..b, v' r = v b - v a := by
    intro a b ha hab hbt
    have ha_int : IntervalIntegrable u' volume a b :=
      (hTx_int t ht).mono_set (by
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le ht]
        exact Set.Icc_subset_Icc ha hbt)
    rw [P.intervalIntegral_comp_comm ha_int, hTx_ftc a b ha hab, map_sub]
  let V : ℝ → ℝ := fun r => ⟪T (x r), P (T (x r))⟫_ℝ
  let dV : ℝ → ℝ := fun r => ⟪A (x r), P (T (x r))⟫_ℝ + ⟪T (x r), P (A (x r))⟫_ℝ
  have hdV_ftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ t → ∫ r in a..b, dV r = V b - V a := by
    intro a b ha hab hbt
    have ha_int : IntervalIntegrable u' volume a b :=
      (hTx_int t ht).mono_set (by
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le ht]
        exact Set.Icc_subset_Icc ha hbt)
    have hbv_int : IntervalIntegrable v' volume a b :=
      hv_int.mono_set (by
        rw [Set.uIcc_of_le hab, Set.uIcc_of_le ht]
        exact Set.Icc_subset_Icc ha hbt)
    exact (bochner_bilinear_ibp (innerSL ℝ) hab u u' v v' ha_int hbv_int
      (fun p q hp hq _ => hTx_ftc p q (le_trans ha hp) hq)
      (fun p q hp hq hqt => hv_ftc p q (le_trans ha hp) hq (le_trans hqt hbt))).symm
  have hTx_cont : ContinuousOn u (Set.Icc 0 t) := by
    have hprim : ContinuousOn (fun r => ∫ s in (0 : ℝ)..r, u' s) (Set.Icc 0 t) := by
      have hu_icc : IntegrableOn u' (Set.uIcc 0 t) volume := by
        rw [Set.uIcc_of_le ht, integrableOn_Icc_iff_integrableOn_Ioc]
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hTx_int t ht)
      have h1 := intervalIntegral.continuousOn_primitive_interval hu_icc
      rwa [Set.uIcc_of_le ht] at h1
    have heq : Set.EqOn u (fun r => u 0 + ∫ s in (0 : ℝ)..r, u' s) (Set.Icc 0 t) := fun r hr => by
      dsimp only [u, u']
      rw [hTx_ftc 0 r le_rfl hr.1]
      abel
    exact (continuousOn_const.add hprim).congr heq
  have hdV_int : IntervalIntegrable dV volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
    have hv_cont : ContinuousOn v (Set.Icc 0 t) := P.continuous.comp_continuousOn hTx_cont
    obtain ⟨Cu, hCu⟩ := isCompact_Icc.exists_bound_of_continuousOn hTx_cont
    obtain ⟨Cv, hCv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv_cont
    have hu_int_ioc : Integrable u' μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hTx_int t ht)
    have hv_int_ioc : Integrable v' μ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hv_int
    have hu_aesm : AEStronglyMeasurable u μ :=
      (hTx_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have hv_aesm : AEStronglyMeasurable v μ :=
      (hv_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
    have h1 : Integrable (fun r => ⟪u' r, v r⟫_ℝ) μ := by
      refine (hu_int_ioc.norm.const_mul (max Cv 0)).mono'
        (continuous_inner.comp_aestronglyMeasurable
          (hu_int_ioc.aestronglyMeasurable.prodMk hv_aesm)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      calc ‖⟪u' r, v r⟫_ℝ‖ ≤ ‖u' r‖ * ‖v r‖ := norm_inner_le_norm (u' r) (v r)
        _ ≤ ‖u' r‖ * max Cv 0 :=
            mul_le_mul_of_nonneg_left
              ((hCv r (Set.Ioc_subset_Icc_self hr)).trans (le_max_left _ _)) (norm_nonneg _)
        _ = max Cv 0 * ‖u' r‖ := mul_comm _ _
    have h2 : Integrable (fun r => ⟪u r, v' r⟫_ℝ) μ := by
      refine (hv_int_ioc.norm.const_mul (max Cu 0)).mono'
        (continuous_inner.comp_aestronglyMeasurable
          (hu_aesm.prodMk hv_int_ioc.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      calc ‖⟪u r, v' r⟫_ℝ‖ ≤ ‖u r‖ * ‖v' r‖ := norm_inner_le_norm (u r) (v' r)
        _ ≤ max Cu 0 * ‖v' r‖ :=
            mul_le_mul_of_nonneg_right
              ((hCu r (Set.Ioc_subset_Icc_self hr)).trans (le_max_left _ _)) (norm_nonneg _)
    exact h1.add h2
  have hdV_le : ∀ r ∈ Set.Icc 0 t, dV r ≤ -2 * α * V r := by
    intro r _
    have hlpi_s := hLPI (x r)
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, inner_add_right,
      inner_smul_right, ContinuousLinearMap.adjoint_inner_right] at hlpi_s
    dsimp only [dV, V]
    linarith
  have hdecay : V t ≤ V 0 * Real.exp (-2 * α * t) :=
    lyapunov_exp_decay_of_integral ht hdV_int hdV_ftc hdV_le
  have hlow : δ * ‖T (x t)‖ ^ 2 ≤ V t := hPcoerc (T (x t))
  have hhigh : V 0 ≤ ‖P‖ * ‖T (x 0)‖ ^ 2 := by
    dsimp only [V]
    calc ⟪T (x 0), P (T (x 0))⟫_ℝ ≤ ‖T (x 0)‖ * ‖P (T (x 0))‖ :=
          real_inner_le_norm (T (x 0)) (P (T (x 0)))
      _ ≤ ‖T (x 0)‖ * (‖P‖ * ‖T (x 0)‖) :=
          mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)
      _ = ‖P‖ * ‖T (x 0)‖ ^ 2 := by ring
  have hsq_bound : ‖T (x t)‖ ^ 2 ≤
      (Real.sqrt (‖P‖ / δ + 1) * ‖T (x 0)‖ * Real.exp (-α * t)) ^ 2 := by
    have hexp_nonneg : 0 ≤ Real.exp (-2 * α * t) := (Real.exp_pos _).le
    have h1 : δ * ‖T (x t)‖ ^ 2 ≤ (‖P‖ * ‖T (x 0)‖ ^ 2) * Real.exp (-2 * α * t) :=
      le_trans hlow (le_trans hdecay (mul_le_mul_of_nonneg_right hhigh hexp_nonneg))
    have h2 : ‖T (x t)‖ ^ 2 ≤ (‖P‖ / δ) * ‖T (x 0)‖ ^ 2 * Real.exp (-2 * α * t) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    have h3 : (‖P‖ / δ) * ‖T (x 0)‖ ^ 2 * Real.exp (-2 * α * t) ≤
        (‖P‖ / δ + 1) * ‖T (x 0)‖ ^ 2 * Real.exp (-2 * α * t) := by
      have hnonneg : 0 ≤ ‖T (x 0)‖ ^ 2 * Real.exp (-2 * α * t) := by positivity
      nlinarith
    have h4 : (Real.sqrt (‖P‖ / δ + 1) * ‖T (x 0)‖ * Real.exp (-α * t)) ^ 2 =
        (‖P‖ / δ + 1) * ‖T (x 0)‖ ^ 2 * Real.exp (-2 * α * t) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
      ring_nf
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_bound

/-- Quadratic Lyapunov LPI criterion for PIE exponential stability (Lemma 7): if $\mathcal{P} =
\mathcal{P}^* \succcurlyeq \delta I$ ($\delta > 0$)
satisfies $\mathcal{A}^* \mathcal{P} \mathcal{T} + \mathcal{T}^* \mathcal{P} \mathcal{A}
\preccurlyeq -2\alpha \mathcal{T}^* \mathcal{P} \mathcal{T}$ with $\alpha > 0$, then the
unforced PIE defined by $\{\mathcal{A}, \mathcal{T}\}$ is exponentially stable with decay
rate $\alpha$. -/
theorem lyapunov_pie_stability {m n n_u n_y : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (_hT : IsFourPI T) (_hA : IsFourPI A)
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (P : RL2 m n →L[ℝ] RL2 m n)
    (_hP4 : IsFourPI P) (_hPsa : P.adjoint = P) (hPcoerc : OpCoercive P δ)
    (hLPI : OpNonpos (A.adjoint.comp (P.comp T) + T.adjoint.comp (P.comp A) +
      (2 * α) • (T.adjoint.comp (P.comp T)))) :
    IsPIEExpStable T A B C α :=
  lyapunov_pie_stability_of_op T A B C hδ hα P hPcoerc hLPI

/-! ### Primal-Dual PIE Duality Identity & State-Feedback Stabilization LPI (Lemma 8) -/

/-- Primal-dual PIE inner-product duality identity: for any $W^{1,2}_{\mathrm{loc}}$ primal
trajectory $\mathbf{x}$ satisfying $\partial_t(\mathcal{T}\mathbf{x}(t)) =
\mathcal{A}_{\mathrm{cl}}\mathbf{x}(t)$ and any $C^1$ dual trajectory $\bar{\mathbf{x}}$ on
$[0, \infty)$ satisfying $\mathcal{T}^* \dot{\bar{\mathbf{x}}}(r) =
\mathcal{A}_{\mathrm{cl}}^* \bar{\mathbf{x}}(r)$, we have
$\langle \bar{\mathbf{x}}(0), \mathcal{T}\mathbf{x}(\tau_f)\rangle =
\langle \bar{\mathbf{x}}(\tau_f), \mathcal{T}\mathbf{x}(0)\rangle$ for all $\tau_f \ge 0$. -/
theorem dual_pie_inner_identity {m n n_u n_y : ℕ}
    (T A_cl : RL2 m n →L[ℝ] RL2 m n)
    (B₀ : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (C₀ : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    {τ_f : ℝ} (hτ : 0 ≤ τ_f) (x : ℝ → RL2 m n)
    (y₀ : ℝ → EuclideanSpace ℝ (Fin n_y))
    (hx : IsPIESol T A_cl B₀ C₀ x (fun _ => 0) y₀)
    (x_dual dx_dual : ℝ → RL2 m n)
    (hdx_cont : ContinuousOn dx_dual (Set.Ici 0))
    (hx_dual_deriv : ∀ r : ℝ, 0 ≤ r → HasDerivWithinAt x_dual (dx_dual r) (Set.Ici 0) r)
    (hx_dual_ode : ∀ r : ℝ, 0 ≤ r → T.adjoint (dx_dual r) = A_cl.adjoint (x_dual r)) :
    ⟪x_dual 0, T (x τ_f)⟫_ℝ = ⟪x_dual τ_f, T (x 0)⟫_ℝ := by
  let u : ℝ → RL2 m n := fun s => x_dual (τ_f - s)
  let u' : ℝ → RL2 m n := fun s => -(dx_dual (τ_f - s))
  let v : ℝ → RL2 m n := fun s => T (x s)
  let v' : ℝ → RL2 m n := fun s => A_cl (x s)
  have hu_int : IntervalIntegrable u' volume 0 τ_f := by
    have hcont : ContinuousOn u' (Set.Icc 0 τ_f) :=
      (hdx_cont.comp (continuousOn_const.sub continuousOn_id)
        (fun s hs => show 0 ≤ τ_f - s by linarith [hs.2])).neg
    exact hcont.intervalIntegrable_of_Icc hτ
  have hv_int : IntervalIntegrable v' volume 0 τ_f := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ]
    have hmem : MemLp (fun r => A_cl (x r)) 2 (volume.restrict (Set.Icc 0 τ_f)) := by
      simpa only [Pi.zero_apply, map_zero, add_zero] using hx.1 τ_f hτ
    exact (hmem.integrable one_le_two).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  have hu_ftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ τ_f → ∫ s in a..b, u' s = u b - u a := by
    intro a b ha hab hb
    have hsub1 : ∫ s in a..b, u' s = -(∫ s in a..b, dx_dual (τ_f - s)) :=
      intervalIntegral.integral_neg
    have hsub2 : (∫ s in a..b, dx_dual (τ_f - s)) =
        ∫ r in (τ_f - b)..(τ_f - a), dx_dual r :=
      intervalIntegral.integral_comp_sub_left dx_dual τ_f
    have hx_cont : ContinuousOn x_dual (Set.Icc (τ_f - b) (τ_f - a)) := fun r hr =>
      (hx_dual_deriv r (by linarith [hr.1])).continuousWithinAt.mono
        (fun t ht => show 0 ≤ t by linarith [ht.1])
    have hx_der : ∀ r ∈ Set.Ioo (τ_f - b) (τ_f - a), HasDerivAt x_dual (dx_dual r) r := by
      intro r hr
      have hr_pos : 0 < r := by linarith [hr.1]
      exact (hx_dual_deriv r hr_pos.le).hasDerivAt (Ici_mem_nhds hr_pos)
    have hdx_int : IntervalIntegrable dx_dual volume (τ_f - b) (τ_f - a) :=
      (hdx_cont.mono (fun r hr => show 0 ≤ r by linarith [hr.1])).intervalIntegrable_of_Icc
        (by linarith)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hx_cont
      hx_der hdx_int
    rw [hsub1, hsub2, hftc]
    dsimp only [u]
    abel
  have hv_ftc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ τ_f → ∫ s in a..b, v' s = v b - v a := by
    intro a b ha hab _
    simpa only [Pi.zero_apply, map_zero, add_zero] using hx.2.1 a b ha hab
  have hibp := bochner_bilinear_ibp (innerSL ℝ) hτ u u' v v' hu_int hv_int hu_ftc hv_ftc
  have hint0 :
      ∫ s in (0 : ℝ)..τ_f, ((innerSL ℝ) (u' s) (v s) + (innerSL ℝ) (u s) (v' s)) = 0 := by
    have hcongr :
        ∫ s in (0 : ℝ)..τ_f, ((innerSL ℝ) (u' s) (v s) + (innerSL ℝ) (u s) (v' s)) =
        ∫ _s in (0 : ℝ)..τ_f, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hτ] at hs
      have h_nonneg : 0 ≤ τ_f - s := by linarith [hs.2]
      change ⟪-(dx_dual (τ_f - s)), T (x s)⟫_ℝ + ⟪x_dual (τ_f - s), A_cl (x s)⟫_ℝ = 0
      rw [inner_neg_left, ← ContinuousLinearMap.adjoint_inner_left T,
        hx_dual_ode (τ_f - s) h_nonneg, ContinuousLinearMap.adjoint_inner_left A_cl]
      ring
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hint0] at hibp
  have heq : (innerSL ℝ) (u τ_f) (v τ_f) = (innerSL ℝ) (u 0) (v 0) := sub_eq_zero.mp hibp
  change ⟪x_dual (τ_f - τ_f), T (x τ_f)⟫_ℝ = ⟪x_dual (τ_f - 0), T (x 0)⟫_ℝ at heq
  simpa only [sub_self, sub_zero] using heq

private theorem state_feedback_primal_of_dual_lpi {m n n_u n_y : ℕ}
    (T A_cl : RL2 m n →L[ℝ] RL2 m n)
    (hT_inj : Function.Injective T)
    (hTadj_inj : Function.Injective T.adjoint)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    {δ α μ : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hμ : -α < μ)
    (hres : IsUnit (μ • T - A_cl))
    (P : RL2 m n →L[ℝ] RL2 m n)
    (hPsa : P.adjoint = P) (hPcoerc : OpCoercive P δ)
    (hLPI : OpNonpos (A_cl.comp (P.comp T.adjoint) + T.comp (P.comp A_cl.adjoint) +
      (2 * α) • (T.comp (P.comp T.adjoint)))) :
    IsPIEExpStable T A_cl (0 : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n) C α := by
  obtain ⟨S_dual, hS0, hS_norm, hS_orbit⟩ :=
    dual_semigroup_of_lpi T A_cl hT_inj hTadj_inj hδ hα hμ hres P hPsa hPcoerc hLPI
  let R_μ : RL2 m n →L[ℝ] RL2 m n :=
    ((hres.unit⁻¹ : (RL2 m n →L[ℝ] RL2 m n)ˣ) : RL2 m n →L[ℝ] RL2 m n).adjoint
  have hR_left : R_μ.comp (μ • T - A_cl).adjoint = ContinuousLinearMap.id ℝ (RL2 m n) := by
    have hmul : (μ • T - A_cl).comp
        ((hres.unit⁻¹ : (RL2 m n →L[ℝ] RL2 m n)ˣ) : RL2 m n →L[ℝ] RL2 m n) =
        ContinuousLinearMap.id ℝ (RL2 m n) := hres.mul_val_inv
    have hadj := congrArg ContinuousLinearMap.adjoint hmul
    rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at hadj
  let M : ℝ := ‖R_μ‖ * ‖(μ • T - A_cl).adjoint‖ * Real.sqrt (‖P‖ / δ) + 1
  refine ⟨hα, M, by positivity, ?_⟩
  intro x y hsol τ_f hτ_f
  have hrange : ∀ w ∈ Set.range T.adjoint,
      ⟪R_μ w, T (x τ_f)⟫_ℝ = ⟪R_μ (S_dual τ_f w), T (x 0)⟫_ℝ := by
    rintro _ ⟨v₀, rfl⟩
    obtain ⟨dx_dual, hdx_cont, hx_deriv, hx_ode⟩ := hS_orbit v₀
    have hid := dual_pie_inner_identity T A_cl
      (0 : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n) C hτ_f x y hsol
      (fun r => R_μ (S_dual r (T.adjoint v₀))) dx_dual hdx_cont hx_deriv hx_ode
    simpa only [hS0, ContinuousLinearMap.id_apply] using hid
  have hf1 : Continuous (fun w : RL2 m n => ⟪R_μ w, T (x τ_f)⟫_ℝ) :=
    R_μ.continuous.inner continuous_const
  have hf2 : Continuous (fun w : RL2 m n => ⟪R_μ (S_dual τ_f w), T (x 0)⟫_ℝ) :=
    (R_μ.continuous.comp (S_dual τ_f).continuous).inner continuous_const
  have hall : ∀ w : RL2 m n, ⟪R_μ w, T (x τ_f)⟫_ℝ = ⟪R_μ (S_dual τ_f w), T (x 0)⟫_ℝ :=
    congrFun (hf1.ext_on (dense_range_adjoint_of_injective T hT_inj) hf2 hrange)
  set w₀ : RL2 m n := (μ • T - A_cl).adjoint (T (x τ_f))
  have hRw₀ : R_μ w₀ = T (x τ_f) := by
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
      DFunLike.congr_fun hR_left (T (x τ_f))
  have hid₀ : ‖T (x τ_f)‖ ^ 2 = ⟪R_μ (S_dual τ_f w₀), T (x 0)⟫_ℝ := by
    have h := hall w₀
    rwa [hRw₀, real_inner_self_eq_norm_sq] at h
  have hS_bound : ‖S_dual τ_f w₀‖ ≤
      (Real.sqrt (‖P‖ / δ) * Real.exp (-α * τ_f)) * (‖(μ • T - A_cl).adjoint‖ * ‖T (x τ_f)‖) := by
    calc ‖S_dual τ_f w₀‖ ≤ ‖S_dual τ_f‖ * ‖w₀‖ := (S_dual τ_f).le_opNorm w₀
      _ ≤ (Real.sqrt (‖P‖ / δ) * Real.exp (-α * τ_f)) *
            (‖(μ • T - A_cl).adjoint‖ * ‖T (x τ_f)‖) :=
          mul_le_mul (hS_norm τ_f hτ_f) ((μ • T - A_cl).adjoint.le_opNorm (T (x τ_f)))
            (norm_nonneg w₀) (by positivity)
  have hsq : ‖T (x τ_f)‖ ^ 2 ≤ (M * ‖T (x 0)‖ * Real.exp (-α * τ_f)) * ‖T (x τ_f)‖ := by
    have h1 : ‖T (x τ_f)‖ ^ 2 ≤ ‖R_μ‖ * ‖S_dual τ_f w₀‖ * ‖T (x 0)‖ := by
      calc ‖T (x τ_f)‖ ^ 2 = ⟪R_μ (S_dual τ_f w₀), T (x 0)⟫_ℝ := hid₀
        _ ≤ ‖R_μ (S_dual τ_f w₀)‖ * ‖T (x 0)‖ := real_inner_le_norm _ _
        _ ≤ (‖R_μ‖ * ‖S_dual τ_f w₀‖) * ‖T (x 0)‖ :=
            mul_le_mul_of_nonneg_right (R_μ.le_opNorm _) (norm_nonneg _)
    have h2 : ‖R_μ‖ * ‖S_dual τ_f w₀‖ * ‖T (x 0)‖ ≤
        (‖R_μ‖ * ‖(μ • T - A_cl).adjoint‖ * Real.sqrt (‖P‖ / δ) * ‖T (x 0)‖ *
          Real.exp (-α * τ_f)) * ‖T (x τ_f)‖ := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hS_bound (norm_nonneg R_μ)) (norm_nonneg (T (x 0)))
      linarith
    have h3 : ‖R_μ‖ * ‖(μ • T - A_cl).adjoint‖ * Real.sqrt (‖P‖ / δ) ≤ M := by
      dsimp only [M]; linarith
    have h4 : (‖R_μ‖ * ‖(μ • T - A_cl).adjoint‖ * Real.sqrt (‖P‖ / δ) * ‖T (x 0)‖ *
          Real.exp (-α * τ_f)) * ‖T (x τ_f)‖ ≤
        (M * ‖T (x 0)‖ * Real.exp (-α * τ_f)) * ‖T (x τ_f)‖ := by
      have hfac : 0 ≤ ‖T (x 0)‖ * Real.exp (-α * τ_f) * ‖T (x τ_f)‖ := by positivity
      calc (‖R_μ‖ * ‖(μ • T - A_cl).adjoint‖ * Real.sqrt (‖P‖ / δ) * ‖T (x 0)‖ *
            Real.exp (-α * τ_f)) * ‖T (x τ_f)‖
          = (‖R_μ‖ * ‖(μ • T - A_cl).adjoint‖ * Real.sqrt (‖P‖ / δ)) *
            (‖T (x 0)‖ * Real.exp (-α * τ_f) * ‖T (x τ_f)‖) := by ring
        _ ≤ M * (‖T (x 0)‖ * Real.exp (-α * τ_f) * ‖T (x τ_f)‖) :=
            mul_le_mul_of_nonneg_right h3 hfac
        _ = (M * ‖T (x 0)‖ * Real.exp (-α * τ_f)) * ‖T (x τ_f)‖ := by ring
    exact h1.trans (h2.trans h4)
  rcases eq_or_lt_of_le (norm_nonneg (T (x τ_f))) with hzero | hpos
  · rw [← hzero]; positivity
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

/-- State-feedback stabilization LPI for PIEs: given injective 4-PI operator $\mathcal{T}$ with
injective adjoint $\mathcal{T}^*$, a coercive self-adjoint operator $\mathcal{P} = \mathcal{P}^*
\succcurlyeq \delta I$ ($\delta > 0$), $\mathcal{Z}$, and a resolvent point $\mu > -\alpha$ for
the closed-loop pencil $\mu \mathcal{T}\mathcal{P} - (\mathcal{A}\mathcal{P} +
\mathcal{B}\mathcal{Z})$ satisfying the dual synthesis LPI with decay rate $\alpha > 0$,
$\mathcal{P}$ is invertible and both the dual and primal closed-loop PIEs with state-feedback
gain $\mathcal{K} = \mathcal{Z}\mathcal{P}^{-1}$ are exponentially stable with decay rate
$\alpha$. -/
theorem state_feedback_stabilization_lpi {m n n_u n_y : ℕ}
    (T A : RL2 m n →L[ℝ] RL2 m n)
    (B : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n)
    (C : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_y))
    (_hT : IsFourPI T) (_hA : IsFourPI A)
    (_hB : IsFourPI (B.comp (rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap))
    (hT_inj : Function.Injective T)
    (hTadj_inj : Function.Injective T.adjoint)
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (P : RL2 m n →L[ℝ] RL2 m n)
    (Z : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (_hP4 : IsFourPI P)
    (_hZ4 : IsFourPI ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp Z))
    (hPsa : P.adjoint = P) (hPcoerc : OpCoercive P δ)
    (hres : ∃ μ : ℝ, -α < μ ∧ IsUnit (μ • T.comp P - (A.comp P + B.comp Z)))
    (hLPI : OpNonpos (A.comp (P.comp T.adjoint) + T.comp (P.comp A.adjoint) +
      B.comp (Z.comp T.adjoint) + T.comp (Z.adjoint.comp B.adjoint) +
      (2 * α) • (T.comp (P.comp T.adjoint)))) :
    ∃ (P_inv : RL2 m n →L[ℝ] RL2 m n),
      P.comp P_inv = ContinuousLinearMap.id ℝ (RL2 m n) ∧
      P_inv.comp P = ContinuousLinearMap.id ℝ (RL2 m n) ∧
      let K := Z.comp P_inv;
      IsPIEExpStable T.adjoint (A + B.comp K).adjoint
        (0 : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n) C α ∧
      IsPIEExpStable T (A + B.comp K)
        (0 : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n) C α := by
  let P_inv := invCoerciveOp hδ hPsa hPcoerc
  refine ⟨P_inv, comp_invCoerciveOp hδ hPsa hPcoerc, invCoerciveOp_comp hδ hPsa hPcoerc, ?_⟩
  dsimp only
  let K : RL2 m n →L[ℝ] EuclideanSpace ℝ (Fin n_u) := Z.comp P_inv
  have hKP : K.comp P = Z := by
    calc K.comp P = Z.comp (P_inv.comp P) := by rw [ContinuousLinearMap.comp_assoc]
      _ = Z.comp (ContinuousLinearMap.id ℝ (RL2 m n)) := by
            rw [invCoerciveOp_comp]
      _ = Z := ContinuousLinearMap.comp_id Z
  have hZadj : Z.adjoint = P.comp K.adjoint := by
    calc Z.adjoint = (K.comp P).adjoint := by rw [hKP]
      _ = P.adjoint.comp K.adjoint := ContinuousLinearMap.adjoint_comp K P
      _ = P.comp K.adjoint := by rw [hPsa]
  have hdual_lpi : OpNonpos ((A + B.comp K).comp (P.comp T.adjoint) +
      T.comp (P.comp (A + B.comp K).adjoint) +
      (2 * α) • (T.comp (P.comp T.adjoint))) := by
    intro v
    have hv := hLPI v
    have h1 : B.comp (Z.comp T.adjoint) = (B.comp K).comp (P.comp T.adjoint) := by
      rw [← hKP]
      simp only [ContinuousLinearMap.comp_assoc]
    have h2 : T.comp (Z.adjoint.comp B.adjoint) =
        T.comp (P.comp (K.adjoint.comp B.adjoint)) := by
      rw [hZadj]
      simp only [ContinuousLinearMap.comp_assoc]
    rw [h1, h2] at hv
    simp only [map_add, ContinuousLinearMap.adjoint_comp, add_apply,
      ContinuousLinearMap.comp_apply, smul_apply, inner_add_right] at hv ⊢
    linarith
  have hdual_lpi_adj : OpNonpos (((A + B.comp K).adjoint).adjoint.comp (P.comp T.adjoint) +
      (T.adjoint).adjoint.comp (P.comp (A + B.comp K).adjoint) +
      (2 * α) • ((T.adjoint).adjoint.comp (P.comp T.adjoint))) := by
    simpa only [ContinuousLinearMap.adjoint_adjoint] using hdual_lpi
  have hdual_stable : IsPIEExpStable T.adjoint (A + B.comp K).adjoint
      (0 : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m n) C α :=
    lyapunov_pie_stability_of_op T.adjoint (A + B.comp K).adjoint 0 C hδ hα P hPcoerc
      hdual_lpi_adj
  obtain ⟨μ, hμ, hμ_unit⟩ := hres
  have hprod : (μ • T - (A + B.comp K)) * P = μ • T.comp P - (A.comp P + B.comp Z) := by
    ext v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      sub_apply, smul_apply, add_apply]
    rw [show K (P v) = Z v from DFunLike.congr_fun hKP v]
  have hP_unit : IsUnit P := OpCoercive.isUnit_of_selfAdjoint hδ hPsa hPcoerc
  have hres_cl : IsUnit (μ • T - (A + B.comp K)) := by
    have h1 : IsUnit ((μ • T - (A + B.comp K)) * P *
        ((hP_unit.unit⁻¹ : (RL2 m n →L[ℝ] RL2 m n)ˣ) : RL2 m n →L[ℝ] RL2 m n)) :=
      (hprod.symm ▸ hμ_unit).mul hP_unit.unit⁻¹.isUnit
    simpa only [mul_assoc, hP_unit.mul_val_inv, mul_one] using h1
  exact ⟨hdual_stable,
    state_feedback_primal_of_dual_lpi T (A + B.comp K) hT_inj hTadj_inj C hδ hα hμ hres_cl
      P hPsa hPcoerc hdual_lpi⟩

/-- Multi-delay DDE PIE specialization of the state-feedback stabilization LPI: for any
$K$-delay PIE system $\{\mathcal{T}, \mathcal{A}, \mathcal{B}, \mathcal{C}\}$ with positive
delays $\tau_k > 0$, given a coercive self-adjoint 4-PI operator $\mathcal{P} = \mathcal{P}^*
\succcurlyeq \delta I$ ($\delta > 0$) and 4-PI operator $\mathcal{Z}$ satisfying the dual
synthesis LPI with decay rate $\alpha > 0$, $\mathcal{P}$ is invertible and both the dual and
primal closed-loop PIEs with gain $\mathcal{K} = \mathcal{Z}\mathcal{P}^{-1}$ are
exponentially stable with decay rate $\alpha$. -/
theorem pie_state_feedback_stabilization_lpi {K m n_u n_y : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ)
    (Aᵢ : Fin K → Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n_u) ℝ)
    (C : Matrix (Fin n_y) (Fin m) ℝ)
    (Cᵢ : Fin K → Matrix (Fin n_y) (Fin m) ℝ)
    (τ : Fin K → ℝ) (hτ : ∀ k : Fin K, 0 < τ k)
    {δ α : ℝ} (hδ : 0 < δ) (hα : 0 < α)
    (P : RL2 m (m * K) →L[ℝ] RL2 m (m * K))
    (Z : RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin n_u))
    (hP4 : IsFourPI P)
    (hZ4 : IsFourPI ((rl2ZeroEquiv n_u).toLinearIsometry.toContinuousLinearMap.comp Z))
    (hPsa : P.adjoint = P) (hPcoerc : OpCoercive P δ)
    (hLPI : OpNonpos ((pieA A Aᵢ τ).comp (P.comp (pieT K m).adjoint) +
      (pieT K m).comp (P.comp (pieA A Aᵢ τ).adjoint) +
      (pieB K B).comp (Z.comp (pieT K m).adjoint) +
      (pieT K m).comp (Z.adjoint.comp (pieB K B).adjoint) +
      (2 * α) • ((pieT K m).comp (P.comp (pieT K m).adjoint)))) :
    ∃ (P_inv : RL2 m (m * K) →L[ℝ] RL2 m (m * K)),
      P.comp P_inv = ContinuousLinearMap.id ℝ (RL2 m (m * K)) ∧
      P_inv.comp P = ContinuousLinearMap.id ℝ (RL2 m (m * K)) ∧
      let K_op := Z.comp P_inv;
      IsPIEExpStable (pieT K m).adjoint (pieA A Aᵢ τ + (pieB K B).comp K_op).adjoint
        (0 : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m (m * K)) (pieC C Cᵢ) α ∧
      IsPIEExpStable (pieT K m) (pieA A Aᵢ τ + (pieB K B).comp K_op)
        (0 : EuclideanSpace ℝ (Fin n_u) →L[ℝ] RL2 m (m * K)) (pieC C Cᵢ) α := by
  have hB4 : IsFourPI ((pieB K B).comp
      (rl2ZeroEquiv n_u).symm.toLinearIsometry.toContinuousLinearMap) := by
    refine ⟨pieBParams K B, ?_⟩
    ext1 v
    rw [pieB_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact congrArg (pieBParams K B).toCLM ((rl2ZeroEquiv n_u).apply_symm_apply v).symm
  let P_inv := invCoerciveOp hδ hPsa hPcoerc
  let K_op : RL2 m (m * K) →L[ℝ] EuclideanSpace ℝ (Fin n_u) := Z.comp P_inv
  have hKP : K_op.comp P = Z := by
    calc K_op.comp P = Z.comp (P_inv.comp P) := by rw [ContinuousLinearMap.comp_assoc]
      _ = Z.comp (ContinuousLinearMap.id ℝ (RL2 m (m * K))) := by
            rw [invCoerciveOp_comp]
      _ = Z := ContinuousLinearMap.comp_id Z
  obtain ⟨μ, hμ_pos, hμ_unit⟩ := exists_isUnit_piePencil A Aᵢ B τ hτ K_op
  have hP_unit : IsUnit P := OpCoercive.isUnit_of_selfAdjoint hδ hPsa hPcoerc
  have hres : ∃ μ : ℝ, -α < μ ∧
      IsUnit (μ • (pieT K m).comp P - ((pieA A Aᵢ τ).comp P + (pieB K B).comp Z)) := by
    refine ⟨μ, by linarith, ?_⟩
    have hprod : (μ • pieT K m - (pieA A Aᵢ τ + (pieB K B).comp K_op)) * P =
        μ • (pieT K m).comp P - ((pieA A Aᵢ τ).comp P + (pieB K B).comp Z) := by
      ext v
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        sub_apply, smul_apply, add_apply]
      rw [show K_op (P v) = Z v from DFunLike.congr_fun hKP v]
    exact hprod ▸ hμ_unit.mul hP_unit
  exact state_feedback_stabilization_lpi (pieT K m) (pieA A Aᵢ τ) (pieB K B) (pieC C Cᵢ)
    (isFourPI_pieT K m) (isFourPI_pieA A Aᵢ τ) hB4
    (pieT_injective K m) (pieT_adjoint_injective K m)
    hδ hα P Z hP4 hZ4 hPsa hPcoerc hres hLPI

end

end Papers.arxiv_2605_16631
