module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sucheol Lee, Donghwan Kim, "Accelerated
   Algorithms for Stochastic Monotone Inclusions with Fixed Queries", arXiv:2609.35631,
   https://arxiv.org/abs/2609.35631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.WaldIdentity
public import Papers.arxiv_2609_35631.ProblemSetting

import PaperLib.Optimization.MonotoneOperator.Perturbation
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# RRSEG Core: Regularization, One-Step Contraction, Recentering, and Schedule-Free Bounds

Formalization under standard Lean axioms of the schedule-free core analysis of Recentered
Regularized Stochastic Extragradient (RRSEG) from *Accelerated Algorithms for Stochastic Monotone
Inclusions with Fixed Queries* (`arXiv:2609.35631`):
1. Regularized operator `regOp`, unique zero `regZero`, selection `regSelection`, and regularity.
2. One-step stochastic FBF contraction (`fbfMid`, `fbfNext`, `condExp_fbfNext_sub_sq_ae_le`,
   `fbf_one_step_contraction`).
3. RRSEG recursion (`rrsegA`, `rrsegState`, `rrsegZ`, `rrsegC`, `rrsegY`, `rrsegRoot`,
   `rrsegSelection`, `rrsegRecenterG`) and recentering identities.
4. Schedule-free recentering, residual, and forward-backward displacement bounds.

## Source correspondence

Anchored to `sections/rrseg_fbf_main.tex` (lines 1–108) and
`appendices/rrseg_fbf_proof.tex` (lines 1–314):
- Regularized inclusion $H_k$ / unique zero $r_k$: `regOp`, `regZero`, `regSelection`.
- `\label{rr:lem:fbf-clean}`: `fbfMid`, `fbfNext`, `fbf_one_step_contraction`.
- `\label{rr:eq:rrseg}`: `rrsegA`, `rrsegState`, `rrsegZ`, `rrsegC`, `rrsegY`.
- `\label{rr:lem:transport}`: `norm_rrsegZ_succ_sub_rrsegRoot_succ_le`,
  `norm_rrsegRoot_succ_sub_rrsegRoot_le`, `norm_rrsegRecenterG_succ_sub_le`.
- `\label{rr:prop:schedule-free}`: `residual_rrsegRoot_le`,
  `sqrt_integral_residual_rrsegRoot_sq_le`.
- `\label{rr:lem:fb-displacement}`: `mul_norm_sub_fb_le`, `mul_sqrt_integral_sub_fb_sq_le`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2609_35631

/-! ### 1. Regularized Operator and Unique Zero Existence -/

section RegularizedOperator

section RegOpDef

variable {H : Type*} [Add H] [Sub H] [SMul ℝ H]

/-- Regularized single-valued operator $H(z) := F(z) + a (z - c)$. -/
def regOp (F : H → H) (a : ℝ) (c z : H) : H := F z + a • (z - c)

/-- Definitional unfolding of `regOp`. -/
theorem regOp_def (F : H → H) (a : ℝ) (c : H) :
    regOp F a c = fun z ↦ F z + a • (z - c) := rfl

/-- Pointwise evaluation formula for `regOp`. -/
@[simp, grind =]
theorem regOp_apply (F : H → H) (a : ℝ) (c z : H) :
    regOp F a c z = F z + a • (z - c) := rfl

end RegOpDef

section RegOpProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $F$ is monotone, then `regOp F a c` is $a$-strongly monotone. -/
theorem isStronglyMonotoneOperator_regOp {F : H → H} (hF : IsMonotoneOperator F)
    (a : ℝ) (c : H) : IsStronglyMonotoneOperator a (regOp F a c) := by
  intro x y
  have hsub : regOp F a c x - regOp F a c y = (F x - F y) + a • (x - y) := by
    simp only [regOp_apply, smul_sub]; abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith [hF x y]

/-- If $F$ is $L$-Lipschitz ($L \ge 0$) and $a \ge 0$, then `regOp F a c` is $(L + a)$-Lipschitz.
-/
theorem lipschitzWith_regOp {F : H → H} {L a : ℝ} (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hF : LipschitzWith L.toNNReal F) (c : H) :
    LipschitzWith (L + a).toNNReal (regOp F a c) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal (L + a) (add_nonneg hL ha), dist_eq_norm, dist_eq_norm]
  have hsub : regOp F a c x - regOp F a c y = (F x - F y) + a • (x - y) := by
    simp only [regOp_apply, smul_sub]; abel
  have hF_le := hF.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL] at hF_le
  have htri : ‖F x - F y + a • (x - y)‖ ≤ ‖F x - F y‖ + a * ‖x - y‖ := by
    simpa [norm_smul, Real.norm_of_nonneg ha] using norm_add_le (F x - F y) (a • (x - y))
  rw [hsub]; linarith [show L * ‖x - y‖ + a * ‖x - y‖ = (L + a) * ‖x - y‖ by ring]

/-- If $F$ is monotone and $A$ is monotone, then `inclusionOp (regOp F a c) A` is set-valued
$a$-strongly monotone. -/
theorem isSetStronglyMonotone_inclusionOp_regOp {F : H → H} {A : H → Set H}
    (hF : IsMonotoneOperator F) (hA : MonotoneOperator.IsSetMonotone A) (a : ℝ) (c : H) :
    MonotoneOperator.IsSetStronglyMonotone a (inclusionOp (regOp F a c) A) := by
  intro x y u v hu hv
  rw [mem_inclusionOp_iff] at hu hv
  obtain ⟨hx, hx_mem, rfl⟩ := hu; obtain ⟨hy, hy_mem, rfl⟩ := hv
  have hsub : (regOp F a c x + hx) - (regOp F a c y + hy) =
      (regOp F a c x - regOp F a c y) + (hx - hy) := by abel
  have h1 := isStronglyMonotoneOperator_regOp hF a c x y
  rw [real_inner_comm] at h1
  rw [hsub, inner_add_right]; linarith [h1, hA hx_mem hy_mem]

/-- If $F$ is monotone and $L$-Lipschitz ($L \ge 0$), $A$ is maximally monotone, and $a \ge 0$,
then `inclusionOp (regOp F a c) A` is maximally monotone. -/
theorem isMaximalMonotone_inclusionOp_regOp [CompleteSpace H] {F : H → H} {A : H → Set H}
    {L a : ℝ} (hF_mono : IsMonotoneOperator F) (hL : 0 ≤ L)
    (hF_lip : LipschitzWith L.toNNReal F) (hA : MonotoneOperator.IsMaximalMonotone A)
    (ha : 0 ≤ a) (c : H) :
    MonotoneOperator.IsMaximalMonotone (inclusionOp (regOp F a c) A) := by
  rw [inclusionOp_def, MonotoneOperator.opAdd_comm]
  exact hA.add_ofFun_of_lipschitzWith
    ((isStronglyMonotoneOperator_regOp hF_mono a c).isMonotoneOperator ha)
    (lipschitzWith_regOp hL ha hF_lip c)

end RegOpProperties

section RegZeroAndSelection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The unique zero $r$ of $A + F + a(I - c)$, given explicitly as the resolvent
$J_{a^{-1}(F + A)}(c)$. -/
noncomputable def regZero (F : H → H) (A : H → Set H) (a : ℝ) (c : H) : H :=
  MonotoneOperator.resolvent (inclusionOp F A) a⁻¹ c

/-- Definitional unfolding of `regZero`. -/
theorem regZero_def (F : H → H) (A : H → Set H) (a : ℝ) (c : H) :
    regZero F A a c = MonotoneOperator.resolvent (inclusionOp F A) a⁻¹ c := rfl

/-- Explicit selection $h := -F(r) - a(r - c) \in A(r)$ satisfying $F(r) + h + a(r - c) = 0$. -/
noncomputable def regSelection (F : H → H) (A : H → Set H) (a : ℝ) (c : H) : H :=
  -F (regZero F A a c) - a • (regZero F A a c - c)

/-- Definitional unfolding of `regSelection`. -/
theorem regSelection_def (F : H → H) (A : H → Set H) (a : ℝ) (c : H) :
    regSelection F A a c = -F (regZero F A a c) - a • (regZero F A a c - c) := rfl

/-- The explicit selection `regSelection F A a c` satisfies $F(r) + h + a(r - c) = 0$. -/
theorem regOp_regZero_add_regSelection (F : H → H) (A : H → Set H) (a : ℝ) (c : H) :
    regOp F a c (regZero F A a c) + regSelection F A a c = 0 := by
  simp only [regOp_apply, regSelection_def]; abel

/-- Any $h$ with `regOp F a c r + h = 0` at $r = \mathrm{regZero}\,F\,A\,a\,c$ equals
`regSelection F A a c`. -/
theorem eq_regSelection_of_add_eq_zero {F : H → H} {A : H → Set H} {a : ℝ} {c h : H}
    (hadd : regOp F a c (regZero F A a c) + h = 0) : h = regSelection F A a c := by
  rw [regSelection_def]; rw [regOp_apply] at hadd
  have hneg := eq_neg_of_add_eq_zero_right hadd; rw [neg_add] at hneg; rwa [sub_eq_add_neg]

variable [CompleteSpace H]

private lemma isMaximalMonotone_inclusionOp_of_lip {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) :
    MonotoneOperator.IsMaximalMonotone (inclusionOp F A) := by
  rw [inclusionOp_def, MonotoneOperator.opAdd_comm]
  exact hA.add_ofFun_of_lipschitzWith hF_mono hF_lip

/-- Characterization of zeros of `inclusionOp (regOp F a c) A` for $a > 0$. -/
theorem mem_zeroSet_inclusionOp_regOp_iff_eq_regZero {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {a : ℝ} (ha : 0 < a) (c r : H) :
    r ∈ MonotoneOperator.zeroSet (inclusionOp (regOp F a c) A) ↔ r = regZero F A a c := by
  have hFA := isMaximalMonotone_inclusionOp_of_lip hF_mono hF_lip hA
  rw [mem_zeroSet_inclusionOp_iff, regZero_def, hFA.eq_resolvent_iff (inv_pos.mpr ha)]
  simp only [mem_inclusionOp_iff, regOp_apply]
  constructor
  · rintro ⟨h, hh, hadd⟩; refine ⟨F r + h, ⟨h, hh, rfl⟩, ?_⟩
    have h1 : a • r + (F r + h) = a • c := by
      calc
        a • r + (F r + h) = (F r + a • (r - c) + h) + a • c := by rw [smul_sub]; abel
        _ = a • c := by rw [hadd, zero_add]
    have h2 := congrArg (fun v : H ↦ a⁻¹ • v) h1
    rwa [smul_add, inv_smul_smul₀ ha.ne', inv_smul_smul₀ ha.ne'] at h2
  · rintro ⟨u, ⟨h, hh, rfl⟩, hu⟩; refine ⟨h, hh, ?_⟩
    have h1 := congrArg (fun v : H ↦ a • v) hu
    rw [smul_add, smul_inv_smul₀ ha.ne'] at h1
    calc
      F r + a • (r - c) + h = (a • r + (F r + h)) - a • c := by rw [smul_sub]; abel
      _ = 0 := by rw [h1, sub_self]

/-- Unique zero existence for the regularized inclusion $A + H_k$ when $a > 0$. -/
theorem existsUnique_mem_zeroSet_regOp {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {a : ℝ} (ha : 0 < a) (c : H) :
    ∃! r : H, r ∈ MonotoneOperator.zeroSet (inclusionOp (regOp F a c) A) :=
  ⟨regZero F A a c,
    (mem_zeroSet_inclusionOp_regOp_iff_eq_regZero hF_mono hF_lip hA ha c _).mpr rfl,
    fun r hr ↦ (mem_zeroSet_inclusionOp_regOp_iff_eq_regZero hF_mono hF_lip hA ha c r).mp hr⟩

/-- Membership `regZero F A a c ∈ zeroSet (inclusionOp (regOp F a c) A)`. -/
theorem regZero_mem_zeroSet {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {a : ℝ} (ha : 0 < a) (c : H) :
    regZero F A a c ∈ MonotoneOperator.zeroSet (inclusionOp (regOp F a c) A) :=
  (mem_zeroSet_inclusionOp_regOp_iff_eq_regZero hF_mono hF_lip hA ha c _).mpr rfl

/-- The explicit selection `regSelection F A a c` belongs to $A(\mathrm{regZero}\,F\,A\,a\,c)$. -/
theorem regSelection_mem {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {a : ℝ} (ha : 0 < a) (c : H) :
    regSelection F A a c ∈ A (regZero F A a c) := by
  have hz := regZero_mem_zeroSet hF_mono hF_lip hA ha c
  rw [mem_zeroSet_inclusionOp_iff] at hz; obtain ⟨h, hh, hadd⟩ := hz
  rwa [← eq_regSelection_of_add_eq_zero hadd]

/-- The regularized zero map $c \mapsto \mathrm{regZero}\,F\,A\,a\,c$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_regZero {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {a : ℝ} (ha : 0 < a) :
    LipschitzWith 1 (regZero F A a) :=
  ((isMaximalMonotone_inclusionOp_of_lip hF_mono hF_lip hA).isFirmlyNonexpansive_resolvent
    (inv_pos.mpr ha)).lipschitzWith_one

/-- Continuity of $c \mapsto \mathrm{regZero}\,F\,A\,a\,c$ for $a > 0$. -/
theorem continuous_regZero {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {a : ℝ} (ha : 0 < a) :
    Continuous (regZero F A a) :=
  (lipschitzWith_one_regZero hF_mono hF_lip hA ha).continuous

/-- Continuity of $c \mapsto \mathrm{regSelection}\,F\,A\,a\,c$ for $a > 0$. -/
theorem continuous_regSelection {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {a : ℝ} (ha : 0 < a) :
    Continuous (regSelection F A a) := by
  have hr := continuous_regZero hF_mono hF_lip hA ha
  exact (hF_lip.continuous.comp hr).neg.sub ((hr.sub continuous_id).const_smul a)

end RegZeroAndSelection

end RegularizedOperator

/-! ### 2. One-Step Stochastic Forward-Backward-Forward Contraction -/

section OneStepFBF

section FBFDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward-backward midpoint $y := J_{\eta A}(x - \eta (B(x) + \varepsilon))$. -/
noncomputable def fbfMid (A : H → Set H) (B : H → H) (η : ℝ) (x ε : H) : H :=
  MonotoneOperator.resolvent A η (x - η • (B x + ε))

/-- Definitional unfolding of `fbfMid`. -/
theorem fbfMid_def (A : H → Set H) (B : H → H) (η : ℝ) (x ε : H) :
    fbfMid A B η x ε = MonotoneOperator.resolvent A η (x - η • (B x + ε)) := rfl

/-- Pointwise evaluation formula for `fbfMid`. -/
@[simp, grind =]
theorem fbfMid_apply (A : H → Set H) (B : H → H) (η : ℝ) (x ε : H) :
    fbfMid A B η x ε = MonotoneOperator.resolvent A η (x - η • (B x + ε)) := rfl

/-- Forward-backward-forward update $x^+ := y - \eta (B(y) + \zeta - B(x) - \varepsilon)$. -/
noncomputable def fbfNext (A : H → Set H) (B : H → H) (η : ℝ) (x ε ζ : H) : H :=
  let y := fbfMid A B η x ε
  y - η • (B y + ζ - B x - ε)

/-- Definitional unfolding of `fbfNext`. -/
theorem fbfNext_def (A : H → Set H) (B : H → H) (η : ℝ) (x ε ζ : H) :
    fbfNext A B η x ε ζ =
      let y := fbfMid A B η x ε
      y - η • (B y + ζ - B x - ε) := rfl

/-- Pointwise evaluation formula for `fbfNext`. -/
@[simp, grind =]
theorem fbfNext_apply (A : H → Set H) (B : H → H) (η : ℝ) (x ε ζ : H) :
    fbfNext A B η x ε ζ =
      fbfMid A B η x ε - η • (B (fbfMid A B η x ε) + ζ - B x - ε) := rfl

end FBFDefs

section FBFPathwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma fbfMid_sub_resolvent_mem {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {η : ℝ} (hη : 0 < η) (x ε : H) :
    η⁻¹ • (x - fbfMid A B η x ε) - B x - ε ∈ A (fbfMid A B η x ε) := by
  have hmem := hA.sub_resolvent_mem hη (x - η • (B x + ε))
  rw [← fbfMid_apply (A := A) (B := B) (η := η) (x := x) (ε := ε)] at hmem
  have heq : η⁻¹ • (x - η • (B x + ε) - fbfMid A B η x ε) =
      η⁻¹ • (x - fbfMid A B η x ε) - B x - ε := by
    rw [show x - η • (B x + ε) - fbfMid A B η x ε = (x - fbfMid A B η x ε) - η • (B x + ε) by
      abel, smul_sub, inv_smul_smul₀ hη.ne']
    abel
  rwa [heq] at hmem

private lemma fbfMid_sub_norm_le {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {M η : ℝ} (hM : 0 ≤ M) (hB_lip : LipschitzWith M.toNNReal B)
    (hη : 0 < η) {r : H} (hr : r ∈ MonotoneOperator.zeroSet (inclusionOp B A)) (x ε : H) :
    ‖fbfMid A B η x ε - r‖ ≤ (1 + η * M) * ‖x - r‖ + η * ‖ε‖ := by
  rw [mem_zeroSet_inclusionOp_iff] at hr
  obtain ⟨hr_mem, hA_mem, hadd⟩ := hr
  have hr_eq : r = MonotoneOperator.resolvent A η (r - η • B r) := by
    rw [hA.eq_resolvent_iff hη]
    refine ⟨hr_mem, hA_mem, ?_⟩
    rw [show hr_mem = -B r from eq_neg_of_add_eq_zero_right hadd, smul_neg]
    abel
  have hres := (hA.isFirmlyNonexpansive_resolvent hη).lipschitzWith_one.dist_le_mul
    (x - η • (B x + ε)) (r - η • B r)
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hres
  rw [← fbfMid_apply (A := A) (B := B), ← hr_eq] at hres
  have hB_le : ‖B x - B r‖ ≤ M * ‖x - r‖ := by
    have h := hB_lip.dist_le_mul x r
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM] at h
  have hsub : (x - η • (B x + ε)) - (r - η • B r) = (x - r) - η • (B x - B r) - η • ε := by
    rw [smul_add, smul_sub]; abel
  rw [hsub] at hres
  have htri1 := norm_sub_le ((x - r) - η • (B x - B r)) (η • ε)
  have htri2 := norm_sub_le (x - r) (η • (B x - B r))
  simp only [norm_smul, Real.norm_of_nonneg hη.le] at htri1 htri2
  have hηB : η * ‖B x - B r‖ ≤ η * (M * ‖x - r‖) := mul_le_mul_of_nonneg_left hB_le hη.le
  linarith

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma young_split_sq_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (η : ℝ)
    (u v x_diff : H) (hv : ‖v‖ ≤ (t / η) * ‖x_diff‖) (hη : 0 < η) :
    η ^ 2 * ‖u + v‖ ^ 2 ≤ (η ^ 2 / (1 - t)) * ‖u‖ ^ 2 + t * ‖x_diff‖ ^ 2 := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have htri : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hvz : v = 0 := norm_le_zero_iff.mp (by simpa using hv)
    simp [hvz]
  · have hyoung : t * (1 - t) * (‖u‖ + ‖v‖) ^ 2 ≤ t * ‖u‖ ^ 2 + (1 - t) * ‖v‖ ^ 2 := by
      nlinarith [sq_nonneg (t * ‖u‖ - (1 - t) * ‖v‖)]
    have hdiv : (‖u‖ + ‖v‖) ^ 2 ≤ (1 / (1 - t)) * ‖u‖ ^ 2 + (1 / t) * ‖v‖ ^ 2 := by
      have hle := (le_div_iff₀' (mul_pos ht_pos h1t)).mpr hyoung
      refine hle.trans_eq ?_; field_simp [ht_pos.ne', h1t.ne']
    have hv2 : ‖v‖ ^ 2 ≤ (t / η) ^ 2 * ‖x_diff‖ ^ 2 := by
      have hnn : 0 ≤ (t / η) * ‖x_diff‖ := mul_nonneg (div_nonneg ht0 hη.le) (norm_nonneg _)
      nlinarith [norm_nonneg v]
    have hv_sq : η ^ 2 * ((1 / t) * ‖v‖ ^ 2) ≤ t * ‖x_diff‖ ^ 2 := by
      calc
        η ^ 2 * ((1 / t) * ‖v‖ ^ 2) ≤ η ^ 2 * ((1 / t) * ((t / η) ^ 2 * ‖x_diff‖ ^ 2)) := by
            gcongr
        _ = t * ‖x_diff‖ ^ 2 := by field_simp [hη.ne', ht_pos.ne']
    have h1 := mul_le_mul_of_nonneg_left (htri.trans hdiv) (sq_nonneg η)
    have h2 : η ^ 2 * ((1 / (1 - t)) * ‖u‖ ^ 2 + (1 / t) * ‖v‖ ^ 2) =
        (η ^ 2 / (1 - t)) * ‖u‖ ^ 2 + η ^ 2 * ((1 / t) * ‖v‖ ^ 2) := by ring
    linarith

omit [CompleteSpace H] in
private lemma fbf_quadratic_step_nonneg {μ M η : ℝ} (hμ : 0 ≤ μ) (h2μM : 2 * μ ≤ M)
    (hη : 0 < η) (hηM : η * M ≤ 1 / 3) (dx dy : H) :
    (4 / 3) * (η * μ) * ‖dx‖ ^ 2 ≤ 2 * (η * μ) * ‖dx - dy‖ ^ 2 + (1 - η * M) * ‖dy‖ ^ 2 := by
  set t := η * M; set s := η * μ
  have hs0 : 0 ≤ s := mul_nonneg hη.le hμ
  have h2st : 2 * s ≤ t := by dsimp [s, t]; nlinarith
  have hD_pos : 0 < 1 - t + 2 * s := by linarith
  have hrem_nonneg : 0 ≤ 1 - t - 4 * s := by linarith
  let α : ℝ := 2 * s / (1 - t + 2 * s)
  have hsq_term : 0 ≤ (1 - t + 2 * s) * ‖dy - α • dx‖ ^ 2 := mul_nonneg hD_pos.le (sq_nonneg _)
  have h0 : ‖dy - α • dx‖ ^ 2 = ‖dy‖ ^ 2 - 2 * (α * ⟪dx, dy⟫_ℝ) + α ^ 2 * ‖dx‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm dy dx]
  have h1 : (1 - t + 2 * s) * α = 2 * s := by dsimp [α]; field_simp [hD_pos.ne']
  have h2 : (1 - t + 2 * s) * α ^ 2 = 4 * s ^ 2 / (1 - t + 2 * s) := by
    dsimp [α]; field_simp [hD_pos.ne']; ring
  rw [h0, show (1 - t + 2 * s) * (‖dy‖ ^ 2 - 2 * (α * ⟪dx, dy⟫_ℝ) + α ^ 2 * ‖dx‖ ^ 2) =
      (1 - t + 2 * s) * ‖dy‖ ^ 2 - 4 * s * ⟪dx, dy⟫_ℝ +
        (4 * s ^ 2 / (1 - t + 2 * s)) * ‖dx‖ ^ 2 by
      calc _ = (1 - t + 2 * s) * ‖dy‖ ^ 2 - 2 * ((1 - t + 2 * s) * α) * ⟪dx, dy⟫_ℝ +
              ((1 - t + 2 * s) * α ^ 2) * ‖dx‖ ^ 2 := by ring
        _ = _ := by rw [h1, h2]; ring] at hsq_term
  have hcoef : 0 ≤ (2 * s * (1 - t - 4 * s) / (3 * (1 - t + 2 * s))) * ‖dx‖ ^ 2 := by positivity
  have hsum_eq : 2 * s * (‖dx‖ ^ 2 - 2 * ⟪dx, dy⟫_ℝ + ‖dy‖ ^ 2) + (1 - t) * ‖dy‖ ^ 2 -
      (4 / 3) * s * ‖dx‖ ^ 2 =
      ((1 - t + 2 * s) * ‖dy‖ ^ 2 - 4 * s * ⟪dx, dy⟫_ℝ +
        (4 * s ^ 2 / (1 - t + 2 * s)) * ‖dx‖ ^ 2) +
        (2 * s * (1 - t - 4 * s) / (3 * (1 - t + 2 * s))) * ‖dx‖ ^ 2 := by
    field_simp [hD_pos.ne']; ring
  dsimp only [t, s] at hsq_term hcoef hsum_eq; rw [norm_sub_sq_real]; linarith

private lemma fbfNext_deterministic_part_sq_le {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {B : H → H} {μ M η : ℝ}
    (hμ : 0 ≤ μ) (hB_strong : IsStronglyMonotoneOperator μ B)
    (hB_lip : LipschitzWith M.toNNReal B) (h2μM : 2 * μ ≤ M)
    (hη : 0 < η) (hηM : η * M ≤ 1 / 3)
    {r : H} (hr : r ∈ MonotoneOperator.zeroSet (inclusionOp B A)) (x ε : H) :
    let y := fbfMid A B η x ε
    let v := η⁻¹ • (x - y) - B x - ε + B y
    ‖x - r - η • v‖ ^ 2 ≤
      (1 - (4 / 3) * η * μ) * ‖x - r‖ ^ 2 + (η ^ 2 / (1 - η * M)) * ‖ε‖ ^ 2 := by
  intro y v
  have hM : 0 ≤ M := by linarith
  have h_hy : η⁻¹ • (x - y) - B x - ε ∈ A y := fbfMid_sub_resolvent_mem hA hη x ε
  obtain ⟨hr_mem, hA_mem, hadd⟩ := (mem_zeroSet_inclusionOp_iff).mp hr
  have hmono_A := hA.isSetMonotone h_hy hA_mem
  have hr_neg : hr_mem = -B r := eq_neg_of_add_eq_zero_right hadd
  have hv_mono : μ * ‖y - r‖ ^ 2 ≤ ⟪v, y - r⟫_ℝ := by
    have hB_yr := hB_strong y r
    have hA_yr : 0 ≤ ⟪η⁻¹ • (x - y) - B x - ε + B r, y - r⟫_ℝ := by
      rw [real_inner_comm, hr_neg, sub_neg_eq_add] at hmono_A; exact hmono_A
    rw [show v = (η⁻¹ • (x - y) - B x - ε + B r) + (B y - B r) by dsimp [v]; abel,
      inner_add_left]; linarith
  have h_yr_scaled : 2 * (η * μ) * ‖y - r‖ ^ 2 ≤ 2 * η * ⟪v, y - r⟫_ℝ := by
    nlinarith [mul_le_mul_of_nonneg_left hv_mono (by positivity : 0 ≤ 2 * η)]
  have hxy_id : -2 * η * ⟪v, x - y⟫_ℝ + η ^ 2 * ‖v‖ ^ 2 =
      -‖x - y‖ ^ 2 + η ^ 2 * ‖ε + (B x - B y)‖ ^ 2 := by
    have hdiff : (x - y) - η • v = η • (ε + (B x - B y)) := by
      dsimp [v]; simp only [smul_add, smul_sub, smul_inv_smul₀ hη.ne']; abel
    have hns := norm_sub_sq_real (x - y) (η • v)
    rw [hdiff, norm_smul, mul_pow, Real.norm_of_nonneg hη.le, norm_smul, Real.norm_of_nonneg hη.le,
      mul_pow, real_inner_smul_right, real_inner_comm] at hns; linarith
  have hB_xy : ‖B x - B y‖ ≤ (η * M / η) * ‖x - y‖ := by
    have h := hB_lip.dist_le_mul x y
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM] at h
    rwa [mul_div_cancel_left₀ M hη.ne']
  have hyoung :=
    young_split_sq_le (mul_nonneg hη.le hM) (by linarith) η ε (B x - B y) (x - y) hB_xy hη
  have hexp : ‖x - r - η • v‖ ^ 2 = ‖x - r‖ ^ 2 - 2 * η * ⟪v, x - r⟫_ℝ + η ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_of_nonneg hη.le, mul_pow]; ring
  have hsplit_inner : ⟪v, x - r⟫_ℝ = ⟪v, y - r⟫_ℝ + ⟪v, x - y⟫_ℝ := by
    rw [← inner_add_right, show (y - r) + (x - y) = x - r by abel]
  have hquad := fbf_quadratic_step_nonneg hμ h2μM hη hηM (x - r) (x - y)
  rw [show (x - r) - (x - y) = y - r by abel] at hquad
  have hexp2 : ‖x - r - η • v‖ ^ 2 =
      ‖x - r‖ ^ 2 - 2 * η * ⟪v, y - r⟫_ℝ + (-2 * η * ⟪v, x - y⟫_ℝ + η ^ 2 * ‖v‖ ^ 2) := by
    rw [hexp, hsplit_inner]; ring
  have hcoef : (1 - (4 / 3) * η * μ) * ‖x - r‖ ^ 2 =
      ‖x - r‖ ^ 2 - (4 / 3) * (η * μ) * ‖x - r‖ ^ 2 := by ring
  have hxy_cancel : (1 - η * M) * ‖x - y‖ ^ 2 + η * M * ‖x - y‖ ^ 2 = ‖x - y‖ ^ 2 := by ring
  linarith

end FBFPathwise

section FBFExpectation

/-- Strong measurability of `fbfMid` at iteration filtrations. -/
theorem stronglyMeasurable_fbfMid {Ω H : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A) {B : Ω → H → H} {η : ℝ}
    (hη : 0 < η) {x ε : Ω → H} (hx : StronglyMeasurable[m] x)
    (hBx : StronglyMeasurable[m] (fun ω ↦ B ω (x ω))) (hε : StronglyMeasurable[m] ε) :
    StronglyMeasurable[m] (fun ω ↦ fbfMid A (B ω) η (x ω) (ε ω)) :=
  (hA.isFirmlyNonexpansive_resolvent hη).lipschitzWith_one.continuous.comp_stronglyMeasurable
    (hx.sub ((hBx.add hε).const_smul η))

variable {Ω H : Type*} {m₀ m₁ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [IsProbabilityMeasure P] in
/-- $L^2(P)$ integrability of `fbfNext - r` from $L^2(P)$ integrability of `x - r`, `ε`, and `ζ`.
-/
theorem memLp_fbfNext_sub {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {A : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) {B : Ω → H → H} {M η : ℝ} (hM : 0 ≤ M)
    (hB_lip : ∀ ω, LipschitzWith M.toNNReal (B ω)) (hη : 0 < η) {x r ε ζ : Ω → H}
    (hx : StronglyMeasurable[m] x) (hr : StronglyMeasurable[m] r)
    (hBx : StronglyMeasurable[m] (fun ω ↦ B ω (x ω))) (hε : StronglyMeasurable[mΩ] ε)
    (hBy : StronglyMeasurable[mΩ] (fun ω ↦ B ω (fbfMid A (B ω) η (x ω) (ε ω))))
    (hζ : StronglyMeasurable[mΩ] ζ)
    (hr_zero : ∀ ω, r ω ∈ MonotoneOperator.zeroSet (inclusionOp (B ω) A))
    (hxr_lp : MemLp (fun ω ↦ x ω - r ω) 2 P) (hε_lp : MemLp ε 2 P) (hζ_lp : MemLp ζ 2 P) :
    MemLp (fun ω ↦ fbfNext A (B ω) η (x ω) (ε ω) (ζ ω) - r ω) 2 P := by
  have hy_sm := stronglyMeasurable_fbfMid hA hη (hx.mono hm) (hBx.mono hm) hε
  have hnext_sub_sm :
      StronglyMeasurable[mΩ] (fun ω ↦ fbfNext A (B ω) η (x ω) (ε ω) (ζ ω) - r ω) :=
    (hy_sm.sub (((((hBy.add hζ).sub (hBx.mono hm)).sub hε)).const_smul η)).sub (hr.mono hm)
  let g : Ω → ℝ := fun ω ↦ (1 + η * M) * (1 + η * M) * ‖x ω - r ω‖ +
    (1 + η * M) * ‖x ω - r ω‖ + (2 * η + η ^ 2 * M) * ‖ε ω‖ + η * ‖ζ ω‖
  have hg_lp : MemLp g 2 P :=
    (((hxr_lp.norm.const_mul _).add (hxr_lp.norm.const_mul _)).add
      (hε_lp.norm.const_mul _)).add (hζ_lp.norm.const_mul _)
  refine MemLp.mono' hg_lp hnext_sub_sm.aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
  set y := fbfMid A (B ω) η (x ω) (ε ω)
  have hyr : ‖y - r ω‖ ≤ (1 + η * M) * ‖x ω - r ω‖ + η * ‖ε ω‖ :=
    fbfMid_sub_norm_le hA hM (hB_lip ω) hη (hr_zero ω) (x ω) (ε ω)
  have hxy : ‖y - x ω‖ ≤ (2 + η * M) * ‖x ω - r ω‖ + η * ‖ε ω‖ := by
    have htri := norm_sub_le (y - r ω) (x ω - r ω)
    rw [show (y - r ω) - (x ω - r ω) = y - x ω by abel] at htri; linarith
  have hB_le : ‖B ω y - B ω (x ω)‖ ≤ M * ‖y - x ω‖ := by
    have h := (hB_lip ω).dist_le_mul y (x ω)
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM] at h
  rw [show fbfNext A (B ω) η (x ω) (ε ω) (ζ ω) - r ω =
      (y - r ω) - η • (B ω y - B ω (x ω)) - η • ζ ω + η • ε ω by
    rw [fbfNext_apply]; dsimp only [y]; simp only [smul_add, smul_sub]; abel]
  have htri1 := norm_add_le ((y - r ω) - η • (B ω y - B ω (x ω)) - η • ζ ω) (η • ε ω)
  have htri2 := norm_sub_le ((y - r ω) - η • (B ω y - B ω (x ω))) (η • ζ ω)
  have htri3 := norm_sub_le (y - r ω) (η • (B ω y - B ω (x ω)))
  simp only [norm_smul, Real.norm_of_nonneg hη.le] at htri1 htri2 htri3
  have h2 : η * ‖B ω y - B ω (x ω)‖ ≤ η * M * ((2 + η * M) * ‖x ω - r ω‖ + η * ‖ε ω‖) :=
    (mul_le_mul_of_nonneg_left (hB_le.trans (mul_le_mul_of_nonneg_left hxy hM)) hη.le).trans_eq
      (by ring)
  dsimp [g]; nlinarith [norm_nonneg (x ω - r ω), norm_nonneg (ε ω), norm_nonneg (ζ ω)]

omit [IsProbabilityMeasure P] [CompleteSpace H] in
private lemma integrable_inner_of_memLp_two {u v : Ω → H} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) P := by
  have hu_sq := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hv_sq := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  refine (hu_sq.add hv_sq).mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (ae_of_all P fun ω ↦ ?_)
  dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm (u ω) (v ω)).trans
    (by nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖), norm_nonneg (u ω), norm_nonneg (v ω)])

/-- Conditional one-step stochastic FBF contraction with respect to $m_0 \le m_1 \le m_\Omega$. -/
theorem condExp_fbfNext_sub_sq_ae_le (hm₀₁ : m₀ ≤ m₁) (hm₁Ω : m₁ ≤ mΩ)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : Ω → H → H} {μ M η σ : ℝ} (hμ : 0 ≤ μ)
    (hB_strong : ∀ ω, IsStronglyMonotoneOperator μ (B ω))
    (hB_lip : ∀ ω, LipschitzWith M.toNNReal (B ω)) (h2μM : 2 * μ ≤ M)
    (hη : 0 < η) (hηM : η * M ≤ 1 / 3)
    {x r ε ζ : Ω → H}
    (hx : StronglyMeasurable[m₀] x) (hr : StronglyMeasurable[m₀] r)
    (hBx : StronglyMeasurable[m₀] (fun ω ↦ B ω (x ω)))
    (hε : StronglyMeasurable[m₁] ε)
    (hBy : StronglyMeasurable[m₁] (fun ω ↦ B ω (fbfMid A (B ω) η (x ω) (ε ω))))
    (hr_zero : ∀ ω, r ω ∈ MonotoneOperator.zeroSet (inclusionOp (B ω) A))
    (hxr_lp : MemLp (fun ω ↦ x ω - r ω) 2 P) (hε_lp : MemLp ε 2 P) (hζ_lp : MemLp ζ 2 P)
    (hε_sq : P[fun ω ↦ ‖ε ω‖ ^ 2 | m₀] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hζ_mean : P[ζ | m₁] =ᵐ[P] 0)
    (hζ_sq : P[fun ω ↦ ‖ζ ω‖ ^ 2 | m₁] ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    P[fun ω ↦ ‖fbfNext A (B ω) η (x ω) (ε ω) (ζ ω) - r ω‖ ^ 2 | m₀] ≤ᵐ[P]
      fun ω ↦ (1 - (4 / 3) * η * μ) * ‖x ω - r ω‖ ^ 2 + (5 / 2) * η ^ 2 * σ ^ 2 := by
  have hm₀Ω : m₀ ≤ mΩ := hm₀₁.trans hm₁Ω
  have hM : 0 ≤ M := by linarith
  let y : Ω → H := fun ω ↦ fbfMid A (B ω) η (x ω) (ε ω)
  let v : Ω → H := fun ω ↦ η⁻¹ • (x ω - y ω) - B ω (x ω) - ε ω + B ω (y ω)
  let u : Ω → H := fun ω ↦ x ω - r ω - η • v ω
  have hy_sm1 := stronglyMeasurable_fbfMid hA hη (hx.mono hm₀₁) (hBx.mono hm₀₁) hε
  have hv_sm1 : StronglyMeasurable[m₁] v :=
    ((((hx.mono hm₀₁).sub hy_sm1).const_smul η⁻¹).sub (hBx.mono hm₀₁)).sub hε |>.add hBy
  have hu_sm1 : StronglyMeasurable[m₁] u :=
    ((hx.mono hm₀₁).sub (hr.mono hm₀₁)).sub (hv_sm1.const_smul η)
  have hyr_lp : MemLp (fun ω ↦ y ω - r ω) 2 P :=
    MemLp.mono' ((hxr_lp.norm.const_mul (1 + η * M)).add (hε_lp.norm.const_mul η))
      ((hy_sm1.sub (hr.mono hm₀₁)).mono hm₁Ω).aestronglyMeasurable
      (ae_of_all P fun ω ↦ fbfMid_sub_norm_le hA hM (hB_lip ω) hη (hr_zero ω) (x ω) (ε ω))
  have hxy_lp : MemLp (fun ω ↦ x ω - y ω) 2 P := by
    rw [show (fun ω ↦ x ω - y ω) = fun ω ↦ (x ω - r ω) - (y ω - r ω) by ext ω; abel]
    exact hxr_lp.sub hyr_lp
  have hBxy_lp : MemLp (fun ω ↦ B ω (x ω) - B ω (y ω)) 2 P := by
    refine MemLp.mono' (hxy_lp.norm.const_mul M)
      ((hBx.mono hm₀Ω).sub (hBy.mono hm₁Ω)).aestronglyMeasurable (ae_of_all P fun ω ↦ ?_)
    have h := (hB_lip ω).dist_le_mul (x ω) (y ω)
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM] at h
  have hv_lp : MemLp v 2 P := by
    rw [show v = fun ω ↦ η⁻¹ • (x ω - y ω) - (B ω (x ω) - B ω (y ω)) - ε ω by
      ext ω; dsimp [v]; abel]
    exact ((hxy_lp.const_smul η⁻¹).sub hBxy_lp).sub hε_lp
  have hu_lp : MemLp u 2 P := hxr_lp.sub (hv_lp.const_smul η)
  have hu_sq_int := (memLp_two_iff_integrable_sq_norm hu_lp.aestronglyMeasurable).mp hu_lp
  have hζ_sq_int := (memLp_two_iff_integrable_sq_norm hζ_lp.aestronglyMeasurable).mp hζ_lp
  have hin_int := integrable_inner_of_memLp_two hu_lp hζ_lp
  have hexp_next : (fun ω ↦ ‖fbfNext A (B ω) η (x ω) (ε ω) (ζ ω) - r ω‖ ^ 2) =
      ((fun ω ↦ ‖u ω‖ ^ 2) - ((2 * η) • fun ω ↦ ⟪u ω, ζ ω⟫_ℝ)) +
        ((η ^ 2) • fun ω ↦ ‖ζ ω‖ ^ 2) := by
    ext ω
    have hdiff : fbfNext A (B ω) η (x ω) (ε ω) (ζ ω) - r ω = u ω - η • ζ ω := by
      rw [fbfNext_apply]; dsimp only [u, v, y]
      simp only [smul_add, smul_sub, smul_inv_smul₀ hη.ne']; abel
    rw [hdiff, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη.le,
      mul_pow]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hm₁_step : P[fun ω ↦ ‖fbfNext A (B ω) η (x ω) (ε ω) (ζ ω) - r ω‖ ^ 2 | m₁] ≤ᵐ[P]
      fun ω ↦ (1 - (4 / 3) * η * μ) * ‖x ω - r ω‖ ^ 2 +
        (η ^ 2 / (1 - η * M)) * ‖ε ω‖ ^ 2 + η ^ 2 * σ ^ 2 := by
    have hc1 := condExp_add (hu_sq_int.sub (hin_int.smul (2 * η))) (hζ_sq_int.smul (η ^ 2)) m₁
    have hc2 := condExp_sub hu_sq_int (hin_int.smul (2 * η)) m₁
    have hc3 := condExp_smul (μ := P) (2 * η) (fun ω ↦ ⟪u ω, ζ ω⟫_ℝ) m₁
    have hc4 := condExp_smul (μ := P) (η ^ 2) (fun ω ↦ ‖ζ ω‖ ^ 2) m₁
    have hc_u : P[fun ω ↦ ‖u ω‖ ^ 2 | m₁] = fun ω ↦ ‖u ω‖ ^ 2 :=
      condExp_of_stronglyMeasurable hm₁Ω (hu_sm1.norm.pow 2) hu_sq_int
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hu_sm1 hin_int
      (hζ_lp.integrable one_le_two)
    have hcross0 : P[fun ω ↦ ⟪u ω, ζ ω⟫_ℝ | m₁] =ᵐ[P] 0 := by
      filter_upwards [hpull, hζ_mean] with ω hω h0
      change P[fun ω ↦ ⟪u ω, ζ ω⟫_ℝ | m₁] ω = ⟪u ω, P[ζ | m₁] ω⟫_ℝ at hω
      rw [hω, h0]; simp
    rw [hexp_next]
    filter_upwards [hc1, hc2, hc3, hc4, hcross0, hζ_sq] with ω h1 h2 h3 h4 h5 h6
    have hu_le := fbfNext_deterministic_part_sq_le hA hμ (hB_strong ω) (hB_lip ω) h2μM hη hηM
      (hr_zero ω) (x ω) (ε ω)
    dsimp only at hu_le
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4
    rw [h1, h2, hc_u, h3, h4, h5]; simp only [Pi.zero_apply, mul_zero, sub_zero]
    linarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg η)]
  have hε_sq_int := (memLp_two_iff_integrable_sq_norm hε_lp.aestronglyMeasurable).mp hε_lp
  have hxr_sq_int := (memLp_two_iff_integrable_sq_norm hxr_lp.aestronglyMeasurable).mp hxr_lp
  have hrhs1_eq : (fun ω ↦ (1 - (4 / 3) * η * μ) * ‖x ω - r ω‖ ^ 2 +
      (η ^ 2 / (1 - η * M)) * ‖ε ω‖ ^ 2 + η ^ 2 * σ ^ 2) =
      ((1 - (4 / 3) * η * μ) • (fun ω ↦ ‖x ω - r ω‖ ^ 2) +
        (η ^ 2 / (1 - η * M)) • (fun ω ↦ ‖ε ω‖ ^ 2)) + fun _ ↦ η ^ 2 * σ ^ 2 := rfl
  have hrhs1_int : Integrable (fun ω ↦ (1 - (4 / 3) * η * μ) * ‖x ω - r ω‖ ^ 2 +
      (η ^ 2 / (1 - η * M)) * ‖ε ω‖ ^ 2 + η ^ 2 * σ ^ 2) P :=
    ((hxr_sq_int.const_mul _).add (hε_sq_int.const_mul _)).add (integrable_const _)
  have htower := (condExp_condExp_of_le hm₀₁ hm₁Ω (f := fun ω ↦
    ‖fbfNext A (B ω) η (x ω) (ε ω) (ζ ω) - r ω‖ ^ 2) (μ := P)).symm
  have hmono := condExp_mono (m := m₀) integrable_condExp hrhs1_int hm₁_step
  have hrhs_c1 := condExp_add ((hxr_sq_int.smul (1 - (4 / 3) * η * μ)).add
    (hε_sq_int.smul (η ^ 2 / (1 - η * M)))) (integrable_const (η ^ 2 * σ ^ 2)) m₀
  have hrhs_c2 := condExp_add (hxr_sq_int.smul (1 - (4 / 3) * η * μ))
    (hε_sq_int.smul (η ^ 2 / (1 - η * M))) m₀
  have hc_xr : P[fun ω ↦ (1 - (4 / 3) * η * μ) * ‖x ω - r ω‖ ^ 2 | m₀] =
      fun ω ↦ (1 - (4 / 3) * η * μ) * ‖x ω - r ω‖ ^ 2 :=
    condExp_of_stronglyMeasurable hm₀Ω (stronglyMeasurable_const.mul ((hx.sub hr).norm.pow 2))
      (hxr_sq_int.const_mul _)
  have hc_ε := condExp_smul (μ := P) (η ^ 2 / (1 - η * M)) (fun ω ↦ ‖ε ω‖ ^ 2) m₀
  have hc_const : P[fun _ : Ω ↦ η ^ 2 * σ ^ 2 | m₀] =ᵐ[P] fun _ ↦ η ^ 2 * σ ^ 2 :=
    ae_of_all P fun _ ↦ by rw [condExp_const hm₀Ω]
  have ht_lt1 : 0 < 1 - η * M := by linarith
  have h52 : (2 - η * M) / (1 - η * M) ≤ 5 / 2 := by rw [div_le_iff₀ ht_lt1]; linarith
  filter_upwards [htower, hmono, hrhs_c1, hrhs_c2, hc_ε, hc_const, hε_sq] with
      ω ht hm_le hrc1 hrc2 hce hcc hesq
  rw [ht]
  have hrhs_val : P[fun ω ↦ (1 - (4 / 3) * η * μ) * ‖x ω - r ω‖ ^ 2 +
      (η ^ 2 / (1 - η * M)) * ‖ε ω‖ ^ 2 + η ^ 2 * σ ^ 2 | m₀] ω =
      (1 - (4 / 3) * η * μ) * ‖x ω - r ω‖ ^ 2 +
        (η ^ 2 / (1 - η * M)) * P[fun ω ↦ ‖ε ω‖ ^ 2 | m₀] ω + η ^ 2 * σ ^ 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrc1 hrc2 hce hcc
    rw [hrhs1_eq, hrc1, hrc2]
    change P[fun ω ↦ (1 - (4 / 3) * η * μ) * ‖x ω - r ω‖ ^ 2 | m₀] ω +
        P[(η ^ 2 / (1 - η * M)) • fun ω ↦ ‖ε ω‖ ^ 2 | m₀] ω +
        P[fun _ ↦ η ^ 2 * σ ^ 2 | m₀] ω = _
    rw [hc_xr, hce, hcc]
  have h_eps := mul_le_mul_of_nonneg_left hesq (div_nonneg (sq_nonneg η) ht_lt1.le)
  have h_sig : (η ^ 2 / (1 - η * M)) * σ ^ 2 + η ^ 2 * σ ^ 2 ≤ (5 / 2) * η ^ 2 * σ ^ 2 := by
    calc _ = ((2 - η * M) / (1 - η * M)) * (η ^ 2 * σ ^ 2) := by field_simp [ht_lt1.ne']; ring
      _ ≤ (5 / 2) * (η ^ 2 * σ ^ 2) :=
          mul_le_mul_of_nonneg_right h52 (mul_nonneg (sq_nonneg η) (sq_nonneg σ))
      _ = (5 / 2) * η ^ 2 * σ ^ 2 := by ring
  linarith

/-- Integrating `condExp_fbfNext_sub_sq_ae_le` yields the $L^2$ expectation contraction bound. -/
theorem integral_fbfNext_sub_sq_le_of_condExp (hm₀₁ : m₀ ≤ m₁) (hm₁Ω : m₁ ≤ mΩ)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : Ω → H → H} {μ M η σ : ℝ} (hμ : 0 ≤ μ)
    (hB_strong : ∀ ω, IsStronglyMonotoneOperator μ (B ω))
    (hB_lip : ∀ ω, LipschitzWith M.toNNReal (B ω)) (h2μM : 2 * μ ≤ M)
    (hη : 0 < η) (hηM : η * M ≤ 1 / 3)
    {x r ε ζ : Ω → H}
    (hx : StronglyMeasurable[m₀] x) (hr : StronglyMeasurable[m₀] r)
    (hBx : StronglyMeasurable[m₀] (fun ω ↦ B ω (x ω)))
    (hε : StronglyMeasurable[m₁] ε)
    (hBy : StronglyMeasurable[m₁] (fun ω ↦ B ω (fbfMid A (B ω) η (x ω) (ε ω))))
    (hr_zero : ∀ ω, r ω ∈ MonotoneOperator.zeroSet (inclusionOp (B ω) A))
    (hxr_lp : MemLp (fun ω ↦ x ω - r ω) 2 P) (hε_lp : MemLp ε 2 P) (hζ_lp : MemLp ζ 2 P)
    (hε_sq : P[fun ω ↦ ‖ε ω‖ ^ 2 | m₀] ≤ᵐ[P] fun _ ↦ σ ^ 2)
    (hζ_mean : P[ζ | m₁] =ᵐ[P] 0)
    (hζ_sq : P[fun ω ↦ ‖ζ ω‖ ^ 2 | m₁] ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    ∫ ω, ‖fbfNext A (B ω) η (x ω) (ε ω) (ζ ω) - r ω‖ ^ 2 ∂P ≤
      (1 - (4 / 3) * η * μ) * ∫ ω, ‖x ω - r ω‖ ^ 2 ∂P + (5 / 2) * η ^ 2 * σ ^ 2 := by
  have hxr_sq_int := (memLp_two_iff_integrable_sq_norm hxr_lp.aestronglyMeasurable).mp hxr_lp
  have hce := condExp_fbfNext_sub_sq_ae_le hm₀₁ hm₁Ω hA hμ hB_strong hB_lip h2μM hη hηM hx hr
    hBx hε hBy hr_zero hxr_lp hε_lp hζ_lp hε_sq hζ_mean hζ_sq
  calc
    ∫ ω, ‖fbfNext A (B ω) η (x ω) (ε ω) (ζ ω) - r ω‖ ^ 2 ∂P
        = ∫ ω, P[fun ω ↦ ‖fbfNext A (B ω) η (x ω) (ε ω) (ζ ω) - r ω‖ ^ 2 | m₀] ω ∂P :=
          (integral_condExp (hm₀₁.trans hm₁Ω)).symm
    _ ≤ ∫ ω, ((1 - (4 / 3) * η * μ) * ‖x ω - r ω‖ ^ 2 + (5 / 2) * η ^ 2 * σ ^ 2) ∂P :=
          integral_mono_ae integrable_condExp
            ((hxr_sq_int.const_mul _).add (integrable_const _)) hce
    _ = _ := by
          rw [integral_add (hxr_sq_int.const_mul _) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]

/-- **One-step stochastic forward-backward-forward contraction** (Lemma D.1). -/
theorem fbf_one_step_contraction (hm₁Ω : m₁ ≤ mΩ)
    {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    {B : H → H} {μ M η σ : ℝ} (hμ : 0 ≤ μ)
    (hB_strong : IsStronglyMonotoneOperator μ B)
    (hB_lip : LipschitzWith M.toNNReal B) (h2μM : 2 * μ ≤ M)
    (hη : 0 < η) (hηM : η * M ≤ 1 / 3)
    {r : H} (hr : r ∈ MonotoneOperator.zeroSet (inclusionOp B A)) (x : H)
    {ε ζ : Ω → H} (hε_sm : StronglyMeasurable[m₁] ε)
    (hε_lp : MemLp ε 2 P) (hζ_lp : MemLp ζ 2 P)
    (hε_sq : ∫ ω, ‖ε ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hζ_mean : P[ζ | m₁] =ᵐ[P] 0)
    (hζ_sq : P[fun ω ↦ ‖ζ ω‖ ^ 2 | m₁] ≤ᵐ[P] fun _ ↦ σ ^ 2) :
    ∫ ω, ‖fbfNext A B η x (ε ω) (ζ ω) - r‖ ^ 2 ∂P ≤
      (1 - (4 / 3) * η * μ) * ‖x - r‖ ^ 2 + (5 / 2) * η ^ 2 * σ ^ 2 := by
  have hBy_sm : StronglyMeasurable[m₁] (fun ω ↦ B (fbfMid A B η x (ε ω))) :=
    hB_lip.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_fbfMid hA hη stronglyMeasurable_const stronglyMeasurable_const hε_sm)
  have hε_bot : P[fun ω ↦ ‖ε ω‖ ^ 2 | ⊥] ≤ᵐ[P] fun _ ↦ σ ^ 2 := by
    rw [condExp_bot]; exact ae_of_all P fun _ ↦ hε_sq
  have h := integral_fbfNext_sub_sq_le_of_condExp (m₀ := ⊥) (m₁ := m₁) bot_le hm₁Ω hA hμ
    (fun _ ↦ hB_strong) (fun _ ↦ hB_lip) h2μM hη hηM stronglyMeasurable_const
    stronglyMeasurable_const stronglyMeasurable_const hε_sm hBy_sm (fun _ ↦ hr)
    (memLp_const _) hε_lp hζ_lp hε_bot hζ_mean hζ_sq
  simpa [integral_const, probReal_univ, one_smul] using h

end FBFExpectation

end OneStepFBF

/-! ### 3. RRSEG Recursion, Regularized Roots, and Recentering Identity -/

section RRSEGRecursion

/-- Accumulated regularization parameter $a_k := a_0 + \sum_{j=0}^{k-1} \lambda_j$. -/
def rrsegA (a₀ : ℝ) (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => a₀
  | k + 1 => rrsegA a₀ lam k + lam k

/-- Definitional unfolding of `rrsegA`. -/
theorem rrsegA_def (a₀ : ℝ) (lam : ℕ → ℝ) (k : ℕ) :
    rrsegA a₀ lam k = Nat.rec a₀ (fun j prev ↦ prev + lam j) k := by
  induction k <;> simp [rrsegA, *]

/-- Base value of `rrsegA`. -/
@[simp, grind =]
theorem rrsegA_zero (a₀ : ℝ) (lam : ℕ → ℝ) : rrsegA a₀ lam 0 = a₀ := rfl

/-- Step recurrence of `rrsegA`. -/
@[simp, grind =]
theorem rrsegA_succ (a₀ : ℝ) (lam : ℕ → ℝ) (k : ℕ) :
    rrsegA a₀ lam (k + 1) = rrsegA a₀ lam k + lam k := rfl

/-- Positivity of `rrsegA` when $a_0 > 0$ and $\lambda_k \ge 0$. -/
theorem rrsegA_pos {a₀ : ℝ} (ha₀ : 0 < a₀) {lam : ℕ → ℝ} (hlam : ∀ k, 0 ≤ lam k) (k : ℕ) :
    0 < rrsegA a₀ lam k := by
  induction k with
  | zero => exact ha₀
  | succ k ih => simpa [rrsegA_succ] using add_pos_of_pos_of_nonneg ih (hlam k)

/-- Monotonicity of `rrsegA` when $\lambda_k \ge 0$. -/
theorem monotone_rrsegA (a₀ : ℝ) {lam : ℕ → ℝ} (hlam : ∀ k, 0 ≤ lam k) :
    Monotone (rrsegA a₀ lam) :=
  monotone_nat_of_le_succ fun k ↦ by simp [rrsegA_succ, hlam k]

section TrajectoryDefs

variable {Ξ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Paired state $(z_k, c_k)$ generated by RRSEG given sample streams $\xi, \zeta$. -/
noncomputable def rrsegState (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) : ℕ → H × H
  | 0 => (z₀, z₀)
  | k + 1 =>
      let st := rrsegState A Fξ z₀ a₀ η lam ξ ζ k
      let a := rrsegA a₀ lam k
      let f1 := Fξ (ξ k) st.1 + a • (st.1 - st.2)
      let y := MonotoneOperator.resolvent A (η k) (st.1 - η k • f1)
      let zNext := y - η k • (Fξ (ζ k) y + a • (y - st.2) - f1)
      (zNext, (rrsegA a₀ lam (k + 1))⁻¹ • (a • st.2 + lam k • zNext))

/-- RRSEG iterate $z_k$. -/
noncomputable def rrsegZ (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) : H := (rrsegState A Fξ z₀ a₀ η lam ξ ζ k).1

/-- RRSEG anchor $c_k$. -/
noncomputable def rrsegC (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) : H := (rrsegState A Fξ z₀ a₀ η lam ξ ζ k).2

/-- RRSEG midpoint $y_k := J_{\eta_k A}(z_k - \eta_k (F_{\xi_k}(z_k) + a_k(z_k - c_k)))$. -/
noncomputable def rrsegY (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) : H :=
  MonotoneOperator.resolvent A (η k) (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k -
    η k • (Fξ (ξ k) (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k) +
      rrsegA a₀ lam k • (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k - rrsegC A Fξ z₀ a₀ η lam ξ ζ k)))

/-- Unique zero $r_k$ of the regularized inclusion $A + F + a_k(I - c_k)$. -/
noncomputable def rrsegRoot (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) : H :=
  regZero F A (rrsegA a₀ lam k) (rrsegC A Fξ z₀ a₀ η lam ξ ζ k)

/-- Explicit selection $h_k \in A(r_k)$ satisfying $F(r_k) + h_k + a_k(r_k - c_k) = 0$. -/
noncomputable def rrsegSelection (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) : H :=
  regSelection F A (rrsegA a₀ lam k) (rrsegC A Fξ z₀ a₀ η lam ξ ζ k)

/-- Recentering discrepancy $g_k := F(r_k) + h_k + a_0 (r_k - z_0)$, vanishing at $k = 0$. -/
noncomputable def rrsegRecenterG (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) : H :=
  F (rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k) + rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ k +
    a₀ • (rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k - z₀)

/-- Definitional unfolding of `rrsegZ`. -/
theorem rrsegZ_def (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ)
    (ξ ζ : ℕ → Ξ) (k : ℕ) :
    rrsegZ A Fξ z₀ a₀ η lam ξ ζ k = (rrsegState A Fξ z₀ a₀ η lam ξ ζ k).1 := rfl

/-- Definitional unfolding of `rrsegC`. -/
theorem rrsegC_def (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ)
    (ξ ζ : ℕ → Ξ) (k : ℕ) :
    rrsegC A Fξ z₀ a₀ η lam ξ ζ k = (rrsegState A Fξ z₀ a₀ η lam ξ ζ k).2 := rfl

/-- Definitional unfolding of `rrsegRoot`. -/
theorem rrsegRoot_def (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) :
    rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k =
      regZero F A (rrsegA a₀ lam k) (rrsegC A Fξ z₀ a₀ η lam ξ ζ k) := rfl

/-- Definitional unfolding of `rrsegSelection`. -/
theorem rrsegSelection_def (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) :
    rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ k =
      regSelection F A (rrsegA a₀ lam k) (rrsegC A Fξ z₀ a₀ η lam ξ ζ k) := rfl

/-- Definitional unfolding of `rrsegRecenterG`. -/
theorem rrsegRecenterG_def (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) :
    rrsegRecenterG F A Fξ z₀ a₀ η lam ξ ζ k =
      F (rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k) + rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ k +
        a₀ • (rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k - z₀) := rfl

/-- Initial iterate $z_0$. -/
@[simp, grind =] theorem rrsegZ_zero (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) : rrsegZ A Fξ z₀ a₀ η lam ξ ζ 0 = z₀ := rfl

/-- Initial anchor $c_0 = z_0$. -/
@[simp, grind =] theorem rrsegC_zero (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) : rrsegC A Fξ z₀ a₀ η lam ξ ζ 0 = z₀ := rfl

/-- Step equation for $z_{k+1}$. -/
@[simp, grind =] theorem rrsegZ_succ (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) :
    rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) =
      let y := rrsegY A Fξ z₀ a₀ η lam ξ ζ k
      let z := rrsegZ A Fξ z₀ a₀ η lam ξ ζ k
      let c := rrsegC A Fξ z₀ a₀ η lam ξ ζ k
      let a := rrsegA a₀ lam k
      y - η k • (Fξ (ζ k) y + a • (y - c) - (Fξ (ξ k) z + a • (z - c))) := rfl

/-- Step equation for $c_{k+1}$. -/
@[simp, grind =] theorem rrsegC_succ (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) :
    rrsegC A Fξ z₀ a₀ η lam ξ ζ (k + 1) = (rrsegA a₀ lam (k + 1))⁻¹ •
      (rrsegA a₀ lam k • rrsegC A Fξ z₀ a₀ η lam ξ ζ k +
        lam k • rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1)) := rfl

/-- Vanishing of the recentering discrepancy at $k = 0$: $g_0 = 0$. -/
@[simp, grind =] theorem rrsegRecenterG_zero (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H)
    (z₀ : H) (a₀ : ℝ) (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) :
    rrsegRecenterG F A Fξ z₀ a₀ η lam ξ ζ 0 = 0 := by
  rw [rrsegRecenterG_def, rrsegRoot_def, rrsegSelection_def, rrsegA_zero, rrsegC_zero]
  have h := regOp_regZero_add_regSelection F A a₀ z₀; rw [regOp_apply] at h; rw [← h]; abel

/-- Midpoint $y_k$ written as `fbfMid` for the regularized operator `regOp F a_k c_k`. -/
theorem rrsegY_eq_fbfMid (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) :
    rrsegY A Fξ z₀ a₀ η lam ξ ζ k =
      fbfMid A (regOp F (rrsegA a₀ lam k) (rrsegC A Fξ z₀ a₀ η lam ξ ζ k)) (η k)
        (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k)
        (oracleNoise F Fξ (ξ k) (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k)) := by
  rw [rrsegY, fbfMid_apply, regOp_apply, oracleNoise_apply]; congr 2; abel_nf

/-- Iterate $z_{k+1}$ written as `fbfNext` for the regularized operator `regOp F a_k c_k`. -/
theorem rrsegZ_succ_eq_fbfNext (F : H → H) (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) (a₀ : ℝ)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) (k : ℕ) :
    rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) =
      fbfNext A (regOp F (rrsegA a₀ lam k) (rrsegC A Fξ z₀ a₀ η lam ξ ζ k)) (η k)
        (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k)
        (oracleNoise F Fξ (ξ k) (rrsegZ A Fξ z₀ a₀ η lam ξ ζ k))
        (oracleNoise F Fξ (ζ k) (rrsegY A Fξ z₀ a₀ η lam ξ ζ k)) := by
  rw [rrsegZ_succ, fbfNext_apply, ← rrsegY_eq_fbfMid F A Fξ z₀ a₀ η lam ξ ζ k]
  simp only [regOp_apply, oracleNoise_apply]; congr 2; abel

/-- Scaled anchor recurrence $a_{k+1} c_{k+1} = a_k c_k + \lambda_k z_{k+1}$ when
$a_{k+1} \ne 0$. -/
theorem rrsegC_succ_smul (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) {a₀ : ℝ}
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) {k : ℕ} (ha : rrsegA a₀ lam (k + 1) ≠ 0) :
    rrsegA a₀ lam (k + 1) • rrsegC A Fξ z₀ a₀ η lam ξ ζ (k + 1) =
      rrsegA a₀ lam k • rrsegC A Fξ z₀ a₀ η lam ξ ζ k +
        lam k • rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) := by
  rw [rrsegC_succ, smul_inv_smul₀ ha]

/-- Recentering identity $a_{k+1}(z - c_{k+1}) = a_k(z - c_k) + \lambda_k(z - z_{k+1})$. -/
theorem rrseg_recenter_identity (A : H → Set H) (Fξ : Ξ → H → H) (z₀ : H) {a₀ : ℝ}
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) {k : ℕ} (ha : rrsegA a₀ lam (k + 1) ≠ 0) (z : H) :
    rrsegA a₀ lam (k + 1) • (z - rrsegC A Fξ z₀ a₀ η lam ξ ζ (k + 1)) =
      rrsegA a₀ lam k • (z - rrsegC A Fξ z₀ a₀ η lam ξ ζ k) +
        lam k • (z - rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1)) := by
  rw [smul_sub, rrsegC_succ_smul A Fξ z₀ η lam ξ ζ ha, rrsegA_succ, add_smul, smul_sub, smul_sub]
  abel

/-- Selection $h_k$ belongs to $A(r_k)$ and satisfies $F(r_k) + h_k + a_k(r_k - c_k) = 0$. -/
theorem rrseg_root_selection_spec [CompleteSpace H] {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) (Fξ : Ξ → H → H) (z₀ : H) {a₀ : ℝ}
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) {k : ℕ} (ha : 0 < rrsegA a₀ lam k) :
    rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ k ∈ A (rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k) ∧
      F (rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k) + rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ k +
        rrsegA a₀ lam k •
          (rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k - rrsegC A Fξ z₀ a₀ η lam ξ ζ k) = 0 := by
  refine ⟨regSelection_mem hF_mono hF_lip hA ha _, ?_⟩
  rw [rrsegRoot_def, rrsegSelection_def]
  have h := regOp_regZero_add_regSelection F A (rrsegA a₀ lam k)
    (rrsegC A Fξ z₀ a₀ η lam ξ ζ k)
  rw [regOp_apply] at h; rw [← h]; abel

/-- Difference identity between consecutive regularized root equations. -/
theorem rrseg_root_difference [CompleteSpace H] {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) (Fξ : Ξ → H → H) (z₀ : H) {a₀ : ℝ}
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) {k : ℕ}
    (hak : 0 < rrsegA a₀ lam k) (hak1 : 0 < rrsegA a₀ lam (k + 1)) :
    let r := rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ
    let h := rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ
    lam k • (rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) - r k) =
      (F (r (k + 1)) + h (k + 1) - F (r k) - h k) +
        rrsegA a₀ lam (k + 1) • (r (k + 1) - r k) := by
  intro r h
  have hk := rrseg_root_selection_spec hF_mono hF_lip hA Fξ z₀ η lam ξ ζ hak
  have hk1 := rrseg_root_selection_spec hF_mono hF_lip hA Fξ z₀ η lam ξ ζ hak1
  have hrec := rrseg_recenter_identity A Fξ z₀ η lam ξ ζ hak1.ne' (r k)
  have hrecenter_diff :
      rrsegA a₀ lam (k + 1) • (r (k + 1) - rrsegC A Fξ z₀ a₀ η lam ξ ζ (k + 1)) -
        rrsegA a₀ lam k • (r k - rrsegC A Fξ z₀ a₀ η lam ξ ζ k) =
      rrsegA a₀ lam (k + 1) • (r (k + 1) - r k) -
        lam k • (rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) - r k) := by
    rw [show rrsegA a₀ lam (k + 1) • (r (k + 1) - rrsegC A Fξ z₀ a₀ η lam ξ ζ (k + 1)) =
        rrsegA a₀ lam (k + 1) • (r (k + 1) - r k) +
          rrsegA a₀ lam (k + 1) • (r k - rrsegC A Fξ z₀ a₀ η lam ξ ζ (k + 1)) by
        rw [← smul_add]; congr 1; abel, hrec]; module
  have heq : (F (r (k + 1)) + h (k + 1) - F (r k) - h k) +
      (rrsegA a₀ lam (k + 1) • (r (k + 1) - rrsegC A Fξ z₀ a₀ η lam ξ ζ (k + 1)) -
        rrsegA a₀ lam k • (r k - rrsegC A Fξ z₀ a₀ η lam ξ ζ k)) = 0 := by
    rw [← show (F (r (k + 1)) + h (k + 1) +
        rrsegA a₀ lam (k + 1) • (r (k + 1) - rrsegC A Fξ z₀ a₀ η lam ξ ζ (k + 1))) -
        (F (r k) + h k + rrsegA a₀ lam k • (r k - rrsegC A Fξ z₀ a₀ η lam ξ ζ k)) = 0 by
      rw [hk1.2, hk.2, sub_zero]]; abel
  rw [hrecenter_diff] at heq; exact (eq_of_sub_eq_zero (by rw [← heq]; abel)).symm

end TrajectoryDefs

end RRSEGRecursion

/-! ### 4. Schedule-Free Recentering, Residual, and Forward-Backward Bounds -/

section ScheduleFreeBounds

section RMSHelpers

/-- Strong measurability of `residual F A (Z ω)` with respect to a sub-$\sigma$-algebra `m`
without ambient `MeasurableSpace H`. -/
theorem stronglyMeasurable_residual_comp_sub {Ω H : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → H} {A : H → Set H} (hF : Continuous F)
    (hA : MonotoneOperator.IsMaximalMonotone A) {Z : Ω → H} (hZ : StronglyMeasurable[m] Z) :
    StronglyMeasurable[m] (fun ω ↦ residual F A (Z ω)) := by
  let _ : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  exact ((measurable_residual hF hA).comp hZ.measurable).stronglyMeasurable

private lemma memLp_finset_sum {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] {p : ℝ≥0∞} (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, MemLp (f i) p P) : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p P := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- $L^2$ Minkowski triangle inequality for real functions in `MemLp _ 2 P`. -/
theorem sqrt_integral_sq_add_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Real.sqrt (∫ ω, (f ω + g ω) ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, f ω ^ 2 ∂P) + Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hf_int : Integrable (fun ω ↦ f ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg_int : Integrable (fun ω ↦ g ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have hfg_int : Integrable (fun ω ↦ f ω * g ω) P := by
    refine (hf_int.add hg_int).mono'
      (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω)]
  set A := ∫ ω, f ω ^ 2 ∂P; set B := ∫ ω, g ω ^ 2 ∂P; set C := ∫ ω, f ω * g ω ∂P
  have hA0 : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have hB0 : 0 ≤ B := integral_nonneg fun ω ↦ sq_nonneg (g ω)
  have hquad_id : ∀ c : ℝ, ∫ ω, (f ω + c * g ω) ^ 2 ∂P = A + 2 * c * C + c ^ 2 * B := fun c ↦ by
    have h1 := hfg_int.const_mul (2 * c); have h2 := hg_int.const_mul (c ^ 2)
    have hpart := integral_add hf_int h1; have hsum := integral_add (hf_int.add h1) h2
    dsimp only [Pi.add_apply] at hpart hsum
    rw [show (fun ω ↦ (f ω + c * g ω) ^ 2) =
        fun ω ↦ f ω ^ 2 + 2 * c * (f ω * g ω) + c ^ 2 * g ω ^ 2 by ext ω; ring,
      hsum, hpart, integral_const_mul, integral_const_mul]
  have hCS : C ^ 2 ≤ A * B := by
    by_cases hB : B = 0
    · have hlin : ∀ t : ℝ, 0 ≤ A + 2 * t * C := fun t ↦ by
        have hq := hquad_id t; rw [hB, mul_zero, add_zero] at hq
        linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (f ω + t * g ω)]
      have hC0 : C = 0 := by
        by_contra hC
        linarith [hlin (-(A + 1) / (2 * C)), show A + 2 * (-(A + 1) / (2 * C)) * C = -1 by
          field_simp [hC]; ring]
      simp [hC0, hB]
    · have hB_pos : 0 < B := lt_of_le_of_ne hB0 (Ne.symm hB)
      have hnn : 0 ≤ ∫ ω, (f ω + (-(C / B)) * g ω) ^ 2 ∂P :=
        integral_nonneg fun ω ↦ sq_nonneg _
      have hmul := mul_nonneg hB_pos.le ((hquad_id (-(C / B))) ▸ hnn)
      linarith [show B * (A + 2 * (-(C / B)) * C + (-(C / B)) ^ 2 * B) = A * B - C ^ 2 by
        field_simp [hB_pos.ne']; ring]
  have hC_le : C ≤ Real.sqrt A * Real.sqrt B := by
    calc C ≤ |C| := le_abs_self C
      _ = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hCS
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA0 B
  rw [show ∫ ω, (f ω + g ω) ^ 2 ∂P = A + 2 * C + B by simpa using hquad_id 1,
    Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hA0, Real.sq_sqrt hB0]; linarith

/-- $L^2$ Minkowski triangle inequality for finite sums of real `MemLp _ 2 P` functions. -/
theorem sqrt_integral_sq_sum_le {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    Real.sqrt (∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂P) ≤ ∑ i ∈ s, Real.sqrt (∫ ω, f i ω ^ 2 ∂P) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      have ha_lp := hf a (Finset.mem_insert_self a s)
      have hs_lp : ∀ i ∈ s, MemLp (f i) 2 P := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [show (fun ω ↦ (∑ i ∈ insert a s, f i ω) ^ 2) =
          fun ω ↦ (f a ω + ∑ i ∈ s, f i ω) ^ 2 by ext ω; rw [Finset.sum_insert ha],
        Finset.sum_insert ha]
      linarith [sqrt_integral_sq_add_le ha_lp (memLp_finset_sum s hs_lp), ih hs_lp]

/-- $L^2$ Minkowski triangle inequality for normed-group vectors in `MemLp _ 2 P`. -/
theorem sqrt_integral_norm_add_le {Ω H : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup H] {X Y : Ω → H} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Real.sqrt (∫ ω, ‖X ω + Y ω‖ ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂P) + Real.sqrt (∫ ω, ‖Y ω‖ ^ 2 ∂P) := by
  have hXY_int : Integrable (fun ω ↦ (‖X ω‖ + ‖Y ω‖) ^ 2) P := by
    have h := hX.norm.add hY.norm
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  exact (Real.sqrt_le_sqrt (integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hXY_int
    (ae_of_all P fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2))).trans
    (sqrt_integral_sq_add_le hX.norm hY.norm)

end RMSHelpers

section TransportAndScheduleFree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma rrseg_root_diff_inner {Ξ : Type*} {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) (Fξ : Ξ → H → H) (z₀ : H) {a₀ : ℝ}
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) {k : ℕ}
    (hak : 0 < rrsegA a₀ lam k) (hak1 : 0 < rrsegA a₀ lam (k + 1)) :
    let r := rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ
    let z1 := rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1)
    0 ≤ ⟪r (k + 1) - r k, lam k • (z1 - r k) - rrsegA a₀ lam (k + 1) • (r (k + 1) - r k)⟫_ℝ := by
  intro r z1
  have hk := rrseg_root_selection_spec hF_mono hF_lip hA Fξ z₀ η lam ξ ζ hak
  have hk1 := rrseg_root_selection_spec hF_mono hF_lip hA Fξ z₀ η lam ξ ζ hak1
  have hdiff := rrseg_root_difference hF_mono hF_lip hA Fξ z₀ η lam ξ ζ hak hak1
  dsimp only at hdiff
  rw [show lam k • (z1 - r k) - rrsegA a₀ lam (k + 1) • (r (k + 1) - r k) =
      (F (r (k + 1)) - F (r k)) + (rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ (k + 1) -
        rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ k) by rw [hdiff]; abel, inner_add_right]
  have hF_m := hF_mono (r (k + 1)) (r k); rw [real_inner_comm] at hF_m
  exact add_nonneg hF_m (hA.isSetMonotone hk1.1 hk.1)

/-- **Distance transport**: $\|z_{k+1} - r_{k+1}\| \le \|z_{k+1} - r_k\|$. -/
theorem norm_rrsegZ_succ_sub_rrsegRoot_succ_le {Ξ : Type*} {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) (Fξ : Ξ → H → H) (z₀ : H) {a₀ : ℝ}
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) {k : ℕ}
    (hak : 0 < rrsegA a₀ lam k) (hak1 : 0 < rrsegA a₀ lam (k + 1)) (hlam : 0 ≤ lam k) :
    ‖rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ (k + 1)‖ ≤
      ‖rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k‖ := by
  set z1 := rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1)
  set r0 := rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k
  set r1 := rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ (k + 1)
  have hinner := rrseg_root_diff_inner hF_mono hF_lip hA Fξ z₀ η lam ξ ζ hak hak1
  change 0 ≤ ⟪r1 - r0, lam k • (z1 - r0) - rrsegA a₀ lam (k + 1) • (r1 - r0)⟫_ℝ at hinner
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hinner
  have hdecomp : ‖z1 - r1‖ ^ 2 = ‖z1 - r0‖ ^ 2 - 2 * ⟪z1 - r0, r1 - r0⟫_ℝ + ‖r1 - r0‖ ^ 2 := by
    rw [show z1 - r1 = (z1 - r0) - (r1 - r0) by abel, norm_sub_sq_real]
  have hsq : ‖z1 - r1‖ ^ 2 ≤ ‖z1 - r0‖ ^ 2 := by
    rcases eq_or_lt_of_le hlam with hlam0 | hlam_pos
    · have h0 : rrsegA a₀ lam (k + 1) * ‖r1 - r0‖ ^ 2 ≤ 0 := by simpa [← hlam0] using hinner
      have hr0 : ‖r1 - r0‖ = 0 :=
        sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hak1]) (sq_nonneg _))
      rw [sub_eq_zero.mp (norm_eq_zero.mp hr0)]
    · have h1 : rrsegA a₀ lam (k + 1) * ‖r1 - r0‖ ^ 2 ≤ lam k * ⟪z1 - r0, r1 - r0⟫_ℝ := by
        rw [real_inner_comm] at hinner; linarith
      have hdiv : (rrsegA a₀ lam (k + 1) / lam k) * ‖r1 - r0‖ ^ 2 ≤ ⟪z1 - r0, r1 - r0⟫_ℝ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hlam_pos]; linarith
      have hk_le : lam k ≤ rrsegA a₀ lam (k + 1) := by rw [rrsegA_succ]; linarith
      have h2 : ‖r1 - r0‖ ^ 2 ≤ 2 * ((rrsegA a₀ lam (k + 1) / lam k) * ‖r1 - r0‖ ^ 2) := by
        have hratio : 1 ≤ rrsegA a₀ lam (k + 1) / lam k := (one_le_div hlam_pos).mpr hk_le
        nlinarith [sq_nonneg ‖r1 - r0‖]
      linarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Root motion bound**: $\|r_{k+1} - r_k\| \le \frac{\lambda_k}{a_{k+1}} \|z_{k+1} - r_k\|$.
-/
theorem norm_rrsegRoot_succ_sub_rrsegRoot_le {Ξ : Type*} {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) (Fξ : Ξ → H → H) (z₀ : H) {a₀ : ℝ}
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) {k : ℕ}
    (hak : 0 < rrsegA a₀ lam k) (hak1 : 0 < rrsegA a₀ lam (k + 1)) (hlam : 0 ≤ lam k) :
    ‖rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k‖ ≤
      (lam k / rrsegA a₀ lam (k + 1)) *
        ‖rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k‖ := by
  set z1 := rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1)
  set r0 := rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k
  set r1 := rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ (k + 1)
  have hinner := rrseg_root_diff_inner hF_mono hF_lip hA Fξ z₀ η lam ξ ζ hak hak1
  change 0 ≤ ⟪r1 - r0, lam k • (z1 - r0) - rrsegA a₀ lam (k + 1) • (r1 - r0)⟫_ℝ at hinner
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hinner
  have hcs : rrsegA a₀ lam (k + 1) * ‖r1 - r0‖ ^ 2 ≤ lam k * (‖r1 - r0‖ * ‖z1 - r0‖) := by
    have h := mul_le_mul_of_nonneg_left (real_inner_le_norm (r1 - r0) (z1 - r0)) hlam; linarith
  by_cases h0 : ‖r1 - r0‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖r1 - r0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h1 : rrsegA a₀ lam (k + 1) * ‖r1 - r0‖ ≤ lam k * ‖z1 - r0‖ := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀' hak1]; linarith

/-- **Residual transport**: $\|g_{k+1} - g_k\| \le \lambda_k \|z_{k+1} - r_k\|$. -/
theorem norm_rrsegRecenterG_succ_sub_le {Ξ : Type*} {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) (Fξ : Ξ → H → H) (z₀ : H) {a₀ : ℝ}
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) {k : ℕ}
    (hak : 0 < rrsegA a₀ lam k) (hak1 : 0 < rrsegA a₀ lam (k + 1)) (hlam : 0 ≤ lam k)
    (ha₀ : 0 < a₀) (ha₀_le : a₀ ≤ rrsegA a₀ lam (k + 1)) :
    ‖rrsegRecenterG F A Fξ z₀ a₀ η lam ξ ζ (k + 1) -
        rrsegRecenterG F A Fξ z₀ a₀ η lam ξ ζ k‖ ≤
      lam k * ‖rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k‖ := by
  set z1 := rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1)
  set r0 := rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k
  set r1 := rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ (k + 1)
  set g0 := rrsegRecenterG F A Fξ z₀ a₀ η lam ξ ζ k
  set g1 := rrsegRecenterG F A Fξ z₀ a₀ η lam ξ ζ (k + 1)
  have hk := rrseg_root_selection_spec hF_mono hF_lip hA Fξ z₀ η lam ξ ζ hak
  have hk1 := rrseg_root_selection_spec hF_mono hF_lip hA Fξ z₀ η lam ξ ζ hak1
  have hdiff := rrseg_root_difference hF_mono hF_lip hA Fξ z₀ η lam ξ ζ hak hak1
  dsimp only at hdiff
  have hg_split : lam k • (z1 - r0) = (g1 - g0) + (rrsegA a₀ lam (k + 1) - a₀) • (r1 - r0) := by
    rw [hdiff]; dsimp only [g1, g0, rrsegRecenterG_def]; module
  have hg_inner : 0 ≤ ⟪g1 - g0, r1 - r0⟫_ℝ := by
    rw [show g1 - g0 = (F r1 - F r0) + (rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ (k + 1) -
        rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ k) + a₀ • (r1 - r0) by
      dsimp only [g1, g0, rrsegRecenterG_def]; module, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hF_m := hF_mono r1 r0; have hA_m := hA.isSetMonotone hk1.1 hk.1
    rw [real_inner_comm] at hA_m; nlinarith [ha₀.le, sq_nonneg ‖r1 - r0‖]
  have hsq : ‖g1 - g0‖ ^ 2 ≤ (lam k * ‖z1 - r0‖) ^ 2 := by
    rw [show (lam k * ‖z1 - r0‖) ^ 2 = ‖lam k • (z1 - r0)‖ ^ 2 by
        rw [norm_smul, Real.norm_of_nonneg hlam, mul_pow],
      hg_split, norm_add_sq_real, real_inner_smul_right]
    have hc1 : 0 ≤ 2 * ((rrsegA a₀ lam (k + 1) - a₀) * ⟪g1 - g0, r1 - r0⟫_ℝ) := by
      have : 0 ≤ rrsegA a₀ lam (k + 1) - a₀ := sub_nonneg.mpr ha₀_le; positivity
    nlinarith [sq_nonneg ‖(rrsegA a₀ lam (k + 1) - a₀) • (r1 - r0)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlam (norm_nonneg _))).mp hsq

/-- Initial regularized root distance $\|z_0 - r_0\| \le \|z_0 - z^\star\|$. -/
theorem norm_z₀_sub_rrsegRoot_zero_le {Ξ : Type*} {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) (Fξ : Ξ → H → H) {z₀ zStar : H}
    (hzStar : zStar ∈ MonotoneOperator.zeroSet (inclusionOp F A)) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ξ) :
    ‖z₀ - rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ 0‖ ≤ ‖z₀ - zStar‖ := by
  rw [rrsegRoot_def, rrsegA_zero, rrsegC_zero]
  have hFA := isMaximalMonotone_inclusionOp_of_lip hF_mono hF_lip hA
  have hz_res : zStar = MonotoneOperator.resolvent (inclusionOp F A) a₀⁻¹ zStar := by
    rw [hFA.eq_resolvent_iff (inv_pos.mpr ha₀), mem_zeroSet_inclusionOp_iff] at *
    obtain ⟨h, hh, hadd⟩ := hzStar
    refine ⟨F zStar + h, (mem_inclusionOp_iff).mpr ⟨h, hh, rfl⟩, ?_⟩; rw [hadd, smul_zero, add_zero]
  have hfirm := hFA.isFirmlyNonexpansive_resolvent (inv_pos.mpr ha₀) z₀ zStar
  rw [← hz_res, ← regZero_def, sub_self, sub_zero] at hfirm
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by linarith [sq_nonneg ‖regZero F A a₀ z₀ - zStar‖])

/-- Schedule-free pointwise bound on $\|F(r_m) + h_m\|$. -/
theorem norm_F_rrsegRoot_add_rrsegSelection_le {Ξ : Type*} {F : H → H} {A : H → Set H}
    {L D : ℝ} (z₀ zStar : H) (hinc : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    (Fξ : Ξ → H → H) {a₀ : ℝ} (ha₀ : 0 < a₀) (η lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (ξ ζ : ℕ → Ξ) (m : ℕ) :
    ‖F (rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ m) + rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ m‖ ≤
      a₀ * D + ∑ k ∈ Finset.range m,
        lam k * ‖rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k‖ := by
  set r := rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ
  set h := rrsegSelection F A Fξ z₀ a₀ η lam ξ ζ
  set g := rrsegRecenterG F A Fξ z₀ a₀ η lam ξ ζ
  have hk0 := rrseg_root_selection_spec hinc.2.2.1 hinc.2.2.2.1 hinc.2.2.2.2.1 Fξ z₀ η lam ξ ζ
    (rrsegA_pos ha₀ hlam 0)
  have hkm := rrseg_root_selection_spec hinc.2.2.1 hinc.2.2.2.1 hinc.2.2.2.2.1 Fξ z₀ η lam ξ ζ
    (rrsegA_pos ha₀ hlam m)
  have hgm_id : F (r m) + h m = g m - a₀ • (r m - r 0) + a₀ • (z₀ - r 0) := by
    dsimp [g, rrsegRecenterG_def]; module
  have hg_mono : a₀ * ‖r m - r 0‖ ^ 2 ≤ ⟪g m, r m - r 0⟫_ℝ := by
    rw [show g m = (F (r m) - F (r 0)) + (h m - h 0) + a₀ • (r m - r 0) by
        have h0 := hk0.2; rw [rrsegA_zero, rrsegC_zero] at h0
        dsimp [g, rrsegRecenterG_def]; rw [← sub_zero (_ + a₀ • (r m - z₀)), ← h0]; module,
      inner_add_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hF_m := hinc.2.2.1 (r m) (r 0); have hA_m := hinc.2.2.2.2.1.isSetMonotone hkm.1 hk0.1
    rw [real_inner_comm] at hA_m; linarith
  have hgm_sub_le : ‖g m - a₀ • (r m - r 0)‖ ≤ ‖g m‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ha₀.le, real_inner_smul_right]
    nlinarith [ha₀.le, sq_nonneg ‖r m - r 0‖]
  have hg_tel : ‖g m‖ ≤ ∑ k ∈ Finset.range m,
      lam k * ‖rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) - r k‖ := by
    rw [show g m = ∑ k ∈ Finset.range m, (g (k + 1) - g k) by
      rw [Finset.sum_range_sub g m, show g 0 = 0 from rrsegRecenterG_zero F A Fξ z₀ a₀ η lam ξ ζ,
        sub_zero]]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    exact norm_rrsegRecenterG_succ_sub_le hinc.2.2.1 hinc.2.2.2.1 hinc.2.2.2.2.1 Fξ z₀ η lam
      ξ ζ (rrsegA_pos ha₀ hlam k) (rrsegA_pos ha₀ hlam (k + 1)) (hlam k) ha₀
      (monotone_rrsegA a₀ hlam (Nat.zero_le _))
  have ha0_bd : ‖a₀ • (z₀ - r 0)‖ ≤ a₀ * D := by
    rw [norm_smul, Real.norm_of_nonneg ha₀.le]
    exact mul_le_mul_of_nonneg_left ((norm_z₀_sub_rrsegRoot_zero_le hinc.2.2.1 hinc.2.2.2.1
      hinc.2.2.2.2.1 Fξ hinc.2.2.2.2.2.1 ha₀ η lam ξ ζ).trans hinc.2.2.2.2.2.2) ha₀.le
  rw [hgm_id]; linarith [norm_add_le (g m - a₀ • (r m - r 0)) (a₀ • (z₀ - r 0))]

/-- Schedule-free pointwise bound on `residual F A (r_m)`. -/
theorem residual_rrsegRoot_le {Ξ : Type*} {F : H → H} {A : H → Set H}
    {L D : ℝ} (z₀ zStar : H) (hinc : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    (Fξ : Ξ → H → H) {a₀ : ℝ} (ha₀ : 0 < a₀) (η lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (ξ ζ : ℕ → Ξ) (m : ℕ) :
    residual F A (rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ m) ≤
      a₀ * D + ∑ k ∈ Finset.range m,
        lam k * ‖rrsegZ A Fξ z₀ a₀ η lam ξ ζ (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam ξ ζ k‖ := by
  have hspec := rrseg_root_selection_spec hinc.2.2.1 hinc.2.2.2.1 hinc.2.2.2.2.1 Fξ z₀ η lam
    ξ ζ (rrsegA_pos ha₀ hlam m)
  exact (residual_le_norm_add_of_mem hspec.1).trans
    (norm_F_rrsegRoot_add_rrsegSelection_le z₀ zStar hinc Fξ ha₀ η lam hlam ξ ζ m)

/-- Expected RMS root motion bound (Lemma D.2, integrated form). -/
theorem sqrt_integral_rrsegRoot_succ_sub_rrsegRoot_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : H → H} {A : H → Set H} {K : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith K F)
    (hA : MonotoneOperator.IsMaximalMonotone A) (Fξ : Ξ → H → H) (z₀ : H) {a₀ : ℝ}
    (η lam : ℕ → ℝ) (ξ ζ : ℕ → Ω → Ξ) {k : ℕ}
    (hak : 0 < rrsegA a₀ lam k) (hak1 : 0 < rrsegA a₀ lam (k + 1)) (hlam : 0 ≤ lam k)
    (hz_lp : MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
      rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P) :
    Real.sqrt (∫ ω, ‖rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
        rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P) ≤
      (lam k / rrsegA a₀ lam (k + 1)) * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P) := by
  have hz_int := ((memLp_two_iff_integrable_sq_norm hz_lp.aestronglyMeasurable).mp hz_lp).const_mul
    ((lam k / rrsegA a₀ lam (k + 1)) ^ 2)
  have hmono : ∫ ω, ‖rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
      rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P ≤
      (lam k / rrsegA a₀ lam (k + 1)) ^ 2 * ∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hz_int (ae_of_all P fun ω ↦ ?_)
    have h := norm_rrsegRoot_succ_sub_rrsegRoot_le hF_mono hF_lip hA Fξ z₀ η lam
      (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) hak hak1 hlam
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  exact (Real.sqrt_le_sqrt hmono).trans_eq (by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hlam hak1.le)])

private lemma sqrt_integral_le_of_nonneg_le_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (d : ℕ → Ω → ℝ) (hd_lp : ∀ k < m, MemLp (d k) 2 P)
    (g : Ω → ℝ) (hg0 : ∀ ω, 0 ≤ g ω) (hg_le : ∀ ω, g ω ≤ c + ∑ k ∈ Finset.range m, lam k * d k ω) :
    Real.sqrt (∫ ω, g ω ^ 2 ∂P) ≤
      c + ∑ k ∈ Finset.range m, lam k * Real.sqrt (∫ ω, d k ω ^ 2 ∂P) := by
  let f : ℕ → Ω → ℝ := fun k ω ↦ lam k * d k ω
  have hf_lp : ∀ k ∈ Finset.range m, MemLp (f k) 2 P := fun k hk ↦
    (hd_lp k (Finset.mem_range.mp hk)).const_mul (lam k)
  have hsum_lp := memLp_finset_sum (Finset.range m) hf_lp
  have hbound_lp := (memLp_const c (p := 2) (μ := P)).add hsum_lp
  have hbound_int : Integrable (fun ω ↦ (c + ∑ k ∈ Finset.range m, f k ω) ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hbound_lp.aestronglyMeasurable).mp hbound_lp
  have hmono := integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg (g _)) hbound_int
    (ae_of_all P fun ω ↦ pow_le_pow_left₀ (hg0 ω) (hg_le ω) 2)
  have hconst_sq : Real.sqrt (∫ _ : Ω, c ^ 2 ∂P) = c := by
    rw [integral_const, probReal_univ, one_smul, Real.sqrt_sq hc0]
  have hmink : Real.sqrt (∫ ω, g ω ^ 2 ∂P) ≤
      c + ∑ k ∈ Finset.range m, Real.sqrt (∫ ω, f k ω ^ 2 ∂P) := by
    calc Real.sqrt _ ≤ Real.sqrt (∫ ω, (c + ∑ k ∈ Finset.range m, f k ω) ^ 2 ∂P) :=
          Real.sqrt_le_sqrt hmono
      _ ≤ Real.sqrt (∫ _ : Ω, c ^ 2 ∂P) +
            Real.sqrt (∫ ω, (∑ k ∈ Finset.range m, f k ω) ^ 2 ∂P) :=
          sqrt_integral_sq_add_le (memLp_const _) hsum_lp
      _ ≤ c + ∑ k ∈ Finset.range m, Real.sqrt (∫ ω, f k ω ^ 2 ∂P) := by
          linarith [hconst_sq, sqrt_integral_sq_sum_le (Finset.range m) hf_lp]
  refine hmink.trans_eq (congrArg (c + ·) (Finset.sum_congr rfl fun k _ ↦ ?_))
  rw [show (fun ω ↦ f k ω ^ 2) = fun ω ↦ lam k ^ 2 * d k ω ^ 2 by ext ω; dsimp [f]; ring,
    integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hlam k)]

/-- Schedule-free expected RMS bound on $\|F(r_m) + h_m\|$ (Proposition D.3). -/
theorem sqrt_integral_F_rrsegRoot_add_rrsegSelection_sq_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {A : H → Set H} {L D : ℝ} (z₀ zStar : H)
    (hinc : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    (Fξ : Ξ → H → H) {a₀ : ℝ} (ha₀ : 0 < a₀) (η lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (ξ ζ : ℕ → Ω → Ξ) (m : ℕ)
    (hz_lp : ∀ k < m, MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω)
      (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P) :
    Real.sqrt (∫ ω, ‖F (rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m) +
        rrsegSelection F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m‖ ^ 2 ∂P) ≤
      a₀ * D + ∑ k ∈ Finset.range m, lam k * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P) :=
  sqrt_integral_le_of_nonneg_le_sum (mul_nonneg ha₀.le hinc.2.1.le) lam hlam
    (fun k ω ↦ ‖rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
      rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖)
    (fun k hk ↦ (hz_lp k hk).norm)
    (fun ω ↦ ‖F (rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m) +
      rrsegSelection F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m‖)
    (fun _ ↦ norm_nonneg _)
    (fun _ ↦ norm_F_rrsegRoot_add_rrsegSelection_le z₀ zStar hinc Fξ ha₀ η lam hlam _ _ m)

/-- Schedule-free expected RMS bound on `residual F A (r_m)` (Proposition D.3). -/
theorem sqrt_integral_residual_rrsegRoot_sq_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {A : H → Set H} {L D : ℝ} (z₀ zStar : H)
    (hinc : IsMonotoneLipschitzInclusion F A z₀ zStar L D)
    (Fξ : Ξ → H → H) {a₀ : ℝ} (ha₀ : 0 < a₀) (η lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (ξ ζ : ℕ → Ω → Ξ) (m : ℕ)
    (hz_lp : ∀ k < m, MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω)
      (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P) :
    Real.sqrt (∫ ω, residual F A (rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m)
        ^ 2 ∂P) ≤
      a₀ * D + ∑ k ∈ Finset.range m, lam k * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam
        (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖ ^ 2 ∂P) :=
  sqrt_integral_le_of_nonneg_le_sum (mul_nonneg ha₀.le hinc.2.1.le) lam hlam
    (fun k ω ↦ ‖rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) (k + 1) -
      rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k‖)
    (fun k hk ↦ (hz_lp k hk).norm)
    (fun ω ↦ residual F A (rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m))
    (fun _ ↦ residual_nonneg _ _ _)
    (fun _ ↦ residual_rrsegRoot_le z₀ zStar hinc Fξ ha₀ η lam hlam _ _ m)

/-- **Forward-backward displacement bound** (pathwise, Lemma D.4): for
$p = J_{L^{-1} A}(z - L^{-1} F z)$ and any $r \in H$, $h \in A(r)$,
$L \|z - p\| \le \sqrt{2} L \|z - r\| + \|F(r) + h\|$. -/
theorem mul_norm_sub_fb_le {F : H → H} {A : H → Set H} {L : ℝ} (hL : 0 < L)
    (hF_lip : LipschitzWith L.toNNReal F) (hA : MonotoneOperator.IsMaximalMonotone A)
    {z r h : H} (hh : h ∈ A r) :
    L * ‖z - MonotoneOperator.resolvent A (1 / L) (z - (1 / L) • F z)‖ ≤
      Real.sqrt 2 * L * ‖z - r‖ + ‖F r + h‖ := by
  set invL := (1 : ℝ) / L; have hinvL : 0 < invL := one_div_pos.mpr hL
  set p := MonotoneOperator.resolvent A invL (z - invL • F z)
  let d := z - r; let f := invL • (F z - F r); let q := invL • (F r + h); let s := p - r
  have hr_res : r = MonotoneOperator.resolvent A invL (r - invL • F r + q) := by
    rw [hA.eq_resolvent_iff hinvL]; refine ⟨h, hh, ?_⟩; dsimp [q]; rw [smul_add]; abel
  have hdiff_in : (z - invL • F z) - (r - invL • F r + q) = d - f - q := by
    dsimp [d, f, q]; rw [smul_sub]; abel
  have hfirm := hA.isFirmlyNonexpansive_resolvent hinvL (z - invL • F z) (r - invL • F r + q)
  rw [← hr_res] at hfirm
  have hfirm' : ‖s‖ ^ 2 + ‖(d - f - q) - s‖ ^ 2 ≤ ‖d - f - q‖ ^ 2 := by
    have h2 : z - invL • F z - p - (r - invL • F r + q - r) = (d - f - q) - s := by
      dsimp [s]; rw [← hdiff_in]; abel
    rwa [show p - r = s from rfl, h2, hdiff_in] at hfirm
  rw [norm_sub_sq_real (d - f - q) s] at hfirm'
  have hinner : ‖s‖ ^ 2 ≤ ⟪s, d - f - q⟫_ℝ := by rw [real_inner_comm] at hfirm'; linarith
  have hs_ball : ‖s - (1 / 2 : ℝ) • (d - f - q)‖ ≤ (1 / 2) * ‖d - f - q‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      real_inner_smul_right]; nlinarith
  have hzp_eq : z - p = (1 / 2 : ℝ) • (d + f + q) - (s - (1 / 2 : ℝ) • (d - f - q)) := by
    dsimp [s, d]; module
  have htri : ‖z - p‖ ≤ (1 / 2) * (‖d + (f + q)‖ + ‖d - (f + q)‖) := by
    have h1 := norm_sub_le ((1 / 2 : ℝ) • (d + f + q)) (s - (1 / 2 : ℝ) • (d - f - q))
    rw [← hzp_eq, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] at h1
    rw [show d + f + q = d + (f + q) by abel] at h1
    rw [show d - f - q = d - (f + q) by abel] at h1 hs_ball; linarith
  have hpar : ((1 / 2) * (‖d + (f + q)‖ + ‖d - (f + q)‖)) ^ 2 ≤ ‖d‖ ^ 2 + ‖f + q‖ ^ 2 := by
    have h1 := parallelogram_law_with_norm ℝ d (f + q)
    nlinarith [sq_nonneg (‖d + (f + q)‖ - ‖d - (f + q)‖)]
  have hf_le : ‖f‖ ≤ ‖d‖ := by
    have hF := hF_lip.dist_le_mul z r
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le] at hF
    dsimp [f, d]; rw [norm_smul, Real.norm_of_nonneg hinvL.le]
    have hmul := mul_le_mul_of_nonneg_left hF hinvL.le
    rwa [show invL * (L * ‖z - r‖) = ‖z - r‖ by dsimp [invL]; field_simp [hL.ne']] at hmul
  have hbound_sq : ‖d‖ ^ 2 + ‖f + q‖ ^ 2 ≤ (Real.sqrt 2 * ‖d‖ + ‖q‖) ^ 2 := by
    have hsq1 : ‖f + q‖ ^ 2 ≤ (‖d‖ + ‖q‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_add_le f q]) 2
    have hrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have hcross : 0 ≤ 2 * (Real.sqrt 2 - 1) * ‖d‖ * ‖q‖ := by
      have : 0 ≤ Real.sqrt 2 - 1 := sub_nonneg.mpr hrt2; positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hzp_le : ‖z - p‖ ≤ Real.sqrt 2 * ‖d‖ + ‖q‖ := htri.trans
    ((sq_le_sq₀ (by positivity) (by positivity)).mp (hpar.trans hbound_sq))
  have hLq : L * ‖q‖ = ‖F r + h‖ := by
    dsimp [q]; rw [norm_smul, Real.norm_of_nonneg hinvL.le]; dsimp [invL]; field_simp [hL.ne']
  nlinarith [hL.le]

/-- Expected RMS forward-backward displacement bound (Lemma D.4). -/
theorem mul_sqrt_integral_sub_fb_sq_le
    {Ω Ξ : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : H → H} {A : H → Set H} {L D : ℝ} (z₀ zStar : H)
    (hinc : IsMonotoneLipschitzInclusion F A z₀ zStar L D) (hL : 0 < L)
    (Fξ : Ξ → H → H) {a₀ : ℝ} (ha₀ : 0 < a₀) (η lam : ℕ → ℝ) (hlam : ∀ k, 0 ≤ lam k)
    (ξ ζ : ℕ → Ω → Ξ) (m : ℕ)
    (hc_sm : StronglyMeasurable (fun ω ↦ rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω)
      (fun j ↦ ζ j ω) m))
    (hzr_lp : MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m -
      rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m) 2 P)
    (hz_lp : ∀ k < m, MemLp (fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω)
      (k + 1) - rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) k) 2 P) :
    L * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m -
        MonotoneOperator.resolvent A (1 / L)
          (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m -
            (1 / L) • F (rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m))‖ ^ 2 ∂P) ≤
      Real.sqrt 2 * L * Real.sqrt (∫ ω, ‖rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m -
        rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m‖ ^ 2 ∂P) +
      Real.sqrt (∫ ω, ‖F (rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m) +
        rrsegSelection F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m‖ ^ 2 ∂P) := by
  let r_fn : Ω → H := fun ω ↦ rrsegRoot F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m
  let h_fn : Ω → H := fun ω ↦
    rrsegSelection F A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m
  let c_fn : Ω → H := fun ω ↦ rrsegC A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m
  let z_fn : Ω → H := fun ω ↦ rrsegZ A Fξ z₀ a₀ η lam (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) m
  have ha_pos : 0 < rrsegA a₀ lam m := rrsegA_pos ha₀ hlam m
  have hr_sm :=
    (continuous_regZero hinc.2.2.1 hinc.2.2.2.1 hinc.2.2.2.2.1 ha_pos).comp_stronglyMeasurable
      hc_sm
  have hFh_sm : StronglyMeasurable (fun ω ↦ F (r_fn ω) + h_fn ω) := by
    rw [show (fun ω ↦ F (r_fn ω) + h_fn ω) = fun ω ↦ -(rrsegA a₀ lam m • (r_fn ω - c_fn ω)) by
      ext ω; exact eq_neg_of_add_eq_zero_left
        (rrseg_root_selection_spec hinc.2.2.1 hinc.2.2.2.1 hinc.2.2.2.2.1 Fξ z₀ η lam
          (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) ha_pos).2]
    exact ((hr_sm.sub hc_sm).const_smul (rrsegA a₀ lam m)).neg
  have hFh_lp : MemLp (fun ω ↦ F (r_fn ω) + h_fn ω) 2 P :=
    MemLp.mono' ((memLp_const (a₀ * D) (p := 2) (μ := P)).add
        (memLp_finset_sum (Finset.range m)
          fun k hk ↦ (hz_lp k (Finset.mem_range.mp hk)).norm.const_mul (lam k)))
      hFh_sm.aestronglyMeasurable (ae_of_all P fun _ ↦
        norm_F_rrsegRoot_add_rrsegSelection_le z₀ zStar hinc Fξ ha₀ η lam hlam _ _ m)
  let rhs_fn : Ω → ℝ := fun ω ↦ Real.sqrt 2 * L * ‖z_fn ω - r_fn ω‖ + ‖F (r_fn ω) + h_fn ω‖
  have hrhs_lp := (hzr_lp.norm.const_mul (Real.sqrt 2 * L)).add hFh_lp.norm
  have hrhs_int : Integrable (fun ω ↦ rhs_fn ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (memLp_two_iff_integrable_sq_norm hrhs_lp.aestronglyMeasurable).mp hrhs_lp
  have hmono : ∫ ω, (L * ‖z_fn ω -
        MonotoneOperator.resolvent A (1 / L) (z_fn ω - (1 / L) • F (z_fn ω))‖) ^ 2 ∂P ≤
      ∫ ω, rhs_fn ω ^ 2 ∂P := by
    refine integral_mono_of_nonneg (ae_of_all P fun _ ↦ sq_nonneg _) hrhs_int
      (ae_of_all P fun ω ↦ pow_le_pow_left₀ (by positivity)
        (mul_norm_sub_fb_le hL hinc.2.2.2.1 hinc.2.2.2.2.1
          (rrseg_root_selection_spec hinc.2.2.1 hinc.2.2.2.1 hinc.2.2.2.2.1 Fξ z₀ η lam
            (fun j ↦ ξ j ω) (fun j ↦ ζ j ω) ha_pos).1) 2)
  rw [show L * Real.sqrt (∫ ω, ‖z_fn ω - MonotoneOperator.resolvent A (1 / L)
        (z_fn ω - (1 / L) • F (z_fn ω))‖ ^ 2 ∂P) = Real.sqrt (∫ ω, (L * ‖z_fn ω -
        MonotoneOperator.resolvent A (1 / L) (z_fn ω - (1 / L) • F (z_fn ω))‖) ^ 2 ∂P) by
      rw [show (fun ω ↦ (L * ‖z_fn ω - MonotoneOperator.resolvent A (1 / L)
          (z_fn ω - (1 / L) • F (z_fn ω))‖) ^ 2) = fun ω ↦ L ^ 2 * ‖z_fn ω -
          MonotoneOperator.resolvent A (1 / L) (z_fn ω - (1 / L) • F (z_fn ω))‖ ^ 2 by
        ext ω; ring, integral_const_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hL.le]]
  calc Real.sqrt _ ≤ Real.sqrt (∫ ω, rhs_fn ω ^ 2 ∂P) := Real.sqrt_le_sqrt hmono
    _ ≤ Real.sqrt (∫ ω, (Real.sqrt 2 * L * ‖z_fn ω - r_fn ω‖) ^ 2 ∂P) +
          Real.sqrt (∫ ω, ‖F (r_fn ω) + h_fn ω‖ ^ 2 ∂P) :=
        sqrt_integral_sq_add_le (hzr_lp.norm.const_mul (Real.sqrt 2 * L)) hFh_lp.norm
    _ = _ := by
        rw [show (fun ω ↦ (Real.sqrt 2 * L * ‖z_fn ω - r_fn ω‖) ^ 2) =
            fun ω ↦ (Real.sqrt 2 * L) ^ 2 * ‖z_fn ω - r_fn ω‖ ^ 2 by ext ω; ring,
          integral_const_mul, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2 * L)]

end TransportAndScheduleFree

end ScheduleFreeBounds

end Papers.arxiv_2609_35631

