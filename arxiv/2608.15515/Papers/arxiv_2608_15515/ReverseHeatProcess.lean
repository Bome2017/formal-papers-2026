module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junwei Lu, Shengtao Guo, Ethan X. Fang,
   "Weak-Type Bounds for Convolution on the Boolean Hypercube", arXiv:2608.15515,
   https://arxiv.org/abs/2608.15515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15515.BridgeCalculus
public import Papers.arxiv_2608_15515.JumpFold
public import Papers.arxiv_2608_15515.JumpFoldMeasurable
public import Papers.arxiv_2608_15515.JumpFoldDynkin
public import Papers.arxiv_2608_15515.PoissonSpace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Unperturbed Reverse Heat Jump Process, Markov Law, and Bridge Starting Identity

Construction and martingale/Markov properties of the unperturbed reverse heat jump process
`reverseProcess` ($V_t$) on `CubePoissonSpace n` (`arXiv:2608.15515`, Sections 2.2, 3.2, 4.1,
and 5.1), formalized in Lean with standard Lean axioms:

1. **Reverse jump process and Dynkin formula**: `revStep`, `reverseProcess`, `reverseProcessPre`,
   measurability `measurable_reverseProcess_revFiltration`, and `dynkin_reverseProcess`.
2. **Transition semigroup and marginal laws**: `revTransitionOp` ($P_{a, b}^{\mathrm{rev}}$),
   Markov property `condExp_reverseProcess_eq`, marginal heat density law
   `law_reverseProcess_eq_heatDensityMeasure`, terminal likelihood
   `condExp_terminalState_eq_terminalLikelihood` (`lem:joint-filtration`), uniform rate ceiling
   `exists_dominatingRate_ge_kappa`, and strict terminal positivity `terminalState_measure_pos`.
3. **Reciprocal density martingale & Markov tail bound**: `integral_invDensity_eq_one`,
   `invDensity_martingale_setIntegral_eq`, and `prob_revLogDensity_le_of_setIntegral`.
4. **Diagonal bridge representation**: `bridgeVal_diag_eq` and `duhamelVal_diag_eq_revTransitionOp`
   (`eq:bridge-starting-identity` and
   $U_\theta(V_\theta, V_\theta) = \mathbb{E}[\phi(V_{T_{\mathrm{o}}}) \mid \mathcal{F}_\theta]$).

## Source correspondence

- Lu, Guo, and Fang, *Weak-Type Bounds for Convolution on the Boolean Hypercube*
  (`arXiv:2608.15515`, Sections 2.2, 3.2, 4.1, and 5.1).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_15515

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Filter Set
open CommunicationComplexity (boolSign boolSign_false boolSign_true boolSign_not boolSign_mul_self
  boolSign_sq boolSign_eq_one_or_neg_one)

local notation "σ" => CommunicationComplexity.boolSign

private lemma revFiltration_le (n : ℕ) (M t : ℝ) :
    revFiltration n M t ≤ (inferInstance : MeasurableSpace (CubePoissonSpace n)) :=
  revSigma_le n M t

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma cubeLaplacian_eq_half_sum_sub_flipCoord {n : ℕ} (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) :
    BooleanFunction.cubeLaplacian g x = (1 / 2 : ℝ) * ∑ i : Fin n, (g x - g (flipCoord x i)) := by
  rw [BooleanFunction.cubeLaplacian_eq_sum_sub_coordExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [BooleanFunction.coordExpect_eq_add_flipCoord, BooleanFunction.flipCoord_def, flipCoord_def]
    ring

private lemma sum_boolCube_eq {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, g x) =
      @Finset.sum (Fin n → Bool) ℝ _
        (@Finset.univ _ BooleanFunction.instFintypeBoolCube) g := by
  congr 1
  exact congr_arg (@Finset.univ (Fin n → Bool)) (Subsingleton.elim _ _)

private lemma cubeExpect_eq_sum_div {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    BooleanFunction.cubeExpect f = (∑ x : Fin n → Bool, f x) / (2 : ℝ) ^ n := by
  rw [BooleanFunction.cubeExpect_def, Fintype.card_fin, sum_boolCube_eq]

private lemma integrable_comp_finite {Ω α : Type*} [MeasurableSpace Ω] [Finite α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → α} (hX : Measurable X) (g : α → ℝ) :
    Integrable (fun ω ↦ g (X ω)) μ := by
  classical
  have := Fintype.ofFinite α
  exact Integrable.of_bound ((Measurable.of_discrete : Measurable g).comp hX).aestronglyMeasurable
    (∑ x : α, |g x|) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun x _ ↦ abs_nonneg (g x)) (Finset.mem_univ (X ω)))

section ReverseHeatProcess

/-- Single-coordinate Poisson jump step for the unperturbed reverse heat process $V_t$. -/
def revStep {n : ℕ} (T : ℝ) (f : (Fin n → Bool) → ℝ) (_ω : CubePoissonSpace n)
    (i : Fin n) (s z : ℝ) (x : Fin n → Bool) : Fin n → Bool :=
  if z ≤ revJumpRate T s f i x then flipCoord x i else x

/-- Definitional unfolding of `revStep`. -/
lemma revStep_def {n : ℕ} (T : ℝ) (f : (Fin n → Bool) → ℝ) (ω : CubePoissonSpace n)
    (i : Fin n) (s z : ℝ) (x : Fin n → Bool) :
    revStep T f ω i s z x = if z ≤ revJumpRate T s f i x then flipCoord x i else x := rfl

/-- Unperturbed reverse heat jump process $V_t$ on $[0, T]$ with initial state $\omega_0$. -/
def reverseProcess {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (t : ℝ) (ω : CubePoissonSpace n) : Fin n → Bool :=
  jumpFoldLe T M (fun ω ↦ ω.1) (revStep T f) t ω

/-- Definitional unfolding of `reverseProcess`. -/
lemma reverseProcess_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (t : ℝ) (ω : CubePoissonSpace n) :
    reverseProcess T M f t ω = jumpFoldLe T M (fun ω ↦ ω.1) (revStep T f) t ω := rfl

/-- Pre-jump left limit $V_{t-}$ of the unperturbed reverse heat jump process. -/
def reverseProcessPre {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (t : ℝ) (ω : CubePoissonSpace n) : Fin n → Bool :=
  jumpFoldLt T M (fun ω ↦ ω.1) (revStep T f) t ω

/-- Definitional unfolding of `reverseProcessPre`. -/
lemma reverseProcessPre_def {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (t : ℝ) (ω : CubePoissonSpace n) :
    reverseProcessPre T M f t ω = jumpFoldLt T M (fun ω ↦ ω.1) (revStep T f) t ω := rfl

lemma reverseProcess_zero {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {t : ℝ} (ht : t ≤ 0) (ω : CubePoissonSpace n) : reverseProcess T M f t ω = ω.1 :=
  jumpFoldLe_eq_of_le_zero T M (fun ω ↦ ω.1) (revStep T f) ht ω

lemma reverseProcess_eq_of_insertPt_gt {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    {r s : ℝ} (hrs : r < s) (i : Fin n) (z : ℝ) (ω : CubePoissonSpace n) :
    reverseProcess T M f r (ω.1, Function.update ω.2 i ((ω.2 i).insertPt (s, z))) =
      reverseProcess T M f r ω :=
  jumpFoldLe_eq_of_insertPt_gt T M (fun ω ↦ ω.1) (revStep T f) hrs i z ω rfl
    (fun _ _ _ _ _ ↦ rfl)

lemma reverseProcess_eventuallyEq_right {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ)
    (t : ℝ) (ω : CubePoissonSpace n) :
    ∃ ε > 0, ∀ s ∈ Set.Ico t (t + ε), reverseProcess T M f s ω = reverseProcess T M f t ω :=
  jumpFoldLe_eventuallyEq_right T M (fun ω ↦ ω.1) (revStep T f) t ω

lemma continuous_heatFlow_sub {n : ℕ} (t₀ : ℝ) (g : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : Continuous (fun s : ℝ ↦ heatFlow (t₀ - s) g x) :=
  continuous_iff_continuousAt.mpr fun t ↦
    ((hasDerivAt_heatFlow g x (t₀ - t)).comp t
      ((hasDerivAt_const t t₀).sub (hasDerivAt_id t))).continuousAt

lemma continuous_edgeRatio_subtype {n : ℕ} {T a b : ℝ} (hbT : b ≤ T)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (i : Fin n) (x : Fin n → Bool) :
    Continuous (fun s : Set.Icc a b ↦ edgeRatio T s.1 f i x) := by
  simp only [edgeRatio_def]
  exact ((continuous_heatFlow_sub T f (flipCoord x i)).comp continuous_subtype_val).div
    ((continuous_heatFlow_sub T f x).comp continuous_subtype_val)
    fun ⟨s, hs⟩ ↦ (heatFlow_pos hf (sub_nonneg.mpr (hs.2.trans hbT)) x).ne'

lemma measurable_coordRate {n : ℕ} (rate : Fin n → ℝ → (Fin n → Bool) → ℝ)
    (hrate : ∀ i x, Measurable (fun t : ℝ ↦ rate i t x)) :
    Measurable (fun q : CubePoissonSpace n × Fin n × ℝ × ℝ × (Fin n → Bool) ↦
      rate q.2.1 q.2.2.1 q.2.2.2.2) := by
  classical
  rw [show (fun q : CubePoissonSpace n × Fin n × ℝ × ℝ × (Fin n → Bool) ↦
      rate q.2.1 q.2.2.1 q.2.2.2.2) = fun q ↦ ∑ i : Fin n, ∑ x : Fin n → Bool,
        if q.2.1 = i ∧ q.2.2.2.2 = x then rate i q.2.2.1 x else 0 from funext fun q ↦ by
      rw [Finset.sum_eq_single q.2.1 (fun i _ hi ↦ by simp [hi.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single q.2.2.2.2 (fun x _ hx ↦ by simp [hx.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [true_and, ↓reduceIte]]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun x _ ↦ Measurable.ite
      ((measurableSet_eq_fun (measurable_fst.comp measurable_snd) measurable_const).inter
        (measurableSet_eq_fun (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          measurable_snd))) measurable_const))
      ((hrate i x).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))) measurable_const

lemma measurable_revStep {n : ℕ} (T : ℝ) (f : (Fin n → Bool) → ℝ) :
    Measurable (fun q : CubePoissonSpace n × Fin n × ℝ × ℝ × (Fin n → Bool) ↦
      revStep T f q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) := by
  have hrate := measurable_coordRate (fun i t x ↦ revJumpRate T t f i x) fun i x ↦ by
    simp only [revJumpRate_def, edgeRatio_def]
    exact ((continuous_heatFlow_sub T f (flipCoord x i)).measurable.div
      (continuous_heatFlow_sub T f x).measurable).div_const 2
  exact Measurable.ite (measurableSet_le (measurable_fst.comp (measurable_snd.comp
      (measurable_snd.comp measurable_snd))) hrate)
    ((Measurable.of_discrete : Measurable (fun p : (Fin n → Bool) × Fin n ↦ flipCoord p.1 p.2)).comp
      ((measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd))).prodMk (measurable_fst.comp measurable_snd)))
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))

lemma measurable_reverseProcess {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦ reverseProcess T M f p.1 p.2) :=
  measurable_jumpFoldLe T M (fun ω ↦ ω.1) (revStep T f) measurable_fst (measurable_revStep T f)

lemma measurable_reverseProcessPre {n : ℕ} (T M : ℝ) (f : (Fin n → Bool) → ℝ) :
    Measurable (fun p : ℝ × CubePoissonSpace n ↦ reverseProcessPre T M f p.1 p.2) :=
  measurable_jumpFoldLt T M (fun ω ↦ ω.1) (revStep T f) measurable_fst (measurable_revStep T f)

lemma measurable_reverseProcess_revFiltration {n : ℕ} (T M : ℝ)
    (f : (Fin n → Bool) → ℝ) (t : ℝ) :
    @Measurable (CubePoissonSpace n) (Fin n → Bool) (revFiltration n M t) _
      (reverseProcess T M f t) :=
  measurable_jumpFoldLe_revFiltration T M (fun ω ↦ ω.1) (revStep T f)
    measurable_fst (measurable_revStep T f) (fun _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)

/-- Dynkin's formula for the unperturbed reverse heat process $V_t$ on $[a, b]$. -/
theorem dynkin_reverseProcess {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a b T M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hM : 0 < M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ t ∈ Set.Icc a b, ∀ i x, revJumpRate T t f i x ≤ M)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M a] A)
    (h h' : ℝ → (Fin n → Bool) → ℝ)
    (hh : ∀ y, ∀ t ∈ Set.Icc a b, HasDerivAt (fun s ↦ h s y) (h' t y) t)
    (hh'_cont : ∀ y, ContinuousOn (fun t ↦ h' t y) (Set.Icc a b)) :
    ∫ ω in A, (h b (reverseProcess T M f b ω) - h a (reverseProcess T M f a ω))
        ∂(cubePoissonMeasure μ₀ T M) =
      ∫ t in Set.Ioc a b, ∫ ω in A, (h' t (reverseProcessPre T M f t ω) +
        revGen T t f (h t) (reverseProcessPre T M f t ω)) ∂(cubePoissonMeasure μ₀ T M) := by
  have h1 := dynkin_jumpFold_interval μ₀ ha hab hbT hM (fun ω ↦ ω.1) (revStep T f)
    measurable_fst (measurable_revStep T f) (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ _ _ _ _ _ _ _ _ _ _ ↦ rfl) hA h h' hh hh'_cont
  refine h1.trans (setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
    setIntegral_congr_fun (revFiltration_le n M a A hA) fun ω _ ↦ ?_)
  have htIcc := Set.Ioc_subset_Icc_self ht
  have hM_t : ∀ i, revJumpRate T t f i (reverseProcessPre T M f t ω) ≤ M :=
    fun i ↦ hM_rate t htIcc i _
  have hj := integral_Ioc_jump_eq_jointGen hf (ht.2.trans hbT) le_rfl zero_lt_one false
    (fun _ v ↦ h t v) (reverseProcessPre T M f t ω) (reverseProcessPre T M f t ω)
    hM_t (fun i ↦ by
      rw [coupledJumpRate_def]; simp [← revJumpRate_def, hM_t i])
  simp only [reverseProcessPre_def, revStep_def, coupledJumpRate_def, revJumpRate_def,
    jointGen_def, syncJointGen_def, diffXY_def, revGen_def, Bool.false_eq_true, ↓reduceIte,
    add_zero] at *
  congr 1

/-- Backward Markov transition operator $P_{a, b}^{\mathrm{rev}} \psi(x) :=
\mathbb{E}[\psi(V_b) \mid V_a = x]$. -/
def revTransitionOp {n : ℕ} (T a b : ℝ) (f ψ : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  heatFlow (b - a) (fun y ↦ ψ y * heatFlow (T - b) f y) x / heatFlow (T - a) f x

/-- Definitional unfolding of `revTransitionOp`. -/
lemma revTransitionOp_def {n : ℕ} (T a b : ℝ) (f ψ : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    revTransitionOp T a b f ψ x =
      heatFlow (b - a) (fun y ↦ ψ y * heatFlow (T - b) f y) x / heatFlow (T - a) f x := rfl

lemma revTransitionOp_self {n : ℕ} {T b : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) (hb : b ≤ T) (ψ : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    revTransitionOp T b b f ψ x = ψ x := by
  rw [revTransitionOp_def, sub_self, heatFlow_zero]
  exact mul_div_cancel_right₀ (ψ x) (heatFlow_pos hf (sub_nonneg.mpr hb) x).ne'

lemma revTransitionOp_nonneg {n : ℕ} {T a b : ℝ} (hab : a ≤ b) (hbT : b ≤ T)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) {ψ : (Fin n → Bool) → ℝ}
    (hψ : ∀ z, 0 ≤ ψ z) (x : Fin n → Bool) :
    0 ≤ revTransitionOp T a b f ψ x := by
  rw [revTransitionOp_def]
  exact div_nonneg (heatFlow_nonneg
    (fun y ↦ mul_nonneg (hψ y) (heatFlow_nonneg (fun z ↦ (hf z).le) (sub_nonneg.mpr hbT) y))
    (sub_nonneg.mpr hab) x) (heatFlow_pos hf (sub_nonneg.mpr (hab.trans hbT)) x).le

lemma hasDerivAt_revTransitionOp {n : ℕ} {T b t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) (hbT : b ≤ T) (htb : t ≤ b)
    (ψ : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    HasDerivAt (fun s ↦ revTransitionOp T s b f ψ x)
      (-(revGen T t f (revTransitionOp T t b f ψ) x)) t := by
  have hpos : ∀ z : Fin n → Bool, heatFlow (T - t) f z ≠ 0 :=
    fun z ↦ (heatFlow_pos hf (sub_nonneg.mpr (htb.trans hbT)) z).ne'
  let g₁ : (Fin n → Bool) → ℝ := fun y ↦ ψ y * heatFlow (T - b) f y
  refine (((hasDerivAt_heatFlow g₁ x (b - t)).comp t (((hasDerivAt_const t b).sub
    (hasDerivAt_id t)).congr_deriv (show (0 : ℝ) - 1 = -1 by ring))).fun_div
      ((hasDerivAt_heatFlow f x (T - t)).comp t
        (((hasDerivAt_const t T).sub (hasDerivAt_id t)).congr_deriv
          (show (0 : ℝ) - 1 = -1 by ring)))
      (hpos x)).congr_deriv ?_
  rw [cubeLaplacian_eq_half_sum_sub_flipCoord, cubeLaplacian_eq_half_sum_sub_flipCoord,
    revGen_def, revTransitionOp_def]
  simp only [Function.comp_apply, mul_neg_one, neg_neg, div_eq_mul_inv, one_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hx0 := hpos x; have hi0 := hpos (flipCoord x i)
  simp only [revTransitionOp_def, edgeRatio_def, g₁]; field_simp [hx0, hi0]; ring

/-- Markov property of the unperturbed reverse heat process $V_t$:
$\mathbb{E}[\psi(V_b) \mid \mathcal{F}_a] = P_{a, b}^{\mathrm{rev}}\psi(V_a)$. -/
theorem condExp_reverseProcess_eq {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {a b T M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hM : 0 < M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ t ∈ Set.Icc a b, ∀ i x, revJumpRate T t f i x ≤ M)
    (ψ : (Fin n → Bool) → ℝ) :
    (cubePoissonMeasure μ₀ T M)[fun ω ↦ ψ (reverseProcess T M f b ω) | revFiltration n M a] =ᵐ[
      cubePoissonMeasure μ₀ T M]
      fun ω ↦ revTransitionOp T a b f ψ (reverseProcess T M f a ω) := by
  let μ := cubePoissonMeasure μ₀ T M
  have hg_meas : Measurable[revFiltration n M a]
      (fun ω ↦ revTransitionOp T a b f ψ (reverseProcess T M f a ω)) :=
    (Measurable.of_discrete : Measurable (revTransitionOp T a b f ψ)).comp
      (measurable_reverseProcess_revFiltration T M f a)
  have hint_b : Integrable (fun ω ↦ ψ (reverseProcess T M f b ω)) μ :=
    integrable_comp_finite μ ((measurable_reverseProcess T M f).comp
      ((measurable_const (a := b)).prodMk measurable_id)) ψ
  have hint_a : Integrable (fun ω ↦ revTransitionOp T a b f ψ (reverseProcess T M f a ω)) μ :=
    integrable_comp_finite μ ((measurable_reverseProcess T M f).comp
      ((measurable_const (a := a)).prodMk measurable_id)) (revTransitionOp T a b f ψ)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (revFiltration_le n M a) hint_b
    (fun _ _ _ ↦ hint_a.integrableOn) (fun A hA _ ↦ ?_)
    hg_meas.aestronglyMeasurable).symm
  rw [← sub_eq_zero, ← integral_sub hint_a.integrableOn hint_b.integrableOn]
  simp_rw [show ∀ ω, revTransitionOp T a b f ψ (reverseProcess T M f a ω) -
      ψ (reverseProcess T M f b ω) = -(revTransitionOp T b b f ψ (reverseProcess T M f b ω) -
        revTransitionOp T a b f ψ (reverseProcess T M f a ω)) from
      fun ω ↦ by rw [revTransitionOp_self hf hbT ψ]; ring,
    integral_neg, neg_eq_zero]
  rw [dynkin_reverseProcess μ₀ ha hab hbT hM hf hM_rate hA
    (fun s x ↦ revTransitionOp T s b f ψ x)
    (fun s x ↦ -(revGen T s f (revTransitionOp T s b f ψ) x))
    (fun x t ht ↦ hasDerivAt_revTransitionOp hf hbT ht.2 ψ x)
    (fun x ↦ ContinuousOn.neg <| continuousOn_iff_continuous_domRestrict.mpr <| by
      simp only [revGen_def]
      have hcont_op : ∀ y, Continuous (fun s : Set.Icc a b ↦ revTransitionOp T s.1 b f ψ y) :=
        fun y ↦ continuous_iff_continuousAt.mpr fun ⟨s, hs⟩ ↦
          ContinuousAt.comp (g := fun s : ℝ ↦ revTransitionOp T s b f ψ y) (f := Subtype.val)
            (hasDerivAt_revTransitionOp hf hbT hs.2 ψ y).continuousAt continuousAt_subtype_val
      exact continuous_const.mul (continuous_sum_univ Finset.univ _ fun i _ ↦
        (continuous_edgeRatio_subtype hbT hf i x).mul
          ((hcont_op (flipCoord x i)).sub (hcont_op x))))]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦
    setIntegral_eq_zero_of_forall_eq_zero fun ω _ ↦ by ring

private lemma integral_fst_cubePoissonMeasure {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] (T M : ℝ) (g : (Fin n → Bool) → ℝ) :
    ∫ ω, g ω.1 ∂(cubePoissonMeasure μ₀ T M) = ∫ x, g x ∂μ₀ := by
  rw [cubePoissonMeasure_def, integral_prod _ (integrable_comp_finite _ measurable_fst g)]
  simp

private lemma integral_heatDensityMeasure {n : ℕ} {t : ℝ} {f : (Fin n → Bool) → ℝ}
    (hf : ∀ x, 0 ≤ f x) (ht : 0 ≤ t) (g : (Fin n → Bool) → ℝ) :
    ∫ x, g x ∂(heatDensityMeasure t f) =
      BooleanFunction.cubeExpect (fun x ↦ g x * heatFlow t f x) := by
  have : IsFiniteMeasure (heatDensityMeasure t f) := by
    refine ⟨?_⟩
    rw [heatDensityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      cubeUniformMeasure_def, lintegral_smul_measure, smul_eq_mul, lintegral_fintype]
    simp only [Measure.count_singleton, mul_one]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.inv_lt_top.mpr (by norm_num)))
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)
  rw [integral_fintype (f := g) (integrable_comp_finite (heatDensityMeasure t f) measurable_id g),
    cubeExpect_eq_sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [heatDensityMeasure_real_singleton hf ht x, smul_eq_mul]
  ring

/-- Marginal law of $V_b$ started from $\nu_T = P_T f$: $\mathbb{E}[\psi(V_b)] =
\mathbb{E}_{X \sim \nu_{T - b}}[\psi(X)]$. -/
theorem law_reverseProcess_eq_heatDensityMeasure {n : ℕ} {b T M : ℝ}
    (hb0 : 0 ≤ b) (hbT : b ≤ T) (hM : 0 < M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (hf1 : BooleanFunction.cubeExpect f = 1)
    (hM_rate : ∀ t ∈ Set.Icc 0 b, ∀ i x, revJumpRate T t f i x ≤ M)
    (ψ : (Fin n → Bool) → ℝ) :
    ∫ ω, ψ (reverseProcess T M f b ω)
        ∂(cubePoissonMeasure (heatDensityMeasure T f) T M) =
      BooleanFunction.cubeExpect (fun y ↦ ψ y * heatFlow (T - b) f y) := by
  have hT0 : 0 ≤ T := hb0.trans hbT
  have : IsProbabilityMeasure (heatDensityMeasure T f) :=
    isProbabilityMeasure_heatDensityMeasure (fun x ↦ (hf x).le) hf1 hT0
  rw [← integral_condExp (revFiltration_le n M 0),
    integral_congr_ae (condExp_reverseProcess_eq _ le_rfl hb0 hbT hM hf hM_rate ψ),
    show (fun ω ↦ revTransitionOp T 0 b f ψ (reverseProcess T M f 0 ω)) =
      fun ω ↦ revTransitionOp T 0 b f ψ ω.1 from
        funext fun ω ↦ by rw [reverseProcess_zero T M f le_rfl],
    integral_fst_cubePoissonMeasure, integral_heatDensityMeasure (fun x ↦ (hf x).le) hT0,
    show (fun x ↦ revTransitionOp T 0 b f ψ x * heatFlow T f x) =
      heatFlow b (fun y ↦ ψ y * heatFlow (T - b) f y) from funext fun x ↦ by
        rw [revTransitionOp_def, sub_zero, sub_zero]
        exact div_mul_cancel₀ _ (heatFlow_pos hf hT0 x).ne',
    cubeExpect_heatFlow]

private lemma heatFlow_indicator_eq_noiseKernel {n : ℕ} (r : ℝ) (zeta x : Fin n → Bool) :
    heatFlow r (fun y : Fin n → Bool ↦ if y = zeta then (1 : ℝ) else 0) x =
      BooleanFunction.noiseKernel (Real.exp (-r)) x zeta := by
  classical
  rw [heatFlow_apply, BooleanFunction.noiseOp_eq_sum_noiseKernel, ← sum_boolCube_eq,
    Finset.sum_eq_single zeta (fun _ _ hy ↦ by simp [hy])
      (fun h ↦ absurd (Finset.mem_univ zeta) h)]
  simp

/-- Conditional terminal law $\mathbb{P}(V_T = \zeta \mid \mathcal{F}_a) = H_a^\zeta(V_a)$. -/
theorem condExp_terminalState_eq_terminalLikelihood {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a T M : ℝ} (ha : 0 ≤ a) (haT : a ≤ T) (hM : 0 < M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ t ∈ Set.Icc a T, ∀ i x, revJumpRate T t f i x ≤ M)
    (zeta : Fin n → Bool) :
    (cubePoissonMeasure μ₀ T M)[
        fun ω ↦ if reverseProcess T M f T ω = zeta then (1 : ℝ) else 0 | revFiltration n M a] =ᵐ[
      cubePoissonMeasure μ₀ T M]
      fun ω ↦ terminalLikelihood T a f zeta (reverseProcess T M f a ω) := by
  classical
  refine (condExp_reverseProcess_eq μ₀ ha haT le_rfl hM hf hM_rate
    (fun y ↦ if y = zeta then 1 else 0)).trans (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [revTransitionOp_def, sub_self, heatFlow_zero, heatFlow_apply,
    BooleanFunction.noiseOp_eq_sum_noiseKernel, ← sum_boolCube_eq,
    Finset.sum_eq_single zeta (fun _ _ hy ↦ by simp [hy])
      (fun h ↦ absurd (Finset.mem_univ zeta) h)]
  simp [terminalLikelihood_def, mul_comm]

/-- Existence of a uniform rate ceiling $M \ge \kappa_a$ dominating $\frac{1}{2} Y_i(t, x)$
for all $t \le T$ when $f > 0$. -/
theorem exists_dominatingRate_ge_kappa {n : ℕ} (a T : ℝ) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) :
    ∃ M : ℝ, kappa a ≤ M ∧ ∀ t ≤ T, ∀ i x, revJumpRate T t f i x ≤ M := by
  classical
  have hne : (Finset.univ : Finset (Fin n → Bool)).Nonempty :=
    ⟨fun _ ↦ false, Finset.mem_univ _⟩
  let fmin : ℝ := Finset.univ.inf' hne f
  let fmax : ℝ := Finset.univ.sup' hne f
  have hfmin_pos : 0 < fmin := (Finset.lt_inf'_iff hne).mpr fun z _ ↦ hf z
  have h_bounds : ∀ r : ℝ, 0 ≤ r → ∀ x : Fin n → Bool,
      fmin ≤ heatFlow r f x ∧ heatFlow r f x ≤ fmax := fun r hr x ↦ by
    have hρ : |Real.exp (-r)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos (-r))]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)
    have hsum1 :
        (∑ y : Fin n → Bool, BooleanFunction.noiseKernel (Real.exp (-r)) x y) = 1 := by
      rw [sum_boolCube_eq]
      simp
    rw [heatFlow_apply, BooleanFunction.noiseOp_eq_sum_noiseKernel, ← sum_boolCube_eq]
    refine ⟨?_, ?_⟩
    · calc fmin = (∑ y : Fin n → Bool, BooleanFunction.noiseKernel (Real.exp (-r)) x y) *
              fmin := by rw [hsum1, one_mul]
        _ = ∑ y : Fin n → Bool, BooleanFunction.noiseKernel (Real.exp (-r)) x y * fmin := by
              rw [Finset.sum_mul]
        _ ≤ ∑ y : Fin n → Bool, BooleanFunction.noiseKernel (Real.exp (-r)) x y * f y :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
                (Finset.inf'_le f (Finset.mem_univ y))
                (BooleanFunction.noiseKernel_nonneg hρ x y)
    · calc (∑ y : Fin n → Bool, BooleanFunction.noiseKernel (Real.exp (-r)) x y * f y)
          ≤ ∑ y : Fin n → Bool, BooleanFunction.noiseKernel (Real.exp (-r)) x y * fmax :=
              Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' f (Finset.mem_univ y))
                (BooleanFunction.noiseKernel_nonneg hρ x y)
        _ = (∑ y : Fin n → Bool, BooleanFunction.noiseKernel (Real.exp (-r)) x y) * fmax := by
              rw [← Finset.sum_mul]
        _ = fmax := by rw [hsum1, one_mul]
  refine ⟨max (kappa a) ((1 / 2 : ℝ) * (fmax / fmin)), le_max_left _ _, fun t ht i x ↦ ?_⟩
  have h1 := h_bounds (T - t) (sub_nonneg.mpr ht) (flipCoord x i)
  have h2 := h_bounds (T - t) (sub_nonneg.mpr ht) x
  have hrat : edgeRatio T t f i x ≤ fmax / fmin := by
    rw [edgeRatio_def]
    exact div_le_div₀ ((hfmin_pos.le.trans h1.1).trans h1.2) h1.2 hfmin_pos h2.1
  have hmul : (1 / 2 : ℝ) * edgeRatio T t f i x ≤ (1 / 2 : ℝ) * (fmax / fmin) :=
    mul_le_mul_of_nonneg_left hrat (by norm_num)
  rw [revJumpRate_def]
  linarith [le_max_right (kappa a) ((1 / 2 : ℝ) * (fmax / fmin))]

/-- Strict positivity $\mathbb{P}(V_T = \zeta) > 0$ when $T > 0$, $f > 0$, and $M$ dominates
the reverse jump rates on $[0, T]$. -/
theorem terminalState_measure_pos {n : ℕ} (μ₀ : Measure (Fin n → Bool)) [IsProbabilityMeasure μ₀]
    {T M : ℝ} (hT : 0 < T) (hM : 0 < M) {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ t ∈ Set.Icc 0 T, ∀ i x, revJumpRate T t f i x ≤ M) (zeta : Fin n → Bool) :
    0 < cubePoissonMeasure μ₀ T M {ω | reverseProcess T M f T ω = zeta} := by
  classical
  let μ := cubePoissonMeasure μ₀ T M
  let E : Set (CubePoissonSpace n) := {ω | reverseProcess T M f T ω = zeta}
  have hVT_m : Measurable (reverseProcess T M f T) :=
    (measurable_reverseProcess_revFiltration T M f T).mono (revFiltration_le n M T) le_rfl
  have hEm : MeasurableSet E := hVT_m (measurableSet_singleton zeta)
  have hcond := condExp_terminalState_eq_terminalLikelihood μ₀ le_rfl hT.le hM hf hM_rate zeta
  have hint2 : Integrable (fun ω ↦ terminalLikelihood T 0 f zeta (reverseProcess T M f 0 ω)) μ :=
    integrable_comp_finite μ
      ((measurable_reverseProcess_revFiltration T M f 0).mono (revFiltration_le n M 0) le_rfl)
      (terminalLikelihood T 0 f zeta)
  have hne : (Finset.univ : Finset (Fin n → Bool)).Nonempty := ⟨zeta, Finset.mem_univ zeta⟩
  let c : ℝ := Finset.univ.inf' hne (fun x ↦ terminalLikelihood T 0 f zeta x)
  have hc_pos : 0 < c :=
    (Finset.lt_inf'_iff hne).mpr fun x _ ↦ terminalLikelihood_pos hf hT zeta x
  have hreal_eq : μ.real E =
      ∫ ω, terminalLikelihood T 0 f zeta (reverseProcess T M f 0 ω) ∂μ := by
    calc μ.real E = ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
            rw [integral_indicator_const (1 : ℝ) hEm, smul_eq_mul, mul_one]
      _ = ∫ ω, (if reverseProcess T M f T ω = zeta then (1 : ℝ) else 0) ∂μ := by
            congr 1; ext ω; by_cases hω : reverseProcess T M f T ω = zeta <;> simp [E, hω]
      _ = ∫ ω, μ[fun ω' ↦ if reverseProcess T M f T ω' = zeta then (1 : ℝ) else 0 |
              revFiltration n M 0] ω ∂μ := (integral_condExp (revFiltration_le n M 0)).symm
      _ = ∫ ω, terminalLikelihood T 0 f zeta (reverseProcess T M f 0 ω) ∂μ :=
            integral_congr_ae hcond
  have hc_le : c ≤ μ.real E := by
    rw [hreal_eq, ← show (∫ _ : CubePoissonSpace n, c ∂μ) = c by simp]
    refine integral_mono (integrable_const c) hint2 fun ω ↦
      Finset.inf'_le (fun x ↦ terminalLikelihood T 0 f zeta x) (Finset.mem_univ _)
  have hreal_pos : 0 < μ.real E := hc_pos.trans_le hc_le
  exact pos_iff_ne_zero.mpr fun h0 ↦ hreal_pos.not_ge (by
    change μ E = 0 at h0
    simp [Measure.real_def, h0])

/-- Under `hM_rate` on `[0, T]`, the conditioned measure
$\mathbb{P}^\zeta = \mathbb{P}(\cdot \mid V_T = \zeta)$ is a probability measure. -/
lemma isProbabilityMeasure_cond_terminalState {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {T M : ℝ} (hT : 0 < T) (hM : 0 < M) {f : (Fin n → Bool) → ℝ}
    (hf : ∀ z, 0 < f z) (hM_rate : ∀ t ∈ Set.Icc 0 T, ∀ i x, revJumpRate T t f i x ≤ M)
    (zeta : Fin n → Bool) :
    IsProbabilityMeasure
      ((cubePoissonMeasure μ₀ T M)[|{ω | reverseProcess T M f T ω = zeta}]) :=
  ProbabilityTheory.cond_isProbabilityMeasure
    (terminalState_measure_pos μ₀ hT hM hf hM_rate zeta).ne'

lemma integral_invDensity_eq_one {n : ℕ} {t T M : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) (hM : 0 < M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (hf1 : BooleanFunction.cubeExpect f = 1)
    (hM_rate : ∀ s ∈ Set.Icc 0 t, ∀ i x, revJumpRate T s f i x ≤ M) :
    ∫ ω, invDensity T t f (reverseProcess T M f t ω)
        ∂(cubePoissonMeasure (heatDensityMeasure T f) T M) = 1 := by
  rw [law_reverseProcess_eq_heatDensityMeasure ht0 htT hM hf hf1 hM_rate]
  simp only [invDensity_def]
  rw [show (fun y ↦ (heatFlow (T - t) f y)⁻¹ * heatFlow (T - t) f y) = fun _ ↦ 1 from
    funext fun y ↦ inv_mul_cancel₀ (heatFlow_pos hf (sub_nonneg.mpr htT) y).ne',
    BooleanFunction.cubeExpect_const]

/-- Martingale set-integral invariance of the reciprocal heat density $g_t(V_t) = e^{-F_t(V_t)}$. -/
theorem invDensity_martingale_setIntegral_eq {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a b T M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hM : 0 < M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ t ∈ Set.Icc a b, ∀ i x, revJumpRate T t f i x ≤ M)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M a] A) :
    ∫ ω in A, invDensity T b f (reverseProcess T M f b ω) ∂(cubePoissonMeasure μ₀ T M) =
      ∫ ω in A, invDensity T a f (reverseProcess T M f a ω) ∂(cubePoissonMeasure μ₀ T M) := by
  have hint_b : Integrable (fun ω ↦ invDensity T b f (reverseProcess T M f b ω))
      (cubePoissonMeasure μ₀ T M) :=
    integrable_comp_finite _ ((measurable_reverseProcess T M f).comp
      ((measurable_const (a := b)).prodMk measurable_id)) (invDensity T b f)
  have hint_a : Integrable (fun ω ↦ invDensity T a f (reverseProcess T M f a ω))
      (cubePoissonMeasure μ₀ T M) :=
    integrable_comp_finite _ ((measurable_reverseProcess T M f).comp
      ((measurable_const (a := a)).prodMk measurable_id)) (invDensity T a f)
  rw [← sub_eq_zero, ← integral_sub hint_b.integrableOn hint_a.integrableOn,
    dynkin_reverseProcess μ₀ ha hab hbT hM hf hM_rate hA
      (fun s x ↦ invDensity T s f x)
      (fun s x ↦ -(revGen T s f (invDensity T s f) x))
      (fun x t ht ↦ hasDerivAt_invDensity_add_revGen hf (ht.2.trans hbT) x)
      (fun x ↦ ContinuousOn.neg <| continuousOn_iff_continuous_domRestrict.mpr <| by
        simp only [revGen_def, invDensity_def]
        have hcont_inv : ∀ y, Continuous (fun s : Set.Icc a b ↦ (heatFlow (T - s.1) f y)⁻¹) :=
          fun y ↦ ((continuous_heatFlow_sub T f y).comp continuous_subtype_val).inv₀
            fun ⟨s, hs⟩ ↦ (heatFlow_pos hf (sub_nonneg.mpr (hs.2.trans hbT)) y).ne'
        exact continuous_const.mul (continuous_sum_univ Finset.univ _ fun i _ ↦
          (continuous_edgeRatio_subtype hbT hf i x).mul
            ((hcont_inv (flipCoord x i)).sub (hcont_inv x))))]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦
    setIntegral_eq_zero_of_forall_eq_zero fun ω _ ↦ by ring

/-- Conditional Markov bound $\mathbb{P}(A \cap \{F_b(V_b) \le L\}) \le
\mathbb{E}[\mathbf{1}_A e^{L - F_a(V_a)}]$ from the reciprocal density martingale. -/
theorem prob_revLogDensity_le_of_setIntegral {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a b T M : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hM : 0 < M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z)
    (hM_rate : ∀ t ∈ Set.Icc a b, ∀ i x, revJumpRate T t f i x ≤ M)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M a] A) (L : ℝ) :
    (cubePoissonMeasure μ₀ T M).real
        (A ∩ {ω | revLogDensity T b f (reverseProcess T M f b ω) ≤ L}) ≤
      ∫ ω in A, Real.exp (L - revLogDensity T a f (reverseProcess T M f a ω))
        ∂(cubePoissonMeasure μ₀ T M) := by
  let μ := cubePoissonMeasure μ₀ T M
  let E := {ω : CubePoissonSpace n | revLogDensity T b f (reverseProcess T M f b ω) ≤ L}
  have hAm : MeasurableSet A := revFiltration_le n M a A hA
  have hEm : MeasurableSet E := measurableSet_le
    ((Measurable.of_discrete : Measurable (revLogDensity T b f)).comp
      ((measurable_reverseProcess T M f).comp
        ((measurable_const (a := b)).prodMk measurable_id)))
    measurable_const
  have hind : (A ∩ E).indicator (fun _ ↦ (1 : ℝ)) ≤
      A.indicator (fun ω ↦ Real.exp L * invDensity T b f (reverseProcess T M f b ω)) := by
    intro ω
    by_cases hωA : ω ∈ A
    · by_cases hωE : ω ∈ E
      · simp only [Set.mem_inter_iff, hωA, hωE, and_self, Set.indicator_of_mem, invDensity_def]
        have hpos := heatFlow_pos hf (sub_nonneg.mpr hbT) (reverseProcess T M f b ω)
        have hωE' : revLogDensity T b f (reverseProcess T M f b ω) ≤ L := hωE
        rw [revLogDensity_def] at hωE'
        have hle : heatFlow (T - b) f (reverseProcess T M f b ω) ≤ Real.exp L := by
          simpa [Real.exp_log hpos] using Real.exp_le_exp.mpr hωE'
        calc (1 : ℝ) = Real.exp L * (Real.exp L)⁻¹ :=
              (mul_inv_cancel₀ (Real.exp_pos L).ne').symm
          _ ≤ Real.exp L * (heatFlow (T - b) f (reverseProcess T M f b ω))⁻¹ :=
              mul_le_mul_of_nonneg_left ((inv_le_inv₀ (Real.exp_pos L) hpos).mpr hle)
                (Real.exp_pos L).le
      · simp only [Set.mem_inter_iff, hωA, hωE, and_false, not_false_eq_true,
          Set.indicator_of_notMem, Set.indicator_of_mem, invDensity_def]
        exact mul_nonneg (Real.exp_pos L).le
          (inv_nonneg.mpr (heatFlow_pos hf (sub_nonneg.mpr hbT) _).le)
    · simp [hωA]
  have hint_lhs : Integrable ((A ∩ E).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).integrableOn.integrable_indicator (hAm.inter hEm)
  have hint_rhs : Integrable
      (A.indicator fun ω ↦ Real.exp L * invDensity T b f (reverseProcess T M f b ω)) μ :=
    (integrable_comp_finite μ ((measurable_reverseProcess T M f).comp
      ((measurable_const (a := b)).prodMk measurable_id))
      (fun x ↦ Real.exp L * invDensity T b f x)).integrableOn.integrable_indicator hAm
  calc μ.real (A ∩ E)
      = ∫ ω, (A ∩ E).indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
          rw [integral_indicator_const (1 : ℝ) (hAm.inter hEm), smul_eq_mul, mul_one]
    _ ≤ ∫ ω, A.indicator
          (fun ω ↦ Real.exp L * invDensity T b f (reverseProcess T M f b ω)) ω ∂μ :=
          integral_mono hint_lhs hint_rhs hind
    _ = Real.exp L * ∫ ω in A, invDensity T b f (reverseProcess T M f b ω) ∂μ := by
          rw [integral_indicator hAm, integral_const_mul]
    _ = Real.exp L * ∫ ω in A, invDensity T a f (reverseProcess T M f a ω) ∂μ := by
          rw [invDensity_martingale_setIntegral_eq μ₀ ha hab hbT hM hf hM_rate hA]
    _ = ∫ ω in A, Real.exp (L - revLogDensity T a f (reverseProcess T M f a ω)) ∂μ := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun hAm fun ω _ ↦ ?_
          rw [invDensity_def, revLogDensity_def, Real.exp_sub,
            Real.exp_log (heatFlow_pos hf (sub_nonneg.mpr (hab.trans hbT)) _), div_eq_mul_inv]

/-! ### 4. Diagonal Bridge Starting Representation (`eq:bridge-starting-identity`) -/

private lemma one_add_mul_boolSign_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (b₁ b₂ : Bool) :
    0 < 1 + c * (σ b₁ * σ b₂) := by
  rcases boolSign_eq_one_or_neg_one b₁ with h1 | h1 <;>
    rcases boolSign_eq_one_or_neg_one b₂ with h2 | h2 <;>
    simp only [h1, h2] <;> linarith

private def piSuccCubeEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun x := (x 0, fun i ↦ x i.succ)
  invFun p := Fin.cases p.1 p.2
  left_inv x := by ext i; cases i using Fin.cases <;> rfl
  right_inv p := by rcases p with ⟨b, y⟩; ext <;> rfl

private lemma sum_boolCube_prod_factor :
    ∀ (n : ℕ) (g : Fin n → Bool → ℝ),
      (∑ x : Fin n → Bool, ∏ i : Fin n, g i (x i)) =
        ∏ i : Fin n, (g i false + g i true)
  | 0, g => by rw [Fintype.sum_unique, Fin.prod_univ_zero, Fin.prod_univ_zero]
  | n + 1, g => by
    rw [← (piSuccCubeEquiv n).symm.sum_comp, Fintype.sum_prod_type]
    have hsplit : ∀ (b : Bool) (y : Fin n → Bool),
        (∏ i : Fin (n + 1), g i ((piSuccCubeEquiv n).symm (b, y) i)) =
          g 0 b * ∏ i : Fin n, g i.succ (y i) := fun b y ↦ by rw [Fin.prod_univ_succ]; rfl
    simp_rw [hsplit, ← Finset.mul_sum, sum_boolCube_prod_factor n (fun i ↦ g i.succ)]
    rw [← Finset.sum_mul, Fintype.sum_bool, add_comm (g 0 true),
      ← Fin.prod_univ_succ (fun i ↦ g i false + g i true)]

private def diagProdWeight {n : ℕ} (z : Fin n → ℝ) (x : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, (1 + z i * σ (x i)) / 2

private lemma sum_diagProdWeight_mul_walshChar {n : ℕ} (z : Fin n → ℝ) (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, diagProdWeight z x * BooleanFunction.walshChar S x) = ∏ i ∈ S, z i := by
  have hprod : ∀ x : Fin n → Bool,
      diagProdWeight z x * BooleanFunction.walshChar S x =
        ∏ i : Fin n, ((1 + z i * σ (x i)) / 2 * if i ∈ S then σ (x i) else 1) := fun x ↦ by
    rw [diagProdWeight, BooleanFunction.walshChar_def, Finset.prod_mul_distrib]
    simp only [Finset.prod_ite_mem, Finset.univ_inter]
  rw [Finset.sum_congr rfl (fun x _ ↦ hprod x),
    sum_boolCube_prod_factor n (fun i b ↦ (1 + z i * σ b) / 2 * if i ∈ S then σ b else 1)]
  have hfac : ∀ i : Fin n,
      ((1 + z i * σ false) / 2 * (if i ∈ S then σ false else 1) +
        (1 + z i * σ true) / 2 * (if i ∈ S then σ true else 1)) =
        if i ∈ S then z i else 1 := fun i ↦ by
    by_cases hi : i ∈ S <;> simp [hi] <;> ring
  simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter]

private lemma multilinearExt_eq_sum_diagProdWeight {n : ℕ}
    (φ : (Fin n → Bool) → ℝ) (z : Fin n → ℝ) :
    (∑ x : Fin n → Bool, diagProdWeight z x * φ x) = multilinearExt φ z := by
  have hexp : ∀ x : Fin n → Bool,
      diagProdWeight z x * φ x =
        ∑ S : Finset (Fin n), BooleanFunction.fourierCoeff φ S *
          (diagProdWeight z x * BooleanFunction.walshChar S x) := fun x ↦ by
    rw [BooleanFunction.fourier_inversion φ x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm, multilinearExt_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.mul_sum, sum_diagProdWeight_mul_walshChar]

/-- Diagonal Boolean bridge representation `eq:bridge-starting-identity`:
$q_t^\zeta(x, x) = \sum_y (K_{\gamma_t}(x, y) K_a(y, \zeta) / K_{a\gamma_t}(x, \zeta)) \phi(y)$.
-/
theorem bridgeVal_diag_eq {n : ℕ} {a To t : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (ht : t ≤ To)
    (φ : (Fin n → Bool) → ℝ) (x zeta : Fin n → Bool) :
    bridgeVal a To t φ x x zeta =
      ∑ y : Fin n → Bool,
        (BooleanFunction.noiseKernel (bridgeGamma To t) x y *
          BooleanFunction.noiseKernel a y zeta /
          BooleanFunction.noiseKernel (a * bridgeGamma To t) x zeta) * φ y := by
  set γ : ℝ := bridgeGamma To t
  have hγ0 : 0 < γ := bridgeGamma_pos To t
  have hγ1 : γ ≤ 1 := bridgeGamma_le_one ht
  have haγ0 : 0 < a * γ := mul_pos ha0 hγ0
  have haγ1 : a * γ < 1 := by nlinarith
  have hfac : ∀ (i : Fin n) (y : Fin n → Bool),
      ((1 + γ * σ (x i) * σ (y i)) / 2 * ((1 + a * σ (y i) * σ (zeta i)) / 2)) /
        ((1 + a * γ * σ (x i) * σ (zeta i)) / 2) =
      (1 + bridgeMeanVec a To t x x zeta i * σ (y i)) / 2 := fun i y ↦ by
    have hm := bridge_rational_identity (a := a) (To := To) (t := t)
      (ε := σ (x i) * σ (zeta i)) (y := σ (x i)) ha0 ha1 ht
      (by
        rcases boolSign_eq_one_or_neg_one (x i) with h1 | h1 <;>
          rcases boolSign_eq_one_or_neg_one (zeta i) with h2 | h2 <;>
          simp only [h1, h2] <;> norm_num)
      (boolSign_eq_one_or_neg_one (x i))
    have hm' : bridgeMeanVec a To t x x zeta i =
        σ (x i) * (γ + a * (σ (x i) * σ (zeta i))) /
          (1 + a * γ * (σ (x i) * σ (zeta i))) := by
      rw [bridgeMeanVec_apply, bridgeMeanCoord_def]
      dsimp only [γ]
      convert hm using 2; ring
    rw [hm']
    have hd1 : 1 + a * γ ≠ 0 := by nlinarith
    have hd2 : 1 + -(γ * a) ≠ 0 := by nlinarith
    rcases boolSign_eq_one_or_neg_one (x i) with hx | hx <;>
      rcases boolSign_eq_one_or_neg_one (y i) with hy | hy <;>
      rcases boolSign_eq_one_or_neg_one (zeta i) with hz | hz
    · simp only [hx, hy, hz]; field_simp [hd1]; ring
    · simp only [hx, hy, hz]; field_simp [hd2]; ring
    · simp only [hx, hy, hz]; field_simp [hd1]; ring
    · simp only [hx, hy, hz]; field_simp [hd2]; ring
    · simp only [hx, hy, hz]; field_simp [hd2]; ring
    · simp only [hx, hy, hz]; field_simp [hd1]; ring
    · simp only [hx, hy, hz]; field_simp [hd2]; ring
    · simp only [hx, hy, hz]; field_simp [hd1]; ring
  rw [bridgeVal_def, ← multilinearExt_eq_sum_diagProdWeight]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  congr 1
  rw [diagProdWeight, BooleanFunction.noiseKernel_def, BooleanFunction.noiseKernel_def,
    BooleanFunction.noiseKernel_def, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (hfac i y).symm

/-- Diagonal Duhamel evaluation identity $U_t(x, x) = P_{t, T_{\mathrm{o}}}^{\mathrm{rev}} \phi(x)$
for $t \le T_{\mathrm{o}}$. -/
theorem duhamelVal_diag_eq_revTransitionOp {n : ℕ} {a To T t : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) (ht : t ≤ To) {f : (Fin n → Bool) → ℝ}
    (φ : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    duhamelVal a To T t f φ x x = revTransitionOp T t To f φ x := by
  have htT_lt : t < T := by linarith [Real.log_neg ha0 ha1]
  have hrho_eq : Real.exp (-(T - t)) = a * bridgeGamma To t := by
    rw [bridgeGamma_def, hT,
      show -((To - Real.log a) - t) = Real.log a + -(To - t) by ring,
      Real.exp_add, Real.exp_log ha0]
  have hK_pos : ∀ zeta, 0 < BooleanFunction.noiseKernel (a * bridgeGamma To t) x zeta :=
    fun zeta ↦ by
      rw [← hrho_eq, BooleanFunction.noiseKernel_def]
      refine Finset.prod_pos fun i _ ↦ div_pos ?_ (by norm_num)
      have h1 := one_add_mul_boolSign_pos (Real.exp_pos (-(T - t)))
        (Real.exp_lt_one_iff.mpr (by linarith)) (x i) (zeta i)
      linarith [show Real.exp (-(T - t)) * σ (x i) * σ (zeta i) =
        Real.exp (-(T - t)) * (σ (x i) * σ (zeta i)) by ring]
  rw [duhamelVal_def]
  simp_rw [bridgeVal_diag_eq ha0 ha1 ht φ x, terminalLikelihood_def, hrho_eq]
  have hterm : ∀ zeta : Fin n → Bool,
      (f zeta * BooleanFunction.noiseKernel (a * bridgeGamma To t) x zeta /
        heatFlow (T - t) f x) *
      (∑ y : Fin n → Bool,
        (BooleanFunction.noiseKernel (bridgeGamma To t) x y *
          BooleanFunction.noiseKernel a y zeta /
          BooleanFunction.noiseKernel (a * bridgeGamma To t) x zeta) * φ y) =
      (∑ y : Fin n → Bool,
        BooleanFunction.noiseKernel (bridgeGamma To t) x y * φ y *
          (BooleanFunction.noiseKernel a y zeta * f zeta)) / heatFlow (T - t) f x := by
    intro zeta
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hK := (hK_pos zeta).ne'
    field_simp [hK]
  simp_rw [hterm, ← Finset.sum_div]
  rw [Finset.sum_comm, revTransitionOp_def]
  congr 1
  rw [heatFlow_apply, BooleanFunction.noiseOp_eq_sum_noiseKernel, ← sum_boolCube_eq,
    bridgeGamma_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← Finset.mul_sum, mul_assoc]
  congr 1
  rw [heatFlow_apply, BooleanFunction.noiseOp_eq_sum_noiseKernel, ← sum_boolCube_eq,
    hT, show -((To - Real.log a) - To) = Real.log a by ring, Real.exp_log ha0]

/-- Conditional expectation identity $\mathbb{E}[\mathbf{1}_A U_\theta(V_\theta, V_\theta)] =
\mathbb{E}[\mathbf{1}_A \phi(V_{T_{\mathrm{o}}})]$ for $A \in \mathcal{F}_\theta$. -/
theorem setIntegral_duhamelVal_diag_eq {n : ℕ} (μ₀ : Measure (Fin n → Bool))
    [IsProbabilityMeasure μ₀] {a To T M : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hT : T = To - Real.log a) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθTo : θ ≤ To) (hM : kappa a ≤ M)
    {f : (Fin n → Bool) → ℝ} (hf : ∀ z, 0 < f z) (φ : (Fin n → Bool) → ℝ)
    {A : Set (CubePoissonSpace n)} (hA : MeasurableSet[revFiltration n M θ] A) :
    ∫ ω in A, duhamelVal a To T θ f φ (reverseProcess T M f θ ω) (reverseProcess T M f θ ω)
        ∂(cubePoissonMeasure μ₀ T M) =
      ∫ ω in A, φ (reverseProcess T M f To ω) ∂(cubePoissonMeasure μ₀ T M) := by
  let μ := cubePoissonMeasure μ₀ T M
  have hk1 := one_lt_kappa ha0 ha1
  have hMpos : 0 < M := (zero_lt_one.trans hk1).trans_le hM
  have hToT : To ≤ T := by linarith [Real.log_neg ha0 ha1]
  have hM_rate : ∀ t ∈ Set.Icc θ To, ∀ i x, revJumpRate T t f i x ≤ M := fun t ht i x ↦
    (revJumpRate_le ha0 ha1 hT ht.2 hf i x).trans
      ((half_le_self (zero_lt_one.trans hk1).le).trans hM)
  have hcond := condExp_reverseProcess_eq μ₀ hθ0 hθTo hToT hMpos hf hM_rate φ
  have hint : Integrable (fun ω ↦ φ (reverseProcess T M f To ω)) μ :=
    integrable_comp_finite μ ((measurable_reverseProcess T M f).comp
      ((measurable_const (a := To)).prodMk measurable_id)) φ
  rw [← setIntegral_condExp (revFiltration_le n M θ) hint hA]
  refine setIntegral_congr_ae (revFiltration_le n M θ A hA) ?_
  filter_upwards [hcond] with ω hω _
  rw [duhamelVal_diag_eq_revTransitionOp ha0 ha1 hT hθTo φ, hω]

end ReverseHeatProcess

end Papers.arxiv_2608_15515
