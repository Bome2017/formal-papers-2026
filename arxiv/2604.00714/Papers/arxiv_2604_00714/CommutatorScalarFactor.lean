module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00714.RiemannLiouville1D

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import Papers.arxiv_2604_00714.CauchyFunctional
import Papers.arxiv_2604_00714.LaplaceCharacterization1D

/-!
# Commutator Scalar-Factor Lemma and Corollary 4.7 Deductions on $L^1(0, T)$

This module formalizes the commutator and causal-convolution method on $L^1(0, T)$ from
*Characterizations of fractional operators via integral transforms* (`arXiv:2604.00714v2`) by
Daniel Cao Labora and Marc Jornet, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_00714.mulIdL1Op`: the bounded coordinate-multiplier operator
  $(N f)(t) = t f(t)$ on $L^1(0, T)$, satisfying $N \mathbf{1} = I^1 \mathbf{1}$
  (`mulIdL1Op_l1ConstOne`).
- `Papers.arxiv_2604_00714.opCommutator`: the bounded-operator commutator
  $[A, B] = A \circ B - B \circ A$, with $[N, I^1] = I^2$ (`opCommutator_mulIdL1Op_one`).
- `Papers.arxiv_2604_00714.commErrorOp`: the commutator defect operator
  $E_\alpha = [N, J^\alpha] - \alpha I^1 \circ J^\alpha$, with $E_1 = 0$, the additive Leibniz
  identity $E_{\alpha + \beta} = E_\alpha \circ J^\beta + J^\alpha \circ E_\beta$, vanishing at
  positive integers, and $[E_\alpha, I^1] = 0$.
- `Papers.arxiv_2604_00714.l1ConvOp`: bounded causal convolution on $L^1(0, T)$, yielding
  commutativity of any two bounded operators on $L^1(0, T)$ that commute with $I^1$.
- `Papers.arxiv_2604_00714.lemma_4_6_auxiliar`: for a semigroup family $J^\alpha$ on
  $L^1(0, T)$ with $J^1 = I^1$ and $\alpha \mapsto J^\alpha \mathbf{1}$ continuous at one point,
  every $J^\alpha$ is a scalar multiple $c_\alpha I^\alpha$ of the Riemann–Liouville integral.
- `Papers.arxiv_2604_00714.corollary_4_7_via_auxiliar_laplace`: `v2`'s literal deduction of
  Corollary 4.7 from Lemma 4.6 and Theorem 4.2
  (`\label{th1_cor33}`, `halfLine_general_rl_characterization`) via $G^\alpha f = c_\alpha
  I^\alpha f$ on `LaplaceSpace1D`.
- `Papers.arxiv_2604_00714.corollary_4_7_via_auxiliar_cauchy`: Remark 4.8 direct deduction of
  $J^\alpha = I^\alpha$ for all $\alpha > 0$ via the Cauchy functional equation for $c_\alpha$.
- `Papers.arxiv_2604_00714.lemma_4_6_auxiliar_nonvacuous`: non-vacuity witness showing that
  `unitalRLOp1D 0 1` satisfies all hypotheses.

## Source correspondence

* `formato_plano_sin_color.tex`, Section 4:
  - Lemma 4.6 (`\label{auxiliar}`, lines 349–380): `lemma_4_6_auxiliar`.
  - Corollary 4.7 (`\label{th_CM}`, lines 382–406): `corollary_4_7_via_auxiliar_laplace`.
  - Remark 4.8 (lines 408–410): `corollary_4_7_via_auxiliar_cauchy`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped Convolution ENNReal Polynomial Topology

namespace Papers.arxiv_2604_00714

/-! ### Coordinate Multiplier Operator $N$ and Operator Commutator -/

private lemma mulId_memLp_and_bound {T : ℝ}
    (f : Lp ℝ 1 (volume.restrict (Ioo 0 T))) :
    MemLp (fun t : ℝ ↦ t * (f : ℝ → ℝ) t) 1 (volume.restrict (Ioo 0 T)) ∧
      (∫ t in Ioo 0 T, ‖t * (f : ℝ → ℝ) t‖) ≤ T * ‖f‖ := by
  let μ := volume.restrict (Ioo 0 T)
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t * (f : ℝ → ℝ) t) μ :=
    measurable_id.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  have hpt : ∀ᵐ t ∂μ, ‖t * (f : ℝ → ℝ) t‖ ≤ T * ‖(f : ℝ → ℝ) t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos ht.1]
    exact mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _)
  have hint : Integrable (fun t : ℝ ↦ t * (f : ℝ → ℝ) t) μ :=
    ((L1.integrable_coeFn f).norm.const_mul T).mono' hmeas hpt
  refine ⟨memLp_one_iff_integrable.mpr hint, ?_⟩
  rw [L1.norm_eq_integral_norm, ← integral_const_mul]
  exact integral_mono_ae hint.norm ((L1.integrable_coeFn f).norm.const_mul T) hpt

private noncomputable def mulIdL1OpLinear (T : ℝ) :
    Lp ℝ 1 (volume.restrict (Ioo 0 T)) →ₗ[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)) where
  toFun f := (mulId_memLp_and_bound f).1.toLp (fun t : ℝ ↦ t * (f : ℝ → ℝ) t)
  map_add' f g := by
    rw [Lp.ext_iff]
    filter_upwards [(mulId_memLp_and_bound (f + g)).1.coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((mulId_memLp_and_bound f).1.toLp _)
        ((mulId_memLp_and_bound g).1.toLp _),
      (mulId_memLp_and_bound f).1.coeFn_toLp,
      (mulId_memLp_and_bound g).1.coeFn_toLp] with t h1 h2 h3 h4 h5
    change ((mulId_memLp_and_bound (f + g)).1.toLp _ : ℝ → ℝ) t = _
    rw [h1, h2, h3, Pi.add_apply, Pi.add_apply, h4, h5, mul_add]
  map_smul' c f := by
    rw [Lp.ext_iff]
    filter_upwards [(mulId_memLp_and_bound (c • f)).1.coeFn_toLp,
      Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((mulId_memLp_and_bound f).1.toLp _),
      (mulId_memLp_and_bound f).1.coeFn_toLp] with t h1 h2 h3 h4
    change ((mulId_memLp_and_bound (c • f)).1.toLp _ : ℝ → ℝ) t = _
    rw [h1, h2, RingHom.id_apply, h3, Pi.smul_apply, Pi.smul_apply, h4, smul_eq_mul, smul_eq_mul]
    ring

/-- The bounded coordinate-multiplier operator $(N f)(t) = t f(t)$ on $L^1(0, T)$. -/
noncomputable def mulIdL1Op (T : ℝ) (_hT : 0 < T) :
    Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)) :=
  LinearMap.mkContinuous (mulIdL1OpLinear T) T fun f ↦ by
    rw [L1.norm_eq_integral_norm]
    have hcongr : (∫ t, ‖(mulIdL1OpLinear T f : ℝ → ℝ) t‖ ∂volume.restrict (Ioo 0 T)) =
        ∫ t in Ioo 0 T, ‖t * (f : ℝ → ℝ) t‖ := by
      refine integral_congr_ae ?_
      filter_upwards [(mulId_memLp_and_bound f).1.coeFn_toLp] with t ht
      change ‖((mulId_memLp_and_bound f).1.toLp _ : ℝ → ℝ) t‖ = _
      rw [ht]
    rw [hcongr]
    exact (mulId_memLp_and_bound f).2

/-- Almost-everywhere evaluation formula for `mulIdL1Op`:
$(N f)(t) = t f(t)$ for a.e. $t \in (0, T)$. -/
theorem coeFn_mulIdL1Op {T : ℝ} (hT : 0 < T) (f : Lp ℝ 1 (volume.restrict (Ioo 0 T))) :
    (mulIdL1Op T hT f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)] fun t ↦ t * (f : ℝ → ℝ) t :=
  (mulId_memLp_and_bound f).1.coeFn_toLp

private lemma gamma_two_eq_one : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, one_mul, Real.Gamma_one]

/-- On the constant function $1$, the multiplier $N$ agrees with the first-order integral:
$N \mathbf{1} = I^1 \mathbf{1}$ in $L^1(0, T)$. -/
theorem mulIdL1Op_l1ConstOne {T : ℝ} (hT : 0 < T) :
    mulIdL1Op T hT (l1ConstOne 0 T) = unitalRLOp1D 0 T hT 1 (l1ConstOne 0 T) := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_mulIdL1Op hT (l1ConstOne 0 T), coeFn_l1ConstOne 0 T,
    coeFn_unitalRLOp1D_l1ConstOne hT zero_le_one] with t hN h1 hI
  rw [hN, h1, hI, sub_zero, Real.rpow_one, show (1 : ℝ) + 1 = 2 by norm_num, gamma_two_eq_one,
    div_one, mul_one]

/-- The commutator $[A, B] = A \circ B - B \circ A$ of two bounded $\mathbb{R}$-linear
endomorphisms on a normed space. -/
def opCommutator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) : E →L[ℝ] E :=
  A.comp B - B.comp A

/-- Definitional unfolding of `opCommutator`. -/
theorem opCommutator_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) : opCommutator A B = A.comp B - B.comp A := by rfl

/-- Pointwise evaluation of `opCommutator`. -/
@[simp] theorem opCommutator_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) (x : E) : opCommutator A B x = A (B x) - B (A x) := by rfl

private lemma opCommutator_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B : E →L[ℝ] E) : opCommutator A B = 0 ↔ A.comp B = B.comp A :=
  sub_eq_zero

private lemma opCommutator_sub_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B C : E →L[ℝ] E) :
    opCommutator (A - B) C = opCommutator A C - opCommutator B C := by
  ext x; simp only [opCommutator_apply, sub_apply, map_sub]; abel

private lemma opCommutator_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (A B : E →L[ℝ] E) :
    opCommutator (c • A) B = c • opCommutator A B := by
  ext x; simp only [opCommutator_apply, smul_apply, map_smul, smul_sub]

private lemma opCommutator_comp_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B C : E →L[ℝ] E) :
    opCommutator (A.comp B) C = A.comp (opCommutator B C) + (opCommutator A C).comp B := by
  ext x
  simp only [opCommutator_apply, ContinuousLinearMap.comp_apply, add_apply, map_sub]
  abel

/-- Fundamental commutator relation $[N, I^1] = I^2$ on $L^1(0, T)$. -/
theorem opCommutator_mulIdL1Op_one {T : ℝ} (hT : 0 < T) :
    opCommutator (mulIdL1Op T hT) (unitalRLOp1D 0 T hT 1) = unitalRLOp1D 0 T hT 2 := by
  ext1 f
  rw [Lp.ext_iff]
  have hf_int : IntegrableOn (f : ℝ → ℝ) (Ioo 0 T) volume := L1.integrable_coeFn f
  have hNf_int : IntegrableOn (fun s : ℝ ↦ s * (f : ℝ → ℝ) s) (Ioo 0 T) volume :=
    memLp_one_iff_integrable.mp (mulId_memLp_and_bound f).1
  filter_upwards [Lp.coeFn_sub (mulIdL1Op T hT (unitalRLOp1D 0 T hT 1 f))
      (unitalRLOp1D 0 T hT 1 (mulIdL1Op T hT f)),
    coeFn_mulIdL1Op hT (unitalRLOp1D 0 T hT 1 f),
    coeFn_unitalRLOp1D_of_pos hT zero_lt_one f,
    coeFn_unitalRLOp1D_of_pos hT zero_lt_one (mulIdL1Op T hT f),
    coeFn_unitalRLOp1D_of_pos hT (by norm_num : (0 : ℝ) < 2) f,
    ae_restrict_mem measurableSet_Ioo] with t hsub hN hI1 hI1N hI2 ht
  have hsubI : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  have hN_ae_t : (mulIdL1Op T hT f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 t)]
      fun s ↦ s * (f : ℝ → ℝ) s :=
    ae_restrict_of_ae_restrict_of_subset hsubI (coeFn_mulIdL1Op hT f)
  change ((mulIdL1Op T hT (unitalRLOp1D 0 T hT 1 f) -
    unitalRLOp1D 0 T hT 1 (mulIdL1Op T hT f) : Lp ℝ 1 (volume.restrict (Ioo 0 T))) : ℝ → ℝ) t = _
  rw [hsub, Pi.sub_apply, hN, hI1, hI1N, hI2, riemannLiouvilleIntegral_one,
    riemannLiouvilleIntegral_one, integral_congr_ae hN_ae_t, ← integral_const_mul,
    ← integral_sub ((hf_int.mono_set hsubI).const_mul t) (hNf_int.mono_set hsubI),
    riemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, gamma_two_eq_one, div_one, smul_eq_mul]
  ring

/-- Equivalent form $[N, I^1] = I^1 \circ I^1$ of the fundamental commutator identity. -/
theorem opCommutator_mulIdL1Op_one_eq_comp {T : ℝ} (hT : 0 < T) :
    opCommutator (mulIdL1Op T hT) (unitalRLOp1D 0 T hT 1) =
      (unitalRLOp1D 0 T hT 1).comp (unitalRLOp1D 0 T hT 1) := by
  rw [opCommutator_mulIdL1Op_one hT, show (2 : ℝ) = 1 + 1 by norm_num,
    unitalRLOp1D_add hT zero_le_one zero_le_one]

/-! ### Commutator Defect Operator $E_\alpha$ -/

/-- The commutator defect operator $E_\alpha = [N, J^\alpha] - \alpha I^1 \circ J^\alpha$ on
$L^1(0, T)$. -/
noncomputable def commErrorOp (T : ℝ) (hT : 0 < T)
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))))
    (α : ℝ) :
    Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)) :=
  opCommutator (mulIdL1Op T hT) (J α) - α • (unitalRLOp1D 0 T hT 1).comp (J α)

/-- Definitional unfolding of `commErrorOp`. -/
theorem commErrorOp_def (T : ℝ) (hT : 0 < T)
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))))
    (α : ℝ) :
    commErrorOp T hT J α =
      opCommutator (mulIdL1Op T hT) (J α) - α • (unitalRLOp1D 0 T hT 1).comp (J α) := by rfl

private lemma comm_unitalRLOp1D_one_of_semigroup {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {α : ℝ} (hα : 0 < α) :
    (unitalRLOp1D 0 T hT 1).comp (J α) = (J α).comp (unitalRLOp1D 0 T hT 1) := by
  rw [← h_one, ← h_add 1 zero_lt_one α hα, add_comm, h_add α hα 1 zero_lt_one]

/-- Vanishing of the defect operator at $\alpha = 1$: $E_1 = 0$ when $J^1 = I^1$. -/
theorem commErrorOp_one {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1) :
    commErrorOp T hT J 1 = 0 := by
  rw [commErrorOp_def, h_one, one_smul, opCommutator_mulIdL1Op_one_eq_comp hT, sub_self]

/-- Additive Leibniz identity for the defect operator:
$E_{\alpha + \beta} = E_\alpha \circ J^\beta + J^\alpha \circ E_\beta$ for $\alpha, \beta > 0$. -/
theorem commErrorOp_add {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    commErrorOp T hT J (α + β) =
      (commErrorOp T hT J α).comp (J β) + (J α).comp (commErrorOp T hT J β) := by
  have hcomm := comm_unitalRLOp1D_one_of_semigroup hT h_one h_add hα
  ext1 f
  have hcomm_f : unitalRLOp1D 0 T hT 1 (J α (J β f)) = J α (unitalRLOp1D 0 T hT 1 (J β f)) := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L ↦ L (J β f)) hcomm
  simp only [commErrorOp_def, sub_apply, add_apply, ContinuousLinearMap.comp_apply, smul_apply,
    opCommutator_apply, h_add α hα β hβ, map_sub, map_smul, add_smul, hcomm_f]
  abel

/-- Vanishing of the defect operator at all positive integers: $E_k = 0$ for $k \in \mathbb{N}$
with $1 \le k$. -/
theorem commErrorOp_nat {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {k : ℕ} (hk : 1 ≤ k) :
    commErrorOp T hT J (k : ℝ) = 0 := by
  induction k, hk using Nat.le_induction with
  | base => simpa using commErrorOp_one hT h_one
  | succ m hm ih =>
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_add, Nat.cast_one, commErrorOp_add hT h_one h_add hm_pos zero_lt_one, ih,
        commErrorOp_one hT h_one]
      simp

/-- Every defect operator $E_\alpha$ ($\alpha > 0$) commutes with $I^1$. -/
theorem opCommutator_commErrorOp_one {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {α : ℝ} (hα : 0 < α) :
    opCommutator (commErrorOp T hT J α) (unitalRLOp1D 0 T hT 1) = 0 := by
  let I1 := unitalRLOp1D 0 T hT 1
  let N := mulIdL1Op T hT
  have hJI : opCommutator (J α) I1 = 0 :=
    (opCommutator_eq_zero_iff (J α) I1).mpr
      (comm_unitalRLOp1D_one_of_semigroup hT h_one h_add hα).symm
  have hI1_comm : I1.comp (J α) = (J α).comp I1 :=
    comm_unitalRLOp1D_one_of_semigroup hT h_one h_add hα
  have hI2_comm : (I1.comp I1).comp (J α) = (J α).comp (I1.comp I1) := by
    ext1 f
    have h1 := congrArg (fun L ↦ L f) hI1_comm
    have h2 := congrArg (fun L ↦ L (I1 f)) hI1_comm
    simp only [ContinuousLinearMap.comp_apply] at h1 h2 ⊢
    rw [h1, h2]
  have h1 : opCommutator (opCommutator N (J α)) I1 = 0 := by
    rw [opCommutator_def N (J α), opCommutator_sub_left, opCommutator_comp_left,
      opCommutator_comp_left, hJI, opCommutator_mulIdL1Op_one_eq_comp hT]
    simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, zero_add, add_zero]
    exact sub_eq_zero.mpr hI2_comm
  have h2 : opCommutator (I1.comp (J α)) I1 = 0 := by
    rw [opCommutator_comp_left, hJI]
    simp [opCommutator_def]
  rw [commErrorOp_def, opCommutator_sub_left, opCommutator_smul_left, h1, h2, smul_zero, sub_self]

/-! ### Bounded Causal Convolution on $L^1(0, T)$ and Commutation with $I^1$ -/

private noncomputable def conv1D (k g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo 0 t, k (t - s) * g s

private lemma conv1D_comm (k g : ℝ → ℝ) (t : ℝ) : conv1D k g t = conv1D g k t := by
  rw [conv1D, conv1D]
  have hmp : MeasurePreserving (fun s : ℝ ↦ t - s) volume volume :=
    volume.measurePreserving_sub_left t
  have hpre : (fun s : ℝ ↦ t - s) ⁻¹' Ioo 0 t = Ioo 0 t := by
    ext s; simp only [mem_preimage, mem_Ioo]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [← hmp.setIntegral_preimage_emb (Homeomorph.subLeft t).measurableEmbedding, hpre]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [sub_sub_cancel, mul_comm]

private lemma conv1D_eq_convolution_indicator {T : ℝ} (k g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    conv1D k g t =
      (((Ioo 0 T).indicator k) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        ((Ioo 0 T).indicator g)) t := by
  rw [convolution_mul_swap, conv1D, ← integral_indicator measurableSet_Ioo]
  congr 1 with s
  by_cases hs : s ∈ Ioo 0 t
  · have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have htsT : t - s ∈ Ioo 0 T := ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    simp [indicator_of_mem hs, indicator_of_mem hsT, indicator_of_mem htsT]
  · rw [indicator_of_notMem hs]
    rcases le_or_gt s 0 with hs0 | hs0
    · have hsT : s ∉ Ioo 0 T := fun hm ↦ hm.1.not_ge hs0
      simp [indicator_of_notMem hsT]
    · have hts : t - s ≤ 0 := by
        have hst : t ≤ s := not_lt.mp fun hlt ↦ hs ⟨hs0, hlt⟩
        linarith
      have htsT : t - s ∉ Ioo 0 T := fun hm ↦ hm.1.not_ge hts
      simp [indicator_of_notMem htsT]

private lemma conv1D_integrable_and_bound {T : ℝ} {k g : ℝ → ℝ}
    (hk : IntegrableOn k (Ioo 0 T) volume) (hg : IntegrableOn g (Ioo 0 T) volume) :
    IntegrableOn (conv1D k g) (Ioo 0 T) volume ∧
      (∫ t in Ioo 0 T, ‖conv1D k g t‖) ≤
        (∫ s in Ioo 0 T, ‖k s‖) * (∫ s in Ioo 0 T, ‖g s‖) := by
  have hK : Integrable ((Ioo 0 T).indicator k) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hk
  have hG : Integrable ((Ioo 0 T).indicator g) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hconv : IntegrableOn (conv1D k g) (Ioo 0 T) volume :=
    ((hK.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hG).integrableOn
      (s := Ioo 0 T)).congr_fun (fun t ht ↦ (conv1D_eq_convolution_indicator k g ht).symm)
      measurableSet_Ioo
  refine ⟨hconv, ?_⟩
  let F := (Ioo 0 T).indicator fun s ↦ ‖k s‖
  let G := (Ioo 0 T).indicator fun s ↦ ‖g s‖
  have hF : Integrable F volume := (integrable_indicator_iff measurableSet_Ioo).mpr hk.norm
  have hG' : Integrable G volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg.norm
  have hFG : Integrable (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) volume :=
    hF.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hG'
  have hFG_nonneg : ∀ t, 0 ≤ (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) t := fun t ↦ by
    rw [convolution_mul_swap]
    exact integral_nonneg fun s ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
      (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
  have hpt : ∀ t ∈ Ioo 0 T, ‖conv1D k g t‖ ≤ (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) t :=
    fun t ht ↦ by
      rw [← conv1D_eq_convolution_indicator (fun s ↦ ‖k s‖) (fun s ↦ ‖g s‖) ht, conv1D, conv1D]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ norm_mul _ _
  calc (∫ t in Ioo 0 T, ‖conv1D k g t‖)
      ≤ ∫ t in Ioo 0 T, (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) t :=
        setIntegral_mono_on hconv.norm hFG.integrableOn measurableSet_Ioo hpt
    _ ≤ ∫ t, (F ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) t :=
        setIntegral_le_integral hFG (Eventually.of_forall hFG_nonneg)
    _ = (∫ s, F s) * (∫ s, G s) := by
        simpa using integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) hF hG'
    _ = (∫ s in Ioo 0 T, ‖k s‖) * (∫ s in Ioo 0 T, ‖g s‖) := by
        rw [integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Ioo]

private lemma conv1D_ae_congr_right {T : ℝ} {k g₁ g₂ : ℝ → ℝ}
    (heq : g₁ =ᵐ[volume.restrict (Ioo 0 T)] g₂) :
    conv1D k g₁ =ᵐ[volume.restrict (Ioo 0 T)] conv1D k g₂ := by
  have hind_eq : (Ioo 0 T).indicator g₁ =ᵐ[volume] (Ioo 0 T).indicator g₂ :=
    (ae_eq_restrict_iff_indicator_ae_eq measurableSet_Ioo).mp heq
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [conv1D_eq_convolution_indicator k g₁ ht, conv1D_eq_convolution_indicator k g₂ ht,
    convolution_mul_swap, convolution_mul_swap]
  refine integral_congr_ae ?_
  filter_upwards [hind_eq] with s hs
  rw [hs]

private lemma conv1D_ae_congr_left {T : ℝ} {k₁ k₂ g : ℝ → ℝ}
    (heq : k₁ =ᵐ[volume.restrict (Ioo 0 T)] k₂) :
    conv1D k₁ g =ᵐ[volume.restrict (Ioo 0 T)] conv1D k₂ g := by
  filter_upwards [conv1D_ae_congr_right (k := g) heq] with t ht
  rw [conv1D_comm k₁ g t, conv1D_comm k₂ g t, ht]

private lemma conv1D_add_right {T : ℝ} {k g₁ g₂ : ℝ → ℝ}
    (hk : IntegrableOn k (Ioo 0 T) volume)
    (hg₁ : IntegrableOn g₁ (Ioo 0 T) volume) (hg₂ : IntegrableOn g₂ (Ioo 0 T) volume) :
    conv1D k (g₁ + g₂) =ᵐ[volume.restrict (Ioo 0 T)] conv1D k g₁ + conv1D k g₂ := by
  have hK : Integrable ((Ioo 0 T).indicator k) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hk
  have hG₁ : Integrable ((Ioo 0 T).indicator g₁) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hg₁
  have hG₂ : Integrable ((Ioo 0 T).indicator g₂) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hg₂
  have hconv1 := hK.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hG₁
  have hconv2 := hK.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hG₂
  have hind : (Ioo 0 T).indicator (g₁ + g₂) = (Ioo 0 T).indicator g₁ + (Ioo 0 T).indicator g₂ := by
    ext s; by_cases hs : s ∈ Ioo 0 T <;> simp [hs]
  filter_upwards [ae_restrict_of_ae hconv1, ae_restrict_of_ae hconv2,
    ae_restrict_mem measurableSet_Ioo] with t ht1 ht2 ht
  rw [Pi.add_apply, conv1D_eq_convolution_indicator k (g₁ + g₂) ht,
    conv1D_eq_convolution_indicator k g₁ ht, conv1D_eq_convolution_indicator k g₂ ht,
    hind, convolution_def, convolution_def, convolution_def]
  have hpt : (fun s ↦ (ContinuousLinearMap.mul ℝ ℝ) ((Ioo 0 T).indicator k s)
        (((Ioo 0 T).indicator g₁ + (Ioo 0 T).indicator g₂) (t - s))) =
      fun s ↦ (ContinuousLinearMap.mul ℝ ℝ) ((Ioo 0 T).indicator k s)
          ((Ioo 0 T).indicator g₁ (t - s)) +
        (ContinuousLinearMap.mul ℝ ℝ) ((Ioo 0 T).indicator k s)
          ((Ioo 0 T).indicator g₂ (t - s)) := by
    ext s; simp [mul_add]
  rw [hpt, integral_add ht1 ht2]

private lemma conv1D_smul_right (c : ℝ) (k g : ℝ → ℝ) (t : ℝ) :
    conv1D k (c • g) t = c * conv1D k g t := by
  rw [conv1D, conv1D, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; ring

private noncomputable def l1ConvOpLinear (T : ℝ) (_hT : 0 < T)
    (k : Lp ℝ 1 (volume.restrict (Ioo 0 T))) :
    Lp ℝ 1 (volume.restrict (Ioo 0 T)) →ₗ[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)) where
  toFun g := (memLp_one_iff_integrable.mpr
    (conv1D_integrable_and_bound (L1.integrable_coeFn k) (L1.integrable_coeFn g)).1).toLp
      (conv1D (k : ℝ → ℝ) (g : ℝ → ℝ))
  map_add' g₁ g₂ := by
    rw [Lp.ext_iff]
    have hmem1 := memLp_one_iff_integrable.mpr
      (conv1D_integrable_and_bound (L1.integrable_coeFn k) (L1.integrable_coeFn g₁)).1
    have hmem2 := memLp_one_iff_integrable.mpr
      (conv1D_integrable_and_bound (L1.integrable_coeFn k) (L1.integrable_coeFn g₂)).1
    have hmem12 := memLp_one_iff_integrable.mpr
      (conv1D_integrable_and_bound (L1.integrable_coeFn k) (L1.integrable_coeFn (g₁ + g₂))).1
    have hcongr := conv1D_ae_congr_right (k := (k : ℝ → ℝ)) (Lp.coeFn_add g₁ g₂)
    have hadd := conv1D_add_right (L1.integrable_coeFn k)
      (L1.integrable_coeFn g₁) (L1.integrable_coeFn g₂)
    filter_upwards [hmem12.coeFn_toLp, hcongr, hadd, Lp.coeFn_add (hmem1.toLp _) (hmem2.toLp _),
      hmem1.coeFn_toLp, hmem2.coeFn_toLp] with t h1 h2 h3 h4 h5 h6
    change (hmem12.toLp _ : ℝ → ℝ) t = _
    rw [h1, h2, h3, Pi.add_apply, h4, Pi.add_apply, h5, h6]
  map_smul' c g := by
    rw [Lp.ext_iff]
    have hmem := memLp_one_iff_integrable.mpr
      (conv1D_integrable_and_bound (L1.integrable_coeFn k) (L1.integrable_coeFn g)).1
    have hmemc := memLp_one_iff_integrable.mpr
      (conv1D_integrable_and_bound (L1.integrable_coeFn k) (L1.integrable_coeFn (c • g))).1
    have hcongr := conv1D_ae_congr_right (k := (k : ℝ → ℝ)) (Lp.coeFn_smul c g)
    filter_upwards [hmemc.coeFn_toLp, hcongr, Lp.coeFn_smul c (hmem.toLp _),
      hmem.coeFn_toLp] with t h1 h2 h3 h4
    change (hmemc.toLp _ : ℝ → ℝ) t = _
    rw [h1, h2, conv1D_smul_right, RingHom.id_apply, h3, Pi.smul_apply, h4, smul_eq_mul]

/-- Bounded causal convolution operator $(k * g)(t) = \int_0^t k(t - s) g(s)\,ds$ on
$L^1(0, T)$, with operator norm bounded by $\|k\|_{L^1(0, T)}$. -/
noncomputable def l1ConvOp (T : ℝ) (hT : 0 < T)
    (k : Lp ℝ 1 (volume.restrict (Ioo 0 T))) :
    Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)) :=
  LinearMap.mkContinuous (l1ConvOpLinear T hT k) ‖k‖ fun g ↦ by
    have hbd := conv1D_integrable_and_bound (L1.integrable_coeFn k) (L1.integrable_coeFn g)
    have hmem := memLp_one_iff_integrable.mpr hbd.1
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
    have hcongr : (∫ t, ‖(l1ConvOpLinear T hT k g : ℝ → ℝ) t‖ ∂volume.restrict (Ioo 0 T)) =
        ∫ t in Ioo 0 T, ‖conv1D (k : ℝ → ℝ) (g : ℝ → ℝ) t‖ := by
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with t ht
      change ‖(hmem.toLp _ : ℝ → ℝ) t‖ = _
      rw [ht]
    rw [hcongr]
    exact hbd.2

/-- Almost-everywhere evaluation formula for `l1ConvOp`. -/
theorem coeFn_l1ConvOp {T : ℝ} (hT : 0 < T) (k g : Lp ℝ 1 (volume.restrict (Ioo 0 T))) :
    (l1ConvOp T hT k g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 T)]
      fun t ↦ ∫ s in Ioo 0 t, (k : ℝ → ℝ) (t - s) * (g : ℝ → ℝ) s :=
  (memLp_one_iff_integrable.mpr
    (conv1D_integrable_and_bound (L1.integrable_coeFn k) (L1.integrable_coeFn g)).1).coeFn_toLp

/-- Commutativity of causal convolution on $L^1(0, T)$: $k * g = g * k$. -/
theorem l1ConvOp_comm {T : ℝ} (hT : 0 < T) (k g : Lp ℝ 1 (volume.restrict (Ioo 0 T))) :
    l1ConvOp T hT k g = l1ConvOp T hT g k := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_l1ConvOp hT k g, coeFn_l1ConvOp hT g k] with t h1 h2
  rw [h1, h2]
  exact conv1D_comm (k : ℝ → ℝ) (g : ℝ → ℝ) t

/-- Operator norm bound $\|k * \cdot\|_{\mathcal{B}(L^1(0, T))} \le \|k\|_{L^1(0, T)}$. -/
theorem norm_l1ConvOp_le {T : ℝ} (hT : 0 < T) (k : Lp ℝ 1 (volume.restrict (Ioo 0 T))) :
    ‖l1ConvOp T hT k‖ ≤ ‖k‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg k) _

private lemma l1ConvOp_add_left {T : ℝ} (hT : 0 < T)
    (k₁ k₂ : Lp ℝ 1 (volume.restrict (Ioo 0 T))) :
    l1ConvOp T hT (k₁ + k₂) = l1ConvOp T hT k₁ + l1ConvOp T hT k₂ := by
  ext1 g
  rw [add_apply, l1ConvOp_comm hT (k₁ + k₂) g, map_add,
    l1ConvOp_comm hT g k₁, l1ConvOp_comm hT g k₂]

private lemma l1ConvOp_smul_left {T : ℝ} (hT : 0 < T) (c : ℝ)
    (k : Lp ℝ 1 (volume.restrict (Ioo 0 T))) :
    l1ConvOp T hT (c • k) = c • l1ConvOp T hT k := by
  ext1 g
  rw [smul_apply, l1ConvOp_comm hT (c • k) g, map_smul, l1ConvOp_comm hT g k]

private lemma continuous_l1ConvOp {T : ℝ} (hT : 0 < T) :
    Continuous (l1ConvOp T hT) := by
  let L : Lp ℝ 1 (volume.restrict (Ioo 0 T)) →ₗ[ℝ]
      (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))) :=
    { toFun := l1ConvOp T hT
      map_add' := l1ConvOp_add_left hT
      map_smul' := fun c k ↦ l1ConvOp_smul_left hT c k }
  exact (LinearMap.mkContinuous L 1 fun k ↦ by simpa [L] using norm_l1ConvOp_le hT k).continuous

/-- Convolution with $I^m \mathbf{1}$ equals the $(m+1)$-fold Riemann–Liouville integral
$I^{m+1}$ for every $m \in \mathbb{N}$. -/
theorem l1ConvOp_unitalRLOp1D_nat {T : ℝ} (hT : 0 < T) (m : ℕ) :
    l1ConvOp T hT (unitalRLOp1D 0 T hT m (l1ConstOne 0 T)) =
      unitalRLOp1D 0 T hT ((m : ℝ) + 1) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  ext1 g
  rw [Lp.ext_iff]
  have hk_ae := coeFn_unitalRLOp1D_l1ConstOne hT (Nat.cast_nonneg (α := ℝ) m)
  have hcongr := conv1D_ae_congr_left (g := (g : ℝ → ℝ)) hk_ae
  filter_upwards [coeFn_l1ConvOp hT (unitalRLOp1D 0 T hT m (l1ConstOne 0 T)) g, hcongr,
    coeFn_unitalRLOp1D_of_pos hT hm1 g] with t h1 h2 h3
  rw [h1]
  change conv1D (unitalRLOp1D 0 T hT m (l1ConstOne 0 T) : ℝ → ℝ) (g : ℝ → ℝ) t = _
  rw [h2, h3, conv1D, riemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  simp only [sub_zero, add_sub_cancel_right, smul_eq_mul]

/-- Convolution with the constant function $1$ is the first-order integral $I^1$. -/
theorem l1ConvOp_l1ConstOne {T : ℝ} (hT : 0 < T) :
    l1ConvOp T hT (l1ConstOne 0 T) = unitalRLOp1D 0 T hT 1 := by
  simpa using l1ConvOp_unitalRLOp1D_nat hT 0

private lemma dense_span_unitalRLOp1D_nat_l1ConstOne {T : ℝ} (hT : 0 < T) :
    (Submodule.span ℝ (Set.range fun m : ℕ ↦
      unitalRLOp1D 0 T hT (m : ℝ) (l1ConstOne 0 T))).topologicalClosure = ⊤ := by
  let μ := volume.restrict (Ioo 0 T)
  let S := Submodule.span ℝ (Set.range fun m : ℕ ↦
    unitalRLOp1D 0 T hT (m : ℝ) (l1ConstOne 0 T))
  have hpoly_mem : ∀ p : ℝ[X],
      ∃ q ∈ S, (q : ℝ → ℝ) =ᵐ[μ] fun t ↦ p.eval t := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
        obtain ⟨q₁, hq₁, heq₁⟩ := ih₁
        obtain ⟨q₂, hq₂, heq₂⟩ := ih₂
        refine ⟨q₁ + q₂, S.add_mem hq₁ hq₂, ?_⟩
        filter_upwards [Lp.coeFn_add q₁ q₂, heq₁, heq₂] with t hadd h1 h2
        rw [hadd, Pi.add_apply, h1, h2, Polynomial.eval_add]
    | monomial m c =>
        let q := (c * Real.Gamma ((m : ℝ) + 1)) • unitalRLOp1D 0 T hT (m : ℝ) (l1ConstOne 0 T)
        refine ⟨q, S.smul_mem _ (Submodule.subset_span ⟨m, rfl⟩), ?_⟩
        have hG : Real.Gamma ((m : ℝ) + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
        filter_upwards [Lp.coeFn_smul (c * Real.Gamma ((m : ℝ) + 1))
            (unitalRLOp1D 0 T hT (m : ℝ) (l1ConstOne 0 T)),
          coeFn_unitalRLOp1D_l1ConstOne hT (Nat.cast_nonneg (α := ℝ) m)] with t hsmul hrl
        rw [hsmul, Pi.smul_apply, smul_eq_mul, hrl, sub_zero, Real.rpow_natCast,
          Polynomial.eval_monomial]
        field_simp [hG]
  rw [eq_top_iff]
  intro f _
  change f ∈ (S.topologicalClosure : Set (Lp ℝ 1 μ))
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  have hdense := BoundedContinuousFunction.toLp_denseRange (E := ℝ) (p := 1) μ ℝ ENNReal.one_ne_top
  obtain ⟨_, ⟨φ, rfl⟩, hφ⟩ := Metric.mem_closure_iff.mp (hdense f) (ε / 2) (half_pos hε)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 T φ φ.continuous.continuousOn
    (ε / (2 * T)) (div_pos hε (by positivity))
  obtain ⟨q, hqS, hq_ae⟩ := hpoly_mem p
  refine ⟨q, hqS, ?_⟩
  have hdist_qφ : dist (BoundedContinuousFunction.toLp 1 μ ℝ φ) q ≤ ε / 2 := by
    rw [dist_eq_norm, L1.norm_eq_integral_norm]
    have hcongr : (∫ t, ‖((BoundedContinuousFunction.toLp 1 μ ℝ φ - q : Lp ℝ 1 μ) : ℝ → ℝ) t‖
        ∂μ) = ∫ t in Ioo 0 T, |φ t - p.eval t| := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (BoundedContinuousFunction.toLp 1 μ ℝ φ) q,
        BoundedContinuousFunction.coeFn_toLp 1 μ ℝ φ, hq_ae] with t hsub hφt hqt
      rw [hsub, Pi.sub_apply, hφt, hqt, Real.norm_eq_abs]
    rw [hcongr]
    have hle : ∫ t in Ioo 0 T, |φ t - p.eval t| ≤ ∫ _ in Ioo 0 T, (ε / (2 * T)) := by
      refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioo fun t ht ↦ ?_
      · exact (φ.continuous.sub p.continuous).abs.continuousOn.integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      · rw [abs_sub_comm]
        exact (hp t (Ioo_subset_Icc_self ht)).le
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo, sub_zero, max_eq_left hT.le]
    field_simp [hT.ne']
  calc dist f q ≤ dist f (BoundedContinuousFunction.toLp 1 μ ℝ φ) +
          dist (BoundedContinuousFunction.toLp 1 μ ℝ φ) q := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (by simpa [dist_comm] using hφ) hdist_qφ
    _ = ε := add_halves ε

/-- Any bounded operator on $L^1(0, T)$ commuting with $I^1$ commutes with causal convolution
by every integrable kernel $k \in L^1(0, T)$. -/
theorem comm_l1ConvOp_of_comm_unitalRLOp1D_one {T : ℝ} (hT : 0 < T)
    {A : Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))}
    (hA : A.comp (unitalRLOp1D 0 T hT 1) = (unitalRLOp1D 0 T hT 1).comp A)
    (k : Lp ℝ 1 (volume.restrict (Ioo 0 T))) :
    A.comp (l1ConvOp T hT k) = (l1ConvOp T hT k).comp A := by
  let μ := volume.restrict (Ioo 0 T)
  let M : Submodule ℝ (Lp ℝ 1 μ) :=
    { carrier := {k : Lp ℝ 1 μ | A.comp (l1ConvOp T hT k) = (l1ConvOp T hT k).comp A}
      zero_mem' := by
        have hz : l1ConvOp T hT 0 = 0 := by
          ext1 g; rw [l1ConvOp_comm hT 0 g, map_zero, zero_apply]
        simp [hz]
      add_mem' := fun {k₁ k₂} h₁ h₂ ↦ by
        change A.comp (l1ConvOp T hT (k₁ + k₂)) = (l1ConvOp T hT (k₁ + k₂)).comp A
        rw [l1ConvOp_add_left hT k₁ k₂, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
          h₁, h₂]
      smul_mem' := fun c {k₁} h₁ ↦ by
        change A.comp (l1ConvOp T hT (c • k₁)) = (l1ConvOp T hT (c • k₁)).comp A
        rw [l1ConvOp_smul_left hT c k₁, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.smul_comp, h₁] }
  have hM_closed : IsClosed (M : Set (Lp ℝ 1 μ)) := by
    let compL : (Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) →ₗ[ℝ] (Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) :=
      { toFun := fun B ↦ A.comp B
        map_add' := fun B₁ B₂ ↦ ContinuousLinearMap.comp_add A B₁ B₂
        map_smul' := fun c B ↦ ContinuousLinearMap.comp_smul A c B }
    let compR : (Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) →ₗ[ℝ] (Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ) :=
      { toFun := fun B ↦ B.comp A
        map_add' := fun B₁ B₂ ↦ ContinuousLinearMap.add_comp B₁ B₂ A
        map_smul' := fun c B ↦ ContinuousLinearMap.smul_comp c B A }
    have hcompL : Continuous (fun B : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ ↦ A.comp B) :=
      (LinearMap.mkContinuous compL ‖A‖ fun B ↦ ContinuousLinearMap.opNorm_comp_le A B).continuous
    have hcompR : Continuous (fun B : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ ↦ B.comp A) :=
      (LinearMap.mkContinuous compR ‖A‖ fun B ↦ by
        simpa [compR, mul_comm] using ContinuousLinearMap.opNorm_comp_le B A).continuous
    exact isClosed_eq (hcompL.comp (continuous_l1ConvOp hT)) (hcompR.comp (continuous_l1ConvOp hT))
  have hA_nat : ∀ m : ℕ, A.comp (unitalRLOp1D 0 T hT ((m : ℝ) + 1)) =
      (unitalRLOp1D 0 T hT ((m : ℝ) + 1)).comp A := by
    intro m
    induction m with
    | zero => simpa using hA
    | succ m ih =>
        have hstep : unitalRLOp1D 0 T hT (((m + 1 : ℕ) : ℝ) + 1) =
            (unitalRLOp1D 0 T hT 1).comp (unitalRLOp1D 0 T hT ((m : ℝ) + 1)) := by
          rw [← unitalRLOp1D_add hT zero_le_one (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
          congr 1; push_cast; ring
        rw [hstep, ← ContinuousLinearMap.comp_assoc, hA, ContinuousLinearMap.comp_assoc, ih,
          ← ContinuousLinearMap.comp_assoc]
  have hgen : Set.range (fun m : ℕ ↦ unitalRLOp1D 0 T hT (m : ℝ) (l1ConstOne 0 T)) ⊆ M := by
    rintro _ ⟨m, rfl⟩
    change A.comp (l1ConvOp T hT (unitalRLOp1D 0 T hT (m : ℝ) (l1ConstOne 0 T))) =
      (l1ConvOp T hT (unitalRLOp1D 0 T hT (m : ℝ) (l1ConstOne 0 T))).comp A
    rw [l1ConvOp_unitalRLOp1D_nat hT m]
    exact hA_nat m
  have hle : (Submodule.span ℝ (Set.range fun m : ℕ ↦
      unitalRLOp1D 0 T hT (m : ℝ) (l1ConstOne 0 T))).topologicalClosure ≤ M := by
    intro x hx
    have hx' : x ∈ closure ((Submodule.span ℝ (Set.range fun m : ℕ ↦
        unitalRLOp1D 0 T hT (m : ℝ) (l1ConstOne 0 T)) : Submodule ℝ (Lp ℝ 1 μ)) : Set (Lp ℝ 1 μ)) :=
      (Submodule.topologicalClosure_coe _).subset hx
    exact hM_closed.closure_subset_iff.mpr (Submodule.span_le.mpr hgen) hx'
  rw [dense_span_unitalRLOp1D_nat_l1ConstOne hT] at hle
  exact hle (Submodule.mem_top : k ∈ (⊤ : Submodule ℝ (Lp ℝ 1 μ)))

/-- Representation of $I^1 \circ A$ as causal convolution with $A \mathbf{1}$ for any bounded
operator $A$ on $L^1(0, T)$ commuting with $I^1$. -/
theorem unitalRLOp1D_one_comp_eq_l1ConvOp {T : ℝ} (hT : 0 < T)
    {A : Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))}
    (hA : A.comp (unitalRLOp1D 0 T hT 1) = (unitalRLOp1D 0 T hT 1).comp A)
    (f : Lp ℝ 1 (volume.restrict (Ioo 0 T))) :
    unitalRLOp1D 0 T hT 1 (A f) = l1ConvOp T hT f (A (l1ConstOne 0 T)) := by
  have hcomm_f := congrArg (fun L ↦ L (l1ConstOne 0 T))
    (comm_l1ConvOp_of_comm_unitalRLOp1D_one hT hA f)
  have hA1 := congrArg (fun L ↦ L f) hA
  simp only [ContinuousLinearMap.comp_apply] at hcomm_f hA1
  rw [← hA1, ← l1ConvOp_l1ConstOne hT, l1ConvOp_comm hT (l1ConstOne 0 T) f, hcomm_f]

/-- Any two bounded operators on $L^1(0, T)$ that commute with $I^1$ commute with each other. -/
theorem comm_of_comm_unitalRLOp1D_one {T : ℝ} (hT : 0 < T)
    {A B : Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))}
    (hA : A.comp (unitalRLOp1D 0 T hT 1) = (unitalRLOp1D 0 T hT 1).comp A)
    (hB : B.comp (unitalRLOp1D 0 T hT 1) = (unitalRLOp1D 0 T hT 1).comp B) :
    A.comp B = B.comp A := by
  ext1 f
  apply unitalRLOp1D_one_injective 0 T hT
  have hA_I1 := congrArg (fun L ↦ L (B f)) hA
  have hA_conv := congrArg (fun L ↦ L f)
    (comm_l1ConvOp_of_comm_unitalRLOp1D_one hT hA (B (l1ConstOne 0 T)))
  simp only [ContinuousLinearMap.comp_apply] at hA_I1 hA_conv ⊢
  calc unitalRLOp1D 0 T hT 1 (A (B f))
      = A (unitalRLOp1D 0 T hT 1 (B f)) := hA_I1.symm
    _ = A (l1ConvOp T hT f (B (l1ConstOne 0 T))) := by
        rw [unitalRLOp1D_one_comp_eq_l1ConvOp hT hB f]
    _ = A (l1ConvOp T hT (B (l1ConstOne 0 T)) f) := by
        rw [l1ConvOp_comm hT f (B (l1ConstOne 0 T))]
    _ = l1ConvOp T hT (B (l1ConstOne 0 T)) (A f) := hA_conv
    _ = l1ConvOp T hT (A f) (B (l1ConstOne 0 T)) := by
        rw [l1ConvOp_comm hT (B (l1ConstOne 0 T)) (A f)]
    _ = unitalRLOp1D 0 T hT 1 (B (A f)) :=
        (unitalRLOp1D_one_comp_eq_l1ConvOp hT hB (A f)).symm

/-! ### Vanishing of $E_\alpha \mathbf{1}$ for All $\alpha > 0$ -/

private lemma semigroup_eq_unitalRLOp1D_nat {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {n : ℕ} (hn : 1 ≤ n) :
    J (n : ℝ) = unitalRLOp1D 0 T hT (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using h_one
  | succ m hm ih =>
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      rw [Nat.cast_add, Nat.cast_one, h_add (m : ℝ) hm_pos 1 zero_lt_one, ih, h_one,
        ← unitalRLOp1D_add hT hm_pos.le zero_le_one]

private lemma unitalRLOp1D_nat_injective {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Function.Injective (unitalRLOp1D 0 T hT (n : ℝ)) := by
  induction n with
  | zero =>
      intro x y h
      simpa using h
  | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, unitalRLOp1D_add hT (Nat.cast_nonneg m) zero_le_one]
      exact ih.comp (unitalRLOp1D_one_injective 0 T hT)

private lemma semigroup_injective_of_pos {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {α : ℝ} (hα : 0 < α) :
    Function.Injective (J α) := by
  obtain ⟨m, hm⟩ := exists_nat_gt α
  have hm1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    rw [hm0, Nat.cast_zero] at hm
    linarith
  have hcomp : (J ((m : ℝ) - α)).comp (J α) = unitalRLOp1D 0 T hT (m : ℝ) := by
    rw [← h_add ((m : ℝ) - α) (sub_pos.mpr hm) α hα, sub_add_cancel,
      semigroup_eq_unitalRLOp1D_nat hT h_one h_add hm1]
  have hinj : Function.Injective ((J ((m : ℝ) - α)).comp (J α)) := by
    rw [hcomp]
    exact unitalRLOp1D_nat_injective hT m
  exact Function.Injective.of_comp hinj

private lemma commErrorOp_comm_J {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (commErrorOp T hT J α).comp (J β) = (J β).comp (commErrorOp T hT J α) :=
  comm_of_comm_unitalRLOp1D_one hT
    ((opCommutator_eq_zero_iff _ _).mp (opCommutator_commErrorOp_one hT h_one h_add hα))
    (comm_unitalRLOp1D_one_of_semigroup hT h_one h_add hβ).symm

private lemma commErrorOp_nat_mul {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : 2 ≤ k) :
    commErrorOp T hT J ((k : ℝ) * r) =
      (k : ℝ) • (J (((k - 1 : ℕ) : ℝ) * r)).comp (commErrorOp T hT J r) := by
  induction k, hk using Nat.le_induction with
  | base =>
      have hcomm := commErrorOp_comm_J hT h_one h_add hr hr
      rw [show ((2 : ℕ) : ℝ) * r = r + r by norm_num; ring,
        commErrorOp_add hT h_one h_add hr hr, hcomm]
      ext1 f
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        show (2 - 1 : ℕ) = 1 by decide, Nat.cast_one, one_mul, Nat.cast_ofNat]
      rw [two_smul]
  | succ m hm ih =>
      have hm_pos : (0 : ℝ) < (m : ℝ) * r := mul_pos (Nat.cast_pos.mpr (by omega)) hr
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) * r := mul_pos (Nat.cast_pos.mpr (by omega)) hr
      have hsplit : ((m + 1 : ℕ) : ℝ) * r = (m : ℝ) * r + r := by push_cast; ring
      have hsub : ((m - 1 : ℕ) : ℝ) * r + r = (m : ℝ) * r := by
        have : (m - 1 : ℕ) + 1 = m := by omega
        calc ((m - 1 : ℕ) : ℝ) * r + r = (((m - 1 : ℕ) + 1 : ℕ) : ℝ) * r := by push_cast; ring
          _ = (m : ℝ) * r := by rw [this]
      rw [hsplit, commErrorOp_add hT h_one h_add hm_pos hr, ih]
      have hcomm := commErrorOp_comm_J hT h_one h_add hr hr
      rw [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hcomm,
        ← ContinuousLinearMap.comp_assoc, ← h_add _ hm1_pos _ hr, hsub, Nat.add_sub_cancel]
      ext1 f
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul]

private lemma commErrorOp_pos_rat {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {q : ℚ} (hq : (0 : ℝ) < (q : ℝ)) :
    commErrorOp T hT J (q : ℝ) = 0 := by
  have hnum_pos : 0 < q.num := by
    have : (0 : ℚ) < q := by exact_mod_cast hq
    exact Rat.num_pos.mpr this
  let p : ℕ := q.num.toNat
  have hp1 : 1 ≤ p := by omega
  have hq_eq : (q : ℝ) = (p : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnum_pos.le).symm
  by_cases hden : q.den = 1
  · rw [hq_eq, hden, Nat.cast_one, div_one]
    exact commErrorOp_nat hT h_one h_add hp1
  · have hden2 : 2 ≤ q.den := by
      have hpos := q.den_pos
      omega
    have hmul : (q.den : ℝ) * (q : ℝ) = (p : ℝ) := by
      rw [hq_eq]
      field_simp [(Nat.cast_pos.mpr q.den_pos).ne']
    have h0 : commErrorOp T hT J ((q.den : ℝ) * (q : ℝ)) = 0 := by
      rw [hmul]
      exact commErrorOp_nat hT h_one h_add hp1
    rw [commErrorOp_nat_mul hT h_one h_add hq hden2] at h0
    have hcomp0 : (J (((q.den - 1 : ℕ) : ℝ) * (q : ℝ))).comp (commErrorOp T hT J (q : ℝ)) = 0 :=
      (smul_eq_zero.mp h0).resolve_left (Nat.cast_pos.mpr q.den_pos).ne'
    have hpos_arg : (0 : ℝ) < ((q.den - 1 : ℕ) : ℝ) * (q : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) hq
    have hinj := semigroup_injective_of_pos hT h_one h_add hpos_arg
    ext1 f
    apply hinj
    have hf := congrArg (fun L ↦ L f) hcomp0
    simpa [ContinuousLinearMap.comp_apply] using hf

private lemma commErrorOp_l1ConstOne_eq {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {γ : ℝ} (hγ : 0 < γ) :
    commErrorOp T hT J γ (l1ConstOne 0 T) =
      mulIdL1Op T hT (J γ (l1ConstOne 0 T)) -
        (γ + 1) • unitalRLOp1D 0 T hT 1 (J γ (l1ConstOne 0 T)) := by
  have hcomm := congrArg (fun L ↦ L (l1ConstOne 0 T))
    (comm_unitalRLOp1D_one_of_semigroup hT h_one h_add hγ)
  simp only [ContinuousLinearMap.comp_apply] at hcomm
  simp only [commErrorOp_def, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    opCommutator_apply, mulIdL1Op_l1ConstOne hT, ← hcomm, add_smul, one_smul]
  abel

private lemma continuousAt_commErrorOp_l1ConstOne {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hcont : ContinuousAt (fun γ : ℝ ↦ J γ (l1ConstOne 0 T)) α₀) :
    ContinuousAt (fun γ : ℝ ↦ commErrorOp T hT J γ (l1ConstOne 0 T)) α₀ := by
  have hcont_rhs : ContinuousAt (fun γ : ℝ ↦
      mulIdL1Op T hT (J γ (l1ConstOne 0 T)) -
        (γ + 1) • unitalRLOp1D 0 T hT 1 (J γ (l1ConstOne 0 T))) α₀ :=
    ((mulIdL1Op T hT).continuous.continuousAt.comp hcont).sub
      ((continuousAt_id.add continuousAt_const).smul
        ((unitalRLOp1D 0 T hT 1).continuous.continuousAt.comp hcont))
  refine hcont_rhs.congr ?_
  filter_upwards [Ioi_mem_nhds hα₀] with γ hγ
  exact (commErrorOp_l1ConstOne_eq hT h_one h_add hγ).symm

private lemma commErrorOp_l1ConstOne_eq_zero {T : ℝ} (hT : 0 < T)
    {J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T)))}
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hcont : ContinuousAt (fun γ : ℝ ↦ J γ (l1ConstOne 0 T)) α₀)
    {α : ℝ} (hα : 0 < α) :
    commErrorOp T hT J α (l1ConstOne 0 T) = 0 := by
  have hcontE := continuousAt_commErrorOp_l1ConstOne hT h_one h_add hα₀ hcont
  have hE0 : commErrorOp T hT J α₀ (l1ConstOne 0 T) = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcontE ε hε
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
      (max_lt (by linarith : (0 : ℝ) < α₀ + δ) (by linarith : α₀ - δ < α₀ + δ))
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
    have hq_dist : dist (q : ℝ) α₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right _ _).trans_lt hq_lo], by linarith⟩
    have hnear := hδ hq_dist
    rw [commErrorOp_pos_rat hT h_one h_add hq_pos, zero_apply, dist_zero_left] at hnear
    exact hnear.le
  let G : ℝ → Lp ℝ 1 (volume.restrict (Ioo 0 T)) :=
    fun γ ↦ commErrorOp T hT J (α + γ) (l1ConstOne 0 T)
  have hcontG : ContinuousAt G α₀ := by
    have hcont_sum : ContinuousAt (fun γ : ℝ ↦
        commErrorOp T hT J α (J γ (l1ConstOne 0 T)) +
          J α (commErrorOp T hT J γ (l1ConstOne 0 T))) α₀ :=
      ((commErrorOp T hT J α).continuous.continuousAt.comp hcont).add
        ((J α).continuous.continuousAt.comp hcontE)
    refine hcont_sum.congr ?_
    filter_upwards [Ioi_mem_nhds hα₀] with γ hγ
    simp only [G, commErrorOp_add hT h_one h_add hα hγ, add_apply, ContinuousLinearMap.comp_apply]
  have hG0 : G α₀ = 0 := by
    rw [← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcontG ε hε
    obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn
      (max_lt (by linarith : α < α + α₀ + δ) (by linarith : α + α₀ - δ < α + α₀ + δ))
    have hq_gt_α : α < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
    have hq_pos : (0 : ℝ) < (q : ℝ) := hα.trans hq_gt_α
    have hγ_dist : dist ((q : ℝ) - α) α₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right _ _).trans_lt hq_lo], by linarith⟩
    have hnear := hδ hγ_dist
    have hGγ : G ((q : ℝ) - α) = 0 := by
      simp only [G, add_sub_cancel, commErrorOp_pos_rat hT h_one h_add hq_pos, zero_apply]
    rw [hGγ, dist_zero_left] at hnear
    exact hnear.le
  have hJα₀E : J α₀ (commErrorOp T hT J α (l1ConstOne 0 T)) = 0 := by
    have hcomm := congrArg (fun L ↦ L (l1ConstOne 0 T))
      (commErrorOp_comm_J hT h_one h_add hα hα₀)
    simp only [ContinuousLinearMap.comp_apply] at hcomm
    have hG0' := hG0
    simp only [G, commErrorOp_add hT h_one h_add hα hα₀, add_apply,
      ContinuousLinearMap.comp_apply, hE0, map_zero, add_zero] at hG0'
    rw [← hcomm, hG0']
  exact semigroup_injective_of_pos hT h_one h_add hα₀ (by simpa using hJα₀E)

/-! ### Integrating-Factor Fubini ODE Step -/

private lemma integral_rpow_neg_step {α u b : ℝ} (hα : 0 < α) (hu : 0 < u) (hub : u ≤ b) :
    ∫ t in Ioo u b, (α + 1) * t ^ (-(α + 2)) = u ^ (-(α + 1)) - b ^ (-(α + 1)) := by
  have hb : 0 < b := lt_of_lt_of_le hu hub
  have hne : -(α + 2) ≠ -1 := by linarith
  have h0_not : (0 : ℝ) ∉ uIcc u b := by
    rw [uIcc_of_le hub]
    intro h0
    linarith [h0.1]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hub,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hne, h0_not⟩)]
  have hexp : -(α + 2) + 1 = -(α + 1) := by ring
  rw [hexp]
  have hα1 : α + 1 ≠ 0 := by linarith
  field_simp [hα1]
  ring

private lemma integrating_factor_const_on_Ioo {T α : ℝ} (hα : 0 < α)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T) volume)
    (hode : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t * g t = (α + 1) * ∫ s in Ioo 0 t, g s)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < T) :
    b ^ (-(α + 1)) * (∫ s in Ioo 0 b, g s) = a ^ (-(α + 1)) * (∫ s in Ioo 0 a, g s) := by
  let μa := volume.restrict (Ioo a b)
  let μb := volume.restrict (Ioo 0 b)
  have hsub_ab : Ioo a b ⊆ Ioo 0 T := Ioo_subset_Ioo ha.le hb.le
  have hsub_0b : Ioo 0 b ⊆ Ioo 0 T := Ioo_subset_Ioo_right hb.le
  have hsub_0a : Ioo 0 a ⊆ Ioo 0 T := Ioo_subset_Ioo_right (hab.trans_lt hb).le
  have hg_ab : Integrable g μa := hg.mono_set hsub_ab
  have hg_0b : Integrable g μb := hg.mono_set hsub_0b
  have hcont_pow : ∀ r : ℝ, ContinuousOn (fun t : ℝ ↦ t ^ r) (Icc a b) := fun r ↦
    continuousOn_id.rpow_const fun t ht ↦ Or.inl (lt_of_lt_of_le ha ht.1).ne'
  have hbdd_pow : ∀ r : ℝ, ∃ C : ℝ, ∀ t ∈ Ioo a b, ‖t ^ r‖ ≤ C := fun r ↦
    let ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont_pow r)
    ⟨C, fun t ht ↦ hC t (Ioo_subset_Icc_self ht)⟩
  obtain ⟨C1, hC1⟩ := hbdd_pow (-(α + 1))
  obtain ⟨C2, hC2⟩ := hbdd_pow (-(α + 2))
  have hpiece1_int : Integrable (fun t : ℝ ↦ t ^ (-(α + 1)) * g t) μa := by
    refine (hg_ab.norm.const_mul (max C1 0)).mono'
      ((measurable_id.pow_const _).aestronglyMeasurable.mul hg_ab.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hC1 t ht).trans (le_max_left _ _)) (norm_nonneg _)
  let K : ℝ × ℝ → ℝ :=
    {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p : ℝ × ℝ ↦ ((α + 1) * p.1 ^ (-(α + 2))) * g p.2)
  have hK_meas : AEStronglyMeasurable K (μa.prod μb) :=
    ((((measurable_fst.pow_const _).const_mul (α + 1)).aestronglyMeasurable.mul
      hg_0b.aestronglyMeasurable.comp_snd).indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet)
  have hK_int : Integrable K (μa.prod μb) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ ((α + 1) * max C2 0) * ‖g p.2‖) (μa.prod μb) :=
      ((integrable_const ((α + 1) * max C2 0)).mul_prod hg_0b.norm)
    refine hdom.mono' hK_meas ?_
    have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂(μa.prod μb), p.1 ∈ Ioo a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hprod_ae] with p hp1
    have hnorm_p1 : ‖p.1 ^ (-(α + 2))‖ ≤ max C2 0 := (hC2 p.1 hp1).trans (le_max_left _ _)
    by_cases hlt : p.2 < p.1
    · have hm : p ∈ {q : ℝ × ℝ | q.2 < q.1} := hlt
      simp only [K, indicator_of_mem hm, norm_mul, Real.norm_eq_abs (α + 1),
        abs_of_pos (by linarith : 0 < α + 1)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnorm_p1 (by linarith)) (norm_nonneg _)
    · have hnm : p ∉ {q : ℝ × ℝ | q.2 < q.1} := hlt
      simp only [K, indicator_of_notMem hnm, norm_zero]
      exact mul_nonneg (mul_nonneg (by linarith) (le_max_right _ _)) (norm_nonneg _)
  have hrow : ∀ t ∈ Ioo a b,
      (∫ s, K (t, s) ∂μb) = ((α + 1) * t ^ (-(α + 2))) * ∫ s in Ioo 0 t, g s := fun t ht ↦ by
    have hsub_0t : Ioo 0 t ⊆ Ioo 0 b := Ioo_subset_Ioo_right ht.2.le
    have hslice : (fun s ↦ K (t, s)) =ᵐ[μb]
        (Ioo 0 t).indicator (fun s ↦ ((α + 1) * t ^ (-(α + 2))) * g s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      by_cases hst : s < t
      · have hm : s ∈ Ioo 0 t := ⟨hs.1, hst⟩
        simp [K, hst, indicator_of_mem hm]
      · simp [K, hst]
    rw [integral_congr_ae hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub_0t, integral_const_mul]
  have hpiece_eq : (∫ t in Ioo a b, t ^ (-(α + 1)) * g t) =
      ∫ t in Ioo a b, ((α + 1) * t ^ (-(α + 2))) * ∫ s in Ioo 0 t, g s := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_ab hode,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have ht_pos : 0 < t := lt_trans ha hmem.1
    have hpow : t ^ (-(α + 1)) = t ^ (-(α + 2)) * t := by
      rw [← Real.rpow_add_one ht_pos.ne']
      congr 1; ring
    calc t ^ (-(α + 1)) * g t = t ^ (-(α + 2)) * (t * g t) := by rw [hpow, mul_assoc]
      _ = t ^ (-(α + 2)) * ((α + 1) * ∫ s in Ioo 0 t, g s) := by rw [ht]
      _ = ((α + 1) * t ^ (-(α + 2))) * ∫ s in Ioo 0 t, g s := by ring
  have hcol : ∀ s ∈ Ioo 0 b,
      (∫ t, K (t, s) ∂μa) = ((max a s) ^ (-(α + 1)) - b ^ (-(α + 1))) * g s := fun s hs ↦ by
    have hsub_mb : Ioo (max a s) b ⊆ Ioo a b := Ioo_subset_Ioo_left (le_max_left a s)
    have hslice : (fun t ↦ K (t, s)) =ᵐ[μa]
        (Ioo (max a s) b).indicator (fun t ↦ ((α + 1) * t ^ (-(α + 2))) * g s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      by_cases hst : s < t
      · have hm : t ∈ Ioo (max a s) b := ⟨max_lt ht.1 hst, ht.2⟩
        simp [K, hst, indicator_of_mem hm]
      · simp [K, hst]
    rw [integral_congr_ae hslice, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset hsub_mb, integral_mul_const,
      integral_rpow_neg_step hα (lt_of_lt_of_le ha (le_max_left a s)) (max_le hab hs.2.le)]
  have hFub : (∫ t in Ioo a b, ((α + 1) * t ^ (-(α + 2))) * ∫ s in Ioo 0 t, g s) =
      ∫ s in Ioo 0 b, ((max a s) ^ (-(α + 1)) - b ^ (-(α + 1))) * g s := by
    calc (∫ t in Ioo a b, ((α + 1) * t ^ (-(α + 2))) * ∫ s in Ioo 0 t, g s)
        = ∫ t, (∫ s, K (t, s) ∂μb) ∂μa :=
          integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hrow t ht).symm)
      _ = ∫ p, K p ∂(μa.prod μb) := (integral_prod K hK_int).symm
      _ = ∫ s, (∫ t, K (t, s) ∂μa) ∂μb := by
          rw [← integral_prod_swap]; exact integral_prod _ hK_int.swap
      _ = ∫ s in Ioo 0 b, ((max a s) ^ (-(α + 1)) - b ^ (-(α + 1))) * g s :=
          integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hcol s hs)
  have hsplit_set : (Ioo 0 b : Set ℝ) =ᵐ[volume] Ioo 0 a ∪ Ioo a b := by
    have h1 : (Ioo 0 a ∪ Ioo a b : Set ℝ) = Ioo 0 b \ {a} := by
      ext s; simp only [mem_union, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨h1, h2.trans_le hab⟩, h2.ne⟩
        · exact ⟨⟨ha.trans h1, h2⟩, h1.ne'⟩
      · rintro ⟨⟨h1, h2⟩, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨h1, hlt⟩
        · exact Or.inr ⟨hgt, h2⟩
    rw [h1]
    exact (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (by simp))).symm
  have hdisj : Disjoint (Ioo 0 a) (Ioo a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_irrefl _ (h1.2.trans h2.1)
  have hfun_int_0a : IntegrableOn (fun s ↦ ((max a s) ^ (-(α + 1)) - b ^ (-(α + 1))) * g s)
      (Ioo 0 a) volume :=
    IntegrableOn.congr_fun
      ((hg.mono_set hsub_0a).const_mul (a ^ (-(α + 1)) - b ^ (-(α + 1))))
      (fun s hs ↦ by rw [max_eq_left hs.2.le]) measurableSet_Ioo
  have hfun_int_ab : IntegrableOn (fun s ↦ ((max a s) ^ (-(α + 1)) - b ^ (-(α + 1))) * g s)
      (Ioo a b) volume :=
    IntegrableOn.congr_fun (hpiece1_int.sub (hg_ab.const_mul (b ^ (-(α + 1)))))
      (fun s hs ↦ by rw [max_eq_right hs.1.le, sub_mul]; rfl) measurableSet_Ioo
  have hRHS : (∫ s in Ioo 0 b, ((max a s) ^ (-(α + 1)) - b ^ (-(α + 1))) * g s) =
      (a ^ (-(α + 1)) - b ^ (-(α + 1))) * (∫ s in Ioo 0 a, g s) +
        ((∫ s in Ioo a b, s ^ (-(α + 1)) * g s) - b ^ (-(α + 1)) * ∫ s in Ioo a b, g s) := by
    rw [setIntegral_congr_set hsplit_set,
      setIntegral_union hdisj measurableSet_Ioo hfun_int_0a hfun_int_ab]
    congr 1
    · rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [max_eq_left hs.2.le]
    · rw [← integral_const_mul, ← integral_sub hpiece1_int (hg_ab.const_mul _)]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [max_eq_right hs.1.le, sub_mul]
  have hadd_g : (∫ s in Ioo 0 b, g s) = (∫ s in Ioo 0 a, g s) + ∫ s in Ioo a b, g s := by
    rw [setIntegral_congr_set hsplit_set,
      setIntegral_union hdisj measurableSet_Ioo (hg.mono_set hsub_0a) hg_ab]
  have hcombine := hpiece_eq.trans (hFub.trans hRHS)
  rw [sub_mul] at hcombine
  rw [hadd_g, mul_add]
  linarith

/-! ### Main Results: Scalar-Factor Lemma and Direct Cauchy Deduction -/

/-- If a semigroup family $J^\alpha$ ($\alpha > 0$) of bounded linear operators on $L^1(0, T)$
satisfies $J^1 = I^1$, $J^{\alpha + \beta} = J^\alpha \circ J^\beta$, and continuity of
$\alpha \mapsto J^\alpha \mathbf{1}$ at a single point $\alpha_0 > 0$, then for every
$\alpha > 0$ there exists a scalar $c \in \mathbb{R}$ with $J^\alpha = c I^\alpha$. -/
theorem lemma_4_6_auxiliar {T : ℝ} (hT : 0 < T)
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))))
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ : ℝ, 0 < α₀ ∧ ContinuousAt (fun γ : ℝ ↦ J γ (l1ConstOne 0 T)) α₀) :
    ∀ α : ℝ, 0 < α → ∃ c : ℝ, J α = c • unitalRLOp1D 0 T hT α := by
  obtain ⟨α₀, hα₀, hcont⟩ := h_cont
  intro α hα
  have hE0 := commErrorOp_l1ConstOne_eq_zero hT h_one h_add hα₀ hcont hα
  have hEq : mulIdL1Op T hT (J α (l1ConstOne 0 T)) =
      (α + 1) • unitalRLOp1D 0 T hT 1 (J α (l1ConstOne 0 T)) :=
    sub_eq_zero.mp ((commErrorOp_l1ConstOne_eq hT h_one h_add hα).symm.trans hE0)
  let g : ℝ → ℝ := (J α (l1ConstOne 0 T) : ℝ → ℝ)
  have hode : ∀ᵐ t ∂volume.restrict (Ioo 0 T), t * g t = (α + 1) * ∫ s in Ioo 0 t, g s := by
    have hae := Lp.ext_iff.mp hEq
    filter_upwards [coeFn_mulIdL1Op hT (J α (l1ConstOne 0 T)), hae,
      Lp.coeFn_smul (α + 1) (unitalRLOp1D 0 T hT 1 (J α (l1ConstOne 0 T))),
      coeFn_unitalRLOp1D_of_pos hT zero_lt_one (J α (l1ConstOne 0 T))] with t hN hE hsmul hI1
    rw [← hN, hE, hsmul, Pi.smul_apply, smul_eq_mul, hI1, riemannLiouvilleIntegral_one]
  let t₀ : ℝ := T / 2
  have ht₀_pos : 0 < t₀ := half_pos hT
  have ht₀_lt : t₀ < T := half_lt_self hT
  let C : ℝ := t₀ ^ (-(α + 1)) * ∫ s in Ioo 0 t₀, g s
  let c : ℝ := C * Real.Gamma (α + 2)
  have hX_eq : ∀ t ∈ Ioo 0 T, ∫ s in Ioo 0 t, g s = c * (t ^ (α + 1) / Real.Gamma (α + 2)) := by
    intro t ht
    have hconst : t ^ (-(α + 1)) * ∫ s in Ioo 0 t, g s = C := by
      rcases le_total t t₀ with hle | hle
      · exact (integrating_factor_const_on_Ioo hα
          (L1.integrable_coeFn (J α (l1ConstOne 0 T))) hode ht.1 hle ht₀_lt).symm
      · exact integrating_factor_const_on_Ioo hα
          (L1.integrable_coeFn (J α (l1ConstOne 0 T))) hode ht₀_pos hle ht.2
    have hG : Real.Gamma (α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hmul : t ^ (α + 1) * t ^ (-(α + 1)) = 1 := by
      rw [← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero]
    calc ∫ s in Ioo 0 t, g s
        = (t ^ (α + 1) * t ^ (-(α + 1))) * ∫ s in Ioo 0 t, g s := by rw [hmul, one_mul]
      _ = t ^ (α + 1) * (t ^ (-(α + 1)) * ∫ s in Ioo 0 t, g s) := by ring
      _ = t ^ (α + 1) * C := by rw [hconst]
      _ = c * (t ^ (α + 1) / Real.Gamma (α + 2)) := by dsimp [c]; field_simp [hG]
  have hI1_one : unitalRLOp1D 0 T hT 1 (J α (l1ConstOne 0 T)) =
      unitalRLOp1D 0 T hT 1 (c • unitalRLOp1D 0 T hT α (l1ConstOne 0 T)) := by
    rw [map_smul]
    conv_rhs =>
      rw [← ContinuousLinearMap.comp_apply, ← unitalRLOp1D_add hT zero_le_one hα.le, add_comm 1 α]
    rw [Lp.ext_iff]
    filter_upwards [coeFn_unitalRLOp1D_of_pos hT zero_lt_one (J α (l1ConstOne 0 T)),
      Lp.coeFn_smul c (unitalRLOp1D 0 T hT (α + 1) (l1ConstOne 0 T)),
      coeFn_unitalRLOp1D_l1ConstOne hT (by linarith : 0 ≤ α + 1),
      ae_restrict_mem measurableSet_Ioo] with t h1 hsmul hrl ht
    rw [h1, hsmul, Pi.smul_apply, smul_eq_mul, hrl, riemannLiouvilleIntegral_one, sub_zero,
      show α + 1 + 1 = α + 2 by ring]
    exact hX_eq t ht
  have hJ1 : J α (l1ConstOne 0 T) = c • unitalRLOp1D 0 T hT α (l1ConstOne 0 T) :=
    unitalRLOp1D_one_injective 0 T hT hI1_one
  refine ⟨c, ?_⟩
  ext1 f
  apply unitalRLOp1D_one_injective 0 T hT
  have hJ_comm : (J α).comp (unitalRLOp1D 0 T hT 1) = (unitalRLOp1D 0 T hT 1).comp (J α) :=
    (comm_unitalRLOp1D_one_of_semigroup hT h_one h_add hα).symm
  have hI_comm : (unitalRLOp1D 0 T hT α).comp (unitalRLOp1D 0 T hT 1) =
      (unitalRLOp1D 0 T hT 1).comp (unitalRLOp1D 0 T hT α) :=
    unitalRLOp1D_comm hT hα.le zero_le_one
  calc unitalRLOp1D 0 T hT 1 (J α f)
      = l1ConvOp T hT f (J α (l1ConstOne 0 T)) :=
        unitalRLOp1D_one_comp_eq_l1ConvOp hT hJ_comm f
    _ = l1ConvOp T hT f (c • unitalRLOp1D 0 T hT α (l1ConstOne 0 T)) := by rw [hJ1]
    _ = c • l1ConvOp T hT f (unitalRLOp1D 0 T hT α (l1ConstOne 0 T)) := map_smul _ _ _
    _ = c • unitalRLOp1D 0 T hT 1 (unitalRLOp1D 0 T hT α f) := by
        rw [unitalRLOp1D_one_comp_eq_l1ConvOp hT hI_comm f]
    _ = unitalRLOp1D 0 T hT 1 ((c • unitalRLOp1D 0 T hT α) f) := by
        simp [smul_apply, map_smul]

private lemma auxiliar_scalar_factor_props {T : ℝ} (hT : 0 < T)
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))))
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hcont : ContinuousAt (fun γ : ℝ ↦ J γ (l1ConstOne 0 T)) α₀) :
    ∃ c : ℝ → ℝ,
      (∀ α : ℝ, 0 < α → J α = c α • unitalRLOp1D 0 T hT α) ∧
      c 1 = 1 ∧
      (∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → c (α + β) = c α * c β) ∧
      ContinuousAt c α₀ := by
  have hscalar := lemma_4_6_auxiliar hT J h_one h_add ⟨α₀, hα₀, hcont⟩
  let c : ℝ → ℝ := fun α ↦
    (Real.Gamma (α + 2) / T ^ (α + 1)) * ∫ t in Ioo 0 T, (J α (l1ConstOne 0 T) : ℝ → ℝ) t
  have hI_int : ∀ α : ℝ, 0 < α →
      ∫ t in Ioo 0 T, (unitalRLOp1D 0 T hT α (l1ConstOne 0 T) : ℝ → ℝ) t =
        T ^ (α + 1) / Real.Gamma (α + 2) := fun α hα ↦ by
    have hnorm := norm_unitalRLOp1D_l1ConstOne hT hα.le
    rw [L1.norm_eq_integral_norm, sub_zero] at hnorm
    rw [← hnorm]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_unitalRLOp1D_l1ConstOne hT hα.le,
      ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have hpos : 0 ≤ t ^ α / Real.Gamma (α + 1) :=
      div_nonneg (Real.rpow_nonneg hmem.1.le _) (Real.Gamma_pos_of_pos (by linarith)).le
    rw [ht, sub_zero, Real.norm_eq_abs, abs_of_nonneg hpos]
  have hJ_eq : ∀ α : ℝ, 0 < α → J α = c α • unitalRLOp1D 0 T hT α := fun α hα ↦ by
    obtain ⟨c₀, hc₀⟩ := hscalar α hα
    have hc_val : c α = c₀ := by
      have hint : ∫ t in Ioo 0 T, (J α (l1ConstOne 0 T) : ℝ → ℝ) t =
          c₀ * (T ^ (α + 1) / Real.Gamma (α + 2)) := by
        rw [← hI_int α hα, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c₀ (unitalRLOp1D 0 T hT α (l1ConstOne 0 T))] with t ht
        have heval : J α (l1ConstOne 0 T) = c₀ • unitalRLOp1D 0 T hT α (l1ConstOne 0 T) := by
          rw [hc₀]; rfl
        rw [heval, ht, Pi.smul_apply, smul_eq_mul]
      dsimp only [c]
      rw [hint]
      have hG : Real.Gamma (α + 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hTp : T ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
      field_simp [hG, hTp]
    rwa [hc_val]
  have hc_one : c 1 = 1 := by
    have h1 := congrArg (fun L ↦ L (l1ConstOne 0 T)) ((hJ_eq 1 zero_lt_one).symm.trans h_one)
    simp only [smul_apply] at h1
    have hsub : (c 1 - 1) • unitalRLOp1D 0 T hT 1 (l1ConstOne 0 T) = 0 := by
      rw [sub_smul, one_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
      (unitalRLOp1D_l1ConstOne_ne_zero hT zero_le_one))
  have hc_mul : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → c (α + β) = c α * c β := fun α hα β hβ ↦ by
    have h1 : c (α + β) • unitalRLOp1D 0 T hT (α + β) (l1ConstOne 0 T) =
        (c α * c β) • unitalRLOp1D 0 T hT (α + β) (l1ConstOne 0 T) := by
      calc c (α + β) • unitalRLOp1D 0 T hT (α + β) (l1ConstOne 0 T)
          = J (α + β) (l1ConstOne 0 T) := by rw [hJ_eq (α + β) (add_pos hα hβ)]; rfl
        _ = J α (J β (l1ConstOne 0 T)) := by rw [h_add α hα β hβ]; rfl
        _ = c α • unitalRLOp1D 0 T hT α (c β • unitalRLOp1D 0 T hT β (l1ConstOne 0 T)) := by
            rw [hJ_eq α hα, hJ_eq β hβ]; rfl
        _ = (c α * c β) • unitalRLOp1D 0 T hT (α + β) (l1ConstOne 0 T) := by
            rw [map_smul, smul_smul, ← ContinuousLinearMap.comp_apply,
              ← unitalRLOp1D_add hT hα.le hβ.le]
    have hsub : (c (α + β) - c α * c β) • unitalRLOp1D 0 T hT (α + β) (l1ConstOne 0 T) = 0 := by
      rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
      (unitalRLOp1D_l1ConstOne_ne_zero hT (add_pos hα hβ).le))
  have hc_cont : ContinuousAt c α₀ := by
    have hpre : ContinuousAt (fun α : ℝ ↦ Real.Gamma (α + 2) / T ^ (α + 1)) α₀ :=
      ContinuousAt.div
        ((Real.differentiableAt_Gamma fun m _ ↦ by
          linarith [neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) m)]).continuousAt.comp
          (continuousAt_id.add continuousAt_const))
        (continuousAt_const.rpow (continuousAt_id.add continuousAt_const) (Or.inl hT.ne'))
        (Real.rpow_pos_of_pos hT _).ne'
    have hint_cont : Continuous (fun f : Lp ℝ 1 (volume.restrict (Ioo 0 T)) ↦
        ∫ t in Ioo 0 T, (f : ℝ → ℝ) t) := by
      refine continuous_iff_continuousAt.mpr fun f ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
        ⟨ε, hε, fun {g} hg ↦ ?_⟩
      rw [Real.dist_eq, ← integral_sub (L1.integrable_coeFn g) (L1.integrable_coeFn f),
        ← Real.norm_eq_abs]
      have hsub_ae : (fun t ↦ (g : ℝ → ℝ) t - (f : ℝ → ℝ) t) =ᵐ[volume.restrict (Ioo 0 T)]
          ((g - f : Lp ℝ 1 (volume.restrict (Ioo 0 T))) : ℝ → ℝ) :=
        (Lp.coeFn_sub g f).symm
      rw [integral_congr_ae hsub_ae]
      calc ‖∫ t in Ioo 0 T, ((g - f : Lp ℝ 1 (volume.restrict (Ioo 0 T))) : ℝ → ℝ) t‖
          ≤ ∫ t in Ioo 0 T, ‖((g - f : Lp ℝ 1 (volume.restrict (Ioo 0 T))) : ℝ → ℝ) t‖ :=
            norm_integral_le_integral_norm _
        _ = ‖g - f‖ := (L1.norm_eq_integral_norm (g - f)).symm
        _ = dist g f := (dist_eq_norm g f).symm
        _ < ε := hg
    exact hpre.mul (hint_cont.continuousAt.comp hcont)
  exact ⟨c, hJ_eq, hc_one, hc_mul, hc_cont⟩

/-- **Corollary 4.7 via `lemma_4_6_auxiliar` and Theorem 4.2**:
defining $G^\alpha f = c_\alpha I^\alpha f$ on `LaplaceSpace1D` ($\alpha > 0$) yields a
locally $L^1$-continuous semigroup with $G^1 = I^1$ and $\alpha \mapsto \widehat{G^\alpha 1}(x)$
continuous at $\alpha_0$ for every $x > 0$; Theorem 4.2 (`halfLine_general_rl_characterization`)
gives $G^\alpha = I^\alpha$, hence $c_\alpha = 1$ and $J^\alpha = I^\alpha$ on $L^1(0, T)$. -/
theorem corollary_4_7_via_auxiliar_laplace {T : ℝ} (hT : 0 < T)
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))))
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ : ℝ, 0 < α₀ ∧ ContinuousAt (fun γ : ℝ ↦ J γ (l1ConstOne 0 T)) α₀) :
    ∀ α : ℝ, 0 < α → J α = unitalRLOp1D 0 T hT α := by
  obtain ⟨α₀, hα₀, hcont⟩ := h_cont
  obtain ⟨c, hJ_eq, hc_one, hc_mul, hc_cont⟩ :=
    auxiliar_scalar_factor_props hT J h_one h_add hα₀ hcont
  let G : ℝ → LaplaceSpace1D →ₗ[ℝ] LaplaceSpace1D := fun α ↦ c α • halfLineRLOp α
  have hG_cont_L1 : ∀ α > 0, IsLocallyL1Continuous1D (G α) := fun α _ ↦
    (isLocallyL1Continuous1D_iff_exists_bound (G α)).mpr fun S hS ↦ by
      obtain ⟨C, hC, hbd⟩ := (isLocallyL1Continuous1D_iff_exists_bound (halfLineRLOp α)).mp
        (isLocallyL1Continuous1D_halfLineRLOp α) S hS
      refine ⟨|c α| * C, mul_nonneg (abs_nonneg _) hC, fun f ↦ ?_⟩
      change laplaceL1Seminorm1D S (c α • halfLineRLOp α f) ≤ _
      rw [laplaceL1Seminorm1D_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbd f) (abs_nonneg _)
  have hG_one : G 1 = halfLineRLOp 1 := by dsimp only [G]; rw [hc_one, one_smul]
  have hG_add : ∀ α > 0, ∀ β > 0, G (α + β) = (G α).comp (G β) := fun α hα β hβ ↦
    LinearMap.ext fun f ↦ by
      change c (α + β) • halfLineRLOp (α + β) f = c α • halfLineRLOp α (c β • halfLineRLOp β f)
      rw [hc_mul α hα β hβ, map_smul, smul_smul, ← LinearMap.comp_apply, ← halfLineRLOp_add hα hβ]
  have hG_cont : ∀ x > 0, ∃ α₁ > 0, ContinuousWithinAt
      (fun α ↦ laplaceSpaceTransform1D (G α laplaceConstOne1D) x) (Ioi 0) α₁ := fun x hx ↦ by
    have hpow : ContinuousAt (fun α : ℝ ↦ c α * ((1 / x) / x ^ α)) α₀ :=
      hc_cont.mul (continuousAt_const.div
        (continuousAt_const.rpow continuousAt_id (Or.inl hx.ne'))
        (Real.rpow_pos_of_pos hx α₀).ne')
    refine ⟨α₀, hα₀, hpow.continuousWithinAt.congr (fun α hα ↦ ?_) ?_⟩
    · simp only [G, LinearMap.smul_apply, laplaceSpaceTransform1D_smul,
        laplaceSpaceTransform1D_halfLineRLOp hα hx, laplaceSpaceTransform1D_laplaceConstOne1D hx]
    · simp only [G, LinearMap.smul_apply, laplaceSpaceTransform1D_smul,
        laplaceSpaceTransform1D_halfLineRLOp hα₀ hx, laplaceSpaceTransform1D_laplaceConstOne1D hx]
  have hG_eq := halfLine_general_rl_characterization hG_cont_L1 hG_one hG_add hG_cont
  intro α hα
  have heval := congrArg (fun L ↦ laplaceSpaceTransform1D (L laplaceConstOne1D) 1) (hG_eq α hα)
  have h1 : laplaceSpaceTransform1D (halfLineRLOp α laplaceConstOne1D) 1 = 1 := by
    rw [laplaceSpaceTransform1D_halfLineRLOp hα zero_lt_one,
      laplaceSpaceTransform1D_laplaceConstOne1D zero_lt_one, Real.one_rpow, div_one, div_one]
  change laplaceSpaceTransform1D (c α • halfLineRLOp α laplaceConstOne1D) 1 = _ at heval
  rw [laplaceSpaceTransform1D_smul, h1, mul_one] at heval
  rw [hJ_eq α hα, heval, one_smul]

/-- **Remark 4.8**: Direct Cauchy-equation deduction of the one-dimensional Cartwright–McMullen
characterization on $L^1(0, T)$ from `lemma_4_6_auxiliar`, avoiding the unbounded-interval Laplace
extension. -/
theorem corollary_4_7_via_auxiliar_cauchy {T : ℝ} (hT : 0 < T)
    (J : ℝ → (Lp ℝ 1 (volume.restrict (Ioo 0 T)) →L[ℝ] Lp ℝ 1 (volume.restrict (Ioo 0 T))))
    (h_one : J 1 = unitalRLOp1D 0 T hT 1)
    (h_add : ∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β → J (α + β) = (J α).comp (J β))
    (h_cont : ∃ α₀ : ℝ, 0 < α₀ ∧ ContinuousAt (fun γ : ℝ ↦ J γ (l1ConstOne 0 T)) α₀) :
    ∀ α : ℝ, 0 < α → J α = unitalRLOp1D 0 T hT α := by
  obtain ⟨α₀, hα₀, hcont⟩ := h_cont
  obtain ⟨c, hJ_eq, hc_one, hc_mul, hc_cont⟩ :=
    auxiliar_scalar_factor_props hT J h_one h_add hα₀ hcont
  have hc_pos : ∀ α : ℝ, 0 < α → 0 < c α := fun α hα ↦ by
    have hnn : 0 ≤ c α := by
      rw [show α = α / 2 + α / 2 by ring, hc_mul (α / 2) (half_pos hα) (α / 2) (half_pos hα)]
      exact mul_self_nonneg _
    have hne : c α ≠ 0 := by
      intro h0
      have hJ0 : J α = 0 := by rw [hJ_eq α hα, h0]; ext1 f; simp
      have hinj := semigroup_injective_of_pos hT h_one h_add hα
      exact l1ConstOne_ne_zero hT (hinj (by simp [hJ0]))
    exact lt_of_le_of_ne hnn hne.symm
  obtain ⟨k, hk⟩ := exists_eq_mul_of_cauchy_Ioi (a := 0) le_rfl (h := fun α ↦ Real.log (c α))
    (fun α hα β hβ ↦ by
      rw [hc_mul α hα β hβ, Real.log_mul (hc_pos α hα).ne' (hc_pos β hβ).ne'])
    ⟨α₀, hα₀, ((Real.continuousAt_log (hc_pos α₀ hα₀).ne').comp hc_cont).continuousWithinAt⟩
  have hk0 : k = 0 := by
    have h1 := hk 1 zero_lt_one
    rw [hc_one, Real.log_one, mul_one] at h1
    exact h1.symm
  intro α hα
  have hlog : Real.log (c α) = 0 := by rw [hk α hα, hk0, zero_mul]
  have hc1 : c α = 1 := by
    have := congrArg Real.exp hlog
    rwa [Real.exp_log (hc_pos α hα), Real.exp_zero] at this
  rw [hJ_eq α hα, hc1, one_smul]

/-- Non-vacuity witness: the Riemann–Liouville family `unitalRLOp1D 0 1` satisfies all hypotheses
of `lemma_4_6_auxiliar`, `corollary_4_7_via_auxiliar_laplace`, and
`corollary_4_7_via_auxiliar_cauchy`. -/
theorem lemma_4_6_auxiliar_nonvacuous :
    unitalRLOp1D 0 1 zero_lt_one 1 = unitalRLOp1D 0 1 zero_lt_one 1 ∧
      (∀ α : ℝ, 0 < α → ∀ β : ℝ, 0 < β →
        unitalRLOp1D 0 1 zero_lt_one (α + β) =
          (unitalRLOp1D 0 1 zero_lt_one α).comp (unitalRLOp1D 0 1 zero_lt_one β)) ∧
      ∃ α₀ : ℝ, 0 < α₀ ∧
        ContinuousAt (fun γ : ℝ ↦ unitalRLOp1D 0 1 zero_lt_one γ (l1ConstOne 0 1)) α₀ := by
  refine ⟨rfl, fun α hα β hβ ↦ unitalRLOp1D_add zero_lt_one hα.le hβ.le, 1, zero_lt_one, ?_⟩
  have hcont_op : ContinuousAt (unitalRLOp1D 0 1 zero_lt_one) 1 :=
    (continuousOn_unitalRLOp1D 0 1 zero_lt_one).continuousAt (Ioi_mem_nhds zero_lt_one)
  rw [Metric.continuousAt_iff] at hcont_op ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hcont_op ε hε
  refine ⟨δ, hδ_pos, fun {γ} hγ ↦ ?_⟩
  have hlt := hδ hγ
  rw [dist_eq_norm] at hlt ⊢
  calc ‖unitalRLOp1D 0 1 zero_lt_one γ (l1ConstOne 0 1) -
          unitalRLOp1D 0 1 zero_lt_one 1 (l1ConstOne 0 1)‖
      = ‖(unitalRLOp1D 0 1 zero_lt_one γ - unitalRLOp1D 0 1 zero_lt_one 1) (l1ConstOne 0 1)‖ := rfl
    _ ≤ ‖unitalRLOp1D 0 1 zero_lt_one γ - unitalRLOp1D 0 1 zero_lt_one 1‖ * ‖l1ConstOne 0 1‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖unitalRLOp1D 0 1 zero_lt_one γ - unitalRLOp1D 0 1 zero_lt_one 1‖ := by
        rw [norm_l1ConstOne zero_le_one, sub_zero, mul_one]
    _ < ε := hlt

end Papers.arxiv_2604_00714
