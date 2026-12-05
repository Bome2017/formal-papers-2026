module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr N. Vabishchevich, "Splitting schemes
   for problems with memory", arXiv:2606.28883, https://arxiv.org/abs/2606.28883v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2606_28883.Operators

/-!
# Local Extended System and Vector Formulation on Direct-Sum Hilbert Spaces

This module formalizes Section 3 of P. N. Vabishchevich, *Splitting schemes for problems with
memory* (`arXiv:2606.28883`):

1. **Transformation to a local extended system** (Section 3.1, eqs. (3.3)--(3.6)): introducing
   auxiliary states `u_i(t) = ∫_0^t exp(-b_i (t - s)) u(s) ds` turns the homogeneous Volterra
   integro-differential equation `du/dt + A u + ∫_0^t k(t - s) B u(s) ds = 0` with exponential-sum
   kernel `k(t) = ∑_i a_i exp(-b_i t)` into the coupled local system
   `du/dt + A u + ∑_i a_i B u_i = 0`, `du_i/dt + b_i u_i - u = 0`, `u(0) = u₀`, `u_i(0) = 0`.
2. **Continuous a priori stability** (Theorem 1, eq. (3.7)): for `A ≥ 0`,
   `B = B^* > 0`, `a_i > 0`, and `b_i ≥ 0`,
   `‖u(t)‖^2 + ∑_{i=1}^m a_i ‖u_i(t)‖_B^2 ≤ ‖u₀‖^2` for `0 ≤ t ≤ T`.
3. **Vector formulation on `H ⊕ H^m`** (Section 3.2, eqs. (3.8)--(3.13)): on the Hilbert direct sum
   `ExtHilbert H m = WithLp 2 (H × PiLp 2 (fun _ : Fin m ↦ H))`, the block operators
   `extMassOp B a = diag(I, a_1 B, ..., a_m B)` and `extMainOp A B a b` satisfy
   `IsStrictlyPositive (extMassOp B a)` and `IsAccretive (extMainOp A B a b)`, yielding the
   vector energy bound `‖u(t)‖_B^2 ≤ ‖u₀‖_B^2` (eq. (3.13)).

## Main declarations

* `Papers.arxiv_2606_28883.auxMemState`, `Papers.arxiv_2606_28883.hasDerivAt_auxMemState`,
  `Papers.arxiv_2606_28883.nonlocal_iff_extendedSystem`: equivalence between the nonlocal
  Volterra equation (eq. (2.12)) and the local extended ODE system (eqs. (3.4)--(3.6)).
* `Papers.arxiv_2606_28883.extendedSystem_energy_estimate`: Theorem 1 (`\label{t-1}`, eq. (3.7)).
* `Papers.arxiv_2606_28883.ExtHilbert`, `Papers.arxiv_2606_28883.mkVecState`,
  `Papers.arxiv_2606_28883.initVecState`, `Papers.arxiv_2606_28883.mkExtOp`,
  `Papers.arxiv_2606_28883.extDiagOp`, `Papers.arxiv_2606_28883.extMassOp`,
  `Papers.arxiv_2606_28883.extMainOp`: direct-sum Hilbert space and block operator matrices
  (eqs. (3.9)--(3.11)).
* `Papers.arxiv_2606_28883.extMassOp_isStrictlyPositive`,
  `Papers.arxiv_2606_28883.extMainOp_isAccretive`,
  `Papers.arxiv_2606_28883.extMassOp_energyNorm_sq`,
  `Papers.arxiv_2606_28883.vectorSystem_energy_estimate`: operator positivity/accretivity
  (eq. (3.12)) and vector energy stability (eq. (3.13)).

## Source correspondence

* `split-mem.tex` (`arXiv:2606.28883`):
  - Section 3.1, eqs. (3.3)--(3.6): `auxMemState`, `auxMemState_zero`,
    `hasDerivAt_auxMemState`, `IsNonlocalMemorySol`, `IsExtendedLocalSol`,
    `nonlocal_iff_extendedSystem`.
  - Section 3.1, Theorem 1 (`\label{t-1}`, eq. (3.7)): `extendedSystem_energy_estimate`.
  - Section 3.2, eqs. (3.8)--(3.13): `ExtHilbert`, `mkVecState`, `initVecState`, `mkExtOp`,
    `extDiagOp`, `extMassOp`, `extMainOp`, `extMassOp_isStrictlyPositive`,
    `extMainOp_isAccretive`, `extMassOp_energyNorm_sq`, `extMassOp_energyNorm_init_sq`,
    `IsVectorEvolutionSol`, `vectorSystem_energy_estimate`, `vectorSystem_recovers_theorem1`.

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_28883

/-! ### Section 3.1: Transformation from nonlocal Volterra problem to local extended system -/

section LocalTransformation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma intervalIntegral_finset_sum_H {ι : Type*} (s : Finset ι) (f : ι → ℝ → H)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) MeasureTheory.volume a b := by
      rw [← Finset.sum_fn]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum_int]
    rw [ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Auxiliary exponential-memory state `u_i(t) = ∫_0^t exp(-b_i (t - s)) u(s) ds` (eq. (3.3)). -/
@[expose]
def auxMemState {m : ℕ} (b : Fin m → ℝ) (u : ℝ → H) (i : Fin m) (t : ℝ) : H :=
  ∫ s in (0 : ℝ)..t, Real.exp (-b i * (t - s)) • u s

theorem auxMemState_def {m : ℕ} (b : Fin m → ℝ) (u : ℝ → H) (i : Fin m) (t : ℝ) :
    auxMemState b u i t = ∫ s in (0 : ℝ)..t, Real.exp (-b i * (t - s)) • u s :=
  rfl

@[simp]
theorem auxMemState_zero {m : ℕ} (b : Fin m → ℝ) (u : ℝ → H) (i : Fin m) :
    auxMemState b u i 0 = 0 := by
  simp [auxMemState_def]

private theorem auxMemState_factor {m : ℕ} (b : Fin m → ℝ) (u : ℝ → H) (i : Fin m) (t : ℝ) :
    auxMemState b u i t =
      Real.exp (-b i * t) • ∫ s in (0 : ℝ)..t, Real.exp (b i * s) • u s := by
  have h1 : (fun s ↦ Real.exp (-b i * (t - s)) • u s) =
      fun s ↦ Real.exp (-b i * t) • (Real.exp (b i * s) • u s) := by
    ext s
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [auxMemState_def, h1, intervalIntegral.integral_smul]

/-- Differential equation (eq. (3.5)) satisfied by each auxiliary function `u_i`:
`du_i/dt = u(t) - b_i u_i(t)`. -/
theorem hasDerivAt_auxMemState [CompleteSpace H] {m : ℕ} (b : Fin m → ℝ)
    {u : ℝ → H} (hu : Continuous u) (i : Fin m) (t : ℝ) :
    HasDerivAt (auxMemState b u i) (u t - b i • auxMemState b u i t) t := by
  have heq : auxMemState b u i =
      fun r ↦ Real.exp (-b i * r) • ∫ s in (0 : ℝ)..r, Real.exp (b i * s) • u s := by
    ext r
    exact auxMemState_factor b u i r
  rw [heq]
  have hlin : HasDerivAt (fun r ↦ -b i * r) (-b i) t := by
    simpa using (hasDerivAt_id t).const_mul (-b i)
  have hexp : HasDerivAt (fun r ↦ Real.exp (-b i * r)) (Real.exp (-b i * t) * (-b i)) t :=
    (Real.hasDerivAt_exp _).comp t hlin
  have hint_cont : Continuous (fun s ↦ Real.exp (b i * s) • u s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id')).smul hu
  have hint : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, Real.exp (b i * s) • u s)
      (Real.exp (b i * t) • u t) t :=
    intervalIntegral.integral_hasDerivAt_right (hint_cont.intervalIntegrable _ _)
      (hint_cont.stronglyMeasurableAtFilter _ _) hint_cont.continuousAt
  convert hexp.smul hint using 1
  dsimp only
  symm
  have hexp_cancel : Real.exp (-b i * t) * Real.exp (b i * t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc Real.exp (-b i * t) • (Real.exp (b i * t) • u t) +
        (Real.exp (-b i * t) * -b i) • (∫ s in (0 : ℝ)..t, Real.exp (b i * s) • u s)
      = (Real.exp (-b i * t) * Real.exp (b i * t)) • u t -
          b i • (Real.exp (-b i * t) • ∫ s in (0 : ℝ)..t, Real.exp (b i * s) • u s) := by
          rw [smul_smul, smul_smul]
          module
    _ = u t - b i • (Real.exp (-b i * t) • ∫ s in (0 : ℝ)..t, Real.exp (b i * s) • u s) := by
          rw [hexp_cancel, one_smul]

/-- Nonlocal homogeneous Volterra integro-differential Cauchy problem (eqs. (2.2), (2.12), (3.1)):
`du/dt + A u + ∫_0^t k(t - s) B u(s) ds = 0` on `0 ≤ t ≤ T` with `u(0) = u₀`. -/
def IsNonlocalMemorySol {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (u₀ : H) (T : ℝ)
    (u : ℝ → H) : Prop :=
  u 0 = u₀ ∧ Continuous u ∧
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    HasDerivAt u (-A (u t) - ∫ s in (0 : ℝ)..t, expSumKernel a b (t - s) • B (u s)) t

/-- Local extended first-order ODE system (eqs. (3.4)--(3.6)):
`du/dt + A u + ∑_i a_i B u_i = 0`, `du_i/dt + b_i u_i - u = 0`, `u(0) = u₀`, `u_i(0) = 0`. -/
def IsExtendedLocalSol {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (u₀ : H) (T : ℝ)
    (u : ℝ → H) (v : Fin m → ℝ → H) : Prop :=
  u 0 = u₀ ∧
  (∀ i : Fin m, v i 0 = 0) ∧
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    HasDerivAt u (-A (u t) - ∑ i : Fin m, a i • B (v i t)) t ∧
    ∀ i : Fin m, HasDerivAt (v i) (u t - b i • v i t) t

/-- Identity relating the Volterra integral term with exponential-sum kernel (eq. (3.1))
to the linear combination `∑_i a_i B u_i` of auxiliary states (eq. (3.3)). -/
theorem volterraIntegral_eq_sum_auxMemState [CompleteSpace H] {m : ℕ} (B : H →L[ℝ] H)
    (a b : Fin m → ℝ) {u : ℝ → H} (hu : Continuous u) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, expSumKernel a b (t - s) • B (u s)) =
      ∑ i : Fin m, a i • B (auxMemState b u i t) := by
  have hsum_fn : (fun s ↦ expSumKernel a b (t - s) • B (u s)) =
      fun s ↦ ∑ i : Fin m, a i • B (Real.exp (-b i * (t - s)) • u s) := by
    ext s
    simp only [expSumKernel_def, Finset.sum_smul, map_smul, smul_smul]
  rw [hsum_fn, intervalIntegral_finset_sum_H]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomm : (∫ s in (0 : ℝ)..t, a i • B (Real.exp (-b i * (t - s)) • u s)) =
        a i • B (∫ s in (0 : ℝ)..t, Real.exp (-b i * (t - s)) • u s) := by
      rw [intervalIntegral.integral_smul]
      congr 1
      exact B.intervalIntegral_comp_comm
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id'))).smul hu
          |>.intervalIntegrable _ _)
    simpa [auxMemState_def] using hcomm
  · intro i _
    have hint_i : Continuous (fun s ↦ Real.exp (-b i * (t - s)) • u s) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id'))).smul hu
    exact (continuous_const.smul (B.continuous.comp hint_i)).intervalIntegrable _ _

/-- Equivalence between the nonlocal Volterra problem (eq. (2.12)) and the local extended
ODE system (eqs. (3.4)--(3.6)) when `u` is continuous on `ℝ`. -/
theorem nonlocal_iff_extendedSystem [CompleteSpace H] {m : ℕ} (A B : H →L[ℝ] H)
    (a b : Fin m → ℝ) (u₀ : H) (T : ℝ) {u : ℝ → H} (hu : Continuous u) :
    IsNonlocalMemorySol A B a b u₀ T u ↔
      IsExtendedLocalSol A B a b u₀ T u (auxMemState b u) := by
  constructor
  · intro hnon
    refine ⟨hnon.1, fun i ↦ auxMemState_zero b u i, fun t ht ↦ ⟨?_, fun i ↦
      hasDerivAt_auxMemState b hu i t⟩⟩
    have hd := hnon.2.2 t ht
    rwa [volterraIntegral_eq_sum_auxMemState B a b hu t] at hd
  · intro hext
    refine ⟨hext.1, hu, fun t ht ↦ ?_⟩
    have hd := (hext.2.2 t ht).1
    rwa [← volterraIntegral_eq_sum_auxMemState B a b hu t] at hd

/-- **Theorem 1** (`\label{t-1}`, eq. (3.7), Section 3.1): let `A ≥ 0` (`IsAccretive A`),
`B = B^* > 0` (`IsStrictlyPositive B`), `a_i > 0`, and `b_i ≥ 0`. Then any differentiable solution
`(u, u_1, ..., u_m)` of the local extended system (eqs. (3.4)--(3.6)) satisfies
`‖u(t)‖^2 + ∑_{i=1}^m a_i ‖u_i(t)‖_B^2 ≤ ‖u₀‖^2` for all `0 ≤ t ≤ T`. -/
theorem extendedSystem_energy_estimate {m : ℕ} {A B : H →L[ℝ] H}
    (hA : IsAccretive A) (hB : IsStrictlyPositive B) {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) {u₀ : H} {T : ℝ}
    {u : ℝ → H} {v : Fin m → ℝ → H}
    (hsol : IsExtendedLocalSol A B a b u₀ T u v)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖u t‖ ^ 2 + ∑ i : Fin m, a i * B.energyNorm (v i t) ^ 2 ≤ ‖u₀‖ ^ 2 := by
  let E (r : ℝ) : ℝ := ⟪u r, u r⟫ + ∑ i : Fin m, a i * ⟪B (v i r), v i r⟫
  have hE_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt E
        (2 * ⟪-A (u s) - ∑ i : Fin m, a i • B (v i s), u s⟫ +
          ∑ i : Fin m, a i * (2 * ⟪B (u s - b i • v i s), v i s⟫)) s := by
    intro s hs
    have hdu : HasDerivAt (fun r ↦ ⟪u r, u r⟫)
        (2 * ⟪-A (u s) - ∑ i : Fin m, a i • B (v i s), u s⟫) s := by
      have hd := (hsol.2.2 s hs).1.inner ℝ (hsol.2.2 s hs).1
      convert hd using 1
      rw [real_inner_comm]
      ring
    have hdv : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun r ↦ a i * ⟪B (v i r), v i r⟫)
          (a i * (2 * ⟪B (u s - b i • v i s), v i s⟫)) s := by
      intro i _
      have hdvi := (hsol.2.2 s hs).2 i
      have hBvi : HasDerivAt (fun r ↦ B (v i r)) (B (u s - b i • v i s)) s :=
        B.hasFDerivAt.comp_hasDerivAt s hdvi
      have hpair := hBvi.inner ℝ hdvi
      have hsym : ⟪B (v i s), u s - b i • v i s⟫ = ⟪B (u s - b i • v i s), v i s⟫ := by
        have h1 : ⟪B (v i s), u s - b i • v i s⟫ = ⟪v i s, B (u s - b i • v i s)⟫ :=
          hB.isSymmetric _ _
        rw [h1, real_inner_comm]
      have hpair' : HasDerivAt (fun r ↦ ⟪B (v i r), v i r⟫)
          (2 * ⟪B (u s - b i • v i s), v i s⟫) s := by
        convert hpair using 1
        linarith
      exact hpair'.const_mul (a i)
    exact hdu.add (HasDerivAt.fun_sum hdv)
  have hanti : AntitoneOn E (Set.Icc (0 : ℝ) T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hE_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hE_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    rw [(hE_deriv s (interior_subset hs)).deriv]
    have hexpand1 :
        2 * ⟪-A (u s) - ∑ i : Fin m, a i • B (v i s), u s⟫ =
          -2 * ⟪A (u s), u s⟫ - 2 * ∑ i : Fin m, a i * ⟪B (v i s), u s⟫ := by
      rw [sub_eq_add_neg, inner_add_left, inner_neg_left, inner_neg_left, sum_inner]
      simp only [inner_smul_left, RCLike.conj_to_real]
      ring
    have hexpand2 :
        (∑ i : Fin m, a i * (2 * ⟪B (u s - b i • v i s), v i s⟫)) =
          2 * (∑ i : Fin m, a i * ⟪B (v i s), u s⟫) -
            2 * ∑ i : Fin m, a i * b i * ⟪B (v i s), v i s⟫ := by
      have hterm (i : Fin m) :
          a i * (2 * ⟪B (u s - b i • v i s), v i s⟫) =
            2 * (a i * ⟪B (v i s), u s⟫) - 2 * (a i * b i * ⟪B (v i s), v i s⟫) := by
        rw [map_sub, map_smul, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
        have hsym : ⟪B (u s), v i s⟫ = ⟪B (v i s), u s⟫ := by
          have h1 : ⟪B (u s), v i s⟫ = ⟪u s, B (v i s)⟫ := hB.isSymmetric _ _
          rw [h1, real_inner_comm]
        rw [hsym]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexpand1, hexpand2]
    have hA_nonneg : 0 ≤ ⟪A (u s), u s⟫ := isAccretive_def.mp hA (u s)
    have hB_nonneg : 0 ≤ ∑ i : Fin m, a i * b i * ⟪B (v i s), v i s⟫ := by
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have hBi : 0 ≤ ⟪B (v i s), v i s⟫ := hB.isPositive.inner_nonneg_left (v i s)
      exact mul_nonneg (mul_nonneg (le_of_lt (ha i)) (hb i)) hBi
    linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hle : E t ≤ E 0 := hanti h0 ht ht.1
  have hE0 : E 0 = ‖u₀‖ ^ 2 := by
    simp [E, hsol.1, hsol.2.1]
  have hEt : E t = ‖u t‖ ^ 2 + ∑ i : Fin m, a i * B.energyNorm (v i t) ^ 2 := by
    simp only [E, real_inner_self_eq_norm_sq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [B.energyNorm_sq hB.nonneg, ContinuousLinearMap.energyNormSq_def, RCLike.re_to_real]
    have hsym : ⟪B (v i t), v i t⟫ = ⟪v i t, B (v i t)⟫ := hB.isSymmetric _ _
    rw [hsym]
  linarith

end LocalTransformation

/-! ### Section 3.2: Vector formulation on the direct-sum Hilbert space `H ⊕ H^m` -/

section VectorFormulation

/-- Direct-sum Hilbert space `H = H ⊕ H ⊕ ... ⊕ H` (line 361) with inner product
`(u, v) = (u_0, v_0) + ∑_{i=1}^m (u_i, v_i)`. -/
abbrev ExtHilbert (H : Type*) (m : ℕ) : Type _ :=
  WithLp 2 (H × PiLp 2 (fun _ : Fin m ↦ H))

section BasicOps

variable {H : Type*}

/-- Construct an element `{u, u_1, ..., u_m}` of `ExtHilbert H m`. -/
@[expose]
def mkVecState {m : ℕ} (u : H) (w : Fin m → H) : ExtHilbert H m :=
  WithLp.toLp 2 (u, WithLp.toLp 2 w)

theorem mkVecState_fst {m : ℕ} (u : H) (w : Fin m → H) :
    (mkVecState u w).ofLp.1 = u :=
  rfl

theorem mkVecState_snd {m : ℕ} (u : H) (w : Fin m → H) (i : Fin m) :
    (mkVecState u w).ofLp.2.ofLp i = w i :=
  rfl

/-- Extensionality lemma for `ExtHilbert H m`. -/
theorem extHilbert_ext {m : ℕ} {x y : ExtHilbert H m}
    (h1 : x.ofLp.1 = y.ofLp.1) (h2 : ∀ i : Fin m, x.ofLp.2.ofLp i = y.ofLp.2.ofLp i) :
    x = y := by
  apply WithLp.ofLp_injective
  refine Prod.ext h1 ?_
  apply WithLp.ofLp_injective
  exact funext h2

variable [Zero H]

/-- Initial vector state `u^0 = {u₀, 0, ..., 0}` (eq. (3.10)). -/
@[expose]
def initVecState {m : ℕ} (u₀ : H) : ExtHilbert H m :=
  mkVecState u₀ 0

theorem initVecState_fst {m : ℕ} (u₀ : H) :
    (initVecState (m := m) u₀).ofLp.1 = u₀ :=
  rfl

theorem initVecState_snd {m : ℕ} (u₀ : H) (i : Fin m) :
    (initVecState (m := m) u₀).ofLp.2.ofLp i = 0 :=
  rfl

end BasicOps

section HilbertOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit inner-product expansion on `ExtHilbert H m` (eq. on line 364):
`⟪x, y⟫ = ⟪x_0, y_0⟫ + ∑_i ⟪x_i, y_i⟫`. -/
theorem extHilbert_inner {m : ℕ} (x y : ExtHilbert H m) :
    ⟪x, y⟫ = ⟪x.ofLp.1, y.ofLp.1⟫ + ∑ i : Fin m, ⟪x.ofLp.2.ofLp i, y.ofLp.2.ofLp i⟫ := by
  rw [WithLp.prod_inner_apply, PiLp.inner_apply]

/-- Explicit squared-norm expansion on `ExtHilbert H m` (eq. on line 365):
`‖x‖^2 = ‖x_0‖^2 + ∑_i ‖x_i‖^2`. -/
theorem extHilbert_norm_sq {m : ℕ} (x : ExtHilbert H m) :
    ‖x‖ ^ 2 = ‖x.ofLp.1‖ ^ 2 + ∑ i : Fin m, ‖x.ofLp.2.ofLp i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, extHilbert_inner]
  simp only [real_inner_self_eq_norm_sq]

end HilbertOps

section Projections

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First-component continuous linear projection `ExtHilbert H m →L[ℝ] H`. -/
@[expose]
def extFstCLM (m : ℕ) :
    ExtHilbert H m →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ H (PiLp 2 (fun _ : Fin m ↦ H))).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ H (PiLp 2 (fun _ : Fin m ↦ H))).toContinuousLinearMap

/-- `i`-th auxiliary continuous linear projection `ExtHilbert H m →L[ℝ] H`. -/
@[expose]
def extSndCLM (m : ℕ) (i : Fin m) :
    ExtHilbert H m →L[ℝ] H :=
  (ContinuousLinearMap.proj i).comp
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ H)).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ H (PiLp 2 (fun _ : Fin m ↦ H))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ H
          (PiLp 2 (fun _ : Fin m ↦ H))).toContinuousLinearMap))

end Projections

section HilbertOps

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Assemble a continuous linear endomorphism of `ExtHilbert H m` from its first-component
map `f₁ : ExtHilbert H m →L[ℝ] H` and auxiliary-component maps
`f₂ : Fin m → ExtHilbert H m →L[ℝ] H`. -/
@[expose]
def mkExtOp {m : ℕ} (f₁ : ExtHilbert H m →L[ℝ] H) (f₂ : Fin m → ExtHilbert H m →L[ℝ] H) :
    ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H
    (PiLp 2 (fun _ : Fin m ↦ H))).symm.toContinuousLinearMap.comp
    (f₁.prod ((PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin m ↦ H)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi f₂)))

theorem mkExtOp_fst {m : ℕ} (f₁ : ExtHilbert H m →L[ℝ] H)
    (f₂ : Fin m → ExtHilbert H m →L[ℝ] H) (x : ExtHilbert H m) :
    (mkExtOp f₁ f₂ x).ofLp.1 = f₁ x :=
  rfl

theorem mkExtOp_snd {m : ℕ} (f₁ : ExtHilbert H m →L[ℝ] H)
    (f₂ : Fin m → ExtHilbert H m →L[ℝ] H) (x : ExtHilbert H m) (i : Fin m) :
    (mkExtOp f₁ f₂ x).ofLp.2.ofLp i = f₂ i x :=
  rfl

/-- Block-diagonal continuous linear operator `diag(D₀, D_1, ..., D_m)` on `ExtHilbert H m`. -/
@[expose]
def extDiagOp {m : ℕ} (D₀ : H →L[ℝ] H) (D : Fin m → H →L[ℝ] H) :
    ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  mkExtOp (D₀.comp (extFstCLM H m)) (fun i ↦ (D i).comp (extSndCLM H m i))

theorem extDiagOp_fst {m : ℕ} (D₀ : H →L[ℝ] H) (D : Fin m → H →L[ℝ] H) (x : ExtHilbert H m) :
    (extDiagOp D₀ D x).ofLp.1 = D₀ x.ofLp.1 :=
  rfl

theorem extDiagOp_snd {m : ℕ} (D₀ : H →L[ℝ] H) (D : Fin m → H →L[ℝ] H)
    (x : ExtHilbert H m) (i : Fin m) :
    (extDiagOp D₀ D x).ofLp.2.ofLp i = D i (x.ofLp.2.ofLp i) :=
  rfl

/-- Symmetry of `extDiagOp D₀ D` when each diagonal block is symmetric. -/
theorem extDiagOp_isSymmetric {m : ℕ} {D₀ : H →L[ℝ] H} {D : Fin m → H →L[ℝ] H}
    (h₀ : D₀.IsSymmetric) (hD : ∀ i, (D i).IsSymmetric) :
    (extDiagOp D₀ D).IsSymmetric := by
  intro x y
  change ⟪extDiagOp D₀ D x, y⟫ = ⟪x, extDiagOp D₀ D y⟫
  simp only [extHilbert_inner, extDiagOp_fst, extDiagOp_snd]
  have h1 : ⟪D₀ x.ofLp.1, y.ofLp.1⟫ = ⟪x.ofLp.1, D₀ y.ofLp.1⟫ := h₀ _ _
  rw [h1]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ hD i _ _

/-- Accretivity of `extDiagOp D₀ D` when each diagonal block is accretive. -/
theorem extDiagOp_isAccretive {m : ℕ} {D₀ : H →L[ℝ] H} {D : Fin m → H →L[ℝ] H}
    (h₀ : IsAccretive D₀) (hD : ∀ i, IsAccretive (D i)) :
    IsAccretive (extDiagOp D₀ D) := by
  rw [isAccretive_def]
  intro x
  simp only [extHilbert_inner, extDiagOp_fst, extDiagOp_snd]
  exact add_nonneg (isAccretive_def.mp h₀ _)
    (Finset.sum_nonneg fun i _ ↦ isAccretive_def.mp (hD i) _)

/-- Strict positivity of `extDiagOp D₀ D` when each diagonal block is strictly positive. -/
theorem extDiagOp_isStrictlyPositive {m : ℕ} {D₀ : H →L[ℝ] H} {D : Fin m → H →L[ℝ] H}
    (h₀ : IsStrictlyPositive D₀) (hD : ∀ i, IsStrictlyPositive (D i)) :
    IsStrictlyPositive (extDiagOp D₀ D) := by
  rw [isStrictlyPositive_def]
  refine ⟨extDiagOp_isSymmetric h₀.isSymmetric fun i ↦ (hD i).isSymmetric, fun x hx ↦ ?_⟩
  simp only [extHilbert_inner, extDiagOp_fst, extDiagOp_snd]
  by_cases hx1 : x.ofLp.1 = 0
  · have hex : ∃ i : Fin m, x.ofLp.2.ofLp i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (extHilbert_ext hx1 hall)
    rcases hex with ⟨i₀, hi₀⟩
    have h2 : 0 < ∑ i : Fin m, ⟪D i (x.ofLp.2.ofLp i), x.ofLp.2.ofLp i⟫ := by
      refine Finset.sum_pos' (fun i _ ↦
        isAccretive_def.mp (hD i).isAccretive _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      exact (hD i₀).inner_pos hi₀
    simp only [hx1, map_zero, inner_zero_left, zero_add]
    exact h2
  · have h1 : 0 < ⟪D₀ x.ofLp.1, x.ofLp.1⟫ := h₀.inner_pos hx1
    have h2 : 0 ≤ ∑ i : Fin m, ⟪D i (x.ofLp.2.ofLp i), x.ofLp.2.ofLp i⟫ :=
      Finset.sum_nonneg fun i _ ↦ isAccretive_def.mp (hD i).isAccretive _
    linarith

/-- Block mass operator `B_vec = diag(I, a_1 B, ..., a_m B)` (eq. (3.11)). -/
@[expose]
def extMassOp {m : ℕ} (B : H →L[ℝ] H) (a : Fin m → ℝ) :
    ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  extDiagOp (ContinuousLinearMap.id ℝ H) (fun i ↦ a i • B)

theorem extMassOp_fst {m : ℕ} (B : H →L[ℝ] H) (a : Fin m → ℝ) (x : ExtHilbert H m) :
    (extMassOp B a x).ofLp.1 = x.ofLp.1 :=
  rfl

theorem extMassOp_snd {m : ℕ} (B : H →L[ℝ] H) (a : Fin m → ℝ)
    (x : ExtHilbert H m) (i : Fin m) :
    (extMassOp B a x).ofLp.2.ofLp i = a i • B (x.ofLp.2.ofLp i) :=
  rfl

/-- Strict positivity `B_vec = B_vec^* > 0` (eq. (3.12)) for `B = B^* > 0` and `a_i > 0`. -/
theorem extMassOp_isStrictlyPositive {m : ℕ} {B : H →L[ℝ] H} (hB : IsStrictlyPositive B)
    {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) :
    IsStrictlyPositive (extMassOp B a) := by
  rw [isStrictlyPositive_def]
  refine ⟨extDiagOp_isSymmetric LinearMap.IsSymmetric.id fun i ↦ (hB.smul (ha i)).isSymmetric,
    fun x hx ↦ ?_⟩
  simp only [extHilbert_inner, extMassOp_fst, extMassOp_snd, inner_smul_left, RCLike.conj_to_real]
  by_cases hx1 : x.ofLp.1 = 0
  · have hex : ∃ i : Fin m, x.ofLp.2.ofLp i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (extHilbert_ext hx1 hall)
    rcases hex with ⟨i₀, hi₀⟩
    have h2 : 0 < ∑ i : Fin m, a i * ⟪B (x.ofLp.2.ofLp i), x.ofLp.2.ofLp i⟫ := by
      refine Finset.sum_pos' (fun i _ ↦
        mul_nonneg (le_of_lt (ha i)) (isAccretive_def.mp hB.isAccretive _))
        ⟨i₀, Finset.mem_univ i₀, ?_⟩
      exact mul_pos (ha i₀) (hB.inner_pos hi₀)
    simp only [hx1, inner_zero_left, zero_add]
    exact h2
  · have h1 : 0 < ⟪x.ofLp.1, x.ofLp.1⟫ := real_inner_self_pos.mpr hx1
    have h2 : 0 ≤ ∑ i : Fin m, a i * ⟪B (x.ofLp.2.ofLp i), x.ofLp.2.ofLp i⟫ :=
      Finset.sum_nonneg fun i _ ↦
        mul_nonneg (le_of_lt (ha i)) (isAccretive_def.mp hB.isAccretive _)
    linarith

/-- Block main operator `A_vec` of the extended system (eq. (3.11)):
`(u, (u_i)) ↦ (A u + ∑_i a_i B u_i, (-a_i B u + a_i b_i B u_i)_i)`. -/
@[expose]
def extMainOp {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) :
    ExtHilbert H m →L[ℝ] ExtHilbert H m :=
  mkExtOp
    (A.comp (extFstCLM H m) + ∑ i : Fin m, (a i • B).comp (extSndCLM H m i))
    (fun i ↦ -((a i • B).comp (extFstCLM H m)) + ((a i * b i) • B).comp (extSndCLM H m i))

theorem extMainOp_fst {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ) (x : ExtHilbert H m) :
    (extMainOp A B a b x).ofLp.1 = A x.ofLp.1 + ∑ i : Fin m, a i • B (x.ofLp.2.ofLp i) := by
  rw [extMainOp, mkExtOp_fst, add_apply, ContinuousLinearMap.comp_apply, sum_apply]
  rfl

theorem extMainOp_snd {m : ℕ} (A B : H →L[ℝ] H) (a b : Fin m → ℝ)
    (x : ExtHilbert H m) (i : Fin m) :
    (extMainOp A B a b x).ofLp.2.ofLp i =
      -(a i • B x.ofLp.1) + (a i * b i) • B (x.ofLp.2.ofLp i) :=
  rfl

/-- Exact quadratic-form identity for `extMainOp A B a b` when `B.IsSymmetric`:
`⟪A_vec x, x⟫ = ⟪A x_0, x_0⟫ + ∑_i a_i b_i ⟪B x_i, x_i⟫`. -/
theorem extMainOp_inner_self {m : ℕ} (A : H →L[ℝ] H) {B : H →L[ℝ] H} (hBSym : B.IsSymmetric)
    (a b : Fin m → ℝ) (x : ExtHilbert H m) :
    ⟪extMainOp A B a b x, x⟫ =
      ⟪A x.ofLp.1, x.ofLp.1⟫ +
        ∑ i : Fin m, a i * b i * ⟪B (x.ofLp.2.ofLp i), x.ofLp.2.ofLp i⟫ := by
  simp only [extHilbert_inner, extMainOp_fst, extMainOp_snd, inner_add_left, sum_inner,
    inner_neg_left, inner_smul_left, RCLike.conj_to_real]
  have hcancel :
      (∑ i : Fin m, a i * ⟪B (x.ofLp.2.ofLp i), x.ofLp.1⟫) +
        ∑ i : Fin m, (-(a i * ⟪B x.ofLp.1, x.ofLp.2.ofLp i⟫) +
          a i * b i * ⟪B (x.ofLp.2.ofLp i), x.ofLp.2.ofLp i⟫) =
        ∑ i : Fin m, a i * b i * ⟪B (x.ofLp.2.ofLp i), x.ofLp.2.ofLp i⟫ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsym : ⟪B (x.ofLp.2.ofLp i), x.ofLp.1⟫ = ⟪B x.ofLp.1, x.ofLp.2.ofLp i⟫ := by
      have h1 : ⟪B (x.ofLp.2.ofLp i), x.ofLp.1⟫ = ⟪x.ofLp.2.ofLp i, B x.ofLp.1⟫ :=
        hBSym _ _
      rw [h1, real_inner_comm]
    rw [hsym]
    ring
  linarith

/-- Accretivity `A_vec ≥ 0` (eq. (3.12)) for `A ≥ 0`, symmetric `B ≥ 0`, `a_i ≥ 0`, `b_i ≥ 0`. -/
theorem extMainOp_isAccretive {m : ℕ} {A B : H →L[ℝ] H}
    (hA : IsAccretive A) (hBSym : B.IsSymmetric) (hBAcc : IsAccretive B)
    {a b : Fin m → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    IsAccretive (extMainOp A B a b) := by
  rw [isAccretive_def]
  intro x
  rw [extMainOp_inner_self A hBSym a b x]
  refine add_nonneg (isAccretive_def.mp hA _) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (mul_nonneg (ha i) (hb i)) (isAccretive_def.mp hBAcc _)

section Complete

/-- Exact energy-norm identity (lines 386--387) for `B_vec = extMassOp B a`:
`‖u_vec‖_{B_vec}^2 = ‖u‖^2 + ∑_{i=1}^m a_i ‖u_i‖_B^2`. -/
theorem extMassOp_energyNorm_sq {m : ℕ} {B : H →L[ℝ] H} (hB : IsStrictlyPositive B)
    {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) (x : ExtHilbert H m) :
    (extMassOp B a).energyNorm x ^ 2 =
      ‖x.ofLp.1‖ ^ 2 + ∑ i : Fin m, a i * B.energyNorm (x.ofLp.2.ofLp i) ^ 2 := by
  have hBvec := extMassOp_isStrictlyPositive hB ha
  rw [(extMassOp B a).energyNorm_sq hBvec.nonneg, ContinuousLinearMap.energyNormSq_def,
    RCLike.re_to_real]
  have hsym : ⟪(extMassOp B a) x, x⟫ = ⟪x, (extMassOp B a) x⟫ := hBvec.isSymmetric x x
  rw [← hsym, extHilbert_inner]
  simp only [extMassOp_fst, extMassOp_snd, real_inner_self_eq_norm_sq, inner_smul_left,
    RCLike.conj_to_real]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [B.energyNorm_sq hB.nonneg, ContinuousLinearMap.energyNormSq_def, RCLike.re_to_real]
  have hBsym : ⟪B (x.ofLp.2.ofLp i), x.ofLp.2.ofLp i⟫ =
      ⟪x.ofLp.2.ofLp i, B (x.ofLp.2.ofLp i)⟫ := hB.isSymmetric _ _
  rw [hBsym]

/-- Energy norm of the initial state `u^0 = {u₀, 0, ..., 0}` (line 387):
`‖u^0‖_{B_vec}^2 = ‖u₀‖^2`. -/
theorem extMassOp_energyNorm_init_sq {m : ℕ} {B : H →L[ℝ] H} (hB : IsStrictlyPositive B)
    {a : Fin m → ℝ} (ha : ∀ i, 0 < a i) (u₀ : H) :
    (extMassOp B a).energyNorm (initVecState u₀) ^ 2 = ‖u₀‖ ^ 2 := by
  rw [extMassOp_energyNorm_sq hB ha]
  simp only [initVecState_fst, initVecState_snd, ContinuousLinearMap.energyNorm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero, add_zero]

/-- General continuous vector Cauchy problem (eqs. (3.9)--(3.10)):
`B_vec d(u_vec)/dt + A_vec u_vec = 0` on `0 ≤ t ≤ T` with `u_vec(0) = u_vec^0`. -/
def IsVectorEvolutionSol {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Bvec Avec : E →L[ℝ] E) (u₀ : E) (T : ℝ) (u : ℝ → E) : Prop :=
  u 0 = u₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∃ du : E, HasDerivAt u du t ∧ Bvec du + Avec (u t) = 0

/-- General continuous vector energy stability estimate (eq. (3.13)):
for `B_vec = B_vec^* > 0` and `A_vec ≥ 0`, `‖u_vec(t)‖_{B_vec}^2 ≤ ‖u_vec^0‖_{B_vec}^2`. -/
theorem vectorSystem_energy_estimate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Bvec Avec : E →L[ℝ] E}
    (hB : IsStrictlyPositive Bvec) (hA : IsAccretive Avec) {u₀ : E} {T : ℝ}
    {u : ℝ → E} (hu : IsVectorEvolutionSol Bvec Avec u₀ T u)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Bvec.energyNorm (u t) ^ 2 ≤ Bvec.energyNorm u₀ ^ 2 := by
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∃ d : ℝ, HasDerivAt (fun r ↦ ⟪Bvec (u r), u r⟫) d s ∧ d ≤ 0 := by
    intro s hs
    rcases hu.2 s hs with ⟨du, hdu, heq⟩
    have hBdu : HasDerivAt (fun r ↦ Bvec (u r)) (Bvec du) s :=
      Bvec.hasFDerivAt.comp_hasDerivAt s hdu
    have hpair := hBdu.inner ℝ hdu
    have hsym : ⟪Bvec (u s), du⟫ = ⟪Bvec du, u s⟫ := by
      have h1 : ⟪Bvec (u s), du⟫ = ⟪u s, Bvec du⟫ := hB.isSymmetric _ _
      rw [h1, real_inner_comm]
    refine ⟨2 * ⟪Bvec du, u s⟫, ?_, ?_⟩
    · convert hpair using 1
      linarith
    · have hinner0 : ⟪Bvec du, u s⟫ + ⟪Avec (u s), u s⟫ = 0 := by
        have h := congrArg (fun z : E ↦ ⟪z, u s⟫) heq
        simpa [inner_add_left] using h
      linarith [isAccretive_def.mp hA (u s)]
  have hanti : AntitoneOn (fun r ↦ ⟪Bvec (u r), u r⟫) (Set.Icc (0 : ℝ) T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs ↦ by
        rcases hderiv s hs with ⟨d, hd, _⟩
        exact hd.continuousAt.continuousWithinAt)
      (fun s hs ↦ by
        rcases hderiv s (interior_subset hs) with ⟨d, hd, _⟩
        exact hd.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rcases hderiv s (interior_subset hs) with ⟨d, hd, hd0⟩
        rwa [hd.deriv])
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hle : ⟪Bvec (u t), u t⟫ ≤ ⟪Bvec (u 0), u 0⟫ := hanti h0 ht ht.1
  rw [hu.1] at hle
  have hnorm_eq (z : E) : Bvec.energyNorm z ^ 2 = ⟪Bvec z, z⟫ := by
    rw [Bvec.energyNorm_sq hB.nonneg, ContinuousLinearMap.energyNormSq_def, RCLike.re_to_real]
    have hsym : ⟪Bvec z, z⟫ = ⟪z, Bvec z⟫ := hB.isSymmetric z z
    rw [hsym]
  rw [hnorm_eq, hnorm_eq]
  exact hle

/-- Component-wise equivalence between the vector Cauchy problem (eqs. (3.9)--(3.11))
`B_vec d(u_vec)/dt + A_vec u_vec = 0` and the local extended system (eqs. (3.4)--(3.6))
when `B = B^* > 0` and `a_i > 0`. -/
theorem vectorEvolution_iff_extendedLocal {m : ℕ} {A B : H →L[ℝ] H}
    (hB : IsStrictlyPositive B) {a b : Fin m → ℝ} (ha : ∀ i, 0 < a i)
    (u₀ : H) (T : ℝ) (u : ℝ → H) (v : Fin m → ℝ → H) :
    IsVectorEvolutionSol (extMassOp B a) (extMainOp A B a b)
      (initVecState u₀) T (fun t ↦ mkVecState (u t) (fun i ↦ v i t)) ↔
      IsExtendedLocalSol A B a b u₀ T u v := by
  constructor
  · intro hvec
    refine ⟨?_, fun i ↦ ?_, fun t ht ↦ ?_⟩
    · exact congrArg (fun x : ExtHilbert H m ↦ x.ofLp.1) hvec.1
    · exact congrArg (fun x : ExtHilbert H m ↦ x.ofLp.2.ofLp i) hvec.1
    · rcases hvec.2 t ht with ⟨du, hdu, heq⟩
      have hfst : HasDerivAt u du.ofLp.1 t :=
        (extFstCLM H m).hasFDerivAt.comp_hasDerivAt t hdu
      have hsnd (i : Fin m) : HasDerivAt (v i) (du.ofLp.2.ofLp i) t :=
        (extSndCLM H m i).hasFDerivAt.comp_hasDerivAt t hdu
      have heq1 : ((extMassOp B a) du +
          (extMainOp A B a b) (mkVecState (u t) (fun i ↦ v i t))).ofLp.1 = 0 :=
        congrArg (fun x : ExtHilbert H m ↦ x.ofLp.1) heq
      simp only [WithLp.ofLp_add, Prod.fst_add, extMassOp_fst, extMainOp_fst,
        mkVecState_fst, mkVecState_snd] at heq1
      have hdu1 : du.ofLp.1 = -A (u t) - ∑ i : Fin m, a i • B (v i t) := by
        have hsum0 : du.ofLp.1 + (A (u t) + ∑ i : Fin m, a i • B (v i t)) = 0 := heq1
        calc du.ofLp.1 = (du.ofLp.1 + (A (u t) + ∑ i : Fin m, a i • B (v i t))) -
              (A (u t) + ∑ i : Fin m, a i • B (v i t)) := by abel
          _ = -A (u t) - ∑ i : Fin m, a i • B (v i t) := by rw [hsum0]; abel
      refine ⟨by rwa [hdu1] at hfst, fun i ↦ ?_⟩
      have heq2 : ((extMassOp B a) du +
          (extMainOp A B a b) (mkVecState (u t) (fun i ↦ v i t))).ofLp.2.ofLp i = 0 :=
        congrArg (fun x : ExtHilbert H m ↦ x.ofLp.2.ofLp i) heq
      simp only [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_add, Pi.add_apply,
        extMassOp_snd, extMainOp_snd, mkVecState_fst, mkVecState_snd] at heq2
      have hB_eq : B (du.ofLp.2.ofLp i) = B (u t - b i • v i t) := by
        have hscale : a i • (B (du.ofLp.2.ofLp i) - B (u t - b i • v i t)) = 0 := by
          rw [map_sub, map_smul, smul_sub, smul_sub, smul_smul]
          calc a i • B (du.ofLp.2.ofLp i) - (a i • B (u t) - (a i * b i) • B (v i t))
              = a i • B (du.ofLp.2.ofLp i) +
                  (-(a i • B (u t)) + (a i * b i) • B (v i t)) := by module
            _ = 0 := heq2
        rcases smul_eq_zero.mp hscale with ha0 | hdiff0
        · exact absurd ha0 (ne_of_gt (ha i))
        · exact sub_eq_zero.mp hdiff0
      have hdui : du.ofLp.2.ofLp i = u t - b i • v i t := hB.injective hB_eq
      rw [← hdui]
      exact hsnd i
  · intro hext
    refine ⟨?_, fun t ht ↦ ?_⟩
    · apply extHilbert_ext
      · exact hext.1
      · intro i
        exact hext.2.1 i
    · set du := mkVecState
        (-A (u t) - ∑ i : Fin m, a i • B (v i t))
        (fun i ↦ u t - b i • v i t)
      have hdu : HasDerivAt (fun r ↦ mkVecState (u r) (fun i ↦ v i r)) du t := by
        have h1 := (hext.2.2 t ht).1
        have h2 : HasDerivAt (fun r ↦ WithLp.toLp 2 (fun i ↦ v i r))
            (WithLp.toLp 2 (fun i ↦ u t - b i • v i t)) t := by
          have hpi : HasDerivAt (fun r ↦ fun i : Fin m ↦ v i r)
              (fun i : Fin m ↦ u t - b i • v i t) t :=
            hasDerivAt_pi.2 fun i ↦ (hext.2.2 t ht).2 i
          exact (PiLp.continuousLinearEquiv 2 ℝ
            (fun _ : Fin m ↦ H)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ H
          (PiLp 2 (fun _ : Fin m ↦ H))).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
          t (h1.prodMk h2)
      refine ⟨du, hdu, ?_⟩
      apply extHilbert_ext
      · simp only [WithLp.ofLp_add, Prod.fst_add, extMassOp_fst, extMainOp_fst,
          mkVecState_fst, mkVecState_snd, du, WithLp.ofLp_zero, Prod.fst_zero]
        abel
      · intro i
        simp only [WithLp.ofLp_add, Prod.snd_add, WithLp.ofLp_add, Pi.add_apply,
          extMassOp_snd, extMainOp_snd, mkVecState_fst, mkVecState_snd, du,
          WithLp.ofLp_zero, Prod.snd_zero, Pi.zero_apply, map_sub, map_smul, smul_sub, smul_smul]
        abel

/-- Direct derivation of Theorem 1 (`\label{t-1}`, eq. (3.7)) from the vector energy estimate
(eq. (3.13)) and the identity `‖u_vec‖_{B_vec}^2 = ‖u‖^2 + ∑_i a_i ‖u_i‖_B^2` (line 390). -/
theorem vectorSystem_recovers_theorem1 {m : ℕ} {A B : H →L[ℝ] H}
    (hA : IsAccretive A) (hB : IsStrictlyPositive B) {a b : Fin m → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 ≤ b i) {u₀ : H} {T : ℝ}
    {u : ℝ → H} {v : Fin m → ℝ → H}
    (hsol : IsExtendedLocalSol A B a b u₀ T u v)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ‖u t‖ ^ 2 + ∑ i : Fin m, a i * B.energyNorm (v i t) ^ 2 ≤ ‖u₀‖ ^ 2 := by
  have hvec := (vectorEvolution_iff_extendedLocal hB ha u₀ T u v).mpr hsol
  have hest := vectorSystem_energy_estimate
    (extMassOp_isStrictlyPositive hB ha)
    (extMainOp_isAccretive hA hB.isSymmetric hB.isAccretive (fun i ↦ le_of_lt (ha i)) hb)
    hvec ht
  rw [extMassOp_energyNorm_sq hB ha, extMassOp_energyNorm_init_sq hB ha] at hest
  exact hest

end Complete

end HilbertOps

end VectorFormulation

end Papers.arxiv_2606_28883
