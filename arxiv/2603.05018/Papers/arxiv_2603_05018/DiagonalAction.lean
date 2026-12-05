module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shane Farnsworth, Felix Finster, Claudio F.
   Paganini, Tejinder P. Singh, "Causal Fermion Systems, Non-Commutative Geometry and
   Generalized Trace Dynamics", arXiv:2603.05018, https://arxiv.org/abs/2603.05018, DOI:
   https://doi.org/10.22323/1.509.0253. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Topology.LocallyCompactGroupLie.HilbertSchmidt
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2603_05018.CausalFermionDefs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Diagonal Causal Action and Trace-Dynamics Reduction (Lemma 3.1)

Formalizes the finite-rank trace-class bridge, the diagonal causal action `S^diag(ρ)`, and
Lemma 3.1 of Farnsworth–Finster–Paganini–Singh (`arXiv:2603.05018`, `tracedynamics.tex`),
expressing the diagonal causal Lagrangian `L(x, x)` in terms of operator traces and proving the
trace-dynamics reduction `L(x, x) = Tr(Y(x)^2)` for regular spacetime point operators, together
with a rank-one counterexample showing that the regularity hypothesis is sharp.

All declarations are verified under standard Lean axioms.

## Source correspondence

* `tracedynamics.tex:1070-1072`: `diagonalCausalAction`,
  `diagonalCausalAction_nonneg`
* `tracedynamics.tex:1074-1102`:
  `causalLagrangian_self_eq_trace`, `diagTraceMatrix`, `operatorTrace_diagTraceMatrix_sq_eq`,
  `causalLagrangian_self_eq_diagTraceMatrix_sq`, `regularity_necessary_for_Ldiag2_witness`
* `tracedynamics.tex:1104-1105`: `diagonalCausalAction_eq_integral_trace`

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder InnerProductSpace
open Complex Filter InnerProductSpace MeasureTheory

namespace Papers.arxiv_2603_05018

section FiniteRankTraceBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every rank-one operator `rankOne ℂ x y` is Hilbert–Schmidt. -/
theorem isHilbertSchmidt_rankOne (x y : H) :
    (InnerProductSpace.rankOne ℂ x y).IsHilbertSchmidt := by
  rw [InnerProductSpace.rankOne_def']
  exact (ContinuousLinearMap.isHilbertSchmidt_of_finiteDimensional
    (ContinuousLinearMap.toSpanSingleton ℂ x)).comp_right (innerSL ℂ y)

/-- A bounded operator `T : H →L[ℂ] H` decomposes as a finite sum of rank-one operators along any
finite orthonormal basis `b` of its image `spinSpace T`. -/
theorem hasFiniteRange_eq_sum_rankOne {ι : Type*} [Fintype ι] (T : H →L[ℂ] H)
    (b : OrthonormalBasis ι ℂ (spinSpace T)) :
    T = ∑ i : ι,
      InnerProductSpace.rankOne ℂ (b i : H) (ContinuousLinearMap.adjoint T (b i : H)) := by
  ext v
  rw [sum_apply]
  have hrepr := b.sum_repr' ⟨T v, apply_mem_spinSpace T v⟩
  have hval := congrArg Subtype.val hrepr.symm
  rw [Submodule.coe_sum] at hval
  refine hval.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  change (⟪b i, (⟨T v, apply_mem_spinSpace T v⟩ : spinSpace T)⟫_ℂ • (b i : H)) =
    InnerProductSpace.rankOne ℂ (b i : H) (ContinuousLinearMap.adjoint T (b i : H)) v
  rw [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- Every finite-range bounded operator belongs to the trace-class ideal. -/
theorem hasFiniteRange_mem_traceClass {T : H →L[ℂ] H}
    (hr : (T : H →ₗ[ℂ] H).HasFiniteRange) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  have _ : FiniteDimensional ℂ (spinSpace T) := finiteDimensional_spinSpace hr
  let b := stdOrthonormalBasis ℂ (spinSpace T)
  rw [hasFiniteRange_eq_sum_rankOne T b]
  exact Submodule.sum_mem _ fun i _ ↦ ContinuousLinearMap.rankOne_mem_traceClass _ _

/-- Every finite-range bounded operator is Hilbert–Schmidt. -/
theorem hasFiniteRange_isHilbertSchmidt {T : H →L[ℂ] H}
    (hr : (T : H →ₗ[ℂ] H).HasFiniteRange) : T.IsHilbertSchmidt := by
  have _ : FiniteDimensional ℂ (spinSpace T) := finiteDimensional_spinSpace hr
  let b := stdOrthonormalBasis ℂ (spinSpace T)
  rw [hasFiniteRange_eq_sum_rankOne T b]
  exact ContinuousLinearMap.IsHilbertSchmidt.finset_sum fun i _ ↦ isHilbertSchmidt_rankOne _ _

/-- Every finite-range bounded operator has summable diagonal trace in every Hilbert basis. -/
theorem hasSummableDiagonalTrace_of_hasFiniteRange {ι : Type*} {T : H →L[ℂ] H}
    (hr : (T : H →ₗ[ℂ] H).HasFiniteRange) (b : HilbertBasis ι ℂ H) :
    T.HasSummableDiagonalTrace b :=
  ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
    (hasFiniteRange_mem_traceClass hr) b

/-- The canonical Hilbert-space operator trace `x.operatorTrace` coincides with the finite-dim
trace `spinTrace x` for every finite-range operator `x : H →L[ℂ] H`. -/
theorem operatorTrace_eq_spinTrace {x : H →L[ℂ] H}
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) : x.operatorTrace = spinTrace x := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  let b := stdOrthonormalBasis ℂ (spinSpace x)
  have hsum : x = ∑ i,
      InnerProductSpace.rankOne ℂ (b i : H) (ContinuousLinearMap.adjoint x (b i : H)) :=
    hasFiniteRange_eq_sum_rankOne x b
  have htr : x.operatorTrace = ∑ i, ⟪(b i : H), x (b i : H)⟫_ℂ := by
    conv_lhs => rw [hsum]
    rw [ContinuousLinearMap.operatorTrace_finset_sum fun i _ ↦
      ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (ContinuousLinearMap.rankOne_mem_traceClass _ _) _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.operatorTrace_rankOne, ContinuousLinearMap.adjoint_inner_left]
  rw [htr, spinTrace_of_hasFiniteRange x hr, LinearMap.trace_eq_matrix_trace ℂ b.toBasis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply]
  change ⟪(b i : H), x (b i : H)⟫_ℂ = ⟪(b i : H), (spinRestriction x (b i) : H)⟫_ℂ
  rw [spinRestriction_apply]

/-- Spectral rank-one decomposition of a finite-range self-adjoint operator `x` along the
orthonormal eigenbasis of `spinRestriction x`. -/
private theorem selfAdjoint_hasFiniteRange_eq_sum_eigenbasis {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange)
    (_inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr) :
    let hxR := isSymmetric_spinRestriction hx
    let b := hxR.eigenvectorBasis rfl
    let ev := hxR.eigenvalues rfl
    x = ∑ i : Fin (Module.finrank ℂ (spinSpace x)),
      (ev i : ℂ) • InnerProductSpace.rankOne ℂ (b i : H) (b i : H) := by
  set hxR := isSymmetric_spinRestriction hx
  set b := hxR.eigenvectorBasis rfl
  set ev := hxR.eigenvalues rfl
  have hsum := hasFiniteRange_eq_sum_rankOne x b
  ext v
  have hv := DFunLike.congr_fun hsum v
  rw [hv, sum_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hadj : ContinuousLinearMap.adjoint x (b i : H) = (ev i : ℂ) • (b i : H) := by
    rw [hx.adjoint_eq]
    have hbi := congrArg Subtype.val (hxR.apply_eigenvectorBasis rfl i)
    rw [spinRestriction_apply] at hbi
    simpa [RCLike.real_smul_eq_coe_mul] using hbi
  rw [hadj, smul_apply, InnerProductSpace.rankOne_apply, InnerProductSpace.rankOne_apply,
    inner_smul_left, Complex.conj_ofReal, smul_smul]

/-- Spectral rank-one decomposition of positive powers `x ^ k` (`1 ≤ k`) for finite-range
self-adjoint `x`. -/
private theorem pow_selfAdjoint_hasFiniteRange_eq_sum_eigenbasis {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) {k : ℕ} (hk : 1 ≤ k)
    (_inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr) :
    let hxR := isSymmetric_spinRestriction hx
    let b := hxR.eigenvectorBasis rfl
    let ev := hxR.eigenvalues rfl
    x ^ k = ∑ i : Fin (Module.finrank ℂ (spinSpace x)),
      ((ev i : ℂ) ^ k) • InnerProductSpace.rankOne ℂ (b i : H) (b i : H) := by
  set hxR := isSymmetric_spinRestriction hx
  set b := hxR.eigenvectorBasis rfl
  set ev := hxR.eigenvalues rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  induction m with
  | zero =>
    simpa only [Nat.zero_add, pow_one] using selfAdjoint_hasFiniteRange_eq_sum_eigenbasis hx hr
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    dsimp only
    have h1 := selfAdjoint_hasFiniteRange_eq_sum_eigenbasis hx hr _inst
    dsimp only at h1
    have hih := ih hm1
    dsimp only at hih
    rw [pow_succ]
    rw [congrArg₂ (· * ·) hih h1]
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ContinuousLinearMap.mul_def, InnerProductSpace.rankOne_comp_rankOne, smul_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · have hii : ⟪(b i : H), (b i : H)⟫_ℂ = 1 := by
        change ⟪b i, b i⟫_ℂ = 1
        exact (orthonormal_iff_ite.mp b.orthonormal i i).trans
          (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
      rw [hii, mul_one, ← pow_succ]
    · intro j _ hji
      have hij : ⟪(b i : H), (b j : H)⟫_ℂ = 0 := by
        change ⟪b i, b j⟫_ℂ = 0
        exact (orthonormal_iff_ite.mp b.orthonormal i j).trans
          (ite_eq_right_iff.mpr fun h ↦ (hji h.symm).elim)
      rw [hij, mul_zero, mul_zero, zero_smul]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim

omit [CompleteSpace H] in
/-- Any positive power `x ^ k` (`1 ≤ k`) of a finite-range operator has finite range. -/
theorem hasFiniteRange_pow {x : H →L[ℂ] H} (hr : (x : H →ₗ[ℂ] H).HasFiniteRange)
    {k : ℕ} (hk : 1 ≤ k) : ((x ^ k : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [pow_succ']
  change ((x : H →ₗ[ℂ] H).comp ((x ^ m : H →L[ℂ] H) : H →ₗ[ℂ] H)).HasFiniteRange
  rw [LinearMap.hasFiniteRange_iff_range] at hr ⊢
  have _ : FiniteDimensional ℂ (LinearMap.range (x : H →ₗ[ℂ] H)) :=
    (Submodule.fg_iff_finiteDimensional _).mp hr
  exact (Submodule.fg_iff_finiteDimensional _).mpr <|
    Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

/-- For finite-range self-adjoint `x` and `1 ≤ k`, `(x ^ k).operatorTrace` equals the sum of the
`k`-th powers of the eigenvalues of `spinRestriction x`. -/
theorem operatorTrace_pow_eq_sum_eigenvalues {x : H →L[ℂ] H} (hx : IsSelfAdjoint x)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) {k : ℕ} (hk : 1 ≤ k) :
    have _inst : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
    (x ^ k).operatorTrace =
      ∑ i : Fin (Module.finrank ℂ (spinSpace x)),
        ((isSymmetric_spinRestriction hx).eigenvalues rfl i : ℂ) ^ k := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  set hxR := isSymmetric_spinRestriction hx
  set b := hxR.eigenvectorBasis rfl
  set ev := hxR.eigenvalues rfl
  rw [pow_selfAdjoint_hasFiniteRange_eq_sum_eigenbasis hx hr hk]
  rw [ContinuousLinearMap.operatorTrace_finset_sum fun i _ ↦
    ContinuousLinearMap.HasSummableDiagonalTrace.smul
      (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (ContinuousLinearMap.rankOne_mem_traceClass _ _) _) _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne]
  have hii : ⟪(b i : H), (b i : H)⟫_ℂ = 1 := by
    change ⟪b i, b i⟫_ℂ = 1
    exact (orthonormal_iff_ite.mp b.orthonormal i i).trans
      (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
  rw [hii, mul_one]

/-- For finite-range self-adjoint `x` and `1 ≤ k`, `(x ^ k).operatorTrace` is real. -/
theorem operatorTrace_pow_im_eq_zero {x : H →L[ℂ] H} (hx : IsSelfAdjoint x)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) {k : ℕ} (hk : 1 ≤ k) :
    (x ^ k).operatorTrace.im = 0 := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  rw [operatorTrace_pow_eq_sum_eigenvalues hx hr hk]
  simp [← Complex.ofReal_pow, ← Complex.ofReal_sum]

/-- The canonical operator trace of the spin projection `spinProj x hr` equals
`finrank ℂ (spinSpace x)`. -/
theorem operatorTrace_spinProj (x : H →L[ℂ] H) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    (spinProj x hr).operatorTrace = (Module.finrank ℂ (spinSpace x) : ℂ) := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  let b := stdOrthonormalBasis ℂ (spinSpace x)
  rw [spinProj_def, b.starProjection_eq_sum_rankOne]
  rw [ContinuousLinearMap.operatorTrace_finset_sum fun i _ ↦
    ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
      (ContinuousLinearMap.rankOne_mem_traceClass _ _) _]
  have hsum : (∑ i : Fin (Module.finrank ℂ (spinSpace x)),
      (InnerProductSpace.rankOne ℂ (b i : H) (b i : H)).operatorTrace) =
      ∑ _i : Fin (Module.finrank ℂ (spinSpace x)), (1 : ℂ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousLinearMap.operatorTrace_rankOne]
    change ⟪b i, b i⟫_ℂ = 1
    exact (orthonormal_iff_ite.mp b.orthonormal i i).trans
      (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
  rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

/-- `spinProj x hr` belongs to the trace-class ideal. -/
theorem spinProj_mem_traceClass (x : H →L[ℂ] H) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    spinProj x hr ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  let b := stdOrthonormalBasis ℂ (spinSpace x)
  rw [spinProj_def, b.starProjection_eq_sum_rankOne]
  exact Submodule.sum_mem _ fun i _ ↦ ContinuousLinearMap.rankOne_mem_traceClass _ _

/-- Cyclicity of `operatorTrace` when the left factor has finite range. -/
theorem operatorTrace_mul_comm_of_hasFiniteRange {x : H →L[ℂ] H}
    (hx : (x : H →ₗ[ℂ] H).HasFiniteRange) (y : H →L[ℂ] H) :
    (x * y).operatorTrace = (y * x).operatorTrace := by
  change (x ∘L y).operatorTrace = (y ∘L x).operatorTrace
  exact (ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
    (hasFiniteRange_mem_traceClass hx) y).symm

end FiniteRankTraceBridge

section DiagonalActionAndLemma31

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The **diagonal causal action** `S^diag(ρ) = ∫_F L(x, x) dρ(x)` obtained by evaluating the
causal Lagrangian along the diagonal `x = y` (`tracedynamics.tex:1070-1072`). -/
noncomputable def diagonalCausalAction [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {n : ℕ} (cfs : CausalFermionSystem H n) : ℝ :=
  let _inst := cfs.measSpace
  ∫ x : causalFermionSpace H n, causalLagrangian n x.1 x.1 ∂cfs.measure

/-- Definitional formula for `diagonalCausalAction`. -/
theorem diagonalCausalAction_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {n : ℕ} (cfs : CausalFermionSystem H n) :
    diagonalCausalAction cfs =
      let _inst := cfs.measSpace
      ∫ x : causalFermionSpace H n, causalLagrangian n x.1 x.1 ∂cfs.measure := by rfl

/-- The diagonal causal action is always nonnegative (`tracedynamics.tex:1071`). -/
theorem diagonalCausalAction_nonneg [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {n : ℕ} (cfs : CausalFermionSystem H n) : 0 ≤ diagonalCausalAction cfs := by
  rw [diagonalCausalAction_def cfs]
  let _inst := cfs.measSpace
  exact integral_nonneg fun x ↦ causalLagrangian_nonneg n x.1 x.1

private theorem sum_map_product_left_diag {α γ : Type*} [AddCommMonoid γ]
    (s t : Multiset α) (f : α → α → γ) :
    ((s ×ˢ t).map fun p ↦ f p.1 p.2).sum =
      (s.map fun a ↦ (t.map fun b ↦ f a b).sum).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.sum_add, ih,
      Multiset.map_cons, Multiset.sum_cons, Multiset.map_map]
    rfl

private theorem multiset_map_add_sum (M : Multiset ℂ) (f g : ℂ → ℝ) :
    (M.map fun z ↦ f z + g z).sum = (M.map f).sum + (M.map g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    ring

private theorem multiset_map_sub_sum (M : Multiset ℂ) (f g : ℂ → ℝ) :
    (M.map fun z ↦ f z - g z).sum = (M.map f).sum - (M.map g).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    ring

private theorem multiset_map_mul_const_sum (M : Multiset ℂ) (c : ℝ) (f : ℂ → ℝ) :
    (M.map fun z ↦ c * f z).sum = c * (M.map f).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    ring

private theorem multiset_map_const_sum (M : Multiset ℂ) (c : ℝ) :
    (M.map fun _ ↦ c).sum = (M.card : ℝ) * c := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]
    ring

private theorem sum_product_sq_sub_norm (M : Multiset ℂ) :
    ((M.product M).map fun p ↦ (‖p.1‖ - ‖p.2‖) ^ 2).sum =
      2 * (M.card : ℝ) * (M.map fun z ↦ ‖z‖ ^ 2).sum - 2 * (M.map norm).sum ^ 2 := by
  change ((M ×ˢ M).map fun p ↦ (‖p.1‖ - ‖p.2‖) ^ 2).sum = _
  rw [sum_map_product_left_diag M M (fun a b ↦ (‖a‖ - ‖b‖) ^ 2)]
  have hinner : ∀ a : ℂ, (M.map fun b ↦ (‖a‖ - ‖b‖) ^ 2).sum =
      (M.card : ℝ) * ‖a‖ ^ 2 - 2 * ‖a‖ * (M.map norm).sum +
        (M.map fun b ↦ ‖b‖ ^ 2).sum := by
    intro a
    have hfun : (fun b : ℂ ↦ (‖a‖ - ‖b‖) ^ 2) =
        fun b : ℂ ↦ (‖a‖ ^ 2 - 2 * ‖a‖ * ‖b‖) + ‖b‖ ^ 2 := by
      ext b; ring
    rw [hfun, multiset_map_add_sum, multiset_map_sub_sum, multiset_map_const_sum,
      multiset_map_mul_const_sum]
  have houter : (M.map fun a ↦ (M.map fun b ↦ (‖a‖ - ‖b‖) ^ 2).sum) =
      M.map fun a ↦ ((M.card : ℝ) * ‖a‖ ^ 2 - 2 * ‖a‖ * (M.map norm).sum) +
        (M.map fun b ↦ ‖b‖ ^ 2).sum :=
    Multiset.map_congr rfl fun a _ ↦ hinner a
  rw [houter, multiset_map_add_sum, multiset_map_sub_sum, multiset_map_mul_const_sum,
    multiset_map_const_sum]
  have hmul : (M.map fun a ↦ 2 * ‖a‖ * (M.map norm).sum).sum =
      2 * (M.map norm).sum * (M.map norm).sum := by
    have hfun : (fun a : ℂ ↦ 2 * ‖a‖ * (M.map norm).sum) =
        fun a : ℂ ↦ (2 * (M.map norm).sum) * ‖a‖ := by
      ext a; ring
    rw [hfun, multiset_map_mul_const_sum]
  rw [hmul]
  ring

/-- **Lemma 3.1, first identity** (`tracedynamics.tex:1074-1078`): for any spin
dimension `0 < n` and every `x ∈ causalFermionSpace H n`,
`L(x, x) = Tr(x^4) - (1 / (2n)) * Tr(x^2)^2`. -/
theorem causalLagrangian_self_eq_trace [CompleteSpace H] {n : ℕ} (hn : 0 < n)
    {x : H →L[ℂ] H} (hx : x ∈ causalFermionSpace H n) :
    causalLagrangian n x x =
      (x ^ 4).operatorTrace.re - (1 / (2 * (n : ℝ))) * ((x ^ 2).operatorTrace.re) ^ 2 := by
  have hmem := mem_causalFermionSpace_iff.mp hx
  have hx_sa : IsSelfAdjoint x := hmem.1
  have hr : (x : H →ₗ[ℂ] H).HasFiniteRange := hmem.2.1
  have _ : FiniteDimensional ℂ (spinSpace x) := finiteDimensional_spinSpace hr
  set ev := (isSymmetric_spinRestriction hx_sa).eigenvalues rfl
  have hcard : (closedChainEigenvalues n x x).card = 2 * n := card_closedChainEigenvalues hx x
  have hsum_sq : ((closedChainEigenvalues n x x).map fun z ↦ ‖z‖ ^ 2).sum =
      ∑ i : Fin (Module.finrank ℂ (spinSpace x)), (ev i) ^ 4 := by
    rw [closedChainEigenvalues_self hx, Multiset.map_add, Multiset.sum_add]
    have hpad : (((2 * n - Module.finrank ℂ (spinSpace x)) • ({0} : Multiset ℂ)).map
        fun z ↦ ‖z‖ ^ 2).sum = 0 := by
      rw [Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton]
      simp
    rw [hpad, zero_add, Multiset.map_map, Function.comp_def, Finset.sum_map_val]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  have hsum_norm : ((closedChainEigenvalues n x x).map norm).sum =
      ∑ i : Fin (Module.finrank ℂ (spinSpace x)), (ev i) ^ 2 := by
    rw [closedChainEigenvalues_self hx, Multiset.map_add, Multiset.sum_add]
    have hpad : (((2 * n - Module.finrank ℂ (spinSpace x)) • ({0} : Multiset ℂ)).map
        norm).sum = 0 := by
      rw [Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul, Multiset.sum_singleton]
      simp
    rw [hpad, zero_add, Multiset.map_map, Function.comp_def, Finset.sum_map_val]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have htr2 : (x ^ 2).operatorTrace.re =
      ∑ i : Fin (Module.finrank ℂ (spinSpace x)), (ev i) ^ 2 := by
    rw [operatorTrace_pow_eq_sum_eigenvalues hx_sa hr (by norm_num : 1 ≤ 2)]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re, ev]
  have htr4 : (x ^ 4).operatorTrace.re =
      ∑ i : Fin (Module.finrank ℂ (spinSpace x)), (ev i) ^ 4 := by
    rw [operatorTrace_pow_eq_sum_eigenvalues hx_sa hr (by norm_num : 1 ≤ 4)]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re, ev]
  rw [causalLagrangian_def, sum_product_sq_sub_norm, hcard, hsum_sq, hsum_norm, ← htr4, ← htr2]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  field_simp
  ring

/-- The trace-dynamics matrix `Y(x) = x^2 - (1 / (2n)) * Tr(x^2) * π_x` associated to a
finite-range operator `x` (`tracedynamics.tex:1081`). -/
noncomputable def diagTraceMatrix [CompleteSpace H] (n : ℕ) (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) : H →L[ℂ] H :=
  x ^ 2 - (((1 / (2 * (n : ℝ))) * (x ^ 2).operatorTrace.re : ℝ) : ℂ) • spinProj x hr

/-- Definitional formula for `diagTraceMatrix`. -/
theorem diagTraceMatrix_def [CompleteSpace H] (n : ℕ) (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    diagTraceMatrix n x hr =
      x ^ 2 - (((1 / (2 * (n : ℝ))) * (x ^ 2).operatorTrace.re : ℝ) : ℂ) • spinProj x hr := by
  rfl

/-- Evaluation formula for `diagTraceMatrix`. -/
@[simp, grind =]
theorem diagTraceMatrix_apply [CompleteSpace H] (n : ℕ) (x : H →L[ℂ] H)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) (v : H) :
    diagTraceMatrix n x hr v =
      (x ^ 2) v - (((1 / (2 * (n : ℝ))) * (x ^ 2).operatorTrace.re : ℝ) : ℂ) •
        spinProj x hr v := by
  rfl

/-- General trace-squared formula for `diagTraceMatrix n x hr` valid for all finite-range
self-adjoint `x` (without assuming regularity):
`Tr(Y(x)^2).re = Tr(x^4).re - (1 / n - finrank(S_x) / (4 n^2)) * Tr(x^2).re^2`. -/
theorem operatorTrace_diagTraceMatrix_sq_eq [CompleteSpace H] (n : ℕ) {x : H →L[ℂ] H}
    (hx : IsSelfAdjoint x) (hr : (x : H →ₗ[ℂ] H).HasFiniteRange) :
    ((diagTraceMatrix n x hr) ^ 2).operatorTrace.re =
      (x ^ 4).operatorTrace.re -
        (1 / (n : ℝ) - (Module.finrank ℂ (spinSpace x) : ℝ) / (4 * (n : ℝ) ^ 2)) *
          ((x ^ 2).operatorTrace.re) ^ 2 := by
  set c : ℝ := (1 / (2 * (n : ℝ))) * (x ^ 2).operatorTrace.re
  set π := spinProj x hr
  have hxπ : x * π = x := self_mul_spinProj hx hr
  have hπx : π * x = x := spinProj_mul_self x hr
  have hππ : π * π = π := spinProj_mul_spinProj x hr
  have hx2π : x ^ 2 * π = x ^ 2 := by
    calc
      x ^ 2 * π = (x * x) * π := by rw [pow_two]
      _ = x * (x * π) := by rw [mul_assoc]
      _ = x * x := by rw [hxπ]
      _ = x ^ 2 := by rw [← pow_two]
  have hπx2 : π * x ^ 2 = x ^ 2 := by
    calc
      π * x ^ 2 = π * (x * x) := by rw [pow_two]
      _ = (π * x) * x := by rw [← mul_assoc]
      _ = x * x := by rw [hπx]
      _ = x ^ 2 := by rw [← pow_two]
  have hsq : (diagTraceMatrix n x hr) ^ 2 =
      x ^ 4 - ((2 * c : ℝ) : ℂ) • x ^ 2 + ((c ^ 2 : ℝ) : ℂ) • π := by
    rw [diagTraceMatrix_def, pow_two]
    calc
      (x ^ 2 - (c : ℂ) • π) * (x ^ 2 - (c : ℂ) • π)
          = x ^ 2 * x ^ 2 - (c : ℂ) • (x ^ 2 * π) - (c : ℂ) • (π * x ^ 2) +
              ((c : ℂ) * (c : ℂ)) • (π * π) := by
            simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul]
            abel
      _ = x ^ 4 - (c : ℂ) • x ^ 2 - (c : ℂ) • x ^ 2 + ((c : ℂ) * (c : ℂ)) • π := by
            rw [hx2π, hπx2, hππ, ← pow_add]
      _ = x ^ 4 - ((2 * c : ℝ) : ℂ) • x ^ 2 + ((c ^ 2 : ℝ) : ℂ) • π := by
            rw [sub_sub, ← add_smul]
            push_cast
            ring_nf
  have htc4 := hasFiniteRange_mem_traceClass (hasFiniteRange_pow hr (by norm_num : 1 ≤ 4))
  have htc2 := hasFiniteRange_mem_traceClass (hasFiniteRange_pow hr (by norm_num : 1 ≤ 2))
  have htcπ := spinProj_mem_traceClass x hr
  let b₀ := (exists_hilbertBasis ℂ H).choose_spec.choose
  have hsum4 := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htc4 b₀
  have hsum2 := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htc2 b₀
  have hsumπ := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htcπ b₀
  have htr : ((diagTraceMatrix n x hr) ^ 2).operatorTrace =
      (x ^ 4).operatorTrace - ((2 * c : ℝ) : ℂ) * (x ^ 2).operatorTrace +
        ((c ^ 2 : ℝ) : ℂ) * π.operatorTrace := by
    rw [hsq, ContinuousLinearMap.operatorTrace_add
      (hsum4.sub (hsum2.smul ((2 * c : ℝ) : ℂ))) (hsumπ.smul ((c ^ 2 : ℝ) : ℂ)),
      ContinuousLinearMap.operatorTrace_sub hsum4 (hsum2.smul ((2 * c : ℝ) : ℂ)),
      ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_smul]
  have him2 : (x ^ 2).operatorTrace.im = 0 :=
    operatorTrace_pow_im_eq_zero hx hr (by norm_num : 1 ≤ 2)
  have htr2_eq : (x ^ 2).operatorTrace = ((x ^ 2).operatorTrace.re : ℂ) :=
    Complex.ext rfl (by simpa using him2)
  have htrπ : π.operatorTrace = (Module.finrank ℂ (spinSpace x) : ℂ) :=
    operatorTrace_spinProj x hr
  have hre : ((diagTraceMatrix n x hr) ^ 2).operatorTrace.re =
      (x ^ 4).operatorTrace.re - 2 * c * (x ^ 2).operatorTrace.re +
        c ^ 2 * (Module.finrank ℂ (spinSpace x) : ℝ) := by
    rw [htr, htr2_eq, htrπ]
    simp [-Complex.ofReal_pow]
  rw [hre]
  by_cases hn0 : (n : ℝ) = 0
  · simp [c, hn0]
  · simp only [c]
    field_simp
    ring

/-- **Lemma 3.1, second identity** (`tracedynamics.tex:1079-1083`): when
`0 < n` and `x` is regular (`IsRegular n x`), `L(x, x) = Tr(Y(x)^2).re`. -/
theorem causalLagrangian_self_eq_diagTraceMatrix_sq [CompleteSpace H] {n : ℕ} (hn : 0 < n)
    {x : H →L[ℂ] H} (hreg : IsRegular n x)
    (hr : (x : H →ₗ[ℂ] H).HasFiniteRange :=
      (mem_causalFermionSpace_iff.mp (isRegular_iff.mp hreg).1).2.1) :
    causalLagrangian n x x = ((diagTraceMatrix n x hr) ^ 2).operatorTrace.re := by
  have hx_mem := (isRegular_iff.mp hreg).1
  have hx_sa : IsSelfAdjoint x := (mem_causalFermionSpace_iff.mp hx_mem).1
  rw [causalLagrangian_self_eq_trace hn hx_mem, operatorTrace_diagTraceMatrix_sq_eq n hx_sa hr,
    (isRegular_iff.mp hreg).2]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  field_simp
  ring

/-- Sharpness witness for Lemma 3.1: on `EuclideanSpace ℂ (Fin 2)` with
spin dimension `n = 1`, the rank-one projection `x = rankOne ℂ e₀ e₀` lies in
`causalFermionSpace (EuclideanSpace ℂ (Fin 2)) 1` and fails regularity (`rank = 1 ≠ 2`), and
`L(x, x) = 1 / 2 ≠ 1 / 4 = Tr(Y(x)^2).re`. -/
theorem regularity_necessary_for_Ldiag2_witness :
    ∃ (x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (hr : (x : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).HasFiniteRange),
      x ∈ causalFermionSpace (EuclideanSpace ℂ (Fin 2)) 1 ∧
      ¬ IsRegular 1 x ∧
      causalLagrangian 1 x x = 1 / 2 ∧
      ((diagTraceMatrix 1 x hr) ^ 2).operatorTrace.re = 1 / 4 ∧
      causalLagrangian 1 x x ≠ ((diagTraceMatrix 1 x hr) ^ 2).operatorTrace.re := by
  classical
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.1 0
  have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero)
  let x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    InnerProductSpace.rankOne ℂ e₀ e₀
  have hr : (x : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).HasFiniteRange :=
    LinearMap.hasFiniteRange_iff_range.mpr (IsNoetherian.noetherian _)
  have hx_sa : IsSelfAdjoint x := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    change ⟪x u, v⟫_ℂ = ⟪u, x v⟫_ℂ
    simp only [x, InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
      inner_conj_symm]
    ring
  have hspin : spinSpace x = ℂ ∙ e₀ := by
    apply le_antisymm
    · intro v hv
      rw [mem_spinSpace_iff] at hv
      rcases hv with ⟨u, rfl⟩
      rw [InnerProductSpace.rankOne_apply]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e₀)
    · rw [Submodule.span_singleton_le_iff_mem, mem_spinSpace_iff]
      refine ⟨e₀, ?_⟩
      simp [x, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he₀]
  have hrank : Module.finrank ℂ (spinSpace x) = 1 := by
    rw [hspin, finrank_span_singleton he₀_ne]
  have hpos_le : Module.finrank ℂ (posEigenSubspace x) ≤ 1 :=
    (Submodule.finrank_mono (posEigenSubspace_le_spinSpace x)).trans_eq hrank
  have hneg_bot : negEigenSubspace x = ⊥ := by
    rw [negEigenSubspace_def, eq_bot_iff]
    refine iSup₂_le fun μ hμ v hv ↦ ?_
    rw [Module.End.mem_eigenspace_iff] at hv
    rw [Submodule.mem_bot]
    have hxv : (x v : EuclideanSpace ℂ (Fin 2)) = (μ : ℂ) • v := hv
    have hinner : ⟪v, x v⟫_ℂ = (μ : ℂ) * ⟪v, v⟫_ℂ := by
      rw [hxv, inner_smul_right]
    have hge : 0 ≤ (⟪v, x v⟫_ℂ).re := by
      simp only [x, InnerProductSpace.rankOne_apply, inner_smul_right]
      have hmul : ⟪e₀, v⟫_ℂ * ⟪v, e₀⟫_ℂ = ((‖⟪v, e₀⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_conj_symm e₀ v, Complex.conj_mul', Complex.ofReal_pow]
      rw [hmul, Complex.ofReal_re]
      positivity
    rw [hinner, inner_self_eq_norm_sq_to_K] at hge
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re] at hge
    have hv0 : ‖v‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖v‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv0)
  have hx_mem : x ∈ causalFermionSpace (EuclideanSpace ℂ (Fin 2)) 1 := by
    refine mem_causalFermionSpace_iff.mpr ⟨hx_sa, hr, hpos_le, ?_⟩
    rw [hneg_bot, finrank_bot]
    exact zero_le_one
  have hx_nreg : ¬ IsRegular 1 x := by
    rw [isRegular_iff, not_and]
    intro _
    rw [hrank]
    norm_num
  have hxx : x * x = x :=
    InnerProductSpace.isIdempotentElem_rankOne_self (𝕜 := ℂ) he₀
  have hx2 : x ^ 2 = x := by rw [pow_two, hxx]
  have hx4 : x ^ 4 = x := by
    calc
      x ^ 4 = x ^ 2 * x ^ 2 := by rw [show (4 : ℕ) = 2 + 2 by norm_num, pow_add]
      _ = x * x := by rw [hx2]
      _ = x := hxx
  have htr1 : x.operatorTrace = 1 := by
    simp [x, ContinuousLinearMap.operatorTrace_rankOne, inner_self_eq_norm_sq_to_K, he₀]
  have htr2 : (x ^ 2).operatorTrace.re = 1 := by rw [hx2, htr1]; simp
  have htr4 : (x ^ 4).operatorTrace.re = 1 := by rw [hx4, htr1]; simp
  have hL : causalLagrangian 1 x x = 1 / 2 := by
    rw [causalLagrangian_self_eq_trace one_pos hx_mem, htr4, htr2]
    norm_num
  have hY : ((diagTraceMatrix 1 x hr) ^ 2).operatorTrace.re = 1 / 4 := by
    rw [operatorTrace_diagTraceMatrix_sq_eq 1 hx_sa hr, htr4, htr2, hrank]
    norm_num
  refine ⟨x, hr, hx_mem, hx_nreg, hL, hY, ?_⟩
  rw [hL, hY]
  norm_num

/-- **Trace-dynamics reduction of the diagonal causal action** (`tracedynamics.tex:1104-1105`):
for `0 < n`, if `cfs.measure`-almost every spacetime point operator is regular, then
`S^diag(ρ) = ∫_F Tr(Y(x)^2).re dρ(x)`. -/
theorem diagonalCausalAction_eq_integral_trace [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (hn : 0 < n)
    (cfs : CausalFermionSystem H n)
    (hreg : ∀ᵐ x ∂cfs.measure, IsRegular n x.1) :
    diagonalCausalAction cfs =
      let _inst := cfs.measSpace
      ∫ x : causalFermionSpace H n,
        ((diagTraceMatrix n x.1 (mem_causalFermionSpace_iff.mp x.2).2.1) ^ 2).operatorTrace.re
        ∂cfs.measure := by
  rw [diagonalCausalAction_def cfs]
  let _inst := cfs.measSpace
  refine integral_congr_ae ?_
  filter_upwards [hreg] with x hx
  exact causalLagrangian_self_eq_diagTraceMatrix_sq hn hx

end DiagonalActionAndLemma31

end Papers.arxiv_2603_05018

end
