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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2603_05018.CausalFermionDefs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conservation Laws, Commutator Inner Product, and Noether/CCR Obstructions

Formalizes Section 3.5 of Farnsworth–Finster–Paganini–Singh
(`arXiv:2603.05018`, `tracedynamics.tex`):

* The **commutator inner product** `⟨ψ^u | φ^v⟩^Ω` (`commutatorInner`), with sesquilinearity and
  Hermitian symmetry under kernel
  spin-adjoint symmetry `≺w₁ | Q(x, y) w₂≻_x = ≺Q(y, x) w₁ | w₂≻_y`.
* Riesz representation of bounded Hermitian sesquilinear forms by a unique self-adjoint bounded
  operator `S` (`representingOperator`).
* Definition 3.2 (`RepresentsScalarProduct`), the Case-1 correction to
  `\label{Sigrel}` (`S|_{H^f} = c I|_{H^f}` is strictly stronger than `RepresentsScalarProduct`
  unless compressed by `π_{H^f}` or `H^f` is `S`-invariant, proved with a rank-1 self-adjoint
  counterexample on `ℂ^2`), and the finite-dimensional trace-zero obstructions to CCR
  (`not_ccr_finiteDimensional`) and global scalar-product representation
  (`not_representsScalarProduct_top_of_trace_eq_zero`), plus a proper-subspace realization.

All declarations are verified under standard Lean axioms.

## Source correspondence

* `tracedynamics.tex:1128-1132`: `commutatorKernel`,
  `commutatorInner`, `commutatorInner_conj_symm`, `commutatorInner_smul_right`,
  `commutatorInner_smul_left`, `commutatorInner_add_right`, `commutatorInner_add_left`
* `tracedynamics.tex:1156-1160`: `representingOperator`,
  `representingOperator_apply_inner`, `representingOperator_unique`,
  `isSelfAdjoint_representingOperator`
* `tracedynamics.tex:1174-1179`: `RepresentsScalarProduct`,
  `representsScalarProduct_iff`, `representsScalarProduct_iff_commutatorInner`
* `tracedynamics.tex:1180-1183` (`\label{Sigrel}`, Case-1 source erratum):
  `representsScalarProduct_of_eqOn`, `not_eqOn_of_representsScalarProduct_counterexample`,
  `representsScalarProduct_iff_starProjection`, `representsScalarProduct_iff_eqOn_of_invariant`
* `tracedynamics.tex:1189-1197`: `not_ccr_finiteDimensional`,
  `not_representsScalarProduct_top_of_trace_eq_zero`, `trace_zero_proper_subspace_witness`

## Formalization Notes

* **Case-1 discrepancy (`tracedynamics.tex:1180-1183`)**: the paper claims
  `⟨ψ^u | ψ^v⟩^Ω = c ⟨u | v⟩_H` for all `u, v ∈ H^f` is equivalent to
  `S|_{H^f} = c I|_{H^f}`. In general, `RepresentsScalarProduct S Hf c` fixes only the
  compression `π_{H^f} S π_{H^f} = c π_{H^f}` (`representsScalarProduct_iff_starProjection`) and
  does not imply `S v = c v` on `Hf` (`not_eqOn_of_representsScalarProduct_counterexample`);
  equivalence holds whenever `Hf` is `S`-invariant
  (`representsScalarProduct_iff_eqOn_of_invariant`).
-/

public section

open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Complex Filter MeasureTheory

namespace Papers.arxiv_2603_05018

section CommutatorInnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise commutator kernel `≺ψ^u(x) | Q(x, y) ψ^v(y)≻_x` appearing in
`\eqref{eq:CFSconservation}` (`tracedynamics.tex:1131`). -/
noncomputable def commutatorKernel [CompleteSpace H] {n : ℕ}
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (u v : H) (x y : causalFermionSpace H n) : ℂ :=
  spinInner x.1
    (physicalWaveFunction x.1 (mem_causalFermionSpace_iff.mp x.2).2.1 u)
    (Q x y (physicalWaveFunction y.1 (mem_causalFermionSpace_iff.mp y.2).2.1 v))

/-- Definitional formula for `commutatorKernel`. -/
theorem commutatorKernel_def [CompleteSpace H] {n : ℕ}
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (u v : H) (x y : causalFermionSpace H n) :
    commutatorKernel Q u v x y =
      spinInner x.1
        (physicalWaveFunction x.1 (mem_causalFermionSpace_iff.mp x.2).2.1 u)
        (Q x y (physicalWaveFunction y.1 (mem_causalFermionSpace_iff.mp y.2).2.1 v)) := by rfl

/-- The **commutator inner product**
`⟨ψ^u | φ^v⟩^Ω = -2i (∫_Ω ∫_{Ωᶜ} - ∫_{Ωᶜ} ∫_Ω) ≺ψ^u(x) | Q(x, y) ψ^v(y)≻_x dρ(y) dρ(x)`
(`tracedynamics.tex:1128-1132`). -/
noncomputable def commutatorInner [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H) (u v : H) : ℂ :=
  let _inst := cfs.measSpace
  (-2 * Complex.I) *
    ((∫ x, ∫ y, commutatorKernel Q u v x y ∂(cfs.measure.restrict Ωᶜ) ∂(cfs.measure.restrict Ω)) -
     (∫ x, ∫ y, commutatorKernel Q u v x y ∂(cfs.measure.restrict Ω) ∂(cfs.measure.restrict Ωᶜ)))

/-- Definitional formula for `commutatorInner`. -/
theorem commutatorInner_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H) (u v : H) :
    commutatorInner cfs Ω Q u v =
      let _inst := cfs.measSpace
      (-2 * Complex.I) *
        ((∫ x, ∫ y, commutatorKernel Q u v x y
            ∂(cfs.measure.restrict Ωᶜ) ∂(cfs.measure.restrict Ω)) -
         (∫ x, ∫ y, commutatorKernel Q u v x y
            ∂(cfs.measure.restrict Ω) ∂(cfs.measure.restrict Ωᶜ))) := by rfl

private theorem physicalWaveFunction_add [CompleteSpace H] {n : ℕ}
    (x : causalFermionSpace H n) (u₁ u₂ : H) :
    physicalWaveFunction x.1 (mem_causalFermionSpace_iff.mp x.2).2.1 (u₁ + u₂) =
      physicalWaveFunction x.1 (mem_causalFermionSpace_iff.mp x.2).2.1 u₁ +
      physicalWaveFunction x.1 (mem_causalFermionSpace_iff.mp x.2).2.1 u₂ := by
  have hr := (mem_causalFermionSpace_iff.mp x.2).2.1
  have _ : FiniteDimensional ℂ (spinSpace x.1) := finiteDimensional_spinSpace hr
  simp only [physicalWaveFunction_def, spinProj_apply, map_add]

private theorem physicalWaveFunction_smul [CompleteSpace H] {n : ℕ}
    (x : causalFermionSpace H n) (c : ℂ) (u : H) :
    physicalWaveFunction x.1 (mem_causalFermionSpace_iff.mp x.2).2.1 (c • u) =
      c • physicalWaveFunction x.1 (mem_causalFermionSpace_iff.mp x.2).2.1 u := by
  have hr := (mem_causalFermionSpace_iff.mp x.2).2.1
  have _ : FiniteDimensional ℂ (spinSpace x.1) := finiteDimensional_spinSpace hr
  simp only [physicalWaveFunction_def, spinProj_apply, map_smul]

private theorem commutatorKernel_smul_right [CompleteSpace H] {n : ℕ}
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (c : ℂ) (u v : H) (x y : causalFermionSpace H n) :
    commutatorKernel Q u (c • v) x y = c * commutatorKernel Q u v x y := by
  rw [commutatorKernel_def, commutatorKernel_def, physicalWaveFunction_smul, map_smul,
    spinInner_def, spinInner_def, map_smul, inner_smul_right]
  ring

private theorem commutatorKernel_smul_left [CompleteSpace H] {n : ℕ}
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (c : ℂ) (u v : H) (x y : causalFermionSpace H n) :
    commutatorKernel Q (c • u) v x y = conj c * commutatorKernel Q u v x y := by
  rw [commutatorKernel_def, commutatorKernel_def, physicalWaveFunction_smul,
    spinInner_def, spinInner_def, inner_smul_left]
  ring

private theorem commutatorKernel_add_right [CompleteSpace H] {n : ℕ}
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (u v₁ v₂ : H) (x y : causalFermionSpace H n) :
    commutatorKernel Q u (v₁ + v₂) x y =
      commutatorKernel Q u v₁ x y + commutatorKernel Q u v₂ x y := by
  rw [commutatorKernel_def, commutatorKernel_def, commutatorKernel_def,
    physicalWaveFunction_add, map_add, spinInner_def, spinInner_def, spinInner_def,
    map_add, inner_add_right]
  ring

private theorem commutatorKernel_add_left [CompleteSpace H] {n : ℕ}
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (u₁ u₂ v : H) (x y : causalFermionSpace H n) :
    commutatorKernel Q (u₁ + u₂) v x y =
      commutatorKernel Q u₁ v x y + commutatorKernel Q u₂ v x y := by
  rw [commutatorKernel_def, commutatorKernel_def, commutatorKernel_def,
    physicalWaveFunction_add, spinInner_def, spinInner_def, spinInner_def, inner_add_left]
  ring

/-- Right `ℂ`-homogeneity of `commutatorInner`. -/
theorem commutatorInner_smul_right [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (c : ℂ) (u v : H) :
    commutatorInner cfs Ω Q u (c • v) = c * commutatorInner cfs Ω Q u v := by
  rw [commutatorInner_def, commutatorInner_def]
  let _inst := cfs.measSpace
  simp_rw [commutatorKernel_smul_right, ← smul_eq_mul (a := c), integral_smul, smul_eq_mul]
  ring

/-- Left conjugate-`ℂ`-homogeneity of `commutatorInner`. -/
theorem commutatorInner_smul_left [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (c : ℂ) (u v : H) :
    commutatorInner cfs Ω Q (c • u) v = conj c * commutatorInner cfs Ω Q u v := by
  rw [commutatorInner_def, commutatorInner_def]
  let _inst := cfs.measSpace
  simp_rw [commutatorKernel_smul_left, ← smul_eq_mul (a := conj c), integral_smul, smul_eq_mul]
  ring

/-- Right additivity of `commutatorInner` under product integrability. -/
theorem commutatorInner_add_right [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) [SFinite cfs.measure]
    (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (u v₁ v₂ : H)
    (h12 : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u v₁))
        ((cfs.measure.restrict Ω).prod (cfs.measure.restrict Ωᶜ)))
    (h12' : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u v₂))
        ((cfs.measure.restrict Ω).prod (cfs.measure.restrict Ωᶜ)))
    (h21 : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u v₁))
        ((cfs.measure.restrict Ωᶜ).prod (cfs.measure.restrict Ω)))
    (h21' : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u v₂))
        ((cfs.measure.restrict Ωᶜ).prod (cfs.measure.restrict Ω))) :
    commutatorInner cfs Ω Q u (v₁ + v₂) =
      commutatorInner cfs Ω Q u v₁ + commutatorInner cfs Ω Q u v₂ := by
  rw [commutatorInner_def, commutatorInner_def, commutatorInner_def]
  let _inst := cfs.measSpace
  simp_rw [commutatorKernel_add_right]
  have ha12 := integral_integral_add h12 h12'
  have ha21 := integral_integral_add h21 h21'
  dsimp only [Function.uncurry] at ha12 ha21
  rw [ha12, ha21]
  ring

/-- Left additivity of `commutatorInner` under product integrability. -/
theorem commutatorInner_add_left [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) [SFinite cfs.measure]
    (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (u₁ u₂ v : H)
    (h12 : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u₁ v))
        ((cfs.measure.restrict Ω).prod (cfs.measure.restrict Ωᶜ)))
    (h12' : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u₂ v))
        ((cfs.measure.restrict Ω).prod (cfs.measure.restrict Ωᶜ)))
    (h21 : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u₁ v))
        ((cfs.measure.restrict Ωᶜ).prod (cfs.measure.restrict Ω)))
    (h21' : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u₂ v))
        ((cfs.measure.restrict Ωᶜ).prod (cfs.measure.restrict Ω))) :
    commutatorInner cfs Ω Q (u₁ + u₂) v =
      commutatorInner cfs Ω Q u₁ v + commutatorInner cfs Ω Q u₂ v := by
  rw [commutatorInner_def, commutatorInner_def, commutatorInner_def]
  let _inst := cfs.measSpace
  simp_rw [commutatorKernel_add_left]
  have ha12 := integral_integral_add h12 h12'
  have ha21 := integral_integral_add h21 h21'
  dsimp only [Function.uncurry] at ha12 ha21
  rw [ha12, ha21]
  ring

/-- Hermitian symmetry of `commutatorInner` under conjugate kernel symmetry
`conj (≺w₁ | Q(x, y) w₂≻_x) = ≺w₂ | Q(y, x) w₁≻_y`. -/
theorem commutatorInner_conj_symm_of_conj [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) [SFinite cfs.measure]
    (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (hQ : ∀ (x y : causalFermionSpace H n) (w₁ w₂ : H),
      w₁ ∈ spinSpace x.1 → w₂ ∈ spinSpace y.1 →
      conj (spinInner x.1 w₁ (Q x y w₂)) = spinInner y.1 w₂ (Q y x w₁))
    (u v : H)
    (h12 : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ω).prod (cfs.measure.restrict Ωᶜ)))
    (h21 : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ωᶜ).prod (cfs.measure.restrict Ω))) :
    conj (commutatorInner cfs Ω Q u v) = commutatorInner cfs Ω Q v u := by
  let _inst := cfs.measSpace
  have hker : ∀ x y : causalFermionSpace H n,
      conj (commutatorKernel Q u v x y) = commutatorKernel Q v u y x := by
    intro x y
    rw [commutatorKernel_def, commutatorKernel_def]
    exact hQ x y _ _ (physicalWaveFunction_mem_spinSpace _ _ u)
      (physicalWaveFunction_mem_spinSpace _ _ v)
  have hc12 : Integrable (Function.uncurry fun x y ↦ commutatorKernel Q v u y x)
      ((cfs.measure.restrict Ω).prod (cfs.measure.restrict Ωᶜ)) := by
    have hcomp : Integrable
        ((RCLike.conjLIE (K := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap ∘
          Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ω).prod (cfs.measure.restrict Ωᶜ)) :=
      ContinuousLinearMap.integrable_comp _ h12
    exact hcomp.congr (Filter.Eventually.of_forall fun p ↦ hker p.1 p.2)
  have hc21 : Integrable (Function.uncurry fun x y ↦ commutatorKernel Q v u y x)
      ((cfs.measure.restrict Ωᶜ).prod (cfs.measure.restrict Ω)) := by
    have hcomp : Integrable
        ((RCLike.conjLIE (K := ℂ)).toContinuousLinearEquiv.toContinuousLinearMap ∘
          Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ωᶜ).prod (cfs.measure.restrict Ω)) :=
      ContinuousLinearMap.integrable_comp _ h21
    exact hcomp.congr (Filter.Eventually.of_forall fun p ↦ hker p.1 p.2)
  rw [commutatorInner_def, commutatorInner_def]
  rw [map_mul, map_sub, map_mul, map_neg, map_ofNat, Complex.conj_I]
  have hI1 : conj (∫ x, ∫ y, commutatorKernel Q u v x y
        ∂(cfs.measure.restrict Ωᶜ) ∂(cfs.measure.restrict Ω)) =
      ∫ y, ∫ x, commutatorKernel Q v u y x
        ∂(cfs.measure.restrict Ω) ∂(cfs.measure.restrict Ωᶜ) := by
    rw [← integral_conj]
    simp_rw [← integral_conj, hker]
    exact integral_integral_swap hc12
  have hI2 : conj (∫ x, ∫ y, commutatorKernel Q u v x y
        ∂(cfs.measure.restrict Ω) ∂(cfs.measure.restrict Ωᶜ)) =
      ∫ y, ∫ x, commutatorKernel Q v u y x
        ∂(cfs.measure.restrict Ωᶜ) ∂(cfs.measure.restrict Ω) := by
    rw [← integral_conj]
    simp_rw [← integral_conj, hker]
    exact integral_integral_swap hc21
  rw [hI1, hI2]
  ring

/-- Hermitian symmetry of `commutatorInner` under spin-adjoint symmetry
`≺w₁ | Q(x, y) w₂≻_x = ≺Q(y, x) w₁ | w₂≻_y` (`tracedynamics.tex:1128-1132, 1159`). -/
theorem commutatorInner_conj_symm [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) [SFinite cfs.measure]
    (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (hQ : ∀ (x y : causalFermionSpace H n) (w₁ w₂ : H),
      w₁ ∈ spinSpace x.1 → w₂ ∈ spinSpace y.1 →
      spinInner x.1 w₁ (Q x y w₂) = spinInner y.1 (Q y x w₁) w₂)
    (u v : H)
    (h12 : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ω).prod (cfs.measure.restrict Ωᶜ)))
    (h21 : let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ωᶜ).prod (cfs.measure.restrict Ω))) :
    conj (commutatorInner cfs Ω Q u v) = commutatorInner cfs Ω Q v u := by
  refine commutatorInner_conj_symm_of_conj cfs Ω Q (fun x y w₁ w₂ hw₁ hw₂ ↦ ?_) u v h12 h21
  rw [hQ x y w₁ w₂ hw₁ hw₂]
  exact spinInner_conj_symm (mem_causalFermionSpace_iff.mp y.2).1 (Q y x w₁) w₂

end CommutatorInnerProduct

section RieszRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def sesquilinearDualMap
    (B : H → H → ℂ)
    (hadd_r : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul_r : ∀ (c : ℂ) u v, B u (c • v) = c * B u v)
    (hbdd : ∃ C : ℝ, ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖) (u : H) : StrongDual ℂ H :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ B u v
      map_add' := hadd_r u
      map_smul' := fun c v ↦ by simp [hsmul_r] }
    (max (Classical.choose hbdd) 0 * ‖u‖)
    fun v ↦ by
      refine (Classical.choose_spec hbdd u v).trans ?_
      have h1 : Classical.choose hbdd * ‖u‖ ≤ max (Classical.choose hbdd) 0 * ‖u‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ 0) (norm_nonneg u)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

private noncomputable def representingOperatorAdj
    (B : H → H → ℂ)
    (hadd_l : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmul_l : ∀ (c : ℂ) u v, B (c • u) v = conj c * B u v)
    (hadd_r : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul_r : ∀ (c : ℂ) u v, B u (c • v) = c * B u v)
    (hbdd : ∃ C : ℝ, ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖) : H →L[ℂ] H :=
  let f : H →ₗ[ℂ] H :=
    { toFun := fun u ↦ (InnerProductSpace.toDual ℂ H).symm
        (sesquilinearDualMap B hadd_r hsmul_r hbdd u)
      map_add' := fun u₁ u₂ ↦ by
        apply (InnerProductSpace.toDual ℂ H).injective
        ext v
        rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
        exact hadd_l u₁ u₂ v
      map_smul' := fun c u ↦ by
        apply (InnerProductSpace.toDual ℂ H).injective
        ext v
        rw [map_smulₛₗ, LinearIsometryEquiv.apply_symm_apply, RingHom.id_apply,
          smul_apply, LinearIsometryEquiv.apply_symm_apply]
        exact hsmul_l c u v }
  LinearMap.mkContinuous f (max (Classical.choose hbdd) 0) fun u ↦ by
    change ‖(InnerProductSpace.toDual ℂ H).symm
      (sesquilinearDualMap B hadd_r hsmul_r hbdd u)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (le_max_right _ 0) (norm_nonneg u)) fun v ↦ ?_
    refine (Classical.choose_spec hbdd u v).trans ?_
    have h1 : Classical.choose hbdd * ‖u‖ ≤ max (Classical.choose hbdd) 0 * ‖u‖ :=
      mul_le_mul_of_nonneg_right (le_max_left _ 0) (norm_nonneg u)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right h1 (norm_nonneg v)

/-- **Riesz representing operator** `S` (`tracedynamics.tex:1156-1160`) for a
bounded sesquilinear form `B : H → H → ℂ`, characterized by `⟪u, S v⟫_ℂ = B u v`. -/
noncomputable def representingOperator
    (B : H → H → ℂ)
    (hadd_l : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmul_l : ∀ (c : ℂ) u v, B (c • u) v = conj c * B u v)
    (hadd_r : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul_r : ∀ (c : ℂ) u v, B u (c • v) = c * B u v)
    (hbdd : ∃ C : ℝ, ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖) : H →L[ℂ] H :=
  ContinuousLinearMap.adjoint
    (representingOperatorAdj B hadd_l hsmul_l hadd_r hsmul_r hbdd)

/-- Inner-product representation identity `⟪u, representingOperator B ... v⟫_ℂ = B u v`. -/
@[simp]
theorem representingOperator_apply_inner
    (B : H → H → ℂ)
    (hadd_l : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmul_l : ∀ (c : ℂ) u v, B (c • u) v = conj c * B u v)
    (hadd_r : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul_r : ∀ (c : ℂ) u v, B u (c • v) = c * B u v)
    (hbdd : ∃ C : ℝ, ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖) (u v : H) :
    ⟪u, representingOperator B hadd_l hsmul_l hadd_r hsmul_r hbdd v⟫_ℂ = B u v := by
  rw [representingOperator, ContinuousLinearMap.adjoint_inner_right]
  change ⟪(InnerProductSpace.toDual ℂ H).symm
      (sesquilinearDualMap B hadd_r hsmul_r hbdd u), v⟫_ℂ = B u v
  rw [InnerProductSpace.toDual_symm_apply]
  rfl

/-- Uniqueness of the Riesz representing operator `representingOperator`. -/
theorem representingOperator_unique
    (B : H → H → ℂ)
    (hadd_l : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmul_l : ∀ (c : ℂ) u v, B (c • u) v = conj c * B u v)
    (hadd_r : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul_r : ∀ (c : ℂ) u v, B u (c • v) = c * B u v)
    (hbdd : ∃ C : ℝ, ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖)
    {S : H →L[ℂ] H} (hS : ∀ u v, ⟪u, S v⟫_ℂ = B u v) :
    S = representingOperator B hadd_l hsmul_l hadd_r hsmul_r hbdd := by
  ext v
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [hS u v, representingOperator_apply_inner]

/-- When `B` is Hermitian (`conj (B u v) = B v u`), `representingOperator B ...` is self-adjoint
(`tracedynamics.tex:1159`). -/
theorem isSelfAdjoint_representingOperator
    (B : H → H → ℂ)
    (hadd_l : ∀ u₁ u₂ v, B (u₁ + u₂) v = B u₁ v + B u₂ v)
    (hsmul_l : ∀ (c : ℂ) u v, B (c • u) v = conj c * B u v)
    (hadd_r : ∀ u v₁ v₂, B u (v₁ + v₂) = B u v₁ + B u v₂)
    (hsmul_r : ∀ (c : ℂ) u v, B u (c • v) = c * B u v)
    (hbdd : ∃ C : ℝ, ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖)
    (hconj : ∀ u v, conj (B u v) = B v u) :
    IsSelfAdjoint (representingOperator B hadd_l hsmul_l hadd_r hsmul_r hbdd) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪representingOperator B hadd_l hsmul_l hadd_r hsmul_r hbdd u, v⟫_ℂ =
    ⟪u, representingOperator B hadd_l hsmul_l hadd_r hsmul_r hbdd v⟫_ℂ
  rw [← inner_conj_symm _ v, representingOperator_apply_inner, hconj,
    representingOperator_apply_inner]

/-- Representing operator specialized to `commutatorInner`. -/
noncomputable def commutatorOperator [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) [SFinite cfs.measure]
    (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (hint : ∀ u v : H,
      let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ω).prod (cfs.measure.restrict Ωᶜ)) ∧
      Integrable (Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ωᶜ).prod (cfs.measure.restrict Ω)))
    (hbdd : ∃ C : ℝ, ∀ u v : H, ‖commutatorInner cfs Ω Q u v‖ ≤ C * ‖u‖ * ‖v‖) :
    H →L[ℂ] H :=
  representingOperator (commutatorInner cfs Ω Q)
    (fun u₁ u₂ v ↦ commutatorInner_add_left cfs Ω Q u₁ u₂ v
      (hint u₁ v).1 (hint u₂ v).1 (hint u₁ v).2 (hint u₂ v).2)
    (fun c u v ↦ commutatorInner_smul_left cfs Ω Q c u v)
    (fun u v₁ v₂ ↦ commutatorInner_add_right cfs Ω Q u v₁ v₂
      (hint u v₁).1 (hint u v₂).1 (hint u v₁).2 (hint u v₂).2)
    (fun c u v ↦ commutatorInner_smul_right cfs Ω Q c u v)
    hbdd

/-- `commutatorOperator` represents `commutatorInner`. -/
theorem commutatorOperator_apply_inner [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) [SFinite cfs.measure]
    (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (hint : ∀ u v : H,
      let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ω).prod (cfs.measure.restrict Ωᶜ)) ∧
      Integrable (Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ωᶜ).prod (cfs.measure.restrict Ω)))
    (hbdd : ∃ C : ℝ, ∀ u v : H, ‖commutatorInner cfs Ω Q u v‖ ≤ C * ‖u‖ * ‖v‖)
    (u v : H) :
    ⟪u, commutatorOperator cfs Ω Q hint hbdd v⟫_ℂ = commutatorInner cfs Ω Q u v :=
  representingOperator_apply_inner _ _ _ _ _ _ u v

/-- `commutatorOperator` is self-adjoint whenever `Q` satisfies spin-adjoint symmetry. -/
theorem isSelfAdjoint_commutatorOperator [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) [SFinite cfs.measure]
    (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    (hQ : ∀ (x y : causalFermionSpace H n) (w₁ w₂ : H),
      w₁ ∈ spinSpace x.1 → w₂ ∈ spinSpace y.1 →
      spinInner x.1 w₁ (Q x y w₂) = spinInner y.1 (Q y x w₁) w₂)
    (hint : ∀ u v : H,
      let _inst := cfs.measSpace
      Integrable (Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ω).prod (cfs.measure.restrict Ωᶜ)) ∧
      Integrable (Function.uncurry (commutatorKernel Q u v))
        ((cfs.measure.restrict Ωᶜ).prod (cfs.measure.restrict Ω)))
    (hbdd : ∃ C : ℝ, ∀ u v : H, ‖commutatorInner cfs Ω Q u v‖ ≤ C * ‖u‖ * ‖v‖) :
    IsSelfAdjoint (commutatorOperator cfs Ω Q hint hbdd) :=
  isSelfAdjoint_representingOperator _ _ _ _ _ _ fun u v ↦
    commutatorInner_conj_symm cfs Ω Q hQ u v (hint u v).1 (hint u v).2

end RieszRepresentation

section ScalarProductRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Definition 3.2 (`tracedynamics.tex:1174-1179`): the operator `S : H →L[ℂ] H`
**represents the scalar product** on a subspace `Hf : Submodule ℂ H` with constant `c > 0` if
`⟪u, S v⟫_ℂ = c * ⟪u, v⟫_ℂ` for all `u, v ∈ Hf`. -/
def RepresentsScalarProduct (S : H →L[ℂ] H) (Hf : Submodule ℂ H) (c : ℝ) : Prop :=
  0 < c ∧ ∀ u ∈ Hf, ∀ v ∈ Hf, ⟪u, S v⟫_ℂ = (c : ℂ) * ⟪u, v⟫_ℂ

/-- Definitional formula for `RepresentsScalarProduct`. -/
theorem representsScalarProduct_def (S : H →L[ℂ] H) (Hf : Submodule ℂ H) (c : ℝ) :
    RepresentsScalarProduct S Hf c =
      (0 < c ∧ ∀ u ∈ Hf, ∀ v ∈ Hf, ⟪u, S v⟫_ℂ = (c : ℂ) * ⟪u, v⟫_ℂ) := by rfl

/-- Characterization of `RepresentsScalarProduct`. -/
@[simp, grind =]
theorem representsScalarProduct_iff (S : H →L[ℂ] H) (Hf : Submodule ℂ H) (c : ℝ) :
    RepresentsScalarProduct S Hf c ↔
      0 < c ∧ ∀ u ∈ Hf, ∀ v ∈ Hf, ⟪u, S v⟫_ℂ = (c : ℂ) * ⟪u, v⟫_ℂ := by exact Iff.rfl

/-- Connection to `\eqref{eq:CFSconservation}` and `\eqref{Sigdef}`: when `S` represents
`commutatorInner cfs Ω Q`, `RepresentsScalarProduct S Hf c` holds if and only if
`⟨ψ^u | φ^v⟩^Ω = c ⟨u | v⟩_H` on `Hf`. -/
theorem representsScalarProduct_iff_commutatorInner [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (Ω : Set (causalFermionSpace H n))
    (Q : causalFermionSpace H n → causalFermionSpace H n → H →L[ℂ] H)
    {S : H →L[ℂ] H} (hrep : ∀ u v : H, ⟪u, S v⟫_ℂ = commutatorInner cfs Ω Q u v)
    (Hf : Submodule ℂ H) (c : ℝ) :
    RepresentsScalarProduct S Hf c ↔
      0 < c ∧ ∀ u ∈ Hf, ∀ v ∈ Hf, commutatorInner cfs Ω Q u v = (c : ℂ) * ⟪u, v⟫_ℂ := by
  simp_rw [representsScalarProduct_iff, hrep]

/-- Sufficient condition (`\label{Sigrel}` forward implication): if `S v = c • v` on `Hf` and
`0 < c`, then `RepresentsScalarProduct S Hf c`. -/
theorem representsScalarProduct_of_eqOn {S : H →L[ℂ] H} {Hf : Submodule ℂ H} {c : ℝ}
    (h : ∀ v ∈ Hf, S v = (c : ℂ) • v) (hc : 0 < c) :
    RepresentsScalarProduct S Hf c := by
  refine ⟨hc, fun u _ v hv ↦ ?_⟩
  rw [h v hv, inner_smul_right]

/-- **Case-1 source erratum counterexample** (`tracedynamics.tex:1180-1183`):
on `EuclideanSpace ℂ (Fin 2)` with `Hf = ℂ ∙ e₀`, the self-adjoint matrix `S = !![1, 1; 1, 1]`
satisfies `RepresentsScalarProduct S Hf 1`, yet `S e₀ = e₀ + e₁ ≠ e₀`, so `S|_{Hf} ≠ 1|_{Hf}`. -/
theorem not_eqOn_of_representsScalarProduct_counterexample :
    ∃ (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (Hf : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
      IsSelfAdjoint S ∧
      RepresentsScalarProduct S Hf 1 ∧
      ¬ (∀ v ∈ Hf, S v = (1 : ℂ) • v) := by
  let Slin : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0 + v 1, v 0 + v 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a v ↦ by
        ext i; fin_cases i <;> simp <;> ring }
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap Slin
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let Hf : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := ℂ ∙ e₀
  have hS_sa : IsSelfAdjoint S := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp only [ContinuousLinearMap.coe_coe, S, Slin, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_add]
    ring
  have he₀_0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.basisFun_apply]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.basisFun_apply]
  have hS_e₀_1 : (S e₀) 1 = 1 := by
    change Slin e₀ 1 = 1
    simp [Slin, he₀_0, he₀_1]
  have hrep : RepresentsScalarProduct S Hf 1 := by
    refine ⟨one_pos, fun u hu v hv ↦ ?_⟩
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    simp only [map_smul, inner_smul_left, inner_smul_right, Complex.ofReal_one, one_mul]
    congr 1
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, S, Slin,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, he₀_0, he₀_1]
    norm_num
  have hnot : ¬ (∀ v ∈ Hf, S v = (1 : ℂ) • v) := by
    intro h
    have hEq := h e₀ (Submodule.mem_span_singleton_self e₀)
    have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) hEq
    rw [hS_e₀_1, one_smul, he₀_1] at h1
    exact one_ne_zero h1
  exact ⟨S, Hf, hS_sa, hrep, hnot⟩

/-- **Sharp equivalence via orthogonal projection** (repair of `\label{Sigrel}`):
`RepresentsScalarProduct S Hf c` holds if and only if `0 < c` and
`π_{Hf} * S * π_{Hf} = c • π_{Hf}`. -/
theorem representsScalarProduct_iff_starProjection (S : H →L[ℂ] H) (Hf : Submodule ℂ H)
    [Hf.HasOrthogonalProjection] (c : ℝ) :
    RepresentsScalarProduct S Hf c ↔
      0 < c ∧ Hf.starProjection * S * Hf.starProjection = (c : ℂ) • Hf.starProjection := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    ext y
    refine ext_inner_left ℂ fun x ↦ ?_
    change ⟪x, Hf.starProjection (S (Hf.starProjection y))⟫_ℂ =
      ⟪x, (c : ℂ) • Hf.starProjection y⟫_ℂ
    rw [← Submodule.inner_starProjection_left_eq_right,
      h (Hf.starProjection x) (Submodule.starProjection_apply_mem Hf x)
        (Hf.starProjection y) (Submodule.starProjection_apply_mem Hf y),
      Submodule.inner_starProjection_left_eq_right,
      show Hf.starProjection (Hf.starProjection y) = Hf.starProjection y from
        DFunLike.congr_fun Hf.isIdempotentElem_starProjection y,
      inner_smul_right]
  · rintro ⟨hc, hproj⟩
    refine ⟨hc, fun u hu v hv ↦ ?_⟩
    have hu_p : Hf.starProjection u = u := Hf.starProjection_eq_self_iff.mpr hu
    have hv_p : Hf.starProjection v = v := Hf.starProjection_eq_self_iff.mpr hv
    calc
      ⟪u, S v⟫_ℂ = ⟪Hf.starProjection u, S (Hf.starProjection v)⟫_ℂ := by rw [hu_p, hv_p]
      _ = ⟪u, (Hf.starProjection * S * Hf.starProjection) v⟫_ℂ := by
            change ⟪Hf.starProjection u, S (Hf.starProjection v)⟫_ℂ =
              ⟪u, Hf.starProjection (S (Hf.starProjection v))⟫_ℂ
            rw [Submodule.inner_starProjection_left_eq_right]
      _ = ⟪u, ((c : ℂ) • Hf.starProjection) v⟫_ℂ := by rw [hproj]
      _ = (c : ℂ) * ⟪u, v⟫_ℂ := by rw [smul_apply, hv_p, inner_smul_right]

/-- **Sharp equivalence under subspace invariance** (second repair of `\label{Sigrel}`):
if `Hf` is `S`-invariant, then `RepresentsScalarProduct S Hf c ↔ 0 < c ∧ ∀ v ∈ Hf, S v = c • v`. -/
theorem representsScalarProduct_iff_eqOn_of_invariant {S : H →L[ℂ] H} {Hf : Submodule ℂ H}
    (hinv : Submodule.map (S : H →ₗ[ℂ] H) Hf ≤ Hf) (c : ℝ) :
    RepresentsScalarProduct S Hf c ↔ 0 < c ∧ ∀ v ∈ Hf, S v = (c : ℂ) • v := by
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, fun v hv ↦ ?_⟩
    have hSv : S v ∈ Hf := hinv (Submodule.mem_map_of_mem hv)
    have hdiff : S v - (c : ℂ) • v ∈ Hf := Hf.sub_mem hSv (Hf.smul_mem _ hv)
    have hzero : ⟪S v - (c : ℂ) • v, S v - (c : ℂ) • v⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, h _ hdiff v hv, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
  · rintro ⟨hc, h⟩
    exact representsScalarProduct_of_eqOn h hc

end ScalarProductRepresentation

section FiniteDimensionalObstructions

/-- **Finite-dimensional obstruction to the canonical commutation relations**
(`tracedynamics.tex:1190-1192`): on any nontrivial finite-dimensional complex
vector space `E`, `[q, p] ≠ c * 1` for every `c ≠ 0`. -/
theorem not_ccr_finiteDimensional {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (q p : E →ₗ[ℂ] E) {c : ℂ} (hc : c ≠ 0) :
    q * p - p * q ≠ c • (1 : E →ₗ[ℂ] E) := by
  intro h
  have htr := congrArg (LinearMap.trace ℂ E) h
  rw [map_sub, LinearMap.trace_mul_comm, sub_self, map_smul, LinearMap.trace_one,
    smul_eq_mul] at htr
  have hdim : (Module.finrank ℂ E : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  exact mul_ne_zero hc hdim htr.symm

/-- **Finite-dimensional trace-zero obstruction to representing the scalar product on all of `H`**
(`tracedynamics.tex:1192-1196`): a traceless operator on a nontrivial finite-dimensional Hilbert
space cannot represent the scalar product on `⊤ = H`. -/
theorem not_representsScalarProduct_top_of_trace_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H]
    {S : H →L[ℂ] H} (htr : LinearMap.trace ℂ H (S : H →ₗ[ℂ] H) = 0) (c : ℝ) :
    ¬ RepresentsScalarProduct S ⊤ c := by
  intro hrep
  have hinv : Submodule.map (S : H →ₗ[ℂ] H) ⊤ ≤ ⊤ := le_top
  rcases (representsScalarProduct_iff_eqOn_of_invariant hinv c).mp hrep with ⟨hc, hEq⟩
  have hS : (S : H →ₗ[ℂ] H) = (c : ℂ) • (1 : H →ₗ[ℂ] H) := by
    ext v
    exact hEq v trivial
  have htr' := congrArg (LinearMap.trace ℂ H) hS
  rw [htr, map_smul, LinearMap.trace_one, smul_eq_mul] at htr'
  have hdim : (Module.finrank ℂ H : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hdim htr'.symm

/-- Proper-subspace realization witness (`tracedynamics.tex:1194-1196`): on
`EuclideanSpace ℂ (Fin 2)`, `S = diag(1, -1)` is self-adjoint and traceless, represents the scalar
product with `c = 1` on the proper subspace `ℂ ∙ e₀`, and fails on `⊤`. -/
theorem trace_zero_proper_subspace_witness :
    ∃ (S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (Hf : Submodule ℂ (EuclideanSpace ℂ (Fin 2))),
      IsSelfAdjoint S ∧
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
        (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) = 0 ∧
      RepresentsScalarProduct S Hf 1 ∧
      Hf < ⊤ ∧
      ∀ c : ℝ, ¬ RepresentsScalarProduct S ⊤ c := by
  let Slin : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v ↦ WithLp.toLp 2 ![v 0, -v 1]
      map_add' := fun u v ↦ by
        ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun a v ↦ by
        ext i; fin_cases i <;> simp [mul_neg] }
  let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LinearMap.toContinuousLinearMap Slin
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℂ 1
  let Hf : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := ℂ ∙ e₀
  have hS_sa : IsSelfAdjoint S := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v
    simp only [ContinuousLinearMap.coe_coe, S, Slin, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg]
    ring
  have htr : LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))
      (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) = 0 := by
    let b := (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Fin.sum_univ_two,
      Matrix.diag_apply, Matrix.diag_apply]
    have h0 : LinearMap.toMatrix b b
        (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) 0 0 = 1 := by
      rw [LinearMap.toMatrix_apply]
      change (EuclideanSpace.basisFun (Fin 2) ℂ).repr (S e₀) 0 = 1
      rw [(EuclideanSpace.basisFun (Fin 2) ℂ).repr_apply_apply]
      simp [S, Slin, e₀, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    have h1 : LinearMap.toMatrix b b
        (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) 1 1 = -1 := by
      rw [LinearMap.toMatrix_apply]
      change (EuclideanSpace.basisFun (Fin 2) ℂ).repr (S e₁) 1 = -1
      rw [(EuclideanSpace.basisFun (Fin 2) ℂ).repr_apply_apply]
      simp [S, Slin, e₁, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    rw [h0, h1, add_neg_cancel]
  have he₀_0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.basisFun_apply]
  have he₀_1 : e₀ 1 = 0 := by simp [e₀, EuclideanSpace.basisFun_apply]
  have hS_e₀ : S e₀ = e₀ := by
    ext i; fin_cases i <;> simp [S, Slin, he₀_0, he₀_1]
  have hrep : RepresentsScalarProduct S Hf 1 := by
    refine representsScalarProduct_of_eqOn (fun v hv ↦ ?_) one_pos
    rcases Submodule.mem_span_singleton.mp hv with ⟨a, rfl⟩
    simp [map_smul, hS_e₀]
  have hlt : Hf < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have he₁_mem : e₁ ∈ Hf := htop ▸ trivial
    rcases Submodule.mem_span_singleton.mp he₁_mem with ⟨a, ha⟩
    have h1 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1) ha
    have he₁_1 : e₁ 1 = 1 := by simp [e₁, EuclideanSpace.basisFun_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, he₀_1, he₁_1, mul_zero] at h1
    exact one_ne_zero h1.symm
  exact ⟨S, Hf, hS_sa, htr, hrep, hlt,
    not_representsScalarProduct_top_of_trace_eq_zero htr⟩

end FiniteDimensionalObstructions

end Papers.arxiv_2603_05018

end
