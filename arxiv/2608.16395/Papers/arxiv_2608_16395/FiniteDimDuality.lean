module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.OrderUnitAndOperatorSystem
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Finite-Dimensional Dual Operator Systems

Formalization of Section 3.1 (`duality.tex` lines 434–449) from Markus Dannemüller and Tim Netzer,
*Operator Systems in Duality* (`arXiv:2608.16395`):
- **Section 3.1** (lines 434–449): every finite-dimensional operator system `C` on `V` admits a
  dual operator system on `Module.Dual ℝ V` with levelwise dual cones `D_m = C_m^\vee` and an
  interior point of `D_1` as order unit (`exists_operatorSystemDuality_of_finiteDimensional`).

## Main declarations

- `Papers.arxiv_2608_16395.herUnitEquivOne`,
  `Papers.arxiv_2608_16395.OperatorSystem.levelOneAOUS`: level-1 order-unit space extraction.
- `Papers.arxiv_2608_16395.isClosed_cone_piFin`,
  `Papers.arxiv_2608_16395.isConicPairing_dual_of_finiteDimensional`: finite-dimensional
  closedness and conic duality of levelwise dual cones.
- `Papers.arxiv_2608_16395.exists_strictlyPositive_dual_of_finiteDimensional`,
  `Papers.arxiv_2608_16395.isOrderUnit_dual_levelOne_of_strictlyPositive`: strict positivity and
  order-unit existence in `D_1`.
- `Papers.arxiv_2608_16395.dualOperatorSystemFiniteDim`,
  `Papers.arxiv_2608_16395.exists_operatorSystemDuality_of_finiteDimensional`: finite-dimensional
  dual operator systems (Section 3.1).

## Source correspondence

- `duality.tex`, Section 3.1 (lines 434–449).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Function MeasureTheory Set TensorProduct

namespace Papers.arxiv_2608_16395

local instance instCStarMatrixCFCReal (n : Type*) [Fintype n] [DecidableEq n]
    (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    ContinuousFunctionalCalculus ℝ (CStarMatrix n n A) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

theorem selfAdjoint_add_norm_add_one_nonneg {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (x : selfAdjoint B) :
    (0 : B) ≤ (‖(x : B)‖ + 1) • (1 : B) + (x : B) := by
  have hle := x.2.neg.le_algebraMap_norm_self
  rw [norm_neg, Algebra.algebraMap_eq_smul_one] at hle
  have hle' := add_le_add_right hle (x : B)
  rw [add_neg_cancel, add_comm] at hle'
  rw [show (‖(x : B)‖ + 1) • (1 : B) + (x : B) = (‖(x : B)‖ • (1 : B) + (x : B)) + 1 by
    rw [add_smul, one_smul]; abel]
  exact add_nonneg hle' zero_le_one

private lemma selfAdjoint_norm_add_one_sub_nonneg {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (x : selfAdjoint B) :
    (0 : B) ≤ (‖(x : B)‖ + 1) • (1 : B) - (x : B) := by
  simpa [sub_eq_add_neg] using selfAdjoint_add_norm_add_one_nonneg (-x)

section FiniteDimensionalDual

private theorem finiteDimensional_herMat' (m : ℕ) : FiniteDimensional ℝ (HerMat m) := by
  let e : Matrix (Fin m) (Fin m) ℂ ≃ₗ[ℝ] (Fin m → Fin m → ℝ × ℝ) :=
    LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.piCongrRight fun _ ↦ Complex.equivRealProdLm
  have : FiniteDimensional ℝ (Matrix (Fin m) (Fin m) ℂ) := e.symm.finiteDimensional
  exact FiniteDimensional.of_injective
    ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      HerMat m →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ) Subtype.val_injective

private lemma herMatOne_eq_smul_one (A : HerMat 1) :
    A = (((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re) • (1 : HerMat 1) := by
  apply Subtype.ext; ext i j; fin_cases i; fin_cases j
  have hstar : star ((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0) = (A : Matrix (Fin 1) (Fin 1) ℂ) 0 0 := by
    simpa [Matrix.star_apply] using congrFun (congrFun A.2.star_eq 0) 0
  have him : ((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0).im = 0 := by
    have h1 := congrArg Complex.im hstar; simp only [Complex.star_def, Complex.conj_im] at h1
    linarith
  simp only [selfAdjoint.val_smul, selfAdjoint.val_one, Matrix.smul_apply,
    Matrix.one_apply_eq, Complex.real_smul, mul_one]
  exact Complex.ext rfl (by simp [him])

/-- Canonical linear isomorphism identifying `V` with `HerSpace 1 V` via `v ↦ 1 ⊗ v`. -/
def herUnitEquivOne (V : Type*) [AddCommGroup V] [Module ℝ V] : V ≃ₗ[ℝ] HerSpace 1 V where
  toFun := herUnit 1
  map_add' u v := TensorProduct.tmul_add (1 : HerMat 1) u v
  map_smul' r v := TensorProduct.tmul_smul r (1 : HerMat 1) v
  invFun := (TensorProduct.lift
      { toFun := fun A ↦
          { toFun := fun v ↦ ((A : Matrix (Fin 1) (Fin 1) ℂ) 0 0).re • v
            map_add' := fun _ _ ↦ smul_add _ _ _
            map_smul' := fun _ _ ↦ by simp [smul_smul, mul_comm] }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [add_smul]
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [smul_smul] } :
    HerSpace 1 V →ₗ[ℝ] V)
  left_inv v := by simp [herUnit_def]
  right_inv z := by
    induction z using TensorProduct.inductionOn with
    | tmul A v =>
      simp only [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, herUnit_def]
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', ← herMatOne_eq_smul_one A]
    | add _ _ hx hy =>
      simp only [map_add]; rw [herUnit_def, TensorProduct.tmul_add]; exact congrArg₂ (· + ·) hx hy

@[simp, grind =] theorem herUnitEquivOne_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : V) :
    herUnitEquivOne V v = herUnit 1 v := rfl

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

@[simp, grind =] theorem matrixDualPairing_one_herUnit {W : Type*} [AddCommGroup W] [Module ℝ W]
    (B : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) (v : V) (w : W) :
    matrixDualPairing B 1 (herUnit 1 v) (herUnit 1 w) = B v w := by
  simp [herUnit_def, matrixDualPairing_tmul, herTracePairing_apply]

/-- Level-1 order-unit space structure on `V` extracted from an operator system `C`. -/
def OperatorSystem.levelOneAOUS (C : OperatorSystem V) : ArchimedeanOrderUnitSpace V where
  cone := (C.cone 1).comap (herUnitEquivOne V).toLinearMap
  unit := C.unit
  unit_mem := by
    change herUnit 1 C.unit ∈ C.cone 1; rw [← C.aous_unit, ← C.aous_cone]; exact (C.aous 1).unit_mem
  salient v hv hnegv := by
    apply (herUnitEquivOne V).injective; rw [map_zero]
    exact (C.aous 1).salient _ (by rw [C.aous_cone]; exact hv)
      (by rw [← map_neg, C.aous_cone]; exact hnegv)
  orderUnit v := by
    obtain ⟨r, hr, hrv⟩ := (C.aous 1).orderUnit (herUnitEquivOne V v)
    refine ⟨r, hr, ?_⟩; change herUnitEquivOne V (r • C.unit + v) ∈ C.cone 1
    rw [map_add, map_smul, herUnitEquivOne_apply, ← C.aous_unit, ← C.aous_cone]; exact hrv
  archimedean v hv := by
    change herUnitEquivOne V v ∈ C.cone 1; rw [← C.aous_cone]
    refine (C.aous 1).archimedean _ fun ε hε ↦ ?_
    have h := hv ε hε; change herUnitEquivOne V (ε • C.unit + v) ∈ C.cone 1 at h
    rwa [map_add, map_smul, herUnitEquivOne_apply, ← C.aous_unit, ← C.aous_cone] at h

/-- Closedness of the image of an Archimedean order-unit cone in `Fin d → ℝ`. -/
theorem isClosed_cone_piFin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : ArchimedeanOrderUnitSpace E) {d : ℕ} (e : E ≃ₗ[ℝ] (Fin d → ℝ)) :
    IsClosed (X := Fin d → ℝ) ((A.cone.comap e.symm.toLinearMap : PointedCone ℝ (Fin d → ℝ)) :
      Set (Fin d → ℝ)) := by
  let K : PointedCone ℝ (Fin d → ℝ) := A.cone.comap e.symm.toLinearMap
  have heu : e A.unit ∈ K := by change e.symm (e A.unit) ∈ A.cone; simpa using A.unit_mem
  have hbasis : ∀ i : Fin d, ∃ r : ℝ, 0 < r ∧
      r • e A.unit + Pi.single i 1 ∈ K ∧ r • e A.unit - Pi.single i 1 ∈ K := fun i ↦ by
    obtain ⟨r, hr, h1, h2⟩ := A.exists_pos_smul_unit_add_sub_mem (e.symm (Pi.single i 1))
    exact ⟨r, hr, by change e.symm _ ∈ A.cone; simpa [map_add, map_smul] using h1,
      by change e.symm _ ∈ A.cone; simpa [map_sub, map_smul] using h2⟩
  choose r hr_pos hr_add hr_sub using hbasis
  let R : ℝ := ∑ i : Fin d, r i
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ (hr_pos i).le
  have hbound : ∀ y : Fin d → ℝ, (‖y‖ * R) • e A.unit - y ∈ K := fun y ↦ by
    have hsum_mem : ∑ i : Fin d, ((‖y‖ * r i) • e A.unit - y i • Pi.single i 1) ∈ K := by
      refine sum_mem fun i _ ↦ ?_
      rcases le_or_gt 0 (y i) with hyi | hyi
      · have hyi_le : y i ≤ ‖y‖ := by
          rw [← abs_of_nonneg hyi, ← Real.norm_eq_abs]; exact norm_le_pi_norm y i
        rw [show (‖y‖ * r i) • e A.unit - y i • Pi.single i 1 =
          y i • (r i • e A.unit - Pi.single i 1) + ((‖y‖ - y i) * r i) • e A.unit by
            rw [smul_sub, smul_smul, sub_mul, sub_smul]; abel]
        exact K.add_mem (K.smul_mem hyi (hr_sub i))
          (K.smul_mem (mul_nonneg (sub_nonneg.mpr hyi_le) (hr_pos i).le) heu)
      · have habs_le : -y i ≤ ‖y‖ := by
          rw [← abs_of_neg hyi, ← Real.norm_eq_abs]; exact norm_le_pi_norm y i
        rw [show (‖y‖ * r i) • e A.unit - y i • Pi.single i 1 =
          (-y i) • (r i • e A.unit + Pi.single i 1) + ((‖y‖ - (-y i)) * r i) • e A.unit by
            rw [smul_add, smul_smul, neg_smul, sub_mul, sub_smul]; abel]
        exact K.add_mem (K.smul_mem (neg_nonneg.mpr hyi.le) (hr_add i))
          (K.smul_mem (mul_nonneg (sub_nonneg.mpr habs_le) (hr_pos i).le) heu)
    rwa [Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum,
      ← pi_eq_sum_univ' y] at hsum_mem
  rw [← isSeqClosed_iff_isClosed]; intro u l hu hlim; change e.symm l ∈ A.cone
  refine A.archimedean (e.symm l) fun ε hε ↦ ?_
  have hR1 : 0 < R + 1 := by linarith
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hlim (ε / (R + 1)) (div_pos hε hR1)
  have hdist : ‖u n - l‖ < ε / (R + 1) := by simpa [dist_eq_norm] using hn n le_rfl
  have hmul_le : ‖u n - l‖ * R ≤ ε := (mul_le_mul_of_nonneg_right hdist.le hR_nonneg).trans
      ((mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le hR1.le)).trans_eq
        (div_mul_cancel₀ _ hR1.ne'))
  have h2 : ε • e A.unit + l ∈ K := by
    rw [show ε • e A.unit + l = u n + (((‖u n - l‖ * R) • e A.unit - (u n - l)) +
      (ε - ‖u n - l‖ * R) • e A.unit) by rw [sub_smul]; abel]
    exact K.add_mem (hu n) (K.add_mem (hbound (u n - l)) (K.smul_mem (sub_nonneg.mpr hmul_le) heu))
  change e.symm (ε • e A.unit + l) ∈ A.cone at h2; simpa [map_add, map_smul] using h2

private theorem isConicPairing_dual_of_aous_basis {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} (hB : IsDualPair B)
    (A : ArchimedeanOrderUnitSpace E) {d : ℕ} (b : Module.Basis (Fin d) ℝ E) :
    IsConicPairing B A.cone (PointedCone.dual B (A.cone : Set E)) := by
  have : T2Space (WeakBilin B) := hB.t2Space_left
  let e : (Fin d → ℝ) ≃ₗ[ℝ] WeakBilin B := b.equivFun.symm.trans (toWeakBilin B)
  let S : Set (Fin d → ℝ) :=
    ((A.cone.comap b.equivFun.symm.toLinearMap : PointedCone ℝ (Fin d → ℝ)) : Set (Fin d → ℝ))
  have himg : ((toWeakBilin B) '' (A.cone : Set E)) = e.symm ⁻¹' S := by
    ext w
    simp only [mem_image, mem_preimage, SetLike.mem_coe, PointedCone.mem_comap,
      LinearEquiv.coe_coe, S, e, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
    refine ⟨?_, fun hw ↦ ⟨(toWeakBilin B).symm w, by simpa using hw, by simp⟩⟩
    rintro ⟨a, ha, rfl⟩; simpa using ha
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  have : FiniteDimensional ℝ (WeakBilin B) := Module.Finite.equiv (toWeakBilin B)
  refine (isConicPairing_iff_isClosed hB A.cone _).mpr ⟨rfl, ?_⟩
  rw [himg]
  exact IsClosed.preimage e.symm.toLinearMap.continuous_of_finiteDimensional
    (isClosed_cone_piFin A b.equivFun)

/-- In finite dimensions, `C.cone m` and its dual cone in `HerSpace m (Module.Dual ℝ V)` form a
conic pairing at every matrix level `m`. -/
theorem isConicPairing_dual_of_finiteDimensional [FiniteDimensional ℝ V]
    (C : OperatorSystem V) (m : ℕ) :
    IsConicPairing (matrixDualPairing (Module.Dual.eval ℝ V) m) (C.cone m)
      (PointedCone.dual (matrixDualPairing (Module.Dual.eval ℝ V) m)
        (C.cone m : Set (HerSpace m V))) := by
  have : FiniteDimensional ℝ (HerMat m) := finiteDimensional_herMat' m
  have : FiniteDimensional ℝ (HerSpace m V) := Module.Finite.tensorProduct ℝ (HerMat m) V
  rw [← C.aous_cone m]
  exact isConicPairing_dual_of_aous_basis (isDualPair_matrixDualPairing (isDualPair_eval V) m)
    (C.aous m) (Module.finBasis ℝ (HerSpace m V))

private lemma norm_inv_smul_mem_cone_sphere {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : ArchimedeanOrderUnitSpace E) {d : ℕ} (b : Module.Basis (Fin d) ℝ E)
    {c : E} (hc : c ∈ A.cone) (hc0 : c ≠ 0) :
    (‖b.equivFun c‖⁻¹) • b.equivFun c ∈
      ((A.cone.comap b.equivFun.symm.toLinearMap : PointedCone ℝ (Fin d → ℝ)) : Set (Fin d → ℝ)) ∩
        Metric.sphere (0 : Fin d → ℝ) 1 := by
  have hnorm_pos : 0 < ‖b.equivFun c‖ :=
    norm_pos_iff.mpr fun h ↦ hc0 (b.equivFun.injective (h.trans (map_zero _).symm))
  refine ⟨(A.cone.comap b.equivFun.symm.toLinearMap).smul_mem (inv_nonneg.mpr hnorm_pos.le)
    (by change b.equivFun.symm (b.equivFun c) ∈ A.cone; simpa using hc), ?_⟩
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']

/-- Existence of a strictly positive linear functional on the level-1 cone of a finite-dimensional
operator system (Section 3.1, lines 446–448). -/
theorem exists_strictlyPositive_dual_of_finiteDimensional [FiniteDimensional ℝ V]
    (C : OperatorSystem V) :
    ∃ e_W : Module.Dual ℝ V, (∀ c ∈ C.levelOneAOUS.cone, 0 ≤ e_W c) ∧
      (∀ c ∈ C.levelOneAOUS.cone, c ≠ 0 → 0 < e_W c) := by
  let A₀ := C.levelOneAOUS; let b := Module.finBasis ℝ V; let d := Module.finrank ℝ V
  let coneN : PointedCone ℝ (Fin d → ℝ) := A₀.cone.comap b.equivFun.symm.toLinearMap
  have hcone_closed : IsClosed (X := Fin d → ℝ) (coneN : Set (Fin d → ℝ)) :=
    isClosed_cone_piFin A₀ b.equivFun
  let K : Set (Fin d → ℝ) := (coneN : Set (Fin d → ℝ)) ∩ Metric.sphere (0 : Fin d → ℝ) 1
  have hstep : ∀ v ∈ K, ∃ g : StrongDual ℝ (Fin d → ℝ),
      (∀ c ∈ coneN, 0 ≤ g c) ∧ 0 < g v := fun v ⟨hvC, hvsph⟩ ↦ by
    have hv0 : v ≠ 0 := fun h0 ↦ by simp [h0] at hvsph
    have hnegv : -v ∉ (coneN : Set (Fin d → ℝ)) := fun hneg ↦ hv0 (b.equivFun.symm.injective (by
        rw [map_zero]; exact A₀.salient (b.equivFun.symm v) hvC
          (by change b.equivFun.symm (-v) ∈ A₀.cone at hneg; rwa [map_neg] at hneg)))
    obtain ⟨f, u, hfu, hvu⟩ := geometric_hahn_banach_closed_point coneN.convex hcone_closed hnegv
    have hu_pos : 0 < u := by simpa using hfu 0 coneN.zero_mem
    have hf_nonpos : ∀ c ∈ coneN, f c ≤ 0 := fun c hc ↦ by
      by_contra hpos; push Not at hpos
      have hscale := hfu (((u + 1) / f c) • c)
        (coneN.smul_mem (div_nonneg (by linarith) hpos.le) hc)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hscale; linarith
    refine ⟨-f, fun c hc ↦ by simp only [neg_apply, Left.nonneg_neg_iff]; exact hf_nonpos c hc, ?_⟩
    simp only [neg_apply, neg_pos]; rw [map_neg] at hvu; linarith
  choose g hg_nonneg hg_pos using fun x : K ↦ hstep x.1 x.2
  obtain ⟨s, hs⟩ := ((isCompact_sphere (0 : Fin d → ℝ) 1).inter_left
    hcone_closed).elim_finite_subcover
    (fun x : K ↦ {v | 0 < g x v}) (fun x ↦ isOpen_lt continuous_const (g x).continuous)
    (fun v hv ↦ Set.mem_iUnion.mpr ⟨⟨v, hv⟩, hg_pos ⟨v, hv⟩⟩)
  let e_W : Module.Dual ℝ V :=
    (∑ x ∈ s, (g x : Module.Dual ℝ (Fin d → ℝ))).comp b.equivFun.toLinearMap
  refine ⟨e_W, fun c hc ↦ ?_, fun c hc hc0 ↦ ?_⟩
  · dsimp [e_W]; simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe]
    exact Finset.sum_nonneg fun x _ ↦ hg_nonneg x (b.equivFun c)
      (by change b.equivFun.symm (b.equivFun c) ∈ A₀.cone; simpa using hc)
  · let cN : Fin d → ℝ := b.equivFun c
    have hnorm_pos : 0 < ‖cN‖ :=
      norm_pos_iff.mpr fun h ↦ hc0 (b.equivFun.injective (h.trans (map_zero _).symm))
    have hunit_mem : (‖cN‖⁻¹) • cN ∈ K := norm_inv_smul_mem_cone_sphere A₀ b hc hc0
    obtain ⟨x, hxs, hxu⟩ := Set.mem_iUnion₂.mp (hs hunit_mem)
    have hpos_unit : 0 < (∑ y ∈ s, (g y : Module.Dual ℝ (Fin d → ℝ))) ((‖cN‖⁻¹) • cN) := by
      simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe]
      exact Finset.sum_pos' (fun y _ ↦ hg_nonneg y _ hunit_mem.1) ⟨x, hxs, hxu⟩
    rw [map_smul, smul_eq_mul] at hpos_unit
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hnorm_pos)).mp hpos_unit

/-- A strictly positive functional on the level-1 cone of a finite-dimensional operator system
is an order unit for the dual cone at level 1. -/
theorem isOrderUnit_dual_levelOne_of_strictlyPositive [FiniteDimensional ℝ V]
    (C : OperatorSystem V) {e_W : Module.Dual ℝ V}
    (he_nonneg : ∀ c ∈ C.levelOneAOUS.cone, 0 ≤ e_W c)
    (he_pos : ∀ c ∈ C.levelOneAOUS.cone, c ≠ 0 → 0 < e_W c) :
    IsOrderUnit (PointedCone.dual (Module.Dual.eval ℝ V) (C.levelOneAOUS.cone : Set V)) e_W := by
  let A₀ := C.levelOneAOUS; let b := Module.finBasis ℝ V; let d := Module.finrank ℝ V
  let coneN : PointedCone ℝ (Fin d → ℝ) := A₀.cone.comap b.equivFun.symm.toLinearMap
  let K : Set (Fin d → ℝ) := (coneN : Set (Fin d → ℝ)) ∩ Metric.sphere (0 : Fin d → ℝ) 1
  refine ⟨fun c hc ↦ he_nonneg c hc, fun w ↦ ?_⟩
  by_cases hKne : K.Nonempty
  · have hK_compact : IsCompact K :=
      (isCompact_sphere (0 : Fin d → ℝ) 1).inter_left (isClosed_cone_piFin A₀ b.equivFun)
    let eN : (Fin d → ℝ) →ₗ[ℝ] ℝ := e_W.comp b.equivFun.symm.toLinearMap
    let wN : (Fin d → ℝ) →ₗ[ℝ] ℝ := w.comp b.equivFun.symm.toLinearMap
    obtain ⟨v_min, hv_minK, hv_min⟩ := hK_compact.exists_isMinOn hKne
      (LinearMap.continuous_of_finiteDimensional eN).continuousOn
    obtain ⟨v_max, _, hv_max⟩ := hK_compact.exists_isMaxOn hKne
      (continuous_abs.comp (LinearMap.continuous_of_finiteDimensional wN)).continuousOn
    have hm_pos : 0 < eN v_min := he_pos (b.equivFun.symm v_min) hv_minK.1 fun h0 ↦ by
      have hs := hv_minK.2; simp [b.equivFun.symm.injective (h0.trans (map_zero _).symm)] at hs
    let r : ℝ := (|wN v_max| + 1) / eN v_min
    refine ⟨r, div_pos (by positivity) hm_pos, fun c hc ↦ ?_⟩
    change 0 ≤ (r • e_W + w) c; simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hc0 : c = 0
    · simp [hc0]
    · let cN : Fin d → ℝ := b.equivFun c
      have hnorm_pos : 0 < ‖cN‖ :=
        norm_pos_iff.mpr fun h ↦ hc0 (b.equivFun.injective (h.trans (map_zero _).symm))
      let u : Fin d → ℝ := (‖cN‖⁻¹) • cN
      have huK : u ∈ K := norm_inv_smul_mem_cone_sphere A₀ b hc hc0
      have h3 : -|wN v_max| ≤ wN u := le_trans (neg_le_neg (hv_max huK)) (neg_abs_le (wN u))
      have h4 : |wN v_max| + 1 ≤ r * eN u := by
        calc |wN v_max| + 1 = r * eN v_min := by dsimp [r]; rw [div_mul_cancel₀ _ hm_pos.ne']
          _ ≤ r * eN u := mul_le_mul_of_nonneg_left (hv_min huK) (div_nonneg (by positivity)
            hm_pos.le)
      have hcu : cN = ‖cN‖ • u := by
        dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      have hec : e_W c = ‖cN‖ * eN u := by
        rw [← smul_eq_mul, ← map_smul, ← hcu]; exact congrArg e_W (b.equivFun.symm_apply_apply
          c).symm
      have hwc : w c = ‖cN‖ * wN u := by
        rw [← smul_eq_mul, ← map_smul, ← hcu]; exact congrArg w (b.equivFun.symm_apply_apply c).symm
      rw [hec, hwc, show r * (‖cN‖ * eN u) + ‖cN‖ * wN u = ‖cN‖ * (r * eN u + wN u) by ring]
      exact mul_nonneg hnorm_pos.le (by linarith)
  · refine ⟨1, zero_lt_one, fun c hc ↦ ?_⟩
    by_cases hc0 : c = 0
    · simp [hc0]
    · exact absurd ⟨_, norm_inv_smul_mem_cone_sphere A₀ b hc hc0⟩ hKne

/-- Every positive complex `m × m` matrix tensored with an element of the level-1 dual cone
belongs to the level-`m` dual cone `C_m^\vee`. -/
theorem psd_tmul_mem_dual_cone (C : OperatorSystem V) {m : ℕ} (P : HerMat m)
    (hP : (0 : CStarMatrix (Fin m) (Fin m) ℂ) ≤ CStarMatrix.ofMatrix (P : Matrix (Fin m) (Fin m) ℂ))
    {ψ : Module.Dual ℝ V}
    (hψ : ψ ∈ PointedCone.dual (Module.Dual.eval ℝ V) (C.levelOneAOUS.cone : Set V)) :
    P ⊗ₜ[ℝ] ψ ∈ PointedCone.dual (matrixDualPairing (Module.Dual.eval ℝ V) m)
      (C.cone m : Set (HerSpace m V)) := by
  intro a ha; change 0 ≤ matrixDualPairing (Module.Dual.eval ℝ V) m a (P ⊗ₜ[ℝ] ψ)
  obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP
  have hPeq : P =
      ∑ i : Fin m, conjHerMat (Matrix.of fun (_ : Fin 1) (r : Fin m) ↦ R i r) (1 : HerMat 1) := by
    apply Subtype.ext; ext r s
    have hrs := congrFun (congrFun hR r) s
    push_cast
    simp only [coe_conjHerMat, selfAdjoint.val_one, Matrix.mul_one, Matrix.sum_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Finset.univ_unique,
      Finset.sum_singleton, CStarMatrix.ofMatrix_apply] at hrs ⊢
    rw [hrs]; rfl
  rw [hPeq, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let row_i : Matrix (Fin 1) (Fin m) ℂ := Matrix.of fun (_ : Fin 1) (r : Fin m) ↦ R i r
  have hcol : conjHerMat row_i (1 : HerMat 1) ⊗ₜ[ℝ] ψ =
      conjHerSpace (Module.Dual ℝ V) (row_iᴴ)ᴴ (herUnit 1 ψ) := by
    rw [Matrix.conjTranspose_conjTranspose]; rfl
  rw [hcol, ← matrixDualPairing_conjHerSpace]
  have hconj_mem : conjHerSpace V row_iᴴ a ∈ C.cone 1 := C.conj_mem row_iᴴ ha
  have heq1 : conjHerSpace V row_iᴴ a =
      herUnitEquivOne V ((herUnitEquivOne V).symm (conjHerSpace V row_iᴴ a)) :=
    ((herUnitEquivOne V).apply_symm_apply _).symm
  rw [heq1, herUnitEquivOne_apply, matrixDualPairing_one_herUnit]
  exact hψ (by
    change herUnitEquivOne V ((herUnitEquivOne V).symm (conjHerSpace V row_iᴴ a)) ∈ C.cone 1
    rw [← heq1]; exact hconj_mem)

/-- Construct the dual operator system on `Module.Dual ℝ V` for a finite-dimensional operator
system `C` and an order unit `e_W` of the level-1 dual cone (Section 3.1, lines 436–449). -/
def dualOperatorSystemFiniteDim [FiniteDimensional ℝ V] (C : OperatorSystem V)
    (e_W : Module.Dual ℝ V) (he_W : IsOrderUnit
      (PointedCone.dual (Module.Dual.eval ℝ V) (C.levelOneAOUS.cone : Set V)) e_W) :
    OperatorSystem (Module.Dual ℝ V) where
  cone m := PointedCone.dual (matrixDualPairing (Module.Dual.eval ℝ V) m)
    (C.cone m : Set (HerSpace m V))
  unit := e_W
  aous m :=
    let B := Module.Dual.eval ℝ V
    { cone := PointedCone.dual (matrixDualPairing B m) (C.cone m : Set (HerSpace m V))
      unit := herUnit m e_W
      unit_mem := psd_tmul_mem_dual_cone C (1 : HerMat m) zero_le_one he_W.1
      salient := salient_of_isConicPairing_of_orderUnit
        (isDualPair_matrixDualPairing (isDualPair_eval V) m)
        (isConicPairing_dual_of_finiteDimensional C m)
        (e := (C.aous m).unit) ⟨by rw [← C.aous_cone]; exact (C.aous m).unit_mem,
          fun x ↦ by rw [← C.aous_cone]; exact (C.aous m).orderUnit x⟩
      orderUnit := fun y ↦ by
        induction y using TensorProduct.inductionOn with
        | tmul M w =>
          obtain ⟨r, hr, hrw⟩ := he_W.2 w; obtain ⟨r', hr', hr'w⟩ := he_W.2 (-w)
          set r₀ := max r r'; have hr₀ : 0 < r₀ := lt_max_of_lt_left hr
          have hw_plus : r₀ • e_W + w ∈ PointedCone.dual B (C.levelOneAOUS.cone : Set V) := by
            rw [show r₀ • e_W + w = (r • e_W + w) + (r₀ - r) • e_W by ext v; simp [sub_mul]; ring]
            exact (PointedCone.dual B _).add_mem hrw
              ((PointedCone.dual B _).smul_mem (sub_nonneg.mpr (le_max_left r r')) he_W.1)
          have hw_minus : r₀ • e_W - w ∈ PointedCone.dual B (C.levelOneAOUS.cone : Set V) := by
            rw [show r₀ • e_W - w = (r' • e_W + (-w)) + (r₀ - r') • e_W by
              ext v; simp [sub_mul]; ring]
            exact (PointedCone.dual B _).add_mem hr'w
              ((PointedCone.dual B _).smul_mem (sub_nonneg.mpr (le_max_right r r')) he_W.1)
          let Mc : CStarMatrix (Fin m) (Fin m) ℂ := CStarMatrix.ofMatrix (M : Matrix _ _ ℂ)
          set s₀ : ℝ := ‖Mc‖ + 1
          have hM_plus : (0 : CStarMatrix (Fin m) (Fin m) ℂ) ≤
              CStarMatrix.ofMatrix ((s₀ • (1 : HerMat m) + M : HerMat m) : Matrix _ _ ℂ) := by
            rw [show CStarMatrix.ofMatrix ((s₀ • (1 : HerMat m) + M : HerMat m) : Matrix _ _ ℂ) =
              s₀ • (1 : CStarMatrix (Fin m) (Fin m) ℂ) + Mc by
              ext i j; simp [Mc, CStarMatrix.ofMatrix_apply, CStarMatrix.one_apply,
                Matrix.one_apply]]
            exact selfAdjoint_add_norm_add_one_nonneg (⟨Mc, M.2⟩ :
              selfAdjoint (CStarMatrix (Fin m) (Fin m) ℂ))
          have hM_minus : (0 : CStarMatrix (Fin m) (Fin m) ℂ) ≤
              CStarMatrix.ofMatrix ((s₀ • (1 : HerMat m) - M : HerMat m) : Matrix _ _ ℂ) := by
            rw [show CStarMatrix.ofMatrix ((s₀ • (1 : HerMat m) - M : HerMat m) : Matrix _ _ ℂ) =
              s₀ • (1 : CStarMatrix (Fin m) (Fin m) ℂ) - Mc by
              ext i j; simp [Mc, CStarMatrix.ofMatrix_apply, CStarMatrix.one_apply,
                Matrix.one_apply]]
            exact selfAdjoint_norm_add_one_sub_nonneg (⟨Mc, M.2⟩ :
              selfAdjoint (CStarMatrix (Fin m) (Fin m) ℂ))
          have hhalf := (PointedCone.dual (matrixDualPairing B m) (C.cone m : Set _)).smul_mem
            (by norm_num : (0 : ℝ) ≤ 1 / 2)
            ((PointedCone.dual (matrixDualPairing B m) (C.cone m : Set _)).add_mem
              (psd_tmul_mem_dual_cone C _ hM_plus hw_plus)
              (psd_tmul_mem_dual_cone C _ hM_minus hw_minus))
          refine ⟨s₀ * r₀, mul_pos (by positivity) hr₀, ?_⟩
          have hid : (1 / 2 : ℝ) • ((s₀ • (1 : HerMat m) + M) ⊗ₜ[ℝ] (r₀ • e_W + w) +
                (s₀ • (1 : HerMat m) - M) ⊗ₜ[ℝ] (r₀ • e_W - w)) =
              (s₀ * r₀) • herUnit m e_W + M ⊗ₜ[ℝ] w := by
            rw [herUnit_def]; simp only [TensorProduct.add_tmul, TensorProduct.tmul_add,
              TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.smul_tmul',
              TensorProduct.tmul_smul, smul_add, smul_sub, smul_smul]
            calc ((1 / 2 : ℝ) * (r₀ * s₀)) • (1 : HerMat m) ⊗ₜ[ℝ] e_W +
                  ((1 / 2 : ℝ) * r₀) • M ⊗ₜ[ℝ] e_W +
                  (((1 / 2 : ℝ) * s₀) • (1 : HerMat m) ⊗ₜ[ℝ] w + (1 / 2 : ℝ) • M ⊗ₜ[ℝ] w) +
                  (((1 / 2 : ℝ) * (r₀ * s₀)) • (1 : HerMat m) ⊗ₜ[ℝ] e_W -
                    ((1 / 2 : ℝ) * r₀) • M ⊗ₜ[ℝ] e_W -
                    (((1 / 2 : ℝ) * s₀) • (1 : HerMat m) ⊗ₜ[ℝ] w - (1 / 2 : ℝ) • M ⊗ₜ[ℝ] w))
                = ((1 / 2 : ℝ) * (r₀ * s₀) + (1 / 2 : ℝ) * (r₀ * s₀)) • (1 : HerMat m) ⊗ₜ[ℝ] e_W +
                  ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • (M ⊗ₜ[ℝ] w) := by rw [add_smul, add_smul]; abel
              _ = (s₀ * r₀) • (1 : HerMat m) ⊗ₜ[ℝ] e_W + M ⊗ₜ[ℝ] w := by
                    rw [show (1 / 2 : ℝ) * (r₀ * s₀) + (1 / 2 : ℝ) * (r₀ * s₀) = s₀ * r₀ by ring,
                      show (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 by norm_num, one_smul]
          rwa [← hid]
        | add y₁ y₂ hy₁ hy₂ =>
          obtain ⟨r₁, hr₁, h₁⟩ := hy₁; obtain ⟨r₂, hr₂, h₂⟩ := hy₂
          refine ⟨r₁ + r₂, add_pos hr₁ hr₂, ?_⟩
          rw [show (r₁ + r₂) • herUnit m e_W + (y₁ + y₂) =
            (r₁ • herUnit m e_W + y₁) + (r₂ • herUnit m e_W + y₂) by rw [add_smul]; abel]
          exact (PointedCone.dual (matrixDualPairing B m) (C.cone m : Set _)).add_mem h₁ h₂
      archimedean := fun y hy a ha ↦ by
        change 0 ≤ matrixDualPairing B m a y; by_contra hneg; push Not at hneg
        rcases le_or_gt (matrixDualPairing B m a (herUnit m e_W)) 0 with hle | hgt
        · have h1 := hy 1 zero_lt_one ha
          change 0 ≤ matrixDualPairing B m a ((1 : ℝ) • herUnit m e_W + y) at h1
          rw [map_add, map_smul, one_smul] at h1; linarith
        · let ε := (-matrixDualPairing B m a y) / (2 * matrixDualPairing B m a (herUnit m e_W))
          have h1 := hy ε (div_pos (neg_pos.mpr hneg) (mul_pos two_pos hgt)) ha
          change 0 ≤ matrixDualPairing B m a (ε • herUnit m e_W + y) at h1
          rw [map_add, map_smul, smul_eq_mul] at h1
          have hmul : ε * matrixDualPairing B m a (herUnit m e_W) =
              (-matrixDualPairing B m a y) / 2 := by
            dsimp [ε]; rw [div_mul_eq_mul_div, mul_comm 2, ← div_div, mul_div_cancel_right₀ _
              hgt.ne']
          linarith }
  aous_cone _ := rfl
  aous_unit _ := rfl
  conj_mem {m n} x {b} hb := dual_cone_conj_closed (Module.Dual.eval ℝ V) (fun k ↦ C.cone k)
      (fun {_ _} y {_} hc ↦ C.conj_mem y hc) x hb

/-- **Section 3.1 (lines 434–449)**: every finite-dimensional operator system `C` on `V` admits a
dual operator system `D` on `Module.Dual ℝ V` with `D_m = C_m^\vee` at every matrix level `m`. -/
theorem exists_operatorSystemDuality_of_finiteDimensional [FiniteDimensional ℝ V]
    (C : OperatorSystem V) :
    ∃ D : OperatorSystem (Module.Dual ℝ V),
      (∀ m : ℕ, D.cone m = PointedCone.dual (matrixDualPairing (Module.Dual.eval ℝ V) m)
        (C.cone m : Set (HerSpace m V))) ∧
      Nonempty (OperatorSystemDuality C D) := by
  obtain ⟨e_W, he_nonneg, he_pos⟩ := exists_strictlyPositive_dual_of_finiteDimensional C
  exact ⟨dualOperatorSystemFiniteDim C e_W
      (isOrderUnit_dual_levelOne_of_strictlyPositive C he_nonneg he_pos),
    fun _ ↦ rfl,
    ⟨OperatorSystemDuality.mk (Module.Dual.eval ℝ V) (isDualPair_eval V)
      (isConicPairing_dual_of_finiteDimensional C)⟩⟩

end FiniteDimensionalDual

end Papers.arxiv_2608_16395

