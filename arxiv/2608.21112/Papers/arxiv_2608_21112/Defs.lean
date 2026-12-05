module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Friedland, Assaf Naor, Pierre Youssef,
   "On the Banach--Mazur radius of $\ell_\infty^n$", arXiv:2608.21112,
   https://arxiv.org/abs/2608.21112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import PaperLib.Analysis.BanachLocalTheory.BanachMazur
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import TauCeti.Analysis.InnerProductSpace.JohnEllipsoid
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Analysis.Normed.Module.BanachMazur

/-!
# Core Definitions for the Banach–Mazur Radius of $\ell_\infty^n$

This module introduces the Banach–Mazur radius $\mathscr{R}_{\mathrm{BM}}(\mathbf{Z})$, establishes
its basic properties (including finite-dimensional duality
$\mathscr{R}_{\mathrm{BM}}(\mathbf{Z}) = \mathscr{R}_{\mathrm{BM}}(\mathbf{Z}^*)$ and
$\mathscr{R}_{\mathrm{BM}}(\ell_\infty^n) = \mathscr{R}_{\mathrm{BM}}(\ell_1^n)$), and defines the
optimization parameters $\gamma_{\mathbf{X}}$, $\tau_{\mathbf{X}}$, $\Sigma_{\mathbf{X}}$,
$\Lambda_{\mathbf{X}}$, and $\kappa_{\mathbf{X}}(t)$ from Friedland, Naor, and Youssef,
*On the Banach--Mazur radius of $\ell_\infty^n$* (`arXiv:2608.21112`).

## Main definitions

* `Papers.arxiv_2608_21112.banachMazurRadius`: the Banach–Mazur radius
  $\mathscr{R}_{\mathrm{BM}}(\mathbf{Z})$.
* `Papers.arxiv_2608_21112.piLpOneEquivStrongDualPiLpTop`: the canonical linear isometry
  equivalence $\ell_1^n \simeq_{\ell i} (\ell_\infty^n)^*$.
* `Papers.arxiv_2608_21112.coordUnitBall`: the unit ball $B_{\mathbf{X}} \subset \mathbb{R}^n$
  in coordinates given by a continuous linear equivalence `e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X`.
* `Papers.arxiv_2608_21112.opNormToL2` and `Papers.arxiv_2608_21112.invSqrtOpNorm`: the
  operator norms $\|A\|_{\mathbf{X} \to \ell_2^n}$ and $\|A^{-1/2}\|_{\mathbf{X} \to \ell_2^n}$.
* `Papers.arxiv_2608_21112.ogParam`: the basis-selection parameter $\gamma_{\mathbf{X}}$.
* `Papers.arxiv_2608_21112.tauParam`, `sigmaSet`, `lambdaSet`, `feasibleSet`, and `kappaParam`:
  the matrix-factorization functional $\tau_{\mathbf{X}}$, the rank-one sets
  $\Sigma_{\mathbf{X}}$ and $\Lambda_{\mathbf{X}}$, the Minkowski sum
  $\Lambda_{\mathbf{X}} + t \mathrm{conv}\,\Sigma_{\mathbf{X}}$, and the relaxation parameter
  $\kappa_{\mathbf{X}}(t)$.
-/

public section

open scoped BigOperators RealInnerProductSpace Matrix
open Set

namespace Papers.arxiv_2608_21112

section BanachMazurRadius

universe u v

/-- The **Banach–Mazur radius** $\mathscr{R}_{\mathrm{BM}}(\mathbf{Z})$ of a real normed space
`Z`: the supremum of `TauCeti.banachMazurDist ℝ Z X` over all real normed spaces `X` continuously
linearly isomorphic to `Z`. -/
noncomputable def banachMazurRadius (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] : ℝ :=
  sSup {r : ℝ | ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
    Nonempty (X ≃L[ℝ] Z) ∧ r = TauCeti.banachMazurDist ℝ Z X}

/-- Defining formula for `banachMazurRadius`. -/
theorem banachMazurRadius_def (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    banachMazurRadius Z =
      sSup {r : ℝ | ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
        Nonempty (X ≃L[ℝ] Z) ∧ r = TauCeti.banachMazurDist ℝ Z X} := by
  rfl

private structure TransportSpace (Z : Type u) where
  val : Z

private theorem exists_isometric_copy_in_universe {Z : Type u} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X ≃L[ℝ] Z) :
    ∃ (Y : Type u) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y),
      Nonempty (X ≃ₗᵢ[ℝ] Y) ∧ Nonempty (Y ≃L[ℝ] Z) := by
  let f : TransportSpace Z ≃ X :=
    { toFun := fun z ↦ e.symm z.val
      invFun := fun x ↦ ⟨e x⟩
      left_inv := fun ⟨z⟩ ↦ by simp
      right_inv := fun x ↦ by simp }
  let instAdd : AddCommGroup (TransportSpace Z) := f.addCommGroup
  let fAdd : TransportSpace Z ≃+ X :=
    { toEquiv := f
      map_add' := fun a b ↦ by
        change f (f.symm (f a + f b)) = f a + f b
        exact f.apply_symm_apply _ }
  let instG : NormedAddCommGroup (TransportSpace Z) :=
    NormedAddCommGroup.induced (TransportSpace Z) X fAdd.toAddMonoidHom f.injective
  let instMod : Module ℝ (TransportSpace Z) := AddEquiv.module ℝ fAdd
  let instS : NormedSpace ℝ (TransportSpace Z) :=
    { norm_smul_le := fun c a ↦ by
        change ‖f (f.symm (c • f a))‖ ≤ ‖c‖ * ‖f a‖
        rw [f.apply_symm_apply, norm_smul] }
  let iso : X ≃ₗᵢ[ℝ] TransportSpace Z :=
    { toFun := f.symm
      invFun := f
      left_inv := f.right_inv
      right_inv := f.left_inv
      map_add' := fun x y ↦ by
        change f.symm (x + y) = f.symm (f (f.symm x) + f (f.symm y))
        simp
      map_smul' := fun c x ↦ by
        change f.symm (c • x) = f.symm (c • f (f.symm x))
        simp
      norm_map' := fun x ↦ by
        change ‖f (f.symm x)‖ = ‖x‖
        simp }
  exact ⟨TransportSpace Z, instG, instS, ⟨iso⟩, ⟨iso.symm.toContinuousLinearEquiv.trans e⟩⟩

/-- Every finite-dimensional real normed space has bounded Banach–Mazur distances to all isomorphic
spaces (bounded above by `d_BM(Z, ℓ₂^n) * √n` via John's theorem). -/
theorem bddAbove_banachMazurDist_set (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] :
    BddAbove {r : ℝ | ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      Nonempty (X ≃L[ℝ] Z) ∧ r = TauCeti.banachMazurDist ℝ Z X} := by
  refine ⟨TauCeti.banachMazurDist ℝ Z (EuclideanSpace ℝ (Fin (Module.finrank ℝ Z))) *
    Real.sqrt (Module.finrank ℝ Z), ?_⟩
  rintro r ⟨X, instG, instS, ⟨e⟩, rfl⟩
  have hfinX : FiniteDimensional ℝ X := e.symm.toLinearEquiv.finiteDimensional
  have hdim : Module.finrank ℝ X = Module.finrank ℝ Z := e.toLinearEquiv.finrank_eq
  have hE : Nonempty (Z ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ Z))) := by
    rw [FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq]
    simp
  have htri := TauCeti.banachMazurDist_triangle (𝕜 := ℝ)
    (E := Z) (F := EuclideanSpace ℝ (Fin (Module.finrank ℝ Z))) (G := X) hE
  have hjohn : TauCeti.banachMazurDist ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ Z))) X ≤
      Real.sqrt (Module.finrank ℝ Z) := by
    rw [TauCeti.banachMazurDist_comm, ← hdim]
    exact TauCeti.banachMazurDist_euclideanSpace_le_sqrt_finrank
  exact htri.trans (mul_le_mul_of_nonneg_left hjohn TauCeti.banachMazurDist_nonneg)

/-- The set of Banach–Mazur distances from `Z` to spaces isomorphic to `Z` is always nonempty. -/
theorem nonempty_banachMazurDist_set (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    {r : ℝ | ∃ (X : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      Nonempty (X ≃L[ℝ] Z) ∧ r = TauCeti.banachMazurDist ℝ Z X}.Nonempty :=
  ⟨TauCeti.banachMazurDist ℝ Z Z, Z, inferInstance, inferInstance,
    ⟨ContinuousLinearEquiv.refl ℝ Z⟩, rfl⟩

/-- The Banach–Mazur radius is nonnegative. -/
theorem banachMazurRadius_nonneg (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    0 ≤ banachMazurRadius Z := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨X, _, _, _, rfl⟩
  exact TauCeti.banachMazurDist_nonneg

/-- For a finite-dimensional real normed space `Z`, every isomorphic space `X` (in any universe)
lies at Banach–Mazur distance at most `banachMazurRadius Z`. -/
theorem banachMazurDist_le_banachMazurRadius {Z : Type u} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (h : Nonempty (X ≃L[ℝ] Z)) :
    TauCeti.banachMazurDist ℝ Z X ≤ banachMazurRadius Z := by
  obtain ⟨e⟩ := h
  obtain ⟨Y, instG, instS, ⟨iso⟩, ⟨cle⟩⟩ := exists_isometric_copy_in_universe e
  rw [iso.banachMazurDist_congr_right]
  exact le_csSup (bddAbove_banachMazurDist_set Z) ⟨Y, instG, instS, ⟨cle⟩, rfl⟩

/-- An upper bound on `d_BM(Z, X)` for every space `X` isomorphic to `Z` yields an upper bound on
`banachMazurRadius Z`. -/
theorem banachMazurRadius_le {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {M : ℝ}
    (hM : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X],
      Nonempty (X ≃L[ℝ] Z) → TauCeti.banachMazurDist ℝ Z X ≤ M) :
    banachMazurRadius Z ≤ M := by
  refine csSup_le (nonempty_banachMazurDist_set Z) ?_
  rintro r ⟨X, _, _, hX, rfl⟩
  exact hM X hX

/-- Isometric finite-dimensional real normed spaces have the same Banach–Mazur radius. -/
theorem banachMazurRadius_congr {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {Z' : Type v} [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    (e : Z ≃ₗᵢ[ℝ] Z') :
    banachMazurRadius Z = banachMazurRadius Z' := by
  have : FiniteDimensional ℝ Z' := e.toLinearEquiv.finiteDimensional
  refine le_antisymm ?_ ?_
  · refine banachMazurRadius_le fun X _ _ ⟨T⟩ ↦ ?_
    rw [e.banachMazurDist_congr_left]
    exact banachMazurDist_le_banachMazurRadius ⟨T.trans e.toContinuousLinearEquiv⟩
  · refine banachMazurRadius_le fun X _ _ ⟨T⟩ ↦ ?_
    rw [e.symm.banachMazurDist_congr_left]
    exact banachMazurDist_le_banachMazurRadius ⟨T.trans e.symm.toContinuousLinearEquiv⟩

/-- The Banach–Mazur radius of a zero-dimensional (subsingleton) space is `0`. -/
theorem banachMazurRadius_eq_zero_of_subsingleton (Z : Type u) [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [Subsingleton Z] :
    banachMazurRadius Z = 0 := by
  refine le_antisymm (banachMazurRadius_le fun X _ _ ⟨T⟩ ↦ ?_) (banachMazurRadius_nonneg Z)
  have hsub : Subsingleton X := T.injective.subsingleton
  calc TauCeti.banachMazurDist ℝ Z X
      ≤ ‖(T.symm : Z →L[ℝ] X)‖ * ‖(T : X →L[ℝ] Z)‖ := TauCeti.banachMazurDist_le T.symm
    _ = 0 := by
      have h1 : (T.symm : Z →L[ℝ] X) = 0 := Subsingleton.elim _ _
      simp [h1]

private theorem surjective_inclusionInDoubleDual_finDim (Z : Type u) [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] :
    Function.Surjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := Z)) := by
  have hfin1 : Module.finrank ℝ (StrongDual ℝ Z) = Module.finrank ℝ Z := by
    rw [(LinearMap.toContinuousLinearMap : (Z →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ Z).symm.finrank_eq,
      Subspace.dual_finrank_eq]
  have hfin2 : Module.finrank ℝ (StrongDual ℝ (StrongDual ℝ Z)) = Module.finrank ℝ Z := by
    rw [(LinearMap.toContinuousLinearMap :
      (StrongDual ℝ Z →ₗ[ℝ] ℝ) ≃ₗ[ℝ] StrongDual ℝ (StrongDual ℝ Z)).symm.finrank_eq,
      Subspace.dual_finrank_eq, hfin1]
  have hinj : Function.Injective (NormedSpace.inclusionInDoubleDualLi ℝ (E := Z)).toLinearMap :=
    (NormedSpace.inclusionInDoubleDualLi ℝ (E := Z)).injective
  exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin2.symm |>.mp hinj

/-- Finite-dimensional duality of the Banach–Mazur radius:
$\mathscr{R}_{\mathrm{BM}}(\mathbf{Z}) = \mathscr{R}_{\mathrm{BM}}(\mathbf{Z}^*)$. -/
theorem banachMazurRadius_strongDual_eq (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] :
    banachMazurRadius Z = banachMazurRadius (StrongDual ℝ Z) := by
  refine le_antisymm ?_ ?_
  · refine banachMazurRadius_le fun X _ _ ⟨T⟩ ↦ ?_
    have : FiniteDimensional ℝ X := T.symm.toLinearEquiv.finiteDimensional
    rw [← TauCeti.banachMazurDist_strongDual_eq (𝕜 := ℝ) (E := Z) (F := X)]
    exact banachMazurDist_le_banachMazurRadius ⟨T.symm.strongDualEquiv⟩
  · refine banachMazurRadius_le fun Y _ _ ⟨S⟩ ↦ ?_
    have : FiniteDimensional ℝ Y := S.symm.toLinearEquiv.finiteDimensional
    have h1 : TauCeti.banachMazurDist ℝ (StrongDual ℝ Z) Y =
        TauCeti.banachMazurDist ℝ (StrongDual ℝ (StrongDual ℝ Z)) (StrongDual ℝ Y) :=
      (TauCeti.banachMazurDist_strongDual_eq (𝕜 := ℝ) (E := StrongDual ℝ Z) (F := Y)).symm
    have hEval : Z ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ Z) :=
      LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ (E := Z))
        (surjective_inclusionInDoubleDual_finDim Z)
    rw [h1, ← hEval.banachMazurDist_congr_left]
    exact banachMazurDist_le_banachMazurRadius
      ⟨S.symm.strongDualEquiv.trans hEval.symm.toContinuousLinearEquiv⟩

end BanachMazurRadius

section PiLpDuality

/-- The linear map pairing `a ∈ ℓ₁^n` with `x ∈ ℓ_∞^n` via `∑ i, a i * x i`. -/
noncomputable def piLpOneToStrongDualPiLpTop (n : ℕ) :
    PiLp 1 (fun _ : Fin n ↦ ℝ) →ₗ[ℝ] StrongDual ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) where
  toFun a :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ ∑ i : Fin n, a i * x i
        map_add' := fun x y ↦ by
          simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp [Finset.mul_sum, mul_left_comm] }
  map_add' a b := by
    ext x
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    ext x
    simp [Finset.mul_sum, mul_assoc]

@[simp]
theorem piLpOneToStrongDualPiLpTop_apply (n : ℕ) (a : PiLp 1 (fun _ : Fin n ↦ ℝ))
    (x : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    piLpOneToStrongDualPiLpTop n a x = ∑ i : Fin n, a i * x i := by
  rfl

private theorem norm_piLpOneToStrongDualPiLpTop (n : ℕ) (a : PiLp 1 (fun _ : Fin n ↦ ℝ)) :
    ‖piLpOneToStrongDualPiLpTop n a‖ = ‖a‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun x ↦ ?_
    simp only [piLpOneToStrongDualPiLpTop_apply, Real.norm_eq_abs]
    calc |∑ i : Fin n, a i * x i|
        ≤ ∑ i : Fin n, |a i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |a i| * |x i| := by simp [abs_mul]
      _ ≤ ∑ i : Fin n, |a i| * ‖x‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (abs_nonneg _)
      _ = (∑ i : Fin n, |a i|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ = ‖a‖ * ‖x‖ := by
          rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
          simp
  · let x : PiLp ⊤ (fun _ : Fin n ↦ ℝ) := WithLp.toLp ⊤ (fun i ↦ if 0 ≤ a i then 1 else -1)
    have hx : ‖x‖ ≤ 1 := by
      rw [PiLp.norm_eq_ciSup]
      refine Real.iSup_le (fun i ↦ ?_) zero_le_one
      change |if 0 ≤ a i then (1 : ℝ) else -1| ≤ 1
      split_ifs <;> norm_num
    have heval : piLpOneToStrongDualPiLpTop n a x = ‖a‖ := by
      rw [piLpOneToStrongDualPiLpTop_apply,
        PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
      simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs, one_div, inv_one]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change a i * (if 0 ≤ a i then 1 else -1) = |a i|
      split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    calc ‖a‖ = ‖piLpOneToStrongDualPiLpTop n a x‖ := by
          rw [Real.norm_eq_abs, heval, abs_of_nonneg (norm_nonneg a)]
      _ ≤ ‖piLpOneToStrongDualPiLpTop n a‖ * ‖x‖ :=
          ContinuousLinearMap.le_opNorm _ x
      _ ≤ ‖piLpOneToStrongDualPiLpTop n a‖ * 1 :=
          mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖piLpOneToStrongDualPiLpTop n a‖ := mul_one _

/-- Canonical linear isometry equivalence $\ell_1^n \simeq_{\ell i} (\ell_\infty^n)^*$. -/
noncomputable def piLpOneEquivStrongDualPiLpTop (n : ℕ) :
    PiLp 1 (fun _ : Fin n ↦ ℝ) ≃ₗᵢ[ℝ] StrongDual ℝ (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :=
  { toLinearEquiv := LinearEquiv.ofBijective (piLpOneToStrongDualPiLpTop n)
      ⟨fun a b hab ↦ by
          ext i
          have h := congr_arg (fun f ↦ f (PiLp.single ⊤ i (1 : ℝ))) hab
          simpa [PiLp.single_apply] using h,
       fun φ ↦ by
          refine ⟨WithLp.toLp 1 (fun i ↦ φ (PiLp.single ⊤ i (1 : ℝ))), ?_⟩
          ext x
          have hx : x = ∑ i : Fin n, x i • PiLp.single ⊤ i (1 : ℝ) := by
            ext j
            simp [Pi.single_apply]
          conv_rhs => rw [hx]
          simp [map_sum, map_smul, mul_comm]⟩
    norm_map' := norm_piLpOneToStrongDualPiLpTop n }

@[simp]
theorem piLpOneEquivStrongDualPiLpTop_apply (n : ℕ) (a : PiLp 1 (fun _ : Fin n ↦ ℝ))
    (x : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    piLpOneEquivStrongDualPiLpTop n a x = ∑ i : Fin n, a i * x i := by
  rfl

/-- Duality between the Banach–Mazur radii of $\ell_\infty^n$ and $\ell_1^n$:
$\mathscr{R}_{\mathrm{BM}}(\ell_\infty^n) = \mathscr{R}_{\mathrm{BM}}(\ell_1^n)$. -/
theorem banachMazurRadius_piLp_top_eq_piLp_one (n : ℕ) :
    banachMazurRadius (PiLp ⊤ (fun _ : Fin n ↦ ℝ)) =
      banachMazurRadius (PiLp 1 (fun _ : Fin n ↦ ℝ)) := by
  rw [banachMazurRadius_strongDual_eq,
    banachMazurRadius_congr (piLpOneEquivStrongDualPiLpTop n).symm]

end PiLpDuality

section OptimizationDefs

variable {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The closed unit ball $B_{\mathbf{X}} \subset \mathbb{R}^n$ of a normed space `X` viewed in
coordinates via `e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X`. -/
def coordUnitBall (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ‖e (WithLp.toLp 2 x)‖ ≤ 1}

/-- Membership characterization for `coordUnitBall`. -/
@[simp]
theorem mem_coordUnitBall_iff (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (x : Fin n → ℝ) :
    x ∈ coordUnitBall e ↔ ‖e (WithLp.toLp 2 x)‖ ≤ 1 := by
  rfl

/-- The operator norm $\|A\|_{\mathbf{X} \to \ell_2^n}$ of a matrix `A : Matrix (Fin n) (Fin n) ℝ`
acting from `X` (identified with $\mathbb{R}^n$ via `e`) to `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def opNormToL2 (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp e.symm.toContinuousLinearMap‖

/-- Defining formula for `opNormToL2`. -/
theorem opNormToL2_def (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (A : Matrix (Fin n) (Fin n) ℝ) :
    opNormToL2 e A = ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) A).comp e.symm.toContinuousLinearMap‖ := by
  rfl

/-- `opNormToL2` is nonnegative. -/
theorem opNormToL2_nonneg (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ opNormToL2 e A :=
  norm_nonneg _

/-- The operator norm $\|A^{-1/2}\|_{\mathbf{X} \to \ell_2^n}$ for a symmetric positive definite
matrix `A`. -/
noncomputable def invSqrtOpNorm (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) : ℝ :=
  opNormToL2 e hA.invSqrt

/-- Defining formula for `invSqrtOpNorm`. -/
theorem invSqrtOpNorm_def (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    invSqrtOpNorm e hA = opNormToL2 e hA.invSqrt := by
  rfl

/-- `invSqrtOpNorm` is nonnegative. -/
theorem invSqrtOpNorm_nonneg (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    0 ≤ invSqrtOpNorm e hA :=
  opNormToL2_nonneg e _

/-- The basis-selection parameter $\gamma_{\mathbf{X}}$ from equation (1) of the paper:
$$\gamma_{\mathbf{X}} = \inf_{T \in \mathrm{GL}_n(\mathbb{R})}
  \left(\frac{1}{n} \sum_{i=1}^n \|T e_i\|_{\mathbf{X}}^2\right)^{1/2}
  \|T^{-1}\|_{\mathbf{X} \to \ell_2^n}.$$ -/
noncomputable def ogParam (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) : ℝ :=
  ⨅ T : Matrix.GeneralLinearGroup (Fin n) ℝ,
    Real.sqrt ((1 / (n : ℝ)) *
      ∑ i : Fin n, ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) *
      opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)

/-- Defining formula for `ogParam`. -/
theorem ogParam_def (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) :
    ogParam e =
      ⨅ T : Matrix.GeneralLinearGroup (Fin n) ℝ,
        Real.sqrt ((1 / (n : ℝ)) *
          ∑ i : Fin n, ‖e (WithLp.toLp 2 ((T : Matrix (Fin n) (Fin n) ℝ).col i))‖ ^ 2) *
          opNormToL2 e ((T⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
            Matrix (Fin n) (Fin n) ℝ) := by
  rfl

/-- `ogParam` is nonnegative. -/
theorem ogParam_nonneg (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) : 0 ≤ ogParam e :=
  Real.iInf_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (opNormToL2_nonneg _ _)

/-- The matrix factorization parameter $\tau_{\mathbf{X}}(T)$ from equation (3) of the paper:
$$\tau_{\mathbf{X}}(T) = \inf \left\{ \left(\sum_{i=1}^n s_i\right)^{1/2} :
  s_i \ge 0,\ x_i \in B_{\mathbf{X}},\ T T^* = \sum_{i=1}^n s_i x_i \otimes x_i \right\}.$$ -/
noncomputable def tauParam (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (T : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (s : Fin n → ℝ) (x : Fin n → Fin n → ℝ),
    (∀ i, 0 ≤ s i) ∧ (∀ i, x i ∈ coordUnitBall e) ∧
    T * Tᵀ = ∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i) ∧
    r = Real.sqrt (∑ i : Fin n, s i)}

/-- Defining formula for `tauParam`. -/
theorem tauParam_def (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (T : Matrix (Fin n) (Fin n) ℝ) :
    tauParam e T =
      sInf {r : ℝ | ∃ (s : Fin n → ℝ) (x : Fin n → Fin n → ℝ),
        (∀ i, 0 ≤ s i) ∧ (∀ i, x i ∈ coordUnitBall e) ∧
        T * Tᵀ = ∑ i : Fin n, s i • Matrix.vecMulVec (x i) (x i) ∧
        r = Real.sqrt (∑ i : Fin n, s i)} := by
  rfl

/-- `tauParam` is nonnegative. -/
theorem tauParam_nonneg (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (T : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ tauParam e T := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨_, _, _, _, _, rfl⟩
  exact Real.sqrt_nonneg _

/-- The set of rank-one matrices $\Sigma_{\mathbf{X}} = \{x \otimes x : x \in B_{\mathbf{X}}\}$
from equation (4) of the paper. -/
def sigmaSet (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M : Matrix (Fin n) (Fin n) ℝ | ∃ x ∈ coordUnitBall e, M = Matrix.vecMulVec x x}

/-- Membership characterization for `sigmaSet`. -/
@[simp]
theorem mem_sigmaSet_iff (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ sigmaSet e ↔ ∃ x ∈ coordUnitBall e, M = Matrix.vecMulVec x x := by
  rfl

/-- The matrix set $\Lambda_{\mathbf{X}} = \{T T^* : T \in \mathsf{M}_n(\mathbb{R}),
\tau_{\mathbf{X}}(T) \le 1\}$ from equation (4) of the paper. -/
def lambdaSet (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {M : Matrix (Fin n) (Fin n) ℝ | ∃ T : Matrix (Fin n) (Fin n) ℝ, tauParam e T ≤ 1 ∧ M = T * Tᵀ}

/-- Membership characterization for `lambdaSet`. -/
@[simp]
theorem mem_lambdaSet_iff_exists_mat (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    M ∈ lambdaSet e ↔ ∃ T : Matrix (Fin n) (Fin n) ℝ, tauParam e T ≤ 1 ∧ M = T * Tᵀ := by
  rfl

/-- The feasible set $\Lambda_{\mathbf{X}} + t \mathrm{conv}\,\Sigma_{\mathbf{X}}$
appearing in equations (5) and (6) of the paper. -/
def feasibleSet (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (t : ℝ) :
    Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A : Matrix (Fin n) (Fin n) ℝ | ∃ B ∈ lambdaSet e, ∃ C ∈ convexHull ℝ (sigmaSet e),
    A = B + t • C}

/-- Membership characterization for `feasibleSet`. -/
@[simp]
theorem mem_feasibleSet_iff (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (t : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    A ∈ feasibleSet e t ↔
      ∃ B ∈ lambdaSet e, ∃ C ∈ convexHull ℝ (sigmaSet e), A = B + t • C := by
  rfl

/-- The relaxation parameter $\kappa_{\mathbf{X}}(t)$ from equation (5) of the paper:
$$\kappa_{\mathbf{X}}(t) = \inf \left\{ \|A^{-1/2}\|_{\mathbf{X} \to \ell_2^n} :
  A \in (\Lambda_{\mathbf{X}} + t \mathrm{conv}\,\Sigma_{\mathbf{X}}) \cap
  \mathrm{GL}_n(\mathbb{R}) \right\}.$$
Note that for $t \ge 0$, every invertible matrix in
$\Lambda_{\mathbf{X}} + t \mathrm{conv}\,\Sigma_{\mathbf{X}}$ is positive definite. -/
noncomputable def kappaParam (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef),
    A ∈ feasibleSet e t ∧ r = invSqrtOpNorm e hA}

/-- Defining formula for `kappaParam`. -/
theorem kappaParam_def (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (t : ℝ) :
    kappaParam e t =
      sInf {r : ℝ | ∃ (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef),
        A ∈ feasibleSet e t ∧ r = invSqrtOpNorm e hA} := by
  rfl

/-- `kappaParam` is nonnegative. -/
theorem kappaParam_nonneg (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] X) (t : ℝ) :
    0 ≤ kappaParam e t := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨_, hA, _, rfl⟩
  exact invSqrtOpNorm_nonneg e hA

end OptimizationDefs

end Papers.arxiv_2608_21112
