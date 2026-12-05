module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain E. Cappell, Edward Y. Miller,
   "Maslov Indicies In Symplectic Geometry Revisited", arXiv:2609.03061,
   https://arxiv.org/abs/2609.03061. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2609_03061.CircleCrossing
public import Papers.arxiv_2609_03061.FirstKindContinuity
public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus

import PaperLib.LinearAlgebra.Eigenspace.Fitting
import PaperLib.LinearAlgebra.Eigenspace.Transport
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.SymplecticGroup.Connected
import TauCeti.Topology.Algebra.SymplecticGroup

/-!
# The Her–Zhong Maslov Index, Theorem `thmHZ`, and Strong Symplectic Invariance

This module formalizes the Her–Zhong variant $\mu_{\mathrm{HZ}}$ of the Maslov index via
concatenation and endpoint rotation into the $\pm 1$-free symplectic locus $X$, its independence
of auxiliary path and eigenvalue-ordering choices, `Theorem \ref{thmHZ}`, strong symplectic
invariance, the Section 7 crossing-number formula, and the hyperbolic $h^\#$ counterexample from
Sylvain E. Cappell and Edward Y. Miller, *Maslov Indicies In Symplectic Geometry Revisited*
(`arXiv:2609.03061v1`), under standard Lean axioms.

## Main declarations & source correspondence

* **Section 4** (`hzHalfAngle`, `hzDiagSymplectic`, `HZLoopExtension`, `exists_hzLoopExtension`,
  `hzLoopExtension_degree_eq`, `hzMaslovIndex`).
* **Introduction / Section 4** (`hzCanonicalAngleSum`, `hzNormSqOneCount`,
  `hzMaslovIndex_eq_integral_add_endpoint`, `hzMaslovIndex_eq_integral_add_endpoint_of_norm_one`,
  `hzMaslovIndex_conj`, `hzMaslovIndex_add_adjacent`, `hzMaslovIndex_const`,
  `hzMaslovIndex_symplecticDiamond`, `thmHZ_unnormalized_count_counterexample`).
* **Section 7** (`hzMaslovIndex_eq_sum_circleCrossingNumber`).

## Formalization Notes

See `thmHZ_unnormalized_count_counterexample` for the explicit witness showing that `h#(t)` in
`Theorem \ref{thmHZ}` must count `(λ#_j(t) / |λ#_j(t)|)² = 1` rather than the unnormalized
`λ#_j(t)² = 1`.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix Polynomial Set Topology
open TauCeti (coe_unitaryTorusHom unitaryTorusHom)
open scoped _root_.ContDiff Matrix.Norms.L2Operator unitInterval

namespace Papers.arxiv_2609_03061

/-- Real normed algebra structure on square real matrices via the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealHZ {m : Type*} [Fintype m] [DecidableEq m] :
    NormedAlgebra ℝ (Matrix m m ℝ) := Matrix.l2OpNormedAlgebraReal

private lemma continuous_symplecticGroup_inv {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun M : Matrix.symplecticGroup n ℝ ↦ M⁻¹) := by
  refine Continuous.subtype_mk ?_ _
  exact ((continuous_const.matrix_mul continuous_subtype_val.matrix_transpose).matrix_mul
    continuous_const).congr fun M ↦ (SymplecticGroup.coe_inv M).symm

private lemma continuousOn_symplecticGroup_inv {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b)) :
    ContinuousOn (fun t ↦ (M t)⁻¹) (Icc a b) :=
  continuous_symplecticGroup_inv.comp_continuousOn hM

/-! ### 1. Her–Zhong `(A, r)` Parameterization and Block-Diagonal Endpoints -/

section HerZhongParams

/-- The Her–Zhong `(A, r)` parameterization of `z : Circle` with `A ∈ (0, π]`, `r ∈ {0, 1}`, and
`Circle.exp (A + π * r) = z`: `+1 ↦ (π, 1)`, `-1 ↦ (π, 0)`, `e^{iφ}` (`0 < φ < π`) ↦ `(φ, 0)`,
`e^{i(φ+π)}` (`0 < φ < π`) ↦ `(φ, 1)`. -/
def hzHalfAngle (z : Circle) : ℝ × Fin 2 :=
  let φ := circleCanonicalAngle z
  if φ = 0 then (Real.pi, 1)
  else if φ ≤ Real.pi then (φ, 0)
  else (φ - Real.pi, 1)

theorem hzHalfAngle_fst_mem_Ioc (z : Circle) : (hzHalfAngle z).1 ∈ Set.Ioc 0 Real.pi := by
  have hmem := circleCanonicalAngle_mem_Ico z
  dsimp only [hzHalfAngle]; split_ifs with h0 hle
  · exact ⟨Real.pi_pos, le_rfl⟩
  · exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), hle⟩
  · exact ⟨sub_pos.mpr (lt_of_not_ge hle), by linarith [hmem.2]⟩

theorem exp_hzHalfAngle (z : Circle) :
    Circle.exp ((hzHalfAngle z).1 + Real.pi * ((hzHalfAngle z).2 : ℝ)) = z := by
  dsimp only [hzHalfAngle]; split_ifs with h0 hle
  · rw [show Real.pi + Real.pi * ((1 : Fin 2) : ℝ) = 2 * Real.pi by norm_num; ring,
      Circle.exp_two_pi, (circleCanonicalAngle_eq_zero_iff z).mp h0]
  · rw [show ((0 : Fin 2) : ℝ) = 0 by norm_num, mul_zero, add_zero, exp_circleCanonicalAngle]
  · rw [show (circleCanonicalAngle z - Real.pi) + Real.pi * ((1 : Fin 2) : ℝ) =
        circleCanonicalAngle z by norm_num, exp_circleCanonicalAngle]

private lemma exp_two_mul_hzHalfAngle_fst (z : Circle) :
    Circle.exp (2 * (hzHalfAngle z).1) = z ^ 2 := by
  have he := congrArg (· ^ 2) (exp_hzHalfAngle z)
  rw [← Circle.exp_natCast_mul] at he
  have hmul : ((2 : ℕ) : ℝ) * ((hzHalfAngle z).1 + Real.pi * ((hzHalfAngle z).2 : ℝ)) =
      2 * (hzHalfAngle z).1 + ((hzHalfAngle z).2 : ℕ) * (2 * Real.pi) := by
    push_cast; ring
  have hexp_npi : ∀ k : ℕ, Circle.exp ((k : ℝ) * (2 * Real.pi)) = 1 := fun k ↦ by
    rw [Circle.exp_natCast_mul, Circle.exp_two_pi, one_pow]
  rw [hmul, Circle.exp_add, hexp_npi, mul_one] at he
  simpa [Circle.exp_natCast_mul] using he

theorem two_mul_hzHalfAngle_fst_of_sq_eq_one {z : Circle} (hz : z ^ 2 = 1) :
    2 * (hzHalfAngle z).1 = 2 * Real.pi := by
  have hmem := hzHalfAngle_fst_mem_Ioc z
  have he1 : Circle.exp (2 * (hzHalfAngle z).1) = 1 :=
    (exp_two_mul_hzHalfAngle_fst z).trans hz
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (he1.trans Circle.exp_zero.symm)
  have hm_gt : (0 : ℤ) < m := by
    exact_mod_cast (by nlinarith [hmem.1, hm, Real.pi_pos] : (0 : ℝ) < m)
  have hm_lt : m < (2 : ℤ) := by
    exact_mod_cast (by nlinarith [hmem.2, hm, Real.pi_pos] : (m : ℝ) < 2)
  have hm1 : m = 1 := by omega
  rw [hm, hm1]; simp

theorem two_mul_hzHalfAngle_fst_of_sq_ne_one {z : Circle} (hz : z ^ 2 ≠ 1) :
    2 * (hzHalfAngle z).1 = circleCanonicalAngle (z ^ 2) := by
  have hmem := hzHalfAngle_fst_mem_Ioc z
  have hexp2 := exp_two_mul_hzHalfAngle_fst z
  have hlt2pi : 2 * (hzHalfAngle z).1 < 2 * Real.pi := by
    refine lt_of_le_of_ne (by linarith [hmem.2]) fun heq ↦ hz ?_
    rw [← hexp2, heq, Circle.exp_two_pi]
  exact (circleCanonicalAngle_eq_of_mem_Ico ⟨by linarith [hmem.1], hlt2pi⟩ hexp2).symm

/-- Embed `z : n → Circle` into `Sp(2n, ℝ)` as the block-diagonal rotation matrix
`K(unitaryTorusHom n z) = C(z₁) ⋄ ⋯ ⋄ C(zₙ)`. -/
def hzDiagSymplectic {n : Type*} [Fintype n] [DecidableEq n] (z : n → Circle) :
    Matrix.symplecticGroup n ℝ :=
  unitaryInclusion (TauCeti.unitaryTorusHom n z)

@[simp] theorem hzDiagSymplectic_mul {n : Type*} [Fintype n] [DecidableEq n] (z w : n → Circle) :
    hzDiagSymplectic (fun i ↦ z i * w i) = hzDiagSymplectic z * hzDiagSymplectic w := by
  simp only [hzDiagSymplectic, ← map_mul]; rfl

theorem continuous_hzDiagSymplectic {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (hzDiagSymplectic (n := n)) :=
  continuous_unitaryInclusion.comp TauCeti.continuous_unitaryTorusHom

theorem salamonZehnderRho_hzDiagSymplectic {n : Type*} [Fintype n] [DecidableEq n]
    (z : n → Circle) :
    salamonZehnderRho (hzDiagSymplectic z) = ∏ i : n, z i := by
  rw [hzDiagSymplectic, salamonZehnderRho_unitaryInclusion]
  apply Subtype.ext; rw [Matrix.UnitaryGroup.coe_detCircle, coe_unitaryTorusHom, det_diagonal]
  exact (map_prod Circle.coeHom z Finset.univ).symm

theorem mem_symplecticEigenLocus_hzDiagSymplectic {n : Type*} [Fintype n] [DecidableEq n]
    (z : n → Circle) (lam : ℂ) :
    hzDiagSymplectic z ∈ symplecticEigenLocus n lam ↔
      ∃ i : n, (z i : ℂ) = lam ∨ star (z i : ℂ) = lam := by
  let U : Matrix n n ℂ := Matrix.diagonal fun i ↦ (z i : ℂ)
  let Ustar : Matrix n n ℂ := Matrix.diagonal fun i ↦ star (z i : ℂ)
  let eSplit : ((n → ℂ) × (n → ℂ)) ≃ₗ[ℂ] (n ⊕ n → ℂ) :=
    { toFun := fun p ↦ Sum.elim (p.1 + p.2) (-(Complex.I • p.1) + Complex.I • p.2)
      map_add' := fun _ _ ↦ by ext (_ | _) <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext (_ | _) <;> simp <;> ring
      invFun := fun w ↦ (fun i ↦ ((2 : ℂ)⁻¹) * (w (.inl i) + Complex.I * w (.inr i)),
        fun i ↦ ((2 : ℂ)⁻¹) * (w (.inl i) - Complex.I * w (.inr i)))
      left_inv := fun p ↦ by
        ext i <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul]
        · linear_combination (2 : ℂ)⁻¹ * (p.2 i - p.1 i) * Complex.I_sq
        · linear_combination (2 : ℂ)⁻¹ * (p.1 i - p.2 i) * Complex.I_sq
      right_inv := fun w ↦ by
        ext (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply,
          Pi.smul_apply, smul_eq_mul]
        · ring
        · linear_combination -w (.inr i) * Complex.I_sq }
  have hintertwine : ∀ p : (n → ℂ) × (n → ℂ),
      Matrix.toLin' ((hzDiagSymplectic z).1.map Complex.ofReal) (eSplit p) =
        eSplit (U.toLin'.prodMap Ustar.toLin' p) := fun p ↦ by
    ext (i | i)
    · simp only [hzDiagSymplectic, coe_unitaryInclusion, coe_unitaryTorusHom, Matrix.toLin'_apply,
        mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
        Matrix.realify_apply_inl_inl, Matrix.realify_apply_inl_inr,
        RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Matrix.diagonal_apply, eSplit,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, LinearMap.prodMap_apply, U, Ustar]
      rw [Finset.sum_eq_single i _ (fun h ↦ False.elim (h (Finset.mem_univ i))),
        Finset.sum_eq_single i _ (fun h ↦ False.elim (h (Finset.mem_univ i)))]
      · simp only [↓reduceIte]; apply Complex.ext <;> simp <;> ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro j _ hji; simp [Ne.symm hji]
    · simp only [hzDiagSymplectic, coe_unitaryInclusion, coe_unitaryTorusHom, Matrix.toLin'_apply,
        mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
        Matrix.realify_apply_inr_inl, Matrix.realify_apply_inr_inr,
        RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Matrix.diagonal_apply, eSplit,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Sum.elim_inr,
        Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, LinearMap.prodMap_apply, U, Ustar]
      rw [Finset.sum_eq_single i _ (fun h ↦ False.elim (h (Finset.mem_univ i))),
        Finset.sum_eq_single i _ (fun h ↦ False.elim (h (Finset.mem_univ i)))]
      · simp only [↓reduceIte]; apply Complex.ext <;> simp <;> ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro j _ hji; simp [Ne.symm hji]
  have hgen : symplecticGenEigenspace (hzDiagSymplectic z).1 lam =
      ((Module.End.maxGenEigenspace U.toLin' lam).prod
        (Module.End.maxGenEigenspace Ustar.toLin' lam)).map eSplit.toLinearMap := by
    rw [symplecticGenEigenspace_def, ← Module.End.maxGenEigenspace_prodMap]
    exact (Module.End.map_genEigenspace_eq_of_intertwine (e := eSplit)
      (f := U.toLin'.prodMap Ustar.toLin')
      (g := Matrix.toLin' ((hzDiagSymplectic z).1.map Complex.ofReal))
      (fun p ↦ (hintertwine p).symm) lam ⊤).symm
  have hmem_loc : hzDiagSymplectic z ∈ symplecticEigenLocus n lam ↔
      lam ∈ ((hzDiagSymplectic z).1.map Complex.ofReal).charpoly.roots := Iff.rfl
  rw [hmem_loc, ← not_iff_not, ← symplecticGenEigenspace_eq_bot_iff, hgen]
  have hbot : ((Module.End.maxGenEigenspace U.toLin' lam).prod
        (Module.End.maxGenEigenspace Ustar.toLin' lam)).map eSplit.toLinearMap = ⊥ ↔
      Module.End.maxGenEigenspace U.toLin' lam = ⊥ ∧
        Module.End.maxGenEigenspace Ustar.toLin' lam = ⊥ := by
    constructor
    · intro h
      refine ⟨eq_bot_iff.mpr fun x hx ↦ ?_, eq_bot_iff.mpr fun y hy ↦ ?_⟩
      · have h0 : eSplit (x, 0) = 0 := (Submodule.mem_bot ℂ).mp
          (h ▸ Submodule.mem_map_of_mem ⟨hx, Submodule.zero_mem _⟩)
        exact congrArg Prod.fst (eSplit.injective (h0.trans (map_zero eSplit).symm))
      · have h0 : eSplit (0, y) = 0 := (Submodule.mem_bot ℂ).mp
          (h ▸ Submodule.mem_map_of_mem ⟨Submodule.zero_mem _, hy⟩)
        exact congrArg Prod.snd (eSplit.injective (h0.trans (map_zero eSplit).symm))
    · rintro ⟨h1, h2⟩; rw [h1, h2]; ext x; simp
  have hdiag_bot (d : n → ℂ) : Module.End.maxGenEigenspace (Matrix.diagonal d).toLin' lam = ⊥ ↔
      ¬∃ i : n, d i = lam := by
    have hne := (Matrix.diagonal d).charpoly_monic.ne_zero
    rw [← Submodule.finrank_eq_zero, LinearMap.finrank_maxGenEigenspace_eq,
      Matrix.charpoly_toLin', Polynomial.rootMultiplicity_eq_zero_iff]
    rw [show ((Matrix.diagonal d).charpoly.IsRoot lam → (Matrix.diagonal d).charpoly = 0) ↔
        ¬(Matrix.diagonal d).charpoly.IsRoot lam from
      ⟨fun h hr ↦ hne (h hr), fun h hr ↦ False.elim (h hr)⟩]
    simp only [Matrix.charpoly_diagonal, Polynomial.IsRoot.def, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_eq_zero_iff,
      sub_eq_zero]
    simp [eq_comm]
  rw [hbot, hdiag_bot, hdiag_bot]
  push Not
  exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

theorem mem_noPlusMinusOne_iff_hzDiagSymplectic {n : Type*} [Fintype n] [DecidableEq n]
    (z : n → Circle) :
    hzDiagSymplectic z ∈ symplecticNoPlusMinusOne n ↔ ∀ i : n, z i ≠ 1 ∧ z i ≠ -1 := by
  change ¬(hzDiagSymplectic z ∈ symplecticEigenLocus n 1 ∨
    hzDiagSymplectic z ∈ symplecticEigenLocus n (-1)) ↔ _
  rw [mem_symplecticEigenLocus_hzDiagSymplectic, mem_symplecticEigenLocus_hzDiagSymplectic]
  push Not
  constructor
  · rintro ⟨h1, hm1⟩ i
    exact ⟨fun h ↦ (h1 i).1 (by simp [h]), fun h ↦ (hm1 i).1 (by simp [h])⟩
  · intro h; refine ⟨fun i ↦ ⟨fun hi ↦ (h i).1 (Circle.ext hi), fun hi ↦ ?_⟩,
      fun i ↦ ⟨fun hi ↦ (h i).2 (Circle.ext hi), fun hi ↦ ?_⟩⟩
    · have : star (z i : ℂ) = star (1 : ℂ) := hi.trans (by simp)
      exact (h i).1 (Circle.ext (star_injective this))
    · have : star (z i : ℂ) = star (-1 : ℂ) := hi.trans (by simp)
      exact (h i).2 (Circle.ext (star_injective this))

theorem normFirstKindEigenvalues_hzDiagSymplectic {n : Type*} [Fintype n] [DecidableEq n]
    (z : n → Circle) :
    normFirstKindEigenvalues (hzDiagSymplectic z) = Finset.univ.val.map z := by
  have h1 : ∀ w ∈ firstKindEigenvalues (hzDiagSymplectic z), ‖w‖ = 1 := fun w hw ↦ by
    rw [hzDiagSymplectic, firstKindEigenvalues_unitaryInclusion, coe_unitaryTorusHom,
      Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
      ← Function.comp_def (fun a : ℂ ↦ X - C a) (fun i ↦ (z i : ℂ)),
      ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C, Multiset.mem_map] at hw
    obtain ⟨i, -, rfl⟩ := hw; exact Circle.norm_coe (z i)
  apply Multiset.map_injective (f := (Circle.coeHom : Circle → ℂ)) Circle.coe_injective
  have hcongr : (normFirstKindEigenvalues (hzDiagSymplectic z)).map
        (Circle.coeHom : Circle → ℂ) =
      firstKindEigenvalues (hzDiagSymplectic z) := by
    change ((firstKindEigenvalues (hzDiagSymplectic z)).map complexNormalizeToCircle).map
        (Circle.coeHom : Circle → ℂ) = _
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id (firstKindEigenvalues (hzDiagSymplectic z))]
    exact Multiset.map_congr rfl fun w hw ↦ by
      change (complexNormalizeToCircle w : ℂ) = id w
      simp [complexNormalizeToCircle_of_norm_eq_one (h1 w hw)]
  rw [hcongr, hzDiagSymplectic, firstKindEigenvalues_unitaryInclusion, coe_unitaryTorusHom,
    Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
    ← Function.comp_def (fun a : ℂ ↦ X - C a) (fun i ↦ (z i : ℂ)),
    ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  rfl

end HerZhongParams

/-! ### 2. Her–Zhong Loop Extension, Well-Definedness, and `hzMaslovIndex` -/

section HZDefinition

/-- Auxiliary bundle capturing Her and Zhong's extension of a continuous path
`M : [a, b] → Sp(2n, ℝ)` to a loop in `Sp(2n, ℝ)` whose endpoint-diagonalization legs carry
zero `ρ²`-integral and whose closing leg lies in `symplecticNoPlusMinusOne n`. -/
structure HZLoopExtension {n : Type*} [Fintype n] [DecidableEq n] (a b : ℝ)
    (M : ℝ → Matrix.symplecticGroup n ℝ) where
  /-- Ordered tuple of normalized first-kind eigenvalues at `a`. -/
  eigA : n → Circle
  /-- Ordered tuple of normalized first-kind eigenvalues at `b`. -/
  eigB : n → Circle
  hEigA : normFirstKindEigenvalues (M a) = Finset.univ.val.map eigA
  hEigB : normFirstKindEigenvalues (M b) = Finset.univ.val.map eigB
  /-- Initial diagonalization leg on `[a - 2, a]` with zero `ρ²`-integral. -/
  initialPath : ℝ → Matrix.symplecticGroup n ℝ
  hInitialCont : ContinuousOn initialPath (Icc (a - 2) a)
  hInitialLeft : initialPath (a - 2) = hzDiagSymplectic eigA
  hInitialRight : initialPath a = M a
  hInitialInt :
    circlePullbackIntegral (a - 2) a (fun t ↦ salamonZehnderRho (initialPath t) ^ 2) = 0
  /-- Final diagonalization leg on `[b, b + 2]` with zero `ρ²`-integral. -/
  finalPath : ℝ → Matrix.symplecticGroup n ℝ
  hFinalCont : ContinuousOn finalPath (Icc b (b + 2))
  hFinalLeft : finalPath b = M b
  hFinalRight : finalPath (b + 2) = hzDiagSymplectic eigB
  hFinalInt :
    circlePullbackIntegral b (b + 2) (fun t ↦ salamonZehnderRho (finalPath t) ^ 2) = 0
  /-- Small positive angle perturbation avoiding `±1` along the closing leg. -/
  eps : ℝ
  hEpsPos : 0 < eps
  hEpsLtA : ∀ j : n, eps < (hzHalfAngle (eigA j)).1
  hEpsLtB : ∀ j : n, eps < (hzHalfAngle (eigB j)).1
  /-- Closing leg inside `symplecticNoPlusMinusOne n` on `[b + 2, b + 3]`. -/
  closingPath : ℝ → Matrix.symplecticGroup n ℝ
  hClosingCont : ContinuousOn closingPath (Icc (b + 2) (b + 3))
  hClosingX : ∀ t ∈ Icc (b + 2) (b + 3), closingPath t ∈ symplecticNoPlusMinusOne n
  hClosingLeft : closingPath (b + 2) =
    hzDiagSymplectic (fun _ ↦ Circle.exp (-eps)) * hzDiagSymplectic eigB
  hClosingRight : closingPath (b + 3) =
    hzDiagSymplectic (fun _ ↦ Circle.exp (-eps)) *
      hzDiagSymplectic (fun j ↦ Circle.exp ((hzHalfAngle (eigA j)).1 +
        Real.pi * ((hzHalfAngle (eigB j)).2 : ℝ)))

/-- Concatenation of `initialPath` on `[a - 2, a]`, `M` on `[a, b]`, and `finalPath` on
`[b, b + 2]`. -/
def hzLoopTotal {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    {M : ℝ → Matrix.symplecticGroup n ℝ} (E : HZLoopExtension a b M) (t : ℝ) :
    Matrix.symplecticGroup n ℝ :=
  if t < a then E.initialPath t else if t ≤ b then M t else E.finalPath t

theorem continuousOn_hzLoopTotal {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    (E : HZLoopExtension a b M) : ContinuousOn (hzLoopTotal E) (Icc (a - 2) (b + 2)) := by
  have ha_sub : ContinuousOn (fun t ↦ if t < a then E.initialPath t else M t) (Icc (a - 2) b) := by
    rw [← Icc_union_Icc_eq_Icc (by linarith : a - 2 ≤ a) hab,
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨E.hInitialCont.congr fun t ht ↦ ?_, hM.congr fun t ht ↦ ?_⟩
    · by_cases hlt : t < a
      · simp [hlt]
      · simp [le_antisymm ht.2 (not_lt.mp hlt), E.hInitialRight]
    · simp [not_lt.mpr ht.1]
  have hfull : ContinuousOn (fun t ↦
      if t ≤ b then (if t < a then E.initialPath t else M t) else E.finalPath t)
      (Icc (a - 2) (b + 2)) := by
    rw [← Icc_union_Icc_eq_Icc (by linarith : a - 2 ≤ b) (by linarith : b ≤ b + 2),
      continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
    refine ⟨ha_sub.congr fun t ht ↦ by simp [ht.2], E.hFinalCont.congr fun t ht ↦ ?_⟩
    by_cases hle : t ≤ b
    · have htb : t = b := le_antisymm hle ht.1
      subst htb; simp [not_lt.mpr hab, E.hFinalLeft]
    · simp [hle]
  refine hfull.congr fun t _ ↦ ?_
  by_cases hlt : t < a
  · have hle : t ≤ b := (hlt.le).trans hab
    simp [hzLoopTotal, hlt, hle]
  · by_cases hle : t ≤ b <;> simp [hzLoopTotal, hlt, hle]

private lemma hzLoopTotal_eq_of_lt_a {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    {M : ℝ → Matrix.symplecticGroup n ℝ} (E : HZLoopExtension a b M) {t : ℝ} (ht : t < a) :
    hzLoopTotal E t = E.initialPath t := by simp [hzLoopTotal, ht]

private lemma hzLoopTotal_eq_of_Icc {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    {M : ℝ → Matrix.symplecticGroup n ℝ} (E : HZLoopExtension a b M) {t : ℝ} (ht : t ∈ Icc a b) :
    hzLoopTotal E t = M t := by simp [hzLoopTotal, not_lt.mpr ht.1, ht.2]

private lemma hzLoopTotal_eq_of_gt_b {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ} (E : HZLoopExtension a b M) {t : ℝ}
    (ht : b ≤ t) : hzLoopTotal E t = E.finalPath t := by
  by_cases htb : t = b
  · subst htb; simp [hzLoopTotal, not_lt.mpr hab, E.hFinalLeft]
  · have hlt : b < t := lt_of_le_of_ne ht (Ne.symm htb)
    simp [hzLoopTotal, not_lt.mpr (hab.trans hlt.le), not_le.mpr hlt]

private lemma hzLoopTotal_left {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    {M : ℝ → Matrix.symplecticGroup n ℝ} (E : HZLoopExtension a b M) :
    hzLoopTotal E (a - 2) = hzDiagSymplectic E.eigA := by
  rw [hzLoopTotal_eq_of_lt_a E (by linarith), E.hInitialLeft]

private lemma hzLoopTotal_right {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ} (E : HZLoopExtension a b M) :
    hzLoopTotal E (b + 2) = hzDiagSymplectic E.eigB := by
  rw [hzLoopTotal_eq_of_gt_b hab E (by linarith), E.hFinalRight]

/-- Circle loop `ρ(·)²` along the rotated extension `hzLoopTotal` on `[a - 2, b + 2]` closed by
`closingPath` on `[b + 2, b + 3]`. -/
def hzLoopConcat {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    {M : ℝ → Matrix.symplecticGroup n ℝ} (E : HZLoopExtension a b M) (t : ℝ) : Circle :=
  if t ≤ b + 2 then
    salamonZehnderRho (hzDiagSymplectic (fun _ ↦ Circle.exp (-E.eps)) * hzLoopTotal E t) ^ 2
  else
    salamonZehnderRho (E.closingPath t) ^ 2

theorem hzLoopConcat_continuousOn {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    (E : HZLoopExtension a b M) : ContinuousOn (hzLoopConcat E) (Icc (a - 2) (b + 3)) := by
  rw [← Icc_union_Icc_eq_Icc (by linarith : a - 2 ≤ b + 2) (by linarith : b + 2 ≤ b + 3),
    continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
  have htot : ContinuousOn (fun t ↦ salamonZehnderRho
      (hzDiagSymplectic (fun _ ↦ Circle.exp (-E.eps)) * hzLoopTotal E t) ^ 2)
      (Icc (a - 2) (b + 2)) :=
    (continuous_salamonZehnderRho.comp_continuousOn
      (continuousOn_const.mul (continuousOn_hzLoopTotal hab hM E))).pow 2
  have hclos : ContinuousOn (fun t ↦ salamonZehnderRho (E.closingPath t) ^ 2)
      (Icc (b + 2) (b + 3)) :=
    (continuous_salamonZehnderRho.comp_continuousOn E.hClosingCont).pow 2
  refine ⟨htot.congr fun t ht ↦ by simp [hzLoopConcat, ht.2], hclos.congr fun t ht ↦ ?_⟩
  by_cases hle : t ≤ b + 2
  · have htb : t = b + 2 := le_antisymm hle ht.1
    subst htb; simp [hzLoopConcat, hzLoopTotal_right hab E, E.hClosingLeft]
  · simp [hzLoopConcat, hle]

theorem hzLoopConcat_closed {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ} (E : HZLoopExtension a b M) :
    hzLoopConcat E (a - 2) = hzLoopConcat E (b + 3) := by
  have hle1 : a - 2 ≤ b + 2 := by linarith
  have hle2 : ¬b + 3 ≤ b + 2 := by linarith
  simp only [hzLoopConcat, hle1, ↓reduceIte, hle2, hzLoopTotal_left E, E.hClosingRight,
    ← hzDiagSymplectic_mul, salamonZehnderRho_hzDiagSymplectic, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h2pi : Circle.exp (((hzHalfAngle (E.eigB j)).2 : ℕ) * (2 * Real.pi)) = 1 := by
    rw [Circle.exp_natCast_mul, Circle.exp_two_pi, one_pow]
  have hsq : Circle.exp ((hzHalfAngle (E.eigA j)).1 +
      Real.pi * ((hzHalfAngle (E.eigB j)).2 : ℝ)) ^ 2 = E.eigA j ^ 2 := by
    rw [← Circle.exp_natCast_mul]
    have hmul : ((2 : ℕ) : ℝ) * ((hzHalfAngle (E.eigA j)).1 +
        Real.pi * ((hzHalfAngle (E.eigB j)).2 : ℝ)) =
        2 * (hzHalfAngle (E.eigA j)).1 + ((hzHalfAngle (E.eigB j)).2 : ℕ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hmul, Circle.exp_add, h2pi, mul_one, exp_two_mul_hzHalfAngle_fst]
  rw [mul_pow, mul_pow, hsq]

private lemma exists_multiset_eq_map_fin {α : Type*} {n : Type*} [Fintype n] {s : Multiset α}
    (hs : s.card = Fintype.card n) : ∃ f : n → α, s = Finset.univ.val.map f := by
  classical
  let e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  let l := s.toList
  have hlen : l.length = Fintype.card n := by rw [Multiset.length_toList, hs]
  let g : Fin (Fintype.card n) → α := fun k ↦ l[k.1]'(k.2.trans_eq hlen.symm)
  refine ⟨fun i ↦ g (e.symm i), ?_⟩
  have hl_eq : l = (List.finRange (Fintype.card n)).map g := by
    apply List.ext_get (by simp [hlen])
    intro k hk1 hk2; simp [g]
  have hs_coe : s = (l : Multiset α) := (Multiset.coe_toList s).symm
  have hu : (Finset.univ : Finset n).val =
      ((List.finRange (Fintype.card n) : List (Fin (Fintype.card n))) : Multiset _).map e := by
    have hme := Finset.map_univ_equiv e
    have hv := congrArg Finset.val hme.symm
    simpa [Finset.map_val, Fin.univ_def] using hv
  rw [hs_coe, hl_eq, ← Multiset.map_coe, hu, Multiset.map_map]
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  simp

private lemma exists_zero_integral_path_from_diag {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a < b) {M₀ : Matrix.symplecticGroup n ℝ} {z : n → Circle}
    (hz : normFirstKindEigenvalues M₀ = Finset.univ.val.map z) :
    ∃ P : ℝ → Matrix.symplecticGroup n ℝ, ContinuousOn P (Icc a b) ∧
      P a = hzDiagSymplectic z ∧ P b = M₀ ∧
      circlePullbackIntegral a b (fun t ↦ salamonZehnderRho (P t) ^ 2) = 0 := by
  let γ : Path (hzDiagSymplectic z) M₀ := PathConnectedSpace.somePath (hzDiagSymplectic z) M₀
  have hρ_eq : salamonZehnderRho (hzDiagSymplectic z) = salamonZehnderRho M₀ := by
    rw [salamonZehnderRho_hzDiagSymplectic, salamonZehnderRho_def, hz,
      ← Finset.prod_eq_multiset_prod]
  let c : ℝ := (a + b) / 2
  have hac : a < c := by dsimp only [c]; linarith
  have hcb : c < b := by dsimp only [c]; linarith
  rcases isEmpty_or_nonempty n with hEmpty | ⟨⟨j₀⟩⟩
  · let p : ℝ → I := fun t ↦ projIcc (0 : ℝ) 1 zero_le_one ((t - a) / (b - a))
    have hp : Continuous p := continuous_projIcc.comp (by fun_prop)
    have hpa : p a = 0 := by ext; simp [p]
    have hpb : p b = 1 := by
      ext; simp [p, div_self (sub_ne_zero.mpr hab.ne')]
    refine ⟨fun t ↦ γ (p t), (γ.continuous.comp hp).continuousOn,
      by simp [hpa, γ.source], by simp [hpb, γ.target], ?_⟩
    have hρ1 : ∀ M : Matrix.symplecticGroup n ℝ, salamonZehnderRho M = 1 := fun M ↦ by
      have hc : (normFirstKindEigenvalues M).card = 0 := by
        rw [card_normFirstKindEigenvalues, Fintype.card_eq_zero]
      rw [salamonZehnderRho_def, Multiset.card_eq_zero.mp hc, Multiset.prod_zero]
    rw [circlePullbackIntegral_congr hab.le (g := fun _ ↦ (1 : Circle))
      (fun t _ ↦ by simp [hρ1]), circlePullbackIntegral_const]
  · let q : ℝ → I := fun t ↦ projIcc (0 : ℝ) 1 zero_le_one ((t - c) / (b - c))
    have hq : Continuous q := continuous_projIcc.comp (by fun_prop)
    have hqc : q c = 0 := by ext; simp [q]
    have hqb : q b = 1 := by
      ext; simp [q, div_self (sub_ne_zero.mpr hcb.ne')]
    let P₀ : ℝ → Matrix.symplecticGroup n ℝ := fun t ↦ γ (q t)
    have hP₀_cont : ContinuousOn P₀ (Icc c b) := (γ.continuous.comp hq).continuousOn
    have hP₀_rho : ContinuousOn (fun t ↦ salamonZehnderRho (P₀ t)) (Icc c b) :=
      continuous_salamonZehnderRho.comp_continuousOn hP₀_cont
    have hP₀_c : P₀ c = hzDiagSymplectic z := by simp [P₀, hqc, γ.source]
    have hP₀_b : P₀ b = M₀ := by simp [P₀, hqb, γ.target]
    have hloop_eq : salamonZehnderRho (P₀ c) = salamonZehnderRho (P₀ b) := by
      rw [hP₀_c, hP₀_b, hρ_eq]
    let ρPath : Path (salamonZehnderRho (hzDiagSymplectic z))
        (salamonZehnderRho (hzDiagSymplectic z)) :=
      (pathOfContinuousOnIcc hcb.le hP₀_rho).cast (by simp [hP₀_c]) (by simp [hP₀_b, hρ_eq])
    let D : ℤ := Circle.degree ρPath
    have hP₀_int :
        circlePullbackIntegral c b (fun t ↦ salamonZehnderRho (P₀ t) ^ 2) = 2 * D := by
      rw [circlePullbackIntegral_sq hcb.le hP₀_rho,
        circlePullbackIntegral_eq_degree hcb.le hP₀_rho hloop_eq]
      congr 2; exact Circle.degree_congr _ _ (fun _ ↦ rfl)
    let L : ℝ → Matrix.symplecticGroup n ℝ := fun t ↦
      hzDiagSymplectic (fun j ↦
        (if j = j₀ then Circle.exp (-2 * Real.pi * D * ((t - a) / (c - a))) else 1) * z j)
    have hL_cont : ContinuousOn L (Icc a c) := by
      refine continuous_hzDiagSymplectic.continuousOn.comp (continuous_pi fun j ↦ ?_).continuousOn
        (mapsTo_univ _ _)
      by_cases hj : j = j₀
      · simp only [hj, ↓reduceIte]
        exact (Circle.isCoveringMap_exp.continuous.comp (by fun_prop)).mul continuous_const
      · simp only [hj, ↓reduceIte]; exact continuous_const
    have hL_a : L a = hzDiagSymplectic z := by
      simp [L, sub_self, zero_div, mul_zero, Circle.exp_zero]
    have hL_c : L c = hzDiagSymplectic z := by
      have hdiv : (c - a) / (c - a) = 1 := div_self (sub_ne_zero.mpr hac.ne')
      have hexp : Circle.exp (-2 * Real.pi * D * 1) = 1 := by
        rw [show -2 * Real.pi * D * 1 = ((-D : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Circle.exp_intCast_mul, Circle.exp_two_pi, _root_.one_zpow]
      have hexp' : (Circle.exp (2 * Real.pi * D))⁻¹ = 1 := by
        simpa [Circle.exp_neg, neg_mul] using hexp
      simp [L, hdiv, hexp']
    have hL_rho (t : ℝ) : salamonZehnderRho (L t) =
        Circle.exp (-2 * Real.pi * D * ((t - a) / (c - a))) *
          salamonZehnderRho (hzDiagSymplectic z) := by
      dsimp only [L]
      rw [salamonZehnderRho_hzDiagSymplectic, salamonZehnderRho_hzDiagSymplectic,
        Finset.prod_mul_distrib, Finset.prod_ite_eq']
      simp
    have hL_int : circlePullbackIntegral a c (fun t ↦ salamonZehnderRho (L t) ^ 2) = -2 * D := by
      let ρ₀ : Circle := salamonZehnderRho (hzDiagSymplectic z)
      have hsq (t : ℝ) : salamonZehnderRho (L t) ^ 2 =
          Circle.exp (-4 * Real.pi * D * ((t - a) / (c - a)) + 2 * Complex.arg ρ₀) := by
        have h21 : Circle.exp (-2 * Real.pi * D * ((t - a) / (c - a))) ^ 2 =
            Circle.exp (-4 * Real.pi * D * ((t - a) / (c - a))) := by
          rw [← Circle.exp_natCast_mul]; congr 1; push_cast; ring
        have h22 : ρ₀ ^ 2 = Circle.exp (2 * Complex.arg ρ₀) := by
          conv_lhs => rw [← Circle.exp_arg ρ₀]
          rw [← Circle.exp_natCast_mul, Nat.cast_ofNat]
        rw [hL_rho, mul_pow, h21, h22, Circle.exp_add]
      rw [circlePullbackIntegral_congr hac.le (fun t _ ↦ hsq t),
        circlePullbackIntegral_eq_lift_sub hac.le (by fun_prop) (fun _ _ ↦ rfl)]
      have hdiv : (c - a) / (c - a) = 1 := div_self (sub_ne_zero.mpr hac.ne')
      rw [sub_self, zero_div, mul_zero, zero_add, hdiv, mul_one]
      have hsub : -4 * Real.pi * D + 2 * Complex.arg ρ₀ - 2 * Complex.arg ρ₀ =
          -4 * Real.pi * D := by ring
      rw [hsub]
      field_simp [Real.pi_ne_zero]; ring
    let P : ℝ → Matrix.symplecticGroup n ℝ := fun t ↦ if t < c then L t else P₀ t
    have hP_cont : ContinuousOn P (Icc a b) := by
      rw [← Icc_union_Icc_eq_Icc hac.le hcb.le,
        continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc]
      refine ⟨hL_cont.congr fun t ht ↦ ?_, hP₀_cont.congr fun t ht ↦ by simp [P, not_lt.mpr ht.1]⟩
      by_cases hlt : t < c
      · simp [P, hlt]
      · simp [P, le_antisymm ht.2 (not_lt.mp hlt), hL_c, hP₀_c]
    refine ⟨P, hP_cont, ?_, ?_, ?_⟩
    · simp [P, hac, hL_a]
    · simp [P, not_lt.mpr hcb.le, hP₀_b]
    · have hcontL : ContinuousOn (fun t ↦ salamonZehnderRho (P t) ^ 2) (Icc a b) :=
        (continuous_salamonZehnderRho.comp_continuousOn hP_cont).pow 2
      have hP_left : EqOn (fun t ↦ salamonZehnderRho (P t) ^ 2)
          (fun t ↦ salamonZehnderRho (L t) ^ 2) (Icc a c) := fun t ht ↦ by
        by_cases hlt : t < c
        · simp [P, hlt]
        · have htc : t = c := le_antisymm ht.2 (not_lt.mp hlt)
          subst htc; simp [P, hL_c, hP₀_c]
      have hP_right : EqOn (fun t ↦ salamonZehnderRho (P t) ^ 2)
          (fun t ↦ salamonZehnderRho (P₀ t) ^ 2) (Icc c b) := fun t ht ↦ by
        simp [P, not_lt.mpr ht.1]
      rw [← circlePullbackIntegral_add_adjacent hac.le hcb.le hcontL,
        circlePullbackIntegral_congr hac.le hP_left,
        circlePullbackIntegral_congr hcb.le hP_right, hL_int, hP₀_int]
      ring

/-- Existence of a `HZLoopExtension` for any continuous symplectic path `M` on `[a, b]`. -/
theorem exists_hzLoopExtension {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ} (_hab : a ≤ b)
    {M : ℝ → Matrix.symplecticGroup n ℝ} (_hM : ContinuousOn M (Icc a b)) :
    Nonempty (HZLoopExtension a b M) := by
  obtain ⟨eigA, hEigA⟩ := exists_multiset_eq_map_fin (card_normFirstKindEigenvalues (M a))
  obtain ⟨eigB, hEigB⟩ := exists_multiset_eq_map_fin (card_normFirstKindEigenvalues (M b))
  obtain ⟨init, hInitCont, hInitL, hInitR, hInitInt⟩ :=
    exists_zero_integral_path_from_diag (a := a - 2) (b := a) (by linarith) hEigA
  obtain ⟨finRev, hFinCont, hFinL, hFinR, hFinInt⟩ :=
    exists_zero_integral_path_from_diag (a := b) (b := b + 2) (by linarith) hEigB
  let fin : ℝ → Matrix.symplecticGroup n ℝ := fun t ↦ finRev (2 * b + 2 - t)
  have hFin_cont : ContinuousOn fin (Icc b (b + 2)) :=
    hFinCont.comp (by fun_prop) fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hFin_int : circlePullbackIntegral b (b + 2) (fun t ↦ salamonZehnderRho (fin t) ^ 2) = 0 := by
    have hfinRev_sq : ContinuousOn (fun t ↦ salamonZehnderRho (finRev t) ^ 2) (Icc b (b + 2)) :=
      (continuous_salamonZehnderRho.comp_continuousOn hFinCont).pow 2
    obtain ⟨θ, hθ_cont, -, hθ_exp⟩ := exists_continuousOn_lift (by linarith : b ≤ b + 2)
      hfinRev_sq (Complex.arg (salamonZehnderRho (finRev b) ^ 2))
      (Circle.exp_arg (salamonZehnderRho (finRev b) ^ 2))
    have hinv' : (θ (b + 2) - θ b) / (2 * Real.pi) = 0 := by
      rw [← circlePullbackIntegral_eq_lift_sub (by linarith : b ≤ b + 2) hθ_cont hθ_exp, hFinInt]
    have hθ_rev : ContinuousOn (fun t ↦ θ (2 * b + 2 - t)) (Icc b (b + 2)) :=
      hθ_cont.comp (by fun_prop) fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hexp_fin : ∀ t ∈ Icc b (b + 2),
        Circle.exp (θ (2 * b + 2 - t)) = salamonZehnderRho (fin t) ^ 2 := fun t ht ↦
      hθ_exp (2 * b + 2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [circlePullbackIntegral_eq_lift_sub (by linarith : b ≤ b + 2) hθ_rev hexp_fin,
      show 2 * b + 2 - (b + 2) = b by ring, show 2 * b + 2 - b = b + 2 by ring,
      show (θ b - θ (b + 2)) / (2 * Real.pi) = -((θ (b + 2) - θ b) / (2 * Real.pi)) by ring,
      hinv', neg_zero]
  let ε : ℝ := by
    classical exact if hne : Nonempty n then
      ((Finset.univ.image (fun j : n ↦
        min (hzHalfAngle (eigA j)).1 (hzHalfAngle (eigB j)).1)).min'
        (Finset.image_nonempty.mpr Finset.univ_nonempty)) / 2
    else 1
  have hε_pos : 0 < ε := by
    classical dsimp only [ε]; split_ifs with hne
    · refine half_pos ((Finset.lt_min'_iff _ _).mpr ?_)
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨j, _, rfl⟩ := hx
      exact lt_min (hzHalfAngle_fst_mem_Ioc (eigA j)).1 (hzHalfAngle_fst_mem_Ioc (eigB j)).1
    · exact zero_lt_one
  have hε_lt (j : n) : ε < (hzHalfAngle (eigA j)).1 ∧ ε < (hzHalfAngle (eigB j)).1 := by
    classical have hne : Nonempty n := ⟨j⟩
    have hle : 2 * ε ≤ min (hzHalfAngle (eigA j)).1 (hzHalfAngle (eigB j)).1 := by
      have : ε = ((Finset.univ.image (fun k : n ↦
          min (hzHalfAngle (eigA k)).1 (hzHalfAngle (eigB k)).1)).min'
          (Finset.image_nonempty.mpr Finset.univ_nonempty)) / 2 := by simp [ε, hne]
      rw [this]; linarith [Finset.min'_le _ _ (Finset.mem_image_of_mem (fun k : n ↦
        min (hzHalfAngle (eigA k)).1 (hzHalfAngle (eigB k)).1) (Finset.mem_univ j))]
    exact ⟨by linarith [min_le_left (hzHalfAngle (eigA j)).1 (hzHalfAngle (eigB j)).1],
      by linarith [min_le_right (hzHalfAngle (eigA j)).1 (hzHalfAngle (eigB j)).1]⟩
  let ang : ℝ → n → ℝ := fun t j ↦
    (1 - (t - (b + 2))) *
        ((hzHalfAngle (eigB j)).1 + Real.pi * ((hzHalfAngle (eigB j)).2 : ℝ) - ε) +
      (t - (b + 2)) *
        ((hzHalfAngle (eigA j)).1 + Real.pi * ((hzHalfAngle (eigB j)).2 : ℝ) - ε)
  let closing : ℝ → Matrix.symplecticGroup n ℝ :=
    fun t ↦ hzDiagSymplectic fun j ↦ Circle.exp (ang t j)
  have hclos_cont : ContinuousOn closing (Icc (b + 2) (b + 3)) := by
    refine continuous_hzDiagSymplectic.continuousOn.comp (continuous_pi fun j ↦ ?_).continuousOn
      (mapsTo_univ _ _)
    exact Circle.isCoveringMap_exp.continuous.comp (by fun_prop)
  have hclos_X : ∀ t ∈ Icc (b + 2) (b + 3), closing t ∈ symplecticNoPlusMinusOne n := fun t ht ↦ by
    rw [mem_noPlusMinusOne_iff_hzDiagSymplectic]; intro j
    have hs0 : 0 ≤ t - (b + 2) := by linarith [ht.1]
    have hs1 : t - (b + 2) ≤ 1 := by linarith [ht.2]
    have hA_lo := (hε_lt j).1; have hB_lo := (hε_lt j).2
    have hA_hi := (hzHalfAngle_fst_mem_Ioc (eigA j)).2
    have hB_hi := (hzHalfAngle_fst_mem_Ioc (eigB j)).2
    have hlin_lo :
        0 < (1 - (t - (b + 2))) * (hzHalfAngle (eigB j)).1 +
          (t - (b + 2)) * (hzHalfAngle (eigA j)).1 - ε := by
      have h1 : (1 - (t - (b + 2))) * ε < (1 - (t - (b + 2))) * (hzHalfAngle (eigB j)).1 ∨
          (t - (b + 2)) * ε < (t - (b + 2)) * (hzHalfAngle (eigA j)).1 := by
        by_cases h0 : t - (b + 2) = 0
        · left; simp only [h0, sub_zero, one_mul]; exact hB_lo
        · right; exact mul_lt_mul_of_pos_left hA_lo (lt_of_le_of_ne hs0 (Ne.symm h0))
      have h2 : (1 - (t - (b + 2))) * ε ≤ (1 - (t - (b + 2))) * (hzHalfAngle (eigB j)).1 :=
        mul_le_mul_of_nonneg_left hB_lo.le (by linarith)
      have h3 : (t - (b + 2)) * ε ≤ (t - (b + 2)) * (hzHalfAngle (eigA j)).1 :=
        mul_le_mul_of_nonneg_left hA_lo.le hs0
      rcases h1 with h1 | h1 <;> linarith
    have hlin_hi :
        (1 - (t - (b + 2))) * (hzHalfAngle (eigB j)).1 +
          (t - (b + 2)) * (hzHalfAngle (eigA j)).1 - ε < Real.pi := by
      have h1 : (1 - (t - (b + 2))) * (hzHalfAngle (eigB j)).1 ≤
          (1 - (t - (b + 2))) * Real.pi :=
        mul_le_mul_of_nonneg_left hB_hi (by linarith)
      have h2 : (t - (b + 2)) * (hzHalfAngle (eigA j)).1 ≤ (t - (b + 2)) * Real.pi :=
        mul_le_mul_of_nonneg_left hA_hi hs0
      linarith [hε_pos]
    have hang_eq : ang t j =
        Real.pi * ((hzHalfAngle (eigB j)).2 : ℝ) +
          ((1 - (t - (b + 2))) * (hzHalfAngle (eigB j)).1 +
            (t - (b + 2)) * (hzHalfAngle (eigA j)).1 - ε) := by
      dsimp only [ang]; ring
    have hlo : Real.pi * ((hzHalfAngle (eigB j)).2 : ℝ) < ang t j := by linarith
    have hhi : ang t j < Real.pi * ((hzHalfAngle (eigB j)).2 : ℝ) + Real.pi := by linarith
    have hne (k : ℤ) (hk : ang t j = k * Real.pi) : False := by
      have hr : (hzHalfAngle (eigB j)).2 = 0 ∨ (hzHalfAngle (eigB j)).2 = 1 := by omega
      rcases hr with hr | hr
      · rw [hr] at hlo hhi; norm_num at hlo hhi
        have hk0 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < k)
        have hk1 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
        omega
      · rw [hr] at hlo hhi; norm_num at hlo hhi
        have hk1 : (1 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (1 : ℝ) < k)
        have hk2 : k < (2 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 2)
        omega
    refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (h1.trans Circle.exp_zero.symm)
      exact hne (2 * m) (by push_cast; linarith)
    · have hexp_pi : (-1 : Circle) = Circle.exp Real.pi :=
        Subtype.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hm1.trans hexp_pi)
      exact hne (1 + 2 * m) (by push_cast; linarith)
  refine ⟨⟨eigA, eigB, hEigA, hEigB, init, hInitCont, hInitL, hInitR, hInitInt,
    fin, hFin_cont, ?_, ?_, hFin_int, ε, hε_pos, fun j ↦ (hε_lt j).1, fun j ↦ (hε_lt j).2,
    closing, hclos_cont, hclos_X, ?_, ?_⟩⟩
  · simp [fin, show 2 * b + 2 - b = b + 2 by ring, hFinR]
  · simp [fin, show 2 * b + 2 - (b + 2) = b by ring, hFinL]
  · dsimp only [closing]; rw [← hzDiagSymplectic_mul]; congr 1; funext j
    simp only [ang, sub_self, sub_zero, one_mul, zero_mul, add_zero]
    rw [sub_eq_neg_add, Circle.exp_add, exp_hzHalfAngle]
  · dsimp only [closing]; rw [← hzDiagSymplectic_mul]; congr 1; funext j
    simp only [ang, show b + 3 - (b + 2) = 1 by ring, sub_self, zero_mul, one_mul, zero_add]
    rw [sub_eq_neg_add, Circle.exp_add]

private lemma hzLoopExtension_integral_eq {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    (E : HZLoopExtension a b M) :
    circlePullbackIntegral (a - 2) (b + 3) (hzLoopConcat E) =
      circlePullbackIntegral a b (fun t ↦ salamonZehnderRho (M t) ^ 2) +
        (∑ j : n, (hzHalfAngle (E.eigA j)).1 / Real.pi) -
        (∑ j : n, (hzHalfAngle (E.eigB j)).1 / Real.pi) := by
  let S : ℝ × ℝ → Circle := fun p ↦
    salamonZehnderRho (hzDiagSymplectic (fun _ ↦ Circle.exp (-p.2)) * hzLoopTotal E p.1) ^ 2
  have hS_cont : ContinuousOn S (Icc (a - 2) (b + 2) ×ˢ Icc 0 E.eps) := by
    have hmul : ContinuousOn (fun p : ℝ × ℝ ↦
        hzDiagSymplectic (fun _ ↦ Circle.exp (-p.2)) * hzLoopTotal E p.1)
        (Icc (a - 2) (b + 2) ×ˢ Icc 0 E.eps) := by
      refine ContinuousOn.mul ?_ ((continuousOn_hzLoopTotal hab hM E).comp continuousOn_fst
        fun _ hp ↦ hp.1)
      exact continuous_hzDiagSymplectic.continuousOn.comp
        (continuous_pi fun _ ↦ Circle.isCoveringMap_exp.continuous.comp
          continuous_snd.neg).continuousOn (mapsTo_univ _ _)
    exact ((continuous_salamonZehnderRho.comp_continuousOn hmul).pow 2)
  have hrect := circlePullbackIntegral_rectangle (by linarith : a - 2 ≤ b + 2) E.hEpsPos.le hS_cont
  have hvert (z : n → Circle) :
      circlePullbackIntegral 0 E.eps (fun u ↦
        salamonZehnderRho (hzDiagSymplectic (fun _ ↦ Circle.exp (-u)) * hzDiagSymplectic z) ^ 2) =
      -(Fintype.card n : ℝ) * E.eps / Real.pi := by
    let pz : Circle := ∏ i : n, z i
    have heq (u : ℝ) : salamonZehnderRho
        (hzDiagSymplectic (fun _ ↦ Circle.exp (-u)) * hzDiagSymplectic z) ^ 2 =
        Circle.exp (-2 * (Fintype.card n : ℝ) * u + 2 * Complex.arg pz) := by
      have h1 : Circle.exp (-u) ^ (2 * Fintype.card n) =
          Circle.exp (-2 * (Fintype.card n : ℝ) * u) := by
        rw [← Circle.exp_natCast_mul]; congr 1; push_cast; ring
      have h2 : pz ^ 2 = Circle.exp (2 * Complex.arg pz) := by
        conv_lhs => rw [← Circle.exp_arg pz]
        rw [← Circle.exp_natCast_mul, Nat.cast_ofNat]
      rw [← hzDiagSymplectic_mul, salamonZehnderRho_hzDiagSymplectic, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, mul_pow, ← pow_mul, mul_comm (Fintype.card n) 2,
        h1, show (∏ i : n, z i) = pz from rfl, h2, Circle.exp_add]
    rw [circlePullbackIntegral_congr E.hEpsPos.le (fun u _ ↦ heq u),
      circlePullbackIntegral_eq_lift_sub E.hEpsPos.le (by fun_prop) (fun _ _ ↦ rfl)]
    simp only [mul_zero, zero_add]
    have hsub : -2 * (Fintype.card n : ℝ) * E.eps + 2 * Complex.arg pz - 2 * Complex.arg pz =
        -2 * (Fintype.card n : ℝ) * E.eps := by ring
    rw [hsub]
    field_simp [Real.pi_ne_zero]
  have hleft_vert : circlePullbackIntegral 0 E.eps (fun u ↦ S (a - 2, u)) =
      -(Fintype.card n : ℝ) * E.eps / Real.pi := by
    simpa [S, hzLoopTotal_left E] using hvert E.eigA
  have hright_vert : circlePullbackIntegral 0 E.eps (fun u ↦ S (b + 2, u)) =
      -(Fintype.card n : ℝ) * E.eps / Real.pi := by
    simpa [S, hzLoopTotal_right hab E] using hvert E.eigB
  have hbot_eq : circlePullbackIntegral (a - 2) (b + 2) (fun t ↦ S (t, 0)) =
      circlePullbackIntegral a b (fun t ↦ salamonZehnderRho (M t) ^ 2) := by
    have h0 : ∀ t, S (t, 0) = salamonZehnderRho (hzLoopTotal E t) ^ 2 := fun t ↦ by
      have h1 : hzDiagSymplectic (fun _ : n ↦ (1 : Circle)) = 1 :=
        Subtype.ext (by simp [hzDiagSymplectic, coe_unitaryInclusion])
      simp [S, h1]
    rw [circlePullbackIntegral_congr (by linarith) (fun t _ ↦ h0 t)]
    have htot_cont : ContinuousOn (fun t ↦ salamonZehnderRho (hzLoopTotal E t) ^ 2)
        (Icc (a - 2) (b + 2)) :=
      (continuous_salamonZehnderRho.comp_continuousOn (continuousOn_hzLoopTotal hab hM E)).pow 2
    rw [← circlePullbackIntegral_add_adjacent (by linarith : a - 2 ≤ b) (by linarith : b ≤ b + 2)
        htot_cont,
      ← circlePullbackIntegral_add_adjacent (by linarith : a - 2 ≤ a) hab
        (htot_cont.mono (Icc_subset_Icc_right (by linarith))),
      circlePullbackIntegral_congr (by linarith : a - 2 ≤ a) (fun t ht ↦ by
        by_cases hlt : t < a
        · rw [hzLoopTotal_eq_of_lt_a E hlt]
        · have hta : t = a := le_antisymm ht.2 (not_lt.mp hlt)
          subst hta; rw [hzLoopTotal_eq_of_Icc E ⟨le_rfl, hab⟩, ← E.hInitialRight]),
      E.hInitialInt, zero_add,
      circlePullbackIntegral_congr hab (fun t ht ↦ by rw [hzLoopTotal_eq_of_Icc E ht]),
      circlePullbackIntegral_congr (by linarith : b ≤ b + 2) (fun t ht ↦ by
        rw [hzLoopTotal_eq_of_gt_b hab E ht.1]),
      E.hFinalInt, add_zero]
  have htop_eq : circlePullbackIntegral (a - 2) (b + 2) (fun t ↦ S (t, E.eps)) =
      circlePullbackIntegral a b (fun t ↦ salamonZehnderRho (M t) ^ 2) := by
    linarith [hrect, hbot_eq, hleft_vert, hright_vert]
  let ang : ℝ → n → ℝ := fun t j ↦
    (1 - (t - (b + 2))) * ((hzHalfAngle (E.eigB j)).1 + Real.pi * ((hzHalfAngle (E.eigB j)).2 : ℝ) -
      E.eps) + (t - (b + 2)) * ((hzHalfAngle (E.eigA j)).1 +
      Real.pi * ((hzHalfAngle (E.eigB j)).2 : ℝ) - E.eps)
  let P_lin : ℝ → Matrix.symplecticGroup n ℝ := fun t ↦
    hzDiagSymplectic fun j ↦ Circle.exp (ang t j)
  have hP_cont : ContinuousOn P_lin (Icc (b + 2) (b + 3)) :=
    continuous_hzDiagSymplectic.continuousOn.comp
      (continuous_pi fun j ↦ Circle.isCoveringMap_exp.continuous.comp (by fun_prop)).continuousOn
      (mapsTo_univ _ _)
  have hP_X : ∀ t ∈ Icc (b + 2) (b + 3), P_lin t ∈ symplecticNoPlusMinusOne n := fun t ht ↦ by
    rw [mem_noPlusMinusOne_iff_hzDiagSymplectic]; intro j
    have hs0 : 0 ≤ t - (b + 2) := by linarith [ht.1]
    have hs1 : t - (b + 2) ≤ 1 := by linarith [ht.2]
    have hA_lo := E.hEpsLtA j; have hB_lo := E.hEpsLtB j
    have hA_hi := (hzHalfAngle_fst_mem_Ioc (E.eigA j)).2
    have hB_hi := (hzHalfAngle_fst_mem_Ioc (E.eigB j)).2
    have hlin_lo :
        (1 - (t - (b + 2))) * (hzHalfAngle (E.eigB j)).1 +
          (t - (b + 2)) * (hzHalfAngle (E.eigA j)).1 - E.eps > 0 := by
      have h1 : (1 - (t - (b + 2))) * E.eps < (1 - (t - (b + 2))) * (hzHalfAngle (E.eigB j)).1 ∨
          (t - (b + 2)) * E.eps < (t - (b + 2)) * (hzHalfAngle (E.eigA j)).1 := by
        by_cases h0 : t - (b + 2) = 0
        · left; simp only [h0, sub_zero, one_mul]; exact hB_lo
        · right; exact mul_lt_mul_of_pos_left hA_lo (lt_of_le_of_ne hs0 (Ne.symm h0))
      have h2 : (1 - (t - (b + 2))) * E.eps ≤ (1 - (t - (b + 2))) * (hzHalfAngle (E.eigB j)).1 :=
        mul_le_mul_of_nonneg_left hB_lo.le (by linarith)
      have h3 : (t - (b + 2)) * E.eps ≤ (t - (b + 2)) * (hzHalfAngle (E.eigA j)).1 :=
        mul_le_mul_of_nonneg_left hA_lo.le hs0
      rcases h1 with h1 | h1 <;> linarith
    have hlin_hi :
        (1 - (t - (b + 2))) * (hzHalfAngle (E.eigB j)).1 +
          (t - (b + 2)) * (hzHalfAngle (E.eigA j)).1 - E.eps < Real.pi := by
      have h1 : (1 - (t - (b + 2))) * (hzHalfAngle (E.eigB j)).1 ≤
          (1 - (t - (b + 2))) * Real.pi :=
        mul_le_mul_of_nonneg_left hB_hi (by linarith)
      have h2 : (t - (b + 2)) * (hzHalfAngle (E.eigA j)).1 ≤ (t - (b + 2)) * Real.pi :=
        mul_le_mul_of_nonneg_left hA_hi hs0
      linarith [E.hEpsPos]
    have hang_eq : ang t j =
        Real.pi * ((hzHalfAngle (E.eigB j)).2 : ℝ) +
          ((1 - (t - (b + 2))) * (hzHalfAngle (E.eigB j)).1 +
            (t - (b + 2)) * (hzHalfAngle (E.eigA j)).1 - E.eps) := by
      dsimp only [ang]; ring
    have hlo : Real.pi * ((hzHalfAngle (E.eigB j)).2 : ℝ) < ang t j := by linarith
    have hhi : ang t j < Real.pi * ((hzHalfAngle (E.eigB j)).2 : ℝ) + Real.pi := by linarith
    have hne (k : ℤ) (hk : ang t j = k * Real.pi) : False := by
      have hr : (hzHalfAngle (E.eigB j)).2 = 0 ∨ (hzHalfAngle (E.eigB j)).2 = 1 := by omega
      rcases hr with hr | hr
      · rw [hr] at hlo hhi; norm_num at hlo hhi
        have hk0 : (0 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (0 : ℝ) < k)
        have hk1 : k < (1 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 1)
        omega
      · rw [hr] at hlo hhi; norm_num at hlo hhi
        have hk1 : (1 : ℤ) < k := by exact_mod_cast (by nlinarith [Real.pi_pos] : (1 : ℝ) < k)
        have hk2 : k < (2 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (k : ℝ) < 2)
        omega
    refine ⟨fun h1 ↦ ?_, fun hm1 ↦ ?_⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (h1.trans Circle.exp_zero.symm)
      exact hne (2 * m) (by push_cast; linarith)
    · have hexp_pi : (-1 : Circle) = Circle.exp Real.pi :=
        Subtype.ext (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (hm1.trans hexp_pi)
      exact hne (1 + 2 * m) (by push_cast; linarith)
  have hclos_left : E.closingPath (b + 2) = P_lin (b + 2) := by
    rw [E.hClosingLeft, ← hzDiagSymplectic_mul]; congr 1; funext j
    simp only [ang, sub_self, sub_zero, one_mul, zero_mul, add_zero]
    rw [sub_eq_neg_add, Circle.exp_add, exp_hzHalfAngle]
  have hclos_right : E.closingPath (b + 3) = P_lin (b + 3) := by
    rw [E.hClosingRight, ← hzDiagSymplectic_mul]; congr 1; funext j
    simp only [ang, show b + 3 - (b + 2) = 1 by ring, sub_self, zero_mul, one_mul, zero_add]
    simp only [sub_eq_neg_add, Circle.exp_add]
  have hP_int : circlePullbackIntegral (b + 2) (b + 3)
        (fun t ↦ salamonZehnderRho (E.closingPath t) ^ 2) =
      (∑ j : n, (hzHalfAngle (E.eigA j)).1 / Real.pi) -
        (∑ j : n, (hzHalfAngle (E.eigB j)).1 / Real.pi) := by
    rw [circlePullbackIntegral_rho_sq_eq_of_path_in_X (by linarith) E.hClosingCont hP_cont
      E.hClosingX hP_X hclos_left hclos_right]
    have hrho_Plin (t : ℝ) : salamonZehnderRho (P_lin t) ^ 2 =
        Circle.exp (∑ j : n, 2 * ang t j) := by
      rw [salamonZehnderRho_hzDiagSymplectic, ← Finset.prod_pow]
      clear * -; induction (Finset.univ : Finset n) using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        have h2j : Circle.exp (ang t j) ^ 2 = Circle.exp (2 * ang t j) := by
          rw [← Circle.exp_natCast_mul, Nat.cast_ofNat]
        rw [Finset.prod_insert hj, Finset.sum_insert hj, h2j, ih, Circle.exp_add]
    rw [circlePullbackIntegral_congr (by linarith) (fun t _ ↦ hrho_Plin t),
      circlePullbackIntegral_eq_lift_sub (by linarith) (by fun_prop) (fun _ _ ↦ rfl)]
    have ha_val (j : n) : ang (b + 3) j = (hzHalfAngle (E.eigA j)).1 +
        Real.pi * ((hzHalfAngle (E.eigB j)).2 : ℝ) - E.eps := by
      simp [ang, show b + 3 - (b + 2) = 1 by ring]
    have hb_val (j : n) : ang (b + 2) j = (hzHalfAngle (E.eigB j)).1 +
        Real.pi * ((hzHalfAngle (E.eigB j)).2 : ℝ) - E.eps := by
      simp [ang]
    simp_rw [ha_val, hb_val, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [Real.pi_ne_zero]; ring
  have hcongr_left : EqOn (hzLoopConcat E) (fun t ↦ S (t, E.eps)) (Icc (a - 2) (b + 2)) :=
    fun t ht ↦ by simp only [hzLoopConcat, ht.2, ↓reduceIte, S]
  have hcongr_right : EqOn (hzLoopConcat E)
      (fun t ↦ salamonZehnderRho (E.closingPath t) ^ 2) (Icc (b + 2) (b + 3)) := fun t ht ↦ by
    by_cases hle : t ≤ b + 2
    · have htb : t = b + 2 := le_antisymm hle ht.1
      subst htb
      simp only [hzLoopConcat, le_refl, ↓reduceIte, hzLoopTotal_right hab E, E.hClosingLeft]
    · simp only [hzLoopConcat, hle, ↓reduceIte]
  rw [← circlePullbackIntegral_add_adjacent (by linarith : a - 2 ≤ b + 2)
      (by linarith : b + 2 ≤ b + 3) (hzLoopConcat_continuousOn hab hM E),
    circlePullbackIntegral_congr (by linarith : a - 2 ≤ b + 2) hcongr_left,
    circlePullbackIntegral_congr (by linarith : b + 2 ≤ b + 3) hcongr_right,
    htop_eq, hP_int]
  ring

/-- Sum of canonical angles `θ#_j ∈ [0, 2π)` of squared normalized first-kind eigenvalues
`(λ#_j / |λ#_j|)²` of `M ∈ Sp(2n, ℝ)`. -/
def hzCanonicalAngleSum {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : ℝ :=
  ((normFirstKindEigenvalues M).map (fun z ↦ circleCanonicalAngle (z ^ 2))).sum

theorem hzCanonicalAngleSum_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    hzCanonicalAngleSum M =
      ((normFirstKindEigenvalues M).map (fun z ↦ circleCanonicalAngle (z ^ 2))).sum := rfl

/-- Normalized endpoint jump count `h#(M)` counting first-kind eigenvalues satisfying
`(λ#_j / |λ#_j|)² = +1`. -/
def hzNormSqOneCount {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) : ℕ :=
  ((normFirstKindEigenvalues M).map (fun z ↦ circleOneIndicator (z ^ 2))).sum

theorem hzNormSqOneCount_def {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    hzNormSqOneCount M =
      ((normFirstKindEigenvalues M).map (fun z ↦ circleOneIndicator (z ^ 2))).sum := rfl

theorem hzNormSqOneCount_eq_count {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    hzNormSqOneCount M = by
      classical exact Multiset.count (1 : Circle) ((normFirstKindEigenvalues M).map (· ^ 2)) := by
  classical
  rw [hzNormSqOneCount_def, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
    Multiset.card_map]
  induction (normFirstKindEigenvalues M) using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
    by_cases ha : a ^ 2 = 1
    · simp [ha, ih, eq_comm, Nat.add_comm]
    · simp [ha, Ne.symm ha, circleOneIndicator_of_ne_one, ih]

private lemma sum_hzHalfAngle_div_pi_eq {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix.symplecticGroup n ℝ} {eig : n → Circle}
    (hEig : normFirstKindEigenvalues M = Finset.univ.val.map eig) :
    (∑ j : n, (hzHalfAngle (eig j)).1 / Real.pi) =
      hzCanonicalAngleSum M / (2 * Real.pi) + (hzNormSqOneCount M : ℝ) := by
  have h1 : (∑ j : n, (hzHalfAngle (eig j)).1 / Real.pi) =
      ∑ j : n, (circleCanonicalAngle (eig j ^ 2) / (2 * Real.pi) +
        (circleOneIndicator (eig j ^ 2) : ℝ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : eig j ^ 2 = 1
    · rw [hj, circleCanonicalAngle_one, circleOneIndicator_one]
      have h2 := two_mul_hzHalfAngle_fst_of_sq_eq_one hj
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      rw [show (hzHalfAngle (eig j)).1 = Real.pi by linarith, div_self hpi]
      ring
    · rw [circleOneIndicator_of_ne_one hj, ← two_mul_hzHalfAngle_fst_of_sq_ne_one hj]
      field_simp [Real.pi_ne_zero]; ring
  rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_eq_multiset_sum,
    Finset.sum_eq_multiset_sum, hzCanonicalAngleSum_def, hzNormSqOneCount_def, hEig,
    Multiset.map_map, Multiset.map_map, Function.comp_def, Function.comp_def]
  simp

/-- **Well-definedness of Her–Zhong's loop degree**: every `HZLoopExtension a b M` produces the
exact same loop degree, completely independent of the auxiliary paths `initialPath`, `finalPath`,
`closingPath`, the perturbation `eps`, and the ordering `eigA, eigB` of normalized first-kind
eigenvalues. -/
theorem hzLoopExtension_degree_eq {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    (E : HZLoopExtension a b M) :
    (Circle.degree ((pathOfContinuousOnIcc (by linarith : a - 2 ≤ b + 3)
        (hzLoopConcat_continuousOn hab hM E)).cast rfl (hzLoopConcat_closed hab E)) : ℝ) =
      circlePullbackIntegral a b (fun t ↦ salamonZehnderRho (M t) ^ 2) +
        (hzCanonicalAngleSum (M a) - hzCanonicalAngleSum (M b)) / (2 * Real.pi) +
        ((hzNormSqOneCount (M a) : ℝ) - (hzNormSqOneCount (M b) : ℝ)) := by
  rw [← circlePullbackIntegral_eq_degree (by linarith) (hzLoopConcat_continuousOn hab hM E)
      (hzLoopConcat_closed hab E),
    hzLoopExtension_integral_eq hab hM E, sum_hzHalfAngle_div_pi_eq E.hEigA,
    sum_hzHalfAngle_div_pi_eq E.hEigB]
  ring

/-- **Her–Zhong Maslov index** `μ_HZ(t ↦ M(t)) ∈ ℤ` on `[a, b]` (`a ≤ b`) for a continuous
symplectic path `M : ℝ → Sp(2n, ℝ)`, defined as the degree of any Her–Zhong loop extension. -/
noncomputable def hzMaslovIndex {n : Type*} [Fintype n] [DecidableEq n] (a b : ℝ)
    (M : ℝ → Matrix.symplecticGroup n ℝ) : ℤ := by
  classical exact if hab : a ≤ b then
    if hM : ContinuousOn M (Icc a b) then
      let E := (exists_hzLoopExtension hab hM).some
      Circle.degree ((pathOfContinuousOnIcc (by linarith : a - 2 ≤ b + 3)
        (hzLoopConcat_continuousOn hab hM E)).cast rfl (hzLoopConcat_closed hab E))
    else 0
  else 0

theorem hzMaslovIndex_eq_degree_of_hzLoopExtension {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    (E : HZLoopExtension a b M) :
    hzMaslovIndex a b M =
      Circle.degree ((pathOfContinuousOnIcc (by linarith : a - 2 ≤ b + 3)
        (hzLoopConcat_continuousOn hab hM E)).cast rfl (hzLoopConcat_closed hab E)) := by
  classical
  have hdef : hzMaslovIndex a b M =
      Circle.degree ((pathOfContinuousOnIcc (by linarith : a - 2 ≤ b + 3)
        (hzLoopConcat_continuousOn hab hM (exists_hzLoopExtension hab hM).some)).cast rfl
        (hzLoopConcat_closed hab (exists_hzLoopExtension hab hM).some)) := by
    simp [hzMaslovIndex, hab, hM]
  apply Int.cast_injective (α := ℝ)
  rw [hdef, hzLoopExtension_degree_eq hab hM (exists_hzLoopExtension hab hM).some,
    hzLoopExtension_degree_eq hab hM E]

end HZDefinition

/-! ### 3. `Theorem \ref{thmHZ}` and the Hyperbolic `h#` Counterexample -/

section TheoremHZ

/-- **`Theorem \ref{thmHZ}`** (integral-plus-endpoint formula for `μ_HZ`): for any continuous
(in particular continuous piecewise-smooth) path `M : [a, b] → Sp(2n, ℝ)`,
`μ_HZ(M) = ∫_a^b (ρ(M)²) + ∑_j (θ#_j(a) - θ#_j(b)) / (2π) + (h#(a) - h#(b))`. -/
theorem hzMaslovIndex_eq_integral_add_endpoint {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ}
    (hM : ContinuousOn M (Icc a b)) :
    (hzMaslovIndex a b M : ℝ) =
      circlePullbackIntegral a b (fun t ↦ salamonZehnderRho (M t) ^ 2) +
        (hzCanonicalAngleSum (M a) - hzCanonicalAngleSum (M b)) / (2 * Real.pi) +
        ((hzNormSqOneCount (M a) : ℝ) - (hzNormSqOneCount (M b) : ℝ)) := by
  let E := (exists_hzLoopExtension hab hM).some
  rw [hzMaslovIndex_eq_degree_of_hzLoopExtension hab hM E, hzLoopExtension_degree_eq hab hM E]

/-- **Literal unit-modulus specialization of `Theorem \ref{thmHZ}`**: when all first-kind
eigenvalues at `a` and `b` have modulus `1` (e.g. `M a, M b ∈ K(U(n))`), the normalized count
`hzNormSqOneCount` equals the literal unnormalized count `Multiset.count (1 : ℂ) (λ#_j²)`. -/
theorem hzMaslovIndex_eq_integral_add_endpoint_of_norm_one {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ}
    (hM : ContinuousOn M (Icc a b))
    (ha : ∀ z ∈ firstKindEigenvalues (M a), ‖z‖ = 1)
    (hb : ∀ z ∈ firstKindEigenvalues (M b), ‖z‖ = 1) :
    (hzMaslovIndex a b M : ℝ) =
      circlePullbackIntegral a b (fun t ↦ salamonZehnderRho (M t) ^ 2) +
        (hzCanonicalAngleSum (M a) - hzCanonicalAngleSum (M b)) / (2 * Real.pi) +
        ((Multiset.count (1 : ℂ) ((firstKindEigenvalues (M a)).map (· ^ 2)) : ℝ) -
          (Multiset.count (1 : ℂ) ((firstKindEigenvalues (M b)).map (· ^ 2)) : ℝ)) := by
  have hsum_eq : ∀ s : Multiset ℂ, (∀ z ∈ s, ‖z‖ = 1) →
      (s.map (fun z ↦ circleOneIndicator (complexNormalizeToCircle z ^ 2))).sum =
        (s.filter (fun z ↦ 1 = z ^ 2)).card := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons z t ih =>
      have hnz : ‖z‖ = 1 := hs z (Multiset.mem_cons_self z t)
      have hn : (complexNormalizeToCircle z : ℂ) = z := by
        rw [complexNormalizeToCircle_of_norm_eq_one hnz]
      have hsq : complexNormalizeToCircle z ^ 2 = 1 ↔ z ^ 2 = 1 := by
        constructor <;> intro h
        · have hc := congrArg (Subtype.val : Circle → ℂ) h
          simpa [hn] using hc
        · apply Subtype.ext; simpa [hn] using h
      have hih := ih fun w hw ↦ hs w (Multiset.mem_cons_of_mem hw)
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
      by_cases h1 : z ^ 2 = 1
      · simp [h1, hsq.mpr h1, hih, Nat.add_comm]
      · simp [Ne.symm h1, circleOneIndicator_of_ne_one (hsq.not.mpr h1), hih]
  have hcnt (P : Matrix.symplecticGroup n ℝ) (hP : ∀ z ∈ firstKindEigenvalues P, ‖z‖ = 1) :
      hzNormSqOneCount P = Multiset.count (1 : ℂ) ((firstKindEigenvalues P).map (· ^ 2)) := by
    rw [hzNormSqOneCount_def, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
      Multiset.card_map]
    have hnorm : normFirstKindEigenvalues P =
        (firstKindEigenvalues P).map complexNormalizeToCircle := rfl
    rw [hnorm, Multiset.map_map]
    exact hsum_eq (firstKindEigenvalues P) hP
  rw [hzMaslovIndex_eq_integral_add_endpoint hab hM, hcnt (M a) ha, hcnt (M b) hb]

private lemma normFirstKindEigenvalues_eq {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix.symplecticGroup n ℝ) :
    normFirstKindEigenvalues M = (firstKindEigenvalues M).map complexNormalizeToCircle := rfl

/-- **Erratum witness for `Theorem \ref{thmHZ}`** (`n = Fin 1`, `[0, 1]`): the smooth diagonal
hyperbolic path `M(t) = diag(1 + t², (1 + t²)⁻¹)` has `μ_HZ = 0`, `∫ ρ² = 0`, and `θ#_1 = 0`, while
the literal unnormalized count `#{j | λ#_j(t)² = +1}` equals `1` at `t = 0` (`λ#_1(0) = 1`) and
`0` at `t = 1` (`λ#_1(1) = 1/2`), making the unnormalized right-hand side equal `1 ≠ 0`. -/
theorem thmHZ_unnormalized_count_counterexample :
    ∃ M : ℝ → Matrix.symplecticGroup (Fin 1) ℝ,
      ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) ∧
      IsPiecewiseSmoothOn 0 1 (fun t ↦ (M t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) ∧
      hzMaslovIndex 0 1 M = 0 ∧
      circlePullbackIntegral 0 1 (fun t ↦ salamonZehnderRho (M t) ^ 2) +
        (hzCanonicalAngleSum (M 0) - hzCanonicalAngleSum (M 1)) / (2 * Real.pi) +
        ((Multiset.count (1 : ℂ) ((firstKindEigenvalues (M 0)).map (· ^ 2)) : ℝ) -
          (Multiset.count (1 : ℂ) ((firstKindEigenvalues (M 1)).map (· ^ 2)) : ℝ)) = 1 := by
  let M : ℝ → Matrix.symplecticGroup (Fin 1) ℝ := fun t ↦
    ⟨Matrix.fromBlocks (((1 + t ^ 2) : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
        (((1 + t ^ 2)⁻¹ : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)), by
      rw [mem_symplecticGroup_iff_symplecticJ]
      have hpos : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
      suffices (1 + t ^ 2) * (1 + t ^ 2)⁻¹ = 1 ∧ (1 + t ^ 2)⁻¹ * (1 + t ^ 2) = 1 by
        ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
          simp [symplecticJ_eq_neg_J, Matrix.J, Matrix.mul_apply, Fintype.sum_sum_type,
            this.1, this.2]
      exact ⟨mul_inv_cancel₀ hpos, inv_mul_cancel₀ hpos⟩⟩
  have hM_cd : ContDiff ℝ ⊤ (fun t ↦ (M t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) := by
    let fbL : (ℝ × ℝ) →L[ℝ] Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
      { toLinearMap :=
          { toFun := fun p ↦ Matrix.fromBlocks (p.1 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0
              (p.2 • (1 : Matrix (Fin 1) (Fin 1) ℝ))
            map_add' := fun _ _ ↦ by
              ext (i | i) (j | j) <;> simp [add_smul]
            map_smul' := fun _ _ ↦ by
              ext (i | i) (j | j) <;> simp [mul_assoc] }
        cont := continuous_matrix fun i j ↦ by
          rcases i with i | i <;> rcases j with j | j <;> (fin_cases i; fin_cases j)
          · simp only [fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
              mul_one]; fun_prop
          · simp [continuous_const]
          · simp [continuous_const]
          · simp only [fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
              mul_one]; fun_prop }
    have h1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ (1 : ℝ) + t ^ 2) :=
      contDiff_const.add (contDiff_id.pow 2)
    have h2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ ((1 : ℝ) + t ^ 2)⁻¹) :=
      h1.inv fun t ↦ by positivity
    exact fbL.contDiff.comp (h1.prodMk h2)
  have hM_pws : IsPiecewiseSmoothOn 0 1
      (fun t ↦ (M t : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)) :=
    ContDiff.isPiecewiseSmoothOn le_top hM_cd
  have hM_cont : ContinuousOn M (Icc 0 1) :=
    Topology.IsInducing.subtypeVal.continuousOn_iff.mpr hM_cd.continuous.continuousOn
  have hroots (t : ℝ) :
      ((M t).1.map Complex.ofReal).charpoly =
        (X - C (((1 + t ^ 2 : ℝ) : ℂ))) * (X - C (((1 + t ^ 2)⁻¹ : ℝ) : ℂ)) := by
    have hdet : ((M t).1.map Complex.ofReal).charmatrix =
        (Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ X - C (((1 + t ^ 2 : ℝ) : ℂ)))
          (fun _ : Fin 1 ↦ X - C (((1 + t ^ 2)⁻¹ : ℝ) : ℂ)))) := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.charmatrix, M]
    rw [Matrix.charpoly, hdet, Matrix.det_diagonal, Fintype.prod_sum_type,
      Finset.univ_unique, Finset.prod_singleton, Finset.prod_singleton]
    rfl
  have hEig0 : firstKindEigenvalues (M 0) = {(1 : ℂ)} := by
    have hr : ((M 0).1.map Complex.ofReal).charpoly.roots = {(1 : ℂ), (1 : ℂ)} := by
      rw [hroots 0]
      have h10 : ((1 + (0 : ℝ) ^ 2 : ℝ) : ℂ) = 1 := by norm_num
      have h11 : (((1 + (0 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = 1 := by norm_num
      rw [h10, h11, Polynomial.roots_mul
        (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) (Polynomial.X_sub_C_ne_zero 1)),
        Polynomial.roots_X_sub_C]
      rfl
    have hcard := card_firstKindEigenvalues (M 0)
    rw [Fintype.card_fin] at hcard
    have hmem : ∀ z ∈ firstKindEigenvalues (M 0), z = 1 := fun z hz ↦ by
      have hz' := mem_roots_of_mem_firstKindEigenvalues hz
      rw [hr] at hz'
      exact (Multiset.mem_cons.mp hz').elim id fun h ↦ Multiset.mem_singleton.mp h
    rw [Multiset.eq_replicate_of_mem hmem, hcard]; rfl
  have hEig1 : firstKindEigenvalues (M 1) = {((2 : ℝ)⁻¹ : ℂ)} := by
    have hr : ((M 1).1.map Complex.ofReal).charpoly.roots = {(2 : ℂ), ((2 : ℝ)⁻¹ : ℂ)} := by
      rw [hroots 1]
      have h20 : ((1 + (1 : ℝ) ^ 2 : ℝ) : ℂ) = 2 := by norm_num
      have h21 : (((1 + (1 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) = ((2 : ℝ)⁻¹ : ℂ) := by norm_num
      rw [h20, h21, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero (2 : ℂ))
        (Polynomial.X_sub_C_ne_zero ((2 : ℝ)⁻¹ : ℂ))),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      rfl
    have hcard := card_firstKindEigenvalues (M 1)
    rw [Fintype.card_fin] at hcard
    have h1 : firstKindMult (M 1) ((2 : ℝ)⁻¹ : ℂ) = 1 := by
      rw [firstKindMult_of_norm_lt_one (M 1) (by norm_num), finrank_symplecticGenEigenspace,
        ← Polynomial.count_roots, hr, Multiset.insert_eq_cons, Multiset.count_cons_of_ne
        (by norm_num), Multiset.count_singleton]; simp
    have hmem : ∀ z ∈ firstKindEigenvalues (M 1), z = ((2 : ℝ)⁻¹ : ℂ) := fun z hz ↦ by
      have hcnt : 1 ≤ (firstKindEigenvalues (M 1)).count ((2 : ℝ)⁻¹ : ℂ) := by
        rw [count_firstKindEigenvalues, h1]
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem (Multiset.count_pos.mp hcnt)
      rw [hs, Multiset.card_cons] at hcard
      have hs0 : s = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [hs, hs0] at hz; simpa using hz
    rw [Multiset.eq_replicate_of_mem hmem, hcard]; rfl
  have hρ_const : ∀ t ∈ Icc (0 : ℝ) 1, salamonZehnderRho (M t) = 1 := fun t _ ↦ by
    have hcard := card_firstKindEigenvalues (M t)
    rw [Fintype.card_fin] at hcard
    have hpos : ∀ z ∈ firstKindEigenvalues (M t), ∃ r : ℝ, 0 < r ∧ z = r := fun z hz ↦ by
      have hz' := mem_roots_of_mem_firstKindEigenvalues hz
      rw [hroots t] at hz'
      have hne : (X - C (((1 + t ^ 2 : ℝ) : ℂ))) * (X - C (((1 + t ^ 2)⁻¹ : ℝ) : ℂ)) ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
      rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
        Multiset.mem_add] at hz'
      rcases hz' with h | h
      · rw [Multiset.mem_singleton] at h; exact ⟨1 + t ^ 2, by positivity, h⟩
      · rw [Multiset.mem_singleton] at h
        exact ⟨(1 + t ^ 2)⁻¹, by positivity, h⟩
    have hcard_pos : 0 < (firstKindEigenvalues (M t)).card := by omega
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
    obtain ⟨r, hr_pos, rfl⟩ := hpos z hz
    have hnorm : complexNormalizeToCircle (r : ℂ) = 1 := by
      apply Subtype.ext
      rw [coe_complexNormalizeToCircle_of_ne_zero (Complex.ofReal_ne_zero.mpr hr_pos.ne'),
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        div_self (Complex.ofReal_ne_zero.mpr hr_pos.ne'), Circle.coe_one]
    have heq : firstKindEigenvalues (M t) = {(r : ℂ)} := by
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hz
      rw [hs, Multiset.card_cons] at hcard
      have hs0 : s = 0 := Multiset.card_eq_zero.mp (by omega)
      rw [hs, hs0]; rfl
    rw [salamonZehnderRho_def, normFirstKindEigenvalues_eq, heq, Multiset.map_singleton,
      Multiset.prod_singleton, hnorm]
  have hnorm0 : normFirstKindEigenvalues (M 0) = {(1 : Circle)} := by
    rw [normFirstKindEigenvalues_eq, hEig0, Multiset.map_singleton,
      complexNormalizeToCircle_of_norm_eq_one (by simp)]; rfl
  have hnorm1 : normFirstKindEigenvalues (M 1) = {(1 : Circle)} := by
    rw [normFirstKindEigenvalues_eq, hEig1, Multiset.map_singleton]
    congr 1; apply Subtype.ext
    rw [coe_complexNormalizeToCircle_of_ne_zero (by norm_num), Circle.coe_one]
    norm_num
  have hhz0 : hzMaslovIndex 0 1 M = 0 := by
    apply Int.cast_injective (α := ℝ)
    rw [hzMaslovIndex_eq_integral_add_endpoint zero_le_one hM_cont,
      circlePullbackIntegral_congr zero_le_one (fun t ht ↦ by rw [hρ_const t ht, one_pow]),
      circlePullbackIntegral_const, hzCanonicalAngleSum_def, hzCanonicalAngleSum_def,
      hzNormSqOneCount_def, hzNormSqOneCount_def, hnorm0, hnorm1]
    simp
  refine ⟨M, hM_cd, hM_pws, hhz0, ?_⟩
  have hne2 : (1 : ℂ) ≠ ((2 : ℝ)⁻¹ : ℂ) ^ 2 := by
    intro h
    have h4 : (1 : ℂ) = ((4 : ℝ)⁻¹ : ℂ) := by
      calc (1 : ℂ) = ((2 : ℝ)⁻¹ : ℂ) ^ 2 := h
        _ = ((4 : ℝ)⁻¹ : ℂ) := by norm_num
    have h4r := congrArg Complex.re h4
    norm_num at h4r
  have hcnt0 : Multiset.count (1 : ℂ) ((firstKindEigenvalues (M 0)).map (· ^ 2)) = 1 := by
    rw [hEig0]; simp
  have hcnt1 : Multiset.count (1 : ℂ) ((firstKindEigenvalues (M 1)).map (· ^ 2)) = 0 := by
    rw [hEig1, Multiset.map_singleton, Multiset.count_singleton]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hne2
  rw [circlePullbackIntegral_congr zero_le_one (fun t ht ↦ by rw [hρ_const t ht, one_pow]),
    circlePullbackIntegral_const, hzCanonicalAngleSum_def, hzCanonicalAngleSum_def,
    hnorm0, hnorm1, hcnt0, hcnt1]
  simp

end TheoremHZ

/-! ### 4. Strong Symplectic Invariance and Algebraic Laws of `hzMaslovIndex` -/

section InvarianceAndAlgebraicLaws

/-- **Strong symplectic invariance of `hzMaslovIndex`** (Remark on p. 4):
`μ_HZ(t ↦ N(t) M(t) N(t)⁻¹) = μ_HZ(t ↦ M(t))` for any continuous paths
`M, N : [a, b] → Sp(2n, ℝ)` (`a ≤ b`). -/
theorem hzMaslovIndex_conj {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ} (hab : a ≤ b)
    {M N : ℝ → Matrix.symplecticGroup n ℝ} (hM : ContinuousOn M (Icc a b))
    (hN : ContinuousOn N (Icc a b)) :
    hzMaslovIndex a b (fun t ↦ N t * M t * (N t)⁻¹) = hzMaslovIndex a b M := by
  have hconj : ContinuousOn (fun t ↦ N t * M t * (N t)⁻¹) (Icc a b) :=
    (hN.mul hM).mul (continuousOn_symplecticGroup_inv hN)
  apply Int.cast_injective (α := ℝ)
  rw [hzMaslovIndex_eq_integral_add_endpoint hab hconj,
    hzMaslovIndex_eq_integral_add_endpoint hab hM,
    circlePullbackIntegral_congr hab (fun t _ ↦ by rw [salamonZehnderRho_conj]),
    hzCanonicalAngleSum_def, hzCanonicalAngleSum_def, hzCanonicalAngleSum_def,
    hzCanonicalAngleSum_def, hzNormSqOneCount_def, hzNormSqOneCount_def,
    hzNormSqOneCount_def, hzNormSqOneCount_def,
    normFirstKindEigenvalues_conj, normFirstKindEigenvalues_conj]

/-- **Concatenation additivity of `hzMaslovIndex`** across `[a, c]` and `[c, b]` (`a ≤ c ≤ b`). -/
theorem hzMaslovIndex_add_adjacent {n : Type*} [Fintype n] [DecidableEq n] {a c b : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ}
    (hM : ContinuousOn M (Icc a b)) :
    hzMaslovIndex a c M + hzMaslovIndex c b M = hzMaslovIndex a b M := by
  apply Int.cast_injective (α := ℝ); push_cast
  have hsq : ContinuousOn (fun t ↦ salamonZehnderRho (M t) ^ 2) (Icc a b) :=
    (continuous_salamonZehnderRho.comp_continuousOn hM).pow 2
  rw [hzMaslovIndex_eq_integral_add_endpoint hac (hM.mono (Icc_subset_Icc_right hcb)),
    hzMaslovIndex_eq_integral_add_endpoint hcb (hM.mono (Icc_subset_Icc_left hac)),
    hzMaslovIndex_eq_integral_add_endpoint (hac.trans hcb) hM,
    ← circlePullbackIntegral_add_adjacent hac hcb hsq]
  ring

/-- **Constant-path vanishing** of `hzMaslovIndex`. -/
@[simp] theorem hzMaslovIndex_const {n : Type*} [Fintype n] [DecidableEq n] {a b : ℝ}
    (hab : a ≤ b) (M₀ : Matrix.symplecticGroup n ℝ) :
    hzMaslovIndex a b (fun _ ↦ M₀) = 0 := by
  apply Int.cast_injective (α := ℝ)
  rw [hzMaslovIndex_eq_integral_add_endpoint hab continuousOn_const, circlePullbackIntegral_const]
  simp

/-- **Symplectic direct-sum additivity** of `hzMaslovIndex`. -/
theorem hzMaslovIndex_symplecticDiamond {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] {a b : ℝ} (hab : a ≤ b) {M₁ : ℝ → Matrix.symplecticGroup n ℝ}
    {M₂ : ℝ → Matrix.symplecticGroup m ℝ} (hM₁ : ContinuousOn M₁ (Icc a b))
    (hM₂ : ContinuousOn M₂ (Icc a b)) :
    hzMaslovIndex a b (fun t ↦ symplecticDiamond (M₁ t) (M₂ t)) =
      hzMaslovIndex a b M₁ + hzMaslovIndex a b M₂ := by
  have hdiam_cont : ContinuousOn (fun t ↦ symplecticDiamond (M₁ t) (M₂ t)) (Icc a b) := by
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    have hM₁_entry (p q : n ⊕ n) : ContinuousOn (fun t ↦ (M₁ t).1 p q) (Icc a b) :=
      ((continuous_apply q).comp (continuous_apply p :
        Continuous (fun A : Matrix (n ⊕ n) (n ⊕ n) ℝ ↦ A p))).comp_continuousOn
      ((continuous_subtype_val :
          Continuous (fun A : Matrix.symplecticGroup n ℝ ↦
            (A : Matrix (n ⊕ n) (n ⊕ n) ℝ))).comp_continuousOn hM₁)
    have hM₂_entry (p q : m ⊕ m) : ContinuousOn (fun t ↦ (M₂ t).1 p q) (Icc a b) :=
      ((continuous_apply q).comp (continuous_apply p :
        Continuous (fun A : Matrix (m ⊕ m) (m ⊕ m) ℝ ↦ A p))).comp_continuousOn
      ((continuous_subtype_val :
          Continuous (fun A : Matrix.symplecticGroup m ℝ ↦
            (A : Matrix (m ⊕ m) (m ⊕ m) ℝ))).comp_continuousOn hM₂)
    rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
      simp [coe_symplecticDiamond, Matrix.symplecticSum_def, Equiv.sumSumSumComm,
        hM₁_entry, hM₂_entry, continuousOn_const]
  have hang (t : ℝ) : hzCanonicalAngleSum (symplecticDiamond (M₁ t) (M₂ t)) =
      hzCanonicalAngleSum (M₁ t) + hzCanonicalAngleSum (M₂ t) := by
    rw [hzCanonicalAngleSum_def, hzCanonicalAngleSum_def, hzCanonicalAngleSum_def,
      normFirstKindEigenvalues_symplecticDiamond, Multiset.map_add, Multiset.sum_add]
  have hcnt (t : ℝ) : hzNormSqOneCount (symplecticDiamond (M₁ t) (M₂ t)) =
      hzNormSqOneCount (M₁ t) + hzNormSqOneCount (M₂ t) := by
    rw [hzNormSqOneCount_def, hzNormSqOneCount_def, hzNormSqOneCount_def,
      normFirstKindEigenvalues_symplecticDiamond, Multiset.map_add, Multiset.sum_add]
  apply Int.cast_injective (α := ℝ); push_cast
  have hsq1 : ContinuousOn (fun t ↦ salamonZehnderRho (M₁ t) ^ 2) (Icc a b) :=
    (continuous_salamonZehnderRho.comp_continuousOn hM₁).pow 2
  have hsq2 : ContinuousOn (fun t ↦ salamonZehnderRho (M₂ t) ^ 2) (Icc a b) :=
    (continuous_salamonZehnderRho.comp_continuousOn hM₂).pow 2
  rw [hzMaslovIndex_eq_integral_add_endpoint hab hdiam_cont,
    hzMaslovIndex_eq_integral_add_endpoint hab hM₁,
    hzMaslovIndex_eq_integral_add_endpoint hab hM₂,
    circlePullbackIntegral_congr hab (fun t _ ↦ by
      rw [salamonZehnderRho_symplecticDiamond, mul_pow]),
    circlePullbackIntegral_mul hab hsq1 hsq2,
    hang a, hang b, hcnt a, hcnt b]
  push_cast; ring

end InvarianceAndAlgebraicLaws

/-! ### 5. Section 7 Crossing-Number Formula for `hzMaslovIndex` -/

section Section7Crossing

/-- **Section 7 crossing-number formula for `μ_HZ`** (`\label{sect7}`, line 1410): if continuous
paths `ζ_j : [a, b] → S¹` parameterize `normFirstKindEigenvalues (M t)` along `[a, b]`, then
`μ_HZ(t ↦ M(t)) = ∑_j N(t ↦ ζ_j(t)²)`. -/
theorem hzMaslovIndex_eq_sum_circleCrossingNumber {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a ≤ b) {M : ℝ → Matrix.symplecticGroup n ℝ}
    (hM : ContinuousOn M (Icc a b)) {ζ : n → ℝ → Circle}
    (hζ : ∀ j : n, ContinuousOn (ζ j) (Icc a b))
    (hroots : ∀ t ∈ Icc a b, normFirstKindEigenvalues (M t) = Finset.univ.val.map fun j ↦ ζ j t) :
    hzMaslovIndex a b M = ∑ j : n, circleCrossingNumber a b (fun t ↦ ζ j t ^ 2) := by
  have ha := left_mem_Icc.mpr hab; have hb := right_mem_Icc.mpr hab
  have htor := torusCrossingNumber_eq_prod_integral_add_endpoint hab
    (f := fun t j ↦ ζ j t ^ 2) (fun j ↦ (hζ j).pow 2)
  have hρ_eq (t : ℝ) (ht : t ∈ Icc a b) :
      salamonZehnderRho (M t) ^ 2 = ∏ j : n, ζ j t ^ 2 := by
    rw [salamonZehnderRho_def, hroots t ht, ← Finset.prod_eq_multiset_prod, Finset.prod_pow]
  have hang (t : ℝ) (ht : t ∈ Icc a b) :
      hzCanonicalAngleSum (M t) = ∑ j : n, circleCanonicalAngle (ζ j t ^ 2) := by
    rw [hzCanonicalAngleSum_def, hroots t ht, Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl
  have hcnt (t : ℝ) (ht : t ∈ Icc a b) :
      hzNormSqOneCount (M t) = ∑ j : n, circleOneIndicator (ζ j t ^ 2) := by
    rw [hzNormSqOneCount_def, hroots t ht, Multiset.map_map, Finset.sum_eq_multiset_sum]; rfl
  apply Int.cast_injective (α := ℝ)
  rw [hzMaslovIndex_eq_integral_add_endpoint hab hM,
    ← torusCrossingNumber_def a b (fun t j ↦ ζ j t ^ 2), htor,
    circlePullbackIntegral_congr hab hρ_eq, hang a ha, hang b hb, hcnt a ha, hcnt b hb]
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

end Section7Crossing

end Papers.arxiv_2609_03061
