module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Jisun Park, Bartolomeo
   Stellato, "Learning Distributionally Robust First-Order Methods for Convex Optimization",
   arXiv:2605.06585 (v2), https://arxiv.org/abs/2605.06585. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.Duality
public import Papers.arxiv_2605_06585.Core
import PaperLib.Optimization.Conic.SecondOrderCone

/-! # Generalized Conic-LP Engine and Appendix A.1 PEP Duality
PSD-extended conic-LP engine for `(PEP)` and `(DRO-PEP)` plus Appendix A.1 `(PEP)` duality of
Ranjan, Park, and Stellato (`arXiv:2605.06585v2`).
## Main declarations
* `genPepXiSet`, `genPepDualFeasible`, `genPepSlater`, `genPep_weak_duality`,
  `genPep_strong_duality_core`: PSD-extended `(PEP)` engine.
* `GenDroDualTuple`, `genDroDualFeasible`, `genDroPrimalFeasible`, `genDroCone`, `genDroOp`,
  `genDroPrimal_conicDual_equiv`, `genDro_strong_duality_core`: `(DRO-PEP)` engine.
* `PepDualVar`, `IsPepDualFeasible`, `pepPrimalVal`, `pepDualVal`, `HasPepPrimalSlater`,
  `pep_strong_duality_of_hasPepPrimalSlater`: Appendix A.1 `(PEP)`.
## Source correspondence
* Appendices A.1--A.4 (`\label{appendix:pep}`, `prob:dro-pep-dual`, `lem:dro-p-d-strong-duality`,
  `appendix:extended_dual_dro_pep`) of `arXiv:2605.06585v2`.
## Formalization notes
None. -/
public section
open Filter MeasureTheory ProperCone Topology
open Matrix (SymmFrobenius)
open scoped ENNReal InnerProductSpace MatrixOrder NNReal
namespace Papers.arxiv_2605_06585
section ConeHelpers
private local instance instFiniteDimensionalWithLp {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] : FiniteDimensional ℝ (WithLp 2 V) :=
  (WithLp.linearEquiv 2 ℝ V).symm.finiteDimensional
private lemma prodLp_ext {A B : Type*} {x y : WithLp 2 (A × B)} (h1 : x.fst = y.fst)
    (h2 : x.snd = y.snd) : x = y := (WithLp.equiv 2 _).injective (Prod.ext h1 h2)
private lemma inner_prodLp_symm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x y : WithLp 2 (E × F)) :
    inner ℝ x y = inner ℝ x.fst y.fst + inner ℝ x.snd y.snd := WithLp.prod_inner_apply x y
private noncomputable def nonnegRealCone : ProperCone ℝ ℝ :=
  { carrier := Set.Ici 0, add_mem' ha hb := add_nonneg ha hb, zero_mem' := le_rfl
    smul_mem' c _ ha := mul_nonneg c.2 ha, isClosed' := isClosed_Ici }
@[simp] private lemma mem_nonnegRealCone_iff {t : ℝ} : t ∈ nonnegRealCone ↔ 0 ≤ t := by
  change t ∈ Set.Ici (0 : ℝ) ↔ 0 ≤ t; rfl
private theorem mem_interior_nonnegRealCone_iff {t : ℝ} :
    t ∈ interior (nonnegRealCone : Set ℝ) ↔ 0 < t := by
  rw [show (nonnegRealCone : Set ℝ) = Set.Ici 0 by ext s; exact mem_nonnegRealCone_iff,
    interior_Ici, Set.mem_Ioi]
@[simp] private theorem innerDual_nonnegRealCone :
    innerDual (nonnegRealCone : Set ℝ) = nonnegRealCone := by
  ext y; simp only [mem_innerDual, SetLike.mem_coe, mem_nonnegRealCone_iff]
  exact ⟨fun h ↦ by simpa using h zero_le_one, fun hy x hx ↦ mul_nonneg hy hx⟩
private theorem innerDual_top_eq_bot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : innerDual ((⊤ : ProperCone ℝ E) : Set E) = ⊥ := by
  ext y; rw [mem_innerDual, ProperCone.mem_bot]
  refine ⟨fun h ↦ norm_eq_zero.mp ?_, fun hy x _ ↦ by rw [hy, inner_zero_right]⟩
  have hneg := h (x := -y) trivial
  rw [inner_neg_left, real_inner_self_eq_norm_sq, neg_nonneg] at hneg; nlinarith [norm_nonneg y]
private noncomputable def piLpCone (ι : Type*) {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (C : ProperCone ℝ H) : ProperCone ℝ (PiLp 2 (fun _ : ι ↦ H)) :=
  { carrier := {x | ∀ i, x i ∈ C}, add_mem' ha hb i := C.add_mem (ha i) (hb i)
    zero_mem' _ := C.zero_mem, smul_mem' c _ ha i := C.smul_mem (ha i) c.2, isClosed' := by
      rw [show {x : PiLp 2 (fun _ : ι ↦ H) | ∀ i, x i ∈ C} =
        ⋂ i, {x : PiLp 2 (fun _ : ι ↦ H) | x i ∈ C} by ext x; simp]
      exact isClosed_iInter fun i ↦ C.isClosed.preimage (PiLp.continuous_apply 2 _ i) }
@[simp] private lemma mem_piLpCone_iff {ι H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {C : ProperCone ℝ H} {x : PiLp 2 (fun _ : ι ↦ H)} :
    x ∈ piLpCone ι C ↔ ∀ i, x i ∈ C := by
  change x ∈ {z : PiLp 2 (fun _ : ι ↦ H) | ∀ i, z i ∈ C} ↔ ∀ i, x i ∈ C; rfl
private theorem mem_interior_piLpCone_iff {ι H : Type*} [Finite ι] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {C : ProperCone ℝ H} {x : PiLp 2 (fun _ : ι ↦ H)} :
    x ∈ interior (piLpCone ι C : Set _) ↔ ∀ i, x i ∈ interior (C : Set H) := by
  let _ := Fintype.ofFinite ι
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ H)).toHomeomorph
  rw [show (piLpCone ι C : Set _) = e ⁻¹' Set.pi Set.univ fun _ ↦ (C : Set H) by ext z; simp [e],
    ← e.preimage_interior, Set.mem_preimage, interior_pi_set Set.finite_univ, Set.mem_univ_pi]; rfl
@[simp] private theorem innerDual_piLpCone (ι : Type*) [Fintype ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (C : ProperCone ℝ H) :
    innerDual (piLpCone ι C : Set _) = piLpCone ι (innerDual (C : Set H)) := by
  classical
  ext y; rw [mem_innerDual, mem_piLpCone_iff]; refine ⟨fun h i z hz ↦ ?_, fun hy x hx ↦ ?_⟩
  · have h₀ : 0 ≤ inner ℝ (PiLp.single 2 i z) y := h (mem_piLpCone_iff.mpr fun j ↦ by
      rcases eq_or_ne j i with rfl | hji; · simpa using hz
      · simp [hji])
    rw [PiLp.inner_apply, Finset.sum_eq_single i] at h₀; · simpa using h₀
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · change 0 ≤ inner ℝ x y; rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ hy i ((mem_piLpCone_iff.mp hx) i)
private noncomputable def onesVec (M : ℕ) : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (fun _ ↦ 1)
private noncomputable def idSymmFrobenius (D : ℕ) : SymmFrobenius (Fin D) :=
  SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
private theorem onesVec_mem_interior_nonnegOrthant (M : ℕ) :
    onesVec M ∈ interior (nonnegOrthant (Fin M) : Set _) := by
  rw [mem_interior_nonnegOrthant_iff]; intro m; simp [onesVec]
private theorem idSymmFrobenius_mem_interior_psdCone (D : ℕ) :
    idSymmFrobenius D ∈ interior (psdCone (Fin D) : Set _) :=
  mem_interior_psdCone_iff.mpr Matrix.PosDef.one
private lemma pepObj_linearGrowth {K M : ℕ} (P : PepProgram K M) (ξ : LiftedSpace K) :
    |P.obj ξ| ≤ |P.obj 0| + (‖P.cObj‖ : ℝ) * ‖ξ‖ := by
  have hdiff : |P.obj ξ - P.obj 0| ≤ (‖P.cObj‖ : ℝ) * ‖ξ‖ := by
    simpa [Real.dist_eq, dist_zero_right] using P.lipschitzWith_obj.dist_le_mul ξ 0
  linarith [abs_sub_abs_le_abs_sub (P.obj ξ) (P.obj 0)]
private lemma posDef_zero_fin_zero : (0 : Matrix (Fin 0) (Fin 0) ℝ).PosDef :=
  ⟨Matrix.isHermitian_zero, fun x hx ↦ False.elim (hx (Subsingleton.elim x 0))⟩
end ConeHelpers
/-- Feasible lifted support set `{ξ ∈ P.xiSet | hMat ξ ∈ psdCone (Fin D)}` of extended `(PEP)`. -/
def genPepXiSet {K M D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) : Set (LiftedSpace K) :=
  {ξ ∈ P.xiSet | hMat ξ ∈ psdCone (Fin D)}
theorem genPepXiSet_def {K M D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) :
    genPepXiSet P hMat = {ξ ∈ P.xiSet | hMat ξ ∈ psdCone (Fin D)} := by rfl
@[simp, grind =] theorem mem_genPepXiSet_iff {K M D : ℕ} {P : PepProgram K M}
    {hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)} {ξ : LiftedSpace K} :
    ξ ∈ genPepXiSet P hMat ↔ ξ ∈ P.xiSet ∧ hMat ξ ∈ psdCone (Fin D) := by rfl
/-- Dual feasibility predicate for PSD-extended `(PEP)` with multiplier `H ⪰ 0`. -/
def genPepDualFeasible {K M D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) (τ : ℝ) (y : EuclideanSpace ℝ (Fin M))
    (H : SymmFrobenius (Fin D)) : Prop :=
  0 ≤ τ ∧ y ∈ nonnegOrthant (Fin M) ∧ H ∈ psdCone (Fin D) ∧
    (-P.lmi.adjoint y - hMat.adjoint H + τ • P.cInit - P.cObj).fst ∈ psdCone (Fin (K + 2)) ∧
    (-P.lmi.adjoint y - hMat.adjoint H + τ • P.cInit - P.cObj).snd = 0
@[simp, grind =] theorem genPepDualFeasible_iff {K M D : ℕ} {P : PepProgram K M}
    {hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)} {τ : ℝ} {y : EuclideanSpace ℝ (Fin M)}
    {H : SymmFrobenius (Fin D)} :
    genPepDualFeasible P hMat τ y H ↔ 0 ≤ τ ∧ y ∈ nonnegOrthant (Fin M) ∧ H ∈ psdCone (Fin D) ∧
      (-P.lmi.adjoint y - hMat.adjoint H + τ • P.cInit - P.cObj).fst ∈ psdCone (Fin (K + 2)) ∧
      (-P.lmi.adjoint y - hMat.adjoint H + τ • P.cInit - P.cObj).snd = 0 := by rfl
/-- Strict primal Slater feasibility for `genPepXiSet P hMat`. -/
def genPepSlater {K M D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) : Prop :=
  ∃ ξ₀ : LiftedSpace K, ξ₀.fst.toMatrix.PosDef ∧ (∀ m, 0 < (P.lmi ξ₀).ofLp m) ∧
    inner ℝ P.cInit ξ₀ + P.c0 < 0 ∧ (hMat ξ₀).toMatrix.PosDef
@[simp, grind =] theorem genPepSlater_iff {K M D : ℕ} {P : PepProgram K M}
    {hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)} : genPepSlater P hMat ↔
      ∃ ξ₀ : LiftedSpace K, ξ₀.fst.toMatrix.PosDef ∧ (∀ m, 0 < (P.lmi ξ₀).ofLp m) ∧
        inner ℝ P.cInit ξ₀ + P.c0 < 0 ∧ (hMat ξ₀).toMatrix.PosDef := by rfl
/-- Weak duality for PSD-extended `(PEP)`: `P.obj ξ ≤ -P.c0 * τ`. -/
theorem genPep_weak_duality {K M D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) {ξ : LiftedSpace K} {τ : ℝ}
    {y : EuclideanSpace ℝ (Fin M)} {H : SymmFrobenius (Fin D)}
    (hξ : ξ ∈ genPepXiSet P hMat) (hv : genPepDualFeasible P hMat τ y H) : P.obj ξ ≤ -P.c0 * τ := by
  rcases hξ with ⟨⟨hG, hlmi, hcinit⟩, hHξ⟩; rcases hv with ⟨hτ, hy, hH, hS_fst, hS_snd⟩
  let S : LiftedSpace K := -P.lmi.adjoint y - hMat.adjoint H + τ • P.cInit - P.cObj
  have hS_nonneg : 0 ≤ inner ℝ S ξ := by
    rw [inner_prodLp_symm, show S.snd = 0 from hS_snd, inner_zero_left, add_zero]
    exact inner_nonneg_of_mem_psdCone hS_fst hG
  have hy_nonneg : 0 ≤ inner ℝ y (P.lmi ξ) := by
    rw [← (isSelfDual_nonnegOrthant (Fin M)).innerDual_eq, mem_innerDual] at hy
    rw [real_inner_comm]; exact hy hlmi
  have hS_expand : inner ℝ S ξ = -inner ℝ y (P.lmi ξ) - inner ℝ H (hMat ξ) +
      τ * inner ℝ P.cInit ξ - P.obj ξ := by
    dsimp only [S]; rw [inner_sub_left, inner_add_left, inner_sub_left, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
      inner_smul_left, RCLike.conj_to_real, PepProgram.obj_apply]
  nlinarith [inner_nonneg_of_mem_psdCone hH hHξ]
private abbrev GenPepDualSpace (M D : ℕ) :=
  WithLp 2 (EuclideanSpace ℝ (Fin M) × WithLp 2 (SymmFrobenius (Fin D) × ℝ))
private abbrev GenPepPrimalSpace (K M D : ℕ) := WithLp 2 (LiftedSpace K × GenPepDualSpace M D)
private noncomputable def genPepCone (K M D : ℕ) : ProperCone ℝ (GenPepPrimalSpace K M D) :=
  ((psdCone (Fin (K + 2))).prodLp ⊤).prodLp
    ((nonnegOrthant (Fin M)).prodLp ((psdCone (Fin D)).prodLp nonnegRealCone))
private noncomputable def genPepOp {K M D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) :
    GenPepPrimalSpace K M D →L[ℝ] GenPepDualSpace M D := LinearMap.toContinuousLinearMap
  { toFun x := WithLp.toLp 2 (P.lmi x.fst - x.snd.fst,
      WithLp.toLp 2 (hMat x.fst - x.snd.snd.fst, inner ℝ P.cInit x.fst + x.snd.snd.snd))
    map_add' x₁ x₂ := prodLp_ext (by simp [map_add]; abel)
      (prodLp_ext (by simp [map_add]; abel) (by simp [inner_add_right]; ring))
    map_smul' r x := prodLp_ext (by simp [map_smul, smul_sub])
      (prodLp_ext (by simp [map_smul, smul_sub]) (by simp [inner_smul_right]; ring)) }
private theorem adjoint_genPepOp {K M D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) (u : GenPepDualSpace M D) :
    (genPepOp P hMat).adjoint u = WithLp.toLp 2 (P.lmi.adjoint u.fst + hMat.adjoint u.snd.fst +
      u.snd.snd • P.cInit, WithLp.toLp 2 (-u.fst, WithLp.toLp 2 (-u.snd.fst, u.snd.snd))) := by
  refine ext_inner_left ℝ fun x ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [genPepOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    inner_prodLp_symm, WithLp.toLp_fst, WithLp.toLp_snd, inner_sub_left, inner_neg_right,
    inner_add_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    RCLike.inner_apply, RCLike.conj_to_real]
  rw [real_inner_comm P.cInit.fst, real_inner_comm P.cInit.snd]; ring
/-- **Strong duality and dual attainment for PSD-extended `(PEP)`** under `genPepSlater P hMat`. -/
theorem genPep_strong_duality_core {K M D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D))
    (hS : genPepSlater P hMat) (hbdd : BddAbove (P.obj '' genPepXiSet P hMat)) :
    ∃ (τ : ℝ) (y : EuclideanSpace ℝ (Fin M)) (H : SymmFrobenius (Fin D)),
      genPepDualFeasible P hMat τ y H ∧ -P.c0 * τ = sSup (P.obj '' genPepXiSet P hMat) ∧
        sSup (P.obj '' genPepXiSet P hMat) =
          sInf ((fun v : ℝ × EuclideanSpace ℝ (Fin M) × SymmFrobenius (Fin D) ↦ -P.c0 * v.1) ''
            {v | genPepDualFeasible P hMat v.1 v.2.1 v.2.2}) := by
  let A := genPepOp P hMat; let K₀ := genPepCone K M D
  let b : GenPepDualSpace M D := WithLp.toLp 2 (0, WithLp.toLp 2 (0, -P.c0))
  let c : GenPepPrimalSpace K M D :=
    WithLp.toLp 2 (-P.cObj, WithLp.toLp 2 (0, WithLp.toLp 2 (0, 0)))
  let liftPt (ξ : LiftedSpace K) : GenPepPrimalSpace K M D :=
    WithLp.toLp 2 (ξ, WithLp.toLp 2 (P.lmi ξ, WithLp.toLp 2 (hMat ξ, -(inner ℝ P.cInit ξ + P.c0))))
  have hc_apply (x : GenPepPrimalSpace K M D) : inner ℝ c x = -P.obj x.fst := by
    simp [c, PepProgram.obj_apply]
  have hb_apply (u : GenPepDualSpace M D) : inner ℝ b u = -P.c0 * u.snd.snd := by simp [b, mul_comm]
  have hPepEq (ξ : LiftedSpace K) : A (liftPt ξ) = b :=
    prodLp_ext (by simp [A, genPepOp, liftPt, b])
      (prodLp_ext (by simp [A, genPepOp, liftPt, b]) (by simp [A, genPepOp, liftPt, b]; ring))
  have hSlater : K₀.HasPrimalSlater A b := by
    rcases hS with ⟨ξ₀, hG₀, hlmi₀, hcinit₀, hH₀⟩; refine ⟨liftPt ξ₀, ?_, hPepEq ξ₀⟩
    dsimp only [K₀, genPepCone]; rw [mem_interior_prodLp_iff, mem_interior_prodLp_iff,
      mem_interior_prodLp_iff, mem_interior_prodLp_iff]
    exact ⟨⟨mem_interior_psdCone_iff.mpr hG₀, by
        rw [ClosedSubmodule.coe_top, interior_univ]; trivial⟩,
      mem_interior_nonnegOrthant_iff.mpr hlmi₀, mem_interior_psdCone_iff.mpr hH₀,
      mem_interior_nonnegRealCone_iff.mpr (by simp only [liftPt, WithLp.toLp_snd]; linarith)⟩
  have hDual_iff (u : GenPepDualSpace M D) :
      u ∈ K₀.dualFeasible A c ↔ genPepDualFeasible P hMat (-u.snd.snd) u.fst u.snd.fst := by
    rw [mem_dualFeasible_iff]; change c - A.adjoint u ∈ innerDual (K₀ : Set _) ↔ _
    simp only [K₀, genPepCone, innerDual_prodLp, innerDual_psdCone, innerDual_top_eq_bot,
      (isSelfDual_nonnegOrthant (Fin M)).innerDual_eq, innerDual_nonnegRealCone, mem_prodLp_iff,
      ProperCone.mem_bot, mem_nonnegRealCone_iff]; dsimp only [A]; rw [adjoint_genPepOp]
    let d := c - WithLp.toLp 2 (P.lmi.adjoint u.fst + hMat.adjoint u.snd.fst + u.snd.snd • P.cInit,
      WithLp.toLp 2 (-u.fst, WithLp.toLp 2 (-u.snd.fst, u.snd.snd)))
    have hfst : d.fst = -P.lmi.adjoint u.fst - hMat.adjoint u.snd.fst +
        (-u.snd.snd) • P.cInit - P.cObj := by
      simp only [d, c, WithLp.sub_fst, WithLp.toLp_fst, neg_smul]; abel
    change (d.fst.fst ∈ _ ∧ d.fst.snd = 0) ∧ d.snd.fst ∈ _ ∧ d.snd.snd.fst ∈ _ ∧
      0 ≤ d.snd.snd.snd ↔ _
    rw [hfst, show d.snd.fst = u.fst by simp [d, c], show d.snd.snd.fst = u.snd.fst by simp [d, c],
      show d.snd.snd.snd = -u.snd.snd by simp [d, c], genPepDualFeasible_iff]; tauto
  have hlow : ((-sSup (P.obj '' genPepXiSet P hMat) : ℝ) : EReal) ≤ K₀.primalOptVal A b c := by
    refine le_csInf ⟨_, ⟨_, hSlater.primalFeasible_nonempty.some_mem, rfl⟩⟩ ?_
    rintro _ ⟨x, ⟨hxK, hxA⟩, rfl⟩; rw [EReal.coe_le_coe_iff, hc_apply]
    simp only [K₀, genPepCone, mem_prodLp_iff, mem_nonnegRealCone_iff] at hxK
    have h1 : P.lmi x.fst = x.snd.fst := by
      simpa [A, genPepOp, b, sub_eq_zero] using congrArg (fun z : GenPepDualSpace M D ↦ z.fst) hxA
    have h2 : hMat x.fst = x.snd.snd.fst := by
      simpa [A, genPepOp, b, sub_eq_zero] using
        congrArg (fun z : GenPepDualSpace M D ↦ z.snd.fst) hxA
    have h3 : inner ℝ P.cInit x.fst + x.snd.snd.snd = -P.c0 := by
      simpa [A, genPepOp, b] using congrArg (fun z : GenPepDualSpace M D ↦ z.snd.snd) hxA
    linarith [le_csSup hbdd ⟨x.fst, ⟨⟨hxK.1.1, h1.symm ▸ hxK.2.1, by linarith [hxK.2.2.2]⟩,
      h2.symm ▸ hxK.2.2.1⟩, rfl⟩]
  obtain ⟨uStar, huStar_opt, huStar_eq⟩ := hSlater.exists_isDualOptimal_of_bot_lt_primalOptVal
    ((EReal.bot_lt_coe _).trans_le hlow); have huStar_feas := (hDual_iff uStar).mp huStar_opt.1
  have hP_ne : (genPepXiSet P hMat).Nonempty := by
    rcases hS with ⟨ξ₀, hG₀, hlmi₀, hcinit₀, hH₀⟩
    exact ⟨ξ₀, ⟨mem_psdCone_iff.mpr hG₀.posSemidef,
      mem_nonnegOrthant_iff.mpr fun m ↦ (hlmi₀ m).le, hcinit₀.le⟩,
      mem_psdCone_iff.mpr hH₀.posSemidef⟩
  have hobj_eq : -P.c0 * (-uStar.snd.snd) = sSup (P.obj '' genPepXiSet P hMat) := by
    have hle := EReal.coe_le_coe_iff.mp (hlow.trans_eq huStar_eq.symm); rw [hb_apply] at hle
    have hmul : -P.c0 * (-uStar.snd.snd) = -(-P.c0 * uStar.snd.snd) := by ring
    exact le_antisymm (by linarith) (csSup_le (hP_ne.image _) fun _ ⟨ξ, hξ, hEq⟩ ↦
      hEq ▸ genPep_weak_duality P hMat hξ huStar_feas)
  have hdual_bdd : BddBelow ((fun v : ℝ × EuclideanSpace ℝ (Fin M) × SymmFrobenius (Fin D) ↦
      -P.c0 * v.1) '' {v | genPepDualFeasible P hMat v.1 v.2.1 v.2.2}) :=
    ⟨sSup (P.obj '' genPepXiSet P hMat), fun _ ⟨⟨τ, y, H⟩, hv, hEq⟩ ↦ hEq ▸
      csSup_le (hP_ne.image _) fun _ ⟨ξ, hξ, hEq'⟩ ↦ hEq' ▸ genPep_weak_duality P hMat hξ hv⟩
  refine ⟨-uStar.snd.snd, uStar.fst, uStar.snd.fst, huStar_feas, hobj_eq, le_antisymm
    (le_csInf ⟨_, ⟨(-uStar.snd.snd, uStar.fst, uStar.snd.fst), huStar_feas, rfl⟩⟩
      fun _ ⟨⟨τ, y, H⟩, hv, hEq⟩ ↦ hEq ▸ csSup_le (hP_ne.image _) fun _ ⟨ξ, hξ, hEq'⟩ ↦
        hEq' ▸ genPep_weak_duality P hMat hξ hv)
    (hobj_eq ▸ csInf_le hdual_bdd ⟨(-uStar.snd.snd, uStar.fst, uStar.snd.fst), huStar_feas, rfl⟩)⟩
/-- Dual variable tuple `(s, τ, X, Y, y, H, lam)` for the PSD-extended `(DRO-PEP-D)` program. -/
@[ext] structure GenDroDualTuple (K M N D : ℕ) where
  /-- Epigraph variables `s_i ∈ ℝ`. -/ s : Fin N → ℝ
  /-- Nonnegative initial-condition multipliers `τ_i ≥ 0`. -/ τ : Fin N → ℝ
  /-- Matrix Wasserstein duals `X_i`. -/ X : Fin N → SymmFrobenius (Fin (K + 2))
  /-- Vector Wasserstein duals `Y_i`. -/ Y : Fin N → EuclideanSpace ℝ (Fin (K + 1))
  /-- Nonnegative linear multipliers `y_i`. -/ y : Fin N → EuclideanSpace ℝ (Fin M)
  /-- Positive-semidefinite multipliers `H_i`. -/ H : Fin N → SymmFrobenius (Fin D)
  /-- Wasserstein norm-ball multiplier `lam ≥ 0`. -/ lam : ℝ
/-- Feasibility predicate for `GenDroDualTuple K M N D` in PSD-extended `(DRO-PEP-D)`. -/
def genDroDualFeasible {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) (ξHat : Fin N → LiftedSpace K)
    (ε : ℝ) (v : GenDroDualTuple K M N D) : Prop :=
  0 ≤ v.lam ∧ (∀ i, 0 ≤ v.τ i) ∧ (∀ i, v.y i ∈ nonnegOrthant (Fin M)) ∧
    (∀ i, v.H i ∈ psdCone (Fin D)) ∧
    (∀ i, -P.c0 * v.τ i - inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξHat i) + v.lam * ε ≤ v.s i) ∧
    (∀ i, (-P.lmi.adjoint (v.y i) - hMat.adjoint (v.H i) - WithLp.toLp 2 (v.X i, v.Y i) +
        v.τ i • P.cInit - P.cObj).fst ∈ psdCone (Fin (K + 2)) ∧
      (-P.lmi.adjoint (v.y i) - hMat.adjoint (v.H i) - WithLp.toLp 2 (v.X i, v.Y i) +
        v.τ i • P.cInit - P.cObj).snd = 0) ∧ (∀ i, ‖WithLp.toLp 2 (v.X i, v.Y i)‖ ≤ v.lam)
@[simp, grind =] theorem genDroDualFeasible_iff {K M N D : ℕ} {P : PepProgram K M}
    {hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)} {ξHat : Fin N → LiftedSpace K}
    {ε : ℝ} {v : GenDroDualTuple K M N D} :
    genDroDualFeasible P hMat ξHat ε v ↔ 0 ≤ v.lam ∧ (∀ i, 0 ≤ v.τ i) ∧
      (∀ i, v.y i ∈ nonnegOrthant (Fin M)) ∧ (∀ i, v.H i ∈ psdCone (Fin D)) ∧
      (∀ i, -P.c0 * v.τ i - inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξHat i) + v.lam * ε ≤ v.s i) ∧
      (∀ i, (-P.lmi.adjoint (v.y i) - hMat.adjoint (v.H i) - WithLp.toLp 2 (v.X i, v.Y i) +
          v.τ i • P.cInit - P.cObj).fst ∈ psdCone (Fin (K + 2)) ∧
        (-P.lmi.adjoint (v.y i) - hMat.adjoint (v.H i) - WithLp.toLp 2 (v.X i, v.Y i) +
          v.τ i • P.cInit - P.cObj).snd = 0) ∧ (∀ i, ‖WithLp.toLp 2 (v.X i, v.Y i)‖ ≤ v.lam) := by
  rfl
/-- Objective `(1 / N) ∑ i, s_i` of `GenDroDualTuple`. -/
noncomputable def genDroDualObj {K M N D : ℕ} (v : GenDroDualTuple K M N D) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i, v.s i
@[simp, grind =] theorem genDroDualObj_apply {K M N D : ℕ} (v : GenDroDualTuple K M N D) :
    genDroDualObj v = (N : ℝ)⁻¹ * ∑ i, v.s i := by rfl
/-- Finite-dimensional primal feasibility for PSD-extended `(DRO-PEP-P)`. -/
def genDroPrimalFeasible {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) (ξHat : Fin N → LiftedSpace K)
    (ε : ℝ) (ξ : Fin N → LiftedSpace K) : Prop :=
  (∀ i, ξ i ∈ genPepXiSet P hMat) ∧ (N : ℝ)⁻¹ * ∑ i, ‖ξ i - ξHat i‖ ≤ ε
@[simp, grind =] theorem genDroPrimalFeasible_iff {K M N D : ℕ} {P : PepProgram K M}
    {hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)} {ξHat : Fin N → LiftedSpace K}
    {ε : ℝ} {ξ : Fin N → LiftedSpace K} : genDroPrimalFeasible P hMat ξHat ε ξ ↔
      (∀ i, ξ i ∈ genPepXiSet P hMat) ∧ (N : ℝ)⁻¹ * ∑ i, ‖ξ i - ξHat i‖ ≤ ε := by rfl
/-- Primal objective `(1 / N) ∑ i, P.obj (ξ i)` for `(DRO-PEP-P)`. -/
noncomputable def genDroPrimalObj {K M N : ℕ} (P : PepProgram K M) (ξ : Fin N → LiftedSpace K) :
    ℝ := (N : ℝ)⁻¹ * ∑ i, P.obj (ξ i)
theorem genDroPrimalObj_def {K M N : ℕ} (P : PepProgram K M) (ξ : Fin N → LiftedSpace K) :
    genDroPrimalObj P ξ = (N : ℝ)⁻¹ * ∑ i, P.obj (ξ i) := by rfl
@[simp, grind =] theorem genDroPrimalObj_apply {K M N : ℕ} (P : PepProgram K M)
    (ξ : Fin N → LiftedSpace K) : genDroPrimalObj P ξ = (N : ℝ)⁻¹ * ∑ i, P.obj (ξ i) := by rfl
/-- Optimality predicate for PSD-extended `(DRO-PEP-P)`. -/
def genDroPrimalOptimal {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) (ξHat : Fin N → LiftedSpace K)
    (ε : ℝ) (ξ : Fin N → LiftedSpace K) : Prop :=
  genDroPrimalFeasible P hMat ξHat ε ξ ∧
    ∀ ξ', genDroPrimalFeasible P hMat ξHat ε ξ' → genDroPrimalObj P ξ' ≤ genDroPrimalObj P ξ
@[simp, grind =] theorem genDroPrimalOptimal_iff {K M N D : ℕ} {P : PepProgram K M}
    {hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)} {ξHat : Fin N → LiftedSpace K}
    {ε : ℝ} {ξ : Fin N → LiftedSpace K} : genDroPrimalOptimal P hMat ξHat ε ξ ↔
      genDroPrimalFeasible P hMat ξHat ε ξ ∧ ∀ ξ', genDroPrimalFeasible P hMat ξHat ε ξ' →
        genDroPrimalObj P ξ' ≤ genDroPrimalObj P ξ := by rfl
private theorem genDro_primal_self_feasible {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) {ξHat : Fin N → LiftedSpace K}
    {ε : ℝ} (hε : 0 ≤ ε) (hξ : ∀ i, ξHat i ∈ genPepXiSet P hMat) :
    genDroPrimalFeasible P hMat ξHat ε ξHat := ⟨hξ, by simpa using hε⟩
/-- Weak lower bound `(DRO-PEP-P) ≤ droRisk` for PSD-extended `(DRO-PEP)`. -/
theorem genDro_primalVal_le_droRisk {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) {ξHat : Fin N → LiftedSpace K}
    {ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (hξ : ∀ i, ξHat i ∈ genPepXiSet P hMat) :
    sSup (genDroPrimalObj P '' {ξ | genDroPrimalFeasible P hMat ξHat ε ξ}) ≤
      droRisk (genPepXiSet P hMat) (liftedEmpMeasure ξHat) ε P.obj := by
  let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let w : Fin N → ℝ := fun _ ↦ (Fintype.card (Fin N) : ℝ)⁻¹
  have hw : IsWeightVec w := isWeightVec_uniform (ι := Fin N)
  have hbddR : BddAbove ((fun Q ↦ trueRisk P.obj Q) ''
      droBall (genPepXiSet P hMat) (liftedEmpMeasure ξHat) ε) := by
    change BddAbove ((fun Q ↦ ∫ x, P.obj x ∂Q) '' _)
    rw [droBall_def, liftedEmpMeasure_def, uniformProbMeasure_def]
    exact Optimization.bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth hw hε
      P.measurable_obj fun ξ _ ↦ pepObj_linearGrowth P ξ
  refine csSup_le (Set.Nonempty.image _ ⟨ξHat, genDro_primal_self_feasible P hMat hε hξ⟩) ?_
  rintro _ ⟨ξ, ⟨hξ_mem, hξ_dist⟩, rfl⟩
  have hQ_w : TauCeti.wassersteinEDist 1 (liftedEmpMeasure ξ) (liftedEmpMeasure ξHat) ≤
      ENNReal.ofReal ε := by
    rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist, liftedEmpMeasure_def,
      liftedEmpMeasure_def, uniformProbMeasure_def, uniformProbMeasure_def]
    let W : Fin N → Fin N → ℝ := fun i j ↦ if i = j then w i else 0
    have hπ := isCoupling_discreteCouplingMeasure ξ ξHat (isDiscreteCoupling_diag hw.nonneg)
    refine (TauCeti.transportCost_le_lintegral hπ (fun z : LiftedSpace K × LiftedSpace K ↦
      edist z.1 z.2)).trans ?_; rw [lintegral_discreteCouplingMeasure]
    have hsum : ∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (W i j) * edist (ξ i) (ξHat j) =
        ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖ξ i - ξHat i‖) := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (by positivity)
        (norm_nonneg _)]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_eq_single i]
      · have h0 : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
        simp [W, w, edist_dist, dist_eq_norm, ENNReal.ofReal_mul h0]
      · intro j _ hji; simp [W, hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum]; exact ENNReal.ofReal_le_ofReal hξ_dist
  have hQ_mem : liftedEmpMeasure ξ ∈ droBall (genPepXiSet P hMat) (liftedEmpMeasure ξHat) ε :=
    ⟨isProbabilityMeasure_liftedEmpMeasure ξ, liftedEmpMeasure_compl_eq_zero hξ_mem, hQ_w⟩
  rw [← show trueRisk P.obj (liftedEmpMeasure ξ) = genDroPrimalObj P ξ by
    rw [← empRisk_eq_trueRisk_liftedEmpMeasure, empRisk_def, genDroPrimalObj, Fintype.card_fin]]
  exact le_csSup hbddR ⟨liftedEmpMeasure ξ, hQ_mem, rfl⟩
/-- Pointwise dual upper bound `droRisk ≤ genDroDualObj v` for every feasible dual tuple `v`. -/
theorem genDro_droRisk_le_of_feasible {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) {ξHat : Fin N → LiftedSpace K}
    {ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (hξ : ∀ i, ξHat i ∈ genPepXiSet P hMat)
    {v : GenDroDualTuple K M N D} (hv : genDroDualFeasible P hMat ξHat ε v) :
    droRisk (genPepXiSet P hMat) (liftedEmpMeasure ξHat) ε P.obj ≤ genDroDualObj v := by
  let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let _ : IsProbabilityMeasure (liftedEmpMeasure ξHat) := isProbabilityMeasure_liftedEmpMeasure ξHat
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let w : Fin N → ℝ := fun _ ↦ (Fintype.card (Fin N) : ℝ)⁻¹
  have hw : IsWeightVec w := isWeightVec_uniform (ι := Fin N)
  rcases hv with ⟨hlam, hτ, hy, hH, hs, hslack, hnorm⟩
  have hpt (i : Fin N) (ξ : LiftedSpace K) (hξ_mem : ξ ∈ genPepXiSet P hMat) :
      P.obj ξ - v.lam * ‖ξ - ξHat i‖ ≤ v.s i - v.lam * ε := by
    let P' : PepProgram K M := { P with Aobj := P.Aobj + v.X i, bobj := P.bobj + v.Y i }
    have hcObj : P'.cObj = P.cObj + WithLp.toLp 2 (v.X i, v.Y i) := prodLp_ext rfl rfl
    have hsl_eq : -P'.lmi.adjoint (v.y i) - hMat.adjoint (v.H i) + v.τ i • P'.cInit - P'.cObj =
        -P.lmi.adjoint (v.y i) - hMat.adjoint (v.H i) - WithLp.toLp 2 (v.X i, v.Y i) +
          v.τ i • P.cInit - P.cObj := by
      change -P.lmi.adjoint (v.y i) - hMat.adjoint (v.H i) + v.τ i • P.cInit - P'.cObj = _
      rw [hcObj]; abel
    have hw_ineq := genPep_weak_duality P' hMat hξ_mem
      ⟨hτ i, hy i, hH i, hsl_eq ▸ (hslack i).1, hsl_eq ▸ (hslack i).2⟩
    have hobj' : P'.obj ξ = P.obj ξ + inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) ξ := by
      rw [PepProgram.obj_apply, hcObj, inner_add_left, ← PepProgram.obj_apply]
    have hcs : -inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξ - ξHat i) ≤ v.lam * ‖ξ - ξHat i‖ := by
      linarith [(abs_le.mp (abs_real_inner_le_norm (WithLp.toLp 2 (v.X i, v.Y i))
        (ξ - ξHat i))).1, mul_le_mul_of_nonneg_right (hnorm i) (norm_nonneg (ξ - ξHat i))]
    have hsplit : inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) ξ =
        inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξHat i) +
          inner ℝ (WithLp.toLp 2 (v.X i, v.Y i)) (ξ - ξHat i) := by
      rw [← inner_add_right, add_sub_cancel]
    change P'.obj ξ ≤ -P.c0 * v.τ i at hw_ineq; linarith [hs i]
  have hbdd_i (i : Fin N) :
      BddAbove ((fun ξ ↦ P.obj ξ - v.lam * ‖ξ - ξHat i‖) '' genPepXiSet P hMat) :=
    ⟨v.s i - v.lam * ε, fun _ ⟨ξ, hξ_mem, hEq⟩ ↦ hEq ▸ hpt i ξ hξ_mem⟩
  have hdual_le : Optimization.wassersteinDualObj (genPepXiSet P hMat) ξHat w ε P.obj v.lam ≤
      genDroDualObj v := by
    rw [Optimization.wassersteinDualObj_apply]
    have h1 : ∑ i : Fin N, w i * sSup ((fun ξ ↦ P.obj ξ - v.lam * ‖ξ - ξHat i‖) ''
        genPepXiSet P hMat) ≤ ∑ i : Fin N, w i * (v.s i - v.lam * ε) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (csSup_le (Set.Nonempty.image _ ⟨ξHat i, hξ i⟩)
          fun _ ⟨ξ, hξ_mem, hEq⟩ ↦ hEq ▸ hpt i ξ hξ_mem) (hw.nonneg i)
    have h2 : v.lam * ε + ∑ i : Fin N, w i * (v.s i - v.lam * ε) = genDroDualObj v := by
      have hsum1 : ∑ _i : Fin N, (N : ℝ)⁻¹ = 1 := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN_ne]
      simp only [w, Fintype.card_fin, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum1,
        one_mul, ← Finset.mul_sum, genDroDualObj]; ring
    linarith
  refine csSup_le (Set.Nonempty.image _ ⟨_, self_mem_droBall (genPepXiSet P hMat) _
    (liftedEmpMeasure_compl_eq_zero hξ) ε⟩) ?_; rintro _ ⟨Q, hQ, rfl⟩
  have hQ' : Q ∈ ChanceConstrained.wassersteinAmbiguityBall 1 (genPepXiSet P hMat)
      (finiteProbMeasure ξHat w) ε := by
    rwa [droBall_def, liftedEmpMeasure_def, uniformProbMeasure_def] at hQ
  exact (Optimization.integral_le_wassersteinDualObj hw hε hQ'
    (Optimization.integrable_of_mem_wassersteinAmbiguityBall_of_linearGrowth hw hQ'
      P.measurable_obj fun ξ _ ↦ pepObj_linearGrowth P ξ) hlam hbdd_i).trans hdual_le
/-- Per-sample conic primal space for `(DRO-PEP-D)`. -/
abbrev GenDroSampleSpace (K M D : ℕ) :=
  WithLp 2 (WithLp 2 (ℝ × ℝ) × WithLp 2 (WithLp 2 (EuclideanSpace ℝ (Fin M) ×
    SymmFrobenius (Fin D)) × WithLp 2 (SymmFrobenius (Fin (K + 2)) × WithLp 2 (ℝ × LiftedSpace K))))
/-- Ambient standard-form conic-LP primal space for `(DRO-PEP-D)`. -/
abbrev GenDroPrimalSpace (K M N D : ℕ) :=
  WithLp 2 (ℝ × PiLp 2 (fun _ : Fin N ↦ GenDroSampleSpace K M D))
/-- Ambient standard-form conic-LP constraint/dual space for `(DRO-PEP-D)` / `(DRO-PEP-P)`. -/
abbrev GenDroDualSpace (K N : ℕ) := PiLp 2 (fun _ : Fin N ↦ WithLp 2 (LiftedSpace K × ℝ))
private noncomputable def mkSample {K M D : ℕ} (τ r : ℝ) (y : EuclideanSpace ℝ (Fin M))
    (H : SymmFrobenius (Fin D)) (Z : SymmFrobenius (Fin (K + 2)))
    (soc : WithLp 2 (ℝ × LiftedSpace K)) : GenDroSampleSpace K M D :=
  WithLp.toLp 2 (WithLp.toLp 2 (τ, r), WithLp.toLp 2 (WithLp.toLp 2 (y, H), WithLp.toLp 2 (Z, soc)))
private noncomputable abbrev sTau {K M D : ℕ} (z : GenDroSampleSpace K M D) : ℝ := z.fst.fst
private noncomputable abbrev sSlack {K M D : ℕ} (z : GenDroSampleSpace K M D) : ℝ := z.fst.snd
private noncomputable abbrev sY {K M D : ℕ} (z : GenDroSampleSpace K M D) := z.snd.fst.fst
private noncomputable abbrev sH {K M D : ℕ} (z : GenDroSampleSpace K M D) := z.snd.fst.snd
private noncomputable abbrev sZ {K M D : ℕ} (z : GenDroSampleSpace K M D) := z.snd.snd.fst
private noncomputable abbrev sSoc {K M D : ℕ} (z : GenDroSampleSpace K M D) := z.snd.snd.snd
private lemma inner_sample {K M D : ℕ} (z₁ z₂ : GenDroSampleSpace K M D) :
    inner ℝ z₁ z₂ = sTau z₁ * sTau z₂ + sSlack z₁ * sSlack z₂ + inner ℝ (sY z₁) (sY z₂) +
      inner ℝ (sH z₁) (sH z₂) + inner ℝ (sZ z₁) (sZ z₂) + inner ℝ (sSoc z₁) (sSoc z₂) := by
  simp only [sTau, sSlack, sY, sH, sZ, sSoc, inner_prodLp_symm, RCLike.inner_apply,
    RCLike.conj_to_real]; ring
private noncomputable def genDroSampleCone (K M D : ℕ) : ProperCone ℝ (GenDroSampleSpace K M D) :=
  (nonnegRealCone.prodLp nonnegRealCone).prodLp
    (((nonnegOrthant (Fin M)).prodLp (psdCone (Fin D))).prodLp
      ((psdCone (Fin (K + 2))).prodLp (secondOrderCone (LiftedSpace K))))
private lemma mem_genDroSampleCone_iff {K M D : ℕ} {z : GenDroSampleSpace K M D} :
    z ∈ genDroSampleCone K M D ↔ 0 ≤ sTau z ∧ 0 ≤ sSlack z ∧ sY z ∈ nonnegOrthant (Fin M) ∧
      sH z ∈ psdCone (Fin D) ∧ sZ z ∈ psdCone (Fin (K + 2)) ∧
      sSoc z ∈ secondOrderCone (LiftedSpace K) := by
  simp only [genDroSampleCone, mem_prodLp_iff, mem_nonnegRealCone_iff, sTau, sSlack,
    sY, sH, sZ, sSoc]; tauto
private lemma mem_interior_genDroSampleCone_iff {K M D : ℕ} {z : GenDroSampleSpace K M D} :
    z ∈ interior (genDroSampleCone K M D : Set _) ↔ 0 < sTau z ∧ 0 < sSlack z ∧
      sY z ∈ interior (nonnegOrthant (Fin M) : Set _) ∧
      sH z ∈ interior (psdCone (Fin D) : Set _) ∧
      sZ z ∈ interior (psdCone (Fin (K + 2)) : Set _) ∧
      sSoc z ∈ interior (secondOrderCone (LiftedSpace K) : Set _) := by
  simp only [genDroSampleCone, mem_interior_prodLp_iff, mem_interior_nonnegRealCone_iff,
    sTau, sSlack, sY, sH, sZ, sSoc]; tauto
@[simp] private theorem innerDual_genDroSampleCone (K M D : ℕ) :
    innerDual (genDroSampleCone K M D : Set _) = genDroSampleCone K M D := by
  simp only [genDroSampleCone, innerDual_prodLp, innerDual_nonnegRealCone,
    (isSelfDual_nonnegOrthant (Fin M)).innerDual_eq, innerDual_psdCone, innerDual_secondOrderCone]
/-- Self-dual proper cone underlying the standard-form conic-LP representation of `(DRO-PEP-D)`. -/
noncomputable def genDroCone (K M N D : ℕ) : ProperCone ℝ (GenDroPrimalSpace K M N D) :=
  nonnegRealCone.prodLp (piLpCone (Fin N) (genDroSampleCone K M D))
/-- Continuous linear equality-constraint operator of `(DRO-PEP-D)` in standard conic-LP form. -/
noncomputable def genDroOp {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) :
    GenDroPrimalSpace K M N D →L[ℝ] GenDroDualSpace K N := LinearMap.toContinuousLinearMap
  { toFun x := WithLp.toLp 2 fun i ↦ let z := x.snd i; WithLp.toLp 2 ((sSoc z).snd +
      P.lmi.adjoint (sY z) + hMat.adjoint (sH z) - sTau z • P.cInit + WithLp.toLp 2 (sZ z, 0),
      (sSoc z).fst - x.fst)
    map_add' x₁ x₂ := by
      ext i : 1; refine prodLp_ext ?_ (by simp [sSoc]; ring)
      have hZ : (WithLp.toLp 2 (sZ (x₁.snd i + x₂.snd i), 0) : LiftedSpace K) =
          WithLp.toLp 2 (sZ (x₁.snd i), 0) + WithLp.toLp 2 (sZ (x₂.snd i), 0) :=
        prodLp_ext (by simp [sZ]) (by simp)
      simp only [PiLp.add_apply, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst,
        sSoc, sY, sH, sTau, map_add, add_smul]; rw [hZ]; abel
    map_smul' r x := by
      ext i : 1; refine prodLp_ext ?_ (by simp [sSoc]; ring)
      have hZ : (WithLp.toLp 2 (sZ (r • x.snd i), 0) : LiftedSpace K) =
          r • WithLp.toLp 2 (sZ (x.snd i), 0) := prodLp_ext (by simp [sZ]) (by simp)
      simp only [PiLp.smul_apply, WithLp.smul_fst, WithLp.smul_snd, WithLp.toLp_fst,
        RingHom.id_apply, smul_eq_mul, sSoc, sY, sH, sTau, map_smul, mul_smul]
      rw [hZ, smul_add, smul_sub, smul_add, smul_add] }
/-- Right-hand side vector `b` for the conic-LP formulation of `(DRO-PEP-D)`. -/
noncomputable def genDroDualRHS {K M : ℕ} (P : PepProgram K M) (N : ℕ) : GenDroDualSpace K N :=
  WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 (-P.cObj, 0)
/-- Primal cost vector `c` for the conic-LP formulation of `(DRO-PEP-D)`. -/
noncomputable def genDroPrimalCost {K M N : ℕ} (P : PepProgram K M)
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (D : ℕ) : GenDroPrimalSpace K M N D :=
  WithLp.toLp 2 ((N : ℝ) * ε,
    WithLp.toLp 2 fun i ↦ mkSample (-P.c0) 1 0 0 0 (WithLp.toLp 2 (0, -ξHat i)))
private theorem adjoint_genDroOp {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) (u : GenDroDualSpace K N) :
    (genDroOp P hMat).adjoint u = WithLp.toLp 2 (-∑ i, (u i).snd, WithLp.toLp 2 fun i ↦
      mkSample (-inner ℝ P.cInit (u i).fst) 0 (P.lmi (u i).fst) (hMat (u i).fst)
        (u i).fst.fst (WithLp.toLp 2 ((u i).snd, (u i).fst))) := by
  refine ext_inner_left ℝ fun x ↦ ?_; rw [ContinuousLinearMap.adjoint_inner_right,
    inner_prodLp_symm, PiLp.inner_apply, WithLp.toLp_snd, PiLp.inner_apply]
  have hterm (i : Fin N) : inner ℝ ((genDroOp P hMat x) i) (u i) = inner ℝ (x.snd i)
      (mkSample (-inner ℝ P.cInit (u i).fst) 0 (P.lmi (u i).fst) (hMat (u i).fst)
        (u i).fst.fst (WithLp.toLp 2 ((u i).snd, (u i).fst))) - x.fst * (u i).snd := by
    rw [inner_sample]; change inner ℝ (WithLp.toLp 2 ((sSoc (x.snd i)).snd +
      P.lmi.adjoint (sY (x.snd i)) + hMat.adjoint (sH (x.snd i)) - sTau (x.snd i) • P.cInit +
      WithLp.toLp 2 (sZ (x.snd i), 0), (sSoc (x.snd i)).fst - x.fst)) (u i) = _
    rw [inner_prodLp_symm, WithLp.toLp_fst, WithLp.toLp_snd, inner_add_left, inner_sub_left,
      inner_add_left, inner_add_left, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, inner_smul_left, RCLike.conj_to_real,
      show inner ℝ (WithLp.toLp 2 (sZ (x.snd i), (0 : EuclideanSpace ℝ (Fin (K + 1)))))
        (u i).fst = inner ℝ (sZ (x.snd i)) (u i).fst.fst by rw [inner_prodLp_symm]; simp]
    simp only [mkSample, sTau, sSlack, sY, sH, sZ, sSoc, WithLp.toLp_fst, WithLp.toLp_snd,
      mul_zero, inner_prodLp_symm, RCLike.inner_apply, RCLike.conj_to_real]
    dsimp only [WithLp.fst, WithLp.snd]; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, WithLp.toLp_fst, WithLp.toLp_snd,
    RCLike.inner_apply, RCLike.conj_to_real]; dsimp only [WithLp.snd]; ring
/-- **Explicit Conic-Biduality Equivalence for `(DRO-PEP-D)` and `(DRO-PEP-P)`.** -/
theorem genDroPrimal_conicDual_equiv {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D))
    (ξHat : Fin N → LiftedSpace K) (ε : ℝ) (hN : 0 < N) (u : GenDroDualSpace K N) :
    (u ∈ (genDroCone K M N D).dualFeasible (genDroOp P hMat) (genDroPrimalCost P ξHat ε D) ↔
      genDroPrimalFeasible P hMat ξHat ε (fun i ↦ -(u i).fst) ∧
        (∀ i, ‖-(u i).fst - ξHat i‖ ≤ -(u i).snd) ∧ ∑ i : Fin N, -(u i).snd ≤ (N : ℝ) * ε) ∧
      (N : ℝ)⁻¹ * inner ℝ (genDroDualRHS P N) u = genDroPrimalObj P (fun i ↦ -(u i).fst) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; refine ⟨?_, ?_⟩
  · rw [mem_dualFeasible_iff]; change genDroPrimalCost P ξHat ε D - (genDroOp P hMat).adjoint u ∈
      innerDual (genDroCone K M N D : Set _) ↔ _
    simp only [genDroCone, innerDual_prodLp, innerDual_nonnegRealCone, innerDual_piLpCone,
      innerDual_genDroSampleCone, mem_prodLp_iff, mem_nonnegRealCone_iff, mem_piLpCone_iff,
      mem_genDroSampleCone_iff]; rw [adjoint_genDroOp]
    let d := genDroPrimalCost P ξHat ε D - WithLp.toLp 2 (-∑ i, (u i).snd, WithLp.toLp 2 fun i ↦
      mkSample (-inner ℝ P.cInit (u i).fst) 0 (P.lmi (u i).fst) (hMat (u i).fst)
        (u i).fst.fst (WithLp.toLp 2 ((u i).snd, (u i).fst)))
    change 0 ≤ d.fst ∧ (∀ i : Fin N, 0 ≤ sTau (d.snd i) ∧ 0 ≤ sSlack (d.snd i) ∧
      sY (d.snd i) ∈ nonnegOrthant (Fin M) ∧ sH (d.snd i) ∈ psdCone (Fin D) ∧
      sZ (d.snd i) ∈ psdCone (Fin (K + 2)) ∧ sSoc (d.snd i) ∈ secondOrderCone (LiftedSpace K)) ↔ _
    have hlam_iff : 0 ≤ d.fst ↔ ∑ i : Fin N, -(u i).snd ≤ (N : ℝ) * ε := by
      simp only [d, genDroPrimalCost, WithLp.sub_fst, WithLp.toLp_fst, Finset.sum_neg_distrib]
      constructor <;> intro h <;> linarith
    have hsamp_iff (i : Fin N) : (0 ≤ sTau (d.snd i) ∧ 0 ≤ sSlack (d.snd i) ∧
        sY (d.snd i) ∈ nonnegOrthant (Fin M) ∧ sH (d.snd i) ∈ psdCone (Fin D) ∧
        sZ (d.snd i) ∈ psdCone (Fin (K + 2)) ∧ sSoc (d.snd i) ∈ secondOrderCone (LiftedSpace K)) ↔
        -(u i).fst ∈ genPepXiSet P hMat ∧ ‖-(u i).fst - ξHat i‖ ≤ -(u i).snd := by
      simp only [d, genDroPrimalCost, sTau, sSlack, sY, sH, sZ, sSoc, mkSample, WithLp.sub_snd,
        PiLp.sub_apply, WithLp.toLp_snd, WithLp.toLp_fst, WithLp.sub_fst, sub_zero, zero_sub,
        mem_secondOrderCone_iff, mem_genPepXiSet_iff, PepProgram.mem_xiSet_iff]
      rw [show ‖-ξHat i - (u i).fst‖ = ‖-(u i).fst - ξHat i‖ by
          rw [show -ξHat i - (u i).fst = -(u i).fst - ξHat i by abel],
        show -P.lmi (u i).fst = P.lmi (-(u i).fst) from (map_neg P.lmi _).symm,
        show -hMat (u i).fst = hMat (-(u i).fst) from (map_neg hMat _).symm,
        show -(u i).fst.fst = (-(u i).fst).fst from rfl, inner_neg_right]
      exact ⟨fun ⟨h1, _, h3, h4, h5, h6⟩ ↦ ⟨⟨⟨h5, h3, by linarith⟩, h4⟩, by linarith⟩,
        fun ⟨⟨⟨h5, h3, h1⟩, h4⟩, h6⟩ ↦ ⟨by linarith, zero_le_one, h3, h4, h5, by linarith⟩⟩
    rw [hlam_iff]; constructor
    · rintro ⟨hsum, hsamp⟩; have hfg (i : Fin N) := (hsamp_iff i).mp (hsamp i)
      refine ⟨⟨fun i ↦ (hfg i).1, ?_⟩, fun i ↦ (hfg i).2, hsum⟩
      calc (N : ℝ)⁻¹ * ∑ i : Fin N, ‖-(u i).fst - ξHat i‖
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ε) := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun i _ ↦ (hfg i).2).trans hsum) (by positivity)
        _ = ε := by rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
    · rintro ⟨⟨hξ_mem, _⟩, hdist, hsum⟩
      exact ⟨hsum, fun i ↦ (hsamp_iff i).mpr ⟨hξ_mem i, hdist i⟩⟩
  · rw [PiLp.inner_apply, genDroPrimalObj]
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    simp only [genDroDualRHS, PiLp.toLp_apply, inner_prodLp_symm, WithLp.toLp_fst, WithLp.toLp_snd,
      RCLike.inner_apply, RCLike.conj_to_real, zero_mul, add_zero, PepProgram.obj_apply,
      inner_neg_right, real_inner_comm]
private theorem hasPrimalSlater_genDroOp {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) :
    (genDroCone K M N D).HasPrimalSlater (genDroOp P hMat) (genDroDualRHS P N) := by
  let y₀ := onesVec M; let H₀ := idSymmFrobenius D; let Z₀ := idSymmFrobenius (K + 2)
  let W₀ : Fin N → LiftedSpace K := fun _ ↦
    -P.lmi.adjoint y₀ - hMat.adjoint H₀ + P.cInit - WithLp.toLp 2 (Z₀, 0) - P.cObj
  let lam₀ : ℝ := 1 + ∑ j : Fin N, ‖W₀ j‖
  let x₀ : GenDroPrimalSpace K M N D := WithLp.toLp 2 (lam₀, WithLp.toLp 2 fun i ↦
    mkSample 1 1 y₀ H₀ Z₀ (WithLp.toLp 2 (lam₀, W₀ i))); refine ⟨x₀, ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ j : Fin N, ‖W₀ j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [genDroCone]; rw [mem_interior_prodLp_iff]
    refine ⟨mem_interior_nonnegRealCone_iff.mpr (by simp only [x₀, WithLp.toLp_fst]; linarith),
      mem_interior_piLpCone_iff.mpr fun i ↦ mem_interior_genDroSampleCone_iff.mpr ⟨zero_lt_one,
        zero_lt_one, onesVec_mem_interior_nonnegOrthant M, idSymmFrobenius_mem_interior_psdCone D,
        idSymmFrobenius_mem_interior_psdCone (K + 2), ?_⟩⟩; rw [mem_interior_secondOrderCone_iff]
    simp only [x₀, PiLp.toLp_apply, WithLp.toLp_snd, sSoc, mkSample, WithLp.toLp_fst]
    linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (W₀ j)) (Finset.mem_univ i)]
  · ext i : 1; refine prodLp_ext ?_ (by simp [genDroOp, x₀, genDroDualRHS, sSoc, mkSample])
    simp only [genDroOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      x₀, genDroDualRHS, PiLp.toLp_apply, WithLp.toLp_fst, WithLp.toLp_snd, sSoc, sY, sH, sTau,
      sZ, mkSample, one_smul]; dsimp only [W₀]; abel
private theorem exists_genDroDualTuple_of_primalFeasible {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) (ξHat : Fin N → LiftedSpace K)
    (ε : ℝ) {x : GenDroPrimalSpace K M N D}
    (hx : x ∈ (genDroCone K M N D).primalFeasible (genDroOp P hMat) (genDroDualRHS P N)) :
    ∃ v : GenDroDualTuple K M N D, genDroDualFeasible P hMat ξHat ε v ∧
      genDroDualObj v = (N : ℝ)⁻¹ * inner ℝ (genDroPrimalCost P ξHat ε D) x := by
  rcases hx with ⟨hxK, hxA⟩; rw [genDroCone, mem_prodLp_iff, mem_piLpCone_iff] at hxK
  let v : GenDroDualTuple K M N D :=
    { s := fun i ↦ -P.c0 * sTau (x.snd i) - inner ℝ (sSoc (x.snd i)).snd (ξHat i) +
        x.fst * ε + sSlack (x.snd i)
      τ := fun i ↦ sTau (x.snd i), X := fun i ↦ (sSoc (x.snd i)).snd.fst
      Y := fun i ↦ (sSoc (x.snd i)).snd.snd, y := fun i ↦ sY (x.snd i)
      H := fun i ↦ sH (x.snd i), lam := x.fst }
  have hW (i : Fin N) : WithLp.toLp 2 (v.X i, v.Y i) = (sSoc (x.snd i)).snd :=
    (WithLp.equiv 2 _).injective rfl
  refine ⟨v, ⟨mem_nonnegRealCone_iff.mp hxK.1, fun i ↦ (mem_genDroSampleCone_iff.mp (hxK.2 i)).1,
    fun i ↦ (mem_genDroSampleCone_iff.mp (hxK.2 i)).2.2.1,
    fun i ↦ (mem_genDroSampleCone_iff.mp (hxK.2 i)).2.2.2.1,
    fun i ↦ by dsimp only [v]; rw [hW i]; linarith [(mem_genDroSampleCone_iff.mp (hxK.2 i)).2.1],
    fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · have hi := congrArg (fun z : GenDroDualSpace K N ↦ (z i).fst) hxA
    simp only [genDroOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      genDroDualRHS, PiLp.toLp_apply, WithLp.toLp_fst] at hi
    have hS_eq : -P.lmi.adjoint (v.y i) - hMat.adjoint (v.H i) - WithLp.toLp 2 (v.X i, v.Y i) +
        v.τ i • P.cInit - P.cObj = WithLp.toLp 2 (sZ (x.snd i), 0) := by
      rw [hW i, neg_eq_iff_eq_neg.mp hi.symm]; dsimp only [v]; abel
    rw [hS_eq]; exact ⟨(mem_genDroSampleCone_iff.mp (hxK.2 i)).2.2.2.2.1, rfl⟩
  · have hi := congrArg (fun z : GenDroDualSpace K N ↦ (z i).snd) hxA
    simp only [genDroOp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      genDroDualRHS, PiLp.toLp_apply, WithLp.toLp_snd, sub_eq_zero] at hi
    have hsoc := (mem_genDroSampleCone_iff.mp (hxK.2 i)).2.2.2.2.2
    rw [mem_secondOrderCone_iff, hi] at hsoc; rwa [hW i]
  · rw [genDroDualObj, inner_prodLp_symm, PiLp.inner_apply]
    simp only [genDroPrimalCost, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply,
      RCLike.inner_apply, RCLike.conj_to_real]
    have hterm (i : Fin N) : inner ℝ (mkSample (-P.c0) 1 0 0 0 (WithLp.toLp 2 (0, -ξHat i)))
        (x.snd i) = -P.c0 * sTau (x.snd i) + sSlack (x.snd i) -
          inner ℝ (sSoc (x.snd i)).snd (ξHat i) := by
      rw [inner_sample]; simp only [mkSample, sTau, sSlack, sY, sH, sZ, sSoc, WithLp.toLp_fst,
        WithLp.toLp_snd, inner_zero_left, add_zero, one_mul, inner_prodLp_symm, zero_add,
        inner_neg_left]; rw [real_inner_comm (ξHat i).fst, real_inner_comm (ξHat i).snd]; ring
    simp only [hterm, v, add_sub_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
/-- Every PSD-extended `(DRO-PEP-D)` instance admits a strictly feasible dual tuple. -/
theorem exists_genDroDualFeasible {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) (ξHat : Fin N → LiftedSpace K) (ε : ℝ) :
    ∃ v : GenDroDualTuple K M N D, genDroDualFeasible P hMat ξHat ε v := by
  obtain ⟨v, hv, -⟩ := exists_genDroDualTuple_of_primalFeasible P hMat ξHat ε
    (hasPrimalSlater_genDroOp (N := N) P hMat).primalFeasible_nonempty.some_mem; exact ⟨v, hv⟩
/-- **Generalized `(DRO-PEP-D)` / `(DRO-PEP-P)` Strong Duality and Primal Attainment.** -/
theorem genDro_strong_duality_core {K M N D : ℕ} (P : PepProgram K M)
    (hMat : LiftedSpace K →L[ℝ] SymmFrobenius (Fin D)) {ξHat : Fin N → LiftedSpace K}
    {ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (hξ : ∀ i, ξHat i ∈ genPepXiSet P hMat) :
    sInf (genDroDualObj '' {v : GenDroDualTuple K M N D | genDroDualFeasible P hMat ξHat ε v}) =
        sSup (genDroPrimalObj P '' {ξ | genDroPrimalFeasible P hMat ξHat ε ξ}) ∧
      ∃ ξStar, genDroPrimalOptimal P hMat ξHat ε ξStar := by
  let _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let A := genDroOp (N := N) P hMat; let K₀ := genDroCone K M N D
  let b := genDroDualRHS P N; let c := genDroPrimalCost P ξHat ε D
  have hb_apply (u : GenDroDualSpace K N) := (genDroPrimal_conicDual_equiv P hMat ξHat ε hN u).2
  have hDual_iff (u : GenDroDualSpace K N) := (genDroPrimal_conicDual_equiv P hMat ξHat ε hN u).1
  have hSlater : K₀.HasPrimalSlater A b := hasPrimalSlater_genDroOp P hMat
  have hD_ne : (K₀.dualFeasible A c).Nonempty := by
    let u₀ : GenDroDualSpace K N := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (-ξHat i, 0)
    refine ⟨u₀, (hDual_iff u₀).mpr ⟨by simpa [u₀] using genDro_primal_self_feasible P hMat hε hξ,
      fun i ↦ by simp [u₀], ?_⟩⟩
    calc ∑ i : Fin N, -(u₀ i).snd = 0 := by simp [u₀]
      _ ≤ (N : ℝ) * ε := by positivity
  obtain ⟨uStar, huStar_opt, huStar_eq⟩ :=
    hSlater.exists_isDualOptimal_of_dualFeasible_nonempty hD_ne
  obtain ⟨hξStar_feas, -, -⟩ := (hDual_iff uStar).mp huStar_opt.1
  let ξStar : Fin N → LiftedSpace K := fun i ↦ -(uStar i).fst
  have hξStar_opt : genDroPrimalOptimal P hMat ξHat ε ξStar := by
    refine ⟨hξStar_feas, fun ξ' hξ'_feas ↦ ?_⟩
    let u' : GenDroDualSpace K N := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (-ξ' i, -‖ξ' i - ξHat i‖)
    have hu'_mem : u' ∈ K₀.dualFeasible A c := (hDual_iff u').mpr ⟨by simpa [u'] using hξ'_feas,
      fun i ↦ by simp [u'], by
        simp only [u', WithLp.toLp_snd, neg_neg]
        have := mul_le_mul_of_nonneg_left hξ'_feas.2 hN_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at this⟩
    have hle := mul_le_mul_of_nonneg_left (huStar_opt.2 u' hu'_mem) (inv_nonneg.mpr hN_pos.le)
    rw [hb_apply, hb_apply] at hle; simpa [u', ξStar] using hle
  have hPrimal_val_eq : sSup (genDroPrimalObj P '' {ξ | genDroPrimalFeasible P hMat ξHat ε ξ}) =
      (N : ℝ)⁻¹ * inner ℝ b uStar := by
    rw [hb_apply]; exact le_antisymm
      (csSup_le (Set.Nonempty.image _ ⟨ξHat, genDro_primal_self_feasible P hMat hε hξ⟩)
        fun _ ⟨ξ', hξ', hEq⟩ ↦ hEq ▸ hξStar_opt.2 ξ' hξ')
      (le_csSup ⟨genDroPrimalObj P ξStar, fun _ ⟨ξ', hξ', hEq⟩ ↦ hEq ▸ hξStar_opt.2 ξ' hξ'⟩
        ⟨ξStar, hξStar_feas, rfl⟩)
  have hDual_ne : {v | genDroDualFeasible P hMat ξHat ε v}.Nonempty :=
    exists_genDroDualFeasible P hMat ξHat ε
  have hweak {v} (hv : genDroDualFeasible P hMat ξHat ε v) :=
    (genDro_primalVal_le_droRisk P hMat hN hε hξ).trans
      (genDro_droRisk_le_of_feasible P hMat hN hε hξ hv)
  have hDual_bdd : BddBelow (genDroDualObj '' {v | genDroDualFeasible P hMat ξHat ε v}) :=
    ⟨_, fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ hweak hv⟩
  refine ⟨le_antisymm ?_ (le_csInf (hDual_ne.image _) fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ hweak hv),
    ξStar, hξStar_opt⟩
  rw [hPrimal_val_eq]; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlt_opt : K₀.primalOptVal A b c < ((inner ℝ b uStar + (N : ℝ) * δ : ℝ) : EReal) := by
    rw [← huStar_eq, EReal.coe_lt_coe_iff]; linarith [mul_pos hN_pos hδ]
  obtain ⟨_, ⟨x, hx, rfl⟩, hx_lt⟩ := sInf_lt_iff.mp hlt_opt; rw [EReal.coe_lt_coe_iff] at hx_lt
  obtain ⟨v, hv, hv_eq⟩ := exists_genDroDualTuple_of_primalFeasible P hMat ξHat ε hx
  have h2 : genDroDualObj v < (N : ℝ)⁻¹ * inner ℝ b uStar + δ := by
    rw [hv_eq]; have := mul_lt_mul_of_pos_left hx_lt (inv_pos.mpr hN_pos)
    rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul] at this
  linarith [csInf_le hDual_bdd ⟨v, hv, rfl⟩]
/-- Dual variables `(τ, y) ∈ ℝ × ℝ^M` for the conic dual of `(PEP)`. -/
@[ext] structure PepDualVar (K M : ℕ) where
  /-- Nonnegative multiplier on the initial-condition constraint. -/ τ : ℝ
  /-- Nonnegative multipliers on the `M` interpolation inequalities. -/ y : EuclideanSpace ℝ (Fin M)
/-- Dual feasibility predicate for `(PEP)`. -/
def IsPepDualFeasible {K M : ℕ} (P : PepProgram K M) (v : PepDualVar K M) : Prop :=
  0 ≤ v.τ ∧ v.y ∈ nonnegOrthant (Fin M) ∧
    (-P.lmi.adjoint v.y + v.τ • P.cInit - P.cObj).fst ∈ psdCone (Fin (K + 2)) ∧
    (-P.lmi.adjoint v.y + v.τ • P.cInit - P.cObj).snd = 0
@[simp, grind =] theorem isPepDualFeasible_iff {K M : ℕ} (P : PepProgram K M)
    (v : PepDualVar K M) : IsPepDualFeasible P v ↔ 0 ≤ v.τ ∧ v.y ∈ nonnegOrthant (Fin M) ∧
      (-P.lmi.adjoint v.y + v.τ • P.cInit - P.cObj).fst ∈ psdCone (Fin (K + 2)) ∧
      (-P.lmi.adjoint v.y + v.τ • P.cInit - P.cObj).snd = 0 := by rfl
/-- Objective value `-c₀ τ` of the `(PEP)` conic dual. -/
def pepDualObj {K M : ℕ} (P : PepProgram K M) (v : PepDualVar K M) : ℝ := -P.c0 * v.τ
@[simp, grind =] theorem pepDualObj_apply {K M : ℕ} (P : PepProgram K M) (v : PepDualVar K M) :
    pepDualObj P v = -P.c0 * v.τ := by rfl
/-- Optimal value `sup_{ξ ∈ P.xiSet} P.obj ξ` of primal `(PEP)`. -/
noncomputable def pepPrimalVal {K M : ℕ} (P : PepProgram K M) : ℝ := sSup (P.obj '' P.xiSet)
theorem pepPrimalVal_def {K M : ℕ} (P : PepProgram K M) :
    pepPrimalVal P = sSup (P.obj '' P.xiSet) := by rfl
/-- Optimal value `inf { -c₀ τ | IsPepDualFeasible P v }` of dual `(PEP)`. -/
noncomputable def pepDualVal {K M : ℕ} (P : PepProgram K M) : ℝ :=
  sInf (pepDualObj P '' {v | IsPepDualFeasible P v})
theorem pepDualVal_def {K M : ℕ} (P : PepProgram K M) :
    pepDualVal P = sInf (pepDualObj P '' {v | IsPepDualFeasible P v}) := by rfl
private noncomputable def zeroHMat (K : ℕ) : LiftedSpace K →L[ℝ] SymmFrobenius (Fin 0) := 0
private lemma genPepXiSet_zero {K M : ℕ} (P : PepProgram K M) :
    genPepXiSet P (zeroHMat K) = P.xiSet := by ext ξ; simp [genPepXiSet, zeroHMat, mem_psdCone_iff]
private lemma genPepDualFeasible_zero_iff {K M : ℕ} (P : PepProgram K M)
    (v : PepDualVar K M) (H : SymmFrobenius (Fin 0)) :
    genPepDualFeasible P (zeroHMat K) v.τ v.y H ↔ IsPepDualFeasible P v := by
  have hH_mem : H ∈ psdCone (Fin 0) := by
    rw [mem_psdCone_iff]; exact Subsingleton.elim H.toMatrix 0 ▸ Matrix.PosSemidef.zero
  simp [genPepDualFeasible, isPepDualFeasible_iff, zeroHMat, hH_mem]
/-- Weak duality for `(PEP)`: `P.obj ξ ≤ -P.c0 * v.τ`. -/
theorem pep_weak_duality {K M : ℕ} (P : PepProgram K M) {ξ : LiftedSpace K} {v : PepDualVar K M}
    (hξ : ξ ∈ P.xiSet) (hv : IsPepDualFeasible P v) : P.obj ξ ≤ pepDualObj P v :=
  genPep_weak_duality P (zeroHMat K) ((genPepXiSet_zero P).symm ▸ hξ)
    ((genPepDualFeasible_zero_iff P v 0).mpr hv)
/-- Weak duality between optimal values: `pepPrimalVal P ≤ pepDualVal P`. -/
theorem pepPrimalVal_le_pepDualVal {K M : ℕ} (P : PepProgram K M) (hP : P.xiSet.Nonempty)
    (hD : {v : PepDualVar K M | IsPepDualFeasible P v}.Nonempty) :
    pepPrimalVal P ≤ pepDualVal P := by
  rw [pepPrimalVal_def, pepDualVal_def]; refine le_csInf (hD.image _) fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸
    csSup_le (hP.image _) fun _ ⟨ξ, hξ, hEq'⟩ ↦ hEq' ▸ pep_weak_duality P hξ hv
/-- Slater strict feasibility condition for `(PEP)`. -/
def HasPepPrimalSlater {K M : ℕ} (P : PepProgram K M) : Prop :=
  ∃ ξ₀ : LiftedSpace K, ξ₀.fst.toMatrix.PosDef ∧ (∀ m, 0 < (P.lmi ξ₀).ofLp m) ∧
    inner ℝ P.cInit ξ₀ + P.c0 < 0
@[simp, grind =] theorem hasPepPrimalSlater_iff {K M : ℕ} (P : PepProgram K M) :
    HasPepPrimalSlater P ↔ ∃ ξ₀ : LiftedSpace K, ξ₀.fst.toMatrix.PosDef ∧
      (∀ m, 0 < (P.lmi ξ₀).ofLp m) ∧ inner ℝ P.cInit ξ₀ + P.c0 < 0 := by rfl
/-- **Strong duality and dual attainment for `(PEP)`** under Slater and boundedness above. -/
theorem pep_strong_duality_of_hasPepPrimalSlater_of_bddAbove {K M : ℕ} (P : PepProgram K M)
    (hS : HasPepPrimalSlater P) (hbdd : BddAbove (P.obj '' P.xiSet)) :
    ∃ v : PepDualVar K M, IsPepDualFeasible P v ∧ pepDualObj P v = pepPrimalVal P ∧
      pepPrimalVal P = pepDualVal P := by
  have hS' : genPepSlater P (zeroHMat K) := by
    rcases hS with ⟨ξ₀, hG₀, hlmi₀, hcinit₀⟩
    exact ⟨ξ₀, hG₀, hlmi₀, hcinit₀,
      (Subsingleton.elim (zeroHMat K ξ₀).toMatrix 0).symm ▸ posDef_zero_fin_zero⟩
  rw [← genPepXiSet_zero P] at hbdd
  obtain ⟨τ, y, H, hv_feas, hobj_eq, -⟩ := genPep_strong_duality_core P (zeroHMat K) hS' hbdd
  let v : PepDualVar K M := ⟨τ, y⟩; have hv := (genPepDualFeasible_zero_iff P v H).mp hv_feas
  rw [genPepXiSet_zero P, ← pepPrimalVal_def] at hobj_eq
  have hP_ne : P.xiSet.Nonempty := by
    rcases hS with ⟨ξ₀, hG₀, hlmi₀, hcinit₀⟩
    exact ⟨ξ₀, mem_psdCone_iff.mpr hG₀.posSemidef,
      mem_nonnegOrthant_iff.mpr fun m ↦ (hlmi₀ m).le, hcinit₀.le⟩
  refine ⟨v, hv, hobj_eq, le_antisymm (pepPrimalVal_le_pepDualVal P hP_ne ⟨v, hv⟩) ?_⟩
  rw [← hobj_eq, pepDualVal_def]
  have hbdd_d : BddBelow (pepDualObj P '' {w | IsPepDualFeasible P w}) :=
    ⟨pepPrimalVal P, fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸
      (pepPrimalVal_def P ▸ csSup_le (hP_ne.image _) fun _ ⟨ξ, hξ, hEq'⟩ ↦
        hEq' ▸ pep_weak_duality P hξ hw)⟩
  exact csInf_le hbdd_d ⟨v, hv, rfl⟩
/-- **Strong duality and dual attainment for `(PEP)`** under Slater and dual feasibility. -/
theorem pep_strong_duality_of_hasPepPrimalSlater {K M : ℕ} (P : PepProgram K M)
    (hS : HasPepPrimalSlater P) (hD : {v : PepDualVar K M | IsPepDualFeasible P v}.Nonempty) :
    ∃ v : PepDualVar K M, IsPepDualFeasible P v ∧ pepDualObj P v = pepPrimalVal P ∧
      pepPrimalVal P = pepDualVal P := by
  obtain ⟨v₀, hv₀⟩ := hD; exact pep_strong_duality_of_hasPepPrimalSlater_of_bddAbove P hS
    ⟨pepDualObj P v₀, fun _ ⟨ξ, hξ, hEq⟩ ↦ hEq ▸ pep_weak_duality P hξ hv₀⟩
end Papers.arxiv_2605_06585
