module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Drouot, "Geometric bulk conductances
   in even dimensions", arXiv:2610.16208 (v1), https://arxiv.org/abs/2610.16208. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16208.Defs

import Mathlib.Analysis.Convex.Segment
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Algebra.Module.ZLattice.Summable

/-!
# Lattice trace formulas, cochain convergence, and pairing identities

This module proves lattice summability, the trace-class kernel criterion, kernel formulas for
`indicatorOp` and `[P, 1_S]`, absolute convergence of the pairing `τ_P` (`lem:convergence`),
algebraic cochain properties, coboundary stability of controlled cochains, and the vanishing
pairing `τ_P(δψ) = τ_P(ψ) = 0` (`lem:pairing`) for Alexis Drouot, *Geometric bulk conductances in
even dimensions* (`arXiv:2610.16208v1`).

## Main declarations

* `Papers.«arxiv-2610.16208».summable_jBracket_inv_rpow`,
  `Papers.«arxiv-2610.16208».summable_jBracket_inv_d_add_one`
* `Papers.«arxiv-2610.16208».latticeHilbertBasis`,
  `Papers.«arxiv-2610.16208».hasSum_opKernel_comp`,
  `Papers.«arxiv-2610.16208».mem_traceClass_of_summable_opKernel`,
  `Papers.«arxiv-2610.16208».operatorTrace_eq_tsum_opKernel`,
  `Papers.«arxiv-2610.16208».opKernel_indicatorOp`,
  `Papers.«arxiv-2610.16208».opKernel_opComm_indicatorOp`
* `Papers.«arxiv-2610.16208».isControlled_zero`,
  `Papers.«arxiv-2610.16208».isControlled_neg`,
  `Papers.«arxiv-2610.16208».isControlled_smul`,
  `Papers.«arxiv-2610.16208».isControlled_add`,
  `Papers.«arxiv-2610.16208».isControlled_sub`,
  `Papers.«arxiv-2610.16208».isControlled_finset_sum`
* `Papers.«arxiv-2610.16208».piKernel_decay`,
  `Papers.«arxiv-2610.16208».piKernel_shift_one`,
  `Papers.«arxiv-2610.16208».summable_norm_mul_piKernel`,
  `Papers.«arxiv-2610.16208».summable_mul_piKernel`,
  `Papers.«arxiv-2610.16208».isControlled_coboundary`
* `Papers.«arxiv-2610.16208».tauP_zero`,
  `Papers.«arxiv-2610.16208».tauP_add`,
  `Papers.«arxiv-2610.16208».tauP_neg`,
  `Papers.«arxiv-2610.16208».tauP_sub`,
  `Papers.«arxiv-2610.16208».tauP_smul`,
  `Papers.«arxiv-2610.16208».tauP_finset_sum`,
  `Papers.«arxiv-2610.16208».tauP_coboundary_eq_tauP`,
  `Papers.«arxiv-2610.16208».tauP_eq_zero_of_isAlternating`,
  `Papers.«arxiv-2610.16208».tauP_coboundary_and_self_eq_zero`

## Source correspondence

* `cochain_note.tex:446-473` (`\label{lem:convergence}`): `piKernel_decay`,
  `summable_norm_mul_piKernel`, `summable_mul_piKernel`
* `cochain_note.tex:489-491`: `opKernel_opComm_indicatorOp`
* `cochain_note.tex:537-541`: `isControlled_coboundary`
* `cochain_note.tex:543-575` (`\label{lem:pairing}`): `tauP_coboundary_eq_tauP`,
  `tauP_eq_zero_of_isAlternating`, `tauP_coboundary_and_self_eq_zero`
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2610_16208

/-! ### Lattice summability -/

/-- For any real exponent `s > d`, `⟨x⟩^{-s}` is summable over `Fin d → ℤ`. -/
theorem summable_jBracket_inv_rpow {d : ℕ} {s : ℝ} (hs : (d : ℝ) < s) :
    Summable (fun x : Fin d → ℤ ↦ (jBracket (zToEuc d x)) ^ (-s)) := by
  have hs0 : 0 < s := lt_of_le_of_lt (Nat.cast_nonneg d) hs
  have hpi : Summable (fun x : Fin d → ℤ ↦ ‖x‖ ^ (-s)) :=
    TauCeti.summable_pi_int_norm_rpow (-s) (by simpa using neg_lt_neg hs)
  refine Summable.of_norm_bounded_eventually hpi ?_
  filter_upwards [(Set.finite_singleton (0 : Fin d → ℤ)).compl_mem_cofinite] with x hx
  have hle : ‖x‖ ≤ jBracket (zToEuc d x) := by
    refine le_trans ?_ (norm_le_jBracket (zToEuc d x))
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg (zToEuc d x))]
    intro i
    simpa [zToEuc_apply, Int.norm_eq_abs, Real.norm_eq_abs] using
      PiLp.norm_apply_le (zToEuc d x) i
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (jBracket_pos _).le _)]
  exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hx) hle (neg_nonpos.mpr hs0.le)

/-- The inverse bracket power `⟨x⟩^{-(d+1)}` is summable over `Fin d → ℤ`. -/
theorem summable_jBracket_inv_d_add_one (d : ℕ) :
    Summable (fun x : Fin d → ℤ ↦ (jBracket (zToEuc d x)) ^ (-((d : ℝ) + 1))) :=
  summable_jBracket_inv_rpow (by linarith)

private lemma summable_prod_mul {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) (hf : Summable f) (hg : Summable g) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) :=
  (summable_prod_of_nonneg fun p ↦ mul_nonneg (hf0 p.1) (hg0 p.2)).2
    ⟨fun a ↦ hg.mul_left (f a),
      (hf.mul_right (∑' b, g b)).congr fun _ ↦ tsum_mul_left.symm⟩

private lemma summable_fin_prod_of_nonneg {d k : ℕ} {f : (Fin d → ℤ) → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) :
    Summable (fun y : Fin k → (Fin d → ℤ) ↦ ∏ i : Fin k, f (y i)) := by
  induction k with
  | zero => exact Summable.of_finite
  | succ k ih =>
    let e := Fin.insertNthEquiv (fun _ : Fin (k + 1) ↦ (Fin d → ℤ)) 0
    rw [← e.summable_iff]
    let g : (Fin k → (Fin d → ℤ)) → ℝ := fun q ↦ ∏ i : Fin k, f (q i)
    have hrew : ((fun y : Fin (k + 1) → (Fin d → ℤ) ↦ ∏ i : Fin (k + 1), f (y i)) ∘ ⇑e) =
        fun p : (Fin d → ℤ) × (Fin k → (Fin d → ℤ)) ↦ f p.1 * g p.2 := by
      ext p; simp [e, g, Fin.prod_univ_succ]
    rw [hrew]
    exact summable_prod_mul (f := f) (g := g) hf0
      (fun q ↦ Finset.prod_nonneg fun i _ ↦ hf0 (q i)) hf ih

/-! ### Lattice Hilbert basis, kernel composition, and trace-class criterion -/

private noncomputable def latticeBasisVec (d m : ℕ) (p : (Fin d → ℤ) × Fin m) :
    LatticeHilbert d m :=
  lp.single 2 p.1 (EuclideanSpace.single p.2 (1 : ℂ))

private lemma inner_lp_single_euc {d m : ℕ} (x : Fin d → ℤ) (v : EuclideanSpace ℂ (Fin m))
    (f : LatticeHilbert d m) : ⟪(lp.single 2 x v : LatticeHilbert d m), f⟫_ℂ = ⟪v, f x⟫_ℂ :=
  lp.inner_single_left (G := fun _ ↦ EuclideanSpace ℂ (Fin m)) x v f

private lemma lp_single_apply_euc {d m : ℕ} (x y : Fin d → ℤ) (v : EuclideanSpace ℂ (Fin m)) :
    (lp.single (E := fun _ ↦ EuclideanSpace ℂ (Fin m)) 2 y v) x = if x = y then v else 0 := by
  rw [lp.coeFn_single, Pi.single_apply]

private lemma lp_smul_apply_euc {d m : ℕ} (c : ℂ) (f : LatticeHilbert d m) (x : Fin d → ℤ) :
    (c • f) x = c • f x :=
  congrFun (lp.coeFn_smul (E := fun _ ↦ EuclideanSpace ℂ (Fin m)) c f) x

private lemma hasSum_lp_single_euc {d m : ℕ} (f : LatticeHilbert d m) :
    HasSum (fun y : Fin d → ℤ ↦ (lp.single 2 y (f y) : LatticeHilbert d m)) f :=
  lp.hasSum_single (E := fun _ ↦ EuclideanSpace ℂ (Fin m)) ENNReal.ofNat_ne_top f

private lemma norm_lp_single_euc {d m : ℕ} (x : Fin d → ℤ) (v : EuclideanSpace ℂ (Fin m)) :
    ‖(lp.single 2 x v : LatticeHilbert d m)‖ = ‖v‖ :=
  lp.norm_single (E := fun _ ↦ EuclideanSpace ℂ (Fin m)) (by norm_num) x v

private lemma latticeBasisVec_orthonormal (d m : ℕ) : Orthonormal ℂ (latticeBasisVec d m) := by
  rw [orthonormal_iff_ite]; intro ⟨x, a⟩ ⟨y, b⟩
  change ⟪(lp.single 2 x (EuclideanSpace.single a (1 : ℂ)) : LatticeHilbert d m),
    (lp.single 2 y (EuclideanSpace.single b (1 : ℂ)) : LatticeHilbert d m)⟫_ℂ = _
  rw [inner_lp_single_euc, lp_single_apply_euc]
  by_cases hxy : x = y
  · subst hxy; simp [EuclideanSpace.inner_single_left, PiLp.single_apply]
  · simp [hxy]

private lemma latticeBasisVec_orthogonal_eq_bot (d m : ℕ) :
    (Submodule.span ℂ (Set.range (latticeBasisVec d m)))ᗮ = ⊥ := by
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_bot]; ext x a
  have h0 : ⟪latticeBasisVec d m (x, a), f⟫_ℂ = 0 :=
    hf _ (Submodule.subset_span ⟨(x, a), rfl⟩)
  change ⟪(lp.single 2 x (EuclideanSpace.single a (1 : ℂ)) : LatticeHilbert d m), f⟫_ℂ = 0 at h0
  rw [inner_lp_single_euc, EuclideanSpace.inner_single_left, map_one, one_mul] at h0
  exact h0

/-- The canonical orthonormal Hilbert basis `e_{x, a}` of `LatticeHilbert d m`. -/
def latticeHilbertBasis (d m : ℕ) :
    HilbertBasis ((Fin d → ℤ) × Fin m) ℂ (LatticeHilbert d m) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (latticeBasisVec_orthonormal d m) (latticeBasisVec_orthogonal_eq_bot d m)

@[simp]
theorem latticeHilbertBasis_apply (d m : ℕ) (p : (Fin d → ℤ) × Fin m) :
    latticeHilbertBasis d m p = lp.single 2 p.1 (EuclideanSpace.single p.2 (1 : ℂ)) :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) p

private lemma hasSum_finEuc_op_of_apply {m : ℕ} {ι : Type*}
    {F : ι → EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    {S : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)}
    (hF : ∀ v, HasSum (fun i ↦ F i v) (S v)) : HasSum F S := by
  let b := EuclideanSpace.basisFun (Fin m) ℂ
  let L : Fin m → EuclideanSpace ℂ (Fin m) →L[ℂ]
      (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
    fun a ↦ ContinuousLinearMap.smulRightL ℂ _ _ (innerSL ℂ (b a))
  have hrep (T : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
      ∑ a : Fin m, L a (T (b a)) = T := by
    ext1 v
    simp only [FunLike.coe_sum, Finset.sum_apply, L, ContinuousLinearMap.smulRightL_apply_apply]
    change ∑ c : Fin m, ⟪b c, v⟫_ℂ • T (b c) = T v
    simp_rw [← map_smul]; rw [← map_sum, b.sum_repr' v]
  have hs := hasSum_sum (s := Finset.univ) fun a _ ↦ (hF (b a)).mapL (L a)
  simp_rw [hrep] at hs
  exact hs

/-- Composition of operators on `LatticeHilbert d m` expands via their matrix-block kernels. -/
theorem hasSum_opKernel_comp {d m : ℕ} (A B : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (x z : Fin d → ℤ) :
    HasSum (fun y : Fin d → ℤ ↦ opKernel A x y ∘L opKernel B y z) (opKernel (A ∘L B) x z) := by
  refine hasSum_finEuc_op_of_apply fun v ↦ ?_
  let L : LatticeHilbert d m →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    lp.evalCLM ℂ (fun _ : Fin d → ℤ ↦ EuclideanSpace ℂ (Fin m)) 2 x ∘L A
  have hfun (y : Fin d → ℤ) :
      L (lp.single 2 y (B (lp.single 2 z v) y)) = (opKernel A x y ∘L opKernel B y z) v := by
    simp only [L, ContinuousLinearMap.comp_apply, lp.evalCLM_apply]
    rw [opKernel_apply, opKernel_apply]
  have hlim : L (B (lp.single 2 z v)) = opKernel (A ∘L B) x z v := by
    simp only [L, ContinuousLinearMap.comp_apply, lp.evalCLM_apply]; rw [opKernel_apply]; rfl
  rw [← funext hfun, ← hlim]
  exact (hasSum_lp_single_euc (B (lp.single 2 z v))).mapL L

private lemma norm_rankOne_le {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (v : F) (u : E) :
    ‖rankOne ℂ v u‖ ≤ ‖v‖ * ‖u‖ := by
  rw [rankOne_def, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]

/-- If the matrix-block kernel norms `‖opKernel T x y‖` are summable over `(x, y) ∈ ℤ^d × ℤ^d`,
then `T` belongs to the trace-class ideal. -/
theorem mem_traceClass_of_summable_opKernel {d m : ℕ}
    (T : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (hT : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖opKernel T p.1 p.2‖)) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (LatticeHilbert d m) (LatticeHilbert d m)).finiteSubmodule := by
  let b := EuclideanSpace.basisFun (Fin m) ℂ
  let R : ((Fin d → ℤ) × (Fin d → ℤ)) × Fin m →
      (LatticeHilbert d m →L[ℂ] LatticeHilbert d m) :=
    fun p ↦ rankOne ℂ (lp.single 2 p.1.1 (opKernel T p.1.1 p.1.2 (b p.2)))
      (lp.single 2 p.1.2 (b p.2))
  have hR_le (p : ((Fin d → ℤ) × (Fin d → ℤ)) × Fin m) :
      ‖R p‖ ≤ ‖opKernel T p.1.1 p.1.2‖ := by
    have hb1 : ‖b p.2‖ = 1 := b.orthonormal.norm_eq_one p.2
    calc ‖R p‖
        ≤ ‖(lp.single 2 p.1.1 (opKernel T p.1.1 p.1.2 (b p.2)) : LatticeHilbert d m)‖ *
            ‖(lp.single 2 p.1.2 (b p.2) : LatticeHilbert d m)‖ := norm_rankOne_le _ _
      _ = ‖opKernel T p.1.1 p.1.2 (b p.2)‖ * 1 := by
          rw [norm_lp_single_euc, norm_lp_single_euc, hb1]
      _ ≤ ‖opKernel T p.1.1 p.1.2‖ := by
          simpa [hb1] using (opKernel T p.1.1 p.1.2).le_opNorm (b p.2)
  have hT_prod : Summable (fun p : ((Fin d → ℤ) × (Fin d → ℤ)) × Fin m ↦
      ‖opKernel T p.1.1 p.1.2‖) := by
    simpa only [mul_one] using summable_prod_mul (fun _ ↦ norm_nonneg _)
      (fun _ ↦ zero_le_one) hT (Summable.of_finite : Summable (fun _ : Fin m ↦ (1 : ℝ)))
  obtain ⟨S, hRS⟩ :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hR_le hT_prod).of_norm
  have hST : S = T := by
    ext u x a
    have hSu : HasSum (fun p ↦ (R p u) x) ((S u) x) :=
      (hRS.mapL (ContinuousLinearMap.apply ℂ _ u)).mapL
        (lp.evalCLM ℂ (fun _ : Fin d → ℤ ↦ EuclideanSpace ℂ (Fin m)) 2 x)
    have hRu (p : ((Fin d → ℤ) × (Fin d → ℤ)) × Fin m) :
        (R p u) x =
          if p.1.1 = x then ⟪b p.2, u p.1.2⟫_ℂ • opKernel T x p.1.2 (b p.2) else 0 := by
      dsimp only [R]
      rw [rankOne_apply, lp_smul_apply_euc, inner_lp_single_euc, lp_single_apply_euc]
      by_cases hpx : p.1.1 = x
      · subst hpx; simp
      · simp [hpx, Ne.symm hpx]
    have hTx : HasSum (fun y : Fin d → ℤ ↦ opKernel T x y (u y)) ((T u) x) := by
      let L : LatticeHilbert d m →L[ℂ] EuclideanSpace ℂ (Fin m) :=
        lp.evalCLM ℂ (fun _ : Fin d → ℤ ↦ EuclideanSpace ℂ (Fin m)) 2 x ∘L T
      have hfn (y) : L (lp.single 2 y (u y)) = opKernel T x y (u y) := by
        simp only [L, ContinuousLinearMap.comp_apply, lp.evalCLM_apply]; rw [opKernel_apply]
      rw [← funext hfn, show (T u) x = L u from rfl]
      exact (hasSum_lp_single_euc u).mapL L
    have hS_eq : (S u) x = (T u) x := by
      rw [← hSu.tsum_eq, ← hTx.tsum_eq]
      have hs := hSu.summable
      rw [hs.tsum_prod' (fun q ↦ hs.prod_factor q)]; simp_rw [tsum_fintype]
      have hq : Summable (fun q : (Fin d → ℤ) × (Fin d → ℤ) ↦ ∑ c : Fin m, (R (q, c) u) x) :=
        by simpa only [tsum_fintype] using hs.prod
      have hsw : Summable ((fun q ↦ ∑ c : Fin m, (R (q, c) u) x) ∘
          ⇑(Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ))) :=
        (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).summable_iff.mpr hq
      rw [← (Equiv.prodComm (Fin d → ℤ) (Fin d → ℤ)).tsum_eq
        (fun q ↦ ∑ c : Fin m, (R (q, c) u) x)]
      refine (hsw.tsum_prod' (fun y ↦ hsw.prod_factor y)).trans (tsum_congr fun y ↦ ?_)
      have hrow : (fun x' ↦ ∑ c : Fin m, (R ((x', y), c) u) x) =
          fun x' ↦ if x' = x then opKernel T x y (u y) else 0 := by
        funext x'; simp_rw [hRu]; split_ifs
        · simp_rw [← map_smul]; rw [← map_sum, b.sum_repr' (u y)]
        · simp
      exact (tsum_congr fun x' ↦ congrFun hrow x').trans
        (tsum_ite_eq x (fun _ ↦ opKernel T x y (u y)))
    exact congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v a) hS_eq
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass]
  have hnuc := ContinuousLinearMap.nuclearENorm_le_tsum_of_hasSum (hST ▸ hRS)
  have hle_e : (∑' p, (R p).nuclearENorm) ≤
      ∑' p : ((Fin d → ℤ) × (Fin d → ℤ)) × Fin m, ENNReal.ofReal ‖opKernel T p.1.1 p.1.2‖ := by
    refine tsum_le_tsum fun p ↦ ?_
    rw [ContinuousLinearMap.nuclearENorm_rankOne, ← ofReal_norm, ← ofReal_norm,
      norm_lp_single_euc, norm_lp_single_euc, b.orthonormal.norm_eq_one p.2, ENNReal.ofReal_one,
      mul_one]
    exact ENNReal.ofReal_le_ofReal <| by
      calc ‖opKernel T p.1.1 p.1.2 (b p.2)‖
          ≤ ‖opKernel T p.1.1 p.1.2‖ * ‖b p.2‖ := (opKernel T _ _).le_opNorm _
        _ = ‖opKernel T p.1.1 p.1.2‖ := by rw [b.orthonormal.norm_eq_one p.2, mul_one]
  refine lt_of_le_of_lt (hnuc.trans hle_e) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hT_prod]
  exact ENNReal.ofReal_lt_top

/-- When `‖opKernel T x y‖` is summable over `ℤ^d × ℤ^d`, the operator trace of `T` equals the
sum of the diagonal block traces `∑' x, tr(opKernel T x x)`. -/
theorem operatorTrace_eq_tsum_opKernel {d m : ℕ}
    (T : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (hT : Summable (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ ‖opKernel T p.1 p.2‖)) :
    T.operatorTrace = ∑' x : Fin d → ℤ,
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m)) (opKernel T x x).toLinearMap := by
  have hmem := mem_traceClass_of_summable_opKernel T hT
  let B := latticeHilbertBasis d m
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem B]
  have hsum := (ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hmem B).of_norm
  rw [hsum.tsum_prod' (fun x ↦ hsum.prod_factor x)]
  refine tsum_congr fun x ↦ ?_
  rw [tsum_fintype]
  let b := EuclideanSpace.basisFun (Fin m) ℂ
  rw [LinearMap.trace_eq_sum_inner (opKernel T x x).toLinearMap b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hBa : B (x, a) = (lp.single 2 x (b a) : LatticeHilbert d m) := by
    rw [latticeHilbertBasis_apply, EuclideanSpace.basisFun_apply]
  rw [hBa, inner_lp_single_euc]
  exact congrArg (fun w ↦ ⟪b a, w⟫_ℂ) (opKernel_apply T x x (b a)).symm

private lemma indicatorOp_lp_single {d m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (y : Fin d → ℤ) (v : EuclideanSpace ℂ (Fin m)) :
    indicatorOp d m S (lp.single 2 y v) = by
      classical
      exact if zToEuc d y ∈ S then lp.single 2 y v else 0 := by
  ext z c; rw [indicatorOp_apply]; classical
  by_cases hzy : z = y
  · subst hzy; split_ifs <;> simp
  · rw [lp.coeFn_single, Pi.single_apply]; split_ifs <;> simp_all

/-- Matrix-block kernel of the indicator multiplication operator `indicatorOp d m S`. -/
theorem opKernel_indicatorOp {d m : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x y : Fin d → ℤ) :
    opKernel (indicatorOp d m S) x y = by
      classical
      exact if x = y then
        (if zToEuc d x ∈ S then (1 : ℂ) else 0) •
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m))
      else 0 := by
  ext v a; rw [opKernel_apply, indicatorOp_lp_single]; classical
  by_cases hxy : x = y
  · subst hxy; split_ifs <;> simp_all
  · split_ifs <;> simp [hxy]

/-- Matrix-block kernel of `[P, 1_S]`: `[P, 1_S](x, y) = (1_S(y) - 1_S(x)) P(x, y)`. -/
theorem opKernel_opComm_indicatorOp {d m : ℕ}
    (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (S : Set (EuclideanSpace ℝ (Fin d))) (x y : Fin d → ℤ) :
    opKernel (opComm P (indicatorOp d m S)) x y = by
      classical
      exact ((if zToEuc d y ∈ S then (1 : ℂ) else 0) -
        (if zToEuc d x ∈ S then (1 : ℂ) else 0)) • opKernel P x y := by
  ext v a
  have hsub (f g : LatticeHilbert d m) : (f - g) x = f x - g x :=
    congrFun (lp.coeFn_sub (E := fun _ ↦ EuclideanSpace ℂ (Fin m)) f g) x
  rw [opKernel_apply, opComm_def, sub_apply, hsub, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, indicatorOp_apply, indicatorOp_lp_single]
  classical
  rw [← opKernel_apply P x y v]
  by_cases hy : zToEuc d y ∈ S <;> by_cases hx : zToEuc d x ∈ S <;> simp [hy, hx]

/-! ### Cochain algebra, `piKernel` decay, `τ_P` convergence, and coboundaries -/

/-- The zero cochain is controlled. -/
theorem isControlled_zero (d k : ℕ) : IsControlled (0 : Cochain d k) :=
  (isControlled_iff _).mpr ⟨1, 1, le_rfl, le_rfl, fun _ ↦ by
    simp only [Pi.zero_apply, norm_zero, one_mul, Real.rpow_one]
    exact mul_nonneg (jBracketReal_pos _).le (Real.rpow_nonneg (jBracket_pos _).le _)⟩

/-- Negation preserves controlled cochains. -/
theorem isControlled_neg {d k : ℕ} {φ : Cochain d k} (hφ : IsControlled φ) :
    IsControlled (-φ) := by
  rw [isControlled_iff] at hφ ⊢
  rcases hφ with ⟨C, M, hC, hM, hb⟩
  exact ⟨C, M, hC, hM, fun x ↦ by simpa using hb x⟩

/-- Scalar multiplication preserves controlled cochains. -/
theorem isControlled_smul (c : ℂ) {d k : ℕ} {φ : Cochain d k} (hφ : IsControlled φ) :
    IsControlled (c • φ) := by
  rw [isControlled_iff] at hφ ⊢
  rcases hφ with ⟨C, M, hC, hM, hb⟩
  refine ⟨‖c‖ * C + 1, M, le_add_of_nonneg_left (mul_nonneg (norm_nonneg c) (by linarith)), hM,
    fun x ↦ ?_⟩
  have h1 : 0 ≤ (jBracketReal (cochainDiam x)) ^ M *
      (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) :=
    mul_nonneg (Real.rpow_nonneg (jBracketReal_pos _).le _) (Real.rpow_nonneg (jBracket_pos _).le _)
  calc ‖(c • φ) x‖ = ‖c‖ * ‖φ x‖ := norm_mul c (φ x)
    _ ≤ ‖c‖ * (C * (jBracketReal (cochainDiam x)) ^ M *
          (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _)
    _ ≤ _ := by nlinarith

/-- Sum of two controlled cochains is controlled. -/
theorem isControlled_add {d k : ℕ} {φ ψ : Cochain d k}
    (hφ : IsControlled φ) (hψ : IsControlled ψ) : IsControlled (φ + ψ) := by
  rw [isControlled_iff] at hφ hψ ⊢
  rcases hφ with ⟨C₁, M₁, hC₁, hM₁, hb₁⟩
  rcases hψ with ⟨C₂, M₂, hC₂, hM₂, hb₂⟩
  refine ⟨C₁ + C₂, max M₁ M₂, by linarith, le_sup_of_le_left hM₁, fun x ↦ ?_⟩
  have h1 := one_le_jBracketReal (cochainDiam x)
  have hr₁ := Real.rpow_le_rpow_of_exponent_le h1 (le_max_left M₁ M₂)
  have hr₂ := Real.rpow_le_rpow_of_exponent_le h1 (le_max_right M₁ M₂)
  have hjb : 0 ≤ (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) :=
    Real.rpow_nonneg (jBracket_pos _).le _
  calc ‖(φ + ψ) x‖ ≤ ‖φ x‖ + ‖ψ x‖ := norm_add_le _ _
    _ ≤ C₁ * (jBracketReal (cochainDiam x)) ^ max M₁ M₂ *
          (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) +
        C₂ * (jBracketReal (cochainDiam x)) ^ max M₁ M₂ *
          (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) := by
        refine add_le_add ((hb₁ x).trans ?_) ((hb₂ x).trans ?_) <;> gcongr
    _ = _ := by ring

/-- Difference of two controlled cochains is controlled. -/
theorem isControlled_sub {d k : ℕ} {φ ψ : Cochain d k}
    (hφ : IsControlled φ) (hψ : IsControlled ψ) : IsControlled (φ - ψ) :=
  (sub_eq_add_neg φ ψ) ▸ isControlled_add hφ (isControlled_neg hψ)

/-- Finite sums of controlled cochains are controlled. -/
theorem isControlled_finset_sum {ι : Type*} {d k : ℕ} (s : Finset ι)
    {f : ι → Cochain d k} (hf : ∀ i ∈ s, IsControlled (f i)) :
    IsControlled (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isControlled_zero d k
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact isControlled_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- The zero cochain is alternating. -/
theorem isAlternating_zero (d k : ℕ) : IsAlternating (0 : Cochain d k) :=
  (isAlternating_iff _).mpr fun _ _ ↦ by simp

/-- Sum of two alternating cochains is alternating. -/
theorem isAlternating_add {d k : ℕ} {φ ψ : Cochain d k}
    (hφ : IsAlternating φ) (hψ : IsAlternating ψ) : IsAlternating (φ + ψ) := by
  rw [isAlternating_iff] at hφ hψ ⊢
  intro x π; simp only [Pi.add_apply, hφ x π, hψ x π]; ring

/-- Negation preserves alternating cochains. -/
theorem isAlternating_neg {d k : ℕ} {φ : Cochain d k} (hφ : IsAlternating φ) :
    IsAlternating (-φ) := by
  rw [isAlternating_iff] at hφ ⊢
  intro x π; simp only [Pi.neg_apply, hφ x π]; ring

/-- Difference of two alternating cochains is alternating. -/
theorem isAlternating_sub {d k : ℕ} {φ ψ : Cochain d k}
    (hφ : IsAlternating φ) (hψ : IsAlternating ψ) : IsAlternating (φ - ψ) :=
  (sub_eq_add_neg φ ψ) ▸ isAlternating_add hφ (isAlternating_neg hψ)

/-- Scalar multiplication preserves alternating cochains. -/
theorem isAlternating_smul (c : ℂ) {d k : ℕ} {φ : Cochain d k} (hφ : IsAlternating φ) :
    IsAlternating (c • φ) := by
  rw [isAlternating_iff] at hφ ⊢
  intro x π; simp only [Pi.smul_apply, smul_eq_mul, hφ x π]; ring

private lemma norm_trace_le {m : ℕ}
    (T : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    ‖LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m)) T.toLinearMap‖ ≤ (m : ℝ) * ‖T‖ := by
  let b := EuclideanSpace.basisFun (Fin m) ℂ
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap b]
  calc ‖∑ a : Fin m, ⟪b a, T (b a)⟫_ℂ‖
      ≤ ∑ a : Fin m, ‖⟪b a, T (b a)⟫_ℂ‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin m, ‖T‖ := Finset.sum_le_sum fun a _ ↦ by
        have hb1 := b.orthonormal.norm_eq_one a
        calc ‖⟪b a, T (b a)⟫_ℂ‖ ≤ ‖b a‖ * ‖T (b a)‖ := norm_inner_le_norm _ _
          _ ≤ ‖b a‖ * (‖T‖ * ‖b a‖) := by gcongr; exact T.le_opNorm _
          _ = ‖T‖ := by simp [hb1]
    _ = (m : ℝ) * ‖T‖ := by simp

private lemma norm_list_prod_le_of_nonempty {A : Type*} [NormedRing A] :
    ∀ (L : List A), L ≠ [] → ‖L.prod‖ ≤ (L.map norm).prod
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: t, _ => by
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (norm_list_prod_le_of_nonempty (b :: t) (List.cons_ne_nil _ _)) (norm_nonneg _))

private lemma fin_telescope {G : Type*} [AddCommGroup G] {k : ℕ} (y : Fin (k + 1) → G)
    (i : Fin (k + 1)) :
    y i - y 0 = ∑ j : Fin k, if (j : ℕ) < (i : ℕ) then y j.succ - y j.castSucc else 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hsplit : (fun j : Fin k ↦ if (j : ℕ) < (i.succ : ℕ) then y j.succ - y j.castSucc
          else 0) =
        fun j : Fin k ↦ (if j = i then y i.succ - y i.castSucc else 0) +
          (if (j : ℕ) < (i.castSucc : ℕ) then y j.succ - y j.castSucc else 0) := by
      ext j; by_cases hj : j = i
      · subst hj; simp
      · have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hj (Fin.ext h)
        have h1 : ((j : ℕ) < (i.succ : ℕ)) ↔ ((j : ℕ) < (i.castSucc : ℕ)) := by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega
        by_cases hlt : (j : ℕ) < (i.castSucc : ℕ)
        · simp only [hj, ↓reduceIte, zero_add, hlt, h1.mpr hlt]
        · simp only [hj, ↓reduceIte, zero_add, hlt, mt h1.mp hlt]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ i) h), ← ih]
    abel

private lemma cochainDiam_le_two_mul_sum {d k : ℕ} (x : Fin (k + 1) → (Fin d → ℤ)) :
    cochainDiam x ≤ 2 * ∑ i : Fin k, ‖zToEuc d (x i.succ - x i.castSucc)‖ := by
  rw [cochainDiam_le_iff]; intro p q
  have hbd (r : Fin (k + 1)) :
      ‖zToEuc d (x r - x 0)‖ ≤ ∑ i : Fin k, ‖zToEuc d (x i.succ - x i.castSucc)‖ := by
    rw [zToEuc_sub, fin_telescope (fun j ↦ zToEuc d (x j)) r]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    split_ifs <;> simp [zToEuc_sub, norm_nonneg]
  have hdiff : zToEuc d (x p - x q) = zToEuc d (x p - x 0) - zToEuc d (x q - x 0) := by
    rw [← zToEuc_sub]; congr 1; abel
  rw [hdiff]
  linarith [norm_sub_le (zToEuc d (x p - x 0)) (zToEuc d (x q - x 0)), hbd p, hbd q]

private lemma jBracketReal_le_one_add {r : ℝ} (hr : 0 ≤ r) : jBracketReal r ≤ 1 + r :=
  (jBracketReal_def r).symm ▸ Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

private lemma jBracketReal_cochainDiam_le_prod {d k : ℕ} (x : Fin (k + 1) → (Fin d → ℤ)) :
    jBracketReal (cochainDiam x) ≤
      (2 * (k : ℝ) + 1) * ∏ i : Fin k, jBracket (zToEuc d (x i.succ - x i.castSucc)) := by
  set Pprod := ∏ i : Fin k, jBracket (zToEuc d (x i.succ - x i.castSucc))
  have hP1 : 1 ≤ Pprod := Finset.one_le_prod₀ fun i _ ↦ one_le_jBracket _
  have hsum_le : ∑ i : Fin k, ‖zToEuc d (x i.succ - x i.castSucc)‖ ≤ (k : ℝ) * Pprod := by
    calc ∑ i : Fin k, ‖zToEuc d (x i.succ - x i.castSucc)‖
        ≤ ∑ _ : Fin k, Pprod := Finset.sum_le_sum fun i _ ↦ (norm_le_jBracket _).trans <| by
          dsimp only [Pprod]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          exact le_mul_of_one_le_right (le_trans zero_le_one (one_le_jBracket _))
            (Finset.one_le_prod₀ fun j _ ↦ one_le_jBracket (zToEuc d (x j.succ - x j.castSucc)))
      _ = (k : ℝ) * Pprod := by simp
  calc jBracketReal (cochainDiam x)
      ≤ 1 + cochainDiam x := jBracketReal_le_one_add (cochainDiam_nonneg x)
    _ ≤ Pprod + 2 * (k : ℝ) * Pprod := by
        linarith [cochainDiam_le_two_mul_sum x, hsum_le]
    _ = (2 * (k : ℝ) + 1) * Pprod := by ring

private lemma prod_rpow_neg_nat {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i)
    (N : ℕ) : (∏ i ∈ s, f i) ^ (-(N : ℝ)) = ∏ i ∈ s, (f i) ^ (-(N : ℝ)) := by
  have hpos := Finset.prod_pos hf
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Real.rpow_neg (hf i hi).le, Real.rpow_natCast]

private lemma jBracket_sub_symm {d : ℕ} (u v : Fin d → ℤ) :
    jBracket (zToEuc d (u - v)) = jBracket (zToEuc d (v - u)) := by
  rw [jBracket_def, jBracket_def,
    show zToEuc d (u - v) = -zToEuc d (v - u) by rw [← zToEuc_neg]; congr 1; abel, norm_neg]

private lemma prod_opKernel_decay {d m k : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin (k + 1) → (Fin d → ℤ),
      (∏ i : Fin k, ‖opKernel P (x i.castSucc) (x i.succ)‖) ≤
        C * (jBracketReal (cochainDiam x)) ^ (-(N : ℝ)) *
          ∏ i : Fin k, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ)) := by
  obtain ⟨C₂, hC₂, hdecay⟩ := (isShortRangeProjector_iff P).mp hP |>.2 (2 * N)
  refine ⟨C₂ ^ k * (2 * (k : ℝ) + 1) ^ N, by positivity, fun x ↦ ?_⟩
  have hstep (i : Fin k) : ‖opKernel P (x i.castSucc) (x i.succ)‖ ≤
      C₂ * ((jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ)) *
        (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ))) := by
    have hpow : (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-((2 * N : ℕ) : ℝ)) =
        (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ)) *
          (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ)) := by
      rw [← Real.rpow_add (jBracket_pos _)]; congr 1; push_cast; ring
    simpa only [jBracket_sub_symm (x i.castSucc) (x i.succ), hpow] using
      hdecay (x i.castSucc) (x i.succ)
  have h_all : ∏ i : Fin k, ‖opKernel P (x i.castSucc) (x i.succ)‖ ≤
      C₂ ^ k * (∏ i : Fin k, jBracket (zToEuc d (x i.succ - x i.castSucc)) ^ (-(N : ℝ))) *
        (∏ i : Fin k, jBracket (zToEuc d (x i.succ - x i.castSucc)) ^ (-(N : ℝ))) := by
    calc _ ≤ ∏ i : Fin k, C₂ * (jBracket (zToEuc d (x i.succ - x i.castSucc)) ^ (-(N : ℝ)) *
            jBracket (zToEuc d (x i.succ - x i.castSucc)) ^ (-(N : ℝ))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hstep i
      _ = _ := by
          simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          ring
  have hdiam_bound :
      (∏ i : Fin k, jBracket (zToEuc d (x i.succ - x i.castSucc)) ^ (-(N : ℝ))) ≤
        (2 * (k : ℝ) + 1) ^ N * (jBracketReal (cochainDiam x)) ^ (-(N : ℝ)) := by
    rw [← prod_rpow_neg_nat Finset.univ _ (fun _ _ ↦ jBracket_pos _) N]
    have hc : 0 < (2 * (k : ℝ) + 1) := by positivity
    have h2 := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hc) (jBracketReal_pos _))
      ((inv_mul_le_iff₀ hc).mpr (jBracketReal_cochainDiam_le_prod x)) (by simp : -(N : ℝ) ≤ 0)
    refine h2.trans_eq ?_
    rw [Real.mul_rpow (inv_pos.mpr hc).le (jBracketReal_pos _).le,
      Real.rpow_neg (inv_pos.mpr hc).le, Real.rpow_natCast, inv_pow, inv_inv]
  have hnn : 0 ≤ ∏ i : Fin k, jBracket (zToEuc d (x i.succ - x i.castSucc)) ^ (-(N : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (jBracket_pos _).le _
  have hdn : 0 ≤ (jBracketReal (cochainDiam x)) ^ (-(N : ℝ)) :=
    Real.rpow_nonneg (jBracketReal_pos _).le _
  calc _ ≤ C₂ ^ k * ((2 * (k : ℝ) + 1) ^ N * (jBracketReal (cochainDiam x)) ^ (-(N : ℝ))) *
          ∏ i : Fin k, jBracket (zToEuc d (x i.succ - x i.castSucc)) ^ (-(N : ℝ)) :=
        h_all.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdiam_bound (by positivity)) hnn)
    _ = _ := by ring

/-- Super-polynomial decay of `Π_P(x)` in the diameter and step sizes (`lem:convergence`). -/
theorem piKernel_decay {d m k : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Fin (k + 1) → (Fin d → ℤ),
      ‖piKernel P x‖ ≤ C * (jBracketReal (cochainDiam x)) ^ (-(N : ℝ)) *
        ∏ i : Fin k, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ)) := by
  obtain ⟨C₀, hC₀, h0⟩ := (isShortRangeProjector_iff P).mp hP |>.2 0
  obtain ⟨C₁, hC₁, hprod⟩ := prod_opKernel_decay (k := k) hP N
  refine ⟨max 1 (m : ℝ) * C₀ * C₁, by positivity, fun x ↦ ?_⟩
  rw [piKernel_def]
  have htr := norm_trace_le
    (List.ofFn (fun i : Fin (k + 1) ↦ opKernel P (x i) (x (i + 1)))).prod
  have hprod_le :
      ‖(List.ofFn (fun i : Fin (k + 1) ↦ opKernel P (x i) (x (i + 1)))).prod‖ ≤
        (∏ i : Fin k, ‖opKernel P (x i.castSucc) (x i.succ)‖) *
          ‖opKernel P (x (Fin.last k)) (x 0)‖ := by
    have h1 := norm_list_prod_le_of_nonempty
      (List.ofFn (fun i : Fin (k + 1) ↦ opKernel P (x i) (x (i + 1)))) (by simp [List.ofFn_succ])
    rw [List.map_ofFn, List.prod_ofFn, Fin.prod_univ_castSucc] at h1
    refine h1.trans_eq ?_
    have hlast : Fin.last k + 1 = (0 : Fin (k + 1)) := by ext; simp
    have hcast (i : Fin k) : (i.castSucc : Fin (k + 1)) + 1 = i.succ := by
      have hk1 : 1 < k + 1 := Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Fin.val_castSucc, Fin.val_succ,
        Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt (show (i : ℕ) + 1 < k + 1 from i.succ.isLt)]
    simp [hlast, hcast]
  have hlast_le : ‖opKernel P (x (Fin.last k)) (x 0)‖ ≤ C₀ := by
    simpa using h0 (x (Fin.last k)) (x 0)
  have hnn_prod : 0 ≤ C₁ * (jBracketReal (cochainDiam x)) ^ (-(N : ℝ)) *
      ∏ i : Fin k, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ)) :=
    mul_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg (jBracketReal_pos _).le _))
      (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (jBracket_pos _).le _)
  have hprod_all : ‖(List.ofFn (fun i : Fin (k + 1) ↦ opKernel P (x i) (x (i + 1)))).prod‖ ≤
      C₀ * (C₁ * (jBracketReal (cochainDiam x)) ^ (-(N : ℝ)) *
        ∏ i : Fin k, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ))) :=
    hprod_le.trans (by
      rw [mul_comm C₀]
      exact mul_le_mul (hprod x) hlast_le (norm_nonneg _) hnn_prod)
  calc ‖LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m))
          ((List.ofFn (fun i : Fin (k + 1) ↦ opKernel P (x i) (x (i + 1)))).prod.toLinearMap)‖
      ≤ max 1 (m : ℝ) * ‖(List.ofFn (fun i : Fin (k + 1) ↦
          opKernel P (x i) (x (i + 1)))).prod‖ :=
        htr.trans (mul_le_mul_of_nonneg_right (le_max_right 1 _) (norm_nonneg _))
    _ ≤ max 1 (m : ℝ) * (C₀ * (C₁ * (jBracketReal (cochainDiam x)) ^ (-(N : ℝ)) *
          ∏ i : Fin k, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hprod_all (le_trans zero_le_one (le_max_left 1 _))
    _ = _ := by ring

private def stepDiffEquiv (d k : ℕ) :
    (Fin (k + 1) → (Fin d → ℤ)) ≃ (Fin d → ℤ) × (Fin k → (Fin d → ℤ)) where
  toFun x := (x 0, fun i : Fin k ↦ x i.succ - x i.castSucc)
  invFun p i := p.1 + ∑ j : Fin k, if (j : ℕ) < (i : ℕ) then p.2 j else 0
  left_inv x := by
    ext i a
    have h := congrArg (fun v : Fin d → ℤ ↦ v a) (fin_telescope x i)
    rw [Pi.sub_apply] at h
    dsimp only
    rw [Pi.add_apply]
    omega
  right_inv p := by
    ext1
    · simp
    · ext i a
      have hdiff : (∑ j : Fin k, if (j : ℕ) < (i.succ : ℕ) then p.2 j else 0) -
          (∑ j : Fin k, if (j : ℕ) < (i.castSucc : ℕ) then p.2 j else 0) = p.2 i := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
          have h1 : ((j : ℕ) < (i.succ : ℕ)) ↔ ((j : ℕ) < (i.castSucc : ℕ)) := by
            simp only [Fin.val_succ, Fin.val_castSucc]; omega
          by_cases hlt : (j : ℕ) < (i.castSucc : ℕ)
          · simp only [hlt, h1.mpr hlt, ↓reduceIte, sub_self]
          · simp only [hlt, mt h1.mp hlt, ↓reduceIte, sub_self]
        · simp
      have h := congrArg (fun v : Fin d → ℤ ↦ v a) hdiff
      rw [Pi.sub_apply] at h
      dsimp only
      rw [Pi.sub_apply, Pi.add_apply, Pi.add_apply]
      omega

/-- Absolute summability of `φ(x) * Π_P(x)` for a controlled cochain `φ` (`lem:convergence`). -/
theorem summable_norm_mul_piKernel {d m k : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {φ : Cochain d k} (hφ : IsControlled φ) :
    Summable (fun x : Fin (k + 1) → (Fin d → ℤ) ↦ ‖φ x * piKernel P x‖) := by
  rw [isControlled_iff] at hφ
  rcases hφ with ⟨C, M, hC, hM, hbound⟩
  let N : ℕ := Nat.ceil M + d + 1
  have hMN : M ≤ (N : ℝ) := (Nat.le_ceil M).trans (by
    exact_mod_cast (by omega : Nat.ceil M ≤ Nat.ceil M + d + 1))
  have hdN : (d : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (by omega : d + 1 ≤ Nat.ceil M + d + 1)
  obtain ⟨C_N, hC_N, hpi⟩ := piKernel_decay (k := k) hP N
  let w : (Fin d → ℤ) → ℝ := fun y ↦ (jBracket (zToEuc d y)) ^ (-((d : ℝ) + 1))
  have hw0 (y : Fin d → ℤ) : 0 ≤ w y := Real.rpow_nonneg (jBracket_pos _).le _
  have hC0 : 0 ≤ C := by linarith
  have h1 := summable_fin_prod_of_nonneg (k := k) hw0 (summable_jBracket_inv_d_add_one d)
  have h2 := (summable_jBracket_inv_d_add_one d).mul_left (C * C_N)
  have hg_sum := summable_prod_mul (fun y ↦ mul_nonneg (mul_nonneg hC0 hC_N.le) (hw0 y))
    (fun q ↦ Finset.prod_nonneg fun i _ ↦ hw0 (q i)) h2 h1
  have hcomp := (stepDiffEquiv d k).summable_iff.mpr hg_sum
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hcomp
  have hdiam_le : (jBracketReal (cochainDiam x)) ^ M *
      (jBracketReal (cochainDiam x)) ^ (-(N : ℝ)) ≤ 1 := by
    rw [← Real.rpow_add (jBracketReal_pos _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_jBracketReal _) (by linarith)
  have hstep_le :
      (∏ i : Fin k, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ))) ≤
        ∏ i : Fin k, w (x i.succ - x i.castSucc) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (jBracket_pos _).le _) fun i _ ↦
      Real.rpow_le_rpow_of_exponent_le (one_le_jBracket _) (by linarith)
  have h1_le : ((C * C_N) * w (x 0)) * ((jBracketReal (cochainDiam x)) ^ M *
      (jBracketReal (cochainDiam x)) ^ (-(N : ℝ))) ≤ (C * C_N) * w (x 0) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hdiam_le
      (mul_nonneg (mul_nonneg hC0 hC_N.le) (hw0 (x 0)))
  have hprod_nn : 0 ≤ ∏ i : Fin k,
      (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ)) :=
    Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (jBracket_pos _).le _
  have hphi_nn : 0 ≤ C * (jBracketReal (cochainDiam x)) ^ M * w (x 0) :=
    mul_nonneg (mul_nonneg hC0 (Real.rpow_nonneg (jBracketReal_pos _).le _)) (hw0 (x 0))
  calc ‖φ x * piKernel P x‖ = ‖φ x‖ * ‖piKernel P x‖ := norm_mul _ _
    _ ≤ (C * (jBracketReal (cochainDiam x)) ^ M * w (x 0)) *
          (C_N * (jBracketReal (cochainDiam x)) ^ (-(N : ℝ)) *
            ∏ i : Fin k, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ))) :=
        mul_le_mul (hbound x) (hpi x) (norm_nonneg _) hphi_nn
    _ = ((C * C_N) * w (x 0)) * ((jBracketReal (cochainDiam x)) ^ M *
          (jBracketReal (cochainDiam x)) ^ (-(N : ℝ))) *
          ∏ i : Fin k, (jBracket (zToEuc d (x i.succ - x i.castSucc))) ^ (-(N : ℝ)) := by ring
    _ ≤ ((C * C_N) * w (x 0)) * ∏ i : Fin k, w (x i.succ - x i.castSucc) :=
        mul_le_mul h1_le hstep_le hprod_nn (mul_nonneg (mul_nonneg hC0 hC_N.le) (hw0 (x 0)))

/-- Summability of `φ(x) * Π_P(x)` for a controlled cochain `φ` (`lem:convergence`). -/
theorem summable_mul_piKernel {d m k : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {φ : Cochain d k} (hφ : IsControlled φ) :
    Summable (fun x : Fin (k + 1) → (Fin d → ℤ) ↦ φ x * piKernel P x) :=
  (summable_norm_mul_piKernel hP hφ).of_norm

/-- Pairing with the zero cochain vanishes. -/
@[simp]
theorem tauP_zero {d m k : ℕ} (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m) :
    tauP P (0 : Cochain d k) = 0 := by simp [tauP_def]

/-- Pairing `τ_P` is additive on controlled cochains. -/
theorem tauP_add {d m k : ℕ} {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m}
    (hP : IsShortRangeProjector P) {φ ψ : Cochain d k}
    (hφ : IsControlled φ) (hψ : IsControlled ψ) :
    tauP P (φ + ψ) = tauP P φ + tauP P ψ := by
  simp only [tauP_def, Pi.add_apply, add_mul]
  exact (summable_mul_piKernel hP hφ).tsum_add (summable_mul_piKernel hP hψ)

/-- Pairing `τ_P` commutes with negation. -/
theorem tauP_neg {d m k : ℕ} (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (φ : Cochain d k) : tauP P (-φ) = -tauP P φ := by
  simp only [tauP_def, Pi.neg_apply, neg_mul, tsum_neg]

/-- Pairing `τ_P` is subtractive on controlled cochains. -/
theorem tauP_sub {d m k : ℕ} {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m}
    (hP : IsShortRangeProjector P) {φ ψ : Cochain d k}
    (hφ : IsControlled φ) (hψ : IsControlled ψ) :
    tauP P (φ - ψ) = tauP P φ - tauP P ψ := by
  simp only [tauP_def, Pi.sub_apply, sub_mul]
  exact (summable_mul_piKernel hP hφ).tsum_sub (summable_mul_piKernel hP hψ)

/-- Pairing `τ_P` is `ℂ`-homogeneous. -/
theorem tauP_smul {d m k : ℕ} (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (c : ℂ) (φ : Cochain d k) : tauP P (c • φ) = c * tauP P φ := by
  simp only [tauP_def, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left]

/-- Pairing `τ_P` distributes over finite sums of controlled cochains. -/
theorem tauP_finset_sum {ι : Type*} {d m k : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    (s : Finset ι) {f : ι → Cochain d k} (hf : ∀ i ∈ s, IsControlled (f i)) :
    tauP P (∑ i ∈ s, f i) = ∑ i ∈ s, tauP P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, tauP_add hP
      (hf a (Finset.mem_insert_self a s))
      (isControlled_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def faceCochain {d k : ℕ} (φ : Cochain d k) (i : Fin (k + 2)) : Cochain d (k + 1) :=
  fun x ↦ ((-1 : ℂ) ^ (i : ℕ)) * φ (x ∘ i.succAbove)

private lemma isControlled_faceCochain {d k : ℕ} {φ : Cochain d k} (hφ : IsControlled φ)
    (i : Fin (k + 2)) : IsControlled (faceCochain φ i) := by
  rw [isControlled_iff] at hφ ⊢
  rcases hφ with ⟨C, M, hC, hM, hb⟩
  have hrt : 1 ≤ (Real.sqrt 2) ^ ((d : ℝ) + 1) :=
    Real.one_le_rpow (Real.one_le_sqrt.mpr (by norm_num)) (by positivity)
  refine ⟨C * (Real.sqrt 2) ^ ((d : ℝ) + 1), M + ((d : ℝ) + 1),
    one_le_mul_of_one_le_of_one_le hC hrt, by linarith, fun x ↦ ?_⟩
  have hdiam_le : jBracketReal (cochainDiam (x ∘ i.succAbove)) ≤ jBracketReal (cochainDiam x) :=
    jBracketReal_mono (cochainDiam_nonneg _)
      (cochainDiam_le_iff.mpr fun a b ↦ norm_sub_le_cochainDiam x _ _)
  have hdiam_pow := Real.rpow_le_rpow (jBracketReal_pos _).le hdiam_le (by positivity : 0 ≤ M)
  have hjb0 :
      (jBracket (zToEuc d ((x ∘ i.succAbove) 0))) ^ (-((d : ℝ) + 1)) ≤
        (Real.sqrt 2) ^ ((d : ℝ) + 1) * (jBracketReal (cochainDiam x)) ^ ((d : ℝ) + 1) *
          (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) := by
    by_cases hi : i = 0
    · subst hi
      have hpeetre := jBracket_le_sqrt_two_mul (zToEuc d (x 0)) (zToEuc d (x (Fin.succ 0)))
      have hdiff : jBracket (zToEuc d (x 0) - zToEuc d (x (Fin.succ 0))) ≤
          jBracketReal (cochainDiam x) := by
        rw [← zToEuc_sub, jBracket_def, jBracketReal_def]
        have hle := norm_sub_le_cochainDiam x 0 (Fin.succ 0)
        have h0 := norm_nonneg (zToEuc d (x 0 - x (Fin.succ 0)))
        exact Real.sqrt_le_sqrt (by nlinarith)
      have hmul := hpeetre.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiff (Real.sqrt_nonneg 2)) (jBracket_pos _).le)
      have hc0 : 0 < Real.sqrt 2 * jBracketReal (cochainDiam x) :=
        mul_pos (Real.sqrt_pos.mpr zero_lt_two) (jBracketReal_pos _)
      have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hc0) (jBracket_pos _))
        ((inv_mul_le_iff₀ hc0).mpr hmul) (by linarith : -((d : ℝ) + 1) ≤ 0)
      rw [Real.mul_rpow (inv_pos.mpr hc0).le (jBracket_pos _).le, Real.inv_rpow hc0.le,
        Real.rpow_neg hc0.le, inv_inv,
        Real.mul_rpow (Real.sqrt_nonneg 2) (jBracketReal_pos _).le] at hrpow
      simpa [Fin.succAbove_zero] using hrpow
    · have heq : (x ∘ i.succAbove) 0 = x 0 := by
        simp [Fin.succAbove_of_castSucc_lt i 0 (Fin.pos_iff_ne_zero.mpr hi)]
      rw [heq]
      have hd1 : 1 ≤ (jBracketReal (cochainDiam x)) ^ ((d : ℝ) + 1) :=
        Real.one_le_rpow (one_le_jBracketReal _) (by positivity)
      calc _ = 1 * (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hrt hd1)
            (Real.rpow_nonneg (jBracket_pos _).le _)
  rw [show ‖faceCochain φ i x‖ = ‖φ (x ∘ i.succAbove)‖ by simp [faceCochain]]
  have hC0 : 0 ≤ C := by linarith
  calc ‖φ (x ∘ i.succAbove)‖
      ≤ C * (jBracketReal (cochainDiam (x ∘ i.succAbove))) ^ M *
          (jBracket (zToEuc d ((x ∘ i.succAbove) 0))) ^ (-((d : ℝ) + 1)) := hb _
    _ ≤ C * (jBracketReal (cochainDiam x)) ^ M *
          ((Real.sqrt 2) ^ ((d : ℝ) + 1) * (jBracketReal (cochainDiam x)) ^ ((d : ℝ) + 1) *
            (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdiam_pow hC0) hjb0
          (Real.rpow_nonneg (jBracket_pos _).le _)
          (mul_nonneg hC0 (Real.rpow_nonneg (jBracketReal_pos _).le _))
    _ = C * (Real.sqrt 2) ^ ((d : ℝ) + 1) *
          ((jBracketReal (cochainDiam x)) ^ M * (jBracketReal (cochainDiam x)) ^ ((d : ℝ) + 1)) *
          (jBracket (zToEuc d (x 0))) ^ (-((d : ℝ) + 1)) := by ring
    _ = _ := by rw [← Real.rpow_add (jBracketReal_pos _)]

/-- Coboundary preserves controlled cochains (`eq:peetre`). -/
theorem isControlled_coboundary {d k : ℕ} {φ : Cochain d k} (hφ : IsControlled φ) :
    IsControlled (coboundary φ) := by
  have hrew : coboundary φ = ∑ i : Fin (k + 2), faceCochain φ i := by
    ext x; simp [coboundary_apply, faceCochain]
  exact hrew ▸ isControlled_finset_sum Finset.univ fun i _ ↦ isControlled_faceCochain hφ i

/-! ### Pairing identities (`lem:pairing`) -/

/-- Cyclic shift invariance of `piKernel` by one position. -/
theorem piKernel_shift_one {d m k : ℕ}
    (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m) (x : Fin (k + 1) → (Fin d → ℤ)) :
    piKernel P (fun i ↦ x (i + 1)) = piKernel P x := by
  rw [piKernel_def, piKernel_def]
  let f : Fin (k + 1) → (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :=
    fun i ↦ opKernel P (x i) (x (i + 1))
  have hL : (List.ofFn f).prod = f 0 * (List.ofFn (fun i : Fin k ↦ f i.succ)).prod := by
    rw [List.ofFn_succ, List.prod_cons]
  have hR : (List.ofFn (fun i : Fin (k + 1) ↦ opKernel P (x (i + 1)) (x (i + 1 + 1)))).prod =
      (List.ofFn (fun i : Fin k ↦ f i.succ)).prod * f 0 := by
    have hfun : (fun i : Fin (k + 1) ↦ opKernel P (x (i + 1)) (x (i + 1 + 1))) =
        fun i ↦ f (i + 1) := by ext i v a; simp [f, add_assoc]
    rw [hfun, List.ofFn_succ', List.prod_concat]
    have hlast : f (Fin.last k + 1) = f 0 := by congr 1; ext; simp
    have hcast (i : Fin k) : f (i.castSucc + 1) = f i.succ := by
      congr 1
      have hk1 : 1 < k + 1 := Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Fin.val_castSucc, Fin.val_succ,
        Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt (show (i : ℕ) + 1 < k + 1 from i.succ.isLt)]
    simp_rw [hlast, hcast]
  change LinearMap.trace ℂ _ ((List.ofFn (fun i : Fin (k + 1) ↦
      opKernel P (x (i + 1)) (x (i + 1 + 1)))).prod.toLinearMap) =
    LinearMap.trace ℂ _ ((List.ofFn f).prod.toLinearMap)
  rw [hR, hL, ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_mul]
  exact LinearMap.trace_mul_comm ℂ _ _

private lemma piKernel_shift {d m k : ℕ} (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    (r : Fin (k + 1)) (x : Fin (k + 1) → (Fin d → ℤ)) :
    piKernel P (fun i ↦ x (i + r)) = piKernel P x := by
  obtain ⟨n, hn⟩ := r
  induction n generalizing x with
  | zero => simp [show (⟨0, hn⟩ : Fin (k + 1)) = 0 from rfl]
  | succ n ih =>
    have hn0 : n < k + 1 := Nat.lt_of_succ_lt hn
    have hk1 : 1 < k + 1 := Nat.lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le n)) hn
    have hidx (i : Fin (k + 1)) : i + ⟨n + 1, hn⟩ = (i + ⟨n, hn0⟩) + 1 := by
      ext
      simp only [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hk1]
      rw [Nat.mod_add_mod]; congr 1
    have h1 : (fun i : Fin (k + 1) ↦ x (i + ⟨n + 1, hn⟩)) =
        fun i ↦ x ((i + ⟨n, hn0⟩) + 1) := funext fun i ↦ congrArg x (hidx i)
    rw [h1, ih (fun i ↦ x (i + 1)) hn0, piKernel_shift_one]

private noncomputable def traceCLM (m : ℕ) :
    (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) →L[ℂ] ℂ :=
  let b := EuclideanSpace.basisFun (Fin m) ℂ
  ∑ a : Fin m, (innerSL ℂ (b a)).comp (ContinuousLinearMap.apply ℂ _ (b a))

private lemma traceCLM_apply {m : ℕ}
    (T : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) :
    traceCLM m T = LinearMap.trace ℂ (EuclideanSpace ℂ (Fin m)) T.toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner T.toLinearMap (EuclideanSpace.basisFun (Fin m) ℂ)]
  simp [traceCLM]

private lemma tsum_piKernel_cons {d m k : ℕ} {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m}
    (hP : P ∘L P = P) (z : Fin (k + 1) → (Fin d → ℤ)) :
    ∑' y : Fin d → ℤ, piKernel P (Fin.cons y z) = piKernel P z := by
  let R : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
    (List.ofFn (fun j : Fin k ↦ opKernel P (z j.castSucc) (z j.succ))).prod
  have hprod (y : Fin d → ℤ) :
      (List.ofFn (fun j : Fin (k + 2) ↦
        opKernel P (Fin.cons (α := fun _ ↦ Fin d → ℤ) y z j)
          (Fin.cons (α := fun _ ↦ Fin d → ℤ) y z (j + 1)))).prod =
        opKernel P y (z 0) * (R * opKernel P (z (Fin.last k)) y) := by
    have h0 : (0 : Fin (k + 2)) + 1 = Fin.succ 0 := by ext; simp
    rw [List.ofFn_succ, List.prod_cons, Fin.cons_zero, h0, Fin.cons_succ]
    congr 1
    rw [List.ofFn_succ', List.prod_concat]
    have hlast : (Fin.last k).succ + 1 = (0 : Fin (k + 2)) := by ext; simp
    have hcast (i : Fin k) : i.castSucc.succ + 1 = i.succ.succ := by
      ext
      simp only [Fin.val_add, Fin.val_one, Fin.val_succ, Fin.val_castSucc]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [Fin.cons_succ, hlast, Fin.cons_zero, hcast, R]
  have hpi_eq (y : Fin d → ℤ) :
      piKernel P (Fin.cons y z) =
        traceCLM m ((opKernel P (z (Fin.last k)) y ∘L opKernel P y (z 0)) ∘L R) := by
    rw [piKernel_def, hprod, traceCLM_apply]
    change LinearMap.trace ℂ _
        (opKernel P y (z 0) * (R * opKernel P (z (Fin.last k)) y)).toLinearMap =
      LinearMap.trace ℂ _
        ((opKernel P (z (Fin.last k)) y * opKernel P y (z 0)) * R).toLinearMap
    rw [ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_mul,
      LinearMap.trace_mul_comm ℂ, mul_assoc, ← ContinuousLinearMap.toLinearMap_mul]
    exact LinearMap.trace_mul_comm ℂ _ _
  simp_rw [hpi_eq]
  have hcomp := hasSum_opKernel_comp P P (z (Fin.last k)) (z 0)
  let L := traceCLM m ∘L (ContinuousLinearMap.compL ℂ _ _ _).flip R
  have hsum : HasSum (fun y : Fin d → ℤ ↦ traceCLM m
        ((opKernel P (z (Fin.last k)) y ∘L opKernel P y (z 0)) ∘L R))
      (traceCLM m (opKernel P (z (Fin.last k)) (z 0) ∘L R)) := by
    simpa [L, hP] using hcomp.mapL L
  rw [hsum.tsum_eq, traceCLM_apply, piKernel_def]
  have hlast_prod :
      (List.ofFn (fun i : Fin (k + 1) ↦ opKernel P (z i) (z (i + 1)))).prod =
        R * opKernel P (z (Fin.last k)) (z 0) := by
    rw [List.ofFn_succ', List.prod_concat]
    have hlast : Fin.last k + 1 = (0 : Fin (k + 1)) := by ext; simp
    have hcast (i : Fin k) : i.castSucc + 1 = i.succ := by
      have hk1 : 1 < k + 1 := Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Fin.val_castSucc, Fin.val_succ,
        Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt (show (i : ℕ) + 1 < k + 1 from i.succ.isLt)]
    simp [R, hlast, hcast]
  rw [hlast_prod, ContinuousLinearMap.toLinearMap_mul]
  change LinearMap.trace ℂ _ (opKernel P (z (Fin.last k)) (z 0) * R).toLinearMap = _
  rw [ContinuousLinearMap.toLinearMap_mul]
  exact LinearMap.trace_mul_comm ℂ _ _

private lemma tsum_piKernel_insertNth {d m k : ℕ}
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : P ∘L P = P)
    (i : Fin (k + 2)) (z : Fin (k + 1) → (Fin d → ℤ)) :
    ∑' y : Fin d → ℤ, piKernel P (i.insertNth y z) = piKernel P z := by
  let r : Fin (k + 1) := ⟨i.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  have hshift_eq (y : Fin d → ℤ) :
      (fun j : Fin (k + 2) ↦ (Fin.insertNth (α := fun _ ↦ Fin d → ℤ) i y z) (j + i)) =
        fun j : Fin (k + 2) ↦
          Fin.cons (α := fun _ ↦ Fin d → ℤ) y (fun j' : Fin (k + 1) ↦ z (j' + r)) j := by
    ext1 j
    refine Fin.cases (by simp) (fun j' ↦ ?_) j
    have hidx : j'.succ + i = i.succAbove (j' + r) := by
      have hval : (j' + r).val = (j'.val + i.val % (k + 1)) % (k + 1) := Fin.val_add j' r
      have hjlt := j'.isLt
      by_cases hil : i.val = k + 1
      · have hjr : (j' + r).val = j'.val := by
          rw [hval, hil, Nat.mod_self, add_zero, Nat.mod_eq_of_lt hjlt]
        have hlt : (j' + r).castSucc < i := by change (j' + r).val < i.val; rw [hjr]; omega
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
        apply Fin.ext
        rw [Fin.val_add, Fin.val_succ, Fin.val_castSucc, hjr, hil,
          show j'.val + 1 + (k + 1) = j'.val + (k + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : j'.val < k + 2)]
      · have hi_lt : i.val < k + 1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hil
        have hm : i.val % (k + 1) = i.val := Nat.mod_eq_of_lt hi_lt
        by_cases hsum : j'.val + i.val < k + 1
        · have hjr : (j' + r).val = j'.val + i.val := by
            rw [hval, hm, Nat.mod_eq_of_lt hsum]
          have hle : i ≤ (j' + r).castSucc := by change i.val ≤ (j' + r).val; rw [hjr]; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
          apply Fin.ext
          rw [Fin.val_add, Fin.val_succ, Fin.val_succ, hjr,
            Nat.mod_eq_of_lt (by omega : j'.val + 1 + i.val < k + 2)]
          omega
        · have hjr : (j' + r).val = j'.val + i.val - (k + 1) := by
            rw [hval, hm, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          have hlt : (j' + r).castSucc < i := by change (j' + r).val < i.val; rw [hjr]; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          apply Fin.ext
          rw [Fin.val_add, Fin.val_succ, Fin.val_castSucc, hjr,
            Nat.mod_eq_sub_mod (by omega : k + 2 ≤ j'.val + 1 + i.val),
            Nat.mod_eq_of_lt (by omega)]
          omega
    rw [Fin.cons_succ, hidx, Fin.insertNth_apply_succAbove]
  have hpi (y : Fin d → ℤ) : piKernel P (i.insertNth y z) =
      piKernel P (Fin.cons (α := fun _ ↦ Fin d → ℤ) y (fun j : Fin (k + 1) ↦ z (j + r))) := by
    rw [← piKernel_shift P i (i.insertNth y z)]
    exact congrArg (piKernel P) (hshift_eq y)
  rw [tsum_congr hpi, tsum_piKernel_cons hP (fun j : Fin (k + 1) ↦ z (j + r)),
    piKernel_shift P r z]

private lemma sum_neg_one_pow_odd_length (n : ℕ) :
    ∑ i : Fin (2 * n + 1), ((-1 : ℂ) ^ (i : ℕ)) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ, ih]
    ring

/-- For even `d > 0`, `τ_P(δψ) = τ_P(ψ)` for every controlled `(d - 1)`-cochain `ψ`. -/
theorem tauP_coboundary_eq_tauP {d m : ℕ} (hd : Even d) (hd0 : 0 < d)
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {ψ : Cochain d (d - 1)} (hψ : IsControlled ψ) :
    tauP P (coboundary ψ) = tauP P ψ := by
  have hsum_face (i : Fin (d - 1 + 2)) :
      Summable (fun x : Fin (d - 1 + 2) → (Fin d → ℤ) ↦ faceCochain ψ i x * piKernel P x) :=
    summable_mul_piKernel hP (isControlled_faceCochain hψ i)
  have hcob : tauP P (coboundary ψ) = ∑ i : Fin (d - 1 + 2), tauP P (faceCochain ψ i) := by
    simp only [tauP_def, coboundary_apply, Finset.sum_mul, faceCochain]
    exact Summable.tsum_finsetSum fun i _ ↦ hsum_face i
  have hface (i : Fin (d - 1 + 2)) :
      tauP P (faceCochain ψ i) = ((-1 : ℂ) ^ (i : ℕ)) * tauP P ψ := by
    let e := Fin.insertNthEquiv (fun _ : Fin (d - 1 + 2) ↦ (Fin d → ℤ)) i
    have hsum_e := e.summable_iff.mpr (hsum_face i)
    have hsum_comm : Summable (fun c : (Fin (d - 1 + 1) → (Fin d → ℤ)) × (Fin d → ℤ) ↦
        faceCochain ψ i (e ((Equiv.prodComm _ _) c)) *
          piKernel P (e ((Equiv.prodComm _ _) c))) :=
      (Equiv.prodComm (Fin (d - 1 + 1) → (Fin d → ℤ)) (Fin d → ℤ)).summable_iff.mpr hsum_e
    have hsw : (∑' x : Fin (d - 1 + 2) → (Fin d → ℤ), faceCochain ψ i x * piKernel P x) =
        ∑' z : Fin (d - 1 + 1) → (Fin d → ℤ), ∑' y : Fin d → ℤ,
          ((-1 : ℂ) ^ (i : ℕ)) * ψ z * piKernel P (i.insertNth y z) := by
      rw [← e.tsum_eq (fun x ↦ faceCochain ψ i x * piKernel P x),
        ← (Equiv.prodComm (Fin (d - 1 + 1) → (Fin d → ℤ)) (Fin d → ℤ)).tsum_eq
          (fun p ↦ faceCochain ψ i (e p) * piKernel P (e p)),
        hsum_comm.tsum_prod' (fun z ↦ hsum_comm.prod_factor z)]
      refine tsum_congr fun z ↦ tsum_congr fun y ↦ ?_
      simp [e, faceCochain, Function.comp_def]
    rw [tauP_def, hsw]
    simp_rw [mul_assoc, tsum_mul_left,
      tsum_piKernel_insertNth ((isShortRangeProjector_iff P).mp hP).1 i]
    rw [← tauP_def]
  rw [hcob]
  simp_rw [hface, ← Finset.sum_mul]
  obtain ⟨n, rfl⟩ := hd
  have hlen : n + n - 1 + 2 = 2 * n + 1 := by omega
  have hsum1 : ∑ i : Fin (n + n - 1 + 2), ((-1 : ℂ) ^ (i : ℕ)) = 1 := by
    have hcon := Fin.sum_congr' (fun i : Fin (2 * n + 1) ↦ ((-1 : ℂ) ^ (i : ℕ))) hlen
    simpa only [Fin.val_cast] using hcon.trans (sum_neg_one_pow_odd_length n)
  rw [hsum1, one_mul]

/-- For even `d > 0`, `τ_P(ψ) = 0` for every alternating `(d - 1)`-cochain `ψ`. -/
theorem tauP_eq_zero_of_isAlternating {d m : ℕ} (hd : Even d) (hd0 : 0 < d)
    (P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m)
    {ψ : Cochain d (d - 1)} (hψ_alt : IsAlternating ψ) :
    tauP P ψ = 0 := by
  let σ : Equiv.Perm (Fin (d - 1 + 1)) := finRotate (d - 1 + 1)
  have hsign : Equiv.Perm.sign σ = -1 := by
    rw [sign_finRotate]
    have hodd : Odd (d - 1) := by obtain ⟨n, rfl⟩ := hd; exact ⟨n - 1, by omega⟩
    simpa [Nat.add_sub_cancel] using hodd.neg_one_pow
  let e : (Fin (d - 1 + 1) → (Fin d → ℤ)) ≃ (Fin (d - 1 + 1) → (Fin d → ℤ)) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin d → ℤ) σ.symm
  have he_apply (x : Fin (d - 1 + 1) → (Fin d → ℤ)) : e x = x ∘ σ := by
    ext i a; simp [e, σ]
  have hneg : tauP P ψ = -tauP P ψ := by
    nth_rw 1 [tauP_def]
    rw [← e.tsum_eq (fun x ↦ ψ x * piKernel P x)]
    have hterm (x : Fin (d - 1 + 1) → (Fin d → ℤ)) :
        ψ (e x) * piKernel P (e x) = -(ψ x * piKernel P x) := by
      rw [he_apply, (isAlternating_iff ψ).mp hψ_alt x σ, hsign]
      have hpi : piKernel P (x ∘ σ) = piKernel P x := by
        rw [show x ∘ σ = fun i ↦ x (i + 1) from by ext i a; simp [σ], piKernel_shift_one]
      rw [hpi]; norm_num
    simp_rw [hterm]
    rw [tsum_neg, ← tauP_def]
  rw [eq_neg_iff_add_eq_zero] at hneg
  have h2 : (2 : ℂ) * tauP P ψ = 0 := by rw [two_mul]; exact hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Vanishing pairing lemma (`lem:pairing`): for even `d > 0` and an alternating controlled
`(d - 1)`-cochain `ψ`, `τ_P(δψ) = 0` and `τ_P(ψ) = 0`. -/
theorem tauP_coboundary_and_self_eq_zero {d m : ℕ} (hd : Even d) (hd0 : 0 < d)
    {P : LatticeHilbert d m →L[ℂ] LatticeHilbert d m} (hP : IsShortRangeProjector P)
    {ψ : Cochain d (d - 1)} (hψ_alt : IsAlternating ψ) (hψ_ctrl : IsControlled ψ) :
    tauP P (coboundary ψ) = 0 ∧ tauP P ψ = 0 :=
  have h0 : tauP P ψ = 0 := tauP_eq_zero_of_isAlternating hd hd0 P hψ_alt
  ⟨(tauP_coboundary_eq_tauP hd hd0 hP hψ_ctrl).trans h0, h0⟩

end Papers.arxiv_2610_16208

end
