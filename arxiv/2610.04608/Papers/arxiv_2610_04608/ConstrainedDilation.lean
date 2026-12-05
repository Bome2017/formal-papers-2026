module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samya Kumar Ray, "Unique operator space
   structures on a family of two dimensional Banach spaces", arXiv:2610.04608,
   https://arxiv.org/abs/2610.04608. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.InnerProductSpace.StarOrder

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Constrained Unitary Dilations (Choi–Li)

This module proves the Choi–Li constrained unitary dilation theorem under standard Lean axioms
for any complete complex Hilbert space `H`: every contraction `T : H →L[ℂ] H` satisfying
`Re T ≥ c I` for `c ∈ [-1, 1]` admits a unitary dilation `U` on `WithLp 2 (H × H)` with
`Re U ≥ c I` and `(WithLp.inlL 2 ℂ H H).adjoint ∘L U ∘L (WithLp.inlL 2 ℂ H H) = T`.

The proof handles the boundary cases `c = 1` (forcing `T = 1`, taking `U = 1`) and `c = -1`
(the Halmos unitary dilation, with `T ∘L D_T = D_{T*} ∘L T` proved via `2 × 2` block
commutation and functional calculus), and treats the interior case `-1 < c < 1` via a Cayley
transform of `T`, quadratic-form coercivity estimates, and two applications of Douglas's
factorization theorem without inverting positive semidefinite defect operators.

## Main declarations

- `Papers.arxiv_2610_04608.exists_unitary_dilation_re_ge`: the Choi–Li constrained unitary
  dilation theorem (`[CL, Theorem 2.1, p. 437]`).

## Source correspondence

Cites `circular_arcs_revised__2_.tex` (`arXiv:2610.04608`,
Section 3.1 `sec:arc`, proof of `thm:arc`), invoking M.-D. Choi and C.-K. Li, *Constrained
unitary dilations and numerical ranges*, J. Operator Theory **46** (2001), no. 2, 435–447,
Theorem 2.1 (p. 437).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_04608

open scoped ComplexOrder InnerProductSpace
open ContinuousLinearMap

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma re_ofReal_mul_c (r : ℝ) (z : ℂ) : RCLike.re ((r : ℂ) * z) = r * RCLike.re z :=
  Complex.re_ofReal_mul r z

private lemma conj_ofReal_c (r : ℝ) : starRingEnd ℂ (r : ℂ) = (r : ℂ) :=
  Complex.conj_ofReal r

private lemma real_smul_eq_complex_smul (r : ℝ) (A : E →L[ℂ] E) : r • A = (r : ℂ) • A := by
  ext x; simp

private lemma algebraMap_real_eq_smul_one (r : ℝ) :
    algebraMap ℝ (E →L[ℂ] E) r = (r : ℂ) • (1 : E →L[ℂ] E) := by
  rw [Algebra.algebraMap_eq_smul_one, real_smul_eq_complex_smul]

private lemma one_comp (A : E →L[ℂ] E) : (1 : E →L[ℂ] E) ∘L A = A := by
  rw [← mul_def, one_mul]

private lemma comp_one (A : E →L[ℂ] E) : A ∘L (1 : E →L[ℂ] E) = A := by
  rw [← mul_def, mul_one]

private lemma smul_ofReal_nonneg {A : E →L[ℂ] E} {t : ℝ} (ht : 0 ≤ t) (hA : 0 ≤ A) :
    0 ≤ (t : ℂ) • A :=
  nonneg_iff_isPositive.mpr ((nonneg_iff_isPositive.mp hA).smul_of_nonneg
    (by simpa only [Algebra.algebraMap_self, RingHom.id_apply] using Complex.zero_le_real.mpr ht))

variable [CompleteSpace E]

private lemma adjoint_smul (c : ℂ) (A : E →L[ℂ] E) : (c • A).adjoint = star c • A.adjoint := by
  rw [← star_eq_adjoint, star_smul, star_eq_adjoint]

private lemma isSelfAdjoint_sqrt (A : E →L[ℂ] E) : IsSelfAdjoint (CFC.sqrt A) :=
  (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A)).isSelfAdjoint

private lemma adjoint_sqrt (A : E →L[ℂ] E) : (CFC.sqrt A).adjoint = CFC.sqrt A :=
  (isSelfAdjoint_sqrt A).adjoint_eq

private lemma sq_nonneg_of_isSelfAdjoint {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) : 0 ≤ A ^ 2 := by
  have h : 0 ≤ A.adjoint ∘L A := nonneg_iff_isPositive.mpr (isPositive_adjoint_comp_self A)
  rwa [hA.adjoint_eq, ← mul_def, ← sq] at h

private lemma conj_nonneg_of_nonneg {A : E →L[ℂ] E} (hA : 0 ≤ A) (P : E →L[ℂ] E) :
    0 ≤ P.adjoint ∘L A ∘L P := by
  simpa only [comp_zero, zero_comp] using conj_le_conj_of_le hA P

private lemma isSelfAdjoint_rePart (A : E →L[ℂ] E) :
    IsSelfAdjoint ((1 / 2 : ℝ) • (A + A.adjoint)) := by
  rw [real_smul_eq_complex_smul, IsSelfAdjoint, star_smul, star_add, ← star_eq_adjoint,
    star_star, Complex.star_def, Complex.conj_ofReal, add_comm]

private lemma re_inner_rePart (A : E →L[ℂ] E) (x : E) :
    RCLike.re ⟪x, ((1 / 2 : ℝ) • (A + A.adjoint)) x⟫_ℂ = RCLike.re ⟪x, A x⟫_ℂ := by
  rw [real_smul_eq_complex_smul, smul_apply, add_apply, inner_smul_right, inner_add_right,
    re_ofReal_mul_c, map_add, adjoint_inner_right, inner_re_symm (x := A x) (y := x)]
  ring

private lemma nonneg_of_forall_re_inner {A : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (h : ∀ x : E, 0 ≤ RCLike.re ⟪x, A x⟫_ℂ) : 0 ≤ A := by
  refine nonneg_iff_isPositive.mpr (isPositive_def'.mpr ⟨hA, fun x ↦ ?_⟩)
  rw [reApplyInnerSelf, inner_re_symm]; exact h x

private lemma le_of_forall_re_inner_le {A B : E →L[ℂ] E} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (h : ∀ x : E, RCLike.re ⟪x, A x⟫_ℂ ≤ RCLike.re ⟪x, B x⟫_ℂ) :
    A ≤ B := by
  rw [← sub_nonneg]
  refine nonneg_of_forall_re_inner (hB.sub hA) fun x ↦ ?_
  rw [sub_apply, inner_sub_right, map_sub, sub_nonneg]; exact h x

private lemma re_inner_le_of_le_rePart {A : E →L[ℂ] E} {c : ℝ}
    (hRe : (c : ℂ) • (1 : E →L[ℂ] E) ≤ (1 / 2 : ℝ) • (A + A.adjoint)) (x : E) :
    c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ := by
  have hx := re_inner_right_le_of_le hRe x
  change RCLike.re ⟪x, ((c : ℂ) • (1 : E →L[ℂ] E)) x⟫_ℂ ≤
      RCLike.re ⟪x, ((1 / 2 : ℝ) • (A + A.adjoint)) x⟫_ℂ at hx
  rw [smul_apply, one_apply_eq_self, inner_smul_right, re_ofReal_mul_c,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), re_inner_rePart] at hx
  exact hx

private lemma rePart_ge_of_forall_re_inner_ge {A : E →L[ℂ] E} {c : ℝ}
    (h : ∀ x : E, c * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, A x⟫_ℂ) :
    (c : ℂ) • (1 : E →L[ℂ] E) ≤ (1 / 2 : ℝ) • (A + A.adjoint) := by
  refine le_of_forall_re_inner_le ?_ (isSelfAdjoint_rePart A) fun x ↦ ?_
  · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
  · rw [smul_apply, one_apply_eq_self, inner_smul_right, re_ofReal_mul_c,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), re_inner_rePart]
    exact h x

private lemma sq_le_sq_smul_one_of_bounds {S : E →L[ℂ] E} (hS : IsSelfAdjoint S) {r : ℝ}
    (h1 : 0 ≤ (r : ℂ) • (1 : E →L[ℂ] E) - S)
    (h2 : 0 ≤ (r : ℂ) • (1 : E →L[ℂ] E) + S) :
    S ^ 2 ≤ ((r ^ 2 : ℝ) : ℂ) • (1 : E →L[ℂ] E) := by
  have hle : S ≤ algebraMap ℝ (E →L[ℂ] E) r := by
    rw [algebraMap_real_eq_smul_one]; exact sub_nonneg.mp h1
  have hge : algebraMap ℝ (E →L[ℂ] E) (-r) ≤ S := by
    rw [algebraMap_real_eq_smul_one, Complex.ofReal_neg, neg_smul, neg_le_iff_add_nonneg, add_comm]
    exact h2
  have hspec_le := (le_algebraMap_iff_spectrum_le (a := S) (ha := hS)).mp hle
  have hspec_ge := (algebraMap_le_iff_le_spectrum (a := S) (ha := hS)).mp hge
  have hcfc : cfc (fun t : ℝ ↦ t ^ 2) S ≤ algebraMap ℝ (E →L[ℂ] E) (r ^ 2) := by
    refine cfc_le_algebraMap (fun t : ℝ ↦ t ^ 2) (r ^ 2) S (fun t ht ↦ ?_) (by fun_prop) hS
    have ht1 := hspec_le t ht; have ht2 := hspec_ge t ht; nlinarith
  rwa [cfc_pow_id (R := ℝ) S 2, algebraMap_real_eq_smul_one] at hcfc

private lemma mul_nonneg_of_commute {A B : E →L[ℂ] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcomm : Commute A B) : 0 ≤ A ∘L B := by
  have hsqB : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB
  have hcomm_sq : Commute A (CFC.sqrt B) :=
    (Commute.cfcₙ_nnreal hcomm.symm NNReal.sqrt).symm
  have hrewrite : A ∘L B = (CFC.sqrt B).adjoint ∘L A ∘L CFC.sqrt B := by
    calc A ∘L B = A * B := (mul_def A B).symm
      _ = A * (CFC.sqrt B * CFC.sqrt B) := by rw [hsqB]
      _ = (CFC.sqrt B * A) * CFC.sqrt B := by rw [← mul_assoc, hcomm_sq.eq]
      _ = (CFC.sqrt B).adjoint ∘L A ∘L CFC.sqrt B := by
          rw [adjoint_sqrt B, mul_assoc, mul_def, mul_def]
  rw [hrewrite]
  exact conj_nonneg_of_nonneg hA (CFC.sqrt B)

private lemma sqrt_mul_eq_of_commute {A B : E →L[ℂ] E} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcomm : Commute A B) : CFC.sqrt (A ∘L B) = CFC.sqrt A ∘L CFC.sqrt B := by
  have hcomm1 : Commute (CFC.sqrt A) B := Commute.cfcₙ_nnreal hcomm NNReal.sqrt
  have hcomm2 : Commute (CFC.sqrt A) (CFC.sqrt B) :=
    (Commute.cfcₙ_nnreal hcomm1.symm NNReal.sqrt).symm
  have hnonneg : 0 ≤ CFC.sqrt A ∘L CFC.sqrt B :=
    mul_nonneg_of_commute (CFC.sqrt_nonneg A) (CFC.sqrt_nonneg B) hcomm2
  refine CFC.sqrt_unique ?_ hnonneg
  change (CFC.sqrt A * CFC.sqrt B) * (CFC.sqrt A * CFC.sqrt B) = A * B
  calc (CFC.sqrt A * CFC.sqrt B) * (CFC.sqrt A * CFC.sqrt B)
      = CFC.sqrt A * (CFC.sqrt B * CFC.sqrt A) * CFC.sqrt B := by simp only [mul_assoc]
    _ = (CFC.sqrt A * CFC.sqrt A) * (CFC.sqrt B * CFC.sqrt B) := by
        rw [hcomm2.symm.eq]; simp only [mul_assoc]
    _ = A * B := by rw [CFC.sqrt_mul_sqrt_self A hA, CFC.sqrt_mul_sqrt_self B hB]

private lemma isUnit_one_sub_I_smul_of_isSelfAdjoint {M : E →L[ℂ] E} (hM : IsSelfAdjoint M) :
    IsUnit (1 - Complex.I • M) := by
  refine isUnit_of_coercive (1 - Complex.I • M) one_pos fun z ↦ ?_
  have hMre : (⟪M z, z⟫_ℂ).im = 0 := by
    have hconj : star ⟪M z, z⟫_ℂ = ⟪M z, z⟫_ℂ := by
      calc star ⟪M z, z⟫_ℂ = ⟪z, M z⟫_ℂ := inner_conj_symm _ _
        _ = ⟪z, M.adjoint z⟫_ℂ := by rw [hM.adjoint_eq]
        _ = ⟪M z, z⟫_ℂ := adjoint_inner_right _ _ _
    exact Complex.conj_eq_iff_im.mp hconj
  rw [one_mul, sub_apply, one_apply_eq_self, smul_apply, inner_sub_left, inner_smul_left,
    map_sub, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  change ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 - (starRingEnd ℂ Complex.I * ⟪M z, z⟫_ℂ).re
  simp only [Complex.conj_I, neg_mul, Complex.neg_re, Complex.I_mul_re, hMre, neg_zero,
    sub_zero, le_refl]

private lemma blockOp_nonneg_diag {A B : E →L[ℂ] E} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ blockOp A (0 : E →L[ℂ] E) (0 : E →L[ℂ] E) B := by
  have h0 : (0 : E →L[ℂ] E).adjoint = 0 := map_zero _
  rw [show blockOp A (0 : E →L[ℂ] E) (0 : E →L[ℂ] E) B =
      blockOp A ((0 : E →L[ℂ] E).adjoint) (0 : E →L[ℂ] E) B by rw [h0]]
  refine (blockOp_nonneg_iff_norm_inner_sq_le hA hB 0).mpr fun x y ↦ ?_
  simp only [zero_apply, inner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  exact mul_nonneg ((nonneg_iff_isPositive.mp hA).re_inner_nonneg_left x)
    ((nonneg_iff_isPositive.mp hB).re_inner_nonneg_left y)

private lemma cayley_unitary_of_isSelfAdjoint {S : E →L[ℂ] E} (hS : IsSelfAdjoint S)
    {c r : ℝ} (hc1 : 0 < 1 + c) (hr_sq : r ^ 2 = (1 - c) / (1 + c))
    (hS_sq : S ^ 2 ≤ ((r ^ 2 : ℝ) : ℂ) • (1 : E →L[ℂ] E)) :
    let W₀ : E →L[ℂ] E := ↑(isUnit_one_sub_I_smul_of_isSelfAdjoint hS).unit⁻¹
    let U : E →L[ℂ] E := -1 + (2 : ℂ) • W₀
    U ∈ unitary (E →L[ℂ] E) ∧
      (c : ℂ) • (1 : E →L[ℂ] E) ≤ (1 / 2 : ℝ) • (U + U.adjoint) ∧
      (1 - Complex.I • S) ∘L W₀ = 1 ∧ W₀ ∘L (1 - Complex.I • S) = 1 := by
  set N : E →L[ℂ] E := 1 - Complex.I • S
  let u := (isUnit_one_sub_I_smul_of_isSelfAdjoint hS).unit
  set W₀ : E →L[ℂ] E := ↑u⁻¹
  set U : E →L[ℂ] E := -1 + (2 : ℂ) • W₀
  have hNW : N * W₀ = 1 := u.mul_inv
  have hWN : W₀ * N = 1 := u.inv_mul
  have hNsWs : star N * star W₀ = 1 := by simpa only [star_mul, star_one] using congrArg star hWN
  have hWsNs : star W₀ * star N = 1 := by simpa only [star_mul, star_one] using congrArg star hNW
  have hstarN : star N = 1 + Complex.I • S := by
    rw [show N = 1 - Complex.I • S from rfl, star_sub, star_one, star_smul, Complex.star_def,
      Complex.conj_I, neg_smul, sub_neg_eq_add, hS.star_eq]
  have hN_add : N + star N = (2 : ℂ) • 1 := by
    rw [show N = 1 - Complex.I • S from rfl, hstarN]
    calc (1 - Complex.I • S) + (1 + Complex.I • S) = 1 + 1 := by abel
      _ = (2 : ℂ) • 1 := by module
  have hNsN : star N * N = 1 + S ^ 2 := by
    rw [hstarN, show N = 1 - Complex.I • S from rfl]
    calc (1 + Complex.I • S) * (1 - Complex.I • S)
        = (1 + Complex.I • S) - Complex.I • (S + Complex.I • S ^ 2) := by
          rw [mul_sub, mul_one, mul_smul_comm, add_mul, one_mul, smul_mul_assoc, sq]
      _ = 1 + Complex.I • S - (Complex.I • S + (-1 : ℂ) • S ^ 2) := by
          rw [smul_add, smul_smul, Complex.I_mul_I]
      _ = 1 + S ^ 2 := by module
  have hU_sub : U = (2 : ℂ) • W₀ - 1 := by
    dsimp only [U]; rw [sub_eq_add_neg, add_comm]
  have hsN : (2 : ℂ) • 1 - N = star N := (eq_sub_of_add_eq' hN_add).symm
  have hU_left : U = W₀ * star N := by
    rw [hU_sub, ← hsN, mul_sub, mul_smul_comm, mul_one, hWN]
  have hU_right : U = star N * W₀ := by
    rw [hU_sub, ← hsN, sub_mul, smul_mul_assoc, one_mul, hNW]
  have hU_unit : U ∈ unitary (E →L[ℂ] E) := by
    rw [Unitary.mem_iff]
    refine ⟨?_, ?_⟩
    · calc star U * U = star (W₀ * star N) * (star N * W₀) := by
              nth_rw 1 [hU_left]; rw [hU_right]
        _ = N * (star W₀ * star N) * W₀ := by simp only [star_mul, star_star, mul_assoc]
        _ = 1 := by rw [hWsNs, mul_one, hNW]
    · calc U * star U = (W₀ * star N) * star (star N * W₀) := by
              nth_rw 1 [hU_left]; rw [hU_right]
        _ = W₀ * (star N * star W₀) * N := by simp only [star_mul, star_star, mul_assoc]
        _ = 1 := by rw [hNsWs, mul_one, hWN]
  have hconj_lin (A B : E →L[ℂ] E) :
      star W₀ * ((2 : ℂ) • A - B) * W₀ = (2 : ℂ) • (star W₀ * (A * W₀)) - star W₀ * (B * W₀) := by
    rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc]
  have hU_W : U = star W₀ * ((2 : ℂ) • star N - star N * N) * W₀ := by
    rw [hconj_lin, ← mul_assoc (star W₀) (star N) W₀, hWsNs, one_mul, mul_assoc (star N) N W₀,
      hNW, mul_one, hWsNs, hU_sub]
  have hsU_W : star U = star W₀ * ((2 : ℂ) • N - star N * N) * W₀ := by
    have hs1 : star U = (2 : ℂ) • star W₀ - 1 := by
      simp only [U, star_add, star_neg, star_one, star_smul, Complex.star_def, Complex.conj_ofNat]
      rw [sub_eq_add_neg, add_comm]
    rw [hconj_lin, hNW, mul_one, mul_assoc (star N) N W₀, hNW, mul_one, hWsNs, hs1]
  have h1_W : (1 : E →L[ℂ] E) = star W₀ * (1 + S ^ 2) * W₀ := by
    calc (1 : E →L[ℂ] E) = (star W₀ * star N) * (N * W₀) := by rw [hWsNs, hNW, mul_one]
      _ = star W₀ * (1 + S ^ 2) * W₀ := by simp only [mul_assoc, ← hNsN]
  have hUU : (1 / 2 : ℝ) • (U + U.adjoint) = star W₀ * (1 - S ^ 2) * W₀ := by
    rw [← star_eq_adjoint, hsU_W, hU_W, real_smul_eq_complex_smul, ← add_mul, ← mul_add]
    have hmid : ((2 : ℂ) • star N - star N * N) + ((2 : ℂ) • N - star N * N) =
        (2 : ℂ) • (1 - S ^ 2) := by
      rw [hNsN]
      calc ((2 : ℂ) • star N - (1 + S ^ 2)) + ((2 : ℂ) • N - (1 + S ^ 2))
          = (2 : ℂ) • (N + star N) - (2 : ℂ) • (1 + S ^ 2) := by module
        _ = (2 : ℂ) • ((2 : ℂ) • 1) - (2 : ℂ) • (1 + S ^ 2) := by rw [hN_add]
        _ = (2 : ℂ) • (1 - S ^ 2) := by module
    rw [hmid, mul_smul_comm, smul_mul_assoc, smul_smul]; push_cast; norm_num
  have hre_eq : (1 / 2 : ℝ) • (U + U.adjoint) - (c : ℂ) • (1 : E →L[ℂ] E) =
      W₀.adjoint ∘L (((1 - c : ℝ) : ℂ) • 1 - ((1 + c : ℝ) : ℂ) • S ^ 2) ∘L W₀ := by
    rw [hUU]; nth_rw 2 [h1_W]
    rw [star_eq_adjoint, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub,
      show (1 - S ^ 2) - (c : ℂ) • (1 + S ^ 2) =
        ((1 - c : ℝ) : ℂ) • 1 - ((1 + c : ℝ) : ℂ) • S ^ 2 by push_cast; module,
      mul_def, mul_def, comp_assoc]
  have hinner_nn : 0 ≤ ((1 - c : ℝ) : ℂ) • (1 : E →L[ℂ] E) - ((1 + c : ℝ) : ℂ) • S ^ 2 := by
    have h1 := smul_ofReal_nonneg hc1.le (sub_nonneg.mpr hS_sq)
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, hr_sq, mul_div_cancel₀ _ hc1.ne'] at h1
    exact h1
  have hU_re : (c : ℂ) • (1 : E →L[ℂ] E) ≤ (1 / 2 : ℝ) • (U + U.adjoint) := by
    rw [← sub_nonneg, hre_eq]; exact conj_nonneg_of_nonneg hinner_nn W₀
  exact ⟨hU_unit, hU_re, hNW, hWN⟩

end Helpers

section BoundaryCases

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma dilation_c_one (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    (hRe : (1 : ℂ) • (1 : H →L[ℂ] H) ≤ (1 / 2 : ℝ) • (T + T.adjoint)) :
    ∃ U : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H),
      U ∈ unitary (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∧
      (1 : ℂ) • (1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ≤
        (1 / 2 : ℝ) • (U + U.adjoint) ∧
      (WithLp.inlL 2 ℂ H H).adjoint ∘L U ∘L (WithLp.inlL 2 ℂ H H) = T := by
  have hT_eq : T = 1 := by
    ext x
    have hre := re_inner_le_of_le_rePart hRe x
    have hnorm : ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : ‖T x‖ ≤ ‖x‖ := (T.le_opNorm x).trans (by nlinarith [norm_nonneg x])
      nlinarith [norm_nonneg (T x), norm_nonneg x]
    have hdiff : ‖T x - x‖ ^ 2 ≤ 0 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
        inner_sub_right, map_sub, map_sub, map_sub,
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_re_symm (x := T x) (y := x)]
      linarith
    have hzero : ‖T x - x‖ = 0 := by nlinarith [norm_nonneg (T x - x)]
    rw [one_apply_eq_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  refine ⟨1, one_mem _, ?_, ?_⟩
  · have hhalf : (1 / 2 : ℝ) • ((1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) +
        (1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)).adjoint) = 1 := by
      rw [adjoint_one, real_smul_eq_complex_smul]
      ext z; simp only [smul_apply, add_apply, one_apply_eq_self]; module
    rw [hhalf, one_smul]
  · rw [WithLp.adjoint_inlL, hT_eq]; ext x; simp

private lemma halmos_intertwine (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) :
    T ∘L CFC.sqrt (1 - T.adjoint ∘L T) = CFC.sqrt (1 - T ∘L T.adjoint) ∘L T := by
  have hTT1 : 0 ≤ 1 - T.adjoint ∘L T :=
    sub_nonneg.mpr (((contraction_blockOp_tfae T).out 1 2).mp hT)
  have hTT2 : 0 ≤ 1 - T ∘L T.adjoint :=
    sub_nonneg.mpr (((contraction_blockOp_tfae T).out 1 3).mp hT)
  let M : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    blockOp (1 - T.adjoint ∘L T) 0 0 (1 - T ∘L T.adjoint)
  let Q : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) :=
    blockOp (CFC.sqrt (1 - T.adjoint ∘L T)) 0 0 (CFC.sqrt (1 - T ∘L T.adjoint))
  let S : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp 0 0 T 0
  have hQ_nonneg : 0 ≤ Q := blockOp_nonneg_diag (CFC.sqrt_nonneg _) (CFC.sqrt_nonneg _)
  have hQ_sq : Q * Q = M := by
    rw [blockOp_mul_blockOp]
    simp only [comp_zero, zero_comp, add_zero, zero_add]
    rw [show CFC.sqrt (1 - T.adjoint ∘L T) ∘L CFC.sqrt (1 - T.adjoint ∘L T) =
        1 - T.adjoint ∘L T from CFC.sqrt_mul_sqrt_self _ hTT1,
      show CFC.sqrt (1 - T ∘L T.adjoint) ∘L CFC.sqrt (1 - T ∘L T.adjoint) =
        1 - T ∘L T.adjoint from CFC.sqrt_mul_sqrt_self _ hTT2]
  have hsqrtM : CFC.sqrt M = Q := CFC.sqrt_unique hQ_sq hQ_nonneg
  have hSM : Commute M S := by
    rw [Commute, SemiconjBy, blockOp_mul_blockOp, blockOp_mul_blockOp]
    simp only [comp_zero, zero_comp, add_zero, zero_add, blockOp_eq_iff, true_and, and_true]
    rw [comp_sub, sub_comp, one_comp, comp_one, comp_assoc]
  have hQS : Commute Q S := hsqrtM ▸ Commute.cfcₙ_nnreal hSM NNReal.sqrt
  have heq := hQS.eq
  simp only [Q, S, blockOp_mul_blockOp, comp_zero, zero_comp, add_zero, zero_add,
    blockOp_eq_iff] at heq
  exact heq.2.2.1.symm

private lemma dilation_c_neg_one (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) :
    ∃ U : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H),
      U ∈ unitary (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∧
      ((-1 : ℝ) : ℂ) • (1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ≤
        (1 / 2 : ℝ) • (U + U.adjoint) ∧
      (WithLp.inlL 2 ℂ H H).adjoint ∘L U ∘L (WithLp.inlL 2 ℂ H H) = T := by
  have hTT1 : 0 ≤ 1 - T.adjoint ∘L T :=
    sub_nonneg.mpr (((contraction_blockOp_tfae T).out 1 2).mp hT)
  have hTT2 : 0 ≤ 1 - T ∘L T.adjoint :=
    sub_nonneg.mpr (((contraction_blockOp_tfae T).out 1 3).mp hT)
  let DT := CFC.sqrt (1 - T.adjoint ∘L T)
  let DTs := CFC.sqrt (1 - T ∘L T.adjoint)
  have hDT_sa : DT.adjoint = DT := adjoint_sqrt (1 - T.adjoint ∘L T)
  have hDTs_sa : DTs.adjoint = DTs := adjoint_sqrt (1 - T ∘L T.adjoint)
  have hDT_sq : DT ∘L DT = 1 - T.adjoint ∘L T := CFC.sqrt_mul_sqrt_self _ hTT1
  have hDTs_sq : DTs ∘L DTs = 1 - T ∘L T.adjoint := CFC.sqrt_mul_sqrt_self _ hTT2
  have hcomm_inter : T ∘L DT = DTs ∘L T := halmos_intertwine T hT
  have hcomm_adj : DT ∘L T.adjoint = T.adjoint ∘L DTs := by
    have h := congrArg adjoint hcomm_inter
    simpa only [adjoint_comp, hDT_sa, hDTs_sa] using h
  let U : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp T DTs DT (-T.adjoint)
  have hU_unit : U ∈ unitary (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) := by
    rw [Unitary.mem_iff]
    have h1 : T ∘L T.adjoint + DTs ∘L DTs = 1 := by rw [hDTs_sq, add_sub_cancel]
    have h2 : T.adjoint ∘L T + DT ∘L DT = 1 := by rw [hDT_sq, add_sub_cancel]
    have hUUa : U * U.adjoint = 1 := by
      simp only [U, adjoint_blockOp, hDTs_sa, hDT_sa, map_neg, adjoint_adjoint,
        blockOp_mul_blockOp, ← blockOp_one, blockOp_eq_iff, comp_neg, neg_comp, neg_neg]
      exact ⟨h1, by rw [hcomm_inter, add_neg_cancel], by rw [hcomm_adj, add_neg_cancel],
        by rw [add_comm, h2]⟩
    have hUaU : U.adjoint * U = 1 := by
      simp only [U, adjoint_blockOp, hDTs_sa, hDT_sa, map_neg, adjoint_adjoint,
        blockOp_mul_blockOp, ← blockOp_one, blockOp_eq_iff, comp_neg, neg_comp, neg_neg]
      exact ⟨h2, by rw [hcomm_adj, add_neg_cancel], by rw [hcomm_inter, add_neg_cancel],
        by rw [add_comm, h1]⟩
    exact ⟨by simpa only [star_eq_adjoint] using hUaU, by simpa only [star_eq_adjoint] using hUUa⟩
  have hU_norm : ∀ z : WithLp 2 (H × H), ‖U z‖ = ‖z‖ := by
    intro z
    have h := (Unitary.mem_iff.mp hU_unit).1
    have hsq : ‖U z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← adjoint_inner_right, ← star_eq_adjoint]
      change RCLike.re ⟪z, (star U * U) z⟫_ℂ = RCLike.re ⟪z, z⟫_ℂ
      rw [h, one_apply_eq_self]
    nlinarith [norm_nonneg (U z), norm_nonneg z]
  refine ⟨U, hU_unit, rePart_ge_of_forall_re_inner_ge fun z ↦ ?_, ?_⟩
  · have hbound : |RCLike.re ⟪z, U z⟫_ℂ| ≤ ‖z‖ ^ 2 := by
      calc |RCLike.re ⟪z, U z⟫_ℂ| ≤ ‖⟪z, U z⟫_ℂ‖ := RCLike.abs_re_le_norm _
        _ ≤ ‖z‖ * ‖U z‖ := norm_inner_le_norm z (U z)
        _ = ‖z‖ ^ 2 := by rw [hU_norm z, sq]
    linarith [(abs_le.mp hbound).1]
  · rw [WithLp.adjoint_inlL]; exact blockEntry11_blockOp T DTs DT (-T.adjoint)

end BoundaryCases

section StrictCase

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isUnit_one_add_of_re_ge (T : H →L[ℂ] H) {c : ℝ} (hc1 : -1 < c)
    (hRe : (c : ℂ) • (1 : H →L[ℂ] H) ≤ (1 / 2 : ℝ) • (T + T.adjoint)) :
    IsUnit (1 + T) := by
  have hc0 : 0 < 1 + c := by linarith
  refine isUnit_of_coercive (1 + T) hc0 fun z ↦ ?_
  have hre := re_inner_le_of_le_rePart hRe z
  rw [add_apply, one_apply_eq_self, inner_add_left, map_add,
    ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_re_symm (x := T z) (y := z)]
  linarith

private def cayleyS (T R₀ : H →L[ℂ] H) : H →L[ℂ] H :=
  Complex.I • ((1 - T) ∘L R₀)

private def cayleyX (T R₀ : H →L[ℂ] H) : H →L[ℂ] H :=
  (1 / 2 : ℂ) • (cayleyS T R₀ + (cayleyS T R₀).adjoint)

private def cayleyY (T R₀ : H →L[ℂ] H) : H →L[ℂ] H :=
  (-(Complex.I / 2)) • (cayleyS T R₀ - (cayleyS T R₀).adjoint)

private lemma cayley_identities (T R₀ : H →L[ℂ] H) (h2 : R₀ ∘L (1 + T) = 1) :
    IsSelfAdjoint (cayleyX T R₀) ∧ IsSelfAdjoint (cayleyY T R₀) ∧
      cayleyS T R₀ = cayleyX T R₀ + Complex.I • cayleyY T R₀ ∧
      (1 + T.adjoint) ∘L cayleyY T R₀ ∘L (1 + T) = 1 - T.adjoint ∘L T ∧
      (1 + T.adjoint) ∘L cayleyX T R₀ ∘L (1 + T) = Complex.I • (T.adjoint - T) ∧
      (1 + T.adjoint) ∘L (1 + cayleyY T R₀) ∘L (1 + T) = (2 : ℂ) • 1 + T + T.adjoint := by
  have hXsa : IsSelfAdjoint (cayleyX T R₀) := by
    rw [cayleyX, IsSelfAdjoint, star_smul, star_add, ← star_eq_adjoint, star_star,
      Complex.star_def, map_div₀, map_one, Complex.conj_ofNat, add_comm]
  have hYsa : IsSelfAdjoint (cayleyY T R₀) := by
    rw [cayleyY, IsSelfAdjoint, star_smul, star_sub, ← star_eq_adjoint, star_star,
      Complex.star_def, map_neg, map_div₀, Complex.conj_I, Complex.conj_ofNat]
    ext z; simp only [smul_apply, sub_apply]; module
  have hST_eq : cayleyS T R₀ = cayleyX T R₀ + Complex.I • cayleyY T R₀ := by
    have hI : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
      rw [mul_neg, div_eq_mul_inv, ← mul_assoc, Complex.I_mul_I]; ring
    ext z
    simp only [cayleyX, cayleyY, add_apply, smul_apply, sub_apply, smul_add, smul_sub,
      smul_smul, hI]
    module
  have h1ST : (1 + T.adjoint) ∘L cayleyS T R₀ ∘L (1 + T) =
      Complex.I • ((1 + T.adjoint) ∘L (1 - T)) := by
    ext z
    simp only [cayleyS, comp_apply, smul_apply, map_smul]
    rw [← comp_apply R₀ (1 + T) z, h2, one_apply_eq_self]
  have h1STadj : (1 + T.adjoint) ∘L (cayleyS T R₀).adjoint ∘L (1 + T) =
      (-Complex.I) • ((1 - T.adjoint) ∘L (1 + T)) := by
    have hadj := congrArg adjoint h1ST
    simpa only [adjoint_comp, adjoint_smul, Complex.star_def, Complex.conj_I, map_add,
      map_sub, adjoint_one, adjoint_adjoint, comp_assoc] using hadj
  have h1m : (1 + T.adjoint) ∘L (1 - T) = 1 + T.adjoint - T - T.adjoint ∘L T := by
    simp only [← mul_def]; noncomm_ring
  have h1p : (1 - T.adjoint) ∘L (1 + T) = 1 - T.adjoint + T - T.adjoint ∘L T := by
    simp only [← mul_def]; noncomm_ring
  have hY_id : (1 + T.adjoint) ∘L cayleyY T R₀ ∘L (1 + T) = 1 - T.adjoint ∘L T := by
    have hI1 : -(Complex.I / 2) * Complex.I = 1 / 2 := by
      rw [neg_mul, div_eq_mul_inv, mul_right_comm, Complex.I_mul_I]; ring
    have hI2 : -(Complex.I / 2) * (-Complex.I) = -(1 / 2 : ℂ) := by
      rw [neg_mul_neg, div_eq_mul_inv, mul_right_comm, Complex.I_mul_I]; ring
    have hcomp : (1 + T.adjoint) ∘L cayleyY T R₀ ∘L (1 + T) =
        (-(Complex.I / 2)) • ((1 + T.adjoint) ∘L cayleyS T R₀ ∘L (1 + T) -
          (1 + T.adjoint) ∘L (cayleyS T R₀).adjoint ∘L (1 + T)) := by
      dsimp only [cayleyY]; rw [smul_comp, comp_smul]; congr 1
      simp only [← mul_def]; noncomm_ring
    rw [hcomp, h1ST, h1STadj, h1m, h1p]
    ext z; simp only [add_apply, sub_apply, smul_apply, smul_add, smul_sub, smul_smul, hI1, hI2]
    module
  have hX_id : (1 + T.adjoint) ∘L cayleyX T R₀ ∘L (1 + T) = Complex.I • (T.adjoint - T) := by
    have hcomp : (1 + T.adjoint) ∘L cayleyX T R₀ ∘L (1 + T) =
        (1 / 2 : ℂ) • ((1 + T.adjoint) ∘L cayleyS T R₀ ∘L (1 + T) +
          (1 + T.adjoint) ∘L (cayleyS T R₀).adjoint ∘L (1 + T)) := by
      dsimp only [cayleyX]; rw [smul_comp, comp_smul]; congr 1
      simp only [← mul_def]; noncomm_ring
    rw [hcomp, h1ST, h1STadj, h1m, h1p]
    ext z; simp only [add_apply, sub_apply, smul_apply, smul_add, smul_sub, smul_smul]; module
  have h1Y_id : (1 + T.adjoint) ∘L (1 + cayleyY T R₀) ∘L (1 + T) = (2 : ℂ) • 1 + T + T.adjoint := by
    have hcomp : (1 + T.adjoint) ∘L (1 + cayleyY T R₀) ∘L (1 + T) =
        (1 + T.adjoint) ∘L (1 + T) + (1 + T.adjoint) ∘L cayleyY T R₀ ∘L (1 + T) := by
      simp only [← mul_def]; noncomm_ring
    rw [hcomp, hY_id]
    ext z; simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self, comp_apply, map_add]
    module
  exact ⟨hXsa, hYsa, hST_eq, hY_id, hX_id, h1Y_id⟩

private lemma im_inner_le_r_mul_norm_sq_add_re (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    {c : ℝ} (hc1 : -1 < c) (hc2 : c < 1)
    (hRe : (c : ℂ) • (1 : H →L[ℂ] H) ≤ (1 / 2 : ℝ) • (T + T.adjoint)) (u : H) :
    |(⟪u, T u⟫_ℂ).im| ≤ Real.sqrt ((1 - c) / (1 + c)) * (‖u‖ ^ 2 + (⟪u, T u⟫_ℂ).re) := by
  have hc1_pos : 0 < 1 + c := by linarith
  have hc2_pos : 0 < 1 - c := by linarith
  set a : ℝ := (⟪u, T u⟫_ℂ).re
  set b : ℝ := (⟪u, T u⟫_ℂ).im
  set n : ℝ := ‖u‖ ^ 2
  have ha_ge : c * n ≤ a := re_inner_le_of_le_rePart hRe u
  have hna : 0 ≤ n + a := by
    have h1 : (-1) * n ≤ c * n := mul_le_mul_of_nonneg_right hc1.le (sq_nonneg _)
    linarith
  have hab_sq : a ^ 2 + b ^ 2 ≤ n ^ 2 := by
    have h1 : a ^ 2 + b ^ 2 = ‖⟪u, T u⟫_ℂ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h2 : ‖⟪u, T u⟫_ℂ‖ ≤ n := by
      calc ‖⟪u, T u⟫_ℂ‖ ≤ ‖u‖ * ‖T u‖ := norm_inner_le_norm u (T u)
        _ ≤ ‖u‖ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg u)
        _ ≤ ‖u‖ * (1 * ‖u‖) := by gcongr
        _ = n := by rw [one_mul, ← sq]
    rw [h1]; exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hpoly : ((1 + c) * |b|) ^ 2 ≤ (Real.sqrt (1 - c ^ 2) * (n + a)) ^ 2 := by
    have hsq_s : Real.sqrt (1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
    have hid : (1 - c ^ 2) * (n + a) ^ 2 - (1 + c) ^ 2 * (n ^ 2 - a ^ 2) =
        2 * (1 + c) * (n + a) * (a - c * n) := by ring
    have hnonneg : 0 ≤ 2 * (1 + c) * (n + a) * (a - c * n) := by
      have : 0 ≤ a - c * n := sub_nonneg.mpr ha_ge; positivity
    rw [mul_pow, mul_pow, hsq_s, sq_abs]; nlinarith [sq_nonneg (1 + c)]
  have hlin : (1 + c) * |b| ≤ Real.sqrt (1 - c ^ 2) * (n + a) := by
    have hrhs_nn : 0 ≤ Real.sqrt (1 - c ^ 2) * (n + a) := by positivity
    exact (sq_le_sq₀ (by positivity) hrhs_nn).mp hpoly
  have hrs : Real.sqrt (1 - c ^ 2) / (1 + c) = Real.sqrt ((1 - c) / (1 + c)) := by
    rw [show 1 - c ^ 2 = (1 - c) * (1 + c) by ring, Real.sqrt_mul hc2_pos.le,
      Real.sqrt_div hc2_pos.le, div_eq_div_iff hc1_pos.ne' (Real.sqrt_pos.mpr hc1_pos).ne']
    calc Real.sqrt (1 - c) * Real.sqrt (1 + c) * Real.sqrt (1 + c)
        = Real.sqrt (1 - c) * (Real.sqrt (1 + c) * Real.sqrt (1 + c)) := by ring
      _ = Real.sqrt (1 - c) * (1 + c) := by rw [Real.mul_self_sqrt hc1_pos.le]
  calc |b| = ((1 + c) * |b|) / (1 + c) := by field_simp
    _ ≤ (Real.sqrt (1 - c ^ 2) * (n + a)) / (1 + c) :=
        div_le_div_of_nonneg_right hlin hc1_pos.le
    _ = Real.sqrt ((1 - c) / (1 + c)) * (n + a) := by rw [← hrs]; ring

private def qform (T : H →L[ℂ] H) (c : ℝ) (u v : H) : ℝ :=
  ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) u + (Complex.I * (Real.sqrt (1 - c ^ 2) : ℂ)) • v‖ ^ 2 +
    RCLike.re ⟪((Real.sqrt (1 + c) : ℝ) : ℂ) • u - (Complex.I * (Real.sqrt (1 - c) : ℝ)) • v,
      (T - (c : ℂ) • (1 : H →L[ℂ] H))
        (((Real.sqrt (1 + c) : ℝ) : ℂ) • u - (Complex.I * (Real.sqrt (1 - c) : ℝ)) • v)⟫_ℂ

private lemma qform_nonneg (T : H →L[ℂ] H) {c : ℝ}
    (hRe : (c : ℂ) • (1 : H →L[ℂ] H) ≤ (1 / 2 : ℝ) • (T + T.adjoint)) (u v : H) :
    0 ≤ qform T c u v := by
  let w : H := ((Real.sqrt (1 + c) : ℝ) : ℂ) • u - (Complex.I * (Real.sqrt (1 - c) : ℝ)) • v
  have hw : 0 ≤ RCLike.re ⟪w, (T - (c : ℂ) • (1 : H →L[ℂ] H)) w⟫_ℂ := by
    have h := re_inner_le_of_le_rePart hRe w
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right, map_sub,
      re_ofReal_mul_c, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), sub_nonneg]
    exact h
  exact add_nonneg (sq_nonneg _) hw

private lemma two_div_one_add_mul_qform_eq (T : H →L[ℂ] H) {c : ℝ}
    (hc1 : -1 < c) (hc2 : c < 1) (u v : H) :
    let r := Real.sqrt ((1 - c) / (1 + c))
    (2 / (1 + c)) * qform T c u v =
      (r ^ 2 * ‖(1 + T) u‖ ^ 2 - RCLike.re ⟪u, (1 - T.adjoint ∘L T) u⟫_ℂ) +
        2 * r * RCLike.re ⟪u, (Complex.I • (T.adjoint - T)) v⟫_ℂ +
        r ^ 2 * RCLike.re ⟪v, ((2 : ℂ) • 1 + T + T.adjoint) v⟫_ℂ := by
  intro r
  have hc1_pos : 0 < 1 + c := by linarith
  have hc2_pos : 0 < 1 - c := by linarith
  set p1 : ℝ := Real.sqrt (1 + c)
  set p2 : ℝ := Real.sqrt (1 - c)
  set s : ℝ := Real.sqrt (1 - c ^ 2)
  have hp1_sq : p1 ^ 2 = 1 + c := Real.sq_sqrt hc1_pos.le
  have hp2_sq : p2 ^ 2 = 1 - c := Real.sq_sqrt hc2_pos.le
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hp12 : p1 * p2 = s := by rw [← Real.sqrt_mul hc1_pos.le]; congr 1; ring
  have hr_sq : r ^ 2 = (1 - c) / (1 + c) := Real.sq_sqrt (div_nonneg hc2_pos.le hc1_pos.le)
  have hrs : (1 + c) * r = s := by
    have hsq : ((1 + c) * r) ^ 2 = s ^ 2 := by rw [mul_pow, hr_sq, hs_sq]; field_simp; ring
    exact (sq_eq_sq₀ (mul_nonneg hc1_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp hsq
  set a_u : ℝ := RCLike.re ⟪u, T u⟫_ℂ
  set a_v : ℝ := RCLike.re ⟪v, T v⟫_ℂ
  set m_uv : ℝ := RCLike.re (Complex.I * ⟪u, v⟫_ℂ)
  set m_Tuv : ℝ := RCLike.re (Complex.I * ⟪T u, v⟫_ℂ)
  set m_uTv : ℝ := RCLike.re (Complex.I * ⟪u, T v⟫_ℂ)
  have h1_re : RCLike.re ⟪(T - (c : ℂ) • 1) u, (Complex.I * (s : ℂ)) • v⟫_ℂ =
      s * m_Tuv - c * s * m_uv := by
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      inner_smul_right, inner_smul_right, conj_ofReal_c, map_sub, re_ofReal_mul_c]
    have hmul : (Complex.I * (s : ℂ)) * ⟪T u, v⟫_ℂ = (s : ℂ) * (Complex.I * ⟪T u, v⟫_ℂ) := by ring
    have hmul2 : (Complex.I * (s : ℂ)) * ⟪u, v⟫_ℂ = (s : ℂ) * (Complex.I * ⟪u, v⟫_ℂ) := by ring
    rw [hmul, hmul2, re_ofReal_mul_c, re_ofReal_mul_c]; ring
  have hnorm1 : ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) u + (Complex.I * (s : ℂ)) • v‖ ^ 2 =
      ‖T u‖ ^ 2 - 2 * c * a_u + c ^ 2 * ‖u‖ ^ 2 + 2 * s * m_Tuv - 2 * c * s * m_uv +
        (1 - c ^ 2) * ‖v‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_add_left, inner_add_right,
      inner_add_right, map_add, map_add, map_add,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      inner_re_symm (x := (Complex.I * (s : ℂ)) • v), h1_re]
    have hTu_c : ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) u‖ ^ 2 =
        ‖T u‖ ^ 2 - 2 * c * a_u + c ^ 2 * ‖u‖ ^ 2 := by
      rw [sub_apply, smul_apply, one_apply_eq_self,
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
        inner_sub_right, map_sub, map_sub, map_sub,
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_smul_left, inner_smul_right,
        conj_ofReal_c, re_ofReal_mul_c, re_ofReal_mul_c,
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_re_symm (x := T u) (y := u)]
      have hcu : ‖(c : ℂ) • u‖ ^ 2 = c ^ 2 * ‖u‖ ^ 2 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      change ‖T u‖ ^ 2 - c * a_u - (c * a_u - ‖(c : ℂ) • u‖ ^ 2) = _
      rw [hcu]; ring
    have hsv : ‖(Complex.I * (s : ℂ)) • v‖ ^ 2 = (1 - c ^ 2) * ‖v‖ ^ 2 := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, hs_sq]
    rw [hTu_c, hsv]; ring
  set w : H := (p1 : ℂ) • u - (Complex.I * (p2 : ℂ)) • v
  have hw_norm : ‖w‖ ^ 2 = (1 + c) * ‖u‖ ^ 2 - 2 * s * m_uv + (1 - c) * ‖v‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
      inner_sub_right, map_sub, map_sub, map_sub,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    have h11 : ‖(p1 : ℂ) • u‖ ^ 2 = (1 + c) * ‖u‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hp1_sq]
    have h22 : ‖(Complex.I * (p2 : ℂ)) • v‖ ^ 2 = (1 - c) * ‖v‖ ^ 2 := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, hp2_sq]
    have h12 : RCLike.re ⟪(p1 : ℂ) • u, (Complex.I * (p2 : ℂ)) • v⟫_ℂ = s * m_uv := by
      rw [inner_smul_left, inner_smul_right, conj_ofReal_c, re_ofReal_mul_c]
      have hmul : (Complex.I * (p2 : ℂ)) * ⟪u, v⟫_ℂ = (p2 : ℂ) * (Complex.I * ⟪u, v⟫_ℂ) := by ring
      rw [hmul, re_ofReal_mul_c, ← mul_assoc, hp12]
    rw [h11, h22, inner_re_symm (x := (Complex.I * (p2 : ℂ)) • v) (y := (p1 : ℂ) • u), h12]; ring
  have hw_T : RCLike.re ⟪w, T w⟫_ℂ = (1 + c) * a_u - s * m_uTv - s * m_Tuv + (1 - c) * a_v := by
    have hTw : T w = (p1 : ℂ) • T u - (Complex.I * (p2 : ℂ)) • T v := by
      simp only [w, map_sub, map_smul]
    rw [hTw]
    simp only [w, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      map_sub, mul_sub, conj_ofReal_c, RingHom.map_mul, Complex.conj_I]
    have h11 : RCLike.re ((p1 : ℂ) * ((p1 : ℂ) * ⟪u, T u⟫_ℂ)) = (1 + c) * a_u := by
      rw [show (p1 : ℂ) * ((p1 : ℂ) * ⟪u, T u⟫_ℂ) = ((p1 ^ 2 : ℝ) : ℂ) * ⟪u, T u⟫_ℂ by
        push_cast; ring, re_ofReal_mul_c, hp1_sq]
    have h12 : RCLike.re (Complex.I * (p2 : ℂ) * ((p1 : ℂ) * ⟪u, T v⟫_ℂ)) = s * m_uTv := by
      rw [show Complex.I * (p2 : ℂ) * ((p1 : ℂ) * ⟪u, T v⟫_ℂ) =
        ((p1 * p2 : ℝ) : ℂ) * (Complex.I * ⟪u, T v⟫_ℂ) by push_cast; ring, re_ofReal_mul_c, hp12]
    have h21 : RCLike.re ((p1 : ℂ) * (-Complex.I * (p2 : ℂ) * ⟪v, T u⟫_ℂ)) = s * m_Tuv := by
      change Complex.re ((p1 : ℂ) * (-Complex.I * (p2 : ℂ) * ⟪v, T u⟫_ℂ)) = s * m_Tuv
      rw [← Complex.conj_re, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul,
        RingHom.map_neg, Complex.conj_I, neg_neg, conj_ofReal_c, conj_ofReal_c, inner_conj_symm]
      rw [show (p1 : ℂ) * (Complex.I * (p2 : ℂ) * ⟪T u, v⟫_ℂ) =
        ((p1 * p2 : ℝ) : ℂ) * (Complex.I * ⟪T u, v⟫_ℂ) by push_cast; ring]
      exact (re_ofReal_mul_c _ _).trans (by rw [hp12])
    have h22 : RCLike.re (Complex.I * (p2 : ℂ) * (-Complex.I * (p2 : ℂ) * ⟪v, T v⟫_ℂ)) =
        (1 - c) * a_v := by
      have hid : Complex.I * (p2 : ℂ) * (-Complex.I * (p2 : ℂ) * ⟪v, T v⟫_ℂ) =
          ((p2 ^ 2 : ℝ) : ℂ) * ⟪v, T v⟫_ℂ := by
        rw [show Complex.I * (p2 : ℂ) * (-Complex.I * (p2 : ℂ) * ⟪v, T v⟫_ℂ) =
          -(Complex.I * Complex.I) * ((p2 ^ 2 : ℝ) : ℂ) * ⟪v, T v⟫_ℂ by push_cast; ring,
          Complex.I_mul_I]; ring
      rw [hid, re_ofReal_mul_c, hp2_sq]
    rw [h11, h12, h21, h22]; ring
  have hnorm2 : RCLike.re ⟪w, (T - (c : ℂ) • (1 : H →L[ℂ] H)) w⟫_ℂ =
      (1 + c) * a_u - s * m_uTv - s * m_Tuv + (1 - c) * a_v -
        c * ((1 + c) * ‖u‖ ^ 2 - 2 * s * m_uv + (1 - c) * ‖v‖ ^ 2) := by
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      map_sub, re_ofReal_mul_c, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      hw_T, hw_norm]
  have hq : qform T c u v = ‖T u‖ ^ 2 - c * ‖u‖ ^ 2 + (1 - c) * a_u +
      s * (m_Tuv - m_uTv) + (1 - c) * (‖v‖ ^ 2 + a_v) := by
    dsimp only [qform]
    change ‖(T - (c : ℂ) • (1 : H →L[ℂ] H)) u + (Complex.I * (s : ℂ)) • v‖ ^ 2 +
      RCLike.re ⟪w, (T - (c : ℂ) • (1 : H →L[ℂ] H)) w⟫_ℂ = _
    rw [hnorm1, hnorm2]; ring
  have hrhs1 : RCLike.re ⟪(1 + T) u, (1 + T) u⟫_ℂ = ‖u‖ ^ 2 + 2 * a_u + ‖T u‖ ^ 2 := by
    rw [add_apply, one_apply_eq_self, inner_add_left, inner_add_right, inner_add_right,
      map_add, map_add, map_add, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_re_symm (x := T u) (y := u)]; ring
  have hrhs2 : RCLike.re ⟪u, (1 - T.adjoint ∘L T) u⟫_ℂ = ‖u‖ ^ 2 - ‖T u‖ ^ 2 := by
    rw [sub_apply, one_apply_eq_self, comp_apply, inner_sub_right, map_sub,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), adjoint_inner_right,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hrhs3 : RCLike.re ⟪u, (Complex.I • (T.adjoint - T)) v⟫_ℂ = m_Tuv - m_uTv := by
    rw [smul_apply, sub_apply, inner_smul_right, inner_sub_right, adjoint_inner_right,
      mul_sub, map_sub]
  have hrhs4 : RCLike.re ⟪v, ((2 : ℂ) • 1 + T + T.adjoint) v⟫_ℂ = 2 * ‖v‖ ^ 2 + 2 * a_v := by
    rw [add_apply, add_apply, smul_apply, one_apply_eq_self, inner_add_right, inner_add_right,
      inner_smul_right, map_add, map_add,
      show (2 : ℂ) * ⟪v, v⟫_ℂ = ((2 : ℝ) : ℂ) * ⟪v, v⟫_ℂ by norm_cast,
      re_ofReal_mul_c, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      adjoint_inner_right, inner_re_symm (x := T v) (y := v)]; ring
  rw [hq, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) ((1 + T) u), hrhs1, hrhs2, hrhs3, hrhs4]
  have h1c : (1 + c) ≠ 0 := hc1_pos.ne'
  have hc_r : c = (1 - r ^ 2) / (1 + r ^ 2) := by rw [hr_sq]; field_simp [h1c]; ring
  have hs_r : s = (1 + c) * r := hrs.symm
  rw [hs_r, hc_r]; field_simp; ring

private lemma conj_one_add_nonneg {T R₀ M : H →L[ℂ] H} (h1T_R0 : (1 + T) ∘L R₀ = 1)
    (hM_sa : IsSelfAdjoint M)
    (hM_pos : ∀ u : H, 0 ≤ RCLike.re ⟪u, ((1 + T.adjoint) ∘L M ∘L (1 + T)) u⟫_ℂ) :
    0 ≤ M := by
  have hconj : 0 ≤ (1 + T.adjoint) ∘L M ∘L (1 + T) := by
    refine nonneg_of_forall_re_inner ?_ hM_pos
    rw [isSelfAdjoint_iff']
    simp only [adjoint_comp, map_add, adjoint_one, adjoint_adjoint, hM_sa.adjoint_eq, comp_assoc]
  have ha : R₀.adjoint ∘L (1 + T.adjoint) = 1 := by
    have h := congrArg adjoint h1T_R0
    simpa only [adjoint_comp, map_add, adjoint_one] using h
  have hid : M = R₀.adjoint ∘L ((1 + T.adjoint) ∘L M ∘L (1 + T)) ∘L R₀ := by
    calc M = 1 ∘L M ∘L 1 := by rw [one_comp, comp_one]
      _ = (R₀.adjoint ∘L (1 + T.adjoint)) ∘L M ∘L ((1 + T) ∘L R₀) := by rw [ha, h1T_R0]
      _ = R₀.adjoint ∘L ((1 + T.adjoint) ∘L M ∘L (1 + T)) ∘L R₀ := by simp only [comp_assoc]
  rw [hid]
  exact conj_nonneg_of_nonneg hconj R₀

private lemma xhat_bounds (T R₀ X Y R R_sqrt R_nhalf : H →L[ℂ] H)
    (hT : ‖T‖ ≤ 1) {c r : ℝ} (hc1 : -1 < c) (hc2 : c < 1)
    (hr_def : r = Real.sqrt ((1 - c) / (1 + c)))
    (hRe : (c : ℂ) • (1 : H →L[ℂ] H) ≤ (1 / 2 : ℝ) • (T + T.adjoint))
    (h1T_R0 : (1 + T) ∘L R₀ = 1) (hX_sa : IsSelfAdjoint X)
    (hX_id : (1 + T.adjoint) ∘L X ∘L (1 + T) = Complex.I • (T.adjoint - T))
    (h1Y_id : (1 + T.adjoint) ∘L (1 + Y) ∘L (1 + T) = (2 : ℂ) • 1 + T + T.adjoint)
    (hR_def : R = (r : ℂ) • (1 + Y)) (hR_sa : IsSelfAdjoint R)
    (hR_sq : R_sqrt ∘L R_sqrt = R) (hRn_Rs : R_nhalf ∘L R_sqrt = 1)
    (hRs_Rn : R_sqrt ∘L R_nhalf = 1) (hR_nhalf_sa : IsSelfAdjoint R_nhalf) :
    let Xhat := R_nhalf ∘L X ∘L R_nhalf
    IsSelfAdjoint Xhat ∧ 0 ≤ 1 - Xhat ∧ 0 ≤ 1 + Xhat ∧ 0 ≤ 1 - Xhat ^ 2 ∧
      R_sqrt ∘L Xhat ∘L R_sqrt = X := by
  intro Xhat
  have h1T_RX_bound : ∀ u : H,
      |RCLike.re ⟪u, ((1 + T.adjoint) ∘L X ∘L (1 + T)) u⟫_ℂ| ≤
        RCLike.re ⟪u, ((1 + T.adjoint) ∘L R ∘L (1 + T)) u⟫_ℂ := by
    intro u
    have hX_eval : RCLike.re ⟪u, ((1 + T.adjoint) ∘L X ∘L (1 + T)) u⟫_ℂ =
        2 * (⟪u, T u⟫_ℂ).im := by
      rw [hX_id, smul_apply, sub_apply, inner_smul_right, inner_sub_right, adjoint_inner_right,
        ← inner_conj_symm (T u) u]
      change (Complex.I * ((starRingEnd ℂ) ⟪u, T u⟫_ℂ - ⟪u, T u⟫_ℂ)).re = 2 * (⟪u, T u⟫_ℂ).im
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im]; ring
    have hR_eval : RCLike.re ⟪u, ((1 + T.adjoint) ∘L R ∘L (1 + T)) u⟫_ℂ =
        2 * r * (‖u‖ ^ 2 + (⟪u, T u⟫_ℂ).re) := by
      have hR_id : (1 + T.adjoint) ∘L R ∘L (1 + T) = (r : ℂ) • ((2 : ℂ) • 1 + T + T.adjoint) := by
        rw [hR_def, smul_comp, comp_smul, h1Y_id]
      rw [hR_id, smul_apply, add_apply, add_apply, smul_apply, one_apply_eq_self,
        inner_smul_right, inner_add_right, inner_add_right, inner_smul_right,
        re_ofReal_mul_c, map_add, map_add,
        show (2 : ℂ) * ⟪u, u⟫_ℂ = ((2 : ℝ) : ℂ) * ⟪u, u⟫_ℂ by norm_cast,
        re_ofReal_mul_c, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        adjoint_inner_right, inner_re_symm (x := T u) (y := u)]
      change r * (2 * ‖u‖ ^ 2 + (⟪u, T u⟫_ℂ).re + (⟪u, T u⟫_ℂ).re) = _
      ring
    rw [hX_eval, hR_eval, abs_mul, abs_of_pos two_pos]
    have him := im_inner_le_r_mul_norm_sq_add_re T hT hc1 hc2 hRe u
    rw [← hr_def] at him; nlinarith
  have hR_sub_X : 0 ≤ R - X := by
    refine conj_one_add_nonneg h1T_R0 (hR_sa.sub hX_sa) fun u ↦ ?_
    have hdist : (1 + T.adjoint) ∘L (R - X) ∘L (1 + T) =
        (1 + T.adjoint) ∘L R ∘L (1 + T) - (1 + T.adjoint) ∘L X ∘L (1 + T) := by
      ext z; simp only [comp_apply, add_apply, one_apply_eq_self, sub_apply, map_sub]
    rw [hdist, sub_apply, inner_sub_right, map_sub, sub_nonneg]
    exact (abs_le.mp (h1T_RX_bound u)).2
  have hR_add_X : 0 ≤ R + X := by
    refine conj_one_add_nonneg h1T_R0 (hR_sa.add hX_sa) fun u ↦ ?_
    have hdist : (1 + T.adjoint) ∘L (R + X) ∘L (1 + T) =
        (1 + T.adjoint) ∘L R ∘L (1 + T) + (1 + T.adjoint) ∘L X ∘L (1 + T) := by
      ext z; simp only [comp_apply, add_apply, one_apply_eq_self, map_add]; abel
    rw [hdist, add_apply, inner_add_right, map_add]
    linarith [(abs_le.mp (h1T_RX_bound u)).1]
  have hRn_R_Rn : R_nhalf ∘L R ∘L R_nhalf = 1 := by
    calc R_nhalf ∘L R ∘L R_nhalf
        = (R_nhalf ∘L R_sqrt) ∘L (R_sqrt ∘L R_nhalf) := by rw [← hR_sq]; simp only [comp_assoc]
      _ = 1 := by rw [hRn_Rs, hRs_Rn, comp_one]
  have h1_sub_Xhat : 0 ≤ 1 - Xhat := by
    rw [show 1 - Xhat = R_nhalf.adjoint ∘L (R - X) ∘L R_nhalf by
      rw [hR_nhalf_sa.adjoint_eq, ← hRn_R_Rn]; ext z; simp only [Xhat, comp_apply, sub_apply,
        map_sub]]
    exact conj_nonneg_of_nonneg hR_sub_X R_nhalf
  have h1_add_Xhat : 0 ≤ 1 + Xhat := by
    rw [show 1 + Xhat = R_nhalf.adjoint ∘L (R + X) ∘L R_nhalf by
      rw [hR_nhalf_sa.adjoint_eq, ← hRn_R_Rn]; ext z; simp only [Xhat, comp_apply, add_apply,
        map_add]]
    exact conj_nonneg_of_nonneg hR_add_X R_nhalf
  have hXhat_sa : IsSelfAdjoint Xhat := by
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_comp, hR_nhalf_sa.adjoint_eq,
      hX_sa.adjoint_eq, comp_assoc]
  have h1_sub_Xhat_sq : 0 ≤ 1 - Xhat ^ 2 := by
    have hsq := sq_le_sq_smul_one_of_bounds hXhat_sa (r := 1)
      (by simpa only [Complex.ofReal_one, one_smul] using h1_sub_Xhat)
      (by simpa only [Complex.ofReal_one, one_smul] using h1_add_Xhat)
    rw [one_pow, Complex.ofReal_one, one_smul] at hsq
    exact sub_nonneg.mpr hsq
  have hRX_conj : R_sqrt ∘L Xhat ∘L R_sqrt = X := by
    calc R_sqrt ∘L Xhat ∘L R_sqrt
        = (R_sqrt ∘L R_nhalf) ∘L X ∘L (R_nhalf ∘L R_sqrt) := by simp only [Xhat, comp_assoc]
      _ = X := by rw [hRs_Rn, hRn_Rs, one_comp, comp_one]
  exact ⟨hXhat_sa, h1_sub_Xhat, h1_add_Xhat, h1_sub_Xhat_sq, hRX_conj⟩

private lemma second_order_bound (T R₀ X Y R R_inv : H →L[ℂ] H)
    {c r : ℝ} (hc1 : -1 < c) (hc2 : c < 1) (hr_def : r = Real.sqrt ((1 - c) / (1 + c)))
    (hr_pos : 0 < r) (hRe : (c : ℂ) • (1 : H →L[ℂ] H) ≤ (1 / 2 : ℝ) • (T + T.adjoint))
    (h1T_R0 : (1 + T) ∘L R₀ = 1) (hX_sa : IsSelfAdjoint X) (hY_sa : IsSelfAdjoint Y)
    (hY_id : (1 + T.adjoint) ∘L Y ∘L (1 + T) = 1 - T.adjoint ∘L T)
    (hX_id : (1 + T.adjoint) ∘L X ∘L (1 + T) = Complex.I • (T.adjoint - T))
    (h1Y_id : (1 + T.adjoint) ∘L (1 + Y) ∘L (1 + T) = (2 : ℂ) • 1 + T + T.adjoint)
    (hR_def : R = (r : ℂ) • (1 + Y)) (hR_sa : IsSelfAdjoint R)
    (hR_inv_sa : IsSelfAdjoint R_inv) (hR_Rinv : R ∘L R_inv = 1) :
    (((1 + r ^ 2) / r : ℝ) : ℂ) • Y ≤ R - X ∘L R_inv ∘L X := by
  have hc1_pos : 0 < 1 + c := by linarith
  have hc2_pos : 0 < 1 - c := by linarith
  have hr_sq : r ^ 2 = (1 - c) / (1 + c) := by
    rw [hr_def, Real.sq_sqrt (div_nonneg hc2_pos.le hc1_pos.le)]
  refine le_of_forall_re_inner_le ?_ ?_ fun y ↦ ?_
  · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_eq_adjoint,
      hY_sa.adjoint_eq]
  · rw [isSelfAdjoint_iff', map_sub, hR_sa.adjoint_eq, adjoint_comp, adjoint_comp,
      hX_sa.adjoint_eq, hR_inv_sa.adjoint_eq, comp_assoc]
  let y₁ := y; let y₂ := -R_inv (X y); let u := R₀ y₁; let v := R₀ y₂
  have hq_nn : 0 ≤ (2 / (1 + c)) * qform T c u v :=
    mul_nonneg (div_nonneg zero_le_two hc1_pos.le) (qform_nonneg T hRe u v)
  have hq_eq := two_div_one_add_mul_qform_eq T hc1 hc2 u v
  rw [← hr_def] at hq_eq
  have hu1T : (1 + T) u = y₁ := DFunLike.congr_fun h1T_R0 y₁
  have hv1T : (1 + T) v = y₂ := DFunLike.congr_fun h1T_R0 y₂
  have h_adj : (1 + T).adjoint = 1 + T.adjoint := by rw [map_add, adjoint_one]
  have hy1_norm : r ^ 2 * ‖(1 + T) u‖ ^ 2 - RCLike.re ⟪u, (1 - T.adjoint ∘L T) u⟫_ℂ =
      RCLike.re ⟪y₁, (((r ^ 2 : ℝ) : ℂ) • 1 - Y) y₁⟫_ℂ := by
    have h1 : RCLike.re ⟪u, (1 - T.adjoint ∘L T) u⟫_ℂ = RCLike.re ⟪y₁, Y y₁⟫_ℂ := by
      rw [← hY_id, comp_apply, comp_apply, ← h_adj, adjoint_inner_right, hu1T]
    rw [hu1T, h1, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      map_sub, re_ofReal_mul_c, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hy12_cross : RCLike.re ⟪u, (Complex.I • (T.adjoint - T)) v⟫_ℂ =
      RCLike.re ⟪y₁, X y₂⟫_ℂ := by
    rw [← hX_id, comp_apply, comp_apply, ← h_adj, adjoint_inner_right, hu1T, hv1T]
  have hy2_R : r ^ 2 * RCLike.re ⟪v, ((2 : ℂ) • 1 + T + T.adjoint) v⟫_ℂ =
      r * RCLike.re ⟪y₂, R y₂⟫_ℂ := by
    rw [← h1Y_id, comp_apply, comp_apply, ← h_adj, adjoint_inner_right, hv1T]
    simp only [hR_def, smul_apply, inner_smul_right, re_ofReal_mul_c]; ring
  rw [hq_eq, hy1_norm, hy12_cross, hy2_R] at hq_nn
  have hy1_exp : RCLike.re ⟪y₁, (((r ^ 2 : ℝ) : ℂ) • 1 - Y) y₁⟫_ℂ =
      r ^ 2 * ‖y‖ ^ 2 - RCLike.re ⟪y, Y y⟫_ℂ := by
    simp only [y₁, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
      map_sub, re_ofReal_mul_c, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hX_y : RCLike.re ⟪y₁, X y₂⟫_ℂ = -RCLike.re ⟪y, (X ∘L R_inv ∘L X) y⟫_ℂ := by
    simp only [y₁, y₂, map_neg, inner_neg_right, comp_apply]
  have hR_y : RCLike.re ⟪y₂, R y₂⟫_ℂ = RCLike.re ⟪y, (X ∘L R_inv ∘L X) y⟫_ℂ := by
    have hRR : R (R_inv (X y)) = X y := DFunLike.congr_fun hR_Rinv (X y)
    rw [show y₂ = -R_inv (X y) from rfl, map_neg, inner_neg_left, inner_neg_right, neg_neg,
      hRR, inner_re_symm]
    calc RCLike.re ⟪X y, R_inv (X y)⟫_ℂ
        = RCLike.re ⟪y, X.adjoint (R_inv (X y))⟫_ℂ :=
          congrArg RCLike.re (adjoint_inner_right X y (R_inv (X y))).symm
      _ = RCLike.re ⟪y, (X ∘L R_inv ∘L X) y⟫_ℂ := by rw [hX_sa.adjoint_eq]; rfl
  rw [hy1_exp, hX_y, hR_y] at hq_nn
  have h_R_y : RCLike.re ⟪y, R y⟫_ℂ = r * ‖y‖ ^ 2 + r * RCLike.re ⟪y, Y y⟫_ℂ := by
    simp only [hR_def, smul_apply, add_apply, one_apply_eq_self, inner_smul_right,
      inner_add_right, re_ofReal_mul_c, map_add,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]; ring
  rw [smul_apply, inner_smul_right, re_ofReal_mul_c, sub_apply, comp_apply, comp_apply,
    inner_sub_right, map_sub, h_R_y]
  let d : ℝ := r * ‖y‖ ^ 2 + r * RCLike.re ⟪y, Y y⟫_ℂ -
    RCLike.re ⟪y, X (R_inv (X y))⟫_ℂ - (1 + r ^ 2) / r * RCLike.re ⟪y, Y y⟫_ℂ
  have hmul : 0 ≤ r * d := by
    have hid : r * d = r ^ 2 * ‖y‖ ^ 2 - RCLike.re ⟪y, Y y⟫_ℂ +
        2 * r * (-RCLike.re ⟪y, X (R_inv (X y))⟫_ℂ) + r * RCLike.re ⟪y, X (R_inv (X y))⟫_ℂ := by
      dsimp only [d]; field_simp [hr_pos.ne']; ring
    rw [hid]; exact hq_nn
  have hdiv := nonneg_of_mul_nonneg_right hmul hr_pos
  change 0 ≤ d at hdiv; linarith

private lemma first_douglas_gram {r α₀ : ℝ} (hα_sq : α₀ ^ 2 = (1 + r ^ 2) / r)
    {X Y R R_sqrt R_nhalf R_inv Xhat : H →L[ℂ] H}
    (hY_nonneg : 0 ≤ Y) (hR_sq : R_sqrt ∘L R_sqrt = R) (hR_sqrt_sa : IsSelfAdjoint R_sqrt)
    (hRs_Rn : R_sqrt ∘L R_nhalf = 1) (hRn_Rs : R_nhalf ∘L R_sqrt = 1)
    (hR_inv_def : R_inv = R_nhalf ∘L R_nhalf)
    (hXhat_def : Xhat = R_nhalf ∘L X ∘L R_nhalf) (h1_sub_Xhat_sq : 0 ≤ 1 - Xhat ^ 2)
    (h2nd_order : (((1 + r ^ 2) / r : ℝ) : ℂ) • Y ≤ R - X ∘L R_inv ∘L X) :
    ((α₀ : ℂ) • CFC.sqrt Y).adjoint ∘L ((α₀ : ℂ) • CFC.sqrt Y) ≤
      ((1 ^ 2 : ℝ) : ℂ) • ((CFC.sqrt (1 - Xhat ^ 2) ∘L R_sqrt).adjoint ∘L
        (CFC.sqrt (1 - Xhat ^ 2) ∘L R_sqrt)) := by
  have hY_sa : (CFC.sqrt Y).adjoint = CFC.sqrt Y := adjoint_sqrt Y
  have hXsq_sa : (CFC.sqrt (1 - Xhat ^ 2)).adjoint = CFC.sqrt (1 - Xhat ^ 2) :=
    adjoint_sqrt (1 - Xhat ^ 2)
  have hA_gram : ((α₀ : ℂ) • CFC.sqrt Y).adjoint ∘L ((α₀ : ℂ) • CFC.sqrt Y) =
      (((1 + r ^ 2) / r : ℝ) : ℂ) • Y := by
    calc ((α₀ : ℂ) • CFC.sqrt Y).adjoint ∘L ((α₀ : ℂ) • CFC.sqrt Y)
        = ((α₀ ^ 2 : ℝ) : ℂ) • (CFC.sqrt Y ∘L CFC.sqrt Y) := by
          ext z
          simp only [adjoint_smul, Complex.star_def, Complex.conj_ofReal, hY_sa,
            comp_apply, smul_apply, map_smul, smul_smul]
          rw [← Complex.ofReal_mul, ← sq]
      _ = (((1 + r ^ 2) / r : ℝ) : ℂ) • Y := by
          rw [hα_sq, show CFC.sqrt Y ∘L CFC.sqrt Y = Y from CFC.sqrt_mul_sqrt_self Y hY_nonneg]
  have hB_gram : (CFC.sqrt (1 - Xhat ^ 2) ∘L R_sqrt).adjoint ∘L
      (CFC.sqrt (1 - Xhat ^ 2) ∘L R_sqrt) = R - X ∘L R_inv ∘L X := by
    have hleft : R_sqrt ∘L Xhat = X ∘L R_nhalf := by
      rw [hXhat_def, ← comp_assoc, hRs_Rn, one_comp]
    have hright : Xhat ∘L R_sqrt = R_nhalf ∘L X := by
      rw [hXhat_def, comp_assoc, comp_assoc, hRn_Rs, comp_one]
    calc (CFC.sqrt (1 - Xhat ^ 2) ∘L R_sqrt).adjoint ∘L (CFC.sqrt (1 - Xhat ^ 2) ∘L R_sqrt)
        = R_sqrt ∘L (CFC.sqrt (1 - Xhat ^ 2) ∘L CFC.sqrt (1 - Xhat ^ 2)) ∘L R_sqrt := by
          simp only [adjoint_comp, hR_sqrt_sa.adjoint_eq, hXsq_sa, comp_assoc]
      _ = R_sqrt ∘L (1 - Xhat ^ 2) ∘L R_sqrt := by
          rw [show CFC.sqrt (1 - Xhat ^ 2) ∘L CFC.sqrt (1 - Xhat ^ 2) = 1 - Xhat ^ 2 from
            CFC.sqrt_mul_sqrt_self _ h1_sub_Xhat_sq]
      _ = R_sqrt ∘L R_sqrt - (R_sqrt ∘L Xhat) ∘L (Xhat ∘L R_sqrt) := by
          ext z; simp only [comp_apply, sub_apply, one_apply_eq_self, pow_two,
            mul_apply_eq_comp, map_sub]
      _ = R - X ∘L R_inv ∘L X := by
          rw [hR_sq, hleft, hright, hR_inv_def]; simp only [comp_assoc]
  rw [one_pow, Complex.ofReal_one, one_smul, hA_gram, hB_gram]; exact h2nd_order

private lemma contraction_conj_bounds {r : ℝ} (hr_pos : 0 < r) {Xhat F : H →L[ℂ] H}
    (hF : ‖F‖ ≤ 1) (h1 : 0 ≤ 1 - Xhat) (h2 : 0 ≤ 1 + Xhat) :
    0 ≤ (r : ℂ) • (1 : H →L[ℂ] H) - (-r : ℂ) • (F ∘L Xhat ∘L F.adjoint) ∧
    0 ≤ (r : ℂ) • (1 : H →L[ℂ] H) + (-r : ℂ) • (F ∘L Xhat ∘L F.adjoint) := by
  have hFF : 0 ≤ 1 - F ∘L F.adjoint :=
    sub_nonneg.mpr (((contraction_blockOp_tfae F).out 1 3).mp hF)
  have hpos1 : 0 ≤ 1 - F ∘L Xhat ∘L F.adjoint := by
    rw [show (1 : H →L[ℂ] H) - F ∘L Xhat ∘L F.adjoint =
        (1 - F ∘L F.adjoint) + F.adjoint.adjoint ∘L (1 - Xhat) ∘L F.adjoint by
      rw [adjoint_adjoint]; ext z; simp only [add_apply, sub_apply, comp_apply,
        one_apply_eq_self, map_sub]; abel]
    exact add_nonneg hFF (conj_nonneg_of_nonneg h1 F.adjoint)
  have hpos2 : 0 ≤ 1 + F ∘L Xhat ∘L F.adjoint := by
    rw [show (1 : H →L[ℂ] H) + F ∘L Xhat ∘L F.adjoint =
        (1 - F ∘L F.adjoint) + F.adjoint.adjoint ∘L (1 + Xhat) ∘L F.adjoint by
      rw [adjoint_adjoint]; ext z; simp only [add_apply, sub_apply, comp_apply,
        one_apply_eq_self, map_add]; abel]
    exact add_nonneg hFF (conj_nonneg_of_nonneg h2 F.adjoint)
  refine ⟨?_, ?_⟩
  · rw [show (r : ℂ) • (1 : H →L[ℂ] H) - (-r : ℂ) • (F ∘L Xhat ∘L F.adjoint) =
        (r : ℂ) • (1 + F ∘L Xhat ∘L F.adjoint) by
      ext z; simp only [smul_apply, one_apply_eq_self, add_apply, neg_smul, sub_neg_eq_add,
        smul_add]]
    exact smul_ofReal_nonneg hr_pos.le hpos2
  · rw [show (r : ℂ) • (1 : H →L[ℂ] H) + (-r : ℂ) • (F ∘L Xhat ∘L F.adjoint) =
        (r : ℂ) • (1 - F ∘L Xhat ∘L F.adjoint) by
      ext z; simp only [sub_apply, smul_apply, one_apply_eq_self, neg_smul, smul_sub,
        ← sub_eq_add_neg]]
    exact smul_ofReal_nonneg hr_pos.le hpos1

private lemma first_douglas_factor {r α₀ : ℝ} (hr_pos : 0 < r) (hα_sq : α₀ ^ 2 = (1 + r ^ 2) / r)
    {X Y R R_sqrt R_nhalf R_inv Xhat : H →L[ℂ] H}
    (hY_nonneg : 0 ≤ Y) (hR_sq : R_sqrt ∘L R_sqrt = R) (hR_sqrt_sa : IsSelfAdjoint R_sqrt)
    (hRs_Rn : R_sqrt ∘L R_nhalf = 1) (hRn_Rs : R_nhalf ∘L R_sqrt = 1)
    (hR_inv_def : R_inv = R_nhalf ∘L R_nhalf)
    (hXhat_def : Xhat = R_nhalf ∘L X ∘L R_nhalf)
    (h1_sub_Xhat : 0 ≤ 1 - Xhat) (h1_add_Xhat : 0 ≤ 1 + Xhat) (h1_sub_Xhat_sq : 0 ≤ 1 - Xhat ^ 2)
    (h2nd_order : (((1 + r ^ 2) / r : ℝ) : ℂ) • Y ≤ R - X ∘L R_inv ∘L X) :
    ∃ F : H →L[ℂ] H, ‖F‖ ≤ 1 ∧
      R_sqrt ∘L CFC.sqrt (1 - Xhat) ∘L CFC.sqrt (1 + Xhat) ∘L F.adjoint =
        (α₀ : ℂ) • CFC.sqrt Y ∧
      R_sqrt ∘L CFC.sqrt (1 + Xhat) ∘L CFC.sqrt (1 - Xhat) ∘L F.adjoint =
        (α₀ : ℂ) • CFC.sqrt Y ∧
      0 ≤ (r : ℂ) • (1 : H →L[ℂ] H) - (-r : ℂ) • (F ∘L Xhat ∘L F.adjoint) ∧
      0 ≤ (r : ℂ) • (1 : H →L[ℂ] H) + (-r : ℂ) • (F ∘L Xhat ∘L F.adjoint) := by
  have hAB_gram := first_douglas_gram hα_sq hY_nonneg hR_sq hR_sqrt_sa hRs_Rn hRn_Rs hR_inv_def
    hXhat_def h1_sub_Xhat_sq h2nd_order
  obtain ⟨F, hF_eq, hF_norm⟩ :=
    ((douglas_domain_tfae ((α₀ : ℂ) • CFC.sqrt Y) (CFC.sqrt (1 - Xhat ^ 2) ∘L R_sqrt)
      zero_le_one).out 3 4).mp hAB_gram
  have hF_adj : R_sqrt ∘L CFC.sqrt (1 - Xhat ^ 2) ∘L F.adjoint = (α₀ : ℂ) • CFC.sqrt Y := by
    have h := congrArg adjoint hF_eq
    simpa only [adjoint_comp, hR_sqrt_sa.adjoint_eq, adjoint_sqrt, adjoint_smul,
      Complex.star_def, Complex.conj_ofReal, comp_assoc] using h
  have hcomm_X : Commute (1 - Xhat) (1 + Xhat) := by
    rw [Commute, SemiconjBy]; ext z
    simp only [mul_apply_eq_comp, sub_apply, add_apply, one_apply_eq_self, map_sub, map_add]; module
  have h12 : (1 - Xhat) ∘L (1 + Xhat) = 1 - Xhat ^ 2 := by
    ext z; simp only [comp_apply, sub_apply, add_apply, one_apply_eq_self, pow_two,
      mul_apply_eq_comp, map_add]; module
  have hsqrt_12 : CFC.sqrt (1 - Xhat ^ 2) = CFC.sqrt (1 - Xhat) ∘L CFC.sqrt (1 + Xhat) := by
    rw [← h12]; exact sqrt_mul_eq_of_commute h1_sub_Xhat h1_add_Xhat hcomm_X
  have hsqrt_21 : CFC.sqrt (1 - Xhat ^ 2) = CFC.sqrt (1 + Xhat) ∘L CFC.sqrt (1 - Xhat) := by
    have hcomm_sq : Commute (CFC.sqrt (1 - Xhat)) (CFC.sqrt (1 + Xhat)) :=
      (Commute.cfcₙ_nnreal (Commute.cfcₙ_nnreal hcomm_X NNReal.sqrt).symm NNReal.sqrt).symm
    rw [hsqrt_12, ← mul_def, hcomm_sq.eq, mul_def]
  obtain ⟨hrD_sub, hrD_add⟩ := contraction_conj_bounds hr_pos hF_norm h1_sub_Xhat h1_add_Xhat
  refine ⟨F, hF_norm, ?_, ?_, hrD_sub, hrD_add⟩
  · rw [← hF_adj, hsqrt_12, comp_assoc]
  · rw [← hF_adj, hsqrt_21, comp_assoc]

private lemma r_smul_one_sub_blockOp_factor
    {r α₀ : ℝ} (hr : 0 < r) (hα : 0 < α₀) (hα_sq : α₀ ^ 2 = (1 + r ^ 2) / r)
    {Y R_sqrt Xhat' D' F : H →L[ℂ] H} (hXhat2 : 0 ≤ 1 + Xhat')
    (hfac : R_sqrt ∘L CFC.sqrt (1 - Xhat') ∘L CFC.sqrt (1 + Xhat') ∘L F.adjoint =
      (α₀ : ℂ) • CFC.sqrt Y)
    (hD'eq : D' = (-r : ℂ) • (F ∘L Xhat' ∘L F.adjoint))
    (hD'le : 0 ≤ (r : ℂ) • (1 : H →L[ℂ] H) - D') (hF : ‖F‖ ≤ 1) :
    ∃ K : H →L[ℂ] H, ‖K‖ ≤ 1 ∧
      CFC.sqrt Y = ((Real.sqrt (1 + r ^ 2))⁻¹ : ℂ) •
        (CFC.sqrt ((r : ℂ) • 1 - D') ∘L K ∘L (R_sqrt ∘L CFC.sqrt (1 - Xhat')).adjoint) := by
  let Z₁ := R_sqrt ∘L CFC.sqrt (1 - Xhat')
  let Z₂ := CFC.sqrt (1 + Xhat') ∘L F.adjoint
  have hY_sa : (CFC.sqrt Y).adjoint = CFC.sqrt Y := adjoint_sqrt Y
  have hX2_sa : (CFC.sqrt (1 + Xhat')).adjoint = CFC.sqrt (1 + Xhat') := adjoint_sqrt (1 + Xhat')
  let W_m := (Real.sqrt (r⁻¹) : ℂ) • CFC.sqrt ((r : ℂ) • 1 - D')
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  have hsqrt_sa : (CFC.sqrt ((r : ℂ) • 1 - D')).adjoint = CFC.sqrt ((r : ℂ) • 1 - D') :=
    adjoint_sqrt ((r : ℂ) • 1 - D')
  have hW_adj : W_m.adjoint = W_m := by
    rw [show W_m = (Real.sqrt (r⁻¹) : ℂ) • CFC.sqrt ((r : ℂ) • 1 - D') from rfl,
      adjoint_smul, hsqrt_sa, Complex.star_def, Complex.conj_ofReal]
  have hZ2_gram : Z₂.adjoint ∘L Z₂ ≤ ((1 ^ 2 : ℝ) : ℂ) • (W_m.adjoint ∘L W_m) := by
    have hFF : F ∘L F.adjoint ≤ 1 := ((contraction_blockOp_tfae F).out 1 3).mp hF
    have hD_rhs : ((1 ^ 2 : ℝ) : ℂ) • (W_m.adjoint ∘L W_m) = 1 - (r⁻¹ : ℂ) • D' := by
      rw [one_pow, Complex.ofReal_one, one_smul, hW_adj]
      have hWW : W_m ∘L W_m = (r⁻¹ : ℂ) • ((r : ℂ) • 1 - D') := by
        rw [show W_m ∘L W_m = ((Real.sqrt (r⁻¹) ^ 2 : ℝ) : ℂ) •
            (CFC.sqrt ((r : ℂ) • 1 - D') ∘L CFC.sqrt ((r : ℂ) • 1 - D')) by
          ext z; simp only [W_m, comp_apply, smul_apply, map_smul, smul_smul]
          rw [← Complex.ofReal_mul, ← sq]]
        rw [Real.sq_sqrt hrinv.le, show CFC.sqrt ((r : ℂ) • 1 - D') ∘L
          CFC.sqrt ((r : ℂ) • 1 - D') = (r : ℂ) • 1 - D' from CFC.sqrt_mul_sqrt_self _ hD'le,
          Complex.ofReal_inv]
      rw [hWW]; ext z; simp only [smul_apply, sub_apply, one_apply_eq_self, smul_sub, smul_smul]
      rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_smul]
    have hZ2_lhs : Z₂.adjoint ∘L Z₂ = F ∘L F.adjoint - (r⁻¹ : ℂ) • D' := by
      have hFXF : F ∘L Xhat' ∘L F.adjoint = (-(r⁻¹ : ℂ)) • D' := by
        rw [hD'eq]; ext z; simp only [smul_apply, smul_smul]
        have hcr : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
        rw [show -(r : ℂ)⁻¹ * (-r : ℂ) = 1 by field_simp [hcr], one_smul]
      rw [show Z₂.adjoint ∘L Z₂ = F ∘L (CFC.sqrt (1 + Xhat') ∘L CFC.sqrt (1 + Xhat')) ∘L
          F.adjoint by simp only [Z₂, adjoint_comp, adjoint_adjoint, hX2_sa, comp_assoc],
        show CFC.sqrt (1 + Xhat') ∘L CFC.sqrt (1 + Xhat') = 1 + Xhat' from
          CFC.sqrt_mul_sqrt_self _ hXhat2,
        show F ∘L (1 + Xhat') ∘L F.adjoint = F ∘L F.adjoint + F ∘L Xhat' ∘L F.adjoint by
          ext z; simp only [comp_apply, add_apply, one_apply_eq_self, map_add],
        hFXF, neg_smul, sub_eq_add_neg]
    rw [hD_rhs, hZ2_lhs]; exact sub_le_sub_right hFF _
  obtain ⟨K₁, hK₁_eq, hK₁⟩ := ((douglas_domain_tfae Z₂ W_m zero_le_one).out 3 4).mp hZ2_gram
  refine ⟨K₁.adjoint, by rwa [adjoint.norm_map], ?_⟩
  set γ : ℝ := (Real.sqrt (1 + r ^ 2))⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hγ_sq : γ ^ 2 = (1 + r ^ 2)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hα_γ : α₀⁻¹ * Real.sqrt (r⁻¹) = γ := by
    have hsq : (α₀⁻¹ * Real.sqrt (r⁻¹)) ^ 2 = γ ^ 2 := by
      rw [mul_pow, inv_pow, hα_sq, Real.sq_sqrt hrinv.le, hγ_sq]; field_simp [hr.ne']
    exact (sq_eq_sq₀ (by positivity) hγ_pos.le).mp hsq
  have hZ12 : Z₁ ∘L Z₂ = (α₀ : ℂ) • CFC.sqrt Y := by simpa only [Z₁, Z₂, comp_assoc] using hfac
  have hZ21 : Z₂.adjoint ∘L Z₁.adjoint = (α₀ : ℂ) • CFC.sqrt Y := by
    simpa only [adjoint_smul, Complex.star_def, Complex.conj_ofReal, hY_sa, adjoint_comp] using
      congrArg adjoint hZ12
  have hZ2_adj : Z₂.adjoint = W_m ∘L K₁.adjoint := by
    simpa only [adjoint_comp, hW_adj] using (congrArg adjoint hK₁_eq).symm
  rw [hZ2_adj] at hZ21
  have hscaled := congrArg (fun M ↦ (α₀⁻¹ : ℂ) • M) hZ21
  rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα.ne'), one_smul] at hscaled
  rw [← hscaled]
  ext z
  simp only [W_m, Z₁, comp_apply, smul_apply, smul_smul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, hα_γ]
  rfl

private lemma sqrt_r_sub_conj_r_add {r : ℝ} {D' : H →L[ℂ] H}
    (hD'le : 0 ≤ (r : ℂ) • (1 : H →L[ℂ] H) - D') :
    CFC.sqrt ((r : ℂ) • 1 - D') ∘L ((r : ℂ) • 1 + D') ∘L CFC.sqrt ((r : ℂ) • 1 - D') =
      ((r ^ 2 : ℝ) : ℂ) • 1 - D' ^ 2 := by
  have hcomm_D : Commute (CFC.sqrt ((r : ℂ) • 1 - D')) D' := by
    have h0 : Commute ((r : ℂ) • (1 : H →L[ℂ] H) - D') D' := by
      rw [Commute, SemiconjBy]; ext z
      simp only [mul_apply_eq_comp, sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
    exact Commute.cfcₙ_nnreal h0 NNReal.sqrt
  have hcomm_plus : CFC.sqrt ((r : ℂ) • 1 - D') ∘L ((r : ℂ) • 1 + D') =
      ((r : ℂ) • 1 + D') ∘L CFC.sqrt ((r : ℂ) • 1 - D') := by
    ext x; simp only [comp_apply, add_apply, smul_apply, one_apply_eq_self, map_add, map_smul]
    congr 1; exact DFunLike.congr_fun hcomm_D.eq x
  calc CFC.sqrt ((r : ℂ) • 1 - D') ∘L ((r : ℂ) • 1 + D') ∘L CFC.sqrt ((r : ℂ) • 1 - D')
      = (((r : ℂ) • 1 + D') ∘L CFC.sqrt ((r : ℂ) • 1 - D')) ∘L CFC.sqrt ((r : ℂ) • 1 - D') := by
        rw [← comp_assoc, hcomm_plus]
    _ = ((r : ℂ) • 1 + D') ∘L ((r : ℂ) • 1 - D') := by
        rw [comp_assoc, show CFC.sqrt ((r : ℂ) • 1 - D') ∘L CFC.sqrt ((r : ℂ) • 1 - D') =
          (r : ℂ) • 1 - D' from CFC.sqrt_mul_sqrt_self _ hD'le]
    _ = ((r ^ 2 : ℝ) : ℂ) • 1 - D' ^ 2 := by
        rw [← mul_def, add_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_assoc,
          mul_smul_comm, mul_one, one_mul, mul_one, ← Complex.ofReal_mul, ← sq, ← sq]
        abel

private lemma r_smul_one_sub_blockOp_ptwise
    {r γ : ℝ} (hγ_sq : γ ^ 2 = (1 + r ^ 2)⁻¹) {Y D' Z₁ K A' B' : H →L[ℂ] H} {σ : ℝ}
    (hσ : σ ^ 2 = 1) (h1D'sq : 0 ≤ 1 + D' ^ 2) (hD'le : 0 ≤ (r : ℂ) • (1 : H →L[ℂ] H) - D')
    (hK : ‖K‖ ≤ 1)
    (hsqrtY_fac : CFC.sqrt Y = (γ : ℂ) • (CFC.sqrt ((r : ℂ) • 1 - D') ∘L K ∘L Z₁.adjoint))
    (hcomm_sqrt : Commute (CFC.sqrt (1 + D' ^ 2)) (CFC.sqrt ((r : ℂ) • 1 - D')))
    (hA'_sub : (r : ℂ) • 1 - A' =
      Z₁ ∘L Z₁.adjoint - CFC.sqrt Y ∘L ((r : ℂ) • 1 + D') ∘L CFC.sqrt Y)
    (hB'_adj : B'.adjoint = (σ : ℂ) • (CFC.sqrt (1 + D' ^ 2) ∘L CFC.sqrt Y)) (u v : H) :
    0 ≤ RCLike.re ⟪u, ((r : ℂ) • 1 - A') u⟫_ℂ + 2 * RCLike.re ⟪(-B'.adjoint) u, v⟫_ℂ +
      RCLike.re ⟪v, ((r : ℂ) • 1 - D') v⟫_ℂ := by
  let S_1D : H →L[ℂ] H := CFC.sqrt (1 + D' ^ 2)
  let S_rD : H →L[ℂ] H := CFC.sqrt ((r : ℂ) • 1 - D')
  have hY_sa : (CFC.sqrt Y).adjoint = CFC.sqrt Y := adjoint_sqrt Y
  have hsq1_sa : S_1D.adjoint = S_1D := adjoint_sqrt (1 + D' ^ 2)
  have hsqrt_sa : S_rD.adjoint = S_rD := adjoint_sqrt ((r : ℂ) • 1 - D')
  let w₁ : H := Z₁.adjoint u; let Kw₁ : H := K w₁
  let w_left : H := ((σ * γ : ℝ) : ℂ) • (S_1D Kw₁)
  let w_right : H := S_rD v
  have hYu : CFC.sqrt Y u = (γ : ℂ) • S_rD Kw₁ := by rw [hsqrtY_fac]; rfl
  have hterm1_a : RCLike.re ⟪u, (Z₁ ∘L Z₁.adjoint) u⟫_ℂ = ‖w₁‖ ^ 2 := by
    rw [comp_apply, ← adjoint_inner_left, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hterm1_b : RCLike.re ⟪u, (CFC.sqrt Y ∘L ((r : ℂ) • 1 + D') ∘L CFC.sqrt Y) u⟫_ℂ =
      γ ^ 2 * (r ^ 2 * ‖Kw₁‖ ^ 2 - RCLike.re ⟪Kw₁, (D' ^ 2) Kw₁⟫_ℂ) := by
    rw [comp_apply, comp_apply, ← adjoint_inner_left (CFC.sqrt Y), hY_sa, hYu, inner_smul_left,
      map_smul, inner_smul_right, conj_ofReal_c, re_ofReal_mul_c, re_ofReal_mul_c,
      ← adjoint_inner_right S_rD, hsqrt_sa, ← comp_apply, ← comp_apply, comp_assoc]
    dsimp only [S_rD]
    rw [sqrt_r_sub_conj_r_add hD'le, sub_apply, smul_apply, one_apply_eq_self, inner_sub_right,
      inner_smul_right, map_sub, re_ofReal_mul_c, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    ring
  have hwleft_sq : ‖w_left‖ ^ 2 = γ ^ 2 * (‖Kw₁‖ ^ 2 + RCLike.re ⟪Kw₁, (D' ^ 2) Kw₁⟫_ℂ) := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    simp only [w_left, inner_smul_left, inner_smul_right, conj_ofReal_c, re_ofReal_mul_c]
    rw [← adjoint_inner_right S_1D, hsq1_sa, ← comp_apply,
      show S_1D ∘L S_1D = 1 + D' ^ 2 from CFC.sqrt_mul_sqrt_self _ h1D'sq,
      add_apply, one_apply_eq_self, inner_add_right, map_add,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      show σ * γ * (σ * γ * (‖Kw₁‖ ^ 2 + RCLike.re ⟪Kw₁, (D' ^ 2) Kw₁⟫_ℂ)) =
        σ ^ 2 * γ ^ 2 * (‖Kw₁‖ ^ 2 + RCLike.re ⟪Kw₁, (D' ^ 2) Kw₁⟫_ℂ) by ring, hσ, one_mul]
  have hterm1 : RCLike.re ⟪u, ((r : ℂ) • 1 - A') u⟫_ℂ =
      (‖w₁‖ ^ 2 - ‖Kw₁‖ ^ 2) + ‖w_left‖ ^ 2 := by
    rw [hA'_sub, sub_apply, inner_sub_right, map_sub, hterm1_a, hterm1_b, hwleft_sq]
    have hsum1 : γ ^ 2 * r ^ 2 + γ ^ 2 = 1 := by
      rw [show γ ^ 2 * r ^ 2 + γ ^ 2 = γ ^ 2 * (1 + r ^ 2) by ring, hγ_sq,
        inv_mul_cancel₀ (by positivity)]
    nlinarith
  have hterm2 : RCLike.re ⟪(-B'.adjoint) u, v⟫_ℂ = -RCLike.re ⟪w_left, w_right⟫_ℂ := by
    have hBu : B'.adjoint u = S_rD w_left := by
      rw [hB'_adj, smul_apply, comp_apply, hYu, map_smul, smul_smul, ← Complex.ofReal_mul]
      change ((σ * γ : ℝ) : ℂ) • (CFC.sqrt (1 + D' ^ 2) * CFC.sqrt ((r : ℂ) • 1 - D')) Kw₁ = _
      rw [hcomm_sqrt.eq, mul_def]; simp only [w_left, S_1D, S_rD, comp_apply, map_smul]
    rw [neg_apply, inner_neg_left, map_neg, hBu, ← adjoint_inner_right S_rD, hsqrt_sa]
  have hterm3 : RCLike.re ⟪v, ((r : ℂ) • 1 - D') v⟫_ℂ = ‖w_right‖ ^ 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), ← adjoint_inner_right S_rD, hsqrt_sa,
      ← comp_apply, show S_rD ∘L S_rD = (r : ℂ) • 1 - D' from CFC.sqrt_mul_sqrt_self _ hD'le]
  have hwK : 0 ≤ ‖w₁‖ ^ 2 - ‖Kw₁‖ ^ 2 := by
    have hle : ‖Kw₁‖ ≤ ‖w₁‖ := (K.le_opNorm w₁).trans (mul_le_of_le_one_left (norm_nonneg _) hK)
    nlinarith [norm_nonneg Kw₁, norm_nonneg w₁]
  have hdiff_sq : 0 ≤ ‖w_left‖ ^ 2 - 2 * RCLike.re ⟪w_left, w_right⟫_ℂ + ‖w_right‖ ^ 2 := by
    have heq : ‖w_left - w_right‖ ^ 2 =
        ‖w_left‖ ^ 2 - 2 * RCLike.re ⟪w_left, w_right⟫_ℂ + ‖w_right‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_sub_left, inner_sub_right,
        inner_sub_right, map_sub, map_sub, map_sub,
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
        inner_re_symm (x := w_right) (y := w_left)]; ring
    rw [← heq]; exact sq_nonneg _
  rw [hterm1, hterm2, hterm3]; linarith

private lemma r_smul_one_sub_blockOp_nonneg
    {r α₀ : ℝ} (hr : 0 < r) (hα : 0 < α₀) (hα_sq : α₀ ^ 2 = (1 + r ^ 2) / r)
    {Y R_sqrt Xhat' X' D' F : H →L[ℂ] H} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hY : 0 ≤ Y) (hR_sa : IsSelfAdjoint R_sqrt) (hR_sq : R_sqrt ∘L R_sqrt = (r : ℂ) • (1 + Y))
    (hXhat1 : 0 ≤ 1 - Xhat') (hXhat2 : 0 ≤ 1 + Xhat')
    (hfac : R_sqrt ∘L CFC.sqrt (1 - Xhat') ∘L CFC.sqrt (1 + Xhat') ∘L F.adjoint =
      (α₀ : ℂ) • CFC.sqrt Y)
    (hX'sa : IsSelfAdjoint X') (hRX : R_sqrt ∘L Xhat' ∘L R_sqrt = X')
    (hD'sa : IsSelfAdjoint D') (hD'eq : D' = (-r : ℂ) • (F ∘L Xhat' ∘L F.adjoint))
    (hD'le : 0 ≤ (r : ℂ) • (1 : H →L[ℂ] H) - D') (hF : ‖F‖ ≤ 1) :
    let A' := X' + CFC.sqrt Y ∘L D' ∘L CFC.sqrt Y
    let B' := (σ : ℂ) • (CFC.sqrt Y ∘L CFC.sqrt (1 + D' ^ 2))
    0 ≤ (r : ℂ) • (1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) -
      blockOp A' B' B'.adjoint D' := by
  intro A' B'
  have hY_sa : (CFC.sqrt Y).adjoint = CFC.sqrt Y := adjoint_sqrt Y
  have h1D'sq : 0 ≤ 1 + D' ^ 2 := add_nonneg zero_le_one (sq_nonneg_of_isSelfAdjoint hD'sa)
  have hB'_adj : B'.adjoint = (σ : ℂ) • (CFC.sqrt (1 + D' ^ 2) ∘L CFC.sqrt Y) := by
    rw [show B' = (σ : ℂ) • (CFC.sqrt Y ∘L CFC.sqrt (1 + D' ^ 2)) from rfl, adjoint_smul,
      Complex.star_def, Complex.conj_ofReal, adjoint_comp, adjoint_sqrt (1 + D' ^ 2), hY_sa]
  have hA'_sa : IsSelfAdjoint A' := by
    rw [isSelfAdjoint_iff', map_add, hX'sa.adjoint_eq, adjoint_comp, adjoint_comp, hY_sa,
      hD'sa.adjoint_eq, comp_assoc]
  have hblk_sa : IsSelfAdjoint ((r : ℂ) • 1 - blockOp A' B' B'.adjoint D') := by
    have h2 : IsSelfAdjoint (blockOp A' B' B'.adjoint D') :=
      isSelfAdjoint_blockOp_iff.mpr ⟨hA'_sa, hD'sa, (adjoint_adjoint B').symm⟩
    rw [isSelfAdjoint_iff', map_sub, adjoint_smul, Complex.star_def, Complex.conj_ofReal,
      adjoint_one, h2.adjoint_eq]
  obtain ⟨K, hK, hsqrtY_fac⟩ := r_smul_one_sub_blockOp_factor hr hα hα_sq hXhat2 hfac hD'eq hD'le hF
  let Z₁ : H →L[ℂ] H := R_sqrt ∘L CFC.sqrt (1 - Xhat')
  have hZ1Z1 : Z₁ ∘L Z₁.adjoint = (r : ℂ) • (1 + Y) - X' := by
    have hZ1_adj : Z₁.adjoint = CFC.sqrt (1 - Xhat') ∘L R_sqrt := by
      rw [show Z₁ = R_sqrt ∘L CFC.sqrt (1 - Xhat') from rfl, adjoint_comp,
        adjoint_sqrt (1 - Xhat'), hR_sa.adjoint_eq]
    calc Z₁ ∘L Z₁.adjoint
        = R_sqrt ∘L (CFC.sqrt (1 - Xhat') ∘L CFC.sqrt (1 - Xhat')) ∘L R_sqrt := by
          simp only [Z₁, hZ1_adj, comp_assoc]
      _ = R_sqrt ∘L (1 - Xhat') ∘L R_sqrt := by
          rw [show CFC.sqrt (1 - Xhat') ∘L CFC.sqrt (1 - Xhat') = 1 - Xhat' from
            CFC.sqrt_mul_sqrt_self _ hXhat1]
      _ = R_sqrt ∘L R_sqrt - R_sqrt ∘L Xhat' ∘L R_sqrt := by
          ext z; simp only [comp_apply, sub_apply, one_apply_eq_self, map_sub]
      _ = (r : ℂ) • (1 + Y) - X' := by rw [hR_sq, hRX]
  have hcomm_sqrt : Commute (CFC.sqrt (1 + D' ^ 2)) (CFC.sqrt ((r : ℂ) • 1 - D')) := by
    have h0 : Commute (1 + D' ^ 2) ((r : ℂ) • (1 : H →L[ℂ] H) - D') := by
      rw [Commute, SemiconjBy]; ext z
      simp only [mul_apply_eq_comp, add_apply, sub_apply, one_apply_eq_self, smul_apply,
        pow_two, map_add, map_sub, map_smul]; module
    exact (Commute.cfcₙ_nnreal (Commute.cfcₙ_nnreal h0 NNReal.sqrt).symm NNReal.sqrt).symm
  have hA'_sub : (r : ℂ) • 1 - A' =
      Z₁ ∘L Z₁.adjoint - CFC.sqrt Y ∘L ((r : ℂ) • 1 + D') ∘L CFC.sqrt Y := by
    have hY_sub : CFC.sqrt Y ∘L ((r : ℂ) • 1 + D') ∘L CFC.sqrt Y =
        (r : ℂ) • Y + CFC.sqrt Y ∘L D' ∘L CFC.sqrt Y := by
      have hYY : CFC.sqrt Y ∘L CFC.sqrt Y = Y := CFC.sqrt_mul_sqrt_self Y hY
      ext x; simp only [comp_apply, add_apply, smul_apply, one_apply_eq_self, map_add, map_smul]
      rw [← comp_apply (CFC.sqrt Y) (CFC.sqrt Y), hYY]
    rw [hZ1Z1, hY_sub]; ext x
    simp only [A', sub_apply, add_apply, smul_apply, one_apply_eq_self, smul_add]; module
  have hγ_sq : ((Real.sqrt (1 + r ^ 2))⁻¹) ^ 2 = (1 + r ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
  have hsqrtY_fac' : CFC.sqrt Y = (((Real.sqrt (1 + r ^ 2))⁻¹ : ℝ) : ℂ) •
      (CFC.sqrt ((r : ℂ) • 1 - D') ∘L K ∘L Z₁.adjoint) := by
    rw [Complex.ofReal_inv]; exact hsqrtY_fac
  have hblk_rw : (r : ℂ) • (1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) -
      blockOp A' B' B'.adjoint D' =
      blockOp ((r : ℂ) • 1 - A') ((-B'.adjoint).adjoint) (-B'.adjoint) ((r : ℂ) • 1 - D') := by
    rw [← blockOp_one, ← blockOp_smul, smul_zero, ← blockOp_sub, zero_sub, zero_sub]
    congr 2; rw [map_neg, adjoint_adjoint]
  refine nonneg_of_forall_re_inner hblk_sa fun z ↦ ?_
  rw [hblk_rw, re_inner_blockOp_adjoint_self]
  exact r_smul_one_sub_blockOp_ptwise hγ_sq hσ h1D'sq hD'le hK hsqrtY_fac' hcomm_sqrt
    hA'_sub hB'_adj z.fst z.snd

private lemma cayley_dilation_entry
    {T R₀ X Y D B : H →L[ℂ] H}
    (hR0_1T : R₀ ∘L (1 + T) = 1) (hST_eq : cayleyS T R₀ = X + Complex.I • Y)
    (hY : 0 ≤ Y) (hD_sa : IsSelfAdjoint D)
    (hB_def : B = CFC.sqrt Y ∘L CFC.sqrt (1 + D ^ 2))
    {W₀ U : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)}
    (hU_def : U = -1 + (2 : ℂ) • W₀)
    (hWN : W₀ ∘L (1 - Complex.I •
      blockOp (X + CFC.sqrt Y ∘L D ∘L CFC.sqrt Y) B B.adjoint D) = 1) :
    (WithLp.inlL 2 ℂ H H).adjoint ∘L U ∘L (WithLp.inlL 2 ℂ H H) = T := by
  let A := X + CFC.sqrt Y ∘L D ∘L CFC.sqrt Y
  let S_U : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp A B B.adjoint D
  let N : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := 1 - Complex.I • S_U
  have h1Dsq : 0 ≤ 1 + D ^ 2 := add_nonneg zero_le_one (sq_nonneg_of_isSelfAdjoint hD_sa)
  have hY_sa : (CFC.sqrt Y).adjoint = CFC.sqrt Y := adjoint_sqrt Y
  have huD := isUnit_one_sub_I_smul_of_isSelfAdjoint hD_sa
  let D_res : H →L[ℂ] H := (↑huD.unit⁻¹ : H →L[ℂ] H)
  have h1ID_Dres : (1 - Complex.I • D) ∘L D_res = 1 := by rw [← mul_def]; exact huD.unit.mul_inv
  have h1ID_Dres_mul : (1 - Complex.I • D) * D_res = 1 := huD.unit.mul_inv
  have hDres_1ID_mul : D_res * (1 - Complex.I • D) = 1 := huD.unit.inv_mul
  have hcomm_Dres : Commute (1 + D ^ 2) D_res := by
    have hcomm1 : Commute (1 + D ^ 2) (1 - Complex.I • D) := by
      rw [Commute, SemiconjBy]; ext z
      simp only [mul_apply_eq_comp, add_apply, sub_apply, one_apply_eq_self, smul_apply,
        pow_two, map_add, map_sub, map_smul]; module
    calc (1 + D ^ 2) * D_res
        = D_res * (1 - Complex.I • D) * (1 + D ^ 2) * D_res := by rw [hDres_1ID_mul, one_mul]
      _ = D_res * ((1 + D ^ 2) * (1 - Complex.I • D)) * D_res := by
          simp only [mul_assoc, hcomm1.symm.eq]
      _ = D_res * (1 + D ^ 2) := by simp only [mul_assoc, h1ID_Dres_mul, mul_one]
  have hcomm_sqrt_Dres : Commute (CFC.sqrt (1 + D ^ 2)) D_res :=
    Commute.cfcₙ_nnreal hcomm_Dres NNReal.sqrt
  have h1Dsq_prod : 1 + D ^ 2 = (1 + Complex.I • D) ∘L (1 - Complex.I • D) := by
    rw [← mul_def]
    calc 1 + D ^ 2
        = 1 + Complex.I • D - (Complex.I • D + (-1 : ℂ) • D ^ 2) := by module
      _ = (1 + Complex.I • D) - Complex.I • (D + Complex.I • D ^ 2) := by
          rw [smul_add, smul_smul, Complex.I_mul_I]
      _ = (1 + Complex.I • D) * (1 - Complex.I • D) := by
          rw [mul_sub, mul_one, mul_smul_comm, add_mul, one_mul, smul_mul_assoc, sq]
  have hB_inv_B : B ∘L D_res ∘L B.adjoint = CFC.sqrt Y ∘L (1 + Complex.I • D) ∘L CFC.sqrt Y := by
    have hB_adj : B.adjoint = CFC.sqrt (1 + D ^ 2) ∘L CFC.sqrt Y := by
      rw [hB_def, adjoint_comp, adjoint_sqrt (1 + D ^ 2), hY_sa]
    have hcomm_dr : D_res ∘L CFC.sqrt (1 + D ^ 2) = CFC.sqrt (1 + D ^ 2) ∘L D_res :=
      hcomm_sqrt_Dres.symm.eq
    calc B ∘L D_res ∘L B.adjoint
        = CFC.sqrt Y ∘L (CFC.sqrt (1 + D ^ 2) ∘L (D_res ∘L CFC.sqrt (1 + D ^ 2))) ∘L
            CFC.sqrt Y := by rw [hB_adj, hB_def]; simp only [comp_assoc]
      _ = CFC.sqrt Y ∘L ((CFC.sqrt (1 + D ^ 2) ∘L CFC.sqrt (1 + D ^ 2)) ∘L D_res) ∘L
            CFC.sqrt Y := by rw [hcomm_dr]; simp only [comp_assoc]
      _ = CFC.sqrt Y ∘L ((1 + D ^ 2) ∘L D_res) ∘L CFC.sqrt Y := by
          rw [show CFC.sqrt (1 + D ^ 2) ∘L CFC.sqrt (1 + D ^ 2) = 1 + D ^ 2 from
            CFC.sqrt_mul_sqrt_self _ h1Dsq]
      _ = CFC.sqrt Y ∘L (1 + Complex.I • D) ∘L CFC.sqrt Y := by
          rw [h1Dsq_prod]; simp only [comp_assoc, h1ID_Dres, comp_one]
  have hkey : 1 - Complex.I • A + B ∘L D_res ∘L B.adjoint = 1 - Complex.I • cayleyS T R₀ := by
    rw [hB_inv_B]
    have hmid1 : CFC.sqrt Y ∘L (1 + Complex.I • D) ∘L CFC.sqrt Y =
        Y + Complex.I • (CFC.sqrt Y ∘L D ∘L CFC.sqrt Y) := by
      have hYY : CFC.sqrt Y ∘L CFC.sqrt Y = Y := CFC.sqrt_mul_sqrt_self Y hY
      ext z; simp only [comp_apply, add_apply, smul_apply, one_apply_eq_self, map_add, map_smul]
      rw [← comp_apply (CFC.sqrt Y) (CFC.sqrt Y), hYY]
    rw [hmid1, hST_eq]; ext z
    simp only [A, sub_apply, add_apply, smul_apply, one_apply_eq_self, smul_add, smul_smul,
      Complex.I_mul_I]; module
  have hST_y1 : (1 - Complex.I • cayleyS T R₀) ∘L (1 + T) = (2 : ℂ) • 1 := by
    have hIST : Complex.I • cayleyS T R₀ = -((1 - T) ∘L R₀) := by
      ext z; simp only [cayleyS, neg_apply, comp_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [hIST, sub_neg_eq_add]
    calc (1 + (1 - T) ∘L R₀) ∘L (1 + T)
        = (1 + T) + ((1 - T) ∘L R₀) ∘L (1 + T) := by
          ext z; simp only [comp_apply, add_apply, one_apply_eq_self]
      _ = (1 + T) + (1 - T) := by rw [comp_assoc, hR0_1T, comp_one]
      _ = (2 : ℂ) • 1 := by
          ext z; simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]; module
  ext x
  let y₁ : H := (1 / 2 : ℂ) • (1 + T) x
  let y₂ : H := Complex.I • D_res (B.adjoint y₁)
  let yvec : WithLp 2 (H × H) := WithLp.toLp 2 (y₁, y₂)
  have hNy : N yvec = WithLp.toLp 2 (x, 0) := by
    refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_
    · change (N yvec).fst = x
      have hfst : (N yvec).fst = (1 - Complex.I • A) y₁ + (-Complex.I) • B y₂ := by
        simp only [N, S_U, yvec, sub_apply, one_apply_eq_self, smul_apply, blockOp_apply,
          WithLp.sub_fst, WithLp.smul_fst, WithLp.toLp_fst, WithLp.toLp_snd]
        module
      have hBy2 : (-Complex.I) • B y₂ = (B ∘L D_res ∘L B.adjoint) y₁ := by
        simp only [y₂, map_smul, comp_apply, smul_smul]
        rw [show (-Complex.I) * Complex.I = 1 by
          calc (-Complex.I) * Complex.I = -(Complex.I * Complex.I) := by ring
            _ = 1 := by rw [Complex.I_mul_I]; ring, one_smul]
      rw [hfst, hBy2, ← add_apply (1 - Complex.I • A) (B ∘L D_res ∘L B.adjoint) y₁, hkey]
      calc (1 - Complex.I • cayleyS T R₀) ((1 / 2 : ℂ) • (1 + T) x)
          = (1 / 2 : ℂ) • ((1 - Complex.I • cayleyS T R₀) ((1 + T) x)) := by rw [map_smul]
        _ = (1 / 2 : ℂ) • (((1 - Complex.I • cayleyS T R₀) ∘L (1 + T)) x) := rfl
        _ = (1 / 2 : ℂ) • ((2 : ℂ) • (1 : H →L[ℂ] H) x) := by rw [hST_y1]; rfl
        _ = x := by rw [one_apply_eq_self, smul_smul]; norm_num
    · change (N yvec).snd = 0
      have hsnd : (N yvec).snd = (-Complex.I) • B.adjoint y₁ + (1 - Complex.I • D) y₂ := by
        simp only [N, S_U, yvec, sub_apply, one_apply_eq_self, smul_apply, blockOp_apply,
          WithLp.sub_snd, WithLp.smul_snd, WithLp.toLp_fst, WithLp.toLp_snd]
        module
      have hDr : (1 - Complex.I • D) y₂ = Complex.I • B.adjoint y₁ := by
        simp only [y₂, map_smul]
        rw [← comp_apply (1 - Complex.I • D) D_res, h1ID_Dres, one_apply_eq_self]
      rw [hsnd, hDr, neg_smul, neg_add_cancel]
  have hWx : W₀ (WithLp.toLp 2 (x, 0)) = yvec := by
    calc W₀ (WithLp.toLp 2 (x, 0)) = W₀ (N yvec) := by rw [hNy]
      _ = (W₀ ∘L N) yvec := rfl
      _ = yvec := by rw [hWN, one_apply_eq_self]
  rw [WithLp.adjoint_inlL, comp_apply, comp_apply, WithLp.inlL_apply, WithLp.fstL_apply]
  have hU_apply : U (WithLp.toLp 2 (x, 0)) = -WithLp.toLp 2 (x, 0) + (2 : ℂ) • yvec := by
    rw [hU_def, add_apply, neg_apply, one_apply_eq_self, smul_apply, hWx]
  rw [hU_apply]
  simp only [WithLp.add_fst, WithLp.neg_fst, WithLp.toLp_fst, WithLp.smul_fst, yvec, y₁,
    add_apply, one_apply_eq_self, smul_add]
  module

private lemma dilation_strict (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1)
    {c : ℝ} (hc1 : -1 < c) (hc2 : c < 1)
    (hRe : (c : ℂ) • (1 : H →L[ℂ] H) ≤ (1 / 2 : ℝ) • (T + T.adjoint)) :
    ∃ U : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H),
      U ∈ unitary (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∧
      (c : ℂ) • (1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ≤
        (1 / 2 : ℝ) • (U + U.adjoint) ∧
      (WithLp.inlL 2 ℂ H H).adjoint ∘L U ∘L (WithLp.inlL 2 ℂ H H) = T := by
  have hc1_pos : 0 < 1 + c := by linarith
  have hc2_pos : 0 < 1 - c := by linarith
  let r : ℝ := Real.sqrt ((1 - c) / (1 + c))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hc2_pos hc1_pos)
  have hr_sq : r ^ 2 = (1 - c) / (1 + c) := Real.sq_sqrt (div_nonneg hc2_pos.le hc1_pos.le)
  let α₀ : ℝ := Real.sqrt ((1 + r ^ 2) / r)
  have hα_pos : 0 < α₀ := Real.sqrt_pos.mpr (div_pos (by positivity) hr_pos)
  have hα_sq : α₀ ^ 2 = (1 + r ^ 2) / r := Real.sq_sqrt (by positivity)
  have hu0_unit : IsUnit (1 + T) := isUnit_one_add_of_re_ge T hc1 hRe
  let R₀ : H →L[ℂ] H := (↑hu0_unit.unit⁻¹ : H →L[ℂ] H)
  have h1T_R0 : (1 + T) ∘L R₀ = 1 := by rw [← mul_def]; exact hu0_unit.unit.mul_inv
  have hR0_1T : R₀ ∘L (1 + T) = 1 := by rw [← mul_def]; exact hu0_unit.unit.inv_mul
  let X := cayleyX T R₀; let Y := cayleyY T R₀
  obtain ⟨hX_sa, hY_sa, hST_eq, hY_id, hX_id, h1Y_id⟩ := cayley_identities T R₀ hR0_1T
  have hY_nonneg : 0 ≤ Y := by
    have hTT : 0 ≤ 1 - T.adjoint ∘L T :=
      sub_nonneg.mpr (((contraction_blockOp_tfae T).out 1 2).mp hT)
    exact conj_one_add_nonneg h1T_R0 hY_sa fun u ↦ by
      rw [hY_id]; exact (nonneg_iff_isPositive.mp hTT).re_inner_nonneg_right u
  let R : H →L[ℂ] H := (r : ℂ) • (1 + Y)
  have hR_sa : IsSelfAdjoint R := by
    rw [IsSelfAdjoint, star_smul, star_add, star_one, star_eq_adjoint, hY_sa.adjoint_eq,
      Complex.star_def, Complex.conj_ofReal]
  have hR_sp : IsStrictlyPositive R := by
    refine isStrictlyPositive_iff_exists_coercive.mpr ⟨hR_sa, r, hr_pos, fun z ↦ ?_⟩
    have hYz : 0 ≤ RCLike.re ⟪z, Y z⟫_ℂ :=
      (nonneg_iff_isPositive.mp hY_nonneg).re_inner_nonneg_right z
    rw [smul_apply, add_apply, one_apply_eq_self, inner_smul_right, inner_add_right,
      re_ofReal_mul_c, map_add, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    nlinarith
  let R_sqrt := CFC.sqrt R
  have hR_sqrt_sp : IsStrictlyPositive R_sqrt :=
    (CStarAlgebra.isStrictlyPositive_iff_isStrictlyPositive_sqrt_and_eq_sqrt_mul_sqrt.mp hR_sp).1
  have hR_sq : R_sqrt ∘L R_sqrt = R := CFC.sqrt_mul_sqrt_self R hR_sp.nonneg
  have hR_sqrt_sa : IsSelfAdjoint R_sqrt := hR_sqrt_sp.isSelfAdjoint
  let R_nhalf : H →L[ℂ] H := (↑hR_sqrt_sp.isUnit.unit⁻¹ : H →L[ℂ] H)
  have hRs_Rn : R_sqrt ∘L R_nhalf = 1 := by rw [← mul_def]; exact hR_sqrt_sp.isUnit.unit.mul_inv
  have hRn_Rs : R_nhalf ∘L R_sqrt = 1 := by rw [← mul_def]; exact hR_sqrt_sp.isUnit.unit.inv_mul
  have hR_nhalf_sa : IsSelfAdjoint R_nhalf :=
    (_root_.Units.isStrictlyPositive_inv hR_sqrt_sp).isSelfAdjoint
  let R_inv : H →L[ℂ] H := R_nhalf ∘L R_nhalf
  have hR_inv_sa : IsSelfAdjoint R_inv := by
    rw [isSelfAdjoint_iff', adjoint_comp, hR_nhalf_sa.adjoint_eq]
  have hR_Rinv : R ∘L R_inv = 1 := by
    calc R ∘L R_inv = (R_sqrt ∘L R_sqrt) ∘L (R_nhalf ∘L R_nhalf) := by rw [hR_sq]
      _ = R_sqrt ∘L (R_sqrt ∘L R_nhalf) ∘L R_nhalf := by simp only [comp_assoc]
      _ = 1 := by rw [hRs_Rn, one_comp, hRs_Rn]
  obtain ⟨hXhat_sa, h1_sub_Xhat, h1_add_Xhat, h1_sub_Xhat_sq, hRX_conj⟩ :=
    xhat_bounds T R₀ X Y R R_sqrt R_nhalf hT hc1 hc2 rfl hRe h1T_R0 hX_sa hX_id h1Y_id rfl
      hR_sa hR_sq hRn_Rs hRs_Rn hR_nhalf_sa
  let Xhat : H →L[ℂ] H := R_nhalf ∘L X ∘L R_nhalf
  have h2nd_order : (((1 + r ^ 2) / r : ℝ) : ℂ) • Y ≤ R - X ∘L R_inv ∘L X :=
    second_order_bound T R₀ X Y R R_inv hc1 hc2 rfl hr_pos hRe h1T_R0 hX_sa hY_sa hY_id hX_id
      h1Y_id rfl hR_sa hR_inv_sa hR_Rinv
  obtain ⟨F, hF_norm, hfac1, hfac2, hrD_sub, hrD_add⟩ :=
    first_douglas_factor hr_pos hα_sq hY_nonneg hR_sq hR_sqrt_sa hRs_Rn hRn_Rs rfl rfl
      h1_sub_Xhat h1_add_Xhat h1_sub_Xhat_sq h2nd_order
  let D : H →L[ℂ] H := (-r : ℂ) • (F ∘L Xhat ∘L F.adjoint)
  have hD_sa : IsSelfAdjoint D := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, map_neg, Complex.conj_ofReal, star_eq_adjoint,
      adjoint_comp, adjoint_comp, adjoint_adjoint, hXhat_sa.adjoint_eq, comp_assoc]
  let B : H →L[ℂ] H := CFC.sqrt Y ∘L CFC.sqrt (1 + D ^ 2)
  let A : H →L[ℂ] H := X + CFC.sqrt Y ∘L D ∘L CFC.sqrt Y
  let S_U : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) := blockOp A B B.adjoint D
  have hA_sa : IsSelfAdjoint A := by
    rw [isSelfAdjoint_iff', map_add, hX_sa.adjoint_eq, adjoint_comp, adjoint_comp,
      adjoint_sqrt Y, hD_sa.adjoint_eq, comp_assoc]
  have hSU_sa : IsSelfAdjoint S_U :=
    isSelfAdjoint_blockOp_iff.mpr ⟨hA_sa, hD_sa, (adjoint_adjoint B).symm⟩
  have hSU_le : 0 ≤ (r : ℂ) • (1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) - S_U := by
    have h := r_smul_one_sub_blockOp_nonneg hr_pos hα_pos hα_sq (σ := 1) (one_pow 2) hY_nonneg
      hR_sqrt_sa hR_sq h1_sub_Xhat h1_add_Xhat hfac1 hX_sa hRX_conj hD_sa rfl hrD_sub hF_norm
    simpa only [Complex.ofReal_one, one_smul] using h
  have hSU_ge : 0 ≤ (r : ℂ) • (1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) + S_U := by
    have hfac2' : R_sqrt ∘L CFC.sqrt (1 - (-Xhat)) ∘L CFC.sqrt (1 + (-Xhat)) ∘L F.adjoint =
        (α₀ : ℂ) • CFC.sqrt Y := by
      simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using hfac2
    have hRX_neg : R_sqrt ∘L (-Xhat) ∘L R_sqrt = -X := by
      rw [neg_comp, comp_neg, hRX_conj]
    have hD_neg_eq : -D = (-r : ℂ) • (F ∘L (-Xhat) ∘L F.adjoint) := by
      ext z; simp only [D, neg_apply, smul_apply, comp_apply, map_neg, smul_neg]
    have h := r_smul_one_sub_blockOp_nonneg hr_pos hα_pos hα_sq (σ := -1) (by norm_num)
      hY_nonneg hR_sqrt_sa hR_sq (by simpa only [sub_neg_eq_add] using h1_add_Xhat)
      (by simpa only [← sub_eq_add_neg] using h1_sub_Xhat) hfac2' hX_sa.neg hRX_neg hD_sa.neg
      hD_neg_eq (by simpa only [sub_neg_eq_add] using hrD_add) hF_norm
    simp only [Complex.ofReal_neg, Complex.ofReal_one] at h
    have hblk_neg : blockOp (-X + CFC.sqrt Y ∘L (-D) ∘L CFC.sqrt Y)
        ((-1 : ℂ) • (CFC.sqrt Y ∘L CFC.sqrt (1 + (-D) ^ 2)))
        ((-1 : ℂ) • (CFC.sqrt Y ∘L CFC.sqrt (1 + (-D) ^ 2))).adjoint (-D) = -S_U := by
      rw [← blockOp_neg]
      congr 1
      · simp only [A, comp_neg, neg_comp, neg_add_rev]; abel
      · simp only [B, neg_sq, neg_one_smul]
      · simp only [B, neg_sq, neg_one_smul, map_neg]
    rw [hblk_neg, sub_neg_eq_add] at h
    exact h
  have hSU_sq : S_U ^ 2 ≤ ((r ^ 2 : ℝ) : ℂ) • (1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) :=
    sq_le_sq_smul_one_of_bounds hSU_sa hSU_le hSU_ge
  obtain ⟨hU_unit, hU_re, _, hWN⟩ := cayley_unitary_of_isSelfAdjoint hSU_sa hc1_pos hr_sq hSU_sq
  exact ⟨_, hU_unit, hU_re, cayley_dilation_entry hR0_1T hST_eq hY_nonneg hD_sa rfl rfl hWN⟩

end StrictCase

/-- **Choi–Li Constrained Unitary Dilation (`[CL, Theorem 2.1, p. 437]`)**:
Every contraction `T : H →L[ℂ] H` satisfying `Re T ≥ c I` for `c ∈ [-1, 1]` admits a unitary
dilation `U` on `H ⊕ H` (`WithLp 2 (H × H)`) with `Re U ≥ c I` and `V† ∘L U ∘L V = T`, where
`V = WithLp.inlL 2 ℂ H H` is the canonical isometric embedding `x ↦ (x, 0)`. -/
theorem exists_unitary_dilation_re_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1)
    (hRe : (c : ℂ) • (1 : H →L[ℂ] H) ≤ (1 / 2 : ℝ) • (T + T.adjoint)) :
    ∃ U : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H),
      U ∈ unitary (WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ∧
      (c : ℂ) • (1 : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H)) ≤
        (1 / 2 : ℝ) • (U + U.adjoint) ∧
      (WithLp.inlL 2 ℂ H H).adjoint ∘L U ∘L (WithLp.inlL 2 ℂ H H) = T := by
  rcases eq_or_lt_of_le hc1 with rfl | hc1'
  · exact dilation_c_neg_one T hT
  · rcases eq_or_lt_of_le hc2 with rfl | hc2'
    · exact dilation_c_one T hT hRe
    · exact dilation_strict T hT hc1' hc2' hRe

end Papers.arxiv_2610_04608
