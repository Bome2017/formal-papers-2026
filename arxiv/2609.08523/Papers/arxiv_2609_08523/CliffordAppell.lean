module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Aceto, Pietro Antonio Grassi, Helmuth
   Robert Malonek, "Arithmetic triangular structures in the transfer-matrix of finite
   Kronig-Penney models", arXiv:2609.08523 (v1), https://arxiv.org/abs/2609.08523v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.CauchyRiemann
public import PaperLib.Analysis.HarmonicAnalysis.CliffordAnalysis.Dirac
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2609_08523.TriangularArrays
public import TauCeti.Topology.Algebra.CliffordAlgebra.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.CliffordAlgebra.Star
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clifford Algebras, Paravectors, and Hypercomplex Appell Polynomials (Appendices A–B)

This module formalizes the Clifford-algebraic and hypercomplex polynomial results of Appendices A
and B of Aceto–Grassi–Malonek (`arXiv:2609.08523v1`) on the canonical Clifford-analysis carriers
`CliffordAlgebra (TauCeti.realCliffordForm 0 m)`, `CliffordAlgebra.paravector`, `star`,
`EuclideanSpace ℝ (Fin (m + 1))`, `CliffordAlgebra.leftCauchyRiemann`,
`CliffordAlgebra.IsLeftMonogenicOn`, and `CliffordAlgebra.conjLeftCauchyRiemann`:

* Orthonormal Clifford generators `e_i = CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1)`
  satisfying `e_i^2 = -1` and `e_i e_j = -e_j e_i` for `i ≠ j` (Appendix A, Eq. 21).
* The paravector subspace `paravectorSubspace m = span_ℝ {1, e_1, ..., e_m}` (Appendix A, Eq. 22),
  commutativity `Commute x (star x)` and norm-squared identity `x * star x = ‖x‖^2` (Appendix A,
  lines 642–648), and the unital `ℝ`-algebra isomorphism `cliffordZeroOneAlgEquivComplex`
  identifying `CliffordAlgebra (TauCeti.realCliffordForm 0 1) ≃ₐ[ℝ] ℂ` (Appendix A, Eq. 651).
* The hypercomplex generalized Appell polynomials
  `hypercomplexAppellPoly m k z = ∑_{s=0}^k T_s^k(m) z^{k-s} (star z)^s` (Appendix A, Eq. 23),
  the three Appell properties (`hypercomplexAppellPoly_zero`, `hypercomplexAppellPoly_homog`,
  left monogenicity `leftCauchyRiemann_hypercomplexAppellPoly` /
  `isLeftMonogenicOn_hypercomplexAppellPoly`, and conjugate Cauchy–Riemann differentiation
  `conjLeftCauchyRiemann_hypercomplexAppellPoly`), and their real-axis and complex restrictions
  (`hypercomplexAppellPoly_real_axis`, `hypercomplexAppellPoly_complex`, Appendix B, Eqs. 27, 814,
  829).
-/

namespace Papers.arxiv_2609_08523

open PaperLib

public section

section CliffordParavectors

/-- Each standard basis 1-vector `e_i = CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1)` in
`CliffordAlgebra (TauCeti.realCliffordForm 0 m)` satisfies `e_i^2 = -1` (Appendix A, Eq. 21). -/
theorem cliffordGen_sq (m : ℕ) (i : Fin m) :
    CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1) *
      CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1) = -1 :=
  CliffordAlgebra.euclidVec_single_mul_self m i

/-- Distinct standard basis 1-vectors `e_i, e_j` anti-commute: `e_i e_j = -e_j e_i` (Appendix A,
Eq. 21). -/
theorem cliffordGen_anticomm {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1) *
      CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) =
    -(CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) *
      CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1)) :=
  CliffordAlgebra.euclidVec_single_mul_swap hij

/-- The paravector subspace `𝒜_m := span_ℝ {1, e_1, ..., e_m} ⊂ 𝓒ℓ_{0,m}` (Appendix A, Eq. 22). -/
noncomputable def paravectorSubspace (m : ℕ) :
    Submodule ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 m)) :=
  Submodule.span ℝ
    (insert (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m))
      (Set.range fun i : Fin m ↦ CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1)))

/-- Every canonical paravector `CliffordAlgebra.paravector m x` (`x ∈ ℝ^{m+1}`) belongs to `𝒜_m`
(Appendix A, Eq. 22). -/
theorem paravector_mem_paravectorSubspace (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    CliffordAlgebra.paravector m x ∈ paravectorSubspace m := by
  rw [CliffordAlgebra.paravector_def]
  refine Submodule.add_mem _ ?_ ?_
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ (x 0) (Submodule.subset_span (Set.mem_insert 1 _))
  · refine Submodule.sum_mem _ fun i _ ↦ ?_
    exact Submodule.smul_mem _ (x i.succ)
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_range_self i)))

/-- Every paravector `x` commutes with its Clifford conjugate `star x` (Appendix A, line 646). -/
theorem paravector_commute_star (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Commute (CliffordAlgebra.paravector m x) (star (CliffordAlgebra.paravector m x)) := by
  rw [CliffordAlgebra.star_paravector, CliffordAlgebra.paravector_def]
  dsimp only [Commute, SemiconjBy]
  set u : CliffordAlgebra (TauCeti.realCliffordForm 0 m) :=
    ∑ i : Fin m, x i.succ • CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1)
  have hcomm : Commute (algebraMap ℝ _ (x 0)) u := Algebra.commutes (x 0) u
  rw [sub_eq_add_neg, add_mul, mul_add, add_mul, mul_add, mul_neg, mul_neg, neg_mul, hcomm.eq,
    mul_add, mul_add]
  abel_nf
  rw [hcomm.eq]
  abel_nf

/-- Product of a paravector `x` and its Clifford conjugate `star x` equals `‖x‖^2` (Appendix A,
line 645). -/
theorem paravector_mul_star_eq_norm_sq (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    CliffordAlgebra.paravector m x * star (CliffordAlgebra.paravector m x) =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 m)) (‖x‖ ^ 2) := by
  rw [(paravector_commute_star m x).eq, CliffordAlgebra.paravector_star_mul_self]

private noncomputable def complexToClifford01 (z : ℂ) :
    CliffordAlgebra (TauCeti.realCliffordForm 0 1) :=
  CliffordAlgebra.paravector 1
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm fun i : Fin 2 ↦ if i = 0 then z.re else z.im)

private lemma complexToClifford01_eq (z : ℂ) :
    complexToClifford01 z =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 1)) z.re +
        z.im • CliffordAlgebra.euclidVec 1 (EuclideanSpace.single 0 1) := by
  unfold complexToClifford01
  rw [CliffordAlgebra.paravector_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
    Fin.succ_zero_eq_one]
  have h0 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      fun i : Fin 2 ↦ if i = 0 then z.re else z.im) 0 = z.re := by
    change (if (0 : Fin 2) = 0 then z.re else z.im) = z.re
    rfl
  have h1 : ((EuclideanSpace.equiv (Fin 2) ℝ).symm
      fun i : Fin 2 ↦ if i = 0 then z.re else z.im) 1 = z.im := by
    change (if (1 : Fin 2) = 0 then z.re else z.im) = z.im
    simp
  rw [h0, h1]

/-- Unital `ℝ`-algebra isomorphism `𝓒ℓ_{0,1} ≃ₐ[ℝ] ℂ` identifying `𝒜_1` with the complex plane
(Appendix A, Eq. 651). -/
noncomputable def cliffordZeroOneAlgEquivComplex :
    CliffordAlgebra (TauCeti.realCliffordForm 0 1) ≃ₐ[ℝ] ℂ :=
  AlgEquiv.ofAlgHom
    (_root_.CliffordAlgebra.lift (TauCeti.realCliffordForm 0 1)
      ⟨{ toFun := fun v ↦ ⟨0, v 0⟩
         map_add' := fun u v ↦ by apply Complex.ext <;> simp
         map_smul' := fun r v ↦ by apply Complex.ext <;> simp },
       fun v ↦ by
         rw [TauCeti.realCliffordForm_zero_one_apply]
         apply Complex.ext <;> simp⟩)
    { toFun := complexToClifford01
      map_one' := by
        simp [complexToClifford01_eq]
      map_mul' := fun z w ↦ by
        simp only [complexToClifford01_eq, Complex.mul_re, Complex.mul_im]
        have hsq := cliffordGen_sq 1 0
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, add_mul, mul_add, mul_add,
          smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
          one_mul, mul_one, hsq, smul_neg,
          sub_smul, add_smul, mul_smul, mul_smul, mul_smul, mul_smul]
        simp only [one_mul, sub_eq_add_neg, mul_smul]
        abel_nf
      map_zero' := by
        simp [complexToClifford01_eq]
      map_add' := fun z w ↦ by
        simp only [complexToClifford01_eq, Complex.add_re, Complex.add_im]
        rw [map_add, add_smul]
        abel
      commutes' := fun r ↦ by
        simp [complexToClifford01_eq] }
    (AlgHom.ext fun z ↦ by
      have he0 :
          (_root_.CliffordAlgebra.lift (TauCeti.realCliffordForm 0 1)
            ⟨{ toFun := fun v ↦ ⟨0, v 0⟩
               map_add' := fun u v ↦ by apply Complex.ext <;> simp
               map_smul' := fun r v ↦ by apply Complex.ext <;> simp },
             fun v ↦ by
               rw [TauCeti.realCliffordForm_zero_one_apply]
               apply Complex.ext <;> simp⟩)
            (CliffordAlgebra.euclidVec 1 (EuclideanSpace.single 0 1)) = Complex.I := by
        rw [CliffordAlgebra.euclidVec_single, _root_.CliffordAlgebra.lift_ι_apply]
        apply Complex.ext <;> simp
      apply Complex.ext <;>
        simp [complexToClifford01_eq, he0])
    (by
      apply _root_.CliffordAlgebra.hom_ext
      apply LinearMap.ext
      intro v
      have hv : v = v 0 • Pi.single (0 : Fin (0 + 1)) (1 : ℝ) := by
        ext i
        fin_cases i
        simp
      rw [hv]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.coe_comp,
        Function.comp_apply, _root_.CliffordAlgebra.lift_ι_apply, AlgHom.id_apply, map_smul,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same]
      congr 1
      change complexToClifford01 ⟨0, 1⟩ =
        _root_.CliffordAlgebra.ι (TauCeti.realCliffordForm 0 1) (Pi.single 0 1)
      rw [complexToClifford01_eq]
      simp only [map_zero, zero_add, one_smul]
      rw [CliffordAlgebra.euclidVec_single]
      simp)

end CliffordParavectors

section HypercomplexAppellPolynomials

/-- Hypercomplex generalized Appell polynomials `P_k^m(x, x̄) = ∑_{s=0}^k T_s^k(m) x^{k-s} x̄^s`
in `𝓒ℓ_{0,m}` (Appendix A, Eq. 23). -/
noncomputable def hypercomplexAppellPoly (m k : ℕ)
    (z : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) :
    CliffordAlgebra (TauCeti.realCliffordForm 0 m) :=
  ∑ s ∈ Finset.range (k + 1), (hagn m k s : ℝ) • (z ^ (k - s) * (star z) ^ s)

theorem hypercomplexAppellPoly_def (m k : ℕ)
    (z : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) :
    hypercomplexAppellPoly m k z =
      ∑ s ∈ Finset.range (k + 1), (hagn m k s : ℝ) • (z ^ (k - s) * (star z) ^ s) := by
  dsimp only [hypercomplexAppellPoly]

/-- Appell Property 1 (Appendix A, line 662): `P_0^m(x, x̄) = 1` for every `m ≥ 1`. -/
theorem hypercomplexAppellPoly_zero {m : ℕ} (hm : 1 ≤ m)
    (z : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) :
    hypercomplexAppellPoly m 0 z = 1 := by
  rw [hypercomplexAppellPoly_def, Finset.sum_range_one]
  have h0 : hagn m 0 0 = 1 := by
    have hs := sum_hagn_eq_one hm 0
    simpa using hs
  simp [h0]

/-- Appell Property 2 (Appendix A, line 663): `P_k^m(x, x̄)` is homogeneous of degree `k`, i.e.
`P_k^m(c • x) = c^k • P_k^m(x)` for all `c ∈ ℝ`. -/
theorem hypercomplexAppellPoly_homog (m k : ℕ) (c : ℝ)
    (z : CliffordAlgebra (TauCeti.realCliffordForm 0 m)) :
    hypercomplexAppellPoly m k (c • z) = c ^ k • hypercomplexAppellPoly m k z := by
  rw [hypercomplexAppellPoly_def, hypercomplexAppellPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [_root_.CliffordAlgebra.star_smul, smul_pow, smul_pow, smul_mul_smul_comm, ← pow_add,
    Nat.sub_add_cancel hsk, smul_comm]

private noncomputable def paravectorCLM (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] CliffordAlgebra (TauCeti.realCliffordForm 0 m) :=
  LinearMap.toContinuousLinearMap
    { toFun := CliffordAlgebra.paravector m
      map_add' := fun x y ↦ by
        simp only [CliffordAlgebra.paravector_def, PiLp.add_apply, map_add, add_smul,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun r x ↦ by
        simp only [CliffordAlgebra.paravector_def, PiLp.smul_apply, smul_eq_mul, map_mul,
          Algebra.algebraMap_eq_smul_one, RingHom.id_apply, smul_add, Finset.smul_sum, mul_smul]
        rw [smul_mul_smul_comm, one_mul, mul_smul] }

private noncomputable def starCLM (m : ℕ) :
    CliffordAlgebra (TauCeti.realCliffordForm 0 m) →L[ℝ]
      CliffordAlgebra (TauCeti.realCliffordForm 0 m) :=
  LinearMap.toContinuousLinearMap
    { toFun := star
      map_add' := star_add
      map_smul' := fun r x ↦ _root_.CliffordAlgebra.star_smul r x }

private lemma paravectorCLM_single_zero (m : ℕ) :
    paravectorCLM m (EuclideanSpace.single 0 1) = 1 := by
  change CliffordAlgebra.paravector m (EuclideanSpace.single 0 1) = 1
  rw [CliffordAlgebra.paravector_def]
  have hsum : ∑ i : Fin m, (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)) i.succ •
      CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : i.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero i
    simp [hne]
  rw [hsum, add_zero]
  simp

private lemma paravectorCLM_single_succ (m : ℕ) (j : Fin m) :
    paravectorCLM m (EuclideanSpace.single j.succ 1) =
      CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) := by
  change CliffordAlgebra.paravector m (EuclideanSpace.single j.succ 1) = _
  rw [CliffordAlgebra.paravector_def]
  have h0 : (EuclideanSpace.single j.succ (1 : ℝ)) 0 = 0 := by
    simp [(Fin.succ_ne_zero j).symm]
  have hsum : ∑ i : Fin m, (EuclideanSpace.single j.succ (1 : ℝ)) i.succ •
      CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1) =
      CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      have hne : i.succ ≠ j.succ := Fin.succ_injective _ |>.ne hij
      simp [hne]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simp

private lemma hasFDerivAt_pow_banach {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing F] [NormedAlgebra ℝ F] {f : E → F}
    {f' : E →L[ℝ] F} {x : E} (hf : HasFDerivAt f f' x) (n : ℕ) :
    HasFDerivAt (fun y ↦ f y ^ n)
      (∑ p ∈ Finset.range n,
        (ContinuousLinearMap.mul ℝ F (f x ^ p)).comp
          ((ContinuousLinearMap.mul ℝ F).flip (f x ^ (n - 1 - p)) |>.comp f')) x := by
  induction n with
  | zero =>
    simpa using hasFDerivAt_const (1 : F) x
  | succ n ih =>
    have hmul := hf.mul' ih
    have hfun : (fun y ↦ f y ^ (n + 1)) = (fun y ↦ f y * f y ^ n) :=
      funext fun y ↦ pow_succ' (f y) n
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, FunLike.coe_sum,
      Finset.sum_apply, Nat.add_sub_cancel, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, one_mul]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.sub_sub, add_comm 1 p, ← mul_assoc, ← pow_succ']

private lemma hasFDerivAt_paravector_pow_mul_star_pow (m a b : ℕ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    HasFDerivAt
      (fun y ↦ CliffordAlgebra.paravector m y ^ a * star (CliffordAlgebra.paravector m y) ^ b)
      (fderiv ℝ (fun y ↦ CliffordAlgebra.paravector m y ^ a *
        star (CliffordAlgebra.paravector m y) ^ b) x) x := by
  have hf1 : HasFDerivAt (CliffordAlgebra.paravector m) (paravectorCLM m) x :=
    (paravectorCLM m).hasFDerivAt
  have hf2 : HasFDerivAt (fun y ↦ star (CliffordAlgebra.paravector m y))
      ((starCLM m).comp (paravectorCLM m)) x :=
    (starCLM m).hasFDerivAt.comp x hf1
  have hp1 := hasFDerivAt_pow_banach hf1 a
  have hp2 := hasFDerivAt_pow_banach hf2 b
  have hmul := hp1.mul' hp2
  have hfd :
      fderiv ℝ (fun y ↦ CliffordAlgebra.paravector m y ^ a *
        star (CliffordAlgebra.paravector m y) ^ b) x = _ := hmul.fderiv
  exact hmul.congr_fderiv hfd.symm

private lemma fderiv_paravector_pow_mul_star_pow (m a b : ℕ)
    (x v : EuclideanSpace ℝ (Fin (m + 1))) :
    let z := CliffordAlgebra.paravector m x
    let dz := paravectorCLM m v
    fderiv ℝ (fun y ↦ CliffordAlgebra.paravector m y ^ a *
      star (CliffordAlgebra.paravector m y) ^ b) x v =
      (∑ p ∈ Finset.range a, z ^ p * dz * z ^ (a - 1 - p)) * star z ^ b +
        z ^ a * (∑ q ∈ Finset.range b, star z ^ q * star dz * star z ^ (b - 1 - q)) := by
  dsimp only
  have hf1 : HasFDerivAt (CliffordAlgebra.paravector m) (paravectorCLM m) x :=
    (paravectorCLM m).hasFDerivAt
  have hf2 : HasFDerivAt (fun y ↦ star (CliffordAlgebra.paravector m y))
      ((starCLM m).comp (paravectorCLM m)) x :=
    (starCLM m).hasFDerivAt.comp x hf1
  have hp1 := hasFDerivAt_pow_banach hf1 a
  have hp2 := hasFDerivAt_pow_banach hf2 b
  have hfd :
      fderiv ℝ (fun y ↦ CliffordAlgebra.paravector m y ^ a *
        star (CliffordAlgebra.paravector m y) ^ b) x = _ := (hp1.mul' hp2).fderiv
  rw [hfd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, FunLike.coe_sum,
    Finset.sum_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  simp_rw [← mul_assoc]
  exact add_comm _ _

private lemma sum_ej_paravector_pow_ej (m p : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    let z := CliffordAlgebra.paravector m x
    ∑ j : Fin m,
      CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) * z ^ p *
        CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) =
    -((m : ℝ) - 1) • star z ^ p - z ^ p := by
  dsimp only
  set z := CliffordAlgebra.paravector m x
  have hstep1 : ∀ j : Fin m,
      CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) * z =
        star z * CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) -
          (2 * x j.succ) • 1 := by
    intro j
    dsimp only [z]
    rw [CliffordAlgebra.star_paravector, CliffordAlgebra.paravector_def, mul_add, sub_mul,
      Finset.mul_sum, Finset.sum_mul, ← Algebra.commutes]
    have hterm : ∀ i : Fin m,
        CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) *
          (x i.succ • CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1)) =
        -(x i.succ • CliffordAlgebra.euclidVec m (EuclideanSpace.single i 1) *
          CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1)) +
          if i = j then -((2 * x j.succ) • (1 : CliffordAlgebra (TauCeti.realCliffordForm 0 m)))
          else 0 := by
      intro i
      rw [mul_smul_comm, smul_mul_assoc]
      by_cases hij : i = j
      · subst hij
        simp only [reduceIte]
        rw [cliffordGen_sq, smul_neg, neg_neg, two_mul, add_smul]
        abel
      · simp only [hij, reduceIte]
        rw [add_zero, cliffordGen_anticomm (Ne.symm hij), smul_neg]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, reduceIte]
    abel
  have hvec_sum :
      ∑ j : Fin m, x j.succ • CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) =
        ((1 / 2 : ℝ) • (z - star z)) := by
    dsimp only [z]
    rw [CliffordAlgebra.star_paravector, CliffordAlgebra.paravector_def]
    set u := ∑ j : Fin m, x j.succ • CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1)
    have hsub : (algebraMap ℝ _ (x 0) + u) - (algebraMap ℝ _ (x 0) - u) = (2 : ℝ) • u := by
      rw [two_smul]
      abel
    rw [hsub, smul_smul]
    norm_num
  induction p with
  | zero =>
    simp only [pow_zero, mul_one, cliffordGen_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, sub_smul, one_smul, neg_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_neg]
    abel
  | succ p ih =>
    have hrec_j : ∀ j : Fin m,
        CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) * z ^ (p + 1) *
          CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) =
        star z * (CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) * z ^ p *
          CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1)) -
          (2 * x j.succ) • (z ^ p *
            CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1)) := by
      intro j
      rw [pow_succ', ← mul_assoc, hstep1 j, sub_mul, sub_mul, mul_assoc (star z),
        mul_assoc (star z), smul_mul_assoc, one_mul, smul_mul_assoc]
    simp_rw [hrec_j, Finset.sum_sub_distrib, ← Finset.mul_sum, ih]
    have htail :
        ∑ j : Fin m, (2 * x j.succ) • (z ^ p *
          CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1)) =
        (2 : ℝ) • (z ^ p *
          ∑ j : Fin m, x j.succ • CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1)) := by
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_smul_comm, smul_smul]
    rw [htail, hvec_sum, mul_smul_comm, smul_smul]
    norm_num
    rw [mul_sub, mul_sub, mul_smul_comm, ← pow_succ', ← pow_succ,
      ((paravector_commute_star m x).pow_left p).symm.eq]
    dsimp only [z]
    abel_nf

private lemma sum_ej_star_paravector_pow_ej (m q : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    let z := CliffordAlgebra.paravector m x
    ∑ j : Fin m,
      CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) * star z ^ q *
        CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) =
    -((m : ℝ) - 1) • z ^ q - star z ^ q := by
  dsimp only
  let x' : EuclideanSpace ℝ (Fin (m + 1)) :=
    (WithLp.equiv 2 (Fin (m + 1) → ℝ)).symm fun k ↦ if k = 0 then x 0 else -x k
  have hx0 : x' 0 = x 0 := rfl
  have hxsucc : ∀ i : Fin m, x' i.succ = -x i.succ := fun i ↦ by
    simp [x', Fin.succ_ne_zero]
  have hx' : CliffordAlgebra.paravector m x' = star (CliffordAlgebra.paravector m x) := by
    rw [CliffordAlgebra.paravector_def, CliffordAlgebra.star_paravector, hx0]
    simp_rw [hxsucc, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hs := sum_ej_paravector_pow_ej m q x'
  dsimp only at hs
  rw [hx', star_star] at hs
  exact hs

private lemma sum_ej_paravector_mul_star_ej (m a q : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    let z := CliffordAlgebra.paravector m x
    ∑ j : Fin m,
      CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) * (z ^ a * star z ^ q) *
        CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) =
    -((m : ℝ) - 1) • (z ^ q * star z ^ a) - z ^ a * star z ^ q := by
  dsimp only
  set z := CliffordAlgebra.paravector m x
  have hpow_mul : ∀ r : ℕ, z ^ r * star z ^ r = algebraMap ℝ _ (‖x‖ ^ (2 * r)) := fun r ↦ by
    rw [← (paravector_commute_star m x).mul_pow r, paravector_mul_star_eq_norm_sq, ← map_pow,
      pow_mul]
  have hcomm_pow : ∀ u v : ℕ, Commute (z ^ u) (star z ^ v) := fun u v ↦
    ((paravector_commute_star m x).pow_left u).pow_right v
  have hsum_z : ∀ p : ℕ,
      ∑ j : Fin m,
        CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) * z ^ p *
          CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) =
      -((m : ℝ) - 1) • star z ^ p - z ^ p := fun p ↦ sum_ej_paravector_pow_ej m p x
  have hsum_zs : ∀ p : ℕ,
      ∑ j : Fin m,
        CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) * star z ^ p *
          CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) =
      -((m : ℝ) - 1) • z ^ p - star z ^ p := fun p ↦ sum_ej_star_paravector_pow_ej m p x
  by_cases haq : q ≤ a
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le haq
    have hfac : z ^ (q + d) * star z ^ q =
        algebraMap ℝ _ (‖x‖ ^ (2 * q)) * z ^ d := by
      rw [pow_add, mul_assoc, (hcomm_pow d q).eq, ← mul_assoc, hpow_mul q]
    have hfac2 : z ^ q * star z ^ (q + d) =
        algebraMap ℝ _ (‖x‖ ^ (2 * q)) * star z ^ d := by
      rw [pow_add, ← mul_assoc, hpow_mul q]
    simp_rw [hfac, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, hsum_z]
    rw [hfac2, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_comm]
  · have haq' : a ≤ q := Nat.le_of_not_ge haq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le haq'
    have hfac : z ^ a * star z ^ (a + d) =
        algebraMap ℝ _ (‖x‖ ^ (2 * a)) * star z ^ d := by
      rw [pow_add, ← mul_assoc, hpow_mul a]
    have hfac2 : z ^ (a + d) * star z ^ a =
        algebraMap ℝ _ (‖x‖ ^ (2 * a)) * z ^ d := by
      rw [pow_add, mul_assoc, (hcomm_pow d a).eq, ← mul_assoc, hpow_mul a]
    simp_rw [hfac, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, hsum_zs]
    rw [hfac2, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_comm]

private lemma leftCauchyRiemann_monomial (m a b : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    let z := CliffordAlgebra.paravector m x
    CliffordAlgebra.leftCauchyRiemann m
      (fun y ↦ CliffordAlgebra.paravector m y ^ a * star (CliffordAlgebra.paravector m y) ^ b) x =
    (2 * (b : ℝ)) • (z ^ a * star z ^ (b - 1)) -
      ((m : ℝ) - 1) • (∑ p ∈ Finset.range a, z ^ (a - 1 - p) * star z ^ (b + p)) +
      ((m : ℝ) - 1) • (∑ q ∈ Finset.range b, z ^ q * star z ^ (a + b - 1 - q)) := by
  dsimp only
  set z := CliffordAlgebra.paravector m x
  rw [CliffordAlgebra.leftCauchyRiemann_def, fderiv_paravector_pow_mul_star_pow,
    paravectorCLM_single_zero, star_one]
  have hd0_1 :
      (∑ p ∈ Finset.range a, z ^ p * 1 * z ^ (a - 1 - p)) * star z ^ b =
        (a : ℝ) • (z ^ (a - 1) * star z ^ b) := by
    have hterm : ∀ p ∈ Finset.range a, z ^ p * 1 * z ^ (a - 1 - p) = z ^ (a - 1) := by
      intro p hp
      have hpa : p ≤ a - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hp)
      rw [mul_one, ← pow_add, Nat.add_sub_of_le hpa]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_mul_assoc]
  have hd0_2 :
      z ^ a * (∑ q ∈ Finset.range b, star z ^ q * 1 * star z ^ (b - 1 - q)) =
        (b : ℝ) • (z ^ a * star z ^ (b - 1)) := by
    have hterm :
        ∀ q ∈ Finset.range b, star z ^ q * 1 * star z ^ (b - 1 - q) = star z ^ (b - 1) := by
      intro q hq
      have hqb : q ≤ b - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hq)
      rw [mul_one, ← pow_add, Nat.add_sub_of_le hqb]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm]
  rw [hd0_1, hd0_2]
  have hspatial :
      ∑ j : Fin m,
        CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ CliffordAlgebra.paravector m y ^ a *
            star (CliffordAlgebra.paravector m y) ^ b) x (EuclideanSpace.single j.succ 1) =
      (-((a : ℝ)) • (z ^ (a - 1) * star z ^ b) -
        ((m : ℝ) - 1) • (∑ p ∈ Finset.range a, z ^ (a - 1 - p) * star z ^ (b + p))) +
      ((b : ℝ) • (z ^ a * star z ^ (b - 1)) +
        ((m : ℝ) - 1) • (∑ q ∈ Finset.range b, z ^ q * star z ^ (a + b - 1 - q))) := by
    have hterm_j' : ∀ j : Fin m,
        CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) *
          fderiv ℝ (fun y ↦ CliffordAlgebra.paravector m y ^ a *
            star (CliffordAlgebra.paravector m y) ^ b) x (EuclideanSpace.single j.succ 1) =
        (∑ p ∈ Finset.range a,
          (CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) * z ^ p *
            CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1)) *
            z ^ (a - 1 - p)) * star z ^ b -
        ∑ q ∈ Finset.range b,
          (CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) *
            (z ^ a * star z ^ q) *
            CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1)) *
            star z ^ (b - 1 - q) := by
      intro j
      rw [fderiv_paravector_pow_mul_star_pow, paravectorCLM_single_succ,
        CliffordAlgebra.euclidVec_single, _root_.CliffordAlgebra.star_ι,
        ← CliffordAlgebra.euclidVec_single, mul_add, Finset.mul_sum, Finset.sum_mul,
        Finset.mul_sum, Finset.mul_sum]
      rw [sub_eq_add_neg]
      apply congr_arg₂ (· + ·)
      · rw [Finset.sum_mul]
        refine Finset.sum_congr (s₁ := Finset.range a) (s₂ := Finset.range a) rfl fun p _ ↦ ?_
        simp only [mul_assoc]
        rfl
      · refine Eq.trans ?_ (Finset.sum_neg_distrib (ι := ℕ)
          (G := CliffordAlgebra (TauCeti.realCliffordForm 0 m)) (s := Finset.range b) (f := fun q ↦
          (CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) *
            (z ^ a * star z ^ q) *
            CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1)) *
            star z ^ (b - 1 - q)))
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [mul_neg, neg_mul, mul_assoc]
        rfl
    have hsum_z : ∀ p : ℕ,
        ∑ j : Fin m,
          CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) * z ^ p *
            CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) =
        -((m : ℝ) - 1) • star z ^ p - z ^ p := fun p ↦ sum_ej_paravector_pow_ej m p x
    have hsum_zs : ∀ q : ℕ,
        ∑ j : Fin m,
          CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) * (z ^ a * star z ^ q) *
            CliffordAlgebra.euclidVec m (EuclideanSpace.single j 1) =
        -((m : ℝ) - 1) • (z ^ q * star z ^ a) - z ^ a * star z ^ q := fun q ↦
      sum_ej_paravector_mul_star_ej m a q x
    simp_rw [hterm_j']
    rw [Finset.sum_sub_distrib]
    conv_lhs =>
      arg 1
      rw [← Finset.sum_mul]
      arg 1
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hsum_z, hsum_zs]
    have hs1 :
        (∑ p ∈ Finset.range a,
          (-((m : ℝ) - 1) • star z ^ p - z ^ p) * z ^ (a - 1 - p)) * star z ^ b =
        -((a : ℝ)) • (z ^ (a - 1) * star z ^ b) -
          ((m : ℝ) - 1) • (∑ p ∈ Finset.range a, z ^ (a - 1 - p) * star z ^ (b + p)) := by
      simp_rw [sub_mul, neg_smul, neg_mul, smul_mul_assoc, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, ← Finset.smul_sum]
      rw [sub_mul, neg_mul, smul_mul_assoc]
      suffices hAB :
          ((m : ℝ) - 1) • ((∑ p ∈ Finset.range a, star z ^ p * z ^ (a - 1 - p)) * star z ^ b) =
            ((m : ℝ) - 1) • (∑ p ∈ Finset.range a, z ^ (a - 1 - p) * star z ^ (b + p)) ∧
          (∑ p ∈ Finset.range a, z ^ p * z ^ (a - 1 - p)) * star z ^ b =
            (a : ℝ) • (z ^ (a - 1) * star z ^ b) by
        rw [hAB.1, hAB.2]
        abel_nf
      refine ⟨?_, ?_⟩
      · congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [((paravector_commute_star m x).pow_left (a - 1 - p) |>.pow_right p).symm.eq,
          mul_assoc, ← pow_add, add_comm p b]
      · have hp1 : ∀ p ∈ Finset.range a, z ^ p * z ^ (a - 1 - p) = z ^ (a - 1) := by
          intro p hp
          have hpa : p ≤ a - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hp)
          rw [← pow_add, Nat.add_sub_of_le hpa]
        rw [Finset.sum_congr rfl hp1, Finset.sum_const, Finset.card_range,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_mul_assoc]
    have hs2 :
        -(∑ q ∈ Finset.range b,
          (-((m : ℝ) - 1) • (z ^ q * star z ^ a) - z ^ a * star z ^ q) *
            star z ^ (b - 1 - q)) =
        (b : ℝ) • (z ^ a * star z ^ (b - 1)) +
          ((m : ℝ) - 1) • (∑ q ∈ Finset.range b, z ^ q * star z ^ (a + b - 1 - q)) := by
      simp_rw [sub_mul, neg_smul, neg_mul, smul_mul_assoc, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, ← Finset.smul_sum, neg_sub, sub_neg_eq_add]
      have hCD1 :
          (∑ q ∈ Finset.range b, z ^ a * star z ^ q * star z ^ (b - 1 - q)) =
            (b : ℝ) • (z ^ a * star z ^ (b - 1)) := by
        have hq1 : ∀ q ∈ Finset.range b,
            z ^ a * star z ^ q * star z ^ (b - 1 - q) = z ^ a * star z ^ (b - 1) := by
          intro q hq
          have hqb : q ≤ b - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hq)
          rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hqb]
        rw [Finset.sum_congr rfl hq1, Finset.sum_const, Finset.card_range,
          ← Nat.cast_smul_eq_nsmul ℝ]
      have hCD2 :
          ((m : ℝ) - 1) • (∑ q ∈ Finset.range b, z ^ q * star z ^ a * star z ^ (b - 1 - q)) =
            ((m : ℝ) - 1) • (∑ q ∈ Finset.range b, z ^ q * star z ^ (a + b - 1 - q)) := by
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqb : q < b := Finset.mem_range.mp hq
        congr 1
        rw [mul_assoc, ← pow_add]
        congr 2
        omega
      rw [hCD1, hCD2]
    rw [hs1, sub_eq_add_neg]
    conv_lhs => rhs; exact hs2
  rw [hspatial, two_mul, add_smul]
  abel_nf
  rw [neg_one_zsmul, neg_smul]
  abel_nf

private lemma ascPochhammer_succ_left_eval_rat (n : ℕ) (x : ℚ) :
    (ascPochhammer ℚ (n + 1)).eval x = x * (ascPochhammer ℚ n).eval (x + 1) := by
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, add_comm]

private lemma hagn_monogenic_coeff {m k r : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hr : r ≤ k - 1) :
    ((2 * ((r + 1 : ℕ) : ℚ)) * hagn m k (r + 1)) -
      ((m : ℚ) - 1) * (∑ s ∈ Finset.range (r + 1), hagn m k s) +
      ((m : ℚ) - 1) * (∑ s ∈ Finset.Icc (k - r) k, hagn m k s) = 0 := by
  have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  have harg : ((m : ℚ) - 1) / 2 + 1 = ((m : ℚ) + 1) / 2 := by ring
  induction r with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, Nat.sub_zero, Finset.Icc_self, Finset.sum_singleton]
    rw [hagn_def, hagn_def, hagn_def]
    have hden_ne : (ascPochhammer ℚ k).eval (m : ℚ) ≠ 0 :=
      ne_of_gt (ascPochhammer_pos k (m : ℚ) hmpos)
    have hhk : k = (k - 1) + 1 := by omega
    have ha_step :
        (ascPochhammer ℚ k).eval (((m : ℚ) + 1) / 2) =
          (ascPochhammer ℚ (k - 1)).eval (((m : ℚ) + 1) / 2) *
            (((m : ℚ) + 1) / 2 + ((k - 1 : ℕ) : ℚ)) := by
      conv_lhs => rw [hhk, ascPochhammer_succ_eval]
    have hb_step :
        (ascPochhammer ℚ k).eval (((m : ℚ) - 1) / 2) =
          (((m : ℚ) - 1) / 2) * (ascPochhammer ℚ (k - 1)).eval (((m : ℚ) + 1) / 2) := by
      conv_lhs => rw [hhk, ascPochhammer_succ_left_eval_rat, harg]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, ascPochhammer_zero,
      ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X, mul_one,
      Nat.choose_one_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self]
    rw [ha_step, hb_step]
    have hkcast : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
      exact_mod_cast Nat.sub_add_cancel hk
    field_simp [hden_ne]
    rw [← hkcast]
    ring
  | succ r ih =>
    have hr' : r ≤ k - 1 := by omega
    have hprev := ih hr'
    have hsum1 :
        ∑ s ∈ Finset.range (r + 1 + 1), hagn m k s =
          (∑ s ∈ Finset.range (r + 1), hagn m k s) + hagn m k (r + 1) :=
      Finset.sum_range_succ _ _
    have hsum2 :
        ∑ s ∈ Finset.Icc (k - (r + 1)) k, hagn m k s =
          hagn m k (k - (r + 1)) + ∑ s ∈ Finset.Icc (k - r) k, hagn m k s := by
      have hins :
          Finset.Icc (k - (r + 1)) k = insert (k - (r + 1)) (Finset.Icc (k - r) k) := by
        ext s
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    rw [hsum1, hsum2]
    suffices hdiff :
        (2 * ((r + 1 + 1 : ℕ) : ℚ)) * hagn m k (r + 1 + 1) -
          (2 * ((r + 1 : ℕ) : ℚ)) * hagn m k (r + 1) -
          ((m : ℚ) - 1) * hagn m k (r + 1) +
          ((m : ℚ) - 1) * hagn m k (k - (r + 1)) = 0 by
      linear_combination hprev + hdiff
    rw [hagn_def, hagn_def, hagn_def]
    have hden_ne : (ascPochhammer ℚ k).eval (m : ℚ) ≠ 0 :=
      ne_of_gt (ascPochhammer_pos k (m : ℚ) hmpos)
    have hkr_sub : k - (r + 1) = (k - (r + 1 + 1)) + 1 := by omega
    have ha1 :
        (ascPochhammer ℚ (k - (r + 1))).eval (((m : ℚ) + 1) / 2) =
          (ascPochhammer ℚ (k - (r + 1 + 1))).eval (((m : ℚ) + 1) / 2) *
            (((m : ℚ) + 1) / 2 + ((k - (r + 1 + 1) : ℕ) : ℚ)) := by
      conv_lhs => rw [hkr_sub, ascPochhammer_succ_eval]
    have ha2 :
        (ascPochhammer ℚ (k - (k - (r + 1)))).eval (((m : ℚ) + 1) / 2) =
          (ascPochhammer ℚ r).eval (((m : ℚ) + 1) / 2) *
            (((m : ℚ) + 1) / 2 + (r : ℚ)) := by
      have heq : k - (k - (r + 1)) = r + 1 := by omega
      rw [heq, ascPochhammer_succ_eval]
    have hb1 :
        (ascPochhammer ℚ (r + 1 + 1)).eval (((m : ℚ) - 1) / 2) =
          (((m : ℚ) - 1) / 2) *
            (ascPochhammer ℚ r).eval (((m : ℚ) + 1) / 2) *
            (((m : ℚ) + 1) / 2 + (r : ℚ)) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_left_eval_rat, harg]
      push_cast
      linear_combination
        ((m : ℚ) - 1) / 2 * (ascPochhammer ℚ r).eval (((m : ℚ) + 1) / 2) * harg
    have hb2 :
        (ascPochhammer ℚ (r + 1)).eval (((m : ℚ) - 1) / 2) =
          (((m : ℚ) - 1) / 2) * (ascPochhammer ℚ r).eval (((m : ℚ) + 1) / 2) := by
      rw [ascPochhammer_succ_left_eval_rat, harg]
    have hb3 :
        (ascPochhammer ℚ (k - (r + 1))).eval (((m : ℚ) - 1) / 2) =
          (((m : ℚ) - 1) / 2) *
            (ascPochhammer ℚ (k - (r + 1 + 1))).eval (((m : ℚ) + 1) / 2) := by
      conv_lhs => rw [hkr_sub, ascPochhammer_succ_left_eval_rat, harg]
    have hch_sym : k.choose (k - (r + 1)) = k.choose (r + 1) :=
      Nat.choose_symm (by omega)
    have hch_step :
        ((k.choose (r + 1 + 1) : ℕ) : ℚ) * ((r + 1 + 1 : ℕ) : ℚ) =
          ((k.choose (r + 1) : ℕ) : ℚ) * ((k - (r + 1) : ℕ) : ℚ) := by
      have hnat := Nat.choose_succ_right_eq k (r + 1)
      have hcast := congrArg (fun n : ℕ ↦ (n : ℚ)) hnat
      push_cast at hcast ⊢
      exact hcast
    rw [hch_sym, ha1, ha2, hb1, hb2, hb3]
    have hkr_cast : ((k - (r + 1) : ℕ) : ℚ) = ((k - (r + 1 + 1) : ℕ) : ℚ) + 1 := by
      have hcast := congrArg (fun n : ℕ ↦ (n : ℚ)) hkr_sub
      push_cast at hcast
      exact hcast
    field_simp [hden_ne]
    push_cast
    set P := (ascPochhammer ℚ (k - (r + 1 + 1))).eval (((m : ℚ) + 1) / 2)
    set Q := (ascPochhammer ℚ r).eval (((m : ℚ) + 1) / 2)
    have hch_step' :
        ((k.choose (r + 1 + 1) : ℕ) : ℚ) * ((r : ℚ) + 2) =
          ((k.choose (r + 1) : ℕ) : ℚ) * (((k - (r + 1 + 1) : ℕ) : ℚ) + 1) := by
      push_cast at hch_step
      rw [hkr_cast] at hch_step
      linear_combination hch_step
    linear_combination
      2 * P * Q * ((m : ℚ) - 1) * ((m : ℚ) + 2 * (r : ℚ) + 1) * hch_step'

/-- **Left monogenicity of hypercomplex Appell polynomials (Appendix A, line 660)**:
`∂̄ P_k^m(x, x̄) = 0` everywhere on `ℝ^{m+1}` for all `m ≥ 1` and `k ≥ 0`. -/
theorem leftCauchyRiemann_hypercomplexAppellPoly {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    CliffordAlgebra.leftCauchyRiemann m
      (fun y ↦ hypercomplexAppellPoly m k (CliffordAlgebra.paravector m y)) x = 0 := by
  have hdiff : ∀ s : ℕ,
      DifferentiableAt ℝ
        (fun y ↦ (hagn m k s : ℝ) •
          (CliffordAlgebra.paravector m y ^ (k - s) *
            star (CliffordAlgebra.paravector m y) ^ s)) x := by
    intro s
    have hf1 : DifferentiableAt ℝ (CliffordAlgebra.paravector m) x :=
      (paravectorCLM m).differentiableAt
    have hf2 : DifferentiableAt ℝ (fun y ↦ star (CliffordAlgebra.paravector m y)) x :=
      (starCLM m).differentiableAt.comp x hf1
    exact ((hf1.pow (k - s)).mul (hf2.pow s)).const_smul (hagn m k s : ℝ)
  have hsum_op :
      CliffordAlgebra.leftCauchyRiemann m
        (fun y ↦ ∑ s ∈ Finset.range (k + 1),
          (hagn m k s : ℝ) • (CliffordAlgebra.paravector m y ^ (k - s) *
            star (CliffordAlgebra.paravector m y) ^ s)) x =
      ∑ s ∈ Finset.range (k + 1),
        (hagn m k s : ℝ) • CliffordAlgebra.leftCauchyRiemann m
          (fun y ↦ CliffordAlgebra.paravector m y ^ (k - s) *
            star (CliffordAlgebra.paravector m y) ^ s) x := by
    induction (Finset.range (k + 1)) using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      have hS_diff : DifferentiableAt ℝ
          (fun y ↦ ∑ s ∈ S, (hagn m k s : ℝ) • (CliffordAlgebra.paravector m y ^ (k - s) *
            star (CliffordAlgebra.paravector m y) ^ s)) x :=
        DifferentiableAt.fun_sum fun s _ ↦ hdiff s
      have ha_mon : DifferentiableAt ℝ
          (fun y ↦ CliffordAlgebra.paravector m y ^ (k - a) *
            star (CliffordAlgebra.paravector m y) ^ a) x :=
        ((paravectorCLM m).differentiableAt.pow (k - a)).mul
          (((starCLM m).differentiableAt.comp x (paravectorCLM m).differentiableAt).pow a)
      rw [CliffordAlgebra.leftCauchyRiemann_add (hdiff a) hS_diff,
        CliffordAlgebra.leftCauchyRiemann_smul (hagn m k a : ℝ) ha_mon, ih]
  have hfun_eq :
      (fun y ↦ hypercomplexAppellPoly m k (CliffordAlgebra.paravector m y)) =
      (fun y ↦ ∑ s ∈ Finset.range (k + 1),
        (hagn m k s : ℝ) • (CliffordAlgebra.paravector m y ^ (k - s) *
          star (CliffordAlgebra.paravector m y) ^ s)) :=
    funext fun y ↦ hypercomplexAppellPoly_def m k (CliffordAlgebra.paravector m y)
  rw [hfun_eq, hsum_op]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Finset.sum_range_one, leftCauchyRiemann_monomial]
    simp
  · set z := CliffordAlgebra.paravector m x
    simp_rw [leftCauchyRiemann_monomial, smul_add, smul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have h1 :
        ∑ s ∈ Finset.range (k + 1),
          (hagn m k s : ℝ) • (2 * (s : ℝ)) • (z ^ (k - s) * star z ^ (s - 1)) =
        ∑ r ∈ Finset.range k,
          ((2 * ((r + 1 : ℕ) : ℝ)) * (hagn m k (r + 1) : ℝ)) •
            (z ^ (k - 1 - r) * star z ^ r) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, zero_smul, smul_zero, add_zero, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have he : k - (r + 1) = k - 1 - r := by omega
      rw [he, smul_smul, mul_comm]
    have h2 :
        ∑ s ∈ Finset.range (k + 1),
          (hagn m k s : ℝ) • ((m : ℝ) - 1) •
            (∑ p ∈ Finset.range (k - s), z ^ (k - s - 1 - p) * star z ^ (s + p)) =
        ∑ r ∈ Finset.range k,
          (((m : ℝ) - 1) * ∑ s ∈ Finset.range (r + 1), (hagn m k s : ℝ)) •
            (z ^ (k - 1 - r) * star z ^ r) := by
      have hreindex :
          ∀ s ∈ Finset.range (k + 1),
            ∑ p ∈ Finset.range (k - s), z ^ (k - s - 1 - p) * star z ^ (s + p) =
            ∑ r ∈ Finset.Ico s k, z ^ (k - 1 - r) * star z ^ r := by
        intro s hs
        have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [Finset.sum_Ico_eq_sum_range]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have he1 : k - s - 1 - p = k - 1 - (s + p) := by omega
        rw [he1]
      have hterm2 :
          ∑ s ∈ Finset.range (k + 1),
            (hagn m k s : ℝ) • ((m : ℝ) - 1) •
              (∑ p ∈ Finset.range (k - s), z ^ (k - s - 1 - p) * star z ^ (s + p)) =
          ∑ s ∈ Finset.range (k + 1), ∑ r ∈ Finset.range k,
            (if s ≤ r then ((hagn m k s : ℝ) * ((m : ℝ) - 1)) • (z ^ (k - 1 - r) * star z ^ r)
             else 0) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [hreindex s hs, smul_smul, Finset.smul_sum, ← Finset.sum_filter]
        congr 1
        ext r
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
        omega
      rw [hterm2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r < k := Finset.mem_range.mp hr
      have hfilt : (Finset.range (k + 1)).filter (· ≤ r) = Finset.range (r + 1) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [← Finset.sum_filter, hfilt, ← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_comm]
    have h3 :
        ∑ s ∈ Finset.range (k + 1),
          (hagn m k s : ℝ) • ((m : ℝ) - 1) •
            (∑ q ∈ Finset.range s, z ^ q * star z ^ (k - s + s - 1 - q)) =
        ∑ r ∈ Finset.range k,
          (((m : ℝ) - 1) * ∑ s ∈ Finset.Icc (k - r) k, (hagn m k s : ℝ)) •
            (z ^ (k - 1 - r) * star z ^ r) := by
      have hreindex :
          ∀ s ∈ Finset.range (k + 1),
            ∑ q ∈ Finset.range s, z ^ q * star z ^ (k - s + s - 1 - q) =
            ∑ r ∈ Finset.Icc (k - s) (k - 1), z ^ (k - 1 - r) * star z ^ r := by
        intro s hs
        have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [← Finset.sum_range_reflect]
        have hicc : Finset.Icc (k - s) (k - 1) = Finset.Ico (k - s) k := by
          ext r
          simp only [Finset.mem_Icc, Finset.mem_Ico]
          omega
        have hcard : k - (k - s) = s := by omega
        rw [hicc, Finset.sum_Ico_eq_sum_range, hcard]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqs : q < s := Finset.mem_range.mp hq
        have he1 : s - 1 - q = k - 1 - (k - s + q) := by omega
        have he2 : k - s + s - 1 - (s - 1 - q) = k - s + q := by omega
        rw [he2, he1]
      have hterm3 :
          ∑ s ∈ Finset.range (k + 1),
            (hagn m k s : ℝ) • ((m : ℝ) - 1) •
              (∑ q ∈ Finset.range s, z ^ q * star z ^ (k - s + s - 1 - q)) =
          ∑ s ∈ Finset.range (k + 1), ∑ r ∈ Finset.range k,
            (if k - r ≤ s then ((hagn m k s : ℝ) * ((m : ℝ) - 1)) • (z ^ (k - 1 - r) * star z ^ r)
             else 0) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [hreindex s hs, smul_smul, Finset.smul_sum, ← Finset.sum_filter]
        congr 1
        ext r
        simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
        omega
      rw [hterm3, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrk : r < k := Finset.mem_range.mp hr
      have hfilt : (Finset.range (k + 1)).filter (fun s ↦ k - r ≤ s) = Finset.Icc (k - r) k := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        omega
      rw [← Finset.sum_filter, hfilt, ← Finset.sum_smul]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_comm]
    rw [h1, h2, h3, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrk : r ≤ k - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hr)
    have hq := congrArg (fun q : ℚ ↦ (q : ℝ)) (hagn_monogenic_coeff hm hk hrk)
    push_cast at hq
    rw [← sub_smul, ← add_smul]
    convert smul_eq_zero_of_left hq (z ^ (k - 1 - r) * star z ^ r)
    push_cast
    rfl

/-- **Monogenicity on every domain `s ⊆ ℝ^{m+1}` (Appendix A, line 660)**:
`y ↦ P_k^m(paravector m y)` is left monogenic (`CliffordAlgebra.IsLeftMonogenicOn`) on every
subset `s ⊆ EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem isLeftMonogenicOn_hypercomplexAppellPoly {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (s : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
    CliffordAlgebra.IsLeftMonogenicOn m
      (fun y ↦ hypercomplexAppellPoly m k (CliffordAlgebra.paravector m y)) s := by
  rw [CliffordAlgebra.isLeftMonogenicOn_def]
  refine ⟨?_, fun x _ ↦ leftCauchyRiemann_hypercomplexAppellPoly hm k x⟩
  have hfun_eq :
      (fun y ↦ hypercomplexAppellPoly m k (CliffordAlgebra.paravector m y)) =
      (fun y ↦ ∑ t ∈ Finset.range (k + 1),
        (hagn m k t : ℝ) • (CliffordAlgebra.paravector m y ^ (k - t) *
          star (CliffordAlgebra.paravector m y) ^ t)) :=
    funext fun y ↦ hypercomplexAppellPoly_def m k (CliffordAlgebra.paravector m y)
  rw [hfun_eq]
  have hf1 : ContDiffOn ℝ 1 (CliffordAlgebra.paravector m) s :=
    (paravectorCLM m).contDiff.contDiffOn
  have hf2 : ContDiffOn ℝ 1 (fun y ↦ star (CliffordAlgebra.paravector m y)) s :=
    (starCLM m).contDiff.comp_contDiffOn hf1
  exact ContDiffOn.sum fun t _ ↦
    ((hf1.pow (k - t)).mul (hf2.pow t)).const_smul (hagn m k t : ℝ)

/-- Binomial-weight identity underlying Appell Property 3 (Appendix A, line 666):
for `1 ≤ m`, `1 ≤ k`, and `s ≤ k - 1`,
`(k - s) T_s^k(m) + (s + 1) T_{s + 1}^k(m) = k T_s^{k - 1}(m)`. -/
theorem hagn_appell_recurrence {m k s : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hsk : s ≤ k - 1) :
    ((k - s : ℕ) : ℚ) * hagn m k s + ((s + 1 : ℕ) : ℚ) * hagn m k (s + 1) =
      (k : ℚ) * hagn m (k - 1) s := by
  rw [hagn_def, hagn_def, hagn_def]
  have hmpos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr (by omega)
  have hksub : k = (k - 1) + 1 := by omega
  have hden_k : (ascPochhammer ℚ k).eval (m : ℚ) =
      (ascPochhammer ℚ (k - 1)).eval (m : ℚ) * ((m : ℚ) + ((k - 1 : ℕ) : ℚ)) := by
    conv_lhs => rw [hksub, ascPochhammer_succ_eval]
  have hden1_ne : (ascPochhammer ℚ (k - 1)).eval (m : ℚ) ≠ 0 :=
    ne_of_gt (ascPochhammer_pos (k - 1) (m : ℚ) hmpos)
  have hden2_ne : (m : ℚ) + ((k - 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hks1 : k - s = (k - 1 - s) + 1 := by omega
  have ha_step :
      (ascPochhammer ℚ (k - s)).eval (((m : ℚ) + 1) / 2) =
        (ascPochhammer ℚ (k - 1 - s)).eval (((m : ℚ) + 1) / 2) *
          (((m : ℚ) + 1) / 2 + ((k - 1 - s : ℕ) : ℚ)) := by
    conv_lhs => rw [hks1, ascPochhammer_succ_eval]
  have hb_step :
      (ascPochhammer ℚ (s + 1)).eval (((m : ℚ) - 1) / 2) =
        (ascPochhammer ℚ s).eval (((m : ℚ) - 1) / 2) *
          (((m : ℚ) - 1) / 2 + (s : ℚ)) := by
    rw [ascPochhammer_succ_eval]
  have hk_sub2 : k - (s + 1) = k - 1 - s := by omega
  have hch1 : ((k - s : ℕ) : ℚ) * ((k.choose s : ℕ) : ℚ) =
      (k : ℚ) * (((k - 1).choose s : ℕ) : ℚ) := by
    have hnat : k.choose s * (k - s) = k * (k - 1).choose s := by
      have hfac1 := Nat.choose_mul_factorial_mul_factorial (by omega : s ≤ k)
      have hfac2 := Nat.choose_mul_factorial_mul_factorial hsk
      have hkf : k.factorial = k * (k - 1).factorial := by
        conv_lhs => rw [hksub, Nat.factorial_succ, ← hksub]
      have hksf : (k - s).factorial = (k - s) * (k - 1 - s).factorial := by
        conv_lhs => rw [hks1, Nat.factorial_succ, ← hks1]
      have hpos_fac : 0 < s.factorial * (k - 1 - s).factorial :=
        Nat.mul_pos (Nat.factorial_pos s) (Nat.factorial_pos (k - 1 - s))
      refine Nat.eq_of_mul_eq_mul_right hpos_fac ?_
      calc
        k.choose s * (k - s) * (s.factorial * (k - 1 - s).factorial)
          = k.choose s * s.factorial * ((k - s) * (k - 1 - s).factorial) := by ring
        _ = k.factorial := by rw [← hksf, hfac1]
        _ = k * (k - 1).factorial := hkf
        _ = k * ((k - 1).choose s * s.factorial * (k - 1 - s).factorial) := by rw [hfac2]
        _ = k * (k - 1).choose s * (s.factorial * (k - 1 - s).factorial) := by ring
    have hcast := congrArg (fun n : ℕ ↦ (n : ℚ)) hnat
    push_cast at hcast
    linear_combination hcast
  have hch2 : ((s + 1 : ℕ) : ℚ) * ((k.choose (s + 1) : ℕ) : ℚ) =
      (k : ℚ) * (((k - 1).choose s : ℕ) : ℚ) := by
    have hnat : k.choose (s + 1) * (s + 1) = k.choose s * (k - s) :=
      Nat.choose_succ_right_eq k s
    have hcast := congrArg (fun n : ℕ ↦ (n : ℚ)) hnat
    push_cast at hcast ⊢
    linear_combination hcast + hch1
  have hlin :
      (((m : ℚ) + 1) / 2 + ((k - 1 - s : ℕ) : ℚ)) + (((m : ℚ) - 1) / 2 + (s : ℚ)) =
        (m : ℚ) + ((k - 1 : ℕ) : ℚ) := by
    have hcast : ((k - 1 - s : ℕ) : ℚ) + (s : ℚ) = ((k - 1 : ℕ) : ℚ) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel hsk]
    linear_combination hcast
  rw [hden_k, hk_sub2, ha_step, hb_step]
  field_simp [hden1_ne, hden2_ne]
  rw [hch1, hch2]
  linear_combination
    2 * (ascPochhammer ℚ (k - 1 - s)).eval (((m : ℚ) + 1) / 2) *
      (ascPochhammer ℚ s).eval (((m : ℚ) - 1) / 2) *
      (k : ℚ) * (((k - 1).choose s : ℕ) : ℚ) * hlin

/-- **Appell Property 3 (Appendix A, Eq. 666)**: with respect to the conjugate generalized
Cauchy–Riemann operator `∂ = (1/2) (∂_0 - ∑_{j=1}^m e_j ∂_j)`
(`CliffordAlgebra.conjLeftCauchyRiemann`), `∂ P_k^m(x, x̄) = k • P_{k-1}^m(x, x̄)` for all `m ≥ 1`
and `k ≥ 1`. -/
theorem conjLeftCauchyRiemann_hypercomplexAppellPoly {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    (1 / 2 : ℝ) •
      CliffordAlgebra.conjLeftCauchyRiemann m
        (fun y ↦ hypercomplexAppellPoly m k (CliffordAlgebra.paravector m y)) x =
      (k : ℝ) • hypercomplexAppellPoly m (k - 1) (CliffordAlgebra.paravector m x) := by
  let F : EuclideanSpace ℝ (Fin (m + 1)) → CliffordAlgebra (TauCeti.realCliffordForm 0 m) :=
    fun y ↦ hypercomplexAppellPoly m k (CliffordAlgebra.paravector m y)
  have hcr_sum :
      CliffordAlgebra.conjLeftCauchyRiemann m F x + CliffordAlgebra.leftCauchyRiemann m F x =
        (2 : ℝ) • fderiv ℝ F x (EuclideanSpace.single 0 1) := by
    rw [CliffordAlgebra.conjLeftCauchyRiemann_def, CliffordAlgebra.leftCauchyRiemann_def, two_smul]
    abel
  have hmon : CliffordAlgebra.leftCauchyRiemann m F x = 0 :=
    leftCauchyRiemann_hypercomplexAppellPoly hm k x
  rw [hmon, add_zero] at hcr_sum
  change (1 / 2 : ℝ) • CliffordAlgebra.conjLeftCauchyRiemann m F x = _
  rw [hcr_sum, smul_smul]
  norm_num
  have hdiff : ∀ s : ℕ,
      HasFDerivAt
        (fun y ↦ (hagn m k s : ℝ) •
          (CliffordAlgebra.paravector m y ^ (k - s) *
            star (CliffordAlgebra.paravector m y) ^ s))
        ((hagn m k s : ℝ) •
          fderiv ℝ (fun y ↦ CliffordAlgebra.paravector m y ^ (k - s) *
            star (CliffordAlgebra.paravector m y) ^ s) x) x := by
    intro s
    have hprod := hasFDerivAt_paravector_pow_mul_star_pow m (k - s) s x
    exact (hprod.const_smul (hagn m k s : ℝ)).congr_fderiv
      (by rw [hprod.fderiv])
  have hsum_fd :
      HasFDerivAt F
        (∑ s ∈ Finset.range (k + 1),
          (hagn m k s : ℝ) •
            fderiv ℝ (fun y ↦ CliffordAlgebra.paravector m y ^ (k - s) *
              star (CliffordAlgebra.paravector m y) ^ s) x) x := by
    have hF_eq : F = fun y ↦ ∑ s ∈ Finset.range (k + 1),
        (hagn m k s : ℝ) • (CliffordAlgebra.paravector m y ^ (k - s) *
          star (CliffordAlgebra.paravector m y) ^ s) :=
      funext fun y ↦ hypercomplexAppellPoly_def m k (CliffordAlgebra.paravector m y)
    rw [hF_eq]
    exact HasFDerivAt.fun_sum fun s _ ↦ hdiff s
  rw [hsum_fd.fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply]
  set z := CliffordAlgebra.paravector m x
  have hd0 : ∀ s : ℕ,
      fderiv ℝ (fun y ↦ CliffordAlgebra.paravector m y ^ (k - s) *
        star (CliffordAlgebra.paravector m y) ^ s) x (EuclideanSpace.single 0 1) =
      ((k - s : ℕ) : ℝ) • (z ^ (k - s - 1) * star z ^ s) +
        (s : ℝ) • (z ^ (k - s) * star z ^ (s - 1)) := by
    intro s
    rw [fderiv_paravector_pow_mul_star_pow, paravectorCLM_single_zero, star_one]
    have hp1 :
        (∑ p ∈ Finset.range (k - s), z ^ p * 1 * z ^ (k - s - 1 - p)) * star z ^ s =
          ((k - s : ℕ) : ℝ) • (z ^ (k - s - 1) * star z ^ s) := by
      have ht : ∀ p ∈ Finset.range (k - s), z ^ p * 1 * z ^ (k - s - 1 - p) = z ^ (k - s - 1) := by
        intro p hp
        have hpa : p ≤ k - s - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hp)
        rw [mul_one, ← pow_add, Nat.add_sub_of_le hpa]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_mul_assoc]
    have hp2 :
        z ^ (k - s) * (∑ q ∈ Finset.range s, star z ^ q * 1 * star z ^ (s - 1 - q)) =
          (s : ℝ) • (z ^ (k - s) * star z ^ (s - 1)) := by
      have ht : ∀ q ∈ Finset.range s, star z ^ q * 1 * star z ^ (s - 1 - q) = star z ^ (s - 1) := by
        intro q hq
        have hqa : q ≤ s - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hq)
        rw [mul_one, ← pow_add, Nat.add_sub_of_le hqa]
      rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_range,
        ← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm]
    rw [hp1, hp2]
  simp_rw [hd0, smul_add, Finset.sum_add_distrib]
  have hs1 :
      ∑ s ∈ Finset.range (k + 1),
        (hagn m k s : ℝ) • ((k - s : ℕ) : ℝ) • (z ^ (k - s - 1) * star z ^ s) =
      ∑ s ∈ Finset.range k,
        (((k - s : ℕ) : ℝ) * (hagn m k s : ℝ)) • (z ^ (k - 1 - s) * star z ^ s) := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_smul, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have he : k - s - 1 = k - 1 - s := by omega
    rw [he, smul_smul, mul_comm]
  have hs2 :
      ∑ s ∈ Finset.range (k + 1),
        (hagn m k s : ℝ) • (s : ℝ) • (z ^ (k - s) * star z ^ (s - 1)) =
      ∑ s ∈ Finset.range k,
        (((s + 1 : ℕ) : ℝ) * (hagn m k (s + 1) : ℝ)) • (z ^ (k - 1 - s) * star z ^ s) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_smul, smul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have he : k - (s + 1) = k - 1 - s := by omega
    rw [he, smul_smul, mul_comm]
  rw [hs1, hs2, ← Finset.sum_add_distrib, hypercomplexAppellPoly_def, Finset.smul_sum]
  refine Finset.sum_congr (congrArg Finset.range (by omega : k = k - 1 + 1)) fun s hs ↦ ?_
  have hsk : s ≤ k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hrec := congrArg (fun q : ℚ ↦ (q : ℝ)) (hagn_appell_recurrence hm hk hsk)
  push_cast at hrec ⊢
  rw [← add_smul, hrec, smul_smul]

/-- Real-axis restriction of the hypercomplex Appell polynomials (Appendix B, Eqs. 27, 814):
for `m ≥ 1`, `k ≥ 0`, and `x_0 ∈ ℝ`, `P_k^m(x_0) = x_0^k`. -/
theorem hypercomplexAppellPoly_real_axis {m : ℕ} (hm : 1 ≤ m) (k : ℕ) (x₀ : ℝ) :
    hypercomplexAppellPoly m k
      (CliffordAlgebra.paravector m (x₀ • EuclideanSpace.single 0 1)) =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 m)) (x₀ ^ k) := by
  have hx : CliffordAlgebra.paravector m (x₀ • EuclideanSpace.single 0 1) =
      algebraMap ℝ _ x₀ := by
    change paravectorCLM m (x₀ • EuclideanSpace.single 0 1) = _
    rw [map_smul, paravectorCLM_single_zero, Algebra.algebraMap_eq_smul_one]
  have hstar_alg :
      star (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 m)) x₀) =
        algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 m)) x₀ := by
    simp [_root_.CliffordAlgebra.star_def]
  rw [hypercomplexAppellPoly_def, hx, hstar_alg]
  have hterm :
      ∑ s ∈ Finset.range (k + 1),
        (hagn m k s : ℝ) •
          ((algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 m)) x₀) ^ (k - s) *
            (algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 m)) x₀) ^ s) =
      (∑ s ∈ Finset.range (k + 1), (hagn m k s : ℝ)) •
        algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 0 m)) (x₀ ^ k) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [← pow_add, Nat.sub_add_cancel hsk, ← map_pow]
  rw [hterm]
  have hsum := congrArg (fun q : ℚ ↦ (q : ℝ)) (sum_hagn_eq_one hm k)
  push_cast at hsum
  rw [hsum, one_smul]

/-- Complex restriction of the hypercomplex Appell polynomials (Appendix B, Eq. 829):
for `m = 1`, `P_k^1(z, z̄) = z^k` for every `z ∈ 𝓒ℓ_{0,1} ≅ ℂ`. -/
theorem hypercomplexAppellPoly_complex (k : ℕ)
    (z : CliffordAlgebra (TauCeti.realCliffordForm 0 1)) :
    hypercomplexAppellPoly 1 k z = z ^ k := by
  rw [hypercomplexAppellPoly_def, Finset.sum_range_succ']
  have hrest :
      ∑ s ∈ Finset.range k, (hagn 1 k (s + 1) : ℝ) • (z ^ (k - (s + 1)) * (star z) ^ (s + 1)) =
        0 := by
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [hagn_one_of_pos k (Nat.succ_pos s), Rat.cast_zero, zero_smul]
  simp only [hrest, zero_add, hagn_one_zero, Rat.cast_one, one_smul, Nat.sub_zero, pow_zero,
    mul_one]

end HypercomplexAppellPolynomials

end

end Papers.arxiv_2609_08523
