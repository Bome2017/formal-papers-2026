module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeraj Rajindran Nair, Christopher Ferrie,
   "Local tensor-train surrogates for quantum learning models", arXiv:2604.25631,
   https://arxiv.org/abs/2604.25631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Connected.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Degree.Global
import TauCeti.Geometry.Manifold.DeRham.CompactSupport
import TauCeti.Geometry.Manifold.DeRham.Integration.Surjective
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.HomotopyOperator
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Support
import TauCeti.Geometry.Manifold.RegularValue.Fibre
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Holomorphic Bézout Bound and Milnor–Thom Connected-Component Bound

This module develops the real-algebraic topology prerequisites for Warren's sign-pattern theorem
(used unconditionally in Theorem `thm:tn_pdim` of Nair & Ferrie, arXiv:2604.25631):

1. Proper homotopy invariance of the smooth mapping degree `TauCeti.degree` on $\mathbb{C}^k$
   via `TauCeti.homotopyOperator` and boundaryless Stokes
   (`TauCeti.integralTopForm_mextDeriv_eq_zero`).
2. Holomorphic orientation positivity (`LinearMap.det_restrictScalars_eq_normSq`) and exact degree
   $D^k$ of the diagonal power map $z \mapsto (\varepsilon z_i^D - 1)_i$.
3. `card_regular_zeroes_poly_le`: a real polynomial map $P : \mathbb{R}^k \to \mathbb{R}^k$ of
   coordinate total degree at most $D - 1$ ($D \ge 1$) has at most $D^k$ regular zeroes.
4. `milnor_thom_connectedComponents_le`: the real algebraic variety
   $V = \{x \in \mathbb{R}^k : p_1(x) = \cdots = p_s(x) = 0\}$ with $\deg(p_j) \le d$ ($d \ge 1$)
   has at most $(2d)^k$ connected components.
-/

public section

namespace Papers.arxiv_2604_25631

open scoped BigOperators Manifold ContDiff Topology
open Set Filter Function

/-! ### Multivariate Polynomial Calculus and Growth Estimates -/

private lemma contDiff_mvPoly_aeval {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
    {k : ℕ} (q : MvPolynomial (Fin k) ℝ) :
    ContDiff 𝕜 (∞ : WithTop ℕ∞) (fun z : Fin k → 𝕜 ↦ MvPolynomial.aeval z q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.aeval_C] using contDiff_const
  | add p q hp hq =>
    simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hX : ContDiff 𝕜 (∞ : WithTop ℕ∞) (fun z : Fin k → 𝕜 ↦ z i) :=
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin k ↦ 𝕜) i).contDiff
    simpa only [map_mul, MvPolynomial.aeval_X] using hp.mul hX

private lemma mvPoly_aeval_ofReal {k : ℕ} (x : Fin k → ℝ) (q : MvPolynomial (Fin k) ℝ) :
    MvPolynomial.aeval (fun i ↦ (x i : ℂ)) q = ((MvPolynomial.aeval x q : ℝ) : ℂ) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma hasFDerivAt_mvPoly_aeval {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Algebra ℝ 𝕜]
    {k : ℕ} (q : MvPolynomial (Fin k) ℝ) (z : Fin k → 𝕜) :
    HasFDerivAt (fun w : Fin k → 𝕜 ↦ MvPolynomial.aeval w q)
      (∑ i : Fin k,
        (MvPolynomial.aeval z (MvPolynomial.pderiv i q)) •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin k ↦ 𝕜) i) z := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have h0 : (∑ i : Fin k,
        (MvPolynomial.aeval z (MvPolynomial.pderiv i (MvPolynomial.C a))) •
          ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin k ↦ 𝕜) i) = 0 := by simp
    rw [h0]
    simpa only [MvPolynomial.aeval_C] using hasFDerivAt_const (algebraMap ℝ 𝕜 a) z
  | add p q hp hq =>
    have hsum :
        (∑ i : Fin k,
          (MvPolynomial.aeval z (MvPolynomial.pderiv i (p + q))) •
            ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin k ↦ 𝕜) i) =
        (∑ i : Fin k,
          (MvPolynomial.aeval z (MvPolynomial.pderiv i p)) •
            ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin k ↦ 𝕜) i) +
        (∑ i : Fin k,
          (MvPolynomial.aeval z (MvPolynomial.pderiv i q)) •
            ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin k ↦ 𝕜) i) := by
      simp_rw [map_add, add_smul, Finset.sum_add_distrib]
    rw [hsum]
    have hfun : (fun w : Fin k → 𝕜 ↦ MvPolynomial.aeval w (p + q)) =
        fun w ↦ MvPolynomial.aeval w p + MvPolynomial.aeval w q := by
      funext w; exact map_add _ p q
    rw [hfun]
    exact hp.add hq
  | mul_X p j hp =>
    have hproj : HasFDerivAt (fun w : Fin k → 𝕜 ↦ w j)
        (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin k ↦ 𝕜) j) z :=
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin k ↦ 𝕜) j).hasFDerivAt
    have hmul := hp.mul hproj
    have hderiv :
        (∑ i : Fin k,
          (MvPolynomial.aeval z (MvPolynomial.pderiv i (p * MvPolynomial.X j))) •
            ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin k ↦ 𝕜) i) =
        (MvPolynomial.aeval z p) •
            ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin k ↦ 𝕜) j +
          (z j) • (∑ i : Fin k,
            (MvPolynomial.aeval z (MvPolynomial.pderiv i p)) •
              ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin k ↦ 𝕜) i) := by
      ext v
      simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Derivation.leibniz, map_add, map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_X]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hterm1 :
          (∑ i : Fin k, MvPolynomial.aeval z p *
            MvPolynomial.aeval z (Pi.single (M := fun _ ↦ MvPolynomial (Fin k) ℝ) i 1 j) * v i) =
            MvPolynomial.aeval z p * v j := by
        rw [Finset.sum_eq_single j]
        · simp [Pi.single_eq_same]
        · intro i _ hne; rw [Pi.single_eq_of_ne (Ne.symm hne)]; simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hterm1, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hderiv]
    have hfun : (fun w : Fin k → 𝕜 ↦ MvPolynomial.aeval w (p * MvPolynomial.X j)) =
        fun w ↦ MvPolynomial.aeval w p * w j := by
      funext w; simp
    rw [hfun]
    exact hmul

private lemma totalDegree_pderiv_le {k : ℕ} (i : Fin k) (q : MvPolynomial (Fin k) ℝ) :
    (MvPolynomial.pderiv i q).totalDegree ≤ q.totalDegree - 1 := by
  unfold MvPolynomial.totalDegree
  rw [Finset.sup_le_iff]
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hs
  have hne : q.coeff (s + Finsupp.single i 1) ≠ 0 := fun h0 ↦ hs (by simp [h0])
  have hmem : s + Finsupp.single i 1 ∈ q.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : (s + Finsupp.single i 1).sum (fun _ e ↦ e) ≤
      q.support.sup (fun m : Fin k →₀ ℕ ↦ m.sum (fun _ e ↦ e)) :=
    Finset.le_sup (f := fun m : Fin k →₀ ℕ ↦ m.sum (fun _ e ↦ e)) hmem
  have hsum : (s + Finsupp.single i 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  omega

private lemma norm_mvPoly_aeval_le {k m : ℕ} (q : MvPolynomial (Fin k) ℝ)
    (hq : q.totalDegree ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin k → ℂ, ‖MvPolynomial.aeval z q‖ ≤ C * (1 + ‖z‖ ^ m) := by
  refine ⟨∑ d ∈ q.support, |q.coeff d|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun z ↦ ?_⟩
  conv_lhs => rw [MvPolynomial.as_sum q]
  rw [map_sum]
  calc ‖∑ d ∈ q.support, MvPolynomial.aeval z (MvPolynomial.monomial d (q.coeff d))‖
      ≤ ∑ d ∈ q.support, ‖MvPolynomial.aeval z (MvPolynomial.monomial d (q.coeff d))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ q.support, |q.coeff d| * (1 + ‖z‖ ^ m) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        rw [MvPolynomial.aeval_monomial, norm_mul, Complex.coe_algebraMap,
          Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [Finsupp.prod, norm_prod]
        have hdeg : ∑ i ∈ d.support, d i ≤ m :=
          (Finset.le_sup (f := fun s : Fin k →₀ ℕ ↦ s.sum (fun _ e ↦ e)) hd).trans hq
        calc ∏ i ∈ d.support, ‖z i ^ d i‖
            ≤ ∏ i ∈ d.support, ‖z‖ ^ d i := by
              gcongr with i _
              rw [norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) _
          _ = ‖z‖ ^ (∑ i ∈ d.support, d i) := by rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ 1 + ‖z‖ ^ m := by
              by_cases hz : ‖z‖ ≤ 1
              · have h1 : ‖z‖ ^ (∑ i ∈ d.support, d i) ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
                linarith [pow_nonneg (norm_nonneg z) m]
              · push Not at hz
                have h2 : ‖z‖ ^ (∑ i ∈ d.support, d i) ≤ ‖z‖ ^ m :=
                  pow_le_pow_right₀ hz.le hdeg
                linarith
    _ = (∑ d ∈ q.support, |q.coeff d|) * (1 + ‖z‖ ^ m) := (Finset.sum_mul _ _ _).symm

/-! ### Proper Homotopy Invariance of `TauCeti.degree` on $\mathbb{C}^k$ -/

private lemma isProperMap_of_coercive_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E × Set.Icc (0 : ℝ) 1 → E} (hFc : Continuous F)
    (hcoer : ∀ R : ℝ, ∃ M : ℝ, ∀ (z : E) (t : Set.Icc (0 : ℝ) 1),
      M < ‖z‖ → R < ‖F (z, t)‖) :
    IsProperMap F := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hFc, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨M, hM⟩ := hcoer (max R 0)
  have hsub : F ⁻¹' K ⊆
      Metric.closedBall (0 : E) (max M 0) ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) 1)) := by
    rintro ⟨z, t⟩ hzt
    refine ⟨?_, Set.mem_univ t⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have h1 : max R 0 < ‖F (z, t)‖ := hM z t (lt_of_le_of_lt (le_max_left M 0) hgt)
    have h2 : ‖F (z, t)‖ ≤ R := by
      have := hR hzt
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    linarith [le_max_left R 0]
  exact ((isCompact_closedBall (0 : E) (max M 0)).prod isCompact_univ).of_isClosed_subset
    (hK.isClosed.preimage hFc) hsub

private lemma degree_eq_of_proper_homotopy {k : ℕ} (hk : 1 ≤ k)
    {f g : (Fin k → ℂ) → (Fin k → ℂ)}
    (hf : ContMDiff 𝓘(ℝ, Fin k → ℂ) 𝓘(ℝ, Fin k → ℂ) ∞ f)
    (hg : ContMDiff 𝓘(ℝ, Fin k → ℂ) 𝓘(ℝ, Fin k → ℂ) ∞ g)
    (hfp : IsProperMap f) (hgp : IsProperMap g)
    {F : (Fin k → ℂ) × Set.Icc (0 : ℝ) 1 → (Fin k → ℂ)}
    (hF : ContMDiff (𝓘(ℝ, Fin k → ℂ).prod (𝓡∂ 1)) 𝓘(ℝ, Fin k → ℂ) ∞ F)
    (hFp : IsProperMap F)
    (h₀ : ∀ z, F (z, 0) = f z) (h₁ : ∀ z, F (z, 1) = g z) :
    TauCeti.degree
        (TauCeti.complexManifoldOrientation (Fin k → ℂ) (Fin k → ℂ))
        (TauCeti.complexManifoldOrientation (Fin k → ℂ) (Fin k → ℂ)) f =
      TauCeti.degree
        (TauCeti.complexManifoldOrientation (Fin k → ℂ) (Fin k → ℂ))
        (TauCeti.complexManifoldOrientation (Fin k → ℂ) (Fin k → ℂ)) g := by
  let E := Fin k → ℂ
  let o := TauCeti.complexManifoldOrientation E E
  have hdim : 2 * Module.finrank ℂ E = (2 * k - 1) + 1 := by
    have hfr : Module.finrank ℂ E = k := by simp [E]
    omega
  obtain ⟨φ, -, hφ_int⟩ :=
    TauCeti.exists_compactlySupportedClosedForms_integralTopForm_eq_one o (0 : E) Filter.univ_mem
  have hφ_smooth : TauCeti.IsSmoothForm 𝓘(ℝ, E) ∞ φ.1.1 :=
    (TauCeti.isSmoothForm_def ∞ φ.1.1).mpr
      ((TauCeti.isSmoothBundleForm_def ∞ φ.1.1).mp (TauCeti.mem_smoothBundleForms.mp φ.1.2))
  have hφ_mem : φ.1 ∈ TauCeti.compactlySupportedForms 𝓘(ℝ, E) E (2 * Module.finrank ℂ E) ∧
      φ.1 ∈ TauCeti.closedForms 𝓘(ℝ, E) E (2 * Module.finrank ℂ E) :=
    (TauCeti.mem_compactlySupportedClosedForms 𝓘(ℝ, E)).mp φ.2
  have hφ_comp :
      IsCompact (_root_.tsupport (α := E [⋀^Fin (2 * Module.finrank ℂ E)]→L[ℝ] ℝ) φ.1.1) :=
    (TauCeti.mem_compactlySupportedForms 𝓘(ℝ, E)).mp hφ_mem.1
  have hφ_closed : TauCeti.mextDeriv φ.1.1 = 0 :=
    (TauCeti.SmoothForm.isClosed_def φ.1).mp
      ((TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero φ.1).mpr
        ((TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero 𝓘(ℝ, E) φ.1).mp hφ_mem.2))
  let n : ℕ := 2 * k - 1
  have hn : 2 * Module.finrank ℂ E = n + 1 := hdim
  have hgen : ∀ (d : ℕ) (hd : d = n + 1)
      (o' : TauCeti.Manifold.Orientation 𝓘(ℝ, E) E (Fin d))
      (φ' : TauCeti.RoughForm 𝓘(ℝ, E) E ℝ d),
      TauCeti.IsSmoothForm 𝓘(ℝ, E) ∞ φ' →
      IsCompact (_root_.tsupport (α := E [⋀^Fin d]→L[ℝ] ℝ) φ') →
      TauCeti.mextDeriv φ' = 0 →
      TauCeti.integralTopForm o' φ' = 1 →
      TauCeti.degree o' o' f = TauCeti.degree o' o' g := by
    intro d hd o' φ' hsm hcmp hcl hint
    subst hd
    let I := 𝓘(ℝ, E)
    let ψ : TauCeti.RoughForm (I.prod (𝓡∂ 1)) (E × Set.Icc (0 : ℝ) 1) ℝ (n + 1) :=
      TauCeti.mpullback (I.prod (𝓡∂ 1)) I F φ'
    have hψ_sm : TauCeti.IsSmoothForm (I.prod (𝓡∂ 1)) ∞ ψ := hsm.mpullback hF
    have hψ_cl : TauCeti.mextDeriv ψ = 0 :=
      (hsm.of_le (by simp)).mextDeriv_mpullback_eq_zero hcl (hF.of_le (by simp))
    have hψ_cmp : IsCompact (_root_.tsupport
        (α := (E × EuclideanSpace ℝ (Fin 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) ψ) :=
      TauCeti.RoughForm.isCompact_tsupport_mpullback hFp hcmp
    let η : TauCeti.RoughForm I E ℝ n := TauCeti.homotopyOperator ψ
    have hη_sm : TauCeti.IsSmoothForm I 1 η := (hψ_sm.of_le (by simp)).homotopyOperator
    have hη_cmp : IsCompact (_root_.tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) η) := by
      have hproj_cmp : IsCompact (Prod.fst ''
          (_root_.tsupport (α := (E × EuclideanSpace ℝ (Fin 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) ψ)) :=
        hψ_cmp.image continuous_fst
      refine hproj_cmp.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal ?_ hproj_cmp.isClosed)
      intro x hx; by_contra hnot; apply hx
      refine TauCeti.homotopyOperator_apply_eq_zero fun t v ↦ ?_
      have hxt : (x, t) ∉ _root_.tsupport
          (α := (E × EuclideanSpace ℝ (Fin 1)) [⋀^Fin (n + 1)]→L[ℝ] ℝ) ψ :=
        fun hmem ↦ hnot ⟨(x, t), hmem, rfl⟩
      rw [image_eq_zero_of_notMem_tsupport hxt]; rfl
    have hstokes : TauCeti.integralTopForm o' (TauCeti.mextDeriv η) = 0 :=
      TauCeti.integralTopForm_mextDeriv_eq_zero o' hη_sm hη_cmp
    have hdη : TauCeti.mextDeriv η =
        TauCeti.mpullback I I g φ' - TauCeti.mpullback I I f φ' := by
      funext z
      rw [TauCeti.mextDeriv_homotopyOperator (hψ_sm.of_le (by simp)) hψ_cl z]
      have hmd0 : MDifferentiable I (I.prod (𝓡∂ 1)) (fun y : E ↦ (y, (0 : Set.Icc (0 : ℝ) 1))) :=
        mdifferentiable_id.prodMk mdifferentiable_const
      have hmd1 : MDifferentiable I (I.prod (𝓡∂ 1)) (fun y : E ↦ (y, (1 : Set.Icc (0 : ℝ) 1))) :=
        mdifferentiable_id.prodMk mdifferentiable_const
      have hFmd : MDifferentiable (I.prod (𝓡∂ 1)) I F := hF.mdifferentiable (by simp)
      have hp0 := congrFun (TauCeti.mpullback_comp hmd0 hFmd φ') z
      have hp1 := congrFun (TauCeti.mpullback_comp hmd1 hFmd φ') z
      rw [show F ∘ (fun y : E ↦ (y, (0 : Set.Icc (0 : ℝ) 1))) = f from funext h₀] at hp0
      rw [show F ∘ (fun y : E ↦ (y, (1 : Set.Icc (0 : ℝ) 1))) = g from funext h₁] at hp1
      simp only [ψ, Pi.sub_apply, hp0, hp1]
    have hgf_int :
        TauCeti.integralTopForm o' (TauCeti.mpullback I I g φ') -
          TauCeti.integralTopForm o' (TauCeti.mpullback I I f φ') = 0 := by
      let bE : Module.Basis (Fin (n + 1)) ℝ E :=
        Module.finBasisOfFinrankEq ℝ E (by simpa using o'.card_eq.symm)
      rw [← TauCeti.integralTopForm_sub_of_integrable o'
        ((hsm.mpullback hg).integrableTopForm
          (TauCeti.RoughForm.isCompact_tsupport_mpullback hgp hcmp) bE)
        ((hsm.mpullback hf).integrableTopForm
          (TauCeti.RoughForm.isCompact_tsupport_mpullback hfp hcmp) bE),
        ← hdη, hstokes]
    have hig := TauCeti.integralTopForm_mpullback_eq_degree_mul o' o' hg hgp hsm hcmp
    have hif := TauCeti.integralTopForm_mpullback_eq_degree_mul o' o' hf hfp hsm hcmp
    rw [hig, hif, hint, mul_one, mul_one] at hgf_int
    exact_mod_cast (sub_eq_zero.mp hgf_int).symm
  exact hgen (2 * Module.finrank ℂ E) hn o φ.1.1 hφ_smooth hφ_comp hφ_closed hφ_int

/-! ### Holomorphic Orientation Positivity and Degree of Diagonal Power Maps -/

private lemma orientationSign_eq_one_of_holomorphic {k : ℕ}
    {F : (Fin k → ℂ) → (Fin k → ℂ)} {z : Fin k → ℂ}
    (hF : DifferentiableAt ℂ F z) (hreg : Surjective (fderiv ℝ F z)) :
    TauCeti.Manifold.Orientation.orientationSign
        (TauCeti.complexManifoldOrientation (Fin k → ℂ) (Fin k → ℂ))
        (TauCeti.complexManifoldOrientation (Fin k → ℂ) (Fin k → ℂ)) F z = 1 := by
  let E := Fin k → ℂ
  let o := TauCeti.complexManifoldOrientation E E
  rw [TauCeti.Manifold.Orientation.orientationSign_eq_one_iff]
  have hbij : Bijective (fderiv ℝ F z) :=
    ⟨LinearMap.injective_iff_surjective.mpr hreg, hreg⟩
  let e : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (fderiv ℝ F z : E →ₗ[ℝ] E) hbij).toContinuousLinearEquiv
  have he_coe : (e : E →L[ℝ] E) = fderiv ℝ F z := by
    ext v; rfl
  have hdet_pos : 0 < LinearMap.det (e : E →ₗ[ℝ] E) := by
    have hdet_eq : LinearMap.det (e : E →ₗ[ℝ] E) =
        Complex.normSq (LinearMap.det (fderiv ℂ F z : E →ₗ[ℂ] E)) := by
      have hres : (e : E →ₗ[ℝ] E) = ((fderiv ℂ F z : E →ₗ[ℂ] E).restrictScalars ℝ) := by
        apply LinearMap.ext; intro v
        have hr := congrArg (fun L : E →L[ℝ] E ↦ L v) (hF.fderiv_restrictScalars ℝ)
        have hev : e v = fderiv ℝ F z v := congrArg (fun L : E →L[ℝ] E ↦ L v) he_coe
        exact hev.trans hr
      rw [hres, LinearMap.det_restrictScalars_eq_normSq]
    have hne : LinearMap.det (e : E →ₗ[ℝ] E) ≠ 0 := by
      have h1 : LinearMap.det (e.symm : E →ₗ[ℝ] E) * LinearMap.det (e : E →ₗ[ℝ] E) = 1 := by
        rw [← LinearMap.det_comp, show (e.symm : E →ₗ[ℝ] E).comp (e : E →ₗ[ℝ] E) = LinearMap.id by
          apply LinearMap.ext; intro v; simp, LinearMap.det_id]
      exact right_ne_zero_of_mul_eq_one h1
    rw [hdet_eq] at hne ⊢
    exact lt_of_le_of_ne (Complex.normSq_nonneg _) hne.symm
  have hpres_e := TauCeti.Manifold.Orientation.isOrientationPreservingAt_of_det_pos o e hdet_pos z
  rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o F z e]
  · rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_coe_eq o o e z e] at hpres_e
    · rw [TauCeti.Manifold.Orientation.orientationAt_eq_orientationAt o (e z) (F z)] at hpres_e
      exact hpres_e
    · apply ContinuousLinearMap.ext; intro v
      simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply,
        NormedSpace.fromTangentSpace_symm_apply]
      exact congrArg (fun L : E →L[ℝ] E ↦ L v) e.toContinuousLinearMap.fderiv.symm
  · apply ContinuousLinearMap.ext; intro v
    simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_symm_apply]
    exact congrArg (fun L : E →L[ℝ] E ↦ L v) he_coe

private lemma degree_eq_card_zeroes_of_holomorphic {k : ℕ} {F : (Fin k → ℂ) → (Fin k → ℂ)}
    (hF_hol : ContDiff ℂ ∞ F) (hF_prop : IsProperMap F)
    (hreg0 : TauCeti.IsRegularValue 𝓘(ℝ, Fin k → ℂ) 𝓘(ℝ, Fin k → ℂ) F 0) :
    ∃ hfin : (F ⁻¹' {(0 : Fin k → ℂ)}).Finite,
      TauCeti.degree
        (TauCeti.complexManifoldOrientation (Fin k → ℂ) (Fin k → ℂ))
        (TauCeti.complexManifoldOrientation (Fin k → ℂ) (Fin k → ℂ)) F =
      (hfin.toFinset.card : ℤ) := by
  let E := Fin k → ℂ
  let o := TauCeti.complexManifoldOrientation E E
  have hF_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F := (hF_hol.restrict_scalars ℝ).contMDiff
  have hfin : (F ⁻¹' {(0 : E)}).Finite := hreg0.finite_preimage_of_isProperMap rfl hF_prop
  refine ⟨hfin, ?_⟩
  rw [TauCeti.degree_eq_degreeAtRegularValue o o hF_sm hF_prop hreg0,
    TauCeti.degreeAtRegularValue_eq_sum_of_finite hfin]
  have hones : ∀ z ∈ hfin.toFinset, TauCeti.Manifold.Orientation.orientationSign o o F z = 1 := by
    intro z hz
    have hz0 : F z = 0 := by simpa using hfin.mem_toFinset.mp hz
    exact orientationSign_eq_one_of_holomorphic (hF_hol.differentiable (by simp) z)
      (TauCeti.isRegularPoint_iff_surjective_fderiv.mp (hreg0.isRegularPoint hz0))
  rw [Finset.sum_congr rfl hones, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma card_roots_of_unity (D : ℕ) (hD : 1 ≤ D) (c : ℂ) (hc : c ≠ 0) :
    {w : ℂ | w ^ D = c}.Finite ∧ Set.ncard {w : ℂ | w ^ D = c} = D := by
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let a : ℂ := Complex.log c
  have hexp_a : Complex.exp a = c := Complex.exp_log hc
  let ζ : Fin D → ℂ := fun j ↦
    Complex.exp ((a + 2 * Real.pi * Complex.I * (j.1 : ℂ)) / (D : ℂ))
  have hζ_mem : ∀ j : Fin D, ζ j ^ D = c := by
    intro j
    rw [← Complex.exp_nat_mul]
    have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (D : ℂ) * ((a + 2 * Real.pi * Complex.I * (j.1 : ℂ)) / (D : ℂ)) =
        a + (j.1 : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hDne]
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one, hexp_a]
  have hζ_inj : Injective ζ := by
    intro j₁ j₂ heq
    rw [Complex.exp_eq_exp_iff_exists_int] at heq
    rcases heq with ⟨n, hn⟩
    have hDne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := congrArg (· * (D : ℂ)) hn
    have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hdiff : ((j₁.1 : ℂ) - (j₂.1 : ℂ)) * (2 * Real.pi * Complex.I) =
        (n : ℂ) * (D : ℂ) * (2 * Real.pi * Complex.I) := by
      have h1 : (a + 2 * Real.pi * Complex.I * (j₁.1 : ℂ)) =
          (a + 2 * Real.pi * Complex.I * (j₂.1 : ℂ)) +
            (n : ℂ) * (2 * Real.pi * Complex.I) * (D : ℂ) := by
        simpa [div_mul_cancel₀ _ hDne, add_mul] using hmul
      linear_combination h1
    have hcast : (j₁.1 : ℂ) - (j₂.1 : ℂ) = (n : ℂ) * (D : ℂ) := mul_right_cancel₀ h2pi hdiff
    have hint : (j₁.1 : ℤ) - (j₂.1 : ℤ) = n * (D : ℤ) := by exact_mod_cast hcast
    have hlt1 : (j₁.1 : ℤ) < (D : ℤ) := Int.ofNat_lt.mpr j₁.isLt
    have hlt2 : (j₂.1 : ℤ) < (D : ℤ) := Int.ofNat_lt.mpr j₂.isLt
    have hn0 : n = 0 := by nlinarith
    subst hn0; apply Fin.ext; omega
  have hdegD : (Polynomial.X ^ D - Polynomial.C c : Polynomial ℂ).natDegree = D := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_X_pow D
    · simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
  have hfin_poly :
      {w : ℂ | w ^ D = c} ⊆ ((Polynomial.X ^ D - Polynomial.C c).roots.toFinset : Set ℂ) := by
    intro w hw
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots]
    · simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero]; exact hw
    · intro h0; rw [h0, Polynomial.natDegree_zero] at hdegD; omega
  have hfin : {w : ℂ | w ^ D = c}.Finite := (Finset.finite_toSet _).subset hfin_poly
  refine ⟨hfin, le_antisymm ?_ ?_⟩
  · calc Set.ncard {w : ℂ | w ^ D = c}
        ≤ Set.ncard ((Polynomial.X ^ D - Polynomial.C c).roots.toFinset : Set ℂ) :=
          Set.ncard_le_ncard hfin_poly (Finset.finite_toSet _)
      _ = (Polynomial.X ^ D - Polynomial.C c).roots.toFinset.card := Set.ncard_coe_finset _
      _ ≤ (Polynomial.X ^ D - Polynomial.C c).roots.card := Multiset.toFinset_card_le _
      _ ≤ (Polynomial.X ^ D - Polynomial.C c).natDegree := Polynomial.card_roots' _
      _ = D := hdegD
  · calc D = Fintype.card (Fin D) := (Fintype.card_fin D).symm
      _ = (Finset.univ.image ζ).card := (Finset.card_image_of_injective _ hζ_inj).symm
      _ = Set.ncard (Set.range ζ) := by
          rw [← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
      _ ≤ Set.ncard {w : ℂ | w ^ D = c} :=
          Set.ncard_le_ncard (by rintro w ⟨j, rfl⟩; exact hζ_mem j) hfin

private lemma degree_diagPowerMap {k D : ℕ} (_hk : 1 ≤ k) (hD : 1 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    TauCeti.degree
        (TauCeti.complexManifoldOrientation (Fin k → ℂ) (Fin k → ℂ))
        (TauCeti.complexManifoldOrientation (Fin k → ℂ) (Fin k → ℂ))
        (fun z : Fin k → ℂ ↦ fun i ↦ (ε : ℂ) * z i ^ D - 1) = (D : ℤ) ^ k := by
  let E := Fin k → ℂ
  let o := TauCeti.complexManifoldOrientation E E
  let H : E → E := fun z i ↦ (ε : ℂ) * z i ^ D - 1
  have hH_hol : ContDiff ℂ ∞ H := by
    rw [contDiff_pi]
    intro i
    have hXi : ContDiff ℂ (∞ : WithTop ℕ∞) (fun z : E ↦ z i) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).contDiff
    exact (contDiff_const.mul (hXi.pow D)).sub contDiff_const
  have hH_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ H :=
    (hH_hol.restrict_scalars ℝ).contMDiff
  have hH_prop : IsProperMap H := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hH_sm.continuous, fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
    let M : ℝ := max 1 ((max R 0 + 1) / ε)
    have hsub : H ⁻¹' K ⊆ Metric.closedBall (0 : E) M := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [pi_norm_le_iff_of_nonneg (le_trans zero_le_one (le_max_left _ _))]
      intro i
      have hHz : ‖H z i‖ ≤ R := by
        have h1 := hR hz
        rw [Metric.mem_closedBall, dist_zero_right] at h1
        exact (norm_le_pi_norm (H z) i).trans h1
      have htri : ε * ‖z i‖ ^ D - 1 ≤ ‖H z i‖ := by
        have h1 : ‖((ε : ℂ) * z i ^ D)‖ - ‖(1 : ℂ)‖ ≤ ‖(ε : ℂ) * z i ^ D - 1‖ :=
          norm_sub_norm_le _ _
        simpa [H, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] using h1
      have hpow : ‖z i‖ ^ D ≤ (max R 0 + 1) / ε := by
        rw [le_div_iff₀ hε]
        linarith [le_max_left R 0]
      by_cases hle1 : ‖z i‖ ≤ 1
      · exact hle1.trans (le_max_left _ _)
      · push Not at hle1
        have hle_pow : ‖z i‖ ≤ ‖z i‖ ^ D := by
          simpa using pow_le_pow_right₀ hle1.le hD
        exact (hle_pow.trans hpow).trans (le_max_right _ _)
    exact (isCompact_closedBall (0 : E) M).of_isClosed_subset
      (hK.isClosed.preimage hH_sm.continuous) hsub
  have hH_fderiv : ∀ z : E,
      fderiv ℂ H z = ContinuousLinearMap.pi fun i ↦
        ((ε : ℂ) * (D : ℂ) * z i ^ (D - 1)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i := by
    intro z
    refine (hasFDerivAt_pi.mpr fun i ↦ ?_).fderiv
    have hp : HasFDerivAt (fun w : E ↦ w i ^ D)
        (((D : ℂ) * z i ^ (D - 1)) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i) z := by
      have h1 : HasDerivAt (fun x : ℂ ↦ x ^ D) ((D : ℂ) * z i ^ (D - 1)) (z i) :=
        hasDerivAt_pow D (z i)
      have hproj : HasFDerivAt (fun w : E ↦ w i)
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i) z :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).hasFDerivAt
      exact h1.comp_hasFDerivAt z hproj
    have h2 := (hp.const_mul (ε : ℂ)).sub_const (1 : ℂ)
    simpa [H, smul_smul, mul_assoc] using h2
  have hreg0 : TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, E) H 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro z hz
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
    intro w
    have hzi_ne : ∀ i : Fin k, z i ≠ 0 := by
      intro i h0
      have hzi := congrFun hz i
      simp only [H, h0, zero_pow (by omega : D ≠ 0), mul_zero, zero_sub] at hzi
      exact neg_ne_zero.mpr one_ne_zero hzi
    have hcoef_ne : ∀ i : Fin k, (ε : ℂ) * (D : ℂ) * z i ^ (D - 1) ≠ 0 := fun i ↦
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne')
        (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero _ (hzi_ne i))
    refine ⟨fun i ↦ w i / ((ε : ℂ) * (D : ℂ) * z i ^ (D - 1)), ?_⟩
    have hres := (hH_hol.differentiable (by simp) z).fderiv_restrictScalars ℝ
    ext i
    have hv := congrArg
      (fun L : E →L[ℝ] E ↦ L (fun j ↦ w j / ((ε : ℂ) * (D : ℂ) * z j ^ (D - 1)))) hres
    have hfi := congrFun hv i
    rw [hH_fderiv z] at hfi
    simp only [ContinuousLinearMap.coe_restrictScalars'] at hfi
    rw [hfi, ContinuousLinearMap.coe_pi']
    simp only [smul_apply, smul_eq_mul]
    exact mul_div_cancel₀ _ (hcoef_ne i)
  obtain ⟨hfin, hdeg_eq⟩ := degree_eq_card_zeroes_of_holomorphic hH_hol hH_prop hreg0
  rw [hdeg_eq]
  let S₀ : Set ℂ := {w : ℂ | w ^ D = ((ε : ℂ)⁻¹)}
  have hpre : H ⁻¹' {(0 : E)} = Set.univ.pi (fun _ : Fin k ↦ S₀) := by
    ext z
    rw [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Set.mem_univ_pi]
    refine forall_congr' fun i ↦ ?_
    change ((ε : ℂ) * z i ^ D - 1 = 0) ↔ z i ^ D = (ε : ℂ)⁻¹
    have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    constructor
    · intro h
      have h1 : (ε : ℂ) * z i ^ D = 1 := sub_eq_zero.mp h
      calc z i ^ D = (ε : ℂ)⁻¹ * ((ε : ℂ) * z i ^ D) := by field_simp [hεc]
        _ = (ε : ℂ)⁻¹ := by rw [h1, mul_one]
    · intro h; rw [h, mul_inv_cancel₀ hεc, sub_self]
  obtain ⟨hfinS₀, hcardS₀⟩ :=
    card_roots_of_unity D hD ((ε : ℂ)⁻¹) (inv_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne'))
  have hcard_pre : hfin.toFinset.card = D ^ k := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hpre]
    have hpi : (Set.univ.pi (fun _ : Fin k ↦ S₀)) =
        ((Fintype.piFinset fun _ : Fin k ↦ hfinS₀.toFinset : Finset E) : Set E) := by
      ext z; simp [S₀]
    rw [hpi, Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hcardS₀]
  exact_mod_cast hcard_pre

/-! ### Holomorphic Bézout Bound for Regular Zeroes -/

/-- **Holomorphic Bézout bound for regular zeroes of a real polynomial map**:
If $P : \mathbb{R}^k \to \mathbb{R}^k$ ($k \ge 1$) is given by polynomials $p_1, \dots, p_k$ of
total degree at most $D - 1$ ($D \ge 1$), then any finite set $S$ of regular zeroes of $P$
($P(x) = 0$ and $DP(x)$ surjective) has cardinality at most $D^k$. -/
theorem card_regular_zeroes_poly_le {k D : ℕ} (hk : 1 ≤ k) (hD : 1 ≤ D)
    (p : Fin k → MvPolynomial (Fin k) ℝ) (hdeg : ∀ i, (p i).totalDegree ≤ D - 1)
    (S : Finset (Fin k → ℝ))
    (hzero : ∀ x ∈ S, ∀ i, MvPolynomial.aeval x (p i) = 0)
    (hreg : ∀ x ∈ S, Surjective (fderiv ℝ (fun y : Fin k →
      ℝ ↦ fun i ↦ MvPolynomial.aeval y (p i)) x)) :
    S.card ≤ D ^ k := by
  classical
  let E := Fin k → ℂ
  let o := TauCeti.complexManifoldOrientation E E
  let P_R : (Fin k → ℝ) → (Fin k → ℝ) := fun x i ↦ MvPolynomial.aeval x (p i)
  let P_C : E → E := fun z i ↦ MvPolynomial.aeval z (p i)
  have hPC_hol : ContDiff ℂ ∞ P_C :=
    contDiff_pi.mpr fun i ↦ contDiff_mvPoly_aeval (𝕜 := ℂ) (p i)
  -- Growth bound: `‖P_C z‖ ≤ C * (1 + ‖z‖^(D - 1))`
  have hgrowth : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : E, ‖P_C z‖ ≤ C * (1 + ‖z‖ ^ (D - 1)) := by
    choose Ci hCi_nn hCi using fun i : Fin k ↦ norm_mvPoly_aeval_le (p i) (hdeg i)
    have hsum_nn : 0 ≤ ∑ i : Fin k, Ci i := Finset.sum_nonneg fun i _ ↦ hCi_nn i
    refine ⟨∑ i : Fin k, Ci i, hsum_nn, fun z ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg hsum_nn (by positivity))).mpr fun i ↦
        (hCi i z).trans (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ hCi_nn j) (Finset.mem_univ i)) (by positivity))⟩
  obtain ⟨C_P, hCP_nn, hCP⟩ := hgrowth
  -- Embed each `x ∈ S` into `ℂ^k`
  let emb : (Fin k → ℝ) → E := fun x i ↦ (x i : ℂ)
  have hemb_inj : Injective emb :=
    fun x y h ↦ funext fun i ↦ Complex.ofReal_injective (congrFun h i)
  have hPC_zero : ∀ x ∈ S, P_C (emb x) = 0 := by
    intro x hx
    ext i
    change MvPolynomial.aeval (emb x) (p i) = 0
    rw [mvPoly_aeval_ofReal x (p i), hzero x hx i, Complex.ofReal_zero]
  have hPC_inv : ∀ x ∈ S, ∃ L : E ≃L[ℂ] E, (L : E →L[ℂ] E) = fderiv ℂ P_C (emb x) := by
    intro x hx
    have hPR_fderiv : fderiv ℝ P_R x = ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin k, (MvPolynomial.aeval x (MvPolynomial.pderiv j (p i))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j :=
      (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_mvPoly_aeval (𝕜 := ℝ) (p i) x).fderiv
    have hPC_fderiv : fderiv ℂ P_C (emb x) = ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin k, (MvPolynomial.aeval (emb x) (MvPolynomial.pderiv j (p i))) •
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) j :=
      (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_mvPoly_aeval (𝕜 := ℂ) (p i) (emb x)).fderiv
    have hbij_R : Bijective (fderiv ℝ P_R x) :=
      ⟨LinearMap.injective_iff_surjective.mpr (hreg x hx), hreg x hx⟩
    have hinj_C : Injective (fderiv ℂ P_C (emb x)) := by
      intro v₁ v₂ hv
      have hv0 : fderiv ℂ P_C (emb x) (v₁ - v₂) = 0 := by rw [map_sub, hv, sub_self]
      let vRe : Fin k → ℝ := fun j ↦ (v₁ j - v₂ j).re
      let vIm : Fin k → ℝ := fun j ↦ (v₁ j - v₂ j).im
      have hre_im : ∀ i : Fin k,
          (fderiv ℂ P_C (emb x) (v₁ - v₂) i) =
            ((fderiv ℝ P_R x vRe i : ℝ) : ℂ) + Complex.I * ((fderiv ℝ P_R x vIm i : ℝ) : ℂ) := by
        intro i
        rw [hPC_fderiv, hPR_fderiv, ContinuousLinearMap.coe_pi', ContinuousLinearMap.coe_pi']
        simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
          Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mvPoly_aeval_ofReal x (MvPolynomial.pderiv j (p i)), ContinuousLinearMap.proj_apply,
          Pi.sub_apply]
        have hsplit : v₁ j - v₂ j = (vRe j : ℂ) + (vIm j : ℂ) * Complex.I :=
          (Complex.re_add_im (v₁ j - v₂ j)).symm
        rw [hsplit]; ring
      have hRe0 : fderiv ℝ P_R x vRe = 0 := by
        ext i; have hi := congrArg Complex.re (congrFun hv0 i); rw [hre_im i] at hi
        change fderiv ℝ P_R x vRe i = 0
        have h0re : ((0 : E) i).re = 0 := Complex.zero_re
        simpa [h0re] using hi
      have hIm0 : fderiv ℝ P_R x vIm = 0 := by
        ext i; have hi := congrArg Complex.im (congrFun hv0 i); rw [hre_im i] at hi
        change fderiv ℝ P_R x vIm i = 0
        have h0im : ((0 : E) i).im = 0 := Complex.zero_im
        simpa [h0im] using hi
      have hvRe0 : vRe = 0 := hbij_R.1 (hRe0.trans (map_zero _).symm)
      have hvIm0 : vIm = 0 := hbij_R.1 (hIm0.trans (map_zero _).symm)
      ext j
      apply Complex.ext
      · exact sub_eq_zero.mp (by simpa [vRe] using congrFun hvRe0 j)
      · exact sub_eq_zero.mp (by simpa [vIm] using congrFun hvIm0 j)
    have hbij_C : Bijective (fderiv ℂ P_C (emb x)) :=
      ⟨hinj_C, LinearMap.injective_iff_surjective.mp hinj_C⟩
    exact ⟨(LinearEquiv.ofBijective (fderiv ℂ P_C (emb x) : E →ₗ[ℂ] E)
      hbij_C).toContinuousLinearEquiv, by ext v; rfl⟩
  -- For each `x ∈ S`, choose a small ball radius `ρ_x > 0` where `z ↦ z - L_x⁻¹(P_C z)` is
  -- 1/4-Lipschitz and balls are pairwise disjoint
  have hlocal : ∀ x ∈ S,
      ∃ (L : E ≃L[ℂ] E) (ρ : ℝ), 0 < ρ ∧
        (L : E →L[ℂ] E) = fderiv ℂ P_C (emb x) ∧
        (∀ y ∈ S, y ≠ x → 2 * ρ < ‖emb x - emb y‖) ∧
        (∀ z ∈ Metric.closedBall (emb x) ρ,
          ‖fderiv ℂ (fun u ↦ u - L.symm (P_C u)) z‖ ≤ (1 : ℝ) / 4) := by
    intro x hx
    obtain ⟨L, hL⟩ := hPC_inv x hx
    let G : E → E := fun u ↦ u - L.symm (P_C u)
    have hG_cd : ContDiff ℂ 1 G :=
      contDiff_id.sub (L.symm.contDiff.comp (hPC_hol.of_le (by simp)))
    have hG_fderiv0 : fderiv ℂ G (emb x) = 0 := by
      have h1 : HasFDerivAt G (ContinuousLinearMap.id ℂ E - L.symm.toContinuousLinearMap.comp
          (fderiv ℂ P_C (emb x))) (emb x) :=
        (hasFDerivAt_id (emb x)).sub
          (L.symm.hasFDerivAt.comp (emb x) (hPC_hol.differentiable (by simp) (emb x)).hasFDerivAt)
      rw [h1.fderiv, ← hL]
      ext v; simp
    have hloc : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ z ∈ Metric.ball (emb x) r₁, ‖fderiv ℂ G z‖ < (1 : ℝ) / 4 :=
      Metric.eventually_nhds_iff_ball.mp
        ((continuous_norm.continuousAt.comp
            (hG_cd.continuous_fderiv one_ne_zero).continuousAt).eventually
          (gt_mem_nhds (by dsimp only [Function.comp_apply]; rw [hG_fderiv0, norm_zero]; norm_num)))
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := hloc
    have hsep : ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ y ∈ S, y ≠ x → 2 * r₂ < ‖emb x - emb y‖ := by
      by_cases hne : (S.erase x).Nonempty
      · let dmin := ((S.erase x).image (fun y ↦ ‖emb x - emb y‖)).min' (hne.image _)
        have hdmin_pos : 0 < dmin := by
          obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp
            (Finset.min'_mem ((S.erase x).image (fun y ↦ ‖emb x - emb y‖)) (hne.image _))
          dsimp only [dmin]; rw [← hy_eq, norm_pos_iff, sub_ne_zero]
          exact fun h ↦ (Finset.mem_erase.mp hy).1 (hemb_inj h).symm
        refine ⟨dmin / 4, by positivity, fun y hy hyne ↦ ?_⟩
        have hle : dmin ≤ ‖emb x - emb y‖ :=
          Finset.min'_le _ _ (Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyne, hy⟩, rfl⟩)
        linarith
      · exact ⟨1, zero_lt_one, fun y hy hyne ↦
          (Finset.not_nonempty_iff_eq_empty.mp hne ▸ Finset.mem_erase.mpr ⟨hyne, hy⟩ |>
            Finset.notMem_empty _).elim⟩
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := hsep
    refine ⟨L, min (r₁ / 2) r₂, lt_min (by positivity) hr₂_pos, hL,
      fun y hy hyne ↦ lt_of_le_of_lt (by linarith [min_le_right (r₁ / 2) r₂]) (hr₂ y hy hyne),
      fun z hz ↦ (hr₁ z (by
        rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hz
        linarith [min_le_left (r₁ / 2) r₂])).le⟩
  -- Choose uniform small `ε > 0` and `η > 0` across the finite set `S`
  choose L_of ρ_of hρ_pos hL_eq hsep_of hlip_of using
    fun x : S ↦ hlocal x.1 x.2
  have hex_eps_eta : ∃ (ε η : ℝ), 0 < ε ∧ 0 < η ∧
      ∀ x : S,
        ε * ‖(L_of x).symm.toContinuousLinearMap‖ *
            ((D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1)) ≤ 1 / 4 ∧
        ‖(L_of x).symm.toContinuousLinearMap‖ *
            (ε * ‖emb x.1‖ ^ D + η) ≤ ρ_of x / 2 := by
    have hpow_nn : ∀ y : S, 0 ≤ (D : ℝ) * (‖emb y.1‖ + ρ_of y) ^ (D - 1) := fun y ↦
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (add_nonneg (norm_nonneg _) (hρ_pos y).le) _)
    let B : ℝ := 1 + ∑ x : S,
      (‖(L_of x).symm.toContinuousLinearMap‖ *
        ((D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1) + ‖emb x.1‖ ^ D + 1))
    have hB_pos : 0 < B := by
      have : 0 ≤ ∑ x : S, (‖(L_of x).symm.toContinuousLinearMap‖ *
        ((D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1) + ‖emb x.1‖ ^ D + 1)) :=
        Finset.sum_nonneg fun x _ ↦
          mul_nonneg (norm_nonneg _) (by linarith [hpow_nn x, pow_nonneg (norm_nonneg (emb x.1)) D])
      linarith
    have hρmin : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ x : S, ρ₀ ≤ ρ_of x := by
      by_cases hSne : (Finset.univ : Finset S).Nonempty
      · refine ⟨(Finset.univ.image ρ_of).min' (hSne.image _), ?_, ?_⟩
        · obtain ⟨x, _, hx_eq⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image ρ_of) (hSne.image ρ_of))
          rw [← hx_eq]; exact hρ_pos x
        · intro x; exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩)
      · exact ⟨1, zero_lt_one, fun x ↦ (hSne ⟨x, Finset.mem_univ x⟩).elim⟩
    obtain ⟨ρ₀, hρ₀_pos, hρ₀⟩ := hρmin
    let ε := min (1 / (4 * B)) (ρ₀ / (4 * B))
    let η := ρ₀ / (4 * B)
    have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
    have hη_pos : 0 < η := by positivity
    refine ⟨ε, η, hε_pos, hη_pos, fun x ↦ ?_⟩
    have hterm_le : ‖(L_of x).symm.toContinuousLinearMap‖ *
        ((D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1) + ‖emb x.1‖ ^ D + 1) ≤ B := by
      have hs := Finset.single_le_sum
        (f := fun y : S ↦ ‖(L_of y).symm.toContinuousLinearMap‖ *
          ((D : ℝ) * (‖emb y.1‖ + ρ_of y) ^ (D - 1) + ‖emb y.1‖ ^ D + 1))
        (fun y _ ↦ mul_nonneg (norm_nonneg _)
          (by linarith [hpow_nn y, pow_nonneg (norm_nonneg (emb y.1)) D])) (Finset.mem_univ x)
      linarith
    have hK_nn : 0 ≤ ‖(L_of x).symm.toContinuousLinearMap‖ := norm_nonneg _
    have h1 : ‖(L_of x).symm.toContinuousLinearMap‖ *
        ((D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1)) ≤ B := by
      have : (D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1) ≤
          (D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1) + ‖emb x.1‖ ^ D + 1 := by
        linarith [pow_nonneg (norm_nonneg (emb x.1)) D]
      exact (mul_le_mul_of_nonneg_left this hK_nn).trans hterm_le
    have h2 : ‖(L_of x).symm.toContinuousLinearMap‖ * ‖emb x.1‖ ^ D ≤ B := by
      have : ‖emb x.1‖ ^ D ≤
          (D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1) + ‖emb x.1‖ ^ D + 1 := by linarith [hpow_nn x]
      exact (mul_le_mul_of_nonneg_left this hK_nn).trans hterm_le
    have h3 : ‖(L_of x).symm.toContinuousLinearMap‖ ≤ B := by
      have : (1 : ℝ) ≤ (D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1) + ‖emb x.1‖ ^ D + 1 := by
        linarith [hpow_nn x, pow_nonneg (norm_nonneg (emb x.1)) D]
      simpa using (mul_le_mul_of_nonneg_left this hK_nn).trans hterm_le
    constructor
    · calc ε * ‖(L_of x).symm.toContinuousLinearMap‖ * ((D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1))
          = ε * (‖(L_of x).symm.toContinuousLinearMap‖ *
              ((D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1))) := by ring
        _ ≤ (1 / (4 * B)) * B :=
            mul_le_mul (min_le_left _ _) h1 (mul_nonneg hK_nn (hpow_nn x)) (by positivity)
        _ = 1 / 4 := by field_simp [hB_pos.ne']
    · calc ‖(L_of x).symm.toContinuousLinearMap‖ * (ε * ‖emb x.1‖ ^ D + η)
          = ε * (‖(L_of x).symm.toContinuousLinearMap‖ * ‖emb x.1‖ ^ D) +
              η * ‖(L_of x).symm.toContinuousLinearMap‖ := by ring
        _ ≤ (ρ₀ / (4 * B)) * B + (ρ₀ / (4 * B)) * B :=
            add_le_add (mul_le_mul (min_le_right _ _) h2 (by positivity) (by positivity))
              (mul_le_mul_of_nonneg_left h3 hη_pos.le)
        _ = ρ₀ / 2 := by field_simp [hB_pos.ne']; ring
        _ ≤ ρ_of x / 2 := by linarith [hρ₀ x]
  obtain ⟨ε, η, hε_pos, hη_pos, hεη⟩ := hex_eps_eta
  -- Pick `w ∈ ball 0 η` that is a regular value of `Q(z) = ε * z^D + P_C(z)` via Sard
  let Q : E → E := fun z i ↦ (ε : ℂ) * z i ^ D + P_C z i
  have hQ_hol : ContDiff ℂ ∞ Q :=
    (contDiff_pi.mpr fun i ↦
      contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).contDiff.pow D)).add
      hPC_hol
  have hQ_smR : ContDiff ℝ (∞ : ℕ∞ω) Q :=
    (hQ_hol.restrict_scalars ℝ).of_le (by simp)
  have hdense : Dense (Q '' {z : E | ¬ Surjective (fderiv ℝ Q z)})ᶜ :=
    hQ_smR.dense_compl_image_criticalPoints (by simp)
  obtain ⟨w, hw_ball, hw_reg⟩ :=
    hdense.inter_open_nonempty (Metric.ball (0 : E) η) Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self hη_pos⟩
  have hw_norm : ‖w‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
  let F₁ : E → E := fun z ↦ Q z - w
  -- Each `x : S` yields a root `z^* ∈ closedBall (emb x) (ρ_of x)` of `F₁` via Banach fixed point
  have hex_root : ∀ x : S, ∃ z ∈ Metric.closedBall (emb x.1) (ρ_of x), F₁ z = 0 := by
    intro x
    let T : E → E := fun z ↦ z - (L_of x).symm (F₁ z)
    have hT_cd : ContDiff ℂ 1 T :=
      contDiff_id.sub ((L_of x).symm.contDiff.comp ((hQ_hol.of_le (by simp)).sub contDiff_const))
    have hT_fderiv_le : ∀ z ∈ Metric.closedBall (emb x.1) (ρ_of x),
        ‖fderiv ℂ T z‖ ≤ (1 : ℝ) / 2 := by
      intro z hz
      have hdecomp : T = (fun u ↦ u - (L_of x).symm (P_C u)) -
          (fun u ↦ (L_of x).symm (fun i ↦ (ε : ℂ) * u i ^ D - w i)) := by
        ext u i
        have hadd : F₁ u = P_C u + (fun j ↦ (ε : ℂ) * u j ^ D - w j) := by
          ext j; change (ε : ℂ) * u j ^ D + P_C u j - w j = P_C u j + ((ε : ℂ) * u j ^ D - w j)
          ring
        have hsub : (L_of x).symm (F₁ u) i =
            (L_of x).symm (P_C u) i + (L_of x).symm (fun j ↦ (ε : ℂ) * u j ^ D - w j) i := by
          rw [hadd, map_add]; rfl
        change u i - (L_of x).symm (F₁ u) i =
          (u i - (L_of x).symm (P_C u) i) - (L_of x).symm (fun j ↦ (ε : ℂ) * u j ^ D - w j) i
        linear_combination -hsub
      have hd1 : DifferentiableAt ℂ (fun u ↦ u - (L_of x).symm (P_C u)) z :=
        differentiableAt_id.sub
          ((L_of x).symm.differentiableAt.comp z (hPC_hol.differentiable (by simp) z))
      have hd_pow : HasFDerivAt (fun u : E ↦ fun i ↦ (ε : ℂ) * u i ^ D - w i)
          (ContinuousLinearMap.pi fun i ↦
            ((ε : ℂ) * (D : ℂ) * z i ^ (D - 1)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i) z := by
        refine hasFDerivAt_pi.mpr fun i ↦ ?_
        have hproj : HasFDerivAt (fun u : E ↦ u i)
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i) z :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).hasFDerivAt
        have hp : HasFDerivAt (fun u : E ↦ u i ^ D)
            (((D : ℂ) * z i ^ (D - 1)) •
              ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i) z :=
          (hasDerivAt_pow D (z i)).comp_hasFDerivAt z hproj
        simpa [smul_smul, mul_assoc] using (hp.const_mul (ε : ℂ)).sub_const (w i)
      have hd2 : HasFDerivAt (fun u ↦ (L_of x).symm (fun i ↦ (ε : ℂ) * u i ^ D - w i))
          ((L_of x).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i ↦
              ((ε : ℂ) * (D : ℂ) * z i ^ (D - 1)) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i)) z :=
        (L_of x).symm.hasFDerivAt.comp z hd_pow
      rw [hdecomp, fderiv_sub hd1 hd2.differentiableAt, hd2.fderiv]
      have hpow_nn : 0 ≤ (D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1) :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (add_nonneg (norm_nonneg _) (hρ_pos x).le) _)
      have hnorm_pow : ‖ContinuousLinearMap.pi fun i : Fin k ↦
          ((ε : ℂ) * (D : ℂ) * z i ^ (D - 1)) •
            ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i‖ ≤
          ε * ((D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1)) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε_pos.le hpow_nn) fun v ↦ ?_
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hε_pos.le hpow_nn) (norm_nonneg _))]
        intro i
        rw [ContinuousLinearMap.coe_pi']
        simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos, Complex.norm_natCast]
        have hzi : ‖z i‖ ≤ ‖emb x.1‖ + ρ_of x := by
          have hz_le : ‖z‖ ≤ ‖emb x.1‖ + ρ_of x := by
            rw [Metric.mem_closedBall, dist_eq_norm] at hz
            calc ‖z‖ = ‖(z - emb x.1) + emb x.1‖ := by abel_nf
              _ ≤ ‖z - emb x.1‖ + ‖emb x.1‖ := norm_add_le _ _
              _ ≤ ρ_of x + ‖emb x.1‖ := by linarith
              _ = ‖emb x.1‖ + ρ_of x := add_comm _ _
          exact (norm_le_pi_norm z i).trans hz_le
        calc ε * (D : ℝ) * ‖z i‖ ^ (D - 1) * ‖v i‖
            = ε * ((D : ℝ) * ‖z i‖ ^ (D - 1)) * ‖v i‖ := by ring
          _ ≤ ε * ((D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1)) * ‖v‖ :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzi _)
                  (Nat.cast_nonneg _)) hε_pos.le)
                (norm_le_pi_norm v i) (norm_nonneg _) (mul_nonneg hε_pos.le hpow_nn)
      have h2le : ‖(L_of x).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi fun i ↦
              ((ε : ℂ) * (D : ℂ) * z i ^ (D - 1)) •
                ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i)‖ ≤ 1 / 4 := by
        calc ‖(L_of x).symm.toContinuousLinearMap.comp _‖
            ≤ ‖(L_of x).symm.toContinuousLinearMap‖ * _ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖(L_of x).symm.toContinuousLinearMap‖ *
                (ε * ((D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1))) :=
              mul_le_mul_of_nonneg_left hnorm_pow (norm_nonneg _)
          _ = ε * ‖(L_of x).symm.toContinuousLinearMap‖ *
                ((D : ℝ) * (‖emb x.1‖ + ρ_of x) ^ (D - 1)) := by ring
          _ ≤ 1 / 4 := (hεη x).1
      calc ‖fderiv ℂ (fun u ↦ u - (L_of x).symm (P_C u)) z - _‖
          ≤ ‖fderiv ℂ (fun u ↦ u - (L_of x).symm (P_C u)) z‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (hlip_of x z hz) h2le
        _ = 1 / 2 := by norm_num
    have hT_lip : LipschitzOnWith (1 / 2 : NNReal) T (Metric.closedBall (emb x.1) (ρ_of x)) := by
      refine Convex.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℂ)
        (fun z _ ↦ hT_cd.differentiable one_ne_zero z)
        (fun z hz ↦ ?_) (convex_closedBall (emb x.1) (ρ_of x))
      exact_mod_cast hT_fderiv_le z hz
    have hT_x : ‖T (emb x.1) - emb x.1‖ ≤ ρ_of x / 2 := by
      have hFx : F₁ (emb x.1) = (fun i ↦ (ε : ℂ) * (emb x.1 i) ^ D - w i) := by
        ext i
        change ((ε : ℂ) * (emb x.1 i) ^ D + P_C (emb x.1) i) - w i = _
        have h0 : P_C (emb x.1) i = 0 := congrFun (hPC_zero x.1 x.2) i
        rw [h0, add_zero]
      have hnormFx : ‖F₁ (emb x.1)‖ ≤ ε * ‖emb x.1‖ ^ D + η := by
        rw [hFx, pi_norm_le_iff_of_nonneg (by positivity)]
        intro i
        calc ‖(ε : ℂ) * (emb x.1 i) ^ D - w i‖
            ≤ ‖(ε : ℂ) * (emb x.1 i) ^ D‖ + ‖w i‖ := norm_sub_le _ _
          _ = ε * ‖emb x.1 i‖ ^ D + ‖w i‖ := by
              simp [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
          _ ≤ ε * ‖emb x.1‖ ^ D + η := by
              gcongr
              · exact norm_le_pi_norm (emb x.1) i
              · exact (norm_le_pi_norm w i).trans hw_norm.le
      calc ‖T (emb x.1) - emb x.1‖
          = ‖(L_of x).symm (F₁ (emb x.1))‖ := by simp [T]
        _ ≤ ‖(L_of x).symm.toContinuousLinearMap‖ * ‖F₁ (emb x.1)‖ :=
            ContinuousLinearMap.le_opNorm (L_of x).symm.toContinuousLinearMap (F₁ (emb x.1))
        _ ≤ ‖(L_of x).symm.toContinuousLinearMap‖ * (ε * ‖emb x.1‖ ^ D + η) :=
            mul_le_mul_of_nonneg_left hnormFx (norm_nonneg _)
        _ ≤ ρ_of x / 2 := (hεη x).2
    have hT_maps : Set.MapsTo T (Metric.closedBall (emb x.1) (ρ_of x))
        (Metric.closedBall (emb x.1) (ρ_of x)) := by
      intro z hz
      have hlip_z : ‖T z - T (emb x.1)‖ ≤ (1 / 2 : ℝ) * ‖z - emb x.1‖ := by
        have := hT_lip.dist_le_mul z hz (emb x.1) (Metric.mem_closedBall_self (hρ_pos x).le)
        simpa [dist_eq_norm] using this
      rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
      calc ‖T z - emb x.1‖
          = ‖(T z - T (emb x.1)) + (T (emb x.1) - emb x.1)‖ := by abel_nf
        _ ≤ ‖T z - T (emb x.1)‖ + ‖T (emb x.1) - emb x.1‖ := norm_add_le _ _
        _ ≤ (1 / 2 : ℝ) * ρ_of x + ρ_of x / 2 := by nlinarith
        _ = ρ_of x := by ring
    have hcontr : ContractingWith (1 / 2 : NNReal)
        (hT_maps.restrict T (Metric.closedBall (emb x.1) (ρ_of x))
          (Metric.closedBall (emb x.1) (ρ_of x))) :=
      ⟨by norm_num, fun a b ↦ hT_lip a.2 b.2⟩
    obtain ⟨z, hz_mem, hz_fix, -, -⟩ := ContractingWith.exists_fixedPoint'
      (Metric.isClosed_closedBall.isComplete) hT_maps hcontr
      (Metric.mem_closedBall_self (hρ_pos x).le) (edist_ne_top _ _)
    refine ⟨z, hz_mem, ?_⟩
    have hL0 : (L_of x).symm (F₁ z) = 0 := by
      have hfix : z - (L_of x).symm (F₁ z) = z := hz_fix
      exact sub_eq_self.mp hfix
    exact (L_of x).symm.injective (hL0.trans (map_zero _).symm)
  choose z_of hz_ball hz_zero using hex_root
  -- The `S.card` roots `z_of x` are pairwise distinct because the balls are disjoint
  have hz_inj : Injective z_of := by
    intro x₁ x₂ heq
    by_contra hne
    have hne' : x₁.1 ≠ x₂.1 := fun h ↦ hne (Subtype.ext h)
    have hsep1 := hsep_of x₁ x₂.1 x₂.2 hne'.symm
    have hsep2 := hsep_of x₂ x₁.1 x₁.2 hne'
    have hd1 : ‖z_of x₁ - emb x₁.1‖ ≤ ρ_of x₁ := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hz_ball x₁
    have hd2 : ‖z_of x₁ - emb x₂.1‖ ≤ ρ_of x₂ := by
      rw [heq]; simpa [Metric.mem_closedBall, dist_eq_norm] using hz_ball x₂
    have htri : ‖emb x₁.1 - emb x₂.1‖ ≤ ρ_of x₁ + ρ_of x₂ := by
      calc ‖emb x₁.1 - emb x₂.1‖
          = ‖(emb x₁.1 - z_of x₁) + (z_of x₁ - emb x₂.1)‖ := by abel_nf
        _ ≤ ‖emb x₁.1 - z_of x₁‖ + ‖z_of x₁ - emb x₂.1‖ := norm_add_le _ _
        _ = ‖z_of x₁ - emb x₁.1‖ + ‖z_of x₁ - emb x₂.1‖ := by rw [norm_sub_rev]
        _ ≤ ρ_of x₁ + ρ_of x₂ := add_le_add hd1 hd2
    rw [norm_sub_rev] at hsep2
    linarith
  -- Proper homotopy from `H(z) = ε z^D - 1` to `F₁(z) = ε z^D + P_C(z) - w`
  let H₀ : E → E := fun z i ↦ (ε : ℂ) * z i ^ D - 1
  let Hom : E × Set.Icc (0 : ℝ) 1 → E := fun p i ↦
    (ε : ℂ) * p.1 i ^ D + ((p.2 : ℝ) : ℂ) * (P_C p.1 i - w i) -
      ((1 - (p.2 : ℝ) : ℝ) : ℂ)
  have hHom_cd : ContMDiff (𝓘(ℝ, E).prod (𝓡∂ 1)) 𝓘(ℝ, E) ∞ Hom := by
    have hcdR : ContDiff ℝ ∞ (fun p : E × ℝ ↦ fun i : Fin k ↦
        (ε : ℂ) * p.1 i ^ D + ((p.2 : ℝ) : ℂ) * (P_C p.1 i - w i) - ((1 - p.2 : ℝ) : ℂ)) := by
      rw [contDiff_pi]; intro i
      have h1 : ContDiff ℝ ∞ (fun p : E × ℝ ↦ (ε : ℂ) * p.1 i ^ D) := contDiff_const.mul
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℂ) i).contDiff).comp
          contDiff_fst).pow D)
      have h2 : ContDiff ℝ ∞ (fun p : E × ℝ ↦ ((p.2 : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp contDiff_snd
      have h3 : ContDiff ℝ ∞ (fun p : E × ℝ ↦ P_C p.1 i - w i) :=
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℂ) i).contDiff).comp
          (hPC_hol.restrict_scalars ℝ)).comp contDiff_fst).sub contDiff_const
      have h4 : ContDiff ℝ ∞ (fun p : E × ℝ ↦ ((1 - p.2 : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_snd)
      exact (h1.add (h2.mul h3)).sub h4
    exact hcdR.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
  have hHom_prop : IsProperMap Hom := by
    refine isProperMap_of_coercive_prod hHom_cd.continuous fun R ↦ ?_
    let M : ℝ := max 1 ((max R 0 + 1 + ‖w‖ + 2 * C_P + 1) / ε)
    refine ⟨M, fun z t hzM ↦ ?_⟩
    have hz_gt1 : 1 < ‖z‖ := lt_of_le_of_lt (le_max_left _ _) hzM
    -- Pick coordinate `i₀` achieving `‖z‖`
    have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, -, hi₀_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin k ↦ ‖z i‖) hk_ne
    have hzi₀ : ‖z i₀‖ = ‖z‖ := by
      refine le_antisymm (norm_le_pi_norm z i₀) ?_
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; exact hi₀_max i (Finset.mem_univ i)
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hnorm_t : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]; exact ht1
    have hnorm_1mt : ‖((1 - (t : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; linarith
    have hPC_le : ‖P_C z i₀‖ ≤ C_P * (1 + ‖z‖ ^ (D - 1)) :=
      (norm_le_pi_norm (P_C z) i₀).trans (hCP z)
    have hw_le : ‖w i₀‖ ≤ ‖w‖ := norm_le_pi_norm w i₀
    have hrem : ‖((t : ℝ) : ℂ) * (P_C z i₀ - w i₀) - ((1 - (t : ℝ) : ℝ) : ℂ)‖ ≤
        (C_P * (1 + ‖z‖ ^ (D - 1)) + ‖w‖) + 1 := by
      calc ‖((t : ℝ) : ℂ) * (P_C z i₀ - w i₀) - ((1 - (t : ℝ) : ℝ) : ℂ)‖
          ≤ ‖((t : ℝ) : ℂ) * (P_C z i₀ - w i₀)‖ + ‖((1 - (t : ℝ) : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 * (‖P_C z i₀‖ + ‖w i₀‖) + 1 := by
            rw [norm_mul]
            exact add_le_add
              (mul_le_mul hnorm_t (norm_sub_le _ _) (norm_nonneg _) zero_le_one) hnorm_1mt
        _ ≤ (C_P * (1 + ‖z‖ ^ (D - 1)) + ‖w‖) + 1 := by linarith
    have htri : ε * ‖z‖ ^ D - ((C_P * (1 + ‖z‖ ^ (D - 1)) + ‖w‖) + 1) ≤ ‖Hom (z, t) i₀‖ := by
      have h1 : ‖(ε : ℂ) * z i₀ ^ D‖ -
          ‖-((t : ℝ) : ℂ) * (P_C z i₀ - w i₀) + ((1 - (t : ℝ) : ℝ) : ℂ)‖ ≤ ‖Hom (z, t) i₀‖ := by
        have := norm_sub_norm_le ((ε : ℂ) * z i₀ ^ D)
          (-((t : ℝ) : ℂ) * (P_C z i₀ - w i₀) + ((1 - (t : ℝ) : ℝ) : ℂ))
        convert this using 2
        simp only [Hom]; ring
      have h2 : ‖-((t : ℝ) : ℂ) * (P_C z i₀ - w i₀) + ((1 - (t : ℝ) : ℝ) : ℂ)‖ =
          ‖((t : ℝ) : ℂ) * (P_C z i₀ - w i₀) - ((1 - (t : ℝ) : ℝ) : ℂ)‖ := by
        rw [← norm_neg]; congr 1; ring
      rw [h2, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos,
        hzi₀] at h1
      linarith
    have hpow_fac : ‖z‖ ^ D = ‖z‖ * ‖z‖ ^ (D - 1) := by
      conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ, mul_comm]
    have hpow_ge1 : 1 ≤ ‖z‖ ^ (D - 1) := one_le_pow₀ hz_gt1.le
    have hM_ge : (max R 0 + 1 + ‖w‖ + 2 * C_P + 1) / ε < ‖z‖ :=
      lt_of_le_of_lt (le_max_right _ _) hzM
    have hεz : max R 0 + 1 + ‖w‖ + 2 * C_P + 1 < ε * ‖z‖ := by
      rw [div_lt_iff₀ hε_pos] at hM_ge; linarith
    have hfin_lt : R < ε * ‖z‖ ^ D - ((C_P * (1 + ‖z‖ ^ (D - 1)) + ‖w‖) + 1) := by
      rw [hpow_fac]
      have hC_step : C_P * (1 + ‖z‖ ^ (D - 1)) ≤ 2 * C_P * ‖z‖ ^ (D - 1) := by nlinarith
      have hterm : (max R 0 + 1 + ‖w‖ + 2 * C_P + 1) * ‖z‖ ^ (D - 1) <
          (ε * ‖z‖) * ‖z‖ ^ (D - 1) :=
        mul_lt_mul_of_pos_right hεz (by positivity)
      have hlow : R + (2 * C_P * ‖z‖ ^ (D - 1) + ‖w‖ + 1) ≤
          (max R 0 + 1 + ‖w‖ + 2 * C_P + 1) * ‖z‖ ^ (D - 1) := by
        nlinarith [le_max_left R 0, le_max_right R 0, norm_nonneg w]
      linarith
    exact lt_of_lt_of_le hfin_lt (htri.trans (norm_le_pi_norm (Hom (z, t)) i₀))
  have hF₁_hol : ContDiff ℂ ∞ F₁ := hQ_hol.sub contDiff_const
  have hF₁_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F₁ := (hF₁_hol.restrict_scalars ℝ).contMDiff
  have hH₀_sm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ H₀ :=
    ((contDiff_pi.mpr fun i ↦
      (contDiff_const.mul
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).contDiff.pow D)).sub
        contDiff_const).restrict_scalars ℝ).contMDiff
  have hslice_prop : ∀ c : Set.Icc (0 : ℝ) 1, IsProperMap (fun z : E ↦ Hom (z, c)) := by
    intro c
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hHom_cd.continuous.comp (continuous_id.prodMk continuous_const), fun K hK ↦ ?_⟩
    have hcomp : IsCompact (Prod.fst '' (Hom ⁻¹' K)) :=
      (hHom_prop.isCompact_preimage hK).image continuous_fst
    refine hcomp.of_isClosed_subset
      (hK.isClosed.preimage (hHom_cd.continuous.comp (continuous_id.prodMk continuous_const)))
      fun z hz ↦ ⟨(z, c), hz, rfl⟩
  have hF₁_eq : F₁ = fun z : E ↦ Hom (z, (1 : Set.Icc (0 : ℝ) 1)) := by
    ext z i; change ((ε : ℂ) * z i ^ D + P_C z i) - w i = _; simp [Hom]; ring
  have hH₀_eq : H₀ = fun z : E ↦ Hom (z, (0 : Set.Icc (0 : ℝ) 1)) := by
    ext z i; simp [H₀, Hom]
  have hF₁_prop : IsProperMap F₁ := hF₁_eq ▸ hslice_prop 1
  have hH₀_prop : IsProperMap H₀ := hH₀_eq ▸ hslice_prop 0
  have hdeg_eq : TauCeti.degree o o H₀ = TauCeti.degree o o F₁ :=
    degree_eq_of_proper_homotopy hk hH₀_sm hF₁_sm hH₀_prop hF₁_prop hHom_cd hHom_prop
      (fun z ↦ (congrFun hH₀_eq z).symm) (fun z ↦ (congrFun hF₁_eq z).symm)
  have hF₁_reg0 : TauCeti.IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ, E) F₁ 0 := by
    rw [TauCeti.isRegularValue_iff]
    intro z hz
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv]
    have hQz : Q z = w := sub_eq_zero.mp hz
    have hfderiv_eq : fderiv ℝ F₁ z = fderiv ℝ Q z := by
      change fderiv ℝ (fun u ↦ Q u - w) z = fderiv ℝ Q z
      exact fderiv_sub_const w
    rw [hfderiv_eq]
    by_contra hnot
    exact hw_reg ⟨z, hnot, hQz⟩
  obtain ⟨hfin_pre, hdeg_F₁⟩ :=
    degree_eq_card_zeroes_of_holomorphic hF₁_hol hF₁_prop hF₁_reg0
  have hcard_le : S.card ≤ hfin_pre.toFinset.card := by
    calc S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ = (Finset.univ.image z_of).card := (Finset.card_image_of_injective _ hz_inj).symm
      _ ≤ hfin_pre.toFinset.card := Finset.card_le_card fun z hz ↦ by
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
          exact hfin_pre.mem_toFinset.mpr (hz_zero x)
  have hcard_eq : (hfin_pre.toFinset.card : ℤ) = (D : ℤ) ^ k := by
    rw [← hdeg_F₁, ← hdeg_eq, degree_diagPowerMap hk hD hε_pos]
  exact hcard_le.trans_eq (by exact_mod_cast hcard_eq)

/-! ### Milnor–Thom Connected-Component Bound for Real Algebraic Varieties -/

private lemma exists_disjoint_clopen_of_distinct_components {X : Type*} [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {M : ℕ} (v : Fin M → X)
    (hdist : ∀ a b : Fin M, a ≠ b → connectedComponent (v a) ≠ connectedComponent (v b)) :
    ∃ K : Fin M → Set X,
      (∀ a, IsClopen (K a)) ∧ (∀ a, v a ∈ K a) ∧ (∀ a b, a ≠ b → Disjoint (K a) (K b)) := by
  classical
  have hsep : ∀ a b : Fin M, a ≠ b → ∃ C : Set X, IsClopen C ∧ v a ∈ C ∧ v b ∉ C := by
    intro a b hab
    have hnot : v b ∉ connectedComponent (v a) := fun hmem ↦
      hdist a b hab (connectedComponent_eq hmem)
    rw [connectedComponent_eq_iInter_isClopen (v a), Set.mem_iInter] at hnot
    push Not at hnot
    obtain ⟨⟨C, hC_cl, hCa⟩, hCb⟩ := hnot
    exact ⟨C, hC_cl, hCa, hCb⟩
  let C : Fin M → Fin M → Set X := fun a b ↦
    if h : a = b then Set.univ else (hsep a b h).choose
  have hC_cl : ∀ a b, IsClopen (C a b) := fun a b ↦ by
    dsimp only [C]; split_ifs with h
    · exact isClopen_univ
    · exact (hsep a b h).choose_spec.1
  have hC_in : ∀ a b, v a ∈ C a b := fun a b ↦ by
    dsimp only [C]; split_ifs with h
    · trivial
    · exact (hsep a b h).choose_spec.2.1
  have hC_out : ∀ a b, a ≠ b → v b ∉ C a b := fun a b hab ↦ by
    dsimp only [C]; split_ifs with h
    · exact (hab h).elim
    · exact (hsep a b h).choose_spec.2.2
  -- Define `K a = (⋂ b, C a b) ∩ (⋂ b ≠ a, (C b a)ᶜ)`
  let K : Fin M → Set X := fun a ↦
    (⋂ b : Fin M, C a b) ∩ (⋂ b ∈ (Finset.univ.erase a : Finset (Fin M)), (C b a)ᶜ)
  refine ⟨K, ?_, ?_, ?_⟩
  · intro a
    refine (isClopen_iInter_of_finite fun b ↦ hC_cl a b).inter ?_
    exact isClopen_biInter_finset fun b _ ↦ (hC_cl b a).compl
  · intro a
    refine ⟨Set.mem_iInter.mpr fun b ↦ hC_in a b, ?_⟩
    simp only [Set.mem_iInter, Set.mem_compl_iff]
    intro b hb
    exact hC_out b a (Finset.mem_erase.mp hb).1
  · intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    have h1 : x ∈ C a b := Set.mem_iInter.mp hxa.1 b
    have h2 : x ∉ C a b := by
      have := Set.mem_iInter₂.mp hxb.2 a (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩)
      exact this
    exact h2 h1

/-- **Milnor–Thom $b_0$ bound for real algebraic sets**:
Let $p_1, \dots, p_s \in \mathbb{R}[x_1, \dots, x_k]$ ($k \ge 1$) have total degrees at most $d$
($d \ge 1$), and let $V = \{x \in \mathbb{R}^k : \forall j, p_j(x) = 0\}$. Any finite collection of
$M$ points in $V$ belonging to pairwise distinct connected components of $V$ satisfies
$M \le (2d)^k$. -/
theorem milnor_thom_connectedComponents_le {k s d M : ℕ} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (p : Fin s → MvPolynomial (Fin k) ℝ) (hdeg : ∀ j, (p j).totalDegree ≤ d)
    (v : Fin M → Fin k → ℝ)
    (hvV : ∀ a, ∀ j, MvPolynomial.aeval (v a) (p j) = 0)
    (hdist : ∀ a b : Fin M, a ≠ b →
      connectedComponentIn {x : Fin k → ℝ | ∀ j, MvPolynomial.aeval x (p j) = 0} (v a) ≠
        connectedComponentIn {x : Fin k → ℝ | ∀ j, MvPolynomial.aeval x (p j) = 0} (v b)) :
    M ≤ (2 * d) ^ k := by
  classical
  by_cases hM0 : M = 0
  · subst hM0; exact Nat.zero_le _
  let V : Set (Fin k → ℝ) := {x : Fin k → ℝ | ∀ j, MvPolynomial.aeval x (p j) = 0}
  let sqNorm : (Fin k → ℝ) → ℝ := fun x ↦ ∑ i : Fin k, (x i) ^ 2
  have hsqNorm_cont : Continuous sqNorm := by fun_prop
  have hsqNorm_nn : ∀ x, 0 ≤ sqNorm x := fun x ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let R : ℝ := 2 * (1 + ∑ a : Fin M, Real.sqrt (sqNorm (v a)))
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ a : Fin M, Real.sqrt (sqNorm (v a)) :=
      Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    linarith
  have hv_sq_lt : ∀ a : Fin M, sqNorm (v a) < R ^ 2 / 4 := by
    intro a
    have h1 : Real.sqrt (sqNorm (v a)) < R / 2 := by
      have hle : Real.sqrt (sqNorm (v a)) ≤ ∑ b : Fin M, Real.sqrt (sqNorm (v b)) :=
        Finset.single_le_sum (f := fun b : Fin M ↦ Real.sqrt (sqNorm (v b)))
          (fun _ _ ↦ Real.sqrt_nonneg _) (Finset.mem_univ a)
      linarith
    have hnn := Real.sqrt_nonneg (sqNorm (v a))
    have hsq : (Real.sqrt (sqNorm (v a))) ^ 2 < (R / 2) ^ 2 := by nlinarith
    rw [Real.sq_sqrt (hsqNorm_nn (v a))] at hsq
    linarith
  let B_closed : Set (Fin k → ℝ) := {x | sqNorm x ≤ R ^ 2}
  let B_open : Set (Fin k → ℝ) := {x | sqNorm x < R ^ 2}
  have hB_closed_comp : IsCompact B_closed := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le hsqNorm_cont continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin k → ℝ)]
    refine ⟨R, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
    intro i
    have hxi : (x i) ^ 2 ≤ R ^ 2 :=
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  have hV_closed : IsClosed V := by
    have heq : V = ⋂ j : Fin s, (fun x : Fin k → ℝ ↦ MvPolynomial.aeval x (p j)) ⁻¹' {0} := by
      ext x; simp [V]
    rw [heq]
    exact isClosed_iInter fun j ↦
      isClosed_singleton.preimage (contDiff_mvPoly_aeval (𝕜 := ℝ) (p j)).continuous
  let K : Set (Fin k → ℝ) := V ∩ B_closed
  have hK_comp : IsCompact K := hB_closed_comp.inter_left hV_closed
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have hvK : ∀ a : Fin M, v a ∈ K := fun a ↦
    ⟨hvV a, by change sqNorm (v a) ≤ R ^ 2; linarith [hv_sq_lt a, sq_nonneg R]⟩
  let vK : Fin M → K := fun a ↦ ⟨v a, hvK a⟩
  have hdistK : ∀ a b : Fin M, a ≠ b → connectedComponent (vK a) ≠ connectedComponent (vK b) := by
    intro a b hab heq
    apply hdist a b hab
    have hconn : IsConnected (Subtype.val '' connectedComponent (vK a)) :=
      isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
    have hsubV : Subtype.val '' connectedComponent (vK a) ⊆ V := by
      rintro _ ⟨y, _, rfl⟩; exact y.2.1
    have hmem_a : v a ∈ Subtype.val '' connectedComponent (vK a) :=
      ⟨vK a, mem_connectedComponent, rfl⟩
    have hmem_b : v b ∈ Subtype.val '' connectedComponent (vK a) := by
      refine ⟨vK b, ?_, rfl⟩
      rw [heq]; exact mem_connectedComponent
    have hsub_ca := hconn.isPreconnected.subset_connectedComponentIn hmem_a hsubV
    exact connectedComponentIn_eq (hsub_ca hmem_b)
  obtain ⟨Ka, hKa_cl, hKa_mem, hKa_disj⟩ := exists_disjoint_clopen_of_distinct_components vK hdistK
  let Fa : Fin M → Set (Fin k → ℝ) := fun a ↦ Subtype.val '' Ka a
  have hFa_comp : ∀ a, IsCompact (Fa a) := fun a ↦
    (hKa_cl a).isClosed.isCompact.image continuous_subtype_val
  have hRest_comp : ∀ a, IsCompact (Subtype.val '' (Ka a)ᶜ) := fun a ↦
    (hKa_cl a).isOpen.isClosed_compl.isCompact.image continuous_subtype_val
  have hex_rsep : ∃ r_sep : ℝ, 0 < r_sep ∧
      (∀ a, ∀ x ∈ Fa a, ∀ y ∈ Subtype.val '' (Ka a)ᶜ, 2 * r_sep < dist x y) ∧
      (∀ a b, a ≠ b → ∀ x ∈ Fa a, ∀ y ∈ Fa b, 2 * r_sep < dist x y) := by
    have hpair_comp : ∀ (A B : Set (Fin k → ℝ)), IsCompact A → IsCompact B → Disjoint A B →
        ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ A, ∀ y ∈ B, 2 * ρ < dist x y := by
      intro A B hA hB hAB
      by_cases hAne : A.Nonempty
      · by_cases hBne : B.Nonempty
        · have hprod : IsCompact (A ×ˢ B) := hA.prod hB
          obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
            hprod.exists_isMinOn (hAne.prod hBne)
              (continuous_dist.comp (continuous_fst.prodMk continuous_snd)).continuousOn
          have hpos : 0 < dist x₀ y₀ := by
            rw [dist_pos]
            intro heq
            exact Set.disjoint_left.mp hAB hx₀ (heq ▸ hy₀)
          refine ⟨dist x₀ y₀ / 4, by positivity, fun x hx y hy ↦ ?_⟩
          have hle : dist x₀ y₀ ≤ dist x y := by simpa using hmin (Set.mk_mem_prod hx hy)
          linarith
        · exact ⟨1, zero_lt_one, fun _ _ y hy ↦ (hBne ⟨y, hy⟩).elim⟩
      · exact ⟨1, zero_lt_one, fun x hx _ _ ↦ (hAne ⟨x, hx⟩).elim⟩
    have h1 : ∀ a : Fin M, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ x ∈ Fa a, ∀ y ∈ Subtype.val '' (Ka a)ᶜ, 2 * ρ < dist x y := fun a ↦
      hpair_comp _ _ (hFa_comp a) (hRest_comp a) (by
        rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
        exact hy ((Subtype.ext heq.symm) ▸ hx))
    have h2 : ∀ a b : Fin M, a ≠ b → ∃ ρ : ℝ, 0 < ρ ∧
        ∀ x ∈ Fa a, ∀ y ∈ Fa b, 2 * ρ < dist x y := fun a b hab ↦
      hpair_comp _ _ (hFa_comp a) (hFa_comp b) (by
        rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
        exact Set.disjoint_left.mp (hKa_disj a b hab) hx ((Subtype.ext heq.symm) ▸ hy))
    choose ρ1 hρ1_pos hρ1 using h1
    let ρ2 : Fin M → Fin M → ℝ := fun a b ↦ if h : a = b then 1 else (h2 a b h).choose
    have hρ2_pos : ∀ a b, 0 < ρ2 a b := fun a b ↦ by
      dsimp only [ρ2]; split_ifs with h
      · exact zero_lt_one
      · exact (h2 a b h).choose_spec.1
    have hM_ne : (Finset.univ : Finset (Fin M)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hM0⟩, Finset.mem_univ _⟩
    have hM2_ne : (Finset.univ ×ˢ Finset.univ : Finset (Fin M × Fin M)).Nonempty :=
      hM_ne.product hM_ne
    let r1 := (Finset.univ.image ρ1).min' (hM_ne.image _)
    let r2 := ((Finset.univ ×ˢ Finset.univ : Finset (Fin M × Fin M)).image
      (fun ab ↦ ρ2 ab.1 ab.2)).min' (hM2_ne.image _)
    have hr1_pos : 0 < r1 := by
      obtain ⟨a, _, ha⟩ :=
        Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image ρ1) (hM_ne.image ρ1))
      dsimp only [r1]; rw [← ha]; exact hρ1_pos a
    have hr2_pos : 0 < r2 := by
      obtain ⟨ab, _, hab⟩ := Finset.mem_image.mp
        (Finset.min'_mem _ (hM2_ne.image (fun ab : Fin M × Fin M ↦ ρ2 ab.1 ab.2)))
      dsimp only [r2]; rw [← hab]; exact hρ2_pos ab.1 ab.2
    refine ⟨min r1 r2, lt_min hr1_pos hr2_pos, ?_, ?_⟩
    · intro a x hx y hy
      have hle : min r1 r2 ≤ ρ1 a := (min_le_left _ _).trans
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩))
      linarith [hρ1 a x hx y hy]
    · intro a b hab x hx y hy
      have hle : min r1 r2 ≤ ρ2 a b := (min_le_right _ _).trans
        (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_univ b⟩, rfl⟩))
      have hspec := (h2 a b hab).choose_spec.2 x hx y hy
      have heq : ρ2 a b = (h2 a b hab).choose := by simp [ρ2, hab]
      linarith
  obtain ⟨r_sep, hr_sep_pos, hsep_rest, hsep_pair⟩ := hex_rsep
  let U : Fin M → Set (Fin k → ℝ) := fun a ↦ Metric.thickening (r_sep / 2) (Fa a)
  have hU_open : ∀ a, IsOpen (U a) := fun _ ↦ Metric.isOpen_thickening
  have hU_disj : ∀ a b, a ≠ b → Disjoint (U a) (U b) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro x hxa hxb
    obtain ⟨y₁, hy₁, hd1⟩ := Metric.mem_thickening_iff.mp hxa
    obtain ⟨y₂, hy₂, hd2⟩ := Metric.mem_thickening_iff.mp hxb
    have htri : dist y₁ y₂ ≤ dist x y₁ + dist x y₂ :=
      dist_comm x y₁ ▸ dist_triangle y₁ x y₂
    linarith [hsep_pair a b hab y₁ hy₁ y₂ hy₂]
  have hclU_disj_V : ∀ a, ∀ x ∈ (closure (U a) \ U a) ∩ B_closed, x ∉ V := by
    intro a x ⟨⟨hx_cl, hx_notU⟩, hxB⟩ hxV
    rcases (by simp : (⟨x, hxV, hxB⟩ : K) ∈ (Ka a) ∪ (Ka a)ᶜ) with hmem | hnot
    · exact hx_notU
        (Metric.self_subset_thickening (by positivity) (Fa a) ⟨⟨x, hxV, hxB⟩, hmem, rfl⟩)
    · have hnot_cl : x ∉ closure (U a) := by
        rw [Metric.mem_closure_iff]; push Not
        refine ⟨r_sep / 2, by positivity, fun z hzU ↦ ?_⟩
        obtain ⟨y, hy, hdy⟩ := Metric.mem_thickening_iff.mp hzU
        have hsep_xy := hsep_rest a y hy x ⟨⟨x, hxV, hxB⟩, hnot, rfl⟩
        have htri : dist y x ≤ dist y z + dist z x := dist_triangle y z x
        rw [dist_comm y z, dist_comm z x] at htri; linarith
      exact hnot_cl hx_cl
  let Q_V : (Fin k → ℝ) → ℝ := fun x ↦ ∑ j : Fin s, (MvPolynomial.aeval x (p j)) ^ 2
  have hQV_cont : Continuous Q_V := by
    have hpc : ∀ j : Fin s, Continuous (fun x : Fin k → ℝ ↦ MvPolynomial.aeval x (p j)) := fun j ↦
      (contDiff_mvPoly_aeval (𝕜 := ℝ) (p j)).continuous
    fun_prop
  have hQV_pos_bdry : ∀ a, ∀ x ∈ (closure (U a) \ U a) ∩ B_closed, 0 < Q_V x := by
    intro a x hx
    have hnotV := hclU_disj_V a x hx
    simp only [V, Set.mem_ofPred_eq, not_forall] at hnotV
    obtain ⟨j₀, hj₀⟩ := hnotV
    have hsq_pos : 0 < (MvPolynomial.aeval x (p j₀)) ^ 2 := sq_pos_of_ne_zero hj₀
    exact lt_of_lt_of_le hsq_pos
      (Finset.single_le_sum (f := fun j : Fin s ↦ (MvPolynomial.aeval x (p j)) ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀))
  have hex_m : ∃ m_bdry : ℝ, 0 < m_bdry ∧
      ∀ a, ∀ x ∈ (closure (U a) \ U a) ∩ B_closed, m_bdry ≤ Q_V x := by
    let Bdry : Set (Fin k → ℝ) := ⋃ a : Fin M, (closure (U a) \ U a) ∩ B_closed
    have hBdry_comp : IsCompact Bdry :=
      isCompact_iUnion fun a ↦ hB_closed_comp.inter_left (isClosed_closure.sdiff (hU_open a))
    by_cases hne : Bdry.Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hBdry_comp.exists_isMinOn hne hQV_cont.continuousOn
      obtain ⟨a₀, ha₀⟩ := Set.mem_iUnion.mp hx₀
      exact ⟨Q_V x₀, hQV_pos_bdry a₀ x₀ ha₀, fun a x hx ↦ hmin (Set.mem_iUnion.mpr ⟨a, hx⟩)⟩
    · exact ⟨1, zero_lt_one, fun a x hx ↦ (hne ⟨x, Set.mem_iUnion.mpr ⟨a, hx⟩⟩).elim⟩
  obtain ⟨m_bdry, hm_pos, hm_bdry⟩ := hex_m
  let δ : ℝ := min 1 (m_bdry / (2 * R ^ 2))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  have hδR_lt : δ * R ^ 2 < m_bdry := by
    have hR2 : 0 < R ^ 2 := sq_pos_of_pos hR_pos
    calc δ * R ^ 2 ≤ (m_bdry / (2 * R ^ 2)) * R ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hR2.le
      _ = m_bdry / 2 := by field_simp [hR2.ne']
      _ < m_bdry := by linarith
  let G_poly : MvPolynomial (Fin k) ℝ :=
    (∑ j : Fin s, (p j) ^ 2) + MvPolynomial.C δ * (∑ i : Fin k, (MvPolynomial.X i) ^ 2)
  have hG_deg : G_poly.totalDegree ≤ 2 * d := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
      exact (MvPolynomial.totalDegree_pow (p j) 2).trans (Nat.mul_le_mul_left 2 (hdeg j))
    · refine ((MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add])).trans ?_
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      have hXi : ((MvPolynomial.X i : MvPolynomial (Fin k) ℝ) ^ 2).totalDegree = 2 :=
        MvPolynomial.totalDegree_X_pow i 2
      omega
  let gradG : (Fin k → ℝ) → (Fin k → ℝ) := fun x i ↦
    MvPolynomial.aeval x (MvPolynomial.pderiv i G_poly)
  have hgradG_cd : ContDiff ℝ (∞ : ℕ∞ω) gradG :=
    (contDiff_pi.mpr fun i ↦ contDiff_mvPoly_aeval (𝕜 := ℝ) (MvPolynomial.pderiv i G_poly)).of_le
      (by simp)
  let η_b : ℝ := δ * R / (4 * (k : ℝ))
  have hηb_pos : 0 < η_b := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hdense_b : Dense (gradG '' {x : Fin k → ℝ | ¬ Surjective (fderiv ℝ gradG x)})ᶜ :=
    hgradG_cd.dense_compl_image_criticalPoints (by simp)
  obtain ⟨b, hb_ball, hb_reg⟩ :=
    hdense_b.inter_open_nonempty (Metric.ball (0 : Fin k → ℝ) η_b) Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self hηb_pos⟩
  have hb_norm : ‖b‖ < η_b := by simpa [Metric.mem_ball, dist_zero_right] using hb_ball
  let g_b : (Fin k → ℝ) → ℝ := fun x ↦ MvPolynomial.aeval x G_poly - ∑ i : Fin k, b i * x i
  have hgb_cont : Continuous g_b := by
    have hGc : Continuous (fun x : Fin k → ℝ ↦ MvPolynomial.aeval x G_poly) :=
      (contDiff_mvPoly_aeval (𝕜 := ℝ) G_poly).continuous
    fun_prop
  have hgb_val : ∀ x, g_b x = Q_V x + δ * sqNorm x - ∑ i : Fin k, b i * x i := by
    intro x; simp [g_b, G_poly, Q_V, sqNorm, map_add, map_sum, map_mul, map_pow]
  have hbx_le : ∀ x ∈ B_closed, |∑ i : Fin k, b i * x i| < δ * R ^ 2 / 4 := by
    intro x hx
    have hxi : ∀ i : Fin k, |x i| ≤ R := fun i ↦ by
      have hsq : (x i) ^ 2 ≤ R ^ 2 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)).trans hx
      nlinarith [sq_abs (x i), abs_nonneg (x i)]
    calc |∑ i : Fin k, b i * x i|
        ≤ ∑ i : Fin k, |b i * x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin k, ‖b‖ * R := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm b i) (hxi i)
            (abs_nonneg _) (norm_nonneg _)
      _ = (k : ℝ) * ‖b‖ * R := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ < (k : ℝ) * η_b * R :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb_norm (Nat.cast_pos.mpr (by omega)))
            hR_pos
      _ = δ * R ^ 2 / 4 := by
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          dsimp only [η_b]; field_simp [hk_ne]
  have hex_min : ∀ a : Fin M, ∃ x ∈ U a ∩ B_open, gradG x = b := by
    intro a
    let W_cl : Set (Fin k → ℝ) := closure (U a) ∩ B_closed
    have hva_in_open : v a ∈ U a ∩ B_open :=
      ⟨Metric.self_subset_thickening (by positivity) (Fa a) ⟨vK a, hKa_mem a, rfl⟩,
        by change sqNorm (v a) < R ^ 2; linarith [hv_sq_lt a, sq_nonneg R]⟩
    have hva_in_cl : v a ∈ W_cl :=
      ⟨subset_closure hva_in_open.1, le_of_lt (show sqNorm (v a) < R ^ 2 from hva_in_open.2)⟩
    obtain ⟨x_min, hx_cl, hx_isMin⟩ := (hB_closed_comp.inter_left isClosed_closure).exists_isMinOn
      ⟨v a, hva_in_cl⟩ hgb_cont.continuousOn
    have hg_va : g_b (v a) < δ * R ^ 2 / 2 := by
      rw [hgb_val (v a)]
      have hQV0 : Q_V (v a) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hvV a j, zero_pow two_ne_zero]
      have hbx := (abs_lt.mp (hbx_le (v a) hva_in_cl.2)).1
      have hsq := hv_sq_lt a; nlinarith
    have hx_in_open : x_min ∈ U a ∩ B_open := by
      refine ⟨?_, ?_⟩
      · by_contra hnotU
        have hQ_ge := hm_bdry a x_min ⟨⟨hx_cl.1, hnotU⟩, hx_cl.2⟩
        have hbx := (abs_lt.mp (hbx_le x_min hx_cl.2)).2
        have hgx : δ * R ^ 2 / 2 < g_b x_min := by
          rw [hgb_val x_min]; have := hsqNorm_nn x_min; nlinarith
        have hmin_le : g_b x_min ≤ g_b (v a) := hx_isMin hva_in_cl
        linarith
      · by_contra hnotB
        have hsq_eq : sqNorm x_min = R ^ 2 := le_antisymm hx_cl.2 (not_lt.mp hnotB)
        have hbx := (abs_lt.mp (hbx_le x_min hx_cl.2)).2
        have hQV_nn : 0 ≤ Q_V x_min := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have hgx : δ * R ^ 2 / 2 < g_b x_min := by
          have hpos : 0 < δ * R ^ 2 := mul_pos hδ_pos (sq_pos_of_pos hR_pos)
          rw [hgb_val x_min, hsq_eq]; linarith
        have hmin_le : g_b x_min ≤ g_b (v a) := hx_isMin hva_in_cl
        linarith
    have hlocMin : IsLocalMin g_b x_min := by
      rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
      exact ⟨U a ∩ B_open,
        ((hU_open a).inter (isOpen_lt hsqNorm_cont continuous_const)).mem_nhds hx_in_open,
        fun y hy ↦ hx_isMin ⟨subset_closure hy.1, le_of_lt (show sqNorm y < R ^ 2 from hy.2)⟩⟩
    have hg_fderiv : HasFDerivAt g_b
        (∑ i : Fin k, (gradG x_min i - b i) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i) x_min := by
      have h1 := hasFDerivAt_mvPoly_aeval (𝕜 := ℝ) G_poly x_min
      have h2 : HasFDerivAt (fun x : Fin k → ℝ ↦ ∑ i : Fin k, b i * x i)
          (∑ i : Fin k, (b i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i)
          x_min := HasFDerivAt.fun_sum fun i _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i).hasFDerivAt.const_mul (b i)
      have heq :
          (∑ i : Fin k, MvPolynomial.aeval x_min (MvPolynomial.pderiv i G_poly) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i) -
            (∑ i : Fin k, b i •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i) =
          ∑ i : Fin k, (gradG x_min i - b i) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_smul]
      exact heq ▸ h1.sub h2
    refine ⟨x_min, hx_in_open, funext fun i ↦ ?_⟩
    have h0 := congrArg (fun L : (Fin k → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1))
      (hg_fderiv.fderiv.symm.trans hlocMin.fderiv_eq_zero)
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      zero_apply, smul_eq_mul] at h0
    rw [Finset.sum_eq_single i] at h0
    · simp only [Pi.single_eq_same, mul_one] at h0; exact sub_eq_zero.mp h0
    · intro j _ hne; rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  choose x_of hx_in hx_grad using hex_min
  have hx_inj : Injective x_of := fun a₁ a₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hU_disj a₁ a₂ hne) (hx_in a₁).1 (heq ▸ (hx_in a₂).1)
  let q : Fin k → MvPolynomial (Fin k) ℝ := fun i ↦
    MvPolynomial.pderiv i G_poly - MvPolynomial.C (b i)
  have hq_deg : ∀ i, (q i).totalDegree ≤ 2 * d - 1 := fun i ↦
    (MvPolynomial.totalDegree_sub_C_le _ _).trans
      ((totalDegree_pderiv_le i G_poly).trans (Nat.sub_le_sub_right hG_deg 1))
  let S_pts : Finset (Fin k → ℝ) := Finset.univ.image x_of
  have hS_card : S_pts.card = M := by
    rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  have hS_zero : ∀ x ∈ S_pts, ∀ i, MvPolynomial.aeval x (q i) = 0 := fun x hx i ↦ by
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    simp only [q, map_sub, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
    exact sub_eq_zero.mpr (congrFun (hx_grad a) i)
  have hS_reg : ∀ x ∈ S_pts,
      Surjective (fderiv ℝ (fun y : Fin k → ℝ ↦ fun i ↦ MvPolynomial.aeval y (q i)) x) := by
    intro x hx; obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    have hfun : (fun y : Fin k → ℝ ↦ fun i ↦ MvPolynomial.aeval y (q i)) = fun y ↦ gradG y - b :=
      funext fun y ↦ funext fun i ↦ by simp [q, gradG]
    rw [hfun, fderiv_sub_const b]; by_contra hnot; exact hb_reg ⟨x_of a, hnot, hx_grad a⟩
  have hbound := card_regular_zeroes_poly_le hk (by omega : 1 ≤ 2 * d) q hq_deg S_pts hS_zero hS_reg
  rwa [hS_card] at hbound

end Papers.arxiv_2604_25631
