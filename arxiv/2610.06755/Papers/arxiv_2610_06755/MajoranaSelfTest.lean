module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06755.ApproxCliffordRep
public import Papers.arxiv_2610_06755.MajoranaExtraction

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Robust Majorana Self-Testing for the Grothendieck Game

This module formalizes the main Majorana self-testing theorems from Section 5.2 and Theorem 1.1 of
Kulpe, Malavolta, Schmidt, and Walter, *The Grothendieck Game and Self-Testing Continuous Groups*
(`arXiv:2610.06755v1`), under standard Lean axioms:

* `Papers.arxiv_2610_06755.majorana_self_testing`:
  for $m \ge 1$, $0 \le \varepsilon < 1$, and any $\varepsilon$-optimal quantum strategy for
  $G_{2m}$, local isometries $\Phi_A, \Phi_B$ and a unit state $|\mathrm{aux}\rangle$ certify
  the shared state within $27960 (2m)^2 \varepsilon$ and the averaged Majorana observables within
  $13980 (2m) \varepsilon$.
* `Papers.arxiv_2610_06755.intro_majorana_self_testing`:
  unconditional purification-norm formulation for Theorem 1.1 without $\varepsilon < 1$ restriction.
* `Papers.arxiv_2610_06755.majorana_self_testing_high_prob`:
  with Haar probability $\ge 1 - \delta$ over $Q \in \mathrm{O}(2m)$, all $4m$ basis observables
  $A(q_i), B(q_i)$ are simultaneously certified within $27960 (2m)^2 \varepsilon / \delta$.

## Source correspondence

* `self-testing.tex`:
  - Lines 416–504: `majorana_self_testing`.
  - Lines 551–584: `majorana_self_testing_high_prob`.
* `intro.tex`:
  - Lines 81–90: `intro_majorana_self_testing`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Metric Set Matrix
open scoped ENNReal InnerProductSpace RealInnerProductSpace Kronecker ComplexOrder

namespace Papers.arxiv_2610_06755

attribute [local instance] ClassicalStrategy.isProb
private abbrev EucR (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev EucC (ι : Type*) := EuclideanSpace ℂ ι
private abbrev OrthG (n : ℕ) := orthogonalGroup (Fin n) ℝ
private abbrev Mat (d : Type*) := Matrix d d ℂ
private abbrev CG (n : ℕ) := CliffordGroupFin n
private abbrev Sph (n : ℕ) := Sphere n
private noncomputable abbrev haarO (n : ℕ) := TauCeti.haarProb (OrthG n)
private noncomputable abbrev σM (n : ℕ) := sigmaMeasure n

section PrivateHelpers

private lemma isoU {d : Type*} [Fintype d] [DecidableEq d] {U : Mat d}
    (h : U ∈ unitaryGroup d ℂ) : IsComplexIsometry U := isComplexIsometry_of_mem_unitaryGroup h

private lemma u_conjT {d : Type*} [Fintype d] [DecidableEq d] {U : Mat d}
    (h : U ∈ unitaryGroup d ℂ) : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp h

private lemma herm_sq_u {d : Type*} [Fintype d] [DecidableEq d] {M : Mat d}
    (hH : M.IsHermitian) (hsq : M * M = 1) : M ∈ unitaryGroup d ℂ :=
  ((mem_unitaryGroup_and_sq_eq_one_iff_isHermitian_and_sq_eq_one _).mpr ⟨hH, hsq⟩).1

private lemma sAu {X Y dA dB : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] (S : QuantumStrategy X Y dA dB) (x : X) :
    S.A x ∈ unitaryGroup dA ℂ := herm_sq_u (S.isHermitian_A x) (S.sq_A x)

private lemma sBu {X Y dA dB : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] (S : QuantumStrategy X Y dA dB) (y : Y) :
    S.B y ∈ unitaryGroup dB ℂ := herm_sq_u (S.isHermitian_B y) (S.sq_B y)

private lemma u_kron {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    {U : Mat d₁} {V : Mat d₂} (hU : U ∈ unitaryGroup d₁ ℂ) (hV : V ∈ unitaryGroup d₂ ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (d₁ × d₂) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
    u_conjT hU, u_conjT hV, one_kronecker_one]

private lemma iso_kl {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    {U : Mat d₁} (hU : U ∈ unitaryGroup d₁ ℂ) : IsComplexIsometry (U ⊗ₖ (1 : Mat d₂)) :=
  isComplexIsometry_kronecker (isoU hU) isComplexIsometry_one

private lemma iso_kr {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    {U : Mat d₂} (hU : U ∈ unitaryGroup d₂ ℂ) : IsComplexIsometry ((1 : Mat d₁) ⊗ₖ U) :=
  isComplexIsometry_kronecker isComplexIsometry_one (isoU hU)

private lemma sub_kron' {l m p q : Type*} (A₁ A₂ : Matrix l m ℂ) (B : Matrix p q ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by ext; simp [sub_mul]

private lemma kron_sub' {l m p q : Type*} (A : Matrix l m ℂ) (B₁ B₂ : Matrix p q ℂ) :
    A ⊗ₖ (B₁ - B₂) = A ⊗ₖ B₁ - A ⊗ₖ B₂ := by ext; simp [mul_sub]

private lemma sum_kron' {ι l m p q : Type*} (s : Finset ι) (A : ι → Matrix l m ℂ)
    (B : Matrix p q ℂ) : (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext; simp [Matrix.sum_apply, Finset.sum_mul]

private lemma sum_smul_map_star {ι d : Type*} (s : Finset ι) (c : ι → ℝ) (A : ι → Mat d) :
    (∑ i ∈ s, (c i : ℂ) • A i).map star = ∑ i ∈ s, (c i : ℂ) • (A i).map star := by
  ext; simp [Matrix.sum_apply, Matrix.smul_apply]

private lemma eLin_mul' {ι₁ ι₂ ι₃ : Type*} [Fintype ι₂] [Fintype ι₃] [DecidableEq ι₂]
    [DecidableEq ι₃] (M : Matrix ι₁ ι₂ ℂ) (N : Matrix ι₂ ι₃ ℂ) (v : EucC ι₃) :
    toEuclideanLin (M * N) v = toEuclideanLin M (toEuclideanLin N v) := by
  ext j; simp [toLpLin_apply, mulVec_mulVec]

private lemma norm_eLin_isom' {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    {W : Matrix ι₂ ι₁ ℂ} (hW : IsComplexIsometry W) (v : EucC ι₁) :
    ‖toEuclideanLin W v‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
  have hi : ⟪toEuclideanLin W v, toEuclideanLin W v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm, dotProduct_comm v.ofLp]
    simp [toLpLin_apply, star_mulVec, dotProduct_mulVec, vecMul_vecMul,
      isComplexIsometry_iff.mp hW]
  exact_mod_cast (by simpa using hi : (‖toEuclideanLin W v‖ : ℂ) ^ 2 = (‖v‖ : ℂ) ^ 2)

private lemma ss_isom_eq_one {dH dK : Type*} [Fintype dH] [DecidableEq dH] [Fintype dK]
    {ρ : Mat dH} (hρ : IsDensityMatrix ρ) {W : Matrix dK dH ℂ} (hW : IsComplexIsometry W) :
    stateSeminormSq ρ W = 1 := by
  rw [stateSeminormSq_def, isComplexIsometry_iff.mp hW, Matrix.one_mul,
    (isDensityMatrix_iff.mp hρ).2, Complex.one_re]

private lemma ss_sub_isom_le {dH dK : Type*} [Fintype dH] [DecidableEq dH] [Fintype dK]
    {ρ : Mat dH} (hρ : IsDensityMatrix ρ) {W₁ W₂ : Matrix dK dH ℂ} (h₁ : IsComplexIsometry W₁)
    (h₂ : IsComplexIsometry W₂) : stateSeminormSq ρ (W₁ - W₂) ≤ 4 := by
  have h := stateSeminormSq_sub_le (isDensityMatrix_iff.mp hρ).1 W₁ W₂
  rw [ss_isom_eq_one hρ h₁, ss_isom_eq_one hρ h₂] at h; linarith

private lemma stateSeminorm_sum_le {dH dK ι : Type*} [Fintype dH] [Fintype dK] {ρ : Mat dH}
    (hρ : ρ.PosSemidef) (s : Finset ι) (T : ι → Matrix dK dH ℂ) :
    stateSeminorm ρ (∑ i ∈ s, T i) ≤ ∑ i ∈ s, stateSeminorm ρ (T i) := by
  classical induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (stateSeminorm_add_le hρ _ _).trans (add_le_add le_rfl ih)

private lemma meas_kron' {Ω m p q r : Type*} [MeasurableSpace Ω] {A : Ω → Matrix m p ℂ}
    {B : Ω → Matrix q r ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω ⊗ₖ B ω) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ hA.eval_matrix.mul hB.eval_matrix

private lemma meas_mat_sub' {Ω d₁ d₂ : Type*} [MeasurableSpace Ω] {A B : Ω → Matrix d₁ d₂ ℂ}
    (hA : Measurable A) (hB : Measurable B) : Measurable (fun ω ↦ A ω - B ω) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ hA.eval_matrix.sub hB.eval_matrix

private lemma meas_mat_mul' {Ω d₁ d₂ d₃ : Type*} [MeasurableSpace Ω] [Fintype d₂]
    {A : Ω → Matrix d₁ d₂ ℂ} {B : Ω → Matrix d₂ d₃ ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω * B ω) := Matrix.measurable_iff.mpr fun i j ↦ by
  simp_rw [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ ↦ (hA.eval_matrix (j := k)).mul (hB.eval_matrix (i := k))

private lemma meas_mat_map_star {Ω d₁ d₂ : Type*} [MeasurableSpace Ω]
    {M : Ω → Matrix d₁ d₂ ℂ} (hM : Measurable M) : Measurable (fun ω ↦ (M ω).map star) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ Complex.continuous_conj.measurable.comp hM.eval_matrix

private lemma meas_ss' {Ω dH dK : Type*} [MeasurableSpace Ω] [Fintype dH] [Fintype dK]
    (ρ : Mat dH) {M : Ω → Matrix dK dH ℂ} (hM : Measurable M) :
    Measurable (fun ω ↦ stateSeminormSq ρ (M ω)) := by
  simp_rw [stateSeminormSq_def, Matrix.trace, Matrix.diag_apply]
  have hMH : Measurable (fun ω ↦ (M ω)ᴴ) := Matrix.measurable_iff.mpr fun i j ↦
    Complex.continuous_conj.measurable.comp (hM.eval_matrix (i := j) (j := i))
  exact Complex.continuous_re.measurable.comp <| Finset.measurable_sum _ fun i _ ↦
    (meas_mat_mul' (meas_mat_mul' hMH hM) (measurable_const (a := ρ))).eval_matrix (i := i)

private lemma int_bdd_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable C (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (hC ω))

private lemma int_map_eq' {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {ν : Measure Ω'} {f : Ω → Ω'} (hf : Measurable f) (hmap : μ.map f = ν) {g : Ω' → ℝ}
    (hg : Integrable g ν) : Integrable (fun ω ↦ g (f ω)) μ ∧ (∫ ω, g (f ω) ∂μ) = ∫ y, g y ∂ν :=
  have hg' : Integrable g (μ.map f) := hmap.symm ▸ hg
  ⟨(integrable_map_measure hg'.aestronglyMeasurable hf.aemeasurable).mp hg',
    (integral_map hf.aemeasurable hg'.aestronglyMeasurable).symm.trans (by rw [hmap])⟩

private lemma integrable_consFun {n : ℕ} (hn : 1 ≤ n) {dA dB : Type*} [Fintype dA]
    [DecidableEq dA] [Fintype dB] [DecidableEq dB] (S : QuantumStrategy (Sph n) (Sph n) dA dB) :
    Integrable (fun x : Sph n ↦ ‖toEuclideanLin (S.A x ⊗ₖ (1 : Mat dB) -
      (1 : Mat dA) ⊗ₖ S.B x) S.ψ‖ ^ 2) (σM n) := by
  have := isProbabilityMeasure_sigmaMeasure hn
  have hL : Measurable fun x ↦ toEuclideanCLM (𝕜 := ℂ)
      (S.A x ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B x) S.ψ :=
    ((ContinuousLinearMap.apply ℂ _ S.ψ).continuous.comp continuous_toEuclideanCLM).measurable.comp
      (meas_mat_sub' (meas_kron' S.measurable_A measurable_const)
        (meas_kron' measurable_const S.measurable_B))
  refine int_bdd_prob ((continuous_norm.measurable.comp
    (by simpa [toEuclideanCLM_apply] using hL)).pow_const 2) 4 fun x ↦ ?_
  rw [map_sub, LinearMap.sub_apply, ← S.aliceVec_def, ← S.bobVec_def, abs_of_nonneg (sq_nonneg _)]
  have htri : ‖S.aliceVec x - S.bobVec x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [S.norm_aliceVec, S.norm_bobVec]; norm_num)
  nlinarith [norm_nonneg (S.aliceVec x - S.bobVec x)]

end PrivateHelpers

/-! ### 1. Main Majorana Self-Testing Theorems -/

section MainTheorems

universe uA uB

private lemma maj_conj_r {m : ℕ} (Q : OrthG (2 * m)) (x : EucR (2 * m)) :
    majoranaBasisUnitary m Q * majoranaBasisVec m Q x =
      majoranaVec m x * majoranaBasisUnitary m Q := by
  have h := congrArg (· * majoranaBasisUnitary m Q)
    (majoranaBasisUnitary_conj_majoranaBasisVec m Q x)
  rwa [Matrix.mul_assoc, u_conjT (majoranaBasisUnitary_mem_unitaryGroup m Q), Matrix.mul_one] at h

private lemma majVec_u {m : ℕ} (x : Sph (2 * m)) :
    majoranaVec m (x : EucR (2 * m)) ∈ unitaryGroup (Fin m → Bool) ℂ :=
  herm_sq_u (majoranaVec_isHermitian _ _) (majoranaVec_mul_self_of_mem_sphere _ _)

private lemma majBasisVec_u {m : ℕ} (Q : OrthG (2 * m)) (x : Sph (2 * m)) :
    majoranaBasisVec m Q (x : EucR (2 * m)) ∈ unitaryGroup (Fin m → Bool) ℂ := by
  let U := majoranaBasisUnitary m Q; have hU := majoranaBasisUnitary_mem_unitaryGroup m Q
  rw [show majoranaBasisVec m Q (x : EucR (2 * m)) = Uᴴ * majoranaVec m (x : EucR (2 * m)) * U by
    have h0 := congrArg (Uᴴ * ·) (maj_conj_r Q (x : EucR (2 * m)))
    rwa [← Matrix.mul_assoc, u_conjT hU, Matrix.one_mul, ← Matrix.mul_assoc] at h0]
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hU) (majVec_u x)) hU

private lemma maj_conjT_r {m : ℕ} (Q : OrthG (2 * m)) (i : Fin (2 * m)) :
    (majoranaBasisUnitary m Q)ᴴ * majoranaVec m (orthBasisVec Q i : EucR (2 * m)) =
      majoranaMat m i * (majoranaBasisUnitary m Q)ᴴ := by
  have h0 := majoranaBasisUnitary_conjTranspose_conj_majoranaVec m Q i
  rw [← coe_orthBasisVec Q i] at h0
  have h := congrArg (· * (majoranaBasisUnitary m Q)ᴴ) h0
  have hu : majoranaBasisUnitary m Q * (majoranaBasisUnitary m Q)ᴴ = 1 :=
    mem_unitaryGroup_iff.mp (majoranaBasisUnitary_mem_unitaryGroup m Q)
  rwa [Matrix.mul_assoc, hu, Matrix.mul_one] at h

private lemma mul_map_star_eq {d : Type*} [Fintype d] {A B C D : Mat d}
    (h : A * B = C * D) : A.map star * B.map star = C.map star * D.map star := by
  ext a b; simpa [Matrix.mul_apply, map_sum] using congrArg star (congrFun (congrFun h a) b)

private lemma rot_obs_eq {dS dK dAux : Type*} [Fintype dS] [Fintype dK] [DecidableEq dK]
    [Fintype dAux] [DecidableEq dAux] (ρ P : Mat dS) {U M₁ M₂ : Mat dK}
    (hU : U ∈ unitaryGroup dK ℂ) (hM : U * M₁ = M₂ * U) (V : Matrix (dK × dAux) dS ℂ) :
    stateSeminormSq ρ ((U ⊗ₖ (1 : Mat dAux)) * V * P -
        (M₂ ⊗ₖ (1 : Mat dAux)) * ((U ⊗ₖ (1 : Mat dAux)) * V)) =
      stateSeminormSq ρ (V * P - (M₁ ⊗ₖ (1 : Mat dAux)) * V) := by
  rw [show (U ⊗ₖ (1 : Mat dAux)) * V * P - (M₂ ⊗ₖ (1 : Mat dAux)) * ((U ⊗ₖ (1 : Mat dAux)) * V) =
      (U ⊗ₖ 1) * (V * P - (M₁ ⊗ₖ 1) * V) by
    rw [Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.mul_assoc (M₂ ⊗ₖ 1), ← mul_kronecker_mul,
      ← hM, mul_kronecker_mul, Matrix.mul_assoc], stateSeminormSq_isometry_mul _ _ (iso_kl hU)]

private lemma rot_state_dist {m : ℕ} {dA dB dA_aux dB_aux : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [Fintype dA_aux] [DecidableEq dA_aux] [Fintype dB_aux]
    [DecidableEq dB_aux] (ψ : EucC (dA × dB)) (VA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ)
    (VB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ) {U : Mat (Fin m → Bool)}
    (hU : U ∈ unitaryGroup (Fin m → Bool) ℂ) (aux : EucC (dA_aux × dB_aux)) :
    ‖regroupBipartiteVec (toEuclideanLin (((U ⊗ₖ (1 : Mat dA_aux)) * VA) ⊗ₖ
          ((U.map star ⊗ₖ (1 : Mat dB_aux)) * VB)) ψ) - tensorVec (maxEntangledState m) aux‖ =
      ‖regroupBipartiteVec (toEuclideanLin (VA ⊗ₖ VB) ψ) -
        tensorVec (maxEntangledState m) aux‖ := by
  let W : Mat (((Fin m → Bool) × (Fin m → Bool)) × (dA_aux × dB_aux)) := (U ⊗ₖ U.map star) ⊗ₖ 1
  have h1 : regroupBipartiteVec (toEuclideanLin (((U ⊗ₖ (1 : Mat dA_aux)) * VA) ⊗ₖ
        ((U.map star ⊗ₖ (1 : Mat dB_aux)) * VB)) ψ) =
      toEuclideanLin W (regroupBipartiteVec (toEuclideanLin (VA ⊗ₖ VB) ψ)) := by
    rw [mul_kronecker_mul, eLin_mul', regroupBipartiteVec_toEuclideanLin_kronecker,
      one_kronecker_one]
  have h2 : toEuclideanLin W (tensorVec (maxEntangledState m) aux) =
      tensorVec (maxEntangledState m) aux := by
    rw [toEuclideanLin_kronecker_tensorVec, maxEntangledState_unitary_conj_invariant m hU,
      toLpLin_one 2, LinearMap.id_apply]
  conv_lhs =>
    rw [h1, ← h2, ← map_sub,
      norm_eLin_isom' (iso_kl (u_kron hU (map_star_mem_unitaryGroup_iff.mpr hU)))]

private lemma meas_majVec_sph (m : ℕ) :
    Measurable (fun x : Sph (2 * m) ↦ majoranaVec m (x : EucR (2 * m))) := by
  rw [show (fun x : Sph (2 * m) ↦ majoranaVec m (x : EucR (2 * m))) =
      fun x : Sph (2 * m) ↦ ∑ i, (((x : EucR (2 * m)).ofLp i : ℝ) : ℂ) • majoranaMat m i from
    funext fun x ↦ majoranaVec_def m (x : EucR (2 * m))]
  refine Matrix.measurable_iff.mpr fun _ _ ↦ ?_; simp only [Matrix.sum_apply, Matrix.smul_apply]
  exact Finset.measurable_sum _ fun i _ ↦ (Complex.continuous_ofReal.measurable.comp
    ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).measurable).mul measurable_const

private lemma meas_orth_sum_sph {n : ℕ} {d : Type*} (Q : OrthG n) (T : Fin n → Mat d) :
    Measurable (fun x : Sph n ↦
      ∑ i : Fin n, (⟪(orthBasisVec Q i : EucR n), (x : EucR n)⟫_ℝ : ℂ) • T i) := by
  refine Matrix.measurable_iff.mpr fun _ _ ↦ ?_; simp only [Matrix.sum_apply, Matrix.smul_apply]
  exact Finset.measurable_sum _ fun _ _ ↦ (Complex.continuous_ofReal.measurable.comp
    (continuous_const.inner continuous_subtype_val).measurable).mul measurable_const

private lemma meas_linExt_prod {n : ℕ} {d : Type*} (P : Sph n → Mat d) (hP : Measurable P)
    (L : OrthG n → EucR n → Mat d) (hL : ∀ Q x, L Q x = ∑ i : Fin n,
      (⟪(orthBasisVec Q i : EucR n), x⟫_ℝ : ℂ) • P (orthBasisVec Q i)) :
    Measurable (fun p : OrthG n × Sph n ↦ L p.1 (p.2 : EucR n)) := by
  rw [show (fun p : OrthG n × Sph n ↦ L p.1 (p.2 : EucR n)) = fun p ↦ ∑ i : Fin n,
      (⟪(orthBasisVec p.1 i : EucR n), (p.2 : EucR n)⟫_ℝ : ℂ) • P (orthBasisVec p.1 i) from
    funext fun p ↦ hL p.1 (p.2 : EucR n)]
  refine Matrix.measurable_iff.mpr fun _ _ ↦ ?_; simp only [Matrix.sum_apply, Matrix.smul_apply]
  exact Finset.measurable_sum _ fun i _ ↦ ((Complex.continuous_ofReal.comp
    ((continuous_subtype_val.comp ((continuous_orthBasisVec i).comp continuous_fst)).inner
      (continuous_subtype_val.comp continuous_snd))).measurable).mul
    (hP.comp ((measurable_orthBasisVec i).comp measurable_fst)).eval_matrix

private lemma int_sph_obs_err {m : ℕ} (hm : 1 ≤ m) {dS dK dAux : Type*} [Fintype dS]
    [DecidableEq dS] [Fintype dK] [DecidableEq dK] [Fintype dAux] [DecidableEq dAux]
    {ρ : Mat dS} (hρ : IsDensityMatrix ρ) (V : Matrix (dK × dAux) dS ℂ)
    (hV : IsComplexIsometry V) {P : Sph (2 * m) → Mat dS} (hPm : Measurable P)
    (hPu : ∀ x, P x ∈ unitaryGroup dS ℂ) {M : Sph (2 * m) → Mat dK}
    (hMm : Measurable M) (hMu : ∀ x, M x ∈ unitaryGroup dK ℂ) :
    Integrable (fun x : Sph (2 * m) ↦ stateSeminormSq ρ (V * P x - (M x ⊗ₖ 1) * V))
      (σM (2 * m)) := by
  have := isProbabilityMeasure_sigmaMeasure (by omega : 1 ≤ 2 * m)
  refine int_bdd_prob (meas_ss' ρ (meas_mat_sub' (meas_mat_mul' measurable_const hPm)
    (meas_mat_mul' (meas_kron' hMm measurable_const) measurable_const))) 4 fun x ↦ ?_
  rw [abs_of_nonneg (stateSeminormSq_nonneg hρ.1 _)]
  exact ss_sub_isom_le hρ (isComplexIsometry_mul hV (isoU (hPu x)))
    (isComplexIsometry_mul (iso_kl (hMu x)) hV)

private lemma stateSeminorm_linExt_le {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d] {ρ : Mat d}
    (hρ : IsDensityMatrix ρ) {P : Sph n → Mat d} (hP : ∀ x, P x ∈ unitaryGroup d ℂ)
    (Q : OrthG n) (x : Sph n) (L : Mat d) (hL : L = ∑ i : Fin n,
      (⟪(orthBasisVec Q i : EucR n), (x : EucR n)⟫_ℝ : ℂ) • P (orthBasisVec Q i)) :
    stateSeminorm ρ L ≤ (n : ℝ) := by
  rw [hL]
  have hpt (i : Fin n) : stateSeminorm ρ
      ((⟪(orthBasisVec Q i : EucR n), (x : EucR n)⟫_ℝ : ℂ) • P (orthBasisVec Q i)) ≤ 1 := by
    rw [stateSeminorm_smul, stateSeminorm_def, ss_isom_eq_one hρ (isoU (hP _)),
      Real.sqrt_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_inner_coe_sphere_le_one (orthBasisVec Q i) x
  exact (stateSeminorm_sum_le hρ.1 Finset.univ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hpt i).trans_eq (by simp))

private lemma stateSeminorm_sub_linExt_le {n : ℕ} {d : Type*} [Fintype d] [DecidableEq d]
    {ρ : Mat d} (hρ : IsDensityMatrix ρ) {P : Sph n → Mat d} (hP : ∀ x, P x ∈ unitaryGroup d ℂ)
    (Q : OrthG n) (x : Sph n) (L : Mat d) (hL : L = ∑ i : Fin n,
      (⟪(orthBasisVec Q i : EucR n), (x : EucR n)⟫_ℝ : ℂ) • P (orthBasisVec Q i)) :
    stateSeminorm ρ (P x - L) ≤ 1 + (n : ℝ) :=
  (stateSeminorm_sub_le hρ.1 _ _).trans <| by
    rw [stateSeminorm_def, ss_isom_eq_one hρ (isoU (hP _)), Real.sqrt_one]
    exact add_le_add le_rfl (stateSeminorm_linExt_le hρ hP Q x L hL)

private lemma linExt_err_int {m : ℕ} (hm : 1 ≤ m) {d : Type*} [Fintype d] [DecidableEq d]
    {ρ : Mat d} (hρ : IsDensityMatrix ρ) {P : Sph (2 * m) → Mat d} (hPm : Measurable P)
    (hPu : ∀ x, P x ∈ unitaryGroup d ℂ) (Q : OrthG (2 * m)) (L : EucR (2 * m) → Mat d)
    (hL : ∀ x, L x = ∑ i : Fin (2 * m),
      (⟪(orthBasisVec Q i : EucR (2 * m)), x⟫_ℝ : ℂ) • P (orthBasisVec Q i)) :
    Integrable (fun x : Sph (2 * m) ↦ stateSeminormSq ρ (P x - L (x : EucR (2 * m))))
      (σM (2 * m)) := by
  have := isProbabilityMeasure_sigmaMeasure (by omega : 1 ≤ 2 * m)
  refine int_bdd_prob (meas_ss' ρ (meas_mat_sub' hPm
    ((funext fun _ ↦ hL _) ▸ meas_orth_sum_sph Q _))) ((1 + 2 * (m : ℝ)) ^ 2) fun x ↦ ?_
  rw [abs_of_nonneg (stateSeminormSq_nonneg hρ.1 _), ← stateSeminorm_sq hρ.1]
  exact pow_le_pow_left₀ (stateSeminorm_nonneg _ _)
    ((stateSeminorm_sub_linExt_le hρ hPu Q x _ (hL _)).trans_eq (by push_cast; rfl)) 2

private lemma exists_good_basis_for_self_test {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) {dA dB : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (S : QuantumStrategy (Sph (2 * m)) (Sph (2 * m)) dA dB)
    (hopt : (grothendieckGame (2 * m) (by omega)).IsEpsOptimalQuantum ε S) :
    ∃ Qhat : OrthG (2 * m), ((2 * (m : ℝ))⁻¹ * ∑ i : Fin (2 * m),
      (Fintype.card (CG (2 * m)) : ℝ)⁻¹ * ∑ h : CG (2 * m),
        (stateSeminormSq (reducedStateA S.ψ)
            (approxCliffordA S Qhat h * S.A (orthBasisVec Qhat i) -
              approxCliffordA S Qhat (h * cliffordGen (2 * m) i)) +
          stateSeminormSq (reducedStateB S.ψ)
            (approxCliffordB S Qhat h * S.B (orthBasisVec Qhat i) -
              approxCliffordB S Qhat (h * cliffordGen (2 * m) i)))) ≤ 4660 * (2 * (m : ℝ)) * ε ∧
      (∫ x : Sph (2 * m), (stateSeminormSq (reducedStateA S.ψ)
          (S.A x - linExtA S Qhat (x : EucR (2 * m))) + stateSeminormSq (reducedStateB S.ψ)
          (S.B x - linExtB S Qhat (x : EucR (2 * m)))) ∂σM (2 * m)) ≤ 4660 * ε := by
  have hn_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have := isProbabilityMeasure_sigmaMeasure (by omega : 1 ≤ 2 * m)
  let ghErr (Q : OrthG (2 * m)) : ℝ := ∑ i : Fin (2 * m),
    (Fintype.card (CG (2 * m)) : ℝ)⁻¹ * ∑ h : CG (2 * m),
      (stateSeminormSq (reducedStateA S.ψ) (approxCliffordA S Q h * S.A (orthBasisVec Q i) -
          approxCliffordA S Q (h * cliffordGen (2 * m) i)) +
        stateSeminormSq (reducedStateB S.ψ) (approxCliffordB S Q h * S.B (orthBasisVec Q i) -
          approxCliffordB S Q (h * cliffordGen (2 * m) i)))
  let linErrFun (Q : OrthG (2 * m)) (x : Sph (2 * m)) : ℝ :=
    stateSeminormSq (reducedStateA S.ψ) (S.A x - linExtA S Q (x : EucR (2 * m))) +
      stateSeminormSq (reducedStateB S.ψ) (S.B x - linExtB S Q (x : EucR (2 * m)))
  let linErr (Q : OrthG (2 * m)) : ℝ := ∫ x : Sph (2 * m), linErrFun Q x ∂σM (2 * m)
  have hgh_int : Integrable ghErr (haarO (2 * m)) :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_approxClifford_gen_defect S i
  have hF_meas : Measurable (fun p : OrthG (2 * m) × Sph (2 * m) ↦ linErrFun p.1 p.2) :=
    (meas_ss' _ (meas_mat_sub' (S.measurable_A.comp measurable_snd)
      (meas_linExt_prod S.A S.measurable_A (linExtA S) (fun Q x ↦ linExtA_def S Q x)))).add
      (meas_ss' _ (meas_mat_sub' (S.measurable_B.comp measurable_snd)
        (meas_linExt_prod S.B S.measurable_B (linExtB S) (fun Q x ↦ linExtB_def S Q x))))
  have hρA := isDensityMatrix_reducedStateA S.norm_ψ
  have hρB := isDensityMatrix_reducedStateB S.norm_ψ
  have hlinFun_bdd (Q : OrthG (2 * m)) (x : Sph (2 * m)) :
      0 ≤ linErrFun Q x ∧ linErrFun Q x ≤ 2 * (1 + (2 * (m : ℝ))) ^ 2 := by
    refine ⟨add_nonneg (stateSeminormSq_nonneg hρA.1 _) (stateSeminormSq_nonneg hρB.1 _), ?_⟩
    have hA := (stateSeminorm_sub_linExt_le hρA (sAu S) Q x _
      (linExtA_def S Q _)).trans_eq (by push_cast; rfl)
    have hB := (stateSeminorm_sub_linExt_le hρB (sBu S) Q x _
      (linExtB_def S Q _)).trans_eq (by push_cast; rfl)
    dsimp only [linErrFun]; rw [← stateSeminorm_sq hρA.1, ← stateSeminorm_sq hρB.1]
    linarith [pow_le_pow_left₀ (stateSeminorm_nonneg _ _) hA 2,
      pow_le_pow_left₀ (stateSeminorm_nonneg _ _) hB 2]
  have hlin_int : Integrable linErr (haarO (2 * m)) := .of_bound
    (hF_meas.stronglyMeasurable.integral_prod_right (f := linErrFun)).aestronglyMeasurable
    (2 * (1 + 2 * (m : ℝ)) ^ 2) (ae_of_all _ fun Q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x ↦ (hlinFun_bdd Q x).1)]
      exact (integral_mono_of_nonneg (ae_of_all _ fun x ↦ (hlinFun_bdd Q x).1)
        (integrable_const _) (ae_of_all _ fun x ↦ (hlinFun_bdd Q x).2)).trans_eq (by simp))
  have htot_avg : (∫ Q : OrthG (2 * m), (2 * (m : ℝ))⁻¹ * ((2 * (m : ℝ))⁻¹ * ghErr Q) + linErr Q
      ∂haarO (2 * m)) ≤ 4660 * ε := by
    have hgh_avg : (∫ Q : OrthG (2 * m), ghErr Q ∂haarO (2 * m)) ≤
        (2 * (m : ℝ)) * (4656 * (2 * (m : ℝ)) * ε) := by
      dsimp only [ghErr]
      rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_approxClifford_gen_defect S i]
      exact (Finset.sum_le_sum fun i _ ↦ by
        simpa using approx_mul_generator_bound (by omega) hε0 hε1 S hopt i).trans_eq (by simp)
    rw [integral_add ((hgh_int.const_mul _).const_mul _) hlin_int, integral_const_mul,
      integral_const_mul]
    have hmul : (2 * (m : ℝ))⁻¹ * ((2 * (m : ℝ))⁻¹ * ∫ Q, ghErr Q ∂haarO (2 * m)) ≤ 4656 * ε :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgh_avg (by positivity))
        (by positivity)).trans_eq (by field_simp [hn_pos.ne'])
    linarith [linExt_approx_error (by omega : 1 ≤ 2 * m) hopt (S := S)]
  obtain ⟨Qhat, hQhat⟩ : ∃ Q, (2 * (m : ℝ))⁻¹ * ((2 * (m : ℝ))⁻¹ * ghErr Q) + linErr Q ≤
      4660 * ε := by
    by_contra hall; push Not at hall
    have hti : Integrable (fun Q ↦ (2 * (m : ℝ))⁻¹ * ((2 * (m : ℝ))⁻¹ * ghErr Q) + linErr Q)
        (haarO (2 * m)) := ((hgh_int.const_mul _).const_mul _).add hlin_int
    have h0 : ∫ Q, (((2 * (m : ℝ))⁻¹ * ((2 * (m : ℝ))⁻¹ * ghErr Q) + linErr Q) - 4660 * ε)
        ∂haarO (2 * m) = 0 := le_antisymm (by
      rw [integral_sub hti (integrable_const _), integral_const, probReal_univ, one_smul]
      linarith) (integral_nonneg fun Q ↦ (sub_pos.mpr (hall Q)).le)
    obtain ⟨Q, hQ⟩ := ((integral_eq_zero_iff_of_nonneg (fun Q ↦ (sub_pos.mpr (hall Q)).le)
      (hti.sub (integrable_const _))).mp h0).exists
    exact (sub_pos.mpr (hall Q)).ne' hQ
  have hgh0 : 0 ≤ ghErr Qhat := Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg (stateSeminormSq_nonneg hρA.1 _)
      (stateSeminormSq_nonneg hρB.1 _))
  have hlin0 : 0 ≤ linErr Qhat := integral_nonneg fun x ↦ (hlinFun_bdd Qhat x).1
  have hgh_nonneg : 0 ≤ (2 * (m : ℝ))⁻¹ * ((2 * (m : ℝ))⁻¹ * ghErr Qhat) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) hgh0)
  refine ⟨Qhat, ?_, by linarith only [hQhat, hgh_nonneg]⟩
  have h2 := mul_le_mul_of_nonneg_left (by linarith only [hQhat, hlin0] :
    (2 * (m : ℝ))⁻¹ * ((2 * (m : ℝ))⁻¹ * ghErr Qhat) ≤ 4660 * ε) hn_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h2; exact h2.trans_eq (by ring)

private lemma obs_err_sphere_side_le {m : ℕ} (hm : 1 ≤ m) {dH dK dAux : Type*} [Fintype dH]
    [DecidableEq dH] [Fintype dK] [DecidableEq dK] [Fintype dAux] [DecidableEq dAux]
    {ρ : Mat dH} (hρ : IsDensityMatrix ρ) (Qhat : OrthG (2 * m)) (V : Matrix (dK × dAux) dH ℂ)
    (hV : IsComplexIsometry V) (P : Sph (2 * m) → Mat dH) (hPm : Measurable P)
    (hPu : ∀ x, P x ∈ unitaryGroup dH ℂ) (L : EucR (2 * m) → Mat dH)
    (hL : ∀ x : EucR (2 * m), L x = ∑ i : Fin (2 * m),
      (⟪(orthBasisVec Qhat i : EucR (2 * m)), x⟫_ℝ : ℂ) • P (orthBasisVec Qhat i))
    (G : Sph (2 * m) → Mat dK) (Gi : Fin (2 * m) → Mat dK) (hGm : Measurable G)
    (hGu : ∀ x, G x ∈ unitaryGroup dK ℂ) (hG : ∀ x : Sph (2 * m), G x = ∑ i : Fin (2 * m),
      (⟪(orthBasisVec Qhat i : EucR (2 * m)), (x : EucR (2 * m))⟫_ℝ : ℂ) • Gi i) :
    (∫ x : Sph (2 * m), stateSeminormSq ρ (V * P x - (G x ⊗ₖ 1) * V) ∂σM (2 * m)) ≤
      2 * (∫ x : Sph (2 * m), stateSeminormSq ρ (P x - L x) ∂σM (2 * m)) +
        2 * ((2 * (m : ℝ))⁻¹ * ∑ i : Fin (2 * m),
          stateSeminormSq ρ (V * P (orthBasisVec Qhat i) - (Gi i ⊗ₖ 1) * V)) := by
  have := isProbabilityMeasure_sigmaMeasure (by omega : 1 ≤ 2 * m)
  have hρp := (isDensityMatrix_iff.mp hρ).1
  have herr_int := int_sph_obs_err hm hρ V hV hPm hPu hGm hGu
  have hlin_int := linExt_err_int hm hρ hPm hPu Qhat L hL
  have hlb_int : Integrable (fun x : Sph (2 * m) ↦
      stateSeminormSq ρ (V * L x - (G x ⊗ₖ 1) * V)) (σM (2 * m)) :=
    int_bdd_prob (meas_ss' ρ (meas_mat_sub' (meas_mat_mul' measurable_const
      ((funext fun _ ↦ hL _) ▸ meas_orth_sum_sph Qhat _))
      (meas_mat_mul' (meas_kron' hGm measurable_const) measurable_const)))
      ((2 * (m : ℝ) + 1) ^ 2) fun x ↦ by
      have h1 : stateSeminorm ρ (V * L x - (G x ⊗ₖ 1) * V) ≤ 2 * (m : ℝ) + 1 := by
        have hL1 := (stateSeminorm_linExt_le hρ hPu Qhat x _ (hL _)).trans_eq (by push_cast; rfl)
        have hG1 : stateSeminorm ρ ((G x ⊗ₖ (1 : Mat dAux)) * V) = 1 := by
          rw [stateSeminorm_def, ss_isom_eq_one hρ (isComplexIsometry_mul (iso_kl (hGu x)) hV),
            Real.sqrt_one]
        have htri := stateSeminorm_sub_le hρp (V * L x) ((G x ⊗ₖ (1 : Mat dAux)) * V)
        rw [stateSeminorm_isometry_mul _ _ hV, hG1] at htri
        linarith
      rw [abs_of_nonneg (stateSeminormSq_nonneg hρp _), ← stateSeminorm_sq hρp]
      exact pow_le_pow_left₀ (stateSeminorm_nonneg _ _) h1 2
  have hsph : (∫ x : Sph (2 * m), stateSeminormSq ρ (V * L (x : EucR (2 * m)) - (G x ⊗ₖ 1) * V)
      ∂σM (2 * m)) = (2 * (m : ℝ))⁻¹ * ∑ i : Fin (2 * m),
        stateSeminormSq ρ (V * P (orthBasisVec Qhat i) - (Gi i ⊗ₖ 1) * V) := by
    have hlin_pt (x : Sph (2 * m)) :
        V * L (x : EucR (2 * m)) - (G x ⊗ₖ (1 : Mat dAux)) * V = ∑ i : Fin (2 * m),
          (⟪(orthBasisVec Qhat i : EucR (2 * m)), (x : EucR (2 * m))⟫_ℝ : ℂ) •
            (V * P (orthBasisVec Qhat i) - (Gi i ⊗ₖ (1 : Mat dAux)) * V) := by
      rw [hL, hG, sum_kron', Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.mul_smul, smul_kronecker, Matrix.smul_mul, ← smul_sub]
    simp_rw [hlin_pt]
    rw [stateSeminormSq_sphere_average_orthBasis (by omega) ρ Qhat _]; push_cast; rw [one_div]
  have hint := integral_mono herr_int ((hlin_int.const_mul 2).add (hlb_int.const_mul 2))
    fun x ↦ by
      rw [show V * P x - (G x ⊗ₖ 1) * V = V * (P x - L x) + (V * L x - (G x ⊗ₖ 1) * V) by
        rw [Matrix.mul_sub]; abel]
      have htri := stateSeminormSq_add_le hρp (V * (P x - L x)) (V * L x - (G x ⊗ₖ 1) * V)
      rwa [stateSeminormSq_isometry_mul _ _ hV] at htri
  rwa [integral_add' (hlin_int.const_mul 2) (hlb_int.const_mul 2), integral_const_mul,
    integral_const_mul, hsph] at hint

private lemma obs_err_sphere_sum_le {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε)
    {dA dB dA_aux dB_aux : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dA_aux] [DecidableEq dA_aux] [Fintype dB_aux] [DecidableEq dB_aux]
    (S : QuantumStrategy (Sph (2 * m)) (Sph (2 * m)) dA dB) (Qhat : OrthG (2 * m))
    (VA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ) (hVA : IsComplexIsometry VA)
    (VB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ) (hVB : IsComplexIsometry VB)
    (hgh : (2 * (m : ℝ))⁻¹ * ∑ i : Fin (2 * m),
      (stateSeminormSq (reducedStateA S.ψ)
          (VA * S.A (orthBasisVec Qhat i) - (majoranaMat m i ⊗ₖ 1) * VA) +
        stateSeminormSq (reducedStateB S.ψ)
          (VB * S.B (orthBasisVec Qhat i) - ((majoranaMat m i).map star ⊗ₖ 1) * VB)) ≤
      4660 * (2 * (m : ℝ)) * ε)
    (hlin : (∫ x : Sph (2 * m), (stateSeminormSq (reducedStateA S.ψ)
        (S.A x - linExtA S Qhat (x : EucR (2 * m))) + stateSeminormSq (reducedStateB S.ψ)
        (S.B x - linExtB S Qhat (x : EucR (2 * m)))) ∂σM (2 * m)) ≤ 4660 * ε) :
    (∫ x : Sph (2 * m), stateSeminormSq (reducedStateA S.ψ) (VA * S.A x -
        (majoranaBasisVec m Qhat (x : EucR (2 * m)) ⊗ₖ 1) * VA) ∂σM (2 * m)) +
      (∫ y : Sph (2 * m), stateSeminormSq (reducedStateB S.ψ) (VB * S.B y -
        ((majoranaBasisVec m Qhat (y : EucR (2 * m))).map star ⊗ₖ 1) * VB)
        ∂σM (2 * m)) ≤ 13980 * (2 * (m : ℝ)) * ε := by
  have hm_maj : Measurable (fun x : Sph (2 * m) ↦ majoranaBasisVec m Qhat (x : EucR (2 * m))) :=
    (funext fun _ ↦ majoranaBasisVec_def m Qhat _) ▸ meas_orth_sum_sph Qhat _
  have hρA := isDensityMatrix_reducedStateA S.norm_ψ
  have hρB := isDensityMatrix_reducedStateB S.norm_ψ
  have hsideA := obs_err_sphere_side_le hm hρA Qhat VA hVA S.A S.measurable_A (sAu S)
    (linExtA S Qhat) (fun x ↦ linExtA_def S Qhat x)
    (fun x ↦ majoranaBasisVec m Qhat (x : EucR (2 * m))) (majoranaMat m) hm_maj
    (majBasisVec_u Qhat) (fun x ↦ majoranaBasisVec_def m Qhat _)
  have hsideB := obs_err_sphere_side_le hm hρB Qhat VB hVB S.B S.measurable_B (sBu S)
    (linExtB S Qhat) (fun y ↦ linExtB_def S Qhat y)
    (fun y ↦ (majoranaBasisVec m Qhat (y : EucR (2 * m))).map star)
    (fun i ↦ (majoranaMat m i).map star) (meas_mat_map_star hm_maj)
    (fun y ↦ map_star_mem_unitaryGroup_iff.mpr (majBasisVec_u Qhat y))
    (fun y ↦ by rw [majoranaBasisVec_def, sum_smul_map_star])
  have hlin_sum : (∫ x, stateSeminormSq (reducedStateA S.ψ)
        (S.A x - linExtA S Qhat (x : EucR (2 * m))) ∂σM (2 * m)) +
      (∫ y, stateSeminormSq (reducedStateB S.ψ)
        (S.B y - linExtB S Qhat (y : EucR (2 * m))) ∂σM (2 * m)) ≤ 4660 * ε := by
    rwa [← integral_add
      (linExt_err_int hm hρA S.measurable_A (sAu S) Qhat _ (fun x ↦ linExtA_def S Qhat x))
      (linExt_err_int hm hρB S.measurable_B (sBu S) Qhat _ (fun y ↦ linExtB_def S Qhat y))]
  have hgh_sum : (2 * (m : ℝ))⁻¹ * ∑ i : Fin (2 * m), stateSeminormSq (reducedStateA S.ψ)
        (VA * S.A (orthBasisVec Qhat i) - (majoranaMat m i ⊗ₖ 1) * VA) +
      (2 * (m : ℝ))⁻¹ * ∑ i : Fin (2 * m), stateSeminormSq (reducedStateB S.ψ)
        (VB * S.B (orthBasisVec Qhat i) - ((majoranaMat m i).map star ⊗ₖ 1) * VB) ≤
      4660 * (2 * (m : ℝ)) * ε := by rwa [← mul_add, ← Finset.sum_add_distrib]
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hε_le : 2 * (4660 * ε) ≤ 4660 * (2 * (m : ℝ)) * ε := (mul_le_mul_of_nonneg_right
    (by linarith only [hm_ge1] : (2 : ℝ) * 4660 ≤ 4660 * (2 * (m : ℝ))) hε0).trans_eq' (by ring)
  have h1 := add_le_add hsideA hsideB; rw [add_add_add_comm, ← mul_add, ← mul_add] at h1
  exact h1.trans ((add_le_add ((mul_le_mul_of_nonneg_left hlin_sum zero_le_two).trans hε_le)
    (mul_le_mul_of_nonneg_left hgh_sum zero_le_two)).trans_eq (by ring))

private lemma state_dist_of_obs_err {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε)
    {dA dB dA_aux dB_aux : Type*} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dA_aux] [DecidableEq dA_aux] [Fintype dB_aux] [DecidableEq dB_aux]
    (S : QuantumStrategy (Sph (2 * m)) (Sph (2 * m)) dA dB)
    (hopt : (grothendieckGame (2 * m) (by omega)).IsEpsOptimalQuantum ε S)
    (Qhat : OrthG (2 * m)) (VA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ)
    (hVA : IsComplexIsometry VA) (VB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ)
    (hVB : IsComplexIsometry VB)
    (hobs : (∫ x : Sph (2 * m), stateSeminormSq (reducedStateA S.ψ) (VA * S.A x -
        (majoranaBasisVec m Qhat (x : EucR (2 * m)) ⊗ₖ 1) * VA) ∂σM (2 * m)) +
      (∫ y : Sph (2 * m), stateSeminormSq (reducedStateB S.ψ) (VB * S.B y -
        ((majoranaBasisVec m Qhat (y : EucR (2 * m))).map star ⊗ₖ 1) * VB)
        ∂σM (2 * m)) ≤ 13980 * (2 * (m : ℝ)) * ε) :
    ∃ aux : EucC (dA_aux × dB_aux), ‖aux‖ = 1 ∧ ‖regroupBipartiteVec
      (toEuclideanLin (VA ⊗ₖ VB) S.ψ) - tensorVec (maxEntangledState m) aux‖ ^ 2 ≤
        27960 * (2 * (m : ℝ)) ^ 2 * ε := by
  have := isProbabilityMeasure_sigmaMeasure (by omega : 1 ≤ 2 * m)
  let φ := regroupBipartiteVec (toEuclideanLin (VA ⊗ₖ VB) S.ψ)
  have hφ_norm : ‖φ‖ = 1 := by
    rw [regroupBipartiteVec.norm_map, norm_eLin_isom' (isComplexIsometry_kronecker hVA hVB) S.ψ,
      S.norm_ψ]
  have hm_maj : Measurable (fun x : Sph (2 * m) ↦ majoranaBasisVec m Qhat (x : EucR (2 * m))) :=
    (funext fun _ ↦ majoranaBasisVec_def m Qhat _) ▸ meas_orth_sum_sph Qhat _
  have hgA_int := int_sph_obs_err hm (isDensityMatrix_reducedStateA S.norm_ψ) VA hVA
    S.measurable_A (sAu S) hm_maj (majBasisVec_u Qhat)
  have hgB_int := int_sph_obs_err hm (isDensityMatrix_reducedStateB S.norm_ψ) VB hVB
    S.measurable_B (sBu S) (meas_mat_map_star hm_maj)
    (fun y ↦ map_star_mem_unitaryGroup_iff.mpr (majBasisVec_u Qhat y))
  have hgC_int := integrable_consFun (by omega : 1 ≤ 2 * m) S
  let diffFun (x : Sph (2 * m)) : ℝ := ‖toEuclideanLin
    ((majoranaBasisVec m Qhat (x : EucR (2 * m)) ⊗ₖ 1 - 1 ⊗ₖ
      (majoranaBasisVec m Qhat (x : EucR (2 * m))).map star) ⊗ₖ
      (1 : Mat (dA_aux × dB_aux))) φ‖ ^ 2
  have hdiff_int : Integrable diffFun (σM (2 * m)) := by
    have hρφ := isDensityMatrix_reducedStateA hφ_norm
    rw [show diffFun = fun x : Sph (2 * m) ↦ stateSeminormSq (reducedStateA φ)
        (majoranaBasisVec m Qhat (x : EucR (2 * m)) ⊗ₖ 1 -
          1 ⊗ₖ (majoranaBasisVec m Qhat (x : EucR (2 * m))).map star) from
      funext fun x ↦ (stateSeminormSq_reducedStateA φ _).symm]
    refine int_bdd_prob (meas_ss' _ (meas_mat_sub' (meas_kron' hm_maj measurable_const)
      (meas_kron' measurable_const (meas_mat_map_star hm_maj)))) 4 fun x ↦ ?_
    rw [abs_of_nonneg (stateSeminormSq_nonneg hρφ.1 _)]
    exact ss_sub_isom_le hρφ (iso_kl (majBasisVec_u Qhat x))
      (iso_kr (map_star_mem_unitaryGroup_iff.mpr (majBasisVec_u Qhat x)))
  have hpt (x : Sph (2 * m)) : diffFun x ≤ 3 * stateSeminormSq (reducedStateA S.ψ)
        (VA * S.A x - (majoranaBasisVec m Qhat (x : EucR (2 * m)) ⊗ₖ 1) * VA) +
      3 * ‖toEuclideanLin (S.A x ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B x) S.ψ‖ ^ 2 +
      3 * stateSeminormSq (reducedStateB S.ψ) (VB * S.B x -
        ((majoranaBasisVec m Qhat (x : EucR (2 * m))).map star ⊗ₖ 1) * VB) := by
    let γQ := majoranaBasisVec m Qhat (x : EucR (2 * m))
    let E₁ := ((γQ ⊗ₖ (1 : Mat dA_aux)) * VA - VA * S.A x) ⊗ₖ VB
    let E₂ := (VA ⊗ₖ VB) * (S.A x ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B x)
    let E₃ := VA ⊗ₖ (VB * S.B x - (γQ.map star ⊗ₖ (1 : Mat dB_aux)) * VB)
    have hrew : toEuclideanLin ((γQ ⊗ₖ 1 - 1 ⊗ₖ γQ.map star) ⊗ₖ
        (1 : Mat (dA_aux × dB_aux))) φ =
        regroupBipartiteVec (toEuclideanLin (E₁ + E₂ + E₃) S.ψ) := by
      have hmat : ((γQ ⊗ₖ (1 : Mat dA_aux)) * VA) ⊗ₖ VB -
          VA ⊗ₖ ((γQ.map star ⊗ₖ (1 : Mat dB_aux)) * VB) = E₁ + E₂ + E₃ := by
        dsimp only [E₁, E₂, E₃]
        rw [sub_kron', kron_sub', Matrix.mul_sub, ← mul_kronecker_mul, ← mul_kronecker_mul,
          Matrix.mul_one, Matrix.mul_one]; abel
      rw [← hmat, sub_kron', ← one_kronecker_one (α := ℂ) (m := dA_aux) (n := dB_aux), map_sub,
        map_sub, LinearMap.sub_apply, LinearMap.sub_apply, map_sub,
        ← regroupBipartiteVec_toEuclideanLin_kronecker,
        ← regroupBipartiteVec_toEuclideanLin_kronecker, ← eLin_mul', ← eLin_mul',
        ← mul_kronecker_mul, ← mul_kronecker_mul, one_kronecker_one, one_kronecker_one,
        Matrix.one_mul, Matrix.one_mul]
    have hn1 : ‖toEuclideanLin E₁ S.ψ‖ ^ 2 =
        stateSeminormSq (reducedStateA S.ψ) (VA * S.A x - (γQ ⊗ₖ 1) * VA) := by
      rw [← stateSeminormSq_neg (reducedStateA S.ψ), neg_sub, stateSeminormSq_reducedStateA,
        show E₁ = (1 ⊗ₖ VB) * (((γQ ⊗ₖ 1) * VA - VA * S.A x) ⊗ₖ (1 : Mat dB)) from by
          rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one], eLin_mul',
        norm_eLin_isom' (isComplexIsometry_kronecker isComplexIsometry_one hVB)]
    have hn2 : ‖toEuclideanLin E₂ S.ψ‖ ^ 2 =
        ‖toEuclideanLin (S.A x ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B x) S.ψ‖ ^ 2 := by
      rw [show E₂ = _ from rfl, eLin_mul', norm_eLin_isom' (isComplexIsometry_kronecker hVA hVB)]
    have hn3 : ‖toEuclideanLin E₃ S.ψ‖ ^ 2 =
        stateSeminormSq (reducedStateB S.ψ) (VB * S.B x - (γQ.map star ⊗ₖ 1) * VB) := by
      rw [stateSeminormSq_reducedStateB, show E₃ =
          (VA ⊗ₖ 1) * ((1 : Mat dA) ⊗ₖ (VB * S.B x - (γQ.map star ⊗ₖ 1) * VB)) from by
          rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul], eLin_mul',
        norm_eLin_isom' (isComplexIsometry_kronecker hVA isComplexIsometry_one)]
    dsimp only [diffFun]; rw [hrew, regroupBipartiteVec.norm_map, map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply, ← hn1, ← hn2, ← hn3]
    have htri := (norm_add_le (toEuclideanLin E₁ S.ψ + toEuclideanLin E₂ S.ψ)
      (toEuclideanLin E₃ S.ψ)).trans (add_le_add (norm_add_le _ _) le_rfl)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2,
      sq_nonneg (‖toEuclideanLin E₁ S.ψ‖ - ‖toEuclideanLin E₂ S.ψ‖),
      sq_nonneg (‖toEuclideanLin E₂ S.ψ‖ - ‖toEuclideanLin E₃ S.ψ‖),
      sq_nonneg (‖toEuclideanLin E₁ S.ψ‖ - ‖toEuclideanLin E₃ S.ψ‖)]
  have hcons_le : (∫ x : Sph (2 * m), diffFun x ∂σM (2 * m)) ≤
      3 * (13980 * (2 * (m : ℝ)) * ε + 4 * ε) := by
    have h12 : Integrable (fun x : Sph (2 * m) ↦
        3 * stateSeminormSq (reducedStateA S.ψ)
            (VA * S.A x - (majoranaBasisVec m Qhat (x : EucR (2 * m)) ⊗ₖ 1) * VA) +
          3 * ‖toEuclideanLin (S.A x ⊗ₖ (1 : Mat dB) - (1 : Mat dA) ⊗ₖ S.B x) S.ψ‖ ^ 2)
        (σM (2 * m)) := (hgA_int.const_mul 3).add (hgC_int.const_mul 3)
    have hm1 := integral_mono hdiff_int (h12.add (hgB_int.const_mul 3)) hpt
    rw [integral_add' h12 (hgB_int.const_mul 3), integral_add (hgA_int.const_mul 3)
      (hgC_int.const_mul 3), integral_const_mul, integral_const_mul, integral_const_mul] at hm1
    linarith [average_consistency_bound (by omega : 1 ≤ 2 * m) hopt (S := S)]
  obtain ⟨aux, haux_norm, hφ_dist⟩ :=
    exists_aux_state_of_majorana_consistency hm φ hφ_norm Qhat (by positivity) hcons_le
  have hsq := (pow_le_pow_left₀ (norm_nonneg _) hφ_dist 2).trans_eq (Real.sq_sqrt (by positivity))
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  exact ⟨aux, haux_norm, hsq.trans (by nlinarith [hm_ge1, hε0])⟩

/-- **Theorem 5.8**: for any $m \ge 1$, $0 \le \varepsilon < 1$, and
any $\varepsilon$-optimal quantum strategy $S$ for $G_{2m}$, there exist local isometries $\Phi_A,
\Phi_B$ and a unit auxiliary state $|\mathrm{aux}\rangle$ certifying $|\psi\rangle$ within
$27960 (2m)^2 \varepsilon$ and both $A(x), B(y)$ on average over $x, y \sim \sigma_{2m}$ within
$13980 (2m) \varepsilon$. -/
theorem majorana_self_testing {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {dA : Type uA} {dB : Type uB} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB)
    (hopt : (grothendieckGame (2 * m) (by omega)).IsEpsOptimalQuantum ε S) :
    ∃ (dA_aux : Type uA) (dB_aux : Type uB) (_ : Fintype dA_aux) (_ : DecidableEq dA_aux)
      (_ : Fintype dB_aux) (_ : DecidableEq dB_aux)
      (ΦA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ)
      (ΦB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ)
      (aux : EuclideanSpace ℂ (dA_aux × dB_aux)),
      IsComplexIsometry ΦA ∧ IsComplexIsometry ΦB ∧ ‖aux‖ = 1 ∧
        ‖regroupBipartiteVec (Matrix.toEuclideanLin (ΦA ⊗ₖ ΦB) S.ψ) -
            tensorVec (maxEntangledState m) aux‖ ^ 2 ≤
          27960 * (2 * (m : ℝ)) ^ 2 * ε ∧
        (∫ x : Sphere (2 * m),
          stateSeminormSq (reducedStateA S.ψ)
            (ΦA * S.A x -
              (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) ⊗ₖ 1) * ΦA)
          ∂sigmaMeasure (2 * m)) ≤ 13980 * (2 * (m : ℝ)) * ε ∧
        (∫ y : Sphere (2 * m),
          stateSeminormSq (reducedStateB S.ψ)
            (ΦB * S.B y -
              ((majoranaVec m (y : EuclideanSpace ℝ (Fin (2 * m)))).map star ⊗ₖ 1) * ΦB)
          ∂sigmaMeasure (2 * m)) ≤ 13980 * (2 * (m : ℝ)) * ε := by
  have := isProbabilityMeasure_sigmaMeasure (by omega : 1 ≤ 2 * m)
  obtain ⟨Qhat, hgh_Qhat, hlin_Qhat⟩ := exists_good_basis_for_self_test hm hε0 hε1 S hopt
  let VA := ghIrrepIsometryFin (majoranaCliffordRep m) (approxCliffordA S Qhat)
  let VB := ghIrrepIsometryFin (majoranaCliffordDualRep m) (approxCliffordB S Qhat)
  have hVA_iso : IsComplexIsometry VA := ghIrrepIsometryFin_isComplexIsometry
    (majoranaCliffordRep m) (majoranaCliffordRep_mem_unitaryGroup m)
    (isIrreducible_majoranaCliffordRep m) (approxCliffordA S Qhat)
    (approxCliffordA_mem_unitaryGroup S Qhat)
    (fun g ↦ majoranaCliffordRep_char_proj m (approxCliffordA_mul_cliffordJ S Qhat) g)
  have hVB_iso : IsComplexIsometry VB := ghIrrepIsometryFin_isComplexIsometry
    (majoranaCliffordDualRep m) (majoranaCliffordDualRep_mem_unitaryGroup m)
    (isIrreducible_majoranaCliffordDualRep m) (approxCliffordB S Qhat)
    (approxCliffordB_mem_unitaryGroup S Qhat)
    (fun g ↦ majoranaCliffordDualRep_char_proj m (approxCliffordB_mul_cliffordJ S Qhat) g)
  have hgh : (2 * (m : ℝ))⁻¹ * ∑ i : Fin (2 * m),
      (stateSeminormSq (reducedStateA S.ψ) (VA * S.A (orthBasisVec Qhat i) -
          (majoranaMat m i ⊗ₖ 1) * VA) +
        stateSeminormSq (reducedStateB S.ψ) (VB * S.B (orthBasisVec Qhat i) -
          ((majoranaMat m i).map star ⊗ₖ 1) * VB)) ≤ 4660 * (2 * (m : ℝ)) * ε := by
    refine le_trans (congrArg ((2 * (m : ℝ))⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)).le
      hgh_Qhat
    have hA := thm_gowers_hatami_irrep_fin (majoranaCliffordRep m)
      (majoranaCliffordRep_mem_unitaryGroup m) (isIrreducible_majoranaCliffordRep m)
      (approxCliffordA S Qhat) (approxCliffordA_mem_unitaryGroup S Qhat)
      (fun g ↦ majoranaCliffordRep_char_proj m (approxCliffordA_mul_cliffordJ S Qhat) g)
      (cliffordGen (2 * m) i) (reducedStateA S.ψ)
    have hB := thm_gowers_hatami_irrep_fin (majoranaCliffordDualRep m)
      (majoranaCliffordDualRep_mem_unitaryGroup m) (isIrreducible_majoranaCliffordDualRep m)
      (approxCliffordB S Qhat) (approxCliffordB_mem_unitaryGroup S Qhat)
      (fun g ↦ majoranaCliffordDualRep_char_proj m (approxCliffordB_mul_cliffordJ S Qhat) g)
      (cliffordGen (2 * m) i) (reducedStateB S.ψ)
    simp only [approxCliffordA_cliffordGen, majoranaCliffordRep_cliffordGen,
      approxCliffordB_cliffordGen, majoranaCliffordDualRep_cliffordGen] at hA hB
    rw [hA, hB, ← mul_add, ← Finset.sum_add_distrib]
  have hobs_sum := obs_err_sphere_sum_le hm hε0 S Qhat VA hVA_iso VB hVB_iso hgh hlin_Qhat
  obtain ⟨aux, haux_norm, hφ_dist_sq⟩ :=
    state_dist_of_obs_err hm hε0 S hopt Qhat VA hVA_iso VB hVB_iso hobs_sum
  have hA0 : 0 ≤ ∫ x, stateSeminormSq (reducedStateA S.ψ) (VA * S.A x -
      (majoranaBasisVec m Qhat (x : EucR (2 * m)) ⊗ₖ 1) * VA) ∂σM (2 * m) :=
    integral_nonneg fun _ ↦ stateSeminormSq_nonneg (posSemidef_reducedStateA S.ψ) _
  have hB0 : 0 ≤ ∫ y, stateSeminormSq (reducedStateB S.ψ) (VB * S.B y -
      ((majoranaBasisVec m Qhat (y : EucR (2 * m))).map star ⊗ₖ 1) * VB) ∂σM (2 * m) :=
    integral_nonneg fun _ ↦ stateSeminormSq_nonneg (posSemidef_reducedStateB S.ψ) _
  let U := majoranaBasisUnitary m Qhat; have hU := majoranaBasisUnitary_mem_unitaryGroup m Qhat
  let ΦA : Matrix ((Fin m → Bool) × ((Fin m → Bool) × dA)) dA ℂ := (U ⊗ₖ 1) * VA
  let ΦB : Matrix ((Fin m → Bool) × ((Fin m → Bool) × dB)) dB ℂ := (U.map star ⊗ₖ 1) * VB
  refine ⟨(Fin m → Bool) × dA, (Fin m → Bool) × dB, inferInstance, inferInstance, inferInstance,
    inferInstance, ΦA, ΦB, aux, isComplexIsometry_mul (iso_kl hU) hVA_iso,
    isComplexIsometry_mul (iso_kl (map_star_mem_unitaryGroup_iff.mpr hU)) hVB_iso,
    haux_norm, ?_, ?_, ?_⟩
  · rw [rot_state_dist S.ψ VA VB hU aux]; exact hφ_dist_sq
  · simp_rw [show ∀ x : Sph (2 * m), stateSeminormSq (reducedStateA S.ψ)
        (ΦA * S.A x - (majoranaVec m (x : EucR (2 * m)) ⊗ₖ 1) * ΦA) =
        stateSeminormSq (reducedStateA S.ψ) (VA * S.A x -
          (majoranaBasisVec m Qhat (x : EucR (2 * m)) ⊗ₖ 1) * VA) from
      fun x ↦ rot_obs_eq _ _ hU (maj_conj_r Qhat _) VA]; linarith
  · simp_rw [show ∀ y : Sph (2 * m), stateSeminormSq (reducedStateB S.ψ)
        (ΦB * S.B y - ((majoranaVec m (y : EucR (2 * m))).map star ⊗ₖ 1) * ΦB) =
        stateSeminormSq (reducedStateB S.ψ) (VB * S.B y -
          ((majoranaBasisVec m Qhat (y : EucR (2 * m))).map star ⊗ₖ 1) * VB) from
      fun y ↦ rot_obs_eq _ _ (map_star_mem_unitaryGroup_iff.mpr hU)
        (mul_map_star_eq (maj_conj_r Qhat _)) VB]; linarith

private def embId (m : ℕ) (d : Type*) [DecidableEq d] : Matrix ((Fin m → Bool) × d) d ℂ :=
  Matrix.of fun p j ↦ if p.1 = (fun _ ↦ false) ∧ p.2 = j then 1 else 0

private lemma embId_isom (m : ℕ) (d : Type*) [Fintype d] [DecidableEq d] :
    IsComplexIsometry (embId m d) := by
  rw [isComplexIsometry_iff]; ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, embId, of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (fun _ ↦ false) (fun _ _ hb ↦ by simp [hb]) (by simp),
    Finset.sum_eq_single i (fun _ _ hki ↦ by simp [hki]) (by simp)]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

private lemma embId_obs_le {m : ℕ} (hm : 1 ≤ m) {d : Type*} [Fintype d] [DecidableEq d]
    {ρ : Mat d} (hρ : IsDensityMatrix ρ) {P : Sph (2 * m) → Mat d} (hPm : Measurable P)
    (hPu : ∀ x, P x ∈ unitaryGroup d ℂ) {M : Sph (2 * m) → Mat (Fin m → Bool)}
    (hMm : Measurable M) (hMu : ∀ x, M x ∈ unitaryGroup (Fin m → Bool) ℂ) :
    (∫ x, stateSeminormSq ρ (embId m d * P x - (M x ⊗ₖ 1) * embId m d) ∂σM (2 * m)) ≤ 4 := by
  have := isProbabilityMeasure_sigmaMeasure (by omega : 1 ≤ 2 * m)
  refine (integral_mono (int_sph_obs_err hm hρ (embId m d) (embId_isom m d) hPm hPu hMm hMu)
    (integrable_const 4) fun x ↦ ss_sub_isom_le hρ (isComplexIsometry_mul (embId_isom m d)
      (isoU (hPu x))) (isComplexIsometry_mul (iso_kl (hMu x)) (embId_isom m d))).trans_eq
    (by simp)

/-- **Theorem 1.1 (, `intro.tex:81-90`)**: there exist universal
constants $C_1, C_2 > 0$ such that for all $m \ge 1$ and every quantum strategy $S$ achieving bias
at least $(1 - \varepsilon)\beta_{\mathrm{q}}(G_{2m})$, local isometries $\Phi_A, \Phi_B$ and a
unit auxiliary state $|\mathrm{aux}\rangle$ satisfy the $C_1 (2m)^2 \varepsilon$ state bound
and $C_2 (2m) \varepsilon$ averaged observable bounds in purification norm. -/
theorem intro_majorana_self_testing :
    ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ),
      ∀ {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} {dA : Type uA} {dB : Type uB}
        [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
        (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB),
        (1 - ε) * (grothendieckGame (2 * m) (by omega)).optQuantumBias ≤
          (grothendieckGame (2 * m) (by omega)).quantumBias S →
        ∃ (dA_aux : Type uA) (dB_aux : Type uB) (_ : Fintype dA_aux) (_ : DecidableEq dA_aux)
          (_ : Fintype dB_aux) (_ : DecidableEq dB_aux)
          (ΦA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ)
          (ΦB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ)
          (aux : EuclideanSpace ℂ (dA_aux × dB_aux)),
          IsComplexIsometry ΦA ∧ IsComplexIsometry ΦB ∧ ‖aux‖ = 1 ∧
            ‖regroupBipartiteVec (Matrix.toEuclideanLin (ΦA ⊗ₖ ΦB) S.ψ) -
                tensorVec (maxEntangledState m) aux‖ ^ 2 ≤
              C₁ * (2 * (m : ℝ)) ^ 2 * ε ∧
            (∫ x : Sphere (2 * m),
              ‖Matrix.toEuclideanLin ((ΦA * S.A x -
                  (majoranaVec m (x : EuclideanSpace ℝ (Fin (2 * m))) ⊗ₖ 1) * ΦA) ⊗ₖ
                (1 : Matrix dB dB ℂ)) S.ψ‖ ^ 2
              ∂sigmaMeasure (2 * m)) ≤ C₂ * (2 * (m : ℝ)) * ε ∧
            (∫ y : Sphere (2 * m),
              ‖Matrix.toEuclideanLin ((1 : Matrix dA dA ℂ) ⊗ₖ
                (ΦB * S.B y -
                  ((majoranaVec m (y : EuclideanSpace ℝ (Fin (2 * m)))).map star ⊗ₖ 1) *
                    ΦB))
                S.ψ‖ ^ 2
              ∂sigmaMeasure (2 * m)) ≤ C₂ * (2 * (m : ℝ)) * ε := by
  refine ⟨27960, by norm_num, 13980, by norm_num, fun {m} hm {ε} {dA dB} _ _ _ _ S hopt ↦ ?_⟩
  have hε0 : 0 ≤ ε := by
    have hq := (grothendieckGame (2 * m) (by omega)).quantumBias_le_optQuantumBias S
    have hp : 0 < (grothendieckGame (2 * m) (by omega)).optQuantumBias := by
      rw [grothendieckGame_optQuantumBias (by omega)]
      have := zConst_pos (by omega : 1 ≤ 2 * m); positivity
    nlinarith
  by_cases hε1 : ε < 1
  · obtain ⟨dA_aux, dB_aux, h1, h2, h3, h4, ΦA, ΦB, aux, hΦA, hΦB, haux, hs, ha, hb⟩ :=
      majorana_self_testing hm hε0 hε1 S
        ((XORGame.isEpsOptimalQuantum_iff (grothendieckGame (2 * m) (by omega)) ε S).mpr hopt)
    simp_rw [← stateSeminormSq_reducedStateA, ← stateSeminormSq_reducedStateB]
    exact ⟨dA_aux, dB_aux, h1, h2, h3, h4, ΦA, ΦB, aux, hΦA, hΦB, haux, hs, ha, hb⟩
  · have hε_ge1 : 1 ≤ ε := not_lt.mp hε1
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    refine ⟨dA, dB, inferInstance, inferInstance, inferInstance, inferInstance, embId m dA,
      embId m dB, S.ψ, embId_isom m dA, embId_isom m dB, S.norm_ψ, ?_, ?_, ?_⟩
    · have htri : ‖regroupBipartiteVec (toEuclideanLin (embId m dA ⊗ₖ embId m dB) S.ψ) -
          tensorVec (maxEntangledState m) S.ψ‖ ≤ 2 := (norm_sub_le _ _).trans <| by
        rw [regroupBipartiteVec.norm_map, norm_eLin_isom'
          (isComplexIsometry_kronecker (embId_isom m dA) (embId_isom m dB)) S.ψ, norm_tensorVec,
          norm_maxEntangledState, S.norm_ψ]; norm_num
      nlinarith [norm_nonneg (regroupBipartiteVec
        (toEuclideanLin (embId m dA ⊗ₖ embId m dB) S.ψ) - tensorVec (maxEntangledState m) S.ψ)]
    · simp_rw [← stateSeminormSq_reducedStateA]
      have := embId_obs_le hm (isDensityMatrix_reducedStateA S.norm_ψ) S.measurable_A (sAu S)
        (meas_majVec_sph m) majVec_u; nlinarith
    · simp_rw [← stateSeminormSq_reducedStateB]
      have := embId_obs_le hm (isDensityMatrix_reducedStateB S.norm_ψ) S.measurable_B (sBu S)
        (meas_mat_map_star (meas_majVec_sph m))
        (fun y ↦ map_star_mem_unitaryGroup_iff.mpr (majVec_u y)); nlinarith

private lemma high_prob_bad_bound {m : ℕ} {ε δ : ℝ} (hε0 : 0 ≤ ε) (hδ0 : 0 < δ)
    (g : Sph (2 * m) → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hg_int : Integrable g (σM (2 * m)))
    (hg_le : (∫ x, g x ∂σM (2 * m)) ≤ 13980 * (2 * (m : ℝ)) * ε) (i : Fin (2 * m)) :
    (haarO (2 * m)).real
        {Q : OrthG (2 * m) | 27960 * (2 * (m : ℝ)) ^ 2 * ε / δ < g (orthBasisVec Q i)} ≤
      δ / (2 * (2 * (m : ℝ))) := by
  let μ := haarO (2 * m); let M : ℝ := 27960 * (2 * (m : ℝ)) ^ 2 * ε / δ
  have hmap := int_map_eq' (measurable_orthBasisVec i) (haarProb_map_orthBasisVec i) hg_int
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast Fin.pos i
  by_cases hε_pos : 0 < ε
  · have hM_pos : 0 < M := by dsimp only [M]; positivity
    exact le_of_mul_le_mul_left (calc
      M * μ.real {Q | M < g (orthBasisVec Q i)} ≤ M * μ.real {Q | M ≤ g (orthBasisVec Q i)} :=
        mul_le_mul_of_nonneg_left (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le))
          hM_pos.le
      _ ≤ ∫ Q, g (orthBasisVec Q i) ∂μ := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all _ fun Q ↦ hg0 _) hmap.1 M
      _ ≤ 13980 * (2 * (m : ℝ)) * ε := hmap.2 ▸ hg_le
      _ = M * (δ / (2 * (2 * (m : ℝ)))) := by
          dsimp only [M]; field_simp [hδ0.ne', h2m_pos.ne']; ring) hM_pos
  · have hε0' : ε = 0 := le_antisymm (not_lt.mp hε_pos) hε0
    have hae : (fun Q ↦ g (orthBasisVec Q i)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ hg0 _) hmap.1).mp <|
        le_antisymm (by rw [hmap.2]; simpa [hε0'] using hg_le) (integral_nonneg fun _ ↦ hg0 _)
    have hnull : μ {Q : OrthG (2 * m) | M < g (orthBasisVec Q i)} = 0 :=
      measure_mono_null (fun Q (h : M < g (orthBasisVec Q i)) ↦
        ((by simp [M, hε0'] : M = 0) ▸ h).ne') (ae_iff.mp hae)
    rw [Measure.real_def, hnull, ENNReal.toReal_zero]; positivity

private lemma high_prob_union_bound {m : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    {bad : Fin (2 * m) → Set (OrthG (2 * m))}
    (hb : ∀ i, (haarO (2 * m)).real (bad i) ≤ δ / (2 * (2 * (m : ℝ)))) :
    (haarO (2 * m)).real (⋃ i, bad i) ≤ δ / 2 := by
  rw [show (⋃ i, bad i) = ⋃ i ∈ Finset.univ, bad i by simp]
  refine ((measureReal_biUnion_finset_le Finset.univ bad).trans
    (Finset.sum_le_sum fun i _ ↦ hb i)).trans_eq ?_
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; field_simp

/-- **Corollary 5.10**: for $m \ge 1$, $0 \le \varepsilon < 1$,
$0 < \delta < 1$, and any $\varepsilon$-optimal quantum strategy $S$ for $G_{2m}$, with Haar
probability $\ge 1 - \delta$ over $Q = (q_1, \dots, q_{2m}) \sim \mathrm{Haar}(\mathrm{O}(2m))$
there exist local isometries $\Psi_A^Q, \Psi_B^Q$ and a unit state $|\mathrm{aux}\rangle$
certifying $|\psi\rangle$ within $27960 (2m)^2 \varepsilon$ and simultaneously certifying all $4m$
basis observables $A(q_i)$ and $B(q_i)$ within $27960 (2m)^2 \varepsilon / \delta$. -/
theorem majorana_self_testing_high_prob {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1) {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ < 1)
    {dA : Type uA} {dB : Type uB} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (S : QuantumStrategy (Sphere (2 * m)) (Sphere (2 * m)) dA dB)
    (hopt : (grothendieckGame (2 * m) (by omega)).IsEpsOptimalQuantum ε S) :
    ∃ (dA_aux : Type uA) (dB_aux : Type uB) (_ : Fintype dA_aux) (_ : DecidableEq dA_aux)
      (_ : Fintype dB_aux) (_ : DecidableEq dB_aux)
      (aux : EuclideanSpace ℂ (dA_aux × dB_aux))
      (E : Set (orthogonalGroup (Fin (2 * m)) ℝ)),
      MeasurableSet E ∧
      1 - δ ≤ (TauCeti.haarProb (orthogonalGroup (Fin (2 * m)) ℝ)).real E ∧
      ‖aux‖ = 1 ∧
      ∀ Q ∈ E,
        ∃ (ΨA : Matrix ((Fin m → Bool) × dA_aux) dA ℂ)
          (ΨB : Matrix ((Fin m → Bool) × dB_aux) dB ℂ),
          IsComplexIsometry ΨA ∧ IsComplexIsometry ΨB ∧
          ‖regroupBipartiteVec (Matrix.toEuclideanLin (ΨA ⊗ₖ ΨB) S.ψ) -
              tensorVec (maxEntangledState m) aux‖ ^ 2 ≤
            27960 * (2 * (m : ℝ)) ^ 2 * ε ∧
          ∀ i : Fin (2 * m),
            stateSeminormSq (reducedStateA S.ψ)
              (ΨA * S.A (orthBasisVec Q i) - (majoranaMat m i ⊗ₖ 1) * ΨA) ≤
                27960 * (2 * (m : ℝ)) ^ 2 * ε / δ ∧
            stateSeminormSq (reducedStateB S.ψ)
              (ΨB * S.B (orthBasisVec Q i) -
                ((majoranaMat m i).map star ⊗ₖ 1) * ΨB) ≤
                27960 * (2 * (m : ℝ)) ^ 2 * ε / δ := by
  obtain ⟨dA_aux, dB_aux, h1, h2, h3, h4, ΦA, ΦB, aux, hΦA, hΦB, haux, hstate, herrA, herrB⟩ :=
    majorana_self_testing hm hε0 hε1 S hopt
  let M : ℝ := 27960 * (2 * (m : ℝ)) ^ 2 * ε / δ
  let fA (x : Sph (2 * m)) := stateSeminormSq (reducedStateA S.ψ)
    (ΦA * S.A x - (majoranaVec m (x : EucR (2 * m)) ⊗ₖ 1) * ΦA)
  let fB (y : Sph (2 * m)) := stateSeminormSq (reducedStateB S.ψ)
    (ΦB * S.B y - ((majoranaVec m (y : EucR (2 * m))).map star ⊗ₖ 1) * ΦB)
  let badA (i : Fin (2 * m)) : Set (OrthG (2 * m)) := {Q | M < fA (orthBasisVec Q i)}
  let badB (i : Fin (2 * m)) : Set (OrthG (2 * m)) := {Q | M < fB (orthBasisVec Q i)}
  let B : Set (OrthG (2 * m)) := (⋃ i, badA i) ∪ (⋃ i, badB i)
  have hfA_int := int_sph_obs_err hm (isDensityMatrix_reducedStateA S.norm_ψ) ΦA hΦA
    S.measurable_A (sAu S) (meas_majVec_sph m) majVec_u
  have hfB_int := int_sph_obs_err hm (isDensityMatrix_reducedStateB S.norm_ψ) ΦB hΦB
    S.measurable_B (sBu S) (meas_mat_map_star (meas_majVec_sph m))
    (fun y ↦ map_star_mem_unitaryGroup_iff.mpr (majVec_u y))
  have hB_meas : MeasurableSet B := MeasurableSet.union
    (MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const <| meas_ss' _ <| meas_mat_sub'
      (meas_mat_mul' measurable_const (S.measurable_A.comp (measurable_orthBasisVec i)))
      (meas_mat_mul' (meas_kron' ((meas_majVec_sph m).comp (measurable_orthBasisVec i))
        measurable_const) measurable_const))
    (MeasurableSet.iUnion fun i ↦ measurableSet_lt measurable_const <| meas_ss' _ <| meas_mat_sub'
      (meas_mat_mul' measurable_const (S.measurable_B.comp (measurable_orthBasisVec i)))
      (meas_mat_mul' (meas_kron' ((meas_mat_map_star (meas_majVec_sph m)).comp
        (measurable_orthBasisVec i)) measurable_const) measurable_const))
  have hB_prob : (haarO (2 * m)).real B ≤ δ :=
    (measureReal_union_le (⋃ i, badA i) (⋃ i, badB i)).trans
      ((add_le_add (high_prob_union_bound hm (high_prob_bad_bound hε0 hδ0 fA
          (fun _ ↦ stateSeminormSq_nonneg (posSemidef_reducedStateA S.ψ) _) hfA_int herrA))
        (high_prob_union_bound hm (high_prob_bad_bound hε0 hδ0 fB
          (fun _ ↦ stateSeminormSq_nonneg (posSemidef_reducedStateB S.ψ) _)
          hfB_int herrB))).trans_eq (add_halves δ))
  refine ⟨dA_aux, dB_aux, h1, h2, h3, h4, aux, Bᶜ, hB_meas.compl,
    by rw [measureReal_compl hB_meas, probReal_univ]; linarith, haux, fun Q hQ ↦ ?_⟩
  let UQH := (majoranaBasisUnitary m Q)ᴴ
  have hUQH : UQH ∈ unitaryGroup (Fin m → Bool) ℂ :=
    Unitary.star_mem (majoranaBasisUnitary_mem_unitaryGroup m Q)
  refine ⟨(UQH ⊗ₖ 1) * ΦA, (UQH.map star ⊗ₖ 1) * ΦB,
    isComplexIsometry_mul (iso_kl hUQH) hΦA,
    isComplexIsometry_mul (iso_kl (map_star_mem_unitaryGroup_iff.mpr hUQH)) hΦB,
    by rw [rot_state_dist S.ψ ΦA ΦB hUQH aux]; exact hstate, fun i ↦ ⟨?_, ?_⟩⟩
  · rw [rot_obs_eq _ _ hUQH (maj_conjT_r Q i) ΦA]
    exact not_lt.mp fun h ↦ hQ (Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, h⟩))
  · rw [rot_obs_eq _ _ (map_star_mem_unitaryGroup_iff.mpr hUQH)
      (mul_map_star_eq (maj_conjT_r Q i)) ΦB]
    exact not_lt.mp fun h ↦ hQ (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, h⟩))

end MainTheorems

end Papers.arxiv_2610_06755
