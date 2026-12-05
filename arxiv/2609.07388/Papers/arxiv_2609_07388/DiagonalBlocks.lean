module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morten Jakobsen, Jakob Seierstad Stokke,
   Kundan Kumar, Florin Adrian Radu, "Frequency Domain Biot--Allard Equations for Isotropic and
   Anisotropic Poroelastic Media: Two-field formulations and iterative splitting",
   arXiv:2609.07388, https://arxiv.org/abs/2609.07388. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Papers.arxiv_2609_07388.Defs
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! # Coercivity Properties of the Diagonal Block Operators

Bounded `L^∞` multiplication operators (`scalarMulL`, `matrixVecMulL`, `stiffnessContractL`),
Hermitian mobility decomposition (`mobilityImagHermitian`), and coercivity bounds for
`A_{\mathrm{el}}`, `\mathcal{A}_{11}`, and `\mathcal{A}_{22}` in `arXiv:2609.07388`, proved under
standard Lean axioms.

## Source correspondence
- Appendix C, Lemma 4 (`eq:elastic_coercivity_bound`, lines 1757–1800):
  `re_elasticHelmholtzSesq_ge`, `re_sesqInner_strongElasticHelmholtz_ge`,
  `re_elasticHelmholtzSesq_pos`, `re_sesqInner_strongElasticHelmholtz_pos`.
- Appendix C, Corollary 1 (`Poroelastic_A11`, `Poroelastic_A11_Bmin`, lines 1805–1851):
  `re_sesqInner_mobilityA11_eq`, `re_poroelasticA11Sesq_ge`,
  `re_sesqInner_strongPoroelasticA11_ge`, `exists_counterexample_unflipped_poroelasticA11`.
- Appendix C, Lemma 5 (lines 1872–1921): `re_poroelasticA22Sesq_ge_l2_add_grad`,
  `re_poroelasticA22Sesq_ge`, `re_sesqInner_strongPoroelasticA22_ge`,
  `re_poroelasticA22Sesq_ge_min_norm_sq`.

## Formalization Notes
In Appendix C, Corollary 1 (`SplittingarXivV2.tex` lines 1814, 1837–1838), symmetric `B(\omega)`
gives `\mathrm{Re}\langle i \omega^3 \rho_f^2 B v, v \rangle =
-\omega^3 \rho_f^2 \langle \mathrm{Im}\,B v, v \rangle` (`re_sesqInner_mobilityA11_eq`), requiring
`-B_{\mathrm{H}}(\omega) \succeq b_{\min}(\omega) I` (`re_poroelasticA11Sesq_ge`); under
`+\mathrm{Im}\,B(\omega) \succeq b_{\min}(\omega) I`, the bound fails on `B(0, 1) ⊆ ℝ¹`
(`exists_counterexample_unflipped_poroelasticA11`). -/

public section
noncomputable section
namespace Papers.arxiv_2609_07388
open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Topology

/-! ### 1. Bounded Coefficient Multiplication Operators & Mobility Tensor Decomposition -/
section MultiplicationOperators
private theorem integrable_sum {α G ι : Type*} [NormedAddCommGroup G] [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → G} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private theorem lp_coeFn_finset_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Lp ℂ 2 μ) : ∀ᵐ x ∂μ, (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 μ] with x hx
    rw [Finset.sum_empty, Finset.sum_empty, hx, Pi.zero_apply]
  | @insert a s ha ih =>
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hadd hs
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hs]
private def piLpOfComponentsL {d : ℕ} {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℂ Y] (T : Fin d → X →L[ℂ] Y) :
    X →L[ℂ] PiLp 2 (fun _ : Fin d ↦ Y) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ Y)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi T)
private def piLpProjCLM {d : ℕ} {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (i : Fin d) : PiLp 2 (fun _ : Fin d ↦ X) →L[ℂ] X :=
  (ContinuousLinearMap.proj i).comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d ↦ X)).toContinuousLinearMap
variable {d : ℕ} {Ω : Opens (Euclid d)}
private theorem mul_le_mul_re_of_ae_le {μ : Measure (Euclid d)} {g : Euclid d → ℝ}
    {f : Euclid d → ℂ} (hg : Integrable g μ) (hf : Integrable f μ) (σ c : ℝ)
    (hle : ∀ᵐ x ∂μ, c * g x ≤ σ * (f x).re) : c * (∫ x, g x ∂μ) ≤ σ * (∫ x, f x ∂μ).re := by
  rw [← integral_const_mul, show (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ from
    (Complex.reCLM.integral_comp_comm hf).symm, ← integral_const_mul]
  exact integral_mono_ae (hg.const_mul c) ((Complex.reCLM.integrable_comp hf).const_mul σ) hle
section ScalarMul
variable {s : Euclid d → ℂ} (hs : MemLp s ∞ (volume.restrict (Ω : Set (Euclid d))))
include hs in
private theorem memLp_scalar_mul (p : ComplexL2 Ω) :
    MemLp (fun x ↦ s x * p x) 2 (volume.restrict (Ω : Set (Euclid d))) := by
  let sLp := hs.toLp s; refine MemLp.mono' (((Lp.memLp p).norm).const_mul ‖sLp‖)
    (hs.aestronglyMeasurable.mul (Lp.memLp p).aestronglyMeasurable) ?_
  filter_upwards [hs.coeFn_toLp, Lp.ae_norm_le_norm_top sLp] with x hx hle
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hx ▸ hle) (norm_nonneg (p x))
/-- Continuous `ℂ`-linear multiplication `p ↦ s · p` on `L²(Ω; ℂ)` for `s ∈ L^∞(Ω; ℂ)`. -/
def scalarMulL : ComplexL2 Ω →L[ℂ] ComplexL2 Ω := LinearMap.mkContinuous
  { toFun p := (memLp_scalar_mul hs p).toLp (fun x ↦ s x * p x)
    map_add' p q := Lp.ext <| by
      filter_upwards [(memLp_scalar_mul hs (p + q)).coeFn_toLp, Lp.coeFn_add p q,
        Lp.coeFn_add ((memLp_scalar_mul hs p).toLp _) ((memLp_scalar_mul hs q).toLp _),
        (memLp_scalar_mul hs p).coeFn_toLp, (memLp_scalar_mul hs q).coeFn_toLp]
        with x a b c p' q'; rw [a, c, Pi.add_apply, p', q', b, Pi.add_apply, mul_add]
    map_smul' c p := Lp.ext <| by
      filter_upwards [(memLp_scalar_mul hs (c • p)).coeFn_toLp, Lp.coeFn_smul c p,
        Lp.coeFn_smul c ((memLp_scalar_mul hs p).toLp _), (memLp_scalar_mul hs p).coeFn_toLp]
        with x a b d0 p'
      rw [a, RingHom.id_apply, d0, Pi.smul_apply, smul_eq_mul, p', b, Pi.smul_apply,
        smul_eq_mul, mul_left_comm] } ‖hs.toLp s‖ fun p ↦ by
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; let sLp := hs.toLp s
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg sLp) (norm_nonneg p))
  rw [(memLp_scalar_mul hs p).norm_toLp_sq, mul_pow, ← Lp.integral_norm_sq_eq_norm_sq p,
    ← integral_const_mul]; refine integral_mono_ae ((memLp_scalar_mul hs p).norm.integrable_sq)
    (((Lp.memLp p).norm.integrable_sq).const_mul (‖sLp‖ ^ 2)) ?_
  filter_upwards [hs.coeFn_toLp, Lp.ae_norm_le_norm_top sLp] with x hx hle; rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hx ▸ hle) 2) (sq_nonneg _)
/-- Almost-everywhere pointwise formula for `scalarMulL`. -/
theorem scalarMulL_apply_ae (p : ComplexL2 Ω) : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
    scalarMulL hs p x = s x * p x := (memLp_scalar_mul hs p).coeFn_toLp
/-- Operator-norm bound `‖scalarMulL hs‖ ≤ ‖hs.toLp s‖`. -/
theorem norm_scalarMulL_le : ‖scalarMulL hs‖ ≤ ‖hs.toLp s‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg (hs.toLp s)) _
/-- Pointwise `L²` norm bound `‖scalarMulL hs p‖ ≤ ‖hs.toLp s‖ * ‖p‖`. -/
theorem norm_scalarMulL_apply_le (p : ComplexL2 Ω) : ‖scalarMulL hs p‖ ≤ ‖hs.toLp s‖ * ‖p‖ :=
  ((scalarMulL hs).le_opNorm p).trans
    (mul_le_mul_of_nonneg_right (norm_scalarMulL_le hs) (norm_nonneg p))
include hs in
private theorem integrable_scalarMul_conj (p r : ComplexL2 Ω) :
    Integrable (fun x ↦ s x * p x * star (r x)) (volume.restrict (Ω : Set (Euclid d))) :=
  (L2.integrable_inner r (scalarMulL hs p)).congr <| by
    filter_upwards [scalarMulL_apply_ae hs p] with x hx; simp [RCLike.inner_apply, hx, mul_assoc]
/-- Integral formula for `sesqInner (scalarMulL hs p) r` on `L²(Ω; ℂ)`. -/
theorem sesqInner_scalarMulL (p r : ComplexL2 Ω) :
    sesqInner (scalarMulL hs p) r = ∫ x in (Ω : Set (Euclid d)), s x * p x * star (r x) := by
  rw [sesqInner_lp2_eq_integral]; exact integral_congr_ae
    ((scalarMulL_apply_ae hs p).mono fun _ hx ↦ by dsimp; rw [hx])
end ScalarMul
section MatrixVecMul
variable {B : Euclid d → Matrix (Fin d) (Fin d) ℂ}
  (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
/-- Continuous `ℂ`-linear matrix-vector product `(B v)_i = ∑_j B_{ij} v_j` on `L²(Ω; ℂ^d)`. -/
def matrixVecMulL : ComplexL2Vec d Ω →L[ℂ] ComplexL2Vec d Ω :=
  piLpOfComponentsL fun i ↦ ∑ j : Fin d, (scalarMulL (hB i j)).comp (piLpProjCLM j)
@[simp] theorem matrixVecMulL_apply (v : ComplexL2Vec d Ω) (i : Fin d) :
    matrixVecMulL hB v i = ∑ j : Fin d, scalarMulL (hB i j) (v j) := by
  simp [matrixVecMulL, piLpOfComponentsL, piLpProjCLM]
/-- Almost-everywhere componentwise formula for `matrixVecMulL`. -/
theorem matrixVecMulL_apply_ae (v : ComplexL2Vec d Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      ∀ i : Fin d, matrixVecMulL hB v i x = ∑ j : Fin d, B x i j * v j x := by
  rw [eventually_all]; intro i; rw [matrixVecMulL_apply]
  filter_upwards [lp_coeFn_finset_sum Finset.univ (fun j : Fin d ↦ scalarMulL (hB i j) (v j)),
    eventually_all.mpr fun j ↦ scalarMulL_apply_ae (hB i j) (v j)] with x hsum hj
  rw [hsum]; exact Finset.sum_congr rfl fun j _ ↦ hj j
/-- Integral formula for `sesqInner (matrixVecMulL hB v) w` on `L²(Ω; ℂ^d)`. -/
theorem sesqInner_matrixVecMulL (v w : ComplexL2Vec d Ω) : sesqInner (matrixVecMulL hB v) w =
    ∫ x in (Ω : Set (Euclid d)), ∑ i : Fin d, ∑ j : Fin d, B x i j * v j x * star (w i x) := by
  rw [sesqInner_piLp]; simp_rw [matrixVecMulL_apply, sesqInner_sum_left, sesqInner_scalarMulL]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ integrable_sum Finset.univ
    fun j _ ↦ integrable_scalarMul_conj (hB i j) (v j) (w i))]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ
    fun j _ ↦ integrable_scalarMul_conj (hB i j) (v j) (w i)).symm
end MatrixVecMul
section StiffnessContract
variable {C : Euclid d → Fin d → Fin d → Fin d → Fin d → ℂ}
  (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
/-- Continuous `ℂ`-linear contraction `(C : G)_{ij} = ∑_{k,l} C_{ijkl} G_{kl}` on `L²`. -/
def stiffnessContractL : ComplexL2Mat d Ω →L[ℂ] ComplexL2Mat d Ω :=
  piLpOfComponentsL fun i ↦ piLpOfComponentsL fun j ↦ ∑ k : Fin d, ∑ l : Fin d,
    (scalarMulL (hC i j k l)).comp ((piLpProjCLM l).comp (piLpProjCLM k))
@[simp] theorem stiffnessContractL_apply (G : ComplexL2Mat d Ω) (i j : Fin d) :
    stiffnessContractL hC G i j = ∑ k : Fin d, ∑ l : Fin d, scalarMulL (hC i j k l) (G k l) := by
  simp [stiffnessContractL, piLpOfComponentsL, piLpProjCLM]
/-- Almost-everywhere entrywise formula for `stiffnessContractL`. -/
theorem stiffnessContractL_apply_ae (G : ComplexL2Mat d Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), ∀ i j : Fin d,
      stiffnessContractL hC G i j x = ∑ k : Fin d, ∑ l : Fin d, C x i j k l * G k l x := by
  rw [eventually_all]; intro i; rw [eventually_all]; intro j; rw [stiffnessContractL_apply]
  filter_upwards [lp_coeFn_finset_sum Finset.univ (fun k : Fin d ↦ ∑ l : Fin d,
      scalarMulL (hC i j k l) (G k l)), eventually_all.mpr fun k ↦ lp_coeFn_finset_sum Finset.univ
      (fun l : Fin d ↦ scalarMulL (hC i j k l) (G k l)), eventually_all.mpr fun k ↦
      eventually_all.mpr fun l ↦ scalarMulL_apply_ae (hC i j k l) (G k l)] with x ho hi hp
  rw [ho]
  exact Finset.sum_congr rfl fun k _ ↦ (hi k).trans (Finset.sum_congr rfl fun l _ ↦ hp k l)
include hC in
private theorem integrable_stiffness_conj (G H : ComplexL2Mat d Ω) (i j : Fin d) :
    Integrable (fun x ↦ (∑ k, ∑ l, C x i j k l * G k l x) * star (H i j x))
      (volume.restrict (Ω : Set (Euclid d))) := by
  simp_rw [Finset.sum_mul]; exact integrable_sum Finset.univ fun k _ ↦
    integrable_sum Finset.univ fun l _ ↦ integrable_scalarMul_conj (hC i j k l) (G k l) (H i j)
/-- Integral formula for `sesqInner (stiffnessContractL hC G) H` on `L²(Ω; ℂ^{d×d})`. -/
theorem sesqInner_stiffnessContractL (G H : ComplexL2Mat d Ω) :
    sesqInner (stiffnessContractL hC G) H = ∫ x in (Ω : Set (Euclid d)), ∑ i : Fin d, ∑ j : Fin d,
      (∑ k : Fin d, ∑ l : Fin d, C x i j k l * G k l x) * star (H i j x) := by
  have hij (i j : Fin d) : sesqInner (stiffnessContractL hC G i j) (H i j) = ∫ x in
      (Ω : Set (Euclid d)), (∑ k, ∑ l, C x i j k l * G k l x) * star (H i j x) := by
    rw [stiffnessContractL_apply, sesqInner_sum_left]
    simp_rw [sesqInner_sum_left, sesqInner_scalarMulL, Finset.sum_mul]
    rw [integral_finsetSum Finset.univ (fun k _ ↦ integrable_sum Finset.univ fun l _ ↦
      integrable_scalarMul_conj (hC i j k l) (G k l) (H i j))]
    exact Finset.sum_congr rfl fun k _ ↦ (integral_finsetSum Finset.univ fun l _ ↦
      integrable_scalarMul_conj (hC i j k l) (G k l) (H i j)).symm
  rw [sesqInner_piLp]; simp_rw [sesqInner_piLp, hij, integral_finsetSum Finset.univ fun i _ ↦
    integrable_sum Finset.univ fun j _ ↦ integrable_stiffness_conj hC G H i j]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦
    integrable_stiffness_conj hC G H i j).symm
end StiffnessContract
/-- Dissipative (imaginary Hermitian) part `B_{\mathrm{H}}(x) = (2i)⁻¹ (B(x) - B(x)^†)` of `B`. -/
def mobilityImagHermitian (B : Euclid d → Matrix (Fin d) (Fin d) ℂ) (x : Euclid d) :
    Matrix (Fin d) (Fin d) ℂ := (2 * Complex.I)⁻¹ • (B x - (B x).conjTranspose)
theorem mobilityImagHermitian_def (B : Euclid d → Matrix (Fin d) (Fin d) ℂ) :
    mobilityImagHermitian B = fun x ↦ (2 * Complex.I)⁻¹ • (B x - (B x).conjTranspose) := by rfl
@[simp] theorem mobilityImagHermitian_apply (B : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (x : Euclid d) (i j : Fin d) : mobilityImagHermitian B x i j =
      (2 * Complex.I)⁻¹ * (B x i j - star (B x j i)) := by simp [mobilityImagHermitian]
/-- The matrix `mobilityImagHermitian B x` is Hermitian at every point `x`. -/
theorem isHermitian_mobilityImagHermitian (B : Euclid d → Matrix (Fin d) (Fin d) ℂ)
    (x : Euclid d) : (mobilityImagHermitian B x).IsHermitian := by
  ext i j; rw [Matrix.conjTranspose_apply, mobilityImagHermitian_apply,
    mobilityImagHermitian_apply, star_mul', star_inv₀,
    show star (2 * Complex.I) = -(2 * Complex.I) by simp [Complex.conj_I],
    inv_neg, star_sub, star_star]; ring
section MobilityProps
variable {B : Euclid d → Matrix (Fin d) (Fin d) ℂ}
/-- Entrywise `mobilityImagHermitian B x i j = \mathrm{Im}(B x i j)` for symmetric `B`. -/
theorem mobilityImagHermitian_eq_entrywiseIm_of_isSymm {x : Euclid d} (hSymm : (B x).IsSymm)
    (i j : Fin d) : mobilityImagHermitian B x i j = ((B x i j).im : ℂ) := by
  rw [mobilityImagHermitian_apply, show B x j i = B x i j from congrFun (congrFun hSymm i) j,
    show B x i j - star (B x i j) = (2 * Complex.I) * ((B x i j).im : ℂ) by
      apply Complex.ext <;> simp; ring,
    inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
/-- Entrywise `L^∞` regularity of `mobilityImagHermitian B` from that of `B`. -/
theorem memLp_mobilityImagHermitian
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) : ∀ i j,
    MemLp (fun x ↦ mobilityImagHermitian B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))) :=
  fun i j ↦ by
    convert ((hB i j).sub (Complex.conjCLE.toContinuousLinearMap.comp_memLp' (hB j i))).const_mul
      (2 * Complex.I)⁻¹ using 1; ext x; simp [mobilityImagHermitian_apply]
private theorem sesqInner_matrixVecMulL_mobilityImagHermitian
    (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
    (u : ComplexL2Vec d Ω) : sesqInner (matrixVecMulL (memLp_mobilityImagHermitian hB) u) u =
      ((sesqInner (matrixVecMulL hB u) u).im : ℂ) := by
  let f₁ : Euclid d → ℂ := fun x ↦ ∑ i, ∑ j, B x i j * u j x * star (u i x)
  have hf₁ : Integrable f₁ (volume.restrict (Ω : Set (Euclid d))) := integrable_sum Finset.univ
    fun i _ ↦ integrable_sum Finset.univ fun j _ ↦ integrable_scalarMul_conj (hB i j) (u j) (u i)
  have hpoint (x : Euclid d) : (∑ i, ∑ j, mobilityImagHermitian B x i j * u j x * star (u i x)) =
      ((f₁ x).im : ℂ) := by
    have hswap : (∑ i, ∑ j, star (B x j i) * u j x * star (u i x)) = star (f₁ x) := by
      rw [Complex.star_def]; simp only [f₁, map_sum, map_mul, ← Complex.star_def, star_star]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _
    have hsub : (∑ i, ∑ j, mobilityImagHermitian B x i j * u j x * star (u i x)) =
        (2 * Complex.I)⁻¹ * (f₁ x - star (f₁ x)) := by
      rw [← hswap, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mobilityImagHermitian_apply]; ring
    rw [hsub, show f₁ x - star (f₁ x) = (2 * Complex.I) * ((f₁ x).im : ℂ) by
      apply Complex.ext <;> simp; ring,
      inv_mul_cancel_left₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  rw [sesqInner_matrixVecMulL]; simp_rw [hpoint]; rw [sesqInner_matrixVecMulL]
  exact (Complex.ofRealCLM.comp Complex.imCLM).integral_comp_comm hf₁
end MobilityProps
private theorem re_sesqInner_matrixVecMulL_sign_ge {M : Euclid d → Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ i j, MemLp (fun x ↦ M x i j) ∞ (volume.restrict (Ω : Set (Euclid d)))) (σ γ : ℝ)
    (hpos : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), ∀ q : Fin d → ℂ, γ * (∑ i, ‖q i‖ ^ 2) ≤
      σ * (∑ i, ∑ j, M x i j * q j * star (q i)).re)
    (u : ComplexL2Vec d Ω) : γ * ‖u‖ ^ 2 ≤ σ * (sesqInner (matrixVecMulL hM u) u).re := by
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [← Lp.integral_norm_sq_eq_norm_sq]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ (Lp.memLp (u i)).norm.integrable_sq),
    sesqInner_matrixVecMulL]; exact mul_le_mul_re_of_ae_le
    (integrable_sum Finset.univ fun i _ ↦ (Lp.memLp (u i)).norm.integrable_sq)
    (integrable_sum Finset.univ fun i _ ↦ integrable_sum Finset.univ fun j _ ↦
      integrable_scalarMul_conj (hM i j) (u j) (u i))
    σ γ (hpos.mono fun x hx ↦ hx fun i ↦ u i x)
end MultiplicationOperators

/-! ### 2. Coercivity of the Elastic Helmholtz Operator `A_{\mathrm{el}}` -/
section ElasticHelmholtz
variable {d : ℕ} {Ω : Opens (Euclid d)} {C : Euclid d → Fin d → Fin d → Fin d → Fin d → ℂ}
/-- Pointwise a.e. uniform ellipticity `\mathrm{Re}((C(x) : X) : X) ≥ c_{\min} ‖X‖_F^2` on `Ω`. -/
def IsUniformlyEllipticStiffness (Ω : Opens (Euclid d))
    (C : Euclid d → Fin d → Fin d → Fin d → Fin d → ℂ) (c_min : ℝ) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), ∀ X : Matrix (Fin d) (Fin d) ℂ,
    c_min * (∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ ^ 2) ≤ (∑ i : Fin d, ∑ j : Fin d,
      (∑ k : Fin d, ∑ l : Fin d, C x i j k l * X k l) * star (X i j)).re
theorem isUniformlyEllipticStiffness_def (Ω : Opens (Euclid d))
    (C : Euclid d → Fin d → Fin d → Fin d → Fin d → ℂ) (c_min : ℝ) :
    IsUniformlyEllipticStiffness Ω C c_min = (∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      ∀ X : Matrix (Fin d) (Fin d) ℂ, c_min * (∑ i, ∑ j, ‖X i j‖ ^ 2) ≤
        (∑ i, ∑ j, (∑ k, ∑ l, C x i j k l * X k l) * star (X i j)).re) := by rfl
@[simp] theorem isUniformlyEllipticStiffness_iff {c_min : ℝ} :
    IsUniformlyEllipticStiffness Ω C c_min ↔ ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)),
      ∀ X : Matrix (Fin d) (Fin d) ℂ, c_min * (∑ i, ∑ j, ‖X i j‖ ^ 2) ≤
        (∑ i, ∑ j, (∑ k, ∑ l, C x i j k l * X k l) * star (X i j)).re := by rfl
/-- Global `L²` ellipticity `c_{\min} ‖G‖² ≤ \mathrm{Re}\,\langle C : G, G\rangle`. -/
theorem re_sesqInner_stiffnessContractL_ge
    (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
    {c_min : ℝ} (hell : IsUniformlyEllipticStiffness Ω C c_min) (G : ComplexL2Mat d Ω) :
    c_min * ‖G‖ ^ 2 ≤ (sesqInner (stiffnessContractL hC G) G).re := by
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [PiLp.norm_sq_eq_of_L2, ← Lp.integral_norm_sq_eq_norm_sq,
    ← integral_finsetSum Finset.univ (fun j _ ↦ (Lp.memLp (G _ j)).norm.integrable_sq)]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ integrable_sum Finset.univ fun j _ ↦
    (Lp.memLp (G i j)).norm.integrable_sq), sesqInner_stiffnessContractL]
  linarith [mul_le_mul_re_of_ae_le
    (integrable_sum Finset.univ fun i _ ↦ integrable_sum Finset.univ fun j _ ↦
      (Lp.memLp (G i j)).norm.integrable_sq)
    (integrable_sum Finset.univ fun i _ ↦ integrable_sum Finset.univ fun j _ ↦
      integrable_stiffness_conj hC G G i j) 1 c_min
    ((isUniformlyEllipticStiffness_iff.mp hell).mono fun x hx ↦ by
      rw [one_mul]; exact hx (Matrix.of fun i j ↦ G i j x))]
section ElasticOps
variable (ρ ω : ℝ)
  (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
/-- Weak sesquilinear form of `A_{\mathrm{el}}` on `H¹₀(Ω; ℂ^d)`. -/
def elasticHelmholtzSesq (v w : ComplexH10Vec d Ω) : ℂ := -((ρ * ω ^ 2 : ℝ) : ℂ) *
  sesqInner (complexH10VecToL2L v) (complexH10VecToL2L w) +
  sesqInner (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
    (complexVecGradL (complexH10VecInclL w))
theorem elasticHelmholtzSesq_def : elasticHelmholtzSesq ρ ω hC = fun v w ↦
    -((ρ * ω ^ 2 : ℝ) : ℂ) * sesqInner (complexH10VecToL2L v) (complexH10VecToL2L w) +
      sesqInner (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
        (complexVecGradL (complexH10VecInclL w)) := by rfl
@[simp] theorem elasticHelmholtzSesq_apply (v w : ComplexH10Vec d Ω) :
    elasticHelmholtzSesq ρ ω hC v w = -((ρ * ω ^ 2 : ℝ) : ℂ) *
      sesqInner (complexH10VecToL2L v) (complexH10VecToL2L w) +
      sesqInner (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
        (complexVecGradL (complexH10VecInclL w)) := by rfl
/-- Weak `L²` row-divergence `\langle \mathrm{divF}, w\rangle = -\langle F, \nabla w\rangle`. -/
def HasWeakFluxDivL2 (F : ComplexL2Mat d Ω) (divF : ComplexL2Vec d Ω) : Prop := ∀ w,
  sesqInner divF (complexH10VecToL2L w) = -sesqInner F (complexVecGradL (complexH10VecInclL w))
theorem hasWeakFluxDivL2_def (F : ComplexL2Mat d Ω) (divF : ComplexL2Vec d Ω) :
    HasWeakFluxDivL2 F divF = (∀ w : ComplexH10Vec d Ω, sesqInner divF (complexH10VecToL2L w) =
      -sesqInner F (complexVecGradL (complexH10VecInclL w))) := by rfl
@[simp] theorem hasWeakFluxDivL2_iff {F : ComplexL2Mat d Ω} {divF : ComplexL2Vec d Ω} :
    HasWeakFluxDivL2 F divF ↔ ∀ w : ComplexH10Vec d Ω, sesqInner divF (complexH10VecToL2L w) =
      -sesqInner F (complexVecGradL (complexH10VecInclL w)) := by rfl
/-- Every `H¹` flux with `(\mathrm{divF})_i = ∑_j ∂_j \Phi_{ij}` satisfies `HasWeakFluxDivL2`. -/
theorem hasWeakFluxDivL2_of_h1Flux (Φ : Fin d → Fin d → ComplexH1 Ω) (F : ComplexL2Mat d Ω)
    (divF : ComplexL2Vec d Ω) (hF : ∀ i j, F i j = complexH1ToL2L (Φ i j))
    (hdiv : ∀ i, divF i = ∑ j : Fin d, complexPartialDerivL j (Φ i j)) :
    HasWeakFluxDivL2 F divF := hasWeakFluxDivL2_iff.mpr fun w ↦ by
  simp only [sesqInner_piLp, hdiv, hF, complexH10VecToL2L_apply, complexVecGradL_apply,
    complexH10VecInclL_apply, sesqInner_sum_left, sesqInner_complexPartialDerivL_h10_right,
    Finset.sum_neg_distrib]
/-- Strong `L²` elastic Helmholtz action `A_{\mathrm{el}} v = -\rho \omega^2 v - \mathrm{div}`. -/
def strongElasticHelmholtz (v : ComplexH10Vec d Ω) (divStress : ComplexL2Vec d Ω) :
    ComplexL2Vec d Ω := -((ρ * ω ^ 2 : ℝ) : ℂ) • complexH10VecToL2L v - divStress
theorem strongElasticHelmholtz_def (v : ComplexH10Vec d Ω) (divStress : ComplexL2Vec d Ω) :
    strongElasticHelmholtz ρ ω v divStress =
      -((ρ * ω ^ 2 : ℝ) : ℂ) • complexH10VecToL2L v - divStress := by rfl
@[simp] theorem strongElasticHelmholtz_apply (v : ComplexH10Vec d Ω)
    (divStress : ComplexL2Vec d Ω) (i : Fin d) : strongElasticHelmholtz ρ ω v divStress i =
      -((ρ * ω ^ 2 : ℝ) : ℂ) • complexH10ToL2L (v i) - divStress i := by
  simp [strongElasticHelmholtz]
/-- Integration-by-parts identity linking `strongElasticHelmholtz` and `elasticHelmholtzSesq`. -/
theorem sesqInner_strongElasticHelmholtz_eq (v w : ComplexH10Vec d Ω)
    (divStress : ComplexL2Vec d Ω)
    (hdiv : HasWeakFluxDivL2 (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
      divStress) : sesqInner (strongElasticHelmholtz ρ ω v divStress) (complexH10VecToL2L w) =
      elasticHelmholtzSesq ρ ω hC v w := by
  rw [strongElasticHelmholtz_def, sesqInner_sub_left, sesqInner_smul_left,
    hasWeakFluxDivL2_iff.mp hdiv w, elasticHelmholtzSesq_apply]; ring
section ElasticEstimates
variable {C_Ω c_min : ℝ} (hP : IsPoincareConstant Ω C_Ω) (hc : 0 ≤ c_min)
  (hell : IsUniformlyEllipticStiffness Ω C c_min)
include hP hc hell in
/-- Coercivity `(c_{\min}/C_Ω² - \rho \omega²) ‖v‖_{L²}² ≤ \mathrm{Re}\,a_{\mathrm{el}}(v,v)`. -/
theorem re_elasticHelmholtzSesq_ge (v : ComplexH10Vec d Ω) :
    (c_min / C_Ω ^ 2 - ρ * ω ^ 2) * ‖complexH10VecToL2L v‖ ^ 2 ≤
      (elasticHelmholtzSesq ρ ω hC v v).re := by
  rw [elasticHelmholtzSesq_apply, Complex.add_re, sesqInner_self, ← Complex.ofReal_pow,
    show (-((ρ * ω ^ 2 : ℝ) : ℂ) * ((‖complexH10VecToL2L v‖ ^ 2 : ℝ) : ℂ)).re =
      -(ρ * ω ^ 2) * ‖complexH10VecToL2L v‖ ^ 2 by norm_cast]
  have hdiv : c_min * (C_Ω⁻¹ ^ 2 * ‖complexH10VecToL2L v‖ ^ 2) =
      (c_min / C_Ω ^ 2) * ‖complexH10VecToL2L v‖ ^ 2 := by rw [div_eq_mul_inv, inv_pow]; ring
  linarith [re_sesqInner_stiffnessContractL_ge hC hell (complexVecGradL (complexH10VecInclL v)),
    mul_le_mul_of_nonneg_left (hP.inv_sq_mul_norm_vec_sq_le v) hc]
include hP hc hell in
/-- Strong `L²` coercivity bound for `strongElasticHelmholtz`. -/
theorem re_sesqInner_strongElasticHelmholtz_ge (v : ComplexH10Vec d Ω)
    (divStress : ComplexL2Vec d Ω)
    (hdiv : HasWeakFluxDivL2 (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
      divStress) : (c_min / C_Ω ^ 2 - ρ * ω ^ 2) * ‖complexH10VecToL2L v‖ ^ 2 ≤
      (sesqInner (strongElasticHelmholtz ρ ω v divStress) (complexH10VecToL2L v)).re := by
  rw [sesqInner_strongElasticHelmholtz_eq ρ ω hC v v divStress hdiv]
  exact re_elasticHelmholtzSesq_ge ρ ω hC hP hc hell v
include hP hc hell in
/-- Strict positivity of `\mathrm{Re}\,a_{\mathrm{el}}(v, v)` below cutoff. -/
theorem re_elasticHelmholtzSesq_pos (hfreq : ρ * ω ^ 2 < c_min / C_Ω ^ 2)
    {v : ComplexH10Vec d Ω} (hv : complexH10VecToL2L v ≠ 0) :
    0 < (elasticHelmholtzSesq ρ ω hC v v).re :=
  lt_of_lt_of_le (mul_pos (sub_pos.mpr hfreq) (sq_pos_of_pos (norm_pos_iff.mpr hv)))
    (re_elasticHelmholtzSesq_ge ρ ω hC hP hc hell v)
include hP hc hell in
/-- Strict positivity of `\mathrm{Re}\,\langle A_{\mathrm{el}} v, v\rangle` below cutoff. -/
theorem re_sesqInner_strongElasticHelmholtz_pos (hfreq : ρ * ω ^ 2 < c_min / C_Ω ^ 2)
    {v : ComplexH10Vec d Ω} (divStress : ComplexL2Vec d Ω)
    (hdiv : HasWeakFluxDivL2 (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
      divStress) (hv : complexH10VecToL2L v ≠ 0) :
    0 < (sesqInner (strongElasticHelmholtz ρ ω v divStress) (complexH10VecToL2L v)).re := by
  rw [sesqInner_strongElasticHelmholtz_eq ρ ω hC v v divStress hdiv]
  exact re_elasticHelmholtzSesq_pos ρ ω hC hP hc hell hfreq hv
end ElasticEstimates
end ElasticOps
end ElasticHelmholtz
/-! ### 3. Coercivity of `\mathcal{A}_{11}` & Sign Discrepancy Counterexample -/
section PoroelasticA11
/-- Solid coercivity constant `c_{\min} / C_Ω² - \rho \omega² + \omega^3 \rho_f² b_{\min}`. -/
def poroelasticAlpha11 (c_min C_Ω ρ ω ρ_f b_min : ℝ) : ℝ :=
  c_min / C_Ω ^ 2 - ρ * ω ^ 2 + ω ^ 3 * ρ_f ^ 2 * b_min
theorem poroelasticAlpha11_def : poroelasticAlpha11 = fun c_min C_Ω ρ ω ρ_f b_min ↦
    c_min / C_Ω ^ 2 - ρ * ω ^ 2 + ω ^ 3 * ρ_f ^ 2 * b_min := by rfl
@[simp] theorem poroelasticAlpha11_apply (c_min C_Ω ρ ω ρ_f b_min : ℝ) :
    poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min =
      c_min / C_Ω ^ 2 - ρ * ω ^ 2 + ω ^ 3 * ρ_f ^ 2 * b_min := by rfl
variable {d : ℕ} {Ω : Opens (Euclid d)} {C : Euclid d → Fin d → Fin d → Fin d → Fin d → ℂ}
  {B : Euclid d → Matrix (Fin d) (Fin d) ℂ}
section A11Ops
variable (ρ ω ρ_f : ℝ)
  (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
/-- Weak sesquilinear form of `\mathcal{A}_{11} = A_{\mathrm{el}} + i \omega^3 \rho_f^2 B`. -/
def poroelasticA11Sesq (v w : ComplexH10Vec d Ω) : ℂ := elasticHelmholtzSesq ρ ω hC v w +
  sesqInner ((Complex.I * ((ω ^ 3 * ρ_f ^ 2 : ℝ) : ℂ)) • matrixVecMulL hB (complexH10VecToL2L v))
    (complexH10VecToL2L w)
theorem poroelasticA11Sesq_def : poroelasticA11Sesq ρ ω ρ_f hC hB = fun v w ↦
    elasticHelmholtzSesq ρ ω hC v w + sesqInner ((Complex.I * ((ω ^ 3 * ρ_f ^ 2 : ℝ) : ℂ)) •
      matrixVecMulL hB (complexH10VecToL2L v)) (complexH10VecToL2L w) := by rfl
@[simp] theorem poroelasticA11Sesq_apply (v w : ComplexH10Vec d Ω) :
    poroelasticA11Sesq ρ ω ρ_f hC hB v w = elasticHelmholtzSesq ρ ω hC v w +
      sesqInner ((Complex.I * ((ω ^ 3 * ρ_f ^ 2 : ℝ) : ℂ)) •
        matrixVecMulL hB (complexH10VecToL2L v)) (complexH10VecToL2L w) := by rfl
/-- Strong `L²` operator `\mathcal{A}_{11} v = A_{\mathrm{el}} v + i \omega^3 \rho_f^2 B v`. -/
def strongPoroelasticA11 (v : ComplexH10Vec d Ω) (divStress : ComplexL2Vec d Ω) :
    ComplexL2Vec d Ω := strongElasticHelmholtz ρ ω v divStress +
  (Complex.I * ((ω ^ 3 * ρ_f ^ 2 : ℝ) : ℂ)) • matrixVecMulL hB (complexH10VecToL2L v)
theorem strongPoroelasticA11_def (v : ComplexH10Vec d Ω) (divStress : ComplexL2Vec d Ω) :
    strongPoroelasticA11 ρ ω ρ_f hB v divStress = strongElasticHelmholtz ρ ω v divStress +
      (Complex.I * ((ω ^ 3 * ρ_f ^ 2 : ℝ) : ℂ)) •
        matrixVecMulL hB (complexH10VecToL2L v) := by rfl
@[simp] theorem strongPoroelasticA11_apply (v : ComplexH10Vec d Ω) (divStress : ComplexL2Vec d Ω)
    (i : Fin d) : strongPoroelasticA11 ρ ω ρ_f hB v divStress i =
      strongElasticHelmholtz ρ ω v divStress i + (Complex.I * ((ω ^ 3 * ρ_f ^ 2 : ℝ) : ℂ)) •
        matrixVecMulL hB (complexH10VecToL2L v) i := by rfl
/-- Integration-by-parts identity linking `strongPoroelasticA11` and `poroelasticA11Sesq`. -/
theorem sesqInner_strongPoroelasticA11_eq (v w : ComplexH10Vec d Ω) (divStress : ComplexL2Vec d Ω)
    (hdiv : HasWeakFluxDivL2 (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
      divStress) :
    sesqInner (strongPoroelasticA11 ρ ω ρ_f hB v divStress) (complexH10VecToL2L w) =
      poroelasticA11Sesq ρ ω ρ_f hC hB v w := by
  rw [strongPoroelasticA11_def, sesqInner_add_left,
    sesqInner_strongElasticHelmholtz_eq ρ ω hC v w divStress hdiv, poroelasticA11Sesq_apply]
/-- Sign identity `\mathrm{Re}\langle i \omega^3 \rho_f^2 B u, u\rangle =
-\omega^3 \rho_f^2 \mathrm{Re}\langle B_{\mathrm{H}} u, u\rangle`. -/
theorem re_sesqInner_mobilityA11_eq (u : ComplexL2Vec d Ω) :
    (sesqInner ((Complex.I * ((ω ^ 3 * ρ_f ^ 2 : ℝ) : ℂ)) • matrixVecMulL hB u) u).re =
      -(ω ^ 3 * ρ_f ^ 2) *
        (sesqInner (matrixVecMulL (memLp_mobilityImagHermitian hB) u) u).re := by
  rw [sesqInner_smul_left, sesqInner_matrixVecMulL_mobilityImagHermitian hB u, Complex.ofReal_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring
section A11Estimates
variable {C_Ω c_min b_min : ℝ} (hP : IsPoincareConstant Ω C_Ω) (hc : 0 ≤ c_min) (hω : 0 ≤ ω)
  (hell : IsUniformlyEllipticStiffness Ω C c_min)
  (hdiss : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), ∀ q : Fin d → ℂ, b_min * (∑ i, ‖q i‖ ^ 2) ≤
    -(∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re)
include hP hc hω hell hdiss in
/-- Coercivity `\alpha_{11}(\omega) ‖v‖_{L²}² ≤ \mathrm{Re}\,a_{11}(v, v)`. -/
theorem re_poroelasticA11Sesq_ge (v : ComplexH10Vec d Ω) :
    poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min * ‖complexH10VecToL2L v‖ ^ 2 ≤
      (poroelasticA11Sesq ρ ω ρ_f hC hB v v).re := by
  rw [poroelasticA11Sesq_apply, Complex.add_re,
    re_sesqInner_mobilityA11_eq ω ρ_f hB (complexH10VecToL2L v), poroelasticAlpha11_apply]
  have hmob0 := re_sesqInner_matrixVecMulL_sign_ge (memLp_mobilityImagHermitian hB) (-1) b_min
    (by filter_upwards [hdiss] with x hx q; linarith [hx q]) (complexH10VecToL2L v)
  linarith [re_elasticHelmholtzSesq_ge ρ ω hC hP hc hell v,
    mul_le_mul_of_nonneg_left hmob0 (by positivity : 0 ≤ ω ^ 3 * ρ_f ^ 2)]
include hP hc hω hell hdiss in
/-- Strong `L²` coercivity bound for `\mathcal{A}_{11}` under causal mobility dissipation. -/
theorem re_sesqInner_strongPoroelasticA11_ge (v : ComplexH10Vec d Ω)
    (divStress : ComplexL2Vec d Ω)
    (hdiv : HasWeakFluxDivL2 (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
      divStress) : poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min * ‖complexH10VecToL2L v‖ ^ 2 ≤
      (sesqInner (strongPoroelasticA11 ρ ω ρ_f hB v divStress) (complexH10VecToL2L v)).re := by
  rw [sesqInner_strongPoroelasticA11_eq ρ ω ρ_f hC hB v v divStress hdiv]
  exact re_poroelasticA11Sesq_ge ρ ω ρ_f hC hB hP hc hω hell hdiss v
include hP hc hω hell hdiss in
/-- Strict positivity of `\mathrm{Re}\,a_{11}(v, v)` when `\alpha_{11}(\omega) > 0`. -/
theorem re_poroelasticA11Sesq_pos (hα : 0 < poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min)
    {v : ComplexH10Vec d Ω} (hv : complexH10VecToL2L v ≠ 0) :
    0 < (poroelasticA11Sesq ρ ω ρ_f hC hB v v).re :=
  lt_of_lt_of_le (mul_pos hα (sq_pos_of_pos (norm_pos_iff.mpr hv)))
    (re_poroelasticA11Sesq_ge ρ ω ρ_f hC hB hP hc hω hell hdiss v)
end A11Estimates
end A11Ops
end PoroelasticA11
/-- Genuine-carrier counterexample on `B(0, 1) ⊆ ℝ¹`: under `\mathrm{Im}\,B(\omega) \succeq
b_{\min} I`, `\mathrm{Re}\,a_{11}(v, v) < 0 < \alpha_{11}(\omega) ‖v‖_{L²}²`. -/
theorem exists_counterexample_unflipped_poroelasticA11 :
    let Ω1 : Opens (Euclid 1) := ⟨ball (0 : Euclid 1) 1, isOpen_ball⟩
    ∃ (C : Euclid 1 → Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℂ)
      (hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω1 : Set (Euclid 1))))
      (B : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ)
      (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω1 : Set (Euclid 1))))
      (c_min C_Ω ρ ω ρ_f b_min : ℝ) (v : ComplexH10Vec 1 Ω1),
      0 < c_min ∧ 0 < ρ ∧ 0 < ω ∧ 0 < ρ_f ∧ 0 < b_min ∧ IsPoincareConstant Ω1 C_Ω ∧
      IsUniformlyEllipticStiffness Ω1 C c_min ∧ (∀ x, (B x).IsSymm) ∧
      (∀ᵐ x ∂volume.restrict (Ω1 : Set (Euclid 1)), ∀ q : Fin 1 → ℂ, b_min * (∑ i, ‖q i‖ ^ 2) ≤
        (∑ i, ∑ j, ((B x i j).im : ℂ) * q j * star (q i)).re) ∧
      (poroelasticA11Sesq ρ ω ρ_f hC hB v v).re < 0 ∧
      0 < poroelasticAlpha11 c_min C_Ω ρ ω ρ_f b_min * ‖complexH10VecToL2L v‖ ^ 2 := by
  intro Ω1; let C : Euclid 1 → Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℂ := fun _ _ _ _ _ ↦ 1
  have hC : ∀ i j k l, MemLp (fun x ↦ C x i j k l) ∞ (volume.restrict (Ω1 : Set (Euclid 1))) :=
    fun _ _ _ _ ↦ memLp_top_const 1
  let B : Euclid 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ Complex.I • 1
  have hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω1 : Set (Euclid 1))) :=
    fun i j ↦ memLp_top_const (B 0 i j)
  obtain ⟨p, hp⟩ := exists_complexH10_toL2_ne_zero (Ω := Ω1) (nonempty_ball.mpr zero_lt_one)
  let v : ComplexH10Vec 1 Ω1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ p)
  have hv_sq : ‖complexH10VecToL2L v‖ ^ 2 = ‖complexH10ToL2L p‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, complexH10VecToL2L_apply]
  have hv_pos : 0 < ‖complexH10VecToL2L v‖ ^ 2 := hv_sq ▸ sq_pos_of_pos (norm_pos_iff.mpr hp)
  let G_v : ℝ := (sesqInner (stiffnessContractL hC (complexVecGradL (complexH10VecInclL v)))
    (complexVecGradL (complexH10VecInclL v))).re
  let N_v : ℝ := ‖complexH10VecToL2L v‖ ^ 2; let ω : ℝ := max 1 (G_v / N_v + 1)
  have hz (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  refine ⟨C, hC, B, hB, 1, 2, 1, ω, 1, 1, v, zero_lt_one, zero_lt_one,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), zero_lt_one, zero_lt_one,
    by simpa only [mul_one] using isPoincareConstant_of_subset_ball zero_lt_one Subset.rfl,
    isUniformlyEllipticStiffness_iff.mpr <| Filter.Eventually.of_forall fun _ _ ↦ by
      simp only [Fin.sum_univ_one, C, one_mul, hz, le_rfl],
    fun _ ↦ Matrix.isSymm_one.smul Complex.I, Filter.Eventually.of_forall fun _ _ ↦ by
      simp only [Fin.sum_univ_one, B, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Complex.I_im, Complex.ofReal_one, one_mul, hz, le_rfl], ?_, ?_⟩
  · have hBu : sesqInner (matrixVecMulL hB (complexH10VecToL2L v)) (complexH10VecToL2L v) =
        Complex.I * (N_v : ℂ) := by
      rw [sesqInner_matrixVecMulL]
      have h1 (x : Euclid 1) : (∑ i, ∑ j, B x i j * complexH10VecToL2L v j x *
          star (complexH10VecToL2L v i x)) =
          Complex.I * (complexH10ToL2L p x * star (complexH10ToL2L p x)) := by
        rw [Fin.sum_univ_one, Fin.sum_univ_one, complexH10VecToL2L_apply]; simp [B, v, mul_assoc]
      simp_rw [h1]; rw [integral_const_mul, ← sesqInner_lp2_eq_integral, sesqInner_self,
        ← Complex.ofReal_pow, ← hv_sq]
    rw [poroelasticA11Sesq_apply, sesqInner_smul_left, hBu, Complex.add_re,
      elasticHelmholtzSesq_apply, Complex.add_re, sesqInner_self, ← Complex.ofReal_pow,
      show (-((1 * ω ^ 2 : ℝ) : ℂ) * ((‖complexH10VecToL2L v‖ ^ 2 : ℝ) : ℂ)).re = -ω ^ 2 * N_v by
        dsimp [N_v]; norm_cast; ring,
      show ((Complex.I * ((ω ^ 3 * 1 ^ 2 : ℝ) : ℂ)) * (Complex.I * (N_v : ℂ))).re =
        -ω ^ 3 * N_v by
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]; ring]
    have hω1 : 1 ≤ ω := le_max_left _ _
    have hω3 : G_v / N_v + 1 ≤ ω ^ 3 := (le_max_right 1 (G_v / N_v + 1)).trans <| by
      calc ω = ω * 1 := (mul_one ω).symm
        _ ≤ ω * ω ^ 2 := mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (ω - 1)]) (by linarith)
        _ = ω ^ 3 := by ring
    have hdiv : (G_v / N_v + 1) * N_v = G_v + N_v := by
      rw [add_mul, div_mul_cancel₀ _ hv_pos.ne', one_mul]
    nlinarith [mul_le_mul_of_nonneg_right hω3 hv_pos.le, sq_nonneg ω, hv_pos]
  · rw [poroelasticAlpha11_apply]; have hω1 : 1 ≤ ω := le_max_left _ _
    exact mul_pos (by nlinarith [sq_nonneg ω]) hv_pos
/-! ### 4. Coercivity of the Fluid Storage-Diffusion Block `\mathcal{A}_{22}` -/
section PoroelasticA22
variable {d : ℕ} {Ω : Opens (Euclid d)} {invM : Euclid d → ℂ}
  {B : Euclid d → Matrix (Fin d) (Fin d) ℂ}
section A22Defs
variable (ω : ℝ) (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
/-- Weak sesquilinear form of `\mathcal{A}_{22}` on `H¹₀(Ω; ℂ)`. -/
def poroelasticA22Sesq (p r : ComplexH10 Ω) : ℂ := sesqInner (scalarMulL hM (complexH10ToL2L p))
  (complexH10ToL2L r) + (Complex.I * (ω : ℂ))⁻¹ *
    sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL p)))
      (complexGradL (complexH10InclL r))
theorem poroelasticA22Sesq_def : poroelasticA22Sesq ω hM hB = fun p r ↦
    sesqInner (scalarMulL hM (complexH10ToL2L p)) (complexH10ToL2L r) + (Complex.I * (ω : ℂ))⁻¹ *
      sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL p)))
        (complexGradL (complexH10InclL r)) := by rfl
@[simp] theorem poroelasticA22Sesq_apply (p r : ComplexH10 Ω) : poroelasticA22Sesq ω hM hB p r =
    sesqInner (scalarMulL hM (complexH10ToL2L p)) (complexH10ToL2L r) + (Complex.I * (ω : ℂ))⁻¹ *
      sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL p)))
        (complexGradL (complexH10InclL r)) := by rfl
/-- Strong `L²` operator `\mathcal{A}_{22} p = M⁻¹ p - (i \omega)⁻¹ \nabla\cdot(B \nabla p)`. -/
def strongPoroelasticA22 (p : ComplexH10 Ω) (divBGradP : ComplexL2 Ω) : ComplexL2 Ω :=
  scalarMulL hM (complexH10ToL2L p) - (Complex.I * (ω : ℂ))⁻¹ • divBGradP
theorem strongPoroelasticA22_def : strongPoroelasticA22 ω hM = fun p divBGradP ↦
    scalarMulL hM (complexH10ToL2L p) - (Complex.I * (ω : ℂ))⁻¹ • divBGradP := by rfl
@[simp] theorem strongPoroelasticA22_apply (p : ComplexH10 Ω) (divBGradP : ComplexL2 Ω) :
    strongPoroelasticA22 ω hM p divBGradP =
      scalarMulL hM (complexH10ToL2L p) - (Complex.I * (ω : ℂ))⁻¹ • divBGradP := by rfl
/-- Integration-by-parts identity linking `strongPoroelasticA22` and `poroelasticA22Sesq`. -/
theorem sesqInner_strongPoroelasticA22_eq (p r : ComplexH10 Ω) (divBGradP : ComplexL2 Ω)
    (hdiv : ∀ q : ComplexH10 Ω, sesqInner divBGradP (complexH10ToL2L q) =
      -sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL p)))
        (complexGradL (complexH10InclL q))) :
    sesqInner (strongPoroelasticA22 ω hM p divBGradP) (complexH10ToL2L r) =
      poroelasticA22Sesq ω hM hB p r := by
  rw [strongPoroelasticA22_apply, sesqInner_sub_left, sesqInner_smul_left, hdiv r,
    poroelasticA22Sesq_apply]; ring
end A22Defs
/-- Fluid coercivity constant `\alpha_{22}(\omega) = \beta_* + (\gamma_* / \omega) C_Ω^{-2}`. -/
def poroelasticAlpha22 (β_star γ_star ω C_Ω : ℝ) : ℝ := β_star + (γ_star / ω) * C_Ω⁻¹ ^ 2
theorem poroelasticAlpha22_def :
    poroelasticAlpha22 = fun β_star γ_star ω C_Ω ↦ β_star + (γ_star / ω) * C_Ω⁻¹ ^ 2 := by rfl
@[simp] theorem poroelasticAlpha22_apply (β_star γ_star ω C_Ω : ℝ) :
    poroelasticAlpha22 β_star γ_star ω C_Ω = β_star + (γ_star / ω) * C_Ω⁻¹ ^ 2 := by rfl
/-- Nonnegativity of `\alpha_{22}(\omega)` for `\omega > 0`, `\beta_* ≥ 0`, and `\gamma_* ≥ 0`. -/
theorem poroelasticAlpha22_nonneg {β_star γ_star ω C_Ω : ℝ} (hω : 0 < ω) (hβ : 0 ≤ β_star)
    (hγ : 0 ≤ γ_star) : 0 ≤ poroelasticAlpha22 β_star γ_star ω C_Ω := by
  rw [poroelasticAlpha22_apply]; positivity
section A22Estimates
variable {ω C_Ω β_star γ_star : ℝ} (hω : 0 < ω) (hP : IsPoincareConstant Ω C_Ω) (hγ : 0 ≤ γ_star)
  (hM : MemLp invM ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hM_re : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), β_star ≤ (invM x).re)
  (hB : ∀ i j, MemLp (fun x ↦ B x i j) ∞ (volume.restrict (Ω : Set (Euclid d))))
  (hB_pos : ∀ᵐ x ∂volume.restrict (Ω : Set (Euclid d)), ∀ q : Fin d → ℂ,
    γ_star * (∑ i, ‖q i‖ ^ 2) ≤ (∑ i, ∑ j, mobilityImagHermitian B x i j * q j * star (q i)).re)
private theorem re_inv_I_mul_sesqInner_matrixVecMulL (u : ComplexL2Vec d Ω) :
    ((Complex.I * (ω : ℂ))⁻¹ * sesqInner (matrixVecMulL hB u) u).re =
      ω⁻¹ * (sesqInner (matrixVecMulL (memLp_mobilityImagHermitian hB) u) u).re := by
  rw [sesqInner_matrixVecMulL_mobilityImagHermitian hB u, Complex.ofReal_re, mul_inv,
    Complex.inv_I, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
include hM_re in
private theorem re_sesqInner_scalarMulL_ge (u : ComplexL2 Ω) :
    β_star * ‖u‖ ^ 2 ≤ (sesqInner (scalarMulL hM u) u).re := by
  rw [← Lp.integral_norm_sq_eq_norm_sq u, sesqInner_scalarMulL]
  linarith [mul_le_mul_re_of_ae_le (Lp.memLp u).norm.integrable_sq
    (integrable_scalarMul_conj hM u u) 1 β_star (hM_re.mono fun x hx ↦ by
      rw [one_mul, show invM x * u x * star (u x) = invM x * ((‖u x‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _))]
include hω hM_re hB_pos in
/-- Combined `L²` and gradient coercivity bound for `\mathcal{A}_{22}` on `H¹₀(Ω; ℂ)`. -/
theorem re_poroelasticA22Sesq_ge_l2_add_grad (p : ComplexH10 Ω) :
    β_star * ‖complexH10ToL2L p‖ ^ 2 + (γ_star / ω) * ‖complexGradL (complexH10InclL p)‖ ^ 2 ≤
      (poroelasticA22Sesq ω hM hB p p).re := by
  rw [poroelasticA22Sesq_apply, Complex.add_re,
    re_inv_I_mul_sesqInner_matrixVecMulL hB (complexGradL (complexH10InclL p))]
  have hmob := re_sesqInner_matrixVecMulL_sign_ge (memLp_mobilityImagHermitian hB) 1 γ_star
    (by filter_upwards [hB_pos] with x hx q; linarith [hx q]) (complexGradL (complexH10InclL p))
  have hdiv : ω⁻¹ * (γ_star * ‖complexGradL (complexH10InclL p)‖ ^ 2) =
      (γ_star / ω) * ‖complexGradL (complexH10InclL p)‖ ^ 2 := by rw [div_eq_mul_inv]; ring
  linarith [re_sesqInner_scalarMulL_ge hM hM_re (complexH10ToL2L p),
    mul_le_mul_of_nonneg_left hmob (inv_nonneg.mpr hω.le)]
include hω hP hγ hM_re hB_pos in
/-- `L²` coercivity lower bound `\alpha_{22}(\omega) ‖p‖_{L²}² ≤ \mathrm{Re}\,a_{22}(p, p)`. -/
theorem re_poroelasticA22Sesq_ge (p : ComplexH10 Ω) :
    poroelasticAlpha22 β_star γ_star ω C_Ω * ‖complexH10ToL2L p‖ ^ 2 ≤
      (poroelasticA22Sesq ω hM hB p p).re := by
  rw [poroelasticAlpha22_apply]; linarith [re_poroelasticA22Sesq_ge_l2_add_grad hω hM hM_re hB
    hB_pos p, mul_le_mul_of_nonneg_left (hP.inv_sq_mul_norm_sq_le p) (div_nonneg hγ hω.le)]
include hω hP hγ hM_re hB_pos in
/-- Strong `L²` coercivity bound for `strongPoroelasticA22`. -/
theorem re_sesqInner_strongPoroelasticA22_ge (p : ComplexH10 Ω) (divBGradP : ComplexL2 Ω)
    (hdiv : ∀ q : ComplexH10 Ω, sesqInner divBGradP (complexH10ToL2L q) =
      -sesqInner (matrixVecMulL hB (complexGradL (complexH10InclL p)))
        (complexGradL (complexH10InclL q))) :
    poroelasticAlpha22 β_star γ_star ω C_Ω * ‖complexH10ToL2L p‖ ^ 2 ≤
      (sesqInner (strongPoroelasticA22 ω hM p divBGradP) (complexH10ToL2L p)).re := by
  rw [sesqInner_strongPoroelasticA22_eq ω hM hB p p divBGradP hdiv]
  exact re_poroelasticA22Sesq_ge hω hP hγ hM hM_re hB hB_pos p
include hω hM_re hB_pos in
/-- `H¹` coercivity `\min(\beta_*, \gamma_* / \omega) ‖p‖_{H¹}² ≤ \mathrm{Re}\,a_{22}(p, p)`. -/
theorem re_poroelasticA22Sesq_ge_min_norm_sq (p : ComplexH10 Ω) :
    min β_star (γ_star / ω) * ‖p‖ ^ 2 ≤ (poroelasticA22Sesq ω hM hB p p).re := by
  rw [← norm_complexH10InclL p, norm_complexH1_sq_eq, ← complexH10ToL2L_apply, mul_add]
  linarith [re_poroelasticA22Sesq_ge_l2_add_grad hω hM hM_re hB hB_pos p,
    mul_le_mul_of_nonneg_right (min_le_left β_star (γ_star / ω)) (sq_nonneg ‖complexH10ToL2L p‖),
    mul_le_mul_of_nonneg_right (min_le_right β_star (γ_star / ω))
      (sq_nonneg ‖complexGradL (complexH10InclL p)‖)]
end A22Estimates
end PoroelasticA22
end Papers.arxiv_2609_07388
end
