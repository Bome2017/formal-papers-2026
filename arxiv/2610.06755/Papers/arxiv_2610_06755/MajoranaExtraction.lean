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

public import Papers.arxiv_2610_06755.CliffordRelations
public import Papers.arxiv_2610_06755.CliffordGroupRep
public import Papers.arxiv_2610_06755.PinSpinGroup

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Basis-Rotated Majorana Observables and State Extraction

This module formalizes the basis-rotated Majorana observables $\gamma_Q(x)$, the rotated
spherical seminorm averaging identity, and Lemma 5.7
from Section 5.2 of Kulpe, Malavolta, Schmidt, and Walter, *The Grothendieck Game and
Self-Testing Continuous Groups* (`arXiv:2610.06755v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_06755.majoranaBasisVec`,
  `Papers.arxiv_2610_06755.majoranaBasisVec_def`,
  `Papers.arxiv_2610_06755.majoranaBasisVec_isHermitian`,
  `Papers.arxiv_2610_06755.majoranaBasisUnitary_conj_majoranaBasisVec`:
  the rotated Majorana observables $\gamma_Q(x) = \sum_{i=1}^{2m} \langle q_i, x \rangle \gamma_i$
  and conjugation back to $\gamma(x)$ via $U_Q$.
* `Papers.arxiv_2610_06755.stateSeminormSq_sphere_average_orthBasis`:
  orthonormal-basis spherical seminorm average
  $\mathbb{E}_{x \sim \sigma_n}[\|\sum_i \langle q_i, x \rangle T_i\|_\rho^2] =
  \frac{1}{n} \sum_i \|T_i\|_\rho^2$.
* `exists_aux_state_of_majorana_consistency`: spectral-gap extraction of an auxiliary unit state
  $|\mathrm{aux}\rangle$ certifying proximity to
  $|\psi^+_{2^m}\rangle \otimes |\mathrm{aux}\rangle$.

## Source correspondence

* `self-testing.tex`:
  - Lines 339–412: `majoranaBasisVec`,
    `exists_aux_state_of_majorana_consistency`.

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
private abbrev Sph (n : ℕ) := Sphere n
private noncomputable abbrev σM (n : ℕ) := sigmaMeasure n

section PrivateHelpers

private lemma isoU {d : Type*} [Fintype d] [DecidableEq d] {U : Mat d}
    (h : U ∈ unitaryGroup d ℂ) : IsComplexIsometry U := isComplexIsometry_of_mem_unitaryGroup h

private lemma herm_sq_u {d : Type*} [Fintype d] [DecidableEq d] {M : Mat d}
    (hH : M.IsHermitian) (hsq : M * M = 1) : M ∈ unitaryGroup d ℂ :=
  ((mem_unitaryGroup_and_sq_eq_one_iff_isHermitian_and_sq_eq_one _).mpr ⟨hH, hsq⟩).1

private lemma u_conjT {d : Type*} [Fintype d] [DecidableEq d] {U : Mat d}
    (h : U ∈ unitaryGroup d ℂ) : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp h

private lemma u_kron {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    {U : Mat d₁} {V : Mat d₂} (hU : U ∈ unitaryGroup d₁ ℂ) (hV : V ∈ unitaryGroup d₂ ℂ) :
    U ⊗ₖ V ∈ unitaryGroup (d₁ × d₂) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, ← mul_kronecker_mul,
    u_conjT hU, u_conjT hV, one_kronecker_one]

private lemma sub_kron' {l m p q : Type*} (A₁ A₂ : Matrix l m ℂ) (B : Matrix p q ℂ) :
    (A₁ - A₂) ⊗ₖ B = A₁ ⊗ₖ B - A₂ ⊗ₖ B := by ext; simp [sub_mul]

private lemma sum_kron' {ι l m p q : Type*} (s : Finset ι) (A : ι → Matrix l m ℂ)
    (B : Matrix p q ℂ) : (∑ i ∈ s, A i) ⊗ₖ B = ∑ i ∈ s, A i ⊗ₖ B := by
  ext; simp [Matrix.sum_apply, Finset.sum_mul]

private lemma kron_sum' {ι l m p q : Type*} (s : Finset ι) (A : Matrix l m ℂ)
    (B : ι → Matrix p q ℂ) : A ⊗ₖ (∑ i ∈ s, B i) = ∑ i ∈ s, A ⊗ₖ B i := by
  ext; simp [Matrix.sum_apply, Finset.mul_sum]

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

private lemma int_map_eq' {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
    {ν : Measure Ω'} {f : Ω → Ω'} (hf : Measurable f) (hmap : μ.map f = ν) {g : Ω' → ℝ}
    (hg : Integrable g ν) : Integrable (fun ω ↦ g (f ω)) μ ∧ (∫ ω, g (f ω) ∂μ) = ∫ y, g y ∂ν :=
  have hg' : Integrable g (μ.map f) := hmap.symm ▸ hg
  ⟨(integrable_map_measure hg'.aestronglyMeasurable hf.aemeasurable).mp hg',
    (integral_map hf.aemeasurable hg'.aestronglyMeasurable).symm.trans (by rw [hmap])⟩

end PrivateHelpers

/-! ### 1. Basis-Rotated Majorana Observables and Spectral-Gap Extraction -/

section MajoranaBasisAndExtraction

/-- The basis-rotated Majorana observable
$\gamma_Q(x) = \sum_{i=1}^{2m} \langle q_i, x \rangle \gamma_i$ along $Q \in \mathrm{O}(2m)$. -/
noncomputable def majoranaBasisVec (m : ℕ) (Q : orthogonalGroup (Fin (2 * m)) ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * m))) : Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  ∑ i : Fin (2 * m),
    (⟪(orthBasisVec Q i : EuclideanSpace ℝ (Fin (2 * m))), x⟫_ℝ : ℂ) • majoranaMat m i

/-- Definitional expansion of `majoranaBasisVec`. -/
theorem majoranaBasisVec_def (m : ℕ) (Q : orthogonalGroup (Fin (2 * m)) ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * m))) :
    majoranaBasisVec m Q x = ∑ i : Fin (2 * m),
      (⟪(orthBasisVec Q i : EuclideanSpace ℝ (Fin (2 * m))), x⟫_ℝ : ℂ) • majoranaMat m i := by
  rw [majoranaBasisVec]

/-- Every basis-rotated Majorana observable `majoranaBasisVec m Q x` is Hermitian. -/
theorem majoranaBasisVec_isHermitian (m : ℕ) (Q : orthogonalGroup (Fin (2 * m)) ℝ)
    (x : EuclideanSpace ℝ (Fin (2 * m))) : (majoranaBasisVec m Q x).IsHermitian := by
  rw [IsHermitian, majoranaBasisVec_def, conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (majoranaMat_isHermitian m i).eq]

/-- Conjugating $\gamma_Q(x)$ by $U_Q$ recovers $\gamma(x)$:
$U_Q \gamma_Q(x) U_Q^\dagger = \gamma(x)$. -/
theorem majoranaBasisUnitary_conj_majoranaBasisVec (m : ℕ)
    (Q : orthogonalGroup (Fin (2 * m)) ℝ) (x : EuclideanSpace ℝ (Fin (2 * m))) :
    majoranaBasisUnitary m Q * majoranaBasisVec m Q x * (majoranaBasisUnitary m Q)ᴴ =
      majoranaVec m x := by
  let U := majoranaBasisUnitary m Q; rw [majoranaBasisVec_def, Matrix.mul_sum, Matrix.sum_mul]
  have hterm (i : Fin (2 * m)) : U * ((⟪(orthBasisVec Q i : EucR (2 * m)), x⟫_ℝ : ℂ) •
      majoranaMat m i) * Uᴴ = (⟪(orthBasisVec Q i : EucR (2 * m)), x⟫_ℝ : ℂ) •
        majoranaVec m (orthBasisVec Q i : EucR (2 * m)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, show U * majoranaMat m i * Uᴴ =
      majoranaVec m (orthBasisVec Q i : EucR (2 * m)) by
        simpa [U, coe_orthBasisVec] using majoranaBasisUnitary_conj_majoranaMat m Q i]
  have hsum (f : Fin (2 * m) → EucR (2 * m)) :
      majoranaVec m (∑ i, f i) = ∑ i, majoranaVec m (f i) := by
    simp only [majoranaVec_def, WithLp.ofLp_sum, Finset.sum_apply, Complex.ofReal_sum,
      Finset.sum_smul]; exact Finset.sum_comm
  have hsmul (r : ℝ) (v : EucR (2 * m)) : majoranaVec m (r • v) = (r : ℂ) • majoranaVec m v := by
    simp only [majoranaVec_def, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.smul_sum,
      smul_smul]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]; simp_rw [← hsmul, ← hsum,
    orthBasisVec_sum_inner_smul Q x]

/-- Orthonormal-basis spherical seminorm average: for `1 ≤ n`, `Q ∈ O(n)`, and operators
`T : Fin n → Matrix dK dH ℂ`, `𝔼_{x ∼ σ_n} ‖∑ i, ⟨q_i, x⟩ T_i‖_ρ^2 = n⁻¹ ∑ i, ‖T_i‖_ρ^2`. -/
theorem stateSeminormSq_sphere_average_orthBasis {n : ℕ} (hn : 1 ≤ n)
    {dH dK : Type*} [Fintype dH] [Fintype dK] (ρ : Matrix dH dH ℂ)
    (Q : orthogonalGroup (Fin n) ℝ) (T : Fin n → Matrix dK dH ℂ) :
    (∫ x : Sphere n, stateSeminormSq ρ (∑ i : Fin n,
        (⟪(orthBasisVec Q i : EuclideanSpace ℝ (Fin n)),
          (x : EuclideanSpace ℝ (Fin n))⟫_ℝ : ℂ) • T i) ∂sigmaMeasure n) =
      (1 / (n : ℝ)) * ∑ i : Fin n, stateSeminormSq ρ (T i) := by
  have := isProbabilityMeasure_sigmaMeasure hn; let e := (orthLinearIsometry Q).symm
  let f : Sph n → Sph n := fun x ↦ ⟨(e ∘ Subtype.val) x, by simp⟩
  have hcoord (x : Sph n) (i : Fin n) :
      ((f x : EucR n) i) = ⟪(orthBasisVec Q i : EucR n), (x : EucR n)⟫_ℝ := by
    change (e (x : EucR n)) i = _
    have hx := ((orthLinearIsometry Q).apply_symm_apply (x : EucR n)).symm
    conv_rhs => rw [coe_orthBasisVec, ← orthLinearIsometry_apply, hx,
      (orthLinearIsometry Q).inner_map_map, EuclideanSpace.inner_single_left]; simp
  let g : Sph n → ℝ := fun y ↦ stateSeminormSq ρ (∑ i : Fin n, ((y : EucR n) i : ℂ) • T i)
  have hg_cont : Continuous g := by
    change Continuous fun y : Sph n ↦ (((∑ i : Fin n, ((y : EucR n) i : ℂ) • T i)ᴴ *
      (∑ i : Fin n, ((y : EucR n) i : ℂ) • T i) * ρ).trace.re); fun_prop
  have hmap := int_map_eq' ((e.continuous.comp continuous_subtype_val).measurable.subtype_mk)
    e.map_uniformSphereMeasure
    (hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
  rw [← show (fun x : Sph n ↦ g (f x)) = fun x : Sph n ↦ stateSeminormSq ρ
      (∑ i : Fin n, (⟪(orthBasisVec Q i : EucR n), (x : EucR n)⟫_ℝ : ℂ) • T i) from
    funext fun x ↦ by simp [g, hcoord], show (fun x : Sph n ↦ g (f x)) = g ∘ f from rfl]
  exact hmap.2.trans (stateSeminormSq_sphere_average ρ T)

private noncomputable def vecMat {m : ℕ} (X : Mat (Fin m → Bool)) :
    EucC ((Fin m → Bool) × (Fin m → Bool)) := WithLp.toLp 2 fun p ↦ X p.1 p.2

private lemma inner_vecMat {m : ℕ} (X Y : Mat (Fin m → Bool)) :
    ⟪vecMat X, vecMat Y⟫_ℂ = (Xᴴ * Y).trace := by
  simp only [vecMat, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma eLin_kron_vecMat {m : ℕ} (A B X : Mat (Fin m → Bool)) :
    toEuclideanLin (A ⊗ₖ B.map star) (vecMat X) = vecMat (A * X * Bᴴ) := by
  ext ⟨i, j⟩
  simp only [vecMat, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Lemma 5.7**: if $n = 2m \ge 2$, $|\phi\rangle$ is a
unit state in $\mathbb{C}^{2^m} \otimes \mathbb{C}^{2^m} \otimes \mathcal{H}_{\mathrm{aux}}$,
and $\mathbb{E}_{x \sim \sigma_n}[\|((\gamma_{\hat{Q}}(x) \otimes I - I \otimes
\overline{\gamma_{\hat{Q}}(x)}) \otimes I_{\mathrm{aux}})|\phi\rangle\|^2] \le \delta$ for some
$\hat{Q} \in \mathrm{O}(n)$ and $\delta \ge 0$, then there exists a unit vector
$|\mathrm{aux}\rangle \in \mathcal{H}_{\mathrm{aux}}$ with
$\||\phi\rangle - |\psi^+_{2^m}\rangle \otimes |\mathrm{aux}\rangle\| \le
\sqrt{n\delta / 2}$. -/
theorem exists_aux_state_of_majorana_consistency {m : ℕ} (hm : 1 ≤ m) {dAux : Type*}
    [Fintype dAux] [DecidableEq dAux]
    (φ : EuclideanSpace ℂ (((Fin m → Bool) × (Fin m → Bool)) × dAux))
    (hφ : ‖φ‖ = 1) (Qhat : orthogonalGroup (Fin (2 * m)) ℝ) {δ : ℝ} (_hδ : 0 ≤ δ)
    (hcons : (∫ x : Sphere (2 * m),
      ‖Matrix.toEuclideanLin
        ((majoranaBasisVec m Qhat (x : EuclideanSpace ℝ (Fin (2 * m))) ⊗ₖ
            (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) -
          (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ
            (majoranaBasisVec m Qhat (x : EuclideanSpace ℝ (Fin (2 * m)))).map star) ⊗ₖ
          (1 : Matrix dAux dAux ℂ)) φ‖ ^ 2 ∂sigmaMeasure (2 * m)) ≤ δ) :
    ∃ aux : EuclideanSpace ℂ dAux, ‖aux‖ = 1 ∧
      ‖φ - tensorVec (maxEntangledState m) aux‖ ≤ Real.sqrt ((2 * m : ℝ) * δ / 2) := by
  obtain ⟨a₀⟩ : Nonempty dAux := not_isEmpty_iff.mp fun _ ↦
    one_ne_zero (hφ ▸ norm_eq_zero.mpr (Subsingleton.elim _ _))
  let dMaj := Fin m → Bool; let c : ℝ := Real.sqrt (2 ^ m : ℝ)
  have hc_sq : (c : ℂ) * (c : ℂ) = (2 ^ m : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
  let e (S : Finset (Fin (2 * m))) : EucC (dMaj × dMaj) :=
    ((c : ℂ)⁻¹) • vecMat (majoranaSubsetMat m S)
  have he_empty : e ∅ = maxEntangledState m := by
    ext ⟨x, y⟩; by_cases hxy : x = y <;>
      simp [e, vecMat, majoranaSubsetMat_empty, hxy, c, maxEntangledState_ofLp]
  have he_orth : Orthonormal ℂ e := orthonormal_iff_ite.mpr fun S T ↦ by
    dsimp only [e]; rw [inner_smul_left, inner_smul_right, inner_vecMat,
      majoranaSubsetMat_conjTranspose_mul_trace]
    have hi : starRingEnd ℂ ((c : ℂ)⁻¹) * (c : ℂ)⁻¹ = ((2 ^ m : ℂ))⁻¹ := by
      simp only [map_inv₀, Complex.conj_ofReal, ← mul_inv, hc_sq]
    split_ifs <;> [rw [← mul_assoc, hi, inv_mul_cancel₀ (pow_ne_zero m two_ne_zero)]; simp]
  let b (p : Finset (Fin (2 * m)) × dAux) : EucC ((dMaj × dMaj) × dAux) :=
    tensorVec (e p.1) (EuclideanSpace.single p.2 1)
  have hb_orth : Orthonormal ℂ b := orthonormal_iff_ite.mpr fun p q ↦ by
    dsimp only [b]; rw [inner_tensorVec, orthonormal_iff_ite.mp he_orth p.1 q.1,
      EuclideanSpace.inner_single_left]
    by_cases hpq : p = q; · subst hpq; simp
    · rcases eq_or_ne p.1 q.1 with h1 | h1
      · have h2 : p.2 ≠ q.2 := fun h ↦ hpq (Prod.ext h1 h); simp [hpq, h1, h2]
      · simp [hpq, h1]
  have hb_span : Submodule.span ℂ (Set.range b) = ⊤ := by
    have : Nonempty (Finset (Fin (2 * m)) × dAux) := ⟨(∅, a₀)⟩
    refine hb_orth.linearIndependent.span_eq_top_of_card_eq_finrank ?_
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_finset, Fintype.card_fin]
    dsimp only [dMaj]
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, two_mul, pow_add]
  let v (S : Finset (Fin (2 * m))) : EucC dAux := WithLp.toLp 2 fun a ↦ ⟪b (S, a), φ⟫_ℂ
  let w : EucC ((dMaj × dMaj) × dAux) := ∑ S : Finset (Fin (2 * m)), tensorVec (e S) (v S)
  have hinner_w (T : Finset (Fin (2 * m))) (a' : dAux) : ⟪b (T, a'), w⟫_ℂ = ⟪b (T, a'), φ⟫_ℂ := by
    rw [inner_sum, Finset.sum_eq_single T
      (fun S _ hST ↦ by simp [b, orthonormal_iff_ite.mp he_orth T S, hST.symm])
      (fun hT ↦ (hT (Finset.mem_univ T)).elim)]
    simp [b, inner_tensorVec, he_orth.norm_eq_one T, v]
  have hφ_eq : φ = w := sub_eq_zero.mp <| inner_self_eq_zero.mp <|
    (show ∀ x ∈ Submodule.span ℂ (Set.range b), ⟪x, φ - w⟫_ℂ = 0 from fun x hx ↦ by
      induction hx using Submodule.span_induction with
      | mem _ h => rcases h with ⟨⟨T, a'⟩, rfl⟩; rw [inner_sub_right, hinner_w, sub_self]
      | zero => exact inner_zero_left _
      | add _ _ _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
      | smul _ _ _ h => rw [inner_smul_left, h, mul_zero]) _ (hb_span ▸ Submodule.mem_top)
  have hinner_tv (x : Finset (Fin (2 * m)) → EucC dAux) (S : Finset (Fin (2 * m))) :
      ⟪tensorVec (e S) (x S), w⟫_ℂ = ⟪x S, v S⟫_ℂ := by
    dsimp only [w]; rw [inner_sum, Finset.sum_eq_single S (fun T _ hTS ↦ by
        simp [inner_tensorVec, orthonormal_iff_ite.mp he_orth S T, hTS.symm])
      (fun hS ↦ (hS (Finset.mem_univ S)).elim), inner_tensorVec,
      orthonormal_iff_ite.mp he_orth S S, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul]
  have hparseval : ∑ S : Finset (Fin (2 * m)), ‖v S‖ ^ 2 = 1 := by
    have h1c : ((1 : ℝ) : ℂ) = ⟪φ, φ⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K, hφ]; norm_num
    rw [hφ_eq] at h1c; dsimp only [w] at h1c; rw [sum_inner] at h1c
    have hs1 : (∑ S : Finset (Fin (2 * m)), ⟪tensorVec (e S) (v S), w⟫_ℂ) =
        ∑ S : Finset (Fin (2 * m)), ((‖v S‖ ^ 2 : ℝ) : ℂ) :=
      Finset.sum_congr rfl fun S _ ↦ by
        rw [hinner_tv v S, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [show ∑ S, tensorVec (e S) (v S) = w from rfl] at h1c
    rw [hs1] at h1c
    have hre := congrArg Complex.re h1c
    rw [Complex.ofReal_re, Complex.re_sum] at hre
    simp_rw [Complex.ofReal_re] at hre
    exact hre.symm
  let Dmat (i : Fin (2 * m)) : Mat (dMaj × dMaj) :=
    majoranaMat m i ⊗ₖ 1 - 1 ⊗ₖ (majoranaMat m i).map star
  let γpair (i : Fin (2 * m)) : Mat ((dMaj × dMaj) × dAux) :=
    (majoranaMat m i ⊗ₖ (majoranaMat m i).map star) ⊗ₖ 1
  have hD_avg : ∑ i : Fin (2 * m), ‖toEuclideanLin (Dmat i ⊗ₖ (1 : Mat dAux)) φ‖ ^ 2 ≤
      (2 * m : ℝ) * δ := by
    have hlin (x : Sph (2 * m)) : majoranaBasisVec m Qhat (x : EucR (2 * m)) ⊗ₖ 1 -
        1 ⊗ₖ (majoranaBasisVec m Qhat (x : EucR (2 * m))).map star = ∑ i : Fin (2 * m),
        (⟪(orthBasisVec Qhat i : EucR (2 * m)), (x : EucR (2 * m))⟫_ℝ : ℂ) • Dmat i := by
      rw [majoranaBasisVec_def, sum_smul_map_star, sum_kron', kron_sum', ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_kronecker, kronecker_smul, ← smul_sub]
    have hint_eq : (∫ x : Sph (2 * m), ‖toEuclideanLin ((majoranaBasisVec m Qhat
          (x : EucR (2 * m)) ⊗ₖ 1 - 1 ⊗ₖ (majoranaBasisVec m Qhat (x : EucR (2 * m))).map star)
        ⊗ₖ (1 : Mat dAux)) φ‖ ^ 2 ∂σM (2 * m)) = (1 / ((2 * m : ℕ) : ℝ)) *
        ∑ i : Fin (2 * m), ‖toEuclideanLin (Dmat i ⊗ₖ (1 : Mat dAux)) φ‖ ^ 2 := by
      simp_rw [← stateSeminormSq_reducedStateA φ _, hlin]
      exact stateSeminormSq_sphere_average_orthBasis (by omega) (reducedStateA φ) Qhat Dmat
    rw [hint_eq] at hcons; have h2m : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    exact_mod_cast (mul_le_mul_of_nonneg_left hcons h2m.le).trans_eq' (by field_simp [h2m.ne'])
  have hD_expand (i : Fin (2 * m)) : ‖toEuclideanLin (Dmat i ⊗ₖ (1 : Mat dAux)) φ‖ ^ 2 =
      2 - 2 * (⟪φ, toEuclideanLin (γpair i) φ⟫_ℂ).re := by
    let IA : Mat (dMaj × dMaj) := majoranaMat m i ⊗ₖ 1
    let IB : Mat (dMaj × dMaj) := 1 ⊗ₖ (majoranaMat m i).map star; let Iaux : Mat dAux := 1
    let u := toEuclideanLin (IA ⊗ₖ Iaux) φ; let u' := toEuclideanLin (IB ⊗ₖ Iaux) φ
    have hγi := herm_sq_u (majoranaMat_isHermitian m i) (majoranaMat_mul_self m i)
    have hu : ‖u‖ = 1 := (norm_eLin_isom' (isoU (u_kron (u_kron hγi
      (OneMemClass.one_mem _)) (OneMemClass.one_mem _))) φ).trans hφ
    have hu' : ‖u'‖ = 1 := (norm_eLin_isom' (isoU (u_kron (u_kron (OneMemClass.one_mem _)
      (map_star_mem_unitaryGroup_iff.mpr hγi)) (OneMemClass.one_mem _))) φ).trans hφ
    have hadj : ⟪u, u'⟫_ℂ = ⟪φ, toEuclideanLin (γpair i) φ⟫_ℂ := by
      have hH : (IA ⊗ₖ Iaux)ᴴ = IA ⊗ₖ Iaux := by
        simp [IA, Iaux, conjTranspose_kronecker, (majoranaMat_isHermitian m i).eq]
      rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        hH, ← eLin_mul']; congr 2; dsimp only [IA, IB, γpair]
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_one]
    rw [sub_kron' IA IB Iaux, map_sub, LinearMap.sub_apply, norm_sub_sq (𝕜 := ℂ), hu, hu', ← hadj]
    change 1 ^ 2 - 2 * (⟪u, u'⟫_ℂ).re + 1 ^ 2 = _; ring
  have hC_sum : ∑ i : Fin (2 * m), (⟪φ, toEuclideanLin (γpair i) φ⟫_ℂ).re = ∑ S : Finset
      (Fin (2 * m)), ((-1 : ℝ) ^ S.card * (2 * (m : ℝ) - 2 * (S.card : ℝ))) * ‖v S‖ ^ 2 := by
    have hterm (i : Fin (2 * m)) (T : Finset (Fin (2 * m))) :
        toEuclideanLin (γpair i) (tensorVec (e T) (v T)) = tensorVec (((c : ℂ)⁻¹) •
          vecMat (majoranaMat m i * majoranaSubsetMat m T * majoranaMat m i)) (v T) := by
      rw [toEuclideanLin_kronecker_tensorVec, toLpLin_one 2, LinearMap.id_apply,
        show e T = ((c : ℂ)⁻¹) • vecMat (majoranaSubsetMat m T) from rfl, map_smul,
        eLin_kron_vecMat, (majoranaMat_isHermitian m i).eq]
    have hsum_op : ∑ i : Fin (2 * m), toEuclideanLin (γpair i) φ = ∑ T : Finset (Fin (2 * m)),
        ((-1 : ℂ) ^ T.card * ((2 * m : ℂ) - 2 * (T.card : ℂ))) • tensorVec (e T) (v T) := by
      rw [hφ_eq]; dsimp only [w]; simp_rw [map_sum, hterm]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [show (∑ i : Fin (2 * m), tensorVec (((c : ℂ)⁻¹) • vecMat (majoranaMat m i *
          majoranaSubsetMat m T * majoranaMat m i)) (v T)) = tensorVec (((c : ℂ)⁻¹) • vecMat
          (∑ i : Fin (2 * m), majoranaMat m i * majoranaSubsetMat m T * majoranaMat m i)) (v T) by
        ext ⟨⟨x, y⟩, a⟩; simp [vecMat, Finset.sum_mul, Finset.mul_sum, Matrix.sum_apply],
        sum_majoranaMat_mul_majoranaSubsetMat_mul]; ext ⟨⟨x, y⟩, a⟩
      simp only [e, vecMat, tensorVec_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Matrix.smul_apply]; ring
    have hinner_c : (∑ i : Fin (2 * m), ⟪φ, toEuclideanLin (γpair i) φ⟫_ℂ) = ∑ S : Finset
        (Fin (2 * m)), ((-1 : ℂ) ^ S.card * ((2 * m : ℂ) - 2 * (S.card : ℂ))) *
          ((‖v S‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_sum, hsum_op, hφ_eq]; dsimp only [w]; rw [sum_inner]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single S (fun T _ hTS ↦ by
          rw [inner_smul_right, inner_tensorVec, orthonormal_iff_ite.mp he_orth S T,
            ite_eq_right_iff.mpr fun h ↦ absurd h hTS.symm]; simp)
          (fun hS ↦ (hS (Finset.mem_univ S)).elim),
        inner_smul_right, inner_tensorVec, orthonormal_iff_ite.mp he_orth S S,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul, inner_self_eq_norm_sq_to_K]
      push_cast; rfl
    have hre := congrArg Complex.re hinner_c; rw [Complex.re_sum, Complex.re_sum] at hre
    refine hre.trans (Finset.sum_congr rfl fun S _ ↦ ?_)
    rw [show ((-1 : ℂ) ^ S.card * ((2 * m : ℂ) - 2 * (S.card : ℂ))) =
        ((((-1 : ℝ) ^ S.card * (2 * (m : ℝ) - 2 * (S.card : ℝ))) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hspec : 4 * (1 - ‖v ∅‖ ^ 2) ≤
      ∑ i : Fin (2 * m), ‖toEuclideanLin (Dmat i ⊗ₖ (1 : Mat dAux)) φ‖ ^ 2 := by
    simp_rw [hD_expand, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hC_sum]
    have h4m : ((2 * m : ℕ) : ℝ) * 2 = ∑ S : Finset (Fin (2 * m)), (4 * (m : ℝ)) * ‖v S‖ ^ 2 := by
      rw [← Finset.mul_sum, hparseval, mul_one]; push_cast; ring
    have h4ne : 4 * (1 - ‖v ∅‖ ^ 2) =
        ∑ S : Finset (Fin (2 * m)), (if S = ∅ then (0 : ℝ) else 4) * ‖v S‖ ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅),
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_mul, zero_add,
        show ∑ S ∈ Finset.univ.erase ∅, (if S = ∅ then (0 : ℝ) else 4) * ‖v S‖ ^ 2 =
          4 * ∑ S ∈ Finset.univ.erase ∅, ‖v S‖ ^ 2 from by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S hS ↦ by
            simp [Finset.ne_of_mem_erase hS]]
      have hs := Finset.add_sum_erase Finset.univ (fun S ↦ ‖v S‖ ^ 2) (Finset.mem_univ ∅)
      linarith
    rw [h4m, Finset.mul_sum, ← Finset.sum_sub_distrib, h4ne]
    refine Finset.sum_le_sum fun S _ ↦ ?_
    rw [show 4 * (m : ℝ) * ‖v S‖ ^ 2 -
        2 * ((-1 : ℝ) ^ S.card * (2 * (m : ℝ) - 2 * (S.card : ℝ)) * ‖v S‖ ^ 2) =
        (4 * (m : ℝ) - 2 * ((-1 : ℝ) ^ S.card * (2 * (m : ℝ) - 2 * (S.card : ℝ)))) * ‖v S‖ ^ 2
      by ring]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hS : S = ∅; · subst hS; simp; linarith
    · simp only [hS, ↓reduceIte]
      have hpos : (1 : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      have hle : S.card ≤ 2 * m := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      rcases Nat.even_or_odd S.card with hev | hod
      · rw [hev.neg_one_pow]; linarith
      · rw [hod.neg_one_pow]
        have hltR : (S.card : ℝ) + 1 ≤ 2 * (m : ℝ) := by
          have : S.card ≠ 2 * m := fun h ↦ (Nat.not_odd_iff_even.mpr (even_two_mul m)) (h ▸ hod)
          exact_mod_cast (by omega : S.card + 1 ≤ 2 * m)
        linarith
  let r : ℝ := ‖v ∅‖
  let aux : EucC dAux := if 0 < r then (r⁻¹ : ℂ) • v ∅ else EuclideanSpace.single a₀ 1
  have haux_norm : ‖aux‖ = 1 := by
    dsimp only [aux]; split_ifs with hr
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le,
        inv_mul_cancel₀ hr.ne']
    · simp
  have hre_inner : (⟪φ, tensorVec (maxEntangledState m) aux⟫_ℂ).re = r := by
    rw [← he_empty, hφ_eq, ← Complex.conj_re, inner_conj_symm]
    change (⟪tensorVec (e ∅) aux, w⟫_ℂ).re = _
    rw [hinner_tv (fun _ ↦ aux) ∅]; dsimp only [aux]; split_ifs with hr
    · rw [inner_smul_left, show ⟪v ∅, v ∅⟫_ℂ = ((‖v ∅‖ ^ 2 : ℝ) : ℂ) by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl, map_inv₀, Complex.conj_ofReal,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp only [r]; rw [sq, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    · simp [r, norm_eq_zero.mp (le_antisymm (not_lt.mp hr) (norm_nonneg _))]
  have hdist_sq : ‖φ - tensorVec (maxEntangledState m) aux‖ ^ 2 ≤ (2 * m : ℝ) * δ / 2 := by
    have hr_le : r ≤ 1 := by
      have : r ^ 2 ≤ 1 := hparseval ▸ Finset.single_le_sum (fun S _ ↦ sq_nonneg ‖v S‖)
        (Finset.mem_univ ∅)
      nlinarith [norm_nonneg (v ∅)]
    rw [norm_sub_sq (𝕜 := ℂ), hφ, norm_tensorVec, norm_maxEntangledState, haux_norm, one_mul]
    change 1 ^ 2 - 2 * (⟪φ, tensorVec (maxEntangledState m) aux⟫_ℂ).re + 1 ^ 2 ≤ _
    rw [hre_inner]
    nlinarith [norm_nonneg (v ∅), show 1 - ‖v ∅‖ ^ 2 ≤ (2 * m : ℝ) * δ / 4 by linarith]
  exact ⟨aux, haux_norm, Real.le_sqrt_of_sq_le hdist_sq⟩

end MajoranaBasisAndExtraction

end Papers.arxiv_2610_06755
