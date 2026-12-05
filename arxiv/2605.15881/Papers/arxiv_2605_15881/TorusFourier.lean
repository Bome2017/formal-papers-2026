module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeang Makara, Yusuke Tanaka, Takashi
   Matsubara, Takaharu Yaguchi, "Symplectic Neural Operators for Learning Infinite Dimensional
   Hamiltonian Systems", arXiv:2605.15881 (v1), https://arxiv.org/abs/2605.15881v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import TauCeti.Analysis.Fourier.Monomial

/-!
# Vector-Valued Fourier Transform on the $n$-Torus

This module develops the Hilbert-space Fourier analysis on the $n$-dimensional unit torus
$\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$ (`UnitAddTorus (Fin n)`) equipped with the normalized
Haar probability measure `volume`, formalized under standard Lean axioms.

Working on the Euclidean-valued Hilbert spaces $L^2(\mathbb{T}^n; \mathbb{C}^m)$
(`TorusL2Complex n m`), $\ell^2(\mathbb{Z}^n; \mathbb{C}^m)$ (`FreqL2Complex n m`), and
$L^2(\mathbb{T}^n; \mathbb{R}^m)$ (`TorusL2Real n m`), we establish:

1. **Unitarity of the vector-valued Fourier transform**: the complex linear isometric equivalence
   `torusVectorFourier` from $L^2(\mathbb{T}^n; \mathbb{C}^m)$ onto
   $\ell^2(\mathbb{Z}^n; \mathbb{C}^m)$, its Bochner and componentwise integral representations
   $(\mathcal{F} v)(k) = \int_{\mathbb{T}^n} v(x) e^{-2\pi i k \cdot x}\,\mathrm{d}x$, Parseval
   inner-product and Plancherel norm identities, unconditionally $L^2$-convergent Fourier series
   inversion over `torusVectorModeLp`, and the Hilbert-adjoint identity
   $\mathcal{F}^{-1} = \mathcal{F}^*$ (`adjoint_torusVectorFourier`).
2. **Real cosine Fourier mode analysis and synthesis**: continuous linear extraction
   `realCosModeCoeffCLM` of real cosine Fourier coefficients on $L^2(\mathbb{T}^n; \mathbb{R}^d)$,
   continuous mode synthesis `realCosModeSynthCLM` into $C(\mathbb{T}^n; \mathbb{R}^m)$, norm
   bounds, constant-function mode evaluation, and $L^2$ inner-product duality between mode
   synthesis and coefficient extraction.

## Main declarations

* `Papers.arxiv_2605_15881.TorusL2Complex`, `Papers.arxiv_2605_15881.FreqL2Complex`,
  `Papers.arxiv_2605_15881.TorusL2Real`: complex and real Euclidean-valued $L^2(\mathbb{T}^n)$
  and $\ell^2(\mathbb{Z}^n)$ Hilbert spaces.
* `Papers.arxiv_2605_15881.torusVectorModeLp`, `Papers.arxiv_2605_15881.torusVectorFourier`,
  `Papers.arxiv_2605_15881.torusVectorFourier_apply`,
  `Papers.arxiv_2605_15881.torusVectorFourier_apply_eq_integral`,
  `Papers.arxiv_2605_15881.torusVectorFourier_apply_ofLp`,
  `Papers.arxiv_2605_15881.inner_torusVectorFourier`,
  `Papers.arxiv_2605_15881.norm_torusVectorFourier`,
  `Papers.arxiv_2605_15881.hasSum_torusVectorFourier_symm`,
  `Papers.arxiv_2605_15881.hasSum_torusVectorFourier`,
  `Papers.arxiv_2605_15881.adjoint_torusVectorFourier`,
  `Papers.arxiv_2605_15881.adjoint_torusVectorFourier_symm`:
  unitary vector-valued Fourier transform, integral formulas, $L^2$ Fourier series inversion, and
  $\mathcal{F}^{-1} = \mathcal{F}^*$.
* `Papers.arxiv_2605_15881.realCosModeCoeffCLM`,
  `Papers.arxiv_2605_15881.realCosModeSynthCLM`,
  `Papers.arxiv_2605_15881.inner_toLp_realCosModeSynthCLM_left`,
  `Papers.arxiv_2605_15881.realCosModeCoeffCLM_const`:
  real cosine Fourier mode coefficient functionals and synthesis operators on $L^2(\mathbb{T}^n)$.

## Source correspondence

* `arXiv:2605.15881v1`, Section 4.2 (`\subsection{Self-adjoint Fourier Neural Operators}`),
  `\label{uf}` (statement in `template.tex` lines 643–659; proof in lines 1153–1222):
  `Papers.arxiv_2605_15881.torusVectorModeLp`,
  `Papers.arxiv_2605_15881.torusVectorFourier`,
  `Papers.arxiv_2605_15881.torusVectorFourier_apply`,
  `Papers.arxiv_2605_15881.torusVectorFourier_apply_eq_integral`,
  `Papers.arxiv_2605_15881.torusVectorFourier_apply_ofLp`,
  `Papers.arxiv_2605_15881.inner_torusVectorFourier`,
  `Papers.arxiv_2605_15881.norm_torusVectorFourier`,
  `Papers.arxiv_2605_15881.torusVectorFourier_symm_apply_apply`,
  `Papers.arxiv_2605_15881.torusVectorFourier_apply_symm_apply`,
  `Papers.arxiv_2605_15881.hasSum_torusVectorFourier_symm`,
  `Papers.arxiv_2605_15881.hasSum_torusVectorFourier`,
  `Papers.arxiv_2605_15881.adjoint_torusVectorFourier`,
  `Papers.arxiv_2605_15881.adjoint_torusVectorFourier_symm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_15881

open UnitAddTorus MeasureTheory Complex Filter
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Euclidean-Valued Torus $L^2$ and Frequency $\ell^2$ Spaces -/

/-- Complex Euclidean-valued square-integrable functions $L^2(\mathbb{T}^n; \mathbb{C}^m)$ on the
$n$-torus `UnitAddTorus (Fin n)` with the normalized Haar probability measure `volume`. -/
abbrev TorusL2Complex (n m : ℕ) :=
  Lp (EuclideanSpace ℂ (Fin m)) 2 (volume : Measure (UnitAddTorus (Fin n)))

/-- Complex Euclidean-valued square-summable frequency sequences
$\ell^2(\mathbb{Z}^n; \mathbb{C}^m)$ indexed by `Fin n → ℤ`. -/
abbrev FreqL2Complex (n m : ℕ) :=
  lp (fun _ : Fin n → ℤ ↦ EuclideanSpace ℂ (Fin m)) 2

/-- Real Euclidean-valued square-integrable functions $L^2(\mathbb{T}^n; \mathbb{R}^m)$ on the
$n$-torus `UnitAddTorus (Fin n)` with the normalized Haar probability measure `volume`. -/
abbrev TorusL2Real (n m : ℕ) :=
  Lp (EuclideanSpace ℝ (Fin m)) 2 (volume : Measure (UnitAddTorus (Fin n)))

/-! ### 2. Unitarity of the Vector-Valued Fourier Transform on $\mathbb{T}^n$ -/

section VectorFourier

private def lpCastMeasure {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℂ E] {μ₁ μ₂ : Measure α} (h : μ₁ = μ₂) :
    Lp E 2 μ₁ ≃ₗᵢ[ℂ] Lp E 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp E 2 μ₁)

private lemma mFourierCoeff_lpCastMeasure {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (k : d → ℤ) :
    mFourierCoeff (lpCastMeasure h f) k = mFourierCoeff f k := by
  subst h; rfl

private lemma eq_zero_of_mFourierCoeff_eq_zero {n : ℕ}
    {f : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))}
    (hf : ∀ k : Fin n → ℤ, mFourierCoeff f k = 0) : f = 0 := by
  let hvol := TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin n)
  apply (lpCastMeasure hvol).injective
  apply (mFourierBasis (d := Fin n)).repr.injective
  ext k
  rw [map_zero, map_zero, lp.coeFn_zero, Pi.zero_apply, mFourierBasis_repr,
    mFourierCoeff_lpCastMeasure, hf k]

private lemma integral_mFourier_eq_ite {n : ℕ} (k : Fin n → ℤ) :
    ∫ x : UnitAddTorus (Fin n), mFourier k x = if k = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin n))) 0 k
  simp only [ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply, map_one,
    mul_one, eq_comm (a := (0 : Fin n → ℤ))] at h
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← h]
  rfl

private lemma integrable_mFourier_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (v : Lp E 2 (volume : Measure (UnitAddTorus (Fin n)))) (k : Fin n → ℤ) :
    Integrable (fun x : UnitAddTorus (Fin n) ↦ mFourier k x • v x) :=
  ((Lp.memLp v).integrable one_le_two).bdd_smul 1
    (mFourier k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ (norm_mFourier_apply k x).le)

/-- Single vector-valued Fourier mode $x \mapsto e^{2\pi i k \cdot x} c$ viewed as an element of
$L^2(\mathbb{T}^n; \mathbb{C}^m)$. -/
def torusVectorModeLp (n m : ℕ) (k : Fin n → ℤ) (c : EuclideanSpace ℂ (Fin m)) :
    TorusL2Complex n m :=
  ContinuousMap.toLp (E := EuclideanSpace ℂ (Fin m)) 2 volume ℂ
    ⟨fun x ↦ mFourier k x • c, (mFourier k).continuous.smul continuous_const⟩

/-- Definitional unfolding of `torusVectorModeLp`. -/
theorem torusVectorModeLp_def (n m : ℕ) (k : Fin n → ℤ) (c : EuclideanSpace ℂ (Fin m)) :
    torusVectorModeLp n m k c =
      ContinuousMap.toLp (E := EuclideanSpace ℂ (Fin m)) 2 volume ℂ
        ⟨fun x ↦ mFourier k x • c, (mFourier k).continuous.smul continuous_const⟩ := by
  rfl

/-- Almost-everywhere evaluation of `torusVectorModeLp`. -/
theorem coeFn_torusVectorModeLp (n m : ℕ) (k : Fin n → ℤ) (c : EuclideanSpace ℂ (Fin m)) :
    (torusVectorModeLp n m k c : UnitAddTorus (Fin n) → EuclideanSpace ℂ (Fin m)) =ᵐ[volume]
      fun x ↦ mFourier k x • c :=
  ContinuousMap.coeFn_toLp volume
    ⟨fun x ↦ mFourier k x • c, (mFourier k).continuous.smul continuous_const⟩

/-- The $L^2$ inner product of the Fourier mode `torusVectorModeLp n m k c` against
`v : TorusL2Complex n m` equals the Euclidean inner product `⟪c, mFourierCoeff v k⟫_ℂ`. -/
theorem inner_torusVectorModeLp_left {n m : ℕ} (k : Fin n → ℤ) (c : EuclideanSpace ℂ (Fin m))
    (v : TorusL2Complex n m) :
    ⟪torusVectorModeLp n m k c, v⟫_ℂ = ⟪c, mFourierCoeff v k⟫_ℂ := by
  rw [L2.inner_def, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    ← integral_inner (integrable_mFourier_smul v (-k))]
  refine integral_congr_ae ((coeFn_torusVectorModeLp n m k c).mono fun x hx ↦ ?_)
  dsimp only at hx ⊢
  rw [hx, inner_smul_left, inner_smul_right, ← mFourier_neg]

/-- Fourier coefficients of a single vector-valued Fourier mode `torusVectorModeLp`: equal to `c`
at frequency `k` and `0` at all other frequencies. -/
theorem mFourierCoeff_torusVectorModeLp {n m : ℕ} (k₁ k₂ : Fin n → ℤ)
    (c : EuclideanSpace ℂ (Fin m)) :
    mFourierCoeff (torusVectorModeLp n m k₁ c) k₂ = if k₁ = k₂ then c else 0 := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hae : (fun x : UnitAddTorus (Fin n) ↦ mFourier (-k₂) x • torusVectorModeLp n m k₁ c x)
      =ᵐ[volume] fun x ↦ mFourier (-k₂ + k₁) x • c :=
    (coeFn_torusVectorModeLp n m k₁ c).mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx, smul_smul, ← mFourier_add]
  rw [integral_congr_ae hae, integral_smul_const, integral_mFourier_eq_ite]
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · have hne : -k₂ + k₁ ≠ 0 := by
      intro h0
      exact hk (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h0))
    simp [hk, hne]

private lemma inner_torusVectorModeLp_self {n m : ℕ} (k₁ k₂ : Fin n → ℤ)
    (c₁ c₂ : EuclideanSpace ℂ (Fin m)) :
    ⟪torusVectorModeLp n m k₁ c₁, torusVectorModeLp n m k₂ c₂⟫_ℂ =
      if k₁ = k₂ then ⟪c₁, c₂⟫_ℂ else 0 := by
  rw [inner_torusVectorModeLp_left, mFourierCoeff_torusVectorModeLp]
  by_cases hk : k₁ = k₂
  · subst hk; simp
  · have hk' : k₂ ≠ k₁ := Ne.symm hk
    simp [hk, hk']

private def torusVectorModeLI (n m : ℕ) (k : Fin n → ℤ) :
    EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] TorusL2Complex n m where
  toFun := torusVectorModeLp n m k
  map_add' c₁ c₂ := by
    rw [torusVectorModeLp, torusVectorModeLp, torusVectorModeLp, ← map_add]
    congr 1
    apply ContinuousMap.ext
    intro x
    exact smul_add (mFourier k x) c₁ c₂
  map_smul' r c := by
    rw [RingHom.id_apply, torusVectorModeLp, torusVectorModeLp, ← map_smul]
    congr 1
    apply ContinuousMap.ext
    intro x
    exact smul_comm (mFourier k x) r c
  norm_map' c := by
    change ‖torusVectorModeLp n m k c‖ = ‖c‖
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
      inner_torusVectorModeLp_self]
    simp

/-- The $L^2$ norm of a single vector-valued Fourier mode `torusVectorModeLp n m k c` equals the
Euclidean norm `‖c‖`. -/
@[simp, grind =]
theorem norm_torusVectorModeLp (n m : ℕ) (k : Fin n → ℤ) (c : EuclideanSpace ℂ (Fin m)) :
    ‖torusVectorModeLp n m k c‖ = ‖c‖ :=
  (torusVectorModeLI n m k).norm_map c

private lemma orthogonalFamily_torusVectorModeLI (n m : ℕ) :
    OrthogonalFamily ℂ (fun _ : Fin n → ℤ ↦ EuclideanSpace ℂ (Fin m))
      (torusVectorModeLI n m) := by
  intro k₁ k₂ hk c₁ c₂
  change ⟪torusVectorModeLp n m k₁ c₁, torusVectorModeLp n m k₂ c₂⟫_ℂ = 0
  simp [inner_torusVectorModeLp_self, hk]

private lemma mFourierCoeff_ofLp {n m : ℕ} (v : TorusL2Complex n m) (k : Fin n → ℤ)
    (j : Fin m) :
    (mFourierCoeff v k).ofLp j =
      mFourierCoeff
        ((EuclideanSpace.proj j : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).compLpL 2 volume v) k := by
  let p : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ := EuclideanSpace.proj j
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  have hcomm := p.integral_comp_comm (integrable_mFourier_smul v (-k))
  change ∫ x, ((mFourier (-k) x • v x).ofLp j) =
    (∫ x, mFourier (-k) x • v x).ofLp j at hcomm
  rw [← hcomm]
  refine integral_congr_ae ((p.coeFn_compLpL v).mono fun x hx ↦ ?_)
  have hx' : (p.compLpL 2 volume v) x = (v x).ofLp j := hx
  change (mFourier (-k) x • v x).ofLp j = mFourier (-k) x • (p.compLpL 2 volume v) x
  rw [hx']
  rfl

private lemma isHilbertSum_torusVectorModeLI (n m : ℕ) :
    IsHilbertSum ℂ (fun _ : Fin n → ℤ ↦ EuclideanSpace ℂ (Fin m))
      (torusVectorModeLI n m) := by
  refine IsHilbertSum.mk (orthogonalFamily_torusVectorModeLI n m) ?_
  suffices h : (⨆ k : Fin n → ℤ,
      LinearMap.range (torusVectorModeLI n m k).toLinearMap).topologicalClosure = ⊤ by
    exact h.ge
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure]
  refine eq_bot_iff.mpr fun v hv ↦ ?_
  rw [Submodule.mem_bot]
  have hcoeff (k : Fin n → ℤ) : mFourierCoeff v k = 0 := by
    refine ext_inner_left ℂ fun c ↦ ?_
    rw [inner_zero_right, ← inner_torusVectorModeLp_left]
    have hmem : torusVectorModeLI n m k c ∈
        ⨆ k' : Fin n → ℤ, LinearMap.range (torusVectorModeLI n m k').toLinearMap :=
      Submodule.mem_iSup_of_mem k (LinearMap.mem_range_self _ c)
    exact (Submodule.mem_orthogonal _ v).mp hv _ hmem
  have hcoord (j : Fin m) :
      (EuclideanSpace.proj j : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ).compLpL 2 volume v = 0 := by
    refine eq_zero_of_mFourierCoeff_eq_zero fun k ↦ ?_
    rw [← mFourierCoeff_ofLp, hcoeff k]
    rfl
  ext1
  have hae : ∀ j : Fin m, ∀ᵐ x : UnitAddTorus (Fin n), (v x).ofLp j = 0 := fun j ↦ by
    let p : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ := EuclideanSpace.proj j
    filter_upwards [p.coeFn_compLpL v,
      hcoord j ▸ Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin n)))] with x hx₁ hx₂
    exact hx₁.symm.trans hx₂
  filter_upwards [ae_all_iff.mpr hae,
    Lp.coeFn_zero (EuclideanSpace ℂ (Fin m)) 2 (volume : Measure (UnitAddTorus (Fin n)))]
    with x hx h0
  rw [h0, Pi.zero_apply]
  ext j
  exact hx j

/-- **Unitary vector-valued Fourier transform** on the $n$-torus: the complex linear isometric
equivalence $\mathcal{F} : L^2(\mathbb{T}^n; \mathbb{C}^m) \simeq_{\ell i}
\ell^2(\mathbb{Z}^n; \mathbb{C}^m)$ sending $v$ to its sequence of multivariate Fourier
coefficients $k \mapsto \int_{\mathbb{T}^n} e^{-2\pi i k \cdot x} v(x)\,\mathrm{d}x$. -/
def torusVectorFourier (n m : ℕ) : TorusL2Complex n m ≃ₗᵢ[ℂ] FreqL2Complex n m :=
  (isHilbertSum_torusVectorModeLI n m).linearIsometryEquiv

/-- Evaluation of `torusVectorFourier` at frequency `k` equals `mFourierCoeff v k`. -/
@[simp, grind =]
theorem torusVectorFourier_apply {n m : ℕ} (v : TorusL2Complex n m) (k : Fin n → ℤ) :
    torusVectorFourier n m v k = mFourierCoeff v k := by
  classical
  refine ext_inner_left ℂ fun c ↦ ?_
  calc
    ⟪c, torusVectorFourier n m v k⟫_ℂ
        = ⟪lp.single 2 k c, torusVectorFourier n m v⟫_ℂ :=
          (lp.inner_single_left k c (torusVectorFourier n m v)).symm
    _ = ⟪(torusVectorFourier n m).symm (lp.single 2 k c), v⟫_ℂ := by
          rw [← (torusVectorFourier n m).inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪torusVectorModeLp n m k c, v⟫_ℂ := by
          rw [torusVectorFourier, IsHilbertSum.linearIsometryEquiv_symm_apply_single]
          rfl
    _ = ⟪c, mFourierCoeff v k⟫_ℂ := inner_torusVectorModeLp_left k c v

/-- Bochner integral representation of the vector-valued Fourier transform on $\mathbb{T}^n$:
$(\mathcal{F} v)(k) = \int_{\mathbb{T}^n} e^{-2\pi i k \cdot x} v(x)\,\mathrm{d}x$. -/
theorem torusVectorFourier_apply_eq_integral {n m : ℕ} (v : TorusL2Complex n m)
    (k : Fin n → ℤ) :
    torusVectorFourier n m v k = ∫ x : UnitAddTorus (Fin n), mFourier (-k) x • v x := by
  rw [torusVectorFourier_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]

/-- Componentwise integral representation of the vector-valued Fourier transform on
$\mathbb{T}^n$: for each coordinate $j \in \{0, \dots, m-1\}$,
$((\mathcal{F} v)(k))_j = \int_{\mathbb{T}^n} e^{-2\pi i k \cdot x} v_j(x)\,\mathrm{d}x$. -/
theorem torusVectorFourier_apply_ofLp {n m : ℕ} (v : TorusL2Complex n m) (k : Fin n → ℤ)
    (j : Fin m) :
    (torusVectorFourier n m v k).ofLp j =
      ∫ x : UnitAddTorus (Fin n), mFourier (-k) x * (v x).ofLp j := by
  let p : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ := EuclideanSpace.proj j
  rw [torusVectorFourier_apply_eq_integral]
  have hcomm := p.integral_comp_comm (integrable_mFourier_smul v (-k))
  change ∫ x, ((mFourier (-k) x • v x).ofLp j) =
    (∫ x, mFourier (-k) x • v x).ofLp j at hcomm
  rw [← hcomm]
  rfl

/-- **Parseval inner-product identity** for `torusVectorFourier`: $\mathcal{F}$ preserves the
complex Hilbert inner product. -/
theorem inner_torusVectorFourier {n m : ℕ} (v w : TorusL2Complex n m) :
    ⟪torusVectorFourier n m v, torusVectorFourier n m w⟫_ℂ = ⟪v, w⟫_ℂ :=
  (torusVectorFourier n m).inner_map_map v w

/-- **Plancherel norm identity** for `torusVectorFourier`: $\mathcal{F}$ preserves Hilbert
norms. -/
theorem norm_torusVectorFourier {n m : ℕ} (v : TorusL2Complex n m) :
    ‖torusVectorFourier n m v‖ = ‖v‖ :=
  (torusVectorFourier n m).norm_map v

/-- Left-inverse identity $\mathcal{F}^{-1}(\mathcal{F} v) = v$ on
$L^2(\mathbb{T}^n; \mathbb{C}^m)$. -/
theorem torusVectorFourier_symm_apply_apply {n m : ℕ} (v : TorusL2Complex n m) :
    (torusVectorFourier n m).symm (torusVectorFourier n m v) = v :=
  (torusVectorFourier n m).symm_apply_apply v

/-- Right-inverse identity $\mathcal{F}(\mathcal{F}^{-1} \hat v) = \hat v$ on
$\ell^2(\mathbb{Z}^n; \mathbb{C}^m)$. -/
theorem torusVectorFourier_apply_symm_apply {n m : ℕ} (vh : FreqL2Complex n m) :
    torusVectorFourier n m ((torusVectorFourier n m).symm vh) = vh :=
  (torusVectorFourier n m).apply_symm_apply vh

/-- **$L^2$ Fourier series inversion** on $\mathbb{T}^n$: for every
$\hat v \in \ell^2(\mathbb{Z}^n; \mathbb{C}^m)$, the Fourier series
$\sum_{k \in \mathbb{Z}^n} \hat v(k) e^{2\pi i k \cdot x}$ converges unconditionally in
$L^2(\mathbb{T}^n; \mathbb{C}^m)$ to $\mathcal{F}^{-1} \hat v$. -/
theorem hasSum_torusVectorFourier_symm {n m : ℕ} (vh : FreqL2Complex n m) :
    HasSum (fun k : Fin n → ℤ ↦ torusVectorModeLp n m k (vh k))
      ((torusVectorFourier n m).symm vh) :=
  (isHilbertSum_torusVectorModeLI n m).hasSum_linearIsometryEquiv_symm vh

/-- **$L^2$ Fourier series expansion** on $\mathbb{T}^n$: every
$v \in L^2(\mathbb{T}^n; \mathbb{C}^m)$ is the $L^2$-convergent sum of its vector-valued Fourier
modes $(\mathcal{F} v)(k) e^{2\pi i k \cdot x}$. -/
theorem hasSum_torusVectorFourier {n m : ℕ} (v : TorusL2Complex n m) :
    HasSum (fun k : Fin n → ℤ ↦ torusVectorModeLp n m k (torusVectorFourier n m v k)) v := by
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    hasSum_torusVectorFourier_symm (torusVectorFourier n m v)

/-- **Unitarity adjoint identity $\mathcal{F}^* = \mathcal{F}^{-1}$**: the Hilbert adjoint of the
bounded linear Fourier transform `torusVectorFourier n m` equals its inverse. -/
theorem adjoint_torusVectorFourier (n m : ℕ) :
    ContinuousLinearMap.adjoint
        (torusVectorFourier n m).toContinuousLinearEquiv.toContinuousLinearMap =
      (torusVectorFourier n m).symm.toContinuousLinearEquiv.toContinuousLinearMap := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro vh v
  change ⟪(torusVectorFourier n m).symm vh, v⟫_ℂ = ⟪vh, torusVectorFourier n m v⟫_ℂ
  calc
    ⟪(torusVectorFourier n m).symm vh, v⟫_ℂ
        = ⟪torusVectorFourier n m ((torusVectorFourier n m).symm vh),
            torusVectorFourier n m v⟫_ℂ := (inner_torusVectorFourier _ _).symm
    _ = ⟪vh, torusVectorFourier n m v⟫_ℂ := by rw [LinearIsometryEquiv.apply_symm_apply]

/-- The Hilbert adjoint of the inverse Fourier transform $\mathcal{F}^{-1}$ equals
$\mathcal{F}$. -/
theorem adjoint_torusVectorFourier_symm (n m : ℕ) :
    ContinuousLinearMap.adjoint
        (torusVectorFourier n m).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      (torusVectorFourier n m).toContinuousLinearEquiv.toContinuousLinearMap := by
  rw [← adjoint_torusVectorFourier, ContinuousLinearMap.adjoint_adjoint]

end VectorFourier

/-! ### 3. Real Cosine Fourier Modes on $L^2(\mathbb{T}^n; \mathbb{R}^d)$ -/

section RealCosineModes

private lemma integral_norm_le_l2_norm {n d : ℕ} (u : TorusL2Real n d) :
    ∫ x : UnitAddTorus (Fin n), ‖u x‖ ≤ ‖u‖ := by
  have hmem : MemLp (fun x : UnitAddTorus (Fin n) ↦ ‖u x‖) 2 volume := (Lp.memLp u).norm
  let c1 : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
    Lp.const 2 (volume : Measure (UnitAddTorus (Fin n))) (1 : ℝ)
  have hc1_norm : ‖c1‖ = 1 := by
    simpa [c1, MeasureTheory.probReal_univ] using
      Lp.norm_const' (μ := (volume : Measure (UnitAddTorus (Fin n))))
        (p := 2) (c := (1 : ℝ)) (by norm_num) (by norm_num)
  have hu_norm : ‖hmem.toLp (fun x ↦ ‖u x‖)‖ = ‖u‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_norm u (Lp.aestronglyMeasurable u)
  have hinner : ⟪c1, hmem.toLp (fun x ↦ ‖u x‖)⟫_ℝ = ∫ x : UnitAddTorus (Fin n), ‖u x‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 (volume : Measure (UnitAddTorus (Fin n))) (1 : ℝ),
      hmem.coeFn_toLp] with x hx1 hx2
    change ⟪c1 x, (hmem.toLp _) x⟫_ℝ = ‖u x‖
    rw [hx1, hx2, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]
  calc
    ∫ x : UnitAddTorus (Fin n), ‖u x‖ = ⟪c1, hmem.toLp (fun x ↦ ‖u x‖)⟫_ℝ := hinner.symm
    _ ≤ ‖c1‖ * ‖hmem.toLp (fun x ↦ ‖u x‖)‖ := real_inner_le_norm _ _
    _ = ‖u‖ := by rw [hc1_norm, hu_norm, one_mul]

private lemma integrable_re_mFourier_smul_real {n d : ℕ} (u : TorusL2Real n d) (k : Fin n → ℤ) :
    Integrable (fun x : UnitAddTorus (Fin n) ↦ (mFourier k x).re • u x) :=
  ((Lp.memLp u).integrable one_le_two).bdd_smul 1
    (Complex.continuous_re.comp (mFourier k).continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm (mFourier k x)).trans (norm_mFourier_apply k x).le)

private lemma norm_integral_re_mFourier_smul_le {n d : ℕ} (k : Fin n → ℤ)
    (u : TorusL2Real n d) :
    ‖∫ x : UnitAddTorus (Fin n), (mFourier (-k) x).re • u x‖ ≤ ‖u‖ := by
  calc
    ‖∫ x : UnitAddTorus (Fin n), (mFourier (-k) x).re • u x‖
        ≤ ∫ x : UnitAddTorus (Fin n), ‖(mFourier (-k) x).re • u x‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ x : UnitAddTorus (Fin n), ‖u x‖ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((Lp.memLp u).norm.integrable one_le_two) (Filter.Eventually.of_forall fun x ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _)
            ((Complex.abs_re_le_norm _).trans (norm_mFourier_apply (-k) x).le)
    _ ≤ ‖u‖ := integral_norm_le_l2_norm u

/-- Continuous real-linear functional extracting the $k$-th cosine Fourier mode
$\int_{\mathbb{T}^n} \mathrm{Re}(e^{-2\pi i k \cdot x}) u(x)\,\mathrm{d}x$ of
$u \in L^2(\mathbb{T}^n; \mathbb{R}^d)$. -/
def realCosModeCoeffCLM (n d : ℕ) (k : Fin n → ℤ) :
    TorusL2Real n d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x : UnitAddTorus (Fin n), (mFourier (-k) x).re • u x
      map_add' := fun u v ↦ by
        have hae : (fun x : UnitAddTorus (Fin n) ↦ (mFourier (-k) x).re • (u + v) x) =ᵐ[volume]
            fun x ↦ (mFourier (-k) x).re • u x + (mFourier (-k) x).re • v x :=
          (Lp.coeFn_add u v).mono fun x hx ↦ by
            dsimp only
            rw [hx, Pi.add_apply, smul_add]
        rw [integral_congr_ae hae,
          integral_add (integrable_re_mFourier_smul_real u (-k))
            (integrable_re_mFourier_smul_real v (-k))]
      map_smul' := fun r u ↦ by
        have hae : (fun x : UnitAddTorus (Fin n) ↦ (mFourier (-k) x).re • (r • u) x) =ᵐ[volume]
            fun x ↦ r • ((mFourier (-k) x).re • u x) :=
          (Lp.coeFn_smul r u).mono fun x hx ↦ by
            dsimp only
            rw [hx, Pi.smul_apply, smul_comm ((mFourier (-k) x).re) r (u x)]
        rw [RingHom.id_apply, integral_congr_ae hae, integral_smul] }
    1 fun u ↦ by
      rw [one_mul]
      exact norm_integral_re_mFourier_smul_le k u

/-- Evaluation of `realCosModeCoeffCLM` as a Bochner integral over `UnitAddTorus (Fin n)`. -/
@[simp, grind =]
theorem realCosModeCoeffCLM_apply {n d : ℕ} (k : Fin n → ℤ) (u : TorusL2Real n d) :
    realCosModeCoeffCLM n d k u = ∫ x : UnitAddTorus (Fin n), (mFourier (-k) x).re • u x := by
  rfl

/-- Norm bound `‖realCosModeCoeffCLM n d k u‖ ≤ ‖u‖` on $L^2(\mathbb{T}^n; \mathbb{R}^d)$. -/
theorem norm_realCosModeCoeffCLM_apply_le {n d : ℕ} (k : Fin n → ℤ) (u : TorusL2Real n d) :
    ‖realCosModeCoeffCLM n d k u‖ ≤ ‖u‖ := by
  rw [realCosModeCoeffCLM_apply]
  exact norm_integral_re_mFourier_smul_le k u

/-- Cosine Fourier mode coefficient of a constant function `Lp.const 2 volume c` on
`UnitAddTorus (Fin n)`: equal to `c` at frequency `0` and `0` at all nonzero frequencies. -/
theorem realCosModeCoeffCLM_const {n d : ℕ} (k : Fin n → ℤ) (c : EuclideanSpace ℝ (Fin d)) :
    realCosModeCoeffCLM n d k (Lp.const 2 (volume : Measure (UnitAddTorus (Fin n))) c) =
      if k = 0 then c else 0 := by
  rw [realCosModeCoeffCLM_apply]
  have hae : (fun x : UnitAddTorus (Fin n) ↦
        (mFourier (-k) x).re • Lp.const 2 (volume : Measure (UnitAddTorus (Fin n))) c x)
      =ᵐ[volume] fun x ↦ (mFourier (-k) x).re • c :=
    (Lp.coeFn_const 2 (volume : Measure (UnitAddTorus (Fin n))) c).mono fun x hx ↦ by
      change (mFourier (-k) x).re • (Lp.const 2 volume c) x = _
      rw [hx, Function.const_apply]
  rw [integral_congr_ae hae, integral_smul_const]
  have hcomm := Complex.reCLM.integral_comp_comm
    ((mFourier (-k)).continuous.integrable_of_hasCompactSupport
      (μ := volume) (.of_compactSpace _))
  change ∫ x, (mFourier (-k) x).re = (∫ x, mFourier (-k) x).re at hcomm
  rw [hcomm, integral_mFourier_eq_ite]
  by_cases hk : k = 0
  · subst hk; simp
  · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
    simp [hk, hnk]

/-- Continuous real-linear synthesis map sending a coefficient vector $c \in \mathbb{R}^m$ to the
continuous cosine mode $x \mapsto \mathrm{Re}(e^{2\pi i k \cdot x}) c$ on $\mathbb{T}^n$. -/
def realCosModeSynthCLM {n m : ℕ} (k : Fin n → ℤ) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] C(UnitAddTorus (Fin n), EuclideanSpace ℝ (Fin m)) :=
  LinearMap.mkContinuous
    { toFun := fun c ↦
        ⟨fun x ↦ (mFourier k x).re • c,
          (Complex.continuous_re.comp (mFourier k).continuous).smul continuous_const⟩
      map_add' := fun c₁ c₂ ↦ by ext x; simp [smul_add]
      map_smul' := fun r c ↦ by ext x; simp [smul_comm ((mFourier k x).re) r c] }
    1 fun c ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg c)).mpr fun x ↦ ?_
      change ‖(mFourier k x).re • c‖ ≤ ‖c‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg c)
        ((Complex.abs_re_le_norm _).trans (norm_mFourier_apply k x).le)

/-- Pointwise evaluation of `realCosModeSynthCLM`. -/
@[simp, grind =]
theorem realCosModeSynthCLM_apply {n m : ℕ} (k : Fin n → ℤ) (c : EuclideanSpace ℝ (Fin m))
    (x : UnitAddTorus (Fin n)) :
    realCosModeSynthCLM k c x = (mFourier k x).re • c := by
  rfl

/-- Real Hilbert inner-product duality between `realCosModeSynthCLM` and `realCosModeCoeffCLM`:
the $L^2$ inner product of the synthesized cosine mode `(realCosModeSynthCLM k c).toLp` against
`u` equals `⟪c, realCosModeCoeffCLM n d k u⟫_ℝ`. -/
theorem inner_toLp_realCosModeSynthCLM_left {n d : ℕ} (k : Fin n → ℤ)
    (c : EuclideanSpace ℝ (Fin d)) (u : TorusL2Real n d) :
    ⟪ContinuousMap.toLp (E := EuclideanSpace ℝ (Fin d)) 2
        (volume : Measure (UnitAddTorus (Fin n))) ℝ (realCosModeSynthCLM k c), u⟫_ℝ =
      ⟪c, realCosModeCoeffCLM n d k u⟫_ℝ := by
  rw [L2.inner_def, realCosModeCoeffCLM_apply,
    ← integral_inner (integrable_re_mFourier_smul_real u (-k))]
  refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (volume : Measure (UnitAddTorus (Fin n))) (realCosModeSynthCLM k c)).mono fun x hx ↦ ?_)
  change ⟪(ContinuousMap.toLp 2 volume ℝ (realCosModeSynthCLM k c)) x, u x⟫_ℝ =
    ⟪c, (mFourier (-k) x).re • u x⟫_ℝ
  rw [hx, realCosModeSynthCLM_apply, real_inner_smul_left, real_inner_smul_right,
    mFourier_neg, conj_re]

end RealCosineModes

end Papers.arxiv_2605_15881
