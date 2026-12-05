module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Krylov, Maksim Penkin, "Universal
   Approximation of Continuous Functionals on Compact Subsets via Linear Measurements and Scalar
   Nonlinearities", arXiv:2602.03290 (v1), https://arxiv.org/abs/2602.03290. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Core Definitions for Universal Approximation via Linear Measurements and Scalar Nonlinearities

This module defines the canonical carriers, two-stage approximation models, dual decomposition
for product Hilbert spaces $H^n$, and compact-set supremum helpers for `arXiv:2602.03290v1`.

## Main declarations

* `Papers.arxiv_2602_03290.HilbertProd`: the $L^2$-product Hilbert space
  $H^n = \mathrm{PiLp}\,2\,(\text{fun } \_ : \mathrm{Fin}\,n \mapsto H)$ with squared norm
  $\|(x_1, \dots, x_n)\|^2 = \sum_{i=1}^n \|x_i\|_H^2$.
* `Papers.arxiv_2602_03290.scalarMeasurementModel`: the scalar two-stage approximant
  $g(x_1, \dots, x_n) = \sum_{j=1}^r \zeta_j\bigl(\sum_{i=1}^n \varphi_{ji}(x_i)\bigr)$.
* `Papers.arxiv_2602_03290.innerMeasurementModel`: the Riesz inner-product form
  $g(x_1, \dots, x_n) = \sum_{j=1}^r \zeta_j\bigl(\sum_{i=1}^n \langle x_i, h_{ji}\rangle_H\bigr)$.
* `Papers.arxiv_2602_03290.banachMeasurementModel`: the Banach-valued finite-rank approximant
  $g(x_1, \dots, x_n) = \sum_{j=1}^r \zeta_j\bigl(\sum_{i=1}^n \varphi_{ji}(x_i)\bigr)\,y_j$.
* `Papers.arxiv_2602_03290.coordCLM` and `Papers.arxiv_2602_03290.singleCLM`: continuous
  linear coordinate projection and injection on $H^n$, yielding the dual decomposition
  $L(x_1, \dots, x_n) = \sum_{i=1}^n \varphi_i(x_i)$.
* `Papers.arxiv_2602_03290.sSup_image_lt_of_forall_lt`: strict supremum bound on compact sets.

## Source correspondence

* Product Hilbert space norm (`colt2026-sample.tex:86-89`)
* Scalar two-stage model (`colt2026-sample.tex:59, 77, 257`)
* Dual decomposition $(H^n)^* \cong (H^*)^n$ (`colt2026-sample.tex:199-210`)
* Banach-valued finite-rank model (`colt2026-sample.tex:312, 384, 397`)
-/

public section

noncomputable section

namespace Papers.arxiv_2602_03290

open Set Filter Topology Metric ContinuousMap
open scoped RealInnerProductSpace

/-! ### Product Hilbert space carrier and coordinate maps -/

/-- The product Hilbert space $H^n$ equipped with the Euclidean $L^2$ product norm
$\|(x_1, \dots, x_n)\|^2 = \sum_{i=1}^n \|x_i\|_H^2$. -/
abbrev HilbertProd (H : Type*) (n : ℕ) : Type _ :=
  PiLp 2 (fun _ : Fin n ↦ H)

section HilbertProdNorm

variable {H : Type*} [NormedAddCommGroup H] {n : ℕ}

/-- The squared norm on $H^n$ equals the sum of squared coordinate norms
$\|(x_1, \dots, x_n)\|^2 = \sum_{i=1}^n \|x_i\|_H^2$. -/
theorem hilbertProd_norm_sq (x : HilbertProd H n) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ‖x i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : Fin n ↦ H) x

end HilbertProdNorm

section HilbertProdAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {n : ℕ}

/-- Coordinate evaluation $x \mapsto x_i$ as a continuous linear map $H^n \toL[\mathbb{R}] H$. -/
def coordCLM (i : Fin n) : HilbertProd H n →L[ℝ] H :=
  PiLp.proj 2 (fun _ : Fin n ↦ H) i

@[simp]
theorem coordCLM_apply (i : Fin n) (x : HilbertProd H n) :
    coordCLM i x = x i := by
  rfl

/-- Coordinate insertion $h \mapsto (0, \dots, h, \dots, 0)$ at index $i$ as a continuous linear
map $H \toL[\mathbb{R}] H^n$. -/
def singleCLM (i : Fin n) : H →L[ℝ] HilbertProd H n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ H)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ H) i)

@[simp]
theorem singleCLM_apply (i : Fin n) (h : H) (j : Fin n) :
    singleCLM i h j = Pi.single (M := fun _ : Fin n ↦ H) i h j := by
  rfl

theorem singleCLM_apply_same (i : Fin n) (h : H) :
    singleCLM i h i = h := by
  simp [singleCLM_apply]

theorem singleCLM_apply_ne {i j : Fin n} (hij : j ≠ i) (h : H) :
    singleCLM i h j = 0 := by
  rw [singleCLM_apply, Pi.single_eq_of_ne hij]

/-- Every vector $x \in H^n$ decomposes as the finite sum of its coordinate insertions
$x = \sum_{i=1}^n \mathrm{singleCLM}\,i\,(x_i)$. -/
theorem sum_singleCLM_coord (x : HilbertProd H n) :
    ∑ i : Fin n, singleCLM i (x i) = x := by
  ext j
  simp [singleCLM_apply]

/-- The $i$-th component functional $\varphi_i = L \circ \mathrm{singleCLM}\,i \in H^*$ associated
to a continuous linear functional $L \in (H^n)^*$. -/
def dualCoord (L : HilbertProd H n →L[ℝ] ℝ) (i : Fin n) : H →L[ℝ] ℝ :=
  L.comp (singleCLM i)

@[simp]
theorem dualCoord_apply (L : HilbertProd H n →L[ℝ] ℝ) (i : Fin n) (h : H) :
    dualCoord L i h = L (singleCLM i h) := by
  rfl

/-- Every continuous linear functional $L \in (H^n)^*$ decomposes as
$L(x_1, \dots, x_n) = \sum_{i=1}^n \varphi_i(x_i)$ with
$\varphi_i = \mathrm{dualCoord}\,L\,i \in H^*$. -/
theorem dual_apply_eq_sum_dualCoord (L : HilbertProd H n →L[ℝ] ℝ) (x : HilbertProd H n) :
    L x = ∑ i : Fin n, dualCoord L i (x i) := by
  conv_lhs => rw [← sum_singleCLM_coord x, map_sum]
  rfl

/-- Any tuple of continuous linear functionals $\varphi_1, \dots, \varphi_n \in H^*$ defines a
continuous linear functional $x \mapsto \sum_{i=1}^n \varphi_i(x_i)$ on $H^n$. -/
def dualFromCoords (φ : Fin n → (H →L[ℝ] ℝ)) : HilbertProd H n →L[ℝ] ℝ :=
  ∑ i : Fin n, (φ i).comp (coordCLM i)

@[simp]
theorem dualFromCoords_apply (φ : Fin n → (H →L[ℝ] ℝ)) (x : HilbertProd H n) :
    dualFromCoords φ x = ∑ i : Fin n, φ i (x i) := by
  simp [dualFromCoords]

@[simp]
theorem dualCoord_dualFromCoords (φ : Fin n → (H →L[ℝ] ℝ)) (i : Fin n) :
    dualCoord (dualFromCoords φ) i = φ i := by
  ext h
  rw [dualCoord_apply, dualFromCoords_apply, Finset.sum_eq_single i]
  · simp [singleCLM_apply]
  · intro j _ hji
    rw [singleCLM_apply_ne hji, map_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

@[simp]
theorem dualFromCoords_dualCoord (L : HilbertProd H n →L[ℝ] ℝ) :
    dualFromCoords (dualCoord L) = L := by
  ext x
  rw [dualFromCoords_apply, ← dual_apply_eq_sum_dualCoord]

/-- The linear equivalence $(H^n)^* \simeq (H^*)^n$ identifying continuous linear functionals on
$H^n$ with $n$-tuples of continuous linear functionals on $H$. -/
def piLpDualEquiv : (HilbertProd H n →L[ℝ] ℝ) ≃ₗ[ℝ] (Fin n → (H →L[ℝ] ℝ)) where
  toFun := dualCoord
  invFun := dualFromCoords
  map_add' L₁ L₂ := by ext i h; rfl
  map_smul' c L := by ext i h; rfl
  left_inv := dualFromCoords_dualCoord
  right_inv φ := funext (dualCoord_dualFromCoords φ)

@[simp]
theorem piLpDualEquiv_apply (L : HilbertProd H n →L[ℝ] ℝ) (i : Fin n) :
    piLpDualEquiv L i = dualCoord L i := by
  rfl

@[simp]
theorem piLpDualEquiv_symm_apply (φ : Fin n → (H →L[ℝ] ℝ)) :
    piLpDualEquiv.symm φ = dualFromCoords φ := by
  rfl

/-- For any vector $t \in H^n$ and continuous linear operator $P : H^n \toL[\mathbb{R}] H^n$,
the continuous linear functional $x \mapsto \langle t, P x\rangle$ decomposes as
$\langle t, P x\rangle = \sum_{i=1}^n \varphi_i(x_i)$ for $\varphi_i \in H^*$. -/
theorem inner_comp_eq_sum_dualCoord (t : HilbertProd H n)
    (P : HilbertProd H n →L[ℝ] HilbertProd H n) (x : HilbertProd H n) :
    ⟪t, P x⟫ = ∑ i : Fin n, dualCoord ((innerSL ℝ t).comp P) i (x i) := by
  change ((innerSL ℝ t).comp P) x = _
  exact dual_apply_eq_sum_dualCoord ((innerSL ℝ t).comp P) x

end HilbertProdAPI

/-! ### Two-stage measurement and scalar nonlinearity models -/

section Models

variable {H Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The scalar two-stage measurement-nonlinearity model
$g(x_1, \dots, x_n) = \sum_{j=1}^r \zeta_j\bigl(\sum_{i=1}^n \varphi_{ji}(x_i)\bigr)$,
where $\varphi_{ji} \in H^*$ are continuous linear measurements and
$\zeta_j : \mathbb{R} \to \mathbb{R}$ are scalar nonlinearities. -/
def scalarMeasurementModel {n r : ℕ} (φ : Fin r → Fin n → (H →L[ℝ] ℝ))
    (ζ : Fin r → ℝ → ℝ) (x : HilbertProd H n) : ℝ :=
  ∑ j : Fin r, ζ j (∑ i : Fin n, φ j i (x i))

theorem scalarMeasurementModel_def {n r : ℕ} (φ : Fin r → Fin n → (H →L[ℝ] ℝ))
    (ζ : Fin r → ℝ → ℝ) :
    scalarMeasurementModel φ ζ =
      fun x : HilbertProd H n ↦ ∑ j : Fin r, ζ j (∑ i : Fin n, φ j i (x i)) := by
  rfl

@[simp]
theorem scalarMeasurementModel_apply {n r : ℕ} (φ : Fin r → Fin n → (H →L[ℝ] ℝ))
    (ζ : Fin r → ℝ → ℝ) (x : HilbertProd H n) :
    scalarMeasurementModel φ ζ x = ∑ j : Fin r, ζ j (∑ i : Fin n, φ j i (x i)) := by
  rfl

/-- If each scalar nonlinearity $\zeta_j : \mathbb{R} \to \mathbb{R}$ is continuous, then
`scalarMeasurementModel φ ζ` is continuous on $H^n$. -/
theorem continuous_scalarMeasurementModel {n r : ℕ} (φ : Fin r → Fin n → (H →L[ℝ] ℝ))
    (ζ : Fin r → ℝ → ℝ) (hζ : ∀ j, Continuous (ζ j)) :
    Continuous (scalarMeasurementModel φ ζ) := by
  unfold scalarMeasurementModel
  fun_prop

/-- Bundled continuous map in $C(K, \mathbb{R})$ associated to a two-stage scalar measurement-
nonlinearity model on $K \subseteq H^n$. -/
def scalarMeasurementContinuousMap {n r : ℕ} (K : Set (HilbertProd H n))
    (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → C(ℝ, ℝ)) : C(K, ℝ) where
  toFun x := scalarMeasurementModel φ (fun j s ↦ ζ j s) x.1
  continuous_toFun :=
    (continuous_scalarMeasurementModel φ (fun j s ↦ ζ j s)
      (fun j ↦ (ζ j).continuous)).comp continuous_subtype_val

@[simp]
theorem scalarMeasurementContinuousMap_apply {n r : ℕ} (K : Set (HilbertProd H n))
    (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → C(ℝ, ℝ)) (x : K) :
    scalarMeasurementContinuousMap K φ ζ x =
      ∑ j : Fin r, ζ j (∑ i : Fin n, φ j i (x.1 i)) := by
  rfl

/-- The Kolmogorov--Arnold Network (KAN) model class on $K \subseteq H^n$ with continuous linear
input edge measurements $\varphi_{ji} \in H^*$ and continuous hidden scalar nonlinearities
$\zeta_j \in C(\mathbb{R}, \mathbb{R})$. -/
def kanModelSet {n : ℕ} (K : Set (HilbertProd H n)) : Set C(K, ℝ) :=
  {g : C(K, ℝ) | ∃ (r : ℕ) (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → C(ℝ, ℝ)),
    g = scalarMeasurementContinuousMap K φ ζ}

@[simp]
theorem mem_kanModelSet_iff {n : ℕ} {K : Set (HilbertProd H n)} {g : C(K, ℝ)} :
    g ∈ kanModelSet K ↔
      ∃ (r : ℕ) (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → C(ℝ, ℝ)),
        g = scalarMeasurementContinuousMap K φ ζ := by
  rfl

/-- The Riesz inner-product form of the scalar two-stage model:
$g(x_1, \dots, x_n) = \sum_{j=1}^r \zeta_j\bigl(\sum_{i=1}^n \langle x_i, h_{ji}\rangle_H\bigr)$. -/
def innerMeasurementModel {n r : ℕ} (h : Fin r → Fin n → H)
    (ζ : Fin r → ℝ → ℝ) (x : HilbertProd H n) : ℝ :=
  ∑ j : Fin r, ζ j (∑ i : Fin n, ⟪x i, h j i⟫)

theorem innerMeasurementModel_def {n r : ℕ} (h : Fin r → Fin n → H)
    (ζ : Fin r → ℝ → ℝ) :
    innerMeasurementModel h ζ =
      fun x : HilbertProd H n ↦ ∑ j : Fin r, ζ j (∑ i : Fin n, ⟪x i, h j i⟫) := by
  rfl

@[simp]
theorem innerMeasurementModel_apply {n r : ℕ} (h : Fin r → Fin n → H)
    (ζ : Fin r → ℝ → ℝ) (x : HilbertProd H n) :
    innerMeasurementModel h ζ x = ∑ j : Fin r, ζ j (∑ i : Fin n, ⟪x i, h j i⟫) := by
  rfl

/-- If each scalar nonlinearity $\zeta_j$ is continuous, `innerMeasurementModel h ζ` is
continuous. -/
theorem continuous_innerMeasurementModel {n r : ℕ} (h : Fin r → Fin n → H)
    (ζ : Fin r → ℝ → ℝ) (hζ : ∀ j, Continuous (ζ j)) :
    Continuous (innerMeasurementModel h ζ) := by
  unfold innerMeasurementModel
  fun_prop

/-- Every `innerMeasurementModel` is a `scalarMeasurementModel` with measurements
$\varphi_{ji} = \langle \cdot, h_{ji}\rangle_H$. -/
theorem innerMeasurementModel_eq_scalarMeasurementModel {n r : ℕ}
    (h : Fin r → Fin n → H) (ζ : Fin r → ℝ → ℝ) :
    innerMeasurementModel h ζ =
      scalarMeasurementModel (fun j i ↦ innerSL ℝ (h j i)) ζ := by
  ext x
  simp only [innerMeasurementModel_apply, scalarMeasurementModel_apply, innerSL_apply_apply,
    real_inner_comm]

/-- On a complete real Hilbert space $H$, every `scalarMeasurementModel` equals an
`innerMeasurementModel` via Riesz representation $H^* \simeq H$. -/
theorem scalarMeasurementModel_eq_innerMeasurementModel [CompleteSpace H] {n r : ℕ}
    (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → ℝ → ℝ) :
    scalarMeasurementModel φ ζ =
      innerMeasurementModel (fun j i ↦ (InnerProductSpace.toDual ℝ H).symm (φ j i)) ζ := by
  ext x
  simp only [scalarMeasurementModel_apply, innerMeasurementModel_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (ζ j) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]

/-- The Banach-valued (operator-output) two-stage finite-rank model
$g(x_1, \dots, x_n) = \sum_{j=1}^r \zeta_j\bigl(\sum_{i=1}^n \varphi_{ji}(x_i)\bigr)\,y_j$. -/
def banachMeasurementModel {n r : ℕ} (y : Fin r → Y)
    (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → ℝ → ℝ) (x : HilbertProd H n) : Y :=
  ∑ j : Fin r, ζ j (∑ i : Fin n, φ j i (x i)) • y j

theorem banachMeasurementModel_def {n r : ℕ} (y : Fin r → Y)
    (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → ℝ → ℝ) :
    banachMeasurementModel y φ ζ =
      fun x : HilbertProd H n ↦ ∑ j : Fin r, ζ j (∑ i : Fin n, φ j i (x i)) • y j := by
  rfl

@[simp]
theorem banachMeasurementModel_apply {n r : ℕ} (y : Fin r → Y)
    (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → ℝ → ℝ) (x : HilbertProd H n) :
    banachMeasurementModel y φ ζ x = ∑ j : Fin r, ζ j (∑ i : Fin n, φ j i (x i)) • y j := by
  rfl

/-- If each $\zeta_j$ is continuous, `banachMeasurementModel y φ ζ` is continuous on $H^n$. -/
theorem continuous_banachMeasurementModel {n r : ℕ} (y : Fin r → Y)
    (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → ℝ → ℝ) (hζ : ∀ j, Continuous (ζ j)) :
    Continuous (banachMeasurementModel y φ ζ) := by
  unfold banachMeasurementModel
  fun_prop

/-- Every value of `banachMeasurementModel y φ ζ` lies in the finite-dimensional subspace
$\mathrm{span}_{\mathbb{R}}\{y_1, \dots, y_r\} \subseteq Y$. -/
theorem banachMeasurementModel_mem_span {n r : ℕ} (y : Fin r → Y)
    (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → ℝ → ℝ) (x : HilbertProd H n) :
    banachMeasurementModel y φ ζ x ∈ Submodule.span ℝ (Set.range y) := by
  unfold banachMeasurementModel
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨j, rfl⟩

/-- The image of any set $K \subseteq H^n$ under `banachMeasurementModel y φ ζ` is contained in the
finite-dimensional subspace $\mathrm{span}_{\mathbb{R}}\{y_1, \dots, y_r\} \subseteq Y$. -/
theorem banachMeasurementModel_image_subset_span {n r : ℕ} (y : Fin r → Y)
    (φ : Fin r → Fin n → (H →L[ℝ] ℝ)) (ζ : Fin r → ℝ → ℝ) (K : Set (HilbertProd H n)) :
    banachMeasurementModel y φ ζ '' K ⊆ (Submodule.span ℝ (Set.range y) : Set Y) := by
  rintro _ ⟨x, -, rfl⟩
  exact banachMeasurementModel_mem_span y φ ζ x

end Models

/-! ### Supremum bounds on compact sets -/

section SupBounds

variable {X : Type*} [TopologicalSpace X]

/-- If a continuous real-valued function $h$ on a compact set $K$ satisfies $h(x) < \varepsilon$
for all $x \in K$ with $\varepsilon > 0$, then $\sup_{x \in K} h(x) < \varepsilon$. -/
theorem sSup_image_lt_of_forall_lt {K : Set X} (hK : IsCompact K) {h : X → ℝ}
    (hh : ContinuousOn h K) {ε : ℝ} (hε : 0 < ε) (hlt : ∀ x ∈ K, h x < ε) :
    sSup (h '' K) < ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simpa using hε
  · have hK' : IsCompact (h '' K) := hK.image_of_continuousOn hh
    have hne' : (h '' K).Nonempty := hKne.image h
    obtain ⟨x, hxK, hmax⟩ := hK'.sSup_mem hne'
    rw [← hmax]
    exact hlt x hxK

end SupBounds

end Papers.arxiv_2602_03290

end
