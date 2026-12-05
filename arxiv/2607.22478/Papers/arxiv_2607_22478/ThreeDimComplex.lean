module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaibo Hu, Jindong Wang, Jinchao Xu,
   "ReLU$^k$ Neural de Rham Complexes", arXiv:2607.22478, https://arxiv.org/abs/2607.22478.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22478.EuclideanForms3D
public import Papers.arxiv_2607_22478.NeuralDeRhamComplex

/-!
# Three-Dimensional ReLU$^k$ Neural grad--curl--div Complex

Formalizes Section 5 (`\ref{sec:3d}`) of `arXiv:2607.22478`:

1. **Three-dimensional neural spaces** (`neural3DScalarSpace`, `neural3DVectorSpace`,
   `neural3DEquiv0`, `neural3DEquiv1`, `neural3DEquiv2`, `neural3DEquiv3`):
   identifies the neural differential form spaces $\mathcal{C}^0, \mathcal{C}^1, \mathcal{C}^2,
   \mathcal{C}^3$ on $\Omega \subset \mathbb{R}^3$ ($k \ge 3$) with $V_n^0 = L_n^k$,
   $V_n^1 = (L_n^{k-1})^3$, $V_n^2 = (L_n^{k-2})^3$, and $V_n^3 = L_n^{k-3}$ via
   `zeroFormEquiv3D`, `oneFormEquiv3D`, `twoFormEquiv3D`, and `threeFormEquiv3D`.
2. **Three-dimensional differential operators and single-neuron formulas**
   (`relu3DGrad`, `relu3DCurl`, `relu3DDiv`, `relu3DGrad_neuron`, `relu3DCurl_neuron`,
   `relu3DDiv_neuron`, eq. (5.3)):
   * $\mathrm{grad} \sigma_k(s_i) = k \sigma_{k-1}(s_i) \omega_i$,
   * $\mathrm{curl}(\sigma_{k-1}(s_i) a) = (k - 1)\sigma_{k-2}(s_i)(\omega_i \times a)$,
   * $\mathrm{div}(\sigma_{k-2}(s_i) b) = (k - 2)\sigma_{k-3}(s_i)(\omega_i \cdot b)$.
3. **Exactness of the 3D complex** (`relu3DGrad_injective`, `range_relu3DGrad_eq_ker_relu3DCurl`,
   `range_relu3DCurl_eq_ker_relu3DDiv`, `relu3DDiv_surjective`, `relu3DComplex_acyclic`,
   Proposition 5.1 `\ref{prop:3d}`):
   exactness of $0 \to V_n^0 \xrightarrow{\mathrm{grad}} V_n^1
   \xrightarrow{\mathrm{curl}} V_n^2 \xrightarrow{\mathrm{div}} V_n^3 \to 0$
   when $\{\sigma_{k-3}(s_i)\}_{i=1}^n$ is linearly independent on $\Omega$.

## Main declarations

* `Papers.arxiv_2607_22478.neural3DScalarSpace`,
  `Papers.arxiv_2607_22478.neural3DVectorSpace`: 3D scalar and vector-field neural spaces
  $L_n^r$ and $(L_n^r)^3$.
* `Papers.arxiv_2607_22478.neural3DEquiv0`, `Papers.arxiv_2607_22478.neural3DEquiv1`,
  `Papers.arxiv_2607_22478.neural3DEquiv2`, `Papers.arxiv_2607_22478.neural3DEquiv3`:
  linear equivalences identifying $\mathcal{C}^p$ with $V_n^p$ for $p \in \{0, 1, 2, 3\}$.
* `Papers.arxiv_2607_22478.relu3DGrad`, `Papers.arxiv_2607_22478.relu3DCurl`,
  `Papers.arxiv_2607_22478.relu3DDiv`: discrete $\mathrm{grad}$, $\mathrm{curl}$,
  and $\mathrm{div}$ operators on $V_n^\bullet$.
* `Papers.arxiv_2607_22478.relu3DGrad_neuron`, `Papers.arxiv_2607_22478.relu3DCurl_neuron`,
  `Papers.arxiv_2607_22478.relu3DDiv_neuron`: single-neuron differential identities.
* `Papers.arxiv_2607_22478.relu3DGrad_injective`,
  `Papers.arxiv_2607_22478.range_relu3DGrad_eq_ker_relu3DCurl`,
  `Papers.arxiv_2607_22478.range_relu3DCurl_eq_ker_relu3DDiv`,
  `Papers.arxiv_2607_22478.relu3DDiv_surjective`,
  `Papers.arxiv_2607_22478.relu3DComplex`,
  `Papers.arxiv_2607_22478.relu3DComplex_acyclic`: exactness of the 3D complex.

## Source correspondence

Corresponds to Section 5 (`\ref{sec:3d}`, eqs. (5.1)--(5.3), Proposition 5.1 `\ref{prop:3d}`) of
`arXiv:2607.22478`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2607_22478

open CategoryTheory MeasureTheory TopologicalSpace

/-! ### Section 1: 3D Scalar and Vector-Field Neural Spaces (`V_n^0, V_n^1, V_n^2, V_n^3`) -/

section Spaces3D

/-- Scalar neural space `L_n^r` on `Ω ⊂ ℝ^3` (Section 5, eq. (5.1)). -/
def neural3DScalarSpace (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    Submodule ℝ (AEEqFun (EuclideanSpace ℝ (Fin 3)) ℝ
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :=
  linearizedSpaceAE Ω θ r

/-- Postcomposition of `AEEqFun` by a continuous linear map `L : E →L[ℝ] F`. -/
def mapAEEqFun {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} (L : E →L[ℝ] F) (u : AEEqFun X E μ) : AEEqFun X F μ :=
  AEEqFun.mk (L ∘ u) (L.continuous.comp_aestronglyMeasurable u.aestronglyMeasurable)

private lemma mapAEEqFun_coe_ae {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} (L : E →L[ℝ] F) (u : AEEqFun X E μ) :
    (mapAEEqFun L u : X → F) =ᵐ[μ] fun x ↦ L (u x) :=
  AEEqFun.coeFn_mk _ _

lemma mapAEEqFun_add {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} (L : E →L[ℝ] F) (u₁ u₂ : AEEqFun X E μ) :
    mapAEEqFun L (u₁ + u₂) = mapAEEqFun L u₁ + mapAEEqFun L u₂ := by
  apply AEEqFun.ext
  filter_upwards [mapAEEqFun_coe_ae L (u₁ + u₂), AEEqFun.coeFn_add u₁ u₂,
    AEEqFun.coeFn_add (mapAEEqFun L u₁) (mapAEEqFun L u₂),
    mapAEEqFun_coe_ae L u₁, mapAEEqFun_coe_ae L u₂] with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, hx2, Pi.add_apply, map_add, hx3, Pi.add_apply, hx4, hx5]

lemma mapAEEqFun_smul {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} (L : E →L[ℝ] F) (c : ℝ) (u : AEEqFun X E μ) :
    mapAEEqFun L (c • u) = c • mapAEEqFun L u := by
  apply AEEqFun.ext
  filter_upwards [mapAEEqFun_coe_ae L (c • u), AEEqFun.coeFn_smul c u,
    AEEqFun.coeFn_smul c (mapAEEqFun L u), mapAEEqFun_coe_ae L u] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.smul_apply, map_smul, hx3, Pi.smul_apply, hx4]

/-- Single-neuron `r`-th ReLU vector field `x ↦ σ_r(s_i(x)) • a` on `Ω ⊂ ℝ^3`. -/
def neural3DVectorNeuronAE (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ)
    (a : EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    AEEqFun (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
  mapAEEqFun (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a) (neuronActivationAE Ω θ r i)

theorem neural3DVectorNeuronAE_coe_ae (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ)
    (a : EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    (neural3DVectorNeuronAE Ω θ r a i :
        EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x ↦ SimplexSpline.posPow r (ridgeParam (θ i) x) • a := by
  filter_upwards [mapAEEqFun_coe_ae (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a)
      (neuronActivationAE Ω θ r i),
    neuronActivationAE_coe_ae Ω θ r i] with x hx1 hx2
  change (mapAEEqFun (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a)
    (neuronActivationAE Ω θ r i) : _) x = _
  rw [hx1, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, hx2]

@[simp]
theorem neural3DVectorNeuronAE_zero (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ) (i : Fin n) :
    neural3DVectorNeuronAE Ω θ r 0 i = 0 := by
  apply AEEqFun.ext
  filter_upwards [neural3DVectorNeuronAE_coe_ae Ω θ r 0 i,
    AEEqFun.coeFn_zero (α := EuclideanSpace ℝ (Fin 3)) (β := EuclideanSpace ℝ (Fin 3))
      (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))] with x hx hz
  rw [hx, hz, Pi.zero_apply, smul_zero]

@[simp]
theorem neural3DVectorNeuronAE_add (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ)
    (a₁ a₂ : EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    neural3DVectorNeuronAE Ω θ r (a₁ + a₂) i =
      neural3DVectorNeuronAE Ω θ r a₁ i + neural3DVectorNeuronAE Ω θ r a₂ i := by
  apply AEEqFun.ext
  filter_upwards [neural3DVectorNeuronAE_coe_ae Ω θ r (a₁ + a₂) i,
    AEEqFun.coeFn_add (neural3DVectorNeuronAE Ω θ r a₁ i) (neural3DVectorNeuronAE Ω θ r a₂ i),
    neural3DVectorNeuronAE_coe_ae Ω θ r a₁ i,
    neural3DVectorNeuronAE_coe_ae Ω θ r a₂ i] with x hx hxadd hx1 hx2
  rw [hx, hxadd, Pi.add_apply, hx1, hx2, smul_add]

@[simp]
theorem neural3DVectorNeuronAE_smul (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ) (c : ℝ)
    (a : EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    neural3DVectorNeuronAE Ω θ r (c • a) i = c • neural3DVectorNeuronAE Ω θ r a i := by
  apply AEEqFun.ext
  filter_upwards [neural3DVectorNeuronAE_coe_ae Ω θ r (c • a) i,
    AEEqFun.coeFn_smul c (neural3DVectorNeuronAE Ω θ r a i),
    neural3DVectorNeuronAE_coe_ae Ω θ r a i] with x hx hxsmul hx1
  rw [hx, hxsmul, Pi.smul_apply, hx1, smul_comm]

/-- Vector-valued neural space `(L_n^r)^3` on `Ω ⊂ ℝ^3` (Section 5, eq. (5.1)). -/
def neural3DVectorSpace (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ) :
    Submodule ℝ (AEEqFun (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :=
  Submodule.span ℝ
    {u | ∃ (i : Fin n) (a : EuclideanSpace ℝ (Fin 3)),
      u = neural3DVectorNeuronAE Ω θ r a i}

theorem mem_neural3DVectorSpace_iff {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin 4)} {r : ℕ}
    {u : AEEqFun (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))} :
    u ∈ neural3DVectorSpace Ω θ r ↔
      ∃ a : Fin n → EuclideanSpace ℝ (Fin 3),
        u = ∑ i : Fin n, neural3DVectorNeuronAE Ω θ r (a i) i := by
  classical
  rw [neural3DVectorSpace]
  constructor
  · intro hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, a, rfl⟩
      refine ⟨fun j ↦ if j = i then a else 0, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    · exact ⟨fun _ ↦ 0, by simp⟩
    · rintro _ _ _ _ ⟨a₁, rfl⟩ ⟨a₂, rfl⟩
      refine ⟨fun i ↦ a₁ i + a₂ i, ?_⟩
      simp [Finset.sum_add_distrib]
    · rintro c _ _ ⟨a, rfl⟩
      refine ⟨fun i ↦ c • a i, ?_⟩
      simp [Finset.smul_sum]
  · rintro ⟨a, rfl⟩
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, a i, rfl⟩

theorem sum_neural3DVectorNeuronAE_mem {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin 4)} {r : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin n, neural3DVectorNeuronAE Ω θ r (a i) i) ∈ neural3DVectorSpace Ω θ r :=
  (mem_neural3DVectorSpace_iff).mpr ⟨a, rfl⟩

/-- Linear equivalence on `AEEqFun` induced by a continuous linear equivalence `E ≃L[ℝ] F`. -/
def equivAEEqFun {X E F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure X} (e : E ≃L[ℝ] F) : AEEqFun X E μ ≃ₗ[ℝ] AEEqFun X F μ where
  toFun := mapAEEqFun e.toContinuousLinearMap
  invFun := mapAEEqFun e.symm.toContinuousLinearMap
  left_inv u := by
    apply AEEqFun.ext
    filter_upwards [mapAEEqFun_coe_ae e.symm.toContinuousLinearMap
      (mapAEEqFun e.toContinuousLinearMap u),
      mapAEEqFun_coe_ae e.toContinuousLinearMap u] with x hx1 hx2
    rw [hx1, hx2]
    exact e.symm_apply_apply (u x)
  right_inv v := by
    apply AEEqFun.ext
    filter_upwards [mapAEEqFun_coe_ae e.toContinuousLinearMap
      (mapAEEqFun e.symm.toContinuousLinearMap v),
      mapAEEqFun_coe_ae e.symm.toContinuousLinearMap v] with x hx1 hx2
    rw [hx1, hx2]
    exact e.apply_symm_apply (v x)
  map_add' := mapAEEqFun_add e.toContinuousLinearMap
  map_smul' := mapAEEqFun_smul e.toContinuousLinearMap

private lemma equivAEEqFun_neuronFormAE_scalar {p : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ)
    (e : (EuclideanSpace ℝ (Fin 3) [⋀^Fin p]→L[ℝ] ℝ) ≃L[ℝ] ℝ)
    (α : EuclideanSpace ℝ (Fin 3) [⋀^Fin p]→L[ℝ] ℝ) (i : Fin n) :
    equivAEEqFun e (neuronFormAE Ω θ r α i) = e α • neuronActivationAE Ω θ r i := by
  apply AEEqFun.ext
  filter_upwards [mapAEEqFun_coe_ae e.toContinuousLinearMap (neuronFormAE Ω θ r α i),
    neuronFormAE_coe_ae Ω θ r α i,
    AEEqFun.coeFn_smul (e α) (neuronActivationAE Ω θ r i),
    neuronActivationAE_coe_ae Ω θ r i] with x hx1 hx2 hx3 hx4
  change (mapAEEqFun e.toContinuousLinearMap (neuronFormAE Ω θ r α i) : _) x = _
  rw [hx1, hx2, neuronFormOn_apply, map_smul, smul_eq_mul, mul_comm, hx3, Pi.smul_apply,
    hx4, smul_eq_mul]
  rfl

private lemma equivAEEqFun_symm_smul_activation {p : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ)
    (e : (EuclideanSpace ℝ (Fin 3) [⋀^Fin p]→L[ℝ] ℝ) ≃L[ℝ] ℝ)
    (c : ℝ) (i : Fin n) :
    (equivAEEqFun e).symm (c • neuronActivationAE Ω θ r i) =
      neuronFormAE Ω θ r (e.symm c) i := by
  apply (equivAEEqFun e).injective
  rw [LinearEquiv.apply_symm_apply, equivAEEqFun_neuronFormAE_scalar, e.apply_symm_apply]

private lemma equivAEEqFun_neuronFormAE_vec {p : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ)
    (e : (EuclideanSpace ℝ (Fin 3) [⋀^Fin p]→L[ℝ] ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (α : EuclideanSpace ℝ (Fin 3) [⋀^Fin p]→L[ℝ] ℝ) (i : Fin n) :
    equivAEEqFun e (neuronFormAE Ω θ r α i) = neural3DVectorNeuronAE Ω θ r (e α) i := by
  apply AEEqFun.ext
  filter_upwards [mapAEEqFun_coe_ae e.toContinuousLinearMap (neuronFormAE Ω θ r α i),
    neuronFormAE_coe_ae Ω θ r α i,
    neural3DVectorNeuronAE_coe_ae Ω θ r (e α) i] with x hx1 hx2 hx3
  change (mapAEEqFun e.toContinuousLinearMap (neuronFormAE Ω θ r α i) : _) x = _
  rw [hx1, hx2, neuronFormOn_apply, map_smul, hx3]
  rfl

private lemma equivAEEqFun_symm_vectorNeuron {p : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ)
    (e : (EuclideanSpace ℝ (Fin 3) [⋀^Fin p]→L[ℝ] ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3))
    (a : EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    (equivAEEqFun e).symm (neural3DVectorNeuronAE Ω θ r a i) =
      neuronFormAE Ω θ r (e.symm a) i := by
  apply (equivAEEqFun e).injective
  rw [LinearEquiv.apply_symm_apply, equivAEEqFun_neuronFormAE_vec, e.apply_symm_apply]

/-- Canonical identification `𝒞^0 ≃ₗ[ℝ] V_n^0 = L_n^k` for `k ≥ 3`. -/
def neural3DEquiv0 (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) :
    neuralFormSubmoduleAE 3 Ω θ k 0 ≃ₗ[ℝ] neural3DScalarSpace Ω θ k :=
  LinearEquiv.ofSubmodules (equivAEEqFun zeroFormEquiv3D)
    (neuralFormSubmoduleAE 3 Ω θ k 0) (neural3DScalarSpace Ω θ k) (by
      ext u
      simp only [Submodule.mem_map, neural3DScalarSpace, linearizedSpaceAE_def,
        Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨α, rfl⟩ := (mem_neuralFormSubmoduleAE_iff (by omega : 0 ≤ k)).mp hw
        refine ⟨fun i ↦ zeroFormEquiv3D (α i), ?_⟩
        simp [map_sum, equivAEEqFun_neuronFormAE_scalar]
      · rintro ⟨c, rfl⟩
        refine ⟨∑ i : Fin n, neuronFormAE Ω θ (k - 0) (zeroFormEquiv3D.symm (c i)) i,
          sum_neuronFormAE_mem_neuralFormSubmoduleAE Ω θ (by omega) _, ?_⟩
        simp [map_sum, equivAEEqFun_neuronFormAE_scalar])

/-- Canonical identification `𝒞^1 ≃ₗ[ℝ] V_n^1 = (L_n^{k-1})^3` for `k ≥ 3`. -/
def neural3DEquiv1 (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) :
    neuralFormSubmoduleAE 3 Ω θ k 1 ≃ₗ[ℝ] neural3DVectorSpace Ω θ (k - 1) :=
  LinearEquiv.ofSubmodules (equivAEEqFun oneFormEquiv3D)
    (neuralFormSubmoduleAE 3 Ω θ k 1) (neural3DVectorSpace Ω θ (k - 1)) (by
      ext u
      simp only [Submodule.mem_map, mem_neural3DVectorSpace_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨α, rfl⟩ := (mem_neuralFormSubmoduleAE_iff (by omega : 1 ≤ k)).mp hw
        refine ⟨fun i ↦ oneFormEquiv3D (α i), ?_⟩
        simp [map_sum, equivAEEqFun_neuronFormAE_vec]
      · rintro ⟨a, rfl⟩
        refine ⟨∑ i : Fin n, neuronFormAE Ω θ (k - 1) (oneFormEquiv3D.symm (a i)) i,
          sum_neuronFormAE_mem_neuralFormSubmoduleAE Ω θ (by omega) _, ?_⟩
        simp [map_sum, equivAEEqFun_neuronFormAE_vec])

/-- Canonical identification `𝒞^2 ≃ₗ[ℝ] V_n^2 = (L_n^{k-2})^3` for `k ≥ 3`. -/
def neural3DEquiv2 (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) :
    neuralFormSubmoduleAE 3 Ω θ k 2 ≃ₗ[ℝ] neural3DVectorSpace Ω θ (k - 2) :=
  LinearEquiv.ofSubmodules (equivAEEqFun twoFormEquiv3D)
    (neuralFormSubmoduleAE 3 Ω θ k 2) (neural3DVectorSpace Ω θ (k - 2)) (by
      ext u
      simp only [Submodule.mem_map, mem_neural3DVectorSpace_iff]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨α, rfl⟩ := (mem_neuralFormSubmoduleAE_iff (by omega : 2 ≤ k)).mp hw
        refine ⟨fun i ↦ twoFormEquiv3D (α i), ?_⟩
        simp [map_sum, equivAEEqFun_neuronFormAE_vec]
      · rintro ⟨b, rfl⟩
        refine ⟨∑ i : Fin n, neuronFormAE Ω θ (k - 2) (twoFormEquiv3D.symm (b i)) i,
          sum_neuronFormAE_mem_neuralFormSubmoduleAE Ω θ (by omega) _, ?_⟩
        simp [map_sum, equivAEEqFun_neuronFormAE_vec])

/-- Canonical identification `𝒞^3 ≃ₗ[ℝ] V_n^3 = L_n^{k-3}` for `k ≥ 3`. -/
def neural3DEquiv3 (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) :
    neuralFormSubmoduleAE 3 Ω θ k 3 ≃ₗ[ℝ] neural3DScalarSpace Ω θ (k - 3) :=
  LinearEquiv.ofSubmodules (equivAEEqFun threeFormEquiv3D)
    (neuralFormSubmoduleAE 3 Ω θ k 3) (neural3DScalarSpace Ω θ (k - 3)) (by
      ext u
      simp only [Submodule.mem_map, neural3DScalarSpace, linearizedSpaceAE_def,
        Submodule.mem_span_range_iff_exists_fun]
      constructor
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨α, rfl⟩ := (mem_neuralFormSubmoduleAE_iff (by omega : 3 ≤ k)).mp hw
        refine ⟨fun i ↦ threeFormEquiv3D (α i), ?_⟩
        simp [map_sum, equivAEEqFun_neuronFormAE_scalar]
      · rintro ⟨c, rfl⟩
        refine ⟨∑ i : Fin n, neuronFormAE Ω θ (k - 3) (threeFormEquiv3D.symm (c i)) i,
          sum_neuronFormAE_mem_neuralFormSubmoduleAE Ω θ (by omega) _, ?_⟩
        simp [map_sum, equivAEEqFun_neuronFormAE_scalar])

end Spaces3D

/-! ### Section 2: 3D `grad`, `curl`, `div` Operators and Exactness (Proposition 5.1) -/

section Operators3D

/-- Discrete gradient `grad : V_n^0 →ₗ[ℝ] V_n^1` induced by `d^0 : 𝒞^0 → 𝒞^1` under the 3D form
identifications (Section 5, eq. (5.2)). -/
def relu3DGrad (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) :
    neural3DScalarSpace Ω θ k →ₗ[ℝ] neural3DVectorSpace Ω θ (k - 1) :=
  ((neural3DEquiv1 Ω θ k hk).toLinearMap.comp
    (neuralExtDerivLinear 3 Ω θ k hk 0)).comp
    (neural3DEquiv0 Ω θ k hk).symm.toLinearMap

/-- Discrete curl `curl : V_n^1 →ₗ[ℝ] V_n^2` induced by `d^1 : 𝒞^1 → 𝒞^2` under the 3D form
identifications (Section 5, eq. (5.2)). -/
def relu3DCurl (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) :
    neural3DVectorSpace Ω θ (k - 1) →ₗ[ℝ] neural3DVectorSpace Ω θ (k - 2) :=
  ((neural3DEquiv2 Ω θ k hk).toLinearMap.comp
    (neuralExtDerivLinear 3 Ω θ k hk 1)).comp
    (neural3DEquiv1 Ω θ k hk).symm.toLinearMap

/-- Discrete divergence `div : V_n^2 →ₗ[ℝ] V_n^3` induced by `d^2 : 𝒞^2 → 𝒞^3` under the 3D form
identifications (Section 5, eq. (5.2)). -/
def relu3DDiv (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) :
    neural3DVectorSpace Ω θ (k - 2) →ₗ[ℝ] neural3DScalarSpace Ω θ (k - 3) :=
  ((neural3DEquiv3 Ω θ k hk).toLinearMap.comp
    (neuralExtDerivLinear 3 Ω θ k hk 2)).comp
    (neural3DEquiv2 Ω θ k hk).symm.toLinearMap

lemma neuronActivationAE_mem_neural3DScalarSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (r : ℕ) (i : Fin n) :
    neuronActivationAE Ω θ r i ∈ neural3DScalarSpace Ω θ r := by
  rw [neural3DScalarSpace, linearizedSpaceAE_def]
  exact Submodule.subset_span (Set.mem_range_self i)

private lemma ridgeCovector_eq_oneFormEquiv3D_symm (ω : EuclideanSpace ℝ (Fin 3)) :
    ridgeCovector ω = oneFormEquiv3D.symm ω := by
  ext v
  simp [ridgeCovector_apply, oneFormEquiv3D_symm_apply]

/-- Single-neuron gradient identity (eq. (5.3)):
`grad (σ_k(s_i)) = k • σ_{k-1}(s_i) • ω_i`. -/
theorem relu3DGrad_neuron (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) (i : Fin n) :
    (relu3DGrad Ω θ k hk
      ⟨neuronActivationAE Ω θ k i,
        neuronActivationAE_mem_neural3DScalarSpace Ω θ k i⟩ :
      AEEqFun (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) =
      (k : ℝ) • neural3DVectorNeuronAE Ω θ (k - 1) (neuronWeight (θ i)) i := by
  have hpre :
      ((neural3DEquiv0 Ω θ k hk).symm
        ⟨neuronActivationAE Ω θ k i, neuronActivationAE_mem_neural3DScalarSpace Ω θ k i⟩ :
        AEEqForm 3 Ω 0) =
        neuronFormAE Ω θ k (zeroFormEquiv3D.symm 1) i := by
    simpa [neural3DEquiv0] using
      equivAEEqFun_symm_smul_activation Ω θ k zeroFormEquiv3D 1 i
  have hsub : k = (k - 1) + 1 := by omega
  have hd :
      (neuralExtDerivLinear 3 Ω θ k hk 0
        ((neural3DEquiv0 Ω θ k hk).symm
          ⟨neuronActivationAE Ω θ k i, neuronActivationAE_mem_neural3DScalarSpace Ω θ k i⟩) :
        AEEqForm 3 Ω 1) =
        neuronFormAE Ω θ (k - 1)
          ((k : ℝ) • covectorWedge (ridgeCovector (neuronWeight (θ i))) 0
            (zeroFormEquiv3D.symm 1)) i := by
    rw [coe_neuralExtDerivLinear_apply, coe_weakExtDerivLinear_apply, weakExtDerivMap_eq_iff,
      hpre]
    have hstep := weakExtDerivAE_neuronFormAE_succ Ω θ (k - 1) (zeroFormEquiv3D.symm 1) i
    rw [← hsub] at hstep
    exact hstep
  simp only [relu3DGrad, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hval :
      ((neural3DEquiv1 Ω θ k hk)
        (neuralExtDerivLinear 3 Ω θ k hk 0
          ((neural3DEquiv0 Ω θ k hk).symm
            ⟨neuronActivationAE Ω θ k i,
              neuronActivationAE_mem_neural3DScalarSpace Ω θ k i⟩)) :
        AEEqFun (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) =
        equivAEEqFun oneFormEquiv3D
          (neuralExtDerivLinear 3 Ω θ k hk 0
            ((neural3DEquiv0 Ω θ k hk).symm
              ⟨neuronActivationAE Ω θ k i,
                neuronActivationAE_mem_neural3DScalarSpace Ω θ k i⟩) : AEEqForm 3 Ω 1) :=
    LinearEquiv.ofSubmodules_apply _ _ _
  rw [hval, hd, equivAEEqFun_neuronFormAE_vec, map_smul, ridgeCovector_eq_oneFormEquiv3D_symm,
    oneFormEquiv3D_covectorWedge_zero, zeroFormEquiv3D.apply_symm_apply, one_smul,
    neural3DVectorNeuronAE_smul]

/-- Single-neuron curl identity (eq. (5.3)):
`curl (σ_{k-1}(s_i) a) = (k - 1) • σ_{k-2}(s_i) • (ω_i × a)`. -/
theorem relu3DCurl_neuron (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k)
    (a : EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    (relu3DCurl Ω θ k hk
      ⟨neural3DVectorNeuronAE Ω θ (k - 1) a i,
        Submodule.subset_span ⟨i, a, rfl⟩⟩ :
      AEEqFun (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) =
      ((k - 1 : ℕ) : ℝ) •
        neural3DVectorNeuronAE Ω θ (k - 2) (cross3D (neuronWeight (θ i)) a) i := by
  have hpre :
      ((neural3DEquiv1 Ω θ k hk).symm
        ⟨neural3DVectorNeuronAE Ω θ (k - 1) a i, Submodule.subset_span ⟨i, a, rfl⟩⟩ :
        AEEqForm 3 Ω 1) =
        neuronFormAE Ω θ (k - 1) (oneFormEquiv3D.symm a) i := by
    simpa [neural3DEquiv1] using
      equivAEEqFun_symm_vectorNeuron Ω θ (k - 1) oneFormEquiv3D a i
  have hsub : k - 1 = (k - 2) + 1 := by omega
  have hd :
      (neuralExtDerivLinear 3 Ω θ k hk 1
        ((neural3DEquiv1 Ω θ k hk).symm
          ⟨neural3DVectorNeuronAE Ω θ (k - 1) a i, Submodule.subset_span ⟨i, a, rfl⟩⟩) :
        AEEqForm 3 Ω 2) =
        neuronFormAE Ω θ (k - 2)
          (((k - 1 : ℕ) : ℝ) • covectorWedge (ridgeCovector (neuronWeight (θ i))) 1
            (oneFormEquiv3D.symm a)) i := by
    rw [coe_neuralExtDerivLinear_apply, coe_weakExtDerivLinear_apply, weakExtDerivMap_eq_iff,
      hpre]
    have hstep := weakExtDerivAE_neuronFormAE_succ Ω θ (k - 2) (oneFormEquiv3D.symm a) i
    simpa [hsub] using hstep
  simp only [relu3DCurl, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hval :
      ((neural3DEquiv2 Ω θ k hk)
        (neuralExtDerivLinear 3 Ω θ k hk 1
          ((neural3DEquiv1 Ω θ k hk).symm
            ⟨neural3DVectorNeuronAE Ω θ (k - 1) a i,
              Submodule.subset_span ⟨i, a, rfl⟩⟩)) :
        AEEqFun (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) =
        equivAEEqFun twoFormEquiv3D
          (neuralExtDerivLinear 3 Ω θ k hk 1
            ((neural3DEquiv1 Ω θ k hk).symm
              ⟨neural3DVectorNeuronAE Ω θ (k - 1) a i,
                Submodule.subset_span ⟨i, a, rfl⟩⟩) : AEEqForm 3 Ω 2) :=
    LinearEquiv.ofSubmodules_apply _ _ _
  rw [hval, hd, equivAEEqFun_neuronFormAE_vec, map_smul, ridgeCovector_eq_oneFormEquiv3D_symm,
    twoFormEquiv3D_covectorWedge_one, oneFormEquiv3D.apply_symm_apply,
    neural3DVectorNeuronAE_smul]

/-- Single-neuron divergence identity (eq. (5.3)):
`div (σ_{k-2}(s_i) b) = (k - 2) • σ_{k-3}(s_i) • ⟪ω_i, b⟫`. -/
theorem relu3DDiv_neuron (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k)
    (b : EuclideanSpace ℝ (Fin 3)) (i : Fin n) :
    (relu3DDiv Ω θ k hk
      ⟨neural3DVectorNeuronAE Ω θ (k - 2) b i,
        Submodule.subset_span ⟨i, b, rfl⟩⟩ :
      AEEqFun (EuclideanSpace ℝ (Fin 3)) ℝ
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) =
      (((k - 2 : ℕ) : ℝ) * inner ℝ (neuronWeight (θ i)) b) •
        neuronActivationAE Ω θ (k - 3) i := by
  have hpre :
      ((neural3DEquiv2 Ω θ k hk).symm
        ⟨neural3DVectorNeuronAE Ω θ (k - 2) b i, Submodule.subset_span ⟨i, b, rfl⟩⟩ :
        AEEqForm 3 Ω 2) =
        neuronFormAE Ω θ (k - 2) (twoFormEquiv3D.symm b) i := by
    simpa [neural3DEquiv2] using
      equivAEEqFun_symm_vectorNeuron Ω θ (k - 2) twoFormEquiv3D b i
  have hsub : k - 2 = (k - 3) + 1 := by omega
  have hd :
      (neuralExtDerivLinear 3 Ω θ k hk 2
        ((neural3DEquiv2 Ω θ k hk).symm
          ⟨neural3DVectorNeuronAE Ω θ (k - 2) b i, Submodule.subset_span ⟨i, b, rfl⟩⟩) :
        AEEqForm 3 Ω 3) =
        neuronFormAE Ω θ (k - 3)
          (((k - 2 : ℕ) : ℝ) • covectorWedge (ridgeCovector (neuronWeight (θ i))) 2
            (twoFormEquiv3D.symm b)) i := by
    rw [coe_neuralExtDerivLinear_apply, coe_weakExtDerivLinear_apply, weakExtDerivMap_eq_iff,
      hpre]
    have hstep := weakExtDerivAE_neuronFormAE_succ Ω θ (k - 3) (twoFormEquiv3D.symm b) i
    simpa [hsub] using hstep
  simp only [relu3DDiv, LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hval :
      ((neural3DEquiv3 Ω θ k hk)
        (neuralExtDerivLinear 3 Ω θ k hk 2
          ((neural3DEquiv2 Ω θ k hk).symm
            ⟨neural3DVectorNeuronAE Ω θ (k - 2) b i,
              Submodule.subset_span ⟨i, b, rfl⟩⟩)) :
        AEEqFun (EuclideanSpace ℝ (Fin 3)) ℝ
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) =
        equivAEEqFun threeFormEquiv3D
          (neuralExtDerivLinear 3 Ω θ k hk 2
            ((neural3DEquiv2 Ω θ k hk).symm
              ⟨neural3DVectorNeuronAE Ω θ (k - 2) b i,
                Submodule.subset_span ⟨i, b, rfl⟩⟩) : AEEqForm 3 Ω 3) :=
    LinearEquiv.ofSubmodules_apply _ _ _
  rw [hval, hd, equivAEEqFun_neuronFormAE_scalar, map_smul, smul_eq_mul,
    ridgeCovector_eq_oneFormEquiv3D_symm,
    threeFormEquiv3D_covectorWedge_two, twoFormEquiv3D.apply_symm_apply]

/-- `curl ∘ grad = 0` on the 3D ReLU$^k$ neural spaces. -/
theorem relu3DCurl_comp_relu3DGrad (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) :
    (relu3DCurl Ω θ k hk).comp (relu3DGrad Ω θ k hk) = 0 := by
  refine LinearMap.ext fun u ↦ ?_
  simp only [relu3DCurl, relu3DGrad, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.zero_apply]
  have h0 := congrArg (fun f ↦ f ((neural3DEquiv0 Ω θ k hk).symm u))
    (neuralExtDerivLinear_comp_neuralExtDerivLinear 3 Ω θ k hk 0)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
  rw [h0, map_zero]

/-- `div ∘ curl = 0` on the 3D ReLU$^k$ neural spaces. -/
theorem relu3DDiv_comp_relu3DCurl (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) :
    (relu3DDiv Ω θ k hk).comp (relu3DCurl Ω θ k hk) = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [relu3DDiv, relu3DCurl, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.zero_apply]
  have h0 := congrArg (fun f ↦ f ((neural3DEquiv1 Ω θ k hk).symm v))
    (neuralExtDerivLinear_comp_neuralExtDerivLinear 3 Ω θ k hk 1)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
  rw [h0, map_zero]

/-- Injectivity of `grad : V_n^0 → V_n^1` (Proposition 5.1, degree 0). -/
theorem relu3DGrad_injective
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin 4)}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {k : ℕ} (hk : 3 ≤ k)
    (hli : LinearIndependent ℝ (neuronActivationAE Ω θ (k - 3))) :
    Function.Injective (relu3DGrad Ω θ k hk) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro u hu
  rw [LinearMap.mem_ker, relu3DGrad, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
    ← LinearMap.mem_ker, ker_neuralExtDerivLinear_zero hω hk hli, Submodule.mem_bot,
    LinearEquiv.map_eq_zero_iff] at hu
  simp [hu]

/-- Exactness `range(grad) = ker(curl)` in degree 1 (Proposition 5.1). -/
theorem range_relu3DGrad_eq_ker_relu3DCurl
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin 4)}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {k : ℕ} (hk : 3 ≤ k)
    (hli : LinearIndependent ℝ (neuronActivationAE Ω θ (k - 3))) :
    LinearMap.range (relu3DGrad Ω θ k hk) = LinearMap.ker (relu3DCurl Ω θ k hk) := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, relu3DGrad, relu3DCurl,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  constructor
  · rintro ⟨u, rfl⟩
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.mem_ker,
      ← range_neuralExtDerivLinear_eq_ker hω hk hli 0]
    exact LinearMap.mem_range_self _ _
  · intro hv
    have hv' : (neural3DEquiv1 Ω θ k hk).symm v ∈
        LinearMap.range (neuralExtDerivLinear 3 Ω θ k hk 0) := by
      rw [range_neuralExtDerivLinear_eq_ker hω hk hli 0, LinearMap.mem_ker]
      exact hv
    obtain ⟨w, hw⟩ := hv'
    refine ⟨neural3DEquiv0 Ω θ k hk w, ?_⟩
    rw [LinearEquiv.symm_apply_apply, hw, LinearEquiv.apply_symm_apply]

/-- Exactness `range(curl) = ker(div)` in degree 2 (Proposition 5.1). -/
theorem range_relu3DCurl_eq_ker_relu3DDiv
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin 4)}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {k : ℕ} (hk : 3 ≤ k)
    (hli : LinearIndependent ℝ (neuronActivationAE Ω θ (k - 3))) :
    LinearMap.range (relu3DCurl Ω θ k hk) = LinearMap.ker (relu3DDiv Ω θ k hk) := by
  ext w
  simp only [LinearMap.mem_range, LinearMap.mem_ker, relu3DCurl, relu3DDiv,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  constructor
  · rintro ⟨v, rfl⟩
    rw [LinearEquiv.symm_apply_apply, ← LinearMap.mem_ker,
      ← range_neuralExtDerivLinear_eq_ker hω hk hli 1]
    exact LinearMap.mem_range_self _ _
  · intro hw
    have hw' : (neural3DEquiv2 Ω θ k hk).symm w ∈
        LinearMap.range (neuralExtDerivLinear 3 Ω θ k hk 1) := by
      rw [range_neuralExtDerivLinear_eq_ker hω hk hli 1, LinearMap.mem_ker]
      exact hw
    obtain ⟨v, hv⟩ := hw'
    refine ⟨neural3DEquiv1 Ω θ k hk v, ?_⟩
    rw [LinearEquiv.symm_apply_apply, hv, LinearEquiv.apply_symm_apply]

/-- Surjectivity of `div : V_n^2 ↠ V_n^3` in degree 3 (Proposition 5.1). -/
theorem relu3DDiv_surjective
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin 4)}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {k : ℕ} (hk : 3 ≤ k)
    (hli : LinearIndependent ℝ (neuronActivationAE Ω θ (k - 3))) :
    Function.Surjective (relu3DDiv Ω θ k hk) := by
  intro f
  obtain ⟨w, hw⟩ := surjective_neuralExtDerivLinear_pred (by omega : 1 ≤ 3) hω hk hli
    ((neural3DEquiv3 Ω θ k hk).symm f)
  refine ⟨neural3DEquiv2 Ω θ k hk w, ?_⟩
  simp only [relu3DDiv, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, hw, LinearEquiv.apply_symm_apply]

/-- The 3D ReLU$^k$ `grad`--`curl`--`div` cochain complex (eq. (5.2)) in
`CochainComplex (ModuleCat ℝ) ℕ`. -/
def relu3DComplex (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) :
    CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of
    (fun p ↦ match p with
      | 0 => ModuleCat.of ℝ (neural3DScalarSpace Ω θ k)
      | 1 => ModuleCat.of ℝ (neural3DVectorSpace Ω θ (k - 1))
      | 2 => ModuleCat.of ℝ (neural3DVectorSpace Ω θ (k - 2))
      | 3 => ModuleCat.of ℝ (neural3DScalarSpace Ω θ (k - 3))
      | _ + 4 => ModuleCat.of ℝ PUnit)
    (fun p ↦ match p with
      | 0 => ModuleCat.ofHom (relu3DGrad Ω θ k hk)
      | 1 => ModuleCat.ofHom (relu3DCurl Ω θ k hk)
      | 2 => ModuleCat.ofHom (relu3DDiv Ω θ k hk)
      | _ + 3 => 0)
    (fun p ↦ by
      cases p with
      | zero => exact ModuleCat.hom_ext (relu3DCurl_comp_relu3DGrad Ω θ k hk)
      | succ p =>
        cases p with
        | zero => exact ModuleCat.hom_ext (relu3DDiv_comp_relu3DCurl Ω θ k hk)
        | succ p =>
          cases p with
          | zero => simp
          | succ p => simp)

@[simp]
theorem relu3DComplex_X (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) (p : ℕ) :
    (relu3DComplex Ω θ k hk).X p = match p with
      | 0 => ModuleCat.of ℝ (neural3DScalarSpace Ω θ k)
      | 1 => ModuleCat.of ℝ (neural3DVectorSpace Ω θ (k - 1))
      | 2 => ModuleCat.of ℝ (neural3DVectorSpace Ω θ (k - 2))
      | 3 => ModuleCat.of ℝ (neural3DScalarSpace Ω θ (k - 3))
      | _ + 4 => ModuleCat.of ℝ PUnit := rfl

@[simp]
theorem relu3DComplex_d (Ω : Opens (EuclideanSpace ℝ (Fin 3))) {n : ℕ}
    (θ : Fin n → EuclideanSpace ℝ (Fin 4)) (k : ℕ) (hk : 3 ≤ k) (p : ℕ) :
    (relu3DComplex Ω θ k hk).d p (p + 1) = match p with
      | 0 => ModuleCat.ofHom (relu3DGrad Ω θ k hk)
      | 1 => ModuleCat.ofHom (relu3DCurl Ω θ k hk)
      | 2 => ModuleCat.ofHom (relu3DDiv Ω θ k hk)
      | _ + 3 => 0 := by
  dsimp only [relu3DComplex]
  exact CochainComplex.of_d _ _ p

/-- Acyclicity of the 3D `grad`--`curl`--`div` complex (Proposition 5.1). -/
theorem relu3DComplex_acyclic
    {Ω : Opens (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {θ : Fin n → EuclideanSpace ℝ (Fin 4)}
    (hω : ∀ i, neuronWeight (θ i) ≠ 0) {k : ℕ} (hk : 3 ≤ k)
    (hli : LinearIndependent ℝ (neuronActivationAE Ω θ (k - 3))) :
    (relu3DComplex Ω θ k hk).Acyclic := by
  intro p
  cases p with
  | zero =>
    rw [HomologicalComplex.exactAt_iff]
    refine (ShortComplex.moduleCat_exact_iff _).mpr ?_
    have hnext : (ComplexShape.up ℕ).next 0 = 1 :=
      (ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel 0 1)
    have hf0 : (relu3DComplex Ω θ k hk).d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
      (relu3DComplex Ω θ k hk).shape _ _ (by simp)
    have hd0 : (relu3DComplex Ω θ k hk).d 0 ((ComplexShape.up ℕ).next 0) =
        (relu3DComplex Ω θ k hk).d 0 1 ≫
          eqToHom (congrArg (relu3DComplex Ω θ k hk).X hnext.symm) :=
      ((relu3DComplex Ω θ k hk).d_comp_eqToHom
        (hnext.symm : (ComplexShape.up ℕ).Rel 0 ((ComplexShape.up ℕ).next 0))
        (rfl : (ComplexShape.up ℕ).Rel 0 1)).symm
    dsimp only [HomologicalComplex.sc, HomologicalComplex.shortComplexFunctor,
      HomologicalComplex.shortComplexFunctor', HomologicalComplex.sc', ShortComplex.mk]
    rw [hf0, hd0]
    intro x hx
    refine ⟨0, ?_⟩
    change ((relu3DComplex Ω θ k hk).d 0 1 ≫
        eqToHom (congrArg (relu3DComplex Ω θ k hk).X hnext.symm)).hom x = 0 at hx
    rw [ModuleCat.hom_comp, LinearMap.comp_apply] at hx
    have hinj : Function.Injective
        (eqToHom (congrArg (relu3DComplex Ω θ k hk).X hnext.symm)).hom :=
      (Iso.toLinearEquiv
        (eqToIso (congrArg (relu3DComplex Ω θ k hk).X hnext.symm))).injective
    have hx0 : ((relu3DComplex Ω θ k hk).d 0 1).hom x = 0 :=
      hinj (hx.trans (map_zero _).symm)
    rw [relu3DComplex_d] at hx0
    dsimp only [relu3DComplex_X] at x hx0 ⊢
    have h0 : relu3DGrad Ω θ k hk x = 0 := hx0
    have hx_zero : x = 0 := relu3DGrad_injective hω hk hli (h0.trans (map_zero _).symm)
    rw [hx_zero]
    rfl
  | succ p =>
    rw [(relu3DComplex Ω θ k hk).exactAt_iff' p (p + 1) (p + 2)
      ((ComplexShape.up ℕ).prev_eq' (rfl : (ComplexShape.up ℕ).Rel p (p + 1)))
      ((ComplexShape.up ℕ).next_eq' (rfl : (ComplexShape.up ℕ).Rel (p + 1) (p + 2)))]
    refine (ShortComplex.moduleCat_exact_iff _).mpr ?_
    dsimp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', ShortComplex.mk]
    rw [relu3DComplex_d, relu3DComplex_d]
    dsimp only [relu3DComplex_X]
    cases p with
    | zero =>
      intro x hx
      have hmem : x ∈ LinearMap.range (relu3DGrad Ω θ k hk) := by
        rw [range_relu3DGrad_eq_ker_relu3DCurl hω hk hli, LinearMap.mem_ker]
        exact hx
      obtain ⟨u, hu⟩ := hmem
      exact ⟨u, hu⟩
    | succ p =>
      cases p with
      | zero =>
        intro x hx
        have hmem : x ∈ LinearMap.range (relu3DCurl Ω θ k hk) := by
          rw [range_relu3DCurl_eq_ker_relu3DDiv hω hk hli, LinearMap.mem_ker]
          exact hx
        obtain ⟨v, hv⟩ := hmem
        exact ⟨v, hv⟩
      | succ p =>
        cases p with
        | zero =>
          intro x _
          obtain ⟨w, hw⟩ := relu3DDiv_surjective hω hk hli x
          exact ⟨w, hw⟩
        | succ q =>
          intro x _
          refine ⟨0, ?_⟩
          exact Subsingleton.elim _ _

/-- Non-vacuity witness on the 3D open unit ball: two nondegenerate neurons in `ℝ^3` satisfy
`IsNondegenerateNeurons`, hence `relu3DComplex` is acyclic for every `k ≥ 3`. -/
theorem exists_nondegenerateNeurons_unitBall_three :
    ∃ θ : Fin 2 → EuclideanSpace ℝ (Fin 4),
      IsNondegenerateNeurons 3
        ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ θ ∧
      ∀ (k : ℕ) (hk : 3 ≤ k),
        (relu3DComplex
          ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ θ k hk).Acyclic := by
  let θ : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
    ![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1]
  have hnd : IsNondegenerateNeurons 3
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, Metric.isOpen_ball⟩ θ := by
    rw [isNondegenerateNeurons_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [θ]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · constructor
        · intro heq
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) heq
          simp [θ] at h0
        · intro heq
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) heq
          simp [θ] at h0
      · constructor
        · intro heq
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) heq
          simp [θ] at h0
        · intro heq
          have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) heq
          simp [θ] at h0
      · exact (hij rfl).elim
    · intro i
      refine ⟨0, ?_, ?_⟩
      · simp
      · fin_cases i <;>
          simp [θ, ridgeParam_apply, ridgeAffine_apply, neuronWeight_apply, neuronBias_def,
            PiLp.inner_apply, Fin.sum_univ_three]
  exact ⟨θ, hnd, fun k hk ↦ relu3DComplex_acyclic
    (fun i ↦ hnd.neuronWeight_ne_zero i) hk
    (linearIndependent_neuronActivationAE_of_nondegenerate hnd (k - 3))⟩

end Operators3D

end Papers.arxiv_2607_22478
