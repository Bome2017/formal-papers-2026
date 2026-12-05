module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Preiss, "A note on Rainwater's
   Theorem", arXiv:2609.36306, https://arxiv.org/abs/2609.36306v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36306.ZeroSetRegularity
public import Mathlib.Analysis.LocallyConvex.WeakDual
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.MeasureTheory.VectorMeasure.WithDensity

import PaperLib.Topology.Compactification.Realcompact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.PiSystem

/-!
# Signed Baire Measures, Weak* Topology, and the `SitsOn` Relation

Sets up the signed Baire measure spaces and weak*-topological framework of David Preiss's note
*"A note on Rainwater's Theorem"* (`arXiv:2609.36306`, Section 1):

- Signed Baire integration `baireSignedIntegral`, the canonical duality pairing `bairePairing`
  between signed Baire measures and $C_b(X, \mathbb{R})$, and its injectivity
  (`bairePairing_injective`).
- The weak*-topologized space `WeakSignedMeasure` ($\mathcal{M}_s(X)$), its Hausdorffness
  (`t2Space_weakSignedMeasure`), and its nonnegative and probability subsets `nonnegMeasures`
  ($\mathcal{M}(X)$) and `probMeasures` ($\mathcal{P}(X)$).
- The `SitsOn` relation (`SitsOn`), its total-variation characterization
  (`sitsOn_iff_totalVariation_compl`), monotonicity, and mutual singularity on disjoint Baire
  sets (`mutuallySingular_of_sitsOn_disjoint`).

## Main declarations

- `baireSignedIntegral`, `bairePairing`, `bairePairing_injective`: integration against signed
  Baire measures and duality with $C_b(X, \mathbb{R})$.
- `WeakSignedMeasure`, `toSignedMeasureEquiv`, `evalBCF`: $\mathcal{M}_s(X)$ with the weak*
  topology.
- `nonnegMeasures`, `nonnegToMeasure`, `ofFiniteBaireMeasure`, `probMeasures`: $\mathcal{M}(X)$
  and $\mathcal{P}(X)$.
- `SitsOn`, `sitsOn_iff_totalVariation_compl`, `mutuallySingular_of_sitsOn_disjoint`: Baire
  support relation.

## Source correspondence

- `Remark_on_Rainwaters_Theorem.tex:66-75` (Preliminaries): `baireSignedIntegral`,
  `nonnegMeasures`, `probMeasures`, `SitsOn`, `mutuallySingular_of_sitsOn_disjoint`.
- `Remark_on_Rainwaters_Theorem.tex:79-83` (Preliminaries): `bairePairing`, `WeakSignedMeasure`,
  `evalBCF`, `t2Space_weakSignedMeasure`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Topology

namespace Papers.arxiv_2609_36306

/-! ### 1. Signed Baire integration and the weak* topology -/

section BaireIntegralAndWeak

variable {X : Type*} [TopologicalSpace X]

/-- Integral of a function $f : X \to \mathbb{R}$ against a signed Baire measure $\mu$,
defined as $\int f\, d\mu^+ - \int f\, d\mu^-$. -/
@[expose] noncomputable def baireSignedIntegral (μ : @SignedMeasure X (TauCeti.baire X))
    (f : X → ℝ) : ℝ :=
  @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
      (@JordanDecomposition.posPart X (TauCeti.baire X)
        (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X) μ)) f -
    @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
      (@JordanDecomposition.negPart X (TauCeti.baire X)
        (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X) μ)) f

/-- Definitional formula for `baireSignedIntegral`. -/
lemma baireSignedIntegral_def (μ : @SignedMeasure X (TauCeti.baire X)) (f : X → ℝ) :
    baireSignedIntegral μ f =
      @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
          (@JordanDecomposition.posPart X (TauCeti.baire X)
            (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X) μ)) f -
        @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
          (@JordanDecomposition.negPart X (TauCeti.baire X)
            (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X) μ)) f :=
  rfl

/-- Every bounded continuous function $g : X \to_b \mathbb{R}$ is integrable with respect to any
finite Baire measure $\rho$. -/
theorem integrable_bcf_of_isFiniteMeasure (ρ : @Measure X (TauCeti.baire X))
    [@IsFiniteMeasure X (TauCeti.baire X) ρ] (g : X →ᵇ ℝ) :
    @Integrable ℝ _ _ X (TauCeti.baire X) g ρ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  refine Integrable.of_bound
    ((⟨g, g.continuous⟩ : C(X, ℝ)).measurable_baire.aestronglyMeasurable) ‖g‖ ?_
  exact ae_of_all _ fun x ↦ g.norm_coe_le_norm x

/-- Every bounded continuous function $g : X \to_b \mathbb{R}$ is integrable with respect to the
total variation of any signed Baire measure $\mu$. -/
theorem integrable_bcf_totalVariation (μ : @SignedMeasure X (TauCeti.baire X)) (g : X →ᵇ ℝ) :
    @Integrable ℝ _ _ X (TauCeti.baire X) g
      (@SignedMeasure.totalVariation X (TauCeti.baire X) μ) :=
  integrable_bcf_of_isFiniteMeasure (@SignedMeasure.totalVariation X (TauCeti.baire X) μ) g

/-- Equivalence of `baireSignedIntegral` with TauCeti's vector-measure scalar integral on bounded
continuous functions. -/
theorem baireSignedIntegral_eq_vectorIntegral (μ : @SignedMeasure X (TauCeti.baire X))
    (g : X →ᵇ ℝ) :
    baireSignedIntegral μ g =
      @VectorMeasure.integral X ℝ ℝ ℝ (TauCeti.baire X) _ _ _ _ _ _ μ g
        (ContinuousLinearMap.mul ℝ ℝ) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hμ : μ.Integrable g := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact integrable_bcf_totalVariation μ g
  exact (VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ hμ).symm

/-- `baireSignedIntegral` is linear in the signed measure on bounded continuous functions. -/
theorem baireSignedIntegral_add_measure (μ ν : @SignedMeasure X (TauCeti.baire X))
    (g : X →ᵇ ℝ) :
    baireSignedIntegral (μ + ν) g = baireSignedIntegral μ g + baireSignedIntegral ν g := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hμ : μ.Integrable g := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact integrable_bcf_totalVariation μ g
  have hν : ν.Integrable g := by
    rw [VectorMeasure.Integrable, ← SignedMeasure.totalVariation_eq_variation]
    exact integrable_bcf_totalVariation ν g
  rw [baireSignedIntegral_eq_vectorIntegral, baireSignedIntegral_eq_vectorIntegral,
    baireSignedIntegral_eq_vectorIntegral]
  exact VectorMeasure.integral_add_vectorMeasure hμ hν

/-- `baireSignedIntegral` is homogeneous in the signed measure on bounded continuous functions. -/
theorem baireSignedIntegral_smul_measure (c : ℝ) (μ : @SignedMeasure X (TauCeti.baire X))
    (g : X →ᵇ ℝ) :
    baireSignedIntegral (c • μ) g = c * baireSignedIntegral μ g := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [baireSignedIntegral_eq_vectorIntegral, baireSignedIntegral_eq_vectorIntegral]
  exact VectorMeasure.integral_smul_vectorMeasure_mul μ c g

/-- `baireSignedIntegral` is linear in bounded continuous integrands. -/
theorem baireSignedIntegral_add_bcf (μ : @SignedMeasure X (TauCeti.baire X))
    (g₁ g₂ : X →ᵇ ℝ) :
    baireSignedIntegral μ (g₁ + g₂) = baireSignedIntegral μ g₁ + baireSignedIntegral μ g₂ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hp₁ := integrable_bcf_of_isFiniteMeasure μ.toJordanDecomposition.posPart g₁
  have hp₂ := integrable_bcf_of_isFiniteMeasure μ.toJordanDecomposition.posPart g₂
  have hn₁ := integrable_bcf_of_isFiniteMeasure μ.toJordanDecomposition.negPart g₁
  have hn₂ := integrable_bcf_of_isFiniteMeasure μ.toJordanDecomposition.negPart g₂
  change (∫ x, g₁ x + g₂ x ∂μ.toJordanDecomposition.posPart) -
      (∫ x, g₁ x + g₂ x ∂μ.toJordanDecomposition.negPart) =
    ((∫ x, g₁ x ∂μ.toJordanDecomposition.posPart) -
      (∫ x, g₁ x ∂μ.toJordanDecomposition.negPart)) +
    ((∫ x, g₂ x ∂μ.toJordanDecomposition.posPart) -
      (∫ x, g₂ x ∂μ.toJordanDecomposition.negPart))
  rw [integral_add hp₁ hp₂, integral_add hn₁ hn₂]
  ring

/-- `baireSignedIntegral` is homogeneous in bounded continuous integrands. -/
theorem baireSignedIntegral_smul_bcf (μ : @SignedMeasure X (TauCeti.baire X))
    (c : ℝ) (g : X →ᵇ ℝ) :
    baireSignedIntegral μ (c • g) = c * baireSignedIntegral μ g := by
  let _ : MeasurableSpace X := TauCeti.baire X
  change (∫ x, c • g x ∂μ.toJordanDecomposition.posPart) -
      (∫ x, c • g x ∂μ.toJordanDecomposition.negPart) =
    c * ((∫ x, g x ∂μ.toJordanDecomposition.posPart) -
      (∫ x, g x ∂μ.toJordanDecomposition.negPart))
  rw [integral_smul, integral_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The absolute value of `baireSignedIntegral μ f` is bounded by `∫ |f| d|μ|` when $f$ is
integrable with respect to $|\mu|$. -/
theorem abs_baireSignedIntegral_le_totalVariation (μ : @SignedMeasure X (TauCeti.baire X))
    {f : X → ℝ}
    (hf : @Integrable ℝ _ _ X (TauCeti.baire X) f
      (@SignedMeasure.totalVariation X (TauCeti.baire X) μ)) :
    |baireSignedIntegral μ f| ≤
      @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X)
        (@SignedMeasure.totalVariation X (TauCeti.baire X) μ) (fun x ↦ |f x|) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have htv : μ.totalVariation =
      μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart :=
    rfl
  rw [htv] at hf ⊢
  have hp : Integrable f μ.toJordanDecomposition.posPart := hf.left_of_add_measure
  have hn : Integrable f μ.toJordanDecomposition.negPart := hf.right_of_add_measure
  rw [baireSignedIntegral_def, integral_add_measure hp.abs hn.abs]
  calc |∫ x, f x ∂μ.toJordanDecomposition.posPart - ∫ x, f x ∂μ.toJordanDecomposition.negPart|
      ≤ |∫ x, f x ∂μ.toJordanDecomposition.posPart| +
          |∫ x, f x ∂μ.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ (∫ x, |f x| ∂μ.toJordanDecomposition.posPart) +
          (∫ x, |f x| ∂μ.toJordanDecomposition.negPart) :=
        add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs

/-- On bounded continuous functions, $|\mu(g)| \le \|\mu\| \, \|g\|$. -/
theorem abs_baireSignedIntegral_le (μ : @SignedMeasure X (TauCeti.baire X)) (g : X →ᵇ ℝ) :
    |baireSignedIntegral μ g| ≤
      (@SignedMeasure.radonNorm X (TauCeti.baire X) μ) * ‖g‖ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have h1 := abs_baireSignedIntegral_le_totalVariation μ (integrable_bcf_totalVariation μ g)
  have h2 : (∫ x, |g x| ∂μ.totalVariation) ≤ ∫ _ : X, ‖g‖ ∂μ.totalVariation := by
    refine integral_mono (integrable_bcf_totalVariation μ g).abs (integrable_const ‖g‖) fun x ↦ ?_
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm x
  calc |baireSignedIntegral μ g|
      ≤ ∫ x, |g x| ∂μ.totalVariation := h1
    _ ≤ ∫ _ : X, ‖g‖ ∂μ.totalVariation := h2
    _ = μ.radonNorm * ‖g‖ := by
        rw [integral_const, smul_eq_mul, SignedMeasure.radonNorm_def, mul_comm]

/-- Integrating the constant $1$ against a signed Baire measure gives its total mass. -/
theorem baireSignedIntegral_const_one (μ : @SignedMeasure X (TauCeti.baire X)) :
    baireSignedIntegral μ 1 = μ Set.univ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have h1 : (1 : X → ℝ) = fun _ ↦ (1 : ℝ) := rfl
  rw [baireSignedIntegral_def, h1, integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← μ.apply_eq_posPart_real_sub_negPart_real MeasurableSet.univ]

variable (X) in
/-- The canonical duality pairing $\mathcal{M}_s(X) \times C_b(X, \mathbb{R}) \to \mathbb{R}$
given by $(\mu, g) \mapsto \int g\, d\mu$. -/
@[expose] noncomputable def bairePairing :
    (@SignedMeasure X (TauCeti.baire X)) →ₗ[ℝ] (X →ᵇ ℝ) →ₗ[ℝ] ℝ where
  toFun μ :=
    { toFun := fun g ↦ baireSignedIntegral μ g
      map_add' := baireSignedIntegral_add_bcf μ
      map_smul' := fun c g ↦ by simpa using baireSignedIntegral_smul_bcf μ c g }
  map_add' μ ν := by ext g; exact baireSignedIntegral_add_measure μ ν g
  map_smul' c μ := by ext g; simpa using baireSignedIntegral_smul_measure c μ g

@[simp, grind =]
theorem bairePairing_apply (μ : @SignedMeasure X (TauCeti.baire X)) (g : X →ᵇ ℝ) :
    bairePairing X μ g = baireSignedIntegral μ g :=
  rfl

/-- Two signed Baire measures that agree on all bounded continuous functions are equal. -/
theorem bairePairing_injective : Function.Injective (bairePairing X) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [injective_iff_map_eq_zero]
  intro σ hσ
  have heq_bcf : ∀ g : X →ᵇ ℝ,
      (∫ x, g x ∂σ.toJordanDecomposition.posPart) =
        ∫ x, g x ∂σ.toJordanDecomposition.negPart := fun g ↦ by
    have h0 := DFunLike.congr_fun hσ g
    simp only [bairePairing_apply, baireSignedIntegral_def, LinearMap.zero_apply,
      sub_eq_zero] at h0
    exact h0
  have huniv : σ.toJordanDecomposition.posPart Set.univ =
      σ.toJordanDecomposition.negPart Set.univ := by
    have h1 := heq_bcf 1
    simp only [FunLike.coe_one, Pi.one_apply, integral_const, smul_eq_mul, mul_one] at h1
    exact (measureReal_eq_measureReal_iff).mp h1
  have hzero : ∀ Z ∈ TopologicalSpace.zeroSets X,
      σ.toJordanDecomposition.posPart Z = σ.toJordanDecomposition.negPart Z := fun Z hZ ↦ by
    obtain ⟨f, hf⟩ := TopologicalSpace.mem_zeroSets_iff_exists_unitInterval.mp hZ
    let g : ℕ → X →ᵇ ℝ := fun n ↦
      BoundedContinuousFunction.mkOfBound
        ⟨fun x ↦ max 0 (1 - ((n : ℝ) + 1) * (f x : ℝ)),
          continuous_const.max (continuous_const.sub
            (continuous_const.mul (continuous_subtype_val.comp f.continuous)))⟩
        1 fun x y ↦ by
          dsimp only [ContinuousMap.coe_mk]
          have hfx0 : (0 : ℝ) ≤ f x := (f x).2.1
          have hfy0 : (0 : ℝ) ≤ f y := (f y).2.1
          have hx_nn : 0 ≤ max (0 : ℝ) (1 - ((n : ℝ) + 1) * f x) := le_max_left _ _
          have hy_nn : 0 ≤ max (0 : ℝ) (1 - ((n : ℝ) + 1) * f y) := le_max_left _ _
          have hx_le : max (0 : ℝ) (1 - ((n : ℝ) + 1) * f x) ≤ 1 :=
            max_le zero_le_one (by nlinarith)
          have hy_le : max (0 : ℝ) (1 - ((n : ℝ) + 1) * f y) ≤ 1 :=
            max_le zero_le_one (by nlinarith)
          rw [Real.dist_eq, abs_le]
          constructor <;> linarith
    have hg_bound : ∀ (n : ℕ) (x : X), ‖g n x‖ ≤ (1 : ℝ) := fun n x ↦ by
      dsimp only [g, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (by have := (f x).2.1; nlinarith)
    have hg_meas : ∀ n, AEStronglyMeasurable (g n) σ.toJordanDecomposition.posPart := fun n ↦
      (⟨g n, (g n).continuous⟩ : C(X, ℝ)).measurable_baire.aestronglyMeasurable
    have hg_meas' : ∀ n, AEStronglyMeasurable (g n) σ.toJordanDecomposition.negPart := fun n ↦
      (⟨g n, (g n).continuous⟩ : C(X, ℝ)).measurable_baire.aestronglyMeasurable
    have htend_pt : ∀ x : X,
        Tendsto (fun n : ℕ ↦ g n x) atTop (𝓝 (Z.indicator 1 x)) := fun x ↦ by
      by_cases hx : x ∈ Z
      · have hfx : (f x : ℝ) = 0 := by
          rw [hf, mem_preimage, mem_singleton_iff] at hx
          exact congrArg Subtype.val hx
        rw [indicator_of_mem hx, Pi.one_apply]
        have heq : (fun n : ℕ ↦ g n x) = fun _ ↦ (1 : ℝ) := by
          ext n; simp [g, hfx]
        rw [heq]
        exact tendsto_const_nhds
      · have hfx : 0 < (f x : ℝ) := lt_of_le_of_ne (f x).2.1 fun h0 ↦
          hx (by rw [hf]; exact Subtype.ext h0.symm)
        rw [indicator_of_notMem hx]
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / (f x : ℝ))
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have h1 : 1 < ((n : ℝ) + 1) * (f x : ℝ) := by
          have hN' : 1 / (f x : ℝ) < (n : ℝ) + 1 :=
            hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
          exact (div_lt_iff₀ hfx).mp hN'
        simp [g, max_eq_left (by linarith : 1 - ((n : ℝ) + 1) * (f x : ℝ) ≤ 0)]
    have hlim_pos := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hg_meas (integrable_const 1) (fun n ↦ ae_of_all _ (hg_bound n)) (ae_of_all _ htend_pt)
    have hlim_neg := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hg_meas' (integrable_const 1) (fun n ↦ ae_of_all _ (hg_bound n)) (ae_of_all _ htend_pt)
    have heq_lim : (∫ x, Z.indicator 1 x ∂σ.toJordanDecomposition.posPart) =
        ∫ x, Z.indicator 1 x ∂σ.toJordanDecomposition.negPart :=
      tendsto_nhds_unique (by simpa only [heq_bcf] using hlim_pos) hlim_neg
    have hZ_meas : MeasurableSet[TauCeti.baire X] Z := measurableSet_baire_of_mem_zeroSets hZ
    rw [integral_indicator_one hZ_meas, integral_indicator_one hZ_meas] at heq_lim
    exact (measureReal_eq_measureReal_iff).mp heq_lim
  have hpi : IsPiSystem (TopologicalSpace.zeroSets X) := fun _ hA _ hB _ ↦
    TopologicalSpace.inter_mem_zeroSets hA hB
  have hpos_eq_neg : σ.toJordanDecomposition.posPart = σ.toJordanDecomposition.negPart :=
    MeasureTheory.ext_of_generate_finite (TopologicalSpace.zeroSets X)
      (generateFrom_zeroSets_eq_baire X).symm hpi hzero huniv
  ext E hE
  rw [← σ.toSignedMeasure_toJordanDecomposition, JordanDecomposition.toSignedMeasure,
    sub_apply, Measure.toSignedMeasure_apply_measurable hE,
    Measure.toSignedMeasure_apply_measurable hE, hpos_eq_neg, sub_self, zero_apply]

variable (X) in
/-- The space $\mathcal{M}_s(X)$ of signed Baire measures on $X$, equipped with the weak*
topology generated by integration against bounded continuous functions $C_b(X, \mathbb{R})$. -/
abbrev WeakSignedMeasure : Type _ :=
  WeakBilin (bairePairing X)

variable (X) in
/-- The canonical $\mathbb{R}$-linear equivalence between `WeakSignedMeasure X` and
`@SignedMeasure X (TauCeti.baire X)`. -/
@[expose] noncomputable def toSignedMeasureEquiv :
    WeakSignedMeasure X ≃ₗ[ℝ] @SignedMeasure X (TauCeti.baire X) :=
  LinearEquiv.refl ℝ _

@[simp]
theorem toSignedMeasureEquiv_symm_apply_self (μ : WeakSignedMeasure X) :
    (toSignedMeasureEquiv X).symm (toSignedMeasureEquiv X μ) = μ :=
  rfl

@[simp]
theorem toSignedMeasureEquiv_apply_symm (μ : @SignedMeasure X (TauCeti.baire X)) :
    toSignedMeasureEquiv X ((toSignedMeasureEquiv X).symm μ) = μ :=
  rfl

/-- Weak* evaluation of $\mu \in \mathcal{M}_s(X)$ on $g \in C_b(X, \mathbb{R})$. -/
@[expose] noncomputable def evalBCF (μ : WeakSignedMeasure X) (g : X →ᵇ ℝ) : ℝ :=
  bairePairing X (toSignedMeasureEquiv X μ) g

lemma evalBCF_def (μ : WeakSignedMeasure X) (g : X →ᵇ ℝ) :
    evalBCF μ g = bairePairing X (toSignedMeasureEquiv X μ) g :=
  rfl

theorem evalBCF_apply (μ : WeakSignedMeasure X) (g : X →ᵇ ℝ) :
    evalBCF μ g = baireSignedIntegral (toSignedMeasureEquiv X μ) g :=
  rfl

@[simp]
theorem evalBCF_add (μ ν : WeakSignedMeasure X) (g : X →ᵇ ℝ) :
    evalBCF (μ + ν) g = evalBCF μ g + evalBCF ν g := by
  simp [evalBCF_apply, baireSignedIntegral_add_measure]

@[simp]
theorem evalBCF_smul (c : ℝ) (μ : WeakSignedMeasure X) (g : X →ᵇ ℝ) :
    evalBCF (c • μ) g = c * evalBCF μ g := by
  simp [evalBCF_apply, baireSignedIntegral_smul_measure]

@[simp]
theorem evalBCF_zero (g : X →ᵇ ℝ) : evalBCF (0 : WeakSignedMeasure X) g = 0 := by
  rw [← zero_smul ℝ (0 : WeakSignedMeasure X), evalBCF_smul, zero_mul]

@[simp]
theorem evalBCF_neg (μ : WeakSignedMeasure X) (g : X →ᵇ ℝ) :
    evalBCF (-μ) g = -evalBCF μ g := by
  have hneg : (-μ : WeakSignedMeasure X) = (-1 : ℝ) • μ := (neg_one_smul ℝ μ).symm
  rw [hneg, evalBCF_smul, neg_one_mul]

@[simp]
theorem evalBCF_sub (μ ν : WeakSignedMeasure X) (g : X →ᵇ ℝ) :
    evalBCF (μ - ν) g = evalBCF μ g - evalBCF ν g := by
  rw [sub_eq_add_neg, evalBCF_add, evalBCF_neg, sub_eq_add_neg]

theorem evalBCF_add_bcf (μ : WeakSignedMeasure X) (g₁ g₂ : X →ᵇ ℝ) :
    evalBCF μ (g₁ + g₂) = evalBCF μ g₁ + evalBCF μ g₂ := by
  simp [evalBCF_apply, baireSignedIntegral_add_bcf]

theorem evalBCF_smul_bcf (μ : WeakSignedMeasure X) (c : ℝ) (g : X →ᵇ ℝ) :
    evalBCF μ (c • g) = c * evalBCF μ g := by
  simp [evalBCF_apply, baireSignedIntegral_smul_bcf]

/-- Weak* evaluation at $g \in C_b(X, \mathbb{R})$ is continuous on `WeakSignedMeasure X`. -/
@[fun_prop]
theorem continuous_evalBCF (g : X →ᵇ ℝ) :
    Continuous (fun μ : WeakSignedMeasure X ↦ evalBCF μ g) :=
  WeakBilin.eval_continuous (bairePairing X) g

/-- Continuity of maps into `WeakSignedMeasure X` reduces to continuity of pairing with all
$g \in C_b(X, \mathbb{R})$. -/
theorem continuous_weakSignedMeasure_iff {T : Type*} [TopologicalSpace T]
    {f : T → WeakSignedMeasure X} :
    Continuous f ↔ ∀ g : X →ᵇ ℝ, Continuous (fun t ↦ evalBCF (f t) g) :=
  ⟨fun hf g ↦ (continuous_evalBCF g).comp hf,
    fun h ↦ WeakBilin.continuous_of_continuous_eval (bairePairing X) h⟩

/-- Convergence in `WeakSignedMeasure X` is pointwise convergence on $C_b(X, \mathbb{R})$. -/
theorem tendsto_weakSignedMeasure_iff {ι : Type*} {l : Filter ι} {f : ι → WeakSignedMeasure X}
    {μ : WeakSignedMeasure X} :
    Tendsto f l (𝓝 μ) ↔ ∀ g : X →ᵇ ℝ, Tendsto (fun i ↦ evalBCF (f i) g) l (𝓝 (evalBCF μ g)) :=
  WeakBilin.tendsto_iff_forall_eval_tendsto (bairePairing X) bairePairing_injective

variable (X) in
/-- `WeakSignedMeasure X` is Hausdorff (`T2Space`) under the weak* topology. -/
theorem t2Space_weakSignedMeasure :
    T2Space (WeakSignedMeasure X) :=
  (WeakBilin.isEmbedding bairePairing_injective).t2Space

variable (X) in
scoped instance instT2SpaceWeakSignedMeasure :
    T2Space (WeakSignedMeasure X) :=
  t2Space_weakSignedMeasure X

end BaireIntegralAndWeak

/-! ### 2. $\mathcal{M}(X)$, $\mathcal{P}(X)$, and the `SitsOn` relation -/

section SubsetsAndSupport

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- The cone $\mathcal{M}(X) \subset \mathcal{M}_s(X)$ of nonnegative finite Baire measures. -/
@[expose] def nonnegMeasures : Set (WeakSignedMeasure X) :=
  {μ : WeakSignedMeasure X | ∀ E : Set X, MeasurableSet[TauCeti.baire X] E →
    0 ≤ (toSignedMeasureEquiv X μ) E}

lemma nonnegMeasures_def :
    nonnegMeasures X = {μ : WeakSignedMeasure X |
      ∀ E : Set X, MeasurableSet[TauCeti.baire X] E → 0 ≤ (toSignedMeasureEquiv X μ) E} :=
  rfl

theorem mem_nonnegMeasures_iff {μ : WeakSignedMeasure X} :
    μ ∈ nonnegMeasures X ↔ ∀ E : Set X, MeasurableSet[TauCeti.baire X] E →
      0 ≤ (toSignedMeasureEquiv X μ) E :=
  Iff.rfl

/-- A signed Baire measure belongs to `nonnegMeasures X` iff its Jordan negative part vanishes. -/
theorem mem_nonnegMeasures_iff_negPart_eq_zero {μ : WeakSignedMeasure X} :
    μ ∈ nonnegMeasures X ↔
      @JordanDecomposition.negPart X (TauCeti.baire X)
        (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X)
          (toSignedMeasureEquiv X μ)) = 0 := by
  let _ : MeasurableSpace X := TauCeti.baire X
  constructor
  · intro hnn
    obtain ⟨i, hi_meas, -, hi_neg, _, hneg_eq⟩ :=
      (toSignedMeasureEquiv X μ).toJordanDecomposition_spec
    have h0 : (toSignedMeasureEquiv X μ) iᶜ ≤ 0 := by
      have hrest := hi_neg iᶜ hi_meas.compl
      simp only [VectorMeasure.restrict_apply, hi_meas.compl, inter_self] at hrest
      exact hrest
    have h1 : 0 ≤ (toSignedMeasureEquiv X μ) iᶜ := hnn iᶜ hi_meas.compl
    have hzero : (toSignedMeasureEquiv X μ) iᶜ = 0 := le_antisymm h0 h1
    ext s hs
    have hle : (toSignedMeasureEquiv X μ).toJordanDecomposition.negPart s ≤
        (toSignedMeasureEquiv X μ).toJordanDecomposition.negPart iᶜ := by
      rw [hneg_eq, SignedMeasure.toMeasureOfLEZero_apply _ hi_neg hi_meas.compl hs,
        SignedMeasure.toMeasureOfLEZero_apply _ hi_neg hi_meas.compl hi_meas.compl]
      refine ENNReal.coe_le_coe.mpr (Subtype.mk_le_mk.mpr ?_)
      have hnon : 0 ≤ -(toSignedMeasureEquiv X μ) (iᶜ ∩ s) := by
        have hrest := hi_neg (iᶜ ∩ s) (hi_meas.compl.inter hs)
        simp only [VectorMeasure.restrict_apply, hi_meas.compl, hi_meas.compl.inter hs,
          inter_eq_left.mpr inter_subset_left] at hrest
        exact neg_nonneg.mpr hrest
      have hnon' : 0 ≤ -(toSignedMeasureEquiv X μ) (iᶜ \ s) := by
        have hrest := hi_neg (iᶜ \ s) (hi_meas.compl.diff hs)
        simp only [VectorMeasure.restrict_apply, hi_meas.compl, hi_meas.compl.diff hs,
          inter_eq_left.mpr sdiff_subset] at hrest
        exact neg_nonneg.mpr hrest
      have hsplit : (toSignedMeasureEquiv X μ) iᶜ =
          (toSignedMeasureEquiv X μ) (iᶜ ∩ s) + (toSignedMeasureEquiv X μ) (iᶜ \ s) := by
        rw [← VectorMeasure.of_union disjoint_inf_sdiff (hi_meas.compl.inter hs)
          (hi_meas.compl.diff hs), inter_union_sdiff iᶜ s]
      rw [inter_self]
      linarith
    have hneg_univ : (toSignedMeasureEquiv X μ).toJordanDecomposition.negPart iᶜ = 0 := by
      rw [hneg_eq, SignedMeasure.toMeasureOfLEZero_apply _ hi_neg hi_meas.compl hi_meas.compl]
      simp [hzero]
    rw [hneg_univ] at hle
    exact (nonpos_iff_eq_zero.mp hle).trans (by simp)
  · intro hneg E hE
    rw [← (toSignedMeasureEquiv X μ).toSignedMeasure_toJordanDecomposition,
      JordanDecomposition.toSignedMeasure, sub_apply,
      Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE, hneg]
    simp [Measure.real]

/-- Coerce a nonnegative signed Baire measure to its underlying finite positive Baire measure. -/
@[expose] noncomputable def nonnegToMeasure {μ : WeakSignedMeasure X}
    (_ : μ ∈ nonnegMeasures X) :
    @Measure X (TauCeti.baire X) :=
  @JordanDecomposition.posPart X (TauCeti.baire X)
    (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X) (toSignedMeasureEquiv X μ))

lemma nonnegToMeasure_def {μ : WeakSignedMeasure X} (hμ : μ ∈ nonnegMeasures X) :
    nonnegToMeasure hμ =
      @JordanDecomposition.posPart X (TauCeti.baire X)
        (@SignedMeasure.toJordanDecomposition X (TauCeti.baire X) (toSignedMeasureEquiv X μ)) :=
  rfl

theorem isFiniteMeasure_nonnegToMeasure {μ : WeakSignedMeasure X} (hμ : μ ∈ nonnegMeasures X) :
    @IsFiniteMeasure X (TauCeti.baire X) (nonnegToMeasure hμ) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [nonnegToMeasure_def]; infer_instance

theorem toSignedMeasure_eq_nonnegToMeasure {μ : WeakSignedMeasure X} (hμ : μ ∈ nonnegMeasures X) :
    toSignedMeasureEquiv X μ =
      @Measure.toSignedMeasure X (TauCeti.baire X) (nonnegToMeasure hμ)
        (isFiniteMeasure_nonnegToMeasure hμ) := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hneg := mem_nonnegMeasures_iff_negPart_eq_zero.mp hμ
  ext E hE
  rw [← (toSignedMeasureEquiv X μ).toSignedMeasure_toJordanDecomposition,
    JordanDecomposition.toSignedMeasure, sub_apply,
    Measure.toSignedMeasure_apply_measurable hE,
    Measure.toSignedMeasure_apply_measurable hE,
    @Measure.toSignedMeasure_apply_measurable X (TauCeti.baire X) (nonnegToMeasure hμ)
      (isFiniteMeasure_nonnegToMeasure hμ) E hE, hneg, nonnegToMeasure_def]
  simp [Measure.real]

theorem totalVariation_eq_nonnegToMeasure {μ : WeakSignedMeasure X} (hμ : μ ∈ nonnegMeasures X) :
    @SignedMeasure.totalVariation X (TauCeti.baire X) (toSignedMeasureEquiv X μ) =
      nonnegToMeasure hμ := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have htv : (toSignedMeasureEquiv X μ).totalVariation =
      (toSignedMeasureEquiv X μ).toJordanDecomposition.posPart +
        (toSignedMeasureEquiv X μ).toJordanDecomposition.negPart := rfl
  rw [htv, mem_nonnegMeasures_iff_negPart_eq_zero.mp hμ, add_zero, nonnegToMeasure_def]

@[simp]
theorem evalBCF_nonneg_of_nonneg {μ : WeakSignedMeasure X} (hμ : μ ∈ nonnegMeasures X)
    {g : X →ᵇ ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ evalBCF μ g := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [evalBCF_apply, baireSignedIntegral_def, mem_nonnegMeasures_iff_negPart_eq_zero.mp hμ,
    integral_zero_measure, sub_zero]
  exact integral_nonneg hg

theorem evalBCF_mono_of_nonneg {μ : WeakSignedMeasure X} (hμ : μ ∈ nonnegMeasures X)
    {g₁ g₂ : X →ᵇ ℝ} (hle : ∀ x, g₁ x ≤ g₂ x) :
    evalBCF μ g₁ ≤ evalBCF μ g₂ := by
  have hdiff : 0 ≤ evalBCF μ (g₂ - g₁) := evalBCF_nonneg_of_nonneg hμ fun x ↦ sub_nonneg.mpr (hle x)
  rw [show g₂ - g₁ = g₂ + (-1 : ℝ) • g₁ by ext x; simp [sub_eq_add_neg],
    evalBCF_add_bcf, evalBCF_smul_bcf] at hdiff
  linarith

/-- Embed a finite nonnegative Baire measure into `WeakSignedMeasure X`. -/
@[expose] noncomputable def ofFiniteBaireMeasure (ρ : @Measure X (TauCeti.baire X))
    [@IsFiniteMeasure X (TauCeti.baire X) ρ] : WeakSignedMeasure X :=
  (toSignedMeasureEquiv X).symm (@Measure.toSignedMeasure X (TauCeti.baire X) ρ _)

lemma ofFiniteBaireMeasure_def (ρ : @Measure X (TauCeti.baire X))
    [@IsFiniteMeasure X (TauCeti.baire X) ρ] :
    ofFiniteBaireMeasure ρ =
      (toSignedMeasureEquiv X).symm (@Measure.toSignedMeasure X (TauCeti.baire X) ρ _) :=
  rfl

@[simp]
theorem ofFiniteBaireMeasure_mem_nonnegMeasures (ρ : @Measure X (TauCeti.baire X))
    [@IsFiniteMeasure X (TauCeti.baire X) ρ] :
    ofFiniteBaireMeasure ρ ∈ nonnegMeasures X := by
  let _ : MeasurableSpace X := TauCeti.baire X
  intro E hE
  rw [ofFiniteBaireMeasure_def, LinearEquiv.apply_symm_apply,
    Measure.toSignedMeasure_apply_measurable hE]
  exact measureReal_nonneg

@[simp]
theorem evalBCF_ofFiniteBaireMeasure (ρ : @Measure X (TauCeti.baire X))
    [@IsFiniteMeasure X (TauCeti.baire X) ρ] (g : X →ᵇ ℝ) :
    evalBCF (ofFiniteBaireMeasure ρ) g =
      @MeasureTheory.integral X ℝ _ _ (TauCeti.baire X) ρ g := by
  let _ : MeasurableSpace X := TauCeti.baire X
  have hjd : (@Measure.toSignedMeasure X (TauCeti.baire X) ρ _).toJordanDecomposition =
      ⟨ρ, 0, Measure.MutuallySingular.zero_right⟩ :=
    SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure])
  simp [evalBCF_apply, baireSignedIntegral_def, ofFiniteBaireMeasure_def, hjd]

variable (X) in
/-- The set $\mathcal{P}(X) \subset \mathcal{M}(X)$ of Baire probability measures on $X$. -/
@[expose] def probMeasures : Set (WeakSignedMeasure X) :=
  {μ ∈ nonnegMeasures X | (toSignedMeasureEquiv X μ) Set.univ = 1}

lemma probMeasures_def :
    probMeasures X = {μ ∈ nonnegMeasures X | (toSignedMeasureEquiv X μ) Set.univ = 1} :=
  rfl

@[simp, grind =]
theorem mem_probMeasures_iff {μ : WeakSignedMeasure X} :
    μ ∈ probMeasures X ↔ μ ∈ nonnegMeasures X ∧ (toSignedMeasureEquiv X μ) Set.univ = 1 :=
  Iff.rfl

/-- A signed Baire measure $\mu$ *sits on* a Baire set $B \subseteq X$ if $\mu(E) = 0$ for every
Baire subset $E \subseteq X \setminus B$. -/
@[expose] def SitsOn (μ : @SignedMeasure X (TauCeti.baire X)) (B : Set X) : Prop :=
  MeasurableSet[TauCeti.baire X] B ∧
    ∀ E ⊆ Bᶜ, MeasurableSet[TauCeti.baire X] E → μ E = 0

lemma sitsOn_def (μ : @SignedMeasure X (TauCeti.baire X)) (B : Set X) :
    SitsOn μ B = (MeasurableSet[TauCeti.baire X] B ∧
      ∀ E ⊆ Bᶜ, MeasurableSet[TauCeti.baire X] E → μ E = 0) :=
  rfl

@[simp, grind =]
theorem sitsOn_iff {μ : @SignedMeasure X (TauCeti.baire X)} {B : Set X} :
    SitsOn μ B ↔ MeasurableSet[TauCeti.baire X] B ∧
      ∀ E ⊆ Bᶜ, MeasurableSet[TauCeti.baire X] E → μ E = 0 :=
  Iff.rfl

/-- A signed Baire measure $\mu$ sits on a Baire set $B$ if and only if
$|\mu|(X \setminus B) = 0$. -/
theorem sitsOn_iff_totalVariation_compl {μ : @SignedMeasure X (TauCeti.baire X)} {B : Set X} :
    SitsOn μ B ↔ MeasurableSet[TauCeti.baire X] B ∧
      @Measure.toOuterMeasure X (TauCeti.baire X)
        (@SignedMeasure.totalVariation X (TauCeti.baire X) μ) Bᶜ = 0 := by
  let _ : MeasurableSpace X := TauCeti.baire X
  change SitsOn μ B ↔ MeasurableSet B ∧ μ.totalVariation Bᶜ = 0
  constructor
  · rintro ⟨hB, hvan⟩
    refine ⟨hB, ?_⟩
    obtain ⟨i, hi_meas, hi_pos, hi_neg, hpos_eq, hneg_eq⟩ := μ.toJordanDecomposition_spec
    have hpos_c : μ.toJordanDecomposition.posPart Bᶜ = 0 := by
      rw [hpos_eq, SignedMeasure.toMeasureOfZeroLE_apply _ hi_pos hi_meas hB.compl]
      have hv : μ (i ∩ Bᶜ) = 0 := hvan _ inter_subset_right (hi_meas.inter hB.compl)
      simp [hv]
    have hneg_c : μ.toJordanDecomposition.negPart Bᶜ = 0 := by
      rw [hneg_eq, SignedMeasure.toMeasureOfLEZero_apply _ hi_neg hi_meas.compl hB.compl]
      have hv : μ (iᶜ ∩ Bᶜ) = 0 := hvan _ inter_subset_right (hi_meas.compl.inter hB.compl)
      simp [hv]
    have htv : μ.totalVariation =
        μ.toJordanDecomposition.posPart + μ.toJordanDecomposition.negPart := rfl
    rw [htv, add_apply, hpos_c, hneg_c, add_zero]
  · rintro ⟨hB, htv⟩
    refine ⟨hB, fun E hE_sub hE_meas ↦ ?_⟩
    exact μ.null_of_totalVariation_zero (measure_mono_null hE_sub htv)

/-- `SitsOn` is monotone with respect to Baire supersets. -/
theorem SitsOn.mono {μ : @SignedMeasure X (TauCeti.baire X)} {B₁ B₂ : Set X}
    (h : SitsOn μ B₁) (hB₂ : MeasurableSet[TauCeti.baire X] B₂) (hsub : B₁ ⊆ B₂) :
    SitsOn μ B₂ :=
  ⟨hB₂, fun E hE ↦ h.2 E (hE.trans (compl_subset_compl.mpr hsub))⟩

/-- Signed measures sitting on disjoint Baire sets are mutually singular. -/
theorem mutuallySingular_of_sitsOn_disjoint {μ ν : @SignedMeasure X (TauCeti.baire X)}
    {B₁ B₂ : Set X} (h₁ : SitsOn μ B₁) (h₂ : SitsOn ν B₂) (hdisj : Disjoint B₁ B₂) :
    μ ⟂ᵥ ν := by
  let _ : MeasurableSpace X := TauCeti.baire X
  rw [SignedMeasure.mutuallySingular_iff]
  refine ⟨B₁ᶜ, h₁.1.compl, (sitsOn_iff_totalVariation_compl.mp h₁).2, ?_⟩
  rw [compl_compl]
  exact measure_mono_null hdisj.subset_compl_right
    (sitsOn_iff_totalVariation_compl.mp h₂).2

end SubsetsAndSupport

end Papers.arxiv_2609_36306
