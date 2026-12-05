module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kennerberg, "An Extremal
   Reconstruction Principle under Covariance Domination", arXiv:2602.03330v2,
   https://arxiv.org/abs/2602.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SecondMoment
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Source Spaces, Representation Systems, and Covariance Stability Sets

This module develops the foundational objects and operator-order definitions for extremal
reconstruction under covariance domination (`arXiv:2602.03330v2`):

1. **Hilbert–Schmidt operator-norm domination**
   (`ContinuousLinearMap.opNorm_le_hilbertSchmidtNorm`): bounds the operator norm of a real
   Hilbert–Schmidt operator by its Hilbert–Schmidt norm.
2. **Multivariate $L^2$ source spaces** (`SourceSpace`, `sourceSpace_inner_eq`, `coordProj`,
   `coordEmbed`): formalizes $\mathcal{V} = L^2(\Omega; \mathbb{H}_o^d)$ with its Hilbert-sum
   inner product, coordinate projections $\pi_i$, canonical coordinate embeddings $\iota_i$,
   adjoint identities $\pi_i^\dagger = \iota_i$ and $\iota_i^\dagger = \pi_i$, and coordinate
   resolution of the identity.
3. **Linear representation systems, baselines, and cost functionals** (`RepresentationSystem`,
   `RepresentationSystem.auxOp`, `RepresentationSystem.fullOp`,
   `RepresentationSystem.residualMap`, `RepresentationSystem.canonical`, `targetOut`, `auxOut`,
   `residualOut`, `costFunctional`, `IsAdmissibleBaseline`): formalizes
   $\tilde{\mathcal{S}} = (\mathcal{S}_1, J\mathcal{S}_2)$, induced outputs
   $(Y^A, X^A) = \tilde{\mathcal{S}}(A + \xi^A)$, admissible second-order baseline assignments
   ($\Sigma_{\xi^A} = \Sigma_\xi$ and $\Sigma_{A, \xi^A} = 0$), and the quadratic reconstruction
   cost $R_A(T) = \int_\Omega \|Y^A - T(X^A)\|_{\mathbb{H}_o}^2 \, d\mu$ under standard Lean
   axioms.
4. **Covariance-domination stability sets** (`stabilitySet`, `mem_stabilitySet_iff`,
   `stabilitySet_eq_covOp_le`, `self_mem_stabilitySet`, `stabilitySet_mono`): defines
   $C_{\mathcal{A}}(A) = \{A' \in \mathcal{A} \mid \Sigma_{A'} \preceq \Sigma_A\}$ via Bochner
   second-moment operators.

## Main declarations

* `Papers.«arxiv-2602.03330».SourceSpace`, `Papers.«arxiv-2602.03330».coordProj`,
  `Papers.«arxiv-2602.03330».coordEmbed`
* `Papers.«arxiv-2602.03330».RepresentationSystem`,
  `Papers.«arxiv-2602.03330».targetOut`, `Papers.«arxiv-2602.03330».auxOut`,
  `Papers.«arxiv-2602.03330».residualOut`, `Papers.«arxiv-2602.03330».costFunctional`,
  `Papers.«arxiv-2602.03330».IsAdmissibleBaseline`
* `Papers.«arxiv-2602.03330».stabilitySet`,
  `Papers.«arxiv-2602.03330».stabilitySet_eq_covOp_le`

## Source correspondence

* `SIMA__11_.tex` (`arXiv:2602.03330v2`): Section 1.1 (`sec:sfr`, Preliminaries) and
  Section 2 (`sec:worstrisk`, Definition 2.1 `ShiftDef` / equation `ShiftSet` and Remark 2.2).
-/

public section

noncomputable section

open Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal InnerProduct InnerProductSpace InnerProductSpace.StrongDual lp

namespace Papers.arxiv_2602_03330

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
      clear ih ha ha_int hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        simp_rw [Finset.sum_insert hb]
        exact (hs_int b (Finset.mem_insert_self b t)).add
          (iht fun i hi ↦ hs_int i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add ha_int hsum_int, ih hs_int]

private lemma piLp_sum_apply {Ho : Type*} [NormedAddCommGroup Ho]
    {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → WithLp 2 (Fin d → Ho)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

/-! ### Part 1: Hilbert–Schmidt operator-norm domination -/

/-- The operator norm of a real Hilbert–Schmidt operator is dominated by its Hilbert–Schmidt
norm. -/
theorem ContinuousLinearMap.opNorm_le_hilbertSchmidtNorm
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (T : TauCeti.HilbertSchmidtOp ℝ E F) :
    ‖T.toContinuousLinearMap‖ ≤ ‖T‖ :=
  TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le T

/-! ### Part 2: Multivariate $L^2$ source spaces, projections, and embeddings -/

section SourceSpace

/-- Multivariate $L^2$ source space $\mathcal{V} = L^2(\Omega; \mathbb{H}_o^d)$ equipped with the
Hilbert-sum inner product across the $d$ coordinates. -/
abbrev SourceSpace (Ω Ho : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [NormedAddCommGroup Ho] (d : ℕ) : Type _ :=
  Lp (WithLp 2 (Fin d → Ho)) 2 μ

private lemma integrable_coord_inner {Ω Ho : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] {d : ℕ}
    (U₁ U₂ : SourceSpace Ω Ho μ d) (i : Fin d) :
    Integrable (fun ω ↦ ⟪U₁ ω i, U₂ ω i⟫_ℝ) μ := by
  have hae : AEStronglyMeasurable (fun ω ↦ ⟪U₁ ω i, U₂ ω i⟫_ℝ) μ := by
    have hcont : Continuous (fun p : WithLp 2 (Fin d → Ho) × WithLp 2 (Fin d → Ho) ↦
        ⟪p.1 i, p.2 i⟫_ℝ) := by
      fun_prop
    exact hcont.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable U₁).prodMk (Lp.aestronglyMeasurable U₂))
  refine Integrable.mono' ((Lp.memLp U₁).norm.integrable_mul (Lp.memLp U₂).norm) hae ?_
  filter_upwards with ω
  change |⟪U₁ ω i, U₂ ω i⟫_ℝ| ≤ ‖U₁ ω‖ * ‖U₂ ω‖
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (PiLp.norm_apply_le _ i) (PiLp.norm_apply_le _ i)
      (norm_nonneg _) (norm_nonneg _))

/-- Inner product on `SourceSpace Ω Ho μ d` expressed as the finite sum of coordinatewise $L^2$
inner products $\sum_{i : \mathrm{Fin}\,d} \int_\Omega \langle U_1(\omega)_i, U_2(\omega)_i
\rangle_{\mathbb{H}_o}\,d\mu(\omega)$. -/
theorem sourceSpace_inner_eq {Ω Ho : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] {d : ℕ}
    (U₁ U₂ : SourceSpace Ω Ho μ d) :
    ⟪U₁, U₂⟫_ℝ = ∑ i : Fin d, ∫ ω, ⟪U₁ ω i, U₂ ω i⟫_ℝ ∂μ := by
  rw [L2.inner_def]
  have hsum : (∫ ω, ⟪U₁ ω, U₂ ω⟫_ℝ ∂μ) = ∫ ω, ∑ i : Fin d, ⟪U₁ ω i, U₂ ω i⟫_ℝ ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ PiLp.inner_apply (U₁ ω) (U₂ ω))
  rw [hsum]
  exact integral_finset_sum_real Finset.univ fun i _ ↦ integrable_coord_inner U₁ U₂ i

variable (Ho : Type*) [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] (d : ℕ)

/-- Coordinate projection $\pi_i : \mathbb{H}_o^d \to_L \mathbb{H}_o$ onto the $i$-th
component. -/
def coordProj (i : Fin d) : WithLp 2 (Fin d → Ho) →L[ℝ] Ho :=
  PiLp.proj 2 (fun _ : Fin d ↦ Ho) i

/-- Definitional formula for `coordProj`. -/
theorem coordProj_def (i : Fin d) :
    coordProj Ho d i = PiLp.proj 2 (fun _ : Fin d ↦ Ho) i := by
  rfl

@[simp]
theorem coordProj_apply (i : Fin d) (x : WithLp 2 (Fin d → Ho)) :
    coordProj Ho d i x = x i := by
  rfl

/-- Pointwise norm bound `‖coordProj Ho d i x‖ ≤ ‖x‖`. -/
theorem norm_coordProj_apply_le (i : Fin d) (x : WithLp 2 (Fin d → Ho)) :
    ‖coordProj Ho d i x‖ ≤ ‖x‖ := by
  rw [coordProj_apply]
  exact PiLp.norm_apply_le x i

/-- Operator-norm bound `‖coordProj Ho d i‖ ≤ 1`. -/
theorem norm_coordProj_le (i : Fin d) : ‖coordProj Ho d i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa using norm_coordProj_apply_le Ho d i x

/-- Canonical coordinate embedding $\iota_i : \mathbb{H}_o \to_L \mathbb{H}_o^d$ into the $i$-th
component. -/
def coordEmbed (i : Fin d) : Ho →L[ℝ] WithLp 2 (Fin d → Ho) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ PiLp.single (β := fun _ : Fin d ↦ Ho) 2 i h
      map_add' := fun _ _ ↦ PiLp.single_add 2 i
      map_smul' := fun c x ↦ by
        ext j
        simp [PiLp.single_apply, smul_ite] }
    1
    (fun x ↦ by simp)

/-- Definitional formula for `coordEmbed`. -/
theorem coordEmbed_def (i : Fin d) :
    (coordEmbed Ho d i : Ho → WithLp 2 (Fin d → Ho)) =
      fun h ↦ PiLp.single (β := fun _ : Fin d ↦ Ho) 2 i h := by
  rfl

@[simp]
theorem coordEmbed_apply (i : Fin d) (h : Ho) :
    coordEmbed Ho d i h = PiLp.single (β := fun _ : Fin d ↦ Ho) 2 i h := by
  rfl

theorem coordEmbed_apply_self (i : Fin d) (h : Ho) :
    coordEmbed Ho d i h i = h := by
  simp

theorem coordEmbed_apply_ne {i j : Fin d} (hij : j ≠ i) (h : Ho) :
    coordEmbed Ho d i h j = 0 := by
  simp [hij]

theorem norm_coordEmbed_apply (i : Fin d) (h : Ho) :
    ‖coordEmbed Ho d i h‖ = ‖h‖ := by
  rw [coordEmbed_apply, PiLp.norm_single]

theorem coordProj_coordEmbed_self (i : Fin d) (h : Ho) :
    coordProj Ho d i (coordEmbed Ho d i h) = h := by
  simp

theorem coordProj_coordEmbed_ne {i j : Fin d} (hij : i ≠ j) (h : Ho) :
    coordProj Ho d i (coordEmbed Ho d j h) = 0 := by
  simp [hij]

/-- Inner-product adjointness between `coordEmbed Ho d i` and `coordProj Ho d i` on the left. -/
theorem inner_coordEmbed_left (i : Fin d) (h : Ho) (x : WithLp 2 (Fin d → Ho)) :
    ⟪coordEmbed Ho d i h, x⟫_ℝ = ⟪h, coordProj Ho d i x⟫_ℝ := by
  rw [PiLp.inner_apply, coordProj_apply]
  have hsum : (∑ j : Fin d, ⟪coordEmbed Ho d i h j, x j⟫_ℝ) =
      ⟪coordEmbed Ho d i h i, x i⟫_ℝ := by
    refine Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ False.elim (hi (Finset.mem_univ i)))
    rw [coordEmbed_apply_ne Ho d hj, inner_zero_left]
  rw [hsum, coordEmbed_apply_self]

/-- Inner-product adjointness between `coordEmbed Ho d i` and `coordProj Ho d i` on the right. -/
theorem inner_coordEmbed_right (i : Fin d) (x : WithLp 2 (Fin d → Ho)) (h : Ho) :
    ⟪x, coordEmbed Ho d i h⟫_ℝ = ⟪coordProj Ho d i x, h⟫_ℝ := by
  rw [real_inner_comm, inner_coordEmbed_left, real_inner_comm]

/-- Adjoint identity `(coordEmbed Ho d i).adjoint = coordProj Ho d i`. -/
@[simp]
theorem coordEmbed_adjoint [CompleteSpace Ho] (i : Fin d) :
    (coordEmbed Ho d i).adjoint = coordProj Ho d i := by
  ext x
  refine ext_inner_left ℝ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_coordEmbed_left]

/-- Adjoint identity `(coordProj Ho d i).adjoint = coordEmbed Ho d i`. -/
@[simp]
theorem coordProj_adjoint [CompleteSpace Ho] (i : Fin d) :
    (coordProj Ho d i).adjoint = coordEmbed Ho d i := by
  rw [← coordEmbed_adjoint Ho d i, ContinuousLinearMap.adjoint_adjoint]

/-- Coordinate resolution of the identity on `WithLp 2 (Fin d → Ho)`. -/
theorem sum_coordEmbed_coordProj (x : WithLp 2 (Fin d → Ho)) :
    (∑ i : Fin d, coordEmbed Ho d i (coordProj Ho d i x)) = x := by
  ext j
  rw [piLp_sum_apply Finset.univ (fun i ↦ coordEmbed Ho d i (coordProj Ho d i x)) j]
  have hsum : (∑ i : Fin d, coordEmbed Ho d i (coordProj Ho d i x) j) =
      coordEmbed Ho d j (coordProj Ho d j x) j := by
    refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun hj ↦ False.elim (hj (Finset.mem_univ j)))
    exact coordEmbed_apply_ne Ho d hij.symm _
  rw [hsum, coordEmbed_apply_self, coordProj_apply]

end SourceSpace

/-! ### Part 3: Representation systems, induced outputs, baselines, and cost functional -/

/-- Linear representation system $(\mathcal{S}_1, \mathcal{S}_2, J)$ consisting of bounded linear
operators $\mathcal{S}_1 : \mathbb{H}_o^d \to_L \mathbb{H}_o$,
$\mathcal{S}_2 : \mathbb{H}_o^d \to_L V_2$, and continuous embedding
$J : V_2 \to_L \mathsf{H}^*$. -/
@[ext]
structure RepresentationSystem (Ho H V₂ : Type*)
    [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (d : ℕ) where
  /-- Target channel operator $\mathcal{S}_1 : \mathbb{H}_o^d \to_L \mathbb{H}_o$. -/
  S₁ : WithLp 2 (Fin d → Ho) →L[ℝ] Ho
  /-- Auxiliary channel operator $\mathcal{S}_2 : \mathbb{H}_o^d \to_L V_2$. -/
  S₂ : WithLp 2 (Fin d → Ho) →L[ℝ] V₂
  /-- Continuous embedding $J : V_2 \to_L \mathsf{H}^*$. -/
  J : V₂ →L[ℝ] StrongDual ℝ H

namespace RepresentationSystem

section Basic

variable {Ho H V₂ : Type*}
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {d : ℕ}

/-- Composite auxiliary operator $J \circ \mathcal{S}_2 : \mathbb{H}_o^d \to_L \mathsf{H}^*$. -/
def auxOp (sys : RepresentationSystem Ho H V₂ d) :
    WithLp 2 (Fin d → Ho) →L[ℝ] StrongDual ℝ H :=
  sys.J.comp sys.S₂

/-- Definitional formula for `RepresentationSystem.auxOp`. -/
theorem auxOp_def (sys : RepresentationSystem Ho H V₂ d) :
    sys.auxOp = sys.J.comp sys.S₂ := by
  rfl

@[simp]
theorem auxOp_apply (sys : RepresentationSystem Ho H V₂ d) (x : WithLp 2 (Fin d → Ho)) :
    sys.auxOp x = sys.J (sys.S₂ x) := by
  rfl

/-- Operator-norm bound `‖sys.auxOp‖ ≤ ‖sys.J‖ * ‖sys.S₂‖`. -/
theorem norm_auxOp_le (sys : RepresentationSystem Ho H V₂ d) :
    ‖sys.auxOp‖ ≤ ‖sys.J‖ * ‖sys.S₂‖ := by
  rw [auxOp_def]
  exact ContinuousLinearMap.opNorm_comp_le sys.J sys.S₂

/-- Full representation operator $\tilde{\mathcal{S}} = (\mathcal{S}_1, J\mathcal{S}_2) :
\mathbb{H}_o^d \to_L \mathbb{H}_o \times_2 \mathsf{H}^*$. -/
def fullOp (sys : RepresentationSystem Ho H V₂ d) :
    WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Ho × StrongDual ℝ H) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (sys.S₁ x, sys.auxOp x)
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective
        ext <;> simp
      map_smul' := fun c x ↦ by
        apply WithLp.ofLp_injective
        ext <;> simp }
    (‖sys.S₁‖ + ‖sys.auxOp‖)
    (fun x ↦ by
      have h1 : ‖sys.S₁ x‖ ≤ ‖sys.S₁‖ * ‖x‖ := sys.S₁.le_opNorm x
      have h2 : ‖sys.auxOp x‖ ≤ ‖sys.auxOp‖ * ‖x‖ := sys.auxOp.le_opNorm x
      have hsq :
          ‖sys.S₁ x‖ ^ 2 + ‖sys.auxOp x‖ ^ 2 ≤ ((‖sys.S₁‖ + ‖sys.auxOp‖) * ‖x‖) ^ 2 := by
        nlinarith [norm_nonneg (sys.S₁ x), norm_nonneg (sys.auxOp x),
          norm_nonneg sys.S₁, norm_nonneg sys.auxOp, norm_nonneg x]
      rw [WithLp.prod_norm_eq_add (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
        ENNReal.toReal_ofNat]
      calc (‖sys.S₁ x‖ ^ (2 : ℝ) + ‖sys.auxOp x‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ))
          = √(‖sys.S₁ x‖ ^ 2 + ‖sys.auxOp x‖ ^ 2) := by
            rw [Real.sqrt_eq_rpow]
            norm_num
        _ ≤ √(((‖sys.S₁‖ + ‖sys.auxOp‖) * ‖x‖) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (‖sys.S₁‖ + ‖sys.auxOp‖) * ‖x‖ :=
            Real.sqrt_sq (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)))

@[simp]
theorem fullOp_apply (sys : RepresentationSystem Ho H V₂ d) (x : WithLp 2 (Fin d → Ho)) :
    sys.fullOp x = WithLp.toLp 2 (sys.S₁ x, sys.auxOp x) := by
  rfl

theorem fullOp_fst (sys : RepresentationSystem Ho H V₂ d) (x : WithLp 2 (Fin d → Ho)) :
    (sys.fullOp x).fst = sys.S₁ x := by
  rfl

theorem fullOp_snd (sys : RepresentationSystem Ho H V₂ d) (x : WithLp 2 (Fin d → Ho)) :
    (sys.fullOp x).snd = sys.auxOp x := by
  rfl

/-- Squared norm identity `‖sys.fullOp x‖ ^ 2 = ‖sys.S₁ x‖ ^ 2 + ‖sys.auxOp x‖ ^ 2`. -/
theorem norm_fullOp_apply_sq (sys : RepresentationSystem Ho H V₂ d)
    (x : WithLp 2 (Fin d → Ho)) :
    ‖sys.fullOp x‖ ^ 2 = ‖sys.S₁ x‖ ^ 2 + ‖sys.auxOp x‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, fullOp_fst, fullOp_snd]

/-- Pointwise residual operator $\mathcal{S}_1 - T \circ J\mathcal{S}_2 :
\mathbb{H}_o^d \to_L \mathbb{H}_o$ associated with $T \in \mathcal{HS}(\mathsf{H}^*,
\mathbb{H}_o)$. -/
def residualMap (sys : RepresentationSystem Ho H V₂ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    WithLp 2 (Fin d → Ho) →L[ℝ] Ho :=
  sys.S₁ - T.toContinuousLinearMap.comp sys.auxOp

/-- Definitional formula for `RepresentationSystem.residualMap`. -/
theorem residualMap_def (sys : RepresentationSystem Ho H V₂ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    sys.residualMap T = sys.S₁ - T.toContinuousLinearMap.comp sys.auxOp := by
  rfl

@[simp]
theorem residualMap_apply (sys : RepresentationSystem Ho H V₂ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) (x : WithLp 2 (Fin d → Ho)) :
    sys.residualMap T x = sys.S₁ x - T.toContinuousLinearMap (sys.auxOp x) := by
  rfl

/-- Operator-norm bound `‖sys.residualMap T‖ ≤ ‖sys.S₁‖ + ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖`. -/
theorem norm_residualMap_le (sys : RepresentationSystem Ho H V₂ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    ‖sys.residualMap T‖ ≤ ‖sys.S₁‖ + ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖ := by
  rw [residualMap_def]
  have h1 : ‖sys.S₁ - T.toContinuousLinearMap.comp sys.auxOp‖ ≤
      ‖sys.S₁‖ + ‖T.toContinuousLinearMap.comp sys.auxOp‖ := norm_sub_le _ _
  have h2 : ‖T.toContinuousLinearMap.comp sys.auxOp‖ ≤
      ‖T.toContinuousLinearMap‖ * ‖sys.auxOp‖ := ContinuousLinearMap.opNorm_comp_le _ _
  have h3 : ‖T.toContinuousLinearMap‖ * ‖sys.auxOp‖ ≤ ‖T‖ * (‖sys.J‖ * ‖sys.S₂‖) :=
    mul_le_mul (ContinuousLinearMap.opNorm_le_hilbertSchmidtNorm T)
      sys.norm_auxOp_le (norm_nonneg _) (norm_nonneg _)
  linarith

end Basic

section Canonical

variable {Ho H : Type*}
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {d : ℕ}

/-- Canonical representation system with $V_2 = \mathsf{H}^*$ and
$J = \mathrm{id}_{\mathsf{H}^*}$. -/
def canonical (S₁ : WithLp 2 (Fin d → Ho) →L[ℝ] Ho)
    (S₂ : WithLp 2 (Fin d → Ho) →L[ℝ] StrongDual ℝ H) :
    RepresentationSystem Ho H (StrongDual ℝ H) d where
  S₁ := S₁
  S₂ := S₂
  J := ContinuousLinearMap.id ℝ (StrongDual ℝ H)

@[simp]
theorem canonical_S₁ (S₁ : WithLp 2 (Fin d → Ho) →L[ℝ] Ho)
    (S₂ : WithLp 2 (Fin d → Ho) →L[ℝ] StrongDual ℝ H) :
    (canonical S₁ S₂).S₁ = S₁ := by
  rfl

@[simp]
theorem canonical_S₂ (S₁ : WithLp 2 (Fin d → Ho) →L[ℝ] Ho)
    (S₂ : WithLp 2 (Fin d → Ho) →L[ℝ] StrongDual ℝ H) :
    (canonical S₁ S₂).S₂ = S₂ := by
  rfl

@[simp]
theorem canonical_J (S₁ : WithLp 2 (Fin d → Ho) →L[ℝ] Ho)
    (S₂ : WithLp 2 (Fin d → Ho) →L[ℝ] StrongDual ℝ H) :
    (canonical S₁ S₂).J = ContinuousLinearMap.id ℝ (StrongDual ℝ H) := by
  rfl

@[simp]
theorem canonical_auxOp (S₁ : WithLp 2 (Fin d → Ho) →L[ℝ] Ho)
    (S₂ : WithLp 2 (Fin d → Ho) →L[ℝ] StrongDual ℝ H) :
    (canonical S₁ S₂).auxOp = S₂ := by
  rw [auxOp_def, canonical_J, canonical_S₂]
  exact ContinuousLinearMap.id_comp S₂

instance instInhabitedCanonical : Inhabited (RepresentationSystem Ho H (StrongDual ℝ H) d) :=
  ⟨canonical 0 0⟩

end Canonical

end RepresentationSystem

section CostFunctional

variable {Ω Ho H V₂ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {d : ℕ}

/-- Target output $Y^A = \mathcal{S}_1(A + \xi) \in L^2(\Omega; \mathbb{H}_o)$. -/
def targetOut (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d) :
    Lp Ho 2 μ :=
  sys.S₁.compLp (A + ξ)

/-- Definitional formula for `targetOut`. -/
theorem targetOut_def (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d) :
    targetOut μ sys A ξ = sys.S₁.compLp (A + ξ) := by
  rfl

/-- Almost-everywhere evaluation of `targetOut`. -/
theorem targetOut_ae (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d) :
    ∀ᵐ ω ∂μ, targetOut μ sys A ξ ω = sys.S₁ ((A + ξ) ω) := by
  rw [targetOut_def]
  exact sys.S₁.coeFn_compLp (A + ξ)

/-- Squared $L^2$ norm bound for the target output:
$\|Y^A\|_{L^2}^2 \le \|\mathcal{S}_1\|^2 (\|A\| + \|\xi\|)^2$. -/
theorem norm_targetOut_sq_le (sys : RepresentationSystem Ho H V₂ d)
    (A ξ : SourceSpace Ω Ho μ d) :
    ‖targetOut μ sys A ξ‖ ^ 2 ≤ ‖sys.S₁‖ ^ 2 * (‖A‖ + ‖ξ‖) ^ 2 := by
  have h : ‖targetOut μ sys A ξ‖ ≤ ‖sys.S₁‖ * (‖A‖ + ‖ξ‖) := by
    rw [targetOut_def]
    exact (ContinuousLinearMap.norm_compLp_le sys.S₁ (A + ξ)).trans
      (mul_le_mul_of_nonneg_left (norm_add_le A ξ) (norm_nonneg _))
  calc ‖targetOut μ sys A ξ‖ ^ 2
      ≤ (‖sys.S₁‖ * (‖A‖ + ‖ξ‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ‖sys.S₁‖ ^ 2 * (‖A‖ + ‖ξ‖) ^ 2 := by ring

/-- Auxiliary output $X^A = J \mathcal{S}_2(A + \xi) \in L^2(\Omega; \mathsf{H}^*)$. -/
def auxOut (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d) :
    Lp (StrongDual ℝ H) 2 μ :=
  sys.auxOp.compLp (A + ξ)

/-- Definitional formula for `auxOut`. -/
theorem auxOut_def (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d) :
    auxOut μ sys A ξ = sys.auxOp.compLp (A + ξ) := by
  rfl

/-- Almost-everywhere evaluation of `auxOut`. -/
theorem auxOut_ae (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d) :
    ∀ᵐ ω ∂μ, auxOut μ sys A ξ ω = sys.auxOp ((A + ξ) ω) := by
  rw [auxOut_def]
  exact sys.auxOp.coeFn_compLp (A + ξ)

/-- Residual $Y^A - T(X^A) \in L^2(\Omega; \mathbb{H}_o)$ for a source $A$, baseline $\xi$, and
Hilbert–Schmidt operator $T$. -/
def residualOut (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    Lp Ho 2 μ :=
  targetOut μ sys A ξ - T.toContinuousLinearMap.compLp (auxOut μ sys A ξ)

/-- Definitional formula for `residualOut`. -/
theorem residualOut_def (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    residualOut μ sys A ξ T =
      targetOut μ sys A ξ - T.toContinuousLinearMap.compLp (auxOut μ sys A ξ) := by
  rfl

/-- Almost-everywhere evaluation of `residualOut`. -/
theorem residualOut_ae (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    ∀ᵐ ω ∂μ, residualOut μ sys A ξ T ω =
      targetOut μ sys A ξ ω - T.toContinuousLinearMap (auxOut μ sys A ξ ω) := by
  rw [residualOut_def]
  filter_upwards [Lp.coeFn_sub (targetOut μ sys A ξ)
    (T.toContinuousLinearMap.compLp (auxOut μ sys A ξ)),
    T.toContinuousLinearMap.coeFn_compLp (auxOut μ sys A ξ)] with ω hsub hcomp
  rw [hsub, Pi.sub_apply, hcomp]

/-- Representation of `residualOut μ sys A ξ T` via `sys.residualMap T`:
`residualOut μ sys A ξ T = (sys.residualMap T).compLp A + (sys.residualMap T).compLp ξ`. -/
theorem residualOut_eq_compLp_residualMap (sys : RepresentationSystem Ho H V₂ d)
    (A ξ : SourceSpace Ω Ho μ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    residualOut μ sys A ξ T =
      (sys.residualMap T).compLp A + (sys.residualMap T).compLp ξ := by
  ext1
  filter_upwards [residualOut_ae μ sys A ξ T, targetOut_ae μ sys A ξ, auxOut_ae μ sys A ξ,
    Lp.coeFn_add A ξ,
    Lp.coeFn_add ((sys.residualMap T).compLp A) ((sys.residualMap T).compLp ξ),
    (sys.residualMap T).coeFn_compLp A, (sys.residualMap T).coeFn_compLp ξ] with
    ω hres hY hX hAξ hadd hLA hLξ
  have h1 : residualOut μ sys A ξ T ω =
      ((sys.residualMap T).compLp A) ω + ((sys.residualMap T).compLp ξ) ω := by
    rw [hres, hY, hX, hAξ, Pi.add_apply, hLA, hLξ]
    simp only [RepresentationSystem.residualMap_apply, map_add]
    abel
  exact h1.trans (hadd.trans rfl).symm

/-- Quadratic reconstruction cost functional
$R_A(T) = \int_\Omega \|Y^A - T(X^A)\|_{\mathbb{H}_o}^2 \, d\mu$. -/
def costFunctional (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) : ℝ :=
  ‖residualOut μ sys A ξ T‖ ^ 2

/-- Definitional formula for `costFunctional`. -/
theorem costFunctional_def (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    costFunctional μ sys A ξ T = ‖residualOut μ sys A ξ T‖ ^ 2 := by
  rfl

/-- Nonnegativity of `costFunctional μ sys A ξ T`. -/
theorem costFunctional_nonneg (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    0 ≤ costFunctional μ sys A ξ T := by
  rw [costFunctional_def]
  exact sq_nonneg _

/-- Integral formula for `costFunctional μ sys A ξ T` in terms of `residualOut`. -/
theorem costFunctional_eq_integral_residualOut (sys : RepresentationSystem Ho H V₂ d)
    (A ξ : SourceSpace Ω Ho μ d) (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    costFunctional μ sys A ξ T = ∫ ω, ‖residualOut μ sys A ξ T ω‖ ^ 2 ∂μ := by
  rw [costFunctional_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ real_inner_self_eq_norm_sq _)

/-- Integral formula
$R_A(T) = \int_\Omega \|Y^A(\omega) - T(X^A(\omega))\|_{\mathbb{H}_o}^2 \, d\mu(\omega)$. -/
theorem costFunctional_eq_integral (sys : RepresentationSystem Ho H V₂ d)
    (A ξ : SourceSpace Ω Ho μ d) (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    costFunctional μ sys A ξ T =
      ∫ ω, ‖targetOut μ sys A ξ ω - T.toContinuousLinearMap (auxOut μ sys A ξ ω)‖ ^ 2 ∂μ := by
  rw [costFunctional_eq_integral_residualOut]
  refine integral_congr_ae ((residualOut_ae μ sys A ξ T).mono fun ω hω ↦ ?_)
  dsimp only
  rw [hω]

private lemma norm_auxOut_le_private (sys : RepresentationSystem Ho H V₂ d)
    (A ξ : SourceSpace Ω Ho μ d) :
    ‖auxOut μ sys A ξ‖ ≤ ‖sys.J‖ * ‖sys.S₂‖ * (‖A‖ + ‖ξ‖) := by
  rw [auxOut_def]
  calc ‖sys.auxOp.compLp (A + ξ)‖
      ≤ ‖sys.auxOp‖ * ‖A + ξ‖ := ContinuousLinearMap.norm_compLp_le _ _
    _ ≤ (‖sys.J‖ * ‖sys.S₂‖) * (‖A‖ + ‖ξ‖) :=
        mul_le_mul sys.norm_auxOp_le (norm_add_le A ξ)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Squared $L^2$ norm bound for the auxiliary output:
$\|X^A\|_{L^2}^2 \le \|J\|^2 \|\mathcal{S}_2\|^2 (\|A\| + \|\xi\|)^2$. -/
theorem norm_auxOut_sq_le (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d) :
    ‖auxOut μ sys A ξ‖ ^ 2 ≤ ‖sys.J‖ ^ 2 * ‖sys.S₂‖ ^ 2 * (‖A‖ + ‖ξ‖) ^ 2 := by
  have h := norm_auxOut_le_private μ sys A ξ
  calc ‖auxOut μ sys A ξ‖ ^ 2
      ≤ (‖sys.J‖ * ‖sys.S₂‖ * (‖A‖ + ‖ξ‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = ‖sys.J‖ ^ 2 * ‖sys.S₂‖ ^ 2 * (‖A‖ + ‖ξ‖) ^ 2 := by ring

/-- Squared $L^2$ norm bound for $T(X^A)$:
$\|T(X^A)\|_{L^2}^2 \le \|T\|_{\mathrm{HS}}^2 \|J\|^2 \|\mathcal{S}_2\|^2 (\|A\| + \|\xi\|)^2$. -/
theorem norm_compLp_auxOut_sq_le (sys : RepresentationSystem Ho H V₂ d)
    (A ξ : SourceSpace Ω Ho μ d) (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    ‖T.toContinuousLinearMap.compLp (auxOut μ sys A ξ)‖ ^ 2 ≤
      ‖T‖ ^ 2 * ‖sys.J‖ ^ 2 * ‖sys.S₂‖ ^ 2 * (‖A‖ + ‖ξ‖) ^ 2 := by
  have h1 : ‖T.toContinuousLinearMap.compLp (auxOut μ sys A ξ)‖ ≤
      ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖ * (‖A‖ + ‖ξ‖) := by
    calc ‖T.toContinuousLinearMap.compLp (auxOut μ sys A ξ)‖
        ≤ ‖T.toContinuousLinearMap‖ * ‖auxOut μ sys A ξ‖ :=
          ContinuousLinearMap.norm_compLp_le _ _
      _ ≤ ‖T‖ * (‖sys.J‖ * ‖sys.S₂‖ * (‖A‖ + ‖ξ‖)) :=
          mul_le_mul (ContinuousLinearMap.opNorm_le_hilbertSchmidtNorm T)
            (norm_auxOut_le_private μ sys A ξ) (norm_nonneg _) (norm_nonneg _)
      _ = ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖ * (‖A‖ + ‖ξ‖) := by ring
  calc ‖T.toContinuousLinearMap.compLp (auxOut μ sys A ξ)‖ ^ 2
      ≤ (‖T‖ * ‖sys.J‖ * ‖sys.S₂‖ * (‖A‖ + ‖ξ‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ‖T‖ ^ 2 * ‖sys.J‖ ^ 2 * ‖sys.S₂‖ ^ 2 * (‖A‖ + ‖ξ‖) ^ 2 := by ring

/-- Boundedness of the quadratic cost functional:
$R_A(T) \le (\|\mathcal{S}_1\| + \|T\|_{\mathrm{HS}} \|J\| \|\mathcal{S}_2\|)^2
(\|A\| + \|\xi\|)^2$. -/
theorem costFunctional_le (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d)
    (T : TauCeti.HilbertSchmidtOp ℝ (StrongDual ℝ H) Ho) :
    costFunctional μ sys A ξ T ≤
      (‖sys.S₁‖ + ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖) ^ 2 * (‖A‖ + ‖ξ‖) ^ 2 := by
  have hY : ‖targetOut μ sys A ξ‖ ≤ ‖sys.S₁‖ * (‖A‖ + ‖ξ‖) := by
    rw [targetOut_def]
    exact (ContinuousLinearMap.norm_compLp_le sys.S₁ (A + ξ)).trans
      (mul_le_mul_of_nonneg_left (norm_add_le A ξ) (norm_nonneg _))
  have hTX : ‖T.toContinuousLinearMap.compLp (auxOut μ sys A ξ)‖ ≤
      ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖ * (‖A‖ + ‖ξ‖) := by
    calc ‖T.toContinuousLinearMap.compLp (auxOut μ sys A ξ)‖
        ≤ ‖T.toContinuousLinearMap‖ * ‖auxOut μ sys A ξ‖ :=
          ContinuousLinearMap.norm_compLp_le _ _
      _ ≤ ‖T‖ * (‖sys.J‖ * ‖sys.S₂‖ * (‖A‖ + ‖ξ‖)) :=
          mul_le_mul (ContinuousLinearMap.opNorm_le_hilbertSchmidtNorm T)
            (norm_auxOut_le_private μ sys A ξ) (norm_nonneg _) (norm_nonneg _)
      _ = ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖ * (‖A‖ + ‖ξ‖) := by ring
  have hres : ‖residualOut μ sys A ξ T‖ ≤
      (‖sys.S₁‖ + ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖) * (‖A‖ + ‖ξ‖) := by
    rw [residualOut_def]
    calc ‖targetOut μ sys A ξ - T.toContinuousLinearMap.compLp (auxOut μ sys A ξ)‖
        ≤ ‖targetOut μ sys A ξ‖ + ‖T.toContinuousLinearMap.compLp (auxOut μ sys A ξ)‖ :=
          norm_sub_le _ _
      _ ≤ ‖sys.S₁‖ * (‖A‖ + ‖ξ‖) + ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖ * (‖A‖ + ‖ξ‖) :=
          add_le_add hY hTX
      _ = (‖sys.S₁‖ + ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖) * (‖A‖ + ‖ξ‖) := by ring
  rw [costFunctional_def]
  calc ‖residualOut μ sys A ξ T‖ ^ 2
      ≤ ((‖sys.S₁‖ + ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖) * (‖A‖ + ‖ξ‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hres 2
    _ = (‖sys.S₁‖ + ‖T‖ * ‖sys.J‖ * ‖sys.S₂‖) ^ 2 * (‖A‖ + ‖ξ‖) ^ 2 := by ring

end CostFunctional

section Baseline

variable {Ω Ho : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] {d : ℕ}

/-- Standing second-order baseline condition on a source family `𝒮`: for every `U ∈ 𝒮`, the
baseline component `ξ U ∈ L²(Ω; Ho^d)` has fixed second-moment covariance operator `covξ`
(`∫ ξ^U ⊗ ξ^U dμ = covξ`) and vanishing cross second-moment operator with `U`
(`∫ U ⊗ ξ^U dμ = 0`). -/
def IsAdmissibleBaseline (𝒮 : Set (SourceSpace Ω Ho μ d))
    (covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho))
    (ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d) : Prop :=
  ∀ U ∈ 𝒮, MeasureTheory.covOp μ (ξ U) = covξ ∧ MeasureTheory.secondMomentOp μ U (ξ U) = 0

/-- Definitional formula for `IsAdmissibleBaseline`. -/
theorem isAdmissibleBaseline_def (𝒮 : Set (SourceSpace Ω Ho μ d))
    (covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho))
    (ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d) :
    IsAdmissibleBaseline μ 𝒮 covξ ξ =
      (∀ U ∈ 𝒮,
        MeasureTheory.covOp μ (ξ U) = covξ ∧ MeasureTheory.secondMomentOp μ U (ξ U) = 0) := by
  rfl

@[simp, grind =]
theorem isAdmissibleBaseline_iff {𝒮 : Set (SourceSpace Ω Ho μ d)}
    {covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)}
    {ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d} :
    IsAdmissibleBaseline μ 𝒮 covξ ξ ↔
      ∀ U ∈ 𝒮,
        MeasureTheory.covOp μ (ξ U) = covξ ∧ MeasureTheory.secondMomentOp μ U (ξ U) = 0 := by
  rfl

/-- Restriction of `IsAdmissibleBaseline` to a subset `𝒯 ⊆ 𝒮`. -/
theorem IsAdmissibleBaseline.mono {𝒮 𝒯 : Set (SourceSpace Ω Ho μ d)}
    {covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)}
    {ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d}
    (h : IsAdmissibleBaseline μ 𝒮 covξ ξ) (hsub : 𝒯 ⊆ 𝒮) :
    IsAdmissibleBaseline μ 𝒯 covξ ξ := by
  rw [isAdmissibleBaseline_iff] at h ⊢
  exact fun U hU ↦ h U (hsub hU)

/-- Vanishing baseline `ξ = 0` with `covξ = 0` satisfies `IsAdmissibleBaseline` on any set
`𝒮`. -/
theorem isAdmissibleBaseline_zero [CompleteSpace Ho] (𝒮 : Set (SourceSpace Ω Ho μ d)) :
    IsAdmissibleBaseline μ 𝒮 0 (fun _ ↦ 0) := by
  rw [isAdmissibleBaseline_iff]
  exact fun U _ ↦ ⟨by rw [MeasureTheory.covOp_def, MeasureTheory.secondMomentOp_zero_left],
    MeasureTheory.secondMomentOp_zero_right μ U⟩

end Baseline

/-! ### Part 4: Stability sets -/

section StabilitySet

variable {Ω Ho : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] {d : ℕ}

/-- Stability set $C_{\mathcal{A}}(A)$ of sources $A' \in \mathcal{A}$ whose Bochner
second-moment covariance operator is dominated by that of $A$ in the Loewner quadratic-form
order. -/
def stabilitySet (A : SourceSpace Ω Ho μ d) (𝒜 : Set (SourceSpace Ω Ho μ d)) :
    Set (SourceSpace Ω Ho μ d) :=
  {A' ∈ 𝒜 | ∀ g : WithLp 2 (Fin d → Ho),
    ⟪g, MeasureTheory.covOp μ A' g⟫_ℝ ≤ ⟪g, MeasureTheory.covOp μ A g⟫_ℝ}

/-- Definitional formula for `stabilitySet`. -/
theorem stabilitySet_def (A : SourceSpace Ω Ho μ d) (𝒜 : Set (SourceSpace Ω Ho μ d)) :
    stabilitySet μ A 𝒜 =
      {A' ∈ 𝒜 | ∀ g : WithLp 2 (Fin d → Ho),
        ⟪g, MeasureTheory.covOp μ A' g⟫_ℝ ≤ ⟪g, MeasureTheory.covOp μ A g⟫_ℝ} := by
  rfl

/-- Membership characterization of `stabilitySet μ A 𝒜`. -/
@[simp, grind =]
theorem mem_stabilitySet_iff {A A' : SourceSpace Ω Ho μ d} {𝒜 : Set (SourceSpace Ω Ho μ d)} :
    A' ∈ stabilitySet μ A 𝒜 ↔
      A' ∈ 𝒜 ∧ ∀ g : WithLp 2 (Fin d → Ho),
        ⟪g, MeasureTheory.covOp μ A' g⟫_ℝ ≤ ⟪g, MeasureTheory.covOp μ A g⟫_ℝ := by
  rfl

/-- Subset inclusion `stabilitySet μ A 𝒜 ⊆ 𝒜`. -/
theorem stabilitySet_subset (A : SourceSpace Ω Ho μ d) (𝒜 : Set (SourceSpace Ω Ho μ d)) :
    stabilitySet μ A 𝒜 ⊆ 𝒜 := by
  intro A' h
  exact (mem_stabilitySet_iff μ).1 h |>.1

/-- Operator-order characterization of `stabilitySet μ A 𝒜`:
$C_{\mathcal{A}}(A) = \{A' \in \mathcal{A} \mid \Sigma_{A'} \le \Sigma_A\}$. -/
theorem stabilitySet_eq_covOp_le [CompleteSpace Ho]
    (A : SourceSpace Ω Ho μ d) (𝒜 : Set (SourceSpace Ω Ho μ d)) :
    stabilitySet μ A 𝒜 =
      {A' ∈ 𝒜 | MeasureTheory.covOp μ A' ≤ MeasureTheory.covOp μ A} := by
  ext A'
  simp [MeasureTheory.covOp_le_iff]

/-- Every source $A \in \mathcal{A}$ lies in its own stability set $C_{\mathcal{A}}(A)$. -/
theorem self_mem_stabilitySet {A : SourceSpace Ω Ho μ d} {𝒜 : Set (SourceSpace Ω Ho μ d)}
    (hA : A ∈ 𝒜) :
    A ∈ stabilitySet μ A 𝒜 := by
  rw [mem_stabilitySet_iff]
  exact ⟨hA, fun _ ↦ le_rfl⟩

/-- Monotonicity of `stabilitySet μ A 𝒜` with respect to the ambient class $\mathcal{A}$. -/
theorem stabilitySet_mono {A : SourceSpace Ω Ho μ d} {𝒜 ℬ : Set (SourceSpace Ω Ho μ d)}
    (h𝒜ℬ : 𝒜 ⊆ ℬ) :
    stabilitySet μ A 𝒜 ⊆ stabilitySet μ A ℬ := by
  intro A' h
  rw [mem_stabilitySet_iff] at h ⊢
  exact ⟨h𝒜ℬ h.1, h.2⟩

end StabilitySet

end Papers.arxiv_2602_03330

end
